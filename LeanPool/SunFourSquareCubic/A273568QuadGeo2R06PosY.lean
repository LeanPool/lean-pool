/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R06Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R06.PosY
/-- Packed bitset 0 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask0 : Nat := sunMask% [
  "ff40f0fffffff888f8f22222f88aaff50010f22232f222a3f26222ff0424fffffff44444f42200f626fffa",
  "62aff111b1ffffffff555f404f008f1ff2f00ff0622ff24c4f648c9f98222f62722f23a0ff00ffffff511f",
  "11200f0f002ff0f22ffff82f8f010f21988f88f64f5f9040808418fff000f0e2a2a2c802a8c40092a223a2",
  "e666ef9111919040f0911991ffffff8f22a0faa2ffffffff8100afffffff80009ff4f6f488f4f6f2f4f0f2",
  "f6f248f4f084f4f1a2f6f222f6f3f0f4f80ffcf0ffffff00f4ff20f6f0f2f6ff08ffff01f4f098f6ff08f4",
  "ff91f117df55f7f555f77333335911f3b73f3b337337333333g12/191f13115113b9fb9bff37ff9b999fff",
  "ffff11111fffffffff6222f6f6fff622f2f77333fe2222f6a233f7ff32f62233fffbbbf6f2e2f73f3bf62f",
  "22f6a222f622fffee2eff7a322f6222ag12/8814f3f000f0ffffff480420840818a22222222223e2f222f0",
  "042411191111119f002200f322ff2a32af898fa89988f800021fffffff8032f2f066ff6a22a24c66e49537",
  "99222faf3333b38122800022a0f13f91ffffff6666e6f222ff0832ff0132a010228800f29f005031a2b3f3",
  "f000f1622223fcf02184f2312232236666678180210000211319f1151131446665f333ff2c40af01002174",
  "44ed02003f0840ff9311fff911ff6232ff4e08ff9511ff2222ff63f2ffffffff0000ff333bff0040ff0022",
  "fff222ff080fffffffff5444fff232ff004ff29111fff004fff222f24800f28400f22222f2aeaafb8000f2",
  "0004f21139f30000ff0022f3f3b3ff8f8fff0180f2f020fe0000ff1f5d198f1cfbff0cf8g12/8ffc98ffff",
  "ff2f2e2bffffffff6eec5f5dddff0c081f3f19ff2eff8f8c8f0f0e281f1d1f0f0c1f2f62f2af32f6ff22f2",
  "6fa2f26f2ff3ff22f62f22f22f22f3ffffff6f22f23ffbf33f33f32f32f2ff22ff2f22ffffffff3f3bffef",
  "a2ff046000fffffff0f0f07666664904208500f02f2222f2e223800000800120555d55000f00002200f323",
  "ff090f9fff3131104008f4f41f1fd1119fdff3ffbbf97fb3335ff131dfd55dffffff3ff7339f91111f9f31",
  "1ff9511f9111ffb7f3ffb3ff3f919f1f91311fbf199f911ffc545ffe54f6fc76f4fff666fed464fc545ffe",
  "7f66fe7667fed4f4feff76fd5dd5fd5444ff7644fe76fffe76fffd5664fc545cfc5c5f204000a81ff2f00f",
  "f0622222f80121b722b2e766f6222223f04000ffffff711911200400222223f222fff800cf210024ffffff",
  "3333ff89c889fffffff109f163223b4d2021c54455232623ffffff81010f81002f11f93145f44f012203f3",
  "62ff09208f091521ff00090100ff1f4080ff10f2ff00f07f22225f1139g12/af2f23ff02001f11f11f1911",
  "0ff0000f2200ff2fff0f808f1f00201f0f0c0f003f8c60a0841ff2f400f0ffaaaf4c00a884103fffffff26",
  "3323fc88aa26f2221d19331ff020042220f622ffffffff450020ffffff95133f004021fffffff005f16222",
  "236a3223f4013166f66766666784002ff000a3315b3f222f3b002223ffa2ffa888af0104f1900f29g115/4",
  "4d46f45cf6f66ef6fefe66fe6e6ff44c5cf66ee6f66f67f44c44f44f6ff55df5f44f46f66f44f66efffccc",
  "fff54c64f55d5ff45c5f1f5111af32f2ff44f06ff3a26f08f09f00106f2322af22638ff0000f20203f3f33",
  "2f00502f2222ff22ff0f028f1f40201f0828ffffff"]

/-- Packed bitset 1 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask1 : Nat := sunMask% [
  "ff40f0fffffff888f8f22222f888aff50010f22232f22223f22222ff0020fffffff44444f02200f222fffa",
  "22aff11131ffffffff555f004f008f1ff2f00ff0622ff24c4f648c9f98222f22322f2380ff00ffffff111f",
  "11000f0f002ff0f22ffff80f8f010f21988f88f44f5f9040808010fff000f0e222a2c800a0840090a223a2",
  "e666ef9111919000f0911991ffffff8f2280f222ffffffff8100afffffff80009ff0f4f080f4f2f0f4f0f2",
  "f6f248f4f084f4f122f6f222f6f3f0f4f00ff4f0ffffff00f4ff00f6f0f2f6ff08ffff01f4f010f4ff00f4",
  "ff11f113df55f7f555f77333335911f3b73f33333333333333g12/111f1311111399fb9bff33ff99999fff",
  "ffff11111fffffffff6222f6f2fff622f2f73333fe2222f62233f7ff32f62233fffbbbf6f222f73b33f62f",
  "22f62222f622fffe22aff72322f6222ag12/8010f3f000f0ffffff480020840010222222222223a2f222f0",
  "002011191111111f002200f322ff2a32af898fa89988f800001fffffff8032f2f022ff6222a24c66e49533",
  "91222faf3333b38122800022a0f13f91ffffff6666e6f222ff0832ff0132a010228800f29f005031a233f3",
  "f000f1622223f8f02184f0312232236666678100210000211119f1111131446665f333ff0800af01002154",
  "446d00003f0040ff9111fff111ff6232ff4800ff9511ff2222ff23f2ffffffff0000ff333bff0000ff0022",
  "fff222ff080fffffffff5444fff232ff004ff29111fff000fff222f24800f28400f22222f2aaaafb8000f2",
  "0000f21119f30000ff0022f3f333ff8f8fff0100f2f000fa0000ff1f5d198f1cfbff0cf8g12/8ffc98ffff",
  "ff2f2e2bffffffff4c6c5f5d5dff0c081f3f19ff2eff8f8c8f0f0c281f1d1f0f0c1f2f62f2af32f2ff22f2",
  "6f22f26f2ff3ff22f22f22f22f22f3ffffff2f22f23ffbf33f33f32f32f2ff22ff2f22ffffffff3f33ff2f",
  "22ff004000fffffff0f0f07666664900208500f02f2222f22223800000000120555d55000f00002200f323",
  "ff090f9fff1131100008f0f01f1fd1119f9ff3ff99f97fb3335ff131dfd555ffffff3ff3339f91111f9f31",
  "1ff9111f9111ffb3f3ffb3ff1f919f1f91311f9f191f911ffc545ffc54f6fc54f4fff666fc5464fc545ffe",
  "7f66fe7667fc54f4fe7f76fd5d55fd5444ff7644fe76fffe76fffd5464fc545cfc545f204000a01ff2f00f",
  "f0622222f80121b722326766f6222223f00000ffffff311911200000222223f222fff8008f210020ffffff",
  "3333ff89c889fffffff101f1632233490021c54455232223ffffff81010f01002f11f91145f44f012203f3",
  "22ff09008f011121ff00090100ff1f4000ff10f2ff00f07f22225f1131g12/2f2f23ff00001f11f11f1911",
  "0ff0000f2200ff2fff0f008f1f00201f0f080f001f044020841ff2f400f0ffaaaf4c002084103fffffff26",
  "3323fc88a826f2221519331ff020042220f622ffffffff050020ffffff15113f004021fffffff001f16222",
  "236a3223f4013166f66766666780002ff0002311193f222f33002223ff22ff8888af0100f1100f29g115/4",
  "4d44f45cf6f66ef6f6fe66fe6e6ff44c54f66e66f66f67f44c44f44f6ff55df5f44f46f46f44f66efffc4c",
  "fff54c64f55d5ff45c5f1f5111af32f2ff00f06ff3224f00f09f00102f23222f22238ff0000f00203f3f33",
  "0f00102f2222ff22ff0f008f1f00201f0008ffffff"]

/-- Packed bitset 2 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask2 : Nat := sunMask% [
  "g26/cfafffeff2fffffffff3b3g20/eccg15/efafff91b7fffffffffdffffffffag21/6fag11/7fff3faff",
  "fefffffff7fff3fffffefffeg11/bfag15/eg114/efffff5g17/efdaff6ffffffff7ff7fffffefffffcf9f",
  "fffffeff4fffff6feffffffag11/bfffff6ff4g28/9g35/dfdfffffdg16/9dfffffffffdddg10/efffff6g",
  "16/af2efff6f7g11/3fffbbbfff2faffff3ffffff7ffa622g10/effff337g18/8fdcg20/bffeffffffff7f",
  "ff3feffaefffffff7fdf5g19/affaafffdfbfdfffff1ffbg10/bg17/e6feffb7fbfffffffff3bbffaaf8ff",
  "bff8g26/bafffffffdffbf99fffbffffffffeff7g17/c2deffff7ffffff7ff77fffffffffbffdffffffdff",
  "5f5ffe6efffffffffefafbfb737ffffff0fag11/9g17/afffbfbfffffffff7g13/bfff3fffffefeg15/8g1",
  "1/dfcfffffbg30/bfffffffbg12/dff9ffdffdfbdfffffdg10/bg12/dffdfffffbffdg11/8f9g21/affefa",
  "g23/ddfdfffffecfdffbffbffffffcf8cffff9fff9f9dff0ffeg113/eeg21/bf3fffa2g14/efaaeefffffe",
  "ffff7fefffe7ffb33fffffffffbfbfffb737ffeeeefff6g10/dg19/7dg15/77g22/5d5fff7f7g10/dg16/d",
  "g31/eg29/eg17/eg57/bbfffaag13/bffc8faffffffffdfdfeffcdfffaabbffffffffccffff99bdg38/b73",
  "g19/9fd9bfffffff1fff3fffffffffb3f3ffffffbfbbffff9577ffffff7fb1g10/d5g16/d5fdg17/bfffbf",
  "91fb1f9ffdfffdff7fdg12/9ff9ffff93ff9f9ffd7ff7fffffeeg21/c6fcfff7g11/777ffddff6ff6fe5fd",
  "f7g10/777g12/dffffdfffffffff7fffffeg23/33ffff3f3g15/8bffff5ffffff3g10/abg10/cfffff5f5f",
  "fffb9g122/deg16/eefffffefeg11/7ffccfcg17/7ffeff6ffffffffccfffffdf7ffddfffffcffffffffef",
  "b6g16/8ffcfffff2fffffffff3f3dff8aacfbcf87fffbfeff4f5ffb333g12/5fffb5dfdfecffffff"]

/-- Packed bitset 3 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask3 : Nat := sunMask% [
  "g35/7g33/ddg21/d5f7g72/7fff7g21/bg138/7g23/7g23/dg11/5g32/7ff5g64/dfdg22/9g10/ddg122/b",
  "g23/bg33/7g19/bffbg14/bffbg10/bg24/7g25/dg26/bbfffffffdffbg75/dffdfdg30/9fbg63/3g37/df",
  "ffffbg69/dg23/dffffffffbffdg11/bfbg21/bg31/dffffffffdg12/df9dffffdfffffbdff1g146/7g30/",
  "7g21/bg18/7g10/dg60/7f7g206/dfdffffddg21/ddg74/7g32/7f7ffffff7fb3g11/7g44/dffdffffdfff",
  "dff7fdg12/dffffffff7ffffdfff7ff7g56/7fffff7fff7g267/dg62/7g14/ddfffffdf7fffffffffdg10/",
  "bg45/dffffdg30/dffffdffdfffffffff"]

/-- Packed bitset 4 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask4 : Nat := sunMask% [
  "g35/bg102/bg11/7fff7g13/7fff7g160/7g23/7ffffffff7ff7g56/7ff7g89/bg29/7g23/7g13/7ffffff",
  "fff3g17/7f7g16/7g19/bg23/bg11/7fff7g13/7fff7g19/bffbg14/bffbg10/bg24/7fbfffffffff3fbff",
  "ffffffbffbg83/7ffffff7g52/7ffffff7g13/bg33/7g13/bfff7g43/bg38/bg63/bg14/bfbg93/bg146/3",
  "g30/7g88/7g23/7fffff7f7g171/bg149/7f7fffffffffbfffff7f7ffffff7ff3g11/7g59/7g23/7ffffff",
  "ff7ff7g56/7fffff7fff7g76/3f3g21/7ffffff7g28/7f7g167/7g29/7g17/7g47/bg11/bg11/bg48/"]

/-- Packed bitset 5 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask5 : Nat := sunMask% [
  "g35/7g132/7fff7g21/bg138/7g20/bff7g35/7fffff7ffffffffbg11/bfffff7ff7g89/bg29/7g23/7f7g",
  "21/3g16/b7f7g15/37g19/bg23/bg29/7fff7g19/bg17/3g13/bg24/7g64/bffffffbg11/7g25/7g39/7g1",
  "4/bfb777ffffff3g212/bg14/bfbg65/bg11/bfffffffffbfbfffbg177/7g21/bg90/7fffff7f7g171/bg4",
  "0/bbg16/bbg74/7g16/7g15/777ffffff7ff3g56/7ffbg29/bffffbbffffbfff7g38/7g20/7ff7ff7fff7g",
  "12/7g27/7g295/7g17/7g20/bg99/"]

/-- Packed bitset 6 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask6 : Nat := sunMask% [
  "g35/7g33/ddg21/d1b7g40/7g31/7fff7g21/bg138/5g23/7g23/dg11/5g32/7ff5g28/dg60/9g11/ddg12",
  "1/bfdg53/df7g19/bfffffffdfffffffff3g13/bg23/b7g12/bg39/bbfffffffdffbfbffffbg29/dbdg29/",
  "dffffffdffdg20/bfbfbfffffff9g13/dg17/bfffffbg27/7g37/dg36/bg26/dffdffffffffdg23/dffdff",
  "fffbffdg11/bg52/dffdg11/bfffffffffdf9dffffbfffffbdff1g139/bf3g35/7g21/bg18/7g10/dg20/d",
  "g39/5dg34/dg137/bbfffbbg30/dfffffdfffbbbg15/b9bg40/7bg31/3g32/7f7ffffff7ff3g11/5g17/7g",
  "26/dffdffffdfffdff7g17/dfffff7ffffdffd7ff7g28/d7fdfff7g20/7ff7ff7fff7g25/dg14/7g304/dd",
  "fffffff7fffffffffdg92/dfffbg13/"]

/-- Packed bitset 7 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask7 : Nat := sunMask% [
  "g14/bbfag15/bfaffbbg11/bfefffffeg52/efbffff2ffaff2ffffffeffffeffffffffbff27fff73afffee",
  "ffffff7fff7fffffef2ffff6ffffffffbfeg15/eg120/7fffff7fbg12/bff7fbfffffb3ff7g23/7fffffff",
  "bffffffbg11/bfffff7ff7g13/7fff7f7ffffffffbbg11/7f7g27/7g16/bbg11/bg10/efeffff7ffffeffe",
  "ffffffffabfefff77fffff76fffff7fffbfffff3f7g14/e3f6g14/bf6ffffb7g13/afb6fbffa7fbffffffe",
  "faeffbffffbffffff3ff77beffeefffaf7f3fff7ffff7g14/afbeefafbfeffffeff2fa6ffffffffefbbfaf",
  "feeffffffffefeefeg12/bffbfbafaaeeg30/efffffbfbafabffaffbffffffffeffeff7f7ffe6f7g12/eff",
  "677fff6677ff77feffeefffeff7g12/6fe7g10/efefeff667ffffff6feeg10/bbffffbbg10/bbffbff3fff",
  "fbfff7g13/bbff3ffbfffff7g26/7fffffffbfffffeg21/efaaffeffefaffbbfafffffbg15/bffffffffef",
  "fffbg12/effafafffaffffbfffffffffafbffbfffffag12/effefeffffff3g25/eefffffffbffffffafaef",
  "fffffff3fffffaffeffffefffefb2feffbbfbg20/b2f23ffffbg24/2ffafaffffffefafffffffff3ffbfff",
  "fa6ffffefeg10/efeffffffffbfffbffafefffaeaffffffafeeeefffffag10/eg13/bfbg12/eeg40/77g10",
  "/77fffffff7fff777fff7ffff7g20/7ff7f77fff7g18/efffffeg16/7fffff6eg16/7g11/effffffeg16/6",
  "eg15/effffbffbg14/bbfffffaf7fffef77ffff3ffeaffffffff7ffb7fefeeff6feaf3ffffffffeeff7fbf",
  "77g27/bf3fffffffffbfffff777ffff7g10/bfffff37ffffb7ffff7ff7ff3f3fffffffffbfffff773ffff7",
  "f7ff7g10/bbfbffbff3g29/bffbbff7fbbf3fffbffffffff7ffbf3ffffffffbbff7fbbffffffff7fbfffff",
  "eeeg10/7f7ffffffeffefffff77g10/7f7fffeee6ff6767fff7fffffffefeff6g12/efffeg10/7fffffeg1",
  "1/7f3fffffffffbfffff3f3fff67g10/afffff3f3fffb7g10/af3fffffffffafffff6f7g122/effffffef6",
  "fffef6ffffffffeefffffffefffef6fffff7ffeeffffeg11/efffffeff6ffffffffeefffffef6g18/eff6f",
  "6ffe6f6ffffffeffafebffff3fff3e2fffff3bffaeeaffefabfffffeff6ffafe2f6ffffffbfbbffbff2e2f",
  "fffefffffff"]

/-- Packed bitset 8 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask8 : Nat := sunMask% [
  "g35/affbbg11/bfefffffeg54/bg35/7fff7fefffefffffff7fff7fffffeffffffeg147/7fffff7g17/7ff",
  "ffffff7ff7g56/7ff7g17/7f7g21/7f7g45/bg11/bg17/7g23/7ffffff7ffffff7fffffffff3g16/e7g18/",
  "eg19/bg23/bg11/3fff7ffffeffffffff3fff7g22/effffffefffffffbffeg52/eefeg41/eg18/eg28/7ff",
  "fff77g31/eg11/eg15/6feg12/bfffffbg17/3ffffffff7g13/bbff7ffffffff7g26/7fffffffbg38/affb",
  "ffbg51/efffffaffffbfffffffffag10/bg15/efeg32/eeg16/eeg14/affeg140/bffbfffffbffffffffbg",
  "92/7g11/7g23/7g179/afffffefffffffbg18/effeffffeeg10/eeg35/bf3g33/bg23/7f7fffffffffbg14",
  "/7ff7g11/bfffffffbg29/bfffbff7fbbfbg27/bg14/7fbg20/7g29/7ffffff6ffe7f7fff7g12/7g45/7f3",
  "g15/3f3ffff7g10/bfffff7ffffff7g10/eg17/eg131/efffffff7g17/efffef7fffff7ffeeg16/efffffe",
  "ff6ffffffffeefffffefeg27/7f7g17/7fff7e7fffff7fffeeeeffefefffffffff7ffffe6f6g17/effffef",
  "ffffff"]

/-- Packed bitset 9 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask9 : Nat := sunMask% [
  "g35/affbg14/eg60/bffff6ffafffffffffeffffeffffffffbff67fff77efffeeffffff7fff7fffffeffff",
  "ff6g10/eg169/7g59/7g22/7ffffffffbg14/7g106/7g59/7g13/bg23/bg11/3fff7ffffeffffff7f3fff7",
  "g22/eeg13/3ffeg13/effeeffffffffeffefeg20/eefeg176/bg11/bfffbg11/7g17/3g43/bg27/efaefff",
  "ffffaffbffafffffbg51/effffbfffffffffag10/eg17/eg32/eg17/efffffffff7fffffag11/effefefff",
  "ffbg21/efag33/efeffffffffefffffffff3ffffffffeg156/7g11/7g89/6g17/7g11/eg48/bg14/bfffff",
  "fefffffefffffffbg18/effeffffeeg10/eeg139/bfffff3g29/bffffff7g80/eg19/7fffefffffeff7fff",
  "7g12/7g47/3g21/e7g23/7g10/ef7g260/effeffffffeffefeg10/eeg15/eg16/eefeg22/efffffff"]

/-- Packed bitset 10 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask10 : Nat := sunMask% [
  "g38/bbg11/bg62/bg10/bffffffeg17/7fff7befffefffffff7fff7fffffef3g15/eg169/7g59/7g32/bg1",
  "3/7g57/bg42/7fffff7g16/bg16/ebg16/bfefffff7g13/afffffffbfffffffffefefffbg11/3fff7ffffe",
  "ffffff7f3fff7g22/eefafbfeffffeff2feeg11/bg14/effeg23/aeg40/effbffaffbg11/effff7g21/e77",
  "fffe677fff7feffeeffffff7g12/6feg11/efffeffeeg145/efaafffffefbffbffbg21/bg13/bg12/effef",
  "bfffag14/ag61/eg17/eg15/ag11/effaffffbbfbg20/baffbffffbg24/2ffafbffffffffefffffffff3ff",
  "bffffeeg28/bg12/aebffffffafefeffffffbg82/7g11/7fffffff7fff777fff7g31/7g51/6g17/7g75/bb",
  "fffffafffffeff7ffff3ffeaffffffff7ffb7feffeff6feef3ffffffffeeg142/bffbg29/bffbbff7ffbg1",
  "4/7ffbf7fffffffffbffffbg42/effffff7g12/7fffefffffeff7fff7g12/7g16/eg30/bfffffffffbffff",
  "fbfbfffe7g10/afffffbf3fffbg11/ag11/ag260/effaffbffffbfffbeffffffbbffaefeffffbbg11/afea",
  "g17/effffffefffffff"]

/-- Packed bitset 11 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask11 : Nat := sunMask% [
  "g38/bbg11/bg62/bg31/bfff7fff7fafffefffffff7fff7fffffeg17/eg15/eg120/7g20/bff7fbfffffb3",
  "ff7g23/7fffffffbffffffbg17/7ff7g13/7g27/7f7g45/bg11/bg41/7ffffff7ffffff7fffbfffff3g16/",
  "e7g38/ag23/bg11/3fff7fefffefffffff3fff7g19/afffeg13/3g13/bbg35/bfbffaag62/eff7f7g18/ef",
  "f6f7fff6677ff77g27/e7g10/eg15/6feg141/effffbffbffbg35/bg21/ag14/afbg21/eg37/eg15/efeff",
  "fffffffbfffffag152/eefffffffafeeeg31/bg56/7g11/77g17/7ffff7g179/afffffeff7ffff3ffeafff",
  "fffff7fff7feffeffffeaf3ffffffffeeffffbg48/7f7ffff7g10/bg12/7g10/3f3fffffffffbfffffffbf",
  "fffff7ff7g49/bfffbff7ffbfbg27/bfffffbffffffff7g38/7g11/7f7ffffff6ff6ff7fff7g12/7g27/7g",
  "35/3f3fff67g10/afffff7ffffff7g10/eg11/ag167/ef7fffff7ffeeg16/efffffeff7ffffffffeeg26/e",
  "ff6f7g18/bffff3ffffe3fffff3bffaefaffefbbfffffeff6g38/"]

/-- Packed bitset 12 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask12 : Nat := sunMask% [
  "ffeefbg13/2aa7ffaaafff7eafff6aa73f6eef7f2fa73fffef7fffffff6eefff6aaf3fffffffaeg22/effe",
  "bbfbfffffffff66affb6eefffffffff26affb72ef7ba2ff6bffffff73bf7f2affef2fbg10/aafeff3fffbf",
  "aaffbf6eg112/6fef7fefefffffffffbfff3ffffffa6fef3a6fef32ffef3fefefffffeffffffff22feff22",
  "fef3ffffffaaffff2ffff3bafeff6ffffff7ff77fffff7ffffff77ff777bfffbffffff77ff77g18/3fbf7f",
  "33fbg15/bbbffffffffbbfbg10/eff3g13/7fb73feabfbf6fff3ffff73feebf3fffbfbfefbfbf7bf7ff6ff",
  "efffaff3fffffffeebeff7ab6ffeaffbg12/afbg15/6aefffa6afffffafff33ffffe3fffffaffff33bfff3",
  "3bg15/aabffffbafffbbafff26efffffffffeebaffffffffeaafebeeeeffffbfffaeafffffffffafaaebee",
  "fffffbbfffffffffeeeeg17/eefbfbafbfffffff6ff73eefff7ffffff62ab63ffffffa6fbf3ffbb6366ef7",
  "7a3eb6bfafbf3bbbfff37bfff6feg10/eebff23ab63ffffff22eg112/6efffffbbfffffffff7aaf36fbafb",
  "e6aaf376aaf3feeafbf3bff36afef37fbbff73bbffeffbfbg12/77fff7fbaaffefefffffff7fag23/eg11/",
  "2feg15/7fffffffefffbfbfffffffffafafff2fefffbfbfff2fefffffeffbeffef7ffffffffbbfbeffffff",
  "feff7afaaffafeff3g12/bffbffbfbbffafbaf3ffffffffbaffffffffbfbbffefeffffeefebg14/eeeffbb",
  "ffbffffffefeeeffeeffbeeeeefaefbfbffffffaaafeg13/abag25/77fffff7ffffff7fff777g17/7fff7f",
  "ffff777ffff77fff7g25/7g18/efe7ffffeg21/efeffffff67ffff77fefefffefff7g17/7fffffffffefff",
  "ffee7fefefffefffffffe73bfbff7ffffff6ffa7fffebfbbfaafbefeeff2fef73ffea77ffffff7fbb7f2fb",
  "eff2faaf3ffffffffaaffbg128/ee3fffef7fffffffffaef7ffbfbg12/efff73fffb637ffbff7fff7feffa",
  "ef6ffaffffffffeffaef7ffa67ffffff6ffffffeeee3g15/eef7fbffbb7g10/26fff3feaefb2ffef37fbf7",
  "f3ffeef27aff3g12/efefefffffffb7fffff7fef3g13/3fa63fffbfbf7fbfbf7fe6ffffefffffa6ffffbf3",
  "f3fbfffffffffbfefffffffffbfaeff3fef3fbfffbg115/eeg16/efef7feeefff6fefff6eef7f6eff7f6ee",
  "f7feg11/6effff6eg10/eeeffffeff7fffffff6g10/afbaffffffff6ffbeb6faafbbffbf36fbf67ffef77a",
  "ffa632ffff33fbf7f2fbeg22/ea6fffaffbffffff"]

/-- Packed bitset 13 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask13 : Nat := sunMask% [
  "fffeg34/af73fffffffffafbfffef7ffffffffeeg16/eg45/6g13/afff7fff7befffebffffff7fff7fffff",
  "eg15/bfeg15/eg114/efffffeg20/affefffffffb7ffffffffefffffeffffffff6ffefffffefbffffffag1",
  "4/eff6g16/7g29/7g44/bbg11/bg34/affffffff7ffff7bfffff3fffbfbfffbfbffbfffffffefffeff3g15",
  "/b7g19/afbg17/efffbfffffffafffffffffeg11/7fffff7g17/afbfffffbfffffffff3g13/bg17/eeg10/",
  "eg11/aafbg47/bg17/7g21/bf7ffbb737fff7g12/7ffffff7g23/bfbb77ffffff3g137/6ffaffeffefbffa",
  "afbg18/7fbg14/bg12/7ffffffffaffefefffffffffag23/eg11/7g25/eg15/afafff3g11/ag117/eg21/b",
  "g12/eefffffffefeeeg13/eg17/bfbg67/7g17/7g154/effffbg18/bfffffaffffeeff7ffff3ffeaffffff",
  "ff7fbf7f6ffeffffeaf3g162/7g22/bfffbfb7ffbff7g14/bg11/bff7ffbffffffff7ffffffffeeg42/7ff",
  "ffff6ffef77g13/eff7g33/eg23/bfffffbfffffe7g10/afffffff7g15/eg11/afffffff3fffffbg140/ee",
  "g10/eef7fffff7ffeeg16/efffffeg11/eefffffff7g18/effeg14/6faaffbffbf7g11/7bffaebaffffb3f",
  "bfff6ffeg23/bg14/"]

/-- Packed bitset 14 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask14 : Nat := sunMask% [
  "g26/eg24/bfffffff7ffffffffeg17/eg45/6g21/7fefffefffffff7fff7fefffef3g15/eg162/bffffff3",
  "g23/7g29/bfffff7g16/7g74/bg12/bg13/7g20/ebg23/bfffffbffffbfffffffeg21/bfeg19/ag17/6fef",
  "ffbg11/3g17/7fbfff7g17/afbfffffbfffffffff2feg12/ag14/effeg23/aeg40/eefbffafbg58/eg21/e",
  "g11/efffffffefffffffffeg135/6fbaffeffefbg24/7fbbg11/bfbg21/affefefffffffffag23/eg11/bg",
  "25/efffbg11/afag15/ag11/effef7g30/bffffbg24/affafbfffffffffbg16/eg29/bg21/efeeeffffffb",
  "g24/bfbg45/7g21/7fffffff7ffff77fff7g156/7bg20/bffbffafbffffff3ffff3ffeaffffffff7fbb7fe",
  "ffeff2feef3g12/bg130/7g40/7bfffbff7ffbff7fff7fffffff7ffbg11/bg44/7g17/3ffff3fffeffaffe",
  "fb7g11/2ffff3g12/efffefffffffbg10/7g21/bfffffbfbg15/efffffbf3fffbg11/eg11/bg13/bg228/e",
  "ffeg14/efaaffbffbfbg12/bffaeffffffbffbg30/eeg13/"]

/-- Packed bitset 15 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask15 : Nat := sunMask% [
  "fffffbg13/2fefffaaefff7feg11/ef7fbfffbfffef7fffffffeeefff6aff3fffffffaeg22/effefffbfff",
  "ffffff77ffff6eg17/bff7fag11/73ff7faaffef2fbg10/abfeffbfffffafffff6g113/6fffffeg22/e6ff",
  "f7ffffffaffff3feg16/22fffffag10/eeg10/baffff6g16/7g12/7ffffbg36/b3fbg15/bbfffffffffbbf",
  "bg10/eff3g13/7fbf3feeffbf6fff3fffffffffbfffffffbfefbfbffbffff6ffffffbff3g14/affffeaffb",
  "g12/afbg15/6aefffa6g10/bbffffebfffffeffff73bfff33bg15/aabffffbafffbbbfff2eeg21/eaffebg",
  "24/affffbfffffffbg10/eeg20/efbffffbfffffffefffffeg27/bg13/bfffbfafffbfbbfffffbfffffeg1",
  "0/eeffffbbffbg121/6efffffbbfffffffff7faff6ffeg17/bffffffff6afeff7fbbff73fbfffffbg22/aa",
  "ffffefffffff7fag23/eg11/2g17/7fffffffefffbfbfffffffffafag15/afeg136/bbg39/bbbg15/bbbg3",
  "2/7ffffff7ffff77g29/7ffff77fff7g44/eff7ffffeg21/efeg13/7fefffffefff7g17/7g19/efeg12/73",
  "bfbff7ffffff6ffaffffefffbffaffffffff2fff73g12/7fbb7feffeff2feff3g142/e7fffeg11/eeg23/7",
  "3fffffb7ffbff7fff7ffffbff6ffaffffffffefffeffffeeg18/7g15/eefffffffbg11/2ffff3ffffffaff",
  "efb7fffff3fffff2ffff3g24/bffffff7fff3g13/3ffe3fffffbf7g27/3f3g11/bg11/bfffffffffbfffff",
  "bg228/afbeffffffffefffebefbefbg18/affffbbffffbffbfffaffeg23/eefffbffbffffff"]

/-- Packed bitset 16 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask16 : Nat := sunMask% [
  "g20/bfffffbg13/77fffff7g26/bg53/bfff7g13/bfffffff7g13/7fbf7fffffffffbg11/bg134/7g24/bg",
  "10/77g41/bfffffbg11/7g71/bffbg43/7g21/bfffffff7g21/bffffbg11/bff7g36/bfbg21/bfbfffffbg",
  "21/7fffff3fbg15/bfbfffffbfffffbfff3g13/bg11/bg11/bg15/bg49/bg246/bff7g14/bg14/7fffff7f",
  "ffff7ffbg29/bg14/bg35/7g31/bfffffffffbfbg11/bfff3g139/bg27/bg11/bfbg15/bfbg26/7g58/7g1",
  "56/7g12/7ffbg10/bbffffffff7fff7g19/7fbfffffbff7g159/bg24/77ffffff7ffbff7fff7ffffbfffff",
  "bg37/7g24/bg16/7ffffffbfffff7g41/bg10/7g34/7g289/bfbfffffffff7fffff7fbg13/77fffff7bfff",
  "ff3fffff7fbfff3g31/bfffffffff"]

/-- Packed bitset 17 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask17 : Nat := sunMask% [
  "fffbg16/3bffff9bffff7ff7ff3f77ff7bf7g20/5d5fff3bffff3g11/19f7ffffffff5dg22/3fff7f7f7df",
  "fbfffff3fff7f7f7fffffdfffffff7f3f5fff3f5fff3ffdff3fffffbfdfffffffffbfddff7g117/bg23/bg",
  "10/77g23/bg10/7ffffffbfffff3ffff7bfffff7g31/dg17/bbg14/bfbg12/bdfffffff9ff9dfffffffdff",
  "ddg10/bg16/7bbfff3f37fffff7ffffffff3f37ffffbffffbffff3f3fff3f3fffbf37ff7ffffffbfffffb3",
  "7g18/9f1g17/5f7fbf3fffff3f7fff3f7g13/5f5f7fbfbfffff3f7fff3fffbfbfffff9fff9fffff1f5g11/",
  "3g11/3fbfffffffff3g11/3bb7ffbfdffffffdg20/3fffffbbfffffff7ffbfddfffbg20/7ffbbffff935ff",
  "fbf7ff3b3f7f7f77ffffff3ff9fd1f1ff79fb9bfff7ffdfffbffbffdbf3f3f37ffffff1fdg131/7bff7ffb",
  "ffbf7bffff7fffffffffdfddff9ffdff1f7fff9fdbg11/bffffffff5ffdfffffbffdfdfffbfffbf9f7g21/",
  "bg11/7fff3g12/ddf5fffff3f7fffbfbdffffff9f9fbfffffff9fbfbf1f5g114/bbg15/7fffffbf3g33/7f",
  "7fff3f3fffffffffbbffffbfbg10/bg16/dg18/df5g22/dg11/d7fffddffffff7ffffffffdfdfffddf5fff",
  "fffffddg10/5g29/7fffff7fffffdg11/5fffff5fffff7ffdff7g11/5ffdffddg12/bfff5fffffffff7f3b",
  "bffff935ff3bffffffff7f3b3fffddffffffff7f7f57ff1f1fff3b37ff3bg11/9bdg12/bffbg14/7f7bbf7",
  "f7b37g10/3fffffff9fff9f9fffff1ffff7ffffffff7f97g12/1fff35g21/dffffffff7ffbff7g22/7ffbf",
  "ff5ff9ffff1ff7dff9g10/3fffdff9ffff19ffdf9ffd5f5fffffffffdf5g17/ddfdff7g11/7f77ffddff7f",
  "ffff7f7f77ffffffff7f7fff7fffffffff5fff7fffffffff5g245/7f7fffffffff7fffff7f77ffddg10/5f",
  "f7ff5f5fff7f5dff7fffffddffff5f77ffdfdffffdffbffbbfbffbffffffff7ffbbffff9f7bffbf7fffff7",
  "fffbf79ffd9f3ffbff3fffb7fffdg20/1ffb3ffff9bfffffff"]

/-- Packed bitset 18 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask18 : Nat := sunMask% [
  "fffbg16/bg14/7g32/dfdg21/99g42/7g31/7fff7fffbf7fffbg11/bg11/bg207/7g11/7g31/dg33/bg23/",
  "dff9ffffffffdffddg121/bf9g17/df7g35/7g19/bfbfffff9fffffffff3g13/bg11/bfbfffffffffbg13/",
  "bg12/dg26/bbg10/bffdfffbg239/bg35/dg11/bg23/dfffffbg12/bfbg52/dffffffffbf7fffbffffffff",
  "fdf9fffffffffdfffbf1g116/bg22/bf3g35/7fffbf3g15/bg90/ddg15/dg18/dg130/bfbffffb3fffbbg1",
  "2/bg21/9f9fffbbbg16/9bg16/bg17/bbfffff3g31/3ffff7g24/1fff3g22/dg44/dffdfffffff7dffdg17",
  "/dffffffffdfdffd5g31/ddfdg24/7fffff7fff77g24/dg319/ddg17/dfffffbbffffbg12/bg10/bg23/bg",
  "32/dfffbg13/"]

/-- Packed bitset 19 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask19 : Nat := sunMask% [
  "fffbg16/bfffffdffffffff7ffbf77g28/dg33/ddg22/bg17/bfff7fff7g13/7fff7fffff7fffffffffbff",
  "fffbg171/7g41/bfffff3g11/7g31/dg60/9dg10/ddg10/bg17/bbfffbffffffff7g11/7ffffbffffbffff",
  "ffbfffff7fffbfbg16/b3g19/bf9g17/dfffffbfffffbf7fffff7g13/7fdf7fffffffffbfffffbfffbfbff",
  "fff9fffffffff3fdg11/bg11/bfbfffffffffbg12/bbfffbg29/bfffffbbg10/bfddfffbg20/7ffbbffffd",
  "fdfffbffffbb3f7fff7g12/dffffffdg21/bfbfbf3fffffff1fdg132/bg26/dffdffdffdffdfffffdg23/d",
  "ffdfffffbffdfdfffffffffbg52/ddfdg11/bfffffffffdf9fffffffffdfbfff1fdg114/bbg21/bg37/7ff",
  "fff7fffffffffbfffffbfbg27/dg20/dg34/dffffddg15/dfdffffff7ffffffffddg128/7fffbffffbffff",
  "bbffffffff7fffffffddffffffff7fff5fffff5fffbbbg16/9bdg15/bg14/7ffbbffffbg12/3fffffff9ff",
  "fbf9fffff1g15/bg13/1fff77g21/dg11/bg28/bfff5ff9ffffdfffdg13/bfffdffbffff9bffdf9ffd7g31",
  "/ddfdg16/77ffddff7fffff7fff7g25/dg13/dg266/7ffddg34/ddfffffff7ffdffffffdfffffbg14/7fff",
  "bffffbfffffff7g11/7dfffbffffbff7g29/5fffbg13/"]

/-- Packed bitset 20 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask20 : Nat := sunMask% [
  "g20/3fffff9fffff7ff7ffffffff7ff7g20/5f5fff3g29/ddg22/3fffff7ffdffffffffbfff7f7f7g15/7f",
  "5fff7f5fff3ffdffffffffbfdfffffffffbfddff7g117/bg35/7g34/7ffffffbfffff3g11/7g31/dg57/df",
  "ffdfffffffdffddg27/7fffff7g17/7ff7fffffffffbffff7g11/bff7g15/bg20/9f9g17/5fffff3fffffb",
  "fffffff7g13/df5f7fbfbg15/bfbfffff9fffffffff1f5g11/bg11/3fbfffffffff3g17/bffffffffdg26/",
  "bg11/bffdg243/bg11/bg20/9ffdff5fffff9ffbg20/5ffffffffbffdfffffbfffbf9g35/7fffbg13/dfdf",
  "ffff7f7fffbfffffffff9f9fbfffffffdfffbf1f5g131/7fffffbg35/7fffff3f3g15/bg12/bg160/7g29/",
  "7g37/bfffdfffffffff7f3bbffffffdff3bffffffff7f7b3fffdg17/1f1fff3f37g16/bg142/bg25/7ffbf",
  "ff5ff9ffff7fffdffbg14/dfffffff19ffdfdffd5f5g53/dg53/dg245/7g20/7g14/5fffff5fffff7g11/d",
  "fffff5fffffdffffffdffbfffbfbg11/7fffbffffdg19/79fffbf3fffff7ffffffffdg20/1fff3g13/"]

/-- Packed bitset 21 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask21 : Nat := sunMask% [
  "fffbg22/bbffff7ff7g32/5f5fffbg17/19g34/7fffffff7fffbg29/7f7fff7f5fffbg11/bfdfffffffffb",
  "fdfff7g117/bg77/bfffff3g11/7g31/dg33/bg15/dfffffffdff9dfffffffdffddg10/bg22/7f37g22/bf",
  "fffbffff7f3fff3f3fffbfbg10/bfffffb3g19/bfbg17/5f7g35/7g27/9fffffffff3f7g11/bg11/3fbfff",
  "ffffff3g26/dg26/bbg10/bffdg243/bg35/dg11/bg29/bffffffffbfffbfbg61/3f7fffbfbfffffffdf9f",
  "bfffffffdfffbf1f7g114/bg16/7fffffbf3g33/7fffff3f3g15/bfbg10/bg37/7g140/7g49/bg13/7f3ff",
  "fffff3fff3bg34/1f1g22/9bg16/bg17/bbfff7b37g30/bg29/1fff3g31/7ffbg28/bfff5ffbffff7fffdg",
  "25/7bffdfdffd5f7g353/7f7g33/7fffff5f5fffffdfffffffffddffffff7fffdffffffdffffffbg17/bg2",
  "9/bg11/bg25/dfffbg13/"]

/-- Packed bitset 22 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask22 : Nat := sunMask% [
  "22ae6afefeeef6aafef2aa6b22aaef26fa6affffff7fffffaaaaea6eeefe33bb7b22aaeb62ebfaffffffaa",
  "abeag12/32affafafeeb3efa63f6fa7726faf322faebg12/3bfb73effeeffffa6333fb7322fae722faf3ff",
  "ffffeaffeba3fff3f2fa6366fef767fe666efe66f6ef7e66ee7766eeee77ff77ffffff7fff7fffffff7eee",
  "f6ffffff66eee7g12/eeefefe7ef6eg12/22af6a7eff6ef6af7e22af7bffffff66ff6bffffff3bff7baeaf",
  "faffffff73bf7b22afeb26affaffffffeeafeaefef6ebaefef2faffaffffff2ffa62f7ab76abeaea23fbea",
  "27fa62g12/abaaea6fee66bffbfb23aae3a7aafeffffffababefa3fff223ea62abaefa26af62fffffff6fb",
  "76a7abf326abfa26ff62ffffff3ffbffaeabea3fbb73ffbbfb26abe32fbbf2ffffffaeabeba7af6f2fef62",
  "66aff226ae6f2ffe6fffae7f22afef22aeefaeffefffffff3bff7fabaeef2aae6f33bf7f33bffff3aeffff",
  "ffffaaafefa3af6f22fe6f2eaefffffeeafffaeafefefebbfffbaffaeabffbffffffffbbfbfbfafaeaffff",
  "ffbbfbfbaafaebaafafbffffffeeffeebbffeaaffaeaaafefb62ae626efb62ffffffeaaaebffffff66fa72",
  "ffffff7bff73eaeaeafaaa627bbb7373bff36feef6fffffffeabfae3af6267ea66e2aef2f6ee6efefe66ff",
  "ffff66ee6666eeee76fef6ffffff7ffff7efeeeeeeeeee77ff77e7eee7g13/eefeee7ef6666ee6666effe7",
  "2af62fffffff7ab7f62fa6263aaea6ffee2ffffff7ffb7bffffff6aae6273bb7373fbf373bbf3fffffffaa",
  "feae3af6262ea626faeff3bbf7f2eff6ef6af7ef6af6e2fffeeaefffeffffffbbfffffaafef2eaf6f33bf7",
  "ff2afef2aaffeffffffafafeee7ef6e2fef6eaaeffe22aff22efa62f6aa7622aa66b2faeaf6fa72ffffff3",
  "bfb73fbbbfb2aaf62ffffff22aae322faf2ffffffaaebeaa3af6222ea6622aef2faafeaeefaeafeaafeeee",
  "efefabaeaaffaeaffffffbffbfbaaeaeaaaaaeabbfbfbaaaafbeeeefeffffffaaabeabbbffbaaeaeafffef",
  "effffffbeffe3feaa773aaa633bfbfb3efe67ffffffbbfb73bafaeb3aab633bbb7f3babe3g12/babbebbba",
  "f633bfb733aaff326af6a2efb6af6ab76g12/aefbeaffffff3ffbf3aeaffaaeab72bffbff26bbf337bbf3f",
  "fffffaebbeaa7aff2aeebef26aff32ffe623ffb73ffaff62faa622faaea2ffa62ffffff3fff73ffaafa2fa",
  "a723fbb73effeef2feef2ffffffafabeebfbf732fea66bfbffffaaefafffa62ffaa76ffbb73f2abeaf6fa6",
  "2fffffffbfb7ffbfbfbfaae62f3bb7ff2aaebf2aaf2ffffffffabeaf3ff62f6ea62f2aef222ae662efa6af",
  "6aa7722ae6232aaeag12/3ffb73fbbbfb2aaa6633bf7322aae76faaf3ffffffaaabfab3af6fa2ea6af2aef",
  "23ffe6g10/a773ffa633ffaeb3ffa6bffffff3ffbf3bffafbbffaefffff773ffbf33ffef3ffffffbfffebb",
  "fff63fffef3bffef3f2ae6ffefe6ff6aafff2aa6ff2aaeff6feeffffffffbfb7ffffffffaaa6ff3bb7ff6e",
  "efffafafffffffffaabefffffffffeaefffffff2afe6f2efe6ffefe7f2afe6f2bfeff6efe6fffffff7bff7",
  "faafeef2afe6f3bff7f2afeef2afeffffffffbaffefbfff6faafeef2afeg110/afafeaaffaeaffaffeafaa",
  "eaefaafabffbfbg12/afaaeaffffeabfbffbbfbbfbafaffaffffffafabebffafeaafefefafaffa"]

/-- Packed bitset 23 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask23 : Nat := sunMask% [
  "22ae6afefeeef6aafef2aa6b22aaef26fa6affffff7fff7faaaaea6eeefe33bb7b22aaeb62ebfaffffffaa",
  "abeag12/32affafafeeb3efa63f6fa7726faf322faebg12/3bfb73effeeffffa6333fb7322fae722faf3ff",
  "ffffeaffeba3fff3f2fa6366fef767fe666efe66f6ef7666ee7766eeee77ff77ffffff7fff7fffffff7eee",
  "f6ffffff66eee7g12/eeefefe7ef6eg12/22af6a7eff6ef6af7e22af7bffffff66ff6bffffff3bff7baeaf",
  "faffffff73bf7b22afeb26affaffffffeeafeaefef6ebaefef2faffaffffff2ffa62f7ab76abeaea23fbea",
  "27fa62g12/abaaea6fee66bffbfb23aae327aafeffffffababefa3fff223ea62abaefa26af62fffffff6fb",
  "7627abf326abfa26ff62ffffff3ffb7faeabea3fbb73ffbbfb26abe32fbbf2ffffffaeabeba7af6f2fef62",
  "66aff226ae6f2ffe6fffae7f22af6f22aeefaeffefffffff3bff7fabaeef2aae6f33bf7f33bffff3aeffff",
  "ffffaaafefa3af6f22fe6f26aefffffeeafffaeafefefebbfffbaffaeabffbffffffffbbfbfbfafaeaffff",
  "ffbbfbfbaafaebaafafbffffffeeffeebbffeaaffaeaaafefb62ae626efb62ffffffeaaaebffffff66fa72",
  "ffffff7bff73eaeaeafaaa6273bb7373bff36feef6fffffffeabfae3af6267ea6662aef2f6ee66fefe66ff",
  "ffff66ee6666eeee76fef6ffffff7ffff7efeeeeeeeeee77ff7767eee7g13/eefeee7ef6666ee6666effe7",
  "2af62fffffff7ab7f62fa6263aaea6ffe62ffffff7ffb7bffffff6aae6273bb7373fbf373bbf3fffffffaa",
  "feae3af6262ea626faeff33bf7f2eff6ef6af7ef6af6e2fffeeaefffeffffffbbfffffaafef2eaf6f33bf7",
  "ff2afef22affeffffffafafeee7ef6e2fef6e22effe22aff22efa62f6aa7622aa6632faeaf6fa72ffffff3",
  "bfb73fbbbfb2aaf62ffffff22aae322faf2ffffffaaebeaa3af6222ea6622aef2faafeaeefaeafeaafeeee",
  "efefabaeaaffaeaffffffbffbfbaaeaeaaaaaeabbfbfbaaaafbeeeefeffffffaaabeabbbffbaaeaeafffef",
  "effffff3eff63feaa773aaa633bfbfb3efe67ffffff3bfb73bafaeb3aab633bbb7f3babe3g12/babbebbba",
  "f633bfb733aaff326af622efb62f6ab76g12/aefbeaffffff3ffb73aeaffa2eab72bffbff26bbf337bbf3f",
  "fffffaebbeaa7aff2aeebef26aff32ffe623ffb73ffaff62faa622faaea2ffa62ffffff3fff73ffaafa2fa",
  "a723fbb736ffeef2feef2ffffffafabeebfbf732fea66bfbffffaaefafffa62ffaa76ffbb73f2abeaf6fa6",
  "2fffffffbfb7ffbfbfbfaae62f3bb7ff2aaebf2aaf2ffffffffabeaf3ff62f6ea62f2aef222ae662efa62f",
  "6aa7722ae6232aaeag12/3ffb73fbbbfb2aaa6633bf7322aae76faaf3ffffffaaabfab3af6f22ea6af2aef",
  "23ffe6g10/a773ffa633ffaeb3ffa6bffffff3ffb73bffafbbffaef7fff773ffbf33ffef3ffffffbfffebb",
  "fff63fffef33ffef3f2ae6ffefe6ff6aa7ff2aa6ff2aaeff6fe6ffffffffbfb7ffffffffaaa6ff3bb7ff6e",
  "efff2fafffffffffaabefffffffffeaefffffff2afe6f2efe6ffefe7f2afe6f2bfeff6efe6fffffff7bff7",
  "faafeef2afe6f3bff7f2afeef2afeffffffffbaffefbfff6faafeef2afeg110/afafeaaffaeaffaffeafaa",
  "eaefaafabffbfbg12/afaaeaffffeabfbffbbfbbfbafaffaffffffafabebffafeaafefefafaffa"]

/-- Packed bitset 24 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask24 : Nat := sunMask% [
  "g14/bffeffffffafffffbffffag12/affffaeffffeg12/effffeg26/bfffffffff3fffe3fffff7ffffffeg",
  "17/3fff73efffefffff633fff7fefffef3ffff7g10/eg18/7ffffffeffeffffeffeffffffefeefeg12/7g1",
  "1/7feef6g26/efeg25/7fffffffff7g17/7fffffff7fff7g77/77g40/7g41/7g41/6g17/efffbfffffbg37",
  "/6fffafffffffff2fffefffae7fffffffafaeffbfffefffffff3fff7fffaeffffae6f3fbf7g23/eg10/eef",
  "2faeg11/efafffeffffffffeffefeg12/bffffbfffefag34/efffffffbffeeebffffbg150/7ffff7g16/7g",
  "69/bffffffef2g11/bg12/7fbfffffffff7ffff7g18/7ffeffefbeffffffff2ffffefffffeg17/eg14/eff",
  "f3fbg11/efffafeg11/efffffffff7fffffag11/6ffef6ffbfffffffffbffefffffef6ffffffbffff3ffff",
  "ff2faff2g12/2ffefaffffffffefffffffff3ffef6ffbff3g123/eg17/e67g10/7fffffef7fef677fff7ff",
  "fefeg17/efffffff7ffff7g16/eeffff76g29/7g10/77g17/7g10/eg11/effffff7ffffffbffffbg14/bff",
  "fbffe63ffffff3fff73ffeeffffffff7fff7feffeef2feef3ffffffffefeg138/bfffff7g24/7ffffbffff",
  "fb7ffff77g11/7ffff3g46/7fffffffbffeffbfff7fffffff3ffff3fffefbbffeefffff7fffffff3ffff3g",
  "24/bffeg11/eg23/eg24/7fffff7g10/eg262/affeffffffefaefebffffbg12/afaeeafffffabfbfffffff",
  "ffafeffeffffffffeg13/efffbffb"]

/-- Packed bitset 25 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask25 : Nat := sunMask% [
  "g14/bffeffffffbfffffbffffag12/affffeg60/bffff3g30/7fff73efffefffff7f7fff7fffffef7ffff7",
  "g10/eg169/7g82/7g40/7g41/7g107/7g13/bfffffffag15/bg11/3fff7ffffeffffefff3fff7g23/eg13/",
  "3fbeg13/efffeffffffffeffefeg21/efeg34/eg169/7g98/efag11/bg51/effffbfffffffffaffffeffff",
  "feg17/eg50/efffffffff7fffffag11/effefeg42/7feg15/6ffffeffffffffefffffffff3g153/7g11/7f",
  "ffffff7fff7f7g35/7g69/7g41/eg13/bg19/bffffffeffffffffbffffbg18/effeffefeeg10/eg140/bff",
  "fff7g24/7ffffbffffff7fffff7g11/7ffff7g57/effffff7fffffff7ffff7fffefffffeffffff7g12/7g9",
  "4/7g10/eg262/effeffffffeffefeg42/efeffeg22/efffffff"]

/-- Packed bitset 26 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask26 : Nat := sunMask% [
  "g14/bfffffffffbfffffbg17/bg253/efeg65/7g161/7g69/bg37/6g130/eg11/efeg21/efeg34/eg169/7",
  "g21/7g76/efag36/7ffff7g21/efffffeg19/eg17/eg14/eg23/eg11/efffffffff7g44/ef6g36/7ffffef",
  "fffffffefffffffff7g153/77g28/7g31/7g28/6g59/7g10/eg11/eg49/bg31/eeg200/7g11/7ffff7g54/",
  "bffeffbg11/3ffffffffeg12/7g12/7g24/bffeg35/eg41/eg262/eg59/eg25/efffffff"]

/-- Packed bitset 27 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask27 : Nat := sunMask% [
  "g14/bffeffffffbfffffbffffag12/bffffeg23/eg72/3fff7g11/7f3fff7fffffff3g89/7ffff7g64/7g2",
  "9/7g77/7g41/7g41/7g59/efffbfffffbg37/6g130/eg11/efeg21/efeg34/efffffffbffeeeg255/efag1",
  "1/bg14/bg42/eg52/efffffbg17/eg11/eg35/bg18/ef6g18/3fbff3g12/3ffffaffffffffefffffffff7f",
  "feg131/eg17/e6g17/ef7fff77ffff7fffefeg17/efffffff7ffff7g22/7eg29/7g10/77g17/7g10/eg11/",
  "effffff7g34/6fffffff3fff73ffeeffffffff7fff7ffffeef3feef3g10/eg181/7fffff7g11/7ffff7g46",
  "/7fffffffbffeg14/3ffff3fffeffbfffffffff7fffffff3ffff3g27/eg35/eg24/7g16/eg265/efffffff",
  "fbffffffffbg15/eeefffffbffbg14/eg22/efffffff"]

/-- Packed bitset 28 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask28 : Nat := sunMask% [
  "g14/bffeg35/efffffeg54/bg17/eg17/7fff7fefffefffff7f7fff7fffffef3g15/eg293/7g41/7g41/7g",
  "21/bfffffbg37/6g13/afffffffafffffffffefaeffbg11/3fff7ffffeffffaf7f3fbf7g23/eg10/eff2fe",
  "eg11/efafffeffffffffeffefeg21/efeg34/efffffffbffefebg247/bffffffefag11/bg12/7fbg36/eff",
  "effeffffffffaffffefffffeg17/eg20/bg11/eg17/eg15/ag11/effef6ffbg12/efffffef6ffffffbffff",
  "3ffffff2faff2g12/3ffefaffffffffefffffffff7g153/7g11/7fffffff7fff777fff7g31/7g22/efffff",
  "eg29/7g10/77g17/7g22/eg13/bffffbg14/bffffffe77ffffff3ffff3ffeeffffffff7fff7feffeff3fee",
  "f3g185/bffffff7fffff7g11/7ffff7g57/effffff7fffffff3ffff3fffeffbffeffffff7fffffff3ffff3",
  "g24/bg38/eg41/eg265/effffffefaefebffffbg12/bffeeefffffabfbfffffffffbfeffeg22/efffffff"]

/-- Packed bitset 29 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask29 : Nat := sunMask% [
  "g14/bfffffffffbfabffbffbg14/bfeg23/eg11/ebg194/7feeeg15/efeg33/af7g13/7fff6bffffffbfff",
  "7fbfaffeg14/efef3feg11/efffffffffbfffeg21/af7g12/effff6g15/bffeffff7g18/eg22/eg49/bfff",
  "ffffefef3fbfffffbfffffffff7g27/eg130/efefffffffffefeg17/bg27/bfbg10/eg10/beafffeg140/7",
  "g11/7ffff7g16/77g58/7g10/bfffffefafffffffffbfbg11/bfffffbffffff7ffbf7ffffffffefeg13/7f",
  "feg52/bfff7fbg15/7g49/aefeg15/af2g14/bbff3fbff7g12/3ffbfaffffffffebg144/77ffffffbffbff",
  "bffe67g12/bffbef3fbf73ffbf7f7fefeg16/befffffff3ffbf3g23/6g16/efffffff7ffff7fffffeffff7",
  "7ffffff7fffff7ffff7g10/eg11/ef7ffff7g24/bfbfff7fff6effffff3fff73ffeefeffffff7fff77fffe",
  "ef3feef2fffffffffbeg10/be6g23/6g17/6g41/7g23/efffff7g15/e7fffffffbffbg14/bffffffffbff3",
  "fffff3fff7bfffefffffafbg21/bfbfffef7g16/7g10/aff3ffbefffffff3ffbf3bffaffbffbffffff77ff",
  "ffff3ffff3g27/eg29/afffffeeg10/b7g10/b7g10/efffffag11/bg11/bg238/bg12/bfffffbfbg15/aef",
  "fffffbffbffbg21/bg12/efffffff"]

/-- Packed bitset 30 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask30 : Nat := sunMask% [
  "g14/bg15/bg17/bg235/efeg15/eg143/ef7g12/eg20/bffeg23/eg22/eg69/bg37/eg130/eg11/efeg228",
  "/7g21/7g76/efag36/7ffff7g24/7ffeg124/bg20/2g14/bg21/7ffffeffffffffeg163/77g28/7g31/7ff",
  "ff7g23/6g24/7g29/7ffff7g22/ef7ffff7g26/bg15/bg31/eeg200/7g63/7g10/effbg11/3fffffbffeg1",
  "2/7fffffff7ffff7g27/eg35/eg41/eg348/efffffff"]

/-- Packed bitset 31 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask31 : Nat := sunMask% [
  "g14/bg15/bg17/bg235/efeg15/eg143/af7g12/effff7g15/bg129/7g158/eg11/efeg71/afffeg152/7g",
  "22/7g58/7g213/bg20/ag14/bg21/7ffffeg168/bfff77g12/bg15/7f7g34/3g48/7g23/7fffff7g61/bff",
  "fffffefffffffbg27/efffeeg155/e7g58/eg29/eg29/effbg11/3fffffbg15/77ffffff7g32/eg29/efff",
  "ffeg12/7g28/eg356/"]

/-- Packed bitset 32 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask32 : Nat := sunMask% [
  "g26/bfffbffbg14/bg25/eg11/eg195/7g19/efeg54/bg14/bg19/efffeg11/eg50/eg20/bg300/efeg45/",
  "bfbg10/eg10/bfafffeg263/bg29/bg10/eg18/eg143/bfag14/bbg20/bffbfaffffffffeg156/bffbfff7",
  "7g12/bffbg12/7f7g32/bf3g40/efffffff7g23/7g21/eg49/7fff6fffffff3fff7g13/7fff7fffffef3fe",
  "eg12/eg10/bg43/7g65/eg33/bg36/7g10/ag23/bfffffeg29/afffffbffffffff3ffbffbg15/77ffffff7",
  "ffffbg27/eg48/7g304/bfffffbg17/bg56/"]

/-- Packed bitset 33 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask33 : Nat := sunMask% [
  "g14/bg15/bg17/bg25/eg11/eg215/efeg33/eg19/eg15/effeg14/efefffeg11/eg35/bf7g12/eg20/bg2",
  "6/eg80/efeg178/eg11/efeg58/eg282/bg29/7ffffffffeg18/eg124/bg18/ef2g14/bg21/3ffffafffff",
  "fffeg162/e6g17/eg11/7fffefeg17/eg12/7g23/eg24/7ffff7g40/eg13/7ffff7g34/6effffff3fff73f",
  "feefeffffff7fff7fffffef3feef2g10/eg36/eg17/6g41/7g29/7g16/7g43/7fff7g42/7g16/7g10/efff",
  "fffefffffff3ffff3bffeg12/7fffffff3ffff3g27/eg35/eeg11/7g28/eg262/bg20/bg15/eeg55/"]

/-- Packed bitset 34 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask34 : Nat := sunMask% [
  "ffeg22/babffbffbeag12/bfffeeg20/effefffffffbefeeg126/7ffffffefffeg13/eeeeeg24/7ffff7ff",
  "ffff77g17/eefeg19/7ffffffeffeg19/77ff7fffffffbbff7bg18/bfbfef37ag10/eeffefffffffbfffff",
  "ffffefffffffffefeg13/bfbeeg20/bbffffff7g14/7eafeg19/3fbfffffefe7eg23/eg16/bffffffeffef",
  "3fff7fffffff3g21/eg13/7eg139/eeebffbg32/befaefbbfbfbg21/bfffefeg265/bg11/3g14/bff3ffff",
  "ffffaffeg18/7ffffffeg23/eg11/bg10/7ffffff7fffffabfffffeg11/ag46/afbeaf6fbf2ffffff3bfff",
  "3ffbbff3ffff7g12/33fbfafffffffag11/7fff7fefffeg11/bg13/bbffbbg16/bg18/bbg17/bbg28/eg23",
  "/efe7g14/efeff7fff77ffff7f7g34/7fffff7feffffffffeag18/beffeaffffff7ffff7feffffbfff73ff",
  "ffff3fffffbffffbfffffffeffeg13/7efff77ffffffffbg16/eeee7fff6effffff3fff73ffeefe3ffff37",
  "fff77fffeef3feef2g10/eg10/bf7fffffffeg23/efffefefffag23/bfffffffeg21/eg11/bfffffefffff",
  "ffefefag13/afafag15/bfffffbfffbfffff7ff77fafaff7ffaf7g21/bfbf6fef67g32/aebffffff3ffbf3",
  "fffeffbffbffffff77ffffff3ffef3g23/3fffef7f6effffeffeg14/bfffffeg11/bff7g14/7fffff7ffff",
  "fbg11/ag247/aeg16/bfbbffbfbg12/bffaeefffffbffffffbfbbffbffffag29/e"]

/-- Packed bitset 35 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask35 : Nat := sunMask% [
  "g25/babffbffbg14/bg25/eg10/beg183/7ffff7ffffff77g17/eefeg49/77ff7fffffffbfff7g19/bfbfe",
  "f37eg10/eeg46/bfffeg20/bfffffff7g14/7fffeg31/eg23/eg16/bffffffeffef3g47/7eg141/ebg41/b",
  "bfffbg293/bg11/bg17/bffffffffag52/eg11/bg10/7g12/effffffeg11/ag46/afbfffefbf2ffffff3bf",
  "ff3ffbbff3ffff7g12/3ffbfafffffffag163/e7g19/7fff77ffff7f7g42/eg29/effeg12/7feffffffff7",
  "7g25/effeg14/efff7g30/7fff6fffffff3fff73ffeeffffffff7fff77fffeef3feef3g10/eg10/bffffff",
  "fffeg23/efffefefffeg31/eg65/bfbfeg21/bfffbffffffff7ffbfaff7ffaf7g21/bfbf7fef7g33/befff",
  "ffff3ffbf3fffeffbffbffffff77ffffff3ffff3g23/bfffef7f6eg22/bfffffeg11/bg17/7fffff7fffff",
  "bg277/bfffffbfbg15/aeffffffbffffffffbbg38/"]

/-- Packed bitset 36 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask36 : Nat := sunMask% [
  "g25/bffffbffbg14/bg36/bg196/7g83/bg23/bfffffbg60/bfffeg43/7g23/7g253/efefffbg41/bfbg21",
  "/bfffffeg265/bg29/bg163/bfffffffbfaffffffbbfffbfffbffbg17/bffbfafffffffbg163/eg20/7fff",
  "f7ffffff7g34/7g36/bg11/7ffff7ffffffbffff3ffffff3fffffbg29/7g35/7g29/7g11/3ffeg23/bg37/",
  "eg105/eg27/bg11/bfffffffag23/bfbfffeg37/bffffff3ffbfbffffffbffbfffffff7ffffff7ffffbg23",
  "/3fffeg27/bg17/bg17/7fffff7fffffbg283/bfbg15/bfffffffbg48/"]

/-- Packed bitset 37 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask37 : Nat := sunMask% [
  "g25/bfffffffbg43/eg138/7g66/7g47/eg34/bg23/bfffffbg16/eg47/eg77/e7g287/bbfffbg293/bg11",
  "/7g17/bg163/bfffffffbfaffffffbbfffbfffbffbg17/bbg33/eg25/bg89/eg23/eg22/7ffff7ffffff7g",
  "72/efffag11/7g11/3g43/effff7g26/eg26/7fffff7g11/3ffeg33/eg23/efffeg29/bfffffffeg51/ag1",
  "3/bfeg27/bfffff7fff7fffffffffbg29/efe7g41/3ffffbffffffbffbfffffff7ffffff7ffff3g27/efff",
  "eg23/bfffffeg29/7fffff7fffffbg285/bg23/bg17/ag29/e"]

/-- Packed bitset 38 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask38 : Nat := sunMask% [
  "g25/bffffbffbg14/bffffeg23/efffffffbg184/7ffff7fffffff7g17/eg29/eg22/77g10/bffffbg18/b",
  "fffff37g11/eg21/eg25/bfffeg21/bg21/7g31/efeg42/bg11/3g11/bg221/bbfffbg293/bg11/7g17/bg",
  "37/eg23/eg11/bg17/7g71/afffffefffeffffffbbfffbfffbffbg17/bffbfafffffffag47/bg40/bbg17/",
  "bg29/eg23/eg17/efeff7ffff7ffffff7g40/7fefffffffffag19/eg15/7fefffffffff3g25/eg17/efff7",
  "g42/3ffff3fffeff3ffffb7ffff7fffeff3ffef3g55/efffefffffeg23/bfffffffeg51/ag13/bfeg17/bf",
  "ffffffffbfffff7fff7fbfbff7ffaf7g27/ef6g33/afbffffff3ffbf3fffeffbffbfffffff7ffffff3ffff",
  "3g27/ef7g25/bg35/7fffff7fffffbg11/bg268/bffffbg12/bffffefffffbffffffbg41/"]

/-- Packed bitset 39 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask39 : Nat := sunMask% [
  "fffffag19/aaafff6fag15/bfbfafefefeg13/2ebfafffffffaeg25/efbffbg14/66g16/3bfb7fefffefff",
  "fb7f33ff7f22fbef3afbfffffffffaffeff3fffffafbeff6fffff7ff66eefeg14/e6eefef7ff7fffffff7f",
  "ff7fffffff7efef6g31/7effeg13/6ffeafeg22/66ffefffffffbffffbeeeffeg12/22afef36afffffffff",
  "eeafefffeffebaefef6feffeffffffeffff6g12/23fbfag18/bbbbff7fff7ffffffff3eaefb7fffeffffff",
  "afafeff3fff2abebebfffffff6ef63g18/76ebfb36ff63fffffffffbffbeabeb3ffbf3ffbfff36ffefffbb",
  "f3g13/7af6fffefeb76effbfeef6fag17/2aafffaeffefffffff3bff7ffbffef2aff7f3bbf7f3bbg15/aaa",
  "feffbafffaaffff2eeg12/afag12/affafafffbg15/afaeafffffffbg10/bafafbg13/bffeaaffaeafffff",
  "ffeffeaeefbfag18/effafag12/eaeaeafafafafbbbffffbfffffeefefffffffeaffffbafeaefeaeefaeef",
  "ag109/7fff7g18/63bg20/bfffffffafff273bfff73ffffffbffbffffffffafffffffffeaeffa6feffffff",
  "f7faefffeg12/3fffffeefffeffffffbbg10/bfffff33bf7ff6efefbaaffeffffffafaffff7ef6effffffa",
  "aeffef6eff6eefff6g12/b2fafffefaf6ffffff3bfff3ffffff2afff2ffffff33bbff36faf2ffffffaaeff",
  "fffffffeefefeaaeefafffffbfffffbg13/bbffbbffbfbg11/bg11/bfffbffbbbbg14/bbbg32/7g12/7fff",
  "ff7ffe6g11/7ffffeef7fff777fff7f7feg19/efffefefffffffffeff7f6ef7efffffeg19/eg15/7feeffe",
  "feff76fffffff7fffff7fff7fffffffeffeff7eff6feefeff6eff7ffff63bffff3g14/eeff3ffb63ffffff",
  "3fff73ffeafbffffff3fbb7feffeef3feef3g10/efffbf77g14/effag19/eebfef6fe72fffffffffb7ffff",
  "bfffefefff7fb7ff6eaeffeeaf2ffffffffeffff7ff62feeaeaf6fef2ffffe6effefeg15/afag15/b73fff",
  "bfb7ffa7f7fff7feffaef7ffaf7ffffffefffffffff6feffafafffef2ffff6g28/aefffffff3ffbf3fffaf",
  "bbffaffffff7f3ffbff3ffff3g16/6fffffffbffef3f6ef6g20/7bffff6feeffffffffbg14/7ff3fffff7e",
  "ffffafefffffffffaag11/eeg229/aaffafag12/efaafabffbfbg12/affaeafffffabfbfffbfbbffbfaffe",
  "g14/afebafefefffffff"]

/-- Packed bitset 40 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask40 : Nat := sunMask% [
  "g26/abfffffbg17/bfafffffeg14/effaffffffffeg27/bg17/6g17/7fff7fefffefffff7f7fff7fefffef",
  "3g15/eg24/7effeg14/efeefeg12/7g11/7ffef6g32/effeg54/bffffbg48/bg22/7g12/7ffbg58/bfffff",
  "ffffbffbg12/7g22/bffffff7g17/effffbffffbg12/bg16/afefffffffffefffffffffag17/6fefffbg11",
  "/3fff7fffffefffff7f7fbf7f7g19/bfefffafffffffff2feg12/afag12/effefeg21/aeag40/eabffafag",
  "246/6fbg20/bg11/a7fbg14/bffffffffag17/efffffffffaffffeg23/effffffbg25/efffbg13/ag15/ag",
  "11/effff6g15/afffffff6ffffffbffff3g24/bffaf2g26/eeg13/bg14/bfffbffbfbg11/bg38/bg45/7ff",
  "ffffffe7g11/7ffffeff7fff777fff7f7feg43/7ffffffeg35/7fffffeffff76g17/7g10/effffffeg16/7",
  "7bffffbg22/7fffffff3ffff3ffeafbffffff7fbb7feffeef3feef3g10/efffbg128/7g40/7bfffbfb7ffb",
  "ff7fff7fffffff7ffbf7g72/3ffff3fffefbbffeffffff7f7fffff3ffff3g16/efffffffbfffffffff7g53",
  "/7fffffffffeffffffeg272/efaafebffbfbg12/affaeafffffaffbg29/efebbg11/"]

/-- Packed bitset 41 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask41 : Nat := sunMask% [
  "g26/abfffffbg19/eg20/effaffffffffeg63/3fff7g11/7f3fff7f7fffffbg61/eefeg24/7ffff7g78/7f",
  "ffefffffffbffffbffeffeg14/efef3feg11/efffffffffbg40/eg18/bfbfff7fff7g18/eg64/eg17/efff",
  "ffffffbg182/eg66/bg274/bg11/bffbg14/bffffffffag89/efffffeg11/ag48/afffffaf6ffffff3ffff",
  "3ffffff3ffff3g12/3ffaf2ffffffffeg32/bg14/bffffffbfbg11/bg38/bg54/e6g16/eef7fff77ffff7f",
  "7feg19/eg18/7g11/eg35/7fffffeffff77g17/7g10/eg18/7g30/7fff6fffffff3fff73ffeeffffffff3f",
  "bf7ffffeff3feef3g10/eg48/efffffag41/bg23/bg15/efeg15/bfeg21/bff7fffff7fff7ffffeff7ffaf",
  "7g27/eg44/3ffff3fffeffbfffffffff7f7fffff3ffff3g27/ef7g34/eg23/7fffffffffeg281/bbfffffb",
  "fbg15/aeefffffbffbg14/eg30/"]

/-- Packed bitset 42 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask42 : Nat := sunMask% [
  "g25/bg47/bfffafffffffbg31/bg32/bffbg11/bff77ffff3ffbffbffbg39/eg17/efefeg24/7ffff7g35/",
  "eg19/eg22/76g10/bffffbfeg16/3fffff37g11/eg16/7ffffeg11/eg13/bfffeg18/bffbg20/bg18/bfff",
  "ag13/eg27/bbffffbg18/3ffff3g42/7g174/bg10/bbfffbg13/bfffeg275/bg11/7g17/bg37/eg23/eg11",
  "/bg17/3g29/7g41/afefffefff6ffffffbbfff3ffffffbffff3g12/b6faf2fffffffag19/efeg25/bffffb",
  "ffbg32/bbfbg15/bg55/eg17/eff7ffff77fffff7g40/7fefffffffffeg19/eg15/7fefffffffff7g25/ef",
  "ffffffffefffffffefff7g42/3ffff3fffeffffffff7ffffffffeff3ffff3g147/efeg15/efag17/bfffbf",
  "f7fffff7ffffffffaff7ffaf7g27/ef6g33/affffffff3ffbf3fffeffbffbg14/3ffff3g27/ef7g61/3fff",
  "ff7fffffbg11/bg267/bbffbfbg12/bffbfffffffbffffffbffbg25/bg12/"]

/-- Packed bitset 43 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask43 : Nat := sunMask% [
  "g25/afffff7g23/eg17/6fffbfffffffag26/eg19/6eg20/7fefffefffffff77ff7f3effefbg12/effeff7",
  "g11/efffff7ffefeefeg14/eeeefff7g10/7g11/7efef7g32/eg16/6fffffeg22/66g10/bffffbfeg16/32",
  "afffbfag10/eafffffefffffffff6fefffffffffeffff7g12/6bfffbg37/3faeg15/afeg21/eg22/eeffbf",
  "ffff3fffffffffbfffffbfffffbffffbffff6ffffffbbf3g13/7ag16/eefffeg17/6effffeeg10/7g11/6e",
  "ffff7fffff7g18/effffffeg10/eeg55/effffffffbg10/bafffbg16/eg14/effeffeg27/bg13/effeffaf",
  "ffbfbbfffffbfffffeg10/eeffffbafebg121/7g22/6bbg28/afff7f3bfff73ffffffbg11/ag17/effffff",
  "f7feeg22/eeg11/bg16/73bf7fffeffffbbg11/affff7ef7g146/bbfffbffbg32/bbbg16/bbg32/7g12/7f",
  "ffff7ffeg17/eff7ffff77fff7fffeg23/eg11/effffeff7g26/eg15/7fefffffefff7g17/7fffffffeffe",
  "g14/effffffff7ffffff7g14/eeff7g11/3fff73fffeffffffff7fbb7ffffeff3feff3g14/bg127/effffe",
  "g36/73fffbff7ffbff7fff7ffffbff7ffaf7g16/6g55/3ffff3fffeffbffeffffffff3fffff3ffff3g16/e",
  "g39/bffff7g29/3ffffffeffffbg11/bbg261/efbefbg18/afffeffffffbffbfffbfbg25/eg13/"]

/-- Packed bitset 44 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask44 : Nat := sunMask% [
  "76fffcg12/b2f2ff72fef032f0ff73f0f07ef4f437f0f8f7f5f5ffffff32f4f036fff2fffffffafff832f4",
  "f8ffffff7ff5f5g108/76fffeeefcfcffffffe6f6f4e6f6f6f6f7f677f5fd6ef5f4fefcfc77f5f76ff6fff",
  "6fdf476f6f4fefcffeefffc66f4fcffffffeefcfc66fffffaf9fffffffff2f3f122f7f166f5f662f1f12af",
  "1f0f6f3f0bbfff9f2fffa3ff1f033f5f2f2f1ffeafff822f5faffffff66f5f466fffeeafbfaffffffa2f2f",
  "022f6f832f0f0ffffff2af0f026f0f033f1f562f0f032f0f8b2f5ffffffffeafff822f6faffffff66f4f47",
  "efffdfafaffffffffb2f2f13ff6f13ff0f173f1f13af1ff3ff0f133f1f1faf0f932f0f1f2f4f1f3f0fffaf",
  "ff932f4ffffffff77f5f576fffceafff8fffffff7fff522fff022fff062fff02afff026fff233fff162fff",
  "232fff032fff0f2ffffeafff822fff8fffffff6fffceefffdfffff8ffffffaafff0ffffff33fff162fff0b",
  "bfff926fff0bffff962fff032fff032fff0g11/d22fffcg11/4eefffcebf8f8ffffffaafff9ffffffaaf8f",
  "8ebf8f8aafff8fef8f8bbf9f9eefcfcbaf8f8fefcfcfbfdfffafff8aafcf9fffffffefefef6fffcfefcfcf",
  "ffffff6f6f666f6f566f5fee7fcf66ef4f4e6f4fffffffff7fff7fff4f676f6f6f6f4fffefffe66f4fcfff",
  "fff66f5f677fffdeafffbffffffaffff5e7fff5ffffff6efff52afff126fff333fff162fff133ffffbffff",
  "9f2ffffeefffdg13/6fff566ffffeafafaffffffe2f2f062f6f0e2f0f262f0f16af0f0eef8f87ff5f572f0",
  "f07ff4f5f2f6f2f6f2ffeafff866f4fcfffffffffdfdffffffeafffaffffffb3f3f122f6f022fff46af4f4",
  "2af0f026f0f0b3f5f162f2f033f3f132f4f0f6fcffeafff922f4f8ffffffeffcfcf6ffffeefafeffffffa2",
  "fefc23fefc22fafe62fffc2ff8fee6f9fd37fdfd62f8fc32faff76fcfcf6f8ffeafffcg24/eaf8f8ffffff",
  "a3fff032fef022f8f862f8f0ffffff26f8f077fff562f9f832f8f032fcf0f2ffffeffff8f3fcffffffff66",
  "fcf4fefffcfbfcf8fffffffef6fffff6f0faf8f0fff0f1faf0f0fef0f0fbf1f1faf8f0faf0f0faf4f0faf0",
  "fffafff8fafcf8fffffffef6f47ffffdfff9fdffffffaff2f06ff6ffffffff6ff4f43ffff12ff0ff3ff1f1",
  "6ff1f2bffaf83ff4f2fff0ffeffff8affcfcffffffeff4f5effffceefff8ffffffaeffffaefffcaefff9fe",
  "fffaffffffaffff8bffff9eefffcfefffabffffdfefffffffff9aefff8ffffffeefffceffffcebfff8ffff",
  "ffa3f2f0f3f6ff33f0f1ffffff2bf0f027f0f033f1f963f1f47bf2f033f4f4f7f4ffebfff833f6ffffffff",
  "e7f4f4fefffdg18/22f6f0fefcfc76f0f02af0f066f6f4bbf9f9e2f0f033f1f133fff3f2g10/22f4f8ffff",
  "ff66f4f4eefffdeafff9g12/32fff1aafff962fff12ffff1ffffff33fff162fff336fff1bag10/eafff9ff",
  "fff9ffffff66fffdg216/6ffffceffcf8ffffffeffff86ff6f0ffffffeffffcffffff2ff5f07ffff16ffff",
  "43ffff2fffffffff6ffffffff6ff4f8ffffff6ff6f4"]

/-- Packed bitset 45 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask45 : Nat := sunMask% [
  "fffffdg13/2fefffafef9fffefff3fcf9fffcfdf7fefffffdfffffffff6fcfdf6fffbfffffffafffbfafeg",
  "11/dfdg108/76ffffeefeffffffffe6feffeefeffffffff77fdfdfffdf5fefeff7ffdf7fffeffffffff7ff",
  "ef5g12/eefcfdg12/66fffffeg22/6ffff7e2fff3bbfbf3feg11/bffff3ffbf333g10/eafffbeg11/7ffff",
  "7e6g22/eafff9g18/bff9ff7ffdfffffffff2f8f9bafdffffffffeaffffaafefbffffff7efdff7g17/b7fb",
  "f3fffffb3ffff37ffbf3fffbff3ffbf73ffbf3fffbffb6fffff6fff3fffffffefffbbg11/77fff7feffffe",
  "g18/effff6fffff6fffff6g11/7g11/7g17/eeffffeeg11/effffeeg16/aafffbg11/deffff9g11/bfffff",
  "ffbffffbafffbbafff9g11/daag17/efffdg29/9fbfff9fbfff9fefffbfbfffbfffffffbfff9fffffdffff",
  "fffefff9fafff9g121/7ffffeeg10/afffffeg17/abffffa6ffffbbfffff3ffffb3ffffbg12/eg22/7ffff",
  "feeg11/2ffffeffffdfffffff3fffdebfffdffffff7fffff73ffff7ffffdf2g10/eaffffeefffdg11/dg13",
  "3/bfffdbffbfffbfffdfff9fffffdfffffdfffbf9ffbbfbg15/bfffdg24/eg11/effff7fffffdg18/6ffef",
  "77ffff77ffdff7ffcf5g12/effffdfffcffffffff7ffdf5fefffdfffeg17/efbfffaf1fff8f1fffdf5fefc",
  "f7fbf9f3fbf8fffafaf7fbfdf1fffffffafffffafefbfffffffefff77ffffdg12/affaf3fffeffffffff6f",
  "fcf53ffff16ffcff3ff9f37ff9ffbffaf93ffff3ffffffeffff9affcfdfffffffffdf5g108/effffdeg11/",
  "b3fbf3g21/8f1f7fbf33bf9ff6ffffffffbff33fcf5g12/bbfefffffffff7fdf5fffffdg27/efd7ffbf12f",
  "f8f16ffef7bff9fbeffcff3ff9f13ffff3g12/effdg11/df5ffffffeg22/9affff967fff52ffff1ffffff3",
  "ffff363ffff37fff3bbg11/bfff9fffffdg11/dg216/6ffffdeffeffffffffeffffbeffefdffffffeffffd",
  "ffffff2ffdf37ffff36fffff3ffff3g21/cf9ffffff7ffff5"]

/-- Packed bitset 46 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask46 : Nat := sunMask% [
  "g19/3fffffbfefffffeg11/efff7feg17/efff7fffbfffffffbg137/efeffffffffe6ffffeefeg21/efeff",
  "7g20/ef7g37/eg22/6ffff7ffffffbffff3feg16/3fffffbbg10/eeg16/7g29/effffbg18/bffbg15/bfaf",
  "fbbg10/ebfffffbfffbg30/b7fbf3fffffb3ffff3fffffffffbffbffbf7fffffbfffbffb7fffffffff3g24",
  "/77g10/eg18/effffeg11/7g11/7g11/7g17/eeg17/eg22/bbfffbg29/bfffffffbg10/bafffbg65/bg11/",
  "bfefffbfbfffbg25/efffffbfffbg126/eeg16/eg18/bg11/bfffff3fffff3g46/eeg11/6g22/ebg16/73g",
  "11/bg10/eg156/bffffbffbg32/bbg17/bg45/7g27/ef7ffffff7g41/7g14/eg23/eg13/7feg13/eg13/7f",
  "ffffffeg40/affbg20/3ffff36ffeffffffff7ffbfffffeff3ffff3ffffffeg154/bg23/3fffbf37ffbff6",
  "g11/7ffef7g63/effffffff2ffbf3fffeffbffbfbeffeff3ffbff3ffff3g59/bfffffbg11/bg11/bf3ffff",
  "f7fffffbg11/bg238/efffffeffeffffffffeffffbeffeg20/affffbfffffbefffffbg41/"]

/-- Packed bitset 47 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask47 : Nat := sunMask% [
  "g19/bfffffbfeg17/dfff7fefffffdg11/dfffffffbfffffffbg19/dg129/7fefffffeg23/eff7ffff7g15",
  "/ef7g17/dg19/eg22/7ffff7ffffffbffff3g18/3fffff3g12/eg21/7g25/bfff9g18/bff9g15/3fafffff",
  "dfffffffffbfffffbfffbg30/b7fff3fffffb3ffff3g17/73ffff3ffffffbg18/eg17/7fff7g109/eg16/b",
  "ffffbg11/dg17/bg18/bffffbg11/dfbg17/eg33/bg11/bfefffbfbfffbfffffffbg17/efffffbfffbg121",
  "/7fffffeg53/7g23/eg29/eg11/6g41/7g179/bfffdbffbg17/dfffffdffffffffbbfbg15/bfffdg47/dg1",
  "8/7ffef77ffff77fffff7ffdg19/dg17/5fefffdg29/9g11/5fefffffffff3fffffffeg17/efffffffffbf",
  "ffffffefff7fffffdg12/bffafffffeg14/3ffff1fffeff3ffffb7ffffffffeff3ffff3g17/dg138/bbfff",
  "bg23/bfffbf33bg13/bff7ffef7g13/bg15/7g33/efdffffff3ffbf3fffeffbff9g11/9ff3ffff3g27/df5",
  "g61/7fffff7g17/bg247/eg13/bfffeg20/bffdfbfffffbffffffbg28/bg12/"]

/-- Packed bitset 48 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask48 : Nat := sunMask% [
  "77fffdg12/bbfbfffbfef83ff9fffffcfc7ffdfd37fafff7fdfdfffffffbfff97ffffefffffffbfff9f3ff",
  "fefffffffffdfdg108/7ffffeg13/7fff7fffefefffffff7fdfdfffffffffeff77fff7fffffff7fffd7ffe",
  "f6g37/eg11/2fff3fffffffffdf6fffffdfbfdf1g23/3fffdfffffffffefff8g13/6fff4f7fffeg19/bfff",
  "8g12/3bffff3ffbff3ffbf5fffffff3fag21/bfffafffffffffefc7g17/b3fff3fffffb3ffff3ffffffbbf",
  "ffffffff337fff3ffffffbffff3g17/bf3g15/7g109/efffdg12/bffffbffffffbffffdfefffefffffffeg",
  "15/cbafffbbffffag11/dfafffeg11/dfefffffbfffafffffffafffbg11/afffffefbfffbfefffbfbfffbf",
  "ffffefbfffbfffffefffffffefffafafffbfffffffefffeg109/7fffdfeg15/7g13/efffdfffff9f6fff3f",
  "7fff7fffffdg11/bfffffffefffdg13/6fff777fffffeg11/6g17/6fffffbg10/7ffffff7ffff7g12/7g11",
  "/6g34/bbfbfbfbfffffffffdfffdfdbbfdf9bff9fbbbfffbfffffdbbfbf9bffffbfffffffbfff9fbfffbff",
  "fffffffdg27/bfffdbffffff7fffdfffffff7fdfffffdfdfffffdb3fffffffdfffffffffbfffdg25/afffa",
  "fffffff3fff2fbfffbfffdfcf6fffeffffff36faf377fff577ffff3bfbf13ffef2f3fffffffff8f3g11/6f",
  "ff4fefffcfffffag17/8fffff8g11/5fefffbfffff1fffff4fefff9g13/efffffefffafffffffefff57fff",
  "fdg12/bffbf3fffeg11/efd3ffff1fffeff3ffff97ffff7bffaf93ffff3fffag13/dg125/efbfffaffffff",
  "b3fff3fbfeg21/7fbfbf3fffff7fff6fffbff7ffff7g13/3g13/ef6fffffdg27/efdfffcff3ffdf17ffef7",
  "bff9fdfffff5fffbf13ffff3g17/dfffffffffef5fefffffeg17/ag11/6ffffbg11/bffffff7fffff7ffff",
  "bg256/efffefbg11/ag17/eg11/bfffffbg11/bfffffffffeg13/bg11/e"]

/-- Packed bitset 49 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask49 : Nat := sunMask% [
  "g25/bfeg23/efffffdg19/efffffffbg135/eg13/7fff7fffefeg21/eff7ffff7fffffff7fffd7ffef6g37",
  "/eg11/afffbg11/7g11/1g23/3g13/efffcg17/4g25/bfffcg18/3ffbff7g36/bfffag11/cg18/b7fff3ff",
  "fffbbffff3ffffffbg10/73ffff3ffffffbg24/7g15/7g109/eg16/bffffbg11/dg29/cbafffbbffffbg11",
  "/dfafffeg13/efffffffffafffffffafffbg11/ag11/bfefffffbfffbfffffefbfffbfffffefffffffefff",
  "efafffbg11/eg109/7fffdg17/7g23/dg11/7fffffdg19/efffdg25/eg11/6g41/7g29/6g149/bfffdbg20",
  "/dfffffdfffffffdbbfffffffdfffffffffbfffdg25/eg40/7efef77ffff7ffffff7ffff5g17/dg17/5g11",
  "/ag35/5fefffffffff3fffff4fefff9g13/efffffefffafffffffefff7fffffdg12/bffbfffffeg14/3fff",
  "f1fffeff3ffffb7ffff7fffaff3ffff3g17/dg125/efffffaffffffbbfffbfbfeg27/bfffff7fff6fffbff",
  "7ffff7g13/bg15/6g33/efdffffff3ffff1fffeffbff9fffffff5fffbf13ffff3g29/5g25/bg16/bg11/bf",
  "fffff7fffff7ffffbg256/efffefbg11/ag35/bg35/bg11/e"]

/-- Packed bitset 50 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask50 : Nat := sunMask% [
  "g25/bg25/ag25/eg11/bg126/7g50/eff77fff7fffffff7g47/eg11/6fffbg65/ag47/eg75/efe7g65/bg2",
  "2/bg127/eg16/bffffbg42/beffffbffffbg31/efffffffffefffffffefffbg19/bfffbfefffffffffbfff",
  "ffeg11/eg11/ag17/eg131/7g23/bg11/7g181/bg16/bbfffbfffbffbbg16/bg16/bg43/bg89/eg41/efff",
  "f7ffff7ffffff7fffff7ffff7g41/ag17/ag17/7g17/6g42/7g17/bffbfffffeg23/eff3fffff7g11/bg15",
  "4/affffffb7fff3fbfeg27/3fffff7fff6ffffff7ffff7g27/efeg42/bffffbfffeffbffbfffffff7fffff",
  "f7ffff3g27/efffefffffeg17/bg16/bg18/7fffff7g265/eg13/ag35/bg47/e"]

/-- Packed bitset 51 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask51 : Nat := sunMask% [
  "119e41f89fcdffffff101d5170fcc1101ef110dc73591cd1115f553a1cf9ffffff125c4f141c41fffffff8",
  "dfe9511c419c9fdf121d41888f89f99f8dffffff000f01600f01f00ff5108f63f90f11004f11ffffff000f",
  "0f0a4f0f101f05ffffff888f89a1ff01a88f99004f81000a01f89a8dffffff000901226a23000bff048923",
  "fb4911004f91289ff9f0082f02080f180c01ffffffaaafab00096988889ff00901f22af3aebeg14/333bf3",
  "26faf322eff33b3bf3f66ff7afbafb222aff622affba2ef3ffffffaaaffb222af3aaaafb6feff7000a01aa",
  "faafffffff115911244801f00aff008c234d6c55804f113919ff00080f8a888f988c89ffffff888f8d0108",
  "0188c8dd20ff03080a09899f8dffffff000b01284803020af1ffffff4989131f7f11f8f8f901081f222e2f",
  "109c01ffffff988f890088018f889f40090ff00ff7889f8dffffff000f81f00f89000ff1028fa3b91f9328",
  "6f936cfffd000f8f222faf544fc5ffffffaaafab120fc1f98f99000ff1000a01989a8dffffff000901ffff",
  "fff11bf1018823090811004f116c5cfd00482f02080f100c01ffffff889ffd44fc478888d9g115/c4ef5ce",
  "defdffffff4c4ff5ee5ef7cc4ef54fcef74dcef5ffffff7d5ffd6e4eff6e6effdc4ef5ffffffcccffdec4e",
  "f5cccffd4c5ff700fa0b88fa8dfffffff0f90120fc0122faf300f8238bf8992fff1328f8f910f88f02f80f",
  "90fc01ffffff88ff8944ff458ff89d40ff01300a11a8fa8dfffffff0090f644c45111bf31f9933094813f8",
  "4f1ffc18f900580f0f084f988c8dffffff8c8f8f800a01888999020901g108/100a0dg12/1f0d0d208f0d4",
  "f4efd44ccefffffff444f5db919fd44fc4f02080ff22e2fffffff888fadffffff8988dd00090d444f45889",
  "acdffffff0f2fc720fc45000af511d9770908dd034f552818fd04f94f8f2c5g14/88fcd0008458889dd001",
  "94f800a0f88da8dffffff45fdc5ffffff008af1008f23cd4c55004ff5f81ff98f888fffffff100f01fffff",
  "faf8ff9020881888a9b544d4510fa11989b9dffffff01c90370cf01ffffffc888af09883102cf1f2898f90",
  "0880f02880f108f21ffffff88ff8988f889888a9900890100fa41aabeafffffff400b09240b0144cef7008",
  "af32b2a7300ff11a99eff000affffffff98aef9ffffffc88fa9000e01a88a99fffffff88a89ddffddfffff",
  "f00090fffffff0f0ff1f0882f090811205ff13818f96f6f6f9b99ff10fc05ffffff8f8f8900080f8888990",
  "04d01f18a01889a8dffffff45ff45ffffff028ef5008a23098a1144cf5d299af9028a0f028a0f118e11fff",
  "fff88afff75df5f888a99008b03654ff58f9fafffffff236f23250f31030fff01ff2b8f9fb9ffffff391ff",
  "9050f2f238f2f110f23ffffffa98fa9898ff98b8fbb010ff1g108/208a4fa89a8dffffff281901200c0fa9",
  "8af9208823298f31204f113919f931191f22080ff20c09ffffffa88f99284f01a8889920f9090f3e01af9e",
  "8fffffff4f1d032f1c81ffffff4fdf670f1c158fff992f3efb0f1c0f0f1c0f3f3e27ffffffcfffcf0f5c2f",
  "ff9d99ffffff"]

/-- Packed bitset 52 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask52 : Nat := sunMask% [
  "111e41f89fcdffffff101d5130fc41101ef1109c73191c51115f513a1cf9ffffff121c4f101c41fffffff8",
  "9fe9111c41989fdf121d41888f89f99f8dffffff000f01200f01f00ff1108f23f90f11004f11ffffff000f",
  "0f020f0f101f01ffffff888f8921ff01a88f99000f01000a01f89a8dffffff000901222a23000bff008923",
  "fb0911004f11281ff9f0082f02080f100c01ffffffaaafab00092188889ff00901f22af3aabag14/333bf3",
  "22faf322aff33b3bf3f66ff7afbafb222aff222aff322ef3ffffffaaaffb222af3aaaafb6f6ff7000a01aa",
  "faafffffff111911200801f00aff0088234d6c55004f113919ff00080f8a888f988c89ffffff888f890108",
  "0188889d20ff03000a01899f8dffffff000b01200803020af1ffffff0909131f7f11f8f8f901081f222a2f",
  "101c01ffffff988f890008018f889f00090ff00ff3889f8dffffff000f81f00f81000ff1028fa3391f9320",
  "6f936cfffd000f8f222faf544fc5ffffffaaafab120f81f98f99000ff1000a01989a8dffffff000901ffff",
  "fff11bf1018823090811004f116c5cfd00082f02080f100c01ffffff889ffd44fc47888899g115/c4ef5ce",
  "defdffffff4c4ff56e5ef74c4ef54fcef74d4ef5ffffff7d5ffd6e4eff6e6eff5c4ef5ffffffcccffd6c4e",
  "f5cccffd4c5ff700fa0388fa8dfffffff0f90120f80122faf300f8238bf8992fff1328f8f910f80f02f80f",
  "10fc01ffffff88ff8944ff458ff89d00ff01300a11a8ba8dfffffff0090f644c45111bf31f9933090813f0",
  "4f1ff818f900180f0f080f988c89ffffff888f8f000a01888999020901g108/100a0dg12/1f090d200f0d4",
  "f4efd44cc6fffffff444f5d3919fd44fc4f02080ff22e2fffffff888fadffffff89889d00090d444f45889",
  "acdffffff0f2f4720f845000af5119977090855034f552818fd00f94f0f285g14/88fcd0008458889dd001",
  "94f000a0f889a8dffffff45fd45ffffff000af1008f234d4c55004ff1f81ff98f888fffffff100f01fffff",
  "faf8ff9020801888a9b544d4510fa11989b9dffffff018903308f01ffffff8888ab09883102cf1f2898f90",
  "0880f02880f108f21ffffff88ff8988f889888a9900890100fa01aabaafffffff000b01200b01444ef7008",
  "af32b2a3300ff11a99aff000affffffff98aef9ffffff888fa9000a01a88a99fffffff88a89ddffddfffff",
  "f00090fffffff0f0ff1f0882f090811205ff13818f96f6f6f9b99ff10fc01ffffff8f8f8900080f8888990",
  "00901f18a01889a8dffffff45ff45ffffff028af1008a23098a1144cf55299af9028a0f028a0f118e11fff",
  "fff88afff75df5f888a99008b03654ff58f9fafffffff232f23210f31030fff01ff238f9fb9ffffff391ff",
  "9010f2f230f2f110f23ffffffa98fa9898ff98b8fbb010ff1g108/200a0fa89a8dffffff20190120080fa9",
  "8af9208823290f31204f113919f931191f22080ff20c01ffffffa88f99200f01a8889920f9010f3e01af9e",
  "8fffffff0f1d032f1c01ffffff4fdf670f1c118fff992f3efb0f1c0f0f1c0f3f3e23ffffffcfffcf0f1c2f",
  "ff9d99ffffff"]

/-- Packed bitset 53 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask53 : Nat := sunMask% [
  "7fff5g13/7b3fff7dffdfff7ff7ffffff5b5dffbf7f77g12/db5f5ffd3g10/bdfff591d5fdd9fdf5f5d7ff",
  "fffddffbfddfffffff73fff7f1f5dff3fff559ffffb3ffff5ff5g14/b5f5ff13f5dfffffff9bfddf1ff5ff",
  "99fdd5f5fff7ffff5g12/7fffff7g16/7ffffffdffff77ffffdg17/5g12/5fffffdg14/bf7bg20/bfffffb",
  "ff3ffff77ffbf7fffffffffbg11/bg14/bfffff3ffbfffffbff7fffffbffb9dg19/dffdg13/ddfddg26/db",
  "f9dffffff9dff9d9db99fdffdddffff9fbffbffbfffbfffffffffbfff7f7f37ff3bg10/bbb7bfffbffffbf",
  "fffffffb73f3fffbf37ffffffbfbfbf37fb3g128/dbbfdfffffffb3bg10/3bf7fffffffd39f5ff7ff7fdfd",
  "fdg14/7g10/9bffdfffffff9bffdg225/b1ffdg14/bg10/bffffff7ffbf99fffff1ff9fdfffffffffbfb1f",
  "ffff5g14/dff7ffff99fffff1f3fff1fffff9g31/5fff9fff5f1g13/bf3f7fffbf9fffffff9f9f9fffffff",
  "dfff9f5f5f1g112/bfdg14/3fbffd9f3dffffffffdg16/dfbfdffffffff1f3g15/9fbdfffffffdfbddfffb",
  "1fffff77g14/7fffffff77ff7ffffffff7g10/77g14/7f7g21/7f7fffffffff7b7fffffdffddfddg24/55d",
  "fffdd5ddddfdg22/57fddg12/d7ffdg13/7fff15fddbddffffff73fbfffddf75fffffffd9bff7999bdf3df",
  "1g14/39b1g20/9f99fffffff7fd9ffbffb57g12/77fbbf7d7b35ffffff15dbffffffff91ff17b9g17/9g16",
  "/19ff1g20/dfffdffffff733bg15/59bffdbfff5f37ff779fbffffffffdbfffff5g12/9ffd591bffffffff",
  "5f5ffffffb9g31/dd9fbff9bb9dffdfffbbfbg11/bbff9bf9g14/dffdfffffffdfdb9g221/dg21/7f7g11/",
  "7ffffff5fffffffffdg10/5d5fff7f5ffffffffdfffdff7f7ffddffdfffddfbfff9fbfffbfffffff7fffbf",
  "fffdf7ffffff5ffff7ffffff9fff9f3g11/dffdg20/1fffbffffd9fffffff"]

/-- Packed bitset 54 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask54 : Nat := sunMask% [
  "g28/dfff7ff7g32/5f5fff3g16/d1dg33/73fffff7f7fffbg16/5ff5g15/7f5ffd3ffdg19/dbfdd7f7g56/",
  "7fffffdg17/5g36/bg83/3g11/7fffffbffbg24/dg44/dffdg13/bfbbffdffddfffffffbffbffbg13/bfff",
  "ff7f37g18/bfffbffffbffffffffbf3f3fffbf37g12/bffb3g128/dbg11/3bg10/3g20/7fdfffdg37/dbff",
  "dg277/dfdg33/dfffffffbg76/3f7fffbf9g19/dfff9f5f7g114/bg16/3fbfff9f3dg25/dfffdffffffff1",
  "f3g26/dfbfdffff7g21/7g11/7g20/7g14/7g23/7g23/dg41/dg22/d7g37/bffddfffffffff77fbffffff7",
  "5g20/dg16/79f1g20/df9bg16/bg17/bbfff7b37g43/dg16/3dff3g20/dg10/77fbg27/77ff77dfbffffff",
  "ffdffffff5g18/7bffffffff5f7g353/7f7g39/5d5fff7f5g15/7f7fffdffffffdffbfffbfbg15/bg25/bf",
  "ff9fbg11/dg33/bfffffff"]

/-- Packed bitset 55 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask55 : Nat := sunMask% [
  "g19/b3ffffdffffff7g17/7f77g14/5fdffd3g16/ddddfffffffff5d7fffffffffbg10/73fff7f7fffffbf",
  "fffdbg10/5ff5g14/b7fdff93ffdfffffff9bffffdffdff9bfddff7ffffffff5g42/dffff7g23/5g12/dg2",
  "3/bg29/bg47/bfffffbg11/7fffffbfff9g20/dg47/dff9fffffff9dff9f9dbd9fdffddg33/7ff7g27/bff",
  "fffffff7bfffffbff7g145/dbbfffffffffb3g11/3g17/7ff7fdg18/7g10/9bg10/bbffdg255/bg21/9fdf",
  "ffffffffbfbg21/dfffffff9ffffffff3fff9g63/7fffffbf9fffffff9f9f9fffffffdfff9g135/bfffffb",
  "g41/bfbg15/bg12/bg13/7g14/7ffffffff7ff7g20/7g14/7g36/bg10/dg29/dg11/dg23/7ffdg30/7fff9",
  "5ffdfffffffff7ffbfffffff5ffffffffdbg10/dg17/9f9g22/d9g141/3bg16/9g14/77ffbffffffffdg19",
  "/9fffffdfffffffff5f5fffffff9g31/dddg11/dfffbbfbg15/bbfbg14/dffdfffffffdfdbbg221/dg21/7",
  "g47/7f5ffffffffdg12/dffffffdffbfff9fbg11/7fffbffffdf7ffffffdg11/9fff9f3g11/dg23/9fffbf",
  "ffffbfffffff"]

/-- Packed bitset 56 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask56 : Nat := sunMask% [
  "ffff7g47/77g37/bg35/77fff7f7g22/7ff7g15/7ffff77f7g142/bffbg29/bg32/bg38/bg107/bffbg20/",
  "7f7ff7g18/bffffffffbffffffffb73fffffbff7g12/bg133/bg10/b3g32/7g20/7g22/bbg229/7g47/7ff",
  "bg11/bg31/bg12/3g47/3g15/7fffffbfbg23/bg135/bg47/bfbg41/77g47/7g14/7g36/bg76/7g33/7fff",
  "f7g33/bg28/bbg165/3fbg27/3fff77bfbg15/7g17/bg19/bbg33/bfbg13/bbfbg11/bbffbbfbg273/7g47",
  "/7f7g31/bfffbfbfffbg11/bffffff7g18/bfffbg41/bfffffbfffffff"]

/-- Packed bitset 57 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask57 : Nat := sunMask% [
  "g28/dg24/7g16/7ffdg17/dffdg37/7f7f7g20/5ffdg15/7f7fffff7g14/dffdffdffddg30/7g29/7g189/",
  "dg47/dg14/dffdffffdddg30/7f7f7g39/7f7fffff7g146/dg45/7fdfdfdg37/dg278/dffdfdg12/7fffff",
  "7g14/dg26/dg39/5fdg15/7f7g25/dfffdg141/df7dg25/dfffdffffffff7g28/dffddffffdg54/7g61/dd",
  "g41/dg22/57g41/dg20/5g20/dg42/dg129/dg41/77ff7fdg35/dg366/7f7g28/dg10/7f7fff7f5g21/dff",
  "dfffdg29/df7g22/dg46/dffffffff"]

/-- Packed bitset 58 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask58 : Nat := sunMask% [
  "fffe5bg13/2ff7ff8fefff0fefff0fd73fdfcf7f3ff77fafcfffffffff7ffdff4fcf3fffffffafffbg10/d",
  "ff6fd5fffcfd9ff9fcfffffff733f7b6f4ffdf00ffdf08ffbfb6f7b00ff5bffffff400f4f3b5fdf181ffdf",
  "ffffff88fe9a9ffe9f88fd9f24fc97f4edffc9acfffffff62fbef6a6ef7400bffd599f7fb49dfc8ffdf6cf",
  "ffff008efffffff5f0cf5g12/ef8dffc988fff06fcdfffeffafbeg14/7f3ff36ffef72feff33f3bf3fffff",
  "ffffag10/bbffbf2effffffffafaffbafaefbefaaff6fefff2ffe59eeffefffffff777f776c4ff1f22ffff",
  "fffff4d6c5fc5ff57g12/bbd9dfbafcfbffffff888fcda9fcf9e8f9dd20ff4f3f7ff9g12/777ff37d7ff31",
  "73ff1fffffffdb9ff9ffff7fdf9fbdd39ff377fff3fbdf1ffffff9dbffbbdbdffdfbdg14/ccdg16/cffff4",
  "64fff46cffffdffff6cffff6cffff676fff777g15/eeffffffcffffddfff544fffefcffdfc9fffffffffea",
  "affbfffffff99ff9898fffffffffaffffbecfffff8cfffffffff988ff9ffffff999ffdfdffffc88ff9g222",
  "/2ffeff8cfafffffffff6fbff68feffffffff54fcff9bf8ff2fffff28f8ff50f8ff33fbff9ffcg14/edfff",
  "feff8ff6fffff3f5f5fafffefffffffff2fffffffff3fffffff9f7f2f4fdg13/7f5fcf7f5fdfbf9fffffff",
  "ffaf8fcfffffffff9fdg115/bfefddg14/afeff99ffdffffffdcceffffffffddffdfbdfdffdcfccfbf9g15",
  "/988ffdffffffd99dddffffff6f4f5dafdbdfffffff6f6ff76ffef56ffef5ffffff2fffddafffd72fffff7",
  "ff95fbf7dg16/cfddffccffefdfdd2f595fbf5e5f9fdacg19/389af11f9f73dd5c579afffffafffbdff8cf",
  "ffffff181ff1ffffffbfdff9bbbeebda9adfffffff3ffef9bfdfffffffff6ffbffffcfffffffffeff8ff2f",
  "88f12fffff3ff9fbffffffbf9bff3f8ff3ffffffbffff9affcfdffffff2fd9g113/efbfdffdfffffff63fb",
  "6g20/dff5173fff379f9fb6fff6ffff9ff51fcf5ffffffcfffc9e9fcefd9ffd9f1ff69ffdfd9g16/efffff",
  "ff02cef5528ff30b8af1f6ffdfabfafb6faaef379bdf33aff3g14/dfffffffff02cbebffffffffbfefffff",
  "fff36f63fd3ff1f36ffff5ff7bffbff9g11/bf73ffffbfffff9ag10/9bff9fbaff9fbaffbf9fff9g110/df",
  "dg13/7fff777f7ffffdfffdf5dd77fddffdf5fff7ffffff7d5d5ffffffff75dfdfffffffddfdffddffdfdd",
  "ddf77ff7f2f7e5baf9ecfffffff6f3f6b6f1ef3ffffffcfdf77ff1ed78fffdb2ffffb6f1c4f3f1g15/cfff",
  "cfffdcefff9fdbffffff"]

/-- Packed bitset 59 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask59 : Nat := sunMask% [
  "g19/3g17/7ff77g10/77g13/7fffff7g11/bg20/7fffffffffbg10/73fff7f7g10/7bffffb7f7ff3ff7g11",
  "/7ffb7fffff3g10/bbffffbfffffbbffff37g117/bg29/bffff77g41/bfffffbg11/7fffffbg65/bbfbg14",
  "/bbffffbbg35/77fffff7fffffbg12/bg11/bfffffffff7ffffffbff7g146/bg10/bbg11/bg65/bg231/bf",
  "fbg14/7g11/7ffffffbfbffffffffbbg10/bbfbg29/bffffffff3fff7g37/7g25/7fffffbfffffffffbfbg",
  "129/bg19/bfffffbg27/bg11/bfbg15/bfbg25/7g48/7g10/7g41/7g45/7g29/7g33/3fffffbg11/7ffbg2",
  "0/7ffbg20/bfbg21/bg11/7ffbg131/bg24/77fffff77ffbffffff7g41/7g39/bffffffbffffffffbbfbg1",
  "1/bfffbbg27/bbfbg21/3g17/7ff7g20/7fffffbfffffbg11/bg11/bg144/7g10/7g35/77g28/7ff7fbfff",
  "ffbfbfffffffff7fffff7f3g13/77ff7ff7bfffff3fffffffff7fbf3g29/bfffffffff"]

/-- Packed bitset 60 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask60 : Nat := sunMask% [
  "fffffbg13/2fffffafefffffefff6fffbfffefff3fffffag17/6fffbfffffffafffbg36/77ffff6g12/6g1",
  "0/26g10/67ffff3fffffbeg11/eg17/6ffff7ffffffefeffffffff66ffffeefefffffffff7g16/7eg19/ef",
  "7g12/eg12/eg39/7affff3bffff3g24/bg11/affffbaffffbffffff6fffffaffffbg18/6g41/bbfbg14/ab",
  "ffffabfefbg17/bg13/7fffbfffffbfffff3fffffffffbfffffff7fffbfbfffbfff7fffffffff3g11/bg24",
  "/eg18/effff6fffff6g11/6fffff6effff67ffff77g16/eeg17/6g22/eafffbg12/ag11/affffbeefffffb",
  "g10/bafffbg246/3fffffeefag11/bffebfefffffffffefeffbbfaff2fffff2afaff73fbff33fbffbg35/3",
  "fffffeg23/bg11/2g17/7g23/ag156/bg40/bg17/bbg46/7fffff7ffeg19/7ffffff7g32/eg23/eg23/eff",
  "fffff7fffff7fefffffefffffffefffffffffefff7g15/eg14/3ffffbg12/6ffbg14/effeff3ffff32g17/",
  "bfffff3ffff3g11/bag11/bg118/bg15/bg25/3fffff37ffbff6g11/7ffeffffffffeffffbfffeg19/bg24",
  "/effeff7ffff32ffbf3ffffffaffafb6ffeff3ffbff3ffff3g24/3g34/bfffffff7g21/bf7g11/bg11/bff",
  "fbfffffbg228/affffbeffeffffffffeffffbeffefbffffffeg11/affffbeffffbeffeffbg26/eg14/"]

/-- Packed bitset 61 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask61 : Nat := sunMask% [
  "g19/3fffffeg23/bfffffag11/7fffffeg286/2ffff7fffff7g24/bg17/ag11/6fffffeg23/eeg16/effeg",
  "20/bbfbffbag29/eg23/7ffff7ffff73g14/bffbffff7g12/37fffffffff7g12/bg125/eg17/ebg16/ag11",
  "/afffffeeg17/eg250/7fffffeefag33/bfaff2fffffaafbff7efeff33fbg38/7fffffeg23/bg11/6g17/7",
  "fffff7g215/bg47/eg17/7ffeg14/7g17/7g32/effffffff6g50/efffffffffafffffffefffffffffbg17/",
  "bfeg14/7g17/effbg14/effeff7fffff2fffff3ffbffffffffbffbg20/affeffffffffeg132/3g27/773ff",
  "f77bffff6g11/73fff7g12/ebg11/7g49/bfffeffffbbfbfffffeffbffbffbbg29/eg33/7fffffff7g292/",
  "effeffffffffefffff6ffef7ffffffeffff7ffffffafffff6fffff6ffeffbg41/"]

/-- Packed bitset 62 in the quad geo2r06pos y certificate. -/
noncomputable def certificateQuadGeo2R06PosYMask62 : Nat := sunMask% [
  "ffff7g14/eff7ffefffffbg20/77fag17/eg253/efffffeg14/7ffff7ffffff3ffff77ffbf7g21/bg20/bf",
  "fefffffaffffffffbg24/eeg18/eg20/bffbfffeg19/efffeg12/7g17/7fffff7ff7f73g11/bbfffffff7f",
  "ffbfffffffff77fffffbff7g145/ebg11/eg10/bbg15/bffffffeg41/aag225/3ffefffefafffffffff6ff",
  "fffefeffffffff7ffffffbfaffbfffffbbfbfffffffff3fbfffffeg23/affffffff3fff7g37/7g25/7ffff",
  "fbg141/bfeg19/eg15/eeg14/bg11/bfbg41/6f7g15/efff7ffeg14/7g23/bf7g23/eeg11/bffff7eg40/7",
  "efffffffffeg18/7g18/eeffffeffffffff3g38/aff7fffffbg17/bfbbg20/bffeg11/bg131/b7g23/77ff",
  "fff77ffbg17/eg17/eeg50/eaffffbbbffffffffbbfbffffffffbffbfffbbg28/eeg22/76f6ffffffff77f",
  "fff7ff7g51/efffffeg143/7g10/7ff7g32/77g33/bffeffffbeg12/ef7f7ef7g11/7ffbeffbfffff7g11/",
  "bf3g39/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R06PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R06PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R06PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R06PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R06PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R06PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R06PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R06PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R06PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R06PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R06PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R06PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R06PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R06PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R06PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R06PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R06PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R06PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R06PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R06PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R06PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R06PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R06PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R06PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R06PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R06PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R06PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R06PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R06PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R06PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R06PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R06PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R06PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R06PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R06PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R06PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R06PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R06PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R06PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R06PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R06PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R06PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R06PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R06PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R06PosYMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R06PosYMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R06PosYMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R06PosYMask47
private noncomputable def m47 : Nat := (sunMask% ["g2592/"])
private noncomputable def m48 : Nat := (sunMask% ["g2592/"])
private noncomputable def m49 : Nat := certificateQuadGeo2R06PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo2R06PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo2R06PosYMask50
private noncomputable def m52 : Nat := (sunMask% ["g2592/"])
private noncomputable def m53 : Nat := (sunMask% ["g2592/"])
private noncomputable def m54 : Nat := (sunMask% ["g2592/"])
private noncomputable def m55 : Nat := (sunMask% ["g2592/"])
private noncomputable def m56 : Nat := certificateQuadGeo2R06PosYMask51
private noncomputable def m56c0 : Nat := certificateQuadGeo2R06PosYMask52
private noncomputable def m57 : Nat := certificateQuadGeo2R06PosYMask53
private noncomputable def m58 : Nat := certificateQuadGeo2R06PosYMask54
private noncomputable def m59 : Nat := certificateQuadGeo2R06PosYMask55
private noncomputable def m60 : Nat := certificateQuadGeo2R06PosYMask56
private noncomputable def m61 : Nat := certificateQuadGeo2R06PosYMask57
private noncomputable def m62 : Nat := certificateQuadGeo2R06PosYMask58
private noncomputable def m63 : Nat := certificateQuadGeo2R06PosYMask59
private noncomputable def m64 : Nat := certificateQuadGeo2R06PosYMask60
private noncomputable def m65 : Nat := certificateQuadGeo2R06PosYMask61
private noncomputable def m66 : Nat := certificateQuadGeo2R06PosYMask62
private noncomputable def m67 : Nat := (sunMask% ["g2592/"])
private noncomputable def m68 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [62, 63916, 22294, 31762, 102057, 22308, 7014, 127110, 108762, 50349, 158454, 188724, 172723,
    44323, 137414, 120543, 188241, 78727, 59398, 86151, 31914, 76904, 30895, 41995, 22595, 7105,
    78549, 173949, 84405, 34004, 127338, 40519, 42036, 7130, 63846, 17091, 17966, 22821, 23165,
    31987, 32073, 120788, 18074, 22863, 184615, 7731, 18028, 50956, 25874, 141753, 188655, 78811,
    96124, 7263, 91680, 1384, 81366, 78580, 157036, 7717, 18211, 45094, 27974, 45236, 29602,
    59472, 134144, 141083, 220846, 8388, 248509, 7941, 168811, 125164, 167799, 50624, 71023,
    198061, 34168, 182960, 168942, 44759, 175870, 45075, 141238, 234066, 124977, 170152, 65160,
    19575, 22952, 102184, 164042, 189753, 106622, 237570, 17775, 84594, 127166, 513, 7909, 51313,
    987, 179216, 65944, 60295, 28950, 17808, 147522, 178384, 120775, 66652, 188292, 175824,
    155681, 66261, 91638, 60148, 31848, 45263, 189851, 60087, 129395, 170101, 19646, 102476,
    174581, 108955, 150929, 113380, 222658, 99008, 219148, 73333, 92119, 2300, 127837, 9257,
    70776, 45549, 32243, 61302, 103022, 85853, 19621, 52414, 31684, 214462, 78020, 60810, 127772,
    1516, 73477, 198770, 26443, 121192, 138304, 157282, 45701, 159786, 79761, 138347, 51745,
    106553, 142137, 196920, 108097, 218378, 32132, 137487, 206454, 25750, 73261, 197553, 87740,
    103033, 167360, 125241, 134457, 1555, 141875, 213207, 121824, 107212, 66317, 45335, 170308,
    2947, 180893, 164446, 19133, 194066, 172923, 8894, 19755, 77233, 170356, 215953, 170413,
    185013, 26131, 77968, 184496, 185297, 84969, 32578, 3262, 43669, 34863, 185382, 146983,
    121977, 31384, 213295, 109013, 211230, 152158, 195181, 218645, 175708, 3976, 108119, 91016,
    173006, 179563, 127708, 202053, 54176, 26932, 87472, 11671, 125844, 18835, 66622, 38874,
    31593, 126901, 86504, 120907, 194667, 193642, 2790, 128844, 125463, 61401, 46437, 32209,
    60481, 26087, 23470, 47347, 69498, 167968, 68391, 33802, 175951, 77288, 106755, 164744,
    149417, 147920, 52683, 32292, 11053, 190186, 140506, 3102, 225052, 61758, 82321, 46968, 20182,
    42489, 66956, 42525, 24679, 66978, 147413, 32594, 109389, 162363, 163414, 211207, 107327,
    145518, 69341, 66589, 54046, 231785, 121521, 88139, 64532, 106453, 119040, 167358, 109465,
    221421, 112428, 88003, 71341, 77104, 47205, 47625, 121660, 32735, 251778, 126984, 29008, 2635,
    82601, 81293, 35731, 71351, 188831, 97599, 42654, 19928, 9390, 175600, 80957, 222409, 26640,
    98788, 138478, 3178, 201760, 150058, 89925, 246365, 70911, 19356, 196948, 39045, 115577,
    11315, 130062, 90061, 106083, 201915, 11972, 194778, 10444, 96911, 32658, 142253, 90775,
    32719, 79505, 2597, 125391, 80076, 26346, 147850, 47236, 79966, 107219, 98296, 101090, 86675,
    241807, 47129, 127622, 164970, 26280, 35565, 248985, 101736, 23581, 141283, 242248, 180655,
    257034, 152201, 154804, 20532, 225737, 188914, 255655, 12419, 247751, 138701, 262117, 180220,
    67138, 170970, 202136, 54998, 242029, 55043, 253022, 229880, 224025, 12650, 122477, 213512,
    55126, 195762, 142629, 221525, 254888, 165270, 229398, 86879, 151609, 67169, 69788, 12822,
    262879, 222564, 115057, 24834, 136147, 55343, 145847, 231401, 167446, 249466, 217637, 135131,
    241879, 122606, 222736, 241047, 83198, 264266, 135201, 190713, 202232, 183878, 203235, 210240,
    165511, 248541, 148261, 150167, 158639, 143167, 247100, 152770, 244866, 259819, 106904,
    237703, 210314, 87001, 176501, 258347, 157093, 243485, 171365]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [101763, 178689, 241583, 188584, 5120, 135238, 118636, 227676, 155746, 27389, 108627, 159921,
    259698, 93797, 201436, 101314, 192904, 118103, 13994, 5366, 234185, 48375, 5381, 159527, 5409,
    207933, 131500, 5430, 174782, 143838, 257543, 239955, 239973, 248298, 56406, 206609, 62665,
    204703, 153271, 207040, 67441, 256413, 252668, 123245, 27452, 166031, 194621, 48421, 241278,
    253892, 238768, 237910, 251676, 194640, 56541, 212889, 70533, 227032, 233936, 212200, 257181,
    139475, 149592, 132041, 139571, 257287, 14851, 253927, 182700, 196285, 5827, 97108, 56949,
    166146, 212976, 154918, 199565, 112757, 49049, 243174, 94591, 49065, 229255, 132416, 213829,
    144374, 174868, 191406, 117333, 75764, 215821, 259258, 248897, 256436, 258144, 211867, 239058,
    57040, 126319, 94675, 100074, 114906, 108737, 198045, 183503, 63186, 57198, 15298, 231524,
    94771, 253517, 99183, 126379, 126396, 57290, 112995, 181842, 57331, 211983, 252819, 104896,
    253545, 238838, 228676, 205117, 144682, 212286, 41805, 57466, 156140, 256717, 70164, 223292,
    33175, 6629, 117472, 172134, 141596, 226589, 227846, 105131, 95196, 227881, 83693, 166552,
    172234, 57732, 253117, 255627, 245501, 67761, 233099, 49659, 210577, 83737, 49699, 144915,
    241744, 196606, 240827, 226148, 178081, 230968, 238147, 202754, 16000, 239835, 37858, 101553,
    259880, 133546, 238205, 49963, 203815, 252952, 112040, 70216, 70224, 31638, 38038, 98897,
    137613, 105541, 208574, 208592, 256318, 259901, 178992, 242612, 200593, 249848, 149025,
    147282, 169327, 128537, 255414, 203077, 207195, 246952, 141063, 203626, 250392, 33502, 151078,
    231037, 58830, 76677, 248103, 140206, 202951, 231172, 147320, 223995, 232726, 90634, 126739,
    16695, 251737, 39767, 163096, 59051, 230660]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 23966, 77889, 22219, 50285, 97476, 69, 24996, 167131, 64949, 39825, 107137, 167150, 187316,
    91488, 24057, 44215, 44188, 68987, 44261, 405, 29382, 28449, 59436, 77914, 44278, 59226,
    64055, 193202, 70578, 50476, 17131, 229, 68327, 17238, 27956, 6926, 44301, 149825, 78308,
    6974, 50487, 63815, 81327, 17208, 7156, 59278, 63936, 71054, 18350, 119011, 198726, 44598,
    198278, 41120, 29450, 179951, 50828, 118756, 183704, 22776, 114167, 22434, 81356, 147490,
    239196, 42345, 8419, 25182, 38707, 51099, 59684, 155764, 146648, 170048, 86183, 17575, 45193,
    70929, 24036, 95980, 60207, 1030, 141818, 72913, 86467, 8135, 720, 97867, 43440, 38566, 50537,
    642, 95912, 200856, 68461, 59933, 29599, 28616, 7982, 120878, 81450, 174406, 73265, 42199,
    2732, 60793, 8697, 64366, 18496, 225144, 52187, 201750, 46257, 211325, 39974, 78751, 25922,
    50986, 207246, 2822, 178411, 130259, 72495, 212309, 106034, 151211, 92274, 99262, 184782,
    117836, 147949, 42266, 92431, 136133, 230397, 96810, 115589, 35062, 90978, 54486, 46301,
    11351, 3571, 145723, 47638, 53441, 165086, 40453, 31505, 86076, 65848, 911, 91852, 115045,
    91732, 120687, 184716, 19600, 41384, 214773, 200883, 2750, 151599, 60430, 96243, 164424,
    70878, 122287, 61503, 214389, 176826, 18564, 183068, 46511, 193475, 154676, 174652, 179716,
    106630, 60525, 84693, 52524, 98947, 115502, 69511, 46891, 3161, 46920, 73858, 47033, 216905,
    53824, 114333, 10223, 47156, 73994, 53947, 158572, 53021, 98220, 125775, 200210, 88267, 44050,
    102662, 78894, 25718, 233157, 121107, 71125, 168018, 198072, 155486, 91993, 163373, 180867,
    113355, 217120, 183678, 138554, 78936, 164477, 175772, 134345, 134516, 77252, 176406, 201164,
    96516, 52621, 149380, 30044, 96301, 147753, 35378, 190207, 66450, 73630, 69217, 26195, 92776,
    53781, 47595, 200916, 182329, 85870, 30123, 54472, 157336, 130304, 115430, 225290, 87948,
    66227, 19403, 105976, 61792, 190316, 53999, 91007, 20350, 164839, 82032, 122042, 52349,
    122135, 53437, 113962, 112581, 246385, 194826, 241994, 203641, 151352, 4475, 39405, 251165,
    12852, 142756, 67218, 69805, 157725, 237673, 78172, 116395, 74970, 13623, 214296, 260012,
    165678, 5284, 165743, 171458, 239379, 103895, 263018, 215747, 191035, 248180, 227767, 56289,
    158803, 226711, 5590, 251312, 27467, 225973, 232769, 228549, 144269, 220397, 56862, 48925,
    56963, 132219, 181701, 37450, 208165, 211788, 144356, 37515, 213875, 252756, 263885, 228014,
    57150, 157070, 6344, 174357, 57260, 216699, 232115, 216831, 193193, 87027, 205213, 199763,
    33288, 186856, 182838, 172292, 241126, 133562, 111999, 89514, 58938]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [31756, 23971, 27929, 39801, 72366, 95809, 16870, 39787, 6885, 118211, 76894, 22655, 146624,
    44492, 86141, 167735, 112838, 76857, 221313, 22726, 22355, 200701, 40324, 7298, 184684,
    160355, 25161, 18190, 1156, 31341, 164199, 34225, 127426, 141766, 193043, 746, 44725, 73064,
    38687, 67987, 95875, 183216, 45011, 120759, 29420, 108589, 187339, 167745, 167216, 798, 60142,
    91769, 77204, 213216, 107758, 92252, 167963, 134385, 107820, 197599, 169077, 115668, 71995,
    247127, 103884, 158765, 158775, 14210, 204665, 263379]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [31756, 30844, 72366, 23971, 39801, 6908, 6885, 146624, 22655, 196876, 30915, 97909, 24351,
    73091, 31302, 167735, 218, 70606, 200701, 193442, 76857, 67987, 33994, 118421, 107923, 66078,
    60142, 73064, 46575, 38687, 59789, 31494, 164199, 198268, 174416, 213216, 147884, 3010, 92252,
    203999, 9283, 101033, 109237, 179253, 85005, 40098, 68159, 170651, 177710, 169928, 6526,
    169284, 95665]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [31756, 30844, 72366, 16870, 95809, 23971, 39801, 146624, 39787, 24010, 30915, 91409, 86141,
    200701, 72752, 31495, 198268, 221313, 167735, 8414, 70606, 17180, 40324, 68409, 1336, 44725,
    147884, 151051, 59789, 129356, 60142, 46575, 9283, 79829, 182418, 190264, 244895, 15658,
    95665]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [31756, 39801, 16870, 118211, 95809, 39787, 44175, 30915, 22655, 76894, 25161, 146624, 169966,
    167159, 200691, 44492, 198268, 112838, 168431, 221313, 86141, 17180, 31495, 1336, 73064,
    51543, 18190, 40324, 1156, 31341, 68409, 1360, 127426, 129356, 29420, 193043, 746, 188745,
    28197, 9097, 2026, 38687, 183216, 45011, 108589, 187339, 798, 868, 193442, 184684, 44725,
    174430, 71408, 77204, 34631, 68353, 156720, 193656, 9175, 140446, 107758, 179454, 129950,
    79829, 112504, 151051, 54498, 107820, 197599, 221625, 71995, 253451, 158765, 158775, 211462,
    21193, 29313, 14210, 186314, 249627, 249766, 263379]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [30844, 39, 23966, 77889, 72366, 97476, 24996, 64966, 91488, 24057, 107137, 187316, 28463,
    44188, 218, 6926, 44215, 68987, 97617, 28439, 167188, 44261, 70606, 167735, 149825, 40500,
    78308, 30915, 6989, 40863, 50487, 196876, 17208, 76857, 27956, 7156, 607, 44598, 22776, 22434,
    179947, 217298, 187752, 108807, 86183, 50555, 43503, 50686, 42345, 157206, 8419, 63936, 38566,
    70929, 34071, 196911, 44301, 45050, 136283, 102100, 164242, 198268, 8414, 207246, 24036,
    31494, 66078, 29564, 60142, 174406, 231864, 91409, 25645, 164199, 24525, 84337, 134129, 29619,
    120687, 149928, 90711, 8135, 720, 51217, 64055, 81327, 170048, 31505, 1030, 38724, 73106,
    60254, 233157, 150288, 64366, 3010, 52187, 95980, 200701, 72752, 40453, 174490, 71054, 17575,
    65316, 25922, 164234, 102456, 134442, 200883, 121815, 125225, 147884, 99262, 230397, 78751,
    43440, 31341, 43482, 25903, 86467, 118421, 114283, 81450, 121107, 79866, 41384, 2750, 225144,
    61503, 18564, 183068, 46575, 179716, 163749, 163715, 52524, 203454, 89869, 115502, 101033,
    9938, 9954, 190093, 85005, 81930, 182418, 200916, 46257, 3815, 68159, 74277, 10223, 158572,
    149442, 91007, 85098, 52328, 90096, 243860, 10733, 20422, 113962, 39974, 165086, 95875, 59789,
    44896, 7982, 91852, 81649, 44844, 89883, 170256, 178307, 160324, 71125, 79579, 89822, 32425,
    79778, 125305, 31725, 19175, 106034, 149344, 138554, 121335, 169485, 175772, 9283, 197447,
    92313, 241009, 184809, 125675, 178426, 219212, 129950, 96516, 192407, 149380, 30044, 109237,
    81841, 151028, 179253, 73630, 35466, 216905, 73910, 92431, 100507, 53824, 190264, 114333,
    85870, 195542, 164981, 35833, 73994, 175316, 53947, 10301, 176736, 19403, 190316, 178475,
    209585, 3987, 4006, 32650, 28576, 52349, 224376, 41563, 145723, 44050, 53437, 170651, 66639,
    112581, 93096, 102662, 165108, 115945, 103250, 82723, 147010, 170925, 71811, 181123, 36070,
    223646, 130759, 135083, 88547, 83022, 142662, 12852, 55313, 27161, 67218, 4735, 20639, 12920,
    88682, 187465, 4860, 120162, 237673, 78172, 116395, 258963, 177376, 225483, 244581, 144269,
    212237, 94300, 144356, 211814, 6213, 248891, 123749, 211907, 256487, 232115, 197268, 220035,
    139937, 249245, 197306, 205213, 33288, 15731, 233994, 246882, 87124, 144821, 111787, 199830,
    205267, 205321, 149740, 223370, 16116, 111899, 235409, 98730, 198313, 111999, 95665, 89514,
    67898, 85627, 22156]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [69, 23971, 70614, 16986, 42332, 178, 7025, 44278, 6908, 85839, 167150, 169381, 6885, 31302,
    17131, 33994, 22355, 146648, 17511, 124886, 198726, 97909, 17678, 73064, 174416, 24351, 29595,
    170027, 316, 7833, 17238, 59278, 50476, 45134, 120828, 210791, 189711, 22960, 28682, 65025,
    25161, 229, 51099, 141818, 911, 87665, 1146, 147490, 18095, 200856, 193442, 86355, 8697,
    193475, 109370, 50537, 65848, 18350, 203020, 115045, 8448, 73265, 2732, 1467, 25670, 154676,
    92252, 60525, 203999, 183235, 212325, 176406, 102533, 25863, 147949, 42266, 53781, 128974,
    162989, 157336, 115589, 10266, 163381, 125746, 195614, 218713, 62284, 251140, 142756, 94505,
    157070, 6526, 85361, 77784, 95239, 23860, 95690]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [28371, 167116, 22256, 22325, 22337, 100706, 167150, 95807, 189681, 169381, 22355, 42332, 7025,
    31302, 17131, 17249, 6908, 146631, 164008, 17678, 120703, 229, 17239, 72645, 18095, 65025,
    316, 59278, 87418, 1146, 120828, 203012, 97909, 129519, 45134, 911, 98133, 189711, 22960,
    28682, 51165, 248485, 86355, 174477, 11019, 122, 70630, 41336, 72437, 59684, 77130, 8448,
    73265, 25670, 105892, 129465, 201984, 47423, 120005, 54383, 46920, 25863, 157336, 86766,
    10266, 224173, 163381, 61976, 69246, 216338, 91362, 54936, 64657, 242850, 251140, 165362,
    142756, 233311, 6526, 243126]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [167116, 64929, 95807, 100706, 24010, 169381, 70614, 16986, 31302, 97909, 156581, 316, 25224,
    146631, 86141, 17249, 72645, 17149, 203012, 72818, 129356, 22960, 51165, 7833, 17239, 59420,
    45219, 1336, 98133, 1146, 189711, 168961, 174477, 119199, 911, 120828, 248485, 151896, 86355,
    212309, 176406, 154707, 73603, 216338, 70630, 59979, 41124, 81751, 25670, 154676, 106630,
    151887, 201984, 137890, 80919, 46154, 164722, 120005, 54383, 102529, 118508, 120060, 33823,
    25863, 54444, 115565, 127642, 196890, 128974, 162989, 115589, 10266, 125721, 69633, 69246,
    170567, 127970, 91362, 202098, 65626, 54936, 4572, 142756, 88818, 244388, 227247, 149655,
    123660, 123872, 257354, 83664, 65767, 126758]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [50285, 64929, 23971, 69, 70614, 39825, 24010, 169381, 167150, 17180, 50476, 22355, 229, 164010,
    25224, 198726, 77914, 59226, 6974, 68407, 97909, 72645, 7833, 146648, 50537, 18350, 1336,
    212309, 86141, 17239, 59278, 41124, 911, 91669, 50612, 200856, 8697, 113355, 193475, 176406,
    92776, 159621, 3373, 51099, 120878, 129356, 115045, 248485, 19600, 151896, 2732, 154676,
    179501, 106630, 60525, 151887, 80919, 29836, 46154, 164722, 201750, 42266, 162991, 157336,
    115589, 151195, 170567, 88267, 202098, 65626, 142756, 150194, 211788, 228014, 43307, 216831,
    85361, 77784, 83664, 23860]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [30844, 23966, 167116, 72366, 64929, 50285, 95805, 97476, 24010, 24992, 97617, 68987, 87396,
    40863, 24036, 44261, 70606, 17208, 30915, 77914, 217298, 86141, 17182, 164010, 59226, 27956,
    17239, 7156, 44598, 86247, 134223, 59601, 50828, 193067, 125032, 8419, 229, 581, 44301, 68407,
    31495, 200667, 196911, 8414, 7888, 41116, 41124, 86181, 149928, 50612, 25224, 113160, 7833,
    72645, 1336, 129356, 34248, 72752, 160023, 25922, 102100, 720, 149825, 50555, 38724, 137733,
    100734, 248485, 212315, 8876, 51476, 45219, 91852, 125070, 91669, 164234, 134442, 1479,
    119209, 61503, 113355, 147884, 183068, 125284, 179501, 99372, 52187, 200701, 40453, 44844,
    41013, 203150, 34473, 151896, 79866, 221328, 184846, 29940, 2750, 64366, 60387, 125120, 71200,
    151211, 241189, 155408, 68853, 20392, 65538, 128865, 226457, 39974, 165086, 74188, 78751,
    95980, 81649, 117750, 160324, 102481, 180867, 35302, 164539, 19175, 152167, 19264, 225650,
    80919, 101025, 176406, 28966, 154707, 129950, 73603, 164722, 194597, 32496, 164758, 157451,
    190083, 28246, 26195, 216897, 53824, 127642, 68159, 85870, 30096, 193274, 216298, 42733,
    11420, 178475, 164839, 52320, 10419, 192453, 185401, 122074, 52352, 211242, 190284, 60626,
    35649, 212416, 228158, 170567, 88267, 121678, 44050, 66639, 188882, 59789, 43482, 81503,
    170256, 71125, 89822, 173039, 127210, 46575, 106630, 138554, 34784, 81536, 18620, 68495,
    151887, 86455, 26622, 66440, 78099, 120060, 33823, 179253, 92688, 20192, 73910, 46225, 182418,
    96732, 33840, 190264, 115565, 136129, 92803, 3373, 54486, 10301, 176736, 54498, 125721,
    217406, 125775, 69633, 224376, 159610, 121563, 10516, 40784, 23142, 128858, 35180, 113671,
    12041, 53321, 67063, 122154, 82566, 93096, 202098, 54936, 181123, 156465, 130730, 194319,
    242906, 229308, 55313, 27161, 36252, 142756, 88639, 157725, 91122, 88682, 129029, 229933,
    203724, 160716, 138885, 4860, 222840, 262994, 148414, 177376, 112629, 244581, 146075, 219760,
    227247, 94300, 104392, 149655, 150194, 211788, 126303, 221765, 183458, 264282, 244895, 242574,
    242589, 209015, 117363, 174357, 123858, 123872, 249766, 153779, 41777, 75915, 174393, 212023,
    212741, 163883, 6617, 249245, 213914, 196460, 205213, 172217, 253588, 63480, 15731, 246882,
    140895, 83664, 252867, 196489, 205921, 105174, 33922, 105205, 205267, 241809, 221198, 149740,
    214221, 201648, 244014, 63664, 133767, 58716, 150436, 250033, 27882, 203091]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 77889, 69, 39825, 24057, 167150, 107137, 44188, 91488, 44215, 167188, 6926, 6989, 193037,
    187316, 167735, 179947, 25182, 50487, 50476, 71054, 59278, 63936, 164199, 174406, 207246,
    1156, 34560, 607, 95912, 6974, 146648, 170048, 174490, 17575, 18350, 29410, 8135, 120687,
    33662, 84420, 3010, 1030, 7982, 24525, 81450, 200856, 44725, 233157, 19600, 41384, 8697,
    46511, 193475, 154676, 52524, 92776, 127887, 115589, 73994, 46301, 53437, 113962, 82610,
    51099, 43440, 38566, 86076, 118421, 25718, 115045, 102159, 225144, 107736, 106034, 179716,
    175772, 9283, 217351, 184809, 115502, 175138, 149380, 30044, 46154, 109588, 47368, 96301,
    81841, 66450, 73630, 92431, 200916, 114333, 46257, 10223, 164981, 35833, 90978, 158572,
    208821, 28144, 4006, 200210, 195426, 122042, 52349, 112581, 109526, 65626, 12852, 67218,
    180590, 237673, 116395, 150670, 232771, 141710, 220397, 123749, 228014, 57260, 193193, 33288,
    77784, 144821, 186856, 172292, 95665, 89514, 58901]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 22220, 77889, 24057, 107137, 115034, 70614, 218, 44188, 6926, 28439, 6989, 100706, 76889,
    187316, 146631, 167735, 179947, 187752, 70630, 59420, 50487, 17149, 40225, 71054, 63936,
    164199, 136283, 77922, 157206, 66078, 316, 607, 207246, 63808, 174490, 40935, 72818, 17799,
    174406, 59979, 108807, 170048, 1030, 7658, 8135, 41384, 86355, 115308, 9746, 18564, 154676,
    3010, 174477, 20422, 113962, 216338, 119199, 65316, 45050, 24525, 86467, 118421, 90711, 81450,
    69397, 18408, 102159, 81751, 79579, 225144, 105930, 25670, 175772, 9283, 101716, 200189,
    102259, 184809, 130187, 101124, 30044, 109237, 81841, 207414, 118508, 73630, 54444, 114333,
    10223, 115589, 73994, 158572, 121510, 208821, 209585, 69246, 129766, 127970, 109544, 91362,
    93468, 65626, 165362, 67218, 187465, 88818, 120162, 233303, 237673, 116395, 258963, 123660,
    123749, 94648, 94829, 57260, 232115, 206163, 257354, 172162, 197306, 85361, 33288, 233994,
    144821, 205321, 95665, 145385, 58901, 80663, 22156, 85663]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22220, 69, 100706, 76889, 179, 70616, 44188, 44434, 40225, 44470, 146631, 17149, 1232, 244,
    22434, 70630, 229781, 41041, 120520, 168822, 59146, 63808, 29198, 124955, 72741, 113198,
    25133, 167735, 126850, 18259, 44395, 18034, 72826, 200854, 22719, 95961, 44981, 60304, 68003,
    18408, 197500, 22895, 66050, 229274, 77012, 20422, 85828, 119199, 174490, 45050, 45071, 7658,
    96210, 69397, 17799, 151023, 33662, 79872, 115308, 149297, 134257, 121285, 174477, 130187,
    101124, 73941, 121510, 69246, 7744, 108809, 24525, 102159, 18439, 81751, 198553, 52035,
    125574, 167760, 195503, 102281, 79587, 9283, 109590, 47368, 174701, 92640, 118508, 190316,
    225443, 28144, 195426, 61991, 147970, 88179, 112541, 35190, 64580, 194263, 91360, 93468,
    264293, 39340, 229900, 55146, 36200, 165362, 207677, 199163, 246162, 254331, 210258, 233303,
    188614, 257203, 119297, 100048, 176462, 94829, 233711, 33902, 64836, 206163, 129160, 144821,
    205321, 261790, 141659, 200017, 205485, 95665, 159563, 80663, 22156, 31172, 218936, 85663]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [31756, 39, 16870, 22334, 69, 70616, 44180, 6938, 167150, 40864, 44434, 198726, 167188, 44470,
    59545, 59278, 29410, 95912, 72741, 151023, 229274, 244, 70630, 18240, 77922, 120687, 65816,
    17799, 44725, 174406, 146648, 44395, 44981, 1232, 7658, 72818, 129766, 6974, 51099, 108809,
    1156, 86076, 119684, 45071, 81450, 193216, 33662, 102159, 214389, 46511, 154676, 2284, 107736,
    203988, 84872, 32239, 170727, 130187, 73553, 101126, 30044, 96301, 66450, 92776, 73941,
    200918, 114333, 26225, 32619, 46301, 98220, 190316, 208821, 52349, 69246, 112581, 109526,
    82618, 211840, 229675, 100048, 228014, 210525, 94829, 227181, 254087, 199780, 49509, 172292,
    261790, 80663, 85810, 241163, 85663, 16774]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [31756, 39, 167116, 16870, 50285, 39787, 97476, 24010, 69, 167131, 64949, 91488, 44215, 68987,
    29382, 44180, 167150, 6938, 169966, 64055, 50476, 86141, 77914, 44301, 163997, 30915, 229,
    149839, 59226, 6974, 59278, 17180, 198278, 167188, 59545, 17238, 198726, 44278, 146648, 17083,
    38566, 164086, 33705, 22776, 108809, 179095, 188745, 68461, 198268, 8414, 72741, 746, 168413,
    118699, 95912, 28197, 91767, 25530, 45011, 18350, 81450, 25736, 120687, 174406, 33662, 72645,
    38707, 200691, 41120, 40324, 1156, 31495, 86076, 129356, 117574, 44725, 7833, 174430, 68409,
    168431, 18498, 241189, 78743, 7744, 95980, 51099, 40453, 17575, 28616, 86467, 114283, 119684,
    1336, 81649, 96210, 91669, 78894, 91732, 187339, 22909, 2026, 51543, 122287, 214389, 212309,
    179501, 151211, 200210, 197599, 79715, 1030, 91852, 96243, 2822, 34631, 68353, 70878, 113355,
    185002, 140416, 183678, 46511, 8876, 2284, 106034, 179716, 99372, 121915, 34784, 91346,
    151887, 98947, 217351, 134345, 178426, 115498, 170727, 28966, 134561, 35378, 79828, 190207,
    47033, 201750, 54486, 155900, 115430, 66227, 107820, 125721, 53021, 98220, 180905, 10319,
    61917, 19413, 72551, 41513, 52349, 122154, 3571, 88267, 53441, 60211, 72913, 175843, 198072,
    155486, 73181, 164424, 72495, 180867, 174611, 125284, 154676, 106630, 52487, 155408, 184761,
    138118, 134518, 80919, 73553, 52621, 30044, 112492, 47368, 96301, 194230, 77382, 66450,
    138500, 190083, 26195, 74264, 92776, 20192, 47595, 53824, 151051, 200916, 33848, 159621,
    114333, 31016, 10223, 162991, 127887, 115589, 90978, 216298, 46301, 147706, 54498, 19403,
    172990, 136842, 142207, 137646, 4006, 35092, 82434, 195426, 122135, 112581, 109526, 65605,
    82610, 84790, 74970, 13679, 71995, 75197, 222949, 165743, 253451, 263018, 215927, 156911,
    158775, 227767, 239937, 143805, 43061, 29313, 14210, 117002, 220459, 188265, 253232, 56963,
    188500, 208165, 150812, 147185, 15118, 211788, 228014, 15264, 43849, 186545, 174357, 123872,
    144504, 227181, 249766, 6484, 210571, 186765, 193193, 196460, 205213, 199780, 49509, 148816,
    246906, 172292, 215558, 230307, 205365, 182111, 223744, 226198, 218252, 95626, 27882, 85810,
    87584, 16774]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [23966, 22334, 118211, 39801, 95809, 68967, 68817, 24996, 22219, 50378, 44175, 22655, 146624,
    114167, 183704, 155764, 184684, 70576, 68327, 221313, 7156, 25161, 22434, 163974, 405, 18254,
    1360, 127426, 50828, 193043, 167159, 24036, 60205, 71054, 141818, 42345, 29420, 798, 77204,
    130259, 225144, 182382, 52187, 40864, 183216, 18190, 42382, 911, 38901, 25922, 120878, 45269,
    71408, 61503, 183068, 142123, 84693, 38687, 3161, 170684, 115720, 42266, 79071, 157336, 47156,
    170607, 195057, 141988, 53999, 82032, 108268, 188447, 186314, 249627, 198420, 213875, 229675,
    226875, 201475, 128322, 216831, 163883, 27747, 166617, 263379]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23966, 107137, 217298, 44175, 70578, 68327, 44261, 81327, 155764, 114167, 50828, 22434, 7156,
    72752, 7982, 167159, 405, 63936, 642, 29442, 118305, 42345, 193043, 798, 29410, 79759, 19665,
    78308, 24036, 71054, 118421, 25922, 8419, 184716, 207246, 60430, 130259, 225144, 52187, 73630,
    73858, 46257, 39974, 43440, 164027, 34560, 120878, 156720, 159104, 61503, 217120, 71193,
    183068, 174652, 138554, 84693, 9283, 52524, 200188, 68853, 152061, 42266, 92431, 190264,
    79071, 68159, 85870, 230397, 157336, 47156, 73994, 170607, 195057, 87948, 82032, 192453,
    44050, 13623, 171458, 103874, 103895, 56289, 5477, 56862, 249627, 198420, 229675, 252756,
    226875, 263885, 57150, 57260, 216831, 15658, 33288, 186856, 89514]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [22334, 95805, 24992, 167205, 127123, 44395, 31188, 70578, 151023, 7156, 50378, 244, 217298,
    40864, 229274, 65816, 44261, 44434, 167159, 45219, 72752, 18240, 42345, 59601, 50828, 405,
    86181, 45071, 642, 29410, 17799, 33596, 25922, 150479, 581, 73910, 26225, 11420, 51476, 43482,
    192262, 64274, 44981, 91545, 7305, 1608, 225144, 127210, 174653, 219166, 164477, 86422,
    175772, 68853, 134361, 216073, 183163, 115720, 216905, 20249, 79071, 32619, 141988, 99633,
    165049, 24735, 82032, 226482, 26320, 103895, 101796, 178796, 56883, 249627, 229675, 37546,
    191426, 94829, 163883, 254087, 154301, 215531, 221198, 263379]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22334, 25020, 30848, 24996, 22219, 22486, 44175, 127123, 68817, 68967, 50378, 146624, 151023,
    155764, 101924, 65816, 70576, 44261, 40864, 183704, 42345, 238660, 17689, 67974, 167159, 405,
    63815, 50882, 29420, 193043, 33596, 183216, 118275, 7766, 18240, 60258, 38901, 798, 182382,
    174698, 3161, 26225, 87948, 3639, 51476, 86181, 192262, 77204, 225144, 175772, 109097, 134361,
    61661, 216073, 115720, 20249, 174713, 79071, 157336, 32619, 141988, 99633, 196983, 71595,
    122042, 53115, 206010, 108216, 216452, 186314, 216815, 98874, 166254, 229675, 226875, 37546,
    68517, 191426, 94829, 128322, 216831, 163883, 254087, 154301, 215531]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [30844, 24992, 22220, 72366, 167116, 23966, 100706, 63916, 24057, 149839, 44188, 63984, 168356,
    137414, 146631, 97617, 40863, 65798, 167735, 316, 184563, 31277, 17239, 120520, 87396, 44303,
    70598, 17200, 22427, 86151, 72645, 187732, 70630, 17149, 59420, 149218, 40935, 81356, 50624,
    102100, 581, 44598, 25488, 234027, 106608, 175799, 137733, 34248, 22895, 203150, 39845, 22434,
    107923, 50828, 125070, 248485, 8419, 170132, 18028, 38632, 69397, 18408, 43482, 81649, 160023,
    28682, 167859, 51165, 167282, 29564, 248501, 60148, 78811, 44844, 196911, 72953, 207246,
    97935, 38724, 206409, 25317, 8388, 41072, 201952, 23165, 72752, 24525, 81450, 81503, 146916,
    229781, 65316, 45050, 7994, 86216, 180755, 31505, 66287, 25922, 72437, 149928, 7731, 59979,
    25558, 78393, 9639, 81751, 134442, 19621, 19646, 178307, 51982, 78022, 51499, 64380, 180466,
    73477, 151939, 200903, 125305, 196920, 45025, 73261, 136334, 79866, 103022, 18972, 86355,
    160324, 87700, 193642, 89822, 1694, 52035, 147884, 150943, 134257, 25670, 125120, 169485,
    86422, 9283, 101716, 137890, 96458, 149903, 225650, 69008, 180889, 101995, 173039, 209318,
    185088, 198749, 97573, 174477, 203452, 79966, 92313, 241009, 32243, 53573, 115502, 101025,
    20392, 159610, 147970, 32677, 192632, 89939, 69246, 82566, 10749, 18835, 39258, 80076, 127190,
    211337, 115308, 138554, 160259, 19777, 200189, 8983, 134516, 26087, 149372, 114389, 173070,
    190296, 101124, 164744, 149419, 207414, 61677, 118508, 197817, 157451, 89925, 194240, 154744,
    52270, 46968, 183801, 216897, 169508, 127642, 108995, 86766, 31384, 211207, 107820, 66556,
    18669, 61819, 149442, 137632, 159830, 69633, 61991, 20373, 224378, 185393, 164853, 142005,
    180838, 211242, 190284, 53255, 93393, 11620, 65281, 106030, 10604, 82075, 118840, 170567,
    39974, 125391, 32361, 216338, 176914, 102662, 91362, 82148, 90745, 96953, 69259, 65433,
    105892, 45443, 145633, 60466, 9853, 46772, 201156, 78956, 216920, 200203, 225042, 179757,
    187954, 82321, 96642, 134595, 136904, 184296, 11897, 47091, 185382, 92437, 190264, 47129,
    115565, 26217, 85870, 72536, 216298, 150563, 152074, 10301, 176736, 211230, 152158, 225443,
    125735, 42765, 208821, 11972, 122074, 10516, 34925, 102959, 102623, 67063, 11679, 82086,
    44050, 20433, 29008, 136374, 85881, 117927, 117964, 109609, 54623, 206516, 74435, 188900,
    264304, 154804, 204171, 225759, 264331, 62233, 204188, 259982, 202098, 103374, 65626, 242013,
    180220, 54936, 28781, 135055, 200257, 82841, 259992, 118604, 151298, 146476, 77616, 155940,
    88488, 229900, 219402, 214898, 130759, 194334, 249455, 160555, 88547, 135093, 151609, 36200,
    214966, 261469, 165362, 142756, 178607, 55368, 233272, 181303, 138824, 135164, 20725, 219467,
    160146, 114724, 160716, 246162, 264345, 217678, 64691, 148286, 210258, 36583, 88751, 260102,
    69869, 158639, 4860, 23659, 67267, 233303, 247100, 69887, 180321, 258963, 148414, 177376,
    257133, 216587, 194137, 156929, 62788, 258719, 229203, 255105, 177654, 239988, 62927, 260061,
    202575, 94300, 80454, 188614, 222240, 149655, 215896, 123660, 117266, 132416, 224945, 123749,
    264282, 119297, 263903, 94648, 176462, 182744, 6344, 211907, 242589, 94806, 98637, 153779,
    253250, 182769, 212779, 181850, 233711, 63311, 244236, 126452, 195004, 208374, 253545, 33164,
    212741, 124067, 260309, 206163, 6539, 154073, 205124, 175752, 257354, 98667, 172162, 124173,
    247448, 68944, 241714, 83623, 184030, 235639, 77744, 236966, 97303]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [154340, 144821, 205921, 236171, 85961, 140999, 205321, 149740, 240827, 205347, 172336, 15969,
    15984, 261794, 238877, 141659, 201648, 220239, 105636, 76702, 140206, 95665, 65767, 30802,
    167070, 145385, 84183, 70253, 172675, 22156, 244039, 237428, 167697]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 28371, 77889, 169381, 22256, 22325, 22337, 95807, 48, 50349, 107137, 40500, 6926, 28439,
    127110, 42036, 68987, 17249, 31302, 63936, 188724, 44261, 17091, 7130, 81327, 64966, 27957,
    30915, 173949, 120788, 84357, 22776, 78727, 22821, 203012, 179947, 97909, 196876, 217298,
    164199, 22960, 164242, 164008, 220846, 157206, 6989, 120828, 513, 81142, 607, 8414, 64055,
    189711, 134129, 8135, 164234, 22751, 225601, 41215, 159768, 95875, 41336, 43440, 44898, 31997,
    100149, 91852, 96124, 73106, 178384, 71073, 79579, 125225, 38874, 78751, 65160, 17966, 174490,
    86183, 25903, 91638, 84594, 120775, 178367, 121107, 81695, 2750, 113380, 183678, 218378,
    42654, 184809, 152133, 107289, 120005, 52683, 35565, 90067, 90096, 243860, 78120, 71341,
    127970, 50956, 40453, 44956, 86076, 128626, 127166, 197553, 170256, 71125, 121815, 225144,
    150535, 46575, 142137, 8894, 19755, 34784, 99262, 206456, 125675, 101090, 198892, 96516,
    184510, 106755, 82222, 46161, 47423, 185297, 81841, 54383, 176275, 25863, 96657, 147682,
    182418, 10266, 158572, 157079, 217406, 32650, 88011, 20422, 126984, 93096, 26346, 71351,
    229836, 165108, 210115, 135023, 180232, 130601, 188040, 142609, 4496, 71874, 24844, 162409,
    130833, 88818, 221143, 131831, 112897, 225483, 156061, 244581, 146069, 171787, 132041, 139571,
    15298, 183651, 235156, 113780, 6526, 232115, 191649, 139937, 191731, 197306, 33288, 15731,
    186838, 87124, 196606, 189047, 231614, 27882, 208669, 124677, 126758, 238714]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [97476, 42332, 189681, 6908, 108762, 17131, 122, 7025, 44215, 78308, 172727, 59684, 234066,
    129519, 158454, 76857, 44323, 87418, 90711, 50686, 141238, 42345, 174406, 34004, 71054, 45134,
    59659, 187752, 18095, 720, 17678, 120703, 102456, 73265, 1820, 85853, 192361, 3443, 231785,
    78549, 84405, 188655, 91658, 7263, 25750, 86504, 89881, 150288, 31684, 207094, 164446, 11019,
    241807, 46920, 77363, 3815, 85098, 195429, 53437, 251778, 222703, 83022, 142662, 116211,
    207653, 90454, 259689, 70499, 217748, 216649, 70172, 117472, 83693, 111787, 144915, 67898]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [6805, 29133, 16817, 179085, 44459, 42332, 6908, 17131, 17064, 108762, 59341, 7025, 76857,
    172723, 102075, 158454, 65176, 720, 69105, 198279, 129519, 45134, 91658, 59659, 120801,
    187752, 120703, 73265, 2762, 192361, 3443, 25546, 91858, 87418, 112338, 81381, 8326, 68043,
    150288, 164446, 9754, 138093, 26590, 18639, 102269, 125329, 33823, 97679, 121510, 47205,
    173221, 222703, 177142, 207653, 70172, 117472, 95238, 76263, 67898, 218936]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [29133, 16817, 179085, 33952, 6878, 63808, 187754, 66050, 155775, 24010, 87418, 65176, 156581,
    69105, 33597, 61272, 25874, 45219, 91658, 59659, 120801, 8326, 2762, 192361, 155408, 98296,
    119199, 91858, 112338, 118232, 9754, 138093, 52151, 26590, 18639, 102259, 125329, 154707,
    90755, 33823, 121510, 175698, 195429, 173223, 251778, 109544, 222703, 177142, 207653, 244388,
    126379, 83664, 83693, 76263, 218936]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [97476, 108762, 63808, 7105, 129356, 158454, 172723, 187752, 234066, 64035, 24010, 44323, 50686,
    141238, 59472, 156581, 34004, 45219, 720, 86504, 192361, 155408, 164722, 175708, 231785,
    251778, 119199, 41124, 71054, 188655, 7263, 25750, 85853, 31684, 9746, 106630, 102259, 98296,
    154707, 190184, 241807, 33823, 73630, 3815, 3443, 121510, 47205, 10733, 53437, 194263, 109544,
    147010, 83022, 83152, 237673, 244388, 126379, 70172, 117472, 148792, 83693, 144915, 218936]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [39, 179085, 77903, 169381, 16817, 22256, 22337, 22325, 68774, 29133, 33952, 107137, 6878, 48,
    127110, 40500, 17249, 38532, 188724, 50519, 72667, 164008, 7081, 63936, 217298, 187754, 64966,
    120332, 27957, 179947, 196876, 30915, 134428, 61272, 118232, 97911, 22960, 59341, 170083,
    6969, 120788, 31781, 8326, 6989, 87418, 225601, 607, 72997, 807, 91858, 128747, 157206, 66050,
    155775, 78664, 44898, 91638, 7632, 91658, 59659, 73106, 86232, 65130, 198279, 68043, 81327,
    25903, 65176, 120801, 136739, 79579, 159768, 183678, 192361, 26590, 174664, 18639, 22751,
    17966, 41336, 174490, 8271, 31997, 45016, 100149, 112338, 72421, 81413, 146435, 45824, 129430,
    156752, 78928, 52151, 129465, 46049, 206456, 102269, 101094, 130187, 90067, 190154, 102004,
    173221, 66258, 44956, 86076, 18034, 128626, 178384, 71073, 69156, 81695, 2762, 121815, 204037,
    38979, 137567, 150535, 142137, 29995, 150035, 42624, 81538, 203999, 207215, 152133, 154707,
    68391, 90755, 30044, 184510, 106755, 82222, 47423, 26638, 97633, 185130, 117856, 33823,
    150382, 182282, 92728, 182418, 147409, 233243, 32604, 121510, 26281, 175698, 85098, 90096,
    88011, 41563, 93113, 195453, 71702, 74524, 79118, 239856, 193783, 210115, 264299, 28789,
    222703, 4496, 130749, 177142, 4553, 222364, 194892, 225483, 156061, 245376, 132055, 220775,
    117290, 117335, 104698, 231524, 197306, 250687, 83664, 186838, 95238, 87124, 137348, 76263,
    189047, 208669, 105771, 58901, 124677, 218936, 112307]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [28371, 6805, 17131, 6908, 28439, 95807, 44459, 108762, 68987, 31302, 6949, 44261, 25159, 6926,
    134131, 164242, 42332, 81381, 22776, 720, 8414, 125225, 167814, 64055, 45134, 25546, 91852,
    1360, 220846, 73265, 129519, 42654, 7025, 173949, 135889, 40453, 1122, 8135, 101623, 121107,
    2750, 71125, 19755, 34784, 96516, 185297, 26346, 180232, 183651, 253944]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [28371, 6805, 184552, 17131, 6908, 95807, 63777, 28439, 44459, 31302, 25093, 25159, 6949, 28883,
    108762, 31227, 59472, 189644, 1246, 50801, 164242, 125225, 42332, 16889, 7241, 220846, 42654,
    167814, 135889, 68822, 40453, 1360, 8414, 140305, 31848, 10833, 1739, 34784, 80023, 185297,
    115417, 187946, 102844, 47032, 142535, 180232, 159198, 253944, 49821, 85616]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [6805, 50277, 184552, 189644, 63777, 25093, 44459, 244, 22617, 28883, 108762, 24010, 31227,
    59472, 50801, 189772, 1232, 108831, 31895, 6949, 16889, 167814, 91852, 7566, 109544, 102075,
    173949, 68822, 188655, 65887, 41211, 78367, 3667, 23264, 1716, 138093, 51792, 80023, 102844,
    53907, 209297, 53440, 194263, 142535, 234423, 57528, 253942, 64904, 239158]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [28371, 6805, 31253, 63777, 31302, 24010, 68987, 6949, 6926, 31227, 1246, 59472, 156581, 22776,
    125225, 44261, 173949, 68822, 91852, 81142, 220846, 41215, 32650, 16889, 188655, 45219, 8414,
    121107, 1894, 71125, 164314, 113380, 138093, 45466, 42654, 96516, 185297, 217406, 209297,
    109544, 180230, 244388, 253944, 154249, 83693, 64904, 239158]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [77903, 179085, 22256, 50277, 22325, 68774, 29133, 62, 24010, 33952, 31253, 63777, 6878, 187316,
    68987, 179, 65816, 31242, 30915, 64966, 17249, 16889, 77938, 196876, 22582, 50519, 24106,
    44470, 164008, 97831, 187754, 7081, 22968, 44898, 91852, 201255, 244, 45016, 118232, 59472,
    207079, 25093, 81336, 68822, 227107, 41070, 86141, 81327, 50487, 44956, 96235, 25133, 33597,
    173949, 22751, 91658, 24238, 141254, 72999, 120332, 7632, 141203, 7566, 28103, 66050, 210093,
    8271, 45219, 98982, 45071, 86170, 65887, 157206, 8326, 175870, 1894, 63936, 107676, 91638,
    188655, 1232, 81413, 136739, 31473, 184846, 41211, 160008, 71125, 150535, 38816, 192361,
    138093, 52151, 18639, 121583, 18207, 61272, 41124, 91858, 112338, 127158, 68043, 214773, 3667,
    2762, 159768, 9746, 167774, 129430, 164539, 32125, 51792, 142137, 108101, 81536, 138397,
    32239, 130187, 115007, 188852, 160466, 121510, 217406, 155226, 121636, 209297, 129773, 82124,
    120393, 126901, 29791, 69156, 81695, 218363, 3717, 8876, 121285, 203999, 26590, 207215,
    201984, 92589, 101094, 25838, 220619, 154707, 90755, 69510, 66440, 185128, 117856, 33823,
    136119, 89975, 54416, 147682, 173076, 3334, 233243, 96838, 109408, 175698, 85098, 39189,
    69653, 219228, 54157, 53167, 40784, 152083, 79491, 42124, 26956, 10726, 53440, 173223, 11770,
    54567, 4091, 194263, 82601, 109544, 176928, 157532, 264293, 142535, 237203, 177142, 62359,
    55479, 83194, 122694, 244388, 216612, 245376, 239046, 194164, 216649, 135491, 183458, 119316,
    114906, 72199, 123791, 97213, 57156, 234583, 153916, 244425, 154249, 197306, 83664, 83693,
    137348, 133750, 208669, 64904, 218936, 112307, 259144]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [16817, 22337, 127110, 41041, 77906, 24036, 72667, 225601, 217298, 59341, 120788, 65176, 134129,
    155775, 188724, 78664, 17091, 31997, 179947, 210079, 65130, 40519, 25903, 607, 86232, 79579,
    127210, 11564, 12015, 174490, 100149, 71073, 121107, 214398, 78928, 155408, 30044, 184510,
    106755, 46161, 150382, 182418, 32604, 26281, 41536, 200231, 128865, 4496, 130749, 4553,
    225483, 250687, 149701, 241809, 210671, 127327]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [16811, 22248, 44103, 16817, 189644, 31895, 22337, 184552, 31227, 24036, 72667, 225601, 25038,
    6949, 188724, 124949, 78011, 155775, 59341, 179947, 50801, 65130, 807, 25903, 120788, 136264,
    65176, 69186, 46049, 106755, 109393, 24811, 66258, 86232, 72421, 41154, 2731, 78367, 79579,
    214398, 1716, 129465, 174664, 180492, 19959, 80023, 30044, 46161, 32604, 200231, 11564,
    164669, 225483, 150716, 153877, 132780, 57528, 253942, 250687, 253610, 24960]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [16811, 44103, 63775, 189644, 184552, 149847, 25038, 31895, 167158, 31227, 72667, 17091, 6949,
    41041, 124949, 78011, 210079, 28167, 98154, 87674, 65176, 180747, 200854, 151009, 155775,
    80746, 31997, 25903, 136264, 84476, 39885, 129465, 46049, 46799, 164722, 54352, 46160, 101144,
    24811, 225599, 51476, 96210, 51130, 18427, 1831, 2731, 218670, 164323, 8713, 1716, 142112,
    140441, 155408, 180492, 19895, 151162, 19959, 80023, 30044, 96746, 52930, 180992, 121062,
    182467, 35180, 203194, 97960, 197012, 213545, 148334, 150716, 15201, 132780, 57528, 226998,
    253942, 253610]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [16811, 44103, 63775, 31895, 17091, 41041, 31867, 124955, 28167, 188724, 134129, 193067, 210079,
    151009, 68407, 65176, 200854, 31997, 84476, 71073, 106755, 164722, 54352, 46161, 66969,
    216275, 51476, 73143, 96210, 120828, 178359, 2731, 77018, 79579, 1716, 142112, 155408, 180492,
    19895, 19959, 80022, 193274, 52930, 180992, 35180, 128865, 70476, 96376, 203194, 93096,
    197012, 4489, 213545, 197039, 151701, 150716, 208147, 132043, 15201, 153877, 117501, 88933,
    259124, 39736]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [77889, 50277, 48, 24010, 179, 68987, 127110, 77906, 24036, 44323, 76889, 86141, 31914, 188724,
    30915, 7105, 59146, 44261, 164010, 217298, 63808, 17091, 50687, 29602, 244, 25133, 81336,
    91852, 64035, 129356, 173949, 100734, 65944, 120788, 234066, 210093, 43816, 8414, 17182,
    65160, 22821, 38607, 31997, 32073, 59665, 17869, 7130, 40519, 51476, 189772, 69149, 119199,
    41124, 174490, 91638, 84604, 188655, 1232, 45071, 91680, 134129, 164234, 198268, 1894, 25874,
    120775, 45219, 170190, 103035, 61503, 8876, 138093, 200701, 86181, 127166, 18074, 178359,
    126901, 184846, 19654, 151137, 71125, 218363, 9746, 138347, 164539, 8894, 108097, 52151,
    155408, 68391, 62059, 17966, 50956, 18034, 7263, 170256, 200883, 60831, 210901, 164446,
    127210, 73333, 106630, 138397, 178426, 130187, 154707, 164722, 138161, 52683, 212408, 66969,
    234854, 121510, 26280, 11420, 175698, 231785, 217406, 167358, 87472, 71341, 121660, 209297,
    40804, 127970, 4098, 26338, 78751, 46575, 121285, 64441, 9257, 81536, 92345, 215953, 87797,
    198892, 175951, 184510, 106755, 82222, 66440, 102405, 190184, 53715, 46885, 138487, 33823,
    159595, 32578, 182418, 66976, 127622, 179549, 30096, 74277, 130304, 109013, 154779, 183341,
    100519, 88163, 39185, 32658, 52352, 40784, 128865, 35190, 53321, 216321, 125844, 32735,
    126984, 194263, 82601, 109544, 93096, 93113, 35241, 115829, 255950, 225737, 193783, 118861,
    264293, 219287, 74709, 180230, 103496, 242029, 4410, 142609, 71832, 177142, 197039, 91122,
    135131, 199163, 55479, 83198, 254331, 246482, 151701, 200367, 231437, 259819, 117079, 212200,
    225483, 244388, 171787, 132043, 239044, 104392, 139571, 244405, 233597, 257203, 236951,
    114906, 183503, 63186, 15298, 94829, 210539, 153877, 252817, 63334, 41777, 174393, 256485,
    226959, 37831, 129160, 225427, 139937, 254487, 15731, 83693, 205267, 150963, 196606, 241809,
    76274, 16000, 228805, 244114, 205485, 127327, 202951, 239158, 39736, 76768, 218936, 234399]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 22325, 95805, 115034, 107137, 28439, 6926, 50349, 17249, 158454, 70614, 42036, 50555,
    120828, 141238, 187316, 6989, 78727, 50612, 513, 179947, 607, 22960, 17799, 59472, 81327,
    1030, 125032, 22751, 68407, 27974, 203012, 220846, 28103, 157206, 178384, 7888, 192361, 38874,
    108807, 100149, 45094, 189711, 86504, 85853, 79579, 107289, 193274, 160466, 35565, 78120,
    64580, 20422, 95875, 18211, 25903, 60053, 7658, 96124, 25750, 2750, 3717, 183068, 99008,
    172923, 142137, 203999, 184809, 51888, 101090, 81841, 164758, 150058, 73630, 3262, 43669,
    108991, 128974, 32604, 10223, 158572, 90067, 221525, 233248, 229308, 24844, 227032, 117333,
    126319, 234583, 123876, 232115, 117472, 149701, 33288, 83664, 105174, 202754, 208669, 58901,
    80663]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [39, 179085, 22256, 22325, 29133, 31253, 115034, 107137, 22582, 33952, 17249, 50519, 41041,
    42036, 8326, 31242, 118232, 6878, 77938, 187754, 155775, 64966, 78727, 225601, 179947, 607,
    72997, 65816, 72667, 7081, 8271, 120828, 125032, 192, 33597, 100149, 59472, 2762, 192361,
    6969, 44470, 45016, 112338, 141203, 22968, 141254, 157206, 78415, 2750, 79579, 214398, 113380,
    18639, 160466, 35565, 120332, 81327, 22751, 61272, 44898, 25903, 60053, 91858, 96235, 81413,
    66050, 178384, 71073, 69156, 3717, 183068, 129430, 61521, 203999, 26590, 34837, 92589, 90755,
    120005, 117856, 189243, 150058, 43669, 108991, 173076, 233243, 32604, 96838, 195429, 90067,
    173223, 4553, 227032, 216649, 234583, 117501, 191731, 149701, 83664, 27882, 208669, 58901,
    112307]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [44103, 16811, 63775, 179085, 95805, 22325, 29133, 22582, 33952, 64966, 6878, 41041, 24106,
    187754, 8326, 124955, 41175, 192, 33597, 44898, 73143, 120828, 25274, 200854, 175870, 31473,
    65816, 45016, 193067, 207079, 72999, 68822, 96210, 227107, 22968, 17799, 84327, 229274, 7888,
    121583, 196876, 6969, 44470, 68407, 96235, 141203, 86170, 59472, 141254, 157206, 2762, 34837,
    188846, 193274, 53167, 216275, 121636, 129773, 170048, 45094, 112338, 98982, 51004, 120393,
    81695, 214773, 78415, 79579, 167774, 129430, 102507, 70776, 61521, 18639, 201984, 80022,
    73941, 173076, 32594, 96838, 185232, 125360, 152083, 234672, 35180, 69682, 61246, 42124,
    11770, 4091, 4489, 12979, 209213, 207724, 111245, 150716, 194164, 216649, 135491, 217032,
    154249, 126639, 63664, 259124, 85663, 112307]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63775, 69, 64929, 95805, 28510, 229, 85828, 41041, 42036, 6878, 187754, 187316, 59226, 22719,
    8326, 41116, 44395, 141083, 41175, 78727, 120828, 51004, 203012, 124955, 69028, 200854,
    125032, 175870, 43430, 18211, 43471, 227107, 78000, 34004, 40225, 66261, 68407, 44981, 96210,
    25224, 17799, 720, 28103, 157206, 124977, 193067, 113198, 229274, 102159, 120393, 192361,
    44470, 95961, 27974, 7658, 200665, 22968, 141254, 84327, 34473, 66050, 151023, 178384, 85853,
    77012, 212315, 216275, 69682, 79505, 64580, 125839, 45094, 91858, 96124, 59472, 52414, 2750,
    198553, 183068, 99008, 129430, 102507, 241191, 70776, 61521, 80919, 73941, 121977, 32594,
    142334, 69371, 185233, 65538, 128850, 234676, 35180, 2635, 71351, 4489, 171116, 24834, 207724,
    165511, 72128, 126319, 94675, 211983, 117472, 172217, 83664, 200017, 244014, 63664, 67912,
    203091, 22120, 85663]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [16811, 44103, 79446, 42314, 63775, 50277, 100706, 62, 68774, 33952, 6878, 187316, 149825,
    65816, 30895, 244, 25133, 22595, 63984, 168358, 77938, 76889, 44470, 81336, 41041, 17182,
    86147, 87404, 50519, 17091, 64035, 43471, 84327, 69028, 22968, 17799, 72693, 141254, 91607,
    227107, 22895, 72858, 68306, 210079, 72826, 150479, 124955, 28950, 51130, 59665, 84604, 91858,
    175847, 229781, 200854, 210093, 31532, 175870, 102184, 33680, 17869, 170204, 69008, 44981,
    73143, 238962, 91767, 200691, 96210, 68407, 1232, 25932, 8326, 59789, 38607, 72437, 44844,
    59838, 127158, 151009, 96015, 86055, 50956, 40318, 168805, 69393, 86170, 41124, 120393,
    114307, 73314, 60387, 46513, 125305, 125120, 194755, 121285, 52151, 19214, 52172, 174477,
    184761, 213148, 127603, 138397, 80022, 23485, 164722, 54352, 174701, 205553, 32496, 72512,
    85870, 193274, 126901, 31537, 184846, 2731, 115308, 103033, 214462, 78020, 149885, 89822,
    150929, 127214, 136106, 172923, 167774, 51792, 45941, 92275, 155408, 79591, 81622, 180824,
    201984, 115502, 87797, 23470, 65467, 20018, 101124, 9979, 66440, 2444, 108991, 35046, 47129,
    109353, 72536, 141959, 52930, 234852, 112541, 109465, 108674, 121583, 69682, 61246, 77419,
    99745, 11707, 2635, 35241, 1401, 194671, 69162, 182226, 86288, 168019, 218363, 158521, 118717,
    192480, 140342, 137849, 134472, 107204, 198861, 130169, 212467, 159104, 169561, 122287,
    101993, 29972, 147884, 41258, 52082, 151939, 127837, 150544, 23357, 241191, 81608, 35013,
    46069, 180492, 32239, 32164, 101033, 176406, 187801, 93193, 92640, 127642, 67004, 3373,
    120108, 10242, 217478, 219228, 52352, 216275, 9559, 93003, 234672, 35180, 34925, 113671,
    142027, 10654, 64580, 88023, 125839, 209297, 43863, 125397, 93113, 47236, 67116, 82144, 90745,
    134442, 77215, 10868, 192319, 136603, 121181, 46419, 173023, 51720, 174577, 51556, 52472,
    2284, 138093, 147920, 182418, 180966, 147409, 170600, 32658, 216321, 44050, 10726, 115449,
    10754, 203194, 20433, 10815, 109544, 102664, 91360, 103088, 264360, 176928, 88350, 187999,
    157549, 12298, 260696, 190385, 200985, 70830, 176978, 241994, 204171, 264335, 219023, 74566,
    155962, 165223, 165245, 55083, 171027, 248708, 4489, 229508, 128033, 55164, 231069, 213562,
    197039, 12979, 240395, 243910, 207724, 207261, 254323, 255506, 199194, 130936, 248533, 217678,
    69842, 122694, 122716, 151701, 158639, 67267, 190801, 232423, 116377, 36700, 155271, 62548,
    39461, 259506, 148414, 5061, 87001, 205741, 262508, 188941, 176516, 236377, 75009, 106939,
    113991, 212382, 112619, 232169, 199253, 249044, 262656, 255712, 188956, 116584, 221678,
    178723, 251283, 42878, 236205, 169683, 103895, 253455, 158746, 99870, 255983, 257326, 175650,
    212200, 111245, 244388, 216612, 255124, 111295, 94262, 148497, 151406, 132043, 239044, 242512,
    216649, 229349, 132401, 257203, 123701, 220719, 104704, 260139, 263318, 206937, 211983,
    225541, 41779, 215451, 21623, 227080, 128408, 244425, 257354, 94989, 124173, 198688, 49333,
    63428, 57667, 147241, 27745, 105125, 155642, 133081, 101548, 87112, 83693, 186838, 141628,
    172388, 188556, 252908, 83884, 76410, 83897, 97787, 214230, 192089, 176195, 76607, 16631,
    250396, 76677, 76704, 27864, 221065, 167070, 70253, 124677, 90850, 198633, 264246, 95708,
    162200, 95770, 64925, 234399]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [64929, 167116, 69, 24010, 24992, 95805, 64966, 44261, 38524, 17239, 68987, 72645, 179, 85828,
    70616, 188255, 120520, 59452, 28510, 40863, 163997, 40519, 97617, 40225, 7105, 59592, 179095,
    149928, 60304, 141791, 248501, 126850, 28640, 173952, 71023, 196911, 248485, 69149, 78811,
    91852, 200665, 137733, 193067, 18034, 25224, 34248, 60148, 24357, 45263, 68003, 59472, 97935,
    43482, 32073, 115180, 7305, 107676, 45219, 45071, 160023, 229274, 180755, 25874, 38632,
    168822, 91709, 34024, 1894, 52035, 200899, 32125, 19982, 29008, 194263, 31495, 86181, 188655,
    7658, 125070, 81503, 51004, 18972, 162334, 120368, 73477, 52439, 1594, 26005, 35302, 138347,
    125284, 129430, 164539, 2300, 196920, 69264, 68495, 46105, 220619, 149372, 130187, 61582,
    9931, 73941, 115565, 20392, 159610, 127708, 251637, 176485, 89939, 87472, 62059, 128828,
    216338, 127974, 4098, 32745, 51476, 77012, 19621, 19646, 189228, 78393, 125198, 201322, 87700,
    127532, 213207, 156740, 73181, 178411, 98196, 157282, 2882, 209318, 8876, 142112, 70776,
    81536, 60528, 200189, 178426, 9348, 154707, 198888, 82222, 73838, 164977, 109013, 154779,
    198753, 122074, 211242, 40784, 128850, 157383, 93362, 212416, 67063, 79505, 170567, 82086,
    32735, 82601, 176911, 93096, 26346, 127190, 29760, 181123, 199088, 207568, 249441, 12797,
    206896, 160716, 64691, 122759, 264382, 260214, 264396, 262994, 91194, 13679, 231256, 32830,
    160948, 186394, 263200, 147371, 205641, 204881, 104356, 94300, 123685, 211802, 264282, 235376,
    181842, 57348, 208374, 174393, 129160, 58526, 150436, 76702, 140206, 259124, 263379, 160292,
    218936, 163096, 230662]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [30844, 22220, 127110, 30915, 59146, 17200, 6995, 146631, 65798, 31914, 50624, 78000, 201255,
    198726, 8419, 31867, 72953, 207079, 120788, 25317, 28167, 31997, 24525, 72390, 8414, 192262,
    8388, 180466, 134257, 99008, 32132, 194597, 32594, 180838, 127516, 7744, 65160, 72752, 40453,
    91638, 45025, 45094, 86467, 81649, 96124, 18074, 18408, 85853, 29940, 212315, 34784, 60518,
    18620, 137890, 92313, 68853, 80919, 86675, 164744, 121977, 26217, 26239, 190284, 86596,
    128865, 53401, 18835, 251778, 126984, 147850, 71351, 32392, 71722, 219402, 55126, 222840,
    240477, 174147, 201231, 119297, 233711, 252819, 64836, 33164, 63480, 200017, 205485, 67912,
    203091, 89611, 253710, 124725]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [179085, 22220, 30915, 65787, 50487, 31277, 65798, 63777, 29133, 146631, 17200, 188273, 50624,
    6969, 68822, 51310, 59146, 201255, 31867, 72953, 70724, 29374, 225599, 33597, 207079, 168431,
    91732, 72999, 41072, 24057, 31997, 112338, 129290, 168922, 45094, 24525, 8388, 29706, 61442,
    134257, 32132, 68853, 9853, 19959, 188846, 194599, 30096, 180838, 136353, 121636, 129773,
    4091, 65158, 72752, 81649, 84476, 18408, 169040, 19654, 160008, 180466, 108926, 18620, 18639,
    137890, 164744, 53661, 207414, 184296, 173076, 3334, 71531, 32594, 180992, 30210, 42124,
    65298, 53401, 18835, 53440, 11770, 125391, 36148, 230488, 207852, 62927, 119297, 233711,
    33164, 72286, 154073, 88933, 205485, 105669, 146426, 39736]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [6797]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [6797]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [179085, 167116, 29133, 24010, 95805, 33597, 64966, 65787, 63777, 38524, 50487, 24057, 72653,
    24031, 179, 63877, 31895, 31277, 85828, 188255, 120520, 188273, 40863, 59146, 28167, 65798,
    68822, 51310, 70701, 22617, 146631, 81356, 25274, 60304, 179095, 70724, 167199, 91852, 141791,
    6969, 173952, 91577, 72953, 72999, 129290, 59472, 168926, 41072, 225599, 78811, 119828, 39885,
    28682, 134129, 207079, 29426, 40225, 170048, 18034, 40884, 71023, 28692, 41070, 8388, 29706,
    97935, 180755, 8271, 45227, 112338, 160023, 179182, 8122, 78743, 7955, 107676, 45050, 38632,
    45071, 84476, 87700, 108101, 220619, 19959, 130187, 192539, 211207, 102081, 7731, 18906,
    18304, 98982, 96235, 141203, 218670, 169040, 2762, 120368, 180466, 147455, 19085, 150535,
    129430, 79945, 196920, 198739, 81536, 26590, 68495, 18639, 25838, 46772, 188846, 146528,
    173070, 9931, 46160, 184296, 180838, 100864, 53139, 136353, 40784, 53246, 18796, 89939,
    121636, 129773, 62059, 86115, 82124, 29008, 4091, 39286, 44931, 45025, 188655, 125070, 81503,
    29918, 7305, 1831, 51930, 77018, 19621, 1894, 160008, 127745, 108926, 73477, 52439, 157439,
    1594, 61401, 156740, 200721, 1638, 178411, 98196, 157292, 8823, 3690, 35302, 173037, 38816,
    164539, 32125, 105892, 142112, 145633, 46596, 195405, 138554, 92266, 52511, 60528, 18620,
    200189, 207215, 137890, 19982, 81778, 71461, 154707, 90755, 230403, 138161, 157313, 96687,
    73941, 79060, 173076, 3334, 108995, 71531, 180992, 54125, 54157, 194787, 182467, 30218,
    157383, 24470, 12041, 42124, 65298, 53440, 11770, 125391, 194263, 82601, 80076, 100201,
    117927, 117964, 255950, 109633, 197012, 85226, 130494, 130730, 82970, 213545, 36148, 249441,
    55479, 251207, 116453, 13679, 137065, 193505, 227675, 13932, 72606, 192880, 56139, 263200,
    62927, 150716, 104356, 202575, 94300, 224945, 119297, 15201, 181850, 233711, 75901, 208374,
    33164, 72286, 154073, 186829, 88933, 251074, 77744, 126639, 154454, 205485, 65756, 133815,
    150436, 146426, 259124, 230662]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69, 22220, 68987, 196876, 59592, 86216, 187754, 206409, 91732, 29374, 24992, 45016, 201255,
    34248, 31867, 7105, 43482, 24525, 189735, 81649, 200665, 179185, 34024, 193067, 229274, 97617,
    72752, 44956, 149928, 18408, 137733, 113198, 248501, 8713, 200903, 32132, 68853, 46089,
    201156, 61582, 164744, 194599, 20392, 159610, 51476, 7632, 115180, 81450, 220837, 68043, 3667,
    127532, 1716, 117639, 168041, 53573, 207414, 32292, 47070, 40098, 69653, 18835, 173223,
    188900, 224197, 221625, 32830, 81298, 194164, 105038, 244782, 255767, 105669, 76702, 39736]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [30844, 22256, 22220, 68987, 30915, 44188, 25038, 189644, 31227, 149847, 187754, 78011, 196876,
    24106, 100751, 206409, 22582, 167158, 63936, 136264, 86216, 127422, 66287, 1289, 51336, 80746,
    175266, 207246, 25193, 44898, 45016, 189735, 91658, 65176, 66029, 137733, 218959, 23264,
    115254, 140441, 117639, 115688, 151177, 60211, 7783, 44956, 193597, 7632, 27981, 149928,
    98154, 98133, 18408, 248501, 68043, 81695, 135972, 3667, 71125, 138031, 200903, 1716, 138054,
    46799, 164744, 115007, 69653, 134815, 173223, 136374, 97960, 24811, 190512, 224197, 245376,
    56812, 252817, 153916, 231598, 57528, 105038, 253942, 253610, 255767, 253988]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [6797]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [6797]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [6797]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [6797]
private theorem eq55 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [24992, 50277, 48, 69, 22334, 64929, 167116, 77914, 149839, 65816, 163997, 63984, 59226, 229,
    30915, 44261, 244, 44434, 40864, 86147, 44470, 17182, 78727, 84405, 34004, 25530, 51476,
    200701, 43482, 86467, 119684, 45071, 7658, 81649, 96210, 198726, 147490, 167799, 64035,
    234474, 25224, 34248, 28616, 192262, 84604, 72437, 50612, 126850, 146662, 200639, 22895,
    45075, 73143, 29198, 134223, 72390, 129267, 193216, 7305, 50904, 184434, 34024, 118699,
    150479, 200665, 1384, 193065, 238962, 18137, 44981, 164245, 65094, 168413, 68003, 66050,
    129395, 115153, 229274, 141753, 22952, 200673, 200854, 151023, 81041, 68639, 89725, 91618,
    147546, 746, 91767, 61412, 107270, 35302, 212315, 32125, 174653, 9760, 168950, 23357, 18439,
    77012, 1435, 43605, 162334, 198770, 91960, 128840, 1608, 121221, 51556, 108880, 122287,
    180877, 113355, 113317, 9196, 99008, 125284, 179501, 51745, 106630, 19763, 19807, 60500,
    34784, 70776, 32239, 225651, 201322, 78020, 164299, 28744, 119870, 119883, 187707, 145546,
    125574, 167760, 2284, 61015, 92197, 241189, 81536, 60518, 86422, 128935, 99262, 151887,
    138126, 79828, 155900, 66530, 42733, 136842, 90061, 11980, 82060, 19478, 234676, 65581,
    119057, 12041, 54220, 128828, 32361, 32745, 86807, 11787, 60735, 169113, 127192, 147850,
    67106, 29760, 155440, 79895, 51951, 151137, 125198, 2822, 68353, 102373, 8876, 164539, 206454,
    61537, 80919, 115498, 23485, 78956, 109590, 147902, 82222, 175600, 26622, 206868, 82245,
    32298, 3052, 109118, 97633, 241807, 3102, 3161, 3753, 225052, 74254, 71273, 20192, 115577,
    71531, 164970, 11315, 26225, 130304, 125721, 172990, 121510, 42765, 54046, 142207, 201913,
    2540, 32641, 101736, 224376, 88179, 164852, 164868, 121563, 23538, 216275, 60610, 73667,
    102959, 122154, 226482, 54242, 148008, 251778, 127516, 93096, 82618, 32392, 93468, 71722,
    90745, 31595, 31684, 29940, 26462, 170475, 184761, 142157, 118472, 61566, 192385, 178426,
    134714, 9350, 68391, 198888, 81803, 140506, 106712, 28246, 47033, 101230, 81903, 20249, 73941,
    96732, 3373, 164977, 52869, 120108, 151195, 54022, 10419, 159610, 251637, 202053, 35180,
    115778, 112572, 82106, 92510, 157501, 2635, 85881, 244154, 129915, 109257, 215968, 115565,
    53002, 175708, 197599, 26291, 211018, 263924, 54898, 198560, 202136, 54954, 250792, 188376,
    181116, 231375, 195692, 125911, 142577, 248708, 128033, 55164, 142629, 213562, 194320, 165315,
    264415, 207617, 260409, 12822, 115057, 165362, 27161, 209564, 215023, 243768, 39447, 103560,
    250491, 241879, 241025, 244167, 243889, 229933, 206558, 203724, 62400, 138879, 254331, 83264,
    247352, 152608, 237246, 148263, 152675, 246482, 143079, 85334, 122724, 110260, 253189, 260216,
    55606, 231437, 152804, 140624, 237703, 237732, 185947, 149509, 90485, 139039, 246568, 205741,
    55699, 47740, 143242, 13679, 176501, 176005, 141519, 260225, 221655, 165632, 93552, 199253,
    13829, 185976, 55767, 247869, 213604, 225314, 253418, 214318, 244304, 158686, 181462, 239912,
    240480, 140756, 230745, 55873, 215190, 143415, 13895, 21039, 159921, 215289, 215301, 232492,
    239937, 122923, 234217, 116816, 37068, 14210, 224650, 199367, 250829, 264421, 115021, 231983,
    153271, 56460, 144030, 37189, 14325, 100900, 251543, 238478, 140804, 62691, 192932, 210430,
    252668, 166017, 202502, 223088, 166036, 101796, 255746, 238764, 48421, 14425, 14458, 108434,
    147147, 178796, 80275, 118938, 56627, 227978, 104252, 21489, 233950, 56666, 236099]
private theorem eq56c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [211680, 225483, 244396, 80352, 244581, 205641, 104356, 219760, 250967, 139520, 94311, 258374,
    220459, 188265, 75587, 117164, 177776, 253232, 30551, 212976, 104560, 188500, 263685, 112757,
    6170, 123685, 117276, 200842, 237945, 75756, 221801, 229675, 104704, 151672, 235376, 63132,
    195199, 254440, 126319, 115090, 114910, 191436, 63172, 258420, 181752, 193977, 166385, 197238,
    170015, 210525, 123858, 94829, 144504, 186587, 101820, 216203, 98639, 169243, 249766, 229580,
    206728, 211983, 250636, 132754, 126452, 202697, 246799, 174393, 238838, 64836, 187605, 6484,
    260305, 219997, 40831, 254087, 253944, 180447, 258446, 259271, 100125, 198688, 49333, 119176,
    166525, 83623, 196460, 133106, 15731, 246882, 218110, 67761, 87147, 199812, 205709, 105205,
    220825, 162872, 261790, 240827, 215558, 236995, 76298, 105306, 260331, 191959, 70224, 208592,
    178991, 174992, 41879, 89304, 95602, 145145, 145161, 95626, 58483, 38213, 214221, 200017,
    16569, 63664, 126648, 209124, 38328, 203626, 76708, 145371, 240858, 76744, 84163, 80646,
    67912, 203091, 90634, 160292, 264444, 31172, 247325, 220315, 259144]
private theorem eq56c450 : m56c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1) (c56c0
  ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [31756, 22285, 16870, 29133, 39787, 22308, 24010, 7014, 127123, 188241, 6999, 6932, 167150,
    127112, 158473, 363, 167205, 86141, 38526, 25182, 28032, 68817, 167159, 50466, 64987, 59241,
    64055, 17083, 50378, 169966, 59278, 158454, 72645, 76904, 398, 59398, 40519, 25361, 179095,
    28197, 33596, 106543, 29410, 59545, 63846, 164133, 25932, 72741, 155681, 32003, 120687, 17966,
    7766, 69009, 198268, 8189, 248509, 230382, 184692, 22821, 108809, 45011, 114283, 137683,
    157036, 22776, 168942, 8414, 44725, 7744, 38707, 31987, 64274, 168811, 987, 175843, 545,
    141083, 66652, 91732, 17689, 66261, 40324, 31495, 120788, 18329, 27974, 113161, 137733, 31280,
    7833, 67974, 50956, 1156, 96124, 129356, 7865, 59472, 24171, 175824, 174406, 33662, 231859,
    69211, 40550, 40453, 45094, 72913, 91669, 127166, 102122, 216267, 8302, 1577, 157282, 169898,
    51099, 78811, 60295, 18074, 95912, 7717, 168431, 25351, 31966, 71408, 156781, 159010, 8806,
    70878, 108097, 137487, 109097, 26640, 115720, 61917, 53180, 128858, 41120, 68409, 91848,
    125070, 91680, 18007, 134124, 141875, 138304, 66317, 73181, 140416, 150558, 140446, 99372,
    18620, 134345, 187933, 28966, 47340, 86675, 134561, 82325, 172944, 204064, 26195, 92780,
    152158, 82005, 141988, 107820, 99633, 218645, 3976, 19413, 108119, 52352, 1336, 114455, 46437,
    214389, 42602, 185002, 113380, 25677, 106553, 138093, 102298, 184750, 19264, 134361, 170727,
    73553, 167968, 192533, 96301, 98316, 164744, 52683, 134557, 61661, 98790, 35378, 112504,
    246365, 203502, 190083, 74264, 20182, 53781, 174713, 121977, 79071, 147413, 32604, 115740,
    73983, 20265, 162991, 3383, 54486, 32619, 211207, 87931, 147706, 66227, 61777, 98220, 195181,
    137646, 165049, 248985, 194778, 53115, 10444, 190284, 114433, 106785, 234102, 230861, 112428,
    99519, 26932, 125844, 129766, 203194, 65605, 26346, 71351, 9602, 96399, 258347, 71995, 213623,
    217816, 75117, 253062, 116652, 262925, 222920, 216410, 160171, 193863, 222949, 108627, 253451,
    263018, 157135, 13994, 131500, 116803, 237173, 257543, 14228, 241917, 233511, 203108, 131620,
    67441, 227144, 123183, 37240, 213748, 186314, 194648, 217899, 212889, 117030, 216672, 216815,
    98874, 263075, 132416, 27579, 209770, 228014, 186545, 209015, 174357, 227181, 241349, 128384,
    207158, 212023, 212741, 218031, 210569, 247206, 119131, 95196, 199780, 234725, 49509, 148816,
    213982, 83693, 154301, 245501, 33922, 238561, 149102, 203077, 250392, 84097, 16695, 33509,
    124740, 16774, 162896, 90668]
private theorem eq57 : m56 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25020, 22219, 63731, 41982, 30850, 173949, 167131, 91488, 7105, 60258, 44323, 8388, 198061,
    7327, 44278, 22496, 188655, 183704, 174430, 146624, 405, 18028, 68461, 78751, 183216, 38566,
    45193, 50920, 193043, 25736, 31848, 115382, 190207, 17036, 50882, 41345, 60087, 69084, 175870,
    77204, 118710, 1692, 60930, 106034, 84969, 72551, 68987, 146648, 40984, 65160, 23165, 1030,
    81450, 65967, 22909, 101623, 198072, 192312, 164424, 170356, 107219, 19952, 87826, 29843,
    39045, 114333, 136129, 157336, 109013, 46301, 211230, 26280, 200210, 210812, 3571, 18835,
    3639, 206010, 108216, 47884, 5120, 204524, 27452, 49065, 117333, 68517, 217996, 166544, 15778,
    49659, 215694, 208635, 200593, 244115, 200803, 58780]
private theorem eq58 : m57 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [25020, 95805, 70616, 173949, 29382, 31914, 31188, 217298, 87404, 7105, 44395, 42036, 45611,
    44598, 8388, 44323, 188724, 44278, 188655, 581, 25736, 78743, 18028, 167326, 72826, 77922,
    31848, 97617, 146648, 17091, 60087, 190207, 59789, 65160, 17575, 25718, 59592, 34187, 22909,
    174430, 192480, 127210, 73529, 106034, 84969, 90775, 23165, 129331, 81450, 188292, 213207,
    138347, 8894, 170356, 107219, 164722, 92640, 183163, 32578, 216897, 216298, 109013, 61792,
    26280, 200210, 113671, 53321, 71341, 3571, 47884, 98426, 116621, 5120, 199300, 188452, 161059,
    140782, 148638, 49065, 257203, 75733, 117333, 68517, 218335, 104805, 99183, 111568, 166544,
    215694, 218894, 222011, 200593, 244115, 187272]
private theorem eq59 : m57 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 18 24 m59 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [30846, 25020, 95805, 70616, 63731, 28884, 6824, 31188, 126799, 44395, 29136, 43430, 97482,
    87404, 44598, 182990, 217298, 164010, 72826, 7105, 68461, 41070, 91607, 141, 97617, 22719,
    146807, 210735, 80839, 127210, 122211, 88310, 59789, 45611, 24288, 167326, 81503, 175870,
    138347, 43964, 117644, 46596, 41398, 155416, 92640, 35408, 29843, 109013, 26280, 35873,
    170567, 12078, 148638, 245144, 176362, 75729, 115087, 99183, 57348, 189486, 15778, 149021]
private theorem eq60 : m57 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [70280, 25020, 22219, 95805, 63731, 70616, 28884, 50325, 167131, 163974, 91488, 30850, 6824,
    29136, 43430, 7327, 44278, 87404, 33574, 22405, 168881, 146648, 7105, 63902, 200171, 17248,
    212791, 45611, 50537, 50920, 25736, 25235, 174430, 198072, 28056, 40984, 17036, 78751, 65160,
    183216, 81450, 65967, 22909, 134303, 92589, 19952, 87826, 136876, 170679, 64482, 3271, 3904,
    200210, 11688, 122211, 27321, 47884, 5120, 237754, 204524, 168377, 211440, 110961, 253096,
    15778, 208586, 208635, 244115]
private theorem eq61 : m57 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [95805, 72358, 24010, 22308, 84, 7014, 70616, 6995, 39901, 28510, 17200, 28167, 87404, 70598,
    40863, 22719, 40519, 76904, 86141, 217298, 164010, 7105, 72645, 97617, 59452, 41041, 43430,
    173949, 25375, 33596, 29136, 18034, 175843, 17239, 44395, 7744, 59789, 17966, 25932, 179095,
    29410, 41116, 32073, 59592, 7327, 162265, 248509, 45611, 45219, 134087, 119815, 545, 29602,
    17799, 51033, 51180, 8057, 71023, 198061, 581, 8414, 230382, 22821, 18240, 102184, 78000,
    69028, 124977, 8189, 66261, 50956, 86181, 45263, 1232, 34215, 72826, 44598, 141083, 91732,
    91638, 72858, 137733, 59472, 7717, 210079, 117648, 8171, 155681, 17920, 189799, 7833, 102159,
    108809, 72752, 40453, 25874, 68407, 167326, 45094, 78803, 125164, 28103, 178384, 31495, 31987,
    1336, 96124, 50624, 175870, 81503, 127166, 124955, 129356, 115044, 168431, 231717, 149297,
    9083, 169898, 20392, 52352, 71341, 66639, 129331, 125070, 91669, 51004, 22863, 41070, 73322,
    52439, 192480, 34631, 173023, 214368, 150558, 121285, 8894, 99372, 92275, 127603, 84872,
    174701, 43669, 147413, 32594, 115741, 66556, 26280, 248977, 35873, 39160, 108119, 69371,
    237278, 96911, 127704, 102938, 128858, 113669, 69246, 125844, 126984, 194263, 155916, 188655,
    164234, 151896, 197567, 184846, 86375, 64366, 198553, 157282, 159786, 92036, 164446, 127210,
    125120, 106553, 108097, 207401, 69264, 203988, 18620, 19264, 9853, 101033, 130187, 101126,
    192533, 86675, 164722, 164744, 194597, 32496, 33823, 77382, 10111, 93276, 20184, 73983,
    130062, 54498, 125735, 24735, 39185, 88207, 190284, 40784, 99519, 53321, 170567, 11707, 32735,
    165086, 4098, 176911, 141283, 91360, 69259, 85853, 52414, 78393, 64203, 213207, 175282, 46419,
    73181, 100978, 159104, 138347, 79587, 68495, 46105, 107219, 134518, 26087, 87797, 185013,
    176406, 129950, 80957, 73838, 92640, 84958, 212408, 183163, 35378, 179253, 112504, 190093,
    216897, 182418, 121977, 127642, 32619, 109013, 127897, 190320, 194778, 26932, 26346, 71351,
    240147, 264293, 4410, 122480, 249455, 12797, 197039, 242056, 122523, 157677, 36200, 171116,
    24834, 27199, 249466, 254748, 242434, 122581, 36404, 262558, 141670, 103606, 233291, 4860,
    149907, 264382, 190801, 222840, 116377, 262994, 87001, 222487, 262652, 188941, 27321, 116541,
    221678, 116621, 188584, 199300, 264460, 116652, 75197, 188452, 253451, 236453, 42949, 75200,
    14063, 208946, 237173, 56406, 62665, 143976, 211560, 249077, 253096, 56487, 67441, 224720,
    213748, 262675, 123311, 245987, 226734, 238768, 255593, 203295, 212200, 139475, 204881,
    104375, 149655, 264282, 236344, 249198, 183499, 43849, 123824, 209015, 99183, 227181, 139624,
    241345, 57348, 224988, 41779, 70085, 208374, 173431, 212023, 247206, 252867, 49699, 135705,
    259645, 221198, 244114, 244014, 133769, 192089, 222334, 90615, 241163, 159974, 253710, 124725,
    248126, 218297, 124742]
private theorem eq62 : m56 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [30844, 31756, 16870, 97476, 127112, 6938, 167205, 29133, 167150, 59278, 27956, 59398, 31914,
    42036, 38526, 70316, 72741, 238660, 25182, 167159, 95912, 50828, 6974, 59601, 113161, 59545,
    22776, 168942, 8388, 174406, 69211, 63846, 50466, 120788, 7865, 44725, 25351, 7941, 68987,
    65160, 7766, 64274, 987, 38724, 60295, 8302, 214389, 147884, 113380, 187933, 64532, 84761,
    234102, 84790, 17091, 7731, 51099, 1156, 86076, 114283, 91852, 160023, 183068, 127837, 174659,
    137487, 68853, 28966, 73553, 96301, 3178, 32578, 174713, 74026, 82005, 141988, 98220, 195181,
    19413, 32658, 185401, 112541, 65538, 60626, 54178, 129766, 125391, 96399, 49065, 132416,
    228014, 100074, 260148, 212741, 243069, 186765, 199780, 261751, 234725, 49509, 83693, 154301,
    226148, 218894, 200593, 27882, 163096, 16774]
private theorem eq63 : m62 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [30844, 44103, 16811, 63775, 38524, 127110, 120520, 42036, 168356, 100706, 31914, 41175, 68987,
    146631, 25133, 25317, 63808, 65160, 50828, 179, 141254, 229781, 120788, 59838, 141791, 72953,
    97935, 158454, 17091, 27974, 149928, 60304, 8388, 183068, 25558, 160023, 102100, 113160,
    59545, 182226, 147884, 187421, 138397, 32658, 212416, 77419, 64580, 226457, 46343, 93113,
    7731, 38607, 41124, 69008, 91709, 69393, 18074, 25750, 81751, 25980, 102327, 117750, 87700,
    218363, 209318, 219148, 2300, 127837, 52172, 61521, 79966, 68853, 28966, 154707, 106755,
    98316, 73910, 66969, 54458, 85862, 112541, 93003, 10654, 67063, 125839, 121660, 10726, 53401,
    18835, 29008, 82148, 229900, 55126, 160716, 217678, 127023, 158639, 247100, 106904, 148414,
    94300, 174147, 49065, 225541, 257346, 129160, 132910, 87112, 83693, 205485, 221065, 202951,
    89611, 22156, 218936, 163096, 64925, 234399, 218576, 230662]
private theorem eq64 : m62 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 18 24 m64 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [30846, 44103, 16870, 16811, 97482, 68774, 29133, 63775, 63731, 167205, 38524, 100706, 6878,
    6932, 17091, 380, 70567, 63777, 187316, 25133, 68987, 167788, 95912, 141254, 91607, 179,
    44200, 17156, 18216, 164141, 157213, 51165, 174406, 141, 7766, 208753, 159768, 7783, 69008,
    160023, 59838, 91709, 69393, 81405, 182226, 113380, 203772, 176669, 187421, 147965, 32658,
    122086, 64580, 209297, 170660, 38607, 1115, 86076, 115180, 59545, 1411, 18973, 1894, 66702,
    120368, 218363, 193676, 127837, 194755, 106657, 174659, 187933, 162989, 74026, 93362, 176485,
    77419, 10654, 3548, 10726, 46343, 100194, 165223, 235965, 74919, 74943, 39461, 148414, 244074,
    201231, 260148, 21623, 257354, 129160, 199780, 234725, 154301, 189463, 128561, 221065, 124649,
    218936, 95770, 64925, 90668]
private theorem eq65 : m62 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 24 m65 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [30846, 179078, 68774, 97482, 16870, 22285, 63731, 29133, 127112, 6932, 167205, 59398, 28884,
    44200, 70567, 167150, 31914, 42036, 167159, 95912, 141254, 32003, 40550, 141, 44323, 91607,
    157213, 17156, 114283, 164141, 145480, 197500, 102122, 174406, 120788, 164042, 81405, 59545,
    22776, 168942, 231859, 25351, 7766, 64274, 987, 60295, 1411, 66702, 182226, 210735, 113380,
    193676, 42210, 26606, 187933, 19413, 93362, 234121, 170660, 63846, 17091, 51099, 91848, 33680,
    91709, 18007, 18074, 113161, 8302, 1794, 126901, 18973, 18470, 229698, 120368, 255998, 168019,
    214389, 80839, 194755, 43964, 117644, 203772, 174659, 28966, 96301, 68641, 174713, 162991,
    74026, 211207, 43697, 82005, 141988, 195181, 54057, 64532, 19454, 53180, 106785, 122086,
    234102, 112428, 29897, 87495, 165223, 185664, 83120, 69813, 206538, 176362, 228014, 49217,
    257354, 199780, 234725, 49509, 154301, 149021, 250767, 64925]
private theorem eq66 : m62 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [6797]
private theorem eq67 : m56 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [6797]
private theorem eq68 : m56 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,0,1) (7,8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,0,1) (5,8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,0,1) (3,8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,4,-1) (1,0,1) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,4,-3) (1,0,1) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,4,-3) (1,0,1) R06.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,4,-1) (1,0,1) R06.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,4,3) (1,0,1) R06.union m56 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,4,1) (1,0,1) R06.union m56 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,4,1) (1,0,1) R06.union m56 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (3,0,1) (-3,4,3) (1,0,1) R06.union m56 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 23 dirs17 dirs23 (3,0,1) (-1,2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,0,1) (0,1,0) (1,0,1) R06.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 23 dirs17 dirs23 (3,0,1) (0,1,0) (1,0,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo2.R06.PosY
