/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R06Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R06.PosY
/-- Packed bitset 0 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask0 : Nat := sunMask% [
  "f447f4545f54c5f6d444f6f45d5757feeefe44f754c467df4466754f46ff4f46f64f4e5cffffff54465f5f",
  "d7f5fef654ffffff654655cfcfdc4d46f455577ffffffff64e56ff6ff4ff0080g12/8ff4f09f1193ff22f3",
  "8f0080cf66e48f80f58f00ff8f00f28f2c88af22f28f008f9f9191fff4cfaf00a0ef0085cf64c48f00afcf",
  "04a1ffffffff4cc5af2fa2g290/4f6fcfcfccc446c4ccfffc555757f6666666666644e6ec44666544f6ff4",
  "666f75fce4c6ff6f64446445fd7f5fcdedcf546444547474f4644444e64555f75fffffff44e444f464g13/",
  "b1119119f5f1311137ff3f331191113133911111b91131ff1111f31f1d193f33f31119119f9119ff777731",
  "5531ffffff1f1135f5193113193dfffffff5fd553f1111ff8888888f8a888c8f88fcf899999bfefbfabeea",
  "fa88ba88aaaaab888cg10/8c8aafaafa888c889fb999ffdcccaac88ca988898ff8898c98b98888a9ffffff",
  "fccccd8f8888f81c00ffffff889c9808g11/e7e668f1c000cbec0083cf1999dffffffff8f9c88ff3efa081",
  "cff1f9d11ff5c44281d05091c010f3c000c1ce0081c2fffffffff7ff70f5c00f0809f22efbfa0909f00f4f",
  "f11919ff6a2bfffffff88f2ff2083bf0088ff8084ff9f9dff2fa2ff008f9f1f919fffd4dfffffff05809f8",
  "f889fffffffc898bg13/1fbfdfff8f882f2f108f0f803ffff11f1ff3ffafaa1f1f110faf800f0f2f8f0fff",
  "ffffff8fff082f2ff20f0f041f9f11ff5f442fff002f2f274f4f4f4f0f200f0f21ffffffff4f4c8f1f01f0",
  "4a10444f5680c09133f7ff115113f6e23a00c0305062f024443188cfff0440f6ff4c18bf7bf388e8981fd1",
  "13fd555f20ff301159112f4818054030404031fffffff46c54fffffff232a21f1f91a236b251f5f1131197",
  "f632a20211f000328f6232e58998ff223ff20f5f88ff32f2ffffff5fd5f5fe54d528f4800912890f108094",
  "10a80110a1fffffff45cc42f5480f4f00304ff2fdcf4c615fff2fffffffff222f5f11315f39304f0238cff",
  "ff0ffff22ffc0bffffff04f6021ff113fdfcce24f04605f0034ff4f694f16244f0f3fffffff4fcf60ff102",
  "ffffff999ff9888fff88fff89d9ffbfeaffag12/888ffdcaffff888ffb8f8ff8afaffacc8ff8fffffffcff",
  "fca8aff8a98ff9ff8fff8d8ff88f8g10/cdffc8fcff8f600f8f22f6af22aaaf0f4f8fdffdffef22af6666e",
  "f02288f00229f110fff111fbff0cf8ff22faff340aff915bfc544cf00048f1004fff00fff4002cf0002fff",
  "fffff44c4cff0809f21ff83f3ffb9911f9ccfcfc1f51fff672faffffff4032f86232fb0010ff0090fa0f1d",
  "fd2f32faf010f8g12/e010f80110ff0f10f8f513f90010f9fffffff45cfc3f32faf000f211fff1f0048001",
  "f4f0191513ffffff00f0001133910000259119ff0200f24f1c0a2ff2f2000f01g18/2322a3ff0401440020",
  "454465fffffff46f440f0001g145/00000c88f98cf1080c0f4f055555ff766665f51114faa804454754444",
  "fff00ff24f2c09ff6ef64140005fd195fd555d7446445900094f80084400204000f1fffffffdccecff02f0",
  "f00000100f08ffffff22f6f2151113ffffff0020001022818000216766ff0444f20f8c08ffffff200800ff",
  "fffffc5444319111f10f010f0000f40f281119b5fffffff5fd550f0001g146/4f11cf4f10cf6290cff6f0d",
  "ff313ff6232cf4250cf6390cf52f1ff42ffef42f2df5f99ef67f2g15/edcef42f0cf4235cf5210cf6230cf",
  "c231ffffffff4e54cf4210ff4444ffffffffc4c4fff4f6ff5557ffffffff6666ff66c5ff44ffff54ffff46",
  "f6ff5d7dff66f6ff6444ffd5ffff5f44ffffffff4445ff4f46ff446fff44f5ffffffff6c44ff4444ff0042",
  "ff2f62fffffffffcf8ffffffff6272ff0040ff22e2ff0069ff08ffff44ffff1d59ff22f2g14/df55ff1041",
  "ff0441ff2f60ff40e0ff6465g19/6f444ffffff90f481d1f4f0fffffff7f733f2f40090f68f90f5a190f4f",
  "f9ff4f29ffc98ffffff90f5009ff751fdf5d5b0f41091f411bff62394f42092f421fffffffcffcc9ff4f8f",
  "2408f0f0f8fa2f2bf02f6ff1311fff622af0f00affe66cfc644ef8a88ff8280ff0f0e8f3f22ff06008ffff",
  "ffffe54cfffffff03008f0f428f4600eff200affffffffecccf4f028ff81002ffffffa81fa208f4f2f9191",
  "bfe3f22f812024e32822a10230a10fff810f22f5c0a2f32f2091082fffffffc54f6f8f0020f100f8f9f8a2",
  "e32220f1023fffffffe7ee60ff00af20081220f80a20080f2f4f03b1593f622aa260280baaa882202a16f4",
  "0ff67f4ffaffc982f22f2ffffff7fd191ff54c42200c02300c12f8088ffffff3200a1fffffff6ccc4g151/",
  "19111f00f00f1119ff8f4g10/22f2f0f008fcaa88f66667fff0fff800f6ff4c4cff2ff2fffffffff511fc5",
  "c44f00000f18009ff8c89f4482ff000f1fffffff46c44fff22f"]

/-- Packed bitset 1 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask1 : Nat := sunMask% [
  "f44654444f54c4f6d444f6f4555757feeefe44f6544466df4446754f46ff4f46f64f4e5cffffff44465f5f",
  "d7f5fc5654ffffff454655cfcedc44467455577ffffffff44e54ff46f4ff0080g12/8ff4f09f1193ff22a2",
  "8f0080cf66c48f00f18f00ff8f00f28f0c88af22f28f008f9f9191ff54cfaf00808f0081cf44c48f00af8f",
  "00a1ffffffff4cc4af2fa2g290/464fcccfccc446c4ccfefc555757f666666666664466c444466544f6ff4",
  "446f64f4e4c6f66f64446445fd7f5fcdecc6446444546454f4644444664555775fffffff44e444f464g13/",
  "91119111f5f1111113f733331111111133911111311111ff1111f31f1d193f33f31111111f9111ff777731",
  "1111ffffff1f1111f51131111131fffffff55d551f1111ff8888888f8888888f88fcf899999bfeaafaaaaa",
  "fa88aa88aaaaab8888g10/8c88afaafa8888889f9999fcdccca888888988898ff8888c88a88888a9ffffff",
  "fccccc8f8888f81c00ffffff889c8808fcfffffffffe7e660f1c00083e80081cf1999dffffffff8f9c88ff",
  "3ef2081cff1f9d11fc5c44281c00091c010f1c000c1c20081c2fffffffff7f770f1c00f0809f22afbf8080",
  "9f00f4ff11919ff6a2bfffffff00a2ff0080bf0080ff0080ff1f9dff2fa2ff008f9f1f919ffcd4dfffffff",
  "01809f8f889fffffff8888bg13/1f9f9fff8f880f0f008f0f801ffff11f1ff3ffafaa1f1f110f2f800f0f2",
  "f0f0fffffffff0fff082f2ff20f0f001f9f11ff5f442fff002f2f234f4f4f0f0f200f0f21ffffffff4f440",
  "f0f00f04010444f5480409033f7ff115113f662320040100062f000403188cfff0040f2ff4c183f73f388c",
  "8981fd111fd555f20ff101151110f4010044030004031fffffff44c54fffffff232a21f1f91a232a211f5f",
  "1111193f632a20010f000328f0010a18898ff223ff20f1c88ff32f2ffffff5fd5d5fc54c420f0800110810",
  "f10800410a00010a1fffffff45cc40f1080f4f00204ff0fc4f4c604fff2fffffff6f222f5f11315f39304f",
  "0238cffff0ffff20ffc0affffff04f0021ff113fcfcce24f00205f0034ff4f604f02204f0f3fffffff4fcf",
  "60ff002ffffff999ff9888fff88fff8999ffbfeaffag12/888ff988ffff888ffa8f8ff8afaffa888ff8fff",
  "ffffcdffca88ff8898ff9ff8fff8c8ff88f8g10/ccffc8f8ff8f000f8f22f2af222aaf0f4f8fddddff6f22",
  "af6666ef02288f00029f000fff111fbff0cf8ff22faff0008ff9119fc544cf00008f1000fff00fff40028f",
  "0002ffffffff44c4cff0008f01ff8333ffb9111f9ccfcfc1f11fbf632faffffff0032f82232fb0010ff001",
  "0fa0f1cf82f32faf010f8g12/2010f80110ff0f10f8f511f90010f9fffffff45cfc2f32faf000f011fff1f",
  "0008000f4f0111113ffffff00f0001133910000211111ff0000f20f0c082ff2f2000f00g18/232223ff000",
  "0040020444465fffffff44c440f0000g145/00000c88f88cf008040f4f0555557f666665f11114f2280444",
  "4654444fff00ff24f0c086f66f64000005f9111fd55556444444100014f00004400204000f1fffffffcccc",
  "cff00f0f00000000f00ffffff22f6f2111113ffffff0000000022800000216666ff0000f20f0c08ffffff0",
  "00000fffffffc5444311111f10f010f0000f40f20111131fffffff55d550f0000g146/4f10cf4f10cf4290",
  "cff6f0df5313ff6232cf4210cf6290cf42f1cf42ffcf42f2df5f19ef62f2g14/dedcef42f0cf4211cf4210",
  "cf4230cf4231ffffffff4e54cf4210ff4444ffffffff44c4fff4f4ff5557ffffffff6666ff66c4ff44ffff",
  "44ffff44f6ff5d5dff66f6ff4444ffd5ffff5f44ffffffff4445ff4f44ff446fff44f5ffffffff4c44ff44",
  "44ff0040ff2f62fffffffffcf8ffffffff2262ff0040ff22e2ff0061ff00ffff44ffff1d59ff22f2g14/55",
  "55ff0040ff0041ff0f40ff0060ff4465g19/4f444ffffff90f48090f4f0fffffff7f73390f40090f68f90f",
  "42190f4ff9ff4f29ffc08ffffff90f4009ff511fdf555b0f40091f401bff62294f42090f421fffffffcfcc",
  "c9ff4f0f2008f0f0f8fa2f2af02f4ff13119ff622af0f008ff666cf4644ef8a88ff0200ff0f0c8f2f22ff0",
  "2008ffffffffe54cfffffff03008f0f008f0600aff200affffffffecccf0f008ff81002ffffff881f8208f",
  "4f2f91113fe3f22f810020832820810230810fff810f20f1c0a2f32f2081002fffffffc54f6f8f00209100",
  "f8f9f8a2e32220f1023fffffffe7e660ff002f20080220f80a20080f2f4f0331193f622a2220080aaaa882",
  "200a12f00ff66f4ff2ffc882f22f2ffffff3f9191fe54c42200802300812f0080ffffff2200a1fffffff64",
  "cc4g151/11111f00f00f1119ff0f4fffffffff622f2f0f000f8aa88f66667fff0fff000f2ff4c4cff2ff2f",
  "fffffff9111fc5444f00000f10001ff8888f4002ff000f1fffffff44c44fff22f"]

/-- Packed bitset 2 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask2 : Nat := sunMask% [
  "f447f4545f54c5f6d444f6f4555757feeefe44f7544467df4466754f46ff4f46f64f4e5cffffff54465f5f",
  "d7f5fef654ffffff654655cfcfdc4546f455577ffffffff64e56ff6ff4ff0080g12/8ff4f09f1193ff22f3",
  "8f0080cf66e48f00f58f00ff8f00f28f2c88af22f28f008f9f9191fff4cfaf00a0ef0085cf64c48f00afcf",
  "04a1ffffffff4cc5af2fa2g290/4f6fcfcfccc446c4ccfffc555757f666666666664466ec44666544f6ff4",
  "666f75fce4c6ff6f64446445fd7f5fcdedcf546444547474f4644444e64555f75fffffff44e444f464g13/",
  "b1119111f5f1311137ff3f331111113133911111b91131ff1111f31f1d193f33f31119111f9119ff777731",
  "5531ffffff1f1135f5193113193dfffffff5fd553f1111ff8888888f8a888c8f88fcf899999bfefbfabeea",
  "fa88ba88aaaaab888cg10/8c8aafaafa888c889fb999ffdcccaac88ca988898ff8898c98b98888a9ffffff",
  "fccccd8f8888f81c00ffffff889c9808g11/e7e660f1c000c3ec0083cf1999dffffffff8f9c88ff3efa081",
  "cff1f9d11ff5c44281d05091c010f3c000c1ce0081c2fffffffff7ff70f5c00f0809f22efbfa0909f00f4f",
  "f11919ff6a2bfffffff00f2ff2083bf0088ff0084ff1f9dff2fa2ff008f9f1f919fffd4dfffffff05809f8",
  "f889fffffffc898bg13/1fbfdfff8f882f2f108f0f803ffff11f1ff3ffafaa1f1f110f2f800f0f2f0f0fff",
  "ffffff0fff082f2ff20f0f041f9f11ff5f442fff002f2f274f4f4f4f0f200f0f21ffffffff4f4c0f1f01f0",
  "4a10444f5680409133f7ff115113f6623a0040305062f024443188cfff0440f6ff4c183f7bf388e8981fd1",
  "13fd555f20ff301159112f4818054030404031fffffff46c54fffffff232a21f1f91a236b251f5f1131197",
  "f632a20211f000328f6232e58998ff223ff20f5f88ff32f2ffffff5fd5f5fe54d520f4800112890f108014",
  "10a80110a1fffffff45cc42f5480f4f00304ff2fd4f4c615fff2fffffffff222f5f11315f39304f0238cff",
  "ff0ffff22ffc0bffffff04f6021ff113fdfcce24f04605f0034ff4f614f16244f0f3fffffff4fcf60ff102",
  "ffffff999ff9888fff88fff89d9ffbfeaffag12/888ffdcaffff888ffb8f8ff8afaffacc8ff8fffffffcff",
  "fca8aff8a98ff9ff8fff8d8ff88f8g10/cdffc8fcff8f600f8f22f6af22aaaf0f4f8fdffdff6f22af6666e",
  "f02288f00229f110fff111fbff0cf8ff22faff340aff915bfc544cf00048f1004fff00fff4002cf0002fff",
  "fffff44c4cff0809f21ff83f3ffb9111f9ccfcfc1f51fff672faffffff4032f86232fb0010ff0010fa0f1d",
  "fd2f32faf010f8g12/6010f80110ff0f10f8f513f90010f9fffffff45cfc3f32faf000f211fff1f0048001",
  "f4f0111513ffffff00f0001133910000251119ff0200f24f1c0a2ff2f2000f01g18/2322a3ff0401440020",
  "454465fffffff46f440f0001g145/00000c88f98cf108040f4f055555ff766665f51114f2a804454754444",
  "fff00ff24f2c09ff6ef64140005fd195fd555d7446445100094f80084400204000f1fffffffdccecff02f0",
  "f00000100f08ffffff22f6f2151113ffffff0020001022810000216766ff0444f20f8c08ffffff200800ff",
  "fffffc5444319111f10f010f0000f40f281119b5fffffff5fd550f0001g146/4f11cf4f10cf6290cff6f0d",
  "ff313ff6232cf4250cf6390cf52f1ff42ffef42f2df5f99ef67f2g15/edcef42f0cf4235cf5210cf6230cf",
  "c231ffffffff4e54cf4210ff4444ffffffff44c4fff4f6ff5557ffffffff6666ff66c5ff44ffff54ffff46",
  "f6ff5d7dff66f6ff6444ffd5ffff5f44ffffffff4445ff4f46ff446fff44f5ffffffff6c44ff4444ff0042",
  "ff2f62fffffffffcf8ffffffff6272ff0040ff22e2ff0069ff08ffff44ffff1d59ff22f2g14/df55ff1041",
  "ff0441ff2f60ff40e0ff6465g19/6f444ffffff90f481d1f4f0fffffff7f733f2f40090f68f90f5a190f4f",
  "f9ff4f29ffc98ffffff90f5009ff751fdf5d5b0f41091f411bff62394f42092f421fffffffcffcc9ff4f8f",
  "2408f0f0f8fa2f2bf02f6ff1311fff622af0f00aff666cf4644ef8a88ff0280ff0f0e8f3f22ff06008ffff",
  "ffffe54cfffffff03008f0f428f4600eff200affffffffecccf4f028ff81002ffffffa81fa208f4f2f9191",
  "bfe3f22f812024e32822a10230a10fff810f22f5c0a2f32f2091082fffffffc54f6f8f0020f100f8f9f8a2",
  "e32220f1023fffffffe7ee60ff00af20081220f80a20080f2f4f0331593f622aa260280baaa882202a16f4",
  "0ff67f4ff2ffc982f22f2ffffff7fd191ff54c42200c02300c12f8088ffffff3200a1fffffff6ccc4g151/",
  "11111f00f00f1119ff0f4g10/22f2f0f008fcaa88f66667fff0fff000f6ff4c4cff2ff2fffffffff511fc5",
  "c44f00000f18009ff8c89f4482ff000f1fffffff46c44fff22f"]

/-- Packed bitset 3 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask3 : Nat := sunMask% [
  "g738/3ff7f9g12/3ffbbffff3bbffbfb91ffffffffbff9fbfffffffff7fff77fff75dg11/dffffff9fbffd",
  "ffff75fffbfdg11/57fb3b3g147/caag39/ed8fffcfdg27/efffffd5dfffffefffdbdfffd19fffdfffffee",
  "efffc3g16/c08ff809fafefbg22/2g14/af8fff8f8fffdffdg22/d5dg13/dffddfdffdg11/8bg13/dfbfdg",
  "147/ca9b6fef7fffffff7ff7g10/eafa8fd9bfffffffeff47dg14/ccf9ffffffefeafeffd7ffffffffefff",
  "ba9ff919ffffffffc47ffffc7dffffffffeffcffffffffb2f2g12/7ff7f9ffd5f7fff6f60fd9g11/7ff8f9",
  "fffffffff0fdff9g15/df5ffffffeffdfc9f9ff9ffffffdfdefcfffcfdffffffffdcf4ffd4f4g23/afffff",
  "ffff2fag11/b0ff0f3g12/6ffeffffffff6ff6f7fff5f7g12/1ff1f37ff7f7dff5f6fff4f7g11/64ff1f2f",
  "fffffffbg14/8fffffbffaffag17/dcfffffdfdfffdf9fffffffffefaffeg11/eefafffff9ff9ff9fffcfc",
  "ffcg17/ddfdff9g23/ag10/bbg14/cbbdffffffffd9ffff8ff9ffffffffbg17/dfddfffbffff99ffffddfd",
  "fffdg10/edfcff99ffffffffbfbfffffffffeffeffffd1fffffag20/bfbfffffffffcfddg10/b2g14/eff8",
  "ffdf91g10/d7fffff9g10/ddffffb2g29/7ffffffff8ffa5fffffffcff77f9fffffdfffffdg11/efff3g19",
  "/bff3fffff7fffff7fffff6g14/cff27g148/a2aeg14/cfffffddffffe6effff9ffffafb7fff7dg12/6ffe",
  "f9fffffffffafffffffdfffffffffedcfff99f7ff9f96ffe6efffdf9g22/9fffbfbg10/6faffb7f3g10/7f",
  "fff7f9ffaf61fffffffffdffffbff9ffffffffaaf6g11/effb9fbffbfbfffb3f3ffef6cfff9bdfffffffff",
  "dfdg155/bg12/effffafffffffffbfffffbfffffbfbeffbfbfffffffffbfffffffbg24/effffefffbfffff",
  "bffeg23/effbfafffc4eg15/cffffdddg15/eedg35/77ffddg16/df55fffff7ffdd7ffffff7ffffffffecf",
  "ffffcc4ff84f3g15/cf8ffffffffe6fefffeffffbffbff8cffff9g11/bdf9g32/d5f5fffff1ffc4f4fff6g",
  "24/6g29/3g11/bfbfffafbg27/ag19/bfff3fbg15/3g22/ag22/d1ffffffff8fdafffff6ffdfcdffffffff",
  "dfdbff0fceg10/e6g22/d1ff3ff3ff5fddfffffcg11/dfffff3g36/37ffffbfffffbbffff33g12/bffffbg",
  "28/bb9g21/33g12/dfffbbffafafffag23/afbfffffffffafbfefafaf6fefffffffffeg29/efafff7fbfff",
  "ffbg321/"]

/-- Packed bitset 4 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask4 : Nat := sunMask% [
  "g738/3ff7f9g12/3ffb3ffff3bbffbfb91ffffffffbff1fbfffffffff7fff77fff75dg11/dffffff9fbffd",
  "ffff75fffbfdg11/57fb333g147/caag39/ed8fffcfdg27/efffffd5dfffffefffdbdfffd19fffdfffffee",
  "efffc3g16/c08ff809fafefbg22/2g14/af8fff8f8fffdffdg22/d5dg13/dffddfdffdg11/8bg13/dfbfdg",
  "147/ca9b6fef7fffffff7ff7g10/eafa8fd9bfffffff6ff47dg14/ccf9ffffffefeafeffd77fffffffefff",
  "ba1ff919ffffffffc47ffff47dffffffffeffcffffffffb2f2g12/7ff7f9ffd5f7fff6f60fd9g11/7ff8f9",
  "fffffffff0fdff9g15/5f5ffffffeffdfc9f9ff9ffffffdfdefcfffcfdffffffffdcf4ffd4f4g23/afffff",
  "ffff2fafffffffff7fb0ff0f3g12/6ffeffffffff6ff6f7fff5f7g12/1ff1f37ff7f7dff5f6fff4f7g11/6",
  "4ff1f2ffffffffbg14/8fffffbffaffag17/dcfffffdfdfffdf9fffffffffefaffeg11/eefafffff9ff9ff",
  "9fffcfcffcg17/ddfdff9g23/ag10/bbg14/cbbdffffffffd9ffff8ff9ffffffffbg17/dfddfffbffff99f",
  "fffddfdfffdg10/edfcff99ffffffffbfbfffffffffeffeffffd1fffffag20/bfbfffffffffcfddg10/b2g",
  "14/eff8ffdf91g10/d7fffff9g10/ddffffb2g29/7ffffffff8ffa5fffffffcff77f9fffffdfffffdg11/e",
  "fff3g19/bff3fffff7fffff7fffff67g13/cff27g148/a2aeg14/cfffffddffffe6effff1ffffafb7fff7d",
  "7g11/6ffef9fffffffffafffffffdfffffffffedcfff99f7ff9f96ffe6efffdf9g22/9fffbfbg10/6faffb",
  "7f3g10/7ffff7f9ffaf61fffffffffdffffbff9ffffffffaaf6g11/effb9fbffbf3fffb3f3ffef6cfff9bd",
  "fffffffffdfdg155/bg12/effffafffffffffbfffffbfffffbfbeffbfbfffffffffbfffffffbg24/effffe",
  "fffbfffffbffeg23/effbfafffc4eg15/cffffdddg15/eedg35/77ffddg16/df55fffff7ffdd7ffffff7ff",
  "ffffffecfffffcc4ff84f3g15/cf8ffffffffe6fefffeffffbffbff8cffff9g11/bdf9g32/d5f5fffff1ff",
  "c4f4fff6g24/6g29/3g11/bfbfffafbg27/2g19/bfff3fbg15/3g22/ag22/d1ffffffff0fdafffff6ffdfc",
  "dffffffffdfdbff0fceg10/e6g22/d1ff3ff3ff5fd5fffffcg11/dfffff3g36/37ffffbfffffbbffff33g1",
  "2/bffffbg28/bb9g21/33g12/dfffbbffafafffag23/afbfffffffffafbf6fafaf6fefffffffffeg29/efa",
  "fff7fbfffffbg321/"]

/-- Packed bitset 5 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask5 : Nat := sunMask% [
  "g770/bffd1ffffffffbff9g11/7g29/dffffdg23/5g153/dg43/dfffdfdg45/dg11/dg31/dffd7dg43/bf9",
  "fff9f9fffdg26/7g14/dfffdfdg29/dfbfdg166/7g17/dg41/bg20/dffbdg11/7g48/dg12/bffdg14/dfdf",
  "ffffffffbg32/dffdfbg29/dfffffdffdg48/9ff9g26/7ffffffffdg14/5ff3f77ffff7dg22/7dffbg25/d",
  "g29/ddfffffdfffffffdg68/ddfdffdg50/dffdg14/9ffdffffffffbg17/dg11/dg26/dff9g11/bg71/bg1",
  "8/bffffbbg34/bbg50/dg89/dg170/dfffffdg17/bg20/7g33/dffffbg59/7g18/7ffff7fdfffffdg17/dg",
  "39/7g23/dfdg189/bfffffbfffffbg53/bg35/bfffffddg16/dffffdddg17/dg35/7fffddg16/dfd5fffff",
  "7g28/ddffd5f7g15/dg22/bfffff9fffff9g11/bdfdg32/d7f5g40/7g43/bfffffbg116/9ffffffffbffbf",
  "ffff7ffdffdg14/1g14/7g23/3ff7ff7g23/dg74/bg127/bfff7g43/bfffffbg327/"]

/-- Packed bitset 6 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask6 : Nat := sunMask% [
  "g741/7g41/bg76/bbg151/bg41/bg59/bg16/7g18/bffbbg29/bg53/7g35/bg16/bg150/bg14/7g14/bg47",
  "/bg19/bfffbfbg10/7fffff7g21/bbfbg30/bffbg26/bffffbg35/bg69/3g14/7ffff7g24/7ffffffff7f7",
  "g12/7ff3f7fffff7g11/7g11/7fffffbg29/bffbg65/bffffffffbg35/bg68/bffbffffffffbg59/bfffff",
  "ffffbg26/bg22/bg23/bg18/bfffffbg17/bg16/bbg293/bfbg28/7g10/bfb7g17/7ffffbg33/bg19/bg39",
  "/7g18/7ffff7g65/7g209/bfffffbfffffbg17/bfffffffbg33/bg35/bg109/7fffff7g11/7g20/bg41/bg",
  "11/bg11/bg222/bg23/3ffffffffbffbfffff7g20/3g38/7ff7ff7g29/bg36/77g11/bfffff7g12/bffffb",
  "g29/bg22/7g18/bffbfffffbg45/7g43/bg333/"]

/-- Packed bitset 7 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask7 : Nat := sunMask% [
  "g738/7ff7g14/3ffffffff3ffffbg12/bffbg15/7g27/bfffffff77g20/bbg252/7g39/b3g29/3g14/bfbg",
  "36/7g52/bg150/bff7fff7g10/7g29/7g29/bfffff7g17/b7g10/77g61/bg29/bg110/3g14/bff3f7g27/7",
  "fffff7g14/7ff3f7fffff7fff7f7g17/7fffbg214/bg11/bg29/bg29/bg36/bg46/bg18/bfffffbg34/bbg",
  "42/7g10/77g29/7g22/3g11/7g23/bg180/7g17/7g112/7g18/7ffff7ffffff77g59/7g207/bg11/bfffff",
  "bg11/bg41/bfffffbg29/bg84/7g23/77fffff7g33/7f7g27/7g71/7f7fffffffff7f7g171/bg23/bfffff",
  "fffbg26/bff3g38/3ff7ffbg29/bg36/77g17/7g92/bg47/bg47/bg11/bg321/"]

/-- Packed bitset 8 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask8 : Nat := sunMask% [
  "g756/3fffffffffbfffbfbd5g11/9g41/dffffdfffff5g17/5g297/7g83/7g221/7g14/bfdg12/dg16/ddg",
  "11/bffffd7g12/bf9ffb9fffffffffd57g48/dffddffffffffbfdg15/df9fffffffffbfdg30/dff9fdffff",
  "fffffdfdffdg72/9ff9g29/7fffff5g14/1ff3f77ffff7dff5f7g17/7fffbg25/dg30/dfffffdfffffffdg",
  "45/dfdg20/ddg68/bffff9ffdffffffffbg17/dfdfffffffffdfffffddfdg15/dfdfffbg10/bg17/d9g38/",
  "dfddg10/bbg20/dfdbg10/dg17/ddfffffbg38/bg11/dfffffdg27/bg19/bffbg32/dffbg167/dfffffdg7",
  "2/dfffffbg11/7g33/bg12/7g18/7ffff7fdffbffdg14/bffdffffffffbbg16/b9g11/7f7fffffdg15/dfd",
  "g201/bg53/bg35/bfffffddg16/dffffdddg17/dg35/7fffddg16/dfd7fffff7ffdd7g23/dffff5f7g99/7",
  "f5fffffffff5f5g171/bg23/9ffffffffbfdffffff7ffdfddg11/bff1fdg12/7g22/d3ff7ff7ffffddg17/",
  "dfffffbg48/bfffffbg89/bfffffbg39/bfbfffbfff7g43/bg333/"]

/-- Packed bitset 9 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask9 : Nat := sunMask% [
  "g741/7fbfff7f7ffffffffb77bffbbfbfff7g11/bffffbfffffbbg18/7fffff77ffffffffbff7ffff77g20",
  "/b3f3g149/ag39/eeafffef7g23/afffeffffff77g10/77ffff73fffffbfffee7fffe7g16/ee6ffbbff3fe",
  "g18/7fffff3ffffffffaffaff6fefffffffffefffffbfbfff2fa2ffbfafff7ff7g22/bbg11/ag14/bfbfff",
  "fffffa2faff6ffffff3ffffbfffff3ffeffe7fffffafaffa6fefffffbg17/bff2g24/7ffff7ffffff6feff",
  "6fffffbg11/ebffff3fffbff6fef76ffffff3ff7fffff3f3ffe37f6fe77ffffafa6ff67fbfffffffeeffff",
  "fffbbffbf7afeafa7ff7ffffffff6fff737ffbf3fffbfbffe676fff677g11/6ffffffffbbfa7fbffbfffff",
  "f7ff7fbffffffffb3fe2ff7fbffffff6ffeffffbbffefbfffaffffafff7feffffff7g20/bfbfffffffffef",
  "efffeg11/efefff6fag18/7g14/3f6g12/eff6f7ffffffeffffaaffefbffffffaffefa7ff7f7fffffeffff",
  "fffffbfffffff7fff7f6fffaf3fffffffffef6affff2g11/bg11/bffbfffffbffeg14/efffffffffefffff",
  "effffbfffffbefeffeg11/eefaffbfffffbffffffeffffeg23/bffbbfag32/e67fffaafaffe67ffffbffff",
  "bbffffaffaffaafeffbffbg14/aa7bfff37fffbbg11/77fffffffffeefeffbafbfffffebffffbg21/bfeg1",
  "5/7ffbff3g14/bff7fbfffffag12/effbfbfff3g11/7fffff3fbg12/bff3fag18/7ff7fffff7ffffffff6f",
  "f66ffffbff6ff76g13/7fffff6ff2ffefffeg19/7ff3ffffffff6ff7fffff67g13/eff2eg148/bfafffffb",
  "g11/bg10/667ffffbeffafb6ffe777g11/6ffefbfffef6fffaeb7ffff7g10/77fffbg17/bf3g17/2g311/b",
  "fffffffffbffeffefbfffbg11/bffeffafffffffbeffffag18/effafbfffbfffffbffeffffefffeg14/eff",
  "afafffffeg21/7g16/eeeg10/7ffffeefeffffffffefffffeeeefff7g17/7f7fffff7fffffffff6g10/eef",
  "6fff6e6ffbfffffbfe6g32/bfffffff7g15/bfffffbff7g16/7fffff77fffff7fffff7ffffe6ffff7g166/",
  "bg22/b3ffffffff3fb6ffffeeffffeg11/aaff2fbeffbg32/3ff7ffbffeffefffff7g10/efffffb3g20/bf",
  "fffbg10/67fffeebeffafa7ff677fffffffffbff2ffefag27/a7b7ff3g18/73fffffffffefeaff2eaffbff",
  "fffaffag21/3ff6fa7fbffffffefefef7ff3ffeg10/a7fbbfbffffff7ff7ffffffee6fabff7ff3fbffbbfb",
  "g11/bffffffffeffeg294/"]

/-- Packed bitset 10 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask10 : Nat := sunMask% [
  "g741/7g41/bg46/bfffffff77g21/7g151/ag39/efeg41/7g17/3fffffffffee7fffe7g16/ee6ffbbffbfe",
  "g24/bg11/effefefffffffffeg62/ag25/b2faffeffffff7g10/7ffffff7g11/6fefffffbg45/7ffff7fff",
  "fff6feff7fffffbg11/efffff7fffbff6fef7effffff7g13/e37f7fff7fffffff6g13/eg15/bffbg14/eff",
  "ffbfffbfbffffffffeefffff67g12/effffffffbffaffbfffffffff7ff7g11/7ff3g19/bbffefbfffaffff",
  "bg35/bfffffffffefffffeg11/efefff6feg33/3f6g12/effff7g12/effeffffffffbffffffff7f7g15/bf",
  "ffffff7fffff7g17/6effff6g98/bffffffffbg86/eg11/bfffffaffaffffffffbg29/bg23/effeg39/bfe",
  "g21/3g38/effbfbfff3g17/bfbg15/7feg27/7ffffffff7ffe6fffffff6g53/7ff7ffffffff7ffffffff6g",
  "14/eff6eg150/ag28/6e7ffffffffeff7g17/6ffefbfffffffffbg23/bg19/bg339/bg23/bffeffbffffff",
  "fbg24/effffffffbfffffbffeg23/effffeg44/eeg16/eefeg41/7fffff7g20/eef6fffee6ffbg65/bg222",
  "/bg23/7ffffffff3ffefffffeffffeg12/effaffeg35/7ff7g14/7g17/7g154/ag41/efff7g41/efafffff",
  "fffbfffffbg318/"]

/-- Packed bitset 11 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask11 : Nat := sunMask% [
  "g788/bg44/7ffff77g173/ag39/eeeg40/7g24/bfffee7fffe7g21/bfffbg35/effeg14/efffffbfbfffag",
  "50/eg25/bffaffeg44/bg20/eg47/bg24/6fef7effffff7g13/ef7f7fff7ffffefeg14/eeffffffffbg23/",
  "effffbg11/bfffefffffe7g21/bffe7g11/7g17/3g23/efbfffaffffeg45/efffffeg17/efeg18/7g47/ag",
  "22/7g23/7fffff7fffff3g17/eg191/eg14/bfffffbffefffffeg23/bg96/bg17/bffffbg23/bg23/bg17/",
  "eg36/7ffe6g31/eg41/7ffffffffe7g13/effeeg150/ag28/6fffffffeffeffffffff7g20/ef6g11/7g402",
  "/effeffffffffeffffag45/eg175/7g312/3ffeffffeeg17/effag229/ag45/7g17/7ffffbg16/efffbg14",
  "/bg318/"]

/-- Packed bitset 12 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask12 : Nat := sunMask% [
  "g749/7g15/bfbg15/bffffbfffffbbg24/77ffffffffbfffffff77g21/bfbg149/bg39/eebfffef7g27/eg",
  "18/77g11/bfffee7fffe7g21/bbff3g26/bffffffffaffaff6feg21/2ffaffffafff7g25/bbg11/ag14/bf",
  "bffffffffbg23/bg12/bg82/bg12/bffffbffffff6fff7fffffff7ffffffffbffffef7f6fef7ffffeff7g1",
  "3/efffffffffbffbffafeafb7g11/6fff7bg11/bfffe7ffffe7g21/bg15/7g17/2g14/effffffffefbfffa",
  "g17/7g32/efffffeg38/7g29/effff7ffffffeffffbag11/affffb7ffff7g23/7fffff7fffbf3g17/bg146",
  "/bbfbg32/ee7ffffeffffee7fffffffffbbffffafffffaaffffbffbg14/ea7bfffffffffbg28/bafbg11/b",
  "g21/bg38/bffffbg21/bfbg21/bfbg12/bffbfbg18/7g17/7fff7ffffbffefff6g13/7fffffeffbffefffe",
  "g31/7ffffffffe7g13/effaeg156/bg22/6fffffffeffafbg27/ef7fffafb7ffff7g10/77g21/bg341/bff",
  "effffffffbg14/effaffffffffeffffbg18/effafbfffffffffbg11/eg17/bfbg245/7g11/7g210/3fbeff",
  "fffeffffeg12/eff2g41/7ffffffffeg60/6ffffeffeffafb7ffeg14/ag32/a7g24/3g12/affaebffbffff",
  "ffffbg21/bff6fafffffffffefefffffffffeg11/7fbbfbffffff7fffffffffefffbbg10/bffbg11/bg306",
  "/"]

/-- Packed bitset 13 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask13 : Nat := sunMask% [
  "g741/7fbg21/bfbg15/bg36/77g16/77g21/3f3g149/bg39/efbfffeg29/effffff77g10/77ffff73fffff",
  "ffffee7fffe7g16/ee7ffbbffbfeg24/3g14/efeg36/7g35/ag14/bfbg150/bff6fef7fffffff3ff7g10/e",
  "77f6fff7fffffff6ff6g10/eg15/afeafffff7ffffffff6fff7bfffbfbfffffbffe67ffff67g21/bbg14/7",
  "ff7g11/7ff2g23/efbfffag50/efffffeg11/efffff6g35/3f7g12/eff6f7g12/eg11/affefffff7f7g15/",
  "bfffffff7fff7f7fffef7g11/7affff3g11/bg11/bg26/efffffffffefffffeg11/efeg15/efeffffffffb",
  "ffffffeg28/bg50/eg11/bfffffag11/bg17/eg35/efffffbffbffffffbffffbg21/bg62/effbfbfff3g11",
  "/7fffffbfbg12/bff3fbg27/7ffffffff7fff7fffffff6ff77g13/7g11/eg23/7ff3g11/7fffff6g14/eff",
  "2g151/bg28/6g10/efbffff7g28/eg18/7g24/bg17/bg311/bfffffffffbg11/bg14/effbg32/effffffff",
  "bfffffbffeg26/bfbg146/bg41/bg23/bg32/7fffff7g11/7g195/7ffffffff3ffffffffeffffeg11/aeff",
  "2fbg36/7ff7fffffeffffffff7g16/b7g36/67fffffffffafbfffef7g12/bg32/a7ffffbg19/3g12/aff2f",
  "bffbfffffag39/efeg47/afff7g329/"]

/-- Packed bitset 14 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask14 : Nat := sunMask% [
  "feffffffff7g25/eeffffeeffffeeff77g11/7g13/efffffffff7feff7g13/efffffeffff7ffff7fffffff",
  "fefff7fffff7fffeg17/efbbfbbfbffabfbffffffefeeefafabffffffffeffafbffffffafaffbafaag11/e",
  "efbfbbfbffffffeffeefafafeffffeebffffffffeeffefafebg294/efefefffffffeeg12/ef67eeefffeee",
  "fef66ef6fffffff66eef77fef7fffffffeeeeeffffff7fffefffffe77ffffff6ffe6766ee67ffff77fffff",
  "ffeefff6fee6g19/3bfff37bbb77ffff773bbfffbbfbfb3bbffbffffff7bfbfbffbfffbfbbf3g18/3fff73",
  "ffffff7ffb7fffff77g18/3fbbf3ffaafbbbafebffffffaafefbfbfffbffffffbeeffffabaebaaabebg14/",
  "efffafaafbaaaeebg12/afeaffffffffeffafffebeg15/eefffffaaeffabffbg13/bg11/eff77ffbffffeb",
  "eebfabg17/bfffffbefbg10/77fffff7ffff77fffffffffe63febee3fbfe6g16/e63f6aaff22eg10/2feff",
  "77fffff6abffffffffaafaff22abffffffffeaaeffffffffefaafffaag12/eg14/effag11/ag14/3fbg149",
  "/ea7b6fef7fffffff3ffffffffbffffef7f2fefffffffff6fefffffffff6febffffff7fbffbffefeafb7ff",
  "fffffff7f2fff7bffffff7ffe7b2fee7bfffe7g10/eg26/73ffff33bffff6ffef22bfffeefeef66bbeffff",
  "fff62bfff2fffffffbag23/effffffff6ffaefb6beeff3faeffffffffefeff6ffefff6faff7eff6fffffff",
  "37fff7fffffffffb63f7g10/a6fb73ffffff6ffff3afff7fffffffaefeffffff77fffffffffa7fffffffef",
  "fef7f6ff67f7faf3fffffff6fef72ffb63fffffffbbffbfffffffafffbffbffffebffbg13/aafffffffffe",
  "aaffbefafffefaffbeeaffbfffffffeffffefag15/efag16/effffefeffbffaafbfaaf6bfffffffafeffff",
  "fffffeffebfeeg10/eaf6bfffffffbfbffffafffffaaffffbfebfffffffefeefffaa7bfffffffffafffeae",
  "6fffff6ffffffffeeeffffaa6bf2fffb3ffffbffffffeeg13/bfbg24/77ffff7fffffafbffbffbbfbg12/e",
  "fbffbg13/7bffbfffbfbfffffff6ffff3fbbfbg18/23feffbbg10/33ffffbbfbff22fb6fffffffe3faff6f",
  "ff7faffbffaaffeg28/eff66ff6ff7fe6ffffffffeffff2ffa6g146/aef77faaffbfffffff3ffffffff7ff",
  "7ef67ffffffffafebf6ff77fffffffaaff3ffef7fffeff7fbfffffffff7ffffffffef77g11/bfeafebf3ff",
  "f7g14/aff3g290/effbg12/effefbfffffbffefffefefffefeffffffffbffffffeffeffffffffeffffbg15",
  "/effefeefbffffffeffefbefeefbg14/effffffffbg147/e77ffbfeg22/bffffbfffffbbebffbbfbg14/bf",
  "7ffffff3g16/77fffa73g15/ee7ffff6g164/2eeg14/33ffff33ffffffbfef3faffffeeeefe6efefffffff",
  "f2aeff2fffffbffeg15/efeeg13/6fffefe6ffeff7feefffffffffeeffffeffffafag21/bff7ffeff63fef",
  "fffeefafbabfff3g12/efff7faffaf3g21/ag14/affe63ffff63fffffffeffffaffa7bf6affff2ag15/3bf",
  "fffffbfff26affffaafffaaafffffffff67g10/bfbfffffffff7fffffffffefffag13/effffffff3g11/eg",
  "298/"]

/-- Packed bitset 15 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask15 : Nat := sunMask% [
  "g165/effffbbffffag17/bbffffffffeg37/bbg14/efeffffffeg16/afeg456/bg14/bffffffffbffbffbg",
  "14/bg31/77g17/7g23/3ffaafbffafebg17/bffffffbfefffffbffbbfbbfbg14/eg29/eeg11/bg28/aaeff",
  "ffffbg39/efbg40/7g11/7g16/eeffffeg17/e6bffaaffffeg24/bg14/bfbbg28/eg42/ag14/bfbg150/af",
  "f6fef7fffffffbg13/efff6g11/7g29/efeag14/6fff7bg11/bffeefffffe7g37/7g17/2g11/7fbbffffff",
  "ff6fbfff2g56/eg14/6ffeg35/b63g12/bffb73ffffff7fffffeg11/affeffffff7g11/7g12/7ffffe7fff",
  "ef7fffffffffef72ffb63g11/bg11/bg11/bg24/efefffefefffffffffefeg15/efeg15/efeg26/bffaag3",
  "0/ebg17/bfffffffffbffffag11/bfeg15/eg12/bg22/eeffffbafbg11/bffffffeg14/bfbg44/bbg14/ef",
  "bffbg21/bfbg12/bfbbfbg18/6g17/7g11/7fff7fffffffeffeff7g11/eg44/eg14/6ffa7g147/eff7ffef",
  "fbg20/ef67g11/bffff77g35/7g10/77g11/bg11/7g14/eff3g293/bg12/effffbg29/bffffffeg35/efff",
  "fbg12/eg28/bg149/7g39/bfbfffbfbg47/7g17/7g170/eeg32/3fbffffffeg16/aeff2g41/7g25/eg12/e",
  "g30/67g11/bfffff3g45/eg24/73g12/affa7bffafffffeg27/6fafffffafffffbfffffffff6g37/ag333/"]

/-- Packed bitset 16 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask16 : Nat := sunMask% [
  "g10/7g31/eg124/bfffffbfffbg16/efffffffffeffefbffffffafeffbbfeag12/effffffbg12/afffefff",
  "fefbg14/efebg455/bffff77g15/bfbg15/bffffbfffffbbg24/77fffffffffbfffffff7g21/bfbffebfbb",
  "fffeg18/bffffffbfeffffffbebffefeg15/efffafag21/efeg12/bg28/abeffffffbg39/eebg52/77g11/",
  "3fffee3fffe7g21/abff3g26/bffffffffaffaffffeg21/efaaffffag30/bg11/eg14/bfbg153/6fff7fff",
  "ffff3ffffffffbffffef7f6feg21/7fefffffffffbffbffefeafb7g11/2fff7bg11/bfffefffffe7g37/7g",
  "17/2g23/6fbfffag50/efffffeg14/eg15/6fffffff7g15/67g24/effff3ag11/afffffffff77g10/7g12/",
  "7ffffe7fffbfbg16/ebg146/abfbg32/eg11/eg12/bffffafffffaaffffbffbg14/aa7bfffffffffbg12/7",
  "g15/aafbffffffbg26/bg38/bffffbfffffbg12/effffbg21/bfbg12/bffbfbg18/7g17/7ffffffffbffff",
  "ffeg10/affffffffefffffefffeg31/6ffffffffe7g13/effaeg147/ef77g22/7fffef67g10/ebg26/eff7",
  "g11/7g10/77g38/ag296/bg17/bg12/eg23/effeffffffffeffffbg18/effefbg11/bfffffbg23/bg148/7",
  "7ffffeg57/bg25/7fffff77g22/7g199/3fbffffffeffffeg11/aeff2fffffbffeg38/eg63/67ffffffeff",
  "afbg24/bffff7g21/ag25/3g12/affafbffag33/6fag11/efffffffff6g13/bg19/efffbg333/"]

/-- Packed bitset 17 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask17 : Nat := sunMask% [
  "feffffffff7g31/eefffffeg41/eg22/efffffffff7g43/bfbbffffag17/afffffffffeffag14/bfbbg14/",
  "bfbbffffffffeffeefafffefffffeg15/bg297/efffeg24/7efffffffffefffffefffffff6ffeff7fff7g1",
  "8/7fffefffffe7fffffffeffe677ffee7fffff7g37/bfff3ffbff7g17/bfbbffbfffffffbffffffbg32/7g",
  "17/7g23/bffeffbfbbfeffffffffafffbg14/effffafffbfaafebg14/eg10/bbg18/bg11/bg28/bffffabg",
  "32/7ffbffffeffeffabg17/bg31/77fffffffffef7fffee7fbffeg16/efff6eeff33g11/2g12/ebfffffff",
  "faafffffaeg28/bg13/eg14/effag26/bg151/ee7f6fff7fffffff3ffffffffbg22/eg19/7g10/bff7ffff",
  "fffff7f2fff7bfffffffffefbfffeffffff7g37/73g11/6ffff22g12/bfffffffff62bfffag32/efffffff",
  "f6ffeefbffeeff3ffeg13/effffff7ffffffffefffffff37fff7g11/3f7g15/bffffff7fffffbg11/bffff",
  "fffff77fffffffffb7g12/7ffffe7f7fff7g16/ebg146/aefffebg10/eg11/efffbfeeg10/eaffbfffffff",
  "bfbg16/bg17/affbfffffffffafffffeg22/bffbfffffbbg11/eg14/bfbg24/7fffff7g13/bg15/efbffbg",
  "23/bg12/bfbffbg18/67g16/77g11/eg10/e7faffefff7g40/efffffffff7g16/effeg147/aeff7fag11/3",
  "ffffffff7g17/ebg13/aag26/7g10/77g11/bfffffff3g18/bg309/eg17/efffffeg17/effeg29/efffffe",
  "g11/efffffeg173/e7fffffeg39/bg17/bf7g23/7ffffe7g23/6g164/2eeg20/7fffffffbfff3fbffffeff",
  "fffeeg10/aaeff2g24/eg22/effffff7g47/bff7ffefff7fefffffefffffbfffbg63/eebffff73g20/efff",
  "f2g16/3bg10/26effffafffffaefffffffff67g32/eg26/3g310/"]

/-- Packed bitset 18 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask18 : Nat := sunMask% [
  "g10/7g78/7g34/7g12/7g30/bfbfffffbg45/bfbg17/bg15/bg25/bg326/7g24/7fffff7fff7g18/7g10/7",
  "g11/777ffff7ffff77g16/7g19/7ffff7ffbfffffffff3fbfffbg17/7fffffffbg27/7ffff7g17/7g18/3f",
  "bff7ffffffffbg71/bg18/bg11/bg28/bg180/bg77/bg26/3g153/7f7fff7fffffffbg51/7g10/bg14/7ff",
  "f7g11/7g11/7g37/7g17/3fbg21/7fffff3g47/bg23/7g23/3ffff7fffffffffbf7g24/7fffffffff7ffff",
  "fffbfffffffff7g11/7g12/7fffff7fffff7g11/7ffff77g146/bfffffbg54/bg16/bg17/bg12/bg28/bg3",
  "6/bg32/7g31/bg39/3fbg21/bfffffbg11/bg33/7fffffffbg63/7g150/7g29/7g34/7g18/7g10/77g23/7",
  "g599/7g39/bg53/bf7g17/7g192/bg11/3fbg27/3g41/7g70/7g88/77g54/7g395/"]

/-- Packed bitset 19 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask19 : Nat := sunMask% [
  "ffdfff7f7g27/5fffffffffdf7f7f75ffffff5f5fffdfdffdffffffff7f7fffdff5g14/7ff7ffdffd5f5ff",
  "5g14/dfd7fffffffffddg21/9dffffbfffff9fffffffffdf9dffffffffdfdfffdg31/9dbfffdfdffffdg22",
  "/dddfffffbg291/7ffffffffdg20/7f77g11/d7fff7fffffff7f7fffffdg17/dff5ffdffdffff77ffffffd",
  "f5ff55fdf75g14/7fff7fff7g19/7ffff7bf9fffffffff3fbf7fffff95ff1fbdffffff3f7fffff1f7dffff",
  "ffff3f3g13/7f7f35ffffffdf9ffdff5f75g16/553ffff7ff99ffffbg18/bffffffffbg10/dbfbbbg15/df",
  "bfffffffffbfbffffddffffffdffd99fbffbbddff9fdffddg23/ddg178/bg14/bfbbbg52/bbfffbg27/bg1",
  "51/dbdf7f7f5g25/9fdf7fffffff7ffdfdffffffffdfffff7f3g10/bffffdddfff5dff7fff3d1f7b1dff7f",
  "ffff5d7g15/7f7g18/dg24/9f9g14/dg12/bfdffdg20/ddfdfffdfd9fdffdffffffdfdffdg14/ddfffffdg",
  "25/7fffffffffb37g12/1ff937g16/3g11/3ffffddfffffff7fff5f5fff577ffff7dffd77g15/df7fff957",
  "g26/dg21/dfdfffffffff9fdfff9fdffdg23/dffffffbg11/dfdg20/dbg13/bg25/bg15/dfbdfffffffffb",
  "g16/bfffffdddfffdffdffdfddfffbffff9bffffddfdg14/ddddfff9ffff9fff7f3g15/9fd9fffffbg32/1",
  "f1g11/3bg20/1f5bg10/5g17/5dff3ffbg20/bffff79fffdfffffffbfff7fffffffdfff77ffffff9g21/3g",
  "19/bffbfffffff7g22/77dfff57g146/7ff7ffffdg15/ddffff7f77ff5fffffff97ff5d77g16/3ffffffff",
  "f7fffffffd7ff7fffff7f57ffdf9ffffdffff7f77g23/7ffffffffbfddg11/7ff9fdfffffffffbf7ffffb9",
  "5ff9b75ffffffffdfffff9f7dffffffffbbg10/dffdff99ffffdf5fff99f7ffdf7dg15/d55ffff3g169/df",
  "fffffffbg11/bffdffbg11/bffdg32/bffdffbfffffbffdg23/dffbffffdddg18/7ffdddg15/7fdfff5dg1",
  "8/7fffffffff7f7g21/5f57fffff7ff5d7g22/d57fff9f7g39/bf7fffbfdg45/9f5fffff5fffffffffdf5g",
  "171/9df7fbfffffffffbfffff9ff9fffffbbf9f1fffffffffdfddg10/ddff1f5fbg21/dg11/5b9f7f7bffd",
  "f5dg23/b9g35/37g10/b7fffff7g54/dg29/9fff9fff3fdfff7g23/3fbf7f1fffffbfffff9g35/dfdfff5f",
  "ffff1fffff5fdfff9g23/dfdg295/"]

/-- Packed bitset 20 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask20 : Nat := sunMask% [
  "g148/dg95/bg41/bg469/3fbf7fffff9g21/bg13/7g13/7fff75ffffffdffffdffff75g17/5ffffffffbff",
  "fffbg18/bffffffffbg10/dg20/dg11/bffffffddfffffffffd9ffbffffddffdfdffddg464/7fff7g25/bf",
  "dg31/3g10/bffffdfdg11/3f1ffb1fffffffffdf7g61/bf9g27/bfdg30/dfd9fdfffffffffdfdffdg94/7g",
  "11/bffffdg12/7f5fff777ffff7dffd77g17/7g120/dg22/dg69/bg16/bg24/bg35/bffff9fffffbg15/9f",
  "d9g38/5fdg11/bbg20/5ffbg10/dg17/ddfffffbg38/bfff7g41/3g55/dg301/bg14/7ff9fdg11/7ffffbf",
  "dg20/9f7fffffffffbbg16/b9g16/df7dg15/df5g213/bg41/bg35/bffffdddg21/dddg17/dg23/7g11/7g",
  "21/df57fffff7ffdd7g23/dffffff7g101/5fffffffffdf5g171/bdg19/9ff9ffffffffbfdg27/1fffbg33",
  "/db9f7fffffffddg24/bg47/bg91/dfffbg433/"]

/-- Packed bitset 21 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask21 : Nat := sunMask% [
  "g244/bg41/bg451/7g17/3fbf7fffff9dffbfbdg14/bg13/7g13/7fff75ffffffdfbffdffff75g18/7ffff",
  "7ff99ffffbg27/bg10/dg20/dg18/ddfffffffffd9ffbffbfddff9fdffddg24/dg178/bg14/bfbfbg57/bg",
  "180/bdf7fff7g27/dg12/dfdg27/bffffdg13/3f1ffb1dffffffffdd7g61/bf9g14/dg12/bffffdg27/dfd",
  "9fdffdffffffdfdffdg14/ddg41/bf7g12/9ff9g35/dg14/5ffff7fffff7dffdf7g15/df7fffbf7g26/dg2",
  "3/dfffffffffdfdfffdfdffdg42/dfdg20/dg40/bg17/bg10/bg16/bg19/dffffbffffbbfffffdg17/dfff",
  "ffbg28/dffffffbg32/dfdg11/bbg20/dfdbg10/dg17/ddfffffbg20/bg17/bfff7fffffffdfff7fffffff",
  "dg21/3g19/bffbg32/dfff7g172/dffffff7g17/7g47/5fffffbffffdg72/7ffffffdffdf7dffffffffdff",
  "fffdffdg26/dfffffff7ffffff7ffdffdg17/dg183/bg11/bfffffbg11/bg41/bfffffbg29/bfffffddg21",
  "/dddg17/dg35/7g21/df57fffff7ffdd7g23/d7fffdf7g93/df5fffff5fffffffffdf5g171/bdg22/9ffff",
  "ffffbf9fffffffffdfddg10/dfff1fdg35/db9f7ffbffffdg24/bbg35/37g10/bg91/dfffbfffbg33/7f9f",
  "ffffbfffff9g47/9fffffdfdfff9g23/dg297/"]

/-- Packed bitset 22 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask22 : Nat := sunMask% [
  "g148/dg61/dg33/bg342/dg35/dg20/dg20/7g10/77g12/dfdffdg14/7fffffff7g19/7ffff7bfbfffffff",
  "ff3fbf7fffff9dg12/3fffffffbf7g11/7g13/7fff35ffffffdfbffdfffffdg17/53ffff7ffbdffffbg38/",
  "dg22/bfffffffffbfbg16/9dg10/9fdg464/dfdf7f7f5g25/dfdf7g27/7f3g10/bg10/7fff7fff3dffffff",
  "ff7fffffdg63/9f9g27/bg32/dfdg12/dfdffdg14/ddfffffdg25/7fffffffffbf7g34/3g11/bg17/5g12/",
  "7dg20/df7fffd57g60/dfffffdg47/dg22/dg14/bg54/bg16/bg29/bbg34/9fffff7g15/9g41/5f5g47/dg",
  "17/5dff3g23/bffff79fffdfffffffbfff7g19/9g21/3g54/7dfff57g146/7fffffffdg15/dfffff7fffff",
  "5fffffffdg23/bfffffffff7g11/7fffff7f5g51/bfddg14/dfdfffffffffbffffffffdg20/9g11/bg17/9",
  "g17/dffdg17/dffffbg178/bg11/bg17/bg35/bg11/bg34/dddg21/dddg15/7fdg23/7fffffffff7f7g30/",
  "7ffdg24/dd7g47/7g51/9f5g192/7g11/bfffff9ff9fffffbff9f9g27/1f5fbg37/7f7fffffdg25/9g36/7",
  "g10/b7g94/9g433/"]

/-- Packed bitset 23 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask23 : Nat := sunMask% [
  "g210/dg33/bg35/dg342/dg20/dg20/7g10/77g32/7g33/bfbfffffffffbfbf7fffff9g21/bf7fffffffff",
  "bfbg13/7fff35ffffffdfbffdg22/d5fffffffff9ffffbg71/bg18/9dffffffdfffffdg468/7f7f5g27/dg",
  "29/7f3g10/bg10/7fffffff3f1f7b1g27/7f7g43/bf9g27/bfdg33/dfdg72/bb7g34/3g11/3g13/7fff5f5",
  "fff5ffffff7g21/df7g72/9g35/bg34/dg40/bg28/bg16/bg29/bbg34/9fffff7g15/9g41/1f1g33/1g31/",
  "5dg31/7bfffdfffffffbfff7g41/3g54/7dg301/bfdg15/dfdfffffffffbffffffb9dg20/9g11/bbg16/b9",
  "g11/bg23/dddffffbg178/bg11/bg17/bg41/bfffffbg34/dddg21/dddg15/7fdg23/7fffffffff7f7g21/",
  "7f57fffff7g28/dg48/7g51/9f5fffff5g183/9df7g17/9ff9ffffffbfbfdg27/1f7fbg33/5fdf7f7g31/b",
  "g35/bg11/b7g94/9g433/"]

/-- Packed bitset 24 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask24 : Nat := sunMask% [
  "66abff7ffb7f66ee7fffffff6faa7f66abff76fe7feefaff77bf7f66eeff66aa7f77bf7f66af7feeaaff7e",
  "aa7f66ebfffffffff7bb7g10/bffffaa7g31/67ee6623ff6a23aa62afbb6223fe6fffffff63aa6267ee666",
  "7ab72f3af6e23af62fbaaea3baa6327eb622faf72fbaaea67ee663ffa6ff3aaef2bfe6fffffffffaaebg14",
  "5/2ea6ffafa6ff6eeeff6efeff3aa6ffffffff6ae6ffafaeff2aa6ff6ee6ff2aefffffffff2aa6ffaaaeff",
  "afaeff6ab7fffee6ff2afeff2aa6ffffa6ff2ba6ffffe6g10/aefffffff22fae3f6ee6f6aaf6affffff2fa",
  "b6322ae6faafaeb62aa62eeeeee6ffa6322af6e22aa6aaaaaea3aaa632eab622fae72f6ee6666ee663fff6",
  "3f2ea6f2afe6fffffffafabfa22af6af2fae7f6fe6622af7a6faa66ffffff66ee6faafaeb62aa6366ef677",
  "3fb7322af7e22aa62eaeffabaaafbafabea7fff77f3bb7322aa62fffaf3faaaff6aff6fffffffaffaea2ae",
  "b6a23fb6366ef67aaafea23af62ffffff22afefaafbea62ab6267ff6673bb7322ef6e2eaf6aaafbea3aab6",
  "fffffff6fef66f2ab6f22abf2fffb73g10/6fffffffafabeafaabeafafa6ffeefeeffaf6af3aa62f6af6ef",
  "6bf6ffafaeaf2aae2f6eef6faaeebfaafeef3fa62faaaeafabf63f7abf2ffaef6faaa62f2aaf2fffaf3f2a",
  "a6ffffe7fffffffffaaea62aafb33fbf366fff622afff23aef22fabf222aeffaafafa62aaf2g12/2aaffe2",
  "2faffbaaffa7aaaff66abf26fabfff6aaf222aaf23ffaf3f2eaff2afeffffffffbfaffaaeaaebfafaeffff",
  "fffbaafeaabfafaaeabeaaaafffbbfbfbeaaaeafeeeeeeeaaeafbffeeeeeeeefafeeabaaaebafbbeaafaae",
  "afaafeafefeeebffaebfeaaeg13/afbaeaffffff6ffe6f6feefe2faf7a2faa6e2feb6aefaf6ffffaea7fbb",
  "7b6ffeee6fee6e3fbf7f3fbbfbafaaea3fbbfb2fab6f2fae6effaa6a3faa6a3ffa6bffea6fafffefffffff",
  "bffffb22aa6e73fbff6fee6e62af7f67ef6e26ab6e22ee6faafaeff2aaef66ee6e62aa6e22ff6e22fa6eba",
  "aafe3aaa6f2fab6eaffaeef2aa6f66ee6ebffaeff2aa6f6fff6fffffffafafef32bb6a22fb63eeffee66ff",
  "6effffff26bf6233bf7fffffff62fb72e6ff6662bf62a3bfef2fbb62aabbff3abb6337bb732fbb62fabbfa",
  "f2bb627fff67f2bb6f6eff6fffffffffbbeag144/22aa7a22fb7366ee7622af7fffffff26bb7226ee7ffef",
  "afa62aa7277ff7773bb732faf7e66ef76aaaafa3faa7326abf22faa72f3bbf32afa727ffe77f2afff2afe7",
  "fffffffafaafaa2fb7aabfb7be6ef6ea2ef6affffffe6ebeaa2ff6fffffffe2eb6fe6ff6fe2eb6af7ff7fa",
  "2eb7beaefeag19/aeb6ab2ef6abffb6fffeb6faaffefffffffafebeaeefaea66fe6367ff67f7ff6ae7feff",
  "66fb6277ff7ffffbfbe6fa62ffffff66fa6a66ff6e66fa62eefaea7ffa636eff62fffffffffae2e6fef27f",
  "fb67fefa6f6efe6fffffffeffaeag144/22af7a22fa6366feefa2af6b23ea6226eb6222ae6faafaeafffff",
  "f66ee6662aa6222ff6e62aa72aeaaea3aaee366eff62fba62f2aa6aaaaaeafffffff2aaff6eff6fffffffa",
  "fafeag150/77fff7ffffff33ff7b3ffb7377ff7337ff7fbbfbfb73fb73f7ff7f73fb73bbff7f33ff73bbff",
  "fb3bfb73b7ff73ffff7ffffbf333fb733ffb73f3ff7f3bff7g13/eaaffbeafafbeeeefeeeaffbefaafaeea",
  "bfbeaaeffeafafffbbbfbeeeefeeafafbeaaffeeabafaefaafaffffffeeabfaefaafafaaffaeaaafafffff",
  "bfaaeffeafeg11/bfbg148/6efffbe7ffff77ffbf6effff76g15/bfeffbb7fffff66ffff66ffbf6effffff",
  "ffbbeeffbb6fffbb66ffbb66ffbb77ffff66g10/6fffff6fffffffffbbeeg144/22ae6ff3ff7ff6ee6622b",
  "f6f63fe6626af6636be6fbafeee62ee6666ee6e73bf7f22ff6e22fe66aeaeee3faef72faf6e2faf66f2aee",
  "622af66fffeeff6ef6ffafe6fffffffefeefeffffff66fef7f7ff7722af6aa3aa6f26ab6222bfffaafaea6",
  "3ae6266fe76f3bf732aef6effffffaeaaea3eaa63f6abf22faa7ff2ab62a2af623ffa63f2aa6ffafe7ffff",
  "fffafaaea3fabea32fb636fef6632af6b23ab727ffb7326af6faafbeaeaabea67ef7662abf2f2af6e33bb7",
  "3faafeabaab6327eb62ffbb73f2ab7622ab623ffb6bf2afef2fff6g13/22aa6a66fe67e6ee6e2faf7a23aa",
  "72a6eb6222ae6fbafaea62fa6666ee6662aa72f2af6ef2aa62eefeee3aaf63ffffff2fae62f2ae6222aa6a",
  "bffb6ffaaa6f2afe6fffffffffafeab3bbfbb3fb73f7ff77b3bfffb3bb73bfbb7bb3bf7fbffbfbf7bb73ff",
  "fffff3bf73b3bf7ff3bbf3bbbbfbbbbb7fb7fb73bfbf73f3bb73bbbbfbbffbfff3bb7ffbff7g13/"]

/-- Packed bitset 25 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask25 : Nat := sunMask% [
  "66aa7f77fb7f66ee7fffffff67aa7f66ab7f66fe7feefaff77bb7f66eeff66aa7f77bf7f66af7feeaaff7e",
  "aa7f66abfffffffff7bb7g10/bffffaa7g31/67ee6623ff6a23aa622fab6223fe6fffffff63aa6267ee666",
  "3aa62f3af6e23af62fbaaea3baa6327ab622faa62fbaaea67ee663ffa6ff3aa6f2bfe6fffffffffaaebg14",
  "5/2aa6ff2fa6ff6ee6ff6ef6ff3aa6ffffffff2ae6ffafaeff2aa6ff6ee6ff2aafffffffff2aa6ffaaaeff",
  "afaeff6ab6fffee6ff2af6ff2aa6ffffa6ff2aa6ffffe6g10/aefffffff22fa63f6ee6f22af6affffff2fa",
  "b6322ae6faafaeb62aa62eeeeee6ffa6322af6e22aa62aaaaea3aaa6326ab622faa62f6ee6666ee663fff6",
  "3f2aa6f2afe6fffffffafaafa22af6af2fa63f6ee6622af6a2faa62ffffff66ee6faafaeb62aa6366ef677",
  "3fb7322af6e22aa62aaafeabaaaebafabea7fff77f3bb7322aa62fffaf3faaaff2aff6fffffffaffaea22a",
  "b6a22fb6366ef66aaafea23af62ffffff22af6faafbea62ab6266ff6673bb7322af6e22af62aafbea3aab6",
  "fffffff6fef66f2ab6f22abf2fffb73g10/6fffffffafabeafaaaeaf2fa6ffeefeeffaf6af3aa62f6ab62f",
  "2ae6ffafaeaf2aa62f6eef6faaaebfaafeef2fa62faaaeafaaf63f6abf2ffaaf2f2aa62f2aaf2fffaf3f2a",
  "a6ffffe6fffffffffaaea22aafa33fbf366fff622afff23aaf22fabf222aeffaafafa62aaf2g12/22affe2",
  "2faffaaaffa3aaaff26abf22faafff2aaf222aaf23ffaf3f2aaff2afeffffffffafaffaaaaaeafafaebfff",
  "fffaaafeaabfaeaaeabeaaaaeefbbfbfbeaaaeafeeeeeeaaaeafaffeeeeeeeefafaeabaaaebafabeaafaae",
  "afaafeafeeeeebffaebfaaaeg13/afaaeaffffff6ffe6f6feefe2faf6a2faa6a2fab6a2faf6ffffaea7fbb",
  "7b6ffe6e6fee6e3fbf7f3fbbfbafaaea3fbb7b2fab6f2faa6affaa6a2faa6a3ffa6bffaa6fafffefffffff",
  "bffffb22aa6e33fbff6fee6e22af6f67ee6e26ab6e22ae6faafaeff2aa6f66ee6e62aa6e22ff6e22fa6eaa",
  "aaee3aaa6f2fab6eaffaeef2aa6f66ee6ebffaeff2aa6f6eff6fffffffafafef22bb6a22fb63eeffee66ff",
  "6effffff26bf6233bf7fffffff62fb6266ff6662bb6222bf6f2fbb62aabbef3abb6337bb732fbb62fabbea",
  "f2bb627fff67f2bb6f6eff6fffffffffbbeag144/22aa7a22fa7366ee7622af7fffffff26ab7222ae7ffaf",
  "afa62aa7277ff7773bb732faf7e66ee76aaaafa3faa7326abf22faa72f3bbf322fa727ffe77f2aaff2afe7",
  "fffffffafaafaa2fb6aa2fb6be6ef6ea2ef6affffffa6eb6aa2ff6fffffffe2eb6fe6ef6fe2eb6af7ff7fa",
  "2eb6baaefeag19/2eb6aa2eb6abffb6fffeb6faaffefffffffafebeaeefaea66fa6366fe67f6ff6a67fe6f",
  "66fb6277ff7ffffbfb66fa62ffffff66fa6266ff6e66fa62eefaea7efa6366ff62fffffffffa6266faf27f",
  "fa63f6fa6f6efe6fffffffeffaeag144/22af6a22fa6366ee6f22af6b23aa6226ab6222ae6faafaeafffff",
  "f66ee6662aa6222ff6e22aa62aaaaea3aaa6366eff62faa62f2aa62aaaaeafffffff2aaff6eff6fffffffa",
  "fafeag150/77fff7ffffff33ff7b3ffb7337ff7333ff7fbbfbfb73fb7377ff7773fb7333ff7f33fb73bbff",
  "fb3bfb7337ff73ffff77fffb7333fb733ffb73f3fb7f3bff7g13/eaaffaeafafbeeeefeeaaffbebaafaeea",
  "bfbeaaeffeafafffbbbfbeeeefeeafafbeaaffeeaaafaefaafaffffffeeabfaefaafafaaffaeaaafafffff",
  "bfaaaffeafeg10/bbfbg148/6efffb67ffff77ffbf6effff66g15/beeffbb7fffff66ffbb66ffbf6efffff",
  "fffbbeeffbb6fffbb66ffbb66ffbb77ffff66g10/6fffff6fffffffffbbeeg144/22ae6ff3ff7ff6ee6622",
  "af6f23fe6626af6622ae6faafeee62ae6666ee6673bf7f22af6e22fe66aaaeee3faef72faf662faf66f2ae",
  "6622af66fffeeff6ee6ffafe6fffffffefeeeeffffff66fef7f7ff7722af6a23aa6f26ab6222aeffaafaea",
  "62aa6266ee66f3bb7322af6effffffaaaaea3aaa63f6abf22faa6ff2aa6222af623ffa63f2aa6ffafe6fff",
  "ffffafaaea2fab6a22fb636fef6622af6b23ab623fbb7322af6faafbeaeaabea66ef6662abf2f2af6e33bb",
  "73faafea3aab6326ab62ffbb73f2ab6222ab623ffb63f2ab6f2fff6g13/22aa6a66fe6766ee662faf6a23a",
  "a6226ab6222ae6faafaea62fa6266ee6662aa62f2af6ef2aa62eefeee3aaf63ffffff2faa62f2aa6222aa6",
  "23ffa6ff2aa6f2afe6fffffffffafeab3bb7bb3fb73f7ff77b3bffbb3bb73bfbb73b3bf7fbffbfbf3bb73f",
  "ffffff3bb73b3bf7fb3bbf3bbbbfbbbbb7fb7bb73bfbb73f3bb73bbbbfbbffb7ff3bb7fbbff7g13/"]

/-- Packed bitset 26 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask26 : Nat := sunMask% [
  "efbfffffff7fffeg13/7fffbfffffffffeg81/7g321/eeefffffffffbg12/eg22/aeg10/beg11/eeg34/eg",
  "17/eeg147/bffbg10/e6ffff7fffff77g10/7fffffebg11/7ffffffffbfffffbeg11/effffffeeffff77g1",
  "1/7fffef7g22/eabffffafffffbeg16/bffffffbfefffffffeeg18/afeffeg14/efefffffffefefeg12/bf",
  "ffffbg20/afeafffffag16/7g17/7ffffeeag27/eg37/3fffffffffe7g19/efbffb3ffff36ffff6g11/7g1",
  "2/affefag18/afbffe2ffeffffffff7feffffffff6ffag14/3fffffffffeg14/bfbffffffffbg23/bg12/b",
  "ffffbg29/effffffffefeg25/bg23/afffeaffffff6fff7fffeefe7fff7fffffffffef7fefef6ffffeeag1",
  "2/6feeff7fffff3g11/7g11/2fff7g12/b7ffe7ffffe7g19/afbffe7g11/7g13/bfff2ffeffeffeg14/6fb",
  "fffaffffe7ffefeffffff7g11/eg11/7ffffffffefffffeg14/afffffbfbfffffff77ffffff7fff7ffffff",
  "fffbf7f7fbg23/bff7bfbffffffff7ffffff7fff77g23/77fffffffff7g163/afbffag11/effff7g13/eff",
  "e7ffffefag10/7fffbfffafbffeeffffeg18/afbe7bg38/bffbaffffbbffffbg60/bffffbg60/bffffbeg1",
  "1/6fffeg19/7fff7g25/7fffffeg11/7fff7g25/7ffffffffe7g13/effeeg145/efbffe7fff736ffeg12/7",
  "fffff7fffbfffeffefaffffff7fff7g13/7ffef6ffffff7ffef7g10/77g21/eg175/7g17/3g17/bg17/3g2",
  "9/7g17/3fffff3g24/efbffbffffffefeefeg14/afffefaffffffeg14/effeffffbfffeffffeg17/eefaeg",
  "13/bfffffbfffeg174/e7g10/7g24/eg10/77fffff7fffffeg16/efffff7fffff67g11/7g10/7g163/bg13",
  "/eeg20/3fbefffffeg14/7fbfff2fffff7g23/3g20/eg22/eeffffffff6ffff7fffff7g14/bfffffbfffaf",
  "fefag14/bfff2ffffeg12/7ffff7ffffff2fbg15/7ffff7g18/bfbefaffffff3ffffb6feffeg11/bffffff",
  "ffag15/7fffff6fefffffffff3fbffbg17/effbg14/b7g29/afbffa6fff67efffee7fff7fffbff3ffffffa",
  "fbeeg13/7fff776ffef6ffbffeffbef2ffffff7fff7fffffff3fbf63g21/e7g15/bfefbffffbg11/7g18/b",
  "fff7fbffffbg18/bg10/3g10/7fffff77bfff7g12/bg10/7g19/"]

/-- Packed bitset 27 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask27 : Nat := sunMask% [
  "efffffffff7g17/7fffbg91/7g624/7g38/bg44/7fffff7g173/ag39/efeg65/bfffffffffe7g21/bffb3f",
  "fff3g17/7g15/efeg18/bfbfff3ffeffffffff7g28/bfffffffffeg97/eg60/efffefffffffefff7ffffff",
  "f7g13/ef7fffef7ffffefeg12/efefffffffff3g11/7g11/ag16/bfffefffffe7g21/bffe7g11/7g13/bff",
  "f3ffeg20/efbfffaffffe7g11/7g32/efffffeg20/bg17/7g47/bg17/7ffff7g23/77g175/bffbg41/eg14",
  "/bfffffbffeg29/bg42/ag10/bg60/bffffbg66/eg35/7fff7g31/eg41/7ffffffffe7g13/effeeg145/ef",
  "fffeg22/7fffff7fffffffeffeffffffff7g20/ef6g11/7g33/eg308/eg59/effeffffffffeffffeg45/eg",
  "174/e7g59/eg22/7g29/7g163/bg35/3fbeg26/afffff7g44/eg92/2ffffeg24/ag44/efeffffff7ffffbg",
  "26/ag15/7g17/7ffffbg20/bg15/7g317/"]

/-- Packed bitset 28 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask28 : Nat := sunMask% [
  "ffbg11/eg13/7fffbg91/7g597/bg13/e6ffff7fffff7g17/eg12/7ffffffffbffffffeg19/eg17/7fffef",
  "7g22/eg258/bfffffffffe7g21/bffffffffbfffff7g27/efeg24/3ffeffffffff7g13/ag14/bfffffffff",
  "eg97/eg64/eg15/effe7fff7fffffffffef7g11/eeg12/7fefffffffff3g11/7g11/bg16/bfffffffffe7g",
  "21/bg29/bg12/eg25/eg45/efffffeg20/bg31/bg32/7ffbg15/7ffff7g24/7g173/bfbg14/effff7g22/e",
  "g12/7fffffffffbffeg24/bfbffbg42/bg10/bg60/bffffbg189/eg17/eeg160/eg12/7fffff7g10/efeff",
  "ffff7g17/7ffef6g11/7g33/eg193/bg35/bg29/7g17/3fffff3g26/bg12/efeg14/bg12/eg17/eg13/eg1",
  "7/eg17/bfffffffffeg186/7g36/7fffff7fffffeg22/7g29/7g163/bg14/eg44/7g56/eg43/7g48/7ffff",
  "eg17/7ffffffbg44/eg13/bffeffeg11/bg24/7fffff7feg14/bg17/effbg15/7g45/ee7fff7fffbffbg30",
  "/7ffef7ffbffefffef2ffffff7fff7fffffffbffffbg21/e7g19/bg76/bg16/7fbg16/bg10/7g19/"]

/-- Packed bitset 29 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask29 : Nat := sunMask% [
  "ffbg11/eg13/7fffbg425/bg35/aeg10/beg11/eeg52/eeg173/7g39/bfffffbg25/77g11/7fffff7g23/b",
  "fffffag23/bg17/eg38/eg11/eg20/bg29/bg69/eg37/3fffffffffe7g21/bfffbfffff7g32/eg26/3ffef",
  "fffffff7feg11/ag24/eg62/bffffbg40/eg53/eeg10/7fffeffeffff7fffffffffeg14/eg14/eg37/7g12",
  "/bfffffffffe7g21/bffeg39/eg16/bg54/efffffeg20/bfffffffff7g21/bf7g27/bff7ffbffffffff7ff",
  "ffff7fff77g24/7fffffffff7g163/bfbffbg11/eg27/eg22/bffffffffeg18/bfbe7bg41/bbffffbbg136",
  "/bg123/eg17/eeg150/e7fff7f7ffeg12/7fffff7g10/efag24/7ffef6fffffffffef7g10/7g22/eg211/b",
  "g17/3g47/3fffff3g26/bffbfffffffffefeg14/bg12/eg17/eg13/eg17/eg17/bfffffffffeg229/7g28/",
  "7fffffe7g22/7g177/eeg44/7g35/7g20/eg32/7g10/7g14/bfffffffffbffffag18/7g22/7ffffff3g22/",
  "7g20/befaffffff3fffff7feffeg11/bg30/7g34/effbg15/7g39/7fffffee7fff7fffbffbg30/7ffef6ff",
  "bfffffbef2ffffff7fff7fffffff3fbf63g21/e7g15/bfefbffffbg36/bffffbg29/bg10/7fffff7fbfff7",
  "g12/bg30/"]

/-- Packed bitset 30 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask30 : Nat := sunMask% [
  "g10/7g17/7fffbfffffffffeg705/77g10/7ffffffbg20/bfffffbg25/77g11/7fffff7g23/bg149/ag107",
  "/3fffffffffe7g21/bfff3g35/affeg20/bfffff2ffeffffffff7g38/eg14/bfbffffffffbg23/bg12/bg9",
  "5/afffefffffff6fff7fffffff7g13/efffefef7ffffefeg12/6fefffffffffbg11/7g11/2fff7g12/b7ff",
  "e7ffffe7g21/bffeg12/7g17/2g23/6fbfffaffffefffffeffffff7g32/efffffeg14/ag15/7fffffff7g1",
  "5/7g30/7bg17/7fff77g23/77fffffffff7g165/bffag33/e7ffffeg16/bfffffbffefffffeg20/be7bg38",
  "/bffbfffffbg66/bffffbg60/bffffbg36/7fff7g31/eg41/7ffffffffe7g13/effeeg150/eg22/7fffff7",
  "fffffffeffefag27/ef6ffffff7ffff7g10/77g21/eg344/eg23/effeffffffffeffffeg17/eeffeg13/bf",
  "ffffbfffeg174/eg36/eg46/7fffff77g11/7g10/7g199/3fbeg26/2fffff7g44/eg58/bfffffbfffeffef",
  "ag14/bfff2ffffeg24/6g41/bfbefaffffff7g31/eg21/6g11/7fbffbg17/effbg14/bg318/"]

/-- Packed bitset 31 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask31 : Nat := sunMask% [
  "ffabffffffff7feeg10/efffffbg12/bg14/7feeff7fffffffag11/aag35/eg330/efffafeg17/eg15/eeg",
  "10/aeeg10/eefffff7g16/eg12/7g16/eeg147/eg13/e6ffbf7bffef6eg15/beg11/77fffb73ffbfffffaa",
  "g10/eafbffffeeffff77fffff7ffff77fffaf7g21/bebffebffffffff7fffffffafefffff6ag16/eeg12/7",
  "ffb7b7g19/af6fffffff7fef6effffff7ffbfffffb7bg27/bg18/ebffff6eg15/bg13/7fffeg11/bg31/6f",
  "ffaf3fffffffffe6g21/afffffffff7ffff7g12/7g14/afbg18/7g17/7faaff7fffffffabfffffff6fffaf",
  "3fffffffffeg22/eg42/bfbg28/eeffffffbfafefffffffbfafebfffffeg10/effffbeg16/beg13/7feffe",
  "3faf7affafffbfef7g10/bfag12/7feffe7fbfff3fbffbffffff3fbbfb7fff7f3ffe7efffffefffafbg10/",
  "7g21/ag17/bfffffeg18/ag16/ebg35/efefffffffffefffffafffffbg20/bffbg26/bfbg32/7ffbffffff",
  "bf7ffffff7fbff7g33/bg164/bfbg15/bfbf7g24/eg10/7fffffffffbfff7ffffeffffffffbf7f7fffffbf",
  "bfffffffffbffffbg29/bbffbg16/effag41/eg48/bffbfffffbg17/bfbg22/eeg51/eeeg10/eg18/efffe",
  "g11/eeg16/eeg147/bg12/efffffffbffff7f7fff7g10/efaffffff7ffff7ffffff7fffff7ffef6fffffff",
  "ffef7ffffffffbf7ffffffeg15/eg186/7bffff7f7fff7g10/bfbg12/7ffff3ffffff3g11/3ffb7fffff7g",
  "12/7fffb7b7ffff7g26/bg12/efeffbfffffbffag15/ag17/ag13/eg17/eg11/efffafbfffffffffeg186/",
  "6eg40/67g22/efffff7fffffe6fffff7g16/7g165/eg11/eef6g10/7effeg27/7fff7g12/6ffffff7feef7",
  "ffffff7feff6g10/77fffeg23/eg19/7bfaffaffffff3fag14/ag18/7g17/bfabf3ffffff3fafffffffffb",
  "ffff3fffaf3fffag16/bafbffefffffffff7feffeffffffffef7a7fff7g19/7fffff7ffbfag21/b7bfffff",
  "efffbffffffffbffbff7fff7g41/ee3fff7fffbffebg14/aeeffffff7fff777ffe76ffbfffffbfeeffffff",
  "7fbf77ffffff3ffe66fffffffffag11/a6g15/bfefbfbbg16/bfffffbffbbfbg12/bfbg16/7fffffffffbf",
  "fbffffffbfffffffff7fbfbf7bffffffbffbfbg10/7g19/"]

/-- Packed bitset 32 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask32 : Nat := sunMask% [
  "ffbg11/eg11/efffffbg425/afeg34/eg10/bg67/eg161/e6g10/6eg16/eg21/bfffffbg20/eg21/ef7g22",
  "/eg30/ag17/eg12/7ffffb7g31/efffffffff7g10/bg83/7fffeg59/e7g21/bg14/7g27/eg38/7fffff7ff",
  "fffffag24/eg97/eg80/effeffffffffefffbfef7g12/eg12/7fefff7fffff3g11/7g11/bg27/7g21/bg42",
  "/eg53/eg17/eg26/bg29/bfbg32/7ffbffffffff7ffffff7ffff7g198/bfbg65/bg27/bfbg45/bg266/eg1",
  "7/eeg160/eg12/7fffff7g10/efeffffff7g11/7fffff7ffff6g11/7ffffffffbg24/eg229/bg53/7g26/b",
  "g12/efeg11/eg15/eg17/eg13/eg17/eg27/eg229/7g28/7g29/7g177/eefeg42/7g16/eg20/eg18/eg23/",
  "eg19/7g12/bfag33/7g22/7ffffffbfag20/3fffeg17/eg16/eg11/effbg24/7fffff7g34/eg18/7g45/ee",
  "ffffffffbffebg29/7ffef7ffbfffffbffeffffff7fff77ffffffbg26/e7g19/bg29/bg46/bg16/7fbffff",
  "bg22/7g19/"]

/-- Packed bitset 33 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask33 : Nat := sunMask% [
  "ffbg11/eg17/bg41/ag11/bg36/eg334/afeg33/eg11/afeg34/eg30/eg161/eeffffffffefeeg16/eg18/",
  "bffffffffag14/bffffeeg21/eg24/eg30/ag17/eg17/b7g19/bg21/7g10/bg83/7fffeg59/e6g36/7g12/",
  "7g16/bg18/7g17/7fbfff7fffffffbg122/effffffbfbg74/effffffffefffbfef7g12/ag14/efff7fffff",
  "3ffffbffffff3ffffb7fff7fbg14/eg12/7g64/eg53/eg11/efffffeg26/bg29/bfbg32/7ffbg15/7ffff7",
  "g198/bfbg65/bg17/bf7fffffffbfbg45/bg64/eg48/bg152/eeg16/eeg147/bg12/eg12/7f7fff7g10/ef",
  "affffff7ffff7ffffff7fffff7ffffeg11/7ffffffffbg24/eg236/3g11/3fff7fffff7g17/7f7g31/bg12",
  "/efeg27/eg17/eg13/eg17/eg27/eg228/7g29/7g29/7g177/eef6g11/eg59/7ffffffffeg18/eg23/eg19",
  "/7g48/7g17/bfbff7g29/3fffeg17/eg16/eg11/ef7fffff7g19/7g10/ag22/7bfffffeg18/7fff7g41/ee",
  "ffffffffbffebg15/eeg15/e77ffbfffffbfeeffffff7fbf77ffffffbffeeg10/eg11/eg20/bg28/bbg16/",
  "bg16/7g12/bffffffbfffffffff7fbg27/7g19/"]

/-- Packed bitset 34 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask34 : Nat := sunMask% [
  "ffabg10/eg47/eeg22/bbg370/afeg17/eg15/eg11/afeg34/eg30/eg147/eg13/eeffffffffefeeg15/be",
  "g18/bffffffffabg11/bfbffffeeg21/ag23/befffebg16/afeffffffeg16/eeg15/bg22/bf7g22/bfffff",
  "f7g53/6eg15/bg29/bg31/6fffbg12/6g31/7g17/7g14/bfbg36/7fbbff7fffffffbbg11/bg116/bfbg11/",
  "bffffffffeg33/bg19/effeffeffeg20/eg14/effeg34/7ffffffefffeg12/7g39/bfffffeg18/eg17/bg3",
  "5/eg11/efffffag26/bffbg64/bffffffbffffffff7g203/bfbg65/bg21/7fffffbfbfffffffffbg35/bff",
  "bg19/eg41/eg48/bffbg23/bg24/eg101/eg16/eeg160/efffffffbffff7f7fff7g10/efag41/7ffffffff",
  "bf7ffffffeg210/7fff7g10/bg38/3ffb7fffff7g16/b7f7g44/efeffbfffffbffag15/eg17/ag13/eg17/",
  "eg15/bg270/7g29/7g165/eg11/eef6g10/7eg68/eg18/eg23/eg19/7ffbffbg42/7g17/bfbbf7g27/af3g",
  "20/baffffeg23/ef7fffff7g28/bfag21/b7bfffffefffbg11/bff7fff7g41/eeffffffffbffebg32/ef6f",
  "fbfffffbfeeffffff7fbf77ffffffbffeeg10/ag28/bg97/7fffff7g43/"]

/-- Packed bitset 35 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask35 : Nat := sunMask% [
  "ffag11/eg11/efffffbg421/efffafeg33/eg11/beg11/eeg52/eeg210/bffffffffbg68/bffefffffffff",
  "7fffffffefeffffffag16/eeg17/b7g21/6fffffff7fef6effffff7fffffffff7bg87/eg43/6fffff3ffff",
  "fffffe6g21/afffffffff7g17/7g14/efbg36/7fefff7fffffffaffffffffeg15/eg67/bg40/eg18/eg16/",
  "eg17/eg18/effeffeffefffffeg14/eg14/eg31/7fffff7efffffeg16/7g45/eg18/eg16/eg36/efeg15/e",
  "g26/bg29/bfbg35/bg15/7g203/bfbg65/bg27/bfbg14/bg29/bbg22/eg41/eg48/bg28/bg22/eeg51/efe",
  "g10/eg18/eg15/eeg16/eeg160/eg12/7f7fff7g10/efag18/7fffff7ffff6fffffffffef7ffffffffbf7f",
  "fffffeg15/eg211/bg17/3g47/bfffff7g26/bg12/efeg11/eg15/eg17/eg13/eg17/eg11/efffffbfffff",
  "ffffeg258/7g29/7g165/eg11/eeg12/7g69/eg18/eg43/7ffefffffffff3fag33/7g19/eff7g27/ef3g20",
  "/befbffefffffffff7feg14/a7g64/eg18/7g45/eeffffffffbffebg32/ef6ffbfffffbffeffffff7fff77",
  "ffffffbfffeeg21/e6g15/bfeg48/bg29/bg16/7fffff7bg11/bg30/"]

/-- Packed bitset 36 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask36 : Nat := sunMask% [
  "ffabg10/eeg10/eafffeg30/affff7g17/eeefffeg30/ag33/77fff7f7g45/7f7ffff7ffff7g12/7ffff7g",
  "12/77fff77ffffff7g168/ebeffffffff7fffff6ffeffbaaeg14/eg18/ag10/aafeffffffffefefffeffff",
  "fffe7ffffffff2fe7ffffbfff6ff6g16/aeg14/7ffff7fff7bffffffbfff7fffffffbbfbg19/7ffffff33f",
  "bfbbbbffbffff7f3fff733fbf7ffffffff7fff7ffff7g22/bfbfbg17/bfffbg19/bfbfbg17/bfbffffffbg",
  "20/bg11/bfbfffffffbfbfbbg18/bfbffebeefffffff6fffffeafeff7fffeg13/effeeg14/bffff2g17/ef",
  "f7fffffffffef6efefffffafbffffff7g23/eeffbbfbg20/ef6effff6g10/bfbg14/afffffaffffffbe6g2",
  "9/afffbf3fffbffffffeg21/efffffffff7ffffeg12/7g12/afafag24/bafbfffbbffb7fffff7fffff7fab",
  "fffefffaf2fbff7ffafbf6eg15/bfffffbfbbebg19/bfafffeffefffffffbbfbfbg17/bfbg17/effffbfff",
  "ffbfbfebfefffffefefffffafbfeffeg13/bffaebg15/efeffeffeffef7g16/efeg14/effeg33/e7efffff",
  "efffefeffffffffef7g21/efeeg13/eff7fffef6eg13/efeg16/bffffeg20/7g10/eeefefffffefefefffa",
  "effeaf6g15/bfefbbfbg15/7g42/bffffbbfff3fbbffbbbg15/bffbg21/7g166/bfbffaffffff7ffff6g27",
  "/ag22/bfff7ffff6g12/3ffff23fba7fffffffbffafa7ffe77ffbg15/bfbbfbbffbfag16/6eg41/eg42/bf",
  "fffabffbffffff6g13/bffbfbfffffeffffff77fff7f7ff6ef7feff7fff7g30/ef6ffff76fffeffffff7ff",
  "f7f7eff6g12/efefef77fff77feff6g16/eg151/efffffffffeffb2fffbfffe7e3fff7fffffffbafefag17",
  "/e73ffff72bfffbfbffb7ffef7feffffbfbf73fefffebafefafffffff2g185/3ff7ffffb7f7fff7fffffff",
  "bbfbg19/7ffffff33ffffbbffff7fff77bfff7g13/3ffb777fff77f3ff7g20/bfffbfffffffefefefebffb",
  "ffbafafeg11/efeg19/bfafffffebbfeg17/affbafafffffffefefefffffffabg18/bfbg166/7g71/7g29/",
  "7g165/efeffffffff6eee6f6ff6ff7fe6efeffeg32/6fffff6ffe7g17/effef66fffffefffffffffeeg24/",
  "eg13/7fff733affbf3fa6f3fff6g31/7g19/ee77g17/bf7ff7fbffa63f3ffeg15/bffbffefeeffffff7fef",
  "ee7fef6fffebfeffff7fffffffbffbeag14/affaffeg11/bffbffff7f3fffeaffbbg12/7e3ffffbffag26/",
  "efffffff6ffee3fff7bf7bf7afeff6g30/6fabffff2bbeeffffff7fff77ffffffbfbfeafffffff2fa7afff",
  "ffffaffeg15/bfeafbbffbg13/bfffff7ff7fffff7g10/bfbg19/3fffff3bbfbfbffffffff7fffff7fffbf",
  "7bfffffbg36/"]

/-- Packed bitset 37 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask37 : Nat := sunMask% [
  "ffabg10/eeg10/effffeg30/affff7g18/eefffeg30/ag33/77fffff7g45/7f7ffff7ffff7g17/7g12/77f",
  "ff77ffffff7g169/bg15/6ffefffafeg14/eg18/ag10/ebg12/efffeg17/7fe7ffffbfff7ff7g16/aeg146",
  "/bg17/bfffbg19/bg21/bfbffffffbg34/bfffffffbg23/bfbffebg15/eafeffffffeg13/effeeg19/3g20",
  "/7fffffffffef6ffefffffbfbffffff7g23/effffbg24/6effff7g40/bg31/efffbf3g10/eg31/7ffffeg1",
  "2/7g12/afffbg24/bafbffffffff7g13/affffffffefffbfffffffffeeg21/bfbg39/bffffbg52/eg18/bf",
  "fffeg17/eg18/effeffeffeg20/eg14/effeg34/7ffffffefffefeg10/7g45/eg16/eg18/bffffeg31/eff",
  "fefffffffefefffafffeag17/bfffbffbg58/bfffffbffffffbg45/7g166/bfbg14/eg50/bfff7ffffeg18",
  "/bfba7g10/afag27/bfbbffbg19/eg41/eg48/bffbg23/bfbg12/77fffff7fffef7ffff7g36/7fffffffff",
  "effffff7fff7fffff7g12/efffef77fff77feff6g16/eg161/efff2fffbffff7f7fff7g12/ag18/73ffff7",
  "6g13/ef7feffffffbf7ffefffeg13/2g185/3ff7fffff7f7fff7fffffffbbg21/7ffffff33g10/7fff7fff",
  "ff7g16/bff7fff77g25/bg11/efefefebffbffbffafeg11/eg29/efffeg17/eg15/efffffffffeg19/bfbg",
  "238/7g29/7g165/eg10/6eefffffffff7ff7ffeg35/6fffff6g26/7g16/eg39/7fff7bbaffbfbffff3g35/",
  "7g19/eef7g27/af3f3g18/bffbffefffffffff7fefeeg24/bffffbg14/effaffeg25/eefffbg13/e7g42/6",
  "ffeeffff7bf7fffafeffeg30/6fefffff2fbfeffffff7fff77ffffffbfffebfffffff3fafffffffffaffeg",
  "17/effbbg16/bg27/bg19/7fffff3bbfbg16/7fffbf7bg42/"]

/-- Packed bitset 38 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask38 : Nat := sunMask% [
  "fffbg11/eg71/eg68/7g52/7g24/7ffff7g12/7ffff77ffffff7g169/bg21/bg47/bg13/eg11/effffffff",
  "fbfefffffbg171/bg43/bg19/bg29/bg13/bfffffffbfbg21/bfbfffbg105/bfbg35/bg41/bg29/bg31/ef",
  "ffbf3g42/7g17/7g14/bfbg36/7fffff7ffffffffbfffffffffbfbfffffffbf7g47/bg39/bg30/bg20/bfb",
  "g21/bfbg17/efffffeg23/eg17/eg41/efffeg77/eg53/eg11/eg32/bffbg71/bg23/bg21/7g166/bg76/e",
  "g12/3ffff3bg11/bffffbg29/bbffbg61/eg42/bffffbbffbg23/bfbg311/bffffff3g16/bg41/7ffffffb",
  "g11/bffffbfffffff7g196/7g14/bg38/7fffffbg17/3ffbff7g30/bg13/efefffffbfffffag15/eg31/eg",
  "17/ag15/eg29/bfbg445/7fef7fffffff7fffeg77/efffffffffeg39/7ffffbbfffbf3g61/eg29/afbf3g2",
  "1/bg47/bg17/ag24/bffffag18/7g42/7fffefffffff7fffeg35/6g18/7ffff7ffffffbg12/bg11/bg166/"]

/-- Packed bitset 39 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask39 : Nat := sunMask% [
  "g15/eg69/efeg68/7ffff7g47/7g29/7g12/77fff77ffffff7g169/bfffffffff7g11/bg47/bg13/eg29/b",
  "fff7g35/7g29/bg21/7fffffffbfbfbg17/37g16/7g29/bfbg41/bg21/bg29/bg11/bfbfffffffffbg23/b",
  "g13/7fffffeg65/eg17/efffffbfbg107/bg31/bfffbf3g42/7g17/7g12/bfffbg31/bffff7g11/7g10/bf",
  "3fbfffffbfbg24/bffffbg19/bg39/bg19/eg10/bffffffeg13/afbfeg21/bg17/efffffeg23/eg59/efff",
  "efeg35/eg23/eg13/eg55/efffefffffffefeg30/bffbg68/bffbffbbg16/bffbg21/7g171/effffff7fff",
  "f6g59/eg17/2bg11/bffffag29/bbffbfag102/bffffabffbg25/bg306/bbfffbg18/bbfffbg30/bfffff7",
  "g11/bg11/bbfffbfffffff3g208/bbg34/bfffff7g23/3ffbff7g30/bg11/efefefefffffffffeg13/eg33",
  "/eg17/efffeg11/eg477/7g11/7fffeg65/eg11/eg35/eg19/bfffbf7g61/eg19/bf7fffffffafbf3g21/b",
  "fffffeg89/eg17/e7g34/efffffff6fffefffffbf7fffag35/7g18/7ffff7g19/3fffafffffffag47/7g11",
  "8/"]

/-- Packed bitset 40 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask40 : Nat := sunMask% [
  "g15/eg11/eg39/7g17/efeg68/77fff7f7g45/7f7g40/7ffff77g176/bg15/7fffffffag59/eg21/7fefff",
  "ffbfff7g35/7ffff7ffffbg18/bbg21/7ffffffbbfbfbbbg15/3g13/7fff7g29/bfbg21/bg19/bg21/bfbg",
  "27/bg11/bfbfffffffbfbg23/bfffbfffffffff6fffffeg47/3g17/eg17/efffffbfbg107/bfeg29/efffb",
  "f3fffbg38/7ffffeg12/7g12/afffag31/bffff7g18/efffafffbfffffffbg18/bg32/eg57/eg17/eg13/e",
  "g41/efefffffeg23/eg17/eg41/efffefeg35/eg13/eg23/eg23/eg31/efffefffffffefeg30/bbfbg15/7",
  "g47/bg10/bbg16/bffbg21/7g171/effffff7ffff6g59/eg17/2bffaffffffffbffaff7ffef7g18/bffffb",
  "bffbfag59/eg42/bffffabffbg20/bffffbg595/3g22/bbg21/7g12/bfffff7ffff7g18/3ffff77ffff7f3",
  "g23/bg11/efefefefffffffafeg13/eg29/efffeg17/efffag11/eg477/7fffff7fffff7g137/3fffbf7fa",
  "g59/eg19/bfffffffffafbf3g21/bg27/bfeg35/ag29/ag17/eg35/efffffff6fffefffffbf7fffag35/6f",
  "eg16/7ffff7g19/3fafafffffffbg47/7g41/7g76/"]

/-- Packed bitset 41 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask41 : Nat := sunMask% [
  "feafffffff7fffef7fffffffffaf7ffebffffeff7feeffffffbg10/6affff7bf7fffffffffbfffffef7ffe",
  "eg10/7ff7g15/bg33/efeefff3fffb63faf3fffbf3fbg10/ebeaffffffff6feff3f3efff6feff3fffbfbff",
  "eefff7fff77ffff3ffebfb6ffef77ffffff3eeg16/eafbg294/6fffeff7fe7f6fffefffffff7fff67fffff",
  "fefffefeffeeeffffff6ffff76fff6e67fefefffffffffef7ffff66fffe7fffffff6ffe667fff67fffeg19",
  "/efbbffffbfffffffff7fbfffbffbbf7g13/bfbfbfbbffbfffffffbfffbfbbffffbbbg25/7fffffffffbf7",
  "fffbf7g21/bfbffebfafbfffffeefeffaafeafbfffaffffffffeffffafbeafaabeag13/befeeffaffffbff",
  "ffffffefffffffffefeffeebeffffbfffffbfbg20/efeefaabfafafb6ffeffefffffffffae62feaf6fffbf",
  "6ffffbfbfabaeafffffffaaffbfaafeefbfag12/efffffffffeef7feea62fffaf3fffaf3faae6g20/6aafb",
  "b3fbff6efffef2afffffffff7fabfbaaafffaafafaeaaafag12/affffe22faffbbbffb7feffffeg12/eafa",
  "effafafffffffefeg14/bffffbffbffbg12/bfbfebaffffbbfbffbbfbfffbffffbffbffbg34/efffffffef",
  "ffefffffefffffeffffffbffffeg13/afffebffffffefff7f6feefe3fbffb6faf7e3feffbefaf7ffffefeg",
  "12/6feffe3fbf7fbfbbffbfbbfb7fffffffef7f2faf7fffea7afffafafffa7bffee7g20/aaa7e7fffff6fe",
  "fef7bffff6fef6f7eefef2aefffeefeefffaaefffffff6abffeaaffee6ffefebbfbff7fff7fffef7ffffee",
  "ffeeaef6ffe6ebffaeffbae6g13/afbfeff6fb7fa6fb6feeffee77g10/36ff63ffff7fffffffeffbfaffff",
  "ff7ffff2a7ffefffffffbfffffffff67f7ff7faffbebfffffffffb627fff67f6ff7g16/beag146/aefafff",
  "f7f7fef762fafffffffffbffffb2fef7ffffafffbaafaffffff7bbff72faf7e6feff6bbbffbffffffffeff",
  "6afaa73fffbff6ffa7f7ffe77g18/afabfbfffffabffbffffffffaffffafffffffffbfbag14/bffffffffe",
  "ffffaffffffaffffbfffffbg21/bfffffffabffbg20/bffbfbfefffaffffffe7fff7f7fffae7fefffffbfb",
  "7fff7ffffbfbeefaeafffffff6fffffeff6e67fffefffffb7ffe67feff6g10/ae2fffef37ffb67fefe6g13",
  "/effaebg145/2ef7eaafbff7ffefff2fffbafee7f3feb73fbff7faffafag13/aaffaf3ffff66eef6bffbff",
  "7feef7f6effe7ffe77feebfeeffefafffffff2aeg14/afaffag150/77g11/3fffb7fff7fffffff3fff7fbb",
  "fbfbfbfbfbffffff73fff3bfff7f33ffffbffffb7fff77f7ff7fffff7fffffff7ffbf33ffb73f3ff7g20/a",
  "bffbeafbffeefefeeebffbeffafafebbfbeabfffeafafffbbfffffffffefffffffbfffeebffeg13/efffee",
  "fbafbfeffffeffafafffffffefeg17/bfbg148/7efffbeg17/76g15/bfeffbbg13/6ffbf7g23/7fffff67f",
  "fff77g16/6g164/6ee7ffffffff6ee6f37bfff77fe6f76af6f3ebf6fffffffeeefefffffff77bfff26ff7f",
  "26feg16/ef6f3fff6ff6efeg10/eeff6efeg13/efefffffffff67fffff7ff7723afeaa3aa6f36af63fabff",
  "feefefefbbffbg12/2aff6eg14/eeefffffffaffeg14/3ffa63f2ag15/afaaeaffabfa32ffef6fefeeffff",
  "ff23fbfa7ffbfb6eefefbafbeaeaabefffffff62fffef2efee33bbfbffffffffefefffefeeffbbfff6effe",
  "ffffeafffffff2bg22/abafaf6ff6fe6ff6effbffa23bafaf6fb6b2abf6fffffffeefafeffffff66fff6f2",
  "bf6ef2baf6ffffff7fff67ffffff3fbf63f6ff62fffa6ffffb6ffabe6g15/bffff3bffbf3fb7ff7ff77fbb",
  "g11/bb7bfbff7ffffbfbffbbfbfffffff7fff7f7ff7ff3bbf3fbbbffffff7ff7ff77ffbf73fffbfbfffbfb",
  "g30/"]

/-- Packed bitset 42 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask42 : Nat := sunMask% [
  "ffefffffff7fffeg13/7g13/eg79/bg81/efefffffffffefeg47/eeg16/eg458/bfffff7g15/bfbg20/bff",
  "fffbbg25/7fffffffffbfffffff7g21/bfbffebfag14/bffffffffbffffffffefffffffeeg20/effeg26/e",
  "feg10/bfffffffbg20/efeefffffag28/7fffff7ffffffbg23/efffeg37/3fffef3fffe6g21/abffbfffff",
  "6g19/ebffffffffaffag20/bfffffaffaffbfbfff7feg24/bg11/eg14/bg10/bg12/bffffbbffffbffffff",
  "bg59/eg22/bg18/bffffbffffffefff7f6feeff3fffff7fffffffefffefef7ffffefeg12/7fefffffffffb",
  "ffbfffffbfb7fffffffff7f2fff7g10/bfbfffe7fffee7g21/bffeg12/7fffff7fffffffffef2fffffeffe",
  "eg13/6fbffeaffffefffffeffffff7g15/efffffff7ffffffffeeffffeeg13/affffffffbffffff7ffffff",
  "e7g15/7g30/3ag11/bfffffffff77g23/77fffffffff7g16/bfag146/affaffff7fffeffeffbg17/efffff",
  "feg22/afffffeffeffbffbg14/aa7bfffffffffbg28/bbfbfffffabg26/bg38/bffffbg35/bg24/bffbfbg",
  "36/7fff7ffffbg26/eg11/7fff7g25/7ffffffffe7g13/effaeg147/effeffffff7g10/bffff7g13/effff",
  "ag24/efeff6ffffff7ffff7g10/77g20/ag17/affeg167/bg21/bg19/bg45/bfbfffffbg36/effefefffff",
  "bg12/eg23/eg11/effffeg17/eeffefbg11/bfffffffffeg19/bg154/eg36/eg46/7fffff67g22/6g165/e",
  "g12/effffffff7fffffffbfff3fbg23/bfff2ffffffffeg46/eg38/7g14/bfefffbfffeffefeg18/2ffffe",
  "g24/effeg14/7ffee7ffbg15/afbafbffabff3fffffefefeeffffff3ffbfbffffff6fefeg19/6g10/ebfbb",
  "fbg16/eeffbbg13/bffffffffbg309/"]

/-- Packed bitset 43 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask43 : Nat := sunMask% [
  "ffag11/eg11/efffffbg29/bg23/eg35/bg81/7ffff7ffffff7ffff7g30/7ffff77g463/bg20/bg50/bg36",
  "/bg29/bfbffebfag14/afeffffffag16/eeg40/efffffffffefeg10/bfffffffbg22/eefffbfag28/7g40/",
  "ag31/afffaf3g10/eg21/afffbfffff7g59/bffaffbfbfff7g26/bg34/bffbg12/bfbffbbffffbg12/bfff",
  "fbg40/eg11/eg18/bffffeg17/ebg10/7fffeefeffffffffefffffeg14/eg14/eg31/7fffff7ffffffefff",
  "efeffffffffef7g21/affeg20/efeg17/eg15/bg12/efefffbg17/eeg10/efefffeefffbfeg15/bfeffffb",
  "ffffff7g23/7g43/bfffffffff7g35/7g165/bffaffff7ffffffeg44/bfffffbffffffffeg18/bfba7bfff",
  "ffffffag28/bbfbfffffabg107/bg26/bfbfffffag11/7fffffag23/bg29/efffffb7fff6g18/afffef37f",
  "fff7ffff6g16/afbg149/efffffffffefffffffbffff7fffff7g12/ag24/7g11/7ffef7fffffeffff7ffff",
  "ffeg203/bg23/bg17/bg45/bfbfffffbg26/bffbfffffffffefeffbffbfffffaffbg44/eg17/effbafbfff",
  "ffffffafag27/bfbg238/7g29/7g165/eg11/eeg12/7g46/eg24/7g16/eg32/7g10/7bfafeabfffefffafe",
  "g12/eg18/7g19/eeeg28/ee3g20/bffaffeffe3fffff7fefeeffffff3ffffag30/7fffffffeg19/efffffe",
  "efffbg13/eg35/effff7fffffeefffffb7fbffaffffeg25/7ffff6ffbfffffbaf6ffffff7fff77ffffff3f",
  "bf63fffffffffag12/6g15/bffffffffbffff7g36/bg29/bg10/7fffff7fffff7bg11/bg30/"]

/-- Packed bitset 44 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask44 : Nat := sunMask% [
  "g163/7g15/7g29/7f7fffffffff7g35/7g331/7ffff7g16/7g29/7g29/7g17/7g31/bg21/bg19/bfffbg17",
  "/bfbg43/bfffffbg23/bfbfffffafffffffefffffefffbfffffeg13/efffeg19/bg43/bg31/efffffeg41/",
  "bg25/bfbg25/7fffffffffbf3fffbfffbg28/b7fbff7g17/7g12/ag34/bbffff7g26/bg26/bg164/efeg29",
  "/eg17/eg45/efeg35/eg12/7fffff7g18/eg23/efffffffefefffbff7g14/effffffff7ffefeg37/7fbfff",
  "ffffff7g47/7g10/bg20/bg11/bfffffffff7g171/affffff7ffff63g58/6g17/6bffaf3fffffffffaff7f",
  "fef7g18/bffffbfffffabffbg25/bg29/eg11/bg35/abffbg20/bffbfbfffffag13/7fffef7feg19/bg19/",
  "efffff7fffeffffff7ffffffeg19/ef37g26/afbg149/effffff7ffffff3fffbg23/ag17/ef3fffff6g10/",
  "7ffff7fefffffffff7g11/afffffff3g185/bfffbg18/bbfffbg17/bffffffbbffffbg34/bbffbfbfbg23/",
  "bfffbfffffffefefefefffbfffefafefffbfffffffeg29/efffeg17/efffefbfffffffffeg31/bg450/7ff",
  "fff7g126/7fffff7fff7f3fffbfffafffffff3g51/eg29/af3f3g21/bffffff3g10/effffff3ffffa7g16/",
  "ag17/eg29/efffbg13/ag35/ef7fffffefffefffffb37fffffefffbg29/6f6g16/7ffff7ffffff3ffff3ff",
  "fffffffafffffffffbg23/bfffbf7fbfff7fffffbg15/bg11/bg17/7f7fffff3fbfbfbfbg13/7fffff3g11",
  "/bg30/"]

/-- Packed bitset 45 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask45 : Nat := sunMask% [
  "feg24/bg10/effffeeffffffbg11/bfffffbg22/eg30/bg33/efeeffffffffeffbfffffbg16/efffffffff",
  "efefffffeg12/bffffeeg20/effeg326/efffeff7feffeg16/7ffffffefffefffffefffffff6ffff76g20/",
  "ef7ffff77fffe7fffffffeffe677fffe7g25/bg21/bffbbg19/bfbbffbfffffffbg49/bg31/bfffffbffff",
  "fffeffeffaaffbg19/affebfaafebg13/beg29/eg12/bg33/eg11/eg12/aeefffeg16/abg16/aag29/eef7",
  "fffffffffaf7fffef7fbafeg20/6ffffb7ffff6efffff2ag11/abffeeefffaafffffaag28/bbfff7g23/ef",
  "fbg26/bg155/efff7f6feeffffbfffefag33/efefffffbf7fffffffffbbff7fffffffff7f2fff7g10/efbf",
  "fffffffef7g37/7bg11/effff6effffeeffefffffefffffff6ebfffeeg26/7ffffeffffffff6ffe6ffffee",
  "fffff6g13/effffff7ffffffffefffffeff7g11/7g35/7g10/bfffffffff7g10/bg14/7ffffff7g20/eg15",
  "0/bffff7fffefffffbg14/bffeg11/affbg14/ag11/bg17/ae7bfffffffffafffffeg22/bffbfffffbbg26",
  "/bfbg77/bg24/bffffbg19/7fffbeffefffffbfb7g10/bfeffeffffffff6ffffffff7g40/ef37fffefffff",
  "6g13/effefbg145/eff7feeffff7ffffff3ffffefef7g13/effffbg13/aaffff3g16/7ffff7feffff7fff7",
  "7ffffffeffffbfffffff3bg15/efbg297/efffffeffeffefffffeffeffffffffefffffeg17/eg38/efffff",
  "fffeffeg180/7g23/7g39/bf7g23/7fffff7g23/7g177/efff7fffff7fffffffeg17/efeg13/6g27/eg23/",
  "efffefeg36/7fbfffbfbbf6ffebff3fefffffefffffbbg66/ee3g20/bffbffffff36ffffefefefffffff3b",
  "fffbfffffb6eeffffafffbfaefffffffff62fffff6eg17/efffffffeffffbg45/afffbffffffeeffefffbf",
  "fb63bafff6fbfb6eg11/eg10/76fff7f3bf7g13/7fff77ffffff3fbf7g17/effbffeg24/bf7ff7ff7fff7f",
  "bg12/bbfbg11/bg17/7f7ff7ffffffffbbbffffff7fffff77ffbf73g11/bg30/"]

/-- Packed bitset 46 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask46 : Nat := sunMask% [
  "f6f6f6fffffff6f6f4ffffff6ff6ff76f6f566fff477fff5eefefc66f6f476fff567f6fcfffffffffefc66",
  "fef4fff6f46ff6f4effffc67f6f466fef46efff5g12/7ff7f5g12/67f4f527f1f123f0f13ff1f12bfff167",
  "fff5abf8ffeffcfd23fff167f4f527fff123fcffabf8fbfbf2f3affcfbffffff23f0f123f4f12ffff9g15/",
  "4f17ffff1ffffff7ff5f53ff3f13ff1f13ff1f1bffffb3ffff1bff9f9ffffff3ffffffff1f17ff5fd3ff9f",
  "ffff9f3g12/bffff9fff9f1bff1f13ffff1g12/7ff5f533f2f0ffffff67f4ff67f5f423f0f0ffffffa3fff",
  "067fff0abfafa67f4f433fff163f0f0fbfff8ffffff23f8f0fbf0f06ffff1affff823f2f023f0f037fff1g",
  "12/2ff4f0g13/7f4f46ffdf463ffff73f0f16bfff063fff0ebf8f867f5f663fff563f0f063f0f873f9ff67",
  "fcfcfbf0ff6ff0f2effff8e7f4f463f0f063fff1g12/6ffff033f1f1fffffff7f5f53ff1f173f9f1g12/33",
  "fff1bbfff9f7f5f533fff973f1f133fdfffbfbffbbf9f9fbfff17ff5f5bffff933f1f933f1f133fff9g12/",
  "3ff5f1baf3faffffffe6fdffa2f1f8e6f5fcbff1f9aeffffa3fffcaafbf8e6f5fcaafff9f2f1f8a2fff8a2",
  "f9fda2f9f8fff1f9aff1f8aefff8abf9f8a2f1f8g21/5fd77f5f5fffffff7f7ffffffff33f1ff33f1f133f",
  "ff333fff1bff9f977f5f533ffff73f1f1f3f1f1bbf9fdbffffbffffff3ff1f1ffffffb3f1f133f1f133fff",
  "1g12/3ff5f176f4f4ffffff66f6f462f1f1ffffff33f0ff22fff122fff0aafaff6efcff2ffff1eff0f0fff",
  "fff22ffff62f8fffafaff2ff0f0befff823f1ffeaf8f8aefff9g12/2ff4f036f0f0ffffff66f4f422f1f02",
  "2f8f03af0f922fff062fff0aaf8f876f4f622fff162f0f0f7f1f1ffffffaef8f8faf0f06ff4f4aefffa63f",
  "4f066f0f032fff1g12/affff0b3f1f3ffffffe6f4f6f2f1ffa2f1f2ffffffa2fff6affff2aaf8faeefcffa",
  "2fff3eff4f2a2f0f2aaf8feb3f9f3faf0f2aff0f6aefffaabf8faffffffa2fffbg12/bff5f3f6f2f0fffff",
  "ff6f6f4f2f3f0fffffff6f6f5f6fff4f6fff4fffafaf6f6f4f6fff3f2f2f0fafaf0fbfafcf3fbf1fbf3f1f",
  "ff6f4fefff9f3f2f0f2f2f0fffff1g15/6f132f0ffffffffeffcfff3f1fffff0ff32fffffag10/affaff66",
  "f4ff33ffff62f0ff22f0ff23f8ff22fffffbf4ffaff0ffaeffff23f2ff77f5ff22g16/2ff4g146/bff8f8f",
  "fffff6ff4f42ff3f22ff0f03ff0f32ffff3fffffffff8f86ff4f42ffff16ff0f16ff4f42ffffc3ffaf0fff",
  "0f02ff0f1affffaaff0f06ff4ff6ffff5g12/2ffff03ff0f0fffffffff5ffffffffaff8f83ff0f1fffff02",
  "ffff0bffbffffffff2ffff16ff1f02ff4f06ff8fcg11/0g11/92ff4f83ff3f9effff1g12/2ff6f0baf8f8f",
  "ffffff7f5f522f1f422f4f0ffffff2ffff022fff0aaf8f9e6fcf422fff162f4f066f4fc22f8fe23fff0faf",
  "0ff2ff0f8befff82bf0f122f0f866fff5g12/affef9g288/36f3f2ffffff66fdf422fff422f1f03ffff1f2",
  "fff43ffff1eefdfc67f5f466fff562f1f072f1f022f9fcfffffffaf1f16ff1f0aefff8aff9f823f1f8bbff",
  "f9g12/2ff5f132f0f0ffffff66f6ff22f3f2a2f0ffb2f2f5ffffff22fff0aaf8f866fff422fff16ff0f0f2",
  "f8f026f8fc2af8f0faf2f22ff0f0ffffff3ff1f123f1f022fff1g12/6ff4f0bbfefeffffffeffdfcaffdfc",
  "bbfcfcbbffffabfffcabfffeabfcfceffdfcaffffdebfcfcabfcfcaffcfcabfcfcfbfcfcfffcfcffffffef",
  "fcffabfcffabfffdg12/bffdfd7ffdf5g12/7ff9f13ff9f13ff9f33ffff33fffffbff9f97ffdf53ffff37f",
  "fff17ffdf73ff9fdfffffffff9f93ff9f1bffff93ff9f13ffdf33ffff1g12/7ffdf5f7g13/5ffe2f1fffff",
  "ffff6f5ffafffffa2ffffeffdffe6f5ffb3ffffe2f1ffffffffb3f9ffa2f9fffaf5ffbff1ffaeg16/a6g16",
  "/afffff32g10/66fffcaafff862fff832fff9f2fff822fffaaafff8eefffcaafff966fffa22fff82afffc2",
  "2fff8fbfff82ffffaaefff8b3fff9effffc2afff9g12/3ffff977f5f6ffffff77f7fe67f5f467f5f477f5f",
  "5fffffdf7fff4effdfc67f5f467fff5fff5f467f5f4f7g13/5f4fff5f4effffceffdfc67fff467fff5g12/",
  "6ffff4faf0f0fffffff6f4f4f2f1f0f2f8f4f2fff1f2fff0f6fff0faf8f8f6f4fffffffff2f0f0f2f2f2f6",
  "fcfefaf8f8g17/9f7f4fff3f0f0f2fff1g17/032f0f4ffffff66f6f666f5f522f1f032f0f122fff022fff0",
  "aaf8fa66f4f422fff1f6f2f022f8f0f2f8fc23f8f0faf4f07ff1f1aefffa63f4f0ffffff2ffff1g12/6ff4",
  "fff2faf2ffffff66fff4f2f1f022f0f4f2f0f322g10/aafafeffffff33fff1f6f6f4ffffff22fafc33fbf1",
  "faf0f06ff4f4befff823f0f022f0f0bafff9g19/3f0f2fffffff7f4f5f3f1f0f7f0f0f3f0f9f3fff0fffff",
  "0fbf8f8fffcfcf3fff1f3f0f0f3f0f8f3f8fcf3f8f0fff4f5fff4f1fffff8fbf4f0f7fcf4fffff1g18/"]

/-- Packed bitset 47 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask47 : Nat := sunMask% [
  "76f6f4fffffff6f6f4ffffff6ff6ff76f6f566fff477fff5eefefc66f6f466fff567f6f4fffffffffefc66",
  "fef4fff6f46ff6f4effffc67f6f466f6f466fff5g12/7ff7f5g12/67f4f523f1f123f0f13ff1f123fff167",
  "fff5abf8ffeffcfd23fff167f4f523fff123f8fdabf8f9fbf2f3aff8f9ffffff23f0f123f0f12ffff1g15/",
  "4f13ffff1ffffff7ff5f53ff1f13ff1f13ff1f1bffffb3ffff1bff9f9ffffff3ffffffff1f17ff5f53ff9f",
  "ffff9f1g12/bffff9fff1f13ff1f13ffff1g12/7ff5f533f0f0ffffff67f4ff67f5f423f0f0ffffff23fff",
  "023fff0abfafa67f4f423fff163f0f0f3fff0ffffff23f8f0fbf0f02ffff1affff823f0f023f0f033fff1g",
  "12/2ff4f0g13/7f4f46ff5f463ffff73f0f163fff063fff0ebf8f867f5f463fff163f0f063f0f073f9ff67",
  "fcf4fbf0ff6ff0f0effff867f4f463f0f063fff1g12/6ffff033f1f1fffffff7f5f53ff1f133f1f1g12/33",
  "fff1bbfff9f7f5f533fff173f1f133f1fff3fbffbbf9f9fbfff17ff5f5bffff933f1f133f1f133fff1g12/",
  "3ff5f1b2f3faffffffe6f5ffa2f1f8e6f5fcbff1f9aaffffa3fff8aaf9f8e6f5fcaafff9f2f1f8a2fff8a2",
  "f9fda2f9f8fff1f9aff1f8aefff8abf9f8a2f1f8g21/5fd77f5f5fffffff7f7ffffffff33f1ff33f1f133f",
  "ff133fff1bbf9f977f5f533ffff73f1f1f3f1f1bbf9fdbffffbffffff3ff1f1fffffd33f1f133f1f133fff",
  "1g12/3ff5f176f4f4ffffff66f4f422f1f1ffffff33f0ff22fff122fff0aafaff66f4ff2ffff16ff0f0fff",
  "fff22ffff22f8fffaf8ff2ff0f0befff823f1ffaaf8f8aafff9g12/2ff4f032f0f0ffffff66f4f422f1f02",
  "2f0f032f0f122fff022fff0aaf8f866f4f422fff162f0f0f3f1f1ffffffaaf8f8faf0f06ff4f4aefffa23f",
  "0f022f0f032fff1g12/2ffff0b3f1f3ffffffe6f4f6f2f1ffa2f1f2ffffffa2fff2affff2aaf8faeefcffa",
  "2fff3eff0f2a2f0f2aaf8feb3f9f3faf0f2aff0f2aefffaabf8faffffffa2fff3g12/bff5f3f2f2f0fffff",
  "ff6f6f4f2f3f0fffffff6f6f5f6fff4f2fff0fffafaf6f6f4f2fff3f2f2f0f2f2f0fbfafcf3fbf1fbf3f1f",
  "ff6f4fefff9f3f2f0f2f2f0fffff1g15/6f132f0ffffffffeffcfff3f1fffff0ff32fffff2g10/aff8ff66",
  "f4ff23ffff62f0ff22f0ff23f8ff22fffffbf0ff2ff0ffaeffff23f0ff77f5ff22g16/2ff4g146/bff8f8f",
  "fffff6ff4f42ff3f22ff0f03ff0f12ffff1fffffffff8f86ff4f42ffff16ff0f16ff4f42ffffc3ff8f0fff",
  "0f02ff0f1affff82ff0f06ff4ff6ffff5g12/2ffff03ff0f0ffffff7ff5ffffffffaff8f83ff0f1fffff02",
  "ffff0bff9ffffffff2ffff16ff1f02ff0f02ff8fcg11/0g11/92ff0f03ff1f12ffff1g12/2ff4f0baf8f8f",
  "fffff77f5f522f1f022f0f0ffffff2ffff022fff0aaf8f966f4f422fff162f0f066f4f422f8fc23fff0faf",
  "0ff2ff0f0befff823f0f122f0f066fff5g12/affcf9g288/32f3f2ffffff66f5f422fff022f1f03ffff1f2",
  "fff03ffff1eefdfc67f5f466fff562f1f032f1f022f9fcfffffffaf1f12ff1f0aefff8abf9f823f1f0bbff",
  "f9g12/2ff5f132f0f0ffffff66f6ff22f3f222f0ff32f0f1ffffff22fff0aaf8f866fff422fff16ff0f0f2",
  "f0f022f8fc22f8f0faf2f22ff0f0ffffff3ff1f123f1f022fff1g12/2ff4f0bbfefeffffffeffdfcabfdfc",
  "abfcfcbbffffabfffcabfffcabfcfceffdfcaffffdebfcfcabfcfcaffcfcabfcfcfbfcfcfffcfcffffffef",
  "fcffabfcffabfffdg12/bffdfd7ffdf5g12/3ff9f13ff9f13ff9f13ffff33fffffbff9f97ffdf53ffff17f",
  "fff17ffdf53ff9fdfffffffff9f13ff9f1bffff93ff9f13ff9f13ffff1g12/7ffdf5f7g13/5ffa2f1fffff",
  "ffff6f5ffafffffa2ffffeffdffe6f5ffb3ffffe2f1ffffffffb3f9ffa2f9fffaf1ffbff1ffaeg16/a2g16",
  "/afffff32g10/66fffcaafff822fff832fff9f2fff822fffaaafff8eefffcaafff962fffa22fff822fffc2",
  "2fff8fbfff82ffff8aefff833fff9effffc22fff9g12/3ffff977f5f4ffffff67f7f667f5f467f5f477f5f",
  "5fffffdf7fff4effdfc67f5f467fff5f7f5f467f5f4f7g13/5f4fff5f4effffceffdfc67fff467fff5g12/",
  "6ffff4f2f0f0fffffff6f4f4f2f1f0f2f0f0f2fff1f2fff0f2fff0faf8f8f6f4fffffffff2f0f0f2f2f2f6",
  "fcfcfaf8f8g17/9f7f4fff3f0f0f2fff1g17/032f0f0ffffff66f6f666f5f522f1f032f0f122fff022fff0",
  "aaf8f866f4f422fff1f2f0f022f0f0f2f8fc23f8f0faf0f03ff1f1aefffa23f0f0ffffff2ffff1g12/6ff4",
  "fff2f0f0ffffff66fff4f2f1f022f0f0f2f0f122g10/aafafaffffff33fff1f6f4f4ffffff22f8fc33f9f1",
  "faf0f06ff4f4befff823f0f022f0f0bafff9g19/3f0f0fffffff7f4f5f3f1f0f3f0f0f3f0f1f3fff0fffff",
  "0fbf8f8fffcfcf3fff1f3f0f0f3f0f0f3f8fcf3f8f0fff4f5fff0f1fffff8f3f0f0f7f4f4fffff1g18/"]

/-- Packed bitset 48 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask48 : Nat := sunMask% [
  "feg25/effffffffeeg11/eg37/efffffeg14/efffffefffffeg36/7fcf7f7fff7f3f8f5fffbf7g11/dfbg1",
  "7/7fffdfffffffffdfffffcg11/cfffffffff7f8f5fffdf5g21/cf5g12/7ffdffbffbff3ff9f7g12/bg17/",
  "bg17/bff9fffffdg23/9f7bffff73ffff7g12/7ffdf7g157/7fefdeffff7e7fffff7fff7eg10/dg12/efff",
  "ffeffffdg12/effefdfffeffeffeffffffffe7fef5fffff5effff5g17/5fbg15/dfffffbfffffdg17/9fbf",
  "ff9fffffffbfffffbfffdg17/dfffffbfffffdfffffffbfffdfffff9fbfffbg17/bfffffbfffffffefdfff",
  "afbfbfefffdg13/bfffdfafff9g13/afffdfffffffbf9fdfffffffffbfbfff9f9fffffffbf9fdfff9g23/d",
  "fdf7fdfdfffffff7g10/33fbff37ffff7ffffffbfff9g12/b3fffff7fffdg24/3ff9f1ffffffb3f9f13ff9",
  "ff33fff9g12/7ffdf5f6feffffffff66feff62fbfbffffff77fbff6effffaafffbfag28/bbffff7ffffffa",
  "fag14/2ffbfffffbfbag17/3ffffbg147/dffffffffeffcffffffffeffdg32/eg20/dfffffdffffffffeg1",
  "4/cffffffffeg20/dfffffefdfffffffffefff3fbf7fffffff6fff7fefffffefffdg13/6fffff2fffdffff",
  "fffbfbfffffff5fbfbf5fffefdfffffffffaf5g11/5g15/ef5f3fdg11/dfff3fffffffdg32/bffffff3g10",
  "/bbg11/bfdffbffdffffffff33ffff7ffdff77g169/cfbffffff7ffff72ffbf3ffffffbffbfb6g16/bffff",
  "ffafffff6g11/bg14/8f3fffcf3ffffffaff8ff6ffcff6ffff7g12/2ffff7fffcf9fffffffffdg17/bg26/",
  "afffff7g28/dg12/3ffcf93ffbffeffff9g12/3ffff9g15/dfdf3fff7a2fcf1ffffff7fffffaafffbfafff",
  "dfffffff2fffffeg10/bbf9ff6ffff5faf8ffaff8f9ffffff2bfcf12ff8f967fff5g12/affef9g444/77ff",
  "ffb3fbf3f7f9fff7fbf7ffffffbbfffbfbfffbffffffb3ffff7ffffdffffffbff9fd7ffdf5fbfbf3fff9ff",
  "ffffff3ffff1bff9f133fff1g12/7ffdf5fbfeffffffffeffdffeffffffbfcffffffffefffffebfffffbg1",
  "0/efffffebg16/effefffbfcfffffcffffffffeffcg29/dg147/7g13/dfffafbg21/ag17/7fffff3g11/bf",
  "9fffffffffafdfffff9g21/7g34/66fffdffffff66fffd76fffffeffffeefffffefffdffffffefffff7g29",
  "/6g12/7fffdeffffd6g17/7ffffdfffdg14/7fffff7ffdff7g29/eg53/efffff6g24/afefffffffff6fcf7",
  "f3fbf7f2f9fff6fff7fefffffefffffbg31/dfffffcg23/cfffffaf7f3fff7g17/7fffcg20/22fff17ffff",
  "36eg11/afffbffffffa2fffff6g13/dfdfffff7fffcf1fff9f5fffffff3fdf1ffffff2ffff1g19/afefbff",
  "ffffeefffff2fff326fafff6fbfb6eg11/ag11/7fffff7g10/bbffff7ffff7ffffffeffff7g12/affbfbbb",
  "fffbg23/bfffffff7fff5fbfbfffffffff7fbfbg11/9fbfff9fffffffbfffff7fffdfffffffbfbg13/5fff",
  "ff1fffffffbfff9fffff5g24/"]

/-- Packed bitset 49 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask49 : Nat := sunMask% [
  "g37/eg70/efffffeg42/7fefff7fffff3fbg21/bg17/7g19/eg357/7feg19/7eg23/efffffeg20/efffffe",
  "ffeffeffffffffeffef7fffff7fffff7g19/bg21/bg23/bg13/bg81/bfffffbfffffffefffffafffbg19/b",
  "fffffafffbg13/bg11/bfbg17/bfbg15/bg39/7g11/7fffff7g11/bg23/7g43/bfffffbfff3g23/7feffff",
  "ffff7fffff62g10/7ffbffeeffffaafffffag28/bbg13/eg14/effbg26/bg161/effeg44/eg35/eg14/eg4",
  "7/efff3g11/7fffffefffffeg17/7fffffeg11/bfbg17/eg11/eg33/3g17/3g47/3g10/bbg16/bg17/7fff",
  "fff7g315/bg54/eg52/bfffbfffffffbg12/bffffbg19/3fff7abfef3ffffff7fffffbbfffbfbg11/2g16/",
  "bbg31/ef3fffbfbfffff7g12/affefbg588/efffffeffffffffeffffffffefffffeg17/efffffeg20/efff",
  "ffefffffeffffffffeffeg482/7fffff7g89/eg42/7fff7f3fff7f3fffff7fff7fefffffefffffbg67/af7",
  "f3fff7g42/33fffb7fffff6eg11/ag10/e2fffff6g31/bg25/bg19/bfefbffffffeefffffffff327fafff7",
  "fbfb6eg11/eg11/7g22/7ffff7ffffffeffff7g12/effbfbfbg27/bfffffff7fff7fbg13/bfbg11/bg13/b",
  "fffff7g11/bfbg13/7fffff3g11/bg30/"]

/-- Packed bitset 50 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask50 : Nat := sunMask% [
  "g27/eg59/eg69/7fdfff7fffffffdfdg37/7g13/dfffffdg21/7fffffffdg44/bffffffff9g53/bfffffdg",
  "23/bffbg26/dg159/7fefffffff7g11/7g11/dg51/efffffffff7fef7g31/bg21/bfffffdg17/9fbfffbg1",
  "3/bg21/dfffffbfffffdfffffffbfffffffff9g23/bg15/dfffag29/ag17/bg11/bf9g27/bfbfffff9g23/",
  "dg27/7fffff7g11/bfff9g53/5fffffff3fbf3fff9fff3g19/dfff7feffffffff7g17/7g12/afffbfbg29/",
  "bffff7ffffffeg16/3ffbfffffbfbg18/bg164/eg65/dfffffdg23/eg29/dg17/efffbg23/eg23/ag11/bf",
  "bfffffffdfffffffffefdfffffffffeg33/3fdg11/dfff7fffffffdg39/3g10/bbg16/bg12/3g11/7g169/",
  "cffffffff7ffff73g11/bffffbg59/3fffff3ffffffbffaff7ffcg20/bg10/bg102/bffffbbffbg20/bfff",
  "fbg15/dfdf7fff7f7fcg14/bffffbg13/7g16/bff9ff7ffff5fffffffffaf9fffffffffeff3ffdg20/bffe",
  "fbg451/3fff3fff9g14/bbfffbfbfffbfffffff7ffff7g11/bfffff7ffdf5fffffbg12/3ffff3bff9f1f3g",
  "23/bg13/dg11/cg15/bfffffbg17/bg31/eg11/eg29/dg227/9g75/7g11/7fffff6g11/efffffeg59/7g52",
  "/7fffff7ffdg135/7fffff7fbfff7g17/bg61/efffffafff3g46/7g120/bfefbg17/337fafff6fffbg13/e",
  "g11/7fffff7g16/7ffff7g31/bg35/7fffffbg27/dg19/7g11/bfbg13/5fffff5g17/5g24/"]

/-- Packed bitset 51 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask51 : Nat := sunMask% [
  "f7g11/7feg11/eg21/eg11/6fffff7g17/6feg21/7g47/7fdf7f7fdf5fffffdfffff7g29/5f7fffffffffd",
  "f7fdfffffdfffffff7g17/7fffdfdg24/7g23/7g17/bg32/dg11/9g23/bffbff9g29/efcfffffff7fdfff7",
  "fdf4f7fff7g23/efffffff7fff5g11/dfffffffffcfdfffff4fffff5fffffffffefefffff5f7g21/eg13/7",
  "fffffffdf5g11/3fffffffbfffffbfffbg11/5f7fffffffdfdf3fdfff7fdfdg19/7fff7g29/bfbfbg13/dg",
  "11/dg13/bfffbfbfffbg11/9fbg17/bfbf9fffffbfffffdfffffffbfbfffffbf9fbg21/bfffbfffffffff7",
  "fdfffag29/ag11/efffff2g11/3fdfff2fdg21/bfbfffffdg51/7fffff3g11/bfff9g25/bf9f9g11/bg11/",
  "5fffffff3fbf3fff9fff3g22/77feffffffff7ffffff2fffbffffff73g11/afffag31/3ffff73fbfffefff",
  "f7g11/33fbfffffafbfeg25/dg15/efdfffffeg33/eg23/efdg11/eg17/cfffeg37/cf6fffdg25/efffffe",
  "g11/7g15/dfffffdf7fffffffffef7fffffffffefeg35/8fffffffffefffbg23/efffcfffffbg11/bfafff",
  "ffffff9fbfffffbfbf9fffffdfffefdfffffffffefeg27/efb33f9g11/dfff7fdfffffbg39/bg10/b3fdg1",
  "4/bffbfffffffff3fbfffffffff7g169/efcffffff7ffcf4g12/3ffff3g29/9fffffffffdfdfffffdg11/0",
  "fffff3ffffffbffaf27ffcg25/bbff9f8fffffffffdg14/bffffbg29/9g11/9g30/bffffabffbg25/bg433",
  "/7g11/7fdfff7fffff7g23/eg17/7fffffffdfff7fdg35/dg26/77fdffffffff77fffff3fff3bffbfff3g1",
  "0/bbfffbfbfffbfffffff7fff3g12/b7ffff3ffbf3fffffbg12/3ffff37ffdf7f3g22/bbfffefffffffffd",
  "fcfffdffbbfefcg35/dfbffffbffdfdg17/cfffefdfffffffffeffbfffffbbg25/dfdg15/dfffffbf5ffff",
  "f3g29/3fffffffffdg23/bg13/3fffdg27/7g17/6fdg21/eg17/7g17/7fdg39/6g23/7g23/7fffff7g11/e",
  "fffffeg11/eg23/6g23/7g11/eg35/7fffff7fdf5f7fff4f7fff7g17/efffffff7g13/dg19/cg23/5f7g41",
  "/7fffffffafff3fffbg13/bfffbg31/bfafbg19/7fefffffafbf3g21/b7ffcfcg15/df57ffff4g17/cffff",
  "feg11/7g17/dfffef6fffff4fffff5g11/6g31/bfafeffffff77fffefffffb37fff6f3fffbg13/afffefff",
  "ffff7fff7f6g11/7ffff33fff3g18/33fafaffffffbag23/3g17/bfffdf7fff5f3g15/dfbg15/df3fffffb",
  "fbfdf3fffffffbfffffff5fffff5g11/7fffff5g24/"]

/-- Packed bitset 52 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask52 : Nat := sunMask% [
  "g15/eg11/eg33/6g23/efeg69/7fdf7f7fdf5fffffdfffff7g29/5f7g13/dfffffdg25/7g72/bg68/bffbg",
  "32/efefffffff7fdfff7fdg31/efffffff7g25/cfdfffffcfffffdfffffffffefffffffdf7g21/eg13/7ff",
  "fffffdf5g11/bfffffffbfffffbfffbg11/5g13/bfdfffffdg21/7g33/bfbg27/dg19/bfffbg11/dfbg21/",
  "dfffffbfffffdfffffffbfffffffbf9fbg21/bg13/7fdfffeg29/ag17/2g11/bfdfffeg23/bfbfffffdg51",
  "/7fffff7g11/bfff9g53/dfffffff3fbf3fff9fff3g25/effffffff7g17/7g12/afffag31/bffff7g11/7g",
  "14/bfffffafbg27/dg15/efffffffeg33/eg23/efdg29/cg41/cfeg29/efffffeg33/dg23/efeg35/eg13/",
  "bg23/eg23/ag11/bfffffffffdfffffffffefdfffffffffefeg31/bfdg11/dfff7fdg45/bg10/bbfdg14/b",
  "ffbfffffffff3fbfffffffff7g169/efeffffff7ffff6g12/3ffff3g59/2fffff3ffffffbffaff7ffcg31/",
  "ag29/bg72/bffffabffbg25/bg595/3ffffbffbfff7g10/bbfffffbg11/7g16/bfffff7g23/3ffffffffdf",
  "ff3g23/bg13/dfcfffdfffbfefcg35/dfbg27/cfffefdfffffffffeg345/7g17/efffffeg59/7g55/dg141",
  "/7fffffffafff7fffbg13/bfffbg33/eg23/efffffafbf3g21/bfffffeg18/7ffffeg17/efffffeg11/7g2",
  "3/7fffff6g17/6g31/bfefeffffff77fffefffffb37fffef7fffbg13/afffefffffff7fff7f6g16/7ffff7",
  "g19/3fafaffffffbbg23/bg17/bfffdf7fffdg17/dg17/df7g11/bg15/dfffffdg17/dg24/"]

/-- Packed bitset 53 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask53 : Nat := sunMask% [
  "g15/eg11/eg57/eg75/7f7g15/7g29/7g13/7g15/7g17/7g141/bfffffbg29/efefffffff7fffff7g33/eg",
  "41/eg47/eg13/7g21/bfffffffbfffffbfffbg11/7g13/bg63/bfbfbg39/bfffffbfffbg11/bg29/bg13/b",
  "fffffffffbfbg21/bfffbfffffffff7fffffeg29/ag29/3fffffeg23/bfbg57/7g17/bfffbg25/bfbg33/3",
  "fbf3fffffff3g25/effffffff7g17/7g16/ag36/7g11/7g14/bfffffafbg51/eg57/eg31/efffeg37/efeg",
  "29/efffffeg45/eg11/efeg49/bg59/bg64/bffbg15/7g58/b3g16/bffbfffffffff3g11/7g171/effffff",
  "7ffff6g12/bffffbg59/2g12/bffffa7g28/bbffbfag29/bg72/bffffabffbg25/bg603/bg14/bbfffffbg",
  "28/b7ffff7g23/3fffff7ffffff7g23/bg15/efffffffffefeg65/eg15/efffffffffbg57/3g29/3g33/bg",
  "13/3g199/7g23/eg35/eg23/7g47/7fffff7g33/eg41/eg75/bfffffffbg13/bfffbg55/7fffffffbfbf3g",
  "21/bg47/efffffeg41/eg17/eg33/efeffffff77fffefffffbf7fffefffffbg17/eg25/7ffff7ffff7g18/",
  "33fffaffffffbag23/bg17/bfffff7g47/bfbfff3g64/"]

/-- Packed bitset 54 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask54 : Nat := sunMask% [
  "dedfcdd55f5564df45g12/46ff45445fc7445f45ffffffccdffd5fff4555df55ffffff555f5f445f45ffff",
  "fffcdfcd445f65445f65ccdfcd45ff65ffffff645fc5cf5f451ffc4f444f4f111d1ff2aeff020d0f000f0f",
  "f00fef4f0c0g13/6ffe2f000c0fffffff000c8f888ccfffffff888c8ff00e0f208c0f008f2f0fff2ffffff",
  "ff11c0f0f1c4fffffff08ff250808013a2af30f0f01080801888f814809f1fffffffd5ff508fc01080f81f",
  "fffff08080d591d5d0fa801088801f80a01080cf1088e090b0f29ffffff2828515f1d51103cf1888ff9080",
  "801223aff20081144ff4d00ff85511911ffffff4ffff504f801g12/08a80f00084d911bf1008801000a010",
  "0080f008e11010ff1ffffffa0190f8f9c89ba3efb888f01f40a01ffffff800a01800a01800fa1c00a01fff",
  "fffcc4ef580fa81900a01g12/840a45911b19a88a0f840f01840a21808a81810f21ffffffa00f01ff5e0f5",
  "45f6f323f273018433a3af3101801ffffff901faf1ff801ffffff5cfef510f801f05f41fffffff8989f999",
  "acd31180b189c01101f071f380112daf1999fa9ffffff7018013f1c01f8fcebf88febfa88c9faaafbfcccc",
  "dfffffff8cfcdf888c9fffffffccefdfff8fdf8c8cdfffffff888cdf898cff989c9ff88c9f88ac9f88cfdf",
  "99bdfff8ff9g14/9dd9g144/54dc45800f032c0811222ef3500801000801222fa3008c01g12/8ff88900f8",
  "01ffffff00480ff139550f8a01ffffff222ba3402801008a01811f29ffffff22ff231f1c01g144/1f1c510",
  "f4f110f88112f2affff2bf3g24/cf4eff8ffc99ff2e33ffffffff081d0f39551f19110ff8110f2a110f0c5",
  "1af8a1f7f6f77ffffff2f08110f1d11fffffff04f9d232a2f222aff22080d444c4d000fcd20080dffffff4",
  "c4efd00fc0d266aag19/01080dff8c8d000a0d223a2f119b1d010f2dffffff28181f4f5cfd11fccf19ff01",
  "9dfe8933faf3ffffff19f88111ff9111f801fffffffffefd11f80f11f901ffffff13f80f11f84599f88911",
  "f8f9ffffff11f8f111fa0155ff75ffffff71f8819ffc015f5dfd0c1f190c5b09fefbfbfc190f1d1f1b0c5f",
  "890f192fffffff4c5fff0cf9490c1909ffffff0c1f0d0c194f8c99890c990f0d1f09ffffff4c9b0b0f1f29",
  "ffffff2c19092f1df9fabeebfaafabfaefabfaaafbfafeabfaaaabfeefeg14/eeefffafaabffaaabffffff",
  "faaaaffaaaeffaaaabfaafabfaaafbfaaabbfefeeffbafaffffffffaaaabffbfaf101e41004f0110081122",
  "2af3000e01600809ffffff280801g12/44ff4500080g13/0008f50f08218888a9000e05c88889118a010f0",
  "f21ffffff6809012f3e23989cdb200ff1fd9999232af7080811666e77000f91g12/cfcefda2fe3f4c0811f",
  "fffff0f081f0008f5ffffff008811108a1100081100fa11414f31ffffff322a330f5c11f01f4ff04f0ff8c",
  "f0ff2effff08f0ff88f8ff41f8fff0f0ffffffffe6ffff0ff0ff00f0ffffffff0ff0ff00ffff01f0ff0cf0",
  "ff00f0ff00f0ff08f0ff99feffffffff00f0fff5f4ff45ff5fcef45f44f45f66ff7ff4fc5f44f45fc4fc7f",
  "44f45fffffffd5ff5f4ff45f66f67fffffff55fdff44f45f57f65fccf45ffcfcdfccf45fccf45ff4f65fff",
  "ffff4cf45ff5f45fffffffa8f89888f89ffffff88ff89888ff9f88f9d889f89ffffffcfcffdccffef88cf8",
  "9ffffffa88f8df88fcd888f89888f89ffffff888f8f889f89898fb9ffffffa8af898f9f89b33e63222f232",
  "22a23222af3622a2baaaaabaaafeb2a2a23ffffffeeeeff2afa23333b73ffffff222f2fffffff232a2326a",
  "a276f6f67a22a2333bb33232fa3ffffff222a2f2f3e23981cc1890fc1880881aa2af398f881c80881880fc",
  "1880981fffffffc4ef58ffa81c80881ffffff8808fd8908c5f828f998f881881a81880889888a8f8f0fa1f",
  "fffffa80a8f8f3c81755d55315f11fffffff37bf371591f3ff919315f91315911fffffffddff5ffffff315",
  "911ffffff337b7f3159ffffffff31f911357b11315913f1db53315f39ffffff3b7b33ff5d55101c41666fe",
  "7000801222affffffff644c45119f91800801ffffffccfefd11f91f000a01ffffff08280d0f28452008010",
  "08801080a01ffffff22aa23450f21g162/101cff002f95200a87333bf70f0885028885000f8510f8c5ffff",
  "ffcccefdf8fc9d000885g12/0028c50f0f85008c85444ec5444dc5028f85012fa5ffffff222aa76f5c8ff2",
  "3efbf01f01f00801faaff3f00801f0f805f40f81f00f01fffffffc5ef5fffffff119f9fffffff008fdf808",
  "45f20a0g14/9888ff9aa89f10f31fffffff02801ff1d11105ecf00ff83g12/11ff11004e81004f81g12/4c",
  "4ffd01faf1044af3ffffff004a0d444fc5004a0940ca05004f01f04a0f11ff31234f21ffffffe8da9dffff",
  "fff37e63130f8f232a2f63aaf3030a0ff30809032f89130801ffffff4ffff503f8010f8801ffffff43080d",
  "03084d13080547cc45232a01131919038b0f031f21ffffff2ff801ffffff1f1f51111f15113911333bf311",
  "f9117f7f7711ff91111911g12/11fd31555d5dffffff131f1d111d5d111911f19911df9b99111d19f19b11",
  "111f31fffffff919111ffd11"]

/-- Packed bitset 55 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask55 : Nat := sunMask% [
  "dcdfcd555f55445f45g12/44ff45445fc5445f45ffffffccdffd4fff45555f55ffffff555f5d445f45ffff",
  "fffcdfcd445f45445f45ccdfcd45ff65ffffff645f454f5f451ffc4f444f4f111d1ff22eff000c0f000f0f",
  "f00f8f0f0c0g13/2ffe2f000c0fffffff000c0f888ccfffffff888c8ff00e0f000c0f008e0f0fff2ffffff",
  "ff00c0f0f1c0fffffff08ff010808012a2af30f0f01080801080f810808f1fffffffd5ff508f801080f01f",
  "fffff08080d1919550f0801088801f80a010808f1088a01090f21ffffff2808011f1d11101cf1888ff9000",
  "801222aff00080144ff4500ff81111911ffffff4ffef500f801g12/00080d0008451119f1008801000a010",
  "0080f008a01010ff1ffffff20080f8f9c89b23ef3800f01f00a01ffffff800a01800a01800f81800a01fff",
  "fffcc4ef580fa01800a01g12/800a45911b11808a0f800f01800a01808a01810f21ffffffa00f01ff1e0f5",
  "45f4f323f23101801323af3101801ffffff101f8f1ff801ffffff5cfef510f801f01f01fffffff8988d989",
  "8cd101801109801101f011f1801109af1999fa9ffffff3018011f1c01f8fcc9f88fc9f888c9faaafbfcccc",
  "dfffffff88fc9f888c9fffffffccefdfff8f9f888c9fffffff888cdf888cdf888c9ff88c9f88ac9f888f9f",
  "99bdfff8fe9g14/9dd9g144/545c45000f01000801222af3000801000801222fa3000801g12/8ff88900f8",
  "01ffffff00080df119550f0801ffffff222a23000801008a01010f21ffffff22ff230f1c01g144/1f1c510",
  "f0f110f08112f2affff2af3g24/4f4eff8ff899ff2a33ffffffff081d0f08551f19110ff8110f0a110f081",
  "10f8a1f6f6f77ffffff2f08110f1c11fffffff00f0d222a2f222aff00080d444c4d000f8d00080dffffff4",
  "c4efd00f80d222a2g19/00080dff880d000a0d222a2f119b1d010f2dffffff20080d4f5cfd11fc4f11ff01",
  "99f88933faf3ffffff11f80111ff8111f801ffffffddfefd11f80f11f801ffffff11f80d11f84599f88911",
  "f8f1ffffff11f8f111fa0155ff65ffffff31f8011ffc015f5dfd0c1f090c1909fefbfbfc190f1d1f190c1f",
  "890f190fffffff4c5ffd0cf9090c1909ffffff0c1f0d0c194d8c99890c990f0c1b09ffffff0c9b090d1f29",
  "ffffff2c19090f1df9fabeebfaafabfaafabfaaafbfafaabfaaaabfeefeg14/eeefffafaabffaaabffffff",
  "faaaaffaaaeffaaaabfaafabfaaafbfaaaabfeeeeffbafabfffffffaaaabffbeab101c41000f0100080122",
  "2af3000801000801ffffff000801g12/44ff4500080g13/0008f50f0801888889000a01888889008a010f0",
  "f21ffffff2008012f3e23989cd9000ff1f99999222af3000811666e77000f91g12/cfcefd22fa3f000811f",
  "fffff0f081d0008f5ffffff008811000a1100081100fa11010f31ffffff222a330f1c11f01f4ff00f0ff00",
  "f0ff22ffff00f0ff88f8ff00f8fff0f0ffffffffe6ffff0ff0ff00f0ffffffff0ff0ff00ffff00f0ff08f0",
  "ff00f0ff00f0ff08f0ff98faffffffff00f0fff5f4ff45ff5f44f45f44f45f66ff7ff4f45f44f45f44fc5f",
  "44f45fffffffc4ff5f4ff45f66f67fffffff55f5df44f45f44f45f4cf45ffcfcdf44f45f4cf45ff4f65fff",
  "ffff44f45ff5f45fffffff88f89888f89ffffff88ff89888ff9f88f89888f89ffffffcfcffdccffcd888f8",
  "9ffffff888f8df88fcd888f89888f89ffffff888f8f888f89898fa9ffffffa88f898f9f89323e63222f232",
  "22a23222af3222a23aaaaabaaafab222a23ffffffeeeeff22fa23333b33ffffff222f2fffffff222a2322a",
  "a236f6e67222a2333bb33232f23ffffff222a2f2f3e23981cc1880f81880881aa2af388f881880881880f8",
  "1880881fffffffc4ef58ff881880881ffffff8808fd8808c5f808f188f881880a81880881888a8f8f0fa1f",
  "fffffa8088f8f1c81755d55315f11ffffff337bf331591f3ff911315f91315911ffffff7d5ff5ffffff315",
  "911ffffff337b3f3159ffffffff31d911315b11315911f1db11315f31ffffff337b337f5d55101c41666f6",
  "7000801222affffffff444c45111f91000801ffffffccfefd11f91f000801ffffff00080d0f08450008010",
  "08801000a01ffffff22aa23010f21g162/101cff000f85000885333bf70f0885000885000f8500f885ffff",
  "ffcccefdf8f88d000885g12/0008c50f0f85008885444ec5444cc5008f85010fa5ffffff222aa70f1c8ff2",
  "3ef3f00f01f00801f22ff3f00801f0f801f00f81f00f01fffffffc4ef5fffffff119f1fffffff008fdf008",
  "45f0080g14/8888ff88a89f10f21fffffff00801ff1d11105e4f00ff01g12/11fb11004a01004f81g12/4c",
  "4ef500faf1004af1ffffff004a0d444e45004a0100ca01004f01f04a0f11db11014f21ffffffa8ca89ffff",
  "fff33e63030f0f232a2f232af303080ff30801030f81030801ffffff4ffef503f8010f0801ffffff03080d",
  "03084503080147cc45030a01131911038a0f030f21ffffff2ff801ffffff1f1d51111f11111911333bf311",
  "f911777f7711ff91111911g12/11f911555d55ffffff111f1d111955111911f199119f9b99111911f19b11",
  "111f31fffffff119111ffd11"]

/-- Packed bitset 56 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask56 : Nat := sunMask% [
  "dedfcd555f5564df45g12/46ff45445fc7445f45ffffffccdffd5fff4555df55ffffff555f5f445f45ffff",
  "fffcdfcd445f65445f65ccdfcd45ff65ffffff645fc54f5f451ffc4f444f4f111d1ff2aeff020d0f000f0f",
  "f00fef4f0c0g13/6ffe2f000c0fffffff000c8f888ccfffffff888c8ff00e0f208c0f008f2f0fff2ffffff",
  "ff11c0f0f1c4fffffff08ff250808013a2af30f0f01080801088f814809f1fffffffd5ff508fc01080f81f",
  "fffff08080d591d5d0fa801088801f80a01080cf1088e090b0f29ffffff2828515f1d51103cf1888ff9000",
  "801223aff20081144ff4d00ff85511911ffffff4ffff504f801g12/08a80f00084d111bf1008801000a010",
  "0080f008e11010ff1ffffff20190f8f9c89b23efb808f01f40a01ffffff800a01800a01800fa1c00a01fff",
  "fffcc4ef580fa81900a01g12/840a45911b19a88a0f840f01840a21808a81810f21ffffffa00f01ff5e0f5",
  "45f6f323f273018433a3af3101801ffffff101faf1ff801ffffff5cfef510f801f05f41fffffff8989f999",
  "acd31180b189c01101f071f380112daf1999fa9ffffff7018013f1c01f8fcebf88febfa88c9faaafbfcccc",
  "dfffffff8cfcdf888c9fffffffccefdfff8fdf8c8cdfffffff888cdf898cff989c9ff88c9f88ac9f88cfdf",
  "99bdfff8ff9g14/9dd9g144/54dc45000f032c0811222ef3500801000801222fa3008c01g12/8ff88900f8",
  "01ffffff00480ff139550f8a01ffffff222ba3402801008a01011f29ffffff22ff231f1c01g144/1f1c510",
  "f4f110f88112f2affff2bf3g24/4f4eff8ffc99ff2e33ffffffff081d0f39551f19110ff8110f2a110f0c5",
  "12f8a1f7f6f77ffffff2f08110f1d11fffffff04f9d232a2f222aff22080d444c4d000fcd20080dffffff4",
  "c4efd00fc0d266aag19/01080dff8c8d000a0d223a2f119b1d010f2dffffff28181f4f5cfd11fccf11ff01",
  "9dfe8933faf3ffffff19f88111ff9111f801fffffffffefd11f80f11f901ffffff13f80f11f84599f88911",
  "f8f9ffffff11f8f111fa0155ff75ffffff71f8811ffc015f5dfd0c1f190c5b09fefbfbfc190f1d1f1b0c5f",
  "890f192fffffff4c5fff0cf9490c1909ffffff0c1f0d0c194f8c99890c990f0d1f09ffffff4c9b0b0f1f29",
  "ffffff2c19092f1df9fabeebfaafabfaefabfaaafbfafeabfaaaabfeefeg14/eeefffafaabffaaabffffff",
  "faaaaffaaaeffaaaabfaafabfaaafbfaaabbfefeeffbafaffffffffaaaabffbfaf101e41004f0110081122",
  "2af3000e01600809ffffff280801g12/44ff4500080g13/0008f50f08218888a9000e05c88889118a010f0",
  "f21ffffff6809012f3e23989cdb200ff1fd9999232af7080811666e77000f91g12/cfcefd22fe3f4c0811f",
  "fffff0f081f0008f5ffffff008811108a1100081100fa11414f31ffffff322a330f5c11f01f4ff04f0ff8c",
  "f0ff2effff08f0ff88f8ff41f8fff0f0ffffffffe6ffff0ff0ff00f0ffffffff0ff0ff00ffff01f0ff0cf0",
  "ff00f0ff00f0ff08f0ff99feffffffff00f0fff5f4ff45ff5f4ef45f44f45f66ff7ff4fc5f44f45fc4fc7f",
  "44f45fffffffd5ff5f4ff45f66f67fffffff55fdff44f45f57f65fccf45ffcfcdfccf45fccf45ff4f65fff",
  "ffff4cf45ff5f45fffffffa8f89888f89ffffff88ff89888ff9f88f9d889f89ffffffcfcffdccffef88cf8",
  "9ffffffa88f8df88fcd888f89888f89ffffff888f8f889f89898fb9ffffffa8af898f9f89333e63222f232",
  "22a23222af3622a2baaaaabaaafeb2a2a23ffffffeeeeff2afa23333b73ffffff222f2fffffff232a2326a",
  "a276f6f67222a2333bb33232fa3ffffff222a2f2f3e23981cc1890fc1880881aa2af398f881c80881880fc",
  "1880981fffffffc4ef58ffa81c80881ffffff8808fd8908c5f828f998f881881a81880889888a8f8f0fa1f",
  "fffffa80a8f8f3c81755d55315f11ffffff737bf371591f3ff919315f91315911fffffffddff5ffffff315",
  "911ffffff337b7f3159ffffffff31f911357b11315913f1db53315f39ffffff3b7b337f5d55101c41666fe",
  "7000801222affffffff644c45119f91000801ffffffccfefd11f91f000a01ffffff08280d0f28452008010",
  "08801080a01ffffff22aa23450f21g162/101cff002f95200a87333bf70f0885028885000f8510f8c5ffff",
  "ffcccefdf8fc9d000885g12/0028c50f0f85008c85444ec5444dc5028f85012fa5ffffff222aa76f5c8ff2",
  "3efbf01f01f00801faaff3f00801f0f805f40f81f00f01fffffffc5ef5fffffff119f9fffffff008fdf808",
  "45f20a0g14/9888ff9aa89f10f31fffffff02801ff1d11105ecf00ff83g12/11ff11004e81004f81g12/4c",
  "4ffd01faf1044af3ffffff004a0d444fc5004a0940ca05004f01f04a0f11ff31234f21ffffffe8da9dffff",
  "fff37e63130f8f232a2f63aaf3030a0ff30809032f89130801ffffff4ffff503f8010f8801ffffff43080d",
  "03084d13080547cc45232a01131919038b0f031f21ffffff2ff801ffffff1f1f51111f15113911333bf311",
  "f9117f7f7711ff91111911g12/11fd31555d5dffffff131f1d111d5d111911f19911df9b99111d19f19b11",
  "111f31fffffff919111ffd11"]

/-- Packed bitset 57 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask57 : Nat := sunMask% [
  "dfdfffdd5ffffffff5g25/dg20/5fdfdfdffffffffd5f5fff7ff7g13/d5ff5dddffddddfddg13/ddfd7fff",
  "fffbfffffdfdfdfdg13/bdffffbg12/dg18/bf9fbg29/9dbffddffff99fffbbffbg14/ddddg25/3ffbf7ff",
  "ffffbfbfbfffffffff39f7g16/1f1f1f9fffffffff7f7fff7f7f5ffddfffffffff5b17ff1ff7bfbfbg19/5",
  "ffdd7g150/dddffdfffffdg13/7ff7ffffffff5fffdg20/df7g15/7f7fdddffdfdff7fd5ff7dffffffdfdf",
  "fdg13/d5g26/77ffff79dbg20/dg13/bff3fff5f5fffffffff9f9g13/79df15ffffffdfbffdfbdffdg13/d",
  "7fd53ffff7f9fdffffbg34/9f9g24/dfffffffffbfdffffbffffffddffb9dffffbddfffffdf9bg177/d7g2",
  "3/7g31/ddg17/dfffffffdfffdffffffff7g34/dfffdg147/1f5f5f5f5dfffffdg46/9fff3f3fffffffff3",
  "b7dff7b7f5f5fdf7fff1d1f7b1d7f3fffbf9f9g15/7f7f3fffbg11/ddg49/dffdg25/dfddfdffffffdddfd",
  "dffffffdddfddg13/dfddffffdff39g10/dfffffbg11/3ffbb7g25/9ff1fffff1g11/1ffffb7fddfddf75g",
  "11/3fbf799ffdg14/dfdf7fffdd7g12/dffffdfffbfffdfbbfbfffbg10/bg15/dfbff9fffbffffffffdffb",
  "dffffffddfffdfdfbbfbfffbfffffffddfbg15/dfffdbg12/bbg23/bbbg26/bfbg16/bffffffbfffffffff",
  "bbfbffbfbffffbbg32/1f9ffff75fffdfffffbffbff9g18/939g15/dffff1f1g33/11ffffd99bfff9dbg15",
  "/d5dff7g22/dbffff79dfbfff7fff7g61/5fff5fffffff1fffdf9fffdg17/7dffff7g295/b9fddg13/dff9",
  "dg13/9fffdg13/dffffffdfdffffffffd9ffdfffffffddffdf9bg10/dfffff99f9dg13/dffddffff9g145/",
  "d93fffd97fffdfffffbffbff9dfbbfff3bbffffffff9fbg17/bbfdf3fbffffffffdbfffff7bfffd7ffff9f",
  "bff99fbbff93bff99bbg15/d7fff9ffffffddddf7f5f5g14/dfd9g14/17dg20/bf5f1g11/7g19/757f5779",
  "fff7f9dfdg15/7f7ffffdd7fdffdff7g23/7ff77fffffffffdf7g22/7g10/b9dfffbfffffffff5f915g15/",
  "bbg169/9b5dff5g11/3ffbf79ff9fdbffbbffffffff9fbf5g13/9ffffff5f9g19/5fdfddfffffffd5fd577",
  "7ff7fbdf9dg14/7ff7ffff9ffbffffffff5dfffff7fffffffdffddf7ff37fffffff3fff7g43/7g17/9ffff",
  "f9ff9dg22/9g293/5ff1ffddfffffffffbf7fdfffdfffff7g25/9fd3fffff5g17/7ff5ffdffdf9d5fffb9d",
  "f9fffdf9fb9g14/dfd55ffffff"]

/-- Packed bitset 58 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask58 : Nat := sunMask% [
  "fffffffdfffffffff5g25/dg35/dff7ffffff7g13/dfff5ddfffdg22/d7g32/bdffffbg12/dg20/dg31/9f",
  "bffddffffdg24/dddg302/dfffdfffffdg16/7ffffffffdfffdg20/dg17/7ffffddffdffff7fddff7g27/d",
  "g33/bdbg20/dg48/7dfff5ffffffdfbffdg23/5bffffffdfdffffbg36/9g24/dg24/dfff9dfffffddfffff",
  "dg312/dfffdg147/5fff7fff5g57/7f3fffffffff7b7fff7fffff5fffffff3f1f7b1g27/7f7g18/dg80/dd",
  "fdffffffdddffdg48/dg20/bb7g34/1g11/3ffffffffdfdff7dg15/7g21/df7g31/dffffbg35/dg12/dfff",
  "dfffffffdfffdfdg39/dbg38/bbg28/bg16/bg17/bg11/bbg34/9fffff7fffdfffffbfffff9g19/7g16/df",
  "fff1f1g33/15g30/5dg26/bffff7bdfbg81/5g27/7dg301/bfddg13/dffdg14/dfffdg13/dffffffdfdfff",
  "fffffd9g10/ddffdffbg10/dg26/ddffffbg157/dg11/dffffffffbg11/bg17/bffdg35/dffbfffffbg26/",
  "dfffffffdddfffffdg32/57g21/bg15/7g19/757f577ffff7g22/7fffffdffdg45/7g35/dg13/5f9f5g188",
  "/ddff7g11/3fffff9ff9ffbfffbg33/7fdg21/dffdffffffff5fdd777g31/bg11/dg23/37g11/7g61/dg32",
  "/9g433/"]

/-- Packed bitset 59 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask59 : Nat := sunMask% [
  "ffdffffd7ffffffff5g25/dg22/dfdfdg15/7ff7g18/dfdffddddfddg17/7g32/bdffffbg33/9fbg29/9db",
  "g13/bfffbg14/ddddg306/dfffffdg13/7g11/dfffdg20/df7g15/7ffffddffdffff7g13/dfdffdg14/5g2",
  "7/7ffff7bdbg20/dg13/bffffffdfdg25/7fff95ffffffdfbffdfbdffdg13/dffd53ffff7fffdffffbg34/",
  "9fbg24/dfffffffffbffffffbfffffffdfff9dg12/df9bg178/7g23/7g258/5fff7fff5ffffffdg50/7f3g",
  "10/bffff7bffff5fff7fff1dffffff7f7fffbfdf9g17/7g18/dg80/ddfdg19/ddffdg13/dfdfffffdfff9g",
  "10/dfffffbg14/bf7g34/1g11/bffffbfffdfdff7g14/bf799g17/dfdf7fffdd7g12/dg12/dg35/dffff9g",
  "24/dfffdg18/ddg17/dfffdbg12/bbg24/bg27/bfbg16/bffffffbg10/bg11/bbg34/9fffff7fffdfffffb",
  "fffff9g18/d7g16/dffff1f1g39/df9bfffddbg15/d5dff7g23/bffff79dg89/bg22/dffff7g295/bbfddg",
  "13/dff9g14/9fffdg13/dffffffdfdfffffffffbg10/ddffdffbg16/99f9dg13/dffddffff9g157/dg11/d",
  "g41/dg47/dg220/7g51/9f5g15/bg171/b7dff7g11/3fffff9ff9g40/5f9g21/dg15/7f7fffffdfdg23/9f",
  "fbffffffffdffffff7fffffffdfffffffff7g11/7g67/bffbg23/9g293/5ff5ffddg23/7g25/9fdg27/dff",
  "fffff9d5g11/df9fb9g14/dfd55ffffff"]

/-- Packed bitset 60 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask60 : Nat := sunMask% [
  "ffffffff7g55/7g21/7ff7g47/7g32/bfffffbg35/bg29/bg10/bfffffbffbg69/7ff7g16/7f7f7g19/7f7",
  "g22/7g24/7ffff7g175/7g11/7g26/7g15/7f7g73/7ffff7bg36/bg34/7ffff7g13/bg21/73ffff7fbg41/",
  "bg43/bg27/bbg178/7g23/7g266/7g57/3f3g21/7g23/bfbg17/7g152/bg16/bg11/3ffbf7g34/3g11/bg2",
  "6/3fbf7bbg21/7fffff7g295/77fffffffffbffbg22/3g21/3f3g42/bg50/bffff7bffffff7fff7g65/7ff",
  "fffff3g33/7g331/bg36/bg17/bg16/bbfbg23/bg153/7g34/bg24/7g23/7g22/bg18/7g160/7g23/7g38/",
  "7g11/bffffbg11/bg17/bbg170/bffff7g11/3ffbffbffbg15/bg17/bg28/7g17/77g24/7g10/bffffffff",
  "7g20/7fff7fffffff7fff7g61/bfffffbffbg317/7ff7g13/bf7g37/bff7fffff7g17/7g10/bf7fffffffb",
  "fffffbfbbg17/77ffffff"]

/-- Packed bitset 61 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask61 : Nat := sunMask% [
  "fffffffdg35/dg20/5fdfffdffffffffdff5ffffff7g19/dfffdg22/d7g33/dg17/dg64/dg23/dddg51/7d",
  "g18/5f5f5g11/7fffffffff5ffdg16/5g27/5ffddg179/7ffffffff5fffdg20/dg21/dddffdg66/7fffffd",
  "g22/dg16/7fff5g29/dg14/dg20/7fdf7ffff7fdfdg39/dfdg24/dg24/dfffdg13/dg181/7g56/dg25/dg4",
  "7/dfffdg213/7g11/7g11/7g17/7g23/7g20/dg49/dg28/dfddfdg39/dfffffdg72/5g11/5fffffffddfdg",
  "19/7g21/dg33/dg40/dg12/dfffdffffffddfffdg41/dg158/7g35/7g21/5f5g40/ddg24/dg31/7ddg75/5",
  "fffffff5fffdg24/dffff7g298/ddg13/dffddg13/dfffdg13/dffffffdfdffffffffddg28/dg203/dg17/",
  "dg35/dg12/7g16/d7g23/7g12/ddfffffdg32/57dg36/7g30/7g20/7f7ffffdd7fdffdff7g26/7g10/df7g",
  "22/7g11/ddg15/df5g189/dff7g11/7fffffdffdfdg17/5g20/5fdg19/5fdffdg13/77ff7g20/7ff7g16/d",
  "g14/dffdfffff7g12/7g61/dg32/dg293/7ff5fffdg11/7g37/dfd7g34/df5fffffffdfffdg21/d77fffff",
  "f"]

/-- Packed bitset 62 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask62 : Nat := sunMask% [
  "feffffdd5f5f6cffcg19/5dffffddg16/5fffffffdfdfffffffdddfdfff5g11/dfffffffffcdffefcfdfdf",
  "fdff6fffffff7fffffffff4ffffcdffcdfcff51dffffaefff20dcff73ffff44fffff8g18/effff2fdfffff",
  "fffe8cdfffccdfffffffff8cfffffffff5fcfff2afefffffeffffffff55ddfff3fefffffffddfffdg12/7f",
  "7f55ffffffdffffffdg16/5dffff7f7fdffffffffdfddf7ffd5dfffd55g13/dfdf55fffddff7f7dffffff7",
  "d7d5d7f7d57g150/efefeff55ef5g12/d57ff5efeffffdfffdg12/c7feffffcf4g13/ef4ef5dd5f5deffef",
  "fffffffc5fe65c7cec5ff6f65fffffff55f57ff5f4g14/b9fd77fbff35b9fdfffffffdfdfff9ffff9g12/1",
  "bffffffdfdffffffffb9fdfbfdfddbfbffb7ffff5ffffff5ffff91bdff5ffbff9g10/d53f9ff3fffefbf88",
  "febfa8ccfffaafbg13/eefffff8ff9g20/cfcfffffffff8fcdfffafffb9fc9ff98f9fffffff9fcfdfb9bff",
  "ffaffdg14/9ddg146/6feffb3ffff6eeaff6feefffaeaef77fbfff6ffffaag16/affeg15/aeeeffffbffff",
  "faeg13/effaeg11/efffffff77ffff3g152/e5b4f4f5f4fcadd3f3bffff2bg32/8ffdffff3f7fffffffff8",
  "cdd2f795d7f5d5d2ffff9ffffff4ffc59ff8affff6f7fffffff7fff7f1f3d5bfffffff8ffddf32aeffffbf",
  "ffffffff77ffdfecffffccffdg13/2ffffff6feg20/b9b5dff8efdfffffff3fa6ff39bddf12f6dfffffffd",
  "ff5fff5efff1fcdf99ffefddfecfbffaf7ffffff1ff9f3f5g22/1fffff3fff4fffffff9bfedffff95799fd",
  "dbbff8ffffffff73faf313ffd3f5fff7ffffff75fdf79ffd43ffffff2e7ffb4e5ffdfffffbfd1fff1d3ffb",
  "4c5g21/0cffffaf1g10/cdffdffffff9cfffb2g17/4e9fffff3ffbfffffffdfffd2f5ffbfffefbfaafebfa",
  "efefffbafbfffffffffbfbfeeg22/afag16/aeefffeafffabaebffaffbfffffffbfafffefeefffefeg15/b",
  "feffffffb044ffbd40cffafaafb0f0ef9fdfdf9fffffffd9ff9g12/44ffff3f1g21/5f1ff9af8ff9ffffff",
  "cdfcf9178bffffaff9ffffff7dddfd3f3ffbffffff20fff9fd99fd2faef7888cf177fff745cg21/a2feff6",
  "f8fffffffff9fffff2fc8f5ffffff6fccf5fffffff1f8f1f2fbf9f5eff5ffffff7fffff0fdcf3fcffdffdc",
  "fcffccfdfffeffffccfeffffffffcffffffdg23/cfdffffffffcffeffffffffcdfcg14/dffcffffffffdff",
  "eg11/dffffffffefff7fcff7fffffffff6fffff4fe5ffffffffcffffcdffdg13/cffffff6f6ffffffffddf",
  "ffff4ff5fd7f65ffcff5fffffffdffedfecfedff6f65fffffff5df75ff5g10/a8fd9d9dfdfffffff88ffc9",
  "9dbff9fccfff889ff9g12/ceffffafcfcfffffffb88ffdffefffd89fc9ef8ff9ffffffd9ffcfaa9fcdf9ff",
  "fdfffffffdffdd8f9fcg146/bfeffeb3fffcf5effef3effd9fcffdd3fffcd5fffc99g15/effeffef1fffff",
  "ffffd99cffeffcfffb3cfffffcfffffffffdfcffdb9eg16/5fffff3dg147/cfc5ffeffeff8f8g15/dfdfff",
  "dg23/dfdffffff7g10/ddffffffff9fdfffff9g21/dff6g164/0fcff0f2fdff00acf3f3bff1ff8dfffffff",
  "5fdffff8g17/8fcffff5fcg19/1f9fcffffdffffffff67ffef46cfcff12fefffffff7f7fffff5fcff2feff",
  "f1ff4df0f8f5fffffff0ff65f5f9f5f4fffffcfffdg31/dfcfdg25/dfccffbfaeff1ff75g19/4ffdf20ffc",
  "g13/31ffff3f7fff644g27/2f4g15/6f4fdf3f5fcfffcg10/1ffdffffffff3g11/ddfdg10/effffffffefe",
  "eefffeef7f76e7ff77fff676fffffeg15/effeff7fff7fffffffffefef7f7f7f7f7ee76feef7g12/67ffeg",
  "13/7fff77g10/53f51f5df139d5ff7bf3ffffffff7ff7f5fffffd9ff9g13/9ffffff5f5ffffffffb9fdfff",
  "fd5df95f53ff99f1fffffff9fd59f3fbd1f13ff1fffffffd5d55fffd5f"]

/-- Packed bitset 63 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask63 : Nat := sunMask% [
  "feffffdd5f5f6cffcg19/5dffffddg16/5fffffffdfdfffffffdddfdfff5g11/dfffffffffcdffefcfdfdf",
  "fdff6fffffff7f7fffffff4ffffcdffcdfcff11dffffaefff20dcff73ffff44fffff8g18/effff2fdfffff",
  "fffa8cdfffccdfffffffff8cfffffffff1fcfff2afefffffeffffffff55ddfff3fefffffffddfffdg12/7f",
  "7f55ffffffdffffffdg16/5dffff7f7fdffffffffdfddf7ffd5dfffd55g13/dfdf55fffddff7f7dffffff7",
  "d7d557f7d57g150/efefeff55ef5g12/d57ff5efeffffdfffdg12/c7feffff4f4g13/ef4ef5dd5f5deffef",
  "fffffffc5fe65c7cec5ff6f65fffffff55f57ff5f4g14/b9fd73fbff31b9fdfffffffdfdfff9ffff9g12/1",
  "bffffffdfdffffffffb9fdfbfdfddbfbffb7ffff5ffffff5ffff11bdff5fbbff9g10/d53f9ff3fffefbf88",
  "febfa88cfffaafbg13/eefffff8ff9g20/cfcfffffffff8fcdfffafffb9fc9ff98f9fffffff9fcfdfb9bff",
  "ffaffdg14/9ddg146/6feffb3ffff6eeaff2feefffaeaef37fbfff6ffffaag16/affag15/aeeeffffbffbf",
  "faeg13/effaeg11/efffffff77ffff3g152/e5b4f4f5f4f8add3f3bffff2bfbg30/8ffdffff3f7ffffffff",
  "f8cdd2f795d7f5d5d2ffff9ffffff4ffc59ff8affff6f7fffffff7fff7f1f3d5bfffffff0ffddf32aeffff",
  "bfffffffff77ffdfecffffccffdg13/2ffffff6feg20/b1b5dff8efdfffffff3fa6ff39bddf12f6dffffff",
  "fdff5fff5efff1fcdf99ffefddfecf3ffaf3ffffff1ff9f3f5g22/1fffff3fff4fffffff9bfedffff95799",
  "f9db3ff8ffffffff73faf313fbd3f5fff7ffffff75fdf79ffd43ffffff2e3ffb4e5ffdfffffbfd1fff1d3f",
  "fb4c5g21/0cffff2f1g10/cdffdffffff9cfffb2g17/4e9fffff3ffbffffff7dfffd2f1ffbfffefbfaafeb",
  "faefefffbafbfffffffffbfbfeeg22/afag16/aeefffeafffabaebffaffbfffffffbfafffefeefffefeg15",
  "/bfeffffffb044ffb5408ffafaafb0f0ef9fdf9f9ffffffbd9ff9g12/44ffff3f1g21/1f1ff9af8ff9ffff",
  "ffcdf8f9178bffffaff9ffffff7d5dfd3f3ffbffffff20fff9fd99fd2faaf70888f177fff745cg21/a2fef",
  "f6f8fffffffff9fffff2fc8f5ffffff6fccf5fffffff1f8f1f2fbf1f5eff5ffffff77ffff0fdcf3fcffdff",
  "dcfcffccfdfffeffffccfeffffffffcffffffdg23/cfdffffffffcffeffffffffcdfcg14/dffcffffffffd",
  "ffeg11/dffffffff6fff7fcff7fffffffff6fffff4fe5ffffffffcffffcdffdg13/4ffffff6f6ffffffffd",
  "dfffff4ff5fd7f65ffcff5fffffffdffedfecfedff6f65fffffff5df75ff5g10/a8fd9d99fdfffffff88ff",
  "c99dbff9fccfff889ff9g12/ceffffafcfcfffffffb88ffdffefff989fc9af8ff9ffffffd9ffcfaa9fcdf9",
  "bffdfffffffdffdd8f9fcg146/bfeffeb3fffcf5effef3effd9fcffdd3fffcd5fffc99g15/effeffef1fff",
  "ffffffd99cffeffcfffb3cfffffcfffffffffdfcffdb9effff7g11/5fffff3dg147/cfc5ffeffeff8f8g15",
  "/dfdfffdg23/dfdffffff7g10/ddffffffff9f9fffff9g21/dff6g164/0fcff0f2fdff00acf3f3bff1ff8d",
  "fffffff5f5ffff8g17/8fcffff1fcg19/1f1fcffffdffffffff67ffef46cfcff12fefffffff7f7fffff5fc",
  "ff2fefff1ff4df0f8f5fffffff0ff65f5f9f5f4fffffcfffdg31/dfcfdg25/dfccffbfaeff1ff75g19/0ff",
  "df20ffcg13/31ffff3f7fff644g27/2f4g15/6f4fdf3f5fcfffcg10/1ffdffffffff3g11/ddfdg10/effff",
  "ffffefeeefffeef7f76e7ff77fff676fffffeg15/effeff7fff7fffffffffefef7f7f7f7f7e676feef7g12",
  "/67ffeg13/7fff77g10/53f11f5df139d5ff3bf3ffffffff7ff7f5fffff99ff9g13/1ffffff5f5ffffffff",
  "b9fdffffd5df91f53ff99f1fffffff1fd59f3bbd1f13ff1fffffffd5d55fffd5f"]

/-- Packed bitset 64 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask64 : Nat := sunMask% [
  "g10/7g113/7g45/bfffffbg35/bg11/bg17/bg17/bg23/bg322/7fff7g34/7g18/7g22/77g10/77fffffff",
  "77ff7ff7f7g19/7ffff7fbbg33/3bg34/7ffff7g13/bg22/3fbff7ffffffffbg71/bg18/bg15/bbg23/bg1",
  "48/7fffff3g10/7g12/7fbg26/bg77/3g153/7f7fff7fffffff3g41/bfffffff3f7fffffffffbfffffff7f",
  "ff7fff3g11/7fff7fffbbffffff7g11/7g68/bg36/bg16/bbffff7g23/3g16/bg14/bf7g24/3fffffffff7",
  "fffffffbfffffffff7g22/bf7bbfffff7fff7fffffff7fff7ffff77g60/bfffffbg29/3g41/3g12/bbg24/",
  "bg27/bfbg16/bg17/bg12/bg28/bg11/7g15/bg35/7fffff3f3g29/bg17/bbg20/3f3g10/7g10/3ffff7bb",
  "g34/bfffff7g11/bg34/7fbfbfff7fff7g12/7ffff7g149/7g62/7g20/7ff7ffffffff7g22/7ffffffff7f",
  "f77ff7g649/7g28/bg24/7g164/3ffff7f3fffffffff3fffffbffbg15/bg24/7g39/7g12/bg18/7ffffbff",
  "ffffff7g14/bfffffffff7g79/bg29/7fffff3g58/3f7g23/7g28/3g170/7ff73f7g21/7ff7g25/bffffff",
  "7f7g17/7fff7fffffbbg15/bfbfff3fff7g10/77ffffff"]

/-- Packed bitset 65 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask65 : Nat := sunMask% [
  "feg106/efffffeg42/7g11/3g11/7g25/eg35/eg11/eg326/effffff7fef7g17/7eg23/effeg23/ef7ffff",
  "fffffeffffffffeffef7fffef7fffff7g41/bg18/bffffbg12/bbg76/bffffbfffefbfffffffefefffffff",
  "bg13/eg49/eg11/ag11/eg177/6feffb7ffff6efeff7g14/bfff6ffffaag35/bg13/eg14/effag26/bg152",
  "/efbefffff6ffeff3ffffffffbg32/eg23/7g11/2ffffbfffffffffefffffag20/bffffbg13/7feg15/7ff",
  "fffefffffeg17/2g37/eg11/afffffbfff3g23/3feffbffffffffeg21/7g22/3fffffbg11/bbg16/bffaff",
  "ffffff7ffafffffffff7g315/bbg53/7fffff3g29/effffbfffffffffefb7ffbfffffffbg12/bffffbffff",
  "ff26g10/2ffff7abfef3ffffff77g22/a3feffeg11/bg32/af3fffbfbf7fff7g12/affefbg145/efffffeg",
  "21/7g31/eg27/7g11/7g336/efffffefffffeffffffffeffffffffefffffeg17/effeg23/efffffefffffe",
  "g11/efffffeg269/bg189/efefffffffffefeff7fffff7ffeffffffff7ffffffeg17/efeg50/eg30/afeff",
  "fffffffefff7fffffffbfffffffff7fefffffeg73/afffffff7g24/26g16/3bg10/66g83/3g171/bf7ffff",
  "f7fff7g17/7f7g23/bg17/bg15/7fffbf3g11/bg11/3g18/"]

/-- Packed bitset 66 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask66 : Nat := sunMask% [
  "feg106/eg60/bg89/bg94/7g46/7g24/7ffff7g175/7fff7g24/effeg23/effffffffeffeffffffffe7fff",
  "7fffefffffff7g60/bg17/bbg52/bbg22/bg92/eg11/efffffffffbfffffbfbg171/6g16/6ffffffffafff",
  "7fbffffffffaeg16/affeg29/ag44/3g167/bg41/ag35/ag11/eg29/bg36/7g11/eg17/6g37/eg21/7g19/",
  "efff3g28/7g29/3fffff3g11/bg12/bffffbg11/73g11/7g334/bg35/efffffbg29/ag11/efffffbffbg44",
  "/3ffff7aag34/a2ffff6g11/bfffff6g11/eg12/3fffffafffff7fff7g12/ag582/bg23/bg17/bg19/eg23",
  "/efffbfffffffeg15/bfeg261/bg214/7g126/ag23/afffff7fff7fffffffeg71/bfag56/3g78/3g57/7ff",
  "feg65/effeffff7g47/7g17/7g37/bg47/bg15/7g18/"]

/-- Packed bitset 67 in the quad geo8r06pos y certificate. -/
noncomputable def certificateQuadGeo8R06PosYMask67 : Nat := sunMask% [
  "feg84/7g25/eg11/6g40/efffebfffffbg30/effffbg11/bg17/beg11/efffabfefffffeg15/bfeg67/7f7",
  "g15/7fff7g24/7ffffffff7f7g13/7f7ff7g175/7g29/7feffffeg17/6eg11/eg16/eeefffefeffffffff7",
  "7f7fff7g29/bg15/bg17/bbg22/bg29/bbg22/bfbg73/eg16/ag11/eg11/efffbbg23/bg148/eg16/7ffef",
  "ffffffff7fbg26/bffeg23/bfffffeeg29/eg13/3g153/7g63/3f7fffffffffaeffff7f7fff7g23/bfffff",
  "6f7g11/7fff3g46/eg17/6ffffffefeg27/eeg11/e6ffffffff7ef6g11/7ffffefffbg16/bffbg11/bg32/",
  "3fff7fffffffbg32/bfffffffff7g11/7g70/7g35/7g41/7g173/bg19/bg21/bfbg42/effffbbg44/3ffef",
  "7befefff7fff7g24/bffeff7g11/bg17/7ffef7fffffffffafffafffff7fff7g12/7ffef7g145/efff7g20",
  "/eg34/effffff6feg15/6fffff7fffffeff7g10/effeefefff6f6ffffffff7ff77ff7g27/bfffeg14/bg17",
  "/effffbfefefffffffbeag17/ag13/effbbfeg19/bfbfeg188/bg24/bg11/bg34/bbg23/bg148/eg68/7g5",
  "3/6g164/bg16/3ffbffbffbg15/bg17/bffffff7g39/7g25/7fffff7ffffag23/effeff7fbf7fffffffeg3",
  "7/eg30/effbfag193/7ffeeffff7g11/eg21/7fff7fffffffffeg15/7feef7g16/eg17/77g10/7g16/bf7g",
  "37/bffffffff7g17/7g10/bf7g19/7fff7g10/77ffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R06PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R06PosYMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R06PosYMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R06PosYMask3
private noncomputable def m2c0 : Nat := certificateQuadGeo8R06PosYMask4
private noncomputable def m3 : Nat := certificateQuadGeo8R06PosYMask5
private noncomputable def m4 : Nat := certificateQuadGeo8R06PosYMask6
private noncomputable def m5 : Nat := certificateQuadGeo8R06PosYMask7
private noncomputable def m6 : Nat := certificateQuadGeo8R06PosYMask8
private noncomputable def m7 : Nat := certificateQuadGeo8R06PosYMask9
private noncomputable def m8 : Nat := certificateQuadGeo8R06PosYMask10
private noncomputable def m9 : Nat := certificateQuadGeo8R06PosYMask11
private noncomputable def m10 : Nat := certificateQuadGeo8R06PosYMask12
private noncomputable def m11 : Nat := certificateQuadGeo8R06PosYMask13
private noncomputable def m12 : Nat := certificateQuadGeo8R06PosYMask14
private noncomputable def m13 : Nat := certificateQuadGeo8R06PosYMask15
private noncomputable def m14 : Nat := certificateQuadGeo8R06PosYMask16
private noncomputable def m15 : Nat := certificateQuadGeo8R06PosYMask17
private noncomputable def m16 : Nat := certificateQuadGeo8R06PosYMask18
private noncomputable def m17 : Nat := certificateQuadGeo8R06PosYMask19
private noncomputable def m18 : Nat := certificateQuadGeo8R06PosYMask20
private noncomputable def m19 : Nat := certificateQuadGeo8R06PosYMask21
private noncomputable def m20 : Nat := certificateQuadGeo8R06PosYMask22
private noncomputable def m21 : Nat := certificateQuadGeo8R06PosYMask23
private noncomputable def m22 : Nat := certificateQuadGeo8R06PosYMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo8R06PosYMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R06PosYMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R06PosYMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R06PosYMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R06PosYMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R06PosYMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R06PosYMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R06PosYMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R06PosYMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R06PosYMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R06PosYMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R06PosYMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R06PosYMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R06PosYMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R06PosYMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R06PosYMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R06PosYMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R06PosYMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R06PosYMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R06PosYMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R06PosYMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R06PosYMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R06PosYMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R06PosYMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R06PosYMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R06PosYMask50
private noncomputable def m47 : Nat := (sunMask% ["g4320/"])
private noncomputable def m48 : Nat := (sunMask% ["g4320/"])
private noncomputable def m49 : Nat := certificateQuadGeo8R06PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R06PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R06PosYMask53
private noncomputable def m52 : Nat := (sunMask% ["g4320/"])
private noncomputable def m53 : Nat := (sunMask% ["g4320/"])
private noncomputable def m54 : Nat := (sunMask% ["g4320/"])
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := certificateQuadGeo8R06PosYMask54
private noncomputable def m56c0 : Nat := certificateQuadGeo8R06PosYMask55
private noncomputable def m56c450 : Nat := certificateQuadGeo8R06PosYMask56
private noncomputable def m57 : Nat := certificateQuadGeo8R06PosYMask57
private noncomputable def m58 : Nat := certificateQuadGeo8R06PosYMask58
private noncomputable def m59 : Nat := certificateQuadGeo8R06PosYMask59
private noncomputable def m60 : Nat := certificateQuadGeo8R06PosYMask60
private noncomputable def m61 : Nat := certificateQuadGeo8R06PosYMask61
private noncomputable def m62 : Nat := certificateQuadGeo8R06PosYMask62
private noncomputable def m62c0 : Nat := certificateQuadGeo8R06PosYMask63
private noncomputable def m63 : Nat := certificateQuadGeo8R06PosYMask64
private noncomputable def m64 : Nat := certificateQuadGeo8R06PosYMask65
private noncomputable def m65 : Nat := certificateQuadGeo8R06PosYMask66
private noncomputable def m66 : Nat := certificateQuadGeo8R06PosYMask67
private noncomputable def m67 : Nat := (sunMask% ["g4320/"])
private noncomputable def m68 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [62, 9994, 10009, 127252, 69657, 93983, 180170, 78813, 199407, 301585, 10038, 208486, 69848,
    64536, 10139, 42532, 38793, 280288, 125525, 279565, 136229, 53428, 125511, 94278, 139831,
    49242, 123080, 10401, 100751, 94341, 49292, 147104, 266459, 37580, 128571, 69856, 303756,
    247948, 49320, 49296, 293644, 10394, 100662, 26803, 64036, 107841, 63959, 208666, 780, 94451,
    34933, 70939, 129934, 163798, 195353, 11526, 104524, 94935, 211459, 303883, 308868, 281600,
    45910, 27472, 285632, 205457, 272293, 236290, 70071, 27935, 104496, 255604, 272029, 284608,
    248593, 272392, 10724, 10629, 272090, 70884, 158089, 1616, 205857, 286168, 70463, 10837,
    94980, 28513, 53750, 70996, 29301, 368296, 104395, 114886, 300293, 160868, 147198, 402509,
    281566, 79705, 96111, 46126, 158102, 111521, 114915, 39046, 179237, 104135, 157983, 303901,
    28147, 139882, 236318, 109422, 35295, 70317, 150601, 11591, 126950, 79777, 79830, 94656,
    94751, 269933, 70300, 109437, 49336, 139027, 27944, 70709, 71076, 3743, 150941, 10971, 28238,
    158032, 39547, 28691, 11250, 11510, 42874, 158425, 1720, 68391, 11538, 150667, 129828, 259244,
    175794, 161516, 193502, 115657, 28083, 310445, 61809, 28567, 28469, 1161, 293884, 163821,
    128733, 294036, 124577, 115826, 49913, 112530, 3721, 12259, 12313, 70530, 208759, 35222,
    196090, 229324, 116685, 147444, 344235, 54141, 193582, 279328, 48978, 107301, 12609, 36093,
    288159, 40635, 253872, 201586, 130445, 409997, 259735, 222784, 280447, 158488, 81963, 71700,
    198222, 268270, 14875, 169680, 2848, 340644, 55665, 273303, 236571, 292890, 71398, 82986,
    351864, 50535, 67194, 335529, 322580, 12582, 239658, 50619, 143001, 103412, 169822, 415799,
    208220, 200057, 193963, 97383, 220795, 63729, 101656, 81745, 200880, 36163, 325014, 314966,
    286925, 140092, 80791, 211666, 71523, 71572, 326671, 378053, 320639, 67365, 71669, 168888,
    249721, 177278, 383292, 209096, 54336, 253631, 62216, 116301, 162049, 400355, 201146, 50086,
    71953, 272651, 96532, 140151, 302532, 201703, 97621, 404892, 301621, 81573, 273330, 193711,
    105402, 72329, 50687, 117616, 83244, 164530, 107432, 169992, 125840, 223382, 125271, 16853,
    218314, 143990, 206010, 61944, 351946, 381010, 108040, 170894, 370712, 64193, 200441, 64230,
    113367, 315094, 252896, 98116, 56423, 83762, 132322, 18099, 186038, 16012, 65708, 16053,
    63651, 29198, 164794, 194330, 113551, 35801, 201501, 62051, 40594, 311454, 205906, 81052,
    170124, 12393, 43996, 48281, 151337, 361558, 164076, 30907, 208927, 2993, 54174, 294069,
    82357, 147313, 301835, 330791, 81562, 304103, 304703, 237088, 113119, 405699, 181313, 137066,
    97711, 340989, 167148, 117615, 163188, 83265, 124729, 181665, 293675, 273072, 131820, 50745,
    5371, 243844, 384847, 226654, 109855, 5418, 44300, 39807, 163226, 83550, 65188, 117790, 43211,
    31324, 46474, 322019, 260284, 66590, 55179, 118127, 218063, 212576, 38433, 273492, 3367,
    212755, 344254, 164365, 107536, 41193, 29098, 63466, 309040, 43292, 36695, 322625, 105145,
    209363, 132571, 206069, 144396, 103819, 299988, 136901, 117887, 267739, 317813, 36805, 327356,
    123893, 69250, 110338, 261486, 249750, 209713, 244177, 131433, 206175, 261896, 227886, 63248,
    193860, 206198, 199996, 188404, 197571, 206423, 312888, 168538, 226844, 81524, 259249, 270918,
    163424, 189356, 317825, 109814, 124689, 261594, 153132, 143194, 179480, 44887, 153181, 291658,
    113157, 190371, 139455, 137260, 176151, 84674, 279656, 273411, 126203, 163200, 223018, 292957,
    15242]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [164592, 153273, 311177, 74514, 41047, 84757, 137372, 31390, 4606, 151831, 151874, 4736, 5581,
    309032, 193799, 51066, 335409, 229782, 36682, 229795, 109914, 178212, 144350, 312753, 337399,
    65723, 322244, 148716, 3598, 82798, 85521, 16305, 80823, 85651, 151679, 127308, 65504, 171175,
    73861, 176183, 40395, 152889, 97083, 305059, 218497, 423060, 85895, 149424, 273755, 212846,
    305098, 367242, 431209, 113612, 132832, 320412, 423095, 390705, 137767, 431225, 86022, 421297,
    352059, 268737, 310320, 426042, 133008, 311241, 137832, 430598, 379783, 177539, 329962,
    126493, 422549, 369385, 252993, 274049, 305221, 398671, 213249, 401000, 305285, 18860, 259112,
    211194, 258577, 63524, 18972, 423112, 417462, 19049, 372646, 113964, 213383, 6115, 247349,
    344421, 19148, 375489, 425529, 86842, 258637, 413099, 177597, 237644, 368412, 368420, 360327,
    402281, 344526, 305509, 413154, 57212, 295843, 311304, 19746, 87222, 393460, 19844, 114148,
    344678, 141266, 182575, 310975, 416754, 330451, 333891, 124060, 145948, 224143, 428169, 57494,
    354853, 228472, 430703, 202610, 182640, 182660, 191339, 352431, 337233, 274680, 210036,
    191413, 302725, 329750, 323382, 422288, 396107, 57792, 397933, 363877, 420883, 381937, 364192,
    41636, 346855, 420270, 291745, 235819, 403268, 411849, 197979, 191659, 6952, 153918, 164891,
    191686, 228619, 255479, 313603, 110654, 224712, 183054, 388494, 325983, 228643, 369036, 75239,
    311792, 167828, 172507, 414202, 245388, 199319, 178465, 411406, 263847, 21146, 345024, 316412,
    197320, 358443, 309845, 114360, 248746, 21351, 326465, 119674, 263874, 278394, 32935, 388041,
    245480, 365974, 333958, 88715, 44438, 416517, 385569, 412127, 207338, 358474, 336173, 423255,
    32964, 253383, 254213, 245545, 364250, 33003, 220255, 220271, 88865, 336223, 366001, 7895,
    214592, 338852, 356055, 345284, 380686, 22065, 99157, 99168, 398942, 22116, 58922, 275520,
    423281, 328166, 33143, 397060, 186149, 310994, 183733, 403353, 396173, 279945, 419581, 59162,
    306734, 415745, 75854, 275779, 302798, 99275, 75947, 231783, 423552, 220684, 159965, 103941,
    385668, 106439, 89627, 177157, 8318, 120334, 173426, 328433, 403453, 369934, 231915, 423297,
    318465, 360760, 423573, 404482, 128185, 215245, 330090, 22822, 76260, 309908, 225238, 242604,
    22881, 375358, 102732, 425183, 428616, 347379, 329809, 76461, 297125, 431238, 47571, 330233,
    76489, 76616, 165277, 347485, 257399, 276168, 402925, 59729, 289382, 241719, 423320, 215571,
    155690, 400559, 203479, 414002, 289416, 423354, 321054, 59777, 353264, 238510, 281851, 431260,
    318640, 37244, 345480, 272068, 99659, 60042, 349516, 307298, 215737, 366355, 232128, 365030,
    366388, 203724, 174249, 386334, 174258, 207645, 114632, 174274, 90922, 215847, 23841, 349637,
    178698, 121270, 411141, 343638, 102867, 382343, 333163, 174421, 307525, 291153, 398405,
    210451, 156354, 91342, 216136, 378549, 60517, 193258, 60534, 375747, 350990, 24238, 195183,
    225579, 24325, 431269, 216222, 340789, 310412, 271205, 370326, 174668, 60680, 403000, 184965,
    24535, 301240, 232569, 297808, 385868, 307903, 409283, 420779, 281959, 396287, 385872, 399337,
    128371, 390669, 240192, 174771, 160179, 307966, 378258, 412409, 423453, 378043, 265289,
    121958, 385451, 301721, 78040, 326843, 277079, 384323, 216684, 424510, 431292, 25059, 246657,
    219823, 345803, 219925, 188076, 156972, 424034, 25330, 377005, 308207, 292100, 270557, 246802,
    139745, 315651, 359030, 185292, 92624, 255552, 78436, 238939, 384345, 185362, 48431, 92890,
    25678, 409826, 403952, 258207, 384377, 382850, 301511, 61129]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [217040, 157273, 382553, 149779, 135411, 425392, 366919, 351447, 351467, 135468, 138543, 280742,
    277495, 405261, 233272, 279081, 382595, 382610, 337367, 319257, 266053, 403996, 122741,
    337959, 234913, 233358, 64370, 241932, 363755, 423606, 217359, 280064, 419287, 37447, 373458,
    26391, 100535, 78598, 147033, 266177, 26422, 329592, 302987, 279182, 314873, 100602]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2c0 : List Nat :=
  [39, 37518, 34509, 160676, 93965, 26678, 43577, 93922, 260649, 69, 10030, 315972, 69687, 45718,
    161377, 106977, 123095, 43601, 10336, 27126, 64687, 310418, 129695, 94428, 111506, 69829,
    10352, 26984, 53451, 42548, 104332, 26955, 157859, 34568, 100791, 27295, 53397, 79100, 299006,
    109179, 136210, 100720, 66376, 473, 45347, 124436, 100695, 163749, 106967, 34696, 10484,
    107767, 78932, 79079, 80484, 104220, 189132, 236088, 94190, 11391, 235272, 44036, 35139,
    158065, 460, 161291, 10771, 45297, 360373, 166954, 39590, 248820, 272169, 11116, 179056,
    188168, 320568, 94509, 45871, 53854, 80602, 140330, 260905, 176834, 101234, 79322, 199535,
    64797, 1169, 103382, 220347, 208707, 46052, 64735, 189253, 317030, 280310, 293836, 236142,
    375973, 68521, 199762, 199345, 247829, 150372, 107805, 195988, 53962, 300563, 95136, 79617,
    43944, 12164, 158934, 104097, 266568, 11792, 79887, 294006, 101578, 53796, 162039, 95012,
    272346, 112561, 11435, 150610, 49949, 54036, 190330, 97440, 101796, 267064, 159456, 10599,
    576, 61705, 320581, 115762, 158400, 80421, 115713, 49994, 147253, 105308, 80943, 40577,
    200039, 294052, 170679, 197567, 185902, 253964, 101325, 338067, 211854, 167086, 266998,
    261194, 164104, 373559, 116456, 262313, 31149, 280808, 290924, 153246, 212724, 241389, 83758,
    29218, 63801, 200754, 100993, 53880, 63685, 140098, 95254, 112334, 79981, 1733, 28737, 39664,
    255548, 28762, 67087, 142899, 180445, 71120, 127518, 377553, 81839, 14751, 14767, 36233,
    116195, 12894, 13803, 36247, 343929, 72924, 81996, 280449, 163585, 35572, 48975, 322239,
    200177, 340053, 13952, 180027, 311130, 284709, 261370, 292447, 95899, 82411, 301797, 123651,
    29873, 310892, 286971, 96690, 46894, 302339, 273380, 143884, 278095, 118020, 130765, 241064,
    176120, 388289, 300466, 4227, 50847, 153263, 131968, 65480, 15269, 73742, 132077, 200486,
    337631, 49198, 201313, 209263, 300660, 132236, 331720, 139127, 255957, 31647, 181129, 206733,
    412518, 211051, 97168, 82780, 364113, 220878, 30637, 201551, 282713, 116603, 150790, 12144,
    28209, 101553, 11031, 267669, 70855, 101620, 12069, 280361, 218177, 30750, 200795, 14705,
    375260, 199819, 314959, 198496, 293500, 151272, 179334, 126060, 408400, 127431, 2723, 185842,
    13935, 226793, 151158, 62230, 201113, 180368, 101387, 399622, 2945, 164088, 167310, 96510,
    54504, 299463, 83030, 235477, 81454, 206521, 140241, 235737, 348608, 72109, 304077, 80857,
    142293, 151592, 280376, 180648, 81604, 31095, 194124, 325784, 131739, 143222, 117591, 115054,
    212296, 152349, 115072, 46458, 338136, 123748, 72416, 329650, 111592, 31278, 248973, 4427,
    4465, 180994, 31400, 117067, 105633, 294633, 248643, 55909, 271605, 294857, 344256, 288228,
    197505, 97129, 62021, 50376, 337380, 262285, 190584, 394283, 356850, 392058, 341203, 300745,
    196734, 426544, 295295, 144761, 282805, 327481, 334649, 230219, 408686, 393771, 398678,
    321761, 113872, 400159, 5921, 370739, 182250, 267275, 376206, 395125, 420635, 249659, 407686,
    6511, 110539, 313501, 397463, 242568, 44420, 119034, 355842, 411973, 422871, 402214, 167822,
    7291, 420705, 7336, 346912, 395211, 51328, 381526, 371194, 410854, 423512, 115285, 367730,
    405973, 263897, 256932, 330487, 21674, 108614, 332816, 406629, 382133, 321006, 402862, 366167,
    8388, 379630, 379644, 245934, 187318, 391906, 367967, 240158, 413710, 155880, 246167, 23667,
    250045, 379839, 203795, 358843, 186570, 372365, 297709, 9855, 384274, 134128, 300201, 297926,
    51942, 100163, 92116, 134522]
private theorem eq2c0 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 4, 3) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [373668, 358917, 78071, 382418, 308032, 419100, 403858, 387548, 411729, 134935, 285378, 363795,
    412031, 233472, 266212, 147060, 104031]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 4, 3) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 4, 3) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [49212, 26662, 114814, 63067, 195203, 235248, 123054, 34639, 66925, 34678, 44568, 10069, 10226,
    106995, 27296, 634, 266384, 26923, 260747, 11204, 10090, 179933, 94574, 169529, 103054, 27325,
    310147, 686, 150329, 136404, 227840, 150525, 317577, 115608, 1673, 64512, 34451, 298955,
    70149, 104746, 377869, 68368, 71062, 61780, 129893, 161526, 28134, 28417, 136428, 375423,
    28787, 158463, 64191, 13266, 267937, 158370, 1472, 139345, 150874, 11489, 151021, 80453,
    11767, 39456, 292189, 2584, 52972, 97492, 359973, 127783, 223291, 158625, 40685, 158347,
    14346, 31197, 16556, 128900, 237123, 55077, 273427, 113244, 267880, 17006, 4674, 288119,
    85776, 335676, 51197, 31915, 16265, 74138, 47374, 362870, 423700, 124152, 416482, 88302,
    370876, 88741, 332598, 380263, 179720, 249846, 407303, 275798, 120911, 23472, 391944, 260455,
    359471, 375916, 47994, 318995]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [48108, 49212, 114814, 10226, 44568, 186, 34639, 235248, 103054, 44726, 128504, 559, 48810,
    26923, 69889, 53418, 139851, 104302, 317004, 94574, 79674, 375419, 27296, 310722, 150329,
    161526, 136428, 314908, 106995, 115608, 37695, 115587, 377869, 28134, 64191, 82511, 280320,
    12138, 268249, 136404, 290022, 12021, 151021, 193465, 1673, 266655, 80453, 222182, 350420,
    408602, 127783, 223291, 40685, 169946, 123686, 74339, 226604, 72240, 250428, 226890, 304736,
    128900, 55096, 113244, 105068, 282584, 89774, 215336, 370046, 23472, 409190, 391944, 260413,
    358821, 367206, 345813, 47994, 318995, 142656]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [48108, 49212, 26662, 114814, 44568, 63067, 37530, 235248, 10226, 169531, 48810, 26908, 10090,
    27296, 94574, 11756, 260734, 44559, 150327, 150049, 317004, 375419, 10750, 70149, 280334,
    45746, 27963, 158370, 377869, 68370, 136404, 290022, 151021, 80453, 829, 2882, 64191, 223291,
    40685, 169946, 158347, 72240, 229941, 218029, 4316, 23472, 372215, 409190, 260413, 260455,
    358821, 363400, 246557, 129303, 409748, 142656, 147046, 326416]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [49212, 26662, 63067, 37542, 195203, 10162, 123054, 34639, 235248, 205431, 44568, 260734, 48810,
    26908, 103054, 272142, 49254, 634, 317004, 150525, 10090, 27325, 310147, 686, 302489, 310722,
    150327, 112317, 28417, 11756, 169531, 64512, 44559, 269887, 179933, 136410, 227840, 375419,
    27003, 298955, 756, 115608, 68368, 1472, 125705, 71062, 39623, 28134, 169239, 136428, 28787,
    194037, 4316, 201446, 42709, 70149, 104746, 28481, 1282, 1386, 150874, 129893, 266655, 27963,
    97492, 2882, 158347, 243808, 14346, 31197, 143889, 139465, 273427, 113244, 407638, 267884,
    270411, 362175, 320104, 335676, 113489, 267188, 31915, 16265, 74138, 47374, 187847, 362870,
    124152, 88302, 397990, 110754, 370876, 88741, 407303, 275798, 285872, 409190, 260455, 246557,
    129303]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [48108, 39, 37518, 114814, 48449, 34509, 160676, 93965, 43577, 93922, 48810, 260649, 10030,
    43615, 186, 69829, 69687, 10352, 10336, 63108, 64511, 43847, 160721, 26984, 314908, 69889,
    123063, 109179, 124436, 42548, 559, 53451, 34568, 79079, 100720, 473, 52723, 10484, 129695,
    236088, 250102, 104302, 150488, 302307, 66376, 106967, 460, 217505, 314927, 94574, 45297,
    34696, 45852, 247965, 45811, 95454, 129950, 53711, 208722, 351630, 829, 45347, 317004, 150049,
    100993, 79887, 100791, 260770, 10750, 10771, 39245, 377869, 53880, 151021, 260762, 199535,
    280310, 236142, 373912, 375973, 79329, 290022, 10599, 576, 158370, 2284, 38961, 112561, 80421,
    54036, 1733, 11792, 44036, 70798, 150882, 53796, 95254, 12021, 272346, 199762, 11435, 269915,
    150610, 247829, 268249, 168451, 97341, 95136, 107978, 79617, 162039, 193465, 48925, 12164,
    267669, 158934, 12069, 147253, 105308, 46741, 80652, 189656, 143034, 167086, 50524, 13130,
    201205, 170409, 105602, 132727, 112880, 294006, 12138, 53854, 101553, 320581, 11031, 112334,
    70855, 80453, 140114, 28762, 299172, 193972, 197567, 39917, 163585, 322239, 338067, 408602,
    64191, 261370, 292447, 97594, 109720, 200267, 116726, 223291, 82411, 301797, 235737, 163361,
    13314, 304077, 259185, 186719, 294538, 325784, 143222, 226890, 117647, 304736, 115072, 83573,
    55096, 186011, 72554, 200450, 312991, 273215, 282584, 181091, 109039, 139127, 211045, 29218,
    338207, 262302, 116603, 28078, 61705, 35936, 95328, 1404, 10930, 321881, 11489, 115762,
    280361, 79674, 170653, 218177, 29333, 117367, 378820, 357487, 200853, 13935, 35572, 101796,
    279604, 206491, 13952, 180027, 180368, 54504, 95899, 206521, 140241, 147385, 40751, 227811,
    169946, 348608, 142293, 167373, 72240, 304718, 46894, 179463, 167125, 72306, 273380, 117988,
    131739, 117591, 239858, 290910, 181364, 389549, 244045, 229916, 118020, 130765, 388289, 40837,
    221203, 50847, 153263, 300490, 131968, 16865, 153294, 111592, 15394, 180994, 132076, 4674,
    261656, 241139, 84928, 159456, 209263, 98051, 186941, 4777, 248643, 152691, 15627, 151958,
    344256, 101484, 256103, 153381, 304995, 152964, 63801, 284925, 82780, 200696, 3637, 97186,
    16280, 364113, 190584, 250774, 32021, 356850, 392058, 295241, 418686, 295295, 132950, 144761,
    327481, 329705, 321761, 113872, 230397, 423521, 105952, 370739, 188637, 410817, 253052,
    182250, 267275, 395133, 420635, 108513, 378995, 148154, 19397, 87069, 57155, 300957, 227129,
    350537, 214010, 283205, 397463, 210054, 67731, 287569, 235613, 332816, 89774, 352981, 410331,
    382133, 373009, 215336, 155392, 23472, 387185, 419684, 9320, 9408, 260413, 297413, 367206,
    359471, 384274, 300201, 401665, 138215, 148410, 415539, 24764, 77771, 292019, 382418, 419100,
    25255, 345813, 134935, 142600, 252468, 255309, 185303, 249403, 319039, 26328, 217430, 147046]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [69, 26650, 66908, 114, 10049, 27296, 26955, 139071, 157859, 129679, 44726, 53418, 34451, 94190,
    128504, 46052, 11391, 27126, 43866, 27646, 320568, 103169, 45867, 11116, 39590, 163749, 37695,
    28499, 136210, 79100, 140098, 272169, 260905, 53859, 235272, 27503, 189253, 310722, 293945,
    64797, 101578, 300563, 80602, 140330, 123223, 49949, 205849, 64735, 80943, 114940, 340053,
    211854, 311130, 127783, 164104, 268532, 273009, 220878, 26923, 10617, 115608, 280320, 53962,
    150790, 11058, 28737, 255548, 67087, 81768, 350420, 235477, 373559, 40685, 13291, 136502,
    209589, 280376, 226604, 96690, 280808, 302339, 250428, 166840, 15269, 334475, 248973, 105068,
    167200, 168649, 3424, 288228, 255957, 31647, 30637, 196730, 320223, 405786, 273979, 149496,
    400159, 390549, 407694, 358134, 339203, 367967, 240158, 292842, 23667, 276429, 409190, 9442,
    431309, 310086, 358917, 363537, 47994, 363795, 37463, 233472]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [43539, 266316, 34325, 26650, 34353, 48218, 157753, 66908, 166770, 157743, 26955, 10049, 270369,
    44726, 27089, 402485, 34451, 94190, 43866, 199471, 27127, 27296, 27646, 46052, 235255, 260696,
    163749, 79245, 103169, 266538, 115381, 100909, 28540, 140098, 260905, 335519, 136455, 114940,
    136210, 111542, 27503, 64735, 211611, 95983, 3424, 124799, 97247, 53962, 115874, 11058, 44082,
    123223, 49949, 205849, 266501, 217634, 80943, 357773, 96231, 42895, 110007, 30885, 200195,
    164104, 268532, 158182, 175895, 130489, 13291, 136502, 40174, 84468, 273009, 178273, 105052,
    367311, 167566, 113488, 18139, 304655, 30637, 320223, 273979, 149496, 315197, 428534, 339203,
    178890, 276429, 358842, 431309, 307754, 310086, 423544, 363537, 37463, 100566]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [102993, 266316, 157743, 48218, 157753, 37530, 270369, 166770, 44726, 94300, 402485, 26861,
    27127, 163749, 46052, 27522, 241187, 235255, 115381, 79245, 27089, 266501, 217634, 335519,
    311077, 111542, 100909, 300563, 136455, 211611, 101666, 282398, 200195, 177401, 178793,
    164104, 163563, 167566, 3424, 113488, 124799, 220879, 97247, 10617, 115874, 46700, 123223,
    28422, 357773, 114940, 268295, 107357, 104707, 268532, 175895, 130489, 205753, 280376, 40174,
    218224, 147670, 95983, 126099, 123380, 229932, 73413, 212724, 139465, 229941, 218029, 198727,
    130872, 367311, 243950, 167200, 53136, 294386, 85484, 315197, 390549, 399014, 428534, 248096,
    381094, 241106, 49025, 354270, 414870, 384708, 178890, 276429, 307754, 310086, 423544, 168163,
    403858, 429651, 100566]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [102993, 69, 26678, 48218, 27296, 37530, 26908, 402485, 157859, 44559, 46052, 27127, 34451,
    163749, 241187, 39590, 136210, 94190, 320568, 217634, 11756, 115381, 260698, 27295, 158400,
    199345, 11116, 101578, 80602, 140330, 272169, 169531, 101234, 235272, 300563, 140098, 49949,
    79981, 260905, 64735, 48975, 340053, 211854, 164104, 45588, 294386, 220879, 30637, 79100,
    189253, 10617, 68370, 11058, 46700, 68521, 95012, 103382, 136455, 124947, 67087, 311077,
    311130, 62230, 104707, 167310, 235477, 373559, 103686, 280376, 96690, 218224, 280808, 166840,
    290925, 229932, 212724, 139465, 229941, 218029, 198727, 170390, 15269, 248973, 200486, 49198,
    288228, 320104, 31647, 261752, 50376, 282713, 320255, 182156, 390549, 376206, 249659, 407694,
    49025, 240158, 414870, 409190, 203795, 358917, 403858, 269776, 363795, 78700]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [48108, 266316, 37518, 102993, 114814, 157741, 48449, 160676, 37530, 26678, 93922, 48810, 48218,
    26984, 160721, 139340, 109179, 64511, 27127, 10336, 142036, 26910, 69829, 42548, 260698,
    10352, 27295, 157859, 126943, 64492, 10484, 473, 44559, 139927, 52723, 314927, 402485, 205480,
    109357, 115381, 576, 260762, 217634, 46052, 106967, 53609, 10771, 208722, 169565, 310139,
    10750, 351630, 241187, 291472, 11792, 208744, 236365, 10576, 68521, 80602, 79981, 53880,
    290022, 260965, 248802, 111565, 266478, 272346, 54036, 27963, 1367, 49994, 167086, 68370,
    53854, 1525, 206232, 140330, 39556, 280361, 101234, 343376, 166333, 97594, 12130, 61705,
    95328, 30730, 193465, 284656, 80453, 1692, 28578, 12069, 136455, 312628, 143034, 61862,
    268547, 83012, 128876, 294386, 116585, 74031, 262302, 116603, 10617, 300563, 95527, 39623,
    375260, 143014, 288055, 13535, 54109, 46741, 206247, 311077, 35572, 338067, 209123, 180027,
    261192, 164104, 104707, 117450, 175895, 13314, 130224, 31095, 218224, 166840, 117647, 290925,
    118020, 130765, 243856, 229941, 170409, 291672, 125984, 4777, 273215, 167599, 15863, 17406,
    84056, 14645, 330354, 97129, 56222, 188569, 63477, 85484, 200696, 141040, 31932, 123496,
    206833, 152112, 294006, 28070, 320581, 71062, 103322, 357487, 189656, 1901, 61854, 200849,
    193974, 300318, 12407, 81116, 185842, 13935, 163585, 193598, 29671, 2882, 28972, 266736,
    54504, 158633, 12465, 163375, 208277, 243669, 44863, 280376, 35691, 243808, 40204, 280808,
    40815, 117525, 325784, 290881, 226890, 83216, 181364, 83307, 170018, 362052, 43179, 40872,
    105481, 222956, 139465, 218029, 392784, 221203, 300490, 3169, 131968, 65480, 164267, 54622,
    170390, 16865, 317800, 144039, 74540, 84802, 130913, 266795, 200486, 105633, 105668, 4674,
    159418, 186941, 170464, 212369, 159473, 82716, 15627, 179613, 161466, 320104, 261752, 412518,
    164372, 153432, 171007, 331411, 208557, 31827, 51222, 195443, 16239, 364113, 50357, 74121,
    320255, 144786, 98603, 288526, 127138, 248979, 105884, 69272, 431167, 368627, 105952, 311264,
    188637, 315197, 390549, 201897, 56905, 344468, 249659, 19397, 367472, 327591, 300957, 305625,
    19797, 133700, 431323, 148247, 20118, 323247, 213922, 220629, 67731, 323396, 274761, 426850,
    428534, 306837, 348450, 430484, 352981, 410331, 382133, 366167, 248096, 276002, 391885, 41890,
    381094, 49025, 387185, 241804, 99645, 403531, 395851, 276429, 413619, 334298, 60121, 328778,
    393292, 358821, 321814, 342454, 60372, 60454, 121486, 329042, 340615, 179872, 297719, 44533,
    423826, 384274, 301263, 408196, 300201, 168163, 284220, 401743, 216638, 382418, 354598,
    399425, 25255, 350068, 300048, 135593, 239217, 399551, 246950, 205117, 93652, 142656, 266158,
    142693, 355159, 147046, 355180]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 69, 43577, 310125, 10030, 69687, 559, 260649, 100720, 163749, 169531, 79100, 10368, 460,
    10599, 129994, 158065, 136210, 189253, 151062, 235272, 129695, 79079, 49254, 260734, 34696,
    169503, 829, 320568, 100993, 11031, 46700, 39648, 1733, 11116, 79887, 199535, 70149, 136244,
    375973, 115713, 199345, 220367, 348594, 64735, 39664, 211854, 94190, 66376, 45347, 236142,
    377869, 44036, 158400, 12164, 49949, 158934, 247829, 105308, 217924, 303917, 48975, 279604,
    44244, 110183, 67274, 113294, 159456, 139127, 45588, 29218, 3637, 282713, 280310, 29248,
    95012, 112561, 293890, 11435, 150610, 199780, 272169, 64398, 147253, 46141, 193934, 200000,
    200039, 124947, 28762, 198301, 322239, 12420, 220505, 2134, 13952, 180368, 266998, 164088,
    261370, 116726, 226580, 29873, 81604, 96690, 131739, 117591, 163458, 304736, 241064, 244269,
    4316, 4419, 49198, 105688, 241139, 65647, 288228, 56062, 333765, 65745, 102325, 62021, 62034,
    50368, 321761, 113872, 230397, 370739, 420635, 396847, 416363, 57155, 414773, 311758, 146140,
    287569, 332816, 402862, 155392, 240158, 335453, 368823, 414870, 174206, 379839, 9408, 260413,
    260455, 427516, 350649, 246557, 358917, 326416]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 43577, 157753, 186, 10030, 235255, 63585, 166770, 111542, 559, 94300, 43847, 26861, 123049,
    100720, 250102, 10599, 100993, 129994, 45297, 129695, 310166, 829, 79079, 66376, 69889,
    104302, 169503, 136348, 100688, 45347, 460, 34696, 11031, 46700, 150488, 161262, 100909,
    266501, 247965, 79887, 303917, 29218, 280310, 236142, 49901, 377869, 44036, 112561, 150610,
    12164, 158934, 39648, 247829, 147332, 2134, 50524, 109720, 164149, 147385, 163563, 294538,
    139127, 113488, 53789, 268249, 10930, 115874, 48925, 11435, 70855, 1733, 266601, 147253,
    39664, 180400, 211611, 117367, 140114, 124947, 110007, 169671, 220505, 13952, 115024, 180368,
    107357, 261370, 292447, 200267, 163179, 373559, 81604, 372232, 50631, 286963, 95983, 402374,
    117591, 229932, 115072, 50752, 311594, 55096, 130872, 153294, 105575, 15394, 359354, 243950,
    65647, 333765, 65745, 51197, 126396, 48588, 16263, 112880, 393740, 230397, 370739, 410817,
    87069, 57155, 237692, 145713, 391429, 396891, 6752, 416387, 210054, 391311, 389662, 155392,
    392384, 396497, 174023, 386481, 322140, 384595, 414870, 9408, 260413, 186292, 350649, 423544,
    216391, 37462, 217430, 284553]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69, 157753, 166770, 115, 63585, 235255, 123049, 199384, 69771, 64465, 111542, 69974, 26861,
    559, 93991, 70000, 139060, 128499, 10368, 28451, 242127, 169503, 112161, 66376, 103029,
    369525, 104194, 368874, 46700, 45297, 12101, 829, 142058, 199780, 136348, 196417, 188225,
    94766, 107148, 100688, 320566, 52750, 79662, 158934, 199345, 140046, 11316, 136210, 49254,
    186894, 112561, 48619, 266601, 266501, 210760, 136423, 29219, 161262, 199719, 49901, 377871,
    53789, 1378, 101553, 28350, 52865, 1678, 103383, 208244, 303917, 211736, 110007, 147385,
    163563, 72190, 50752, 4427, 55443, 290056, 61991, 45588, 45246, 97341, 27522, 48927, 1212,
    12160, 49981, 1799, 64398, 1865, 211611, 254917, 48975, 196452, 279604, 13952, 180368, 82202,
    164088, 164149, 254522, 140617, 284730, 209576, 105366, 372232, 50631, 286971, 136776, 163458,
    317768, 338115, 311594, 143966, 17952, 4316, 5429, 130872, 65174, 357819, 105575, 243950,
    321297, 209276, 65647, 309211, 171063, 237185, 131297, 102316, 334359, 84070, 113488, 233816,
    65745, 104729, 65767, 48588, 309314, 218653, 393707, 144843, 310571, 393740, 396847, 145446,
    416363, 336009, 391429, 224190, 416387, 230842, 402854, 9408, 9474, 186292, 329026, 48408,
    355260, 423544, 358917, 25014, 175001, 414640, 372158, 37462]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [49212, 39, 26662, 34334, 69, 37542, 10090, 169531, 242127, 169503, 69771, 111542, 368874,
    12101, 163749, 70000, 189516, 107148, 188168, 136210, 69974, 49254, 260734, 52750, 348594,
    199535, 235272, 64512, 94190, 103029, 70149, 44038, 140017, 95012, 158400, 199780, 158934,
    115713, 247829, 136423, 113489, 29219, 280310, 1386, 52865, 11058, 53796, 12160, 272169,
    185779, 220505, 82202, 64189, 164088, 96510, 254522, 38033, 373559, 209576, 372232, 136776,
    143966, 4316, 4427, 113294, 159518, 351089, 233816, 102331, 31915, 124571, 335453, 155784,
    186292, 363400, 318854, 246557, 358917, 372158, 247925, 326416, 391388]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [49212, 39, 266316, 26662, 63067, 26678, 37542, 160676, 37530, 93922, 48810, 69, 45718, 10090,
    69687, 260669, 44568, 69829, 100791, 272142, 10162, 106967, 64687, 260734, 109179, 79100,
    136210, 473, 94380, 26908, 27126, 235272, 27295, 27003, 315972, 45347, 157859, 49254, 44559,
    150289, 94190, 193446, 150525, 163749, 319310, 115381, 39192, 317004, 107861, 634, 34845,
    302489, 277853, 52750, 10368, 460, 269887, 298955, 107805, 317030, 10750, 70149, 46052,
    188168, 199535, 150327, 53854, 169239, 189516, 169531, 42709, 95107, 35139, 11767, 298992,
    280310, 1472, 53796, 272169, 220391, 11756, 150372, 44038, 125705, 80602, 12164, 199780,
    80036, 348594, 247829, 101238, 64721, 29248, 1386, 136410, 290022, 68521, 95012, 193467,
    260905, 84381, 10617, 168451, 71062, 163829, 150874, 52865, 140098, 272346, 140330, 272429,
    1212, 267669, 103382, 95527, 250186, 261133, 178773, 96291, 1982, 13639, 280449, 185779,
    211551, 71318, 199902, 266998, 373559, 208277, 158347, 170018, 300466, 113489, 63800, 141040,
    3637, 200754, 280334, 294006, 68370, 70953, 101578, 29278, 151070, 300563, 36014, 80421,
    39556, 79981, 28578, 115713, 49994, 211757, 81839, 14767, 116195, 185902, 28787, 151426,
    253964, 1996, 126060, 3925, 343929, 211854, 2882, 261194, 315005, 254522, 82411, 348664,
    13314, 81604, 35691, 286678, 31149, 300443, 115054, 241064, 153246, 212724, 229941, 392784,
    17952, 110163, 65480, 31448, 159456, 55911, 170464, 67555, 331720, 179613, 351089, 320104,
    5608, 97129, 29218, 31915, 16239, 123496, 85580, 189949, 282713, 74138, 1099, 28350, 53880,
    11058, 63685, 112561, 158400, 112334, 284656, 70855, 101620, 39648, 260893, 27963, 177019,
    293500, 114987, 194037, 189139, 261342, 116240, 43050, 169623, 185842, 55647, 239570, 220505,
    189163, 180368, 284709, 164088, 164104, 261370, 96510, 54504, 175895, 205753, 209576, 348608,
    130040, 304077, 142293, 201721, 151592, 180648, 185925, 262313, 243808, 286971, 40204, 365494,
    280808, 14364, 218252, 226868, 96757, 143889, 290881, 290925, 118020, 130765, 143299, 46458,
    194174, 348515, 72416, 294338, 139465, 218029, 73536, 329650, 164614, 131968, 326650, 4316,
    164267, 310229, 107158, 4419, 357819, 139484, 310486, 4465, 270411, 110183, 266795, 113294,
    105633, 55900, 294633, 29067, 261704, 4838, 295056, 65643, 209651, 288228, 197505, 159518,
    139127, 261752, 56222, 63477, 104729, 102331, 267188, 281099, 294386, 62021, 50368, 74121,
    262298, 116603, 47374, 323446, 187849, 32638, 128058, 352671, 7134, 124152, 372867, 414191,
    420707, 397990, 428704, 408121, 231232, 110754, 21200, 370876, 370882, 58324, 88741, 330487,
    362989, 172729, 387511, 207415, 253422, 408376, 296843, 395744, 125041, 306694, 275798, 33331,
    203352, 245866, 379628, 163506, 23177, 379644, 240158, 8975, 335453, 276429, 334298, 379839,
    393292, 260455, 340611, 24256, 77243, 384205, 265092, 333239, 44533, 363400, 221832, 318854,
    174742, 246557, 297926, 371038, 342721, 122038, 419100, 350068, 277349, 100252, 406357,
    386408, 366960, 25919, 93652, 372158, 104031, 247925]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [34334, 37518, 260649, 43577, 43557, 78777, 10149, 195203, 111504, 235248, 34639, 79063, 10484,
    108721, 106977, 10295, 248820, 107767, 64512, 310147, 293836, 1183, 70359, 360373, 163063,
    10352, 10420, 686, 1280, 28417, 205431, 27325, 293820, 44677, 49949, 188144, 266568, 166954,
    11792, 36233, 2723, 158334, 167086, 180027, 180627, 4227, 80484, 64778, 272041, 61705, 206232,
    1733, 220347, 180445, 196516, 97492, 340053, 13952, 311130, 2945, 123651, 209589, 140355,
    16470, 14346, 302339, 31197, 273380, 17884, 212300, 54617, 15269, 344139, 362175, 109878,
    201446, 116585, 259627, 124571, 32661, 411973, 416461, 88302, 367730, 214502, 202827, 407303,
    360926, 285872, 264596, 297709, 371459, 25073, 220037]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37518, 260649, 43577, 243486, 53451, 10226, 111506, 129695, 10484, 100720, 39590, 250127,
    107767, 106977, 10352, 79063, 310147, 248820, 360373, 34568, 293836, 236142, 180230, 163063,
    266568, 79887, 107183, 686, 10771, 127391, 229459, 320581, 162039, 11435, 54036, 11792,
    151272, 169902, 72924, 101796, 167086, 180027, 72240, 50847, 412518, 124436, 80484, 61705,
    129994, 49949, 158934, 1733, 220347, 180445, 36233, 101325, 2723, 38249, 340055, 13952, 64189,
    128872, 123651, 273380, 143884, 123748, 4227, 255752, 74536, 132077, 159418, 288119, 206733,
    333765, 201446, 116585, 364113, 119034, 411973, 362870, 416461, 402214, 7336, 381526, 371194,
    352829, 367730, 249225, 260413, 358821, 297709, 134128, 134522, 129303, 142656, 220037,
    147046, 147060]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [34334, 157741, 260649, 78777, 266341, 10149, 111506, 208499, 79063, 260680, 69771, 107183,
    10484, 64512, 150386, 39590, 242127, 150954, 303844, 106977, 69996, 368874, 34989, 360373,
    205431, 10420, 103029, 140017, 11792, 79756, 126943, 70000, 272041, 28206, 167086, 180027,
    136598, 4227, 222072, 208244, 115965, 299381, 272612, 2081, 151375, 84398, 64189, 81410,
    67465, 167373, 54595, 159335, 344139, 186941, 315051, 15763, 201446, 116585, 124571, 172329,
    381522, 352829, 367730, 8417, 59464, 155912, 249225, 197166, 424622, 134453, 134522, 371459,
    175001, 62936, 142658]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [34334, 48112, 43557, 78777, 260649, 111504, 208499, 235248, 79063, 10149, 260680, 108721,
    64512, 205431, 10295, 242127, 150954, 106977, 69996, 310147, 248820, 163063, 100695, 70000,
    686, 140017, 28417, 34989, 360373, 79756, 136598, 27325, 10420, 103029, 27657, 1280, 44677,
    166954, 179324, 350431, 242317, 180627, 17884, 344139, 222072, 109878, 64778, 272041, 64797,
    28436, 180445, 97492, 2037, 2081, 186676, 340055, 151375, 64189, 188435, 81410, 261404, 67465,
    123651, 209589, 54595, 140643, 212300, 258512, 407636, 362175, 315051, 36712, 50281, 201551,
    124571, 362777, 227214, 411973, 384569, 88302, 352829, 154464, 214502, 202827, 89576, 8417,
    231937, 280609, 360926, 366283, 155912, 249225, 197162, 333271, 424622, 351407, 373696,
    142658, 220037, 308786]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [48108, 114814, 266316, 37518, 166770, 48810, 48218, 48449, 127252, 157753, 93983, 199424,
    124491, 100704, 269588, 235255, 160721, 64511, 69829, 270369, 293747, 48509, 27127, 199384,
    142036, 26976, 34427, 247948, 139340, 128571, 10337, 142067, 109199, 161262, 115381, 300212,
    111542, 26861, 94300, 161312, 139831, 266418, 45852, 10724, 150288, 45297, 236318, 235668,
    314927, 369525, 402485, 63984, 402501, 10771, 272324, 43866, 330329, 268035, 115513, 94980,
    236142, 161487, 322432, 139864, 79245, 39093, 53711, 220367, 208732, 266501, 136348, 351630,
    114900, 39449, 369017, 70234, 79887, 11871, 247965, 217634, 241187, 314933, 107909, 150488,
    303901, 829, 11818, 112161, 103142, 129950, 27522, 39556, 266601, 28442, 104496, 52723, 46052,
    104432, 44050, 284656, 12164, 101628, 64398, 46700, 42874, 68391, 28422, 49913, 80453, 45246,
    129932, 11489, 272088, 1367, 377871, 125698, 124577, 12021, 272346, 193465, 64919, 27944,
    294038, 123239, 36031, 28586, 128747, 12221, 115874, 10956, 199731, 299172, 112604, 239758,
    117379, 95005, 108755, 66421, 81007, 180788, 46741, 200057, 357487, 63729, 240483, 304163,
    193972, 101666, 116685, 114940, 143034, 116301, 2804, 14875, 166307, 50511, 200195, 70761,
    49901, 136453, 109622, 211611, 375260, 189656, 200866, 311077, 201582, 140094, 196452, 247164,
    2134, 13952, 52984, 292447, 200267, 319455, 169928, 101831, 158633, 175895, 303184, 13314,
    244299, 304084, 286833, 48927, 124545, 38155, 1901, 40633, 110007, 12407, 211688, 261179,
    209123, 294453, 180368, 107357, 50084, 223291, 272651, 201205, 233702, 163361, 13299, 73150,
    270918, 200385, 74360, 218224, 16488, 117559, 83216, 73345, 15863, 40445, 164729, 237185,
    55470, 206112, 61991, 97142, 327295, 38522, 304995, 200667, 248610, 74575, 200696, 123477,
    84304, 61827, 200849, 116159, 268295, 82918, 112440, 13906, 13935, 48279, 64861, 12440,
    180027, 39753, 185905, 268547, 62298, 209567, 206521, 38033, 40751, 301835, 31095, 273330,
    304317, 193711, 153132, 73276, 290829, 226868, 143819, 378849, 226890, 244045, 282642, 356847,
    31247, 15171, 5363, 96002, 111644, 243856, 50752, 43179, 125881, 109855, 40872, 105481,
    152431, 131923, 217886, 392836, 198727, 149219, 140780, 339686, 83573, 130872, 143990, 153294,
    158736, 117790, 294824, 239724, 36544, 339845, 142382, 170894, 5467, 125984, 281005, 118127,
    167200, 85733, 209276, 84957, 96951, 3375, 195720, 312991, 17186, 273215, 370684, 167566,
    110247, 65647, 288119, 98116, 82716, 15632, 304567, 167599, 29098, 320104, 256103, 351671,
    405274, 364973, 65687, 85216, 15887, 109925, 175846, 208538, 271591, 181562, 117176, 293535,
    55443, 330354, 267167, 84070, 147543, 212691, 261469, 113488, 65745, 188569, 261486, 294386,
    143669, 338207, 117325, 200705, 220879, 181216, 30621, 201540, 153596, 74179, 50411, 327078,
    97247, 200000, 180400, 166252, 71882, 142954, 66506, 50631, 14337, 327271, 136804, 50666,
    143884, 117616, 16606, 117653, 317768, 73413, 176120, 262055, 97867, 311594, 273393, 185969,
    181421, 40969, 82671, 259266, 262124, 313073, 255767, 369144, 107496, 334475, 180687, 137384,
    282200, 180704, 132016, 105575, 359354, 200450, 415021, 117826, 243950, 159418, 111613,
    177295, 144082, 131114, 15631, 132261, 56021, 82742, 322364, 301849, 412516, 97030, 185877,
    139137, 337399, 331411, 331540, 152964, 212133, 201501, 97186, 74159, 230072, 273696, 423636,
    86022, 388315, 282769, 352059, 132911, 18356, 86067, 194413, 86105, 144761, 132985, 389469,
    417822, 196770, 331100, 41420, 368854]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [190839, 430598, 149496, 354201, 144786, 190906, 431331, 295337, 190955, 237265, 392273, 239966,
    369394, 198869, 288526, 244525, 262658, 376145, 400600, 118486, 237374, 327566, 262677,
    353888, 248989, 393740, 300839, 427065, 244557, 247294, 118534, 171687, 5811, 400424, 251044,
    227055, 133274, 404119, 315149, 269711, 230397, 368627, 105922, 105952, 391203, 431346,
    359363, 201805, 416826, 213398, 206935, 256275, 247370, 402008, 402263, 344468, 375489,
    425529, 218818, 258650, 396847, 262997, 139675, 429022, 19397, 133544, 145608, 404226, 57155,
    19590, 383200, 237692, 270480, 57212, 429679, 323168, 259819, 404244, 399705, 141338, 350274,
    423655, 224028, 327667, 148247, 57492, 146051, 356935, 323247, 423666, 126580, 213922, 115276,
    350537, 224252, 207245, 67731, 391311, 389498, 369797, 41586, 134035, 146282, 155207, 313969,
    249922, 360760, 120523, 114469, 248096, 375358, 324300, 373009, 364104, 248132, 367943,
    336503, 120967, 289382, 378218, 413567, 423789, 210300, 375009, 366216, 401538, 396497,
    203446, 23497, 373076, 423328, 354270, 23515, 47649, 289457, 249187, 241804, 353289, 431365,
    373141, 232067, 110994, 192933, 169043, 169067, 33549, 264636, 410445, 367266, 307357, 203724,
    276429, 334298, 184527, 422396, 345525, 9408, 9438, 260413, 297385, 41988, 179787, 186292,
    376840, 343801, 178698, 174354, 361118, 121270, 227492, 374197, 156317, 396634, 353346, 60422,
    291153, 319841, 421431, 193145, 414966, 121396, 400800, 204167, 208418, 347725, 160118,
    220310, 246393, 197448, 24396, 286525, 307729, 234582, 350649, 156605, 77359, 184941, 355250,
    423826, 24531, 417340, 384274, 387423, 257730, 280832, 399337, 77629, 330655, 238576, 401715,
    221863, 121898, 77719, 134471, 111122, 426512, 42219, 219752, 420820, 315957, 388758, 384323,
    430916, 424510, 382418, 414640, 52063, 134746, 285336, 431384, 257914, 176667, 399425, 298134,
    241043, 92481, 25255, 277172, 246744, 240242, 386972, 78310, 176750, 373371, 319183, 405297,
    397425, 142637, 139785, 334834, 146919, 139813, 350180, 122737, 417402, 228965, 254613,
    207975, 26181, 389706, 226370, 146964, 161790, 234969, 48442, 61498, 142693, 401959, 185630,
    429651, 247934, 371878, 415244, 240384, 355180, 100602, 78725]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 43539, 43577, 34325, 34353, 157743, 10030, 48, 78813, 63108, 43847, 109179, 44726, 27089,
    64036, 208486, 27231, 94380, 64536, 42549, 45347, 66376, 26819, 559, 129695, 26803, 279565,
    100720, 10352, 10394, 314908, 34696, 242104, 107090, 303756, 68310, 260696, 100749, 260770,
    34479, 129828, 63187, 399, 10750, 125511, 217505, 302307, 255604, 298922, 260762, 270574,
    49292, 10599, 11031, 42975, 958, 236365, 250102, 284608, 189474, 266538, 247980, 160868,
    100791, 111565, 70798, 28188, 70996, 39046, 53962, 79705, 38961, 1161, 112297, 111521, 114915,
    300293, 100909, 151021, 79804, 280353, 1733, 287446, 287985, 139027, 150814, 112276, 115860,
    163821, 70530, 107978, 53796, 123223, 11510, 71076, 107286, 220795, 71910, 95983, 294538,
    30637, 62051, 70884, 2284, 61705, 136934, 95328, 1404, 161516, 35201, 10930, 321881, 97341,
    320581, 158102, 39547, 115762, 28402, 53750, 11435, 11250, 269915, 150610, 115830, 150922,
    124617, 12069, 3743, 335519, 2304, 188404, 13486, 117367, 311454, 147444, 81745, 13936, 13007,
    311491, 169680, 151337, 108929, 113072, 13130, 261370, 97594, 14087, 163563, 335572, 103732,
    158703, 273007, 229883, 117542, 179480, 117988, 85651, 115072, 102187, 73687, 382935, 252896,
    137511, 56223, 62529, 43306, 124799, 102356, 112880, 322692, 138882, 53945, 64779, 12138,
    268249, 53840, 101553, 35960, 150882, 79617, 44082, 70855, 158934, 104105, 158425, 1750,
    272702, 97368, 140122, 112972, 209047, 39917, 12393, 138769, 301873, 68668, 206491, 50524,
    315713, 2262, 292890, 166333, 82986, 109720, 148994, 140241, 147385, 39774, 130489, 81524,
    80888, 259185, 130617, 181313, 179463, 220519, 168928, 130630, 73292, 273009, 131699, 273380,
    325784, 143222, 229916, 116900, 84724, 292957, 39807, 73597, 73651, 137284, 287220, 170409,
    137341, 381010, 65537, 73747, 105602, 84825, 322019, 367311, 243954, 341137, 83645, 98051,
    212755, 46565, 193815, 159473, 82689, 63443, 161466, 261723, 153389, 97121, 241074, 110338,
    51197, 18139, 132727, 206198, 137767, 41402, 418686, 273979, 374656, 400969, 226979, 419899,
    335750, 352236, 250998, 108495, 230298, 256219, 237492, 370739, 413426, 145228, 315197,
    320845, 425781, 148154, 244872, 19414, 383676, 333806, 195570, 87443, 224200, 355216, 274680,
    333921, 146184, 6752, 220629, 210050, 251542, 323382, 374324, 118932, 134057, 172169, 231903,
    120375, 306837, 403453, 198018, 410331, 382133, 173585, 381094, 272068, 193003, 114632, 23821,
    166633, 349637, 307754, 91530, 378579, 48747, 146317, 401743, 24832, 404727, 284364, 419100,
    270354, 325517, 247613, 26233, 26328, 217430, 26391, 284553, 148627, 100566]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [9994, 160676, 93965, 93922, 66908, 69657, 10049, 26955, 285985, 10139, 460, 69856, 124436,
    53428, 180170, 266457, 53451, 106967, 80022, 136229, 27296, 27503, 27646, 70606, 205857,
    239658, 69687, 125525, 107827, 34568, 199471, 100993, 28540, 46126, 193502, 158032, 11058,
    112561, 150941, 94656, 247829, 147253, 96231, 74256, 576, 280310, 142822, 44036, 28513, 70842,
    112530, 95651, 293891, 112334, 199762, 267669, 81052, 197567, 127783, 167311, 236604, 158182,
    168538, 13291, 293675, 166857, 15394, 178153, 29218, 82798, 220560, 35801, 16290, 124560,
    85895, 295295, 398650, 390551, 213383, 227129, 348486, 332816, 339203, 215336, 155392, 178890,
    138215, 363537, 48082, 331321]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [285613, 45165, 93965, 27064, 26955, 69657, 66908, 10049, 94093, 26738, 180170, 103049, 10758,
    317031, 53451, 107243, 169403, 199471, 49336, 43904, 28540, 79639, 48495, 139075, 106967, 576,
    109249, 100993, 70606, 185749, 140046, 247829, 147253, 96231, 16500, 68368, 11693, 28513,
    70842, 112530, 95651, 28728, 255548, 147303, 81052, 197567, 2784, 167311, 168538, 222645,
    217808, 241239, 256065, 354421, 3162, 140764, 311457, 170088, 164657, 309040, 400646, 136913,
    35801, 124560, 380137, 141146, 171505, 390551, 113978, 348486, 307324, 203909, 47829, 138215,
    277118, 238773, 216738, 66297, 48082, 401936, 353805]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [285613, 45165, 94341, 37530, 10139, 100688, 64146, 26738, 10758, 103049, 69997, 112105, 248831,
    39397, 185749, 157813, 107243, 28540, 48495, 139075, 62180, 109249, 43904, 101078, 150941,
    140046, 147253, 1870, 96231, 211544, 241239, 68370, 11693, 128733, 266478, 43925, 95651,
    158303, 39623, 1705, 49981, 189561, 94656, 148690, 330148, 369125, 292462, 197567, 97461,
    2784, 178793, 236604, 163179, 272887, 217808, 179086, 220543, 151662, 256065, 50745, 164582,
    73631, 167475, 140764, 67277, 311457, 280526, 137452, 273488, 170088, 164657, 334343, 164365,
    400646, 136913, 55555, 97224, 398650, 390549, 113978, 120290, 348486, 380738, 186219, 321814,
    203909, 187993, 238684, 420877, 66297, 48082, 353805, 391388]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [9994, 160676, 93965, 93922, 10401, 69657, 285985, 94341, 10139, 460, 37530, 100688, 53428,
    69856, 180170, 266457, 139075, 100993, 28513, 46126, 193502, 158032, 112561, 205857, 150941,
    289970, 94656, 247829, 147253, 239658, 241239, 576, 70939, 44036, 112530, 95651, 112334,
    199762, 267669, 193957, 81052, 178793, 43068, 164104, 163179, 320038, 280374, 44887, 123380,
    164582, 15394, 273492, 164657, 164365, 3424, 178153, 153553, 82798, 220560, 35801, 410817,
    390549, 213383, 247349, 227129, 120290, 380738, 215336, 207645, 321814, 412327, 174668,
    310086, 419287, 100535]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [39, 285613, 34325, 43579, 34353, 45165, 108710, 48, 208486, 63108, 27231, 27089, 61556, 10265,
    94380, 242104, 42549, 45347, 260696, 94093, 115403, 103049, 79175, 53451, 199196, 100720,
    107090, 314908, 26738, 34696, 114853, 26923, 303756, 27296, 157813, 559, 139976, 103274,
    129695, 34479, 115461, 317031, 222014, 107243, 221347, 42975, 270574, 255604, 125496, 10758,
    695, 284608, 94670, 109440, 287366, 302307, 104194, 248831, 11031, 189474, 69380, 28188,
    26819, 250102, 43904, 79705, 28540, 1694, 150639, 287446, 266536, 247980, 160868, 48495,
    317567, 129749, 39397, 1161, 140046, 11757, 335519, 69889, 100909, 272040, 150814, 112276,
    115860, 101078, 70525, 269915, 123223, 103383, 104097, 330148, 222544, 136934, 95352, 1404,
    107978, 43925, 151021, 79804, 185749, 147303, 139075, 62180, 13936, 67164, 2784, 220505,
    71910, 236604, 220543, 294538, 53945, 53962, 64779, 12130, 2274, 68368, 268249, 53840, 11693,
    260945, 1474, 261022, 95328, 35205, 321881, 97341, 266478, 79617, 48907, 28387, 95651, 158303,
    115830, 158934, 150922, 44810, 124617, 369125, 13478, 311454, 290815, 96231, 285488, 68668,
    116324, 151337, 343377, 113072, 140241, 247689, 147385, 40732, 72063, 360294, 335572, 301614,
    72276, 16500, 73292, 84468, 117542, 95983, 85651, 256065, 102187, 101464, 111592, 161600,
    125961, 84825, 67277, 212755, 46565, 294856, 139127, 15690, 261723, 105223, 105813, 178805,
    68799, 43306, 139027, 142822, 70884, 112504, 158208, 129974, 35960, 115762, 43758, 158425,
    44124, 3790, 117367, 288066, 97368, 197567, 101278, 272579, 303664, 36163, 338067, 169671,
    308968, 206491, 50524, 315713, 2262, 321368, 210980, 109720, 14190, 39774, 17813, 243309,
    266772, 236441, 259185, 217808, 375277, 179086, 124693, 179463, 168928, 176095, 325784,
    105422, 151662, 178273, 112763, 270160, 143951, 348515, 279634, 131949, 222988, 165873,
    170332, 166036, 294576, 73597, 140764, 73651, 41063, 137359, 73747, 250376, 46474, 105602,
    46481, 389169, 243954, 311457, 83645, 53136, 280526, 98051, 137452, 51064, 159473, 82689,
    65616, 170088, 164657, 63443, 153344, 309199, 262174, 18139, 102325, 62529, 48588, 38547,
    400646, 136913, 335688, 161638, 282706, 147948, 41402, 43366, 190738, 198398, 389167, 290970,
    141146, 394457, 335750, 256219, 56812, 221250, 237492, 19012, 262790, 390551, 113978, 320845,
    148148, 62569, 333806, 57190, 195570, 120290, 231903, 306837, 348486, 403453, 129008, 198018,
    403458, 380738, 186219, 90062, 404532, 235194, 155690, 334067, 8917, 215625, 379729, 361382,
    307324, 60087, 232154, 386478, 271915, 166633, 264758, 203909, 207700, 9568, 184868, 60596,
    340397, 184976, 366487, 221844, 187993, 413634, 349961, 129439, 298000, 238684, 277118,
    286577, 301378, 238773, 92437, 325517, 216738, 420877, 363756, 26328, 404850, 66297, 48082,
    208633, 400772, 284553, 148627, 42511, 377291, 61536, 106957, 157605, 411208]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [43539, 44726, 180170, 109179, 26955, 43847, 268022, 157743, 10030, 10101, 260770, 10049,
    279565, 66908, 112105, 68310, 217507, 399, 123068, 312788, 49336, 220097, 10750, 168407,
    70798, 129828, 10394, 111565, 10599, 79639, 112297, 71076, 300293, 317092, 298922, 100791,
    576, 10930, 70842, 39046, 287985, 236365, 261370, 179480, 105750, 10352, 66376, 101553,
    320581, 53796, 70606, 28402, 11435, 28728, 272702, 338233, 116006, 222645, 241239, 354421,
    68696, 137341, 381010, 110338, 380137, 418686, 410936, 295305, 18466, 171505, 244872, 57115,
    383676, 410331, 173585, 401743, 24832, 415556, 240669, 284364, 26391]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [43539, 44726, 180170, 26955, 43847, 268022, 157743, 94415, 303692, 260770, 10101, 108726,
    112105, 66908, 123068, 312788, 49336, 266364, 220097, 285990, 10750, 108373, 300293, 66376,
    226465, 1386, 70798, 79639, 105256, 71076, 298922, 70842, 158132, 11841, 15127, 128499, 10352,
    101553, 1195, 28402, 11435, 95432, 199213, 111351, 272702, 130298, 81661, 13047, 82202,
    351892, 211894, 83454, 68696, 229528, 381010, 190186, 273198, 206056, 85777, 47008, 365474,
    85104, 270612, 159578, 98472, 380137, 418686, 288425, 18466, 171505, 419859, 242944, 213361,
    383676, 370765, 173518, 240669, 38742]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [241178, 180170, 161246, 94415, 268022, 303692, 37530, 64146, 180207, 49511, 10101, 279565,
    161223, 108726, 285990, 303820, 266364, 123068, 169403, 70000, 104127, 1386, 112297, 34537,
    128499, 10352, 39850, 151044, 364365, 128542, 320581, 1195, 108373, 49981, 227851, 199213,
    11841, 293925, 148690, 80060, 111351, 236365, 139103, 15127, 16786, 105750, 270612, 35041,
    11151, 61705, 53789, 1502, 70497, 28369, 70842, 160809, 1705, 95432, 111530, 114915, 130298,
    292462, 68436, 13047, 82202, 101816, 166333, 82997, 82295, 351892, 116006, 53016, 211894,
    273098, 40249, 83454, 164582, 337615, 68696, 229528, 197681, 273198, 85777, 47008, 85104,
    271639, 63477, 311693, 159578, 98472, 288425, 171505, 419859, 213327, 242946, 173518, 326118,
    121080, 381146, 26391]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [43539, 44726, 109179, 10139, 94415, 64146, 100749, 37530, 10030, 10101, 161246, 279565, 108726,
    128499, 399, 68310, 70798, 958, 10394, 111565, 37580, 1386, 129828, 128542, 10750, 163821,
    112297, 71076, 11841, 80060, 139103, 298922, 61705, 70842, 70530, 199213, 148690, 236365,
    261370, 179480, 16786, 270612, 35041, 53789, 95494, 101553, 320581, 28402, 11435, 49981,
    114915, 111351, 292462, 82202, 338233, 159198, 241239, 250436, 164582, 54622, 170409, 137341,
    15390, 193815, 85777, 161466, 418686, 18466, 213327, 145228, 242946, 218881, 244872, 383676,
    370765, 321814, 26391]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [285613, 34325, 45165, 108710, 37530, 62, 115, 109179, 38823, 37674, 10139, 27231, 242104,
    124418, 27089, 161246, 314908, 10265, 26819, 129695, 69974, 157813, 94415, 279565, 260696,
    79175, 129704, 34479, 79033, 161223, 34922, 272009, 100720, 142058, 26738, 26923, 128499,
    221347, 79079, 128542, 70000, 284608, 69997, 64622, 115463, 199196, 108726, 129749, 42695,
    331047, 335485, 270574, 37580, 64146, 104127, 107243, 248837, 364365, 104194, 281566, 247665,
    289970, 211512, 53451, 79007, 559, 250102, 112297, 266536, 111351, 10758, 1386, 103383,
    150639, 104097, 42975, 94656, 140046, 287446, 49482, 302307, 100909, 49981, 199213, 11841,
    148690, 288014, 236365, 53789, 136934, 39397, 28188, 114915, 11757, 335519, 48495, 317566,
    115988, 53962, 35041, 150814, 320581, 196114, 70530, 62109, 95651, 1705, 79804, 293925, 80060,
    62180, 82202, 338237, 71910, 82997, 315005, 69889, 64878, 11693, 1502, 35960, 97341, 163813,
    101078, 266478, 43925, 158303, 124617, 222544, 68549, 109636, 111395, 97461, 299408, 197475,
    199869, 186689, 210980, 38295, 247689, 139103, 72276, 177079, 64779, 43904, 11983, 35205,
    1616, 1453, 1525, 80358, 160809, 2304, 107286, 13478, 117367, 136944, 292462, 139075, 101278,
    314962, 211544, 237062, 67164, 167082, 315713, 108929, 199912, 101816, 113072, 188443, 109720,
    163563, 44862, 236441, 111383, 291022, 159198, 111886, 124693, 136776, 170243, 304399, 368839,
    241239, 164563, 83401, 16786, 73573, 300648, 137359, 389169, 105652, 304877, 320183, 164665,
    15690, 4894, 171007, 54676, 200601, 208557, 16053, 84089, 236968, 16185, 105223, 63477,
    178805, 112514, 158208, 68370, 129974, 147218, 140017, 115830, 44770, 188404, 169822, 81661,
    201560, 97368, 272579, 303664, 80748, 169671, 68668, 68436, 236541, 2111, 206491, 237079,
    343377, 166333, 44196, 351892, 327302, 14190, 109737, 147385, 151523, 72063, 149161, 169946,
    301614, 217703, 331076, 250312, 217808, 16450, 179086, 143790, 261594, 162118, 16500, 143799,
    136795, 117542, 105422, 280111, 178273, 256065, 196182, 212324, 338115, 250436, 211968,
    348515, 273098, 162177, 40249, 137241, 83454, 221203, 186431, 164582, 73597, 73651, 16853,
    54622, 180669, 111592, 137343, 73746, 67277, 280482, 31475, 243954, 341137, 209644, 53136,
    137452, 239731, 110236, 29047, 46532, 351653, 31551, 212755, 131084, 15603, 364413, 335409,
    65616, 170088, 334343, 85777, 63443, 261723, 309199, 206705, 348534, 271639, 153408, 147829,
    282262, 317618, 294657, 140966, 250724, 230028, 291715, 36805, 85391, 335676, 233816, 153553,
    387151, 147575, 55546, 85483, 220560, 55555, 286998, 159578, 5208, 350942, 282706, 218497,
    431209, 98472, 43366, 290970, 305190, 295324, 394457, 223673, 56743, 309357, 392653, 425418,
    220196, 65882, 218881, 310792, 315288, 57186, 195570, 125334, 145812, 19877, 19922, 231903,
    348486, 403453, 249116, 424369, 237964, 198018, 89840, 76239, 155301, 247470, 192559, 326118,
    241106, 231958, 215593, 33483, 121147, 270710, 162751, 386478, 193016, 271915, 166633, 168803,
    264758, 381146, 203909, 349650, 207700, 312567, 361126, 166688, 186854, 307571, 312607,
    174528, 340397, 184976, 187993, 342514, 413634, 216440, 219714, 385923, 349961, 25014, 141527,
    238684, 420192, 249391, 337035, 399528, 229254, 420877, 372158, 26328, 66297, 124349, 400772,
    26391, 281385, 106957, 78718, 411208]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [43579, 115403, 34353, 94093, 64465, 45347, 26803, 100749, 107090, 335503, 222014, 49296, 34696,
    217505, 103274, 268249, 109405, 208486, 125496, 303756, 248831, 2274, 79705, 28540, 1692,
    160868, 10394, 63959, 10750, 112504, 158934, 109440, 161818, 12101, 208521, 255604, 129828,
    50059, 139976, 12130, 53840, 115860, 115661, 369125, 290815, 2466, 163585, 13936, 220505,
    151337, 130489, 266772, 259185, 130615, 220543, 95983, 73611, 17339, 132519, 65708, 30431,
    43306, 107570, 112276, 61705, 11031, 1161, 39547, 123223, 39623, 95432, 288066, 130376, 36163,
    35572, 116349, 82357, 54960, 143124, 73158, 273007, 371608, 73292, 325784, 143863, 15127,
    85651, 45330, 110131, 189779, 270160, 127464, 166036, 294576, 179536, 84825, 311457, 280526,
    96937, 382935, 159473, 82689, 161466, 270612, 262174, 233797, 199962, 117262, 105813, 62529,
    190738, 213327, 242509, 244872, 327636, 207013, 202346, 120290, 306837, 380738, 186219,
    121289, 9568, 221844, 277118, 92437, 325517, 343099, 239394, 48082]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [26587, 69607, 34312, 43579, 63134, 38766, 49511, 115403, 303692, 94093, 34353, 10101, 193340,
    241178, 27296, 114853, 266364, 64546, 109202, 285990, 103274, 248831, 695, 287366, 27689,
    27787, 108808, 70525, 44810, 109440, 236169, 139976, 112504, 2274, 80096, 28540, 70497, 1195,
    108373, 227851, 151044, 13936, 236604, 68696, 115119, 158204, 12130, 11151, 112276, 95352,
    321881, 208244, 288066, 2466, 222055, 376114, 40732, 360294, 266772, 95983, 325784, 15127,
    45330, 339679, 151696, 189779, 187793, 240752, 84825, 117038, 126025, 311457, 30429, 117262,
    327339, 64408, 116585, 62529, 43306, 107570, 262277, 393649, 213327, 380738, 186217, 9568,
    48082]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26587, 69607, 63134, 38766, 193340, 49511, 64465, 303692, 115403, 10101, 26803, 266364, 241178,
    239544, 242113, 344031, 168417, 42615, 27296, 335503, 49139, 285990, 27787, 103035, 79306,
    248831, 108808, 199453, 320566, 300359, 70525, 1195, 64695, 236169, 79689, 158204, 2274,
    80096, 70497, 48611, 227851, 151044, 1328, 66795, 291472, 317106, 115119, 280288, 287963,
    112276, 29269, 28369, 208244, 254894, 2466, 36167, 180579, 177351, 169716, 112470, 82310,
    72014, 82357, 376114, 40732, 140277, 371608, 130640, 15127, 151696, 118069, 68698, 239887,
    311457, 73907, 325750, 304925, 361438, 102277, 140980, 392927, 327339, 64410, 163654, 107570,
    213327, 380738, 186217, 238086, 417990, 393325, 227481, 24190, 121775]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [26587, 69607, 43557, 63134, 52688, 49511, 64465, 241178, 26803, 100749, 335503, 168417, 103035,
    310139, 242113, 42615, 27787, 344031, 217505, 108808, 70525, 64695, 320566, 70939, 66795,
    208521, 236169, 280288, 79689, 80096, 70497, 112530, 151044, 1328, 177351, 178841, 181313,
    187793, 17339, 132519, 3598, 107570, 12130, 61705, 28350, 208244, 1692, 49955, 254894, 2466,
    163585, 337982, 169716, 116349, 82357, 376114, 140277, 371608, 45330, 339679, 229906, 118069,
    68698, 105039, 240752, 381010, 239887, 84825, 261643, 312648, 312165, 102277, 222701, 117262,
    62529, 163654, 202346, 202427, 380738, 186217, 238086, 227481, 24190, 315426, 121775, 135741,
    239394]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [37530, 69657, 48, 115, 109179, 10139, 123049, 208486, 38793, 49242, 64536, 10401, 79007,
    260698, 279565, 142058, 26803, 129704, 100688, 10394, 70000, 49292, 100749, 303756, 49296,
    317004, 109309, 27709, 111565, 272270, 559, 335485, 270574, 217505, 95169, 303820, 42975,
    196417, 188225, 129828, 37580, 103383, 94656, 140046, 148690, 142751, 63959, 266457, 260762,
    10750, 289970, 357205, 310166, 302307, 208744, 288014, 26910, 1472, 1692, 114915, 100942,
    236365, 69000, 112297, 115657, 136423, 260965, 100909, 112530, 11510, 222302, 79705, 61705,
    95107, 280353, 70939, 46126, 95328, 320581, 70530, 266478, 158132, 49981, 80060, 175794,
    81738, 139027, 35041, 53789, 68370, 287244, 1525, 95651, 272428, 139075, 194026, 169680,
    199869, 151337, 82202, 142148, 95502, 96111, 97341, 163813, 163798, 1616, 1161, 39551, 39623,
    109638, 220795, 147444, 61862, 36167, 325014, 211544, 50059, 50524, 315713, 108929, 261192,
    166333, 164104, 243770, 72063, 299238, 44863, 14303, 239658, 181313, 95983, 85651, 124799,
    62051, 107570, 262302, 98402, 70884, 12130, 128733, 290022, 70709, 158425, 54036, 243686,
    2304, 188404, 312628, 311454, 193957, 282398, 282428, 314962, 163585, 35572, 279604, 206491,
    167086, 115024, 178793, 43068, 147385, 82415, 71429, 163563, 140161, 140617, 72203, 130615,
    117497, 124693, 261594, 368847, 117542, 402374, 294538, 143863, 137132, 241239, 151662,
    130761, 229932, 338115, 137260, 44302, 140764, 84802, 84825, 84928, 273492, 382935, 164665,
    164365, 161466, 261723, 309199, 233797, 317618, 200601, 380283, 209363, 131297, 65708, 334359,
    250724, 208557, 16053, 236968, 36805, 29219, 105223, 63477, 3598, 220560, 261896, 16263,
    337391, 63248, 123496, 262277, 152112, 97224, 321881, 150882, 103412, 292462, 169833, 81745,
    12393, 322539, 169671, 68668, 29671, 222850, 82357, 163179, 301797, 96568, 65355, 331076,
    35691, 273007, 217808, 136776, 168928, 341095, 16500, 180875, 117525, 143205, 325784, 45330,
    143270, 31229, 362052, 127462, 270180, 221203, 292957, 164582, 241283, 16786, 73611, 287220,
    54622, 170409, 137308, 309077, 137341, 381010, 108040, 16915, 200486, 66590, 65606, 261643,
    243954, 341137, 151845, 369352, 55878, 4698, 280424, 209644, 113367, 98051, 137452, 309032,
    132170, 83772, 63466, 229795, 4894, 14598, 171007, 152889, 166434, 132519, 140966, 181722,
    64250, 31764, 136901, 317813, 148716, 233816, 228317, 153553, 164792, 74031, 51222, 147575,
    270854, 286998, 166072, 218497, 423060, 431209, 354645, 113612, 137767, 18460, 118351, 400969,
    422549, 197841, 285011, 201772, 427328, 423981, 423986, 145228, 315197, 182250, 56905, 424023,
    404189, 6282, 242509, 283085, 258637, 256390, 218881, 310792, 315288, 114088, 333806, 359594,
    393460, 327644, 148826, 19922, 202346, 325162, 254119, 224200, 355220, 352431, 214022, 220629,
    191413, 32531, 383864, 283219, 374326, 306837, 348450, 403453, 385742, 231915, 249116, 237964,
    198018, 410331, 243006, 382133, 324224, 242604, 381094, 178616, 241106, 387325, 241719,
    235194, 203479, 414002, 387185, 203535, 416670, 318631, 155932, 184373, 121147, 314250,
    366388, 307369, 386478, 207645, 114632, 203862, 349637, 321814, 227481, 425321, 166688,
    121289, 121348, 307525, 307596, 329026, 48408, 91342, 329042, 179911, 340397, 91600, 42084,
    184976, 187993, 390669, 419275, 216440, 219714, 401743, 242893, 431399, 349961, 175001,
    388795, 270354, 134769, 25267, 226115, 93327, 399551, 210613, 404001, 26233, 239394, 419287,
    26391, 425001, 106957, 136179, 93875, 331321, 391388]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 9994, 34325, 157741, 43577, 78813, 93922, 10030, 69856, 94022, 27089, 66376, 43847, 129695,
    64036, 10352, 34696, 94380, 242104, 126943, 205480, 94341, 34479, 42695, 291472, 114886,
    300293, 68310, 10576, 376029, 255604, 70300, 125511, 151021, 39046, 160876, 250102, 11031,
    70996, 70855, 79981, 111521, 11591, 385131, 314908, 123063, 284608, 53796, 71076, 158934,
    29301, 220505, 2274, 28513, 136934, 161516, 195353, 28188, 53750, 48619, 115830, 205857,
    123128, 147253, 109653, 13007, 62216, 288179, 113072, 109720, 2993, 44887, 229916, 115072,
    73687, 400646, 35801, 165896, 112880, 69889, 268249, 1404, 101553, 193502, 206232, 158102,
    112334, 11250, 124617, 12069, 150941, 335519, 107286, 140114, 81052, 112972, 209444, 130376,
    39917, 138769, 311491, 161883, 2262, 177401, 261370, 96491, 247689, 147313, 80888, 272887,
    280374, 147670, 179480, 291658, 170787, 83307, 116900, 384847, 176151, 73651, 131968, 74540,
    73747, 53136, 212755, 46565, 4838, 193815, 252896, 63443, 144235, 309040, 123893, 110338,
    51197, 116585, 244191, 16239, 199996, 351983, 300745, 262503, 418686, 311241, 320255, 233994,
    401000, 287506, 370739, 410817, 213383, 383676, 195570, 309639, 416387, 210050, 396107,
    399014, 173585, 400521, 215336, 203574, 272068, 219493, 291955, 60121, 23821, 166633, 197381,
    412327, 179872, 48747, 168163, 419100, 42342, 325517, 26328, 284553, 78744]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [39, 285613, 34325, 45165, 43579, 161246, 64465, 94022, 27089, 129695, 79175, 27231, 34696,
    115403, 64036, 26819, 199196, 26738, 242104, 94341, 287446, 205480, 69997, 69974, 125511,
    128499, 128542, 115461, 266538, 157813, 64146, 222014, 63187, 10265, 248831, 284608, 958,
    255604, 70300, 111351, 94415, 34479, 68310, 250102, 39397, 71076, 48495, 128, 314908, 129749,
    10758, 151021, 160868, 124418, 42760, 104194, 53962, 112276, 268249, 11031, 49955, 12101,
    123128, 222544, 186689, 115988, 150814, 2274, 112514, 43904, 53840, 11693, 260945, 1386,
    136934, 11983, 161516, 101078, 28188, 53796, 158303, 1705, 104097, 79804, 11841, 220505,
    71910, 217703, 177079, 170787, 115072, 300648, 304877, 15690, 64779, 101553, 35205, 158102,
    123223, 115830, 124617, 286169, 11757, 335519, 68549, 3790, 117367, 97368, 111395, 209444,
    209047, 130376, 303664, 197571, 161883, 113072, 109720, 28972, 247689, 108955, 130489, 54960,
    301614, 259185, 273344, 220543, 143807, 179480, 178273, 270160, 73651, 73747, 15390, 53136,
    110236, 29047, 212755, 46565, 159473, 170088, 334343, 85777, 63443, 55555, 282706, 43366,
    418686, 320251, 305190, 335750, 425418, 182285, 383676, 195570, 348486, 235064, 173585,
    380738, 186219, 215593, 361382, 291959, 23821, 166633, 264758, 9568, 414607, 141458, 25014,
    238684, 92437, 325517, 420877, 26328, 124349, 284553, 411208]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26587, 69607, 285613, 34325, 157741, 45165, 37674, 64465, 242104, 94022, 161246, 34922, 128542,
    52688, 103035, 38823, 94341, 126943, 331047, 108726, 310139, 10576, 69997, 69974, 53926,
    128499, 64146, 115463, 368874, 64567, 108808, 10758, 70525, 160876, 128, 27231, 94415, 250102,
    293925, 291472, 49482, 314908, 320566, 281566, 160809, 66795, 64695, 139882, 157813, 80096,
    39397, 48619, 49955, 104097, 199213, 211512, 272187, 339679, 247665, 53962, 158303, 101105,
    68436, 186689, 113072, 44196, 188443, 115988, 82294, 217703, 14273, 111383, 371608, 177079,
    278112, 229906, 300648, 105652, 26819, 69889, 64779, 150814, 112514, 43904, 1386, 11983,
    28350, 30730, 62109, 158102, 11251, 103320, 79804, 286169, 136944, 54188, 101278, 303664,
    116349, 199912, 343377, 101816, 117431, 109720, 82997, 247689, 208277, 151545, 143124, 130527,
    280374, 50619, 143807, 136795, 178273, 83274, 5435, 286245, 105039, 73746, 4628, 312648,
    147829, 102277, 282270, 294657, 222701, 84089, 16185, 62514, 116585, 351961, 136913, 50357,
    55555, 55583, 282706, 112880, 362289, 290970, 425418, 20118, 186237, 59729, 215593, 361126,
    361877, 307571, 24190, 312607, 174742, 91773, 232656, 372158, 26328, 400772, 281385, 78744]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [102993, 69, 157741, 10009, 26678, 43598, 139060, 68230, 103035, 69856, 64465, 69771, 64492,
    49320, 64036, 128542, 69974, 293644, 53609, 310139, 205480, 125511, 63585, 242127, 53926,
    93991, 94341, 126943, 42695, 205457, 368874, 64567, 169503, 284608, 94766, 312114, 157813,
    576, 104194, 39046, 64695, 109357, 109437, 94415, 250102, 111521, 114886, 160876, 255604,
    269923, 139882, 320566, 10758, 53825, 158102, 199780, 176006, 169565, 210760, 11316, 291472,
    222544, 53428, 128499, 272009, 186894, 281566, 161516, 195353, 48619, 49955, 286169, 27963,
    66795, 12101, 29827, 43904, 71062, 115949, 79662, 1212, 103320, 49994, 11841, 101105, 248802,
    188443, 109771, 14273, 72190, 169971, 384847, 105668, 212755, 62384, 294657, 149339, 74141,
    165896, 79689, 1378, 193502, 129994, 300563, 53750, 1865, 220402, 111395, 81031, 206247,
    29471, 80748, 185842, 62216, 62259, 208927, 28972, 82997, 82294, 351892, 147313, 284730,
    209576, 67458, 81573, 130527, 50619, 372232, 40204, 143182, 126099, 278112, 290925, 291658,
    229906, 83305, 243844, 125840, 143966, 338243, 139465, 392784, 153273, 131968, 73716, 300648,
    4628, 110236, 304877, 167222, 4838, 85777, 218427, 237177, 325750, 178212, 132571, 102316,
    222701, 97129, 62514, 65767, 116585, 85484, 35801, 50357, 282706, 320255, 305190, 144843,
    369385, 18677, 213249, 401000, 305285, 287506, 425418, 274196, 410090, 414093, 6569, 305575,
    195570, 207013, 336009, 20118, 356720, 76260, 59729, 49025, 284076, 203574, 219493, 291959,
    60121, 168807, 430779, 340863, 210417, 225438, 394981, 156525, 179872, 414599, 174742, 25014,
    405228, 325517, 382595, 266053, 403986, 205117, 372158, 284553, 325619, 78744, 169136]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [26587, 69607, 126918, 66874, 166770, 62, 108710, 43557, 127248, 157753, 100704, 269590, 124418,
    123049, 69974, 129704, 64465, 26910, 79175, 139827, 142044, 26803, 128499, 128542, 300,
    199443, 10139, 285630, 69835, 157813, 280288, 104332, 37580, 103035, 26738, 142058, 272009,
    34933, 38955, 272284, 48876, 242113, 150327, 320566, 369525, 10758, 281566, 45910, 79306,
    95169, 335503, 335485, 222565, 27709, 385410, 357205, 46004, 64695, 79894, 188225, 344031,
    369017, 168417, 316017, 317566, 48269, 70241, 37998, 49139, 293970, 104399, 66795, 220367,
    61616, 136348, 70939, 108808, 70525, 103383, 291472, 11391, 43904, 28234, 11251, 125698, 1453,
    36027, 28436, 64398, 79689, 95332, 124591, 80358, 79639, 112297, 66979, 1212, 12160, 199780,
    49955, 49981, 70530, 49901, 1386, 35087, 115874, 129893, 115830, 28578, 70761, 1367, 68370,
    97341, 163813, 70953, 80602, 1678, 95502, 28665, 266478, 193467, 70558, 1502, 136447, 39869,
    97368, 38155, 292462, 80748, 115024, 67410, 188443, 38293, 185905, 314997, 82294, 376114,
    282442, 151518, 367319, 200389, 130546, 44867, 16450, 159198, 368847, 16500, 46900, 290819,
    85628, 151662, 97790, 239887, 4442, 118082, 125986, 66590, 243950, 31503, 136453, 66421,
    244200, 169822, 220402, 222033, 211611, 143014, 109636, 196480, 169833, 142898, 101278,
    314962, 142931, 279336, 68668, 285513, 209123, 2804, 177351, 50059, 13952, 237079, 160844,
    52832, 50511, 279306, 116349, 199893, 201117, 62259, 71399, 164088, 164106, 112470, 268551,
    71935, 304022, 351892, 83030, 82357, 147385, 125743, 116746, 163563, 163361, 140161, 266759,
    97621, 67458, 160931, 304084, 239848, 294539, 105422, 137111, 236785, 378842, 126120, 115050,
    180906, 190079, 339679, 84561, 291658, 137181, 130746, 159249, 300648, 5435, 118069, 65174,
    201248, 73746, 161585, 16915, 170894, 359358, 294613, 5509, 255940, 243954, 369567, 62384,
    325750, 140966, 255973, 200601, 261815, 123870, 41260, 288350, 344204, 147860, 326380, 65747,
    143675, 118167, 84178, 16319, 279435, 50391, 63248, 356717, 107570, 282706, 107265, 1865,
    12609, 80990, 149052, 13531, 293200, 294154, 61854, 254917, 368895, 209470, 158463, 54269,
    13716, 250654, 222618, 159021, 74290, 104672, 81996, 3938, 383292, 81297, 13890, 160826,
    158329, 185774, 211544, 240750, 35572, 261179, 299408, 197475, 337982, 206491, 199869, 194067,
    81454, 151523, 299246, 101439, 39789, 130027, 335588, 160956, 217808, 371608, 378849, 127095,
    228286, 181665, 54622, 130848, 74540, 304826, 200486, 344139, 117120, 312648, 54676, 109041,
    31764, 131297, 139137, 294694, 331542, 51153, 222701, 153524, 31878, 299308, 62514, 65767,
    346796, 97168, 158872, 103868, 132727, 131435, 74561, 200696, 136913, 270854, 227884, 286998,
    74141, 50411, 166072, 112898, 269978, 81784, 194026, 229632, 378053, 71618, 67101, 320635,
    188321, 71286, 28850, 168888, 68598, 151117, 185829, 96568, 108962, 48978, 250407, 40135,
    73309, 16525, 140676, 31229, 142382, 143413, 362007, 312757, 102277, 325059, 293535, 380283,
    147843, 291715, 82752, 206175, 36840, 200736, 166479, 74164, 74179, 305059, 218497, 230072,
    431209, 230092, 400391, 126442, 321459, 369599, 222416, 348801, 417689, 407980, 300745,
    282795, 284975, 311223, 247268, 389469, 378864, 147958, 267915, 425418, 19049, 424002, 19063,
    244712, 424023, 262908, 19797, 333826, 19828, 274519, 57352, 182571, 396877, 399705, 188751,
    288784, 395150, 213775, 333891, 202427, 394598, 138117, 374297, 283161, 274663, 133912, 32459,
    263433, 358125, 332164]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [214022, 414137, 220629, 370771, 198974, 188774, 412740, 283357, 425814, 360554, 32638, 119042,
    405436, 87845, 372767, 224377, 286297, 224392, 426738, 87918, 87933, 274909, 179145, 364213,
    20857, 128031, 372769, 198306, 323529, 296374, 227279, 408905, 415180, 110696, 245388, 420048,
    260078, 58218, 88396, 88401, 384587, 332456, 7383, 338635, 424123, 88526, 410779, 325395,
    231351, 420963, 318344, 249922, 155301, 120523, 99367, 178586, 321225, 314078, 155334, 238035,
    238063, 220718, 186237, 354727, 33439, 429267, 59729, 241106, 378218, 264542, 423779, 396497,
    355073, 353233, 342205, 318589, 387185, 215593, 345456, 51719, 281845, 343919, 215953, 156264,
    23922, 246287, 121225, 227481, 423420, 47712, 340849, 289637, 394981, 418056, 174421, 99801,
    186854, 398404, 232359, 204167, 48385, 410532, 264939, 208418, 264951, 339555, 24238, 174528,
    186879, 193264, 265032, 314331, 286507, 197448, 24396, 121603, 351349, 246446, 399324, 423824,
    284191, 114756, 216303, 386625, 176601, 385868, 91738, 307903, 174742, 249297, 91807, 168163,
    77633, 390449, 318898, 232656, 216440, 401725, 246563, 297916, 91887, 401743, 134471, 238621,
    356530, 424034, 431414, 386146, 142600, 122326, 25477, 255309, 92624, 255552, 238938, 204651,
    373751, 238989, 78500, 301476, 122433, 93175, 343021, 419137, 337035, 126887, 122613, 146881,
    135713, 431430, 135741, 370603, 350798, 93446, 217238, 226234, 93595, 389700, 241932, 175531,
    314784, 93681, 100488, 333653, 372158, 411808, 26391, 147033, 317294, 333710, 226424, 136183,
    404873, 157725]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [102993, 266316, 26678, 69, 69657, 48449, 37530, 48218, 157741, 109179, 115381, 139060, 94124,
    64511, 27127, 161246, 26711, 124491, 10201, 199384, 115, 260669, 301599, 94415, 63585, 160721,
    38793, 161262, 63959, 100749, 70000, 43598, 10401, 252727, 139340, 94980, 10162, 49254,
    128571, 402485, 37765, 180230, 368874, 161487, 93991, 70317, 403186, 28206, 236365, 199424,
    402501, 109309, 53825, 331600, 361418, 312114, 303901, 314927, 310139, 101628, 217593, 217634,
    559, 46126, 80453, 266501, 11316, 368296, 53926, 104432, 151018, 151044, 49994, 46052, 248802,
    1525, 11510, 1692, 128745, 269955, 64536, 272088, 80096, 28350, 272346, 160809, 208820,
    104496, 35041, 35097, 320581, 140017, 210760, 80060, 130527, 111385, 180859, 294657, 61991,
    17607, 201540, 53789, 27944, 46700, 39551, 10956, 284656, 299125, 2304, 188404, 13471, 111395,
    80757, 42896, 169888, 167277, 226771, 48975, 187689, 108929, 101841, 44863, 331076, 161838,
    14273, 50631, 40204, 181313, 73276, 166840, 261600, 143270, 196183, 153294, 30002, 105039,
    381010, 4628, 341136, 17339, 152881, 132468, 209363, 64250, 331411, 212691, 149339, 261859,
    36805, 97129, 113488, 63477, 212133, 48588, 220560, 16263, 128733, 1616, 101071, 300563,
    140330, 79662, 103320, 81031, 193957, 357487, 189656, 1901, 97400, 311077, 61862, 36167,
    128641, 71572, 222784, 52944, 339657, 211688, 163585, 361566, 175876, 164076, 67186, 286866,
    40751, 142295, 259249, 72203, 54984, 248270, 136776, 180875, 152280, 84506, 273008, 14385,
    50707, 278120, 83216, 229906, 158736, 137343, 180687, 67258, 377572, 159418, 36607, 171007,
    181722, 186038, 237185, 102316, 334359, 233816, 294386, 51222, 38547, 347857, 208307, 153596,
    105922, 234043, 249015, 312288, 365654, 209768, 241464, 87311, 148247, 325162, 57492, 274630,
    274641, 391429, 224190, 126580, 213922, 332177, 32531, 374326, 230850, 364476, 227176, 153714,
    420270, 362839, 368970, 227190, 355865, 291764, 263712, 67793, 388514, 21146, 154376, 393504,
    348450, 403453, 249116, 411061, 76260, 375358, 324290, 289382, 284076, 203574, 431365, 215686,
    431451, 402965, 303443, 321133, 257601, 425321, 361877, 307571, 121436, 184832, 156601, 77359,
    184941, 340397, 91600, 100073, 324541, 45085, 242893, 342608, 246579, 400253, 93327, 382595,
    93652, 247027, 407541, 142693, 157508, 355180, 106957]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [48108, 10009, 157774, 48810, 93983, 26976, 208486, 49242, 10337, 247948, 235255, 302307, 69933,
    10724, 52723, 109357, 49320, 115513, 129932, 94341, 331047, 10750, 42615, 66936, 111565,
    39093, 10771, 46792, 55470, 45588, 12130, 161516, 158102, 115949, 39556, 1799, 266601, 53711,
    208722, 116685, 117379, 235716, 29827, 164792, 158000, 79705, 61705, 11983, 193502, 70709,
    150877, 11436, 27963, 112604, 54188, 140604, 200866, 29471, 196452, 14875, 279604, 29671,
    117431, 168538, 140617, 65355, 31095, 226611, 143182, 137132, 130872, 65188, 108040, 321297,
    105668, 118127, 178212, 153495, 337399, 55443, 330354, 304995, 195443, 206847, 105952, 288576,
    410090, 202346, 391311, 306837, 231937, 155914, 184373, 66017, 210417, 225438, 121348, 307596,
    108223, 156525, 156588, 373371, 403986, 404001]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [285613, 301745, 48509, 79079, 235255, 26976, 45165, 239544, 27787, 247948, 10337, 270730,
    10724, 34922, 269887, 112161, 69997, 115463, 27231, 161377, 317547, 11714, 302307, 109357,
    108726, 260148, 63984, 104097, 52723, 147198, 252751, 66925, 242104, 123095, 115513, 331047,
    45962, 236169, 288014, 66936, 79161, 79486, 150814, 1328, 73345, 55470, 112514, 189302,
    158132, 61770, 266601, 208732, 211512, 81869, 29671, 166307, 244299, 217839, 308992, 244045,
    83274, 164792, 304995, 30680, 150372, 70585, 12130, 39850, 193502, 294038, 112317, 64919,
    158303, 39556, 158425, 124615, 28422, 53711, 54188, 127070, 200866, 117379, 46792, 409997,
    271558, 270881, 196452, 279604, 294453, 186689, 113072, 71882, 54453, 200267, 139103, 13299,
    217703, 140277, 193711, 341095, 136795, 117616, 31247, 130872, 4419, 132016, 31475, 118127,
    53136, 206762, 337399, 55443, 330364, 267167, 229091, 55555, 150123, 159578, 55583, 105952,
    148092, 202346, 88440, 367733, 231903, 238086, 336523, 184373, 343817, 353346, 121348, 24190,
    400800, 307596, 24413, 47806, 184976, 187993, 373371, 404001, 400772]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [9949]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9949]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [285613, 266316, 63134, 45165, 37530, 69997, 157741, 48509, 115389, 139060, 64511, 139851,
    161246, 79079, 301745, 49511, 52688, 10201, 239544, 78923, 242104, 100821, 115, 111821,
    235255, 199384, 27787, 108726, 301599, 124491, 270369, 161262, 79161, 10226, 94415, 34922,
    43636, 123095, 780, 270734, 42615, 10337, 34537, 199424, 38823, 252751, 139340, 64622, 10724,
    161487, 289970, 128554, 252735, 10162, 115463, 10570, 45746, 11714, 26819, 70000, 559, 260148,
    331047, 79486, 63984, 45962, 199213, 52723, 66936, 320581, 101628, 322454, 288014, 11649,
    27231, 63585, 64686, 150814, 211512, 331608, 147198, 236365, 169409, 26707, 217505, 189302,
    128733, 294038, 80453, 189132, 108273, 115513, 80096, 129974, 236169, 28206, 128571, 104432,
    147218, 70497, 112530, 272346, 160809, 151044, 266601, 150546, 80060, 226823, 43866, 49913,
    1616, 1525, 129950, 1705, 44770, 1328, 208732, 67164, 196452, 169724, 17775, 109720, 111385,
    50645, 212300, 261998, 55470, 112514, 140017, 39397, 112317, 95651, 104765, 39556, 227851,
    199731, 61770, 188404, 111395, 196507, 46792, 169888, 163991, 166307, 101816, 210982, 54453,
    270093, 139103, 66506, 169946, 217705, 331076, 405699, 50631, 140383, 136776, 194124, 153132,
    73276, 136804, 280111, 311600, 261600, 178273, 143270, 31247, 196182, 153294, 4419, 105652,
    53136, 171003, 85248, 294657, 132468, 206762, 320680, 85303, 330364, 239908, 267167, 304995,
    337911, 272090, 53789, 39850, 27944, 28188, 150882, 46700, 162039, 169596, 64919, 10956,
    208244, 299125, 158425, 124615, 28422, 2304, 107286, 13478, 254894, 311454, 193957, 294060,
    54188, 193972, 303664, 61860, 130404, 36167, 117379, 205738, 320467, 13795, 211688, 226771,
    169671, 68436, 279604, 29687, 186689, 167082, 378806, 108929, 82202, 113072, 338237, 200267,
    304050, 223304, 151545, 13299, 12584, 140277, 72203, 360501, 180875, 130670, 166840, 226890,
    112742, 317106, 117653, 68698, 281046, 43211, 105039, 137343, 288317, 339845, 180704, 132016,
    83589, 105621, 46481, 201286, 35729, 209644, 118127, 15887, 312165, 97030, 132440, 56485,
    17412, 346289, 282270, 237185, 64248, 144400, 84089, 36805, 85391, 84107, 161628, 63477,
    294386, 48588, 85483, 351961, 55555, 159578, 163654, 218625, 18356, 196770, 354201, 312288,
    365654, 431354, 220196, 311292, 375489, 334939, 335998, 341629, 352559, 325962, 330469,
    356980, 161061, 291764, 365916, 88440, 75621, 367733, 346368, 231903, 403453, 360760, 227461,
    240107, 238086, 401538, 414449, 269295, 121147, 312567, 343815, 204115, 307575, 378548,
    404568, 340397, 424235, 121775, 280832, 330655, 187993, 146317, 242893, 423453, 259933,
    426512, 325578, 298581, 359728, 382595, 61277, 343105, 383353, 205083, 239395, 400772]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69, 109179, 48218, 314908, 100749, 285990, 160721, 161377, 48449, 247948, 402501, 139864,
    42808, 53926, 368874, 180230, 48495, 66925, 310139, 186894, 104097, 303901, 46052, 217634,
    181313, 10401, 69889, 150372, 107243, 53711, 169571, 244299, 117616, 212483, 341137, 17339,
    105223, 178805, 330329, 45246, 35960, 28350, 35097, 39551, 1692, 79804, 128745, 136944,
    200866, 167277, 291638, 177278, 74318, 270881, 163585, 361566, 40073, 67186, 73052, 208277,
    291592, 136599, 236441, 193711, 36437, 40797, 136795, 130872, 30002, 84806, 111592, 381010,
    61962, 181722, 186038, 102316, 337399, 55443, 236968, 30680, 430600, 230416, 393504, 186217,
    353346, 312607, 184941, 318868, 247027]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [48108, 109179, 38766, 66324, 314908, 285990, 37674, 37596, 303692, 247665, 100720, 247948,
    107243, 48449, 27296, 402501, 236142, 139864, 217634, 53394, 303901, 302307, 38905, 48495,
    46052, 42808, 300359, 104598, 199566, 2551, 44862, 244299, 115119, 171103, 392919, 178805,
    330329, 35867, 112276, 45246, 101086, 43921, 79974, 104097, 200866, 54192, 343377, 40073,
    82372, 223291, 247689, 211556, 301614, 136599, 236441, 36437, 212483, 113239, 111592, 270932,
    137359, 153416, 361438, 97090, 208297, 327339, 236968, 206145, 64410, 410928, 430600, 89840,
    186217, 417990, 276257, 353301, 393325, 353346, 312607, 184941, 426123]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9949]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9949]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9949]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9949]
private theorem eq55 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [48, 69, 34334, 102993, 266316, 48810, 26678, 37542, 260669, 100704, 94384, 10149, 198, 280288,
    199438, 300, 260680, 136210, 64536, 64512, 139827, 103029, 61679, 266457, 139340, 69974,
    26910, 125511, 136229, 53428, 44559, 100754, 10368, 70000, 107183, 422, 69856, 126943, 111565,
    211459, 103222, 277853, 104194, 260773, 310137, 129153, 189457, 320566, 242127, 368874,
    109327, 147213, 236378, 150327, 28469, 68370, 35936, 161516, 123239, 151018, 95012, 12160,
    115826, 151044, 150386, 634, 320145, 46126, 11316, 28147, 28206, 27513, 71062, 290018, 140017,
    195353, 103393, 28350, 29278, 27963, 70649, 94670, 79987, 210760, 205645, 272408, 290007,
    289950, 28013, 53750, 169565, 11867, 27993, 52723, 142081, 129762, 27764, 1472, 1386, 140330,
    1212, 199345, 63617, 243581, 287985, 217634, 163063, 12101, 269923, 385410, 79689, 139027,
    42874, 272088, 287244, 168451, 39869, 1280, 1302, 266478, 189516, 29248, 1121, 36014, 79662,
    284656, 95527, 368296, 1692, 1799, 129893, 12021, 169239, 125680, 150897, 80602, 286833,
    95550, 28578, 310867, 299381, 400867, 163926, 193582, 54876, 177351, 361566, 44190, 164088,
    166999, 195856, 357745, 104584, 193934, 46726, 63341, 111395, 344219, 2436, 228167, 29471,
    13552, 211666, 250186, 261133, 177019, 280980, 115965, 378296, 163991, 1996, 354746, 187087,
    43981, 55602, 43996, 211811, 164028, 339657, 169623, 261179, 2081, 350431, 343376, 164104,
    164125, 266736, 209567, 109735, 243770, 163375, 54580, 14273, 167400, 200389, 35691, 200000,
    272444, 124947, 61854, 48333, 64840, 61860, 80748, 304676, 272612, 48975, 338067, 201117,
    82986, 188435, 3036, 315005, 81435, 54889, 38033, 67186, 82415, 169760, 256055, 147313,
    140161, 261404, 243669, 54954, 304084, 73368, 83305, 111644, 384839, 241342, 280135, 319475,
    294338, 131923, 4272, 132099, 167222, 30220, 164665, 288228, 137507, 15674, 229803, 242455,
    126314, 15915, 208538, 14634, 178212, 15951, 262393, 179112, 102316, 84035, 290056, 16100,
    63477, 233839, 63666, 74031, 47155, 16239, 123496, 286996, 85580, 56256, 64965, 205906, 54109,
    112914, 1901, 3813, 12407, 312951, 185774, 68678, 71935, 351641, 72023, 254522, 125729,
    331061, 209576, 302532, 290175, 123345, 116415, 242928, 123674, 237088, 147465, 303234,
    304316, 217808, 286971, 143182, 40796, 136776, 170243, 14385, 44887, 44244, 190056, 278120,
    290910, 84576, 229906, 130765, 175932, 3075, 40249, 123413, 110149, 55794, 143966, 16756,
    83546, 44312, 4316, 66572, 212071, 357819, 181485, 73793, 67274, 17032, 218063, 385087,
    217892, 67551, 212755, 179569, 152717, 179613, 83772, 56457, 152009, 30281, 18072, 5608,
    15863, 312648, 346075, 15926, 380283, 261815, 424253, 64248, 132565, 212436, 208557, 227857,
    149339, 233816, 124905, 40509, 322843, 170576, 41308, 195443, 35801, 141040, 279433, 206847,
    74121, 152114, 50411, 84296, 138745, 1865, 169615, 95570, 185842, 284730, 226844, 360503,
    310745, 40204, 16450, 16470, 280810, 143194, 143863, 284839, 102003, 181360, 16556, 291658,
    212483, 222898, 117653, 196183, 43179, 262055, 139447, 44263, 222997, 3183, 65480, 159335,
    164267, 56388, 144039, 74540, 309077, 272937, 66821, 4427, 30065, 132020, 16935, 4505, 309104,
    14537, 321297, 194219, 341136, 85739, 229731, 151958, 344256, 273535, 144233, 161466, 40395,
    3522, 50281, 178371, 236931, 31655, 181524, 17354, 109925, 152861, 153495, 164729, 178389,
    56154, 294676, 98298, 261881, 270825, 74012, 129371, 158876, 85521, 85565, 199996, 112898]
private theorem eq56c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [40633, 40751, 226870, 117525, 143819, 168597, 236780, 299513, 167148, 29921, 228360, 55741,
    5429, 180669, 67228, 67258, 53125, 4628, 209644, 206040, 31753, 337399, 85505, 268819, 284978,
    287694, 393707, 410958, 118351, 218665, 322039, 262658, 56669, 408686, 256198, 18829, 396778,
    353919, 145084, 244579, 230344, 400799, 399648, 105922, 234043, 311264, 431470, 335885,
    341507, 331854, 283013, 249024, 213383, 255093, 424023, 410090, 249659, 378981, 274332,
    337461, 244821, 32150, 258633, 196259, 32175, 222087, 262944, 32198, 424258, 19377, 218881,
    133544, 133557, 344557, 414753, 57186, 416778, 423190, 19797, 182540, 110562, 331022, 305687,
    416851, 383705, 415260, 330415, 202273, 424302, 330451, 299628, 57492, 309631, 230680, 57528,
    423666, 221719, 237809, 195593, 32453, 133927, 391709, 210036, 220631, 224252, 207241, 198974,
    423686, 214070, 106232, 283234, 47374, 412740, 416031, 420883, 51287, 352559, 186459, 224377,
    361313, 357310, 309748, 405899, 263658, 187638, 249805, 291785, 411849, 191659, 224598,
    389481, 389268, 57908, 431480, 368713, 229176, 172353, 274989, 254383, 75172, 58018, 106262,
    58075, 119331, 289056, 227335, 414191, 349267, 398855, 172514, 58218, 180062, 411412, 346641,
    75480, 347893, 352829, 424079, 415873, 75652, 296665, 385565, 338720, 275256, 214488, 183366,
    355975, 256932, 398010, 251995, 154464, 330487, 395266, 207338, 269208, 348428, 252048, 41775,
    283526, 380263, 58523, 259847, 386091, 406017, 359430, 337544, 348446, 119739, 188843, 89029,
    376572, 415708, 172962, 183629, 325115, 165144, 183690, 397060, 111492, 290500, 165187,
    275670, 431498, 408376, 396173, 44486, 349326, 125041, 186967, 376636, 374991, 234387, 75854,
    75908, 22474, 176447, 155088, 387305, 110908, 231828, 8258, 89627, 177157, 165250, 8293,
    393504, 237880, 405355, 348450, 331512, 237914, 249116, 406171, 330560, 406199, 367139,
    321225, 215264, 414362, 402854, 186237, 228737, 364104, 427933, 283908, 8417, 264377, 128255,
    316076, 238138, 424445, 411899, 23177, 241637, 90457, 347485, 326174, 416973, 348308, 8750,
    238388, 334056, 59713, 59729, 49025, 231937, 356303, 280609, 163302, 318540, 423318, 215571,
    155690, 276233, 51719, 423328, 8961, 335453, 423360, 155784, 372338, 371744, 203574, 249225,
    192888, 424778, 33493, 99645, 385275, 264619, 387206, 403531, 276411, 174206, 90838, 174249,
    334298, 409197, 320371, 114632, 215885, 246178, 379792, 163325, 69190, 358821, 358843, 156213,
    423407, 343919, 297474, 91118, 203990, 225346, 370234, 340849, 278683, 210417, 211346, 60454,
    414554, 121442, 156441, 165481, 347706, 216136, 340605, 165492, 307673, 366424, 121525,
    176579, 339546, 399981, 417443, 372365, 364034, 265032, 184892, 156588, 388734, 216222,
    384205, 384212, 246432, 386615, 121713, 176995, 184941, 24508, 91600, 361214, 349900, 114756,
    297850, 424490, 297867, 234636, 324541, 280832, 169323, 284220, 401689, 406281, 331261,
    174765, 284253, 297887, 24786, 45085, 134323, 317435, 257794, 428668, 242893, 24914, 414611,
    265274, 381609, 174900, 354296, 374087, 342721, 277064, 315948, 412431, 405375, 125099,
    373683, 299912, 408224, 42309, 298092, 373696, 292769, 326271, 216774, 25255, 394091, 386972,
    350068, 66162, 409830, 431509, 308365, 424574, 265787, 265814, 380951, 420362, 368256, 146796,
    425466, 290763, 142616, 277458, 385354, 414665, 298458, 222380, 319116, 138543, 314739,
    135493, 157400, 377181, 239212, 226083, 298527, 135593, 122514, 25987, 330850, 357416, 141798,
    279097, 391120, 354171, 326994, 93327, 394175, 148930, 377230, 37425, 135841, 403986, 298665,
    234913, 266064, 404001]
private theorem eq56c450 : m56c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0,
  1) c56c450 = m56c450 := by decide +kernel
private noncomputable def c56c900 : List Nat :=
  [374589, 378101, 246950, 138643, 277657, 139266, 386034, 387086, 298750, 234942, 208022, 93696,
    111251, 355157, 148627, 385064, 308786, 359682, 160633, 391388, 413856, 138718]
private theorem eq56c900 : m56c450 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0,
  1) c56c900 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1)
  ((c56c0 ++ c56c450) ++ c56c900) = m56 := (fastChain (fastChain eq56c0 eq56c450) eq56c900)
private noncomputable def c57 : List Nat :=
  [49212, 26662, 63067, 45165, 69657, 9994, 78777, 10009, 127252, 43557, 208499, 10038, 301585,
    208488, 37530, 10084, 205431, 38793, 42576, 266341, 37653, 123080, 283, 272142, 103083, 94073,
    37580, 44568, 94380, 312789, 69848, 128571, 100791, 69996, 79090, 473, 303756, 106967, 260734,
    254, 108721, 127354, 115381, 63959, 298992, 38929, 27003, 94341, 10420, 94190, 38955, 94278,
    49254, 64687, 269887, 45782, 27657, 10617, 96111, 28513, 28083, 35086, 104524, 42709, 11006,
    100662, 37819, 281600, 10909, 49443, 70149, 373907, 319310, 403186, 300261, 169505, 80036,
    187743, 346699, 370654, 44677, 268050, 46052, 64721, 248593, 402509, 10750, 199535, 39015,
    49390, 64070, 115921, 63685, 179237, 80263, 158169, 34989, 46025, 317004, 299081, 199706,
    259244, 188168, 150372, 217484, 109291, 150954, 125705, 1099, 193467, 115713, 3743, 150941,
    104135, 188144, 910, 166946, 35392, 49913, 151070, 158921, 49994, 248802, 52750, 70765, 27944,
    158089, 208759, 208244, 280353, 150553, 71523, 14767, 179324, 158673, 158347, 280310, 95007,
    163813, 103322, 199780, 103382, 39556, 61770, 260893, 35139, 409997, 178773, 348638, 96291,
    1974, 28787, 222784, 177335, 178105, 2037, 373559, 335529, 175895, 301609, 142293, 109954,
    267739, 206138, 136913, 31915, 330005, 272041, 79705, 79715, 193502, 158032, 124577, 52865,
    300563, 158400, 272169, 260905, 311577, 170706, 116195, 211762, 158475, 126060, 261342,
    270796, 96419, 239570, 222836, 220505, 338233, 54504, 140151, 39774, 208277, 130040, 209589,
    14310, 54595, 115054, 83265, 130726, 170018, 300466, 153246, 3118, 3121, 153273, 116971,
    164614, 110163, 64193, 197668, 55911, 222072, 109878, 55255, 170514, 229845, 233939, 212661,
    177474, 325260, 201446, 45588, 110338, 261486, 31878, 63800, 281099, 189949, 74138, 102356,
    124571, 70957, 35222, 150874, 28691, 101620, 79981, 39623, 39648, 11526, 12259, 28436, 194037,
    189139, 108001, 43054, 185779, 101180, 81410, 96510, 272651, 303178, 96586, 81562, 50619,
    262313, 286678, 273331, 300443, 218252, 270136, 153132, 84532, 163188, 73345, 17903, 212300,
    181669, 16606, 386714, 241064, 131820, 143299, 279616, 194174, 226654, 109855, 65061, 317687,
    176151, 72416, 39807, 164592, 326650, 311177, 143990, 253924, 310486, 132008, 108040, 112823,
    30105, 14504, 322019, 49007, 43260, 4619, 49198, 105688, 55179, 105067, 344139, 159470,
    362175, 46557, 38433, 284906, 170464, 188547, 197505, 159518, 338275, 51081, 98189, 315051,
    15763, 261752, 96036, 144365, 416290, 110312, 117887, 65732, 97129, 113489, 104729, 164794,
    68800, 74183, 166072, 357496, 363877, 187849, 214216, 431526, 354045, 128058, 315335, 384569,
    313603, 102639, 385172, 306313, 372867, 172507, 428704, 167871, 88696, 214502, 32964, 254213,
    380686, 348193, 406099, 364758, 431543, 346415, 403353, 33331, 120283, 186268, 428616, 23029,
    379630, 238221, 238255, 163506, 260382, 192638, 336523, 59680, 353211, 271193, 289382, 375009,
    400559, 203479, 413305, 155912, 368984, 366355, 69172, 207628, 339333, 246287, 246291, 339397,
    246383, 340611, 363400, 114774, 424622, 246557, 134453, 356530, 253469, 351407, 282029,
    232820, 277349, 406357, 301511, 25919, 217136, 93249, 149793, 382610, 142658, 185573, 396380,
    404873, 157650]
private theorem eq57 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [48114, 93983, 93922, 66318, 279565, 460, 157828, 64648, 10401, 26803, 49320, 163749, 107827,
    235248, 34845, 109179, 94451, 39192, 235272, 26844, 27325, 107841, 53854, 317088, 150289,
    109484, 129934, 300293, 303901, 45347, 94935, 310147, 10724, 280334, 360373, 94751, 126074,
    151391, 198688, 107805, 70884, 64797, 196133, 70855, 260859, 220391, 79756, 109427, 206446,
    199902, 95814, 180627, 212530, 295056, 72743, 64778, 129985, 101071, 140098, 11250, 29301,
    222182, 70317, 317577, 180445, 211757, 235531, 222813, 320639, 206423, 28933, 62216, 14875,
    340055, 2223, 223584, 292890, 261370, 312888, 348664, 272887, 200359, 180648, 143248, 116980,
    407636, 151759, 55900, 63466, 36712, 97005, 233797, 247143, 322252, 260104, 282713, 381937,
    402069, 292989, 228619, 88302, 75470, 408937, 385569, 202827, 318409, 22269, 89576, 103941,
    431238, 360926, 366283, 215737, 297926, 322166, 135507, 326991, 431566, 370590, 141826, 52466,
    220037]
private theorem eq58 : m57 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [157741, 93983, 48218, 49242, 45718, 142044, 279565, 460, 49320, 10401, 69771, 26803, 291472,
    100749, 163749, 34845, 235272, 107841, 39192, 160721, 300293, 64036, 94451, 308868, 280334,
    220391, 303901, 10162, 45347, 247948, 94935, 10724, 70884, 109427, 151242, 71572, 95814,
    150288, 150830, 11250, 94751, 136423, 79756, 166252, 167086, 292890, 212530, 209363, 36805,
    26738, 281566, 129934, 128733, 70709, 11436, 11510, 29301, 70317, 205669, 48863, 293500,
    320639, 14875, 82202, 312888, 272887, 200359, 294499, 83244, 124729, 116980, 186941, 63466,
    144256, 322244, 148716, 403268, 346586, 385498, 385569, 387511, 253422, 114429, 423752,
    103941, 431238, 281851, 215737, 291989, 422745, 297926, 141826]
private theorem eq59 : m57 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 24 30 m59 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [48110, 157741, 48218, 157776, 157774, 45200, 260698, 27170, 69771, 160721, 64146, 68230,
    142044, 10401, 107841, 291006, 208159, 100749, 70223, 114887, 160682, 128499, 94451, 235447,
    43682, 205669, 11803, 150288, 26711, 64622, 281566, 147218, 101071, 140098, 11436, 136423,
    79756, 166252, 2135, 161838, 107805, 199719, 68478, 129985, 104755, 80452, 53911, 268295,
    40015, 197485, 2223, 82206, 72063, 294499, 170012, 212530, 255789, 186941, 62336, 151913,
    3398, 152794, 144256, 281851, 184511, 134471, 111786, 409526]
private theorem eq60 : m57 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [111272, 157741, 48114, 142044, 69954, 64648, 34517, 157828, 45200, 68230, 64146, 235272, 10401,
    39192, 34845, 27088, 26844, 340519, 42936, 79166, 280334, 70327, 45347, 70223, 38995, 64778,
    158239, 140098, 222562, 126074, 151391, 175715, 101071, 11510, 70317, 94751, 109427, 35319,
    206446, 28924, 72251, 198688, 222955, 62336, 295056, 26711, 68478, 101578, 129985, 150830,
    104755, 80452, 53911, 317577, 150577, 180445, 211757, 114974, 222813, 28933, 162069, 286186,
    71453, 136742, 348664, 161838, 200359, 209206, 294499, 83260, 294563, 320656, 116980, 144256,
    97005, 312165, 98281, 164776, 322252, 72743, 167660, 361666, 402069, 75470, 21483, 360240,
    234356, 248453, 22269, 235389, 405610, 326991]
private theorem eq61 : m57 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62c0 : List Nat :=
  [157741, 114806, 69657, 10009, 48218, 37530, 42615, 10162, 10038, 63101, 64511, 157776, 38793,
    195244, 123080, 252727, 260698, 63959, 26976, 142044, 285630, 160721, 45200, 106967, 93991,
    26711, 279565, 128571, 43598, 38943, 260734, 37580, 69996, 115381, 26738, 64465, 64492, 68230,
    303756, 10139, 94124, 94451, 128499, 37611, 69771, 10401, 27295, 100749, 94341, 150288,
    161262, 150262, 49254, 27127, 11243, 107843, 127354, 335503, 189252, 373541, 258425, 199780,
    39556, 42695, 10909, 284608, 269887, 79500, 27360, 79705, 163798, 303901, 248593, 303831,
    10889, 124577, 140046, 179237, 291472, 46052, 260762, 402509, 169503, 11510, 39880, 208787,
    104496, 259244, 95290, 157859, 205457, 281566, 163813, 208244, 150577, 107148, 272029, 79756,
    64622, 370654, 10617, 61770, 79894, 252752, 217593, 136423, 126950, 205514, 260965, 95328,
    193502, 11058, 11436, 208820, 188225, 205669, 248802, 79273, 193376, 49994, 293970, 150667,
    150372, 10750, 1540, 49903, 261027, 128733, 35222, 293884, 193467, 48619, 101628, 176006,
    28924, 199719, 70939, 35087, 300563, 3743, 129828, 320607, 110007, 71523, 178773, 14767,
    14851, 222832, 187753, 320104, 267739, 45588, 103499, 53825, 52865, 39551, 209438, 311450,
    97368, 293200, 81031, 142220, 254917, 325014, 151242, 116195, 2609, 167277, 71700, 206448,
    166252, 13952, 54504, 142295, 161838, 130527, 72203, 17903, 130913, 381010, 4442, 64193,
    105668, 46998, 4894, 36695, 261752, 152889, 416290, 209363, 177474, 140980, 117887, 325250,
    36805, 164792, 136913, 64891, 103322, 39623, 136455, 2304, 188404, 220402, 375260, 143014,
    357487, 101278, 211736, 71572, 222784, 54143, 13890, 279336, 35572, 299408, 408602, 164076,
    166333, 158569, 50084, 158633, 168538, 335529, 208277, 211557, 223659, 130224, 164477, 81562,
    72190, 14310, 396465, 304703, 50631, 169992, 17944, 65434, 137260, 176151, 153246, 55853,
    54622, 65188, 253924, 310486, 108040, 112823, 244345, 294633, 362175, 272952, 382935, 218372,
    280155, 170464, 176183, 51066, 151913, 66599, 338275, 29098, 153432, 171007, 144365, 18099,
    103819, 299988, 331411, 31827, 97129, 69250, 29219, 104729, 31878, 294386, 62514, 144542,
    51222, 38547, 227886, 228115, 63248, 201531, 226733, 107574, 153596, 39139, 79981, 28436,
    12609, 269978, 193963, 189656, 42993, 36167, 96291, 320639, 280449, 158329, 163585, 197485,
    199869, 82202, 268551, 235477, 128876, 96568, 175895, 223639, 50619, 185925, 372232, 294499,
    243808, 181313, 180875, 140676, 290925, 228286, 181665, 293675, 170018, 50745, 362052, 243844,
    123748, 16781, 292334, 311177, 65174, 377572, 158767, 322019, 49007, 143415, 113367, 186941,
    5581, 3398, 315104, 152766, 51081, 63466, 43292, 309211, 164372, 153392, 17339, 185877, 38488,
    65723, 181608, 85484, 150123, 74179, 197811, 144843, 288526, 127138, 250965, 237346, 427065,
    18766, 423925, 5830, 285009, 398678, 18860, 211194, 105952, 182161, 407031, 390549, 362643,
    145446, 19397, 19522, 331942, 19554, 305575, 47293, 349039, 344678, 310975, 350504, 254119,
    245015, 234223, 391429, 263365, 32531, 374758, 102560, 159643, 338339, 224485, 166097, 391487,
    153866, 403268, 417110, 311322, 88052, 315335, 164891, 344901, 301005, 385498, 275075, 75239,
    367662, 311792, 21146, 271827, 67880, 119674, 183345, 7598, 37114, 429353, 387511, 254213,
    278427, 21971, 99104, 380686, 348193, 58845, 390939, 99168, 33141, 58989, 328208, 289267,
    173162, 423752, 245689, 75773, 411488, 395586, 114436, 99275, 379177, 426850, 120334, 424683,
    120360, 306837, 318465]
private theorem eq62c0 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 4, 1) (1, 0, 1)
  c62c0 = m62c0 := by decide +kernel
private noncomputable def c62c450 : List Nat :=
  [248096, 391887, 59680, 378218, 353233, 342205, 321054, 155912, 281845, 431451, 405570, 37244,
    345480, 375370, 60042, 33549, 276429, 168807, 90964, 162770, 367208, 121178, 321133, 425321,
    333163, 324443, 422745, 121486, 314331, 397308, 232476, 246393, 60680, 340397, 423826, 216303,
    363400, 77552, 174742, 168163, 280268, 111786, 277349, 92894, 406357, 424744, 301511, 61149,
    300048, 419137, 382595, 399551, 357669, 205117, 175508, 411808, 240356, 355180, 353805,
    404873]
private theorem eq62c450 : m62c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 4, 1) (1, 0,
  1) c62c450 = m62 := by decide +kernel
private theorem eq62 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 4, 1) (1, 0, 1)
  (c62c0 ++ c62c450) = m62 := (fastChain eq62c0 eq62c450)
private noncomputable def c63 : List Nat :=
  [48108, 49212, 26662, 160676, 9994, 208488, 93983, 48449, 266341, 45165, 10090, 42548, 94278,
    49242, 109179, 64036, 10420, 10724, 100662, 70149, 114886, 69829, 94380, 49320, 39015, 10629,
    70884, 26803, 11006, 109291, 109427, 94190, 45347, 27586, 79090, 473, 280310, 129934, 11250,
    267669, 272169, 103382, 910, 11763, 48863, 220505, 13205, 31915, 70765, 95007, 12313, 79715,
    49913, 158032, 158089, 299081, 272346, 158400, 115713, 236365, 185779, 322239, 167086, 2993,
    312888, 299463, 272651, 373559, 140151, 209589, 239658, 304299, 54595, 73206, 229883, 83244,
    143299, 46509, 200585, 98189, 315051, 144256, 144287, 322625, 110312, 109954, 322244, 317813,
    113489, 110338, 261486, 74255, 124571, 271193, 289382, 215737, 362024, 207628, 291989, 99850,
    246383, 225579, 301263, 246557, 253469, 175001, 135870, 142658, 124363, 357432]
private theorem eq63 : m62 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [48108, 69607, 26587, 48449, 157753, 157774, 9994, 199384, 166770, 208486, 269588, 49242, 94415,
    128542, 93983, 115, 157813, 109179, 64567, 369525, 109427, 64036, 142058, 10724, 127252,
    235255, 39093, 80453, 26803, 49320, 115513, 129932, 100688, 247948, 158000, 46700, 103383,
    49955, 53926, 236365, 200696, 161487, 53789, 11251, 54036, 220367, 369017, 80757, 29827,
    117120, 61991, 12130, 61705, 163829, 299081, 272346, 64398, 220795, 206247, 311077, 314962,
    12393, 209123, 167086, 180368, 147385, 331076, 105366, 164522, 218252, 50707, 83216, 130872,
    66590, 243950, 64230, 118127, 322625, 237185, 65708, 55443, 330354, 331542, 317813, 113488,
    3598, 48588, 282706, 274196, 262908, 431323, 323247, 224190, 126580, 213922, 385223, 403453,
    178586, 324290, 271193, 184832, 156525, 211364, 225579, 423544, 390669, 266053, 93652, 363755,
    37462, 142693, 331321]
private theorem eq64 : m62 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 24 30 m64 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [48110, 69607, 26587, 26662, 160682, 108710, 45165, 48449, 166770, 157774, 157753, 266341,
    267996, 236, 10084, 250109, 43557, 115, 26803, 109179, 169437, 94415, 157813, 37653, 128542,
    42634, 27231, 70223, 11006, 70241, 66936, 127248, 69672, 79245, 280310, 11251, 53926, 200696,
    94380, 27012, 158000, 229059, 267669, 49955, 269955, 189491, 206274, 209123, 304022, 13205,
    286866, 304624, 61991, 48588, 26818, 69898, 66349, 142058, 68478, 79715, 142167, 150845,
    236365, 38155, 2135, 12454, 282442, 150075, 308992, 360513, 137343, 343863, 66590, 170934,
    117120, 62384, 312757, 113489, 147580, 346796, 74561, 190572, 282706, 138117, 354870, 423779,
    121378, 184832, 134471, 400253, 135815, 93595, 407541, 398269]
private theorem eq65 : m62 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [48110, 160682, 108710, 285606, 26662, 45165, 157774, 78777, 10084, 94278, 208488, 266341,
    169437, 69672, 49242, 64146, 127252, 11117, 66936, 94415, 312789, 10420, 250109, 37653,
    100662, 64036, 128542, 473, 49443, 45922, 26818, 94380, 11006, 373907, 39015, 69835, 158032,
    103382, 46025, 277822, 280310, 64070, 101578, 114919, 112245, 189491, 11803, 27590, 79715,
    150954, 150845, 158400, 49955, 13205, 110312, 26803, 68478, 158000, 125705, 158239, 147218,
    129985, 140098, 272169, 39650, 177390, 209123, 220505, 2135, 170195, 299463, 201172, 338243,
    27012, 69898, 66349, 142058, 95007, 12313, 28238, 163829, 101071, 229059, 104755, 28691,
    53911, 208220, 13535, 142898, 169857, 206274, 303671, 185779, 71399, 272651, 147385, 140151,
    54595, 73206, 40931, 360513, 55124, 170514, 197505, 98189, 315051, 143605, 113489, 29198,
    110338, 170594, 367433, 315768, 56645, 426533, 430824, 415026, 348928, 344565, 19828, 182617,
    336523, 271193, 362024, 77300, 424622, 134471, 253469, 175001, 384360, 135870, 142658, 398269]
private theorem eq66 : m62 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9949]
private theorem eq67 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9949]
private theorem eq68 : m56 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-3, 4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,4,-1) (1,0,1) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,4,-3) (1,0,1) R06.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,4,-3) (1,0,1) R06.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,4,-1) (1,0,1) R06.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done59 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq59
    sp59
private theorem done60 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done57 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,4,3) (1,0,1) R06.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done64 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq64
    sp64
private theorem done65 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done62 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,4,1) (1,0,1) R06.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,4,1) (1,0,1) R06.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (3,0,1) (-3,4,3) (1,0,1) R06.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,0,1) (0,1,0) (1,0,1) R06.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 23 29 dirs23 dirs29 (3,0,1) (0,1,0) (1,0,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo8.R06.PosY
