/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R09Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R09.NegZ
/-- Packed bitset 0 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask0 : Nat := sunMask% [
  "ffffff44f47f4f554ff404ff66666fffffffff04ff262f6ff4042ff404ff5f555f27ff2f66f66f0c15fff4",
  "444f66a62f043c2f8f8e8f64544f04040f441c0ff5441f44464f04f40g152/7f67fcfcf4f67e66f45ef6ff",
  "fffff57c4ff67ee6f45c4dffdc47f7fd7fff5cd4fffffff45d55ff5cf6f65c44f47fc4f6fc74f45f4cfcdf",
  "cffc5cccff5c44f55f75f55e44fffffff64647f2f2b0f22600f31391fffffff75f4ff666e6ff1331ff0217",
  "f7f755f6329ff22f22f20f10fffb8ef60200f20780f2f220f74644f30202f60280ff6222f2f220f2fa40g1",
  "3/2f3f2fabffaf323f2fffffff337fffffffff223f6fffbfbf7fffff233f2f22ff3f273faff33f7f623f2f",
  "ffffffaf3fff777f7f263f3f623f2ff67f6f333f3f223fffffffff4fc47f1ff13f0f802f0f20ffffffff9f",
  "88ff2f7a2f3f11g14/4f092f3ff22f0fb12fff117f6f902f1fb82f8f0f2f4f447f4f466f6f4c2fff002f0f",
  "062g14/44d5f0f010fffffff00200g13/666e6f00800ff4003f5ff55f41091fffffff01110ff0024ff9888",
  "fffffffff0a0fcdcfcf00020f444c4ff4020ff2020f0000g20/22222f2f226fffffff3b22ff2f2a2f22232",
  "ff222ffff77ff232bff23fa2f33333ff223fffbbbbfaebaafbf222f6666ef22222f622a2ff62a2f22222fa",
  "f622fffffff6f667f6f23af622f2f73f33ffffffff363ff6e2a2f62f22ff2263f7ff77febafaf63f22f623",
  "baff2326ff262af667eef6f6a2f666f6ffa222f622a2ff6262f622a3g14/4545fdf131f55111f64305ffff",
  "fff7ff2ff6eff7f441f1ff41fff5f5d5fffffff66f6bf44115ff5135f64141f75b91ffffffffcdfdf44123",
  "f445c5ff4101f55161g13/45445f0ff18f1f11ff8ff88fffffff1119ff272a2f1f8f0ff5447f7f555fffff",
  "ff67f66ff1511ff9c8cf67666f013f0f0f021f45644f05201fc988aff5000f01021f01f22fffffff66767f",
  "2f114f2f322f1131ffffffff1f10ff663a2f00128ff0103f5f555f11191faafabffffffff0904f60101f44",
  "7dcg13/44544fcfdccfff102f00520f801f0fffffff6cf47f2ff32f48f06f98f8ffffffff3bf2ff2efa2ff",
  "ffffffcf47f7ff77fffffff2af26f4cf56ffaf8eff8ff2ff8fc2f0ff22f4cf46f28f02f48f82ffcf03ff8f",
  "f2f0ff02g13/8f8b8f901f0f80220fffffff998affa62a2f91131ff6233fdf57ff812b0ff6f66f80931ff8",
  "8acff4665fc03a0fcf8b8fc44f4fa2f22fc00affff464f8002ff802f0fffffffc4445fcf010f2004ff0824",
  "0ffffffff100ff262a2f08800ff0003f5f555f010f0f2ff32f0019fffffffff1111f01382f8f8a8f44444f",
  "14f40f400a0ff400ff040afff0000fffffff45465f0f010f11515f10f00g13/262b2f00100ff4003f5f555",
  "f010f8f26f32ff0110ff0804f60100ff1380f4f464f64454f08800f40280ff5111fffffff28080fffffff4",
  "444ff0f212f98a8af0f212fffffff1100ff263a2f00002ff2223fff557f010f3f22faaf04f12fffffff600",
  "02ff0382f0f2f2fffffff62a32f4008afffffff6f2aff001f2fffffffccfcdf8ffb9fffffff99f9bffffff",
  "ff9f8ffaefabf88f8fff8ffbfdffdff99f99faefabffffffff8f8dfe8f89f98fc9fffffffccfcdf89f89fc",
  "8f8bffff89f88fa9faff99fffffff6f44ff2f232f8f0f0f1f319fffffff3f00ff2f2a2f9f010fff0ffffff",
  "fff8f0d0faffaaf0f111fff086f6f001f0f380f0f020f6f6e6f0f000f4ffc0fff400f0f020f0f000ffffff",
  "f44445f2f232f0f400f00240fffffff1300ff3f2fff00000ff0203f5f55df8f898fa2f62fcc998ff022ff6",
  "c0f0f20380f0f8f4f44444f00040f40480ff4110ff0460f00010fffffffc4647f8f012f90202fff202ffff",
  "fff9180ffb62b2f84002ff4003fdf557f91193faff2ffa1112ff0006fe0002f80382fbf22afccceef8cafa",
  "fc1882ffc88efc4476ff08fafffffff4f4f5fcfcfcf4f4f4g13/5f6fff7f7f7f4f4f4fff4fffffffff4fff",
  "4f6fff6f5f5f4fff4f4f6fcf5f4f7f4f4f4f4f4f4f4fcfcg11/4f4fcf4f4f4f4f4fffffff6f667fff232fe",
  "4566f60222fffffff5d46ff662a2f4802fff00f3f7f777f510b2f6ff67f43132ff0826f62222f457e6fcf8",
  "aaf44466f60f22fc99aaff4822f40022f42822fffffff45465f0f030f010f0f41f28fffffff1102ff6f2a2",
  "f23020fffffffdfdfdf2f2baf23f22f11f31ff103cf61221f1f3a0f0f032f45c64f01220fc10a0ff7020f0",
  "1023g13/eeeeff8f898fffffff99b99fffffffbb88ffeeaaaf89888ff998ffdffddf89c98ffefeeff8fdcf",
  "fccccfe88aafccb88f8f8a8fcccecfccfdcfd88a8ffc888fd88ag14/45445f0fc11f22623f51711g13/266",
  "a3f41401ffc447f5f5f5f01499fa6f2ff0051ffffffff604f1f447c5f0f421f55575f80cabf40481ff6663",
  "f00f21fcf401fffffffc4f45f8f810fffffffc0a00fffffff9181ffffffff89888ff888bfdfd55f838f0fa",
  "ff22fc0950fff915ff0ff0ff2b80f8f822fc4d44f80800fc0988ff4840f8ff24f80f40fffffffcf445ffff",
  "fff0f000f2f202fffffff1f00ff7f3b3f1f100fff2f3f5f5f5f2f2b2f2ff2ff0f111fff104f6f048f0f380",
  "f8f8aff4f44cf2f222f4f488fff0f0f4ff64g157/54445f5ff55f11041f10244fffffff110cff36ff2f100",
  "40ff4447f5f755f3f2f6f32f62f989daff544fff88c8f103c0ffff60f54644f10040f500c0ff54c4f50160",
  "f55555f"]

/-- Packed bitset 1 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask1 : Nat := sunMask% [
  "ffffff44f45f4f454ff404ff66666ffffffff504ff262e2ff4040ff404ff5f555f27ff2f66f66f0415fff4",
  "044f66262f043c0f8f8e8f44444f04040f440c0ff4040f44464f04f40g151/67e67f4fcf4f67e66f45ef4f",
  "ffffff55c4ff67ee6f45c44ff5c47f5fd5fff5cd4fffffff45d54ff5cf4f65c44f45fc4f4fc64f45f44fcd",
  "fcff45cc4ff5c44f55d75f45c44fffffff64645f2f210f20200f31311fffffff75f4ff666e6f31311ff020",
  "3f7f755f2129ff22f22f20f10fffa8cf60200f20380f2f220f64644f20200f60280ff6222f2f220f2f200g",
  "13/2f3f2faabfaf223f2fffffff333fffffffff223f2ffabfbf7f7f7f233f2f22ff2f223f2ff23f6f623f2",
  "fffffff2f3fff777f7f223f2f623f2ff67f6f333f3f223fffffffff4f447f1ff13f0f002f0f20ffffffff9",
  "f88ff2f2a2f1f11g14/0f092f2ff22f0f112fff117f6f002f0f382f0f0f2f4f446f4f446f4f082fff002f0",
  "f022g14/4445f0f010fffffff00200g13/666e6f00000ff0003f5ff55f01090fffffff00110ff0004fe888",
  "8fffffffff020fcccfcf00000f444c4ff4000ff0020f0000g20/22222f2f222fffffff3322ff262a2f2222",
  "2ff222ff7f777f232bff22f22f33333ff222fffbbbbfaabaaf2f222f66666f22222f622a2ff6222f22222f",
  "2f222fffffff66667f6f232f622f2f73f33fffffff7322ff662a2f62f22ff2223f7f777febabaf62f22f62",
  "332ff2226f62222f667e6f6f222f666f6f62222f622a2ff6222f62222g14/4545f4f111f55111f44301fff",
  "ffff77f2ff667e7f441f1ff41fff5f555fffffff66f23f44111ff5115f64101f55391fffffffccdfdf4410",
  "1f445c5ff4101f44121g13/45445f0ff10f1f11ff89f88fffffff1100ff272a2f0f0f0ff5447f5f555ffff",
  "fff67f66ff1110ff988cf67666f013f0f0f020f45444f01000fc9888ff5000f01020f01f00fffffff66767",
  "f0f110f2f322f1131ffffffff1f10ff263a2f00100ff0103f5f555f11191faafaaffffffff0104f60100f4",
  "47c4g13/44544fcfdccfff100f00120f001f0fffffff4cf47f2ff32f08f02f88f8ffffffff3bf2ff2efa2f",
  "fffffffcf47f7ff77fffffff2af22f4cf56ff8f8ef68ff2ff8f82f0ff22f4cf46f08f02f48f82ffcf02ff8",
  "ff2f0ff02g13/8f8b8f800f0f80220fffffff998affa62a2f91131ff2223fdf57ff810b0fe6f66f80130ff",
  "88acfe4464f803a0f8f8a8fc44f4fa2f22fc00affff464f8002ff800f0fffffff44445f0f010f0000ff002",
  "00ffffffff100ff262a2f00000ff0003f5f555f010f0f2ff22f0011ffffffff71111f00380f8f8a8f44444",
  "f00f00f40080ff400ff0002fff0000fffffff44445f0f010f11111f00f00g13/262a2f00000ff0003f5f55",
  "5f010f0f22f22ff0110ff0004f60000ff0380f4f464f44444f00000f40080ff5111fffffff00000fffffff",
  "44447f0f012f8888af0f202fffffff1100ff262a2f00002ff2223f5f557f010f2f22f22f00f12fffffff60",
  "002ff0382f0f0f2fffffff22222f40082fffffff2f22ff000f2fffffffccfcdf8ff99fffffff99f99fffff",
  "ff99f8ffaefabf88f8fff8ffbfdffddf89f99faafabffffffff8f8dfe8f89f88f89fffffffccfcdf88f89f",
  "c8f89ffff89f88fa9f8ff89fffffff4f44ff2f232f0f0f0f1f311fffffff1f00ff2f2a2f0f000fff0fffff",
  "ffff0f090faffaaf0f110fff004f6f000f0f380f0f020f6f666f0f000f4ff80fff000f0f020f0f000fffff",
  "ff44445f2f232f0f000f00200fffffff1100ff262fff00000ff0003f5f555f89898f22f22f88998ff000ff",
  "600f0f00380f0f0f0f44444f00000f40080ff4000ff0020f00000fffffffc4447f8f012f80002fff202fff",
  "ffff9100ffa62a2f80002ff0003fdf557f91193faff2ff80112ff0006fe0002f80382faf222fccccef888f",
  "afc0082ffc88afc4466ff00f2fffffff4f4f5fcfcfcf4f4f4g13/5f4fff7f7f7f4f4f4fff4f7fffffff4ff",
  "f4f6fff6f4f5f4fff4f4f6f4f4f4f7f4f4f4f4f4f4f4fcfcg11/4f4f4f4f4f4f4f4fffffff66667fff032f",
  "44466f40222fffffff5546ff662a2f4002fff00f3f7f777f410b2f66f66f40132ff0026f62222f447e6fcf",
  "8aaf44466f40f22fc88aaff4022f40022f40022fffffff45465f0f030f010f0f01f20fffffff1102ff272a",
  "2f01020fffffffdfdfdf232b2f23f22f11f31ff1024f61020f0f3a0f0f020f45464f01020f410a0ff5020f",
  "01020g13/eeeeff8f898fffffff99b99fffffff9988ffaeaaaf88888ff888bfdfdddf89898feefeeff8f98",
  "ffccccfe8888f88b88f8f8a8fcccccfccfccfc8888ffc888f888ag14/44445f0f411f22623f11711g13/26",
  "6a3f00401ff4447f5f5f5f01491f22f2ff0051ffffffff604f1f447c5f0f421f55555f00401f40481ff662",
  "3f00f21f0f401fffffffc4f45f8f810fffffff80a00fffffff9180ffffffff88888ff888bfdfd55f818f0f",
  "aff22f80910fff915fe0ff0ff0b80f8f820fc4c44f80800fc0880ff4800f8ff20f80f00fffffff4f445fff",
  "ffff0f000f0f200fffffff1f00ff3f3b3f0f000fff0f3f5f5f5f2f2b2f2ff2ff0f110fff004f6f000f0f38",
  "0f8f8aff4f444f2f222f4f080fff0f0f4ff64g157/54445f5ff54f10040f10240fffffff1104ff36fe2f10",
  "040ff4447f5f555f332f2f32f62f989d8ff444fff88c8f103c0ffff60f54444f10040f500c0ff4444f1006",
  "0f55555f"]

/-- Packed bitset 2 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask2 : Nat := sunMask% [
  "ffffff44f47f4f554ff404ff66666fffffffff04ff262f6ff4042ff404ff5f555f27ff2f66f66f0415fff4",
  "444f66a62f043c2f8f8e8f64544f04040f441c0ff5441f44464f04f40g152/7f67f4fcf4f67e66f45ef6ff",
  "fffff57c4ff67ee6f45c4dff5c47f7fd7fff5cd4fffffff45d55ff5cf6f65c44f47fc4f6fc74f45f4cfcdf",
  "cff45cccff5c44f55f75f55e44fffffff64647f2f2b0f22600f31391fffffff75f4ff666e6ff1331ff0217",
  "f7f755f6329ff22f22f20f10fffb8ef60200f20780f2f220f74644f30202f60280ff6222f2f220f2fa40g1",
  "3/2f3f2fabffaf323f2fffffff337fffffffff223f6fffbfbf7f7fff233f2f22ff3f273faff33f7f623f2f",
  "ffffff2f3fff777f7f263f3f623f2ff67f6f333f3f223fffffffff4f447f1ff13f0f002f0f20ffffffff9f",
  "88ff2f7a2f3f11g14/4f092f3ff22f0f312fff117f6f902f1fb82f0f0f2f4f447f4f466f6f4c2fff002f0f",
  "062g14/44d5f0f010fffffff00200g13/666e6f00000ff4003f5ff55f41091fffffff01110ff0024ff9888",
  "fffffffff0a0fcdcfcf00020f444c4ff4020ff2020f0000g20/22222f2f226fffffff3322ff2f2a2f22232",
  "ff222ffff77ff232bff23fa2f33333ff223fffbbbbfaebaaf3f222f6666ef22222f622a2ff62a2f22222f2",
  "f622fffffff6f667f6f23af622f2f73f33ffffffff363ff662a2f62f22ff2263f7f777febafaf63f22f623",
  "baff2326ff262af667eef6f6a2f666f6ff2222f622a2ff6262f622a3g14/4545f5f131f55111f64305ffff",
  "fff7ff2ff66ff7f441f1ff41fff5f5d5fffffff66f6bf44115ff5135f64141f75b91ffffffffcdfdf44123",
  "f445c5ff4101f55161g13/45445f0ff18f1f11ff8ff88fffffff1119ff272a2f1f0f0ff5447f7f555fffff",
  "ff67f66ff1511ff9c8cf67666f013f0f0f021f45644f05201fc988aff5000f01021f01f22fffffff66767f",
  "2f114f2f322f1131ffffffff1f10ff663a2f00128ff0103f5f555f11191faafabffffffff0104f60101f44",
  "7dcg13/44544fcfdccfff102f00520f001f0fffffff6cf47f2ff32f48f06f98f8ffffffff3bf2ff2efa2ff",
  "ffffffcf47f7ff77fffffff2af26f4cf56ffaf8eff8ff2ff8fc2f0ff22f4cf46f28f02f48f82ffcf03ff8f",
  "f2f0ff02g13/8f8b8f901f0f80220fffffff998affa62a2f91131ff6233fdf57ff812b0ff6f66f80131ff8",
  "8acff4665fc03a0fcf8b8fc44f4fa2f22fc00affff464f8002ff802f0fffffff44445f4f010f2004ff0024",
  "0ffffffff100ff262a2f00000ff0003f5f555f010f0f2ff32f0019fffffffff1111f01382f8f8a8f44444f",
  "14f40f400a0ff400ff040afff0000fffffff45465f0f010f11515f10f00g13/262b2f00100ff4003f5f555",
  "f010f8f26f32ff0110ff0004f60100ff1380f4f464f64454f00800f40280ff5111fffffff20080fffffff4",
  "444ff0f212f98a8af0f212fffffff1100ff263a2f00002ff2223fff557f010f3f22faaf04f12fffffff600",
  "02ff0382f0f2f2fffffff62a32f4008afffffff6f2aff001f2fffffffccfcdf8ffb9fffffff99f9bffffff",
  "ff9f8ffaefabf88f8fff8ffbfdffdff99f99faefabffffffff8f8dfe8f89f98fc9fffffffccfcdf89f89fc",
  "8f8bffff89f88fa9faff99fffffff6f44ff2f232f0f0f0f1f319fffffff3f00ff2f2a2f1f010fff0ffffff",
  "fff0f0d0faffaaf0f111fff086f6f001f0f380f0f020f6f6e6f0f000f4ffc0fff400f0f020f0f000ffffff",
  "f44445f2f232f0f400f00240fffffff1300ff3f2fff00000ff0203f5f55df8f898f22f62fcc998ff022ff6",
  "40f0f20380f0f8f4f44444f00040f40480ff4110ff0460f00010fffffffc4647f8f012f90202fff202ffff",
  "fff9100ffb62b2f84002ff4003fdf557f91193faff2ffa1112ff0006fe0002f80382fbf22afccceef8cafa",
  "fc1882ffc88efc4476ff08fafffffff4f4f5fcfcfcf4f4f4g13/5f6fff7f7f7f4f4f4fff4fffffffff4fff",
  "4f6fff6f5f5f4fff4f4f6fcf5f4f7f4f4f4f4f4f4f4fcfcg11/4f4f4f4f4f4f4f4fffffff6f667fff232f6",
  "4566f60222fffffff5546ff662a2f4002fff00f3f7f777f510b2f6ff67f43132ff0026f62222f457e6fcf8",
  "aaf44466f60f22fc99aaff4822f40022f42822fffffff45465f0f030f010f0f41f28fffffff1102ff672a2",
  "f23020fffffffdfdfdf2f2baf23f22f11f31ff103cf61221f1f3a0f0f032f45c64f01220f410a0ff7020f0",
  "1023g13/eeeeff8f898fffffff99b99fffffffbb88ffeeaaaf89888ff998ffdffddf89c98ffefeeff8fdcf",
  "fccccfe88aafccb88f8f8a8fcccecfccfdcfd88a8ffc888fd88ag14/45445f0f411f22623f51711g13/266",
  "a3f41401ff4447f5f5f5f01499f26f2ff0051ffffffff604f1f447c5f0f421f55575f00cabf40481ff6663",
  "f00f21f4f401fffffffc4f45f8f810fffffffc0a00fffffff9181ffffffff89888ff888bfdfd55f838f0fa",
  "ff22fc0950fff915ff0ff0ff2b80f8f822fc4d44f80800fc0988ff4840f8ff24f80f40fffffff4f445ffff",
  "fff0f000f2f202fffffff1f00ff7f3b3f1f100fff2f3f5f5f5f2f2b2f2ff2ff0f111fff104f6f048f0f380",
  "f8f8aff4f44cf2f222f4f488fff0f0f4ff64g157/54445f5ff55f11041f10244fffffff110cff36ff2f100",
  "40ff4447f5f755f3f2f6f32f62f989daff544fff88c8f103c0ffff60f54644f10040f500c0ff54c4f50160",
  "f55555f"]

/-- Packed bitset 3 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask3 : Nat := sunMask% [
  "fffffffeffffff77fff7feg21/66g34/ef7fff667effffffff67feg11/eg16/efff666effffeeg458/affe",
  "g19/67ffefffbg10/33g16/33fff7fffeg14/77g11/3feffffffffb3g17/eg12/effffeeg16/7effff77g1",
  "6/3g17/37g10/bg11/6g12/efffff6ffff2g449/7fffff73g11/eg20/7f7g35/73ff7fffff7g37/7g159/7",
  "ffffffffbfffffeeffffbffffffff3ffbfffffaffeffeeffffag14/affbg12/efefffff6fffeg19/effeef",
  "fffeef2ffbeg13/7g11/7ffffffffeg44/effffffff7g47/6ffffffff7ff6g16/ebg10/bfffffffffbffbf",
  "fff3bg10/bbg10/3fffffffeffffbffffabefffffffffbg11/7g18/6ffbf32g158/7g11/7fffffffffeg15",
  "/7g12/eg10/7fffefffefffffefffefff7fffffffffefffffff7fe7efffffff7f6eeffff7g29/3fffffeef",
  "ffefefffffff7ff7fff7faff6fe6g15/3ffffeffbeffff3ffffffff7ffffffbg22/67eeefffffff6feafff",
  "fffeffffffffeg29/bfbg29/bffbefbfffffffffbfbffffffffbag25/bg26/7f7fffffffffefffffffbg29",
  "/bg15/afffefffffffff3fefffffff3g35/2fbfef7fffeg19/6fffeffbeg10/bg10/effeeffffeg14/ebff",
  "ffffffeff367ffffffeff77g21/77feeffff7fff376ef7fefeg20/6g23/6g13/efffffffff7ffffeffffff",
  "fffeffeffffefffeffeg34/eef7g158/7fffffff6fffeeffeg20/e2fff6e6fffffbg22/bffeffaffffffff",
  "ef7f7fffffffff7e6g10/bbfffffffef7e2feg14/7ffffff6fffe7ffefffffeg19/e76feg15/7g16/76feg",
  "20/7efefffffffe76fffffffffe76g311/e3g21/bb3g16/bag10/bfffeffbfffff7ffffb3fffffffff2bg1",
  "0/6g10/e2bafffef7ffeff2fffef6g308/7g17/3f3g12/7g20/bg23/3f3fffffffff7ff7g20/7f77ff7ff7",
  "ff"]

/-- Packed bitset 4 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask4 : Nat := sunMask% [
  "g14/77g27/7g41/667fffffffff6ffeg28/eg11/eeg481/6fffffffbg10/b3g17/bg23/7g11/3g605/7fff",
  "ff77g32/7f7g35/73ff7fffff7g197/7g29/7g20/ag17/bg14/efffff6fffeg19/effefffffeeg19/7g122",
  "/6ffffffff7ff6g58/bg19/eg10/bg41/6g164/7g50/eg10/7g21/7g17/7fe7ffffffff7f7efffff7g29/7",
  "g29/effefeeg15/7ffffffffeg43/6ffeg89/bg17/bg64/7g17/bg59/3g82/bg47/bffffffffeff367ffff",
  "ffeff7g23/7fefffff7ffffffff7fefeg44/7g13/efffffffff7g17/eg251/e7g31/effbffffffffeg15/6",
  "g19/eg27/6g35/6feg15/7g17/6g23/efefffffffff7g324/7g23/7g47/7g33/2fffffff7g446/"]

/-- Packed bitset 5 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask5 : Nat := sunMask% [
  "fffffffeffffff77g27/eg37/7fff667fffffffff6g31/eg471/bg30/bg10/77g17/bg22/7g12/3g605/7f",
  "ffff7g71/7g207/7g29/7ffffffffbg104/7g74/7g88/bg29/bbg10/7g18/bg22/7g18/eg164/7g50/eg28",
  "/eg21/7fe7ffffffff7f7eg35/7g29/eg21/7g13/7g15/bg22/effeg107/bfffffffffag25/bg28/7g17/b",
  "g59/3g142/767g33/7feg63/eg13/efffffffff7g29/eg196/7fffffff6g28/eg12/bg28/ag22/7e6g10/b",
  "bg28/7g77/7g23/7g10/e7g886/"]

/-- Packed bitset 6 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask6 : Nat := sunMask% [
  "g14/77g27/6eg36/7fff767fffffffff67g30/eg502/bg11/3g16/bbfff7g19/7g11/3g605/7fffff7g33/",
  "7f7g35/7fff7fffff7g218/bg11/bg17/bg17/bg47/efffffeg20/7g20/eg44/effffffff7g47/6fffffff",
  "f7g19/ebg20/bffbffffbg11/bg24/bffffbbg10/bg30/6g164/7g61/7fffeg13/efff7g17/7fe7fffffff",
  "f7f7efffff7g40/eg12/7ffffffffefeeg15/7g13/7ffffffff7g29/6ffeg89/bg17/bffffffffbg378/6g",
  "23/7g17/eg245/eaffffe6g34/bg12/7g10/e6g83/6g17/7g17/6g23/eg11/7g324/7g56/eg14/7g35/eff",
  "fff7g338/3fbg33/bg23/3g47/"]

/-- Packed bitset 7 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask7 : Nat := sunMask% [
  "g14/77fff7feg21/eeg36/7fff767fffffffff67g30/eg471/bg30/bg10/b3g16/b3fff7g31/3g29/eg12/",
  "effffeeg58/37g10/bg11/7g12/efffff6g454/7fffff7g71/7fff7fffff7g197/7ffffffffbg11/bfffff",
  "fff7g20/bg14/bffbg20/7g53/7g65/effffffff7g149/bg41/6g164/7g65/eg13/efff7g17/7fe7ffffff",
  "ff7f6efffff7g29/bfffffeffffeg12/7g27/3fffffffbfffff3g40/eeg89/bffbg12/bfbffffffffbag25",
  "/bg26/7g11/efffffffbg45/ag13/bfffffffff3g73/eg45/eg12/767g10/7g22/7fefffff7g81/7g234/6",
  "fffeeg23/eag40/bg12/7g10/e6g10/bbg28/7g10/e7g65/7g23/7g10/e7g324/e3g23/7g28/bffffffbff",
  "fff7ffffb3g10/bg24/bfffff7g338/7f7g33/bg23/3f3g12/7g32/"]

/-- Packed bitset 8 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask8 : Nat := sunMask% [
  "fffffffef4ffff57fff57cfffefeg15/eeg10/d9dg21/d17fff445fffffffff4fcg29/4g11/7g160/cg21/",
  "dff5g28/dg11/ddffffcfffffffffeffdg11/7ffffffffcffcfffff5g11/5g16/3ffff77cfffbb9fffffff",
  "f7ff5fffeeeg10/b9fffffffff37fffb2f7fffbf9ffffb9ffffffffb27affffffff7ee6fffffffff228fff",
  "effffbfeg34/ag30/bg11/3fff66g11/33g22/7g10/623g11/bg35/ag41/1g17/1g11/bg11/7g23/ag16/d",
  "dfffff9dfffffffffbbg28/df9fffffffff9fbg10/ddfff99bg32/dffffffdfbfffbbbffbffdg298/5ffff",
  "f3fffdf5g51/6fffffff5fffff5g33/7g29/6766g10/7g23/eg27/67fffffb7ffffbefffffffffe77fffff",
  "ffff7766ffffffffebaffffff6ffffbg15/77ffffff9dfffffffff9bbffffffff5ffffffffbg26/bffbfff",
  "ffffff9f9fffffffff5fdg29/dffbffbg14/6ffffffff7ffdffcg50/7ffbfffff5fffffdg11/cg38/7ff5g",
  "16/bfffdf5fffffbbffffffffdg20/bffffffffbf3bfffff7ffff9fffffdfffffffffefbg11/7g18/6ffef",
  "bbg15/dddffff9dfffdddg44/b9bfffbffbfffb99g14/b9bbg20/dbbbfffdfdg10/dbffffffff454g11/7f",
  "fff8fcg27/dfdffffffffb99fffaffffff99dfffe8g10/77fffffffff76e7ffffffff566cfffff7g20/77f",
  "6fffff7fffffeffffeg18/ag11/bffffffff33ffffbffbfffff3g15/3fag21/beag14/33g29/9fbfffffff",
  "ffdg17/dg10/bbfbffaefbfffffffff8fbffffffffb8feg20/cffaffffffffaafbffbffbffffffff6f66ff",
  "ffffffcfffffffbfffffffff7f7ffffffbg20/bf3fffbffbffff7fffff2fffffffffbffbg29/bffafafff3",
  "ff3g20/cf5cfffeg31/dg14/e6f7fffeddfff667g10/7cg20/666cfffef5fffffffff7fdffffffffdff5ff",
  "ffcdfffcfcg14/ddfdfffeeg11/ddfffffffff7ffffeff7fffddffff7e7fffffffffefcg27/dfdffeeeg15",
  "9/6f6fffff6fffec5ffffaag16/eeg10/99g15/6ffffffb3ffff99g10/d7fffffffff7e6fffffffffdbbff",
  "fffffffefag15/c5g10/e7fffffdg11/dg41/dfffff7g23/7g10/c7g174/eeffffeg10/bfbg15/eeag21/b",
  "7fffa6fffffbfbg14/e67effffffff7777ffffffff62fafffeffffaffbfffff3g11/5ffff85fffffffffag",
  "13/7g16/99g10/9ffffffbfffed5fffff7fffffffff2fbfffffffff6f7fffffffff2b9fffeg11/3fdg296/",
  "5f55fffffffff55ffffffdg27/dddg14/b3f7g20/b13dfffffffff777ffffffffdfbdfffdfdffffffff77d",
  "5ff"]

/-- Packed bitset 9 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask9 : Nat := sunMask% [
  "fffffffeffffff7g28/eg37/7fff667fffffffff6feg346/3g10/bbbg45/efffffbfbffffbbfffffffff2f",
  "afffffffffeg11/23afffeg41/bg30/bg11/7g17/3g22/7g10/6f3g89/7g17/7g23/7g473/7fffffbg71/7",
  "g207/7g19/bbffffffff7ffffffffbg104/7g74/7g88/bbg40/7g27/eg13/7g21/efbg261/7fe7ffffffff",
  "7f7eg26/77f7fffff7g29/ag21/7g13/3g15/bfag21/bfag107/bfffffffffafeg23/bg28/7g77/3ffffff",
  "fffbg35/afbg94/767g11/eg20/e7feg29/7g33/eg23/7g29/efeg32/eg161/7fffffff6g40/bg29/bg22/",
  "7e6g10/bg12/eg16/7g77/7g23/7g10/eg175/eeg15/bfbg15/efbg22/7ffffefffffbfbg14/e6feffffff",
  "ff7777ffffffff62fffffefffffffbg584/"]

/-- Packed bitset 10 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask10 : Nat := sunMask% [
  "fffffffffeg11/eg22/eg35/b7ffffeg12/eg202/eg21/dg44/dffffeg12/dg20/eg44/effffb9g47/7fff",
  "ff9ffffbbg11/ag10/e6g10/bag76/bg29/bg33/6fbg11/bg167/bg11/bg42/bg11/dfffffbg358/bfffdg",
  "101/7g173/7g20/bffffffff5ffffffffbg29/bg11/bg62/7g14/eg53/bg23/eg38/7ff7g28/bbg41/bg10",
  "/bg15/eg37/bg18/dg11/dg53/bfffff9g14/bg74/dg52/bdg26/7fe7ffffffff7ffeg26/7ff7g71/7g56/",
  "7g32/bg41/bfffffbg47/bg28/efffffffffdg26/bg29/bg10/ag45/bfaffffff7g20/cg56/7g10/e7g11/",
  "cg20/effeg17/dffffffffdff5ffffeg21/dfffffffeg30/7g10/e7g11/cg34/eg167/efffeg89/7g25/eg",
  "15/dg11/eg101/eg175/eeffffeg12/bg17/bg35/bg14/effeffffffff7ff7ffffffff6g11/bffbg446/5f",
  "f5g65/7g20/bffdg11/7g26/7ff5ff"]

/-- Packed bitset 11 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask11 : Nat := sunMask% [
  "fffffffeffffff7ffff7feg21/eeg36/7fff767fffffffff6feg29/eg172/eg24/7g46/efffffffffeg23/",
  "effefffff7g183/ag30/bg11/7g16/33g22/7g10/6f3g47/ag59/3g23/7g473/7fffff3g71/7g207/7g20/",
  "bffffffff7ffffffffbg26/bffbg56/bffbg14/7g74/7g119/bg11/bg59/6fffffbg158/7g18/eg46/ag12",
  "/eag10/7g10/76e7ffffffff766efffff7g20/77f6g11/effffeg18/ag29/bfffff3g15/bfag21/beag87/",
  "bfbffaffbfffffffffafbffffffffbafeg23/bg26/7g11/efffffffbg45/bg13/bfffffffffbg35/bfbg81",
  "/eg12/767g11/eg20/67fefffff7g33/eg23/eg23/7ffffeg26/eg33/eg160/7fefffff6fffeeg24/eg63/",
  "7e6g23/eg16/7g10/e7g65/7g23/7g10/e7g174/eeg15/bfbg17/bg22/7ffffefffffbfbg14/e6feffffff",
  "ff7777ffffffff62fafffefffffffbg22/ag60/bfffeg17/afbg21/abbfffeg376/bg23/bg14/7g32/"]

/-- Packed bitset 12 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask12 : Nat := sunMask% [
  "g21/eg22/eg35/b7ffffeg12/eg202/eg71/eg24/7ffffffffeg37/bffffffeg14/7fffffffeeg26/bffff",
  "ffffbffffbbffffffffbffaffffffff7ff6g10/aaffffffffbg97/bg33/6fbg47/eg59/bg47/ag455/bg57",
  "/eg47/7g29/7ff7g62/eg23/eg11/7fe6ffffffffefag66/bg26/bffbg11/bg44/bg17/6g14/eg59/7g17/",
  "eg110/bffbg26/eg257/bfffffafffffffbfffffag21/7fe7ffffffff7feeg65/bg26/bffffffffbg17/bg",
  "113/bffeffbg11/bg11/eg20/effag26/6fefffffffffeg47/bffffffffbg10/ag45/bfafffbffbg74/eg1",
  "3/eg33/eg32/7g11/eg50/eg13/e7g11/eg34/eg161/efffffefffeg89/7g25/eg15/eg11/eg101/eg175/",
  "eeffffeg30/bg26/ag23/effeffffffff7ff7ffffffff6g14/bfffffbg440/7ff7g62/bg23/bg14/7g32/"]

/-- Packed bitset 13 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask13 : Nat := sunMask% [
  "g12/7f776ff6f6g16/66ff66eg33/6ef7fff766efeeffef6e7effffffff667f6fff676ffffffff7f6fffff",
  "fffeeffeg157/efef6fffffffffeg12/7ffefffffefeg19/eg15/ef6fefffefeffeg11/7g17/6effffffff",
  "fefefffffffe6667f2f6fef63f2ffffbbffffffff7ff6ff66ef7fffffffffbfffffffffe33fffeaffff72f",
  "befffbaefeabfef2f7ag16/63effffffff6f6eg25/af7fffefffff3f3fffffffff7g19/bg21/2fffffff3f",
  "ffeg19/7fffff3g23/bg11/eeff3ff77f7ff2g17/eff3fff7f7ff7g29/bffffb3ffffffefffbg11/ef7fff",
  "e76g10/6g177/2f2ffff727fffffff3b62ff6fef7f66ff6ffffbffffffffebfbffffffff3ff3fffaebfffb",
  "ffffaefafffffffffeefefff6f7g19/bffbg160/7f7fffffff7f3f7fffffff7fffff7fff7f7f7f7g33/7f7",
  "fffbfff7g19/3g64/b3g40/3fffffbeg10/b3g11/efffff2g10/7g25/67ffff37ffff2fffff3g11/afffff",
  "f7ffffefffffbg11/bfffffag11/eg29/77g10/eg20/efffff6ff77f7bf7fffffeg44/eafeff6ef7fffafe",
  "fffafffffag19/77ffffffffefeffffffffeg17/bffbeffbffffffff7fffffffbbfafffeff7ffff77g14/b",
  "fb6ffeffefbbf3fffafaeffeg20/7ffff36g10/6fffffffffag154/7ff77fffffff77f3ff37ff7g13/b7bf",
  "7f7f777ffffbfffffffff73fffbffffff7f7ffffbbg10/bbffffffff77777fffbf7g10/7ffffffffbfbbff",
  "fffffff66eff3f7b7ffafaffbf637fffffff3bf2ffb6ff7f776e7ffffbfffffffff37fffbbfaef37f3efff",
  "fffffbfffffffag16/e76g20/affefffffffeeffffeg26/bg27/bfbffbeg11/afaffffffffbafeffffffff",
  "eefefffffbg11/eg20/6fefffefef6fefffff7g27/eg17/7fefffef6fffffffff6fffffff6g11/6fef6g27",
  "/efeg152/6g11/6g19/6fff6fffff7f7g15/7fffffffefffff7effefffffeffeffffefffffffffefeeffff",
  "feg175/ef6fffffffefe6fffffebg11/6fffeeaf7ffe6g16/33g16/3fffffeffefef7fffffffffe66f6g17",
  "/efffffffefbfffffffffe7ff7faf6f6ffffffff7g16/efafffe76f6g13/ef3fefffffffb7fffff32feffb",
  "bg15/e7efefffff6ffffffff7ffeg166/effffffffeafbfffffbg38/ebfbfffefbffeafbffffffffeaffff",
  "fefeg17/bfffffffffeg22/eff67fefe37g11/7fffffffffbbg26/efbf7feffeffefffffffb37fffffffff",
  "baffffffffeg20/7ffffffffeg299/7f667f7fff7f7ffeff3fa67fffffff3f2effffff7fff666g19/bffee",
  "fbfffffff66ffffffff3ffeffffffff7ff66fff377g11/eg13/"]

/-- Packed bitset 14 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask14 : Nat := sunMask% [
  "g14/77fff6feg16/7ffffeeg36/7fff767fffffffffe7g10/77g18/eg502/bg29/3g23/7g342/afffffaff",
  "ffffff3bf3ffffffff67g28/3ff3ffffebffffffffag44/bg160/7g33/7f7g35/7fffffffff7g212/affff",
  "fbg11/bg17/bg17/ag53/eg20/eg11/7ff7fffffeg44/effeff7ff7g47/effffffffeg20/bg20/bffbg38/",
  "bffbfffffbg41/6g164/7g11/7ff7g46/7g12/7g26/7f77g17/7g28/7bfffefag14/3ff3fffeffffff6eg1",
  "5/7ffffbffaff3ff3g57/eg10/eg32/bg29/bffbg14/bffffffffbg53/6g11/eg53/efffff6g17/7g11/eg",
  "198/6g23/efffff7g17/7fffffffefffffffffeg23/eg197/efffffebg16/eaffffe6g34/bg12/7g10/e6g",
  "29/bg53/6g17/7g17/6g23/eg327/efffffffeg53/bfffeffeffefffffffbg11/bfffffffffeg29/eg299/",
  "7g11/7g17/3fbg12/7g20/bg23/3g47/"]

/-- Packed bitset 15 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask15 : Nat := sunMask% [
  "g14/77fff7feg21/eeg36/7fff767fffffffffe7g30/eg172/eg11/eg12/7g56/eg32/6g182/bg31/bg29/",
  "3g23/7g41/eg12/eg64/b7g10/bg11/eg18/6g179/efffffaffffffff3ff3g29/bffffffff3ff3ffffebff",
  "ffffffag44/bg242/7g206/bg11/bg11/bg17/bg104/7g59/7ff7g47/effffffffeg20/bg20/bffbg29/bf",
  "fffffffbffbfffffbg41/6g164/7g101/7f77g17/7g21/6effffffbfffefeffbfefffffffff3bf3fffeg28",
  "/bbfaff3ff3g57/ag43/bg27/bfbffbeg11/afbffffffffbag52/7g11/eg53/efffff6g17/7g11/7g246/7",
  "g238/eefffffebg16/eag40/bg12/7g10/e6g27/eg12/7g77/7g23/7g336/e3g22/bbg28/bfffeffeffeff",
  "fffffb3g10/bg30/7ffffffffeg299/7f7g15/bg11/3f3g33/bfffffbg17/3g14/7g32/"]

/-- Packed bitset 16 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask16 : Nat := sunMask% [
  "g588/af7fffefffffbf7fffffffff7g19/bg21/2fffffff3g23/7g131/bg11/efffffefeg188/7fbfffff3",
  "ffffffff3bf3ff6fffff77g28/3ff3fffbg10/ag41/bffbg170/7fff7g13/7fff7fffff7g35/7fffffff7g",
  "201/7g10/3g17/bffffff7g22/bg80/efffff6fffff7g53/ebffffeffffffbg11/bg40/eg17/bffbeg11/7",
  "fffffffbbfbg11/77g14/bfb7fffffeg40/36g10/7fffffffffbg169/7ff7g21/7f7fff7g58/77fffff7g1",
  "0/7g28/7bfffffbffff77ffffffff3ff3ffbfffff7g23/bfffff3ff3g34/e7g32/efffffeg26/bg29/bffb",
  "g23/bg20/bg38/efefefeg51/7fefffef6g17/6g11/efefeg29/eg152/7g11/7g19/7fffffffff7g17/7g1",
  "3/7g30/efffffeg175/efffffffffefffffffffbg11/6fffffbf7fff7g34/3g10/ef7fffffffffe77f6g17",
  "/efffffffffbg10/7ff7g14/7g42/7g10/7fffff36g31/6ffffffff7ffeg307/efffffefeg53/bfffeffff",
  "fefffffffbg11/bfffffffffeg29/eg299/7fff7f7g13/b77fffffffbfbfffffff7ffff7g44/3g15/efffb",
  "f7g25/"]

/-- Packed bitset 17 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask17 : Nat := sunMask% [
  "g21/eg17/effffeg33/efffffffefffffffffeg11/efffffffeg21/eg163/eg11/eg12/7g56/effeg11/7g",
  "17/6g10/eg10/77fffff7fff77g16/7g30/77fffffffff77g16/7f7g28/7g30/7fffefffffbfbg59/3g23/",
  "7fffff3g48/bg17/eg41/bg16/bg11/efffffeg12/eg185/affffffff3ff2ffffeg21/eg11/3ff3ffffeff",
  "fffffffaffbg10/efffff6g21/bffbg242/7g126/bfffffbeg10/bbg17/ag42/bfffffbfffffbg11/bg17/",
  "bg11/bg80/effffffff7g57/bfeffeffffffbg11/bg31/eg29/bfffbg16/bbfag27/bfbffffffffbbfbg35",
  "/bg11/7fffffffffbg154/7g17/bg19/bg23/bfffbffffff7f7ffffbg11/bg10/7f7g17/7ffffffffbfbg1",
  "8/bfffffaffffefffffffff3ff2g17/bg14/bfffff3ff3g34/eg33/eg32/bg27/bfbffbg12/bfbffffffff",
  "bbg19/bg11/eg28/efffeg59/6g17/6g11/efeg29/eg154/7g59/7g226/ef7g10/7ffffffbg17/bg22/33g",
  "16/3g10/ef7fffffffffef7g27/efbfffffffffe7g58/eg11/bffffffbg41/7g179/bfbfffffbg38/ebfbf",
  "ffffbfffbfbg17/eg50/efffffffebg23/bg26/efbfffeffeffefffffffbg11/baffffffffeg29/eg299/7",
  "g19/bfffffffff3g35/bg23/3g14/7ffffbg27/"]

/-- Packed bitset 18 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask18 : Nat := sunMask% [
  "ffffff66f7ffff77fff7eeg17/6fffeag10/77fff7f77g14/2ef7fff767ffffffffaefeffffffffeeg11/6",
  "3ffff777ffffffffaeg155/7f7ffffefffffffffefeg12/6g27/7g11/7fffff7efffffffffeffeffffffff",
  "f7f7g17/7g10/eg17/3fff66eefffbbbffffffff7ffffffeeefffffffffb7bffffffff637bffaafaffaafb",
  "ffffbbffffffff2afafffffffffefefffffffff22ffff62fff3f3bg32/bfbg33/7fffffaf3g17/3g21/7f7",
  "g11/3g11/7fffag13/eeg10/eeffffag12/afffffbg35/3g17/ag10/66g10/7fffff27ffffa6g170/6feff",
  "fafeaffffffff3ff2ffffeeg20/bffbffaffaff3ff3ffff63ffffffffag11/6f66g10/7fffff6fff7f66ff",
  "bffbg153/6g16/eeg17/eg16/7g11/eeg11/7g10/7g24/6g10/7g17/7777fffff3ffffffffeffaffffffff",
  "3bffffffaag14/7f77ffffffffeffefff3fbfffbebffffffff2bg10/6766g10/affff727ff3b2effaffbff",
  "ffffff77ffffffbbffffffffbbbbg11/bffffbbfffffffff3fbffffffff33bbffbbfbfffffffff3bffffff",
  "fff7g31/bfff3fffffbbbfffffffffeffefffff7ff6ffeg14/3ff6g20/7ff7ffffffffbfffffeg20/eg11/",
  "6g26/bg20/bfff7ffffeafaffffffffbbfag17/3fffff7ffb3fbfffefeffbbfbg14/eag10/e7g19/7fffbf",
  "3ffeag154/6766ffff3fffffffffbafeg16/bg10/7f7ff7f77ffabbfffaefffff3f7fffeag10/bfeffffff",
  "ff66e7fffffffff76ffff737ffffffffeaafffffffff76e6ffffabfffeeeffbfabffffffff3bf3fffebbff",
  "fffffff3f3fffff7ffffffffbeffff36f3g15/afag21/aag15/babfffffffffeffffffffbg23/bg15/bg10",
  "/bbfbffaffafffffffffbfbffffffffbbfeg50/7fefffffffffefffffffbg39/efffffbfffff2fffffffbf",
  "ffffffff2g11/efeg17/efffffafffafafffffffff6666ffffefffffffffeeeeg16/eg10/777ff7f7fffff",
  "ffffeffeffeefffff667ffffffffeffeg21/6fffff677fffe66ffeeg11/77g17/bbffffffffbffbfffffbf",
  "ffffffff773ffff77ffb33bffffffffb3fbfff33fffffffffbg31/bfffff77ffffbg11/7fffffffff6feg1",
  "5/7g19/7fffffffff6fffffefffff7g17/6g11/7f6g17/6fffffffffefefffffffff6f6fffff6fffeeffff",
  "eeeg16/eeg11/7fff7fffff7f7fffffffffeg17/6g11/6e7g16/eefff7f6fffeeefffffffffe7f6fffffff",
  "fe7ffffebfag11/7fffffag20/affbffffffffbbfbfff7f7ffffffffbg11/e7f6fffffffff7fffff7f7g16",
  "6/eeffffe3fffffffffbfbg17/bg10/77ff7f7fff237fffaefaff73f3g14/6efeffffffff7777g10/6ffff",
  "66fffbff2ffefebffffffffeffeffffabffffffffeaabffffffffbbfbg26/afbfffaffaffeaffffffbbfff",
  "ffffffafaffffffffeffefffffffffabffffeffffbffeffaag298/7777fffff7ffffffffbfbg28/777ffff",
  "f7ffffffffbbg22/3bg11/777g10/3ffff77fff7b37ffffffff"]

/-- Packed bitset 19 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask19 : Nat := sunMask% [
  "g14/7ffff7feg21/eeg34/ef7fff767fffffffffefeg202/eg11/eg12/7g46/efffffffffeg32/7g28/3ff",
  "ff7fefffbbbffffffff7ffffffeeg11/7g10/37ffffafffffbfbffffbbffffffff3ffag21/aaffffeg42/b",
  "g41/3g17/3g35/3g30/eg11/effffag83/7g11/7ffffff7g184/eaffffffff7ff7ffffeg24/bffffffff3f",
  "f3ffffebffffffffag13/77g10/7g18/bg242/7g91/ag34/bfffffbeg35/ag27/7g20/bg44/bffbg20/7g5",
  "3/eg206/bfffffeffbffbg47/7ffffffffeg155/6g18/eg18/bg23/bfffag12/eag12/effffffff76e7fff",
  "ffffff76ffffff7fffffffffeafffffffff76fefffffffffefeffffefffffffff7ff7fffeg13/bg14/bfff",
  "ff3ef3g15/afag21/aeg16/ag10/eg60/bfbffag12/bfbffffffffbbfeg52/efffffffffefffffffbg45/b",
  "fffff6fffffffbfffffffff3g13/eg27/bfag47/eg27/effeffeffffff767g11/eg21/7fffffff7g81/7g2",
  "26/efefffff6fffeefffffeeg17/eg33/eg30/e7g27/eg11/e7g10/e7g65/7g23/7g11/7g174/eeg15/bfb",
  "g28/7fffffffff737ffffefefffbfbg14/6efeffffffff7777g15/eg22/effeffffag53/bfffeffaffefff",
  "ffffbbg11/ag22/bg15/eg299/7f77g46/7g15/bg23/3g14/7g32/"]

/-- Packed bitset 20 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask20 : Nat := sunMask% [
  "fffffffff7ffff7ffff7feg21/eg11/77g24/7fff76g10/efeg28/7g10/eg162/eg11/eg59/eg24/7g46/3",
  "ffff7feg14/7ffffffeeefffffffffbfbffffffff737fffffffffbbfbffffbbfffffffffafafffffffffef",
  "eg15/e2fffbg79/3g17/3g83/eg83/7g17/6fffffag591/7777g34/ag51/eg11/7767g16/3g22/7g58/b3f",
  "bg62/bg17/eg11/effeg56/eg20/eg11/6g89/3ffffffffbffbffffffffbffbg14/eg38/bffeg155/676g1",
  "8/eg16/bg21/bbbg10/bfffffeag10/bfeffffffff76e7g16/bg11/bg10/efeffffaffffefeffffeg16/eb",
  "bg11/bg21/efbg15/afag39/bbfffffffffeg59/bbfbg15/bfbffffffffbbfeg50/7fefffffffffeg59/ef",
  "ffffffbg23/eg23/afffafafffffffff6677g46/77g20/eefffff6g10/eg30/e7g10/eg12/7g46/777ffff",
  "fffff77g16/7g210/6fffff6fffeeffffffeg17/eg11/7fffffffff7g41/7f7g17/efffffefffeeg11/7f7",
  "ffffffffe7fffffffeg17/eg41/7g23/eg184/eeg35/bg20/337g58/eeffffffbffffebg16/ag53/bg17/b",
  "g10/eg29/eg10/eeg298/7f77g45/777g38/bg12/777g16/7g15/"]

/-- Packed bitset 21 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask21 : Nat := sunMask% [
  "g21/eg17/efffeeg33/eeffffffefffffffffeefeffffffffeeg29/eg162/eg11/eg12/7g46/eg12/eg11/",
  "7g17/7g10/eg17/7fff67feg14/7ffffffeeg21/677fffeefeffeeg19/eg27/6g40/bfbg59/3g65/eeg11/",
  "eg17/eg41/bg28/eeg200/bffaffffffff3ff2ffffeg24/bffffffff3ff3ffffebffffffffag11/ef66g23",
  "/7ffbffbg242/7g84/bffffffag30/efffbfbfffbebfffffffffbg35/bfffffffbfffffffff7g16/bbfbg1",
  "1/bg17/bffffffff73fbg26/7g41/bbg10/eg29/7ff6g38/eg20/eg63/7fffffafaffffffffbbfag27/3fb",
  "fffefeffbbfbg14/eag11/7g19/7fffbf3ffeag154/7ff7g34/bg23/bfffbffffff7f7ffffbg22/7f7g17/",
  "7g10/bg12/effffaffffefeffffabffffffffbbfbfffebg12/bg14/bfffffbffbg15/afag39/ag10/eg32/",
  "bg27/bfbffag12/bfbffffffffbbg54/efffffffffefffffffbg51/6fffffffbfffffffff2g11/efeg27/b",
  "fag154/7g59/7g67/7g26/7g47/6fffffeg23/7g13/eg27/efefffffffffef6fffff6fffeefffffeeg16/e",
  "g24/7g27/eg11/ee7g27/eeg11/7g10/e7fffffbg40/eg11/bg17/bg30/7g169/eg15/bfbg38/ebfffffef",
  "ffffbfbg14/eefeg27/efffffffbg14/effeffffag24/bg26/efbfffeffeffefffffffbbg11/affffffffe",
  "g29/eg299/77f7g14/bfbg45/bg23/3g14/7g23/7ffffffff"]

/-- Packed bitset 22 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask22 : Nat := sunMask% [
  "g14/7ffff7feg21/eg11/77g21/2efffff76fffffffffeefeffffffffeeg17/77g10/eg162/efffffffffe",
  "feg40/7g11/7ffffffeg22/7f7g28/eg17/7fff76feg14/7ffffffeeg21/777g10/eg19/efffffffffefeg",
  "15/e6g83/3g17/3g21/7g56/effffeg54/3g17/ag11/6g16/eg177/6fffffefeeffffffff3fffffffeg24/",
  "bffffffffbffbffff6bffffffffag11/6f66g26/bffbg153/6g16/eg60/7g10/7g74/effffffffbbffffff",
  "ag51/bbg30/affffbfeg15/7g47/7g11/3fbg15/7g64/eg29/3g41/eg20/eg11/6g51/7ffffeffefffffff",
  "fbbg29/3fbffffffffbbfbg14/eg11/e7g23/bfbffebg154/77ffffffbg29/bg22/bbg10/3ffffffbg10/b",
  "g29/7bg10/bbg11/eeffffaffffefeg14/bbfffffebg10/bfbg21/eg17/afag38/bbbfffffffffeg48/bg1",
  "1/bfbg15/bfbffffffffbbg54/efffffffffeg59/6fffffffbfffffffff7g11/efeg17/efffffffffbfaff",
  "fffffff6677g46/77g21/efffff6g10/eg30/67ffffefffffeg12/7g46/7f7fffffffff77g16/7g66/7fff",
  "ffffff6g17/7g19/7fffffffff7g11/7g29/7feg17/6fffffffffefeg11/6fffff6fffeeffffefeg29/7g1",
  "1/7g27/eg11/ee7g16/eefffffffffeeeg10/7f7ffffffffe7g49/bffffffffbbg16/bg14/7g15/7g168/e",
  "fffffeg41/77ffffffff737g27/7g30/6effffffbg17/effffafffffffffeg43/bg17/bg10/efeffffffff",
  "eg18/efffffffeffaeg298/7ff7g45/7f7g38/3g14/7g32/"]

/-- Packed bitset 23 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask23 : Nat := sunMask% [
  "daaaff4f66f5523ff5477ef56e66f5g12/12a2fff63ef7337bf7022ff5f333ff66e7fffa22f7feaaffffff",
  "ffa2f2f54f66f5466effffffff22a2f7f73ff5deeefd0263f5faa8ff667fff9aaffff67eff4e66ffffffff",
  "03ffff1230ffffffff3373ff0220ff3331fffffffffa22g14/a2f0ff4fe6ffc664ffffffff222ffff62fff",
  "ffffff0221ffcfacff4764f61f2ff4ffffff4fe4f4ffffffcffffc373ff7f76ef6bffbff2722f6773ff52f",
  "a3f6ff33f7f72ff6ffffffa7f1f56f66f65775f7fffffff722f6ff2ff4ffffff0f21f4faafffffffff123f",
  "f4767ff65f6ff4ffffff12fff45e6ff5f63ff6bbffff9aaffc337ff532affffaaffef22ffeffffffb2fff5",
  "ffffff566ff6ffffff322ff6f62ff49baffcfffffffbb9ff5f75ff133g22/2ffff133ffffebfff3ff3ff02",
  "32ff3f33g10/3ffff333ffffffffa2f0ffffffff46f4ffffffff2233fff7ffff9ab8ff0a31ffebeaff66ff",
  "f6122ff4c67ef44e6ff4ffffff02fff41222f5f72ef6ffffff2222f63b33f522a3f6faa2fff262f6g12/cf",
  "eefc4676f6ffffffaaaafef62ff49aaffc02f3f4dbf9ffceeffcdaaffecefffcefeefefffffffafffc9aad",
  "fcfeaefebbfbff8ea8fcbbbbfdfaabfefbaafefaaaffffffffaaf8fddfeefcceecfeffffffaaaafefeaffc",
  "9aa8fcffffffcbacfffffffff3afff477ef44f64f4ffffff03fff45324f4f73ff77377f71364f473f5f523",
  "b7f7fb26f6fbaefeffffffa3fffd4f66f46764f6ffffff3337f7f72ff69fecfc0f25f4ffffff4674fc566f",
  "f4477ff64e64ffffffff46fff45664f5feeefe7777ff67e4fffffdff66e7f6fefefef666feffffffe6f4f5",
  "4ff6f45664feffffffeefefef66ff4deecfc46f5f4caa9fff666f6122ff4467ef4ceecffffffff22fff71a",
  "20f4g12/0220f67775f522a3f6fa22f6f262f6ffffffa2f0f54ff6f4g12/6666f6f66fffdefcfcffffffca",
  "e8ff4664f4132ff4d77ff74e64f4fffffff3ffff5aaff4fe2efffffffff220fc3331f726a3f6fffffff2f2",
  "f6ffffffa2f0f5cffffc4664f7ffffff22a2fef62ff5faa8fc0221f4cafaffe6fefef27ff4f77ef4ce7ef6",
  "g12/977af4f67ef6ffffff837afcb37bf5a2fbf6fffaf6f27af7ffffffa2faf7cf7ef4c67ef6fffffff27a",
  "f6f67ff49ffffcffffffcaa8ff46ecf412bff446fef4ceecfcffffff42fff492a0f4f6aef6fffffff2a0f4",
  "f3b1ff3fbff7fae2fef2a2fefffffffaf8fd5fe7f44ff4f6g13/6aff49aa8fc13b5g14/373fff577ffddf7",
  "5fdffffff33ffff93fffdffffff33f3ff1331fd3333ff37b3fffbbbfff777ffffffffbbfffd5f77fd5775g",
  "16/3ffd9bbfff3333fffbb9ff5775ff133ff5577ff55f75f5ffffff13ffffdffdfdffbfff3773f71333f53",
  "331fd33b3fffb33fff333f7ffffffbffff5dffffd5f75ffffffff333ff7ffffffbbb9fd1331f5caacff466",
  "4f4122ff4567ff54e64f4ffffffaafffe1625f5f62ef6ffffff462ff43b3fff22fff6ffaefef626f6fffff",
  "ff2f6f74f66f466e4f6ffffff2226f6f62ff69aecfc4f25f4dbbdffdffffd9bbffdfffffdfffdffffffffd",
  "fffff9bbbfdffffffbffbfffffdfdffffffbfbffffbbbfffbbg10/bfbffdffffddffdffffffffbbbbffffb",
  "fff9fb9fd9bb9fdcbfeff4ff6f413fff5ffffff4ff6f4ffffff03fff4g11/e33f3f7ffffff3bf3ff23f3f6",
  "fbf2f6f3f2f6ffffffa3f2f54ff6f457f7f7ffffff63f2feffffff9bfafc13f3f5ffffff4e6ff61a2ff747",
  "fef6ff75f7ffffff02fff61331f7ffaefeffffff0220f63331f732a3f6fafff6f222f6ffffffe6f4ff4f66",
  "f6eeecfeffffffe666f6f62ff69aaafe0221ffffffff4665fc566ffc4ffffc4e75fcffffff4ffffcffffff",
  "f66ffe7f77ffc66ffc7775fd66e7fffeeffef667feffffffe6f5fd4f67fcg12/efeffef66ffcdffdfff6fd",
  "fccaa8ffcf65fcbaaffece7ef4fe66f4ffffff8ffffcf260f4f66ef6b773f78220f4b331f7a3a3fefa22f6",
  "f2a6f6ffffffa2f4f7df66f6f775f7ffffffaf22f6f6aff4baaafe8aa9fcfaf9ffcefcfcffffffcefefcff",
  "ecfcffffffbbfffd9bb9fdfeaefebbfbfffae8fcfffdfdaaabffffaafefbbafeffffffaaf8fdffeffeceec",
  "fefffffffabafefeafff9af8fc8fa9fcceeffffe6ffcfe6ff44e7ff44e6ff4ffffff4efff45f6ffffefff6",
  "7f7ff74e6ff47f7g11/7ff7ff7ff7ffffffeefff54f6ff44e7ff6ffffff7ffff7fe6fffdfeffc6e6ff6eba",
  "affd777fff32ff7e77ef6ff6cfffffffff3fff49b22f4f72ef6bf73f7a3f0f4f775f5e7e7f6fb22f6ff67f",
  "6ffffffb3f0f5dfffffc76cf6ffffffa722f6f76ff49bb9fd8321f4caa9ff6666f6162fffffffff4e64f4f",
  "ffffff3fff512f0f4ff3ff733f3f70220f433b1f522a3f6faf2f6f22af6fffffff6f4f55f6ff44675f6fff",
  "fffa262f6f62ff4g12/cafffffeeefeb2eff6ffffff4e66f6g11/65373f7f66eff3373f70266f63373f722",
  "e3f6fb62f6feeeffffffffa6f2ffff66f64677f6ffffff22f2f6f66ffe9ffbff0363f6cafcffceecfe9eaf",
  "ffcefffeeefcfeffffffdfffff9aacfefeafffffffff8aacfebfbdffaabffefffffffaaefeg12/cfeefece",
  "fcfeffffffaabefefeeffe9afcfeaabdfeg144/caf8ff46f4f412fff557fff55ff5f5ffffff02fff4f6fff",
  "4f6fff6ffffff02f0f4ffffff22f3f6faf2f6g12/a2f0f56ff6f446f4f7ffffff6ff6f6f6fff4faf8fc02f",
  "1f4feecff5f65f69f3fffffffff5ef4f4g19/62ff63777f7f22ff43331f532a3f6fe66f6g12/bff1f55ff6",
  "f4deecfeffffff3222f6f66ff49aa8fcffffff"]

/-- Packed bitset 24 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask24 : Nat := sunMask% [
  "caaaff4f66f5122ff5467ef54e66f5g12/1222fff62ef73373f7022ff5f333f566e7fffa22f7faaaffffff",
  "ffa2f2f54f66f54666f7ffffff2222f7f73ff5deeefd0223f5faa8ff466fff9aaffff67eff4e64ffffffff",
  "02ffff1220ffffffff3373ff0220ff3331fffffffffa22g14/a2f0ff4f66ff4664ffffffff222ffff62fff",
  "ffffff0221ffcfa8ff4764f4172ff4ffffff4f64f4ffffffcffffc373ff7f72ef6bffbff2722f6373ff527",
  "a3f6ff33f7f72ff6ffffffa7f0f56f66f65775f7fffffff722f6f72ff4ffffff0721f4daafffffffff122f",
  "f4767ff65e6ff4ffffff12fff4566ff4f62ff6bbffff9aaffc333ff532affffaaffef22ff6ffffffb2fff5",
  "ffffff566ff6ffffff322ff6f62ff49aaffcffffffdbb9ff5775ff123g22/2ffff133ffffebeff3f73ff02",
  "30ff3f33g10/3ffff333ffffffffa2f0ffffffff4674ffffffff2232fff6ffff9ab8ff0231ffeaaaff66ff",
  "f6122ff4467ef44e6ff4ffffff02fff41222f4f62ef6ffffff2222f63333f522a3f6fa22fff222f6g12/cf",
  "eefc4666f6ffffffaaaafef62ff49aaffc02f3f4dbb9ffceeffc9aaffccefefceeeefefffffffafffc9aa8",
  "fcfeaefebbfbff8aa8fcbbb9fdfaabfefaaafefaaafeffffffaaf8fdcfeefcceecfeffffffaaaafefeaffc",
  "9aa8fcffffffcbacfffffffff32fff477ef44f64f4ffffff03fff41324f4f73ff73377f70324f433f5f523",
  "a7f6fb26f6fbaefeffffffa3fff54f66f44764f6ffffff3337f7f72ff69bacfc0f25f4ffffff4664f4566f",
  "f4467ef44e64ffffffff46fff45664f4feeefe7777f74664fffffdfd66e7f6feeefef666f6ffffffe6f4f5",
  "4ff6f44664f6ffffffeeeefef66ff4deecfc46f5f4caa8fff666f6122ff4467ef4ceecffffffff22fff612",
  "20f4g12/0220f47775f522a3f6fa22f6f222f6ffffffa2f0f54ff6f4g12/6666f6f62fffdeecfcffffffca",
  "a8ff4664f4122ff4577ff54e64f4fffffff2ffff122ff4f62efffffffff220f43331f522a3f6fffffff2f2",
  "f6ffffffa2f0f5cfeffc4664f6ffffff2222f6f62ff4faa8fc0221f4cafaffe67ef6f27ff4f67ef4ce7ef4",
  "g12/927af4f67ef6ffffff827af4b37bf5a2fbf6ff7af6f27af6ffffffa2faf7cf7ef4c67ef6fffffff27a",
  "f6f67ff49ffffcffffffcaa8ff46e4f412aff446fef4ceecfcffffff02fff412a0f4f6aef6fffffff2a0f4",
  "f3b1ff3fbff7faa2f6f2a2f6fffffffaf8fd4fe6f44fe4f6g13/6aff49aa8fc13b1ffdffdffffffff333ff",
  "f577ffd5f75fdffffff33ffff13fffdffffff3373ff1331fd3333ff33b3fffbbbfff777ffffffffbbfffd5",
  "f77fd5775g15/73ffd9bbffd3333ffdbb9ff5775ff133ff5577ff55f75f5ffffff13ffffdffdfdffbfff33",
  "73f71331f53331f533b3f7fb33fff333f7ffffffbffff5dffffd5775f7ffffff333ff7ffffff9bb9fd1331",
  "f5caacff4664f4122ff4467ef44e64f4ffffffaafffe1224f4f62ef6ffffff022ff4333ff522f7f6ffaefe",
  "f226f6fffffff2f6f74f66f44664f6ffffff2226f6f62ff69aacfc0f25f4dbb9ffdffdfd9bbffddffffddf",
  "fdfdffffffdffffd9bb9fdffbfffbbfbffdffdfdffffffbbbffffbbbfffbbbffffffffbbfbffdffffddffd",
  "ffffffffbbbbffffbfff9bb9fd9bb9fdcbfaff47f6f413fff5ffffff4ff6f4ffffff03fff4fffffffffefe",
  "33f3f7ffffff33f3ff23f3f6fbf2f6f3f2f6ffffffa3f2f54ff6f457f7f7ffffff23f2f6ffffff9bfafc13",
  "f3f5ffffff466ff6122ff6467ef6ff75f7ffffff02fff61331f7feaefeffffff0220f63331f722a3f6faff",
  "f6f222f6ffffffe6f4ff4f66f6ceecfeffffff6666f6f62ff69aa8fe0221ffffffff4665fc566ffc4f7ffc",
  "4e65fcffffff4ffffcfffffff66ffe7777ff466ffc7775fd66e7fffeeffef667feffffffe6f5fd4f67fcg1",
  "2/eeeffef66ffcdeedfff6f5fccaa8ffcf64f4baaffec67ef4fe64f4ffffff8ffffcf220f4f62ef6b373f7",
  "8220f4b331f5a2a3f6fa22f6f222f6ffffffa2f0f5cf66f4d775f7ffffffaf22f6f62ff4baaafe8aa9fcfa",
  "f8ffceecfcffffffcefefcfeecfcffffff9bfffd9bb9fdfeaefebbfbfffaa8fcfffdfdaaabffffaafefaaa",
  "feffffffaaf8fdffeefcceecfefffffffaaafefeafff9af8fc8fa9fcceeffffe6ff4fe6ff44e7ff44e6ff4",
  "ffffff4efff45e6ffffefff67f7ff74e6ff47f7g11/7ff7ff7ff7ffffffeefff54f6ff44e6ff6ffffff7f7",
  "ff7fe6fffdeeffc6e6ff6cba8ffd775ffb32ff6e77ef6ff64fffffffff3fff49320f4f72ef6bf73f783f0f",
  "4f775f5e7e7f6fb22f6f766f6ffffffa3f0f5dffffdc764f6ffffffa322f6f76ff49bb9fd8321f4caa8ff6",
  "666f6122fffffffff4e64f4fffffff3fff512f0f4f73ff73373f70220f43331f522a3f6faf2f6f222f6fff",
  "fffe6f4f54f6ff44664f6ffffff2222f6f62ff4g12/caeffffeeefe326ff6ffffff4e66f6g11/61373f7f6",
  "6eff3373f70262f63373f722e3f6fa62f6feeefeffffffa2f2ffff66f64666f6ffffff22f2f6f66ff69bfb",
  "ff0263f6cafcffceecfe9aafffcefefeceecfeffffffdfffff9aacfefeaefeffffff8aacfebbbdffaaaffe",
  "fffffffaaefeg12/cfeefeceecfeffffffaaaefefeaffe9afcfe8aadfeg144/caf8ff46f4f412fff457fff",
  "55ff5f5ffffff02fff4f2fff4f6fef6ffffff02f0f4ffffff22f3f6faf2f6g12/a2f0f54ff6f446f4f6fff",
  "fff6ff6f6f6fff4faf8fc02f1f4deecff5f64f41f3fffffffff5ef4f4g19/62ef63373f7f22ff43331f532",
  "a3f6fe66f6g12/bff1f55ff6f4deecfeffffff3222f6f62ff49aa8fcffffff"]

/-- Packed bitset 25 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask25 : Nat := sunMask% [
  "fffffffff6f7fffff5fffefdffeefdg14/aag13/7ffeffdfffbg10/a2ffffebg11/efffffefdffeeg19/df",
  "ffffffffbfdg158/eff7g18/dg23/efefff7ffff7fffffffff7f7fffff7fffffffffdff6fe6ffdff5f7g14",
  "/eg12/5f7g29/dffffff7ffffdg20/effdffffffbfffffffafffffbfffffffffbg11/7feff7ffffffffaff",
  "fffefffbffffdg66/efffff7g19/bg21/7g11/afbg11/bfff3g16/7ffeffdfffff5ffeg14/dg29/7g14/ef",
  "f7g14/effdg20/afffffaffdg50/bg24/bfdffffffffbbffffbbg14/dffffddffdg16/bfffffbbfdg156/4",
  "ff4fffffffdg26/ecg14/efedffffffffeff7fffffefffff7ffffffffefffff4ff7fd5fe5ffffffffeffef",
  "fffefffffeffdg14/efffffbg11/eg17/ag17/eg17/efffffeg63/5ff5f7ffffffdffff7g20/bg18/dff3f",
  "f9f73g14/3f7g12/dffffd5ff5f7ffffffbfbbffffbffdg29/5fffff7g21/bg14/dffffdbffbf5bffff7ff",
  "fffffffbf7g12/dfffffdffff7g18/bffffdg12/6ffeg11/eg50/3ffffffff2g17/8ffdffffffff6g20/bg",
  "29/dffffdfffdfdg30/dffdfdbffbg10/bbg14/bfffffdffffddffdg16/bffdffbfffbg14/5ffffffffdg2",
  "6/dg20/3fffff3ff7ffffbbg14/bg11/5ff5ffffffffbfbfffffffffbfbfff1ff1g19/dffffffffecfdg14",
  "/bdg14/cfeffdbfffffaffff7ffbg18/effcffefd7fe5f7ffffffffeef7ffbfffbffffd7ff5f5ffffffdff",
  "fffffbffdfffffdfffdg17/bg17/dffffffffbffffffffbffffbg12/bffdffffdg12/bfbfffffbffffffff",
  "f9g11/effefffffffdfffffffffefdg39/bffeffffffffafffffbffffffffefffffeffeffdg11/effag19/",
  "dffffff4fefffffffffcffefffffdffffffff5fffffffb9g20/bffbff7ff7g10/a3g11/dff6ffeg26/bfaf",
  "ff3ff3ffffffff4fe5ffffefffcffffdg36/cfeffdffffff7ff7ffffefffffe7ffffffffeffdff6feffdg1",
  "2/efefffffeg12/dffffffffdff5ffffaffffffeg14/dfffffffe8g14/cfedffbffbffeffffffffaffffa7",
  "g11/cfffff6g14/efeeffffafffbfag167/eff7effff7g35/7fffffd7g16/7fffff7g12/4ffff77g19/eff",
  "fffeffdg12/dff7fffffff7effff7fffcg13/5g18/effdfdfffdf5effff7fffafffff7g23/effffffffaff",
  "af7fffffdfffffdfff1f5g152/eeffffeg45/efefff3ffbffag23/effeffffeeff7ff7ffffffffafffffff",
  "efffbffbffbff3g440/7ff5f7g17/dg29/7fffffdffffffbff7f7g18/bffdff7ff7f5dffdg32/"]

/-- Packed bitset 26 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask26 : Nat := sunMask% [
  "g21/efffffeg53/7g242/dg29/7g14/7g17/dg11/7g296/eg254/bg47/bg197/eg26/eff7g11/7ffffffff",
  "eg380/bg41/bg77/eg50/7ffffffff3g17/8g71/dg41/bg92/dg47/7fffff3ff7fffffbg14/bg11/7ff7g2",
  "0/bfffff3ff3g29/cg38/bfffffag35/7ff7g11/eg233/bg53/bg38/cg26/bg20/bffbfffff7g56/bfffff",
  "bff3g20/cg56/7g11/7g53/dg23/eg14/dffffffffag20/bffbffeffffffffbfffff7g11/cg32/bg173/eg",
  "89/7g395/ag23/eg11/7ff7ffffffffeg20/3g506/bff7g20/bffdg44/"]

/-- Packed bitset 27 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask27 : Nat := sunMask% [
  "g21/efdfffeg53/eg49/dg11/dg161/7g18/dg23/efffff7ffff7g11/7fffff7fffffffffdg85/dg168/7g",
  "53/ag46/5g17/dg29/7g17/7g17/dg105/bg17/bg47/bg239/7ffffffffefffff4ff7fdg12/eg236/9g17/",
  "bg19/dg23/dg29/5fffff7g63/bf7g12/dg113/3ffffffffbg17/cffdg29/bg38/dg41/bg37/dg23/dg30/",
  "dg47/7fffff7ffffffffbg38/bg11/bfffff3ff3g29/cg44/bg26/effdffeg17/effffffffbg28/dfffffd",
  "g78/dffffdg53/dg51/bg11/bfffffbg35/bg19/dg27/dg17/bg23/bg29/dg41/bg20/dffffdg63/7g19/d",
  "g33/dg23/eg14/dffffffffag14/efffffbffbg17/7g11/cfffff7g26/bg172/7g41/7g29/7g12/4ffff7g",
  "53/7fffff7g17/dg29/5g53/7fffffdg11/5g204/eg11/ag23/eg23/ag17/bff3g506/bg26/dff7ff7g38/"]

/-- Packed bitset 28 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask28 : Nat := sunMask% [
  "fffffffff6g11/efffffeg16/eg35/b7ffffeg12/eg11/eg212/dg44/7g17/dffffffffdff5g29/dg38/7g",
  "49/bfffffffffbg11/7g13/afffffffffbg77/7g19/bg21/7g11/efbg11/bg35/eg107/ag303/7ff7g77/7",
  "g20/7g43/efffffbg11/eg17/eg105/5ff5ffffffffdg44/dg23/bg20/5ff5g10/bbg107/bg44/bg20/eg1",
  "1/eg77/8g11/eg98/bffbg38/dg29/bg14/5g56/3g13/bbg14/bg11/5ff5g10/bfffffffffbfbfff9ffbg2",
  "9/cg38/bg32/effffffff7fe5g10/eeg26/dfffffffbg30/bg17/dg17/bffffbg12/bg22/bg15/9g11/eg6",
  "2/bg17/bg20/dg11/effag26/6fefffffffffcffffffffdffffffff7ffffffffbg40/ag12/dg32/bfafffb",
  "ffbffffffff4fe5g50/dg35/effdg20/eg20/dffffffffdff5ffffaffffffeg14/dffffffffbg14/dffdff",
  "bffbg11/bffffa7g11/cg34/eg171/eg47/7g41/7g25/eg15/dff7ffffffffeffffffffeg59/7g23/effff",
  "ffffeffeg172/eeffffeg93/7ff7ffffffffeg14/bfffffbg440/7ff7g86/bffdffffffffdffdg32/"]

/-- Packed bitset 29 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask29 : Nat := sunMask% [
  "g21/efdfffeg17/eg61/dg23/dg192/dg23/efffff7g74/dg31/dg174/efffff7g53/ag17/3g28/5g17/dg",
  "29/7g35/dg369/dg17/dg23/7g14/5ff7fdg243/dfffff9f7g15/bf7g17/dg53/5g48/bffbf5g15/bf7g15",
  "6/dg29/bg38/dfdg36/bffbg11/bg20/dffffdg23/dffffffbg23/dg26/dg20/7g14/bg38/bg11/bfffff1",
  "ff1g29/cg17/dg14/cg41/dffeg17/effffffffbfffff7ff5g19/dfffffdg39/dg17/bg20/dffffdg12/bg",
  "17/9g22/dfffffffffefdg39/bg11/bfffffbg14/effeg17/ag47/dg17/9g23/bg17/7g53/bg104/7ffffd",
  "g33/dg23/eg14/dffffffff8g14/cffdffbg14/bfffff7g17/6g14/eg11/bg172/7effff7g35/7ffffff7g",
  "22/7g12/4ffff7g53/7fffff7g17/dg21/dfffffdf5g15/7g37/7fffffdfffffffff5f7g204/efffff3g53",
  "/ag17/bg581/"]

/-- Packed bitset 30 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask30 : Nat := sunMask% [
  "g21/efdfffef7g15/ag13/7g23/7fffag19/dg15/af7fffffdfffffffffbg182/dffffdg18/efffff7ffff",
  "dg30/7g28/dffffffdg34/5g11/7g83/7fffffdg66/7fffffbfffff3g53/ag11/bfffff7g173/effeg26/b",
  "g14/bfdg15/bg17/eg25/dfffbg26/cffffd4ffff5ffffff5ffff5g17/7bg10/5g30/6g17/bffff7ffffff",
  "bg10/7g36/7ffffffffdg17/5g38/4ff7f5g12/eg46/dg47/7g11/7fffff7g222/dg35/9fffffbffbfdg15",
  "/bg14/dffffdg23/dg48/5ffffffffafffffeg11/4g23/eg14/dg29/bg35/dffdffffffff7g29/3ffbg37/",
  "dg23/dfffffffffbg20/dffffddffdf5g15/dg20/7ffdg11/7fffffff7g17/dg12/bg11/bfffff5ff1f7g2",
  "7/cg17/dfffffeffffffffeg41/5ffeg14/bffeffffffffbfffff5ff5g25/dg39/dg38/dffffdg12/bg17/",
  "dffdg26/4ffef5ffffff5ffff5g12/7ffff7ffffff7ff3g13/7fffag14/6ff6f7g15/ag14/5ffff7g27/dg",
  "17/9g23/3f7g15/3f7g33/7f7fffffffffbg32/7g62/7g14/7ff7fdg33/dg29/effffffffdffffffff8fff",
  "ffeffbfffff8ffcffbff1g17/7g17/6g14/aff3ffffffffbffbg26/effeg29/effbffffffffbg23/bg35/a",
  "ffffffffbffbfffffbg26/4ffff5g24/7ffff7ffffff7g22/7g12/4ffff7g17/7g12/7ffff7g41/dg12/bf",
  "fff7bff9fffff5f5g15/7f7g12/dg17/bff7f7fffffdfffffffff1f7g24/cffefdg11/dfff8g17/bffbff9",
  "fdg30/dg17/affbfffffffdg63/effffffffaff6ff3ff3g17/eg32/eff6g14/7ff3g308/dffffdg17/5g41",
  "/7g18/6ffff7g12/effff7fffffdffffff7ffff7g102/dg41/"]

/-- Packed bitset 31 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask31 : Nat := sunMask% [
  "g21/efdg21/ag13/7g27/bg53/bg331/7g83/7fffffdg72/bfffff3g71/7g218/bfdg15/bg43/dfffbg188",
  "/7ffffffffdg56/4ff7fdg426/dg28/dg114/dg29/bg38/dg41/bg37/dg23/dg30/dg62/7g38/bg11/bfff",
  "ff5ff1g104/dg29/bg34/dg78/dffffdg30/dg46/7g17/7fffffffffbg13/7fffbg17/7g17/bg19/7g231/",
  "7g17/7fdg33/dg38/dffffffff8g14/afffffbff9g17/7g17/6g14/eg11/bffbg211/7ffffff7g22/7g12/",
  "4ffff7g17/7g77/7g11/5g53/7fffffdg11/7g195/effffffffefffff3g53/eg17/7ff3g308/dffffdg17/",
  "7g41/7g23/7g12/effff7g12/7g149/"]

/-- Packed bitset 32 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask32 : Nat := sunMask% [
  "g21/efdg21/ag13/7g27/bg331/dg137/7fffffdg66/7g11/7g248/eg43/dg15/bg43/dfffbg26/eg17/5f",
  "fff7g18/bg10/7g30/6g17/bg11/bg47/7g65/5ff7f5g59/dg47/7g11/7fffff7g258/bg10/dg15/bg14/d",
  "g28/dg57/ag41/eg14/dg29/bg38/dg79/dg23/dg30/dffffdfffdg41/dg11/7g25/dg12/bg17/dffff7g1",
  "02/5g17/bg130/dg77/7g12/7ffff7ffffff7g16/7fffbg14/7ff7f7g15/bg19/7g231/7g17/7fdg72/dff",
  "ffffff8fffffeffffffffaffffffff5g17/7g17/6g14/eff7ffffffffbffbg211/7g29/7g12/effff7g17/",
  "7g77/7bffbfffff5f5g30/dg17/bff7f7fffffdg11/7g45/8g23/dfdg30/dg28/dg72/efffff7g53/eg329",
  "/dffffdg17/7g41/7g23/7g23/dg11/7g144/"]

/-- Packed bitset 33 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask33 : Nat := sunMask% [
  "g21/efdg21/ag13/7g23/7fffbg19/dg23/dfffffffffbg421/dg72/bfffff3g53/ag17/7g218/bfdg15/b",
  "g47/bg188/7ffffffffdg17/dg38/5ff7f5g384/9fffffbffbfdg15/bg14/dffffdg23/dg48/5ffffffffa",
  "g17/dg38/dg29/bg38/dg41/bg37/dg23/dg30/dffffffffdg17/dg20/7g53/bg11/bfffff5ff1g29/cg17",
  "/dg14/eg44/eg17/effffffffbfffff5ff7g65/dg43/dg12/bg17/dg32/efdg11/7g27/3g13/7fffbg14/e",
  "ff6g17/ag19/7g27/dg17/dg23/3f7g15/3f7g33/7f7g120/7ffffdg33/dg38/dffffffff8g14/8ffdffbf",
  "f5g17/7g17/eg14/eff7ffffffffbffbg211/7g29/7g12/cffff7g77/dg17/7bff9fffffdf5g30/dg17/bf",
  "f7f7fffffdfffffffff1f7g204/afffff3g53/eg17/7g581/"]

/-- Packed bitset 34 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask34 : Nat := sunMask% [
  "g21/efdg21/ag13/7g23/7fffag19/dg15/bf7g437/dg78/7g53/ag191/eg46/dg15/bg43/dg30/efffffe",
  "g11/5ffff7g17/7bg10/5g30/7g40/7g36/7g26/5g38/5ff7f5g59/dg47/7g11/7fffff7g222/dg35/9g10",
  "/dg15/bg14/dffffdg23/dg48/5ffffffffag17/5g23/eg14/dg65/dg11/7g29/7g95/dfffffdg56/7g38/",
  "bg17/dg107/7g17/bg17/dg68/dg43/dg12/bg47/4ffff5g11/7g24/7g16/7fffbg14/6ff6f7g15/ag14/d",
  "ffff7g45/dg23/7f7g15/3f7g33/7f7fffffffffbg115/dg81/8g14/9ffffffff5g17/7g17/eg14/aff7ff",
  "ffffffbffbg26/effeg65/bg35/affffffffbffbg32/eg34/7g29/7g12/effff7g17/7g17/7g59/7bff9ff",
  "fffdf5g30/dg17/bff7f7fffffdg11/7g24/cffffdg39/dfdg30/dg20/bg86/7g53/eg329/dffffdg17/7g",
  "41/7g18/6ffff7g23/dg156/"]

/-- Packed bitset 35 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask35 : Nat := sunMask% [
  "fefaff6ff6ffffffff577eff6ffeg15/efafffffffff77bff1f7ffff733g11/3fffeebffffffffaefaffdf",
  "eeff667eg16/7fffffffff8efbfffbe8ffffffff9beg11/eefffffffff3fffffff8fffffffff373fffffff",
  "f3f71g26/abfaff5fe6ffe76g17/efffffffff8bedffffecffffeffedffffeffffff4fe5feffffffdffffe",
  "g18/6ff6fef7g13/7fff7eg12/dff6fe6fe77f7g16/efffffffffdfedfefeefffffffff333ff5f67ff67f7",
  "ff7ffffff33fffefeeg10/bg23/afffeffaffefffffffag10/76fff6g14/2ff5bbbffcffffffffbfffff7f",
  "ff3f3g45/6fffff3f3g17/3fffffffffag11/6g29/affffffbeafff6fff6f32ff4f67ef4ff6ff6g11/4g20",
  "/72f6ff33f7fffffffaf3fffaebfeg14/effcf676f6g14/2ff7faaffeg152/eg15/4f7ef44fe4f6ffffff1",
  "ffff4ffeeg10/77f7fff4f47ff5f5g14/effeg14/66fe6f66f6g14/6fffffffff8fedfeffffff5f75ff777",
  "ff75f7ff77ff7ffffffff57fffdfffdfffffffff77fff7ff5g21/777g14/5ff7f5777g17/7ff5dffffdg13",
  "/6ffffd7g10/eg35/4fffff77g17/6g16/4g29/dg12/bf9ff5775f713fff7ffffff5ff5f5fffffff3fffff",
  "fbg17/71fd3331f7g24/bbffffdffffd7777f7g14/3g18/bfff7fffff37ff5f7ffffdf7ff7g30/9ffffdb3",
  "7bf5g13/77bf7g20/7ff7g14/7ff79g14/cffdffcfe1ffffc4ffefcg12/5ffffffff9feg15/0fcg17/efff",
  "ffefffffffff8ff5ff7fcfff6feg18/bffefcg18/b7ffffdffffddff5fdffffffb3g17/3f3ff9ff3fdb3f3",
  "fffffffffbfbg14/bbffffdffffdf7f7g19/ddbffffbbfffffbbbff5777ff133fff577fff7f77fffffffff",
  "3fffffffdg14/1f73ff333g10/bfbfff333ffffffffbfffffdfffff7f77g20/bbbbff9bb9fffaaeff5777f",
  "7b33ff4ff7ffddf64f4ffffffbbfffeffbdg14/4f7ff4bbbg16/eaffefffffffafeff6f76f666e7f6g14/2",
  "ff7faeffeefaffeffffffdfffff9bbffdfffffdfffdffffffffdfffffffbbg11/bfffffdg17/bffffbg10/",
  "bfbffdffffdg20/bfffffffff9bbffffbfeffdff7fff3fff5ffffffcff6f4fffffff3fff6g13/3f3ffffff",
  "ffbbf3fffffffffbf3f6fbf3f7ffffffbbg11/7f7f7g18/9bfafc9g11/5eeffe9bafff47fffefff5ffffff",
  "ff53fffefffdg20/33f1fffffffffafffef2b3fefffffffffdff4feffeeeeefeg14/affffbfefeaaa9ffff",
  "ffff4675fefffffeffffff4f77fcg26/77ffcf7ffcg13/efffef6fffeffffffeffdff4ffffcg20/7ffddff",
  "ffffefdfefefcffdf7fffbbaffefefef4ff66fcffffff9ffffcfef8fefffffff777f78f70f6b333f7fffff",
  "ffafbfef3aff6ffffffaafcffdff6f6g20/affdfeeefeffaffefag16/effffcg12/bg18/bg15/dg13/bbg1",
  "0/effffffeffefeeffeg14/afffbafffcafeffefeeffffe6ffeff7ff7ee7ff4ef6g17/eg14/7cf7ff4g20/",
  "7ff7ffffffeeffffcfeffcef7ff6g14/efffdfeffceeeffefffaffd7f7fff3fff7e7fff7g17/4fffafefff",
  "ffffff3f7aff0fcf7f7f7fffffffbfffffffffeffffffbfffffdfffffe7feg19/5dffffdg158/efffbfeg4",
  "0/37fff0f7fff337g27/bfffffff6g23/efffdfffff8beffffafcfffffcffbfafffffffffeffdffffffffd",
  "g23/8ffcffbfbg16/aag15/effeffeffeg16/efff9ffeffaabdg293/dff7f77f79g11/5ff5f5g25/777f7f",
  "f7ff5g30/bffdg28/7fffdffffdffffff"]

/-- Packed bitset 36 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask36 : Nat := sunMask% [
  "ffffff6ff7g11/efffffeg32/7g20/7ffffefffffffffeffeffffeeffeg29/ag230/7ffffeg15/6fe6ffff",
  "f7g68/7fffffffeg41/bg21/7g19/afffbg77/7g19/bg21/7g29/ag31/eg77/eg23/afffffag303/7ff7g5",
  "0/7ff7g23/7g14/7fffff7g185/7ff7g53/7g32/bg11/7ff7g16/bg81/bffbg17/bg44/bg20/eg26/7g26/",
  "7g35/eff7ff7fffff6g89/bfffff7ffbffbg11/bg56/bg14/7g50/7fffff3g14/bg14/bg14/7g20/bfbbff",
  "ffbbffffffff7g20/eg32/7fffffbg19/eg12/effeffeff6fe7g26/eg19/bg30/bg11/bg28/bg12/bg38/b",
  "fbg72/bg11/bfffffbg62/7fefffffffffeg67/bbg14/6fffffefeeg16/efffffffffafabffffffff6ff7g",
  "47/7g38/efffff6g55/affffffeg23/ag11/7ffffffffbffbg11/bffffafffffffffaffefffffeg22/afff",
  "ffeg161/efffffffffeg83/eg25/efffffeg18/7ffffffffeg26/eg50/bg11/effeg184/efffffeg45/7ff",
  "fff3g37/eg23/efffffffffefeg17/ag51/bg19/bg21/eg23/bfffffag299/7ff7g47/7g38/bg47/"]

/-- Packed bitset 37 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask37 : Nat := sunMask% [
  "fffffffffeg11/efffffeg17/ag23/bg11/bfffffbg53/bg313/7g113/dg66/efffff3g71/ag16/7fffff5",
  "fffff5g17/dg21/3f7fff3f7fffffffffbfffffbg19/dg330/7ff5fffffff7fffff7g12/7ffffffffdg14/",
  "7ff5g23/7g14/5ff7f5g23/dfffffdg311/5g42/9ffffdbffbf5g15/bf7g63/efffffffdg27/bg17/7g38/",
  "dffffdg24/bffeg74/bffbg11/bg20/dg35/bg23/dg26/dg14/5fffff3g14/bg50/bfffff9ff9g29/dg17/",
  "dg14/4fffffbg35/effeg32/eg11/dg10/dg45/dg38/dffffdg30/9g11/dg10/5fffffffffefdg39/3g11/",
  "3f7fffbg62/5g11/cffffffffdffffffff5ffffffffdg20/bff3g17/3g50/affbffffffff4ff5g50/cffff",
  "dg36/6ffffdg33/dffffffffdg14/efffffeffffffffdffffdfff8g14/8ff9ffbff7g11/bg23/eg25/dfff",
  "eg169/7effff5g35/7fffff5g23/7g12/cg34/deg11/dff7fffffff7effff7g17/dg18/bff9fdfffff7g30",
  "/dg28/dfffffdg210/0fffff3g71/8g443/7ff7g134/"]

/-- Packed bitset 38 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask38 : Nat := sunMask% [
  "ffffff7g11/777g34/77fff7g25/eg17/efff677g17/7fffffffffag19/eg11/eeg17/efffffffff777fff",
  "fffff3f77g32/7fe6fff76g17/efffffffffafeg70/7g18/eg15/6fffff77g18/eg11/eg17/7ffff67ffeg",
  "12/7ffffefeeg10/bg23/afffeg25/6fffeg14/2fffbfbg23/7g45/7fffff3f3g17/7g21/7g29/ag16/eg1",
  "7/eg11/eg39/7g25/eff76g16/3fffffbffeg168/6f7fffffeeffffffff7ffffeg14/77ffffffff7ff7g16",
  "/eg17/66fe6f67g26/afeg154/6g52/7g24/7g16/eg78/bg90/bg22/7ffffff7g51/b3g17/77g23/7g17/7",
  "fffbg28/eg65/eg18/7ff7fffff6feg23/eg43/3g17/bf7ffffffffb3f7fffffffffbg29/7g23/bffffbbg",
  "154/7777ffff7ffeff7g39/7fffffbbg17/eeg15/6f76fe66e7feg14/6ffffaeffeefeffeg138/bbbg44/e",
  "g13/bg10/bbg11/bfffffbg46/bbfefeg14/effeffffffe7fffeg13/3fffeg25/7f7g13/ef3g16/effffee",
  "feffeg14/effffbffffbbafffffffff6677fefffffeg11/eg26/77g21/efffef6g16/effffeg20/7g10/eg",
  "12/7g46/777ffffffffb337g15/3g42/bg11/bg21/eg85/effeffeffeg14/affffffffeafeffeffffffff6",
  "ffeff7fffee7ffeffeg59/7g15/efeffeef7ffeg14/efffffeffeeeeffefffffff7f7ffffffffe7g27/eg2",
  "1/7fffffffffbg28/eg187/efffffeg40/77fff7fffff337g35/7g23/efffffffffefeg12/effffeg51/bf",
  "bg39/effeg16/efffbffeffaeg298/7ff7g45/7f7g86/"]

/-- Packed bitset 39 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask39 : Nat := sunMask% [
  "ffffff7g11/7g37/7fff7g25/eg17/eg23/7g41/eeg17/efffffffff777g46/eeg22/efffffffffefeffff",
  "fefffffeg119/eg11/effffeeg16/67ff7fffff7ffffff73fffffeeg10/bg23/eg48/efffbfbg11/bfffff",
  "7g51/6g25/7g51/effffffbfffff6fff7fffffffefeg57/ef7g46/3ffffabg171/6f7effffe6ffffffff7f",
  "fff7g15/7f7g26/eg17/66g32/efefffffffff7f77ffffffff7f7g15/77g17/77fff7g24/777g14/7ff7f7",
  "g43/6g77/6g209/7g11/7fffffffff7g55/77g120/eg68/bg38/7fffffffff3g17/bg77/bfffffbfffffbb",
  "g15/777ffffff7g57/777g46/bfffffbffffbg24/eg58/eg42/effffaefffffeg131/bg10/bbg58/3f7g23",
  "/7fffbf7f7g43/bg16/7eefffffffff67fffffff7g51/efffff2f7g14/eg25/affffbfffffaafffffffff6",
  "677g17/7g28/77ffeg18/efffff6g16/7g25/7g10/eg12/7g18/7g57/3g203/eeffffe6fffffffffeefff7",
  "g35/7effff7g20/7ff7g12/efeg29/efffeeeg10/7f7ffffffffe7fff7g17/7g15/7fffffeg232/eg46/37",
  "fff6g43/7g23/efffffffffebeg12/eg75/aeg45/bffeffeabg300/7f7g43/7f7f7fffff7g78/"]

/-- Packed bitset 40 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask40 : Nat := sunMask% [
  "dg17/cffefdg21/eg13/71ffff5g17/7fffeg14/cffffdg12/affff7fffff5fffffdg12/6g14/effeffeff",
  "ffffffcffffffff4g14/affeg38/dffeg32/8ff5g13/eg17/eg35/eg41/eg17/efffffeg11/eg23/efffff",
  "7ffffff7ffffefffff7g77/effffffbg71/0g26/7g32/aff7g11/dff0ff5ffffffff7g11/dffeg38/3ffeg",
  "41/eg14/bffeffffffffbfffff9ff7ffdffdffdffffcg11/ceffefeg11/cg23/eg57/efefffffffffcffff",
  "ffffdffdg14/cffffccffdfcffffff4ffff4g17/73g41/5ff7f4g12/bff7fffffff6fffffffff5f7ffffff",
  "7ff5fdg24/7ffffffffdf7g12/7ffdg23/7g14/5ff7f5g24/dfffff5ff5fffffdfffff7g11/efdg21/4f7g",
  "33/7f7fff6f7g45/cfdg159/efefffffffffeffdffefeg15/efeg12/9ffefcg21/eg14/dffffcg15/efeff",
  "fffdfffffeffffffeffdfffffdg14/dffcg13/efffcfeg15/cfeg21/efeg12/dffffeg24/bffefeg30/dff",
  "5ffffffff7g65/dff7g26/dfffff3ff7g20/dfffffdff5g17/dg35/7g20/dg17/bg14/dff1ff5ffffffffd",
  "ffdg14/cff5g32/6g26/eg14/6g17/bffeg14/4ff7ffffffffdffffdg15/dg35/dg43/dg12/bg11/bfffff",
  "9ffdffffffff4ffff5g12/4ff6f4g11/6g39/7f7fff6f7g12/4ff6fcg15/efeffffffdfffff5ffff7fffff",
  "f4ffffeffffffcffffefff5f7ffffff4ffff6fff5f7g12/1ffdf7g17/7fff7f6g30/eff7f6fffff6g18/5f",
  "f5fdg12/dff7g13/dg18/dffffdg41/dg23/ddffffffffdffcffdffeff5g17/6ffffffffcffffffff4g14/",
  "8ffcg23/eg17/eg14/aff7ffffffffbffeff8g11/effeffffffffeffefefffefeg77/eg15/efeffffffbff",
  "efefffffeeg10/cffffffcffffccg11/cffff4g17/7fffff6g17/7fffff7g12/cffff4g17/7ffffffdffff",
  "ceffff6efffffdff7ffffffffeg22/cfff6g13/7bffcf4g36/dg17/aff6f6fffff4dffdfdcff5f6fffdfff",
  "ffeg17/5g35/eg59/7g20/eg59/2g59/ag17/2g293/dffdff4ff4f6ffffffdffffdg17/4g18/cffcfcg15/",
  "7g20/6ff7f6g12/eff6f6fffffffffefc6ff7fefffdg140/"]

/-- Packed bitset 41 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask41 : Nat := sunMask% [
  "g21/eg23/eg41/eg158/dg35/9g178/7g174/1g77/0g68/eg77/7g164/cffffdcffffdffffff5ffff5g17/",
  "73g70/7g11/7g36/7ffffffffdg14/7ffdg38/5ff7f5g348/dg35/9ffffdg36/dffffdg23/dg57/eg17/cg",
  "23/eg14/dg29/bffeg32/dffdg74/dg35/bg23/dfffffdffdg17/dg92/9ff5g29/dg32/7g41/7g35/4ff7g",
  "65/dg43/dg30/9g29/4ffef5g51/7f7fffeg14/6ff6g32/5ffff7g27/dg17/dg41/7f7g41/7g36/dg82/dg",
  "33/dg29/effffffffdffffffffcg14/9ffdg23/eg17/eg26/bffeg170/effffdeg34/7fffff7g23/7g12/c",
  "ffff7g30/effff7g41/dg17/7bffdfdg36/dg28/5fffffffff5f7g204/3g77/2g581/"]

/-- Packed bitset 42 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask42 : Nat := sunMask% [
  "g45/eg41/eg19/dg96/bg256/7g174/7g26/7g32/aff7g14/eg65/3g59/bg11/bg35/eg110/eg32/eg11/7",
  "ffff7g17/73g41/7g28/7g11/7g36/7g23/7ffdg38/7ff7f5g59/dg59/7fffff7g258/bffffdg41/dg81/e",
  "g17/dg23/eg92/7g188/7g38/bg47/eg35/7g41/7g17/bffeg14/eg68/dg43/dg12/bg11/bg35/6ffff5g1",
  "1/7g41/7g18/6ff6g17/eg19/7g45/dg41/7f7g33/7f7fffff7g119/dg81/cg41/eg17/eg14/aff7g14/eg",
  "23/effeg110/bffeg26/efffffeg34/7fffff7g23/7g12/effff7g17/7g12/effff7g59/7bffdfdg54/bff",
  "7f7fffff5g11/7g204/3g59/ag17/eg316/dg78/6g185/"]

/-- Packed bitset 43 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask43 : Nat := sunMask% [
  "g60/7g89/6g29/eg101/eff5g13/eg17/eg35/eg41/eg23/eg11/eg23/efffff7g11/eg162/7g26/7g47/d",
  "ff6ff5ffffffff7g14/eg38/7ffeg41/eg26/bffffffff7g149/dg20/eg11/6g22/7g45/7feg23/effffff",
  "fff5ffffffff7ff7g26/7ffffffffdg14/7ffdg23/7g14/7ff7f5g30/7ffdg85/7g269/dg41/dg39/dffff",
  "fdg31/efffdfeg15/cfeg21/efeg17/eg24/bg38/5ffffffff7g68/7g65/7g17/dg35/7g53/dfffff7g29/",
  "dg143/dg79/dg60/6ff7f4g11/eg39/7f7fff6f7g12/effefcg30/7ffff7ffffff7ffffeffffffeffffeff",
  "f5f7ffffff6ffff6fffdg37/7fff7f6g41/6g18/7ff5g17/7g37/dg41/dg23/dfffffffffdfffffdffeg20",
  "/7ffffffffeffffffffcg17/dg23/eg74/eg10/eg77/eg24/bffffefffffeg11/effffffefffffeg34/7ff",
  "fff6g23/7g12/effff4g30/effff6fffffffff7g49/7fffdfdg65/5fffdfffff7f7fffdfffffeg53/eg140",
  "/7g77/eg440/dg140/"]

/-- Packed bitset 44 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask44 : Nat := sunMask% [
  "g60/7g107/eg11/eg101/eg34/eg35/eg41/eg23/eg11/eg23/efffff7ffffff7ffffefffff7g156/7g26/",
  "7g50/eg26/eg38/7g44/eg26/bg34/ceffffeg11/eg23/eg69/eg44/7g22/7g42/7ff7f4g23/eg48/7g10/",
  "7g12/7g41/7ff7f5g81/6f7g33/7f7fff6g47/eg173/efffffffeg15/efeg15/efeg21/eg19/cg77/efffc",
  "feg17/eg21/efeg17/eg72/7g68/7g119/7g149/eg163/dg24/bg35/6ffff4g11/6g39/7g20/7ff7fdg35/",
  "7g18/eg17/6ffff6fff5f7g12/7ffff7g21/7f6g41/6g119/dg23/dg48/effffffff4g41/eg50/eg23/eg1",
  "0/eg77/eg24/bg10/eg18/efffffeg11/effff6g17/7fffff6g23/7g12/effff6g30/effff6g45/7g13/7f",
  "ffff7g65/5g11/7g204/7g77/eg581/"]

/-- Packed bitset 45 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask45 : Nat := sunMask% [
  "8fa888ffffffaaaaaa8aa88cg12/8fb888aaaffafefccc8af888faafccffffff8ff8ecaafa99faaf9d8fb8",
  "88eeeefe8fb88cceefcdaaa88ffbbf998aac89dbf999faabaa232000ffffff0320021320040bf090ffffff",
  "fba88867767f1339118baa88ffffffc320039ffaa833f0012f21f403384f1bb1f1033300872f0033f80ff7",
  "7f55a3a62363f232abafaac76444c77644822040a221248a2010ffffff822020fababac22880faa8cff32f",
  "f6d26021fff8aaa2f811a261148f200f8af0f0a2f32296f410a2f0fff77f55822401caf8a8baafaaffffff",
  "676f67f76f66666f66f77f77ffffff666f66f66f7e777f77eeefeef66f66666f67eeffeef6ff67eefffe66",
  "6f667f6ff666ff66f6fff6666ffff77f77e66f6766ff66ffffff2f2626ffffff2f22262f22262f2236ffff",
  "ff2f2226aff236ffffffaf22e6ffaf67ffffffbffaae2ff2af2f23362ff2a63f33f7afbabeafa6267f333f",
  "ff3f37aff62f6fff26efefff3fe12f5fe66f1ff4245ff175g12/1ff0243fa2361fa8241fa224g12/9ffbbd",
  "fff0253fe1341fa027ffa0f4ffffffdfe46f3fa22fffffffbfa4f57ff2a6ffabae9ff999dfffdd9ff999ff",
  "ffffbfff99ffffffdffdddbffbbb9ff9999ff999ffffdddffddd9ff9bfbffb99bfff9dfff999fff9f99ff9",
  "999fff9bbff99fffff9f9ffd99dfff99bffbbb262f2f7f6666222a2266676e22b232ffffff3222a26f6676",
  "622a22222222fa2f67622227faffaa22f2b3222b3622a2222a23f22e3f22aeaeabfffffffbbfbfa2f6a366",
  "f666aaebaf0a21f04f64f42222f20230fcg13/379f1f222f302a9f04664f4f3bff56af2f38efff82ff0f9b",
  "aa9fc0220ff0a24f40230ff8664f02222fffbbff98224f1f2fff0g12/47ff5f02ff5113ff7502ff51fffff",
  "f02fff166ff7f02ff51fffffff2ff55ffffffcefffd66ff5533ff5502fff10ffff1g12/32ff5ff3ff5fc2f",
  "f515fffd5affffb8affc8ffffffaaa8ccffffff9fa8d8ffffff9bb9dbaaaafa8ffcc88aa8f8ffafcccaf8c",
  "fcefcfcabf8e9faa9dc8aacc8baa8f8ceffccffffffaaa8effbbfd98aacc9caf8c8aaebeaffffffd77f751",
  "3315113311513311ffffffff33119777777133f1533311ff33f5553b111fffdfdffffffb731951331f91f3",
  "1f513ff1f9f3d1933311fff3f11b337335ff111bbfffb02f00047f44402f000g18/22f23f33f33302f8084",
  "2f400f2ff4f6ff223fafaafaef8f9a2ff1cffffff0ff0f002f00186f43022f0aff3ff11c3fc01ffffffaaf",
  "faa82fc00ffffff8af00012f00442f010ffffff02f00066f67602f9f00af040f6fff452f0458af8a83bf11",
  "1ffffff06f0000bf1f002f08086f4003af00fffff99f7f55553f111aaffaa222f224f6fd48aafc8222f043",
  "f2ff2g12/232f3202ff0802ef00f6af54533f19aaffa82aff41222f1f022f001bbff10a3fa0b62f02222f0",
  "ff33f33822f01f6fff8aaafaa13b33157f7fd13b1319bb53513f93g13/b3b33313bf3513b131f7ff7f53bf",
  "319ff9b933f131bbb9bd13f1311bb1f913b17197b53977f57ff3bf3593b531ffffffbbbbbba26421cfeccd",
  "f2200f0a220df22013ffffff02a001aa233322a811222223f22f454230019affa92ff00fffffff466c45ca",
  "a8f9423001f6240166666ff33f15c66f4553f113baafeb82ff18cfffdc82ff1ffaff1c8fff18ffffff8fff",
  "9affffff92ff1892ff1ffffffcc2ff1f8affb8g12/82ff189bfff9ffffffc6ff19b3ff1fffff1982ff99c2",
  "fff8ffffffcfefccffefccefefeecfefcccfeffcg10/ccffffffcfffccffffffffefcccfffcdffffecefff",
  "cdefefffdfffddcfeffccfffccefefeeffffdfffffddcfefcfffffccffefee822ff2476444466444032004",
  "f22010ffffff422000fb3f3b5b3bf12a2262f22ff446ec4fcbf8ac26f2012221f50220048a28f0f2b80086",
  "640032200ffb3f118224f142f010aaebbab3337fd7755fbb3f3f93315f93311fffffff93311fb7333f9339",
  "1fd7755ff33f5ff3333g10/5dfb3391fd3311f9f31ff93b11f97373ff775dff33f1f93351fd3f55fbfbbbf",
  "222222c766440f22004f664c022f14ffffff2f32a26676760a2a00173391f22f44666e45fafaac2ff20133",
  "33350222000a62f4023300aeaf32222a8ff33f13a3268142f200aaebaa8a2f0acf6f46822f02822f47823f",
  "12ffffffc66f46aa3f33822f02836f02f22f46c22f078ffffaffffffb2ff36f66f468f2ff28ebf8a8e3f2a",
  "a2ff2ff3bf9b9aaf8fc6ff66bbbfffaf2220c76644822421c66445822010ffffffc66444e22f3282280182",
  "2008f2ff45e222018af8afb2ff11aaa99c8221018aa0f093b1f1df3511a2200fffffff822403c2f000g150",
  "/26ff22f7664c8f220f8aaafc4a2210ffffff42f200222232f32a00062600f22fc44222018efaa833f3f1f",
  "2a3140222040a22f0c6764486b70f623f2ff33f1182260142f200aaababaffaaacfecec8fa98fffffff8fa",
  "8f8ffffffffa888ffabbf8fa8888fa888ffafccefa899cffcecbffaabafa99c8fa8888fa8faffffff8fac8",
  "8afa88fffbf9f8fac8bcffc88afabab02ff28c7ff6c22ff2b02fffcaaffb8ffffff02ff2f22ff7f02ff2c2",
  "fff2af2ff6c4fff2dceffefffffff26ff3c1fff281afff8f2fff886ff2822ff2ff3ff39cfff2942ff28fff",
  "fff0e200f4f644f8ab88fffffff9ba89fffffff0a200f2a223f0aa8ff0ba0fffa2f4f6a2f4f9af8ff3af00",
  "f3a6f1f0a200f1a20ff0a300f8eff0f2aa00ffbff9faf2f2f4af00fbaafbf13f13157f55513f19f9bf99d1",
  "3f119ffffff13f1113ff33393f9f157f575f3ff5553f1119bf9b9f3f31133f9f513f3111ff1f1ffffff97f",
  "51133ff3ff3ff13f7ff5553f111bbfbbb"]

/-- Packed bitset 46 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask46 : Nat := sunMask% [
  "8aa888ffffffaaaaaa8aa88cg12/8aa888aaaabaceeccc8aa888faafccffffff8af8a8aaf889aaa99c8aa8",
  "88eeeefe8ab888ceecccaaa88ffbbf998aac89dbf999aaabaa032000ffffff03200003200403f010ffffff",
  "fba88867667f1339118ba888ffffff4320018bf8a823f0012321f403200f1b31f1033000872f0023f00ff7",
  "7f55a3262363f222ababaac66444c76444822000822004822010ffffff822000aaaaba822800faa88ff22f",
  "f4c22001faf8a8a2f001a221148f200f8af0f0a2322286f400a2f0fff77f55822401caf888aaabaaffffff",
  "676f66666f66666f66777f77ffffff666f66666f76777f77eeefeef66f66666f67eeffee66ff67eeeffe66",
  "6f666e6ff6667f66e66ff6666ffff77f77e66f6766ff66ffffff2f2226ffffff2f22262f22262f2236ffff",
  "ff2f22262ff236ffffff2f2226ff2f66ffffffaffaae2ff2272f23362ff2263f33f7afbaaeaf26263f333f",
  "ff3f37aff6276fff26efefee1fa02f5fe46f1fa0241fb135g12/1fa0243fa2361fa8241fa024g12/9ff9bd",
  "3ff0253fa1341fa024ffa0f4ffffffdfe46f3fa02fffffff9fa4f57ff226bfabae9ff999dffddd9ff999ff",
  "ffff9ff999ffffffdffdddbffbbb9ff9999ff999ffffdddffddd9ff9bfbff999bff99d9ff9999ff9f99ff9",
  "999ffd99bff99fffff9f9ffd99dff999bffbbb222f2f676666222222666666222232ffffff222222666676",
  "222a22222222f22f66622223aafaaa22f2232223362222222a22f2223f22aeaeaafffffffbbfbba2f62366",
  "f666aaabaf0220f04764f42222f20220f4g13/331f1f222f20228f04664f4f33ff562f2f38afff82ff0f1a",
  "aa9fc0220ff0a20f00230ff8624f02220fffbbff98224f1f2fff0g12/47ff5f02ff5113ff5502ff51fffff",
  "f02ff5166ff7702ff51fffffff2ff55ffffffcefffd66ff5533ff5502ff510afff1g12/22ff5ff3ff5f82f",
  "f514fff51aafffb8aafc8ffffff8aa8c8ffffff8aa8d8ffffff9bb9d9aaaafa8aa8c88aa8c8faafcccaa8c",
  "fcefcecaaf8c9aaa9dc8aa8c88aa8f8cefcccffffffaaa8cffbbfd98aacc9caf8c8aaabeaffffff5775551",
  "3311113311513311ffffffff3311177777713391113311ff33f55533111dffdfdffffff3331151331f11b3",
  "1f1133f1f97351133311ff33f11b3373353f111bbbbbb02f00047f44402f000g18/22f22f33f33302f8000",
  "2f000f2ff4f6ff223aafaafaaf8f922ff14ffffff0af0f002f00086f40022f00ff3ff1182f401ffffffaaf",
  "baa02f000ffffff02f00002f00402f010ffffff02f00066f67602f8f002f000f2fff442f0018af8a833f11",
  "1ffffff02f0000af0f002f00086f40022f00ffbff99d7f55553f111aafbaa222f22476f448aaf88022f040",
  "f2ff0g12/222f3202ff00022f00f22f44533f118affa822ff01222f1f022f001b3ff1023f00862f00222f0",
  "ff33f33822f01f2fff0aaafaa13b13157f57513b13113b13513b13g13/33b33313b93113b131f7ff7f53bf",
  "319bf9b933f131bbb9bd13b1311bb1f113b13197b53177f57ff3bf3193b531ffffffbbbbbb022001cfeccd",
  "f2200f022005f22011ffffff022001222233022801222223f22f454220018affa92ff00fffffff4664458a",
  "a8f9023001f6240166666ff33f11c66f4553f111aaabab82ff18cfffdc82ff1ff2ff1c8fff18ffffff8fff",
  "18ffffff82ff1882ff1fffff5cc2ff1f8affb8g12/82ff189bfff9ffffff86ff18b3ff1ff3ff1982ff19c2",
  "fff8ffffffcfefcccfefccefefeecfefcccfefdcffffffcfefccffffffcfefccffffffffefcccfefcdcfff",
  "ecefffcdefefdfdfffddcfeffccfffccefefeeffffdfffffddcfefcdcfffccefefee022ff0476444466444",
  "022004f22010ffffff0220003333331339f1222222f22ff446644f8af8a822f0012221f40220000a20f0f2",
  "300086240022200ff33f118224f142f000aaabaab3333fd7755fb3333f93311f93311fffffff93311fb333",
  "3f93391fd7755ff33f5ff3333ffffffff7f55fb3311f93311f9b31ff93311f97351ff7755ff33f1f93351f",
  "d3f11fbbbbbf2222224766440f2200466644022f10ffffff2f2222666676022a00133311f22f44466645fa",
  "faa82ff2013333150222000a22f0023200a6262222220ff33f1182260142f200aaabaa822f02c76f46822f",
  "02822f06822f12ffffffc66f46a22f32822f02822f02f22f46c22f038affaaffffffa2ff16c66f468a2ff2",
  "8abf8a862f02a2ff0ff33f138aaf8bc6ff46bbbfbb8f2000c76444822000c66444822010ffffffc66444a2",
  "2f32822800822000f2ff44c220018af8afa2ff01aaa99c8220008a20f09331f1973511a2200fffffff8224",
  "01c2f000g150/22ff22f766440f220f8aaafc022210ffffff02f200222232f22a00022200f22f444222018",
  "afaa833f3f1f223140222000a22f046764486260f222f0ff33f1182260142f200aaabaaafaaaacfeccc8fa",
  "88fffffff8fa898ffffffffa888afaabf8fa8888fa888ffafcccfa889cffcecaff889afa99c8fa8888fa8f",
  "8ffffff8fac88afa88fffbf9f8fac89cff888afabaa02ff2847ff6c22ff2a02fffc8affb8ffffff02ff2f2",
  "2ff3f02ff282fff2af2ff6c4fff29ceffefffffff22ff3c0fff280afff8f2fff886ff2822ff2ff3ff398ff",
  "f2942ff28ffffff0a200f4f644f8aa88fffffff8aa89fffffff0a200f2a223f0a28ff0a20fffa2f4f4a2f0",
  "f8af8af2af00f2a2f1f0a200f0a20ff0a300f8eff0f2a200ffbbf9faa262f4af00faaabaf13f11157f5551",
  "3f11f9bf99d13f111ffffff13f11133f33313f9f157f555f3ff5553f1119bf9b933f11133f1f513f1111bf",
  "1f1ffffff97f51133ff1ff3ff11d7f55553f111bbfbbb"]

/-- Packed bitset 47 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask47 : Nat := sunMask% [
  "8fa888ffffffaaaaaa8aa88cg12/8fb888aaaffafefccc8af888faafccffffff8ff8ecaafa99faaf9d8fb8",
  "88eeeefe8fb88cceefcdaaa88ffbbf998aac89dbf999faabaa232000ffffff03200213200403f010ffffff",
  "fba88867767f1339118baa88ffffff4320039ffaa833f0012f21f403304f1b31f1033300872f0033f00ff7",
  "7f55a3262363f232abafaac76444c77644822040a22124822010ffffff822020fababac22800faa8cff32f",
  "f6d26021fff8aaa2f011a261148f200f8af0f0a2f32296f410a2f0fff77f55822401caf8a8baafaaffffff",
  "676f67f76f66666f66777f77ffffff666f66f66f76777f77eeefeef66f66666f67eeffeef6ff67eefffe66",
  "6f667f6ff6667f66f6fff6666ffff77f77e66f6766ff66ffffff2f2626ffffff2f22262f22262f2236ffff",
  "ff2f22262ff236ffffff2f2266ff2f67ffffffbffaae2ff22f2f23362ff2263f33f7afbabeaf26267f333f",
  "ff3f37aff62f6fff26efefff3fe12f5fe66f1ff4241ff175g12/1ff0243fa2361fa8241fa224g12/9ffbbd",
  "fff0253fe1341fa027ffa0f4ffffffdfe46f3fa22fffffffbfa4f57ff226ffabae9ff999dfffdd9ff999ff",
  "ffffbfff99ffffffdffdddbffbbb9ff9999ff999ffffdddffddd9ff9bfbffb99bfff9dfff999fff9f99ff9",
  "999fff9bbff99fffff9f9ffd99dfff99bffbbb262f2f776666222222666766223232ffffff3222226f6676",
  "622a22222222f22f67622227faffaa22f2332223362222222a23f2263f22aeaeabfffffffbbfbfa2f62366",
  "f666aaebaf0221f04f64f42222f20230f4g13/371f1f222f30229f04664f4f33ff562f2f38efff82ff0f1b",
  "aa9fc0220ff0a24f40230ff8664f02222fffbbff98224f1f2fff0g12/47ff5f02ff5113ff7502ff51fffff",
  "f02fff166ff7f02ff51fffffff2ff55ffffffcefffd66ff5533ff5502fff10ffff1g12/32ff5ff3ff5fc2f",
  "f515fff55affffb8affc8ffffffaaa8ccffffff9fa8d8ffffff9bb9dbaaaafa8ffcc88aa8f8ffafcccaf8c",
  "fcefcfcabf8e9faa9dc8aacc8baa8f8ceffccffffffaaa8effbbfd98aacc9caf8c8aaebeaffffff577f751",
  "3315113311513311ffffffff33111777777133f1533311ff33f55533111fffdfdffffff3731151331f11f3",
  "1f513ff1f9f351133311fff3f11b337335ff111bbfffb02f00047f44402f000g18/22f23f33f33302f8004",
  "2f400f2ff4f6ff223fafaafaef8f922ff14ffffff0ff0f002f00186f43022f02ff3ff11c3f401ffffffaaf",
  "faa02f400ffffff02f00012f00442f010ffffff02f00066f67602f9f002f040f6fff452f0458af8a833f11",
  "1ffffff06f0000bf1f002f00086f40032f00fffff99f7f55553f111aaffaa222f22476f548aafc8222f043",
  "f2ff2g12/232f3202ff00026f00f62f54533f11aaffa822ff41222f1f022f001b3ff1023f20b62f02222f0",
  "ff33f33822f01f6fff0aaafaa13b33157f7f513b13113b53513f13g13/33b33313bf3513b131f7ff7f53bf",
  "319ff9b933f131bbb9bd13f1311bb1f113b17197b53177f57ff3bf3593b531ffffffbbbbbb226421cfeccd",
  "f2200f022205f22013ffffff022001222333222811222223f22f454230019affa92ff00fffffff466445ca",
  "a8f9423001f6240166666ff33f15c66f4553f113baafeb82ff18cfffdc82ff1ff2ff1c8fff18ffffff8fff",
  "9affffff92ff1892ff1ffffffcc2ff1f8affb8g12/82ff189bfff9ffffffc6ff19b3ff1fffff1982ff19c2",
  "fff8ffffffcfefccffefccefefeecfefcccfeffcg10/ccffffffcfffccffffffffefcccfffcdffffecefff",
  "cdefefffdfffddcfeffccfffccefefeeffffdfffffddcfefcfffffccffefee022ff2476444466444032004",
  "f22010ffffff422000f33f33533bf1222262f22ff446644fcbf8ac26f2012221f50220040a20f0f2300086",
  "640032200ff33f118224f142f010aaebbab3337fd7755fb33f3f93315f93311fffffff93311fb7333f9339",
  "1fd7755ff33f5ff3333g10/55fb3311fd3311f9f31ff93311f97373ff7755ff33f1f93351fd3f55fbfbbbf",
  "2222224766440f22004f6644022f14ffffff2f3222667676022a00173311f22f44666645fafaac2ff20133",
  "33350222000a62f4023300a62f3222220ff33f13a3260142f200aaebaa822f02cf6f46822f02822f47823f",
  "12ffffffc66f46a23f33822f02836f02f22f46c22f078ffffaffffffb2ff36f66f468f2ff28ebf8a863f22",
  "a2ff2ff33f139aaf8fc6ff66bbbfffaf2220c76644822421c66445822010ffffffc66444e22f3282280182",
  "2000f2ff45e222018af8afb2ff11aaa99c8221018a20f09331f1d73511a2200fffffff822403c2f000g150",
  "/26ff22f766440f220f8aaafc422210ffffff42f200222232f32a00062600f22f444222018efaa833f3f1f",
  "223140222040a22f046764486370f623f2ff33f1182260142f200aaababaffaaacfecec8fa98fffffff8fa",
  "8f8ffffffffa888ffabbf8fa8888fa888ffafccefa899cffcecbffaabafa99c8fa8888fa8faffffff8fac8",
  "8afa88fffbf9f8fac8bcffc88afabab02ff2847ff6c22ff2b02fffcaaffb8ffffff02ff2f22ff7f02ff2c2",
  "fff2af2ff6c4fff2dceffefffffff26ff3c1fff281afff8f2fff886ff2822ff2ff3ff39cfff2942ff28fff",
  "fff0e200f4f644f8ab88fffffff9ba89fffffff0a200f2a223f0a28ff0b20fffa2f4f6a2f4f9af8ff3af00",
  "f3a6f1f0a200f1a20ff0a300f8eff0f2a200ffbff9faf2f2f4af00fbaafbf13f13157f55513f11f9bf99d1",
  "3f111ffffff13f1113ff33313f9f157f575f3ff5553f1119bf9b9f3f31133f1f513f3111ff1f1ffffff97f",
  "51133ff3ff3ff13f7ff5553f111bbfbbb"]

/-- Packed bitset 48 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask48 : Nat := sunMask% [
  "g147/bffffffffbffbffffffffeffbfffffffffbfbg26/efbfeg15/ebffffffffbbfbfffbffffeg18/bbfe",
  "ffbfbffabbfeg13/efe7ffe7ef6fefe77fffffffeff7fffffffff7g17/7f76fffffeff7fffff7f77ffffff",
  "feffffffff76ff7f7g15/7f7g12/effffffff77fffff7fff77g16/7g29/777g10/7g16/7f7ffff7g23/77g",
  "17/bfffffffffaf6fffafffffbf2fffffffff6g17/bf3g21/2fffffff2fffffffff3f3fffffffffeg35/bg",
  "11/3fffffffff7g13/7fffff3fff7f3g23/bg25/ag11/efffffefefffffffffbfffffffeg170/7e76f37ff",
  "7fffffff3bf3ff6fff7f73fb7f3373ffffffffefffefffffff23f3fff37fffffffffaf6bffffff6fffefeg",
  "23/efbffbg182/7fffff7fff7fffff7g35/7fffffff7g62/bg63/bfbfffbabg10/abg16/eg16/bfffffffb",
  "g146/bfffffefffffeff7g20/abf7ffb3ff7fbffffff7f7g11/77ffbffffeffffff3ff7fffffffaffffff3",
  "f77fe7f77g25/afffffbg11/bffbff33f37f67f37fffffffabfbff67ffff33fbff3fff7fffffff73f36fff",
  "ffeg19/6bfbfffbfbeff7ffefffff6ffffffff7f7ffffffffabg148/bfbg12/3ffbfb77fbffbg16/bf7f3f",
  "bf7fbffbffffffff7fbfffbffbg10/bbg10/bbg11/77fffff7g10/7ffffffffbfbbffffffffefffffff6bf",
  "fafabefff677fffffff2ff3ffafaf7f37bf7f3733g14/bfffef2ff3eg15/abg16/676ffffffff77feg11/e",
  "fbfffffefffffeg23/ag17/b3g11/3ffffag23/bbg29/3g28/efefffefefefefeg49/efeg17/efefffffff",
  "efefefeg17/efffffefffffeg152/77g10/7f7g17/7fff7fffff7fffff77g10/777g11/7fff77g11/7g10/",
  "777g178/bfffefffffefeffffbbfffefbfffffffffeffffffbbf7ff3bf7ff3ff7fffffffe3bf6g14/3g10/",
  "efffffffffefefff6g14/bbfefffffefffbg10/77f7fff6g10/7g17/3g26/6fffffeff3fffffbeg11/eg19",
  "/6ffffffff37fefffffeg158/7f7ffaff3ffabfbff6ff3g26/7g11/63f3g26/3bfbfff7f7fff7f7g15/bf7",
  "fffffbffffffffbffbffefffffafebffffffffefabg20/bg17/efffffefffffbfffffffbg12/bffffffffe",
  "feg27/afbbg293/bff77f77f3ff3ffbbfbfff7f37fffffff3bfbffffff7fb3fbff77f77g13/bbfbfff3f3f",
  "ff3fbffffffff3ffbg18/7g25/"]

/-- Packed bitset 49 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask49 : Nat := sunMask% [
  "g300/efeffff7ffffefe7ffffffffeff7fffffffff7g17/7g11/7fffff7ff7fffffffefffffffff7ff7f7g",
  "15/7f7g12/effffffff77fffff7fff7g17/7g29/777g10/7g16/7f7g28/7g28/af7fffafffffff7fffffff",
  "ff6g19/bg21/2fffffff3g21/eg47/3g23/7g35/bg37/efffffefeg188/7f7fff7g10/3bf3ff6fffff77ff",
  "ffbg23/2ff3fff3g10/ag41/bffbg188/7fff7fffff7g35/7fffffff7g126/bfffffbeg29/eg183/eg23/e",
  "ffffff7g26/7ffbffffeffffff3ff7g14/3ff7fffff7g43/bffbffbff3g14/bbfbg14/bg12/bfb7fffffeg",
  "26/bfbg12/6g10/7fffffffffbg163/3fffff7ffbg19/bf7f7fff7fbffbg10/bfffbffbg10/bbg10/bg12/",
  "77fffff7g10/7ffffffffbfbbg16/7bffbffbffff77ffffffff3ff3ffbfbfff7fffffbfbbg14/bfffff3ff",
  "3g34/67g38/eg23/eg35/bg23/bg61/efffefffffefeg49/efeg17/eg11/efefeg17/eg11/eg152/7g11/7",
  "g19/7fffffffff7g17/7g13/7fff7g214/efefffffffffefbfffffffffefffffffbf7g20/7g17/3g10/eg1",
  "1/efff6g17/efffffffffbg10/77g16/7g44/7ffffffff7fffffbeg31/6ffffffff7ffeg313/efefffffff",
  "ffefeg45/eg13/bg21/efeg27/efbg303/7fffffbffbfffff37fffffff3fffffffff7g34/bg14/3g21/7g2",
  "5/"]

/-- Packed bitset 50 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask50 : Nat := sunMask% [
  "g210/eg41/eg21/eg11/eg13/efefffffffffefeg43/6g17/7g17/6g35/effffffff77fffff7fff77g16/7",
  "g29/777g10/7g23/7g23/7g28/af6fffafffffbf2fffffffff7g49/3g21/eg47/3fffffffff7g13/7g35/b",
  "g37/efffffeg190/7f7ff37g10/3ff3g15/bfbffffffffeg11/2ff3fff3g10/affbg38/bffbg234/7fffff",
  "ff7g62/bg63/bfbfffbebg28/eg24/bg152/efffffeff7g23/7g33/bffffeffffffbg17/3f77ff7f77g43/",
  "bffbff33f77ff7f3ffffffffbffbg26/73fb6fffffeg19/7bfffffbffffffffefffff7g10/7fffffffffbg",
  "163/7ffbff77fbg19/bg23/bfffbg13/bg24/77fffff7g10/7g28/6bffbffbffff677fffffff3ff3ffffbg",
  "12/bg14/bfffef3ff3eg16/bg16/e77g23/efffffffefffffeg42/bg11/bffffbg23/bbg60/efffefffefe",
  "feg49/efeg17/efffffffffefefefeg17/eg11/eg152/7g31/7g27/7g13/7fff7g208/efffffffefffffff",
  "ffefbg28/bg11/3bg16/3g10/efffffffffefefff6g14/bffefffffffffbg10/7ff7g14/7g44/7g14/bg32",
  "/7ffffffff3g178/bbfbfffffbg38/ebfbg57/bg22/efffffefefffffffffeg41/efffffeg13/bg12/bfff",
  "fffffeg29/efbg297/77f77f7ff7ffbg17/3g35/bg12/7g10/3g21/7g25/"]

/-- Packed bitset 51 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask51 : Nat := sunMask% [
  "g147/bffffffffbffbg52/bg18/bffffffffbbfbfffbffffeg18/bg10/afbfeg13/efeg11/e7ffffffffeg",
  "12/7g17/7g17/7g19/7eff7f7g15/7f7g12/effffffff77g27/7g30/77g10/7g16/7ffffff7g42/bg11/eg",
  "11/7fffffffffeg41/afffffffeg21/eg35/bg11/bg59/bg25/eg11/efffffefeg194/7g10/7g11/77ffff",
  "fbg22/7ffffff3g238/7fffff7fff7fffff7g35/7fffffff7g62/bg63/bfffffbebg10/ebg16/eg24/bg14",
  "6/bg11/eg29/bbg29/bffffeffffff3g10/affffff3g34/ag17/bg12/7f37g19/37ffffbg11/73fb7fffff",
  "eg19/7bfbfffffbg12/6ffffffff7f7fffffffffbg148/bfbg24/bg16/bf7f3fbf7fbffbffffffff7fbfff",
  "bffbg11/bg10/bbg11/7ffffff7g10/7g158/bg11/eg23/eg35/bg23/bg61/eg11/eg49/efeg17/efeffff",
  "fffefeg33/eg153/7g59/7g12/7g16/7g201/efeg11/bfffffffffeg12/7bf7ffbg11/7ff7g14/3g10/eff",
  "fffffffefeg31/bg17/eg10/7g17/3g26/7fffffeffbffffffeg11/eg19/6ffffffff7g307/bffffffffef",
  "eg11/bg72/bffffffffefeg27/efbbg293/bffffffffbffbg11/bffffffff7fffffffff7ff7fbg27/bfbff",
  "f3fbffffffff3ffbg18/7g25/"]

/-- Packed bitset 52 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask52 : Nat := sunMask% [
  "g159/bg11/bg11/bg28/bg39/eg19/bffffffbffefbfeg13/efefffe7efffffef7fffffffeg12/7g17/7ff",
  "7g35/6ff7g17/7g14/effffffff7g10/7g47/777g10/7g23/7g24/7g29/efffefffffffafffffffffeg41/",
  "efffffffeg11/7fffffffffeg133/eg11/efffffeg11/bg178/7f7fff7g13/7ff7fffff73ffff73f7g20/7",
  "7f7fff3g244/7fff7fffff7g35/7fffffff7g62/bg69/bebg10/eg17/eg24/bg152/efffffeg26/7g15/7f",
  "7g11/7fffbffffeffffff3g10/effffff3f7ffeg53/77f3fff7f3g11/bff77ffff7fffff7fff7fffffff73",
  "f37fffffeg19/7ffffffffbffffffefffff7ffffffff7f7fffffffffbg168/b77g21/bf7f7fbf7g13/7g44",
  "/77fffff7g10/7g164/efffffeg23/eg30/7g90/efffefffefffeg49/efeg17/efefffffffffefefeg23/e",
  "fffffeg166/7g17/7g28/77g28/7g11/7g183/efffffffefffffbfffffbfffffffffeg18/3ff7ffffffff3",
  "bf7g14/3g20/efefff6g15/bfffffffefffbg28/7g17/7g26/7g47/7ffffffff7g181/bfffffbg99/bffff",
  "fffbg14/efffffefeg11/bbg80/efeg27/efbbg305/bfffffbg24/7ff3ffff77ff7g14/bfbfff7f7fff3fb",
  "ffffffff7g21/7g25/"]

/-- Packed bitset 53 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask53 : Nat := sunMask% [
  "g12/efefefbfaeeg16/eefaefffffeffeffffffffeg10/affeefaeffffffefffafbeefeeeeffffbeefeeff",
  "efffaeg10/bg10/effefffe6faffffffafa7f23fa766fff6f3fffffffffeea6ff7g20/efa77fbffeeb3fff",
  "e3fff7ff6ffe6fffffff6fb7e2afbf72fffe7fffffffffaeebfff67aafafeef7eefef7fe66efef66efefee",
  "feef76ffffffeffe66fefffef7fff7g13/6ef67g11/7feefffffee6ffefeffefff66f7ff77f6g11/6ee6ff",
  "ffffffeefeeffffff676f67ff6fe7676ff6f77f77ffffff6fffeef6ef7eg18/666ff7eeg16/667f66ff6ff",
  "f6ffffff7fff6f67g10/66f6ffffffeffffffffaffeffffffaf2ff66ffff6ffaffeffffff2ffff6g23/7ff",
  "ffffbffffeffffffff7fff2ffff63f3fffefbffeafbff6ff3g20/effefffffefffffeeff3ff7777ff777g1",
  "2/3ff6663fb77f3faff6g18/bffffffff7e7ffffff3fa667fffeg10/e6ffffa67fffffffbfa6ffffffeeff",
  "afeeg146/eg15/77676ff2f6ffffffff3ff6e27fe676f3ff7373f773ffffff76f767ffffff32f7f7fa6fff",
  "37f7ffbaefffff7f62beeeebg12/b2f6ebfff66ebbg154/e7ff7fefff73fffffff6ff73g12/7fff7ff6fff",
  "3fffffff6ff77ffffffeeg11/7ff7f77fff37g18/6ff7ffffffff6ff7fffffffeffffffbfffbffffffbg14",
  "/efaffffffbffffbeeaefag16/eeffffffeefefebbfffffaefffeeaeeabaafffefffeefffffffaaeffffff",
  "ffbbaeeffafeeaafefeeg145/2f6ffeffefe2ff772g18/2ff67f37f7733ffefa77f777f6ff7f6ff777fafe",
  "ffeefffffag10/2fffff6ff673a6f672fag11/bff7bg13/6feffffffffaff76273f777f2f6f2ffffffaffe",
  "ea66f6772ffffa7bf773f7fff772f767fefeeebbfffbffffff36ff6f2bffffeffefaf7ff62faf67fffffff",
  "f7f77ffbf7ffaaffeg146/7bffb7ff7ffffb7f3fbb7f7g19/7b7f337bff7fffffff7fffffbbffbbffffbf3",
  "f7f3fbffff33f7f7fbbfff7fb7f3g18/b3b7fbg14/effbffeeffffaf6fbfafeff73773ffffff3ff76fbea7",
  "7336ff737777fff6ff67ffffffbeffeb3ff7efffffff766e67feaeff7fbff3f666f3f6e77ffffffff66fef",
  "ffffffbebfeffffffaeffffeffff7g19/affffaffffffb3ff7af3ff7ffffffef3ff7feffffeg13/3ff7bbb",
  "g11/7ff7ff3ff7g14/bfffeg11/effefeeefefefefffeeffeffeg10/eeffffffefffeeg10/eeefffefffff",
  "eeefffeg13/efefffffffffefefeeg14/efefffffeeffefeeg145/3b7fff77f7fffffffbb37fff3377ffff",
  "fffbff7ffb7f77ff73f7ff7ff7ff7ff7fff37g15/37ffff3ff7fbf3fffffbf7fb73f7fff77fffffffffbbf",
  "fffff77fbfbfffffaffaff7f772f2f626f6f6eg12/2fffe27fff77ffffff7f7ff3ffffff6fff67ffffef2f",
  "ffe3ffff7f2f2f767f6fff6f7feebfef72ff6fffffffffbf2febfffffaafeffefaaffaef6f7eff2f63e32f",
  "67f23f7fffffffefff66feff73fffffff37f73f6ff76f33f7g14/3fffff66f66ef2fffefbfebee3f6ag13/",
  "aafeffeff6efbbg10/7f777efff63e7ff67f2f6f2fffffffff666e6fff2eefe67g10/efeff76bffffffbbf",
  "ffbffffffa2f76fag10/bfff773f2f67ffffffff6f66fffff7g158/7666fffa76ffbag15/6ff667fffffff",
  "f2ee37f7777ffffe7622f73aefefbffffffffe77f222f6f3b3fffff7667ffbfffffbfffffffffb22e6g16/",
  "efaefeefeafag11/affag11/bffffffafaffag11/eefaffbeffefefffffbffefffffffffbfaeffffffffaf",
  "aefag14/eefffffefaafag292/3f7fb7ff7773ff7ffbbg22/3fff73b3ffff77f777f7ff777fff7bbbfffbf",
  "ff7f3f3ffffbbfffb3g11/bff77g17/7ffbf77bbfffff"]

/-- Packed bitset 54 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask54 : Nat := sunMask% [
  "g12/efefefbfaeeg16/eefaefffffeffeffffffffeg10/affeefaeffffffefffafbeefeeeeffffbeefeeff",
  "efffaeg10/bg10/effefffe6faffffff2fa7f23fa766fff6f3fffffffffeea6ff7g20/efa77fbffeeb3fff",
  "e3fff7ff6ffe6fffffff6fb7e2afbf72fffe7fffffffffaeebfff67aafafeef7eefef7fe66efef66efefee",
  "feef76ffffffeffe66fefffef7fff7g13/6ef67g11/7feefffffee6ffefeffefff66f7ff77f6g11/6ee6ff",
  "ffffffeefeeffffff676f67ff6fe7676ff6f77f77ffffff6fffeef6ef7eg18/666ff7eeg16/667f66ff6ff",
  "f6ffffff7fff6f67g10/66f6ffffffeffffffffaffeffffff2f2ff66ffff6ffaffeffffff2ffff6g23/7ff",
  "ffffbffffeffffffff7fff2ffff63f3fffefbffeafbff6ff3g20/effefffffefffffeeff3ff7777ff777g1",
  "2/3ff6663fb77f3faff6g18/bffffffff7e7ffffff3fa667fffeg10/e6ffffa67fffffffbfa6ffffffeeff",
  "afeeg146/eg15/77676ff2f6ffffffff3ff6e27fe67673ff7373f773ffffff76f767ffffff32f7f7f26fff",
  "37f7ffbaefffff7f62beeeebg12/b2f6ebfff66ebbg154/67ff7f6fff73fffffff6ff73g12/77ff7ff6fff",
  "3fffffff6ff77ffffffeeg11/7ff7f77fff37g18/6ff7ffffffff6ff7fffffffeffffffbfffbffffffbg14",
  "/efaffffffbffffbeeaefag16/eeffffffeefefebbfffffaefffeeaeeabaafffefffeefffffffaaeffffff",
  "ffbbaeeffafeeaafefeeg145/2f6ffeffefe2ff772g18/2ff67f37f7733ffefa77f777f6ff7f6ff777fafe",
  "ffeefffffag10/2fffff6ff673a6f672fag11/3ff7bg13/6feffffffffaff76273f777f2f6f2ffffffaffe",
  "ea66f6772ffffa7bf773f7fff772f767fefeeebbfffbffffff36ff6f2bffffeffefaf7ff62faf67fffffff",
  "f7f77ffbf7ffaaffeg146/7bffb77f7ffffb7f3fbb7f7g19/7b7f337bff7fffffff7fffffbbffbbffffbf3",
  "f7f3fbffff33f7f7fbbfff7fb7f3g18/b3b7fbg14/effbffeeffff2f6fbfafeff73773ffffff3ff76fbea7",
  "7336ff737777fff6ff67ffffffbeffeb3ff7efffffff766e67feaeff7fbff3f666f3f6e77ffffffff66fef",
  "ffffffbebfeffffffaeffffeffff7g19/affffaffffffb3ff7af3ff7ffffffef3ff7feffffeg13/3ff7bbb",
  "g11/7ff7ff3ff7g14/bfffeg11/effefeeefefefefffeeffeffeg10/eeffffffefffeeg10/eeefffefffff",
  "eeefffeg13/efefffffffffefefeeg14/efefffffeeffefeeg145/3b7fff77f7fffffffb337fff3377ffff",
  "fffbff7ffb7f77ff73f7ff7ff7ff7ff7fff37g15/37ffff3ff7fbf3fffffbf7fb73f7ff777fffffffffbbf",
  "fffff77fbfbfffffaffaff7f772f2f626f6f6eg12/2fffe27fff77ffffff7f7ff3ffffff6fff67ffffef2f",
  "ffe3ffff7f2f2f767f6fff6f7feebfef72ff6fffffffffbf2febfffffaafeffefaaffaef6f7eff2f63e32f",
  "67f23f7fffffffefff66feff73fffffff37f73f6ff76f33f7g14/3fffff66f66ef2fffefbfebee3f6ag13/",
  "aafeffeff6efbbg10/7f777efff63e7ff67f2f6f2fffffffff666e6fff2e6fe67g10/efeff76bffffffbbf",
  "ffbffffffa2f76fag10/bfff773f2f67ffffffff6f66fffff7g158/7666fff276ffbag15/6ff667fffffff",
  "f2ee3777777ffffe7622f73aefefbffffffffe77f222f6f3b3fffff7667ffbfffffbfffffffffb22e6g16/",
  "efaefeefeafag11/affag11/bffffffafaffag11/eefaffbeffefefffffbffefffffffffbfaeffffffffaf",
  "aefag14/eefffffefaafag292/3f7fb7ff7773ff7ffbbg22/3fff73b3ffff77f777f7ff777fff7bbbfffbf",
  "ff7f3f3ffffbbfffb3g11/bff77g17/7ffbf77bbfffff"]

/-- Packed bitset 55 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask55 : Nat := sunMask% [
  "g164/effffffeg38/eg41/eg19/eg29/efffefefffffef7g10/eg27/7ff7g15/eg12/effffff7ff7g40/e7",
  "7f7fff6fff67g16/7fffffffeg21/677fffeg42/67g10/66g29/2fffefffffffag59/7g21/efffffff7g49",
  "/7g13/3ffeg32/bg26/eg10/eeffffeeg10/bg179/ef7g13/3ff6g17/7g20/3ff7ffff6fffffffffbfffff",
  "ffff7fffeeg23/77fbg159/7g17/7g59/7fffffff7g21/7g100/efffbfffffbeg10/bg18/eeg15/bg160/e",
  "ffefffff7g20/3ff6g33/bffffeefffffag10/2ffffffff67fe6f67ffeg46/73ff7ff2f6ffffffffbffeff",
  "feg14/7fffffff73ff7ffefeffbbg16/6bg11/7ff7ffeff7g10/7fffbf7ffaag163/7g28/bg23/bfffbfff",
  "fffff7g46/b7g23/effffafffbfafffff377fffffff3ff7fffeag10/777g14/beffffbff7g15/efeff7g12",
  "/6ef7g31/eg48/bg16/eg23/bbg60/efffeg59/eg17/eg11/efeg17/eg166/7g47/7g29/7g49/7g18/7fff",
  "ffff7fff7g43/6fff7g17/7fffffff7fffff7fffffffef7fffeg11/efffffffffeg11/efffffffefffe7ef",
  "7ff6ff7g14/eg11/7ff7ffffffff7g17/7g10/eg11/eeff7g14/eeffffeff7g14/7ff7g14/2g17/eg22/eg",
  "11/bbg16/bg18/6ff7ffffffff6ffffffff7g158/7f7fffff7fffbg46/63ffffbg23/7ffffffff7g21/eg2",
  "5/effffag11/ag39/efbfffeffeg23/effffffffeffeg16/efffffffffag299/7ff77ffff7ffbg36/7f77g",
  "13/bg12/7g10/3g14/77g22/77fffffff"]

/-- Packed bitset 56 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask56 : Nat := sunMask% [
  "g20/eg21/aeg34/eeffffffefffffffffeeffffffbfffeeffffffag11/bg10/eg22/7feffffffeg41/7g32",
  "/6g14/eg10/efffffffffefeg29/eg40/7g18/eg15/effffff7g18/eg11/eg21/67g23/eeg21/777g33/6f",
  "fffff7ffffff7g11/6g33/7fffffffeg59/7g15/efffffefffffff3g23/eg39/bfffffbfbg36/7g17/eg11",
  "/6ffffbg11/bg177/7f7ffffff6ffffffffbg20/7ffffffff7ff7g16/6g17/7fffffeeg183/7g17/eg59/7",
  "g10/7g18/eg55/effffffffbfffffefag51/bbffffeg12/bfeg10/bffffbfeffeg158/eg26/bfffffbg35/",
  "eg17/2fffff7ff7ffeff6g50/77fffff7f6ffffffffbg29/73f7g26/efffffeffffff7fffffbfeg15/bf7f",
  "febg192/bg22/bg29/bffffffbg23/bg23/eeg10/eg15/bfffffbeag52/efeffffbffffeeffffeeg23/bg5",
  "8/3g11/7g28/bbg11/7fffffbg36/efffffffffeg59/eg17/eg11/efeg17/eg11/eg154/7g17/777ffffff",
  "ffbfffffbg12/7g12/b7g15/37fffffffffbfffffffbg11/7g11/bg11/bg21/efeg89/efffffeg11/affff",
  "fffffefeg11/efffffffffe76ffff67g16/eg11/77g10/77g16/7g10/efffffefffffee7g17/eg22/7f7ff",
  "ffffffe7fffff7f7g14/eeg25/7g26/bg14/7fffafeg190/eg35/7fffffffff737g27/3bffffff7g23/6g2",
  "4/eg58/bg30/effffffffeffeg16/effffffeffeg299/7ff7g32/bg12/7f7g27/3g10/3g14/7g23/7fffff",
  "fff"]

/-- Packed bitset 57 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask57 : Nat := sunMask% [
  "g162/7fa77ffff7g11/eg28/bg33/7fffffffff7g15/bfeffff6ffffbfeffffffff7ff7fefefffefeffffe",
  "ef7fffffffeffefffffffff7g17/7ff6g14/eeg10/efeffffff6ff7g17/6g11/effeffffffff7ff7fffeff",
  "f67g16/efffffffef7g19/677fffeg25/6g28/67feg27/efffefffffffafffffffffeg59/7f7fffffffffe",
  "fffffff7g71/bfffffbg31/eg57/bfeg163/77e77ff2g13/eff7fff7ff3ff7f73f7ffffffff77f76ffffff",
  "f76fffffa7g10/eefffffff6fffeeeg203/7g13/7fff7g41/7fffffff7g21/7g97/eeg11/aeg10/eeg17/e",
  "eg12/effafeefefffeg157/eg26/eg15/7f7g11/7fffbffffeeg16/effffffff6ffe6f6g50/7bf77ffaf6f",
  "fffffffeffeff6effff7fffff7bff7fffffff7bf76ffefeeg19/6ffffffffeffffffefffff7g10/7fffbf7",
  "ffeaffeg165/bg23/bfffffbg107/bfffffbfffff777g19/77ff7f7777g59/77ffffffff77g51/eg30/7g9",
  "0/efffefffffffeg51/eg17/efefffffffffefeg187/7g41/7fffff7fffffffff77g16/7g11/7g11/7f7g4",
  "1/7fefffff7fff7g13/eg17/7g11/efff6fffffef6fffefffff7fffffff7f7g13/7fff7g11/bfefffffffe",
  "g11/efffffffafffebaffff2bf7fffffffeg18/3g11/3bf7g14/3g20/efeeff6g14/ebfeffeff6fffbg28/",
  "2g17/6g26/7g47/7ffffffff6ffffffff7g158/7f7ffffeffffbag15/effeg14/7g11/67g18/e7ffffffff",
  "7ffffffff6g21/abeg20/effeffefeg11/bg39/eg32/effffffffefeeg17/efffffeffefbg310/bg29/3ff",
  "ff77f7g15/bfffffff7fff3g10/7g38/7ffffffff"]

/-- Packed bitset 58 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask58 : Nat := sunMask% [
  "g147/7fbg12/7faf7eg15/efbg26/afffffffff7g34/2fffeg10/affbffffffffaffef7fffefffffefffff",
  "feffffffeff7fffffffeg10/eg19/6eff7g13/eeg15/efff76ffff77feg11/eeg11/effeg18/77fff6f77f",
  "f7g13/6effeg19/66ff7g30/7ffffff7fff7ff7g11/6g17/ag15/6ffff7ffefffffffffeffff7g23/7g20/",
  "7g15/efffffefbfffff7g23/eg42/e7f7fbg36/7g29/6fffff77g21/bg149/eg15/7f67g17/eg14/7ff773",
  "fffffffff7f7g14/6g17/7f72ffeg18/6fbg181/6ff77g12/7g18/6ff77g22/7g38/eff7fffffffeffffff",
  "bg27/eg11/beeaffag54/effffeg25/affffefeffeg147/6fffffffeg27/eff7ff7f3fffffffff7g20/eg2",
  "3/6ff7f7eff6f6g17/bg15/eg14/7bf777fef6f6ffffffeffefb6ef6ffffffff7bf773fffff7fag34/effe",
  "fbfffff2fef67g10/77ffbf7ffeag150/bg41/bg119/bg23/bg59/bg35/bffffffffbg30/effffbg25/7g6",
  "5/bg15/effeffeffffffeffffeffeffeg48/eg29/efeg17/eg11/eg149/bfffffff7ffffffffbfffffff77",
  "g16/7g12/7fffff7fffb7g15/bg24/bf7g14/bbg11/bg21/efeg15/effffbg17/bg50/effaffeg11/affbf",
  "fffffefeffefeeffeefef7effffffe7ef77f6ff7fffffffefff7g14/7fff7f6ff77g19/7g16/efffffeeff",
  "7eg13/eeg22/7ff77g13/7fff7g10/7ff6fffag23/bg35/bffff73feff7ffffffffeff7fffff7g170/bag1",
  "5/eg17/7f7f7ffffffff22g19/7g15/7f7fffbg16/a2f7g16/efafffefeg17/eg11/bg23/effag17/eg21/",
  "efaeg16/effffffeffefag292/bfffbg13/bg34/77f7f7g11/bg13/3g49/7ffffffff"]

/-- Packed bitset 59 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask59 : Nat := sunMask% [
  "g147/14afffffffff9fafffffffff9dbffffffffabg10/bf7bfffbefffffffffbddfffffeeffff6g15/b9f",
  "fffbffbffff6eg14/bffbfffbffffbfeefff7efffffffffabfbffffffffa3g10/a3ffffbffbf3bffbg13/3",
  "73fbg13/773fffffffffbfbfbf7f3ebf7f7g15/3b7fffbfbeffbbfebfffffff7ffefffeg29/ef7eg10/eff",
  "ffffff77g10/7ff6g15/effef7ff6g21/7g17/bg23/bbg10/b7g17/3g40/3bffffbbfffff7g17/7g18/eg4",
  "5/bg35/eg11/eg11/efffffeg210/7fffffffff3fffbf3g11/7f7fffffffff3fffff3g21/ag19/bfffbg15",
  "/9f9fffdfdffabfbg21/9ffffaffbfbfdf9fffdg19/bfffffffbfbg10/edfdfffdffffefffffeg10/bbdf9",
  "g29/dg28/7fffff7bg23/dg10/7g12/9g29/bffffdffffffbffffcg10/9fdg21/9fffffffbffffd9fbfbg1",
  "9/dfffffffbebg11/9f9ffffddfffffffffdg11/dfdfff9cfffffebg147/3eaf7f5cdfff9f9g21/3ffffff",
  "fbfffdfdf7f5eg10/3fffbfbg25/8f3f1cffffdfffff7g13/9fffffffbffefffffdg12/9fffffff7ff59ff",
  "fffffffbfffffffff3fffbfbf76ffffffff3f35ffbfbe9g19/bfbfff7fbfbf7f7efffff5ffffffff7f7fdf",
  "ffffffbfffffffffefffffdffeffcffffffffeffbg13/bfffbfbfffbg13/bfff9fbfff8fbfffffbg11/bff",
  "fbfbfff8ffefffffeg10/bfffbfffffffbfffbffbf79fffffffff9g11/9g16/bf7bffbf7dg16/79fff9f9f",
  "fff7ffffbg10/b9f9fff37bfff57fffff7g10/5fdg160/d9ffffddg16/d9g19/3ffd9g13/7ffdffffff9g1",
  "9/bfff9g16/dffffffff3fff9g17/efffffdffeffeffffffffeg44/dffffecffffeg15/efffffffecffefe",
  "eg22/efffffeeg146/b77fffffdg15/315g10/1g10/bf5fffff7fffffffff33g18/dg10/9ffffb9dfff7f7",
  "g16/dfffffddfffbbg148/bfeaffffffffbg11/bffaffffffffeg10/bbffffbffeffffffffbbg16/bg12/a",
  "ffag10/eeg14/bfffffffefffbg17/bg10/7fffbg13/3bg22/bff7bfffffffbff7fffffdffffffffbfff9f",
  "3bff9g10/5ffffffff73ffffbffdg156/bfffffdg15/bf9fffffffffbg31/dg15/bfffffffffbfbf9fffff",
  "dg19/bfffffffbg11/bfbffffffffeg11/bdf8g21/dd9fffbg11/dddg27/9faffffffffedfeg22/dfffbbf",
  "ffffffff7g35/3fffff3g47/bfffff3fffff7g23/bg157/379fffffffffbg11/bfbfffffffff7ffffff7ff",
  "3fff9f7ff7g14/bfbfff3ff7ff3g13/bf9g16/7g17/dfffffff"]

/-- Packed bitset 60 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask60 : Nat := sunMask% [
  "g147/bg11/bg11/bg40/bg30/bg28/bg11/bfeg15/eg11/e7g39/777g15/777g17/7eff7f7g15/7f7g12/e",
  "ffffffff7ffffffeg29/eg22/77g10/7g18/effff7g24/7g17/bg24/bg29/7g40/3bfffffbfffff7g82/bg",
  "47/eg17/eg505/7fffff7g35/7g70/bg69/bebg11/bg195/7g47/7g17/bg29/3g35/bg32/7g29/6g10/77f",
  "ffffeg41/7g10/7g160/bf7g22/bg16/bf7fffbf7g17/7ffffbg11/bg10/bbg11/7ffffff7g10/7g316/eg",
  "11/eg71/eg192/7g22/77g40/77g220/bg23/bg22/bbffffbffeffffffffbbg16/bg42/bfffffffefffbg2",
  "8/7g17/3bg25/7ffffffffbg17/bfffff3g14/7ffffffff73ffffbg301/bg10/eg11/bg72/bg10/eg29/bb",
  "g293/37g10/bg11/bg18/7ffbg29/bfffff3g13/bg18/7g25/"]

/-- Packed bitset 61 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask61 : Nat := sunMask% [
  "g147/77bg23/bg20/bf7bffffefffffffffbfffffffeg30/bffff6eg14/bffbffffffffbfeg15/eg11/eg4",
  "0/77g34/7ffeff7g17/7g14/effffffff7ffffffeg29/ef7eg19/77g29/effef7ff6g21/7g17/bg54/7g40",
  "/7g12/7g82/bg276/7fffffffffbfffbf3g11/7f7fffffffff7fffff3g21/ag19/bfffbg202/7fffff7bg3",
  "4/7g42/bg59/bg37/beg49/efffffeg148/7fbg11/bg21/7fffffffbfffffff7f7g11/7fffbg27/ef3f7g1",
  "1/7g13/bfffffffbg32/7g29/6g10/77fffffeg35/efffff7g10/7g160/bf7g39/bf7bffbf7g18/bfffffb",
  "g40/7g10/7g207/bfffbg13/7g59/3fffbg26/eg11/eg50/eg20/eg14/eg29/eg147/7g23/7g11/7g29/7g",
  "220/bffbg20/bg28/bffefffffffffbg16/bg12/effeg10/eeg14/bfffffffefffbg28/7fffbg13/3g26/7",
  "bg31/bfffbg10/7g174/bg23/bg97/bg21/bffffffffeg11/bffag23/bg47/effffffffeffeg26/bg10/7g",
  "35/3fffffbg53/3fffff7g181/77bg33/7ffffff7ffbfffbffff7g14/bfffff7fffff3g32/7g25/"]

/-- Packed bitset 62 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask62 : Nat := sunMask% [
  "g147/bg11/9fefffffffff9dfffffffffag19/eg10/ddfffffeeffffeg16/bg28/bg11/bfeeg14/effbfff",
  "fffffabg10/bg11/bffbg33/bfffffffffbfbfbfffbebf7g17/3bg11/bfeffffffff7ffefffeg29/ef7eg1",
  "9/77g10/7g18/effef7ff7g21/7g113/7g12/7g17/7g64/bg344/bg23/bg173/dg34/7bg23/dg10/7g42/b",
  "g11/bffffdg50/bfbg27/bebg11/bfdffffddfffffffffdg11/dfdg10/eg150/bffffcffffff9g35/dffff",
  "eg14/bg29/bffeg24/bg16/dg12/dg10/5dg28/6g10/75fffffedg40/5g10/7fdg23/dffeffcffffffffeg",
  "46/bfffdfffffffbg17/bfffcffeg16/bg20/7g22/9g18/7fffbf7dg16/79fff9f9g20/bbg11/dffffff7g",
  "12/dg160/dfffffddg16/d9g22/d9g16/dffffffdg23/9g16/dg12/9g26/eg11/eg50/eg20/effffffffef",
  "ffffeg29/eg147/7g23/7g41/7g220/bffbg20/bg11/eg16/bffefffffffffbg16/bg12/effag11/eg14/b",
  "g11/bg46/7g23/bff7bg16/dffffffffbfff9f3g14/5fffffffffbg306/bfbffffffffeg11/bdf8g21/dd9",
  "g16/ddg27/bfaffffffffedfeg26/bg46/7g53/bfffff7fffff7g181/37bfffffffffbg30/7ffffffbg31/",
  "3g13/bfbg16/7g25/"]

/-- Packed bitset 63 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask63 : Nat := sunMask% [
  "g147/54bg11/afffffffffddbffffffffag11/bf7bffffeg17/efffff7g29/6eg14/bffbg10/eeffffefff",
  "ffffffeffbffffffffag11/bg10/bbffbg49/7ffebg19/3g11/bbfeffffffff7ffffffeg29/ef7eg50/eff",
  "ef7ff6g21/7g72/7g40/7g12/7g36/eg45/bg286/bfffbf3g23/7fffff3g21/bg19/bfffbg15/dfbfffdff",
  "ffeffbg39/dg27/bg19/dffffefffffeg10/bbffbg58/7fffff7bg34/7g59/cg48/bg31/beg55/eg149/ea",
  "fffdcffffffbg39/deg14/bg31/deg24/bfffffffbffefffffdg23/5g28/76g17/eg35/efffff5g10/7g28",
  "/effeffffffffeg22/bg23/bg11/bg17/bfffeffefffffeg31/7g22/dg18/7fffbf7g22/dfbffff7g24/bf",
  "ffdffffff7g173/dg24/bg19/bfffbg64/dffffffff3fffbg17/effffffffeg11/eg50/eg20/eg14/eg29/",
  "eg146/b77g21/b7g22/bf7fffff7g53/7g27/bg149/bfeag20/bg11/eg16/bffeg26/bg12/effeg10/eeg1",
  "4/bg11/bg32/bg13/7g38/7fffffdg14/bbffbg10/5fffffffffbg164/bg23/bg97/bg21/bffffffffeg11",
  "/bdfag23/bg56/edfeg26/bg10/7g35/7fffffbg53/3fffff7g181/77bg40/7ffbfffbf7ff7g20/7ff7ff3",
  "g32/7g25/"]

/-- Packed bitset 64 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask64 : Nat := sunMask% [
  "g147/773ffffffffaffaffaefefffffbfffffffffeebffffffffbf73fffeeg16/eebg32/ef66fffeg10/af",
  "f3fff6ffffefeef7ffe6f7ff66faaffaf3aff7ff2f3g11/2fffbfbaf33ff3feg29/aefbefffffffefff6ff",
  "ff62fffff6g13/26ff3faffaffaafaefffffff7ef67ffeffff7fff6ff7f77g11/7f66f7ef77f77feffeg18",
  "/efffffffefffeffffffffeff6fffff6ffffffff7g10/e6ff7f6ffefffffffffbeefffffffffafffffa6f7",
  "ffaebg10/677fff6f7fffffffff6efffff67fffffffffeafffffffffefbfffffffff77f7ffbebfffa62fff",
  "777g17/6fffefffffffeg12/eg22/afffbfffffbfffffffeg17/bfffffeg53/afffbfeeg146/3f7fffe6ef",
  "fbbffbf7e7g17/6efff7677f37f73f2f627fffff7g13/6fffff27f36ffffffff6fffff3f62ffaeag14/af6",
  "f3fffffffaefaffbbffbffeefefeaffaf3b6feg21/ef7ffbff3fffefff7fff7g19/afffefffffffefff6ff",
  "7efff766f6g13/aaffbf3g27/bg11/bg11/7f7ff7ff7ff73fffffff6ff77g19/7ff77g11/7g16/7fffffff",
  "f6fff7g13/bffeffffffffbg12/affag11/bffaffafffffbg11/eg19/aeffefffffffeffffffffeeg25/af",
  "feffbefeeg145/3f6e2ffffeefafffbg21/6bffff7b3fbfffff3f6afffffeffffffffbfffffeg21/6fff6a",
  "7f6f6b6fff6g13/3fffffffaffaffffeeg16/677fff677fffffffff677fef6fffffff7fef667fefff7ffff",
  "fffffeeg22/7f7fff6f7fef667ffff7g10/7f7fffffffeffeff33ff3ffeffefaaffaf3bff7ff6ff3g14/3f",
  "f3fbfffbfefff7fefffeg11/efffffffe6g14/7ff7ff2ff2ff6ff6g16/6fffffafffeffff7g15/b73g21/b",
  "7ffffbf7g11/7g11/bg11/bg10/7fffff77fffbfbfffff7g10/7g15/7ff73ffffffffbfffffbf7fff373bf",
  "ffffffff733fffffff7ff73f7fffff7ff77g10/bbg26/bffbf73737fff77ffffffff77ff7g13/7ff7g14/b",
  "ff7effff7ag11/bfffffff3fffbg23/eg40/7ffffffffbfffbf3g15/effeffeffeffefffffeffeffeg35/e",
  "g11/effffffffeg11/effeffffffffeffeg14/eg14/eg145/bb77fffff7ffbfffffbbfffffb77g10/77fff",
  "f7fffbbf7fffff7fffff7g45/bf3g14/bbg11/bfbg10/667fffffafff67eg15/6a3ff7677g11/7ffff66ff",
  "fffffbfeffffffeffb7737fffffffe76f6ff77fffebf3fff7g11/b6f3fbfffffaffbefbbfeaffefe6fbbff",
  "bfbafffffbfbg11/eg14/3ffa7f6ffeg20/2ffb7ffffffffeff6fffffffebfaeg13/eaffff6ffeffbbg16/",
  "bbg11/7f33g10/7ff33f3ffffffffbffbg29/bg15/bffbffbfffff7f7ffffffff33ff3fbff3g158/7f77ff",
  "faffffbaeffff26f2fffffffff663g16/67f6ffe6g19/ee776fffffffff7ffff7666ffb7eg14/22efffff6",
  "6ffaafeffffefafffefeffeg11/bffafffffffffebbffffbffffffbfffefffffffeg20/eg12/efefffffff",
  "faebeffeg11/eefffffebfffbfbffffffff7g20/bbg10/2ff2ff7ffbffffffff3ff6ff6eg19/effbg18/af",
  "6ff6effff7g12/bf6ff6g152/bfffbfffffffbfffffbg19/7f7fffff3f3fff3f7f7f7g25/3fff7ffffffff",
  "f7f7g31/7f7ffffffff"]

/-- Packed bitset 65 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask65 : Nat := sunMask% [
  "g147/77bg11/affaffeg16/efffffffffbf7bg21/eeg35/6eg14/bffbfff6ffffffeeffffeef7ffeefeaff",
  "af3afffff6g17/bffaf3bffbg31/aeg19/eag19/a7ffffaffeffeffeefffffff7ff6fffeffff7fffeg20/e",
  "f7eg50/eg28/e7g17/beg10/effffff6ffffaeg11/7g17/7g28/eg11/7fffffbefffff6ffff77g30/eg35/",
  "efffbfffffbg31/eg57/bfeeg163/7f7g17/7fffffffff3fffbf3f7g21/6fffffag21/afffeg15/afefbg1",
  "7/bfffefeffaffafbfefeg29/bg31/bg24/eefeg13/bbffbg58/7fffff7bg10/7g23/7g29/7g29/eg42/bg",
  "37/aeg10/eg35/affefffffeg148/6fafffffefffffbg21/7fffffffbfffffffff7g15/bfffffeg25/6fff",
  "efefeg17/bg33/77ffff6g15/eg13/77g16/eeg28/effffffefffff7g10/7fffffffffeffeg20/bg27/bfb",
  "fffbg53/bg31/bg24/bg23/bfffffbg97/7bffffffffbfffffbf7fff777g10/7fffffffff7ff7bf7g21/bg",
  "26/bffbf7777ffff77fffffffff7g38/eg25/3fffbg73/bfffbf3g15/efffffeffeffffffffeffeg50/eg2",
  "0/eg11/effeg29/eg146/b77fffff7ffffffffbbfffffb77g10/7fffffffffbbf7fffff7g53/7g14/bg12/",
  "bg12/77ffffffafff6feg15/7eg41/effff77fffffffff7effff77ffffff7fff7g11/bffbg11/effbfeaff",
  "ffffffbffffbafffffbg13/eg14/bg29/bg12/eg10/effeeg13/ebffffeffefffbg46/7g63/bg10/7fffff",
  "fffbg179/bfffffffeg77/eg21/afefffffeg13/bfffefeffeg11/bffeg23/bg11/eg33/eg10/eefeg15/e",
  "g10/bg10/7g32/eff6ff7ffbffffffff7ff6ff6eg41/af6ff6eg17/bf6ff6g156/bg13/bg27/bf3fffbf7g",
  "29/3g49/7ffffffff"]

/-- Packed bitset 66 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask66 : Nat := sunMask% [
  "g147/77g15/affeg15/efbg86/affbfff6ffffeffef7fffefffffefffffffbffffffff7g15/bffafbfffbg",
  "31/aeg19/76g19/a6ffbfag17/7fff7g11/6ff7ff7g11/7f6ef7eg80/6g17/beg17/6f7ffeeg11/e77fff6",
  "f7g16/77g38/beg34/eg47/bg98/eg148/7g15/e7g17/efffffffff3ff73f3f777g25/b7f7g15/7f72g19/",
  "bf6fbfffffffbffffffbffffffefeffffffffb6feg21/ef7fffff3fffffff7fff7g62/affbg55/7ff7ff7f",
  "f73fffffff6ff77g22/7g38/eg17/bg24/effeg11/bffaffag37/aeg20/eg25/affffffeffeg145/7f6fef",
  "ffffeg27/efffff7f3fffffff3f7g21/eg25/7f7g39/eg17/777fff6g11/efffef6g11/777fffff7g39/6f",
  "7g21/7fffffffffefffffbg17/bfff7ff7ff7g17/3fbfffbg50/7g34/bg24/bg23/bg119/bfffff77g13/3",
  "fffffff7fff3f7fffff7fff7g38/bffbg20/7g56/bfffffffbfffbg73/bfffbfbg15/efffffeg11/effeff",
  "eg98/eg161/bf7fffff7ffffffffbbffffff77g11/7ffff7fffbff7fffff7fffff7g62/bbg11/bg24/eg17",
  "/efbfffeg83/efbg13/bbg16/bbg34/3fff7f7g23/3g42/bg10/bbg31/77g10/7fffff7g89/7g158/7g11/",
  "bag19/7g17/7g27/ef7g15/7f7g20/a2g18/efefffeg19/eg11/bg11/bg11/eg20/eg41/eefffffeffffbg",
  "10/7g32/7ffeff7ffbffffffff7ffeff7g20/eg21/ag23/bfeff7g170/bg29/3fff3f7f7f7g25/3g49/7ff",
  "ffffff"]

/-- Packed bitset 67 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask67 : Nat := sunMask% [
  "g147/77bffffffffeffaffbg19/eg11/7bffffeg17/eg35/6eg14/bffbg10/eefffffef7ffeeffaffaf3ff",
  "ffff2g20/efbfffbg31/beg20/afffffeg13/37ffffbffeffbbfeeg14/eg11/7g17/ef7eg10/eg69/7g17/",
  "bg18/7ffffbg12/7g64/bffffff7g72/eg296/bfffbg31/bg21/ag19/bfffbg14/bffbffffffffaffbg67/",
  "bg41/bbffbfbg56/7fffff7bg10/7g23/7g59/eg48/bg31/beg49/efffffeg149/eafffffefffffbg40/ef",
  "ffffeffffffffbg57/bfffffffbffeg22/77fffff7g28/76g17/eg28/7fffff7eg16/7g12/eg12/effeffe",
  "f3ffffff6g22/bfffbg11/eg44/6ffeffeg22/bffffffff7g15/b77g29/7g52/77g203/7fffff7eg19/bff",
  "fbg73/bfffbfbg15/efffffeffeg11/eg50/eg32/effeg29/eg146/b77fffff7fffffffffbfffffb77g23/",
  "7fffff7fffff7g47/7g27/bg12/76ffffffbfff7g17/7eg23/6g22/77g15/77ffffff7g16/7fbg14/bffbg",
  "13/bbfffffbg58/bg42/bg11/bg17/bg13/7g75/bffbg20/bg166/7f7fffffffffbbffffff7g11/7eg17/6",
  "g27/e77g15/777ffff7eg14/b3g20/bfffffeffeg11/bffeg23/bg11/eg20/eg23/effeg26/bg10/7g35/7",
  "fffffbg59/7g183/bg13/bg19/7fffffffffbfffbf7g29/3g58/"]

/-- Packed bitset 68 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask68 : Nat := sunMask% [
  "g147/7g10/affaffbg18/eg13/3fffeg70/bff3fff6ffffeffefffffefffffefbbffbfbg27/efbfffbg31/",
  "beg20/eg19/bfffbfffffffbbg11/eff7ffeffffffff7ff7ff7g14/6ffeg80/7ff7g14/beg10/afffffb7f",
  "7ffeeg11/6fffffff7fffffffffefffffff7g38/bg56/eg125/eg152/e6fffbfffffff7g17/6ffff7ffff3",
  "fff3f7fef7g25/3g18/3ff2g19/bf7f3ffffffffefffffbfffffeffefeaffaffb7g25/7fffffffffefff7f",
  "ff7g19/afffeg37/efffff7g27/bg25/7fffff7fff3fffffff6fff7g19/7fff7g37/efff7g56/eg40/aeg4",
  "6/eg157/efefffffefffffbg21/efffffffffbfffffffeg21/eg59/bfffffffeg17/7f7g15/6g13/7fef6f",
  "7feg43/6f7g21/7f7g31/bbff7ff7ff7g14/7ff7fbfffbg79/7fffffbg24/bg137/bfffffbfffff77g11/7",
  "fffffffff7fff3f7fffff7fff7g38/bffbg20/7g44/eg19/bfffbg73/bfffbf7g15/effeffeffeg11/effe",
  "g56/eg203/bg24/7g11/7g100/bg20/bg21/eg45/bg45/bfffffffafffffbbg16/bbg64/bg42/bg11/bg32",
  "/7g265/7ffffffaffffbbffffffff7g55/eeff7g37/a3g10/eaffffffffeffffffffeg14/efffffffffeg1",
  "3/bfffefffffffeg20/eg53/bg10/7g35/6fffffbg11/eg23/eg47/eg167/bfffffbg29/7fff7f7fff7g25",
  "/3fff7g43/7f7ffffffff"]

/-- Packed bitset 69 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask69 : Nat := sunMask% [
  "f26f3f766f7fffffff322f3f6f6f7f3b2fbfffffff26ff3ffffffffe2f3f66ff7f222f3fffffff66fffff2",
  "6f7f667f7fffffff3f2f7f266f7g15/2f3f333f3f622f3ff3373b66667effffff22263effeefe2326bf222",
  "e3afffffff22e3afa267ef6fe7f2f263affffff6ffebaffffff667e7effffffafaeba22273ag14/2f3aa22",
  "73b62267af32f32feeffeffffff22ff3f6fff76676fff222f32262f32f22f32f2af32eefffe222f32fffff",
  "f62ffbaeaeffbe6ef76ffffff6fff76222f32g14/2f32a22f33e22f32f26ff2766f76ffffff326ff6ff6f7",
  "6336fbf3a6f32366f32f36f36f2ff32ffffff766f76ffffff72ffb2bbeffa767f76g12/326fb6g14/6f323",
  "77f377f6f3ffa2633fe6f7fffffff6a26f7efeeff2b26ff2a26332e2f33fffffffaaebb7fff772a263bg12",
  "/6a66736ef6f7ffffffaf2e332a2673g19/e77776e6677f3f6bf667f76ffffff623636ffffff2336bf2237",
  "3626367ff33f37f236f666fe7f333f37ffffff72f6b6ffffffef7676ffffffff3636263636g14/363f223f",
  "37633636f226baf666feffffff222fbe6f66fef326bf2236bafffffff2afbef626bbf6fefe2226baffffff",
  "62f6fa6266fa6e66feffffffff26be2266bag14/37bf2226bb7777ffff26327766ffffffff3726ff7f66ff",
  "3326bf3326bffffffff37f33f3f632ffffff332633fffffffbfeba336f72ffeeg10/26723f2732g15/632f",
  "ffffff3263ffe2632666676ffffff2f3636ffffff2726bf26263226f632f62e32f6263366fe7f2e2632fff",
  "fff66f6f22676f266667effffff2fa732373733g14/2632272f3366f632f7f73366f776g12/6ff67627feb",
  "ff6f67227f63af6fe32fefeba66fe7666f676ffffff66f6f666f67666f676ffffff2ff6g23/6766ff677ff",
  "fffffaafbfeeeffeg12/efeffeabafbfbaafbaeeafbafaafbaffafbfeefffeabafbaffffffeaffbfffffff",
  "eeeffeffffffafafbaffafbag14/afbaaaffbbefafbaf2663ff7f676ffffffb2263eff76f6b726bff33733",
  "b62632f22e36ff2632fefefeb33733fffffffff6f6b266f2feeefeffffffbf2f3eb22f32g14/3632b22633",
  "f2663bf6e67eeeeefeg12/efe6fe23a6fff2a63a2fa63af2ae3af2a63ae6fe7e6fe67effffff6af6baaaee",
  "fa66e67fffffff2fa73a2ae63ag14/b67f22a63b73b73fff3672f6fef6ffffff6f26366f667623f6bf2226",
  "32662e32f2eff2f2263266fe76222632ffffffeaffbaffffff77777fffffffaf263222263ag14/26322227",
  "f3622632f33733g12/3337377f7777bbbfbfffffff373733f33f33f7777777fff733f733ffffff73f7b3b7",
  "77737f7777ffffff3f37333b3733g14/3f3ff73733f3f733faaebffeeeffffffffbaaebfffefffffeeffba",
  "aebffebefffeafbffffffffefeffbaaeg12/bfbaeefffeeeffffffffbfbebfbaaebg15/eebfbaaebfffeff",
  "fff2fba676ff6ffffff222fb67f77ff272ebf2237b2262ff2f2fff2f266bf66fff62226b2g12/afeffa66e",
  "ef6ffffffafaeba2266b2g14/26b2aaaefb7337f3f62f32g18/6f6ff6f72fbf2f2f32262f3afa2f32f22f3",
  "affffff222f3fffffff62fff2226ff3666f76ffffff2faf72622f33g14/efba222f33622f32feafbaeeeff",
  "effffffaaffbeefeffeffffffabafbaaeefbafaafbag12/aaffbafffffffaffbaaafffafeeffeg12/aaafb",
  "bg14/affaabafbbfaafbff23632667676ffffff223636ff767f233ebf623632fffffff27e32f2363266fe7",
  "6263e36ffffff62f6b232ff726f767fffffff2f3632223632g14/3632233633f63632ff2632e66f76fffff",
  "ff22676ff6676a326bfa22632a72632f22e3ff2f632f7ff77a2a632ffffffe2f6b2a36ef2e66ff6ffffffa",
  "faefaa2a63ag14/aebafffffffeaebag18/aaaebfefeefeabaebfaaaebaaefebffaaebaffafbaeefefeafa",
  "efafffffffbffbbbbfffbeeeeg10/aebaaaaebag14/aebaaaaefbfaaebaf22f3ff6667effffffa22676ef7",
  "67fa3f6bfa26632b626f2ff2e32f26f32e6fe76bf3f33fffffff2f6bfe26ff3e666f6ffffffaf26b2e2263",
  "2g14/a632a62633e26636fffffff7f777ffffffa2ff36eff676a3f6bfe6f677a6f636fafebff2f63ee7fef",
  "6a2f636ffffffe2f6f6affefee6f67fffffffbff737a2f737g15/636a2f637e2f636ff2633ff6677ffffff",
  "ffeeffff777fff26ffff2633fff733ff2ef3ff2633fffe77ff2633fffffffffebbff6673ff6677ffffffff",
  "2633ff2633g21/737ffff77ffffff766f7fffffff2abf3fffffff23ffbf2a2f3f262f3fffafbff22f3f67f",
  "f7f222f3g13/2aef7ff66f7fffffff3f3f3fffbfbg15/2f7fffffffe22f3ff2f6f2f666f6ffffff666ffe6",
  "f76fea3f6ff7227f22677f2f22ef2ff2ff266fef62226f2ffffff7bf7f32f66ffeeeefeg12/aaaefag14/2",
  "6f23226f36226f2f32632666676g18/2726bff22632263732fbbfbbff2732fefe77622632ffffff62fff22",
  "2667f6e6676ffffff2f663222a63g15/263a666e77622632f337f36666f7ffffff3236f7ffeeff2f26ff2a",
  "67ff2627fff32ff3f33ff366ffff66a6f3ffffff73f7fb3377f36666f7ffffff6f26f3223ef3g14/26ff3b",
  "37f37226ffff66f36f66f6ffffff2366fffffffff766g15/26ef3f676f66ffef6226ef2ffffff6ff6f22a7",
  "ef26666feg12/abeffbg14/66f26676f7ffffff"]

/-- Packed bitset 70 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask70 : Nat := sunMask% [
  "f22f3f666f7fffffff222f3f6f6f7f232fbfffffff26ff3ffffffff22f3f66ff7f222f3fffffff62ffbff2",
  "6f7f666f7fffffff2f2f3f222f3g15/2f3f333f3f622f3ff3373b66667effffff22263effeefe2326bf222",
  "63afffffff22e3af2263af6fe7f2f263affffff6ff6baffffff66667effffffafaeba22263ag14/2f3a222",
  "63b62263af22f32eeeffeffffff22ff3f6fff76676fff222f32262f32f22f32f22f32eefffe222f32fffff",
  "f62ffb2aaeffb666f76ffffff6fff76222f32g14/2f32222f33622f32f26ff2766f76ffffff326ff67f6f7",
  "6336fbf326f32366f32f26f32f2ff32ffffff766f76ffffff72ffb2baeffa766f76g12/326f32g14/6f323",
  "37f337f6f3ffa2633fe6f77ffffff2a26f7efeeff2b26ff2a26332e2f33fffffffaaebb7fff772a2633g12",
  "/2a66736ef677ffffff2f26332a2633g19/e66776e6677f2f63f667f76ffffff223636ffffff2336bf2236",
  "36263636f33f37f236f666fe7f333737ffffff62f6b6ffffff6f7676ffffffff3636223636g14/363f223f",
  "37623636f226baf666feffffff222fbe6f66fef326bf2226bafffffff22fbaf226bbf6fefe2226baffffff",
  "62f6ba2266fa6666feffffffff26ba2226bag14/37bf2226bb7777ffff26327766ffffffff3326ff7f66ff",
  "3326bf33263ffffffff33f33f3f632ffffff332633fffffffbfeba336672ffeeg10/26323f2632g15/632f",
  "fffff73263ff62632666676ffffff2f2636ffffff2726bf26263226f632f62e32f6263366fe7f262632fff",
  "fff66f6f22666f2666676ffffff2f2632373733g14/2632262f3366f632f7f73366f676g12/6ff67627f6b",
  "ff6f63226f632f6fe32fefeba66fe7666f676ffffff66f6f666f67666f676ffffff2ff6g23/6766ff677ff",
  "fffffaafbfeeeffeg12/efeffeabafbfaaafbaaeafbafaafbaffafbfeefffeaaafbaffffffeaffbfffffff",
  "eeeffeffffffafafbaffafbag14/afbaaaffbbefafbaf2263ff6f676ffffffb22636ff66f6b326bff33733",
  "b62632f22e32ff2632fefefeb33733fffffffff6f6b266f2feeefeffffffbf2f32b22f32g14/2632b22633",
  "f22633f6e67eeeeefeg12/6fe67e23a6bff2a63a2fa63af2ae3af2a63a66fe7e6fe67effffff62f6baaaee",
  "fa66e67fffffff2fa63a22a63ag14/a63f22a63b73b73fff2632f6f6f6ffffff2f26366f667623f6bf2226",
  "32262632f22ef2f2263266fe76222632ffffffeafebaffffff77777fffffff2f2632222632g14/26322226",
  "f3622632f33733g12/3337377f7777bbbfbfffffff373733f33f33f7777777ff7733f733ffffff73f7b333",
  "7773777777ffffff3f3733333733g14/373ff3373373f733faaebffeeeffffffffbaaebfffeeffffeeffba",
  "aebfbeaefffaafbffffffffefeffbaaebg11/bfbaeefffeeeffffffffbfaebfbaaebg15/aebfbaaebffeef",
  "ffff2fb2666ff6ffffff222fb67f77ff2326bf2226b2262ff2f2fef2f226bf66fff62226b2g12/afeffa66",
  "66f6ffffffafaeba2226b2g14/26b2aaaefb7337b3f22f32g18/6f6ff6f32fbf2f2f32262f32f22f32f22f",
  "32ffffff222f3fffffff62fff2226f73666f76ffffff2f2f32222f33g14/afba222f33622f32faafbaeeef",
  "feffffffaaffbeefeffeffefffaaafbaaeafbafaafbag12/aaffbaffffffeaffbaaaeffaeeeffeg12/aaaf",
  "bbg14/afbaaaafbbfaafbff23632667676ffffff223636ff767f2336bf223632fffffff23e32f2363266fe",
  "76223632ffffff62f6b222ff726f767fffffff2f3632223632g14/3632223633f23632ff2632e66f76ffff",
  "fff22636ef6676a326bfa22632a62632f22e3ff2f632f7ff77a22632ffffffe2f6b2a266f2e66f76ffffff",
  "afaebaa22632g14/aebaffffffeaaebag18/aaaebfefeefeabaebfaaaebaaeaebafaaebaffafbaeefefeaf",
  "aebafffffffbffbbbbfffbeeeeg10/aebaaaaebag14/aebaaaaefbfaaebaf22f3ff66676ffffffa22636ef",
  "667fa3f6bfa22632a62632ff2e32f22f32e6fe76bf3733fffffff2f6bfa26ff3e666f6ffffffaf2632a226",
  "32g14/2632a22633e22632fffffff7f777ffffffa2ff36eff676a3f6bfe6f676a6f636fafebef2f636e6fe",
  "76a2f636ffffffe2f6b6affefee6f67fffffffbff737a2f637g15/636a2f637e2f636ff2633ff6677fffff",
  "fffaeffff777fff26bfff2633fff733ff2ef3ff2633fffe77ff2633fffffffffebbff6673ff6677fffffff",
  "f2633ff2633g21/733ffff77ffffff666f7fffffff222f3fffffff23ffbf222f3f262f3fffafbff22f3f66",
  "ff7f222f3g13/226f7ff66f7fffffff3f3f3fffbfbg15/2f3fffffff622f3ff2f6f2f666f6ffffff666ff6",
  "6f66f623f6ff2226f22626f2f22ef2ff2ff266fef62226f2ffffff73f7f32f66ffeeeefeg12/aaaefag14/",
  "26f22226f36226f2f22632666676g18/2326bff22632262632fbbfbbff2632f6fe77222632ffffff62fff2",
  "22667f666676ffffff2f263222263g15/2632666677622632f337f36666f7ffffff2226f7efeeff2f26ff2",
  "226ff2626fff22ff3f33ff366fef72226f3ffffff73f7f33377f36666f7ffffff2f26f32226f3g14/26ff3",
  "337f36226ffff66f26f66f6ffffff2266fffffffff766g15/26ef3f666f66ffef62266f2ffffff6ff6f222",
  "66f26666f6g12/aaeefbg14/66f26666f7ffffff"]

/-- Packed bitset 71 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask71 : Nat := sunMask% [
  "f6ffffffff7fffffff372fbf6fffff3f3fffffffffa6ffbfffffffff7f3f7fff7g14/efffff66f7g13/7f2",
  "f7f267f7g15/3f3fffffffeeffbfff77fbffff7effffffff673effeeffbfffbfffffbag15/77ffffe7g37/",
  "efeebaaf6ffag14/6f3bffe77fefeefef32ffaffeffeffffff23ff3f6fff7e7f7fffabffba272fbbg37/be",
  "g15/6fff7e37ffbbg14/6f3bffffffefeffef26g15/326ff6ff7f77ffffffbfffba7e6ff6fffffffbffbbg",
  "25/bfffag19/6fff6g14/6f3b3ffff7ffefffff26fbffef7fffffff6f26f7efeeff7f3fffafff33ef6ff7g",
  "10/bb7ffff7g20/7773g12/effe332fb67g22/777efeefff7feff66ff7g19/3f3fbfe6ff7e373g34/ef7g2",
  "6/a636b6g14/3fffbebfbfeffebeg146/2ffaffefffffffff7f76ff7fe6ffffffffbfffbg16/733g26/6f7",
  "2g14/66763f2732g16/3bffffffffaebfff37ff77f7f7ffffff3f3fbfffffffbfbfbfb7ffb3f7ffb3fffff",
  "ff777b37g28/bg12/7ff7b7373ff3g14/3fbb3fbfb7fffffff7f7fbf6f776g12/6ff676g12/77f7g14/6ef",
  "e76g19/6f77g13/6g27/7f7ff677fffffffbaffffeeg15/efeffeffbfbfbbffffeeafbg18/eg36/efafbag",
  "20/afbfbaffbbefafbeg18/bfbfbfffffffffbfbffbffbbg16/bg30/bg18/bfbfbbg16/bbbfbfbbfffffff",
  "7f6fefefefeg18/3ffffff6ff3a3ff7bafffffff7f7bbeefe7g14/efffffefffag12/7ff77faef67ag16/7",
  "fbefebbg24/7ff7b77ff7f73fffffbbffbf7ffff7fffffffbf7f37ffff7g39/7f37ff7fbg17/b3bf7f3fbf",
  "ffffb37g14/3377ff7f777g13/7f37bfffffffff777f7g20/7fff7777g13/7f37bf3f373g21/b7fffbffbf",
  "fbbffffeeeg12/bg14/effffffbg16/eg23/aeg17/bffffeeeg16/efbffaafbfffefffffbg17/bfbffffff",
  "fbfbfbfbfffbfbfbg13/bg45/bfbfbg31/bffff7fffag18/effff6g10/baag12/3ff3bg72/bbff33ffffff",
  "ffbffaffeffeffffffabfffeffeffefffffffbfffabffffbg37/bfffag18/afaffbg14/affbfbfffbfbaff",
  "ff2f7fa6ef77eg14/777f3f3fbg20/b77f3eeff76g13/efffff2ff72g12/6f3ff2263f32g14/7f7f3fb7ff",
  "feffbfff37fff7ff7ffffffff3f777fff77fff7fffbffffbb7f7f3fffffff7f777ffff77g19/37ff3g14/b",
  "ffbbfbfbbg14/bfbbffffffffbfbg19/efeeffffffffbfbfbfaaffbaaefebg11/bbg25/bfffbg14/effebe",
  "aebag14/afbbfaeefbffefbefe6ffff6ef7effffffe66f76ef7f7fffffffefff76fefff7fffffff77ff7ee",
  "ff76g19/66ff7g12/efeffeee7f7eg20/ef77eeeffefffffff7f777ffffffa2ff37ffffffbfffbffeff77e",
  "6f7b6fffffff7f77feffefeg23/eg18/eff777g16/7fbbff37ffffffffa6ffffe6g17/77fffbfffffff3g1",
  "6/7fffffeg40/a63fffff7g50/abfffffffffbfffbfefffff3f3fbffffffff37f3f6fff7g20/aeg15/7f3f",
  "3fffbfbg15/2f7fffffffeaafbffafefaffeefeffffffefeffeeffffebg29/eefefeg20/eg21/efaeg16/a",
  "ffbbafefbeaafffffaefaefeefeg18/bfbfbfffffbeafbffag10/bbfffeg22/eg17/eebabfbg17/affbfff",
  "eg10/77ff7ff7ffffffff3f37g15/bffff3f3g10/bffff7g41/7f37ff3f3g17/3fff7bf7fffbbfffffffff",
  "7ff7f7ffffffbbg35/7f7f77ffff7g19/bg22/bffffbg18/7ff7f7ffffff"]

/-- Packed bitset 72 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask72 : Nat := sunMask% [
  "f7g16/7g23/ag13/7g29/eg15/7f2g23/3g18/7g16/efffffeeg74/efeeg22/efffffffffefeffff7effff",
  "ffffeg17/eg11/eg44/eg15/effffeg20/eg11/effef6eg15/766ff6ff7ff7g11/efeeg83/6g17/bg15/7f",
  "7g65/7g15/eg35/eg46/ebfbg36/7g46/3g161/eg15/7f7fffffe6ffffffffbg20/7f7g26/6g17/66f6g32",
  "/eg154/6g21/eg35/6g19/7g16/6g332/6fffffefeg30/bg59/7ff7g56/7ffffffff7ffffffffbg18/bf7g",
  "75/bfffffbg192/bg141/bfbg95/bg44/eg13/3g77/bg18/effeffffffeffffeg17/eg86/eg11/efffffff",
  "ff6ef7feg14/77g28/77f7fffff6g13/efffff6g16/effff6g20/7g10/effffffb7g23/7ffffffffbfffff",
  "bg12/7f7g27/37g17/bg23/bg11/bg21/efeg15/bg67/effeg20/ag11/effefeeffff6effeffffffe76ff7",
  "ff7g14/7g13/7fff7fffff6g19/77g15/efeg46/7f7ffffffffe6fff7g17/7eefffeg259/eg22/bg12/77g",
  "28/bg18/7g23/6fffffffffebeffffafefffffefeg17/eg35/eg20/eg41/effffffeffeaag297/7ff7f7g4",
  "3/7f7f7fffff7g19/bg58/"]

/-- Packed bitset 73 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask73 : Nat := sunMask% [
  "f7g16/7fffff6g31/7fff7g25/eg15/7f6g23/3g17/7g23/eeg29/7fffffeg38/efeeg22/efffffffffefe",
  "ffff36fffffeffeg12/6ffffeg56/eg15/6ffffeg20/6g11/effef26g15/767ff6fffff7g11/efeeg10/bg",
  "72/efffbg13/3g15/6g41/7g25/7g15/eg35/effffff7ffff76g29/6g41/eg52/beg156/6g15/7f7eg35/7",
  "f7g44/66f6g32/eg21/7f7g16/7g17/77fff7g41/7ff7f7g20/7g26/eg408/bg58/eg15/eg25/eg42/bffe",
  "g35/7fffffffffbg17/bf7ff7g44/7g27/bfffffbfffffb3g15/77ffff7ff7g57/7f7g16/bg29/bffffbff",
  "fffbfffffeeeg51/eg23/eg42/effffaefffffeg143/bg44/eg13/3g76/bbg18/effeffffffeffffeg17/e",
  "g43/bfffeg38/affffbg16/7ff7g17/7g37/7g19/7fff7g12/7f7ff7g20/7g17/77g23/7g27/7f7g104/eg",
  "85/effeg20/affffeefffffeffefe6ffffeeffeffffffeefff6g17/7g17/7eefff6g20/7ff7g12/efeffeg",
  "26/efffeeeffefffffff7f7ffffffffe6fff7g13/efffffefffefffffff7f7fffffefeg23/eg56/a7ffffe",
  "6g47/7fffffeg40/ag94/37fff6g24/eeg17/7g23/6fffffffffefeffffefffffffeffffffffeffffeefff",
  "feg30/eefefeg20/eg45/befeffefag300/7g45/7f7g86/"]

/-- Packed bitset 74 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask74 : Nat := sunMask% [
  "g147/7g16/effeg17/bg86/effbffffffffeffef7fffefffffeffffffabg16/affffbffbg40/beg15/efff",
  "feg20/effbg30/77fff6ff7ff7g13/eeffeg80/6fff7g13/ag15/6fffffffefffffffffeg65/eg35/efeff",
  "fffffff7g35/3fbg98/eg146/efffffefffffffff7f77g14/bg20/7f3g26/6g17/7ff6g23/bffffffffeff",
  "fffbg15/bf3g22/7fff7g89/7g13/7g21/7g12/7g18/efff7g19/7g46/7ffff7fffffffbg24/effeffffff",
  "bfffffefag57/effffeg25/bfffbefaffeg18/bfbg20/bg95/bfffffffffefefffffeg30/3ff7fbg11/bg4",
  "2/7ff7g56/7ff7f7fff7f7ffffffbfffff7ffff7fffffffbf7f3fffff7g39/7f3g23/b7bf7f3fbg192/bg5",
  "9/bg41/bg33/bfffffbfbg59/bg35/bg44/bag12/3fffbg73/bfff3g11/effeffeffffffeffffeffeffeg9",
  "8/eg161/bg24/7ffffffffbfffffb7f7fffffffff7g72/bg11/bg21/efeg15/affffbeg16/bg68/affbfff",
  "ffbffeffeg19/7fff7g31/7fff7fffff7g19/7g65/7f7f7ffffffe7fff7g19/6fffeg89/7g169/bbg15/ef",
  "ffff3fbg11/7g28/bg18/7g23/2fffffffffeeaffffffefeffeeg19/eg35/eg20/eg41/effffffefbefag1",
  "4/eg30/affffbg11/bg47/ag23/bg15/7ff7ff7ffffffff3f37g20/7fbg10/bg72/3fff7bf7fffbbffffff",
  "fff7ffff7g43/7f7f7fffff7g19/bg46/7ff7f7ffffff"]

/-- Packed bitset 75 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask75 : Nat := sunMask% [
  "g146/7ffffffffeg51/eg64/6g11/effef7fffffffffeg12/6ffffe7f7fffafffff276g41/eg15/6ffffeg",
  "20/6g16/66g15/7f7ff7ff7ff7g13/e6ff6g80/6fff7g29/7g11/7g29/7g41/effeg29/7ffeffeffffffff",
  "7g23/bf3fffffffff3f7g87/bg157/2fffffeg27/bg20/7g46/66f6g32/eeffffbg17/3g16/7fffff7fff7",
  "g80/7ffffffff7g17/eg17/7g12/7ff7g41/7g44/7ff6f7g168/bg113/bg12/7g28/bffffff6ffffbffffe",
  "fffffff7fffffefeg15/eg22/7ff7g26/befeg35/7ffffffffbg10/7fffffffbf7f77ffff7g39/7f7g24/b",
  "ffff7fffffffb3g15/3bf7ff7f77g14/7f77g39/777g14/7f77g184/bg29/bg107/bg45/ag12/3g76/bfff",
  "f7g14/effeg77/eg38/eg16/3ffff7ff7g16/77ff3fbg22/bfffffffff7g19/3fff7g38/7fff3ff7g10/bg",
  "24/7ffffffffbfffffb7f7fffffffff7f7g70/bg11/bg39/aeg66/effeg25/effffffeffeff7ffff7g15/7",
  "g35/7fffff7g19/77ff7g63/7ffffffffbffff7g33/7ffeffefeg23/eg42/bffff7g15/7g47/7g105/bg16",
  "/efffff3f7g11/7g28/aeg15/7f7g23/6fffffffffefeffffeffffffeeg14/effffebg29/eefefeg20/eg4",
  "1/efffbefeffefafffffbg39/affffeg56/effeg20/bg17/7fff7ff7ffffffff3f37g20/7f7g83/3g11/bg",
  "58/7f7g27/bg49/7ffffffff"]

/-- Packed bitset 76 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask76 : Nat := sunMask% [
  "f3g22/6ffffffbg10/b7g16/77g23/bg16/7g30/bg11/bffff67fefefffffffbg10/33ffffeg20/efef6fe",
  "g19/eg18/effefeg23/efeffffe2fefef3fffffffffeg12/effffee7ffffabfffff7g21/eg13/bfffeg18/",
  "effffeg23/effffffeffffef2g16/3bfff7fffff7b3ffff7affffbefff6fffffffbfffeg19/afffeg47/eg",
  "15/7g14/7g11/aff6ffffffffbg14/eff7g41/effeg32/6ff6fff3f7ff77g23/3ffff76ffffb7g13/eff77",
  "g17/af7g23/6g26/baffff73f6g149/7g26/bfffff3g20/6f6g23/eg21/6f6g23/6fffffffff6ffffffff7",
  "7f7f7ffffff7g17/77fffff7fff7fffffff7f7f777g23/7f7g14/7ff7f7g30/77fff7fffffffff7f6g12/7",
  "ff7f73g11/bff6g35/7f6fff6feg41/6fffeg181/ebffefffffffffefefefffffffffefffefefeg19/efef",
  "eg17/eg33/efff7g27/ebffffff6ffffbffffefffffff7fefff6fefeg13/efffefefefeg12/effffeg24/b",
  "g18/7fff7g15/7ff77ffff33fffff7fff7fffffff3f7f7f7fff7g13/bg25/7f7g23/7bbffff73f7f7f3g16",
  "/bbf7fffff7ffbbg11/7f7fffffffff7g25/7fff7f7g51/3f7fffbg41/eg17/eg23/efeg188/bbg11/7g22",
  "/6ffff6g12/a7fffefffffff3g23/bfff6fbg16/6ffff6g24/bbffff73fff7ffffffeffffeffffffbg10/e",
  "ffffffeffffffefffeg31/afffefafffeg41/efbg11/7f7ff7ff7g17/7ff33g23/bfffff7fff7g19/3fff7",
  "g15/7f7g23/7bffffff7fff7fff7ffeg23/e7f7ffaffffff7f6g11/efff7g17/afffffffeg53/eg20/bbff",
  "fffffffefbffffaag69/eg24/bafffffffffef3fffff7fffeffffffbbfff7g12/afffffb7fff7g11/6ffff",
  "f6g13/bfffff3fff7g12/effff6g24/bfffffe7fff6fffffff7f7ffffffffbbfff7g13/effffaef6f6ffff",
  "fff3f6fef7fef6g13/afff6fffefeg41/6bafeffe2f6f6fff7fffffff7g21/7g23/7f7g27/7f7g17/7g43/",
  "7g22/b3ffff6fffffeg12/3ffff77g23/bg16/7g35/e7fffff2fffffffeffffffff7fffff6ff7fea3f6fff",
  "effffa7f7f6g12/77fff7g15/7f7fff6g44/bafefff3f7f6fff7ffeff6f6g18/eff6g11/7f6fffffffff7f",
  "6g23/7fff6g14/6ff6f6g27/efffff7fff7f7ff6ff6f7ffffff3ff7f7ffffff2ff6fffeffffe6g16/77g19",
  "/7g20/6ffff7g31/6f6g33/7f7g51/bfeg45/efeffffffff"]

/-- Packed bitset 77 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask77 : Nat := sunMask% [
  "f3g41/7g16/77g40/7g47/6g56/eg38/effeg32/effffff7fffffffffeg17/eg13/7g63/eg23/eg11/ef2g",
  "27/7ffffff7afffffefff6fffffffbg75/eg72/7g77/6ff7fff7ffff77g28/76fffff7g16/77g17/ef7g50",
  "/beffff77f7g182/7g20/7f7g45/7f6g23/7fffffffff7g38/77fffff7fff7fffffff7ffff77g23/7f7g14",
  "/7ff7f7g30/77fff7fffffffff7f6g33/6g35/7fffff6g43/6fffeg181/eg15/efeg15/efeg19/efeg19/e",
  "g37/7g35/6fffffffffefffffff7fffff6feg15/efffffefefeg17/eg24/bg38/7ffffffff73fffff7g11/",
  "3f7fff7g43/7g33/bfffffbg25/7g17/7g35/7fff7f7g51/3f7fffbg59/eg23/eg226/effff6g25/3g46/e",
  "ffffeg25/bfffffffff7g11/eg24/eg42/efffffafffeg41/efbg16/7ff7g17/7g27/bfffff7g23/3g46/b",
  "ffffff7g10/eg29/effffff7f6g15/7g25/eg85/efffffffbg69/eg24/bafffffffffeg11/eg24/eg22/7f",
  "ffff6g23/7g12/effff6g30/effff6fffffff7f7g27/efffffff6g11/7fff7fefeg65/6ffffffe7f7f6g57",
  "/7g122/6g18/3ffff7g41/7g35/e7fffffafffffffeg14/effffeg57/eg44/bffefffbg154/6ff6g27/eff",
  "fffeg58/6g36/ef7g146/"]

/-- Packed bitset 78 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask78 : Nat := sunMask% [
  "g60/7g41/7g77/eg26/eg38/effeg67/eg35/eg41/eg23/eg41/7ffffff7g10/7g156/7g143/7g20/7g23/",
  "7g218/7g68/7f6g83/7g57/7f7g81/6g41/6g47/eg181/eg15/efeg17/eg21/eg19/eg65/eg17/eg17/eg2",
  "1/efeg12/effffeg72/7g10/7g17/7g39/7f7g23/7g57/7g35/7g149/eg224/6ffff6g150/eg52/eg41/eg",
  "192/effffffff6g41/eg85/effffffeg70/eg95/7fffff6g23/7g17/6g81/6g11/7fffffef6g65/6g69/7f",
  "7g29/7g17/7g72/eg23/7g41/7g65/effffeg17/eg39/eg47/eg233/7g20/7g185/"]

/-- Packed bitset 79 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask79 : Nat := sunMask% [
  "f3g40/b7g16/77g40/7g52/eg45/efefffeg41/efeg33/efff3fffffffffeg12/effffeefffffabfffff7g",
  "63/eg37/2g16/3bfff7fffff7g13/efff6fffffffbfffeg102/7g11/effeg23/eff7g41/effeg35/7fffff",
  "fff7g35/bg17/7g71/bfffff7ff7g251/6f6g33/6g39/7fffff7fff7fffffff7f7f7f7g43/7f7g35/7g29/",
  "7g15/7g41/6g47/eg297/7g27/ebffffff6ffffbffffefffffff7fefff6feg15/efffffefefeg42/bg22/7",
  "g15/7ffffffffbbfffffffff7fffffffbf7f7fffff7g39/7f7g24/bfffff7ffff7g18/bbf7fffff7g17/7g",
  "39/7f7g53/7g278/bg35/effff6g12/ag12/3g51/eg24/bg10/7g11/effffffbg24/efffeg37/afffeg55/",
  "7ffff7ff7g17/7ff3g24/bfffffffff7g19/3fff7g42/bg10/7g36/bffffff7f7g15/7g111/effffffeag6",
  "9/eg25/eg11/7fffff7g15/7g35/7fffff7g19/7fff7g17/7g35/7fffffffff7ffffffffbffff7g33/6fef",
  "ffefeg21/efeg42/bg100/7g17/7g43/7g28/efffffeg17/7g24/bg16/7g35/effffffefffffffeg14/eff",
  "ffeaffefffeffffbg44/eg44/befeg38/eg16/eg11/eg47/eg37/7ffff6ff6ffffffff3ff7ffffffff2ffe",
  "fffeffffe6g58/6g38/6g87/bfeg45/efeffffffff"]

/-- Packed bitset 80 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask80 : Nat := sunMask% [
  "f3g29/bg11/7g16/77g139/efeg45/eg25/eg13/3g27/efffffffbfffff7g63/eg37/2g16/3bfff7fffff7",
  "f7ffff7ffffffefff6fffffffbfffeg71/eg30/7g11/aff6g23/eff7g41/eg101/7g44/7g26/bg191/7g68",
  "/7f6g73/7fffff7fff7fffffff7fffff7g23/7g19/7f7g65/7g15/6g41/6feg45/eg181/ebg14/efeg13/e",
  "fffeg19/efefeg17/eg37/7g27/ebffffff6fffffffffefffffff7fefff6g17/eg22/effffeg72/73fffff",
  "7fff7fffffff3f7fff7fff7g39/7f7g23/7g30/bbf7ffffffffbbg11/7f7g39/7f7g99/eg17/eg23/eg190",
  "/bg40/6g13/7g11/3g51/7g54/bg10/effffffeffffffefffeg83/eg13/7g29/3g23/bg29/3g46/bg54/7f",
  "6g11/efff7g25/eg75/bfffffffffeffffffeag69/eg25/eg11/3g57/7fffff7g19/3fff7g17/7g54/bfff",
  "f7g33/6fefffef6g69/eg41/7g53/7f7g17/7g72/6g18/3ffff7g41/7g42/ag22/effffeabfefffeg49/eg",
  "44/befeg38/eg16/6g11/6g42/6ffff6g37/7g16/3ff7ffffffff3ff7fffffffff7g58/7g72/7f7g53/eg5",
  "6/"]

/-- Packed bitset 81 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask81 : Nat := sunMask% [
  "g146/77ffffe7feffffffff2efeffffffff3g24/efefffeg28/7eg34/2ffbfff7fbffeffef7fff6fffffef",
  "fffff2bg10/6f6fffafffff2f6ff2fffffaffeffag24/ebeg20/6g20/6ff3affff3fffffff66ff677eff6f",
  "fffff7f6ff6ff7ff7g13/66ff6fffffffefffeg29/ef67ff6g32/6ff77g12/aaeg14/6f2ef7ffeeff6f26f",
  "feffffffe6ff3fffffffeeeff7ffff7g24/6efff7ffffffef3ef7g25/efff7fffffffff7ff7g23/bf37fff",
  "fffff3f3ffffffff7ff77f7g18/7g53/bg13/37fffffffeg14/76feff3fffbg16/eff76g20/6fffff6f7ff",
  "e6f76fefffffffffefeg20/3fffag13/2fff77e6g20/7ff6ffbg16/3f3f6g26/33fff2g14/2ff2g21/7f3f",
  "ffffffbeefffeafffeffefeffffffaf36feg19/6fef7fffefaffeefff7g22/befefaff66feg11/3g20/eff",
  "ffffff7eefefeg29/73g11/77fffffffff3ffffff66fff7g18/66fff7f7g39/77ffff7fffffffeeg23/eff",
  "fefefffbfffffeeaffaffffffffeg45/efeffeg25/efffbefaffeg18/bbbg11/bg26/bg24/bffffbg42/bf",
  "fffbfbfffff6fefefffffeg15/efeag11/3ff7fbfffefaf2f6fae7feg14/6g11/77f7ffffffff6ff7g41/e",
  "g14/6fe6f6ffe6fffff6ffafffff6eeef3fffff2fae6f2eefefeg24/7g13/a6f3g20/b7f32ff7f3eabffff",
  "337f7g12/3b77f7ff77f7bfbg11/37f3fffffbfff7f7g18/7fffffb777f77f77f7ffffff7f77g31/3fbg24",
  "/bg15/bfffffffbg39/bbg18/bg41/bg23/77ffbf3fffbg16/7f77ffff7fff7g25/7fff7ffffffffbffbg2",
  "0/7ff7bffffbffbg32/6ffffffafffffag10/2f3fffbg30/e7g39/baffff3g11/efffffeffffffeffffeff",
  "fffeg12/effffeg36/effffeg42/eg12/337f77ff7f7ffffff7f77f7ff77ff3g22/3fbfffb7ffff7g12/7f",
  "ffff33fff3ff77g34/37ff7ff7f7ffbfffffbffff7g19/7ffbfbfffbfffffb7b7fffffffff7f7fff7g29/7",
  "g36/bg11/bg21/efeeg14/efffffeffeg10/effaeffefeg19/bfffbfeeeg10/effeg23/beefefbfbeffefb",
  "bg15/bbbff7ffffffbfffffbg18/3fff3g25/3fff3g49/bg13/7f7ffffffaffff6ffffffefffffeg14/eff",
  "fff6feeffef6g18/effefefff7g35/7f7aff6f7fffefefff7f7fff7g22/77g22/77f3g32/7ff7ffffffff7",
  "7f7g43/7g10/ebbg15/efffff2e2g11/6g28/aeffff76fffffffff7f7g23/2fffffffffeeaffffff6f6fff",
  "eg17/7feaff7g11/7fffffef2ffeffaeffefeg18/afe6ffefeefeg32/e7ffbffef3ffbfffffffffeff7feg",
  "18/2fa7ffffffffa6f7faffffffffe7fafeg16/efffff22ffffefeffeffffffffe7fag20/a7fb6eg11/777",
  "ff7ff7ffffffff3f37ffffffff3f37ffbfffff773g10/37g27/3377ff7777g34/3fff3ffffffbbg21/3bf7",
  "g31/7f7f7f7g24/3bfff3g42/7ff7f7ffffff"]

/-- Packed bitset 82 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask82 : Nat := sunMask% [
  "g147/7g16/2ffeg33/efeg32/7eg34/2ffbfff7ffffeffef7fffefffffefffffffbg24/6ff3ffffffffeg2",
  "8/beg20/6g20/6ffbg19/7fff7g11/6ff7ff7g13/66ffefffffffefffeg31/67ff6g32/6g17/beg16/2ef7",
  "ffeeg16/6ff7ffffffffeefffffff7g29/7fffffffffeg82/bg245/bfffffeeg47/6g46/7ff6g21/7fbfff",
  "fffffefffffbg17/37g21/7fff7g13/7g30/77g220/eg17/affaffffffffeg50/eg25/effffffeffeg20/b",
  "g38/bg85/7fefefffffeg33/7fbfffffff7f6fag31/7f7g11/7g41/eg17/7f7fff6g15/efeg11/7f7feg43",
  "/6f7g21/7fffffffffefffff3bg16/b7fffff7g17/3g40/77fffff7g11/7g34/bg24/bg23/bg59/bg41/bg",
  "101/bg35/bg58/3fffbg31/7g39/bg17/efffffeg11/efffffeg260/bffff7g19/7g15/7f7fffffffff7ff",
  "fff7g29/7g36/bg11/bg23/eeg23/eg13/bg25/bffffffeeg37/bfefeffffeffeg23/7g31/7fff7g25/7g1",
  "51/7g35/7g73/bg91/7g11/bbg35/6g28/aeffff77g11/7g23/2g10/eaffffffefefffeg19/eg35/eg20/e",
  "fffffeefeg32/effffffeffffbg14/eg35/bg11/ag35/eg11/ag23/bg15/7fffff7g11/7g33/bg29/bffff",
  "fff7g34/bg11/bg22/bg35/7f7f7g25/bg49/7ffffffff"]

/-- Packed bitset 83 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask83 : Nat := sunMask% [
  "g155/effffffff7g36/efefffeg28/7g35/6ffbfffffbffeffff7fffffffffeffffff3bg10/6f6fffaffff",
  "f2f6ffbg38/eg20/eg20/effbg14/6fff7ffff7ffffff7f7ff7ff7ff7g14/6ff6g11/eg32/7ff6g32/6fff",
  "7g29/7g11/6ff6g23/eff7g41/effeg44/7g23/bf37ffffffff3f3g11/77f7g72/bg157/2fffffeg48/6g3",
  "1/2g14/6ff6g21/7g10/efffffbg15/bf3g22/7fff7g13/7g27/bg17/7g29/7g48/7g89/7g173/bg13/bg5",
  "6/bg42/bffffbg33/efebg11/bffffbfffffffefefafffeg98/7ff7f7fff7ffffffffbfffff7ffff3fffff",
  "ffbf7f3g45/7f7g20/b7fb3ff7f3ffbg21/bbf7fffff7ffbg14/7g39/7f7g17/7g82/bg40/bg60/bg33/bg",
  "95/bfffffffbg32/6g12/ag12/3fffbg30/e7g40/affff7g17/eg17/eg59/eg200/bg33/bfffffb7f7ffff",
  "fffff7fffff7g29/7g36/bg11/bg39/eg55/eg11/effeg24/eefffbffeg62/7g25/7fff7g63/7f7ffffffb",
  "ffff7ffffffeg26/6feeffefeg21/efefff7g35/7ffbffff7g15/7g22/77g22/77f3g32/7ff7ffffffff77",
  "f7g43/7g11/bg16/efffff2e6g11/6g28/aeffff76fffffffff7f7g23/6fffffffffefeg12/eg19/eag28/",
  "aeffefeg20/eeffefeefeg32/efffbffefbffbg33/eg11/affffaffffffffeffag18/eg13/effeffffffff",
  "effeg20/affbeg13/7fff7ff7ffffffff3f77g20/7f3g83/3g11/bg21/bbf7g33/7f7f7g25/bg46/7ff7f7",
  "ffffff"]

/-- Packed bitset 84 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask84 : Nat := sunMask% [
  "g146/7g17/bg71/7eg34/affbffffffffeffefffffefffffefffffffbg24/effafffffbg53/eg20/effbg2",
  "0/eff6g11/7ff7ff7g14/6ffeg44/7ff6g32/6ff7g14/bg17/bff7fffefffff7g10/6ff7g17/7g29/7ffff",
  "ffffbeg82/bg126/7g65/7g52/3fffffe6g23/7g19/3g31/3g18/3ff2g21/7f3fffffffbefffffbfffffff",
  "feffffffffb7g21/6fef7g13/7g23/efffaff77g34/eg185/eg17/affag85/efffffffffeg19/bbg68/bg4",
  "9/bfffffffefefffffeg35/bfffffbg93/eg17/7f7fff6fffff7fffffffffeeefffffff7fffffffeg43/6f",
  "7g21/7f7g31/bfff7ff7ff7g14/7ff3fffffbg32/7g17/7g34/bg24/bg23/bg59/bg65/77g25/7fffffff7",
  "fff7g25/7fff7ffffffffbg23/7ff7g41/eg61/7g39/bg17/efffffeg17/eg260/bffff7g19/7g33/7g29/",
  "7g48/bg48/eg39/bfffbg41/bfefefffbfffffbbg16/bbg64/bfffbg49/bg69/7g229/7g11/bbg22/e2g40",
  "/eeffff7g36/2g10/eaffffffffeg23/eg23/bg11/eg20/efffffeefeg32/effffffeffffbg14/eg31/6ff",
  "fag37/efffffffffeg11/ag25/eg19/7g11/7g65/7g40/bg11/bg22/bg33/7g31/bfff3g45/7ffffffff"]

/-- Packed bitset 85 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask85 : Nat := sunMask% [
  "g152/eefeffffffff3g11/bfffffag18/efefffeg28/7g11/eeg22/2ffbff6ffbff7ffff7fffefffffefff",
  "fffbbffffeffffeefefffafafffafeffbg30/efffffffeg20/eg20/effba7effbffbffbff6ff6fffff7fff",
  "fff7f7ff7ff7ff77fffff7f6fffffeff6g11/eg32/7ff6g32/6ff77f7g27/7ffff7ffffff2ff6g13/7ffff",
  "fffffeff7ffff7g29/7ffffffeffef7g27/7f7fffff7ffffff7g31/7fff3f3g11/37ff7g17/7g26/7g26/b",
  "fffff7fffffff3ffffff6feffffffff7fffff76feffffffaf3g17/37g20/efffffff7efag38/3fffef76ff",
  "ff7fffff2ff67fe6g20/7fffff7f2g18/eg34/eeg10/66f6g21/7g10/2fffffbg17/bg16/7bffff7fff7ff",
  "ffffffbffbf7g27/bg15/7f7g21/7fffffff7fffff3g30/3g11/2ff6g11/eg20/6ffffffff6ff7g41/7ff6",
  "g170/bg13/bfffffbfffbg46/bg42/bffffbfffffff7eg24/efeafaefff6afff3faffafffffff7aefaf7fe",
  "g14/effffffeeefa6ef6ffffffff6fe7feg20/b7ffffe6fb7fbg21/7f77ffff77ffffffff3f3fff7f7ff3f",
  "ffffffbf7f3g32/77g10/77g22/3ff33f7ff37f3ff3g18/bbf7fffff7ffbg11/bff7g39/7f7g17/7g56/bf",
  "bg23/bg101/bg33/bfbg16/bg76/bfffffffbg27/effff6ffffffefffffa6g11/3fffbg30/eg16/6g23/be",
  "efff7fffff7g11/effffffbfffffeffffeg12/eefffeg37/afffafefffeg35/bfffffbfffffff3fff77ff7",
  "ffffffff3f3ff7ff77ff3fbg22/bbffbfffff7g12/7ffffff3fff3g38/77ff37f7f7ff3ff3ffbfffeg29/a",
  "ebfffb7b7fffffffff7f7fff7g28/e6g10/eg25/bg11/bg27/efeffeffffffeeag52/eeg11/effeg24/eee",
  "ffbffaffbf33ffff7f7g26/bf7g20/3g25/37ff3g14/77f7g32/7ff7fffffffff7f7ffffffbffff7ffffff",
  "efffffeg20/6fefffef6g21/efffff6g38/aff6f7fffef7fffff7g26/77ffff3ffffff7f7ffffffff37f3g",
  "27/7f3ff77f7ffffffff77f7g42/77g28/6effff266g11/6fff7g24/aeffff76fffffffff7f7g23/6fffff",
  "ffffef6ffffefff6ffeeg14/effffeaffefffeefffbffffbg11/ag26/eeffeeeefeg32/efffbefef3ffbff",
  "fff3ff7g24/eg11/aff7f2ffffffff27f2g44/67f6g24/efeg10/77fff6fe6ffffffff3f77ffffffff2f26",
  "ff2e6fff662g57/6f6g27/3f7fffff2effffffffefefffffffffbb77g35/eg20/6ffffffbfeff6766g38/7",
  "777f7ffffff"]

/-- Packed bitset 86 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask86 : Nat := sunMask% [
  "g201/efefffeg64/6ffbffeg10/7g22/effffeefefffafffffffeffbg38/eg20/eg20/effbg14/6g15/7f7",
  "ff7ff7ff7g14/eff6g11/eg68/6ff77g29/7g11/2ff6g23/eff7g41/effeg80/3f7g11/77g74/bfffff7g1",
  "51/2g27/7g73/66f6g32/2fffffbg17/bg16/7fffff7fff7g13/7g43/7f7g29/7fffff7g30/3g11/7ff7g4",
  "1/6g44/7ff6g170/bg13/bg56/bg42/bffffbfffffff7g25/efebffffff6ffffbffffbfffffff7fefff7fe",
  "g38/eg32/efbg32/77ffffffffbfffff7ffff3fffffffff7f3g44/77g22/7ff7bffff37f3ff7g18/bbg10/",
  "bg259/bg33/bg95/bfffffffbg32/6g13/6g11/7fffbg47/6g25/efff7g35/eg13/efffeg37/efffeg55/3",
  "g24/77ff3fbg26/bfffff7g19/3fff3g38/7fff3ff7ffff3fffffbg33/bfffffb7f7fffffffff7f7fff7g6",
  "6/bg11/bg27/efefffffffffeeg66/effeg24/eeeffbffeffff77g56/7g25/7fff7g50/7g21/bffff7ffff",
  "ffefffffeg20/6fefffef6g21/eg44/bffff7fffef7g32/77g25/bg27/7f3g14/7ff7g72/eeffff6e6g11/",
  "7g28/aeg15/7f7g23/6fffffffffef6g27/effffeaffeffffffffbffffbg11/ag26/eeg40/efffbffef3ff",
  "bg33/eg16/ag11/ag44/effeg24/eg12/77g15/3f77ffffffff2f26fffeffff666g95/2eg21/bf7g35/eg2",
  "7/bfeg47/7ffffffff"]

/-- Packed bitset 87 in the quad geo8r09neg z certificate. -/
noncomputable def certificateQuadGeo8R09NegZMask87 : Nat := sunMask% [
  "g201/efeg45/eg25/bfffffbfffffff7g22/effffeefffffag10/bg59/eg23/bg30/7g10/77fffff7g10/6",
  "g11/eg102/7g11/aff6g23/eff7g41/eg101/7g44/7g26/bg191/7g68/7f6g73/7fffff7fff7g11/bf7g43",
  "/7f7g66/3g14/6g41/6g47/eg170/bg70/bg55/7g27/ebffffff6fffffffffafffffff7fefff7g40/effff",
  "eg29/bg42/7g10/3fffffffff7fbg45/7g25/7bffffbg24/bbg10/bg54/7f7g17/7g218/bg95/bg40/6g13",
  "/6g11/7fffbg73/eg28/bg10/eg17/eg41/eg41/bfffffbfffffff7g28/3g34/7g19/3fff7g42/bg47/aff",
  "ffff7f7g15/7g40/eg70/effffffeeg69/eg24/eefffbfffffff3g34/bg22/3g25/3fff3g17/7g54/bffff",
  "7ffffffefffffeg20/6fefffef6g66/affeg41/7g25/bg27/7f3g17/7g72/6g23/7g24/bg16/7g42/eg27/",
  "ebffefffefffffffffbg39/eg44/befefbg36/eg16/2g11/2g47/6g24/eg12/7g16/3ff7g21/7g58/7g62/",
  "7g65/eg56/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R09NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R09NegZMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R09NegZMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R09NegZMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R09NegZMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R09NegZMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R09NegZMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R09NegZMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R09NegZMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R09NegZMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R09NegZMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R09NegZMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R09NegZMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R09NegZMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R09NegZMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R09NegZMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R09NegZMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R09NegZMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R09NegZMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R09NegZMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R09NegZMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R09NegZMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R09NegZMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R09NegZMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R09NegZMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R09NegZMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R09NegZMask26
private noncomputable def m25 : Nat := certificateQuadGeo8R09NegZMask27
private noncomputable def m26 : Nat := certificateQuadGeo8R09NegZMask28
private noncomputable def m27 : Nat := certificateQuadGeo8R09NegZMask29
private noncomputable def m28 : Nat := certificateQuadGeo8R09NegZMask30
private noncomputable def m29 : Nat := certificateQuadGeo8R09NegZMask31
private noncomputable def m30 : Nat := certificateQuadGeo8R09NegZMask32
private noncomputable def m31 : Nat := certificateQuadGeo8R09NegZMask33
private noncomputable def m32 : Nat := certificateQuadGeo8R09NegZMask34
private noncomputable def m33 : Nat := certificateQuadGeo8R09NegZMask35
private noncomputable def m34 : Nat := certificateQuadGeo8R09NegZMask36
private noncomputable def m35 : Nat := certificateQuadGeo8R09NegZMask37
private noncomputable def m36 : Nat := certificateQuadGeo8R09NegZMask38
private noncomputable def m37 : Nat := certificateQuadGeo8R09NegZMask39
private noncomputable def m38 : Nat := certificateQuadGeo8R09NegZMask40
private noncomputable def m39 : Nat := certificateQuadGeo8R09NegZMask41
private noncomputable def m40 : Nat := certificateQuadGeo8R09NegZMask42
private noncomputable def m41 : Nat := certificateQuadGeo8R09NegZMask43
private noncomputable def m42 : Nat := certificateQuadGeo8R09NegZMask44
private noncomputable def m43 : Nat := certificateQuadGeo8R09NegZMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo8R09NegZMask46
private noncomputable def m43c450 : Nat := certificateQuadGeo8R09NegZMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R09NegZMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R09NegZMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R09NegZMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R09NegZMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R09NegZMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R09NegZMask53
private noncomputable def m49c0 : Nat := certificateQuadGeo8R09NegZMask54
private noncomputable def m50 : Nat := certificateQuadGeo8R09NegZMask55
private noncomputable def m51 : Nat := certificateQuadGeo8R09NegZMask56
private noncomputable def m52 : Nat := certificateQuadGeo8R09NegZMask57
private noncomputable def m53 : Nat := certificateQuadGeo8R09NegZMask58
private noncomputable def m54 : Nat := certificateQuadGeo8R09NegZMask59
private noncomputable def m55 : Nat := certificateQuadGeo8R09NegZMask60
private noncomputable def m56 : Nat := certificateQuadGeo8R09NegZMask61
private noncomputable def m57 : Nat := certificateQuadGeo8R09NegZMask62
private noncomputable def m58 : Nat := certificateQuadGeo8R09NegZMask63
private noncomputable def m59 : Nat := certificateQuadGeo8R09NegZMask64
private noncomputable def m60 : Nat := certificateQuadGeo8R09NegZMask65
private noncomputable def m61 : Nat := certificateQuadGeo8R09NegZMask66
private noncomputable def m62 : Nat := certificateQuadGeo8R09NegZMask67
private noncomputable def m63 : Nat := certificateQuadGeo8R09NegZMask68
private noncomputable def m64 : Nat := certificateQuadGeo8R09NegZMask69
private noncomputable def m64c0 : Nat := certificateQuadGeo8R09NegZMask70
private noncomputable def m65 : Nat := certificateQuadGeo8R09NegZMask71
private noncomputable def m66 : Nat := certificateQuadGeo8R09NegZMask72
private noncomputable def m67 : Nat := certificateQuadGeo8R09NegZMask73
private noncomputable def m68 : Nat := certificateQuadGeo8R09NegZMask74
private noncomputable def m69 : Nat := certificateQuadGeo8R09NegZMask75
private noncomputable def m70 : Nat := certificateQuadGeo8R09NegZMask76
private noncomputable def m71 : Nat := certificateQuadGeo8R09NegZMask77
private noncomputable def m72 : Nat := certificateQuadGeo8R09NegZMask78
private noncomputable def m73 : Nat := certificateQuadGeo8R09NegZMask79
private noncomputable def m74 : Nat := certificateQuadGeo8R09NegZMask80
private noncomputable def m75 : Nat := certificateQuadGeo8R09NegZMask81
private noncomputable def m76 : Nat := certificateQuadGeo8R09NegZMask82
private noncomputable def m77 : Nat := certificateQuadGeo8R09NegZMask83
private noncomputable def m78 : Nat := certificateQuadGeo8R09NegZMask84
private noncomputable def m79 : Nat := (sunMask% ["g4320/"])
private noncomputable def m80 : Nat := certificateQuadGeo8R09NegZMask85
private noncomputable def m81 : Nat := certificateQuadGeo8R09NegZMask86
private noncomputable def m82 : Nat := certificateQuadGeo8R09NegZMask87
private noncomputable def m83 : Nat := (sunMask% ["g4320/"])
private noncomputable def m84 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 195208, 38773, 9985, 34497, 94427, 199396, 78843, 34638, 27072, 208152, 64490, 26884,
    94072, 340031, 94183, 45181, 37644, 37603, 10172, 104059, 101045, 10210, 157786, 266450,
    10280, 34912, 79019, 10451, 27179, 293781, 94479, 49314, 37676, 39285, 109255, 27632, 311042,
    259172, 69349, 37958, 357738, 103223, 272305, 68270, 176829, 259226, 115489, 210869, 104284,
    637, 37859, 39233, 27929, 293850, 178046, 346702, 312131, 64544, 271484, 319333, 139025,
    100978, 39649, 267649, 79972, 235415, 27730, 39472, 299957, 94897, 195344, 222004, 235127,
    39045, 196429, 291327, 299044, 80139, 70364, 289991, 189264, 80260, 53725, 166945, 101237,
    39852, 61791, 150894, 27823, 79918, 35430, 163696, 272092, 315681, 148700, 353841, 220117,
    147245, 53968, 104739, 320577, 299129, 151050, 103150, 35416, 40537, 44033, 80590, 158043,
    61730, 53756, 28261, 315599, 101208, 163823, 11416, 360395, 220752, 28178, 48899, 260894,
    34857, 52883, 70600, 303711, 124623, 312822, 46254, 1647, 70731, 158206, 286161, 11039,
    105258, 44658, 293038, 95390, 29280, 205886, 288072, 288059, 62158, 28780, 45451, 229378,
    196497, 322487, 127525, 252836, 357788, 2739, 250299, 71773, 218214, 81326, 167068, 285505,
    255697, 206487, 136492, 151529, 136739, 142969, 244216, 294082, 355370, 221184, 161565, 1850,
    29314, 180506, 80964, 261085, 136547, 2470, 206267, 205713, 180546, 325011, 250202, 151403,
    293503, 101299, 304194, 187071, 114978, 13749, 194046, 50454, 196174, 178937, 186389, 208891,
    321280, 322230, 312186, 101778, 281490, 2113, 45503, 169722, 229446, 187757, 13059, 189342,
    255647, 311519, 13117, 113078, 169741, 242150, 222388, 351051, 158577, 95901, 13237, 108025,
    40122, 107372, 40687, 350467, 40690, 312850, 73050, 279900, 136573, 66496, 320044, 206557,
    95907, 48543, 81569, 138795, 320167, 406968, 43162, 222922, 72425, 116514, 143969, 98022,
    105533, 259394, 205991, 130874, 301923, 304812, 357808, 139477, 130940, 30140, 72605, 143395,
    16997, 291607, 167515, 144086, 244336, 29041, 209287, 162289, 181083, 14565, 271637, 187515,
    103800, 123786, 85154, 55313, 218128, 267153, 381652, 206815, 241076, 132708, 266833, 294983,
    171124, 229095, 51213, 116589, 113539, 47164, 282466, 206214, 267686, 96183, 268507, 239613,
    81685, 2433, 198503, 236479, 197579, 252771, 176871, 12926, 35546, 82015, 151325, 355302,
    54408, 52834, 14044, 228178, 48293, 288181, 226805, 194086, 128836, 201194, 299216, 242337,
    335580, 303186, 103720, 291345, 136498, 326512, 239638, 137035, 317770, 357804, 258513,
    250351, 188349, 50777, 170074, 73465, 190120, 131908, 189849, 279662, 4239, 18002, 116964,
    176170, 270207, 15268, 188480, 351947, 285755, 272936, 381012, 68457, 15468, 200425, 17027,
    190199, 85696, 241148, 212583, 48933, 304835, 110210, 189370, 189880, 4872, 46994, 170080,
    63445, 132305, 56444, 162029, 315050, 144277, 98203, 113449, 259723, 309057, 346286, 15898,
    209357, 116548, 149321, 253988, 31718, 144445, 98307, 320732, 404903, 271667, 139166, 270983,
    209722, 105829, 36842, 63515, 194349, 355344, 309251, 97239, 322700, 148720, 293204, 255857,
    189715, 177016, 299352, 348501, 179342, 346714, 71252, 217769, 39981, 63351, 220174, 52999,
    81404, 13265, 74392, 73425, 142352, 96875, 179490, 130796, 82614, 111935, 392834, 181411,
    4183, 82639, 189868, 73677, 107519, 162272, 337886, 153314, 229543, 357834, 181464, 181003,
    164303, 14509, 84868, 243172, 30179, 160993, 319488, 218086, 267126, 36664, 98150, 137508,
    85097, 221438, 4906, 111675, 325748]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [140958, 293687, 132487, 294948, 226517, 294691, 331711, 144463, 101500, 206131, 201427, 117291,
    152968, 357840, 16197, 16271, 131550, 74102, 357499, 294121, 253873, 193551, 45484, 292399,
    248234, 165881, 262071, 340671, 83537, 150099, 236910, 218411, 209677, 242459, 97043, 200657,
    259292, 250607, 17678, 248071, 131488, 201528, 190889, 113754, 282859, 113773, 86272, 374660,
    410965, 335733, 357884, 56623, 230202, 56626, 237288, 422555, 373922, 322063, 322888, 144952,
    352186, 144963, 258536, 300802, 258556, 414072, 320773, 244563, 133283, 418157, 432084,
    145183, 269718, 105957, 106015, 18953, 5978, 290378, 370743, 240452, 395684, 413767, 201803,
    317135, 244678, 317909, 86662, 417773, 309436, 355520, 357939, 6121, 213400, 395129, 209813,
    256305, 409486, 285036, 64268, 182266, 19301, 309497, 414741, 310380, 313360, 316274, 251261,
    65880, 348971, 317976, 334257, 357972, 344540, 87077, 137951, 414770, 209908, 263063, 182453,
    344671, 182474, 98709, 358009, 398737, 351192, 344690, 303357, 400332, 242543, 415259, 334489,
    295947, 227079, 337925, 244982, 87254, 357541, 141334, 305768, 148255, 352393, 224049, 242035,
    209974, 102492, 356937, 393885, 365771, 221730, 256528, 358102, 219050, 118814, 189403,
    350289, 118844, 118850, 138925, 379016, 57682, 305912, 354979, 133960, 358128, 305936, 358156,
    253117, 302722, 358182, 267770, 358201, 6864, 354879, 242571, 224619, 6932, 318145, 354454,
    57871, 416437, 358255, 358271, 358284, 172339, 423698, 358298, 349171, 251621, 110658, 88156,
    296470, 253244, 231115, 275080, 255180, 219251, 387764, 278311, 251719, 335277, 404957,
    378327, 88354, 432100, 418404, 199324, 358368, 127171, 167843, 119549, 251761, 313709, 389971,
    309843, 231267, 395232, 253370, 58303, 88609, 106321, 386068, 21496, 168991, 357001, 88723,
    21521, 172697, 374914, 408967, 358448, 21605, 367770, 291858, 358480, 192114, 21797, 347024,
    88927, 367778, 7858, 119697, 334000, 347078, 347104, 319763, 224910, 192234, 358550, 173065,
    306625, 328168, 318427, 154811, 346141, 89304, 231736, 108112, 187916, 347162, 99241, 306698,
    198010, 43447, 347936, 225009, 389646, 245735, 22437, 215070, 369912, 377674, 356214, 225139,
    89608, 22567, 352952, 186524, 358571, 89632, 241626, 215380, 369954, 59530, 76516, 120778,
    238230, 8652, 173827, 184196, 155575, 337944, 215524, 276088, 358640, 347492, 59642, 343720,
    280596, 425276, 358677, 358703, 165323, 257416, 367958, 285189, 417583, 23438, 203436, 37192,
    355087, 194942, 121035, 345449, 353252, 221792, 307172, 379255, 246174, 192886, 358758, 99653,
    107683, 186276, 358774, 366324, 203622, 375362, 257460, 380887, 371006, 184446, 156101,
    361809, 184508, 412818, 203793, 106620, 189056, 165366, 339308, 358815, 348572, 246237,
    333128, 176544, 33614, 365195, 225339, 339414, 414536, 66044, 225422, 227515, 184739, 410509,
    24015, 121313, 320528, 47742, 346430, 60354, 216130, 395449, 9526, 121514, 350977, 349829,
    372368, 121587, 232482, 317009, 222341, 281291, 235211, 103975, 77264, 60667, 77295, 297791,
    355116, 355258, 347802, 185001, 374374, 216531, 42213, 385933, 358912, 318932, 428941, 232739,
    358931, 374415, 388760, 134607, 298024, 420206, 308025, 52009, 134672, 403831, 284331, 321920,
    289752, 298038, 259947, 298057, 42310, 134742, 226002, 317244, 292771, 219880, 122132, 246761,
    316002, 308187, 134786, 60803, 25321, 411743, 25365, 271946, 409377, 160340, 409734, 135005,
    375214, 411745, 359049, 135117, 366690, 269804, 249432, 359081, 317493, 138365, 301493,
    216980, 111803, 407773, 333425, 25662, 420221, 233078, 319999, 320000, 359132, 359139, 281442]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [359161, 345977, 424988, 106829, 138493, 356604, 359188, 265885, 160482, 162947, 357118, 271259,
    395933, 359237, 418633, 233198, 246896, 204736, 61238, 267814, 204963, 359279, 359292, 122693,
    239304, 337363, 217210, 350800, 242771, 350249, 359306, 350265, 258318, 128446, 239377, 93654,
    357685, 175544, 359324, 142686, 226399, 429947, 266225, 160629, 100598, 334238, 421906,
    395561, 357427, 247068]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1,
  0) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [48100, 53383, 114800, 48119, 157770, 69659, 37543, 98, 157737, 93954, 66783, 34368, 78782,
    48806, 93969, 34401, 188, 199436, 10091, 129149, 27263, 49228, 157885, 277818, 26792, 79093,
    126931, 208652, 63085, 61552, 27276, 34473, 26994, 66902, 44732, 300220, 125509, 79085, 68244,
    34604, 142056, 547, 94234, 26868, 148655, 49308, 34612, 69903, 79045, 205386, 94201, 100734,
    94274, 95088, 61655, 103111, 107092, 189258, 104115, 68361, 199578, 79251, 28304, 376023,
    95293, 11455, 48257, 10756, 160774, 287448, 317541, 205652, 107919, 107835, 79195, 912,
    269959, 53730, 39362, 10588, 80554, 168477, 112131, 211434, 217501, 109307, 95326, 71516,
    161421, 70562, 68525, 70849, 160717, 322436, 217481, 10807, 5304, 280292, 95468, 68477,
    112496, 49613, 272420, 95529, 129918, 271406, 168912, 266428, 35053, 39506, 28505, 268251,
    11689, 150817, 189538, 123256, 112330, 125788, 11532, 150912, 280357, 365063, 108796, 193510,
    321275, 222042, 42999, 208905, 335530, 35672, 170999, 70589, 12209, 35032, 1181, 1398, 34884,
    1443, 70540, 300278, 49644, 11495, 63709, 158277, 67000, 80427, 151036, 104618, 80432, 1800,
    28273, 124502, 200783, 123543, 112579, 46151, 117365, 290805, 378818, 130132, 241205, 194024,
    279338, 17760, 236590, 322009, 111651, 117776, 111594, 212750, 17112, 105109, 151903, 31643,
    53158, 4921, 294665, 109952, 105801, 143640, 363955, 143650, 137646, 337381, 142818, 29279,
    95245, 196130, 115768, 49932, 43744, 193461, 48919, 150633, 79539, 39879, 311100, 827, 39340,
    254469, 95692, 312865, 104769, 126969, 311440, 44828, 67075, 197561, 142214, 269633, 80746,
    316121, 50057, 199857, 107349, 109712, 35625, 235542, 43107, 229351, 54557, 299487, 38366,
    95932, 130503, 54957, 73366, 102075, 40214, 153230, 300475, 143349, 311584, 139444, 194182,
    140408, 105511, 367364, 310239, 65506, 31451, 244104, 4664, 31467, 170956, 255948, 229585,
    83639, 351649, 38417, 143550, 403202, 313023, 261737, 369544, 178171, 85198, 40404, 303221,
    17460, 179104, 4928, 233812, 218144, 212141, 220562, 228071, 5116, 340803, 423049, 310340,
    253783, 313226, 374250, 288497, 18665, 320797, 368611, 408484, 319625, 413459, 191095, 86832,
    98759, 255434, 310967, 224076, 57519, 305845, 296031, 365815, 57654, 234238, 313463, 365885,
    359795, 347529, 370071, 365010, 314199, 33522, 215773, 207643, 320383, 234505, 195146, 246213,
    396233, 99782, 246798, 156943, 400033, 319945, 139755, 66174, 107730, 319983, 363645, 386415,
    62918, 387050, 239223, 149826, 26183, 163009, 372156, 106897, 157621]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [166778, 100632, 26689, 93932, 94048, 43595, 78803, 26853, 69803, 106965, 49240, 303752, 140003,
    772, 42693, 908, 178919, 247940, 44554, 10601, 199486, 125189, 841, 49127, 303718, 12364,
    170692, 132423, 125120, 128573, 35873, 112569, 1786, 260851, 1044, 112163, 95074, 85591,
    270578, 103036, 79357, 303816, 115586, 28368, 11828, 205705, 293875, 79806, 189555, 303974,
    116045, 29379, 127029, 292433, 29819, 140159, 229362, 125825, 304511, 63379, 282578, 255958,
    252920, 211148, 226707, 18125, 250585, 86210, 305196, 244496, 213568, 148178, 238517, 177785,
    92516, 322185, 373369, 429655]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 7, -8) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [166778, 26581, 26654, 34329, 100632, 26689, 93932, 94048, 26853, 260733, 43595, 37586, 69647,
    78803, 27164, 48478, 235259, 78866, 178919, 49283, 128617, 94135, 64501, 49127, 10232, 125120,
    44554, 199486, 1786, 260855, 167314, 211148, 11828, 205707, 44090, 293875, 79806, 53809,
    292433, 142262, 355328, 16940, 17370, 35760, 175985, 317732, 250585, 391656, 359923, 339275,
    425607, 322185]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 5, -8) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [166778, 26581, 48461, 26689, 100632, 94099, 26740, 106965, 140003, 44554, 908, 64479, 49283,
    247940, 772, 63112, 53620, 303718, 311408, 199486, 49127, 348605, 125120, 128573, 115586,
    70767, 35873, 64866, 28126, 158419, 111338, 112163, 161350, 63721, 95074, 226707, 303816,
    1652, 189555, 29379, 229362, 125825, 113250, 304511, 63379, 163247, 282578, 255958, 252924,
    105168, 376194, 391656, 148178, 118641, 41550, 289554, 177785, 204119, 405199, 92516, 246768,
    92700, 92811, 322185, 373369, 429655, 157581]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [166778, 26581, 34329, 43595, 10417, 94099, 37586, 260733, 235259, 64501, 124487, 64479, 49283,
    53595, 63112, 10232, 311408, 303718, 11617, 125120, 103036, 158124, 95263, 68322, 63721,
    167314, 355328, 129926, 205705, 42870, 95547, 260851, 189555, 841, 29379, 29819, 142262,
    16940, 304511, 63379, 68740, 304876, 17370, 175985, 317732, 18125, 300931, 118641, 207113,
    177785, 92811, 425607, 93515, 337098, 157581]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [26581, 34329, 48119, 69647, 157737, 37543, 78782, 98, 48806, 63085, 26792, 38845, 10091,
    300220, 26994, 301759, 94135, 43595, 79093, 44732, 34401, 63112, 217471, 27276, 100734, 49255,
    310, 136208, 277818, 150245, 157885, 260733, 129149, 10232, 69903, 199436, 69737, 49283,
    103100, 64501, 148655, 61554, 49308, 27236, 64543, 94234, 37586, 547, 34620, 38951, 103036,
    258431, 115482, 104115, 37741, 11229, 129918, 79251, 160774, 322436, 128617, 53595, 49644,
    27263, 53636, 79195, 248600, 186577, 217481, 1752, 125664, 939, 42956, 258485, 222487, 303830,
    163350, 211434, 109307, 43967, 189492, 71516, 80554, 49613, 317541, 80284, 107919, 111826,
    112496, 28505, 161411, 34884, 11696, 44090, 150912, 841, 243578, 80179, 320053, 95293, 68477,
    70892, 158082, 226557, 70976, 158938, 125661, 10977, 160717, 27597, 11455, 48257, 142818,
    64752, 39506, 268251, 150817, 80427, 101624, 39879, 68322, 266901, 104879, 140360, 355328,
    95468, 11689, 70541, 95405, 151036, 104618, 42870, 11532, 222036, 320473, 123580, 95744,
    72950, 13083, 304268, 335530, 142262, 65220, 36580, 70589, 35022, 12187, 217729, 72783, 29279,
    115886, 71091, 49928, 293875, 193461, 1786, 293893, 112330, 272420, 28714, 64945, 39340,
    13432, 193510, 123543, 117365, 29379, 169860, 142214, 272571, 123556, 302518, 68590, 84382,
    243986, 169701, 13030, 38273, 199857, 359980, 17760, 167314, 54557, 61906, 299487, 130481,
    123658, 272918, 278007, 252884, 16940, 105600, 229567, 105678, 31451, 229585, 17064, 115145,
    105109, 144154, 294858, 334351, 108090, 56025, 15682, 261737, 162364, 369544, 164371, 374456,
    85198, 40406, 17370, 143622, 294665, 181715, 200634, 123884, 109952, 105801, 317732, 233812,
    136925, 5116, 67628, 35032, 101068, 196130, 205707, 115768, 158277, 125788, 272170, 1800,
    317754, 312869, 148982, 200783, 104769, 211585, 46151, 81022, 299331, 80746, 221133, 197591,
    294176, 126077, 28886, 71298, 82030, 222860, 177406, 236590, 235542, 43107, 29854, 48366,
    208258, 54957, 13385, 244298, 229115, 67502, 130917, 147503, 190167, 83587, 73800, 211008,
    126019, 15490, 244104, 159414, 41120, 4700, 68740, 178304, 218342, 351649, 273499, 107541,
    152022, 266830, 36701, 178362, 395577, 178171, 186605, 179400, 181144, 117125, 416295, 303221,
    346301, 56149, 67577, 281073, 143640, 55510, 212141, 143650, 38067, 161640, 327080, 319625,
    221248, 365650, 218783, 19157, 133437, 191095, 197882, 300931, 355600, 331963, 87125, 19733,
    98759, 359923, 227988, 295957, 87272, 373891, 57519, 365815, 333926, 422302, 114334, 381981,
    38645, 21073, 187563, 186109, 32771, 253648, 21344, 365938, 407743, 336166, 278408, 360648,
    428001, 207391, 192161, 428221, 231627, 89108, 173075, 58993, 154906, 352893, 89368, 120230,
    22548, 339025, 259331, 211318, 240875, 192683, 413896, 278548, 203442, 334077, 33475, 197128,
    318639, 297295, 33522, 370184, 215773, 360125, 234505, 301215, 368034, 337295, 297540, 318786,
    409258, 287938, 265002, 9545, 92516, 66097, 160269, 319945, 134986, 60933, 284396, 359024,
    360191, 107730, 425607, 25694, 319983, 265911, 175415, 135734, 93515, 426359, 26183, 337098,
    372156, 240956, 254638, 141972, 141985, 359685]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 1, -4) (1, 1, 0) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [48100, 66783, 26654, 100632, 27164, 94062, 93932, 157770, 93954, 78803, 235259, 142056, 93969,
    94201, 66902, 34667, 178919, 48478, 26853, 199578, 95326, 61655, 290002, 126931, 34604,
    142077, 199486, 28304, 10807, 293762, 310417, 68244, 49650, 287448, 170999, 123244, 28410,
    80432, 11559, 28025, 321275, 322009, 222283, 132153, 53158, 35760, 211148, 31847, 280292,
    26911, 34459, 49870, 300278, 115818, 5304, 54016, 260855, 311100, 79806, 188238, 39413,
    101104, 53809, 201584, 151345, 270081, 294799, 109868, 273190, 17112, 175985, 220562, 375862,
    344390, 410842, 110482, 334950, 305845, 347529, 413323, 179786, 321564, 122421, 379383,
    327030, 149826, 163009]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 3, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [43, 37509, 93951, 94062, 26654, 66783, 34667, 155, 310417, 66902, 48884, 249, 42541, 26925,
    64060, 10915, 26911, 199578, 10756, 115903, 78803, 293762, 142077, 104384, 293999, 124464,
    199486, 49650, 28025, 208502, 178919, 1346, 28410, 235467, 39413, 81072, 178127, 169681,
    222283, 170956, 255949, 5550, 132153, 49870, 35053, 150869, 43744, 115818, 260855, 293971,
    101104, 108829, 53809, 97355, 38014, 116216, 107993, 113052, 30864, 151345, 14074, 253973,
    50574, 54608, 316710, 294799, 109868, 310468, 4420, 4618, 250535, 144499, 282711, 112868,
    218740, 274325, 431750, 414223, 37201, 179786, 386152, 319001, 122421]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, 1, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [48100, 69659, 66783, 157770, 93954, 235259, 49519, 42541, 208467, 10417, 66902, 178918, 94201,
    94274, 126931, 64060, 61655, 26868, 199578, 10915, 10756, 68244, 34604, 95326, 63721, 249,
    150869, 28273, 287448, 205671, 81072, 170999, 79045, 49870, 95263, 70849, 5304, 80432, 95529,
    95547, 321275, 130132, 322009, 17112, 4921, 400642, 280292, 35053, 95245, 158124, 11495,
    54016, 271406, 269959, 827, 126969, 194024, 4664, 31467, 170956, 67054, 38417, 252920, 175985,
    190297, 206092, 322240, 31847, 337381, 344390, 110482, 110574, 118641, 347529, 413323, 400033,
    386152, 122421, 217061, 149826, 163009]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [43, 48100, 37509, 26654, 157770, 266335, 34667, 235259, 49519, 93954, 48884, 64060, 42541,
    103045, 10417, 39413, 10915, 310417, 39494, 49650, 61625, 80771, 26911, 249, 178918, 128581,
    81072, 169681, 222283, 5550, 112868, 103489, 35043, 290026, 95245, 30725, 150869, 115818,
    67000, 5304, 95529, 95547, 79539, 269959, 235467, 53809, 97355, 107339, 50574, 316710, 294799,
    109868, 305030, 288219, 4664, 17112, 168661, 267888, 3470, 4928, 31847, 144499, 337381,
    218740, 110482, 274325, 6514, 413323, 234584, 62835, 122421]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [48100, 114804, 166778, 63056, 157737, 48461, 157770, 98, 93954, 78782, 48806, 34712, 34401,
    157807, 188, 235259, 94045, 49519, 63085, 27266, 94164, 129149, 199386, 63112, 300210, 94274,
    157885, 69903, 45204, 126931, 53430, 38887, 26868, 49283, 10417, 26740, 94099, 64144, 34604,
    10332, 68244, 64479, 94201, 79045, 79085, 69957, 49308, 239558, 94258, 189262, 10504, 38951,
    249556, 10756, 66970, 293814, 79813, 348605, 63721, 48257, 280292, 205466, 115521, 107919,
    193409, 53620, 300353, 68322, 269959, 150499, 11617, 49445, 10784, 168477, 49950, 95529,
    376023, 111338, 160872, 303057, 311408, 112131, 158124, 189555, 124502, 205671, 235424,
    129760, 27192, 266428, 11689, 288041, 48919, 150912, 1016, 103395, 39340, 103111, 64752,
    100998, 150817, 196130, 271406, 109307, 150728, 115886, 107958, 62107, 67000, 193461, 112330,
    365063, 79746, 375286, 13339, 236447, 103489, 377863, 189538, 123256, 28126, 95653, 95405,
    39619, 54016, 28137, 64945, 284686, 193510, 211585, 29379, 112636, 194024, 107349, 54547,
    163559, 301833, 73107, 72187, 168563, 105678, 31467, 196233, 66478, 70589, 158373, 95263,
    104618, 80432, 79539, 266483, 80919, 126969, 44828, 290805, 190333, 355283, 206303, 80746,
    279614, 2843, 35625, 67197, 147387, 322009, 29854, 125825, 198699, 346766, 159344, 111594,
    65506, 304511, 118090, 68729, 4664, 170956, 67054, 38417, 38052, 101482, 132320, 15682, 31643,
    229976, 85198, 212651, 177467, 211163, 233812, 382988, 117906, 158878, 400642, 50350, 322829,
    354837, 1447, 95245, 49932, 64898, 150633, 312865, 217755, 311440, 208221, 304159, 54757,
    130132, 193531, 42999, 269633, 50057, 115011, 14908, 2938, 161907, 286874, 200325, 95932,
    130503, 206581, 302627, 73366, 160989, 250442, 139444, 50165, 126166, 288201, 102144, 152474,
    363928, 72515, 278007, 117776, 252886, 313095, 113250, 229559, 63379, 53135, 5482, 338266,
    198382, 229585, 333758, 36580, 218388, 429393, 29072, 151903, 313023, 85068, 4921, 305048,
    252920, 177448, 83945, 304619, 123862, 65264, 326370, 322240, 4928, 137646, 220562, 228071,
    340803, 63490, 362203, 337381, 327084, 423049, 171559, 86320, 374250, 262664, 18665, 408484,
    344390, 6029, 426772, 372636, 352313, 323065, 290410, 133437, 145367, 67683, 114094, 381349,
    202178, 6589, 270658, 191250, 148178, 293134, 118641, 235034, 327634, 145995, 373891, 209998,
    389895, 355218, 247418, 365885, 118928, 336525, 289348, 215575, 347529, 23476, 387199, 264579,
    220987, 33545, 215773, 177785, 379288, 428769, 340477, 287938, 225614, 196385, 297735, 234598,
    9810, 358907, 359497, 265362, 43498, 404723, 403842, 299911, 408232, 129640, 92495, 185187,
    169116, 60832, 139755, 346483, 60933, 345843, 92700, 106736, 422468, 92811, 427938, 135300,
    175200, 363645, 135402, 34071, 239141, 359558, 371869, 351515, 146998, 372156, 359859, 285976,
    136153, 355176, 411212, 429710, 136194, 175664]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26581, 69659, 48119, 26689, 34368, 93969, 10091, 199436, 49228, 26792, 69646, 66783, 277818,
    94234, 205386, 148655, 34612, 140003, 125509, 247940, 79093, 142056, 128573, 772, 79195,
    272181, 112163, 49613, 280357, 287448, 161350, 27263, 208467, 100734, 29279, 908, 11455,
    222259, 61552, 125120, 158419, 160717, 123543, 72962, 272641, 53158, 206126, 105801, 322436,
    136331, 34884, 49644, 11495, 35248, 150992, 95278, 80427, 272420, 311100, 81657, 117365,
    71872, 236590, 158627, 38366, 96597, 149946, 229370, 54957, 130068, 105033, 400136, 163247,
    309167, 261737, 178171, 17460, 72656, 319625, 177638, 360211, 263042, 98759, 352479, 224288,
    370071, 234505, 195138, 318771, 388710, 400033, 319945, 366707, 254279, 61050, 100309, 100411,
    429655]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 7, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26581, 69659, 34329, 48119, 34368, 26792, 10091, 49228, 66783, 94234, 205386, 79093, 260733,
    277818, 148655, 79027, 199436, 124487, 125509, 34612, 199578, 160774, 44732, 142056, 79195,
    79251, 112236, 10466, 49613, 287448, 61552, 64501, 37586, 27263, 125120, 29279, 150869, 11455,
    322436, 34884, 151036, 205652, 95293, 123543, 299331, 335530, 53158, 208652, 547, 49644,
    11495, 35248, 80427, 125788, 272420, 42870, 1800, 311100, 160717, 81657, 46151, 117365,
    199841, 50526, 299487, 38366, 142262, 54957, 331074, 244104, 83639, 209259, 201332, 261737,
    178171, 105801, 317732, 72656, 319625, 350405, 360211, 98759, 57519, 352479, 234505, 195138,
    400033, 386152, 319945, 100305, 93515, 337098, 300067]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 5, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69659, 26602, 34310, 260646, 93969, 66783, 49228, 34368, 94401, 69646, 310119, 208467, 127346,
    34694, 10466, 128573, 142056, 284612, 260746, 28453, 112163, 161350, 11956, 61552, 272227,
    291510, 49613, 908, 125509, 49248, 140003, 42693, 277864, 34999, 136609, 158419, 221970,
    335515, 235146, 205386, 80100, 189304, 28361, 49651, 351038, 308900, 72962, 71872, 272641,
    4684, 163247, 84255, 199989, 74230, 293187, 136331, 123180, 107071, 35950, 266627, 150869,
    11495, 35248, 161525, 95278, 280357, 130276, 252805, 50526, 49783, 158627, 66520, 149946,
    229650, 130068, 331074, 167361, 123754, 212014, 116956, 212555, 3230, 142368, 105583, 288223,
    3244, 400136, 131018, 131098, 53158, 29166, 374735, 177638, 263042, 195138, 388710, 216308,
    353561, 378273, 254279, 160466, 303556, 227753, 157565, 425003, 266266, 300067]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 7, -8) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [26581, 34310, 34329, 38809, 26792, 34787, 78921, 10091, 199436, 79093, 69646, 125509, 34459,
    260733, 37691, 160774, 37586, 10466, 79027, 939, 112163, 64501, 124487, 63165, 79195, 28453,
    208467, 34999, 136413, 29279, 161350, 107071, 129926, 35229, 150869, 12040, 205626, 80070,
    235146, 71872, 66520, 288223, 74230, 547, 39494, 64783, 64798, 35248, 125788, 42870, 160717,
    260170, 322479, 351038, 130120, 54080, 252805, 54399, 50526, 72962, 255736, 39775, 303177,
    38366, 142262, 54957, 331074, 74534, 65539, 142368, 260313, 36703, 262399, 288255, 31818,
    74060, 82799, 43296, 30647, 84255, 31977, 18965, 251111, 344450, 295643, 374735, 350405,
    19499, 264618, 353561, 319945, 269568, 303556, 217145, 93515, 426359, 300067]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 5, -8) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [48100, 26581, 48119, 34329, 69647, 157737, 157770, 98, 93954, 78782, 48806, 10091, 44732,
    79093, 235259, 26792, 63112, 49519, 34459, 124487, 10232, 69978, 26977, 157875, 10417, 260733,
    199436, 126931, 64501, 178918, 79027, 94201, 37586, 49283, 10332, 547, 148655, 42541, 208467,
    10466, 10784, 64060, 160774, 322198, 136376, 49387, 66970, 266428, 39494, 311408, 939, 79195,
    109307, 80554, 1752, 139361, 160717, 63721, 48271, 150869, 269959, 150499, 80070, 27597,
    11455, 303057, 12187, 217729, 158938, 115886, 68322, 95293, 64752, 95326, 136413, 1443,
    150831, 196130, 95529, 95547, 28714, 79539, 335530, 140360, 103489, 112496, 71516, 34884,
    35229, 29279, 70541, 158124, 43943, 35248, 293875, 226557, 70976, 80432, 81072, 80771, 266967,
    290149, 142262, 153422, 12209, 158082, 107958, 158099, 95263, 67000, 95405, 42870, 1467,
    150633, 39879, 284686, 30749, 123543, 211585, 29379, 54080, 304159, 299331, 142214, 272571,
    242026, 95772, 243986, 13985, 116707, 129179, 54557, 303177, 38366, 66520, 48366, 301833,
    38383, 223320, 72187, 14475, 252886, 288307, 313095, 288219, 181044, 63399, 83639, 98069,
    63439, 17112, 168661, 261737, 164371, 117125, 4948, 143640, 305007, 337381, 5173, 30647,
    35393, 35032, 95245, 71091, 112547, 115768, 193461, 80427, 125788, 1800, 180384, 317754,
    322479, 325690, 193902, 254884, 81022, 54757, 30771, 101136, 269633, 161907, 167314, 29785,
    158627, 36356, 236638, 228096, 54957, 168563, 109868, 355328, 65516, 241366, 270412, 415009,
    333758, 67054, 68740, 31521, 108088, 3470, 309195, 83833, 305048, 374456, 186605, 330369,
    40406, 31671, 17288, 252920, 17370, 190544, 65264, 200634, 152987, 45612, 350928, 248247,
    74139, 399656, 300880, 68840, 352313, 397907, 6141, 241470, 344450, 133437, 237549, 110486,
    274325, 197882, 374735, 145478, 67683, 87118, 114136, 87125, 57289, 293134, 118641, 188756,
    57519, 254113, 283170, 333926, 224224, 118885, 32547, 38629, 192683, 241708, 67984, 347529,
    264618, 413323, 360125, 343912, 337295, 396258, 193080, 229206, 287938, 265002, 225614,
    297735, 358907, 42086, 359497, 238864, 395649, 33836, 319945, 134986, 60939, 135080, 92811,
    375798, 350737, 107730, 265799, 185480, 426564, 175415, 289923, 93358, 93515, 426359, 157447,
    337098, 353669, 208038, 141946, 353749, 185585, 337154]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [166778, 300220, 63085, 43595, 34401, 129149, 100734, 38887, 69903, 277818, 103111, 94099, 249,
    64144, 34612, 10756, 34604, 49308, 322436, 129918, 61554, 79251, 10527, 94234, 64479, 79045,
    217481, 61655, 94274, 107919, 205671, 27263, 68244, 26868, 38951, 161421, 288041, 125661,
    11617, 53595, 66478, 64798, 189555, 35053, 11689, 300353, 49644, 112330, 150912, 28137,
    205652, 365063, 39340, 81657, 194024, 82370, 163559, 61906, 111594, 304511, 118090, 31467,
    17064, 115145, 15682, 4921, 177467, 233812, 400642, 280292, 142818, 43744, 151036, 54016,
    11532, 64945, 271406, 46151, 117365, 126969, 80746, 72950, 359980, 359708, 322009, 299487,
    81489, 117776, 229567, 63379, 53135, 105678, 31451, 244104, 4664, 36580, 209259, 201332,
    38417, 295068, 36701, 162364, 229974, 178171, 85198, 303221, 143622, 206092, 105801, 322240,
    67577, 4928, 54707, 72656, 382990, 143650, 38067, 354837, 74230, 344390, 6029, 218783, 300931,
    355600, 98759, 295963, 373891, 389895, 352479, 155727, 234505, 196385, 234598, 400033, 386152,
    139755, 427936, 425607, 102944, 217061, 372156]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 3, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [37543, 74, 63070, 266321, 63085, 38845, 34401, 43595, 129149, 249, 49255, 277818, 103045,
    34612, 26911, 100734, 322436, 128617, 61554, 27263, 34667, 79251, 286069, 235467, 38925,
    38951, 290026, 49308, 53636, 42956, 282444, 217481, 70892, 43683, 44090, 841, 61625, 142778,
    125661, 334908, 365063, 209433, 107339, 53595, 142818, 35022, 299112, 79631, 129902, 150912,
    907, 128581, 112415, 42884, 72950, 17064, 362182, 319527, 132656, 233812, 112868, 45757,
    64783, 112330, 54016, 64945, 105295, 13432, 312865, 97355, 46151, 117365, 190333, 169681,
    359980, 166325, 29854, 299487, 243297, 123658, 67502, 54641, 229567, 126019, 36580, 209259,
    201332, 151924, 295068, 15686, 36701, 162364, 36738, 85198, 63771, 47059, 15940, 56149,
    206092, 123884, 105801, 97133, 67577, 4928, 54707, 262255, 144499, 388273, 74211, 218783,
    19157, 313359, 428559, 300935, 98759, 295963, 87272, 373891, 297295, 417310, 279460, 318786,
    399257, 314378, 371834, 62835, 278980, 233005, 425607, 345965, 233307, 372156]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, 1, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [48461, 63056, 78921, 300210, 63085, 27266, 94045, 129149, 63165, 52610, 157807, 38809, 69903,
    100668, 94099, 249, 10756, 103045, 64479, 64144, 115521, 94274, 79045, 49308, 38951, 53642,
    34999, 205671, 280292, 288041, 205626, 103111, 27192, 68244, 62107, 12040, 11790, 365063,
    39340, 11617, 50526, 66478, 11689, 64798, 300353, 272162, 49950, 150912, 189555, 161350,
    139949, 163559, 304511, 15682, 233812, 262255, 400642, 354837, 261043, 68506, 271406, 235146,
    79746, 351038, 130120, 355283, 42884, 359980, 14908, 107349, 39775, 322009, 29854, 14313,
    117776, 63379, 105678, 36580, 108077, 56033, 36703, 85171, 85198, 117137, 63771, 177467,
    322240, 4928, 69248, 249754, 144499, 152994, 82799, 259618, 313151, 74230, 6029, 426772,
    323065, 145367, 191250, 235034, 327634, 373891, 323219, 389895, 133934, 354794, 215575,
    155727, 279456, 340477, 425607, 359558, 354928, 169144]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 3, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [74, 63070, 266321, 38845, 26911, 63165, 78921, 94041, 129149, 249, 103045, 64479, 52610, 10756,
    108734, 61554, 34667, 129710, 79045, 42956, 64517, 38925, 290026, 189555, 286069, 179218,
    61625, 334908, 161350, 11617, 282444, 66478, 70892, 64798, 43683, 12040, 66789, 125661,
    235146, 128581, 109743, 142818, 299112, 129888, 228052, 907, 242275, 79746, 351038, 209433,
    112415, 239619, 42884, 161903, 359708, 39775, 101432, 14313, 63379, 102192, 362182, 233812,
    69248, 64783, 28073, 68506, 105295, 117365, 130120, 200842, 190333, 114942, 270873, 167027,
    169681, 2145, 359980, 109530, 243796, 243297, 111651, 117776, 218032, 151752, 17064, 36580,
    280417, 151924, 108459, 56033, 15682, 162364, 85171, 117137, 63771, 47059, 177467, 206092,
    123884, 105801, 67577, 262255, 144499, 141037, 3655, 74211, 112868, 74230, 218783, 300931,
    323219, 389895, 133934, 191517, 417310, 297509, 279460, 146636, 134946, 278980, 395998,
    425607, 345965, 61192, 233307, 26308]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, 1, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [26581, 93950, 126914, 26665, 48119, 69647, 195200, 78782, 61554, 63112, 38845, 314906, 34638,
    233548, 266335, 44732, 208154, 34667, 26911, 249, 340031, 94183, 26994, 63594, 48884, 308,
    129664, 208467, 69836, 103045, 64543, 155, 199404, 94245, 178918, 34459, 157885, 150281,
    208502, 45719, 94319, 10232, 205426, 94083, 26884, 44580, 10379, 94441, 94465, 42541, 248600,
    303830, 298940, 637, 43649, 64060, 27334, 195227, 312131, 100878, 338040, 161400, 217481,
    208132, 128617, 217517, 311408, 104123, 42956, 39494, 115584, 160774, 94594, 39462, 289951,
    353841, 139361, 272181, 79918, 211520, 70766, 147235, 142818, 100978, 299078, 196429, 139985,
    11455, 39045, 61625, 299136, 48257, 299957, 64752, 28505, 64884, 70306, 355270, 150526,
    166945, 160717, 128581, 12230, 95405, 286161, 907, 939, 11592, 235467, 272042, 70670, 260867,
    34884, 35438, 125661, 80554, 299112, 95362, 158277, 299129, 80243, 104384, 35397, 129962,
    163826, 30725, 123184, 226557, 281645, 151036, 1467, 158938, 28714, 1752, 28730, 293971,
    189131, 71516, 150844, 205707, 43943, 49928, 1647, 169590, 39557, 303711, 208843, 43967,
    80631, 79646, 129902, 115768, 1800, 260894, 95106, 1377, 95245, 150869, 44090, 205828, 95434,
    45216, 169234, 222036, 205713, 82354, 209560, 272640, 158627, 95907, 228096, 73082, 140360,
    44593, 180384, 13423, 200783, 325690, 211585, 61839, 112415, 299331, 226736, 81072, 198503,
    169860, 195678, 303668, 325011, 42884, 13580, 299206, 82011, 321157, 355302, 375665, 52999,
    272776, 95797, 127536, 293235, 177406, 301808, 83037, 40698, 40718, 14944, 116001, 163559,
    50574, 38383, 243297, 226863, 158758, 190180, 126019, 211110, 294847, 17714, 3646, 5157,
    16308, 49844, 30647, 63709, 317754, 123543, 29379, 190333, 54757, 348732, 193531, 189573,
    253873, 36184, 81118, 229410, 222781, 67117, 84382, 71773, 325035, 189728, 217777, 169681,
    13985, 38273, 128792, 169741, 270754, 351644, 389022, 72048, 299487, 236455, 169806, 181311,
    12522, 130048, 335587, 326512, 244298, 14291, 84404, 290181, 190033, 115049, 351071, 355315,
    212283, 107419, 31217, 248945, 4420, 252886, 288307, 68457, 190167, 140453, 73798, 4508,
    170899, 233916, 5550, 240733, 209278, 267888, 218086, 55982, 36638, 162321, 319529, 56114,
    47059, 103815, 190544, 67577, 161629, 63807, 117927, 17711, 304666, 67333, 16326, 152113,
    74167, 112868, 95263, 105267, 322479, 35473, 272571, 189700, 340043, 266725, 179390, 302518,
    13761, 126059, 250271, 95732, 107993, 50454, 243646, 30864, 166810, 151108, 28886, 218214,
    211808, 221162, 199857, 109530, 208905, 355370, 38366, 48366, 151552, 97640, 372239, 268584,
    211929, 117483, 236783, 242352, 212245, 327364, 14400, 29967, 143904, 163185, 131763, 256079,
    83272, 190096, 72373, 294799, 109868, 111651, 310468, 15318, 73763, 181466, 270412, 181044,
    4692, 280417, 113355, 68740, 137446, 304835, 98069, 30174, 115145, 181087, 236274, 271614,
    259767, 320083, 151977, 152734, 152002, 162364, 62376, 53170, 319415, 259723, 186605, 299580,
    171231, 41222, 293523, 17407, 153459, 327312, 40434, 181715, 63785, 226519, 223451, 206813,
    261450, 123884, 105801, 132656, 267176, 236995, 4961, 109064, 85434, 51213, 116581, 233977,
    31908, 312941, 153050, 44355, 350917, 355344, 45612, 248247, 309255, 165888, 327080, 97239,
    149405, 163965, 29346, 97403, 66413, 123556, 71548, 179317, 35527, 383287, 50469, 71820,
    337860, 43107, 54957, 109003, 140369, 220529, 302328, 299532, 159207, 159227, 143259, 137317,
    288219]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [83587, 132050, 115124, 113269, 151780, 194222, 241148, 55191, 15542, 73893, 218342, 322214,
    144125, 96965, 107541, 98129, 319407, 261751, 181130, 319354, 164371, 374456, 36738, 55313,
    190264, 309057, 330369, 278046, 15940, 30365, 56149, 152943, 206092, 97100, 209385, 148717,
    105821, 127898, 229095, 16271, 201536, 74581, 117350, 199269, 355398, 396690, 348829, 391284,
    141120, 305142, 123938, 392146, 190748, 194415, 406833, 390397, 190817, 355418, 355433,
    139578, 337671, 311275, 331816, 409666, 133325, 218783, 240452, 355507, 355528, 374701,
    355542, 341582, 355562, 423149, 309453, 148102, 148132, 191095, 19303, 285052, 310370, 397842,
    191114, 374735, 300935, 202020, 145478, 86974, 274369, 182321, 145670, 19487, 344587, 191247,
    355600, 424273, 87125, 182453, 269733, 87162, 349038, 350884, 213673, 429976, 349043, 202282,
    227988, 244982, 355642, 332072, 19977, 355656, 355692, 416891, 87370, 219005, 422286, 20127,
    395166, 47340, 57519, 244999, 367533, 425165, 237838, 87535, 189403, 267404, 142558, 118844,
    333926, 171971, 57777, 309714, 259585, 270279, 234275, 351767, 389051, 355791, 403262, 330834,
    429986, 416039, 355834, 352567, 248390, 87961, 280952, 354026, 196905, 74927, 320303, 20991,
    253648, 110761, 381048, 306367, 67853, 355955, 7533, 326544, 306402, 106390, 352864, 347185,
    99241, 300030, 186968, 33359, 324070, 89549, 403421, 89579, 194856, 356243, 385707, 356265,
    418919, 197050, 211318, 67984, 292761, 203465, 8964, 238470, 356377, 334530, 269309, 276301,
    412630, 301176, 374429, 416686, 99667, 195052, 90698, 215773, 232148, 184480, 360125, 264652,
    23731, 356396, 264691, 162767, 351586, 186291, 207702, 343912, 318743, 337295, 37299, 396268,
    246320, 99765, 193080, 91220, 321141, 246349, 121313, 312656, 371907, 378369, 99799, 174454,
    197247, 225538, 229206, 353366, 415224, 297757, 9752, 204332, 339627, 402999, 165529, 378578,
    265105, 156639, 216334, 24600, 356435, 176602, 356457, 278745, 356464, 121817, 246558, 290592,
    24787, 424958, 249328, 299811, 168188, 353435, 91872, 174814, 350720, 121911, 92084, 225865,
    169339, 160248, 66097, 371834, 25385, 60924, 135080, 314635, 366721, 61112, 432359, 239050,
    157127, 107730, 425607, 308375, 345965, 407790, 138493, 335366, 356604, 314716, 139247,
    100298, 378689, 265911, 395935, 146849, 240689, 226154, 61257, 217188, 233307, 93379, 93407,
    122693, 406807, 239304, 227695, 93515, 329502, 378098, 426280, 430078, 281362, 327070, 329938,
    239510, 389093, 241941, 326421, 325002, 378733, 396383]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43, 102994, 37509, 37543, 48806, 9985, 38773, 34505, 34401, 26654, 34329, 26792, 79093, 100734,
    27072, 124440, 37603, 49283, 27236, 303690, 34620, 547, 103063, 10091, 10280, 293781, 64501,
    49255, 45181, 69875, 310417, 128537, 94135, 37586, 285984, 157786, 49277, 266450, 27506,
    79112, 260733, 199436, 94327, 10915, 39233, 27929, 100740, 70184, 104284, 115453, 321384,
    94234, 168392, 37859, 53595, 70892, 79195, 10563, 49650, 64945, 43595, 53636, 53653, 79251,
    186577, 53976, 150817, 403191, 94897, 64783, 161411, 39413, 80058, 108829, 70589, 35022,
    12187, 35043, 1181, 290026, 293038, 123244, 11039, 80427, 198324, 69737, 39506, 268255, 39852,
    320577, 71091, 39536, 193461, 70980, 103389, 158924, 28592, 220117, 54154, 312186, 13248,
    95468, 104739, 217729, 115747, 72783, 40537, 158082, 195344, 101068, 52883, 68535, 293893,
    112330, 104618, 42870, 272170, 39649, 39879, 117365, 81022, 206267, 266901, 71119, 45313,
    43035, 104879, 311542, 266967, 107339, 243986, 2113, 206487, 72950, 253973, 201213, 312848,
    54557, 303177, 205991, 222283, 105033, 179522, 179543, 181003, 105109, 132153, 331675, 179610,
    229630, 281073, 305007, 212141, 3590, 17693, 201528, 108108, 282711, 262294, 98407, 12209,
    299071, 163823, 29279, 70541, 48899, 115818, 70731, 28410, 1786, 28261, 101624, 260855, 44104,
    205886, 235415, 218190, 46151, 239754, 142214, 196497, 193549, 46799, 97433, 29522, 158316,
    252771, 161852, 193673, 299354, 29543, 123580, 346714, 12903, 126077, 2739, 292399, 178937,
    2145, 222862, 255647, 292893, 211870, 158577, 29785, 301793, 13265, 142262, 136498, 211906,
    250322, 140297, 229115, 72219, 36431, 127828, 272900, 170760, 278050, 236756, 158729, 167147,
    95600, 294528, 127576, 83172, 167162, 365422, 270207, 316710, 344126, 305030, 351947, 381012,
    105600, 291673, 126268, 46491, 150107, 4618, 31451, 190199, 161987, 200555, 83680, 3406,
    46994, 327225, 14565, 271637, 261737, 144277, 294983, 143640, 55510, 144499, 206160, 105232,
    74102, 322700, 218740, 106015, 425419, 431469, 274325, 365728, 197882, 295676, 142489, 348971,
    317978, 19444, 270656, 114136, 365815, 332163, 274792, 186622, 187852, 362782, 371648, 379924,
    191594, 191621, 235823, 263677, 420049, 395204, 89304, 231736, 431041, 75782, 296887, 22567,
    356227, 357631, 184266, 413896, 76740, 334077, 297295, 336610, 366324, 361809, 379799, 430875,
    280199, 265002, 374076, 234584, 314378, 383233, 91778, 45069, 285223, 24905, 277002, 302110,
    400055, 400847, 319945, 409734, 350249, 240956, 254638, 142672, 141972, 124338, 141985,
    429947]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 69606, 108707, 157737, 63085, 301759, 69903, 124464, 26925, 78843, 63162, 142076, 272305,
    27730, 311042, 26752, 68477, 61777, 11794, 101104, 28025, 103100, 136331, 1346, 61749, 112496,
    70919, 11689, 79718, 125664, 189492, 39340, 136925, 150245, 222487, 267649, 27937, 46254,
    49613, 49644, 36040, 53809, 116045, 28868, 13083, 311519, 294479, 198563, 180676, 43220,
    130917, 16940, 167515, 97133, 143650, 5116, 6121, 296031, 114334, 203442, 37201, 197128,
    160340, 372156]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [69606, 108707, 69618, 34490, 69903, 44554, 217471, 124464, 298999, 64155, 48822, 78843, 34655,
    26925, 27138, 220100, 27730, 26752, 63162, 42523, 293904, 49644, 142076, 68477, 1346, 64010,
    27788, 222487, 226477, 136331, 61749, 112496, 68497, 40549, 36040, 37904, 301777, 11794,
    101104, 236082, 53809, 136925, 27263, 27937, 261048, 70513, 49613, 53806, 285652, 242274,
    2413, 170664, 12680, 179356, 13645, 159070, 13083, 50496, 294479, 166325, 66520, 299498,
    389139, 102056, 326682, 180676, 43220, 16940, 244106, 65777, 270457, 322997, 6121, 407054,
    230769, 323340, 114334, 419572, 23416, 203442, 197128, 314367]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 157737, 74, 94427, 300220, 93954, 235259, 266352, 10172, 272305, 311042, 163352, 27730,
    78843, 357738, 61791, 163696, 27263, 112496, 80260, 10417, 49644, 95547, 209433, 167068,
    129179, 136925, 112891, 68477, 267649, 1592, 46254, 35123, 36040, 11532, 150495, 148720,
    239613, 236479, 261100, 320633, 28868, 46169, 13059, 166325, 136573, 66520, 337886, 16940,
    241366, 244104, 167515, 17112, 168661, 151924, 267126, 3470, 315050, 85110, 187515, 266833,
    109973, 36842, 295072, 309436, 6121, 133437, 313360, 251297, 114334, 352952, 358571, 203442,
    216130, 225566, 399257, 121587, 142585, 62835, 160340]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69606, 108707, 69618, 74, 52544, 44554, 94127, 93954, 217471, 26752, 266352, 298999, 129715,
    64155, 27730, 136361, 34655, 27263, 42523, 311042, 293904, 269872, 142076, 35123, 95547,
    36040, 37904, 301777, 285652, 243775, 61749, 80590, 261048, 115829, 12057, 221061, 242274,
    169909, 320633, 196174, 159062, 13059, 294479, 166325, 217954, 163374, 66520, 299498, 73187,
    389139, 261996, 102056, 335616, 244106, 123446, 41294, 5908, 341501, 407054, 230769, 87949,
    23416, 203442, 333002, 314367, 62835]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 69606, 102994, 52544, 69618, 108707, 74, 160675, 38773, 26689, 217471, 66776, 34505, 79101,
    94127, 26654, 10097, 64501, 310417, 49283, 44554, 37644, 27105, 34620, 412, 61579, 69875,
    70184, 285984, 293781, 205395, 142076, 311042, 248829, 78866, 106984, 94135, 37586, 42523,
    269872, 157908, 94234, 53636, 127376, 37766, 26752, 10563, 43595, 100740, 299007, 128537,
    64010, 136361, 44563, 39536, 301777, 34655, 53976, 150817, 35123, 242274, 64783, 35053, 71091,
    43923, 80427, 11505, 71014, 42870, 103389, 158924, 108829, 69737, 70589, 53965, 229068, 11039,
    11696, 70980, 40549, 53902, 39649, 39413, 72914, 31360, 16241, 313151, 35022, 61749, 12187,
    48598, 101208, 123244, 79631, 293893, 95547, 36040, 198324, 199552, 70229, 304124, 206266,
    43035, 179356, 187082, 266967, 13927, 312186, 294479, 201213, 261250, 303177, 123703, 190402,
    125932, 72658, 17693, 40512, 54743, 282711, 262294, 95321, 72783, 299071, 158082, 261048,
    68497, 150849, 68535, 150979, 163889, 1786, 28261, 115829, 105258, 2413, 200829, 205920,
    127029, 292431, 130358, 243626, 12680, 188426, 292295, 299354, 304683, 197629, 169909, 12869,
    123613, 303987, 196174, 50079, 81362, 292893, 166325, 240970, 300612, 253973, 72028, 235486,
    243775, 312848, 54547, 61910, 66520, 101432, 142262, 48543, 222647, 299498, 223634, 272900,
    170760, 163429, 15058, 236811, 83172, 181365, 261996, 344126, 305030, 150107, 158777, 335616,
    244106, 229630, 123446, 294983, 41294, 294415, 206174, 200721, 84197, 295011, 69093, 5908,
    407015, 341501, 295530, 201857, 86685, 407054, 365815, 230769, 43387, 187852, 296240, 87949,
    326455, 75782, 296887, 419572, 299674, 376697, 210263, 203423, 76740, 357061, 334077, 379739,
    423365, 265002, 314367, 68123, 178746, 315628, 302250, 207811, 400055, 60867, 386266, 336979,
    204505, 25534, 372414, 371366, 355204, 254308]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [37543, 48806, 34401, 100734, 27138, 69903, 126932, 115415, 34490, 45181, 124464, 380, 37654,
    79112, 49277, 198486, 205582, 124440, 94327, 79195, 53653, 27929, 161411, 27263, 37859, 95468,
    68477, 49568, 193461, 112330, 403191, 94897, 54154, 84157, 108762, 49644, 53806, 70560, 61730,
    104618, 101624, 95534, 11794, 80058, 53809, 271500, 193673, 13645, 243986, 127779, 13248,
    152246, 167147, 205991, 270207, 222283, 151713, 181003, 159414, 143640, 113505, 117264,
    367117, 74102, 362782, 275186, 89304, 431041, 197128, 390248, 285223]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [100734, 108736, 27164, 27138, 34401, 126932, 34490, 129715, 79338, 115415, 198486, 124464, 380,
    94327, 310731, 161411, 11617, 124440, 53653, 1543, 49568, 128730, 112330, 94897, 96323, 54154,
    96066, 84157, 74102, 37583, 95468, 68477, 100899, 108762, 39530, 320577, 80224, 53806, 101088,
    35248, 61730, 104618, 95534, 272401, 375424, 13645, 321399, 71796, 127779, 113110, 167147,
    68716, 229583, 167171, 51180, 113505, 117264, 194335, 62003, 367117, 263426, 362782, 20767,
    296272, 275186, 89304, 411028, 430625, 24905, 25517]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [37543, 48806, 9985, 34401, 100734, 129715, 45181, 79112, 380, 49277, 205582, 34329, 79195,
    161411, 403191, 11617, 124440, 266352, 53653, 38989, 95534, 94897, 54154, 39775, 290901,
    37583, 95468, 104618, 11794, 261529, 321399, 71796, 243986, 158577, 288281, 13248, 278060,
    152246, 205991, 270207, 351947, 151712, 218032, 181003, 159414, 62003, 74102, 191594, 110691,
    89304, 413896, 333002, 433676, 383233, 429383, 24905, 216496, 409734, 345826]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [108736, 27164, 115400, 45181, 129715, 79338, 79112, 198486, 380, 34329, 115415, 35818, 158267,
    11617, 266352, 1543, 128730, 38989, 260988, 403191, 312833, 272401, 49750, 96323, 109764,
    290901, 72586, 96066, 74102, 37583, 267658, 30700, 28073, 108762, 39530, 80224, 29280, 95534,
    36110, 261315, 168901, 321399, 178116, 71796, 127779, 329647, 84399, 288281, 113110, 351947,
    218032, 229583, 194335, 62003, 367117, 305307, 213346, 350289, 411028, 363124, 336510, 430625,
    433382, 390248, 383233, 429383, 24905, 345826, 25517, 389112]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [63070, 74, 48806, 9985, 34329, 93954, 235259, 64501, 37676, 266352, 103063, 94201, 301759,
    37586, 79101, 34554, 303690, 49283, 547, 27179, 148655, 45181, 199436, 10414, 49277, 293783,
    129715, 260733, 100740, 10466, 161256, 266458, 10332, 157786, 79027, 79112, 10417, 10798,
    189450, 70184, 64544, 260154, 269872, 317025, 39233, 282296, 27632, 104284, 150831, 11039,
    38925, 43741, 168392, 39593, 136361, 79195, 311042, 163882, 44658, 369021, 52715, 319333,
    139025, 123244, 103146, 63721, 11617, 94897, 210869, 70892, 28073, 71091, 42870, 150499,
    310160, 360395, 205582, 101045, 12187, 39377, 43683, 70600, 104594, 95547, 150633, 37904,
    286069, 403191, 220117, 12385, 104739, 217729, 80590, 11696, 80427, 70976, 12057, 285478,
    312822, 167027, 167068, 107372, 54557, 163374, 64783, 52883, 80383, 105258, 79972, 1312,
    49997, 117365, 101136, 242026, 266901, 62201, 266967, 107339, 206487, 226827, 282444, 312850,
    217707, 223320, 14313, 290901, 14475, 181003, 116548, 139166, 131371, 131488, 63515, 123494,
    53976, 163823, 35225, 158082, 195344, 29280, 125788, 115829, 127409, 80964, 209433, 130120,
    268511, 142214, 196497, 261100, 1958, 261529, 194032, 201645, 179439, 178937, 159062, 46169,
    71796, 340062, 198530, 196439, 350467, 39775, 303177, 54566, 101432, 142262, 127828, 73187,
    236756, 73340, 261996, 259394, 205991, 4414, 31280, 381012, 55131, 67054, 44901, 250510,
    83654, 168661, 161987, 362182, 85110, 14565, 271637, 144277, 178152, 83833, 85154, 229871,
    294720, 4948, 305007, 218164, 74102, 189950, 108108, 350928, 98399, 74211, 357499, 62067,
    290026, 70731, 235415, 254465, 205920, 293204, 405457, 81022, 81685, 254674, 322487, 205728,
    110019, 29522, 158316, 193654, 123580, 116232, 233620, 321359, 126077, 151444, 108002, 292399,
    68649, 49682, 13059, 293257, 101818, 166325, 290149, 208930, 130015, 351043, 71422, 299216,
    13265, 66496, 66520, 36356, 201240, 72187, 105383, 171136, 137139, 365422, 270207, 105022,
    351947, 272936, 179543, 151752, 209234, 190199, 167515, 244336, 131070, 151924, 15642, 337412,
    3470, 85101, 221438, 348700, 14604, 4906, 30289, 98203, 17288, 29147, 15890, 17370, 164404,
    351020, 143602, 196642, 226698, 239932, 228409, 55476, 201427, 149354, 137598, 51175, 262255,
    144499, 36842, 320207, 45616, 351130, 369607, 106015, 201917, 241470, 267290, 274325, 313360,
    142489, 67683, 114136, 251297, 356924, 19757, 87238, 359923, 87272, 335990, 254113, 102492,
    393885, 283170, 66657, 103897, 133920, 358182, 227143, 38629, 323393, 47361, 186622, 230873,
    425810, 371648, 87865, 379924, 191594, 87949, 352596, 356982, 263679, 110691, 75469, 381203,
    352800, 323868, 88623, 326746, 346382, 89280, 231736, 264193, 89608, 22567, 22623, 284024,
    413896, 76740, 203436, 334077, 423367, 433676, 110995, 264618, 366324, 361809, 413626, 207609,
    279460, 225422, 370303, 399257, 265002, 204299, 329125, 156729, 43477, 429383, 299842, 24905,
    381608, 277002, 426253, 165625, 419362, 62835, 409734, 308288, 278980, 233078, 317514, 333467,
    93066, 333502, 382589, 419170, 426359, 205069, 26170, 373488, 387124, 404866, 421906, 395553,
    169163]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [43, 48100, 102994, 37509, 26610, 37543, 34497, 38773, 10091, 26792, 94427, 27072, 34401, 49255,
    10915, 100734, 27929, 27730, 37603, 53636, 53595, 150495, 43595, 69875, 39413, 320577, 61791,
    841, 163352, 95468, 70589, 34857, 112547, 48899, 104618, 12042, 39879, 269959, 129179, 13248,
    187515, 267649, 35416, 136413, 115818, 80432, 158924, 28592, 64945, 180506, 97355, 96183,
    46151, 261085, 2113, 2145, 161903, 151364, 335530, 48543, 222647, 124973, 316710, 65516,
    50988, 200425, 17064, 212583, 201332, 63439, 31521, 200555, 315050, 261737, 241076, 266833,
    5027, 337387, 201528, 6121, 110482, 313359, 295676, 317976, 270656, 20337, 297295, 358774,
    379799, 216130, 121587, 314378, 138297, 157018, 271946, 160340, 240956, 429947, 390494,
    247068]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69606, 43, 102994, 69618, 37543, 52544, 66776, 26792, 10091, 38773, 26654, 34497, 100734,
    310417, 34620, 27506, 299007, 34401, 61579, 69875, 42523, 380, 357142, 321384, 35123, 12042,
    43595, 53653, 260988, 53595, 48598, 49650, 1741, 39413, 242274, 142076, 320577, 68535, 28592,
    346714, 187082, 311542, 13248, 201213, 261250, 316710, 50988, 17693, 63255, 48899, 1786,
    205848, 36040, 301777, 80260, 108829, 71119, 312060, 252771, 299354, 304683, 303987, 161903,
    81362, 288281, 261407, 48543, 222647, 299498, 12552, 136498, 36431, 272900, 151649, 167162,
    170317, 344126, 335620, 244106, 168629, 123446, 262294, 341501, 201945, 295632, 419739,
    187852, 323855, 89304, 75782, 296887, 178528, 333002, 347759, 345826, 429947, 390494]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [48100, 26610, 43546, 157770, 52544, 38773, 269589, 124487, 10091, 98, 94427, 63165, 10451,
    37603, 111564, 27008, 64517, 100734, 10908, 27072, 104352, 100881, 210880, 44655, 287984,
    49314, 115853, 61579, 12042, 243534, 150495, 26792, 61791, 158124, 196130, 227849, 48860,
    161350, 163352, 1477, 150894, 95416, 53756, 80432, 301777, 334908, 261085, 142863, 129179,
    102192, 211168, 103489, 35416, 68506, 112547, 48899, 39879, 205884, 221455, 96183, 2413,
    148720, 136532, 288149, 189715, 359980, 228178, 82400, 243796, 185923, 180832, 96699, 158729,
    151677, 339677, 112764, 164533, 15268, 107519, 212583, 162306, 195725, 56033, 315050, 266830,
    187515, 242459, 103800, 218128, 63771, 132487, 65264, 126342, 404903, 206131, 266833, 152987,
    194311, 337387, 63255, 74230, 41318, 48709, 348895, 56845, 429741, 201902, 201945, 344450,
    292623, 389895, 397930, 358774, 216130, 264985, 157018, 160340, 315547, 289923, 363778,
    330317, 429947, 100598]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [48100, 102994, 38754, 160675, 69622, 43546, 52544, 124487, 66942, 100734, 34401, 66776, 248829,
    250110, 104352, 205393, 27072, 64517, 10908, 111564, 94714, 287984, 61579, 100881, 321376,
    357142, 69875, 380, 1741, 243534, 150495, 48860, 80432, 12042, 229039, 161350, 123346, 180636,
    1477, 136413, 158099, 95386, 95416, 293889, 314940, 299173, 69411, 201213, 233704, 124973,
    12552, 266783, 102192, 299999, 131341, 45764, 37583, 163352, 94996, 35980, 43923, 53757,
    103385, 49950, 11082, 301777, 39413, 35459, 303975, 2413, 142863, 325769, 248003, 288281,
    82400, 243796, 339677, 164533, 15268, 140436, 408420, 278026, 162306, 132151, 3406, 3447,
    56033, 266830, 115167, 17235, 178362, 144399, 65264, 126344, 113475, 123902, 248020, 123446,
    337387, 63255, 201902, 201945, 292623, 270656, 383502, 98864, 419739, 397930, 336620, 246237,
    187714, 337305, 324494, 219644, 265204, 351382, 399368, 317268]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 69606, 43546, 69618, 52544, 74, 160675, 38754, 66776, 79101, 26654, 34329, 285984, 45181,
    299007, 111322, 266352, 123099, 10097, 42523, 106984, 69875, 380, 34655, 100740, 61579,
    311042, 42677, 104352, 310417, 79112, 129715, 250110, 100881, 10563, 79295, 70184, 136361,
    205595, 37583, 269872, 103394, 289969, 179232, 44563, 48598, 189555, 293926, 53965, 94996,
    71014, 95534, 52715, 64783, 28073, 301777, 177860, 260988, 150680, 11617, 267658, 101206,
    39530, 95416, 103385, 12042, 1741, 242274, 72658, 299071, 128730, 43923, 1154, 158267, 11505,
    53902, 403191, 142863, 177016, 123613, 255382, 109764, 290901, 322860, 54743, 74102, 63255,
    195245, 35018, 35043, 240976, 39385, 29280, 80383, 163889, 293889, 104594, 115829, 49950,
    95547, 49997, 39413, 35459, 205920, 270778, 12385, 188426, 312060, 272621, 187082, 49682,
    201213, 233704, 312848, 303177, 101432, 211564, 217707, 105367, 17839, 170760, 278060, 196597,
    282461, 261996, 140436, 4528, 159445, 168629, 50202, 149970, 4948, 123446, 294983, 143640,
    294370, 194335, 17685, 223075, 279434, 322681, 3664, 112891, 348719, 61749, 115778, 35225,
    35980, 95218, 151069, 1786, 53757, 205848, 36040, 267686, 221455, 12643, 239612, 271545,
    254674, 101136, 45451, 180572, 335536, 69411, 110019, 292295, 299354, 197629, 12869, 112680,
    268263, 169628, 66443, 266967, 179442, 248003, 72028, 235486, 288281, 54547, 13265, 163374,
    54566, 66520, 261407, 38390, 137042, 36431, 113110, 236811, 83172, 150082, 167162, 162162,
    365422, 144031, 56385, 167490, 351947, 248966, 190402, 218032, 125932, 250382, 30068, 170444,
    197667, 368312, 190199, 200538, 311671, 41294, 62003, 262232, 262294, 426755, 41318, 85906,
    144598, 319562, 320207, 45616, 268798, 365582, 351130, 86181, 362443, 69093, 5908, 305307,
    244637, 341501, 201945, 86780, 365815, 350289, 66659, 419739, 267770, 274758, 172153, 141417,
    47361, 167667, 248340, 426737, 379924, 357187, 348185, 110691, 335005, 323868, 7517, 346382,
    363124, 235844, 376697, 59312, 178528, 391035, 399828, 120276, 430625, 199160, 390248, 216380,
    383233, 400012, 126781, 111115, 429383, 47877, 24905, 121972, 419362, 285377, 126819, 285397,
    428098, 135972, 122787, 372414, 157530, 389112, 373488, 254308, 427019]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [102994, 108707, 63070, 9985, 38773, 217471, 64501, 27226, 161256, 44554, 157908, 49283, 34620,
    547, 34401, 93954, 37586, 26752, 27105, 35818, 53976, 80427, 49277, 293781, 10303, 42870,
    139166, 94234, 142076, 11039, 108829, 94897, 43035, 169909, 261250, 123703, 131371, 313151,
    12187, 261048, 150849, 70980, 63307, 127029, 130358, 266711, 303987, 126077, 48543, 223634,
    12552, 272900, 205991, 244106, 229630, 338217, 378958, 295632, 230769, 187852, 326455, 296887,
    22567, 302250, 336979, 409734, 266086]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [102994, 66873, 108707, 115400, 108736, 38773, 217471, 64501, 27226, 248829, 79338, 412, 49283,
    26752, 44554, 34620, 198486, 37586, 35818, 180289, 10132, 94234, 111849, 27105, 142076, 54057,
    30700, 1543, 11039, 49974, 28587, 261250, 123703, 37644, 10303, 108762, 261048, 150849,
    229068, 11042, 80427, 39649, 312833, 108829, 304124, 36110, 127029, 130358, 169909, 303987,
    49750, 329647, 48543, 223634, 123372, 272900, 195695, 85620, 212295, 31340, 229583, 261470,
    431152, 213346, 230769, 187852, 179976, 433382, 238551, 336979]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [66873, 63070, 9985, 93954, 37586, 49283, 27072, 26752, 161260, 64501, 248829, 66942, 303762,
    35818, 168392, 10414, 198486, 66384, 111564, 11039, 80427, 49974, 11082, 11109, 229039,
    142076, 54061, 28562, 128546, 80899, 49750, 240970, 82417, 262304, 405412, 212295, 67054,
    12187, 261048, 158099, 64921, 42870, 28587, 63190, 266711, 242026, 261504, 104800, 201645,
    253630, 12552, 180832, 152224, 195695, 339677, 112764, 147503, 31395, 139166, 131371, 189950,
    270450, 201917, 103897, 38629, 425810, 415176, 88623, 252223, 156729, 24763, 43477, 204430,
    350249]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [66873, 63070, 108707, 9985, 115400, 108736, 38773, 34490, 27072, 217471, 26752, 248829, 161260,
    79338, 10303, 35818, 198486, 220329, 111564, 71083, 49974, 229039, 130323, 66942, 54061,
    30700, 150631, 11109, 112967, 261248, 212295, 293732, 261048, 150849, 111849, 158099, 28587,
    312833, 36110, 404020, 123372, 180832, 195695, 405412, 112764, 290916, 64206, 197685, 229583,
    270450, 103897, 187852, 191971, 252223, 24763, 91853, 336979]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [195200, 93950, 126914, 48806, 285427, 208152, 235259, 49519, 199436, 124487, 94041, 37586,
    27236, 206, 78921, 208467, 180179, 63165, 64543, 38809, 111811, 78847, 107000, 45204, 129710,
    108734, 69915, 161316, 157860, 157875, 430, 27308, 49283, 104059, 101045, 205595, 26977,
    52610, 94201, 10451, 10332, 69976, 285986, 440, 94479, 10417, 266450, 10466, 94099, 10280,
    126931, 150281, 312797, 179218, 10756, 303794, 27361, 282326, 291007, 94962, 189459, 186886,
    338055, 178760, 10552, 34999, 43741, 79294, 27382, 42693, 189258, 193417, 79019, 266428,
    27885, 10784, 369021, 79144, 103395, 52651, 11920, 180268, 302313, 39345, 125171, 48232,
    136264, 45888, 35203, 158043, 165980, 289956, 289991, 80242, 104134, 235146, 79746, 115584,
    30695, 293889, 42870, 103389, 12040, 289974, 235127, 315681, 11569, 229040, 311408, 266554,
    94638, 48271, 11617, 299959, 205582, 303057, 79195, 27960, 112272, 35229, 95529, 68395, 39377,
    96096, 196130, 53756, 49950, 12057, 64798, 1477, 195344, 158124, 28126, 79972, 260894, 267649,
    44658, 101208, 62107, 49932, 112369, 139025, 163793, 261043, 150894, 163882, 70909, 12226,
    266627, 46254, 205884, 158952, 53968, 95405, 28137, 189555, 272092, 103489, 95386, 205705,
    39649, 70503, 351038, 148751, 12364, 1924, 350421, 96444, 241319, 101818, 166325, 161907,
    71395, 290149, 151458, 261237, 367315, 38390, 201726, 14980, 64752, 12141, 130276, 30749,
    282381, 61839, 28780, 54792, 142900, 194003, 280115, 67154, 40014, 54395, 350432, 2145, 2843,
    50526, 95799, 160911, 14044, 293257, 293505, 2938, 226805, 338096, 65316, 255736, 29799,
    130463, 39775, 54557, 400625, 66496, 66520, 243311, 228096, 206581, 331074, 73157, 269938,
    260170, 205896, 255545, 5321, 312634, 208221, 205922, 54080, 304159, 29454, 288149, 196497,
    285503, 254911, 29532, 82860, 266725, 38228, 67364, 176871, 12926, 28896, 339661, 199840,
    95772, 39981, 151325, 201661, 29657, 351840, 161872, 303149, 14908, 311519, 229477, 170196,
    130015, 226581, 350475, 286874, 101914, 130525, 159169, 237106, 16502, 320689, 340980, 317114,
    320165, 107464, 73439, 179510, 270176, 170350, 55085, 56385, 151752, 137411, 201320, 267195,
    194324, 63490, 3663, 259618, 199989, 67000, 266875, 130120, 256039, 243626, 110019, 271500,
    103596, 304194, 200972, 223173, 123580, 116232, 321359, 151109, 186389, 159070, 16386, 13900,
    161869, 71779, 343375, 97581, 222860, 200205, 198563, 288181, 40110, 82355, 272111, 162098,
    158729, 14351, 176083, 261939, 218280, 44255, 35707, 14436, 229896, 142343, 73342, 151677,
    45342, 83272, 143263, 340921, 110135, 279352, 341134, 196178, 149192, 160989, 250351, 40842,
    317684, 50777, 170074, 116936, 73465, 140390, 65145, 179490, 130796, 212014, 241259, 17999,
    40991, 152487, 144045, 229519, 212555, 74534, 115115, 4414, 248968, 130904, 339841, 161599,
    288223, 105040, 181464, 117060, 170930, 113355, 15567, 250510, 102192, 30174, 209287, 161007,
    46545, 131054, 319488, 401975, 29080, 151903, 164671, 36638, 270602, 338273, 290217, 282255,
    181134, 18090, 405266, 152883, 15920, 293523, 262399, 54695, 166454, 273236, 144375, 206064,
    226698, 65264, 303302, 209708, 237219, 212102, 149354, 248020, 62503, 164797, 117906, 14696,
    131409, 44337, 85561, 55565, 62053, 5173, 201528, 123492, 206861, 327084, 80956, 148720,
    197583, 259378, 293503, 45484, 3942, 343387, 351894, 71487, 180832, 82508, 287894, 130648,
    178141, 212215, 402372, 235021, 327364, 250416, 131724, 116875, 127282, 74383, 162169, 248276,
    143950]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [162181, 338148, 346060, 248234, 262378, 108424, 105503, 317792, 72515, 194194, 286257, 65506,
    137317, 250382, 54641, 15395, 267075, 72614, 84868, 280492, 159414, 268425, 55876, 168661,
    261684, 162306, 166062, 304552, 331713, 85068, 187515, 62376, 333771, 230049, 186605, 143586,
    40404, 325748, 83915, 290100, 290240, 290035, 102287, 131277, 140958, 30365, 36786, 31739,
    144445, 139136, 331711, 144463, 101500, 239932, 50305, 69248, 4948, 141023, 137646, 250607,
    74040, 38559, 74060, 158878, 159565, 82799, 43296, 131427, 282466, 5646, 30593, 179132,
    150117, 337387, 153636, 74230, 254465, 292182, 198182, 250639, 281657, 67113, 299206, 14030,
    12552, 127809, 84406, 168444, 162087, 113117, 16523, 123383, 123754, 185975, 140797, 339688,
    205991, 270207, 130874, 144008, 65199, 153314, 4692, 110234, 218388, 195725, 313023, 315050,
    206719, 29147, 47059, 252920, 177467, 83945, 206131, 201427, 137616, 16148, 73940, 152987,
    244190, 351968, 290268, 423085, 348797, 354641, 85966, 48709, 212882, 181873, 110368, 110387,
    41394, 282779, 352063, 132927, 268736, 190748, 351130, 273951, 18478, 355433, 291402, 171507,
    396748, 367425, 259786, 118302, 282872, 177562, 144862, 282884, 409467, 125319, 352186, 86392,
    198882, 41441, 18665, 148042, 352252, 311275, 409666, 290378, 423996, 271014, 18965, 271682,
    369656, 113962, 255071, 300880, 344450, 213409, 19176, 19234, 137911, 376275, 397842, 374735,
    202099, 348950, 87013, 368429, 19487, 19499, 19512, 381349, 344587, 19581, 202178, 6600,
    270658, 191250, 19677, 396854, 249678, 230606, 271737, 263199, 409490, 188756, 19999, 299605,
    360345, 352393, 124085, 208589, 321180, 202557, 251411, 354823, 389895, 245037, 393885,
    429854, 372709, 124121, 251450, 349072, 333906, 263403, 224195, 6701, 146125, 141388, 332150,
    354446, 352448, 251474, 111457, 148353, 182699, 396889, 352485, 41550, 224224, 249103, 118885,
    207228, 351212, 394615, 195624, 274748, 352501, 191517, 242571, 221770, 352525, 323413,
    305981, 305991, 74658, 20589, 214135, 429863, 263572, 352549, 372753, 214242, 195931, 191594,
    129236, 248386, 214279, 291774, 176261, 432232, 352618, 291094, 346591, 88048, 396970, 57890,
    88094, 352643, 167762, 369816, 191709, 102636, 7088, 349235, 390235, 124151, 301040, 154246,
    389083, 227324, 352732, 352741, 172489, 197994, 127171, 387390, 348413, 338577, 340703,
    323830, 195966, 32771, 360619, 358418, 346653, 286305, 254386, 370891, 352838, 326544, 88623,
    88641, 7583, 306402, 296656, 154971, 214883, 347212, 352908, 415460, 128104, 275787, 328280,
    215022, 59235, 203335, 356210, 303015, 366052, 352956, 245745, 330530, 385707, 264326, 397119,
    59359, 339077, 257279, 247910, 339117, 406628, 385748, 324149, 184008, 198022, 299701, 120465,
    368526, 328486, 306897, 235087, 412185, 420935, 225239, 414375, 110936, 173684, 8397, 351282,
    192582, 414410, 353055, 353066, 353078, 166917, 353097, 90371, 47600, 247475, 385778, 398356,
    184196, 293354, 349487, 264482, 264510, 347494, 90529, 276124, 211316, 192683, 184266, 23445,
    335191, 155796, 45039, 353279, 257448, 59901, 264579, 269305, 421793, 195035, 110995, 364909,
    272067, 270326, 99653, 187576, 23664, 417325, 414893, 232148, 397215, 9292, 177785, 9323,
    106620, 184588, 207702, 60175, 246237, 382292, 91112, 51761, 232285, 330608, 216008, 279456,
    66044, 216016, 184739, 24015, 340290, 47724, 91235, 384129, 409233, 184808, 397251, 227536,
    387500, 60483, 33754, 424466, 375745, 349797, 248155, 356420, 351338, 378769, 259533, 121611,
    347763, 232534, 100011, 419076, 77295, 353400, 347788, 355256, 358907]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1,
  0) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [363399, 219592, 297846, 91778, 91801, 91818, 235366, 265194, 246558, 289713, 353433, 265204,
    290617, 353452, 403710, 227566, 353471, 156809, 302461, 303515, 399368, 299865, 225845,
    146392, 92117, 319891, 351398, 363499, 392510, 371239, 278798, 384759, 129427, 78061, 297988,
    302872, 53321, 42280, 255399, 141539, 403831, 25130, 286784, 398452, 226002, 257895, 425764,
    292052, 216757, 122162, 185187, 219936, 204460, 92570, 375187, 353541, 248531, 400089, 353561,
    419362, 146636, 60939, 207837, 319010, 321613, 277277, 216926, 286156, 433601, 432359, 258174,
    106771, 395998, 425607, 277400, 265750, 233078, 265765, 175200, 25700, 308391, 366863, 351434,
    382862, 315547, 397388, 356600, 359188, 135382, 383178, 138968, 160466, 397408, 291237, 93066,
    122507, 353599, 303556, 217145, 291466, 334868, 397439, 353600, 239252, 350188, 382904,
    233307, 289923, 353616, 204984, 351513, 382995, 279116, 93472, 326637, 327092, 390179, 233342,
    426359, 334882, 49101, 122759, 254611, 233368, 207988, 205197, 353669, 285410, 26365, 205292,
    185640, 266202, 285980, 136153, 142002, 427019, 300067, 396382, 363841, 357437, 337154,
    169144, 353836, 298881, 277801]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1,
  1, 0) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1, 0)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [16, 48100, 114804, 34310, 26602, 69646, 34401, 48461, 9985, 157770, 98, 48163, 78782, 260646,
    63085, 94368, 157786, 129139, 314898, 63056, 63112, 63968, 69686, 38844, 27192, 42578, 310119,
    34787, 34419, 142056, 340031, 94183, 64490, 49248, 293783, 69903, 34459, 94072, 93962, 66372,
    128575, 34638, 64144, 94164, 49308, 64479, 94258, 112163, 109307, 335515, 235424, 199386,
    315599, 180314, 124454, 109255, 104204, 109227, 150869, 271406, 269959, 150499, 100668,
    239558, 10504, 39237, 319333, 210721, 10271, 94146, 69957, 28453, 112131, 49445, 79813,
    312822, 129861, 66970, 322198, 40537, 290026, 150817, 1319, 124623, 376023, 53620, 291510,
    95653, 11416, 301833, 66478, 150728, 163823, 151069, 48899, 1647, 150899, 136609, 39619,
    286161, 64945, 313071, 70767, 97326, 70819, 95263, 43943, 268097, 123256, 272170, 252805,
    255647, 351051, 272641, 163423, 13339, 211888, 161565, 72187, 104739, 38085, 158373, 107071,
    136413, 288041, 61777, 70600, 70731, 80432, 95671, 150633, 49651, 266483, 284686, 355283,
    167027, 12971, 200227, 2886, 72962, 71872, 108025, 288281, 299216, 291349, 73107, 236447,
    167361, 168563, 159269, 46451, 285753, 105583, 63379, 197701, 196233, 273498, 101482, 162029,
    348528, 187137, 294923, 132487, 31768, 209722, 51213, 113537, 50350, 84255, 354837, 3690,
    95326, 12187, 35393, 123180, 100998, 254480, 189304, 266585, 254350, 300353, 1443, 95245,
    64921, 95278, 79539, 127409, 1336, 3751, 80964, 261085, 344221, 54757, 149068, 308900, 101136,
    269633, 266967, 45503, 13059, 228178, 48301, 107349, 35625, 187115, 272827, 81569, 137035,
    73366, 65410, 139444, 142352, 293274, 392834, 170833, 82639, 65470, 116956, 363928, 4380,
    14455, 107519, 65531, 65539, 142368, 113250, 15445, 294615, 115124, 268205, 415009, 198382,
    67054, 108077, 260313, 220430, 166391, 108088, 167255, 305048, 259723, 15898, 281706, 123862,
    85339, 288255, 381652, 35781, 4928, 249754, 382988, 229095, 248071, 153058, 271426, 340682,
    163961, 137883, 56596, 322888, 262664, 237612, 237616, 19353, 67683, 139665, 177640, 360211,
    370755, 355218, 133960, 202699, 224274, 358201, 309683, 395875, 241708, 293365, 396211, 99665,
    426674, 316512, 381251, 321087, 203793, 276509, 289607, 215909, 339366, 276549, 339414,
    410509, 225443, 47742, 121587, 297735, 9810, 355116, 401639, 405453, 361988, 43498, 280240,
    374415, 259947, 355123, 386641, 317244, 60832, 135117, 92811, 420221, 165741, 135402, 265981,
    333527, 343032, 267814, 302925, 227753, 373495, 266266, 421906, 429710, 175664]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [34368, 34497, 27266, 188, 38773, 127346, 260746, 26868, 61552, 205386, 94274, 129760, 43623,
    140003, 37958, 94897, 166778, 300210, 272227, 68244, 124502, 43603, 38887, 272256, 34857,
    68322, 39340, 34694, 64544, 27929, 161525, 196429, 365063, 103111, 277864, 400347, 28361,
    158419, 300290, 11956, 206303, 151182, 196078, 81404, 107372, 31467, 211163, 322829, 125509,
    64783, 35950, 80630, 129926, 115886, 293034, 45380, 80412, 130105, 248878, 80746, 13960,
    220174, 228204, 379773, 294082, 130503, 130068, 198699, 320664, 279662, 40950, 152474, 144059,
    68457, 4664, 170956, 229585, 243172, 85198, 171220, 177448, 273251, 228071, 131533, 200752,
    354974, 350928, 320793, 87079, 263042, 256602, 283221, 59642, 347543, 207545, 195146, 328929,
    340477, 287938, 259541, 142570, 359279]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [34329, 27266, 242098, 64501, 178918, 157807, 38773, 260746, 235415, 285652, 94274, 27632, 939,
    166778, 45181, 79093, 38951, 300210, 11790, 260733, 68244, 103258, 107879, 64544, 27929,
    29279, 11505, 54016, 11853, 68322, 124502, 365063, 39340, 2117, 37603, 34694, 39494, 35416,
    34857, 206303, 101173, 107372, 13265, 294082, 198699, 15682, 211163, 10714, 64783, 293038,
    52883, 125788, 130105, 35487, 206267, 222388, 81404, 379773, 261377, 303177, 142262, 161829,
    340999, 40950, 152474, 73609, 252886, 381012, 105678, 170956, 56033, 111675, 309057, 65759,
    262255, 144499, 237352, 310380, 234156, 87079, 256602, 365885, 354979, 6853, 388386, 114266,
    283221, 59642, 155983, 156109, 340477, 287938, 259541, 333425, 93515, 241941]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [63128, 100632, 34382, 27266, 100732, 61552, 52570, 166778, 26904, 100793, 243499, 140003,
    300210, 107879, 43623, 260746, 11592, 365063, 163073, 94401, 268006, 34694, 10908, 100879,
    27929, 34857, 124502, 217573, 46073, 28361, 115819, 95200, 101173, 266783, 158694, 272990,
    272227, 293876, 28202, 151182, 294082, 211163, 26938, 35950, 63291, 293034, 45380, 61730,
    161525, 150912, 163773, 300290, 70449, 130105, 236425, 248878, 13960, 29697, 116379, 228204,
    116385, 379773, 163403, 351646, 167105, 14218, 340999, 105033, 68457, 64219, 196631, 29057,
    15940, 131533, 340803, 200752, 347863, 234156, 191247, 267358, 213967, 210079, 283221, 396908,
    184294, 269270, 23572, 195146, 339804, 328929, 215951, 401582, 287938, 259541, 289846, 345962,
    61193, 354168, 384488, 359859]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [63951, 63128, 48822, 157793, 61552, 52570, 100732, 260746, 359956, 205393, 285652, 38773,
    34694, 222521, 939, 107879, 260733, 217573, 94401, 268006, 293647, 10908, 277864, 162038,
    11505, 124502, 11592, 158694, 26938, 103258, 64544, 95200, 161400, 109238, 163826, 45380,
    115819, 11853, 28202, 2215, 167105, 243796, 272990, 300519, 111675, 181593, 64783, 48598,
    68506, 63291, 129947, 293038, 270053, 248878, 101173, 201084, 29697, 379773, 261377, 14218,
    268176, 340999, 40950, 105033, 117809, 304536, 309195, 179400, 15940, 337902, 262255, 144499,
    153592, 191247, 139709, 210079, 388386, 114266, 283221, 396908, 397193, 23572, 328929, 215951,
    401582, 257975, 289846, 345962, 61193, 354168, 93520]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [48100, 114804, 43546, 48461, 157770, 98, 9985, 78782, 48163, 63112, 63070, 157786, 10414,
    303682, 260733, 49314, 94072, 94164, 100732, 125498, 107879, 64517, 94183, 27179, 26884,
    293783, 34459, 293647, 93954, 100668, 27008, 161256, 94258, 100960, 310731, 95653, 321376,
    299034, 285652, 107098, 136319, 150869, 162038, 124623, 103258, 186641, 94561, 161473, 1826,
    104594, 112163, 69349, 208167, 10908, 39494, 10504, 39233, 49387, 124940, 95200, 103146,
    319333, 351558, 311042, 259172, 286161, 376023, 68322, 27072, 139361, 150499, 315599, 66478,
    61749, 95330, 290026, 360395, 312822, 53620, 64625, 115886, 80383, 129888, 64898, 205828,
    226557, 105258, 170143, 64544, 64783, 1443, 288043, 48899, 11505, 288059, 348732, 136739,
    13339, 72187, 35393, 44593, 158373, 80354, 61791, 29280, 158099, 1647, 70731, 125788, 150633,
    79539, 12092, 317754, 322479, 209433, 97388, 62164, 42884, 242026, 351051, 291345, 161565,
    12187, 100998, 48598, 11971, 136413, 29279, 95245, 293038, 112545, 80432, 303703, 127409,
    284686, 80964, 211585, 101136, 270873, 269633, 101173, 104690, 71820, 299453, 178048, 255647,
    62267, 223287, 282444, 299216, 38366, 142262, 48543, 161829, 168563, 31182, 290901, 339677,
    348528, 181564, 132487, 181593, 31768, 43943, 70600, 196474, 199800, 294125, 54757, 198503,
    114942, 193531, 189715, 142883, 266967, 294257, 291528, 13059, 48293, 128836, 71422, 304276,
    327300, 49783, 109743, 389022, 73050, 13265, 243796, 303177, 303186, 268176, 124682, 411229,
    168930, 322597, 233734, 110127, 268627, 294548, 233755, 97836, 153211, 243866, 159269, 118040,
    143969, 82625, 337609, 292329, 111651, 107519, 357808, 190199, 84935, 244336, 140889, 233925,
    170080, 320093, 98129, 362182, 85097, 305048, 98235, 15898, 15940, 228288, 293685, 140967,
    153519, 113459, 117886, 186059, 139542, 249754, 51213, 109614, 113539, 102341, 194349, 31977,
    153592, 3690, 35032, 68506, 95263, 123543, 268511, 29379, 35487, 109652, 293204, 66413,
    167068, 313165, 299427, 340054, 311135, 228178, 126081, 143755, 397523, 95943, 73187, 127087,
    299532, 212245, 229691, 356841, 406968, 340999, 139444, 189819, 142352, 96875, 288201, 170833,
    223039, 131957, 40950, 4301, 367364, 83537, 355328, 14455, 105033, 381012, 137388, 55131,
    212574, 241366, 294615, 115124, 200483, 294839, 49189, 63399, 67054, 113372, 108459, 3447,
    56033, 3470, 309195, 271645, 198760, 178152, 190264, 218128, 85171, 326701, 83864, 117137,
    116548, 152904, 123884, 167628, 18133, 131371, 262255, 144499, 5074, 248071, 270836, 137684,
    153058, 67333, 350928, 357499, 113618, 218594, 397801, 362339, 421305, 18402, 236060, 389163,
    397562, 369605, 379776, 334654, 416321, 56592, 230202, 197855, 237352, 218693, 144977, 293320,
    230310, 105957, 355477, 218762, 344391, 369295, 267268, 323037, 317937, 397907, 241470,
    267290, 290410, 287555, 285036, 405534, 237612, 237616, 313360, 244843, 67683, 145745, 293134,
    318017, 118641, 322089, 421081, 87434, 271066, 283170, 313454, 103897, 213948, 133934, 379016,
    207175, 133960, 146230, 227143, 114266, 334778, 433691, 411057, 388234, 326106, 114497,
    203643, 99680, 312680, 276509, 339359, 204028, 204048, 361885, 60354, 349718, 324494, 232415,
    121503, 121565, 276703, 62816, 402999, 271354, 417336, 265107, 347827, 156705, 330651, 134321,
    289734, 412957, 134462, 24905, 92084, 428999, 134563, 384332, 353481, 216691, 278832, 298079,
    325473, 317222, 386641, 124296, 317244, 92495, 238864, 33836, 157018, 315502, 33870, 324742,
    92811, 321616, 333425, 308357, 265799, 135402]
private theorem eq49c0 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, -4) (1, 1, 0)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [395933, 269568, 418551, 351491, 26045, 267814, 324837, 239304, 93515, 228975, 210698, 421906,
    429710, 373509, 373533]
private theorem eq49c450 : m49c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, -4) (1, 1,
  0) c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, -4) (1, 1, 0)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [16, 298906, 69646, 34329, 38773, 64501, 260646, 26792, 178918, 79027, 63085, 129139, 27192,
    42541, 94368, 242098, 69903, 284612, 49308, 64144, 27632, 69686, 34638, 37603, 142056, 104204,
    193360, 239558, 79918, 64490, 45181, 79093, 68244, 136376, 205626, 180314, 139949, 10210,
    28453, 40537, 27823, 235424, 66374, 10271, 340031, 53642, 66970, 27929, 160774, 35416, 66789,
    11790, 64479, 115489, 312131, 37691, 52883, 115768, 39619, 271406, 236447, 322198, 34857,
    150817, 11416, 142192, 299331, 2113, 13249, 301833, 211888, 105360, 14313, 197701, 101482,
    153004, 30647, 70767, 104739, 95326, 150728, 266585, 254350, 300353, 163823, 272162, 261085,
    149068, 355283, 414021, 205713, 308932, 12971, 201084, 272827, 107372, 294082, 54957, 81569,
    137035, 198699, 392834, 363928, 4380, 63379, 280417, 44901, 212583, 108077, 31521, 229808,
    344095, 167255, 309057, 330369, 85339, 381652, 4928, 65759, 113534, 31888, 209722, 74102,
    354837, 271426, 74211, 5982, 428548, 408739, 310380, 360211, 32227, 309554, 295974, 118844,
    354794, 203793, 339308, 47742, 121587, 297735, 43498, 374415, 298038, 289795, 265981, 220062,
    354928, 175664]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 26581, 69647, 160675, 34329, 38773, 74, 34554, 178918, 64501, 103045, 61554, 44732, 79027,
    26911, 34638, 69836, 34667, 205393, 37676, 42541, 27632, 248829, 148655, 266321, 66942,
    340031, 129715, 222521, 79918, 45181, 160774, 279255, 1752, 287984, 27823, 242098, 111564,
    37691, 228052, 109238, 166945, 61579, 28073, 129962, 34857, 43683, 52883, 293875, 95416,
    28714, 239619, 107372, 101432, 236447, 212583, 152585, 229808, 100978, 54061, 95326, 35416,
    163823, 151069, 150831, 115768, 64921, 227849, 11082, 303891, 105295, 261085, 405457, 205713,
    46279, 201579, 167027, 201084, 43107, 226863, 217707, 140360, 14313, 65531, 30068, 63379,
    126019, 280417, 144086, 209278, 304536, 348700, 4906, 190502, 177455, 194311, 85434, 209722,
    218164, 74102, 30647, 74211, 112868, 97239, 206874, 373621, 5982, 133325, 428548, 310380,
    191247, 19695, 352326, 267404, 118844, 323397, 350604, 337295, 47742, 121587, 66766, 146754]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 69646, 63951, 38773, 260646, 48884, 52570, 63085, 64490, 199386, 310119, 48822, 94401,
    66942, 129139, 69903, 66374, 129738, 109227, 64479, 193360, 10271, 49308, 104204, 239558,
    222521, 180314, 359956, 42578, 49248, 193431, 28453, 150728, 70282, 100949, 129771, 210725,
    34638, 205393, 128575, 66970, 115489, 45868, 140034, 147144, 129861, 217573, 69686, 142056,
    322198, 28073, 271406, 109238, 40537, 70819, 211888, 236447, 109255, 54061, 254350, 147228,
    1760, 151069, 129947, 45380, 123256, 115819, 150978, 95015, 39619, 127405, 11853, 287984,
    299329, 149068, 12971, 2211, 108025, 116776, 167361, 158694, 4380, 197701, 101482, 167255,
    85339, 95326, 195833, 64866, 107071, 300353, 163826, 150817, 268097, 136609, 64921, 272170,
    11082, 270053, 261085, 248878, 355283, 13539, 201579, 167027, 54358, 2886, 201084, 71872,
    379773, 163403, 158181, 288281, 109553, 14218, 244028, 81584, 126139, 197641, 241330, 147743,
    65410, 392834, 341014, 65470, 363928, 161568, 85680, 65531, 142399, 46491, 15445, 63379,
    44901, 108077, 260313, 273498, 304536, 229808, 344093, 259723, 187137, 131244, 337902, 123862,
    273595, 381652, 85434, 31888, 50350, 30610, 153617, 357884, 18896, 247376, 19353, 139665,
    360211, 191247, 295974, 139709, 202699, 210079, 354794, 283221, 396908, 323397, 354698,
    381251, 301184, 395642, 289603, 215951, 280240, 225964, 216997, 359653, 165741, 265981, 26369,
    205323, 175664]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [69647, 160675, 298906, 63951, 34329, 52544, 74, 103045, 69836, 42541, 260646, 79027, 66942,
    78960, 48884, 148655, 266321, 52589, 45764, 45820, 69903, 129690, 129715, 236289, 69686,
    359956, 129771, 136433, 1752, 111829, 100740, 286008, 222521, 95416, 287984, 217573, 180314,
    298999, 38892, 142056, 322437, 279255, 412989, 61579, 45868, 39619, 227849, 53913, 299094,
    205393, 28073, 129962, 195833, 43683, 45380, 299078, 64921, 125661, 325769, 158694, 140360,
    14313, 28490, 54061, 107071, 52883, 115819, 11082, 147144, 2371, 239619, 12971, 101432,
    116754, 335587, 217707, 81584, 269686, 405412, 228260, 197701, 229808, 128575, 64866, 163826,
    64884, 129861, 96160, 351577, 405457, 270776, 81724, 13539, 201579, 321435, 167027, 54877,
    201084, 108025, 288281, 116776, 244028, 372239, 96699, 36441, 15075, 102007, 212268, 46924,
    112764, 244309, 304737, 325227, 197641, 244264, 302173, 17951, 74471, 98037, 85680, 30068,
    280417, 304536, 266830, 348700, 244284, 4904, 61976, 319354, 85223, 190502, 47045, 132510,
    15995, 273595, 261882, 85434, 262415, 63253, 74211, 368591, 351113, 309275, 287473, 149442,
    288370, 354661, 408485, 206874, 429741, 133325, 247376, 428548, 191247, 323397, 354682,
    199073, 120393, 89767, 392817, 426674, 276392, 90783, 350604, 339308, 397769, 354115, 351369,
    351382, 354137, 219771, 225964, 219835, 285397, 398209, 424631, 377200]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [267836, 114804, 34310, 26610, 69646, 26602, 48461, 34401, 63128, 100632, 63085, 9985, 48163,
    260646, 63056, 93962, 157793, 52570, 78960, 268006, 125523, 10179, 69903, 64490, 310119,
    27135, 49248, 34694, 69686, 45736, 39084, 136208, 42578, 27008, 45764, 69804, 142056, 26763,
    243499, 34638, 26938, 293647, 38844, 27289, 38819, 107879, 66374, 64479, 260746, 27194, 69941,
    94146, 43708, 80260, 61552, 49308, 331602, 11022, 268043, 109227, 161400, 293999, 94401,
    298940, 39233, 369117, 44655, 79809, 217573, 176829, 10908, 49445, 150817, 136609, 272170,
    252760, 11592, 46073, 199386, 104204, 28453, 260771, 11270, 129861, 351558, 94258, 103258,
    293173, 109487, 10700, 124940, 279295, 291327, 400347, 300238, 12092, 11182, 221987, 300290,
    109238, 1559, 128714, 61777, 129888, 95278, 95671, 53620, 64625, 70767, 66478, 104739, 38085,
    100998, 254350, 64866, 147228, 163826, 129947, 70819, 288043, 293034, 300573, 48899, 268097,
    115819, 161525, 127405, 64945, 28940, 101173, 101807, 2886, 2215, 13339, 266783, 236447,
    65410, 123180, 254480, 189304, 300353, 291510, 63291, 45380, 70600, 95653, 80412, 293876,
    124623, 49651, 261100, 261529, 28789, 194032, 223207, 222627, 116264, 46169, 96337, 167027,
    104690, 54358, 12971, 169722, 200227, 291560, 379773, 163403, 29764, 158181, 167105, 288281,
    14218, 116776, 109764, 268176, 158694, 268584, 95943, 140647, 220531, 254958, 151619, 186711,
    85650, 339673, 130720, 228280, 233755, 304737, 255788, 65531, 73741, 294615, 31467, 67054,
    113372, 250525, 260313, 273498, 166391, 162029, 167255, 187145, 31768, 337902, 12309, 160785,
    266585, 107071, 1615, 290026, 1443, 1647, 27534, 64921, 54016, 79539, 266483, 286161, 270053,
    2371, 130105, 116078, 261085, 344221, 294125, 248878, 299329, 222743, 236479, 13539, 62164,
    189715, 379811, 123302, 176860, 255885, 71185, 303944, 285690, 176018, 261542, 108002, 280461,
    226781, 3981, 13960, 201084, 72962, 200241, 29697, 180829, 71949, 71422, 235549, 291349,
    217707, 151601, 130542, 103459, 143755, 158708, 72263, 217995, 233732, 282458, 228260, 15146,
    73366, 159269, 340999, 96841, 97880, 288201, 143969, 170833, 116956, 363928, 73677, 278194,
    4308, 262115, 355328, 4380, 105033, 290206, 65539, 313095, 46491, 41082, 117809, 16997,
    178339, 196233, 218071, 212757, 36610, 267110, 304536, 132309, 218114, 101482, 152747, 344093,
    305048, 179400, 181564, 15940, 30351, 123862, 17472, 85339, 273595, 423070, 317062, 381677,
    404926, 397801, 288421, 123956, 290307, 181992, 369605, 133034, 357884, 262664, 352220,
    341434, 237616, 67683, 191247, 341619, 396143, 392177, 312429, 154036, 7215, 271170, 67748,
    119532, 251825, 338666, 354224, 283797, 167922, 120532, 324247, 225256, 184094, 192779,
    293365, 76880, 318622, 269270, 23572, 189039, 90783, 257472, 381251, 302083, 276509, 289603,
    339364, 328929, 215951, 401582, 204001, 276549, 339414, 62766, 388188, 410509, 423822, 280240,
    420955, 278832, 386641, 317244, 386136, 25416, 265623, 135279, 289846, 345962, 165741, 25805,
    378698, 61193, 354168, 298589]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 48100, 157786, 98, 157770, 272227, 129139, 277818, 78782, 79032, 26904, 100793, 124454,
    34382, 63968, 140003, 34459, 129739, 94376, 376023, 233571, 235424, 10271, 10504, 97326,
    69957, 112131, 53564, 28361, 43943, 150899, 35393, 35950, 12248, 136413, 151069, 150912,
    70449, 149068, 45503, 313071, 294082, 107224, 113200, 16987, 63379, 196631, 29057, 220430,
    132487, 16010, 19353, 368786, 413572, 195146, 241850, 334555, 343032]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [48100, 43546, 157770, 48822, 157786, 98, 63968, 78901, 285652, 129139, 53564, 42965, 34459,
    260733, 10504, 235424, 129771, 376023, 287984, 205393, 97326, 111829, 10271, 186641, 80354,
    162038, 109743, 243796, 72187, 290901, 189787, 109255, 112131, 35393, 48598, 151069, 43943,
    109985, 64898, 11505, 80432, 321280, 266967, 178048, 236185, 389022, 164545, 113200, 107519,
    63379, 29057, 132487, 132510, 16010, 273710, 362339, 139578, 114484, 195146, 259947, 293717]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [98, 166778, 272227, 78901, 34382, 61599, 129139, 63968, 10050, 94394, 38795, 26904, 79032,
    311066, 100793, 285652, 312118, 277818, 10504, 180322, 129739, 140003, 270735, 97326, 287984,
    150526, 235424, 205393, 42568, 26771, 94376, 139833, 112131, 38962, 64898, 111829, 10271,
    28361, 11505, 150912, 70375, 271557, 272636, 236185, 243796, 294752, 140662, 223353, 290901,
    35719, 383531, 38925, 242121, 35950, 30709, 125634, 124589, 28102, 198147, 109985, 63201,
    70449, 180391, 201552, 376049, 333738, 12726, 178048, 304008, 313071, 4070, 109743, 294082,
    15056, 166834, 355314, 293673, 164545, 229543, 16987, 63379, 243178, 162289, 29057, 220430,
    66611, 151976, 132510, 164731, 16010, 293292, 139572, 230873, 374834, 405960, 196947, 237864,
    282222, 203952, 241850, 52078, 343032]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [43546, 111295, 38764, 48822, 166778, 10050, 94394, 78901, 26771, 26904, 94319, 61579, 53564,
    311066, 127365, 129739, 205393, 38795, 247, 112131, 287984, 129771, 27355, 186641, 80354,
    136433, 162038, 111829, 242334, 272636, 236185, 109743, 243796, 290901, 38925, 38892, 103285,
    45216, 11682, 48598, 28334, 38962, 43943, 109985, 11505, 11082, 333738, 12726, 212145, 205942,
    313165, 54877, 178048, 4101, 389022, 44310, 383531, 113200, 107519, 140435, 29057, 140471,
    229791, 47045, 51100, 293292, 381506, 362339, 139572, 390806, 127145, 374834, 275080, 324213,
    174145, 184732, 134582, 308104]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [267836, 48100, 43546, 69646, 48461, 38764, 9985, 63056, 260646, 48163, 52570, 26763, 48884,
    310119, 48822, 78960, 268006, 199386, 205393, 26884, 107879, 42578, 94401, 26938, 38925,
    64517, 43708, 78901, 34459, 61579, 93962, 69686, 69804, 286008, 142056, 298999, 293647,
    157892, 111308, 79510, 277855, 27072, 45820, 95653, 53913, 79665, 287961, 94850, 10908,
    322198, 27754, 45764, 129738, 186641, 369117, 79809, 359956, 247, 208167, 331041, 109238,
    217573, 49248, 103258, 260771, 10504, 136433, 412989, 140034, 112163, 111829, 38892, 193431,
    45216, 71075, 287984, 64707, 272367, 129771, 268097, 136609, 115819, 95015, 28007, 28073,
    80383, 162038, 1826, 105258, 49588, 127409, 177920, 128714, 147228, 163826, 288043, 12092,
    139361, 360395, 79704, 300353, 70819, 293038, 64921, 180314, 209433, 201579, 151500, 109553,
    14222, 243796, 268176, 130542, 54061, 64866, 80354, 63686, 112545, 45380, 129888, 1689, 39619,
    127405, 351558, 351078, 261100, 62164, 148768, 325769, 12971, 294257, 101407, 152149, 158181,
    81516, 271409, 82491, 158694, 72187, 269686, 209227, 290901, 228260, 164369, 123180, 107071,
    11971, 136413, 1443, 63291, 129947, 11505, 211607, 299329, 271545, 13539, 54215, 101173,
    321284, 104690, 54877, 375665, 178048, 50496, 95830, 304253, 4101, 160912, 46383, 223287,
    109743, 288281, 159136, 151539, 290163, 13323, 226856, 217707, 167361, 244028, 81584, 200383,
    151603, 95943, 371614, 254958, 186711, 268351, 282458, 150082, 15175, 304737, 241330, 147743,
    118040, 189819, 97899, 293274, 341014, 236833, 116956, 162261, 300519, 131970, 113200, 85684,
    4380, 73741, 179545, 15445, 280516, 140471, 235557, 229791, 187137, 132408, 278046, 47045,
    152920, 132580, 85302, 294707, 337902, 123858, 17472, 273595, 195833, 1559, 48598, 290026,
    28102, 64884, 11082, 49651, 138743, 2371, 294125, 196492, 114942, 222743, 193551, 321435,
    212145, 205942, 167027, 71796, 54358, 313165, 261359, 14876, 101807, 29697, 13125, 54447,
    379773, 35625, 272636, 351051, 243661, 389022, 235549, 350454, 103748, 268584, 36443, 140369,
    170229, 137101, 151619, 299532, 15075, 110127, 97712, 102007, 212268, 46924, 405412, 83262,
    164533, 212507, 97836, 258517, 126139, 244264, 159269, 46451, 340999, 96841, 190120, 73501,
    288201, 222986, 165881, 65470, 153264, 98037, 337609, 355328, 113228, 255788, 105033, 288307,
    300536, 294615, 49189, 84937, 113372, 131018, 108077, 273498, 212757, 267110, 98129, 3470,
    309195, 229808, 56064, 344093, 271645, 4904, 56085, 61976, 30321, 131244, 381383, 15940,
    228288, 18100, 15995, 380273, 147537, 117237, 139542, 149442, 381545, 374654, 290944, 288413,
    362339, 422936, 288421, 123964, 194415, 410932, 290307, 132994, 181992, 369605, 86181, 354197,
    416321, 127145, 262681, 352220, 223816, 197870, 230310, 380342, 320491, 309371, 241470,
    247376, 428548, 405534, 139665, 432763, 360211, 191247, 394958, 390573, 145745, 118611,
    213773, 209940, 57412, 213781, 89767, 324213, 324247, 243013, 120590, 128238, 120696, 23019,
    76472, 420109, 286423, 90429, 343327, 99555, 326169, 264462, 363355, 174145, 90783, 250040,
    381251, 264674, 433528, 269321, 395642, 276509, 339359, 215951, 336748, 165416, 337305,
    184734, 312658, 47751, 165484, 156705, 433700, 354115, 299850, 290624, 418514, 235887, 286138,
    92396, 124296, 285352, 353500, 33836, 271946, 92629, 324742, 126819, 377068, 216997, 333425,
    289827, 289846, 337344, 354322, 61193, 384478, 52445, 354168, 61269, 405658, 359292]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [26610, 114804, 63112, 157793, 308, 34694, 64479, 94146, 27194, 260746, 66942, 94258, 100857,
    34638, 136208, 11022, 45736, 303682, 260733, 379755, 27135, 49314, 49308, 109227, 27008,
    66374, 129167, 11270, 376023, 39084, 104204, 28453, 39233, 64114, 293999, 129861, 322437,
    160785, 29280, 124940, 46073, 13339, 64544, 53620, 66478, 64783, 272170, 286161, 112619,
    242026, 379811, 240751, 167105, 280091, 236447, 147760, 14455, 107519, 101482, 348528, 167255,
    31751, 85339, 12309, 100998, 254350, 1615, 199758, 48899, 64898, 226557, 80432, 124623,
    284686, 243313, 270053, 236425, 261085, 29379, 248878, 270776, 64134, 12726, 269633, 189715,
    226781, 266967, 200227, 71872, 5330, 180829, 163403, 71949, 163163, 29764, 291349, 158708,
    72259, 411229, 85650, 15146, 356841, 262013, 131937, 40950, 41082, 117809, 73892, 250525,
    260313, 41166, 132305, 164677, 305048, 181564, 116548, 31768, 35781, 82758, 357445, 397801,
    357884, 293320, 341434, 431469, 417458, 290410, 287555, 237616, 67683, 293134, 184094, 302083,
    289603, 399405, 280240, 386641, 146466, 317244, 342803, 25416, 265799, 25805, 239206, 26045]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [69622, 298906, 160675, 114804, 52544, 69836, 48119, 266321, 308, 129715, 74, 63112, 27008, 295,
    66942, 534, 100740, 321376, 312152, 45868, 49387, 260733, 247941, 284639, 161473, 53583,
    95416, 79572, 49314, 28453, 322437, 66478, 272181, 268469, 205828, 303711, 169538, 293999,
    64972, 14313, 53620, 64625, 64783, 299078, 104594, 80432, 286161, 147434, 64114, 247956,
    150499, 240751, 261302, 291349, 261593, 411229, 266830, 348528, 244284, 153519, 64544, 61749,
    160785, 158099, 64898, 226557, 125788, 284686, 81669, 35487, 270776, 81724, 193531, 269633,
    242026, 239787, 208930, 101432, 125237, 303186, 335591, 372239, 262335, 244309, 15166, 262015,
    40950, 326651, 209278, 55224, 271600, 36610, 305048, 85223, 181564, 116548, 31768, 149331,
    187830, 186059, 137789, 133325, 287555, 67683, 421081, 412957, 276981, 368125, 219835, 228904,
    424631, 377200, 26045, 267594, 271987, 208433, 205121]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [26610, 26602, 34310, 114804, 63128, 104074, 52544, 38844, 266345, 10050, 295, 38819, 94146,
    43848, 34638, 69941, 100857, 11022, 26771, 534, 45736, 109227, 27008, 27135, 260746, 34694,
    129167, 64479, 27289, 49308, 11272, 49314, 34780, 565, 104204, 28453, 94768, 53620, 39084,
    243499, 53564, 66478, 104739, 199758, 169538, 11178, 293999, 46073, 320097, 94266, 272170,
    54016, 39857, 124940, 236185, 130502, 261593, 44310, 36610, 64625, 160785, 100998, 11682,
    1647, 268469, 124623, 147434, 150933, 270053, 260088, 95708, 248878, 333738, 270776, 65290,
    12726, 189715, 379811, 226781, 266967, 200227, 242334, 180829, 163403, 71949, 303186, 291349,
    158708, 72259, 85658, 97812, 55806, 222970, 326651, 130846, 383531, 117809, 31467, 55224,
    250525, 162029, 164677, 348528, 305048, 179400, 31768, 35781, 55476, 423070, 381677, 397801,
    139572, 341434, 344346, 237616, 67683, 184094, 269328, 165384, 289603, 328929, 280240, 146466,
    219835, 342803, 359518, 239077, 265799, 265981, 267594]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [26581, 69622, 52544, 43848, 266321, 69836, 308, 27135, 10050, 26771, 74, 129715, 64479, 34780,
    48119, 534, 295, 312152, 39084, 109227, 260733, 247941, 11272, 79918, 136361, 243499, 175749,
    272181, 27289, 322437, 53583, 64064, 199758, 66942, 136377, 94768, 161473, 261021, 39857,
    169538, 61877, 180829, 64625, 124941, 247956, 64972, 327241, 55670, 71949, 261593, 411229,
    84467, 31467, 320097, 266830, 82758, 70877, 158099, 64898, 268469, 299078, 293876, 226557,
    272170, 53894, 303711, 1336, 3751, 243313, 81669, 149132, 270776, 242026, 226781, 239787,
    242334, 4070, 208930, 164156, 236185, 101432, 272872, 125237, 303186, 12522, 261302, 14313,
    372239, 262335, 282521, 137139, 15166, 117809, 62326, 151869, 5560, 3288, 209278, 55228,
    250525, 271600, 36610, 84993, 244284, 14605, 305048, 55484, 149331, 218633, 139572, 133325,
    171719, 309581, 422125, 155378, 60156, 289603, 329043, 236268, 121897, 276981, 265631, 135279,
    239077, 64347, 267594, 271987]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [48100, 298906, 43546, 63070, 48119, 52544, 74, 160675, 208495, 27072, 266321, 208152, 69836,
    180179, 66942, 63165, 308, 27095, 94201, 34554, 26884, 340027, 45181, 63594, 10414, 64517,
    38925, 100740, 161260, 260733, 10466, 10432, 42677, 129715, 430, 150281, 61579, 111564,
    286008, 193351, 107098, 298999, 64544, 248829, 94498, 199513, 10908, 338055, 103223, 220329,
    10504, 129448, 104366, 115584, 38892, 301777, 52715, 317561, 109358, 243505, 43771, 412989,
    286069, 287984, 284639, 242137, 139985, 303718, 54061, 28073, 95416, 1689, 229039, 177860,
    125661, 48257, 11617, 128581, 35225, 158283, 64921, 226557, 299957, 70766, 12226, 136413,
    163826, 299078, 163889, 303711, 12042, 272181, 95202, 247956, 195814, 100978, 150631, 11569,
    79572, 61749, 39385, 1477, 1760, 293889, 151036, 28126, 12201, 35032, 80631, 29279, 267674,
    103385, 11082, 12092, 945, 360395, 168477, 11505, 49950, 12057, 127409, 53913, 48598, 43683,
    64884, 205705, 290026, 158099, 80383, 129888, 142969, 103748, 104594, 105295, 180384, 1857,
    260088, 12631, 205920, 97388, 242026, 321284, 71796, 311135, 301808, 152149, 272640, 67187,
    267027, 96556, 29824, 66496, 243796, 268176, 14313, 105322, 97375, 112415, 405457, 255865,
    80672, 266711, 116671, 82836, 270873, 42884, 325769, 211542, 199840, 239787, 2236, 200241,
    400356, 233658, 82245, 208930, 351051, 282444, 288281, 109553, 233704, 39775, 13265, 38366,
    101432, 206562, 236636, 303186, 13323, 44856, 101914, 217707, 160952, 72187, 282377, 369339,
    80964, 61839, 198654, 270776, 12680, 123290, 348732, 136547, 335544, 205728, 220485, 101173,
    167027, 299206, 322346, 127536, 290151, 54455, 243661, 36356, 348611, 72104, 180832, 131578,
    143174, 239669, 137101, 83088, 171136, 327364, 110127, 180883, 405412, 180926, 327214, 137446,
    30149, 102192, 108459, 3447, 98129, 162321, 229777, 362182, 15677, 351090, 273524, 181519,
    244284, 62376, 123786, 209357, 228288, 143602, 229871, 206064, 83996, 47108, 132603, 65264,
    228409, 149331, 187830, 186059, 261882, 171124, 262232, 38559, 30634, 63255, 350484, 5196,
    36854, 5227, 221455, 2413, 81022, 45451, 313165, 193607, 222860, 14034, 72075, 273006, 372239,
    195404, 40771, 262335, 103773, 168930, 15053, 127087, 190033, 117584, 284840, 196597, 85620,
    290901, 167162, 339677, 83241, 164533, 244309, 15175, 304737, 196178, 406968, 16693, 162220,
    83490, 170350, 98037, 162261, 337609, 212075, 268368, 56385, 111651, 85680, 273131, 248966,
    137380, 117806, 218032, 180711, 16976, 15468, 335620, 211110, 194222, 190199, 49189, 55191,
    67054, 15542, 280417, 50202, 17078, 84937, 268437, 280516, 186933, 162306, 29072, 65632,
    132217, 152710, 266830, 309195, 144246, 261751, 17272, 305048, 18090, 48664, 131244, 36781,
    185886, 15940, 164404, 153459, 132510, 132524, 273236, 15995, 117192, 132580, 113459, 337902,
    140524, 55476, 123884, 139542, 67577, 248020, 143640, 102324, 85434, 131371, 14674, 138863,
    223075, 338217, 3655, 108108, 74211, 124808, 322700, 348719, 36057, 54196, 44189, 268584,
    278060, 167134, 31182, 221388, 290070, 73346, 112764, 97836, 258517, 16707, 139444, 189819,
    44276, 237130, 347842, 250669, 127335, 97954, 50861, 152434, 165999, 40295, 18012, 4301,
    97988, 137267, 73682, 262105, 73748, 31395, 132035, 300536, 261418, 267075, 200471, 151924,
    132408, 17407, 149970, 123902, 18133, 115180, 5173, 152069, 189950, 112868, 230070, 305089,
    118177, 309275, 348793, 288392, 310557, 290952, 320207, 45616, 416308, 137789, 262527, 348860,
    371968]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [132927, 422936, 194415, 348895, 418694, 262775, 334985, 357930, 86516, 56845, 429741, 288580,
    133325, 431469, 395684, 234053, 268953, 249035, 267268, 369656, 413058, 209788, 255071,
    209792, 213400, 397907, 425780, 201945, 86780, 64264, 189388, 19286, 416338, 182295, 142489,
    244843, 202099, 348950, 268999, 67683, 348975, 47253, 251285, 241489, 19512, 19541, 195554,
    6575, 349020, 191247, 270656, 271704, 202231, 270495, 19677, 287848, 398290, 218949, 19730,
    19757, 390573, 244927, 359927, 400205, 303372, 57402, 322089, 57439, 355667, 401125, 335990,
    150012, 242035, 323219, 332119, 202601, 425165, 251409, 354823, 87474, 349071, 103897, 148841,
    349103, 208344, 202674, 191426, 214061, 57753, 390445, 274744, 172101, 299638, 227143, 32545,
    32571, 397930, 219363, 349334, 155147, 306873, 257284, 22726, 398057, 404510, 225239, 349375,
    387869, 89984, 8397, 8418, 349408, 161691, 215397, 243028, 22979, 259465, 76439, 23019,
    109134, 355199, 372056, 358608, 303416, 380793, 120818, 347471, 99555, 76676, 303024, 90503,
    293354, 349487, 307105, 234447, 272067, 44508, 426674, 312680, 60056, 347643, 102818, 349531,
    177785, 349545, 349587, 349609, 264684, 328822, 234485, 207609, 259503, 349623, 264783,
    349660, 197378, 60175, 349667, 246209, 246237, 187714, 232247, 248794, 337305, 396241, 330628,
    400280, 346428, 225481, 349718, 187971, 349756, 422225, 321826, 394427, 207795, 324494,
    179848, 356416, 349814, 156546, 33788, 267571, 184891, 372080, 276799, 60679, 349852, 402999,
    349868, 347788, 271354, 363399, 417336, 265137, 174724, 221846, 390256, 128374, 307934,
    257748, 126781, 77682, 51888, 276886, 265204, 429383, 382817, 77780, 134462, 265286, 265300,
    297978, 92086, 92097, 342669, 291440, 404673, 258975, 53321, 227590, 78142, 287664, 278850,
    425764, 350051, 422802, 52123, 25301, 141602, 398160, 248529, 400093, 353561, 419362, 146636,
    204520, 335358, 138320, 319010, 430663, 25577, 259053, 424173, 428964, 210555, 138350, 216988,
    25679, 185407, 185435, 141718, 321638, 265786, 351438, 380958, 146754, 176714, 269521, 162957,
    351613, 135552, 319181, 326986, 204723, 204783, 42467, 280285, 384478, 325570, 141810, 350188,
    267594, 210576, 26103, 271987, 141847, 290795, 26138, 210612, 303629, 207988, 350249, 266084,
    350265, 205157, 266123, 127224, 372414, 359324, 235006, 205231, 53369, 284545, 415649, 123006,
    427019]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [38754, 34329, 69647, 93954, 235259, 63112, 34459, 42623, 125476, 205393, 44563, 129664, 124487,
    266352, 208467, 94183, 42541, 48884, 37586, 103045, 125498, 26847, 199436, 64455, 26911,
    94465, 26994, 45764, 34667, 293647, 157885, 178760, 10417, 94561, 123099, 79112, 39494,
    236289, 69915, 266458, 10332, 43741, 109238, 95547, 34912, 64060, 186641, 49387, 217481,
    109290, 227849, 28032, 94578, 222521, 161477, 321376, 79918, 79027, 70976, 61625, 259247,
    79195, 35397, 107067, 96096, 115853, 299094, 310160, 39174, 311042, 1752, 233598, 125181,
    129738, 272082, 139025, 217731, 44658, 125788, 115829, 139361, 136361, 161350, 64798, 95386,
    1639, 112163, 115654, 129771, 103489, 45216, 266627, 29280, 150755, 105258, 42870, 103308,
    103146, 166325, 112449, 65316, 400625, 70662, 150844, 269911, 123219, 205582, 268487, 211585,
    268521, 81072, 169860, 114942, 101136, 322489, 69411, 240751, 164032, 325741, 299453, 294257,
    293257, 291560, 169741, 239797, 280931, 167093, 208924, 286177, 211886, 107372, 389022,
    243297, 54957, 331074, 140360, 55254, 31977, 152113, 12187, 44593, 80590, 1443, 112545, 49932,
    158267, 317754, 254674, 142214, 193531, 1924, 196497, 201579, 280115, 104885, 71327, 337983,
    40060, 82194, 2938, 109530, 107346, 195865, 255736, 115984, 350475, 228096, 12552, 335591,
    123683, 139439, 82464, 97659, 211929, 36441, 73278, 322610, 16542, 102020, 279352, 212306,
    83321, 320165, 160989, 17951, 105467, 262071, 152489, 98020, 43185, 239726, 240733, 250510,
    244336, 304835, 83654, 168661, 319488, 56033, 3470, 85110, 348700, 113433, 178152, 319423,
    63771, 196656, 211168, 132656, 152987, 55565, 337387, 74102, 123494, 97239, 62067, 64783,
    68506, 80354, 95263, 27960, 180268, 322479, 35473, 293204, 190333, 294125, 248886, 39981,
    71820, 13117, 270764, 351646, 130015, 116001, 66520, 236455, 130206, 38390, 304292, 269686,
    103467, 185923, 73187, 44255, 14437, 123391, 351071, 151649, 284851, 112769, 167440, 73367,
    244246, 53071, 167465, 243866, 302173, 143950, 340999, 338143, 188355, 66557, 83504, 74471,
    196198, 280826, 236851, 243905, 105022, 4414, 351947, 140436, 30068, 151752, 346772, 4508,
    190180, 41139, 241148, 209278, 48933, 408420, 278026, 271614, 152646, 195725, 179572, 235681,
    56450, 85080, 315050, 167603, 30289, 144277, 201380, 36738, 186605, 17288, 31739, 294707,
    103815, 190544, 55464, 206099, 239932, 4948, 51175, 267195, 3646, 54743, 67333, 212714, 31958,
    45612, 201536, 350928, 74230, 5295, 351113, 48709, 126479, 268736, 32088, 236060, 351130,
    312273, 201747, 409666, 201902, 201917, 241470, 287555, 141213, 191114, 374735, 237612,
    313360, 19695, 241522, 352326, 57519, 254113, 380418, 87434, 283170, 267404, 148865, 323397,
    257259, 199073, 249915, 360827, 429821, 351292, 173724, 417954, 120688, 406872, 324348,
    380773, 414410, 90369, 47600, 398356, 276075, 326169, 120852, 421387, 110995, 364901, 349495,
    176507, 174145, 339308, 350628, 279460, 403594, 297625, 373218, 264985, 9607, 248155, 297681,
    77295, 423592, 351347, 315424, 91778, 24763, 43477, 351382, 24905, 399368, 225865, 121955,
    418514, 216598, 374415, 297988, 225964, 398437, 355121, 124296, 257993, 238864, 45110, 165625,
    60924, 399448, 126819, 285397, 286156, 321616, 425607, 93066, 217145, 233307, 405658, 382619,
    351513, 227695, 419170, 308689, 233368, 205121, 142666, 146998, 327062, 329938, 142010,
    279175, 314890, 93798, 413858]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -1, -4) (1, 1, 0)
  c65 = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [26581, 69622, 26665, 195208, 64501, 157770, 66776, 98, 9985, 78782, 44732, 38845, 48806,
    108734, 107879, 100732, 27008, 94041, 179218, 293783, 206, 94083, 52610, 49283, 148655, 64625,
    157786, 27632, 196429, 10379, 10451, 243534, 289951, 10232, 78921, 129710, 37676, 44580,
    49314, 160774, 166945, 130276, 285986, 27179, 311408, 79972, 28714, 169234, 48899, 95405,
    80432, 158150, 103395, 150499, 351558, 351577, 29379, 272571, 205713, 50574, 162169, 17235,
    85154, 64752, 94996, 115768, 70731, 286161, 49997, 112373, 319333, 303057, 148720, 198503,
    288149, 208872, 189573, 46279, 266967, 104690, 228178, 101818, 208905, 299216, 367315, 226863,
    168563, 126081, 73342, 190096, 15268, 337412, 4906, 242459, 206092, 113475, 105801, 63807,
    30647, 368591, 113618, 41394, 406833, 273951, 344450, 137911, 350884, 274618, 393885, 111010,
    90781, 276520, 337295, 233078, 93515, 363778]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -1, -8) (1, 1, 0)
  c66 = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26581, 69622, 26665, 195208, 64501, 66776, 9985, 44732, 38845, 78782, 79101, 34655, 148655,
    100881, 293783, 49283, 42956, 10232, 94083, 49303, 69875, 27632, 163352, 44580, 10379, 160774,
    196429, 243534, 289951, 205426, 285986, 250110, 94714, 96114, 71083, 314940, 11455, 200383,
    27179, 311408, 53965, 80432, 28714, 166945, 150495, 334898, 94552, 48493, 40698, 143107,
    37583, 48874, 195833, 35980, 1154, 11696, 169234, 95434, 302149, 103394, 150499, 29379,
    189573, 205713, 142863, 266967, 201213, 50574, 15318, 132433, 64752, 94996, 129962, 34884,
    115768, 53757, 281645, 28562, 39557, 158938, 53894, 36040, 286161, 28730, 49997, 235467,
    303975, 198503, 272571, 208872, 180572, 268294, 221162, 337860, 248003, 71422, 151539, 226863,
    126081, 212268, 73342, 150082, 190096, 209234, 200538, 5578, 132151, 36610, 337412, 115167,
    162342, 348530, 351670, 17235, 4906, 206092, 299999, 113475, 105801, 63807, 17714, 406833,
    124824, 138029, 350884, 393885, 419739, 296174, 99667, 111010, 367263, 276482, 337295, 62767,
    265002, 121911, 299842, 77866, 52233, 185350, 345965, 241941]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -3, -8) (1, 1, 0)
  c67 = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [26581, 69622, 48461, 195208, 157770, 260646, 295, 27008, 206, 48806, 107879, 108734, 94045,
    78921, 100732, 44580, 49283, 293783, 45820, 179218, 64625, 285986, 440, 94109, 148655, 312152,
    52610, 10451, 53620, 129710, 136433, 157860, 49314, 260958, 180314, 64734, 81516, 27179,
    142056, 311408, 136264, 208167, 71083, 79972, 53894, 158952, 289974, 27823, 103395, 303057,
    64972, 200383, 348528, 30695, 195833, 101206, 48899, 70731, 80432, 1467, 147434, 150499,
    351558, 351577, 13539, 104690, 61877, 350432, 338096, 261237, 130904, 229808, 333771, 132433,
    152920, 150117, 45888, 48874, 64752, 28490, 129962, 35840, 70877, 115819, 205848, 28137,
    205884, 49588, 158150, 112373, 147144, 111829, 319333, 148720, 81724, 288149, 103569, 266967,
    12971, 350421, 54877, 293505, 101818, 101407, 54447, 151502, 226843, 367315, 161829, 209227,
    237106, 212268, 46924, 73342, 228260, 15166, 162169, 341134, 294615, 117060, 131018, 242459,
    61976, 273593, 206131, 105801, 282618, 179132, 201528, 116602, 149442, 41394, 144701, 344450,
    247376, 137911, 428548, 381349, 238031, 243013, 60156, 340360, 265171, 351369, 227566, 299850,
    271946, 398209, 141634, 424631, 185350, 239304, 205197]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -1, -8) (1, 1, 0)
  c68 = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [26581, 69622, 26665, 260646, 66776, 295, 43848, 37623, 34655, 27135, 481, 94041, 206, 10132,
    233548, 52610, 247941, 163352, 78921, 94083, 139832, 49303, 293732, 44580, 175749, 285986,
    79924, 53583, 1154, 64726, 10451, 37583, 136433, 96114, 68528, 71083, 53702, 220752, 48493,
    81516, 260954, 1289, 80432, 36040, 49974, 28714, 166945, 279855, 111829, 64972, 198503,
    180572, 38207, 142863, 143107, 200383, 61976, 69804, 26715, 195833, 101206, 147228, 272420,
    104753, 48951, 39553, 53894, 158150, 220130, 235467, 205713, 13539, 117438, 55228, 132433,
    152920, 53965, 64752, 28490, 70877, 35980, 79646, 115819, 95023, 11428, 95513, 28562, 1467,
    205848, 147434, 11109, 334898, 136526, 112597, 97403, 2547, 104690, 61877, 159115, 101818,
    208905, 164081, 261237, 211564, 151539, 284736, 158692, 209227, 237106, 83114, 181365, 15166,
    190096, 65191, 236708, 294799, 15318, 161983, 15487, 268385, 113337, 46572, 337412, 162342,
    351670, 369271, 267176, 17714, 179132, 249678, 99653, 337287, 62767, 340360, 180152, 265171,
    77866, 308187, 271946, 285920, 238978, 383178, 146811, 165758, 93077, 422507, 175515, 100534,
    239510, 389093, 185688, 241941, 233534]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -3, -8) (1, 1, 0)
  c69 = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [69606, 26581, 26665, 38754, 69622, 69647, 34329, 93954, 38845, 43848, 94183, 129664, 266352,
    34655, 66776, 27135, 34667, 26911, 94083, 103045, 44563, 26994, 48884, 34912, 233548, 285984,
    157885, 45888, 408046, 45879, 53583, 217481, 42523, 79027, 10332, 64060, 35818, 111322, 49303,
    303762, 250110, 311042, 79112, 95025, 79559, 79918, 115654, 293732, 44580, 11109, 139361,
    243534, 136361, 279855, 37583, 95547, 271397, 103394, 220752, 303062, 94996, 267658, 1154,
    208752, 115829, 1752, 64694, 63190, 64783, 101206, 150844, 286834, 70976, 53757, 272420,
    95513, 36040, 49974, 28587, 286161, 149924, 299179, 142863, 143107, 284736, 200354, 190544,
    126342, 54743, 74102, 53965, 35397, 96114, 70877, 35980, 29280, 79646, 95263, 49928, 158267,
    71083, 1467, 53902, 205848, 28714, 11103, 189555, 27960, 105267, 80899, 198503, 101136,
    140068, 81782, 164032, 239797, 208905, 107346, 164081, 167093, 163602, 389022, 201213, 261248,
    355370, 236455, 123346, 255325, 243297, 180636, 84404, 137296, 15487, 371572, 51003, 4601,
    159445, 319423, 201380, 319354, 186605, 132433, 369271, 62455, 196660, 335671, 50366, 153050,
    150126, 178228, 31977, 152113, 147235, 44021, 268214, 44593, 101602, 95023, 281645, 39148,
    28562, 104619, 39557, 303975, 64828, 294148, 308900, 97403, 209451, 64987, 272584, 80732,
    180572, 13539, 69411, 268294, 185769, 404020, 159115, 199857, 293257, 240421, 292893, 166325,
    109530, 117438, 16417, 95886, 248003, 40698, 50574, 54566, 66520, 48366, 151539, 335591,
    38390, 326516, 151603, 209221, 130554, 195695, 170760, 84511, 179485, 117581, 190347, 14437,
    123391, 181365, 190096, 109868, 15318, 140436, 30068, 151752, 158758, 164292, 4508, 197685,
    161983, 190180, 4528, 241148, 73858, 83833, 36738, 293523, 18096, 56149, 47120, 299999,
    319364, 322812, 261468, 3551, 123917, 267176, 4948, 123446, 194335, 285452, 322860, 62052,
    67333, 159598, 350917, 45612, 350928, 327084, 97239, 247253, 331747, 32088, 365582, 124824,
    312273, 270450, 56953, 251174, 323097, 138029, 334489, 408798, 133763, 406718, 380418, 189403,
    191454, 148879, 172065, 296174, 267770, 174312, 337295, 279460, 62767, 66044, 376891, 297625,
    412813, 340360, 392420, 232545, 423592, 329125, 187401, 349872, 176992, 180152, 373295, 24532,
    259351, 24763, 290592, 399368, 121955, 66097, 204430, 285920, 126817, 285397, 42409, 428098,
    146693, 324793, 52233, 185350, 345924, 350781, 382619, 122692, 227695, 135832, 419170, 205025,
    227723, 422507, 308689, 211404, 122787, 391183, 314890, 373477, 185688, 281377, 93798, 241941,
    357437]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -3, -4) (1, 1, 0)
  c70 = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [195200, 78782, 208467, 79101, 63112, 44732, 45764, 10097, 205393, 293647, 311408, 37623,
    289951, 100881, 39462, 11455, 123099, 10379, 380, 125181, 200383, 42541, 103308, 205582,
    240970, 226863, 35018, 12187, 95106, 34884, 128730, 95405, 95534, 299136, 107082, 317754,
    169860, 189573, 266967, 179442, 282461, 272936, 98203, 85154, 63785, 217731, 266627, 68506,
    80354, 112545, 42870, 169234, 147434, 293926, 39413, 293204, 268521, 142214, 193531, 205713,
    66443, 221162, 82417, 211564, 140360, 304292, 103459, 44255, 115049, 351947, 190402, 147503,
    209234, 240733, 177485, 294707, 123494, 74230, 408462, 391284, 126479, 138033, 332072, 355692,
    267404, 37299, 43477, 121911, 399448, 267604, 405658, 205121]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -5, -8) (1, 1, 0)
  c71 = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 9955, 195200, 108705, 78782, 79101, 63112, 45764, 10097, 10047, 208467, 44732, 37623,
    100881, 115400, 39462, 380, 64726, 10379, 783, 95106, 128730, 95534, 130323, 82417, 124973,
    226863, 290181, 105388, 282461, 64448, 10132, 35018, 34884, 115818, 95405, 293926, 317754,
    169860, 205713, 341079, 211564, 83114, 351947, 190402, 125932, 64206, 127106, 322681, 319562,
    391284, 126479, 406833, 262794, 238551, 121911, 336979, 255567, 104022]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-1, -7, -8) (1, 1, 0)
  c72 = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [139832, 26847, 208467, 37586, 125476, 45764, 247941, 10451, 295, 124487, 42541, 37623, 26715,
    43733, 175749, 205393, 293647, 222521, 68528, 139969, 321376, 28032, 53702, 129771, 64726,
    94041, 69804, 139025, 10132, 69915, 266483, 303892, 205582, 200383, 1289, 115819, 123219,
    95534, 260906, 163075, 3751, 268521, 38207, 400625, 211564, 130028, 83114, 127106, 152920,
    211168, 96096, 266627, 80354, 112545, 11428, 269911, 48951, 147434, 158150, 334898, 64972,
    317754, 54108, 114942, 205713, 169741, 195865, 65316, 82417, 130206, 128684, 44255, 322610,
    270207, 268385, 240733, 294707, 267195, 250564, 233831, 228121, 337387, 212706, 74230, 48709,
    126479, 267404, 37299, 351347, 315424, 43477, 60924, 267604, 277587, 405658, 314756, 233534]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -5, -8) (1, 1, 0)
  c73 = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [9955, 108705, 208466, 79093, 45764, 10451, 247941, 37623, 293647, 175749, 10994, 100881, 64448,
    303, 61678, 27564, 69804, 115400, 380, 26715, 68528, 53702, 39462, 64726, 69875, 270046,
    147229, 11428, 158139, 40549, 10132, 35018, 129527, 128730, 115819, 48951, 95534, 260906,
    293926, 303892, 107082, 195865, 211564, 130028, 290181, 105388, 83114, 211168, 284784, 783,
    68311, 1289, 266627, 68506, 80354, 112545, 163885, 44090, 104753, 208823, 147434, 158150,
    163075, 130323, 54108, 268521, 81773, 266967, 179442, 220174, 221162, 44255, 322610, 66828,
    147503, 64206, 127106, 179618, 266842, 281100, 322681, 137726, 85999, 262794, 37299, 104011,
    121911, 336979, 255567, 267604, 277587, 405658]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -7, -8) (1, 1, 0)
  c74 = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [26581, 38764, 69622, 235259, 260646, 34459, 107879, 61588, 295, 27135, 534, 124487, 45764,
    52610, 37586, 34655, 48884, 26847, 199436, 44563, 10132, 26911, 64455, 94041, 94479, 49283,
    79144, 100732, 247941, 26715, 312152, 293732, 206, 69804, 94109, 293647, 39494, 94561, 109238,
    205393, 285986, 78921, 69915, 266458, 43741, 222521, 10451, 186641, 45888, 175749, 49387,
    217481, 147125, 53583, 70877, 53702, 64726, 112252, 11379, 266627, 49590, 289974, 79918,
    180314, 95074, 312797, 34561, 136377, 30695, 147228, 95015, 95513, 49974, 302313, 255582,
    111829, 79019, 272082, 1289, 68528, 205848, 39649, 139361, 303892, 271484, 101237, 44658,
    136433, 115819, 227849, 129771, 208167, 260954, 96096, 35093, 104753, 115829, 71083, 266483,
    205582, 188163, 138743, 3751, 205909, 400625, 143107, 81516, 103489, 28490, 123180, 195833,
    1826, 205828, 158267, 11428, 105258, 79972, 53894, 260892, 28137, 147434, 364363, 220130,
    64972, 81669, 375259, 3796, 81724, 243626, 288149, 13539, 340888, 151502, 136739, 175888,
    151539, 158692, 200383, 209227, 130542, 83114, 127282, 98172, 61976, 152920, 14696, 228121,
    16365, 70662, 45216, 35840, 101206, 158043, 1443, 39536, 112545, 49932, 162038, 64898, 268469,
    28562, 158150, 112373, 112163, 199800, 288059, 81780, 196497, 13580, 240751, 104690, 280115,
    12971, 61877, 96428, 294257, 350432, 101407, 104710, 65316, 115984, 164156, 211886, 389022,
    200305, 268560, 211564, 272872, 243297, 367315, 284750, 200354, 14980, 269686, 151603, 84406,
    272899, 261593, 322610, 181365, 228260, 341134, 317792, 130904, 3201, 250382, 371580, 143431,
    250510, 55228, 3351, 84993, 43272, 56450, 178223, 132433, 62455, 237003, 62503, 267195,
    233831, 315130, 5646, 181222, 201528, 64783, 64752, 46254, 291506, 80354, 95386, 44760,
    205884, 27960, 260170, 208221, 293204, 294125, 112597, 228324, 114942, 195294, 80728, 201579,
    205942, 350421, 101195, 54877, 293257, 293505, 55670, 103344, 266995, 107346, 54447, 164081,
    208924, 351646, 261237, 350475, 270808, 12522, 261302, 130206, 54588, 326516, 143755, 340980,
    282521, 15085, 117581, 268351, 44255, 97714, 123391, 15166, 29981, 279352, 233755, 270207,
    65199, 236708, 144045, 229519, 355328, 195903, 339707, 67248, 190180, 243942, 321296, 3288,
    209278, 408420, 271600, 46572, 195725, 235681, 304581, 190462, 18070, 4904, 69081, 152883,
    261807, 380273, 294707, 273593, 55464, 322812, 291723, 140542, 206131, 51175, 170591, 85459,
    3628, 16206, 144524, 74060, 51258, 55565, 179132, 337387, 212714, 350928, 327084, 74238,
    288370, 48709, 218594, 390748, 18403, 190748, 262588, 354197, 201747, 409670, 271682, 230480,
    241470, 247376, 409486, 65858, 19234, 413459, 428548, 262975, 87162, 249678, 394514, 330999,
    145867, 213773, 57414, 213781, 57545, 221730, 66655, 138143, 251474, 350528, 323397, 155129,
    257259, 89767, 328451, 275952, 412187, 99363, 110995, 99653, 174145, 250040, 336650, 264736,
    398389, 9381, 350624, 232165, 276509, 60156, 303485, 329057, 204258, 165517, 340360, 351347,
    353400, 315424, 333266, 265171, 259351, 350694, 290579, 106706, 409309, 225795, 290617,
    399368, 269770, 308187, 134807, 271946, 409377, 204475, 33870, 92629, 126819, 285397, 238978,
    398209, 359081, 185350, 383178, 37391, 267604, 350781, 277587, 405658, 382619, 227723, 308689,
    233368, 324911, 354919, 286645, 354633, 185584, 100534, 266249, 185688, 93798, 93829, 357437]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -1, -4) (1, 1, 0)
  c75 = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [267836, 195208, 34329, 48461, 93954, 266352, 78960, 27008, 37644, 103045, 78901, 42541, 27308,
    79112, 34912, 53773, 208467, 129710, 49303, 79027, 10332, 321376, 158952, 94401, 157860, 440,
    10417, 125181, 95653, 136264, 260771, 64625, 95263, 48899, 189676, 49270, 311408, 79195,
    80432, 42870, 39619, 127405, 148751, 269633, 39687, 103569, 337983, 130463, 237106, 229896,
    229808, 142056, 161477, 139025, 29280, 67002, 299094, 229040, 115654, 317754, 253896, 46383,
    331074, 97659, 131732, 339841, 294615, 240733, 212613, 3470, 3516, 319423, 201380, 147831,
    123858, 149442, 41394, 144701, 32088, 287555, 209940, 380418, 87434, 270326, 350604, 264828,
    297625, 43477, 100145, 227566, 238864, 61269]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, -1, -8) (1, 1, 0)
  c76 = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [48451, 93954, 34329, 129664, 266352, 66776, 94183, 43848, 481, 42541, 26771, 103045, 125476,
    94083, 100846, 233548, 37623, 79112, 34780, 139832, 44580, 208467, 49303, 10332, 321376,
    34912, 79027, 150755, 125181, 49270, 35397, 11109, 11314, 166945, 63190, 139969, 104439,
    150844, 101602, 310160, 140305, 29280, 1154, 79646, 67002, 158139, 11255, 123219, 260906,
    136361, 279855, 317754, 38207, 39687, 159115, 117438, 139439, 97659, 73279, 229896, 267176,
    137655, 74102, 139025, 44593, 101558, 35980, 53757, 272420, 48951, 104619, 39553, 40549,
    299094, 115654, 163075, 243143, 198503, 142863, 82464, 105388, 14437, 294615, 51003, 241148,
    190435, 3470, 200582, 4893, 30289, 147831, 369271, 4948, 260638, 158878, 54743, 67333, 32088,
    230361, 141213, 133539, 380418, 334779, 155160, 264757, 339308, 62767, 297625, 43477, 238864,
    185310, 135279, 157430, 422507, 324933, 185711]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, -3, -8) (1, 1, 0)
  c77 = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [267836, 37520, 48461, 78960, 43848, 310119, 37644, 271467, 27236, 78901, 208467, 48236, 42623,
    26763, 27308, 34780, 53773, 26771, 49270, 49303, 94401, 129710, 157860, 10332, 136264, 260769,
    322198, 260906, 272156, 136361, 27754, 125181, 39084, 440, 331041, 163048, 53968, 28208,
    158952, 169538, 136955, 84467, 79195, 101558, 70803, 42870, 79564, 39345, 279855, 103569,
    130463, 149946, 237106, 142056, 64064, 260842, 261021, 28334, 104439, 11067, 61803, 67002,
    150755, 39619, 127405, 140034, 299094, 229040, 253896, 81119, 46383, 236189, 159136, 229650,
    206581, 331074, 130648, 176083, 131732, 170272, 62326, 151869, 5560, 250525, 212613, 3462,
    255958, 152030, 3516, 56085, 123858, 218633, 230361, 171719, 309581, 433726, 270326, 264730,
    216008, 336748, 227566, 135279, 433601, 406359, 52445, 254611]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, -1, -8) (1, 1, 0)
  c78 = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [9937]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, -3, -8) (1, 1, 0)
  c79 = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [26581, 38754, 69622, 34329, 43848, 260646, 66776, 27135, 139832, 233548, 295, 266352, 45764,
    94183, 129664, 44563, 103045, 48884, 37586, 34655, 26847, 10132, 94041, 94479, 26911, 37623,
    481, 285986, 79144, 69804, 34780, 49270, 34912, 247941, 26715, 293647, 312152, 748, 79924,
    293732, 79112, 100846, 49303, 70061, 109238, 205393, 34561, 10451, 10332, 175749, 69915,
    43733, 112177, 64726, 136377, 78921, 35818, 53583, 272082, 112252, 79918, 136361, 271484,
    272030, 217481, 104439, 45284, 11109, 111829, 101237, 205582, 111322, 96114, 115819, 63200,
    142765, 139320, 319342, 129771, 63190, 37997, 303062, 139969, 45888, 28490, 68528, 40549,
    166945, 109432, 45879, 44021, 44049, 266627, 12163, 115829, 71083, 49974, 303122, 53702,
    299094, 303892, 220752, 279855, 79027, 147125, 1289, 101206, 39530, 150844, 70877, 266477,
    79646, 101602, 70980, 44760, 158139, 284659, 227849, 147434, 142863, 200305, 266760, 143107,
    268214, 195833, 158238, 272420, 11428, 104753, 48951, 53894, 205848, 266483, 138743, 38142,
    3796, 268521, 13539, 291558, 266739, 151477, 400625, 81516, 67481, 158692, 200383, 83114,
    131026, 235681, 17220, 98172, 266842, 228121, 70662, 129527, 140305, 95199, 35980, 163793,
    29280, 1154, 39536, 95023, 53757, 208752, 95513, 28562, 39553, 158150, 260906, 229040, 115654,
    163075, 3751, 64972, 64813, 199800, 243143, 198503, 80728, 81780, 195678, 180572, 196497,
    2547, 205942, 3980, 178116, 104690, 325741, 61877, 159115, 84399, 107346, 117438, 166994,
    65316, 115984, 261237, 211886, 389022, 80847, 211564, 272872, 284736, 128684, 269686, 151603,
    103467, 84406, 105388, 261907, 73279, 322610, 15166, 137296, 3201, 15487, 371580, 51003,
    209278, 84948, 46572, 107541, 304581, 290217, 56450, 69081, 113433, 46614, 405713, 132433,
    152920, 369271, 4948, 267195, 137655, 337387, 31977, 147245, 267658, 101558, 68506, 46254,
    80354, 112545, 104619, 260892, 27960, 28437, 334898, 105271, 127502, 293204, 294148, 201579,
    13580, 95578, 39981, 280115, 293257, 109530, 239797, 187610, 164081, 351646, 268560, 151539,
    335580, 243297, 228098, 206581, 335591, 38390, 82464, 326516, 209227, 104944, 272899, 195695,
    170760, 282521, 179485, 117581, 268351, 44255, 14437, 181365, 104991, 317672, 236708, 294799,
    187183, 252864, 195903, 158758, 190180, 170919, 268385, 255949, 241148, 159445, 304835, 4747,
    408420, 278026, 51067, 152646, 132251, 190435, 190462, 200590, 189913, 4893, 242448, 61976,
    334193, 132383, 261807, 55418, 294707, 196656, 55464, 200641, 206813, 319364, 322812, 261468,
    123917, 250564, 233831, 170591, 144524, 285452, 179132, 322681, 212714, 3664, 74238, 223527,
    85999, 218620, 247253, 331747, 32088, 291396, 379776, 230361, 315219, 241470, 213533, 133539,
    267381, 295856, 223891, 145867, 334489, 213773, 406718, 380418, 57545, 221730, 138143, 253117,
    148879, 267770, 336069, 155129, 257259, 22836, 398574, 99363, 339938, 174145, 335063, 264736,
    9381, 264757, 232165, 156188, 276509, 337295, 62767, 297625, 340360, 259541, 265171, 259351,
    138931, 265248, 399368, 121955, 308187, 134807, 293419, 269456, 122295, 298190, 185310,
    285920, 265631, 126819, 285397, 238978, 138442, 368263, 360279, 146811, 165758, 157430,
    246884, 389391, 267604, 277587, 405658, 282074, 227723, 422507, 308689, 314756, 324933,
    286645, 129098, 266249, 241941, 233534, 185711]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-3, -3, -4) (1, 1, 0)
  c80 = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [69647, 108705, 34459, 93954, 266458, 125476, 94083, 26994, 42541, 136219, 44580, 206, 61678,
    186641, 39494, 94578, 222521, 35397, 95547, 34667, 163352, 94782, 260954, 147228, 124487,
    94109, 36040, 310160, 350475, 130028, 37583, 39362, 49387, 136433, 158267, 28714, 317754,
    114942, 140068, 151318, 201213, 190347, 267176, 50366, 150126, 54743, 312797, 10634, 103489,
    64783, 44593, 49928, 49590, 150493, 48493, 288151, 240751, 164032, 82113, 293505, 292893,
    166325, 286177, 127823, 185923, 211929, 53042, 144045, 15318, 127106, 48933, 152734, 351670,
    181222, 350928, 48709, 191454, 20458, 110995, 351347, 238864, 138317, 66155, 382619, 175515,
    100534, 266166, 389093, 93798]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, -5, -8) (1, 1, 0)
  c81 = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [69606, 69647, 108705, 38845, 79093, 9955, 93954, 94083, 26994, 64448, 34667, 115400, 44580,
    94782, 147229, 61678, 35397, 150760, 95547, 64694, 27564, 44665, 95263, 158267, 36040, 28714,
    293926, 115852, 784, 259570, 140068, 116321, 201213, 130028, 123346, 190347, 54743, 157885,
    37583, 44593, 128730, 163885, 286834, 49928, 80899, 151318, 220174, 82113, 95886, 248003,
    40147, 212480, 15318, 66828, 64206, 127122, 105683, 190544, 253562, 267176, 123446, 112855,
    350917, 350928, 20458, 248525, 104011, 135062, 382619, 281377]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-5, -7, -8) (1, 1, 0)
  c82 = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [9937]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, -5, -8) (1, 1, 0)
  c83 = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9937]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (4, 1, 2) (-7, -7, -8) (1, 1, 0)
  c84 = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,7,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,5,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,7,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,5,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,3,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,3,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,1,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,3,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,1,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,1,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,7,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,5,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,7,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,5,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,3,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,3,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,1,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,3,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,1,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,1,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-1,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-3,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-1,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-3,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-1,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-5,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,1,2) (7,-7,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-5,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,1,2) (5,-7,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-3,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-1,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-3,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-1,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-3,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-1,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-5,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,1,2) (3,-7,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-5,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-7,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-3,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,1,2) (1,-1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,7,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,5,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,7,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,5,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,3,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,3,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,1,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,3,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,1,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,1,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,7,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,5,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,7,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,5,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,3,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,3,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,1,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,3,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,1,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,1,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-1,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-3,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-1,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-3,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-1,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-5,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-7,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-5,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-7,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-3,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,-1,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,-3,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,-1,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,-3,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-1,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,-5,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (4,1,2) (-5,-7,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,-5,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (4,1,2) (-7,-7,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (4,1,2) (-3,-3,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (4,1,2) (-1,-1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,1,2) (0,0,-1) (1,1,0) R09.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (4,1,2) (0,0,-1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo8.R09.NegZ
