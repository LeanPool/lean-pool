/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R05Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R05.PosX
/-- Packed bitset 0 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask0 : Nat := sunMask% [
  "fff24f2ff26ffffb520ff35ffffffa2ffb604ff350cffa45dff75a0ff2401ff2cffffff00ff64cfffecf1f",
  "f253ffff488ffad44ff6f3fffbffaffa67ffff7a2ffb7f3ffbfa2ffbe26ffb72fffa66effe7a2ffa622fff",
  "622fffeffffff32ffaff3ffa77fffb766ffe662ffae6fff24f1ff24fffff520ff35f3ff3da6ff360cff354",
  "cff644cff65a2ff2408ff248fff2498ffac0fff36f1ff3d1fff351fffb52fff2c0fff24ffffff1ffff521f",
  "f35f1ff3da3ff3e05ff351dff244dff75afff2501ffa4f1ff2409ff2409ff24f5ff651fff3401ffa5f3fff",
  "e6fff64f0ff64bffffd24ff75f9fffdffffff24ff7facff646cff6fb1ff7520ff64afffec24fff430ff66f",
  "3ff673fff76f0ffe4ffffff6fff64f6fff67ffff564ff75f5fffde6ff7664ff7decfffc6cff67ecffecfff",
  "fff64ff6475ff6464ff64f5ff657fff7664ffefedffec1fff35f0ff241fffb520ffb7f1fffdf2ff3604ffb",
  "5ffffff4cff65fcff6f00ff3400ff25f8fff5fffffff5ff651fff3c00ffa600ff2cdfffbdfdff35dffff57",
  "dff35g10/bf5dff3f5dff357dff75fdfff57fff3f5dff355dff357fff37fdff377fff37ffffff5dff3d1ff",
  "f24f4ff261fffbf3fff3ff3ff3db2ff3e1fff755cff645cff67b0ff2610ff2c10ffa412ff2452ff24f5ff2",
  "51fff3450fff618ff2ccfffeff4ff2f1fffbf24ff3ffdffbfb6ff3f0cff3f0cff2f4dff6fafff2f04ff6f0",
  "4ff2f15ff3f8cff2ff5ff6f1fff3f14ffaf04ff2faffff6f2ff26bffff7b2ff3ff3ff3fffffffa6ff37aef",
  "f3feeff77a2ff66afff26a2ff26a2ff2efffffff3ff27ffffb6a2ffa6a2ff2e2fff27fcff351fffb5fffff",
  "ff9ff3faaffb7ccfff51fff354dff65acff2d0fff35ffffff4cff6f08ff25ffff2f9fff3508ffadffffffa",
  "fff35f4ff749ffff5aaff3ff1ff3db2ff36ffffffacffb4ccff7df1ff35f0ff35a2fff6ffffff80ff34f9f",
  "f35fffff4ffffff80ffbc2ffff4fafffebffffda0fff5f1fffdb2fff624fff5fcfff46dfff5a0fff420fff",
  "631fff520fff4a8fff4f1fff53ffff620fff421fffc4fff64fcff6f5ffff56cff75fdff7feeff774dfff54",
  "cff66ffffffecfff5fcff644cffe44cff64g10/6d5fff744cffe44cff6c2fff64f1ff245fffb5f1ff37f1f",
  "ffda3ff76f5fff50dff644dffe5a3ff2601ffa441ff2401ff2c43ff24f1ff253fff3481ffa403ff6f6fff6",
  "ff6ff263fffbf26ffb7f7ff3fa6ff7626ff37aeffae6eff67aeffafffffff37ff2626ff2626ff26f7ff673",
  "fff36beffae26fffefffffff0ff241fffb530ff35f1ff3fb2ff3714ff35fcff345cffe5b1ff2410ff2c90f",
  "f241fff2490ff24f1ff253fff365fffef10ff3cbfff35fbffbdffffffb3fff5fbff3fb7ff37b7ff35bfff3",
  "ffffffdb3ff35f7fff5b3ff35b3ff35f7ff75f7ff75bfff75b3ffb5ffffffcfff6cf5fffd5ffffd64ff7df",
  "7ff7fe6ff7e4cff7d4cff6c4cffedf4ff6c44ff6fffffff44ffef45fffcf7ff7d5fff7c46ffec66ff6e0ff",
  "f24f1ff351fffbf20ff3df1ff3da2ff3604ff7daffff64fff65ffffff00ff258fff3f00ff34fffffff1ffa",
  "53fff3600ffa400ff6c4fff64f0ff24ffffff20ff35ffff3db3ff3704ff350cff244cff6da0ff2c10ffa40",
  "0ff26fffffffaffaef5ff2f1fff3422fff688ffbc0fff26f6ff269fffbf24fff7fdffbfa6fff624ff371df",
  "f37ffffffacff2604ff2624ff2ffcffae05ff66f5ff675fff76ffffff0fff2e1fff24f6ff245fffb5a0ff3",
  "5ffff3fa2ff3604ff354cff246cff65a2ff2680ff2489ffacf8ff24f0ff65f1ff351fffb5f4ffa4f1ff3d"]

/-- Packed bitset 1 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask1 : Nat := sunMask% [
  "fff24f2ff26ffffb520ff35ffffffa2ff3604ff350cff245dff75a0ff2401ff2cffffff00ff64cfffecf1f",
  "f253ffff488ffad44ff6f3fffbff2ffa67ffff722ffb7f3ffbfa2ffb626ffb72fffa66effe7a2ffa622fff",
  "622fffeffffff32ffaff3ffa77fffb766ffe662ffae6fff24f1ff24fffff520ff35f3ff3da6ff3604ff354",
  "cff644cff65a2ff2400ff240fff2498ffac0fff36f1ff3d1fff351fffb52fff2c0fff24ffffff1ffff521f",
  "f35f1ff3da3ff3605ff351dff244dff75afff2501ff24f1ff2401ff2401ff24f5ff651fff3401ffa5f3fff",
  "e6fff64f0ff64bffffd24ff75f9fffdffffff24ff7f2cff646cff6fb1ff7520ff64afffec24fff430ff66f",
  "3ff673fff76f0ffe4ffffff6fff64f6fff67ffff564ff75f5ff7de6ff7664ff75ecfffc6cff67ecffecfff",
  "fff64ff6475ff6464ff64f5ff657fff7664ffefedffec1fff35f0ff241fffb520ff37f1fffdf2ff3604ff3",
  "5ffffff4cff65f4ff6f00ff3400ff25f0fff5fffffff5ff651fff3c00ffa600ff2cdfffbdfdff355ffff57",
  "dff35g10/bf5dff375dff357dff75fdfff57fff3f5dff355dff357fff37fdff377fff37ffffff5dff3d1ff",
  "f24f4ff261fffbf3fff3ff3ff3db2ff361fff755cff645cff67b0ff2610ff2c10ff2412ff2452ff24f5ff2",
  "51fff3450fff610ff2ccfffeff4ff2f1fffbf24ff3ff5ff3fb6ff3f04ff3f0cff2f4dff6fafff2f04ff6f0",
  "4ff2f15ff3f04ff2ff5ff6f1fff3f14ffaf04ff2faffff6f2ff26bffff7b2ff3ff3ff3fffffffa6ff37aef",
  "f3feeff77a2ff66afff26a2ff26a2ff2efffffff3ff27ffff36a2ffa6a2ff2e2fff27fcff351fffb5fffff",
  "ff9ff3faaff374cff751fff354dff65acff2d0fff35ffffff4cff6f08ff25ffff2f1fff3508ffadffffffa",
  "fff35f4ff749ffff5a2ff37f1ff3db2ff36ffffffacff34ccff7df1ff35f0ff35a2fff6ffffff80ff34f1f",
  "f35fffff4ffffff80ff3c2ffff4fafffe3ffff520fff5f1fffdb2fff624fff5fcfff46dfff5a0fff420fff",
  "631fff520fff420fff4f1fff53ffff620fff421fffc4fff64fcff6f5ffff56cff75fdff7feeff774dfff54",
  "cff66ffffffecfff5fcff644cff644cff64g10/6d5fff744cffe44cff6c2fff64f1ff245fffb5f1ff37f1f",
  "ffda3ff76f5fff50dff644dff65a3ff2601ff2441ff2401ff2c43ff24f1ff253fff3401ffa403ff6f6fff6",
  "ff6ff263fffb726ff37f7ff3fa6ff7626ff37aeffae6eff67aeffafffffff37ff2626ff2626ff26f7ff673",
  "fff36beffae26fffefffffff0ff241fffb530ff35f1ff3fb2ff3714ff35fcff345cff65b1ff2410ff2c10f",
  "f241fff2410ff24f1ff253fff365fffef10ff3cbfff35fbffbdffffffb3ff75f3ff3fb7ff37b7ff35bfff3",
  "ffffffdb3ff35f7ff75b3ff35b3ff35f7ff75f7ff75bfff75b3ffb5ffffff4fff6cf5fffd5ffffd64ff7df",
  "7ff7fe6ff7e44ff7d4cff6c4cff6df4ff6c44ff6fffffff44ff6f45fffcf7ff7d5fff7c46ffec66ff6e0ff",
  "f24f1ff351fffbf20ff35f1ff3da2ff3604ff7d2ffff64fff65ffffff00ff250fff3f00ff34fffffff1ff2",
  "53fff3600ffa400ff6c4fff64f0ff24ffffff20ff35ffff3db3ff3704ff350cff244cff6da0ff2c10ff240",
  "0ff26fffffffaffaef5ff2f1fff3422fff688ffbc0fff26f6ff269fffbf24fff7fdffbfa6fff624ff371df",
  "f37ffffffa4ff2604ff2624ff2ffcffae05ff66f5ff675fff76ffffff0fff2e1fff24f6ff245fffb520ff3",
  "5ffff3fa2ff3604ff354cff246cff65a2ff2600ff2489ffacf0ff24f0ff65f1ff351fff35f4ffa4f1ff3d"]

/-- Packed bitset 2 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask2 : Nat := sunMask% [
  "4g17/76g11/7ffff44ffff4cffff7fffffecffffd5g10/45ffffdg17/ccffff44ffff3ffffffag10/a2fff",
  "ff3ffffefffff26ffff2fffff6effffa2ffff33ffffbag28/66ffff73ffff6ffffff7g10/20fffff3fffff",
  "7ffff0cffffccffff6effffa2ffff39ffff9g11/3g17/1fffff2fffff7g36/5ffffddffff7g18/5ffffddf",
  "fff5dg28/effffff3ffffbfffffaffffffbg10/27ffffafffff6fffffb3ffff33ffffbffffff7ffffb3g17",
  "/bg10/6g11/7fffff6g23/efffff6g17/7fffff7fffff7g17/7g11/1ffffff3g11/3fffff1g10/d5g10/7f",
  "fffffdffff55ffff11fffffbg23/7ffff99ffffdffffffdffffdfffff7dg22/7dffff7g11/7fffff5dg10/",
  "7g23/5dffff1ffffff5ffff1g18/7ffff9fffff5dffff7fffffb9ffff15ffff11ffff1bffff53g16/51fff",
  "f5dffffeffffff6ffff7fffff66g11/6ffff2effff3effffeg11/37g10/b7g22/bfffff2fffffaffffffag",
  "10/b2g16/eeffffbg17/bfffffb2g28/b2ffffe6ffff2ffffffeffff3g12/bffffeeffffeeffff3fffffef",
  "ffffaeffff3g17/3bg16/7g11/effffff4ffffdfffffeefffff5fffffeg10/ecffffeefffff5fffff5g16/",
  "d5g23/7ffff6ffffffeg10/e4fffff7fffffeffff66g10/6fffffe5ffff75ffff7dg29/4fffffdffffcfff",
  "fffcg10/eeg16/4dg17/dfffffdg10/4dg22/6effff4dffff3ffffff1g11/9fffff1fffff7g10/9dffff7f",
  "ffffb3ffff31ffffd1ffff11ffff53g16/b3ffff13g11/6g17/7fffff6fffff6g17/eg11/7fffff7fffff7",
  "g23/7g11/7g10/3g12/7g22/bbg10/bbffff3fffffb3g28/bffffffbg17/bfffff7ffffb7g16/b7fffff7g",
  "10/b3fffff7g16/b3g10/cffffff5ffff5fffff64g10/e6ffff4cffff4cfffffefffff4ffff55g10/cdg22",
  "/57ffff66ffff5ffffff1ffff1fffff3bg11/7ffff5fffffbg17/33ffffdfffff11g22/99ffff7g12/2g10",
  "/22g11/7ffff67ffffaeffff7fffffa2ffff3bffff32g11/bg16/22ffffaaffff5ffffffeffffdfffff74f",
  "ffffdfffff6fffffcffff5dg11/cffff55ffff7ffffffdffff5dg22/dfffff7ffffff6ffff5fffffa0g10/",
  "e6ffff04ffff4cffff7fffffaaffff95g11/9fffff5g17/4fffff1ffff"]

/-- Packed bitset 3 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask3 : Nat := sunMask% [
  "g31/7g10/efffff7fffffeeg17/7g23/effffe7g11/eg22/eg11/efffff6eg46/66ffff77ffffeffffff7g",
  "17/7fffff7g11/effffeeffffeeg46/efffff7g77/7g29/eg41/efffff6g59/6g11/7g29/eg23/7g11/7g1",
  "7/7g59/7g107/7g17/7g48/7g40/7g17/7g11/77g16/77ffff7fffffeg11/7g30/effffeg24/7g28/6g12/",
  "eg89/6fffff6g227/eg17/7fffffeg22/eg11/7g30/6g10/eg95/6fffff6fffff7g30/7g41/7ffff77g17/",
  "7ffff77g11/6g17/7g29/eg17/7fffff7g23/7g11/7g71/7g59/7g41/7g34/eg29/e6g17/efffffeg40/77",
  "ffff66g35/7g107/7g10/eeffff7ffffffeg10/7g29/7effffeg12/eg23/6g23/eg52/7ffffffeffff7g17",
  "/eeg10/eeffff7fffffeg42/eg10/"]

/-- Packed bitset 4 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask4 : Nat := sunMask% [
  "g19/eg35/cfffffdg35/cg29/ag29/efffffbfffffbfffffbg190/dg24/dg11/dg35/bg10/ag17/afffffb",
  "g12/bfffffbg35/bg10/eg41/efffffeg59/bffffffbg29/dg23/dfffff9fffffbg34/dffffffdg11/dg21",
  "4/eg17/ag11/eg23/bg29/ag12/eg11/bg16/eeg59/affffeg60/eg94/eg84/cg11/efffffeg29/dg29/cg",
  "10/eg17/eeg16/dg60/effffcg120/eg23/eg23/eg107/bg16/bfffffbg29/bffffffbg28/bg101/efffff",
  "cfffffdg17/dg11/dg35/dffffffdg10/bg41/bfffffdfffff9g71/efffffag17/bg41/afffffdg18/cg17",
  "/cffffdg12/dffffdg41/dg113/"]

/-- Packed bitset 5 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask5 : Nat := sunMask% [
  "dg18/eg11/7ffffd5g16/eefffff5g10/d5g23/cffffeg24/eg22/efffffeeg11/7g191/7g41/dg28/eg36",
  "/7ffffeg18/7g17/7g28/eg41/efffffeg167/dffffffdffffdffffffdg203/6g11/eg11/6g11/effffeg1",
  "2/7g11/7g28/eg12/eg11/eg77/7g245/cg11/efffff7g59/4g10/eg18/eg17/dg59/effffeg24/dg11/7g",
  "29/dg10/d5fffff7g17/7g17/6g23/7g23/eg17/7fffff7g35/7g23/7g47/7g59/7fffff7g23/7g11/7fff",
  "ff7g28/cg35/dfffffeg65/dffffffdffffdg18/7g29/7ffffdffffff7g131/7g17/eg23/7fffffdg17/cf",
  "ffff7g17/dg35/6g23/6fffff7fffffeg10/eeg41/6g10/"]

/-- Packed bitset 6 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask6 : Nat := sunMask% [
  "g102/7g12/ag11/bg35/eg52/6g17/7g23/eeffff6fffffeg47/6fffff7g47/7g29/7g29/eg17/bg23/aff",
  "fff7g11/7g17/bg29/6g41/efffff7g17/7g11/7g29/bffffffbg17/bg22/7g11/7fffff7ffffffbg52/7g",
  "29/7g11/7fffff7g11/7g65/bg11/7g11/bfffff3bg10/7g23/7g23/7g17/ag11/eg53/2g12/eg10/bg17/",
  "eg60/effffeg221/6g30/effffeg11/6fffffefffff7fffff7g30/eg10/eg35/eg65/7g120/eg23/eg23/e",
  "g70/7g59/bg29/bffffffbg17/bg10/bg101/eeffffeg18/effff7g162/bg10/3bg16/efffffeeffff7g11",
  "/3fffff3bg29/effffag12/eg10/7g36/effff7g17/7g137/"]

/-- Packed bitset 7 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask7 : Nat := sunMask% [
  "ffff3ffbffbfffffbffbg11/7g23/dffffffff7g11/7g20/9ffbg11/bffffff7fffff7f3ffb7g22/eeffff",
  "f7f3ffa6f3fff6fffffefffffff7g20/e7ffffeeg113/cg23/dfffffed7ff7fdfffec7ffff7ffff6775fff",
  "ff5fff67fff6f5dg27/efffffff9fffdffffffbdfffdg12/35ffffbffffdfffffff3fff7f1fffffffffdff",
  "fffd39g17/7g10/7ffffff7fff7ffffff77fff7g13/7ff7fffffff7fff6g13/77fff777ffff77g17/7ffef",
  "ffffefdfffbg14/9ffbffffffdfffffebdffbdg10/effffffffdffbcd9ffbdfbfffdg30/dfffbdfdff35ff",
  "fffdfdff35g22/757ffff7fffff77fffbg13/7g23/dffffd1ffff5fffff7ffffff3g17/1ffff57ffff67ff",
  "ff7f5fff713fffc51g10/53fffdg13/1ffff5ffffcg10/bg11/7g11/7fbfffbfffff6fffff6fffff7fffff",
  "efffffffbfff3fffffbg17/afbg24/3ffbg23/7ffffff7f7ff66g12/bfffag20/3fff7bfff6efffff7g11/",
  "7g17/7fffff7g23/7g13/bg38/7g11/7fffff7g23/7g11/7g13/dg34/dg13/dfffdg11/6fffff7fffff7ff",
  "fff7fffff6fffffefdfff5g11/dg13/dfffffffffcg34/7f5ffffd7fff66g11/7fffffffdfffcg25/dffe6",
  "5fff7fffff7ff1ff3ffffffff1ff3ffffffff7ff7ff5ffff3fff7ffffffff7ff6f51ffafffffff13ffff53",
  "ffbg14/3ffaf1fffff7fff7ff7g10/7ffff7fffffff7fff677ff7g25/77ffff77ff7f77g21/e7ffffeg10/",
  "afffffbf7bfff7fffffff7ff7g11/76ffffeffbffae37fffff7fff63fff6fb3g20/efffffffbfff35fbffb",
  "dg16/bff7ff7fbfff35ffff7g11/37f7fffdg13/7g17/bffbg11/7ffffffdg16/7fffff7f5fff7d5fff6cg",
  "10/ee5fff6g11/ef7g21/eeffff7efffffffbfffdffffbfbdffbdg11/e9ffffdg10/efffffffbfffaddfff",
  "bf9bffbdg30/dffffdfffff5g17/dffffffdfffffbfffff7g16/7fffff7g30/9ffffd9fffbg13/35g16/bd",
  "ffbf5fff7ffffffffdffbf1fffffffffbfffffbf95g22/7g113/"]

/-- Packed bitset 8 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask8 : Nat := sunMask% [
  "g55/dg41/dg29/bg35/bfffffbg190/dfffffdg24/dg11/dg35/dg10/bdg16/bdffffbg12/bfffffbg16/b",
  "9g136/dg36/dg29/9g40/dffffffdg11/dg232/bg35/bg29/bg24/bg77/bffffbg84/bg106/dg48/dg47/d",
  "g29/dg46/dg60/dffffdg240/bg35/bg16/bfffffbg29/bffffffbg28/bg107/dfffffdg17/dg54/bg10/b",
  "g53/9g77/bg59/bfffffbg17/bdg16/bdffffdg12/dffffdg17/9dg136/"]

/-- Packed bitset 9 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask9 : Nat := sunMask% [
  "455fffff5ffff4dfffff7fffffffff655fff555fff6f7fff465fff6cffff55ffffcfdfff545fffeffffff4",
  "fffffd5fffc45fff655fff64fffcfcfffce6fff4fdfff46ffffcecfffd75fff766fff664fff4ffffff75ff",
  "f5effffc64fff467fff6e4fff67dfff564ffff64fffcf7dfd5ffffffc4cfc4fdeff4cfcfccc4cfc4d5ffd5",
  "f6efe6c6cfc4ecffffd5dfd5cfcfc4ffffffefeff6c4cfc4dddff7d5dfd5e6ffee455fd4f54fdfddcfdcff",
  "ffff6f4fdcg12/776ff6f54ff46dfff7777ff7cfcfdccdcffc6f6ff6c54ff45f5ff56f7ff7656fdc467fce",
  "f64fdc676feeffcffccfcffc575fdf575fdd666fee666feefffffff77fff4f4fecfffffff76feee64fcd5f",
  "5ffd4e5fcd666fccc45fcff44fd4c44fc4fd4ff4cf5fccc45fc4d55fdde66ff6c44fcfecffc4d5fffdcf4f",
  "cfcccffcef6fe6c44fccdf5ff7c45ff7fccfccg108/ccdfccf46fc4445fc4fd5ff5ff5fccffffff555fd56",
  "66fee444fc46efff6ffffff4fcfc4444ff4ffffffcccfcc5d5ff5445ff5644ffc445fe4f44fef555ffffff",
  "fff6f6feecccfecdfdffd666fe7645fe66cffe4555fff4f4fe5444ff6676fe6cf4fe45d5ff5445fe57d5ff",
  "df67ff4f64ff4665ff4ff4ff66f4ffc66ffff775ff5666ff6e64ff66ffff4775ff5ff5ff7e75ff467fff6e",
  "6fff5ff5ff5fffffd664ffc545fc4f44fe4fffffffdcffc5f5fdd446fcf555fdfeeg11/cffcc555fd54f5f",
  "c4ffffff676ff6ffffff5ddff5445fc5744fec6e7ff7f67fe7cccfcdfd4ff54f4fcd446fcfddffdfffffff",
  "454fc5ecffdd755fd5g12/676fe7cc4fc55d5ff5455fcf644fcd445fcff44fff4c4fcffdcfff4f4fcf444f",
  "cfffffff66efef444fcffcffef555fdfffffff55ffff676fefcc4fcf5d5fff445fcf644fcffcdffcf4ffc4",
  "dccfccfdcffc4fcfcc44cfc455dfd57ffff74fcfc56cffc455dfdf5fdfdfffffff67efe6e4cfddddfff5f4",
  "dff5fddfdd645fc4f44fd4644fc4ffcffc6f4fcc644fd5755fd5666fe6f44ff66efff4ffffff6f4fc4ecef",
  "fc676ff6e44fd47d5ffd645fc564ffcc6d5fd4ffffff4d4fe4fdcff4efcfcc4d4fc4g10/eecd4fd5ffffff",
  "fddfddcfcfcc4dfff46f6fe6cd4fc45d5fff4d5fc5efcfcce6ffe6f46fd5ecefccff6ff6ff6feec46fc4d5",
  "7fdde67fe6c56fc4eeffcfdd7fd5ffffffc47ff6e7fff6d5efc4dd7fffcfffc5e47fcc575fddf75fd5575f",
  "d5ff5ff55fffdf575fd55f5fd5777fff575fd5ffffd7575fdfdfdfdd5f5ff5777ff7f75fd75f5ff557ffd5",
  "ffffff67fff6f7fff767eff6ffeff6effffe6feff677fff767eff667eff66ffff777fff7ffffff77fffff7",
  "eff6e7eff67ffff76ffff767effec45fc4f55fd5fffffffd5ff4ef7fee645fc6555fd5667ff6ffffffecff",
  "c4755fd56fffcfeeffff67fff6f45fc4ffffff445fc5645fcc4c5fcffd5fd5444fc4ffeffecfeffc555fd5",
  "575ff5666fe644cfc46cffc455dfd5cf4fc5f66ff67f7fffe66fe65d5ffdccdfcd6f7fee545fc4f64fe444",
  "4fc4fd5ff44f4fdc777ff7555fd5666fe6555fd56cffe4555ff5dfcfcef44ff66f6fe7cf4fd45d5ff5667f",
  "e7e46fccf45ff4f44ffffcdffcff4ff5ffcffcf54ff4f55ff5f66ff6f44ff4fcfff4f77ff7ff4ff4f44ff4",
  "f76ffef44ff4fddff5fcdffdffcffc44ffc4f44fc4444fcffdfff46f6fee445fc4555fd5666fe6444fd46e",
  "ffe65f5fd55f4fc4777ff7efefefd55fd55d5ff5445fc5645fcc"]

/-- Packed bitset 10 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask10 : Nat := sunMask% [
  "455fffff5ffff45fffff7fffffffff655fff555fff6f7fff465fff6cffff55ffffcfdfff545fffeffffff4",
  "fffffd5fff445fff655fff64fff4fcfffc66fff4fdfff46ffffcecfffd75fff766fff664fff4ffffff75ff",
  "f5effffc64fff467fff6e4fff67dfff564ffff64fffcf7dfd5ffffffc4cfc4fdeff4cfcfccc4cfc4d5ffd5",
  "f6efe6c6cfc4ecffffd5dfd5cfcfc4ffffffefeff6c4cfc4dddff7d5dfd5e6ffee455fd4f54fdfddcfdcff",
  "ffff6f4fdcg12/776ff6f54ff46dfff7777ff7cfcfdccdcffc676ff6c54ff45f5ff5677ff7656fdc467fce",
  "f64fdc676feeffcffccfcffc575fdf575fdd666fee666feeffffff777fff4f4fecfffffff76feee64fcd5f",
  "5ffd465fcd666fccc45fcff44fd4c44fc4fd4ff4cf5fccc45fc4d55fd5e66ff6c44fcfecffc4d5fff5cf4f",
  "cfcccffce76fe6c44fc4df5ff7c45ff7fccfccg108/ccdfccf46fc4445fc4fd5ff5ff5fccffffff555fd56",
  "66fe6444fc46efff6ffffff4f4fc4444ff4ffffffcccfcc5d5ff5445ff5644ffc445fe4f44fef555ffffff",
  "fff6f6feecccfecdfdffd666fe7645fe66cffe4555fff4f4fe5444ff6676fe6cf4fe45d5ff5445fe5755ff",
  "df67ff4f64ff4665ff4ff4ff66f4ffc66ffff775ff5666ff6664ff66ffff4775ff5ff5ff7675ff467fff6e",
  "6fff5ff5ff5fffffd664ffc545fc4f44fe4fffffffd4ff45f5fdd446fcf555fdfeeg11/cffcc555fd54f5f",
  "c4ffffff676ff6ffffff5d5ff5445fc5744fec667ff7f67fe7cccfcdfd4ff54f4fcd446fcfddffdfffffff",
  "454fc5ecffdd755fd5g12/676fe7c44fc55d5ff5455fcf644fcd445fcff44fff444fcffdcfff4f4fcf444f",
  "cfffffff666fef444fcffcffef555fdfffffff55ffff676fefc44fcf5d5fff445fcf644fcffcdffcf4ffc4",
  "dccfccfdcff44fcfcc44cfc455dfd57ffff74fcfc56cffc455dfdf5fdfdfffffff67efe6e4cfd55dfff5f4",
  "dff5fddfdd645fc4f44fd4644fc4ffcffc6f4fcc644fd5755fd5666fe6f44ff66efff4ffffff6f4fc4ecef",
  "fc676ff6e44fd47d5ff5645fc564ffcc6d5fd4ffffff4d4fe4fd4ff4efcfcc4d4fc4g10/e64d4fd5ffffff",
  "fddfddcfcfcc4dfff46f6fe6cd4fc45d5fff4d5fc5efcfcce6ffe6f46fd5ecefccff6ff6ff6feec46fc4d5",
  "7fd5e67fe6c56fc4eeffcfd57fd5ffffffc47ff6e7fff6d56fc4dd7fffcf7fc5e47fcc575fd5f75fd5575f",
  "d5ff5ff55fffdf575fd5575fd5777fff575fd57fffd7575fdfdfdfdd5f5ff5777ff7f75fd75f5ff557ffd5",
  "ffffff67fff6f7fff767eff6ffeff6effffe6feff677fff767eff667eff66ffff777fff7ffffff77fff7f7",
  "eff6e7eff67ffff76ffff767effe445fc4f55fd5fffffffd5ff46f7fee645fc6555fd5667ff6ffffff6cff",
  "c4755fd56fffcfeeffff67fff6f45fc4ffffff445fc5645fcc445fcff55fd5444fc4ffeffecfeffc555fd5",
  "575ff5666fe6444fc46cffc4555fd54f4fc5f66ff67f7fffe66fe65d5ffdccdfcd6f7fee545fc4f64fe444",
  "4fc4fd5ff44f4fdc777ff7555fd5666fe6555fd56cffe4555ff5dfcfcef44ff6676fe7cf4fd45d5ff5667f",
  "e7646fccf45ff4f44ffffcdffcff4ff5ffcffcf54ff4f55ff5f66ff6f44ff4fcfff4f77ff7ff4ff4f44ff4",
  "f76ff6f44ff4fd5ff5fcdffdffcffc44ffc4f44fc4444fcffdfff46f6fee445fc4555fd5666fe6444fd46e",
  "ffe65f5fd55f4fc4777ff7efefefd55fd55d5ff5445fc5645fcc"]

/-- Packed bitset 11 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask11 : Nat := sunMask% [
  "6ff22e23f32af2f2ab33f33b22f22a33f33bbff32fa6ff2e77f77f66f66e33f33f2ff26ffbfaeaf6f67eb3",
  "f33ffaf22b2ef6aa66f77e3ff33b2af32afef7ee33f33bg12/bff32faeff2a26f36a66f76f37f33beeffff",
  "f6fffa76ff6fffffff2ff32a26f3aa22f33a2ff22a22ff2af6f6ee33f33b22f2fa22f22bbfff2fe6ff6e22",
  "f32a66f66ef3f33b77f77ff3f22afefefeb3f33f3bf33b26f3aa22f33a7ff33b73f3bbf3fffbf3f33b73f3",
  "3b73f33bfff33fffff7b73f33b77f7ff73f3fbf3f33ffbfbbb77f77ff3f33f7ff37bffffff73ff3b2ff2ff",
  "2ff32ffffaaf3ff33faffbaf2ff22ffff23fafff2f3ff22f6ff66f7ff77f2ff22ffff22f7ff6efbffb3f2f",
  "f22ffffaafaffbbf2ff63b6eff6efff6ee3bf7bbaefeaa3af62afff66feefffa2af62a6ef76ebbf73b2af7",
  "6fffffff7eff6fbbf7ff3bfe2a2ef7aafaff3abff33ba2f3fafafeaf73f33f22f22a22fa2afffeefa6ff2a",
  "33f33b66f66e33fb3b6ff66ffaf23af7f7ffb3f3bf6ef66ef6f7eeaafbba7fff7f76ff6ffeffef77ff7f76",
  "fe6f76fe6ffffe6ff6ff7ff6fe6f76fe6f77ff7f77g10/7ffe6ff7ff7f7efe6f76feeff6ff7fffffffb6f3",
  "2bfefaaaffffffb2f22ebaf23bbffa2fffffffb2f22affffeebffbbbb2ff2ffafaaaf6f66eb3f3ffbaf22a",
  "fefaaab2f33a2fff2aaffbaff2faaa33fb3babfaaaf2fa3abffaafa6ff2a22fa2af7ff7f33fbfbfffffff3",
  "fbfb76fe6ebbff3f2efabbbffbbb2ffb3f2ff22b26f32af6f2aa37f33b26f22a2ff26ffffaafe6ff2f26f2",
  "3b66f66effffffaefeaff6f22a76f66fb7f3bf2ef22b26ffaa26f33a2ff2ff22f3faf2f2faffffffa2f2fa",
  "22f2fabffaffaffffe22f2fa66fefe33f3fb33g10/76f6feb3f3ffaaf2fa26f2fa22f3fa6ff77ee6f77ff2",
  "f2babbfffbaafaba32f23abff23faeffbb22f6faffffff37f33bg12/76f67eb3f33faaf23a26f2ba32f3fa",
  "6ff22f6ff72ff6f2af77f33f66f32f6ef26ffff26ff6ff2f66ffff66f66f77f33f7ef32ffff37f76ff6fff",
  "f33f6eff3f66f2afffffbf2ff22e23f32af3f3bb33f3fbg12/bffaafafffaa22f6faeeffff33f33bffffff",
  "f2f32a76f66fb3fb3fffffff27f2ae22f33a2ff2fe22f32ef6f6eefbfbbf33f3ff26f36effffffa6ff2eaa",
  "faae66f67e33f3ff22f26ff2f23e76f66eb3f33ffaf22eb7f3bf22f33e2ff22b2af3fafaf3aa3bf3bb2af2",
  "2a2af2fabff22faeff2a2af32a6ef66f3bffbfaafaaffaf2fafef66efbf37f2af2aaaffaaa2af37f3ff2fb",
  "32f32bf6f2abffffffbbfaab3ff22fffffffb6ff7fffffff77f66f77f77fbafaaffafaabf6f66ff3f33f3a",
  "f22f36f6abf6f77f2ff62aaafbaafff3aa33f33b22f32a22f22abff33fe6ff6fffffff66f6eeffffff22f2",
  "2ff2fa2affffffb3f33faafaaa26f2af22f33fafffaf26ffaff6ffaf37ff7f6eff2f26ff2fbfff2fffffff",
  "aeffbf66ff6f37ff3f26ff2ffeffaf76ff6fb7ff3f2eff6f26ffaf26g115/3ff32f3ffffffff33f3ff2ffb",
  "ff62f3fffff7ffa6ffff36f3fff6f7ff33ffff23f3fffafbfffeffffbff3ff2fffff36f3ff2af3ff6ff2ab",
  "62f7eafafaaf73f3bb76f6ee66f6eefffaafffffff73f3fb66f6ee7ff7fffffffff2f2ae7ff6eef3f3bf6e",
  "f2ba66f6aae2f3baffffff7ffb3bfafaaa3bff3b2afa2a6afa2abffe2faeffff2afa2a6ffe6e3bfb3bffff",
  "fffafa2afefe6fbbfb7f2afa2a6effee3bfb3b"]

/-- Packed bitset 12 in the quad geo2r05pos x certificate. -/
noncomputable def certificateQuadGeo2R05PosXMask12 : Nat := sunMask% [
  "6ff22e23f32af2f2ab33f33b22f22a33f33bbff32fa6ff2e77f77f66f66e33f33f2ff26ffbfaea76f67eb3",
  "f33ffaf22b26f6aa66f77e3ff33b22f32af6f7ee33f33bg12/bff32fa6ff2a26f36a66f76f37f33beeffff",
  "f6fffa76ff6fffffff2ff32a26f3aa22f33a2ff22a22ff2af6f6ee33f33b22f2fa22f22bbfff2fe6ff6e22",
  "f32a66f66ef3f33b77f77ff3f22afefefeb3f33f3bf33b26f3aa22f33a7ff33b73f33bf3fffb73f33b73f3",
  "3b73f33bfff33ff7ff7b73f33b77f7ff73f3fbf3f33ffbfbbb77f77ff3f33f7ff37bffffff73ff3b2ff2ff",
  "2ff32ffffaaf3ff33faffbaf2ff22ffff23fafff2f3ff22f6ff66f7ff77f2ff22ffff22f7ff66fbff33f2f",
  "f22ffffaafaffbbf2ff63b6eff6efff6ee3bf73baefeaa3af62afff66feefffa2af62a6ef76e3bf73b2af7",
  "6fffffff7eff6fbbf7ff3bf62a2ef7aafaf73a3ff33b22f3fafafeaf73f33f22f22a22f22afffeefa6ff2a",
  "33f33b66f66e33f33b6ff66ff2f23af7f7ffb3f33f6ef66ef6f7eeaafbba7fff7f76ff6ffeffef77ff7f76",
  "fe6f76fe6ffffe6ff6ff7ff6fe6f76fe6f77ff7f77ff7fffffff7ffe6ff7ff7f7efe6f76feeff6ff7fffff",
  "ffb6f32bfefaaaffffffb2f22eb2f23bbff22fffffffb2f22affff6ebffbbbb2ff2ffafaaaf6f66eb3f3ff",
  "baf22afefaaab2f33a2fff2aaffbaff2faaa33fb3babfaaaf2fa3abffa2fa6ff2a22fa2af7ff7f33fbfbff",
  "fffff3fbfb76fe6eb3ff3f2efa3bbffbbb2ffb3f2ff22b26f32af6f2aa37f33b26f22a2ff26ffffaafe6ff",
  "2f26f23b66f66effffffaefeaff6f22a76f66fb7f33f2ef22b26ffaa26f33a2ff2ff22f3faf2f2faffffff",
  "22f2fa22f2fabffaffaffffe22f2fa66f6fe33f3fb33g10/76f6feb3f3ff2af2fa26f2fa22f3fa6ff77e66",
  "f77ff2f2babbfffbaafaba32f23abff23faeffbb22f6faffffff37f33bg12/76f67eb3f33f2af23a26f2ba",
  "32f3fa6ff22f6ff72ff6f2af77f33f66f32f66f26ffff26ff6ff2f66ffff66f66f77f33f76f32ffff37f76",
  "ff6ffff33f6eff3f66f2afffffbf2ff22e23f32af3f3bb33f3fbg12/bff22fafffaa22f6faeeffff33f33b",
  "fffffff2f32a76f66fb3f33fffffff27f2ae22f33a2ff2fe22f32ef6f6eefbfbbf33f3ff26f36effffffa6",
  "ff2eaafaae66f67e33f3ff22f26ff2f23e76f66eb3f33ffaf22e37f3bf22f33e2ff22b2af3fafaf3aa3bf3",
  "3b2af22a2af2fabff22faeff2a2af32a6ef66f3bff3faafaaffaf2fa7ef66efbf37f2af2aaaffaaa2af37f",
  "3ff2fb32f32bf6f2abffffffbbfaab3ff22fffffffb6ff7fffffff77f66f77f77fbafaaffafaab76f66ff3",
  "f33f3af22f36f6ab76f77f2ff62aaafbaafff3aa33f33b22f32a22f22abff33fe6ff6fffffff66f66effff",
  "ff22f22ff2f22affffffb3f33faafaaa26f2af22f33fafffaf26ff2ff6ffaf37ff7f66ff2f26ff2fbfff2f",
  "ffffffaeffbf66ff6f37ff3f26ff2ffeffaf76ff6fb7ff3f2eff6f26ffaf26g115/3ff32f3ffffffff33f3",
  "ff2ff3ff62f3fffff7ffa6ffff36f3fff6f7ff33ffff23f3fffafbfffeffffbff3ff2fffff36f3ff22f3ff",
  "6ff2ab62f7eafafaaf73f3bb76f6ee66f6eefffaafffffff73f3fb66f6ee77f7fffffffff2f2ae7ff6eef3",
  "f3bf6ef2ba66f6aa62f3baffffff7ffb3bfafaaa3bff3b2afa2a6afa2abffe2faeffff2afa2a6ffe6e3bfb",
  "3bfffffffafa2afefe6fbbfb7f2afa2a6effee3bfb3b"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2592/"])
private noncomputable def m2 : Nat := certificateQuadGeo2R05PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo2R05PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R05PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R05PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R05PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R05PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R05PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R05PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R05PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := (sunMask% ["g2592/"])
private noncomputable def m13 : Nat := (sunMask% ["g2592/"])
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := certificateQuadGeo2R05PosXMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo2R05PosXMask10
private noncomputable def m16 : Nat := (sunMask% ["g2592/"])
private noncomputable def m17 : Nat := (sunMask% ["g2592/"])
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := (sunMask% ["g2592/"])
private noncomputable def m20 : Nat := certificateQuadGeo2R05PosXMask11
private noncomputable def m20c0 : Nat := certificateQuadGeo2R05PosXMask12
private noncomputable def m21 : Nat := (sunMask% ["g2592/"])
private noncomputable def m22 : Nat := (sunMask% ["g2592/"])
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [6796]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 24 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [59098, 44104, 6855, 16869, 117521, 16979, 16940, 7000, 225218, 25066, 64959, 40765, 163655,
    409, 6922, 178296, 78550, 29572, 79682, 22686, 68333, 44223, 68988, 17280, 207070, 22888,
    40266, 220844, 78015, 50826, 31789, 87640, 201939, 210785, 22630, 25279, 17510, 7521, 90872,
    34223, 141245, 184600, 234477, 7412, 22559, 113158, 180172, 68458, 137780, 247462, 50973,
    173983, 23170, 172811, 22841, 44944, 175815, 805, 45604, 134422, 24247, 126830, 117596, 837,
    86208, 208776, 23242, 24354, 65155, 18177, 193592, 60762, 189150, 176609, 233188, 154598,
    59907, 41164, 170070, 60292, 164150, 105828, 86039, 44821, 17981, 17583, 18251, 25401, 17633,
    134175, 8097, 7891, 17993, 1243, 100404, 18394, 64273, 91843, 29183, 34125, 1370, 78632,
    96211, 25697, 178363, 77145, 151138, 115312, 19831, 146709, 24667, 213245, 34815, 60521,
    11531, 106449, 10460, 203165, 18729, 170692, 53308, 159503, 122149, 2562, 42058, 10743, 24483,
    42770, 1852, 77966, 18978, 192476, 51690, 227416, 195468, 42560, 51999, 1971, 206439, 32093,
    66327, 164444, 2238, 41249, 71197, 213093, 9199, 125573, 96282, 158982, 45460, 105944, 84495,
    40645, 46679, 207213, 136757, 32167, 81764, 118467, 200104, 155500, 81853, 26641, 11830,
    81242, 47534, 185167, 129713, 30176, 18741, 175965, 60637, 160454, 202062, 35648, 64572,
    18816, 138270, 11695, 92511, 173219, 155427, 67088, 82600, 146462, 141314, 246350, 45647,
    158507, 101699, 198798, 68362, 66305, 222646, 60900, 212466, 169564, 97999, 108942, 69452,
    38977, 2989, 3721, 73343, 92116, 138534, 106680, 71212, 108621, 106734, 9216, 105850, 89784,
    170383, 125643, 163769, 170397, 96470, 220548, 102725, 140380, 66816, 9357, 178446, 170720,
    84705, 32259, 247477, 9930, 90756, 52626, 46138, 77301, 26157, 77331, 82267, 84941, 193246,
    11095, 152031, 114418, 109264, 2353, 120079, 10046, 86087, 136880, 35782, 174039, 176872,
    35809, 69327, 68648, 100495, 118521, 180832, 74041, 23143, 53273, 176686, 10711, 81111,
    162377, 66664, 222532, 150298, 29782, 168448, 174601, 18562, 163735, 242756, 81057, 138445,
    73860, 203503, 92749, 185453, 12130, 255942, 187979, 155256, 209602, 12248, 190370, 253171,
    245168, 246397, 70822, 78140, 197753, 251125, 185516, 74595, 242840, 109701, 138652, 262118,
    190444, 88438, 35982, 135044, 31395, 142510, 4285, 109803, 103511, 138828, 209208, 167460,
    110127, 65643, 246455, 185793, 190689, 62401, 207737, 114716, 219490, 114728, 74770, 86904,
    83236, 215168, 13305, 74870, 193490, 103638, 246509, 4883, 262133, 83465, 87535, 219562,
    185920, 222827, 36643, 78170, 204352, 69886, 116422, 244075, 159234, 246587, 235682, 190893,
    112882, 212153, 96969, 165629, 262154, 143248, 118902, 226515, 93525, 228896, 119461, 193517,
    171399, 225876, 108265, 20972, 65668, 230798, 241678, 202459, 261266, 94048, 107441, 256229,
    229193, 246622, 231472, 250592, 246632, 244352, 248317, 99977, 177548, 37296, 259045, 223181,
    75429, 234717, 246654, 68897, 56650, 99132, 75539, 243164, 112677, 5783, 225111, 262172,
    246052, 166115, 197198, 181688, 132187, 97121, 14938, 132226, 156990, 37419, 104547, 14987,
    171877, 48950, 98512, 111559, 225234, 181854, 63307, 126463, 181895, 208431, 262188, 212062,
    104968, 94947, 64848, 6505, 246812, 154035, 124098, 246827, 246839, 247436, 246178, 257226,
    105074, 63423, 57634, 98087, 189454, 186806, 67710, 154252, 87042, 133049, 63465, 99214,
    87083, 191791, 246866, 133101, 248563, 133129, 246887]
private theorem eq2c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [234741, 77776, 95202, 189470, 240084, 49581, 196485, 161758, 234032, 205253, 186860, 57844,
    135648, 133339, 182848, 85454, 133361, 89029, 83728, 191831, 230262, 189020, 245696, 77855,
    240816, 199863, 155071, 189499, 76273, 15938, 15964, 150231, 49762, 15973, 145244, 246930,
    253296, 255642, 129230, 166955, 259292, 200020, 246974, 210755, 133838, 182191, 246980,
    214247, 105693, 222037, 247276, 242223, 247006, 145372, 84144, 247012, 247038, 124670, 196806,
    50105, 85612, 150348, 77873, 22174, 226293, 38470, 16781, 208727, 238527, 59053]
private theorem eq2c450 : m2c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [22, 16804, 149840, 59150, 63904, 22485, 95831, 17038, 105808, 50390, 31300, 179024, 59250,
    43930, 31208, 24228, 43462, 40887, 235525, 69181, 59935, 192253, 18285, 8303, 108863, 28455,
    71000, 193034, 28437, 113596, 211166, 72944, 40610, 51448, 41034, 164197, 91863, 25531, 24297,
    45002, 22936, 31492, 7788, 66273, 41139, 70750, 18230, 1032, 38584, 19598, 69071, 68012,
    129261, 211005, 65299, 46394, 44904, 84621, 7478, 44841, 168831, 7243, 1172, 127160, 60022,
    8456, 61322, 121136, 129507, 29233, 1487, 34690, 200145, 51501, 201137, 117618, 1580, 96247,
    91947, 46422, 180803, 217369, 53509, 154670, 183040, 26497, 46500, 66379, 92244, 60470,
    217321, 23060, 164502, 189270, 60532, 40567, 149897, 187396, 32676, 34913, 176258, 217186,
    228146, 99730, 74336, 151271, 78122, 54234, 211327, 126988, 145534, 112457, 4124, 165100,
    92540, 51337, 38715, 45048, 60260, 31354, 164214, 81485, 25919, 178305, 182227, 127536,
    113867, 77219, 66108, 42588, 2967, 68098, 92190, 2302, 8905, 45437, 45957, 70752, 98258,
    184743, 155237, 170476, 198364, 40054, 213141, 158999, 19236, 201310, 170494, 187414, 183785,
    80901, 147591, 52551, 23080, 184797, 46728, 19882, 184831, 226618, 157365, 24751, 243714,
    176494, 11675, 96372, 213057, 102652, 24816, 159639, 160139, 12986, 193166, 20757, 83380,
    261125, 138937, 23692, 237719, 181586, 72062, 236876, 184043, 161184, 171688, 224799, 180661,
    5733, 161395, 21515, 211997, 123978, 70069, 207159, 247289, 144673, 6512, 216732, 6681,
    111710, 212722, 247240, 238246, 206845, 30779, 241386, 133805, 187190, 38288, 223796, 58772,
    43386, 234376, 80649, 145407, 50120, 135828, 84287, 39766, 163094, 167074]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [30845, 70287, 22217, 77899, 78565, 238663, 77, 25039, 25082, 167140, 34254, 218956, 134078,
    31852, 70714, 25248, 63854, 17204, 25548, 73150, 51965, 66703, 93421, 96915, 81648, 18926,
    174444, 7986, 96058, 78884, 136805, 71159, 164482, 86320, 92282, 24424, 96191, 8974, 125679,
    152013, 225660, 121437, 185221, 155218, 150590, 18773, 70479, 88028, 34939, 54315, 2625,
    32736, 74720, 207218, 246203, 55583, 221024, 185854, 90493, 257129, 245520, 248946, 214276,
    124578, 260064, 151510]
private theorem eq4 : m3 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [63758, 197484, 6847, 97485, 44141, 22335, 22540, 7106, 120516, 28554, 127343, 33601, 158470,
    16888, 22511, 137409, 29366, 135880, 17427, 7585, 796, 28734, 65018, 17076, 59846, 124916,
    43477, 25383, 164130, 7200, 45266, 65960, 7846, 17756, 156743, 184997, 51475, 28072, 96202,
    184689, 1052, 81437, 44974, 895, 1058, 24533, 33687, 1280, 84463, 86161, 155441, 51965, 9647,
    66703, 127731, 43611, 201313, 149289, 180251, 149321, 207385, 175912, 222667, 45946, 140512,
    99488, 203728, 127726, 86770, 109501, 73672, 18798, 66606, 122142, 81102, 176764, 112446,
    185264, 206000, 12086, 147843, 90748, 240444, 247351, 128670, 233317, 94077, 106473, 186715,
    221295]
private theorem eq5 : m3 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [70287, 197484, 97485, 77, 22335, 23996, 120516, 29121, 158470, 31772, 25082, 70693, 59153,
    7511, 25039, 16888, 22511, 34254, 63854, 29667, 64137, 212449, 17076, 43477, 189697, 59846,
    81437, 141751, 118419, 96058, 45266, 17927, 207385, 140512, 71224, 96202, 184689, 60223,
    45115, 192265, 1052, 1058, 24529, 91800, 174444, 65960, 17756, 23254, 184473, 71159, 156743,
    172855, 175912, 141362, 86430, 151535, 96191, 35143, 127726, 66606, 122142, 128652, 35227,
    90748, 247351, 183125, 221024, 128670, 150638, 233317, 245647, 153268, 232048, 223060, 37190,
    211620, 247390, 214276, 203824]
private theorem eq6 : m3 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [30845, 63758, 6847, 44141, 25039, 110, 28554, 39779, 16888, 126, 167140, 168359, 76879, 170037,
    77, 158470, 137409, 218956, 25252, 238961, 137719, 65018, 59471, 25383, 50739, 124916, 895,
    66129, 29525, 17756, 78884, 29701, 222667, 122142, 2662, 51475, 28072, 65933, 38619, 167321,
    44974, 45194, 18926, 33683, 1280, 45266, 7846, 120884, 31687, 136805, 184997, 25653, 45904,
    45946, 152172, 40673, 121437, 140512, 24754, 214757, 66606, 128825, 185264, 90748, 207218,
    62380, 240444, 244189, 247351, 233317, 13495, 33126, 139676, 57538, 238854, 98660, 139862,
    134018, 151510]
private theorem eq7 : m3 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [22253, 179087, 22262, 63732, 6847, 97485, 22485, 95831, 22511, 137409, 158470, 16888, 50462,
    33996, 80687, 44253, 59339, 167833, 50390, 31300, 7065, 81323, 22540, 7106, 43930, 188254,
    31420, 31208, 50443, 44409, 120516, 65018, 17076, 28554, 127343, 33601, 7399, 213122, 179145,
    134092, 17427, 7585, 163924, 50815, 72726, 44605, 29366, 135880, 17443, 164077, 59587, 34289,
    18277, 8295, 134127, 64173, 72780, 179106, 28667, 164229, 50534, 38619, 192265, 31988, 1052,
    44974, 19594, 68008, 81443, 69405, 59670, 728, 7738, 28072, 96202, 28936, 43477, 1032, 38586,
    25383, 108769, 114280, 129322, 60275, 25463, 51001, 184419, 180109, 25531, 24297, 164130,
    7200, 45124, 24533, 91654, 33687, 45266, 17756, 170476, 170494, 40567, 149897, 198334, 159804,
    20003, 71459, 136545, 79825, 102584, 107398, 65844, 1126, 69071, 7478, 129261, 1172, 120892,
    23262, 163696, 207385, 52452, 113859, 192498, 222667, 66790, 8897, 45974, 201332, 155417,
    70771, 29649, 19227, 40054, 221019, 19236, 151535, 125337, 40673, 184797, 151751, 8977, 19269,
    246323, 184831, 9886, 201159, 100454, 82206, 84913, 207413, 87852, 52229, 3172, 172947,
    228172, 52791, 24779, 108564, 35155, 175982, 71656, 76981, 122397, 79076, 121680, 216858,
    183223, 79605, 31492, 18230, 29479, 81485, 50560, 44841, 18912, 174434, 7243, 45170, 25919,
    77125, 84463, 86161, 51942, 178305, 8693, 182227, 151972, 51515, 255991, 2791, 61381, 64389,
    9072, 1580, 164519, 1620, 69434, 115196, 170303, 42588, 28133, 154670, 214386, 150533, 201878,
    136093, 184898, 31716, 92190, 138071, 121342, 220604, 183539, 137873, 91440, 174475, 32135,
    213141, 184770, 76969, 147589, 170357, 92332, 134348, 162766, 174270, 125679, 152013, 101091,
    86623, 207109, 114397, 251007, 192408, 194743, 140469, 81810, 184497, 47384, 151175, 113396,
    78976, 92631, 87825, 3131, 88081, 157311, 192426, 225045, 10058, 26707, 211264, 46957, 52263,
    136645, 214818, 142389, 26198, 32676, 140512, 24751, 211005, 203728, 176268, 185063, 109501,
    35191, 151271, 122142, 78122, 213057, 65299, 54569, 112446, 112461, 147843, 99769, 4114,
    147460, 213306, 114626, 116004, 114650, 236636, 29298, 120204, 99096, 171378, 212373, 247150,
    147436, 185984, 241910, 207041, 111017, 203251, 131692, 48492, 56542, 56556, 30525, 123459,
    117042, 212650, 21515, 197948, 67558, 242998, 225163, 171836, 197662, 27548, 186494, 243810,
    15422, 189404, 128369, 237999, 172096, 247289, 153976, 49156, 70147, 180683, 119169, 257246,
    250673, 133160, 237195, 213969, 214007, 76239, 233017, 215539, 226165, 262202, 76508, 87310,
    262213, 58772, 237558, 220284, 160295, 163094]
private theorem eq8 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22, 16804, 63758, 197484, 44141, 22335, 140278, 17796, 51448, 41034, 65786, 167684, 51475,
    184689, 7788, 70750, 175912, 66108, 73508, 2302, 45946, 108102, 236876, 221074, 94848, 111710]
private theorem eq9 : m8 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [6796]
private theorem eq10 : m8 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6796]
private theorem eq11 : m8 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [6798]
private theorem eq12 : m8 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [6796]
private theorem eq13 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6798]
private theorem eq14 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, -3, -1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [70287, 59098, 33949, 29121, 39831, 63906, 23996, 22288, 31772, 188285, 28455, 86134, 25082,
    22511, 59153, 25060, 7065, 59339, 59414, 70602, 419, 63850, 7158, 84409, 463, 78656, 150984,
    34254, 7511, 40887, 208762, 68443, 90678, 29493, 64137, 234477, 78001, 50826, 28522, 7138,
    40466, 207011, 17600, 68033, 107188, 80775, 101617, 31852, 17791, 24523, 184652, 164214,
    174444, 25919, 17633, 113040, 69181, 192253, 40459, 81417, 189847, 175866, 7788, 117546,
    164252, 17927, 18285, 22903, 31492, 46394, 210064, 24247, 45115, 66273, 22841, 84472, 189826,
    126830, 28630, 86070, 91713, 96058, 84499, 44908, 1052, 34586, 84621, 101943, 45090, 141751,
    170070, 168831, 68012, 25531, 38584, 125094, 168975, 150296, 29247, 151972, 192476, 207096,
    220849, 127777, 42574, 43638, 203856, 180803, 168840, 108938, 121742, 42198, 77952, 136577,
    159774, 51690, 8723, 117618, 212342, 128834, 70856, 192492, 2019, 100802, 174603, 222646,
    28133, 159114, 2179, 60470, 217321, 169503, 23060, 39918, 184743, 200185, 206448, 174680,
    183785, 155855, 86442, 156608, 32167, 77145, 218657, 9624, 163689, 179974, 172855, 68362,
    156734, 130261, 145503, 187711, 77076, 125138, 146709, 39930, 219103, 155237, 52496, 203991,
    86430, 170357, 163769, 172840, 128948, 152013, 60567, 61577, 242758, 61618, 251007, 154693,
    69524, 174543, 138449, 147906, 66438, 79729, 92630, 26251, 11359, 96364, 61946, 64540, 129713,
    226618, 198925, 11581, 100880, 53343, 54234, 11748, 2625, 101865, 130153, 246342, 18932,
    180476, 119863, 53553, 66379, 158982, 164502, 84703, 141383, 174666, 26603, 19865, 125643,
    51863, 23080, 92217, 19932, 176837, 80928, 99542, 81230, 114397, 90935, 198818, 20094, 174022,
    77329, 11058, 35357, 216064, 118483, 136888, 89923, 35411, 115538, 70903, 147676, 115713,
    81990, 61178, 85011, 52314, 61817, 195177, 35855, 18685, 2503, 61966, 32640, 87995, 88173,
    155863, 35143, 18773, 88275, 3613, 82100, 113503, 81102, 128652, 81111, 29894, 2642, 82150,
    90749, 70752, 170383, 92332, 73542, 149899, 101678, 170720, 190302, 52626, 84881, 147889,
    185360, 109272, 3140, 100470, 198899, 35403, 11151, 35782, 129652, 192605, 73862, 217117,
    30140, 102885, 224374, 155218, 122076, 109463, 10460, 203161, 160452, 34913, 35648, 65577,
    71224, 151271, 96372, 3597, 151283, 10757, 40806, 32736, 26340, 213320, 231229, 170790,
    187979, 240960, 142433, 12227, 232997, 246397, 157520, 157548, 184535, 78140, 183830, 257484,
    188345, 152308, 248147, 247757, 109697, 245206, 235320, 12475, 118372, 4285, 231358, 259994,
    188380, 130599, 247777, 185577, 242023, 231373, 4584, 253046, 122521, 159209, 237102, 31114,
    254307, 237109, 146600, 227585, 83117, 90377, 71944, 252474, 255664, 247853, 88667, 159919,
    4815, 122574, 74720, 20697, 247074, 240422, 162423, 219490, 247347, 165515, 241899, 85338,
    221024, 149913, 150638, 255525, 85800, 36653, 83546, 122853, 165606, 257129, 243462, 178643,
    249907, 207793, 199217, 237362, 188937, 232449, 143248, 236383, 182576, 247132, 80132, 231446,
    93525, 13795, 55759, 247860, 255718, 185984, 197871, 255562, 157885, 36780, 206083, 247874,
    131424, 96997, 259660, 183399, 131471, 211429, 5413, 165821, 224093, 208974, 135349, 21280,
    207968, 126209, 206138, 247947, 236407, 241674, 227124, 37169, 223060, 116942, 32911, 153339,
    184043, 171642, 165999, 211585, 182686, 249114, 249574, 244991, 247390, 171688, 247401,
    120242, 163871, 191263, 14519, 62774, 262237, 68897, 99132, 247547]
private theorem eq15c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [213910, 253958, 151463, 205977, 87008, 105129, 249273, 198623, 88987, 77776, 214007, 33324,
    63510, 57803, 251598, 218222, 70208, 166844, 224272, 173598, 161966, 262255, 248068, 206228,
    248084, 145244, 151779, 255408, 246930, 220751, 206822, 200001, 129230, 146402, 251389,
    176227, 214276, 133876, 76700, 147405, 50034, 187225, 80641, 124670, 89572, 241165, 232730,
    260064, 95704, 59004, 167074, 59049]
private theorem eq15c450 : m15c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1) (c15c0
  ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat := [6796]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, 3, -1) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [6796]
private theorem eq17 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, 1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [6796]
private theorem eq18 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, 3, -3) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [6796]
private theorem eq19 : m15 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [30845, 44104, 16847, 39779, 28405, 63904, 110, 29346, 126, 7039, 28437, 221316, 76879, 6998,
    167140, 137409, 167833, 81323, 22724, 30920, 176241, 25252, 184562, 67997, 29465, 17268,
    68442, 218956, 170037, 235525, 223576, 150985, 200664, 90903, 137719, 22559, 31779, 87640,
    164036, 188720, 44750, 8221, 184732, 149971, 72998, 134064, 8339, 31477, 17742, 60260, 115177,
    38733, 81485, 18926, 134175, 108863, 59935, 184674, 60201, 78615, 25333, 128600, 70750, 17812,
    84830, 51317, 8303, 29701, 44904, 18230, 837, 17650, 172811, 41139, 167321, 41014, 43808,
    117596, 71108, 33748, 23187, 78884, 18305, 46398, 44974, 96408, 168831, 68085, 50720, 29525,
    19598, 84621, 60292, 24297, 1034, 34621, 18932, 66666, 51942, 119375, 71382, 18978, 201137,
    180115, 214788, 164444, 45762, 26497, 60986, 71208, 91436, 1852, 41204, 250051, 146444,
    164321, 227416, 225140, 183040, 182378, 68608, 24414, 60961, 129584, 138071, 163733, 106680,
    46609, 64440, 66379, 92244, 81613, 155237, 46028, 164502, 151986, 109227, 18621, 92338,
    101016, 52551, 73542, 136757, 178363, 60795, 78826, 203475, 8740, 25653, 217336, 92116, 73805,
    189953, 163723, 198742, 168032, 19831, 60501, 41266, 184743, 203773, 79592, 152172, 32135,
    73366, 30010, 125643, 125679, 35371, 84965, 35415, 96614, 66448, 73860, 46957, 52765, 142388,
    93235, 52804, 195408, 105955, 10169, 11917, 190270, 196888, 74302, 187396, 10506, 70479,
    18824, 183589, 10583, 96372, 11695, 142035, 88275, 115678, 32765, 125094, 109214, 137989,
    45460, 217321, 195347, 38845, 23060, 23432, 198213, 187412, 8617, 163769, 183243, 9337, 42667,
    26066, 9841, 10927, 9856, 182401, 52634, 154689, 74229, 47424, 32275, 93198, 101175, 183294,
    96564, 100418, 69308, 26176, 187941, 157311, 61156, 35811, 178380, 96676, 108968, 3288, 42673,
    3303, 175307, 214739, 2449, 46261, 160108, 184076, 96847, 164825, 149466, 125363, 198925,
    99488, 108673, 24754, 134812, 53273, 93400, 66607, 82516, 226489, 128825, 54315, 98258, 40565,
    174680, 174270, 170397, 80013, 233928, 66842, 178438, 9405, 52601, 242756, 90756, 190294,
    192575, 30048, 10046, 136880, 129660, 77379, 66467, 134754, 19343, 3790, 170599, 151188,
    226618, 122077, 30195, 64555, 150590, 180920, 74106, 88028, 151282, 2562, 41577, 24487,
    211327, 216343, 82600, 112457, 2662, 146462, 237453, 74419, 237290, 187983, 253171, 198954,
    228252, 256984, 54729, 231338, 82756, 152243, 12345, 185479, 106831, 85209, 188354, 62264,
    160067, 225766, 109701, 138638, 165165, 82799, 180217, 54932, 35982, 31395, 117995, 109746,
    180062, 82834, 62343, 193147, 242852, 122411, 190490, 39361, 195720, 136428, 214899, 130714,
    248731, 232767, 122495, 248743, 4557, 248765, 249449, 162792, 148146, 171066, 71868, 207218,
    206907, 248807, 165434, 62380, 62415, 184119, 79208, 246203, 138900, 187467, 185854, 256384,
    120164, 165593, 233313, 204352, 138981, 233337, 232440, 48689, 234248, 224865, 220689, 148526,
    219804, 75504, 14846, 217927, 231112, 196271, 204927, 48861, 182701, 75601, 197198, 56911,
    189319, 232860, 181697, 30558, 178882, 148600, 114986, 37419, 235048, 168202, 226045, 186494,
    112733, 224919, 100021, 179627, 148707, 123719, 221788, 223218, 213859, 15199, 248914, 114949,
    15225, 75800, 57300, 75848, 63313, 248939, 123978, 139676, 191549, 33901, 199712, 262271,
    216004, 124037, 212062, 94947, 246808, 216986, 139862, 253939, 49256, 6681, 212108, 179661,
    166493, 212121, 178956, 119123, 173861]
private theorem eq20c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [161780, 162648, 258861, 220507, 262274, 87159, 137357, 133387, 178078, 226165, 49762, 254121,
    197689, 178964, 254608, 105402, 166734, 163072, 155678, 173552, 124321, 30758, 39606, 133536,
    231210, 252320, 58575, 58631, 259292, 30771, 133766, 237032, 58735, 89450, 248946, 38288,
    240224, 242219, 196753, 162146, 247006, 84113, 145372, 84144, 196783, 146520, 90608, 175537,
    255359, 124814, 196854, 151510]
private theorem eq20c450 : m20c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat := [6798]
private theorem eq21 : m20 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [6798]
private theorem eq22 : m20 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, -3, 1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [6798]
private theorem eq23 : m20 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, -1, 1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [6798]
private theorem eq24 : m20 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (4, -3, 3) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 23 dirs17 dirs23 (2,5,5) (2,1,1) (0,1,1) R05.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,5,5) (8,-1,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,5,5) (8,-3,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,5,5) (8,-1,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,5,5) (8,-3,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done3 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,-1,-1) (0,1,1) R05.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,5,5) (8,-5,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,5,5) (8,-7,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,5,5) (8,-5,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,5,5) (8,-7,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,-3,-3) (0,1,1) R05.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,-1,-3) (0,1,1) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,-3,-1) (0,1,1) R05.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done2 : Certified 17 23 dirs17 dirs23 (2,5,5) (2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,3,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,1,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,3,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,1,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,5,5) (2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done17
    done18 done19
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,-1,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,-3,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,-1,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,5,5) (4,-3,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,5,5) (2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done20

theorem complete : Certified 17 23 dirs17 dirs23 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo2.R05.PosX
