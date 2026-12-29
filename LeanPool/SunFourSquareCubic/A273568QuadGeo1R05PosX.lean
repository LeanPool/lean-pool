/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R05Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R05.PosX
/-- Packed bitset 0 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask0 : Nat := sunMask% [
  "fff2ef2ffa69fffb723ff37f7ff3ffaff361dff378cff264cff67e4ff6620ff2611ff3762ffa688ffaef1f",
  "f271fff3600ffa6f0ff2e5fffffffff2f9fffbf3fff3fffff7fffff3f3fff3f1fff2f5fff6fbfffbf1fff3",
  "f1fff2f3fff2f1fff2fffff2f1fffff9fffafffff2f0fff24f0ff24bfffb7fffffff1ffbda2ff36f4fff50",
  "cff24ccffedb0ff24ffffff88ffac00ff2510ff24f9fffd7fff7600ffa400ff6c0fff24f8ffa41fffb52af",
  "f37fdff7dffffff8cffb50cff244eff65afff2409ff240cff242aff2608ff26f9ff251fff3c88ffa6f9fff",
  "cfffff4f3fffffffff7f5fff5f9fffdf3fff6f5fff5fdfffdfffff5f1fff4f1fff5f5fff4f1fff4f1fff4f",
  "1fffffffff4fffff4f9fffc4fff6cf0ffe47ffff5b1ff75f9ff7da2ff7654ff752eff66cfff65a8ff6404f",
  "f6446ff6c11ff7588ffecf1ff651fff740fffe400ff6c8fff2cf0ff24bfffb7a8ff3df1ff3de2ff36c4ff7",
  "5fcff24ffffffa0ff2490ff24c4ff64a0ff2480ff64f1ffa59fff349fffaf88ff6c0fff24f0ff241fffbd2",
  "fff3ffdff7daaffbeffffff0dff244cff65a0ff24ffffff00ff3488ffac01ff24f7ff679fffbf00ffa600f",
  "f2cffffecffffaedffffdfffffffbffbfaaffbg11/bfccfffdfffffd88ffacf8ffac8fffacffffacfbffaf",
  "dffffc98ffec89ffaeffffbcf8fffc9ffffdecfffdfffffffbffbf8cfffd8dfffcccffffa8ffbca8ffbc88",
  "ffbc89ffbc88ffbcf9ffbd9ffffc88ffbcc8ffbc8fffafffffadffffffa8ffbff9ffbfaaffffaeffbf8cff",
  "addffffdb8ffaf8cffad98ffad88ffad88ffadf9ffaf9fffbd8affad88ffadffff26ffff64ffffb5ffff75",
  "ffff3dffff36ffff37ffff35ffff65ffff35g10/24ffff24ffff24ffff25ffff34ffffaffffffcg108/4ff",
  "f25f1ff279fffb531ff35f1ff3de7ff7f05fffd0dff2f4dff65a1ff2589ffbd01ff2701fff5fffffffbfff",
  "fbfff3701ffa501ff2dg108/0fffa6f0ffe43fffb7fffffff3ffbffffffff4ffb5ffffff6effe7a2ffa400",
  "ffa500ffa400ffb610ffa4ffffff1fffb500ffafffffff1fff74f2ff341fffb530ffbff9ff3db2ff3615ff",
  "351cff347efff7b0fff498ffbd10ff3f10ff74fffffffdff75dfffff10ffb410ff3cfffffff6ff2f3fffbf",
  "fffffff7ff3fa6ff3ea6ff3f2fff2effffffb7ff3fffffff26ff2e26ff2eg10/af7fff3eaeffae77ff3f0f",
  "ff2ef0ff6c5ffffd2fff3df5ff7de6ff7effffff4cff2cg12/00ff3c00ff6d00ff2c01ff2cf1ff3dg12/00",
  "fffc6ffff4ffffff7ffff56cfff5f5fffdg12/7dfff56cffe5f4ffe4ffffff64ffe464ffe4fffffff7ffe5",
  "fffffc77fff5ecffec"]

/-- Packed bitset 1 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask1 : Nat := sunMask% [
  "g216/1ffffff4ffffbg12/5fffff6fffff4ffff1g11/b6g11/cffff55fffffdg22/16ffff4g11/1fffff2a",
  "fffffdg10/8effff1dg16/19ffff1cffff2fffff39g16/88fffff9g227/2ffffbfffffe8fffff1g10/c4g1",
  "6/b1ffff91fffff4ffffa1ffff95g16/9fffff88ffff2ffffff1ffff3fffff2ffffffdg16/6dffff6fffff",
  "f1g10/33ffffafffffbg17/61g70/99g34/ddffffbbg16/9fffffeg23/9g11/bg11/9fffffafffff9g23/d",
  "g30/9g11/efffffdg11/9g11/cfffff9fffff9g17/bg226/4ffffff1ffff9fffff31fffffbfffff7ffff05",
  "ffff0dffff6ffffff1g11/1ffff73g23/1ffff27g112/8g11/bg35/eeffffeeffffb9ffff98ffff89ffffd",
  "dg28/1ffffff2ffffdfffff30fffff9fffff6ffff15ffff1fffff7fffffb0g10/57ffff1g23/74ffff1g12",
  "/6ffffbg12/7fffff6ffffaeffff2g11/b7g10/b6ffffag23/aeffff77g11/8g17/dffffeeg10/eeg16/9d",
  "ffff98ffff89ffffbbg28/6g11/7fffffecfffffdg16/7dffff6ffffff4g11/cffff6dg22/77ffffecffff"]

/-- Packed bitset 2 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask2 : Nat := sunMask% [
  "g216/7ffffff6g17/7fffff6g23/eg17/7g29/6ffff7g11/7g318/7g17/7g82/6ffffff7ffff7g29/effff",
  "f6g17/7g29/6g558/7g23/7g70/77g161/eg58/7g47/7g47/77g17/6g17/7fffff6g10/eg53/eefffff7g3",
  "4/eg77/6g11/7g35/6ffffffeg40/7fffffeeffff"]

/-- Packed bitset 3 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask3 : Nat := sunMask% [
  "g318/bfffffcg17/eeg16/ceg22/ddfffffcg29/cg233/ag10/eag16/eeg22/bbg10/ag29/ag102/dg70/9",
  "9g35/dffffbg444/9g11/9g16/ddg29/9fffffbg23/9g118/dg47/effffffeg11/9ffff9bfffffdg28/9g1",
  "7/bbg16/9g29/dfffff9g29/9g12/eg28/efffffeg29/eg24/eg17/bg23/eg10/eg23/d9ffff9fffffbg29",
  "/eg18/eg35/eg11/eg34/efffff"]

/-- Packed bitset 4 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask4 : Nat := sunMask% [
  "g223/5g23/7fffff5g34/d5fffffdg40/dffffffeg16/dg23/ddg10/eg24/cg233/6g11/cg16/d5g17/dff",
  "fff7g40/eg60/dg41/dg71/dg35/dg442/dffffff5ffffdg18/7ffffd5g59/5g118/dg48/eg22/ddfffffd",
  "g28/dffffff6g11/eg11/effffd7g17/eg10/dfffffdg42/6g23/6g10/eg54/eg70/dfffffdfffffdg54/e",
  "g35/eg46/efffff"]

/-- Packed bitset 5 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask5 : Nat := sunMask% [
  "g258/bg59/bfffff6g17/3bg16/afffffbg17/7g36/eg245/bfffffbg10/eg23/bbfffffeg34/afffff3g1",
  "7/3g29/7g17/3bg10/bg89/bg41/bg437/6ffffffbg10/7bg16/efffffefffffeg18/bfffffbg203/bffff",
  "fbfffffbg34/3ffffffbg10/3bfffffbg22/7g53/3g41/efffffeg54/eg17/bg22/eg35/bbg10/bg29/6g4",
  "7/6ffffffeg46/efffff"]

/-- Packed bitset 6 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask6 : Nat := sunMask% [
  "g11/7ffffff7ffff7g11/7fffff79ffff77ffff7ffffffbfffff5ffff7g151/7ff3fffffbg11/bff7g26/3",
  "g13/37ffbg20/7ffff3fff7fdfff74f9fff5ffffb7g11/dffffff9dffbf9ffffdg10/2699fffefdfffcfff",
  "fff99g17/dfff6fffffcg112/7g17/7ffffffff7ff7ff7ff7g11/7ff9ff7ffdg11/3ff7g31/9fff3ffbff2",
  "7ffffbfb9fffdffff7dg16/64fffffff9ffbf99ffefffffffbfffaf99g20/afbfff6f7ffff5g11/dg11/dg",
  "17/57g17/75fffdg25/5fff77g10/cffffag49/99ffacf9ffbd9fffbdffffbdg13/dffffbg225/37ffff75",
  "ffffb5g10/3dffff77g10/75ffff77ffff37g10/b5ffff3dffffbdg16/bffffffdg113/5f5ff77fffffd75",
  "ff75ffff7ff7ffffd5ffff7fff7f7fff7ff5ff7fddffff55ffff77g23/5fff7fffffdg108/5fffb6f1ffe5",
  "g25/7ffb5ffffff7fffe7f7ffe71fffa5f1ffb597ffbf15ffbg14/5ffafffffff3fff77ffff3ffffff73bf",
  "fffffffbff7fff737ff373ffff77ffffff7fff7bbffff77ffff33g26/bf3fff7ffffffff7ff6g31/7fff6e",
  "g19/7ffbfffffeg23/eeffff7f1fff3ef3ff6dffffff7fff3dfffffff7ff7effffff7fff7eg13/1ff3c79f",
  "ffd1fff3d31fffdg18/3ffffc7ffff6g49/7ffe6g11/e7ffffdg23/7ffffee"]

/-- Packed bitset 7 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask7 : Nat := sunMask% [
  "g318/bfffffdffffffdg28/ddffffdg17/dffffffdg10/ddg17/dg226/bffffffbg10/bbg35/bfffffbg10",
  "/bfffffbbg22/bg102/dg107/dffffbg473/dg23/dg155/dffffffbg52/dffffff9ffff9fffff9dg47/bg4",
  "1/bg154/dffffffbg53/bfffff9ffff9fffffb9g136/"]

/-- Packed bitset 8 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask8 : Nat := sunMask% [
  "445fc6fc4fc664ffc6ff6ff66fffeecccfce5f5fd7666ff6445fc6fcffc6ffffff4f4fc7444ff6676ff6c5",
  "4fce5d5ff7445fcf6f4fceg108/4f5fcdf44fcc44ffccfd4ffc6f4fcf44ffccd55ffd777fff55ffdd6cffc",
  "c777fffcfcfcc445ffcefffeec46fcc5d5ffdffffffe44fcfffffffff4fdf444fd4ff6ff64fcfddc54fd4d",
  "fffdff66ff6454fd46fffd4555fd54f4fd4644ff4f77ff6c45fdc5f5ff5445ff5744ffc4cffc4fdffc44cf",
  "fc4fd4ff44f4fcc4cffc47f5fd56e6fe64f4fc46dffcf5d5fd56fcfc44c5ff46f6fe6cc4fccffffff4c5fc",
  "5ec5fcc667fe6ffefee66efe6ff7ff76f6fef66ffe6777fffffffffeeeffe6effe6777ff76f6fe6776ff6f",
  "ffffff66fe6ff7ff7667fe76e6ffe445fc4f4ffc4f47fc4fd5ff45f5fccffffffdddfddeefffeffffff6cf",
  "fc6dddffd4fffc4ffffff6f7fe6ffffff7d5ff544ffcd645fcc6c5fcff44fc466ffc5ff4ff46f4fccecffc",
  "cf55fd7666fe6646fcf6cffc47f5fd56f4fc46f4ff4676fe7e46fe4ffffff647fc5ffffff4f5fc4f44fd44",
  "4ffcfff4ff4ffffff445fc475ffd5666fe6454fc47cffcc555fd5g12/67efe6ffffff5ddff5445fc5644fc",
  "cf4ffdff4ffdf66fffffdfff4ffffff45ffd455ffd566fff655ffd56cffd455ffd56ffff666fff667fff6c",
  "4ffd45ffff5f4ffd564ffdc66fff7ffffc56ffffdfdfff56fffed64ffc575ffd5f7ffe766fff5ffffff75f",
  "fd56fffc764ffff67fff7e4ffc57ffff575ffdd65ffedg108/555fd5fd5fd5555fddff7ff55f5fddg12/7f",
  "7ff7555fd57dffddffffffff5fff555fff777ff7dddfdddd5ff5ffffff755fdd555fd5f5ffd5fffffffd5f",
  "f55f5fdf5d5fd5575ffd77fff7g12/755fdfff5fd55d5ff5777fffffffff5f5ff5777ff7777fff4cdfc4fc",
  "4fc44c4fc4fd4ff55f4fcc6c4fc45d5ff57ffff76f6fe66cffc45ddfd54f4fd46e6ff66f6fe6fe6fe65f5f",
  "f5eeffe76fcffc545fccf45fcc744fddfd4ffcffffffd44fccf57fdd77ffff544fceffffff555fdd5f4fef",
  "544fff776feed44fcc5d5ffdf45fcd7f4fcc4cdfc4fc4fcf4c4fc4fd4ff44f4fdccccfcc5d7fdd7ffff74c",
  "5fc4eeffe4ffffff4f5fc44c4ff4efeffecc4fc45f5ff76c5fc56f4ffcfffffff56fc4456fc4fd6ff44f7f",
  "fc456ff455ffd5676ff6ffffff6dffc4ffffffff6fc4557ff5ffffffc56fcf5d7ff5457fc5656fecffffff",
  "fddfdddfdfddfddffddfdfdddddffddddffdffffffdddfddffffffdfdfddffdfddddfffdffffffdddfddff",
  "ffffddffddfddfdd767fe6ffffff666fefff6ff6ffffffe66fe7777ff7777ff7676fe66effef777ff76f6f",
  "e6666ff6f76ff6f77fffffffff6f7fe7666fee"]

/-- Packed bitset 9 in the quad geo1r05pos x certificate. -/
noncomputable def certificateQuadGeo1R05PosXMask9 : Nat := sunMask% [
  "fffeee66f76ef6f6fe77f7ff66fe6eeefeeffff77fe6ff6e66ff6effffff77f77f77f66ff6f66effffffff",
  "f77f6ff66ee6f6ef66f77ebfff2aa2ff2af2f2aaf7f33ba2ff2af2f22abff22fb6fffaa2ff2ae6f66eb3f3",
  "3ba2f32ff6fa2af6f66effffffaaf2aaaef3aaa2f33a2ff22aa6f3faf6f2aa3ff37b66ff3a26f6fafff22f",
  "a6ff2aaeffaa66f66ef7f33bf6f22ff6f22a76f67effffff2ef62effffff26f73a2fff2a22f32af3f3aabb",
  "fbbb2ff72affffffbff32fa6ff6affffffeeffefbbfbbffffffff2ff2af6f76eb7f33fffffff26f3aa22ff",
  "bag108/aff26a22f36af6ffeef3f37b26ff6a22f36afff66fafff6aaafaea66f66fffffff22f26ff2f27a7",
  "6f66fb3f37f3af2eaf6f2ea22f3fafff2fbfffffff2fabbfbfffb22f22b32f22bfff66ff6ff2b3af22b6ff",
  "66f33f33b26f22ff2f22b7ff76ff3f33f2af3ab27f2af22f33f2ff2aaf2f3baf6f2fa3bf3bf22ffaa33ffb",
  "bbff2afa6ffaa22ffaa77f7ff77f7ff22f3affafaaafeffeeb3f3bf2af6aa2ef2faffffff2ff22bf2f32af",
  "fffff37ff3b22fffa32f22afff22fa7ffaa22f32a66f66e33f33bg12/76fe6eb3fb3fffffff26f2aa22f33",
  "affff3a66ff7ff6ffbe37ff3bf6ffbf66ff3fbfff3fffffff26ff3a7fff7e37ff3b26fffff6ff7a76ff7ff",
  "7ff3f2eff3a36ffbe37ffbb2ffffb2ffffbffffff33ff3b66ffff33ff3bbfff2fa6ff2b32ff2b66ff6f33f",
  "f3b66ff6ff6ff6f76ff6ff3ff3f2aff2b26ffab2fff3bg108/aff22aa2fb2af3f2aab3f33fa2f22af6f66e",
  "bff23fa6ff2aa6f22af7ff7fb3fb3be6f66ff2f22bf6f66ef3f33feff66ef6faafeeff7eaff2faa2fb2af2",
  "f2abb3f7bba2f22aa2f32abff22feeff2eaafaaaf7ff7fffffffa2f22ff2f32afefeeff3f37faaf22af6f2",
  "afa6f33abff33b33f33bf3f3bbffffff33f3bb33f33bfff73fb7ffbbfffffff7f77fffffff33f3fffff3ff",
  "77f77fbbf33fbbfbbb37f3bbffffffbffbbbfffffffbfbbbbbfbbffbfbbbbbfbbbbffbbfffffffbbfbbfff",
  "fffffbfbbbbbffbffffbbbg12/bbfbbbbffbbbbbffbb3fff3b33f33bf3f3fb73f3bg13/bff33fffffffb3f",
  "33b77ff7f37f3fbb3f33ffff33b77f7fff3f33fffffff77f7ff77f77fffffff67f76effffff77f77f66f6f",
  "e76f66efff66fe6fffe6ef67e77f77f77f77f66f66ff6f66e7ff66fffffff7ff7ff66f6eef6f77e2ff3aa2",
  "3f3aaffffff3ff7bb27f2bb23f2eabff2afffffff2bf2aa77ffff33f3bb23f2fff3f2fe77f6eeb3f3bf2bf",
  "2aaf7f2aa2ff3ba3ff62afffffff2f7af33ff3b32f62affffffbff62fb6ff2a32f62f76f66fffffff33f73",
  "ffff62affffffb3f73f3af6fa36f6ae32f73a"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2160/"])
private noncomputable def m2 : Nat := certificateQuadGeo1R05PosXMask0
private noncomputable def m3 : Nat := certificateQuadGeo1R05PosXMask1
private noncomputable def m4 : Nat := certificateQuadGeo1R05PosXMask2
private noncomputable def m5 : Nat := certificateQuadGeo1R05PosXMask3
private noncomputable def m6 : Nat := certificateQuadGeo1R05PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo1R05PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo1R05PosXMask6
private noncomputable def m9 : Nat := certificateQuadGeo1R05PosXMask7
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := (sunMask% ["g2160/"])
private noncomputable def m13 : Nat := (sunMask% ["g2160/"])
private noncomputable def m14 : Nat := (sunMask% ["g2160/"])
private noncomputable def m15 : Nat := certificateQuadGeo1R05PosXMask8
private noncomputable def m16 : Nat := (sunMask% ["g2160/"])
private noncomputable def m17 : Nat := (sunMask% ["g2160/"])
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := (sunMask% ["g2160/"])
private noncomputable def m20 : Nat := certificateQuadGeo1R05PosXMask9
private noncomputable def m21 : Nat := (sunMask% ["g2160/"])
private noncomputable def m22 : Nat := (sunMask% ["g2160/"])
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [5500]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 20 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2 : List Nat :=
  [45994, 33656, 5575, 13573, 19368, 31498, 94609, 13875, 97357, 78902, 61017, 38835, 22102,
    62856, 31576, 13804, 5720, 187346, 19434, 46106, 31736, 153577, 31506, 50367, 31469, 130519,
    361, 19693, 19704, 60570, 39487, 17590, 20079, 14294, 6881, 71512, 25631, 114813, 150152,
    130236, 78923, 166483, 175505, 195421, 6852, 17615, 90758, 46521, 34219, 51033, 51170, 14240,
    145330, 34699, 14937, 167829, 54370, 52841, 17468, 39722, 68632, 171678, 183324, 6682, 596,
    6631, 167845, 54230, 6973, 972, 15531, 60463, 24301, 17624, 31034, 6455, 137065, 18942, 24380,
    51008, 62626, 153207, 5989, 34728, 49677, 76746, 62703, 31339, 6748, 34760, 1113, 22122, 6002,
    39079, 81712, 23541, 207111, 66017, 34771, 46789, 40343, 104575, 96884, 47225, 1674, 26107,
    54632, 137097, 137115, 77033, 30955, 7818, 35224, 153301, 8783, 24758, 82478, 153358, 136097,
    30424, 19168, 94843, 56357, 105604, 189705, 54844, 40501, 22922, 126133, 148675, 135831,
    178328, 86222, 26379, 26414, 202464, 63303, 32091, 120885, 52659, 76817, 202142, 47407,
    112173, 69123, 115868, 168558, 9093, 78445, 124751, 22980, 145051, 61957, 98820, 69315,
    114250, 102384, 66530, 41554, 8911, 194296, 162305, 73630, 40949, 3017, 124721, 149958,
    111650, 20521, 7588, 140257, 9482, 15041, 129920, 26564, 80267, 171966, 86052, 141809, 2452,
    53149, 135798, 46703, 140374, 163058, 96908, 155043, 20559, 145875, 62010, 26229, 166530,
    35173, 26625, 22362, 59945, 86809, 85228, 141239, 36427, 120087, 47886, 41746, 95326, 140796,
    159024, 2645, 102421, 168347, 40371, 40024, 122815, 197133, 1399, 47285, 7284, 149884, 1773,
    127745, 134418, 90131, 130148, 20133, 53254, 96822, 20179, 20571, 135298, 51317, 98991, 41025,
    148023, 159491, 8422, 110809, 20683, 87537, 56789, 66363, 61489, 171700, 187146, 207756,
    87726, 50624, 183139, 18357, 116013, 110892, 66618, 155936, 87931, 170856, 151063, 193082,
    21076, 156027, 210243, 102677, 215256, 88246, 171603, 43066, 102737, 43082, 204626, 163475,
    205741, 70139, 83087, 199268, 19217, 183565, 182045, 189032, 202521, 57873, 146531, 201483,
    151349, 165515, 182110, 16235, 112578, 187745, 91022, 201071, 90280, 117053, 163775, 202145,
    124860, 28580, 177672, 93984, 177683, 159152, 185347, 173870, 28656, 205824, 100033, 94104,
    58336, 152091, 58512, 83853, 162012, 170000, 182380, 44453, 177779, 186995, 95160, 44617,
    170171, 214226, 200218, 138827, 168755, 107910, 91300, 204675, 89438, 45034, 187946, 16706,
    187953, 84283, 173204, 94604, 59087, 180818, 113406, 60356, 196289, 130694, 139767, 207332,
    201781, 68326, 149921, 12661, 71337, 190442, 175681, 139797, 12742, 168769, 65331, 201959,
    103158, 167818, 164574, 220127, 207407, 191723, 108615, 100996, 16958, 200705, 164647, 101066,
    167665, 60408, 79952, 195673, 195160, 122032, 162712, 207421, 204784, 126815, 207428, 216972]
private theorem eq2 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [22, 13524, 33670, 17121, 25523, 90772, 84982, 18744, 46247, 46092, 121232, 46078, 49280, 17253,
    76455, 18884, 33222, 14482, 130789, 150243, 49729, 67684, 94703, 31703, 196789, 111510, 38881,
    158040, 94714, 56524, 8162, 72096, 71698, 1589, 49682, 87680, 155647, 20975, 109145, 15876,
    15925, 98919, 155704, 180302, 47656, 9623, 18351, 155739, 77525, 76857, 46459, 29890, 67593,
    112155, 47740, 7581, 20126, 40082, 40485, 47767, 95535, 7689, 114096, 131390, 104789, 105347,
    63185, 155828, 158059, 49978, 51964, 821, 34503, 22641, 95476, 66083, 24518, 54117, 149518,
    119726, 105264, 7207, 92789, 59655, 118149, 39961, 181351, 40100, 105625, 130423, 79189,
    98078, 7366, 135840, 153879, 40249, 154270, 66058, 141540, 15893, 49949, 120030, 86262, 43033,
    88293, 163440, 27944, 48334, 159964, 54298, 112487, 43961, 141326, 102890, 107146, 94020,
    99898, 133033, 117167, 11398, 133522, 44845, 199396, 123899, 140896, 144033, 144824, 170983,
    12376, 167648, 201173, 180948, 38626, 217442, 25126]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [23501, 54015, 17081, 60427, 19514, 134148, 25822, 181612, 13674, 13901, 25483, 5657, 53247,
    25988, 39690, 19809, 61321, 96930, 66064, 134410, 5852, 79037, 61125, 200007, 126126, 155671,
    20400, 2224, 124082, 134036, 104505, 214688, 134099, 191742]
private theorem eq4 : m3 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [49214, 161532, 50320, 76466, 38727, 5557, 46163, 153169, 17375, 111233, 126902, 13640, 13674,
    13901, 5632, 61858, 22566, 110168, 90799, 101371, 39368, 150137, 71553, 53219, 14083, 6129,
    87808, 87486, 34568, 50378, 31052, 17550, 6084, 134954, 46358, 101268, 47214, 164817, 39894,
    111636, 7180, 92602, 167924, 136581, 94767, 91518, 47583, 98838, 93144, 159409, 80054, 73905,
    112437, 206333, 155114, 182050, 43279, 106696, 205792, 44050, 83705, 16475, 44850, 177920,
    104359, 100773]
private theorem eq5 : m3 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [54015, 161532, 19514, 17375, 24172, 18780, 126902, 25822, 5557, 46124, 5632, 13640, 13901,
    25988, 101371, 38727, 61858, 33404, 46049, 49353, 1282, 30894, 46358, 153790, 155671, 47583,
    134323, 66064, 71553, 134954, 6439, 60473, 47214, 124719, 111626, 167924, 7755, 109057,
    126126, 121393, 87808, 159411, 80054, 60534, 99476, 53080, 205792, 44050, 83705, 124082,
    134036]
private theorem eq6 : m3 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [23501, 49214, 134148, 111233, 110, 94, 13640, 181612, 38727, 142, 61858, 126902, 13674, 53247,
    150137, 5557, 5632, 174, 59583, 111415, 91312, 77872, 101268, 47801, 2224, 159409, 9457, 5842,
    53219, 6084, 136981, 39739, 105837, 7180, 26536, 94767, 7440, 180243, 47581, 93144, 155073,
    20400, 2943, 87486, 213715, 70102, 44850, 104359, 100773, 214688, 134099]
private theorem eq7 : m3 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [17197, 144127, 38727, 5557, 17174, 49156, 13548, 140021, 140032, 25570, 46163, 153169, 55409,
    46147, 25538, 136428, 126902, 13640, 17375, 111233, 5632, 61858, 17253, 76455, 31561, 29746,
    6201, 111550, 6871, 144153, 46339, 25681, 39439, 34125, 46551, 155413, 13674, 13901, 14083,
    6129, 22566, 110168, 14515, 177186, 131085, 108956, 150243, 49729, 34568, 50378, 62905, 23563,
    130708, 55926, 6084, 134954, 6467, 94644, 49484, 31052, 47691, 72096, 56046, 17550, 5907,
    1580, 71698, 147777, 56060, 144130, 90797, 39368, 105347, 63185, 82163, 41137, 87808, 101974,
    63751, 87486, 139976, 54501, 1182, 39753, 34351, 23581, 14960, 187394, 112155, 47740, 14676,
    40485, 47767, 79189, 7350, 131390, 104789, 153879, 7440, 7755, 40249, 154270, 20600, 101802,
    66058, 141540, 49595, 15763, 195246, 54899, 3049, 112060, 145921, 119681, 121393, 150683,
    2943, 55097, 31802, 95476, 70734, 14173, 24518, 59641, 47214, 164817, 7180, 92602, 20126,
    85864, 22705, 145985, 136581, 92437, 176703, 79250, 7689, 46890, 124963, 40179, 91518, 53453,
    139351, 119797, 24434, 34928, 81983, 63213, 7112, 35002, 35905, 67932, 150720, 51675, 92719,
    131837, 125987, 147920, 164859, 158414, 67465, 192411, 66319, 67995, 150738, 51360, 22861,
    40742, 50593, 20773, 144811, 113911, 60608, 41209, 126126, 73502, 31891, 15399, 20400, 47641,
    141769, 189581, 69455, 198113, 194344, 106175, 187708, 165906, 192594, 179597, 148630, 107146,
    44050, 91243, 74718, 130079, 158872, 11368, 107426, 162748, 220137, 144337, 168166, 190341,
    23865, 159188, 159206, 58838, 144824, 100773, 66757, 155261, 210292, 52705, 127860, 23899,
    65255, 196351, 154909, 157033, 199907, 210806, 100933, 108553, 101014, 17015, 192082, 182941]
private theorem eq8 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22, 13524, 49214, 161532, 50324, 76470, 61059, 76525, 33670, 17121, 113750, 14020, 76857,
    46459, 50858, 134740, 60473, 39739, 105625, 54758, 98078, 215540, 20975, 155704]
private theorem eq9 : m8 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [5500]
private theorem eq10 : m8 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5500]
private theorem eq11 : m8 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [5502]
private theorem eq12 : m8 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [5500]
private theorem eq13 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [5502]
private theorem eq14 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, -3, -1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54015, 45994, 25405, 50295, 140027, 30727, 49282, 18780, 17216, 24172, 33404, 17295, 46124,
    13901, 94627, 46247, 19542, 31523, 19514, 17375, 46049, 19428, 67574, 54202, 371, 6536, 6201,
    122152, 25822, 6439, 52827, 5794, 49353, 195421, 130236, 22138, 31703, 173530, 60449, 39722,
    706, 49677, 71698, 30894, 6682, 24350, 34403, 23541, 81726, 71382, 596, 25988, 61234, 155336,
    67802, 14482, 76857, 61321, 166500, 25265, 150243, 130789, 46459, 22725, 95476, 17971, 19730,
    134410, 14947, 196815, 1266, 22641, 136920, 14285, 62626, 1183, 5989, 111510, 103775, 26093,
    175558, 34374, 66064, 39077, 879, 97668, 66017, 71553, 49682, 95305, 7207, 26107, 101684,
    63261, 59655, 32824, 96140, 145304, 8270, 126947, 17780, 39946, 7581, 56194, 51280, 104764,
    81972, 27057, 47376, 171970, 73163, 76817, 72810, 35002, 52841, 149518, 124719, 52596, 40100,
    130265, 92397, 171966, 166435, 26625, 166564, 85035, 154270, 109057, 171995, 135136, 140390,
    125986, 131413, 192409, 145393, 9087, 110355, 35947, 85176, 40792, 8736, 158440, 141941, 3232,
    71054, 85665, 115712, 59823, 155828, 174089, 66540, 98919, 57244, 56944, 47656, 189581, 27347,
    40949, 20521, 1773, 30955, 35285, 70954, 22942, 63875, 150532, 154206, 150720, 159471, 140777,
    195246, 118773, 56780, 127014, 174865, 154692, 112056, 56833, 180280, 67319, 106027, 69284,
    164810, 30363, 163167, 20896, 115917, 2895, 56524, 188319, 126126, 150650, 102384, 87726,
    73583, 180302, 141955, 2224, 18351, 180270, 2960, 183514, 73905, 30424, 86632, 179529, 40688,
    22947, 24596, 124751, 3049, 95744, 2585, 150621, 57110, 145918, 41788, 69187, 159024, 68950,
    36070, 2118, 105745, 73470, 98787, 51911, 82445, 200827, 155671, 127450, 130276, 63751,
    216571, 9706, 163175, 64427, 180347, 69488, 207660, 154723, 21042, 82812, 156001, 203039,
    64526, 3400, 159794, 220153, 93316, 220173, 169270, 192469, 106313, 136647, 148086, 204317,
    187644, 178617, 180400, 142299, 142347, 99452, 42970, 109513, 71303, 88293, 16098, 99578,
    172264, 163440, 171626, 217119, 183352, 57817, 145518, 93470, 24105, 142365, 112510, 216787,
    53080, 201024, 142404, 194562, 155014, 157751, 106824, 208027, 58013, 190053, 3963, 4000,
    163627, 181491, 176880, 83335, 86901, 208082, 138462, 218557, 141298, 102788, 213556, 220185,
    175675, 128889, 177638, 198631, 205792, 52959, 177687, 185338, 94016, 146937, 205305, 167249,
    183622, 133033, 128957, 19266, 158870, 217885, 112896, 11444, 185441, 179917, 207903, 74859,
    100180, 156879, 156895, 164281, 193870, 113360, 126687, 140583, 147454, 60356, 202689, 214127,
    164505, 196407, 173349, 12963, 154187, 198480, 189660, 220197, 108449, 220209, 200311, 185877,
    164558, 201829, 134036, 25100, 70565, 181286, 108629, 153551, 157357, 214688, 49075, 81460,
    65797, 118756, 217983, 220229, 62523, 104621, 184427]
private theorem eq15 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (2, 1, -1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private noncomputable def c16 : List Nat := [5500]
private theorem eq16 : m15 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, 3, -1) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [5500]
private theorem eq17 : m15 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, 1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [5500]
private theorem eq18 : m15 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, 3, -3) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [5500]
private theorem eq19 : m15 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23501, 33656, 13599, 50293, 13548, 21909, 49280, 94, 22546, 110, 174, 101213, 13674, 142,
    17316, 46092, 134225, 50845, 59583, 5718, 134148, 111233, 183764, 23528, 141521, 65978,
    111550, 122153, 52826, 181612, 136981, 154592, 111415, 17615, 78923, 131060, 196789, 185976,
    24291, 68632, 178416, 72096, 62703, 77872, 596, 81196, 30097, 207111, 39077, 165624, 6682,
    53247, 31305, 81519, 78141, 130789, 46459, 96930, 39338, 80234, 49729, 14482, 76857, 71543,
    24518, 46433, 33520, 34660, 52880, 79037, 54061, 66083, 95263, 34719, 51008, 39752, 153207,
    38881, 22445, 155402, 25981, 34417, 5842, 81726, 130941, 148998, 34771, 53219, 1589, 122891,
    47225, 112143, 135114, 105264, 39961, 207591, 1487, 1802, 26348, 153857, 40230, 1352, 95535,
    30144, 56274, 81262, 63206, 32914, 27057, 52659, 72810, 7112, 77285, 98693, 17458, 54117,
    105837, 71727, 124203, 7366, 96908, 7427, 76993, 80790, 22362, 101785, 40249, 180243, 115577,
    41735, 67092, 50592, 128478, 63528, 150409, 41211, 36070, 112269, 134452, 24026, 36178,
    159538, 163036, 71738, 73415, 30851, 155647, 31891, 64317, 66540, 158779, 112097, 49972,
    186174, 106046, 82119, 40951, 77525, 111660, 96822, 77033, 35310, 95537, 41718, 166746,
    115683, 195242, 77079, 49606, 67084, 53476, 32112, 135704, 150738, 57112, 112060, 23063,
    24651, 166627, 155792, 2081, 140812, 78457, 57382, 2772, 131277, 2795, 99082, 87680, 96093,
    155671, 15884, 49920, 171213, 98838, 8846, 24758, 20400, 8162, 77969, 20445, 73630, 50624,
    95864, 49595, 112173, 40715, 41687, 82191, 159469, 56734, 67964, 47037, 36427, 9041, 145393,
    202943, 47083, 63502, 8520, 149574, 68973, 41235, 131769, 150625, 137408, 8179, 205541, 2224,
    181642, 87777, 54501, 189596, 197170, 155935, 219825, 126233, 208500, 208423, 163212, 15994,
    217472, 69620, 159749, 112341, 198555, 21090, 66684, 64568, 104063, 181908, 71122, 204284,
    126292, 143853, 136213, 53707, 177502, 126331, 146304, 146348, 207195, 127500, 186268, 186635,
    146479, 122761, 205713, 213715, 191799, 122392, 93499, 159964, 83128, 208557, 99708, 112487,
    184000, 208568, 185114, 171786, 209562, 37227, 120393, 171371, 160521, 168689, 167355, 109781,
    202455, 37535, 44560, 155320, 208596, 157945, 58601, 172734, 138677, 218752, 207283, 220251,
    140880, 184585, 214038, 125174, 133530, 213110, 159208, 198358, 44864, 200194, 18575, 44921,
    187078, 29094, 123875, 18605, 187928, 113191, 115452, 104359, 75773, 100747, 75810, 187957,
    180755, 171412, 173197, 170983, 111085, 12637, 38348, 208626, 160882, 180884, 140645, 200611,
    113549, 12742, 84572, 127673, 160914, 185806, 135652, 154149, 89678, 31207, 207362, 129369,
    52755, 219647, 12907, 89728, 199560, 124082, 157279, 105119, 114667, 147738, 13289, 175401,
    152963, 101054, 208685, 201927, 134099, 38654, 201938, 153556, 17060, 65870]
private theorem eq20 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (2, -1, 1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private noncomputable def c21 : List Nat := [5502]
private theorem eq21 : m20 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [5502]
private theorem eq22 : m20 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, -3, 1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [5502]
private theorem eq23 : m20 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, -1, 1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [5502]
private theorem eq24 : m20 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (4, -3, 3) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 19 dirs17 dirs19 (2,5,5) (2,1,1) (0,1,1) R05.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done4 : Certified 17 19 dirs17 dirs19 (2,5,5) (8,-1,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (2,5,5) (8,-3,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (2,5,5) (8,-1,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (2,5,5) (8,-3,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done3 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,-1,-1) (0,1,1) R05.union m2 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 17 19 dirs17 dirs19 (2,5,5) (8,-5,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (2,5,5) (8,-7,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (2,5,5) (8,-5,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (2,5,5) (8,-7,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done8 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,-3,-3) (0,1,1) R05.union m2 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,-1,-3) (0,1,1) R05.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,-3,-1) (0,1,1) R05.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done2 : Certified 17 19 dirs17 dirs19 (2,5,5) (2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done16 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,3,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,1,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,3,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,1,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done15 : Certified 17 19 dirs17 dirs19 (2,5,5) (2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done17
    done18 done19
private theorem done21 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,-1,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,-3,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,-1,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (2,5,5) (4,-3,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 19 dirs17 dirs19 (2,5,5) (2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done0 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done20

theorem complete : Certified 17 19 dirs17 dirs19 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo1.R05.PosX
