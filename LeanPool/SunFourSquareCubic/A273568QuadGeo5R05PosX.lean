/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R05Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R05.PosX
/-- Packed bitset 0 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask0 : Nat := sunMask% [
  "f0ff271fffff00ff2408fff4f1fff4aaffefa0ff2488ffac8cffac8ffffc88ffafffffecffffff45ff65ff",
  "ffff00ffa4f8ff3c26ff2efaffac64ffe4a2ffa63fffaff6ffe6aafff6f3fff666ffe6a6ffa622ffb6aaff",
  "aeaaffbeaaffafffffa6ffffff23ffa7ffffff22ffa6bafffe66ffae33ffbf66fff600ff26ffff2f10fff4",
  "1fff35f1fff4f0ff7480fff411ff35ceffec98ffbfaaffbfffffb4ffffff01fff5fffffff4ffe4ffffff26",
  "ff2f04ff2c64ffe40fff6f1fff2f01ff242bff26f3fff401ff6481ff24f1ff2c99ffac89ffbc89ffadffff",
  "24ffffff01ff25ffffff01ffb4ffffffa7fffe01ffacedffefacffef3fff6f20ff6439ff75f1fff524ff6e",
  "a0ff64a0ff74b8fffda9ffffa8ffedffff75ffffff23ff67ffffffa8ffef30ff7426ff6e61ffecf4ffe464",
  "ff67ffff7f75ff7f6cff6ff5fff4ffffffe5ff64e4ff6ffcffececfffcfdfffdffff64ffffff65ff7dg12/",
  "74ff746fffee74ff6f64ffecfcff661fff2f44ff6408ff24f5fff4ffffffc8ff2428ff248cffac89ffbc8c",
  "ffadffff34ffffff01ff75ffffff80ffe4f2ff3426fffe00ff2c66ffe45dff37dfffbf5dff3f5fff35ffff",
  "f75dff7dddffbdffffffddffbffdfffdddffbdffff35fffffffdff75ffffff5fffb55dff75g12/7dfff532",
  "ff261fff2f32ff26fffffff5fff6ffffff90ff2611ff3599ffbdf8ffbeg10/24ffffff11ff25g12/56ff74",
  "ffffff10ff2c74ffff04ff3f1fff2f04ff2f5cffeff5ffff04ff6fffffff04ff2f8cffafdeffff8cffbfff",
  "ff6fffffff0dff2fffffff44ffaff4ff3ff6ff2f2fff2f65ffefbaff26bfff2fefff66aaff26fffff6a2ff",
  "66b2ff66a2ff26ffffffaaffbebbffbfffff2fffffffa3ff67ffffffbaffa6b2ff76a6ff3eaaffaee6ffe6",
  "6aff379fff2f19ff3588fff5f9fff508ff6588ff250aff2588ffbd88ffbd88ffadffff25ffffff09ff25ff",
  "ffff08ffa53aff372eff2fffffffeeffef80ff369fff3fc0ff3488ff34f9fff4c6ff7588ff3f91ff3588ff",
  "bd88ffbc88ffbdffff34ffffffc5ff75g12/90ff34eefffe80ff3ce4fff420fff63fffff20fff4fffffff1",
  "fff420fff5a3fffe20fff4a8fffca8fffdebfffffffff6ffffff2ffff5fffffff4fff4b0fff436fffe22ff",
  "fc6ffff44cff66ffff6f4cff644dff66fdfff4cdff64ccff64feff66ffffffddfffdccffedfffff4ffffff",
  "4dff67ffffffccffec5cff766eff6ecdff6c6cffe5ffffff3fff6f11ff3509ff64f1fff445ff64ffffff45",
  "ff6499ffbdffffff8fffedffff24ffffff63ff27ffffff01ffa411ff3427g22/3fff2f2efff63eff26ffff",
  "f726ff76a6fff637fff7afffaebfffbfaeffafffff26ffffff27ff27ffffff27fff636ffb726ffaeffffff",
  "f6ffee10ff265fff2f1fffa418ff24f1fff4f0fff6d4ff6410ff2499ffac98ffbc98ffadffff24g18/10ff",
  "ac10ff34befffe10ff2d7cffefb3ffb7ffff7fffffffbbffbdfbfffdb3ff75f3ff35b3fff5bbfffdbbffbd",
  "bfffbfffff35ffffffb3ff37g12/bfff37b7ff3ff3ff3dffffff66ff6e5fff6f44ff6d6cff6cf5fffc4cff",
  "6cccff6f6fff6eccffecccfffcccffedffff6cffffffcdffefffffff55fffd54ff7c66ff6f44ff6c66ffec",
  "ffffff3fff2f84ff248aff24f1fff4afff6680ff2422ff26a8ffaca8ffbc98ffadffff25ffffff4fff25ff",
  "ffff00ffa410ff3766ff2e08ff2e64ffefccfffe1fff2f88ffac0cff24f1ffff0fff7480ff2f00ff24a8ff",
  "ac88fffcf8ffafffffaeffffff8fffa5ffffffcfffac32ff3626ff2e00ff2c64ffe424ffe61fff3f0cff27",
  "0cff26f5fff6acfffe95ff3704ff268dffbf8cffbe9cffffffff37ffffff05ff27ffffff16ffae54ff762f",
  "ff2e8cfffe64ffe60fff271fff2f11ff3508ff2ffffff400ff64f1ff3501ff2feaffaeccfffd89fffdffff",
  "2dg18/20ffa410ff3f26ff2e2fff2e64fff4"]

/-- Packed bitset 1 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask1 : Nat := sunMask% [
  "f0ff271fffff00ff2408fff4f1fff4aaffefa0ff2488ffac8cffac8ffffc88ffafffffecffffff45ff65ff",
  "ffff00ffa4f0ff3426ff2ef2ff2c64ffe422ffa63fffaf76ffe62afff6f3fff666ffe6a6ffa622ffb6aaff",
  "aeaaffbeaaffafffffa6ffffff23ffa7ffffff22ffa6bafffe66ffae33ffbf66fff600ff26ffff2f10fff4",
  "1fff35f1fff4f0ff7480fff411ff35ceffec98ffbfaaffbfffff34ffffff01fff5fffffff4ffe4ffffff26",
  "ff2f04ff2c64ffe40fff6f1fff2f01ff242bff26f3fff401ff6481ff24f1ff2499ffac89ffbc89ffadffff",
  "24ffffff01ff25ffffff01ffb4ffffff27fffe01ff2cedffefacffef3fff6f20ff6439ff75f1fff524ff66",
  "a0ff6420ff74b8fffda9ffffa8ffedffff75ffffff23ff67ffffffa8ffef30ff7426ff6e61ff6cf4ffe464",
  "ff67ffff7f75ff7f6cff6ff5fff4ffffffe5ff6464ff6ffcffececfffcfdfffdffff64ffffff65ff75g12/",
  "74ff746fff6e74ff6f64ffe4f4ff661fff2f44ff6408ff24f5fff4ffffffc0ff2420ff248cffac89ffbc8c",
  "ffadffff34ffffff01ff75ffffff00ffe4f2ff3426fffe00ff2c66ffe45dff375fff3f5dff3f5fff35ffff",
  "f75dff75ddffbdffffffddffbffdfffdddffbdffff35fffffffdff75ffffff5fffb55dff75g12/7dfff532",
  "ff261fff2f32ff26fffffff5fff6ffffff90ff2611ff3599ffbdf8ffbeg10/24ffffff11ff25g12/56ff74",
  "ffffff10ff2c74ffff04ff3f1fff2f04ff2f5cff6ff5ffff04ff6fffffff04ff2f8cffafdeffff8cffbfff",
  "ff6fffffff05ff2fffffff44ffaff4ff3ff6ff2f2fff2f65ffefb2ff26bfff2fefff66aaff26fffff6a2ff",
  "66b2ff66a2ff26ffffffaaffbebbffbfffff2fffffffa3ff67ffffffb2ffa6b2ff76a6ff3eaaffaee6ffe6",
  "2aff371fff2f19ff3508fff5f9fff508ff6588ff250aff2588ffbd88ffbd88ffadffff25ffffff09ff25ff",
  "ffff08ffa53aff372eff2fffffffeeffef80ff369fff3fc0ff3488ff34f1fff4c6ff7580ff3f91ff3588ff",
  "bd88ffbc88ffbdffff34ffffffc5ff75g12/90ff34eefffe80ff3ce4fff420fff63fffff20fff4fffffff1",
  "fff420fff5a3fff620fff4a8fffca8fffdebfffffffff6ffffff2ffff5fffffff4fff430fff436fffe22ff",
  "fc6ffff44cff66ffff6f4cff644dff66fdfff44dff64ccff64feff66ffffffddfffdccffedfffff4ffffff",
  "4dff67ffffffccffec5cff766eff6e4dff6c6cffe5ffffff3fff6f11ff3509ff64f1fff445ff64ffffff45",
  "ff6499ffbdffffff8fffedffff24ffffff63ff27ffffff01ffa411ff3427g22/3fff2f26fff63eff26ffff",
  "f726ff76a6fff637fff7afffaebfffbfaeffafffff26ffffff27ff27ffffff27fff636ff3726ff2effffff",
  "f6ffe610ff265fff2f1fff2418ff24f1fff4f0fff6d4ff6410ff2499ffac98ffbc98ffadffff24g18/10ff",
  "a410ff34befffe10ff2d74ffefb3ff37ffff7fffffffbbffbdf3fff5b3ff75f3ff35b3fff5bbfffdbbffbd",
  "bfffbfffff35ffffffb3ff37g12/bfff37b7ff3ff3ff3dffffff66ff6e5fff6f44ff6d6cff6cf5fffc44ff",
  "6cc4ff6f67ff6eccffecccfffcccffedffff6cffffffcdffefffffff55fffd54ff7c66ff6f44ff6c66ffec",
  "ffffff3fff2f04ff240aff24f1fff42fff6680ff2422ff26a8ffaca8ffbc98ffadffff25ffffff4fff25ff",
  "ffff00ffa410ff3766ff2e00ff2e64ffefccfffe1fff2f88ffac0cff24f1ffff0fff7480ff2f00ff24a8ff",
  "ac88fffcf8ffafffffaeffffff0fff25ffffff4fffa432ff3626ff2e00ff2c64ffe424ff661fff3f04ff27",
  "0cff26f5fff6acfffe95ff3704ff268dffbf8cffbe9cffffffff37ffffff05ff27ffffff16ffa654ff762f",
  "ff2e8cfffe64ffe60fff271fff2f11ff3508ff2ffffff400ff64f1ff3501ff2feaffaeccfffd89fffdffff",
  "25g18/20ffa410ff3f26ff2e2fff2e64fff4"]

/-- Packed bitset 2 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask2 : Nat := sunMask% [
  "g12/54fffffdg16/ecg16/cffffffcg16/45g10/cdfffffeffff66fffffeffff65g40/aeffff23fffffbff",
  "ffbffffffbg16/23g10/aaffffbaffffeeg10/66g16/14ffffbg17/c4ffff75ffffdfffff9ffffffag16/2",
  "1g11/cg10/a6ffffcdffff64g16/75ffff7g17/d5fffff7g10/dffffffdg17/dg10/ddg11/7g28/b7ffff3",
  "g17/b7ffffabffffbbffffaffffffbg16/ebg16/33ffff2ffffffbfffff7g22/6g23/eg11/eg23/6g17/7f",
  "ffff6g11/6g17/d5ffff59g17/9ffff39ffffddffffdffffffdg16/51g10/9bfffff3ffff37ffffdfffff7",
  "7g16/5dffff5g17/ddg23/dg17/dg10/dfffff5dg17/dg16/37g22/91ffff31ffff9dg28/39g16/77g10/d",
  "dg22/36ffff7eg22/2fffffbg29/2g12/efffff6fffff6ffffbfffffeg23/aag17/2ffffa7g10/affffffb",
  "g28/bafffff2ffffbg11/e7g16/bfffffaag16/aaffff2bffffbbffffag23/7bg10/baffff7affff2g11/e",
  "eg16/d4ffffccg16/ccfffffdffffddg11/cg16/c7g16/d7ffffeeffffcdfffff4g17/4g22/e7ffff65fff",
  "ffdg28/6g12/dfffff4fffffeffffefffff6g17/7cffff4g17/ccg16/dffffffcg16/4g23/7effffcdffff",
  "fdg16/15ffff19g22/75ffffb9g28/77g10/bbffff95g35/eg23/6g23/eg17/7g17/6fffff6g11/6g16/7f",
  "ffff3bg17/7ffff37g10/bffffffbg34/bg11/bbffff7g23/bbg17/3ffffb3g10/bg23/b3g16/bfffffbff",
  "ffffbg22/54ffffecg28/dfffffdffffffdg16/cdg16/54ffff66ffffccffffeeg16/95ffff9g17/93ffff",
  "3bffffbbffffbffffffbg16/5g12/bffff13ffff77ffffd9ffff75g22/aeg16/bfffff23g10/affffffag1",
  "6/eg11/efffff32ffff36ffffbaffff66g16/dcffff7dg17/5ffff7dffffddffffdffffffcg16/55g10/df",
  "ffffdeffff7g12/4g16/37ffff2ag17/dffff21fffffbffffcffffff9g28/baffff14ffff26ffffafffff6",
  "cffff"]

/-- Packed bitset 3 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask3 : Nat := sunMask% [
  "g12/76g47/eg40/6g11/67g46/67g34/77g11/eg10/eeg10/66g17/6g23/7fffff7g35/7g11/eg10/e6fff",
  "fefffffe6g16/77ffff7g18/7fffff7g59/7g34/7g23/eg11/eg41/7fffff6g71/eg41/7g17/6g23/7g23/",
  "7g35/7g23/7g11/7g17/7fffff7g114/7g23/7ffff77g34/7g17/77g34/77ffff7g23/eg35/7g12/eg11/6",
  "g10/eg59/eg36/efffff7g17/7g257/eg23/7ffff77g53/7fffffeffffefffff6g66/eg16/7g23/7fffffe",
  "g23/77ffff7g23/7g35/77g17/7g83/eg17/7g23/6g28/7fffff7g18/7ffff77g70/7g42/7fffff7g88/76",
  "g82/77ffff66ffffefffffeeg17/7g23/7g59/7fffff7g11/7g46/67g10/eg47/76g11/6g17/eg23/7g23/",
  "eg17/7g35/6g16/7fffff7g23/6g48/effff7fffff6effffefffff6effff"]

/-- Packed bitset 4 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask4 : Nat := sunMask% [
  "g19/dg17/eg41/dg11/dg65/eg11/bg29/bg11/ag23/eg203/dg11/dg40/bg23/bg12/bg29/bg16/bbffff",
  "eg35/eg120/dg17/bfffffdfffffdg29/dg10/bbg107/dg10/dfffffdg155/bg35/bg65/eg23/eeg17/bg1",
  "19/ag41/bg17/bg17/eg22/cg59/dg17/dfffffeg60/dfffffdg53/eg34/dg17/eeg239/eg178/bg11/bg9",
  "0/bg16/bg12/bg28/eg29/dg47/dfffffefffffcg23/bfffffdg17/bg11/bg47/bg11/ddg28/eg17/bg59/",
  "bg11/bg30/dg23/dffffdg29/ddg16/dg18/eg124/"]

/-- Packed bitset 5 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask5 : Nat := sunMask% [
  "g12/d5fffffdg16/ecg40/d5g10/ddfffffeffffe6g10/e7g40/eefffff7g35/7g11/efffffeg16/e6g137",
  "/5g23/7g41/dg11/dg11/7g29/7g83/7g40/eg233/ddg22/ddg41/dg10/dg162/7fffffeg71/efffff6fff",
  "ff6g10/eg96/efffff6g17/7g257/dg23/7g11/dg53/eg29/dg22/ecg65/efffffdg22/ddffffddg23/5ff",
  "fffdg46/d7g101/7g17/efffff7g11/6g41/7fffff7g113/7fffff7g94/eg83/efffffdfffffeg17/d5fff",
  "fdg17/dg59/d7fffff7ffffddfffff7g107/7g11/7g23/dg17/5fffffdfffffdg29/7g17/eg17/6g17/7ff",
  "ffeeg23/7g47/efffff6ffffe6g10/eeffff"]

/-- Packed bitset 6 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask6 : Nat := sunMask% [
  "g102/7g11/7g42/eg53/bg11/eg11/eg16/7g23/eeffff7g35/6g23/eeffffefffff6eg16/7fffff7g113/",
  "bfffff3g17/bg11/bg29/eg17/7fffff6g95/eg17/7fffff6g11/7g24/bg17/bffff3bg34/7bg10/bbg10/",
  "7g11/7g17/7fffff7g113/3g23/bbffffbbffffbg29/7bg58/7g23/bfffffbg65/eg23/aeg22/bg47/bg23",
  "/eg281/efffff7g35/6g24/effffefffff6g83/6g23/7fffffeg168/eg100/7g23/3g53/bg11/bfffff7g2",
  "3/bbg22/bbg52/bg12/bg22/7fffffeeg58/eg17/7fffff6effffeg149/aeg16/bfffff3bg34/eg17/3bff",
  "ff7effffbbffff6eg46/7g35/7g161/"]

/-- Packed bitset 7 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask7 : Nat := sunMask% [
  "g13/7ff7g20/9ff7g38/dg11/9fffffbff3ff7ff3fffffbg20/7fffffbfff6fffffff7ffffffffa7f7fff7",
  "fbffaeg16/bg20/3ffa6g19/7fffeg132/77ff7fffff6eg16/67ffffffddg29/5ff75ffffff7dfff4fffff",
  "ff7fffe55fffdffffffbg11/b7ffffbg12/5ffffb9g10/b9g21/5ffffff77g10/bdffff33g10/75fffdf7f",
  "ff57ffff7g16/7g17/eff7ffffffffeg17/7fffffff77g16/77ff7fffffef77ff7ff7g22/d9ffaeg12/d9f",
  "faefdfffd9dffacg16/bffffffffdfffdffffff9bffeg13/dfffbcffffecg16/3g19/ddfffdg10/bg26/df",
  "f75ffffff7fffb57ffff7g18/3ffff7ffffff37g29/dfffd99fffdg25/7fff7g12/77fff7g18/bg11/bfff",
  "3fffffeg11/7g35/7g11/7g11/bg11/2fffff2fffffffbg17/bbffaefffffffbg11/7fff7g22/bffffffff",
  "7ff77fffffffbffa6ffff77f7ff7efffffff7ffe6fffff7g17/7g13/bfff7fffff7g35/7g13/bg38/7fdff",
  "f7g11/7fffff7g37/dg21/7g24/7g25/dfffffffffefdfff5g23/7g23/4fffff7g11/dfffff4dg11/7fff7",
  "g14/dffffddffecg29/dg10/77g12/7fff777fff6edfff6c7fffe7g12/bfffbg14/5ff7fffffff75ffff99",
  "ffbg25/77ff7g13/7fff7g31/7g10/efffffff7ff7ffffff7g11/eg17/7ffffff77fff7ffffff77fff777f",
  "fff7g16/eg22/76g16/e677fff7bbg40/33ffbf3fff37ffffffb7ff2f7fffeg19/bbffbg24/5fffffdg25/",
  "7ff7g13/bfff37fffffff7ff3dffffff7g11/7fff7fffff7cg12/dfff6f7fffffdfffecg17/dg30/7fffef",
  "5fff6cg18/bfffbf9bffecg12/9bffecffffffb9ffacg17/dg19/bffadbfffbfffffaed9fffeg24/9ffff7",
  "g18/7ffff7g30/dffff5g11/dbg11/9fffff7ffff53g17/9dg11/dfffffdffff7dffff9dg20/3fffffff55",
  "g10/37ffbf77ffff7fff3fbdg130/"]

/-- Packed bitset 8 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask8 : Nat := sunMask% [
  "g91/dg119/bg197/dg41/dg16/ddg22/bg23/bg12/dg47/bg11/dg148/ddg17/bfffffdg46/9bg16/dg263",
  "/bg264/bg59/bg40/dg59/dg84/dg484/bg41/bbg16/bg239/dg23/bfffffdg17/bbg53/bg16/d9g118/bg",
  "30/dg23/dffffbg29/dg11/bg149/"]

/-- Packed bitset 9 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask9 : Nat := sunMask% [
  "f67fffffffff445fff55ffffccdfff667fffccdfff66ffffccdfffffffff6cg10/dddfff755fff4cdfff54",
  "5fff4c5fff677fffdddfffe77ffffdfff7ffffffecfffcffffff7cfff466fff664fff466fff6f4fff474ff",
  "f6g12/75fffd75fff5fcfff474fffcecfffcedfffefdfffd66fff6c4cfc7ffffffc4efecd5dfd5cfcfc4f7",
  "fff7c4dff4f5dff5c4cfc4c4fff4e6ffe7ffffffd5dfd5f5dff5cccfd4d4cfccfefff6c5efc4dddfdde6ef",
  "e64d4fd6ffffff554fdccf4fd4cdffd4ffffff455fd46f4fdcffffff45ffd465ffd5ffffff555fd5d55fd5",
  "6d4fd4554fdcffffff65efd4ddffdd67efffffcfcfffffff465fcf464fdc5f5ffdf6efee5f5fdde64fcc57",
  "5fdd46ffdc6effcdffffff575fdf575fdf4f6fcc564fcf4e4fcc476fccffdfddfeefeed55fd7ffffffcfcf",
  "cfc44fd4g18/e44fc5c44fc4e6fff6e5ffc5ffffffdddfddd5ffd5cc4fc4d44fcccc6fc4f5efc4ddffdde6",
  "6fe6g121/44fc6ffffff444fcc444fd44f4fc4666fe6ccdfccffffff444fc66fffdc66ffe7g12/755fd5fd",
  "5fd5544ffcffffff456fc4dddffd676fe644cfe6ffffff544fece44ff44c4fe4777ff7565fe4644ff4cccf",
  "ec44fff464ffe7ffffff575ff57d5ff56f5fe5766fee6e6fe6ffffffdddffd6f6ff6664ff6ffffff664ffd",
  "6e4fffee4ff5666ff6665ff4efcffc664ff4eefffcf7fff5ffffff775fff775ffd6e4ff4f64ffc6e4ff467",
  "6ff4ffdffd6f6ffe444fd6g12/666ff64c4fc4666fef4fdfc46fffc455fff5c4ffd46cffc7g12/5d5fd5fc",
  "4fff5c4fccfc4fc445ffc4dddffd776fe6667fe7ffffff555ffd444fd56c4fd5666fef64ffc5646fcf55ff",
  "d5ccffdd6fffc5ffffff777fff5d5fd5ffffffdccfed4c4fcf4f6fc5dfdffde66fe766efeg13/444fdf4c4",
  "fcf666fef445fef74ffef444fcfffffff64ffcfffffff555fdfffffff7f5fdf544fcf4c5fcf456fcfdddff",
  "f777ffff4dfe6ffffff44cfccf4cfd75fcfe4ffffff64ffc46fcfc644cfc544ffd4ecffcdffffff55dff5f",
  "fffff5fdfd555cfcc5fdfd545efc4dddfdd6fefe6644fc6ffffff755fdfefcffcfc4fc6ffffffe4dfcefff",
  "fffe54fc466ffd464ffc5g12/7f5fd56c4fc4744fcfefcfce656fccfdffddf6ffe64f4fc6ffffff4d5ffc4",
  "d4fd45d5fd56f6fe64d5fcc6dffc4fdcfcc6ffff66dffc5ffffff5d5fd55d5fd5ffffffddcfcc4d4ff5g30",
  "/cf6fcccf6fd4cdffc4ff7fffcf7fe6f47fc4ecefccc4ffd4e4ffc5fffffff77ffff57fd5cc6fc4d46ffcd",
  "cefccf56ff4ddffdde67fe6dfdfdfffffff575fdd575fd55fffd5777ff7575fd5f75fd5d75fd5dfffddf7f",
  "fd5ffffff575ff5575ff55f5fd5ffffffdffffdffffdfdfdfdd777ff767fff6ffffffe7effee7eff66ffff",
  "767eff667fff677eff7ffffff67fff667fff7ffffff77g10/6g11/6feff6efeffeffffff67efff465fc7ff",
  "ffff445fcc4f5fd44c5fc4667fe7ffffff647fce465fc444ffd465ffcfffffff555fd5dddfddecdfcc555f",
  "cc4c5fc4677fe6dfdfdfeefffe444fcffffffff44fcdccffdc5d5fd5e66fe6445fc46e6fe6666fe6ccffdc",
  "64ffc5ffffff555fd5555fd57d5fd5544fcc4c4fcf456ff4dddfdf666fe6444fd6ffffff444fcdcc4ff44c",
  "4fc6666fe64f7fc46e7fe6c46fc465fff46fffd5ffffff57ffd55f5fdd6c4fc4df4fcc4d4fc6576fc4dddf",
  "ddf66fe6f44ff6fffffffcdffcf4cff4fccff4f66ff7f55ff4f55ff5f44ff4f4fff4f4g11/55ffffd5ff5f",
  "c4ff5f44ffcfceffcf56ff4fffffff66ff6444fc6ffffff544fcc445fd44f4fc4666ff65d5fd5644fc4777",
  "ff755fff564fff5ffffff555fd5755fdf4f4fc4746fcc4c4fc6657fe4dddfdd666ff6"]

/-- Packed bitset 10 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask10 : Nat := sunMask% [
  "f67fffffffff445fff55ffffccdfff667fffccdfff66ffffccdfffffffff64g10/dddfff755fff4c5fff54",
  "5fff4c5fff677fffdddfff677fff75fff7ffffffecfffcffffff7cfff466fff664fff466fff6f4fff474ff",
  "f6g12/75fff575fff5fcfff474fffcecfffcedfffefdfffd66fff6c4cfc7ffffffc4efecd5dfd5cfcfc4f7",
  "fff7c4dff4f5dff5c4cfc4c4fff4e6ffe7ffffffd5dfd5f5dff5cccfd4d4cfccfefff6c5efc4dddfdde6ef",
  "e6454fd6ffffff554fdc4f4fd44dffd4ffffff455fd46f4fd4ffffff45ffd465ffd5ffffff555fd5555fd5",
  "6d4fd4554fdcffffff656fd4ddffdd676fffff4fcfffffff465fcf464fdc5f5ffdf66fee575fdd664fcc57",
  "5fdd46ffdc66ffcdffffff575fdf575fdf4f6fcc564fcf4e4fcc476fccffdfddfeefeed55fd7ffffffcfcf",
  "cfc44fd4g18/e44fc5c44fc4e6fff6e5ffc5ffffffdddfddd5ffd5cc4fc4d44fcccc6fc4f56fc4ddffdde6",
  "6fe6g121/44fc6ffffff444fcc444fd44f4fc4666fe6ccdfccffffff444fc64fffd466ffe7g12/755fd5fd",
  "5fd5544ffcffffff456fc4dddffd676fe6444fe6ffffff544fec444ff44c4fe4777ff7565fe4644ff4cccf",
  "ec44fff464ffe7ffffff575ff5755ff56f5fe5766fee6e6fe6ffffffdddffd6f6ff6664ff6ffffff664ffd",
  "664fff6e4ff5666ff6665ff4efcffc664ff4eefffcf7fff5ffffff775fff775ff56e4ff4f64ffc6e4ff467",
  "6ff4ffdffd6f6ff6444fd6g12/666ff64c4fc4666fef4f5fc46fffc455fff544ffd464ffc7g12/555fd5fc",
  "4fff544fccfc4fc445ffc4dddffd776fe6667fe7ffffff555ffd444fd54c4fd5666fef44ffc5646fcf55ff",
  "d5ccffdd6fffc5ffffff777fff555fd5ffffffdccfed4c4fcf4f6fc5dfdffd666fe7666feg13/444fdf4c4",
  "fcf666fef445fef74ffef444fcfffffff64ffcfffffff555fdfffffff7f5fdf544fcf4c5fcf456fcfdddff",
  "f777ffff4dfe6ffffff44cfccf4cfd75fcfe4ffffff44ffc46fcfc644cfc544ffd4ecffcdffffff55dff5f",
  "fffff5fdfd555cfcc5fdfd545efc4dddfdd6fefe6644fc6ffffff755fdfefcffcfc4fc6ffffff645fc6fff",
  "fff654fc466ffd464ffc5g12/7f5fd56c4fc4744fcfefcfce656fc4fdffddf6ffe64f4fc6ffffff4d5ffc4",
  "d4fd45d5fd56f6fe64d5fc46dffc4fdcfcc6ffff66dffc5ffffff5d5fd55d5fd5ffffffddcfcc4d4ff5g30",
  "/cf6fcccf6fd4cdffc4f77fffcf7fe6f47fc4ccefccc4ffd4e4ffc5fffffff77ffff57fd5cc6fc4d46ffcd",
  "cefccf56ff4ddffdde67fe6dfdfdfffffff575fdd575fd55fffd5777ff7575fd5f75fd5575fd5dfffddf7f",
  "fd5ffffff575ff5575ff55f5fd5ffffffdffffdffffdfdfdfdd777ff767fff6ffffff67effe67eff66ffff",
  "767eff667fff677eff7ffffff67fff667fff7ffffff77fff7ffffff6g11/6feff6efeffeffffff67efff46",
  "5fc7ffffff445fcc4f5fd44c5fc4667fe7ffffff647fc6465fc444ffd465ffcfffffff555fd5dddfddecdf",
  "cc555fcc4c5fc4677fe6dfdfdfeefffe444fcffffffff44fcdccffdc5d5fd5666fe6445fc4666fe6666fe6",
  "ccffdc64ffc5ffffff555fd5555fd57d5fd5544fcc4c4fcf456ff4dddfdf666fe6444fd6ffffff444fcd44",
  "4ff44c4fc6666fe64f7fc4667fe6446fc445fff46fffd5ffffff57ffd55f5fd56c4fc45f4fcc4d4fc6576f",
  "c4dddfddf66fe6f44ff6fffffffcdffcf44ff4fc4ff4f66ff7f55ff4f55ff5f44ff4f4fff4f4g11/55ffff",
  "55ff5fc4ff5f44ffcfceffcf56ff4fffffff66ff6444fc6ffffff544fcc445fd44f4fc4666ff6555fd5644",
  "fc4777ff755fff564fff5ffffff555fd5755fdf4f4fc4746fcc4c4fc6657fe4dddfdd666ff6"]

/-- Packed bitset 11 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask11 : Nat := sunMask% [
  "66f66ea2f26ae6f76ef2f72affffff22f26baaf22f22f2ba2af62af6ff3b36ff2fffffffa6f22ab2f26a73",
  "ff3bbbfbbbf3f3bb6ff66efbf2aa73f62a66f77ea2f32a26f7eag12/62f37af2f32b22f3aa62f32a36fffa",
  "22ff2bffffffaefbaaa2f32a33f33bfbfbfbbbfbbbeeffef33f3aa76f76e66f66ff2f22a26f22ab3f33bff",
  "ffff22f26a22f32b23f2aa77f77f26ff3f33ff3ffffffff2f22aa2f26a33f33bbbfbbb37f3fb66f66f27f6",
  "aa36f72e77f77ff3ff3b7ff33b73f33bfffffffbfbfb73f33b73f3bb7bf33b7fff3bfbffbbfffffff3f33b",
  "fbffbf73f33ffbfbbb73f33f77f77g12/b6ff67faffa2f3ff33f3ff32fffffff2ff26f2ffa2faffbaf2ff2",
  "2f2fffff2fff2fffffffaff23faffeaf3ff3ffffffffbff33f6ff66f2ff2af3ff62ffff7ffbaff2a2ff72a",
  "faf76eg13/af62bfaf6aaaefeaa2eff3a2aff2bffffffaaf62aabfeaa7ff7ffbbffbb3ff73b6ef76e2bf6a",
  "f3ff62f6ef66eb3f33be6f66e22f32affffff22f2faaaffab2ff2ba66f66e26ff3aaaffabffffffb7f33ba",
  "2f2fa33f33bbbfbfb33f33b66f66e23f2aa32f62f76fe6ff6ff7f77fe7f76ff6fffffff76ff6f7efe6f7ef",
  "eefffffff76ff7f76ff6ffffffff6fffff6fe6f77g16/76fefffffffffefeeff6f66eb3f33bb6ff2ab2f3a",
  "afffffff2f26ab2f22bb2f3afbffaaab6ff3af6ff6g13/b2f23fb3f33bffffffb3f33bffffffbbfaaag13/",
  "3fa2ef6fa6a26ff2affffff2ffb6e2ffa7b22faaa22fa3aaeffba22ff2bfffffff3fb3bf3fb3b33fb3fbbf",
  "bbbfffffff6fe6e33faaa32fe2affffffaff26affffff2efbeaffffff26f26afefaaf37f3fb3ef22a26ff3",
  "a66ff2bffffffa6f22afefaeaffffffbfffbbf7f33b6fff6e27f2fa36f6aa66f6fea2f2fa27fffe22f3fef",
  "fffff66fefe22f2fbffffff22f2fa26fffag13/7f3fba2f3fa33f3fbbbfbffffffff77f7ff23f2fa32f6fa",
  "66f6fea6f23b26f6fa26ff3affffff66f77e22f23b33f3bf33ff3bf6ff3aaaffbbg12/a2f2fa77f7fffbfb",
  "bfb3f33b6ef67eabfabef2f63a66f66feef23ffefaaf66f32fffffff66f26fe6f2ff66f2bf66f22f7fff3f",
  "eeffafffffffe6f22fe6f22f77f3fffffbbf77f3bff6f6ef6ff2af76f62f66f6fea2f22af6ff2af2fb2aff",
  "ffff22f26b66f66fffffff33ff3fa6ff7a2aff2bffffffaff2ffaff22affffffbbfbbfb3f33b77f66ea3f2",
  "aa32ff2a77f77fa2f22e26f22f63f32effffff22fa6e2ef22f23f2aeaafaae26ff7e22ff2ffffffff6f33e",
  "e6f66e73f33fbbfbbfb7f33ff6f66f67f6eeg18/2ef23ag12/3bf37b2af22bfafafa2af22a3eff3a6eff6f",
  "ffffffaaf22aaaf62abbfbbbbbffbb3bff3b6ef66e2bf2aa3ffe2affffffbaff2bf6f2ab32f32bffffffb2",
  "f26bfaf22b33f2abffffff36ff3b32ff2bffffffb6f22bffffff33f33bbbffbb3bf33b76feff33f2ab36fe",
  "2b66f66ef2f22affffffaafbaaffffff2ff26a22f22b22f2aa22f26a66ff7ef6ffabffffffbff33bg12/bb",
  "fbbf37f33b76f66e23f2af32f62a66ff6fa7ff2f66ff6f26ff2fffffffbfff7fffffffaeffaf2fff2fffff",
  "ff27ff6fffffffafff2faeffaf37ffbfbfffbf37ff3f66ff6f27ffafbeffeg121/66f7ffaafbff66ffffaa",
  "fbffffffff6ff7ff33ffff22f3ffaafbffa6g16/a2fbffa2f3ffbbfbffbbfbff37f3ff7ef7ff23f3ff76f7",
  "ff6ffeeef3f3bf6ef2aaf3f3bbfffffffffafa62f2ab62f3fa73f3bbe6ffba62ffabfffffff2f6aae2f2aa",
  "73f3fbfffbbb73f3fbeffeee63f2fa72f6aa7fff7ffafa2a3ffb3f2afb2fffffff2afa7a3bfb3b2afeae2a",
  "fa2a6eff7e2aff2fffffffaafa2befff6f3bfb3bbbfbbb3ffb3f6efe6e2bfaaa3afe2a"]

/-- Packed bitset 12 in the quad geo5r05pos x certificate. -/
noncomputable def certificateQuadGeo5R05PosXMask12 : Nat := sunMask% [
  "66f66ea2f26a66f76ef2f72affffff22f26b22f22f22f2ba22f62af6ff3b36ff2fffffffa6f22ab2f26a73",
  "ff3bbbfbbbf3f33b6ff66ef3f2aa73f62a66f77ea2f32a26f76ag12/22f37af2f32b22f3aa22f32a36fffa",
  "22ff2bffffffaefbaaa2f32a33f33bfbfbfbbbfbbbeeffef33f3aa76f76e66f66ff2f22a26f22a33f33bff",
  "ffff22f26a22f32b23f2aa77f77f26ff3f33ff3ffffffff2f22aa2f26a33f33bbbfbbb37f3fb66f66f27f6",
  "aa36f72e77f77ff3ff3b7ff33b73f33bfffffffbfbfb73f33b73f3bb73f33b7fff3bfbffbbfffffff3f33b",
  "fbffbf73f33ffbfbbb73f33f77f77g12/b6ff67faff22f3ff33f3ff32fffffff2ff26f2ff22faffbaf2ff2",
  "2f2fffff2fff2fffffffaff23faffeaf3ff3ffffffff3ff33f6ff66f2ff2af3ff62f7ff7ffbaff2a2ff72a",
  "faf76eg13/af62bfaf6aaaefeaa2eff3a2aff2bffffffaaf62aabfeaa7ff7ffbbffbb3ff73b6ef76e2bf6a",
  "f3ff62f66f66eb3f33b66f66e22f32affffff22f2faaaffab2ff2ba66f66e26ff3aaaffabffffffb7f33ba",
  "2f2fa33f33bbbfbfb33f33b66f66e23f2aa32f62f76fe6ff6ff7f77fe7f76ff6fffffff76ff6f76fe6f76f",
  "eefffffff76ff7f76ff6ffffffff6fffff6fe6f77ff7g13/76fefffffffffefeeff6f66eb3f33bb6ff2ab2",
  "f32affffffb2f26ab2f22bb2f3afbffaaab6ff3af6ff6g13/b2f23fb3f33bffffffb3f33bffffffbbfaaag",
  "13/3fa2ef6fa6a26ff2affffff2ffb6e2ffa7b22faaa22fa3aaeffba22ff2bffffffb3fb3bf3fb3b33fb3f",
  "bbfbbbfffffff6fe6e33faaa32fe2affffffaff26affffff26f36affffff26f26afefaaf37f3fb36f22a26",
  "ff3a26ff2bffffffa6f22afefaeaffffffbfffbbf7f33b6fff6e27f2fa36f62a66f6fea2f2fa27fffe22f3",
  "feffffff66f6fe22f2fbffffff22f2fa26fffag13/7f3fba2f3fa33f3fbbbfbffffffff77f7ff23f2fa32f",
  "6fa66f6fea6f23b26f6fa26ff3affffff66f77e22f23b33f3bf33ff3bf6ff3aaaffbbg12/a2f2fa77f7fff",
  "bfbbf33f33b66f67eabfabef2f63a66f66fe6f23ffefaaf66f32fffffff66f26f66f2ff66f2bf66f22f7ff",
  "f3feeffafffffffe6f22fe6f22f77f3fffffbbf77f33ff6f66f6ff2af76f62f66f6fea2f22af6ff2af2f32",
  "affffff22f26b66f66fffffff33ff3f26ff7a22ff2bffffffaff2ffaff22affffffbbfbbf33f33b77f66e2",
  "3f2aa32ff2a77f77fa2f22e26f22f23f32effffff22f26e26f22f23f2aeaafaae26ff7e22ff2ffffffff6f",
  "33ee6f66e73f33fbbfbbf37f33ff6f66f67f6eeg18/2ef23ag12/3bf37b2af22bfafafa2af22a3eff3a6ef",
  "f6fffffffaaf22aaaf62abbfbbbbbffbb3bff3b6ef66e2bf2aa3ff62affffffb2ff2bf6f22b32f32bfffff",
  "f32f26bf2f22b33f2abffffff36ff3b32ff2bffffffb6f22bffffff33f33bbbffbb33f33b76f6ff33f2ab3",
  "6f62b66f66ef2f22affffffaafbaaffffff2ff26a22f22b22f2aa22f26a66ff7ef6ff2bffffffbff33bg12",
  "/bbfbbf37f33b76f66e23f2af32f62a66ff6fa7ff2f26ff6f26ff2fffffff37ff7fffffffaeffaf2fff2ff",
  "fffff27ff6fffffffafff2faeffaf37ff3fbfffbf37ff3f66ff6f27ffafbeffeg121/66f7ffaafbff66fff",
  "faafbffffffff6ff7ff33ffff22f3ffaafbff26g16/a2f3ffa2f3ffbbfbffbbfbff37f3ff76f7ff23f3ff7",
  "6f7ff6ff6eef3f3bf66f2aa73f3bbfffffffff2fa62f2ab62f3fa73f3bb66ffba62ffabfffffff2f6aae2f",
  "2aa73f3fbfffbbb73f3fbeffeee63f2fa72f6aa7fff7ffafa2a3ffb3f2afb2fffffff2afa7a3bfb3b2afea",
  "e2afa2a6eff7e2aff2fffffffaafa2befff6f3bfb3bbbfbbb3ffb3f6efe6e2bfaaa3afe2a"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2880/"])
private noncomputable def m2 : Nat := certificateQuadGeo5R05PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo5R05PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo5R05PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo5R05PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R05PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo5R05PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo5R05PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo5R05PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo5R05PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := (sunMask% ["g2880/"])
private noncomputable def m13 : Nat := (sunMask% ["g2880/"])
private noncomputable def m14 : Nat := (sunMask% ["g2880/"])
private noncomputable def m15 : Nat := certificateQuadGeo5R05PosXMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo5R05PosXMask10
private noncomputable def m16 : Nat := (sunMask% ["g2880/"])
private noncomputable def m17 : Nat := (sunMask% ["g2880/"])
private noncomputable def m18 : Nat := (sunMask% ["g2880/"])
private noncomputable def m19 : Nat := (sunMask% ["g2880/"])
private noncomputable def m20 : Nat := certificateQuadGeo5R05PosXMask11
private noncomputable def m20c0 : Nat := certificateQuadGeo5R05PosXMask12
private noncomputable def m21 : Nat := (sunMask% ["g2880/"])
private noncomputable def m22 : Nat := (sunMask% ["g2880/"])
private noncomputable def m23 : Nat := (sunMask% ["g2880/"])
private noncomputable def m24 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [7276]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 24 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [63802, 47224, 7335, 18357, 27160, 43514, 134941, 109094, 85497, 53891, 30406, 88760, 43608,
    204265, 43554, 63962, 43896, 7530, 192584, 85606, 45444, 87378, 24174, 74029, 47375, 74844,
    18560, 64281, 47547, 27501, 27448, 84666, 54255, 7831, 222101, 222133, 76834, 7927, 7946,
    183769, 500, 76518, 8141, 175884, 109115, 19425, 149263, 194780, 189815, 74170, 757, 26487,
    141870, 131500, 709, 205998, 190449, 257364, 176534, 118356, 167942, 64499, 43820, 131437,
    100982, 131776, 133205, 211889, 48151, 48162, 65411, 220017, 131638, 41402, 961, 151700,
    273414, 94736, 228584, 24490, 26322, 71809, 54691, 8705, 8307, 110857, 19074, 20247, 189861,
    73584, 211371, 45813, 140055, 85928, 74890, 200272, 54018, 48256, 43911, 8328, 8410, 32833,
    135635, 144944, 36877, 72136, 73786, 231016, 88474, 169519, 149362, 140067, 248028, 220296,
    112241, 48826, 169982, 58286, 206913, 21032, 21045, 65337, 75267, 206954, 50480, 201015,
    212701, 10603, 135622, 36113, 48115, 144400, 142385, 2086, 268087, 255759, 69677, 149272,
    55427, 128961, 65162, 267254, 200657, 216681, 31238, 2270, 27782, 55250, 121972, 106396,
    206588, 10068, 212546, 28115, 135524, 195508, 181705, 135814, 36942, 2451, 195613, 9689, 9198,
    165388, 45848, 197511, 10233, 96207, 188603, 109704, 205393, 184290, 184318, 94364, 92722,
    199567, 112974, 145342, 162054, 125876, 154629, 145667, 168586, 166457, 50294, 169668, 269852,
    114605, 198912, 188654, 122668, 161897, 195764, 96576, 72739, 85020, 57424, 37515, 58434,
    238014, 12706, 11661, 80222, 102954, 111483, 156924, 99269, 20307, 131649, 46593, 125847,
    48871, 206863, 192800, 238625, 177252, 10101, 88113, 3161, 214323, 65232, 131909, 48637, 2411,
    25187, 195591, 2432, 44166, 49139, 41683, 33004, 85876, 88971, 212408, 216186, 69402, 190765,
    259877, 56781, 56814, 10988, 112088, 233626, 79944, 71203, 79970, 129039, 66540, 168990,
    262756, 106862, 45553, 86095, 2577, 44496, 28221, 95130, 169224, 70025, 184443, 247714, 89737,
    233745, 56467, 79559, 58454, 184492, 232933, 42493, 89775, 58551, 163764, 1638, 65546, 128810,
    119953, 55693, 199950, 129125, 109051, 49452, 197646, 84073, 80046, 78489, 120099, 220342,
    133796, 225416, 216819, 122760, 260732, 272632, 114890, 177508, 267820, 93285, 170186, 268211,
    273594, 251172, 243248, 145900, 184719, 289958, 271357, 115109, 195948, 272687, 241018,
    272702, 38082, 212808, 152470, 286438, 283044, 170311, 177599, 86660, 193291, 4399, 170333,
    269988, 4490, 231234, 133348, 115280, 38233, 13426, 44893, 67377, 284626, 229886, 170607,
    144199, 165960, 185026, 201664, 274741, 239876, 288393, 222610, 201699, 272747, 149884,
    166916, 137438, 59810, 286165, 143138, 185209, 281069, 162511, 129916, 43451, 5078, 38775,
    115570, 262361, 240128, 5137, 243381, 88496, 203932, 207751, 191407, 14423, 289978, 256556,
    107131, 14500, 50991, 14571, 275583, 25795, 81433, 185325, 249184, 272801, 32152, 112404,
    234149, 152883, 255922, 73167, 221156, 197871, 224432, 234251, 128333, 272929, 153294, 218712,
    232562, 219596, 67829, 120257, 138084, 143336, 103873, 221317, 103903, 214994, 283374, 289990,
    229400, 147269, 255940, 15583, 270065, 52245, 193857, 258161, 164442, 265029, 15954, 214685,
    126950, 272978, 167278, 202600, 268902, 6414, 287770, 280054, 111578, 233126, 40231, 258483,
    218976, 117245, 224946, 236536, 271414, 62388, 269324, 125005, 228143, 138812, 23397, 193112,
    230607, 159049, 16898, 110659, 230620, 273012, 82898, 52842, 139006]
private theorem eq2c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [225045, 259447, 219645, 125125, 277861, 239493, 273080, 171131, 288976, 62703, 68444, 35103,
    110751, 290004, 256919, 285610, 221751, 216303, 154069, 203113, 175486, 171227, 17326, 205325,
    63014, 280164, 186980, 166276, 244539, 17758, 273128, 273520, 223278, 172480, 280698, 63532,
    154335, 218244, 23706, 18005, 226685, 209658, 83533, 139510, 23746, 43490, 149030, 240197,
    108988, 23785, 268079, 279782, 139565, 267781, 244033, 154470, 107629, 159806, 264529, 95943,
    35350, 53742, 267480]
private theorem eq2c450 : m2c0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [22, 18324, 47238, 23857, 35955, 118278, 127060, 26200, 63991, 63948, 193264, 64034, 18734,
    118304, 53830, 30820, 47018, 33176, 210536, 94676, 131514, 131471, 209805, 120815, 200211,
    68993, 74909, 64447, 30311, 30341, 127532, 231454, 79104, 43154, 54904, 43786, 19261, 8655,
    77048, 210522, 47082, 48325, 131576, 871, 192629, 26478, 41608, 8593, 92810, 27683, 70091,
    58533, 94854, 64612, 24575, 8726, 180420, 34141, 48277, 8210, 2148, 27914, 183377, 77322,
    10756, 48500, 71969, 163777, 163873, 34150, 242406, 21421, 163795, 211974, 75118, 48683,
    149436, 49193, 182433, 225371, 140211, 55321, 21982, 144512, 1066, 64392, 1035, 192655, 46552,
    42496, 9031, 135381, 223397, 184140, 98887, 65484, 169536, 113938, 151750, 200912, 122039,
    127549, 48604, 44146, 34164, 2342, 122226, 27813, 141962, 235570, 212429, 49270, 11920,
    219480, 140779, 80557, 273621, 136161, 177215, 96625, 220555, 216670, 12664, 83931, 89759,
    192851, 96645, 114116, 145574, 149744, 95381, 12863, 231321, 38552, 273208, 243359, 274708,
    273218, 207536, 273723, 290017, 261370, 157759, 22535, 14249, 281706, 59898, 129883, 279875,
    230052, 173299, 45081, 137661, 157821, 208246, 74768, 78129, 143280, 224478, 267031, 15305,
    70288, 241526, 224603, 126759, 73236, 290042, 249045, 51870, 23161, 270149, 118953, 224884,
    275366, 16715, 290060, 82722, 62305, 230546, 153724, 232483, 138882, 62452, 52764, 228247,
    121419, 92076, 187212, 17912, 284211, 209638, 92127, 218211, 287702, 187374, 87134, 222367,
    168916, 214193, 18260, 41197, 273608]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [32765, 76159, 93, 27183, 35883, 7369, 18506, 18557, 74074, 18596, 27312, 68846, 149214, 33932,
    74863, 36100, 160903, 188981, 172147, 11475, 67069, 101880, 66200, 26456, 9357, 216122, 55415,
    94790, 2116, 76309, 55343, 140661, 80334, 140237, 229866, 119713, 30061, 94950, 97043, 226749,
    3901, 128664, 122595, 65391, 274735, 45044, 288835, 139266, 53609, 263576]
private theorem eq4 : m3 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [68766, 214876, 7327, 107645, 53767, 7301, 63891, 203633, 47277, 23919, 70624, 105826, 18506,
    18557, 142319, 35425, 134900, 30298, 7344, 87330, 24140, 7618, 127023, 54104, 604, 30446,
    70714, 18676, 139979, 200137, 149296, 77405, 232918, 136251, 64602, 181288, 34043, 26713,
    71950, 235532, 200386, 200400, 140515, 152187, 223424, 218353, 172147, 42911, 21950, 11475,
    70046, 154823, 114530, 66053, 37917, 67069, 152144, 101880, 13076, 58481, 155577, 136729,
    140883, 140395, 274735, 45044, 110392, 270410, 213326, 110536, 217772, 242970]
private theorem eq5 : m3 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [76159, 214876, 93, 107645, 31137, 134900, 7301, 23919, 53767, 27183, 18557, 7344, 63884, 87330,
    46796, 68846, 76757, 31411, 19127, 232897, 139979, 18676, 181288, 36100, 280922, 106234,
    110134, 44275, 94950, 226057, 181647, 66202, 26713, 29944, 19398, 84649, 71950, 235532,
    200408, 1677, 140186, 160903, 188975, 171980, 108187, 154823, 30061, 101880, 214493, 155577,
    140395, 45044, 257656, 270414, 288835, 166176, 240044, 273380, 148950]
private theorem eq6 : m3 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [32765, 68766, 27183, 7327, 42339, 30298, 53767, 47277, 7301, 93, 18506, 87330, 110, 7344, 142,
    27316, 182295, 263761, 31429, 64143, 200137, 70714, 64602, 74863, 79624, 121992, 78513,
    129321, 128664, 78557, 989, 70794, 34043, 26456, 1425, 54091, 71950, 235532, 200394, 34294,
    106413, 188765, 188981, 26668, 48814, 172147, 70046, 37891, 66053, 152144, 122595, 274735,
    110540, 270511, 263576, 290065, 141775, 166078, 63783]
private theorem eq7 : m3 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [23885, 193375, 7327, 107645, 53767, 7301, 18348, 188517, 63891, 203633, 188544, 35986, 78337,
    63859, 88047, 47405, 35970, 183196, 7344, 87330, 64171, 181433, 53830, 30820, 7545, 88731,
    142319, 35425, 24140, 7618, 53931, 53950, 36028, 47497, 70714, 18676, 47018, 33176, 134900,
    30298, 205230, 33516, 64359, 206357, 18506, 18557, 8051, 131364, 8009, 151646, 43545, 41202,
    142138, 215464, 127021, 54104, 149231, 69165, 54301, 100789, 33310, 100806, 200211, 68993,
    30555, 176549, 47082, 131576, 19253, 8647, 64602, 181288, 1220, 77158, 64470, 199795, 194701,
    808, 71805, 106223, 1035, 100692, 1309, 25075, 42496, 221990, 106228, 121992, 216571, 56761,
    41608, 92810, 34016, 34043, 26713, 47986, 24575, 34141, 119853, 94710, 154579, 181073, 55948,
    204420, 79415, 204463, 176852, 122226, 27813, 65263, 160903, 188981, 56219, 165433, 235570,
    199579, 80319, 184110, 169646, 33256, 101612, 11920, 37676, 169772, 160063, 49368, 65294,
    28480, 190629, 72445, 129157, 65821, 205423, 152316, 127607, 261063, 161679, 4023, 80557,
    11513, 102522, 12664, 12687, 192851, 165570, 145572, 50897, 58580, 1070, 64396, 94659, 48277,
    8210, 27848, 1459, 71950, 55826, 225652, 235532, 141873, 140422, 55088, 211395, 46577, 233703,
    111681, 152187, 169608, 55274, 128748, 223424, 133843, 135781, 205375, 133000, 10798, 145002,
    72391, 189788, 194033, 101575, 256055, 168629, 106693, 112226, 102000, 258980, 10940, 65731,
    119290, 65765, 163898, 169800, 263834, 12086, 108609, 11144, 50689, 3314, 84845, 156772,
    189975, 86269, 3976, 223514, 96790, 11197, 37754, 172147, 42911, 21950, 79547, 77270, 70046,
    154823, 149296, 187658, 114530, 25564, 66053, 25588, 37917, 37941, 136251, 152144, 101880,
    13072, 58481, 155577, 204273, 136729, 34785, 140883, 140395, 3922, 76634, 267803, 132074,
    76419, 262557, 268660, 267381, 97197, 195956, 267530, 257219, 217170, 126120, 210165, 284459,
    203958, 127327, 199954, 120717, 14659, 247541, 143280, 126193, 121461, 275193, 70288, 51690,
    246904, 270410, 241526, 185974, 193815, 252422, 213513, 210411, 39784, 290090, 147705, 82420,
    121320, 104333, 62170, 110536, 186532, 224884, 68200, 16720, 230546, 233319, 70451, 210471,
    228247, 52827, 217864, 251836, 264097, 213850, 264222, 271747, 255418, 118010, 245740, 284221,
    228560, 105592, 63649, 273608]
private theorem eq8 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22, 18324, 68766, 214876, 70628, 105830, 47277, 23919, 47238, 23857, 85555, 105901, 84649,
    54091, 54904, 43786, 8593, 27683, 24653, 30529, 77405, 232918, 110392, 290042, 62305, 242970]
private theorem eq9 : m8 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [7276]
private theorem eq10 : m8 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7276]
private theorem eq11 : m8 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [7278]
private theorem eq12 : m8 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [7276]
private theorem eq13 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [7278]
private theorem eq14 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, -3, -1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [76159, 63802, 35869, 70599, 188523, 31137, 63884, 18557, 131347, 46796, 23967, 63991, 205341,
    30311, 27222, 43587, 7545, 64171, 68842, 64230, 7638, 92553, 399, 85584, 85666, 206248, 94634,
    183608, 230966, 36100, 626, 35537, 200211, 7976, 8009, 7946, 175884, 500, 220228, 88071,
    112897, 33932, 206471, 126848, 74909, 209805, 73761, 35618, 226627, 19264, 180420, 19425,
    229712, 26487, 19127, 19261, 24343, 189834, 66202, 71817, 94667, 48256, 192629, 27840, 88841,
    119908, 24998, 135235, 192655, 92511, 206450, 176572, 141870, 92810, 140051, 24407, 19078,
    131546, 199836, 8955, 26357, 1210, 26277, 110857, 26478, 45813, 101056, 112134, 176408, 64612,
    1308, 76821, 131776, 96125, 140444, 36491, 184015, 205359, 269105, 165243, 36877, 142162,
    219846, 42527, 37601, 155342, 163764, 2116, 65521, 9950, 114024, 2270, 127549, 87602, 8404,
    65044, 72366, 96223, 72138, 169536, 98755, 88474, 65162, 113174, 151750, 106579, 176723,
    199039, 101148, 181589, 27782, 128748, 88113, 75118, 197511, 188603, 212345, 55343, 69402,
    50005, 80334, 122102, 8593, 216122, 55396, 71010, 109608, 31238, 181682, 140186, 27813, 49197,
    225371, 34223, 189788, 9742, 188975, 84011, 35565, 258237, 65270, 88411, 250171, 156406,
    122612, 56747, 183352, 212429, 37070, 69424, 50632, 50130, 142702, 166432, 31732, 77690,
    206913, 229866, 96972, 122419, 57424, 44275, 30061, 70091, 94950, 226057, 57464, 31799, 97043,
    223542, 89759, 233364, 226749, 102637, 142445, 102669, 12877, 120691, 98887, 101287, 1728,
    182433, 122446, 10233, 151809, 151955, 11920, 219480, 161783, 259877, 10940, 56791, 56814,
    56824, 49349, 165511, 133762, 181730, 112015, 150900, 89268, 79974, 30463, 145196, 50663,
    29900, 69868, 262756, 96335, 187711, 45553, 169668, 119173, 41512, 181540, 37879, 169855,
    20150, 24833, 172919, 194945, 90194, 228926, 140742, 161899, 77699, 37475, 273629, 140799,
    36797, 267509, 96576, 136161, 43301, 37515, 44759, 84092, 145493, 216656, 136226, 140860,
    67069, 144512, 87732, 101880, 97057, 222530, 10590, 114116, 140941, 222117, 135622, 10895,
    50036, 25255, 154614, 122241, 162035, 184387, 233713, 197642, 66575, 34554, 2519, 50194,
    50225, 166457, 30867, 80046, 30943, 93934, 2734, 101797, 58729, 96882, 90147, 34692, 172862,
    136634, 110134, 83890, 96625, 58454, 166150, 96653, 240823, 80239, 93177, 260126, 134044,
    279870, 276591, 190960, 145880, 166530, 226093, 75440, 285995, 97151, 269008, 280969, 67282,
    233941, 241018, 13271, 38082, 235652, 173539, 184790, 146049, 234034, 67377, 290098, 259090,
    177818, 269441, 13801, 283274, 157539, 74569, 191304, 75572, 269099, 277323, 97609, 38527,
    38552, 80960, 273208, 270216, 222933, 273218, 22492, 273723, 290122, 256259, 254968, 271036,
    288739, 261370, 45044, 281706, 272789, 73018, 45081, 146528, 279594, 205842, 100035, 115645,
    259200, 46283, 178162, 14396, 33131, 289978, 244169, 249164, 212283, 14496, 217189, 249181,
    107136, 285013, 249184, 273773, 14592, 259918, 287549, 115712, 207850, 217205, 278699, 14679,
    121133, 146753, 196385, 146787, 217253, 152993, 253034, 275082, 167102, 150593, 196475, 60569,
    185529, 51342, 199672, 146925, 273778, 5425, 15040, 178486, 15062, 116081, 15128, 176044,
    178577, 236271, 60967, 61002, 124082, 81801, 22960, 173939, 199138, 227596, 103673, 210337,
    273836, 126532, 227667, 286036, 167185, 237597, 231992, 143336, 221265, 232026, 153390,
    174063, 150839, 232046, 277999, 267636, 241526, 119221, 126759, 39534]
private theorem eq15c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [239155, 221317, 82086, 103930, 264184, 191773, 227723, 91380, 150088, 97920, 162974, 273981,
    88258, 53027, 286277, 62703, 160333, 258392, 40685, 194664, 218861, 68484, 239622, 107598,
    274029, 203387, 63311, 252010, 270621, 246607, 273520, 92096, 40797, 63461, 17912, 198196,
    277625, 203430, 166176, 209638, 218211, 240044, 92183, 198425, 280214, 187356, 92265, 141737,
    105539, 108988, 287718, 70580, 214185, 259643, 181175, 139565, 193204, 267781, 139639, 274050,
    203573, 284231, 226938, 203597, 274078, 267480]
private theorem eq15c450 : m15c0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1) (c15c0
  ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat := [7276]
private theorem eq16 : m15 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, 3, -1) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [7276]
private theorem eq17 : m15 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, 1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [7276]
private theorem eq18 : m15 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, 3, -3) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [7276]
private theorem eq19 : m15 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [32765, 47224, 18383, 70597, 18348, 42339, 18506, 110, 24100, 142, 139757, 63948, 7423, 30341,
    180225, 71533, 181433, 88731, 27316, 24948, 200050, 73549, 31385, 18836, 43065, 113215,
    108141, 132831, 36093, 74863, 235504, 111226, 68993, 92442, 151646, 500, 109115, 7946, 54378,
    149200, 8691, 33541, 27589, 120815, 64447, 200322, 164355, 47886, 8845, 200348, 8726, 149263,
    709, 19586, 54981, 8655, 31429, 144120, 26456, 54699, 94667, 26464, 43911, 27840, 85751,
    79030, 87409, 206388, 46552, 79188, 92494, 46816, 131500, 45809, 41608, 183744, 110861, 19572,
    36137, 1102, 76270, 21192, 69207, 192629, 19074, 41378, 140055, 1172, 94854, 69274, 221991,
    69287, 48162, 1558, 79572, 206976, 122011, 9897, 65123, 45933, 94790, 142166, 169519, 1638,
    199020, 76538, 9416, 128977, 65525, 152399, 229788, 2342, 181705, 212576, 8326, 55078, 80277,
    73661, 149272, 72136, 113938, 88472, 113985, 135489, 65224, 3176, 34164, 24798, 168541, 25187,
    10798, 195613, 109922, 165388, 49193, 10233, 56747, 140661, 69410, 161412, 190765, 140237,
    27683, 9357, 134761, 168422, 195508, 197498, 30832, 75114, 122226, 72391, 106413, 188765,
    194991, 48729, 66445, 55321, 107836, 258237, 89104, 9309, 172864, 156406, 183018, 212345,
    167958, 49270, 280908, 2539, 198746, 49536, 96518, 26818, 89516, 21848, 136161, 169887,
    229866, 30643, 126067, 161949, 25571, 226643, 206954, 111483, 120452, 173335, 226749, 145560,
    3901, 190873, 140902, 129319, 128664, 58533, 122595, 78557, 65484, 101184, 111287, 206730,
    188603, 44204, 140211, 141962, 235570, 43233, 154764, 57771, 69828, 56771, 49383, 50072,
    233626, 98935, 162052, 66540, 66581, 168990, 79520, 50194, 177305, 106844, 189975, 195530,
    131616, 80397, 93917, 44500, 80414, 166470, 145382, 160070, 77583, 95152, 36760, 21795,
    136484, 99076, 37836, 96501, 210928, 41715, 172147, 173455, 21982, 11475, 102501, 21002,
    177215, 180489, 21032, 22091, 216797, 83931, 95320, 95336, 238000, 89759, 80222, 136280,
    41579, 80579, 50924, 149758, 4284, 94987, 136315, 232978, 57641, 99269, 118557, 129121,
    184304, 102694, 240757, 56296, 92861, 11985, 49349, 49452, 177293, 233644, 254768, 210671,
    66600, 50214, 44445, 50371, 118449, 46626, 182565, 50416, 31947, 80132, 80524, 44614, 140771,
    169224, 57357, 141988, 162124, 41839, 28884, 78513, 80700, 12863, 260732, 13162, 240925,
    184696, 277196, 184719, 216922, 166604, 86608, 154912, 256434, 252552, 44873, 97262, 115271,
    274680, 177609, 133348, 90763, 165599, 160135, 290128, 220615, 281020, 242499, 72877, 136873,
    93395, 41931, 290156, 285340, 197791, 196095, 97421, 4667, 99937, 13688, 13739, 273208,
    274735, 290168, 100199, 273723, 181136, 226187, 59801, 97721, 226808, 206128, 274754, 274776,
    274791, 141130, 14249, 222642, 281706, 274818, 59898, 269594, 152734, 115553, 146504, 45081,
    282842, 157821, 288414, 99576, 51955, 202337, 239178, 15623, 127962, 150625, 116582, 15752,
    269061, 221430, 147459, 226329, 246950, 82265, 15891, 88444, 186242, 260498, 104215, 73307,
    258161, 164446, 15970, 211781, 274878, 274891, 52310, 167278, 82393, 261600, 269975, 16042,
    270160, 121342, 290179, 213598, 52413, 263443, 272999, 189329, 126385, 254349, 174270, 280841,
    23181, 251584, 250701, 179091, 237002, 249711, 148019, 111578, 270149, 271932, 219719, 224884,
    286182, 62205, 226517, 23308, 274532, 247265, 29317, 82710, 40231, 221553, 256036, 238384,
    260922, 16808, 196998, 263810, 42114, 245374, 195152]
private theorem eq20c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [210804, 121403, 47187, 255302, 237969, 7171, 270800, 254152, 279702, 288556, 159250, 179449,
    53130, 274961, 256954, 53215, 205325, 172823, 105267, 199782, 163187, 46426, 280177, 229496,
    274326, 117757, 246080, 221832, 150880, 290195, 17758, 148849, 98459, 278625, 197350, 171340,
    163552, 144830, 274985, 203471, 242664, 63541, 171367, 23706, 198214, 209658, 35280, 83541,
    23746, 43490, 222367, 125682, 209706, 267175, 83627, 203540, 143990, 139604, 105755, 242034,
    187431, 166078, 214193, 41197, 63783, 274997]
private theorem eq20c450 : m20c0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat := [7278]
private theorem eq21 : m20 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [7278]
private theorem eq22 : m20 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, -3, 1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [7278]
private theorem eq23 : m20 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, -1, 1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [7278]
private theorem eq24 : m20 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (4, -3, 3) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 23 dirs19 dirs23 (2,5,5) (2,1,1) (0,1,1) R05.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done4 : Certified 19 23 dirs19 dirs23 (2,5,5) (8,-1,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (2,5,5) (8,-3,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (2,5,5) (8,-1,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (2,5,5) (8,-3,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done3 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,-1,-1) (0,1,1) R05.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 19 23 dirs19 dirs23 (2,5,5) (8,-5,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (2,5,5) (8,-7,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (2,5,5) (8,-5,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (2,5,5) (8,-7,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done8 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,-3,-3) (0,1,1) R05.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,-1,-3) (0,1,1) R05.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,-3,-1) (0,1,1) R05.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done2 : Certified 19 23 dirs19 dirs23 (2,5,5) (2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done16 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,3,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,1,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,3,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,1,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done15 : Certified 19 23 dirs19 dirs23 (2,5,5) (2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done17
    done18 done19
private theorem done21 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,-1,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,-3,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,-1,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (2,5,5) (4,-3,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done20 : Certified 19 23 dirs19 dirs23 (2,5,5) (2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done0 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done20

theorem complete : Certified 19 23 dirs19 dirs23 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo5.R05.PosX
