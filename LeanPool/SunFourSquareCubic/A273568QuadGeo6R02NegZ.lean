/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R02Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R02.NegZ
/-- Packed bitset 0 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask0 : Nat := sunMask% [
  "ff37fff412ff8cf8fffffffff6ffff8c98ff0410ff26b2ffd4f4ff5411ffffffff76f0ff4f5ffff45fffce",
  "98ff1d59ff1df3ffaefaff4f54ff6ddfff8ff9ff88d8ff88f8ff8cdffffadfffc8fcff88d8ff88f9ffbaff",
  "ffd8d8ff98d8ffeafaffdffbffa8d8ff8cd9ffb9d9ff88dbffa8d8ffcfdcffeeffff5ff5ff4dd4ffcdfcff",
  "4dd6ffffdfff67f6ff47d4ff45f4ffd5f5ff5ff4ff45dfff47f4ff4fd6ff67fcff45d4ff55ddff55d6fff5",
  "d4ff4fd4ffffffff2f31ff70f0ffb8f8fffffffff2ffff3111ff2218ff24b0ffb1f5ff7010ff2010ff62f4",
  "ff6f12fff272ffe011ff715dff2012ff3050ff2f10fffcdfff2f3fff22bfffaaffff333ffff63fff623fff",
  "f23fffeeffffb2ffff723fff33ffff73ffff6fffff667fff7b3fffffffff2e3fff267fff3f3fffffffff4f",
  "f1ff4f12fffff8ff6f36ffff1fffdf10ffffffff5ff9ffffffff5f31ff6f12ff4ff0ff4f12ff7f50ff4f50",
  "ff5f59ff4f13ff4f50ffcf10ffef7fff0f31ff0410ff99f9ff0016fff21fff4174ff0010ff44f4ffd4f4ff",
  "50f0ff0010ff6ff2ff4ff2ff2050ff4410ff1559ff4456ff32f2ff1f11ff445fff0f39ff2232ff88f8ff40",
  "16fff21fff889afff010ff00b0ffd4f4fff898ff0010ff52f0ffcff2ff2272ff0090fff159ff2232ff0050",
  "ff1f12ffc45fffff33fffffffffafaff76f6fff23fff7676ff7f32ff7fb2fff3f6ffffffff7a32ff72f2ff",
  "ff32ff72f2ff7272fffb7bff7232fff272ff7f32ff76ffff4f3fffc89fffe8ffffc01ffff2ffffcf1fff40",
  "1fff51bfffd2ffff511fff405fff4fffff4f1fff64ffff401fff515ffff0ffff40dfff4f1fff4f5fff6f33",
  "fffbbaffebfbff63f6fff33fffffffff6372ff63bafff3f6ff7333ff6b32ff6ff2ffefbefff776ff6332ff",
  "7b7ffff3b2ffe372ff6f32ffe77fff0f39ff0019ff88f8fffffffff31fff88d8ffffffff10b8fffffcff50",
  "18ff001bffffffffcf1aff2f58ff001fff1159ff8afeff00f8ffffffff445fff4f75ff4c54ffcdfcffffff",
  "fffe5fff5f55ff4c5fffcff4ffdcfcff5cd4fffd54ff4ef4ff4f5fff6c5fffcc54ff7f7fffcddeff5c54ff",
  "4f55ffccdfff2f31ff0f10g15/a9fff2632ff00f0ff02b0ff90f4ffffffff1111ff42f0ffef12ff20d0ff0",
  "210ff99f9ffffffff4454ff8f50ffffffff2f33ff88f8ff8ff8fff016fffe7fff0090ff0010ff0fbfffd8f",
  "fff501g10/3f1ff4f12ff2276ff0010ff1159ff0f12ff0054ffffffff445fff4f77ff44f4ffccfcfffffff",
  "ff67ffff474ff4474ffc4f4fff4f4ff7676ff4474ff46f4ffcf76ff6676g14/4476ff7777ff4f74ff447ff",
  "f1f31ff0f10fff8f8ff0016fff33fffffffff2410ff80b0ffb4f4fffffffff018ff42f4ffcf9affffffff2",
  "f10ffffffff2236ff88d8ff8f11ffffffffdffdffffffffaaf8ff8efefffaffff8ff8ffaaffff9bf9ff9af",
  "cfffafdffffffffcaf9ffcffaffffffff8af8ffffffff8afaff8af8ff8ff8fffeffffff31ff1010fff8f9f",
  "f14f7fff21ffff010ff0010ff10b1ff94f4ff7510ff0010ff53f1ffff12ff20d0ff4454ff77ffff2013ff0",
  "050ff0ff4ff445fff0fb9ff019fffffffff029efff6dfff64dcff0098ffffffff90feff509affffffff57f",
  "9ff5f9bfff0d8ff0098ff11d9ff119fff05d8ff2f98ff44dfffaf31ffa110ffa9f8ffa336fff75fffe111f",
  "fa33affa1b2ffb3f4fff110ffaf1fffeffcffeff2fff5f4ffa190fff159ffed5fffa1d0ffaf11ffff5fff0",
  "f33fff010ff88ffff0416fff33fff0014fff0f0ff51bfff90f4fff0fffff110ff42f1ff4f16ff2050ff001",
  "0ff1159ff0012ffffffff0f14ffffffff5f33fff212ffffffff461efffe9fff4612ff4212ffcabag14/531",
  "3ff46f2ffffffff6656ff421fff535bff4212ff42f2ff4f32ff465fffffffff3232ffaffaff6276fff23ff",
  "f2232ff6232ff33b3fff2f6ff7f33ffffffff62f2ff6f76ffffffffaabaff3b7bff2232ff22f2ff2f32fff",
  "67fff8fb9ff88b8ffccfcff889efffa9fff9898ff9999ff8cb8ff9cfcfffc98ff9999ffcaf8ffcf9affa8d",
  "8ff889cff99f9ff889affacd8ffafbaffcedfff0f35ff88bcg15/33fffffb5ff403cff00b4ff90f4ff5034",
  "ff88bdff42f6ffcfbeff20ffff00b4ff117dff1036ff22f6ff2f34ff4f7fff8fb3ffffffff9cf8ffc4d6ff",
  "fe9fffc4d4ffa6f2ffa6b2ff94f4ffdcd2ff849fffc6f2ffcf92ffa4d0ff9d91ff95dfff9593fff6f2ff8f",
  "9fffc4dg15/cff8ff4f16ffff1fff4f14ffffffff4fb0ffdffcff7f10ff4f55ff5ff0ff5f13ff6fd0ff4f1",
  "0ff5f59ff5f13ff4f50ff4f14ff4f5fff0f7fff205fff88ffff00dffff35fff005fff04ffff00ffff90fff",
  "fd05fff005fff42ffff4f5ffff07fff055ffff15fff01fffff05fff5f5fff6f5fffff37ff3232fffbfbffb",
  "2f6ffffbfff3233ffffffffbfbbffb2f6ff7232ff3236ff7af2ff7f32ff3272ff3232ff337bff3232ff7e7",
  "6ff3f32ff767fff"]

/-- Packed bitset 1 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask1 : Nat := sunMask% [
  "ff31fff410ff8cf8fffffffff6ffff8c98ff0410ff26b2ffd4f4ff5411ffffffff46f0ff4f1ffff45fff8c",
  "98ff1559ff15f3ffaefaff4f54ff455fff8ff9ff88d8ff88f8ff88dffffadfff88f8ff88d8ff88f9ffbaff",
  "ffd8d8ff88d8ffeafaffdffbffa8d8ff88d9ff99d9ff88dbff88d8ffcfdcffeeffff4ff5ff45d4ffcdfcff",
  "45d6ffffdfff67f6ff45d4ff45f4ffd5f5ff5ff4ff45dfff47f4ff4fd6ff65f4ff45d4ff55ddff45d6fff5",
  "d4ff4fd4ffffffff2f31ff20f0ffa8f8fffffffff2ffff3111ff2010ff20b0ffb1f5ff7010ff2010ff62f0",
  "ff6f12fff272ff2011ff3159ff2012ff2050ff2f10ffecdfff2f3fff223fffaaffff333ffff23fff223fff",
  "f23fffeeffffb2ffff723fff33ffff73ffff6fffff667fff333fffffffff223fff227fff3f3fffffffff4f",
  "f1ff4f10fffff8ff6f36ffff1fff4f10ffffffff5ff1ffffffff5f11ff4f10ff4ff0ff4f12ff6f50ff4f10",
  "ff5f59ff4f13ff4f50ff4f10ff6f7fff0f31ff0010ff99f9ff0016fff21fff0110ff0010ff44f4ffd4f4ff",
  "50f0ff0010ff6ff2ff4ff2ff2050ff0010ff1159ff4456ff22f2ff1f11ff445fff0f31ff2232ff88f8ff00",
  "16fff21fff8898fff010ff00b0ffd4f4fff898ff0010ff42f0ff4ff2ff2272ff0010fff159ff2232ff0050",
  "ff0f10ff445fffff33fffffffffafaff7676fff23fff7676ff7f32ff7fb2fff3f6ffffffff7232ff72f2ff",
  "ff32ff72f2ff7232fff37bff7232ff7272ff7f32ff767fff4f3fffc89fffc8ffff401ffff2ffff4f1fff40",
  "1fff51bfffd0ffff511fff401fff4fffff4f1fff64ffff401fff515ffff0ffff405fff4f1fff4f5fff6f33",
  "ffebbaffebfbff63f6fff33fffffffff6332ff63b2fff3f6ff7333ff6332ff6ff2ffefbafff776ff6332ff",
  "737bfff332ff6372ff6f32ff677fff0f39ff0019ff88f8fffffffff31fff8898ffffffff00b8fffffcff50",
  "18ff0019ffffffff4f1aff2f58ff001fff1159ff88faff00f8ffffffff445fff4f75ff4c54ffccfcffffff",
  "fffe5fff5d55ff4c5fff4ff4ffdcf4ff5c54fffd54ff4ef4ff4f5fff6c5fff4c54ff7f7fffcddeff4c54ff",
  "4f55ffccdfff0f31ff0f10g15/a9fff2232ff00f0ff00b0ff90f4ffffffff1111ff42f0ff4f12ff2050ff0",
  "010ff99f9ffffffff4454ff0f10ffffffff2f33ff88f8ff8ff8fff016fff65fff0010ff0010ff0fbfff98f",
  "fff501g10/3f1ff4f12ff2272ff0010ff1159ff0f12ff0050ffffffff445fff4f75ff4474ffccfcfffffff",
  "ff67ffff474ff4474ff44f4ffd4f4ff7676ff4474ff46f4ff4f76ff6676g14/4476ff7777ff4f74ff447ff",
  "f1f31ff0f10fff8f8ff0016fff31fffffffff0010ff00b0ff90f4fffffffff010ff42f0ffcf9affffffff0",
  "f10ffffffff2232ff88d8ff0f11ffffffffdffdffffffff8af8ff8afefffaffff8ff8ff8affff9bf9ff9af",
  "cfffaf9ffffffffcaf9ffcffaffffffff8af8ffffffff8afaff8af8ff8ff8ffeeffffff31ff0010fff8f9f",
  "f00f7fff21ffff010ff0010ff00b1ff90f4ff5110ff0010ff53f1ffff12ff2050ff4454ff77ffff0013ff0",
  "050ff0ff0ff445fff0fb9ff009fffffffff009efff6dfff44dcff0098ffffffff90fcff5098ffffffff53f",
  "9ff5f9bfff0d8ff0098ff11d9ff119fff01d8ff0f98ff44dfffaf31ffa110ffa9f8ffa336fff75fffa111f",
  "fa332ffa1b0ffb1f4fff110ffaf1fffeffcffeff2fff5f4ffa110fff159ffe55fffa150ffaf11ffef5fff0",
  "f31fff010ff88ffff0016fff31fff0010fff0f0ff11bfff90f4fff0fffff110ff42f1ff4f12ff2050ff001",
  "0ff1159ff0012ffffffff0f10ffffffff5f33fff212ffffffff4216fffa9fff4212ff4212ffcabag14/531",
  "3ff42f2ffffffff6656ff421fff535bff4212ff42f2ff4f12ff465fffffffff2232ffaffaff2236fff23ff",
  "f2232ff2232ff33b3fff2f6ff7f33ffffffff62f2ff6f76ffffffffaabaff337bff2232ff22f2ff2f32fff",
  "67fff8fb9ff8898ffccfcff889efffa9fff8898ff9999ff88b8ff98fcffd898ff9999ffcaf8ffcf9affa8d",
  "8ff8898ff99f9ff889aff88d8ffafbaffccdfff0f35ff88bcg15/33fffff35ff0034ff00b4ff90f4ff5034",
  "ff88bdff42f4ffcfbeff20ffff0034ff117dff0036ff22f6ff0f34ff4f7fff8fb1ffffffff8cf8ffc4d6ff",
  "f69fffc4d4ffa6f2ffa6b2ff94f4ffd490ff849fffc6f0ffcf92ffa4d0ff9591ff95dfff9593fff6f2ff8f",
  "9fffc4dg15/cff8ff4f16ffff1fff4f10ffffffff4fb0ffdffcff5f10ff4f55ff4ff0ff5f13ff6f50ff4f1",
  "0ff5f59ff5f13ff4f50ff4f10ff4f5fff0f7fff005fff88ffff005ffff35fff005fff00ffff00ffff90fff",
  "f505fff005fff42ffff4f5ffff05fff015ffff15fff01fffff05fff5f5fff4f5fff3f33ff3232ffbbfbff3",
  "2f6ffffbfff3233ffffffffbbbbffb2f6ff7232ff3232ff72f2ff7f32ff3272ff3232ff337bff3232ff767",
  "6ff3f32ff767fff"]

/-- Packed bitset 2 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask2 : Nat := sunMask% [
  "g120/cffdff8ffcg16/dffffffcffffffffefffffbfffffdfdcffffdcfffffbffdffbffbffbff8g11/bffb",
  "g11/cffffffffdff5g26/effeffffffffe7g10/dff7ffcffffffff4g14/eg12/7f7g20/eg31/bfffff9fff",
  "afbfffbfffffff9fffeg11/efbfffffffffeg13/7g21/efffffeg12/bbffff6bg10/abg10/afffff63g10/",
  "3ffffeg23/ee3g24/5ffff16g16/9ffffffcg23/5ffffd6fffff6ffff3g23/57g11/cffffffffcfffff8db",
  "fffffffffaabffff2ffffefffffe8ffffe6ffffd6fffff6ffffeg19/dfffccg10/c65g15/cdfffffff9ffa",
  "f37ffffffffeg11/cf9affffb2ffaffaffdg11/cfd4fffff2ffcff2ffbffbff8g11/affag10/bag11/bg21",
  "/33g22/bg13/7fffbf3ffff32fffffbg15/732g10/bg15/cfdg11/bfffffffffcf3fffcg11/dfffffff7ff",
  "fcfdfffffffffcf3fffffffffcg25/bfffcg131/9ffdg20/9ff8ffffffffbffag26/cffaffbfffffcg14/e",
  "g26/cf56g16/5fffffd7ffcfffffeffeffdfffffdff7ffffdfffffffffcf7g35/dg12/1ffdff4g23/bffff",
  "f0ffffffffdg14/7fffff8fffff2g35/cg128/dfffffcff5g15/e7fffff74ffcdf5fffffffffcfffffe76f",
  "fcff4fffff4g26/cf76g11/cg11/7g15/bfffff37g12/3fffbfefff7g13/efffbf6fffffaffffffffeg11/",
  "e776g11/bg33/bg11/ag10/bbg17/eg17/ag10/aefag11/bg15/77g10/efffff6ffffff3fffabffffb2bff",
  "fbffffff73g10/3ffffffbfffffffffeeg11/6bg15/eg11/c9bg16/eg10/c99cfffffffff8fffffa9g12/d",
  "g14/eeg25/eg15/7g10/effffff75fffff5fffffffffe7fffff7fffff75fffefdg21/eg11/ef5g21/dffff",
  "fff76g11/efff77fffdfdcfffef4fff7g23/ef5ffcffffffffdffceg10/e676g20/dff3fffbg13/efffeff",
  "ffdffaffeag29/ef6g14/cag10/cef2g11/bg33/77fffef7fffeeg18/7g10/7ffffef7fffffffffeeg274/",
  "cffbg14/eefefffeg22/96fffffef2ffdg11/cffeffbff9g14/9ff3g46/5g15/efbag10/10ffeff5fffff0",
  "ffff33fffff9ffeg26/cffeg12/9dfffffffffaafffffb5fffef5fffecffffaafffff8ffffff5fffffdfff",
  "faffffff7fffffffffag29/effffffff7g14/bbffffffbfffff7fffffffffbfbfffbbg13/7fffbffffff37",
  "g20/b7f7g10/bfffffffff"]

/-- Packed bitset 3 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask3 : Nat := sunMask% [
  "g126/cffcg16/dffffffdg20/dfdcfffffefffffbfffffbffbfffffag11/bffbg11/cffffffffdff5g29/e",
  "g23/7ffeffffffffcg14/eg35/eg31/bg15/bg11/eg13/bfffffffffeg61/bg10/abg10/ag17/bg55/7fff",
  "f16g16/9g36/7g10/3g24/7g11/effffffffcfffffcdbg27/e9g11/efffff6ffffeg19/dfffecg28/cdfff",
  "ffff9fffff7g23/bfffff3ffffffffdg11/dff5fffffbfffff3ffffffff9g11/bffbg11/bg11/bg22/bg42",
  "/bffff33g23/3g26/cfdg23/3fffcg19/7g15/ef7fffffffffcg29/cg131/dffdg23/dg38/effeffffffff",
  "cg14/eg26/cf56g16/5fffffd7ffeg11/dfffffdff7g16/7g35/dg12/1ffdff4g23/bfffff0g23/7fffff8",
  "fffff2g35/cg134/cff5g16/7fffff74ffcdf5fffffffffcfffffe76ffcff4fffffcg26/cff6g11/cg34/7",
  "g22/7g34/eg146/bg15/77g28/bg17/73g10/3g17/eg40/c9bg27/c99g10/8fffffb9g27/eeg60/dfffffd",
  "g16/7ffffffdg27/eg35/dg31/ddfffef4g44/ceg13/7g20/dffffffbg28/eag29/eg16/dbg10/cg49/7g2",
  "9/7g15/ef7fffffffffeg332/7g41/7g46/5g29/54g11/8ffff33g35/cg15/9g24/5fffeeg11/9ffffffdg",
  "10/affffff7fffffffffeg29/eg125/"]

/-- Packed bitset 4 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask4 : Nat := sunMask% [
  "g120/cffdff8ffcg16/dffffffdg23/efffffefffffbfffffbffffffff8g11/bg14/cffffffffdff5g26/e",
  "ffeffffffffe7g13/7ffcffffffffcg14/eg35/eg37/bfffafbfffbfffffff9fffeg11/efbfffffffffeg4",
  "1/eg12/bbfffffbg10/ag11/afffffe3g10/7g28/eg26/5ffff1eg16/9ffffffdg23/5fffff6fffff6ffff",
  "3g36/cffffffffcfffff8dbg10/abfffffffffefffffe8ffffe6ffffdefffff6ffffeg23/eg29/cdffffff",
  "f9ffbf3g21/df9bffffb3ffbffbffdg11/dff5fffff7fffff3ffffffff9g11/bg14/bg11/bg22/bg47/33g",
  "50/cfdg11/bfffffffffcf3fffcg19/7g15/ef7fffffffffcg29/cg131/dffdg20/dg14/eg26/effefffff",
  "fffcg43/56g16/dffffff7ffefffffeffeffffffffdff7g16/7g35/dg12/1ffdff4g23/bfffff4ffffffff",
  "dg14/7fffff8fffff2g35/cg134/cff5g16/7fffff74ffcdf5fffffffffcfffffe76ffcff4fffff6g26/cg",
  "14/cg11/7g15/bffffff7g16/bfefff7g19/6fffffeffffffffeg26/bg45/bg47/bg25/bg134/c9bg27/quadGeo6R02NegZ_c9",
  "9cfffffffff8fffffa9g12/dg41/eg34/dfffffdfffffffffe7fffff7fffff7dg27/eg11/eg23/dfffffff",
  "7g17/7g57/dg35/dffffffbg28/eag29/eg16/cbg10/cg49/7fffef7fffeeg34/ef7fffffffffeg294/eg2",
  "9/6fffffef3g104/effag10/70ffeff5fffff0ffff33ffffffffeg26/cg15/9g10/aaffffff5fffef5fffe",
  "effffaafffffcffffff5g27/ag29/eg125/"]

/-- Packed bitset 5 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask5 : Nat := sunMask% [
  "g120/dffdffcffcg16/dffffffcg14/bfffffdfdcfffffcfffffbffdffbffbffbffag11/bffbg11/cfffff",
  "fffdff5g26/effeg23/7g11/cg14/eg67/bg15/bg25/bg70/ebg10/abg10/bg47/eg25/7ffff16g16/9fff",
  "fffeg29/7g10/3g36/effffffffefffffedg10/eefffff6ffffefffffecg11/7fffff6ffffeg19/dfffeg1",
  "1/e6g16/edfffffff9ffeff7ffffffffeg11/effafffff2ffffffffdg11/cff4fffffeffcff2ffbffbff8g",
  "11/affag11/ag34/bg47/32fffffbg17/2g10/bg15/cfdg21/ef3fffcg19/7fffcg11/cf3fffffffffcg29",
  "/cg131/dffdg20/bff8g38/cffaffbfffffcg14/eg26/cf57g16/5fffffdfffcg17/dg17/cf7g35/dg12/1",
  "ffdff4g23/bfffff0g29/8fffff2g35/cg128/dfffffcff5g15/efffffffdffcdf5fffffffffdg10/cff4f",
  "ffffcg26/cff6g11/cg33/77g22/7g34/eg11/eg71/bg90/efffff6g11/bg17/7bg40/6g28/c9bg27/c99g",
  "10/dfffffb9g70/7g24/dg16/7ffffffdg72/6g11/efff7g11/ef5g29/dffcffffffffdffcg12/7f7g20/d",
  "ff7fffbg25/effeag31/eg14/dg11/cffag11/bg34/7g29/7g15/ef7fffffffffeg275/cg17/effeg26/9f",
  "fffffff6ffdg11/cffeffbffdg14/9ff7g46/dg29/54g11/8ffff33fffff9g29/cg15/9g10/eefffffbfff",
  "fef5fffeeg11/9ffffff7g17/7fffffffffeg29/effffffff7g22/bg21/bbg25/7g23/7g10/bfffffffff"]

/-- Packed bitset 6 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask6 : Nat := sunMask% [
  "g120/cffdffcffcg16/dffffffcffffffffefffffbfffffdffcfffffcfffffbffdffbffffffffag11/bffb",
  "g11/cffffffffdff5g26/effeg23/7ffeffffffff4g14/eg35/eg31/bfffffbfffefffffbg11/eg13/bfff",
  "ffffffeg13/7g27/eg12/bbffffebg10/ag11/affffff3g15/eg23/ef3g24/5ffff16g16/9ffffffdg23/5",
  "fffff6g10/3g23/5g12/cffffffffcfffffcdbg10/abffffaffffefffffe8ffffeefffffefffffeffffeg1",
  "9/dfffeg11/efdg15/cdfffffff9ffeff7ffffffffeg11/cfdafffff2ffeffaffdg11/cff4fffff6ffcff2",
  "ffbfffff8g11/affag11/ag34/bg47/33g22/73g10/bg15/cfdg11/bfffffffffcf3fffcg11/dfffffff7g",
  "15/cf3fffffffffcg29/cg131/dffdg20/9ffaffffffffbffag26/cffbffffffffcg14/eg26/cf56g16/5f",
  "fffff7ffcffffffffeffffffffdg17/df7g35/dg12/1ffdff4g23/bfffff0g29/8fffff2g35/cg134/cff5",
  "g15/e7fffff75ffcdf5fffffffffcfffffe76ffcff4fffff4g26/cf76g11/cg27/bfffff37g22/7g34/eg1",
  "3/7g46/bg11/eg10/bbg196/c9bg16/eg10/ebbg10/cfffffa9g88/75fffff5g16/7ffffff5fffeg23/eg1",
  "3/5g29/76g11/efff77ffffffefffef4g29/5ffcg11/cg13/77g20/dff7fffbg17/effffdffaffeag31/6g",
  "14/dg11/cff2g11/bg34/7fffef7g23/7g15/ef7fffffffffeg278/bg53/3g41/3g46/7g18/ag10/70ffff",
  "f5fffff0ffff33g35/cg15/9g10/aafffffbffffef5fffeeffffaafffff8ffffff7g27/ag29/eg31/bffff",
  "f7fffffffffbfffffbbg13/7g11/7g23/7g10/bfffffffff"]

/-- Packed bitset 7 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask7 : Nat := sunMask% [
  "g120/dff9ff9ff8ffbffaff9fffffffdffffffdffbffaffffffffbfffffdffcfffffdffffffffdffbfffff",
  "fffdg11/bg14/cffffffff5ff5ff6dffffeffeg14/effeffffffff67g10/7ff4ff4g23/6g11/77g13/efff",
  "fffff6f3fff7fffffbg17/3f1fff2fbfff2fbfffbfffff7f1fff2g11/6f3fffffffffeg13/1g11/9ffffff",
  "fff6fffff2bffffafffffbbbffff6bg10/2g11/afffffe3fff3ffffff7g16/7g11/af3g11/bg12/5ffff16",
  "g10/beffff1ffffff5g23/5ffff37fffff4ffff3g23/1g12/cffffffffdfbfff8d9fffbbffffaabffffabf",
  "ffcfffff88ffffeeffffdcffffdeffffafbfffffffffeg11/ecg12/dg15/cdffff4f79ff2f7ffffffeffcg",
  "11/cfdafffff2ffaffbffdffdffffd8ff1f71fffff6ffcff2ffffffff0g11/2f7g12/affffdfffff33ffff",
  "fffffbfbfffffffff73fffffffff7g12/bf7g22/33ffffffff7g11/733g15/7fffffff3fffcg11/dfbffff",
  "fffffcf3fff4g11/dfffff5f5fffff7fffffffff4f3fffffffff4g25/9fff4fdfffefbbg21/77fffffffff",
  "73f2ff6ffffffff6ff7f33ffffbbffffffffefbeffffffff6g12/bbg11/baffeg11/3bbbfffbfaffffffff",
  "f77fffbffaffffffff3ffbffffffff777eff3f3bffffffffeffaffffffff7g12/bg22/5f75ff6f54ffeffe",
  "g10/dffffff5ff4fffffeg11/5fd4ffff7g17/dfffeg11/efdg11/ddffdfdfff6f35ff0f10g20/2f3aff8f",
  "f0ffffbbffdff4ffffffff1f71fffff8fffff2ffffdg29/dcg15/9g25/bfffff9fffffffff9fffffbg13/9",
  "g15/bg29/dg10/4ff4fffefefffffffff67fffff74ff44f4fffffffffcfcff7676ff4ff5g10/77g20/6f7g",
  "12/cff6fffff7f77ff6f72fffffffffbfffff37g16/3fffff7f6g11/bfffff6fffffaffffffff6g11/737g",
  "12/bffffffffdg11/eefafffffffffbffffcffafffag10/dafeg17/bffdg11/eag10/eg14/ag128/dfffff",
  "8bbfffffffffaabefffeffffeffcffabbafffffffffafeffda9ag11/9ffffbbffffffffdg26/eg10/3fffa",
  "d9fffag12/75fffff1fffafbfffa7bffff7fffff71fffafbg16/dffffag11/ef5g21/df3ffff332ffbafff",
  "f9ffeg10/befffaf4g15/6ffffff31fffef7ffcff6ffffffff8ag10/a31g11/ddffffffff5ffffffbg10/c",
  "efffffeg10/eag22/dffffffeg16/4bg10/6bg16/5g13/7fffefffffeffffff67fffef7fffeeg34/ef7fff",
  "ffffffeeg10/e7g142/ef37ffebbeg15/33fffffffffe2bfffe6g11/276ffffbffff6ffffefbeg20/b33g1",
  "2/effeg24/efffffedfffffd5g15/6f5fffef7fffffffff7fffffff7ffffdg17/dg11/dfffffdg21/cfbeg",
  "20/6fbbfffffdff7f70ff6f75fffff0ff5f33ffffffffeg26/cff5fffffff7fffa9ffffaaffffa8fffffb5",
  "fff2f5fff6effff2affffb8fffffa5fff2g18/9ffff2g12/bg16/6fdg29/bg15/bg41/bg25/bfffffffff"]

/-- Packed bitset 8 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask8 : Nat := sunMask% [
  "g240/dffdg26/effeffffffffe7g13/cffcg23/eg35/eg31/5fffffbfffafbg11/9fffeg11/efbffffffff",
  "feg13/5g27/eg12/bfffff6g11/2g11/afffffeg11/7g28/eg31/5eg16/9ffffffdg23/5fffff7fffff6ff",
  "ff3g23/5g12/cffffffffdfffff8ddg10/abffffaffffefffffe8ffffeefffffeffffdeffffeg11/eg11/e",
  "g13/dg15/cdfffffff9ffag11/eg11/cfdafffff2ffaffbfffffdffffffffdf75fffff7ffeff2ffffffffc",
  "g11/ag26/3g21/73g22/bf7g22/33g22/7g27/cg13/bfffffffffef3fffcg19/7fffff7fffffffffef3fff",
  "ffffffcg25/bfffcg151/7g35/7fffffffffeffeg44/dff7ffff76g16/dffffff7ffefffffeg11/dfd7fff",
  "f7g47/dfffdffffffff5ffcf74g22/3bfffff4ffffbbfffff6ffffffffdf75fffff8fffff2g35/cg137/4g",
  "15/e7fffff74fffcf5fffffffffcfcfffe76fffff5g34/7g12/cg27/bfffff37g16/bfffff7f6g17/6ffff",
  "faffffffffeg13/7g12/bg33/bffffcg54/bg25/bg134/cbg17/eg10/ebbefffffffffafffffa9g12/dg41",
  "/eg33/7dfffff9fffefffffe7fffff7fffff79fffeg23/eg11/efdg21/dg83/dg13/7g21/dffffffbg59/e",
  "g16/cbg10/eg48/77fffefffffeeg34/ef7fffffffffeg158/7g21/77fffffffffe6g17/6f6fffffffff7f",
  "fffeffeg22/7g15/eg24/eg31/7fffef7g80/efbeg20/effbfffffdfffff0ffef77fffff0ffff33fffffff",
  "feg26/cg14/a9g10/aafffffb5fffef5fffeeffffaafffffcfffffag28/eg29/eg125/"]

/-- Packed bitset 9 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask9 : Nat := sunMask% [
  "g240/5ffffffdg22/effeg23/cff4g35/7g14/effffffff6fffff7g29/6fffff3g17/ag11/6g47/6fffff6",
  "bg11/bfffff7g11/2g11/ag10/7g35/eg32/eg11/eg11/dg23/dfffff7fffff5g41/cffffffffdfffff8g1",
  "8/bffffefffffe8ffffeefffffeg10/eg11/eg12/eg28/ddg10/ag11/cg11/cffffffffaffaffbfffffdg1",
  "7/7ffeff2g20/ag48/7g10/7g12/bg25/3g38/7g11/cg11/dg11/eg83/4g131/7g18/7g31/eg14/effeg44",
  "/5ffffffff6g26/6fffffeg14/6g38/eg17/dfffff6fffff4ff0g20/effafffff4fffffbfffff6ffffffff",
  "5ff1fffff8fffff2g51/9g25/bfffff9g29/9g15/bg29/dg13/5g23/dfff5f4fffffffffdfcfffff6fffff",
  "5g47/cg14/effafffffffffbfffffbg25/eg11/bfffffefffffag35/bffffffffdg29/dffbg35/bg15/bg2",
  "5/bg128/dfffff8bg22/effcffebfefffffffffeg19/dg75/7g10/efffffa7fffff7g10/eg35/eg23/dg17",
  "/dg101/5ffffffbg11/eg40/dg24/bg10/eg17/5g30/7ffffefffffeg35/eg23/eg168/7g10/e2g19/7g56",
  "/eg24/eg121/eg23/bfffffdfffff0fffff7fffff0fffff3g35/cg14/a9g10/aag10/afffff6effff2afff",
  "ffcg10/3g53/6g47/bg77/"]

/-- Packed bitset 10 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask10 : Nat := sunMask% [
  "g120/dffdffdff8g16/dffffffdffbffag17/cfffffdg11/bg35/cffffffffdff5g26/effeffffffffe7g1",
  "3/5ffcg23/eg26/effffffffeg29/bfbfffffbfffafbfffbfffffff3fffeg11/ef3fffffffffeg13/3g21/",
  "efffffeg12/bbffff6bg10/2g11/afffffe3g41/3g24/5ffff96g16/9ffffffdg23/5g11/6ffff3g23/1g1",
  "2/cffffffffdfffffcdbg10/abffffaffffefffffc8ffffeefffffefffffeffffeg23/eg13/dg15/cdffff",
  "fff9ffef7fffffffffeg11/cfdafffff2ffaffbffdffdffffffffdffdfffff7ffcff2ffffffff8g26/ag33",
  "/73g22/bg24/33g22/7g27/cg13/bfffffffffcf3fffcg11/dfffffff7g15/cf3fffffffffcg25/bfffcg1",
  "34/bg20/bffaffffffffbffbg26/effbg47/7ffef56g16/dffffff7ffcg20/6g26/eg25/dfffdffffffff7",
  "ffcf30g22/3bffcff0ffffbbffdff6ffffffffdffdfffff8fffff2g35/cg134/cff5g15/67fffff75ffc5f",
  "4g11/cfff676ffcffdg34/7g12/cg11/7g15/bfffff37g16/bfffff7f6g17/6fffffeffffffffeg13/7g46",
  "/bffffcffffffag10/dbg196/cbbfffffffffeabffffeg10/ebbg10/efffffa9g69/edg17/75fffff1fffa",
  "fbffff7fffff7ffffff9fffeg37/5g21/dfffffff77g29/5g15/7fffffffdfffff7ffdg11/dg35/dffffff",
  "bg11/efffffeg10/eag46/cg43/7fffffffffeg11/ef7fffeeg34/eg11/eg155/eff7g21/77fffffffffe6",
  "ffffe6g11/676g14/effeg22/7g12/effeg24/eg29/efffffeg84/beg23/bfffffdffff70fffffdfffff0f",
  "fff33g35/cg15/9g10/aafffffb5fffef5fffeeffffaaffffb8fffffaffffeg23/ag29/eg31/bg15/bg67/",
  "bfffffffff"]

/-- Packed bitset 11 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask11 : Nat := sunMask% [
  "g120/dffbff9ff8ffbffaffbg20/ag17/cfffffdg11/bg44/dffdg29/eg26/cg23/eg26/effffffff6ffff",
  "f7fffffbg23/6fffff2g17/ag11/6g11/eg35/6fffff2g11/bbfffff6g11/2g11/ag34/7g44/eg11/eg11/",
  "dg23/dg11/6g41/cffffffffdfffff8fffffbbg11/affffcfffffc8ffffeefffffeg10/ag11/eg11/eg29/",
  "ddffff4ffbffaffffffffeffeg11/cffafffffaffaffbfffffdffffffff9ffdfffff7ffcff2ffffffff4g3",
  "8/3g11/bfffffffff7g10/7g12/bg25/3ffffffff7g12/bg16/7g11/cg23/efffff4g47/4g29/4fffffeff",
  "bg21/7g11/3f2ff6ffffffff6fffff3fffffbffffffffeffeffffffffeg12/bg13/ag14/bffffffbfaffff",
  "fffff7ffffbffag23/effbffbffffffffeffbg21/bg22/7ff5fffff6ffeffeg17/dff4fffffeg14/4g56/d",
  "fffff7ff7ff0ff0g20/bffbffcff0fffffbfffff4ffffffff9ff9fffff8fffff2g35/cg137/4fffefeffff",
  "fffffeg11/4f4fffffffffcfcfffff6fffffdg11/7g35/cg14/effafffffffffbfffffbg25/eg11/bfffff",
  "efffffaffffffffeg12/bg13/bffffffffdg11/eefag14/cffffffeg11/eg19/bg14/eg26/ag134/8bg10/",
  "aafffffeg10/ebg11/eg19/dg14/dg41/adffffbg12/7g10/efffffb7fffff7g10/ag59/dffffff3fbfffb",
  "g25/dg23/9ffffffffdg11/dg12/3g22/5ffffffbg10/eefffffeg10/eag46/5g29/5g17/efffffeffffff",
  "7ffffefffffeg35/eg11/eg12/7g145/7g32/e2ffffe6g13/6g39/7g13/effeg24/eg121/eg23/bfffffdf",
  "ffff0g11/0fffff3g35/cg15/9ffffaaffffaafffffbffffafffff6effff2afffff8g10/eg23/6g29/6g47",
  "/bg77/"]

/-- Packed bitset 12 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask12 : Nat := sunMask% [
  "fffffff593g15/7ffffafbfffa6bbffbebbffd5ffffd4b1g14/cfdfffffffffcf9bff9fdfff9df3ffbffff",
  "fcfd5ffedffffcffdffffffffdfffffaefffffadfffcbg10/aaffffbbffffd9d9ffdfddfffffbffdffbffe",
  "bfbffaffbffbfdfffaffbffbbffffcfdfffffffffdffdg14/eg17/c7fdffffffffdffffffff7g11/dffcfd",
  "7ffe7fdffefd7ffdfdfffd5d7g10/d5ffffffffeg29/bfbfffffbbffefffffbffffffff1ffeg13/b3ffff7",
  "3ffef33ffff5fffff37ffffffffbf1g29/3fffffbg29/3g23/7fffff7g21/bf3g12/dffff17g16/9g30/5f",
  "fffd7g10/1fffff57ffff57g10/5g11/9dg11/9fffdb9fffffffffabffffag11/af9fffeg11/8fdfffffdf",
  "ffffbfffffffffeddffffdfffffdffffcdffffbg11/dfffffff9ffe7f3ffceffffe2f7fffaffffcffffff2",
  "f3ffeefbffd5fffff8f9ffcff5ffffffffcff3ffaafbff8ffbffffffffe6f7ffbbfffffff3ffe6g30/3g17",
  "/bbg28/33fffff3ffff77g10/73g10/3g15/cf9fffefffffff3fffffffffcf1fffcf1fffffbg11/3fffcfd",
  "fffffffffcf1fffefffffcf1fffff7g15/cfdfffcg24/bfffff33g10/bfbfffffbfff3ffffff77g11/bfff",
  "fbg12/3ffff7ffff7b3fffbffffff77fff7fffffff9ffcff9ffcg17/8g11/bffbg26/cffbffaff9ffcffff",
  "f9g23/dg11/cd57ffeg12/eg10/cf7fffffffffddffffdcfdfffff7fffffdffcf5ffffe5fffff57ffff7g1",
  "5/df55ffccfffffff9ffdff1g20/bfffff9af1fffaffffbbg19/9fffff3fff8f1fffff3ff9g17/9ff1g128",
  "/dfffffc5f5ffceg11/6g10/c7f5ffeefffffdfffff6f7ffcff5fffffdfffff7ffe6f7g14/ccf7ffffffff",
  "cffdg26/a3fffff3g10/b77fffffffffb7g36/7fffffffffe67ffffbffffag23/eeg11/bffffeffffffeg1",
  "0/bffffffbg16/effbg11/bffffffffeeffffbbffffbg19/dg23/9fffff9fffffbg11/bg17/dg11/dg11/9",
  "g27/c9bfffffffffeabfffffdfffffffffebbg10/dffffda9g15/dg11/dfdfffdfdfffff9fffffffffefdf",
  "ffddfffffffdg15/7f7ffff7ffff75ffff77g10/7ffffff55ffffdffffffdg22/5fffff5g11/55g15/313f",
  "fdeffffff37fff33fffcf9ffff6f7fffffffff5fffff0ffffffd7fffffbffcf1fffef53ffcfdfffdfdg27/",
  "dffffff3f3fffffffff6fffffeffffc7ffffcafbffeafbg32/e6ffffdg11/cffbffffffffeff3g16/3fffe",
  "ffffffeffffff3fffa33ffff33fffbbbg11/3g15/ef7fffffffffafbfffbf7fffffffffbbffffaffffff6g",
  "124/cffdg32/eefffffeffffdg14/dffffffffcg11/efffffdfffffdcg10/effdffcfffffeffbg14/eff7g",
  "20/afffff9ffffffff3ffcfdfffffffffcfd3ffbfd1ffbfd3ff9fffff9ff3ffffffff8g37/5fffff1g12/b",
  "g10/55ffffd5fffff9ffff13ffffd1ffff13g22/15ffffffffcffffff9dfffffffffaafffffbffffcb5fff",
  "8effffaaffff99ffffd87fffcfdg16/9ffffaf5fffff5fff8ffffffbffffff7fffeg12/37fffffffffb2f7",
  "ffffbfffb33fffffffffbfffffbbg19/bfffff3ffbf7fffffffffbf7ffffff7ffffffffbf33ffffffff"]

/-- Packed bitset 13 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask13 : Nat := sunMask% [
  "g55/eg58/efffffeg17/afffffffdg21/bffffffffbffffddfffffbffdffbffeffbg17/bffffffffcg80/d",
  "ffffffffeg73/bg15/bg25/bg11/3g53/3fffffbg59/7g41/1g17/9g35/dg11/1g11/7g11/5g144/bffeff",
  "7ffffffffeg11/effffffff7ffffffffdg11/cff5ffffffffcff3ffabfbg14/eg14/3g34/bg47/33fffffb",
  "ffff7g11/73g26/cfdg11/3fffffffffef3g23/7fffcg11/cf1fffefffffff7g21/cfffffcg155/eg41/ef",
  "fbffag47/cf77g26/cg11/dg23/cf7g33/dff7ffeffffffffbfffff5g26/dff5ffffffffbg20/9fffff3g3",
  "5/5g134/cff5g15/eg10/cff5fffffffffdg10/cff5fffffdffffffffeeg16/cef7ffffffffcffdg104/ee",
  "7fffffffffeg107/eg121/bg27/cfbg11/bg15/eg109/7fffff5g23/7fffffdg35/5g29/d7g11/7g10/dff",
  "ffff7g32/cfdfffefdg48/7g26/eg41/eeg16/cffbffffffffeff3g34/7fffff7g23/7g15/ef7g285/eg17",
  "/eg29/9g11/dg11/cfffffbffdg14/9g11/eg37/dfffff1g23/77fffff7fffffbffff13fffffbffff3g24/",
  "7ffffffffefffffffdg16/bffffeb5fffcg12/9ffffff7fffffdg16/bffffff7g27/eg23/bbffffffbg21/",
  "bbg25/7g23/7g11/7ffffffff"]

/-- Packed bitset 14 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask14 : Nat := sunMask% [
  "fffffffdg17/7ffffefffffeefffffeffffdffffffeg16/dg11/cg12/dg10/dfffffedffffcffdg14/afff",
  "ffffdg15/efffffbfffffffddfffffdfffffbffdffbffffffffeg11/affbffffffffcg11/dffdg53/7g11/",
  "dg14/eg12/7f7g10/d5ffffffffeg29/bfbfffffbfffefffffbg11/eg13/bfffffffffef3g11/3g41/3fff",
  "ffbg29/3g29/7g36/dffff17g16/9g30/5fffff7g10/3g11/7g11/5g12/dg15/dg11/efffffeg11/efffff",
  "eg11/eg24/dg16/cdg16/dfffffff9ffeff3ffffffffeff7ffffffffcffffffff3ffeffbffdg11/cff5fff",
  "fffffcff3ffbfffff8g11/eff7g11/3g34/3g47/33g10/7g11/73g10/bg15/cg13/3fffffffffcf3fffcg1",
  "9/7fffcg11/cf3fffffffffcf7g21/cfffffcg131/dff9g20/9g11/bffbg26/cffbffbfffffcg41/cf77g2",
  "6/cg20/dg14/cf7g33/dff5ffdffffffff9fffff1g20/bfffff9ff1g29/9fffff3fffffdg26/dff5g128/d",
  "fffffdff5g15/7g10/dff5g15/7f7ffdff5fffffdg26/dff7ffffffffdffdg27/3fffff3g23/7g36/7g10/",
  "67fffffffffeg36/bg11/eg10/bg47/eeg54/bg11/bg11/bg69/cbbg10/abg15/ebbg16/a9g27/dg23/eg3",
  "7/7ffff75g16/7ffffff5g41/5g11/dg17/77g11/7fff77fffdfdffffef7g15/6fffffff7ffffffffcg11/",
  "cg35/dffffffbg11/efffffeffffcfffffeg47/dg11/cg11/eg19/7g21/ef7g23/7g15/ef7fffffffffeg2",
  "78/bg14/eff7g26/9ffffffff3ffdg11/cffbffbffdffbg11/9ff3ffffffffcg37/7fffff7g12/bg10/75f",
  "ffff5fffff9ffff33fffffdffff3g24/5ffffffffcffffff9g10/aafffffbffffeb5fffceffffaaffffb9f",
  "ffffaffffcg18/9ffffaf7g27/eg12/3g18/bffff77fffffffffbfffffbbg49/7g10/b7ffffffff"]

/-- Packed bitset 15 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask15 : Nat := sunMask% [
  "g120/eg11/dfffffaffffffbfffffbg16/bbg10/dg11/dfffffeg11/bg11/bbffffcg29/eg17/effdg32/d",
  "fdffffffdg118/7g11/5g47/3fffffbg53/7g27/bg19/5g53/dg11/1fffff7g17/5g147/eff7ffefffffef",
  "f7ffffffffeffffffff7g15/bfbffcff7ffffffffcff3ffaffbfffffbffffffffefffffbbfffffff3g34/b",
  "g47/33fffff3g16/73g26/cg13/3fffffffffef3fffffdg17/7fffcg11/cf1fffefffffffdfffff7g15/cf",
  "ffffcg128/bffefffffeg17/eg41/effbffaffbg44/cf7fffeg23/cg35/cf7fffff7g11/7g15/dfffffeg1",
  "4/5g26/dff5ffffffffbg20/9fffff3fffff1fffff3ff9g17/9ff1g134/dff5g26/dff5g20/dff5fffffdf",
  "ffff7g20/dff7ffffffffdffdg26/eg77/ef7fffffffffeg23/eg59/effbg20/eg11/bg19/dg29/dg87/cg",
  "13/bg15/eg35/dg17/dfdg21/dg37/5g29/dffffffdg22/7g18/5g16/d7g11/7g10/dffffff7g22/d7ffff",
  "ffffcfffffefd7ffffdfffdfdg57/efffffcg41/eg17/cg11/eg42/b3g23/3g17/7g11/bg16/bg256/eg17",
  "/eg29/bg11/cg11/cfdfffffddffffdfffdfffff9g11/ag43/9g23/77fffff7g10/33fffff3ffff9bg23/7",
  "g16/dg16/bfffffb5fffcg11/bbfffffb7fffffdg23/dfffff5fff8g49/bfffbbbg16/bg19/bfffff3ffbg",
  "20/7ffffffffbff7ffffffff"]

/-- Packed bitset 16 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask16 : Nat := sunMask% [
  "g30/bg11/bg53/bg23/cg11/dfffffaffffffbfffffbg10/efffffbbg22/dg17/bfffffeg11/cg11/dffdg",
  "14/eg53/cff7g20/dfd7g11/dg88/7fffff7fffff5g47/bfffffbg53/7fffff7g41/5g65/3fffff5fffff5",
  "g11/5g12/dg131/dffeff7ffcfffffeff7ffffffffcffffffff7ffeffbg11/bffcff7ffffffffcff3ffbg1",
  "7/eff7g11/3ffeg31/bg17/bbg28/33fffff7ffff7g11/73g26/cfffffefffffffbfffffffffcf1fffffdf",
  "ffffbg11/3fffcg11/cf3g11/dfffff7g15/cfffffcg24/bfffffbbg29/77g11/bffffbg17/7fffffb3g11",
  "/7g14/efffffdg17/cg41/cfffffbffdffffffff9g35/cff7ffeg23/cg32/dffcg35/dff5ffcffffffff9f",
  "ffff5g20/bfffffdff5g29/9fffff3fffff5ffffffffdg17/dff5g128/dfffffdff5g26/dff5g20/dff5ff",
  "fffdfffff7g20/dff7ffffffffdffdg106/7fffffffffeg23/eg12/bg22/bffffffbg16/eg23/eg31/dg29",
  "/dfffffbg81/cg13/bfffffdfffffffffeg53/dfdfffff9g53/5g59/5g35/d7ffdffffffff7ffffffffcfd",
  "ffffff7g23/7ffffffffcfffffffd7ffffffffdfdg27/dg29/cfffffeg59/cg11/eg19/7fffeg17/ab3fff",
  "ffffffbbbg11/3g15/eg13/bfffbf7g147/cffdg32/eg26/dffffffffcg17/dfffffdg11/effdffcffffff",
  "ffbg14/eg29/bffffffffbffcg11/cffbffbfddffffdfff9fffff9ffbffffffffeg67/77fffff7g10/33g1",
  "0/7g24/5g33/bfffffb5fffcfffffbbffffbbfffffbffffcg25/5fffff7fffag17/eg31/bfffbbbfffffff",
  "ffbfffffbbg19/bfffffbg23/7g11/3ffffffff"]

/-- Packed bitset 17 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask17 : Nat := sunMask% [
  "ff37fff652g15/6ffffaebaff8610ffa6b3fffff6fffe11g11/6ffdf7fffffffffcf9g12/3ffffffffcfd4",
  "ffefdfff9ff9ffffffffdefcffbefffffbdffffafeff9ad8ffdefdffbbfffffad8fffaf9fffffeffdffbg2",
  "1/afbffffffffdfdfffffffffdff5g14/eg12/7f6ffffffffd7f5g14/cg11/cff6ffffffffefdg10/7d6ff",
  "ffffffdfd4ffffffffaf3ffff3ffffbbg11/3ffffb31fffa33fffa7bfffb3fffff33fffebffffefffffef3",
  "fffff7fffef1g10/33fffffffffaf9fffffffffaf3fffefffffafffffbfbfffffbfffef7fffff3fffeg13/",
  "bg15/efffffff7fffff7g21/bfbg12/3ffffd2fffff8ffffb6ffff1fffff3ag11/9g10/75ffffbbfffff2f",
  "fff3fffff55ffff5g11/13g11/0ffff7fffffb9fffef8fffbf9fffabefffafffffbfffffa99fffefdfffff",
  "efffefcffffb9fffffafffffeffffddffff9g11/deg11/dfffeffff8f79ffaf72ff8ffaffeff6ffff5fffc",
  "fdaffff50ff8ff9fffff6ffffd8ffcff9fffff4ffcff2ffbfffff8fdg11/72ffffffff9ff2ffcf5fffff3g",
  "12/bfffff7fff73g11/bbffffb3fff3g24/33fffff7ffff7g10/b73g10/bfffffffffcf3fffcaffffeefff",
  "feabffffaffffcf1fffce1g10/bfffffb1fffcfffffcfffffcf3fffffffffcf5g10/bg10/cfdfffcf5fffe",
  "ff3ffffffffebfbffe3f7fff77fffffffffe372fff7fffffff6fff777ffefbbfffff2ffefbeffffffffefb",
  "g10/3b2g10/b2ffef7fffffffffc259ff9af8fffffffff31fff9adaffffffff96f9fffffffff75cffcafbf",
  "fffffffcf3bffffddff8f1g10/afeg14/e65fffeff5ffcff6ffeffcg17/7ffcfffffeffdg20/cfffffcg26",
  "/effffffffdff5ffffffffbf73ff8f50g15/affffbf33ff82f0fff2b9fff3f6ffffffffdbf9ffdff0ffff7",
  "2ffffd5ffff1g21/cfdcg128/cfffffc6f4ffcefcfffffffff67fffff77ffd674fff6fffffffefff676ffc",
  "ffdg10/77ffff77g16/76ffffffffcff4g10/35ffcf5cfffffffff3b7fff3g11/715fffaf5fff7f6ffffff",
  "fffabdffcff4ffcfbeffffffffef1g10/236ffffffffefbfffffffffdffdffffffffaefafffffffffaffff",
  "8fffffaaffff9bfdffbbfffffbfdffffffffdff9ffcffeffffffffag12/efeffffffffag137/83dfffffff",
  "ffa2fffff6dfffffffffa2g10/b7fffff2dfffffffffdg17/9fdg21/eg11/bf3fffbb5fffbbg11/75ffff3",
  "1fffa73fffb3bffff7fffffb9fffefbfffffffffeg13/9g11/5fffffffffbf9fffff5fffcf33fff272ffca",
  "fffff6f7ffffffffcf16fffef6ffd7fffff3f6fff2ffffffbbfffff7ffcf7effff57ffcf1g10/2b2g20/df",
  "3ffffa5fffffffffeebffffe9fffce1fffee1g27/cg13/5fffcf1g21/cfffffdf5fffffffffbf73ffaffaf",
  "febfeffffffffaa32ffeabaffbbb7fffff6ffff33ffffffffefffffeg11/ag12/ef6ffffffffbff3fffe7g",
  "123/9f35ff8afcg22/b7ffe23fff82b5ffbffefff676fffabdffcffeffcfbeg21/276ffffffffeff4ffcf7",
  "g16/efcffeefeg14/eefeg15/efeffceffffeffeffcffeffffddffffdg11/dfffffffffefffffcedg18/9f",
  "fffb6ffff7fffff76g11/1fffffeffff70fffffdfffff0ffff33g10/7g11/73g10/b4ffffffffcf7ffff27",
  "fffaaffffa2fffff35fffa25fff8effff8affffb3fffff2ffffcaffffcg13/7fffaf5g27/ef5fffff37ffb",
  "3fbfffbfbg10/bfffb333ffffffffbffbffbbfffff333fffbbffffff3fffffbffbf77g16/77g10/b3fffff",
  "fff"]

/-- Packed bitset 18 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask18 : Nat := sunMask% [
  "ffffffffdg16/7ffffeffeffcedcfffefffffff6fffe75g11/6ffdf7fffffffffcg25/d4ffefdfffdffdg1",
  "1/effbfffffffdffffffeffbffaffffffffbffffffffcfffffdg11/bg44/dffdg80/eg12/7dg11/d4fffff",
  "fffeg29/bfbfffffbfffefffffbfffffff3fffeg13/3fffff7fffeg13/3g11/9fffffffffefffffeg13/bf",
  "ffffbg29/bg15/efffffff7g29/bg17/d7fffffeg10/9ffffffeg23/5g16/3fffff7g17/5g12/cg27/abff",
  "ffag11/afffffeg11/eg24/dg17/dg24/9ffef73ffeffeffeff6ffffffffcfdafffff2ffaffbfffffeffff",
  "d8ffcffdfffff6ffcff2ffbfffff8g13/7g12/2g34/3g47/33g22/7g11/bg15/cg13/bfffffffffcf3fffc",
  "g19/3g15/cf3fffffffffcg29/cfdg28/77g10/3fag11/6fff777g16/bg22/7bg12/7g14/dff9fffffeg14",
  "/9ffaffffffffbffbg11/cg14/cffbffffffffcg35/effdffeff7ffeffeg17/7ffcg35/dg38/5g11/bffcf",
  "f1g20/bffbff8ff0fffffbfffff6g17/8fffff2g35/cg128/dfffffcff5fffefefffffffff6fffffff7ffd",
  "7f4g11/efff6f6ffcffdg11/7g35/cg27/3fffff3g23/7g47/67g33/eefefffffffffbffffcffffffeg10/",
  "bg48/eg148/c3g10/e2fffff6g10/e3g11/7fffff2dg27/dg43/5g17/5ffff75fffeg12/7ffffffdfffeg3",
  "7/5g11/dfffffdg10/373fffefffffff7g10/befffef6g15/6g13/7ffcf7effff7fffcg12/6bg21/dfffff",
  "fbg11/ebffffeffffcfbfffefbg45/cg43/7fffefffffeg11/ef7fffeeg34/eg11/eg191/e2bffffeg11/7",
  "77g14/efbeg21/67g12/effeg23/effeg35/effdg11/cffeg70/7fffff76g11/bg10/70fffffdfffff0fff",
  "f33g35/4ffffffffcffffffbg10/aafffffbdfffeb5fffceffffaaffffbbfffffaffffcg23/ag29/efdg10",
  "/3g18/bffff77fffffffffbfffffbbg60/b7ffffffff"]

/-- Packed bitset 19 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask19 : Nat := sunMask% [
  "ff37fffffag15/6ffffeebaffc690ffeebffffff6ffff99g11/6ffdf7fffffffffcg25/d4ffefdfff9ffbf",
  "ffffffffefeffbeffffffdg12/ag17/9fffff9g11/bg21/bg22/dffdg29/eg26/cg11/cg11/eg26/cfffff",
  "fffaf7fffffffffbg17/bf3fffefffffafbfffbfffffff3fffeg11/ef3fffff7fffeg13/3g11/9ffffffff",
  "faf3fffefffffafffffffbfffffbg29/bg23/7g29/bg12/7fffff2fffffafffffeffff1ffffffbg11/bg11",
  "/5ffffbbfffff2ffff3fffff7g17/1g12/0g10/bg10/bfffffabffffafffffbfffffbfffffeg18/bg35/dg",
  "21/8f79ffaffffffffeffeffeffff5fffeffaffffd8ffaffbfffffeffffd8ffdffdfffff7ffcff2fffffff",
  "f9g13/7g17/dg18/bfffffffff77g22/3g25/3g21/b7g23/3fffcfffffefffffffbfffffffffef3fffcg37",
  "/3fffffffffcg25/dfffcfdfffeff7g14/effffff77g10/3f3g11/7fff777ffffbbffffffffefbffffffff",
  "feg12/bbg11/b3g14/ebfffffbfafffffffff77fffbbfaffffffffbffbfffffffff77effeg11/efbg22/bg",
  "22/eff5ffeffeffeffeg17/7ffcfffffeg77/bf73ff8ff0g20/bf3bffcff0ffffbbfffff6g11/9fffff8ff",
  "fff2ffffdg29/dcg135/7f4fffefefffffffffe7g10/6f4g11/efff776fffffdg10/77g22/7g12/4g10/bd",
  "ffcffcfffffffffbbffffbg17/afffffffeg10/bdfffffcfffffeffffffffeg12/abg11/bfffffffffdg11",
  "/aefafffffffffbffffaffffffbg11/bg19/bg14/ag12/eg148/83g10/aafffff6g10/e3g10/b7fffff3g2",
  "8/9g35/bf3fffbbffffbg12/7dffff33fffefbfffbbbg10/b9g15/eg25/5g17/dfffdf33fff3f2fffag18/",
  "befffef6g15/3ffffffbbfffff7ffcf7effff7fffdg12/2g22/df3ffffbg10/eebffffefffffebfffee9g4",
  "1/dg33/dfdg15/eg17/ef7fffeffeg11/eg20/eg11/eg155/9f37ffcbfeg26/e2bfffbabg10/776ffffbff",
  "fffffffcfbeg21/67g12/6ffcg23/eeg16/eeg22/dg11/cfffffffdg33/cfdg23/beg10/76g11/bg10/70g",
  "11/0ffff33g35/4ffffffffeffffffbffffaaffffaafffffbdfffaaffffefffffaaffffbbfffffbffffeg1",
  "9/7fffeg29/efdffffff7ffbbg18/bfffff77ffffffffbg13/7g53/b7ffffffff"]

/-- Packed bitset 20 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask20 : Nat := sunMask% [
  "g25/effffbfbfffdfddffbebbg10/bbg14/dg26/bffffffffdfddffffdfffdg11/dfffffbeg11/bffffbg1",
  "1/bbg22/dg24/eg10/dg11/dffdg14/eg53/cff7g21/7d7g10/d5ffffffffeg59/eg13/7fffff7fffff7g1",
  "1/7fffffffffefdg29/bfffffbg11/bg41/7fffff7g21/bg14/bg16/bg24/bg16/bbg10/3fffff5dffff7g",
  "11/5g12/9g11/9fffffdfffffffffabffffag11/bf9fffeg11/efffffffbfffffbg10/ddg16/dg24/dffef",
  "f7ffcfffffeff7ffffffffcfdffffffbffaffbg11/bffcffbfffff7ffcff3ffbg19/77g11/3ffef7g47/bb",
  "g28/33fffff7ffff7g11/73g10/bg15/cfffffefffffefbfffffffffcf1fffffbg17/3fffcg11/ef3g33/c",
  "fdfffcf5g22/bfffff7g13/bg11/7ffff77ffffbbfffff3ffffbg11/bg10/7f3g11/7ffff7fffffffffc7f",
  "dffdg12/3ffffdg24/7ffffeffbffffffffcg42/7ffffeffdffcfffffeg23/dg35/cg35/dff5g11/bffeff",
  "5g20/bfffff97f1fffefbfff7f7g17/1fffff3fffff7g26/cffdg128/dfffffd7f5ffdg12/7g10/d7f5g15",
  "/7f7ffdffdg11/7fffff7g17/7ffffffffdffdg27/bbffffbg12/9g33/dg13/bg10/ebfffffffffeg23/ee",
  "g11/bffff8g11/bbffffbffffffbg16/eg24/eg10/bg137/cg11/afffffffdfffffffffbg71/eg42/75fff",
  "f7g22/eg11/eg37/dfffff5g10/7f7ffdefffffff7g10/9ffffff7fffffffff7f7fff2ffffffbbfffff7ff",
  "cfffffff57g38/dg18/ebffffebfffcf3fffffbg41/7fffff7g21/cfffffdg17/eg17/ab3ffffbbfffbbbg",
  "11/3g15/eg35/bffffffe7g123/dffdffcffdg22/bffffbbffffabfffbg13/bdffffffffcfbg22/eg10/ef",
  "fdffcg23/eg41/cg11/cfffffffddg16/dfffffffffeg56/bg10/73fffffdfffff1ffff33g10/7g23/b5g2",
  "6/aafffffbfffffb5fff9fffffaaffffbbfffffaffffcg25/7g27/ef5g10/7g18/bfffb3bfffffffffbfff",
  "ffbbfffff3ffffffbffffff3fffffbfffff7g17/7g10/b3ffffffff"]

/-- Packed bitset 21 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask21 : Nat := sunMask% [
  "ffbffff6g17/6ffffbebfffd7ddffbebg11/3bg14/df7fffffffffdg23/dfddffffdfff9g11/dfffffbeg1",
  "6/9g60/bg10/dg11/dffdg41/dg26/cg11/eg13/dfffffffffdfddffffffffeffffff7g17/7fffff77ffff",
  "7g17/77fffefffffefffffff7fffff7fffeg12/77fffffffffefdfffffffffafbfffefffffbfffffbfbfff",
  "ffbfffef7fffffffffeg29/efffffff7g42/bg17/7ffffdfffff3g12/9g10/77ffffbbfffff3ffff3fffff",
  "5g17/1g12/9g10/bg10/bfffffabffffag11/b9ffffeg36/dg17/dg24/dfffff7g11/7ffffdg12/bfffff9",
  "g11/bg11/5fffff3g22/7g12/3ffff5g24/7fff7g13/bfffffbfff7g25/3g21/b7g23/bfffceffffeeffff",
  "eabffffaffffef3fffdf9g10/bfffffbbfffcfffffcfffffef3fffffffffcg12/bg10/cfdfffef5fffeg17",
  "/eg18/3fbg11/7fff777ffffbbffffffffefbfffffffffeg26/7ffef7fffffffffeefffffag11/7ffffbag",
  "10/befbfffffffff7fffffag10/eg11/bg155/bffbffcff5g15/affffbf3fff93f1fffffffff3f7g14/dff",
  "1ffff73g32/cfddg134/d7f5ffdg12/7g11/7f5g15/7f7ffdffdg11/7g32/dffdg10/bfffcg13/bffffbg3",
  "5/ebfffcfffffcg24/abfffffffffeg11/dffdffffffffaeg11/bffffafffffbg11/bg17/dff9g27/eg10/",
  "eg137/c7g10/affffff6g10/b3g10/b7fffff3g28/9g23/eg11/bfbfffffffffbbg12/dffff77fffb7bfff",
  "bbbg27/eg43/5g10/6f7ffcafffff6f7g10/bffffff7ffdffffff3f7fff3ffffffbbfffff7ffcf7fffff5f",
  "ffcg12/2g22/dfbffffeg10/eebffffeffffee7fffff9g41/5g27/cfffffdf5g15/ag17/aa3fffffbbffbf",
  "bg11/3g15/eg11/ag26/bffff7g123/9fbdffcefdg27/3bffffabdg15/abdffcfffffcfbg22/67ffffffff",
  "feff5ffcf7g16/effffeeg40/ceffffefffffcfffffffdg60/7g10/7g12/9g10/73fffffdfffff1ffff33g",
  "22/7g12/5g15/6g10/a2fffff3dffffaffff9fffff8affffb3fffff3ffffcaffffeg47/ef5g10/7g22/bfb",
  "fffffffffbffbffbbfffff3f3fffbfffffffbfffffbffbg32/3ffffffff"]

/-- Packed bitset 22 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask22 : Nat := sunMask% [
  "affff722f2f723f3ff22f6fff2f6ff22f2ff22f2f732fff726f2f7abfaffaeffff27f2f7f3f3f7bbffff22",
  "fef72af2f732f6f76ef6f7f7feff2af2f79fffff10f0f432f2f698f8fefffdfc32f2ff1ff8f4g12/9df0ff",
  "17f1ff15f4f4f1f1f579fff774fcffbafaffb3f2f674f6f5f1fff51ffff58ffffcfdf8fc9df9fdfdf8feff",
  "fcfcaffaffffffff9df9ffadf8fc8df8ffcff9fffffffffdf8fc9dffff8df8fc8ff8fd8df8fdeffefdfff8",
  "fc8df8ff8fffff01fff4f3fff445fffef1fffc2bffff23fff603fff401fff5f1ffff87ffff45fff4f1fff4",
  "f1fff50fffff01fff701fff445fff5f1fff419ffff8ffff400f0f441f1fd11f1fff0f4fc66f6ff10f0f400",
  "f9f400f0f4f9f8ff17f1ff05f0fff4f4f411fff511f9f58cf8ff11f0f454f6f5f1f8ff08f0f58ffff40ff0",
  "f422faf600f0fef0f6fc22f2ff88f8fc01f9f400f0f485f0ff17f1ff2ff2f6f4f8f413fff588f8fc00f0f5",
  "00f0f64ff6f5f3f8ff88f8fd9ffffc8ffffc89fffcbbfffff8fffcaaffff88fffeccfffcccffffcdffff8e",
  "ffff8dfffcfcfffcffffffb8fffc98fffdedfffcfffffff9ffff99fffdfffff4fffffff7f0f4f5f6fff1f4",
  "fffff2fff1f8f4f9f9fcf9f8f4f1f0fffffffff5f4fcf3f0f4fbfffdf1fcf4f1f0f5f1f0f5f5f6f5f1f8f4",
  "fdf0f5fffff7d1f1f7d9f9ff51f1fff5f5ff73f3ff71f1f771f9f751fff7d1f1ff57f5fff5f1fff1f1f7ff",
  "ffff55f9f75ff1f751f1f755f7f7f1f9f7d9f3ff8fffff88f2f44cf4f418f0fef8f4fc2ef2ff0df0ffffff",
  "ff08f0f489f1ff4ef5ff0df0f4f8f0f43ffff708f8f40cf0f50bf4f44df7f5f9f8f48ff8fdcffffc18f0f4",
  "ffffff02f0fef4f4fc2ff2fff0f0f400f9f40ff2f481f1ff1ef1fffffffff2f4f4ffffff88f9fc22f2f7f8",
  "f0f4fffffff3faf6ffffffafffffaafffff2f2ffe6f6fff7f7ffaaf2ffffffffb2fbffffffffa3f6ffa6f3",
  "ffaff7fff2f2ffbfffffa2faffa2f2ffa2f2fffffffff3faffffffffbffffd00f0f400f0f6f0fffef8fcfc",
  "f2f2ff22f2ff0ff9f4ffffffcff4ff27ffff05fff4ffffff11fff5f0f8f400f1f500f0f444f6f5f1f8f488",
  "f9fd9ffffd11f1fd1ff1fd13f1fff1fdfd33f3ff11f1ffffffff11f1fd91f1ff1ff1ff9df9fdf1f1fd11ff",
  "fd11f9fdddfdfdg13/3f9fd99f9fdbffff531fff5f5f5f5f3f1fff1f5fd73f3ff31f1f5ffffff7ff1f5b1f",
  "1ff37f3ff35f1f7f1f5f533fff773fbf735f1f533f1f5fdfffdf1fff539fff5affff600f0ff98f8fc80f0f",
  "ef8f4fcfffffff0f0f4ffffff44f4f481f0ff06f1fffffffff2f0f5g12/11f1f580f0f466f6fffbf8f408f",
  "0f7cffffcc9f8fdffffffc9fafef9fcfcebfeffeffafec9f9ffe9f8fcf9f8ffcff9ffcdfcfcf9f8fcdbfff",
  "dcff8fecbf8fdc9f8fcedfffdfbfbfedff9fdcffff4ffffff22f2f704f2fef0f6fc22f2ff00f6f4ffffff0",
  "0fef4fffffffff3ff05f2f4ffffff11fff5a2fbff00f2ff00fff444f6f5f3faf4f8f2f5affff666f6f626f",
  "2f632f2fef2f6fe33f3ff22f2fe22fbf666f6f6a3f2ff36f3ff3ff2f6fafafeb3fff722faf63af2f722f3f",
  "666f6fff3faf62af2f7cffffc01f3fcfff5fe00f1fef0f5fcffffff22f3feffffff22f7fe81f9ff06f1ff0",
  "5f1fcf8f1fcf1fffd04f9fc88f9ff00f1fe44f7fdf3fbfe08ffffbffff681f8f491f8f4a3fafef5fcfcfff",
  "fff8ff8f491fbf4c5fcf491f8g15/1f8fc91fff581f8f481f8ff81fff4c5fef5ffffff99f9f58ffffc89f8",
  "fc88f8fcccfcfefffffffafaff8cf8fc89f9fdffffff89f8ff8ff9fffdfcfcf8f8fc9ffffd88f8fc88f8ff",
  "aafafeecfefdf9f9fdffffffdffff5cafafc4bf4f44af8fefaf4fc6af2ff4af0f4caf9fcfafff4fbf3ffce",
  "f1ff4ff0f4faf4f4fffff57bfff54af0f74af0f64ff6f5fbf8ff5ff1ffcffffc0ff0ff00f1f445fffef0fc",
  "fc22ffff0ff0f410f9f44ff0f481f4ff06f1ff0ffffff0f1f4ffffff00f8f4ffffff00f0f444f6f5f1f9f4",
  "08f0f58ffff400f0f40ff0f404f4fefff4fc2ff6ff04f0f414fdff00f0f4c5f4ff16f1ff5df0f4f0f1ff11",
  "fff508fcf400f0f511f1f5ddfffffff8f408f0f79ffff700f2f619f3f7fffffff0f6feffffff40fff680fb",
  "f6ffffffd5f6ff06fbff05faf6f8f2f611fff744fff650f2f700f2f644f6f7f5fef60ff2f7fffffeffffff",
  "8cfcfcfefefefffdfceffeff8cf8fc8ef9ff8cf9fcadf8ff8ef9ff8df8fcfcf8fc9dfffd8cf8fcbdf9fd8c",
  "f8fcccfefdfdf8fc8cf8fdfffff4fffffff1f1f4f1f0fefffffff3f2fffffffff1f9f4f1f5f5f5f0fff7f3",
  "fffdf0f4f1f1f4f1fff5f5fcf4f1f0f5f1f0f4f5f6f5f5fcf4f9f0f7cffff510ffff00fff500fffff0fffd",
  "22ffff08fff500fff700fff581ffff06ffff07fff5f5fff5f9fff540ffff0ffff550fff54ffff5f1fff50f",
  "fffdbffff69af8ff13f1f79af8fef2fcfe36f2ffffffff13f9f712fff693f8ff16f1ff37f8f7f2fff613ff",
  "f756fcf69ff8ff76f4f656fff7f3f8f61af0f7"]

/-- Packed bitset 23 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask23 : Nat := sunMask% [
  "affff722f2f722f3ff22f2fff2f6ff22f2ff22f2f722fbf722f2f7abfaffaefbff27f2f7f3f3f7bbffff22",
  "faf722f2f722f2f766f6f7f7feff2af2f79fffff10f0f432f2f698f8fefff5fc32f2ff1ff0f4g12/91f0ff",
  "17f1ff15f0f4f1f1f511fff554fcffbafaff33f2f654f6f5f1fff51ffff58ffffcfdf8fc9df9fdfdf8feff",
  "fcfcaffaffffffff9df9fd8df8fc8df8ff8ff9fffffffffdf8fc9dfffd8df8fc8df8fd8df8fdcffefdfff8",
  "fc8df8ff8fffff01fff4f1fff445fffef1fffc23ffff23fff601fff401fff5f1ffff07ffff05fff4f1fff4",
  "f1fff50fffff01fff501fff445fff5f1fff419ffff8ffff400f0f400f1f511f1fff0f4fc66f6ff00f0f400",
  "f9f400f0f4f9f8ff17f1ff05f0fff4f4f411fff511f9f588f8ff01f0f444f6f5f1f8ff08f0f58ffff40ff0",
  "f422f2f600f0fef0f4fc22f2ff88f8fc00f9f400f0f481f0ff17f1ff2ff2f6f0f0f411fff588f8fc00f0f5",
  "00f0f44ff6f5f1f8ff88f8fd8ffffc8ffffc88fffcbbfffff8fffcaaffff88fffcccfffcccffffcdffff8e",
  "ffff8dfffcfcfffcffffff88fffc88fffdcdfffcfffffff9ffff99fffdfffff4fffffff1f0f4f5f4fff1f4",
  "fffff2fff1f0f4f9f9fcf1f0f4f1f0fffffffff5f0f4f1f0f4f9fffdf1f8f4f1f0f5f1f0f5f5f6f5f1f8f4",
  "f9f0f5fffff751f1f7d9f9ff51f1fff1f5ff73f3ff51f1f751f9f751fff7d1f1ff57f5fff5f1fff1f1f7ff",
  "ffff51f9f75ff1f751f1f755f7f7f1f9f759f1ff8fffff08f0f44cf4f408f0fef8f4fc2af2ff08f0ffffff",
  "ff08f0f489f1ff4ef5ff0df0f4f8f0f43bfff708f8f408f0f509f0f44df7f5f9f8f48ff8fdcffff400f0f4",
  "ffffff00f0fef4f4fc2ff2fff0f0f400f9f40ff0f481f1ff06f1fffffffff0f0f4ffffff88f9fc22f2f7f0",
  "f0f4fffffff3faf6ffffffafffffa2fffff2f2ffe6f6fff7f7ffa2f2ffffffffa2fbffffffffa3f2ffa6f3",
  "ffaff3fff2f2ffbbffffa2faffa2f2ffa2f2fffffffff3faffffffff9ffff500f0f400f0f4f0fffef8fcfc",
  "f2f2ff22f2ff0ff9f4ffffffcff4ff27ffff05fff4ffffff11fff5f0f8f400f1f500f0f444f6f5f1f8f488",
  "f9fd9ffffd11f1fd1ff1fd11f1fff1f5fd33f3ff11f1fdffffff11f1fd91f1ff17f1ff9df9fdf1f1fd11ff",
  "fd11f9fdddfdfdg13/1f9fd99f9fdbffff531fff575f5f5f1f1fff1f5fd33f3ff31f1f5ffffff3ff1f5b1f",
  "1ff37f1ff35f1f5f1f1f533fff733fbf731f1f531f1f5fdfffdf1fff539fff5affff600f0ff88f8fc00f0f",
  "ef0f4fcfffffff0f0f4ffffff44f4f481f0ff06f1fffffffff0f0f5g12/11f1f500f0f466f6fff1f8f408f",
  "0f5cffffcc9f8fdffffffc9f8fef9fcfcebfaffebfafec9f9ffc9f8fcf9f8ffcff9ffcdf8fcf9f8fcd9fff",
  "dcff8fcc9f8fdc9f8fccdfffdfbfbfedff9fdcffff4ffffff22f2f700f2fef0f6fc22f2ff00f2f4ffffff0",
  "0f2f4fffffffff3ff05f2f4ffffff11fff522fbff00f2ff00fff444f6f5f1faf4f8f2f5affff666f6f622f",
  "2f622f2fef2f6fe33f3ff22f2f622fbf666f6f6a3f2ff26f3ff27f2f6fafafe33fff722faf622f2f722f3f",
  "666f6fff3faf62af2f78ffffc00f1fcfff5fc00f1fef0f5fcffffff22f3feffffff22f3fe81f1ff06f1ff0",
  "5f1fcf0f1fcf1fffd00f9fc88f9ff00f1fc44f7fdf3fbfe08ffffaffff681f8f481f8f4a3fafef5fcfcfff",
  "fff8ff8f481f9f4c5fcf481f8g15/1f8f491fff581f8f481f8ff81fff4c5fef5ffffff99f9f58ffffc88f8",
  "fc88f8fcccfcfefffffffafaff88f8fc89f9fdffffff89f8ff8ff9fffdfcfcf8f8fc9ffffd88f8fc88f8ff",
  "aafafeccfefdf9f9fdffffffdffff5caf8fc4af0f44af0fefaf4fc6af2ff4af0f4caf9fcfafff4fbf3ff4e",
  "f1ff4ff0f4faf0f4fbfff55bfff54af0f54af0f44ff6f5fbf8ff5ff1ffcffff40ff0ff00f1f444fffef0f4",
  "fc22ffff0ff0f400f9f40ff0f481f0ff06f1ff0ffffff0f1f4ffffff00f8f4ffffff00f0f444f6f5f1f9f4",
  "08f0f58ffff400f0f40ff0f400f0fefff4fc2ff2ff00f0f400f9ff00f0f4c5f4ff06f1ff05f0f4f0f1ff11",
  "fff500f8f400f0f511f1f5ddfffffff8f408f0f59ffff700f2f611f3f7fffffff0f6feffffff00fff600fb",
  "f6ffffffc5f6ff06f3ff05f2f6f0f2f611fff744fff600f2f700f2f644f6f7f5fef60ff2f7fffffeffffff",
  "8cf8fceefefefcfdfceefeff8cf8fc8cf9ff8cf9fc8df8ff8ef9ff8df8fcfcf8fc9dfffd8cf8fc9df9fd8c",
  "f8fcccfefdfdf8fc8cf8fdfffff4fffffff1f1f4f1f0fefffffff3f2fffffffff1f9f4f1f1f5f1f0fff7f3",
  "fff5f0f4f1f1f4f1fff5f5fcf4f1f0f5f1f0f4f5f6f5f5fcf4f9f0f5cffff500ffff00fff500fffff0fffd",
  "22ffff00fff500fff500fff581ffff06ffff05fff5f5fff5f1fff500ffff0ffff500fff54ffff5f1fff50f",
  "fff59ffff69af8ff13f1f79af8fef2f4fe32f2ffffffff13f9f712fff693f0ff16f1ff17f0f7f2fff613ff",
  "f756fcf69ff8ff56f4f656fff7f3f8f61af0f7"]

/-- Packed bitset 24 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask24 : Nat := sunMask% [
  "fffff7fefafffff7fffffffff7f6fffefafff6f2fff6fffffff7fffffffffefffff7f3fffff3fffffffffe",
  "g11/7g11/7feg128/dffffcfdg19/cfceffeg26/effdg15/dffffcdfffcfffffffdg13/cfcg13/1fffff3f",
  "ffcg11/cfffffff3fffff7fffefffffdfffffff7fffff5fff5fffff6f1fff7g13/1g11/1fffcffffffafff",
  "fe22fffff3ffffbbfffff7fffeeeffff72fff6aafffefafffeffffff37ffffb7g10/73fffffffff7ffffff",
  "3bg11/bg19/8fff3faf7fafefff1f6fdfffbfff8fffdf3fffff4f4fdfff9fff7f7fffff2f7fffafffffff7",
  "f8fffdfffffff0g11/3f8ffffffff9ffffe8g18/9fffffaffffe8ffffeefffefcffffdfffffafffffbffff",
  "cfffffefffffffafffcfffffffdg27/4fffffffff5g11/5g11/9f4fffbfefffdfcfff1g11/5fffff3g13/4",
  "g23/cg19/bfbffd9fffff5f5fffbfbff79g11/1g17/df1fffffbffffffffddg11/9g29/8fffefcfff4f8ff",
  "fef9fffcfefffffdg11/8g11/efffffdfff4fffff6g11/4fffffffbg11/9fffcffffffcffffdg12/cfffff",
  "fdfdfdfffffff9f8fdeffffffffefffff9ffdff9g11/effffffffcdfffdfffffff9g13/affffffffefffff",
  "affffff3fafffffffff7ffffbbfag23/effa7fbg11/afffffffffbg10/abg11/7g19/6fffffeg20/6g20/6",
  "ff6fffffeg11/7g17/eg23/9ffffd11f1fffff1fdg12/bffbfff1f1fffffffff1f5ffffffff3ff3ff9df9f",
  "dfff3fff9fffff9fffdg21/dfdg11/7f1fffffff5fffbfffff5f5fdfbfbfff9f1f5g11/dg13/5f1f7fff7f",
  "7f7fff7fbfff7fffffffbg21/7fffffff2f0fff8fafcfffefef9f5fcfffffff0f0f4fffffff4f4fdfff2ff",
  "f7f1g11/3f7g33/8fffffff7dffffdcdf8fffffffff9fffffbfefeg21/efefffffffff9fffdfcfcfffafef",
  "bffffeffffefffffff9g11/bfbfeffffffdffffdfffffffefafffcfeffffffffeffaffecfefefffffffcfe",
  "fcg12/ddfbfdg12/eg12/dg11/bfag128/cffffc8bfffeffffff9bfffffbfdfcffffffebfbfeg11/e9g11/",
  "8ff9fdfffbfffbffffcefffcg19/bfbfeffffffbfffffabg17/5g10/efffffb3fffff7ffffbg24/5ffffe9",
  "g10/e1g22/9ffffdbbfffffbfffdg13/bfffffffffdfbg40/dbg10/bbg11/bfffdffffffdffff5fafffeff",
  "fff4dafffefffffcfaffff7afff6fffffffafffeffffffdfffffdffff4g13/bfff5fffffffag16/7g11/af",
  "f1fffffbfefffffff7fffcaeffffcff8fcf6fbfffff4fcbffdffffffff9ffffffff7f7ffffffcafff4ffff",
  "ffa2g11/3f9g128/bfffffeafafefbf3fffffffff7g10/e2fffeaafbfefffffffff6ffaffbffa7faf6fffb",
  "g21/7g13/efeg11/eg13/eg57/eg19/eg41/9fefeg19/3fbfef9f5fdfff0fffff7fffdf0fdfff3fff5g17/",
  "bg11/5fcfcffffffeffff5b9fffff8fff5a8fffffffffdaaffff6affff2afffff8g10/2effffaffff5ffff",
  "fff9fff7eg12/8g16/6fffffbffff7fffffffff5f7g24/bg11/dfffff9ff5ffbffdfffffff7fffff7fffff",
  "7g21/dfffffff7"]

/-- Packed bitset 25 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask25 : Nat := sunMask% [
  "g240/dffffffdg52/eg18/dg31/cg21/bg23/3fffff7g35/1g40/efffff2bfffffbffffbbfffff7g11/2g1",
  "1/bg10/bg17/77g16/bg12/bg19/afff3fffffafeg15/afffff3g13/dfffff7g21/ag23/bf8ffffffffdff",
  "fff8g18/9g10/e9ffffeffffffdg10/ag24/bg49/7g23/bfffffbfffffdfffff5g11/7fffff3g57/bfbfff",
  "ffffff5g10/7g12/1g19/3fffffbfffffffffdg41/9g11/cfffff9g11/dg11/ag59/9g10/eg36/bfaffeff",
  "ffffffefffffbfffffbg11/eg35/ag21/7fefffffffff7g31/eg17/eg20/eg32/6fffffeg20/6g20/6g20/",
  "7g17/eg29/5ff1fffff7g23/5g11/5ffffffff7ff3fffff9fffff3g51/9g11/bfffff5g13/9g29/9ffffff",
  "fff7fffffbg43/1fffbfafffffefff9g11/1f0fffffffff5f4fffff2fffff9g47/8g128/dg36/dg31/bg39",
  "/bfbg128/dfffff8bg61/dfffffffffbg65/5g10/efffffbffffff7g29/5fffffbg10/eg23/dffffffbfff",
  "ffbg71/bg23/bg10/dffffffbg10/dag29/bg10/dg24/bg59/7g17/7g202/ebfbfffbf3fffffffff7g10/e",
  "2g19/7ffbg78/eg121/eg23/bfffffdfffff0fffff7fffff0fffff3g35/cg14/b9fffffaffffa8g16/6aff",
  "ffaafffffcg10/3g18/9g82/bg77/"]

/-- Packed bitset 26 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask26 : Nat := sunMask% [
  "g240/dffffcg21/cg32/effdg25/dg21/cfcg13/3fffffbfffcg19/3fffffffffefffffdg17/dfffffef3g",
  "17/3g11/bfffcffffffafffff2bfffffbffffbbfffff7g10/72fff7affffefbg10/bfffffb7g10/73fffff",
  "ffff7fffffffbg11/bg19/8fff3faf7fafefffff6fffffffffafffffbfffff7f5fdfffdfffff7g21/ag11/",
  "3g11/bf8ffffffff9fffff8g30/bffffeg11/dfffffafffffbg18/bg39/6fffffffff7g23/bf5fffffffff",
  "dfffff9g11/5fffff3g13/5g23/cg19/bfbffdbfffff7f7g21/3g19/3g27/bg33/efffff5fafffefbg23/b",
  "g21/6g17/5fffffffbg11/bfffeffffffcffffdg12/eg23/eg14/9ffdff9g11/eg13/dfffffffbg13/afff",
  "fffffeg12/3g61/eg20/eg143/bffffd3ff5fffff1fdg21/1g11/5ffffffff3ff3ffbff9fdfff3g13/dg35",
  "/7fbfffffffdfffbfffff7fdg11/9fdg11/dg13/7fdf7fffff7f7g49/1fffffefcfffefefff5fffffffff3",
  "f1fdfffffff7f5fdfff2fffff9g11/3g35/8g133/dg47/dg55/bfbg128/dffffd9bg19/dg26/dg11/9ff9f",
  "ffffffffbfffffffffdg19/bfbg33/7g10/eg17/bg30/bg10/e3g22/dffffdbbfffffbg83/bg11/bfffdff",
  "ffffdffff7fbfffffffff6dbg29/bg10/dfffffdffff6g13/bfff7fffffffbg47/7g63/dfffffff7g142/b",
  "fffffebfbfeg24/e3g19/7ffafffffaffff6fffbg183/bfeg21/bfbfefbfdfdfff0fffff7fffff0fffff3g",
  "21/bg13/cfcffffffeffff5bbfffffbfff5aag16/6affffaag16/3fffffag12/bg17/bg64/bg20/dffbffd",
  "g50/"]

/-- Packed bitset 27 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask27 : Nat := sunMask% [
  "fffffffffag15/7fefffefafff6f2fffefffffff7g17/3g41/eg128/dffffffdg19/cfffffeg26/eg18/df",
  "fffeg12/dg13/cg15/1fffffbg23/3g41/1g17/1g22/afffff23fffff3ffffbbfffff7ffffeefffff2g11/",
  "ag10/bg17/77g17/bg11/bg19/afff3fafffafefff1fefffffbfffafffffbfffff6f7fffffdfffff7g33/1",
  "g11/3f8ffffffff9fffff8g18/9g11/8ffffeeg16/ag36/dg37/7g23/bfffffbg11/9g11/7fffff3g59/bf",
  "ffffffff7f7g21/3g25/bg21/bg29/9g11/8fffff9fffffefffffdg11/ag47/bg11/9g10/eg36/bfaffeff",
  "ffffffefffffbfffffbg11/effffffffeg12/bg13/ag14/bffffff3g11/7ffffbbfag23/effbg14/ag21/b",
  "g142/bfffff1ff1g20/bffbfffff1g11/7ffffffff3ff3fffff9fffff3g35/dg15/1fffffff7fffbfffffd",
  "f5fffbfbfffff9g29/1fffffffff7g47/3f0fffefefffffefffdfdfffffffff0f0fffffffff6f6fffff2ff",
  "fff1g11/3g35/8ffffffffdfffffcff8fffffffff9fffffbfeg23/eg11/9fffffcfffffaffffffffeg12/b",
  "g11/bfbffffffffdg12/efag14/effafffeg11/efeg17/bg14/eg24/bfeg134/8bg10/9bfffffffdg41/9f",
  "ffffbfffbffffdg35/bfffffabg17/5g10/efffffbbg35/5g17/5g22/dffffffbfffffbg17/bg11/bg40/d",
  "g12/bg11/bg10/dffffffbg10/deg11/effff7ag11/ag10/dg68/7g15/7ffffefffffcffeg11/6g32/cg12",
  "/7g11/7g130/bfffffebg28/e2ffffaag13/7ffbg36/7g41/eg121/eg23/bg11/0fffff7fffff0fffff3g3",
  "5/cffffffffefffffb9fffffaffffa8g10/aaffff6fffffaafffffbg10/2g18/9g17/9g64/bg77/"]

/-- Packed bitset 28 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask28 : Nat := sunMask% [
  "fffff7fefafffff7fffffffff7f7fffffffff7f2g11/7g17/3fffff3g35/eg128/dffffcg54/eg28/dg21/",
  "cfcg13/3fffff3fffcg19/3fffffffffeg13/7fffffffffdfffffef3g17/3g11/3fffcffffffafffff23ff",
  "fffbffffbbfffff7g10/73fffeaffffefbg10/bfffffbg11/73fffffffff7fffffffbg31/8fff3faf7fafe",
  "fffff6fffffffffbfffdfbfffff7f7fffffdfff7f7g11/ag21/2g11/3f8ffffffff9ffffe8g18/bg11/bff",
  "ffeffffeg12/afffffbffffcg17/cg35/6fffffffff7g11/5g11/9f6g15/9g11/5fffff3g13/4g23/cg19/",
  "bfbffdbfffff7f5g21/3g19/5fffffbg21/bg33/efefffefafffefbg23/bg11/efffffffffcg17/cffffff",
  "fbg11/bfffcffffffcffffdg12/effffffffdg14/eg14/9ffdff9g25/dfffffffbg13/bffffffffefffffa",
  "ffffff3g46/e7g178/9ffffd53f1fffff5fdg19/3f5fffffffff3f7g11/3ff9ff9fdfff3g13/dg35/7f3ff",
  "fffffdg11/dfffffffffbf9f5g27/9fffffff7f7g17/bg29/3f0fffffefcfffefefffdfffffffff3f0fcff",
  "fffff7f7fffff2fff7f9g11/3g35/8g141/efafffefeg17/eg69/bfeg128/dffffd9bg10/9bfffffbfdg38",
  "/9ff9fdfffbfffbfffffffffdg19/bfbffffffffbfffffabg17/7g10/efffffbg54/3g28/bbfffffbfffdg",
  "23/dfbg53/bg11/bg10/dffff5fafffefffff4dg17/7bg11/bg10/dg10/6g17/5g39/5g15/7g13/dfdffff",
  "fffff7fffffdffffffffdg30/7g11/7g130/bfffffebfffeg24/e3fffeabfffeg12/bfffffaffff6g53/eg",
  "13/eg57/eg63/eg23/bfefff7fffff0fffff7fffff0fdfff3g35/cfcffffffeffff5bbfffffbfff5aag16/",
  "6fffffaafffffbg10/2effffag12/bg17/ag64/bg17/bfffffbg53/"]

/-- Packed bitset 29 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask29 : Nat := sunMask% [
  "fffff7fffffffff3fffbfffff3f7fffffffff2f3g11/3f7fffefffefffff7f3f7fff3fffffffffefefffff",
  "ffff2g11/7fefffefeg122/cffffcg21/eg23/dffeffcffeg16/effffffdff8fcg21/8fcfffefffffffff3",
  "fffff3fffcg19/3fff7fffffef3fff7fffffff7fffffffffdfffffef3g17/3g11/3fffcffffff8fffff2bf",
  "ffffbffff9bfffff3g10/72fffeaafffefbg10/97ffff9g11/73ffff93fff5ffffff33g21/7fffffffff8f",
  "ef3faf6fafafffff6fffffffffafdfcfbfffff3f1f7fff8fff7g13/afefffffffafafffffffff2g11/3f8f",
  "ffefeff9ffffeaffffeg13/bg11/bffffeffffeffffffcfffffafffff9ffffcg12/bbfffcg19/bg15/6fff",
  "ffffff3g11/5g11/9f4fffffffff9f7fff9g11/5fffff3g11/df5g23/cg19/bfbffdbfffff7f5g21/3ffff",
  "fff1fffffffff7fdg14/dffdfffffffffbg33/6fffffefafffefbg23/bg11/efffffffff6g17/dfffffffb",
  "g11/bfffeffffffcffffdfffcffffffffeffbfffffdg14/effffffffbffeff9ffdg14/effffffffdbf9fdf",
  "ffffffbg13/affffffffefffffag47/bfffffeeg13/effffffffbafaffffffffag143/bffffd73f5fffff1",
  "fdfffffff7g11/3f5fffffffff3f1fffff1ff3fffffbff9fdfff3fffffffff3f9fdg35/5f3fffffffdf7fb",
  "fbg15/3f9f5g11/7fffffff7fffff7fdfffffff7g31/3fffdg15/0fffffeg11/4fffffffff7f1g11/dffff",
  "f2fff7g13/3g35/8g141/6f2fffefag15/6f7g47/bfffffffff3g11/3fafffeg244/bfffffabfffff7faff",
  "fffffff7fcffffffffeffffffffbffffffffbff9g17/effffffffb3f8ffffffffa3g22/dffffdbbfffffbf",
  "ffdg36/dg16/dg24/bbg11/bfffdffffffdffff5g11/5dbg16/dffffffbfffffbfff7ffffffdfffffdffff",
  "5g13/bfff5fffffffbg22/dffffdbff1fff7f3f7dffffff7g13/9fdfffbffffffffbff5g26/9bf9fdfffff",
  "fb3g11/3fffffff7ff9fffffeafffffffffc8efffeg12/dffffdbg11/cffffffeffffdffffcfffffffbfff",
  "f9ffffeffffffbbg15/effffffbfffff63f3f6g24/63fffeg15/7ff2fffffaffff6fffbg20/bbg27/eg11/",
  "dfefffefffdg14/eefffffffdffefffffeeg15/effffffdefdg23/dfcg11/5g13/bfafeg25/bf5fffff0g1",
  "1/0f4fff3fffbg17/bg13/cfcfff6ffeffff53bfffffbfff5aag16/6ffff7aafffffffff7afffff2g10/5f",
  "ffffffbg17/ag15/dffffffbg24/3feg14/bbfbfff7g10/96ffffbff8g15/6fcg21/3fbfffef6ff"]

/-- Packed bitset 30 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask30 : Nat := sunMask% [
  "fffff7fffffffff7fffffffff3f7fffffffff2f3g11/bfffffeg11/bfffff3fffffffffeg11/2g13/eg133",
  "/eg21/eg83/cfcg13/3fffff3fffcg19/3fff7fffffeg23/dfffffff3g17/3g11/bfffdg12/2bfffffbfff",
  "f9bfffff3g10/72fffeaffffefbg10/b7ffff9g11/73g17/bg31/cfef7fef6fefefffff6fffffffffefffc",
  "fffffff7f5fffffdfff7g13/efffffffffeg11/6g13/cg13/eag30/bffffeffffeffffffdfffffafffffbf",
  "fffcg13/bg39/6fffffffff7g11/5g11/bf4fffffffff9fffff9g11/5fffff3g37/cg19/bfbffdbfffff7f",
  "5g21/3fffffff3g11/dg27/bg33/efffffffafffefbg23/bg11/efffffffff6g25/bg11/bfffeg11/dg12/",
  "effbfffffdg14/eg14/9ffdg14/eg21/bg13/bg14/eg68/eg20/eg148/d73f5fffff1fdg19/3f5ffffffff",
  "f3f1fffff9ff3fffffbff9fdfff3fffffffff3g39/7fbfffffffdfffbfbg17/9f5g25/7fdfffffff7g35/d",
  "g15/1fffffeg11/4fffffffff7f1g11/dfffff2fff7g13/3g35/8g141/7fffffffbg15/7f7g57/3g11/bfb",
  "g254/abg17/7g10/eg17/bg30/3g10/e3g27/dbbfffffbfffdg79/bg11/bfffdg11/7g11/7dbg40/dfffff",
  "dffff7g13/bg11/bg27/dg19/7g15/dg55/7g148/63f3f6g24/63fffeg15/7ff2fffffaffff6fffbg183/b",
  "fag27/bf5fffff0g11/0fdfff3g21/bg13/cfcg11/5bbfffffbfff5aag16/6fffffaag16/3g10/5fffffff",
  "bg17/ag64/bg17/9fffffbffcg50/"]

/-- Packed bitset 31 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask31 : Nat := sunMask% [
  "fffff7fffffffff7g21/3f3g11/bfffffefffffffff7f3f7fff3fffffffffefefffffffffag13/efffeg12",
  "9/eg21/eg29/eg29/cg23/cfcg13/3fffffffffcg19/3fff7g29/dfffffff3g17/3g11/bfffdg12/6bg17/",
  "3g10/73fffefffffffbg10/bfffff9g11/73g16/3bg21/7fffffffffcfffffeg11/6g11/dfffffffff7f5f",
  "ffffefff7g13/efffffffffefefffffffff6g13/cg13/eaffffeg42/efffffag64/6g21/dg11/9f4ffffff",
  "fffdg23/bg11/dg25/cg21/bfffffffff7f5g21/bfffffff3g11/dg27/bg39/efffffffbg23/bg11/eg35/",
  "bg15/eg11/dg54/dg36/bg97/eg169/d73f5fffff1fdg19/3f5fffffffff3f1fffff3ff3fffffbff9fdfff",
  "3fffffffff3f9g37/5fbfffffffdf7g19/3f9f5g19/7fffff7fdfffffff7g35/dg15/0fffffeg11/4fffff",
  "ffff7f1g11/dfffff2g17/3g35/8g143/7g21/7f7g47/bfffffffff3g11/bfbg254/abg17/7g10/eg17/bg",
  "30/3g10/e7g27/dg65/dg25/bg11/bfffdg11/7g11/7g42/dg10/7g25/bg28/bff1fffff7f7fffffff7g61",
  "/dffffffffb3g28/eg29/dffffdg12/cg11/dffffcg24/bg29/63fff6g24/63fffeg18/2fffffeffff6g24",
  "/bbg147/5g51/2g11/1f5fff3g35/cfcg12/bbfffffffff5g18/6g17/afffff6g10/7fffffffbg17/bg15/",
  "dg75/dg17/dg32/"]

/-- Packed bitset 32 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask32 : Nat := sunMask% [
  "fffff7fffffffff3fffbfffff3f7fffffffff3f3g11/3fffffefffefffff7f3fffff3fffffffffefefffff",
  "ffffag11/7feg133/eg71/efffffffffcfdg21/cfcg13/3fffff3fffcg19/3fff7fffffeg13/7fffffffff",
  "dfffffff3g17/3g11/3fffcffffffafffff2bfffffbffffbbfffff3g10/73fffeaffffefbg10/bfffffbg1",
  "1/73fffffbfff7fffffffbg21/7fffffffff8fff3faf7fbfafffff6fffffffffbfdfffbfffff3f1fffff9f",
  "ff7g13/afffffffffafafffffffff2g11/3f8fffeffffbffffeag30/bffffeffffeg12/ag10/cg13/bfffc",
  "g19/bg15/6fffffffff7g11/5g11/9f4fffffffff9g17/5fffff3g13/5g23/cg19/bfbfffffffff7f5g21/",
  "bfffffff1g11/dg27/bg33/efffffefbfffffbg23/bg11/eg27/dfffffffbg15/effffffcffffdg36/eg17",
  "/dg28/dfffffffbg22/efffffbg53/eeg178/bffffd73f5fffff5fdg19/3f5fffffffff3f1fffff1ff3fff",
  "ffbff9fdfff3fffffffff3f9fdg35/5f3fffffffdfffffbg15/3f9f5g25/7fffffffff7g31/7fffdg15/0f",
  "ffffeg11/4fffffffff7f1g17/2g17/3g35/8g141/6fafffefag15/7f7g47/bfffffffff3g11/3feg248/b",
  "fffffabfffff7fafffffffff7fdffffffffeg20/9g17/efffffffff3f8fffffffff7g27/dfffffffbfffdg",
  "53/dg25/bg11/bfffdffffffdffff5g11/5g31/bg10/dg10/5g17/5fffffffbg22/dffffdbff1fffffbg23",
  "/9fdfffbg11/5g29/dfdfffffff3g11/3g130/bfffffebfffeg24/63fffeg18/3fffffaffff6g53/eg11/d",
  "feg31/dffffffffeeg15/efffffffffdg23/dg13/dg15/ag29/5fffff0g11/0fdfff3g35/cfcffffffefff",
  "ffbbfffffbfff5aag16/6fffffaag16/2g10/dfffffffbg17/ag49/eg41/cg17/cg32/"]

/-- Packed bitset 33 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask33 : Nat := sunMask% [
  "fffff7fffffffff3fffffffff7f7fffffffff3f3g11/3fffffefffefffff7f3f7fff3fffffffffefefffff",
  "ffffag11/7fefffefeg127/eg71/efffffffff8g23/8fcfffefffffffff3fffffbfffcg19/3fff7fffffff",
  "3g21/dfffffff3g17/3g11/3fffcffffff9fffff3bfffffbg11/bg10/7bffffbbfffffbg10/dfffff9g11/",
  "7bffff9bg11/bg21/7fffffffff8fffbfag11/6fffffffffbfdfffbfffff3f1fffffbfff7g13/affffffff",
  "fafafffffffff2g11/3f8fffefeffbffffeaffffeg48/eg23/bg40/6fffffffffbg11/dg11/9f4ffffffff",
  "fdg23/bg37/cg19/bfbfffffffff7f5g29/3g11/dg27/bg39/eg43/eg51/effffffdffffdg54/dg24/bg11",
  "/bg83/eg178/bfffff73f5fffff7fffffffff7g11/3f5fffffffff3f1fffff3ff7g14/3fffffffff3f9g37",
  "/5f3fffffffff7g19/3fdf5g25/7fffffffff7g31/3fffdg15/0fffffeg11/4fffffffff7f1g17/2g17/3g",
  "35/8g141/ef2g21/7f7g47/bfffffffff3g11/3fafffeg250/abfffffffbfffffffff7fdffffffffeg20/b",
  "g17/efffffffff3fafffffffff7g27/dg65/dg25/bg11/bfffdg23/7g18/dg23/dg10/7g48/dfffffbff5g",
  "29/9fffffbg11/7g26/dffdfffffffff3g11/3fffffff7ff9fffffeg35/bg23/dffffeg12/9g41/63fff6g",
  "24/63fffeg18/7fffffeffff6g53/eg21/dg32/eeg15/efffffffffdg23/dg13/7g51/2g11/1f5fff3g35/",
  "cfcfff6ffefffffbbfffffbfff5g18/6fffffbbg16/6g10/dfffffffbg17/bg15/dg31/3g17/bfbfff7g11",
  "/6fffffff9g15/6fdg21/3fbfffef7ff"]

/-- Packed bitset 34 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask34 : Nat := sunMask% [
  "effff7a6f2f7affbffb7f7fff6f6ffb7f3ffffffffbeffffaff6fffffbffeeffffaff2f7f7fff7ffffffaf",
  "feg21/7feffffffff9fffff92f0f4bafafe9afcfefffdfcffffff9ff8f5g15/9fffff9ffbff4f4f3f1f7fb",
  "fff7fffcfffffffff3fff6fffffff7fffdffffffdffffcfffefefffffffffcfefffffcfffeg11/dg14/cg1",
  "6/effffffeffcfdg11/dfffffffffcfcfffdffafffffb3fff4f3fff4fffffff3fffcbbffffa3ffffabfffe",
  "f3fffff3ffffefffffeffff4f3fff7f3fff5eg12/3fff5fffffff3fffcffffffafffffaff6f6efffffbff7",
  "fffff6feeff6ffbff2ffaffbfefff6fefffafffffbffbff3fffff7ffbffffffffbf7g11/6fffffffffbfff",
  "ff7f7fffff5fff0f5f3faf7f2f6fff2f6fdf2fafffaf8fdfbf9fff3f6fffff1fffff9fffff2f7f6f8fff3f",
  "ff5fff8fdfffffff2fff7fffffff3f8fffefffffffffefffffcfbfffdfbfffffafffcfafffffbfffffefff",
  "eg23/efefffeg23/dfffffffbfffffffffdfffff4fffffffffafcfff6fffffcfffff2fffff8f7fff9fefff",
  "efefff8g11/5fdfff0fffffffdfffcf4g11/5g11/cfff5f5g12/dff9ffd7f5fff7f5g15/bfffff3g23/7f1",
  "f7ffffffdff9f7fffffffbfff7fffffff3f9ffffffffcfffffcafffccefff4dafffefafffceeffffcg11/e",
  "bfffffbffffceffffcffffcfafff6ffffffcffffcfffffffbfff4fffffffbfffcfffffdcfffffdff5f4fff",
  "fffaff5fffff5fcfffffff3f3f5cffdfeaff7fef3f1ffdff9fffffffffbfffeffffff8ff9fcfffffffbfff",
  "4fffffff3fbfeffffffafffffaafffff2ffffe6f7fff7f7ffbafag21/7f6ffeeffffeff7fffag10/bffbff",
  "fffffffag11/3fbg128/9ffffd97f1fdfffdfd9ffffff3ffffb3f3ff93f1fffffffff3f7g11/bff9ff9fdf",
  "3f1g11/9fdg21/dfdfffdfdfffffff3fffffffdfffbf7fffbf5fffbf3fff3f9g15/3g17/7f5g11/bg21/3g",
  "10/afffff82f0fffefcfc8ff6fefefcfdfffffff2f0f5ffffffe7f6fff7f0ffcff9fffffffff3f3f7g23/4",
  "fffffffff8fdfff5f7dffffdcbf8fdffffffdffffffbfcffebfeffffffffcbfdfffbfefefff8fffff9ffdf",
  "fdfdfff8fefbfffdcff8fefffffffbfffefffffffbfbfeffffffcffff4ffffffa6faf796f6ffffffffa6f2",
  "ff83f6f5ffffffa3feg14/dff3f5ffffff9bfff5affbfffffffff2fff4fffffff3fefcfff7f7g126/8bfff",
  "cfffdfe82f5fef6f5fcffffffa2f3ffffffffaff7fef3fbfffefbff9ff9fdfbf1fff3fffd8ff9fdg19/3fb",
  "feffffffbffff6bbfff4b3fff4fffffff7fffcffffffaffff5bbfffefffffff3g17/3fffff7fff5g13/3ff",
  "f4g17/5ffffffabfafeaaf8fceefdfefffffffafafffefcfdebfbfffffffffbfffffff9fffffcfcfefcffb",
  "ffffdbff9fffffffffag11/bg10/dffff5dafffccffff4cefffefefffceeffffeefff5fffffffbfffeffff",
  "ffdfffffeffff6fefff6fffff5fffff5g11/6fffffffbg16/bff9fff3f9f4d7fffff3fcfca3ffff8ff8fd9",
  "ffdfffffefefffdffcff9ff8g17/8ff8fefffffff3fff4fffffff3fbfdfffdf5g120/9ffff78ag28/c2fff",
  "78ag11/7ffffdeffff8ffff7fbg23/6fff7g23/effffffcefcfcfefefffffdfceffeffcefeffffffffefff",
  "fefffcffeeffffcffcfcfffcfefffffffffdfdg21/efffefdfdfffffdfffffffff9fdfff4g11/6g11/9fef",
  "ff7fffff0fffffbfffff0fdfff1fefffffffffcfdg11/dfffffffffcfcffffffcffff5b2ffff8afff5a2ff",
  "fff3fffdaaffff8ffffd8affffa3fffff3ffffceffff8g12/bfff5g13/afff5g17/dffffffbbfbg20/bff3",
  "ffffffffbbfbffb3fffffbfbffffffffbffbfffbffffb3fff7fffff7g11/7fffffff3fbfffff7f7"]

/-- Packed bitset 35 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask35 : Nat := sunMask% [
  "fffff7fffag15/6feffbffbffffffffbefffffff6g17/6g14/eg26/effffffff9fffff93f0f6bbfafebbff",
  "fefffdfcfffffffffag17/9fffff9fffff6f6fff1f7fbfff7g13/3g11/7fffdffffffdffffdg27/eg26/cg",
  "23/effffdg21/cg15/3fffffbfffcg11/cfbfffff3fffffffffeg29/7f3fff7g13/3g15/cffffffafffffe",
  "fffffefffffbg10/eeg11/affffefffffeg35/7g35/5fff2f7fbfafffafefff2f6fdfffbfffafffffbfbff",
  "f7f7fffffdfffffbfffff2f7g11/7fffffdfffffff6g11/3f8g13/eg19/afffcfafffffbfffffffffeg23/",
  "efffffeg41/dfffff4fffffffffefffffefffffdfffffafffff8fffffbfffffefefff8g11/5fffff0g13/4",
  "g23/cfffffdg15/bfffffffff7f7g21/3g25/3g21/bg11/3g17/bfffffefffcfafffefafffdfeg17/bg11/",
  "efffffffffcfffff6g11/cfffffffbg11/bfffcfffffdeg17/affffffff7fefffffff3f3ffeffffefff7fe",
  "fff3fffffbg13/effffffaffffefffffffbg13/bffffffffefffffeffffffag11/7ffffbafag23/effeg23",
  "/bg12/ag142/bffffd9ff1g20/bffbffdff1g11/7g11/bffdff9fdfff1g13/dg21/dfdg13/3fffffffdfff",
  "bfffffbf5fffbfbfffbfbg87/3f0fffefefcfffefefefcfdfffffff2f0g11/6fffff2fffff9g11/3f7g33/",
  "8fffffff7dffffdcffcg15/bfdg15/bfffffffefefffffffffdffdffdfdfffcfeffffffeffffefffffffbg",
  "11/bfffeffffffdffffdffffffeefafffefeffffffffeffaffebg11/bg16/dffbfdg12/eg24/bfffeg132/",
  "8bfffeffffffaefffef6fdfcffffffe3fbg13/eg12/dff9fdfff9fff3ffff9ffffdg19/3fbfeffffffbfff",
  "ffbbfff6bffffefffffff7fffcffffffefffffbbfffeg31/7fff7g35/7fffffffbfbfffbfffdg13/bg31/b",
  "g33/bg11/bg10/dffff7fbfffecffffceefffefefffcfeffffeeg28/effff6g11/7fffff5g19/bg16/bff9",
  "fffffbfefffffff7fcfcafffffcff8g11/efefffdffffffffcg17/8g12/7g11/3fbfdfffffdg120/9fffff",
  "cbg28/c2ffffaag16/deffffcg30/6g27/efffffffffdfdfefffffffdffffffffeeg33/dfffdfeg57/9fdf",
  "ffeg23/bfefffffffff0g11/0fdfff1g35/cfcffffffeffff7fbffffaaffffaafffffbffffaaffffefffff",
  "aafffffbg10/eeffffeg12/bfff7g13/bg21/dffffffbbg34/bbfffff7g29/3fff7g25/3fffffffff7"]

/-- Packed bitset 36 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask36 : Nat := sunMask% [
  "fffff7fefafffffbfffffffff7f7fffffbfffffffffefffffff7fffffffffefffffff3g41/effffffffdff",
  "fffb3f3f7fbfbffbg22/7g15/9fffff9ffbff5fdfff1f7fbfff7g13/3g11/7fffdg11/cg71/eg11/dg21/c",
  "fcg13/3fffff3fffcg19/3fffffffffeg23/cfffffff3fff7g13/3g11/3fffcffffffafffffag11/bg23/a",
  "ffffeg18/bg22/7g29/7fffffffff8fff3faf7fafefffff6fffbfbfffbfcfdfbf9fff3f7fffff9fffffbff",
  "fff2f7fff8g13/dfffffff2g11/3f8fffefffffffffeg19/bg11/bfffffffffeg23/efffffeg31/bffffff",
  "fffdfffff6fffffffffbg17/bfffffdf7g27/5fffff3g13/5g23/cfffffdg25/7f7g47/1f7ffffffdffff7",
  "fffffffbg33/efefffefbfffffbg23/bg11/efffffffffcfffff6g11/cfffffffbg15/cfffffdcg41/cg17",
  "/dg23/9ffffdg30/efffffbffffff3g16/bbfbg27/eg22/bg155/9fffffd7f1fffffdfffffffff7ffffbff",
  "bfff3f5fffffffff3f7g11/bff9ff9fffff3g35/dg15/3fffffffdfffffffffbf7fffbfbfffbfdg35/5g33",
  "/7g17/2f0fffefefffffefffffefffffffff3f4g17/2fffff9g11/3g35/8ffffffffdffffdcffag53/9ffd",
  "ffdfdfffdffffffffdffffeg23/eg19/6fafffefeg11/bfff7f6g29/3g27/3g11/3feg134/8bfffeffffff",
  "bg47/dffdfdfffbfffbffff9ffffdg19/bfbfeffffffbffffffbfffef3fffefffffff7g10/efffffbffffe",
  "g49/3g28/bbfffffbfffdg13/bfffffffffdfbg53/bg11/bg15/5fbffffdffff5g23/5fffffffbg10/dg10",
  "/7fffff7fffff7fffff5g36/bff9fffffbfeg12/bfffffcffcfdfffdg11/dffffffff9g17/9ffffeffffff",
  "f3g11/3fbfdfffffdg120/9fffffcbg28/c3ffff8bg16/dfffff8ffff7g25/7g27/effffffdffffdfeg16/",
  "cg23/eeg13/dfeg47/dfffffffff9fdfffeg29/7fffff0g11/0fdfff1g35/cfcffffffeffff7b3ffffebff",
  "f5aafffff3g10/efffffaafffff3g10/eeffffag12/bfff7g13/ag65/bfbfff7g19/bg39/3fbffffffff"]

/-- Packed bitset 37 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask37 : Nat := sunMask% [
  "fffffff6g17/6fffff7g10/beg29/7g10/eg35/9fffffd7f7f7befffebefffefffffeffffff9g32/efcf7f",
  "7f7fffff7g13/7g11/7fffdffffffdffffffffeg11/eg23/dg14/dg23/effffdg21/cffffffffaffffff7f",
  "ff6fbfffcg11/ebbffffb3ffffabfffef3fffff3ffffefffffeffffef3fff7fbfff5eg12/3g11/bfffcfff",
  "fffafffffeffff6ffffffbg10/eeg11/affffeg41/7g29/7fffff7fffeg11/6fffff7g11/dfffffdg11/5g",
  "11/efffffcfffffff5fffffdg21/cg13/efffffffbfffdfbfffffafffefefffffbfffffefffeg61/bfffff",
  "ffffdfffff7g11/cfff6fffffeg17/dfffffefefffcg11/dfdfff6g13/4g23/cfffff5g21/7fff7f7g45/7",
  "f7f7g11/7fffffffbg11/3g10/dfffffdfffffdffffdfffffffbg10/dg12/bfffffbg10/dffffdfbfff7ff",
  "ffffdffffdfffffffbg15/dfffffdeg28/efffffff3fffffffffebffffef3g17/bg10/affffeg19/3g10/e",
  "ffffffefffffag11/7f7ffbag23/7f6fffeg11/bg10/bg155/dfffffdff5g21/7ffffd7f5fffffffff7f7g",
  "14/dffdfff7f7g35/dg128/afffffc6f4fffefffcfffffffefefffffffff3f5g15/7f4ffcffdfffffffff3",
  "f7f7g33/cfdg12/cffeg15/bg17/bfffffffefefffffffffdffdffdfdfffdfffbfffdg13/bg11/bfffefff",
  "fffdg11/aeffffbefeffffffffafffffbbg10/ag17/dg30/eg11/bg136/cffffeffffffaff7fef6f7fefff",
  "fffb3f7ffffffffaff7fef3g17/bf5fff3fffd9ffffdg19/3fffeffffffbg10/6bbfffdfffffff7fffefff",
  "fffbfffffbbfffeg25/3fffff7fff5g35/5fffffffffefeaafffcfefffefffffffag39/cfffefffffffdg1",
  "3/ag11/bg15/7defffedffffdeefffefefffeeeg51/5g25/bg19/dfffffffef7g10/a3ffff9ffdff9ffdff",
  "fffefefffdffcffdffcg17/8g12/3g11/3fffdfffff5g120/9fffffceg28/d3fffffag16/deffffcffffff",
  "bg23/6g35/efffefefeg14/dg11/effffffffeffeeffffcffcfffffcg35/efffeg21/dfff6g23/dfffff7f",
  "ffff4g11/cfdfff5g13/dg21/cfcffffffcffff7f6ffffafffffa2g16/9fffff8affffa3fffffbffffceff",
  "ffcg12/bfff5g66/bg11/bbffffb3fffffbg53/3fffffffff7"]

/-- Packed bitset 38 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask38 : Nat := sunMask% [
  "fffffffeffffeg12/7fffff7g10/beg16/eeg11/7g10/bg24/7g10/bffffff7f7f7fefffebefefeg45/efe",
  "f7f7f7fffff7fffeg21/7g31/efeg53/efffffffffcfdg11/dfffffffffcfcfffdg13/ef3fff4g13/bffff",
  "f3fffffbfffef3g21/cf3fff7f3fff5g25/bfffcffffffafffffeff6ffffffffbffffffff6g11/7ffaffff",
  "efffefffffeffffffffbg22/7g27/7f7fffffffffefff3fff7fafefffff7fff3fffffbfdfffbfdfff3feff",
  "fffdg11/efffffcfffbfffdfffdfdg19/3fcfffefffffffffefffffeg35/eg25/eg27/dg17/dg21/efffff",
  "eg19/efffefeg21/6g13/5g11/dg11/cfff7f5g25/7f7g15/bg31/5f7ffffffdffdf7g19/3fdg33/bg23/b",
  "g23/bfff7g11/dg11/dg11/dfffffdeg10/6g30/effffeg25/bg10/bffffeg11/efffffff7g10/eg12/2ff",
  "ffeeg10/bbg29/effffeffffffeg10/bg24/bg130/dfffffd7f5g15/7fffff7ffffd7f5fffffffff7f7g14",
  "/dffdfff7f7g11/dg23/dfffffdfffffffff7g17/bf7fffbfffff3g35/7f5g33/3g16/d6f4fffeffffbffe",
  "fffffefffffffffbf5g17/4ffdffdfffffffff3f7g35/cfffffdffdffffffffeg32/effffffffefefffcff",
  "fffdfffffdfdfffdfffffffddffcg13/eg11/effffffcg12/7g17/7ffffd3f7fffffffffbfeg14/dg11/dg",
  "30/3g136/effffefffffeaffffef7f7fffffffff3f7g11/7fefffffffeg11/bf7fff3ffffbg24/3fffefff",
  "fffbffffefffffef3fffcfffffff7g16/bffffeg25/3fffff7g21/dg17/dffffffeffffeeafffceefffeff",
  "fffffbg39/cfeffffbffffdg25/bg16/dfffffdffff5g31/bg27/7fffff5g25/bg19/dfffffff6g12/b7ff",
  "ffdffdfffffdfffffefefffdffdffdff8g42/3fffffffdf5g125/7feg29/3fffffag29/bg51/effffffcef",
  "ffefeg16/dg16/efffcffeeffffcffffffffcfefffffffffdg23/efffffdg23/eg29/7fffff4g11/cfdfff",
  "5feg23/dfffffffffcfcffffffeffffff6ffffeffff5aag22/aafffff3g10/eeffffag12/bfff5g17/dg61",
  "/bfffff3g23/bg15/7g19/3fffffff7f7"]

/-- Packed bitset 39 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask39 : Nat := sunMask% [
  "affff7ffffffe3ffffaafffff3f7fff7g10/bafffff7f7f7fffeffeeffff67f6f7f3fff7fffffffafeffee",
  "fffffafefffefff7f7feffebfeffdfffff9afefefafffebefefeg12/5ffcf6g18/57ffff17f4fef3f5f77b",
  "ffff76fcfffefffff3fef6f6fff7f3fff7g11/cg15/efeg53/cfffffffffcfdfffffffffdfdfffffffffcf",
  "cfffcfffffffff3fff4f3fff4fffffefffffffbfffff3fff6fffffcf3fff7g17/cf3fff7f3g17/3fff4fff",
  "ffdf3fff4fbffffafffffaff6ffffffffbffffffff6ffffffff7ff6feaffffefff7fffffeffffffff2ff7f",
  "fffffff7fffff3ffff7eg10/7fffff7ffffffbff7f7afffff8ffcfff3ffffbbfefffff6ffb3ffffdbfcff8",
  "bfdfff3f5ffffffff57ffff2ff6fffffcff9bffff9bfdffeefffff2fefffffffff3fcffaafefffffffeg41",
  "/cg23/cfefffcg23/dg17/dfffff6g21/7g11/df4fffffffffdf7g15/5fffff7f6g11/5fffffffffdf5g11",
  "/4fffdf5ffffffd3f7g15/7f7g15/bg13/7fff7fffffffdfffff5f7ffffff57fdf7fffffffbfdf7f7fff7f",
  "3fdf7dbf7g11/efefefffefbfffffbg23/bg11/efffffff4fffefff4fffffffffdfcfffffffbfcfcfffff5",
  "fffcfefffcfdcfffffdefffdg30/cag16/deg11/ag10/9bfffdeg10/dg18/efffffbffffffbg16/bbg29/e",
  "ffffeffffffeg10/bbffffeefffffffefffffffffbfeg128/9fffffd3f5ffffffffbbfffff7ffffb3ffff5",
  "3f5fffffffff3f5fffff7ff7fffff9ffdfff3f7ffffffff33fdg23/dff9bfdffbffffff3fffdg19/bffff7",
  "3fdf5fffffffffdfffff7ff77ffff37f7fff7f5f533g19/df5fffffdf3fff5bffff5ffffffa6f4fffeffff",
  "affffffff6fffffffff7f4g17/6ffeeg11/6f4g23/cfff6fffffffcff2ff4ffcffffceffeg11/eg20/eg14",
  "/effcffffffffdfdfffdfddfffffdffcfeeffffffffcfffffffdfffffeg19/2fffffefefffff6fff3fffff",
  "3f6g39/7g17/3fffff6fffff3fefffaf6g128/bbg10/bffffff3f7g23/7fffffffff7g11/bf7fff3ffff37",
  "g11/bfffff7fffff3g10/bfffffa3feffd3ffffabfefff7g10/cffcff9g30/bfcfffffffff3fefffffffff",
  "7g16/9bfffffffffccffffccafffceefffefffffffbfffffffffcbg28/cfaffff9g11/eefffffafffefeff",
  "fdfbfffdg11/ddffffddffff5fffffffff7g14/dffdfffffff7fff7ffdffffffff5f5fff5f5g11/5g17/5g",
  "12/cffffc9ffdfff3fff6g12/b7ffffcffcf4fffdfcfffdf7fffeff5fffff0g30/3fff7f7fff7f3fff4fbf",
  "cf5g11/6fffff6fffffeg17/7g29/eg17/6g11/7g11/7g11/7ebfffeg24/63fffeabfffeg12/7fffffa7ff",
  "f6fbfff777fffffffff6fffffff7fff7f7fff7f7g15/effffffcefffcfeg16/cffffd8efdg11/effeeg11/",
  "efcfcfffffffffdg15/efffdfffcfffefffdfffff5g11/4fffeg29/5f7fff6g11/5f5fff5f4g21/cf4ffff",
  "fffffcf4fff4f7efffffb2ffffe3fff5aafffff3g10/6ffff7aafffff3fff7ffffff66ffff27fffdfffffd",
  "fbfffff2ffffeffffffafff5fffff5ffffff6g24/afffffbfeg15/bfdfff3fff7fffffff6fffffffcfff2g",
  "11/6fcfffffffffefcf7f6fffff3fcf7fef4f7"]

/-- Packed bitset 40 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask40 : Nat := sunMask% [
  "fffff7g13/bfffff3f7g15/afffffff7fffffefffefffffff7f7f3g11/afefffffffffbg11/7feffffffff",
  "dfffffbbfffffbffffbg17/7g24/7ffffbffffff7ffff7bffff7g12/3g11/7g15/cg71/efffffffffcfdg1",
  "1/dfffffffffcfcg13/3fffff3fffcg19/3fffffffffcf3g21/df3fffff3g17/3fffdfffffff3fffcfffff",
  "fbfffffbg11/bg17/7fffffbg23/bg11/7fffff3ffff7g29/7fffffffffcfff3fffffbfefffff6ffffffff",
  "fbfcfffbfdfff3f5fffffffff7g13/cfffffffffbfdfffffffff2g11/3fcfffefffffffffeg41/cg23/cg2",
  "9/dg23/6g21/7g11/df4fffffffffdg17/5fffff7g13/5g11/dg11/cg31/7f7g29/7g11/dfffff5f7fffff",
  "fdffdfffffffffbg33/efefffefbfffffbg23/bg11/eg27/cfffffffbfffcg11/effffffcg41/cg17/dg12",
  "/bg10/9ffffdg11/dg18/efffffbg54/eg22/bbg154/dffffff7f5g15/7g11/7f5fffffffff7f5fffff7ff",
  "ffffffdffdfff7f7fffffffff7fdg39/3g29/3fdfdg27/7fff7f5fff7g29/3fffdg13/6f4fffeg13/6g11/",
  "4g17/6g15/7f5g35/cfffff7g135/6fffffefeg15/7f6g57/3g11/3fefffeg244/bffffffbfffff3g11/7g",
  "10/efffffbg30/bg11/3g11/7g35/bfffdg23/dg29/dg25/bg11/bfffdg11/dffffffdffff5g42/dg10/5f",
  "ffff7g11/5g30/dffffdbffdfff7fff7g21/dfdfffdfffffdg14/9g30/3g11/3g27/efffffeg47/eg54/eb",
  "fffeg24/e3fffeaffffeg18/affff6fbg23/7g27/effffffdffffdfeg16/cg23/eeg13/dfefffffffffdg3",
  "7/dg11/dfffeg29/5fffff6g11/5fdfff5g25/cfffffffffcfcfff7ffefffffb3ffffebfff5aafffff3g10",
  "/6fffffaafffff3g10/6effffag12/bg17/afffdg12/6g32/eg15/bfdfff7g11/6fffffffcfff3g11/6fcf",
  "ffffffffeg11/3fefffef7ff"]

/-- Packed bitset 41 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask41 : Nat := sunMask% [
  "fffff7g19/bg17/afffffff7f7fffefffefffffffefff3g13/eg21/7fefffbfeg68/bg12/bg45/eg81/cfd",
  "g11/dfffffffffcfcfffeg15/bfffcg19/3fff7fffffcf3g21/df3fffff3g21/dfffffff3fff4fbg133/df",
  "ffbg13/efffffffffbfdfffbfffff3f5fffffffff7g13/cfffffffffbg23/3fcffeafefffffffeg41/cg53",
  "/dg23/6g35/4g11/7g35/5g11/dg11/4g63/7g57/bg21/eg43/eg39/cg11/eg79/bg10/bbfffdg115/bg15",
  "4/bffffff3f5g27/3f5fffffffff3f5fffff7ff7g12/3f7ffffffffb3fdg26/bbg11/3g29/3fdfdg19/7g1",
  "1/7fdfffbg29/3fffdg13/7f5g17/eg11/5g17/6fffeg13/5g35/cg141/bg95/bfefffag251/bg31/dg33/",
  "bfcfffffffff3feg26/bbfffffffffdg11/dg53/dg37/bfffdg11/dg11/5g35/7g17/dg17/5g39/dffffff",
  "f7g21/df7fffdg63/3fff7fbfff7g89/eg37/bg29/3fffefffffeg77/eg36/eeg16/eeg13/dg11/dg23/dg",
  "13/7g11/4g33/dfffffeg11/dfdfffdg25/cfffffffffcf4fffeffeffffff3ffffebfff5fffffffbg15/7g",
  "11/7ffffff6g10/dfffffffbg21/dg12/eg30/bg17/bfffff7g11/6g11/bg11/6g23/3fffffef7ff"]

/-- Packed bitset 42 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask42 : Nat := sunMask% [
  "eg11/effffffbfffff3fffff7g11/ag16/eeg11/3g11/bg17/efffff7g23/efffffeg65/eg39/eg15/efeg",
  "63/cfdg11/dfffffffffcfcfffdg13/7f3fff4fffffefffffffbfffff3fffffffffef3g21/cf3fffff3g21",
  "/7fffffdf3fffcg135/dfff3fffffbfefffff7fff3fffffbfdfffbfdfff3fdg17/efffffcfffbfffffbfdg",
  "21/3fcfffefffffffffeg41/eg53/dg17/dg41/5g33/7g13/5g11/5g11/cfffff5g25/7f7g15/bg31/7fff",
  "ffffff7fdf7g19/3fdg109/dfffff5g11/dg73/bg15/dg30/eg30/bg29/effffeg18/bg23/bg137/7f5g15",
  "/7g11/7f5fffffffff7f5fffff7g15/7f7fffffffff7fdg23/dg15/3g23/bfffff3fdg17/7g15/7f5fff3g",
  "29/3g17/7f5fffeg13/6g11/5g17/6g15/7f5g27/7fffffffcfffff5ffeffffeg36/eg14/eg11/dfdfffdg",
  "11/cfeg17/dfffffeg19/3g17/7fffffbg65/6fffff3fffffef7g129/bg17/3f7g23/7g21/bf7fff3fffff",
  "7g17/7fffff3g17/bfffff3g11/7g47/bg11/3g46/eafffceefffefffffffbfffffffffdg29/cg29/efeff",
  "fdfbg27/5g89/5g21/dfff3fff7g13/7fffffffdf7fffdfffffdg51/7fff7f3fffffffdf7g11/7g11/eg17",
  "/7g83/7fbg29/3fffffffffeg41/6g13/7fff7g17/effffffeefffefeg37/effeeg13/cg11/dg23/eg59/d",
  "g17/dfdfff5g25/dfffffffffcfcffffffeffffff3ffffeffff5eeg29/3g10/eeffffeg12/bfffffag15/5",
  "fffffdg39/eg15/bfffff3g11/efffffffefffbg11/6feg13/7f6fffff3fefffef7f7"]

/-- Packed bitset 43 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask43 : Nat := sunMask% [
  "eg11/eg12/bfffff7g11/afffff7g10/eeg11/3g16/eeg11/efffff7fffffbg129/eg81/cfdg21/cfcfffc",
  "g13/7fbfffcg19/3fffffffffcf3g21/df3fffff3g21/7fffffdf3fff4fbg133/dfffbg17/bfffffbfdfff",
  "bfdfff3fdg14/effefffffcfffffffffbffffeefffffffefffffffff3fcfffafefffffffeg41/cg25/eg45",
  "/dg41/5g11/7g35/5g23/4fffffdfffffffbf7g33/bg65/7fff7fff7g109/5g11/dg43/bg29/bg11/bfffd",
  "g61/bg41/eg11/bg23/bfeg135/7f5g27/7f5fffffffff7f5fffff7g15/7f7fffffffff7fdg23/dg15/3g2",
  "3/bfffff3fffdg31/7fffffbg27/df3fffdfffffdfffffff7f5g29/5g17/6fffeg11/6f4g23/cfff6fffff",
  "ffcfffff4g135/bg13/efffbfffffbg71/bfefffafeg249/3fffffbg59/bg11/3g29/bg16/effffcg53/cg",
  "18/eg10/eg11/dg23/5g35/7fff7g17/5g31/dg21/dfffffff7g21/df7fffdfffffdf7g47/7f7fff7f3fff",
  "ffbfdf7g11/7g29/7g85/bg29/3fffffffffeg31/7g23/7fff7f7g15/effffffeefffeg39/effeg12/efdg",
  "11/dg23/cfffeg21/6g33/dg17/dfdfffdg23/ef6fffffffffcfcfffcffeffffff3ffffeffff5g23/7g11/",
  "7ffffffeeffffeffffdg13/2g15/7fffff5g37/bg17/bfffff3g11/eg11/ag11/6g15/7f7fffff3fff7fff",
  "7f7"]

/-- Packed bitset 44 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask44 : Nat := sunMask% [
  "8f89cafecdcfcccfccfffffff88fea8a8fccf889cfbaabeabbfffbababfa8889c88e8fc8c889f98f89c8cf",
  "8fc88889c988c9dd8a89ca8889ca888fcc8fffcaffffff8bffc8a2ffe2ffff6082ff4084ff4faafffaa3ff",
  "efaafff280ff408affc8c0ff618fff40afff4a81fff183ff4288ffcac4ff4e80ff428fc9cag12/a263e2f8",
  "8feaffffffa1094faaabeag12/9119718affc8c00161ff01f08f0948ffffff80014a80094680055a919f51",
  "efcfcfe6ff44fccfecf66fe6f4ff64e44ff6e44f4fffffffe7ffe6e76fffffffffeecffcf77ff7ef6f66ef",
  "5f4ce44f45e66f66ef4f46ef4f4ef66f67afabeeefe766bfffffaf33f6ffaf66af2f66ffffffafabeeaff7",
  "e6ffffffaff376bfbfffef2367ef6766bf337g13/ef236faf23ffaf2f66ff89caffcfdcdf8fc8ff23e2fff",
  "fffdf0f40ff094ffffbeaffffeaff23f2df0142df89e8df0171df0140df01f8df0141df4544df014fdf89c",
  "fdfcfc8bfb9dbeecdcda88fc8aabfeaf8cfe8ecffcca889ffbaabeeabffeaaaaffaaaebeaaaabeaffffffa",
  "f89c8efcdfca889c9acc9c8a8f9dbb889caa98fc8ff8dfec6455c888ffca233eff0cf768f8fcc8f014fbaa",
  "befe7f7e6a22bf6800344fa8dccc013658f01448f014c882145e545f4805146a2236e810f448f8fface454",
  "4b88fc8ef67e6f08ff0g12/ababfeb3f7efa363f280f3f4cefdccf4017f8f11448f01f8900341e66766c00",
  "14290056fa00f6f8f9fcbceffcd888fc9a22fe3f08f61840f41800f4faaafebb7ffefa22ff3890f418f8fc",
  "bc00f6fcf0f498fcfc9800f41f00f45af2f63c04f4b880ff18f89eac6457488afe8aaebeaf08f708fff618",
  "0097fbeabeab3f7e2a223f28001708a89e8c00161af236f8f817891317180f570800166c4456ea32f66af8",
  "9cac64d4488ffd8a62be6f08ff0889fc8ffffffeeefeeffffffe76ff6aafb62cecdcdc889e9affb628f096",
  "9c65dfd80f940803942ffffff840f54cfa9dec6e744c8afccf333f7f0af64d13f55cf294ffabbeee3f7f6f",
  "ffffff2236ecaa9fcc22365cf3144cf254ee22367ef2144c42f46c0214ec0afcc8ff9cfcf4545fccff8af6",
  "3e2ffffff8f5f418441ffaeebeaa7f7e2a663f2ffffff8ec9fff641718fc14f8f41cc844bc184f143c4454",
  "68c416f8f4f408f8fcac64fc4cccfcca22fe3f4cf64800ff0af1f6faabfeae7ffe6a22ff2850f408f8fc9c",
  "0ff618f0f428f2ff8f00f63824f40810f42911f5b9f0fc09f99fbd7d575999ff9fffffff5df75ffffff919",
  "57fbbbbfbf3f7f3b7b3f39191739bf9f9d19173df91f1ffffff93937991937191d373d1f97bffffff8f9fc",
  "ac64ff5ffffffa32fe2f18f60800f40801f4fafafebb3ffefa32ff3f80f408a8fc8c0ff618fffc8ff0f488",
  "00f49f30f40800f4a888fca8fffc08ffdcac6f5c4aaffc8a2f7f2f2ff6283ff40a6f14faafbfab7f7f3a3f",
  "3f292f1408af9cfc2f1699ff1f1ffffff8af9c9c6f74482ff5682f54a8fff40ff8fcfffcfccffefeeffafe",
  "aff8fe8ff8fc8ff9fcfffbffbfffffaffeffaff8fc8ff8fc8ffcfedff8fcaff9fd9ffafdbffffeeff9fdaf",
  "f8fcaff8fc9ffffffcf4f44ffffffe22fe2f09f64c44fc4a22f6faaafeaa3ffe2a22ff2800ff08a9fc8d11",
  "f7f8f2f409f9f59840f41800f408f0f42800f4a804f408f89caffffff99bffdfffffff88f60800fcfc8094",
  "fbbfbfbg12/800140cecdccc44565ffffff8f814ff13151ffffff820142f0014a800f42fffffff6c745888",
  "fc8a223f2f19f71808f40a0174fababeba3f7e2a22bff9003c0faabc8cccffdaf03408fff4880034180834",
  "0911377fffffff40f4f8f9fcaf64f448b8fefa2aff2fa8fe8820f408f0fffaaafeaffffffa2ffff931f5f8",
  "e8fc8e22f638f0f40ff1f59f20ff18fff40c2ff46822fca824f40ffffffeee766aaafefee67efffff73aa2",
  "f66ea636faabbefabf7e2af23f2aefbe2aaabfaea2363ff2362af23eaaa2363ffffffaaf362ab236aaa6f6",
  "2g120/8f89fec6c5c4898g11/8f64f00f44e22b6ffaabefa7f7e6ffffff8001cf8a8bcfc001658f89cc8f0",
  "14c801147800144aa2366e4554e801f44afabefcfcdffff8fe8afefeaffffe89f9fff8f8fefafabeaafffe",
  "aaffbfb8f8de8cfcdefcf99e98f89e89f89f88f8ff98f9fe8afabeaafabefffffffffcdfecefded888ff8e",
  "667eef99f79cccfec80036fbbfbfba3f7faa223fa8001688e89e8c001699f2f68cf456d8889e9815168820",
  "17a80016a840f68ff99cace4544ffffffaa2be2f98f62f80f4f88014faaabfaabf7e6aaf7ffc80f40fa99c",
  "8f901ffaf0140af0148ea23638f0348ff89ca8801fe880f609f99fbd7dff5d9bff9f7f7f7f19ff1919ff9f",
  "fffffbbbbfbb3f7f3b3b3fb9191f19bf9f9d9f1f39f91f1ffffffb3f3f39191f191d1f39191fbb7bff3"]

/-- Packed bitset 45 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask45 : Nat := sunMask% [
  "8f89cafecdcfcccfccfffffff88fe8888fc8f889cfaaabeabbfffbaaabfa8889c88a89c8c889e98f89c88f",
  "8fc88889c98889c88889ca8889ca888fc88fffcaffffff88ffc8a2ffe2ffff6080ff4080ff4faaffeaa3ff",
  "efa2fff280ff408affc8c0ff618fff408fff4880fff180ff4088ffcac4ff4e80ff408f89cag12/a223e2f8",
  "8fe8ffffff80014faaabeag12/9111518affc8c00161ff01f08f0148ffffff80014080014280014a911f51",
  "efcfcfe6ff44eccfcce66fe6f4ff64e44ff4e44f4fffffffe7ffe6e66fffffffffeecfccf77ff7ef6f66ef",
  "4f4ce44f45e66f66ef4f46ef4f4ee66f66afabeeef6766bfbfffaf23f6ffaf66af2f66ffffffafabeeaff7",
  "e6ffffffaff366bfbbffef2367ef6766bf337g13/af236faf23feaf2f66df89cadfcdccdf8fc8ff23e2fff",
  "fffdf0f40df014ffffbeaffffeaff23f2df0140df89c8df0161df0140df01f8df0141df4544df014fdf89c",
  "fdf8fc8bf99dbeecdcca88fc8aaabeaf88fe8ecffcca889ffaaabeaabffeaaaabfaaaabeaaaabeaffffffa",
  "f89c8efcdfca889c9a889c8a8f9caa889caa88fc8ff89fec64544888ffca223eff08f648f8fcc8f014faaa",
  "beee7f7e6a223f6800144fa89ccc001658f01448f014c800145c445f4800146a2236e800f448f8ffac6454",
  "4888fc8ef67e6f08ff0g12/aaabfaa3f7efa223f280f1f0cefdccf0016f8f01408f01f8800141e66766800",
  "14280014f800f4f8f8fcbceffcd888fc9a22fe3f08f61800f41800f4faaafeba3ffefa22ff3800f418f8fc",
  "9c00f6f8f0f418f8fc9800f41f00f41af2f63800f4b800ff18f89eac64564888fe8aaabeaf08f608fff608",
  "0016faaabeaa3f7e2a223f28001608a89e8c00161af236f8f016891117180f160800162c4456ea22f628f8",
  "9cac64d4488ffc8a22be2f08ff0888fc8ffffffeeefeeffffffe66ff6a2fb62cecdccc889e9affb628f094",
  "8c44df580f940800942ffffff800f40cfa9cec66544c8afccf333f7f0af64d13f55cf214feaabeee3f7f6f",
  "fffffe22366caa9fcc02165cf2144cf214ce22367cf2144c02f46c0214ec02f448ff9cfcf4544fccff8af6",
  "3e2ffffff8f4f408441ffaeebeaa7f7e2a663f2ffffff8ec9fff441618f414f8f414884414184f140c4454",
  "684414f8f4f408f8fcac64f44cccfcca22fe2f4cf64800ff08f0f4faaafeae7ffe6a22ff2800f408f8fc8c",
  "0ff618f0f408f0ff8f00f41800f40800f42911f5b8f0f409f99fbd7d575999ff9fffffff5df75ffffff919",
  "17fbbbbfbb3f7f3b3b3f39191719bf9f9d191719f91f1ffffff91917191917191917391f17bffffff8f8fc",
  "ac64ff4ffffffa22fe2f08f60800f40800f4fafafeaa3ffefa22ff2f00f408a8fc8c0ff618fffc8ff0f488",
  "00f41f00f40800f42888fca8fff408ff9cac6f5448affc8a2f3f2f2ff6082ff4082f14faafbfab3f7f3a2f",
  "3f282f1408af9cfc2f1619ff1f1ffffff8af9c9c6f54482ff4282f14a8fff40ff8fcfffcfccffefeeffafe",
  "aff8fe8ff8fc8ff8fcfffbffbffffeaffaffaff8fc8ff8fc8ffcfedff8fc8ff9fd9ff8fc9ffefeeff8fcaf",
  "f8fcaff8fc8ffffffcf4f44ffffffa22fe2f08f60c44f44a22f6faaafeaa3ffe2a22ff2800ff08a8fc8d11",
  "f7f8f0f409f1f59800f41800f408f0f42800f4a800f408f89caffffff999fd9fffffff08f60800f4f80014",
  "fbbbbfbg12/800140cecdccc44565ffffff8f014ff11151ffffff800142f0014a800f40fffffff64744888",
  "fc8a223f2f19f71800f4080034faaabeaa3f7e2a223ff800340fa8bc8cccffd8f03408fff4880034180034",
  "0911353fffffff00f4f8f8fcaf64f448a8fcfa22ff2fa8fe8820f408f0fffaaafeaffffffa2ffff931f5f8",
  "a8fc8e22f638f0f409f1f59f20ff18fff4082ff42820f4a820f40ffffffee6766aaafefee67effbbf73aa2",
  "f62aa236faaabefabf7e2af23f2aaf362aaabeaea2363ff2362af236aaa2363ffffffaaf362aa236aaa2f6",
  "2g120/8f89fec64544888g11/8f64f00f44a2236ffaabefa3f7e6ffffff80014f8a89cfc001658f89cc8f0",
  "14c800145800144a22366c4454e800f44afabefcfcdefff8fe8afabeaffffe89f9fff8f8fefafabeaafffe",
  "aaffbfa8f89e8cfcdefcf89e98f89e88f89e88f8fe98f8fe8afabeaafabefffffffffcdeecefdec888fe8e",
  "667eef19f79cccfec80016fbbbbfba3f7eaa223fa8001688a89e8c001698f0f68cf456c8889e9800168800",
  "16a80016a800f68ff89cace4544ffffffaa23e2f88f60f80f4f88014faaabeaabf7e2aaf3ff880f40fa89c",
  "8f801ff8f01408f0148aa23638f0140ff89ca8801fa880f409f99fbd7dff5999ff9f7f7f7f19ff1919ff1f",
  "fffffbbbbfbb3f7f3b3b3f39191f19bf9f9d1f1f19f91f1ffffffb3b3f39191f19191f39191fbb3bff3"]

/-- Packed bitset 46 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask46 : Nat := sunMask% [
  "g120/cg11/cfffffag11/cbg10/abffffabg10/8bffffafffffdfffffag11/afffffefffffabffffcg11/c",
  "fddg14/eg17/efddg26/cfffffcfd7fffffdg14/cddfffeg31/dg59/7fffff7fffff7fffff5g23/7fffbfb",
  "g17/3fffffbfffff3g33/bg13/77ffff77g20/bff7ffff7fffff9g11/dg17/bg29/9fffff9fffff1fffff5",
  "g11/5fffffdg17/dg126/dffeff7ffedffffabfbfffbffffcffffffff3fffffbffeffffffbfbffcdf7ffff",
  "fdffcff3ffaffbfffffbff8fffffefffffabfbffeff3ffefffffafbfffeg18/bbg15/abbbfffffffffb7ff",
  "fabf3g10/33ffeff3ffff3fffffbfffeffffffbg10/ef7fffdfdfffcfffffefdfffef3fffffffffcf1ffff",
  "fdfffefbg11/3fffcfffffcfdfffcf1fffefffffffdfffef7fffffdfffefffffcfffffcfdg12/7ffffffff",
  "fbfbfffbbg17/bbfffbffffff7fffffbbffffbbffffbbg10/b3ffff3g10/bfbfffff7ffff7g129/dff7ffe",
  "g12/bffffdb3fffcfbffffffbffebg11/bb3ffcfb9ffdf73ffff7fffff35ffef3fffffffffefffffdff1ff",
  "cg14/5g20/bfffff8ff1ffafffffaffffffff3ffffffff9ff9fffff3ffaff1fffff1ff8fffff8dfbffefff",
  "ff8ff1g128/dfddffdff5g28/d5g17/7ffdff5ffdfffffdfd7ffffddffffffffdfdfffdddfffffffffdffd",
  "g10/9g15/af3fffffbfff9f1fff9f9fffffffffbg12/dffff9f9fffdg17/8f1fffffbfffffffff8fffffcg",
  "11/efffffefffffeffffffbffffbbg10/abfbffbffffffbfffffbfbffaffbffeffbg20/efffffbbffffbg1",
  "3/9g23/bg11/9fffffbg17/dfffff9g23/bg33/eg11/ef3fffffbfffffffffefbfffefbg11/3fffffffffe",
  "fbfffdfffffeg11/cf1fffef9fffefffffdfffffdf5fffffddffffffffddg16/df5fffdfddg20/dfd5ffdf",
  "ddffdfd7g10/ddffff7g18/5g17/7ffcddffffb3ffffbbg11/97fffffffffbfffffb3ffff993ffffbbffcf",
  "dfffef53ffffffffcf9g27/dg18/bg10/cbffffcfffffebg34/eg17/cfffffefffffcfffffcg36/b3g10/b",
  "fffffbffffff3g11/bfffff7fffff7fffffbfffff3g10/bg12/7g123/cffdffeff7g26/eg11/eg12/dfdff",
  "dfffffcg14/7ffcfffffcdffffefffffeff5ffcfffffaffbffcg11/eg23/affbffaffffffffbff8fdfffff",
  "ffffcfdbg10/d9ff8fffff9fdffffffbffag24/ddg17/dfffff93fffffffffbfffffb33fffbf3ffffdffff",
  "f33ffff7fffff5dg15/bfbfffff5ffff5fffffd9fffff5ffffffffaf7ffffbffffff5fff8ff1ffffffffab",
  "fffffbffffc9dg15/aff1ffff51ffff7fff8ffffffffbffdff5fffd5fffffddffdfffffddg12/bfff9b9ff",
  "fffffffbfbg10/bffff999fffbff9ffdff3ffbfdg27/9ff1ffffffff"]

/-- Packed bitset 47 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask47 : Nat := sunMask% [
  "g120/eg11/dfffffag11/cg11/abffffbbg10/dg11/dfffffeg11/bg11/bbffffcg11/eg17/eg17/eg35/d",
  "fd7fffffdg118/7g11/5g47/3fffffbg81/bg73/dg11/1fffff5g17/dg147/eff7ffffffffeffffffbffff",
  "cffffffff7fffffbfffffffffbfbffdff7fffffdffcff3ffeffffffffbffffffffefffffbbfffffff3g52/",
  "bbg28/33fffff3g10/bg33/cfffffefffffff3fffffffffcf1fffffdfffffbg11/3fffcg11/cf1fffeffff",
  "fffdfffff7g15/cfffffcg30/bbg17/bbfffbffffff7g12/bffffbg12/3ffff3g10/bfffffff7g134/dfff",
  "ffeg19/7fffcg35/df7fffff7g11/7g15/dfffffcg14/5g26/dff5ffffffffbffffffff3g11/9fffff3ffb",
  "ff1fffff9ff9g17/9ff1g134/dff5g28/d5g20/dff5g10/d7g20/dfdfffffffffdffdg26/af3g27/bg49/b",
  "fffffffffag23/efffffeg23/afffffbg26/bg20/efffffbfffffbg37/bg11/dfffffbg17/dg63/eg13/bg",
  "15/efffffeg49/9fffff9g53/5fffffddg22/dffffffdffffdg17/7g18/5g17/7g10/bffffbbg12/7fffff",
  "ffffbg12/d7fffffbffcfffffefd3ffffffffdf9g57/cfffffcfffffebg34/eg17/cg11/cg42/bbg10/bff",
  "fffbffffff3g17/7g11/bg16/bg256/effbg38/affbffbffffffffbffcg11/cfdbg10/d9ff9fffff9fdfff",
  "ffffffag43/dfffffd7g16/77fffff7g10/3bg10/dg24/7g17/dg22/5fffcff7g22/dg18/7ffffd5ffff7f",
  "ffcg11/dff5g34/bfffbbbfffffffffbfbg24/bfffff3ffbg29/bff7ffffffff"]

/-- Packed bitset 48 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask48 : Nat := sunMask% [
  "g120/cg11/dfffffag12/bg16/bbg10/dbg10/dfffffeg11/bfffffefffffbbffffcg11/dffdg14/eg19/d",
  "dg32/cff7g20/dfdg95/7fffff7fffff7fffff5g47/bfffffbg53/7fffff7g95/9g11/3fffff5g17/dg144",
  "/dfffff7fffffffffbfffffbffffdffffffff7fffffbfffffffffbfbffdffffffffdffdff3g26/bbfbffff",
  "f3g52/bbg28/33fffff7ffff7g39/cfffffefffffefbfffffffffcf1fffffdfffffbg11/3fffcg11/ef3ff",
  "fefffffffdg21/cfffffcg24/bfffffbbg22/bg12/bbfffffbffffbg12/3ffff7g10/bfbfffff7g134/dff",
  "fffeg23/dg32/dffdg14/5g20/dff5ffcg14/5g20/bfffffdff5ffffffffbffffffff3g11/9fffff3fffff",
  "5fffff1ff9g17/9ff1g128/dffdffdff5g29/5g20/dffdg11/7fffffdg26/dffdg26/bfbg15/dfdfffffff",
  "ffbg23/dg25/bfffffffff8g23/efffffeffffffbffffbbg10/bbffffbffffffbg16/eg23/efffffbbffff",
  "bg37/bg17/bg81/eg11/eg23/eg29/dg17/dfdfffff9fffffffffdg43/5fffffdg23/dg23/dfffff7g36/7",
  "ffcfffffffbffffbbg12/7fffffffffbfffffb7ffffb9bfffffbffcfffffef57ffffffffdfdg27/dg29/cg",
  "11/ebg34/eg17/cg11/cfffffeg36/b3g10/bfffffbffffff3g29/bfffff7g10/bg136/dffdg59/dffffff",
  "ffcg17/dfffffdg14/dffcffffffffbg14/eg23/affbffbffffffffbffcfdfffffffffcffbg10/d9ff9fff",
  "ffdfdffffffbffag50/7g23/bg10/3bg10/7dg17/bfffff5g11/dfffff5ffffffffaffffffbffffff7fffd",
  "ff7ffffffffbbfffffbffffcbg19/5ffff71ffff7fffcg11/dff5g34/bfffbbbfffffffffbg18/bbffffff",
  "bfffffbffbg29/bff3ffffffff"]

/-- Packed bitset 49 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask49 : Nat := sunMask% [
  "g120/cg11/cg35/bbg10/cg11/dfffffag11/ag11/abg16/eg199/7g11/5g29/bg17/3g90/7g70/dfffff9",
  "fffff3fffff5g11/7fffffdg144/dfffff7g11/bfffbg13/7g15/bfbfffff7fffffdg33/bfbfffff3fffff",
  "fffefbfffeg53/eg13/3fffeg17/eg29/cfffffefdfffff3g11/1g23/3fffcfffffffdfffff1fffeg19/df",
  "ffefffffcfffffcg26/bfffbbg22/bg19/bffffbg12/3ffff3g10/bfbfffff7g134/dfffffeg23/dg35/dg",
  "35/dfffffcg14/5g26/dff5ffffffffbffffffff3g11/9ffffffffbff9fffff9ff9fffffddfbffffffff9f",
  "f1g131/dfffff5g29/5g32/dfffffffddffffffffdfdffffddfffffffffdffdg10/9g17/bfffffbfffff9f",
  "ffdg11/bg19/9fffdg17/8f9fffffbfffffffff8fffffdg11/eg41/bg47/efffffbfffffbg13/9g23/bg41",
  "/bg57/eg19/bg41/bg21/efbfffeg35/dg19/5fffdffdg22/ddffffddffdfdg11/ddffff7g18/dg17/7fff",
  "ddfffffbffffbbg12/7fffffffffbfffffbbffffdd7ffffbg11/d3g10/9g63/dg41/eg17/cfffffefffffc",
  "g42/bbg16/bffffff3g17/7fffff7fffffbg16/bg136/cffdg57/dfdffffffffcg14/7ffcfffffcdg13/5f",
  "fcfffffeffbffcg41/bffffffffbffcg25/d9ff8fffffdfdffffffbffag43/dffffff7fffffffffbg18/df",
  "ffff3fffff7fffffdg24/7g17/dg22/7fffdff5g38/eff7fffff5ffff7fffcg11/dff5g10/ddffdfffffdd",
  "g12/bffffb9g36/9ffdfffffbfdg27/bff7ffffffff"]

/-- Packed bitset 50 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask50 : Nat := sunMask% [
  "g120/cg11/cg35/eg11/cfffffefffffdfffffeg11/efffffefffffeg19/ddg62/efffffcg29/eg91/7fff",
  "ff7fffff7fffff5g23/7fffffbg17/bg11/3g78/7ffff7fffff9g29/bg29/9fffffbfffff3fffff5g11/7f",
  "ffffdg17/dg126/dfffff7fffffffffbfffffbg13/7g15/bfbg11/dg33/bfbfffff3g14/eg18/bg34/ebg1",
  "2/3fffefffffff7fffffffffeg23/dfdfffcfffffefdfffffbfffffffffcf1g23/3fffcfffffcfdfffff1f",
  "ffeg19/dfffefffffcfffffcg24/bfffffbbg22/bg12/bbfffffbffffbg12/3ffff3g10/bfbfffff7g134/",
  "dfffffeg12/bg10/dg12/bg11/bfbffcff9ffdg14/dg14/efffffdff1ffcg14/5g26/dff5g17/7ffffffff",
  "dffdg17/dffdfffffdg11/dff5g131/dfffff5g28/d5g17/7ffffffffdfffffdfffffffdfffffffffdfdff",
  "fffdfffffffffdffdg10/9g17/bfffffffffdf9fffdfdg29/bfffdg17/df1fffffbfffffffffcfffffcg11",
  "/efffffeg12/bfffffbg23/bg10/effbg26/effffffbg18/9g23/bg41/bg57/eg61/bfffdfffffeg11/cfb",
  "fffefbfffffffffdg23/dg17/df5fffdfddg22/ddffdfddffdfdg11/ddffff7g18/dg17/7ffffdffffbbff",
  "ffbbg12/7fffffffffbfffffb3ffffb9bffffbfffffdfffff5g11/9g57/cg47/eg17/cfffffefffffcffff",
  "fcg36/bbg16/bffffff3g11/bg11/7fffffbfffff7g10/bg12/7g123/dffdffeff7g38/eg14/dffdfffffc",
  "g14/7ffcfffffcg14/5ffcfffffefffffcg50/bffcg11/dfdg11/d9ffcfffffdfdffffffbffeg50/7g34/3",
  "g11/7dg23/5g11/dfffff5g22/7fffdff5ffffffffeg11/dg17/efffffff71ffff7fffcffffffffbffdff5",
  "ffff7g34/bbg22/bfffffbbffffffbg41/3ffffffff"]

/-- Packed bitset 51 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask51 : Nat := sunMask% [
  "ff8dcbfefddg14/eaffffe8fefffdfdfffafefffffffffaffbfebdcbffaffffeaffbffffffff9fcbffffff",
  "fefddffeeffbffddefff8fdf9fffcaffffffdfffcebfffefffff6affff629fff5fffffffbfffeffffffadf",
  "ffcafffffadffff7ffff62bfff4f9ffffbffff46bfffeadfffeeffffffdfcdeg13/eef7e6g13/7dd7ffeff",
  "eeg12/dg11/cee7f7fffffeffdd7ffffffff6c5eee6ef76d7c5fef7df77efcfdff6ff56ffcffefffffff6f",
  "ffee64ff6f7ff7ffffffff7fffff76fffffffffefeffef7fff7ef6ff6ef5f5eef5ff7f66f76ffffffefcff",
  "ef66fffafaffeeff766bfffffbfb7f7ffaf6eef3f66ffffffafafeefff7eeg12/bfffffeffff7ef67f6ff7",
  "77g15/677fbf77ffef2f6fff8ffaffffffffbfeaffa7e2ffffffff0ff6g11/bffffffff27faffadefffaff",
  "affa7fbff0762ff55faff376bff4566ff676fffcdefffcfeaffbddbfffffffa9fcefabffafacfffffffeef",
  "b9dfffeffeefbffeafefffffeefeaffaffaffffffff8dcaffffffff9dfbffcdeeg13/b8fdaffcdfefff7ff",
  "9acffeb2f7eff2cffedfcfeebff7ffbaefeff7f7eefaeffedaefeeffcdfef2f7f7bfefeebf77fedffdfff7",
  "67f7faffeef367eed74fe6ffffffcef546feefceefe7eff2effbg12/abaffef7ffeg20/6a7ffef75468f3f",
  "fe9fafcbfe6766g12/efaf6fcf9fcbceffcfca9febe2bfe3f2ff6bcf1ff3f7df5ffffffff7ffeff33ff3cb",
  "fffbcf9fdbeabfffefffebcffffbfffffff39f47ef7f67cbdffbea1ffbffffeff6f7f6fabffafaffebfabf",
  "7effffebffff7ffebfeafbf7eafefffefebffbffbffafabffbffffffffb77aff3773f6f776faffeef777ef",
  "ff3f6g121/effdfedfffffeaffeefffffff2ff6fffffffdffd7ffaffeeebg11/bffffcffdffcff7f7fff56",
  "7fff56eeff767fff56ee6ff66d3f5ffc2fffebfffffcff5e7ffffffafefe2ffffffbf7f7397d5ffaeefefa",
  "7f7eff667ffffffff8fcdfff6e7ffffefffff55ee8f5fe3f7f56fe76f668f45efcf5f62g120/dffdffd7f5",
  "f7g13/7g11/7d5g11/7fff7f7f7dffdffdffdfff7f7f7ffd5f7ffffffdfd7ffffd7f7f7fff7dffdfffffff",
  "fbf9fdbc6fff7ffffffa7afe2f7ff7b8e8fea979fffffefefb7ffeff77ffffeafceafaffac6fff3fffffff",
  "f1f4f9f1f5bf70f46ffffff8fcfeag11/aeefffeaeffeaa2f7f2faff6aa3ff6fffffffaaffffb7fffff3f7",
  "f7g12/eff7fbbff7ffffffffafffebf6ff66a2fff6a3ffeaffffeaff9fcfffffceffefeefffffbff8feaff",
  "8feaffffffffbffbfffffaffefffffefeeff9fdbffefffff8fcaffffffffbfdbffffeefffffaffcfeaffcf",
  "cfffffffefffc6ffffffefffe2ffdfeeffffffbfbfffffffffafffeaff3ff2ffbffbbfbffbdfbfffef2fc2",
  "9fdfdbaf8ff3ff1fc6ef6fe68f4feaffffffafafefffffff9bg11/ecf6ec20fefdb9f5fbbfffbg14/afdec",
  "fdfdfceg12/9f4fff3f5bffffffa2effbf34fffdb1f5bfffffff6f7478a8feea2f7f6ffffff828f62fff75",
  "fffffffb3f7eff22ffffaafcaffafdacfefffaf07f38fff6a8f0743fffffff77777fffffff71f5fdf9ffbf",
  "6ff66cbffefe6aff2fa8feac65f66ff9fffeag11/6g22/ef0f66ff5f7fff0ff3ffff66efff66c36fefc64f",
  "66ffffffefff6faag15/baa3fe6fbffffbbbfffabffeaff3ffbefffeaafbffaeafff7ff6f62afbfefef7fe",
  "7ffffffaaff62fbfffbfa6ff2g120/9f9dffcefdcg21/0feff3bf7ffaafefag11/daadcf8f8fdfcaag15/9",
  "f1567f645f7baf767e7f5efcf5f47efeg11/effeefeffffffffeffffffdg11/eg11/cfeffecfedffcfffff",
  "efddffffddfecfcg11/efffefeg11/edfefffdefffbffbffe7efffbffbffefefffb7fffffffbfff7faff67",
  "faffadfaffadfbffa7fbffafeaff75efffadebff75fffff7faff65eaffafeafffdcffef54fffffffaaafef",
  "fbbffffa2f6f9ff55faaafffabffeffff7ffcabfcfffbddfffffffaf254faf354fff276ffff74fffefefdf",
  "f5ffea2g10/7fff7fbfffbf7f7f7fbfffbbfbffbffffffbbbffbbffffbf3b7fbfbbffbbffffffbfffbbff7",
  "f3g11/bfff7f7b3f7f3b3f7fff7fff3"]

/-- Packed bitset 52 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask52 : Nat := sunMask% [
  "ff8dcbfefddg14/e8ffffe8fefffdfdffeafefffffffffaffbfebdcbffaffbfeaffbffffffff9fcbffffff",
  "fefddffeeffbffddefff8fdf9fffcaffffffdfffcebfffefffff6affff629fff5fffffffbfffeffffffadf",
  "ffcafffffadffff3bfff62bfff4f9ffffbffff46bfffeadfffeeffffffcfcdeg13/e6f7e6g13/7dd7ffeff",
  "eeg12/dg11/c6e7f7fffff6dfdd7ffffffff6c56ee6ef76c7c5fed7df77efcfdfe6ff56ffcffefffffff6f",
  "ffee64ff6f7ff7ffffffff7fffff76fffffffffefeffef7fff7ef6ff6ef5f5eef5ff7f66f76ffffffef4ff",
  "ef66f7fafaffeeff766bfffffbfb7f7ffaf6eaf3f66ffffffafafeefff7eeg12/bfbfffeff7f7ef67f6bf3",
  "77g15/677fbf77ffef2f6fff8dfaffffffffbfeaffa7e2ffffffff0ff2g11/bffffffff27f2ffadefffaff",
  "affa7f3ff0562ff15faff3763ff4566ff676fffcdefffcfeaffbddbfffffffa9fcafabffafacffffeffeef",
  "b9dfffeffeefbffeafefffffaefeaffaffaffffffff8dcaffffffff9dfbffcdceg13/b8fdaffcdfefff7ff",
  "9acffeb2f7eff2cffe9fcfeebff7ffbaefeff7f7eefaeffedaefeeffcdfef2f7f7bfefeebf77fe9ffdfff7",
  "67f7baffeeb367eed34fe6ffffffcef546feefceefe7eff2affbg12/abaffef7ffeg20/6a7ffef75468f3f",
  "fa9fafcbf66766g12/ef2f6fcf9fcbceffcfca9fcbe2bfe3f2ff6bcf1ff3f39f5ffffffff7ffeff23ff3cb",
  "fffbcf9fdbc2bfffefffcbcffffbfffffff21f47ef7f63cbdffbca1ff3ffffeff6f7f6fabffafaffebf2bf",
  "7affffebffff7ffebfeaf3f7eafefffefabffbffbffafabffbffffffffb77aff3773f2f776faffeef777ef",
  "ff3f6g121/cffdfedfffffcaffeefffffff2ff6fffffffdffd7ffaffeeebg11/bffffcffdffcff7f7fff56",
  "7fff56eeff767fff566e6ff66d3f5ffc2fffe9ffdffcff567ffffffafefe2ffffffbf7f7397d5ffaeefefa",
  "7f7eff667ffffffff8fcdfff6e7ffffefffff55ee8f5fe3f7f56fe767668f45efcf5f62g120/dffdffd7f5",
  "f7g13/7dg10/7d5g11/7fff7f7f7dffdffdffdffd7f7f7ffd5f7ffffffdfd7fff7d7f7f7f7f7d7fdffffff",
  "ff9f9fdbc6fff7ffffffa7afe2f7ff7b8e8fea979fffffafefb7ffeff77ff7feafcaafaffac6fff3ffffff",
  "ff1f4f9f1f5bf70f46ffffff8fcfeaffffffaffffaeefffeaaffeaa2f7f2f2ff6aa3ff6fffffffaaffffb7",
  "fffff3f7f3ffffffbfffffeff7fbbff7ffffffffafffebf6ff66a2fff6a3ffeaffffeaff9fcfffffceffef",
  "eefffffbff8feaff8feaffffdfffbffbfffffaffefffffefceff9fdbffefffff8fcaffffffffbfdbffffee",
  "fffffaffcfeaffcfcfffffffcfffc6ffffffefffe2ffdfeeffffffbfbfffffffffafffeaff3ff2dfbffbbf",
  "bffbdfbfffaf2fc29f9fdb8f0ff3ff1fc6ef6fe68f4feaffffffafafefffffff9bg11/ecf6e820fefdb9f5",
  "fbbfffbg14/afdacfdfdfc6g12/9f4fff3f5bffffffa26ffbf34fffd31f5bfffffff6f7478a8fcaa2f7f2f",
  "fffff828f62f3f75fffffffa3f7eff22ffffaafcaffafdaceefffaf07f38fff4a8f0743fffffff77777fff",
  "ffff71f5fdf9ffbf6ff66cbffefe2aff2fa8feac65f66df9fffeag11/6g22/ef0f62ff5f7fff0ff3ffff66",
  "efff66c36fefc64f66ffffffefff6faag14/7baa3f66fbff7fbbbfffabffeaff3ff3efffeaafbffaeafff3",
  "ff2f62afbfefef7f67ffffffaaff62bbfffbfa6ff2g120/9f9dffcefdcg21/0f67f3bf7ffaafefa7f7ffff",
  "ffffcaadcf8f8fdfcaag15/8f1547f645f7aaf767e7f5efcf5f47efeg11/cffeefeffffffffeffffffdg11",
  "/eg11/cfeffecfcdffcfffffefddffdfddfecfcg11/efffefeg11/edfefffdefffbffbffe7efffbffbffef",
  "efffb7fffffffbfff7faff27faffadfaffadfbffa7fbff2feaff75efffadebff75fffff7faff65eaff2fea",
  "fffdcffef54fffffffaaafeffbbffffa2f6f9bf55faaafffabf7effff7ffcabfcfffbddfffffffaf254faf",
  "354fff276ffff74fffefefdff5ffca2g10/7fff7fbfffbf7f7f7fbfffbbfbffbffffffbbbffbbffffbf3b7",
  "fbfbbffbbffffffbfffbbfb7f3ffffffbffffbf7f7f7b3f7f3b3f7fbf7fff3"]

/-- Packed bitset 53 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask53 : Nat := sunMask% [
  "g120/dg11/dfffffbg17/9g11/bg23/dg17/bg17/dg11/dffdg14/eg19/ddg32/cff7g10/ddg10/d7g11/5",
  "ffffffffeg65/eg13/7fffff5fffff5fffff7fffffffffeg11/bfbg17/bfffffbfffff3g18/7g14/bg13/7",
  "7ffff7g21/bff7ffff7g23/bg11/bg29/bfffffbfffffbfffff5fffff5dffff7fffff5g12/dg131/dfffff",
  "7g20/dg11/bffffffff7ffffffffdffffffffdfffff7ffbg19/77g11/7ffdf5g28/eg16/afbg29/b7fffff",
  "7ffff7g10/e77g14/efffffffbfffcfffffefffffefbfffffffffcf1fffffdg17/3fffcfffffcf9fffefbg",
  "33/cfffffef5g22/bg29/bf7g10/bfffffbfffffbg11/b7ffff7ffffff7g11/7ffff7g126/dffdfffffeg1",
  "2/eg10/dg29/cffdffcg14/5g20/dff5ffceffffbffffffff5g20/bfffff9ff5g11/7fffef7ffffffff9ff",
  "dfffff7g11/5ff9g17/cffdg128/dfffffdff5g29/5g17/7ffdffdffdffdfffff7fffff5ffffffffdfffff",
  "fff7ffffffffdffdg10/bg17/bg15/df9g22/ebfffffbfffdg13/1g11/3fffffffffcg23/efffffeefffff",
  "bffffabg10/bbffffbffffffbg16/eg24/eg10/bg13/bg23/bfffff9g11/bg23/9g47/dfffffffffeg11/e",
  "g17/bg19/7fffffffffbfffffdg17/bfdg15/cg11/eg24/effffef5fffffdg27/efdfffeg13/dfffff7g23",
  "/5g10/ef7ffcffffffeg10/cf9ffffff7fffffffffbf7fffa7ffffabfffffbfffcfffffff57ffffffffdfd",
  "g27/dfbffffeg11/ebfffffbfffcfdfffffbg41/dfffffdfffffdg15/cfffffcedg15/eg17/ab3ffffffff",
  "fbbbfffbfffffff3fffffffffafbfffeg13/bfffff7g22/e7g123/dffdffcefdg22/dg10/eg17/efdffcfd",
  "fffcg17/dfdffffed7ffffffffeff5ffcfdg21/eg41/cg11/cfffffffddffffddffdg17/eg20/dg28/b7g3",
  "4/b7g10/75g10/77g11/5g26/aafffffbffffff7fff9fffffaaffffbbg10/cag24/7fffff7g23/7g33/bfb",
  "fffffffffbfffffbffffffbfffffbbfffbg11/bff7g17/7g11/7ffffffff"]

/-- Packed bitset 54 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask54 : Nat := sunMask% [
  "ffbffffeg17/eg30/bffffeffffffbfffffbg11/9g23/dfffffdfff9g11/dfffffbg17/9g11/bg23/dg35/",
  "dg11/dffdg14/eef7g21/eg16/dg11/cg13/dg10/6f7ffffffffdff5ffffffffeffffff7ffffffdg10/7ff",
  "fff77ffff7g11/7fffff77fffffffffeg13/7fffef5g10/77fffffffffefdfffffffffafbfffeff7ffffff",
  "ffbfbfffffffffef3fffffffffafbg21/bfffffefffffff7fffff7g24/7ffff7g24/7g10/3g23/37ffffbf",
  "ffffbfffffbfffff5fffff5g23/ddg10/bdfffffffffb9ffffabffffag11/b9dfffeg11/eg12/bg11/dg42",
  "/dfffff7ffffdffffff7ffffdg42/dfffff7g22/77g10/77ffff5g24/7fff7g16/bfbffff7g24/b7ffffff",
  "ffbg13/77g20/dfbfffdfffffffdffff7fffff3ffffff3ffff7g17/33fffdfffffdfffffffbfffffffffdg",
  "12/3g10/dfdfffff5g12/7fffbbg36/7g10/bfffffbfffffbg11/bg12/7fffffffff777ffff7g249/cff5f",
  "fffffffeg17/d7f5ffffffffe7f7fff677ffffffffdfddfffff7g10/5g21/cf5dg128/dfffffd7f5g15/7g",
  "11/7f5g15/7f7ffdffdffdffdfffff7g23/7ffffffffdffdg10/bfffceg12/bg15/df9g22/ebfffefbfffc",
  "g13/9g11/bfffffffffeg23/aeffffe6f7fffaffffa3g10/bbffffbffffff3f7g39/6g10/e3g136/eg11/e",
  "fffffffdfffffffffbg11/afffffff7fffffffffbfffffdg11/9fdg21/ef7fffffffffbfbfffffffff9bg1",
  "2/dfffe3ffffdf9fffbbg28/cg13/9g29/5g10/effffea9ffffeg29/bfffffabffffabfffffffffeffffff",
  "fdg41/bffff6ffffdbffffe6bffffebfffe67g47/dg27/c37fffff5g15/ag17/aa3fffffffffbbbfffafff",
  "ffff3fffefffffafbfffeg11/ag24/bfffffe7g123/9fbfffceg29/bbffffabfffag11/dabfff8f9fffcfb",
  "g22/67fffffffffe7ffffff5g21/eg17/dg11/eg17/efffffcfffffffdfffffdg21/eg14/dfffffdg11/7f",
  "fffbg12/7g11/7ffff77ffffbdffffbdffffb7g10/7g11/77g10/75g15/eg10/aafffffbg10/9fffffaaff",
  "ffabg10/cag24/7g29/7g10/7g22/bfbfffffffffbfffffbffffff3b7fffbffffbg11/bg20/7g11/7fffff",
  "fff"]

/-- Packed bitset 55 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask55 : Nat := sunMask% [
  "g243/dg68/cg35/dff5ffffdfffeffffffeffffffdg10/effffeeg34/eg11/ef7fffff5fffffdffffeg10/",
  "effffffe7fffffbffffff7g10/bg11/3g47/7g30/7ffff7fffff9g29/9g29/bfffffbfffffbfffff5g35/d",
  "g126/dfffff7fffffffffafffffag13/7g11/7fffbg13/dg23/dfffffffffafffffff7g14/eeg17/ag48/b",
  "fffef7fffff7g10/eg22/dfdg11/dg15/df1g23/3fffdfffffdfffffffbfffffffffdg23/dfffffffdg10/",
  "ef7fffffffffafffffabg22/bf7g10/bg11/bg11/b7ffffb7fffffffffafffffff7ffff7g135/eg12/ag10",
  "/dg12/bg11/bffffcffdffdg14/dg20/dff5fffeg13/5g22/7fffdff5ffffffffeff7fffe77ffffffffdfd",
  "dg16/ddffcg17/cff5g128/dffdffdff5g29/5g17/7ffffffffdg13/dfffffffffdfd7g14/dffdg10/9g17",
  "/bfffffffffce9fffdfbg23/bfffffbfffdg17/df9fffffbfffffffffcg17/eeffffeg12/afffffbg23/bg",
  "41/efffffbg18/9g23/bfffff9g35/9g47/dfffffffffeg41/eg19/bfffdfbfffeg11/efbfffffbfffffff",
  "ffdg11/eg11/dg12/effffcfffffdg29/cfdfffcg13/dg16/eg23/ef7ffffdffffbg19/7fffffffffbf7ff",
  "fb3ffffbbfffffbg11/5g11/97g26/df9ffffeffffeffffffebfffffbfffcedg45/eg13/9g15/cffffffed",
  "g34/a3g16/bffffff3g11/bg17/bg16/ag11/e7g123/dffdffeeg40/eg14/dffdfffffcg17/dff5fffefff",
  "ffeg16/eg47/eg11/dg11/dg13/ddffcg17/eg14/dfffffdg28/b7g34/bg11/7dfffffdg17/5g11/dfffff",
  "5g10/bg15/dff5ffffffffeg11/dfbfffffbfffffffffefffffff35ffffbg15/dff5ffff7g35/bg22/bbff",
  "ffbbg48/7ffffffff"]

/-- Packed bitset 56 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask56 : Nat := sunMask% [
  "g243/dg15/eg40/dg12/ef7f7fffffeffddg20/dff5feffdff7efeg11/dffefffffffefffeee6ff6g30/eg",
  "10/7ef6ff6ff5ffeffdff7feefffffffffeffffeff6fffefaffefff7g10/bfffffeffeef3ffeg36/efffff",
  "ef6ff6g32/2fffffbffbg17/7ffffffffbg23/77fbffbdffffbffbffbffbff1ff3ff55fbfff7fbfffdg10/",
  "ddfffffffbg129/7g16/effeg21/7feffeffeffffffffcdfffff7f7ffeffffffffefffdffffeg11/e7feff",
  "cff6ffffffcefffeg13/aeg46/ea7ffef7ff6cfbfffdffffbfeeffeg14/afffdfbfffffffffdb9ffbfffff",
  "7fbfffbff3ff7g19/b7ff3dbffffdffffffbbffffffffbdffffbfffffffbbfffffffffdfdffffb1ffbffff",
  "fffefffefabffafafffbfabffeg23/afffffeg11/bfabffbffffffffbffafffff3fffffeg14/3g252/5g13",
  "/6g12/dff5ffffffffeff7fffe67ffffffffdfcdfffee7g10/ddfecfdff7fffdffffffffcfcdffffdff6g1",
  "20/dffdffdff5g29/5g17/7f7dffdffdffffffff7f7ffdff7ffffffdfd7g14/dffdg10/bffffeg12/affef",
  "fffffeeaffeffbg23/afffefafffcg13/9fffdfdfffffaffeffffffcfcffeg11/aeefffeeefffefbfff3fa",
  "fffaebg23/bg39/bfefffeffffffeg251/efag10/bg11/eeffeeaffffffbg27/efffffeeg12/bffffffffb",
  "g14/effffbbg15/ea9ffefbg29/bfffffbeffffbbfffffafffefefffef8ffbffffffefcg23/9fffffbffbf",
  "efffeebfffffeaffafaaffaeeg23/eg22/efcffeffffffffcffbfffffeg31/ag17/a3ff6g17/efffffbg11",
  "/bg11/2ffbffffffff7g17/bfa6ff2g240/efeg14/effeg15/dg11/eg13/efffcfedffdfffffefdfffffdd",
  "ffcg17/efeg11/edfefffdfffffffbffffffffbffbffeffffff7g11/7faffeffaffedffffefffffa7fbffa",
  "ffbff77fffffdfbfffdg10/edfaffeffafffdfffff5g10/afffffbfffffffffdff5ffffffffeffffffff7f",
  "fdfbfffffbdffffffffef2fffff3dffffeg23/6g16/bfffbfffff7fbfffbffbg20/bfbf7fbfbbg10/bfffb",
  "fffff3g11/bg15/7ffffffff"]

/-- Packed bitset 57 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask57 : Nat := sunMask% [
  "g260/7fffffeg50/7ff6ff7g35/7g17/cfffffffdfffffdfffeg17/6g23/7g11/efffff5g23/7ffbffffff",
  "7f7g20/3ff7g29/7ffbfffff3ff7g33/7ffff7fffff9ffeg14/6ff6ffffffffaffeg17/afffffaff8fffff",
  "8ffbff2ff3ff0ff2fffffaff4fffffcffeffag11/cffag123/dfefff7fffffffffbfffff9fffffffffcfff",
  "3g13/6fbfbfefff7f4fffdfdfbfff7fffffefffffefffdfdfffffefbf9fefff3fefdfff7fffffffffdfcg1",
  "3/bg35/bf3f4fffdffff2fffff7ff4ff7g11/effeg14/afffffdg11/dffdff7ff7ffbfffff3g23/bffffff",
  "ff1ffdfffff1fffffdffffffffbffffffffdffdg17/9g19/bfffbfbbg22/bfff3fffffffbbbfbfffffffb3",
  "ff3fffffffff3fbff33f7g15/7fffbfff7g123/bfffffffdfffffdfffffffbfffffbfff5g13/bg11/bf3g1",
  "3/5fffff7fffdg11/bfcfffffefff1fffbg13/5fdffcffcg14/7ffffff5g13/effe7feffffffffcdffff4f",
  "fdffffffffcdfffffffdffffffffeffffff5ffff7g14/cfffffffbeffffdfffffffffcg17/eg14/cff9f9f",
  "ffdfffffbffeffbffdg11/cffafffffbfffff9ffddfffff5g15/dg13/5g17/7g13/dfdfff7ffdff7ffffff",
  "ffd7fdfddffdfffffffffdg10/9g17/2ff6ffbfffff2ff6g32/affffffff7g14/0fffffaffeg11/efffffe",
  "fffffffff7fefffffefffffffbg29/bf7fffbf3fbfffbfffbfffbfffffbfffffffffbfffffffefbfffffff",
  "7g10/9ffffffffdffeffefffffbffafffffbffcg17/affeffafffffeffaffbfffffdg26/dffefffffaffdf",
  "fdg122/bbg22/efffff2fffffb9g21/d45fcffcdfffd4g11/89ffff7dfdfffffffbfbfafffdfeg15/7fffd",
  "fffffb2ffff9bg11/b7fffffffffbfffffbfbfff913ffffaffffdcfffff0g11/83g10/dg17/9ffafffffef",
  "feffffbaffaffffffffeffeg25/bg12/affbffffffff9ffbffaffffffffeg13/bdffbg20/eg10/bfff6g13",
  "/bfff7fffffbfffff2fffffbfb2ff3ff2ff2ff2fffff7ff7fffffffbfffafffffafb7ff2g123/dfffff7f7",
  "fdg17/dfffdg17/7fffffffff5fffffffffdfffffffffdfff7fffff7f7fdfffdfffffffffdfffffffdffbb",
  "g10/cffcg20/bg18/bffffadfcffffffffdffdffffffffd9fffffffdff9ffcffabfffffbg10/ddfffffdff",
  "ffeg17/efffffb7fffffffffbfffffbaffffb6fffffeffffb2fffff2fffff6dfffffdfffddffffffdfffff",
  "5ffffcfffffbbfffffdg22/2ffffff1g22/3ffffff9g10/afffff21ffff2bg10/a9fffff5ffff6fffffddg",
  "19/7fbffffffbg20/bfbbffbfb99f3fff9fbfbfff3fffff3g20/d9fffff1ffffffff"]

/-- Packed bitset 58 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask58 : Nat := sunMask% [
  "g260/7g130/dg90/bg29/3g35/bg53/9g29/eg29/8fffff8fffff2fffff4g11/4fffffcfffffeg138/dfff",
  "ff7fffffffffbfffff9g13/7g15/bfbfffff7fffffdfffbg29/bfbfffff3g33/bg35/bg12/2g23/eg35/df",
  "ffff7g11/3g23/bg11/dfffff1fffffdg17/dg40/bfffffbbg22/bg11/bbbfffffffffb3g12/3g23/7g159",
  "/bg17/bg11/bg67/5g29/5g17/7g11/dg17/dg23/dg131/dfffff5g15/dg13/5g40/dg11/dg18/dg10/9g1",
  "7/afffffbfffffag35/ag23/afffffag84/bfffffbg52/9g23/ag41/ag197/efffff6ffffffdg21/dcdfff",
  "fcdfffdcg12/dffff7g18/dg17/7fffdfffffbaffffbbg12/7fffffffffbfffffbfbfff993ffffaffffdef",
  "ffffdg58/bg131/bg17/bg23/b2fffff6g22/bg139/dfffff7fffdg49/dg23/7fffffffffdg13/dg11/bg5",
  "3/bfffffdg34/dfffffebg46/effffff7fffffffffbfffffbaffffbefffffefffff3fffff6g48/dg22/6ff",
  "ffff5g47/5ffff6g11/effffff5g10/ddg28/bg36/9g35/bfffff3ffffffff"]

/-- Packed bitset 59 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask59 : Nat := sunMask% [
  "g260/7g56/7g41/7g17/eg13/dfffeg53/eg32/bg29/3ff7g32/bfffffbff7g38/7fffff9ffeg14/7ff6ff",
  "ffffffbffeg23/affdfffffbffbffbffbff1ff2fffffaff5ffffffffeg14/dffag129/7fffffffffbg19/7",
  "g13/6fffffefffffefffdfffbfff7fffffefffffefffdfffffffffbfffefff7fefdfff7fffffffffdg15/b",
  "g35/bfffffffdffffafffff7g17/eg17/afffffdg11/dfffff7ff7ffffffff3g23/bffffffffbffffffff9",
  "g14/bg29/bg19/bfffbfbbg22/bfff3fffffffbbffbfffffffbbff3fffffffff7fbg21/7fffbfff7g145/b",
  "g23/bg11/bg15/7fffff7fffdg13/efffffefff5fffbg13/5g22/7ffffff5g16/e7g10/cdffffcg11/ddg1",
  "6/effffff5ffff7g125/ddfffff5g29/5g17/7g15/dfff7ffdff7ffffffffd7g17/dg10/9g17/2ff6fffff",
  "fffaffeg32/affffffff7g14/1fffffaffeg11/efffffeg11/eg43/bfffffbfffbg11/bg23/efbg18/9g14",
  "/efffffbffaffffffffeg17/affeffbfffffeffaffbg35/efffffag152/eg35/effeffefffffeg38/eg15/",
  "7fffdfffffbbffffbbg12/7fffffffffbfffffbfffff99fffffaffffdcfffff0g12/7g37/efffffffbfffa",
  "g11/eg65/eg13/bfffbg20/eg10/bfff6g13/bfff7fffffbfffffafffffbfbbffbff7ff2ff3fffff7g10/b",
  "fffafffffafbfff2g123/dfffff7fffdg17/dg21/7fffffffffdg23/7fffff7fffdg39/eg44/effeffffff",
  "ffdg11/dg14/effeg47/efffffb7fffffffffbfffffbeffffbefffffeffffbbfffff2fffff7ffffffdfffd",
  "g13/5ffffcg12/dg29/5g40/efffff75ffff6g11/effffff5ffff6fffffddg19/7ffffffffbg22/bfffbfb",
  "9ffbfffdfbfbfff3fffff3g27/5ffffffff"]

/-- Packed bitset 60 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask60 : Nat := sunMask% [
  "g260/7g59/6g191/3g35/bg113/dfffff9fffffbfffff5g11/5g11/bg144/7fffffffffbg19/7g17/bffff",
  "f7fffffffffbg29/bfbfffff3g33/bg35/bg12/afffff7g17/eg41/7g11/3g23/bg17/bfffffdg58/bffff",
  "fbbg22/bg11/bbbg10/bg12/7g23/7g177/bg11/bg67/5ffffcg17/7ffffff5g16/e7g10/cdffffcg29/ef",
  "fffffdg27/beg47/effffbg49/dfffff5g29/5g40/dg11/d7g46/afffffbfffffag35/ag23/afffffeg30/",
  "7g47/7fffff3fffffbg23/bg328/e7ffffefffffeg58/dfffffbaffffbbg12/7fffffffffbfffffbfbfffb",
  "b3ffffaffffdefffffdg12/7g45/bg120/eg10/bg41/bbfffff7g22/bg139/dfffff7fffdg17/dg31/dfff",
  "ffffffdg13/7fffff7g29/bg10/cg42/bfffffdg34/bfffffbbfffffbg22/eg17/effffff7fffffffffbff",
  "fffbaffffb6fffffeffffbafffff6g16/dg25/bfffffdg29/5g22/7ffffffbg17/7ffff6bg10/ebfffff5g",
  "11/dg28/bg36/9g35/bfffff1ffffffff"]

/-- Packed bitset 61 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask61 : Nat := sunMask% [
  "g260/7g56/7ff6ff7g35/7g17/eg35/eg23/7g17/7g23/7fffffffff7g22/3ff7g32/bfffffbff7g38/7g2",
  "3/7g11/bffeg17/bfffffaffdfffffbffbffbffbff1ff2ffffffff5ffffffffeffbg11/dffag129/7fffff",
  "ffffbg19/7g19/efff7fffffffffbfff7fffffefffffeg11/efbfffffffffefdfff7fffffffffdg15/bg35",
  "/bf7fffffdffffafffff7ff7g14/eg17/ag23/7fffffbfffff3g23/bg17/bfffffdg38/bg19/bfffffbbg2",
  "2/bfff3fffffffbg12/bff3g37/bfff7g169/bg11/bg39/efffffefffdfffbg13/5g29/5g13/effeffefff",
  "fffffcdffffcg29/effffffdffff7g14/efffffffbeg47/effffbg49/dfffff5g29/5g17/7g19/7ffdff7f",
  "fffffffd7g17/dg28/2fffffbfffffaffeg32/affffffff7g14/2fffffaffeg11/efffffefffffffff7feg",
  "43/bf7fffbf7g13/bfffffbg17/efbg33/eg17/eg17/affeffag53/affdg149/eg11/bg23/efffffefffff",
  "eg28/bfffafffffeg19/dg11/bbg12/7fffffffffbfffffbfffffb37ffffaffffdcfffff9g44/afffffeff",
  "ffffffag11/effeg38/affbg14/affffffffeg14/dffbg20/eg10/bfff6g23/bg11/bfbbffbfffff2fffff",
  "fff7ff7fffffffbfffafffffafbfff2g123/dfffff7fffdg17/dg21/7fffffffffdfffffffffdg13/7ffff",
  "fff7fdg36/dffeg20/bg23/adg40/bg18/dfffffdg22/efffffb7fffffffffbfffffbeffffb6fffffeffff",
  "bafffff2g12/dfffdg18/cg12/dg29/5g22/3ffffffdg10/affffff7ffff3g11/affffff5ffff6ffffffdg",
  "21/bffffffbg23/bffbfffffffffdfbfbfff3fffffbg27/5ffffffff"]

/-- Packed bitset 62 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask62 : Nat := sunMask% [
  "g243/dfbg13/a7g17/bg23/9g10/afff1ff2ff2ff3ffbg13/b5ff7fff5fafb9ff5ffeffffeffffffdffcff",
  "fffffefffffe6g20/6g13/efffffffff7ff6ff6ff7ffeffdff5feeg16/e6ff7ffaffefff7g10/3ff6ffeff",
  "fff3ffeg32/bfffffaff7ff6ff6g32/2ffeff9g17/7ff6ffffffffbffeg17/bfffff2ff9fffffbffbffbff",
  "bff1ff2ff7ffbff9ff3fffffeff7fffffdffffffffag127/ef7fffffffffabfffffeg12/7g11/7f6ffaffe",
  "ffeffffa8dfdfafff7ffaffeffbffefefdfdffedfffaddfeffe7fefb8ff4fffffffefffefbg11/aeg34/bf",
  "ffffefdfdfeafffff5ff6g13/eeffeg14/8ffffffffbfffffffb9ff9ff7ff7ffffffff3ff5g19/b3ff7fbd",
  "g10/bbfffff9ff9fffffbfffffffbbffdff7ff7ffdffffbbff9ff8ffffefffefbbffafafffbfaag22/bfff",
  "2faaffafbfffffafff9faaff1ff2g11/bff3fffffffa6fffffcffffb2ff6g137/dfffff7g15/dfffffffff",
  "bfffefffffffbg15/5fffff6g15/dfcfffff6fff5fffbfffdfffffffff5g10/7ff6g11/7fff5g11/7f6fe6",
  "7f6ffffffffcdfffeeg14/efecff7fefdfffe6dffffc5ffff4ff6fffffffeg11/a2ffffeeg11/bg29/efff",
  "faffffff0fffff3ffffe8ffffbffffff4fffffdfffffbffffffdfbfff5g29/5g16/b7f3fffffffbfff9fbf",
  "ff3ff9ff3ffffffff97f9fbbffffbdff3fffdfbffffffff9ffafeg12/2ff2fffffffeaffeffbg17/2ffbff",
  "8ffffeaffbfefff3fffffaff3ffffe8ffbffaffeffffffffcffafffffafffffafefffefbfffefffff7g15/",
  "7g15/bf7fffffffffafffffffffbfffff3g11/bfefffefbfff7g14/8ffffffffeg11/bffffffffbffcg20/",
  "effaffffffffbffbffeffdffaffag20/dfffffcffaffcffdg122/affafffffffbbg10/aag11/bg28/effff",
  "feeg11/bfffffbffbfffffffaeffaffeffafbag12/7fffbfffdfbbffbfbbg12/7g15/b2ffffb9ffffaafff",
  "ffeffdff0ff8fffffffe8g10/b57g10/0fffff9ffafefffeffbffffeaffefeaffffefffeg19/eg18/affbf",
  "ffffafffffffeaffbfffffefffffefffffbg19/bffffff6g10/bfff6g13/bfff6fffffafffffffbbffbfbb",
  "ffffffff2ff3ffafffff7fffffffbfff2ffeffafb6ff2g123/dfffef7g21/eeffcg17/7ffffffffedfffff",
  "ffffeeff5fffffdff77fefefff7fefdfefef7f6fffffffefffeffeffffffdffffdffeffeffeg38/cfffffc",
  "dg34/efffffeg11/edfefefdfffbbffbfffffffbbffffeeffcfff7fffffffffbf7fafbeffffbaffffeffff",
  "fbaffbff2ffbff77fffffdf9fbfdfffe67ffffedfafeeff8fffdfefff5g10/2ffaffbg12/5g22/bfffffbd",
  "g10/2fffff37ffffaffbfffffcffeffffff5ffff6ff8ff9dfffffffffbfffbfffff7fbffffffbg20/3fbb7",
  "fbfb9ffffbfdfffbfff3ff9ff3g19/bddfffff5ffffffff"]

/-- Packed bitset 63 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask63 : Nat := sunMask% [
  "g259/eg57/7fffffeg29/efffff7fffffffefffffffffefffffffefffffeg21/7g23/7fffff7fffffeffff",
  "f7feg17/efff7ffbffefff7g10/bg11/3ffeg32/bfffffaff7ffeffeg32/2fffff9g29/bffeg23/2ffdfff",
  "ffbffbffbffbff1ff2ff7ffffffff7fffffeg17/ag127/ef7fffffffffag19/7g11/7f6fffffefffffffff",
  "dfffafff7fffffefffffefffdfffffffffafffefffffefffff6fffffffefffeg13/aeg46/eafffff7ff6g1",
  "3/eeffeg14/ag17/dg17/3g23/3ff7g14/bg23/bg20/bfffffffeg11/afffffabg22/bfff3g17/bffbff3g",
  "14/bff7fffffffag12/3g172/bg11/bg15/7fffff7g17/efffffefff5fffbg13/5g29/5g11/7fefe67g10/",
  "cdfffeeg14/eg14/effffff5ffff7ffefffffffeg11/eg53/ag49/dfffff5g29/5g17/7f7g17/7ffdff7ff",
  "ffffffd7g17/dg10/9ffbg14/ag10/eaffeffbg17/7g11/affbfefff3g14/9fffffaffeg11/afffffaffff",
  "fafefffefffffeg37/bf7g19/bfffffbg13/efffefbg18/9ffffffffeg20/bffeg20/effbg53/affdg125/",
  "bg22/eeg11/bg34/eeg17/bg10/aeffbfffffag15/7fffffffffbfffffbbg12/7g15/b3ffffb9fffffafff",
  "ffefffff0g11/9g29/9ffbfefffefffffffeafffffbffffefffeg56/affffffffeg49/bfff6g13/bfff6ff",
  "fffbg11/bfbfffffffff2g11/7fffffffbfffafffffbfb6ff2g257/eg44/cg60/dfefefdg21/eeffffff7f",
  "ffffffffbf7fafbeffffbeg10/baffbff2ffbff7ffffffdfffbfffffefffffffdfbffeffafffffffff5g10",
  "/ag18/5g22/bffffffdg10/2fffff77ffffag11/effffff5ffff6g28/bffffffbg20/bfbbffbfbg11/bfff",
  "bfffff3g19/bfffffff7ffffffff"]

/-- Packed bitset 64 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask64 : Nat := sunMask% [
  "g243/dg58/dg14/7fffffeg20/5ff7fff5feffdff7g17/eg35/7g23/7fffff6fffffefffff7g23/7fffffe",
  "fff7g10/bfffffefffff3g35/bfffffaff7ff6ff6g32/2ffeff9g20/6ffffffffbffeg17/bfffff2ff9fff",
  "ffbffbffbffbff1ff2ff7ffbffbff3fffffeff7fffffdffffffffag129/7g41/7f6ffeffeffefffffcdfff",
  "ffff7ffeg12/dffffedffffddfeffeffeffcff6g11/eg14/eg47/afffff5ff6g14/effeg14/ag20/bfffff",
  "7ffffffff3ff7g20/7ff7g14/bfffffdffbfffffbffffffffbfffff7ff7ffdfffffbffbg11/effbffaffff",
  "fbffbg26/2fffffeg11/bffbff3g14/bff3g20/bg200/7fffff6g17/efffff6g21/5g13/6g15/5g11/7f6f",
  "f6g11/cdffffeg14/effcff7fffdffff6dffffc5ffffdff6g80/5fffff7fffffdg17/dg18/5g29/5g17/7f",
  "3g11/bfffff3ff9ff3ffffffff97fbffbfffffdff3fffdfbffffffff9ffag14/affaffffffffaffeffbg17",
  "/6fffff8fffffaffbfffff3fffffaffffffffcfffffaffeffffffffcffag11/afffffefffffefffff7g53/",
  "bfffff3g11/bfffffefffff7g14/bffffffffeg11/bffffffffbffeg20/eg17/efffffaffag26/effag128",
  "/affag20/eg11/bg35/eg11/bfffffbffbffffffffeffaffeffaffbg59/efffff9fffffafffffefffff8g1",
  "1/9g11/dg11/9fffffbffbfffffeffffffffefffffbffffffffeg47/effffffffaffbfffffeg71/6fffffa",
  "g11/bg11/2ffbffafffff7g11/6fffffbff6ff2g242/eg14/efffffeg38/cfffffedg40/eg11/edfefffdf",
  "fffbffbg14/effefff7g11/7faffffffffeg11/affbff2ffbff77fffffdfbfffdfffff7ffffedfaffeffaf",
  "ffffffff5g10/bfffffbg12/5g22/bfffffbdg10/2fffff3g17/effffff5g25/bfffff7ffffffffbg20/3f",
  "ff7fbg17/bfffffbg27/7ffffffff"]

/-- Packed bitset 65 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask65 : Nat := sunMask% [
  "g260/7g56/7ff6ff6g29/efffff7g17/eg59/7g17/7g23/7fffffffff7g22/3g35/bfffffbff7g38/3g23/",
  "7g11/bffeg17/bfffffaffdfffffbffbffbffbff1ff2ff7fffffdff7g23/ag173/efffffeg23/efffffeg1",
  "7/efffffeg32/eg47/afffff7ff7g32/ag23/7g11/3g41/bfffffdg38/bg26/bg26/3g17/bffbff3g38/bf",
  "f7g227/efffdg17/5g29/5g11/7feffeffeffffffffcfffffeg14/eg14/effffff5ffff5ffeg20/7g47/eg",
  "11/6fffff7fffffeg30/dfffff5g29/5g17/7g19/7ffdff7ffffffffd7g17/dg13/ag14/3g11/affeg32/a",
  "ffbfffff3g14/cfffffbg14/afffffafffffafffffefffffeg39/7g19/bfffff3g47/eg20/bffeg20/effa",
  "g44/dffffffffag131/bg20/ag11/bg35/eg17/bg11/effafffffag15/7g16/bg12/7g22/9fffffafffffe",
  "fffff0g23/dg20/afffffeffffffffbg14/eg38/affbg14/ag47/7g38/ag23/2ff7ffefffff7g11/afffff",
  "aff6ff2g254/dffeg44/cfffffcg54/dfffffdg22/effffff7g11/7ffffefffffeg11/afffff2fffff7fff",
  "fffdg17/dffffeg12/5g10/3g18/5g40/2fffff77ffffbg11/effffff5ffff6ffffffdg28/bg20/bfffffb",
  "ffdg14/3fffffbg20/ddfffff5ffffffff"]

/-- Packed bitset 66 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask66 : Nat := sunMask% [
  "g245/bg32/bg23/bg14/bff2ffag29/affbg20/cg59/7g17/dg23/7fffffffff7g16/eg41/bfffffafffff",
  "eg35/2g35/bffeg17/bfffff2ffdfffffbffbffbffbff1ff2ff7fffffdff7ffffffff7fffffdffffffffag",
  "173/7ffeffeffefffff8ffffffff7ffag14/dffffffffdffeffeffeff8ff4g11/eg14/eg47/afffff7ff6g",
  "32/ag20/9g14/3g41/bfffffdff9g20/7ff7ffdfffffbff9g14/bffbffffffffbg26/3fffffbg11/9ffbff",
  "3ffbg29/dfffffbff7g203/eg17/dg27/5g29/5g16/6g11/cdffffeg14/effcff7ffffffff6fffffcfffff",
  "4ff6g80/7fffff7g29/bg12/5g29/5g17/7f3g11/9fffff3ff9ff3fffffffff7f9ffbfffffdff3fffffbg1",
  "1/ag26/affeffbg17/6g11/affbfffff3fffffaffffffffcg17/cffafffffafffffag11/eg59/bfffffbg2",
  "3/7g23/eg20/bffeg20/effag14/efffffaffag26/effag131/affffffffbg11/ag11/bg35/eg17/bg11/e",
  "ffaffeffaffag65/9fffffafffffefffff8ff8ffffffff9g11/dg11/9ffffffffafffffeg14/bffffffffe",
  "g38/affbfffffaffffffffaffbg17/bg59/7fffffag23/2fffffefffff7g11/6fffffbff6ff2g254/dffeg",
  "44/cfffffcdg40/eg12/dfffffdffffbg17/effffff7g22/ag11/afffff2fffff7ffffffdg10/67ffffeff",
  "fffeffffffffefff5g16/bg12/5g28/bdg10/2fffff7ffffffffbfffffdffeg14/8g17/bg14/bg20/bfff7",
  "fbg17/bg42/"]

/-- Packed bitset 67 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask67 : Nat := sunMask% [
  "ff0f9f12ff1f820f1faaaffff2af3fe22f3fffffff8a8fbf020f1fa22f3fcaffbfaa8fff13bf1f028f1fc2",
  "8f1f22af3ffaaf1f424fff034f9ff20f1f2fafb22ff632a23f32aeaebaf2a632333f33bff733ffffff2226",
  "32b22f32eeefffeaaefa22a632223f32227673a2a632f32f322266322366f2f226320f0ff2g12/eabefaf2",
  "aff22e2f32b31511fb9db9021cffb3373fcefdbfca8cf906f5900aff909b9d99038410f224f0064c101ff4",
  "d0f214140f4f9202ff10124f10aaefbaf2ef36226f32b37f3f8acfb8624f10f2ef32deffbf8acff803ef11",
  "224ff00f5f10facf98f26f33024f1003ff90f36f102f2fb32af6f23b3f3faebebafee67e2a2f32bb7733aa",
  "afbeaaaebbaaaebaeaafbfaaaffa2ea6326a2f323a26332ae67ffb37f32a6632fffffffa26320f9fd3f2f4",
  "10f23f32aefebaffb7f2223ff29335518afcbc021c10af3732db9dbf8a9ef88abc98421f105b15f1029415",
  "f23410225418035c94f21410ff9f9afffffffa9f98fabebafabebafefffffb9d9bfa9cfcfa9cdffefffefa",
  "9dbffffffffafcf8fa9f98fffffffbfc98fefcdcfffffffbdc98fb9d99fffffffff610f70f10ffaebfffa6",
  "32f72f32ff3f73ff8cb8f78410f726b2ffafbfff8cf8f7f632f72f33f71511f7f410f724f0f74410f744d0",
  "f704102fafb24af610ffffffaaaebaf2a633g12/8a8cb94646d4a22f3g13/02a550464f5602a410029610f",
  "22610ffffff034490ff04f01f1f9f1bff111b9ff1fffffffbff333f3fb39b1f1f9f9fb9ffffffbb3ff3db9",
  "fbfdbfff9fbbf119fdf999b9f99fb9f11fb3f151b5f11dfdffdfb9f994f0f9202ff14020f10faefbaf2af3",
  "6ffffff935ff1ca8fb82f0f10a22f32ceffbfcacff822af32f20f3fcf0f1002af10ff2f10026f10034f9ff",
  "22f3f8f8f9f9af41fc20f1faaaefff2a73faa2f3f93153f8a8dff86041fa2f63fdecdffca8cff82a51ff20",
  "f1f931d1f829f5fffffffa2663f83649ff644ff1f1f93faff94020ff0aaafbef2af32333f33931f318acfb",
  "8520f10f26f32db9fbf8a8ff846ef54f60f30820f11428f10f22ff80fcf90034f9ff28f105f5fd746f5d6f",
  "fffffeeeefef6e6f6666ff6d755d7ffffff46c4d6e666ffcfcdffdeccfe47e6dfffffff464cd646ccd7fff",
  "fffc66cd647c4d6f744f60f1f9af3f618475f5cafbebef3b67a233f3a931d1bcfdcfc8fbc98a336facb9df",
  "fffffff03b418033f3afb1418139f18f3b5188bdc98835c98f3141cffffff12f4f1f24f15baaebbf2f63f3",
  "f2ff3f35511fa8cb9ffffffb2f6f3da8dbf9a8cf932f491f20f1112c41f139511f23431124e319f44d1f2f",
  "4130f0fd202f6d0f24f9fbeaebaf2a6b2222fba9315d1aaaebb0204d0a226b2ce8dbf8a8cf813b591ca9f9",
  "80205df029490f224d24644dc034490fafc980f0ff2ffffff222f36bbbfbbfaa632222f7f9317119a9eb8a",
  "a8e9fb37733ffffffdb9ff9ffffff121f5002061f02861cf266909377f52366b2fa8e9g123/1f928bfe980",
  "f1f10affebaf2b6f262fff2931533ffffff02f430a2fe32da9dbfffffff1bb515021f14021410aa9c98f23",
  "41002d414035490f23632af2fb2f2fff0820f10aaafbaf2af36e2ffb29f1f118a8ffac6ff54b22f32fffff",
  "f8affff82af38820f11f20f1f839f1fff6f548f4ff08bcf98f20f10ffcfdfabfc99aa9f98aafebeffffffa",
  "affbabb9d9bbbfdb9ba8ebfaaaefaea8dbffa8cf8eaac98aa8f99ffffffaa8c9ffaacb8aacc98abcc98ff8",
  "c982f0f9223f61002ff30eeeefff2a632667ffeg12/020410b33733g12/0fa410028f10ffffff828410f2f",
  "4124f445c135591ffffff4f4fd60afd14020f12eaeebaffffff222f329f5d138a8cf8060c30af2e3aca8db",
  "f8afef8ffffff1fff10020c1246dcd4f22f1f024c10337ff3fa0c10ff2fb2ffff36ff2f32ffeffeffff32f",
  "fbfbbff3f33ffafbaff2f32ff2f32ffafffffaffbffaf32ff6f32ffbfbfffaf76ff6f76ffef7aff7fb3ffa",
  "f320f1f968aff98131f31aaafbag13/31f118b8fb8020ff0a22f36ca8fbf8a8ff802af10020f11020f10f2",
  "8f10f66f56124f1047ffd4f20f184f4ff6ffffff466ff6eeeefef6e6f6676ffed75ff7dfddff4644f6e666",
  "ffcecdffceecfe46e4f6decffe4644f646c4f7ffffffceccff67c4fff644f66f6fd602fc90333fb3eeeeff",
  "ffb7f3222ff2b377bf9bbdb9022490b226b2caadff8aacf802a490122f9042249582a4d0f375912266b203",
  "6490f62f986f8f9222f4102fff10aaaefaffa636ffffffb31511aa8eb8230f10af2636ea9dbfaafdff22b4",
  "f0220f90f22c10ffa632fa2410abcc986ff4f0fa0410ff2fbff2ffb2f6fff6faaebafafebaff2fb2f3f7f3",
  "faafbbf227b2f3f7b3faafbffaeefffafebafffffff22fb6faaebaf626f2f26ff2f366b6f226b2"]

/-- Packed bitset 68 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask68 : Nat := sunMask% [
  "ff0f9f02ff1f020f1faaafbff2af3f222f3fffffff8a8fbf020f1fa22f3fcaffbf8a8fff13bf1f020f1f02",
  "0f1f22af3ff22f1f024fff034f9ff20f1f2f2fb22ff632222f32aaaebaf2a632333f33bff733ffffff2226",
  "32a22632eeefffaaaefa22a632222f3222263222a632f22f322266322366b2f226320f0ff2g12/aaaebaf2",
  "aff2222f32931511fb9db90204ffb3373fcafdbf8a8cf802f41002ff109b9d99028410f224f00244100ff4",
  "90f204100f4f9202ff10024f10aaefbaf2ef32226f32b37f3f8acfb8024f10f26f32caffbf8acff802ef10",
  "024ff00f4f10facf98f26f32024f1003ff90f24f102f2fb22af6f23b3f3faaaebafee6762a2f32bb3733aa",
  "aebaaaaebaaaaebaeaafbfaaaefa2aa6322a2f322a26322aa63ffb37f32a6632fffffffa26320f1f92f2f4",
  "10f23f32aabebaffb6f2223ff29315118afcb8021410af3632db9dbf8a9cf88abc98021f101315f1029410",
  "f23410025410035490f21410ff9f9afffffffa9f98fabebafabebafefffffb9d99fa9cf8fa9c9ffefefefa",
  "9dbffffffffabcf8fa9f98fffffffafc98fefcdcfffffffbdc98fb9d99fffffff7f410f70f10ffaebff7a6",
  "32f72f32f73733ff8cb8f70410f72632ffafbfff8cf8f7f632f72f32f71511f7f410f724f0f74410f74490",
  "f704102f2fb202f410ffffffaaaebaf2a632g12/8a8cb8464454a22f3g13/02a410464f54020410028410f",
  "22410ffffff034490ff04f01f1f9f1bff111b1ff1fffffffbbf333b3f339b1f1f9b9fb9ffffffbb3f33db9",
  "fbf9bfff9fbbf119b9f999b9f99fb9f11fb3f111b5f11dfdffdfb9f990f0f9202ff10020f10faafbaf2af3",
  "2ffffff931ff18a8fb80f0f10a22f32caffbf8a8ff822af32f20f1f0f0f10028f10ff2f10024f10034f9ff",
  "22f3f8f0f9f82f41f820f1faaaebff2a63fa22f3f93151f8a8cff82041fa2f63fcecdff8a8cff82a41ff20",
  "f1f93151f828f1fffffffa2663f83449ff644ff1f1f93f2ff10020ff0aaafbaf2af32333f33931f118a8fb",
  "8020f10f22f32db9fbf8a8ff846ef54f20f10020f10028f10f22ff00f4f10034f9ff20f105f5fd746f4d6f",
  "fffffeeeefef6e6f6666ff6d755d7ffffff4644d6e666ffcecdffceccfe46e4dfffffff4644d646c4d6fff",
  "fff4644d64744d6f644f60f1f9af3f418475f5cabbebaf3b63a233f3a931519cfdcfc8b9c98a336facb9df",
  "fffffff03b418031f18f31418039f18f334188bdc98035498f31418ffffff12f4f1f20f11baaebbf2f63f3",
  "f2ff3f31511fa8cb9ffffffb2f6f3da8dbf9a8cf912f411f20f1112041f139511f224111244111f4491f2f",
  "4110f0f9202f490f20f9faaaebaf2a6b2222fb2931591aaaeba020490a226b2ca8dbf8a8cf813b5918a8f9",
  "802049f028490f224904644d4034490fafc980f0ff2ffffff222f32bbbfbbf2a632222f3f9317118a8eb88",
  "a8e9fb33733ffffff9b9ff9ffffff020f1002061f028610f226101357f12366b2fa8e9g123/1f928afc980",
  "f1f10afbebaf2b6f222fff2931511ffffff02f410a2f632ca9dbfffffff13b511021f100214108a9c98f23",
  "410025410035490f23632af2fb2f2fff0820f10aaafbaf2af32a2ff329f1f118a8ff8c6ff54a22f32fffff",
  "f8affff82af10820f10f20f1f828f1ff66f548f4ff08bcf98f20f10efcfdfaafc98aa8f98aafebaffffffa",
  "affbabb9d99bbfdb9aa8c9faaaebaea8dbffa8cf8aaac98aa8f98ffffffaa8c9ffaac98aacc98abcc98ff8",
  "c980f0f9202f41002ff10eeeefef2a632666f76g12/020410b33733g12/0fa410020f10ffffff028410f2f",
  "4104f4454135591ffffff4f4fd602fc10020f10aaaebaffffff222f329f1d118a8cf8020c10af2e32ca8db",
  "f8afcf8ffffff0fff10020c1046cc54f22f1f024c10337ff3f20c10ff2fb2ffff32ff2f32ffeffeffff32f",
  "fbfbbff3f33ffafbaff2f32ff2f32ffafbfffaffaffaf32ff2f32ffbfbbffaf32ff6f76ff6f32ff7fb3ff2",
  "f320f0f928aff98131f11aaafbag13/31f118a8fb8020ff0a22f32ca8fbf8a8ff802af10020f10020f10f2",
  "8f10f66f54024f1047ffd4f20f104f4ff6ffffff464ff6eeeefef6e6f6666ff6d75ff7dfddff4644f6e666",
  "ffcecdffceccfe46e4f6cecffe4644f646c4f6ffffffceccff4744fff644f64f6fd602f490333fb3eeeefe",
  "ffb7f3222fb2b337bf9bbdb9022490a226b2caadbf8aacf802a490022f9002249002a490f335912266b203",
  "6490f22f902f0f9222f4102fff10aaaebaffa632ffffffb31511aa8cb8220f10af2632ea8dbfaafcff22a4",
  "f0220f10f20410ffa632f22410aacc982ff4f0f20410ff2fbff2ffb2f6fff6faaebafafebaff2fb2f3f7b3",
  "faaebaf226b2f3f7b3faafbffaaefffafebafffffff22fb2faaebaf226b2f26fb2f366b2f226b2"]

/-- Packed bitset 69 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask69 : Nat := sunMask% [
  "ffaf9ff6ff5fff8f9ffffffff6af3ff7bf3ffffffffeffbff7af3fffaffffeffbfffaffff7bfbfffffffff",
  "9f1ffeafbffeff1ff6effff7dfffff8f9fbffffaffff77bfffb2ffffbaffe732ffffffbff77fffffffbfe7",
  "3efffffaffffffffeffafff7b7ffff72bff77fbfeffbffef36ffffffbfeffaffffff8feffbg12/eabffaff",
  "ffffbfbf3bb3951ffbfdbbg12/dfffbg14/bff9abf9d99fffffff2bffcf6ef3a9ffdfafb951d8fef9fdfff",
  "57f3cff4fffffff3ef36a3efb6b3ff3f8bcfbee3effff3ef76dfffbfcfcffce3eff7abeff4cfdf16fbdf9d",
  "f3efffffffffabfffefbefbfaffff3eff7f6ffbfbfbfbfbfffe77eafbf36ffffffafaffebfafbbffaffaef",
  "afbfbg11/efaf72ffb7b3g14/e7f6ffffffffa7328fbff3fefdfff7bfb3aeffbbffb7f3a6bff3fffdff8ef",
  "dbfa7bfbbffb7f3dfbdbfafbffbcfbdb9d79fb1dfddf9afbfbffebdfdf7f7ff8fddfffebfbbffbf9afffff",
  "ffb9f9cfabfbafabffafefffffb9d9ffeddfefffffffeffffffbdbffffffffefdfdfbff98fffffffffdd9f",
  "ffdddfffffffbdffffb9df9g14/9ff0ffefffffaff2ffafbeffffffff8dbafff7baffaffaffffffffadf8f",
  "ff7b3ffafb3ff9591fffd99ffa5f5ffed9cffedfaff8d90ffffffdff7d7ffffffbfbfbff7f7b3g12/bb9db",
  "ff7g22/d7b5f3dfdfd79fb5b39b9fdbfff7d7ffffffb3ddfbffbfff9fbfffdfffdf9b9ff1fffffffbff73f",
  "fbff39f9f5g14/bbffbdfffffdffff9fbbff39ffff99f9fd9fffffffbbf55fbdff5dfdffffb9ff9dfefdfd",
  "6fff6b2afb2ffffbbfeef76ffffff93dfffda8fbabfbf3afaaffadeffbfdffffdf2afb3ffffffdf9f10g10",
  "/14f6ef5493cfffffffffafaf9fffffffcaff9faaffffffafffbaafbfbbbfff8a8dg14/deffffcfddffcaa",
  "fbfffafbf9f9f9f8a9g10/aefbffbedfffefdg122/dfffffdff5f7g13/7f7ffffffffd7d5fffffffff7f7f",
  "ff7f7fffffdffdfddfff7f7g10/ddf7dfdg10/7fdf7dfddffffd5f78fff9ff7f7dfffffffafbfbffbb7ffa",
  "bbfbff7g10/effffff3f7ffebg10/c7f5ff83bfffffb59f9b9f9fffb59ffbdd9ff3ddffffd59fffffffd6f",
  "5f7fecfddbaffbbfeg11/3d5bffa8fbbfffffff2f7f3dafdbf9ffdf9f2f5b1f38f95dff59fdb9f99ffb5b5",
  "f2cfb59ffdfbfffffbafbfdeffffdfffefbfbfafbeffffbfafaffe9f9dffafefbfbfeffeffaffeefadbfbf",
  "bfffdffdbdffff9c9f9ddfafbfbfffaddeffcddcafeffeg252/cfffdeffffb0afffbaf6f7f6ffffffb3f73",
  "fffffffa7f73af2ff72fag10/dbf5bff3df159fd5f1aedd9ffffffff6d594a3fffaffffffafafb2fffff69",
  "39f95abfffff7eff6e3ffbf9f9f9f9b8ffag18/9fffffc3ffb9939f91ff9f9ffb9f9fffffd5ffcff0fffff",
  "ffb9f90ffefffefffffaa9fbceefffeffffffaafffffbff9ffffffffbafbffaaffeeaafbfffeffcefefffa",
  "f8ff9ffffffaa8f9ffaffbefbdfbdabdfffff8f99bfbf93e7ff5683ffb0eeeffffaffbae6g18/bf7af3ff7",
  "7g12/cffff1e7ef54ffffff8aeffbffff16ffef5cb3g19/d5f828f92g12/a2bfb29fdd1f8a9dffafaf3aff",
  "af7acefdbf8ffff8ffffffdfff54ffffffdfddddf2af9ff2cd10f3fffbfacdf0ffafb2ffffffffafb2ffef",
  "feffff36ffbfbbffbf3fffefffffbfbbffef76ffaffffffffbffafb3ffff33ffbfbfffag11/ef7efffffbf",
  "faf32ffbfb7fefffeg25/b9f3ffb8fbfffeffefeeffefaafbfff8ffcf2afb1ffffffff9f34fb9fb9f6ef77",
  "facff2f7fffefb8f38efeg10/eeffeeeeffeffffffefefffdfdfffdfddffefeffefefffffeefffcfedfece",
  "fdffdfcfffffddffcecdg10/efffefeffffecdffffeffefffdfeffffbbffefffffb7fbffeffefff7bffffd",
  "bbffa7faffe7faffadffffadf9ffa5b9ffafbafff5fdffadfffff5bdffe7baffedfaffafbaeffffef6f55f",
  "afff98aafffafff73fffffffbff51faaffbaa3ff3efff77eeaffbffffdfff7f5ffabfff8fffd1fffffbbfa",
  "f51cfffd98fffffffaf518ffbffff7g17/bfffbffbffbfffffffbfffbf3bffbf3f7fbfbg11/bfffbg17/bf",
  "fb7f7f3fff3f3fffffbf7f7"]

/-- Packed bitset 70 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask70 : Nat := sunMask% [
  "ffaf9ff6ff5fff8f9ffffffff6af3ff7bf3ffffffffeffbff7af3fffaffffeffbfffaffff7bfbfffffffff",
  "9f1ffeafbffeff1ff6effff7dfffff8f9fbfffb2ffff77bfffb2bfffbaffe732ffffffbff73fffffffbfe7",
  "3afffffaffffffffeffafff7b3bfff32bff77fbfefbbffef36ffffffbfeffaffffff8faffbg12/eabffaff",
  "ffffbfbf3bb3951ffbfdbbg12/dfffbg14/bff9a9f9d99fffffff2bffcf6ef3a9ffdfafb951d8fef9fdfff",
  "57f3cff4fffffff3ef36a3ef36b3ff3f8bcfbee3effff3ef76dfffbf8fcffce3eff7a3cff48fdf16fbdf9d",
  "f3efffffffff83fffefbef3faffff3eff7f6bfbfbfbfbfbfffe77eafbf32ffffffafafbebfafbbffaffaef",
  "afbfbfbfffffffffefaf32ffb733g14/e7f2ffffffffa7328fbff3fefdfff7bfb3aeffbbffb7f3a6bff3ff",
  "fdff8efdbfa7bfbbffb7f3dfbdbfafbffbcfbdb9d79fb1df9df9afbfbffebdfdf7f7bf8fddfffebfbbffbf",
  "9afffffffb9f98fabfbafabfbafefffffb9d9ffeddfefffffffeffffffbdbffffffffefdfdfbff98ffffff",
  "fffd99fffdddfffffffbddfffb9df9g14/9ff0ffefffffa7f2ffafbaffbfffff8dbafff7baffaffaffffff",
  "ff8df8fff7b3ffafb3ff9591fffd99ffa5f5ffcd98ffcdfaff8590ffffffdff7d7ffffffbfbfbbf3b7b3g1",
  "2/9b9dbbf7g22/d3b5f3d7dfd79fb5939b9f9bf7f7d7ffffff93ddfbff9fff9fbfffdfffdf9b9ff1ffffff",
  "fbff73ffbff39b9f5g14/bbffbdfffffdffff9fbbff39fffd99f9fd9fffffffbbf55fbdff1dfdffffb9ff9",
  "dfefdfd6fff6b2afb2ffffbbf6ef76ffffff93dfffda8fbabfbf3afaaffadeffbfdfdffdf2afb3ffffffdf",
  "9f10g10/14f6ef5493cfffffffff8faf9fffffffcaff9faafffffbafffbaafbfbbbfff8a8dg14/deffffcf",
  "ddffcaafbfffafbf9f9f9f8a9g10/aefbffbedfffefdg122/dffff7dff5f7g13/7f7ffffffffd7d5ffffff",
  "fff7f7fff7f7fffffdffdfddffd7f7ffffffffdfddf7dfddfffffffff7fdf7d7ddffffd5f78fbf9ff7f7df",
  "ffffffafbfbff3b7ffa3bfbff7g10/effffff3f7ffebg10/c7f5ff83bfffff959f9b9f9fffb59ffbdd9ff3",
  "ddffff959fffffffd6f5f7fecfddbaffbbf6f7fffffffff3d59ffa8fbbfffffff2f7f3dafdbf9ffdf9f2f5",
  "b1f38f919ff59f9b9d99ffb5b5f2cfb19ffdfbfffffb8fbfdeffffdfffefbfbfafbeffffbfafaffe9f9dff",
  "afafbfbfaffeffaffecfadbfbfbfffdfbdbdffff9c9f9ddfafbfbfffaddeffcddcafeffeg252/cfffdeffd",
  "f90afffbaf6f7f6ffffffb3f73fffffffa3f73af2ff72dafdffffffffdbf5bff3df159fd5f1aadd9ffffff",
  "ff2d514a3fffaffffffafafb2f7fff6939f91abfffff7eff6e3ffbf9f9f9f9b8ffag18/9fffffc3ffb9939",
  "f91ff9f9ffb9f9fffffd5ffcff0fffffffb9f90ffefdfefffdfaa9f98eefffeffffffaaffbffbff9ffffff",
  "ffbafbffaaffaeaafbfffcffcefefffaf8ff9ffffffaa8f9ffaffbefbdfb9abdfffff8f99bfbf93e7ff568",
  "3ffb0eeeffffaffbae6g18/bf3af3ff73g12/cfffb1c7ef54ffffff8aaffbffff16ffef5c93g16/dffd5f8",
  "28f92g12/a2bf329fdd1f8a9dffafaf3affaf7acafdbf8ffff8ffffffdfff54ffffffdfddddf2af1ff2cd1",
  "0b3fffbfa8df0ffafb2ffff7fffafb2ffeffeffff32ffbfbbffbf3fffefffffbf3bffef76ffaffffffffbf",
  "fafb3ffff33ffbfbfffag11/ef7afffffbffaf32ffbfb7fefffeg25/39f3ffb8fbff7effefeeffefaafbff",
  "f8ff8f2afb1ffffffff9f30fb9fb9f6ef77f2cff2f7fffefb8f38efeg10/eeffeeeeffeffffffefefffdfd",
  "fffdfddffefeffefefffffeefffcfedfecefdffdfcfffdfddffcecdg10/efffefeffffecdffffeffefffdf",
  "effbfbbffefffffb7fbffeffefff7bfffbdbbffa7faffa7faffadffffadf9ffa5b9ffafbafff5fdffadfff",
  "ff5bdffe7baffedfaffafbaeffffef6f55fafff98aafffafff73fffffffbff51faaffbaa3ff3afff77eeaf",
  "dbffffdfff7f5ffa3fff8fffd1fffffbbfaf51cfffd98fffffffaf518ffbffff7g17/bfffbffbff3ffffff",
  "fbbffbf3bffbf3f7f3fbg11/bfffbg17/bf7b7f7f3fff3f3fffffbf7f3"]

/-- Packed bitset 71 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask71 : Nat := sunMask% [
  "fffffff6g17/6fffff7g11/eg17/eg11/7g35/7g10/bg28/effffffbg11/bg10/eg11/efffff7fffff7g17",
  "/6g11/effffffdg18/efffeg21/dg14/dg26/dfdfffffffeg13/dfeffffffcfffffdg10/cfffffff7fffef",
  "ffff7f7ffffdffffff7fffff7g10/cffffcf7fff7fffff5cg12/7g15/effffffafffffeff7f6ffffffbfff",
  "fffff7feeffff6ffffffaffffeg11/effffffbg52/7fffff7g21/7fffffff7fffdfffffdg11/7g17/dfdff",
  "fff5fffdfdg21/dg21/bfffcfafffefafffefffffffbfdfffefffefffffffeg19/dfffffffdg17/dffffff",
  "fbfffffffffdg17/cg27/dfffffffefffffefffffffffdfcfff7f7g23/5g11/efffff5g18/bffffff7f7g1",
  "4/bbfdfff7g23/7f5ffffffff9ffdg13/7fffffff3g10/dfffffdfffffdffffdfffffffbfffffffff7dg18",
  "/bffffdfffffdffffdfbfff7ffffffdffffdfffffffbfff5g17/dfffffff7fff6g17/effffffb3ffffffff",
  "febffffefbfffeg13/bg15/eg11/6fffffff3g10/ag11/caffffeeg10/bag10/9bfdg15/effffcffdffcbg",
  "10/9g155/dfffffdff5g15/7g10/d7f5fffffffff7f7fff7f7ffffffffdffdfff7f7g11/dg23/dg134/d7f",
  "5g27/3f5fffbg11/7f7f7dbfdff9ffdfdf3f7f5g23/5fffffffffdg38/effffefffdg13/efffffefffdfff",
  "fffffdffdfdfffffdfffdg13/eg11/eg252/effffeffffffaffffef6fffeffffffb3g10/a7fffef2fff6fa",
  "g10/dbfffffffff59ffffdg19/3fffeffffffbffffeffffff9bfffdg11/ee7ffff9fffff9bfffeg24/c3ff",
  "fdfffff5g35/7g12/aafffceefffefffffffag17/bfffffafffefafffffffffcefffffbffffdg13/ag11/b",
  "g15/7f7fff6cbffffeefffffefffee6g51/5g17/6fffffff3g40/abfff6bfffffbfffffaffffeffffffeff",
  "fffaffffeg37/bfffffffff7g125/7feg29/bfffffbg11/efffffafffffffffdfbfffdg19/6fff7fffffff",
  "7g23/efffefeg16/dg11/effffffefffffeffffcffdfefffdg11/dg27/efffffffffefffdg17/7g11/7fff",
  "ffdfffff7fefff7fefffdfffffdfdfff5fdfffffffffdfdg11/dfffffffffdfeffffffeffffff6g10/aag1",
  "6/bfffffaaffffa3g10/eag21/dg17/dg25/7g35/bg11/bfffffbg11/bg27/7fffffff3fffffffff7"]

/-- Packed bitset 72 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask72 : Nat := sunMask% [
  "fffffff6g17/7fffff7g11/eg17/eg11/7g29/efffff7g130/bg18/afffeg55/bffffbffdfdg11/dffffff",
  "fffdfefffdg13/7f3fff4g11/efbfffff3fffffbfffef3fffff3fff6g11/cf3fffffbfff5g25/bfffeg139",
  "/7fffffefffffff7g11/dfffffffff7fffffff7fffffdg11/dfff7fff5fffdfdg21/dfffefffffffffeg11",
  "/cfffffffefffeg17/efffffffefffffffdfffffffffefdfffffffdg17/dg15/dfdg17/eg29/efffffefff",
  "ffeg15/7g13/5fffffffff7f5fffffdfffffefffff5fffffffff7f7g13/7f7g15/bg31/5g11/df7fffffff",
  "ff7f7fffffff3fdg33/bg29/bg17/bg15/dg11/5fffff5g11/dfffffff7fff6g17/eg17/ebffffefffffeg",
  "13/3g15/cg11/4fffffff7g10/eg11/eaffffeeg11/bg10/bbg17/effffeffffffeg10/bg24/bg139/5g15",
  "/7g11/7f5fffffffff7f7fff7f7g11/dfff7f7g11/dg15/7fffffffdfffff5ffbffffff7g19/7fffbfffff",
  "7g17/3f7g15/7f5ffb3g19/5fffffffff3g17/6f5fffeg11/eg13/5g15/6f7fffffdffbffdfff3f7g23/5f",
  "ff6fffffffdg50/eg10/efffffeeffdg11/dfffffffdfffdg11/dfefffffdfffffeg263/7bffffff7f7fff",
  "fffffb3f7ffffffffbff7fff3fff7g13/bf5fff3fff7bffdf7g13/7fff7f3g15/efffffef3fff7fffffff7",
  "fffeffffffbfffffbffffeg25/3ffffb3fff7g17/7fffff7g11/7g12/eafffceefffefffffffbg23/afffe",
  "fefffffffffcffffffbffffdg17/efffffdfbg10/bg10/7fbfff5fffffffbg29/bfff7g23/5g17/7fffffd",
  "fbg19/dfff3fff6g13/3ffffbffdffbfffffaffffefffffeeffdffaffffdg31/7fff7f3fffffffdf5fffff",
  "eg11/6fffffefffffeg29/6g23/7g43/eg29/bfffffbg11/eg15/df3g29/efff7f7g23/efffefeg28/efff",
  "fefefffffeffffeffffffffdg11/dg27/efdg11/dfeg27/7g35/5g11/dfdfffffffff5fdfffffffffdfeff",
  "ffffeffffff6fffffffffdaag22/aaffffa3g10/eeg21/dg17/dfffffdg55/bfffff3g23/bg25/7f7f7fff",
  "ff3fffffff7f7"]

/-- Packed bitset 73 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask73 : Nat := sunMask% [
  "g240/affffbg30/b3bg44/abfbffbfffffff3fffef7efffbffdfafb9ffdefeg11/dffcfffffff7fffee7ef",
  "f6ffffffffdfffe7fffff7g10/efcffdf7fff7efeff4effffefffffff7efffffffffeffffeffeg125/bffb",
  "g33/dg17/7f3ffbdffffbffbffbdfbff9ff3fffffbffffffffbffffff7ffffddfffffffbffbffbfffffffb",
  "bffcfffffffbbffafffffffffdfffffffeg35/8g25/bfffffb9ff9g17/effffffffeffeg14/dffffff7fef",
  "feffeffffffffedfdfff7f7ffeffffff7g10/e5f5ffedffffeffeffcff4g27/7g14/bffffff7g23/7b5fff",
  "fdff7g15/7f7ffffffbfddffffbfffbfbfffffffffbb9ff9fffffffbfffbffbff7g19/bg17/bbffffffff9",
  "bffffbffffffffbff5ffdff7ffdffffb9ff9g11/ebbbffag11/effffffbfffffffbffafffffafbfffag13/",
  "3bff3ffffffffbffag11/6f7fff7f3g10/afafffffffffebg12/afffbbbfffbbbfffefcg21/effffffbg10",
  "/bfbg17/eg144/5g15/7f7fffffffff7f5fffffffff7f7fff7g12/ddfff7f7g27/7fdf7ffddffffdff7g12",
  "7/7f5g29/5ffff9g10/7f7f3fbfdffbffdf9f3f7f3ff9ff7fff7g10/b7f7f3dff7bffdfbffffffafbffeg2",
  "4/afaffebfbfffafeg11/efffffafffffbg14/cffbg11/affeffcfffafeffeg366/afaffaffffffbbg12/e",
  "ffeebffffbfbfffbfaffag18/bg19/bg17/eff3fffffffbbff3g12/af9ffcg12/ag25/efffffbfffffefff",
  "ffefffaf8ff9g17/effdg11/8fffbfbffbfffffeabg11/bfffaeg24/bg21/beffffeg17/effefffbbg40/a",
  "bbff6ffffffefffffeffffefffffaefffffeffffbg11/6g19/bfff3fbfffbfbeff2g240/efeg14/eg12/ef",
  "eg11/dfffeffffeffffffffefffefedfffffdg28/efffefefffffcfffffeffefffdfffffffbffffffffb7f",
  "bffeffffff7g11/7fbfffffbffadffffaffbffa7fbffaffbfff7g11/dfdffe7ffffedfaffeffafffffef7f",
  "5g17/7g11/5fffffffaf7fffefff7fefbfffffffdg13/9g15/7fcfffffbfffffffbfff8fffffff7g17/bff",
  "fbffbg14/bfffffbf3f7fbfbg11/bfffbg21/7f7f3fffff7fffffbfff7"]

/-- Packed bitset 74 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask74 : Nat := sunMask% [
  "g240/ag35/bbg46/bg16/dg11/efbfffdg13/7fff4fffffff7fff7fffff7g13/7fffff7g15/cf7ffffffff",
  "f7g13/7g15/eg126/affffffffdg17/7g11/dffag14/7fffffdffeffffffffdg14/ag14/7g31/cg11/efff",
  "ffffffdfffffffeg27/dfffffffdg35/dg17/6g11/6g23/efffffeg23/7g29/efffff5g27/7g45/7f5ffff",
  "fff7g25/3g10/bg11/bbg11/bfffffffff7bg18/bg17/bffffbffffdbg16/5fffff7fffffffbfffdffffff",
  "f7fffeb3fff6g11/6g17/efffffefffffeg13/3g15/eg13/7fff6f7g10/ag11/eg18/bffffbbg28/eg17/b",
  "fffffeg158/5g15/7f7fffffffff7f5g15/7g13/dfff7f7g27/7fdf7g11/7affffff7g23/bg16/effffff3",
  "f7ffeg12/7f5ffbg20/7fffffffff7g17/7f5fffffffdg21/5g15/7f7f7fbfdffbffdfdf3f5g23/7f7f3g1",
  "6/affffeg30/bffdffag10/effffffeffdg11/dfffffffdffffffaffffffffdfefffdfefffffeg271/7f7f",
  "fffffffbbg13/7fff7fffffbg22/bfffffbg12/7f5fff3g15/effffffb3fff7fffffff7fff6fbffffbffff",
  "fbffffeg25/3ffffbffff7g23/6fffffffbg16/affffcg41/eeg10/cffffffbffffdffffffag10/eg18/bf",
  "fffff7fffff3g11/bfffff7g23/3fff7g30/bg10/7fffffff3g19/dg25/7bffdffefffffeffffefffffeef",
  "fdffeffffcg33/df6g11/5fffffeg11/6g11/6g29/6g23/7g73/bg21/efbg11/7g15/eg13/bfffef7fffef",
  "bg21/eg30/effffeg12/effffefffdg53/dfeg15/7g11/7g35/5g23/7fdfff7fffffffeg13/7f5g17/7g11",
  "/5fffffffef7fffefffffefbg11/7f5fffffffdg15/5fcfffffefffffffbg29/bg23/7g11/bg11/bg25/7f",
  "7f3fffff7g10/"]

/-- Packed bitset 75 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask75 : Nat := sunMask% [
  "g12/e3ffffeafffff3fffff3g11/affffe2fffffaffffeag11/3g11/bffffeag11/afffff7fffffag124/e",
  "ffffeg12/eafefefafffefffffffbg10/eafcg14/effffdfffffffbfffdfbffffeg10/cfffffefffcfcfbf",
  "cg13/7f3fff4fbfffef7fff7fbfff7f3fffffbfffcf3fffff3fff7g11/cf3fffff3fff7fffff7fbfffffff",
  "ff7fbfffdf3fff4fbg124/effffffffcfff3fffffffefffff7ff7bfffffbfdffeafeff73fdfffff7fffbff",
  "ffeffefffbfcfffbfffffbffffeafefffffefff2fffff3fcfffafefffffffeg11/cfffffffefffeg17/cff",
  "fffffeg17/efdfffffffdg15/dfdg15/dfdg17/eg11/6fffff7g17/6fffff6g23/7fffff7g17/5fffff4ff",
  "fff5fffffffbf7f7g13/3f7f7g13/bg11/3g28/73fff7fbg17/3fdf7fff7g37/7g47/dg17/dfffff5fffff",
  "dfffffdfffffef6fff6f6fff4g11/6g13/afffc7ffffff6fff6feg11/2fffff3fffffffffeg13/2fff4f7g",
  "10/eg11/eeffffeafefffffffffbfffffbfffffbffffeffefffafefffeffffeffffffeg11/bffffeeg17/b",
  "feg137/5f7g13/7f7f7fffffff7f5fffffffff7f5fff7g13/dfff7f7ffffffff77fff7g13/7fff7f7fdf7f",
  "ff7f7effffff3fffee7fffcfffefffffffffbfffff7fdffffffffeffcfef3f6feebg11/7f4fff3g11/bfff",
  "ffff5fcfbfffcf7fcfdfffffdfffffff2f4fffefffffag19/5g15/6f6fffafffffffcfff2f4ffffffff72f",
  "efffbfffffff4fff2fffffffcfffaf4ffeffffeg15/efeg15/dffeffefffffefefffefeeg10/dfffdfffff",
  "ffdffffffeffefffffcfefffffcfffefeg253/bg17/3f7fffffffffbfdffffffff7ff7fff7fffffbg11/bf",
  "5fff3ffff73fffffbfffffffdfff3fffff3g17/3ffffe3ffffebfffff7g16/eg30/3fffff3fffff3fffffb",
  "g23/bg16/effffceg40/eeg10/cg11/dffffffeg10/efffffcfffffdfffffdfffffff7f7f7f7fff5ffffff",
  "fff7f777g17/7f5f7f7f7f7g15/5g23/7f7fffffdf7fdf7ffffffeffffefffdf6g18/73fff7fffdffeffff",
  "c6ffcf6fffefeefffffeffffcg31/3fff6f3fff7fbfcf5fffffefffff6g11/efffff6g23/7fffff6g47/eg",
  "17/efbfffefffffffbfffeg13/bfffffbfffcfffffffbfffeg11/cf7fffff7fff5fbfff6fbg11/3fff4f7f",
  "ffffbfffffffffeffffffe6fff6fefffefff7f777fffff7g10/66fff6fef6ffffffffeffffff6f4g33/7fc",
  "fffefff7fffffffffcf6fffff7g12/7ffff7g12/effcfffffff7efffffeffcfcfff5fffffff5ffffffeffe",
  "fffff7f5fffffffffcfcfffffdeffffff2f4fffffff5fffffffff6f7fffffffff5fffafffd63fff7ffffff",
  "eaffffeffffff7f5ff7ffff5f2fffffffefffff4f5fffffdfffffffaf4g21/afefffafefffffffff3fffff",
  "bfffff2fff7fffffffafffffffefffag11/6fff7fffefffff6f7f2fffff3fef7ffffff"]

/-- Packed bitset 76 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask76 : Nat := sunMask% [
  "g12/eg12/3fffff7g11/affffe7g10/eeg11/3g11/bffffeeg11/efffff7fffffbg145/efeg77/dfffffff",
  "ffcfcfffdg13/7f3fff4fffffefffffffbfffff3fffffbfffef3g21/cf3fffff3g21/7fffffffbfffcfbg1",
  "24/effffffffdfff7fffffffefffff7g11/dffeffffff7fffffff7ffffffffeffefffffcg14/eefeg15/7f",
  "cg13/eg41/eg53/dg17/dg53/6g35/7g23/cfffff5fffffffff7f7g13/7f7g15/bg41/7fff7g19/3fdg109",
  "/dfffff5fffffdfffffdfffffff7fff7g31/efffeg13/eg11/2g15/eg19/7g10/eg11/eeffffeeg11/bg11",
  "/bg17/effffeffffffeg11/bffffeeg17/bg139/5g15/7f7fffffffff7f5fffffffff7f7g21/7f7g35/dff",
  "fff7fffffffff7g23/bfffff7g19/7g15/7f5fff3g19/5fffffffff7g17/7f5fffeg25/5g17/6fffefffff",
  "ffcfff6f4g23/4fff6fffffffcfffff5ffeffffeg36/effffffffefefffeffeg14/dg14/effefffffcffff",
  "fffdfffffeg271/7f7g23/7g23/7fff3fffff7g17/7fffff3g23/3ffffebfffff7g47/3fffffbfffff3g29",
  "/bg16/effffceg41/eg10/cg18/eg10/efffffdg23/7fffff5g35/7g47/7fffffdg12/effffefffdg21/3f",
  "ffffffdfffffffeeffef6fffeffefffffeffffdg31/7fff7f3fffffbfdf5fffffeg17/eg115/bg17/bffff",
  "fbg29/7g15/6g13/7fff7f7g15/effffffeefffefeg28/effffefffeg15/efcg35/efffeg13/dg41/eg23/",
  "5g17/efffff7fdfffffffffefcffffffeffffff7fdfffffffdfffffffff7g11/5fffaffffe3g10/eeffffe",
  "ffffff7f5fffffffff3g13/4fdfffffdfffffffff5g21/afefffffeg15/bfffff3fff7fffffffefffffffe",
  "fffag11/7fff7fffefffff6f7f6fffff3feffffffff"]

/-- Packed bitset 77 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask77 : Nat := sunMask% [
  "g13/3ffffeafffffbfffff7g11/afffff7g10/eeg11/3g16/eeg11/efffff7fffffbg145/efeg83/efffcf",
  "cfffcg13/7f3fff4fffffefffffffbfffff3fffffffffcf3g21/cf3fffff3g21/7fffffdf3fff4fbg124/e",
  "ffffffffdfff3fffffffeg15/bfdfffbfffff7fdfffff7ffffffffeffefffffcfffffffffbffffeeffffff",
  "fefffffffff3fcfffbfffffffffeg41/cg25/eg99/7g35/7g23/4fffff5fffffffbg17/bg17/bg65/7fdf7",
  "fff7g109/5g11/dg43/afffcg13/eg11/ag15/eg49/ag11/bg11/bg17/eg11/eg11/bfffffeg19/eg137/5",
  "f7g25/7f5fffffffff7f5g21/7f7fffffffff7fff7g21/df7g13/3fffffffffdg13/bfffff7g35/7fffff3",
  "g27/df7fffdfffffdfffffff7f5g29/5g17/6fffefffffffcfff6f4g23/6fff6fffffffcfffef4ffeffffe",
  "g15/efeg33/effeg10/dfffdg14/effffffffcfffffffcfffffeg373/3fffff3ffffebg53/3g11/3g29/bg",
  "16/effffeeg41/eg10/cg18/eg10/eg11/dg15/7f7fffff5g35/7fff7g17/5g31/dfffff7ffffffeffffef",
  "ffdg29/dfffffffefffdf7fffeffeg42/7fff6f3fffffbfcf7fffffefffff7g11/eg29/7g73/bg11/bg17/",
  "bfffffffffeg41/6g17/6g17/effffffeefffefefffeg33/eg15/efdg35/cfffeg13/df7fffff7g33/dg17",
  "/dfdfffdg25/7fffffffffefcg13/3fdfffffff5g21/7g13/7g19/7f5fffffffff3g13/5f7fffffdffffff",
  "fffdg21/afefffbfeg21/3g11/efffffffefffag11/6fff7fffffffff6f7f6fffff3fef7ffffff"]

/-- Packed bitset 78 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask78 : Nat := sunMask% [
  "g25/3fffff3g17/3fffffbfffffbg23/bfffffbg11/bfffff7fffffbg124/eg36/bg10/ebg35/bg15/dg11",
  "/cfbg17/3fff4fffffff7fff7fbfff7f3fffffffffef3fffff3fff7g11/cf3fffff3fffffffff7fbg21/4f",
  "bg124/effffffffdg17/7g11/dffeg14/7ffffffffeffefffffcg14/effeg43/cg11/eg17/eg27/dffffff",
  "fdg53/eg11/6g23/6fffffeg23/7fffff7g17/dfffffcfffff5g27/7f7g25/bg35/bg17/3g93/dg17/dfff",
  "ff5fffffdfffffdfffffff7fff7f7fff6g11/6g17/eg11/eg13/3fffff3fffffffffeg13/7fff4f7g10/eg",
  "11/eg18/bfffffbg17/bfeffffffffeg18/bffffeg158/5f7g15/7g11/5g15/7g13/dfff7f7g13/7g13/7f",
  "ff7f7fffffffff7effffff7g23/bfffff7g10/effefff3f6ffeg12/7f4fff3g11/bfffffff7fffffffff7g",
  "17/7f5g29/5g15/7f7g11/dfff7f5fffffffff7g13/7fff7g16/effffeg36/effffffffefefffeffeg14/d",
  "g14/effefffffcfffffffcfffffeg271/7f7fffffffffbfdg11/7fff7fffffbg13/5fff3fffff3g13/dfff",
  "3fffff3g23/3g59/3fffff3fffff3fffffbg23/bg16/effffeg41/eeg10/cg11/dffffffeg10/efffffdg1",
  "1/dfffffff7f7f7f7fff5g13/7g19/7f7f7f7f7g15/7g23/7f7fffffdf7fff7ffffffeffffefffdg25/7ff",
  "fdffeffffeeffef6fffffeefffffeffffcg35/6fffff7fffff5fffffeg23/6g29/eg97/bg21/eg13/7g11/",
  "bfffeg13/3fffef7fffffbg16/effffeg30/effffefffeffffffffeffffffffcg53/dg65/5g23/7fdg11/c",
  "g13/7f5fffffffdfffffffff7g11/5fffffffff7g11/bg11/7f5fffffffdf3fffffffefffff4fdfffffdff",
  "fffffbg29/bg11/3g11/3g19/efffbg11/7fff7fffefffff6f7f3fffff7fff7ffffff"]

/-- Packed bitset 79 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask79 : Nat := sunMask% [
  "g25/3fffff3g17/3g10/eeg28/eag11/afffff7fffffag149/bfffefffffffbg11/bg35/bg27/cfbg21/4g",
  "13/bfff7f3fffffffffcf3fffffffff7g11/cf3fffff3fffffffff7fbg21/4fbg124/effffffffdg17/7g1",
  "1/dfffffefffffdfffff7ffffffffeffefffffcg14/effeg55/eg17/cg27/dg97/7fffff6g29/7g17/dfff",
  "ffcfffff5g25/bg201/5g11/dfffffef7fffffffff6g11/6g17/eg11/6feg11/2fffff7fffffffffeg13/2",
  "fff6f7g47/bg23/eg11/eg11/bfffffeg157/5g17/7g11/5g33/7f7ffffffff7ffff7g13/7fff7f7ffffff",
  "f7f7fffffff7g23/bfffff7g35/7fffff3g29/7g17/7f5g29/5g17/6fffefffffffcfff6f4ffffffff77fe",
  "g11/6fff6g11/ef6ffeffffeg39/eg11/effeg14/dg14/effefffffcfffffffcfffffeg271/3f7g20/7ff7",
  "g23/5fff3ffff73g13/dfff3fffff3g17/7g65/3g11/3fffffbg23/bg16/effffeg42/eg10/cg18/eg10/e",
  "g11/dfffffdfffffff7f7fffffff5g13/7g19/7f7fff7f7g15/7g23/7f7fffffdf7fff7ffffffeffffefff",
  "dg20/7ffff7fffdfffffffe7ffdf7fffffeefffffeffffeg35/6fffffffffcf7fffffeg23/6g29/eg65/eg",
  "31/bg21/eg25/bg17/bfffeg17/effffffeffff6fffffffff7f777fffff7g19/6g15/efdg33/7fffffefff",
  "7fffffffffdfffffff7g41/7eg14/dg25/7g11/cfffffdfffffff7f5fffffffdg21/7g33/7f5fffffffff3",
  "g13/5fffffffdfffffffbfdg27/bfefffffffff3g11/3g11/efffffffefffag11/7fff7fffefffff6f7f2g",
  "16/"]

/-- Packed bitset 80 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask80 : Nat := sunMask% [
  "g240/affffbg24/efffffbfbfffffffffefffffbf77g25/2bfbffbg18/bffffaff9ff5g14/5ffcffffffff",
  "efffef6ff6ffffffffdffdeffff7g12/efdffcfffff7ef6ffeef7ffeffdffdffefffffffffeffffeff6ff6",
  "g125/bfffdg26/bffdffaffffefffffbaf77f2ff9dffffbffaffbdfbef1ff2fff7fbafb7f7ffbffebf77ff",
  "afdfffffbffafffffbffffffffbffcffffffffbffafffffffffdffff9ffcg11/eg20/bff8g26/dffaff9ff",
  "9g14/bffeg11/6g14/9ffdfffff6ffeffeffefffff8ffffffff7ffafffffbffffffffdffeffdffcff6ffef",
  "feff8ff4g11/eg14/e7g14/affffdfffff6g20/a5ffef5ff6ffffffefdff5ffeffcffffffaf4fffff8ff8b",
  "g11/bffff9g11/bff3ff7bg17/bfffffff9g15/bfdff9bffffbffffffffbffdff5ff7ffdfffff9ff9g11/e",
  "bfbffaffffffffaff6ffffffbfffffff8ff8fffff2bfeffaffffffffeff8ffaff3ffafffffbffag11/cbfe",
  "ff2bfcfffffag12/dg16/afffefbfffbfbfffffdfffffffffag11/effdg14/bfbfffefdg11/efffffeffff",
  "fcfffbffffbfffffeg24/bfffffaffff8g11/bg17/7fffffeeg10/1fffffcbffff2ag10/0fffffffff5g16",
  "/e7g11/5g14/ef6g11/cdfeffe7ffffffffeffffeefcff7ffffffff6df6efcfffffcff6fffffffff7g22/7",
  "g11/dfffeg11/efbg12/5ffef7fffff37ffff9g17/5fffff9g12/5ffffdg24/5ffff9ffdfffffffff7f3ff",
  "9dffbf9df9fff5f3ff9ff1bff7ffbff7f9ffbfffbfdff3bffffbffffffaffffag23/2efaffebfbfffafeff",
  "fefffffaf6fffef8fffafaffafffff3ef9ff8ffffffaffff9ffffffffcffeaf4ffafffff8g252/bf3ffbff",
  "fffffff7ffffffffbffdg11/7fbffffffffdg15/bfbfffbfb7ffbf9dffffbdfdbfdfffbf5ffbff7fffbfff",
  "faffffffbfbg11/aff6fffffebfbfffbfbffag18/bfffffffeg11/bfffffbfffffffffbfeffaffeffaffag",
  "15/ef9g15/eg16/9ffffffefeffeef9fffffafffffaffbef8ff9ffffffef8fffffaffcffdfffeffffeff8f",
  "ffaffffafffffeg14/affaeffffeg18/bg19/affbeffffaffffffafaffbfffffeffeffebffffbffffffeff",
  "ffefffdg20/ef7ffffffdffefeffeeffff6affffaffffffeffff8g11/0ffffffeffdf5ffffffbffff2ff7f",
  "fbff2ff0g14/3ffeg11/2ffffffffbfffffeg11/effeffffffffaffbffaff3ff7ff3g11/7g14/7ffbffaff",
  "ag120/eg16/efffffffff7f6efeg11/dfffeffff6eff7ffffcfffefedfefff5g14/eff7f7g12/efcfffffc",
  "ff6effffefffdffbf3ffbffffffffb7fbefeffebff7ffffffffeffffabfffffefadffeffffbffa7fbbf2ff",
  "beff7ffbffdf9fffdfdff67ffefeffaffeff8fffffefff5g16/b7g11/5ffffaff8fffffefff7feg15/5fff",
  "f2ff9ff3ffffffffbfffdfcffeffag11/8g29/bffbff7fff7ffffbffbfffff3fff7f3g17/bg17/bg24/"]

/-- Packed bitset 81 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask81 : Nat := sunMask% [
  "g245/bg32/bg44/affbffbg23/aff9ff5g14/dffcg14/eg11/dg23/dffdfffff7ffeffefffffeffdffdffe",
  "g14/effeff7g159/dg13/bfff7f3ff9dffffbffbffbffbff9ff3fff7fbffb7f7fffffffff7ffffdfffffff",
  "fbfffffbg11/cffffffffbg12/dfffffffeg11/eg20/bff8g26/dffaff9ff9g14/bffeg11/6g14/9ffffff",
  "ff6ffeffeffefffff8ffffffff7ffafffffbffffffffdffeffdffcffeffeffeff8ff4g27/7g25/7g20/b5f",
  "fffdff7ffffffffdff5g14/dfffffbg35/bg29/dg17/dg17/bfffffdfffffdfffff9g14/effbffafffffff",
  "faff6g14/affafffff2ffeffag11/9ffaff3ffffffffbffag17/3ffcfffffag29/afffffbfffffbfffffdg",
  "41/bfffffdg11/efffffefffffcg80/7g23/dfffff7g11/5fffffffff5g29/5g16/eg11/cdffffe7g13/ef",
  "fcff7ffffffffedf6ffcfffffcff6g86/bfffff9g17/dfffff9g12/5g29/5ffff9g12/7f3ff9dfffffff9f",
  "ff5f3ff9ff7fff7fffff7f9ffbfffffdff3fffffbg11/eg26/affeffbfffffeg11/efffff8fffffbg14/eg",
  "20/cffeffcffeg371/effffffffbg11/effeffffffffbffffffffbg38/bg17/effaffffffffbg59/efffff",
  "9fffffafffffefffff8ff9ffffffff9fffffaffeffdg11/8ffffffffbfffffeg14/affag44/affbfffffef",
  "fffffffaffbfffffeffeffefffffbg59/6fffffag11/bg11/6g11/7g11/6fffffbfffff2g14/bffeg11/ef",
  "fffffffbfffffeg26/bffaffbg35/bffaffag137/eg14/eg11/dg17/cfffffedfffffdg34/efffffeg12/d",
  "ffffbffbffffffffb7fbffeffefff7g13/bffffffffadg10/a7fbffaffbfff7fffffdfffffdfdffe7ffffe",
  "ffaffeff8fffffefff5g29/5fffffffefffffefff7feg15/5g19/bfffffcg17/8g29/bffbg11/bffffffff",
  "3fff7fbg17/bg42/"]

/-- Packed bitset 82 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask82 : Nat := sunMask% [
  "g240/affffbg30/bfbg44/abfbffbg18/bffffaff9ffdg17/cg17/7g32/dffcffffffffeffffffffeg23/e",
  "g135/dg26/bffdffag14/7ffff9dffffbfffffbfffff9fffffffffafbfffffbffffff7ffafdfffffbg17/b",
  "ffcffffffffbffefffffffffdfffffffeg11/eg23/8g26/dffaffbffbg14/bffeg11/6g23/7ffeffefffff",
  "fff8g11/afffffbg14/dffdfffffeffeff8ff4g42/bg31/bfffffdg29/dfffffbfffbg11/bg19/bfffbg25",
  "/dg15/bfdfffbg13/bfffffdfffffdfffffdg14/ebfbffaffffffffeff6g17/affffffffeffag11/dffaff",
  "fffafffffbffag17/6bfcg35/afffffbfffbfbg27/effdg14/bfbfffeg19/efffffeg39/bfffffbg65/ag2",
  "0/5g17/7g11/5g28/ddfffff7g29/df7ffdfffffdff7g48/eg11/eg14/5ffefffffffbfffffbg17/dfffff",
  "dg12/5g29/5g17/7f3ffbdffbffdf9fff5ffffbffdg11/bffbfffffffffbffffbffffffaffffeg30/bffff",
  "fag13/efffefcg20/cffffffag13/dffeffcffeg371/effffffbfbg11/eff6ffffffbfbfffbffffag38/bg",
  "20/ag24/ef9g41/efffef9fffffefffffefffef8ff9ffffffefag11/dfffefffffff8fffbffffbfffffeg1",
  "7/eg44/ag15/afeffbg11/ebffffbffffffeffffefffdg29/dffefffffeffff6fffffaffffffeffffcg35/",
  "6fffffbfffff0g14/bffeg11/6ffffffffbg29/effbffaffffffff7g156/eg16/eg30/eg13/efffefeffef",
  "ffdg14/eg17/efefffffcg12/dffbffffbffffffffb7ffffffffbff7ffffffffeffffbffffffefadffefff",
  "fbffe7ffffaffbefffffbg10/dfff7ffefeffaffeff8fffffffff5g29/5fffffffafffffefff7g17/5ffff",
  "fff9g11/bfffdfdfffffag11/8g32/bg20/3g66/"]

/-- Packed bitset 83 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask83 : Nat := sunMask% [
  "g245/bg32/bg44/ag29/aff9ffdg17/cg14/6g44/7ff6ffeffffffffdffdg17/eff6ff7g173/bfffff2ffd",
  "fffffbffbffbffbff1ff2ffffffffbff7ffffffff7fffffdffffffffafffffbg33/dg19/eg23/8g29/afff",
  "ffbg14/bffeg35/7ffeffeffefffff8ffffffff7ffag14/dfffffdffdff7ffeffeff8ff4g11/eg14/eg26/",
  "eg20/affffffffeg26/efffffaff8g32/3g47/dg23/7fffffdg20/effbffaffffffffag29/effag11/9ffa",
  "ff3ffag26/3ffcfffffag29/afffffbg59/dg17/efffffeg86/eg17/dg17/dfffffffff5g29/5g16/6g11/",
  "cdffffeg14/effcff7ffffffff6dffffcfffffcff6g86/7g29/bg12/5g29/5g17/7f3g11/9fffff3ff9ff1",
  "g11/9ffbfffffdff3fffffbg11/eg26/effeg20/6fffffcfffffeffffffff7ffdffeg26/cffefffffeg365",
  "/effffffffbg11/ag11/bg35/eg29/effaffeffaffag65/dfffffafffffefffff8ff9ffffffff9fffffbff",
  "fffdg11/8ffffffffafffffeg14/affffffffeg38/affbfffffaffffffffaffbg11/efffffbg59/6fffffa",
  "g23/6g11/7g11/6fffffbff2ff2g14/bffeg20/bg29/affbffaffbg35/bffaffag137/eg14/eg29/efffff",
  "edg40/eg18/dfffffffbfffffffff7fffffffefff7g13/ag23/bfffffbfffffffffdf9fffffdfff7ffffff",
  "fafffff8fffffefff5g16/bg12/5g17/7feg20/2fffff7ffffffffbfffffdffeg14/8g32/bff7g17/3fff7",
  "f3g17/bg42/"]

/-- Packed bitset 84 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask84 : Nat := sunMask% [
  "g245/bg77/ag29/affdffdg17/cg29/dg32/eg32/efffff7g182/bfffffbfffffbg17/bfffffbg17/bg20/",
  "cg21/dg19/eg23/cg26/dffeg20/bffeg29/dfffff7ffeffeffefffffag11/ag20/dffdff7ffeffeff8ff4",
  "g47/dg26/bfffffdg29/dfffff9ff9g32/bg47/dg23/dfffffdg23/bffaffffffffag20/cffffffffeffag",
  "14/afffffaffffffffeg17/3ffcg35/afffffbfffffbg30/dg40/efffffcg50/dg11/bg41/dfffffbg11/9",
  "fffffffff5g17/7g11/5g29/dfffff7g29/df7ffdfffffdff7g75/7g16/bg36/5g29/5g19/3ffbdffffbff",
  "bfff5ffffbff5g11/bffbg14/bg11/eg50/efffffcg17/dffeg26/cffeg380/bg11/ag11/bffffffffeg59",
  "/affeffag53/dg20/afffffafffff8ff9ffffffffafffffbffdffdg11/8ffffffffafffffeg14/eg47/ag1",
  "7/affbg11/efffffbg11/efffdg29/dg13/6fffffag35/7g17/bfffff0g14/bffeg20/bg29/affbffag20/",
  "7g161/efffffffff7g25/7ffffffffefffffeffffff5g17/7f7g14/cfffffeg12/dfffffffbfffffffff7g",
  "11/7g13/bfffffffffdfffffffbfff7fffffffbg17/dfff7fffffffafffff8fffffffff5g29/5fffffffcg",
  "27/5fffffff9g11/bfffdfdfffffeg11/8g32/bff7g17/3fffff3g60/"]

/-- Packed bitset 85 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask85 : Nat := sunMask% [
  "g240/eg37/37ffffffffef1cfffff7g25/affbffbg11/dg11/8ff1ffdfffffeg11/cg11/7ff7ff7fffffff",
  "fdffdff4ffffffff7g11/effffffff6fffff7ff7ffffffffeg14/4fffff7g120/6ffffffffcffff3g11/b7",
  "g11/dffefffffff1dffff77ffff9fffefbeffffbcff7fdfffffbfffefb6ffffbfffff77ffefdfffffbg17/",
  "dffcg11/effffffffddg10/dffffffffeg15/dfffffffdg26/dffcg20/bffaffffffffbff6g14/9ff9ffff",
  "f2ffeff2ffafffffag11/aff3ffbff3fffffaffaffffffff1ffcff8ff8ff0fffffbg41/dg32/dg29/dffff",
  "fdff97g11/7fbg17/3g29/9g17/dg17/bfffff5fffffdg14/effffffff9ff8g11/6g14/9ff8g11/ag14/bf",
  "ffffbfffffbffag17/0ffdfffffffffeg31/bfffffbdffffffffefecfffffeffffffffeffdfffffdg10/bf",
  "ffeg14/effefefffffefff7g13/3g23/3fffeffffbffffffff6ff3ffbg11/efffff6g11/aff3ffeffbffff",
  "f76f7fffffefff7ffffffff5g17/7f7fffffffff5g16/7g12/dfffff7ffffffff7f7ff7g14/7df77fdffff",
  "fdff7eg11/ef5g12/effff7fffff7fffffffffeffcffffffffeg14/4ffefffffff3effffbffffff7g10/5f",
  "ffffdg12/5fffffffdg14/3ff3ff75g17/7f3ffbfffffbdfbfff5fffffffdg11/bfff7f3ff7fffff7ff1ff",
  "ffffeffffeg36/efefffefeefeffffffefcg12/dffefdg17/ecffffdcfcefcffcg258/7f7g12/7ff7fffff",
  "ffddg11/5g10/dg12/7ffff7fff7f7g12/dffffddff7fffffff7g17/bffbffffffffaff6fffffbffbfffef",
  "affaeg29/efeff7ffbg11/eff6fffffaffeffag18/ef9g32/bff8fffffefffefdfffffefffffafffef8ffd",
  "ffffffefaffffffff8ffdffdefcff8ff8ff8fffffbfff6fefffff8fffffffffefeg18/7f35f1fff7f3g14/",
  "b7g14/efaefffff6f2ff77fd7ffff1ffffff6ffffefffdfeg18/7ffffffffdffeffff86ffcf4fffffaefff",
  "ffeffeg25/7fffffffffcf27ffff3fffff0fffffaffffffff3ffeg11/6ffbffbff7fffffefffffbfffffef",
  "faffafffffaffbffafffff7ff7ffffffffbff7g14/7g129/eg16/efffffffff7f7g14/dfffefc6f6ffe6ff",
  "ffefffefeffefff4g17/6f7g12/efcfffffcg12/dfefffffbfffffffff7f7fffffbfff7ffffffffeffff9f",
  "ffffbefffffeffffafff5fffffff37ffff7fff7fffff7f9fff7ffeffff8fffff8fffffffff4fffffff8fff",
  "ffffffefefffffffff7g13/cfff6g17/5fffffff9fffffffff6fafff4f8fffef8g11/ag11/eg15/efeff3f",
  "f3g14/37fag15/efffffeg10/3ff6fffefafff6f7ff7fffff7ff7ffffff"]

/-- Packed bitset 86 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask86 : Nat := sunMask% [
  "g240/eg38/7ffffffffeffffffff7g25/afffffbg23/afffffdg17/cg11/7fffff7ffffffffdffdffeg20/",
  "effffffffeg17/eg14/6g135/dg29/dffefffffffbffffff7ffff9fffffbfffffbdff7fdfffffffffefbff",
  "fffbffffff7ffefdfffffbg17/dffcg11/eg29/eg23/dg26/dffeg20/bffeffffffffbff6g14/9ffdfffff",
  "7ffeffeffffffffag11/aff7ffbg11/affffffff5ffeffeff8ff4g47/dg32/dg29/dg21/7fbg17/bg65/bg",
  "35/bffag11/6g14/9ff8g11/ag14/bfffffbfffffbffag17/4ffdg47/bfffffffffefeg15/eg19/bfffeg1",
  "9/eg138/5g17/7f7fffffffff5g29/dfffff7g29/df77fdfffffdff7eg47/eg11/eg14/5ffefffffffbfff",
  "ffbffffff7g10/dfffffdg12/5fffffffdg21/5g17/7f3fffffffffdfbfff5fffffffdg11/bfff7f7g11/3",
  "ffffffeffffeg36/efefffefeffeffffffefcg12/dffefdg17/edffffffffefcffeg258/7g14/7ff7fffff",
  "fffdg11/7g10/dg21/7g14/dfffffdg28/bg23/bfffefag33/efefffffbg45/ef9g32/bffafffffefffefd",
  "fffffefffffafffef8fffffffffefaffffffffcfffffdefeffeff8ffdfffffbg44/bffbfffffbg14/bg38/",
  "bffffffeffffefffdg20/7ffffffffdffeffffe6ffff6fffffaefffffeg38/dff7ffff3fffff0fffffafff",
  "fffffbg14/6ffbg11/efffffbfffffeffaffafffffeffbffag17/bg164/efffffffff7f7g14/dfffefeff6",
  "ffe7ffffffffefeffffff5g32/efcfffffcg12/dfefffffbg30/effffbfffffbefffffeffffbfff5ffffff",
  "f37g16/dfff7ffeffffefffff8fffffffff5g29/7g35/5fffffff9g11/bfff5fdfffff9g11/bg32/bg17/b",
  "ffbg32/bffffffffbfffff7g11/7ffffff"]

/-- Packed bitset 87 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask87 : Nat := sunMask% [
  "g240/eg47/eg40/bg23/8g23/cg17/7g11/dg11/7g11/eg17/7g23/4fffff7g120/6ffffffffdg17/7g11/",
  "dffeffffffffdfffff7ffffffffeffefffffcg14/effeg14/eg28/cg11/eg29/eg77/bg11/6g23/2fffff2",
  "g29/3fffffbg11/1fffff8fffff1g47/dg84/7g112/eg11/ag11/6g17/ag11/ag29/ag17/ag63/efffffeg",
  "182/7ffffffff5g17/7g11/5g35/7g31/7g11/7g12/eg35/eg11/eg68/5g29/5g17/7g11/dfffff7g23/7g",
  "20/effffeg36/efffffeffefeffffffeg14/dg23/cffffffffeffffcg273/7ff7ffffffffdg11/7g23/7ff",
  "ffffff7g14/dg62/eg89/eg47/eg29/eg17/effff8fffff9fffffbfff7fffffff9g30/7ff7f3fff7f3g15/",
  "7g23/7fffffffd7ffff3ffffffeffffefffdg20/7ffffffffdffeffffa6ffcf6fffffaefffffeffeg38/7f",
  "fffbfffff7fffffag23/6g29/ag197/efffffffff7f7g27/6g17/cg17/eg35/dfffffffbg30/effffbffff",
  "fbefffffeffffag41/cfffff9fffffffff5fffffff9g21/7g35/5g19/bfff5fffffff9g39/eg23/7g17/eg",
  "19/7fffefbg24/"]

/-- Packed bitset 88 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask88 : Nat := sunMask% [
  "g240/eg38/7ffffffffeffdfffff7g25/afffffbg23/affdffdfffffeg11/cg29/dg23/effffffffeg32/e",
  "fffff7g129/dg29/dffeffffffffdg16/bfffffbfff7fdfffffbfffefffffffbfffffffffefdfffffbg17/",
  "dffcg21/dg19/eg23/dg26/dffeg20/bffeg29/dfffff7ffeffeffefffffag11/aff7ffbffffffffeg11/5",
  "ffeffeff8ff4g47/dg32/dg29/dfffffdff9g32/bg29/bg17/dg23/dfffffdg14/effffffffbffag29/8g1",
  "1/ag14/bfffffbfffffbffag17/8ffdg47/bdffffffffeffdg14/effdg16/bfffeg19/efffffeg41/bfffe",
  "ffffbg11/bg48/eg20/5g17/7g11/5g29/dfffff7g29/df7ffdfffffdff7g48/eg11/eg14/7ffefffffffb",
  "fffffbg36/5g29/5g17/7f3ffbfffffbffbfff7fffffffdg11/bg17/3ffffffeffffeg36/efffffeg11/ef",
  "cg15/efdg29/cffeg258/7g14/7ff7ffffffffdg11/7g10/dg21/7g14/dffffdfff7g25/bffbffffffffag",
  "11/bffffffffag32/eff7ffbg20/affeffag18/ef9g32/bffffffffeg11/efffffafffef8fffffffffefag",
  "11/dffdefeffeff8ffffffffbfffffeg41/bfffffbg14/bg15/efag20/bffffffeffffefffdg20/7g17/ef",
  "fdfcfffffaefffffeg41/7ffff3fffff6g14/bg17/bg29/afffffaffbffaffffffff7g156/eg16/effffff",
  "fff7g28/e7g10/effefff5g32/efcfffffeg12/dfefffffbfffffffff7g11/7ffffffffeffff9fffffbeff",
  "fffeffffbg11/37g20/7ffeffffafffff8fffffffff5g29/7g13/cfff7g17/5fffffff9g11/afffdffffff",
  "fcg11/ag11/eg20/bff7g15/7fag41/eg24/"]

/-- Packed bitset 89 in the quad geo6r02neg z certificate. -/
noncomputable def certificateQuadGeo6R02NegZMask89 : Nat := sunMask% [
  "g240/eg47/eg40/bg23/afffffdg17/cg29/dg23/eg41/efffff7g129/dg29/dffeffffffffdg17/efffff",
  "cg14/effeg14/eg28/cg41/eg113/7fffff6g35/eg11/5fffffefffff5g47/dg71/9g125/eg11/ag29/ag1",
  "1/ag29/bg17/ag51/dg11/cfffffeg11/dg35/eg56/effffbg11/bg48/eg20/5g17/7g11/5g65/df7g11/7",
  "g48/eg11/eg68/5fffffffdg17/3fff5g17/7f3fffffffffdfbfff7g19/bg17/3ffffffeffffeg36/effff",
  "feffefeffffffeg14/dg23/dg13/eg258/7g14/7ff7ffffffffdg11/7g47/dfffffdff7g53/eg89/eg34/b",
  "g42/eg17/effffefffffdg51/dfbfffffbg53/bffffffeffffefffdg20/7g11/effffaeffcfefffffaefff",
  "ffeffeg35/dff7ffffbfffff7g257/efffffffff7g29/6g17/4g17/eg35/dfffffffbg17/bg12/effff9ff",
  "fffbefffffeffffag12/7g23/effffafffff9fffffffff5g17/eg11/7g13/dfffeg17/5g17/efbfffdffff",
  "fef9g39/efffffff3g15/7g17/efffffeg13/efffefeg24/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R02NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R02NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R02NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R02NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R02NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R02NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R02NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R02NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R02NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R02NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R02NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R02NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R02NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R02NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R02NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R02NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R02NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R02NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R02NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R02NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R02NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R02NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R02NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R02NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R02NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R02NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R02NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R02NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R02NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R02NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R02NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R02NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R02NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R02NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R02NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R02NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R02NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R02NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R02NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R02NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R02NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R02NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R02NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R02NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R02NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R02NegZMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R02NegZMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R02NegZMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R02NegZMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R02NegZMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R02NegZMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R02NegZMask51
private noncomputable def m49c0 : Nat := certificateQuadGeo6R02NegZMask52
private noncomputable def m50 : Nat := certificateQuadGeo6R02NegZMask53
private noncomputable def m51 : Nat := certificateQuadGeo6R02NegZMask54
private noncomputable def m52 : Nat := certificateQuadGeo6R02NegZMask55
private noncomputable def m53 : Nat := certificateQuadGeo6R02NegZMask56
private noncomputable def m54 : Nat := certificateQuadGeo6R02NegZMask57
private noncomputable def m55 : Nat := certificateQuadGeo6R02NegZMask58
private noncomputable def m56 : Nat := certificateQuadGeo6R02NegZMask59
private noncomputable def m57 : Nat := certificateQuadGeo6R02NegZMask60
private noncomputable def m58 : Nat := certificateQuadGeo6R02NegZMask61
private noncomputable def m59 : Nat := certificateQuadGeo6R02NegZMask62
private noncomputable def m60 : Nat := certificateQuadGeo6R02NegZMask63
private noncomputable def m61 : Nat := certificateQuadGeo6R02NegZMask64
private noncomputable def m62 : Nat := certificateQuadGeo6R02NegZMask65
private noncomputable def m63 : Nat := certificateQuadGeo6R02NegZMask66
private noncomputable def m64 : Nat := certificateQuadGeo6R02NegZMask67
private noncomputable def m64c0 : Nat := certificateQuadGeo6R02NegZMask68
private noncomputable def m65 : Nat := certificateQuadGeo6R02NegZMask69
private noncomputable def m65c0 : Nat := certificateQuadGeo6R02NegZMask70
private noncomputable def m66 : Nat := certificateQuadGeo6R02NegZMask71
private noncomputable def m67 : Nat := certificateQuadGeo6R02NegZMask72
private noncomputable def m68 : Nat := certificateQuadGeo6R02NegZMask73
private noncomputable def m69 : Nat := certificateQuadGeo6R02NegZMask74
private noncomputable def m70 : Nat := certificateQuadGeo6R02NegZMask75
private noncomputable def m71 : Nat := certificateQuadGeo6R02NegZMask76
private noncomputable def m72 : Nat := certificateQuadGeo6R02NegZMask77
private noncomputable def m73 : Nat := certificateQuadGeo6R02NegZMask78
private noncomputable def m74 : Nat := certificateQuadGeo6R02NegZMask79
private noncomputable def m75 : Nat := certificateQuadGeo6R02NegZMask80
private noncomputable def m76 : Nat := certificateQuadGeo6R02NegZMask81
private noncomputable def m77 : Nat := certificateQuadGeo6R02NegZMask82
private noncomputable def m78 : Nat := certificateQuadGeo6R02NegZMask83
private noncomputable def m79 : Nat := certificateQuadGeo6R02NegZMask84
private noncomputable def m80 : Nat := certificateQuadGeo6R02NegZMask85
private noncomputable def m81 : Nat := certificateQuadGeo6R02NegZMask86
private noncomputable def m82 : Nat := certificateQuadGeo6R02NegZMask87
private noncomputable def m83 : Nat := certificateQuadGeo6R02NegZMask88
private noncomputable def m84 : Nat := certificateQuadGeo6R02NegZMask89

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 22257, 75421, 50724, 27782, 143027, 50789, 48212, 40884, 50782, 108, 48163, 249193, 119890,
    33547, 54344, 119809, 9372, 80533, 412, 38381, 38276, 35310, 127146, 30012, 29891, 75808,
    27936, 9523, 22490, 242821, 76207, 302052, 158942, 9686, 37583, 49550, 90954, 265237, 246965,
    134819, 170159, 151935, 29927, 232376, 54360, 183158, 163294, 252545, 55115, 256880, 9840,
    10097, 170099, 64567, 183013, 80437, 248693, 188663, 23951, 64228, 27894, 64068, 201549,
    279054, 82186, 83627, 129511, 225020, 86062, 265253, 31392, 1201, 129460, 155296, 10718,
    213703, 23729, 120337, 206030, 261263, 49617, 258534, 183504, 38449, 160492, 185213, 230677,
    134941, 81036, 51145, 76034, 55800, 55881, 86953, 256868, 64634, 76123, 188681, 37594, 236616,
    1184, 243078, 1042, 91902, 28707, 28380, 10121, 28148, 55811, 119730, 114173, 10047, 100855,
    1413, 51161, 37944, 91925, 30056, 10869, 55900, 76838, 50992, 48444, 224960, 111566, 23708,
    23120, 219650, 27740, 91740, 134919, 104524, 23861, 109728, 76771, 159330, 1677, 248908,
    41562, 171098, 293939, 215981, 31546, 235986, 290826, 42102, 209261, 215486, 266319, 249340,
    33713, 134638, 64952, 57076, 128148, 56589, 50399, 137823, 293955, 176502, 121250, 28585,
    29117, 138219, 226464, 50464, 148039, 115301, 66922, 59005, 39535, 78612, 123133, 320552,
    152092, 66339, 331902, 123249, 252380, 225189, 68324, 24965, 195541, 284647, 77092, 4782,
    12931, 25033, 82294, 272965, 165981, 49010, 271265, 80828, 92041, 307459, 265775, 92073,
    92591, 89738, 53053, 154212, 236820, 104829, 92610, 272476, 161244, 185457, 215421, 82564,
    12121, 222341, 170579, 247072, 2337, 173382, 12225, 262141, 243302, 66529, 53317, 146957,
    243418, 172868, 261717, 32233, 297312, 191832, 42179, 188953, 220067, 134991, 197710, 235762,
    252348, 197774, 201465, 258622, 29065, 202496, 165512, 12463, 14210, 110174, 88740, 58441,
    221834, 128443, 121684, 132076, 84269, 211856, 138697, 41854, 173535, 276404, 78451, 53477,
    219856, 28622, 136296, 211372, 66230, 86436, 291029, 68178, 198046, 294992, 52115, 77619,
    81484, 82667, 270337, 24826, 284875, 290172, 14983, 123220, 67345, 251836, 206412, 166640,
    67385, 106797, 101824, 29377, 25924, 25937, 33813, 112997, 136659, 185835, 293221, 24234,
    91159, 111253, 92540, 48510, 49677, 243254, 161593, 37354, 147208, 155660, 261406, 226257,
    188865, 207056, 3301, 184909, 56257, 251524, 258420, 2428, 65356, 78116, 53339, 67623, 11192,
    23790, 241271, 56877, 85943, 2649, 83680, 54609, 163238, 65980, 223412, 65446, 152125, 166206,
    48667, 197455, 231211, 252766, 51874, 260895, 52012, 257629, 290656, 25740, 153368, 313069,
    211904, 262715, 24694, 118336, 138303, 4186, 191755, 33781, 145040, 308872, 152256, 115419,
    146061, 225169, 300144, 102773, 68342, 68409, 94238, 39739, 156013, 216137, 219914, 170533,
    51718, 137977, 119104, 161282, 65685, 171071, 189922, 66486, 65247, 65260, 155719, 56240,
    272839, 238062, 32247, 143155, 11945, 11965, 171310, 138585, 171460, 177004, 29199, 53451,
    43589, 257929, 78488, 66199, 223740, 290690, 115355, 4128, 278727, 48844, 248813, 198082,
    263013, 284633, 135358, 181858, 102566, 209387, 44061, 263119, 331905, 166993, 256400, 331920,
    49760, 300717, 197074, 313079, 265498, 329957, 308937, 295322, 87798, 87810, 331938, 201785,
    53565, 69828, 320724, 5255, 331954, 331972, 216525, 300751, 184361, 192979, 16654, 331987,
    16741, 190507, 193080, 167482, 198690, 332014, 296655, 216892, 167552]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [94699, 107602, 313427, 70499, 291437, 220586, 157172, 160008, 5681, 332017, 332045, 186671,
    248845, 84617, 257305, 332062, 5876, 204355, 163801, 332071, 257998, 300908, 52296, 244651,
    101999, 157303, 313296, 117061, 299783, 214058, 295578, 157527, 233666, 6734, 193519, 332083,
    332109, 324353, 295614, 6969, 220726, 6977, 17768, 26411, 225375, 301052, 130666, 7228,
    254401, 45674, 301130, 332113, 283423, 140584, 283442, 332132, 288032, 100195, 79330, 332152,
    95691, 72254, 298467, 285968, 124334, 7340, 297017, 7383, 306674, 168346, 230236, 132931,
    174639, 46114, 26654, 283552, 213963, 263123, 100211, 7652, 39867, 152812, 95928, 236417,
    212817, 270810, 72513, 236434, 302984, 277186, 179675, 301212, 19189, 324379, 154968, 286178,
    298679, 299952, 332164, 288272, 168608, 282180, 8284, 306136, 204976, 332187, 8351, 168691,
    290009, 296005, 298802, 19428, 265621, 8582, 283918, 301237, 301286, 134460, 19581, 194271,
    319685, 190965, 218238, 290391, 310290, 252409, 332198, 169050, 176082, 133096, 332209,
    245868, 125745, 282710, 301365, 286321, 241902, 255085, 97062, 264696, 158721, 332235, 245930,
    311687, 19992, 280983, 324569, 206139, 20024, 50526, 298960, 293763, 182678, 47227, 301402,
    97328, 221194, 294959, 141804, 221219, 279581, 47374, 134796, 301411, 187883, 332251, 313585,
    27086, 194735, 261235, 205912, 301491, 262939, 199671, 242627, 260509, 172537, 208917, 294663,
    301931, 108786, 108823, 332270, 250240, 85180, 180769, 52424, 332274, 86249, 313196, 265021,
    332297, 142557, 265070, 153898, 29670, 332315, 205554, 181059, 142598, 276107, 199965, 301541,
    276120, 191558, 322786, 248581, 205568, 301568, 297359, 313342, 229831, 332334, 142821,
    183787, 256024, 62776, 142858, 29747, 27359, 277959, 35248, 98215, 293098, 133516, 117653,
    40229, 301616, 117678, 151870, 142958, 263152, 195208, 324830, 295066, 169923, 109474, 221413]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [261378, 35271, 257021, 80207, 37830, 127018, 27488, 214797, 52751, 119871, 91427, 100696,
    91482, 27524, 100779, 205, 91358, 109571, 34225, 119963, 98415, 170075, 155140, 63371, 219441,
    104164, 75605, 27963, 22567, 22655, 9268, 103763, 38348, 75843, 242680, 22404, 163384, 27772,
    129419, 22596, 229978, 63285, 164316, 82156, 55055, 267253, 118895, 435, 9447, 76022, 88395,
    127115, 41008, 40963, 252298, 170238, 210839, 9572, 170191, 214027, 197437, 173110, 170051,
    275240, 91907, 86031, 54051, 86844, 89711, 99606, 91759, 64113, 944, 775, 10510, 100259,
    164543, 214813, 170080, 313282, 131678, 82349, 136907, 11108, 188688, 263221, 10242, 55791,
    99616, 63955, 231682, 1256, 50420, 120169, 86716, 91656, 112231, 55613, 41373, 104494, 63930,
    91841, 170362, 80814, 114159, 222251, 38145, 184585, 159323, 99945, 234875, 51290, 129455,
    23254, 131128, 127448, 35837, 266028, 266921, 64508, 55861, 54579, 41392, 134087, 10655,
    56504, 42561, 106298, 106557, 90317, 68871, 77164, 28358, 88873, 56212, 51114, 23845, 76814,
    222225, 219625, 10854, 164744, 1628, 103465, 64401, 93502, 290935, 236573, 39169, 65768,
    87021, 23987, 185246, 14206, 308640, 232974, 266339, 57745, 207238, 121356, 13059, 261634,
    232617, 185367, 197466, 253039, 67866, 105467, 156211, 67927, 252942, 147645, 132084, 216064,
    289289, 171500, 278617, 68148, 78589, 114826, 166543, 106739, 67367, 133806, 105818, 68388,
    106816, 112981, 201415, 313037, 105849, 289216, 48948, 324882, 188833, 181634, 1011, 51651,
    80559, 98524, 27842, 22834, 38747, 89576, 63819, 11414, 243219, 159139, 253165, 203313,
    266928, 221521, 248752, 104803, 287340, 112338, 42019, 155847, 28833, 102597, 265349, 24342,
    87154, 92677, 166000, 242268, 211983, 53089, 57666, 159204, 137430, 260863, 65807, 190125,
    77350, 3426, 51224, 222035, 128094, 28988, 11211, 266076, 137727, 155909, 100025, 92013,
    185598, 243158, 104716, 241200, 143304, 263357, 307476, 203428, 33763, 93883, 51527, 36386,
    3905, 265319, 253247, 13652, 121768, 105562, 148175, 253331, 129542, 110261, 118373, 42801,
    52107, 147719, 216081, 24728, 265439, 30506, 263450, 257381, 238263, 78719, 41983, 249151,
    207339, 67414, 39710, 99032, 50040, 77824, 43771, 123299, 4284, 43787, 261527, 30296, 115622,
    118158, 186126, 103019, 101854, 287443, 116128, 258233, 265510, 332351, 212125, 312098,
    214486, 332354, 116802, 119436, 107571, 107632, 116918, 302220, 312195, 149474, 332381,
    198792, 278498, 54231, 301753, 284911, 163006, 314040, 324498, 217418, 193693, 324335, 299931,
    149983, 135599, 289662, 323725, 309266, 79384, 268596, 245194, 289792, 134027, 81851, 46238,
    290330, 312471, 8335, 33081, 313126, 250060, 218126, 323924, 292372, 172322, 282276, 313523,
    230769, 245884, 248417, 246000, 305952, 297474, 324011, 301878, 302339, 47521, 110937, 324436,
    312869, 151510, 324143, 302435, 308513, 180785, 135984, 302457, 312909, 223380, 312973,
    327991, 313569, 252267, 52475, 313325, 221732, 255944, 325307, 169788, 182942]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [75402, 143018, 75452, 222148, 164322, 214824, 9179, 224839, 33592, 127315, 82060, 127002,
    119915, 27666, 146750, 9188, 111939, 22965, 34746, 29956, 85531, 101087, 30075, 155056, 75719,
    172724, 31254, 940, 223572, 219458, 52536, 117869, 793, 112035, 252454, 2186, 243246, 261885,
    121011, 249351, 14747, 238227, 222604, 105584, 144546, 305268, 82313, 38586, 39140, 243062,
    100912, 35615, 23378, 82229, 89379, 133970, 159047, 164801, 297332, 35729, 1754, 65138, 89974,
    102416, 11525, 159089, 156093, 183249, 3362, 128031, 226323, 90016, 100399, 81208, 66527,
    91037, 247336, 170448, 197815, 43234, 43279, 83940, 57479, 222492, 232188, 132514, 309406,
    176683, 266860, 184343, 294142, 313622, 17180, 332385, 168372, 313479, 245264, 125502, 73667,
    234733, 240115]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34174, 22542, 143018, 75452, 164322, 222148, 83527, 82060, 214824, 119915, 127315, 29956,
    22965, 9188, 22919, 99550, 170160, 793, 223572, 78104, 242879, 55749, 23378, 243014, 170499,
    159027, 289149, 230721, 305268, 30309, 159660, 219458, 52536, 82313, 104975, 203227, 127438,
    243062, 100912, 35615, 127989, 30169, 41203, 64036, 82229, 279021, 31485, 159047, 164801,
    35729, 159089, 156093, 261833, 12266, 226323, 91037, 247336, 170448, 197815, 41472, 92201,
    24441, 57125, 42307, 43234, 11395, 43275, 105517, 48595, 173878, 297654, 303812, 132514,
    42899, 39123, 284826, 204189, 184343, 70364, 107626, 271736, 332385, 168372, 313479, 292013,
    245264, 312796, 137064, 240697, 245759, 73667, 119695, 181105, 255968]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [75402, 222148, 63186, 127002, 33592, 48227, 146750, 27666, 256849, 22965, 31470, 111939, 34746,
    175645, 27699, 54912, 85531, 75719, 52536, 104431, 88458, 30075, 155056, 940, 172724, 31254,
    223572, 49913, 2186, 318936, 38586, 129564, 117869, 129958, 112035, 196376, 252454, 65068,
    289149, 252306, 121011, 249351, 238227, 222604, 144546, 55749, 40453, 35615, 127989, 257056,
    145520, 219521, 89379, 133970, 243246, 159027, 65138, 89974, 146885, 11525, 206430, 183249,
    100399, 81208, 91037, 247338, 2455, 170448, 215470, 12388, 92244, 323255, 43275, 57439,
    324461, 83940, 166841, 57479, 152204, 59046, 220246, 222492, 232188, 105584, 122636, 175627,
    176683, 271227, 106662, 115488, 266860, 238607, 17180, 146198, 332385, 292013, 137066, 289942,
    285078, 125502, 179941, 102083, 229853]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [34174, 33592, 214824, 63186, 82060, 48227, 119915, 22965, 50815, 75719, 85531, 172724, 31254,
    120387, 54867, 52536, 793, 267354, 289149, 219458, 55749, 237106, 279021, 252454, 2186, 65068,
    104619, 252306, 200825, 83940, 220246, 222604, 144546, 305268, 30309, 38586, 203227, 40453,
    127989, 41203, 145520, 82229, 243246, 159027, 35729, 1754, 89974, 112366, 206430, 159089,
    261833, 183249, 128031, 100399, 66527, 91037, 247336, 170448, 215470, 92244, 43275, 121597,
    57439, 324461, 201385, 152204, 59046, 243698, 297654, 303812, 241007, 176683, 94040, 271227,
    84005, 113017, 328376, 313622, 313912, 244604, 271736, 146198, 7141, 332385, 168372, 313479,
    292013, 137064, 285078, 292246, 240696, 245759, 179941, 286343, 73611, 304998, 240115]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [35271, 34174, 80207, 37830, 214797, 119871, 100777, 22404, 91427, 98415, 104164, 27524, 91482,
    22565, 22542, 91358, 75527, 50815, 119963, 63371, 55015, 75605, 27963, 129419, 38348, 22655,
    91489, 34225, 242680, 54571, 82060, 22596, 54937, 443, 80333, 127315, 229978, 82156, 119915,
    214813, 219458, 55055, 22696, 118895, 262, 85320, 22965, 41008, 88395, 104239, 40971, 9883,
    230832, 120387, 109520, 82194, 153549, 9572, 117826, 170238, 86031, 146718, 173110, 252298,
    63930, 91907, 214027, 210839, 170051, 170160, 242879, 243014, 136907, 793, 197437, 76181,
    31485, 100259, 164316, 170080, 170191, 88433, 37343, 98605, 34527, 279021, 265749, 775, 23073,
    55613, 155276, 35614, 23254, 82229, 114159, 263221, 64403, 134087, 129455, 136967, 49902,
    155293, 266921, 219933, 170362, 1628, 37963, 64217, 173074, 10655, 67422, 159323, 131678,
    104975, 203227, 76330, 55749, 127989, 231682, 127448, 35837, 82349, 41203, 91790, 219637,
    267354, 299545, 289149, 133725, 196812, 57855, 101610, 281780, 67935, 105517, 119250, 106557,
    105818, 207339, 305268, 202646, 284826, 188847, 80559, 82313, 28358, 51114, 243062, 222225,
    219625, 54051, 131128, 38747, 10854, 30169, 160536, 170499, 85892, 64508, 188688, 159027,
    93502, 98768, 290935, 114316, 284163, 236573, 248771, 57745, 65807, 215470, 51224, 222035,
    137520, 137727, 261634, 271149, 165398, 133740, 265391, 185367, 143304, 243209, 102683,
    156211, 138875, 132456, 165684, 265319, 216064, 121789, 216206, 105556, 171500, 278617, 68148,
    303812, 87607, 155969, 89079, 89864, 42929, 285208, 249151, 67367, 133806, 68871, 132616,
    50040, 123299, 162436, 133848, 14133, 101854, 136200, 51651, 91011, 37903, 99616, 120614,
    237106, 64764, 215609, 164801, 81117, 104803, 24334, 226253, 159089, 156093, 265349, 65706,
    242253, 87154, 92679, 65732, 146901, 2333, 263301, 87021, 211983, 13006, 53089, 28888, 84122,
    185246, 14206, 3362, 57666, 232974, 91037, 247336, 2479, 251143, 65393, 190125, 57786, 128094,
    28988, 68494, 267534, 65437, 147298, 202481, 120853, 103869, 155893, 272339, 183608, 185598,
    42307, 243158, 173504, 197756, 65580, 11395, 307476, 123004, 216032, 253204, 3905, 111695,
    258849, 301664, 237968, 173878, 253247, 220244, 42704, 249388, 154383, 53491, 249416, 243698,
    131213, 297654, 128567, 42801, 177041, 216081, 24728, 265439, 170817, 42899, 192063, 41983,
    305928, 48898, 177663, 14047, 41997, 132166, 3159, 43751, 153983, 285046, 4284, 313037,
    261527, 114982, 48948, 135381, 258233, 307692, 70364, 248819, 116802, 332407, 298041, 107626,
    107632, 313912, 295426, 44681, 5822, 272673, 81774, 149474, 198792, 295049, 254041, 220617,
    256541, 278498, 301743, 163006, 313465, 308827, 217418, 7141, 324335, 299931, 149983, 233796,
    332385, 289662, 244970, 277067, 313479, 268596, 245194, 245225, 300513, 292013, 134027, 32970,
    311670, 199075, 332425, 137064, 199114, 46516, 8335, 33081, 264443, 313126, 264538, 308266,
    239407, 283897, 240696, 88055, 332442, 310317, 230769, 245884, 288449, 47146, 317230, 213218,
    246000, 324011, 9018, 176172, 281327, 328005, 312869, 219020, 21421, 180785, 264972, 219129,
    223380, 194913, 97982, 313569, 252267, 181105, 191223, 255944, 286754, 255968, 40729, 113582,
    313208, 201270, 279643, 133494, 246822, 211291, 314929]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [261378, 257021, 52751, 27593, 155140, 219441, 22919, 214824, 127018, 127159, 9268, 29956,
    209093, 86274, 114050, 83527, 344, 170075, 11108, 9188, 242858, 80814, 91759, 75452, 75843,
    63955, 64036, 944, 223572, 100696, 136173, 9946, 104494, 23378, 1067, 89561, 91841, 231389,
    10510, 38145, 164543, 88873, 10242, 164744, 83547, 89711, 112109, 111508, 86716, 235730,
    28833, 266339, 130471, 235758, 24441, 81349, 271314, 147645, 215916, 230721, 211402, 82727,
    105849, 30309, 181634, 27772, 313282, 77164, 234875, 51290, 27842, 55791, 23845, 41373, 76814,
    1256, 100871, 54579, 10071, 120169, 11414, 164797, 65068, 215252, 221521, 200219, 102597,
    185888, 261833, 39169, 23987, 56731, 120956, 260863, 221969, 41472, 181658, 92201, 232617,
    100025, 104716, 263357, 65606, 24557, 93883, 51527, 243638, 166390, 121768, 41880, 90317,
    52107, 132514, 78719, 106739, 106816, 112977, 77824, 115622, 57606, 159660, 15996, 332351,
    312098, 184343, 263907, 154699, 311541, 301753, 309074, 314040, 309266, 245264, 46238, 245759,
    305952, 297474, 119695, 135984, 292887, 274420, 302457, 313613, 325307]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R02.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo6R02NegZ_c9` for the quad geo6r02neg z case. -/
noncomputable def quadGeo6R02NegZ_c9 : List Nat :=
  [54772, 80281, 257021, 27593, 52751, 40869, 22919, 119883, 86274, 214824, 172724, 29956, 127135,
    82209, 99536, 91407, 114050, 270113, 63186, 28424, 9268, 164475, 11108, 9188, 83527, 172803,
    117879, 52788, 91759, 944, 38145, 100696, 63955, 1067, 1466, 89561, 64036, 10510, 113032,
    181634, 209093, 84058, 83547, 83382, 271314, 163637, 201592, 39718, 82727, 57606, 159660,
    173312, 10242, 10475, 102542, 235730, 265343, 311106, 215252, 93524, 221521, 206430, 309668,
    87149, 65229, 56731, 120956, 260863, 76918, 243762, 226539, 30108, 41472, 11714, 91992,
    181658, 92201, 24441, 153173, 128133, 232619, 185331, 81349, 65606, 51527, 243638, 210704,
    132514, 211402, 156462, 92454, 285243, 244188, 184343, 178616, 309074, 280614, 309266, 245264,
    46238, 179941, 172502, 119695, 248607, 183799, 98279, 109370]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 1, -8) (1, 1, 0) quadGeo6R02NegZ_c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [261378, 257021, 52751, 155140, 219441, 164273, 127035, 214824, 127018, 85531, 83527, 127159,
    9268, 31254, 170075, 48227, 172803, 172724, 64113, 127135, 80814, 91759, 75843, 63186, 63955,
    100696, 63285, 27772, 231389, 234875, 88873, 10242, 164744, 83547, 89711, 38194, 86716, 10510,
    42019, 28833, 66527, 130467, 99655, 57439, 147645, 59046, 215916, 147719, 284891, 271227,
    84386, 105849, 30309, 181634, 77164, 99945, 112231, 56212, 27842, 236699, 23845, 104494, 1256,
    91841, 103465, 54579, 10071, 38145, 215252, 112338, 206430, 159168, 185888, 39168, 23987,
    183249, 266339, 260863, 155909, 232619, 104716, 241200, 263357, 93883, 225132, 210704, 301685,
    121768, 253331, 137874, 90317, 106739, 106816, 201417, 94082, 113017, 328376, 214486, 107571,
    85775, 244604, 332381, 301753, 309074, 26387, 314040, 324498, 301066, 135599, 323725, 294275,
    250060, 292246, 245759, 179941, 73667, 305952, 297474, 301878, 129160, 126699, 325307, 182942]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [54772, 127035, 40869, 164273, 127135, 127018, 83527, 82213, 172724, 86274, 114050, 63240,
    91407, 48227, 170075, 164475, 48473, 63186, 9946, 172803, 117879, 944, 83604, 100696, 63955,
    10475, 83547, 39718, 109697, 91841, 170305, 232146, 23921, 112109, 252611, 103477, 311106,
    28833, 271314, 66906, 147645, 147759, 324882, 159660, 224312, 236699, 23851, 10206, 1466,
    1256, 35570, 102542, 54579, 265343, 243247, 215252, 65229, 185888, 103982, 56731, 66527,
    120956, 221969, 2533, 243762, 11714, 91992, 181658, 24441, 11284, 185331, 65606, 2881, 295101,
    225132, 210704, 2953, 92428, 175619, 211402, 156462, 12873, 285243, 106739, 84386, 112981,
    94082, 283064, 173312, 328376, 178098, 85775, 287720, 244604, 178635, 81776, 26387, 265576,
    329067, 160266, 294275, 194157, 179941, 158694, 284003, 205842, 172502, 119695, 300101,
    248607]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22322, 261378, 127018, 37830, 48227, 91427, 248686, 22428, 63186, 91358, 85304, 242796, 9206,
    155140, 63345, 219441, 49498, 50815, 104164, 170075, 103763, 109571, 27963, 55096, 205, 38348,
    22596, 127159, 27666, 54867, 119934, 63285, 33592, 75719, 9500, 27772, 34740, 75843, 9447,
    52536, 172724, 127103, 443, 55055, 83285, 256849, 146750, 63158, 54899, 100709, 267253, 82156,
    85531, 173110, 57637, 88458, 127115, 23023, 164373, 41008, 50224, 242835, 275240, 31254,
    170238, 170214, 275268, 99606, 86031, 100259, 234875, 86844, 30075, 86718, 49913, 196376,
    99616, 226032, 191591, 91656, 64035, 89711, 222251, 252611, 99945, 131678, 56212, 83590,
    77164, 28358, 112231, 63763, 51114, 34267, 203227, 75837, 82349, 83547, 104304, 170825, 76598,
    91015, 55976, 40453, 129564, 104494, 131128, 1256, 55861, 170362, 164744, 63824, 81071,
    145520, 87021, 14206, 144902, 215470, 133986, 200825, 66029, 207459, 165698, 222604, 106557,
    203370, 271227, 68871, 184585, 1011, 38481, 23845, 219625, 91841, 266921, 23478, 85892, 23921,
    80814, 54579, 65021, 104619, 65654, 283023, 166026, 147078, 183249, 236221, 137430, 266339,
    100399, 127764, 267354, 247338, 226354, 38628, 252306, 82613, 11676, 11211, 121011, 137520,
    137727, 56552, 101589, 65580, 185367, 12019, 253039, 267607, 2903, 146013, 14733, 266960,
    134303, 24653, 220246, 121768, 171500, 68148, 297656, 303812, 144546, 78589, 266119, 90317,
    198050, 122636, 175627, 176683, 270136, 94040, 41983, 177663, 200992, 207339, 106816, 24915,
    67422, 112981, 41997, 132616, 4284, 313037, 105849, 105903, 4348, 188833, 181634, 55791,
    55749, 22834, 266028, 89576, 63819, 219637, 11414, 104789, 170415, 243246, 159027, 1754,
    104803, 112366, 265349, 159168, 242268, 236194, 53089, 23636, 258104, 57666, 192102, 159204,
    81208, 66527, 234896, 2455, 234985, 65807, 25216, 235504, 77350, 51224, 222035, 28988, 12354,
    266076, 262308, 181429, 28537, 50373, 56504, 11786, 155917, 30420, 200201, 56562, 38842,
    101610, 92244, 235781, 241200, 263357, 57439, 324461, 156211, 93883, 83940, 166841, 201385,
    49640, 328069, 252942, 165634, 106298, 24631, 12680, 323601, 59046, 111280, 289289, 144720,
    105556, 253331, 243698, 66211, 119777, 211933, 137894, 253351, 77604, 216081, 77640, 92428,
    253119, 25792, 207311, 89079, 248784, 156475, 221619, 176690, 42964, 272883, 77788, 118947,
    175866, 209831, 90409, 123309, 285046, 202646, 113017, 133848, 115622, 163657, 178302, 332449,
    253951, 295391, 332478, 116802, 107571, 70419, 79059, 182193, 44607, 330238, 116918, 107703,
    44732, 332381, 198792, 295049, 254041, 17144, 54231, 284681, 268369, 59843, 284909, 30611,
    17789, 324498, 283387, 259535, 160216, 146198, 7113, 316510, 324335, 135599, 289662, 323725,
    72111, 290515, 332482, 280630, 265871, 60020, 262234, 160248, 79384, 268596, 292013, 145778,
    60216, 277239, 332505, 264369, 137066, 295952, 264443, 285078, 174724, 292246, 179798, 26811,
    245759, 292372, 33123, 179941, 141574, 34711, 183741, 158694, 286343, 35487, 194390, 169141,
    324587, 73611, 304998, 297474, 332522, 324011, 180148, 296249, 102083, 214227, 110922, 301878,
    47490, 267302, 142340, 47630, 332535, 293193, 135984, 292924, 223380, 288893, 332559, 312973,
    248533, 221732, 191223, 229853, 142770, 297161]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [80221, 75402, 80207, 75466, 235652, 144235, 80286, 80228, 119871, 257021, 27488, 52751, 22404,
    127049, 257567, 35271, 9268, 170023, 231394, 34221, 22655, 40915, 242680, 175645, 82120,
    119963, 63417, 118895, 225909, 163384, 54560, 129419, 88395, 940, 172803, 88727, 229978,
    313282, 38586, 55613, 247047, 100888, 112035, 111939, 136907, 64113, 23305, 197437, 170250,
    261634, 105818, 27699, 51290, 129455, 236688, 41373, 104431, 63955, 1429, 91759, 89379, 775,
    129958, 67866, 114826, 190181, 43771, 113039, 164316, 210847, 170051, 159323, 104953, 98524,
    10242, 76814, 104452, 109697, 23254, 63994, 64508, 1620, 114159, 155056, 134087, 144470,
    159139, 98810, 248752, 146885, 11525, 309674, 290935, 87154, 166000, 80880, 41432, 185246,
    190125, 121356, 290788, 232617, 222282, 323255, 43275, 105467, 203428, 37729, 3905, 13652,
    238128, 105584, 42801, 52107, 106662, 133806, 50040, 32125, 289216, 201496, 30296, 48948,
    43063, 332569, 332576, 332604, 302220, 332616, 193693, 209919, 149975, 150110, 18208, 245194,
    134027, 262848, 125406, 290724, 323924, 282276, 323971, 133184, 47521, 126577]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [80207, 52751, 63371, 27488, 22404, 231394, 22655, 257021, 119871, 22567, 170023, 9268, 54912,
    242680, 75625, 40963, 119963, 22965, 63667, 127315, 129419, 229978, 118895, 241988, 82120,
    76022, 35271, 34225, 88727, 127135, 88395, 237106, 279021, 163384, 170080, 55613, 231682,
    136907, 23305, 265749, 197437, 775, 10655, 65768, 261634, 105818, 127191, 88873, 129455,
    63955, 63930, 54051, 35837, 114159, 170286, 216064, 278617, 87607, 67301, 122708, 249151,
    48948, 210839, 159323, 10242, 222225, 127989, 23254, 38747, 41203, 1620, 64113, 144470, 93502,
    98810, 248752, 290935, 87154, 236573, 185246, 57745, 190125, 39203, 68494, 13059, 40442,
    24500, 100025, 35805, 105467, 203428, 33763, 67927, 132456, 132084, 253247, 215916, 110261,
    137874, 42801, 177041, 67139, 265439, 284891, 67367, 133806, 177460, 262278, 50040, 289216,
    43063, 48997, 332407, 107632, 332604, 312195, 149474, 314040, 217418, 149975, 332385, 187206,
    245194, 7624, 134027, 301817, 262848, 8335, 250060, 125402, 323924, 213218, 246000, 126577,
    180785, 80089, 182942]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [27510, 214790, 80221, 75402, 102202, 235652, 75466, 80286, 52751, 80228, 144235, 22448, 27488,
    127049, 63273, 184816, 54560, 9268, 103407, 75625, 9464, 172803, 225987, 38288, 175645, 940,
    40828, 119961, 88399, 146694, 100694, 127315, 100888, 23305, 129958, 112035, 63304, 111939,
    38586, 237106, 247047, 89379, 775, 27699, 63417, 51290, 56107, 129455, 28053, 55645, 1429,
    55672, 105584, 190181, 113039, 10158, 28136, 130288, 104452, 104431, 109697, 170504, 51169,
    64508, 41203, 38594, 82370, 23063, 159139, 215240, 11525, 242243, 166000, 80880, 215639,
    185246, 225866, 282966, 56732, 39203, 65900, 219779, 164969, 290788, 222282, 28266, 112203,
    91089, 13542, 29207, 132112, 222492, 159600, 238128, 42801, 52107, 87607, 175603, 66326,
    43698, 133806, 186105, 203462, 181877, 32125, 284583, 289216, 201496, 48948, 43063, 14166,
    101852, 332576, 325714, 324948, 225401, 280456, 149975, 292028, 144063, 233856, 19014, 308186,
    325741, 125406, 290724, 323924, 323971, 133184, 183127, 315905, 62597, 316024, 143939]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [27510, 80221, 102202, 235652, 80228, 80286, 75466, 119871, 144235, 22448, 35271, 257567, 63273,
    219482, 22567, 9268, 22965, 75625, 9464, 40963, 82120, 40828, 129419, 241988, 146694, 172803,
    127315, 197672, 100694, 31017, 119963, 127191, 88399, 279021, 170250, 129958, 27699, 63363,
    279724, 136907, 237106, 247047, 23524, 63304, 63417, 56107, 1429, 54051, 231682, 55672,
    114159, 89379, 23063, 775, 137682, 41695, 13059, 24596, 105584, 113039, 284583, 48948, 101852,
    159323, 28136, 130288, 104953, 28053, 55645, 104452, 104431, 109697, 38594, 144470, 325874,
    290935, 238208, 80880, 215639, 56732, 190125, 39203, 185909, 171244, 136979, 38964, 164969,
    57855, 40442, 290788, 274877, 222282, 81280, 24500, 11301, 112203, 203428, 128430, 24610,
    132456, 29207, 309738, 301685, 215916, 137874, 87607, 66326, 89864, 177460, 186105, 262278,
    50040, 43063, 14166, 332576, 332633, 254058, 186742, 59828, 325714, 211677, 144635, 332385,
    290284, 245194, 134027, 266382, 325741, 125406, 290724, 133184, 183127, 213218, 316024,
    213534, 332650]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [261378, 102202, 35271, 34174, 80207, 37830, 127018, 119871, 22567, 48227, 127035, 164273,
    63186, 119963, 129419, 50801, 55096, 63371, 40828, 100694, 85320, 127315, 170075, 9500,
    219482, 85531, 63667, 219458, 172803, 443, 164316, 172724, 242859, 22965, 256849, 104239,
    40963, 146725, 117826, 120387, 127135, 241988, 23221, 279724, 146718, 287246, 170286, 234875,
    226032, 279021, 38194, 41304, 775, 136907, 81071, 114159, 252611, 10529, 89711, 10655, 118895,
    159323, 99945, 155276, 155293, 231682, 1256, 41203, 83590, 136967, 91841, 219933, 237106,
    170362, 219637, 23921, 129455, 56212, 203227, 23851, 35614, 164686, 109697, 38747, 266028,
    37963, 54579, 65654, 28833, 290935, 78045, 215470, 165371, 133721, 133986, 57855, 13067,
    54103, 57439, 156211, 138616, 67927, 68747, 156475, 67422, 202646, 51651, 76598, 55976, 34267,
    55749, 23254, 54051, 64764, 144470, 98768, 206430, 80880, 183249, 14204, 127764, 267354,
    226354, 76585, 190125, 252306, 83821, 2082, 258880, 120849, 137520, 153173, 165398, 65470,
    101589, 24500, 99655, 42330, 197756, 165528, 316753, 253039, 66906, 24596, 37424, 14684,
    147645, 24631, 59046, 210005, 216064, 215916, 137874, 137894, 68174, 90317, 92428, 175619,
    265439, 106592, 28663, 89864, 271227, 177663, 92480, 84386, 112981, 220355, 132616, 4284,
    191810, 324882, 48997, 136200, 1011, 91011, 51114, 215142, 127989, 120614, 89576, 2169,
    104791, 159027, 98810, 81117, 51737, 215282, 53085, 241648, 65229, 185888, 236573, 39168,
    28888, 210069, 84128, 236221, 137430, 120899, 247338, 144330, 57745, 65807, 136979, 68494,
    267534, 38964, 2078, 40442, 260761, 145808, 56972, 220095, 30428, 185316, 77429, 42350,
    173504, 203428, 25668, 225132, 210704, 253204, 68052, 301664, 134303, 106357, 220244, 301685,
    166404, 105556, 243698, 131213, 211929, 177041, 67139, 87607, 67171, 77640, 192219, 170903,
    123208, 284891, 67301, 221619, 287361, 240260, 224388, 209831, 84005, 41997, 132166, 290431,
    50040, 285046, 261527, 133848, 48948, 163657, 328376, 178098, 211509, 167144, 69931, 332660,
    113171, 118611, 275982, 300442, 149174, 85775, 322192, 332407, 162024, 291440, 26195, 26210,
    244604, 317568, 167775, 274562, 149474, 178635, 198792, 254058, 278498, 301753, 29533, 217298,
    30611, 26387, 211677, 220779, 324498, 332679, 301066, 193738, 332385, 323725, 195825, 254513,
    160248, 79384, 268596, 245194, 332694, 134027, 301817, 60216, 168521, 294275, 8170, 332425,
    137064, 199114, 282206, 299990, 280829, 264443, 332708, 174724, 290026, 332724, 292246,
    125402, 46806, 332743, 283897, 240696, 245759, 73194, 8740, 302328, 125723, 47045, 179941,
    332766, 332782, 158694, 187724, 187741, 288449, 47146, 284003, 73611, 213218, 324011, 332793,
    260237, 237579, 301878, 301474, 176172, 262912, 49307, 301919, 151418, 296315, 332807, 133356,
    21421, 129160, 293193, 223380, 126699, 109038, 269788, 109113, 300101, 80089, 221732, 325307,
    169693, 113582, 240115]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [27524, 22542, 85304, 219441, 100779, 155140, 91358, 104164, 34225, 54867, 22655, 27772, 33592,
    27963, 242680, 103763, 63285, 75527, 231394, 38348, 88395, 119915, 55055, 63158, 229978,
    230832, 54937, 9447, 50224, 183243, 173110, 197437, 75715, 41008, 161230, 170238, 196376,
    100259, 275240, 31254, 99616, 86031, 82156, 23023, 55613, 63930, 86718, 91427, 52536, 184585,
    236699, 76330, 23478, 55861, 63802, 164744, 145520, 34527, 299545, 196812, 261634, 35805,
    210839, 40453, 129564, 98605, 131128, 35837, 82349, 160536, 266921, 64508, 83547, 80814,
    64113, 51198, 105013, 283023, 289149, 38630, 200825, 137727, 121221, 185367, 83940, 278617,
    68148, 106557, 94040, 41983, 106816, 305270, 313037, 105849, 188847, 181634, 77164, 131678,
    91656, 55791, 222225, 127448, 10854, 243014, 63819, 1620, 10071, 253165, 35729, 1754, 248752,
    104803, 226253, 265349, 65706, 242243, 11565, 87154, 185246, 57666, 159204, 266339, 77350,
    222035, 65437, 28537, 11786, 155909, 185290, 56552, 185598, 42307, 241200, 263357, 243209,
    57938, 138875, 93883, 253247, 289289, 210226, 144720, 171500, 297654, 191738, 42801, 122708,
    192063, 249151, 67367, 133806, 24915, 262278, 94082, 113017, 162436, 16012, 311814, 258233,
    116802, 107571, 70419, 116918, 107703, 44732, 332381, 295049, 254041, 332826, 54231, 163006,
    314040, 217418, 7141, 316510, 299931, 149975, 135599, 289662, 32970, 8335, 239399, 141574,
    286343, 246000, 297474, 332522, 180148, 296249, 302339, 281327, 242757, 110937, 312869,
    332845, 265034, 180977, 229843]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [27524, 22542, 100777, 34225, 91358, 22655, 127080, 104164, 54867, 27963, 54571, 91427, 82213,
    27550, 38348, 75527, 98415, 230832, 88399, 119915, 229978, 80358, 86274, 173110, 164475,
    197437, 63240, 793, 86039, 114106, 64209, 23454, 100259, 63930, 296427, 64531, 236699, 243014,
    35570, 76137, 34527, 214027, 299545, 261634, 271314, 105517, 210839, 242879, 76760, 80559,
    49902, 76330, 100913, 98605, 23873, 131128, 160536, 170305, 266921, 173074, 10799, 309668,
    202481, 271149, 133740, 121181, 185367, 35805, 295101, 278617, 68148, 106557, 191738, 53242,
    190333, 288977, 133806, 39718, 305270, 188847, 224312, 131674, 164692, 83732, 104975, 222225,
    215155, 127448, 35837, 10854, 30169, 170499, 1628, 53029, 91790, 88681, 159139, 243247, 23754,
    11171, 215252, 248752, 24334, 226253, 159089, 265349, 65706, 92679, 185246, 57666, 56731,
    266339, 243762, 222035, 147298, 137727, 11786, 221582, 11331, 185598, 42307, 251751, 185346,
    12506, 104013, 128430, 32446, 138875, 159567, 2953, 253247, 289204, 210226, 121789, 42704,
    78518, 171500, 297654, 42801, 112896, 78666, 192063, 32557, 190170, 41983, 305928, 192370,
    94082, 332854, 313037, 284826, 162436, 14133, 258233, 87830, 110547, 116802, 193133, 294137,
    70577, 116918, 5822, 272673, 107703, 81774, 295049, 254041, 256541, 329067, 217418, 7141,
    273826, 46107, 32970, 299971, 194157, 298729, 239399, 294441, 332871, 125493, 298934, 267176,
    47211, 61836, 180148, 9018, 302339, 208882, 281327, 172502, 312869, 299157, 332845, 277747,
    265034, 180977, 250744, 279261, 97982, 248607, 313208]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [22322, 40788, 85304, 22448, 219441, 80286, 63273, 91358, 127080, 104164, 54867, 9214, 170023,
    144235, 103763, 82213, 31017, 91427, 63285, 63417, 127103, 75625, 9464, 38348, 55055, 9447,
    88399, 146694, 170250, 52726, 27963, 173110, 275240, 63158, 50224, 23023, 30075, 100259,
    33592, 41008, 57637, 161230, 196376, 75719, 64209, 197672, 23063, 129958, 63304, 52536,
    184585, 131674, 40453, 145520, 236871, 56107, 129564, 88919, 55682, 55672, 55861, 63824,
    80814, 10071, 283023, 234896, 38630, 77350, 41695, 290788, 12019, 93883, 52026, 309738, 68148,
    106557, 94040, 251812, 41983, 59085, 284583, 162436, 101852, 188847, 181642, 28358, 91656,
    1134, 75837, 1429, 215155, 30169, 266921, 23478, 85892, 63819, 11414, 1754, 93570, 265349,
    309668, 242268, 12211, 30236, 57666, 159204, 232965, 299545, 2455, 82613, 121365, 181429,
    28537, 50373, 11786, 297379, 240284, 81280, 11301, 112203, 185375, 241200, 104013, 128430,
    83940, 49640, 68717, 191979, 198315, 144720, 225046, 154383, 4104, 171500, 222604, 144546,
    147695, 89079, 85970, 190170, 200992, 262278, 123309, 113017, 113039, 178302, 332478, 182193,
    44607, 116918, 332381, 254041, 325714, 209919, 135599, 179145, 332889, 262848, 325741, 323899,
    8625, 174861, 267176, 141574, 289024, 169141, 180148, 296249, 281327, 242757, 172498, 229843]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22322, 27524, 40788, 22448, 9435, 63158, 63273, 22542, 66, 127080, 54867, 52726, 54571, 9214,
    144235, 27550, 82213, 34225, 75625, 88399, 119915, 9464, 146694, 80358, 215011, 33592, 202435,
    63285, 1452, 197672, 86039, 196378, 63240, 210839, 82122, 40453, 131128, 63824, 23454, 129958,
    63304, 184585, 75837, 236871, 270361, 59085, 76760, 56107, 80761, 55949, 236699, 10169, 76330,
    100913, 28424, 129564, 55645, 23873, 30169, 243014, 35570, 76137, 234896, 151979, 78198,
    185346, 12019, 191738, 249122, 94040, 32557, 303869, 284583, 101852, 3203, 188847, 80559,
    164692, 91656, 215181, 222225, 1429, 98605, 215155, 55838, 160536, 53029, 23283, 243247,
    11171, 1754, 36134, 93570, 265349, 309668, 11565, 12254, 120810, 38630, 243762, 177217,
    121049, 28537, 271149, 316210, 152909, 50373, 272339, 11786, 240284, 56552, 202590, 251751,
    243364, 128430, 289204, 191979, 144720, 225046, 42704, 232941, 42801, 112896, 166571, 156462,
    288977, 190170, 305928, 24915, 94082, 25008, 136785, 162436, 170975, 16754, 182193, 301983,
    49166, 160046, 272673, 290257, 273826, 332889, 332907, 299971, 311306, 298729, 325741, 8625,
    332871, 182660, 284973, 267176, 141574, 97036, 286343, 269364, 158844, 296249, 281327, 242757,
    172502, 277747, 305236, 229843, 102164, 313208]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22261, 54772, 22313, 22565, 27550, 119883, 40886, 100777, 214849, 50768, 136, 100666, 83128,
    119915, 172803, 54956, 82213, 50801, 63240, 408, 119961, 262, 104096, 219458, 163384, 54571,
    257556, 172724, 9435, 230850, 34225, 34887, 170160, 170038, 86798, 154023, 80358, 127336,
    120036, 164430, 242962, 197575, 296674, 170191, 146718, 104239, 89253, 146684, 55292, 22868,
    215066, 9572, 102389, 302011, 10655, 10529, 275745, 23729, 48473, 27894, 117826, 249256,
    297606, 127361, 64531, 34527, 64260, 279054, 246976, 261263, 775, 183504, 127989, 76137,
    50294, 188663, 263221, 225909, 287246, 64228, 31654, 240207, 64612, 248693, 103477, 1576,
    10121, 23873, 23120, 224312, 155276, 76330, 98605, 127448, 203597, 176304, 64634, 131128,
    38747, 30169, 55821, 76123, 49902, 215142, 63930, 50992, 1400, 185213, 236699, 119730, 10047,
    1198, 23264, 80559, 155293, 222225, 34297, 1444, 136907, 160536, 170305, 219637, 28148, 83732,
    55976, 120614, 134941, 91841, 170499, 76760, 219933, 80744, 37903, 100913, 112077, 105082,
    51673, 104971, 28424, 238001, 243247, 48510, 3301, 159158, 39168, 87021, 225753, 256901,
    103982, 24386, 267354, 297625, 137453, 144283, 171198, 127500, 98699, 28551, 296727, 135006,
    127840, 85618, 132302, 12506, 87076, 171354, 138616, 67935, 25668, 209151, 267513, 106311,
    173285, 123208, 89864, 146061, 156462, 288977, 105689, 190170, 105755, 105766, 177663, 106720,
    4220, 68409, 112981, 92497, 136785, 283064, 25979, 77110, 14149, 64764, 181460, 332913,
    261469, 161593, 200866, 332939, 184909, 67611, 236573, 78045, 152038, 170579, 28888, 84122,
    144147, 247338, 267364, 65356, 101543, 215470, 185909, 28961, 66564, 68494, 83821, 155079,
    226370, 120853, 243468, 247397, 260761, 92809, 56938, 155889, 56972, 56504, 48667, 220096,
    240284, 263320, 197774, 11284, 39301, 35952, 92013, 185598, 129628, 12468, 35980, 57938,
    12520, 176829, 37363, 201648, 102459, 253182, 258748, 247208, 93012, 247547, 237790, 66096,
    114506, 189089, 57302, 276397, 266818, 66906, 260895, 131429, 132456, 210704, 253206, 159565,
    165684, 2953, 77629, 81484, 82665, 297724, 152241, 175613, 256937, 177133, 170484, 201592,
    192063, 147729, 320258, 154403, 285243, 101838, 29377, 25926, 220365, 43751, 243852, 247658,
    133848, 170975, 173312, 48997, 80604, 64774, 265343, 215609, 98810, 165217, 147200, 114218,
    226253, 261406, 112361, 66486, 65229, 65239, 146901, 173382, 131815, 248771, 100310, 120810,
    91968, 76587, 172868, 266319, 136977, 282977, 39272, 2082, 54617, 33713, 188953, 65446, 50373,
    56948, 37925, 85609, 101589, 77429, 121181, 165512, 173504, 11395, 284525, 135110, 90123,
    105972, 176840, 159228, 119145, 67665, 258754, 66067, 92289, 147572, 105271, 119180, 32385,
    110174, 247603, 275303, 123133, 170817, 13856, 38120, 253130, 176690, 15557, 104042, 132205,
    162436, 25033, 14133, 213734, 215226, 36134, 56731, 236221, 234985, 88902, 2625, 2078, 144180,
    48420, 163246, 271149, 165398, 243503, 220081, 11767, 166206, 11786, 185316, 132309, 57969,
    138042, 39359, 102952, 226742, 306164, 15192, 67632, 25479, 132371, 121636, 31944, 122175,
    54136, 266744, 39069, 123065, 215594, 256947, 153023, 170903, 13939, 332958, 156737, 197040,
    297786, 332964, 328687, 115746, 332977, 297824, 333006, 154545, 295269, 263105, 206645,
    297871, 167007, 244232, 167075, 16049, 210956, 278051, 233274, 314540, 87796, 259152, 312093,
    16212, 257720, 16228, 110547, 111751, 227371, 216769, 118611, 275982, 333019, 16754, 167476,
    333038]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [216854, 247749, 186563, 85775, 332407, 178459, 266182, 298041, 70472, 16865, 107602, 247770,
    190525, 268062, 160018, 273384, 216936, 244579, 211599, 254029, 208240, 333054, 32789, 272673,
    281548, 160074, 328301, 333071, 244604, 204355, 44732, 298111, 247829, 257990, 295049, 81776,
    332826, 311163, 157301, 278498, 301743, 298124, 240570, 184013, 17224, 59252, 70901, 294170,
    293663, 251983, 190671, 238803, 212376, 298169, 251286, 299671, 71035, 103177, 294189, 328306,
    149781, 302763, 332109, 157617, 333083, 283347, 282603, 193631, 265561, 88653, 187096, 328888,
    298371, 295634, 99304, 168068, 168095, 298412, 212706, 228524, 140663, 333099, 220879, 225462,
    220891, 285946, 288177, 245065, 72273, 145439, 132923, 72351, 168313, 7409, 163020, 168350,
    245075, 168372, 140762, 273826, 313479, 160266, 284723, 103238, 214180, 7652, 163031, 168433,
    233843, 268778, 294275, 224628, 61193, 298677, 280772, 96612, 282156, 298688, 288286, 168622,
    333106, 137066, 199114, 96680, 311306, 61439, 205826, 231569, 96701, 298719, 298729, 168685,
    279353, 279495, 298764, 280853, 279504, 298783, 264599, 30736, 277381, 305660, 189685, 97001,
    205134, 187662, 323936, 325863, 245852, 264664, 267176, 47062, 241894, 248386, 158694, 264698,
    187741, 333133, 19945, 288449, 248432, 206139, 333149, 264735, 221139, 256815, 47211, 125921,
    73611, 61754, 163974, 333159, 97324, 97330, 294959, 29635, 36904, 224737, 277640, 261198,
    333175, 142021, 333197, 272096, 108107, 113387, 269695, 302339, 301474, 333211, 208882,
    169522, 272186, 281327, 172502, 239981, 203111, 261680, 310985, 176186, 172537, 328128,
    299274, 333227, 97982, 299306, 191554, 74909, 142623, 176205, 328159, 281613, 225635, 333243,
    169643, 286723, 301568, 296358, 225661, 169685, 299333, 272754, 248607, 88300, 313208, 299356,
    328228, 126735, 126761, 281644, 269890, 211291, 109370, 50177, 299420, 49454, 210746, 102191]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [80207, 37830, 35271, 34174, 27593, 22542, 48212, 54368, 114050, 91358, 40869, 22809, 82098,
    50724, 119871, 98415, 91407, 80535, 38371, 443, 118895, 9188, 55027, 127315, 113816, 83527,
    209093, 242821, 27628, 29891, 22696, 235952, 214813, 63371, 103433, 129419, 86274, 49480,
    48163, 54937, 127146, 22919, 82060, 55015, 164316, 35310, 100225, 270113, 55219, 242900,
    163294, 31211, 252298, 250795, 89204, 9840, 9946, 240153, 11063, 243030, 82186, 9883, 183158,
    164475, 1042, 91790, 100259, 210839, 302052, 242879, 54395, 37963, 76838, 793, 64217, 76049,
    214027, 197437, 85320, 29927, 127220, 134087, 265749, 51145, 23951, 23173, 250937, 129511,
    88433, 82313, 35614, 55800, 23254, 102542, 85892, 49617, 55371, 37343, 243078, 129455, 136967,
    51161, 10475, 35837, 243014, 111140, 91740, 64567, 31485, 64602, 265439, 76775, 51651, 50934,
    91011, 1201, 76042, 109697, 231682, 91907, 37944, 41203, 55881, 1628, 188688, 81117, 175592,
    290935, 166103, 92112, 266393, 121250, 35805, 222425, 66922, 106298, 84281, 311090, 243395,
    166569, 68311, 114878, 192370, 160578, 100855, 127438, 55613, 1413, 41373, 76814, 82349,
    237106, 188681, 117879, 37594, 236616, 10869, 219650, 82229, 112109, 165173, 65070, 265775,
    311106, 159089, 51415, 309668, 65706, 196263, 65260, 155719, 91037, 258707, 176783, 41660,
    190125, 56835, 243762, 91992, 57855, 190235, 201465, 231211, 197756, 144963, 78240, 14273,
    186168, 67653, 112607, 58117, 34912, 156160, 192157, 271314, 51526, 132076, 211856, 166863,
    28655, 99007, 87654, 170882, 247637, 67301, 225169, 92454, 300144, 251836, 220374, 195541,
    82727, 243749, 159660, 159323, 134919, 101100, 203227, 55780, 111566, 54051, 144470, 159047,
    164801, 243219, 307459, 35724, 98768, 203321, 243130, 248752, 154212, 64905, 161244, 200219,
    30220, 3362, 232974, 243302, 247104, 78116, 57745, 207233, 53339, 28988, 191832, 56877, 2649,
    133721, 11714, 232431, 181658, 261642, 24441, 153173, 222534, 223412, 133740, 226192, 2113,
    247427, 48691, 122855, 247142, 128133, 235762, 252348, 56585, 243513, 206369, 42307, 185331,
    243158, 137831, 263343, 243209, 14220, 200329, 190241, 94145, 296439, 103582, 105996, 138477,
    250945, 77010, 89694, 248949, 115093, 92316, 102730, 77033, 14367, 238094, 290885, 295101,
    52029, 4629, 114615, 163637, 41840, 101358, 38105, 48887, 24826, 105678, 28663, 211402,
    287361, 305928, 211103, 112942, 77760, 12873, 102773, 67422, 85998, 177479, 4284, 284647,
    300266, 91159, 260959, 296473, 300422, 303944, 69602, 16151, 333261, 87820, 331938, 44117,
    308951, 212135, 90603, 332660, 113171, 300442, 116802, 280195, 293581, 107632, 295426, 227933,
    247776, 149474, 276726, 117061, 103132, 252444, 154760, 71004, 271517, 193289, 311649, 233666,
    311208, 209669, 45473, 280603, 333278, 280614, 100195, 300501, 174639, 7589, 262842, 245253,
    311237, 60139, 152812, 46238, 140817, 124483, 270792, 29558, 183117, 199149, 187597, 254966,
    332442, 255036, 46999, 310317, 301365, 97036, 255085, 158712, 146392, 322636, 245930, 311687,
    47146, 20047, 311512, 218542, 221194, 279581, 9018, 97458, 328200, 199397, 246182, 111774,
    251034, 260326, 315957, 47594, 311416, 119695, 328162, 333293, 255786, 300101, 142598, 52473,
    240044, 333298, 276142, 240115, 183799]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 214824, 54784, 214797, 49463, 104164, 55055, 143027, 229978, 80281, 27936, 99536, 63186,
    119813, 29956, 75527, 91427, 41008, 127135, 248908, 22624, 173110, 1061, 75605, 33547, 22655,
    10854, 52788, 243045, 944, 55511, 232092, 219707, 89561, 11114, 63819, 64036, 83382, 216106,
    24892, 91489, 10242, 84070, 10510, 156211, 258849, 32478, 270174, 285208, 123220, 249151,
    112997, 84058, 170362, 114159, 263194, 159027, 221521, 104803, 11507, 23960, 114316, 242253,
    87149, 87154, 65732, 53089, 98675, 57666, 120641, 80910, 65807, 241271, 306080, 258880, 41472,
    137520, 92201, 65980, 3555, 143155, 42350, 215383, 87256, 138875, 93902, 121684, 165914, 3159,
    136659, 82294, 101854, 262417, 163006, 295614, 244970, 256687, 79330, 236434, 46509, 174719,
    249164, 246442, 30884, 201270, 279647, 246842]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [102202, 54784, 49463, 214797, 30944, 91413, 55055, 80281, 66, 27695, 22624, 99536, 91489,
    229978, 91427, 22655, 23004, 54867, 1061, 75605, 63474, 56163, 55511, 22344, 232002, 219707,
    89561, 52788, 120256, 232092, 119721, 82194, 27878, 23050, 11114, 23708, 64036, 83382, 243045,
    40343, 84089, 84058, 159021, 1177, 84070, 55682, 64508, 50968, 263194, 80496, 117951, 242253,
    24342, 120641, 249100, 11899, 80712, 156211, 225145, 111617, 216106, 249151, 118413, 115573,
    3159, 48312, 282399, 83306, 63768, 1027, 127410, 243062, 99623, 219625, 215153, 232146,
    235670, 53029, 52966, 10637, 221521, 87149, 87154, 12109, 98685, 80910, 137465, 176488, 82409,
    51424, 222033, 134190, 258880, 41472, 154129, 145832, 272339, 78193, 11819, 128149, 143155,
    81340, 215383, 87256, 13125, 132350, 13164, 247523, 294985, 138875, 93902, 41814, 78608,
    175809, 165837, 115438, 270174, 285208, 165914, 68471, 127963, 274782, 300586, 116877, 81805,
    300400, 284237, 217103, 152361, 163006, 194010, 277261, 333319, 174719, 310255, 19795, 269345,
    194446, 304713, 246442, 296301, 30884, 201270, 246842]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 48227, 104164, 40828, 63186, 66, 119809, 22655, 27936, 229978, 91427, 9372, 75527, 127035,
    54867, 173110, 201549, 127135, 82194, 33547, 10854, 52788, 131776, 232092, 219707, 84070,
    170362, 32478, 55749, 266028, 64508, 23708, 55900, 54579, 296427, 120337, 65807, 249100,
    156211, 128443, 225145, 78666, 285208, 201399, 28707, 81036, 215155, 247062, 232146, 63819,
    53029, 81071, 114159, 159027, 104803, 114316, 242253, 87154, 247072, 57666, 80910, 215486,
    241271, 258880, 65980, 154129, 121538, 137823, 143155, 81340, 165528, 87256, 37424, 123004,
    166840, 121684, 84269, 29258, 175619, 78612, 123220, 252380, 303869, 84386, 3159, 313037,
    127963, 136659, 82294, 333340, 251962, 262417, 178635, 244651, 163006, 295614, 268596, 236434,
    264364, 299971, 158721, 19992, 284003, 27086, 326905, 250178, 111785, 169546, 276107, 332334]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [102202, 54784, 49463, 30944, 91413, 40828, 48227, 80281, 66, 104147, 22655, 22624, 27695,
    276158, 54867, 127035, 33547, 27936, 111077, 63186, 56163, 55511, 232002, 127135, 219707,
    232092, 80257, 48312, 84089, 84058, 1027, 159021, 1177, 84070, 55682, 114106, 50968, 83382,
    117947, 195286, 134235, 249100, 121538, 80712, 188735, 128430, 13582, 225145, 175619, 111617,
    216106, 118413, 332854, 3203, 83306, 28707, 164692, 28399, 63768, 215181, 27878, 215153,
    202552, 232146, 235670, 53029, 23708, 243045, 89649, 98675, 83796, 176488, 82409, 37919,
    258880, 171252, 154129, 3555, 11819, 121477, 128148, 11899, 215383, 13125, 25416, 36235,
    112634, 294985, 166840, 121684, 41814, 68253, 29258, 175809, 106685, 127963, 115694, 148392,
    274782, 26155, 300586, 116877, 262417, 271481, 128726, 324910, 248086, 194010, 264364, 311326,
    152681, 19992, 311499, 27086, 300063, 304713, 333351, 246201, 250654, 246442, 296301, 250178,
    332334]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [102202, 80207, 54784, 35271, 34174, 66, 37556, 27593, 49463, 22542, 114050, 232092, 82098,
    22809, 48214, 219417, 98415, 83323, 242821, 38371, 91358, 54867, 30944, 443, 91413, 40869,
    9188, 55027, 50726, 22624, 83527, 251, 113820, 232002, 27628, 54368, 30012, 48312, 235952,
    127315, 86274, 80257, 85320, 49480, 22919, 9969, 63371, 55015, 246959, 231710, 55219, 34755,
    270113, 9883, 31211, 243030, 9840, 29927, 242879, 793, 100259, 219500, 164475, 54395, 91790,
    11063, 55682, 237106, 28753, 52788, 83382, 23951, 214027, 40343, 170142, 111077, 55511, 54937,
    282399, 127220, 50934, 1061, 82349, 188688, 76838, 49617, 84058, 55780, 219707, 99623, 41203,
    53029, 50968, 164512, 10637, 82313, 104940, 28399, 27878, 1042, 219625, 10475, 56163, 102542,
    23708, 251651, 243045, 136967, 98525, 91011, 215181, 1027, 127410, 35614, 1236, 232146, 56017,
    55881, 188681, 1628, 111140, 23921, 112109, 64567, 37343, 272476, 222425, 294985, 110213,
    119250, 28655, 160578, 164688, 63768, 159021, 127438, 243062, 1413, 41373, 215153, 35837,
    1177, 202552, 117879, 55365, 159085, 114235, 65706, 98685, 131730, 176783, 56835, 57855,
    247427, 48691, 11819, 128149, 172892, 56585, 201465, 11899, 11924, 243158, 197756, 65579,
    163565, 189029, 14273, 186168, 156160, 192157, 130521, 232739, 83874, 271314, 32446, 66922,
    42598, 225145, 68255, 78612, 175809, 311090, 90320, 99007, 87654, 78666, 216106, 68309,
    225796, 77760, 12873, 118413, 143435, 24946, 127963, 184584, 83306, 34267, 203227, 100855,
    76346, 1466, 37594, 88681, 65027, 102591, 165173, 65070, 164801, 243219, 89623, 311106, 98768,
    137993, 89649, 196263, 12109, 12121, 232974, 243302, 247104, 83796, 41660, 176488, 82409,
    153152, 128094, 290846, 134190, 37919, 134235, 65429, 2692, 202481, 41472, 11714, 203677,
    235758, 181658, 222532, 249100, 247423, 78193, 2113, 122855, 128133, 86404, 240344, 202590,
    185331, 128160, 215383, 251769, 13125, 103582, 36235, 67659, 93694, 188735, 247523, 115093,
    92316, 121662, 241313, 29121, 290885, 195456, 122978, 138874, 41814, 4629, 166863, 243818,
    81491, 132140, 265431, 243395, 165837, 247626, 170882, 67301, 93318, 115438, 114854, 122707,
    92454, 305928, 211103, 177180, 181811, 14018, 67422, 67479, 177479, 39759, 68471, 82727,
    153633, 164102, 148392, 69125, 311135, 243984, 148464, 244166, 16151, 90603, 332660, 300586,
    280195, 293581, 116877, 227933, 247776, 70619, 282581, 103132, 81805, 195696, 284237, 123424,
    251321, 193289, 324910, 6734, 244917, 312727, 154807, 311195, 59988, 149865, 311208, 300374,
    245241, 245253, 311237, 60139, 46169, 292003, 248086, 248104, 194010, 333364, 314786, 333319,
    199149, 286238, 311326, 61466, 310255, 279536, 88078, 310317, 97036, 152681, 245930, 245951,
    239611, 73512, 47146, 9018, 281176, 311499, 97458, 300063, 304713, 249017, 246182, 246201,
    250654, 111774, 251026, 260326, 327858, 296301, 119695, 328162, 109113, 300101, 200756, 47943,
    240115, 47955, 201270, 246842]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [37830, 119871, 258482, 22344, 242810, 27552, 22655, 22696, 80281, 48163, 129419, 99536, 100225,
    75605, 55055, 29958, 302052, 120256, 197437, 197740, 210839, 23050, 109697, 37963, 219650,
    243762, 266393, 166569, 111617, 285208, 115573, 127146, 380, 76775, 51651, 28358, 55613, 1201,
    76814, 23860, 23255, 231682, 89561, 85892, 236616, 64217, 250937, 170415, 1757, 221521,
    242253, 87149, 3362, 303242, 78081, 53339, 43123, 65820, 57786, 28988, 145832, 133740, 226192,
    43227, 57163, 243209, 14220, 296439, 34912, 238094, 84281, 93979, 24850, 192370, 165914,
    85998, 296473, 274782, 16013, 87820, 26155, 163006, 7589, 140817, 19225, 174719, 46999,
    311512, 199397, 263001, 142598, 248581, 52473, 30884]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [27451, 258482, 22344, 27552, 242810, 80281, 246899, 9247, 31116, 129419, 22696, 9154, 48163,
    88426, 131651, 75605, 22619, 100225, 9538, 99536, 104147, 103911, 131619, 55540, 27936, 29871,
    276158, 48328, 120256, 127146, 380, 104496, 234891, 31470, 197437, 34363, 215487, 162679,
    252777, 249304, 13179, 35396, 163594, 175775, 132467, 166569, 103488, 222018, 55613, 23050,
    76814, 23860, 23255, 85892, 64298, 164555, 170415, 1757, 303242, 43127, 2041, 65820, 170455,
    57786, 28988, 138031, 224411, 120996, 197976, 133740, 226192, 121477, 121108, 184914, 121538,
    220117, 42307, 215367, 57163, 243209, 14220, 247169, 226872, 219834, 3881, 165914, 89882,
    93411, 177798, 26155, 140073, 134027, 158472, 174719, 26878, 19976, 260230, 199397, 142598,
    248581, 30884]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [37830, 31116, 80281, 127135, 22696, 127035, 48163, 100225, 80535, 29871, 104147, 27936, 276158,
    250795, 170075, 380, 197437, 266393, 121250, 127146, 109697, 54051, 31470, 250937, 11171,
    117981, 162679, 222033, 51827, 200331, 249304, 163594, 3881, 166569, 111617, 51651, 222018,
    1201, 76609, 231682, 51169, 85892, 265775, 1757, 240309, 90985, 43123, 65820, 170455, 243762,
    215487, 224411, 145832, 152118, 3555, 133740, 121477, 184914, 121538, 215367, 243209, 14220,
    112583, 102730, 34912, 238094, 87548, 128430, 215869, 67992, 13582, 77640, 106685, 89882,
    3196, 3203, 115694, 296473, 274782, 87820, 192763, 192979, 311483, 262417, 99274, 134027,
    264364, 26878, 255036, 19992, 187995, 328200, 199397, 263001, 142598, 248581, 52473]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [27451, 27552, 127135, 9154, 31116, 127035, 131651, 88426, 23221, 100225, 252454, 9538, 22619,
    173120, 31060, 40331, 104147, 29871, 380, 37607, 48328, 131602, 131619, 55540, 27936, 276158,
    91805, 120256, 162679, 100709, 222018, 76360, 104496, 55358, 234891, 215196, 31470, 11171,
    34363, 222033, 266393, 249304, 13179, 163594, 175775, 1201, 109697, 76613, 23255, 51169,
    23393, 64298, 164555, 146805, 265775, 1757, 41584, 240309, 101583, 43123, 243762, 215487,
    138031, 224411, 197976, 131112, 3555, 121477, 184914, 220117, 243209, 14210, 53423, 200331,
    247169, 35396, 226872, 87548, 128430, 219834, 3881, 225133, 67992, 13582, 4765, 84394, 89882,
    136772, 3203, 106862, 177798, 87810, 192763, 279678, 262417, 328043, 124512, 158472, 150706,
    19976, 187995, 199397, 52473]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [102202, 261378, 80207, 37830, 35271, 34174, 66, 22542, 50726, 127035, 48227, 40828, 127135,
    38371, 127315, 80533, 9500, 443, 164273, 232094, 164316, 129419, 54867, 55096, 63314, 104147,
    91595, 33547, 127146, 63371, 85320, 27936, 63475, 100225, 23221, 163294, 31211, 9588, 250795,
    82186, 63186, 50869, 256849, 231176, 183158, 235494, 258534, 1027, 63997, 99964, 114106,
    23951, 250937, 35570, 102542, 76838, 296427, 183013, 55682, 64567, 55015, 91011, 215181,
    55800, 51161, 231682, 41203, 53029, 23454, 129455, 54051, 10475, 37944, 266028, 23708, 91740,
    51651, 164692, 136967, 120582, 55749, 215155, 23254, 243014, 232146, 37594, 23921, 265775,
    23754, 81117, 89482, 155690, 290935, 114235, 57855, 249100, 51854, 29065, 184163, 271314,
    128430, 115301, 66922, 265439, 114878, 53523, 48444, 1011, 1134, 203227, 35614, 109697,
    237106, 11171, 243252, 98768, 92073, 215252, 37354, 154208, 309668, 65732, 155719, 56257,
    80880, 41443, 195286, 144258, 57745, 2533, 144245, 190125, 191832, 267534, 3555, 48689,
    121477, 24500, 56634, 121250, 29088, 14273, 192260, 80712, 112634, 156182, 316782, 294985,
    154176, 2881, 32446, 128443, 112767, 13582, 36408, 225145, 175619, 78612, 89044, 290162,
    247637, 78666, 67345, 257402, 305928, 303869, 84386, 67422, 195541, 285046, 54673, 284647,
    3203, 160578, 159323, 101100, 34267, 111566, 1201, 91902, 88681, 144470, 203840, 51718, 92542,
    307459, 311106, 185457, 65687, 215282, 215421, 165281, 56240, 219773, 258420, 76918, 78116,
    67623, 243762, 28525, 11711, 165380, 133721, 286852, 40442, 121049, 65980, 154129, 252348,
    128148, 201465, 202590, 317099, 221604, 87441, 11945, 197756, 185346, 14210, 200329, 25416,
    238072, 190241, 189054, 76741, 67653, 248949, 58107, 112607, 106043, 102730, 77033, 112461,
    195456, 166840, 50464, 121684, 210864, 41840, 77640, 42842, 101358, 38105, 203449, 28663,
    81006, 67301, 32557, 211103, 251836, 77760, 115590, 84005, 24965, 332854, 50040, 102566,
    25008, 135381, 28699, 333391, 327566, 291042, 303890, 216224, 115694, 139040, 291120, 296473,
    303944, 144581, 139177, 274782, 333403, 216498, 333261, 87820, 87830, 331938, 69931, 259216,
    113171, 192979, 300442, 193133, 294137, 280195, 262417, 279073, 333411, 149474, 178635,
    278630, 244651, 17153, 117027, 313296, 117061, 190637, 271481, 252444, 319016, 128726, 162959,
    193289, 324910, 289507, 311649, 193519, 71602, 233706, 262806, 71652, 299827, 217298, 79384,
    268596, 158104, 18301, 245241, 134027, 194010, 72521, 29558, 264364, 299971, 299990, 33081,
    264443, 61516, 223144, 333429, 36877, 266563, 153858, 97036, 286395, 245930, 19992, 269364,
    20007, 47146, 284003, 292515, 182678, 47227, 279102, 213218, 221194, 27086, 146353, 300063,
    189786, 201098, 333351, 199397, 246201, 255307, 296301, 47579, 205520, 301919, 250178, 142380,
    328162, 109113, 276249, 300101, 246672, 308549, 29740, 332334, 102164, 296382, 331236, 240115]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22809, 119871, 48212, 242821, 98415, 83527, 144828, 40869, 170075, 55027, 29891, 114050,
    119809, 27782, 113816, 91358, 91407, 242900, 55223, 48163, 86274, 49550, 229978, 173110,
    164475, 793, 9372, 34911, 197437, 83590, 214027, 38194, 31477, 1042, 252611, 83627, 28707,
    129460, 81071, 37963, 129511, 100259, 65706, 35805, 156211, 84281, 210839, 242879, 243078,
    27740, 100855, 51145, 230677, 76042, 23861, 188681, 10869, 55900, 111140, 309303, 64602,
    248752, 159089, 65260, 2428, 299545, 176783, 137520, 215762, 222425, 156160, 192157, 226882,
    123004, 32478, 87654, 166571, 68311, 174028, 272965, 224960, 76775, 56212, 50930, 81036, 1413,
    23851, 35837, 91907, 1256, 89576, 55881, 117879, 1628, 236616, 219650, 65070, 159027, 243130,
    189922, 257350, 196263, 76699, 3362, 192102, 243302, 235986, 176477, 144330, 165371, 215486,
    252306, 290846, 2649, 258880, 202481, 232431, 261634, 222534, 133740, 2113, 247427, 11899,
    185331, 143155, 247487, 78240, 58736, 103582, 93678, 186168, 250945, 66084, 238094, 290885,
    57439, 253039, 51526, 84269, 138695, 29258, 284891, 225169, 300144, 192370, 12873, 177479,
    4284, 284826, 163657, 324882, 91159, 49010, 318717, 260959, 249558, 78891, 177793, 178098,
    333340, 331972, 331987, 307800, 111417, 116802, 257305, 264009, 59214, 320884, 217116, 333442,
    264172, 238821, 214058, 233666, 6734, 311208, 295614, 174639, 152812, 236434, 282206, 199149,
    332187, 88078, 254966, 73397, 301365, 255085, 158712, 322636, 333471, 20047, 9018, 332793,
    260237, 97458, 328200, 169546, 21747, 181059, 333298]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22809, 119871, 50709, 91413, 48214, 30944, 98415, 40869, 242821, 170075, 83527, 48312, 31116,
    55027, 27628, 251, 80257, 91407, 22826, 113820, 55219, 48163, 22919, 219438, 86274, 242900,
    214813, 246959, 28020, 134835, 164475, 793, 29867, 270113, 243030, 215196, 214027, 300118,
    276158, 219500, 55780, 11063, 49480, 257831, 82313, 1042, 50966, 114050, 380, 28707, 98525,
    76042, 1236, 219595, 1177, 51169, 104571, 129511, 175592, 65706, 299545, 35805, 242879, 51145,
    76609, 76360, 84070, 56163, 188681, 1628, 10869, 111140, 188688, 112109, 111077, 219755,
    117981, 196263, 176783, 103528, 185923, 219809, 105031, 266393, 222425, 156160, 192157, 3881,
    175809, 166571, 216106, 68311, 12873, 118413, 177479, 3196, 50934, 104940, 63768, 1413, 99623,
    35829, 1466, 235670, 55881, 117879, 37963, 65070, 89623, 203321, 189922, 89649, 11565, 131163,
    155577, 3362, 243302, 91037, 243418, 83796, 82409, 153152, 65820, 170455, 2649, 202481, 11714,
    181658, 261634, 28537, 24443, 2113, 247427, 11899, 185331, 128160, 138397, 247487, 163565,
    103582, 186168, 238094, 290885, 226882, 51526, 41814, 171547, 29258, 249122, 99007, 87654,
    106685, 300144, 82727, 91159, 103008, 260959, 16151, 111417, 300586, 333474, 293581, 160046,
    99274, 264009, 333442, 264172, 45389, 233666, 6734, 59988, 311208, 279169, 124526, 295918,
    312797, 199149, 88078, 152681, 255085, 158712, 332235, 245951, 333471, 20024, 9018, 311499,
    293794, 97458, 304713, 300307, 328200, 246182, 250654, 111766, 260326, 119695, 333298]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [34154, 22809, 22448, 40788, 9523, 219438, 9325, 119871, 127018, 144828, 170075, 9214, 29891,
    52734, 83075, 27782, 119809, 242821, 63261, 55223, 48163, 88732, 214427, 49550, 257035, 31116,
    252651, 80257, 91933, 34911, 215186, 37980, 9372, 188626, 242879, 76609, 111133, 188681,
    55358, 83590, 129932, 98525, 23353, 1807, 270361, 59085, 28707, 80761, 136211, 55949, 27740,
    10169, 230677, 55645, 76034, 23861, 76360, 248908, 129460, 236616, 81071, 37963, 102606,
    28851, 281762, 144330, 243364, 226882, 92428, 92456, 271227, 68311, 165087, 24915, 3196,
    163657, 99945, 56212, 104940, 100855, 1413, 221777, 23851, 51145, 55838, 1256, 10869, 23283,
    159027, 219755, 225056, 51405, 226257, 200219, 189922, 53085, 11565, 65260, 12083, 12225,
    155577, 192102, 137430, 234896, 170455, 215486, 252306, 32247, 137520, 28537, 93642, 2113,
    56623, 51874, 138397, 318891, 58736, 78259, 250945, 66084, 58153, 290885, 57439, 29258,
    249122, 14983, 240260, 300144, 225189, 305270, 4284, 82294, 272965, 49010, 249558, 238416,
    197074, 178098, 270384, 331972, 193144, 257305, 160046, 70640, 94813, 317568, 198792, 99274,
    59214, 149648, 45389, 233666, 279169, 295614, 152812, 124526, 168521, 205138, 333503, 141574,
    301365, 301402, 292613, 117565, 181059, 321920, 173043]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [34154, 22448, 40788, 50709, 91413, 214831, 9325, 98415, 144828, 40869, 170075, 52734, 120074,
    83075, 251, 119809, 203533, 114050, 80257, 86269, 63223, 63261, 88732, 113816, 246959, 22919,
    55223, 214427, 674, 9214, 55027, 219500, 164475, 219438, 28020, 257831, 214027, 131619, 31116,
    270113, 252657, 215196, 300118, 29871, 191295, 55358, 37980, 31477, 129932, 380, 50930, 98525,
    76613, 51169, 1807, 136211, 76360, 1236, 56163, 111133, 235670, 219578, 89711, 104409, 89623,
    219755, 271287, 81136, 281762, 105031, 243364, 58711, 222425, 156160, 216039, 41814, 92456,
    216106, 68311, 270361, 165087, 300144, 177479, 3196, 67568, 76598, 104940, 127438, 23353,
    221777, 23851, 1466, 236616, 104571, 111140, 82229, 89464, 170420, 49604, 226257, 189922,
    11565, 176753, 98548, 56286, 12225, 176477, 131747, 176783, 83796, 170455, 134190, 137520,
    93642, 2113, 318225, 87070, 240344, 185331, 128160, 243153, 35805, 53423, 138397, 318891,
    161670, 78259, 192140, 251068, 249304, 186168, 89694, 163594, 105287, 57439, 3881, 257916,
    171547, 326557, 170892, 106685, 24887, 220374, 49955, 49010, 250339, 238416, 318553, 270384,
    208129, 111417, 257305, 160046, 333517, 45389, 233666, 279169, 295610, 124526, 88078, 189698,
    152681, 158712, 61702, 61798, 292613, 250654, 201106, 262527, 21741, 117565, 333524]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [34154, 102202, 66, 34174, 127035, 114050, 75571, 54829, 127135, 98415, 50709, 27661, 52734,
    30944, 33845, 91413, 40290, 80535, 40869, 54867, 251, 83323, 9500, 55027, 219417, 113816,
    235952, 27695, 88426, 170075, 54899, 80257, 31116, 29871, 55096, 9536, 48312, 232002, 246959,
    27936, 380, 63223, 63363, 22919, 129425, 131651, 23221, 219438, 119934, 9969, 318936, 49480,
    104147, 164479, 252657, 131602, 34755, 270113, 257831, 129892, 28020, 276158, 219500, 31170,
    243030, 120190, 37881, 11063, 214027, 170142, 1027, 28753, 50966, 91805, 215196, 131619,
    55780, 63997, 230655, 104940, 89566, 55682, 251651, 296427, 164692, 50934, 215181, 23454,
    160578, 77163, 1011, 51651, 28399, 63768, 127438, 23353, 84070, 188688, 83460, 102781, 159327,
    48444, 1134, 27878, 76613, 76360, 1236, 10475, 1177, 111133, 35570, 51169, 188681, 53029,
    265775, 89482, 117981, 147264, 48691, 56585, 87470, 249304, 222425, 177490, 148058, 28655,
    333538, 3203, 127349, 98525, 34267, 41373, 215153, 56163, 266028, 232146, 23708, 104571,
    111140, 82229, 65027, 155793, 11171, 170420, 219753, 34363, 309668, 196263, 56257, 155577,
    281762, 176783, 207233, 48537, 51827, 51854, 102439, 121477, 105031, 122866, 202590, 11899,
    184914, 11945, 56634, 121250, 29088, 14210, 200331, 13125, 198176, 189054, 186168, 34912,
    238092, 156160, 163594, 130521, 300143, 294985, 224895, 128390, 32446, 58953, 265401, 155348,
    38105, 265439, 78612, 175809, 249122, 243395, 326557, 247637, 110312, 86455, 216106, 68309,
    305928, 12873, 118413, 4765, 84394, 251103, 89882, 216117, 177479, 284647, 3196, 99623,
    109697, 76346, 1466, 37944, 23921, 88681, 92522, 165173, 65070, 164801, 159380, 77236, 89623,
    311106, 49604, 137993, 99977, 226257, 272476, 189922, 89657, 11565, 127727, 185218, 219765,
    258104, 240309, 166103, 83796, 65384, 82409, 170455, 243762, 215487, 11697, 134190, 197815,
    11714, 171252, 152118, 2113, 215513, 200201, 128133, 11242, 240344, 121538, 220117, 251751,
    185331, 128160, 11965, 243364, 53423, 138397, 163565, 135009, 36235, 67653, 176527, 67680,
    115093, 102730, 77531, 66741, 112457, 316782, 271314, 87548, 128430, 41814, 3881, 225133,
    215869, 112767, 43548, 68613, 13582, 37729, 257916, 42598, 138938, 119250, 42842, 265780,
    161826, 222061, 177410, 33794, 170892, 28663, 115438, 32557, 114878, 106685, 251836, 303869,
    135329, 15550, 165102, 84005, 220374, 53523, 28699, 219914, 32148, 112496, 333566, 68963,
    115694, 291120, 328187, 274782, 148464, 49040, 116125, 244255, 282564, 87810, 192763, 113171,
    192979, 193027, 208129, 111417, 311483, 300586, 333474, 280195, 262417, 160046, 161438,
    333575, 333599, 198809, 244651, 99274, 81805, 247862, 130607, 190637, 17289, 247911, 123424,
    333608, 193289, 333623, 324910, 140298, 123698, 328043, 45389, 71694, 276896, 212772, 245241,
    262842, 179181, 124512, 299487, 248342, 88078, 189698, 97036, 152681, 255085, 158712, 150969,
    245951, 333471, 20024, 280997, 152695, 61702, 61783, 61798, 255182, 292613, 9018, 311499,
    293794, 20291, 277682, 333632, 300063, 187995, 327812, 300307, 129820, 246182, 246201, 250654,
    251026, 272277, 135901, 327856, 333659, 47579, 109113, 276249, 300101, 310459, 278512, 52473,
    21834, 29740, 88839, 109307, 333674, 33486, 98295]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35271, 49463, 443, 37556, 54368, 22826, 83527, 54784, 22542, 50726, 120074, 22624, 31060,
    27628, 63261, 31211, 38371, 91595, 100225, 127315, 129419, 86274, 55015, 50869, 188636,
    231710, 80207, 242821, 9471, 63186, 55219, 54051, 250937, 30012, 127220, 82313, 41203, 76838,
    793, 23951, 64567, 211741, 88433, 65706, 172892, 311090, 9423, 136967, 159021, 219707, 1042,
    102542, 237106, 1628, 235494, 14273, 112607, 192157, 77760, 50040, 82727, 103008, 242879,
    84058, 91011, 1413, 1201, 35614, 231682, 35829, 37594, 111077, 307459, 276258, 98768, 114235,
    215282, 12109, 80880, 299545, 56835, 67623, 267534, 202481, 57855, 181658, 247427, 201465,
    197756, 189029, 103582, 80712, 248949, 58107, 29121, 290885, 112634, 232739, 195456, 122978,
    66922, 132076, 171547, 13840, 99007, 87654, 67301, 170943, 67345, 225796, 67422, 332854,
    291042, 148392, 69125, 16151, 300442, 293581, 103132, 59269, 18301, 248086, 310317, 19825,
    239611, 47146, 221194, 97458, 304713, 199397, 111766, 328162, 333687, 255868, 333524, 331236,
    240115]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [52905, 27451, 35271, 34178, 22853, 83075, 214831, 80336, 22542, 54784, 37556, 49463, 54368,
    63149, 75815, 80207, 22624, 120074, 22826, 251513, 83527, 29915, 27628, 188636, 173120, 38371,
    86269, 55015, 38449, 30012, 29892, 127315, 55219, 48328, 33547, 9471, 86274, 282399, 82313,
    222018, 164710, 234891, 23436, 22619, 76838, 793, 674, 111077, 211741, 65706, 311090, 40331,
    28708, 136967, 127410, 37607, 221777, 219707, 219625, 23951, 164555, 55358, 55511, 83874,
    247626, 122648, 24887, 143435, 85320, 242871, 54395, 184584, 84058, 127565, 91011, 10256,
    243062, 55749, 35614, 35829, 102542, 226039, 112109, 55540, 37343, 159085, 98768, 81136,
    121266, 98685, 101583, 43123, 67623, 290846, 267534, 202481, 137522, 57855, 181658, 197976,
    131112, 99733, 247427, 86404, 24500, 251769, 31921, 247523, 35396, 290885, 232739, 195456,
    328069, 4629, 87654, 171628, 67301, 170943, 86476, 225796, 177180, 77760, 106862, 291046,
    78853, 69125, 243984, 320772, 70683, 59269, 244917, 305693, 19825, 73512, 47180, 333700,
    249017, 111766, 201106, 328162, 281396, 333524, 240115, 136086]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [50206, 52905, 261378, 22853, 80336, 214831, 34178, 22542, 40788, 83075, 80207, 9325, 75815,
    63314, 50726, 22624, 100225, 63261, 88732, 188636, 31211, 164273, 127315, 50869, 214427,
    33547, 129419, 37980, 232094, 203533, 9423, 38371, 55223, 55358, 674, 250937, 40331, 443,
    231176, 164710, 54051, 76838, 52560, 129932, 86269, 136211, 221777, 102542, 237106, 41203,
    104409, 23951, 191295, 164555, 271287, 114235, 166255, 35396, 154176, 92456, 165087, 77760,
    24887, 64284, 25076, 127565, 77169, 91011, 10256, 10169, 37607, 55749, 31343, 203840, 271265,
    156024, 92542, 276258, 98768, 43092, 290935, 215282, 81136, 80880, 176753, 98548, 121266,
    102860, 131747, 267534, 57855, 51802, 77423, 130356, 24500, 143160, 25416, 118170, 58711,
    80712, 112607, 112634, 195456, 57439, 173855, 132076, 171547, 188749, 13840, 67301, 170943,
    243742, 30551, 195541, 291046, 78853, 270384, 271427, 220486, 320772, 300442, 329446, 254183,
    222901, 305693, 286395, 248414, 333725, 210531, 199397, 113456, 262527, 142380, 328162,
    328653, 240115]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [50206, 27598, 52905, 27451, 261378, 22853, 34178, 214831, 49463, 80336, 40788, 83075, 37556,
    63149, 9325, 183140, 22624, 29892, 38311, 63261, 88732, 33547, 22795, 22740, 173120, 48328,
    164273, 38381, 55223, 214427, 232094, 129419, 55358, 234891, 211741, 23436, 129932, 22619,
    222018, 164710, 54051, 23951, 164555, 40331, 86269, 77169, 136967, 136211, 127410, 10169,
    221777, 104409, 35396, 122648, 24887, 64284, 25076, 112246, 10256, 37607, 55749, 231682,
    31343, 64195, 219657, 145520, 112109, 191295, 51336, 64827, 276258, 43092, 81136, 81154,
    121266, 131747, 236581, 290846, 24443, 197976, 247427, 165451, 77423, 86404, 24500, 118071,
    143160, 247169, 118170, 136253, 118177, 31921, 247523, 112607, 290885, 135255, 216016, 83979,
    188749, 93274, 87654, 173940, 171628, 170943, 243742, 92456, 165087, 86476, 225796, 77760,
    67387, 30551, 291046, 78853, 69125, 107218, 221886, 270384, 275381, 220486, 320772, 70683,
    129755, 222901, 264228, 305693, 61997, 234380, 269472, 111766, 262527, 27319, 294724, 277928]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [22322, 90914, 261378, 37830, 144235, 40828, 91358, 170075, 22448, 83075, 54867, 27782, 63158,
    144828, 48227, 100694, 164316, 75625, 54344, 80533, 63273, 48163, 9214, 143027, 119890, 40886,
    50768, 172803, 146643, 50815, 31017, 76207, 63304, 9523, 52726, 235487, 34740, 9500, 75715,
    63345, 127315, 85531, 33592, 22796, 38381, 9464, 235922, 109571, 296674, 257035, 134058,
    33608, 214427, 37583, 285115, 55141, 119961, 31211, 127170, 10097, 27814, 188622, 63613,
    256849, 146694, 183158, 56107, 40453, 154147, 234875, 28707, 82131, 266028, 23478, 10337,
    206088, 76164, 191328, 63763, 134941, 55682, 240190, 137314, 31492, 38449, 23305, 91656,
    64035, 89711, 31470, 183013, 23063, 41203, 63824, 10869, 219637, 23921, 131372, 184642,
    240224, 143095, 129958, 196378, 100259, 50284, 55645, 109697, 76123, 250937, 170286, 55949,
    54035, 75837, 145520, 99937, 76598, 164686, 170305, 85892, 23729, 120337, 129511, 184585,
    1677, 10121, 55821, 236616, 226032, 54579, 83590, 56208, 1429, 215155, 23254, 55838, 55672,
    23861, 120614, 91933, 91740, 207376, 78053, 159204, 275314, 173686, 51351, 154212, 225056,
    51405, 92088, 93574, 161244, 104640, 53085, 242260, 222341, 285097, 31538, 30236, 236221,
    232965, 127764, 38630, 65876, 219779, 85943, 165380, 37919, 133721, 41695, 260802, 152905,
    50373, 152125, 11301, 159380, 236808, 243246, 159027, 48510, 243252, 1754, 37354, 138011,
    92641, 102606, 171071, 11565, 66503, 42095, 89747, 133696, 130406, 98548, 23770, 258422,
    267354, 76585, 252306, 82613, 136979, 11666, 267534, 56376, 3462, 40442, 134638, 28537,
    155893, 226192, 24021, 57860, 51482, 129986, 48550, 11331, 12463, 293955, 12019, 114386,
    14220, 243364, 138406, 57969, 153487, 105183, 240390, 225791, 290656, 68747, 313069, 191979,
    309738, 131443, 225046, 123054, 241373, 25774, 247603, 265780, 39623, 105654, 285208, 248784,
    177453, 320258, 77736, 190170, 111163, 35881, 42019, 207039, 312994, 80880, 41562, 215639,
    262141, 93614, 258104, 12328, 234985, 67623, 32233, 77350, 241271, 66577, 154129, 223418,
    240284, 30428, 56552, 109783, 112203, 252766, 171310, 183897, 184163, 267470, 121629, 94145,
    57230, 247501, 57232, 191896, 25544, 135153, 114431, 319137, 215744, 122127, 93695, 297701,
    13341, 84181, 77559, 118196, 145949, 42440, 242364, 42452, 51921, 200777, 232727, 192315,
    215793, 145960, 138532, 333729, 110113, 251796, 295119, 13460, 24596, 112743, 177004, 29199,
    130375, 153817, 14818, 293856, 166404, 118336, 215916, 42744, 211933, 13729, 52115, 77640,
    51615, 32478, 175603, 82685, 32501, 92428, 175619, 122708, 287361, 176690, 3091, 270231,
    68324, 177460, 166640, 175866, 221517, 24915, 203462, 143424, 220355, 290431, 195541, 59143,
    284583, 4782, 163657, 28699, 101852, 181642, 39203, 12364, 83694, 56476, 81280, 206395,
    127833, 200329, 12540, 14227, 176829, 37390, 251067, 93678, 266088, 67653, 248949, 105198,
    13285, 121636, 14367, 138080, 267553, 152078, 58153, 13344, 238301, 15327, 39449, 36308,
    143215, 122211, 14511, 183304, 58785, 176938, 88518, 185763, 88533, 145973, 177334, 232906,
    177346, 52012, 267615, 306004, 24610, 265401, 14733, 59046, 78399, 220246, 224222, 13665,
    83954, 249416, 4142, 118373, 68178, 144567, 87607, 88776, 270332, 270337, 290172, 94040,
    257396, 240260, 114912, 225189, 248813, 281498, 99032, 132166, 284633, 59085, 91161, 82294,
    272965, 48989, 25574, 189089, 295152, 15367, 181759, 14563, 51507, 93119, 240300, 312679,
    37723, 105392]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [122961, 122427, 137874, 147437, 271227, 290492, 113005, 67502, 113017, 88585, 82482, 207536,
    273038, 249538, 285271, 241704, 295196, 303890, 222637, 205719, 91177, 207605, 295209, 115746,
    203964, 249581, 320107, 203978, 244001, 227173, 159855, 332992, 238501, 161921, 295231, 15720,
    4924, 94455, 333748, 4937, 86480, 286940, 323554, 266426, 265476, 115904, 241780, 333773,
    333779, 267788, 216342, 161965, 279917, 300678, 304041, 295241, 115987, 177945, 333792,
    285492, 15922, 110484, 329816, 198432, 237632, 209795, 139516, 139560, 212166, 216595, 313875,
    216620, 295030, 207944, 320291, 119364, 273091, 318613, 159970, 154618, 167239, 280059,
    244397, 221920, 263731, 299584, 70163, 276686, 291269, 139674, 294073, 263813, 259291, 184775,
    87856, 333814, 192953, 291306, 178265, 333832, 107509, 214000, 333851, 295340, 178302, 295353,
    278541, 182145, 315373, 118998, 16754, 333864, 94592, 204308, 216825, 295391, 116773, 149174,
    178397, 294122, 333873, 333038, 333890, 110697, 193144, 333917, 238735, 79059, 178440, 178459,
    182193, 90700, 198750, 162866, 182209, 163781, 36671, 107692, 295445, 333411, 70640, 291459,
    237792, 317568, 244612, 186704, 44732, 5937, 216982, 52296, 264002, 295486, 333926, 271463,
    258443, 319976, 333943, 241109, 195713, 333954, 143463, 291547, 222883, 320210, 284230,
    295535, 128692, 17299, 217116, 333981, 190723, 244793, 145060, 59474, 213901, 294217, 186918,
    333985, 44861, 312285, 195736, 95317, 334011, 334023, 334033, 132764, 240639, 287809, 324916,
    95472, 312980, 254340, 325640, 334051, 45400, 95489, 295578, 59843, 217257, 325714, 271698,
    30611, 295610, 225375, 254372, 324948, 334073, 144803, 134688, 289593, 225401, 7062, 17866,
    254431, 325657, 212659, 182442, 225818, 187115, 232261, 26506, 295632, 228511, 217555, 26534,
    240650, 220853, 286847, 272751, 242474, 291920, 297009, 176063, 323730, 160248, 273826,
    160267, 295740, 284712, 248104, 152812, 323323, 274664, 292028, 212817, 334094, 18460, 317719,
    258167, 202898, 251994, 79511, 283599, 292138, 334096, 283625, 150378, 179246, 294309, 200517,
    295829, 293370, 141006, 235323, 96184, 295856, 235862, 153064, 294827, 264364, 19062, 8200,
    154938, 160314, 137066, 221014, 282206, 49171, 172217, 295952, 264443, 282654, 267141, 295973,
    295990, 303028, 325741, 294421, 320224, 312489, 8457, 174724, 318359, 182606, 262084, 290026,
    218098, 334113, 125374, 125406, 8625, 290724, 133060, 245759, 73168, 319063, 261158, 143762,
    294508, 320353, 150846, 334137, 248349, 179879, 288349, 321106, 175525, 311328, 272043, 36877,
    194365, 176082, 141538, 162312, 218287, 153858, 47045, 141574, 179967, 34711, 286341, 289024,
    19945, 334148, 274166, 125905, 195914, 317334, 296041, 221725, 187802, 301402, 97239, 284116,
    205842, 294959, 141804, 79920, 296089, 332251, 269425, 234395, 99416, 334166, 73822, 296606,
    182750, 99434, 304695, 180246, 62236, 293701, 262990, 318029, 108152, 296182, 269601, 231133,
    313175, 288530, 260444, 205982, 334187, 108300, 292799, 246388, 296236, 99918, 296249, 296259,
    225557, 261367, 206147, 334194, 142332, 296301, 199671, 242637, 74605, 242757, 260493, 267302,
    169557, 292833, 219065, 129160, 85180, 137105, 293193, 86249, 305236, 334209, 266001, 21690,
    332650, 334226, 29670, 334254, 319858, 102139, 334258, 225973, 142677, 109128, 334280, 296358,
    316114, 109200, 229843, 277928]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 22257, 75421, 27510, 80221, 214790, 127018, 75466, 37299, 248686, 127159, 235652, 50224,
    38276, 127140, 172724, 27666, 80286, 50724, 85304, 22596, 119934, 9372, 38288, 127135, 103763,
    22428, 48212, 50789, 242796, 54853, 119809, 103407, 22666, 40915, 127115, 55055, 9447, 127080,
    86953, 205, 63417, 29935, 88399, 38348, 134819, 151921, 30075, 27699, 144440, 170099, 267253,
    63186, 200184, 261263, 252611, 86718, 258534, 443, 256880, 275268, 222251, 88458, 35638,
    89379, 55115, 57637, 23563, 48385, 38752, 82370, 41406, 275240, 55593, 203227, 55791, 51145,
    129564, 82349, 91841, 30056, 265253, 50992, 134919, 1011, 131674, 112231, 104953, 55976,
    88919, 86844, 1256, 55881, 23708, 38594, 12133, 56732, 261717, 215470, 262170, 133996, 137507,
    137520, 272339, 2903, 221834, 166841, 132112, 121768, 77092, 118482, 224960, 82318, 54533,
    28136, 130288, 28053, 91015, 27740, 81036, 10169, 23845, 10206, 76034, 56162, 114173, 170504,
    63819, 164744, 109728, 80814, 219650, 10071, 173182, 283023, 147078, 12254, 1964, 209261,
    272839, 65849, 164969, 177217, 42179, 166163, 11786, 29065, 42516, 13542, 224104, 52026,
    173855, 211860, 24653, 144720, 262715, 24694, 154383, 238128, 171500, 105584, 43698, 200992,
    68342, 132616, 4284, 113039, 324882, 14166, 34860, 100855, 91902, 55861, 37594, 55900, 120546,
    65021, 170533, 11414, 104789, 64827, 190072, 80828, 51365, 35738, 161593, 266928, 325874,
    226257, 112366, 65654, 155678, 28833, 33919, 65247, 247072, 2337, 87017, 236194, 236096,
    12225, 225866, 192102, 2428, 234896, 247338, 290826, 145908, 25216, 257375, 12347, 231443,
    28988, 56877, 39252, 128102, 183051, 65446, 155917, 220097, 56572, 128148, 38842, 101589,
    201463, 50399, 101610, 104716, 241200, 258654, 138219, 50464, 115301, 49640, 252942, 148088,
    153368, 219849, 66199, 223740, 222492, 138261, 4104, 222604, 238153, 138303, 266119, 253351,
    294992, 122596, 81484, 284875, 226698, 66326, 316785, 41948, 146061, 41962, 67345, 106662,
    172927, 4220, 67387, 198082, 90409, 92497, 181877, 39112, 123309, 285046, 284647, 136785,
    24207, 283155, 332576, 116918, 334292, 149406, 26195, 332633, 332381, 198792, 87925, 59828,
    206969, 95553, 268455, 45529, 283385, 259535, 290631, 193738, 135599, 17956, 242453, 262228,
    132931, 103238, 95883, 60216, 270810, 233856, 245313, 295756, 302984, 19123, 224134, 306136,
    266382, 289999, 334317, 179818, 222104, 312504, 73194, 283936, 280916, 150855, 125723, 286325,
    183741, 334327, 20024, 169141, 133184, 183127, 317872, 304998, 324011, 134796, 180148, 62597,
    214227, 316024, 194735, 37093, 119473, 88165, 47630, 151615]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [27488, 155140, 127049, 104164, 102202, 249193, 80228, 75843, 225987, 33547, 160452, 108, 49498,
    64068, 35310, 158942, 184816, 28088, 22490, 219441, 111939, 99606, 64567, 54899, 52536,
    153248, 28380, 129460, 120207, 214812, 242821, 27936, 41008, 185213, 76814, 163294, 104524,
    38481, 266921, 247047, 1198, 100888, 112035, 65768, 53089, 251524, 120662, 121011, 148039,
    136272, 136324, 106797, 190181, 48444, 56132, 28148, 51114, 99616, 104452, 104431, 51161,
    1496, 23120, 183504, 83640, 92041, 215240, 188865, 84110, 41432, 297312, 128095, 183568,
    65980, 38817, 65532, 243202, 68603, 93883, 201385, 68010, 12680, 276404, 257639, 159600,
    66230, 106455, 106557, 137894, 287201, 138329, 101824, 40545, 41997, 202646, 289216, 201496,
    133848, 186126, 220586, 157249, 332062, 79151, 254041, 17144, 212574, 280456, 144063, 19014,
    288272, 174861, 158721, 97255, 73611, 187883, 126298, 47490, 52424, 135984, 313606]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [104164, 102202, 35310, 219441, 75843, 249193, 76152, 80228, 33547, 108, 129419, 49498, 40788,
    40963, 170159, 64068, 164273, 158942, 279724, 22490, 219482, 52536, 241988, 129460, 64567,
    27936, 23221, 185213, 28380, 213703, 127103, 242821, 41008, 30169, 99606, 226114, 279021,
    163294, 131044, 48444, 38481, 111566, 104452, 266921, 1184, 121011, 57855, 215358, 106797,
    101824, 48948, 159323, 104524, 38926, 28148, 51114, 99616, 104431, 51161, 83547, 23120,
    183504, 92041, 92610, 188865, 290935, 65229, 65828, 38964, 183568, 65980, 220095, 24500,
    121140, 104013, 230080, 87548, 203428, 257629, 93883, 201385, 12680, 276404, 301685, 243698,
    66230, 110261, 106557, 137894, 153214, 90353, 4228, 209831, 41997, 202646, 133848, 188847,
    332017, 332045, 332062, 17144, 186742, 117061, 212574, 208652, 273815, 332889, 134027, 288272,
    280829, 26811, 19428, 168939, 174861, 158721, 19992, 280983, 97255, 73611, 187883, 126298,
    21431, 52424]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [75403, 155140, 9435, 104164, 222124, 224839, 80228, 75843, 232485, 9379, 160452, 35310, 40788,
    225987, 55329, 86296, 158942, 184816, 99606, 219482, 111939, 153248, 226114, 120207, 214812,
    49599, 52536, 41008, 10031, 170302, 112035, 76678, 121011, 52547, 131044, 82334, 38927,
    266921, 83545, 100888, 145507, 64612, 12108, 221967, 131747, 100310, 203856, 65532, 215358,
    136272, 145040, 39718, 190181, 203543, 56132, 89527, 120604, 222025, 160930, 51114, 111959,
    99616, 104452, 104431, 51161, 88930, 134621, 76247, 56087, 64774, 93493, 215240, 241538,
    41432, 127732, 192093, 145550, 143197, 65828, 297312, 38817, 190235, 243202, 29110, 87548,
    68603, 93883, 249351, 257639, 38065, 23793, 159600, 119775, 106557, 12749, 66265, 153214,
    67170, 287201, 211436, 90353, 206412, 4228, 138329, 43014, 78805, 12974, 188847, 297304,
    272647, 233431, 157172, 320855, 289612, 280456, 174443, 7312, 217631, 273815, 19014, 332425,
    81933, 174861, 158721, 135984, 319838, 313606]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [50207, 75403, 222124, 9435, 102202, 119915, 33547, 219482, 80228, 232485, 40788, 164273, 55329,
    279724, 99606, 279021, 63261, 226114, 52547, 27936, 242687, 214812, 145507, 38542, 91461,
    82334, 38926, 160930, 111566, 170302, 51161, 23458, 88681, 65768, 3397, 120662, 100310,
    215358, 39718, 48949, 36123, 89527, 120604, 104452, 89566, 76247, 56087, 64612, 225727, 93493,
    92073, 221520, 197712, 65229, 219998, 241542, 127732, 192093, 103982, 282966, 145550, 171231,
    297314, 128095, 65980, 225110, 220081, 89105, 38817, 272366, 65532, 121140, 296881, 104013,
    29110, 87548, 201385, 2990, 210880, 257639, 301685, 318974, 23793, 119775, 66230, 110261,
    278622, 232941, 137894, 153214, 67171, 211436, 90353, 4228, 43014, 32594, 78805, 12974,
    272647, 233431, 332044, 320855, 117061, 289612, 174443, 174458, 217868, 332425, 240696,
    174861, 158721, 19992, 133356, 294663, 52424, 313606]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [88383, 127018, 34154, 37299, 102202, 164273, 40788, 248686, 242796, 127035, 127140, 127080,
    38276, 85320, 219482, 172724, 27623, 98396, 63186, 54979, 127135, 127115, 27936, 63417,
    119809, 242687, 55096, 33547, 158990, 146684, 83169, 120136, 40963, 22965, 41003, 109603,
    215079, 88399, 86798, 215011, 118908, 117826, 226071, 134819, 23221, 279724, 120387, 129419,
    29935, 100225, 57637, 176308, 91688, 83582, 164555, 76152, 36123, 136967, 82186, 49617, 85434,
    159323, 54533, 38926, 279021, 23454, 256880, 82318, 99964, 226114, 89379, 258534, 443, 55253,
    10169, 240245, 91011, 100855, 51161, 91841, 88681, 55468, 86899, 261263, 183830, 137281,
    48444, 1011, 28358, 63942, 34267, 64634, 23708, 241055, 137266, 104264, 225846, 81036, 38747,
    219933, 162695, 164493, 247002, 55976, 55749, 111566, 35614, 23458, 232146, 89576, 37594,
    55900, 81071, 265253, 80604, 136225, 130288, 203227, 88919, 114173, 30056, 23283, 300113,
    144470, 309668, 33919, 137520, 121060, 98711, 56562, 121140, 296881, 104013, 51673, 1134,
    155293, 23851, 248908, 30169, 1184, 197779, 104791, 225727, 219957, 11503, 154160, 65178,
    104829, 226257, 189922, 92664, 65247, 155719, 236096, 12254, 3397, 234896, 100310, 171231,
    133986, 2082, 121049, 163246, 272339, 121503, 101589, 201465, 29065, 137823, 121250, 57178,
    290992, 290805, 242351, 196826, 154316, 153368, 262715, 273022, 81484, 83979, 123065, 177432,
    93295, 331902, 84386, 67422, 164692, 10206, 1256, 170533, 51718, 92542, 92073, 92591, 137977,
    155660, 207056, 28833, 65685, 3301, 215282, 65229, 185888, 2337, 241542, 12211, 12225, 103982,
    2418, 84128, 247338, 290826, 1930, 209261, 43149, 251723, 272839, 65849, 285158, 215470,
    243762, 121365, 50362, 128102, 128125, 177217, 33713, 54103, 11786, 318225, 200201, 28551,
    190235, 24500, 270294, 285150, 198174, 242309, 12520, 242124, 58736, 78259, 102463, 132356,
    98734, 200923, 101260, 127857, 77010, 122915, 231483, 58090, 58117, 156136, 237790, 226882,
    132010, 177309, 43324, 138126, 308850, 31973, 248923, 281807, 92369, 214107, 192366, 189153,
    13542, 203428, 237968, 127873, 171460, 78455, 223740, 301685, 24694, 127889, 66230, 110261,
    137894, 291029, 177041, 153214, 166942, 192219, 284875, 114817, 316785, 251812, 32557, 123249,
    263503, 112981, 209831, 43014, 285046, 4284, 48948, 324882, 81117, 51737, 104998, 14204,
    155577, 192102, 144283, 132233, 172868, 230717, 32247, 236871, 65980, 220081, 135006, 128148,
    185568, 87441, 11965, 135110, 284198, 191698, 112427, 105996, 109996, 39019, 250945, 76737,
    66686, 66067, 207269, 57290, 137860, 316782, 58181, 210695, 267481, 78312, 110055, 226564,
    92338, 135222, 68516, 99783, 58802, 118255, 3741, 113882, 2835, 216181, 67781, 57439, 131429,
    50464, 121684, 25668, 132051, 210704, 210853, 36408, 177610, 68092, 134303, 159588, 118331,
    53477, 238128, 211372, 249425, 138303, 278727, 293912, 232941, 294992, 279846, 263093, 67171,
    12798, 191768, 284891, 172927, 177663, 102773, 4220, 68342, 118947, 67385, 90409, 49955,
    24965, 25008, 284647, 136785, 113039, 318717, 299564, 156751, 334337, 156809, 296473, 216277,
    294044, 181917, 90497, 207638, 274782, 177708, 333403, 241743, 318553, 279880, 159876, 296934,
    334358, 334381, 227226, 249615, 282856, 296986, 204040, 233197, 103068, 190488, 244332,
    334395, 227412, 334402, 318999, 116419, 334426, 312117, 174118, 256965, 227435, 178223, 44306,
    16430, 222825, 70191, 53604, 139699, 334440, 116623, 233378, 334448, 70296, 192979, 16657,
    300838]
private theorem eq49c0 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1, 0)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [118611, 227635, 332014, 334466, 216892, 291440, 272647, 273376, 262417, 94780, 313296, 191299,
    117061, 6210, 270509, 71233, 59579, 182362, 178896, 95438, 123651, 268368, 26387, 211677,
    45592, 289625, 334488, 17956, 124334, 290257, 174576, 245139, 79384, 268596, 291994, 332889,
    95897, 134027, 60216, 245313, 168521, 236434, 294275, 124563, 96027, 202937, 252015, 334503,
    334515, 35142, 152490, 182534, 179327, 158254, 334529, 302932, 284304, 293420, 135760, 265623,
    46806, 320252, 334552, 222104, 240696, 73194, 280916, 174861, 264599, 146340, 125723, 205160,
    97062, 158694, 187741, 19992, 47146, 321131, 169143, 169177, 183127, 255144, 182678, 61687,
    73611, 279102, 221219, 324011, 47374, 180173, 269450, 334564, 73839, 141911, 201098, 260258,
    239678, 129058, 151233, 142051, 310346, 242565, 62484, 20790, 294653, 180565, 240739, 223484,
    21088, 37093, 47552, 242592, 133356, 294663, 52412, 108786, 334578, 21431, 52424, 286647,
    299274, 109113, 248533, 300101, 278523, 210729, 142652, 334596, 293035, 113582, 275665,
    102164, 142821]
private theorem eq49c450 : m49c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1,
  0) c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1, 0)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [16, 22257, 75421, 80221, 35271, 75466, 214790, 85304, 235652, 80286, 48212, 127159, 412,
    103763, 38348, 63363, 50724, 9447, 170159, 22567, 119934, 54360, 200184, 108, 23951, 86953,
    775, 23023, 158942, 41304, 55115, 30075, 64567, 50789, 100746, 144440, 151921, 76838, 252611,
    170250, 146778, 22490, 35310, 27963, 129460, 213703, 80517, 29891, 28380, 55791, 231682,
    80814, 64228, 9372, 50992, 224960, 129455, 55881, 109728, 23120, 92610, 42179, 165398, 166163,
    38842, 215354, 221834, 276404, 171500, 106662, 202646, 14166, 188847, 40915, 136200, 134919,
    51651, 185213, 112231, 159330, 120604, 28148, 51114, 34860, 27740, 129564, 91902, 76034,
    82349, 170504, 37963, 120546, 219650, 11414, 185457, 265349, 290935, 146907, 56257, 247072,
    23986, 56732, 65807, 190125, 164969, 57855, 155917, 143155, 104716, 241200, 58908, 257629,
    52026, 211860, 68052, 144720, 66199, 4104, 222604, 243698, 145040, 77619, 123208, 146061,
    14983, 41962, 156475, 67345, 43698, 224388, 200992, 106797, 101824, 132616, 14074, 50040,
    123309, 77092, 334619, 293578, 116918, 149406, 26195, 332381, 198792, 167818, 244651, 186742,
    59828, 233666, 283387, 209738, 140455, 135575, 193738, 135599, 132931, 270810, 233856, 19428,
    312504, 168939, 286325, 288449, 280983, 213218, 187883, 180148, 237579, 176172, 172498, 47630]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 22261, 75421, 80207, 35271, 66, 48212, 63363, 27550, 9325, 50726, 54956, 412, 34174,
    119871, 232094, 119915, 82213, 219458, 54360, 63261, 9435, 144399, 23951, 86953, 22567,
    104147, 41304, 775, 55115, 252611, 151935, 287246, 88732, 82122, 170183, 80559, 9372, 215142,
    231682, 136907, 111133, 129460, 235494, 224960, 185213, 136211, 236699, 91902, 1452, 89566,
    160536, 237106, 23120, 188663, 213703, 92610, 236573, 78045, 210069, 165398, 166163, 93646,
    56972, 224340, 214441, 220281, 105640, 156475, 300144, 303869, 202636, 50992, 136200, 134919,
    51651, 129455, 104940, 28148, 51114, 27740, 37903, 100913, 76609, 120424, 63997, 53029, 76247,
    76838, 307459, 185457, 155690, 290935, 28851, 215421, 56257, 170455, 68494, 144180, 39272,
    54609, 57855, 144290, 225110, 240336, 28266, 128160, 243153, 38018, 68052, 301664, 68717,
    171452, 276404, 106357, 144720, 42704, 49732, 243698, 3047, 114712, 86436, 278622, 170474,
    90317, 198046, 112896, 145040, 77629, 266744, 39069, 249122, 28663, 123208, 89864, 14983,
    156462, 67345, 305928, 181811, 101824, 50040, 162436, 26195, 198792, 244651, 186742, 278498,
    233666, 209738, 225417, 270810, 124526, 19428, 294537, 286325, 187724, 245930, 288449, 280983,
    36904, 237579, 281327, 172502, 30821, 292863, 180769, 332842, 293557]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 22257, 75421, 50207, 80221, 75403, 75466, 214790, 54853, 9325, 235652, 48212, 85304,
    119915, 50726, 232094, 22428, 55329, 63692, 127159, 103763, 52547, 103407, 222124, 91461,
    297190, 27666, 27598, 50789, 38288, 100746, 103816, 144399, 86296, 151935, 38348, 37243,
    55115, 30075, 10719, 9372, 31570, 9435, 144440, 38752, 219501, 86327, 104953, 55791, 80814,
    64228, 214812, 50992, 55593, 224960, 89527, 160930, 28053, 48385, 170302, 111133, 145507,
    80517, 1964, 38817, 215358, 132112, 171500, 220281, 106662, 14166, 40915, 127565, 120604,
    136211, 34860, 51145, 129564, 76034, 76609, 82349, 89566, 170504, 76828, 23563, 11414, 64827,
    51365, 238160, 35738, 252798, 221520, 102831, 146907, 23986, 91947, 56732, 120662, 101525,
    145908, 261717, 297314, 231443, 128095, 164969, 39252, 262170, 129574, 225110, 166163, 93646,
    236682, 220097, 272366, 38842, 143155, 243153, 104716, 241200, 258654, 224104, 52026, 211860,
    24653, 173541, 257929, 144720, 266843, 78501, 23793, 222604, 144546, 209205, 177097, 89079,
    122750, 67345, 40554, 132616, 159660, 302206, 334625, 238677, 44527, 332576, 320855, 116918,
    149406, 26195, 157231, 167751, 332633, 206969, 217338, 280470, 135599, 270810, 217868, 334309,
    312504, 316634, 150855, 240768, 62597, 119473]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22257, 35271, 50207, 80221, 27499, 75466, 37555, 75403, 66, 34174, 214790, 27598, 54859, 9325,
    54956, 27550, 100666, 63363, 31570, 119915, 75674, 52547, 237888, 250795, 103407, 297190,
    170159, 91461, 232094, 31221, 63692, 247030, 54360, 38752, 9800, 86296, 237868, 63666, 31116,
    83246, 144399, 241977, 63261, 82213, 77163, 38589, 104940, 9435, 37243, 34803, 51651, 1027,
    236699, 111133, 104409, 235494, 93646, 220281, 219438, 40915, 120245, 160930, 100913, 1274,
    104571, 134621, 76247, 317419, 30348, 102831, 271287, 215305, 164969, 39252, 236682, 38817,
    215358, 38018, 104716, 84172, 144968, 232630, 156303, 171452, 173541, 266843, 222604, 174000,
    202636, 67568, 14166, 426, 89915, 136211, 215181, 28424, 76609, 89566, 51169, 55867, 76828,
    223573, 156548, 51365, 238160, 265775, 221520, 232591, 200219, 56257, 91947, 120662, 101525,
    170455, 11192, 225110, 165445, 240336, 243153, 258654, 296632, 191878, 15192, 58767, 192260,
    66661, 134000, 12593, 66705, 25621, 192150, 114506, 87548, 318974, 38065, 23793, 147406,
    198017, 114712, 209205, 249122, 89079, 89864, 24887, 303869, 67433, 318725, 253517, 238416,
    139604, 171864, 334651, 244438, 291312, 328815, 334625, 16865, 320855, 26195, 302735, 206969,
    71694, 280470, 60019, 95935, 124526, 217868, 18649, 292223, 146288, 320129, 312504, 294537,
    141560, 33324, 237579, 240768, 62581, 172498, 319123, 292863]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [221772, 22257, 27510, 80221, 214790, 37555, 75466, 37299, 75403, 91410, 235652, 27598, 27670,
    22666, 222124, 22428, 119915, 54853, 38276, 119809, 127140, 54979, 23097, 75645, 219482,
    85304, 127080, 9379, 22734, 242796, 50789, 38288, 109520, 91461, 40915, 127115, 63261, 9325,
    31059, 127159, 31580, 55055, 52547, 38348, 247037, 205, 86296, 214995, 11062, 83582, 120144,
    144440, 155093, 243119, 9800, 88399, 184805, 99964, 89379, 40788, 33652, 63701, 55593, 183190,
    184595, 226114, 633, 34803, 36123, 103443, 120604, 38542, 63186, 111959, 34911, 120257, 31673,
    240207, 57637, 48385, 1201, 51161, 249256, 164493, 55115, 50992, 38926, 104953, 34860, 170302,
    221487, 275745, 164638, 55253, 54533, 160930, 10169, 91045, 38752, 63819, 173182, 226539,
    133996, 132112, 275240, 120245, 1395, 170976, 89527, 130288, 203227, 55791, 23665, 170504,
    100864, 1496, 55881, 112081, 38594, 134621, 76247, 1312, 88681, 89361, 300113, 56732, 65849,
    128095, 272339, 11786, 101610, 200923, 192150, 87548, 210880, 127873, 4681, 24653, 173541,
    257929, 78501, 119775, 238128, 232188, 66265, 82318, 1656, 28053, 215173, 55976, 129564,
    88919, 56162, 55867, 30056, 64759, 214623, 207041, 265771, 82518, 137977, 92664, 238201,
    65279, 166054, 2337, 225860, 155577, 91947, 192093, 131747, 41635, 1964, 100310, 251723,
    152727, 261842, 102884, 241666, 92769, 39252, 262170, 163238, 166163, 93646, 236682, 121503,
    38817, 65532, 104716, 104013, 29110, 258654, 84172, 102697, 12520, 144968, 284198, 58736,
    90158, 189010, 14262, 134000, 250945, 66686, 111204, 237790, 66096, 137860, 226882, 176548,
    13542, 306212, 52026, 211860, 2990, 153368, 222492, 318974, 38065, 243693, 136303, 171500,
    144546, 161809, 122750, 278857, 1546, 225846, 81036, 91902, 76609, 89566, 114173, 1256, 80814,
    76828, 82370, 197802, 83640, 104789, 64827, 28814, 221520, 232591, 155629, 154160, 105006,
    184656, 165997, 50336, 33919, 155719, 146907, 130317, 247072, 236194, 127732, 3397, 192102,
    234896, 2455, 101525, 143197, 272839, 170455, 65828, 203856, 25216, 103847, 171231, 297314,
    231443, 50362, 164969, 128102, 128125, 177217, 51862, 42247, 220097, 185281, 272366, 185568,
    101589, 201463, 215358, 121140, 243153, 220144, 241200, 202527, 243202, 242309, 12564, 25448,
    307534, 57991, 92890, 191878, 163562, 283024, 92896, 58767, 58025, 92975, 76737, 290805,
    198197, 37677, 232630, 101688, 122168, 114510, 42516, 67948, 249351, 220223, 121744, 257639,
    138261, 23793, 198017, 138302, 110261, 106455, 278622, 226645, 232941, 12749, 294992, 166942,
    122596, 81484, 83979, 14868, 171594, 93295, 316785, 32557, 225174, 154403, 172927, 242156,
    307294, 156809, 115825, 275890, 144595, 241743, 235227, 244328, 334402, 318999, 250580,
    320741, 216677, 149016, 320207, 116623, 241093, 193243, 240615, 222867, 178697, 132642,
    204413, 36711, 298188, 228214, 322967, 206969, 268455, 225337, 217338, 7029, 224262, 217388,
    145077, 132785, 289612, 209727, 323108, 174443, 174458, 82931, 217607, 217631, 45861, 124567,
    319522, 33016, 317738, 319580, 18649, 153711, 224134, 8226, 332425, 306136, 146288, 320129,
    172243, 46741, 320252, 8531, 312504, 315889, 174861, 150855, 264599, 189672, 158721, 73839,
    229381, 288677, 240768, 62569, 62597, 214227, 239918, 119473, 133356, 294663, 47630, 213514,
    292887, 199860]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 27523, 75843, 160452, 127018, 119934, 22596, 9447, 103767, 225987, 248686, 111939, 10031,
    222251, 50724, 49599, 151921, 267253, 100888, 23563, 80228, 83244, 10772, 76678, 171479,
    131674, 38709, 51296, 164746, 112035, 284416, 223740, 134819, 23845, 104431, 163073, 89576,
    120546, 219650, 64612, 171029, 49677, 283023, 12108, 12155, 221967, 144483, 282976, 183051,
    11806, 50399, 138219, 136272, 66199, 159600, 4104, 78540, 105584, 253351, 67170, 331902,
    320177, 217202, 280456, 17956, 7312, 45854, 140662, 298480, 19585, 325666, 296831, 237568,
    151615, 151628]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [88383, 34154, 127018, 164273, 22596, 75674, 237888, 215079, 248686, 86953, 103763, 83169,
    144399, 222251, 214841, 83244, 170099, 11098, 51296, 309383, 33882, 23563, 171479, 31221,
    248908, 111133, 23458, 219650, 56087, 104409, 223573, 296881, 223740, 134819, 86327, 89915,
    136211, 222025, 100855, 23851, 1274, 89576, 88930, 55900, 120546, 64596, 225727, 49677, 35724,
    155660, 102831, 220005, 103982, 200906, 183051, 240336, 105925, 132356, 118176, 284416,
    166840, 50464, 4011, 262715, 4104, 66230, 220281, 105584, 137894, 177432, 175454, 67345,
    110313, 105722, 156751, 275875, 300786, 302735, 217202, 95553, 45529, 280470, 17956, 45854,
    334552, 240696, 141911, 20321, 313554]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 27523, 219450, 75843, 75674, 215079, 237888, 248686, 225987, 22596, 80228, 27604, 103767,
    111939, 144399, 151921, 10031, 100888, 50724, 9355, 49599, 51296, 86953, 54835, 221454, 674,
    41282, 10772, 112035, 223573, 76678, 171479, 111133, 11027, 256920, 159600, 105722, 54375,
    86327, 80397, 89915, 104417, 219618, 23456, 163073, 164746, 120546, 176439, 171029, 35724,
    215269, 12155, 221967, 282976, 144959, 200906, 183051, 50399, 57439, 14747, 287277, 136272,
    214441, 4104, 220281, 177065, 24775, 175454, 300786, 320177, 164140, 217202, 280456, 298295,
    319500, 298480, 217986, 320322, 19585, 296831, 237568]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [88369, 34154, 27523, 100666, 219450, 75674, 246916, 237888, 215079, 248686, 257546, 54835,
    219438, 22579, 83246, 144399, 221454, 51296, 10031, 1509, 9355, 48456, 111133, 11098, 674,
    131602, 223573, 171479, 266843, 31116, 31221, 164692, 219618, 38729, 55650, 55900, 41282,
    89593, 256920, 296881, 220281, 86327, 89915, 87363, 48383, 23456, 1274, 163073, 89576, 88930,
    104409, 11027, 64612, 176439, 155781, 219731, 170420, 35724, 165243, 184146, 12155, 103982,
    200906, 165445, 29045, 57892, 82636, 240336, 50399, 242285, 118176, 110029, 57439, 200285,
    67825, 14747, 4011, 192010, 214441, 147406, 66230, 105584, 3058, 177065, 177432, 24775,
    175454, 110313, 105722, 278888, 233102, 320177, 145410, 298295, 240696, 320337, 20321, 237568,
    239951]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [221772, 22257, 80221, 34154, 102202, 37555, 214790, 75466, 37299, 75403, 27598, 91410, 100666,
    54835, 54859, 63314, 219482, 127080, 222124, 9325, 164273, 119915, 40788, 127159, 85320,
    75674, 52547, 55223, 31570, 31116, 86296, 219438, 9800, 214995, 172716, 88399, 237888, 127115,
    40963, 215011, 237868, 31221, 63666, 63692, 215079, 38288, 83169, 83246, 144399, 134819,
    86798, 91461, 37243, 100746, 89379, 55253, 34803, 36123, 131602, 40915, 120604, 296426,
    184595, 279021, 10719, 23450, 63261, 51161, 38752, 183190, 226114, 77163, 54533, 57637, 38589,
    10169, 317419, 225846, 38926, 222025, 91045, 37594, 38594, 134621, 88681, 104409, 249256,
    55358, 215186, 85562, 153732, 82318, 127565, 23665, 155293, 170302, 76609, 1274, 89576, 55867,
    63819, 76247, 120257, 300113, 64612, 120245, 86327, 1656, 103443, 170976, 89527, 63905,
    160930, 48385, 100913, 1201, 111133, 23456, 1312, 223573, 28814, 102831, 93646, 84172, 122077,
    134000, 232630, 101688, 266843, 78501, 23793, 119761, 147406, 198017, 232188, 226645, 89915,
    136211, 104940, 130288, 215181, 64021, 55650, 163073, 55900, 30348, 64827, 207041, 156548,
    238160, 185851, 252798, 92664, 33919, 65229, 12225, 91947, 192093, 192102, 251723, 203856,
    171231, 297314, 164969, 39252, 262170, 166163, 236682, 220081, 51862, 220097, 98711, 121503,
    38817, 215358, 121140, 128160, 270294, 243153, 220144, 296881, 104716, 296632, 144968, 25448,
    98858, 57991, 226761, 177253, 15192, 159228, 78259, 250306, 80712, 66661, 222379, 127857,
    290805, 198197, 110029, 316782, 200285, 156303, 171452, 171460, 153368, 173541, 159588,
    225158, 318974, 243693, 171500, 222604, 220281, 137894, 161809, 177396, 67171, 258590, 209205,
    83979, 177432, 93295, 175454, 122750, 278857, 110313, 105722, 164692, 111566, 89566, 232146,
    221485, 82370, 214623, 104791, 155781, 51365, 265771, 170420, 219957, 35724, 92591, 221520,
    232591, 184146, 65685, 215282, 215305, 146907, 220005, 225753, 23644, 225860, 155577, 3397,
    240309, 103982, 92109, 234896, 120662, 131747, 101525, 225765, 1964, 145908, 170455, 261842,
    102884, 50362, 177217, 121049, 225110, 147005, 235527, 42247, 165445, 272366, 240336, 137823,
    57178, 104013, 258654, 66603, 318891, 12564, 198176, 284198, 92890, 191878, 92896, 105996,
    76737, 237790, 137860, 192150, 112461, 57439, 238124, 221803, 67825, 87548, 166840, 249351,
    50464, 121684, 225039, 67955, 215840, 210704, 118107, 68092, 24653, 53185, 219856, 144762,
    214441, 66230, 110261, 293912, 278622, 106496, 3058, 232941, 291029, 191755, 279846, 166942,
    166471, 123065, 14864, 171594, 316785, 32557, 225174, 78688, 159674, 156751, 318725, 216292,
    285313, 320286, 238416, 115825, 333403, 26036, 241082, 144595, 334670, 274514, 241743, 233102,
    318553, 315311, 334402, 318999, 227435, 178223, 171864, 139699, 216677, 334440, 334651,
    116623, 319416, 267935, 320756, 101948, 227635, 186536, 227753, 334625, 44527, 16865, 315485,
    17205, 298156, 319016, 193243, 240615, 318493, 190671, 228196, 249853, 206969, 71694, 225337,
    217338, 7029, 220748, 217350, 224270, 71718, 217388, 145077, 53678, 292127, 124567, 319580,
    18649, 72762, 284304, 292223, 153711, 146288, 320129, 265623, 334678, 283919, 240696, 294454,
    266353, 317857, 314599, 174861, 176077, 305700, 327457, 218648, 73902, 203041, 260258, 239678,
    33324, 240756, 21088, 240768, 119473, 209956, 133356, 133375, 294663, 334699, 313554]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [88383, 27499, 246916, 85304, 27670, 22428, 63186, 235652, 38276, 127140, 22734, 248686, 279724,
    221454, 155093, 83582, 242796, 33547, 219692, 38348, 633, 11062, 243119, 240207, 9379, 54979,
    55115, 50992, 34860, 55593, 100855, 55791, 111959, 133996, 9355, 109520, 75645, 81036, 55976,
    48456, 170504, 164493, 77987, 128125, 163238, 65532, 90156, 226882, 257929, 262715, 223740,
    24775, 119809, 104953, 28053, 55749, 35614, 248908, 88919, 1496, 80814, 31673, 197802, 11134,
    144470, 176439, 225727, 155823, 137977, 104998, 155660, 165997, 309668, 65247, 155719, 65279,
    241542, 143197, 65849, 231443, 200906, 272339, 11786, 29045, 128148, 24500, 198174, 242309,
    12520, 307534, 58736, 189010, 290992, 66686, 111204, 114510, 42516, 52026, 211860, 210880,
    127873, 301685, 222492, 138261, 38065, 238128, 144546, 12749, 177041, 122596, 192219, 78612,
    89079, 299564, 156809, 275875, 181917, 244332, 315316, 224537, 16657, 300838, 322171, 302206,
    268455, 17956, 320252, 334718, 312504, 264599, 125723, 36883, 141911, 229381, 62597]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [40, 88383, 27499, 22734, 127140, 279724, 33547, 83582, 54956, 54979, 241977, 219692, 243119,
    120387, 163384, 225992, 75645, 100855, 129982, 119809, 426, 48444, 2143, 104953, 48456, 82229,
    144470, 90081, 198174, 101260, 290992, 12581, 25621, 171404, 127873, 192199, 223740, 177065,
    155969, 1636, 55976, 1027, 55749, 127989, 170504, 219933, 1509, 30056, 1184, 161221, 197779,
    80604, 197802, 89623, 43092, 77987, 309668, 65247, 241542, 128125, 133996, 163246, 272860,
    272339, 11786, 29045, 128148, 195348, 57892, 24500, 38018, 170764, 12520, 307534, 105238,
    114506, 112812, 38065, 238128, 118137, 273022, 263093, 253517, 328686, 334721, 244328, 315316,
    192935, 334744, 70296, 214607, 45592, 17956, 124633, 252011, 320252, 8531, 334718, 312504,
    141911, 62581, 239951, 172498, 319123]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [40, 88383, 219450, 246916, 27499, 27670, 22428, 235652, 38276, 23097, 22515, 221454, 22734,
    85304, 31059, 127140, 83146, 155093, 9180, 187, 83582, 9379, 241977, 11062, 243119, 240207,
    55115, 63701, 50992, 34860, 9355, 22579, 54979, 184805, 111959, 171479, 75645, 55593, 51296,
    81036, 55976, 30128, 48456, 219618, 100864, 112081, 11098, 674, 164493, 50666, 65532, 90158,
    12581, 257929, 2135, 120539, 104953, 87363, 28053, 1027, 127989, 88919, 170504, 1509, 55881,
    129982, 197802, 83640, 176439, 104998, 165997, 100584, 173723, 56761, 143197, 90081, 231443,
    147126, 200906, 128125, 133996, 57892, 242285, 12520, 307534, 189010, 111204, 114510, 42516,
    52026, 211860, 210880, 127873, 42656, 222492, 138261, 136303, 106455, 144546, 177065, 156809,
    328686, 244328, 70116, 228214, 268455, 209727, 320252, 8531, 8597, 312504, 229381, 62597,
    239951]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [40, 27450, 27499, 219450, 23097, 134125, 22515, 221454, 22734, 54956, 22740, 241977, 83582,
    33547, 163384, 9379, 34840, 11062, 219692, 9355, 109657, 22579, 91594, 55115, 51297, 98525,
    111959, 131766, 129982, 426, 120539, 30128, 48456, 55749, 266926, 82229, 164493, 144470,
    90081, 231443, 50666, 251751, 290992, 12581, 111206, 171404, 192199, 278042, 177065, 225992,
    1636, 2143, 51688, 104437, 104953, 87363, 1027, 127989, 170504, 219933, 63842, 23120, 197802,
    11454, 89623, 43092, 3287, 184656, 237938, 77987, 56761, 83657, 143197, 222502, 147126,
    200906, 295143, 112155, 195348, 65532, 24500, 242285, 38018, 102697, 307534, 105972, 186168,
    185952, 226872, 114510, 175775, 106363, 273022, 253517, 328686, 318593, 315316, 192935,
    228214, 124633, 35105, 125431, 8531, 8597, 218697, 229381, 62581, 62597, 239949]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [246890, 102202, 34154, 34174, 83075, 164273, 54867, 98415, 40788, 144235, 27550, 219438,
    170075, 127080, 232094, 127035, 85320, 63261, 54956, 50801, 9325, 100666, 119915, 52734,
    119883, 40884, 50782, 33547, 63211, 80535, 203533, 34887, 129932, 9435, 9214, 31031, 9536,
    55096, 29867, 33845, 104147, 129419, 225992, 31116, 119961, 88732, 85434, 83323, 86798,
    215011, 134819, 63692, 215079, 146694, 109603, 91624, 38381, 144399, 40963, 261766, 185081,
    102389, 55246, 214427, 23221, 146718, 136211, 76609, 36123, 1027, 236699, 144139, 104571,
    23921, 236069, 219692, 89300, 237888, 77163, 23120, 89711, 104346, 114112, 225909, 161054,
    211741, 104940, 89566, 55682, 191295, 10529, 252454, 231682, 111133, 160536, 37944, 266028,
    55358, 215186, 214027, 55402, 104264, 234863, 31508, 10169, 55749, 120424, 64634, 279021,
    235494, 89915, 80761, 23353, 51169, 1134, 215173, 120582, 55900, 82229, 34527, 248693, 103477,
    51673, 185213, 98525, 30169, 63997, 232146, 1184, 23454, 164692, 221777, 23851, 35614, 23283,
    104409, 100913, 111566, 1452, 219933, 57860, 195348, 128160, 64827, 219957, 219755, 81117,
    114218, 51737, 112338, 51405, 65178, 226257, 112361, 271287, 176753, 171231, 50362, 290654,
    120853, 177217, 152100, 121049, 152905, 272860, 93646, 155893, 318225, 114408, 98691, 263320,
    240336, 11945, 243153, 29088, 144470, 30348, 92542, 155807, 11171, 170420, 243252, 221547,
    161240, 156093, 92641, 215282, 159158, 11565, 219998, 76699, 25127, 28879, 78053, 281762,
    247098, 234896, 247336, 101543, 144283, 76585, 170455, 25216, 31884, 243762, 215487, 266319,
    2082, 28537, 225110, 31734, 24021, 11767, 78198, 42247, 112155, 81280, 41735, 206395, 185572,
    77431, 121250, 198174, 12547, 318891, 58711, 105972, 184163, 119145, 78259, 267470, 205708,
    290870, 272878, 266843, 223740, 237991, 273022, 15055, 39671, 90409, 94238, 24234, 32148,
    159660, 88585, 68908, 49010, 265343, 261469, 89623, 98810, 154160, 185888, 146907, 34374,
    12225, 219773, 155577, 131747, 100310, 88902, 2024, 80474, 134235, 25287, 153594, 220096,
    41711, 200201, 28551, 77423, 24500, 13100, 11965, 84172, 15192, 25479, 90143, 80712, 109996,
    114435, 127857, 76741, 67665, 247547, 290805, 112461, 186198, 43324, 267481, 303133, 66809,
    118196, 68508, 200777, 226564, 143215, 135222, 122252, 138176, 105413, 110149, 156204, 138560,
    154176, 106201, 68578, 225039, 225791, 68092, 237968, 156303, 171452, 68747, 159588, 138270,
    38065, 106416, 147406, 148174, 49732, 118124, 130100, 232917, 219884, 220281, 83979, 161826,
    177097, 249122, 173285, 13840, 170484, 42891, 171594, 114817, 290162, 81006, 89864, 32557,
    221619, 92456, 216098, 165087, 105766, 98767, 67387, 122801, 67401, 303869, 84386, 161842,
    84005, 39718, 135381, 219914, 103008, 92520, 276258, 165231, 318945, 89747, 98548, 92109,
    200331, 98734, 105996, 92975, 290992, 240835, 93055, 112607, 147868, 121638, 241313, 114506,
    290901, 77559, 222548, 58263, 122955, 143367, 226430, 203787, 189153, 58305, 258658, 243390,
    161756, 216181, 211074, 32385, 128398, 266949, 202675, 173855, 265401, 13582, 14733, 253267,
    220244, 53185, 219856, 318974, 214441, 105556, 4099, 78518, 144401, 4128, 111333, 114742,
    170468, 128567, 232941, 78564, 148313, 177041, 279846, 166471, 132140, 101358, 39069, 123065,
    156462, 192061, 288977, 51641, 270361, 220365, 66417, 243852, 191808, 25008, 66436, 136785,
    3196, 284198, 115129, 112634, 132401, 230079, 210695, 155966, 52607, 184216, 176611, 232868,
    3685]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [203803, 287319, 291029, 153214, 89848, 38143, 201584, 177453, 105722, 106685, 3203, 291046,
    291062, 154495, 238357, 303890, 115674, 291093, 183910, 78829, 334337, 303908, 253517, 291120,
    78853, 291141, 238416, 106945, 203964, 94371, 207636, 274782, 334721, 159855, 233102, 334762,
    257250, 257122, 328376, 148652, 116174, 318749, 282564, 329246, 87810, 87830, 16162, 44132,
    237428, 116183, 313753, 270384, 113171, 49798, 203284, 182001, 334402, 291210, 334781, 318615,
    139604, 159970, 291222, 291247, 291263, 204234, 5394, 44306, 318760, 174172, 139699, 291306,
    116623, 220477, 334797, 212254, 208095, 291312, 195676, 208098, 16754, 273275, 276232, 167399,
    334814, 280165, 251962, 94628, 186563, 238765, 16865, 107602, 291440, 272643, 327720, 118660,
    36671, 330233, 214169, 315434, 26195, 279073, 160046, 221671, 213881, 160074, 275994, 94780,
    167751, 280256, 333599, 52296, 99272, 333517, 184013, 17205, 17224, 190637, 271481, 291541,
    318493, 291573, 254183, 311639, 291612, 291631, 71035, 149648, 135449, 247930, 291743, 71294,
    291772, 238857, 291781, 123571, 289430, 244856, 274624, 291814, 268264, 334818, 334033,
    287809, 140326, 334059, 45389, 206824, 301753, 270187, 157578, 334833, 282601, 193631, 279169,
    223465, 71694, 225337, 157634, 228342, 334854, 224262, 71718, 144803, 334869, 132811, 323109,
    45592, 334894, 124035, 17956, 72401, 291946, 245139, 18262, 291994, 26654, 217772, 275713,
    334908, 292028, 18426, 158157, 124526, 304418, 292127, 124563, 60329, 334926, 292136, 150378,
    194046, 35105, 154859, 202923, 189596, 292144, 140887, 304459, 179300, 198859, 235323, 233959,
    196344, 268925, 292204, 334529, 18708, 302932, 271910, 275147, 292223, 214387, 334939, 334948,
    205780, 18760, 315716, 286128, 334971, 60649, 334984, 124954, 262066, 60704, 334996, 335021,
    254726, 217893, 248296, 281988, 96392, 254775, 60805, 335028, 179508, 319643, 252048, 323849,
    297070, 329569, 282033, 317773, 198962, 204901, 237481, 72972, 240930, 79672, 335053, 280736,
    19002, 290026, 73097, 292287, 46796, 258472, 125421, 8531, 130730, 135777, 218173, 152632,
    301254, 283936, 266353, 319063, 317857, 301284, 292341, 194271, 320353, 179840, 19634, 19651,
    179879, 292428, 187617, 169057, 282495, 269299, 182660, 125723, 19915, 305700, 141560, 319697,
    179989, 19945, 335063, 269364, 239584, 269380, 20024, 281012, 292537, 285020, 221157, 221177,
    305166, 301402, 20163, 335080, 61702, 277560, 279102, 61783, 245969, 130834, 292569, 292581,
    310320, 33245, 255182, 221219, 292604, 292613, 301411, 292655, 158844, 175037, 237244, 143822,
    61997, 199230, 335101, 269472, 234395, 182724, 334564, 62080, 261198, 260258, 269550, 299112,
    320146, 307026, 62377, 191177, 242565, 223267, 218876, 143880, 180439, 62465, 108204, 206563,
    264817, 108300, 108306, 205487, 202060, 281237, 223484, 21088, 296267, 225557, 62581, 27109,
    47457, 169522, 333659, 262527, 272196, 47579, 172498, 239987, 292831, 292835, 260571, 126474,
    246575, 74684, 335105, 126512, 232067, 335134, 292863, 335147, 332842, 21478, 302462, 214590,
    225605, 325691, 279261, 288924, 278408, 219154, 292949, 52456, 292972, 276249, 181059, 276106,
    74926, 281379, 203393, 281605, 299333, 221286, 275665, 169788, 205587, 313208, 277928, 293052,
    318850, 144097, 335166, 335179, 175314, 293059, 335185, 293092, 129266, 21975, 335211, 136130,
    327906]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65c0 : List Nat :=
  [29815, 66, 22322, 102363, 261378, 40828, 22448, 75571, 27661, 48227, 219456, 144828, 104096,
    164316, 63314, 27936, 242687, 131576, 127135, 76091, 63186, 34755, 172724, 86269, 82213,
    27623, 9500, 172803, 50819, 54360, 9955, 134058, 55223, 285115, 55253, 31211, 100225, 196780,
    257035, 37583, 185128, 82186, 296674, 256849, 231176, 100758, 250795, 127315, 22965, 170183,
    252657, 247030, 146844, 256864, 89379, 82252, 129455, 154147, 263221, 117826, 235922, 225846,
    51297, 91011, 83590, 250937, 22868, 55606, 287246, 164555, 41304, 85562, 63363, 83169, 55645,
    137281, 159323, 80559, 155293, 89576, 23708, 188663, 64094, 240245, 99928, 109771, 1011,
    55726, 55976, 34267, 127438, 91841, 76123, 131372, 196727, 247002, 224312, 38926, 37594,
    91740, 137266, 109657, 214095, 48444, 109697, 120614, 23254, 38747, 170305, 35570, 221487,
    54579, 88681, 127361, 12144, 11192, 51651, 25076, 34297, 55838, 219578, 23264, 161221, 266057,
    309668, 127727, 241542, 3397, 176477, 225765, 267534, 137520, 295143, 76598, 1677, 28424,
    51161, 215155, 55821, 236616, 51351, 89482, 37354, 200219, 53085, 65247, 56257, 236573, 78045,
    65298, 103982, 267354, 163122, 81255, 65876, 121387, 11711, 177214, 66577, 56396, 163246,
    165398, 260802, 50373, 92809, 11786, 224340, 56623, 121140, 252766, 243364, 135110, 159228,
    240390, 177309, 226903, 13665, 3047, 13729, 175619, 265439, 202258, 106757, 248813, 29377,
    203462, 77110, 56208, 247062, 53029, 275314, 89464, 219950, 114189, 265775, 159027, 173706,
    2236, 215226, 159401, 225056, 311886, 155690, 189922, 3301, 284163, 80880, 41562, 30236,
    258104, 154270, 190102, 136979, 2625, 2078, 144180, 39272, 83821, 155079, 33713, 40442, 65980,
    154129, 56948, 249100, 220081, 87070, 240284, 98711, 39301, 137823, 87441, 121171, 127840,
    38018, 85618, 14210, 57969, 25416, 90123, 144981, 67632, 102463, 94145, 25574, 248949, 25606,
    289253, 29121, 237790, 316782, 189089, 122206, 66783, 237124, 36291, 235062, 145949, 115227,
    154316, 32028, 88533, 36054, 2835, 195456, 135255, 147653, 78399, 289204, 191979, 78455,
    131443, 191992, 148145, 53477, 289165, 293856, 53491, 219891, 29244, 66230, 191738, 232955,
    165778, 166451, 155969, 42842, 78612, 28663, 325579, 78666, 305928, 77760, 115590, 143424,
    202636, 247658, 211847, 163657, 14149, 67568, 335224, 161593, 160617, 36134, 65685, 1807,
    65229, 133700, 293939, 39168, 84128, 234985, 165380, 3483, 133721, 48689, 56552, 251751,
    293955, 12520, 183897, 191878, 112427, 121629, 189054, 247208, 31921, 93012, 105198, 12593,
    106043, 25621, 122175, 105271, 66732, 58153, 231494, 84181, 102229, 42440, 14452, 181759,
    192319, 250847, 214107, 105362, 148281, 58785, 101297, 289264, 57407, 77591, 58394, 88740,
    128430, 50464, 138235, 121684, 25668, 210704, 14684, 3969, 177610, 122427, 106399, 262715,
    42704, 293983, 166400, 249416, 42744, 131459, 106496, 137894, 191755, 3073, 266978, 265780,
    175613, 275303, 33794, 170817, 320552, 85970, 123208, 240260, 177663, 225189, 24887, 15119,
    332854, 39113, 284647, 4791, 318897, 106869, 279124, 156751, 327566, 296473, 294044, 333403,
    241744, 318553, 70110, 167199, 334395, 119389, 174118, 280059, 212215, 5502, 335239, 249707,
    299584, 53604, 334440, 241011, 107509, 154671, 192979, 220486, 335257, 275982, 278104, 227635,
    208143, 149174, 319436, 178459, 266182, 280195, 213856, 186671, 333411, 293740, 244604,
    149474, 311163, 244651, 313296, 298124, 79183, 294170, 264051, 319016, 190671, 319992, 333985]
private theorem eq65c0 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1, 0)
  c65c0 = m65c0 := by decide +kernel
private noncomputable def c65c450 : List Nat :=
  [44866, 59579, 328443, 95424, 228155, 291888, 59748, 45217, 254340, 325640, 123773, 230189,
    214607, 220779, 160199, 289593, 210674, 17866, 39814, 209738, 323680, 60019, 228632, 335277,
    79384, 212772, 268596, 60063, 46114, 95897, 273846, 168433, 29558, 168521, 18460, 202865,
    72586, 283599, 273886, 96027, 286008, 335287, 124688, 293677, 334515, 295805, 187463, 185011,
    293370, 294326, 141006, 335309, 294351, 268940, 273927, 284304, 294827, 293420, 335319,
    283724, 335335, 325419, 294364, 290336, 179483, 72908, 202956, 254829, 319676, 141164, 283794,
    294421, 293437, 335352, 265623, 294441, 222104, 240696, 316593, 174813, 245759, 73194, 314599,
    174861, 294537, 294572, 334139, 190973, 272047, 36877, 162312, 179941, 187741, 252203, 288449,
    321131, 191504, 180078, 47227, 73611, 163974, 126063, 36904, 62236, 293701, 218744, 294633,
    142051, 205401, 269621, 234463, 234530, 294643, 34110, 328116, 272276, 250178, 142380, 319858,
    117565, 102139, 109113, 300101, 142623, 74993, 321920, 334596, 293557, 29740, 248607, 332334,
    102164, 240115]
private theorem eq65c450 : m65c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1,
  0) c65c450 = m65 := by decide +kernel
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1, 0)
  (c65c0 ++ c65c450) = m65 := (fastChain eq65c0 eq65c450)
private noncomputable def c66 : List Nat :=
  [54772, 22261, 22313, 35271, 80207, 127018, 100777, 443, 27782, 63273, 22567, 54344, 412, 37830,
    22542, 100694, 48163, 119809, 127146, 146684, 75625, 9523, 127170, 203597, 775, 50726, 85531,
    99964, 23951, 215066, 296427, 242962, 258534, 9464, 188626, 29935, 100855, 63240, 91902,
    41203, 63824, 76137, 76838, 170286, 28707, 56107, 10121, 83732, 215142, 54051, 134941, 91933,
    10869, 64035, 261263, 240207, 261803, 93574, 185457, 155719, 236096, 56938, 201465, 29065,
    221604, 266088, 13341, 92428, 316785, 294748, 162436, 53523, 160578, 50992, 76760, 134919,
    91656, 136967, 28148, 101100, 37903, 203227, 40453, 50284, 23861, 136907, 1256, 1274, 226032,
    307459, 1754, 147200, 137977, 155660, 290935, 36154, 66503, 81154, 242260, 159204, 232965,
    1930, 68494, 57855, 151979, 260761, 56972, 54103, 101589, 138397, 238072, 201648, 190241,
    247501, 192140, 250945, 297701, 66084, 147572, 102730, 242351, 138082, 263292, 66096, 192150,
    294985, 57302, 210864, 77629, 67301, 300144, 24915, 101824, 263013, 284633, 24965, 195541,
    285046, 4284, 43787, 170975, 82294, 48997, 197040, 181917, 216892, 333071, 247829, 17153,
    278498, 117061, 264002, 70901, 271463, 289507, 233666, 335361, 295614, 245313, 153858, 97036,
    158694, 248414, 245930, 129058, 335384, 281327, 272754, 229843]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [54772, 22261, 22313, 52905, 80207, 34178, 27598, 50709, 22853, 214831, 100777, 27695, 408, 251,
    443, 113816, 22565, 246959, 197575, 50726, 54899, 152876, 146684, 136, 203597, 23951, 775,
    170038, 257831, 99964, 215066, 131619, 10655, 214849, 242972, 578, 206985, 136907, 296427,
    267330, 674, 230850, 262, 55027, 76137, 196593, 240207, 54571, 1400, 99623, 56163, 41203,
    183504, 63240, 136967, 28148, 83732, 127448, 134941, 112077, 261803, 332939, 155719, 185218,
    91947, 56938, 201648, 186168, 266818, 243742, 68311, 114878, 106862, 29915, 160578, 164760,
    50992, 76760, 105082, 51688, 10121, 28399, 101100, 37903, 203227, 215142, 76330, 76360,
    243014, 144863, 170499, 188688, 219657, 311106, 98768, 43092, 89657, 290935, 56731, 83796,
    176488, 134190, 57855, 223418, 56972, 2113, 11818, 11284, 101589, 143160, 138397, 138042,
    251068, 249304, 147572, 102730, 119180, 3821, 216039, 210864, 165684, 77629, 256937, 93274,
    203449, 326557, 170892, 166519, 247637, 67301, 106720, 101838, 24965, 25033, 170975, 131874,
    53523, 48997, 197040, 94330, 119609, 300442, 111417, 216854, 333071, 247829, 117061, 247862,
    289507, 311649, 295610, 88078, 153858, 83055, 97036, 152681, 335394, 158694, 248414, 246007,
    292630, 20291, 129058, 250654, 255307, 117254, 255322, 113456, 281327, 333227, 294724, 272762]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [22261, 80207, 27511, 52905, 37555, 34178, 27499, 27450, 127018, 37830, 27598, 214790, 54835,
    63273, 54344, 27782, 119890, 443, 75674, 48163, 31570, 164299, 76164, 120387, 38311, 197575,
    170126, 100721, 100694, 33608, 86296, 83582, 146684, 10285, 91528, 91594, 241977, 31221,
    33592, 9800, 34803, 127170, 75625, 119809, 91656, 222025, 63763, 9523, 83246, 34243, 234875,
    28707, 203227, 55672, 63824, 170286, 93574, 13341, 63158, 29915, 89322, 48385, 23861, 1274,
    152016, 23478, 76247, 184595, 43092, 41513, 138370, 220005, 91951, 1930, 176488, 56376, 56903,
    41695, 252829, 138406, 25448, 57230, 247501, 249304, 153817, 216197, 138734, 68212, 316785,
    243742, 251812, 52914, 99945, 56107, 54035, 40453, 248908, 1242, 241169, 64035, 145520,
    120257, 80604, 1754, 66503, 242260, 225860, 232965, 120662, 203856, 286881, 102884, 215470,
    41473, 57806, 272339, 101589, 215354, 109809, 258654, 14227, 66661, 215744, 185952, 122127,
    66705, 263292, 324461, 210005, 177004, 121751, 118331, 78501, 145569, 198017, 249425, 278622,
    68178, 263093, 209205, 92428, 14888, 24915, 220374, 195541, 113039, 192452, 318725, 119609,
    181917, 280125, 184775, 107692, 271463, 193243, 228196, 324916, 289507, 295610, 17997, 283625,
    319580, 204826, 283655, 320129, 8457, 8625, 168991, 153858, 284023, 284116, 134565, 141804,
    199358, 335415, 239949, 267302, 278523, 229843, 319921, 299351]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [54772, 22261, 22313, 27511, 52905, 27450, 34178, 27598, 54833, 63273, 22853, 100777, 50709,
    48163, 22567, 100694, 54829, 206053, 33608, 251, 27695, 38311, 164299, 134125, 100721, 170126,
    88426, 214790, 214849, 22740, 242962, 172716, 578, 127170, 31221, 113816, 34243, 215066,
    131619, 31655, 75674, 63240, 9523, 206985, 10285, 275241, 127565, 171007, 99623, 56163,
    183504, 54936, 120245, 2143, 77169, 89322, 28148, 260733, 83732, 131766, 63824, 196593,
    262667, 220005, 91951, 315121, 136253, 186168, 13341, 243742, 106862, 29915, 164760, 51688,
    56107, 104953, 76330, 40453, 98605, 76360, 241169, 188688, 64035, 219657, 243091, 181466,
    28795, 243218, 332913, 252798, 43092, 41513, 184146, 261803, 138370, 93574, 66503, 166054,
    185218, 262140, 56731, 232965, 120662, 83796, 176488, 65815, 286881, 102884, 219779, 134190,
    129574, 41473, 56903, 223418, 11818, 215354, 143160, 109809, 104736, 258654, 138397, 138406,
    296632, 25448, 198176, 306164, 249304, 185952, 66705, 163594, 216039, 41797, 165684, 221490,
    247637, 285208, 221517, 220374, 30118, 48997, 159761, 119609, 328730, 274514, 228196, 264228,
    217205, 168991, 88078, 305693, 218287, 153858, 83055, 125735, 333725, 134565, 262630, 169233,
    281090, 199358, 250654, 239949, 318651, 272762, 319921]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [54772, 22261, 22313, 50206, 52905, 27598, 66, 34178, 102363, 75571, 27695, 22853, 28020,
    104096, 219456, 27936, 88426, 214831, 22565, 50709, 235952, 54899, 63240, 22740, 63186, 251,
    54829, 100777, 27661, 214849, 54833, 82213, 38311, 111874, 29915, 34755, 246959, 22919,
    144828, 203597, 219417, 86269, 55223, 170191, 113816, 242972, 296674, 131619, 40331, 9969,
    206985, 302011, 127135, 152876, 50966, 296427, 188663, 287246, 63363, 22868, 37881, 251651,
    109694, 164555, 131602, 215066, 252657, 243091, 120245, 64195, 56031, 10285, 219500, 51651,
    260733, 99623, 98605, 76360, 34297, 23708, 188688, 127361, 48444, 127565, 50930, 28399, 28148,
    37903, 34267, 127448, 91841, 31343, 53029, 219578, 28753, 332913, 265775, 89480, 184146,
    200219, 173355, 309668, 54449, 143160, 13125, 136253, 224895, 266818, 225133, 81018, 106720,
    159327, 76760, 224312, 64284, 25076, 77169, 51297, 83732, 55606, 76330, 55645, 215153, 247062,
    1177, 1466, 56163, 112077, 170499, 235670, 80815, 23264, 219657, 49558, 114189, 215226,
    225056, 43092, 261803, 189922, 332939, 78045, 102439, 105031, 56623, 315121, 127840, 138397,
    135110, 90123, 198176, 186168, 89694, 31921, 35396, 135255, 114581, 216039, 24610, 41797,
    165680, 275303, 93274, 326557, 247637, 78666, 243742, 305928, 24887, 164760, 80559, 215142,
    1236, 38747, 144863, 170305, 215609, 11143, 28795, 165155, 164801, 159380, 41513, 311886,
    261406, 89657, 101482, 56257, 236575, 127713, 39168, 185218, 262140, 24386, 166103, 120662,
    83796, 176488, 65815, 172868, 286881, 219779, 200316, 28961, 48537, 2625, 11697, 134190, 2692,
    295143, 163246, 51802, 50373, 152118, 249100, 200835, 51854, 240284, 165451, 11242, 224340,
    11284, 39301, 56589, 251751, 121181, 104736, 85618, 14210, 243364, 241620, 57969, 138042,
    247169, 159228, 251068, 249304, 114420, 93012, 176527, 58781, 105271, 300143, 171354, 138616,
    25668, 58508, 257916, 42598, 265780, 175603, 215594, 320552, 173940, 170892, 191769, 28663,
    152092, 195403, 115479, 177663, 225189, 145737, 29377, 30551, 202636, 247658, 90427, 4791,
    52152, 25033, 131874, 48997, 106862, 34594, 159769, 294044, 119609, 328730, 244001, 333403,
    241744, 69723, 318926, 210956, 314540, 198494, 271427, 203476, 220486, 320772, 208129, 111417,
    311483, 280195, 70472, 333411, 70671, 44732, 247829, 198809, 153826, 247862, 222901, 328306,
    45217, 264228, 123698, 217205, 204593, 88078, 305693, 133157, 153858, 83055, 97036, 152681,
    172401, 333725, 20301, 277682, 103309, 327983, 293701, 250654, 255307, 113456, 239949, 135935,
    246485, 333227, 310453, 313342, 202102, 293557, 29740, 294724, 272762, 335425, 231156]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [40869, 261378, 262, 91413, 232002, 83128, 82252, 80336, 172803, 136, 127315, 40290, 22448,
    197575, 31211, 246976, 40828, 231176, 170038, 230850, 63314, 380, 50869, 76137, 10655, 172724,
    256849, 1400, 10121, 240207, 63223, 34225, 270113, 236616, 170142, 85562, 250937, 104239,
    117760, 127349, 55976, 10256, 120614, 55821, 111140, 34363, 290935, 91951, 77629, 256937,
    77760, 160578, 50992, 80744, 225846, 91011, 55780, 37607, 155293, 84070, 134941, 64228,
    203840, 238281, 65687, 1780, 65229, 80880, 3397, 176473, 66564, 57855, 65980, 56938, 37925,
    25416, 201648, 25574, 102730, 222425, 29121, 237790, 316782, 195456, 119180, 324461, 43501,
    41814, 215869, 43548, 42842, 38105, 68272, 29292, 68311, 114878, 251836, 68963, 197040, 94330,
    318553, 263105, 259216, 91215, 192979, 216854, 333071, 244604, 81776, 298124, 79183, 145410,
    189685, 97001, 47062, 150969, 248414, 288449, 239704, 110959, 117565, 292998, 240115]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [37556, 30944, 63149, 40869, 261378, 83128, 80336, 232002, 22795, 50736, 172803, 136, 40290,
    246976, 262, 183140, 170038, 119532, 230850, 91413, 22619, 170142, 10655, 119934, 380, 214980,
    1400, 76137, 41175, 54936, 34225, 172724, 270113, 10121, 243062, 104239, 80744, 127349,
    164710, 55811, 111140, 234891, 23436, 34363, 85609, 128133, 172892, 258654, 111661, 209151,
    256937, 123152, 122648, 160578, 50992, 22880, 55976, 55780, 10256, 37607, 155293, 175465,
    134941, 64228, 181460, 243218, 1780, 65229, 171080, 220005, 91034, 236581, 66564, 161628,
    161638, 37925, 99733, 128218, 201648, 118177, 222425, 237790, 230063, 316782, 3779, 41814,
    215869, 43548, 112770, 77629, 38105, 221493, 84333, 114854, 114878, 86476, 251836, 225796,
    276469, 318553, 263105, 221886, 91215, 192979, 216854, 81776, 298124, 81805, 152366, 145410,
    140298, 325863, 125765, 47062, 335447, 158712, 150969, 234380, 110959, 27319]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [27511, 27450, 134125, 9523, 261378, 48163, 172803, 63314, 80336, 152977, 40828, 22448, 206053,
    231176, 170142, 250937, 75625, 85562, 164299, 172724, 27623, 54936, 41270, 262667, 100721,
    225846, 89322, 226166, 155293, 131766, 120614, 89576, 221487, 91951, 172892, 121140, 252766,
    258654, 32478, 77761, 2143, 51688, 154147, 10256, 1274, 64166, 64035, 155296, 181466, 51351,
    243218, 232597, 65685, 65229, 66503, 171080, 220005, 166054, 3397, 297630, 176473, 225765,
    56840, 81255, 147124, 83821, 41473, 65980, 29045, 98711, 48550, 65564, 118071, 137823, 278022,
    25416, 14227, 128218, 115055, 14257, 185952, 32302, 25574, 106043, 29121, 237790, 192150,
    58153, 316782, 324461, 215869, 68272, 50008, 29292, 32531, 325579, 275361, 12838, 296473,
    318553, 333261, 244604, 81776, 298124, 319016, 190671, 152366, 168991, 272031, 272047, 97000,
    288449, 239635, 151121, 229378, 319921]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [27450, 30944, 9523, 40869, 134125, 9247, 80336, 232002, 152977, 35499, 50736, 262, 22448,
    22795, 206053, 31221, 183140, 170038, 170142, 63314, 22619, 214980, 85562, 41175, 54936,
    48263, 380, 270113, 76231, 131766, 234891, 185166, 34363, 164299, 117760, 225847, 226166,
    84068, 111140, 155296, 262667, 23436, 156548, 171080, 91951, 40398, 100024, 112203, 252766,
    111661, 147572, 32478, 122648, 719, 160578, 2143, 51688, 89322, 38589, 22880, 55780, 10256,
    37607, 155293, 80431, 215103, 1274, 152016, 64166, 181460, 238281, 284163, 220005, 91034,
    297630, 56840, 236581, 23790, 99733, 29045, 98707, 65564, 278022, 101241, 128218, 215744,
    185952, 118177, 32302, 93005, 25574, 106042, 222425, 112649, 3779, 324461, 41814, 175775,
    177133, 68272, 84333, 50008, 29292, 325579, 275361, 12838, 68311, 276469, 69001, 318553,
    221886, 333261, 81776, 81805, 217078, 152366, 168991, 272031, 272047, 30736, 141509, 234380,
    239635, 151121, 110820, 292998, 256126]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [40, 22261, 52905, 22322, 261378, 27499, 27598, 34178, 102363, 27450, 214790, 219450, 119890,
    54859, 54835, 219482, 63314, 144828, 134125, 63273, 40828, 48163, 22448, 27695, 164316, 31570,
    164299, 88399, 75674, 33592, 31221, 63158, 103816, 55223, 241977, 9634, 76164, 34755, 257035,
    91528, 134058, 33608, 91594, 86296, 31211, 22740, 296674, 55253, 34803, 127170, 37583, 100721,
    34243, 578, 164555, 83169, 83246, 154147, 88458, 29915, 51688, 83586, 252610, 250937, 31655,
    317419, 75625, 155293, 10285, 85562, 129982, 51297, 252657, 222025, 63763, 55645, 184595,
    225846, 38589, 38926, 23665, 38747, 31343, 152016, 55672, 89576, 226114, 213680, 129958,
    225020, 196378, 104953, 55606, 40453, 91045, 51161, 131766, 1242, 1466, 1274, 76247, 88681,
    155296, 161221, 223573, 120245, 1636, 2143, 104437, 89322, 127404, 55915, 48385, 171007,
    23861, 127989, 163073, 63824, 221485, 120257, 93574, 48406, 56903, 138406, 296632, 66661,
    185952, 32288, 122127, 226872, 102737, 171404, 153817, 145569, 138734, 220300, 99945, 25076,
    91656, 56107, 54035, 104369, 170305, 64739, 1312, 181466, 51351, 156548, 173706, 43092, 41513,
    184146, 261803, 138370, 65685, 65298, 220005, 241542, 231435, 262140, 91951, 3397, 154270,
    159204, 232965, 131844, 225765, 176488, 131930, 203856, 102884, 219779, 188780, 56376, 129574,
    56396, 295143, 65980, 240284, 215354, 65564, 251751, 66603, 14227, 25448, 183897, 67632,
    159228, 57230, 247501, 249304, 186168, 89004, 12581, 276208, 106043, 66705, 147878, 13341,
    316782, 32032, 39539, 177004, 153368, 191979, 192199, 173541, 173556, 278042, 48824, 78501,
    216197, 144762, 293856, 215916, 198017, 137894, 32049, 13729, 177065, 202258, 106757, 203462,
    77071, 30118, 25997, 4349, 82482, 56208, 120614, 23456, 64195, 64035, 54579, 275314, 64858,
    238160, 1754, 225056, 101465, 93594, 53085, 66503, 242260, 166054, 23770, 225860, 103982,
    176473, 163122, 120662, 65393, 286881, 215466, 65876, 82613, 317425, 173415, 11711, 262170,
    155079, 41473, 57806, 252829, 40442, 223418, 220081, 215513, 165445, 56552, 64952, 38817,
    92244, 121140, 137823, 127833, 315121, 112203, 109809, 296881, 104736, 258654, 243364, 12540,
    176829, 198176, 121629, 192250, 222379, 266088, 66067, 105198, 25606, 85642, 29121, 237790,
    66732, 137860, 192150, 58153, 189089, 223436, 324461, 240417, 216006, 128430, 112743, 223620,
    105483, 121684, 25668, 175775, 225132, 210704, 253252, 122427, 24653, 24663, 118331, 225158,
    225046, 138953, 166400, 249416, 66230, 278622, 106496, 211929, 270231, 248813, 58580, 281498,
    202636, 163657, 14142, 236116, 156751, 192452, 318725, 296473, 297806, 328686, 69200, 334670,
    227173, 238501, 241743, 318553, 167239, 280063, 171864, 280125, 116530, 53604, 184775, 192935,
    197317, 237792, 123347, 319016, 240615, 190671, 223930, 228196, 6548, 254340, 217205, 235273,
    217350, 302272, 7084, 17866, 39814, 17997, 72586, 283599, 136359, 187463, 185011, 319580,
    204826, 141006, 283665, 294827, 293420, 320129, 265623, 125431, 334704, 8597, 205039, 8625,
    73194, 130784, 294454, 316634, 314599, 298871, 197481, 294478, 174861, 261158, 301384, 321131,
    229253, 155052, 73591, 61741, 134565, 73637, 281090, 141804, 218630, 126129, 73822, 296606,
    319080, 62113, 73902, 208696, 240768, 260473, 239949, 260493, 267302, 318651, 133356, 133375,
    319123, 294663, 219065, 137105, 288824, 21465]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [221772, 29815, 37555, 38326, 219456, 231176, 172803, 247030, 54344, 76091, 9800, 183863,
    206088, 250795, 30012, 22796, 214889, 80559, 183190, 82213, 52914, 127565, 89527, 55976,
    100956, 85892, 89445, 267534, 57969, 98858, 144981, 122077, 110029, 58117, 131443, 289165,
    13665, 249425, 161809, 48444, 234875, 170976, 1201, 109697, 10436, 34297, 55821, 219657,
    91740, 300113, 89480, 159401, 92088, 200219, 189922, 65247, 215424, 80880, 39168, 207376,
    127732, 170653, 1930, 77350, 262146, 121387, 11192, 164969, 137520, 163246, 87419, 98711,
    215744, 31921, 203773, 12593, 240390, 176968, 4707, 53477, 68178, 211390, 318897, 273038,
    119609, 285327, 70106, 315316, 193243, 324916, 206967, 295610, 214607, 124633, 293673, 124809,
    268940, 153711, 8457, 283919, 73168, 141911, 62236, 293701]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [29815, 37555, 40848, 50709, 88430, 54829, 127135, 22853, 104096, 219456, 38326, 75571, 231176,
    22515, 163400, 247030, 27661, 172803, 206088, 113816, 258397, 183863, 213703, 86030, 35499,
    76091, 215066, 164760, 28148, 80559, 260733, 99623, 80431, 89480, 89204, 22579, 214889, 48444,
    224312, 100956, 219657, 109657, 159401, 65239, 171080, 87419, 57969, 135110, 306164, 223453,
    191738, 32090, 82213, 127565, 77169, 28424, 109697, 23254, 175465, 56163, 219578, 219613,
    28795, 114189, 237938, 200219, 189922, 80880, 39168, 127732, 170686, 81255, 262303, 262146,
    120982, 267534, 144180, 3483, 39272, 137520, 163246, 165398, 57017, 98711, 114327, 101241,
    247169, 25416, 144981, 14257, 114420, 215744, 31921, 248949, 163594, 112649, 114581, 216039,
    165680, 220227, 289204, 4707, 131443, 191992, 53477, 13665, 293983, 68182, 13744, 112981,
    145737, 115590, 220374, 318897, 119609, 285327, 186671, 333411, 94843, 264228, 214607, 174449,
    124633, 293677, 321037, 293437, 335352, 46859, 294537, 73539, 191504, 180078, 262630, 293701,
    135935]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [221772, 75403, 37555, 91410, 301, 222124, 22515, 221454, 38326, 54344, 38288, 9800, 247030,
    172803, 30012, 35499, 37260, 206088, 86030, 22579, 164493, 9355, 215066, 63666, 184585, 54533,
    170302, 80431, 183190, 52914, 996, 87363, 100956, 109697, 85892, 111139, 109657, 89445, 28795,
    3287, 192102, 267534, 98858, 57991, 122077, 110029, 13665, 161809, 13758, 22796, 234875,
    127565, 120539, 170976, 89535, 120604, 63905, 1201, 134941, 48383, 219657, 91740, 11454,
    197726, 237938, 33919, 171080, 80880, 130406, 207376, 56761, 1930, 77350, 222502, 262146,
    164969, 50666, 130436, 200906, 87419, 242285, 127508, 101241, 238070, 240390, 249351, 290656,
    4707, 66180, 23793, 171500, 232188, 68182, 159674, 273038, 216292, 216620, 315316, 324916,
    264228, 206969, 167869, 174449, 124633, 150384, 153711, 8457, 283919, 315982]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [221772, 29815, 91410, 40848, 37555, 88430, 54829, 22853, 104096, 301, 22515, 221454, 38326,
    50709, 219456, 54923, 226, 163400, 246904, 83110, 247030, 35499, 9800, 183863, 213703, 86030,
    80449, 215066, 164760, 28148, 9355, 22579, 76091, 236753, 80431, 215738, 214889, 48444,
    224312, 996, 54532, 260733, 41370, 100956, 1072, 52961, 53954, 109657, 170250, 3287, 171080,
    306164, 223455, 161809, 234875, 127565, 120539, 77169, 89535, 87363, 1201, 10436, 127448,
    219578, 219657, 183190, 89445, 28795, 89480, 159401, 197726, 237938, 215424, 56761, 262303,
    262146, 161628, 3483, 162649, 57017, 147475, 242285, 101241, 247169, 144981, 226788, 14257,
    258743, 114420, 110029, 230063, 163594, 114581, 216039, 165680, 220227, 4707, 53477, 68182,
    13744, 318897, 273038, 216292, 119609, 264228, 206967, 174449, 161033, 293673, 293437, 283919,
    317959, 315982, 135935]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [40, 22261, 50206, 52905, 27598, 27499, 34178, 102363, 27450, 219450, 22853, 214790, 88430,
    111874, 134125, 54829, 48163, 54833, 104096, 82213, 219456, 63314, 76091, 301, 214889, 50709,
    144828, 35499, 38326, 27661, 214849, 22740, 89204, 100721, 29915, 75625, 34755, 27695, 75672,
    54923, 63273, 22919, 164299, 113816, 83577, 219417, 9634, 31221, 247030, 86030, 163404,
    206985, 301649, 183863, 55223, 241977, 236753, 164555, 41304, 22448, 80449, 281728, 260733,
    85562, 129982, 317419, 83246, 258397, 51688, 154147, 55915, 41270, 127135, 80431, 213703,
    219613, 86039, 223573, 120245, 252657, 155293, 127989, 109657, 225020, 215066, 164760, 225846,
    127565, 28148, 131766, 23458, 80437, 251590, 83169, 89322, 51297, 23665, 55645, 1466, 10285,
    49558, 89480, 11507, 136253, 219500, 51651, 1636, 2143, 25076, 28379, 48385, 99623, 91045,
    175465, 127448, 1072, 31343, 1274, 152016, 163073, 89576, 219657, 52961, 161221, 55381,
    243218, 114189, 200219, 189922, 166103, 143160, 296632, 25448, 198176, 306164, 144981, 284333,
    14257, 32302, 31921, 93005, 226872, 324461, 219891, 278622, 48444, 99937, 77169, 127404,
    55606, 76360, 1242, 34297, 80815, 219578, 92021, 64810, 64858, 238160, 173706, 11482, 41513,
    184146, 261803, 138370, 93574, 65239, 171080, 65298, 220005, 297630, 176473, 120662, 176488,
    164919, 215466, 188780, 191839, 173415, 144180, 56396, 287101, 165445, 56552, 272366, 39301,
    114327, 215354, 65564, 315121, 112203, 42379, 252766, 247169, 14227, 159228, 115055, 258743,
    186168, 215744, 89004, 12581, 163594, 135255, 216039, 58960, 165680, 223455, 210887, 220227,
    289204, 122427, 66180, 153809, 53477, 216197, 145569, 42704, 293983, 66230, 86436, 106496,
    191738, 12720, 13744, 30118, 25997, 224312, 64146, 38926, 215142, 40453, 56163, 241169, 64195,
    53037, 64035, 23264, 275314, 181466, 51351, 28795, 156548, 159380, 160950, 215226, 238281,
    1754, 159401, 225056, 43092, 311886, 56257, 133700, 236575, 166054, 231435, 23770, 262140,
    131152, 91951, 3397, 232965, 120766, 91034, 131844, 83796, 219779, 48406, 262146, 161628,
    11697, 3483, 130436, 41473, 57806, 66577, 57836, 103556, 295143, 223418, 165398, 57017, 29045,
    11242, 57088, 11284, 121140, 251751, 109809, 101241, 243364, 53423, 128218, 58756, 66661,
    114420, 185952, 93012, 25606, 102737, 105270, 29121, 230063, 192150, 58153, 112649, 114581,
    106257, 175775, 224983, 68680, 289282, 12692, 253252, 121751, 173541, 4707, 278042, 24663,
    118331, 191992, 138953, 224222, 166400, 138713, 138734, 278732, 220300, 68182, 32049, 13729,
    270231, 202258, 58580, 145737, 29377, 203462, 202636, 185835, 4791, 163657, 14142, 318897,
    273038, 99105, 192452, 318725, 90491, 119609, 328730, 69276, 318553, 287487, 318926, 314540,
    333261, 206506, 280063, 171864, 280125, 233356, 318279, 192935, 220597, 186671, 81776, 123330,
    247862, 319016, 190671, 217103, 268096, 228196, 26333, 264228, 123698, 123745, 217205, 222006,
    160199, 174449, 72586, 283599, 135625, 315697, 252026, 293673, 141006, 283665, 153532, 234087,
    293437, 316566, 46833, 130784, 218179, 314599, 294478, 317959, 269424, 239635, 126129, 20316,
    151121, 296606, 319080, 62113, 229378, 97823, 315982, 239949, 135935, 260493, 318651, 133375,
    319123, 133387, 319245, 117441, 335466, 142457, 293526, 307224, 126811, 229894, 256126,
    318872]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [29815, 22322, 66, 40828, 235952, 31570, 76164, 134058, 75571, 203597, 251, 55253, 127170,
    251651, 31053, 34801, 302011, 53954, 54532, 243091, 303362, 120383, 215738, 86296, 28424,
    170499, 64166, 55672, 63824, 221487, 120257, 225765, 57969, 296674, 80559, 56107, 38589,
    171007, 54035, 215155, 144863, 170305, 215103, 76247, 88681, 173072, 237938, 101482, 242260,
    91968, 65393, 81255, 39272, 56903, 38817, 137823, 135110, 15242, 251068, 35396, 13341, 237790,
    316782, 234945, 25668, 225132, 147653, 263400, 159601, 106757, 77071, 48997, 4349, 82482,
    106869, 296473, 223930, 214607, 225376, 317706, 265623, 46859, 103309, 199358, 293701, 335415,
    119482, 246485, 335478]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [54772, 22814, 232002, 50736, 66, 54899, 235952, 246959, 255, 22795, 75571, 22619, 76231,
    251651, 22565, 48263, 242972, 9969, 243091, 23436, 80336, 34801, 720, 185166, 215738, 54532,
    50930, 28033, 1179, 234891, 57969, 234945, 296674, 37607, 215153, 144863, 170499, 1312, 88681,
    155296, 111252, 101482, 207215, 24386, 252420, 91968, 40398, 136234, 105031, 100024, 175723,
    138042, 111661, 251068, 247192, 118177, 176527, 106042, 35396, 171354, 77110, 81660, 269999,
    153826, 190609, 45367, 289508, 318821, 234380, 293701, 110820, 119482, 335478, 27358, 275700]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [29813, 22322, 22814, 119890, 91410, 31570, 40848, 76164, 134058, 75571, 32194, 54859, 63158,
    9355, 34803, 127170, 22515, 54532, 76231, 10436, 22579, 100956, 63824, 88458, 120257, 53954,
    170250, 138406, 215738, 33592, 86296, 56208, 41370, 10845, 170305, 64739, 76538, 225765,
    247373, 136716, 13341, 120539, 171007, 54035, 215103, 55672, 221485, 63842, 76247, 1312,
    88681, 155296, 38427, 237938, 215424, 1832, 242260, 225860, 127732, 56761, 24386, 65393,
    42171, 82613, 262303, 317425, 215491, 262170, 136234, 137823, 186151, 15242, 266088, 122127,
    110029, 35396, 85642, 237790, 223436, 32032, 128430, 132467, 159601, 177065, 32090, 106757,
    77071, 4349, 82482, 296473, 139888, 289508, 206967, 225376, 318821, 318844, 261158, 187935,
    126298]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [54774, 22814, 91410, 232002, 31570, 134058, 76164, 75571, 235952, 22795, 80336, 98448, 255,
    22619, 242972, 127170, 76231, 23436, 22565, 22579, 48263, 54532, 203597, 22515, 54859, 720,
    234891, 120257, 185166, 170250, 76538, 215738, 63824, 38427, 136716, 118177, 82482, 22415,
    171007, 31305, 54035, 37605, 41370, 1179, 144863, 221485, 1312, 111252, 251127, 237938,
    101482, 24386, 252420, 65393, 262303, 57025, 40398, 136234, 111661, 34985, 251068, 266088,
    110029, 13341, 128430, 132467, 32090, 77071, 222650, 81660, 216463, 45367, 289508, 318821,
    317706, 293688, 234380, 187935, 119482, 195176, 275700]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo6.R02.NegZ
