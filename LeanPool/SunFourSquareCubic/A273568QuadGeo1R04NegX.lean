/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R04Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R04.NegX
/-- Packed bitset 0 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask0 : Nat := sunMask% [
  "cffcfdf33df01f38f127baf2033ef0a3bafeffffffff3af60378f0a9bffd0f38f0457cf41138f41938f089",
  "3ff001f8f52f3ff209b8f0f4fcfff23efff8bcfff1bdfff27cfff2bffff4fcffff3dfff23cfff8fffff8bc",
  "fffcfcfff43cfff8bdfff23efff2feffff3ffffdbdff4ffffcfff8ff9ff9fb0ff8f80ffcf02ffafafffcf6",
  "fffaf62ffaf2bffff90ff8f24ffcf4fffffffff8f4fff8f01ff8f42ffff20ff8f144fcf4ffffff1f78f589",
  "fcf8027cf0a3fafa54feffff79f42a7af2b8fff90078ff647df40878f40078f000f8f200f8f42f7ff22afa",
  "f344fcf4f8b8f81038f14ffcff063cf2ffffffdcfcfcff7ef60038f8a8bff90838f0557df50038f4ffffff",
  "023cf00ff8f42fffff2fbaf264fff4f0bff0f8bff9g12/2afffa74fff4fffff4f1fff0f8bff92abff264ff",
  "f42afff620bff061fff03ffff53fbff2ffffff66fef6f038f01138f15fb9f1467cff22bafa54fff4ff38fc",
  "ffffffefbff93139ffccfcfc447cf40238f0003cff0ff8f42f3ff2ffffff4cfcf5fc7df41d39f109b8f00a",
  "3cf02abafa5cfff4ff3ff40a3cf8a8bffd0838f04c7cf42a3ef7fcfef409b8f42af8f42f3ff24cfef4fffe",
  "f7ff38f01f38f11fb8f09ffcfcffffff5ffcf4ff38f41f3af0bfbff91f38f05f7cf41ff8f41ff8f41f38ff",
  "1ff8f4bf3ff35ffcf445fcf4f1b8f011bff905b9f003fcf077fefe55fdf4fff8f401f8f8ffffff11f8ff65",
  "fcf501b8f401b8f001b8f025f8f5afbff289b8f0f5fdf5ffffff1539f515f9f71b3ff533bbg10/39f7117f",
  "f5b9ffff1139f55d7ff5113bff557df5333ff711f9ff3f3ff719bdfdfffffff33bfb9db9fb11b9f95ffffd",
  "ffffff75ffffff39fd113ff9bbbffb1f39f9ffffff1139ff1139f91979f911f9fdbf3ffb5dfdfdfffff4f0",
  "f9f2d03bf141b9f053bdf1e2bbfa5ffdf4ff3ff4443ff0e9bff9ffffffc47df44239f4447dff623bf340f9",
  "fc6f7ff659b9f16ffcfcf43af8fffffff1b8f9263cf866fefe75fcfeff3afe3f39f9bbffff2038f8647cfc",
  "20bafca8b8f8203ff9ffffff2f3ffag13/47cfffffcfffffffffe7cfff7fffff4fcffff7cfffffffffcfff",
  "fff7cfff47cfff47cfffffffffcfcfff5fdffff7ffffdfdfffdfff7f078f2d23ff3c5fdf6c23df2e2baffd",
  "4fcf6fffaffc079f6e8bffbfffffff47ef6e0fafef53ff3c23ff6f8f8feffffffeabaf254fdf4ff39f0103",
  "ff1c7fdf4ffffffa2bbfaffffffff39f4ffffffa8bff98039f0467df40039f500b9f0323bfff0f9f4afbff",
  "affffffdcfcfeffffff9cb8fdffffffdabdfdbebafedffcfcffb8fc9eb9fcb9bffd99b9fdfefffe9abcfcg",
  "13/8fafcbfbffeb8b8fe6cfcf4f838f05838f109b8f20fbcf62abffe5cfcf4ff3af488f8ffb8bff928f8f0",
  "4c7cf4083af4083ff40878f288f8fc3f3ffa0cb8f0g108/"]

/-- Packed bitset 1 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask1 : Nat := sunMask% [
  "cffcfdf33df01f38f127baf2033ef023bafeffffffff3af60378f0a9bffd0f38f0457cf41138f41138f001",
  "3ff001f8f52f3ff209b8f0f4fcfff23efff8bcfff1bdfff27cfff2bffff4fcffff3dfff23cfff8fffff8bc",
  "fffcfcfff43cfff8bdfff23efff2feffff3ffffdbdff4ffff4fff8ff9ff9fb0ff8f00ffcf02ffafafffcf6",
  "fffaf62ffaf2bffff90ff8f24ffcf4fffffffff8f4fff8f01ff8f42ffff20ff8f144fcf4ffffff1f78f589",
  "fcf8027cf023fafa54feffff79f4227af2b8fff90078ff647df40078f40078f000f8f200f8f42f7ff22afa",
  "f344fcf4f8b8f81038f14ffcff063cf2ffffffdcfcfcff7ef60038f0a8bff90038f0557df50038f4ffffff",
  "023cf00ff8f42fffff2fbaf264fff4f0bff0f8bff9g12/22fffa74fff4fffff4f1fff0f8bff922bff264ff",
  "f422fff620bff061fff03ffff53fbff2ffffff66fef6f038f01138f15fb9f1467cff22bafa54fff4ff38f4",
  "ffffffefbff93139ffccfcfc447cf40238f0003cff0ff8f42f3ff2ffffff4cfcf5fc7df41d39f109b8f00a",
  "3cf02abafa5cfff4ff3ff40a3cf0a8bffd0838f04c7cf42a3ef7fc7ef40938f42af8f42f3ff24cfef47ffe",
  "f7ff38f01f38f11fb8f09ffcfcffffff5ffcf4ff38f41f3af0bfbff91f38f05f7cf41ff8f41ff8f41f38ff",
  "1ff8f43f3ff35ffcf445fcf4f1b8f011bff105b9f003fcf077fefe55fdf4fff8f401f8f0ffffff11f8ff65",
  "fcf501b8f401b8f001b8f025f8f52fbff209b8f0f5fdf5ffffff1539f515f9f7133ff533bbg10/39f7117f",
  "f5b9ffff1139f5557ff5113bff557df5333ff711f9ff3f3ff719bdfdfffffff33bfb9db9fb11b9f9577ffd",
  "ffffff75ffffff39fd113ff9bbbffb1f39f9ffffff1139ff1139f91179f911f9fd3f3ffb5dfdfdfffff4f0",
  "f9f2503bf141b9f0533df162bbfa5ffdf4ff3ff4443ff0e9bff9ffffff447df44239f4447dff623bf340f9",
  "f46f7ff659b9f16ffcfcf43af8fffffff1b8f9263cf866fefe75fcfeff3afe3f39f9bbffff2038f8647cfc",
  "203afca8b8f8203ff9ffffff2f3ffag13/47cfffffcfffffffff67cfff7fffff4fcffff7cfffffffffcfff",
  "fff7cfff47cfff47cfffffffffcfcfff5fdffff7ffffdfdfff5fff7f078f2d23ff3c5fdf6c23df2e2baffd",
  "4fcf6fffaffc079f6e8bffbfffffff47ef6e0faf6f53ff3c23ff6f8f8feffffffeabaf254fdf4ff39f0103",
  "ff147fdf4ffffff22bbfaffffffff39f4ffffffa8bff90039f0467df40039f50039f0323bfff0f9f4afbff",
  "affffffdcfcfeffffff9cb8fdffffffdabdfdbebafedffcfcffb8fc9eb9fcb9bffd99b9fdfefffe9abcfcg",
  "13/8fafcbfbffeb8b8fe6cfcf4f838f05838f109b8f20f3cf62abffe5cfcf4ff3af488f8ffb8bff928f8f0",
  "4c7cf4083af4083ff40878f208f8fc3f3ffa0cb8f0g108/"]

/-- Packed bitset 2 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask2 : Nat := sunMask% [
  "cffdfdf3fdff7ffeffffffffcffffda7fag11/ef603faf0f9fffdcffff45ffef4d5fcfff9fef889fffcg12",
  "/0ff8f0g108/effffeffffffbfffff7ffefeaffff62ffefafffff6fffefe2ffef2bffffbaffff6fffefeff",
  "fffffffefefffef33ffff7ffffff2ffefff5fdf4ffffff3ffaffedfcfc0ffff4a3fefa5g10/4aafafaffff",
  "ffe2fffff4fff498f8ffa9faf801f8f220f8f4ffffff6ffaf367fff6f8f8f9fafaff6ffcff66fff6ffffff",
  "dffffcfffef640fef8effff9fffff755ffffc4fcffffffff62fcff4ffaf4g13/5fffcf4fffdfag16/2afff",
  "afffffcfffffcf5fffdf8fff9affffe7ffffcaaffffa8fff861fff8fffffdg120/4ffdfffffdff3ffbffef",
  "fcg14/5g11/4ffeffafffff8fffff5ffeffeffefffffeff4g32/9g41/bg23/9g11/9fffff9g14/55fff5ff",
  "faf3ffffff65fdf41bfff577fffe55fff4fffcf42ffafaffffff91fffff5fef5b3fbffffffff0ffcf025f8",
  "fdfffffffff8f0g21/dff9fffff7g17/3fffffbfffff9fffff5fffffbffbffffffffbfffff1g11/1ffdfff",
  "ffffff3fbfbfffffff5fdfddffffdfffffff5fffffffdfdd5g10/bffffdffffff91ffffb9fbfd99f9f9b3g",
  "10/dffdfdfffff5fffffff2fbff6ffdf653fff5e6fbfa7ffff6fffff444fff4e9fff9ffffffd5fff4e2fbf",
  "fecffff62fbf340fffcffffff5ff9f17ffdfcfffbfffffffff5fdfdaefffcf6fffe75fffefffffe3ffbf9f",
  "fffffe0fffc74fffce5ffffa8fbf82ffff9g25/4fcfffffefffffffffefffff7fffff4g29/7fffff4fcfff",
  "ffffffcfcfff5fdg11/dfffffff7fff8f7ffffffeffdfecfffffeffafffffff7fffeffcffbf6g18/effbff",
  "ffffffcffff6fffafefffffffffbf777g10/b3fffff7g35/bffffb3ffff77ffffb3g10/33fffffffbg15/d",
  "fdfeffffffbefaffffffffdbfffdbffffedffffdfffcfc9ffbfdbffffdb9fffdffffff9afcg15/8fafcfff",
  "ffffffcfe6dfff4f8fff3faffff6dfff60ffff62afffefcfff5fffff488fffff8fff9b9fff57efff4f8fff",
  "fa8fffc08ffff8afffdffffff0ffff0g108/"]

/-- Packed bitset 3 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask3 : Nat := sunMask% [
  "fffffffbg67/efffffffbebg16/bffbfbg126/7g40/bg30/7g29/3ffbffeffeff3g11/7g24/7fffffeffff",
  "fffeffag11/eeg25/eg55/7fffffffffeffffffff7fffff6g72/effffeg11/eg11/67g142/bffbffeffeg3",
  "2/bg20/effffffffeg140/ef3ffffff67fff7fbg10/7ffff7g19/3fffff7fff7g12/6ffeff7g14/bfbg24/",
  "bg29/bg11/7g23/7g54/7g40/bffbfffbfbg38/7ffff77g11/7ffff7g29/7g12/7fffff7g53/7g23/eefff",
  "f7eg10/affbff7g30/7feg27/6g29/7fffffffefffffffffefffff7g25/eg117/7g35/bfffff3g22/73g34",
  "/bffbfffffffffbg28/bffffffbg13/eg15/eg40/3g16/7g23/7fffff7g12/7g17/bg113/"]

/-- Packed bitset 4 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask4 : Nat := sunMask% [
  "g12/7g11/dffffdbg16/6bffffaffffffdffff57ffff4dg10/99ffffcg12/9ffff0g131/effffff7g10/ef",
  "fffff7ffffeg17/eg18/7g11/7g24/dfefefffffff7fefbg15/afafffffff2g11/cfdfff9fffffff8f2fdf",
  "dg11/af3fffffffffcfdg29/cfffffefefefeg13/dfffffefeg11/efffffefeg19/4fffdg18/7effffffff",
  "fcfffffcfffffffefffffffffe7ffffcfffffffcfffc7ffffcfffffdg129/dffbffbg38/bg11/dg17/dg14",
  "0/efffffffff7fff75ffff577ffff77fff6fffff47ffefeffffffd5fffff5fef5f7g10/5ffcf475g13/cfc",
  "g127/5fffdfffffdfffffff5fffffffffdg17/dfffffff7fffff9fbfdfff9f9g15/dfdg23/67g24/efff6f",
  "ffffbg13/eg10/7ffbf3fefffeffffff7ffbf3fffffffffbfffffffffdfffdfffffdfffffffdg13/bfbfff",
  "ffff8fffcfcfffdfdfffffcfbf8g141/cg43/eg35/efffefeg24/b3g41/bfffff3g22/3g35/bffbfffffff",
  "fdfffffbg17/bffbffbffffff9g10/deg17/efeg11/efffffffff8g11/dfffefffff73efffffcfff5fffff",
  "4bag11/9fff57ffffcfcfffff8fffcfffffffeg10/7ffff4g108/"]

/-- Packed bitset 5 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask5 : Nat := sunMask% [
  "fffffffbffff7g17/bg16/7g17/77ffff7g11/bg18/bffbf3g120/bg17/bffffbg18/bffffbg30/7g11/3f",
  "fffff7g13/afffffeg11/efbg25/eg25/bfbg15/bf7fffffffffefffefefffffffffeg67/eg15/7fffff6f",
  "ffffag16/befffbg19/eg27/b7ffffbg126/7g11/3ffbfffffeg14/7g17/bg11/7g14/eff7g110/bg20/77",
  "fffffffef7fffffff7fff7g12/7ffff7fffff7g13/7fffff7fff7g12/7ffeff77g161/7g43/bfffffbfbg4",
  "1/77g46/7g12/7ffff77eg10/7g36/eg29/afffffeg13/bfbg141/ef7g29/7g47/7fffeg14/77g17/7g35/",
  "bfffff3g22/7g35/bffbg14/bg23/bffffffbg29/efeg14/7g23/7fffffbg10/7fffff7g17/7fffff7g30/",
  "7ffff7g108/"]

/-- Packed bitset 6 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask6 : Nat := sunMask% [
  "g12/7g11/dffffdbg17/8ffff8fffffdfffff45ffff5dg10/a8g17/9ffff8g137/e7g10/effffff6g16/ef",
  "ffffeg18/7g32/bfffdfefefffff6fffefag11/efafafafffffff7fffff4fff6f8f9fffffbfffffffff5f9",
  "f7fffffffffeg11/cf9fbfbffeffefffffffeffffffdffffcffffffcffef8eg17/cdfcffffffffefffffef",
  "fbfeg42/7ffffefffffefffffefdfffffcffffeffffefffffeeeffffeffffe6g140/dffbffbg20/dg11/df",
  "ffffag11/dg17/cg140/efbffffff6ffff6fbfff57ffffe5dfff4fffefc2ffafaffffffd7fffff5fef5b3f",
  "bffffffff0ffdff37g13/cfcg115/7g15/ddffffdfffffff5g34/d5g10/dffdg17/dfdg13/7fbff7ffff75",
  "3fffdg17/dddfff5f9fff9g11/5f3fbffffffff7ffbff55fffdffffffdff9f9g19/dfffdfffffdffffff7d",
  "g10/3ffbf9ffffffedfffc7dfffdedffffaffbfa7g140/cg35/effcffffeg41/eg67/bfffff7g22/3fffff",
  "fffbg26/bffbfffffffffbffffbg14/eff9ffbffbffffffdg10/9ag17/cfbg11/cfffffffff9fffffbffff",
  "fdfff7bffff73ffffffdfff5fffffdb9fffffffffdfdfff57ffff5f9ffffbfffffbfffffbg11/bffffdg10",
  "8/"]

/-- Packed bitset 7 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask7 : Nat := sunMask% [
  "fffffff33fffbg11/9fffffb7g12/bffffb7fffffffff9g17/bbffffffbfff97g10/9fbg10/6fefffffeg2",
  "1/4g13/efffffffffefffffcfdfffefefffcfffffffefff6g143/dfefffffffff7fafff4g11/afag21/8fb",
  "fff1fffffffafff5g13/ag10/bag14/eg20/efffbbbffefbffffffbffffffffebbag10/beg33/ag41/efff",
  "faffffff6g11/3g10/bg24/cfcfffffeg15/efffffcg23/dfdfffefefffcfcfffefefffffcg136/baffbff",
  "afffffeffdg14/dffffbaffbfbaffffffffbffbffdffcfffffafffffaffffbg15/dffcg15/7g10/cffffff",
  "7g16/eg11/d5fffff5fdffeg17/e5g13/dg117/33bfffffffffdg17/5ffffff3bg17/9g10/bbfff1fbffff",
  "f9g17/dfffffffff4fbfff67bfffdg24/3fffff7fffffbg15/debbffe5fffffffbffccg10/dff9g10/3bg1",
  "1/efffffffffefefffdfdg10/7bfffbfffff8fffffcfcfff9bafff8faffffbg136/8fcfffefffffdffffcg",
  "12/efffffffeffefffffeabg10/cffffe8fffffdg11/cg10/efbg11/bbffb2g16/aebbg10/bfffffffffaa",
  "bfffb2fbfffeg10/affbffffbffff6g28/beg10/dfffffbfbg11/bfffbebfffffbfffb9fffffeffff9abg1",
  "6/cg10/bfbg10/afafffafafffffeffefffffaefffffeg10/aafaffbfffffaafbfffefefffefaffaafffff",
  "ffbffaeg10/effag110/"]

/-- Packed bitset 8 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask8 : Nat := sunMask% [
  "fffffff3ffffbg11/bfffffb7g17/bg10/bg30/7g10/bg42/5g31/dfffffffffdg11/7g143/dfeffffffff",
  "f7fafff5g11/bfag27/dfffffffafffdg13/ag11/eg35/eg41/eg33/eg41/eg400/dffffff7g28/d5fffff",
  "ffdg21/5g13/dg129/dg17/5g25/9g15/dfbfffff9g17/dg89/bg17/bg11/bg27/dfdg11/bfffbfffff8g1",
  "7/cfbg143/cg35/eg74/b3g41/bffffb3fbg56/beg10/dfffffbg17/bg11/b9g29/cg25/afffffafffffef",
  "fffffffbg17/bffbffbfffffbffbfffffeffffffffbffffffffbg17/ag110/"]

/-- Packed bitset 9 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask9 : Nat := sunMask% [
  "ffffffff7g35/bfffff7g53/bg12/efffffeg233/ag39/bg31/ag11/ag14/eg20/effffffffefbg15/ebbg",
  "489/eg47/eg17/eg133/7g112/e7bg28/3fffff7g22/ebg16/eg13/bg63/eg12/bffffefbg251/bffbbg16",
  "/aebbg10/bfffffffffeabffffeg16/affbg38/beg16/bg25/bg15/babg16/eg12/bg12/afffffafffffef",
  "fefffffag29/effffffffeffffffffag11/ag14/ag110/"]

/-- Packed bitset 10 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask10 : Nat := sunMask% [
  "g12/5g10/e8ffff9ag16/62ffff2fffffd4ffff45ffff4g11/b8ffff00ffff5ffffff9ffff0fffffffffef",
  "ffffcfffdg17/5g13/eg15/dfdfff5fcg15/7g28/dffdffdffffcfffffe7ffffefffffeffffff7ffffefff",
  "ffdfffffedffdfcg15/dfd5ffdffffffff5ffdg21/dfefefbfff6fffefaf5fffffffff6fbfaf2f9fffbf7f",
  "ffff5fff6f9f9fffffbfffff9f2f5f9f7fffffffffaf3fffffffffaf8bbfaffeffeffaffffafffffffdfff",
  "cfffefee9faf8ag16/da9faffffffffafffffaffafeffffffbffbfafffffff4fffcg18/6efffefffff6fff",
  "ff4fdfff5fcfffd6ffff674fff4eeg10/6ffff47ffff5g343/9f8f811ffff6fffff03fff87ffefe55fdf4f",
  "ffaf42bfafaffffff55fdfff5fcf5a3faffffffff0ffdf025g13/cfcg115/7g10/5dfffd5ffffdffffff75",
  "g22/7g11/d5g10/dffdg17/dfdg13/1fbff5ffff573fff9g17/5dffff1f9fff9g11/5f3fbffffffff7ffbf",
  "3ddfffdffffff5ff9f1fffffffcfbfffffffffdfffdfefff8fffffffdfdg11/9f9fffffffcfffcfcfffdfc",
  "fffffefbfag141/cfeg29/efffeffcffdfeeg16/eeg10/bfffffefffcfeg11/bg13/3g16/bffbg21/bffff",
  "f7g13/bffbffbff3ffffffffbg26/befaffffffffdafffdbeffffdffffdfffefd9ff9fdbffffdfdfdfdfff",
  "fff9ag17/cfafdfffffffffag13/cffffffeffffeaffffeaffffefffffdfffffcag10/deffffcfffffcfff",
  "fffaffffebfffffag11/bffffcg108/"]

/-- Packed bitset 11 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask11 : Nat := sunMask% [
  "g12/7g11/8ffff9eg16/66ffff6fffffdcffff4dffffcg11/b9ffffc4ffff5g249/efefffff6fffefag11/",
  "6fffefeg17/efff9fffffbfffffffafff9f7g21/bf9fbfaffffffffaffffag11/cfffefeeffefeag17/a9f",
  "affffffffbfffffbffbfeg42/6efffefffff6fffff6fdfff7fcffffeffff6fcfffeeeg10/7ffffefffff7g",
  "345/8f933ffff6fffff0bfff87ffffe55fff4fffef66ffefeffffffd5fffffffeffa7faffffffff3ffdf83",
  "g143/dffffd5ffffdffffff75g34/d5g10/dffdg33/7fbff5ffff773fff9g17/5dffff5f9fff9g11/dg12/",
  "7ffbffddfffdg21/bg13/dfffff9g23/dg11/cg15/bfag141/cg35/effcffffeg18/eg16/efffffeg25/3g",
  "16/bffbg21/bfffff7g13/bffffffff3ffffffffbg26/befafffffffffbfffffeffffdffffdfffefddffff",
  "dfffffffdfffdffffff9ag17/cg27/dg18/bg16/dg11/dfffffdfffffdffffffbfffffbfffffbg125/"]

/-- Packed bitset 12 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask12 : Nat := sunMask% [
  "g24/afffffag16/7effff7ffffffeffff7fffff7g18/affff7g21/efffffeg21/7g13/eg23/eg161/eg11/",
  "eg13/7fffeg23/bfffffbg13/7fffffffffaf7fffffffffafbg12/eg20/effeffeffeg17/ebfag62/eg10/",
  "7fffff7fffff7ffffffeffff7fffff7g369/afbb3g10/ag12/7fff7fffaf7effefffffffff7fffffffff7a",
  "bg15/bag14/eg147/7g83/7fbg37/7fffffbg45/bfbg81/bg143/eg35/effefffffeg17/eg34/bg13/3g16",
  "/bg30/7g16/bg41/beg16/bg41/bag17/eg40/efffffag17/eg29/ag11/ag125/"]

/-- Packed bitset 13 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask13 : Nat := sunMask% [
  "g12/7g11/8ffff9ag16/6affffaffffffcffff55ffff4g11/b9ffff80ffff7ffffffbffff0g235/dfeffff",
  "fff7fffefbf5g11/bfafbfffffff7g11/9f9fffffbfffff9f3f5f9f7fffffffffaf3fffffffffaf8ffffff",
  "fffeffeffffbg11/cfffefeeffefeeg17/effeg17/afeg19/5fffcg18/6efffffffff6fffffcfffff7feff",
  "ffeffff67ffff4g12/7ffff4fffffdg345/afbb3g10/9ffff9fffffff7fff6fffff4affafeffffffd5ffff",
  "fffff5bbg10/9ffff0a5g13/cfcg115/7g11/dfffdfffffdfffffff5g49/dg17/dfdg13/7fbffffffff7ff",
  "ff9g23/bfffffbg15/bffffffff7ffbf3ddfffdffffff7ff9f1fffffffffbfffffffffdfffdfffffdfffff",
  "ffdg13/bfffffffffcfffcfffffdfdfffffefbfeg141/cfeg29/efffeffeffffeg17/eeg16/efffefeg11/",
  "bg13/3g16/bffbg21/bfffff7g22/3ffffffffbg26/befbffffffffdffffdbg16/dbffbfffffffffdfffdf",
  "fffff9ag17/cfbfdfffffffffbg13/cg11/eefffffag10/dfffffcag16/dfffffcffffffaffffebfffffag",
  "16/cg108/"]

/-- Packed bitset 14 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask14 : Nat := sunMask% [
  "g12/7g11/affffbag16/7g12/eg22/bbfffff2ffff7g27/eg21/7g35/7feg161/efffffff7fffeg13/7g27",
  "/bfffffbg13/7g36/affffbg15/effffffffag17/abfaffffffffbfffffbffbg44/6g10/7fffff7g12/eff",
  "ff7ffffffeg17/7ffff7g345/afb33ffffefffff2ffffbfffeff77fffffffag15/7g10/a7faffffffffbff",
  "ffb2g162/7g35/7g47/7fbffffffff7ffffbg29/bg77/bg51/bfbg141/eg35/effffffffeg17/eg10/bg37",
  "/3g16/bffbg27/7g13/bffbffbffbffffffffbg26/befbg56/bag17/efbg44/bg47/bfffffbfffffbg125/"]

/-- Packed bitset 15 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask15 : Nat := sunMask% [
  "2332fb23f2ff2f32fff332f2ffffffaffaff2b33f22f33f2ffffff23f3f2ff77fe337ff26f32f23b32f2e3",
  "bff277fffe2373f22f32fag108/a332fa33f3f3abbbfff332f26f76f6abbbfaf333f2ff33f22b3ff223f3f",
  "26777ff33fff26f32f227f3f2f332f277f6fe3333f3233af22672fa2f7ff2f6f2fff67afa667ff6affefa3",
  "773f32f73ff2e7ff226f7f2667ffe367ff2effafag13/efffe267af22e7af6ffffff7233f26233fff233f2",
  "6677f6fabbfa6633ff6f33f27e3ff2ffffff6677f6ff7fff6f33f26f33fa6333f676f7feffffff6233f2f2",
  "f2fa22b2fa22b2fffff3fb77f7ffaafafa2ff3faafb3fe6ffffef2f3fae6f7feffffff6fb2fa33b2fa62b2",
  "fa77f6fe22b2faffffff76f6fef6f6f677f6fffefefefffffffeffff76f7f6fffffeffffff7ff7f6g11/67",
  "ff6f6f7f6f677f6f676f6fe77f7f776f6f62332ff2332f233f2fffb32f26776f6ffffff2333f32f33f22b3",
  "ff233f3ff6ff7f6337ff26f32f66776f66336f2g12/2332f23232ffb232ff333ffff232fff676ffbbbbffb",
  "abbff3f33ff7e7fff36f7ff7f77ff327fff7f72ff33f6ff723aff76f6ff3232ff7676ff66ffff2fb2fffff",
  "ffff6b3fffefeffaabbff22bfff2ff3ff2abfff6ff3ff66fffff2ffff6fb2ff23b3ff6ab6ff76f6ff22baf",
  "f22b3fffaf2ffe232ffa236fff23affee76ffaabaffaa3fffaf3bfffa3fffe6f7ffe677fff67fffef76ffa",
  "b32ffef72fff6f6ffaabag14/2232f26676ffff32f2667ff6aabafa2233faff7ff62a3fff22f3ff6677f7f",
  "fffff6f32f22332f26232f276f6fe2232f7ffffff6e77feg13/e77f66f77f6eefffe6f77f66f7ff66e7ff6",
  "6ef7fefe7ff67e7ff66f77f66f77f66e77f67ef7fe6ef7f6effffefabbfafabbfafffffffabbfafefffefa",
  "bffafabffafffffefbbffbfafbfafefffefafffaffbbfaffbbfafafbfafefffffabffaffffff32bffa22b2",
  "f22ab2ffffffff66fffeaabbfa22f3f22fb3f22abff222f3f277f7f7bbfffb6fb3f2ffffff62b6f276f6fe",
  "23baf266f6f62f72fb2ff2f2bf33ffffb2fa6f7ef7afbafa3f33f22ff3f22f3ff22ff3f66f77f63f7ff36f",
  "33faffffff6f7ff27ffefeffffff2f32fa3232fa223ff3fffffff272f3eefefeaebafa2233f22f33f2fa3f",
  "f222fbf66677f632fff26f3ef32332f27f33f3fefefeaa32f23232f2f2faff7fffffb2fafff6feff76ffff",
  "bfffff32fbfffffbff3effff3ffbff77ffff76fffffffaff33ffff7fffff76feff36faff33ffff3f33fb3f",
  "33ff3f33ffffffff7f77f7bfbffb3f33f3bf33f33f7ff3bffffb7ff7f73f7ff3ff33f37ff3f37f73f3fff7",
  "ff3f37f33f37f3ffffffeffffeeffefffffefeeffefeffffffeffffeeffffeeg11/effffefffffeeffffee",
  "ffffefffefeffffffeffefeeffeff"]

/-- Packed bitset 16 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask16 : Nat := sunMask% [
  "ffffff11148944fc64ffffff129f411f1084ffffff021020191111f11104f45f440418f000101ffffbfb00",
  "10ff4ff544ffffff9af898g114/c1140f4050284112f8d29f4a5f100ff63f6e4210084a11094010f8d65f4",
  "c52101cf0109fefbafa40101f51f19dffffffd8f888ffffff415f2b4050264512f25f9f62df9caa5f9f774",
  "41032c899aa511f33d55ff7f4546640103fefbaefffffff40f122ffffffdefcefffffff0115098ad9a8011",
  "3f0129f405fd54f989ffc041140081100031102ffffff3333330011ffafbbfa00111f00f100ffffff98f98",
  "8g12/6fd466eddefe76df467ff666e4df4664f446fdd757f4dc56e6ffe664d64666d45feffeee64f45f64f",
  "546fffffffcfcceffffff05140f01502b111203529f433f3223441f478e9afb2f110ff23233c45f4700100",
  "344545fbfbaebf41f1f00f513ffffffddfcg224/0ff40900ff2001f20412fff25ff44488ffcc00f0002af3",
  "2affffffc4ffc400ff8122f27faffafa0ff03f02f10ffffffff8f898ffffff23b62b8250210312f0ffffff",
  "1f104f22fff402f8000a5120023000ffffff06120002101faffefaaa989f06f100ffffffbaf888ffffff21",
  "141900503f0112781a9f5cfff018001f5c081038g12/e67f7effffff801f1feffefe02101f00f11cffffff",
  "98f898g13/551b19ff3f193dff99f55f3915ff59151b19951b191f1f9ffffff9f51b19151bfbffbfb9359b",
  "fd1f1f1ffffff99f9b9ffffff0915090859ff091360fa9f5f9f1f11085f4f0a11030f1920ffffffcc5f5c0",
  "81f044c171fefbbea0f113f08f100ffffff98f988ffffff0d14ed8cd8e8051ac0169fc01f10c0263fe6445",
  "fc40c11efffffffcc5fc40614c00410dfbffbfbf411df04f1e0ffffff9ff9d9ffffffcffccdaffefa8fbe8",
  "8ffffff9ffc898fbfcdafbeefcffdcc8fbe88cfffccffffffbffeffafbeeaffbcbfffffaaffffff9fff99g",
  "13/3733bb3333b33bfff3f337b33ff7f33337b3b37bb33b37bf77f7fbf3f3b3f333fffbbfb333b3f33f33b",
  "ffffffbbfbbbffffff23b63b22f23affffff129ff09f90101f9f554fd5540891100090f0d5df554fff5500",
  "bf9fffffff00901f00f11ffffffff9f898ffffff111f3999dfb9f11ff113bf539f3ff115ff55531f91191f",
  "3ff19f11d5df553f1f91511f5fbfbffb131f1f99fff9fffffffdff99ffffff71541db8d8ac73f284f2ff44",
  "3f590cb05f4430f0043c552438500ff67fe634d01430501ffffaef36723ff0f106ffffffbff88c"]

/-- Packed bitset 17 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask17 : Nat := sunMask% [
  "ffffff11140944f464ffffff129f411f1004ffffff021020191111f11104f45f440410f000101ffffbfb00",
  "10ff4ff544ffffff9af898g114/41140f4050284112f8529f4a5f100ff63f6e4210084a11094010f8d65f4",
  "c52101cf0109fefbafa40101f51f19dffffffd8f888ffffff415f2b4050264512f25f9f62df9caa5f1f774",
  "41032c899aa511f33d55f77f4546640103fefbaefffffff40f122ffffffdefcefffffff0115098ad9a8011",
  "3f0129f405f554f989ffc041140081100031102ffffff3333330011ffafbbfa00111f00f100ffffff98f98",
  "8g12/6fd466eddefe76df467ff66664df4664f446fdd757f4d456e6ff6664d64666d45feffeee64f45f64f",
  "546fffffffcfcceffffff05140f01502b111203529f433f3223441f478e9afb2f110ff23233c45f4700100",
  "344545fbfbaebf41f1f00f513ffffffddfcg224/0ff40900ff2001f20412fff25ff44488ffcc00f0002af3",
  "2affffffc4ff4400ff0122f27faffafa0ff03f02f10ffffffff8f898ffffff23362b0250210312f0ffffff",
  "1f104f22fff402f0000a5120023000ffffff06120002101faffefaaa989f06f100ffffffbaf888ffffff21",
  "141900503f011278129f5cfff018001f5c001038g12/e67f7effffff001f1feffefe02101f00f11cffffff",
  "98f898g13/551b19ff3f193dff99f55f3915ff59151b19951b191f1f9ffffff9f51b19151bfbffbfb9351b",
  "fd1f1f1ffffff99f9b9ffffff0915090851ff091360fa9f5f1f1f11085f4f0a11030f1120ffffffcc5f5c0",
  "81f044c171fefbbea0f113f08f100ffffff98f988ffffff0514ed8cd8e80512c0169fc01f10c0263fe6445",
  "fc40c11efffffffc45fc40614c00410dfbffbfbf411df04f1e0ffffff9ff9d9ffffffcffccdaffefa8fbe8",
  "8ffffff9ffc898fbfcdafbeefcffdcc8fbe88cfffccffffffbffeffafbeeaffbcbfffffaaffffff9fff99g",
  "13/3733b33333b33bfff3f337b33ff7f33337b3b373b33337bf77f7f3f3f3b3f333fffbbfb33333f33f33b",
  "ffffffbbfbbbffffff23b63b22f23affffff129ff01f90101f9f554fd5540891100090f0d5df554fff5500",
  "bf9fffffff00901f00f11ffffffff9f898ffffff111f3999dfb9f11ff113bf531f3ff115ff55531f11191f",
  "3ff11f11d55f553f1f11511f5fbfbffb131f1f99fff9fffffffdff99ffffff71541db8d8ac73f204f2ff44",
  "3f510c305f4430f0043c552430500ff67f6634501430501ffffaef36723ff0f106ffffffbff88c"]

/-- Packed bitset 18 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask18 : Nat := sunMask% [
  "g345/efeg51/efffffeg13/eg20/55fdffddg27/dg11/7f777g26/75dffdf5f5g26/d577fffefff6dfd6ff",
  "ff77fcfff7f4ff5ffdd757f7fe76fefffff5d757fff6fffffefefffcdffdfddg23/cfffff7ffdff67f6fff",
  "7fffff7fcffc7feg11/7ff77fefff7g10/5ffffffff7ff5ffcff57g345/6efffd7fffffefcg10/dffffffc",
  "f6ffcfffd5fdf7f6f6ffffffffdff5fff4dffffefefffcdg28/6fffff77ffff67ffefffeffff7ffefffeff",
  "ff7g14/eff7g11/7ffffffef7f6fffef77eg33/7fdfffffffff7fffd7ffff5dfffff7g17/5dfdg13/77fff",
  "fdfffdg21/deffffdfffdffeeg13/cffeffeffeffffdfffffffffefffffdg14/eefffdfffdfdg24/edffff",
  "fffdfec5fffff4ffffd5fe7fe6fcfffffd75fffffffffe7fe7ff75d5fff6dfffffffff75dffcf5ecg22/dd",
  "fffffffffeddg28/ddfffeffffffddfffffffffeg46/77ffffff7ff7g17/7ff7ffff7fff7ff7fff7f7g10/",
  "77ffffffff77ffffff77g28/7fffffffff6dffffff7ffffdfffffdfffffdffff7f6g27/7fffffcfdg22/dg",
  "19/d7fffff5g10/dfffdf7fffff77ffff5fffdff5ffff5g39/74ffffddfffff6fffeg11/e5ffff6ffffffd",
  "5g10/7fffffdffffff4fffffefff7f6fffff5g14/"]

/-- Packed bitset 19 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask19 : Nat := sunMask% [
  "g345/efeg57/eg13/eg20/55g33/dg11/7f77g28/5fffdf7g29/57ffffeg12/77fffffff4ff5ffff7fff7f",
  "e76g15/6g11/cfffdfddg454/7g13/cg19/6ffdfffdffdg21/7fffffffefffddg28/eg11/efffefffeffff",
  "7ffefffeffff7g29/7ffffffeg10/7eg35/dg13/dffffffdg46/dfffdg238/ddg10/ddg29/dg68/77g30/7",
  "ffff7ffffff7g34/77g38/eg12/dfffffdfffffdg40/cfdg22/dg19/dffffff5g10/dfffdfffffff77ffff",
  "7g11/5g40/eg11/efffeg11/efffff6g31/eg11/eg20/"]

/-- Packed bitset 20 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask20 : Nat := sunMask% [
  "ffffffff7fff7fffeg11/efff7feg11/667f7ff7ffffefff7feefffffeg18/7fff76g242/5ceffffef6ffd",
  "fe6fffeeeffff7fffdf76fffffeffdfffff5ff7ffddfefffdfffffeg11/d66g22/ddcfdfffdfffffffffee",
  "ffffefddfffcffdfccffffffefffeg13/cdffffeffffeefffffffffeeg24/efffeffddg13/6ef4ff56f4ff",
  "46fffff7fcdfffeffff7fcdffeeeffdfffffffe5ff5f7fff57g345/cffc5ffffeffeffd7fff6fffefeffff",
  "fff7fef6effffeffffffc5g10/effefffffefeeffdffeg133/7dfff4fdfffd7f7dfeffdeffff7ef4ff5cfc",
  "df7g15/7ffefffffff5ff5ffffffefffdfffffddcg25/5fdffdffff5f7dfffff7ffffffff7f5dff5df7ff5",
  "ddfffdffffffffdffdg13/7ffffdffdf5g20/7fdd4f5fffff5f74ffdfffff7f7f5fffffdfdfdf5f7ff5fff",
  "fffcf5fdcdfdfffcfff7feffffedffdff4ffd74g25/efeefff7fe6feffeeff7feefffffff6ffe67f7g10/e",
  "7feffffffffefefffffffff7fffffffff7g21/cfdeffefffffffcg21/effcffffccffffdcffffcg12/efff",
  "fffffdfffffffeg25/77fffff7f7g20/7ff7f7g12/7g14/7ffffffff7ff7f7g26/effeefefffffffffeg10",
  "/dffffdffdffddffffdfffffffddffddffffdccg17/eg27/dg16/dg11/ddffffddg11/dffffddfffffdfff",
  "fdg11/dg127/"]

/-- Packed bitset 21 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask21 : Nat := sunMask% [
  "g345/efefffffefffeeg12/efffffeg27/eg12/eeg154/6ff7ff7ff4ff7eg25/eg11/dg355/cfffdffffff",
  "fefff7g35/7g13/eg162/7ffefffeffff7ffffffefeff7g26/7ff7ffffffeg11/eg35/dg19/5fffffffffd",
  "g31/7fffffffffdg34/7eg52/7ffffffeg67/6ffeg14/effeffffffffefefffffffff7g33/dg11/cg29/cg",
  "11/dg29/eg34/7g23/7g41/7g44/eg47/eg17/eg27/dg204/"]

/-- Packed bitset 22 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask22 : Nat := sunMask% [
  "g12/7g34/7g42/7fff77g243/efffffefefffffefffefeffff7ffffffeg33/eg12/7eg24/eg16/eg11/eff",
  "fffeffffffeg17/eg11/eg10/eg24/eg21/7ef7ff76fffff6g12/eg11/eg11/efff7f7ffff7g345/effe7f",
  "fffeffefff7fffefffefefffffffffefeg12/e7g10/effeg14/eg165/7g32/7g47/7g117/eg59/eg141/ef",
  "feg32/effffffffefffffeffffeg29/eg100/7g28/efffefefffffffffeg47/eg17/eg232/"]

/-- Packed bitset 23 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask23 : Nat := sunMask% [
  "g12/7g33/7f7ffff7g11/eg24/7fff77g243/dfffffefefffff6fffefeffff7fffff7efffffeg17/efffdf",
  "ffffeg12/76g23/ddfffffdg10/effffffdffffcg30/cdg10/eg10/eg46/7efcff76f6ff7efffff7fcffff",
  "effff7fcfffeeeg10/efffff7fff77g345/cffddffffeffeffd7fffefffefefffffffffefeeffffeffffff",
  "c7g10/effeffffffffeffdg147/dff7dg13/7ffffffff7g26/5g13/dfffffdfdg30/dffff5g19/7fffddff",
  "ff5fdfffdg11/dg13/7ffffdffffdg34/7dg10/7f7g11/7ffffdffffffeffffcffffffefffffeffffeg49/",
  "eg17/6g17/eg11/efefffffffff7g31/cg35/effcffffeffffffcffffeg29/eg34/7g20/7ff7g14/7g23/7",
  "g47/eg10/dg11/dg12/dg10/deg17/eg27/dg35/dg11/dfffffdfffffdg144/"]

/-- Packed bitset 24 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask24 : Nat := sunMask% [
  "g345/eg11/eeg46/eg12/eg155/6ff7ff7g629/7ffeg17/eg29/7g119/7g36/7fffff7g107/7ffffefffff",
  "fffeffffffffeg17/e7g10/efefffffffff7g144/7fffff7f7g65/7g28/eg15/eg47/eg17/eg232/"]

/-- Packed bitset 25 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask25 : Nat := sunMask% [
  "ffffffdffffdg12/dfffedfffeeefffffffffeeddffffdffffecffffefdffefdcffeg11/eg14/dffefcg12",
  "7/7fffefeff6effff6ff6ff6ef6ff6effff7fe6fffef6ff6efefffeffffffeffffef6fffff7g28/dff5ffc",
  "5f6f6dffff6fffeeedfff77f4ff7efdfdfff5ff77d5fff7f4f466dffcffeffeefffffffc4f5f6fffffffff",
  "eefffffffddf5fddffdffcff7f4f6ff66ffffffdffffcffffffdff57dfff577g12/cff5ffeffffefff5ffc",
  "cf7f4ffffffdffffcg34/6ef4ff6ef4ff7efdff7ff4ff7eeffffef4ff6eefff7feffffef5fffff5ff7g343",
  "/dff4fddfffffc5fe65f6fff7ffff6fdcffedfcf46dfff77fffffffc6ffedf4ffe5eff67g10/4ffd6f56g1",
  "2/dfffffffff6ffdff5ffcff6f7fffffffffe6ffffffdffff6ffff77dfff465ffffffdff665eff67ffffef",
  "ffffeffcff565fffffffffeedfffffff7f7ffdff5ffcff77ddefffcffff7ef4fffcfcf57g13/e6ff7fffff",
  "ffcfff7feffffef6f5ffc4f57cffffffdffffcg15/7ffdff7f5d7fffdfff7fffffff7f5f7fdddf5f5f5f5f",
  "dffffffdffdf5fff7fffffffff7fdffd5fff5ffffffdg11/ddf7fdfffdfffdf76dfeffffffff7fddff6ffe",
  "f76fdffd7dffffffccff7cdcffecffff7fefffeefff5g18/efffffffddf4fdfffdffffffffdfffe4fff7ff",
  "feffe6f6ffecddf5ffffffffdcffefd6f4e4fff4fffffffff4f5fff4f5e4g11/dffffffdffcfdffffffdff",
  "ffcfffffffffeffdffffdfffeffdffdfdfffffdfffffdg29/eg27/7fff7ff7g20/7f77ffff7fffffffff7f",
  "f7g11/7ffffffff7g58/dffffffffdffdffdffecfcfffdg10/cg18/cg13/efffffffff5ffffdffffff5fff",
  "5d7fff7fffffff7fff7f7fffdddfffff5fff5d5fff5fffff5dg12/7g21/dfffffffff5fdfffdfffffee7ff",
  "ff64ffffeeffff6cfff46dfff575fff46fffffe6fff475fff4fffffeeffff6fffff566fffffffffefc"]

/-- Packed bitset 26 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask26 : Nat := sunMask% [
  "g11/dg12/dffffdg18/dffffdfffffdffffffdffffddg270/dfefefffff6fffefefffffff6fffefffdfffd",
  "fffff7fffff4fff6fffcfffffefffffffffcfdf6g21/dfdffffffcg10/effffffdffffcg30/cffdg19/eg4",
  "7/efcfffef6fffefffffffcffffeg10/eefffffeffffeg357/cffffffffeffef7f7fff7ffffffddfffdfff",
  "eg14/d7fffff7fff7effeg11/dfffffdg129/7g10/dffffddefffcfffffff4fffcfeg28/dg10/efffdfffe",
  "fffeg30/dffff5d7fffdg11/7f7fffddffff5fdfffdg11/5g13/7ffffddfffdg23/dfffffffdfffdg12/dd",
  "g10/dffdfdffffffcdfffcddg10/eg36/dfeg33/6g17/cfffff7fdfffffefffffffff5fdfffdfdg23/cg13",
  "/eg21/effdffdg43/eg55/7g17/7g23/7g70/dffdfffffffffdg10/dg18/cg23/5g11/dfff7f7fff7fffff",
  "ff7fff7f7fffdg11/df5fff5fffff5g13/7g130/"]

/-- Packed bitset 27 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask27 : Nat := sunMask% [
  "g345/efefffffefffeeg40/efffffeeg12/eg21/dfdfffdg79/dg46/7ffdff7ff4ff7g20/5ff7g14/dffff",
  "ffff7g460/dg18/eg11/effffffdg17/5g22/e7g34/7ffefffeffff7ff6fffefeff7g29/7ffffffeffffff",
  "feff7eg35/dfffffdg13/5fffffffdfdg17/dg13/7fffffdfffdg34/6g23/effffdg24/7fffffeffffdg60",
  "/eff6ffeg14/cffeff7fdfffffefffffffff5fdfffcfdeg24/dg11/dg27/dfdg11/dg64/7g20/7ff7g14/7",
  "g23/7g113/cg41/7fff7g13/7g17/dfff7fffff5g13/7g130/"]

/-- Packed bitset 28 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask28 : Nat := sunMask% [
  "g334/eg10/efefffffffffeeg12/eg33/eg12/eeg20/dffdffdg28/dffdg44/dfffdg28/7ffffeg11/e67f",
  "ffffff4ff56fffff7f7fe76ffffeffffffff6fefffffffffdffdffcffcg454/eeg10/efcffffffffdeeff6",
  "fff7f6ffc6fffffcf7fff6g13/6fefffffefeffffdffeffe6g28/7fffff7ffefffeffff7ffefffefeff7g2",
  "6/6ff7ffffffeg10/7eg25/d5ffffffffdffdfffff5ffff57ffff5dfffff7g34/7fffffdfffdg20/5fefff",
  "5fffff7f66ffdfffffdff7ff5fffffdfefff7g11/dg13/7fffffeeg10/6g23/edfdffffff7ecffffffeff7",
  "fc5ff7feff6ffc6ff7g11/7fccfffffffefedffffffff5ffdffcffecg22/ddfffffffffeddg29/dfffefff",
  "fffddfffffffffeg46/7f7fff7f7g17/7fffff7g11/7g35/7g22/eg15/eg12/dfffffdg28/eg17/cg44/d7",
  "fffff5g10/d7g10/77fffff7g10/5g11/5g27/7g16/eg11/67ffff6g18/7g10/7g11/7g22/"]

/-- Packed bitset 29 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask29 : Nat := sunMask% [
  "g345/efeg57/eg13/eg20/dfffffdg28/dg47/dg32/7ffffeg12/77fffffff4ff5ffffffff7fe76g15/eg1",
  "2/dffdffdg455/eg12/cg13/efff7f6ffcffffffdf7fff6g23/effffdg35/7ffffffffefffeffff7ffefff",
  "fffff7g29/7ffffffeg10/7eg35/dffdg10/d7ffff7dfffff7g40/dfffdg130/edffffffff7efffffffeff",
  "fff5ff7feffeffffff7g11/7feg10/edg11/dffcffecg22/ddg11/dg29/dg10/ddg56/7fffff7g25/7g11/",
  "7g35/7g22/eg15/eg12/dg52/cg44/dffffff5g10/dg11/77g16/5g39/7g16/eg11/e7ffff6g18/7g45/"]

/-- Packed bitset 30 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask30 : Nat := sunMask% [
  "g345/eg11/eeg46/eg12/eg154/e6ffffffff7g11/7ff7g14/7feg597/effffffff7ffffffffeg29/7ff7g",
  "68/7fffff7g41/7g36/7fffff7g97/efffffffff7eg10/7feffffffff6g18/7g10/efefffffffff7fffffe",
  "ffeg135/7fffff7g73/7g22/eg15/eg47/eg17/eg74/7g17/7g11/7g127/"]

/-- Packed bitset 31 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask31 : Nat := sunMask% [
  "g345/eg59/eg12/eg21/dfffffdg31/dg82/eg12/7ffffffff4ff5ffffffff7ff7g14/efefffffffffdffd",
  "fffffdg575/7ffeffffffff7ffefffffeff7g29/7g57/dg10/77ffff5dfffff7g34/7g30/5fefff5fffff7",
  "f6g15/5fffffdfefff7g11/dg13/7fffffeg11/7g23/efffffffff7feg15/7feffeffffff7g11/7feg10/e",
  "g15/effeg23/dg10/edg99/7fffff7f7g23/7g47/7g38/eg12/dfffffdg28/eg17/eg44/dg17/dg11/7g17",
  "/7g139/"]

/-- Packed bitset 32 in the quad geo1r04neg x certificate. -/
noncomputable def certificateQuadGeo1R04NegXMask32 : Nat := sunMask% [
  "g345/eg59/eg12/eg137/7ffffeg12/7ffffffff7ff7ffffffff7ff7g16/eg474/eg32/7g11/7g35/effeg",
  "29/7ffffffffeffffffff7g11/7g26/eff7g69/7ffff7g72/7fffff7fffff7g17/7g79/efffffffff7eg21",
  "/eg18/7feg10/eg15/effeg135/7f7fff7g25/7g47/7g22/eg15/eg47/eg17/eg74/7g17/7g11/7g127/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2160/"])
private noncomputable def m2 : Nat := certificateQuadGeo1R04NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo1R04NegXMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R04NegXMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R04NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R04NegXMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R04NegXMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R04NegXMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R04NegXMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R04NegXMask8
private noncomputable def m10 : Nat := (sunMask% ["g2160/"])
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R04NegXMask9
private noncomputable def m13 : Nat := (sunMask% ["g2160/"])
private noncomputable def m14 : Nat := certificateQuadGeo1R04NegXMask10
private noncomputable def m15 : Nat := certificateQuadGeo1R04NegXMask11
private noncomputable def m16 : Nat := certificateQuadGeo1R04NegXMask12
private noncomputable def m17 : Nat := certificateQuadGeo1R04NegXMask13
private noncomputable def m18 : Nat := certificateQuadGeo1R04NegXMask14
private noncomputable def m19 : Nat := certificateQuadGeo1R04NegXMask15
private noncomputable def m20 : Nat := (sunMask% ["g2160/"])
private noncomputable def m21 : Nat := (sunMask% ["g2160/"])
private noncomputable def m22 : Nat := (sunMask% ["g2160/"])
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := certificateQuadGeo1R04NegXMask16
private noncomputable def m24c0 : Nat := certificateQuadGeo1R04NegXMask17
private noncomputable def m25 : Nat := certificateQuadGeo1R04NegXMask18
private noncomputable def m26 : Nat := (sunMask% ["g2160/"])
private noncomputable def m27 : Nat := (sunMask% ["g2160/"])
private noncomputable def m28 : Nat := (sunMask% ["g2160/"])
private noncomputable def m29 : Nat := certificateQuadGeo1R04NegXMask19
private noncomputable def m30 : Nat := certificateQuadGeo1R04NegXMask20
private noncomputable def m31 : Nat := certificateQuadGeo1R04NegXMask21
private noncomputable def m32 : Nat := certificateQuadGeo1R04NegXMask22
private noncomputable def m33 : Nat := certificateQuadGeo1R04NegXMask23
private noncomputable def m34 : Nat := certificateQuadGeo1R04NegXMask24
private noncomputable def m35 : Nat := certificateQuadGeo1R04NegXMask25
private noncomputable def m36 : Nat := (sunMask% ["g2160/"])
private noncomputable def m37 : Nat := certificateQuadGeo1R04NegXMask26
private noncomputable def m38 : Nat := (sunMask% ["g2160/"])
private noncomputable def m39 : Nat := certificateQuadGeo1R04NegXMask27
private noncomputable def m40 : Nat := certificateQuadGeo1R04NegXMask28
private noncomputable def m41 : Nat := certificateQuadGeo1R04NegXMask29
private noncomputable def m42 : Nat := certificateQuadGeo1R04NegXMask30
private noncomputable def m43 : Nat := certificateQuadGeo1R04NegXMask31
private noncomputable def m44 : Nat := certificateQuadGeo1R04NegXMask32

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [5501]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 20 m1 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [13531, 5547, 46038, 46020, 134133, 110618, 18814, 153167, 38736, 50364, 46226, 22560, 33944,
    19435, 134776, 31544, 96615, 46111, 13693, 5730, 5751, 18739, 157461, 17964, 23965, 5770,
    49468, 29818, 38873, 13707, 71897, 19615, 39693, 20060, 76665, 31777, 19720, 19729, 54685,
    49674, 49325, 22040, 195414, 96048, 53207, 120818, 46599, 32654, 150166, 49406, 101403, 49720,
    14200, 62554, 94709, 39544, 56010, 30907, 76636, 39612, 168468, 908, 47160, 6900, 125629,
    175540, 70732, 17988, 185981, 49415, 6494, 6549, 14120, 62625, 22127, 150067, 60667, 120853,
    193249, 6986, 23783, 34477, 173525, 39675, 1020, 70819, 168418, 18953, 104634, 6371, 91323,
    33598, 19619, 113766, 96858, 1250, 5923, 34584, 38988, 39044, 52891, 95265, 42107, 191882,
    18921, 26378, 120036, 24573, 105305, 54052, 40395, 96872, 145848, 137155, 111706, 131191,
    8976, 199085, 80245, 203360, 22711, 115616, 157488, 1774, 20132, 109198, 1791, 17804, 198026,
    40598, 7732, 53451, 194328, 86794, 115246, 105512, 141968, 63418, 82186, 150909, 85945, 41470,
    134468, 90677, 115737, 150687, 183817, 17694, 9628, 60576, 92620, 202057, 56988, 14462, 51305,
    20528, 35756, 7746, 101782, 7094, 166455, 98698, 35243, 99020, 66150, 115568, 202133, 85913,
    73204, 79410, 82175, 15769, 77349, 140336, 26757, 41844, 130000, 157504, 148720, 140829,
    71413, 80560, 64234, 98368, 98835, 54999, 112079, 102484, 126201, 104017, 87082, 134806,
    30409, 161599, 41614, 168959, 53051, 124180, 1604, 14548, 112140, 63145, 56585, 14655, 91248,
    165362, 80736, 32747, 56228, 136578, 51598, 1458, 162962, 91520, 78357, 40202, 80774, 14756,
    32909, 49818, 20617, 15108, 125038, 72672, 217055, 82060, 63872, 91678, 140755, 131749, 21678,
    102271, 30245, 36146, 66475, 119958, 141153, 115705, 32724, 30280, 82328, 105917, 64114,
    131509, 8095, 105754, 73483, 49900, 163091, 171129, 136597, 64335, 134522, 2928, 57270, 19169,
    8228, 190513, 187401, 21730, 15176, 51664, 87641, 109296, 71849, 36164, 57366, 18214, 189741,
    17888, 77119, 124639, 119192, 41375, 95359, 95702, 141906, 67895, 17935, 191761, 82623, 82627,
    127953, 209514, 194148, 71103, 135368, 57466, 204100, 171238, 15999, 69553, 217071, 153998,
    42564, 42604, 42615, 217077, 157668, 88155, 183841, 198693, 190747, 142271, 68216, 202756,
    69874, 176043, 103559, 174016, 194495, 99595, 217098, 217118, 217120, 94993, 83034, 30543,
    55606, 185075, 50687, 88397, 217137, 201453, 202519, 64958, 128021, 50695, 36626, 191812,
    186763, 156251, 187757, 145562, 180521, 90257, 43360, 55291, 62249, 112629, 116652, 151471,
    187763, 93570, 164969, 16291, 10745, 74211, 16307, 10772, 16326, 185197, 4236, 74235, 158346,
    158643, 132723, 165756, 178806, 10883, 194594, 188402, 212267, 88853, 141635, 201243, 50066,
    186913, 141317, 19252, 173650, 112807, 130047, 141369, 107155, 212016, 160338, 160362, 211307,
    213365, 185379, 156483, 11371, 185398, 28687, 158915, 74909, 95078, 107319, 37280, 213762,
    62476, 58428, 163897, 114448, 158288, 176361, 196139, 197797, 152052, 4994, 204443, 163988,
    120478, 214028, 124549, 16558, 217157, 24901, 164114, 197699, 117333, 107705, 133437, 159296,
    21408, 165781, 165605, 165053, 217174, 194912, 179878, 44789, 130685, 123850, 147294, 159187,
    198357, 44902, 18572, 58891, 138812, 44960, 12262, 179074, 141409, 124490, 75633, 18585,
    18598, 12297, 79781, 29169, 181315, 170976, 38079, 173211, 217184, 170305, 38136]
private theorem eq2c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [81127, 217202, 85484, 154218, 213144, 196607, 121970, 147534, 207944, 91551, 111165, 65563,
    50244, 18646, 179294, 179311, 210882, 114660, 13209, 198970, 183248, 174370, 100954, 84791,
    147746, 139189, 110126, 164638, 13339, 117976, 185945, 23445, 173477, 173499, 16966, 29608,
    168972, 89966, 78830, 120789, 184430, 167680, 191865, 185954, 91563]
private theorem eq2c450 : m2c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [33655, 55, 140028, 49187, 68508, 33683, 134992, 150025, 5692, 13926, 22084, 80197, 90631,
    68667, 55730, 46160, 46184, 17409, 55411, 13738, 13677, 70711, 33884, 126897, 60994, 19419,
    33276, 62391, 34324, 30765, 200004, 6020, 33225, 127924, 6851, 131010, 168487, 144922, 67435,
    14355, 92321, 177195, 144181, 14321, 90022, 76683, 864, 29898, 72497, 30825, 46361, 62991,
    108864, 14489, 56186, 92071, 40472, 147903, 85220, 82449, 105807, 6079, 54807, 92233, 97896,
    7192, 40103, 50415, 155567, 3032, 24396, 56252, 166373, 77219, 78313, 15677, 72868, 87532,
    85153, 137358, 15392, 60088, 15412, 19027, 64316, 90694, 40886, 49966, 24132, 105214, 71554,
    7525, 194310, 115538, 49538, 26256, 26290, 46826, 27003, 98056, 147907, 26395, 40992, 103850,
    1558, 85652, 30948, 144452, 34988, 103969, 35280, 162986, 92836, 164878, 103995, 159528,
    98739, 64092, 51918, 48004, 137372, 120143, 41517, 48036, 127443, 93002, 66557, 2963, 90615,
    97044, 35028, 50959, 68704, 96948, 1386, 2395, 15558, 79310, 73125, 90579, 154321, 96969,
    56266, 76966, 14724, 23652, 115298, 109060, 73172, 52848, 203766, 144741, 186723, 53542,
    96294, 131471, 2807, 118200, 93151, 20403, 188937, 105589, 159416, 98486, 86245, 21021, 24074,
    126213, 23689, 159073, 82727, 208497, 64394, 217223, 88024, 181943, 189993, 214310, 112420,
    174993, 27996, 57901, 169473, 55228, 3917, 106885, 205750, 91023, 128824, 207873, 91962,
    132944, 148198, 208125, 123587, 130371, 158865, 37083, 217237, 151876, 11542, 11578, 96203,
    133204, 105026, 207604, 190865, 164001, 37761, 143069, 215702, 5157, 206633, 75601, 90449,
    95184, 30996, 124926, 45057, 107950, 89536, 208951, 120558, 195634, 189421, 147761, 65796,
    208480, 113725, 23915, 13477, 25125, 143613]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [23502, 50273, 30710, 5528, 50859, 136480, 5610, 46117, 5619, 22292, 154607, 130512, 94624,
    14023, 62541, 31327, 17480, 25503, 38808, 17513, 33260, 1164, 184685, 13872, 18753, 54594,
    51055, 95657, 141686, 33778, 31593, 165627, 158703, 22670, 122630, 23755, 1306, 79133, 171930,
    21999, 65927, 144421, 46091, 1056, 26077, 153259, 6204, 141792, 91627, 72620, 29983, 82544,
    8790, 55033, 186171, 18692, 6041, 6747, 31928, 67633, 17772, 90908, 63111, 105267, 67722,
    7389, 188889, 171998, 40699, 51681, 102237, 15916, 105581, 24738, 79545, 15956, 104751, 35633,
    82522, 151088, 71121, 169451, 186143, 106588, 215027, 151314, 175853, 199286, 33345, 11599,
    100609, 213167, 59361, 17029, 134100, 113708]
private theorem eq4 : m3 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [144125, 136480, 19366, 38724, 121239, 17257, 5619, 5610, 5669, 141651, 38785, 71925, 55656,
    18753, 52507, 25541, 21925, 25503, 31674, 39633, 18692, 62851, 148349, 52803, 122630, 110153,
    96937, 6204, 22671, 46091, 33778, 60877, 63005, 76781, 17367, 46048, 79133, 51055, 25749,
    14023, 130888, 17772, 196814, 1267, 14373, 144202, 6365, 144421, 1329, 34451, 60685, 85833,
    153765, 171679, 105819, 177248, 165664, 56435, 34860, 72620, 7079, 14796, 148025, 109092,
    146062, 162260, 18193, 27225, 50611, 101948, 137561, 136834, 15480, 18827, 76745, 22642, 1306,
    87006, 115603, 2361, 59742, 145869, 178459, 203493, 22816, 155044, 7780, 188889, 72795,
    155485, 139315, 59932, 35357, 114153, 96647, 15759, 8415, 82544, 171113, 98455, 174906,
    104751, 187477, 189775, 64379, 93239, 174153, 166779, 10190, 123488, 11385, 217249, 204668,
    100609, 70191, 133737, 183045, 101012, 76327, 13406, 203308]
private theorem eq5 : m3 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [23502, 50273, 144125, 30710, 21520, 5610, 121239, 38785, 31593, 19366, 62541, 141651, 29725,
    55656, 38724, 13725, 31327, 33260, 14023, 25503, 6508, 17513, 17480, 53284, 125, 46048, 79133,
    51055, 6204, 122630, 97598, 96937, 67633, 165627, 95657, 144421, 23755, 196814, 76745, 85833,
    1329, 177248, 159428, 72620, 7079, 31674, 62851, 1277, 26077, 153259, 1306, 14373, 90908,
    162909, 31775, 98139, 63201, 148025, 15241, 109092, 146062, 51689, 68972, 102237, 53555,
    92944, 105581, 73553, 79545, 136834, 15480, 131642, 186171, 214301, 174473, 181526, 204668,
    100609, 217269, 60816, 202204, 108635, 76327, 17035]
private theorem eq6 : m3 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [136480, 141651, 46117, 19366, 94624, 154607, 38724, 121239, 31327, 49216, 38785, 71925, 55642,
    21925, 22292, 18753, 52507, 18692, 29806, 25541, 52803, 39633, 108961, 13872, 76781, 17772,
    33778, 54594, 184685, 141686, 63005, 130888, 6204, 22670, 17219, 155380, 25948, 167833, 46091,
    1164, 39065, 67633, 72209, 144202, 95657, 6434, 6636, 144421, 186171, 1056, 25851, 196814,
    15524, 31612, 21999, 153765, 171679, 1329, 105819, 178459, 34860, 190622, 91627, 195823, 7079,
    14796, 162260, 18193, 61282, 50611, 87723, 136834, 174906, 104751, 35633, 76737, 22642,
    141792, 135221, 2361, 203493, 78842, 131231, 188889, 98139, 59932, 35353, 114153, 96647,
    63899, 8415, 147931, 59991, 82389, 15877, 98931, 180261, 20447, 56967, 22374, 82522, 32267,
    189775, 9711, 42327, 50008, 217286, 195880, 174153, 166779, 169451, 186143, 151314, 175853,
    55268, 58169, 74541, 118422, 94080, 122418, 84071, 24976, 86670, 183045, 59361, 65815, 13406,
    203308]
private theorem eq7 : m3 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [21, 161534, 46013, 38724, 158132, 136480, 19366, 49191, 121239, 55656, 13762, 141651, 50826,
    71925, 49247, 33683, 187350, 22084, 17367, 17257, 33696, 13778, 13738, 55411, 33897, 46091,
    126897, 144163, 46048, 61032, 62851, 154941, 31674, 342, 271, 52803, 105187, 38785, 14002,
    110153, 6824, 144181, 32698, 25948, 137028, 131010, 130735, 34451, 129909, 85833, 188876,
    167833, 134195, 144202, 171679, 6527, 17772, 39522, 96937, 1267, 72214, 25703, 6365, 185987,
    22671, 92321, 34324, 18827, 846, 76745, 33225, 86150, 87006, 195823, 39065, 59676, 62936,
    60685, 46361, 46770, 40103, 166373, 178334, 96356, 82561, 15412, 54807, 29896, 61211, 6644,
    87326, 105817, 54705, 22816, 111573, 7282, 40119, 90579, 3032, 135836, 159428, 66254, 158220,
    27225, 92944, 137372, 118200, 50611, 90694, 136834, 40886, 81526, 49962, 150178, 196814, 1306,
    54071, 5944, 1329, 40017, 7192, 7615, 165664, 129922, 34860, 134421, 35151, 147907, 155044,
    159398, 22472, 7788, 7079, 144452, 68972, 144741, 173574, 82544, 2709, 79393, 51780, 96294,
    63616, 69014, 162188, 98303, 47954, 73022, 91380, 15877, 48004, 120142, 69057, 98860, 8152,
    127443, 93151, 27286, 194300, 131642, 36270, 2240, 170832, 62191, 69099, 48094, 88024, 166779,
    136222, 42634, 10044, 10190, 112420, 112439, 116440, 10303, 3809, 185103, 217296, 157793,
    192017, 97189, 190561, 132760, 129718, 28583, 217315, 37083, 100021, 160443, 180642, 28903,
    189229, 33158, 165335, 44854, 191125, 186343, 204668, 166333, 152799, 68446, 65689, 153004,
    213174]
private theorem eq8 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [33655, 21520, 18692, 144125, 55, 31586, 150025, 19515, 5669, 13677, 101271, 103753, 17409,
    76439, 25503, 67435, 110297, 5610, 14373, 6020, 79133, 18753, 119572, 24396, 78313, 25596,
    22642, 56186, 30765, 49538, 24423, 202469, 72620, 17879, 60098, 188937, 88109, 107913, 89536,
    168784]
private theorem eq9 : m8 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [5501]
private theorem eq10 : m8 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -7, -7) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5501]
private theorem eq11 : m8 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -5, -7) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [23493, 49202, 18692, 49175, 31586, 55, 49216, 31458, 55642, 52493, 150008, 103753, 159351,
    31565, 121758, 24281, 101271, 67435, 19515, 31612, 97405, 18753, 6020, 119572, 25541, 134284,
    71554, 21999, 56493, 63348, 165424, 190699, 80830, 137213, 51918, 60098, 197349, 209229,
    184219, 165110, 107913, 133653, 89536, 174725]
private theorem eq12 : m8 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -7, -5) (0, 1, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [5501]
private theorem eq13 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, -1, -3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [33655, 46013, 55, 18692, 38724, 136480, 49191, 141651, 150025, 19366, 49216, 31586, 17219,
    80197, 55642, 13926, 121239, 71925, 94624, 52507, 38785, 46246, 46184, 25541, 31674, 70711,
    17409, 55411, 18753, 22084, 13677, 13738, 39633, 103753, 126897, 6527, 130888, 6365, 67435,
    119572, 6204, 13778, 46091, 52803, 167833, 22671, 34324, 6020, 119476, 94701, 17772, 62391,
    76781, 39065, 196814, 129909, 21999, 144202, 122211, 6434, 22642, 31612, 25703, 33225, 25948,
    171679, 144421, 40472, 155567, 87532, 5944, 101271, 85833, 87326, 40103, 78842, 34860, 161734,
    190622, 85220, 150601, 162260, 27225, 15412, 846, 76745, 153765, 92233, 1329, 40017, 105819,
    7192, 2361, 26290, 50415, 8269, 40119, 98603, 56621, 153862, 7780, 188889, 7079, 15677, 30022,
    59932, 35353, 35371, 148025, 56765, 164878, 18193, 64092, 15877, 61282, 120142, 60089, 98455,
    136834, 174906, 49962, 2963, 82522, 60543, 150178, 105214, 71554, 49361, 35028, 50959, 175446,
    49538, 96948, 145869, 178459, 129922, 98634, 86053, 166373, 56493, 1558, 97218, 30948, 154381,
    35280, 114153, 96647, 161865, 63899, 8415, 111990, 32667, 144741, 23079, 159530, 2709, 17879,
    105702, 66254, 51780, 96294, 51918, 137372, 69057, 98860, 93002, 20403, 188937, 36270, 180261,
    105589, 20447, 98486, 86245, 153382, 187477, 189775, 159073, 93239, 217223, 174153, 128004,
    88024, 166779, 136222, 193641, 80404, 55268, 57996, 127590, 37001, 139512, 191159, 16348,
    190561, 217315, 117100, 163849, 58256, 16422, 74689, 37083, 11436, 160443, 122418, 113038,
    207606, 215702, 165110, 89536, 118614, 70191, 183045, 180840, 29555, 213174, 168784, 76301,
    76327, 38578, 13406, 113725]
private theorem eq14 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, -3, -1) (0, 1, 1) c14
  = m14 := by decide +kernel
private noncomputable def c15 : List Nat :=
  [17099, 158132, 31458, 46117, 140028, 55746, 61071, 25198, 108961, 145733, 81648, 33683, 177195,
    167701, 200004, 17527, 54594, 14321, 130270, 5692, 33884, 49485, 122247, 155516, 131231,
    24396, 87553, 6079, 1056, 29898, 72497, 30765, 122151, 92071, 68704, 2395, 79310, 95687,
    56430, 62133, 90934, 155044, 144452, 8341, 150550, 127443, 155856, 82727, 195880, 181943,
    207172, 169451, 10303, 106885, 58169, 118422, 160379, 217331, 11542, 175273, 24978, 201725,
    104463, 147761, 65796, 193034]
private theorem eq15 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -5, -1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [23493, 50278, 161534, 31458, 187350, 17367, 50826, 17506, 55746, 131010, 145733, 33897, 81648,
    33696, 19515, 62569, 46048, 61071, 60685, 14268, 86604, 72157, 87006, 92321, 97405, 122151,
    41862, 130735, 17525, 18827, 34451, 96937, 1300, 137006, 61268, 119735, 155044, 68760, 144452,
    183802, 35909, 109092, 93151, 155697, 87482, 62183, 181943, 10303, 184219, 117464, 91157,
    60823]
private theorem eq16 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -7, -3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [158132, 140028, 17257, 19515, 61895, 110153, 17367, 62851, 189684, 131010, 46048, 33683, 60877,
    167701, 31946, 56435, 33696, 92321, 60685, 148349, 137006, 87006, 3032, 35159, 5692, 18827,
    34451, 29898, 5883, 49352, 200004, 194310, 97896, 24396, 98056, 14796, 109092, 90694, 130735,
    33884, 96937, 72501, 127924, 30765, 61268, 68704, 79310, 22816, 165664, 114105, 195823,
    155044, 115298, 144452, 63044, 162986, 146062, 173574, 41862, 48036, 127443, 93151, 66557,
    62183, 64379, 111305, 159878, 181943, 112420, 203078, 10303, 169473, 73990, 106885, 44228,
    204668, 79819, 212153, 65796]
private theorem eq17 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -5, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [23493, 50278, 30705, 17099, 25198, 17367, 46117, 145733, 55746, 81648, 130735, 61071, 60685,
    167701, 52818, 200004, 14268, 17525, 39151, 54594, 62569, 158132, 62851, 97405, 122151, 31946,
    87006, 49452, 122247, 62429, 49485, 119735, 155044, 2684, 90668, 131272, 155856, 205702,
    10303, 11542, 175273, 117464, 213619, 75975, 171029]
private theorem eq18 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -7, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23502, 13531, 46038, 140028, 5610, 49217, 125, 29725, 80626, 13725, 31509, 62541, 49246, 46117,
    70711, 23755, 33954, 50859, 22574, 46048, 21925, 60994, 50887, 134992, 150025, 67577, 31674,
    19558, 31593, 25699, 62845, 51055, 129905, 31708, 175510, 33225, 29818, 168487, 183461,
    141667, 29733, 101349, 17480, 76608, 171675, 67691, 61170, 14192, 62554, 94705, 51107, 140057,
    111254, 39675, 6371, 54649, 34366, 154534, 46746, 122630, 855, 1164, 97598, 908, 39044, 65927,
    67435, 30907, 1226, 97543, 50927, 67633, 125629, 90908, 6041, 54052, 56186, 53284, 97605,
    96856, 54047, 131010, 62991, 60483, 31928, 47170, 6020, 20060, 34654, 153259, 864, 14373,
    54863, 18921, 7115, 49674, 22040, 114021, 15025, 1791, 147907, 78288, 103850, 149970, 77992,
    77043, 115649, 125034, 207118, 56547, 63322, 33309, 92651, 20514, 67846, 171941, 103949,
    125494, 125020, 119801, 35195, 202469, 72620, 129950, 122672, 47381, 162986, 41089, 159476,
    203766, 146062, 147947, 87532, 26765, 130014, 131471, 150805, 35573, 129963, 186750, 73808,
    137547, 120143, 171208, 15412, 79545, 66557, 57266, 73072, 24810, 19169, 27521, 97050, 49650,
    115546, 115594, 137155, 26137, 174070, 124200, 20161, 121794, 15759, 111986, 51689, 35950,
    36504, 121351, 72938, 2757, 32170, 64082, 27207, 57366, 9245, 2807, 131793, 105917, 80323,
    105754, 158439, 209048, 118251, 8766, 105938, 59808, 105561, 131579, 68111, 47107, 98835,
    93151, 101975, 104017, 103856, 98924, 17694, 105589, 159570, 35633, 36603, 15494, 51525,
    186171, 24074, 8228, 92598, 92620, 105267, 35321, 115813, 36104, 79393, 36146, 63591, 141153,
    63616, 136496, 125040, 20384, 68075, 124787, 8081, 101615, 41375, 121378, 73013, 24707, 98368,
    102426, 112079, 92990, 105790, 40911, 52940, 49966, 161242, 181668, 169124, 71103, 42306,
    195862, 187488, 155958, 188221, 119247, 165824, 181780, 217071, 174950, 87986, 197234, 173993,
    213824, 213452, 88024, 9954, 158232, 181943, 27756, 183849, 142271, 68216, 99424, 217347,
    217374, 106406, 217380, 178681, 57791, 204380, 217134, 151293, 3760, 215037, 185075, 43205,
    91902, 212366, 193670, 128692, 128021, 10468, 181526, 183013, 44189, 210421, 215760, 44202,
    209337, 217405, 133204, 129062, 11911, 28836, 207604, 83971, 190865, 37761, 122732, 120507,
    92303, 183180, 215702, 5157, 179865, 24901, 28901, 164140, 160705, 159296, 117365, 205365,
    217174, 117403, 136551, 111029, 123864, 217249, 207309, 187221, 186330, 44902, 192824, 90745,
    109951, 75601, 179074, 100609, 180000, 104412, 215935, 217269, 167495, 195625, 217202, 144661,
    213620, 126684, 184321, 212773, 189421, 130697, 177992, 70345, 59260, 29217, 183660, 108312,
    139813, 185805, 168197, 89677, 199518, 217416, 204093, 157109, 194161, 147619, 33553, 38487,
    200281, 211689, 194133, 76243, 13099, 217436, 103181, 164586, 13211, 13269, 174395, 207406,
    13331, 147761, 101053, 101061, 168272, 211609, 110128, 29608, 118006, 54488, 195391, 108780,
    213202, 101164, 217449, 207706, 188098, 68480, 173835]
private theorem eq19 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private noncomputable def c20 : List Nat := [5501]
private theorem eq20 : m19 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [5501]
private theorem eq21 : m19 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, 1, -3) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [5501]
private theorem eq22 : m19 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, 3, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [5501]
private theorem eq23 : m19 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, 1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [49187, 136480, 18692, 46013, 140028, 46046, 17219, 49216, 22292, 17409, 55411, 18753, 46091,
    46117, 13677, 94624, 154607, 46184, 33884, 13738, 29806, 29818, 5692, 150025, 31530, 80197,
    136065, 31327, 96856, 134343, 71554, 54807, 39065, 22113, 72497, 1250, 1164, 33598, 137019,
    6020, 72209, 130558, 24366, 200004, 95262, 86132, 55896, 161582, 14012, 171675, 150224, 54233,
    158703, 6079, 54594, 49392, 95657, 153765, 68655, 39339, 104634, 29884, 826, 34518, 121769,
    25712, 21995, 155380, 52803, 198848, 76781, 177201, 632, 61363, 61231, 177195, 6387, 171930,
    184685, 108961, 735, 72267, 55966, 26026, 24210, 81518, 173525, 94645, 97605, 24190, 17772,
    157452, 72341, 6204, 131134, 6379, 22670, 35028, 67435, 22642, 150166, 62625, 19729, 26188,
    176826, 20161, 56493, 47381, 145435, 103969, 92634, 78842, 40130, 155567, 2415, 98634, 161734,
    92150, 113946, 90934, 40596, 124961, 98099, 1558, 23652, 144452, 7096, 98221, 15689, 99006,
    15176, 53051, 7525, 29946, 63111, 96872, 141792, 96948, 111924, 92651, 79310, 34798, 40103,
    49566, 7303, 76807, 91627, 119756, 35149, 145663, 120036, 97218, 66265, 67054, 8341, 35353,
    15258, 72883, 164862, 36446, 137473, 110822, 105892, 153291, 54411, 189758, 18193, 159528,
    105974, 71413, 137358, 163091, 51489, 205536, 2963, 92233, 92620, 150421, 80750, 76909, 86053,
    159466, 150905, 147931, 82198, 82389, 120106, 174850, 36474, 143763, 145917, 1948, 68947,
    187431, 20787, 158749, 8530, 71853, 17879, 166087, 98749, 68976, 35573, 105538, 66496, 172011,
    137223, 47564, 166143, 82449, 171113, 18289, 61282, 54999, 98409, 55018, 19027, 64316, 93002,
    98455, 66557, 174906, 36287, 159416, 98486, 53059, 183531, 56967, 22374, 1386, 2361, 114153,
    128112, 91664, 85945, 80019, 60748, 91368, 112055, 20016, 150760, 36540, 190699, 109338,
    141267, 32191, 9335, 71053, 15877, 15916, 155697, 20403, 40886, 73046, 134522, 35633, 57270,
    19169, 166713, 60543, 153382, 115774, 51697, 112234, 95747, 66219, 181738, 118883, 153810,
    68972, 17890, 87598, 64114, 92918, 188937, 161599, 191761, 190676, 195850, 57466, 42327,
    50008, 82727, 207904, 217223, 64444, 210350, 97104, 217465, 217475, 151046, 135380, 193077,
    201227, 206302, 123112, 60239, 82881, 151088, 71179, 217490, 128560, 99438, 215653, 71296,
    207206, 217120, 205259, 151314, 16165, 33345, 10447, 196008, 114357, 163498, 55268, 132604,
    138274, 43360, 217513, 151455, 43483, 160010, 202111, 36826, 74115, 129687, 79638, 203735,
    178754, 217523, 181480, 179312, 128803, 180556, 77557, 10772, 4238, 217545, 28344, 199799,
    143910, 107085, 160286, 118340, 88805, 85325, 28467, 142712, 99864, 178890, 203415, 58169,
    151755, 177654, 190972, 11185, 208125, 202583, 200876, 50132, 128930, 146922, 11272, 188423,
    102889, 134648, 50158, 163849, 104941, 86083, 158865, 74739, 189156, 11495, 217564, 120394,
    190178, 138576, 163897, 176361, 208588, 182334, 152052, 115410, 186314, 194799, 37534, 53940,
    183643, 152154, 201657, 48746, 176924, 217576, 122126, 190218, 94317, 166247, 58652, 182422,
    58656, 200544, 135488, 84071, 215702, 28914, 172889, 165781, 136790, 211471, 130685, 164197,
    170137, 216286, 165110, 188619, 187229, 107844, 164264, 201333, 58857, 182530, 155228, 177908,
    195481, 125581, 24978, 175317, 213134, 109969, 44983, 182568, 176563, 140903, 187939, 182657,
    75859, 84316, 217586, 148908, 126684, 85484, 149089, 183045, 201772, 65139, 115214, 168186,
    154900]
private theorem eq24c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [120631, 213352, 183194, 217604, 198461, 157004, 190437, 201354, 170442, 217622, 201954, 139002,
    38389, 16809, 66925, 103150, 157109, 100884, 143508, 157161, 29385, 120728, 139086, 147661,
    65649, 200651, 189512, 108471, 13255, 122568, 209024, 164638, 202786, 49130, 134100, 180977,
    182955, 108811, 205525, 208480, 113725, 191865, 143613, 153567]
private theorem eq24c450 : m24c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-2, -1, 1) (0, 1,
  1) c24c450 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  (c24c0 ++ c24c450) = m24 := (fastChain eq24c0 eq24c450)
private noncomputable def c25 : List Nat :=
  [54008, 134826, 158132, 17130, 5552, 17099, 59542, 76480, 13725, 153732, 13872, 101330, 50859,
    110158, 59613, 68, 81664, 141665, 145, 183761, 21925, 77925, 54183, 33932, 32515, 150015,
    134838, 145733, 130512, 62778, 80676, 46483, 122151, 97439, 208713, 101310, 6434, 94660,
    108851, 153726, 166482, 25736, 61132, 150101, 81495, 46312, 1300, 119164, 39512, 50377, 1056,
    18941, 14373, 103313, 6212, 6419, 113757, 183057, 90796, 166422, 153248, 125299, 19765, 65950,
    31283, 166511, 39607, 155331, 141737, 34473, 25917, 141789, 158704, 26649, 19007, 150612,
    121353, 131781, 67577, 55746, 31336, 6747, 17527, 51188, 96847, 96546, 76745, 66095, 70817,
    14548, 165362, 150441, 63186, 68813, 21763, 122918, 67061, 72921, 2516, 163127, 129604, 60035,
    66413, 149561, 164878, 135731, 20345, 186650, 5996, 40399, 149967, 166546, 80245, 26464,
    56308, 115871, 95769, 51689, 112042, 143755, 141877, 68936, 140111, 149547, 60615, 51769,
    174841, 73769, 173589, 8081, 148077, 63700, 101864, 14818, 98803, 121378, 51870, 95829, 8786,
    14882, 95854, 118792, 57202, 24738, 101975, 137638, 64353, 97078, 64424, 180348, 42390,
    202488, 99635, 146580, 142474, 83207, 185129, 166176, 217645, 217654, 142552, 127580, 175024,
    144607, 141086, 123484, 11084, 74434, 19252, 217666, 147435, 211014, 217682, 121137, 152631,
    12816, 209616, 217416, 157103, 186502, 174777, 160981, 76094, 84667, 143551, 171491]
private theorem eq25 : m24 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, -1, 3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [5501]
private theorem eq26 : m25 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -1, 7) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [5501]
private theorem eq27 : m25 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -3, 5) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [5501]
private theorem eq28 : m25 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -1, 5) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [19361, 55, 52468, 25144, 33407, 97341, 13693, 70728, 87181, 131116, 87229, 60859, 55712, 26090,
    61241, 53191, 71989, 46399, 66994, 121758, 121244, 13650, 86538, 1176, 55949, 96540, 73125,
    30245, 50349, 70711, 60702, 46468, 49485, 34084, 39705, 154660, 126139, 131231, 95458, 42123,
    35982, 115813, 68056, 141179, 2858, 155616, 141936, 92946, 142120, 166777, 207873, 116891,
    109665, 144683, 133833]
private theorem eq29 : m25 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -3, 7) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [54010, 158132, 55, 5547, 38724, 134133, 17099, 33753, 76444, 38787, 46246, 13693, 50364,
    141651, 25198, 144086, 62851, 55746, 70711, 46207, 61071, 19435, 5770, 25541, 32515, 46226,
    121758, 71897, 60859, 60702, 49485, 70732, 134264, 130886, 61888, 144163, 31586, 49720, 6527,
    77925, 71925, 23818, 31283, 46629, 101470, 167833, 14120, 35021, 144202, 14065, 56010, 122151,
    33961, 59675, 33225, 97360, 68639, 62391, 181611, 134183, 17525, 46483, 150067, 39544, 14183,
    6157, 19765, 6434, 52818, 119476, 137027, 14548, 115546, 145733, 91323, 96546, 154956, 166482,
    126861, 51102, 1604, 87326, 178459, 203493, 130270, 168919, 95687, 27003, 154321, 34860, 7130,
    63418, 41614, 157461, 49325, 144144, 31612, 185981, 65950, 137155, 20514, 122247, 80245,
    131231, 14769, 109060, 15677, 150550, 41079, 63899, 56765, 159031, 141934, 131534, 64234,
    137372, 64335, 82522, 76737, 153248, 49538, 188889, 40269, 77043, 99020, 59932, 141245, 15769,
    111990, 140336, 41753, 112042, 67997, 115787, 140124, 141257, 162260, 164773, 96294, 64092,
    161155, 131781, 90668, 2858, 77127, 41386, 119970, 51870, 47103, 112079, 136597, 9417, 180261,
    15494, 174914, 171534, 202300, 217702, 42390, 116124, 114313, 82841, 161904, 88024, 166779,
    42564, 158232, 190747, 217727, 104102, 10303, 186143, 32313, 10679, 163599, 123368, 201520,
    168022, 148147, 123395, 16291, 191912, 160332, 217733, 74423, 136760, 160362, 160379, 37083,
    44156, 160435, 213619, 209391, 121137, 214147, 166338, 198970]
private theorem eq30 : m24 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [134826, 33655, 5576, 17130, 76480, 13872, 145, 52468, 59542, 17964, 50887, 110158, 47160,
    81495, 168487, 21925, 101286, 150101, 101330, 148342, 14528, 61241, 51054, 127398, 14088,
    6555, 158704, 168522, 19007, 186650, 71970, 6747, 5996, 18941, 38965, 54052, 70817, 39151,
    103313, 165357, 63145, 192181, 35102, 92447, 115871, 35982, 115797, 66413, 144804, 164878,
    24738, 15426, 101975, 110895, 64353, 3438, 213824, 74541, 208630, 192258, 104607, 117908]
private theorem eq31 : m30 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [23493, 19366, 33655, 153150, 30705, 31544, 31674, 130735, 46129, 14268, 17628, 170719, 34313,
    121239, 47160, 68618, 81495, 52468, 34324, 62554, 49452, 61241, 51262, 39097, 38886, 34584,
    5944, 40395, 67061, 140829, 15426, 183817, 174155, 208630, 192258, 117908]
private theorem eq32 : m30 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [33655, 153150, 5576, 13872, 31544, 18953, 17964, 47160, 21925, 141686, 76636, 101286, 39279,
    68618, 19574, 34324, 31777, 25851, 5944, 195414, 6549, 149886, 168522, 171179, 49468, 105214,
    54685, 196814, 34584, 17988, 22040, 70817, 62554, 49452, 40399, 68704, 67722, 56430, 20536,
    98698, 82186, 150601, 115797, 164878, 2684, 26757, 41844, 105702, 127443, 15426, 183817,
    127957, 9711, 217286, 174155, 171238, 169451, 50066, 74541, 81127, 104607, 30702]
private theorem eq33 : m30 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [23493, 21, 134826, 17130, 5552, 13872, 46129, 14268, 145, 59542, 72190, 17628, 30705, 153726,
    101286, 68618, 61241, 19007, 21936, 34584, 150156, 51054, 127398, 131043, 35231, 63348,
    115797, 66413, 144804, 186650, 104002, 15426, 208630, 141474, 117908]
private theorem eq34 : m30 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [54010, 33655, 161529, 5576, 55, 13872, 46160, 50859, 150015, 13693, 38808, 50364, 29733, 5770,
    33944, 33260, 126897, 187357, 130512, 70711, 21925, 55730, 25541, 47160, 34079, 25851, 206488,
    19574, 54052, 154956, 141686, 65950, 34271, 6685, 149944, 94660, 168487, 33225, 185981, 68639,
    101470, 195414, 65981, 33276, 70732, 56010, 14120, 1056, 14548, 34473, 17988, 150067, 134265,
    6555, 40399, 68704, 67722, 63145, 56203, 56430, 27003, 20536, 171150, 41081, 96294, 8790, 908,
    6747, 34324, 91323, 14462, 7570, 26290, 73125, 154321, 77043, 30948, 109060, 78410, 63899,
    2516, 41121, 144804, 164878, 186723, 35542, 137372, 127443, 24738, 79537, 136597, 64331,
    15956, 27318, 41614, 105214, 49325, 70817, 50959, 2395, 8976, 203360, 131231, 96328, 168522,
    129576, 26464, 137191, 34988, 171725, 35280, 115871, 129820, 90181, 8494, 147980, 115797,
    2029, 23079, 64092, 73769, 51904, 60088, 112079, 9417, 32225, 188166, 105589, 66597, 186171,
    32981, 2301, 69393, 54157, 9711, 110895, 177332, 217286, 42375, 171238, 42390, 189784, 114313,
    3438, 88024, 190747, 217747, 69874, 103557, 217098, 169451, 27996, 196953, 55228, 145554,
    112629, 205750, 16291, 207873, 142586, 134628, 132689, 188402, 74541, 19252, 44007, 158475,
    179997, 37083, 151876, 156515, 158915, 151905, 111061, 147435, 213144, 190397, 209391, 84502,
    68345, 117660, 133875, 168197, 12816, 160981, 76092, 52756, 191649, 182860, 104607, 202258,
    59401, 70633]
private theorem eq35 : m24 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat := [5501]
private theorem eq36 : m35 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [13531, 134133, 5547, 38724, 158132, 17099, 17964, 33683, 141651, 46226, 19435, 122151, 49720,
    76636, 60702, 71925, 49485, 39279, 134316, 38785, 49468, 6434, 6636, 130886, 40474, 46483,
    144202, 178459, 34860, 15392, 157461, 31777, 39544, 166482, 167833, 115538, 130270, 150550,
    140336, 105702, 171179, 64234, 52891, 76737, 34584, 31612, 62554, 1604, 80245, 203493, 46826,
    95687, 162962, 98698, 40699, 63418, 82186, 15769, 111990, 41844, 164773, 21678, 134468, 73851,
    90694, 136834, 180261, 82522, 217702, 10303, 50687, 88397, 62249, 163599, 142552, 172463,
    48512, 160362, 94080, 11436, 81127, 210882, 30702]
private theorem eq37 : m35 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [5501]
private theorem eq38 : m35 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [134826, 134133, 5547, 5552, 158132, 17130, 59542, 68, 17964, 110158, 17099, 76480, 101330,
    46226, 145, 61071, 87180, 38787, 108851, 145733, 150101, 81495, 33932, 60702, 153248, 122151,
    148342, 6157, 165357, 60859, 183761, 55746, 49485, 46483, 18941, 166482, 183057, 95512,
    159031, 186650, 131781, 64234, 1176, 5996, 96546, 76737, 1300, 39544, 103313, 6434, 119164,
    80245, 203493, 165675, 126139, 158704, 17791, 14769, 19007, 21763, 40699, 67061, 35982, 66413,
    164773, 134468, 73851, 15426, 64353, 202488, 142416, 142552, 10824, 151713, 144607, 83546,
    121137, 214147, 192258, 200674, 30702]
private theorem eq39 : m35 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [54010, 134826, 158132, 17130, 55, 5552, 52468, 25160, 134133, 17099, 33407, 59542, 13872,
    76480, 38787, 13693, 145, 110158, 153732, 101330, 31586, 32515, 59613, 121758, 60859, 61071,
    21925, 13650, 60702, 66994, 94660, 70711, 70728, 14065, 208717, 61241, 77925, 31810, 101310,
    108851, 153712, 166482, 122151, 183057, 101470, 150101, 81495, 145733, 14528, 135070, 31283,
    166422, 18941, 148342, 31612, 51054, 103313, 14088, 6147, 6434, 39512, 55746, 1176, 76745,
    14183, 19765, 65950, 101286, 35102, 158704, 41116, 96546, 34473, 153248, 1300, 95512, 203493,
    154321, 14769, 19007, 109060, 7130, 35321, 183793, 67061, 73216, 155534, 159031, 66413, 73851,
    31336, 14120, 17525, 5996, 49485, 46483, 66095, 39802, 40399, 73125, 165362, 141737, 126139,
    131231, 40269, 35231, 137191, 56308, 21763, 115871, 8357, 141245, 63899, 95769, 51689, 41753,
    67997, 35982, 115797, 144804, 64092, 186650, 131781, 2858, 77127, 148077, 63700, 155618,
    131538, 51870, 95829, 118792, 15426, 97829, 64353, 142120, 64424, 42390, 202488, 3438, 166777,
    102601, 158232, 217727, 167731, 206228, 146580, 159997, 93690, 217654, 123476, 197917, 74423,
    158475, 88905, 217666, 12500, 147435, 208630, 211014, 121137, 214151, 192258, 143551, 141474,
    117908]
private theorem eq40 : m24 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [25144, 50859, 33932, 54183, 378, 121244, 134838, 80676, 87181, 71989, 14373, 97439, 55712,
    119164, 166511, 150441, 163127, 60035, 150015, 50349, 130512, 14303, 34084, 39705, 125299,
    155331, 14548, 149967, 122918, 141877, 60615, 66492, 137638, 109665]
private theorem eq41 : m40 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23493, 21, 38724, 5547, 72190, 46129, 131043, 68639, 14268, 30705, 21936, 157461, 35021, 55949,
    91323, 150067, 150156, 127398, 165142, 14548, 20514, 188889, 171150, 63348, 88024, 190747,
    104102]
private theorem eq42 : m40 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [21, 38724, 5547, 33753, 54183, 134838, 97360, 14373, 68639, 157461, 31350, 119164, 155331,
    163127, 91323, 70817, 150067, 141789, 14548, 27003, 188889, 171150, 60035, 161155, 88024,
    129675, 104102, 52105, 217765, 116984, 136760]
private theorem eq43 : m40 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [23493, 21, 5547, 72190, 54183, 134229, 30705, 378, 71989, 31350, 14268, 134838, 121244, 35021,
    5921, 119164, 7541, 157461, 91323, 14373, 127398, 97439, 155331, 149967, 188889, 171150,
    60035, 119684, 129675, 16083]
private theorem eq44 : m40 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R04.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 19 dirs17 dirs19 (2,1,4) (-2,1,1) (0,1,1) R04.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq1
    sp1
private theorem done4 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-1,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-3,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-1,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-3,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq7
    sp7
private theorem done3 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,-1,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-5,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-7,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-5,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-7,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq12
    sp12
private theorem done8 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,-3,-3) (0,1,1) R04.union m2 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,-1,-3) (0,1,1) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done15 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-5,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-7,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-5,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-7,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done14 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,-3,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done18
private theorem done2 : Certified 17 19 dirs17 dirs19 (2,1,4) (-2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done20 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,3,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,1,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,3,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,1,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq23
    sp23
private theorem done19 : Certified 17 19 dirs17 dirs19 (2,1,4) (-2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-1,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-3,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-1,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-3,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,-1,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-5,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-7,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-5,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-7,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,-3,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-1,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-3,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-1,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-3,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,-1,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-5,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-7,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-5,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (2,1,4) (-8,-7,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 19 dirs17 dirs19 (2,1,4) (-4,-3,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 17 19 dirs17 dirs19 (2,1,4) (-2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done24

theorem complete : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo1.R04.NegX
