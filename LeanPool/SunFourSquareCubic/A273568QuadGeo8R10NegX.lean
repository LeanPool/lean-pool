/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R10Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R10.NegX
/-- Packed bitset 0 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask0 : Nat := sunMask% [
  "fe6g10/a2ffffa2ffffaafffffeffffa2ffffe2ffffe6ffffe2ffffaaffffa3ffffa2fffffaffffe6ffffb",
  "3ffffefffffafffffb3ffffe6ffffb3g10/a2g10/08f04f8cf8cf1ff06f0fffff28f44f5fff4f2af26fccf",
  "ccffff55f4af0ff19f17ff8f24f0cf9ff08f04fccfccf1ff15f4cf94f0ff06ffff55fccfccf39f15ffffff",
  "f88faeg19/eafbff22f3ff2af7ff76ffff22f3ff6ff7ffe6f7ff63f3fff3fbffffffff66f7ffffffffe6f7",
  "ff22f3ff66ffff2ff3ff3ff3ff66f7ff33f3ffffffff22fbfffffffff2f26ffefaeff3f26ff2f2fffefeef",
  "feffeff2f26ffffffff6f66ffffffff3f37ff2f26ff2f3g15/2f36ff6fa6ffff26ff3fb7ff6f66ff7f37ff",
  "ffffff2faeffffffffcf05ffcf8dffcf05ffcf0fffcf65ffeff5ffff37ffcf05ffcf4fffdf0fffcf8dffcf",
  "15ffef1fffcf25ffff45ffcf05ffcf95ffff05ffff15ffcf45ffdf15ffffffffcf87fffffff00f07f8cf8e",
  "fffffff00f0ffffffff56ffef22f26fffffffc4f56f60f0ff08f0efa2f26f00f1ff8af26fc4f46fa2f26f4",
  "4f87ffff57fffffff66fe6f1ff17fffffff51f97ffffffff3f75ffffbdf13f35ffbfbff3bf75f5fff5f33f",
  "3ff57f75ff7f75f53f7ff13f35f13f35f13ffff1bfb5fd7f75fffffff5ffb5f1ff35f33f35f57f75f13f35",
  "ffffffffbfbffffffff08f84f9ef8df6ff66f88f0ff29f44f56ffff22ff6f62f26fc4f54f51f1ff4ff44f0",
  "0f04fc4f5ff28f04fc4f44f4cf44f44f84f2ff04f33fd5f66f66f11f17fffffff51f97fffffff22f26faef",
  "aef22f3ffaafaff6af66ffefffff2f36f66f26fe6ff6f62f2ff22f26ff3f66f22f3ffaff26fe6f66f22f26",
  "ff6fa6faffaefffffff66f76f33f37fffffff22fa6fffffff88f8ff8cf8ff81f0ff00f0ff28f4ff56ffff2",
  "ff2ff50f0ffc4f6ff4ff5ff0af2ff11f1ff88f9ff08f8ffd5fcff40f0ffffffff2ff2ff33f1fffefdff33f",
  "3ffffffff00f8ffffffff88f8ff8cfecf8ff8dfa8f8ffaafeefdeffcffafaeffefaefecfccfc8f8ffccfcc",
  "faafaef88f9ff8af8cfcefccf88f8cfccf8ffffffffbbfddfccfccfddfddfffffff8af8efffffff00fcff8",
  "cfcff00fcff00fcfff8fcff56ffff22fefffffeffc4fcff48fcff00fcfffffcff00fdff0afcffffffff00f",
  "cff4fffff9ffdff33fdffffffff1g11/22feffffffff19f95ffdf9df55f1df11f1ff3bf55f57ff5ff3fb7f",
  "51f1dfd5f75f51f1ffffffff31f15f11ffff3ff37fd5fd5g13/3ff37ff3f1df55f55ff5f15fffffff11f97",
  "fffffff00f94f9df9df00f95f04f9ffa8ff4fffffff22fb6f40ff4ff4fd4fc8f9ff88f9cf51f95faafbff6",
  "eff6fc4fd4f2ffb6f44f94f0ff94f33fb5fffffff11f95ffffffff2ffefffffff4ff44f8ff8cfffffff0ff",
  "0ff2ff44fffff4faffaeffff64feff66f4ff8ff0ff0ff5ff04f1ff1ff8ff04fcff44f4ff04f4ff84ffff04",
  "ffff95f6ff6ff1ff15fffffff1ff8ffffffff44f5ff8cfdcf0ff54f22f7ff39f55ff6ffcfa2f76f62f76fe",
  "6f76fd8fdff00f54f40f54fffffff08f56fffffff00f54f44fd4f0ff55f3ff55f44f54f19f55fffffff88f",
  "defffffffaafa6faefaffffffffe6f6ffaaf66fffffeff2f26fe2f26fe7f66feaf6ffa2f26fa6f27fe6f7f",
  "ffaf26ff7f77fffffffeffa6ffff3fff3f37fe6f66fb3f3fffffffff7ff7fffffff08ffff9dffdf08ff4f1",
  "affff28ffcf5fff4f2aff6f4dff4ffeffef48ffff08ff4f18ff4f0cffff4cff4ffffffff8ffcf4eff4f0ff",
  "f4fffffff4fff4f19ff5fffffff2ag10/00f05f9ff9df00ff5f00f0ff68f4ff56ffffa2f27fccf8dffcfed",
  "fdff8ff00f05f00f05f23f3ffffffffc4f45f00f05f4ff85f0ff05f33f1dff4f55f15f15fffffff11f97ff",
  "fffff0ff46faffaefffffff22g10/56ff6f66f66f51f1ffc4f46f50f2ff01f06f1ff17f00f9g14/00f46ff",
  "5f97ffff2efffffff4cf46f13f17fffffff2afa6g151/19ff5f9df9dfd9f9dfffffff3fff7f57ff5f33f37",
  "f5ff15fd5f57fd9f9ff11f15f19f15f11f1ff1ff15fd5f57fb3ff7ff5ff5f1ff15f3ff15ff5f5df11f95ff",
  "fffff57fdffffffff00f8cf8cf8cf0ffccf88f8ffb8fccfffffff22faef40ffcfe5fecf40faff00ffcf0ff",
  "8cf00fffff8f8dfc4fccff8f8df4ff8cfffffff33f9df4cfecf11ffdfffffff00f9efffffff0fff4ffffff",
  "f00f14f80f1ff3cf56f56ff4f66ff6f43f14fc4f54fc0f1ff88f9cf00f14f2ff3ff08f94fc5fd4fffffff4",
  "ff94f0ff15fffffff66f76f11f15fffffff8af9efffffff64f54f8ffbff00f1ffffffff3cff4f56ff4f2af",
  "36fc0f54fc4f54fccf9ff00f14f44f54fffffff0af15fccffef0ff14f44f94f0ff14g13/11f15ffffffff0",
  "f9efffffff21f04f8cf8cf00f0cf00f4ff28fc5f56ff4f22f26f41f26fc4f44f40f0ff40f04f00ff4f00ff",
  "fffcf04fc4f4ff10f04f54f84fffffffbff9dfc4f64f11f15fffffff00f86g14/df9dffffffff0f0fff8fc",
  "cff6ffcff2f2fff0f04ffcf4cff8f8fffff44ff1f15ff2f3fff8f04ffcfccff0f04ff4f84fffff4ffff1ff",
  "f4f5cff5f55ffffffff4f86g14/cf8cff0f0fff8f0fffcffcffeffcffef66ff0f0cff4f44ff9f9fff4f04f",
  "f1ff5ffffffff8f86ffcf44fffff4g11/4ffffffff4f44ff3f37ffffffff6faffffffff22f26faefaef22f",
  "26f22f3fffaf66f76ff6f22ff6f73f3ffe6f66f72f2ff22f26f22ff6f22f3fffffffff6f66fffffff66fa7",
  "ffff2ff33f37f76f6ff33f37ffffffff2fa6g13/8fffcf0fffcf0g11/5fff6f6fffffffff6fcfff5ffffff",
  "f0fff4f0fff5f8fffff0fff4fefff4f0fff6f4fff4f0fff4f3fff5f4fff4f1fff5fffffff0fff6ffffff"]

/-- Packed bitset 1 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask1 : Nat := sunMask% [
  "fe6g10/a2ffffa2ffffaafffff6ffffa2ffffe2ffffe6ffffe2ffffa2ffffa2ffffa2fffffaffffe6ffffb",
  "3ffffefffffafffffb3ffffe6ffffb3g10/a2g10/08f04f8cf8cf0ff04f0fffff28f44f5eff4f2af26fccf",
  "ccfddf55f48f0ff19f15ff8f04f08f1ff08f04fccfccf1ff15f4cf84f0ff04f7ff55fccfccf19f15ffffff",
  "f88f8eg19/aafbff22f3ff2af7ff76ffff22f3ff6ff3ffe6f7ff62f3fff3f3ffffffff66f7ffffffffe6f7",
  "ff22f3ff66ffff2ff3ff3ff3ff66f7ff33f3ffffffff22fbfffffffff2f26ffefaeff2f26ff2f2fffaf66f",
  "feffeff2f26ffffffff6f66ffffffff3f37ff2f26ff2f3g15/2f26ff6fa6ffff26ff3f37ff6f66ff3f37ff",
  "ffffff2fa6ffffffffcf05ffcf8dffcf05ffcf0fffcf45ffeff5ffff37ffcf05ffcf4fffcf0fffcf8dffcf",
  "05ffcf1fffcf05ffff45ffcf05ffcf85ffff05ffff15ffcf45ffdf15ffffffffcf87fffffff00f07f8cf8e",
  "fffffff00f0ffffffff56ff6f22f26fffffffc4f46f40f0ff00f06f22f26f00f1ff08f06fc4f46f22f26f4",
  "4f87ffff57fffffff66f66f1ff17fffffff11f97ffffffff3f35ffffbdf13f35ffbfbff3bf75f57ff5f33f",
  "3ff57f75ff7f75f53f3ff13f35f13f35f13ffff1bf35fd7f75fffffff57fb5f1ff35f33f35f57f75f13f35",
  "ffffffffbfbffffffff00f04f8cf8df6ff66f00f0ff28f44f56ffff22ff6f62f26fc4f44f51f1ff4ff44f0",
  "0f04f44f5ff08f04fc4f44f44f44f44f84f0ff04f33f15f66f66f11f15fffffff11f97fffffff22f26faef",
  "aef22f2ffaafaff2af66ffefffff2f26f62f26fe6ff6f62f2ff22f26ff2f26f22f3ff2ff26fe6f66f22f26",
  "ff6fa6faffaefffffff66f66f33f37fffffff22fa6fffffff88f8ff8cf8ff00f0ff00f0ff28f4ff56ffff2",
  "ff2ff40f0ffc4f4ff4ff4ff00f0ff11f1ff88f9ff08f0ffc4f4ff00f0ffffffff0ff0ff33f1fffcfcff33f",
  "3ffffffff00f8ffffffff88f8ff8cf8cf8ff8df88f8ffaafeefdeffcffafaeffafaefccfccfc8f8ffccfcc",
  "faafaef88f9ff88f8cfccfccf88f8cfccf8ffffffffbbf9dfccfccfddfddfffffff88f8efffffff00fcff8",
  "cfcff00fcff00fcfff8fcff56ffff22fefffffcffc4fcff40fcff00fcfffffcff00fdff08fcffffffff00f",
  "cff4fffff8ffcff33fdffffffff1g11/22feffffffff11f15ffdf9df11f15f11f1ff39f55f57ff5ff3f37f",
  "51f15fd5f55f51f1ffffffff11f15f11ffff3bf37fd5f55g13/3ff37ff3f15f55f55ff1f15fffffff11f97",
  "fffffff00f94f9df9df00f95f00f9ff28fd4fffffff22fb6f40ff4ff4fd4fc8f9ff88f9cf11f95faafbff6",
  "eff6fc4fd4f2ffb6f44f94f0ff94f33f95fffffff11f95ffffffff2ff6fffffff4ff44f8ff8cfffffff0ff",
  "0ff2ff44fffff4faffaeffff44feff66f4ff0ff0ff0ff0ff04f1ff1ff0ff04fcff44f0ff04f4ff84ffff04",
  "ffff15f6ff6ff1ff15fffffff0ff8ffffffff44f5ff8cfdcf0ff54f22f7ff39f55ff6ff4f22f76f62f76fe",
  "6f76fc8fdff00f54f00f54fffffff08f54fffffff00f54f44fd4f0ff55f3ff55f44f54f11f55fffffff88f",
  "defffffffa2f26faefaffffffffe6f6ffaaf66fffff6ff2f26fe2f26fe6f66fe2f2ffa2f26fa2f27fe6f7f",
  "ffaf26ff7f77fffffffeffa6fbff3fff3f37fe6f66fb3f3fffffffff7ff7fffffff08ffff9dffdf08ff4f0",
  "8ffff28ff4f5fff4f2aff6f4cff4feeff6f48ffff08ff4f08ff4f08ffff4cff4ffffffff8ffcf4cff4f0ff",
  "f4fffffff4fff4f19ff5fffffff2ag10/00f05f9df9df00ff5f00f0ff28f4ff56ffff22f27fc8f8dffcfcd",
  "fcff8ff00f05f00f05f22f3ffffffffc4f45f00f05f4ff85f0ff05f33f15ff4f45f11f15fffffff11f97ff",
  "fffff0ff06faefaefffffff22g10/56ff6f66f66f51f17fc4f46f40f0ff00f06f1ff17f00f1g14/00f06ff",
  "5f97ffff26fffffff44f46f11f17fffffff22fa6g151/11ff5f9df9df99f9dfffffff3fff7f57ff5f33f37",
  "f5ff15fd5f55fd9f9ff11f15f11f15f11f1ff19f15fd5f55f33ff7ff5ff5f1ff15f3ff15ff5f55f11f15ff",
  "fffff55fd7fffffff00f8cf8cf8cf0ff8cf88f8ffa8fccfffffff22faef40ffcfc4fccf40f8ff00ffcf0ff",
  "8cf00fffff8f8dfc4fccff8f8df4ff8cfffffff33f9df44fccf11ffdfffffff00f9efffffff0fff4ffffff",
  "f00f14f00f1ff28f54f56ff4f66ff6f40f14fc4f54f40f1ff88f9cf00f14f0ff1ff08f14fc4f54fffffff4",
  "ff94f0ff15fffffff66f76f11f15fffffff88f9efffffff44f54f8cf9ff00f1ffffffff28ff4f56ff4f22f",
  "36f40f14fc4f54fc8f9ff00f14f44f54fffffff08f15fccffcf0ff14f44f94f0ff14g13/11f15ffffffff0",
  "f96fffffff00f04f8cf8cf00f04f00f0ff28f45f56ff4f22f26f40f04fc4f44f40f0ff00f04f00ff4f00ff",
  "fff8f04fc4f4ff00f04f44f84fffffffbff9df44f44f11f15fffffff00f86g14/df9dffffffff0f0fff8fc",
  "cff6ff4ff2f2fff0f04ff4f44ff8f8fffff04ff1f15ff2f3fff8f04ffcfccff0f04ff4f84fffff4ffff1ff",
  "f4f44ff5f55ffffffff0f86g14/cf8cff0f0fff0f0fffcffcffeffcff6f66ff0f04ff4f44ff9f9fff0f04f",
  "f1ff5ffffffff8f04ff4f44fffff4g11/4ffffffff4f44ff3f37ffffffff2faffffffff22f26faefaef22f",
  "26f22f2fffaf66f76ff6f22ff6f73f37fe6f66f62f2ff22f26f22ff6f22f3fffffffff6f66fffffff66fa7",
  "ffff2ff33f37f66f6ff33f37ffffffff2fa6g13/8fffcf0fff4f0g11/5fff4f6fff7fffff4fcfff5ffffff",
  "f0fff4f0fff5f0fffff0fff4fcfff4f0fff4f4fff4f0fff4f3fff5f4fff4f1fff5fffffff0fff6ffffff"]

/-- Packed bitset 2 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask2 : Nat := sunMask% [
  "g145/cdffcfffffffdg21/dfeffbefccfdcfffffdffffdfffffbfffffffffdf9ffcffdcfccffeffffbfffc",
  "fdeg11/dg10/ddfffffffcag41/7g13/7g15/7g11/7g11/7f7fff7fbg11/3g17/bg23/36g58/bg11/bg29/",
  "2ffffff7fffffeffffbg11/aeffffffffcg11/dfffffdg11/eg11/cfffffefffffdg35/dfffffcg23/dg11",
  "/eg13/7g17/dg17/7g17/5g17/dg11/5g17/7g29/dfffffffff3f77ffffffffbfffffbg10/7g12/7f77fff",
  "fffff7ffff73f77ffffffff3g34/73f7fff7f7g27/8ff6g14/9ffffffff7ff6g11/6f76ffeffeff7ffffff",
  "f66ffffffff5f7fffffeeff4f6fffdfeg11/eeffffffff7f7effbg14/7g11/7g35/7fffff7g242/afbg15/",
  "bg17/afffffefbfffffffffeg10/eafbffffffffeffbffefffffeffbfffeg34/eafbffffffffc5g16/dffd",
  "g26/dffffffffcffe7fefffffffff5fdffdffdffffffff4dg16/77g10/dg11/6ffeg153/4ff4ffffffffdf",
  "fff5ffdffffffdg11/eff4fffffcff4ffcfffffeffff7fff7g13/d4fdeffffffffeffefffffff77ff5g34/",
  "74g13/5ff5ff7fff5fffff7feffeeg34/5ffcffecfffffffeffeg11/6g11/7ffdffddfffffff5ffcffffff",
  "ffd7f7g15/3ffffffff5ff7fffffbff7ff7f7ffffff7ffdfdfff7f7fffbg10/dg12/7g19/75fffffdfd9fd",
  "dfffffffdbfdg170/7fffff7fffff7fffffefffffeg59/7g29/6g11/eg11/cdffffddfdg20/ccfddg10/df",
  "ffffffffefeg14/ccfcfffdffdffffeffefffffffffdffcg16/dffdg296/dg11/dg15/7fffff5g10/37g10",
  "/dff7fff7f7fff7g11/dg29/dffff7ffdff9dfffffff5ffdffffffffe2fbffffffffeg23/7bfbfff7g11/6",
  "feff63ffffeffafffbfffffffaffeefefffffbg21/eg16/eafbg153/dffdfffffffd9g14/dfdfffdffffff",
  "ffdfddg10/dfffbg16/dff9dfddffffffffdg10/bg15/dfddffffffffbf9ffffffffefff6g13/7g17/7fff",
  "ffeffb6fefff6fffffff6ffe6f7fff7g19/7ffag24/effffbffffffff6g30/5ffffffffdg14/6ff6fffffc",
  "g11/eg17/eg14/dffdfffffeffffffff4ffdffdffdg11/6g28/bfffffffffefffffeff6ffffbefffff6fff",
  "fffff6ff6fffff7g10/aeg32/efffffffbfffffffffefbfffffffffef76fffffffefffff7ff7ffffff7f7f",
  "ff7f6fff6ffff7ffeeff6ffef6ffeefefffeff6ffff7fffffffffeff6g10/effffffff7ff77g20/eff6g19",
  "/eg23/efffffffff7fffff7fffffffefffffefff7g13/efff7g23/7g19/efff7ffffff"]

/-- Packed bitset 3 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask3 : Nat := sunMask% [
  "g157/dg23/effbffdcfdg17/bfffffffffdfffffffdffccfffffffbfffcfdg89/7g27/7g11/7f7fff7g13/",
  "bg347/dg17/7g47/5g17/7g29/dg21/bfffffbg23/7f7g15/3f7fffffffff3g41/7g47/9g11/7g11/7f7g1",
  "7/7fffffffff5f7fffffffff5f6fffdg13/efffffffff7fffffbg329/bg17/afffffeg22/eeg16/efffffe",
  "ffbfffeg34/eag10/cg17/dffdg39/7fefffffffff5fdg14/cg18/7g22/effeg320/7g50/5g17/eg26/dff",
  "dffffffff5ffcffffffffdg18/7g11/7fffffbfffff7f7g15/7f7g27/7g19/7ffffffffd9g10/dffdg170/",
  "7fffff7g11/efffffeg101/eg11/cfffffddg22/ccg23/eg16/dcfffffdg10/eg29/dg299/dg11/dg110/9",
  "ffffffffdg47/7ffffff7g17/7g23/eg29/eg17/eg166/d9g16/dg12/dfdg15/bg19/9g23/bg15/dfdffff",
  "fffffbf9g171/5g23/6g53/dg17/4fffffdg53/efffffeg23/6g19/bg33/eg46/7ff7g14/7ffffffff7g29",
  "/7g32/7ff7g175/"]

/-- Packed bitset 4 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask4 : Nat := sunMask% [
  "g146/dffdg34/beffcfdcg16/bg21/cffeffffbfffcfdg12/dg62/7g13/7g27/7g11/7f7fff7g13/bg41/b",
  "eg58/bg11/bg29/2g17/bg12/eg38/eg11/efffffeg47/cg23/dg25/7g35/7g47/5g17/7g29/dfffffffff",
  "3f7fffffffffbfffffbg23/7f7g15/3f7fffffffff7g34/77f7fff7f7g27/8ffeg14/bg11/6g11/6f7effe",
  "ffeg10/7effffffff5f7fffffffff4f6g17/eeg14/bg313/bg15/bg17/ag29/afbg23/bfffeg37/bffffff",
  "fff5g59/7fefffffffff5ffffdffdffffffff7g17/7g23/7g156/effcg13/7fffffffffdg11/effefffffe",
  "ffcffffffffeffff7g17/deffeg19/7fffdg52/7ff7g80/6g17/dffffffff5ffdfffffffff7f7g15/3g11/",
  "7fffffbg29/bg10/dg32/7dfffffdffbg10/dffdg170/7fffff7g131/dg29/dcffdg20/eg16/dcfffffdg2",
  "0/dffdg328/dg21/dg31/7g15/dg29/dffff7fffffdffffffff5g47/7ffffff7g16/77g23/eg203/dffdff",
  "fffffd9g14/dfdfffdffffffffdfddg14/bg16/dffddfddg19/bg15/dfdg11/9g171/7ffffffffdg14/6ff",
  "efffffcg44/dg20/dffdffdg11/eg28/bfffffffffefffffeffeffffbeg14/6ffeg16/eg53/bfffffffffe",
  "ffeg13/7ff7g14/7ffffffff7ffffffeffffffffefefffeffeffff7fffffffffeffeg10/eg36/eg150/"]

/-- Packed bitset 5 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask5 : Nat := sunMask% [
  "g14/bfffffbg16/abg23/bffffafffffabg16/bbffffefffffafffffbg11/bbg10/bbg10/effbffeffeff1",
  "ff1ff1fffff7fffffdfffff2ff3ffcdfdg15/9f3fffbf3ff2fffffdffcffcdffff9ff1ff7df9g11/7fffff",
  "fff39f1fffffffff9fag20/efffffbff3fffffffff7ffffbff3fffff7g26/e7f7fffffffff7f7ffb7fffff",
  "7ffffaffbfffffffff7f7fff7g10/ag299/cff3fffdg10/11f1ffffffffdg30/9faffabfafff1f1fffffaf",
  "fc5f4ffb3f3ff65fcfffff7g26/51f9g11/7ffffffff17f3fffffbffffffffdfffff3ff3ff77f7g15/7f3f",
  "f37f3ff57fffffffbffdg11/7ffbff3ff7ff37f3fff7f7ff57f7g32/7ff6ff99fdff7dffffd7ffff2bffff",
  "67f7g17/7ff23f6ffc5f5fffffeffffffff5df5ff67feff2ff6fffffffff7f7ff35f5ffffffffdg11/efff",
  "ffafffff23fbffbbffff7g12/bfbff6g18/7fafffffeffa3fbfffffaffe7feff23fafff7faffbffbg15/7g",
  "10/23faffffffffcfffff8df8ffffffff5df5g14/2ff2ff55f5g15/bf3ff33f3ff99f9g11/cff41f0fffff",
  "fff2ff2ff37g10/33f3ffffffff01f8g11/bff8dffff8ff9fffdg19/bg21/dffffaffbff8df9ffdff9ffcf",
  "ffff8df9ffeffbffffffffbffffffdffffddfdffffffffag158/bfffdf9ff5ff3ff15f3ff7ffffff7fffff",
  "ffbg26/37f7ff15fffffffbffd5fdg14/3ff3fff7f3fffff7fffff1ffffffff17fbffffffffcffbff9df9f",
  "f89f9ff9ff9fffdg10/abfbg21/9fffffbfbffabg16/affbg14/bffbffffffffd9f9g26/8ff8ffffffff7g",
  "17/affeg23/eff7fffff3ff9g17/8g17/bffffffff9ffdffffffff1ff8ffffffffdff7ff9ffdff1ff5ff3f",
  "ffff7g11/bfffff7ff7g17/7ff7ff7ffffffffdg11/5fffff7fffff3ffffffff7ffffffff1g11/9ffdg14/",
  "affag27/bfaffeg18/bfaffaffaffeffffffffag17/ag11/bffffffffbbg28/9dfffffdffff1bffff7dfff",
  "fdfffff2bffff4dg17/9ffff3bffff0fffffdg17/6fffffag17/19g11/bg10/cfffff9fffffabfffff9fff",
  "ffdg10/abffffcdg22/afffffag11/cdfffff9ffffefffffafffffbg11/9dg10/ddg13/7fffffeg21/7fff",
  "ffff6fff5f5g17/2fffffffff5f9g15/1f4fff5f9fffffafffffffffdf7fff3f1g11/ag152/dfffff9ffdf",
  "fd9g17/7g10/dff5g15/1f3fffff7ffb5f1ffffffffdff5ffb3fffff5ffffbg12/5f7fff1f9fffffffff7g",
  "10/dfffff9dffff5fffffbbfffffdg10/bbffff5g23/3fffff39g10/ddfffff9ffff7g11/3ffffffdffff1",
  "9g10/19g10/cg11/01f9fff1f9ff7dffffdg11/c7fdg15/9fbff23fbff2ffffffffbffc5g10/6ff9ffaffb",
  "fffffffff7fffffff9ffffffffcff9ffffffffeff7ff8ffbff01f1ffffffff7dffffd7ffff2bfffffdf5g1",
  "5/1ffff67f7ffffffffdffbg11/1ff65f9ff6ff3g15/5f5fffffffff1f9g11/7ffbfffff33ffff33f7ff7g",
  "14/7ff77f7g15/bfbff33ffffb3g11/7f7ff33f3g21/7ffff33f7ffffffffbbfbg17/bfffffffff5f1g17/",
  "3fff5g19/6fff7f3g11/8fffdfffff5f5fff5f9g11/3fff5f7fff5fdfffffffff5fdg15/df8fff5f4fffff",
  "3fffdg13/6fff5f5g15/5f2fff7g19/eg27/dfffff7f7g23/3ffbffbff73fbff33f3fffffffff7ffff3bff",
  "ff77f7g15/3f3ff33ffff3bf3g20/77fbfffffbff37f3fff7ffff33f3fffffffff7fbg151/"]

/-- Packed bitset 6 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask6 : Nat := sunMask% [
  "g145/eg11/dff9g20/effbffcdfdg15/bfbg14/dffdffcdffffbffbfffdf9g11/7ffffffffbffdffffffff",
  "fbg31/7fffffffff7fffffffbfffff7g27/7g11/7f7g524/3ff7fff7f7g15/7f7ff3ff7fff7g34/37f7fff",
  "7f7g44/d9ffff7dffffd7g10/e7f7g17/7ff77fffff5f7g14/5dg10/2ff6fffffffff7f7ffbg11/dg11/eg",
  "23/7g17/eg20/eg26/6ffffffffeg32/6g11/cg35/affaffddfdg17/bffbffbfffdfdg11/cfffdf8ffffff",
  "ffafffffbg23/8ff8g74/ag17/efffffaffbfffffbffffffffbg23/ag479/bg38/dg17/eg26/9ffdffffff",
  "ff1ffcffffffffdg11/dffdg62/dg23/bg17/9g11/9ffdg170/7fffff7g11/afffffeg23/bg35/bg41/eg1",
  "1/eg29/cdg40/cdfffffdg10/eg29/dg299/dg11/dbg31/7g15/bf3fffff7g20/bbg10/bg14/7fffbf9g56",
  "/bbg28/bffffffbg17/bg28/bbg11/bg22/ebfbfff9fffffdffffdg11/dg18/bfbffaffbg11/bffddg13/9",
  "ffag20/bffffffffcffbg20/d9f9fffffffffdffffdg12/dfdg15/bg16/dffbg11/9fffffbg21/dfdfffff",
  "ffffbf9g171/5f1g17/bfff7g19/efffffbg11/bfffffffff7fdfffdg19/7fffdfdg11/dg21/dfffffffbf",
  "ffdg13/efffdf5g15/7f3fff7g47/dg41/bfbff77f3fffffffff7ffff3ffffff7f7g15/3f3ff37fffffff3",
  "g32/37f3fffffffffbfbg163/"]

/-- Packed bitset 7 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask7 : Nat := sunMask% [
  "g151/eg23/dg11/cdg17/dg22/cdg11/dg13/7g11/7fffffffffdg31/7g23/7g29/7g11/7g29/7g14/eg32",
  "9/dg30/dg34/edg34/ddg13/7ffffffff5ff7g29/7g26/5g11/dg11/7fffff7fffff7ff7fffff7ff5ff7g3",
  "2/7ff7ffdffdffffffffdg11/eff7g26/ddfdg14/5df5ff6fffff6ff6g11/7fffdg10/dg17/eg35/eg41/e",
  "ffeg44/7ffeg14/eg35/ddg28/ddfdg11/cff4ffcffffffff6ffeff7g11/7g11/4dfcg14/eg54/dg11/dfd",
  "fffffdffcfffffddffffeg18/dfffffdfdffffffffeg167/5ff7g56/ddg10/ddfdg29/7fffff5g239/dg17",
  "/cg26/dffdffffffff5ffcg20/dffdg104/dg11/dffdg14/eg150/dffff7ffffffdg17/dg17/dg10/7g47/",
  "7g48/dg16/ddg40/cffffffdg28/dg11/ddg53/dg29/dg23/dg17/dg184/ddg28/dff5g51/dg17/df7g51/",
  "dg16/dg30/dg10/ddg22/7ffffffdffff5dg11/dg22/dg12/dffffdg11/cg18/dg22/ddg10/eg35/cg23/5",
  "df5fffffffffdffffdg12/df5g15/dg16/dg17/7dffff7ff7g15/df5g65/7g41/7g32/7ff7g41/7g63/dff",
  "fffdf5fffdg19/7fffdfdfffffffffdfdg21/dg29/dg71/dg31/7ffffffff7fffff7ff7g50/7g35/7g178/"]

/-- Packed bitset 8 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask8 : Nat := sunMask% [
  "g148/bffffffffdffbg14/dfffffaff3ffcg20/3ffffffffbfffffdfffffefffff9ffbg17/7g53/7g17/bf",
  "ffff7g41/7g29/7g332/9g11/dg59/bg41/dg14/7g32/3ff7ff7ff7g17/7ffffffff7g32/7ff3ff7fffff7",
  "g44/9ffdffffffffdfffff3fffff6ff7g17/7ffffffffdffdg14/5ff7ffffffff6ff6g11/7g14/dg191/af",
  "f2ff5ff5g17/3ffffffff9ff9g14/cff8ffffffff6ff6ff3g23/0ff8g11/bg35/bg32/9ff9fffffdffefff",
  "ff9ff9g14/bg23/ag170/bff3ff3g110/3g14/bg11/9ff9ff9g14/eg35/bg17/ag17/bffbg50/7g17/affe",
  "g35/dg17/eg38/1ffdg11/7ffffffffdffdffbg17/bffffffff7g17/7g14/dg32/7g20/9ffdg170/7g17/2",
  "fffff6g137/eg47/eg17/eg29/dg311/dg29/dff5g71/7g62/bfffffdg29/bg83/dff9g14/dg11/dg20/bf",
  "fffffff3g59/dffbg20/dff9g14/dg14/dg32/dg14/9g41/bg173/1g17/bg53/5g23/7g17/dg23/dg23/ef",
  "ffff7g17/6g83/3g14/3ff3g23/7g17/3ffffffff3ff3g32/3ff3g23/bg151/"]

/-- Packed bitset 9 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask9 : Nat := sunMask% [
  "g145/efffffefffff5ff7ff7fffff7g11/efffffcdg40/cdg11/dg13/7g77/7g41/7g14/eg14/7g14/eg29",
  "9/cg29/dg44/dffffffffeff7g44/ddg22/7ff7g14/dfffff7ff7fffff7g17/7g38/7fffff7ff7fffff7ff",
  "7ff7g32/7ff7ffddg10/dg11/eff7g17/7fffffffffdfdg14/5dfffffffeff6ff6g11/7g14/dg35/7g17/e",
  "g56/eg32/6g11/cg35/effeffddg29/dfdg11/cfffdg10/effeg27/dg94/efffffeg41/eg167/5ff7fffff",
  "fff7g48/dg28/7ff7fffff7fffff7fffff5g200/effeg35/dg44/dffdffffffff5g11/dg11/dffdg74/dg2",
  "9/dg11/dg173/7fffff7g11/efffffeg59/eg17/7g23/cfffffdg12/dg22/ddg40/cffffffdg40/ddg83/d",
  "g214/dfffffdfffffdg29/dff5g29/5ffffffffdff5g29/7fffffdg26/dfffffdg12/dg47/dg10/ddg29/d",
  "ffffddg10/ddg35/dffffdg11/dffdg38/cg14/dffeg41/efffffefffff7df5g14/dg12/df5g32/dg18/df",
  "dg21/df5g38/7g20/7fffff7g74/7ff7g63/dg19/7g17/dfffffffffdfffffdg13/7fffdf7fffdfdffffff",
  "fffdg23/dg29/dg71/dg40/7fffff7g17/7g38/7g32/7g11/7ff7g163/"]

/-- Packed bitset 10 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask10 : Nat := sunMask% [
  "g146/9g13/9fffffffff9g13/bfffcfdg17/bg15/cfdfffcfffffffbfffcf9g65/7fffffffff7fffffbfff",
  "ffff7fffff7g21/7g11/7f7fff3f7g21/7f7g27/bfafffffffffbfafffff7g15/bf3fffffffff7g11/bfbf",
  "ffff7fff3fbg15/bg13/6fff7fffff7g19/efffffffffcg23/dfffffeg11/cfffffeg29/cg11/cfffffcg4",
  "9/4g14/9ffdffffffffdfffffeff6g20/affeffaff6ffffffffcffeffdff4ffeff6fffffcfffff7g26/dff",
  "dfffffffff3f7fffffffffbfbfffffbfffbg10/3bf3ff77f7fff7f7fffffffff3f3ff33f3ff33fffffbfbg",
  "17/bfffff7ff37f3ff77f7g27/9f8g14/ddf9ff7dffffd7ffff7bffff67f3fff7f7g11/7ff67fcffd5f5ff",
  "f9f9ffc5f4ff4df6fffdf9ff6ff6ffffffff77f7g14/5ffdg153/9f8fffffffffdfeff15f3g14/affaff55",
  "f9fff5f6ffffffff3bf3ffffffff99f9ffffffffd5ffff41f0ffffffff2fffff37f9g20/4ffcg11/bg15/d",
  "g10/dffffffefbfffffffffcg16/aefbff9ffbffcefbffceffff8cfbfffcfbffffffffbfffffddg16/cg12",
  "/5fcg14/dffdg14/7g11/d5g10/e7fefffffcff55fdffdffdffffffff4ffcg14/77fdg20/6ffeg153/9f9g",
  "14/5df9g14/effffffcfffffcfdffffffffeaffff7ff9ffbffbffffffffccfdff2g11/2fffff3ffbg35/6g",
  "14/1ff5g14/bffffffff7g14/2ff7fffff7fffff5g14/6ffcg11/6fffffdff7g17/5ffcfffffffff7f5fff",
  "fffffdffdffb7f7fffffffff7ffffbbfffff7f7fffff7ffffffffb7f7fffbfdffffffffddfdg29/5g20/df",
  "fdg170/5fffff3fffffdfffff2fffff4g17/afffffbg11/cg66/6g10/cfffffdg23/ccg16/66ffff76ffff",
  "77g10/c4fffff5g10/efffff7ffffff5g16/5g300/dg10/d9g10/bg38/7ff7ff5g20/bbg10/3fffffbff9f",
  "ffdf7g14/5g35/beg10/7fffffe7g16/66ffffafffff37fffffeffffe6g28/7g42/bfbfff5f1ff3dffffdf",
  "ffff7fffff57ffffddfdffffffffbbfbffbff1ff3ff7fffbfbffd5fdg11/9ff3ff7g26/dg12/dfdfffffff",
  "fd9f9ffffffffbdffffdfffffbbfbfffdfdg15/bfffffffdffffffffdbf9ffddfffffff9g41/dg171/5fff",
  "ffefffff6g11/6fffffcfeg11/efff7f3g11/afffcfefffef6fffcfbg17/7g17/eg23/8fffdf9fffcfffff",
  "efffffefffffff3fff7f7fffffffff6f6fff3g11/ag35/5g29/6f6ffffffffeffeff77f7fffefffff6ffff",
  "6efffff7f7fff7f6ffffffff66f6ff66ffff77f7g21/efeffffffff77f7fff7f7g17/eg20/efffff3g17/7",
  "g23/2fffff3fffffbg11/efffff3g11/eg29/eg10/"]

/-- Packed bitset 11 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask11 : Nat := sunMask% [
  "g146/dg37/bfffcfdg39/cfffffffbfffeg77/7g13/7g27/7g11/7f7g131/bg29/6g69/eg11/cfffffeg41",
  "/cfffffeg191/3f7fffffffffbg22/7ff7ff77f7g20/7ffffff7g34/77f7fff7f7g27/bg22/7fffffd7fff",
  "ffbffff67f7fff7g34/c5feffcffeffffffff6ffeg26/5g302/bg33/efbg26/eeg10/effbffefffffeefbf",
  "ffeg34/eg12/5fdg32/7g36/5fdffdg11/cg17/7g23/6ffeg153/dfdg14/7g24/cfffffcg16/7g17/dcfdg",
  "20/7g53/7ff7g83/6ffffffff7g17/5ffcfffffffff7f5g15/7g11/7fffffbg29/bg10/dg32/7g20/dffdg",
  "176/7fffffdfffff6fffff4g113/cg54/eg16/dcfffffdg10/eg12/dg317/dg10/d9g52/7g35/7ffffffff",
  "bfffdf7g14/5g47/7g29/eg17/eg29/7g185/d9g16/dffffffbfffffdfdg32/dff9ffddfffffff9g41/dg1",
  "71/7g11/6g11/6g41/cfffffefffffeg77/efffffefffffff3fff7g65/7g29/ef7g32/6eg29/efffffff7g",
  "80/efffff7g17/7g29/7g17/eg47/eg10/"]

/-- Packed bitset 12 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask12 : Nat := sunMask% [
  "g160/bg23/bg23/bg101/7g23/7g41/7g71/efffff7g17/3g23/bfffff7g236/bg41/afffffag23/eg56/7",
  "g11/bfffffbg14/3ff3ff7ff7g17/3ff7ff7ff7ffffffffbg23/7ff3ff3fffff7g47/bff7fffffdg11/6ff",
  "7g17/7ff6ffeg11/bffeff4ff4ff6ffffffff6ff6ffffffff7ff7g14/5g173/3ff3g14/affaff5ffdg14/3",
  "ff3ffffffffdff9g14/cff8ffffffff2fffff3g23/4ffcg11/bg26/dffffffffbg26/bfffff9ffbffdffbf",
  "fefffff8ffbg14/bfffffdg17/cg14/dg32/7g23/effeffffffff5ffdffdg11/4ffcg14/7g23/6ffeg155/",
  "9g14/7ffbg14/eg29/7fffffbffbg32/3ffbg35/7g14/7ff7g23/7g14/aff7g11/dg38/7g17/5ffdg11/5f",
  "fffffffdffdffbff7g14/bffffffff7g14/bff7g14/dg32/7g20/dffdg170/7g11/dfffff2fffff4g17/af",
  "ffffbg89/eg47/eg23/eg17/eg29/dg311/dg50/7ff7ff7g20/bg11/3g14/7g14/7g35/bg11/7g23/6ffff",
  "fefffffbg11/eg29/7g185/dff9ffffffffbfffffdfffffbffffffffdg32/dffbg11/9g41/dg215/efffff",
  "7g11/ag11/7g23/7g41/dg29/7g260/7g17/7g23/6fffff7g65/eg10/"]

/-- Packed bitset 13 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask13 : Nat := sunMask% [
  "g184/bfffffdg35/dg149/7g161/6g248/ag11/eg11/eg266/eg17/eg17/eg218/affaff7ffdg26/dff9g2",
  "6/2fffffbff9g20/cffcg11/bg26/dffffffffbg26/eg11/dffbffefffff8ffbg38/cg14/dg32/7g35/5ff",
  "dffdg11/cffcg17/dg20/6ffeg155/9g65/dffbffbg71/7g101/6fffffdff7g17/5ffcg11/5ffffffffdg5",
  "6/dffffffffdffdg29/5g20/dffdg182/dfffff2fffff4g23/bg89/eg71/eg17/eg29/dg311/dg56/dg20/",
  "bg11/3g14/7g14/7g35/bg11/7g29/efffffbg11/eg29/7g185/dg11/bfffffdfffffbffffffffdg23/dff",
  "ffffffdffbg11/9g41/dg233/afffffeg29/7g326/eg23/7g47/eg17/eg29/eg10/"]

/-- Packed bitset 14 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask14 : Nat := sunMask% [
  "g160/9g23/bfffcfdg17/bg17/dfffcfffffffbfffcf9g65/7fffffffff7g13/7g27/7g11/7f7fff7g487/",
  "7fffffffffbg23/bf7fff7f7g15/3f7ff7ffffff3g34/77f7fff7f7g44/ddffff7dffffd7g10/e7f7g17/7",
  "fffffffff5f7ffffffffe5f6ff5dg10/6ffefffffffff7f7g14/5g191/effaffddfdg17/bfffffffffdf9g",
  "14/cdf8g38/effcg11/bg33/eg28/eefbg11/bffeeffffeefbfffefbg32/eg29/dffdg14/7g24/7fefffff",
  "ffff5fdffdg11/4g17/7g23/6ffeg170/5ffdg39/effff7g41/7g38/7g14/5ff5g23/7g29/5g17/eg11/6g",
  "26/5ffcg11/7g11/dfff7g11/7fffffbfffff7f7g15/7f7g14/dg32/7g20/dffdg170/7fffff7fffffdfff",
  "ffefffffcg113/efffffdg23/ccg23/eg16/ecfffffdg10/eg12/dg16/dg311/dg50/7g53/7g14/dg36/eg",
  "10/7g29/eg17/eeg214/d9f9fffffffffdffffdg12/dfdg15/bg16/dff9g11/9g41/dg171/5fffffeg17/6",
  "g19/efffffbg11/afffffffffefffffdfbg17/7g17/eg29/9fffcfffffefffffefffffff7g15/6g53/dg31",
  "/7ffffffffefffff77f7fffffffff7ffff7ffffff7f7g15/6f6fffefffff7f7g23/eg56/efffff7g17/7g2",
  "9/7g17/eg47/eg10/"]

/-- Packed bitset 15 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask15 : Nat := sunMask% [
  "g144/9b111b6ef77e88989a99d99bcefcde0c55fb0a501a4c5c5e7a323affffff1d111b08985a3f733fccd",
  "a9f8898fa18109e8810ff3b33ff0f105ag12/0f1ffac89f9affffff3b93393b135d2812083b733b2a32af2",
  "85ff938320f6f5e4c389208ffffff2ff2892812483d531fec920f28120afb33ff6812f8ffffff2f52f87d1",
  "319ffffff2a1ef8e8ff88g12/0f1f080f10281fd1390ff0889fdcff1f1119ffffff3f32faffffff0f38880",
  "f104f5f555fff911faf32aa0f10fc0f10fa3f32feffffff0f100cffffff0f18f84f5fccffffff9f9b99af9",
  "b898ffa899ffb9b8f9aa98fdef98f9e9bcfdeed9f9aa9ffffffcf9affffffffbfbbbfdf9a8fff9f898f9ac",
  "d8f9af9bfbbff8ffa8f8f9a8dffffff8f9af9cf9f89ffffff9bf9f98b99f8aabafad9d9f9ca98f8ccdcfd8",
  "998f8ccfcfcba98f8ffffffcc98f88898f8ddddfffc9cff8898f88898fcc89cf8babaffffffff8c9af8fff",
  "fff8f99f8c99ff8ffffff1b5139ffffff355139bffbbb9ad8a80a54f941d038445c6c945128ffffff2f722",
  "a02506c15553feff22f0450a8ffffff1850f9327a6e00542844546fffffff0b58g14/7f1119ffffff6f142",
  "af9df99f210886855f9711199645c4d76322affffff6f100864504af5159fe6900f601008e0100cffffff7",
  "27a6e6c9008771119ffffffea98f8603f88ffffff13119d1211f8111999f5d1d95654cc5a54f9105088765",
  "cfc5454ccffffff1410881010c83733bfd4908f101c8890109e18f0fc3b3bfff41488141888ffffff5a19f",
  "9727fabffffffdb99994291084f1028f15119ca9fa85bd5f9401008555f5d50910affffff449009401048f",
  "5111fc4f8ff4010f840f00c5810fc72326f401008ec9988ffffff6e5cfe401f8fffffffff999faa99b9fff",
  "fffb9d9dbbf9999a8dcf9a8989bffdcfdb89899ffffffbddfd9bbb9d9bd9f9ffcf89fa898f9a9989da898g",
  "10/9899ac9fdbfffffffb9df9e8bff9ffffff5f555d465d4f44544c55755dffffff4e54fd55d55dfffffff",
  "45c4cffffff44564c44d44d55555fc4d45f447f4c44d44fffffff7676ee55555d445fcfffffff4e5cfc445",
  "fccffffff3311f9f311f920ff0f315f1faa98882854f92010f8645d4c301008ffffff249f0820104c3511f",
  "fe4902fa0100a2f322eg18/26f22affffff2a18f8601ff8ffffff13931fffffff009f0f11f39fffffff0ff",
  "7ff02930fffffff10930fffffff0c93ff20935ffd9b9fc4b3ffffffff22b32ffffffff2bf6f33b33f16938",
  "fffffff8a9bff51bf9fffffff77557d22350c64544cb1711d2a33ae2a54fd22181c747f4e32f22effffff2",
  "4540c20505cff999g13/20108d2e10fc323a6e2f100c24102fffffff3b19fd623fbeffffff53111f461309",
  "00f00933773b12108f0a54fb00500b555c4d1010f9ffffff0410090013491f11ffccd88f22332fffffff08",
  "10f932326f08f04dg12/2a3ffb401f89g12/a23b2a76766e33737ba232aa6afffb2f322a667e6ef2322aff",
  "ffff26322a22f26a37333ff7b33f3fbf3b32322e2f36fab232fe2632aa26322affffff7f7efe623faaffff",
  "ff13311f021108001008115919ffffff8cfcf910900844fc4c501008ffffff8c988822326a15311fffffff",
  "2232ff00f20d88f8ffbabaeeaf10f8259008ffffff0a59f8441f88ffffff73515942530842500851f199cf",
  "df8a5f74f942540c44dc4c505008ffffff645008405f485555fff6f22f507008c4500c4855f8f27f6e4050",
  "084c5008ffffffca58f8405f88g150/1ff1391f111dff11199f51191f11991f55f93f19195f5f5dff1119f",
  "fffff1f11199ff1591f111fffd11f1f11191f331d9f99ff3f33ff5f555dg12/1ff9f9g12/33115f02f14f0",
  "0500f55555f02528f0a54ff41108f445c4f323fffffffff06100f64d44f17119fc49fffffffff10100f081",
  "0ff32336fffffff4c100fffffff0a18ff623fffffffff1395b90291a8ffffff99d9b90290af08dff90090a",
  "f5dfdfdf2f2acffffff2c92f80090e81591bfc494aff090a98090bc1890f8babaee22b2aa04d0a8ffffff0",
  "a9ff84f9fa8ffffff1319fdffffff111f191151f9131f99195ff9111119557d5f999999ffffff17113911f",
  "15b1f111ff7f3bf911f1911111d1df3f93b337ff1f119351519ffffff1f19f9711f99ffffff131119b3373",
  "b11f11f55755f1311993955fd111519d5dd5d159119ffffff1511991151591f111ffddfbfffffff1f111d1",
  "d11f933337ffff31b9ff119ffffff1f1ff9711f99ffffff77777f3333fb3333fb33f33f3333bbffffff777",
  "77f7f7f7ff333bbffffffbfbbbb33b37bffffffffb33f33333b33333fbb33fbf3337f3bf33b77333bfffff",
  "f3bfbfbfbbfbbffffff371f1906331a4454fc1551190611985c54fd041f1c445c5c1411b8ffffffac98df0",
  "4105815115ff4903f8c989884141d0d10fb36327ffffffffcf019ffffff4e58f8551f99g12/03590801d18",
  "f99d9b912d9880855fb005f0844dd6c10511cffffff44574c1f51593f733fc6df0fc8d9888051fc1951f93",
  "273ee0fd108445109ffffffafd9f8407f88ffffffbb999902310840100a1151190f188a4c5ffd0010f8f45",
  "e4c101028ffffff24100c2232faf5111fd5911f0410890f10fc4c54fdbfbfee00140815911dffffff2a18f",
  "8401f8cffffff13f11f2abb2affffff3159590210886a76fb44544d445d4c105018ffffff04140f55555d1",
  "511ffc4980f001f0a00101c8811f836326e001048051009fffffffa18f8cc9f88ffffff"]

/-- Packed bitset 16 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask16 : Nat := sunMask% [
  "g144/1b111b6e777e88989a99d99bcedcde0854fb08101a4c5c5e3a323affffff1d111b08105a3f333fcc9",
  "89f8898fa08101e0810ff3b337f0f101ag12/0a1ffac89f9affffff3b13193b13192812083b733b2a32af2",
  "85ff928120f6c5e4c381208ffffff2cf2082812483d131fec920f2812083b33ff2812f8ffffff2f12f83d1",
  "319ffffff2a1af868ff88g12/0f1f080f10081f51190ff0888fdcff1f1119ffffff3f32faffffff0f10080",
  "f104f5f555fdf911f2f322a0f10fc0f10f83f32feffffff0f1008ffffff0f18f84f5fccffffff9f9b998f9",
  "b898f9a899fdb998f9a898fdef98f9a89cfdecd9f9a89ffffff8f9affffffffbfbbbfcf9a8fff9f898f9a8",
  "d8f9af9bfbaef8ffa8f8f9a89ffffff8f9af9cf9f89ffffff9b99f98a99f8aabafa99d9f98a98f8ccdcfd8",
  "898f8ccdcfc9898f8ffffff8c98f88898f8ddddffcc98ff8898f88898fc8898f8babafeffffff8c98f8fff",
  "fff8a98f8c89ff8ffffff135139ffffff115139bbfbbb8ad8a80854f9005028445c6c105028ffffff26722",
  "a00506815513fe6f22f005028ffffff0850f832726e00502844546fffffff0a58g14/731119ffffff6f100",
  "8f9df996210886854f9711119645c4c72322affffff6f100860104875111fe4900f60100860100cffffff7",
  "2326e601008751119ffffffea98f8601f88ffffff1311991211f8111199f151995654cc1854f9101088545",
  "ccc5454ccffffff1410881010c83733bfd4908f10108810108c18f0f83333fff01088141088ffffff1a18f",
  "8723faaffffffdb99994211084f1008515119ca9f885955f9401008555d5d501008ffffff4410084010485",
  "5111fc4f0ff4010f840f00c4810f872326e401008cc9888ffffff4e5cfc401f8fffffffbb999faa9999fff",
  "fffb9d999bb9999a8dcf9a89899ecdcddb89899ffffffbd9f99b999d9bd999fecf89fa898f9a8989da898f",
  "fffffffaf9899ac9f99ffffffbb99f9e89ff9ffffff57555d46554f44544c55555dffffff4c54fd55555df",
  "fffff54544cffffff44544c44544c55555fc4d44f445f4c44544fffffff76766e55555d445f4fffffff4e5",
  "cfc445fccffffff3311f93311f920ff0f315f1faa98882854f92010f8645c4c301008ffffff241f0820104",
  "83511ffe4900f2010082f322eg18/26f22affffff2a18f8601ff8ffffff13931fffffff009f0f11d31ffff",
  "fff0fd7ff00930fffffff10930fffffff0493ff00934f9d9b9fc493ffffffff22b32fffffff32bf6f33b33",
  "f04930fffffff0a9bff519f9fffffff77555d22110c64544c31511d2232ae2854fd20100c645f4c32f22ef",
  "fffff24100c20104cbd999g13/20100c2810fc32326e2f100c24100fffffff3b19fd623faeffffff13111f",
  "02110900f00933733b02108f0854f9001009445c4d1010f9ffffff0410090010491511ffcc988f22322bff",
  "ffff0810f932326f00f009g12/2a3ffb401f89g12/22332a66766e33733b2232aa2a7ffb2f322a667e6e32",
  "322affffff26322a22f26a37333ff7b33f333f3b22322e2a32fa3232fe22322a26322affffff6e7efe623f",
  "aaffffff13111f021108001008115119ffffff88dcf9001008445c4c101008ffffff8c988822326a15111f",
  "ffffff2232ff00f00c88f8ffbabaee0f10f8041008ffffff0a18f8401f88ffffff53511942510840500851",
  "5119cadf884f54f9405008445c4c505008ffffff445008405f485551ffe6f22f40500840500c4850f8727f",
  "6e405008445008ffffff4a58f8405f88g150/1ff1191f1119ff11191f51191f11991f55f91f11195f5d5df",
  "f1119ffffff1f11191ff1591f111fdf911f1f11191f111d9f99ff3f337f5f555dg12/1ff9f9g12/13111f0",
  "2f10f00100f55555f02108f0854ff00100f445c4f323fffffffff04100f44544f15111fc49fffffffff001",
  "00f0810ff32326fffffff04100fffffff0a18ff623fffffffff1391b90291a8ffffff99d9b90290af08dff",
  "90090af55ddfdf0f0a8ffffff0490f80090e81591bfc490aff090a80090ac0890f8babaee22b2aa0490a8f",
  "fffff0a9ff84f9fa8ffffff1311f9ffffff111f191151f9131f99195ff9111119555d5d999999ffffff151",
  "11911f15915111ff7b33f111f1911111d19f1f933337ff1f119151119ffffff1b19f9511f99ffffff13111",
  "933333b11f11f55555d1311991955f9111119555d5d111119ffffff15111911115915111fdd9f9fffffff1",
  "f111d1911f933337ffff11915f119ffffff1b1ff9511f99ffffff77777f3333fb3333fb33733b3333bbfff",
  "fff77777f777f7f33333bffffffbfbbbb33337bfffffff7b33f33333b33333f3b33fb33337f33f33b37333",
  "bffffff3bfbfbfbbfbbffffff171f190611184454fc1551190610984c54fd041f18445c5c141018ffffff8",
  "c989f04105815111fc4901f8c989804101c0c10f836327efffffff4f018ffffff0e18f8551f99g12/02510",
  "800510f99d9990251880855f9005f08445d4c105108ffffff44554c1f515937733fc4df0f88d9880051fc1",
  "951f932736e0f5108045108ffffff8ad9f8405f88ffffff9b99990211080010081151190f10884c5ffd001",
  "0f8f45c4c101008ffffff0410082232faf5111fd5911f0010080f10fc4c54fcbabfee001008151119fffff",
  "f0a18f8401f88ffffff13f11f22332affffff1151190210882a76fb44544c445c4c101008ffffff04100f5",
  "5555d1511ffc4900f001f0800100c0810f832326e001008041008fffffffa18f8c89f88ffffff"]

/-- Packed bitset 17 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask17 : Nat := sunMask% [
  "g144/1b111b6e777e88989a99d99bcefcde0c55fb0a501a4c5c5e7a323affffff1d111b08105a3f733fccd",
  "a9f8898fa18109e0810ff3b33ff0f105ag12/0f1ffac89f9affffff3b13393b135d2812083b733b2a32af2",
  "85ff938320f6f5e4c381208ffffff2ff2892812483d531fec920f28120afb33ff6812f8ffffff2f52f87d1",
  "319ffffff2a1ef8e8ff88g12/0f1f080f10281f51390ff0889fdcff1f1119ffffff3f32faffffff0f30880",
  "f104f5f555fff911f2f32aa0f10fc0f10fa3f32feffffff0f100cffffff0f18f84f5fccffffff9f9b99af9",
  "b898ffa899ffb9b8f9aa98fdef98f9e9bcfdeed9f9aa9ffffffcf9affffffffbfbbbfdf9a8fff9f898f9ac",
  "d8f9af9bfbbff8ffa8f8f9a8dffffff8f9af9cf9f89ffffff9bf9f98b99f8aabafad9d9f9ca98f8ccdcfd8",
  "998f8ccfcfcba98f8ffffffcc98f88898f8ddddfffc9cff8898f88898fcc89cf8babaffffffff8c9af8fff",
  "fff8f99f8c99ff8ffffff135139ffffff355139bffbbb9ad8a80a54f9415038445c6c145128ffffff2f722",
  "a02506c15553feff22f0450a8ffffff1850f932726e00542844546fffffff0b58g14/7f1119ffffff6f142",
  "af9df99f210886855f9711199645c4d76322affffff6f100864504af5159fe6900f60100860100cffffff7",
  "2726e641008771119ffffffea98f8603f88ffffff13119d1211f8111199f551d95654cc5a54f9105088765",
  "cfc5454ccffffff1410881010c83733bfd4908f10148810109e18f0fc3333fff41488141088ffffff5a19f",
  "9727fabffffffdb99994211084f1028f15119ca9fa85b55f9401008555f5d50110affffff441009401048f",
  "5111fc4f0ff4010f840f00c5810fc72326f401008ec9988ffffff6e5cfe401f8fffffffff999faa99b9fff",
  "fffb9d9dbbf9999a8dcf9a8989bffdcfdb89899ffffffbddfd9bbb9d9bd9f9ffcf89fa898f9a9989da898g",
  "10/9899ac9fdbfffffffb9df9e8bff9ffffff5f555d46554f44544c55755dffffff4e54fd55555dfffffff",
  "4544cffffff44564c44544d55555fc4d45f447f4c44544fffffff7676ee55555d445fcfffffff4e5cfc445",
  "fccffffff3311f9f311f920ff0f315f1faa98882854f92010f8645d4c301008ffffff241f0820104c3511f",
  "fe4902f20100a2f322eg18/26f22affffff2a18f8601ff8ffffff13931fffffff009f0f11f31fffffff0ff",
  "7ff02930fffffff10930fffffff0493ff20935ffd9b9fc4b3ffffffff22b32ffffffff2bf6f33b33f16938",
  "fffffff0a9bff51bf9fffffff77557d22350c64544c31711d2233ae2a54fd22101c747f4e32f22effffff2",
  "4540c20505cff999g13/20108d2e10fc32326e2f100c24102fffffff3b19fd623fbeffffff53111f461309",
  "00f00933773b12108f0a54fb00500b555c4d1010f9ffffff0410090013491f11ffccd88f22332fffffff08",
  "10f932326f00f04dg12/2a3ffb401f89g12/22332a76766e33737b2232aa6afffb2f322a667e6ef2322aff",
  "ffff26322a22f26a37333ff7b33f3f3f3b32322e2f36fa3232fe2632aa26322affffff7f7efe623faaffff",
  "ff13311f021108001008115119ffffff8cfcf910100844fc4c501008ffffff8c988822326a15311fffffff",
  "2232ff00f20d88f8ffbabaee2f10f8251008ffffff0a59f8441f88ffffff73515942530842500851f199cf",
  "df8a5f74f942540c445c4c505008ffffff645008405f485555fff6f22f50700844500c4855f8f27f6e4050",
  "08445008ffffff4a58f8405f88g150/1ff1391f111dff11191f51191f11991f55f93f11195f5f5dff1119f",
  "fffff1f11191ff1591f111fffd11f1f11191f331d9f99ff3f33ff5f555dg12/1ff9f9g12/33115f02f14f0",
  "0500f55555f02528f0a54ff41108f445c4f323fffffffff06100f64544f17119fc49fffffffff10100f081",
  "0ff32336fffffff44100fffffff0a18ff623fffffffff1395b90291a8ffffff99d9b90290af08dff90090a",
  "f55fdfdf2f2acffffff2492f80090e81591bfc494aff090a90090bc1890f8babaee22b2aa04d0a8ffffff0",
  "a9ff84f9fa8ffffff1311fdffffff111f191151f9131f99195ff9111119557d5f999999ffffff17113911f",
  "15b1f111ff7f3bf111f1911111d1df3f933337ff1f119351519ffffff1f19f9711f99ffffff13111933373",
  "b11f11f55755f1311993955fd111519555d5d151119ffffff1511991151591f111ffddfbfffffff1f111d1",
  "d11f933337ffff31b1ff119ffffff1f1ff9711f99ffffff77777f3333fb3333fb33733f3333bbffffff777",
  "77f777f7ff333bbffffffbfbbbb33337bffffffffb33f33333b33333f3b33fbf3337f33f33b77333bfffff",
  "f3bfbfbfbbfbbffffff371f1906331a4454fc1551190611985c54fd041f1c445c5c1411b8ffffffac98df0",
  "4105815115ff4903f8c989804141d0d10fb36327ffffffff4f019ffffff4e58f8551f99g12/03510801510",
  "f99d9b91251880855fb005f08445d6c10511cffffff44574c1f51593f733fc6df0fc8d9880051fc1951f93",
  "273ee0f5108445109ffffffafd9f8407f88ffffffbb999902310840100a1151190f108a4c5ffd0010f8f45",
  "e4c101028ffffff24100c2232faf5111fd5911f0410890f10fc4c54fdbfbfee00140815111dffffff2a18f",
  "8401f8cffffff13f11f22332affffff3151590210886a76fb44544d445d4c105018ffffff04140f55555d1",
  "511ffc4900f001f0a00101c0811f836326e001048051009fffffffa18f8cc9f88ffffff"]

/-- Packed bitset 18 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask18 : Nat := sunMask% [
  "g148/3bfffffefffbfbfffffffffdfefff7ffffff3efffffeg27/73fffffbffffffefffffffff3g11/17bg",
  "57/7g17/eg29/73g10/67g10/7g54/e8fffbf8fffffffff0f8fffeffffff3bg28/effff5dg22/6fffffffe",
  "fffffffff97dfffffffffcg41/eg17/eg35/eg17/eg53/bg17/9fffdfcg33/ag11/cfdfffffefffafffffe",
  "fefffffag11/bg11/9g175/efffffffffcfcfdfdfff3ffbbf6feg21/effcefffffffff89ffffeccfdffbff",
  "ffffffafaeefdfffff7f939fffffffafcf8g161/bffffd9fffffcg15/5fdfaff2af5ffddg25/dfd9g10/7g",
  "15/2f66ff3f59ffffdf9fffffffffcg18/9ffffff9g15/bfbfdfcfdfaffbg32/dff9ffdfd9ffffefdf9ff9",
  "ffafag11/999fdg11/bfdf9g16/ddfffdcffcfffcg15/4fdf7g32/cdf5fddffcfdfffffffffcffcfffffff",
  "f7fefeffffddfdg13/cg19/bfffbfbfeg19/6fffffffff6fffeg19/affeefffffffefefffff6efffffeg22",
  "/3fbfffffffafafag16/9g35/eg26/bffdffdff9ffefbg21/6ffeff3f3bffff7bffffffffafbg18/7ffffd",
  "cg16/bfffff6fff3ff3fffffdg28/d9g28/a6ffff99ff7f3bffffffffbg20/5fffffd9fdfbg17/5g36/ddf",
  "ffffffdf9dg16/3fbfffffffdfd5dg17/bg167/9fcfff8g13/dfffdf2fffaf4fffcg19/bfffbg25/ag15/9",
  "fdfff9fffffffafff8g23/dg21/4fdg35/df5f5g11/6g21/5f5fdfffdfdfffffffffcfdg309/ddffdfbg17",
  "/5fff3ffbff5fdg24/dff7f5fffdg11/9g11/3f37ffffffffdf17ffffffffbg43/2fffffffff7g29/efffa",
  "f7f7fffffefffffefffffffffef6fffffbfffffffff7g11/afffbg17/dfffffffdfff9g13/dfffdf3fffbf",
  "5fdg21/bfffbfff55fffffbfffff5g10/3fbfbff7ffff119f5ff7g38/dg13/3f9fdf7fdf3ff3fffffddg22",
  "/ddfffffffdffbg11/9ffffffbf7f37ffff33bg178/3bfffffeg15/9f8fdfdfdfffffffcfcfcg19/efffef",
  "ff7fffeffbffffffdfcfffffff2fbfffbfffffffffdf139fffffffefcfcg21/bfffffbg11/bfcg10/6afff",
  "ffcg23/9g16/ecg15/bfefff31ffff3b9fffffffffbfag165/beeg25/7fffff6fffeg25/7f7fffefaeffff",
  "feefafffffff3fff6f2eefffffff7f7fffffffffbfffeg12/"]

/-- Packed bitset 19 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask19 : Nat := sunMask% [
  "g171/dg12/bg35/bg34/dg77/eg30/3g11/7g82/cg12/3g35/dg40/dg11/cg41/eg17/eg35/eg95/cg45/e",
  "fffffffefffeg37/dg185/cg42/eg10/e9ffffeeg17/eg22/cg195/efffff7g32/bg32/bffbg35/9g28/dg",
  "42/9fffff9ffffefffbff9g16/ddg35/dffffffffeg23/7g32/cfffffdg14/effcg17/dg74/7g23/bg143/",
  "bffffffffbg41/bffffffffeg20/7g32/7ff3g64/e6ffffd9ff7ffbg29/5g28/dg36/dg10/ddg28/d5g188",
  "/eg23/6g89/eg103/eg41/eg339/7fffff7g26/dg20/bg14/7g10/d7g52/efffffffff7g43/efffffeg27/",
  "7g11/eg200/bfffffdg35/bg11/9g197/3g22/dfffffdg11/eg36/bg34/d3g10/cg339/7g35/7fffffffef",
  "ffffffffbg13/eg38/"]

/-- Packed bitset 20 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask20 : Nat := sunMask% [
  "g148/3g70/7g23/7g89/eg41/67g10/7g54/eg16/dg47/dg23/eg17/dg11/eg59/eg35/eg143/dfffffeff",
  "fffffffefefffffeg252/eg10/cdffffecg17/eg10/d7g10/eg233/dbg10/7g29/dg11/eg96/dffffeffff",
  "fffffafeg57/eg56/cffffddffffdg23/eg23/eg27/eg53/affeg10/efffff6g41/eg18/dg62/bffffffff",
  "9g41/bffffffffeg20/7ffffdcg64/d9g28/efffffffff7f7bffffffffbg20/5g65/dg10/ddg790/ddg59/",
  "dffff5g29/7g11/dfffffffffbg91/7fffffeg17/6g15/7g11/eg61/dg21/bfffffff55g11/5g10/7g18/7",
  "g52/7g18/dg23/dg34/77g185/3g22/dg17/dg71/53g113/eg29/bg179/eg32/eg44/eg16/eeg37/"]

/-- Packed bitset 21 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask21 : Nat := sunMask% [
  "g149/bg11/bg11/eg17/eg63/dg59/7g17/eg30/7g10/77g66/afffff8fffffffff4f8fffeg83/9fdfffff",
  "ffffcg41/eg17/eg35/eg95/cg47/dfffffeg17/ag23/9g228/eg10/cdffffeeg17/eg10/d7g10/cg163/b",
  "g11/eg15/5g53/7g29/dg11/cg25/dg21/cfdg45/ddffffeg23/dg17/dfdg16/ddfffffffefffeg15/cg36",
  "/cfffffdffffdg47/dg19/bg27/6g13/eg19/afffefffffffefefffff6g29/bg11/afag79/bffffffffdff",
  "eg68/7ffffdg23/6g12/dg58/efffffddff7f7g30/7ffffffbg21/7g47/bg19/bg29/bg169/efff8g17/dg",
  "91/efff8g45/6g53/6g41/eg335/dg11/dg24/dg34/37g10/9g53/eg53/eg23/bfffffffff7g11/ag189/d",
  "fffffdg10/ddg22/dg30/bfffbg186/7bg21/df9fffdfdg65/bfffbg11/179fffffffffdfdg41/eg41/bg3",
  "3/bfefffffffff3f9g11/bg167/eg61/7fffffefaefffffeeg15/2eefffffff7g15/eg12/"]

/-- Packed bitset 22 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask22 : Nat := sunMask% [
  "g184/bg70/dg77/eg30/7g11/7g65/eg16/cg12/3g29/effffddg40/d7g52/eg17/eg35/eg17/eg75/dg55",
  "/efffafffffffeg219/dg11/6feg21/effcg10/edffffecffdg11/effeffffffff7ff3g209/aff5ffdg26/",
  "dff9g26/6fffff3ffbg35/bg26/dffffffffbg32/dff9ffdffdffffefff9ff9ffffeg11/ddffdg32/dffff",
  "dcffeg56/cff5fddffdfdfffffffffcffcg10/effffffdffdg95/bg80/9g71/bg32/3ffbfffffbg29/7fff",
  "fdcg29/3g34/d9g28/efffffd9ff7ffbg29/5fffffdffdg56/dffffffffdfddg28/d5g188/cg17/dg11/4g",
  "23/bg187/dfffffdg323/ddffdg29/5g26/dffffffffdg23/7g13/dg53/eg45/7fffffffeg17/eg15/7g41",
  "/dg17/dg11/dfdg21/bfffffffd7g11/5g68/dg17/dffffffffbfffffdg23/dffffffffdg14/9g197/3g22",
  "/dg17/dg71/d3g137/1g278/6feg38/"]

/-- Packed bitset 23 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask23 : Nat := sunMask% [
  "g147/73fffff7efffffffffbbg12/bfffa3afffefeg15/b3bfffffffff3fffffeg30/7eg17/bg12/3fff3f",
  "ffffff3fffffbfffffbfffbfffffff3fff3ffffffeg12/bfffbffffffeg16/beg18/bffffe7fff7g35/aaf",
  "ffffffffbfffffbbg10/bbbg23/bfffbg17/baafffffffffbfbg27/bg14/bfffffffffabbffffbfffbbfff",
  "fbffbffffbbfffbbfffeeg16/ag11/bbffffeefffffabfffffffffbfbffffffbffabg16/ag14/bffffffbg",
  "11/bfbfffffffffeg11/efffeg13/efefeg15/efffffafffffffffbfffffffeg23/bg17/73g12/bfffbfff",
  "ffbbbfffffbffff3ffffeeeg15/a2afffffffff73ffff66ffff2aafffffffff3fbfffe6efffe2afff77g10",
  "/ag44/7affff7ff7bffefeeg13/7ffe2ffffeg11/67g19/7fffeffeffff77ff7g10/eg15/bfffff2fffaff",
  "fffff7f3fffffffffafffbfffafafefefeg13/efefaf2f6fef7f3fffffefffbfffbg25/7g11/afbfbg42/7",
  "bffff7ff6feg18/7efe7g10/73ffffeff7bf7fffffffffaf7g29/eg21/bfffbffffffbffbffbffbbbbafff",
  "fbffabbg18/bffffbfbfbfbg15/efffffffffafbg12/bbg42/77g47/7ff7ff7f7fff7f77ff7ff7f77ff7g1",
  "3/7g11/77g28/b3f7fff3fffbfeg10/bffbffbafffbfff2fag25/6f2fefffffffffefff3f23g28/7g11/af",
  "bg15/77g14/bffbg16/77g20/efffffaf3fffffbbg34/33g14/afbg14/77f77fffffee76ffffb3f73fbfff",
  "bf3ag11/effeeg13/6fefeg10/bg20/ef7ffffffffbff62ef7f7fffffffffbg17/bf73ffefffbfeg10/bff",
  "3bfbafffbfff22bfffeeg13/befb2ffaf3fffff3fffffeefbbf32g16/76fbff66g14/afffbg19/bfffb7ff",
  "fff3bff7fbfffbbfffffb3fff3bg18/3fff3bfbfffbffff3fffff7g29/bg31/37ff3ffbff2e37fffbf3ff7",
  "g13/bffbfag25/3f2fffffbbfffffff37f2g23/2ff77f77g10/bg24/eeg28/effffffeg16/eefffffeg16/",
  "eg23/eg175/7ff77fffff7g10/77f7ff7ffffffff7fff7g19/7ffffffff7g12/7ffff77g55/7ff7fffeff6",
  "ffeffff7fff7f7fffbfffffff7ff7eg19/7fffaffefffffff3g21/ef3ff7ff7g21/efbg14/bg10/bffffff",
  "bffbffbffbfffffffbfffbg20/bffbfbg23/bfffffffffbfbffffffbffbg19/bg12/3bg10/3fffff3bf3ff",
  "fffffb3bfffbg24/7ffffbfbf3fbg12/bffffbfffffffff3fbfffffffff3fb7ff7g11/bfbg19/7ffff77ff",
  "ff7ff7ffbff7bb7fffffbff7bbg18/77fffff7fffbfff73g24/b7ff77ffff73bfff7g170/3fff3fffff3f7",
  "g11/3ff3bb7fffff3fff3g19/bffbfffffbg12/7ffffbbbfffffffffbfb7ff77g10/77g32/3ff3g16/bbff",
  "fffff7fff6ffeffeg13/76ff6ffffbfbg13/bffaafffffffbfffbffffeefffb2ag15/bfbg157/bfffffeff",
  "eaffffffbbg19/eeffeffeeg27/bffffffffbbffeafffffffffbfbg25/afafbg12/"]

/-- Packed bitset 24 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask24 : Nat := sunMask% [
  "g148/3g17/bg17/befffffeg16/3bg47/eg42/bg11/bg11/bg10/eg65/eg40/eeg28/bbg23/bg23/bg76/b",
  "g53/bg12/bg11/bg73/eg15/eg160/7g17/7g23/7g67/7eg11/effeg17/7g17/7g23/effeg45/eg29/afff",
  "ffeg17/bg65/bg42/7g66/bg64/bfffffbffffbfeffffbfffbg24/bg31/eg58/77g47/7ff7g17/7g19/7g4",
  "8/7g23/eg39/eg16/7g59/7g62/effffffffbg50/eg16/7fff7fffffef76ffffbfff3fbffffffeg11/effe",
  "g14/7g35/eg14/eg14/bg20/3g19/bg39/7g41/7g24/bg160/7fffff7ef7g27/eg25/7g86/eeg28/eg71/e",
  "g179/7fffff7g11/7g128/effeg11/7f7g15/eg26/eg29/effff7g59/bg46/bg23/bg41/bg12/7g11/7g17",
  "/7g34/bfbfffbg17/bg11/bg49/7ffff77g10/bffffb7fffffbfffbg20/7fffff7ffffffffbg211/7fff7f",
  "ffff7f7g11/7fffff7g51/7g68/7g35/eg17/7g27/bfffffffbfffbfffffefffffeg17/bg163/effeeffff",
  "ffbg21/effefffeg79/eg16/"]

/-- Packed bitset 25 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask25 : Nat := sunMask% [
  "g147/75bg40/deffff7bg15/edffff37ffffedg29/deg30/7ff77fffffffbffffaffffff3ff3g17/efe7ff",
  "bfbg33/77fffffff7ff3fbg11/eg17/bg22/eafffffaffffffbff3fbfffeg14/bffbg23/7ffffff7ffff3e",
  "g10/6g14/bff3g26/dffffdg11/dg12/dffffdffffffdffefdg33/edfffffddg18/dg20/eg14/9ffffffbg",
  "23/efefdfffffffefefcbffbg20/dffffffffefffffbfcfffffffffefffffeffffffff9ffffdfffffffffb",
  "g188/7eg14/df77ff7g14/efeeffffffff7f65fffffcg17/effeffff77ff5g10/eg19/dfffffdg23/dffff",
  "fffffefdfffffdg21/bg23/ag17/bf9g29/bg11/cg17/dg16/7g34/7fdfffffffbf7g19/9fffffffffeg21",
  "/bg16/bffbfbfefefdg12/bfffd9g18/bfffffffffdffffffdfffffffafag14/bfffdg12/dg12/7ff7ffff",
  "fffff6g16/7efefdg30/dffecffff7dffff7ffffffdg13/7ffffeg23/dg12/bff7fbf3f7g14/bffffffffe",
  "g13/eb7fb7g16/eeefffffffffaeffff37g25/bffbg11/afbg12/5ff75g43/73fb5g14/bfffffffbdff7f3",
  "g32/dfffdffffffffeg16/7ff77ffaffeff6g10/bfffff7efefffffffffeffdfb3ff7g44/ef6fffffeffff",
  "ffcfb7f7fffffffffbg19/77ffff7fbg15/3g23/bfbg27/bg23/77g24/bg156/3fff5ffffffebffff8g17/",
  "dg12/77ff59g18/bfff5g37/37ff59g11/9g12/7ffffffff7feg18/7ffeg47/6fffff7ffffffff7ff7g14/",
  "7g14/eg158/7ff77ffff7g14/7ff7g24/7g17/dg10/7dffff7dg55/3ff75ffff7ffbg11/5g45/dffff3ffd",
  "g23/7ff77g10/bg31/bg18/7ff3g23/bg17/efef7f7fff7g16/7ff6g14/37fffbfffffffeg16/5ffffdg24",
  "/7ffffdffffffdg24/bfffbfff35ffff7g17/3fbg10/df7fff5g32/3f7fbbg11/3ff3f97ffffdg10/ddbff",
  "bd9g16/dfffffdg25/7ff77g181/7fff7bfff7fbfffffdffffff9ffbf97ffffdg12/dg33/7ffffffdfffff",
  "fbffbfbg15/379g11/dg19/3g16/3ffffdg13/effff3ffb5g17/dbg15/bccffffff3bf3fb7ffffeffffde7",
  "7f359fffffffffbfbg156/7ff77ffeffeeg31/efffe3ffbg20/b7f3fff7fa6fffff6effffffbff3g14/37f",
  "f7ffffffffafag14/"]

/-- Packed bitset 26 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask26 : Nat := sunMask% [
  "g149/bg41/eg113/afffffffff7g19/eg39/7g67/afffffafffffffff3fbfffeg65/eg17/3g71/eg35/eg9",
  "3/efefffffffffeg55/efffffeg23/bg228/eg10/edg23/eg11/7g10/eg163/bg11/eg69/7g41/eg45/efe",
  "g48/dffffffdfffffffefeg57/eg17/efeg36/dfffffdg30/eg41/bg27/eg13/eg23/efffffffffefffff7",
  "g29/bg11/afbg79/bffffffffdg50/eg20/7g26/efeg12/dg58/effffffdff7f7fffffffffbg27/bg15/3g",
  "53/bg49/bg167/efffff8g97/7fff9g11/9g45/eg47/efffff7g41/eg372/dg34/77g10/bg53/3g43/ef7g",
  "25/eg15/7g11/eg21/dg61/bfffbffff5g24/bg10/dg42/bg15/3f9g16/ddg22/dg35/7g185/7bg11/dfff",
  "ffffffbf9g59/dfffffffffbfbg15/379g11/dg55/eg45/dg17/eg11/9g11/bg167/eg61/7fffffffaefff",
  "ff7g10/bg15/7ff7g25/"]

/-- Packed bitset 27 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask27 : Nat := sunMask% [
  "g148/7bg41/eg65/eg42/bffffaffffffbg22/eg53/bg11/eg40/eafffffeffffffbffffbg114/dffffdg1",
  "1/dg64/dfffffddg18/dg35/9ffffffbg23/efffdfffffffefffeg270/7eg50/7g23/effeg39/dfffffdg2",
  "3/dg125/cg17/dg53/dfffffffbg77/eg57/dfffffffeg33/dg25/7g21/dg52/dg55/bffffbf7g16/bg46/",
  "eg16/7g42/bg16/dg122/eg16/7fff7fffffeff6g10/bfffff7eg11/eg53/eg14/cg14/bg20/7ffffffbg9",
  "4/7g24/bg156/3fff5ffffffebffff8g17/dg95/dg12/7g10/eg18/7g261/7g77/dfffffdg79/5g77/7fff",
  "7g42/bg138/7ffffdg24/7ffffdg31/bfffbg29/bg49/7g16/bffff97g257/7fff7g12/dffffffdffffd7f",
  "fffdg46/7ffffffdg61/3g16/7g18/eg53/bfffbfffffeffffdeg17/bg163/effeeg31/efffeg25/7fffff",
  "7ff7fffff7fffffffbg30/eg16/"]

/-- Packed bitset 28 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask28 : Nat := sunMask% [
  "g148/dbg41/efffffbg16/dg11/dg29/deg42/bffffaffffffbg22/eg65/eg41/bfffffag11/bg114/dg10",
  "7/dg35/9g30/eg11/effffbg269/7g17/7fff7g17/eg35/efffffff7fff7g186/cg34/7g44/bg21/9g55/e",
  "g50/dffffffdfffffffeg20/dg38/eg17/eg38/dg17/dg18/eg36/bffffbg42/bg22/eg16/7g25/bg16/bg",
  "12/dfffdg43/7fff5g61/dfffdffffffffeg16/7fff7ffffffff6g10/bfffff7eg11/effffb3ff7g59/cff",
  "7g11/bg20/7ffffffbg41/bg77/bg156/3fffdg12/8g30/77ffd9g18/bfff7g37/37ff59g11/dg12/7g29/",
  "7g65/7g17/7g173/7fff7g19/7g27/7g17/dg17/dg270/eg42/bffffbfffffffeg16/7ffffdg24/7g36/bf",
  "ffbg29/bg53/bg12/3ffff9g22/d9g16/dg31/7fff7g181/7fff7bfffffbfffffdffffffbffff97g17/dg4",
  "0/dffffffbffffbg16/79g48/7g18/effff7fff7g17/dg25/7bffff7ffffeffffff77ffd9g11/bg204/3g2",
  "3/b7g14/7fffffffbg17/b7ff7g25/"]

/-- Packed bitset 29 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask29 : Nat := sunMask% [
  "g148/7bg41/eg27/7g85/afffffffff7g19/eg51/7fbg52/eafffffafffffffffbfbg57/beg28/bg31/dg1",
  "1/dg17/dfffffffffefdg33/effffffddg39/eg21/bg23/eg11/eg43/bg17/eg23/bg227/eg11/effffffe",
  "g17/eg11/7g10/eg19/dfffffdg23/dfffffffffefdg51/bg17/bf9g41/cg17/dg51/7g31/dfffffffffeg",
  "21/bg19/bfbfefffdg46/dffffffdfffffffafbg18/dg12/dg25/6g17/efffdg33/eg37/eg23/dg17/bf3g",
  "61/efefffffffffefffff37g28/bg11/afbg16/5g62/bg50/dffffffffeg20/7ffeffeff6g17/eg11/effd",
  "g58/efffffffff7f7fffffffffbg20/7ffffffbg15/3g77/77g24/bg160/dffffffefffff8g17/dg40/7g3",
  "8/7ff59g11/dg304/7g77/dffff7dg130/7g29/7g11/bg31/bg21/bg43/eg55/eg21/dg29/dg31/bfffbff",
  "f7g23/3fbg49/3g19/3f9g16/ddg57/77g185/7bfffffbfffffdfffffffffbf9fffffdg53/dfffffffffbf",
  "bg15/379g11/dg19/bg35/eg27/bg16/eefffffffbfffbfffffeg10/d9g11/bg163/effeeg31/efffeg40/",
  "eefffffffffbg29/ag14/"]

/-- Packed bitset 30 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask30 : Nat := sunMask% [
  "g146/bf3fffff7g10/dbg17/3ffffdg16/b53fffbdfffff7g17/5bfffbdg11/77g15/bfffffbfbffffffff",
  "fbf7ffb3f7ffffffffbf73ffffffffe7fffffbf2fff7e7g27/777ffffffffe766ffb37ffff37g11/7ffff7",
  "77ffffffffabefffaffag15/bf8fffbffffffdbffffcg10/bfbg21/bdbfffbcfffffddg10/eafffbfffffb",
  "cg17/ccg10/effffffdfffffffffbfdfffbfafffffdfffff9fffbeg10/bfbffffeg28/bfffffbeefffff8f",
  "ffbfdfffbeg11/efffffecg10/effffffcg14/bbdfffffffff9fdfffffefffcg29/cbefff8bcfffdfdffff",
  "fcfffffefffabefffefcg15/cfeg10/bffff9bg13/7ffffffff5ff7fffffbffffcfffeffffffff3ff4fc7g",
  "17/2ff2fffff5f5fffffeeffff6affffffffef4fff7fe6ff3f62ff4f46ffffffffbfeg16/bf9g11/7ff9ff",
  "9ffffffffc7fffffbfbff67e7g15/363fff74fff57fdffffefff2f62ff5371ffffffffeff6ffffeeff7755",
  "ffffffffabefff53fbffffffff73fbff23ffff13fdff5f5dfff74fffeffffffffaff6feg15/cffaff1ffff",
  "f737bfffbdcff07e8ff2349ffff6g15/5fddffffffffabffff37fafffffffffbfdff2bf2fff3f7ff5f5g18",
  "/2ff57f5g14/5b53ffffffff5b59ffffffff076fff4f40ffa34fff6f66ff3762ffcfddffffffffefefff03",
  "f8g14/afdg11/dfffffdfffcffffffffbg20/dfffffbfdfffdff9fffffdffcfefff9fc9ffafeg12/bffcff",
  "dffffffffbfffffag12/7fdff7fdcff77ffffdfddffffffffe7g28/476effff4fff57ddffdfcfff77ffff4",
  "fdcffffffff7f6eff777fff47g12/efff67feffffffff7ffffff7dfff1ff7ff1ff1fffffffff7g11/7f5g2",
  "0/175g15/1771g28/77ffffffffbfffff1g11/7ff5ffffffff1bf5ff1ff9g17/7g20/cbffff1bffffdff9g",
  "14/2bf7g14/3ff3fffffdffffffffabfffffbfbg11/7ff27d0ffffffff3f73fffffffff7fffffff3ff47f7",
  "g14/c742fff74fffffd9g14/8768ffff5g11/ebff474effffffffbfffff27fbffffffff77f5ff63f4ff9ff",
  "5ff3f77fff3fffff7fffffff6ff57e5g14/4376ff437fffffffffdfecff3777ffffffffa36ffffff6ffff6",
  "6g14/abffff8ffcg152/7ff9ffbbd8ff1bfdff1g11/dffffffbffff5fcg15/dbcbff3b6fff5b59g14/9fe8",
  "g10/eeffff6fff5f4cffffffffbffffffbf8g14/afffffbfffffbfdg23/dg15/cfdfff8fffffdfdfffffff",
  "ffcfffffffdfffafdfffffffffbfffffffdfffffffffafffff8g158/3fff3f7fff3f7ffff77fffbg13/3ff",
  "fff7g15/37bffff7ffff37bfffffffff773fff37g16/77g33/73ffff2fdcff9fffff5f55ffff6fffe7ffff",
  "fffeff5fd5g16/caff5f5fff7f5g15/c340fff34fffff7fffffffffcfcdffffffffafefff23g10/7bffff7",
  "bg10/dffffffb6fffdffffffbffffdg17/df7g11/7fffdbefff4f6ffffbeffffb6fffffffff7f6fff4g11/",
  "ebg16/7g11/13f5ff1f5ffff7ffffdg11/d7d5g14/7bd3ff3f7g15/97f1g10/7g15/7755fffffffffbffff",
  "dffdg14/37f3ff1ff5fffffffff77fffd7fffffffbfffff5g14/577bff77ffffff7fffdg14/9fff77fff7f",
  "77g10/77g14/37fbffffffff77ffff33ffff37ffffbfffffff7g12/7fff7f7g15/bfbff3b7g10/bffff377",
  "3ff3373fff77g15/7777g15/bfbfffffffff7f3fffff3g10/d3fff75g12/3fff7dg17/dg17/dffffffbfff",
  "757fff75g17/57g15/7fbg15/7d0fffffdg10/dg12/2ffffd7g15/7f6fff7dg18/afff7dffff7dffffffef",
  "ffffaffffdcg176/ebfeg32/eg18/bg11/bfffffbeefffffeffffffffebffffefeeffbfefffffeefffffff",
  "fafefffebfffffffff"]

/-- Packed bitset 31 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask31 : Nat := sunMask% [
  "g148/3fffff7g29/3g23/3g29/bg17/7g41/7g65/7g11/7g65/ag29/bg23/bg230/bg11/9g11/dg29/cg29",
  "/afffffeg209/9ff9ffffffffdg11/6g20/7g26/5ff3ffffffffeffeffffffff7ff7g209/2ff5ffdg14/5f",
  "f3ffffffffdff9g14/cff8ffffffff6ff6g44/ag32/bg20/dg11/dff9fffffdffefffffdff9ffeg17/dg32",
  "/dff7ffcffffffffdffdg38/cffeffffffff5ffdffdg11/4ffcg14/7fffffdg47/3ff3g125/dffffffffdf",
  "fdff9ff9g38/eg47/bffbg35/7ffaff8ffffffff3ff3g17/7g20/cff7g11/9g14/cff8g17/bff7g32/5ff7",
  "ff5ffdffdff3ff7g20/7g17/5ff7g14/dffdg23/7fffff7g182/bg11/1g11/dg11/5g17/dg53/5g470/dff",
  "dg29/dffdg47/7g110/dg23/eg29/5g41/dffdg14/dg11/dg20/bg23/5g26/7ff7g32/bff3ffdffdg14/df",
  "fffffffbfffffdg14/5g17/dg14/9ffffffff7ff7g185/3fffff3g11/3g17/3g53/7g23/7g35/1fffffdg2",
  "3/2g23/6g47/bg319/"]

/-- Packed bitset 32 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask32 : Nat := sunMask% [
  "g148/3fffff7g29/3g23/7g10/7g35/77g35/7fffff7g10/7g23/eg41/67g10/7g11/7g42/ag16/dg12/bg",
  "34/dg12/eg28/ddg47/dg22/eg35/effffffdg40/eg21/bg11/bfdfffffffffeg49/cfffffefffffffffeg",
  "221/effffffffbff6feg18/7g16/eg24/effffffff7ff7g10/eg21/2g11/7f5fffffffffeg11/6feg27/7f",
  "7fffffdfffffeg11/7g15/7fdfffffffffag37/5g18/2fffffdg17/7g10/dbg10/7g17/66g10/ddg10/eg2",
  "1/bg13/dfffffffffeffffffffbg41/dffffefffffffffag14/bfffffdg46/ddffffffffeg29/7g11/7fdf",
  "ffffdg23/eg23/eg81/7g19/7g29/7g30/5g14/bff9g17/7g26/bffffffffbg32/bff3fffffdffffffffeg",
  "20/7ffefdcffffffff3f73g41/7g10/dbg35/bff7f7fffffffffbg20/5g40/eg18/7g16/ecg23/6fffff7g",
  "179/9ffbff9ffffffff3g47/3ffffffffbg38/7ffdffffffffbg37/dg23/dg29/dg41/dg321/efdcg10/d5",
  "g17/eg34/5g23/7fffff7g11/ddffffffffag43/7g47/7fffffeg17/7g15/7g11/eg35/3f5g39/7fffffbg",
  "31/7g15/7g35/7ff3g16/7g12/bfffffdg14/7fffff7fffffff7g29/77g185/3fffff3g10/d7ffff5g12/7",
  "ffffdg71/57g34/dg17/dg12/6ffffdg18/7g23/eg23/bffffddg176/effeg32/eg44/eg16/eeg20/bfeg1",
  "4/"]

/-- Packed bitset 33 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask33 : Nat := sunMask% [
  "4f5ff4cffffcdfdf55ffffff4f4f644fff465f7f555f4f44ffffff6f4fffdfcf446f4fff7f6f4f4fcf44ff",
  "ffff5f5f55efdfccef6f674fcff45f5f5f4f4f444f4fc4ff4ff67f6f6eecdffcdcfffcd5ff75cfcffc44ff",
  "4455ff57c4cfc4f4cf46ffffff64cff4c5df4f55ff5f66cf4f57dfd54ccf4c5ddf556fdf44c6cf644fcf74",
  "cfcfcc4fcfc544cf64ffcff654cf4c445ff4ccfffcd5ff75f54f55e66f76456f56f46f546f4f54ffffff64",
  "4ff5c44f55cccfdf444f5f44cf54454f544c4f54ffffff464f54454f745f5f55444f55444ff4f44ff6744f",
  "5cg144/effffcecfffcfdffddefffdcecffdcffffffedffdcecfffcffffffecfffcefffffecffdfeefffff",
  "cffdcffffffeeffdfeeffdceeffdcedfffcefffdfecffdcfdfffdfefffefcffdccc5ff6cffffedddf776f6",
  "f7f4c4f5f4def464c4f465d5fd7ffffff6e5ff7cdcfcf4c4f4f4ecfcf6fef666e6f665fff577d5f465e7f4",
  "f4d4f76efefee6e4f464c4f46fc4ff67f6f6e55dff5dffffddfdf55dfdfddffffff557fdf555f55555f55f",
  "fffff755ff5fd5f57555f5ff55f7f55df55f55f55ffffff75ff5577fff5555f755f5f5f557f55555f75ff5",
  "ff7ffffff445fffccfffff7ff7ffddfdf445f4f457fff445f4f445f4fffffff645fffd55f5f645f4f445f4",
  "f44df4fffffff4c5f5f645f4f465f4ffddfff6f7f6f4f5f6f445f4ffcdfff767f6f4ffff6dcfffedfffff4",
  "fffd645ff46cdffcec4ff4644ff46ffffff65fff6c4ff464cff4f44ff4f4fff5644ff4fffffff65ff4646f",
  "f47cffff64fff764cffc6ccffcff4ffff54ff4ff45ff7fcfffdfffffff54fd4f4ffccf56fccf4ffc4f44fc",
  "4fffffff4fff4f55fd5f44fcffccfcffccfccff7fc4fcffc4ff5fc4f66fe6f76ff6ff6fc4f66fe6f44fc4f",
  "f5ff6ffcfcefcdffcccfffcddffddcdcfdccccfccffffffcfcfccg12/eccffcdddfccfeeffffccfcffffff",
  "fccffeccccffcecdfcdfeffccdddffdcfcfccdddfdddccfccfccffedccfccg144/dcdffcdffffdd5df7577",
  "ef76f66f66d56f4fd44f44g12/7f4ff4d5cf4f545ffff44f4f54cf445f4ff4df4ff675ff4f766f66574f74",
  "5f4f4c544f47d55f55ff6ff6544f4c4c5fffedffffdddf5f4d4fdfff4f6fff6f6f4c4f4f5c5f4fffffffec",
  "cfffcccfcf4c4f4fcccffffccfffffffff4c4f4f6c5fcf4e4f4f5def7fcfcfcf4f4f4f4c4f4fffffff5d4f",
  "4ff4ffffcffffeffffff45ffdc44ffcc55ffccccffcc4cffccffffff75fffdf4ffcc55ffdf44ffcfccffcc",
  "f4ffccffffccecffcc4ffffc55fffd4fffcfccffdc44ffccf4fffe54ffcc447ff5ccfffcf5df55454f544c",
  "4f54456fd4444f5f444f54ffffff654ff4c44fd444ff5f666f7ffffffff66f764c4f54667f76465f544f4f",
  "74ffffff444f545c4f74fc4ffe554f5e66fffffefffff7ff7f676f7f66ff6f6f6f6f6f6f7f666f6fffffff",
  "666fffe76f6f6fff6fe66f6f76ef6f666f6f6e6f6feeffef666fefffffff6fff6f666fff666f6ff66fff76",
  "6f6fff5ff6fcfffef5dff7f76f77f55f5fff6f46fc4f56f4cf46fffffff44ff6f44f46f54f4ff44f4ff4cf",
  "46fffffffeff66f55f57fecfcef54ff6ff4f46f45ff6f46f4ff46ff6f44f4efcdffdfdfffffddffdffcfdc",
  "fccfccfffffffccfdcfdcfccfffffffcfffcfcffccfccfcffeefeffdcfccfccfccfdcfdcfdffdffecfdcfd",
  "cffdfffffffccfccffcfccfccffefccfccf45ffcfcfffcffff7ffffffff45f64f57f65f45f64f55f75ffff",
  "fffcdffef6ff66fffffff55f7ff5df75fe5f64fc5f64fc7f6cffffeef55f74ff5f6cf45f66f55f75f4fff6",
  "f55f7f4f5ffccffffcdfdf5dcf4f54g12/4f6f4f6f6f66ffffff6f4ff4ffffff4f4fff5f4f4fcfefccff4f",
  "444f4f447fdf44ff4ff44f6f754f4f444f5f445f4f54ff4ff6ffffff5d5ff5ddfffddddfdd5d5f557f7f77",
  "5dff555d5f555d5f55ffffff7d5ff7dd5f555d5f5f5dff5fffffff5d5f5f5d5fdf7d5f55dfdfdd5d5f7d5f",
  "5f555f5f555ddf5dfd5fff5d5f5dffffffcdfffcddffddcdcfdfddcfcccdefcccdcfcccdcffcffffffedcf",
  "fcddffddcdcfcfcfcfefdfcfcfcdcfccefefeeeddfccdfdfddcdcffccfcfecedcfccefefeefdcffedddffd",
  "cedffeffffffdddfdffdcfdecccfdfcdffceffffffcccfceffffffeccffecccfcecccfdfeeefeffccfcecc",
  "effeffffffecffcececfcefdfffecfefcecccfcefffffffccffefeefee445ffceefffed5df55456f5445cf",
  "44456f54cfcfcc444f54ffffff6cfff4c44f44444f4f4c4fff44cf64g12/645f44464f4f45fff4ffffff44",
  "4f4f444f44f44ffe766f6e565ff6dcfffedfdff7554f56dccfcf556f4654cf46776f66ffffff7ffff6f44f",
  "d654cf4f544f4f54cfc7ffffff5c4f4ff45f66ff4ff6dfcffe5f4f46555f57544f46f46ffe5c4f4e545ff4",
  "ddfffdd5ff55776f76544ff455ff55546f45df4f4cffffff744ff4f4cf44544f4f544f4ff4cf45544ff4df",
  "4f4c755f47f64f4455ff757f4f44555f55544f44f44ffe554f4c465ff4cefffcf7df5567ff76464f444fef",
  "c446df4f57ff5dffffff775ff5d64f44464f4fffffff56cf4447ff464eff44665f44466f44c74f7c4f4f44",
  "666f66464f44ffffff565f6c777ff7fdfffff7ff57f77f57757f577f7ff775ff5f757f57ffffff757ffff5",
  "7f57757f5ff5ff5f75ff577d7f577f7ff7757f57777f57757ff77f7f57757f5775ff57fd7ff7757f5f455f",
  "f4ccfffcd5ff75474fd4f46f54cd6f44444f5c454ff6ffffff744ff4c44f44555f5f444f4f45cf44445f54",
  "4c4f5fffffff4f4f4c4d4f754f4f44444f444c6f44f44ff67c4f4c"]

/-- Packed bitset 34 in the quad geo8r10neg x certificate. -/
noncomputable def certificateQuadGeo8R10NegXMask34 : Nat := sunMask% [
  "4f5ff4cffffcdfdf55ffffff4f4f444fff445f5f554f4f44ffffff6f4fffcf4f444f4fff4f4f4f4fcf44ff",
  "ffff5f5f55efdfcc6f6f664f4ff45f5f5f4f4f444f4f44ff4ff67f6f6eccdffcccfffcd5ff55cdcfdc44ff",
  "4455ff5544cf44f4cf44ffffff64cff4c4cf4f55ff5f44cf4f55df5544cf445ddf556fdf4446cf444fcf74",
  "cfcfcc4fcf4544cf44ffcff654cf4c445ff4ccfffcd5df55f54f54666f76456f54f44f544f4f54ffffff64",
  "4ff4c44f54cccfdf444f5f44cf54444f544c4f54ffffff464f54454f745f5f55444f55444ff4f44ff6544f",
  "5cg144/effffcecfffcfdffddefffdcecffdcffffffecffdcecffdcffffffecfffcefffffecffdfeeffffe",
  "cffdcffffffecffdfecffdceeffdcedfffcefffdfecffdcfdffddfefffefcffdc4c5ff6cffffedddf576f6",
  "f7f4c4f4f4d6f464c4f465d5f57ffffff6c4ff6cccfce4c4f4f4c4f4f6fef666e6f665d5f576c5f464e4f4",
  "f4d4f76efefee4c4f464c4f46fc4ff67f6f6e555ff5dffffddfdf55dfdfddffffff557f5f555f55555f55f",
  "fffff755ff5d55f55555f5ff55f5f55df55f55f55ffffff75ff5557fff5555f755f5f5f555f55555f55ff5",
  "ff7ffffff445fffccfffff7ff7ffddfdf445f4f457fff445f4f445f4fffffff645fffd55f5f445f4f445f4",
  "f44df4fffffff4c5f4f645f4f465f4ffddfff6f7f6f4f5f4f445f4ffcdfff767f6f4ffff6ccfffedffff74",
  "fff5644ff46cdffce44ff4644ff46ffffff64fff6c4ff4644ff4f44ff4f4fff4644ff4fffffff64ff4646f",
  "f464ffff64fff4644ff46ccffcff4ffff54ff4ff45ff4fcfffcfffffff54fd4f4ffc4f56fc4f4ffc4f44fc",
  "4fffffff4fff4f55fd5f44fcffccfcffccfccff4fc4fcffc4ff5fc4f66fe6f76ff6ff4fc4f66fe6f44fc4f",
  "f4ff6ffcfccfcdffcccfffcdddfddcdcfdccccfccffffffcfcfccg12/eccffccccfcceeefeffccfcffffff",
  "fccffcccccffcecdfccfeffccdddffdcfcfccdddfddcccfccfccffedccfccg144/dcdffcdffffdd5df5577",
  "6f76f66f66556f4f544f44g12/7f4ff4d44f4f544ffff44f4f54cf445f4ff45f4ff474ff4f766f66554f74",
  "5f4f44544f45555f55ff4ff6544f4c4c5fffccffffdddf5f4d4f5fff4f4fff6f4f4c4f4f4c4f4fffffffec",
  "cfffcccfcf4c4f4fcccffffccfffffffff4c4f4f6c5f4f4e4f4f4d4f7fcfcfcf4f4f4f4c4f4fffffff5c4f",
  "4ff4ffffcffffcffffff45ffdc44ffcc45ffccccffcc44ffccffffff75fffdf4ffcc55ffdf44ffcfccffcc",
  "f4ffccffffccecffcc4ffffc55fffd4fffcfccffcc44ffccf4fffe54ffcc445ff4ccfffcf5df55454f5444",
  "4f54456f54444f5f444f54ffffff644ff4c44f5444ff5f666f7ffffffff66f764c4f54667f76464f544f4f",
  "74ffffff444f54444f54f44ff6544f5c66fffffefffff7ff7f676f7f66ff6f676f6f6f6f6f666f6fffffff",
  "666fffe66f6f6fff6f666f6f66ef6f666f6f6e6f6feeffef666f6fefefff6f6f6f666fff666f6ff66fff76",
  "6f6fff5ff6fcfffef5dff7f76f76f55f5fff6f46f44f46f44f46fffffff44ff6f44f46f44f4ff44f4ff4cf",
  "46fffffffeff66f55f57fecfcef54ff6ff4f46f44ff6f44f4ff44ff6f44f4efcdffcfdfffdfddfddffcfdc",
  "fccfccfffffffccfccfccfccfffffffcfffcfcffccfccfcffeefeffccfccfccfccfccfccfdffddfecfccfd",
  "cffcfffffffccfccffcfccfccffefccfccf45ff4fcfffcffff7ffffffff45f64f57f64f45f64f55f75ffff",
  "fffcdffcf6ff66fffffff55f7ff5df75f45f64fc5f64f45f64ffffeef55f74ff5f64f45f64f55f75f4fff6",
  "f55f7d4f5ff4cffffcdfdf554f4f54g12/4f4f4f6f6f66ffffff6f4ff4ffffff4f4fff4f4f4fcfcfccff4f",
  "444f4f446f5f44ff4ff44f4f744f4f444f4f444f4f44ff4ff6ffffff5d5ff5ddfffddddfdd5d5f557f7f77",
  "5dff555d5f555d5f55ffffff7d5ff5dd5f555d5f5f5dff5fffffff5d5f5f5d5f5f7d5f55dfdfdd5d5f755f",
  "5f555f5f555d5f55fd5ff75d5f5dffffffcdfffcddffddcdcfdccdcfcccdefcccdcfcccdcffcffffffedcf",
  "fcddffddcdcfcfcdcfcfcfcfcccdcfccefefeeeddfccdfdfddcdcffccfcfcccdcfccefefeefdcffedddffd",
  "ccdffeffffffdddfdffdcfdecccfcfcdffceffffffcccfceffffffeccffecccfcecccfcfeeefeffccfcecc",
  "cffeffffffecffcececfcefdfffecfcfcecccfcefffffffccffefeefee445ff4eefffed5df55454f54444f",
  "44456f44cfcfcc444f44ffffff64fff4c44f44444f4f444fff44cf44g12/645f44464f4f45fff4ffffff44",
  "4f4f444f44f44ff6766f6e545ff6dcfffedfdff7554f56dccfce556f46544f46766f66ffffff7ffff6d44f",
  "46544f4f544f4f54cf46ffffff5c4f4ff45f46ff4ff6dfcffe5f4f46555f57544f46f44ff6544f4e545ff4",
  "ddfffdd5ff55776f76544ff455ff55544f445f4f44ffffff744ff4d44f44544f4f544f4ff4cf44544ff45f",
  "4f44745f44f64f4455ff755f4f44555f55544f44f44ff6544f4c465ff4cefffcf7df5567ff76464f44476f",
  "44464f4f57ff55ffffff775ff5c64f44464f4fffffff46cf4446ff444eff44665f44464f44474f744f4f44",
  "666f66464f44ffffff564f4c757ff7fdfffff5ff57757f57757f577f7ff775ff5f757f57ffffff757ff7f5",
  "7f57757f5ff57f5f75ff57757f577f7ff7757f57777f57757ff77f7f57757f5775ff57f57ff7757f5f445f",
  "f4ccfffcd5ff55454f54f44f44456f44444f44444ff4ffffff644ff4c44f44555f5f444f4f44cf44444f44",
  "4c4f4fffffff4f4f44454f754f4f44444f44444f44f44ff6544f4c"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R10NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R10NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R10NegXMask2
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R10NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo8R10NegXMask4
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R10NegXMask5
private noncomputable def m8 : Nat := certificateQuadGeo8R10NegXMask6
private noncomputable def m9 : Nat := certificateQuadGeo8R10NegXMask7
private noncomputable def m10 : Nat := certificateQuadGeo8R10NegXMask8
private noncomputable def m11 : Nat := certificateQuadGeo8R10NegXMask9
private noncomputable def m12 : Nat := certificateQuadGeo8R10NegXMask10
private noncomputable def m13 : Nat := certificateQuadGeo8R10NegXMask11
private noncomputable def m14 : Nat := certificateQuadGeo8R10NegXMask12
private noncomputable def m15 : Nat := certificateQuadGeo8R10NegXMask13
private noncomputable def m16 : Nat := certificateQuadGeo8R10NegXMask14
private noncomputable def m17 : Nat := (sunMask% ["g4320/"])
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := certificateQuadGeo8R10NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo8R10NegXMask16
private noncomputable def m19c450 : Nat := certificateQuadGeo8R10NegXMask17
private noncomputable def m20 : Nat := certificateQuadGeo8R10NegXMask18
private noncomputable def m21 : Nat := certificateQuadGeo8R10NegXMask19
private noncomputable def m22 : Nat := certificateQuadGeo8R10NegXMask20
private noncomputable def m23 : Nat := certificateQuadGeo8R10NegXMask21
private noncomputable def m24 : Nat := certificateQuadGeo8R10NegXMask22
private noncomputable def m25 : Nat := certificateQuadGeo8R10NegXMask23
private noncomputable def m26 : Nat := (sunMask% ["g4320/"])
private noncomputable def m27 : Nat := (sunMask% ["g4320/"])
private noncomputable def m28 : Nat := certificateQuadGeo8R10NegXMask24
private noncomputable def m29 : Nat := (sunMask% ["g4320/"])
private noncomputable def m30 : Nat := certificateQuadGeo8R10NegXMask25
private noncomputable def m31 : Nat := certificateQuadGeo8R10NegXMask26
private noncomputable def m32 : Nat := certificateQuadGeo8R10NegXMask27
private noncomputable def m33 : Nat := certificateQuadGeo8R10NegXMask28
private noncomputable def m34 : Nat := certificateQuadGeo8R10NegXMask29
private noncomputable def m35 : Nat := certificateQuadGeo8R10NegXMask30
private noncomputable def m36 : Nat := certificateQuadGeo8R10NegXMask31
private noncomputable def m37 : Nat := (sunMask% ["g4320/"])
private noncomputable def m38 : Nat := certificateQuadGeo8R10NegXMask32
private noncomputable def m39 : Nat := (sunMask% ["g4320/"])
private noncomputable def m40 : Nat := certificateQuadGeo8R10NegXMask33
private noncomputable def m40c0 : Nat := certificateQuadGeo8R10NegXMask34
private noncomputable def m41 : Nat := (sunMask% ["g4320/"])
private noncomputable def m42 : Nat := (sunMask% ["g4320/"])
private noncomputable def m43 : Nat := (sunMask% ["g4320/"])
private noncomputable def m44 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [93895, 267834, 26664, 9962, 60, 10005, 285439, 10023, 205420, 27071, 69769, 10256, 69682,
    109169, 181, 10246, 125531, 69753, 34921, 94105, 10330, 34776, 252724, 103093, 10167, 10189,
    311011, 63167, 286003, 104094, 312799, 100846, 104184, 26820, 27237, 205596, 48518, 44612,
    49274, 27053, 79162, 161254, 301762, 157986, 107799, 330958, 94709, 248571, 94782, 64545,
    240704, 280778, 139869, 53562, 217522, 199514, 287313, 34865, 79497, 281584, 308890, 226509,
    11956, 248804, 39162, 11853, 988, 998, 1065, 34979, 139904, 79665, 39175, 70295, 52918,
    142793, 351557, 34962, 412989, 235280, 221991, 54008, 11904, 268084, 1103, 11525, 271381,
    1519, 150858, 161527, 35908, 261021, 104439, 35202, 196092, 140106, 266646, 49951, 299126,
    64934, 44803, 49588, 266604, 35921, 161510, 28226, 124589, 70967, 101082, 167009, 299314,
    68371, 128706, 11166, 70791, 44053, 74273, 127405, 80100, 80557, 12248, 28334, 38960, 180332,
    28405, 70655, 1263, 79725, 266639, 71058, 80354, 63289, 39401, 48951, 1219, 35971, 109985,
    208763, 11504, 107067, 269938, 142997, 270055, 229323, 243143, 45423, 294051, 392629, 54792,
    101688, 142906, 115957, 14742, 114968, 113002, 13700, 299366, 1984, 280445, 206434, 72875,
    233619, 81305, 282438, 48536, 292469, 239639, 250346, 388294, 65042, 294340, 226937, 193772,
    212057, 278163, 67059, 152620, 212368, 295071, 288124, 209306, 31558, 147504, 148789, 190462,
    113410, 344093, 55284, 113432, 222682, 15814, 199924, 83884, 105783, 85240, 405713, 56484,
    83930, 85287, 229860, 189560, 147614, 196466, 124957, 170684, 294130, 12694, 170120, 206282,
    96249, 39916, 62202, 286922, 35327, 72805, 72827, 101734, 104823, 281653, 311108, 222786,
    277924, 14804, 211800, 310207, 201614, 236099, 43973, 104876, 402251, 108920, 272451, 338079,
    14866, 13975, 408598, 115032, 96453, 279302, 151167, 180370, 290144, 2952, 188143, 200301,
    54169, 163163, 162077, 13154, 128656, 304048, 235735, 299232, 46386, 73066, 272872, 130026,
    50133, 163414, 169807, 322727, 316688, 123689, 164247, 73137, 12594, 304096, 117517, 43151,
    261604, 300448, 107420, 35717, 164545, 96874, 73501, 281689, 268364, 56364, 188472, 112804,
    16779, 389561, 16842, 220839, 105116, 218067, 5590, 364443, 3364, 176179, 198175, 170522,
    190248, 98157, 351673, 271641, 167255, 178379, 280173, 190484, 144313, 200603, 62442, 16000,
    139143, 294708, 179618, 46656, 211033, 97110, 36806, 80998, 85602, 36113, 209032, 30804,
    142873, 50005, 357346, 124630, 250640, 249712, 237053, 64997, 71862, 113073, 71397, 43067,
    113089, 272634, 71949, 236618, 54518, 140165, 317605, 164220, 261280, 335581, 50155, 124966,
    67485, 110080, 143128, 167361, 72235, 36426, 300625, 304308, 44869, 16454, 111877, 340966,
    290893, 111916, 277991, 85650, 118012, 29981, 304737, 190373, 226648, 226669, 3085, 346059,
    223400, 212026, 65470, 244057, 28637, 67535, 17122, 295045, 319493, 40376, 144149, 309038,
    41171, 255847, 131181, 14605, 41207, 310274, 405076, 278038, 171220, 212637, 17371, 62408,
    262395, 109045, 152932, 181586, 288348, 293539, 288251, 14646, 55429, 16047, 48683, 261845,
    333728, 239770, 151267, 198674, 127556, 381617, 177397, 29697, 30917, 301792, 200305, 222868,
    272107, 73105, 164493, 365490, 180908, 178976, 406975, 316160, 56327, 338139, 127476, 311163,
    195330, 35746, 229807, 343448, 273566, 164764, 123858, 47198, 230082, 415906, 404926, 290929,
    379455, 295175, 295207, 273874, 371969, 144714, 330020, 295296, 305178, 311247, 98562, 262617,
    362474]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [315762, 400401, 400962, 56571, 286040, 392282, 239965, 369392, 196827, 86430, 18687, 223793,
    290341, 5818, 396776, 63538, 6424, 327574, 19412, 380396, 269027, 47276, 320861, 213579,
    374168, 191187, 177640, 331946, 237691, 191254, 263103, 87130, 309538, 110530, 145714, 369157,
    393842, 267757, 263179, 145867, 335972, 19947, 358067, 299604, 333895, 299626, 118657, 410711,
    335999, 401152, 20083, 254094, 254108, 126564, 20166, 357281, 427601, 159633, 219128, 74727,
    401187, 153745, 219163, 159705, 20806, 292978, 128013, 312429, 291774, 312477, 416438, 430380,
    313581, 153970, 380509, 346906, 348173, 119220, 313620, 362916, 176272, 167798, 164939,
    318227, 338468, 7122, 372011, 301008, 352705, 161659, 373772, 404365, 41722, 397753, 365978,
    58371, 414276, 176400, 283524, 67961, 401356, 283566, 32962, 367773, 361282, 88812, 367086,
    407203, 58617, 333980, 258877, 292233, 337546, 207398, 407915, 421966, 425904, 364707, 406094,
    402561, 356108, 291914, 385634, 33125, 203130, 292695, 346413, 186145, 238128, 307026, 276026,
    215477, 264394, 76589, 59565, 427624, 398108, 215542, 276109, 241695, 287400, 8794, 412274,
    430757, 386214, 307274, 276349, 297355, 219524, 184487, 433585, 384831, 418270, 193004,
    421821, 207608, 432924, 410456, 409201, 433528, 360156, 232161, 278625, 384721, 307446, 91133,
    410481, 204033, 219551, 307495, 418036, 291999, 361152, 343854, 289649, 156445, 297661,
    225699, 265155, 421224, 265169, 412370, 278722, 281956, 363451, 51847, 401741, 403049, 276924,
    426485, 141484, 403710, 285256, 412414, 342597, 329182, 414609, 160213, 216503, 92015, 148429,
    356542, 77814, 92224, 235117, 280229, 358938, 291451, 52008, 325463, 379334, 407935, 265417,
    345743, 265451, 363561, 150211, 314522, 240670, 326863, 351416, 219835, 219915, 350072,
    122176, 176674, 420984, 403930, 234773, 371076, 366856, 165680, 405604, 329307, 356616,
    100273, 107759, 235967, 265849, 351551, 289869, 52322, 93054, 298445, 321754, 301578, 37377,
    375825, 25929, 351813, 258269, 395526, 401867, 353606, 394159, 146883, 239265, 142655, 217189,
    52457, 405048, 37433, 228952, 298636, 401921, 227710, 324858]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [66304, 78784, 26684, 108714, 48461, 85, 63128, 128466, 94258, 27192, 260652, 34493, 266355,
    69335, 180177, 107093, 325, 94839, 150244, 142032, 37645, 79032, 293740, 94045, 42578, 270,
    94376, 43849, 69734, 78827, 27212, 100758, 208658, 100714, 103111, 94470, 53413, 160729, 448,
    44579, 94200, 199391, 45788, 206, 69780, 10458, 52572, 195238, 78897, 161381, 26944, 260711,
    111317, 38953, 42568, 53775, 205429, 38853, 11272, 94666, 11900, 280306, 303122, 109332,
    193484, 260760, 311033, 128598, 64076, 228063, 163061, 259242, 37651, 157947, 103254, 333727,
    39050, 11311, 388268, 269931, 211492, 293470, 220379, 222465, 94530, 300238, 320576, 104450,
    310693, 286022, 157850, 27498, 95179, 37853, 147168, 94585, 68296, 199669, 48817, 189262,
    205469, 115517, 293180, 163359, 39013, 286885, 311425, 254350, 95148, 205689, 268072, 66330,
    285670, 282178, 125634, 294037, 123237, 206236, 43922, 80604, 72794, 199774, 12097, 180811,
    284800, 108390, 272299, 205491, 136433, 193500, 35244, 196108, 11036, 27534, 112315, 281642,
    28258, 108382, 158296, 28719, 79797, 407897, 223150, 254925, 208879, 147448, 250061, 302519,
    243589, 209465, 161549, 2699, 280461, 136703, 211559, 102007, 131921, 38089, 150805, 189306,
    266581, 80570, 260958, 80609, 28527, 115864, 28096, 95256, 1826, 142805, 40556, 127012,
    208214, 96212, 180428, 29452, 81712, 101664, 300396, 12843, 261340, 316674, 29660, 83018,
    38326, 327311, 29801, 136992, 159142, 38382, 228101, 291347, 301615, 103451, 315615, 212449,
    181327, 84474, 117665, 97812, 84631, 317685, 170057, 73468, 55802, 83470, 180986, 153257,
    50907, 229760, 304585, 167587, 3534, 153493, 85359, 31833, 29256, 53788, 44737, 97326, 28535,
    260874, 142165, 1413, 11988, 291506, 129948, 300573, 62107, 101103, 162035, 61797, 95278,
    44760, 1208, 1315, 70632, 52902, 130322, 266690, 314949, 218198, 170703, 28771, 40649, 72839,
    128648, 211766, 327253, 71686, 3929, 362094, 54372, 312179, 294253, 2189, 127788, 340945,
    239798, 185911, 235309, 12471, 371559, 82438, 205747, 142261, 270808, 12488, 243671, 50603,
    160855, 12528, 116447, 73121, 180639, 211909, 217818, 53033, 179083, 282558, 15085, 186407,
    131743, 278111, 50711, 179089, 278146, 126139, 248282, 147739, 96804, 48629, 319380, 74407,
    40251, 152423, 195437, 226680, 300342, 188359, 372255, 392835, 162205, 102167, 196199, 176171,
    4753, 167220, 67518, 152588, 250695, 334342, 212386, 235681, 218418, 201375, 3483, 198755,
    259418, 17346, 233947, 271572, 293530, 304952, 164731, 84022, 206089, 98300, 250720, 331543,
    237225, 126352, 206146, 62486, 187551, 273745, 218555, 421542, 420450, 381676, 137746, 268823,
    322867, 416843, 106155, 171744, 19379, 19445, 357971, 19499, 209892, 305621, 98782, 19934,
    224014, 318094, 119050, 236194, 172359, 288963, 128081, 119264, 412121, 21770, 183451, 47476,
    363105, 224891, 173158, 120001, 264379, 177761, 324362, 174161, 393249, 249274, 411685,
    353434, 146349, 91945, 307973, 121951, 330119, 122076, 424517, 227627, 318964, 388823, 146728,
    424750, 314683, 333493, 226081, 148924, 226149, 350194, 380960, 243111, 308682, 100446]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, 3, 3) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat := [9937]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 7, 7) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 157746, 37526, 68224, 34382, 64454, 481, 69658, 94366, 129739, 93929, 125501, 95027,
    205530, 37669, 169501, 129967, 1702, 109417, 290003, 10050, 293194, 147135, 247672, 288007,
    151522, 10924, 293948, 95326, 377862, 103519, 35101, 28007, 272719, 304474, 34322, 10680,
    229267, 299113, 107957, 112545, 150978, 325774, 103437, 2043, 201660, 82419, 241132, 158687,
    97834, 97843, 82600, 4158, 50795, 266813, 325759, 241011, 393727, 18624, 19876, 202440,
    414820, 390643, 8474, 51655, 301177, 339307]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 5, 5) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26620, 34318, 37526, 34382, 260663, 52610, 94366, 79110, 68213, 129739, 293641, 280351, 79294,
    11226, 290003, 95078, 94146, 287210, 79451, 247672, 206316, 78989, 217519, 112282, 53837,
    1435, 150978, 140324, 163773, 28446, 103437, 52933, 320618, 261275, 147402, 112481, 304894,
    333771, 229267, 95326, 49909, 101565, 107957, 112545, 151002, 260899, 169507, 176842, 149046,
    116668, 272719, 325774, 29560, 222629, 13817, 68620, 201660, 82419, 241132, 36406, 83058,
    228225, 117996, 151677, 97834, 153211, 223388, 304474, 55043, 280145, 286236, 261728, 380273,
    424241, 17500, 383045, 393727, 18624, 374149, 263578, 286303, 75150, 429533, 414820, 404412,
    8474, 51655, 358784, 403790, 366816]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 7, 5) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9937]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 5, 7) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27, 93910, 37526, 34330, 48162, 37669, 94258, 69658, 129739, 93929, 69734, 68224, 69335,
    266330, 199391, 94366, 79131, 69780, 10050, 43848, 180177, 68274, 160729, 169435, 103042,
    94200, 78827, 64454, 64583, 300238, 64076, 327115, 175733, 10994, 247672, 94666, 147135,
    115517, 481, 220379, 229267, 124883, 259242, 229285, 27762, 94045, 199736, 95025, 129769,
    272299, 293180, 388268, 95078, 28007, 189260, 260761, 236145, 129855, 103254, 96114, 1676,
    68296, 180304, 12141, 136433, 300290, 125634, 268072, 43836, 37875, 320576, 35229, 1435, 1447,
    72794, 286163, 12097, 226953, 282266, 30412, 293948, 1267, 80570, 80608, 28527, 35101, 293876,
    320618, 303992, 96382, 316674, 169667, 95807, 239798, 261218, 129491, 347842, 278194, 4753,
    311194, 273222, 30314, 15835, 294650, 271572, 241011, 331339, 53788, 103519, 150835, 71088,
    11036, 112545, 48918, 95671, 95546, 49996, 81673, 130346, 29510, 28622, 300327, 294291, 81987,
    96337, 331631, 312179, 201660, 163948, 3024, 38326, 29014, 164198, 284731, 97843, 82600,
    195412, 147739, 4134, 223373, 96845, 116940, 55806, 242376, 125265, 188359, 221206, 176171,
    376089, 3187, 117705, 46533, 211121, 28645, 147816, 164667, 313002, 38461, 259418, 236937,
    178201, 131241, 84022, 299588, 319364, 236966, 62486, 187551, 139546, 29256, 377862, 95484,
    254350, 44685, 70619, 1208, 71050, 1235, 243313, 282381, 127012, 236419, 312635, 3796, 228156,
    208858, 13566, 302519, 193556, 200154, 12902, 2043, 261578, 30880, 13960, 206503, 201051,
    2189, 2251, 5358, 35618, 235311, 136978, 170198, 129483, 272827, 101869, 82419, 241132,
    159144, 330799, 169955, 301622, 73125, 272502, 304452, 404045, 55745, 83388, 137232, 97880,
    73468, 195437, 304474, 179498, 170380, 301962, 4747, 194285, 301972, 190214, 65644, 63444,
    56033, 229777, 167587, 351090, 149281, 282247, 309172, 3534, 244277, 110258, 212651, 45581,
    293530, 153481, 273595, 250720, 65726, 199953, 271675, 407840, 393727, 18624, 148006, 56758,
    404255, 334963, 145917, 381853, 224163, 20185, 311325, 196914, 422873, 154026, 311354, 159770,
    258763, 183124, 334276, 32945, 330055, 379108, 283587, 336233, 414820, 115312, 361741, 390090,
    421712, 387400, 334755, 154819, 264111, 264134, 183730, 399812, 264379, 59382, 8543, 367880,
    432483, 413670, 347427, 363337, 388647, 289333, 45010, 23300, 238386, 110972, 405132, 360904,
    349493, 314181, 307287, 166217, 168142, 430222, 353327, 382293, 184646, 374204, 307641,
    406545, 385930, 371941, 243087, 285322, 48755, 259972, 388823, 78239, 106752, 234796, 265801,
    360206, 285958, 141766, 108250, 271975, 249452, 330851, 204798, 389453, 399527, 122692,
    290795, 217204]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, 1, 1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [108714, 85, 34382, 48461, 157746, 208658, 128466, 107824, 52572, 205429, 270378, 260652, 63128,
    26944, 94839, 150244, 10458, 325, 37645, 66942, 94470, 206, 38953, 163061, 63177, 293740,
    277864, 11018, 333727, 158163, 385129, 139945, 125501, 142032, 45788, 37853, 39219, 150564,
    34493, 260711, 293194, 10924, 199774, 109332, 11900, 39013, 294037, 196108, 409798, 166801,
    94585, 299062, 266581, 61708, 282178, 11988, 206236, 142805, 52902, 30774, 272719, 180811,
    250051, 209465, 2699, 205747, 126139, 294598, 167220, 304894, 374451, 233947, 97039, 149355,
    150805, 193500, 28096, 43922, 40556, 1702, 1315, 130322, 81042, 147448, 72847, 108390, 280461,
    29635, 177357, 82154, 72962, 4056, 270808, 38391, 278146, 102087, 16694, 48629, 50795, 72480,
    196199, 113185, 187630, 334342, 201375, 309195, 209334, 164731, 331543, 208294, 84088, 118413,
    86358, 383560, 392610, 18807, 383725, 19934, 118716, 6931, 331143, 75074, 256662, 191709,
    301041, 418614, 410218, 210159, 328100, 309998, 420552, 297186, 264761, 361098, 418327, 60468,
    424519, 52023, 363572, 314534, 345758, 25188, 318964, 265791, 176735, 148924, 226149, 243111]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 3, 3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [111266, 37517, 38754, 157746, 39275, 279566, 107879, 107824, 66942, 69945, 100819, 64483, 514,
    11484, 94281, 38925, 333727, 27024, 63974, 45206, 39185, 125545, 150564, 163754, 293194,
    150478, 52596, 409798, 293732, 63177, 140305, 294037, 136413, 12040, 150631, 139363, 260966,
    48151, 1539, 287242, 95357, 279590, 28341, 39857, 52902, 29306, 38215, 30843, 201726, 198602,
    97891, 374451, 46608, 61708, 11682, 115923, 293907, 290988, 1587, 158238, 140030, 107957,
    267664, 71083, 1702, 310693, 282415, 117360, 116676, 280883, 103437, 348506, 71649, 340929,
    163109, 81480, 152188, 130270, 270165, 48631, 273090, 338150, 55030, 374607, 29046, 304894,
    4833, 159475, 82719, 31671, 29112, 290100, 30343, 378129, 237224, 84088, 278226, 390573,
    422078, 383725, 207055, 191709, 417196, 210159, 192156, 407224, 58834, 214776, 192338, 370379,
    92503, 146903]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 1, 1) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [69615, 63070, 38754, 108714, 98, 107824, 48461, 34382, 142032, 233536, 52572, 94146, 45206,
    100819, 79586, 63128, 27024, 11018, 260652, 37645, 38925, 38953, 79452, 112085, 150564,
    163061, 26763, 150631, 150478, 11900, 199669, 260711, 206, 293194, 1315, 52902, 97891, 374451,
    293740, 61708, 282176, 11682, 287242, 294037, 260967, 409806, 116379, 140343, 126139, 96863,
    294598, 175990, 31717, 40441, 65710, 142432, 53392, 44658, 49909, 40556, 39857, 223150,
    112960, 38215, 339642, 340655, 371549, 38291, 4056, 270808, 158650, 164238, 131808, 116906,
    84735, 243884, 73718, 233947, 372510, 30343, 86245, 41441, 422078, 6931, 256662, 423722,
    191709, 358352, 154186, 173158, 238181, 411266, 197195, 225511, 134668, 370379, 424519,
    314534, 345758, 25188, 146903, 226179, 351515, 239314]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [111274, 37517, 38754, 208658, 235274, 157746, 142032, 150244, 39275, 270378, 69945, 66942,
    10491, 53431, 514, 27024, 34493, 333727, 94299, 293194, 150564, 125501, 150478, 158163, 39078,
    94470, 127346, 199239, 12040, 227850, 104450, 81220, 166801, 63177, 34955, 48151, 28466,
    140305, 11988, 142805, 199774, 28562, 71083, 150631, 180811, 72847, 229300, 38391, 18082,
    97039, 278234, 103830, 149355, 53392, 129967, 95357, 158238, 28341, 193500, 163820, 35244,
    140030, 229069, 43922, 46703, 38120, 267664, 1702, 163770, 260966, 282415, 147448, 80774,
    38215, 286820, 348506, 340929, 55624, 71766, 158650, 103451, 198602, 270165, 48629, 40907,
    55030, 374607, 167220, 4833, 294872, 197517, 29110, 312655, 85266, 206089, 237224, 84088,
    201428, 17525, 118716, 207055, 331143, 75074, 214500, 41765, 220932, 328100, 360013, 88959,
    326762, 58834, 192338, 203222, 364767, 219751, 386943, 370379, 324625, 424519, 363572, 345758,
    25188, 62955, 243111]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27, 37526, 63070, 34382, 108714, 98, 48461, 85, 63128, 260652, 52610, 94258, 94146, 129739,
    142032, 34493, 43848, 293641, 94839, 68213, 52572, 94366, 38953, 195238, 94470, 69780, 100819,
    37645, 10035, 293740, 78827, 94045, 206, 37651, 26763, 325, 160729, 300238, 279864, 34824,
    94666, 175785, 39219, 27904, 10994, 247672, 220348, 11018, 109417, 42568, 79368, 163359,
    196108, 310693, 39050, 11900, 193484, 199669, 26944, 94376, 1447, 11559, 11311, 290003,
    300290, 260711, 115517, 49909, 150890, 260860, 148695, 95078, 189260, 268072, 176930, 139945,
    260967, 272299, 229267, 320576, 150978, 72794, 79797, 311425, 95484, 150835, 294037, 1435,
    107957, 1826, 95278, 71036, 95671, 49893, 282176, 44662, 206236, 112545, 95638, 198627, 52902,
    300327, 161549, 71684, 166801, 95807, 371549, 116379, 347842, 72480, 304585, 271572, 175990,
    31717, 98300, 95326, 261031, 61708, 80570, 260958, 97326, 125634, 115866, 35244, 291514,
    27534, 112315, 140324, 158296, 70632, 223150, 96212, 81712, 208858, 208879, 147448, 272719,
    82836, 250051, 302519, 71185, 320618, 54305, 2189, 72972, 2227, 50557, 136703, 29801, 142261,
    38382, 72108, 130068, 206604, 302609, 36406, 16694, 40251, 55806, 242376, 138808, 221206,
    153257, 50907, 73583, 304894, 266813, 166391, 167587, 287470, 315053, 300708, 333771, 374451,
    117137, 233947, 226953, 205788, 424241, 299588, 304965, 158006, 189306, 254350, 28535, 62105,
    101103, 199776, 158927, 40556, 407897, 208214, 148722, 266690, 38173, 29452, 80696, 170703,
    222720, 112960, 222743, 29479, 139383, 325774, 13669, 3929, 222629, 261340, 280461, 299452,
    40022, 206503, 50490, 107353, 50529, 210983, 4056, 195300, 136681, 241132, 159144, 270808,
    12488, 50603, 291347, 330799, 301622, 315615, 73125, 180639, 97834, 164565, 248282, 50766,
    143950, 147739, 279382, 116940, 304474, 188359, 102167, 176171, 113185, 170380, 29065, 280145,
    267090, 301972, 282588, 65651, 212386, 151976, 149295, 344075, 309195, 261728, 293530, 211157,
    164731, 186034, 380273, 310295, 84022, 250720, 101488, 271675, 325305, 268823, 237269, 125319,
    41441, 18624, 383572, 313398, 374149, 357971, 19499, 191221, 267358, 359597, 287846, 223900,
    424288, 19934, 126557, 6931, 348399, 423722, 7046, 154026, 154036, 364538, 341783, 358352,
    301041, 106287, 106316, 429547, 405955, 410218, 330055, 207356, 363004, 336233, 47476, 183554,
    414820, 363105, 257110, 154819, 264111, 238181, 51655, 432483, 165908, 241641, 342132, 339969,
    363912, 379659, 430043, 393251, 174300, 422435, 184646, 354343, 60329, 33716, 337702, 156381,
    225511, 345655, 403790, 221884, 403817, 122076, 424519, 52023, 242903, 52078, 318964, 146728,
    319063, 25791, 25805, 401850, 402345, 426440, 93225, 427965, 405256, 298585, 148924, 226149,
    380960, 226179, 351515, 308676]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26684, 63085, 66304, 78784, 260663, 94200, 42578, 34712, 150244, 270, 45206, 180177, 53413,
    27212, 53773, 107093, 10458, 69335, 78897, 208658, 260760, 94401, 104450, 109332, 163061,
    127363, 26732, 293180, 147168, 286885, 67000, 228063, 388268, 112282, 101565, 288043, 95148,
    151002, 289991, 205495, 266581, 53837, 205691, 266544, 28446, 325206, 147402, 317685, 112481,
    229760, 304952, 153493, 161381, 70132, 150805, 28096, 115819, 80604, 28719, 260899, 12097,
    68296, 221454, 101664, 127715, 49774, 198571, 38291, 83018, 12528, 211909, 278146, 48629,
    195437, 300342, 55037, 212079, 286236, 310264, 198755, 17346, 325195, 35785, 126352, 171744,
    19379, 209892, 19876, 224700, 75150, 404412, 363337, 358784, 330119, 286591, 388823, 366816,
    373396, 350806]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 7, 3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [69615, 78798, 9985, 107824, 260663, 34330, 45206, 79586, 69335, 63974, 180191, 293180, 11790,
    70132, 101565, 10050, 147135, 80608, 1413, 288043, 150478, 150581, 1267, 35229, 80444, 1336,
    140343, 262052, 118038, 131921, 65710, 266587, 142165, 46240, 115819, 1676, 44778, 199736,
    161360, 158944, 243313, 221454, 189661, 29510, 193556, 291528, 367342, 261369, 38291, 163948,
    168550, 81480, 195412, 223373, 96845, 195437, 4158, 125265, 17346, 85258, 65262, 86245,
    407840, 341317, 18807, 196914, 311352, 346083, 264134, 363337, 45010, 59618, 405132, 423410,
    374204, 197183, 362041, 193147, 373396, 34201, 350806]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 5, 1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69615, 63085, 100632, 78798, 93954, 9985, 79032, 107824, 42578, 34330, 34712, 279242, 109332,
    79586, 63974, 45206, 236291, 321885, 10050, 180191, 70132, 1267, 35950, 101565, 28096, 150581,
    11790, 325195, 1413, 35229, 67000, 205691, 80444, 112481, 300342, 112282, 266587, 288043,
    115819, 1676, 161360, 1336, 158944, 205671, 243313, 221454, 288059, 136534, 294125, 29510,
    291528, 367342, 279314, 261369, 223277, 272207, 168550, 223388, 29147, 48664, 309232, 407840,
    311352, 224700, 346083, 358522, 320441, 424177, 264134, 363337, 405132, 423408, 197183,
    193147, 286591, 409788]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 7, 1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [66304, 78798, 34330, 69658, 68224, 107824, 270378, 37669, 94200, 150244, 180177, 10458, 481,
    109332, 163061, 208658, 78897, 69335, 260761, 293180, 220379, 79586, 286885, 388268, 199391,
    448, 147168, 35229, 180304, 10924, 39013, 333727, 53837, 193500, 95148, 228063, 385129, 28007,
    10050, 266330, 147135, 150805, 266581, 293876, 142805, 199774, 108382, 199736, 68296, 317685,
    131921, 241011, 153493, 1267, 80608, 142165, 1413, 35101, 28096, 11036, 43922, 127012, 243589,
    254967, 261218, 38326, 278146, 195412, 48629, 195437, 4158, 300342, 196199, 250695, 147816,
    201375, 282247, 309172, 3534, 17346, 153447, 304952, 206089, 208294, 126352, 407840, 393727,
    282948, 18807, 171744, 19445, 209892, 182417, 404255, 405856, 418614, 106364, 224837, 264134,
    45010, 405132, 330119, 388823, 366816, 243111, 329483]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 5, 3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [9937]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9937]
private theorem eq18 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [9962, 63070, 37526, 93910, 26610, 48461, 260652, 78827, 10050, 100819, 43848, 63974, 69734,
    103093, 37651, 268004, 45206, 69769, 161299, 63165, 94401, 205443, 169435, 293740, 26763,
    124487, 34776, 45764, 243499, 10330, 93989, 34764, 10246, 107824, 115467, 271467, 27904,
    179218, 94498, 39219, 70132, 103267, 39304, 240704, 375980, 142730, 293841, 330954, 45750,
    69005, 193361, 728, 79784, 10994, 103199, 45960, 187409, 308890, 11484, 125545, 322447, 10798,
    247672, 95177, 61708, 11682, 320576, 44778, 39857, 95484, 254350, 49909, 44053, 80444, 286163,
    71050, 104476, 282347, 95078, 1267, 294037, 80260, 368302, 169570, 80207, 49119, 112032,
    180304, 300353, 12097, 348605, 160872, 312817, 27766, 35101, 35229, 279285, 163073, 409798,
    29256, 38962, 52902, 127405, 412989, 53700, 80029, 291315, 259242, 136928, 46240, 112568,
    71036, 260886, 49588, 11272, 311068, 236145, 334898, 79665, 1559, 12240, 1435, 199776, 158944,
    129794, 79809, 94666, 310693, 63625, 226511, 287242, 293907, 269900, 28405, 37875, 62105,
    49996, 293876, 54061, 70821, 28334, 11428, 13652, 81200, 320073, 294181, 104876, 242334,
    29697, 239798, 97597, 116387, 287801, 3024, 235311, 272532, 223112, 39899, 130307, 3796,
    45423, 38173, 308900, 114942, 82836, 112960, 180589, 280981, 255885, 161854, 39945, 364390,
    300329, 200133, 46330, 303944, 320618, 255376, 186353, 201600, 71684, 159009, 222629, 400875,
    46351, 270894, 46163, 71766, 280125, 377877, 177357, 361562, 4043, 379773, 180829, 71949,
    128656, 169745, 82417, 159144, 299232, 81480, 270808, 284731, 12488, 72108, 164238, 73125,
    73137, 72197, 304096, 294278, 81673, 198654, 96197, 36113, 392629, 222743, 46784, 142853,
    142873, 29510, 54826, 123567, 13623, 113002, 200976, 200152, 201645, 250299, 96382, 313165,
    68438, 367342, 95807, 340655, 65316, 140165, 317605, 123369, 326516, 226856, 315615, 82491,
    14300, 402659, 241330, 96829, 65042, 40245, 96863, 55806, 65093, 128698, 179498, 97977,
    188472, 84735, 290206, 132011, 4493, 64206, 255804, 45539, 374451, 131225, 303288, 278038,
    140504, 304965, 325305, 16148, 193642, 159543, 243313, 30749, 380106, 112586, 116078, 211607,
    376049, 189661, 81712, 80728, 29479, 81901, 294212, 404020, 107200, 72988, 117454, 136681,
    312895, 350475, 235549, 127004, 72075, 299478, 123675, 110080, 217707, 167361, 170741, 278050,
    131653, 143848, 15085, 117996, 46922, 150082, 290911, 300448, 113151, 131808, 123409, 273403,
    351913, 143369, 73501, 66553, 273409, 138808, 294598, 130846, 117709, 389561, 73718, 187176,
    85684, 273106, 360517, 31286, 116993, 161603, 180711, 159384, 187191, 212343, 72629, 390691,
    151804, 268385, 55170, 63395, 85718, 5560, 236911, 250525, 304894, 30178, 304337, 248640,
    295045, 218071, 140471, 28645, 189891, 166389, 132179, 83714, 313125, 17250, 344093, 38461,
    110258, 66857, 312912, 361658, 48664, 47049, 312167, 226953, 131253, 166452, 205778, 288344,
    250720, 14664, 211033, 304360, 17577, 178806, 147582, 248622, 362203, 270836, 304669, 262303,
    153607, 117982, 54518, 269606, 29764, 46422, 44869, 40179, 40198, 36435, 180853, 340966,
    217995, 341097, 40820, 72341, 270030, 151677, 228260, 284775, 107420, 143935, 220549, 35717,
    164545, 304737, 97834, 97843, 46457, 118038, 223373, 97880, 116940, 281689, 268364, 193617,
    376089, 326651, 250476, 383535, 137304, 291034, 73748, 201270, 180735, 31415, 127122, 371572,
    4577, 43256, 151833, 380026, 365466, 211121, 195330, 41166, 218373, 105738, 312977, 309152,
    151976, 270604]
private theorem eq19c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [273513, 309195, 261728, 17272, 405266, 212400, 281631, 362011, 144317, 212651, 164404, 416294,
    102299, 281696, 143621, 424241, 62446, 123858, 273595, 208553, 139546, 102324, 63798, 260102,
    144528, 5084, 158874, 248073, 132722, 63490, 285461, 220875, 322826, 97203, 112892, 170198,
    239673, 84458, 181353, 83262, 17915, 73445, 65410, 367383, 73845, 4873, 56033, 179615, 35746,
    131181, 181507, 282247, 3534, 187132, 56484, 131286, 31717, 101488, 137594, 187551, 98362,
    105836, 164425, 82773, 159565, 47169, 131437, 30614, 295109, 85929, 431121, 218555, 421542,
    85972, 415906, 381506, 141089, 18286, 218594, 310539, 273825, 290956, 196722, 188605, 400941,
    123956, 144714, 86245, 282884, 5692, 322867, 86358, 244523, 287496, 253806, 343784, 383572,
    237407, 149541, 316580, 197870, 319616, 320491, 344366, 288573, 409674, 63535, 253012, 6014,
    372620, 19045, 427912, 415083, 86675, 417766, 201917, 6182, 249058, 241470, 244733, 422259,
    427585, 271756, 288737, 351196, 237762, 422078, 133776, 332081, 274593, 344772, 142514,
    148277, 332131, 196288, 124123, 139709, 207141, 146141, 409880, 229140, 382744, 251469,
    415390, 263445, 191457, 305965, 323370, 397594, 390416, 426372, 87694, 20425, 358176, 336071,
    118913, 312408, 283298, 306032, 263578, 37003, 285091, 290459, 376417, 405432, 349113, 20756,
    74838, 431521, 269092, 245207, 129236, 20872, 20894, 292659, 248371, 432141, 280959, 369194,
    248410, 176243, 404299, 411324, 191709, 311352, 424332, 403301, 188804, 318223, 405951,
    358352, 331407, 75230, 183041, 312030, 161659, 159770, 433580, 106316, 75251, 402127, 404365,
    417895, 429547, 429448, 418403, 358380, 370857, 390513, 176321, 340590, 183247, 417437,
    119609, 316409, 7451, 271823, 275171, 322124, 258827, 21438, 88609, 37094, 281166, 365978,
    332526, 192065, 21620, 21638, 306442, 283587, 21695, 202857, 58617, 202876, 418870, 21813,
    427854, 275377, 47476, 183554, 402312, 58713, 267494, 361960, 401410, 417948, 58782, 231667,
    406090, 387400, 22099, 346479, 58878, 203042, 385634, 365278, 250005, 403339, 192269, 37155,
    390952, 154819, 192287, 203169, 58988, 264111, 281762, 214776, 264134, 416561, 75677, 166152,
    33200, 372041, 155003, 120048, 371298, 371490, 215008, 407311, 338956, 257196, 178515, 124838,
    215068, 407324, 257216, 183904, 352915, 428953, 357636, 8329, 8343, 264305, 347264, 155112,
    398022, 173465, 245779, 398330, 397837, 385748, 167932, 406207, 89886, 412187, 120532, 76332,
    354560, 167959, 332954, 427927, 414389, 366185, 166897, 128268, 337743, 382193, 411119,
    339966, 264394, 369981, 427050, 363355, 99609, 289335, 238386, 90567, 402908, 194921, 380829,
    23381, 246042, 376773, 240153, 231941, 375718, 210331, 215573, 353229, 231983, 410383, 192828,
    336540, 238459, 169298, 169037, 423332, 59752, 405139, 215666, 318622, 257448, 342318, 77036,
    51735, 410402, 334100, 99665, 44509, 90727, 281870, 413603, 187346, 297374, 379659, 23710,
    278617, 384817, 412816, 422373, 429487, 60120, 203773, 276447, 108667, 106614, 422412, 221814,
    395644, 432856, 328908, 328929, 289625, 292860, 422421, 422435, 225343, 184659, 418303,
    232318, 215998, 423799, 361875, 342432, 418048, 264879, 349744, 387259, 216079, 312592,
    425230, 406264, 62783, 399960, 91416, 265022, 375745, 165927, 24243, 174572, 340328, 24329,
    91553, 204299, 99994, 333247, 361193, 216270, 42074, 180153, 340393, 423838, 363398, 225640,
    310089, 9928, 114785, 385466, 416705, 280039, 174962, 433018, 403817, 134668, 354312, 279518,
    404715, 265417, 92312, 370379, 47940, 42333, 314522, 242903, 325473, 257895, 425764, 403892]
private theorem eq19c450 : m19c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1,
  1) c19c450 = m19c450 := by decide +kernel
private noncomputable def c19c900 : List Nat :=
  [257973, 122111, 232864, 358977, 271940, 254270, 409377, 336978, 157039, 333347, 78379, 42394,
    249404, 359518, 135126, 399460, 78484, 422476, 284428, 204679, 141634, 396584, 427938, 141665,
    278949, 258174, 157140, 25665, 135300, 424750, 373883, 409524, 405606, 315545, 149767, 48043,
    329307, 316985, 269537, 25805, 176735, 285958, 382554, 363664, 321948, 157293, 111189, 269848,
    351613, 363689, 401850, 269567, 139004, 431965, 239167, 175334, 25958, 353578, 122526, 371844,
    303569, 371869, 330851, 233293, 350777, 63003, 382619, 351515, 242775, 377243, 389698, 391139,
    324919, 266128, 100474, 93740, 26282, 388933, 122876, 354919, 26341, 391410, 308757, 260551,
    205213, 258366, 285418, 357698, 61491, 325610, 26465, 355176, 106952, 157611, 329614, 136194,
    384544]
private theorem eq19c900 : m19c450 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0,
  1, 1) c19c900 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  ((c19c0 ++ c19c450) ++ c19c900) = m19 := (fastChain (fastChain eq19c0 eq19c450) eq19c900)
private noncomputable def c20 : List Nat :=
  [267834, 69615, 34330, 63085, 100632, 166768, 98, 9985, 93954, 63128, 10005, 79085, 34382,
    205420, 115391, 42578, 109169, 37623, 26904, 68213, 69780, 127363, 63955, 10023, 43781, 38925,
    279242, 129739, 160729, 42568, 111317, 430, 27053, 94146, 104094, 52572, 112085, 38795, 34712,
    325, 94045, 10189, 206, 104184, 78989, 34921, 293641, 79110, 94366, 115452, 79162, 38953,
    236291, 94258, 277836, 34824, 400347, 69351, 272299, 10533, 199514, 34962, 44579, 42707,
    115853, 10702, 11018, 35908, 150894, 220348, 125690, 161814, 199626, 189260, 64866, 101565,
    321885, 288043, 150478, 205671, 282176, 70791, 71058, 196092, 67000, 95278, 11504, 161360,
    1336, 66395, 70284, 70449, 129520, 97326, 125634, 1103, 1413, 35971, 1447, 80354, 61777,
    161527, 64934, 1065, 11712, 280973, 39175, 70295, 206434, 233619, 217519, 266587, 44662,
    11166, 28535, 39401, 140324, 95671, 3719, 255587, 54008, 109430, 196565, 294255, 45491, 73066,
    130592, 347842, 36552, 113250, 4671, 63771, 83884, 405713, 294708, 309232, 293539, 136433,
    124589, 63291, 101082, 112538, 107957, 44760, 44803, 260860, 271381, 70655, 199669, 149046,
    288059, 148722, 294125, 222720, 12745, 38195, 322537, 104823, 250640, 43973, 104700, 193585,
    44161, 12442, 13064, 151167, 210983, 169926, 247690, 103694, 272207, 212468, 195694, 143176,
    97704, 233732, 73342, 355314, 228272, 116904, 50766, 3085, 97899, 127476, 50907, 16842,
    262082, 72513, 147768, 270419, 267871, 273131, 36530, 170940, 29147, 105783, 47065, 85240,
    175990, 84022, 150858, 1676, 48951, 236419, 29454, 170684, 272719, 142922, 3833, 267711,
    13566, 62202, 281653, 326659, 222786, 211767, 13700, 117398, 194046, 362094, 82891, 68620,
    339661, 280461, 68656, 299452, 13960, 304228, 291528, 294470, 72972, 116373, 200301, 164133,
    206527, 147616, 163561, 67485, 143130, 301622, 40170, 286969, 96699, 130648, 284763, 96730,
    261604, 29981, 180917, 250350, 16682, 109845, 242376, 84708, 102167, 131970, 113207, 161580,
    115100, 159354, 67243, 65549, 3273, 51012, 270956, 113341, 110303, 46635, 83843, 405076,
    271572, 83930, 211157, 85287, 415892, 111939, 426394, 374654, 181905, 288516, 125317, 115198,
    310356, 182479, 323174, 267757, 19947, 148268, 318064, 263604, 380481, 249793, 74995, 423722,
    154026, 224700, 191739, 364538, 362904, 154186, 219255, 256898, 88641, 341830, 264034, 385724,
    392817, 215247, 129055, 225267, 314070, 324276, 247464, 433301, 184094, 398070, 186266,
    285173, 245881, 432483, 245948, 120950, 382257, 33448, 393222, 197331, 184300, 318581, 395425,
    342335, 333039, 184646, 91112, 401582, 204058, 197183, 33716, 399404, 403790, 221884, 325463,
    122076, 160299, 204443, 52168, 386150, 25401, 37330, 252460, 25487, 138949, 327047, 405256,
    37433, 239314]
private theorem eq20 : m19 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 43540, 266306, 126914, 78798, 26880, 26820, 517, 312128, 66888, 49286, 79032, 205380,
    142032, 79924, 198422, 94109, 37645, 94376, 220099, 286003, 109200, 112282, 1263, 222531,
    108424, 270746, 35950, 12265, 998, 16694, 112481, 153257, 196642, 139143, 179114, 158006,
    299314, 291514, 196108, 12002, 123237, 95411, 49951, 101034, 223150, 96212, 40649, 266953,
    14804, 261340, 198200, 13975, 50488, 2189, 64187, 168550, 242337, 164565, 248282, 129212,
    112804, 272943, 61955, 5463, 143411, 14541, 228297, 346293, 132510, 288243, 415049, 341522,
    201933, 63833, 223900, 164914, 255360, 256724, 372011, 231250, 336109, 238128, 363912]
private theorem eq21 : m20 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 43540, 126914, 45157, 107034, 69646, 103014, 301754, 26880, 34638, 27355, 53392, 115366,
    79032, 79452, 147135, 298915, 303760, 101208, 139361, 180191, 293038, 11097, 222531, 101034,
    198422, 158118, 301785, 205510, 28007, 266690, 201184, 262052, 185975, 304474, 212537, 187137,
    337902, 107848, 115923, 80608, 125696, 129947, 123237, 95405, 95411, 71083, 158927, 11776,
    37782, 11461, 5313, 151444, 268263, 151325, 12971, 351646, 38326, 71427, 73105, 147739,
    288203, 140797, 130904, 117806, 61955, 221219, 290100, 346293, 132510, 142453, 255360, 256724,
    372011, 336109, 347386, 216793, 146903]
private theorem eq22 : m20 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [45157, 126914, 114804, 78798, 205380, 220099, 69646, 103014, 26880, 34638, 69929, 53392, 66927,
    198422, 517, 613, 64505, 142032, 247, 79032, 128546, 37645, 266439, 101208, 94376, 38855,
    107849, 298936, 285670, 49430, 95405, 222531, 70375, 11596, 261031, 80590, 299084, 70600,
    71083, 180253, 101034, 223150, 201184, 116875, 262052, 187137, 196642, 79019, 268223, 45223,
    1263, 44033, 12236, 80608, 163826, 196108, 123237, 95411, 49951, 11097, 266485, 68395, 12265,
    11776, 81616, 201558, 344221, 96212, 198200, 261556, 193579, 206458, 125254, 293613, 151325,
    12971, 168550, 294111, 12567, 73105, 327364, 83205, 248276, 112489, 185975, 288203, 299559,
    212537, 301925, 212555, 117766, 130904, 117806, 221219, 153483, 346293, 132510, 337902, 18202,
    142453, 288730, 133834, 344853, 164914, 255360, 256724, 89729, 120372, 129064, 240080, 22897,
    216793]
private theorem eq23 : m20 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 43540, 266306, 60, 107879, 107034, 26820, 94105, 142032, 79452, 233536, 37645, 94376,
    286003, 49286, 147135, 68371, 281584, 49893, 80608, 53392, 180191, 142165, 196108, 158118,
    71083, 277924, 14804, 262052, 16694, 153257, 139143, 158006, 261031, 299314, 115923, 115866,
    72794, 49951, 266485, 998, 301785, 80998, 223150, 266690, 14742, 95717, 114968, 193579, 13975,
    279310, 201184, 301792, 130068, 164565, 147739, 304474, 112804, 130904, 117806, 61955, 5463,
    221219, 310274, 153481, 132510, 337902, 341522, 348173, 255360, 372011, 275098, 231250,
    336109, 238128, 363912, 411266, 418036, 239265, 122692]
private theorem eq24 : m20 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [48100, 69615, 285603, 34330, 69646, 9985, 166768, 34383, 69682, 233536, 68213, 64505, 107879,
    42578, 180191, 115366, 247, 129145, 38925, 52589, 206, 48884, 61579, 295, 340027, 94057,
    205393, 129688, 175725, 107034, 39078, 53392, 26884, 298915, 37586, 69929, 42636, 79144,
    70010, 338053, 38953, 139304, 368870, 358, 293641, 26715, 193409, 70146, 104366, 163754,
    266439, 396005, 147135, 12236, 161316, 293465, 303760, 205612, 10533, 79880, 43741, 312152,
    11018, 94729, 96124, 140106, 11569, 37782, 205510, 11952, 94358, 79019, 217519, 282310, 64866,
    150894, 64884, 266485, 361411, 180253, 28007, 94109, 34999, 161360, 301785, 139361, 45400,
    199668, 129771, 79725, 293889, 79972, 12040, 217603, 157975, 161812, 11596, 247834, 27562,
    103519, 101208, 125696, 158043, 158118, 49957, 1065, 11113, 247812, 280973, 94544, 303892,
    11461, 210721, 46121, 163826, 28685, 1676, 28549, 1336, 158553, 302609, 178760, 44033, 39391,
    44658, 163793, 129947, 112538, 288043, 95405, 44760, 11505, 27960, 29454, 322521, 288151,
    127799, 290151, 38291, 38326, 201184, 66520, 206538, 12552, 223663, 50767, 124746, 108424,
    140797, 4414, 309088, 278234, 69443, 115923, 95498, 48592, 80608, 1587, 11977, 115886, 70503,
    293038, 104753, 71083, 101638, 271381, 11097, 112369, 148722, 111401, 266688, 198499, 38195,
    104700, 12971, 303149, 151180, 43066, 101415, 116373, 187612, 303155, 255736, 351646, 243796,
    299494, 301622, 271409, 200341, 209231, 284763, 327364, 233732, 147739, 304474, 217885,
    281035, 300519, 243905, 83537, 107161, 159354, 65555, 170940, 85701, 187137, 364965, 47065,
    164730, 206758, 337919, 44353, 206861, 136433, 150858, 291506, 299113, 63289, 158138, 95679,
    103391, 49950, 260860, 29306, 64949, 315681, 201558, 195294, 30806, 14866, 52838, 2251,
    201139, 14076, 44218, 28976, 71427, 147616, 400625, 205746, 243670, 206562, 239639, 270915,
    103748, 212468, 162087, 130592, 116842, 362099, 177062, 130648, 84495, 14389, 116875, 142343,
    83155, 239865, 15126, 97788, 196623, 228272, 15162, 29981, 279352, 84597, 115075, 190120,
    97899, 185975, 50846, 189862, 163571, 97988, 84740, 337605, 16842, 212537, 164266, 248968,
    130904, 117806, 151752, 30091, 181003, 181017, 41135, 72653, 198240, 111669, 110303, 83843,
    178203, 15940, 372510, 54695, 211157, 380281, 271675, 208301, 45597, 5021, 164797, 267195,
    158360, 51228, 153015, 340099, 50399, 63255, 152083, 212706, 43342, 326506, 3691, 325322,
    348799, 137779, 247244, 86346, 142453, 288516, 125317, 223816, 417833, 359768, 113981, 320836,
    352315, 223884, 254753, 178554, 188907, 306853, 392817, 306915, 155290, 215276, 433301,
    120590, 398071, 240080, 283969, 412211, 168076, 241695, 378222, 264550, 192752, 366239,
    366246, 386580, 321047, 369444, 249191, 333143, 289633, 193095, 422227, 422751, 289676,
    324494, 289695, 91487, 385827, 184891, 339611, 430121, 314402, 77380, 91649, 361988, 403790,
    78061, 330124, 368149, 370387, 48755, 160329, 49069, 25468, 319939, 135005, 278923, 207837,
    135046, 321613, 259053, 426879, 175495, 64368, 426280, 334588, 43506, 122982, 129126, 399602,
    208085]
private theorem eq25 : m19 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [9937]
private theorem eq26 : m25 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9937]
private theorem eq27 : m25 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [93888, 63128, 27053, 208152, 94425, 34638, 48117, 69727, 66330, 180166, 108720, 94045, 107018,
    150256, 69780, 63955, 69945, 27236, 38934, 94146, 103014, 94183, 103221, 338040, 49509,
    364363, 38876, 163067, 79110, 53594, 272426, 1044, 11712, 35174, 142056, 61781, 68395, 247974,
    11942, 299959, 205582, 303057, 163403, 103694, 43086, 273236, 43667, 129520, 11999, 158255,
    300573, 180322, 67000, 208837, 311097, 235127, 163712, 268499, 39981, 151325, 217777, 45491,
    13960, 12442, 200205, 151167, 371549, 343387, 4058, 272207, 54557, 29854, 111430, 44854,
    73342, 355314, 112489, 50818, 102167, 98006, 164629, 223053, 153457, 149405, 137773, 390393,
    230606, 410984, 385724, 129055, 225267, 314070, 324276, 418035, 24500, 420955, 255399, 433820,
    135752]
private theorem eq28 : m25 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [9937]
private theorem eq29 : m25 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [69615, 45157, 63085, 69646, 52531, 100632, 166768, 285603, 114804, 126914, 9985, 93954, 63128,
    34382, 279242, 310127, 103014, 233536, 68213, 64505, 340027, 34638, 27053, 42578, 43623, 247,
    63955, 38925, 94183, 198422, 127363, 69780, 94146, 26880, 42568, 38795, 107809, 206, 45736,
    69929, 53392, 94045, 129145, 430, 104184, 10189, 325, 26715, 272396, 205595, 115586, 79110,
    400347, 28037, 49334, 139304, 147135, 368870, 10590, 129739, 69874, 189467, 10764, 66927,
    112085, 79019, 66330, 43741, 266439, 161316, 38953, 236389, 79195, 322456, 293641, 303760,
    293465, 109269, 70081, 11018, 11569, 217519, 189262, 49430, 35908, 266485, 161360, 150663,
    35174, 142056, 298936, 129947, 150894, 136609, 3719, 139361, 80322, 39377, 222531, 11712,
    180253, 161812, 11942, 94366, 266587, 28535, 63289, 158118, 11182, 220348, 45263, 124528,
    101034, 70295, 28007, 11653, 94109, 80100, 101208, 163793, 39401, 112538, 293038, 180322,
    11504, 1336, 1044, 37782, 11797, 210721, 129520, 189304, 64866, 12236, 115923, 125696, 11977,
    128735, 124589, 70503, 288043, 61777, 1826, 95405, 49950, 311097, 271381, 11097, 235127,
    205510, 11461, 268263, 217777, 45491, 12442, 67180, 201184, 28976, 103694, 66520, 261107,
    212507, 12195, 282176, 44033, 95498, 80608, 163826, 101082, 300573, 123237, 67000, 140324,
    95671, 260860, 101638, 29306, 68395, 196565, 201558, 268507, 109642, 344221, 29454, 139081,
    81878, 194046, 188329, 3929, 104700, 169193, 151325, 12971, 236496, 189342, 52838, 151167,
    261369, 261241, 40697, 272207, 71427, 147616, 163561, 17786, 73066, 143130, 301622, 103748,
    170755, 40170, 327364, 233732, 116875, 355314, 284853, 279352, 212555, 115100, 248968, 117806,
    113250, 170890, 250680, 187137, 47065, 273236, 261830, 164746, 17601, 131409, 16365, 44353,
    113554, 69443, 48592, 44662, 136433, 1587, 11999, 1447, 27534, 158138, 103391, 71083, 64949,
    148981, 5313, 236419, 148722, 190333, 294125, 170684, 38195, 326659, 117398, 304213, 158502,
    74296, 43973, 166806, 193579, 125254, 28914, 339661, 13960, 158553, 35353, 151180, 294470,
    304253, 164133, 270761, 242337, 103727, 209180, 67484, 294111, 200341, 84404, 286969, 362099,
    130648, 284763, 110101, 14389, 137130, 126101, 117612, 127282, 123383, 97788, 228272, 116904,
    248276, 262052, 16682, 97899, 112489, 185975, 288203, 212014, 72480, 84708, 341020, 212537,
    255763, 267871, 117766, 130904, 36552, 65549, 17007, 407832, 51012, 4632, 170940, 270956,
    17079, 346286, 110303, 364965, 83843, 290100, 153457, 175990, 346293, 132510, 85287, 144445,
    310293, 84004, 337902, 337403, 212437, 65726, 341047, 30456, 139173, 128952, 340074, 294996,
    244190, 5646, 51245, 138877, 5184, 337919, 354974, 153636, 348799, 218629, 137773, 139572,
    18491, 144845, 380332, 295343, 142453, 125317, 407679, 115198, 317937, 56957, 223884, 331105,
    254753, 318064, 338292, 20567, 74995, 360564, 323631, 344853, 408324, 57906, 364538, 255360,
    256724, 167832, 59260, 211309, 155102, 173288, 192482, 385724, 89729, 392817, 324247, 387869,
    247464, 433301, 120590, 184094, 240080, 22897, 76411, 257414, 33448, 197331, 184300, 318581,
    59834, 412842, 422751, 24307, 419076, 24500, 423888, 403790, 420955, 255399, 226002, 160299,
    216793, 160329, 25401, 157051, 403157, 227674, 266078, 426280, 334588, 61510, 398287]
private theorem eq30 : m19 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [267834, 34330, 160729, 220099, 43781, 98, 37623, 27097, 39233, 10005, 180166, 104094, 10533,
    10023, 115391, 157860, 272299, 150478, 161242, 111317, 44579, 109169, 517, 79032, 128546,
    52572, 94376, 94258, 38876, 97326, 11166, 125634, 299084, 12265, 199626, 16842, 72513, 107849,
    35852, 1263, 70791, 71058, 196092, 95411, 44803, 1219, 34962, 1016, 66395, 11776, 299024,
    261556, 13064, 169926, 35663, 73193, 72263, 180917, 299559, 113207, 14469, 66845, 294839,
    267138, 294708, 288516, 310356, 320836, 182479, 154026, 164914, 191739, 371321, 120372,
    339132, 368526, 399405, 325463, 247617]
private theorem eq31 : m30 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [93888, 48117, 34330, 78843, 129688, 180166, 107018, 161242, 94960, 39078, 37586, 94057, 128610,
    150478, 295, 104059, 163754, 38876, 358, 1219, 247834, 299959, 303057, 200167, 43086, 16842,
    278234, 149405, 298915, 52589, 35852, 291506, 299113, 27960, 112369, 11776, 266688, 288151,
    54286, 151083, 14076, 28963, 301793, 206538, 151601, 72263, 84495, 239865, 15126, 29981,
    304474, 211157, 206758, 267195, 212706, 288516, 305981, 263598, 154026, 385711, 178554,
    368526, 418035, 289676, 91649, 156613, 129126]
private theorem eq32 : m30 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [93888, 34401, 43781, 78843, 27097, 160729, 180166, 161242, 98, 39078, 163754, 79032, 26740,
    268043, 94960, 303057, 104059, 94376, 517, 44579, 247834, 45402, 94258, 38876, 1263, 64898,
    299084, 1219, 221991, 151601, 181586, 261484, 376003, 35852, 97326, 125634, 107957, 42872,
    112369, 1016, 11776, 266688, 288151, 54310, 261556, 261181, 291588, 312903, 73193, 72263,
    96730, 180917, 55001, 299559, 170833, 31768, 143726, 98396, 194403, 288516, 182479, 305981,
    263598, 154026, 403420, 385711, 178554, 249108, 339132, 368526, 409098, 418035, 91649, 399405,
    286140, 52111, 34245, 334574]
private theorem eq33 : m30 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [267834, 34330, 160729, 37623, 129688, 115366, 107034, 10533, 111317, 157860, 396005, 115452,
    10023, 39078, 298915, 163754, 205393, 104059, 94960, 150478, 79032, 301754, 180191, 38876,
    125634, 70791, 301785, 66395, 217603, 199626, 11610, 266688, 16842, 71058, 34962, 11776,
    288151, 151083, 44161, 44218, 38326, 243796, 211895, 72263, 96730, 15126, 29981, 147739,
    304474, 294839, 288516, 310356, 395110, 320836, 182479, 263598, 154026, 346906, 178554, 52111,
    25487]
private theorem eq34 : m30 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [267834, 27, 93950, 43540, 34330, 9985, 63128, 107879, 180191, 26904, 129688, 115366, 69780,
    107034, 247, 38925, 301754, 34921, 94105, 37623, 69682, 233536, 129739, 160729, 42568, 293641,
    298915, 26820, 27024, 94390, 10189, 94366, 10906, 298951, 79452, 43882, 27355, 10256, 327114,
    64583, 300238, 27053, 78873, 10533, 147135, 94281, 10702, 175733, 139361, 268072, 43836,
    300290, 270394, 53392, 189260, 1103, 189279, 220130, 70295, 229267, 150894, 220348, 255597,
    129860, 335501, 301785, 66395, 293992, 37782, 27562, 52918, 351557, 115886, 150478, 54008,
    107848, 79725, 180322, 104562, 280973, 68371, 103519, 71083, 299126, 44803, 161360, 293948,
    53788, 80608, 142165, 35202, 266639, 129947, 140106, 112545, 161527, 158927, 158650, 164730,
    299314, 261021, 1587, 1447, 80354, 63289, 39401, 101082, 998, 13464, 288059, 322521, 208858,
    233619, 81987, 201184, 247690, 83045, 152188, 243670, 201726, 239639, 130770, 84740, 150108,
    14482, 15814, 85240, 171025, 372510, 132510, 85287, 206758, 115923, 163793, 1617, 291514,
    101103, 140324, 11504, 271381, 142997, 196565, 80998, 255549, 236419, 127038, 109642, 220786,
    112619, 12694, 198499, 38215, 72807, 222786, 185821, 158458, 299366, 193556, 223183, 194046,
    193579, 325027, 71796, 13960, 35353, 96453, 101423, 116379, 351646, 163167, 162077, 38326,
    103694, 222868, 205746, 211895, 301622, 302609, 12594, 31092, 273666, 16660, 147739, 262362,
    97899, 223400, 304474, 127476, 281035, 16842, 212537, 115100, 140438, 30037, 61955, 15405,
    56402, 197665, 4671, 159475, 164667, 320099, 14605, 55284, 30314, 190484, 46635, 368899,
    109944, 212637, 62408, 271572, 85258, 84022, 65710, 337902, 271675, 48683, 95498, 48592,
    136433, 1676, 44760, 95679, 64934, 29306, 211584, 170684, 222720, 97438, 28622, 117398,
    123612, 163850, 223236, 28914, 63353, 206503, 116325, 158553, 163125, 52838, 279310, 38291,
    222054, 272634, 125731, 200313, 67485, 123689, 240576, 291363, 127458, 4158, 221206, 83516,
    3187, 107161, 130904, 3209, 15485, 221219, 72655, 151869, 301962, 55224, 193785, 319493,
    143477, 309038, 84993, 83711, 295071, 313002, 82719, 109031, 170522, 3470, 229777, 152747,
    98157, 15676, 149295, 229807, 152796, 18048, 261759, 85131, 164369, 83843, 178201, 290100,
    30343, 54695, 153481, 380281, 14646, 55429, 65726, 253560, 303322, 343473, 400966, 322043,
    369390, 125319, 5727, 18624, 382945, 313302, 422253, 395110, 359768, 390573, 323174, 267757,
    369177, 305745, 20037, 332117, 188784, 196914, 358212, 154026, 346906, 372011, 191864, 422903,
    183124, 354084, 323788, 408126, 263795, 21247, 306389, 194811, 115312, 369859, 187287, 421712,
    400483, 165175, 375605, 307026, 238181, 297221, 215542, 412211, 279962, 241695, 405132, 8794,
    192666, 155611, 219480, 301177, 416684, 376811, 307350, 430041, 193028, 433528, 301189,
    353327, 384721, 384976, 339394, 318748, 292870, 276572, 411266, 204033, 204058, 289633,
    219551, 208595, 297661, 422751, 403790, 232740, 358938, 303530, 321929, 370387, 336945, 48755,
    433820, 92503, 286607, 265586, 25487, 278923, 138334, 326309, 252556, 216970, 234796, 25701,
    217026, 356581, 350134, 135476, 93129, 375839, 397429, 395526, 204773, 325548, 146903, 34201,
    122692, 233355, 426280, 205121]
private theorem eq35 : m19 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [93895, 69615, 166768, 98, 93954, 38754, 60, 34382, 104094, 52572, 94258, 109169, 68213, 236291,
    93929, 10005, 94045, 272299, 11018, 104184, 94146, 112085, 139869, 266485, 38953, 79586,
    12236, 206, 199514, 1413, 74273, 115853, 248571, 96114, 288043, 39175, 28007, 50907, 294708,
    299588, 10023, 205596, 150631, 1336, 129769, 114968, 14804, 206434, 140343, 48536, 103748,
    300519, 405713, 175990, 35908, 266587, 282176, 70791, 124589, 35971, 107957, 115819, 208763,
    1208, 1315, 3719, 70655, 1065, 223150, 148722, 38195, 104823, 281653, 277924, 371549, 2251,
    71862, 164133, 206519, 301792, 272207, 73066, 116906, 250350, 16682, 188359, 102167, 112804,
    337601, 310274, 405076, 83930, 30412, 41441, 423722, 154186, 346083, 386778, 282149, 398971,
    238128, 102743, 413670, 388647, 410481, 204016, 325463, 380960, 226296]
private theorem eq36 : m35 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9937]
private theorem eq37 : m35 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [69615, 126914, 69646, 93954, 166768, 115391, 129696, 63955, 68213, 34382, 10005, 42578, 142056,
    161316, 10023, 79019, 94427, 236291, 127363, 430, 396005, 291005, 94960, 109169, 52572, 94146,
    11018, 11461, 163754, 303760, 26880, 38953, 266485, 28007, 112085, 104059, 12236, 96124,
    11097, 131970, 38795, 70791, 1044, 129771, 50907, 140797, 35908, 266587, 282176, 44033,
    124589, 293038, 300573, 158118, 103391, 49957, 1315, 235127, 247812, 266690, 255736, 44218,
    209598, 103748, 102167, 85666, 300519, 267871, 117806, 364965, 294708, 189306, 64866, 125696,
    125634, 288043, 107957, 61777, 95405, 104753, 3719, 1336, 1065, 11113, 148981, 148722, 104823,
    211767, 206434, 43973, 30879, 268263, 151325, 12971, 43066, 109533, 54455, 164133, 206519,
    272207, 71427, 147616, 73066, 116906, 250346, 16682, 185975, 84708, 337605, 262082, 164266,
    117060, 3273, 170940, 280419, 187137, 110303, 47065, 175990, 115198, 182479, 254753, 219255,
    336109, 256898, 358641, 193095, 385816, 289676, 325463, 160329, 52168, 37330, 426879, 298585]
private theorem eq38 : m35 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9937]
private theorem eq39 : m35 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [111266, 93895, 34330, 48162, 69658, 27024, 27071, 103093, 64454, 104184, 27237, 63177, 39078,
    180177, 63167, 205441, 10244, 69990, 10491, 136228, 125501, 199391, 100663, 100846, 45788,
    243499, 48151, 64677, 61678, 69874, 34764, 69929, 514, 94299, 481, 44557, 10357, 293180,
    129748, 193431, 287327, 186669, 79497, 335501, 199514, 208167, 248592, 27432, 37961, 260769,
    351557, 68364, 281559, 272382, 10974, 103360, 330958, 28173, 37769, 49329, 794, 95052, 11314,
    80469, 355273, 284647, 268152, 158024, 221991, 259166, 198323, 28007, 129769, 260966, 286073,
    109417, 255615, 124893, 52596, 95025, 198479, 988, 1045, 1065, 35101, 279590, 193456, 209419,
    163820, 140030, 35908, 35080, 150782, 104613, 95484, 266631, 35231, 96114, 39401, 111843,
    158139, 28587, 70582, 140305, 299113, 140324, 208247, 272035, 129527, 1101, 44049, 48918,
    1625, 1208, 95546, 293948, 71088, 377862, 70877, 48616, 199736, 163770, 38089, 63323, 44801,
    127401, 13441, 130346, 243143, 147293, 2471, 101138, 1937, 165841, 348506, 81200, 236099,
    71722, 294212, 340929, 243732, 282438, 80848, 103451, 73137, 46267, 272684, 68548, 180407,
    196564, 85602, 38173, 228156, 112619, 208858, 209032, 211738, 81780, 236468, 261516, 211077,
    71129, 71141, 72827, 101734, 311108, 13644, 302519, 81220, 13719, 14791, 272726, 1984, 14829,
    300587, 223236, 163109, 81305, 151502, 272827, 14200, 29801, 136992, 101869, 82419, 286867,
    256052, 291568, 123689, 73125, 82491, 142316, 130275, 136628, 95689, 96153, 39897, 255663,
    117360, 130127, 109664, 29452, 271544, 304168, 142906, 142925, 14742, 281653, 95717, 378052,
    280905, 277926, 169908, 254967, 178938, 71766, 28976, 304048, 54561, 317605, 50597, 143109,
    272502, 83058, 73235, 14362, 270138, 44248, 221387, 389140, 142348, 97728, 249587, 340911,
    364429, 102130, 73445, 15213, 96845, 40907, 65089, 130770, 74441, 299561, 181402, 50818,
    101469, 105493, 67535, 304337, 67059, 189890, 46560, 304536, 300700, 96973, 148789, 98157,
    256108, 230048, 46608, 18082, 15835, 29110, 312655, 290044, 212667, 85266, 190284, 54694,
    152920, 31751, 137543, 273595, 62486, 17533, 67612, 259287, 158360, 68790, 128952, 153571,
    30663, 16365, 84243, 85574, 247225, 186078, 250136, 14735, 96249, 39918, 142853, 151267,
    81891, 136978, 129483, 40731, 30996, 341079, 73066, 272872, 124966, 316688, 239635, 212178,
    73183, 44871, 40198, 291019, 212199, 84458, 152268, 167130, 46901, 176077, 290828, 72341,
    179089, 17901, 294567, 163465, 197643, 304452, 262052, 48631, 96829, 273090, 137232, 73472,
    56364, 102178, 376089, 126222, 82653, 4747, 248640, 102216, 3347, 31542, 206055, 28645,
    267896, 159474, 309152, 67567, 147504, 304583, 144237, 294898, 282247, 309172, 41207, 144300,
    105142, 178203, 17335, 312167, 17346, 102247, 83884, 56476, 241011, 131249, 132557, 237192,
    256008, 288348, 288243, 140523, 56167, 85366, 55482, 237224, 84088, 30422, 278234, 331339,
    327353, 17577, 382981, 302557, 63798, 171252, 235509, 152052, 5074, 193826, 43297, 46230,
    233968, 105247, 348739, 354844, 330001, 325660, 250151, 170755, 85616, 355314, 187160, 303270,
    302632, 270165, 127318, 402659, 125867, 279909, 66553, 131026, 218067, 364443, 66619, 313002,
    273222, 201375, 15676, 149281, 83794, 14574, 83817, 113410, 167257, 56087, 343879, 236937,
    132406, 199924, 140504, 83930, 153483, 14664, 319364, 16047, 291723, 317722, 48681, 261845,
    62526, 248622, 356710, 316728, 3691, 74251, 317858, 85949, 402674, 190632, 305097, 351105]
private theorem eq40c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [118207, 309279, 250822, 305123, 381506, 381549, 125301, 137746, 295175, 190720, 400941, 132904,
    331749, 150152, 137814, 295296, 273941, 190803, 132994, 319591, 388333, 273980, 149489,
    391597, 391621, 56571, 41426, 5692, 56629, 393727, 86374, 124007, 404936, 182087, 56668,
    335807, 335809, 404101, 145041, 148021, 5800, 237442, 247293, 251025, 239998, 108512, 86862,
    32149, 106132, 133512, 142480, 404201, 268999, 6416, 295728, 416367, 367487, 133597, 115241,
    211229, 138029, 398298, 309581, 237762, 398754, 421403, 223879, 416853, 396870, 334963,
    427784, 416766, 19951, 431325, 213773, 407987, 408798, 211242, 118657, 57412, 20023, 202385,
    207055, 242871, 401152, 20096, 260124, 227893, 230761, 142542, 32434, 146083, 419992, 329721,
    249684, 138918, 245084, 251491, 87549, 263445, 213982, 392302, 372287, 421922, 416386, 220636,
    20365, 422592, 172069, 365899, 296174, 287578, 20511, 274799, 224313, 422617, 420338, 377855,
    263578, 32609, 20718, 263598, 327827, 389951, 153804, 199311, 20808, 306111, 296321, 196886,
    310990, 235812, 391478, 291083, 74995, 228564, 341682, 422628, 57845, 309773, 418380, 430380,
    343942, 384572, 427822, 402209, 311354, 407153, 154130, 183041, 408924, 352705, 343992,
    293340, 236210, 362956, 183124, 255192, 344007, 406595, 405970, 37105, 334276, 159807, 165063,
    275310, 168982, 414276, 433170, 88745, 166540, 410206, 214500, 345176, 41765, 283543, 391776,
    287145, 210173, 106350, 418870, 88910, 416558, 427854, 33040, 159903, 363105, 356050, 214669,
    406055, 368762, 421696, 22085, 58834, 421712, 275475, 306604, 291914, 89154, 89174, 192338,
    176419, 214845, 346413, 173168, 422661, 245686, 194835, 108115, 259325, 59155, 340213, 306768,
    394772, 275814, 257186, 275827, 59199, 296962, 384001, 59357, 148387, 321596, 225699, 265155,
    51810, 421497, 307888, 48736, 420780, 169319, 385877, 121802, 232637, 342526, 124275, 141474,
    265262, 412414, 238610, 156831, 401757, 397312, 342641, 188022, 241825, 363533, 326240,
    219751, 384320, 225908, 278813, 265402, 373681, 324625, 25124, 216728, 278876, 126808, 298094,
    257915, 232792, 253492, 257975, 430225, 217003, 333430, 157170, 92927, 175226, 359136, 360206,
    185457, 409524, 102923, 48043, 100273, 330708, 351551, 61151, 350119, 157323, 298426, 286633,
    165793, 252614, 422180, 135556, 298523, 48062, 359555, 249444, 419146, 384455, 217174, 325566,
    277558, 330935, 350187, 48072, 175465, 380978, 243111, 204997, 277642, 279127, 355143, 66264,
    363769, 26224, 236022, 26265, 26341, 337135, 78579, 302950, 331303, 359668, 26513, 37493,
    42500, 399602, 93815, 106952, 239520]
private theorem eq40c450 : m40c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [9937]
private theorem eq41 : m40 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [9937]
private theorem eq42 : m40 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9937]
private theorem eq43 : m40 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9937]
private theorem eq44 : m40 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,1,3) (0,1,1) R10.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq17
    sp17
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,2,5) (-2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,2,5) (-2,-1,-1) (0,1,1) R10.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,7,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,5,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,7,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,5,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,3,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,3,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,1,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,3,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,1,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,1,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,7,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,5,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,7,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,5,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,3,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,3,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,1,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,3,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,2,5) (-8,1,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,1,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,2,5) (-2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,-1,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,-3,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,-1,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,2,5) (-4,-3,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq44
    sp44
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,2,5) (-2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo8.R10.NegX
