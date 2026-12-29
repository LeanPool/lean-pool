/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R10Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R10.NegX
/-- Packed bitset 0 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask0 : Nat := sunMask% [
  "f00f04ffaf26f19f35f22f26fffffff22ff6f42f15fc0faff11f15f0ff04f04f0cfffffff80f04ff8f8cff",
  "ffffffcf44faafaef66f6ff8ff8cffcf8cf9dfbdf8ff8cfaefaffaefaffeefbffccfaffbffbff8ff8cf8cf",
  "ccfffffff8cffcffcf8cf9cf8dffff8dfaefeefaefaef00f04ff8f8cf59f35f11ff5ffaf0ff62f26f51f15",
  "f62f2ff11f15f2ff04f00f24f12ff4f82fffff0f16f10f05ff0f84ffbfbff22f2ef20f4fff8f8ff19f7ff0",
  "0f0ff2af2ff22f2ff40f1ff4ff2ff11f1ff0ff0ff00f0ff02f0ff82f0fff0f0ff54f6fff0f0ff22f2ff2af",
  "fff28f44ff8f5cf39f75f69f44f2af4ffffffff68f5ffe8f6ff3bf5ffffffff6af64ffafccfaff44ffff4f",
  "f38f4dfffffff2bf66fffffff56ff4fffffef5ffffff6ff4f7efffff6ffff76g10/5fff7fdfffcg13/d6ff",
  "4ff6ff4f56ff5ffeff6f77g10/27f26ff2f26f3bf37g13/22f36feefbffffffff3ff37f6ff6ff22f36f22f",
  "26fa2ffefffffff32f27ff2f26fffffffaafaff40ff4ff2f04f59f75f48f04fffffff62f26f40f1dff0fff",
  "f51f15f6fff6f40f04f43f04fc8f05ff2f26f74f07ff2f26f62ff6f62f2efc7fcfff4f44fddfffff4f4ffe",
  "efcffe6f66ff4f55fc4f6ffd5f77fcff46fc4f44fc6f44fcdf4fff5f55fd4f45ff4f44fe6f66fe7f7ef44f",
  "4fff0f0ff59f3ff48f0ffeaf0ff6af2ffffffff40f2ffd1f3fffff4ff44f0ff42f0fffffffff0f0ff5ff5f",
  "ff1f1ff6ef6ff62f2ff0fff4ff4f4ff59f35f04f05f2ff0ff23f26f40f15f40f2ff11f15f0fff4f11f15f0",
  "2f04f80f04fffffff10f45ff8f14f22f27f22f2ff10f04ff0f04f19f75f40ff4f2af2ff22f26f44f55ffff",
  "2ff1ff15f4ff04f02f14fffffffc4f4cff0f04ff2f05ff1f15f22f26f32f2ef00f1fff6f5ff9fffff80f1f",
  "f2af5ff3ff3ffffffff48fbff99fbfffff1ff08ffff0fffff8ff9fff8f1ff10f1fff0g10/66ffff08f04ff",
  "fffff19f3df08f04fffffff2aff6f48f15f4cf6ffffffff0ff14f09f06f0af04f88f04fffffff1afc5ff8f",
  "04f2af26f3bf2efc4f44ffcf44fddff5fc4f44feef5fffffffff4ff5ffff6ffffffffdfff5fc4fc4fc6fc5",
  "fc4f44ff4f45fd4f4dff4f44ff6f66fffffff00f4cff0f05f1ff75f08f06f2af0ff22f36f40f15f40f2ff1",
  "1f9ff8ff8cf00f84f02f24ffffffff0f04ffff05ff1f04f26f26fa3f6ff64f8fff4f84f5ffb5f44f84f6ef",
  "8ff6ffa6f4ffd5f44faff55f95fdff8ff44f86fc6f84fccf84ff5f84ff4fa7ff4f84ff6fa6f66faeg11/4f",
  "1ff35f0ff1ff2ff0ff2ff27f4fff5f4ff3ff1ff95f0ff0ff1ff1df0ff04f8ff04ffff04f1ff05ffff04f2f",
  "ff6f2ffbef33f35ffbf9df3bf35fffffff3bf5ff3ff77f73f35f73f3ffbbf9dfbff15f77fd5f33f15fb3f1",
  "5ff7f55f33f15ff3f15fbbf37g14/4ff5f5ff75f4cf44f6ff6ffeefeefccfddf44ffff77fffffff66g13/c",
  "4f4ffffff6f75f55ff4f54f66f66f76f6ef11f15ff1f15f19fb5f1ff17g13/51f55f51f3ff13f15f5ff55f",
  "17f1fff3f15f91f15ffff95f99f9dff3f37f33f37f33f7g110/00f86ff2fa6f99fbff11ff7faaf8ff22fa6",
  "f44fd7f51ffff13fd7f8ff9ef00f86f12f8ff88f86ff5fc6f10f87ff4fcff22fa6f22faeg108/"]

/-- Packed bitset 1 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask1 : Nat := sunMask% [
  "f00f04ff2f26f19f35f22f26fffffff22ff6f42f15f40faff11f15f0ff04f04f0cfffffff80f04ff8f8cff",
  "ffffffcf44faafaef66f6ff8ff8cffcf8cf9dfbdf8ff8cfaefaffaefaffeefbffccfaffbffbff8ff8cf8cf",
  "ccfffffff8cffcffcf8cf9cf8dffff8dfaefeefaefaef00f04ff8f8cf59f35f11ff5ffaf0ff62f26f51f15",
  "f62f2ff11f15f2ff04f00f24f12ff4f82fffff0f16f10f05ff0f84ffbfbff22f2ef20f4fff8f8ff19f7ff0",
  "0f0ff2af2ff22f2ff40f1ff4ff2ff11f1ff0ff0ff00f0ff02f0ff82f0fff0f0ff54f6fff0f0ff22f2ff2af",
  "fff28f44ff8f5cf39f75f69f44f2af4ffffffff68f5ff68f6ff3bf5ffffffff6af64ffafccfaff44ffff4f",
  "f38f4dfffffff2bf66fffffff56ff4fffffef5ffffff6ff4f7efffff6ffff76g10/5fff7fdfffcg13/d6ff",
  "4ff6ff4f56ff5ffeff6f77g10/27f26ff2f26f3bf37g13/22f36feefbffffffff3ff37f6ff6ff22f36f22f",
  "26fa2ffefffffff32f27ff2f26fffffffaafaff40ff4ff2f04f59f75f40f04fffffff62f26f40f1dff0fff",
  "f51f15f6fff6f40f04f43f04fc8f05ff2f26f74f07ff2f26f62ff6f62f2efc7fcfff4f44fddfffff4f4ffe",
  "efcffe6f66ff4f55fc4f6ffd5f77fcff46fc4f44fc6f44fcdf4fff5f55fd4f45ff4f44fe6f66fe7f7ef44f",
  "4fff0f0ff59f3ff40f0ff6af0ff62f2ffffffff40f2ff51f3fffff4ff44f0ff42f0fffffffff0f0ff5ff5f",
  "ff1f1ff6ef6ff62f2ff0fff4ff4f4ff59f35f04f05f2ff0ff23f26f40f15f40f2ff11f15f0fff4f11f15f0",
  "2f04f80f04fffffff10f45ff8f14f22f27f22f2ff10f04ff0f04f19f75f40ff4f2af2ff22f26f44f55ffff",
  "2ff1ff15f4ff04f02f14fffffffc4f4cff0f04ff2f05ff1f15f22f26f32f2ef00f1fff6f5ff1fffff00f1f",
  "f2af5ff3ff3ffffffff40fbff99fbfffff1ff00ffff0fffff8ff9fff8f1ff10f1fff0g10/66ffff08f04ff",
  "fffff19f3df08f04fffffff2aff6f48f15f4cf6ffffffff0ff14f09f06f0af04f88f04fffffff1afc5ff8f",
  "04f2af26f3bf2efc4f44ff4f44fddff5fc4f44feef5fffffffff4ff5ffff6ffffffffdfff5fc4fc4fc6fc5",
  "fc4f44ff4f45fd4f4dff4f44ff6f66fffffff00f4cff0f05f1ff75f00f06f2af0ff22f36f40f15f40f2ff1",
  "1f9ff8ff8cf00f84f02f24ffffffff0f04ffff05ff1f04f26f26f23f6ff64f8fff4f84f5ffb5f44f84f6ef",
  "8ff6ffa6f4ffd5f44faff55f95fdff8ff44f86f46f84fccf84ff5f84ff4fa7ff4f84ff6fa6f66faeg11/4f",
  "1ff35f0ff1ff2ff0ff2ff27f4fff5f4ff3ff1ff95f0ff0ff1ff1df0ff04f8ff04ffff04f1ff05ffff04f2f",
  "ff6f2ffbef33f35ffbf9df3bf35fffffff3bf5ff3ff77f73f35f73f3ffbbf9df3ff15f77fd5f33f15fb3f1",
  "5ff7f55f33f15ff3f15f3bf37g14/4ff5f5ff75f44f44f6ff6ffeefeefccfddf44ffff77fffffff66g13/c",
  "4f4ffffff6f75f55ff4f54f66f66f76f6ef11f15ff1f15f19fb5f1ff17g13/51f55f51f3ff13f15f5ff55f",
  "17f1fff3f15f91f15ffff95f99f9dff3f37f33f37f33f7g110/00f86ff2fa6f99fbff11ff7faaf8ff22fa6",
  "f44fd7f51ffff13fd7f0ff9ef00f86f12f8ff88f86ff5fc6f10f87ff4fcff22fa6f22faeg108/"]

/-- Packed bitset 2 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask2 : Nat := sunMask% [
  "feff36ffffffff9f35ff2ff6ffffffffbff7fcbfbfffffbfff3ffffffffefc4f7cfffffffe4f7dff8fbdg2",
  "0/7f7g117/dg11/dg10/efffffdg17/efffffdg18/bg17/bg23/9f7fffff3fffbfbfffbfbfffdfdfffffbf",
  "fffffff5ff1g11/bfffff3fff1f9fff5f7g15/bg14/dfffff7fffffdg47/dfffffdg31/7fff7g17/5ffeg2",
  "8/dg18/6ffdff7ff7g13/77g10/6ffffffff36ffff7g14/6af36feffbg11/37ffffeffeaffeffffbffeag1",
  "1/afa7g14/bfaffffff6ff6f94ffff75ffcfbg11/3eg14/7fb7fffffffc5f9ffdffbcfeff3fffefbfff5f5",
  "fffffffff6fffffefbeffffffffcff4ffdfffffeg10/eeff6ffdffdg11/7fcfff6fccff4fffffffeffffff",
  "fff5ffeg10/eeffffffffeffff7g11/7fffff7fffffffffef6g11/6fff7f7fffff5fff4f4g15/6fefffff5",
  "fffffffffefefff6f7g23/a7fffffff6bfffffbfffffff2fff7ff7fefff6ff3f37ffffbffebfeeg10/6fff",
  "fffff7fff7ffaf2ff7ffb7ffffffffbff7ffaff6ffffaff6afa6feg14/bffefffeffbff7g14/efffffafa7",
  "fffffff6afa6g10/bfff7f5fffffffff7f3fffffdg17/bfffbfbfffffffffbg13/9fffffffffdf9g41/bdf",
  "ffffffefffefeffbfffffeffffffffeffbeffffcefdffbcfeffag11/cdfffffffeffaeffffaffefffeffef",
  "eefffff7g20/dg28/dg12/6fe7ff7f5fffffffffefe6g14/7fag11/affffffff6ffbffcffbdg13/cffdffd",
  "7f8dg31/67fafff7g11/cffffffffdffcfffffefefffffeeg22/eg12/dffdfddffffcfffdg13/eeg17/eg1",
  "9/7ff6g11/3ffffffffeffag11/befeff6effffafffffaffffffff6fffefffffeffff3fffbfbdffff7ffff",
  "fffffbfffffff77ffbfbdffffbfffbfbfffff37fffffdg14/7g17/bfbg15/7fffffff7dg14/effeg14/7g2",
  "3/4f7fffffffff5f7dffffffff6ffeffef7eg10/9dffdfbdg20/9ffdffffffffbfbffdffffffff9ffffffd",
  "ff9f9fffffbdffbfbg131/beffaff6ffbfbfffffffffbf8fffbfa6fcffdfffffffffbff7feffbeffffa6fd",
  "ffbfffaf8effffffffef9ffffffff6fff6ffefaeg108/"]

/-- Packed bitset 3 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask3 : Nat := sunMask% [
  "feg35/cg186/dg11/dg16/dg84/dg11/bg11/dfdg14/dffdg17/7fff3fdfff5f7g15/bg137/eg28/dg18/6",
  "fffff7g28/effffffff3g20/efffffeffbg11/3fffffefffbg11/eg11/ag19/eg11/dg39/7g13/dffdffff",
  "ffff7fffefffff5f5g257/eg23/efff7g37/6g15/af2fffffbg15/efffffffbffffffffeg14/bffeg24/ef",
  "ffffefag23/bfff7f5fffffffff7g29/bfbfffffffffbg13/dfffffffffdf9g59/bg23/dg23/dg20/effff",
  "ffefeg27/dg28/dg18/7f5g27/7g13/effffffffeffbffcffbg21/7f9g39/7g11/cg11/cfffffffeg45/df",
  "dfffffcfffdg52/7ff7g11/7ffffffffeffag17/6fffffag29/3fffffbfffff7g17/7fffffbg11/bfffff3",
  "g21/7g101/6g11/5g17/eg13/bfffffbg21/9g16/dffffffffbfffffffff9f9fffffffffbg133/bfffafff",
  "ffffbfffffffffbfafffffbffcffdfffffffffbffffeffbfffffbfffffffffefcfffffffffef9g15/efag1",
  "09/"]

/-- Packed bitset 4 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask4 : Nat := sunMask% [
  "ffffbeffffffff9f3dffaffeffffffffbg13/bg12/eff4ffcffffffff4f7fff8fbdg20/7f7g146/dg84/bf",
  "ffffffbfffbfffffffbg11/bg11/bg17/7fff3fbfff7f7g30/dg59/dg62/eg28/dg18/7g23/7g19/7eg20/",
  "affeffffbg11/3fffffefffeffeg20/bg17/bffffffffeff6f9effff7dffffbg11/3eg14/7fbg14/dg12/e",
  "fbfff5f5fffffffff7g17/dffcffdfffffeg11/effefffffdg13/dfffeffeffeg17/dffeg151/affffffff",
  "7bg13/bfff7ffffffffeff7f3fffffffffbg13/6ffffffff7ffffffaf2g15/bfffffaffeffffbff7ffbg17",
  "/bffffffeffbg17/efffffefafffffffffbfbg11/bfff7f5g35/bfffbfbfffffffffbg13/dfffffffffdf9",
  "g86/dfffdffffeg11/cdg23/effefeeg55/dg12/efefff7f5g27/7feg11/ag11/bffdffbg14/dffdfff7f8",
  "g32/77fbfff7g11/cffffffffdffefffffffeg42/dffdfdfffffdfffdg32/eg34/3g11/ag12/effff6ffff",
  "fafffffaffffffff7g14/3fffffbdffff7g23/bdffffbfffffbfffff3ffffffdg34/bg15/7ffffffffdg32",
  "/7g23/7f7fffffffff5f7g17/7g11/bdg26/9ffdffffffffbfbg11/dffffffdff9f9fffffbdffbfbg131/b",
  "efffffeffffbg11/bfffffbefdffdg17/beffffbeg10/9g11/9g17/bg109/"]

/-- Packed bitset 5 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask5 : Nat := sunMask% [
  "fcffffffff7fffffbfffff7g14/cff3ffcffbfffff3ffcffbffdff3g11/7fffffbg11/7ffffffffeff7ff8",
  "ffffffdfdfffdfbffbffcffaffaffaffbffeffbffcffaffbffbff8ffaff9dfdffffffff8dfffffdf8fffdg",
  "16/affaff19fffff9f9fffffbff13fffffbf3ff63fbff59f1ff63f2ff33f3ff2ff3ff33f3ff5fffff8bfff",
  "ffbf3fff3fffff7fcffffffffa3f2ff75g11/dg10/3ff3ffffffff71f1ffdffbff33f3ff5ff3ffffffff5f",
  "f7ffd3f5fff3f9fff5fffff7f5g15/dfffffdg28/7dfffffdg16/7g24/dg41/7g34/dg18/7fffff7fffff7",
  "g22/2ffffffff3g20/abfbffeffbffffffff3ff3ff6ff6ff3bf3ff7ff7ffag12/bfffffff6ffffffffabfa",
  "ff55fffffff5fffdffff5df5ffffffff6fffff55f5fff5fffff7f7ff6fffff5ffdffdg12/7f7fff5fffff7",
  "f7ffffffffeff7g225/df7fffffffff5f6fffff2fff3fffff9fbfff9fafff7fbg17/7g15/1fffffff7g14/",
  "b3fffffbfbfffffffff3ffff2bf2ffffffff67fffffff2ffbffbff6fffff73f3g15/3f2fff3fffff7f7fff",
  "fffffbbfaff09fffffff5ffffffff91ffff2bf7ff7g17/bbfbfffff3ff39ffff4fffff9ffdg15/7g11/7ff",
  "ffdg14/bffdffdg17/bffdffeffffffffdffbfffff9ffffffffdg35/cffffffffdffffffffd7f4ffeff7ff",
  "fffffff5fffffff6g15/5fdffcffffff5fdfff7fffff7fffff7f4g14/89fffffff1ffffffff19f4ff2ffff",
  "fa3fbff4ff3ff41f3g14/11f9ff4g24/7f4ffffffffa3f6fffdfffffdf9fffffbff75ffff6ffaff6fffff6",
  "fffff75fbff77fbfffffaff75f9ffffffffedfdfffff8fffdfffff7g10/e7fag17/bffbff7ffffffff7ffb",
  "ffffffff7ff3ff7fffffbffaffbffbg11/7fffff2g11/6ffffffffaffbff37fffffffbfffffbffffffff3f",
  "f7ff3fffff7ff3ffffffffbffbfffff3ff77g10/b7f7g17/7g33/df7g21/5fffff7fffffff7g15/5f7ffff",
  "fffff5fffffff7g11/7ff55fffff9f1fffdfbff3g17/51f5ff51f3ff3ff3ff5ff7g11/7ff99f5fffffffff",
  "bfffff7f7g122/15fffffbfbfffdfbff19ffffabfaff23fbff45fdff51ffff33ffffaffbff11f9ff5fffff",
  "89fdfff5fefff1fffff7fcffffffffabfag109/"]

/-- Packed bitset 6 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask6 : Nat := sunMask% [
  "g37/cg17/cfffffdg162/9f9g20/efffffd9f9fffbfaffffffffeg24/bfbfffbg17/bfag15/dg13/bfffff",
  "ffffdfdfffffbfff3ffff5g18/3f7fff3f9fff5g29/dg35/dg41/dg76/dg24/7g37/7g20/afffffeffbfff",
  "fffffbff3ffefffffbbg23/bfffffffeg11/eg11/dg11/dg27/7f7ffffffffdffdffdg18/5g257/7g17/bf",
  "bfffbfafff7g35/3g41/7fffffffaffffffffeffffffffafffffbff6ffffff7g17/7fffff7g19/ag11/5ff",
  "fffffff7fffffbg23/bfbfffffffff9g13/dg47/bfffffdg17/bg14/dffbfffffdg63/7f4g15/dg28/dg12",
  "/7fffff7g43/cffffffffeffbffdffbfffbg16/9bf9g29/efffffffff3g11/dfffffffbfffdfffffffeg15",
  "/dfbg11/ag15/dfdfffff8fffdg19/ag23/7ffffffff7g14/7ffffffffbffeffbg14/7fffffeg35/bfffff",
  "bg14/7ffffffffbffffffffbffbfffff3fff7g95/7g23/5f7fffffffff5g19/7g11/bfffdfbg20/dbg10/b",
  "ffbffdg18/9fdfffffffffbg137/bfffffffbfffffffffbfaff2ffbffcffdfffbfffffbffffaffbffdff9f",
  "fdffffffffdfffffeg23/ag109/"]

/-- Packed bitset 7 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask7 : Nat := sunMask% [
  "g10/7g41/7g11/7g29/7g11/7g26/efffffeg11/eg11/eg62/dffffffff5g11/7g11/7ff7ff7ff7ff7ffff",
  "ffff7g17/7g23/7g26/7ff7g20/7ff7ff5g38/5g21/dg35/dg41/dg76/dg170/5ffffffffddg23/dffffff",
  "f7ffeg30/dfffffff7ffffffffeg240/dg23/dg41/dg139/7ffffffffddffff7g32/7fffdg88/dg20/dg53",
  "/dffffffffdfffffeff7g17/6g15/dfdfffffffffdg52/7g11/eg11/4df7g47/4ffffffffeff6fffffffff",
  "dg10/7fffff6fffff6g11/7dffff7g12/dg11/dg76/7ff7ff7ffffffffeg23/eg11/6ffffffffeg35/7g26",
  "/7g107/7g15/dg19/7g11/7fffffffffdf7ffffffff7g29/7ff7g17/7fffdg19/7g140/5dffffeffeff6g1",
  "7/7fffffefffffddg11/dfffffdfffffdfffffffcffffffffeffeg109/"]

/-- Packed bitset 8 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask8 : Nat := sunMask% [
  "g10/7fffffbg29/bg29/7g17/7g11/7g119/9ffffffffdffffffffbfffffbfffff9fffffbfffffbg11/bg4",
  "1/bg26/3ff3g11/9fffffbff3fffff7g11/7g26/7g260/affffffffbffffffff3ff3ffeffffffffbff7ff7",
  "g23/6g23/5ffffffff5ff5g29/7ff6ffffffffdffdg26/7g257/ag11/bfffffbg47/7g131/5ffffffffbff",
  "fff3g23/bffbfffff7ffffffff5ffffffffdg53/dg20/dg20/dg53/dg11/effeg20/eg17/dffeg50/5g20/",
  "eg11/6ff3g20/6g26/6g143/7g20/7ff7ff7ffffffffeg35/6g23/bfffffbffffffff3ff7ff7ffffffffbf",
  "fffffffbffbfffff3g143/7g11/7g227/bfffffbff1fffffaffaff6ffffffffdffffffff7fffffaffbg17/",
  "dg29/ag109/"]

/-- Packed bitset 9 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask9 : Nat := sunMask% [
  "g37/dg17/efffffdg77/eg11/eg11/cfffffdg11/cg42/dfdffffffff5g17/5ff5g14/7ff7fffff7ffffff",
  "ffdg48/dg23/dg16/5g30/dg29/dg28/7g48/dg76/dg62/7g20/eg23/eg14/7ffeg20/eg11/eg11/5fffff",
  "fffddg16/ddf5g11/7g33/dg265/eg17/eg23/7g155/5fffffffffdg37/7fffdg64/dg35/dffffffffdg53",
  "/dffffffffdg18/dfffffff6g47/eg32/5dg10/efffff5fffff6g17/ddg53/dg11/dfffffffeg29/eg15/d",
  "fffffffefffdg64/7ff7g11/eg23/eg62/7ff7g17/7g123/dg11/dg19/7fffffffffdf5fffdg22/5dg13/7",
  "g21/dg155/dg16/efffff5dffff7g11/efffffddg10/ddg11/dg129/"]

/-- Packed bitset 10 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask10 : Nat := sunMask% [
  "ff0f1fffff7fff9f3fff2f2fffffffff2fffffff9fff1fbg11/8fff5g11/0f0fff8f8g23/6g111/df9ffff",
  "fffff9fbffd9g10/efffffddf9fffbfbfffffbfffffffffdfbg21/bfag17/ag11/dfffdf7ff15f3ffbffbf",
  "f37f3ffddfdffdffbff37ffffdg11/3ff3fff7f7fff5f9fff5f7g21/8fffffdfffffbfffff9ffff3ag11/9",
  "fffffdffff3bg11/bg23/8g47/eg28/dg18/7fffff7g37/7ffbbfbg14/aaffffeffbffffffff3ff3ffeffe",
  "ffbbffff3ff2fffag11/ag17/bfffff4fffff6f9ff7df7ff6ff3ffffffff7ff3fffffffff5fffff7fbff6f",
  "fffff5f9ffdffbfffffffff6fbfff5f5g21/7fdfff4fdfffdg17/6f7fffdfdfffdf7fff7f7fffffcfffdfd",
  "fffff6fffff7fffffdfffef7g15/7f7g122/7bf3ff3ffbffafffff23f3ffefffff73f3ff77ffffafffffb3",
  "f3ff3ff2fffbf2fffffffff2f6g15/3f2fffbf3fff2f1ff3bf7ff72ffff2af2ffffffffeffdfffff3fffff",
  "bff6fffffb3g11/6f4fff6fffffff0g15/2f2fff9f1fff7f5ffffffffb7ffff3bfdg14/d9fbffbbfbfffff",
  "fffb9ffff1ffffffffdg27/7fffffdfdfffffffff9fbffc9faffffffffeafffffff9ffdg11/cff9fffdfdf",
  "ffffafffaf8fffffffffefcg21/cfdfffeg10/c6feffeeg11/dg28/dffefffffffffcfcfff7f5g21/8ffff",
  "fff7fffff7ffffffff2affffa6f3ffdff9ff73f7ffffffff8ff8ffb3f9ff3g20/0g15/3fffffefbfffcf9f",
  "ffffbfffcfafffffafffffbfffffffffdfbg11/afffdg11/cf8fffdf8fffdfag32/bff7ffaff7g11/7ffff",
  "ffff7ff7ff7fffffaffeffbfffff3ff6fffff6fffffefffff6g21/7f3fffff9fffff3ffffffff3ff5ff7ff",
  "7fffffbfffff3ffbffbffbff1fff7fdfffffffff7g46/7ff7g26/5dffff77g23/7f7fffffffff5f7g15/7f",
  "7g221/dg14/5fffffeffeffefffffcffdff5fffff7fffffeffffffffdg11/cfffffefffffdg17/eg109/"]

/-- Packed bitset 11 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask11 : Nat := sunMask% [
  "ffff5fffffffff9f7fff2g11/2g13/bg15/5g11/0f3g29/7g129/bg10/efffffdg86/7fffff3ffffffff77",
  "f3g11/bg20/7ff3fff7f7fff7fffff7f7g44/7g108/eg47/7g43/7g20/eaffffeffbg11/bfffffefffffff",
  "f7ff3g15/bg17/bg11/6f9fffff7fffffbffffffff7ff3g15/7fbg14/dffbg15/5f5g27/4fffffdg17/6g1",
  "7/7g11/dg23/eg17/7g233/bfffffaffff6bg28/effffffbg17/efffffffeg23/9fff7f5fffffffff7g25/",
  "bfffbfbfffffffffbg13/dg35/dg17/bffffffffeffffffffbg23/dfffffbfffffag11/cg23/dfffeg11/7",
  "ffffeg41/dg12/efffffff5g44/eeffffeefbffdff9g14/effafffff9g51/eg11/eg53/eg55/7g23/7ffff",
  "ffffeffeffffffff7ff7fffff6g11/eg23/3fffffbfffff7g23/bfffffbfffffbfffff3g99/7g23/7f7fff",
  "ffffff5f7g17/7g221/dg20/effeffffffffcffdg14/eg20/cg11/dg17/eg109/"]

/-- Packed bitset 12 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask12 : Nat := sunMask% [
  "g10/7fffffbfffff7g17/dfffffbg29/7g29/7g140/efffffdff9fffffbg17/bg41/ag23/7ffbffbg17/bg",
  "20/3g65/3g221/afffffeffbg14/eg11/7g50/dg11/7ffffffff7ff7g20/6g11/dg281/afffff2ff7ffeff",
  "fff7ff3g20/bffbfffff7g41/7g14/2ff7ffffffffeffffffff7ffffffff6g20/7g29/eg11/5g14/3g41/1",
  "ffffffffdg53/eg17/bffdg20/dfffffag59/effeg44/eg47/7g14/3fffffeff7ffdfffff7ff7ffffffffa",
  "ffafffff9ff3g170/7g11/7ffffffff7ff7ffffffffbffeffffffffbffeg47/bfffffbffffffff3ff7g11/",
  "bg14/bff3g125/7g29/7g242/efffffefffffcffdg14/eg20/dg29/eg109/"]

/-- Packed bitset 13 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask13 : Nat := sunMask% [
  "ffff5g11/7g29/bg59/7g140/efffffdg203/3g203/bg17/afffffeffbg14/eg11/7ffeg47/dff7g17/7g2",
  "3/6g11/dg374/dffbg11/ag29/eg50/efffff1fffffdg56/1g44/dg26/effffffff9g23/dfffffag41/dg2",
  "0/eg44/eg62/bfffffefffffdffdg17/afffff9g164/bff7g29/7ffffffffbffeffffffffbffeg41/3ffff",
  "f9fffff7ffffffffbffdg11/bfffff7ffffffffbff3fffffdg149/7g242/eg11/effdg14/eg50/eg109/"]

/-- Packed bitset 14 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask14 : Nat := sunMask% [
  "g10/7fffff3g23/bfffffbg29/7fffffbg23/7g140/efffffdff9fffbfbfffffbg33/bfag17/ag15/dg13/",
  "bfffffbfffdfdfffffbfff7ffffdg14/3fff7f7fff7f9fff5f7g21/efffffdg11/dffff7eg11/dfffffdg4",
  "1/cg47/eg28/dg18/7fffff7g37/7g20/eaffffeffbg11/3fffffeffffffff7ff3fffeg11/ag17/bfffff7",
  "fffffffdfffff7g17/7g15/7g13/dffdg18/5f5g267/3f7fffffffffbfbfff7g19/3g15/af6g39/effff6g",
  "11/effffffffbfffffbff6g24/efffffffag15/efafffbfffff7f5fffffffff7g29/bfbfffffffffbg13/d",
  "g71/bg14/dffdfffffdfffffbg17/cg27/eg11/7ffffeg12/dg43/dfffff5g21/eg22/6effffe6fbffdffb",
  "g14/cff8fff7f9g39/7fffffefffffcf9fffffffffcfffffffag15/dfbg11/ag15/cfcfffff8fffdg43/7g",
  "11/7g11/7ffffffffeffeg17/6fffffeg27/7fffffffbfffff3g23/bfffffbfffffbfffff3g65/7g33/7g2",
  "3/7f7fffffffff5f7g17/7g242/effeffffffffcffdg14/effffffffdg11/cg11/dg17/eg109/"]

/-- Packed bitset 15 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask15 : Nat := sunMask% [
  "5f755d139139fffffff3333bfffffff3333b9f99d99f9f9957555d37f73f13531f1ff75f5f111913111993",
  "115ffff55dfb959b77f55d0f11080291182a1f0ff3131822f10aafb32a8f11088e330802110832f72b1713",
  "19ffffff4f19f833150fffffff5ff54d02118a02110a0f100800bf9844564ff310f8ffffff22322baf1418",
  "84132800110c22f6faf3333b54f56cffffff1f181891335f5ffd5d0f518a00110c1f511911f119115f1ff1",
  "511911511933733bff5119b7f33b11511937f7ffffffff33f73b5f5fd9115519ffffff5df55dfffffff153",
  "190f10f82f90980a12fff3f0b82233aa2f32efff1088f6138802f0f8ffffff5757dd12f4884f1198973088",
  "9319dffffffff232aa8a98882ff7fb08d6fb1ff6fffb55f98cdcf93a76fbfff7fbcf57fdfafcf93bf7fb99",
  "dfff18f5f95f55f91974ffdd55ff7efeff0854fb08dcf9cf54ccaabafa88ba8ff11a0cfffffff23a2a8f98",
  "8c95131991f11922f63f337b3b74f44f4f1418f111f99111df5cf44ef454ce8012985f5d5d44fc5ef45f4f",
  "f55f4e445c4c66fe6ecf5c4cc45f4c445d4c66fe6e555f5d55fd5dffffff755d5dd55f5f5cfc4c465ccff4",
  "5e4c3f180f14901914120fffffff1010ac32322b9f180894130832322a3fff2a9d9b9910ff08ffffff1111",
  "19b1135f5ef44e98f88a91111dg108/0f100944901804120ff551190c100866326acf9888c4131f041009a",
  "efeaa1513599eff884f1f189d9888d5555ffcf45c041f8a041008af9ac8019158f0124ff110fc001048fff",
  "fff8f10488f5348f0104c26f66a3513599ffdf9ff10581154489ff15fdcf46c1111db003049bf511f1fb11",
  "f15331ffd9dff9511ff37333fbffbbf9d9b9f15953fb7f73f15935f15f59f7ff11f15131f95f1ff5df55ff",
  "5159f15515fcf900fefb63fc4920ff5b00fe6b23feeb22fcf900ff4d7cfc4f0ffe6f62fd5931ffef62fdf9",
  "01fd5b00fdf915fdcf45fc4988fffffff4ff00822b27a11f31ff1f0f810100affffff8f58088f130800108",
  "a23f7fb11131998fc884f509af11008999bdfffffff2232aa0050080f10fc11f11d00120ff3322e1111ff6",
  "e766f9f131d84130f2272ae22f63e11f3fd10f44c4f101c11100cd1115ffcf44e6454ce00100c2f10f9f89",
  "4f80892fff930f848f0f82a32fa8f14f88c53f82811f86af6ff1b53f918f6f84f90f89990f8ff11ff5cf4f",
  "c2f32fa3a32fa7f326e32b27ffa326fffffff3232fe3f326fbf326ef6337f72326e33f66e33337fbbfeeef",
  "fbafebbbaeeb3337ffef66e3232ee3632fe0ff208889c9902120ff5544c82180866766eff9038c4f74c011",
  "00822ff2a11531df0f4094f101851100ff99ddfdcfccc20108f009f088f988804f09844120ff790080c100",
  "826b22a8f9888ffffff2f100cffffff15131d1cff084ff018151508b51b5f5cff4c04f28a06900ag108/1f",
  "f8f80ab9ffef5fffffffff0a18f82a3afaaf3efb9f1ff91a78f82afefa5b3ff91bfcff4f18fa7f5ffcbbf9",
  "ff5ffdfc0a3cfa2a3efa4f5f88e2bfbad99f9ff19f99723faa667feecf9f88ffffff511ff962ffaa595ff9",
  "ffffffff1f9c5f5fecf51fdf7cffcc409f9a601f8ag108/"]

/-- Packed bitset 16 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask16 : Nat := sunMask% [
  "5f555d139119fffffff3333bfffffff3333b9f99999f9f9957555d33f73f13131f1ff51f5f111913111993",
  "115ffff55df3119b57f55d0f1108029118021f0ff3111802f10a2f332a8f110886130802110832f72b1313",
  "19ffffff4f11f813110fffffff5ff54d02118a02110a0f1008009f1844564ff110f8ffffff22322b8f1018",
  "84132800110822f6faf3333b54f56cffffff1f101891115f5df55d0f118a0011081f511911f119115f1ff1",
  "511911511933733bff5119b7f33b11511933f7ffffffff33f73b5f5f19115119ffffff5df55dfffffff151",
  "190f10f80f90980212fff3f0b82233aa2f32afff1088f6138802f0f8ffffff5757dd12f4884f1198131088",
  "9311dffffffff232aa8a98882f77fb08d4fb1ff6fff955f988dcf93a76fbff77fbcf57fdf8fcf93bf7fb99",
  "dfff18f5f95f55f91954ff9955ff7ef6ff0854fb0854f94f544caabafa889a8ff11008fffffff2322a8f98",
  "8895131911f11922f63f33333b54f44f4f1018f111f991115f5cf44ef454ce0010185f5d5d44fc5ef45f4f",
  "f55f4e445c4c66fe6ecf5c4cc45f4c445d4c66fe6e555f5d55fd5dffffff555d5dd55f5f5cfc4c445ccff4",
  "5c4c1f100f10901910120fffffff10102832322b9f100894130832322a3fff2a999b9910ff08ffffff1111",
  "1991115f5cf44e98f88a111119g108/0f100904901804120ff5111904100826322a8f988884131f041009a",
  "efeaa1513199cff884f1f189d9888d5555ffcf45c041f8a0410088f98c8019158f0124ff110f8001048fff",
  "fff8f10488f1348f0104822f66a1113599ffdf9ff10581110489ff15f5cf46c1111db0010491f111f1f911",
  "f15131ffd99ff1511ff37333fbffbbf9d9b9f15113f37f73f15131f15f51f5ff11f15111f95f1ff5df55ff",
  "5119f15111fcf900fefb23fc4920ff5900fe6b23fe6b22fcf900ff4d74fc4f0ffe6f62fd5931ff6f62fdf9",
  "01fd5900fdf915fdcf45fc4908fffffff0ff00822b23a11f31ff1f0f810100affffff8f10088f130800100",
  "a23f7fb11131998fc884f101af110089999dfffffff2232aa0010080f10fc11f11d00120ff3322e1111ff6",
  "6766f9f111d84130f22322e22f63e11f3fd10f40c4f101c11100c91115ffcf44e4454ce00100c0f10f9f89",
  "0f80812fff910f808f0f82a32fa8f10f88c13f80811f82af6ff1913f918f4f84f10f81910f8ff11ff5cf4f",
  "c2f32fa3a32fa3f326e32b27ff2326fffffff3232fe3f326fbf326eb6337f32326e33f66e33337fbbfeeef",
  "fbafebbbaeeb3337ffef66e3232ee32327e0ff00888989900120ff5544c00100866766eff1038c4f74c011",
  "00822ff2a111319f0f4094f101811100ff999dfdcfccc00108f001f088f988804f01804120ff5100804100",
  "826322a8f9888ffffff0f1008ffffff15131914ff084ff01815110895115f5cff4c04f08a04100ag108/1f",
  "f8f80a99ff4f5fffffffff0a18f82a3afaaf3afb9f1ff91a18f82afefa1b1ff91bfcff4f18fa5f5ffc9bf9",
  "ff5ffdfc0a18fa2a3afa4f1f8862bfbad99f9ff11f99723faa667feecf9f88ffffff511ff962ffaa511ff9",
  "ffffffff1f985f5fecf11fdf5cffcc401f9a401f8ag108/"]

/-- Packed bitset 17 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask17 : Nat := sunMask% [
  "ffff7dg16/7g11/bfffffdbffff9g11/bg35/7g11/7fffffd9ffffddg10/deffffdg10/bfafffbdg12/bff",
  "fffbg15/dg23/beffffffcg17/cfffffffefffbfffff8fdfbg19/bfdfffcg11/cg11/dfffffffefbg115/8",
  "fffdfcfff7fffffffdfffbg11/0fffff3g19/dfffcf9g33/bg29/cg11/7g41/5g11/eg11/efffffffffaff",
  "fefbffbg14/afffeffffbg14/6ff7fffff3bf6ffeg23/6efffffffafffffffffdfcfddef7fffffffffefff",
  "ffff6fefffffdddg13/6fefefffffff7g25/efeg340/d8fbffdffbfffffffffdfaffeg17/dffffffffefff",
  "afffffbg17/8g10/ecfffffffaffefffff1ffffddffff7fffffffff7f5fff7f77g20/7f73ffffffff5fdg1",
  "1/7g11/7g18/dfffffbfffffbfffffcfffffbffefafffffa8ffdffdg11/bfffffdffeffag41/dcfffffeff",
  "f7fffffffcfff64g10/efcffffdg10/7ffffffddfffeecg11/dg37/bg17/effffffffdg14/affbffffffff",
  "8g35/affaffffffffefffffbg11/af6fffafafbfff7fbg13/afefffffffbfef6g23/7g21/afbfffbff7fff",
  "fffff3f2fffff27ffff26ef7f37ffffffffbfeeffffffffbfeeeg11/efffffffffe6efffffffef2ffffff1",
  "df9ff9df3f33fffff5df3f95ff7f77ffff139fff7dffffffffbff3bffff5df1f539g23/dg19/df9fdf7fb3",
  "g11/bff7f37bg34/3bfffffffff5g12/7g10/33g136/afffffbfbfffefbg23/9fbfdg13/eg11/cfffffffa",
  "feg218/"]

/-- Packed bitset 18 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask18 : Nat := sunMask% [
  "ffff7g35/dfffff9g11/bg47/7g364/cg29/eg186/bg14/6ff7fffff3g52/ddff7g41/6feg384/dffbg32/",
  "dffffffffeg50/efffff1fffffdg47/7ffffffff7g44/dfffffbg17/bg17/dg11/bfffffdfffffag41/dg3",
  "4/eg29/eeg50/bg26/dg17/bffffffffbg164/7g22/eefffff7g10/eeg11/eg34/effffff3fffff9fffff7",
  "g11/5g11/bfffffdffffffffbff3fffff5ffbfdg47/dg18/bg77/7g148/eg29/dg35/eg218/"]

/-- Packed bitset 19 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask19 : Nat := sunMask% [
  "g22/7g17/dfffff9g11/bg35/7g11/7g23/dg23/dg92/eg71/eg121/dfffff7g23/5g293/dg21/6fffffff",
  "ddg14/6fefffffffff7g392/eg17/dg47/effffffffaffeg16/7g11/7fff7f77g20/7f77g22/7g11/7g36/",
  "cg10/eg12/dg17/dg71/cg10/effffffdg10/7g11/eeg172/7g11/7g15/bg11/ef6g23/7g53/66ffff77g1",
  "0/eeg10/eeg23/7g10/6g119/dg18/bff7ff7g35/bg10/5g12/7g10/77g433/"]

/-- Packed bitset 20 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask20 : Nat := sunMask% [
  "fffffdg34/dbffffdg59/7g12/dg29/ag107/9g61/eg117/cfffffcg27/4g29/eg77/7g65/eg115/dfefdf",
  "eg27/dddg15/efeg377/eg22/eg17/dffffffffefffefffffbg17/ag19/effeg56/7ff7ffffffff7g86/dg",
  "17/dg48/efffffeg16/cg10/efeg15/7g11/eeg210/bg51/bg29/26efff3g11/eeg46/2g66/dg52/9fdg58",
  "/7g34/37g150/bg23/bfbfdg33/eg220/"]

/-- Packed bitset 21 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask21 : Nat := sunMask% [
  "g22/7g17/dfffffbg11/bg47/7g11/dg11/dg83/eg32/eg71/eg121/dg29/cg29/eg186/bg17/7fffff3ff",
  "fffeg23/eg22/ddff7g17/7feg21/6feg384/dffbg14/eg26/eg47/effeg11/dg47/7ffffffff5g62/cg10",
  "/efffffefffdg20/dg82/eg29/eeg50/bg17/eg23/affbffffffffag35/eg145/e7ffffe7ff7ff7g10/eeg",
  "10/eeg22/eeffffffffefeg12/9g16/d7ff7ff7fffff3g14/bff3fffffdff3fdg47/dfff7g14/bff7ff7g7",
  "1/7g433/"]

/-- Packed bitset 22 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask22 : Nat := sunMask% [
  "7ff7fffff7g12/7ffffffff3f73fffffffbfffbfffffff37ff3f3ff73fbg26/77g10/77ffffffbf6ff3aff",
  "fffff7ff7g11/2ag10/3ffffffff2fffbfffffbg28/6ff3fffag19/eg16/36fffbfffffbfffffbfffffff6",
  "fffffffffb7g11/bffffbg17/bfeffff7ff3ff37f33f7g11/77f7ff33f33ffffbffbff37g19/bff7ffffff",
  "ffb7f77g28/bfbfffbbb7ff7g14/bff3fffffbfbfffbbg16/7fffff7g30/bbffffff7ffffb3fffff7g12/e",
  "ffff7eg22/3ffffbffffffbffffbffffffbg11/7effffbbfffbfafffffff6ffbffbfafffffffffe6efffff",
  "ffffafafffbg14/3fff3f3ffb3bg15/3fbffffff7fff7effffeefffafefffffffefffeg10/eefefefefeff",
  "eefffeeg14/effeeg31/effeeg228/7ffbfb76fbbf7efeeffffffffefbfb76ff6afffeeefffb3fffffffbe",
  "ffaafffbfbbfffaaffffffbffbaefffffffeff7e37ffaafffbbffffafaf3f3fafef6fff7fffef2fffaffff",
  "fffffafafff3fbg11/afff3fbg17/afffffffef7fef3fffbfaf6fffff7fffffbbffff7fffffffff7f3fff7",
  "f33ffffbg15/7ff3ffff77ffff7bg10/33g10/77ff7fffffffbfffff6g12/effffe7ffff6ffffffeg28/77",
  "ffff77ffffffff7ff6g17/efffffff7ffffabbfbfafffffff7fefefffffefffffffffaeafff33bffffff3b",
  "fffb3ffb3g32/bffaafff2g113/7fbfffffffeg13/bfbfffffbfffffbfffbfbfffffffafffffffffbfff7f",
  "bfffffffffbfbfffffffff7fffffffbfaf7ff7ff6fe7ff77ffff6efffffff7g20/7g12/ef7ff77ffffeeeg",
  "10/eg13/7ffffefffffffff6fafeffbbfef6eff7fe6fbefafaf6f66ffffafag12/b6ffaafff7bffffe2bg1",
  "9/effeeb7ffbg13/77f7ff7ff7fff7ff7f7ff7ff77ff7g25/7ff7g41/77g112/efffbg19/bfffbfbfbg19/",
  "efffffffffbg31/bfffbg222/"]

/-- Packed bitset 23 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask23 : Nat := sunMask% [
  "7g21/7g11/3g11/bfffffff7fff3g35/7g35/7g11/7g20/eg65/eg27/bfffffbfffffffeg86/3fffffffbf",
  "ff7g66/bfffffbg18/bg77/7g30/eg22/7g35/7eg27/ag11/eg11/eg22/bfbfffbbg49/efffeg10/eeffff",
  "fffefffeg22/eeg31/effeeg233/bg25/7ff7g11/3g11/bffffffbg28/7g11/bffffffafbfffeg29/bg23/",
  "bg17/eg11/efffffffbg14/bg23/bg89/efffff7g41/7fffff7g48/bg29/bffff7g182/eg21/bfffffbfff",
  "ffbfffffffbfffffffffbg37/bg28/7g33/eg11/eeg49/effefffffeffffffffeg23/effeeg10/eg20/eff",
  "feg259/bfffbg288/"]

/-- Packed bitset 24 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask24 : Nat := sunMask% [
  "5ff77dg16/7g10/77fffffdbbfffdfffffffbfffff1fffff9fffdg22/77g10/77ffffffffbfff9g23/bfff",
  "ff8fffff9fffffff2f7g35/7g27/efffffffffcffffffb6fffbfffff8fffff9g19/6fffcffffffbffff8g1",
  "1/dg120/9ffbf9fffffdfff7fffffffdg15/3fffffbf9g12/dffffdfffff9g36/7g23/dffeg39/efffdfff",
  "fffdg11/7efeg122/dfffddfefffeg11/efffffffefffeffffddg15/efeg23/dfffffffefffeg12/7ffb5g",
  "19/3fffffb3fbfbfffff9g18/9fffd977ff7g19/5g12/bfb7g220/edafbfffefffeeg11/eg17/dg18/bg12",
  "/dffffaffffffdffeeefffffffbffffbfff5ffffbg14/9ff3ffb7f37ffffbff9ffbdffffffff7f7ff9ffff",
  "f9g14/3g11/75g13/dff65g11/efffff5ffff6fffffag12/dffffffff7f7ffffff5ffff77fffffffdffbff",
  "ffffffdg20/35cfffffeg11/cfffbcg10/b4cfff35g10/7ffffffddffffccfffffffffbfcg135/7fbfffff",
  "ffef6ffffffff7ff3ffbffffbfff6fffffffbfffffffbfffffffffb3ff6g20/7ef6g29/6efffffff7g14/e",
  "6efff77g10/6eg10/eeeg40/dffefffffeffefffffcfdfffeffeg23/effeedfffdffeffeg19/deffceg21/",
  "bfdg10/5f1fffdfb7ff7bfffbdg19/1fffdf3fff5g19/5fff5g10/37g112/afdg21/bfffbfbfbfffffbfff",
  "ffdfffffffffeg45/bg220/"]

/-- Packed bitset 25 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask25 : Nat := sunMask% [
  "ffff7dg34/dbffffdg47/7g11/7g12/9g29/ag107/8g25/eg15/dg11/dg125/dfffffdfff7g23/3fffffbg",
  "19/dg133/efeg127/dfefffeg45/efeg35/eg340/defbffffffffeg11/eg17/dg18/bg17/ag10/eeg16/5g",
  "50/7g56/dg11/eg29/dg17/dg47/ddg22/dg16/7g11/7fffffffdg17/dg145/efeg39/bfffffffffbg25/e",
  "g32/eg22/e7efff7g11/eeg53/dg59/dg52/bfdg58/7g23/7g10/37g150/bg15/eg266/"]

/-- Packed bitset 26 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask26 : Nat := sunMask% [
  "dfff7dg16/7g17/dbbg11/bg11/9fffdg23/7g20/bfffbg35/bfffffff2g93/8fffffbg30/bffff9g137/9",
  "fffffdg35/bg12/dffffdg132/7eg131/efffeg47/eg31/efffeg341/afbfffeg53/bg17/ag11/eg67/7g3",
  "8/7g13/dfff5g11/efffff7g41/7fffff7fffffffdg33/5dg34/dfffff7g17/ddg163/eg33/bfffffffbff",
  "fffffffbbg24/eg40/7g16/eg16/eg62/effefffffcfdg33/eeg31/effdeg269/bg282/"]

/-- Packed bitset 27 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask27 : Nat := sunMask% [
  "ffff7g35/dbbfffdfffffffbg15/dg23/7g24/bg137/8g25/eg10/bffff9g137/dfffffdg48/dffffdg132",
  "/7eg131/efffeg47/eg31/efffeg16/5g19/7g16/dg18/9fffd9f7ff7g19/7g15/7g221/defbfffeg34/dg",
  "18/bg12/dffffag10/eeg12/bfff7g37/9g12/7ffff9g33/7g13/dfffdg11/eg29/dg17/dg13/dg33/5dg3",
  "4/dfffff7g17/ddffffdg158/eg10/7g30/bfffffffffbg24/7eg40/7g16/eg16/eg62/effeg41/eeg31/e",
  "ffeeg23/dg12/1g15/dg19/9fffdfffff7g19/7fff7g11/7g150/bg282/"]

/-- Packed bitset 28 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask28 : Nat := sunMask% [
  "fffffdg16/7g17/dbffffdg47/7g20/bfffbg23/bfffffag13/2g65/efffffffffcfffffff6fffbfffff8g",
  "25/6fffcg11/8g137/9fffffdfff7fffffffdg21/bg19/dfffff9g127/eg129/dfefffeg11/efffffffeff",
  "feffffddg15/efeg35/eg341/afbfffffffeg49/bg17/ag11/efffffffbg31/7fff7f77g20/7f7g23/7g11",
  "/7g30/eg16/eg12/dg17/dg48/cfffffeg11/cfffbg12/defff35g10/7ffffffddffffecg11/eg145/eg13",
  "/3fffffffbg19/bfffffffffbfff7g21/ef7g29/6eg22/eeefff7g11/eeg10/eeeg153/bfdg10/5fffffff",
  "f7ff7bg58/7g10/37g136/bfffbfbfbfffffbg282/"]

/-- Packed bitset 29 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask29 : Nat := sunMask% [
  "g10/7ffffffff7bf3ffffffff73f7fffffdfffbfbg11/bfff7f1fffffffff3f3fff3f1g11/5ffffffff7ff",
  "5ffffdfffefddffb3fbff33f1ff2ff2fffbf3fff3ffffe3f2ffffffff2ff2fff3f1fffffffff3dffff3d0g",
  "10/dfffffffff23d0ffffffff9ffdff7ffffff3g10/73f7fff3f5ff57f7ffffffff3fffffb3f7g15/3f7ff",
  "f3fffffffdffffffff33f7ffffdfff1f55ff3ffbffdfffff3f73g10/79ff7f77ffffffff7f7g11/7g11/77",
  "ffffffffdf55g16/cffffb5ffff37fffffcffffb7ffff76ffff34ffffbg17/7ffffff4ffff35ffff35ffff",
  "3dg16/bcfffffffffcg17/efffffe7g11/7g29/7fffff7fffff7ffffeg11/cg12/bfffffbfafffbg11/bff",
  "fffbfbg17/3fffff3fffff6fffff3fffffffffbfffffff7fffffffffbfbffffffff4fd5ff67ffff5ff5fff",
  "fffff6fe7fff7c5fff7f7ffffffff6fe7fff7ffffffdg10/7d5fff7fffffff7ffffffff47f5g220/cfff4f",
  "53ff636aff57d3ffef56ff6367fffbcaff5b73g14/d7fffffffafff3f3fffbfbfff75fffcf47ffffffff53",
  "53ffffefff1b5fff236fff13dfff23g11/34ffff77fffffffff6f6fffdg12/34ffff75fffff5fffcf4ffff",
  "fffffabefffffdffffff5ffff7bffdbdfff735fff7777g20/7ff3ffdbffffff5bffff59ffff7g11/5dffff",
  "ffff5755ffffcffffbfffffbfefffbccfffbfffffbeffffbeeffdffeg15/bfdfffffffffbcffffbdcffffd",
  "g23/efffafffff3f7fff1fefff6777fffffffff7e0fffff2ffffffff3f7fff97f1ffffeafff76dg26/8760",
  "ffffffff1f51ff2f7aff33e2ffffffffe767fff375ff4373ffffffffafebg10/47g16/5fffcf44ffffffff",
  "0f44ffffcfffab5fffaffffff3dfffaf5fffafffffff5ffff77fffffffffafefffb7g12/cffffb5fffff5f",
  "ffff4fffffffffa36fffffffff6f7fffef6eg16/67ffff77ff6f77g10/eeg10/eeg11/effff7fffef66fff",
  "fffff6f6fffffefffbffbff376aff77e6ff3ff2ff7767ffff63g14/3ff2ffb7fbffffe3fff763g16/eeg16",
  "/cfff4f5fff676eff7fe4ffe756ff6ff7g26/d7f5fffffeffffefffff5ffff7ffffcff5ffffffff6f44g13",
  "5/bffffbbg11/bg10/affffffbffffffeffffbeg39/2bfbffbbfbff1bf9ff23faff67fffffbf8g14/affaf",
  "f97g13/9fff7fffff3ffffcffcffffffff23fag109/"]

/-- Packed bitset 30 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask30 : Nat := sunMask% [
  "g10/7g11/3g17/dfffffbg11/bg35/7g11/7g11/dffbffbfffff1ff3ff3fffffbg11/bffffffff2ff2ffff",
  "f7g41/ag41/dffdg50/dg23/dff3ffbffffffff3ff3g11/bg53/5g269/bg17/7fffff3g29/7g23/dff7g17",
  "/6ffffffffdg14/6g284/bfffffbffeffeff7ff7fffffbff5ff3g23/ag23/7g131/dg14/7fffff7ff7g23/",
  "3g71/cg20/dg20/dg68/eff7g35/dfffffeg47/5ffbg17/eff7fffff7ff5ff3g56/aff6g26/efffffeg71/",
  "eg38/7fffff7ff7ff7g11/eg11/eg23/7ffffffffeg14/bff3ffbffffffff3ff7ff7ff7fffff3g17/3g62/",
  "7ffffffff7ffffffff7ff7g59/7g11/7g433/"]

/-- Packed bitset 31 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask31 : Nat := sunMask% [
  "g22/7g11/7fffffdfffffbg11/bg35/7g11/7g11/dg11/5g11/3g11/bffffffff2ffffffff3g160/ddg16/",
  "7g11/7fffff77g22/7g11/7g12/dg22/dfffff7g23/5g29/7g141/eg62/7fffff3g29/7g20/efddg20/6ff",
  "fffffcdg14/6feg11/dg11/dg273/7ff7g11/7g47/7g20/bg95/ag19/7g11/7fff7f77g20/7ff3g11/bg10",
  "/7g11/7g36/eg10/eg30/dg16/dg65/effffff7g10/7ffffffdffffeeg34/eg137/7g11/7g15/bg37/7fff",
  "ffffffaf7g17/7g17/6fffff77ffff77g10/eeg10/eeg23/7g10/6fffffffffbffbffff7ffffff7fffffff",
  "f7f77ffff77g14/7ff3fffffbfffff3g46/dg12/5ffffffff7ff7g46/5g23/77g140/bg292/"]

/-- Packed bitset 32 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask32 : Nat := sunMask% [
  "ffffff4f5ffcf45ff4677ff6fffffe645ff5555ff57f7ff6465ff444fff4c45fffffffff4f5ffceffffe54",
  "fffff5fff4ffffff6d5fffffffffedfffcdefffccdfffcffffffecfffdddffffeefffeccfffccffffcdcff",
  "fccffffeccfffceffffecfffffddfffdffffffecfffcffffffddffddf7fff7d5fffdffffffd5dfd5d5ff55",
  "f7ff77f5df5fd5fff5d5ff55ffdf55d5dff5ffff77d5df5fd5fff7g10/77ffffff454f7fdfcfdcffffff6f",
  "cf7cffffffdddfdd676f76654f54c5ff56676f764f4f54454ff46f6f76c54f7f4fff54ffffff6def54ffff",
  "ff555f5d666fe645cff46fef4c444fc4777f77666f66555ff544ff44666f674f4f64644ff47fff66644f5f",
  "54ff46ffffff6c6f44ffffffc56f4c456fefcf6ff44fff4cffffff557f5d676ff6ffffff45ff4445ffff4f",
  "ff4fcdeffc6f6f66457f5f45ff6effffffedefccffffff455f5c444fc4f7eff6ffeffccccfced75f55ffff",
  "ffc44f4444ff44444f446f4f45ccfffcffffff555f5f6fff66ffffffeccfccffffff456f4c445fc455dff5",
  "ffdfccffffff555f55666feecccfcc66fff6ffffff4fcf4444fff4ffffff464f5f44ff44ffffff6c4fccg1",
  "14/e54ffd645ff4fdcffe6fcffc64fff4755ff5666fff6f4ff66ffff4e44ff4ff5ff7655ff66ffff677fff",
  "f64fff4ffffff6e4ff6ffffffc54f6cffffffc54ffedfdf5df46fcfdd5f55eeefeed55f55fcffccffffffd",
  "f5f44ffffffef6ff6cf4f5fc4ff44g18/777f7fcccfff6f4fff4fdf4f464fcfffffffefefef445f4f44ff5",
  "f644f5g13/6f6f6f4c4f5f44ff4fffffff6c4fcfffffff454fffcccfcffdcfff4fcffff44fcfffffff67ef",
  "6f444f4f44ff6f444f4fffffff44ffff6f6f6fffffff4cff4fffffff6c4fcfffffff45cf4c54cfcc55dff5",
  "ffffff66cfc455df5576ef664fcf4544ff4444df445fdf5554eff46fff6664cfdfe6ff66fffffffddf55ff",
  "ffff455f4c644fc4cdcffc4fef4c555fd5555f55666f66f4fff4g12/6f4f444f4ff46f6ff6444f5f44ff4c",
  "ffffffec4f44g12/4c4fe66d4ff4cfcfcccc4fc47d5f556e6f6eg12/5ddf55cfcfcc5dfff56f6f66ffffff",
  "4cff4fffffff6e4f4cffffff655f5f645fc4655ff56fff6e645fc4757f55667f6664ff4464ff4f645f44ff",
  "ffff645fff6ffff6f4df5f65ffcfffffff6f5f44ffffff474f4cffffffe74ff45fdf7ff64fc4575ff5676f",
  "6f464f44c7ff46466fc4cfcfcc4f4ff46f6f66ffffff46ff44ffffff6e4f44ffffff47cf7c454ff4cd4ff5",
  "cfcffc4f4ff6555f7defeffe454f7445ff77454f746f6f76455ffcff6f76454f7g13/6dff74ffffff7f7ff",
  "fffffff4f4ff4efef6fefcfceff5f55efefeeffffff4fff44ff4ff46fff446f6fffffff664f4f5f4fff44f",
  "fffff6f4f44ffffff555f5d444fc4676ff64fffcfffffff5d5f55666f6644ff44ccffec644f44dfcfcef64",
  "ff47f6ff7666f7f44ff6cffffffecdfccffffff454f6c444fc4454ff44fcf5c555fd5555f55e66f66777f7",
  "744ff6444ff44cfffcec44ff46f6f67444f5f66ff66ffffff6c4f44fffffff56ffefccffef55ff7ffcffef",
  "54ff6f55ff7f66ff6f44ff6f4fff6f45ff6ff4ff6f44fffff6ffef44ffff4fff6fffffffccffeffffff55c",
  "f4c544fcf55fffc5fcfec544fdcf55f5d766f6e545f4c76ff6e54cf4c5f4f4cd57ffdffefee54ff5f54ff4",
  "cffffff7c4f4f"]

/-- Packed bitset 33 in the quad geo2r10neg x certificate. -/
noncomputable def certificateQuadGeo2R10NegXMask33 : Nat := sunMask% [
  "ffffff4f5ffcf45ff4677ff6fffffe645ff5555ff57f7ff6465ff444fff4445fffffffff4f5ffceffffe54",
  "fffff5fff4ffffff6d5fffffffffedfffcdefffccdfffcffffffecfffdddffffeefffeccfffccffffcdcff",
  "fccffffeccfffceffffecfffffddfffdffffffecfffcffffffddffddf7fff7d5fffdffffffd5dfd5d5ff55",
  "f7ff77f5df5fd5fff5d5ff55ffdf55d5dff5ffff77d5df5fd5fff7g10/77ffffff454f7fdfcfdcffffff6f",
  "cf7cffffffdddfdd676f76654f5445ff56676f764f4f54454ff46f6f76454f7f4fff54ffffff6def54ffff",
  "ff555f5d666fe6454ff46fef4c444fc4777f77666f66555ff544ff44666f674f4f64644ff47fff66644f5f",
  "54ff46ffffff6c6f44ffffff456f4c456fef4f6ff44fff4cffffff557f5d676ff6ffffff45ff4445ffff4f",
  "ff4fcdeffc6f6f66457f5f45ff6effffffedefccffffff455f5c444fc4f7eff6ffeffccccfce575f55ffff",
  "ff444f4444ff44444f446f4f45ccfffcffffff555f5f6fff66ffffffeccfccffffff456f4c445fc455dff5",
  "ffdfccffffff555f55666feecccfcc66fff6ffffff4fcf4444fff4ffffff464f5f44ff44ffffff6c4fccg1",
  "14/654ffd645ff4fdcffe6fcffc64fff4755ff5666fff6f4ff66ffff4644ff4ff5ff7655ff66ffff677fff",
  "f64fff4ffffff6e4ff6ffffffc54f6cffffffc54ffedfdf5df46fcfd55f55eeefeed55f55fcffccffffffd",
  "f5f44ffffffef6ff6cf4f5fc4ff44g18/777f7fcccfff6f4fff4fdf4f464fcfffffffefefef445f4f44ff5",
  "f644f5g13/6f6f6f444f5f44ff4fffffff6c4fcfffffff454fffcccfcffdcfff4fcffff44fcfffffff67ef",
  "6f444f4f44ff6f444f4fffffff44ffff6f6f6fffffff44ff4fffffff6c4fcfffffff45cf4c54cfcc55dff5",
  "ffffff66cfc455df5576ef664fcf4544ff4444df445fdf5554eff46fff6664cfdf66ff66fffffffddf55ff",
  "ffff455f4c644fc4cdcffc4fef4c555fd5555f55666f66f4fff4g12/6f4f444f4ff46f6ff6444f5f44ff4c",
  "ffffff6c4f44g12/4c4fe66d4ff4cfcfcc4c4fc47d5f556e6f6eg12/5ddf55cfcfcc5dfff56f6f66ffffff",
  "4cff4fffffff6e4f4cffffff655f5f645fc4655ff56fff6e645fc4757f55667f6664ff4464ff4f645f44ff",
  "ffff645fff6ffff6f4df5f65ffcfffffff6f5f44ffffff474f4cffffff674ff45fdf7ff64fc4575ff5676f",
  "6f464f4447ff46466fc4cfcfcc4f4ff46f6f66ffffff46ff44ffffff6e4f44ffffff474f7c454ff4454ff5",
  "cfcffc4f4ff6555f7defeffe454f7445ff77454f746f6f76455ffcff6f76454f7g13/6dff74ffffff7f7ff",
  "fffffff4f4ff46fef6fefcfceff5f55efefeeffffff4fff44ff4ff46fff446f6fffffff664f4f5f4fff44f",
  "fffff6f4f44ffffff555f5d444fc4676ff64fffcfffffff555f55666f6644ff44ccffec644f44dfcfcef64",
  "ff47f6ff7666f7f44ff6cffffffecdfccffffff454f6c444fc4454ff44fcf5c555fd5555f55666f66777f7",
  "744ff6444ff44cfffce444ff46f6f67444f5f66ff66ffffff6c4f44fffffff56ffefccffef55ff7ffcffef",
  "54ff6f55ff7f66ff6f44ff6f4fff6f45ff6ff4ff6f44fffff6ffef44ffff4fff6fffffffccffeffffff554",
  "f4c544fcf55fffc5fcfec544fdcf55f5d766f6e545f4c76ff6e54cf4c5f4f4c557ffdffefee54ff5f54ff4",
  "cffffff7c4f4f"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R10NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R10NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R10NegXMask2
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R10NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R10NegXMask4
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R10NegXMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R10NegXMask6
private noncomputable def m9 : Nat := certificateQuadGeo2R10NegXMask7
private noncomputable def m10 : Nat := certificateQuadGeo2R10NegXMask8
private noncomputable def m11 : Nat := certificateQuadGeo2R10NegXMask9
private noncomputable def m12 : Nat := certificateQuadGeo2R10NegXMask10
private noncomputable def m13 : Nat := certificateQuadGeo2R10NegXMask11
private noncomputable def m14 : Nat := certificateQuadGeo2R10NegXMask12
private noncomputable def m15 : Nat := certificateQuadGeo2R10NegXMask13
private noncomputable def m16 : Nat := certificateQuadGeo2R10NegXMask14
private noncomputable def m17 : Nat := (sunMask% ["g2592/"])
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := certificateQuadGeo2R10NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo2R10NegXMask16
private noncomputable def m20 : Nat := certificateQuadGeo2R10NegXMask17
private noncomputable def m21 : Nat := certificateQuadGeo2R10NegXMask18
private noncomputable def m22 : Nat := certificateQuadGeo2R10NegXMask19
private noncomputable def m23 : Nat := certificateQuadGeo2R10NegXMask20
private noncomputable def m24 : Nat := certificateQuadGeo2R10NegXMask21
private noncomputable def m25 : Nat := certificateQuadGeo2R10NegXMask22
private noncomputable def m26 : Nat := (sunMask% ["g2592/"])
private noncomputable def m27 : Nat := (sunMask% ["g2592/"])
private noncomputable def m28 : Nat := certificateQuadGeo2R10NegXMask23
private noncomputable def m29 : Nat := (sunMask% ["g2592/"])
private noncomputable def m30 : Nat := certificateQuadGeo2R10NegXMask24
private noncomputable def m31 : Nat := certificateQuadGeo2R10NegXMask25
private noncomputable def m32 : Nat := certificateQuadGeo2R10NegXMask26
private noncomputable def m33 : Nat := certificateQuadGeo2R10NegXMask27
private noncomputable def m34 : Nat := certificateQuadGeo2R10NegXMask28
private noncomputable def m35 : Nat := certificateQuadGeo2R10NegXMask29
private noncomputable def m36 : Nat := certificateQuadGeo2R10NegXMask30
private noncomputable def m37 : Nat := (sunMask% ["g2592/"])
private noncomputable def m38 : Nat := certificateQuadGeo2R10NegXMask31
private noncomputable def m39 : Nat := (sunMask% ["g2592/"])
private noncomputable def m40 : Nat := certificateQuadGeo2R10NegXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo2R10NegXMask33
private noncomputable def m41 : Nat := (sunMask% ["g2592/"])
private noncomputable def m42 : Nat := (sunMask% ["g2592/"])
private noncomputable def m43 : Nat := (sunMask% ["g2592/"])
private noncomputable def m44 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [59095, 167722, 16872, 6842, 60, 184559, 16990, 136252, 50288, 64946, 86137, 16929, 40255,
    180709, 17071, 44393, 44460, 22697, 7072, 179039, 6919, 124876, 44210, 68977, 213, 7062,
    78555, 44377, 17293, 63888, 40438, 201950, 140295, 163666, 29451, 98942, 87615, 7604, 34210,
    22546, 113163, 78002, 68455, 149968, 175034, 22639, 17515, 188306, 95922, 134162, 207022,
    59957, 975, 22836, 44957, 86221, 34394, 8438, 180161, 154603, 59918, 41153, 7792, 7855,
    120666, 23201, 51177, 28931, 44824, 17570, 125152, 18391, 175808, 192250, 44943, 31507, 18325,
    170075, 45142, 1388, 18218, 86192, 45091, 91854, 97548, 1367, 129317, 65166, 134427, 173970,
    60757, 96222, 59685, 25894, 25396, 17988, 1327, 115174, 29170, 95872, 69062, 24323, 77140,
    25978, 223836, 147440, 60438, 2095, 2872, 42591, 127577, 105939, 32213, 105847, 208799, 8620,
    138396, 26687, 10019, 68874, 35787, 10099, 10134, 185154, 134768, 167402, 11346, 61808, 19417,
    119382, 224395, 152080, 176640, 194661, 168442, 115325, 45634, 101710, 1982, 138310, 97986,
    129526, 164433, 3716, 213096, 9186, 92255, 146712, 60516, 121920, 175552, 136760, 51625,
    81203, 170733, 46810, 53603, 68399, 242763, 9983, 77304, 222410, 82270, 10000, 11835, 61690,
    216077, 152018, 109277, 81239, 84968, 120066, 87875, 136893, 35443, 74252, 61756, 102854,
    134585, 100482, 234536, 30129, 32636, 26284, 61851, 39148, 248989, 35883, 92940, 19431,
    121567, 180845, 18724, 160459, 53268, 88211, 85750, 1397, 89872, 8657, 29787, 73312, 156729,
    121840, 9180, 19135, 69441, 52048, 193479, 125576, 47299, 129897, 138539, 71201, 195407, 9229,
    158987, 40648, 163764, 26053, 151742, 87781, 32270, 69491, 155489, 96527, 9927, 46135, 109242,
    77342, 86544, 179248, 203490, 68653, 92750, 42731, 231778, 175901, 170617, 195438, 3531,
    121548, 93316, 41535, 226613, 221382, 18744, 67043, 180927, 109498, 35661, 53297, 229459,
    176774, 168461, 222651, 193651, 247737, 169553, 46528, 84482, 170370, 102728, 53580, 46742,
    140369, 118478, 61091, 82239, 105914, 35558, 10432, 30189, 69683, 217500, 242249, 54640,
    188903, 12214, 253182, 70827, 235719, 197748, 109654, 74606, 147472, 62277, 265514, 109704,
    190441, 88443, 202112, 145766, 31406, 180227, 138765, 54991, 54995, 185580, 116202, 165341,
    159900, 116232, 236749, 20586, 20597, 42813, 214995, 36260, 88643, 20629, 116325, 135127,
    12968, 20671, 138817, 12992, 207219, 245274, 79174, 151382, 55529, 192800, 110230, 230482,
    96964, 20885, 262151, 75017, 118907, 226526, 93528, 228909, 156831, 265798, 20961, 240259,
    255559, 204436, 100212, 55872, 116674, 205773, 204504, 203570, 5221, 5243, 42977, 43007,
    21250, 255077, 173792, 223722, 158113, 257526, 122896, 221710, 116856, 21350, 136187, 211546,
    206135, 228479, 94061, 176028, 231485, 204762, 252093, 100633, 75550, 243153, 14866, 202582,
    14889, 262161, 166126, 236125, 107521, 189153, 260943, 14935, 213813, 104515, 173365, 188147,
    5961, 132288, 171880, 48955, 98525, 72176, 6242, 171997, 63154, 108488, 63197, 229380, 252791,
    245695, 232837, 230614, 208357, 126450, 208418, 33162, 262177, 206956, 40731, 186811, 98698,
    177938, 30656, 63460, 191778, 155098, 234744, 77789, 234045, 222310, 236170, 215482, 205256,
    140070, 245508, 215504, 80637, 182861, 89032, 83741, 221306, 230267, 189017, 245709, 77842,
    240829, 180538, 15986, 196636, 220537, 191957, 58237, 235234, 70221, 70236, 16332, 95538,
    254814, 133634, 168297, 208588]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [172496, 262242, 248664, 248053, 248079, 264611, 255286, 223783, 169880, 245737, 105612, 238256,
    210766, 203909, 124524, 127311, 187141, 222040, 247265, 176238]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [22267, 41968, 68778, 25172, 31196, 33567, 22446, 22488, 40272, 28034, 167129, 29371, 28441,
    163648, 33989, 80674, 44404, 22685, 43927, 158475, 149853, 95947, 17120, 16964, 97625, 22498,
    50395, 59352, 63994, 350, 31409, 78572, 89728, 17438, 207069, 33628, 24499, 34064, 29401,
    98927, 43480, 1041, 179140, 72458, 59616, 164232, 25349, 87392, 65015, 158495, 60286, 17454,
    134081, 50802, 25493, 115054, 194033, 125011, 59945, 179957, 59730, 127330, 107674, 91644,
    33694, 59598, 72731, 18090, 184430, 193561, 24269, 80822, 174402, 120527, 50539, 114285,
    84450, 84633, 127152, 31786, 65062, 124989, 179126, 137777, 45601, 18016, 59675, 72957,
    184252, 136075, 24292, 95888, 174484, 46391, 45049, 25906, 81454, 100401, 17745, 187774,
    78739, 192260, 45237, 50573, 208783, 40556, 23259, 73289, 136302, 201138, 203869, 121830,
    113870, 61584, 221365, 192423, 182281, 35822, 53976, 53127, 96199, 189717, 25884, 66272,
    38583, 120853, 1205, 7483, 81484, 1354, 18377, 120713, 120800, 42079, 170107, 25960, 150028,
    121793, 61384, 10890, 195209, 190032, 61422, 212133, 172860, 45321, 69431, 134671, 52088,
    150536, 45852, 149331, 147739, 121326, 45979, 146688, 86332, 155412, 86261, 9267, 170465,
    141380, 155798, 40059, 125332, 32049, 19272, 19879, 184818, 9877, 92579, 86610, 100459,
    154696, 78089, 113407, 78989, 61651, 87867, 120028, 138206, 159593, 211277, 142373, 32557,
    228161, 136648, 82348, 142392, 82402, 179993, 135920, 115618, 183351, 173131, 102888, 61993,
    62015, 226421, 127694, 234486, 54188, 54195, 7735, 1129, 19591, 91659, 44836, 59839, 50996,
    43592, 41195, 134445, 19641, 102333, 51947, 182238, 120930, 179979, 73479, 64392, 170211,
    127555, 207380, 194062, 130268, 60899, 121250, 28136, 173033, 99012, 66795, 51749, 51765,
    51780, 176471, 23336, 164452, 80879, 2320, 170348, 51828, 129607, 213144, 18630, 170491,
    147592, 61065, 149892, 145657, 114383, 9869, 19310, 149371, 29802, 46118, 176400, 179459,
    196940, 20014, 9404, 250994, 211256, 140472, 9957, 189613, 47439, 101151, 164940, 11043,
    87841, 147757, 53733, 225048, 10055, 102829, 246362, 151230, 96853, 43712, 113441, 109439,
    53064, 120122, 101738, 106001, 91462, 185402, 170691, 108567, 35166, 86779, 176257, 65571,
    134831, 79500, 220635, 170890, 114647, 211016, 180218, 236625, 142570, 116210, 204243, 142732,
    115071, 55315, 4701, 157723, 90806, 217603, 265176, 263429, 85320, 246478, 165491, 143099,
    143111, 36584, 247861, 137077, 103809, 255030, 259538, 265815, 93604, 98433, 55998, 97709,
    233480, 21201, 43008, 237310, 210371, 97008, 247930, 136448, 123052, 181561, 21424, 203262,
    197941, 230839, 67563, 216677, 246707, 14902, 233561, 243003, 171825, 171840, 97134, 148616,
    153603, 205006, 106995, 94641, 173412, 231987, 193984, 104856, 244485, 206696, 57683, 15667,
    166546, 258856, 105260, 76226, 233012, 215550, 262199, 257434, 105373, 30733, 95479, 112034,
    230314, 238592, 158313]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6785]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 63763, 24006, 43424, 22322, 78669, 7026, 167734, 8280, 63917, 65783, 27937, 44975, 1222,
    140283, 34296, 40957, 184234, 141827, 8204, 102157, 24101, 34581, 141246, 127394, 89711,
    40328, 7777, 34161, 17548, 201123, 68471, 138047, 105935, 184753, 61739, 52747, 248440, 61857,
    216319, 179268, 59781, 51486, 38893, 17778, 184641, 124938, 192490, 162347, 46427, 156799,
    173743, 151946, 66366, 38820, 150554, 206451, 9332, 156623, 11129, 66478, 102902, 122121,
    242015, 140573, 83126, 153080, 257965, 225989, 201473, 156544, 141019, 258040, 89436, 187195]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16844, 22254, 24006, 31251, 33634, 163991, 59179, 27937, 22318, 51195, 43397, 86074, 180106,
    141827, 163972, 158450, 140283, 51070, 141246, 127394, 24053, 50461, 51486, 1031, 86179,
    45191, 201312, 91976, 156795, 184753, 98959, 53645, 109110, 61739, 46216, 52751, 59458, 59781,
    51332, 17964, 18310, 167324, 78809, 59656, 84468, 134143, 8154, 31480, 2718, 8687, 60823,
    192490, 45328, 188331, 173743, 66366, 155407, 46503, 150554, 121891, 125603, 102250, 189989,
    9332, 121431, 217440, 92676, 170526, 28236, 66478, 183361, 113457, 216319, 32673, 242015,
    24840, 83126, 237620, 131094, 188970, 153080, 217162, 204931, 204979, 157005, 63147, 104772,
    94798, 132654, 220523, 141036, 258040, 245044, 89436, 187195]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6785]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27, 59110, 24006, 63763, 22330, 25158, 31235, 163648, 24101, 22488, 149853, 107146, 43424,
    63917, 6890, 44404, 43927, 7026, 28440, 97625, 59352, 50395, 120527, 167178, 16964, 189100,
    208757, 189754, 87647, 150489, 96072, 40957, 154589, 214727, 203418, 91644, 179140, 141246,
    158495, 43909, 141827, 68001, 34161, 24499, 1113, 17548, 89711, 105877, 8290, 41031, 40556,
    44975, 87413, 1222, 7483, 164233, 187774, 28566, 7777, 1031, 34581, 173996, 164219, 72957,
    184252, 136075, 31351, 100401, 65062, 115052, 170107, 203963, 31480, 26378, 46391, 100475,
    185029, 159593, 35822, 120122, 59781, 51332, 200700, 18310, 38583, 19591, 25906, 182238,
    127549, 2835, 113870, 217364, 170226, 51765, 19775, 9780, 69273, 19215, 155240, 189275,
    170465, 213144, 206451, 170491, 187419, 145657, 212490, 11129, 11177, 151230, 66478, 85022,
    98813, 61857, 43734, 92949, 167903, 203156, 130101, 53184, 82540, 107674, 1205, 45237, 222543,
    9629, 41195, 203486, 19641, 201138, 209254, 150028, 137992, 203869, 134464, 28136, 3708,
    134671, 121312, 160345, 185100, 70765, 213238, 40059, 34842, 217349, 149892, 32049, 86529,
    184818, 52711, 120050, 246362, 119567, 114581, 39950, 85729, 53093, 101253, 106001, 127694,
    114204, 190275, 65562, 234486, 128860, 206890, 4268, 236625, 12983, 62393, 62402, 250932,
    83269, 246470, 264504, 36584, 47956, 5157, 93604, 97709, 211476, 21201, 257965, 43141, 37058,
    207981, 181561, 14298, 214543, 203263, 236865, 56519, 161244, 156981, 168199, 259395, 223240,
    261742, 221844, 244239, 243966, 70072, 186681, 172084, 178020, 178035, 262277, 76226, 238141,
    95479, 145080, 264148, 166833, 208572, 178132, 238409, 161970, 218920, 264881, 265828, 168713,
    187133, 200062, 89436, 187195, 256973, 58771, 76689]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [169376, 68778, 33628, 31196, 22498, 40272, 65779, 158475, 29371, 78669, 80674, 141687, 17120,
    33567, 167734, 78572, 24269, 68343, 25507, 8204, 25493, 127373, 22685, 127330, 59945, 207069,
    25349, 43480, 1041, 25567, 1129, 114285, 72731, 40481, 87392, 192260, 45049, 184641, 1354,
    33694, 8314, 68471, 149331, 23336, 155798, 120028, 138206, 96601, 192423, 129649, 192604,
    142373, 142392, 248440, 101738, 226421, 51486, 76996, 174484, 66272, 120853, 45221, 18377,
    1293, 120800, 84450, 29401, 184234, 172792, 38742, 223874, 66663, 157230, 149284, 207380,
    200723, 170290, 127811, 60899, 138047, 99018, 45852, 52108, 51780, 86332, 9267, 200180, 61065,
    87841, 82297, 80044, 89935, 102829, 52747, 82348, 204072, 136840, 183351, 10377, 216319,
    91462, 170691, 262000, 153080, 55998, 210371, 122958, 233561, 239276, 97134, 80543, 157005,
    205006, 106995, 208283, 231987, 104848, 244485, 104885, 201089, 124014, 199725, 262201,
    257434, 112034, 208597, 263732]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [70274, 23965, 22212, 169376, 430, 25079, 25026, 70599, 65779, 41107, 78568, 450, 17104, 29142,
    173950, 25729, 70711, 44147, 1129, 40774, 60196, 29225, 50733, 8044, 78777, 208783, 86075,
    81661, 96055, 120405, 127587, 92321, 63875, 59401, 42232, 184641, 65177, 184234, 73262, 8463,
    169541, 218684, 66094, 125494, 45494, 86333, 147592, 212415, 26702, 3179, 129649, 89935,
    146965, 121512, 10375, 10429, 151239, 70466, 12047, 153080, 261479, 123008, 56384, 171593,
    114060, 140916]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [44111, 68778, 39790, 25026, 7003, 16953, 76866, 29142, 33628, 65779, 158475, 145440, 41994,
    87392, 17104, 125056, 31196, 198057, 135849, 51196, 59458, 81661, 8314, 63875, 60196, 167316,
    29225, 45191, 50733, 51362, 129597, 106665, 155798, 87841, 109110, 3179, 92676, 129649,
    192604, 93246, 51486, 76996, 167250, 43480, 33694, 184234, 149284, 207380, 200723, 170290,
    125494, 121246, 60899, 45852, 52108, 163736, 168045, 23059, 46017, 9267, 147592, 206467,
    82297, 26702, 89935, 52751, 69567, 146965, 204072, 170691, 70466, 12047, 262000, 4284, 165491,
    213707, 161148, 48897, 171825, 111406, 194457, 204979, 201103, 240910, 241957, 261782, 260329,
    262201, 172359, 145268]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [70282, 23965, 169376, 25026, 430, 25079, 31761, 70599, 87392, 141687, 22498, 146650, 17104,
    34007, 450, 78572, 158475, 7163, 59419, 207069, 151107, 23985, 78669, 25493, 22685, 18377,
    72731, 208783, 127373, 22291, 127330, 1041, 86075, 1129, 112341, 127587, 155798, 102829,
    180767, 43480, 45049, 25567, 118430, 184641, 59839, 33694, 184234, 73262, 38742, 207380,
    127811, 45979, 46645, 9267, 138206, 25858, 142396, 204072, 183351, 102888, 91462, 64558,
    18799, 262002, 263431, 232061, 171593, 37195, 241957]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27, 24006, 63763, 22267, 39790, 68778, 7003, 33634, 65779, 63917, 31196, 24053, 22488, 158475,
    149853, 33628, 16964, 44404, 28440, 22685, 59458, 7011, 87392, 43397, 97625, 50395, 25507,
    156713, 98927, 18160, 125056, 189100, 34064, 78572, 63875, 134095, 140283, 17120, 1222, 72731,
    141827, 29401, 158495, 72458, 194033, 24499, 141246, 174248, 43480, 1031, 91644, 8290, 187774,
    51486, 38893, 173996, 114285, 7483, 168826, 107674, 38583, 45191, 44836, 33694, 84468, 42079,
    115052, 8314, 159593, 35822, 92949, 78739, 59781, 167324, 45237, 81454, 72957, 23000, 31480,
    149284, 45852, 185129, 61739, 120028, 82297, 120050, 96601, 92676, 192423, 129649, 172958,
    109420, 242802, 70466, 174484, 18310, 1293, 51144, 170107, 25960, 10890, 91966, 195209,
    127549, 127555, 45321, 170290, 60899, 19119, 2190, 52088, 173735, 99018, 150554, 51765, 51780,
    23336, 185100, 80879, 152161, 170465, 155798, 213144, 170491, 147592, 217349, 134337, 9332,
    145657, 19879, 87841, 109110, 189241, 138206, 192604, 52751, 69567, 66478, 19380, 10305,
    120122, 4005, 53093, 164845, 102902, 127694, 114204, 112416, 10578, 203168, 10611, 66272,
    120853, 40631, 184832, 8687, 157230, 209254, 73479, 192490, 207380, 26007, 134464, 212133,
    200723, 45328, 130268, 28136, 32111, 108935, 112876, 66366, 170226, 149331, 52108, 108107,
    2320, 189275, 89765, 9267, 174663, 184753, 40059, 198216, 206467, 149892, 32049, 10055,
    142373, 195421, 96853, 53064, 61912, 113457, 200213, 216319, 106001, 11486, 170691, 203741,
    134801, 128860, 60653, 11604, 176294, 202104, 251879, 71877, 116210, 142732, 85305, 55315,
    69812, 12940, 231916, 165491, 129060, 5157, 241607, 265815, 110612, 216425, 55998, 97709,
    37011, 210371, 196134, 14141, 37058, 181561, 113555, 199424, 230839, 204931, 233561, 239276,
    97134, 204979, 157005, 202612, 173412, 231987, 97228, 235481, 206678, 104848, 15370, 186681,
    124000, 104932, 262277, 76226, 133376, 233012, 182029, 260329, 262201, 58050, 257434, 30733,
    97796, 258040, 133666, 248234, 249372, 206231, 265828, 91265, 187133, 262208, 89436, 187195,
    58771, 210777, 205529]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39821, 41968, 25172, 29142, 33989, 22446, 40272, 350, 28034, 163991, 22472, 59352, 41994,
    89728, 135849, 29371, 44708, 79683, 207069, 179957, 43927, 86074, 179140, 42019, 164232,
    163648, 127330, 45601, 95888, 86063, 184252, 125015, 46391, 86179, 45049, 78809, 59656,
    120800, 84450, 170420, 92321, 170526, 136648, 22318, 25884, 50539, 983, 120713, 127152,
    184937, 79893, 150028, 61422, 172860, 194062, 113870, 46503, 38820, 121326, 51828, 86332,
    102250, 86261, 141380, 18630, 98959, 61065, 189989, 28236, 173131, 183361, 102888, 53127,
    91462, 86779, 54195, 140573, 24840, 217621, 265176, 256842, 21201, 97008, 217162, 171825,
    240015, 162682, 105373, 95479, 112034, 209271]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [44111, 63735, 39798, 40272, 29142, 31235, 22330, 41994, 87647, 135849, 163648, 72370, 16953,
    7026, 163991, 164219, 40957, 44708, 40774, 43927, 28566, 96072, 184252, 44975, 164200, 50733,
    29528, 31351, 87413, 78809, 89711, 182375, 106665, 155232, 46017, 26702, 86074, 25906, 34161,
    51362, 134441, 19641, 180126, 192305, 113870, 38820, 121326, 163736, 19215, 60504, 52711,
    3179, 64509, 93246, 262000, 140573, 62402, 93604, 171825, 111406, 194461, 168199, 153603,
    240910, 210589]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [44111, 39821, 77901, 63735, 63832, 27920, 39798, 29142, 22330, 173674, 28034, 41994, 29371,
    135849, 22472, 16953, 44708, 7026, 42019, 65818, 59656, 40774, 983, 78809, 147523, 182375,
    106665, 155232, 92321, 189989, 170526, 195073, 86074, 87413, 60332, 51362, 79893, 180126,
    38820, 217341, 107772, 98959, 3179, 64509, 54195, 262000, 140573, 62402, 191174, 171825,
    111406, 126445, 210589]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [41968, 22330, 43424, 31235, 40272, 59352, 29371, 167178, 24101, 7026, 8204, 89728, 7351,
    207069, 179957, 28566, 179140, 40957, 164233, 125011, 25349, 43927, 7777, 44975, 184252,
    136075, 163648, 127330, 95888, 87413, 25906, 120800, 96072, 40481, 125332, 46391, 45049,
    78809, 84450, 89711, 201123, 170420, 121326, 155232, 92321, 147757, 52711, 61857, 53127,
    179268, 50539, 192260, 45221, 120713, 100401, 34161, 51362, 208783, 31551, 184937, 150028,
    137992, 194062, 113870, 46503, 38820, 176471, 28538, 51828, 86332, 86261, 18630, 206451,
    61065, 156623, 87867, 80044, 151230, 136648, 183351, 10377, 102888, 91462, 167903, 86779,
    54195, 140573, 217621, 265176, 93604, 233480, 21201, 257965, 97008, 207981, 203263, 171825,
    156981, 168199, 263809, 153603, 201473, 244485, 156544, 95479, 112034, 209271, 209074, 63654]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [6785]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [6785]
private theorem eq18 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [6842, 39790, 24006, 59110, 16834, 135849, 64956, 6890, 28408, 63917, 7026, 50395, 65779, 76866,
    7003, 59152, 63875, 28440, 40774, 167828, 29142, 44393, 97891, 16964, 89667, 29460, 38506,
    86137, 188733, 7062, 29528, 59685, 65177, 214727, 150980, 68439, 170040, 96016, 218945, 59781,
    86192, 70946, 72869, 155314, 22546, 168826, 40892, 210790, 235528, 72769, 179186, 115113,
    31790, 87658, 184721, 38608, 66272, 1363, 208759, 43465, 665, 149968, 233164, 91644, 115172,
    1222, 65983, 25507, 24292, 50733, 189100, 59673, 65123, 25336, 44708, 73003, 169467, 1139,
    43821, 108850, 59922, 201967, 8350, 31480, 24316, 68088, 120853, 150489, 113585, 192250,
    65151, 29704, 207018, 29430, 60196, 167316, 45091, 117585, 18160, 51320, 8290, 1031, 840,
    8044, 78777, 18218, 23198, 32201, 8775, 25782, 151847, 164433, 183053, 25656, 60991, 52108,
    197552, 71387, 180126, 134456, 96248, 200723, 173015, 2835, 125494, 45328, 77230, 92000,
    120405, 9180, 212473, 147868, 45408, 217341, 106665, 65440, 163736, 2320, 107772, 45494,
    92256, 152161, 9332, 168970, 66663, 78823, 203486, 119362, 29946, 157216, 146433, 255996,
    137992, 77174, 19006, 9104, 168461, 134464, 9154, 113341, 8832, 42577, 64401, 45780, 182375,
    68621, 129597, 34675, 170449, 198747, 195358, 18592, 125315, 60504, 155240, 19230, 121382,
    46017, 174671, 198216, 51599, 73547, 136760, 84581, 42670, 23446, 30061, 96623, 178369,
    134585, 195421, 226639, 10164, 200917, 96834, 30181, 32355, 4095, 77989, 82138, 194661,
    184937, 178310, 115333, 149284, 190019, 29974, 47299, 168045, 9289, 208799, 240294, 187419,
    8612, 40079, 30007, 163764, 86610, 178443, 129932, 52631, 179208, 10000, 84968, 26189, 136893,
    89935, 96323, 35822, 146965, 10109, 26757, 105966, 47086, 40101, 30084, 190267, 92895, 66569,
    109420, 242802, 182289, 61808, 125734, 231778, 157086, 200213, 122043, 54074, 101253, 106001,
    185352, 248999, 167903, 180835, 10463, 134801, 106790, 180927, 53268, 70466, 60673, 217193,
    74103, 32718, 88017, 159498, 129750, 226484, 11682, 34938, 108181, 41572, 92498, 10732, 54275,
    126992, 11781, 2667, 162374, 164682, 91425, 8687, 8569, 137478, 9869, 66839, 47346, 107305,
    52192, 52596, 242767, 155497, 9427, 147896, 170507, 185129, 3179, 129649, 77390, 185327,
    66478, 92450, 29845, 173077, 46264, 47615, 216301, 184065, 39078, 19380, 39091, 11466, 61912,
    93303, 20375, 102902, 92949, 226615, 221382, 30206, 99501, 216287, 10503, 90128, 66594, 10630,
    142046, 122355, 88286, 68201, 121653, 128820, 82599, 112452, 18876, 134403, 165089, 127774,
    40568, 92579, 129944, 85724, 190299, 192562, 106764, 119735, 200955, 93246, 100509, 214750,
    136919, 82399, 160097, 35558, 119382, 103062, 53093, 179268, 96892, 149463, 125374, 183592,
    145712, 10674, 117948, 242249, 103169, 253182, 198951, 228241, 259360, 54724, 231335, 257473,
    240883, 236356, 12340, 106818, 85204, 74606, 4172, 109679, 160078, 265514, 109704, 180212,
    262000, 31406, 4284, 244518, 179290, 36037, 70495, 116183, 235893, 258872, 190487, 236499,
    190510, 165221, 136417, 165237, 214910, 248734, 190547, 232754, 12758, 249444, 171063, 71855,
    12806, 88582, 62369, 62393, 62402, 55529, 152595, 162474, 127020, 211061, 156387, 165588,
    138984, 233332, 39471, 83557, 165611, 98377, 246562, 13587, 119075, 47785, 113511, 237367,
    13699, 80143, 108260, 47882, 264857, 188970, 55787, 222868, 5157, 212828, 116674, 67319,
    203570, 55953, 146889]
private theorem eq19c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [251976, 103856, 155757, 27361, 153088, 36890, 237818, 36896, 107869, 108360, 253441, 236463,
    196040, 199358, 143692, 262062, 262064, 180393, 207911, 108391, 211476, 14103, 30379, 226531,
    98465, 261516, 43141, 123008, 37078, 253078, 163572, 165869, 211544, 183923, 99946, 246599,
    140779, 227192, 249081, 261533, 79380, 216533, 186295, 111059, 259200, 14376, 217170, 78537,
    104144, 137167, 128194, 5566, 237879, 262479, 253900, 161316, 123315, 123336, 253163, 224777,
    247396, 217896, 5677, 161347, 123519, 230062, 80290, 33001, 131816, 56647, 21501, 48684,
    80325, 107481, 224866, 104338, 111281, 137489, 131946, 245760, 132008, 219793, 191309, 75517,
    216972, 204931, 56898, 232849, 191328, 5916, 194457, 168199, 173344, 15036, 235081, 161529,
    98543, 100024, 166250, 43183, 135486, 94564, 123647, 219866, 221777, 213870, 146112, 104663,
    15186, 119318, 15215, 15220, 259869, 217276, 182724, 173412, 232815, 208283, 263252, 104754,
    211888, 252789, 205035, 192967, 135547, 193971, 197234, 232837, 221844, 181800, 117416,
    233962, 132710, 15407, 243962, 123975, 139665, 126450, 186681, 237986, 262258, 124040, 94958,
    39536, 100682, 208447, 105046, 227000, 144753, 15542, 139867, 6676, 139898, 259273, 6731,
    205161, 6755, 132970, 215482, 220948, 258856, 178035, 240910, 181958, 245709, 135699, 205338,
    180538, 197684, 197347, 30723, 254621, 83846, 105399, 235788, 154414, 163085, 180507, 76367,
    173565, 30763, 39611, 133549, 187020, 197392, 253974, 95479, 228091, 112057, 223417, 218492,
    172471, 133634, 172496, 173608, 21918, 238409, 197431, 58434, 218920, 248053, 240111, 231827,
    58562, 16588, 30782, 133771, 58722, 89436, 89447, 38301, 172652, 210777, 202912, 240237,
    65775, 22076, 145361, 196770, 234371, 90856, 28358, 178258, 145429, 244043, 239171, 210719,
    90652, 151515]
private theorem eq19c450 : m19c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [167722, 44111, 39798, 63763, 39821, 22330, 27920, 63832, 63735, 100704, 25127, 40423, 41994,
    136252, 6919, 68977, 43397, 22472, 40255, 16953, 72655, 40274, 44460, 28034, 65818, 17176,
    16990, 97625, 22697, 6972, 79683, 158450, 44404, 50493, 16929, 24053, 124876, 24071, 33628,
    17293, 173674, 50461, 31461, 147523, 40515, 28195, 247467, 25261, 163666, 25218, 198057,
    73036, 8229, 96001, 96220, 90898, 158495, 78606, 156713, 203422, 134143, 45237, 141246,
    134081, 43413, 25485, 78739, 25894, 38893, 983, 84468, 63888, 40959, 115052, 170107, 59458,
    95873, 86351, 120666, 8030, 29170, 18310, 164021, 7792, 17596, 87413, 45221, 60759, 91854,
    125152, 60027, 7855, 172780, 79893, 192465, 156748, 2872, 170465, 46137, 92676, 203490, 3853,
    51486, 44943, 86063, 22836, 86074, 91659, 33694, 18391, 43943, 8314, 1501, 189904, 156783,
    9145, 73159, 32111, 173735, 38795, 125576, 174521, 82239, 101157, 87875, 52751, 92750, 85866,
    130314, 97614, 26804, 31382, 60653, 18829, 173970, 44947, 24323, 170075, 125056, 1293, 77128,
    23000, 222543, 115362, 219174, 81740, 8749, 80784, 101710, 200718, 51986, 34726, 19119,
    169553, 9186, 51765, 3032, 71201, 108107, 185100, 80879, 60516, 189275, 89765, 84482, 40648,
    40059, 217349, 19879, 115511, 106775, 164728, 82270, 78989, 109110, 118504, 152018, 120050,
    120067, 159593, 234080, 190092, 61756, 105914, 100482, 134768, 253380, 47105, 2434, 99601,
    53878, 92477, 147007, 52940, 53221, 164655, 198847, 176294, 53327, 54640, 181033, 243286,
    181051, 195673, 203532, 219368, 147054, 221508, 195719, 199108, 79174, 184124, 229549, 216369,
    183715, 235988, 242475, 75201, 13978, 157142, 14678, 56764, 188620, 48839, 264688, 111406,
    166173, 173365, 5961, 204979, 260571, 104694, 150832, 265841, 31127, 225409, 205256, 210589,
    15902, 261782, 76276, 105391, 186998, 76385, 252456, 166755, 263550, 203909, 187195]
private theorem eq20 : m19 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 167106, 28372, 6825, 180709, 22267, 158475, 22505, 17005, 77901, 79442, 453, 17184, 87392,
    91839, 42019, 16914, 59992, 69567, 31196, 124836, 135891, 17570, 114285, 29401, 69184, 189989,
    87841, 106714, 195073, 194704, 51204, 1397, 210729, 142373, 141943, 152080, 10578, 140573,
    157633, 241607, 5243, 78245, 207844, 210361, 48897, 187133]
private theorem eq21 : m20 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 28372, 29125, 64998, 44142, 188282, 22654, 17184, 31235, 68074, 79442, 51196, 22505, 70649,
    97843, 137394, 180709, 91839, 87672, 87647, 124973, 189808, 89711, 38737, 86381, 184467,
    160411, 185224, 101975, 7483, 18925, 18050, 72850, 59508, 18123, 77965, 2807, 210729, 214801,
    184775, 53786, 125702, 130303, 109407, 234856, 115659, 108062, 200301, 227580, 241607, 207844,
    48897, 248468, 162043]
private theorem eq22 : m20 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [6825, 72356, 22267, 17005, 77901, 29125, 64998, 44142, 22654, 30925, 17184, 79442, 31235,
    87392, 16914, 97843, 124836, 135891, 91839, 187368, 179126, 40857, 22505, 453, 50668, 949,
    167239, 137394, 391, 28612, 44633, 50585, 87647, 31942, 77965, 74194, 107057, 22912, 45039,
    31351, 7654, 18050, 25490, 124973, 73312, 2016, 184775, 92602, 29249, 84938, 142373, 130303,
    194806, 32696, 200301, 99088, 241607, 103897, 207844, 234160, 210361, 250975, 239129, 233844]
private theorem eq23 : m20 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 167106, 28372, 31235, 180709, 22505, 70711, 60, 87392, 140295, 51196, 68074, 70620, 145440,
    70649, 34161, 42019, 87647, 16914, 17570, 129317, 34210, 50585, 89711, 121246, 147592, 87841,
    106714, 69567, 10578, 175808, 176640, 41195, 77965, 86381, 121840, 113870, 210729, 102854,
    53786, 125702, 141943, 121992, 163422, 234856, 170691, 152080, 165491, 241607, 93604, 207844,
    161148, 48897, 89032, 187133]
private theorem eq24 : m20 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [30836, 44111, 39798, 44142, 22330, 179075, 27920, 100704, 63735, 44210, 43397, 28416, 137394,
    40857, 50505, 31235, 145440, 24053, 225585, 391, 70711, 217309, 28034, 25079, 192213, 212459,
    105821, 59289, 31195, 33613, 68074, 124849, 81320, 17188, 25261, 50648, 25570, 244917, 86038,
    203422, 78568, 134143, 44722, 18310, 86063, 87647, 124973, 184425, 176630, 189808, 65918,
    8229, 59753, 158907, 72676, 28669, 211173, 167239, 70912, 90898, 99322, 29170, 101975, 96001,
    70747, 60757, 84468, 31453, 23239, 29360, 51332, 22929, 59992, 87672, 7669, 18925, 117553,
    89711, 194728, 167195, 51472, 60178, 120875, 43413, 124913, 7445, 229270, 107592, 102463,
    197796, 32049, 60060, 38638, 24531, 125004, 8314, 121164, 189904, 106041, 121311, 185100,
    227429, 189980, 84690, 160411, 73426, 234080, 52747, 92834, 93284, 17964, 18016, 200700,
    31351, 87413, 41241, 91839, 18050, 34345, 72907, 189884, 77965, 60368, 84644, 150924, 162296,
    112851, 38795, 154637, 138358, 108616, 52176, 129612, 214801, 170465, 80904, 18646, 46093,
    96475, 229794, 79822, 26702, 86080, 121992, 157335, 147007, 185224, 115659, 19518, 100820,
    3566, 62061, 212942, 164903, 125408, 7959, 22832, 73268, 141854, 184467, 136800, 8749, 8555,
    64439, 19192, 195508, 138109, 69459, 78712, 46681, 184775, 92323, 187782, 142146, 92602,
    29831, 84898, 70388, 26609, 241516, 78989, 183285, 109110, 61690, 82304, 46939, 2417, 42485,
    30097, 109407, 203456, 176880, 47153, 159033, 100538, 113474, 18702, 18829, 12047, 250776,
    127148, 53330, 20441, 195599, 32749, 141322, 71356, 10819, 181051, 260082, 82724, 134975,
    157601, 118863, 118602, 200301, 190590, 227580, 165256, 193296, 252493, 194923, 139449, 62864,
    56711, 14759, 154892, 62965, 206370, 201461, 112981, 219825, 5897, 178881, 245139, 118971,
    211142, 128302, 97165, 15164, 75793, 236477, 202634, 75903, 182809, 187603, 153983, 101500,
    154106, 226141, 89032, 137350, 105338, 160200, 214117, 252217, 23848, 234299, 135770, 111990,
    253660, 149059, 172577, 253327, 76723, 259108, 58926, 89578, 89647, 124762, 167095]
private theorem eq25 : m19 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [6785]
private theorem eq26 : m25 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [6785]
private theorem eq27 : m25 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [59088, 63763, 59433, 65818, 22654, 29355, 30853, 107146, 126792, 31893, 44255, 22697, 22505,
    64998, 59271, 158444, 108758, 17293, 98986, 41986, 137418, 84598, 141246, 40274, 25366, 59458,
    68816, 44633, 34426, 25063, 44404, 40515, 18391, 34241, 65093, 211160, 81740, 189275, 44307,
    40254, 7465, 45039, 51105, 86351, 86481, 220833, 38921, 222543, 86381, 162328, 219174, 195407,
    106732, 164474, 89765, 76964, 52612, 46137, 53689, 192428, 127183, 53221, 194806, 121100,
    38865, 260884, 183835, 227492, 79148, 141453, 148091, 220698, 70006, 56764, 180189, 202612,
    172164, 238953, 50100]
private theorem eq28 : m25 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [6785]
private theorem eq29 : m25 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [44111, 39798, 63763, 39821, 44142, 29125, 63832, 27928, 33523, 72356, 79442, 179075, 63735,
    100704, 65818, 158444, 64998, 225585, 43397, 40857, 173674, 193039, 22654, 41994, 17293,
    22505, 40423, 137418, 24053, 145440, 22697, 212459, 391, 28551, 28034, 6972, 25063, 79683,
    158450, 40515, 59271, 28416, 167195, 137394, 40254, 16953, 247467, 44404, 69093, 96411,
    147557, 31942, 44147, 96001, 137665, 220833, 187368, 115163, 17941, 25261, 95998, 86063,
    38893, 90896, 203422, 134143, 115054, 167239, 8332, 44998, 91839, 983, 7851, 18391, 72907,
    43413, 97843, 87647, 40274, 17184, 51105, 84468, 134081, 44609, 124973, 28669, 184425, 189808,
    89711, 170156, 73090, 59458, 164021, 87672, 7669, 51083, 44657, 7902, 78739, 95873, 86074,
    120754, 45221, 91854, 96220, 86351, 120875, 84810, 141246, 59508, 25490, 229270, 31846, 38737,
    101710, 212142, 156748, 84700, 84938, 121992, 62061, 29360, 101975, 22836, 7465, 31351, 24323,
    91659, 18925, 44633, 8314, 77965, 86381, 79893, 1501, 192465, 162296, 81740, 34726, 125269,
    108107, 189275, 84482, 40059, 80904, 184818, 60560, 29249, 20079, 230406, 46137, 241516,
    61716, 102780, 87875, 92676, 202020, 253380, 11914, 85866, 109407, 3853, 176880, 147003,
    176742, 53221, 108062, 142256, 10782, 46325, 142065, 164184, 22912, 18310, 22937, 45039, 1293,
    18050, 34345, 77128, 7445, 222543, 60368, 219174, 168017, 200718, 9145, 145490, 19119, 112851,
    8555, 185100, 19192, 173755, 60516, 89765, 40648, 184775, 76964, 179504, 160411, 178424,
    115511, 92602, 247480, 52612, 70388, 164728, 26609, 183285, 35748, 120067, 234080, 190092,
    20225, 53786, 125702, 30097, 130303, 168069, 92477, 127183, 78876, 194806, 100820, 176679,
    108071, 20441, 3646, 81116, 74148, 32749, 181051, 260884, 183833, 227492, 118602, 221508,
    227580, 254881, 82993, 160728, 216369, 152939, 235988, 181446, 143383, 131362, 242475, 244976,
    128210, 33013, 14678, 220698, 250975, 250976, 180189, 132092, 75770, 252758, 33077, 236477,
    212674, 31142, 63405, 226141, 239569, 252217, 233817, 263550, 198307, 89196, 162043, 89578]
private theorem eq30 : m19 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [167722, 6825, 77901, 22330, 6919, 25127, 17005, 108758, 44460, 30925, 135891, 97625, 170107,
    31461, 25633, 68977, 50668, 72655, 24071, 28612, 198057, 158495, 50585, 8229, 121247, 203490,
    26804, 33628, 44943, 25894, 45237, 60027, 34213, 51932, 41195, 78417, 2872, 173735, 170465,
    19879, 101157, 152018, 46939, 86715, 134768, 219368, 199108, 13096, 229549, 75040, 241607,
    36809, 261782]
private theorem eq31 : m30 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [59088, 30853, 22330, 6825, 31761, 108758, 59289, 30925, 50411, 64012, 25079, 81320, 84598,
    24531, 7326, 80770, 31195, 217309, 33751, 50585, 31871, 60096, 233187, 10819, 33613, 7959,
    28612, 70747, 60060, 86481, 34213, 51932, 77022, 78417, 99344, 113901, 198868, 92042, 164474,
    235537, 82270, 46937, 175969, 79148, 148091, 75040, 204469, 105366]
private theorem eq32 : m30 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [59088, 6825, 77901, 167680, 108758, 44460, 30925, 50411, 7326, 97625, 217309, 31461, 84598,
    24531, 198057, 50668, 50585, 31869, 31195, 33751, 60096, 233187, 77022, 204004, 46367, 10819,
    7959, 28612, 25894, 7654, 34213, 51932, 78417, 99344, 156783, 198868, 92042, 227100, 164474,
    126949, 235537, 46937, 175969, 148091, 12504, 255388, 75040, 36809, 202551, 24974]
private theorem eq33 : m30 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [167722, 22330, 6919, 31235, 25127, 44460, 97625, 73036, 31195, 217309, 244917, 188282, 81320,
    24071, 158495, 568, 124849, 68074, 25894, 60096, 8229, 7959, 7792, 45237, 60027, 70912, 80784,
    99344, 2872, 113901, 198868, 164474, 214801, 170465, 101157, 82270, 46939, 2434, 53878,
    130314, 31382, 185224, 119409, 13096, 229549, 75040, 196552, 76276]
private theorem eq34 : m30 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [167722, 27, 28372, 59134, 39798, 63763, 22330, 31235, 25079, 40255, 97625, 149853, 81320,
    188282, 17176, 68074, 44147, 44404, 391, 25183, 70711, 44210, 24071, 7072, 25158, 78568, 8229,
    17104, 25261, 87647, 203962, 51196, 6972, 141246, 70649, 63888, 50361, 24499, 86038, 90898,
    25570, 127387, 59401, 975, 140295, 115052, 210077, 141827, 187774, 51332, 43413, 158495,
    18123, 8030, 59898, 17293, 81661, 96220, 89711, 145440, 29170, 18310, 164219, 187335, 8186,
    200700, 164200, 31351, 45237, 34161, 105877, 41031, 190092, 87413, 60757, 7483, 86351, 102463,
    101710, 160345, 19215, 170465, 121920, 32049, 109277, 185029, 187846, 47541, 88211, 26378,
    8440, 29225, 41241, 77965, 121164, 192465, 162296, 9087, 193457, 66094, 32084, 113870, 51765,
    197796, 71201, 185100, 23059, 40059, 184775, 92212, 26702, 87875, 52747, 3315, 109407, 121992,
    92834, 31382, 234856, 201357, 102875, 121512, 167402, 98813, 29002, 11427, 35887, 170621,
    195438, 121548, 93316, 185224, 18829, 250776, 167250, 1091, 22836, 44957, 25396, 170075, 1293,
    60027, 18391, 222543, 169541, 182238, 189904, 127755, 127549, 192305, 2872, 193649, 112876,
    134244, 214801, 189275, 84482, 46093, 52711, 10019, 82304, 35768, 105914, 100482, 10134,
    120447, 53786, 53878, 97614, 117897, 147007, 71580, 30129, 68895, 187863, 39950, 248989,
    113457, 216319, 20355, 71299, 151239, 113474, 11542, 214760, 234486, 12047, 176294, 53330,
    62277, 118863, 4212, 54867, 103372, 236633, 54991, 200301, 122467, 199108, 193296, 263867,
    135099, 13096, 217662, 116624, 47956, 110539, 199331, 153118, 192884, 68295, 129100, 243153,
    219825, 178881, 111406, 248468, 265622, 202612, 111513, 104778, 166388, 132636, 208418,
    153925, 186691, 196552, 140070, 238953, 80637, 262277, 89032, 76226, 199900, 124227, 23848,
    259585, 76385, 178206, 201522, 263149, 21949, 90564, 140133, 210766, 156691]
private theorem eq35 : m19 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [59095, 44111, 100704, 180709, 40274, 41994, 16990, 136252, 25026, 27920, 33628, 68977, 16929,
    203422, 147523, 43397, 16953, 24053, 154603, 6919, 60, 95872, 34581, 125056, 34210, 120666,
    170107, 86221, 118504, 92676, 28566, 38583, 8314, 115362, 170491, 203490, 70445, 59458, 51486,
    7792, 38638, 129317, 84468, 38737, 19641, 179045, 73159, 141369, 19119, 9186, 125576, 121312,
    195407, 89765, 76964, 170360, 217349, 206467, 9313, 229794, 46721, 151742, 109110, 152018,
    120050, 120066, 102854, 92750, 152080, 151382, 181446, 93604, 107521, 173365, 5961, 204979,
    70072, 205256, 205701, 210589, 261782, 262201, 203909, 205529]
private theorem eq36 : m35 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [6785]
private theorem eq37 : m35 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [44111, 44142, 100704, 79442, 27920, 81328, 72655, 22505, 65818, 16990, 41994, 217309, 25127,
    137394, 40274, 136252, 33628, 43397, 68977, 6919, 79683, 203422, 124973, 147523, 40423,
    182989, 24053, 59435, 101975, 63735, 17184, 189808, 8314, 28034, 40515, 78606, 72676, 244917,
    92676, 234080, 203490, 28416, 16929, 16953, 29360, 96001, 59992, 7792, 38638, 91839, 120875,
    60096, 38737, 78931, 227429, 125702, 3853, 53221, 115659, 59458, 51472, 164021, 91653, 91854,
    7669, 18050, 86381, 184467, 81740, 80784, 2807, 73159, 141369, 113901, 19119, 125576, 195508,
    52176, 89765, 76964, 160411, 18646, 73426, 183285, 109110, 53759, 253380, 85866, 100820,
    221508, 227580, 181446, 207844, 101354, 157142, 70072, 182809, 187603, 105391, 263550]
private theorem eq38 : m35 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [6785]
private theorem eq39 : m35 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [70274, 59095, 63763, 169376, 22330, 23985, 22301, 31761, 17071, 17104, 188735, 70599, 430,
    38506, 86139, 25079, 22498, 63847, 40255, 7060, 33590, 7163, 84404, 78669, 120527, 450, 59419,
    64132, 87615, 208757, 207338, 203418, 50823, 187717, 154589, 87633, 7539, 24361, 31841, 1041,
    86075, 173996, 25545, 43516, 44975, 1327, 184641, 91653, 164219, 120713, 25906, 96055, 24569,
    164241, 180175, 155680, 18280, 65360, 207022, 17613, 28566, 42234, 34581, 1205, 17778, 40330,
    95888, 26378, 7777, 68001, 174433, 81412, 117543, 184252, 28635, 60759, 97548, 51177, 113053,
    46391, 44897, 22836, 210077, 126823, 84510, 173968, 44947, 170075, 988, 120666, 175863, 65177,
    125099, 193612, 29234, 1474, 1903, 192465, 200154, 2030, 180814, 24582, 127811, 28136, 3708,
    102314, 18630, 223585, 18927, 18969, 77965, 84644, 159771, 51687, 179979, 147574, 212347,
    200080, 45648, 45677, 203869, 68359, 156731, 222655, 187698, 66097, 42591, 134671, 159111,
    69273, 92255, 158987, 23403, 39927, 219090, 46645, 155240, 52509, 127587, 32149, 200180,
    206461, 92310, 23079, 45552, 156621, 222543, 176774, 109045, 42203, 163684, 150028, 180465,
    102693, 192481, 129848, 130264, 19089, 169490, 146712, 174671, 138396, 73547, 163764, 89845,
    86439, 140369, 80941, 99547, 170751, 61572, 52192, 52596, 242763, 154696, 86544, 107967,
    11138, 35422, 146965, 69322, 147665, 26831, 52998, 61812, 113443, 195172, 90038, 43734,
    137641, 61943, 64529, 167357, 130101, 53184, 160459, 100893, 39221, 88272, 128641, 102627,
    29899, 175344, 80079, 101860, 82619, 246347, 70765, 92321, 19860, 51625, 138128, 134355,
    170733, 20044, 190299, 176732, 52649, 174530, 66443, 212415, 11129, 3139, 100475, 198910,
    35787, 89934, 96323, 73867, 74252, 2396, 11346, 61175, 30129, 52319, 32636, 96353, 39936,
    68665, 11417, 35842, 26848, 238988, 137932, 125817, 122065, 54172, 203156, 53260, 18776,
    65572, 206890, 229459, 53330, 121653, 19541, 113490, 40811, 77440, 44074, 91029, 130148,
    12091, 4113, 179452, 52666, 185373, 85022, 192608, 102888, 53268, 10611, 11678, 10760, 203193,
    217049, 240973, 193748, 209603, 115933, 233000, 157537, 183833, 198989, 257473, 251061,
    170890, 188340, 234912, 190433, 245211, 210938, 259991, 188369, 142571, 253051, 122534,
    185697, 31111, 254318, 27168, 36260, 36278, 180560, 265183, 252471, 255677, 103558, 159916,
    4802, 122549, 142903, 74733, 36357, 243901, 240427, 62402, 250932, 206572, 247358, 221127,
    209382, 30297, 103643, 211061, 27225, 42838, 103666, 74951, 4954, 259514, 83543, 122856,
    79237, 205743, 178654, 212150, 249918, 177398, 143261, 231251, 236370, 183909, 71996, 182589,
    247121, 231451, 13806, 55746, 107852, 201239, 202380, 255723, 137077, 259535, 218813, 62594,
    255559, 157886, 36769, 259548, 206094, 229330, 216406, 93644, 131437, 188105, 97000, 259649,
    106602, 131458, 211432, 56272, 37011, 118121, 97008, 129074, 135352, 255098, 93969, 165843,
    207981, 155539, 206135, 183923, 241671, 207995, 232024, 176028, 232061, 32898, 140814, 223082,
    200441, 165986, 106951, 249111, 249579, 238779, 244978, 48481, 224777, 56540, 247396, 171726,
    166070, 163862, 62758, 104217, 191250, 48655, 62779, 114936, 123539, 257364, 123556, 123619,
    263052, 245487, 247550, 213915, 15657, 205972, 87021, 213941, 249268, 198610, 222393, 77789,
    33313, 148835, 234035, 205256, 254601, 140916, 173864, 245508, 105260, 91231, 236997, 15921,
    197684, 191957, 166833, 224285, 58394, 263732, 262242, 255286, 219068]
private theorem eq40c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [239150, 168700, 89335, 205452, 220748, 187657, 16636, 154491, 202944, 187220, 141169, 89520,
    112286, 124684, 50127, 232729, 50160, 28358, 198518, 39775, 226281, 58993, 187276, 124777,
    237427, 50244, 89651]
private theorem eq40c450 : m40c0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [6785]
private theorem eq41 : m40 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [6785]
private theorem eq42 : m40 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [6785]
private theorem eq43 : m40 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [6785]
private theorem eq44 : m40 ||| fastAccum 5865 maskTab 15 pool (5, 2, 5) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,1,3) (0,1,1) R10.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq17
    sp17
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,2,5) (-2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,2,5) (-2,-1,-1) (0,1,1) R10.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,7,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,5,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,7,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,5,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,3,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,3,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,1,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,3,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,1,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,1,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,7,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,5,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,7,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,5,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,3,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,3,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,1,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,3,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,2,5) (-8,1,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,1,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,2,5) (-2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,-1,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,-3,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,-1,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,2,5) (-4,-3,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,2,5) (-2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 17 23 dirs17 dirs23 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo2.R10.NegX
