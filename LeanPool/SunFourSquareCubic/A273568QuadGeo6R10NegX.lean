/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R10Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R10.NegX
/-- Packed bitset 0 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask0 : Nat := sunMask% [
  "faafffff6ffffb3ffffe2ffffb2ffffa2ffffa2fffff2ffffaeffffbbffffe2fffff2g16/b3ffffeefffff",
  "2ffffafffffb7ffffaag11/cf4ffffffffccff5f38f0ff19f15f2af2ff18f45fffffffaafaefccfcdffff1",
  "4fffffff2fff6f19f1ff08f8ff08ffffaff26f3bf37f39f95f3ef3fff7f7ff22fbffe2ffff32f3ff22f3ff",
  "ffffff32fbffaafbffeeffffa6f3fffafbffffffff6ff3ff3ff3fff2fbff66f7ffaff3ff33f3ffaafbfffa",
  "f26ff6f6g11/36ff3f26ff2f26ff2f26ff2f36ffafaeffbfbfffefefff2f36g10/36ff3f3ffffff6ff2fbf",
  "ffff26ff3f3fffafa6ffcf8fffef6fffef27ffcf95ffcf05ffcf6dffffffffcf05ffcfcdffffbfffdf15ff",
  "cf15g10/25ffffffffdf95ffdf1fffff27ffffffffcf85f59f17ff4f4ff6fffffcaf1ef11ffff8ff46ff0f",
  "06f10f26f88f9efaafaef80ff7ff1f17fffffff1ff17f3ff3fff1f97f00ffffaff2ef11f1ff20f86f1bf37",
  "ff7ffff3ff37fd3f35fffffff57f77f33f35f13f35f9bfbffbbfbff9bfbdg19/13f35f33fb5f1ff3ffbff3",
  "7f13f75f33fb5f88f8eff4f6ffaafaefc4f54f14f0cf0ff44f00f04ff0f04ff8f8cfbbfbff93ff5ff2f36f",
  "ffffff0ff04f11f15fffffff00f3g14/a8f8cf6af26ff7f7ff32f26ffafb6ff3f26f22f26f63f26f3ff26f",
  "ffffffbbfbffa2f6fff2f3efffffffaff26f33f37f66fe6f66f7ffaff2ff33f37f22ffff08fffffcf4ff2f",
  "f2ffc4ffff14f1ff08f0ff11f1ff54f4ffc8f8ffbafeffc0f0fff0f1ffffffff2ff2ff11f1ff00ffff54ff",
  "ffbff2ff11f5ffa8ffffc8fceffcfcffffffffe9f9cf98facfccfccf88f8cf98f8cf88f8efaafaef88fcdf",
  "f8f9cfffffff8ffcffffffff88f8cf88f9ffaffaefffffffb8facf4cfcfff5fdff66feffd1ffff32feff0f",
  "fcff00fcff50fcff8cfdffaaffff80fcg14/0ffcff11fdff18fcff00fdffaffeff37ffff31ffff19f17ff7",
  "f5ff33f37fdff37f11f15f13f9ff55f55f19f35f99f9dfbbfbff91f15ff1f95fffffff1ff9ff55f75f11f9",
  "5fffffffbff37f11f15f31f95f09f96ffcfdff32fb6fc8f94ff2fbef00f94f00f94f10ff4fa8ffcfabfbff",
  "81f9dff0fb4fffffff1ff94f11f95f08ff4f44fdffaffb7f1ff95f39f95f3ff26ffff7ff2ff26feff36f1f",
  "f04f0ff04f0ff04f1ff8cf8fffcfaffaff8ff05ffff94g13/1ff55f0ff84f0ff1ffaffa6ffff1ff2ff84f0",
  "8f76ff6f5ff62f76ff4f54f11f54f8ffdcff1ff5f54f5cf89fdcfaaffef80fddffff54fffffff0ff54f31f",
  "55f64fd4f08f5ffafffefffffff20fdffeef66ff7f7ffaaf27ff6f76fb2f26fa2f26ffaf26ff6f66faaffe",
  "faafaefa2f27ff2ff6fffffffaff26fb3f37fa2ff6fe6f7ffaff37fb3ff7fb2fa6f08ff6fffffff2aff6fc",
  "8ff4fffffffceff4f08ff4f19g10/afffef88ff5ffcff4g13/5dff5f08ffcf1dffffefff6f19ff7ff8ff6f",
  "08f07fffffff66ff7fe3fb7f3ff27f10f05ff0f05f54f4ff88f8ffaafaff80fa5ff0ff5fffffff9ff8df11",
  "f15f00f85f31f3ffaff67f11f15fafffdf08f06ff4ffff6ff66fc0f1ef10f06f01f46f0ff07f10f06f88ff",
  "efaafeefc4f47ff0f16fffffff1ff0ff11f37f04fa6f89f9ffaff26f11f17g127/19f17ffdf5ff33f37fdf",
  "f95f33f3ff1df15f11f95ffffffff9f9ffbbfbff91f15ff5f1ffffffff1ff15f11f15f3ffbff99f9ffbff3",
  "7f99f9df39f95f08f8eff4fcfff2faefc8f9cf11f8cfffffff00f8cf10f8df88f8cfeffeef80f8fffcf9cf",
  "ffffff4ffccf91f9ffc4fccf8cf9ffaffbeffffffff2ffef08f16ff4f5ff33f3ffd0f14f12f14f00ff4f00",
  "f16f30f34ffeffefffffff8cf35ff2f14fffffff4ff54f33f3ff20f94f10f1ffeff76f3ff37fa8f9cf0ff1",
  "6ff4f5ff22f36fd1f5ff10f14f00f14f20f14f10f14f88f9cfaafbeffffffff0f1cfffffff0ff1cf1ff15f",
  "01f9ffffffffeff36f99ffdfffffff48f06ffcf4ff22f36ff1f15f11f24f88f8cfffffff10f04fffffffaa",
  "faef80f05ff0f1cfffffff4ff84f11f15fffffff24f1ffeff66fffffff20f84ffef46ff4f4fff2f2fff0f1",
  "4ff0f0fff0ff4ff0f04ff2f04ffffffffafaeff2f25ff6f7g12/4ff3f15ff8f84ff8f1fffff26ffffffff5",
  "f84ff8f26ff4f4fff2f26ff0f14ff0f04ff0f04ff2f04ff2f26ff8ffcffffffff4f45ff0f14g11/cff1ff5",
  "ff1f95ff0f1fffff26ff1f1fff4fc4f3ffb7fffffff66f66feaf3ef76f66f22f2ef22f3ff7ff26faafaefa",
  "bfaefe2f27ffafbefffffff2ff36f33f37fffffff22f3ffeff66fffffff22fa6f0fff7fffffff6fff6ffff",
  "fff1fff4f0fff4f4fff4fffff4fcfffcfafffefffff5fffff4fffffff0fff4f1fff5f0fff4f4fffffbfff6",
  "f1fff5f2fff4"]

/-- Packed bitset 1 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask1 : Nat := sunMask% [
  "faafffff6ffffb3ffffe2ffffb2ffffa2ffffa2ffffb2ffffaaffffbbffffa2fffff2g16/b3ffffeefffff",
  "2ffffafffffb3ffffa2g11/cf4ffffffffccff5f18f0ff19f15f2af2ff18f05fffffffaafaefccfcdffff1",
  "4fffffff2fff6f19f1ff08f8ff08ffffaff26f3bf37f39f95f3af3fff7f7ff22f3ffe2ffff32f3ff22f3ff",
  "ffffff32f3ffaafbffeeffffa2f3fffafbffffffff2ff3ff3ff3fff2fbff66f7ffaff3ff33f3ffaafbfffa",
  "f26ff6f6g11/36ff3f26ff2f26ff2f26ff2f36ffafaeffbfbfffefefff2f36g10/36ff3f3ffffff6ff2f3f",
  "ffff26ff3f3fff2fa6ffcf8fffef6fffef27ffcf15ffcf05ffcf05ffffffffcf05ffcfcdffffbfffdf15ff",
  "cf15g10/05ffffffffdf95ffdf1fffff27ffffffffcf85f19f17ff4f4ff6fffffc0f16f11ffff0ff06ff0f",
  "06f10f06f88f9efaafaef80ff7ff1f17fffffff1ff17f3ff37ff1f97f00ffffaff26f11f17f20f86f1bf37",
  "ff7ffff3ff37fd3f35fffffff57f77f13f35f13f35f9bfbffbbfbff9bfbdg19/13f35f13fb5f1ff3ffbff3",
  "7f13f35f33fb5f88f8eff4f4ffaafaefc4f54f10f04f0ff04f00f04ff0f04ff8f8cfbbfbff91ff5ff2f36f",
  "ffffff0ff04f11f15fffffff00f1g14/a8f8cf2af26ff7f7ff32f26ff2f36ff3f26f22f26f23f26f3ff26f",
  "ffffffbbfbffa2f2fff2f36fffffff2ff26f33f37f66fe6f66f7ffaff2ff33f37f22ffff08fffff4f4ff2f",
  "f2ffc0ffff10f1ff00f0ff11f1ff54f4ff88f8ffbafaff80f0fff0f1ffffffff2ff2ff11f1ff00ffff54ff",
  "ffbff2ff11f1ffa8ffff88f8effcfcffffffffc9f9cf98f8cfccfccf88f8cf98f8cf88f8efaafaef88f8df",
  "f8f9cfffffff8ff8ffffffff88f8cf88f9ffaffaefffffffb8facf4cfcfff5fdff22feffd1ffff32feff0f",
  "fcff00fcff10fcff88fdffaaffff80fcg14/0ffcff11fdff10fcff00fdffaffeff33ffff31ffff19f17ff5",
  "f5ff33f37fdff17f11f15f11f1ff55f55f11f15f99f9dfbbfbff91f15ff1f15fffffff1ff1ff55f55f11f9",
  "5fffffffbff37f11f15f31f95f09f96ffcfdff32fb6fc0f94ff2fb6f00f94f00f94f10ff4f88ffcfabfbff",
  "81f95ff0f94fffffff1ff94f11f95f00ff4f44fdffaffb7f1ff95f31f95f3ff26ffff7ff2ff26feff36f1f",
  "f04f0ff04f0ff04f1ff04f8fffcfaffaff8ff05ffff14g13/1ff15f0ff84f0ff1ffaff26ffff1ff2ff84f0",
  "8f56ff4f5ff22f76ff4f54f11f54f8ffdcff1ff5f54f54f89fdcfaaffef80f55ffff54fffffff0ff54f11f",
  "55f44fd4f00f5ffafffefffffff20fdffeef66ff7f7ffa2f27ff6f76fb2f26fa2f26ff2f26ff6f66faaffe",
  "faafaefa2f27ff2f36fffffffaff26fb3f37fa2ff6fe6f7ffaff37fb3ff7fb2fa6f08ff6fffffff2aff6fc",
  "8ff4fffffff4cff4f08ff4f19g10/afffef88ff5ffcff4g13/5dff5f08ff4f19ffffefff6f19ff7ff8ff6f",
  "08f07fffffff66ff7fe3f37f3ff27f10f05ff0f05f54f4ff88f8ffaafaff80f05ff0ff5fffffff9ff8df11",
  "f15f00f85f11f1ffaff27f11f15fafffdf08f06ff4ffff6ff66fc0f16f10f06f01f06f0ff07f10f06f88ff",
  "efaafaefc4f47ff0f16fffffff1ff0ff11f17f00f86f89f9ffaff26f11f17g127/19f17ff5f5ff33f37fdf",
  "f15f33f37f11f15f11f15ffffffff9f9ffbbfbff91f15ff1f1ffffffff1ff15f11f15f3ffb7f99f9ffbff3",
  "7f99f9df31f95f08f8eff4fcfff2faefc8f9cf11f8cfffffff00f8cf10f8df88f8cfeffeef80f8fff8f9cf",
  "ffffff4ffccf11f9ff44fccf00f9ffaffbeffffffff0ffef08f16ff4f5ff33f3ffd0f14f10f14f00ff4f00",
  "f16f10f14ffeffefffffff80f15ff0f14fffffff4ff54f33f37f00f94f10f1ffeff76f3ff37fa8f9cf0ff1",
  "6ff4f5ff22f36fd1f1ff10f14f00f14f00f14f10f14f88f9cfaafbeffffffff0f14fffffff0ff14f1ff15f",
  "01f9ffffffffaff36f99ffdfffffff08f06ff4f4ff22f36fd1f15f11f04f88f8cfffffff10f04fffffffaa",
  "faef80f05ff0f14fffffff0ff04f11f15fffffff00f1ffeff66fffffff20f84ffcf46ff4f4fff2f2fff0f1",
  "4ff0f0fff0ff4ff0f04ff0f04ffffffffafaeff0f05ff6f7g12/4ff1f15ff0f84ff0f1fffff26ffffffff1",
  "f84ff8f06ff4f4fff2f26ff0f14ff0f04ff0f04ff0f04ff2f26ff8ffcffffffff4f45ff0f14g11/cff1ff5",
  "ff1f95ff0f1fffff26ff1f1fff4fc4f3ff37fffffff66f66fe2f36f76f66f22f26f22f3ff3ff26faafaefa",
  "bfaefa2f27ffafbefffffff2ff36f33f37fffffff22f3ffeff66fffffff22fa6f0fff7fffffff2fff6ffff",
  "fff1fff4f0fff4f4fff4fffff4fcfffcfafffefffff5fffff4fffffff0fff4f1fff5f0fff4f0fffffbfff6",
  "f1fff5f2fff4"]

/-- Packed bitset 2 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask2 : Nat := sunMask% [
  "g151/ddg13/dg39/df9ffeafdffdfffffefffeffbfbfffffbg15/7g19/3g11/bfffffbg11/bfffffbg17/3",
  "g11/7fffff3g17/eg17/bg11/bfffff3fffffbfffffaeg16/bg11/76ffff3ffffff7ffffbfffffbfffff7f",
  "ffffbg15/eg145/5fffff7g35/7fffff7fffffdg11/7g29/7g14/7ff7ff77f7fffbg41/3f7ff7fffff7ff7",
  "fffff77fffffff7fff7ffcfeeg14/eg13/7fff8f6fffdf7g24/7g10/66ff9g13/7g102/7fffff7g151/eag",
  "19/bg29/bg39/bfffffffbg17/bffcdg11/7feg14/7g14/dg15/7g16/effeg17/dffeffeg134/dffdeffff",
  "ffffeg16/5fffffdcfdg21/7ffffffff7fffffff7ffffff5fd5f5eff5f5ffdg12/df7fff7g17/eg13/5ff7",
  "ff4fffffffffdfffffeg10/77ffffd7g16/7df6ffd4f5ff5ffeffeeffffdff6ffeefd9g11/3g16/dg15/df",
  "dfffdg16/5g21/7fddfdff5g140/eg35/eg53/6g11/eg17/ccfcg14/eg18/efcfffdffffeg21/dg40/ddg2",
  "47/dg20/bffffffff5ff3ffdff9g11/bg17/bffffffff7ff77ffff15ffffbffdff9fffffbfffff9dffffbf",
  "feeg16/eefbg15/2fffffbfbffeg14/bfffffbffffffff6ffeffffffffe6feffffffffeffbg147/bfffffb",
  "g17/9f9fff9ffdg22/ddg38/bg10/effeeg10/beg16/bg11/bg23/bffffffffeffffffffbffffffff7ffbf",
  "fffff7g10/e6ffeffeffffffff6g17/dfffff6ffffffffdg38/7g20/6g11/6ffffeeffffffff7fbfffefbg",
  "17/2g12/effffffff7f7ffffff7g11/eg16/7fffff77ff7f3fffffe6g19/eeg13/7ff6ef7fffff7g17/7g1",
  "4/6fff6ffff77fffffff7ff7ffeff66g49/eg11/eg15/7fffff7g17/7fefff7g23/7"]

/-- Packed bitset 3 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask3 : Nat := sunMask% [
  "g206/dfbfffaffffdg68/bfffffbg11/bg23/3g11/7fffff3g299/7g35/7fffff7fffffdg11/7g29/7g27/",
  "bg41/3f7ffffffff7ff7fffff7g15/dfeg33/bf6fffdf7g35/6fff9g13/7g260/eag49/bg68/cdg11/7feg",
  "29/dg35/eg17/dffeg293/6g50/7fffffdff5ff7ffeg14/effd9g46/dg44/dffdff5g140/eg35/eg53/eg1",
  "1/eg17/ccg16/eg29/eg311/dg38/bg11/bg29/7fffff3fffffbffdffdfffffbfffff9fffffffffeg17/eg",
  "17/7g53/eg187/bfff9g197/eg11/6g109/efffffffff7g25/2g23/7g35/7fffff7fffffbg44/7ff7fffff",
  "7g17/7g23/7g11/7fffff7g133/"]

/-- Packed bitset 4 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask4 : Nat := sunMask% [
  "g206/dfdfffag17/bfbg21/7g37/bg11/bg23/3g17/3g17/eg17/bg29/aeg28/7effff3g17/bg27/eg187/",
  "7fffff7fffffdg11/7g29/7g27/bg41/bf7ff7g14/7g17/eeg14/eg23/dg37/6eff9g295/bg29/bg39/bg2",
  "8/ddg11/7g47/7g178/dfffeffffffffeg74/df5eg115/7ff7ffdg23/effd9g11/3g32/dfdfffdg40/dg23",
  "6/7g29/dcg358/dg80/7fffff7g23/ddg26/eg71/eg161/bfffffbg19/bfff9g65/bg131/effeffffffff6",
  "g32/dg71/effffeeffffffff7fffffffbg17/ag21/7f7g45/7fbffffffeg20/eg43/7g23/7g17/7eg132/"]

/-- Packed bitset 5 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask5 : Nat := sunMask% [
  "g13/bbfffffbfffffbg10/effffffbffffag11/eg23/bbg11/bffffag35/cdfffff9f8ffffffff2bf2fffb",
  "f4g11/affcffcfffff9g14/1ff1ff8ffaff4ffffffff7g14/bff7ffffffffe7fffff7fffff7f3g17/bffbf",
  "fbffffffffaffbfffffbffffffffeff3ffbff3fffffbfffff7ffaff3fff7fbg260/6fffffcbf9fff9g11/b",
  "f6fff3f2ff89fbfffffaff8ffffff9f9ffffffff3ff1ff3ff3fffbf9ff07fffffff3fffffffffdg16/3ff3",
  "ffd7fbg21/7f3ff9ffbfffffbffbffbg20/57f7ffffffff1fffffbff7fffffffff7fbff99fcg14/c5f5fff",
  "5f4ffffffff21f4fff5f4fff9feg15/bg10/9ffcffb9fdffffffff13f7g20/7ffaffffffff3ffafffbfbff",
  "f3g10/63fffffffag11/bffbffefffbfbffffffffbffbff33fbg14/affbff73fbfff7ffff59g10/2ff2fff",
  "ffffff5f1ffffffff11f1fff7f4ffedfefffffeffdff1fff9f9ffffffff2ff6ff11f1ff9fffff57ffffbff",
  "7ff5ffdffffffffddfdg14/effffffdfbg11/9fffdf9fffdfbfffffbff8ffdfffdf9ffffffff8ffdffffff",
  "ff8ff9fffffdfffffbfffffffffdfbg122/1df3g11/bfffff3fff5f1ffffffff5df5fffdfbff9ffbfffffb",
  "ffbffbfffdf9ffffffff9ff9fffdfffffff9ffffffffbff3ff55f9fffdfbffd9f9ffffffffbbfbffffffff",
  "fbfbg20/a9g10/8ff9fff9fbffffffffdffdffddfdff8fffffcffdffbffbffdff9fffffdffbffbffffffff",
  "2ffbffeg17/0ffcfffff8ffdffffffffag11/dg14/3ffdff9ffbff0ffbffeffbfffffbfffff8ff1ff7ffff",
  "ffff7ff7fffff5fffffdg20/9g20/dffffffff5ff5ff3ff5fffffdff3ff7g23/effffffffabfag23/affff",
  "feffaffffffffaffbffbg20/bbffffabg10/affbg11/eff99g10/2fffffe9g16/0ffffff9g16/8ffffffdg",
  "16/5dffff8g11/effffff9fffffdffff99g10/effffffbg17/9g10/a9g10/8ffffffdg10/dfffffbbffff9",
  "bfffffbffffbg18/bf3g11/6fff1f1fff1f0g11/5fff5f4fff9fffffffefffffcfff9f9g15/3f3ffffffff",
  "fbf9fffff3fff1f9g128/d9f1g14/dff9fff3f3fffffffff3f9fffffffffbfbfffffbfffff1g14/bff3ffb",
  "3f3ffbffbff9bffffbff3ffd9fdfffdf9ff19g16/ddfffff9g10/19fffff9fffffdg10/9ffffffdg10/7ff",
  "fff99ffffdfffff9g35/33fbffd5fdfff3g17/1fbg21/bf9g14/33fbffabf9ff13fdffefffff7ffbfffdfd",
  "ff7ff7ffffffff23f7ffd3f5fff9f9g15/1fffff9fbfffffbfffffffffdf9g14/7ff3ff8ff9g11/3ffd9g1",
  "0/7bf3ffffffff77f7fff3fbfff3f3g17/3g11/bffbffbfffbfbffffffff7ffbff3ff3ffffffff37f3ffff",
  "f7fffffffff7fbg15/7f2fffffffff5f1g11/1fff7f8g17/2g29/8fffff9fffff3fffffffff5fffffdf2ff",
  "fffffff7fffffdf9fff7f2g11/0fff7f2g17/4fffff9g15/5fffffff9fff7f1fffff7fffdf9fff5feffbff",
  "bg15/bf3fff7f7ffffffff33f3fffff7ffbbfbfffffbfffff3g14/3ff3ff3bf3fffffffff3f3fffff7g133",
  "/"]

/-- Packed bitset 6 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask6 : Nat := sunMask% [
  "g166/5g41/1ffafffffdg36/7g31/bfffffbg11/bg23/3g11/7fffff3fff7fbg380/bff7g29/7ffbg36/7f",
  "7ffffffff3fffffbff7g14/9dg16/effffff7g10/2bf6fffdf7g32/9ffefff9g10/13g25/eg116/ddg10/a",
  "ffafffffffffdf9ffffffffbffbffffffffedfeg26/affefffffbff9g11/bffffffffdg35/bg23/bffffff",
  "ffag419/bg11/ag23/2g11/dg41/9fffff1fffffeg14/effdg26/dg20/dg47/bg179/2g23/ag29/eg11/eg",
  "17/ddg46/edg28/dg281/dffbg17/bfffbfbfffffffffbfbfffffffffbfbg26/bff3fffbf3fffffbffbbff",
  "fffff3fffbfdffffffffbg36/bfffffbg34/7ffffffbg77/9g41/bfbffabfbffbbfdg11/bg20/bffffffbg",
  "23/9g61/bfff9g143/7f2fffffffff5f9g11/3g23/3g29/cfffff9fffff7g17/afffffffff7fffffffbg17",
  "/2g23/7g33/7f1fffff7fffdf9fffffeffbffbg15/bfbg14/3bf3fffff7ffbbfbg11/3g14/3ff3fffbf3ff",
  "fffffff3f3fffff7g133/"]

/-- Packed bitset 7 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask7 : Nat := sunMask% [
  "g139/ddg16/eff7fffff7g14/eg23/dff7g17/7g17/7ffffffffeg47/eg17/effffffff7g11/7fffff7g26",
  "6/eg12/dg22/cdg10/cg74/7ffdg26/7g59/7g32/ddf5fffff7ffffffff6g41/dffffffdfdffffffff7ff7",
  "g20/7ffeg11/eg20/6ffffffffeg38/7g17/eg17/5dg10/6ffefffffffffdfdffffffff7ffffffffcffedf",
  "effffffffdg17/6fffff7g26/dffffffffdg42/dfdg14/cg32/dg146/5ff7g17/7fffdf5ffffffff7ff7ff",
  "fdffffdg29/dffdg11/dg11/7fffffdg140/6g23/6ffeffffffffdg35/7ffdffffffff7fffffeg14/eg23/",
  "dg26/dg38/dg35/effffffffeffeg23/efffffeffeg68/efffdg34/7g47/7dg23/dg10/ddg46/edg10/dg1",
  "7/dg60/dfffffdg23/dg59/dg130/ddf5g17/dfffff7g35/5g17/7fffff7g17/7fffdfdffffffff7dg17/d",
  "g16/7ffffffdfffffdg28/7fffffddg52/dg24/dg58/eg35/dff5g21/dfffffdg55/7fffdg13/7g23/7g50",
  "/7fffff7ff7ffffffff7ff7fffff7g29/7fffffffffdf5g11/7fffffdg17/7g29/dg11/7g15/dg17/dg65/",
  "dg23/dg37/7ffffffff7ff7fffff7g17/7g14/7ff7ff7ff7g11/7fffff7g133/"]

/-- Packed bitset 8 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask8 : Nat := sunMask% [
  "g139/dffffffffbffffffffaff3g20/cg23/9ff7fffffbg29/7g47/bg11/bg23/3fffffbfffff7fffff3ff",
  "fffbg260/efffffeg29/8g11/8g23/bg11/bg35/bff7g29/7ffbg53/bff7g14/9g17/cff5fffffdfffffff",
  "f2ffffffff5g32/9fffffbffdffffffff1ff7g140/5g11/aff2g11/9ffffffff3g11/effeffffffffdg17/",
  "2ff6ff3ff3g14/bff7fffffdffffffffdg26/bg11/bg53/9fffffdg140/bffbg11/bfffff3fffffbffffff",
  "ff7ff7ffffffffbffbffffffffbffbg14/bffbg11/bg17/bg35/bg32/8g17/dffdffdg11/dffdffbffbg14",
  "/bg11/ag23/2ffffffffdffdg35/3ffdffffffff1fffffeg14/eg17/7g11/dg20/dg32/7ffbff5fffffdff",
  "bff7g140/bg35/ag47/7g17/eg17/dg47/eg11/cg17/dg281/dff3g17/9fffffbg11/bg38/bff3ffbff3ff",
  "fffbffbffffffff3fffffdffffffff3g35/3g41/7fffff9g11/9g41/dffdg62/3ffbfffffbff3ffdg11/bg",
  "20/bfffffdffdfffff9g65/9g11/bg149/3g11/9g11/3g23/3g29/9fffffdfffff7g17/2g17/9fffffbg11",
  "/2g23/5g29/9g17/9fffffeffbffbg17/3g14/7ff3fffff7ffbffbg11/3g14/3ff3ff3ff3g11/3fffff7g1",
  "33/"]

/-- Packed bitset 9 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask9 : Nat := sunMask% [
  "g139/cdg16/6ff6fffff7g14/eg23/5ffffffffeg53/7g32/eg17/eff7g17/7ffeg275/cffdfffdg13/7ff",
  "fff7ffeg11/effffffdfdg11/7g11/dffeffffffff7g29/7g29/7g38/5g20/7g14/ddfdg14/cdfdfffff6f",
  "fffffff6ff4g38/dffffffdfdffffffff7g26/eg11/eg20/6g47/7g23/7g11/ddg10/effefffffffffdfdf",
  "fffffffddfffffffdffeffeg15/dfdffffffffeffeffddfdg50/eg41/eg204/df5ffffffff5df5fffdg23/",
  "dfdffffffffdg14/dg11/7g146/6g23/4g32/dg14/7ffdffffffff7fffffeg14/effdg20/dg47/dfffffff",
  "fdffffffffdg164/7g23/6g23/eg23/7g35/ddg10/eg24/dg10/eg18/dg10/dg60/dfffffdg17/dg23/dg1",
  "72/dg17/dffdfffff7g11/dg41/7g23/7ffdffdffffffffddg34/dffffffdg23/dg70/ddfdg21/dg25/dg2",
  "3/dg38/efffffdffdg21/dg25/dg35/7ffddg37/7g17/7g32/7fffff7g11/7ff7fffff7g29/7fffffffffd",
  "f5g65/dg11/7g33/dg65/dg61/7ffffffff7ff7fffff7g32/7ff7ff7g14/7g139/"]

/-- Packed bitset 10 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask10 : Nat := sunMask% [
  "g128/eg35/bg43/9fff8f9fffdg11/bfbg21/3fffff3g29/bfbg11/bg23/3fffbfbfff7f7fffff3fff7fbg",
  "11/afff7feg11/3g21/bfffffffag29/3fffff3fffffffff7g11/7fffffffefffffffffefffffeg35/dg41",
  "/dg23/eg13/effffffffeg29/affdffffffff8g20/5fffff7fffffdff9ffffffff7g11/effbffbg11/3fff",
  "bfbg14/bbfbfffbffffbffbg38/bffbff3ff3ffbff3g14/ddfffff7g10/e7f7g14/63f3fffdg37/8fff9fd",
  "ffffffff59f3g140/9dg13/2ffe7g16/37f3fffdffffc9f8ffffffffdg20/2fffff3ff89g10/bff7fffffd",
  "ffffffffdffffffeg28/bffbfffffffffdfbg38/dcfbff9dg17/effffddfefffffffff7fefff7g28/dffdf",
  "fffffffcffdg17/cfffdfdffffffff75fdffeg12/7g124/9ffbfffefffffag23/bg11/dg10/8g20/dfffdf",
  "dffccffff5dfdffaffbg14/bg35/2g23/8ff5g23/5ff9ffdff1ff7ffeg14/effddg11/bf7g32/ddg35/9f7",
  "fffdfdff99f5ffbg137/9g35/ag23/9g29/cg11/eg17/dcg16/e7g17/7g10/edg10/dg24/dg10/77g262/d",
  "dfbg11/7fffffbg14/bbfbfffffffff9f9g29/3fffbf3fffffbff99fdfffff3fff9f9g15/7g10/eeg17/7g",
  "52/eeffffbfffffbg12/eg11/7g11/3f3g14/73f3g20/9g20/dfffbf3ffbbfbff31f1g11/bg21/bfffffbg",
  "16/bffbfff9g37/9ffffffff9ff9g11/bfff9g137/6fefff6f2g23/3g23/bg27/cfefffdfbfffff7ffffff",
  "fff7fefffffafffffffff6fffffff3g15/bf2fffffffff9g13/5g27/9f9fff1f5fffffffff1f9fffeg17/e",
  "feffeef7g14/6ff7ffffffffeffeg11/7g17/7fffff7fffffffff7f7ffeff7fffffffffefeffbg35/6g59/",
  "7g22/"]

/-- Packed bitset 11 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask11 : Nat := sunMask% [
  "g208/dfffbfbg15/bfbg21/7fffff7g31/bg11/bg23/3g11/7fffffbg17/ag17/3g29/bg29/7fffff3g45/",
  "eg241/7g21/bfffffbg52/7ff7fffff7g15/dg16/e7f7g14/6bf7fffdg37/efff9g10/dff7g311/bg39/ef",
  "bg27/dg11/7fefff7g61/cfffffdffffffff7ffdffeg150/eg46/dg24/dfdffdfffff5ffdg56/6g23/dffd",
  "g23/7ffffffff5ff7ffeg14/efffdg11/bf7g32/dg47/dff5g200/dg29/cg11/eg18/cg16/eg29/eg11/dg",
  "300/dfbg35/bg11/bg29/3fffbf3fffffbffdffdfffffbfffbf9g26/eg71/eg162/bfffffbg19/bfff9g37",
  "/9g27/bg143/6g109/afffffffff7fffffff3g17/2g23/7g45/7fbg26/eef7g14/6ff7g23/7g23/7g11/7f",
  "feff7g50/6g59/7g22/"]

/-- Packed bitset 12 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask12 : Nat := sunMask% [
  "g208/bfffffbg77/bg11/bg23/3fffffbfffff7fffff3fffffbg11/bg17/3g29/ag29/bfffff7g29/eg140",
  "/eg29/ag11/ag35/bg38/3fffffbg14/bffbffffffffbffbg41/bff7fffffbff7g32/eff7g14/6ff3g41/8",
  "fffffdffffffffdff3g155/6g20/3ff3ffffffffeffeffffffffdg20/2fffff3g14/bff7fffffdg47/bg11",
  "/bg41/bg29/eg11/eg65/cfffffdffffffff7ffdffeg197/8g20/dg14/5ffdffbffbg50/2g50/5ffffffff",
  "1ff7ffeg14/eg17/7g32/dg44/dffdff5g242/eg65/eg11/dg314/7fffffbg17/bg11/bg29/3fffff3ffff",
  "fbg11/3fffffdg26/eg77/bg224/9g11/9g11/bg149/2g23/3g23/bg29/eg11/7g11/efffffbg17/bg17/2",
  "g23/5g29/9g17/9g164/6g59/7g22/"]

/-- Packed bitset 13 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask13 : Nat := sunMask% [
  "g208/dfffffbg77/bg11/bg23/3fffffbfffff7fffffbg17/bg17/3g29/bg29/3fffff3g29/eg140/eg29/",
  "eg11/bg35/bg164/7g77/3g155/6g20/3ff3ffffffffcff9ffffffffdg26/3g14/bff7fffffdg44/bffbg1",
  "1/bg41/bg29/eg11/eg35/dg29/cfffffdffffffff7ffdffeg197/9g20/dg14/5ffdffaffbg50/2g50/7ff",
  "fffdff1ff7ffeg14/eg17/7g32/dg44/dffdff5g242/eg35/eg29/eg11/dg314/7g20/bffbg11/9g29/3ff",
  "fff3fffffbg11/bfffff9g26/eg77/bg224/9g11/9g11/bg149/2g23/7g23/bg29/eg23/efffffbg17/7g1",
  "7/ag23/7g47/bg164/6g59/7g22/"]

/-- Packed bitset 14 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask14 : Nat := sunMask% [
  "g208/9fffag41/7fffff7g31/bg11/bg23/3fffffffff7f7fffff3g389/7g27/bg52/7ff7fffff7g14/ddg",
  "16/e7f7g14/6bf7fffdg37/efff9g10/59f7g140/ddg13/ag23/bffffffffeffeffffffffdg20/afffffbf",
  "fdg20/dg59/bg39/eg28/ddg11/7fefff7g40/dffdg17/cfffffdfffffffffdfdffeg137/dg12/eg46/dg2",
  "4/dfdffdeffff5dfdg56/6g50/7ffffffff5ff7ffeg14/effddg11/bg34/dg44/dffd9f5g140/dg35/eg23",
  "/dg29/cg11/eg17/dcg16/eg29/eg11/dg299/dffbg17/bg17/bg11/bg29/3fffff3fffffbffdffdfffff3",
  "fffff9g26/eeg70/eeg161/bfffffbg19/bfff9g37/9g23/bfffbg143/6f2g23/3g23/bg27/efefffdfbg1",
  "7/efffffafffffffff6fffffff3g17/2g23/5g33/5g13/9g26/eef7g14/6ff7g23/7g23/7fffffffff7f7f",
  "feff7g50/6g59/7g22/"]

/-- Packed bitset 15 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask15 : Nat := sunMask% [
  "g120/29543affffff2e32ff0c101fffffff28901e3af23b083f5b4f547f0c123acc5c5fffffff8a70faf85",
  "01a08d21f8f989affffff1bff1f5f55df5f545e29ff68ffffff2a33aa2c1208ffffff6892083ffa2b28124",
  "82812fffd1308aa33afffffffa87248f813f8f89209af9b8a7dd75d3ffa0f3f139fff564c0f5438fffffff",
  "ff66eff1408ffffff0f9008ffffff0f104f0f100f0f12088f500dffffff8f7008ff50080ff00f9ffa8a3f1",
  "f193ffa2f5f319f5f544c8fdea9ffffffefbaabafda8fffffffcfdecdbffffb8f9ac9cfdecf8f9ac98f9a8",
  "dfffffffffe8dfffa8b9f9bd99f9b9bffdfdd9ffaafffffffdfdecd99fdf9ffffffaabafacc98f8ffffffc",
  "898ffbffafb88fcf88898ffccdefca898fdffffff88f8f8fe98f88898f9af98fab9dff99fffff9f99f9dfd",
  "cfc01542cffffff32762a8cd8a8ffffff22f22abafaaf10d07801522f045228a2722fffffff88f8a8f0502",
  "8ffffff8ffaaaffffff32ff2f1f55f95ff47cf155f8ffffffea322f6c101cffffff60f00c72f2fb6010486",
  "01f4f64120af4544dfffffff8f8fff1100ce29109ef98aa7113397fff0f7f1199ffdfdd55f4ecffffff3a3",
  "2aa141088ffffff54d4ce32f2abffffff10108f143a88915f8dg13/8108872b2abffdfef3ff79d12fa8f1f",
  "11995f54ecg12/7232fa641008g12/73f33b445f4c40140f441348d111fdg13/2322af09109ef988a71131",
  "953fa0f5f11d9fffffff9fcbdffffffaababfac98d9ffffffa89899bafabba898dbf89fdfad9ad9g19/aba",
  "bbb8f8ffff9d9bbffbd9bbfb9fbf9999ffdcdd555c6cffffff66766f75546cffffff46fcdcffffff44744c",
  "c55f4f75575df45f4dffffffff746df4564c44df4dcfdccef7575d56fe4f7ff7ff5f56fc215428ffffff22",
  "322aa63a2affffff20908f76f66f301fc860102f259208a0180dffffffa8f088f11599a19809af988affff",
  "ff32fa0f3f1199ffffff45df6fffffffe7f76f44970fffffff01930f3ff32f00b36f00930f049b0f90930f",
  "ffffff99f31ff4f74f44f76fcf9b8f75d75f92fb0f1f93df5fdf4f23762effffff22322e261f0cffffff60",
  "9f0c32f2ff20104c35111f351b1g13/a8700cf0100c31915daf988e31131d36fa0fffffffff544cg12/22b",
  "22f261009ffffff089f09ffffff5454fd00108f343a19g12/88700df2322b029819cfdccf319f19f2fa0g1",
  "3/23763effffffaabaab66f66fffffff66f66f33f2ab22326a62732f66766eaabafffffffffa7afaffffff",
  "23f22bffbaaaf3333f33ff3fffffff7ff66e095428g13/51119ffffff4f940832f22f101048g12/8f988df",
  "fffff987048ffffff8090098fd9fa31533956fecf1f91995f7c4c415f29ffffff627aaa655029ffffff40d",
  "00afafaabcf584fc8d8ff4552ffc0500fffffffe87a08f9d88840df09effaaa71531953fb1fffffffdfdce",
  "cg120/1f5539ffffffff777f1f5119g12/3ff33b1f195b5f555fbf9b9fbf913dffffff9f75f9ff531f9f9b",
  "999f99fbffffff9ffb9f1f11995f757d07542fffffff77f77ff4100fffffff0090ff32f22f44544f00100f",
  "05130f90110fffffff88700ff0f00f02920f8f9c8f3f13ff16fe0f9f99dfffffff13dfb9ffffff2ffaea0c",
  "90a8ffffff089fac32f2ab0890fc0090ag20/dfdfdf090a811bfb98f98eb3193b916faaf1f91b9fffeg20/",
  "951119ffffff119159b3f7fb111179ffffff1513199999fdffffffdf755df31199119119bfbbbbf1531957",
  "ff5f1f31b9df555dg12/333f3b3d115ffffffff19d1fffffff51115915191f151359911f1dffffff9b71fb",
  "f15119ffffffbf9d9b31131b13fb1f1f11995f55fdf3773bffffff77777f37f33bffffffbbfbbbbbfbbb33",
  "f3ff33333f373f3bb333bfffffffbb733bf7777fb3ff3bffffff33737b37fb3ffffbbf7f777f1d74f8ffff",
  "ff26333eg13/6905836f23b043858041f1ff5131984109dfffffffc7118f4101827b23b8f9f9a755f5d16f",
  "a1f1f11995f5f5c115539ffffff2373fafcd988ffffff44d54c32ff2b005f4800512f8dfb88f0510dfffff",
  "f88ffc9f0510888d9899fd99b31531912fbffff5399df574c115fa8ffffff62326f071008fffffff0b0083",
  "6f23b44fc4c001f2ff51228f0510dffffff88f0aaf1111f009009g12/52fa0f1f1199fffeee01f428fffff",
  "faf322a141008g12/32f2abffffff23722f149f08f4100ffffffff87008f898f8109009cfdccf31531913f",
  "a1f1f1199ffffff"]

/-- Packed bitset 16 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask16 : Nat := sunMask% [
  "g120/09543affffff2a32ff0c101fffffff08901a3af23b081f5b4f545f0c121acc545fffffff8870faf81",
  "01a08901f8f989affffff1aff1f5f55df5f545e29ff28ffffff2a322a2c1208ffffff2892083ff22b28124",
  "82812fffc1208aa322fffffffa87208f812f8f89209af9a8a7d575d3ffa0f3f139f7f564c0f5428fffffff",
  "ff66eff1008ffffff0f9008ffffff0f104f0f100f0f12088f100dffffff8f7008ff10080ff00f8ff88a3f1",
  "f193ffa2f1f119f5f544c8fdea9ffffffafbaab8f9a8fffffffcfdecdbffffb8f9ac9cfdecf8f9a898f9a8",
  "dfffffffffa89fffa899f9b999f9b9bffdfdd9ffa8fffffffdfdecd99fdf9ffffffaabafa8c98f8ffffff8",
  "898ffbffafb88f8f88898ffccdefc8898fdffffff88f8f8f898f88898f98f98fab99ff99fffff9f99f9dfd",
  "cfc015428ffffff22722a8cd8a8ffffff22f22abafaaf00506800502f045228a2722fffffff88f8a8f0502",
  "8ffffff8ff8aaffffff32ff2f1f51b95ff46cf154f8ffffff62322f641008ffffff60f00872f2fb6010486",
  "01f0f641208f4544dffffffe8f8fff01008609009ef988a7113197fff0f7f1199ffdfdd55f4ecffffff323",
  "2aa141088ffffff54d4cc32f2abffffff10108f141288901f8dg13/0108832b2abffdfcf3ff39912fa8f1f",
  "11995f54ccg12/6232fa441008g12/73f33b445f4c40100f441208d111fdg13/2322af09009cf988a71131",
  "952fa0f5f1199fffffff9fcb9ffffffaababbac9899ffffffa89899bafabba898d9f89f9fac9a99g19/aba",
  "bba8f8ffbf999bbffb99bbfb9fbf9999ffdcdd45546cffffff66766f44544cffffff44f44cffffff44544c",
  "445f4f55575df45f4dfffffffc744df4544c44df4dcfdcce75575d56fe4f7ff7ff5f54fc215428ffffff22",
  "322a26322affffff20900f76f66f201f4820100f241208a0100dffffffa87008f11119209009af988affff",
  "ff32fa0f3f1199ffffff45d76fffffff66f76f04930fffffff00930f3ff32f00934f00930f04930f80930f",
  "ffffff99f31ff4d74f44d74f8f9b8f75d75f12fb0f1f939f5fd74f23762effffff22322e241f0cffffff20",
  "9f0c32f2ff20104c31111f35131g13/a8700cf0100c31911daf988e31131d32fa0fffffffff544cg12/223",
  "22b041009ffffff009f09ffffff4454fd00100f041209g12/887009f2322b009009cfdccf311f19f2fa0g1",
  "3/23762affffffaabaab66f66fffffff66f66f32f22b22326a22322f66766eaabafffffffffa72faffffff",
  "22f22bffbaaaf3333b33fb3fffffff7ff66e015428g13/51119ffffff0f900832f22f001048g12/8f988df",
  "fffff887008ffffff0090098f98fa31131956fe4f1f11995f544c415f28ffffff62722a445009ffffff40d",
  "008fafaab4f504fc8d8ff4452ffc0500fffffffc87008f8d88840df09effaaa71531953fb1fffffffdfdcc",
  "cg120/1f5539ffffffff777f1f1119g12/3ff33b1f11595f555f9f9b9f9f111dffffff9f71f9ff111f9f99",
  "999f99fbffffff9ffb9f1f11995f555d01542fffffff77f77ff4100fffffff0090ff32f22f44544f00100f",
  "04120f80100fffffff88700ff0f00f00900f8f988f3f13ff12fa0f9f999fffffff11dfb9ffffff2fb2aa04",
  "90a8ffffff009fa832f2ab0090e80090ag20/df5fdf090a8119fb98f98ab3193b912faaf1f91b9fffeg20/",
  "151119ffffff11911933f3fb111159ffffff1513199999fdffffffdf755df11119119119bfbbbbf1131957",
  "ff5f1f11995f555dg12/333f3b15111ffffffff1911fffffff11115911111f151319911f1dffffff9971f9",
  "f11119ffffff9f999b31131913fb1f1f11995f55fdf3773bffffff77777f37f33bffffffbbfbbbbbfbbb33",
  "f37b33333f373f3bb3333fffffffbb733bf7777f33ff3bffffff33333b33fb3fffbbbf7f777f0554f8ffff",
  "ff26323ag13/4901836f23b041058041f1ff5131984101dfffffffc7018f4101826b23b8f9f9a75575d16f",
  "a1f1f11995f5f5c115539ffffff2273fafcd988ffffff44d54c32ff2b005f4800510f8cdb88f0510dfffff",
  "f88ff89f0510888d9899fd99b31531912fbffff51995f554c015f28ffffff22322f041008fffffff090083",
  "2f22b44f44c001f0ff41208f0100dffffff887008f1111f009009g12/12fa0f1f1199fffeee01f428fffff",
  "f2f322a041008g12/32f22bffffff22322f041f08f0100ffffffff87008f898f8009009cfdccf31131912f",
  "a0f1f1199ffffff"]

/-- Packed bitset 17 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask17 : Nat := sunMask% [
  "g141/7g17/77g22/d7g16/1fffff73ffffdbg11/bffff5ffffff7g17/bg34/eg11/7bg16/7ffffffbfffff",
  "bffff77ffffe3ffff7bg10/cb9g15/609g21/1fffffabg10/20dg15/118fff51ffffaffffffdg10/5fffff",
  "dccfffeg17/eg23/eg17/eg69/afffffcg19/afffffffff8g11/8fag17/9fffbfdfffffdfffbg13/bfffff",
  "dg125/df8g13/cfe5dg13/2fafbfffff8f6g31/9fcfbfdd9fffaaff9fb3g152/2fffag19/3f73bfffffcf5",
  "ff9ffffffffdf7fdg15/72ffbf73bfffdfffffffffbff7ffffddbfffffffffebffffffffeffbffffad9g13",
  "/bfbbbfffffbf8g43/d9ffffbg17/dddfffcecfffffff6ffeffdfefdg21/4fcf5ffdg28/7cefdffddfffff",
  "ff7ffdffefedffff7fffff7fdfffffefffffff6ff2efefa6g14/6f66ffffffaf2ffbffffffffaff2g16/7b",
  "bffff7ffffabffffffffefebfffffbbg19/7ffeffcf7cg16/baffff3fff5g11/8f3g17/7dffdf7ffffffff",
  "f5ffdffafb9ffff3ffffffdfffffbffffffff2ffaffeg17/2f2fffff1fff5f9g33/bf55ffff99ff1f31ffe",
  "fa1g10/54g17/7ffff35dg21/5fdfdg31/bfbfffdd9fffddffdff5ffffb5g138/9g41/9g17/dg19/bfffbg",
  "13/efffffffffbfffffdfffffdg13/df7g29/cfffffffffdfcg17/dfdfdfffdfffefff7f7g263/dfffffff",
  "ff7ff7ffff39g14/3f3bffffffff1f99ffffffff9f11g16/13ffbf73ffffd9ffff3ffffff1ffff9dg24/af",
  "efafbg13/afffbfff7fffffag29/7fffbfffffffefffbfbfffffbfffff3fbg43/7f7fffff1f9g13/9f9fdg",
  "16/ddfbf73bfffbbff3f31fffff7ffff3bffffdddg13/7ff7ffdfb5g22/3fffffb9g28/31g11/9g11/3fff",
  "f39bg129/cf8fffffffeff3g20/ef23bfff8f8g13/cf0bg16/df8g10/bffdffffffff7g11/7cffffb9g15/",
  "bc9g16/abfffffffffbg11/34dg15/3f9fffffffffb9g10/bfffff39bffff5cg157/6f7fffffffff7fag11",
  "/2eg16/bfefbfffffffeeffbfffffbfag14/"]

/-- Packed bitset 18 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask18 : Nat := sunMask% [
  "g183/dg24/bffffdg17/dg24/bg47/bg23/bfffffbfffff7ffffebfffffbg10/ebg16/e3g28/ebg10/e5g1",
  "7/3ffffd1ffffeg17/dfffffdcg22/eg117/eg29/eg11/afeg17/dfffffdfffffffffbg19/dg125/dg17/e",
  "7g16/eg41/dfffffddg11/3g176/3ff3g11/bg35/3g14/bff7g50/bffbffffffffag43/d9g22/ddfffffeg",
  "47/dg29/cfffffdffffffff7ffdffeg32/bfffff7g14/7ff7ffffffffbffbg29/bfffff7fffffbg86/ag20",
  "/dg14/7ffdffaffbg11/dfffffbg11/ag20/2feg11/dg35/d5ffffd9ff3ff3ffefebg11/cg17/7g70/ddff",
  "fffdfffff5fffff7g236/eg113/7g265/dg12/7g20/bg11/bfd9ffffffffbfd1g17/3fffff3fffffbg11/3",
  "g32/efeg29/eg41/efffbg224/9g11/9g11/bfffff9g130/cg12/3g23/3g22/cbg16/dg24/7g17/bg35/ag",
  "23/5g29/9g17/9fffffdg158/eg13/eg11/eg29/eg11/eg14/"]

/-- Packed bitset 19 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask19 : Nat := sunMask% [
  "g141/7g18/7g22/d7g16/7fffff7fffffdg12/bffff7ffffff7g52/eg11/7bg16/7ffffffbfffffbg10/ef",
  "ffff7g29/e9g22/dfffffebg10/eg17/ddg10/eg23/dcffffeg41/eg87/afffffeg29/ag11/bfeg17/dfff",
  "bg11/bg19/dg143/e5g16/eg53/eg159/ag23/bf77g22/7g17/7fffbf73ffffdfffffffffbff7g16/effff",
  "fffffeffbg20/bffbffffffffag44/9g22/ddffffceg40/cfff7ffdg28/7eg14/7fffffefefffff7g21/ef",
  "faffefe7g14/6f66ffffffff2ffbffffffffaff2g16/7ffffff7g14/efeg27/7fffffeffdg17/bffffffff",
  "7g11/ag35/7fffffaffbg11/dg14/2ffaffeg19/6fffffffff7fdg41/d9ff3fffffefe3g11/4g17/7ffff7",
  "7g22/dg47/ddg11/7g629/7ffff79g16/7bffffffffbfd9ffffffffbf51g16/57ffbffbffffd9g11/3g32/",
  "efeg15/eg13/eg29/7g11/eg65/7fffffdg36/dffbf73fffffbffbffffffff7ffff7fffffddg14/7ff7fff",
  "ff5g29/9g28/75g11/9g11/3ffff7g144/3g23/3ffffdg17/5bg16/dg12/bg11/7g11/7g23/dg17/ag22/7",
  "4g16/7g12/9g16/7ffffff5g158/eg13/eg11/eeg28/eg11/eg14/"]

/-- Packed bitset 20 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask20 : Nat := sunMask% [
  "g183/dg17/bg11/dg77/eg11/7g41/eg35/64g22/bfffffag12/5dg15/b7bfff55ffffag23/dccg63/eg75",
  "/eg29/eg11/bfag17/9fffbfdfffffffffbg19/dg125/dg17/e5g16/eg41/dffffffdffffeg163/bg19/bf",
  "77bg21/7g18/6ffbf77bfffdfffffffffbff7ffffffbg43/bfbfffffffffag67/dddfffcecg41/df7ffdg2",
  "9/effffffdfffffff7fffffeg15/dg16/eefefa6g14/6f66ffffffbf2g11/affeg18/bffff7ffffaffffff",
  "fffeg32/effeffcg17/effffffff7g11/ag20/dg14/7fffffag14/dg17/eg22/6g11/dg33/bf55ffffddff",
  "3fffffefe7g10/7cg17/7ffff3g59/bfbg21/b7g180/9g41/bg13/eg15/dg21/7g29/eg324/7ffffbdg16/",
  "3fffffffff3f9dffffffffbf15g16/b7ffbfffffffddffffbg39/efag29/ag33/bfffffffefffbfbfffffb",
  "g155/bdg22/bg36/dg11/dg18/bg129/dfdg10/7g23/7bfffbf9g15/1g17/df9g22/7g12/dfffffdg15/bc",
  "g17/ebfffffffffbg11/34g16/bf9fffffffffbdg18/bffffdcg157/ef7fffffffff7fag11/2g17/bg11/e",
  "eg10/ag14/"]

/-- Packed bitset 21 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask21 : Nat := sunMask% [
  "g183/dg24/bffffdbg11/bg64/eg12/bg23/bfffffbfffff7ffffe3fffffbg10/ebg16/e3g28/ebg10/eg1",
  "8/3ffffd5ffffeg23/dcffffeg17/eg111/efffffeg19/efffffffff8g11/9feg17/dfffbfdfffffdfffbg",
  "19/dg141/efe7g14/2feg41/dfffbfddffffffff9ff3g152/2g23/3ff7ffffffffdffdffffffffdg20/2ff",
  "bff3g14/bff7fffffdg28/eg15/bffbffffffffcg43/d9g22/dfffffceffffffff6ffeg32/dffdg29/cfff",
  "ffdffffffff7ffdffefeg30/bfffff7g14/7ff7ffffffffbffbffffffffbff3g17/bfffff7fffffbg17/bg",
  "20/7fffffeg20/bg20/8g23/dg11/5ffdffbffbg11/dg14/2ffag20/2fefffffffffdfdg33/bfd5ffffdbf",
  "f1ff3ffefebg10/dcg17/7g32/dg37/ddffffddffdffdfffff7g218/bg17/eg77/dfdg17/dfffdg277/dff",
  "fffffff7ff7fffffbg17/bg10/d9ffffffffbfd1g16/d3ffbff3fffffbg11/3g32/efeg15/ag13/eg33/bf",
  "ffffffefffbg59/7g44/dffbff3fffffbff3ff1g11/bffffddg83/dg11/9g11/bfffff9g143/3g23/3g22/",
  "dbg16/dg24/7g53/ag23/5g29/9g17/9fffffdg158/6g13/eg11/eg21/bfffffffeg11/eg14/"]

/-- Packed bitset 22 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask22 : Nat := sunMask% [
  "g123/77g16/33g10/77g16/67g11/7g12/afff2g11/efeg10/bffff7fffff67f7fff7g29/bf3fff3fbg15/",
  "3fbfffbfffffffbfff7g13/bg11/3fff3g12/eg33/bag17/affffbbbfffbbg11/aag17/efffffbg36/bfff",
  "bg11/efbffffbfffafbg16/bg11/effffafbffffffbfffbbffffffbffaag10/eg23/bfffffffffafbffbff",
  "afffffffffafeffffffffbbfbg17/ag11/bfebbg13/bfffffefeg39/aaffffafafff62ffff6fefff32g16/",
  "2fbg10/bag10/bg10/67eg22/3ffffffffbffbf72f6fffffffff2ff6ffefeaff6f76g14/3f6g11/eg12/af",
  "7ff7g11/7g15/7fffbfffffff6f7fff2fffbfffffff2feg29/6g23/bfffff7fffff7g38/7bf7fffefffeff",
  "f67f7eff7efbf7g15/bf6g14/7fffff7bfe3ffff7g26/bffbfbfffffffafbbfbffabbfefeg35/eg12/bbg1",
  "5/bg26/77ff7ffffffff7g17/7ff7f77g20/7ff7g17/7ffffffff7ffff7ff7ff7fffff7g14/b7fb7bfffff",
  "ff2fbaff6fe7ffafffaf2ff2fb7ff2fb2ff2fffffffbafffaf3f7fbg21/eeg17/6g16/77g11/2ffffb2ffa",
  "fbfffaffaffefb2ffaf3fffffffffbfffffff7g21/bfb3ffff3ffffff6f7ff7g15/7ff3ffffffff2ff2f3f",
  "fefffffffff7f7ffbfffbg13/beff2ef7f6g14/33fffff6fe2g11/6g19/bff73ffffffffeff3ffffffffef",
  "efffaf6ffbfff3bg12/baffaffbf2fbfffffffffefffffffffbfb3g13/7fff7g13/7fff7g11/7fbbfffbbb",
  "fffbfbffff7fff7fbbg35/bffff3bff3fffffff7fff7f7ff7g15/7f3bbg10/2f77f33fbbfefag15/baffff",
  "fffbbfffag15/bfbf7fbfb77feeffff3ff7fff7g65/eg11/eg18/eg23/eg142/7g16/7g23/77g16/7g26/7",
  "ff7fffff77g22/3bffffffffefbff7ff33ffffffffeffaf7ff32g14/eff2ffff3g12/bfffffff7efffffff",
  "bg26/bffffbg18/bffbg35/bffffffffbffbfbfffbfbbffbfffffbfbg27/7fbfffffffbf7ffffffffbbfbf",
  "fffffff3ff3fbg19/bf3fbffffffbffbfbfbfbfb7ffffffff3fbfff7g20/7fff7ffffffffbff3g14/7ffff",
  "37f77bb3ffbg14/7f7g12/bb33fffb37ff3ffffffb7g125/7g35/3fff3bg18/bff3bg11/3bfff7fbffffff",
  "bfffbbffffff3ffb3f7ff3fb7fff7f7fff7g16/bbbfffffff7ff6ffeffebfafffaf2fffffffbaaf2ff2g11",
  "/ebf7fbfbfffffffffbbb7bffff7ffbfffffbfbffff7g125/eg13/bffffbg12/bafaeffffffffbfeefffff",
  "fffeffeffffffffeffeafffag14/bbfbfbbbfafffffbfbffffff"]

/-- Packed bitset 23 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask23 : Nat := sunMask% [
  "g172/7g11/7g12/eg17/eg196/bg11/bg11/eg18/efffffbg36/bfffbg18/bfffffbg16/bg104/eg10/bbg",
  "33/ebbg140/7g23/7g14/7g11/6fffffefffff7ff6g14/7g81/bg115/bg14/7f7efffeg19/bg58/bg21/bb",
  "g53/bg73/7ffff77g20/7ff7g17/7g16/7g27/7g14/6ff7ffbfffef6ff3ff7ffaff2ff2ffffffffbfffff3",
  "g80/2ffbffffffffbffffffffag11/bg44/7f7g21/7g26/7ffffbfffbg13/beff2ff7g16/33g20/7g19/bf",
  "ff3g36/bg12/bfffbffffffbg203/eg70/7g65/eg11/eg18/eg166/7g95/7g23/bg17/3ffffffffeffbf7f",
  "ffbg14/eff2g144/bg61/bg15/bg35/bfbfffbg36/7fff7g37/b3g17/7g15/b33fffbg12/7g125/7g117/7",
  "f7g42/bfffaf6fffffffffaf2g15/bf7fffbg12/7bg160/bg18/affeg35/eeg18/bbg22/"]

/-- Packed bitset 24 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask24 : Nat := sunMask% [
  "g123/eg17/25g16/27bfffffffffeg11/e5g12/efff6fffff7fffffedg11/dffff7fffff75g41/7g10/aff",
  "fff37ffff3g13/eg12/bffbff7fffffbffaff7ff7fffff67eg21/66g28/afffff27bffff7g11/eefff6fbb",
  "ff77ffffeg17/7fffff66efffeg41/efdg15/edg16/effffffffdfffdffffffddg11/dffefdg18/defag27",
  "/efeffffffffbbfag17/effbg12/bfffdg15/eg141/efe5g14/6f6fffffffff6ffdffffffff6f64g16/6g1",
  "1/eff7g14/7g11/eg37/bfffffffffag29/ef9g17/dfffbg13/dg19/ef6eg14/bf77bfffffcfbfffffefff",
  "afff7g17/6fffbf77bg13/bfe6ffff7fbfffffffffeg35/afbfffefffafffffffeg23/eg12/dg23/dddffe",
  "ecg16/eg22/efcf7ffdf77f7g18/effff7ff77ffffffffeff7fffdfffecf7ff7ff7ff7fdg18/befa6g14/6",
  "ff6ffffffaf2faffb7ff6ab2ff6fffffffbbfffbfff7fbf3ff7bbffaeffffffff6feeffff7g26/5ef7cg16",
  "/b6ffbfbfff6ffdf76fb6ff2f3fffffffffbfffffff7ff77f77fdfffff77fffff2ff4f5ff7ff5fff4g19/7",
  "eff4g16/efffffffff7ffffbg17/bbfffffffeffffffffbfffdf33fffff6fe4g10/64g22/3g36/7bg23/bg",
  "21/b7g155/dg24/9g16/dfffffffbffffbffffffbfff7g12/9f7ffdfffffff7fff5dg21/6g59/eff7fffff",
  "fffeff7g161/7fff5g16/7g24/7g16/7g24/dg10/77g22/3dg16/37ffffffffbfbdf3ff37g14/bfffffff7",
  "ff3bffff9fffdf3ffbff9g35/befag23/efef7feg32/3ffffffffefffffbfbbffbfffffffbg45/7fffbfbf",
  "9fffffffff37bdbfbg17/7fd7bf77bfffbfffbfbffdfff7ffff7ffdfffddg18/7ffb5g22/bfff7fbdfffff",
  "ffb3g19/7g12/df33fbfbb3ff7ffff7fbg126/dg39/7bfffbf9fffffffff37b9ff3g13/bfffff9g12/7fff",
  "fddfff7f7ff7fb5fff7dfffffdg13/efbcg14/affebfbfff8f2fbfffffbeef2f34g11/ebfff7f9fbfffbff",
  "fbdf3bfff9bffbfffff7fbfff75cg138/3ff77g14/afbeffffffff3faff37ff7ff6f3fffffffffafffefff",
  "efff3f77ffffeefbbffffb7fafffff7ffffffff"]

/-- Packed bitset 25 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask25 : Nat := sunMask% [
  "g291/eg11/7g41/eg13/eg21/66g28/ag12/7g16/efbfff77ffffeg24/eeg45/eg17/eg75/eg29/efeffff",
  "fffffbfag17/eg15/bg163/e5g16/eg41/eg11/eg183/bf77bfffffeg15/7g17/efffbf77bg13/bff7ffff",
  "ffbfffffffffeg45/eg68/ddfffefcg39/efff7ffdg32/7g11/7fffdg17/dg19/efa6g14/6ff6ffffffaf2",
  "g11/aff6g18/bf3ff7ffffafffffffffeg35/effcg17/effffffff7g11/ag23/7g11/7fffffaffdg11/dg2",
  "0/eg19/efffffffff7g47/3fffffefedg10/74g22/3g61/bg21/bg181/9g53/9g17/dg21/7g59/eg299/bd",
  "g16/37ffffffffbfbg33/bffffffffdffffbg39/efag23/efffffeg41/efffffbfbfffbfffffffbg45/7ff",
  "fffbf9g13/bfbg23/77ffffbfffbfbffffff7g34/b5g22/bfff7fbdffffffffbg32/dff3fffbffff7fffff",
  "fbg166/7bfffbf9g15/3g19/9g17/dg16/7dfffffdg13/effcg14/affebfffffff3g11/eff4g18/9g10/df",
  "fffff9g16/5eg157/eg11/7fafffffffffefbg17/efff7f77ffffeeg10/eg14/"]

/-- Packed bitset 26 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask26 : Nat := sunMask% [
  "g161/bg22/7g12/eg119/eg12/bg11/bg16/eg22/eg36/bg16/eg90/dg16/dg25/dfffdfffffffdg11/dff",
  "ffdg18/dg30/eg10/bbg35/bg164/7g14/6g11/6g11/6ff6g96/bg41/dg35/dg37/bg17/efffeg43/bff7g",
  "62/eg68/ddg47/df7ffdf77g41/7g16/7ffffdg18/bfff6g14/6ff6ffffffaf6ffffb7ffeeb2ff6fffffff",
  "bbfffbfffffbg22/eg35/cg17/6ffbffffffffdffffffffag11/bg29/bff5g11/4g23/4g26/7g22/bbg22/",
  "33fffffeffcg11/4g60/bg23/bg22/7g155/dg24/9g53/bf7g10/7fff7g263/5g41/7g41/dg11/7g23/dg1",
  "7/7g13/3g35/bfffdfffffff9g118/bbg60/bfff9g11/bg23/dg13/bffffdg35/7fff5g26/7g10/b3g32/d",
  "f33fffbb7ff7g133/dg46/dg35/dg30/dfff7dg37/effebfbfff8f6ffffffffeef6ff4g11/ebfffffbg10/",
  "df7bg20/7eg138/3fff7g14/effeffffffff7fffff7fffff7g11/efffeg18/bfffffb7g16/"]

/-- Packed bitset 27 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask27 : Nat := sunMask% [
  "g142/dg41/dg29/dg115/bg11/bg16/eg22/eg36/bg150/dg11/dg11/dg23/dg30/eg11/bg22/bg12/bg16",
  "4/7g41/6g31/7g180/bfffbg13/efffag25/bff7bg13/bff7ffffffbg55/eg68/ddfffffcg43/7ffdff7g2",
  "9/7g11/7fffdg17/dg18/bfff6g14/7ff6ffffffaf2ffffb7ff6eb2ff6g18/bf3ff7bg48/5fffcg17/6ffb",
  "fffff6ffdf76ff6ff2g22/77ff7fdffffff7fffff3ff5fffffff5fff4g23/4g26/7g46/33fffffeffdg11/",
  "4g59/7bg23/bg22/7g180/9g36/bfff7g12/9f7ffdfffffff7fff7g85/7g173/7fff5g41/7g41/dg11/7g1",
  "39/bg28/eg36/bg16/bbg10/bg49/bfff9g11/bdbg35/bffffdg35/7fff5g26/7g10/bbg32/df33fffbb3f",
  "f7ffffffbg126/dg39/7bfffff9g10/7bbg22/9g17/dg11/bdfff7dfffffdg16/dg14/bffebfffffff3fff",
  "ffffffef6ff4g18/bg10/df7ffffdg11/bffff7eg138/3fff7g26/7ffff37ff7ff7g23/7ff7fffffefbfff",
  "fff7g16/"]

/-- Packed bitset 28 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask28 : Nat := sunMask% [
  "g141/7g42/7g16/7fffff7g29/77g52/eg11/7g41/eg13/eg21/eeg28/eg29/eg11/eg71/efdg16/dg16/e",
  "g12/dffffffdg17/dg19/eg29/efefffffffffbfag17/eg15/bg163/e7g16/eg41/eg11/eg67/bffffffff",
  "feg29/ef9g21/bg13/dg37/bf7fffffffcg15/7g17/6fffbf77g14/bfe7g52/bfbfffefffag68/ddffffeg",
  "40/efcf7ffdg32/7g11/7fffdfffedg10/7fdg19/efa6g14/6ff6ffffffaf2g11/2ff6g18/bffff7bg15/e",
  "g33/ef7cg16/b6ffffbfff6g11/2f3g17/7fff7f77ffffffff7fffffbff5g11/4g20/eg19/efffffffff7g",
  "47/3fffffefedg11/4g22/3g61/bg21/b7g180/9g16/dg23/7g12/9ffffdg11/5dg262/5g16/7g24/7g16/",
  "7g24/dg10/77g22/3dg16/37ffffffffbffdg28/7g12/dg44/efag23/efefffeg41/efffffbfbfffbfffff",
  "ffbg45/7fffffbf9g35/dfbf7fbfffbfffbfbg19/dg21/b5g22/bfff7ffdffffffffbg19/7g12/dg11/7ff",
  "ffffbg166/7bfffbf9g15/3g19/9g17/dffff7g11/7dg19/effdg14/effebfffff8fbg11/eff4g18/9fbff",
  "fbffffdffbfffdg11/bffff5cg157/eg13/efffffffffefbg17/eg23/ag14/"]

/-- Packed bitset 29 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask29 : Nat := sunMask% [
  "g141/5g18/3fffbf7ffff7g11/d7g10/7g11/7fffffdbg11/3g14/bff6g35/6ffffeeffb3effffb7affaf7",
  "affffffffa776ffaf7fffbff3fffbfafffff7ffffe3fff37bg10/cbg15/bd9g21/bccfffbc8fffbfdffffc",
  "g11/eeffffd8fffffdffffeffffffbffffeffffffdffffdcffffeg10/bfafffffbg22/effffffcg11/9g10",
  "/eafffff8g11/9g10/ebg11/cg14/affffffbg18/efffffffff8bg10/9fefffffffffefefffefdfff9fdff",
  "ffbdfffbg12/bffffffdfffff4fffffffffbff2g20/bfebffff47ff1f6affff62ff2f62ffffffffbfeefff",
  "f72g20/aff7g10/57g20/d351g14/2f6ffff755fff3fcfffb71g20/1f5fffbfd9ffffffff33f3fffff3fff",
  "bfbffffffff5f4effffffffbbfag20/6f6affffffff236afffbeaff1ffcg14/8f5cff3f7bg14/afebfff37",
  "9fff75eg14/27g22/3f7ffff7f4ff474cfffb7eff1f5g15/2f7fff3f73ffffdfffffffffbfe7fff37dffff",
  "ffff9fcbffffffffaffbffdfddg17/bffffcdg10/edg20/affbffbfdffffff9ffffffffbg13/ddffdfceff",
  "ffffff67ffff77g24/cdff57fdffff7dff5ffcfffffffff7feff4f7cffdffdffffccff77ffffefefffff7f",
  "fff77fff1f53g11/bff7ff3g14/7f77ffffffff17fbffff71ff3ff3g14/9f59ffffd3g17/7fff7f9ffffff",
  "ff5ff7ffffffff7ff7ff5ff5g17/3fffbf7ff6bfffffbf3ff0ff1ffffffffbff3ff4ff7ff5ffffffffbff7",
  "ff7ffbff3fffbfdfffff5ff3g11/2ff2ff77f7g16/6fffffffff575ffffff1g14/e762g16/caff37f3ffef",
  "e3fffffffff7f4g14/6bf6fff375g21/76fff036cfffbf7g14/a766ff2f7fff3fffffffecff7fffffbff7g",
  "134/9f5g15/5bf9g14/3f6afffb5dg16/c8ffffffffbffeffffffff1f59ffffdg11/effffb7dffffdcff9g",
  "11/bg23/ag23/8fdfffffffffafffff9fdfffbg17/bg150/7f7fff7f3g16/73fff3f7fffffffffbfbffff7",
  "3fffffffff7fffffff3fffffbg17/bfff37bfff777ff7f53ffffffff7ff7ff7351g16/62g15/b70ff2f50f",
  "fffffffa762ff0f51ff3ff3ffffc8fff3ffffefe3fffbg28/dbg16/6ffffffb7g33/4f7fffdfffffffefff",
  "ffffffefefffff7g27/5f5g22/357fffffffffbfdg16/77ff7f5dff3f73fffbfbff37f7fffff7ffff7bfff",
  "755g14/37f3ffdf75g21/77dfff7f9fffff5ff1ff1g14/5f75g11/9g11/3ffff79fff77fff7ff3ffffffff",
  "77f7ff7f7bg14/bffbffffffff337bffffffff3f7bg14/7f7fffbff3ffffffff37f7fffff3fffffffff7g1",
  "7/7f3g22/73fff7d7g10/77ffff5bfffffffff773ffff53g11/bg11/3fffffbfff7ffffffd3g16/d9g17/2",
  "fff7f4ffffdffffff8ffffd4g11/effffd0ffffdfffffd9fff7f3fffffffff7f9fff7f4g122/bg14/efffb",
  "g16/eg13/eefffbfefffffeffffffffefeeffafffffbg11/bfffffbfeffffbfffffffff"]

/-- Packed bitset 30 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask30 : Nat := sunMask% [
  "g160/3g53/bg11/bg17/7g59/bg23/3fffffbfffff7fffff3fffffbg11/bg17/bg59/bg17/bg17/eg134/e",
  "g35/8g11/9g23/bg11/bg161/dff5g14/2g14/cg26/9fffffbffdffffffff3ff3g152/2g23/3g11/5ffcff",
  "ffffffdg17/afffff3ff3g14/bff7fffffdffffffffdffbg17/dg17/bg53/9g26/dffeffffffff6g35/5ff",
  "dg26/cffcfffffdffffffff7fffffeg17/bg14/bfffff3g14/7ff7ffffffff3ffbffffffffbff3g14/bffb",
  "g29/bg26/dffdg17/bffffffffeg11/8g17/dfffffdg17/bffbfffffdfffffdff3g11/2ff2g32/dg44/bff",
  "3ff3ffeffbg11/cg17/7g32/1g29/bfffffbffffffffdff7fffffbff7g134/9g35/bg47/5g35/dg59/dg17",
  "/dg284/bg11/7fffff9g17/bg20/bff1g14/bff3ffbff3fffffbg11/3g50/6g41/cfffffdg116/dff3ff3f",
  "ffffbff3ff7fffff7fffffbfffffdg14/3ff7ffdff5g29/9g26/dff5g11/9g11/3fffff9g143/3g23/3g23",
  "/bg29/bg11/7g17/3g17/9g17/ag23/5g29/9g17/9fffffcg241/"]

/-- Packed bitset 31 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask31 : Nat := sunMask% [
  "g141/7g18/3g22/d7g22/7fffffdbg11/bg17/7g46/efffff7bffff7bg29/bg10/e3ffff7bg28/ddg22/df",
  "fffffafffffdffffdg17/dcg34/ddffffeg41/eg18/dg29/dg64/efffffffffag11/bfeg17/dfffbffffff",
  "fdfffbg19/dg144/7g14/2f6g12/effff7g21/bf7g15/bg25/4g33/6g41/af5fff3f7g15/afffffff7ffff",
  "f5g39/bf7g11/ccfffffeffff5g15/af7fffbf73ffffdfffffffffbfe7ffff7dg10/eg17/ddg17/bffffcg",
  "39/bffffffff9g22/ddffffdeg40/cfff7ffdg26/effeg14/7fffffefefffff7fffff7fffff7g18/7g14/7",
  "f77ffffffff3ffbfffff3ff3ff3g14/bf7ffffff3g53/5g17/3ffffffffeffffffff3ffag17/eff7g20/bf",
  "f3fffffdfffff5g40/efffffffff7fdffffff9g34/dbff3fffffefe3g11/4g22/75g22/efffffeffffff7g",
  "34/edg11/7g173/bg23/9g20/3ffbg23/dfffffdg82/dg281/dg17/59g16/7bg16/72ffaf72g14/af57ffb",
  "ff3ffffd9ffffffffeff3g50/6g41/ef7g11/eg17/7g29/5g23/dg39/3f7fffffffff3g13/7fffffdg24/5",
  "g29/9g28/75g11/9g11/3fffff9g166/73ffffdg11/77ffff5bg16/5g12/bg11/7g16/d7g16/d9g17/ag17",
  "/8ffffd4g16/ddg10/d9g17/9fffff4g158/eg13/eeg11/eg14/efffffbg11/bfffffffeg14/"]

/-- Packed bitset 32 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask32 : Nat := sunMask% [
  "cfff46ffffffff5f5d4fcf44ff5ff56fff67ffffffff4f4fefefefffffff6fff77cf4f5c5f5ff5ff6f7fcf",
  "4fc44f6f4cffffff4fcf545f5ff5ef6fe7cccfceffffff4fcfff44cf44ffffff77ff7746ff4664cf4f6fef",
  "ff66fff6ccffcdc5cfdc55dfdf44cf4445cff44fff64ffffff46df5477g10/4c4f56ffffff444f5c444f54",
  "4c4f5466eff6ffffffff5f5f776f7f44ffd4c4ff55c44f5c5dffd5444f5f445fd44f6f5466ef7efccfdc55",
  "5fd7e66ff6g120/ecffdfffffffecffdcecffdcecfffcfeg10/ecffdfeeffffecffdcecffdfecfffcfdffd",
  "dfefffeecfffcffffdceffffefdffdfffffffeefffe4cfff6g13/cefde4ccf666eef664cdf4f6ecf4f6e7f",
  "7f4cff464cff47dd5fffffffff5c4f464c5fc64f6f466e6ffe4f4f765d5fd76e6fe67fff57ffffff5d5f5d",
  "5fff575d5f5577ff77555f57f55f5fffffff77ff77fdffddff5f5d555fd5575f5f5ddfd55f7f55ffffff57",
  "df55575fdd777ff7445f4fffffffccdfcfcc5f5fcf5f4f66ff6fd55f4fffffffeeffef55ff5f44ff6feedf",
  "df55ffdf445f4f445fcf6f7fffeeffef445f5f755fffef7fef44ff47fffffff4ff4e44ff46ccff4666ff67",
  "e6fff66fff4f66ff6f6fff6654ff4fcfff5eddffdf5dfff744ffe6cfff4766ff6ef4ff5655ffdf66ffe6f4",
  "4fc6fffffffeffeef44fc4fc4fc6f6efe6f55ff7f46fcff6ffeff5ffc4f4ffcff45fdcf55fd5f66fe6f44f",
  "c6ff6fd4f66feef44ff6f77ff7f66fe6cccfceffffffcccfccfeefeeccdfcceeefeecedfcfeccfcfffffff",
  "ddffddccffcdcccfdcdddffdcccfcdeeefeecfefcceeefeecccfdcffffffefefeeg120/76ff67ffffff544",
  "f4c766f665c4f4cfeefeef5df5776cfcf766f6fd4ff44feffefd44f5c555fd5544f4fffffff5f7f5576ff6",
  "e544f5cd55fd5776fe6ee6f6fffffff4c4f4fffffff4c4f4f6eef6f5c5f4f6c4f4fee6f6f4cff4fddff5fc",
  "ccf5ffddfdf4c4f4f4c4fcf4f6f4f6e6fff4c5f5fddffdf6f6fef74ffeeffffff46ffcc44ffccfdffdd66f",
  "fee44fffe64ffff66ffef64ffdcffffffd7ffddfffffff4fffc44ffccffffccf7ffee44ffdc57fffd66ffe",
  "e444f56ffffff444f5c444f545d5ff566ef76447f56744f5f666f7f44ff54ccffdfe4cf5c555fff544f544",
  "45fd44fff7466ef7ec45f54555fd56f6ff66e6f6fffffffeeefef666f6f6f6fefe6ef6f667f6f666f6f666",
  "f6f66ff6f66ff6feeefff777fffffffff666fff6f6f6ff76f6fffffff77ffff67efeff55f57fffffff44f4",
  "ef64f46fc6f46f6ef66f4ffc6fffffff6ff6ff4ff4ff4ff47f44ffef55fdffffffff44fc6ff6f4eff6f6ef",
  "f4f76f55fd7fe6ff6fddfdffffffffccfdcfccffcfccfecffffefffdfcffffffffeffeffcffccfdffcdfcd",
  "fddfdffddfdcfccfecfceffffddfeefeefdcfdg14/45f66fffffff65f6cf55f64fc5f64feffeef4ff76f45",
  "f6ff67ffff4ff64fcffedf55f7ff55ff5fc7ffcf67fe6ff7f64feffeef67f76f55ff5f67ff64f4f46fffff",
  "f4f4f4e4f4f64cf5f44efef674fff666f6f6f6f7f6f4fff444fff65cfcf5c5f5fd5ffcf44cfcfcc4f6f446",
  "fff6e4f4f5c5fffd56f6ff77d5f57ffffffdd5fdd5ddf555d5f55ffff777f5fdfffffff7f7f7f5dff555df",
  "f55dd5fdf5d5fd5ff7f775d5fd55f7f7ffffffffd5f575ddfd57f7ff7edcfeeffffffcfcfcccdcfcfcdffc",
  "fffffffcddfcefdcfcfefefefcdffcccdffcfcdcfdcdddfddefefeecdcfccdfefccefeffecdefdfffffffe",
  "fefefcccfceffffffdccfcfcccfceccffcefeffeeccdfcefccfcffeefffdfffdfcfffcfcecfdedddfdfcdc",
  "fcececfcecfefceeeffefcccfdedddfdfeeefef644f46ffffffcccfcc445f44g12/445f56664f4feeefef5",
  "5ff5f66ff67decfdc555fd5ffffff444fc4g12/444f54555ff5ff6fe67e6f66g12/755f577e4f46feefef5",
  "fff46744f4f766fef54ff46deffcff55f5f5f5fdf544f4f54ffce5f6f46f66f6e544f56555fd7766fe6544",
  "f4fffffff544f4f564ff45c4f44feefeeffffff744fff7f7fff54ff4f54ff65f44f5c555ff5544ff4544fc",
  "45f6fc4766f6ef54f56777ff7767ff6464fe6ffffff464f4ccecfccffffff7eef6e465f46f64f4ff67f6ff",
  "ffffff6ff45c66ffc577fd5464f44464ffc4f6f45676f6f464f5cfffffff76fe6757f57ffffff757f5ffff",
  "fdf7f7f5777ff77757f5777ff5f777f7f75ff5775ff7ff5ff5ffffffff77f57f57ff77f7f57777f7ffd7f5",
  "7757fd777fff764ff46ffffffc44f4c444f4f4cff4466ef66447f476f4f4f666f7fc4ff6444ff45d55f5d5",
  "55fdd445f4f44cfc45fff75ffffff666f765f5fd7666fe6"]

/-- Packed bitset 33 in the quad geo6r10neg x certificate. -/
noncomputable def certificateQuadGeo6R10NegXMask33 : Nat := sunMask% [
  "4fff46ffffffff5f5d4f4f44ff5ff56fff67ffffffff4f4fefefefffffff6fff77cf4f5c5f5fd5ff6f7f4f",
  "4fc44f6f44ffffff4f4f545f5ff56f6fe7cccfceffffff4fcfff44cf44ffffff77ff7744df4664cf4f6fef",
  "ff66fff6ccffcdc5cf5c55dfdf44cf4445cff44fff44ffffff44df5477g10/444f56ffffff444f5c444f54",
  "4c4f5466eff6ffffffff5f5f776f7f44ff5444ff55c44f5c55ffd5444f5f445fd44f6f54666f7efccfdc55",
  "5fd5666ff6g120/ecffdfffffffecffdcecffdcecffdceeg10/ecffdfeeffffecffdcecffdfecffdcfdffd",
  "dfefffeecfffcffffdceffffefdffdfffffffeefffe4cfff6g13/ccfde4c4f466eef664c5f4f6c4f4f6e7f",
  "7f4cff464cff47dd5fffffffff5c4f464c5fc64f6f466e6ffe4f4f565d5fd76e6fe65fff57ffffff555f5d",
  "5fff555d5f5577ff77555f57f55f5fffffff77ff77ddffddff5f5d555fd5555f5f555fd55f7f55ffffff55",
  "5f55555fd5777ff7445f4fffffffccdfcf445f5f4f5f4f66ff6f455f4fffffffeeffef55ff5f44ff4fccdf",
  "df55ffdf445f4f445fcf6f7fffeeffef445f5f555fff6f7fef44ff47fffffff4ff4e44ff464cff4666ff67",
  "66fff66fff4f66ff6f4fff4654ff47cfff5eddffdf55fff744ffc64fff4766ff6ef4ff5655ffdf66ffe6f4",
  "4fc6fffffffeffeef44fc4fc4fc4f6efe6f55ff7f44fcff6ffeff5ffc4f4ffcff45fdcf55fd5f66fe6f44f",
  "c4ff6fd4f66feef44fd4f77ff7f66fe6cccfceffffffcccfccfeefeeccdfcceeefeeccdfcfeccfcfffffff",
  "ddffddccffcdcccfdcdddffdcccfcdeeefeecfefcceeefeecccfdcffffffefefeeg120/76ff67ffffff544",
  "f4c766f665c4f44feefeef55f57744f4f766f6f54ff44feffefd44f5c555fd5544f4fffffff5f7f5576ff6",
  "e544f54555fd5776fe66e6f6fffffff4c4f4fffffff4c4f4f6eef6f4c5f4f6c4f4f6e6f6f4cff4f5dff5fc",
  "c4f5ffd5fdf4c4f4f4c4fcf4f6f4f6e6fff4c5f5fddffdf6f6fef44ffceffffff44ffcc44ffccfdffdd66f",
  "fee44fffe64ffff66ffef44ffdcffffffd5ffddfffffff4fffc44ffccffffccf7ffee44ffdc55ffdd66ffe",
  "e444f56ffffff444f5c444f545d5ff566ef76445f56644f5f666f7f44ff54ccffdfc44f5c555fdf544f544",
  "45fd44fff54666f7e445f54555fd56f6ff6666f6fffffffeeefef666f6f6f6f6f66ef6f667f6f666f6f666",
  "f6f66ff6f66ff6feeefff777fffffffff666fff6f6f6ff76f6fffffff777fff676feff55f57fffffff44f4",
  "ef44f46fc4f46f6ef66f4ff46fffffff6ff6ff4ff4ff4ff47f44ffef55fd7fffffff44fc6ff6f46ff6f6ef",
  "f4f56f55fd7f66ff6fddfdffffffffccfdcfccffcfccfccffffefffdfcffffffffeffeffcffccfdffcdfcd",
  "fddfddfddfdcfccfccfccffffddfeefeefdcfdg14/45f66fffffff45f6cf55f64fc5f64feffeef4ff76f45",
  "f6ff67ffff4ff64fcffedf55f7ff55ff5f45ff4f67fe6ff7f64feffeef67f76f55ff5f67ff64f4f46fffff",
  "f4f4f4c4f4f444f5f446fef674fff466f6f6f6f7f6f4fff444fff45cf4f5c5f5fd5ff4f44cfcfcc4f6f446",
  "fff6e4f4f545fffd56f6ff75d5f57ffffff5d5f5d5d5f555d5f55ffff775f5f5fffffff7f7f7f5dff555df",
  "f55dd5f5f5d5fd57f7f775d5fd55f7f5ffffffffd5f555d5fd57f7ff7cdcfceffffffcfcfcccdcfcfcdffc",
  "fffffffcddfcefdcfcfefefefcdffcccdffcfcdcfdcdddfddefefeecdcfccdfefccefeffecdcfdfffffffe",
  "fefefcccfceffffffcccfcfcccfceccffcefeffeeccdfcefccfcffeefffdfffdfcfffcfcccfdedddfdfcdc",
  "fcecccfcecfefceeeffefcccfdedddfdfeeefef444f46ffffffcccfcc445f44g12/445f56644f4feeefef5",
  "5ff5f66ff67dccfdc555fd5ffffff444fc4g12/444f54555fd5ff6fe6766f66g12/555f575c4f46feefef5",
  "fff46744f4f766f6f54ff46dcffcfd55f5f5f5fd7544f4f54ffc65f6f46f66f6e544f56555fd7766fe6544",
  "f4fffffff544f4f544ff45c4f44feefeeffffff744fff7f7fff54ff4f54ff45d44f5c555ff5544ff4544fc",
  "45f6f44766f6ef54f54777ff7767ff6464f46ffffff464f4ccecfccffffff66ef66465f46f64f4ff67f6ff",
  "ffffff6ff45c64ffc575fd5464f44464ff44f6f45676f6f464f54fffffff76fe6757f57ffffff757f5ffdf",
  "fdf7d7f5777ff77757f5775ff5f777f7f75ff5775ff57f57f5ffffffff57f57757fd77f7f57777f7f757f5",
  "7757fd7777ff744ff46ffffff444f4c444f4f4cff4466ef66445f476f4f4f666f7f44ff4444ff45d55f5d5",
  "55fd5445f4f444fc45f7f55ffffff666f765f5fd5666fe6"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R10NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R10NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R10NegXMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R10NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R10NegXMask4
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R10NegXMask5
private noncomputable def m8 : Nat := certificateQuadGeo6R10NegXMask6
private noncomputable def m9 : Nat := certificateQuadGeo6R10NegXMask7
private noncomputable def m10 : Nat := certificateQuadGeo6R10NegXMask8
private noncomputable def m11 : Nat := certificateQuadGeo6R10NegXMask9
private noncomputable def m12 : Nat := certificateQuadGeo6R10NegXMask10
private noncomputable def m13 : Nat := certificateQuadGeo6R10NegXMask11
private noncomputable def m14 : Nat := certificateQuadGeo6R10NegXMask12
private noncomputable def m15 : Nat := certificateQuadGeo6R10NegXMask13
private noncomputable def m16 : Nat := certificateQuadGeo6R10NegXMask14
private noncomputable def m17 : Nat := (sunMask% ["g3600/"])
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := certificateQuadGeo6R10NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo6R10NegXMask16
private noncomputable def m20 : Nat := certificateQuadGeo6R10NegXMask17
private noncomputable def m21 : Nat := certificateQuadGeo6R10NegXMask18
private noncomputable def m22 : Nat := certificateQuadGeo6R10NegXMask19
private noncomputable def m23 : Nat := certificateQuadGeo6R10NegXMask20
private noncomputable def m24 : Nat := certificateQuadGeo6R10NegXMask21
private noncomputable def m25 : Nat := certificateQuadGeo6R10NegXMask22
private noncomputable def m26 : Nat := (sunMask% ["g3600/"])
private noncomputable def m27 : Nat := (sunMask% ["g3600/"])
private noncomputable def m28 : Nat := certificateQuadGeo6R10NegXMask23
private noncomputable def m29 : Nat := (sunMask% ["g3600/"])
private noncomputable def m30 : Nat := certificateQuadGeo6R10NegXMask24
private noncomputable def m31 : Nat := certificateQuadGeo6R10NegXMask25
private noncomputable def m32 : Nat := certificateQuadGeo6R10NegXMask26
private noncomputable def m33 : Nat := certificateQuadGeo6R10NegXMask27
private noncomputable def m34 : Nat := certificateQuadGeo6R10NegXMask28
private noncomputable def m35 : Nat := certificateQuadGeo6R10NegXMask29
private noncomputable def m36 : Nat := certificateQuadGeo6R10NegXMask30
private noncomputable def m37 : Nat := (sunMask% ["g3600/"])
private noncomputable def m38 : Nat := certificateQuadGeo6R10NegXMask31
private noncomputable def m39 : Nat := (sunMask% ["g3600/"])
private noncomputable def m40 : Nat := certificateQuadGeo6R10NegXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo6R10NegXMask33
private noncomputable def m41 : Nat := (sunMask% ["g3600/"])
private noncomputable def m42 : Nat := (sunMask% ["g3600/"])
private noncomputable def m43 : Nat := (sunMask% ["g3600/"])
private noncomputable def m44 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [75383, 221770, 22312, 50679, 9141, 75493, 27905, 248676, 144229, 75520, 131339, 100612, 104122,
    63198, 34219, 22806, 75567, 31046, 235923, 83166, 37654, 83528, 22708, 22773, 49487, 258511,
    80334, 27945, 75721, 9498, 27960, 209076, 82149, 9367, 9389, 22454, 170268, 34884, 38330,
    129926, 63386, 257555, 312640, 153260, 99599, 63586, 111830, 27828, 75940, 226004, 158981,
    267327, 9815, 111855, 270120, 214417, 153116, 41224, 10736, 188653, 222180, 56006, 2144,
    28771, 31511, 55415, 1553, 23662, 28066, 345741, 31610, 10893, 844, 854, 921, 111920, 64673,
    40422, 114137, 197269, 159316, 54010, 184599, 164763, 104373, 196592, 10516, 206324, 86325,
    80403, 25074, 32165, 98606, 23878, 51012, 80387, 120735, 252582, 155258, 112233, 102537,
    104544, 48363, 76235, 23379, 55828, 136900, 23907, 51658, 80311, 127346, 63919, 104964, 76353,
    76142, 89909, 160938, 221783, 51063, 76639, 1418, 51319, 237105, 41263, 88957, 137645, 247263,
    155832, 156090, 340410, 163445, 176765, 134208, 89760, 159189, 34398, 299542, 2440, 183273,
    143284, 232983, 340984, 224441, 220148, 242295, 243191, 52588, 112668, 13394, 235089, 93103,
    202657, 258656, 77590, 49997, 13678, 303418, 14857, 148187, 106554, 98998, 336173, 243732,
    211622, 64784, 232655, 156550, 173328, 41507, 154249, 1791, 102805, 53066, 137414, 98682,
    210068, 57675, 207229, 41463, 251144, 303292, 56849, 103843, 65872, 137501, 90048, 48404,
    188781, 304938, 25289, 230712, 2699, 57804, 56407, 91999, 120713, 159412, 147183, 28542,
    197965, 51812, 243494, 56478, 166183, 87193, 226732, 247432, 104671, 11234, 302067, 252748,
    114252, 220114, 57957, 105911, 58011, 66059, 132362, 231474, 215761, 295131, 345596, 235008,
    84191, 102226, 115198, 159489, 256309, 14491, 250845, 195448, 201672, 14584, 67738, 92395,
    222579, 201699, 118319, 24667, 290947, 105583, 138732, 41899, 78578, 177048, 122489, 198333,
    177067, 314758, 266737, 77645, 173910, 66308, 29278, 317282, 185399, 181613, 165862, 211092,
    34264, 137608, 65061, 226234, 93533, 24333, 147211, 89968, 147018, 65665, 77292, 87000, 87153,
    35913, 144152, 14199, 162537, 53328, 56818, 42161, 201606, 102628, 316194, 171236, 78158,
    121388, 11199, 3466, 2646, 25264, 153264, 151987, 147190, 56947, 89114, 2114, 336657, 220103,
    171272, 121092, 57132, 49949, 12039, 57974, 153002, 147502, 118164, 102462, 144518, 25527,
    267463, 251071, 66663, 101643, 77518, 98866, 147385, 222408, 58141, 13318, 15305, 186195,
    81413, 114522, 196230, 4419, 250822, 31981, 39034, 3658, 15389, 243588, 287321, 36044, 235550,
    134292, 68782, 171477, 132116, 106406, 67002, 81463, 211384, 263422, 34870, 316355, 166523,
    93330, 12832, 105700, 114866, 92611, 196264, 57765, 92144, 48644, 202482, 3523, 65949, 76975,
    236300, 326521, 170749, 320528, 42402, 241221, 12574, 185630, 201649, 135165, 242714, 130506,
    290993, 138086, 203804, 232894, 87629, 25878, 240266, 156695, 94242, 101910, 177689, 192556,
    294907, 177790, 216311, 340467, 35067, 302509, 330913, 235208, 358833, 202286, 350044, 339182,
    139373, 190451, 44026, 285526, 294791, 227409, 350990, 278067, 349117, 192908, 287552, 320312,
    16462, 139692, 16468, 220454, 157088, 113188, 320197, 358164, 118565, 70269, 5573, 44355,
    263861, 349141, 333845, 346577, 216772, 16726, 118616, 227570, 244469, 331335, 94575, 332007,
    167510, 299633, 332408, 82801, 44574, 101979, 272387, 315499, 341185, 264028, 256596, 304218,
    303429, 305306, 254187, 298211, 233538, 358475, 208291]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [319449, 196864, 244845, 131246, 351893, 309943, 287800, 208382, 178844, 182367, 357768, 302711,
    248006, 197117, 309044, 268284, 239003, 6424, 95448, 326692, 273595, 54261, 30632, 174463,
    208663, 298308, 133885, 259602, 325402, 193744, 301791, 323697, 206949, 54717, 319490, 281963,
    132818, 217561, 18069, 191320, 232279, 172160, 152405, 356201, 193924, 150212, 145436, 96293,
    270976, 259904, 217918, 46340, 249950, 152961, 282006, 338875, 252053, 60984, 125114, 331689,
    352385, 130703, 309352, 311603, 250037, 349707, 134434, 332734, 306859, 73091, 163047, 230348,
    130749, 320371, 8648, 245730, 230382, 364204, 224717, 261152, 325600, 214741, 334138, 319692,
    187622, 305668, 229165, 144672, 19894, 325105, 179955, 313239, 332757, 336358, 97078, 290101,
    308335, 333717, 88095, 145316, 284752, 88099, 286432, 182720, 133207, 62082, 296137, 250609,
    103298, 107876, 327819, 358893, 337860, 318004, 354202, 241928, 326221, 33326, 316293, 20425,
    188056, 275006, 126213, 199410, 33338, 304774, 99451, 255358, 74294, 311857, 205427, 36987,
    346170, 97712, 358925, 264808, 326251, 200680, 321290, 20925, 194667, 329857, 271017, 246520,
    319130, 52393, 301927, 312589, 299180, 197200, 49335, 229703, 21448, 180824, 151742, 136549,
    305240, 225832, 142558, 305202, 265057, 200722, 266668, 266014, 332654, 342190, 355493, 47819,
    255815, 74995, 29719, 294735]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [52512, 22273, 37565, 63120, 22396, 69, 49464, 9096, 230808, 50708, 222150, 75855, 40804,
    249184, 170064, 9165, 63162, 163206, 144821, 119897, 98406, 75510, 75746, 85429, 230861,
    48236, 152985, 9244, 214796, 146641, 219459, 119812, 213, 54383, 63249, 30013, 75816, 75629,
    286, 169973, 76198, 75991, 160454, 80262, 22664, 50793, 129861, 304, 242780, 63368, 22732,
    10732, 33544, 34835, 9530, 131141, 159004, 54934, 9806, 240149, 214090, 22519, 246912, 120131,
    9644, 326492, 265238, 134933, 10481, 214871, 88421, 31097, 671, 222248, 31125, 35516, 203567,
    63624, 10122, 76458, 223547, 9655, 10552, 112243, 251650, 190047, 53960, 176324, 75550,
    127114, 52538, 1109, 86836, 63826, 11064, 29955, 28367, 120639, 32180, 134611, 10703, 86900,
    164533, 51284, 240887, 234845, 136214, 76785, 41364, 28423, 134152, 76351, 38723, 76418,
    83554, 41167, 25099, 215283, 209240, 38832, 283076, 43465, 273015, 236546, 134583, 104388,
    1405, 154145, 50929, 98526, 48398, 83743, 30148, 219704, 222223, 170296, 1243, 1451, 52980,
    64749, 257205, 31818, 235942, 31834, 155783, 165158, 236809, 272816, 78020, 83768, 197855,
    293842, 215527, 102440, 48554, 11900, 43256, 135105, 163556, 153481, 112567, 77009, 14514,
    176607, 216161, 145967, 215823, 87274, 253279, 243688, 300624, 114717, 155970, 81481, 201591,
    152095, 122714, 54639, 76767, 28719, 120594, 55981, 171008, 1498, 117886, 31594, 112100,
    49970, 112136, 103903, 185879, 309684, 3369, 13019, 235985, 12318, 132231, 201563, 38957,
    77384, 3484, 326463, 252831, 131105, 232170, 40389, 24471, 121430, 240827, 98688, 252351,
    185327, 35778, 220132, 176431, 166240, 241208, 57995, 207412, 190149, 243526, 58057, 210165,
    85457, 185671, 261916, 115220, 57336, 138170, 201336, 232875, 189160, 58827, 226600, 173548,
    24682, 159602, 148167, 105588, 3069, 196856, 191749, 48861, 88780, 122558, 177112, 175678,
    89859, 132555, 50026, 305929, 154480, 156760, 238527, 304010, 356767, 4979, 341900, 32688,
    113128, 291305, 299617, 342860, 360745, 212375, 326019, 289065, 143580, 59755, 299918, 330659,
    172036, 355550, 140577, 288030, 190790, 278231, 326132, 96305, 262065, 356388, 46326, 325418,
    158369, 179611, 245671, 258473, 364087, 8718, 260174, 306949, 62028, 239644, 296607, 229343,
    362425, 314314, 196519, 20748, 336004, 313263, 234500, 348501, 250138, 21004, 99894, 133418,
    133428, 361700, 117585]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9057]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 54795, 126978, 54810, 27502, 82077, 82040, 50742, 75918, 76275, 75569, 127003, 100702,
    104139, 281759, 75449, 50725, 48181, 129632, 31001, 242976, 82326, 86889, 240211, 165441,
    135314, 337, 243085, 51306, 55918, 223588, 82350, 78064, 242355, 210093, 105377, 3699, 114734,
    128580, 66303, 92430, 198074, 227195, 70347, 359941, 284670, 269045, 81879, 73061, 359574,
    200648, 194859]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [27518, 22300, 27467, 54795, 100625, 82040, 82077, 151910, 63318, 144010, 27502, 281759, 75918,
    100702, 104139, 50725, 48181, 242976, 184824, 214837, 109607, 63695, 137267, 240211, 78064,
    24130, 78605, 40406, 243085, 55964, 223588, 241175, 56093, 231391, 76518, 34540, 226252,
    11543, 276375, 12530, 284199, 340908, 122071, 247555, 242355, 114734, 106492, 128580, 227195,
    119794, 293321, 96385, 200648]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9057]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27, 75414, 54795, 37298, 230812, 31001, 54810, 143019, 152985, 48181, 75746, 104139, 40878,
    63419, 75918, 75449, 83079, 75569, 53970, 54934, 50766, 82210, 41034, 50742, 144395, 671,
    237866, 137147, 22928, 146641, 326492, 10481, 104287, 76458, 214090, 109607, 41316, 117868,
    98535, 249266, 242976, 203567, 76273, 222248, 34316, 197377, 53960, 99923, 191589, 75629, 337,
    104388, 89397, 91732, 112100, 1209, 55878, 146768, 104313, 22978, 1498, 76518, 23319, 55918,
    81028, 1051, 56053, 134611, 153340, 134583, 1012, 40406, 82326, 77171, 30148, 51125, 170296,
    64186, 63826, 262531, 78064, 39219, 12375, 131105, 272352, 38832, 129632, 189117, 66761,
    176607, 226433, 3699, 68701, 177112, 249132, 42882, 84357, 89859, 251808, 24151, 120594,
    127394, 89337, 28423, 261822, 154239, 137965, 220007, 287307, 209240, 143183, 236220, 80902,
    145385, 166116, 144350, 144241, 230690, 11668, 51239, 57811, 284860, 183583, 252831, 236867,
    50380, 11753, 57002, 87429, 173780, 166270, 307438, 93713, 138114, 216161, 235807, 14606,
    176928, 58839, 253289, 166424, 121811, 278728, 207519, 177400, 303636, 256928, 66303, 92430,
    240438, 170898, 67342, 222066, 99951, 134924, 1348, 223588, 155783, 89447, 297416, 243222,
    77232, 104987, 165247, 114224, 65735, 78020, 80659, 23992, 11591, 57706, 144313, 203633,
    252418, 25218, 2608, 39241, 262306, 137517, 3536, 99740, 48661, 165441, 183607, 50391, 260830,
    11357, 11389, 51278, 13105, 43343, 43355, 110074, 53440, 132111, 144754, 146017, 258870,
    29235, 106451, 161823, 12766, 122534, 113893, 325583, 165874, 356767, 119338, 212022, 227277,
    32688, 361953, 16670, 315371, 330969, 70347, 278122, 341116, 189316, 44489, 167637, 132682,
    362868, 268152, 359941, 44857, 340834, 304292, 345163, 209703, 301087, 303466, 304343, 356700,
    140471, 196439, 259656, 280604, 168100, 244959, 228525, 239185, 278229, 79335, 150177, 145658,
    271950, 248253, 223042, 349633, 96305, 236055, 18819, 273967, 351119, 81879, 259933, 200551,
    356403, 318348, 179570, 294375, 198964, 79653, 304566, 179611, 141189, 218142, 26769, 8486,
    282247, 258473, 46848, 331799, 8718, 144663, 353946, 290051, 90845, 354565, 73437, 97017,
    296016, 335940, 218352, 331108, 288508, 99459, 234500, 328572, 362118, 117314, 180582, 250138,
    205878, 133385, 354255, 74697, 126666, 348965, 353661, 21654, 310477, 362648, 113652, 338588,
    336089]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [37565, 69, 126978, 27502, 48236, 82040, 49464, 170064, 224042, 169973, 85824, 119812, 9530,
    82077, 214796, 286, 75991, 9096, 30013, 52958, 40804, 75855, 49513, 213, 76198, 31097, 10732,
    9165, 86836, 109621, 131141, 98406, 63162, 120625, 82365, 86900, 50793, 35516, 163068, 120017,
    265238, 173123, 10984, 54383, 76351, 38723, 170502, 10277, 112041, 22519, 50725, 214871,
    240883, 50929, 83743, 55981, 41364, 1243, 55687, 89570, 88938, 127379, 120340, 323353, 121273,
    232723, 43428, 122714, 126, 242780, 131071, 1383, 1405, 120533, 10554, 154145, 234837, 23855,
    171008, 52980, 170361, 31594, 257205, 342886, 1773, 103903, 243295, 92763, 38957, 257369,
    247406, 197855, 162651, 166201, 261916, 66846, 92381, 201336, 66868, 43469, 232904, 300624,
    144550, 48861, 177083, 175678, 305929, 139473, 79010, 79030, 291384, 342860, 348705, 289065,
    316913, 322434, 190790, 179441, 308097, 46326, 325418, 284494, 294491, 359574, 46961, 276206,
    262886, 180940, 133418]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [88354, 29821, 126978, 31323, 55065, 82040, 82077, 242793, 90931, 54369, 52958, 85824, 50793,
    40484, 9172, 257205, 40928, 37319, 1175, 104411, 111507, 120494, 215126, 9088, 22519, 49513,
    1122, 55981, 120340, 342886, 121273, 131706, 234845, 38723, 10984, 23707, 64749, 251528,
    92763, 136956, 232844, 201336, 133757, 126, 242772, 163068, 54534, 120533, 89320, 120625,
    56148, 23855, 80425, 247066, 131123, 89570, 82365, 170361, 88938, 82233, 147091, 173825,
    93076, 232723, 51965, 92381, 247574, 257658, 253347, 278598, 24130, 215596, 78716, 266454,
    244557, 348705, 300983, 300556, 280487, 242457, 266246, 287133, 268548, 108215, 256015,
    169770, 172679]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [54783, 37565, 242793, 27502, 82, 85824, 49464, 82040, 82077, 9096, 31097, 214796, 50793, 30013,
    9753, 109621, 89205, 173123, 10732, 9165, 286, 131141, 22519, 54383, 214871, 131071, 55981,
    249216, 82233, 257205, 120494, 50725, 40928, 41364, 120340, 164533, 215127, 342894, 93708,
    92381, 126, 120533, 1122, 23855, 91935, 10277, 88938, 82378, 121273, 251528, 220058, 3559,
    211813, 185671, 232844, 232723, 13421, 66868, 267576, 133757, 38118, 242780, 22635, 163068,
    1405, 56136, 234845, 76351, 63921, 38723, 1243, 52980, 89570, 170361, 31594, 138366, 103903,
    243295, 290412, 266307, 30106, 247406, 265363, 129594, 121467, 166240, 247555, 232822, 261916,
    210093, 43469, 232904, 177083, 87661, 305929, 342860, 295555, 327931, 316913, 322434, 343261,
    309156, 266246, 287133, 268548, 179441, 96390, 97058]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [88362, 29821, 126978, 31323, 55065, 119812, 224042, 242793, 40821, 63162, 90931, 54369, 40804,
    52958, 9165, 100835, 76198, 9096, 98406, 49513, 102514, 37319, 338649, 31796, 120494, 215126,
    40928, 28027, 181283, 1175, 120340, 31574, 163068, 56136, 82350, 10984, 82365, 23707, 127379,
    155232, 92763, 25184, 24007, 136956, 43465, 24258, 100801, 1383, 89312, 120625, 56148, 38723,
    117886, 76241, 23922, 83554, 185858, 103903, 81148, 12093, 147091, 134956, 261916, 232844,
    43428, 201336, 267576, 247574, 171436, 78544, 106492, 48861, 67198, 192043, 50026, 79010,
    273240, 266454, 348705, 59755, 289569, 130649, 262886, 74911, 256015, 169770]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27, 54795, 22273, 82040, 37565, 9096, 27502, 69, 82, 49464, 31001, 151910, 100702, 50725,
    48236, 82077, 152985, 214796, 170064, 9244, 50793, 75991, 104139, 63162, 75746, 22519, 33527,
    75918, 54383, 75569, 48181, 76198, 160454, 9165, 286, 242681, 214918, 184824, 265238, 281759,
    9565, 29955, 22928, 213, 30013, 120017, 75629, 242976, 22635, 31097, 163068, 131071, 109607,
    10732, 159004, 76351, 76458, 222248, 240211, 249266, 242780, 112243, 41364, 38723, 241175,
    118903, 86889, 10703, 143097, 33544, 214871, 120533, 10552, 134933, 86836, 1498, 55880, 10277,
    91732, 144130, 1405, 55918, 1122, 170296, 249216, 134611, 64749, 10903, 76518, 129632, 92381,
    3699, 68701, 128580, 177112, 201591, 89859, 122714, 275375, 75816, 40406, 225844, 50929,
    234845, 83743, 23855, 171008, 1451, 76418, 91935, 31594, 262531, 56093, 257205, 31818, 184652,
    112041, 77957, 206218, 243295, 78064, 121273, 201563, 121358, 185908, 39219, 247406, 265363,
    131105, 127655, 185671, 247555, 232723, 200266, 13421, 43469, 105377, 232904, 53454, 238145,
    273015, 48861, 24130, 155970, 256928, 325583, 99951, 134583, 243085, 28719, 1383, 28423, 1243,
    223588, 52980, 170361, 112102, 164533, 215127, 64804, 155783, 221524, 1773, 137965, 138366,
    272816, 103903, 243142, 78020, 64936, 215647, 164943, 230690, 262295, 257369, 51239, 276375,
    99740, 297381, 173780, 183607, 38832, 176431, 166240, 13105, 114384, 137570, 58691, 197470,
    223644, 261916, 192351, 14550, 15400, 226600, 68529, 301668, 253279, 118334, 112848, 29235,
    114734, 88780, 177083, 92430, 175678, 305929, 227195, 119338, 119794, 32688, 291305, 299617,
    16517, 331846, 79030, 227732, 238692, 225258, 359941, 357236, 140151, 236931, 209703, 34661,
    299918, 330659, 172036, 356700, 316913, 140577, 278229, 84827, 179441, 236055, 356396, 269045,
    81879, 308097, 337297, 339486, 304566, 179611, 250404, 141189, 260069, 258473, 316616, 206894,
    331799, 280926, 189676, 290051, 46961, 331713, 335940, 276206, 97628, 99459, 282908, 234500,
    188295, 99894, 133353, 108835, 180940, 126666, 341433, 255675, 307222]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [52512, 22396, 63120, 222150, 230808, 119897, 85429, 40894, 131141, 75855, 671, 120097, 9530,
    129861, 63249, 163206, 146641, 75761, 22604, 203567, 10122, 326492, 10481, 53960, 119812,
    22732, 137247, 236546, 51284, 120639, 23053, 63826, 190047, 86900, 1109, 240883, 154145,
    117886, 83554, 240247, 137946, 190086, 102418, 215283, 209240, 197855, 215527, 93708, 115220,
    110060, 312681, 24682, 300624, 66226, 152095, 323400, 304010, 78980, 249674, 289065, 288030,
    262065, 96385, 311250, 218799, 200648, 250138, 133418, 281361]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [54783, 63134, 9121, 40894, 242793, 85824, 1209, 203567, 23053, 230812, 41316, 120494, 120357,
    266307, 93708, 253092, 249132, 38118, 323400, 146655, 82326, 56053, 82378, 164649, 165291,
    25218, 290412, 284860, 65502, 307438, 93713, 143239, 152095, 251808, 315239, 16670, 167637,
    44857, 295555, 79335, 349633, 18819, 282465, 96496, 353946, 141497, 158689, 288508, 321237,
    281361]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54783, 63134, 75458, 9121, 40894, 242793, 85824, 63368, 1209, 129861, 163206, 101091, 232844,
    230812, 137247, 23053, 41316, 120357, 170135, 133757, 253092, 249132, 38118, 323400, 146655,
    51284, 240883, 56053, 82378, 86900, 165291, 67631, 25218, 290412, 232429, 183587, 215527,
    65502, 348189, 93708, 93713, 312681, 143239, 152095, 315239, 340834, 289065, 295555, 96385,
    201428, 96496, 312940, 218799]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [52512, 63134, 54810, 119897, 230808, 224042, 671, 131141, 75855, 85824, 304, 9530, 119812,
    63249, 146641, 1209, 10481, 203567, 120639, 190047, 326492, 53960, 236546, 51284, 82326,
    240883, 134152, 63826, 86900, 252351, 93708, 163206, 337, 1109, 154145, 56061, 117886, 323353,
    146768, 77232, 209240, 247321, 266719, 284860, 197855, 252831, 165441, 66846, 115220, 110060,
    87274, 24682, 300624, 152095, 44857, 340834, 289065, 332676, 304343, 288026, 79335, 46326,
    325418, 312940, 250138, 21004, 133418]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [9057]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9057]
private theorem eq18 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [82040, 22273, 230812, 75414, 22290, 37565, 214796, 82077, 75534, 50725, 75493, 22519, 75569,
    50906, 29955, 54934, 82149, 48181, 34197, 222128, 31046, 50793, 242793, 49485, 75761, 169987,
    137147, 242780, 22635, 99559, 27960, 232515, 85824, 75637, 27756, 203547, 9498, 55156, 256236,
    120017, 89250, 55109, 131654, 40962, 9872, 9753, 131071, 200165, 109607, 230825, 184822, 9655,
    136610, 297365, 160466, 103818, 83187, 127308, 134071, 153260, 33662, 203206, 119714, 9815,
    63479, 22928, 175463, 35828, 30188, 160506, 1498, 1122, 91900, 222224, 23855, 170296, 1209,
    23379, 27737, 159014, 127417, 82233, 56181, 234845, 88938, 265805, 112235, 89320, 56136,
    120568, 249216, 219622, 257205, 41268, 49881, 129496, 131073, 64749, 91732, 64353, 80387,
    243085, 120735, 81028, 112068, 76458, 38191, 89088, 232571, 64673, 214090, 22982, 120247,
    99951, 1004, 40406, 56105, 76418, 241043, 188655, 64388, 308622, 137298, 257548, 10481,
    279042, 258529, 76518, 342886, 64003, 10277, 230645, 64271, 83484, 290781, 50996, 345741,
    197377, 146768, 89909, 41316, 241175, 11064, 64077, 1348, 104338, 134935, 236088, 261278,
    137501, 131521, 220065, 12375, 11481, 85591, 336155, 271285, 152744, 137410, 251528, 23768,
    144152, 232967, 57692, 260860, 203633, 67631, 290412, 56849, 302556, 262295, 243431, 316194,
    48404, 39219, 48530, 56876, 28520, 25289, 128113, 56883, 137517, 153268, 159412, 40444,
    260752, 147190, 131105, 53364, 3559, 137765, 215344, 226392, 307438, 127653, 35987, 243242,
    11164, 171035, 137653, 137965, 104987, 165247, 3315, 65243, 279805, 243295, 215969, 128019,
    53328, 102624, 92144, 51239, 262162, 258895, 120861, 3531, 137525, 120713, 57027, 99740,
    336657, 247432, 252836, 57894, 302071, 131979, 101207, 315195, 99653, 210035, 130035, 129632,
    220150, 247555, 232723, 143229, 43407, 122240, 93136, 13521, 201381, 225029, 225126, 159524,
    220194, 165632, 166381, 216053, 138667, 154360, 24878, 225172, 85991, 284581, 43046, 153634,
    201738, 83642, 155783, 64840, 156550, 226234, 48502, 101143, 154249, 165283, 163445, 224422,
    185295, 224433, 196766, 24513, 121526, 14272, 101262, 101643, 13261, 147385, 14341, 290903,
    93713, 185698, 147594, 272924, 58232, 31777, 35809, 92381, 138170, 216161, 43469, 133757,
    3699, 110147, 232904, 224890, 52006, 110164, 88750, 195375, 138229, 52028, 88758, 90279,
    49718, 215565, 112802, 4657, 68757, 66157, 13800, 253092, 68268, 38118, 275375, 66352, 211092,
    52143, 112960, 213767, 122827, 325511, 294743, 162561, 3166, 190179, 34431, 57558, 302613,
    25954, 52159, 243748, 89447, 236814, 161103, 297381, 336786, 11872, 12566, 237306, 122061,
    201649, 122069, 122090, 293625, 302606, 58141, 25620, 242343, 153617, 222416, 77545, 58163,
    159485, 300617, 200266, 92354, 357035, 128368, 58347, 2848, 13476, 211334, 90235, 3800, 85650,
    253394, 216004, 54143, 132431, 58924, 42547, 267634, 249517, 309534, 14780, 301668, 191977,
    118319, 257637, 112848, 200392, 105569, 166424, 4140, 148185, 67115, 53235, 122534, 209213,
    256928, 215596, 249132, 122664, 211622, 123232, 221636, 177458, 15526, 14036, 127928, 122834,
    77854, 14144, 112511, 215964, 181640, 171099, 13126, 15170, 102462, 222361, 135178, 130498,
    78285, 115100, 77527, 163336, 345596, 243873, 324451, 225783, 106343, 253279, 253289, 303782,
    302628, 14857, 127919, 161823, 13756, 24130, 145045, 315161, 132573, 90367, 198090, 57544,
    94118, 121912, 192400, 159757, 327575, 260950, 162580, 177691, 139141, 69248, 177776]
private theorem eq19c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [207695, 279883, 313828, 113103, 94496, 351598, 107146, 339182, 32686, 341714, 358622, 315239,
    353707, 69712, 244250, 69735, 210294, 221877, 204171, 171783, 5227, 362034, 259154, 355675,
    359079, 198554, 178190, 178207, 346579, 216772, 330486, 212259, 193009, 331001, 331331,
    341116, 36581, 189316, 113957, 227745, 334631, 198694, 293712, 216836, 350119, 238692, 225258,
    238706, 291406, 336225, 354134, 167637, 44531, 52663, 82805, 182230, 327182, 351652, 227899,
    116938, 107682, 32806, 354150, 149468, 280261, 53625, 94841, 186710, 331315, 70726, 70779,
    186726, 178668, 186744, 82856, 130585, 353884, 352875, 316899, 289338, 291569, 247908, 157385,
    137025, 290509, 95196, 213891, 266475, 268165, 143513, 196864, 268198, 303296, 295555, 308730,
    178816, 347253, 6327, 95333, 146167, 6350, 143565, 208407, 357768, 329464, 95421, 312301,
    45213, 6450, 145412, 363391, 149734, 309263, 328035, 276761, 45336, 144614, 220677, 259455,
    350420, 316467, 123894, 211245, 289569, 322372, 275448, 140401, 320126, 135539, 298308,
    343203, 330659, 356700, 276961, 54717, 140577, 284275, 191320, 244959, 150055, 228525, 239154,
    195796, 157885, 191444, 239241, 328903, 361332, 245058, 268548, 72361, 39855, 310034, 349565,
    140789, 60112, 283556, 344130, 314103, 217756, 228686, 251392, 7796, 273868, 259832, 18386,
    323514, 124535, 337206, 306724, 289845, 286027, 352424, 152522, 228782, 150425, 335307,
    268897, 163257, 228784, 214395, 283687, 141044, 153520, 297053, 349633, 314191, 96293, 270976,
    96342, 81879, 158342, 217918, 304487, 361484, 357191, 241427, 256744, 351767, 252053, 324724,
    359160, 346349, 345707, 315038, 309352, 304566, 46384, 245671, 141189, 8160, 288213, 361532,
    306797, 61213, 217984, 154973, 30726, 314787, 286208, 335818, 235896, 241456, 279344, 202343,
    324745, 8421, 335840, 154999, 168826, 332726, 298829, 73101, 218142, 26769, 258473, 125419,
    53715, 213084, 229033, 8595, 168912, 315863, 362657, 316607, 340073, 308301, 39967, 96953,
    290369, 162379, 290051, 269274, 125691, 125757, 296016, 97058, 47174, 335940, 97121, 206601,
    61643, 218517, 136417, 33223, 310324, 218560, 332521, 29642, 97375, 358866, 314293, 20235,
    205246, 36902, 74192, 97618, 255358, 359191, 143891, 282908, 260440, 234500, 142149, 108215,
    362118, 296788, 197190, 326243, 205468, 102318, 329865, 271019, 126256, 53841, 21119, 328525,
    287071, 281300, 62647, 301461, 47522, 278350, 354229, 214671, 239937, 74513, 229643, 336019,
    50540, 194784, 97856, 267296, 205512, 205524, 264871, 151457, 199687, 235908, 180720, 21334,
    197200, 354255, 142431, 142435, 264971, 361105, 313184, 316059, 307222, 74995, 188395, 111813,
    327117, 142811, 240089, 109243, 256015, 109256, 21903, 338588, 98153, 98170, 322866, 335171,
    175304, 361078, 281639, 293094, 221338, 142943, 348512, 98302, 270915, 103750, 358971, 328537,
    256216]
private theorem eq19c450 : m19c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [221770, 54783, 54795, 50679, 9096, 9121, 82, 75458, 49464, 9141, 152985, 100702, 27502, 151910,
    52732, 27905, 40894, 286, 22806, 430, 214837, 83166, 33544, 75746, 27945, 89205, 83528, 88421,
    63162, 63386, 104139, 75629, 213, 75918, 164402, 111830, 252291, 56053, 111633, 188610, 30971,
    31097, 9847, 134879, 63318, 242681, 50873, 27828, 75940, 231725, 28423, 164570, 31511, 242976,
    137233, 134048, 25074, 120533, 237105, 23899, 184652, 120494, 9389, 32165, 921, 41224, 55415,
    55537, 307411, 104373, 52571, 100890, 211763, 10320, 130390, 34835, 48363, 80311, 80403,
    23053, 134611, 170135, 55404, 1405, 225844, 112243, 50929, 55918, 76235, 1629, 54010, 91725,
    159189, 121273, 52588, 232844, 15400, 54635, 63919, 55981, 1243, 136900, 170361, 23907, 87110,
    164533, 309684, 188781, 121388, 265363, 78167, 4389, 93708, 250822, 159489, 31981, 13421,
    297735, 106274, 221855, 42574, 177112, 325583, 323400, 164763, 134583, 51012, 223588, 109636,
    53039, 31594, 64804, 77957, 272816, 78020, 28881, 88889, 201563, 11199, 65949, 56947, 236300,
    57021, 226732, 197711, 171272, 316992, 128138, 195358, 114326, 188996, 189012, 226812, 93008,
    36270, 112668, 13394, 201672, 87087, 118302, 295098, 43846, 165568, 215824, 132459, 67979,
    166340, 58952, 36394, 4643, 84357, 305929, 80797, 30167, 136921, 56093, 82378, 112102, 28066,
    81072, 64798, 232655, 88957, 77232, 137645, 34540, 138366, 92611, 101459, 93578, 176765,
    64936, 101017, 215647, 303624, 78064, 66541, 121358, 90048, 185908, 231447, 83692, 102920,
    183607, 191681, 65502, 38832, 348189, 42406, 185630, 90148, 58057, 247505, 257859, 13299,
    13318, 185667, 250845, 14550, 3658, 136741, 235133, 203804, 92395, 143239, 93172, 154178,
    253197, 203165, 25641, 234958, 68573, 58849, 323611, 338090, 317282, 101910, 335539, 238527,
    227195, 181964, 209406, 330913, 222790, 307701, 331965, 330508, 315514, 320008, 211191,
    128743, 6182, 274611, 140151, 362144, 233652, 233675, 143631, 262031, 316913, 343261, 168100,
    344581, 278229, 150100, 266244, 124588, 276165, 283679, 330025, 179441, 236055, 337297,
    335029, 201428, 73017, 179611, 354110, 356818, 228942, 143756, 319692, 175527, 19894, 125731,
    179955, 331713, 286426, 293474, 47157, 62371, 296204, 304774, 264808, 200680, 99894, 169444,
    21158, 47506, 74576, 263060, 342793, 281361, 188441]
private theorem eq20 : m19 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 34148, 219394, 102194, 63134, 9244, 22708, 170064, 100612, 48236, 52920, 63368, 248676,
    30013, 75816, 152869, 163382, 163068, 267327, 99599, 23662, 101091, 113792, 9165, 38374,
    75725, 76351, 854, 185171, 64921, 89760, 262139, 122714, 235923, 10552, 114171, 91935, 55880,
    63798, 28447, 1773, 147211, 103903, 98544, 241546, 143176, 14199, 145916, 224869, 35748,
    232429, 176431, 36014, 232822, 261916, 260769, 312681, 13497, 58489, 215866, 265393, 14753,
    220213, 359941, 224577, 96440, 302973, 339486, 361593, 311603, 189676, 187622, 33338, 218799,
    169668]
private theorem eq21 : m20 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 34148, 102194, 119951, 54841, 246931, 131582, 63368, 54877, 40928, 248676, 85880, 31432,
    129432, 169966, 91494, 267327, 83414, 163382, 28393, 28447, 250425, 10768, 131606, 23319,
    10533, 190277, 285200, 146655, 158960, 89533, 1051, 63798, 10090, 854, 170278, 36012, 207445,
    58220, 93076, 266825, 34293, 262531, 145528, 104411, 111505, 185171, 80586, 147211, 241546,
    12235, 220052, 35756, 284860, 11753, 4444, 83719, 122337, 58423, 267601, 265393, 84287,
    241351, 112780, 258842, 67342, 195687, 90760, 300957, 344884, 323657, 282465, 234139, 364078]
private theorem eq22 : m20 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [90916, 63134, 102194, 134114, 9244, 55001, 52943, 83209, 40928, 246912, 119951, 85881, 63368,
    75816, 54877, 163382, 146813, 9165, 248676, 169966, 131582, 30013, 31127, 152871, 129432,
    10380, 9780, 99599, 63798, 10090, 10768, 262139, 146005, 285200, 76351, 114171, 103410, 55303,
    10533, 225757, 265393, 67342, 63355, 160493, 10552, 10125, 28447, 145528, 41404, 185171,
    80586, 164902, 103903, 77292, 241546, 143176, 147235, 224869, 262156, 232429, 286862, 11350,
    36012, 243526, 207445, 4440, 313040, 83719, 161704, 165585, 267601, 87550, 223697, 258842,
    14753, 220215, 344005, 148513, 15829, 287456, 339210, 195687, 350145, 312279, 300957, 224577,
    323657, 327437, 364078, 118791, 169656, 169668]
private theorem eq23 : m20 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 34148, 219394, 170064, 22708, 100612, 40928, 152871, 248676, 30013, 75816, 83414, 190277,
    267327, 99599, 23662, 1051, 250425, 9165, 235923, 75721, 76351, 76142, 854, 89760, 262139,
    36012, 166523, 67342, 146655, 38374, 163068, 1383, 38723, 91935, 262531, 147211, 103903,
    77292, 64921, 98544, 14199, 145916, 220052, 262156, 284860, 166183, 11753, 87513, 58489,
    14753, 16670, 195687, 208291, 359941, 44857, 90760, 265571, 337599, 329170, 232279, 308097,
    282465, 234139, 8091, 311603, 189676, 187622, 241136, 33338, 218809]
private theorem eq24 : m20 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [37172, 54783, 30934, 257010, 235619, 9121, 27503, 54877, 9172, 169966, 222120, 119995, 286,
    114053, 103769, 91494, 119951, 224833, 37844, 48267, 30034, 246931, 146655, 63400, 40928, 247,
    230861, 31574, 130020, 111544, 33596, 358, 55098, 22555, 242681, 183166, 131578, 151910,
    31097, 9780, 158960, 117801, 9692, 82118, 129432, 22674, 146716, 9963, 40894, 55001, 131706,
    41375, 130388, 10380, 75725, 921, 10289, 104315, 10533, 50952, 250425, 206004, 181331, 303379,
    231725, 127591, 146813, 206026, 35336, 23434, 170278, 23319, 10512, 89533, 51163, 86835,
    11001, 131606, 252612, 164532, 75910, 63355, 63783, 1433, 34293, 109636, 104540, 76656,
    175409, 1405, 164668, 54037, 114350, 111583, 117868, 56053, 1629, 145528, 111505, 220052,
    57843, 137817, 225844, 127563, 56204, 135066, 1051, 183524, 1175, 1260, 117884, 164648,
    261441, 64344, 81072, 271278, 221545, 83507, 198155, 35756, 23786, 50354, 2088, 219807,
    286862, 262325, 348189, 293959, 309697, 119167, 13411, 250845, 278713, 106288, 309715, 188741,
    285200, 57643, 23817, 23830, 23043, 35604, 76235, 80417, 80797, 177186, 213730, 219720, 77232,
    64879, 41507, 287263, 117917, 224869, 236588, 185908, 262156, 28995, 284860, 56388, 293842,
    201645, 206608, 297686, 102980, 2776, 242131, 31987, 58301, 118225, 39026, 14550, 201672,
    267576, 87513, 93172, 266825, 52614, 166340, 265393, 93949, 243812, 177103, 24764, 251808,
    13983, 81586, 25035, 51014, 30167, 136921, 104411, 196249, 147211, 112340, 65255, 164943,
    201563, 11694, 102920, 171272, 206353, 132332, 284179, 318895, 336476, 267541, 105140, 90148,
    159425, 130064, 293874, 93026, 156156, 192273, 4417, 159489, 4444, 128344, 226917, 98741,
    58392, 295099, 165569, 112721, 166842, 132458, 306213, 177555, 41820, 110205, 206462, 121726,
    112780, 258842, 123084, 14884, 67342, 287373, 81552, 43887, 202720, 77781, 90391, 29355,
    173635, 210142, 113023, 115624, 340027, 67543, 148325, 360127, 339107, 227195, 4871, 4935,
    15829, 361557, 323446, 15902, 321467, 171755, 285574, 195687, 330498, 172956, 327437, 152442,
    304983, 353497, 276165, 346990, 36823, 269136, 282041, 73017, 199002, 228942, 61421, 280824,
    96766, 162631, 37497, 277318, 8405, 306800, 319694, 332438, 275598, 46992, 205145, 47026,
    351262, 286349, 141610, 331766, 8839, 174981, 8890, 315930, 337365, 326894, 62371, 103872,
    62392, 296204, 97676, 213356, 310693, 359765, 200680, 20887, 308437, 337779, 239903, 229586,
    261217, 133292, 47581, 74576, 74601, 361841, 343615, 347894, 263060, 175145, 172575, 246634,
    109181, 99501, 327128, 75171, 27364, 113669, 181258, 182955, 342023, 142979]
private theorem eq25 : m19 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [9057]
private theorem eq26 : m25 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9057]
private theorem eq27 : m25 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [75376, 35277, 54795, 49464, 251510, 119824, 85322, 55065, 90900, 63856, 246912, 22772, 31084,
    52538, 137233, 111855, 137217, 164225, 75599, 91445, 28102, 113784, 34771, 9930, 100944,
    100687, 55792, 206086, 305259, 131147, 86879, 88921, 82378, 10320, 170334, 35742, 121388,
    197826, 121238, 92395, 75629, 63318, 120533, 236697, 196359, 900, 10966, 251585, 3281, 188879,
    164891, 87379, 309684, 90048, 28944, 28238, 103867, 232025, 43237, 144985, 93047, 43367,
    232861, 101270, 122953, 303749, 226613, 170842, 106602, 84356, 272491, 58612, 291126, 355695,
    178368, 248170, 334513, 73633, 169346, 323524, 349208, 37011, 234562, 270869, 326997, 199513,
    235461, 275052]
private theorem eq28 : m25 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [9057]
private theorem eq29 : m25 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [54783, 54795, 90916, 257010, 40275, 102194, 235619, 75458, 9121, 49464, 27502, 54877, 63162,
    54841, 144237, 114053, 246912, 222120, 100702, 119995, 9189, 27905, 169966, 119951, 251510,
    151910, 214837, 83528, 103769, 286, 35496, 28102, 30971, 22555, 430, 75629, 40928, 170267,
    241990, 232532, 131582, 242922, 309313, 164402, 104139, 134048, 188610, 100670, 130020, 9780,
    111855, 82118, 129432, 134879, 33544, 63649, 113784, 111544, 100766, 63355, 52538, 242681,
    86273, 137233, 213, 9389, 31097, 75940, 921, 163382, 63318, 55001, 41375, 75725, 55026,
    100944, 63967, 900, 10320, 10289, 146813, 130388, 10533, 52943, 89205, 28393, 50952, 23899,
    1629, 196359, 64562, 99664, 225844, 55918, 23053, 63798, 184652, 131606, 80586, 170278, 23319,
    10405, 75918, 1405, 114350, 109636, 185171, 120167, 35391, 10966, 10501, 55415, 127346,
    120533, 28061, 260730, 135066, 249233, 183524, 41404, 11102, 111505, 35742, 221545, 349949,
    309684, 220052, 11653, 133988, 57843, 262325, 13421, 146005, 278713, 42574, 309715, 285200,
    54635, 80555, 10125, 63919, 80797, 34293, 82378, 112100, 10090, 267336, 175409, 232655, 88957,
    64804, 77957, 77232, 33901, 78020, 306098, 82447, 121358, 90048, 231447, 198155, 197826,
    28238, 232421, 215509, 226732, 316992, 128138, 232025, 127506, 348189, 166240, 42406, 80959,
    58713, 188996, 240845, 93008, 293874, 176554, 119167, 250822, 232861, 101270, 155333, 223697,
    132459, 173841, 36394, 265393, 211866, 106288, 84287, 177599, 112780, 243812, 123084, 24764,
    251808, 237688, 173306, 15085, 134591, 23830, 64023, 223588, 30167, 136921, 145528, 81072,
    177186, 89982, 92611, 93578, 164902, 147444, 41550, 80894, 64921, 64938, 101017, 231188,
    308650, 77341, 88898, 224869, 236588, 83507, 257369, 185908, 35756, 121388, 23786, 57811,
    286862, 114326, 86411, 119151, 189012, 200366, 226812, 159425, 114445, 247505, 58145, 192273,
    290594, 207445, 4440, 31981, 58220, 223671, 134265, 201672, 43418, 128344, 313040, 122337,
    253197, 54117, 25641, 234958, 68580, 267601, 87550, 203430, 148038, 177555, 110205, 67979,
    206462, 221855, 121726, 258842, 123064, 123147, 85704, 106602, 67342, 89166, 200982, 81552,
    35040, 43887, 162551, 90391, 81586, 185804, 29355, 15093, 112983, 161333, 173635, 49757,
    58612, 118152, 67543, 14184, 347976, 300365, 207714, 227195, 15829, 216370, 207832, 321467,
    171755, 285574, 349912, 356996, 209464, 307701, 195687, 364208, 330508, 315514, 320008,
    189443, 128743, 195837, 158080, 168326, 291948, 124588, 327437, 124594, 96044, 202929, 330681,
    334513, 335746, 141014, 278249, 143752, 96766, 37497, 189678, 325129, 241890, 357106, 331713,
    205205, 331766, 285003, 158783, 8894, 331290, 234327, 326894, 262115, 62371, 296204, 364078,
    74223, 200680, 20887, 199513, 199524, 21158, 47581, 74576, 263060, 175145, 246634, 281361,
    255815, 189915, 188441, 317375, 275052, 343707]
private theorem eq30 : m19 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [221770, 9096, 50679, 134114, 83209, 82, 75816, 9141, 127284, 63368, 52571, 83166, 85881,
    111830, 242976, 50873, 27828, 28423, 120494, 1243, 56053, 164570, 10768, 31511, 129882, 34835,
    872, 15400, 152985, 75746, 31084, 105086, 50929, 237105, 1825, 162684, 78167, 197711, 143325,
    166340, 4643, 88421, 48363, 1637, 164668, 55981, 27856, 103410, 246992, 55537, 64798, 226252,
    138366, 225757, 146582, 241253, 91977, 261725, 236300, 171272, 98695, 3658, 136741, 235133,
    83719, 203165, 132047, 106274, 210210, 220215, 165805, 325583, 101910, 181964, 287456, 306288,
    253664, 346845, 331965, 298116, 228746, 319692, 303565, 179955, 239904, 118791]
private theorem eq31 : m30 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [75376, 30934, 90900, 137217, 91445, 90931, 30034, 358, 85322, 63856, 120494, 104315, 83099,
    246931, 10768, 1825, 22674, 31084, 158960, 1637, 57643, 164668, 1051, 55792, 38745, 261441,
    181331, 206026, 213730, 219720, 53264, 56254, 38966, 98695, 177103, 210142, 247, 129882,
    31574, 131706, 105086, 56120, 56204, 89533, 76656, 248695, 251585, 275798, 56740, 147235,
    241253, 50354, 28995, 121996, 184930, 267483, 155105, 118225, 267576, 92395, 272491, 25035,
    4339, 291126, 312039, 355695, 45130, 7453, 152442, 284454, 319694, 303565, 351262, 237534,
    169346, 326997, 235461, 181258]
private theorem eq32 : m30 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [75376, 50679, 27473, 91445, 63368, 82, 246931, 22612, 242976, 75816, 131706, 1243, 10768,
    75606, 83099, 34835, 31084, 276149, 252667, 872, 129882, 31574, 75746, 1637, 164668, 89533,
    50929, 38745, 206026, 213730, 53264, 1825, 56254, 98695, 143325, 177103, 105086, 56120, 55817,
    170361, 261441, 184599, 35338, 251585, 219720, 226252, 65291, 15165, 225757, 275798, 146582,
    56740, 147235, 261725, 28995, 78167, 183607, 11907, 184930, 118214, 118225, 165805, 248748,
    25035, 312039, 355695, 152442, 284454, 303565, 179955, 284133, 237534, 327492, 235461]
private theorem eq33 : m30 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [221770, 9096, 50679, 75606, 91494, 246931, 127284, 63368, 183166, 52571, 242976, 50873, 111830,
    28423, 120494, 9692, 25074, 56053, 10768, 22674, 152985, 131706, 158960, 250425, 181331,
    164570, 15400, 83099, 31084, 89533, 1051, 55537, 10634, 213730, 78167, 121996, 4643, 113893,
    31574, 146655, 88421, 48363, 164668, 32165, 170361, 219720, 196249, 147211, 226252, 272816,
    225757, 28995, 284860, 236300, 171272, 98695, 11907, 3658, 235133, 267576, 203804, 92395,
    266825, 152156, 215824, 221832, 166340, 177103, 123114, 312039, 16096, 344099, 152442, 172235,
    319692, 303565, 351262, 261217]
private theorem eq34 : m30 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [221770, 27, 34148, 75438, 54795, 9121, 49464, 152985, 9172, 9189, 40878, 27905, 246931, 91494,
    104139, 52732, 27945, 90931, 104122, 31001, 22708, 33544, 75721, 146655, 248676, 111633,
    242681, 83414, 85335, 75918, 75670, 188610, 129432, 63697, 111830, 242976, 50873, 9389,
    312640, 63921, 231725, 55415, 32165, 854, 85880, 28423, 56053, 41224, 34293, 63815, 184652,
    120494, 182994, 104292, 28393, 51012, 134611, 250425, 52571, 34316, 249266, 197269, 120533,
    211773, 222248, 243112, 131606, 23434, 40928, 25074, 23662, 103999, 1629, 104411, 155311,
    83394, 40422, 134924, 30148, 1433, 50952, 64023, 80417, 54010, 232844, 14928, 185399, 1012,
    89533, 127394, 55918, 135066, 23830, 1051, 75827, 117868, 117884, 52973, 112100, 111505,
    224058, 159189, 121273, 236220, 83789, 284860, 11753, 38832, 36012, 159489, 31981, 93076,
    190277, 4564, 87513, 58839, 113893, 325583, 67342, 285200, 24151, 80311, 76235, 109636,
    262531, 271278, 196249, 147211, 155832, 41507, 92611, 138372, 272816, 67603, 309684, 92678,
    65255, 232983, 35943, 201563, 220052, 83507, 262156, 121388, 102922, 11217, 29049, 183607,
    42308, 206608, 172753, 256309, 66837, 58220, 295156, 250845, 201672, 3658, 112473, 267576,
    92395, 58392, 266825, 33764, 128428, 209140, 166340, 297735, 42574, 25709, 230097, 134292,
    29235, 253347, 177112, 84357, 54635, 134591, 86325, 82326, 77171, 120594, 160938, 183524,
    223588, 23907, 252582, 56093, 219720, 77232, 64879, 147029, 64921, 242262, 78064, 288952,
    243297, 266340, 66541, 251144, 77341, 235518, 90048, 243322, 188930, 197826, 202482, 57811,
    65949, 155767, 173780, 11276, 42402, 297686, 189117, 135189, 32342, 31987, 235133, 105425,
    216176, 58411, 295098, 58423, 267601, 256349, 192188, 135270, 25684, 177599, 112780, 4643,
    68684, 68745, 13621, 171477, 4705, 132111, 138277, 153291, 122489, 114774, 35411, 263422,
    266143, 317282, 251808, 114866, 186386, 358833, 69516, 296961, 285574, 116164, 356996, 307701,
    204297, 307795, 195687, 44489, 294141, 244557, 44574, 266177, 44857, 186937, 351893, 90760,
    264179, 103204, 302711, 6576, 233675, 45799, 353777, 329170, 232279, 266246, 287133, 88047,
    236055, 18819, 351119, 231538, 282465, 324697, 201307, 335029, 282006, 318348, 60951, 245569,
    79653, 8486, 282247, 292273, 331799, 256774, 354545, 358248, 319692, 354565, 47026, 19814,
    325129, 97078, 308335, 293474, 88095, 218809, 288528, 99451, 62477, 113416, 118726, 358925,
    117314, 261365, 33412, 239926, 272194, 151391, 239979, 260525, 321702, 27182, 199724, 250256,
    151742, 266674, 355493, 310450, 255815, 310477, 169770]
private theorem eq35 : m19 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [75383, 54783, 50679, 9096, 82, 75458, 27502, 151910, 75746, 9141, 83166, 75449, 35540, 31511,
    286, 31097, 75940, 83528, 75629, 170268, 27828, 89205, 104373, 104313, 921, 52588, 99591,
    55981, 23053, 76142, 23319, 127346, 112243, 1166, 91935, 91725, 211813, 93708, 112668, 13421,
    163068, 48363, 80403, 1405, 63919, 136900, 170361, 82378, 64804, 173328, 89760, 98682, 78158,
    188781, 56947, 166183, 65502, 272352, 49949, 348189, 166240, 232822, 250822, 14550, 15400,
    93172, 305929, 86479, 356767, 330913, 94575, 330498, 208291, 140151, 337599, 168119, 272567,
    309156, 179441, 337297, 179611, 19894, 145316, 33338, 296204, 264808, 200680, 323281, 169656]
private theorem eq36 : m35 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9057]
private theorem eq37 : m35 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54783, 50679, 257010, 102194, 75458, 27502, 151910, 9141, 130020, 430, 169966, 119951, 113784,
    54841, 131706, 35540, 63355, 31432, 75940, 83099, 31097, 206004, 54877, 40894, 89205, 158960,
    134879, 104373, 30971, 76353, 921, 104315, 10533, 23053, 196359, 900, 11001, 13421, 28061,
    55981, 35604, 100944, 111583, 170361, 23319, 64804, 306098, 256924, 88889, 112219, 4389,
    303749, 14550, 215824, 106288, 164763, 48363, 80403, 1405, 80797, 136900, 82378, 10090,
    213730, 77957, 34540, 221545, 30226, 144938, 185258, 224869, 185908, 56947, 226732, 114326,
    262325, 348189, 166240, 192273, 112668, 93172, 25641, 68580, 203430, 223697, 278713, 41820,
    110205, 173841, 36394, 123147, 87661, 361557, 171755, 44225, 330498, 211191, 140151, 309945,
    157553, 289560, 262031, 179441, 337297, 73017, 199002, 189678, 275598, 19894, 286349, 62371,
    296204, 188227, 264808, 200680, 142219, 239903, 261217, 47581, 263060, 175145, 281361]
private theorem eq38 : m35 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9057]
private theorem eq39 : m35 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [88354, 75383, 230812, 37298, 54810, 75493, 158848, 54369, 90931, 40821, 27538, 49513, 31574,
    146641, 49487, 169985, 50742, 83528, 22773, 113772, 31003, 50766, 242793, 82149, 51077, 48318,
    55026, 222128, 203547, 37319, 27756, 55001, 80334, 35516, 9397, 34749, 337, 242976, 158981,
    321808, 214417, 671, 242926, 99591, 109607, 100835, 100767, 9815, 281755, 9651, 111863,
    120069, 242886, 9644, 127229, 730, 76476, 10562, 23319, 104313, 215126, 76273, 197269, 89397,
    844, 901, 921, 163439, 99933, 40484, 170502, 10984, 236073, 86889, 214030, 163299, 211743,
    56148, 82365, 23707, 76241, 11022, 27737, 82350, 136900, 64245, 234887, 127368, 226126,
    120625, 51319, 55878, 297609, 222264, 184599, 1175, 63999, 103444, 25084, 1209, 241187,
    131123, 32181, 1012, 24258, 56136, 81029, 54534, 10176, 114345, 203226, 251610, 51012, 223588,
    155258, 80311, 55828, 156090, 80889, 134208, 53283, 41586, 11591, 143183, 203633, 166116,
    134956, 173825, 307438, 54635, 89320, 80425, 247066, 2144, 196253, 261822, 196196, 93533,
    234972, 137968, 51379, 238034, 165991, 89651, 1791, 87000, 224324, 65255, 98662, 155232,
    144154, 171147, 163104, 236220, 211358, 78109, 83794, 215691, 54427, 24007, 232620, 50391,
    184926, 11357, 114252, 49949, 41753, 88474, 12421, 220148, 12437, 13105, 136956, 35995,
    243199, 48714, 89911, 89610, 65082, 270154, 252794, 89733, 236827, 155832, 197720, 238185,
    154249, 24363, 23992, 161608, 101508, 77322, 104671, 11234, 196752, 206372, 24058, 78229,
    76985, 260830, 57164, 269947, 105142, 25527, 15275, 92963, 98895, 4440, 112668, 43434, 14625,
    58347, 67785, 253293, 232929, 53245, 145045, 122587, 67198, 175482, 77683, 181613, 14978,
    25826, 122690, 48629, 13997, 221510, 263010, 42995, 34431, 77913, 249461, 30438, 183638,
    307530, 226743, 15195, 190149, 240373, 253003, 226980, 92940, 15292, 106001, 227006, 134008,
    112577, 152135, 153184, 13318, 77545, 58145, 115181, 102226, 256309, 58220, 153340, 14451,
    198230, 251691, 39487, 4483, 176905, 195450, 189145, 201336, 43465, 235807, 247574, 102479,
    176947, 211898, 359012, 166399, 278032, 219868, 318968, 4117, 138964, 147676, 66253, 303418,
    207519, 137886, 191743, 114758, 278598, 122559, 81492, 42845, 243716, 105633, 256928, 177112,
    156416, 24829, 191773, 122664, 336173, 105712, 106689, 24151, 48914, 81549, 68351, 68863,
    206409, 177468, 323061, 25942, 132175, 153978, 25007, 25020, 48929, 165953, 210158, 99071,
    118464, 276465, 303624, 14231, 177241, 37380, 58713, 66659, 135165, 226846, 122880, 247521,
    105201, 128258, 105234, 138086, 189117, 92331, 237313, 252925, 43343, 66848, 43360, 233004,
    261489, 2812, 267576, 138556, 201699, 132111, 105569, 177067, 51608, 67203, 290173, 211393,
    67342, 132559, 93344, 211092, 15028, 101835, 24168, 102569, 177472, 43028, 14125, 203832,
    162445, 3184, 138981, 192400, 207526, 207574, 106922, 296448, 327575, 69036, 326605, 285331,
    238476, 352838, 139123, 159838, 148454, 341063, 311958, 334756, 177819, 82744, 251872, 250974,
    233128, 241805, 78966, 216385, 202286, 107162, 212022, 341714, 354316, 99165, 294791, 304088,
    323468, 297923, 253788, 359038, 273122, 216638, 148883, 308703, 363943, 167265, 163750,
    116522, 209855, 70189, 53612, 216675, 5563, 164134, 249726, 171894, 182101, 349141, 267925,
    333845, 220494, 339274, 182154, 315371, 273240, 211701, 341089, 331335, 227678, 257487,
    266454, 332007, 44489, 110677, 191435, 353999, 116903, 273404, 186670, 227887, 254018, 329408,
    357018]
private theorem eq40c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [53629, 273456, 331508, 107729, 157287, 5957, 70807, 233463, 59207, 160114, 129751, 344074,
    95067, 361896, 155417, 359920, 333441, 274597, 268150, 228083, 6182, 250869, 251358, 146115,
    348705, 340834, 71214, 44872, 327212, 6281, 123561, 146143, 208382, 347253, 354336, 99283,
    103204, 133861, 71422, 310566, 238971, 59741, 95448, 283307, 312317, 230220, 7061, 359053,
    318686, 299882, 304339, 344525, 273660, 280521, 300492, 301791, 271795, 280604, 26493, 172140,
    265930, 45799, 140611, 290512, 193821, 348099, 313227, 225480, 217605, 204735, 280640, 298435,
    228563, 288122, 256693, 168224, 150201, 328905, 18137, 145658, 228603, 298499, 7406, 140803,
    72466, 343018, 95864, 329277, 214206, 46168, 248097, 344617, 326776, 268774, 301197, 124518,
    174668, 312387, 72575, 354946, 354653, 126143, 345320, 62082, 229351, 189770, 362425, 117102,
    300233, 320074, 304694, 196515, 205328, 117188, 117216, 62409, 336004, 202418, 113416, 142138,
    362118, 264808, 318059, 229550, 250138, 292800, 235448, 133930, 229671, 126445, 130221,
    234660, 197214, 354255, 180760, 255575, 136858, 234683, 267224, 111441, 342658, 339057,
    126648, 151742, 224799, 348965, 353651, 21654, 313565, 234743, 74811, 354729, 345571, 279111,
    74999, 142655, 319903, 109243, 169770, 172679, 98103, 357323, 62783, 322866, 169833, 277940,
    98180, 185047, 75196, 126777, 21977, 126847, 343985, 279697, 126861, 277981, 230589, 310749,
    126953, 53909, 40250, 355976, 195227, 234804, 353839, 358971, 75352, 109505, 353310]
private theorem eq40c450 : m40c0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [9057]
private theorem eq41 : m40 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [9057]
private theorem eq42 : m40 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9057]
private theorem eq43 : m40 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9057]
private theorem eq44 : m40 ||| fastAccum 8265 maskTab 15 pool (5, 2, 5) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,1,3) (0,1,1) R10.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq17
    sp17
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,2,5) (-2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,2,5) (-2,-1,-1) (0,1,1) R10.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,7,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,5,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,7,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,5,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,3,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,3,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,1,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,3,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,1,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,1,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,7,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,5,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,7,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,5,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,3,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,3,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,1,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,3,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,2,5) (-8,1,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,1,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,2,5) (-2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,-1,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,-3,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,-1,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,2,5) (-4,-3,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,2,5) (-2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 19 29 dirs19 dirs29 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo6.R10.NegX
