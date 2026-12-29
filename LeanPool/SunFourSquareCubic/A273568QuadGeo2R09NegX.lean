/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R09Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R09.NegX
/-- Packed bitset 0 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask0 : Nat := sunMask% [
  "fffffff2bf2699ffbda8ffc4ffffffa22f3604fff5068fa4400f15919f15004f0effffff8f8ffc8f8f8c01",
  "0ff52f0f44080f06g13/e7fe733ffb7fffffff26fafaaefbf266fb726efb7226fa7a2efa7226fe733ffbfa",
  "feffff26fbf236fff2fffa7726fe7g13/33f0455ff350aff4ff02f0cb73f37040f15068f64223ff7d6cf44",
  "000ffe91ff15ffffff8f0f160f0ff55f4f443f3f37g13/a9f8c11ff7508fff4f02f0ce22f36040f159ecfa",
  "c200f85808f041f1f17f1ff15cfef8cfffffff54ff50f0f04200f0g14/21f4431ff756cff44f46f4cfffff",
  "f248f5f26ff64202f4fb08ff4202ff6ffffddaf8fcc300f44210ff52f0f46f81f56g13/77ff755ff75ffff",
  "fff46fcce66f766f4f5d57dffd44ff47cccfccffffff55ff5fdfdfdd444f44676ff76f6f664f4f4g14/2ff",
  "a413ffb50affe4fffffff2ffbe06ffb5ffffff02ffa5ffffff13fff713ffb58ffffcffffff03fff50fffa4",
  "02ffa6g13/63f0cd5ff754cff4cffffffef6f76551f1d468f24640f05c49ff4440f0655ff15cf8f8d662f2",
  "6c54ff76f2f66f40ff6g13/71f1555ff3f5fff4ff23f0cf33f365f5f5557df64547f67f0bf0654ff06ffff",
  "ffdfbf8c725f04519ff5ffffff501f06g121/2bf26ffffff18ff65f0ff2cb2af3f159f158f8f25008f0588",
  "8f0400cf0611ff158f8f8cffffff018ff54f8f04159f17g13/21f0611ff3728ff46ff2f0fa22f36444f576",
  "fcf66000f07848f06000f16ffffffcfcffe012f060f0ff78f0f0622af26g13/67f7499fff588ffdcf02ffc",
  "b23f36ffffff86aff4802f3da3af37ff2f169ffff58faf9c84af14912ff5cf2ff4g19/b9f8c11ff3d89ff4",
  "ff1af0cf7ef7605cf1507cf2443ff05f18f04019f0611ff158f8f8c098f0405aff50f8f04g22/66ddff754",
  "dff44ffffffef6f77ffffffcfff66ffffffcdcff5ff6f667ffff7cfcfcc4d4f444d4ffd4f4f44g19/21f04",
  "11ff35fffffff02f0ca32f36040f1526af26111f9588ff04200f8651ff358f8ffc4a8f04a99ffd2f1f0400",
  "4f06g13/65f0415ff350cfff4f56ffea6ff3664ff5d06ffa5044f05ffffff0c4f0695ff15afcf8f644f440",
  "54fff5f4f4414ff06g13/29f0c13ff3d18ff4cf0af0cb2af3f14cf1df68f3c54cfcd928f0c108f0e93ff1d",
  "9f8f8c948f0cffffff1f8ffc508f4eg13/bbf9f91ff35b9ff55f1bf1db3ff37953fb597bf3599bf9d91ff1",
  "5d57fd791ff35bfbf9d917f55913ff59f3f1591bf17g13/75ff5d5ff75ccff64f66ffee66f76cc4f75c6cf",
  "64c44ff5d4cf65c45f6fffffffcfcfefc5fff4d7fff5cf4f64f44f66g13/31f55f1ffb52cff44f02f2ca22",
  "f36242f55a68f24200f15e5cf46604f863fff55af8f9c20ff04710ff52f2f26200ff6g13/21f043fff3f08",
  "ff4cff3f0cffffff441f15469f26001f0df09f04109f0611ff978fffac22ff26011fff1fff04g19/21f069",
  "9ffbf08fff6f8ff8ea22f36040f17179f37400f47888f06000f0631ffffff9f9f004ff6898fff4f4f56000",
  "f06g14/9facffff358fffecff6f2faf2f360f0f150f8f244f4f45efef668f0f16ffff9fff8f8c1f0f041f1",
  "ff59f0f85ff4f06ffffff"]

/-- Packed bitset 1 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask1 : Nat := sunMask% [
  "fffffff23f2699ffbd28ff44ffffffa22f3604fff5068f24000f15919f15000f06ffffff8f8ffc8f8f8c01",
  "0ff52f0f44000f06g13/67fe733ffb7fffffff26fafaaefbf266fb726efb7226fa7a2efa7226fe733ffb7a",
  "feffff26fb7236fff2fffa7326fe7g13/33f0411ff350aff4ff02f0cb33f37040f15068f64223ff7d6cf44",
  "000ff611ff15ffffff0f0f160f0ff55f4f443f3f37g13/a9f8c11ff7508fff4f02f0ca22f36040f159e8fa",
  "c200f05808f041f1f17f1ff158fef8cfffffff54ff50f0f04200f0g14/21f4431ff756cff44f46f4cfffff",
  "f240f5f26ff64202f4fb08ff4202ff6bfffddaf8fcc300f44210ff52f0f46f01f56g13/77ff755ff75ffff",
  "fff46f4ce66f766f4f5557dff544ff47cccfccffffff55ff5fdfdfdd444f44676ff76f6f664f4f4g14/2ff",
  "a413ffb50affe4fffffff2ffb606ffb5ffffff02ffa5ffffff13fff713ffb58ffffcffffff03fff50fffa4",
  "02ffa6g13/63f0455ff754cff44ffffffef6f76551f15468f24640f05c49ff4440f0655ff15cf8f8d662f2",
  "6454ff76f2f66f40ff6g13/31f1551ff3f5fff4ff23f0cf33f365f5f5557df64547f67f0bf0650ff06ffff",
  "ffdfbf8c725f04511ff5ffffff501f06g121/2bf26ffffff18ff65f0ff2cb2af3f159f150f8f25008f0580",
  "8f04008f0611ff158f8f8cffffff018ff50f8f04119f17g13/21f0611ff3728ff46ff2f0fa22f36444f576",
  "fcf66000f07808f06000f16ffffffcfcffe012f060f0ff70f0f06222f26g13/67f7491fff588ff54f02ffc",
  "b23f36ffffff86af74802f35a3af37ff2f169ffff58faf9c802f14912ff58f2ff4g19/b9f8c11ff3509ff4",
  "ff1af0cf7ef76058f15078f2403ff05f18f04019f0611ff158f8f8c018f0401aff50f8f04g22/665dff754",
  "dff44ffffffef6f77ffffff4fff66ffffffcdcff5ff6f667fff77cfcfcc4d4f444d4ff54f4f44g19/21f04",
  "11ff35fffffff02f0ca32f36040f1526af26111f1580ff04200f0611ff358f8ffc020f04a99ffd2f1f0400",
  "4f06g13/65f0415ff350cfff4f56ffea6ff3664ff5506ff25044f05ffffff044f0615ff15afcf8f644f440",
  "54ff75f4f4414ff06g13/29f0c13ff3d18ff4cf0af0cb2af3f148f1df68f3c54cf4d928f0c108f0e13ff1d",
  "9f8f8c108f0cffffff1f8ffc108f4eg13/bbf9f91ff35b9ff55f13f1db3ff37953f3597bf3599bf9d91ff1",
  "5d57f5791ff35bfbf9d917f55913ff59f3f15913f17g13/75ff5d5ff75ccff64f66ffee66f76c44f75c6cf",
  "64c44f75d4cf65c45f6fffffffcfcfefc5fff4d7fff5cf4f64f44f66g13/31f55f1ff3528ff44f02f2ca22",
  "f36242f55268f24200f15e5cf46200f063fff55af8f9c20ff04310ff52f2f26200ff6g13/21f043fff3f08",
  "ff44ff3f0cffffff041f15069f26001f05f09f04101f0611ff178fffac22ff26011fff1fff04g19/21f069",
  "9ffbf08fff6f8ff8ea22f36040f17179f37000f47808f06000f0631ffffff9f9f004ff6898fff4f4f56000",
  "f06g14/9facffff358fffecff2f2faf2f360f0f150f8f244f4f45efef660f0f16ffff9fff8f8c1f0f041f1",
  "ff51f0f05ff4f06ffffff"]

/-- Packed bitset 2 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask2 : Nat := sunMask% [
  "g10/77fdfffdfffff7g13/5fff5g13/ddffff55g11/dffdfffffdg32/7ff7fffff7g16/bg11/bg11/bff37",
  "g16/37fffff7g11/7ff7g14/7ffff5g17/77ffff5g17/7dffff9dffff5g18/7g11/7g22/5fffdfffffdg13",
  "/7dffdfffffdfffffff5dfffff5ffffdg18/5ffdg29/5fffff7fffffdg23/5g11/7g11/dfffffdfffff5g3",
  "2/7ff7g17/dffffffffdf7dfffffdfffffffdg11/5ff7fffdffdff5ff5g34/b7fffff5fffff5g10/bg18/7",
  "g11/7fffff5g17/5g28/7fffff7ffdff7fffffffff7f7g11/3ffffffff7dffff55ffffdff3ffffffff77fb",
  "fff5g10/57g17/dffdfdg21/7ffdff5fffff5fffff7fdfffffdfff7g11/dfbfff5g13/9fff7g145/7ffbff",
  "7ff7fffff3ffbg11/bfffff7ff3g50/3ff37fbff7fffffbff7ff77ffff77g16/bffffff7g13/bffbg14/7f",
  "f37g14/7f7g75/7g43/7fffff3dffff77ffff77ffff37ffff77ffff77g10/75g10/b7fffff7g31/dff75g1",
  "4/7f77g20/dff7g19/d7ff5fffffdg28/3ff5ff7g15/7f3ff5df7fffff7ffffffffdffffff5g16/bffbg14",
  "/37f3g38/7ff77f7ff7g11/77g11/7f7ff7ffffffff7fff7g13/7ff77g16/bffbffbg17/bg11/bg11/bffb",
  "ffffffffbg11/bg14/bg41/7fff7f5fff5fffff7fbfffff5fff7f57ff7g13/57fffff7g10/bg18/dffff7f",
  "f7g14/7ff7ffddf7dg13/5fffff55g11/dffff7fffffffffdfffffff57g17/dffffdffbffdg35/ddg22/bf",
  "fbg33/7ffdg17/dg17/7ffffffffdff7ffdffffffff7fffffdfffff7ff7g31/bffffffffdffffffffbffff",
  "ffffdffffffffbffffffffdg11/dg11/bg17/dffbg115/"]

/-- Packed bitset 3 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask3 : Nat := sunMask% [
  "g13/dg23/5g17/ddffff75g11/dg67/bg26/7g17/7g41/dg18/7g29/dffffdg18/7g11/7g22/5g23/7g17/",
  "ddg10/dg18/5g137/7g31/7g14/dg11/dffffffdfffff5g145/7ffffffffdff7g23/7ffffffff7dffff7ff",
  "fffdg11/77fffff5g271/bg11/7ffbg17/7g53/7ff3ffbff7fffffbfffff7g44/bffbg14/7ff3g15/7f7g7",
  "5/7g43/7g11/7fffff7fffff7fffff7g29/bg38/dff7g15/7g23/dg22/dg41/dff7g15/7f3g11/7g15/5g1",
  "6/bffbg92/7g11/7g38/bffbffbg17/bg47/bg14/bg65/5fffff77g16/57fffff7g76/dg41/dg18/dffffd",
  "ffbg38/ddg22/bffbg33/7g47/dfffffdg23/7g237/"]

/-- Packed bitset 4 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask4 : Nat := sunMask% [
  "g10/77fffffdg44/5g11/dffffffffdg32/7ff7fffff7g16/bg11/bg14/77g16/37g17/7g22/dg18/7g29/",
  "dffffdg18/7g11/7g22/7g48/7g23/7g32/5fffff7g53/dg11/5g32/7ff7g26/df7dg13/dg11/dffffffdf",
  "ffff5ff5g35/7g41/7g11/7fffff7g17/7g28/7fffff7g15/7f7g11/3ffffffff7ffffff7ffffdg11/77fb",
  "fff7g11/7g17/dffdg23/7fffff5g11/7g29/7g166/bg14/bg17/7g56/bg11/bg71/bg15/7f7g75/7g49/7",
  "fffff77ffff77ffff7fffff77g17/5g11/7fffff7g31/dff7g104/dff7g15/7f3ffddf7fffff7ffffffffd",
  "ffffff5g16/bffbg62/7g27/7f7g11/7fff7g34/bg23/bg47/bg62/dfff5fffffffbfffff7fff7f77ff7g1",
  "3/77fffff7g29/dffff7ff7g17/7ffddf7dg13/5fffff77g11/dffff7g18/7g17/dfffffffbg38/dg23/bf",
  "fbg33/7g50/7g23/7ff7g237/"]

/-- Packed bitset 5 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask5 : Nat := sunMask% [
  "ffffffffbf7ffdg18/3ffff7ffff579fff773f7fddffff555f7fffffffdfdfffff9g11/9f7f5dff7g19/73",
  "g11/3ffbfffffbff7ffbf77ffbf77ffffffffbf73fffffbffbffffffff7ffbf7fffff7fffbf73g17/bbf3f",
  "5dffff5fff7ffbbf3fff3fffdd9f7fff9f7g13/791fffd9ff3g11/3f5f3fff7fdf7f7f3f3g19/d9g11/37g",
  "10/55fffdfdfff77ffffddffff7fbffff9ffffdg13/5fff7f9g23/dfff77fffffdffffff7g10/d9fffffff",
  "ff7f3ffffdffff773g11/9fff751fff7f1fff7f9ffffd5g21/5dg24/5f7f5fdfff7fffffddg10/7dff7fdf",
  "dfffff5f7f7f7fff7fff7f5f5g16/3ffff5ffffffbg14/bff7ffbfffffff7g11/5fffff53ffbfdg11/5fff",
  "ff7g24/7ff7fdfffffddg12/7ffff55f7f7fff7g13/55ffff5dff7fffffff777f7fdf5fff7fff7g21/9f3f",
  "5g19/3fbfdfdfffdfff7f7f7f7fffffbf5fff3fffffffffbfff7fff3f5f9fffffffff5fff3g122/3ff3g14",
  "/3g10/ddffbfdfff3ffbg10/51ff3f71g16/5fffff7fff7f55ffbg14/bbfbfffffff7bff7fff3f3fff7fff",
  "f77f7f7fff7ffbbfffffffff773f3g13/733f3g11/bf7bbf3g14/7ff7fd9ffffd9fffff33fffff7fffffff",
  "ffdfbffff3bf7fffffbfff3f3fdg12/5ff7fdf7g31/bf55ffffddff7ff7ffbg11/3ff7ff3f7fff7fffffff",
  "55ff3f7dff3fdfffff7fff3f5fffffffff3g26/dffffffff7g19/dfff7fffffffddffffff7fff7fffffdfd",
  "fff7d7fff5f7fff7fdf7g20/7ff7f57g22/d75f7f77ff7f777fffffffff775fffdfffffdfffffffdg11/df",
  "7f777f7g14/7ffbff7g11/77fffffffbfffff7ff7ffbg15/7f3ff7ff3ffffffff7ff7g17/7g15/bfbffbg1",
  "8/bfbg23/bffbffbffbffbfffffffffbfbfffffffffbffffbbg16/bbfbfd9ffffffff7ff3ff3fffffbfdff",
  "fbffffffffbbfffddffbfd57g11/bffff17f7fdf7fffffffffd1bf3g14/7dfffddffffdfff7fff7fffffff",
  "ffdf5f7fd7df7ff77ffffdffffd55f7fffffffdfdfffffffffdfffffffdf7ff55f7g14/39f7ff5ffffffff",
  "7fffffffff7fbff53f7ff79f7ff3bf7ffdfffff77fffffff7fff9ffff1ff3fff7fffffbf3g20/3bfffffff",
  "ffdbffffffbfffffffffd71fffd7fffff33fffffffffdb9fffdfffffdffffffbffffff7g39/5dg12/7fffd",
  "5g10/777fffddffff777fff75ffffffdfff7d5fffffffff7fffff555g17/dfffffffffdfffffff7fffff3f",
  "bfdfff3f5f9f7f7f7f7fffffffdf1f3fffffffff9fff7f1f3f5f1fffffdfbfffdfbfffffff"]

/-- Packed bitset 6 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask6 : Nat := sunMask% [
  "g13/dg30/dg10/dfffffd5g11/dg22/dg44/bg11/bg14/7fffffbffbffffffff7ffbg11/bg23/bffdg18/7",
  "ffffddf7fffdf7g14/d5ffff9ff3g11/bfff7g11/7f7g20/dg23/5dfffffdg10/dg11/dg18/5g29/dg17/7",
  "g11/dg23/7g11/dfffff5fffff5g11/7g47/df7fffdg10/dg11/dff7fffdfffff5g94/3g50/7ffffffffdg",
  "26/7g14/7fffffdff7ffffffff77fffff5g283/3ffbg17/7g32/bg26/bff7fff7fbfff7ffff7ff7g38/37f",
  "bg17/3g17/7g15/7g35/7g23/7g34/5ffffffff7fffffbg11/7fffff3fffff7ffffffff5fffffdff7g11/b",
  "g38/dffffffff7g56/dffffff7g34/7g24/dfffffff7g15/dg17/dg16/77f7g47/7g26/7ff7ffffffff7g2",
  "0/7g17/bg23/bg32/bffbg11/bg80/dfffff57g16/57fffff7g10/7g23/dg26/7g14/dfffff5g35/5g18/d",
  "ffffdg20/bfffffffffdg10/dg23/9ffbg11/bg75/dg23/7g237/"]

/-- Packed bitset 7 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask7 : Nat := sunMask% [
  "g10/7ffdg28/dfdg10/dfffffddfffffffffdfdg17/dfff7g36/7g22/7g30/7g10/7fffff77g20/7fddg14",
  "/7g15/df7g14/ddg19/7fdfffffffdf7g38/7g22/7g41/7g25/dfff7g35/7g29/7fdfffffffff7fdfffffd",
  "g51/dfdfffffffffddg10/7fff7fdfdg15/7fff7f5fdg129/dfffffddg46/5g17/dfdg29/dfff7g29/dfff",
  "7f7fff7g25/7fff7fdg11/5g144/7g16/dg47/7fffff5g129/7fdffffffdfffff7g16/dfffffffff7g13/d",
  "g12/5ff7fdg35/77g11/7g17/7ff7g23/7fffffff7fff7g67/dg11/ddg16/dfdffffdffffdg35/77g32/7g",
  "33/dg15/77g35/7g17/7g20/7g14/7ff7g145/ddg40/ddfffffdg17/7ff7fdg11/d5g65/dfffffdff7g32/",
  "dg20/7ffdg30/df7fffff7ffdg14/7fffdffffdff7g11/7g31/dg23/d7g28/dg151/dfffffffffdg25/dff",
  "f7fff7fffffffffdf7fffffffffdfffffffffdfdfffffdfffffdfffffffff"]

/-- Packed bitset 8 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask8 : Nat := sunMask% [
  "g10/7g21/bg11/9g17/5g17/bg11/9g28/3g11/7ffffffffbg11/bg23/bffffffff7ffbg11/bg26/dg11/b",
  "bf3fffbfffffdfffffbf7g15/1ffffdff7g11/7fff3fffffdfffff7g22/dg11/7g12/dfffffdg10/dg11/d",
  "g18/dfffff9g23/dg17/7g11/9g41/1fffff1fffff9fffff7g47/5fffffdg10/dg11/dff7fffdg11/7g11/",
  "7g76/3ffbg47/7ffffffffdg18/7fffffff7g20/dff7ffffffff77f7g33/9fbg21/bfbfffdfffffff7fff7",
  "f7g11/bfffffffffbfffffff3g17/bg140/7g20/3g17/3g35/bg125/7ffffffff9fffff33g17/bfffffbg1",
  "1/3f3g14/5ff7fff7g34/5fffffdff7ff7g17/7ff3g20/dff7g11/3g11/bg35/7g23/7g33/7fffff7g34/7",
  "g24/5ffff7ff7ff77g11/5g17/dg17/7g19/bg15/7fffffffbffffffff7ffbg15/7f3ff7ff3ffffffff7ff",
  "7g33/bfbffbg18/bfbg29/bffbffbfffffffffbfbfffffffffbg23/bfbg11/7ff3ffbfffffbg14/bbffffd",
  "ffffff7g16/77f7g14/bbfbg15/dffffdg12/7g11/5g11/7ffffdffffff5f7fffffffffdg17/dffffd7g12",
  "5/bg10/bg18/bffff7fffff37g11/bg16/bffffff7g237/"]

/-- Packed bitset 9 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask9 : Nat := sunMask% [
  "g13/dg23/7g16/dfffffd5dfffffffffdfdg22/dg53/7g35/7g38/7fddffffdg17/ddff7fffff7g14/ddff",
  "fdfff7g29/7g44/7g78/dg65/dfffffdfffffdg61/7g13/ddg14/7fdfdg21/dg18/7g58/dfffffdg11/dg3",
  "0/7ffffdfffffddg17/5ff7fffff7g19/dfff7g13/dfdg244/7g38/7g14/7ff7g161/7g41/7g13/dg17/dg",
  "36/5g26/7ff7ff7g13/d5ff7fffff7fdg89/ddg23/dffffdg35/d7g22/dffffff7ff7g15/dg17/dg16/7ff",
  "7g47/7ff7g35/7g20/7g127/dg23/dg17/ddffffd5g17/7ffffdg11/d5ff7g62/dfffffdg56/7ffdg23/df",
  "fffffff7fffff7ffdg14/7fffdffffdg46/dg17/dg23/dfffffdg189/7g11/7g11/7g43/"]

/-- Packed bitset 10 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask10 : Nat := sunMask% [
  "g10/7g33/9g17/5g11/9fffffbg19/7g15/7g25/bg11/bg14/77ffff7ffbffffffff37fbg15/7g22/dffbg",
  "15/7ffffd5fffffbg17/1ffffdffbg15/3g11/7g17/9ffff5fffffdffffffbfffff3ffff55fffffdg10/df",
  "fffff7ffff5g18/5g29/5ffff7g11/77g16/7g11/7ffffff3g11/9ffff73fffff1g11/7g17/7g25/7fff5f",
  "ffffdfffffff7ffdg11/dff7fffdfffff5g17/7f7g23/bg32/3g11/7fffff7ffbg45/7f7fffff7ffdg12/7",
  "f7fffffffffbf3ff73ffff7fffff73ffffdff3ffffffff73fffff7g11/3g17/1g13/7fffffffff3f7fff5f",
  "ffffdf7fff7f7g21/bg11/9g11/bf7g134/bfffff3ffffffbf3fffbfffffbf7ffbbg10/7fffff7ff3fffff",
  "bfffffffffbg11/bfbg15/3fbffffffffbff7fff3f3fff7f7g11/7fffbffff7g23/37fbg15/bf3g15/7f7f",
  "fdfffff9fffff33fffffbfbfffffffffbfffffbffff7ffffff3g16/7ffffff3g29/9ffff5fffffdfffff7f",
  "fffffff7fffdffff7ff3ff7ff7ff7ffffff9ffffdff7fff9fbfffbfbfffbg34/dff7fffff7g23/7g33/dff",
  "fff7g34/dff7g15/3f3ffd1fffffbf7ffb3ffffdffffff1g16/bffbg14/b7f3g17/3fffff3g17/3ff7g29/",
  "7ff3fffffbff7g20/7g15/bfbfffffbg15/bfbg35/bfffffffffbfbg33/bg10/9fffff3g11/dg11/bbffff",
  "5fffff77g16/77fffff7g10/bbg17/dffff7ff7fffffffff7fffffff7fff5ffff7df7ff77ffff5fffff75g",
  "11/dffff7g17/d7f7g123/3g28/71ffff7fffff77g11/bffff7g11/3ffffff3g237/"]

/-- Packed bitset 11 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask11 : Nat := sunMask% [
  "g10/7g51/5g11/9g41/7g25/bg11/bg14/77g16/77g40/dg23/dg24/9ffffdg18/bg34/7g12/bfffff3g29",
  "/7g23/7g137/7g25/7fffdg16/dg11/dff7fffffffff7g76/bg11/7fffff7g48/7f7fffff7g15/7f7g11/3",
  "fff7ffff7ffffff3ffffdff3ffffffff77fffff7g11/3g17/1g23/3g17/7g23/bg499/7g11/3fffff7g17/",
  "7fffffbg53/7g98/dg23/ddg16/dffffffdg112/7g11/7g36/bfbg21/bfbg35/bg45/bg16/bg11/dg11/bb",
  "ffff5fffff77g16/77fffff7g11/bg17/dffff7ff7fffffffff7fffffff7fffdg11/7ffff7fffff77g11/d",
  "ffff7g18/7g125/7g77/7g237/"]

/-- Packed bitset 12 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask12 : Nat := sunMask% [
  "g10/7g33/9g17/7g11/bg67/bg11/bg14/77g16/77g40/dg23/ddfffffbg17/9ffffdg53/7g12/bg89/dg4",
  "6/7g23/7g62/7fff5fffffdg10/dg11/dff7fffdg23/7g70/7fffff7g50/7fffff7g15/7f7g11/7ff77fff",
  "f7fffff7fffffdff7ffffffff77g17/7g17/9g13/7fffffffff3f7fffffffffdf7fff7f7g21/bg23/bg142",
  "/3g20/7ffbg11/7g38/bg33/3f7g17/7fffbffff7g23/77g17/bg151/7g11/3g23/7g59/7g23/7g93/bfff",
  "ff1fffffbffffb3g11/1g34/b7g19/bfffff3g17/3g32/7ff3ffffffff7g36/bfbfffffbg17/bg35/bg45/",
  "bg16/3g11/dg11/bbffff5fffff77g16/77g16/bbg22/7ff7fffffffff7fffffff7fff5g10/77g10/75g11",
  "/dffff7g18/7g125/bg29/bffff7fffff77g11/bg261/"]

/-- Packed bitset 13 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask13 : Nat := sunMask% [
  "g10/7g33/dg17/7g11/bg41/7g25/bg11/bg14/77g16/77g40/dg23/ddg23/9ffffdg203/7g23/7g36/7g2",
  "9/dfffffdfffffff7ffdg11/dff7g53/bg44/7fffff7g50/7fffff7g15/7f7g11/7fff7ffff7ffffff7fff",
  "fdff7ffffffff77g17/7g17/1g23/3g17/7g23/bg23/bg271/7fffbffff7g23/77g59/bfbg81/dg25/7fff",
  "dfffffff3g15/9fffffff7fff9fbg77/7g33/dg40/dg23/ddg10/bg12/dg55/3fffff3g17/bff7g29/7ff3",
  "g45/bfbfffffbg17/bg35/bg45/bg16/bg11/dg11/bbffff5fffff77g16/77g17/bg22/7ff7fffffffff7f",
  "ffffff7fffdg11/7g10/77g11/dffff7g18/7g125/7g28/7g29/7g11/7g244/"]

/-- Packed bitset 14 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask14 : Nat := sunMask% [
  "g10/7g33/dg17/5g11/dfffffbg19/7g15/7g25/bg11/bg14/77g16/77g17/7g22/dffbg15/7ffffdfffff",
  "fbg17/9ffffdffbg15/3g11/7g22/5fffffdffffffbfffffbffff5dfffffdg10/dffffff7ffffdg18/5g29",
  "/dg17/7g35/bg11/9fffff3fffff1g11/7g17/7g25/7fffdfffffdfffffff7ffdg11/dff7fffdfffff5g88",
  "/7fffff7g50/7fffff7ffdg12/7f7g11/7ffffffff7fffff7fffffdff7ffffffff77fffff7g262/3ffffff",
  "bfffffbfffffbf7ffbbg16/7ff7g15/bg11/bfbg26/bff7fff3fffff7f7g11/7fffbffff7g42/bf3g15/7f",
  "7g15/7g59/7g55/7g11/3fffff7g17/7g11/bg41/7fffff7g98/dff7g15/3f3ffd9fffffbf7ffffffffdff",
  "ffff5g16/bffbg14/b7f3g41/7g32/7ff7ffffffff7g20/7g15/bfbfffffbg15/bfbg35/bfffffffffbfbg",
  "33/bg16/bg11/dg11/bbffff5fffff77g16/77fffff7g10/bbg17/dffff7ff7fffffffff7fffffff7fffdg",
  "16/5fffff75g11/dg22/d7g125/7g77/7g237/"]

/-- Packed bitset 15 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask15 : Nat := sunMask% [
  "ff1048ff946af85848fb3feafa326af93249fffffffc1268fc5f4cfc14cafd13fffff0c8ff1ff9f81048ff",
  "fffff898cbf816cafcfcccff0108ffc54cfa332aff0f48f2f32af0a308ff01f8fe232ff88f88f8058bf51f",
  "9ff8f988ff01f8f2010fffffffff8988f2038afecdccff9898ff8f88fcdedcfffffffaaaaaf8aa89ff8cf8",
  "g13/88c8afd9f99fcfcecffa888f89898f9bb9ffddfddfccb8affffffff9119ff9119f19f19f99f5df3b33",
  "bf1b319ffd1f9fd9b99f5ff1df195fff593f9f1f119ffd5ddf5df5df1915ff99fd9fffffffddfddff00fff",
  "f8008f01208f90f58f2232aff230fff88f8f40248ffff0ff0048af5575df0f008ff0008f00028f1191ff88",
  "88ff8128af88888ff66feffc64efff44cfddfddfefeeefc664cff54fcfc466cfc4f4cfc4fcefd575dfcf54",
  "cff444cffffffff575ffeeeeefc46cefcdcccff208fffe6fffab88ffb0fcff222fff2af8fff88ffff038ff",
  "fffffff0f8ff73bbff6fccfff109ffffffff311dffaafaff646cffaaeafff5f5dffff4cf45f4cfdcfccf66",
  "f6ef66f4cff4ffcf45f4cf44ffcf4ffcef55f5df5ff5dfffffff44f4cf5ff5ffccfccf74fcefccfccff000",
  "8ff9f19f4100afffffff2222ef12209ff48fff40218f22f2aff2faafd9b99f2ff2aff1008f04008f5111ff",
  "a8f88f88a8bf88a88ffff9dfff99ffff119fdff5dfffbbbf5f31dfff1f9f5f319f5ff19f5f59bf5fff9fff",
  "ffffff3fbf5f119f5f11ffdf9bbfffb9bfdf99ffff009fff108f4f008fdff59f6f3faf4f249fff8f8f5f20",
  "ff4fff9f4f48af5f319fefc8afff008fcf008f7f33ffef888f4ff8afcf888ff0048fff348fffffffd0ffcf",
  "6f26af02248ff11f9ff0248f00f48f404cafffffff1fff9ff0248f14448f1f15ff8f8e8f222eaf9b9d9ff4",
  "118ffa019ff1018f98ffaf322baf1221fff22fafd9a98ff8f38fffffff51319f5f01cff0218f10218f1111",
  "ffffffff1829afb8898ff0f0fff8f8ff41f1ffd0f4ff66f6ffc2f0fff0ffff41f0ff40ffff60ffff51ffff",
  "cff4fff0f0ff42f1fff1f1ffd9f9ff41f8ffd9f9fff6408ffc208f1f319f94ff8f26f2affffffff4cfcf4c",
  "248f04f08f04dfbfffffff8f888ff4008f04008f1711fffffffff62faf8c888ff00fcfffffff1104cg13/4",
  "a24eff13fff4024cf15fddf88cdff513fdf0f04cfffffff0004cf1115ff888ccf022cff888ccff222bffa2",
  "2afa322afffffffa22aafa222aff22fafe7b2afa2f2affffffff733bfaffaaffa26efaa22afb333ffaaaaa",
  "ff66eefaaaaaff222affa22bfa322afffffffaa22aff622fff22fafffffffa2f2afb26abff333bfafaaaff",
  "faaafa222afb333ffaaaaafa22aafeaabafff00cff888cf3111df90f4cf2f2aef0220cff84fef6f66ef00f",
  "0df0048ef5531df0f00dff002cf2000ff11f1ff8c88cf0028ff8888cff888cff808cf4100dfd0f4cfe222e",
  "f6f22eff00fcfffffff40f0cfc14fef5131df4ff0cfff02cf4f10cf7191ffc8fccff028eff889eg111/8f8",
  "ffb0ffff5ffffbfffff23afef232f8ff3ffaf61ffaf25ff8f2f4faf7bff9f3f2faff10faf21ff8f331ffff",
  "98fcf232fafa98g118/c018fc544cf9ff68faafaaf82288ff88f8fc02f8f80f0ffc64cefd1319ffffffff0",
  "808fc0009f9111ffb9999f8428af88888"]

/-- Packed bitset 16 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask16 : Nat := sunMask% [
  "ff1048ff906af81048fb3f6afa326af93249fffffffc1268fc5f4cf814cafd13fffff048ff1ff9f81048ff",
  "fffff898cbf812cafcfcccff0108ffc54cf2332aff0f48f2f32af02308ff01f8f6232ff88f88f0058bf51f",
  "1ff8f988ff01f8f2010fffffffff8988f2038afecdccff9898ff8f88fcdedcfffffffaaaaaf8aa89ff88f8",
  "g13/88c8afd9b99fcfcecffa888f89898f9bb9ffddfddf88b8affffffff9119ff9119f19f19f99f59f3b33",
  "bf1b319ff91f9fd9b99f1ff19f195fff593f9f1f119ffd55df5df5df1911ff99f99fffffffddfddff00fff",
  "f8008f01208f90f58f2232aff230fff88f8f40208ffff0ff0048af5575df0f008ff0008f00028f1111ff88",
  "88ff0128af88888ff66feffc64efff44cfddfddfefeeefc664cff54fcfc466cfc4f4cfc4fcefd575dfcf54",
  "cff444cffffffff575ffeeeeefc46cefcdcccff208fffe6fffab88ffb0fcff222fff22f8fff88ffff038ff",
  "fffffff0f8ff733bff6f4cfff109ffffffff3119ffaafaff646cffaaaafff5f5dffff4cf45f4cfdcfccf66",
  "f6ef66f4cff4ffcf45f4cf44ffcf4ffcef55f5df5ff5dfffffff44f4cf5ff5ffccfccf74fcefccfccff000",
  "8ff9f19f0100afffffff2222af12209ff00fff40218f22f2aff2faafd9b99f2ff2aff1008f00008f1111ff",
  "a8f88f88a8bf88a88ffff19fff99ffff119fdff59fffbbbf5f319fff1f9f5f319f5ff19f5f59bf5fff9fff",
  "ffffff3fbf5f119f5f11ffdf9bbfffb9bfdf99ffff009fff108f4f008fdff59f6f3faf4f209fff8f8f5f20",
  "ff4fff9f4f48af5f319fef88afff008f4f008f7f33ffef888f4ff8afcf888ff0048fff348fffffff90ff8f",
  "2f26af02248ff11f9ff0248f00f48f004cafffffff1fff9ff0248f10048f1f15ff8f8e8f222eaf9b9d9ff0",
  "118ffa019ff1018f98ffaf3223af1221fff22fafd9a98ff0f38fffffff51319f1f018ff0218f10218f1111",
  "ffffffff1029afb8898ff0f0fff8f0ff41f1ffd0f4ff66f6ff42f0fff0ffff41f0ff40ffff60ffff51ffff",
  "4ff0fff0f0ff42f1fff1f1ffd9f9ff41f8ffd9f9fff6008ffc208f1f319f94ff8f26f2affffffff44fcf44",
  "208f04f08f045fbfffffff8f888ff4008f04008f1711fffffffff62faf8c888ff00fcfffffff1104cg13/0",
  "224eff13fff4024cf11f5df88cdff513fdf0f04cfffffff0004cf1115ff888ccf022cff888ccff222bffa2",
  "2afa322afffffffa222afa222aff22fafe332afa2f2affffffff333bfaff2aff222afa222afb333ffaaaaa",
  "ff66eefaaaaaff222affa22bfa322afffffffa222aff222fff22fafffffffa2f2afb26abff333bfafaaaff",
  "faaafa222afb333ffaaaaafa22aafaaabafff00cff888cf1111df90f4cf2f22ef0220cff00fef6f66ef00f",
  "0df0048ef5131df0f00dff002cf2000ff11f1ff8888cf0028ff8888cff888cff800cf4100dfd0f4cf6222e",
  "f6f22eff00fcfffffff40f0cf414fef5131df4ff0cfff02cf4f10cf7111ffc8f8cff028eff889eg111/0f8",
  "ffb0ffff5ffffbfffff232faf232f8ff3ffaf61ffaf21ff8f2f4faf73ff9f3f2faff10faf21ff8f331ffff",
  "98f8f232fafa98g118/8018fc544cf9ff68faafaaf82208ff88f8fc02f8f80f0ffc64cefd1319ffffffff0",
  "008f80009f9111ffb9999f8028af88888"]

/-- Packed bitset 17 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask17 : Nat := sunMask% [
  "g10/7ffffffdg26/7ffbg14/3fffffffdffffffbff7fddg10/dfff3fdfffffdg10/5ddfff7ffffffddffff",
  "ffffbfbbff33fbfffbbff9bf99fff7fbff3ffffdfd9fffbdf9ff75dg14/3bffffffddg14/dfffdffffffff",
  "bbfbffbffbfffffdg23/9fdfffdg23/dg129/5fdfff7fffffffdff73fbg14/7g12/7fbfffffdfff9f9g26/",
  "7fffffb9g11/7g28/75fdff77fdfdff5dfdg11/df55dfffddg20/d7fdg29/dff3g38/bff7ffdfffff9g17/",
  "bg11/bg11/5dffff7dfffffdffffffff7f7fff7ffdff7f5df57ffdf7ffffff7fddfdffddffffffff7g16/7",
  "7g17/bf9dfffdg16/3fbbfffdg10/7f7g10/b99ffffffffbdf9g22/9fffbbbg10/99ffff77fffff7g10/33",
  "ffff9fffffbdffdfffff5fdg23/ddg10/bbfffff9ffff99g118/3fdg11/dfff37fffbffbffffffff775dff",
  "bfdbf7f5fbg17/9f77fddfffffffffbf9ffbfffffbddg10/ddffffdg10/bfffffbbbg11/9g16/b9ffff99g",
  "11/dg21/bg11/bf9ff5ffffffffdff77fffff3f3fffbfffff7f1ff5fffff7ffffff3ffffdff5fffbf9ff77",
  "g13/9fffffffffbf9g16/7g10/7g19/5g33/7fdg38/dg18/bfffffbg10/bfffff9ffffffbg34/bffffffbg",
  "12/77ffff77ffffffffb33bbffbbbbff77g22/733bffffbbffbg29/bbbfffffffffb37g14/bb37bff733ff",
  "f33fbg13/bfffbffbbbffffbbbfffffbff7g12/bfbff7fffffbbbfffffffffb9fff7fdfdfffffdf3fbffff",
  "fbfffffdfffffffff9bffdf1fdffff7ffdf5f9fdffbffdf77dg11/bfdf1bg24/d7fffffffff7ffffff77ff",
  "f75g10/7ffffff5ffff77ffffff7dfffdfdfff5fdg14/7ffffffdg118/b1g16/bbg10/bffbfffffbf37ff9",
  "f7f5ffffbff9f7f3fffffdfbf77g12/bfdffbg126/dg16/bfbbffbfbbg26/bf9bffffffffbdfbfffddg11/",
  "9bffffbfffbddf"]

/-- Packed bitset 18 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask18 : Nat := sunMask% [
  "g10/7g51/7g17/7fdg34/ddg35/bg22/d9fffffffff7fdg250/dg136/7fffff7fffffff7g17/5g155/5fff",
  "ff7g15/7f7fffffffff7f5ff77ffff7ffffff7fffffffdfffffffff7g17/7g17/bfdffffdg16/3g17/7f7g",
  "47/dg251/7g15/7f5fffbffff7g23/77fdg34/ddffffdg18/bg11/9g22/dg12/dg51/7fffff7f7ffffffff",
  "f7f3g15/bfffffff5fffffffff7g73/5g35/dg74/bg68/7fffff7ffffffffb3fffffbfbfff7g23/7ffffff",
  "fbg45/bg16/bbfffffffbg27/bfffffffbg45/bdg15/3g23/bbg11/7ffffffdfffffffff77g17/bg25/7ff",
  "fffffff7fffffff7fff7g11/7g11/7g35/7g125/bdg28/bg10/77g16/7g11/7g244/"]

/-- Packed bitset 19 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask19 : Nat := sunMask% [
  "g10/7g33/7g17/3g17/7g13/dfff3fdg16/5dffff7g22/7g13/dg16/ddfffffffff77g52/bg198/dfffff7",
  "g10/7g71/7g139/dg41/bg29/bg23/5fffff7g17/7fff7fffffff5ff77ffff7g24/7g17/7g17/bfdffffdg",
  "34/7f7g47/dg250/7g16/775fffffdffff5g21/77fdg15/bg19/dffffdg30/9g17/9ffffdg12/dg33/bg16",
  "/77fffffffbfffbfffffffbffffffff7ffffff3fffffff7ffffffff77g107/7fdg148/77ffffffffb37g10",
  "/7g23/7f7g52/77g27/bg16/bffffffbfbfffffbg46/dfffffdfffffffff7g31/dffff7ffffffdffffffff",
  "f77dg41/d7fffffffff7ffffff77fff7g18/5ffff77g17/5g16/7g125/b7g16/bg11/bg10/b7ffff7f7fff",
  "fbffff7f7fffffffff77g144/dg16/bfbfffffbg27/bf9g16/ddg11/bfffffbfffffff"]

/-- Packed bitset 20 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask20 : Nat := sunMask% [
  "g10/7ffffffdg26/7g17/3fffffffdfffffffff7fdg34/5ddfff7g22/3ffbg15/7fbfffffffffddfffffff",
  "ff7fdg42/dg17/bfffffdg183/5fdg17/bg29/bfffffdg38/b9g228/7fffff7g17/7fff7g10/77ffff7fff",
  "fff7g17/7g17/7g17/bfddfffdg19/bg27/bf9g34/dfffbbg253/bg10/ddffffdffffffbg19/77fddg20/b",
  "dg11/ddffffdg17/bg12/dg22/ddg11/dg33/bg16/77g11/bg23/bfffffff7ffffffff77g23/bg49/5g35/",
  "dg149/7ffffffffb3ffbfffffbff7g23/7ffbg38/bg12/37g14/bbffbffffffff3ffbg17/bffbbg16/7g23",
  "/bbg11/dfffffdg46/7ffffffdfffffffff77g42/d7fffffffff7ffffff77fff7g18/7ffff77ffffff7g27",
  "/7g125/b1g28/bffbfffffbff7ffffff7fffffffff7f3fffffffff77g17/bg126/dg16/bffbfffffbg26/b",
  "ffbg16/dg21/bdff"]

/-- Packed bitset 21 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask21 : Nat := sunMask% [
  "g10/7g33/7g17/7g17/7g13/dfffffdg41/bfff7fffffffbg15/7fffffffbfffffffff7g40/dg12/bfffff",
  "bg34/dg157/dg136/7dg15/dg11/dfd5g27/7fdg101/bg23/5fffff7g15/7f7fff7fffffff7ff77ffff7g1",
  "1/dffdfffffffff7g17/7g17/bfdffffdg34/7f7g21/bdg24/dg251/7g15/7f7fffbffff7g23/77fdg15/b",
  "g19/dffffdg10/bg19/bg22/dg12/dg33/bffff5ffffffffdff77g19/bg15/bffffdff5fffbfffff7g13/9",
  "g59/7g33/7fdg143/7fffff7fffffffff7fffffffbg27/7fffffffbg45/bf7g23/7g27/bfffffffbg45/bd",
  "g15/3g23/bbffff5ffffff7ffffffdffffbffff77g17/bg24/d7fffffffff7fffffff7fff7dg10/7g11/7g",
  "35/7g125/bg29/bg10/37g11/bffff7g11/7g244/"]

/-- Packed bitset 22 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask22 : Nat := sunMask% [
  "fff66effb7feff7f6efbffeffb36fffff77fffffffff367eff7f7effffffff37fffffeeeffffffff36feff",
  "fffffbfeeffb37g11/77ffff77efff77fffef6efffffffff76effefffffe76fffefeeffefeg12/effeg17/",
  "effeffeffeg19/efffefffffffaaffafaaffbg19/eefffffbg16/efffag14/effaffffffffb7fbfff73fff",
  "ff7ffffffff7f7fbfbb73bfffffbffbffbf7ff3fffffffffb7fbfff7fbg19/bg18/aeffffbf3eff777ffff",
  "fffffaffaffa73ffffefaffaffeffff3fffaffag10/7affbfbg16/ebfff36bag116/a6fffff7fffffeefff",
  "ag11/afffffaefffff7afffffffffafafffbfbfffffffffbfbg15/efefffeeeg18/effff7ffffffef66fff",
  "ffef7efffffffeff7ef76ffefefffeg19/eeffeffffffffeffef77g17/bffbff7f7fffffffff3ffffbff7b",
  "ffffffff7f7ff33f7bffffffffbffbffff7bffbfffffff7bfffffffbfffffbfffbg21/77fffff7g11/3g17",
  "/7fffffbg35/bfffffbg11/6bffff2efefe6ffffffbf7fffbfeff6bfffefff7fe2g17/bbfffeaffffeag16",
  "/eeeffffaag116/ef7effffbbfffffefbaffff3fffafbaf7fffaffaffbfbeffaf3fffffffffbf3bfffffef",
  "fafbeffbf7bg13/3afbaffffffffef6fffffefffff7fff7feff66fffffefefffeffffefffff76g11/7ffff",
  "fff7fffefeff66g29/ef6efffffbfffffffb6ffag14/eefefffffff37fbbfeeffbg19/66f3ag14/76fag11",
  "6/b7fbfffffffe76feffffffff27fafaaffaffbffbff7ffbfffffeg11/bg11/effbffbg11/eff7ffefffff",
  "ffff77efff77bff76feffffffffbffbfffffffffefaffffffff3fbaffbfbbffb73ffffebaffffffff7f3g2",
  "8/77fffbfbfff777fffbffff7f7fffff73fffbg10/77f3fffbfbfff77ffffff3g23/bffff7g10/effeffff",
  "feff767ffffffeff66fffff67efffffeg10/7efffefeff77fffffffefffffefff77g141/b7ffff7g11/bff",
  "fffb7fbffbffbf67ffffbfffbfeffffffbffbfff7fbfffffff77ffbg13/b37fbg125/ag10/eefaaffffbbf",
  "bbffffffffbefaffafeffefeeeg14/aebeg16/bffbeeaaffffff"]

/-- Packed bitset 23 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask23 : Nat := sunMask% [
  "fff76efff7feffff6effffefff37fffff77fffffffff777fff7f7effffffff37ffffffeg10/7g12/efff37",
  "g11/77g10/77fffff6eg71/eg29/efffffffbbg56/eg14/eg11/b7g12/7ffffffff7fffffff77g27/b7fff",
  "ff7g40/bfffffbffffff7g17/7g25/ag38/37g118/ag13/efffeg17/afffffffbg11/afffbfbg27/efefff",
  "ffeg18/eg13/77fffffff7g14/76ffefffffeg23/effffffffeffef77g25/7g18/bg10/7g18/bffff7bg25",
  "/bg25/77fffff7g11/7g17/7fffffbg35/bfffffbg11/7ffffffeffff6ffffffff7ffffffff7g11/7g23/e",
  "g24/eg124/7effffbbfffffefffffff7fffbffff7ffffffaffffbfffff7g12/bfffffeg25/3g12/ef6ffff",
  "fefffff7fff7feff77g22/76g11/7fffffff7fffffffff6g47/6ffeg17/efffffff37fbg27/6ffeg249/77",
  "bfffffeffffffffbffbg11/eg11/effffffffbfbg15/7g30/7g11/77ffffffff7f7g22/7f7g46/7g233/7g",
  "16/bg11/bffbg20/bffbfff7fbffffffff7g16/b37g141/bbg20/bffbfffffffeeg34/bffbffafffffff"]

/-- Packed bitset 24 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask24 : Nat := sunMask% [
  "fff9fafff7fafffd6cff7feeff77eefff37fffffffff737eff7f5cffffffff33fffff9cfffffffff75g11/",
  "9cfff37g11/ddffff5ccfff7ffff7fccg14/75g12/ccfffdg11/ddfffffffff7g14/eg29/cffffffffafff",
  "fffffbffeffdg29/dg11/eg11/dffeg119/b9ffffe5fcfff7fcff2ffcff2ffag14/effeg11/afffffdffff",
  "fag21/9ffff33ffffag113/afdfffefffffffefffbfcg15/ag19/cfffbg29/efefffffcfffafeg11/7efff",
  "f7ffffffef7efffffff7eff7ffffffffef76ffef7fffef77g17/6ffeffffffffeffef77g12/bdfffbfd9ff",
  "fdfffffffffb3bfffffbfbfff9fffffffffbbg11/bbf9ffff7bg19/bffddfbffdffbbbg11/9fffff57ffff",
  "f7ffffbffffff7ffff9fffff3fffffffff7f5g23/dg11/9g125/ddbg14/7ffdf7f3fbfff3fbffffffff73d",
  "9fb7f5g27/7ffdfffffffbf9fdff33fffbbffffff9dbfff9d9fffdfcfffffff7fffafffb7g10/bdcg16/59",
  "fffd5cg11/dg13/3fbfffbffffffafffffafefffff7fff3feff76feg20/76ffff7fffff73fffffff7fffff",
  "ffff6g23/bfffffefdfffeffcffffffff6ffcfbfffeffffffff6ffefff3fff37f5dg15/bdcffffffffeffe",
  "g134/bg12/76effffffff2beaffff7affb3fbg22/7bffffeag19/bfbeeffffeffbabg11/37bfff76efffff",
  "ffbbbeaffffffff33fag10/eefff7ebffbbg16/77fffffffffbg12/bbfffffdffffedcffff57fff6f6ff7f",
  "7eefff77ffffdg10/6f4ffff5cef777dffffdefffffffff67g10/edceff67dg15/efdcffff7fffffdeff6f",
  "fffff77fff7ffdg10/5efff5feff77ffffff5cfffffffff5g16/77ffffedg113/dffffb5g16/bg11/bffbf",
  "fffffff7ffff7f5ffffbffbf7f7g10/7g16/b37fffbfdg119/ddeg10/eeffbfeffffffag11/affbffffffd",
  "ceffbfdbg15/dg18/efffffff"]

/-- Packed bitset 25 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask25 : Nat := sunMask% [
  "fffffbg11/dg44/bfffffffdg23/dg17/dffff5ddfff7g22/7g13/ddg15/ddfffffffff7g44/dg17/bffff",
  "fdg53/dg129/5fdfff7fdffffffff7ffbg63/dffff3fffffbg115/dg113/7fffff7ffffffff7ffffffff7g",
  "14/7fffff7g56/dfffbfd9fffdg10/3ffffffffbg26/bbg30/ddffffffffbbg11/9fffff5g18/7g10/bfff",
  "ffffff7g25/dg138/dbg29/bg10/ddffffdg27/7ffdfffffffffdfdfffffffbbg12/ddffffdg17/bg35/dd",
  "g32/bffffffbfffffbg16/77g22/77g10/73fffffff7fffffffff7g23/bfffffffdg40/7g196/3ffbfffff",
  "bg29/bg38/bbg11/37bg13/bbffbffffffff3ffbg17/bffbbg16/7g23/bbg11/dfffff5g17/7g23/5fff77",
  "7fffffdg10/77g11/dg30/7fffffffff7ffffff77fff7g18/5ffff77ffffff7g10/5g16/7g125/b5g28/bf",
  "fbffffffff7ffffffdfffffffff7f7g10/7g17/3g126/dg16/bffffffffbg11/bfffffffffdffffbffbg15",
  "/dg26/"]

/-- Packed bitset 26 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask26 : Nat := sunMask% [
  "fffdfafff7ffffff6effffeefff7fffff77g10/77fffff7effffffffb7fffffdcg10/5g11/dcfffb7g11/d",
  "dg10/7ffffffccg28/eefffdg11/ddg24/eg29/dffffffffbg14/dg41/eg14/eg120/dfffffdfdfff7g10/",
  "7g32/afffffdg27/dffff37ffffag113/ag13/efffffcg15/ag19/cfffbg29/efefffffcg18/effff7ffff",
  "ffff7ffffffff7eg13/7effef7fffeg20/effeffffffffeffef7g18/bffdfffdg10/7ffffffffbfffdffff",
  "fffffbbg11/bfffffff7g20/bffddfbffdffbbg12/dfffff57fffff7g11/7ffffdg15/7f5g23/dg11/dg23",
  "3/dfbfffffdfffdfcfffffff7fffbffff7g30/9fffdg13/dg13/3fffffbffffffefffffffefffff7fff7fe",
  "ff77g22/76g11/7fffffff7fffffffff6g29/efdffffffdffffffff6ffeg17/efffffff37f7g27/effeg13",
  "4/bg12/7feffffffff3ffbfffffbffbffbg23/bg25/bfffefffffffbag12/77bfff7fefffffffbbffbffff",
  "ffffbffag11/effffffffbg17/7g23/bffffffdg11/57fffefeff7f7fffff7fffffdg10/6f6ffff5ceffff",
  "fffffdg22/edceffe7dg23/7fffffffff7ffffff77g17/7ffff7ffff77ffffff5g10/7g143/7g16/bg11/b",
  "ffbg13/7ffffffbffbfff7g10/7g16/b37g142/bg20/bffbg11/bffbg34/efffffff"]

/-- Packed bitset 27 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask27 : Nat := sunMask% [
  "fffbfbg21/7g17/37g15/b3fffff9dg10/5g11/9dg16/ddg10/7g36/eg16/ddg54/dg17/bfffffdg56/eg1",
  "20/bffffedfcfff7g10/7g32/eg33/9ffff33ffffag119/eg29/ag23/bg29/eg11/ag14/effff7g17/7eg1",
  "3/7effef7fffeg23/effffffffeffef7g14/dfffbff9fffdg10/7ffffffffbg14/bg11/bfffffff7g23/dd",
  "ffffffffbg12/9fffff5g18/7g10/3fffffffff7f5g23/dg11/bg125/ddbg23/bfffbfbffffffff73d9fb7",
  "f7g27/7ffdfffffffbf9fdfffffffbbffffff9dbfff9dffffdfcg11/bfffbg13/dg17/9fffddg12/dg13/b",
  "fbfffbffffffafffffbfefffff7ffffffff77g22/76g11/3fffffff7fffffffff6g23/bfffffefdfffeg16",
  "/bg12/eg10/37f7g16/bg10/eg152/effffffff3ffbfffffag29/bg25/bfbfefffffffbabg11/37bfffffe",
  "fffffffbbffbffffffffbffag10/eefff7fbffbbg16/77fffffffffbg12/bbfffffdffffedfffff5g11/7f",
  "ffff7g16/effffff5feg20/77g10/edfeff67g16/efdcffff7fffffffff7ffffff77g17/7efff5feff77ff",
  "ffff5g10/5g17/7g125/7g28/bffbg25/7f7g10/7g17/37g142/bg20/bg14/bffbg42/"]

/-- Packed bitset 28 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask28 : Nat := sunMask% [
  "fffffbfffffbg32/7f7g15/3fffffffdfffffffff7g13/dfff3g13/dffffffefff7ffffffccg28/ceg15/d",
  "dfffffffff7g44/cffffffffaffffffffbfffffdg29/dg11/eg14/eg119/bffffffdfefff7g10/2ffag14/",
  "effeg11/ag11/ag26/33g118/ag13/efffffcg15/ag23/bg29/efefffffeg18/effff7ffffffef7effffff",
  "f7eg11/ef76ffef7fffeff7g17/6ffeffffffffeffef77g17/bff9fffdg10/3bfffffbfbfffdg22/bbf9g2",
  "8/ddffffdg16/9fffff57fffff7g11/7ffffdg15/7f5g23/dg11/9g235/bffffdffffdfefffffff7fffaff",
  "fb7g11/deg16/7bfffdfeg38/efffffffeg11/eff76g22/77g11/7fffffff7fffffffff6g29/efdffffffd",
  "g11/efbfffeg15/3g23/bfeffffffffeffeg147/7feffffffff3bfbfffffag29/bfffffbg21/bfeg21/37b",
  "fffffefffffffbbbfbffffffffbffag11/efffffbffbbg16/7g36/ddffff57ffffffff7f7fffff77ffffdg",
  "10/7f5ffff5ffff77dffffdg10/77g11/ddffff7dg18/cffff7fffffffff6ffffff77g17/5efff5ffff77f",
  "fffffdcfffffffff5g17/7g124/b7g16/bg11/bffbg13/7f7ffffbffbf7f7g10/7g17/b7g125/dfeg10/ee",
  "ffbffffffffbg11/afffffffffdfeffbfdbg34/efffffff"]

/-- Packed bitset 29 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask29 : Nat := sunMask% [
  "ffbf7fffbf7ffdff7g11/7fffff7fffffffff3ffffd7f7ffdffffff3g11/3fffff3g10/dbffffd3g11/ad6",
  "ffffdfffbf73fffff6ff2ff2fffafbfff27fffe372fffafaff8fdaffd7ffffffdafff25fff3353ffffffff",
  "fadaff227g10/bfbffffffffcg11/aafafffbfbfffag16/8ffaffdbfbfffffeffffffffbbfbfffbfbffdff",
  "fffcefafffffffffbdfffff5fff5g11/7g13/7ffffbffff5fffffdfdffffb7fffff5fffff7g11/5fffdbg1",
  "7/bdffffbdfffff7g10/a7ffffb7ffffacffffag12/cg16/35ffff35ffff3dffffbfffff37g10/eefffff7",
  "7ffff76ffffffffefeefff667fff75fffee66ffffffffcffeg10/56fff666fffffffff77fffeeeeffc66eg",
  "23/efffffeg23/bg11/efffffbfffffefffffbg17/afffffeg11/7fffff7ffcff7ffdg12/6f7fff6ffffef",
  "f7ff46ffffeg23/57g11/effff77g17/bfbffff57g10/7fffff73ffffdffff777fff7f7g11/bfffffffff3",
  "57ffff73ffff5g12/bg125/2ff4ff2ffdfffff6ffffffff7g11/2ff4g11/dffbfffffafffff2fffff3ffff",
  "fbffefffff4ffag117/edg11/43ff9fffff32effff667fffffffffbebfffaf3fffffffff3f3ffff43fff26",
  "bff5f77fff3fbg21/af2fffbfaff5fffffdff6ff66fefffafbfff2ffff63f2g14/d3fffffff7fff2ffff53",
  "f3fff3fbffdbg17/ee6ffffffff1f7fff9g23/6fe6g22/eaffffffff17f3fff7fbfffffffff66g21/7f76g",
  "16/67fff77fff6666ff77ffffefcffff77fffff46g10/dg15/777g10/bfbfffb72ffaf72ffffffffa26fff",
  "fff3fff27ffffff3ffa2f2fffffffff7f3g10/76ffbff3fffffbffffeefff6feg15/b77ffaffbg17/7ffff",
  "7fffffffffefffffbfebfffbfbfffffbffffffffbbf3fffb7fffebebg16/d2fffbdaff3ff3ff9ffeff3fea",
  "fff2e3ffffcfffffffff16f2ff9fdaffd7ffffffc2fff2e2ff37d7fffffbffdecaff5aeafffffffffefeff",
  "ffdfffcf46ffdff6ffe666ffff67fff64fffffffffc6f7ffcfcfffd777fffffeffff66ffdf5ffff7ffffce",
  "fefff77g124/b7fffffffffbffffffbeffff37ffff3ffff6fffff27ffffafeffffbffffff6fffffefff33f",
  "fffff7ffffbffffa36g125/dg12/6fffafafff26bfffffffff36ffff2f2ffffeefff373fffffffff2c2fff",
  "ffffff35bffffdbfff66bfffffff"]

/-- Packed bitset 30 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask30 : Nat := sunMask% [
  "g10/7g23/7fffffffff3g17/7g17/3g40/bff3g15/bfbfff3fffffbfbg15/7fffffffbfffbffff73f3g14/",
  "3bg22/dg11/bbfbfffbg29/bfbg56/5g11/7g36/bg53/bg89/7g43/7fff7g16/dg14/7g27/7g103/bg23/7",
  "fffff7g15/7f7fff7fffffff7ff77g28/d7g35/bfbfffff7g17/3fffffffff7f7fff7f7g11/bfffffffffb",
  "fffffff3g17/bg125/bg14/7ffffffff7g11/3g17/bg11/bg20/5ffbg140/33fffff7f7fffffffffbfffff",
  "bg11/7f3g17/7g38/5g11/7g17/7ff3g23/7ffffffffdff3g71/7g33/7g40/7ff7g17/7fff7ffff77f7ff7",
  "7g11/7g34/77g19/7fffff3fffffffff7fffffff3g27/7f3g51/bf7ffbffbg17/7g27/bfbfffffbfffffff",
  "fbbf3g33/bfbff3ff3ffffffff3ffbfffff3g14/bfffffdffffff7g11/bfbff37f7g14/5bfbg23/7fffff7",
  "fff7fffffff7fff7g11/7g11/7g35/7g125/bg17/bg11/3ffff7fffff3g12/bg181/bfffbfbfffffffffbf",
  "ffffbg11/bfbfffffffffbfbg17/bfffffbfffffff"]

/-- Packed bitset 31 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask31 : Nat := sunMask% [
  "g10/7g23/7fffffffff3fffff7f7fffffffff3g17/7g17/3g18/dfffff77fffff6g15/67g10/efeffffdg1",
  "1/dffffedffff77g10/efeff7eg34/eafffffbg29/bg35/eg18/5g15/7g13/7fffffffff7g12/b7fffff5g",
  "46/bdfffff7g10/eg17/eg53/7g139/eg53/bg17/afffffeg23/7g17/7fff7fffffff7ff76ffffeg36/eff",
  "ff77g17/bfbffffd7g17/3ffffdffff7f7fff7f7g11/bfffffffffbdg24/bg125/7fffff7ffffffff7ffff",
  "ffff7g11/7g184/dfffffffff7afffffff7fffffffffbfbfffeg13/3ffffdffffeg55/eff66g11/6g23/7f",
  "ffffff7fffeffff77g96/eeffffffff77g150/77fffffffff27ffffff7fff67g24/7g11/eg17/efffffeg1",
  "5/b77g23/7ffff7g15/bffffffbfbfffffbg23/bg21/bfffffff7ffffffff3ffffffff7g14/b7f7fffffff",
  "ff7fffffff7ffffffff77g16/7g26/7fffffffff6ffffff67g17/7ffffeffff77g17/7g10/efffff7g125/",
  "b7g16/beg10/3g10/bg12/bffffff7fffffefff77g144/dg12/efffbfffffbfbfffffffffbeffffbffffff",
  "eg16/bcbg17/bfffffbfffffff"]

/-- Packed bitset 32 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask32 : Nat := sunMask% [
  "555fff6f7ff6f45ff4475ff4fffffe645ff5ffffff6f7ff6cfdffcccfffc445fffcfdfff445ffcffffff44",
  "fffff55ff4445ffdefffff55ffffdcfffc46fff4c5fff45ffffcccfffdd5fff766fff64ffff4ccfffcffff",
  "ffcffffc44fffcf7fff744fff444fffc44ffffeffffcf5dfffc4cf65cccff5c5eff5cfcf6fc4cfe5d5ff75",
  "f6ef6fcfcf65ccfffdc4cff5dfcf65dfcff5ffff77cfcff7c4cf67f5df75efffef777fff676f7fffeffeff",
  "ffff6f6f7eg12/676f766fef76effffe777f776fef76776ff67f7ff7f76ff66f6f766f7f77effffeddffff",
  "cccffceefffecdcffccfcfeccccfecddfffdfeefeecfcfecccffeceeefefcfcfececcffcffffffeecffddc",
  "cfecdddffdefffec5f7fff4d4f75ffffff4d4ff44f5f7d4cdff4ddff7d6e6ff64f4f7fcffffc4cfffc4f4f",
  "7fcddffc7f7f774c4ff44c5f764c5ff7effffc555fff445ff4444ff4f77ff7ffffff4f4fe6f7ff77ffffff",
  "4f4f64ccffec444f644f4f64ccfffc777f77dddffd6e6f66557f75efffec555fff446ff4ccdffe555ff5ff",
  "5ffcffffffd5fff5666fffefcffceefffeffffff5fcff5444ff4ffffff444ff444fff4f45ffdeffffc5d5f",
  "ff5c4f654c4ff4ffffff6fef6ecdcfecdfffff6f6f664f5f66ccffec4c4f644fff6f4c4ff47f7f77cc4ff4",
  "4c4f64g11/d775fffe66ff6667ff665cff66f4ffc64fff4f5fff5666ff6efcffeeffffc644ff4ff5ff7655",
  "ff477fff766fff4644ff4fcdffdeffffc555ffff66f66ffffff676ffe5f5f7d446fefd5ff75eeefee5f5f7",
  "ffcffec445f646f7ff6ffffff777ff74f4ff444cf644f5f65ffffecff7fff777f77ddcffe654ff7ff4f6e4",
  "44feff5ff77efefee4f4f6eccfffe644f76g12/777ff75d5ff7555f77455f6fffffee555fff766fff4c4ff",
  "ffdcfff4f4f7f464fffffffffe6ef7fcf4f7fdcffff445f7g14/77f7f444fffff4f7f445f7feffffff5dff",
  "f45cf6c55cffc67cffc4fcf6cc5cfecd5ff7f77ef6e4fcf6dcfffecc5df6c5fdf7d4fcffc77ff7f6fcffcc",
  "5efecg11/d55dfff77ff777ffff7fddffd5fdf7d55dff5d7ff75ffffffffdff5ddfffdg12/55dff5ffffff",
  "55dff555df7d55df75fffffd5d5fffffffff4c4ff44d4ff4cfcfec4cffe4dffff56e6f6ecf5f65ffffff4c",
  "cf64cfcfec4cfff47fff77ffffff4c4f6f4c5f65efffec77ffff46cf7fc6cff447cff46fef6e46cfe4dfff",
  "7566ef66cfcf66feffef4fcf64ffffff46cff677ff7756cff446dfef4fdf65efffecffdffffecfeceecffe",
  "efcffcffdfffeecfecfffffdefefefefcfecffffffeecfecffdfecg13/ecffdeecfeceeffedefffecd55ff",
  "ff7cff44d4ff44d4ffccfcffc4f6ff4ddfffd676f764f4f75cdfffd454f746f6f76f77ffef77f77454ff44",
  "5ff74455f75fffffcdfffffdffffdffffffcffffeefffeeecfffeddfffdeeffeeffffffccffecceffeceff",
  "feceeg10/ccfffcefffecccffedefffec5d5fff5d5f754c4ff46f6ff66f6fee4c4fe4ddff756e7f665f5f7",
  "5fcffee4c5f744f4f64fe4ff47f7f776e6ff64c4f6cccdfffefffec555fff445ff5444fff454ff5cf4ffd5",
  "55ffdd5fff566eff75f5ff5ccfffd444ffdcfcfffc44ff57f7ff7444ff544fff5447ff7effffff55ffff44",
  "ff4fffffff54ff5ffcffcf54ff4f5fff5ffffffff6ff6fcfffff44ff4ff4ff4f44ff4f77ffff44ff4f44ff",
  "cf45ff5fffffc555fff444f65666fff45fff54fcf6d444fe5d5ff75666f674fff65eeffef544f655f4f655",
  "55ff5ffffff444ff7544f65ccdfedefffed"]

/-- Packed bitset 33 in the quad geo2r09neg x certificate. -/
noncomputable def certificateQuadGeo2R09NegXMask33 : Nat := sunMask% [
  "555fff6f7ff6f45ff4475ff4fffffe645ff5ffffff6f7ff6cfdffcccfffc445fffcfdfff445ffcffffff44",
  "fffff55ff4445ffdefffff55ffffdcfffc46fff445fff45ffffcccfffdd5fff766fff64ffff4ccfffcffff",
  "ffcffffc44fffcf7fff744fff444fffc44ffffeffffcf5dfffc4cf65c4cff5c5eff5cfcf6fc4cfe5d5ff75",
  "f6ef6fcfcf65ccfffdc4cff5dfcf65dfcff5ffff77cfcff7c4cf67f5df75efffef777fff676f7fffeffeff",
  "ffff6f6f7eg12/676f766f6f76effffe777f776f6f76776ff67f7f77f76ff66f6f76677f77effffeddffff",
  "cccffceefffecdcffccfcfeccccfecddfffdfeefeecfcfecccffeceeefefcfcfececcffcffffffeecffddc",
  "cfecdddffdefffec5f7fff4d4f75ffffff4d4ff44f5f7d4c5ff4ddff756e6ff64f4f7fcffffc4cfffc4f4f",
  "7fcddffc7f7f774c4ff44c5f764c5ff7effffc555fff445ff4444ff4f77ff7ffffff4f4fe6f7ff77ffffff",
  "4f4f64ccffec444f644f4f64ccfffc777f77dddffd666f66557f75efffec555fff446ff4ccdffe555ff5ff",
  "5ffcffffffd5fff5666fffefcffceefffeffffff5f4ff5444ff4ffffff444ff444fff4f45ffdeffffc5d5f",
  "ff5c4f654c4ff4ffffff6f6f6ecdcfecdfffff6f6f664f5f66ccffec4c4f644fff6f4c4ff47f7f774c4ff4",
  "4c4f64g11/d775fff666ff6667ff6654ff66f4ffc64fff4f5fff5666ff6efcffeeffffc644ff4ff5ff7655",
  "ff477fff766fff4644ff4fcdffdeffffc555ffff66f66ffffff676ff65f5f7d446fefd5ff75eeefee5f5f7",
  "ffcffec445f646f7ff6ffffff777ff74f4ff4444f644f5f65ffffec777fff777f77ddcffe654ff7ff4f6e4",
  "44feff5ff77efefee4f4f6eccfffe644f76g12/777ff7555ff7555f77455f6fffffee555fff766fff444ff",
  "ffdcfff4f4f7f464fffffffff666f7f4f4f7fdcffff445f7g14/77f7f444fffff4f7f445f7feffffff5dff",
  "f45cf6c55cffc67cffc4fcf6c45cfecd5ff7f77ef6e4fcf6dcfffec45df6c5fdf7d4fcffc77ff7f6fcffc4",
  "5ef6cg11/d55dfff77ff7777fff7fddffd5fdf7d55dff5d7ff75ffffffffdff5ddfffdg12/55dff5ffffff",
  "55dff555df7d55df75fffffd5d5fffffffff4c4ff44d4ff4cfcfec4cffe4dffff56e6f6e4f5f65ffffff4c",
  "4f64cfcfec4cfff47f7f77ffffff4c4f6f4c5f65efffec77ffff46cf7f46cff447cff46fef6e46cfe4d7ff",
  "7566ef664fcf66feffef4fcf64ffffff46cff677ff7756cff446df6f4fdf65efffecffdffffecfeceecffe",
  "efcffcffdfffeecfecfffffdefefefefcfecffffffeecfecffdfecg13/ecffdeecfeceeffedefffec555ff",
  "ff74f74454ff4454ff4cfcffc4f6ff4ddfffd676f764f4f75cdfffd454f746f6f76f77ffef77f77454ff44",
  "5ff74455f75fffffcdfffffdffffdffffffcffffeefffeeecfffeddfffdeeffeeffffffccffecceffeceff",
  "feceeg10/ccfffcefffecccffedefffec5d5fff5d5f754c4ff46f6ff66f6f6e4c4fe4ddff756e7f665f5f7",
  "5fcffee4c5f744f4f64fe4ff47f7f776e6ff64c4f6cccdfffefffec555fff445ff5444fff454ff54f4ffd5",
  "55ff5d5fff5666ff75f5ff5ccfffd444ffdcfcfff444ff5777ff7444ff544fff5447ff7effffff55ffff44",
  "ff4fffffff54ff5ffcffcf54ff4f5fff5ffffffff6ff6fcfffff44ff4ff4ff4f44ff4f77ffff44ff4f44ff",
  "cf45ff5fffffc555fff444f65666fff45fff54f4f6d444fe5d5ff75666f674fff65eeffef544f655f4f655",
  "55ff5ffffff444ff7544f65ccdfedefffed"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R09NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R09NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R09NegXMask2
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R09NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R09NegXMask4
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R09NegXMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R09NegXMask6
private noncomputable def m9 : Nat := certificateQuadGeo2R09NegXMask7
private noncomputable def m10 : Nat := certificateQuadGeo2R09NegXMask8
private noncomputable def m11 : Nat := certificateQuadGeo2R09NegXMask9
private noncomputable def m12 : Nat := certificateQuadGeo2R09NegXMask10
private noncomputable def m13 : Nat := certificateQuadGeo2R09NegXMask11
private noncomputable def m14 : Nat := certificateQuadGeo2R09NegXMask12
private noncomputable def m15 : Nat := certificateQuadGeo2R09NegXMask13
private noncomputable def m16 : Nat := certificateQuadGeo2R09NegXMask14
private noncomputable def m17 : Nat := (sunMask% ["g2592/"])
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := certificateQuadGeo2R09NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo2R09NegXMask16
private noncomputable def m20 : Nat := certificateQuadGeo2R09NegXMask17
private noncomputable def m21 : Nat := certificateQuadGeo2R09NegXMask18
private noncomputable def m22 : Nat := certificateQuadGeo2R09NegXMask19
private noncomputable def m23 : Nat := certificateQuadGeo2R09NegXMask20
private noncomputable def m24 : Nat := certificateQuadGeo2R09NegXMask21
private noncomputable def m25 : Nat := certificateQuadGeo2R09NegXMask22
private noncomputable def m26 : Nat := (sunMask% ["g2592/"])
private noncomputable def m27 : Nat := (sunMask% ["g2592/"])
private noncomputable def m28 : Nat := certificateQuadGeo2R09NegXMask23
private noncomputable def m29 : Nat := (sunMask% ["g2592/"])
private noncomputable def m30 : Nat := certificateQuadGeo2R09NegXMask24
private noncomputable def m31 : Nat := certificateQuadGeo2R09NegXMask25
private noncomputable def m32 : Nat := certificateQuadGeo2R09NegXMask26
private noncomputable def m33 : Nat := certificateQuadGeo2R09NegXMask27
private noncomputable def m34 : Nat := certificateQuadGeo2R09NegXMask28
private noncomputable def m35 : Nat := certificateQuadGeo2R09NegXMask29
private noncomputable def m36 : Nat := certificateQuadGeo2R09NegXMask30
private noncomputable def m37 : Nat := (sunMask% ["g2592/"])
private noncomputable def m38 : Nat := certificateQuadGeo2R09NegXMask31
private noncomputable def m39 : Nat := (sunMask% ["g2592/"])
private noncomputable def m40 : Nat := certificateQuadGeo2R09NegXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo2R09NegXMask33
private noncomputable def m41 : Nat := (sunMask% ["g2592/"])
private noncomputable def m42 : Nat := (sunMask% ["g2592/"])
private noncomputable def m43 : Nat := (sunMask% ["g2592/"])
private noncomputable def m44 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [59095, 22233, 169386, 16872, 24000, 86, 16990, 64946, 44169, 25152, 22656, 16929, 404, 25063,
    68326, 16966, 170026, 65785, 6919, 44210, 68977, 17293, 86153, 22352, 50823, 40263, 220833,
    22635, 25266, 17515, 34210, 141242, 72773, 164083, 140295, 163666, 50760, 40485, 7510, 167807,
    201950, 98942, 51011, 120624, 40953, 44824, 7625, 22546, 113163, 79600, 18192, 134427, 120789,
    170075, 100172, 173970, 183030, 25396, 65843, 17988, 68455, 808, 80826, 247467, 45251, 96222,
    1367, 125066, 180161, 31936, 28186, 164155, 95922, 170143, 40320, 60759, 91807, 170111,
    188306, 66278, 44957, 91854, 1285, 167868, 18111, 117585, 840, 23209, 154603, 41153, 81055,
    68054, 23239, 22836, 2677, 81482, 25914, 134162, 69051, 89701, 187335, 65894, 78752, 146791,
    207022, 30956, 86221, 7902, 59695, 65055, 125001, 17570, 23257, 77140, 125450, 169413, 115325,
    137977, 51986, 1982, 98192, 146712, 162966, 8675, 1450, 34949, 51498, 23292, 45619, 101710,
    168461, 167909, 160362, 92143, 68359, 170284, 9186, 193479, 154636, 170236, 61011, 170342,
    32038, 60516, 105847, 170485, 163764, 170409, 136760, 151742, 3068, 216077, 35749, 87859,
    80038, 35787, 28220, 234536, 113459, 10449, 170559, 18829, 89951, 122152, 29754, 120928, 1500,
    51687, 81717, 8527, 45634, 170298, 25786, 113603, 169553, 97996, 69441, 80853, 213096, 121002,
    170323, 45865, 134282, 138539, 71201, 34802, 40648, 170362, 170380, 46073, 86453, 96475,
    129987, 77304, 73824, 152018, 136550, 134570, 147648, 120066, 3193, 136893, 165027, 71497,
    170527, 146975, 68653, 151226, 47539, 43722, 52965, 26271, 30129, 101855, 130230, 11456,
    35554, 54051, 35883, 164854, 180845, 11587, 74036, 18724, 87452, 130122, 35661, 122102, 53297,
    183592, 82552, 11682, 138595, 42063, 24494, 155438, 54314, 113961, 67101, 121708, 150295,
    174596, 222651, 35327, 3716, 138019, 73330, 127833, 164549, 45893, 140432, 99370, 160351,
    118478, 26083, 66829, 170733, 170739, 61574, 247480, 9927, 46135, 154698, 130010, 77342,
    109277, 170677, 81239, 84968, 69222, 92750, 100482, 42731, 180139, 11365, 24447, 248989,
    175901, 170611, 170757, 195438, 30189, 18744, 53268, 170636, 65269, 118847, 92498, 74117,
    173230, 162372, 79850, 29787, 141397, 167957, 32270, 81058, 73867, 118516, 142180, 135946,
    39983, 255947, 188903, 170831, 253182, 245181, 170832, 170853, 70827, 78129, 170879, 235721,
    197748, 74617, 62259, 109704, 170943, 138641, 141439, 190433, 35955, 54931, 71796, 31406,
    170959, 116232, 236749, 214968, 257681, 36260, 152501, 110055, 90367, 110114, 110137, 110148,
    207732, 171238, 36453, 181354, 171263, 215181, 13300, 74875, 233285, 150171, 69862, 185873,
    265373, 122757, 223698, 83401, 103641, 87522, 219559, 171304, 247091, 36654, 78167, 204365,
    152819, 116427, 212148, 230482, 96964, 262151, 143261, 171360, 226526, 93528, 228909, 171381,
    119464, 232475, 114009, 193342, 143382, 204436, 116674, 204504, 203570, 171452, 62630, 135293,
    139253, 55981, 261475, 42977, 171542, 137120, 21250, 158113, 43116, 171555, 221710, 122950,
    206135, 183935, 94061, 256232, 229188, 165929, 171605, 231485, 68746, 250605, 14378, 32934,
    233548, 177537, 37309, 14417, 104175, 171676, 211639, 123345, 259048, 171683, 75432, 171712,
    171728, 212903, 128235, 111168, 257364, 128270, 230062, 112680, 14866, 5807, 240168, 236125,
    161468, 233567, 107521, 189153, 177807, 117210, 14935, 171884, 48955, 6006, 57012, 6242,
    171997, 63154, 108488, 172012, 137514]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [63197, 104768, 252791, 94780, 137460, 111536, 233653, 104840, 205062, 233690, 94851, 172037,
    123983, 126450, 208418, 172111, 124042, 40731, 94958, 6500, 39527, 136502, 154046, 154055,
    246830, 63379, 247425, 238863, 27638, 98652, 94983, 255432, 98671, 49263, 172170, 49365,
    49471, 186811, 57710, 133044, 85942, 191778, 248574, 133124, 85435, 88986, 234744, 77789,
    172239, 213996, 196488, 172266, 234045, 180448, 186849, 226127, 182861, 172314, 89032, 83741,
    230267, 189009, 245709, 215542, 15913, 77842, 240829, 172332, 15953, 161840, 172361, 15986,
    58237, 233875, 97798, 172489, 95538, 133689, 163593, 201522, 169880, 151786, 58562, 172540,
    253309, 146409, 210766, 172560, 158319, 182178, 176238, 242210, 38371, 145361, 84136, 84157,
    167043, 196811, 145386, 50100, 85601, 150337, 22153, 76774, 38475, 42293, 154572, 238514]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [31744, 167724, 6860, 30879, 22267, 6834, 22488, 80674, 149853, 22498, 25148, 180707, 28393,
    50395, 78320, 22685, 77936, 64057, 25260, 79685, 95945, 167828, 33985, 28034, 7060, 80691,
    22529, 34006, 22463, 350, 70704, 127330, 207069, 22446, 28485, 106620, 50844, 137777, 174402,
    447, 29371, 31270, 59598, 200625, 33654, 44412, 100760, 151801, 207241, 96074, 72684, 59514,
    72731, 137772, 24269, 168415, 43927, 31409, 59352, 34396, 18026, 25706, 77128, 24292, 8432,
    38583, 192260, 114285, 91659, 98160, 129319, 60286, 41027, 89727, 59730, 31215, 1782, 33694,
    129375, 84450, 172792, 141380, 40059, 172845, 60618, 96199, 51097, 174484, 43480, 1045,
    125107, 45189, 29529, 24536, 81651, 120876, 1386, 81454, 100401, 163709, 42577, 174288,
    106685, 129607, 80891, 213144, 137477, 23427, 147592, 125332, 32049, 113638, 149371, 86610,
    20067, 172958, 137436, 9526, 92953, 140525, 100876, 108567, 35166, 175958, 11657, 118268,
    59644, 50539, 965, 72441, 173984, 25555, 1131, 917, 69058, 7487, 44836, 18925, 7213, 7228,
    66019, 26422, 1569, 33740, 203869, 1961, 91966, 66719, 206416, 99398, 61422, 207380, 175913,
    113870, 73500, 28136, 151847, 183053, 41250, 174639, 66795, 38828, 1740, 105893, 46572, 73823,
    45913, 121326, 120428, 218377, 19230, 203996, 164505, 183550, 51578, 121930, 121946, 76964,
    151522, 8612, 149892, 8975, 9869, 101102, 100459, 86671, 206870, 189613, 228026, 61679, 89910,
    31322, 10033, 47503, 192423, 61164, 32557, 35487, 167394, 96873, 10307, 113449, 174089, 54032,
    102888, 179264, 88181, 203741, 53251, 73673, 90789, 77418, 147835, 171318, 120193, 30349,
    212376, 249935, 171392, 147425, 119612, 97709, 21201, 14122, 116787, 143843, 165869, 111012,
    203262, 197937, 5866, 132180, 97134, 174837, 5967, 153794, 225504, 201097, 21661, 104932,
    141727, 99196, 213964, 240319, 15755, 15802, 140037, 154357, 150419, 233012, 172348, 174236,
    209273, 197431, 105606, 187133, 128575, 240237]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6785]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 167209, 100714, 22322, 27937, 38522, 25439, 140283, 34296, 69126, 59228, 91507, 99324,
    175030, 128752, 70633, 34126, 102182, 184641, 107587, 175856, 187419, 248440, 61857, 7026,
    78669, 38893, 979, 113180, 31480, 180814, 66312, 108038, 173756, 184753, 174271, 51623,
    129690, 52747, 93238, 113664, 181644, 236865, 94878, 249797, 83786, 49744, 227934, 259464,
    255839]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [31430, 163991, 100714, 44448, 27937, 17152, 86139, 38522, 59458, 163972, 59179, 140283, 60146,
    22318, 59228, 99324, 175030, 128752, 141097, 76862, 38559, 25439, 119799, 51195, 115172,
    96054, 100375, 175797, 175836, 175856, 92085, 187419, 86438, 9953, 175210, 60059, 45135,
    168803, 979, 91717, 113180, 60293, 84468, 31790, 31480, 175055, 34639, 190050, 156795, 180947,
    61509, 173756, 152161, 184753, 87717, 79952, 9332, 134704, 129933, 70388, 179208, 52747,
    77392, 183361, 35585, 98465, 156191, 176213]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6785]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [31744, 27, 40415, 6860, 22488, 149853, 127119, 59194, 7023, 77936, 172735, 38522, 86139, 50395,
    79685, 43927, 167828, 34006, 170044, 7026, 154589, 40869, 38559, 68345, 59352, 214727, 7317,
    141097, 59855, 28485, 151801, 44404, 105821, 96072, 8246, 17215, 8290, 128752, 24300, 168415,
    149982, 69126, 31480, 38583, 69058, 24277, 32005, 41031, 8432, 31351, 25445, 113585, 34126,
    25555, 50735, 44836, 68001, 213144, 102316, 118268, 164204, 45135, 7483, 81651, 168818,
    137820, 100401, 172854, 121946, 39103, 34869, 9526, 3984, 44999, 172812, 1031, 164219, 129375,
    91673, 73769, 1569, 46427, 180814, 156731, 113870, 2127, 183053, 79927, 52088, 155401, 164533,
    1744, 51771, 46572, 3015, 42618, 60475, 218377, 19846, 164505, 184775, 187419, 183780, 61061,
    156621, 86529, 41429, 82323, 172954, 10307, 61857, 11962, 173164, 85729, 173215, 93349, 70458,
    74349, 11657, 82599, 32741, 100198, 4113, 65942, 95898, 7777, 41150, 19591, 203869, 2030,
    66312, 42577, 28136, 32101, 113349, 150536, 38828, 172924, 25669, 45913, 40041, 121326,
    168037, 138378, 167936, 203996, 164591, 198216, 47315, 172830, 92573, 30005, 149892, 32049,
    118494, 117770, 100475, 120050, 93238, 52979, 85022, 71288, 96353, 69343, 173125, 173151,
    142220, 35093, 164845, 82444, 226615, 24738, 100876, 23120, 100885, 112426, 23580, 119071,
    32704, 53330, 226492, 142046, 88286, 10674, 29738, 122188, 4060, 42536, 62080, 145529, 92529,
    246347, 67407, 165801, 143770, 97709, 211476, 21201, 165833, 165869, 114054, 181644, 37229,
    236865, 242101, 123386, 48502, 224786, 180664, 117043, 5736, 219813, 166155, 211738, 104511,
    168199, 132255, 217977, 254444, 126311, 27601, 259578, 119153, 94641, 170005, 123838, 261742,
    168661, 205046, 94878, 243966, 21661, 247284, 154365, 173864, 221300, 76226, 156237, 49744,
    87198, 227934, 161965, 173610, 161970, 255272, 234330, 238251, 206827, 30768, 187133, 200062,
    218283, 176213, 255839, 38301, 256973, 105716, 173644, 38336, 187220, 145394, 16714]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [167724, 30879, 6834, 100714, 80674, 22322, 180707, 28393, 22498, 70633, 64057, 141687, 127330,
    25260, 29371, 72731, 127373, 22529, 200625, 207069, 22685, 114285, 72684, 99324, 50844,
    173692, 107587, 59228, 78669, 51097, 25203, 172792, 89727, 40544, 52764, 204072, 140525,
    200697, 174484, 59644, 43480, 1045, 72441, 29529, 24536, 184641, 18925, 33694, 66019, 25706,
    77128, 84450, 100760, 26422, 32086, 175913, 32430, 188331, 45943, 173756, 23427, 200180, 8612,
    147592, 45530, 134337, 172845, 51623, 61679, 78109, 31322, 61164, 174032, 52747, 248440,
    211280, 11439, 88181, 60618, 175958, 203741, 113664, 14122, 143843, 69964, 5866, 225504,
    174373, 124014, 216007, 174236, 263732, 128575]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [70274, 23965, 22212, 63929, 100714, 25026, 163996, 78568, 68439, 180707, 29385, 207061, 25079,
    31790, 430, 70633, 25261, 218953, 64991, 59375, 173950, 785, 137801, 31841, 60196, 60210,
    162932, 24201, 120835, 1078, 18323, 25203, 17918, 173699, 217095, 86333, 176668, 92321, 20474,
    28639, 70751, 86073, 25537, 174433, 96055, 40544, 10854, 18527, 164512, 134492, 77062, 178320,
    173756, 46017, 152161, 23427, 172845, 61716, 10029, 46214, 87879, 92682, 66461, 34881, 98208,
    20312, 125732, 88181, 109481, 176300, 74103, 73468, 46314, 12091, 98465, 202464, 123441,
    230683, 222234, 128284, 168266, 49658, 140998, 58050, 58722, 260077]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [167724, 39790, 25026, 6834, 100714, 180707, 44319, 76866, 70618, 78568, 140283, 31790, 25261,
    38489, 59228, 59458, 99324, 7385, 1078, 45191, 29528, 100760, 51362, 29704, 172794, 201846,
    22685, 38704, 45112, 25706, 188331, 68621, 8890, 46214, 204072, 147680, 34881, 125353, 12025,
    176300, 60196, 43480, 1045, 18323, 125107, 33694, 66019, 77128, 96054, 173699, 26422, 52441,
    192305, 9154, 121246, 41250, 173735, 185000, 25656, 19724, 108038, 45943, 46017, 152161,
    101724, 76964, 151522, 92676, 52747, 211280, 53012, 11486, 140525, 121078, 14122, 98465,
    252638, 202464, 5866, 186510, 205035, 195263, 70043, 15349, 33131, 176172, 175500, 58050,
    263116, 264791, 84050]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [70274, 197473, 23965, 100714, 31761, 22322, 70696, 167209, 25026, 163996, 141687, 72731, 22685,
    25260, 91507, 25079, 22498, 207069, 127373, 59375, 24201, 430, 127330, 78669, 70633, 86073,
    43480, 77129, 96055, 100760, 17959, 84508, 965, 28639, 192260, 18323, 118430, 174433, 25203,
    120876, 1961, 91966, 8758, 170213, 173013, 77062, 178320, 23427, 151522, 8612, 92321, 172845,
    96178, 138206, 87879, 66461, 102829, 174032, 52764, 204072, 96666, 20312, 88181, 140525,
    60618, 113664, 10588, 34942, 11751, 12091, 190248, 157509, 98465, 37195, 69964, 236908,
    153401, 234355, 41917, 76631]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31744, 167724, 27, 6860, 100714, 39790, 22267, 6834, 149853, 180707, 38522, 22488, 28393,
    59228, 44319, 86139, 77936, 64057, 59458, 38559, 167828, 50395, 79685, 22685, 34006, 72731,
    28485, 59514, 99324, 151801, 175797, 7385, 140283, 141097, 100760, 100375, 178388, 128752,
    44404, 95844, 175856, 174248, 168415, 89727, 31480, 114285, 81651, 96054, 24300, 27971,
    175855, 18925, 137820, 175836, 113585, 8290, 8432, 25555, 125107, 45189, 979, 98160, 7483,
    44836, 81454, 84468, 172794, 23336, 213144, 9526, 118268, 965, 1031, 38583, 45135, 168803,
    917, 24536, 115172, 33694, 25706, 77128, 23000, 32005, 32430, 183053, 188331, 52088, 66366,
    8529, 46572, 51780, 108038, 120428, 121946, 147592, 134337, 120050, 172958, 137436, 34869,
    167394, 96873, 10305, 11439, 173125, 11966, 85729, 85108, 12025, 112426, 11657, 174484, 68088,
    43480, 1045, 7213, 66019, 26422, 1569, 33740, 91966, 26007, 180814, 115185, 179484, 174288,
    28136, 142099, 2237, 41250, 173735, 185000, 19724, 45913, 45943, 106685, 180947, 108107,
    164591, 183550, 184753, 198216, 76964, 187419, 8612, 30005, 61061, 9332, 8975, 32049, 52747,
    70415, 35487, 79012, 211280, 71290, 66255, 69343, 61912, 142220, 164845, 82444, 11486, 32673,
    175958, 53223, 203741, 53251, 121078, 60653, 119071, 97709, 14103, 226535, 14122, 98465,
    252638, 165869, 140779, 241915, 114054, 111012, 181644, 176069, 118149, 67563, 5866, 97134,
    112709, 5967, 254444, 119152, 173412, 186510, 170005, 124014, 154365, 176172, 233012, 49744,
    159696, 58050, 146294, 258040, 173610, 255272, 30782, 187133, 141059, 218283, 176213, 38301,
    264791, 84050, 240237]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39821, 29349, 350, 22446, 22472, 163991, 31215, 31903, 59352, 22463, 78320, 31790, 200625,
    22529, 25260, 173692, 33626, 167308, 125015, 175030, 154614, 22318, 31430, 207069, 44708,
    146652, 28034, 1782, 29529, 60293, 18050, 127330, 51097, 173984, 91717, 129319, 100401, 8169,
    28922, 34639, 2858, 121326, 129607, 203996, 164505, 141380, 137477, 23427, 79952, 92321,
    31322, 10033, 32557, 77392, 11445, 102888, 35585, 21201, 30379, 143843, 260757, 243841,
    174236, 58251, 209273, 255839]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [63735, 29349, 163991, 31215, 78320, 214727, 59352, 31790, 7026, 31903, 146652, 40869, 33626,
    59953, 22318, 29528, 96072, 24277, 44708, 201846, 1078, 45112, 60293, 8169, 46017, 151522,
    79952, 183375, 70458, 164219, 25445, 100401, 51362, 192305, 9154, 182375, 68621, 25656,
    121326, 163736, 203996, 164505, 184775, 223594, 10033, 96619, 105904, 61871, 157461, 173215,
    134630, 74349, 176300, 21201, 98835, 216469, 175219, 168199, 6383, 156237, 172348, 87198,
    58251, 145167, 206827, 156262, 255839, 202918]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [39821, 63832, 63735, 29349, 77901, 22472, 350, 31903, 78320, 7026, 31790, 200625, 125015,
    207069, 33626, 31430, 29371, 59615, 44708, 167308, 154614, 146652, 28034, 1078, 29529, 59656,
    18050, 79952, 159827, 157461, 119191, 51097, 24153, 96411, 91659, 8169, 28922, 192305, 34639,
    9154, 2858, 182375, 98007, 138109, 164507, 87717, 92321, 10033, 96619, 106087, 11445, 179268,
    35585, 195073, 134630, 176300, 98835, 216469, 168579, 6383, 252193, 174236, 58251, 156262,
    202918]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [22322, 31215, 59352, 78320, 7026, 22529, 200625, 127330, 25260, 173692, 50844, 167308, 29529,
    84450, 207069, 51097, 173984, 129319, 100401, 96072, 92085, 129607, 34126, 44999, 25445,
    120876, 51362, 150536, 176438, 125126, 121326, 203996, 164505, 51578, 80891, 23427, 125332,
    92321, 172845, 61679, 89910, 31322, 10033, 61857, 102888, 179268, 70458, 21201, 143843,
    175219, 168199, 263809, 94878, 172348, 174236, 209273, 98739, 149043, 128575, 255839]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [6785]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [6785]
private theorem eq18 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [167724, 16834, 100714, 39776, 28408, 63917, 141097, 7026, 17285, 28886, 70618, 44319, 44442,
    40431, 16964, 65785, 76866, 180707, 7003, 50395, 79685, 40499, 28440, 167828, 40869, 44364,
    33626, 29460, 17247, 17322, 41055, 188733, 7510, 208759, 99324, 22546, 31790, 44608, 115172,
    137820, 40953, 155314, 214727, 29528, 180729, 72769, 59598, 28473, 70946, 179186, 34028,
    106536, 51462, 25336, 173980, 50556, 155776, 164172, 168415, 8188, 180761, 65942, 41150,
    41017, 44708, 60196, 1078, 43821, 69051, 164243, 201846, 965, 168803, 112342, 134162, 113585,
    68088, 120789, 24153, 25555, 81651, 168818, 96054, 51320, 8290, 29704, 59904, 8432, 1045,
    100153, 125066, 78752, 81055, 24300, 18235, 164137, 66019, 134077, 151686, 8350, 31480, 40544,
    180745, 1031, 23198, 7228, 120389, 1423, 66663, 168461, 121270, 180873, 180895, 142099, 80853,
    45802, 149353, 163736, 78823, 34949, 180863, 146433, 81717, 212128, 8775, 175578, 169894,
    42577, 64401, 164433, 183053, 45808, 68621, 25656, 121002, 170449, 160351, 152161, 198216,
    84968, 96619, 10063, 66461, 105966, 92450, 108981, 30084, 130293, 30137, 182289, 157086,
    64531, 248999, 100857, 134801, 157381, 60673, 125099, 103020, 203486, 157230, 162326, 127774,
    137992, 60854, 23292, 45667, 10854, 137843, 113341, 45681, 151847, 182375, 60983, 217341,
    180947, 195358, 60504, 19230, 46017, 164507, 121930, 158550, 170485, 173772, 73371, 30005,
    9332, 42670, 9824, 81197, 178437, 172934, 9929, 52633, 112480, 96528, 147896, 170507, 179212,
    77350, 54368, 134570, 46214, 187944, 157298, 47503, 136893, 35770, 176284, 172954, 178369,
    10109, 195421, 10164, 47086, 3770, 106051, 3321, 175308, 190267, 46264, 3808, 121477, 136917,
    170534, 47157, 160097, 184065, 52944, 96834, 164820, 52989, 242802, 40139, 54011, 142220,
    82444, 159827, 122043, 93303, 157461, 185352, 93328, 125374, 10503, 86773, 12025, 53268,
    176300, 149284, 164512, 173015, 9154, 180934, 108038, 217316, 155240, 180816, 8612, 47315,
    73547, 61061, 109091, 136760, 125666, 10914, 86610, 29253, 52596, 29839, 192562, 130010,
    32286, 69297, 200955, 26189, 92682, 129649, 69324, 26197, 42483, 46229, 41311, 214750, 180972,
    69589, 35065, 125353, 71290, 173125, 61912, 106001, 20375, 179268, 54095, 149463, 30206,
    118821, 70466, 31088, 183592, 28607, 74103, 96248, 187419, 9869, 115690, 129948, 66478, 93246,
    99580, 19380, 226615, 157368, 12096, 82675, 237287, 187970, 220639, 103169, 181045, 253182,
    198951, 176949, 228241, 235846, 54724, 231335, 198989, 170911, 236356, 152254, 106818, 85204,
    116015, 74606, 235871, 109704, 82786, 180212, 4303, 116183, 181094, 85241, 82863, 204224,
    190487, 190496, 136417, 214910, 254301, 181158, 181189, 165248, 249444, 12802, 109957, 71857,
    27137, 214945, 116232, 110016, 42813, 130802, 209937, 146592, 55358, 181276, 223664, 260903,
    255677, 181308, 126064, 110137, 62369, 62402, 217648, 181354, 165508, 83318, 246562, 217786,
    218784, 237367, 173235, 171381, 131146, 93536, 226350, 173273, 220765, 55787, 235990, 222868,
    160282, 5177, 110543, 36764, 212818, 236009, 116674, 183384, 181507, 135283, 251976, 259926,
    27361, 143523, 107869, 108360, 13930, 234137, 196040, 234178, 153178, 14046, 255392, 177482,
    262062, 207911, 108391, 169733, 143770, 97711, 211476, 14103, 255079, 98465, 174772, 43116,
    163572, 165869, 211544, 94020, 181580, 181593, 62668, 140779, 153249, 181609, 169994, 227192,
    94051, 131615, 202464, 169788, 261533, 114054, 104118]
private theorem eq19c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [217170, 149520, 243926, 80396, 131955, 151418, 62975, 219793, 191309, 48800, 217916, 153471,
    196258, 204914, 68502, 181670, 168579, 5866, 174821, 171868, 168199, 181715, 100024, 135486,
    148718, 97174, 75728, 104663, 148780, 166336, 57014, 182724, 68522, 173412, 172012, 263252,
    104754, 205035, 192967, 135547, 181763, 170005, 6383, 258622, 254477, 181800, 117416, 225361,
    181849, 41742, 181861, 126450, 237986, 194995, 199725, 181914, 33158, 124040, 240910, 166614,
    76213, 57983, 245709, 182012, 175500, 178102, 182021, 172361, 197684, 58032, 253285, 154414,
    163085, 37919, 182044, 173565, 182054, 245824, 30763, 39611, 231207, 158303, 16250, 221964,
    172471, 133634, 133689, 173608, 245717, 21918, 145167, 182140, 58434, 145168, 151786, 234057,
    30782, 156262, 236182, 58722, 89447, 38301, 240237]
private theorem eq19c450 : m19c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [31744, 59134, 63735, 169386, 39821, 63832, 29349, 137398, 64950, 44169, 44404, 64057, 50501,
    68977, 22472, 31903, 44214, 86139, 25261, 24071, 146635, 158479, 38522, 158450, 16929, 22656,
    29370, 7060, 59228, 40274, 78547, 28034, 50493, 38559, 150465, 22352, 163666, 140283, 170026,
    17176, 100383, 72731, 34136, 59611, 76862, 17152, 120522, 168416, 170107, 91417, 96411, 25218,
    50461, 146652, 86153, 983, 18917, 78606, 59514, 78568, 151017, 59458, 18192, 45135, 44836,
    8028, 134427, 38565, 25396, 17988, 917, 175855, 91807, 172772, 247467, 100172, 96001, 45112,
    22836, 45191, 91854, 98160, 1367, 77128, 25485, 86221, 170236, 29170, 66278, 2677, 38893,
    42401, 34563, 91659, 96222, 51362, 73090, 175055, 32430, 35327, 45865, 127833, 3032, 71201,
    189275, 213144, 87717, 79952, 35425, 66265, 60759, 170075, 50573, 33694, 1293, 84468, 23000,
    101710, 2872, 66366, 38795, 98007, 134282, 174643, 19724, 108107, 66387, 46044, 101724,
    105855, 149253, 76964, 92573, 32049, 77978, 107307, 183289, 79822, 46907, 194228, 86082,
    102444, 10144, 212515, 253380, 184317, 92477, 213285, 11456, 175903, 229110, 32673, 53251,
    11657, 95873, 51486, 183030, 72912, 45251, 158523, 1569, 45619, 51986, 127551, 61403, 65401,
    192305, 160362, 34639, 68359, 115185, 129872, 2169, 28136, 169553, 9186, 164549, 218377,
    138109, 60516, 170465, 197451, 183244, 170409, 178424, 115519, 114399, 86671, 230402, 47408,
    228026, 81834, 216077, 35749, 86703, 88083, 170677, 73867, 52747, 69222, 69557, 146975,
    105904, 137436, 3277, 47105, 2434, 68163, 208862, 3853, 86764, 26804, 43722, 10305, 11365,
    106087, 101855, 35554, 11962, 85729, 183375, 11486, 115765, 23120, 87452, 18829, 89951,
    229549, 13719, 101772, 20952, 259754, 5127, 225900, 187515, 55998, 236549, 56095, 143718,
    111012, 67453, 260550, 219774, 186445, 113129, 67563, 258292, 246067, 232937, 118971, 214330,
    183462, 173407, 260571, 15180, 111515, 6242, 260756, 254444, 123788, 182742, 231995, 144506,
    124014, 212009, 132828, 226141, 76226, 230267, 189009, 240829, 239569, 49744, 49791, 183504,
    58050, 246124, 236326, 76385, 263550, 218204, 58237, 233875, 58251, 235711, 183530, 40193,
    172554, 124518]
private theorem eq20 : m19 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 28372, 167106, 22233, 79442, 27928, 24000, 6834, 28393, 77936, 31430, 78320, 95922, 22267,
    44342, 79468, 77901, 22488, 16914, 151801, 95844, 125015, 59953, 7096, 59992, 125107, 59695,
    25706, 70979, 61011, 211280, 34869, 79600, 119191, 17570, 44957, 7471, 114285, 24536, 38726,
    81482, 43631, 217100, 179484, 174288, 8529, 114477, 179491, 26562, 173755, 183550, 85704,
    51595, 28220, 180139, 85108, 182479, 53223, 175973, 153020, 175779, 207844, 265076, 252791,
    94798, 252193]
private theorem eq21 : m20 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 28372, 22233, 79442, 24000, 27928, 118208, 167743, 126794, 22654, 44342, 44142, 69087,
    7483, 173691, 95844, 31430, 70711, 87672, 146791, 120875, 124973, 18123, 2807, 81561, 142368,
    7096, 79600, 31994, 59992, 44957, 164262, 18323, 81482, 18050, 84451, 25490, 129828, 32084,
    66748, 147635, 214801, 149861, 184775, 80904, 61716, 136633, 211280, 182326, 2458, 128801,
    54493, 234856, 61871, 122320, 173151, 122058, 182479, 175973, 115659, 153020, 145961, 177820,
    183658, 111996, 22017]
private theorem eq22 : m20 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [72356, 27928, 24000, 118208, 79442, 22267, 167743, 50415, 22654, 17005, 44342, 77901, 30925,
    44142, 16914, 124836, 125107, 137665, 28393, 31430, 79468, 70711, 18026, 7471, 87672, 84451,
    187368, 69087, 59953, 200179, 7096, 164262, 187746, 25490, 124973, 141380, 219189, 81561,
    35023, 65471, 182326, 101975, 38704, 119191, 43450, 28612, 59992, 18323, 38726, 18050, 120875,
    167239, 70979, 195457, 24581, 147635, 8529, 173755, 183550, 80904, 160411, 174515, 19937,
    46834, 174067, 128801, 122320, 85108, 122058, 182479, 53223, 175973, 127713, 164667, 148525,
    183650, 205095, 233844, 22017]
private theorem eq23 : m20 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 28372, 167106, 22233, 24000, 6834, 68326, 28393, 31430, 22488, 95922, 127119, 140295,
    79468, 146791, 70711, 7483, 187335, 95844, 188306, 59953, 16914, 125107, 25706, 151801, 18123,
    24277, 28916, 61011, 51771, 81561, 80904, 52711, 120066, 211280, 34869, 91012, 182479, 79600,
    17570, 44957, 18323, 25537, 81482, 154603, 2858, 51758, 46572, 183550, 81239, 28220, 141943,
    234856, 180139, 61871, 173151, 35883, 53223, 127713, 75151, 153118, 207844, 252791, 111536,
    233653, 70043, 95606, 253309]
private theorem eq24 : m20 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [30836, 28378, 22233, 25036, 63735, 44142, 118208, 6921, 193031, 137398, 126794, 44168, 217309,
    59194, 29140, 25079, 124849, 146635, 44214, 31195, 25261, 28034, 70711, 120522, 17188, 28669,
    194728, 95844, 167807, 31804, 65066, 709, 117561, 90898, 69001, 59631, 16949, 391, 96001,
    91862, 50750, 34136, 151119, 115050, 65883, 84520, 59874, 17696, 44822, 7700, 124913, 84825,
    38704, 60210, 22929, 81482, 158907, 124973, 107592, 65918, 18314, 164204, 60314, 119016,
    207073, 73088, 43481, 70747, 34571, 59681, 29632, 69126, 160327, 45200, 87672, 137827, 120875,
    60162, 187774, 2719, 60178, 167260, 66278, 31351, 18925, 68009, 84468, 78893, 72907, 50639,
    61319, 108904, 207368, 169409, 125169, 73301, 8749, 167927, 154637, 129432, 66387, 86329,
    101724, 81561, 184773, 163395, 18829, 101945, 7625, 28639, 59992, 86075, 120754, 38638, 18050,
    73268, 81675, 79891, 182238, 201138, 84644, 9069, 162296, 168017, 182250, 38795, 8555, 19724,
    129443, 34999, 77232, 78712, 45542, 68858, 92604, 23471, 101107, 20095, 65249, 102757, 136633,
    26702, 52747, 2417, 109126, 47105, 2438, 182326, 121992, 93284, 187863, 122320, 26850, 24733,
    119921, 19518, 10562, 31994, 7213, 18073, 184849, 77965, 155466, 113345, 45765, 136860,
    147635, 108616, 92207, 64439, 218377, 138109, 214801, 84694, 80904, 18640, 40682, 32053,
    229794, 92365, 174515, 164710, 114399, 65471, 61621, 167997, 46149, 32490, 164745, 175134,
    66443, 35354, 79822, 157443, 86703, 82300, 165027, 102444, 81879, 71274, 182416, 128801,
    68163, 73973, 157335, 69606, 54493, 74335, 213285, 125714, 66549, 10307, 9526, 149444, 11442,
    173151, 103048, 173171, 185198, 91012, 39183, 10431, 216305, 91461, 122058, 96894, 41546,
    100530, 88181, 113474, 18702, 159166, 102944, 65269, 182346, 227464, 204099, 260082, 182522,
    103254, 82724, 204183, 130457, 54789, 116055, 42132, 54917, 71802, 220376, 138749, 141455,
    12539, 219372, 177103, 254881, 135099, 182549, 88570, 252493, 4628, 157679, 169600, 160687,
    167443, 233276, 69812, 202210, 255709, 194923, 217670, 190770, 131999, 205871, 14759, 206370,
    107488, 258233, 94449, 5895, 75616, 182716, 161494, 178881, 177820, 232937, 260756, 99141,
    108750, 132585, 182742, 182761, 157061, 57224, 237956, 94801, 261742, 169845, 183989, 239751,
    184010, 75951, 226930, 181964, 226141, 89032, 220830, 189009, 135703, 49791, 183504, 240334,
    257433, 166658, 76342, 23848, 233111, 111996, 253652, 238654, 58237, 38005, 112145, 178208,
    263149, 235488, 245533, 105606, 58659, 22017, 133844, 124518, 16612, 218283]
private theorem eq25 : m19 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [6785]
private theorem eq26 : m25 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [6785]
private theorem eq27 : m25 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16858, 33536, 30855, 22246, 27928, 76862, 7096, 167743, 24049, 22654, 44404, 29355, 86139, 486,
    211175, 170026, 38522, 195323, 18261, 113190, 182991, 41986, 59458, 18347, 38726, 69395,
    59611, 115155, 40254, 17176, 7671, 100410, 65962, 18391, 65350, 170236, 29370, 40274, 183030,
    45008, 33751, 141823, 125108, 175855, 91807, 78295, 141246, 34176, 66060, 151127, 222659,
    8529, 189275, 68484, 76964, 96166, 87879, 204079, 45033, 91835, 34349, 182937, 26406, 218361,
    149322, 98007, 164533, 164563, 45943, 3015, 185096, 81546, 35023, 162756, 19937, 77978,
    107307, 82215, 46834, 221370, 53697, 54396, 234088, 80991, 183020, 115425, 30155, 109647,
    197010, 265506, 171124, 206926, 56814, 106484, 212009, 239569, 237478, 105564, 235711, 38107,
    105673]
private theorem eq28 : m25 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [6785]
private theorem eq29 : m25 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [27928, 72356, 59134, 79442, 16858, 22246, 63735, 44142, 39821, 63832, 118208, 29349, 41986,
    137398, 167743, 91503, 86139, 126794, 44404, 158450, 193031, 38528, 50415, 22654, 76862, 7096,
    64950, 146635, 38522, 44214, 78547, 25261, 28034, 17176, 170026, 40254, 137665, 141246, 17497,
    163670, 28669, 18261, 391, 96411, 134081, 34136, 25490, 115054, 84520, 17696, 70711, 45135,
    120875, 65066, 66060, 168416, 115163, 151017, 167292, 983, 175855, 59611, 187368, 69087,
    106397, 29370, 86153, 38704, 96001, 72912, 917, 84451, 119016, 59508, 124973, 28101, 8028,
    43450, 51105, 84468, 187746, 247467, 187774, 40274, 183030, 18193, 101945, 95998, 31359,
    34563, 18925, 7851, 18391, 25485, 134306, 120522, 45080, 29170, 95873, 22836, 164262, 38893,
    60759, 91835, 170067, 87672, 137827, 18050, 72907, 73088, 34396, 200718, 108107, 81546,
    189275, 107307, 182326, 59458, 101975, 183219, 164184, 31994, 59992, 91807, 91854, 38726,
    59681, 38737, 2719, 26406, 125169, 202015, 73301, 1501, 162296, 129828, 34639, 222659, 38795,
    170236, 174643, 19724, 173755, 101724, 219189, 81561, 35023, 184775, 76964, 92573, 160411,
    45542, 174515, 19937, 77978, 65471, 101107, 52612, 46149, 65249, 46834, 11112, 80991, 142368,
    2417, 253380, 11891, 101225, 184317, 2458, 128801, 73973, 121992, 69606, 54493, 146848,
    213285, 211205, 43722, 122320, 32673, 203741, 882, 120754, 175274, 61319, 73274, 77965, 2748,
    9065, 164338, 168017, 149322, 8749, 193457, 77196, 51986, 127551, 2807, 24581, 129872, 97996,
    147635, 8529, 8870, 8555, 51813, 3015, 138109, 66387, 84694, 164591, 149861, 151525, 173043,
    197451, 80904, 92339, 183244, 229794, 92365, 92604, 114399, 70388, 164728, 26609, 47408,
    81834, 82266, 10002, 26649, 157443, 93206, 35425, 179751, 187960, 183020, 109126, 20225,
    174067, 3853, 115425, 125724, 26840, 248989, 85729, 183375, 11982, 10429, 216305, 122058,
    115744, 41546, 170559, 175973, 210805, 18829, 19518, 256634, 204099, 260884, 182522, 103254,
    245194, 227492, 74549, 251130, 157605, 54917, 193126, 71802, 220376, 170959, 138749, 106875,
    152466, 69812, 263351, 139078, 147344, 99102, 101772, 20952, 259754, 75052, 152939, 5127,
    181434, 143383, 145961, 257265, 213689, 55998, 242475, 99822, 169712, 260550, 131999, 148525,
    132094, 118971, 236157, 219849, 15180, 236477, 49150, 111515, 260756, 183658, 169845, 169255,
    223263, 212009, 132828, 226141, 89032, 189009, 176172, 221184, 239569, 49791, 240334, 261802,
    83860, 220179, 168332, 235711, 38107, 224291, 16490, 245533, 105606, 162043, 22017, 105673,
    126652, 124518]
private theorem eq30 : m19 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [31744, 77901, 24071, 44342, 7060, 25127, 64057, 6894, 50501, 17005, 30925, 17988, 40961, 31903,
    34452, 31430, 118767, 68977, 28393, 38559, 45191, 170107, 25091, 59228, 29140, 119191, 7471,
    134282, 127833, 213144, 200179, 198822, 127492, 208862, 17152, 18026, 2677, 42401, 45251,
    98160, 30960, 22752, 70979, 25633, 195457, 45280, 160362, 45865, 71201, 170465, 105855,
    149253, 170409, 230402, 228026, 197613, 86715, 137436, 102444, 212515, 47105, 26804, 96907,
    137925, 127713, 164667, 89951, 243503, 184515, 56095, 148501, 186445, 183462, 173407, 144506,
    238831, 124014, 230267, 240829, 183504, 105325, 232658, 58237, 240219, 231672]
private theorem eq31 : m30 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [28378, 25036, 30925, 22483, 31195, 29140, 78295, 40961, 24049, 70691, 67992, 65962, 195323,
    167807, 124849, 217309, 60314, 60098, 33751, 18123, 34452, 28075, 18314, 141823, 86481, 91625,
    16949, 34543, 709, 69126, 151127, 140433, 68858, 198822, 175134, 31761, 25079, 60178, 7959,
    70747, 78893, 77022, 160327, 184469, 78417, 2872, 9715, 164563, 197796, 45943, 26547, 71201,
    185096, 82215, 221370, 87879, 130034, 100482, 11225, 96666, 71274, 47105, 115733, 192442,
    74335, 234856, 3431, 11442, 30155, 96907, 185224, 10562, 109647, 54789, 197010, 199003,
    160687, 217807, 181532, 56814, 243597, 181964, 183504, 76342, 232658, 111996, 238654, 58237,
    133811]
private theorem eq32 : m30 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [77901, 64057, 30925, 44342, 40768, 22483, 29140, 41114, 70691, 65962, 78295, 195323, 40961,
    24049, 31195, 31903, 38559, 124959, 17152, 119191, 18123, 97976, 34452, 217309, 16949, 98160,
    25091, 59228, 18026, 7471, 33751, 167867, 127833, 140433, 198822, 175134, 115530, 115733,
    90121, 7959, 22929, 38588, 34543, 42401, 45191, 30960, 22752, 96138, 44574, 70979, 25633,
    184924, 78417, 160362, 204004, 164563, 26547, 105855, 79952, 170409, 230402, 197613, 86715,
    11225, 96666, 92834, 26800, 74335, 3431, 11442, 96907, 229110, 127713, 164667, 89951, 254669,
    220660, 109647, 148091, 171124, 160687, 148212, 243503, 217807, 179591, 56095, 32870, 148501,
    183462, 243597, 238831, 183504, 105325, 232658, 111996, 90552, 238654, 231672, 38306]
private theorem eq33 : m30 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [25036, 22233, 24071, 6919, 40768, 22656, 31195, 25127, 29140, 59228, 17988, 140334, 167807,
    38559, 45191, 568, 60086, 124849, 217309, 16949, 134427, 198868, 2677, 45200, 45251, 34176,
    709, 18123, 79573, 160362, 127833, 71201, 3277, 7959, 38565, 60210, 42401, 50573, 1367, 60314,
    22752, 78893, 160327, 84644, 2872, 9715, 45865, 214801, 170465, 68858, 170409, 92212, 175134,
    137436, 102444, 100482, 11225, 71274, 47105, 26800, 234856, 11442, 229110, 91057, 170831,
    152217, 54789, 12539, 229040, 160687, 75025, 139177, 217807, 225900, 153020, 101268, 181532,
    184515, 56095, 183462, 181964, 76276, 183504, 257433, 111996, 218204, 238654, 58237, 133811]
private theorem eq34 : m30 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [27, 6860, 28372, 59134, 22233, 25036, 72624, 24000, 38522, 25079, 86139, 44404, 149853, 193031,
    40768, 81340, 22352, 25261, 170026, 22656, 44210, 17176, 86153, 34006, 24071, 59194, 127119,
    38559, 391, 141246, 182975, 167807, 31804, 70711, 127387, 90898, 78568, 709, 91417, 17988,
    51011, 38704, 134427, 43481, 7483, 81482, 115054, 18192, 24277, 60210, 18323, 25537, 210077,
    18123, 8030, 41031, 146791, 120835, 170075, 96222, 137827, 18391, 172794, 66278, 25396,
    164204, 31351, 34571, 78893, 84520, 34618, 19846, 95898, 45251, 34176, 173699, 61319, 168021,
    52088, 170236, 52711, 163395, 185154, 182326, 170621, 138231, 18829, 100172, 7625, 167260,
    28639, 2677, 164219, 207368, 182238, 162296, 8709, 149322, 35327, 225692, 45865, 73330, 51771,
    71201, 167936, 38840, 189275, 101724, 184775, 80904, 170362, 86453, 92212, 79822, 28220,
    96635, 105904, 137436, 147680, 183797, 71274, 109126, 3277, 81925, 99055, 121992, 26800,
    234856, 68182, 66571, 53012, 34881, 187863, 11962, 85729, 91012, 39183, 173004, 32653, 31994,
    120754, 1293, 68009, 60027, 73268, 225675, 26406, 77965, 121149, 79891, 29944, 192465, 51498,
    164313, 8527, 101710, 175055, 127549, 28916, 32084, 180814, 68359, 156731, 2872, 113349,
    125568, 51758, 3015, 92207, 214801, 183780, 92573, 68858, 18640, 32049, 92365, 61716, 46883,
    96573, 109277, 136633, 112499, 52747, 146975, 100482, 108967, 47105, 2434, 2458, 174067,
    68163, 97614, 201357, 121512, 98813, 10307, 11365, 101855, 61871, 24447, 248989, 173151,
    35093, 96894, 151239, 113474, 164889, 74036, 170559, 170636, 192673, 265506, 54931, 12539,
    177103, 208867, 237080, 199108, 12764, 148145, 263867, 154844, 236515, 242427, 152476, 169600,
    221554, 225863, 13096, 190770, 36880, 153118, 236549, 48199, 192884, 230811, 5365, 227720,
    75288, 223063, 236125, 150773, 75616, 183978, 15007, 232937, 226051, 260756, 126311, 15255,
    108488, 23788, 157061, 111536, 261742, 253524, 184010, 196570, 80637, 89032, 220830, 76226,
    189009, 49744, 183504, 87215, 16023, 166725, 128485, 76385, 232185, 237478, 233865, 111996,
    58237, 95606, 172527, 263149, 245533, 218283, 89493]
private theorem eq35 : m19 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31744, 59095, 63735, 169386, 44169, 59352, 40274, 146635, 22488, 16929, 140283, 34136, 45135,
    151801, 68977, 59228, 18917, 25914, 28485, 120522, 59458, 79600, 188306, 154603, 86221,
    173735, 105847, 34126, 44824, 96001, 38583, 45191, 917, 91807, 51362, 45414, 66366, 76964,
    120066, 92750, 34869, 175901, 18702, 68326, 183030, 42232, 38565, 45112, 38638, 38893, 125107,
    60759, 175855, 91854, 1367, 65055, 77128, 45619, 188331, 138019, 174643, 19724, 61011, 138109,
    121946, 170409, 46721, 35749, 100475, 81239, 120050, 41429, 86704, 73867, 69222, 211280,
    118516, 43722, 180139, 11442, 35883, 164845, 11486, 164854, 121078, 11657, 233567, 132255,
    263072, 254444, 182742, 94760, 252791, 137460, 104840, 144506, 94878, 226141, 230267, 176172,
    49791, 58251, 206827, 253309, 172554]
private theorem eq36 : m35 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [6785]
private theorem eq37 : m35 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [118208, 79442, 169386, 44142, 63735, 29349, 44168, 6919, 126794, 16990, 146635, 217309, 124849,
    137398, 59435, 72731, 50501, 29370, 45135, 60115, 28034, 167776, 182989, 120875, 115120,
    34136, 124973, 65883, 91625, 73088, 59228, 40274, 120522, 79600, 175855, 59631, 65066, 66060,
    17696, 96001, 50750, 29632, 173691, 76964, 183030, 45112, 38893, 91807, 91854, 78606, 60162,
    38737, 129491, 66366, 167927, 98007, 86329, 81561, 80991, 142368, 128801, 73973, 3853, 43722,
    122320, 103048, 19518, 68977, 59992, 164262, 38638, 917, 60759, 18917, 18050, 158907, 155466,
    160327, 2807, 182250, 147635, 38795, 174643, 127833, 19724, 121946, 45542, 170409, 92750,
    182416, 54493, 11442, 88181, 18702, 115765, 42132, 54917, 220376, 170959, 82891, 219372,
    221508, 4534, 254881, 244242, 160687, 233567, 254444, 132585, 182742, 94760, 137460, 237956,
    144506, 169255, 70072, 212009, 132828, 181964, 226141, 176172, 49791, 257433, 263550, 58251,
    168332, 22017, 105673]
private theorem eq38 : m35 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [6785]
private theorem eq39 : m35 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [70274, 59095, 6860, 72624, 23985, 115029, 28886, 59194, 22301, 31761, 167209, 77936, 6928,
    108767, 25079, 78202, 22498, 163996, 7060, 59419, 63847, 158479, 25152, 70599, 430, 172735,
    168895, 86139, 22585, 91507, 70633, 7163, 167830, 84404, 64991, 450, 78669, 208759, 28519,
    64132, 90683, 50823, 170044, 31237, 154589, 31936, 102198, 18280, 89727, 7946, 207022, 17613,
    31841, 96055, 86239, 28661, 176634, 91766, 24201, 34396, 31482, 95898, 7777, 86073, 184641,
    25914, 164241, 113053, 105875, 95968, 46391, 77129, 81412, 134172, 42085, 117543, 175863,
    18192, 28639, 22836, 60759, 59695, 168818, 210077, 126823, 172812, 164262, 129375, 89701,
    1041, 44897, 34583, 164217, 68009, 167260, 70751, 50735, 174433, 17778, 164137, 176652, 51687,
    102703, 42618, 169490, 200180, 206461, 84510, 170075, 117712, 109047, 77965, 155466, 1456,
    1474, 84644, 159771, 179979, 45677, 203869, 19043, 2030, 187698, 176794, 66097, 136614, 77062,
    28136, 25786, 113603, 97996, 60475, 217316, 23391, 173756, 146712, 23401, 52509, 23427, 86439,
    174271, 156621, 125099, 168962, 1811, 225679, 77140, 42203, 163684, 125450, 192465, 180465,
    149884, 192481, 129848, 175280, 68359, 156731, 73500, 79766, 130264, 145490, 19089, 121260,
    32409, 159111, 176709, 108935, 39927, 219090, 84690, 158992, 102316, 176668, 173043, 223585,
    155842, 170360, 92321, 19860, 23079, 73547, 92212, 80941, 99547, 102522, 20006, 61572, 52596,
    250994, 154696, 113395, 52965, 114583, 172985, 11346, 96353, 85030, 35842, 175699, 35093,
    61943, 64529, 88181, 11548, 167357, 11587, 127705, 53289, 82544, 176681, 88286, 128641, 35722,
    101860, 246347, 71350, 29234, 2035, 222651, 2190, 164507, 183780, 140369, 176844, 107307,
    167977, 242763, 167994, 71475, 174027, 130010, 66443, 41429, 80038, 93238, 61175, 39950,
    226615, 157478, 30192, 64554, 108133, 160459, 114211, 18776, 65572, 53330, 29754, 2586, 66617,
    138294, 40811, 29899, 130148, 12091, 109190, 82155, 212347, 170380, 9824, 19921, 170733,
    190299, 77274, 112480, 185373, 174530, 3068, 118494, 120026, 198910, 11138, 89934, 35422,
    73867, 174032, 102841, 147665, 81995, 52311, 32653, 122065, 53151, 10449, 53268, 113664,
    35661, 23580, 151962, 122161, 151294, 113490, 142265, 138595, 10760, 126997, 32749, 176908,
    100198, 4121, 142346, 239844, 170795, 20524, 115933, 233000, 176949, 157533, 157537, 183835,
    198989, 12320, 257473, 197002, 12340, 152268, 140549, 190433, 245211, 188369, 185572, 242427,
    177194, 185697, 31111, 165365, 177212, 254318, 27184, 36260, 251168, 256818, 177254, 237112,
    243763, 90372, 252471, 255677, 159906, 4802, 236758, 130860, 142903, 20692, 243901, 240427,
    65632, 250932, 171238, 247358, 181354, 160726, 152677, 157788, 223843, 221037, 150171, 221127,
    149908, 150181, 262136, 255528, 13408, 120185, 13434, 177338, 90463, 74951, 70506, 83543,
    88886, 122856, 177366, 146495, 177379, 28834, 47738, 243467, 178654, 249918, 113535, 168153,
    188932, 143261, 236370, 171360, 182589, 260009, 231451, 93528, 13806, 55754, 201239, 226572,
    152940, 255723, 165680, 173283, 108391, 147113, 5416, 93939, 135352, 207981, 206135, 5535,
    236412, 232024, 204700, 232061, 56453, 114054, 30410, 140816, 69964, 171639, 165986, 214611,
    106959, 123261, 161238, 177532, 101802, 249111, 249579, 238779, 244978, 247396, 75424, 163858,
    191250, 236908, 257364, 99121, 49407, 218476, 177926, 247550, 213915, 76074, 205972, 87021,
    88912, 213937, 99196, 105124, 102035, 249268, 236969]
private theorem eq40c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [77789, 177980, 105145, 33313, 173864, 178005, 178016, 15921, 33385, 70221, 172489, 224285,
    178159, 263732, 178179, 38101, 262242, 200592, 174326, 95642, 264613, 89335, 255421, 220203,
    220738, 206827, 255839, 154491, 173644, 173929, 176238, 159734, 76689, 187220, 221043, 112286,
    58943, 178224, 260077, 158403, 126761, 178240, 206261, 16778, 235296, 50244, 187289, 158422]
private theorem eq40c450 : m40c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [6785]
private theorem eq41 : m40 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [6785]
private theorem eq42 : m40 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [6785]
private theorem eq43 : m40 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [6785]
private theorem eq44 : m40 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,1,3) (0,1,1) R09.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq17
    sp17
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,1,2) (-2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,1,2) (-2,-1,-1) (0,1,1) R09.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,7,-1) (0,1,1) R09.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,5,-3) (0,1,1) R09.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,7,-3) (0,1,1) R09.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,5,-1) (0,1,1) R09.union m20 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,3,-1) (0,1,1) R09.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,3,-5) (0,1,1) R09.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,1,-7) (0,1,1) R09.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,3,-7) (0,1,1) R09.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,1,-5) (0,1,1) R09.union m25 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,1,-3) (0,1,1) R09.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,7,-5) (0,1,1) R09.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,5,-7) (0,1,1) R09.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,7,-7) (0,1,1) R09.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,5,-5) (0,1,1) R09.union m30 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,3,-3) (0,1,1) R09.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,3,-1) (0,1,1) R09.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,1,-3) (0,1,1) R09.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,3,-3) (0,1,1) R09.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,1,2) (-8,1,-1) (0,1,1) R09.union m35 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,1,-1) (0,1,1) R09.union m19 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,1,2) (-2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,-1,3) (0,1,1) R09.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,-3,1) (0,1,1) R09.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,-1,1) (0,1,1) R09.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,1,2) (-4,-3,3) (0,1,1) R09.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,1,2) (-2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo2.R09.NegX
