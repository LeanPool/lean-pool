/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R10Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R10.NegX
/-- Packed bitset 0 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask0 : Nat := sunMask% [
  "ff2fffff3ffffbbffffafffffeeffffa2fffff2ffffe2fffff3ffffafffffe6ffffa2ffffb3fffffaffffb",
  "afffff2ffffa6ffffb3g11/9f04f99ffdf18f04f2af0ff2af66f68f75f68f2ff99f9df1ff1ff2af36f0aff",
  "6fccf44ffcf04f18f05ff8f04f2af26fffffff22f3fff6f7ffffffffaafbff3bf3ff2ff7ff66f3ff6fffff",
  "33f3ff2ff3ff32fbff66fffffff7fff3f3ff3af3fff2f3ff66f7ff32f3fff3f2fffbfbfffbf77ff2f27ffa",
  "f2fff2f2fff2f3fff2f2fffbfbffffff6ffafaeffff77ff7f37ff3f37ff3ff7ff6f6eff2f26ff6f2effcff",
  "5ffcf0fffff77ffcf45ffef0fffef27ffcff5ffffefffdf15ffff05ffff07ffef05ffcf85ffcf25ffcf05f",
  "fcf05ffeff7ffef2ff00f06ff2f26f19ff7f2ff26f2af0ff33f3ffffffff50f3ff11f37f0ff06f00f06f02",
  "f06f80f06ff0f06f55f47ff0f06ff2f26fffffff33f35ff3f3ff3ff35f13f37f3ff3ff33f3ff53f35fdbfb",
  "ff13f35ffff7ff13f35f13f75fd7f77fffffff13f35ff3f37fbbfbff77f7ff24f04ff2ff4f19f3dfa2f04f",
  "2af0ff32f26fffffff40faff11ff5f1ff15f00f04f46f4ff80f04ff4f44f3ff05ffcf44f26f26f22f2ef22",
  "f36ff6ff6f3ff37f62f2ef2af2fff3f37f62fb7fffffffb3f37f2ff26fa2f26ffffffff2f66ff2f26f32f2",
  "7ff3f37f22f26f22f2ef00f0fff0f0ff19f3ff11f1ff2ff0ff22faff40ffff62f2ff11f1ff2ff2ff00f0ff",
  "02f1ff95f1ffffffff1ff0fff0f0ff22ffff32ffff99f9dffcfacf99fbdf88f8cfaaf8ffbbffffdbf9dfcc",
  "feffd9f9dfcffcdg13/98f8cff9f9ff9af8dffaf8efaffaefaafaef88fcffffffff19ffff03fcff3afcff2",
  "ffeff51ffff55ffff11fdff0ffcff00ffff06fcffa2fefff0fcff32fefff0fcff22feff3ffeff99f9dffff",
  "fff3ff35f11f15f3bf1ffffffff51f15f51f3ff1ff1df1ff15f11f15f17f1ffdff17ff1f15f11f35ff1f15",
  "f3bf3ff33f3ff02f94ff0f94f19fb5f88f9cf2af9ff22fb6ff0f95f40fbff11fddf1ff94f00f94f02f94f9",
  "ff95ff0f94f58f95ff1f9dfaaffef22fbef0fff4ffff1ff5ff7ff0ff46f2ff0ff2ff2effff15f5ff2ff3ff",
  "15f1ff15f1ff04f0ff06f8ff24fffff5g10/04f2ffa6f2fffef00fffff0f54f99ffdf4ff54f3af5ff62ff6",
  "f40f55f71f7ffffffff0fffcf00fdff02ff4f80f54ffcfdff12f57ffaf5ff22f7efffffffaafaeff6f66fb",
  "bff7faaff6feef6ffa2f2efe7f77fe2f2ffb7f37fbffaefb3f37fa2f66fa2f26ff2f2eff6f67ff2f26fa2f",
  "26faff2ef88ff5ff8ff4f19ff5f08ff5f7fffff2bff6ffcffdfffffff19ff5f8fff4f08ff4f0fff4f88ff4",
  "ff8ff4f1cff5ff8ffcfaaff6faaffef08f05ff2f27f3bff7f00f0ff2ff0ff22f27f48f17f40f2ff15f15f0",
  "ff05f00f05fffffff90f25ff0f05f10f05ffffffff2f27f66f7ff10f86ff2f2g14/3ff5ff22fa6f40f17f6",
  "ff7ff55f5ff0ff06f1ff17f4ef56f90ff6ffff06f32f27ff8ffef22ff6f22f2eg109/11f15ff3f37ffffff",
  "ff1f1df7ff5ffffffff51ff5f51f3ff11f95ffff5df11f15f37f37f91f15ff5f55f1ff15ff1f15fb3f37f3",
  "3f3ff88f8eff4f8ef59fbdf00f8cf2af8ff27faef44f9df50faff11f9df8ff8cf00fcff22f8cf80facff0f",
  "9cf12f8dff2fcffaffaef32ffef44f54ffff14f19f35f04f14f2af5ff22f36f62f77f50f3ff15f15f0ff15",
  "f0ff14f02f14g13/1ff15ff0f14fffffff22f3efa0f14ff0f16f19f75f33f15f2ff1ff22f36f41f17f42f3",
  "ff51f15f0ff14f00f14g14/8f14f10f35ff1f14f22f36f22f3ef00f04ff4f4cff9f3fff0f85f6ef4ff22f2",
  "6ffffffff1fafff1f35fffffff01f24f22f04f90f04ff0f04fbafafff0f04f76f76f26f6eff0f05ff0f8cf",
  "fbf37ff0f05ffaf0fff2f26ff0f15ffffffff1f15fffff6ffffffff2f04ff4f44ff0f84ff4f45ff0ff4ff6",
  "f66ff2ffeff0f04ff0ff4ff9f35ff4f44ffaf0fff2f26ffff15ff0f2fffff15fffff6ff8ffcff3f15ff0f8",
  "4ff0f04ff4f45ff1f15ff2f26ff2f2ef22f26ff2f36fffffff22f36f2af3ff33f3ff62f37f62f2ff33f3ff",
  "ffffff62f2ff33f37fa2f26ff2f26f76f67ff2f26fa2f2ef22faef0fff4fffff6f1fff5f0fff4f2fffff2f",
  "ffef4fffff4fffff3fffffffff5f0fff5f3fff5f8fff4fffff4f1fff5fffff4f2fffef2fffe"]

/-- Packed bitset 1 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask1 : Nat := sunMask% [
  "ff2fffff3ffffbbffffafffffeeffffa2fffff2ffffe2ffffb3ffffafffffe6ffffa2ffffb3fffff2ffffb",
  "2fffff2ffffa2ffffb3g11/9f04f99fbdf18f04f2af0ff2af26f48f35f48f2ff99f9df1ff1ff2af36f0aff",
  "6fccf44ff8f04f18f05ff8f04f2af26fffffff22f3fff6f7ffffffffaafbff3bf3ff2ff3ff62f3ff6fffff",
  "33f3ff2ff3ff32f3ff66fffffff3fff3f3ff32f3fff2f3ff66f7ff32f3fff3f27ffbfbfffbf37ff2f27ffa",
  "f2fff2f2fff2f37ff2f2fffbfbffffff6ffafaeffff77ff3f37ff3f37ff3ff7ff6f66ff2f26ff2f2effcff",
  "5ffcf0fffff37ffcf05ffef0fffef27ffcff5ffff2fffdf15ffff05ffff07ffef05ffcf05ffcf25ffcf05f",
  "fcf05ffeff7ffef2ff00f06ff2f26f19ff7f2ff26f2af0ff33f3ffffffff50f3ff11f37f0ff06f00f06f02",
  "f06f80f06ff0f06f55f47ff0f06ff2f26fffffff13f35ff3f3ff1ff35f13f37f3bf3ff33f37f53f35fdbfb",
  "ff13f35ffff7ff13f35f13f35fd7f77fffffff13f35ff3f37fbbfbff77f7ff00f04ff0ff4f19f35f00f04f",
  "2af0ff32f26fffffff40f2ff11ff5f1ff15f00f04f46f4ff80f04ff4f44f1ff05ff4f44f22f26f22f2ef22",
  "f36ff6ff6f3ff37f22f26f2af2fff3f37f62f37fffffff33f37f2ff26f22f26ffffffff2f26ff2f26f32f2",
  "7ff3f37f22f26f22f2ef00f0fff0f0ff19f3ff11f1ff2ff0ff22f2ff40ffff62f2ff11f1ff0ff2ff00f0ff",
  "02f1ff91f1ffffffff1ff0fff0f0ff22ffff32ffff99f9dff8facf99fbdf88f8cfaaf8ffbbfbffdbf9dfcc",
  "feff99f9dfcffcdg13/98f8cff9f9ff9af8dffaf8efaffaefaafaef88fcffffffff19ffff03fcff3afcff2",
  "ffeff51ffff51ffff11fdff0ffcff00ffff02fcffa2fefff0fcff32fefff0fcff22feff3ffeff99f9dffff",
  "fff1ff35f11f15f3bf1ffffffff51f15f51f3ff1ff15f1ff15f11f15f13f1ff9ff17ff1f15f11f35ff1f15",
  "f33f3ff33f3ff00f94ff0f94f19fb5f88f9cf2af9ff22fb6ff0f95f40fbff11f95f1ff94f00f94f02f94f9",
  "ff95ff0f94f10f95ff1f95faaffef22fbef0fff4ffff1ff5ff7ff0ff06f2ff0ff2ff26ffff15f5ff2ff1ff",
  "15f1ff15f1ff04f0ff06f8ff24fffff5g10/04f2ff26f2fffef00f7fff0f54f99ffdf0ff54f3af5ff22ff6",
  "f40f55f51f7ffffffff0fff4f00f5ff02ff4f80f54ffcfdff12f57ff2f5ff22f76fffffffaafaeff6f66fb",
  "bff7fa2ff6feef6ffa2f26fe7f77fe2f2ffb3f37fbffaefb3f37fa2f26fa2f26ff2f26ff6f67ff2f26fa2f",
  "26faff2ef08ff5ff8ff4f19ff5f08ff5f7fffff2bff6ffcff5fffffff19ff5f0fff4f08ff4f0fff4f88ff4",
  "ff8ff4f18ff5ff8ff4f2aff6faaffef00f05ff2f27f3bff7f00f0ff2ff0ff22f27f40f17f40f2ff11f15f0",
  "ff05f00f05fffffff90f25ff0f05f10f05ffffffff2f27f66f7ff10f06ff2f2g14/3bf1ff22f26f40f17f4",
  "ff7ff55f5ff0ff06f1ff17f46f56f90ff6ffff06f32f27ff8ffef22ff6f22f2eg109/11f15ff3f37ffffff",
  "ff1f15f7ff5ffffffff51ff5f51f3ff11f15ffff55f11f15f33f37f91f15ff5f55f1ff15ff1f15f33f37f3",
  "3f3ff88f8eff0f8ef19fbdf00f8cf2af8ff23faef40f9df50faff11f9df0ff8cf00f8ff02f8cf80facff0f",
  "9cf12f8dff2f8ff2ffaef32ffef44f54ffff14f19f35f00f14f2af1ff22f36f62f37f50f3ff11f15f0ff15",
  "f0ff14f02f14g13/1ff15ff0f14fffffff22f3ef00f14ff0f16f19f35f13f15f2ff1ff22f36f41f17f42f3",
  "ff11f15f0ff14f00f14g14/0f14f10f35ff1f14f22f36f22f3ef00f04ff4f44ff9f3fff0f05f6ef4ff22f2",
  "6ffffffff1f2fff1f35fffffff01f24f02f04f90f04ff0f04fbafafff0f04f76f76f22f2eff0f05ff0f04f",
  "fbf37ff0f05ffaf0fff2f26ff0f15ffffffff1f15fffff6ffffffff2f04ff4f44ff0f04ff4f45ff0ff4ff6",
  "f66ff2ffeff0f04ff0ff4ff9f35ff4f44ffaf0fff2f26ffff15ff0f2fffff15fffff6ff8ffcff3f15ff0f0",
  "4ff0f04ff4f45ff1f15ff2f26ff2f2ef22f26ff2f36fffffff22f36f2af3ff33f3ff62f37f62f2ff33f3ff",
  "ffffff22f2ff33f37fa2f26ff2f26f76f67ff2f26f22f26f22f2ef0fff4fffff6f1fff5f0fff4f2fffff2f",
  "ff6f4fffff4fffff3fffffffff5f0fff5f1fff5f8fff4fffff4f1fff5fffff4f2fff6f2fffe"]

/-- Packed bitset 2 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask2 : Nat := sunMask% [
  "g119/cffffffff8ffeffff9g32/effbffffffeffdfddffffdfff8f9dg22/bfff7f7g11/bfffffbfffff7ff",
  "fffbg35/7g11/3fffffffff7fffff7f7fffffbg11/77ffffafffffbg11/bfffff2fffffbffffff6ffffaeg",
  "10/7fffffbg17/a6ffff2fffffffffdg11/cfffffefffffefffffdg41/cfffffeg25/7fffff7g17/dfffff",
  "7g11/7g11/dfffffdg17/dfffffdg20/7ff7fff3f7fffff77ffbf77g50/7f7fffffffff3f77ffffffffbff",
  "fff7f7fffff76ff2ffeffbf7ffffff7ffffffffafe6g10/eg15/0ff6ffffffff0f6eg10/77g14/2ffeg53/",
  "7fffff7g23/7g17/7g118/bg23/bfffffffffbfbg14/eg24/bfffffbfbffffffffeffffffefbffeg12/dff",
  "fffffeffffffff7fffffdg17/4ffcg14/effefff7fcg15/7feg116/7fff6ff6ff7fffff5ffdffdffefdff7",
  "eff6g14/7ffff5ffd7ff6ffeg10/ddffcfd5ffcfddffffffffeffeff7ffffefff6ffff5fffff7fffff76ff",
  "ffdg11/ddg10/77f5ffdffdff46fffffffeff6ffffff5g23/effffffff9f57g10/7dffbffffffff7g10/7f",
  "fffffffdg11/dfffdff9fddffdfdfff7ff7ffffffff3g172/eg17/eg35/effffffefefffffffffcfefffff",
  "cg11/dfffffeffffffffcffcffeffeg12/dg247/7ff37ffff37g11/dffffdg23/b7ffffdffdffb5g16/d5f",
  "fff15g11/7ffffbffeg18/6fffffffefffffefffffbfffffefff3g11/2fefffffbfff7fffff2fffff2feff",
  "ffffffeffefff6g119/bfbfff9g13/9ffffffffd9fdfffffbfffbfbffdff9g27/dffdg14/bfbg12/effffb",
  "ffffff7g28/b7fffffffeffaeffffbffffffeffffeg14/7fff7ffffeeffffffffcffcffffffff6ff5ffeg1",
  "1/dffdffffffff7ff7g17/cff4fffff4g17/6ff7ff7fffffff77g10/bfff6fe6ffefafffef6g11/ag15/eg",
  "11/efafffffafff7f77ffffffff6fa6ff6ffeffffffffef7fffffffffef77fffffff7ff7ffeg23/eef6fff",
  "fffffeefeeg19/eefeeffefeefefff7fffff7fffff7fffff7fffffffeg27/7fefff7fffffffeg15/7g18/"]

/-- Packed bitset 3 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask3 : Nat := sunMask% [
  "g128/8fffffffbg45/dfdfffffdfff9fdg23/bfff7f7g17/bg11/bg47/3g239/7fffff7g23/7g23/dfffff",
  "dg23/dg23/7fff3f7fffff7fffbf7g51/7f7fffffffffbg17/7f7fffffffff3fffffff7g29/eg27/9f6g11",
  "/7g239/bg23/bfffffffffbg16/eg24/bfffffbfbg17/bffeg12/dfffffffeg14/dg17/cffcg21/7fcg242",
  "/effffffff5fffff7g23/dg11/7fffffdg57/9f5g11/7fffbg19/7ffffffffdg11/dg12/dfdg242/eg18/c",
  "g34/cg272/7fffff3g41/bfffffdfffffbg17/dfffff3g17/bg21/6g29/7g11/7g11/7fffff6fffff6g17/",
  "6g119/bfbfffdg13/bfffffffff9g11/bfbffdff9g27/dg137/cg11/6fffffeg11/dg35/4g29/7fffffff7",
  "g11/bfff6fefffefag17/eg29/afffffbfffff7g15/6g13/7g11/7ffffffff7g32/7g151/"]

/-- Packed bitset 4 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask4 : Nat := sunMask% [
  "g119/cffffffffafffffff9g35/bffffffeffdfdfffffdfff9fddg26/7f7g11/bfffffbg11/bg35/7g11/3",
  "g15/7f7fffffbg11/7fffffafffffbg11/bg18/effffaeg10/7g23/bfffff6fffffffffdg11/efffffefff",
  "ffefffffdg41/cfffffeg25/7fffff7g17/dfffff7g23/dfffffdg23/dg23/7fff3f7fffff7fffbg53/7f7",
  "fffffffffbg11/bfffff7f7fffff7eff2ffeg20/affeg26/0ffeffffffffag13/7g15/6g223/bg23/bffff",
  "fffffbfbg39/bfffffbfbg17/bg23/eg14/dg17/5ffcg17/efff7fcg15/7g148/7effeg19/5ffffffeffeg",
  "14/effdffeffdg34/7g11/dg11/dg11/7fffffdfffff4g51/9fdg15/bg19/7ffffffffdg24/dfdfff7g257",
  "/eg34/dg272/7g23/dg29/dffffffdg16/dfffff5dg38/eg29/7g11/7g11/7fffffefffff6g17/6g119/bf",
  "bfff9g13/9fffffffff9fdfffffbffffffffdff9g27/dffdg14/bg119/cg11/eg17/dffdffffffff7g23/4",
  "g23/7fffff7fffffff7g11/bfffefeeffefafffeg13/bg15/eg13/afffffefffff7g15/6g11/ef7fffffff",
  "ffeg10/7g30/ef6g11/eg27/efeg109/"]

/-- Packed bitset 5 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask5 : Nat := sunMask% [
  "ffbg16/bfffffeg18/bfffffbffffag11/eg12/bg22/bbg11/df1fffdffff19fcff2bf6ff2bffff7df7fff",
  "fffffbbfbff1ff3ffffffffcfffffcdf5fffdf0g27/7fffffff7ffffffffbfffffbffbffffffffe7f3ffef",
  "ffffbffbfffff3ffb7fbffeffffffff7g249/5fffffbf3fffdffff7ff6ffaff3ff33g10/51f3g11/2ff11f",
  "1ff4ff7ff81f5fff1f0fffdfffff7f6g14/37fffffff3fffffbff17f7ff7ff7ffffffff77f7fffffbff37f",
  "3g21/7f7fffffffff7fffff7f7fffffffff7f7ff25g16/b3fcff3fffff33g10/4ffeg20/4ff7ff89f7fff7",
  "f4g11/dffffffffa7f6ffa3g13/bfff7ffff2bfffffbfbff63g11/3ffff3ffaffb3g11/3fffff3fafff3ff",
  "fff7g10/a3faff11fffffbfffffdffff33f7ff2ff2ff23fbff63ffff73f2ff33ffff2ff2ff11f1ff4fffff",
  "bdg17/7fcffffffffb3ffffddfffffffbfffdg10/affbffbfffffdff9ffcdg10/cg24/df9g11/dg11/bg11",
  "0/9g14/bffffffff3ff3ffffffff77ffff5df7ff3ff3ff1ff7ff9df9ff5ffffffff5fffdf1fff5fffff7f5",
  "ffffffffb7f3ff9bfffffff9fffffbff99fdffabfbffabfbg20/bffbffffffffefffff9ffdfff9fffff9g1",
  "6/efffff2ffffffff9g17/aff2ffffffff9fffffbffffffff1fffff1ffbff4fffffeg20/effffffffeffff",
  "f1ffffffff5ffffffff5ff5ff3ff7ff7fffff5ffdff7ff7ffffffff1g11/5fffffdff5g17/7g14/abg16/b",
  "bffffeffeffaffbffefffffebfaffffffffbffaffbbfbffefffffabfffffbfag20/affaffa9fffff9fffff",
  "dffff1g11/abfffffdg10/3bg10/19ffff4fffff89fffff9g22/afffffc9g16/99ffffafffffabffffc9ff",
  "ffdg11/8ffffffbg10/99g11/9g16/effffff3fffffff7g17/7fff3fbfff3f3fffff7fff7f7fffff6fffff",
  "1fffffffff3g11/7g19/2g117/bf3fffffffff1f7fffff7ffffffffd9ffffdff3ffb7fffffff7ff91f9fff",
  "ffffff7f7fff5f5fffffffff7f5fffffffff7fbff99fffffdfffffdffff19fffffbg10/5dffff5dffffbbf",
  "fff9fffff19g10/99fffff9fffffbg16/bbg13/dfffffbff15ffffabfffffffbff63ffff53fbfffffbff0f",
  "fbff1ff9ff6g41/a1fffff9f1fffdg10/2ff3fffffffff1f3ff4ffbff7bf3ff1ffbg21/9f1fff5fffff7f7",
  "ffffffffa3g13/7fffffbfff3fffffff7ff33g11/3fbfff3f3ffffffffbff3ff7ff7fff7f7fffbfbfffbff",
  "fff7f7ffffffffbff7fff5fffffdf9fffffffff5f4fffff2fff7fbfff5g35/5f5fff5f8fffdfffff7g11/7",
  "fffffdg17/7f4fffff6g11/1fff5f2fffffbfffffffffdg11/5fdfff5f0fffdfffff7g11/7f2ffbbfffffb",
  "f3fffffffff3f7ff3bffff33ffff73f3fffbfbff33f3fffffffffbfbff7ff7fff3fffff7fffff7fffff7f7",
  "ffffffffbbfbg109/"]

/-- Packed bitset 6 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask6 : Nat := sunMask% [
  "g128/9fffffbg23/bg29/dfdg35/7g17/bg11/bg23/bg377/7fffffffff7f7g26/bg24/7f7g77/eg27/9f7",
  "g27/7f6g38/eg17/7ffeg23/eg39/dg13/affaffbffeffffffffaffffffffag18/dg19/eg41/bffbffffff",
  "ffbg14/eg26/bg23/bg335/dg17/eg11/dg14/1fffff9g56/dg11/dg32/9g11/dffffffffdg267/dg34/cg",
  "18/dg257/bf3g35/3g14/9bf9g17/dg23/bg51/bffffbffffffbg11/bfffffbfffffbg17/bg13/dfffffff",
  "ffdfffffbg11/bfffffbfbfffffbffffffff9g54/bf9fffdg13/bfffffffff9fffffffbfffbfbff9ffbg21",
  "/bf9fffdg17/bg119/dg11/7f4fffffafffffffffdg35/5f5fffff8g21/7g23/7fcfffffeg15/dfafffffb",
  "fffffffffdg13/dfff7fbfffdg17/7f2fffffffffbf3fffffffff3f7fffbffff3ffffffbfbfffbfbfff7f7",
  "fffffffffbfbfffffffffbg29/bfbg109/"]

/-- Packed bitset 7 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask7 : Nat := sunMask% [
  "g127/ddffffeff7ffeg23/dff7g21/df7g83/7g308/ddg16/ddg11/dfffffdfffffdg31/7g14/7ff7g20/7",
  "ff7g41/7g38/7g17/effeg23/7fffdfffffffcg20/eff6g26/6g29/7ffeg23/eg20/effeg20/7fffff6ffe",
  "ff6g11/7ffeffffffff6ffeg15/dg19/cg38/eg17/cdg10/cg24/dfdg158/7ff7g14/7g11/5fffffddfdg1",
  "7/7fffdg139/dg17/eg26/5fffffdg32/eg23/dffffffffdg35/dg77/effeffeg11/eg59/effeg50/7g12/",
  "dg11/dfffffdg47/dffffeg17/dg30/dg11/dg247/7fffffffffdfffffff7g14/dff7g11/7g21/dg35/dg1",
  "0/5dg22/5g11/dfffffddg17/dg46/ddffffeg17/dg17/dg56/5g14/7g17/7ffffffff7ff5g24/dfdfffdg",
  "31/7g41/7g53/7fffffffffdg11/dg53/dfffffffdg69/dg17/dg11/dg43/7g14/7fffff7g20/7g41/7g12",
  "1/"]

/-- Packed bitset 8 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask8 : Nat := sunMask% [
  "g118/3ffffffffdfffffaff7ffag17/bffbg23/7g41/7g29/bg11/bfffff3fffffbg11/7g290/dg23/cg50",
  "/7ffffffff7ff7ff7ff7g20/3ff7g23/7g17/7g32/bffcff3g17/4g191/3ff7ff2ff2ff2ffbffffffff7ff",
  "2ffbfffff2ff2g35/eg38/efffffbffffffff9ffcg11/eg50/bg125/bffffffff3ffbg26/3ffffffffbff7",
  "ffffffff7g41/9fffffbffbffdffffffffag23/bffbg17/dg41/dg17/eg11/dg26/7g26/eg23/5ffffffff",
  "dff5ffbff7g11/dfffff7ffffffffbg20/5g188/7g77/dfffffeg17/dg11/eg278/3g17/7g14/dff7g11/7",
  "g17/7g29/bg20/3g23/dg11/bg71/1g14/bffffffff5ffffffffbff7ffffffff9ff7g50/9g14/bffbg11/b",
  "fffffbffffffffbffbg179/5fffff3fffffbg41/5g53/4fffff6g17/efffffbg23/dg29/2g11/3g11/7ff7",
  "fffff3g20/7g14/7ff7g23/7g11/bg109/"]

/-- Packed bitset 9 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask9 : Nat := sunMask% [
  "g127/5dfffffffeffffffff7g17/5ff7g107/7g275/7fffdg31/7g14/ddfffffff7ffedg11/dg31/7fffff",
  "fffdg17/7ff7g110/effeg26/cdg31/6g38/7g17/7ffeg23/eg39/dg13/eg17/effffffffeg18/dg19/eg5",
  "6/eg11/eg197/7fffff7ff7ffffffffdff7ffddfdg21/dg139/dg17/eg11/dg14/5fffffdg11/eg20/eg23",
  "/dffffffffdg17/dffdg14/dg17/dg215/eg54/dg16/ddg34/ddg259/7g35/7g17/dg51/dg10/ddg17/dg1",
  "6/dfffffddg55/dffffffffddg40/dg54/df5fffdg23/dffff6ffffffff7ff5g30/dg31/7g41/7g17/7g35",
  "/7fffffffffdfdfffffffffdg17/dg35/dg11/dg83/dg55/7g41/7g17/7g145/"]

/-- Packed bitset 10 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask10 : Nat := sunMask% [
  "g118/9fffffffff8fffffbfdg35/bfffffffffdfdfffcfdg27/bfbfff7f7fffffffffbfbfffbf3g11/bfff",
  "ffffffbfbfffffffff7fbg11/7fffbfffffbf3g15/7f7fff3fbfffffffffbf7fffbfafffbf2fffbfbfffbf",
  "bg21/bfbfffff7fff7f7fff7fffffbg17/7f6fffefffffdg11/cfffffefffffefffffdg35/dfffffcfffff",
  "eg17/efffffff5fffff7ffbfffffefffffaff5ffbff7ffffffffdff7g11/cffbff5ffdff6fffff6fffffef",
  "ffffcg21/3f3fff3f3ff3ff3ff33f3ff7ff7g15/bfbff3ff3fffffffff3f3fffffffff7f7fffffffff3f3g",
  "15/7f7fff5fffff3g10/eff2ffffffff73fbffffffff71fbg15/1g11/1fffff7fefffffdg15/7f2g111/1f",
  "5fff3f7ff39ffff11f3ff2ff2ff23fbffcfffff73f3ff33f3ff2ff2g17/3g27/7fffffdfbffffffffbdfbf",
  "fffffffaefbffbfffffdffbffdg11/cg20/bfffdfbfffffbg17/bfffdfdg14/6ffeffffffff7fffffddfff",
  "f55g10/4ffcg15/7fffff5fcfff7g19/eg113/dfff9f9ff7fffffb9fbff6efdff2ag16/3bffff1ff9g11/b",
  "fffff9fff8fdfffcf9g15/eg13/5ff7ff7fffff7fffff5g11/dffdffffffff7fffff5ffbffdff3g48/1f5f",
  "ffdffffdff7ffbbf5fff3ffffddfdfff1f7ffffffff9fffffb9ffff9g12/dfdfff7g142/3fffff5fffff7g",
  "23/7g60/cfffff7g10/44ffff6fffff77ffffefffff57g10/cffffff7g11/cfffff7g245/bf7fffbf3ffff",
  "fffffdffff7ff5g29/5ffb9f9ff3ff3fffbf3fffdfdfffff1g17/3fffefffff6g10/66g11/7g11/7ffff37",
  "ffffeffffff7g11/7fffffefffff6g17/6fffff5f5fffff5ff7ff7ff55f7ff3bf5fff7f3ffffffff53f3ff",
  "7ff3ff5ff5ffbff1ff3ff3g17/5g21/bfbfffbf9fff9fffffbffffbff9ffbbfbfff9f9fffffbffffffff9f",
  "f9g21/9f9fffdg17/bg113/6f3fff4g11/6f2fffef2fffefbfffdg11/7f7g21/4f6fffffag21/7fffff2f3",
  "fff0fffff9fbfff6f6fffef4fffag11/1fbfffffbfffffffff9fffffff3fffff8fff1f8fffcf4g15/2f2ff",
  "fefffff6f7fffffffff6f7ff7ff7ff77g29/7f7ff7ff7fffefefff6fefff6f6g15/efeg14/7fffff2g11/6",
  "fffffefffff7fffff3g17/3g40/"]

/-- Packed bitset 11 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask11 : Nat := sunMask% [
  "g118/dfffffffffafffffbfdg35/bfffffffffdfdg39/7f7g11/bfffffbg47/7g11/3g15/7f7g17/7g11/b",
  "g11/bg23/bg11/7g29/6g21/efffffefffffefffffdg41/cg139/7fff3f7fffff7fffff7ff7g26/7ffffff",
  "fff3f7fffffffff7f7fffffffff3f7g15/7f7fffffffff3g13/7ffffffff73g29/1g11/3fffff7g23/7g22",
  "3/bg20/effbg11/bg14/eg32/bg17/bfffffdg17/eg14/ddg16/6ffeg15/7fffff5g139/dfffdg16/7efdf",
  "f7eg22/7g20/dfffcfffffcfdg35/7fffff7fffffdg11/dg11/7g11/dff7g48/9fdfffdfffffff7fffbfff",
  "ff3g13/7g33/dfffff7g257/eg307/7g20/7ffdg33/9fbff7ff3fffffffffdfffffff1g17/bg221/bfffbf",
  "9fff9g13/9fffffffff9f9fffffbg11/bg27/dg137/4g11/6fffffeg11/dg11/7g23/4g29/7g23/6fefffe",
  "fefffeg13/bg23/3fffffag11/7g15/6g11/ef7fffffffffeffff7fffff7g32/7ff7ffffffefeg27/efeg3",
  "2/6fffffeg29/7g40/"]

/-- Packed bitset 12 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask12 : Nat := sunMask% [
  "g118/bg107/7g17/bg47/7g29/7g29/2g11/bg23/bfffff7fffff7g257/3fffffbfffff7ff7ff7g17/bg29",
  "/7g53/6g20/7g197/2ff2ff3ffbffefffff7ff3ffffffff2ff2g65/bffffffffeffbffffffffdffbffdg11",
  "/eg50/bg23/effffffff7fffffdfffff5g11/6g50/eg119/9g14/6fffff2g23/3ffbg17/dg59/7g11/dg26",
  "/3g50/5g11/7ffbff7ffffffffdffdfffff7ffffffffbg293/eg11/eg17/eg293/7ff7g29/7fffff9ff3ff",
  "bg35/3g227/9g14/bffbffbffbfffffbfffffbffffffffbffbg179/6fffff2fffffbg41/7g53/6fffff6g1",
  "7/bg23/3fffffdg29/2g140/6g11/7g23/7g40/"]

/-- Packed bitset 13 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask13 : Nat := sunMask% [
  "g118/dg17/dg107/bg77/7g17/7g11/3fffffbfffffbg23/bfffff7g176/bg425/2ff2ff3fffffcfffffff",
  "f3g11/2g53/bffffffffbg11/effbffffffffdffbg65/bfffffdg50/6ffeg167/9ff7g11/6fffff2g23/3f",
  "fbg62/7g14/5g11/dg23/dff3g50/dg26/dffdfffff7g314/eg290/7g20/7ff5g29/7fffffbff3ff3g35/3",
  "g221/bfffff9g14/bff9fffffbfffffbfffffbffffffffbffbg161/3g23/2fffffbg101/6g17/bg23/3g15",
  "8/7g17/6fffffeg29/7g40/"]

/-- Packed bitset 14 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask14 : Nat := sunMask% [
  "g128/8fffffbg47/dfdfffffdg33/7f7g17/bg11/bg35/7g11/3g351/3f7fffff7fffbf7ff7g26/7g21/7f",
  "7fffffffff3f7g15/7f7fff7g41/9g29/9fffff7feg21/7f6g123/dg10/effaffeffbffcffffffffbfffff",
  "bffeffag65/bffffffffeffbg11/bg14/eg26/bfffffbg17/bg23/effffffff7fffffdffffffdg10/4g18/",
  "7fffff7fcg153/dffff7effff7g23/7g20/dfffcfdfffcfdg29/5fffff7g23/dg11/7fffffdffffffff7g4",
  "8/9f5fffdfffffff7fffbfffff7g11/bf7ffffffffdg11/dg12/dfffff7g257/cffffeg29/cg326/dfffff",
  "bfffff3g11/dfffff3g17/bfffeg17/eg59/efffffeg17/eg113/bfffffbf9fffdg13/bfffffffff9fffff",
  "ffbffffffffdff9g27/dg17/bg119/cg11/6f6fffefafffffffffdg35/4f6fffffag21/7g23/6fefffefef",
  "ffeg11/dfbg15/dg13/cfff5f8fffcf4g15/6f2fffffffff6f7fffffffffeffff7fffff77g29/7f7ff7ff7",
  "fffefeg27/eg34/7g35/7g40/"]

/-- Packed bitset 15 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask15 : Nat := sunMask% [
  "g108/1f10ff0f901a091a1ff9109e88105f3a323a8f9f5ffc1b5a0a101ag18/4f121e19183bffffff5cf45",
  "e08129e08309a2f120a289218281f8fffffff2812882b3f2aaf1288ffffff2a9e193bf73b3d13397efe6e7",
  "ff75d39120ag13/c128e2812491f1119ffffff0f124fff10080f10082f322a8f1088ff574c0f14f82ff6fa",
  "1f13391ff4084f30191f1008fffbff5ff64e0f1f8a0f10f88f9ba98f9a99affeafff9a89afbaafafbfab8f",
  "9ff9ffffcd8f9acdfffeabffffffbffe89cf9af9dfdeed9f9bdfffffffcfdecf8f9a898f98f8a898f8ffff",
  "fff9def89dfbf9aabffacfdcfcbd9ff998f8f8fafefadddffd98fcf8efbafa99d8f8999fffdcfcfeffffff",
  "8898f80f50f800df3800f62ff5546c005028aafaaaaf726a8453f8005028ffffff11573998ffe84f5038ff",
  "ffff93537ffef46f8ad8aa0050a86f1ff8fffffff9fbfff1100c61500affffffff1119e41308e89c8fffff",
  "ff71331970f50a6f90fc77766ef199fffffccce810aaffffff1f118f14909f14128ffd55fdf010887676ee",
  "bf108ff55fce10108832feaaf1139911ffff5f10f815108e9511dffcf4cc5454ce1010894f102c62bf7af0",
  "128ff1141862f22a733f3bdf1008c5130860180862fe2a51135f50f5085f501a551f19d1115fdcf44c4010",
  "eff01049ff9899a8b8b9a89e9fffffffa8f899afbafbaf9999acfb9da99f99fafebbb99b99b8fc99efdcdd",
  "f9989bbf99dffcfcdfffffffa998994f544c44dffc44564ff5744cfffffff6766ecf744cc4576c44544c66",
  "f66effffff54f44d7f77ffd5544cf7777fdcfccc44f4ce44f46cafb888f5919f201a0fffffff25100d2ff2",
  "2abf108cf413f820110822f6fa31131930f42a6f1018311f99b1115ffcfcfcffffff201028ffb30f02931f",
  "f0930ff99b8f4093ffe2b3ff8fb32fffffff889b8f22f72fffffff1ff78f7f931f11930f95f35f5df74f00",
  "938f44ff4f2f100c609f1c64120fff100e2f100c22322ebf111db4130cff500c22f66e31f39d31f48c7f10",
  "1c3110fcf1f15ffdfcccg18/20921900120ff5300f21100922f22baf1009cc1b09003c09f2f66bb99bb9ff",
  "ffffff101911180991115f5cf5fd00148bg12/22fa3a2232fffbbeabf2322a63fa2aaf322ffffffff6766e",
  "b3f7bb33337b32f66a6f32fa33322affffff7ff66e2233ea33333b2f322b10909844564ff55c4c011008aa",
  "bafacf108acf9b88005008ffffff9113199cf4084f1f1a11100899f15f5df75f04108a001128ff500860f0",
  "18405f1ff37ffbf0540863f26ecf5808c45ff9405108e2fe2af5533950ff084f5218535808d1555ffcfcfe",
  "4456ce445018g114/1ff9191f13ffff333b1f11193f337f9f91f99f13191f11197ff77fff93195ff55d5f1",
  "119ff13199f915f5ff55d1f11fb1f19192f3f6f00901f22322ff1100f00900f22f2ff8f508fccf74ffffff",
  "f26f62f999b9f11f51f6f323f55545f91315f5df44f1034ff01f00f1f94a80c90fa1f92aff190af0f90a82",
  "ab2af8f90a88593a844dfec62f6ae55ffb93af6aa4f94b9f190a891bfff5cf4ec00d0ae0090a81f111d119",
  "519fffffff111191111193f333fff311995335911131933ff3b31131d11f5195f111999999991135f7ff77",
  "ff1f1dbffffff1f1119119199f1f31ff1113ff1111933333bbf333b95ff1955755d33f73b11f39f11f5197",
  "f3159999999f999dfffffff5555ffffffff3f333b33b33bfffffff3333bbbbbbf33733bffffffb7333b337",
  "33bffffffb3333bb3f73b7f333b33333bb333ffffffff3333bb77777f0f301f4490fafffffff51819fffff",
  "f36b23f8f101f9413d82410fd36f63a15131b36f67a4f103c153f18fffffffcf45c05149a4410f80f51880",
  "1d19840530ff5794cf4554c22736f8f5308c55f4c005108f2f72a115f1910f509cf511851510c91515f7df",
  "5fd20518e00590d2f322a3ab23afffffff7322a02100862322b8f10088c9b8800100822fe2affffff50ff0",
  "95f1f18911408951f7f5cf46c00108a0018980f100800d01804120ff11008015408667f6e8f1008c4574c0",
  "11f4833f73bffffff30f518ff121811181f911f5f5cf4cc00108a001008"]

/-- Packed bitset 16 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask16 : Nat := sunMask% [
  "g108/0f10ff0f901a08121ff9101a08101f2a323a8f1f1ffc131a08101ag18/4f101a19101bffffff5cf45",
  "e08109a08101a2f1208289218281f0fffffff2812082a3f2aaf1208ffffff2812093bf73b3913197ef66e7",
  "ff75d391208g13/8128a2812091f1119ffffff0f120fff10080f10082f322a8f1008ff574c0f10f82ff6fa",
  "1f13191ff4084f10191f1008ffbbff5ff44c0f1f8a0f10f88f9a898f9a99affaafff9a89afbaafafbfab8f",
  "9ff9ffdfcd8f9a89fffeabffffff9ffe89cf9af9dfdecd9f9bdfffffffcfdecf8f9a898f98f88898f8ffff",
  "fff998f899f9f9aabffacfdcfc9d9ff988f8f8fafefadddffd98fcf8efbafa9998f8999fffdcfcfcffffff",
  "8898f80f50f800df3800f22ff5546c005028aafaaaaf722a8453f8005028ffffff11533998ffa84f5038ff",
  "ffff91517ffcf46f88d8aa0050286f1ff8fffffff9fbfff11008601008ffffffff1119e41308e8988fffff",
  "ff71131970f4086f10f877766ef1115ffffccc60108affffff1f108f10909f10128ff555ddf010887676ee",
  "9f108ff45fcc10108832f6aaf1139911ffff5f10f81110889111dffcf4cc5454ce1010894f100862bf3af0",
  "120ff1100862f22a733f3bcf1008c4130840100862f62a51131f50f4084f1018511f19d1115f5cf44c4010",
  "8ff01009ff9899a89899a89a9fffffffa8f899afbabbaf9899acfb99a89f99aafebbb99b99b8fc99efdcdd",
  "f99899b999dffcfcddffffffa898994f544c44dffc44564ff5544cfffffff6766ecf544cc4574c44544c66",
  "f66effffff54f44d7f77ff55544cf7777fdcfccc44f4ce44f44caf9888f1911f20120fffffff2010092ff2",
  "2aaf1008f413f820100822f6fa31131930f4086f1018311f19b1115ffcfcfcffffff201008ff930f00931f",
  "f0930ff99b8f0093ff22b3ff8f930fffffff889b8f22f72fffffff1ff70f4f931f11930f91f35f5cf74f00",
  "938f44df4f2f100c209f1c20120fff100c2f100c22322ebf111da4130cff100c22f62e31f31d30f40c6f10",
  "1c3110fcf1f15ffcfcccg18/00901900120ff1100f00100922f22b8f1009841309001009f2f62b999b99ff",
  "ffffff101911100991115f5cf4fd00108bg12/22f23a2232fffbbaaaf2322a22f22aaf322ffffffff6766e",
  "33f73b33333b32f62a6f32fa33322affffff7ff66e2232aa33333b2f322a00901844564ff5544c001008aa",
  "bafa8f10088f9b88001008ffffff11131910f4084f1f1811100891f15f5df55f00108a001008ff500840f0",
  "18405f0ff37ffaf0500862f22acf5008c45ff940500862f62af1531950ff084f5018515008d1515ffcfcfc",
  "4454ce405008g114/1ff1191f13ffff333b1f11193f333b9f11f99f13191f11197ff77fff13195ff55d5f1",
  "119ff11199f115f5ff55d1f11fb1f11192f3f2f00901f22322ff1100f00100f22f2ff8f100fc4f74ffffff",
  "f22f62f999b9f11f51f6f323f55544f91115f5cf44f0010ff00f00f0f90a80090b80f92aff190af0f90a82",
  "2b2af8f90a88493a844dfec22f6aa11ffb932f6aa4f90b9f190a8919fff5cf4ec0090aa0090a81f1119119",
  "119fffffff111191111193f333fff111995131911111933f73b11131911f5195f111999999991115f7ff77",
  "ff1f19bffffff1f1119119119f1f31ff1111ff1111933333bbf333b95ff1955555d33f73b11f31f11f5195",
  "f1119999999f999dfffffff5555dfffffff3f333b33b33bfffffff3333bbbbbbf33333bffffffb7333b333",
  "33bffffff33333b33f73b7f333b33333bb3337fffffff3333bb77777f0f101f0490f8fffffff51018fffff",
  "f26323f8f101f8413180410f926f63a15131936f63a4f1018151f18fffffffcf45c04109a0410f80f51080",
  "0d11800530ff15108f4554c22732f8f5108c45f4c005108f2f72a115f1910f5094f511811510891515f5cf",
  "5fd00518a0051092f322a22b23afffffff3322a00100822322b8f10088c9b8800100822f62affffff10ff0",
  "94f1f18111008911f5f5cf44c00108a0010080f100800901800120ff11008001008667f6e8f1008c4574c0",
  "01f0833f73bffffff10f408ff101811100f911f5f5cf44c00108a001008"]

/-- Packed bitset 17 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask17 : Nat := sunMask% [
  "g117/9befffb3ffffffefff37ffff37affff7g40/dg11/7g11/3bg28/6bg10/7g17/73fffffbffffeg35/6",
  "7fffff99fffffffffbg11/10ffffabffff088g15/6feffffb9fff42cfffffffff5fdfffffffff66effffff",
  "fff3g59/eg11/eg45/afbg17/bfffbg11/dg11/afefffffffffcfeg23/eg127/8g16/4dg19/5fbg18/59f8",
  "fdaag11/eg139/afffeg13/2f62ff3ffbbfffcfaf7f73ffffffff2ff2ag33/6fcfffffffffe6fffff99faf",
  "bbffbffbg10/99ffffbfbfff999g13/efeffffff9df8fcb9g11/bfffffffffefffffffffbfbbfffffdcfcf",
  "ffeg10/eefffffff7f7fffff5fdg13/6f6fffffffff4f4edfffffffff5fcg11/dg10/efffffbbfffffffff",
  "bbffffffff7f2ag10/eeeg13/2f6faffff3bf2f63g44/aff9g11/dff6f7fff2fffffff7eg14/3f7ag10/7a",
  "g10/3g11/7fffffffffeffefffff1ffffffff7f3ffffff5ffff00g10/11ffdfb9g17/9ff3g13/1g11/eeg2",
  "3/ddfff37fffff5ffff15ffff37bffff5dfdff5g10/77bg21/dg11/7g129/cfffcg11/dfffffffafffag35",
  "/8g31/afffffffffdg19/7f6fff7f6fffffffdf7g23/7fffdg11/dfffffffffeg11/6g222/7g20/7fd5g10",
  "/19g14/7f77fffff9ff3f73g32/bf33ffffffafffbfefff3g11/2fffff2fffff3fffff7g11/6fefffffffa",
  "fffefffffffff7fafffffffff6fffffffffaf6ffffff5dg16/5df3f11ffff33ffff399fff35ffffffff7ff",
  "7fffff1ff3ff3g10/bf9fffffffff77g17/3bf9fb9g14/bfb9ff3f33bfff33bf5ff1ffffffff3f73bffff9",
  "g16/bfdg139/cf9g12/7dfffffffefb3ffffc7g14/efefag23/8fffffffff67g10/2ffffffdffffbdcfffb",
  "bfffff4cfff74ffffbg12/dg11/abffff99ffff2bfffffffff3fcfffffffff7fdfffffffffb6g114/efafb",
  "fef7f3fffffffff3f6eff6fffefff3effff7fffffffffbf7fffffffff3f7g11/bg11/7fefffffffaf6ff"]

/-- Packed bitset 18 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask18 : Nat := sunMask% [
  "g117/dbg125/bg35/bffffeg35/e7fffffdg23/0g10/c8g16/effffffbfffff7g94/eg11/eg95/eg222/5g",
  "179/2g14/7ff3g65/9g23/9g10/d9g23/9g41/bfffffdg50/6g11/7ffeg41/bg23/bg26/3ffffffff3ff7f",
  "f3g47/9g44/3ffbg62/7g14/1g10/d9fffffdg17/9ff7g50/dfffff7g11/5g11/dfffffdg320/7g23/7g26",
  "0/7g23/5g26/7ff7fffff9ff3ff3g35/3g58/eg47/eg114/bg23/9g17/9g11/bg196/cg17/eg78/4g17/dg",
  "23/2g158/7g53/3g37/eff"]

/-- Packed bitset 19 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask19 : Nat := sunMask% [
  "g117/dg23/77fffff7g52/7g11/7bg28/7bg28/73fffffbg40/67g29/8ffffebffffd9g28/cag10/dg11/e",
  "eg70/eg11/eg69/bg23/bg11/efeg23/eg144/4g41/dffffdag173/affbg23/ag37/6g11/e6g11/bg17/9g",
  "11/bg52/efffffffffbg26/effffffff7fffffffdg15/6f6fffffffff6f4eg10/5g53/7ag10/eeg14/2f6f",
  "fffff7ff6f6bg47/bg11/dg32/3ffbg11/bg32/eg19/7g12/8g10/59fffffdg17/bff7g13/5g11/eeg35/5",
  "ffff7dffff7g12/dg10/77g34/7g582/dg10/59g16/77fffff9ffff7bg34/73g16/7g11/7fffff6fffff7g",
  "17/6fffffffffeg13/7g21/eg31/7bfffff3ffff79g17/7fffff1fffff3g22/77g41/9ff3fffffff73ffff",
  "f9ffffffff7f73fffff9g160/dg24/bg58/77g10/7g24/4fffffcg17/dg17/bfffff6g22/7g12/6g137/ef",
  "feg71/efeff"]

/-- Packed bitset 20 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask20 : Nat := sunMask% [
  "g117/9g95/bg59/77g46/67ffffffdg22/cg10/1d9g23/dfff46g12/dg21/3g59/eg11/eg45/afbg57/efe",
  "g210/dg158/afffeg16/eg10/cfag13/efffeg45/e6ffffffdfafbg18/dg10/9fdg22/ddfafcg35/bfffff",
  "ffffefffeg27/5fdg13/6f6fffffffff6f4eg12/cg52/eg10/eeeg13/2f6ffffff7bf2f6g45/ag47/3ffeg",
  "44/effeg16/7g23/5dfffffdg20/7g80/7g16/77g370/6g246/dg10/1dg14/7f77fffffdff3f7g35/37g10",
  "/bfffff7g23/3g17/6g186/dg17/dg36/dg141/9g29/d7g42/9g21/3g11/bfcg16/cg17/dg17/d9ffff6g3",
  "5/6g114/eg22/eg11/effff7g21/7f7g33/ef6ff"]

/-- Packed bitset 21 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask21 : Nat := sunMask% [
  "g117/dbg125/bg29/3fffffbg40/e7g28/d2ffffebffffc9g28/d3g22/eeg70/eg11/eg69/bg11/dg23/cg",
  "170/4g20/7g20/5g179/2ff3ffbffffffff7ff3ffffffff2g65/bg14/bg10/d9g14/efeg35/eg12/bg23/e",
  "ffffffff7fffffffdg15/6fefffffffff4fceg35/eg29/bg26/3ffffffff3ff7ffbg47/9g11/dffffffff2",
  "g23/3ffbg11/bg32/eg17/7g13/d2g10/d1ffdffbg17/bff3g25/eeg23/dg11/5fffff7g11/dfffff7g200",
  "/ag71/eg355/d7g26/7ff7fffff9ff3ffbg35/3g34/eg23/efffffffffag25/eg36/5fffff7fffff3g11/7",
  "ffffffff7ff7fffff1ff3ff3g47/9g17/bffbffbfffffbfffffbffffffffbffbg179/7g11/3g95/4fffff6",
  "g41/6g35/6g122/7g17/6g35/3g35/efeff"]

/-- Packed bitset 22 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask22 : Nat := sunMask% [
  "g117/3fffffefffffefefffffffff27ag10/7bg45/7feffffbefff2befffffe3fff3e7g11/3ffffeffff7e",
  "fffffeg12/3fff3f3fff3f7fff7eg10/3g17/beffff7ffffbfbg21/bffffffaffffbg30/aafffffffffbaa",
  "g10/eefffffffffbffffffffbffbbbfffeeffffeefbffbffbfffabfffffbg16/ebffffffbffeag29/effff",
  "fafffffffbafbg14/bffbffbafffefffefebg12/bfffeffffffbffefefffffffffbfefffffffefffefffff",
  "ffafafefffefaffff3afffeeffffe6efffafafffaaafffeeffffffbg15/73bffffeg22/76ffffffafff3ae",
  "7g18/7ff7f77f6g36/bg14/7f7eg14/bffag14/6fffffff7fffffffff2f6faf6fefefffag23/3fbg13/7f7",
  "fefffffffef7fef7fffffff2ff7ffffe7afffefffffffffe7f7afefe7bff3g20/affff7fff7fffffbeg10/",
  "3g10/77e7ffffffef67fffffffbafbbffeg16/bffffbfffffbfffbbffffffffbffbbbffbbbffffbbg10/bb",
  "fffffffeg11/bfbff7ffffff7ffff7ff7fff7ff7g22/77fffffff77g10/7ff77ffffffff7f77g13/77g13/",
  "bfbf7f3bffeffeg10/6ffbff32afffaeefffffbffffffb2fffafff77fbffeaeg39/7fffaff3ffff7ffffff",
  "effff3fffef7ffffffeg14/affag11/ag11/6g10/77ffbffaffeff6f7ff6feffff3e7ef7g15/2f62efffff",
  "ffff7bfffffff32ff6e3ff7bfbfffaeg22/eeg18/baf37bfef6efffff6fbbf2ffbbf33bfffefbfffbbbg10",
  "/7bbffbbbg12/bffb3ffffffffef7g20/7fff3bg13/bfffb7bff7bg18/bbfffb3fff7b3ffffbffffffbfff",
  "3bg12/bbfffbfbffff7ff6g17/efef3f6ffbbfafafffaeffffbbbg12/bff37ffff72fffffffbff3fffffff",
  "f7ff77f3ffffffff76efffffefffffeg22/efffffeeg16/eeg40/eefffffeg118/7f7ff7ffffff7f7ff7g1",
  "7/77fffffff7fff7ffff77f7ff77g10/77g23/7f7ffffffff77ffef7ffffffeffef3ff7ffffffffbeg14/e",
  "ff2fffffff7ff7bg10/77g13/7ffffffff32ffffffbbffbfbg18/bffbfffffbg25/bfffffbfffffffffbg1",
  "4/bg11/7ffbg23/3fbg24/3bfffbbffbff7ff7g44/bg18/bfffb33fffbfffffbg12/37ff3b3ff7bg13/bff",
  "fbbg13/7g118/7ff3ff7ff3fbg18/bffbbffffbg14/3fff3f3ff33g13/bfff3bfffffffff7ff3fffbbfff3",
  "ff7fffff73fffafffffff7ff6efeffff73fb7ffffbfbffff7g19/7fff7g10/baeffffff7fffff77fffffaf",
  "b2g112/bfabffbfbfefeeffffeeebbfefaffffeeg18/bbfffbffffffbffffbg19/effeebbffeafbffff"]

/-- Packed bitset 23 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask23 : Nat := sunMask% [
  "g131/eg10/7eg10/7g48/eg10/bffffffeg18/bg10/eg24/bg10/eg41/bg28/bg36/eg11/eg10/eg23/bbg",
  "12/bg81/bffffffffag16/bfffffbbg10/bg12/bfffeg11/eg19/eg38/7g41/7g43/7g142/eg47/eg11/eg",
  "17/efafffeg10/7f7ffffffbff3g20/affff7fff7g29/7g11/7ffffffffeffbg19/bffffbfffffbffffbg1",
  "1/bfbfffbg26/eg70/7g11/7fff7g71/3ffffffeg13/bffffffff7fffffeeg43/affbg11/eg32/affag11/",
  "eg35/7g14/eg17/2ff3g19/3eff6fbfffbg29/eg24/bg10/7fbfffffbffffbfffffbfffffbg10/7fbfffbg",
  "174/eg11/eg28/7fffff7g35/7ffffffefffffeg29/eg196/7g23/7g11/7fffff7g41/7f7g12/eg44/7g47",
  "/3g12/bg53/bg42/7g53/7bg83/7g26/3f3fffbg151/7g53/7g53/7ffffffbfffag11/efffffffbfffffff",
  "ffbg24/7g16/effffff7g130/eg18/bg10/eg18/bbg35/eg16/"]

/-- Packed bitset 24 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask24 : Nat := sunMask% [
  "g117/bfafffefffffffeffffdffff27affff7fffff5g46/65g10/3ffbffafag18/3ff2g13/ag12/3fffff3",
  "fff7b7ffffeffffffbff3fbg21/37fbff77bg21/3efbffe7bfff3g24/7fbff66efffffffff7g11/6eg10/3",
  "ffdffffdfffffffffefffffffdg17/dffffddfffffffffeg11/eddffffffdffffdg31/afbg13/cbffbffbb",
  "g10/bg12/bfffedffffdfefefcg18/dg125/7g21/dg16/7fffff75g17/dffeg13/7g49/dfffeg11/ag17/e",
  "fffffffdg27/efdg15/7fcfafffag10/7ffffeeffbfffbg19/ag27/9fffffffff66cfffffffff77ffffaf9",
  "fafbg14/bffbdfbffffbfffff9fffbddfffffffbffffbffffffeffd9g11/bfffffffefedffffffffbfbfff",
  "ffffffefffcg10/ccfffffff6fffeffffccg12/76f6ffffffff56f6cdfffffffff7feffffffdfffddg12/b",
  "ffbfbg18/bff2effff37ffffeeeg12/b2f6feffff7fb6f67ag39/7fffafffffff7ffffffdg16/b6g13/72f",
  "fefffffff5fffcg10/7ffffffffdff75g11/7ffff65ffffffffef6g11/eg11/7dg13/bafeefbfffffb7g13",
  "/7g11/eeg22/bfbg10/7ffff3fffff37bfff77ffffbfbfffffffff7g35/7g145/effffdffffffaffffdfff",
  "fffbg12/bfff5fffff5affffffbg11/7fffdg16/6feg21/6fffffefefffffeg24/7ffffeg11/eg21/7g125",
  "/7ffffff7f7ff7g17/75fffffff7ff7ffffff5f7ff7g11/7g12/dg11/7f7fff7g10/7ffffffff1ff7dffbf",
  "ffffff3dg16/7ffdfffdf9ff7dfffffffdg11/5ff7fffffffffbf37ffff6fafffbfafff6ffffffff7ff2ff",
  "bef3fffff3g14/7ff6fefffffbfefffefffffffff3fbg24/5fffddg16/ddfff3fffffb7g19/7bffff7fff5",
  "ffff75g19/7ff77g40/bdff7f77ffff37bffffddffffff37f7ff3g17/bffbfdg132/3ffffffffbg13/dfff",
  "fffbffbffffff7ffff3fdffffff3fffffbfff7g13/dffffbfffffffff7g11/3ff7ff7dffbfff8feffeffff",
  "f4cffffcfbafbfffff359ffff5dfffffff2f7ee3fff5937ff59fffffffffbfcffffff7ff7g12/7g109/bff",
  "bfefffffffff7ffffff7f3fffeff6ff7efffffffff77fffffffbbg11/7f7g11/bfffffffffefefefffffff",
  "bf77f"]

/-- Packed bitset 25 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask25 : Nat := sunMask% [
  "g117/bfag93/bg43/ag23/bg17/bg21/7g30/eg10/3g24/7ffff76g10/7g12/eg10/3g17/eg41/eg11/eg4",
  "5/afbg45/bg224/dg158/bfffbg16/eg26/eg37/efefffffffff77ffffffffeg20/dg12/dg25/eg23/efeg",
  "21/efffeg29/dg13/6f6fffffffff6f6g11/7feg11/dg40/eg10/efeg13/2f6feffff7ff6f67g44/ag47/3",
  "ffeg53/5ffffffffef6g23/7dg16/eeffffffff7g13/7g11/eeg24/bg27/7g17/7g371/7g222/7g23/dg10",
  "/3dg16/7ffffffdffff7g35/37ffffffefffbfbfff6g23/3g17/6fefffffbg15/7fbg28/ddg58/5fffff7g",
  "23/7g41/dg17/dffffffff7f7g23/bfdg141/bg30/7ffffbg37/bg21/3g13/8feffeg11/cg17/dffffffff",
  "2ffefffff59f7ff7g12/cg22/7g114/eg22/eg16/77g20/7f7g11/bfffffffffeg13/77f"]

/-- Packed bitset 26 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask26 : Nat := sunMask% [
  "g119/ag34/7g47/7g18/eg18/bg16/bg12/bfffffbffffbg17/bg29/bg60/bfffeg23/eg13/dffffdg35/d",
  "g28/dfffffffdffffdg31/ag16/bg17/bg12/bfffeg359/dg17/cfbg14/7g32/ag27/dg10/7eg10/7fffff",
  "fffeg33/dg28/dg20/effdg24/dg42/77g10/5fffdg23/ddg17/bg35/eg12/b2fffeffff7fbg48/ag14/dg",
  "32/affeg11/cg35/7fffff5ffffffffeg26/dg13/beffefbfffffbg27/eg24/bg10/7g24/bg215/bg12/bf",
  "ff5fffffdfffffffbg11/7fffdg18/eg35/eg24/7g171/7g23/7g17/5g41/7fffff7g19/1g15/dg25/bg11",
  "/dg27/7g12/bg53/bg42/dffffdg48/7bg106/b7ffff3g17/bffffdg186/7g23/dg33/dffbfff8g10/4g17",
  "/d9ffff7g13/7fff7f7fff5g12/cffffff7g15/7g114/eg16/7f3g21/7fffffffbg36/eg14/7f"]

/-- Packed bitset 27 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask27 : Nat := sunMask% [
  "g119/ag96/bffffeg18/bg16/ag12/bfffffbffffbg17/bg94/eg23/eg13/dg77/dg36/ag34/bg12/bfffe",
  "dg378/bfffbg43/eg27/dg10/7eg10/7ffffffffeg33/dg25/effdg20/eg23/efffcg43/6g11/6ffdg12/e",
  "g11/dg12/bg40/eg12/b2fffeffff7ff6ff7g44/ag46/73ffeg47/7fffff5ffffffffeg26/dg13/baffefb",
  "ffffff7g26/eg24/bg264/bfff5fffffdfffffffbg11/7g257/7g21/5fffffff7fffffffff5g162/bg47/e",
  "fffffbg17/bg24/dffffdg48/7bg106/b7ffff3g17/bffffdg132/bg53/3fffffbfff7g13/dffffbg28/df",
  "fffff8feffeg23/d9g13/2ffee7fff5df7ff5g12/cffffff7g15/7g109/bffffeg18/3g21/7fffffffbg12",
  "/7g23/eg14/7f"]

/-- Packed bitset 28 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask28 : Nat := sunMask% [
  "g117/bg13/efffffffff37ag57/7g11/3fffffffag21/6g13/ag29/eg11/bg21/7fffffffbg21/bfffffeg",
  "35/eeeg22/eg10/bfffffffdfffffffffefffffffdg17/dffffdg10/eg11/efdg11/dg31/afbg17/bfffbg",
  "23/bg11/efeg192/7g84/dfffeg11/eg25/dg29/dg19/afffeg15/efffbg23/eg27/dfffffffff7fefffff",
  "ffff77ffffffbfafbg17/bfffffffbfffff9fffbfffffffffbg11/efff9g11/bfffffffeffdffffffffbfb",
  "fffffffffefffeg10/eeg31/6f6fffffffff6f6edfffffffff7feg10/ddg17/bg21/2ffffff7ffffeeeg13",
  "/2f6feffff7ff6f6fbg43/afffffff7ffffffdg17/eg14/3ffeg11/eg22/75g11/7g14/ef7g11/eg12/dg1",
  "4/afeeffffffff7g13/7g12/eg24/bg10/7ffff3fffff37bg21/7g193/affffdg23/5fffff7ag22/dg244/",
  "7ffffff7ffff7g17/75g17/5ffff7g11/7g12/dg28/7g11/7fffbffffffffdg16/7g11/7g23/7g11/37fff",
  "fffafffbfafffeg11/afffefbg23/efefffffbfefffeg11/bg29/dg21/3fffffbg21/bg79/bfff7g23/7f7",
  "g23/bfdg141/bg13/dfffffffffbg49/bfffffffff7g11/3g13/8g10/4cfffffffaffffffffd9ffff5g17/",
  "7bffff7g12/cg22/7g114/eg25/efffeg55/eg16/"]

/-- Packed bitset 29 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask29 : Nat := sunMask% [
  "g116/b5ffffbfbffffdffffb57fffb73fffff7fffbf7g27/b73fffff7g10/5g10/bdfffffefffeff7ffabf",
  "affffffffa37efffffffff37ag16/73fff3f3fffff6ffff77fff373g20/b377ffffdg10/beefffbd9fffbd",
  "afffbebfffbc8fffffeg22/cafffbc9fffbd8g10/ecg10/cg10/bf9ffffeaffffeefffbfafffbfbg11/eg1",
  "0/eag10/eafffbg11/bg17/bf8ffffcfffabg12/efffffffffbbffffffcfffdbg10/bfffffdg12/bffffff",
  "dffffbffffefeg17/efff0ff3ff6f6eff7fc6ff6f56ffafebffffe6ff5f7g15/dff3g10/43g16/46ffffff",
  "ff0f4ag20/93f0ff3f5g15/4f7ag14/9bf9ffff52fffb4ffff77efffbdg23/dfff4b59ff73fbffd7dfff23",
  "5ffff7fffff34g15/3feaff93f9fffffffff35ffff75afff35fffdf5dffffffff134cffffcfff2bffff237",
  "fff33f3ff2f72ff3bfbffffffff7372ffffffff2ff2ff93f5ffff5ffff753fff3f1fff35fffcf4cfffffff",
  "f03c4ffffffff8fdbffaffbffffffffefffffffefffffd9ffcffbffffffffefeg24/9ffffdfffcfcdg10/e",
  "dffffcfffffffff676eff7feeffffffff676fffffccff4f7effffffff7f7g11/4efff77ffff75cfff7ffff",
  "cfccffffffff5f4effffdg12/bffffffff7753fffffffff77fff577fffffffff3f7fffd7f5ffff5bfff751",
  "fff7f9ffffdg27/2ff1ff3bfbffdbf9ff3bffff2bfffffff7g14/2ff3g11/bfffff5fffbg10/dff5ffffff",
  "ff6ff5ffffcfff0ff1ff676efffffffff752ff2763fff751ffc7f2ffffffff3f77ff9ffbffff4ffff7e3ff",
  "f75g11/eeg21/bf5ff236eff5ff5ff3f77ff7f77fff3ffffcbg10/2fe6ff9bg11/365fff3f4fff37fffcf7",
  "g125/efffbb7bffffffff5fdfff3f5affbbeffffb48g20/9bf9ffff4afffbf9fffb59ffff5fffdffdfffff",
  "fffdfdeffffdfffag11/bfffffafffffbfffffffdfffdg11/ag25/dfffffdg17/dg120/3ffff7ffff3f3ff",
  "ff73fff777fffb7ffff777g10/77fffbfbffff77fffbfbfffbfffffb7g18/bffffffff2b73ff236fff13ff",
  "ff2b56fffffffff7f8ffcf76ffffffff7f73g10/7bfff363fff755fff37fffdf4g11/50ffffefffcb7ffff",
  "b6fff5beffffb7ffffb6fffff6fffdf7fffffffffef6fffdfffffff6ffffbfffffb7ffffbg16/4fffffffd",
  "g15/37fbff7b77fffb73fff373g14/3ff3ff9ff1ffff73fffbffffffdffff77g27/1f79ff3g11/37f3ff37",
  "f3fff773ff5ffbffffffff3f7bff9ff9ffff7ffff777fffffdg32/3b73ffffffff7fffffbbfbff3777g10/",
  "7g15/bff3ffff7ffff777fff373fff37g15/7777ffffdfffff5g10/7d3g11/3fff7g18/7bfffffbffff7ff",
  "fff53fff7f3g10/77fffffffff75fffffdfffffd9fffffffff7d4ffffdefffffffff7f0fff7f6g17/9ffff",
  "f6fff7f9ffffd8ffffdfffffdg10/7d0g112/efffafffffebeeffbfeeffbffefffffffffbeeffeffeg27/b",
  "eg10/bffffeffeffffffffbbfff"]

/-- Packed bitset 30 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask30 : Nat := sunMask% [
  "g124/bg11/7fffff7fffff7g77/7g47/3fffffbg41/7g29/afffffbfffffbg29/bg176/bg11/dg11/bg182",
  "/0ff3g17/5ffbg17/dfffffeg158/3g11/2ff2ff3ffbffffffff7ff3ffffffff2ff2g35/cg26/bffbg23/9",
  "ffdg11/eg38/dg35/effffffff7g23/7g14/eg23/dg11/eg26/7ff3g26/3ffffffff7g53/9g11/9fffffff",
  "fag23/bffbg11/bg32/eg17/7g14/2ff2ffffffff1ffdffbg17/bg29/eg23/5ff3ffffffff5ff3ff7g26/3",
  "g185/7fffffbg428/7g29/7g11/bg35/3g131/bff7ff7fffff3g20/7ff7fffff9fffff3g47/9ff3g11/bff",
  "bffbffffffff3ff5ffbffffffff3ffbfffff9g173/3g11/3g59/7g35/4fffffeg35/9fffff6g35/2g217/"]

/-- Packed bitset 31 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask31 : Nat := sunMask% [
  "g117/dg23/77g58/7g41/7g11/7g17/73fffffbg40/77g28/dffffffbffffddg28/dag10/dg36/dg46/eg1",
  "1/eg45/ag23/bg23/bg182/7g22/7bg17/bfffffag10/7g33/eg19/5g11/4g41/7g11/7fffffffffbfefff",
  "ffffffag23/bffbg20/ag37/7cg10/e6ffffffffaffbg29/dfffffbg47/dg35/eg32/7f7g11/4eg10/5g12",
  "/dg11/eg28/7g27/3f7ffffff7ffff7bg44/aff9g11/dg17/7g14/affbg11/bg23/5ffffffffeff7g16/7g",
  "11/dfffafebffff55fffffbffffffffbffffffffbg29/eg23/dffff7ffffff5ffff7fffff7g24/7g34/7g1",
  "53/bffffffffdg23/9fffffbg23/dg352/7g24/cg16/73g10/7bg34/72g16/7g11/7fffff6fffff7fffff7",
  "g11/6g23/7g21/eg31/7g11/7g15/3g59/bg23/3fffffff77g14/7f7bfffff9g160/dg24/bg58/77g10/7g",
  "11/ddg11/4ffffdg18/7g17/bfffff6g10/dg24/2g131/eg80/bffff"]

/-- Packed bitset 32 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask32 : Nat := sunMask% [
  "ffffff4f4fcc4f4fc44f4ff4ffcf4c4f4fcf5f5f557f7ff7ff4f64ffff446f4f4f4f4f465f5ff56fef6f4f",
  "ff7f6fff44ffffff6fcf44g12/ccfffc45cff44fcf4c66efe675df5766ef6764cff455ff5566ef66cfcf44",
  "ffffffefef6644cf5f44ff44ffffff6ccf44ffffffedcfdc444fd4cd4ff45fdf5d444fd4555f55666f76cc",
  "cfdd55ff5f44cf544f4f546f4ff57f6f76555f5f44ff74g126/efffdfecffdcedffffefffdcffffdcfdffd",
  "dfefffeeeffdfecffdceffffcefffdcfdfffdfffffeecffdfecffdcffffffecfffcffffff6f6f6e4e4fc6f",
  "fffff4fcf4efc5ff67f7f777fff774c4f4f4cffc6fd5ff74f4f464e4ff66f6f66cc4f5f6eff66ffffff6c4",
  "f66ffffff55ff5d55ffd5dd5ff55fdf5d755fd5555f55777f775f5f75g12/5fff55755ff5ffffffdddfdf7",
  "dff55g24/445fef45ffff4fdf5f555fdfffffffeeffef445fff44ff4f6f7f6f4fdf4f44dfff6f7f6f47ff5",
  "fccg10/6e7f6fffffff45ff6f44ffcf55fff6cfff4e44ffc6dfff5766ff66ffffff45ff4ef4ff4f4fff46f",
  "ffff76fff6666ff7f44ff46ffffff6cff5ffffffff76feef44fe4f55ff5ffffccf44fc4f77ff7f6ffe6f44",
  "ff4f4fff4f77fe6ff4fc4f55ff5ff6fe6f5ffdff4ffcffffffffc4fc4ffffffcdcfccfccfcccdcffeffcfc",
  "ccecfccfddfdfeeeffecccfccccffccffffffcfcfccdcfffcefefeedfdfdfccffccffffffefcfdcg114/55",
  "ff6fdecfcc7feff65fcf4cffffff555f57766f675c4f447fff44554f4f5f5f44df4ff47fef66544f5f54ff",
  "44ffffff7c4f44ffffff6f6f6f4c4fcf4d4fff4fcf4fcccfef5d7f7f7f7f7fcc4f4f4cff4fffffff7fff6f",
  "5d7g10/c6f5fcdff4fffffffee4f4fffffff45ffcc44ffccffffff5fffdcf4ffcff5ffdd67ffee55ffddf5",
  "ffdd44ffcc4fffcc66fffe6fffeeffffff44ffecg18/454fdcffffff55fff54fcf5c454fd4555f557f7f77",
  "5f4ff444ff54ffffff6f6f76444ff4efeffe444f5f66ff7g19/676f6f66ffefefefff6fff6f676fef777f7",
  "f666f6f66ef6f66ff6f666f6f6f6f6f66ffff6f6fff66ef7f66ff6fffffff6eff6ffffffff54f4effcfdef",
  "5fff7ffcf4ef45fd6ff5f57ffffffff4f4ff4ff46f64f46ff4f47f44ff6ffef6ef44f5fffffcefffffffcf",
  "f46ffffffffefeefeffeeffcffcffcfccfccfccfddfdfffffeefccfccfffffffeefefffcfcdfccffcfffff",
  "ffcdfdffcffccffffffffcfccffffffff5ffffcffecf55ff4ffdf7df67fe6f55f75f67f76f45f65f7ff66f",
  "45f64ff5f64fdfffcff7f66f67f7ff4ffe4fffffffcff64ffffff4f4f4ccfcffc4f6ff44fcf4c4f4fc45fd",
  "ff56f6f664f4f444ffff64fff444fff444f4ff46f6f664f4f5fcfffccffffff6f4f44ffffff7f7f7f5d5fd",
  "55f5fff5fdf5d5d5fd55d5f7f7fff775d5fd55fff55ffffff5f5f555d5ff77f7f775d5f7f5dff55ffffff7",
  "d5f55ffffffcdcfcecdcfecedcffccfcfcccfcfecdddfddefffeecdcfccfdffcccdcfceefffeeffeffeefe",
  "feecdcfdfcdffdfffffffedcfcfffffffefefeeecdfceedcffecfcfcefccfcefddfdfeeefeeg10/eecfcfc",
  "eefcfcg13/cccfdfcfffceffffffffcfceffffff454f4f444fcff57ff54fcfccffffffd55ff566fff644ef",
  "4e44ff44ffffff4f4f45444ff46f6f66444f5f46ff64ffffff6e4f44ffffff576f4fffffff5f6ff65fcf4e",
  "5f4fcf555f57766f6654ff4e54fff6544f4f7f4f4e555ff77f6ff6dccfdffcffcfffffff7d4f46ffffff55",
  "cf4c744fc4574ff45fcf6cd64fc4555f55ff6f66ffffff54ff54766f667f6f66544ff4ff6f7654cf5f55ff",
  "44ffffff7c4f44ffffff4f6f4cg12/4fdf4c46ffc4577f55666f66f64f4c57fff557df5dffffff564ff46f",
  "6ff6564f5f46ff44fffffffe4f64ffffff7d7f5fffffff757ff77fff5f777ff7f57f5f77ff77757f57ffff",
  "fff5ff577f7f57f57ff77f7f77757f5f75ff5fffffff7d7f5fffffff454f4c4f4fd4454ff44fcf4c454fe4",
  "7f7f77666f66ffffff45ffc4ffffff4f4f4f444ff47f7ff7744f5f4fff44ffffff6cff4c"]

/-- Packed bitset 33 in the quad geo3r10neg x certificate. -/
noncomputable def certificateQuadGeo3R10NegXMask33 : Nat := sunMask% [
  "ffffff4f4f4c4f4fc44f4ff4ffcf4c4f4fcf5f5f557f7ff7ff4f64ffff444f4f4f4f4f465f5ff56f6f6f4f",
  "ff7f4fff44ffffff6f4f44g12/ccfffc45cff44fcf4c66efe655df5766ef6744cff455ff5566ef664fcf44",
  "ffffff6fef6644cf5f44ff44ffffff6ccf44ffffffcdcfdc444fd4454ff45fdf5d444fd4555f55666f76cc",
  "cfdd55ff5f444f544f4f544f4ff57f6f76555f5f44ff74g126/edffdfecffdcedffffefffdcffffdcfdffd",
  "dfefffeeeffdfecffdceffffcefffdcfdfffdfffffeecffdfecffdcffffffecfffcffffff6f6f6e4c4fc6f",
  "fffff4fcf4efc5ff67f7f777f7f774c4f4f4cff46fd5ff74f4f464e4ff66f6f664c4f5f6eff66ffffff6c4",
  "f66ffffff55ff5d55ffd5555ff55fdf5d555fd5555f55777f775f5f75g12/5fff55555ff5ffffffdddfdf5",
  "5ff55g24/445fef45ffff4fdf5f555fdfffffffeeffef445fff44ff4f6f7f6f4f5f4f445fff6f7f6f47ff5",
  "fccg10/6e7f6fffffff45ff6f44ffcf55fff64fff4e44ffc65fff5766ff66ffffff45ff46f4ff4f4fff46f",
  "ffff76fff6666ff7f44ff46ffffff6cff57fffffff76feef44fe4f55ff5ffffccf44fc4f77ff7f6ffe6f44",
  "ff4f4fff4f77fe6ff4fc4f55ff5ff6fe6f5ffdff4ffcffffffffc4fc4ffffffcdcfccfccfcccdcffeffcfc",
  "ccecfccfddfdfeeeffecccfccccffccffffffcfcfccdcfffcefefeedfdfdfccffccffffffefcfdcg114/55",
  "ff6fdccfcc7f6ff65fcf4cffffff555f57766f67544f445fff44554f4f5f5f445f4ff47f6f66544f5f54ff",
  "44ffffff7c4f44ffffff6f6f6f4c4fcf4d4fff4fcf4f4c4fef5d7f7f7f7f7f4c4f4f4cff4fffffff7fff6f",
  "5d7g10/c6f5f4dff4fffffff6e4f4fffffff45ffcc44ffccffffff5fffdcf4ffcff5ffdd67ffee55ffddf5",
  "ffdd44ffcc4fffcc66fffe6fffeeffffff44ffecg18/454f5cffffff55fff54fcf5c454fd4555f557f7f77",
  "5f4ff444ff54ffffff6f6f76444ff4efeffe444f5f66ff7g19/676f6f66ffefefefff6fff6f676fef777f7",
  "f666f6f666f6f66ff6f666f6f6f6f6f66ffff6f6fff666f7f66ff6fffffff6eff6ffffffff54f4effcfdef",
  "5fff7ffcf4ef45fd6ff5f57ffffffff4f4ff4ff46f64f46ff4f47f44ff6ff6f66f44f5fffffcefffffffcf",
  "f46ffffffffefeefeffeefdcffcffcfccfccfccfddfdfffffeefccfccfffffffeefefffcfcdfccffcfffff",
  "ffcdfdffcffccffffffffcfccffffffff5ffffcffecf55ff4ffdf7df67fe6f55f75f67f76f45f65f7ff66f",
  "45f64ff5f64fdfffcff7f66f67f7ff4ff64fffffffcff64ffffff4f4f4ccfcffc4f6ff44fcf4c4f4fc45f5",
  "ff56f6f664f4f444ffff64fff444fff444f4ff46f6f664f4f5fcfffccffffff6f4f44ffffff7f7f7f5d5fd",
  "55f5fff5fdf5d5d5fd55d5f7f7f7f775d5f555fff55ffffff5f5f555d5ff77f7f775d5f7f5dff55ffffff7",
  "d5f55ffffffcdcfcecdcfeccdcffccfcfcccfcfecdddfddefffeecdcfccfdffcccdcfceefffeeffeffeefe",
  "feecdcfdfcdffdfffffffedcfcfffffffefefeeccdfcecdcffecfcfcefccfcefddfdfeeefeeg10/eecfcfc",
  "ecfcfcg13/cccfdfcfffceffffffffcfceffffff454f4f444fcff57ff54fcf4cffffff555ff566fff6446f",
  "4644ff44ffffff4f4f45444ff46f6f66444f5f46ff64ffffff6e4f44ffffff556f4fffffff5f6ff65fcf4e",
  "5f4fcf555f57766f6654ff4654fff6544f4f5f4f46555ff77f6f76dccfdffcffcfffffff7d4f46ffffff55",
  "4f4c544fc4574ff45fcf6c564fc4555f55ff6f66ffffff54ff54766f667f6f66544ff4ff6f76544f5f55ff",
  "44ffffff7c4f44ffffff4f6f4cg12/4fdf4c46ffc4577f55666f66f64f4457fff5575f55ffffff564ff46f",
  "6ff6564f5f46ff44fffffffe4f64ffffff757f5fffffff757ff77fff5f777ff7757f57777f77757f57ffff",
  "ff75ff577f7f57757ff77f7f77757f5f75ff5fffffff7d7f57ffffff454f4c4f4fd4454ff44fcf4c454fe4",
  "7f7f77666f66ffffff45ff44ffffff4f4f4f444ff47f7ff7544f5f4fff44ffffff6cff44"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R10NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R10NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R10NegXMask2
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R10NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R10NegXMask4
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := certificateQuadGeo3R10NegXMask5
private noncomputable def m8 : Nat := certificateQuadGeo3R10NegXMask6
private noncomputable def m9 : Nat := certificateQuadGeo3R10NegXMask7
private noncomputable def m10 : Nat := certificateQuadGeo3R10NegXMask8
private noncomputable def m11 : Nat := certificateQuadGeo3R10NegXMask9
private noncomputable def m12 : Nat := certificateQuadGeo3R10NegXMask10
private noncomputable def m13 : Nat := certificateQuadGeo3R10NegXMask11
private noncomputable def m14 : Nat := certificateQuadGeo3R10NegXMask12
private noncomputable def m15 : Nat := certificateQuadGeo3R10NegXMask13
private noncomputable def m16 : Nat := certificateQuadGeo3R10NegXMask14
private noncomputable def m17 : Nat := (sunMask% ["g3240/"])
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := certificateQuadGeo3R10NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo3R10NegXMask16
private noncomputable def m20 : Nat := certificateQuadGeo3R10NegXMask17
private noncomputable def m21 : Nat := certificateQuadGeo3R10NegXMask18
private noncomputable def m22 : Nat := certificateQuadGeo3R10NegXMask19
private noncomputable def m23 : Nat := certificateQuadGeo3R10NegXMask20
private noncomputable def m24 : Nat := certificateQuadGeo3R10NegXMask21
private noncomputable def m25 : Nat := certificateQuadGeo3R10NegXMask22
private noncomputable def m26 : Nat := (sunMask% ["g3240/"])
private noncomputable def m27 : Nat := (sunMask% ["g3240/"])
private noncomputable def m28 : Nat := certificateQuadGeo3R10NegXMask23
private noncomputable def m29 : Nat := (sunMask% ["g3240/"])
private noncomputable def m30 : Nat := certificateQuadGeo3R10NegXMask24
private noncomputable def m31 : Nat := certificateQuadGeo3R10NegXMask25
private noncomputable def m32 : Nat := certificateQuadGeo3R10NegXMask26
private noncomputable def m33 : Nat := certificateQuadGeo3R10NegXMask27
private noncomputable def m34 : Nat := certificateQuadGeo3R10NegXMask28
private noncomputable def m35 : Nat := certificateQuadGeo3R10NegXMask29
private noncomputable def m36 : Nat := certificateQuadGeo3R10NegXMask30
private noncomputable def m37 : Nat := (sunMask% ["g3240/"])
private noncomputable def m38 : Nat := certificateQuadGeo3R10NegXMask31
private noncomputable def m39 : Nat := (sunMask% ["g3240/"])
private noncomputable def m40 : Nat := certificateQuadGeo3R10NegXMask32
private noncomputable def m40c0 : Nat := certificateQuadGeo3R10NegXMask33
private noncomputable def m41 : Nat := (sunMask% ["g3240/"])
private noncomputable def m42 : Nat := (sunMask% ["g3240/"])
private noncomputable def m43 : Nat := (sunMask% ["g3240/"])
private noncomputable def m44 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [69879, 204282, 20152, 8165, 224031, 20334, 166044, 58976, 75794, 102553, 20337, 47599, 219205,
    51804, 25785, 217459, 76734, 35654, 47119, 237455, 74654, 76936, 20468, 20629, 25833, 70169,
    8490, 25608, 192644, 75861, 8327, 8349, 32708, 36378, 118598, 150908, 59258, 236035, 104463,
    8660, 25714, 136059, 92466, 47974, 39378, 25855, 20763, 245966, 171831, 198018, 33531, 120014,
    74672, 39880, 9584, 60337, 29127, 52455, 204596, 21286, 39517, 28698, 9405, 780, 790, 857,
    102608, 59958, 104537, 151151, 181509, 9924, 189844, 77817, 1132, 144448, 168119, 171869,
    137821, 144180, 313933, 180608, 26371, 92410, 92460, 151176, 31802, 71082, 123884, 154771,
    95252, 101685, 76111, 74850, 25986, 92396, 9324, 212516, 36566, 141262, 93361, 145466, 94479,
    116253, 141236, 207716, 52609, 203256, 48568, 120629, 96052, 71775, 21708, 129333, 76187,
    204972, 80584, 243980, 189042, 12994, 276488, 286543, 26636, 231002, 85965, 144523, 72730,
    53854, 48895, 109548, 158568, 166755, 54931, 229394, 12236, 163933, 221640, 26872, 239516,
    256997, 168182, 204927, 232495, 208325, 33905, 117393, 225061, 144589, 193709, 158818, 124582,
    263440, 236103, 142874, 151811, 1955, 94195, 93555, 280376, 83123, 181997, 168898, 22249,
    217218, 77883, 96360, 130337, 239406, 26189, 21876, 29247, 129117, 204735, 63040, 216891,
    287103, 29554, 184506, 71322, 138263, 237066, 235735, 182017, 75338, 40488, 94540, 199180,
    80600, 28993, 54526, 30179, 241348, 96372, 196929, 241434, 26240, 119036, 147535, 157872,
    191263, 109443, 230246, 93118, 11364, 199803, 163469, 124307, 230839, 93462, 86017, 116595,
    13227, 54908, 96455, 163874, 12112, 41716, 158336, 249883, 72809, 229007, 12394, 138706,
    304480, 62505, 242203, 4218, 143657, 191400, 285953, 167353, 213733, 40891, 124782, 4380,
    22791, 281610, 97587, 49081, 83852, 86713, 11548, 136131, 131759, 48309, 241995, 276065,
    71245, 95509, 71750, 173515, 163478, 151246, 173808, 22991, 274045, 92565, 245690, 52997,
    198082, 240417, 36781, 266414, 71870, 2226, 135954, 50987, 224731, 172274, 145791, 26603,
    257580, 189978, 146122, 129869, 199196, 26622, 32844, 228320, 206085, 77528, 29595, 224334,
    204685, 45872, 261521, 80650, 231443, 208184, 31871, 92852, 11968, 108913, 185152, 100823,
    158524, 86434, 86888, 266657, 117011, 214338, 184973, 119194, 219664, 86937, 82017, 37453,
    13274, 213590, 92614, 268761, 13462, 30528, 13498, 80775, 102152, 151668, 236978, 156471,
    41467, 139053, 219530, 224522, 237577, 175265, 146832, 304940, 61102, 138360, 165524, 213128,
    261098, 152116, 138553, 116535, 194272, 289033, 80684, 204784, 265395, 252704, 104768, 206651,
    111762, 111187, 229621, 237289, 30746, 105527, 239532, 316072, 73161, 186215, 242305, 92629,
    109618, 222239, 87559, 98014, 34480, 197691, 242339, 41963, 205225, 98062, 172699, 312474,
    274383, 299853, 84076, 109179, 225582, 225595, 141852, 317105, 327587, 242494, 290243, 5711,
    42349, 290397, 159629, 280725, 282643, 169841, 323813, 225700, 306393, 302201, 323525, 304966,
    312486, 308592, 233011, 328847, 148238, 182533, 301255, 322865, 132820, 324959, 148318,
    235984, 291985, 209181, 200600, 235242, 98809, 296170, 186645, 307796, 250307, 24230, 170244,
    164522, 181783, 324973, 242669, 189381, 229741, 265679, 170377, 15560, 15596, 226089, 135985,
    284396, 296028, 294300, 291042, 300741, 66456, 306957, 196621, 113036, 327883, 307539, 298955,
    322515, 282989, 264350, 238414, 177047, 201125, 293344, 259902, 180516, 133586, 148756,
    254908]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [155612, 277396, 299418, 262212, 160621, 43676, 283780, 316636, 43735, 307059, 201340, 220662,
    295346, 201404, 149023, 283156, 16193, 149042, 292186, 120998, 327530, 212210, 299449, 320598,
    325000, 126760, 229966, 57298, 67900, 215481, 278687, 211565, 229084, 309669, 212253, 313005,
    313606, 182899, 228673, 228715, 251185, 304795, 234031, 230602, 134407, 277186, 187671, 17090,
    134437, 229993, 245287, 149387, 311192, 17141, 243189, 68157, 24659, 126973, 315584, 119522,
    244501, 201904, 7826, 128729, 311999, 243246, 320353, 300974, 90035, 309206, 24757, 31303,
    44618, 213777, 36077, 17647, 202327, 327658, 307563, 316034, 308408, 103757, 230049, 68689,
    221130, 215880, 219058, 288303, 101906, 296406, 162139, 288083, 202395, 222860, 18284, 312337,
    18292, 134840, 68791, 202455, 278949, 181380, 31477, 305831, 221228, 258587, 300171, 298420,
    218063, 99320, 212888, 196022, 258602, 181417, 300396, 18730, 162469, 115341, 79567, 108419,
    79027, 284173, 34994, 213999, 252391, 316460, 234591, 121362, 19376, 305930, 248064, 245376,
    189140, 174671, 174675, 69522, 190478, 251787, 107331, 228012]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [49424, 25307, 58960, 20220, 35565, 53, 47096, 28436, 38719, 25368, 25390, 35516, 130961, 27453,
    70274, 203145, 47600, 79301, 203203, 33435, 20424, 198460, 74598, 245, 70535, 25474, 59057,
    70454, 142198, 184061, 70109, 20492, 318, 150789, 118661, 109812, 70216, 192683, 224060, 432,
    198000, 81941, 32723, 59192, 20308, 51734, 8570, 59362, 141292, 196986, 29097, 296844, 119781,
    31688, 28597, 93324, 77026, 9836, 27379, 28453, 33548, 205979, 39727, 198487, 84810, 253517,
    206346, 70986, 235877, 9985, 204584, 163169, 39488, 36362, 231426, 33465, 70430, 20798, 70352,
    50840, 20606, 85291, 31912, 76003, 28778, 9759, 217478, 80436, 217060, 32770, 71210, 60464,
    138217, 28683, 1393, 45926, 75048, 1356, 92488, 84846, 52816, 9368, 192703, 247960, 102596,
    224115, 142681, 151188, 145553, 198660, 173695, 145285, 231823, 218220, 115914, 49498, 76833,
    205873, 21122, 212081, 48470, 52941, 116052, 39787, 131109, 151319, 21265, 95274, 168067,
    46223, 157572, 1974, 60883, 85806, 11742, 192815, 2473, 152451, 184086, 70895, 118235, 93406,
    52853, 47622, 1479, 85626, 25971, 116815, 80560, 197023, 3120, 61234, 29480, 54365, 155207,
    71283, 71342, 35923, 165851, 40122, 152085, 61117, 230376, 10166, 40568, 29651, 155004, 11345,
    208455, 191444, 194058, 62149, 230488, 173901, 79979, 117137, 100901, 2631, 13253, 179110,
    103303, 120575, 179136, 236968, 199338, 100968, 167256, 248745, 199712, 86745, 81165, 192725,
    70766, 52693, 232079, 33234, 217207, 70934, 59719, 234909, 35951, 27588, 70951, 91479, 1627,
    192829, 258720, 151356, 60724, 248666, 181976, 235698, 151857, 60858, 311375, 145999, 211323,
    138293, 212104, 2182, 271240, 76242, 145831, 40104, 219161, 72642, 3555, 144199, 232056,
    169022, 11235, 71450, 49600, 60634, 131440, 156774, 75414, 257682, 10783, 151287, 46118,
    163525, 218228, 213562, 55845, 103142, 141404, 29352, 86477, 3617, 131662, 199635, 212626,
    37460, 143146, 212649, 86551, 163944, 180979, 96667, 2889, 117367, 224859, 111715, 111172,
    169439, 311608, 22817, 48697, 231523, 64079, 289098, 241017, 266774, 257334, 291692, 109601,
    87581, 14251, 49149, 318785, 191578, 200201, 208904, 316542, 167437, 250090, 317097, 14746,
    14764, 14799, 200403, 108242, 14890, 65444, 299153, 321552, 282671, 160350, 15541, 226100,
    233405, 250546, 294613, 117582, 211496, 51130, 264441, 201556, 67718, 326127, 220733, 38184,
    16729, 267441, 211550, 251169, 260606, 136909, 284941, 247218, 289522, 222828, 264629, 290452,
    17293, 300076, 210423, 247455, 213962, 167749, 173306, 68775, 282314, 320778, 99248, 322236,
    183231, 326881, 227421, 243628, 189128, 259130, 270764, 299875, 239183, 285770, 180074,
    267898, 279066, 94339]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [8081]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 115794, 74547, 51562, 74701, 465, 48326, 95819, 25358, 70414, 39249, 76679, 80473, 221523,
    145635, 102670, 72848, 69929, 204294, 173662, 171819, 39352, 20828, 154514, 76087, 192756,
    70663, 219287, 22418, 237720, 48181, 48413, 52603, 52882, 116068, 71107, 214189, 61175, 3252,
    79707, 119015, 10176, 86282, 34217, 158091, 182173, 199661, 224494, 111111, 80791, 147676,
    105747, 267120, 238271, 57110, 263320, 220855, 295518, 239142, 319077, 267862]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [20124, 25294, 35587, 25358, 95819, 25342, 198468, 70414, 70027, 59158, 128986, 123843, 221523,
    70630, 27317, 192658, 154514, 145635, 72848, 173662, 171819, 70663, 48510, 9059, 987, 145619,
    212511, 259520, 22418, 82302, 102924, 30440, 239442, 48181, 59593, 116068, 228314, 21410,
    204131, 28739, 214189, 61175, 3252, 224274, 79707, 39933, 216388, 245907, 86282, 175319,
    237106, 136819, 244006, 40793, 131713, 111111, 62630, 147676, 112546, 147996, 125365, 289265,
    322500, 192241, 231642, 57110, 122862, 220855, 295518, 202797, 319077, 230656]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8081]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27, 69894, 74547, 35170, 28486, 35523, 184061, 51562, 25368, 129786, 198000, 70274, 8202,
    95819, 69929, 70414, 59243, 50802, 75906, 74701, 130961, 51734, 48413, 20828, 263655, 20308,
    123739, 256037, 39249, 51429, 248634, 188285, 116024, 95935, 93059, 48326, 231930, 130992,
    192703, 229250, 196986, 184409, 31912, 102670, 9985, 204584, 32460, 181713, 70630, 175189,
    21490, 173662, 104447, 50840, 96025, 465, 231196, 234909, 71105, 21575, 70109, 70783, 142681,
    59719, 59759, 21265, 70986, 296844, 217060, 110300, 52603, 84874, 32799, 25859, 71704, 192756,
    205873, 75048, 52941, 131109, 95274, 52816, 53835, 249940, 100691, 48060, 52882, 192717,
    39607, 221725, 135409, 206729, 60620, 129961, 104233, 11253, 75414, 53667, 2528, 158304,
    103286, 199321, 22028, 80787, 232287, 147676, 108047, 76331, 52409, 47224, 45926, 116068,
    48519, 231823, 85790, 85806, 131200, 3439, 76242, 77491, 116908, 174908, 282835, 188313,
    130778, 71444, 30213, 74970, 136819, 86055, 41334, 3617, 184520, 37021, 100926, 245139, 37460,
    72149, 205923, 62599, 205818, 5048, 179055, 146439, 33021, 86749, 211962, 138830, 41515,
    52693, 26077, 77123, 9021, 175217, 3181, 60858, 1737, 190563, 224274, 166192, 10998, 143056,
    71818, 211323, 10340, 2110, 203428, 1808, 11095, 77473, 54390, 72611, 71126, 53488, 75364,
    234931, 40104, 213664, 110768, 246350, 110795, 53559, 39951, 182106, 287169, 54541, 231474,
    94652, 96113, 249286, 180437, 40568, 86282, 86898, 213005, 3693, 138654, 303785, 13860,
    103260, 4200, 124490, 141620, 211300, 111143, 100968, 244826, 237773, 240949, 130596, 61740,
    81147, 260510, 73020, 219850, 101842, 310582, 156562, 244915, 287658, 321552, 101178, 240699,
    296212, 323326, 164569, 311005, 238271, 94891, 248435, 289977, 28022, 181539, 239652, 300884,
    258166, 266533, 324527, 286261, 265484, 280114, 43809, 287926, 134178, 197520, 67871, 89392,
    259180, 284941, 209955, 228658, 308288, 235501, 231246, 325017, 130720, 220855, 264640,
    168326, 240799, 223281, 190954, 68222, 180889, 322153, 279982, 312663, 311207, 210229, 288558,
    284071, 90133, 106770, 312799, 218938, 18433, 99248, 295498, 324029, 90597, 282364, 305884,
    215981, 259130, 264937, 322622, 319077, 19040, 118008, 239183, 311281, 267862, 19231, 293853,
    302738, 115468, 108491, 302557, 272202, 288162, 307831, 315756, 38661, 127921, 222935, 306221,
    253228, 178718, 153865, 203052]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [207104, 53, 25474, 25358, 47096, 47600, 35516, 115794, 79664, 35565, 33435, 76675, 70535,
    150789, 206330, 192683, 70454, 245, 27453, 38719, 33465, 204294, 109812, 49950, 33548, 318,
    294281, 103113, 198460, 8570, 28597, 71672, 48470, 9836, 47129, 85291, 79591, 253535, 116115,
    119781, 154541, 29097, 174823, 93324, 253517, 206350, 9691, 151188, 235877, 2332, 93251,
    116219, 33234, 35951, 1479, 131134, 131296, 230438, 47657, 230758, 242051, 100901, 263796,
    72848, 152451, 199712, 81165, 48001, 247960, 138217, 28683, 76833, 102596, 102400, 116052,
    45961, 46223, 116815, 80436, 110244, 60883, 138293, 212104, 53301, 54365, 271240, 61117,
    72642, 22418, 49600, 10176, 12157, 259595, 294993, 76282, 86551, 103276, 180979, 96667,
    224859, 87067, 219414, 120788, 11535, 147279, 87588, 257775, 105747, 316542, 242550, 305318,
    126049, 201188, 51130, 220484, 174497, 161809, 183217, 165256, 227421, 189128, 285770, 213456]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [81874, 27245, 25236, 207104, 28391, 334, 82199, 76675, 79664, 29083, 49950, 51913, 115794,
    51571, 93320, 71672, 311446, 224052, 47129, 1284, 253535, 38788, 198790, 39200, 120426, 35223,
    85336, 46207, 235877, 102387, 110244, 21822, 33794, 116489, 100863, 40613, 93251, 224140,
    94498, 116219, 123141, 198700, 138217, 9691, 1451, 131134, 228315, 110238, 156849, 74900,
    131296, 22301, 53301, 204658, 36842, 71468, 86860, 46100, 72068, 277308, 34177, 55921, 199601,
    63171, 86515, 221631, 242181, 117353, 246274, 151713, 207443, 203449, 242548, 220135, 328318,
    325488, 220484, 173040, 226379, 328380, 247482, 190338, 222110, 284541, 171616, 188907,
    188242]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [51551, 49450, 8267, 20265, 76675, 91122, 192683, 79664, 47096, 25358, 35565, 66, 165449, 27453,
    145285, 198460, 35516, 82741, 29097, 9836, 318, 240921, 102400, 48470, 27682, 119781, 198791,
    20379, 110238, 311454, 37439, 33950, 87067, 93251, 39200, 224060, 94498, 77363, 60127, 1284,
    145413, 35943, 131134, 235877, 47657, 2332, 53026, 23078, 263796, 48181, 81165, 198487,
    168836, 85336, 9059, 145527, 110002, 1311, 100416, 45979, 28578, 110244, 181976, 60883, 74900,
    138293, 259520, 154698, 116453, 50851, 110807, 3548, 61616, 244006, 63171, 249411, 12220,
    76282, 37685, 120788, 143682, 84241, 173040, 201411, 246916, 252330, 227096, 277898, 127122,
    263613, 263134, 44657, 298800, 227421, 234410, 173583, 171616, 162846, 188907]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [81882, 27245, 207104, 28391, 25315, 25474, 334, 82199, 36321, 28597, 206330, 29083, 51913,
    192683, 49950, 174823, 115794, 27329, 85291, 185043, 154541, 47129, 94434, 70454, 253517,
    109812, 28838, 26027, 93324, 9691, 71672, 253535, 77026, 116115, 110244, 39200, 46207, 198790,
    22301, 224368, 119064, 35223, 94498, 116219, 28683, 206350, 102400, 27682, 59737, 151188,
    72435, 154849, 60883, 53301, 135857, 54365, 60634, 86860, 152175, 146288, 230758, 242051,
    259595, 34275, 242181, 291868, 186114, 166117, 81165, 93251, 26977, 87588, 242548, 201188,
    320109, 160642, 226379, 183217, 167847, 165256, 178681, 188242]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27, 74547, 25307, 25358, 35565, 53, 66, 47096, 8267, 184061, 95819, 198460, 70274, 25368,
    192683, 76675, 35516, 20308, 74701, 70414, 70535, 27317, 142198, 27453, 70454, 223961, 318,
    27379, 29097, 245, 93324, 171819, 70109, 84810, 20379, 190761, 141292, 221523, 229250, 224060,
    70216, 39488, 9836, 204584, 192703, 85451, 103113, 173662, 163183, 33465, 70630, 198791,
    85291, 95274, 80473, 165692, 128233, 47224, 52853, 20979, 131109, 145619, 70986, 145285,
    138217, 145635, 31912, 70783, 84874, 235877, 28778, 9759, 198487, 110300, 102400, 52941, 987,
    92488, 108599, 9735, 221754, 244006, 111111, 248400, 31688, 231196, 28683, 48060, 70934,
    234909, 1479, 91354, 116815, 9196, 129090, 53026, 34044, 29571, 75414, 3693, 37439, 117137,
    224494, 72848, 111691, 33950, 37685, 87067, 80791, 48181, 249940, 86745, 81165, 179169,
    211966, 76331, 192725, 70663, 224115, 48470, 1549, 59719, 35943, 151188, 91479, 21420, 46223,
    1619, 60883, 311361, 29480, 131199, 221725, 86178, 85806, 77473, 173915, 33352, 119861,
    129961, 216388, 47657, 259520, 245907, 165851, 188313, 110768, 246350, 130778, 40153, 72642,
    212571, 3574, 49600, 156774, 30209, 257682, 86282, 154078, 146983, 29651, 74970, 163525,
    173901, 105097, 303785, 100901, 212649, 191486, 147143, 180979, 175682, 152451, 167256,
    173535, 96700, 120788, 63534, 108047, 138830, 85511, 33234, 217207, 26077, 116068, 21536,
    80560, 214189, 151356, 10079, 1974, 145710, 61244, 76202, 3252, 224274, 79707, 10340, 138293,
    231823, 54365, 284792, 156926, 199156, 71272, 206054, 271240, 11782, 156765, 144499, 243940,
    219161, 231278, 61117, 53559, 287169, 54541, 246255, 61135, 155270, 131440, 40568, 155004,
    136819, 3617, 34217, 29788, 249409, 78076, 76282, 86551, 263796, 244598, 236968, 62599,
    119930, 96667, 224859, 111715, 111172, 164007, 147676, 76348, 249608, 105393, 324732, 225250,
    200201, 101842, 208904, 14746, 14764, 14799, 108242, 125365, 14890, 155525, 300756, 180717,
    250544, 126072, 181539, 43545, 239652, 51130, 220484, 66956, 173040, 143359, 16176, 246916,
    231642, 201556, 220733, 38208, 312749, 251169, 161336, 67871, 284941, 235501, 184990, 263320,
    119449, 260147, 220855, 126896, 264629, 290452, 7693, 24649, 168326, 140974, 190954, 174497,
    114724, 255540, 227096, 44657, 297354, 297658, 320778, 99248, 327331, 227421, 295518, 243628,
    270764, 319077, 197884, 230656, 239183, 311281, 36296, 162844]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20220, 58960, 49424, 28436, 49450, 47600, 25390, 20364, 165449, 79301, 59057, 20492, 33435,
    28597, 118661, 119781, 130961, 70257, 9985, 39725, 25342, 198000, 253517, 50840, 77026,
    221559, 296844, 109812, 247960, 102596, 1356, 204131, 2473, 8570, 49507, 1393, 75048, 118235,
    36650, 145553, 76972, 173695, 3120, 40122, 175319, 230488, 120575, 179136, 40921, 70895,
    76833, 205873, 9059, 212081, 39787, 151319, 21265, 28739, 80436, 197023, 173798, 216290,
    145999, 242142, 136671, 145831, 10138, 3555, 152103, 232056, 230376, 10668, 184345, 128341,
    214443, 3831, 212626, 163944, 199338, 199712, 112546, 316542, 308614, 233405, 192105, 192241,
    117582, 16945, 190336, 183231, 189128, 305898, 253228]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [51551, 58974, 47600, 47078, 74519, 49450, 35523, 79664, 165449, 198000, 8145, 39249, 48413,
    116024, 20265, 130975, 104447, 77363, 84754, 9059, 142681, 131134, 204131, 76972, 110238,
    110261, 192841, 52603, 151319, 141230, 36650, 48519, 10014, 172161, 74900, 1808, 111251,
    184345, 184520, 86485, 3728, 63196, 163903, 3831, 199661, 103286, 86687, 112561, 299153,
    311005, 238271, 317634, 258225, 277898, 228738, 263134, 298800, 18433, 215981, 253228]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [51551, 92301, 58974, 69938, 31648, 49450, 74519, 47078, 79664, 165449, 33435, 8145, 76650,
    20265, 77363, 150999, 2473, 62816, 130975, 49507, 131134, 85592, 192841, 212626, 72129,
    245491, 118661, 9059, 118235, 52603, 8951, 240189, 204131, 76972, 28739, 110261, 10014,
    216290, 131278, 172161, 74900, 145999, 232001, 3555, 184345, 214443, 86485, 163903, 3831,
    222664, 194259, 278141, 97259, 86687, 112546, 112561, 308614, 233405, 177316, 16945, 7443,
    303289, 228738, 263134, 215977, 305898]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [58974, 49424, 51562, 206330, 79664, 47600, 35523, 465, 59057, 33435, 130992, 130961, 28597,
    9985, 432, 39249, 119781, 294281, 50840, 198000, 109812, 253517, 8919, 116024, 48413, 48001,
    247960, 1393, 131134, 76833, 102670, 142681, 145553, 230438, 8570, 192756, 52693, 75048,
    118235, 52882, 39787, 48519, 204131, 77123, 173695, 296844, 21575, 203428, 11742, 40122,
    128341, 63196, 120575, 179136, 123251, 20828, 70895, 102596, 52603, 116052, 21265, 198660,
    84846, 80436, 197023, 155118, 26158, 10311, 151427, 60620, 145831, 130569, 232056, 151287,
    46118, 237720, 199661, 237693, 199338, 199712, 271756, 87581, 316542, 200421, 200471, 299153,
    109238, 267120, 88434, 233405, 238271, 274783, 294613, 211496, 136909, 16945, 183231, 326881,
    189128, 259130, 267862, 267898, 279066, 302557, 253228]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [8081]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [8081]
private theorem eq18 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [69894, 20114, 35565, 198460, 165449, 75804, 8202, 32264, 74701, 76675, 91122, 8267, 69984,
    27379, 51734, 75861, 47117, 70257, 150803, 107443, 20308, 123739, 224060, 20379, 92327, 25608,
    230861, 102553, 45722, 79664, 70053, 25660, 185611, 8490, 138153, 189186, 115984, 82866,
    217074, 85221, 537, 36366, 263655, 79623, 269025, 207928, 76783, 258822, 290296, 50777, 85249,
    25714, 184409, 231196, 184916, 48396, 256039, 36566, 224140, 77363, 228315, 32770, 198648,
    203248, 77123, 217979, 1451, 48572, 91475, 9196, 76092, 110300, 9059, 60127, 26080, 1684,
    60337, 196986, 60008, 85511, 145527, 52603, 131134, 91354, 1619, 222627, 84874, 313933, 39812,
    48073, 171871, 9985, 266605, 118200, 237489, 70783, 45979, 74745, 9368, 36191, 77388, 214155,
    181713, 130992, 60016, 138217, 47224, 74821, 52853, 217203, 48470, 45943, 151780, 70986,
    60228, 282542, 60255, 82656, 236060, 145368, 95986, 60129, 235877, 59901, 70630, 52409, 95274,
    211909, 119825, 21494, 224115, 91499, 240189, 123858, 256866, 311446, 230680, 198700, 9546,
    71082, 137811, 284792, 129716, 77473, 124592, 71283, 94608, 259520, 2337, 174908, 231278,
    61487, 21650, 60674, 237577, 156849, 3181, 172161, 10976, 239406, 131199, 26189, 151946,
    232001, 146815, 146816, 54379, 71834, 129961, 26545, 224731, 172274, 241916, 214082, 271453,
    34025, 10490, 151277, 246350, 189902, 110795, 53055, 71468, 157854, 120529, 61135, 191214,
    72683, 110965, 46100, 224411, 157693, 138495, 154877, 143777, 74900, 175257, 157754, 1774,
    248677, 221725, 93590, 29511, 2136, 29222, 253676, 174848, 119861, 230448, 116864, 61435,
    40488, 154698, 116453, 218549, 50851, 26626, 198996, 54575, 241408, 75414, 77537, 86301,
    85965, 192841, 53854, 12136, 3787, 221631, 194259, 224494, 299021, 97280, 204319, 55187,
    93709, 30467, 40695, 4040, 131666, 246256, 243926, 37685, 63534, 211966, 76331, 105393, 56087,
    22139, 123143, 75193, 218703, 253946, 168088, 190563, 158176, 32816, 71387, 206516, 184549,
    240994, 120496, 121463, 94652, 11233, 119036, 218228, 217531, 208273, 86424, 172081, 214226,
    229366, 63142, 230837, 86477, 86055, 61616, 244006, 63171, 163884, 62228, 265412, 86538,
    249887, 124098, 249411, 30393, 185925, 213590, 263796, 32082, 13310, 206533, 53958, 53969,
    97326, 13314, 27875, 2770, 175538, 26821, 224811, 219479, 54090, 152287, 56025, 244598,
    257751, 124490, 204902, 23575, 199135, 62599, 229462, 156491, 248400, 11560, 13590, 184626,
    138448, 208396, 95378, 62909, 94396, 231358, 41565, 175761, 62948, 232343, 46503, 29995,
    218261, 73084, 30627, 63699, 208658, 269335, 55704, 10287, 84850, 124879, 217305, 55875,
    163422, 63759, 86405, 191333, 194058, 96431, 163440, 53745, 72718, 291659, 36978, 62174,
    93122, 71552, 206110, 2566, 224639, 167305, 216355, 212534, 3865, 77558, 197637, 179133,
    32963, 41412, 86593, 108950, 62357, 214375, 175510, 55329, 105230, 119237, 138706, 40824,
    119258, 4218, 37631, 299857, 199321, 119930, 61721, 111143, 2882, 236622, 199339, 151670,
    244826, 240949, 111197, 223089, 252741, 11544, 108047, 112561, 208236, 155360, 104952, 277928,
    55581, 152680, 4591, 4601, 37823, 119294, 13693, 12900, 3060, 37155, 11641, 269041, 105027,
    230276, 71550, 34217, 207141, 103364, 182192, 55313, 253389, 229621, 130596, 204349, 246297,
    147372, 4506, 141428, 72332, 97728, 158852, 306303, 188529, 297738, 272400, 325154, 242285,
    242296, 282549, 109022, 223114, 271467, 256687, 303022, 125081, 214682]
private theorem eq19c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [316072, 291444, 221839, 109618, 271756, 87559, 132276, 327692, 30808, 263853, 125249, 87807,
    14516, 261869, 219888, 302300, 274407, 319805, 167469, 289161, 225461, 274478, 321326, 322301,
    193886, 297748, 300628, 259410, 225751, 320244, 196539, 132813, 197741, 233034, 322867,
    287658, 132840, 220135, 203721, 209164, 287669, 291987, 209181, 303062, 101178, 250204,
    197755, 200701, 73407, 88006, 285205, 168555, 233172, 139716, 209223, 302856, 268644, 258026,
    193714, 160087, 92643, 189348, 200807, 157119, 293255, 266981, 314792, 296170, 215049, 15397,
    250307, 56203, 229694, 262013, 329457, 15454, 164541, 231082, 306874, 160272, 231762, 265679,
    286675, 226089, 301136, 281882, 125712, 220255, 226121, 88406, 88425, 133250, 6051, 266305,
    294290, 220266, 66434, 266107, 93986, 180717, 88507, 303945, 226213, 320484, 133380, 43069,
    322519, 95754, 43131, 248580, 317152, 294031, 15737, 43223, 245932, 56574, 6406, 133465,
    193638, 6567, 249350, 141987, 209567, 280891, 196955, 238388, 276438, 201125, 272767, 325488,
    136682, 113358, 120934, 296239, 220451, 181539, 326857, 24441, 214104, 211494, 239652, 148780,
    254908, 148843, 328475, 299418, 266535, 266321, 327888, 197827, 220573, 285555, 260822,
    213749, 126227, 295365, 149071, 271731, 88932, 24557, 266150, 140539, 43913, 327365, 292863,
    196750, 170693, 252946, 233768, 273821, 38153, 187283, 216955, 188659, 269966, 73759, 308833,
    321364, 271629, 140630, 292216, 238662, 95552, 304461, 67575, 195385, 174474, 251089, 209910,
    73847, 318637, 300898, 255110, 177470, 94998, 267432, 57060, 301181, 201558, 284495, 279157,
    299982, 284506, 57202, 325000, 126760, 229026, 7315, 79521, 134188, 57274, 119430, 16808,
    252330, 299471, 16842, 278687, 284931, 161463, 140798, 211565, 235501, 247233, 251185, 325170,
    184986, 263320, 184881, 215520, 134211, 317697, 44117, 114329, 325644, 244231, 119477, 89669,
    128674, 201703, 149316, 213490, 17028, 286897, 34773, 234004, 177521, 270327, 50581, 44315,
    313619, 201772, 134437, 320325, 7734, 220915, 201856, 205743, 291798, 81659, 220965, 295869,
    262568, 320346, 306125, 49228, 320361, 256385, 46670, 89974, 127046, 255455, 174497, 311207,
    288369, 255512, 227166, 263134, 44638, 324852, 213777, 297354, 48255, 34833, 141011, 262660,
    316856, 81678, 271845, 266206, 44780, 161899, 216748, 136196, 303360, 301632, 76616, 119598,
    130289, 322180, 17871, 24819, 17887, 8046, 202455, 298800, 234373, 325188, 227369, 297658,
    99204, 239043, 243580, 215919, 327331, 227386, 68956, 106840, 34914, 305884, 101953, 178145,
    215977, 264937, 259229, 251544, 300190, 171562, 309292, 171573, 305898, 106887, 296007,
    245764, 202641, 216005, 292820, 181639, 90703, 181430, 183296, 178241, 106912, 262990, 255844,
    121324, 241552, 134947, 188190, 320394, 18897, 259040, 241578, 288783, 309225, 306600, 210748,
    221352, 109296, 79010, 202829, 267862, 307659, 291390, 324173, 35464, 310548, 39111, 192508,
    185498, 272202, 309042, 153811, 285820, 270944, 153865, 188913, 69614, 192549, 299246, 128068,
    100029, 135202, 327924, 293946, 251831, 69743, 45548, 271774, 279094, 58856]
private theorem eq19c450 : m19c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [204282, 51551, 47078, 74547, 31648, 74519, 8145, 66, 69938, 47096, 8165, 28359, 49450, 47959,
    166044, 25358, 47599, 51804, 20334, 47602, 76650, 20265, 25785, 76734, 318, 20337, 510, 31688,
    81941, 25833, 27317, 8236, 82741, 95819, 192658, 70414, 70274, 76936, 59258, 59158, 70109,
    32723, 29097, 93294, 166502, 50789, 48415, 245, 198018, 74672, 190761, 28706, 240921, 192703,
    248638, 85451, 52572, 108738, 144448, 35943, 92488, 52455, 223961, 163169, 94508, 144180,
    52609, 25986, 213085, 48510, 39880, 36650, 168336, 212516, 28578, 204131, 29127, 173662,
    141236, 141230, 85592, 76972, 85485, 110238, 9568, 145594, 150999, 8349, 154781, 100731,
    151176, 20979, 207716, 857, 49579, 204570, 118966, 145285, 158336, 28427, 145413, 39559, 987,
    165692, 194179, 52225, 143046, 280378, 173808, 61244, 10340, 204735, 205025, 47657, 189978,
    80600, 29571, 184345, 257682, 152201, 112117, 86451, 163903, 79997, 185822, 86687, 28861,
    85338, 141262, 116317, 234909, 123884, 116068, 8951, 21420, 145619, 116253, 28739, 80550,
    163478, 145710, 29468, 248264, 21876, 224530, 245688, 156926, 36781, 33352, 304940, 216388,
    271244, 146122, 144499, 188313, 213672, 53026, 96156, 86282, 146983, 154994, 36895, 224449,
    31871, 29711, 199803, 137855, 158524, 72036, 224623, 105097, 37439, 54931, 76282, 278141,
    230719, 97259, 72129, 124921, 55968, 175487, 54028, 204864, 33950, 235555, 86745, 96052,
    168819, 214189, 60715, 95509, 216290, 204972, 243980, 76202, 218734, 29480, 104188, 138293,
    231823, 144983, 110711, 11782, 189223, 40104, 243948, 229540, 29589, 3555, 54526, 96372,
    155270, 100391, 93118, 93621, 208184, 111399, 11968, 166740, 100823, 11419, 102924, 30301,
    131633, 100863, 2528, 252704, 63196, 3831, 78076, 248305, 2693, 103326, 224753, 175330,
    203587, 46328, 214468, 80750, 12351, 78189, 284805, 48181, 87079, 245491, 12722, 147319,
    93848, 232599, 97851, 257334, 259096, 272288, 323448, 323994, 246494, 105948, 240841, 200325,
    169838, 225700, 182533, 256737, 244131, 194844, 307539, 207036, 56615, 176873, 15813, 282716,
    297121, 317634, 263310, 277642, 327847, 161097, 187364, 236511, 89183, 327069, 216979, 309669,
    117749, 188730, 272944, 210032, 281162, 228738, 174528, 192403, 258587, 241801, 227421,
    262915, 258602, 234402, 270764, 168563, 270823, 291278, 321996, 322795, 150113, 305911,
    328327, 216076, 178306, 210872, 288927, 162846]
private theorem eq20 : m19 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 203122, 32212, 8121, 58974, 219205, 92301, 25307, 20301, 25481, 94130, 192683, 20468,
    27453, 20274, 33465, 35516, 49912, 49507, 76111, 102400, 790, 36630, 1479, 242056, 163933,
    62816, 70216, 217459, 31912, 76946, 93555, 131278, 2473, 86017, 158568, 166755, 100901,
    249940, 70173, 59192, 192725, 59999, 92396, 102731, 27700, 25976, 80560, 173915, 26603, 3548,
    79400, 86485, 82017, 229394, 138961, 199266, 78175, 193709, 200201, 161408, 7443, 292341,
    17499, 294216]
private theorem eq21 : m20 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 32212, 219205, 35523, 25481, 85110, 228179, 94130, 70372, 82217, 28594, 39200, 130975,
    79608, 85202, 168002, 118547, 76111, 53124, 790, 8980, 82427, 230409, 242056, 33424, 104447,
    96184, 93406, 143754, 32799, 102385, 10000, 75130, 151030, 21575, 9477, 131278, 178998,
    199868, 131827, 94697, 317467, 59192, 150845, 59999, 39848, 102822, 1333, 76946, 27542, 54277,
    118343, 53421, 26581, 145817, 10455, 230383, 199216, 79400, 188436, 154078, 172325, 120105,
    48023, 197092, 158304, 104768, 222664, 103308, 103355, 138944, 182188, 97338, 236092, 244767,
    40737, 146371, 13360, 81147, 159779, 311005, 238287, 176857, 329126, 161408, 294216, 18433,
    104415, 90599, 247524, 308099, 150140, 162561]
private theorem eq22 : m20 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [84740, 8121, 20301, 58974, 25307, 92301, 20274, 94130, 35149, 25481, 168002, 35523, 39200,
    27453, 28594, 49935, 28455, 51897, 52105, 59657, 59564, 102400, 36492, 33424, 144390, 70216,
    79609, 118547, 39848, 116365, 178998, 150845, 102731, 53124, 27700, 76946, 145695, 52327,
    131085, 10000, 131278, 136328, 242056, 93680, 317467, 290739, 59179, 104447, 59999, 31912,
    102822, 47355, 9868, 9477, 137083, 10455, 199216, 107591, 79400, 23254, 180956, 86485, 166755,
    182188, 97338, 244767, 13360, 143075, 172586, 290343, 159779, 311005, 238287, 292341, 294216,
    149702, 68310, 18433, 104415, 247524]
private theorem eq23 : m20 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 203122, 32212, 219205, 35523, 25481, 20468, 39249, 27453, 39200, 82217, 76111, 102400,
    20274, 171831, 59657, 70216, 36630, 49507, 790, 82236, 130975, 1479, 230409, 242056, 217459,
    31912, 93406, 32799, 93555, 86017, 158568, 199868, 124675, 249940, 39378, 104447, 92396,
    52388, 39848, 118343, 26581, 10455, 3548, 82017, 158304, 104768, 229394, 138961, 182188,
    97338, 78175, 193709, 14505, 169841, 311005, 176857, 43390, 269868, 173040, 201340, 143359,
    212253, 17499, 18433, 104415, 282364]
private theorem eq24 : m20 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35092, 51551, 47078, 217011, 31648, 8145, 74519, 25359, 168002, 266589, 32288, 59209, 28391,
    35523, 85110, 279, 27426, 27317, 35515, 277969, 130975, 228179, 318, 28838, 35908, 95481,
    234885, 39200, 45739, 59272, 85156, 203195, 35885, 59544, 150881, 51897, 120426, 31788, 8629,
    118532, 82752, 50789, 120314, 51946, 193243, 28546, 150845, 374, 102344, 20443, 104447, 93320,
    116365, 33424, 248638, 29097, 108738, 94508, 70406, 223961, 93406, 163283, 9441, 277491,
    21194, 39535, 240113, 857, 188948, 116087, 131085, 231940, 33336, 21575, 9477, 70173, 59179,
    144449, 70709, 28578, 9721, 213085, 118964, 9920, 145284, 96027, 156433, 48510, 28723, 59686,
    1333, 38867, 25753, 230409, 70608, 59784, 1051, 168837, 21241, 141236, 8980, 1170, 45961,
    32799, 27542, 188970, 151030, 91205, 145821, 101682, 102822, 53124, 203360, 48519, 85592,
    52660, 145659, 39517, 9868, 80422, 77991, 110711, 271244, 10455, 77242, 152094, 79379, 241391,
    96156, 199216, 154078, 71472, 154388, 97169, 146371, 147338, 48553, 39668, 85336, 157552,
    1284, 39848, 20979, 223835, 143754, 21265, 36650, 102385, 165823, 83109, 41178, 178998,
    198896, 60932, 194159, 242000, 171887, 104188, 163803, 39933, 48748, 26581, 152053, 244450,
    123922, 163377, 129353, 3555, 166648, 11212, 155253, 230383, 35701, 29643, 152201, 11318,
    112117, 163569, 268349, 137855, 158525, 144209, 23438, 180956, 189258, 41282, 97120, 277345,
    242056, 94697, 53890, 103308, 2689, 214458, 79997, 236145, 2815, 175529, 78189, 83219, 4175,
    36014, 112424, 223428, 41594, 41151, 54221, 93386, 92410, 100731, 102896, 168336, 9097,
    214189, 95511, 163478, 94196, 131278, 4796, 204972, 26144, 144983, 165516, 188313, 72625,
    79402, 172325, 181704, 48023, 10783, 163524, 208176, 11379, 29711, 191455, 54720, 11419,
    112182, 100846, 118765, 232239, 30301, 30316, 224595, 213685, 199595, 63802, 63196, 105108,
    131827, 86585, 172545, 317467, 103390, 236092, 131929, 168502, 35351, 107890, 276782, 32557,
    224926, 13986, 199693, 197602, 174742, 104938, 169653, 241268, 78252, 108068, 26281, 30603,
    4546, 73043, 235088, 37799, 2978, 175605, 12939, 135495, 83979, 231524, 221806, 208672,
    302994, 87450, 139280, 290576, 23787, 73174, 232651, 324740, 105886, 327186, 214832, 166876,
    282892, 240843, 319813, 236263, 316397, 159779, 109236, 15078, 278581, 326957, 182780, 217371,
    329126, 312741, 270160, 182895, 187484, 309669, 117749, 230582, 188730, 184776, 287951,
    281143, 220830, 128699, 89798, 255252, 24585, 206485, 300932, 294216, 263613, 317017, 286998,
    90575, 312812, 247482, 18433, 239030, 212848, 319569, 259037, 241546, 156141, 297485, 162561,
    165315, 196103, 290108, 178338, 69455, 188896, 128038, 285898, 292550, 306684, 171787, 327471]
private theorem eq25 : m19 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [8081]
private theorem eq26 : m25 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [8081]
private theorem eq27 : m25 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [69872, 74547, 47096, 49442, 129786, 192620, 76650, 25481, 20628, 25785, 79194, 28375, 28508,
    109776, 51913, 52105, 59158, 173662, 33419, 51667, 70109, 49498, 279483, 231281, 39361,
    271489, 836, 119787, 228871, 47602, 189014, 120320, 40125, 4856, 47598, 168026, 104136, 32739,
    1647, 9568, 10022, 150990, 206602, 216290, 166154, 243980, 91234, 86163, 91575, 104782, 26310,
    245978, 47403, 116317, 166502, 39559, 82427, 85451, 25976, 76972, 116249, 145681, 180359,
    181976, 175203, 100626, 40496, 199063, 110747, 207410, 129157, 102784, 85924, 86282, 230479,
    11296, 85969, 216416, 111429, 96411, 157985, 131633, 204830, 3793, 55023, 76282, 91685, 32110,
    71657, 37179, 186155, 23754, 221823, 113854, 236511, 76494, 216979, 243254, 134573, 303359,
    68816, 183191, 165225, 153919, 288236]
private theorem eq28 : m25 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [8081]
private theorem eq29 : m25 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [51551, 47078, 74547, 84740, 31656, 94130, 38691, 217011, 74519, 8145, 69938, 47096, 76650,
    25358, 192620, 49450, 277969, 47959, 25785, 168002, 27317, 25481, 203195, 192658, 47598,
    28375, 8236, 51571, 20265, 47602, 510, 31688, 95819, 150907, 33448, 76936, 318, 70109, 39200,
    95481, 59158, 51897, 271489, 28427, 118532, 8629, 168026, 49935, 28594, 50789, 52105, 70372,
    52065, 33424, 118547, 104447, 150845, 245, 51842, 163169, 248638, 144390, 82741, 20443,
    173662, 108736, 168673, 144448, 166502, 143754, 52660, 59179, 8980, 92488, 145681, 70414,
    49498, 29097, 102344, 1333, 1661, 246008, 10022, 32288, 8349, 79841, 116317, 48510, 53124,
    223835, 85451, 165692, 92432, 52455, 9493, 104136, 96184, 82427, 36492, 116365, 180359, 836,
    110167, 131085, 223961, 94508, 101682, 39848, 102822, 20979, 116068, 70823, 21420, 85592,
    76946, 168819, 9390, 857, 60434, 9441, 156433, 143046, 40125, 96156, 85338, 100731, 145413,
    39559, 123880, 32799, 36650, 9097, 28578, 39517, 102385, 168787, 33263, 118964, 27542, 9877,
    21575, 75169, 178998, 91234, 86163, 216388, 3555, 79379, 107591, 184345, 86282, 154078, 61145,
    163524, 112117, 244767, 146371, 26310, 92410, 987, 25976, 204131, 76972, 9568, 75130, 151030,
    9477, 163478, 94196, 181976, 216290, 131278, 41178, 145710, 175203, 243980, 248264, 194159,
    104188, 2067, 29185, 36214, 118343, 137083, 110711, 271244, 145817, 10455, 77242, 110747,
    243948, 29589, 11824, 199216, 257682, 120294, 120105, 29711, 232239, 30316, 224595, 86451,
    100863, 62217, 277345, 143808, 93680, 76282, 53890, 97259, 317467, 102995, 175529, 40737,
    46366, 138696, 86687, 87122, 32110, 73043, 138850, 54221, 13768, 71657, 70173, 59999, 70951,
    21265, 168336, 116249, 95509, 224522, 3201, 204972, 29468, 29480, 60932, 242000, 3252, 100626,
    95300, 143056, 138293, 151952, 54365, 242142, 71272, 144983, 165516, 11782, 40496, 144499,
    213128, 213672, 54526, 3574, 230383, 85924, 79400, 172325, 152201, 48023, 197092, 11296,
    154994, 13042, 93621, 208184, 111399, 166736, 54720, 199553, 11419, 112182, 102924, 163626,
    131633, 144512, 48903, 252704, 37439, 63196, 242056, 55023, 222664, 197950, 86551, 278141,
    230705, 72129, 104789, 105148, 55968, 103355, 175331, 54028, 79997, 182188, 280482, 214468,
    97338, 175499, 204868, 236092, 13360, 276782, 78189, 83229, 36014, 158479, 147707, 71611,
    30603, 4546, 32430, 37807, 2978, 103539, 23754, 225134, 232599, 105561, 272288, 166876, 98271,
    240841, 200321, 316397, 258906, 169876, 159779, 109261, 242627, 268886, 139778, 24261, 311005,
    238287, 133393, 6332, 247050, 38087, 56838, 293448, 277642, 327847, 161097, 187360, 230797,
    113854, 236511, 73820, 255093, 188730, 306084, 184776, 220830, 128699, 123337, 255248, 317871,
    243254, 294216, 279931, 68451, 270453, 119576, 302171, 251365, 31384, 267672, 127267, 68816,
    328855, 18433, 90599, 247524, 162457, 293820, 241546, 291278, 134942, 321996, 192484, 322795,
    150140, 128895, 288104, 162561, 196103, 312159, 153919, 285898, 19884, 150697]
private theorem eq30 : m19 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [204282, 8121, 20301, 92301, 35149, 28359, 8165, 118522, 8607, 192703, 51804, 66, 76734, 35943,
    70216, 240921, 59564, 27700, 32723, 79609, 39381, 25986, 95202, 29127, 52225, 81941, 28508,
    115924, 59657, 49579, 110238, 145594, 284621, 145764, 224623, 163903, 48181, 70274, 59192,
    102731, 151176, 59572, 212516, 28739, 808, 10000, 228272, 173808, 155159, 166192, 173915,
    180401, 47657, 23254, 86485, 46132, 203587, 80750, 12351, 186155, 97851, 323448, 166269,
    182533, 194844, 307539, 262365, 210032, 149702, 121194, 227421, 270764, 270823, 150073]
private theorem eq31 : m30 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69872, 8121, 35149, 36321, 74620, 266589, 28391, 27426, 118522, 120426, 35515, 35885, 36431,
    93406, 374, 231281, 279, 79194, 228179, 8814, 228871, 76715, 28838, 28508, 39381, 59657,
    47403, 1284, 20843, 48519, 163283, 188970, 145764, 21876, 54277, 199471, 48553, 168837, 1170,
    240113, 110238, 10000, 96027, 93571, 77442, 180401, 163377, 35701, 91575, 29643, 111429,
    157985, 41728, 108068, 186155, 208672, 221823, 250363, 324777, 278581, 319166, 260493, 134573,
    299565, 288236]
private theorem eq32 : m30 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [69872, 8121, 92301, 25425, 35149, 204096, 266589, 118522, 51804, 35515, 120426, 240921, 59564,
    36429, 20843, 228179, 32723, 8814, 25986, 231281, 66, 76715, 28838, 70216, 70274, 28508,
    39381, 10000, 145764, 86485, 59192, 20388, 178979, 48553, 47397, 102731, 59572, 1170, 234909,
    27700, 808, 240113, 168119, 188970, 33338, 284621, 155159, 166192, 77442, 135392, 180401,
    163377, 29643, 157985, 105108, 41728, 108068, 186155, 182533, 119306, 262365, 319166, 149702,
    121194, 271863, 299565, 227421, 288236]
private theorem eq33 : m30 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [204282, 28359, 35515, 266589, 85110, 228179, 120426, 51804, 82752, 192703, 568, 81941, 93406,
    28838, 25986, 35523, 20843, 76715, 115924, 163283, 145594, 130975, 28508, 141236, 234909,
    48519, 230409, 49579, 10000, 52225, 61244, 54277, 156926, 180956, 72036, 2528, 124757, 59192,
    178979, 48553, 1284, 91313, 59686, 141230, 240113, 9914, 77442, 224530, 53421, 29538, 180401,
    11142, 26581, 91575, 71472, 23391, 111429, 158525, 105108, 94697, 3915, 214458, 203587, 80750,
    131929, 12351, 81147, 186155, 125029, 186213, 236263, 182533, 256737, 210032, 149702, 121194,
    312799, 104415, 270823]
private theorem eq34 : m30 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [204282, 27, 32212, 69918, 47078, 74547, 8145, 47096, 35523, 28391, 47599, 184061, 85110,
    130975, 28447, 228179, 51571, 28486, 25833, 31688, 70414, 95819, 20468, 70169, 70198, 50789,
    82217, 223961, 171831, 154571, 39249, 74672, 28546, 8236, 108738, 192703, 79608, 104447,
    93320, 21194, 173662, 213085, 39880, 32460, 39200, 143754, 28578, 137999, 204584, 224200,
    8349, 94498, 21265, 790, 229250, 95940, 52455, 59958, 206362, 181509, 144180, 32799, 230409,
    49579, 194189, 76994, 165474, 154781, 8980, 116253, 110238, 1284, 207716, 116068, 25753,
    165692, 96184, 100731, 145464, 27542, 76282, 204205, 92410, 205873, 76111, 93406, 21151,
    52609, 48519, 120629, 102385, 91205, 207156, 263454, 206602, 280378, 308514, 242000, 143056,
    53421, 156926, 60620, 129107, 36846, 77991, 29589, 122521, 263769, 100863, 41334, 13818,
    303785, 131827, 103260, 37460, 131919, 81147, 85336, 141236, 145659, 80422, 76200, 147440,
    71818, 211323, 286543, 135409, 204735, 36781, 271244, 76242, 145821, 10455, 189978, 119097,
    188313, 23078, 130778, 261515, 110807, 228387, 80636, 152116, 231474, 79379, 154964, 230383,
    204685, 91575, 199216, 79402, 188436, 86282, 172325, 36895, 229594, 55921, 35715, 105097,
    199868, 112317, 158304, 245139, 179110, 86585, 191486, 103308, 317467, 63281, 12271, 147082,
    138961, 185822, 111629, 224789, 80766, 205923, 232495, 138753, 22028, 224877, 12439, 158675,
    117393, 108013, 246274, 146439, 224953, 139053, 87079, 154789, 102896, 48060, 39848, 145627,
    224522, 151811, 243980, 145971, 95300, 191221, 10340, 21876, 231823, 245688, 118343, 22352,
    120686, 206054, 11142, 26581, 40104, 213664, 281581, 130569, 53559, 228320, 288704, 3693,
    53890, 103286, 121750, 175487, 138944, 276759, 175330, 182188, 214468, 97338, 185797, 118773,
    229434, 107890, 12351, 237758, 224824, 242181, 211283, 103452, 204927, 2854, 111715, 179055,
    306348, 193709, 86713, 86749, 312451, 139400, 169794, 310162, 285358, 323452, 105929, 256078,
    246494, 319813, 298719, 314313, 323813, 152974, 156562, 159779, 244915, 159812, 109236, 84241,
    192960, 56398, 265693, 311005, 133393, 317571, 329597, 286309, 176857, 269858, 92021, 328380,
    274163, 329126, 136173, 89262, 282120, 121043, 205509, 209955, 212253, 229975, 231122, 228673,
    230602, 314605, 126973, 187696, 240799, 295750, 290711, 7826, 114724, 210229, 263613, 44653,
    90105, 174528, 312799, 312812, 247482, 31477, 18433, 104415, 95104, 165225, 295498, 90599,
    218063, 258602, 162410, 168563, 314167, 188125, 230138, 78915, 321988, 153757, 150113, 308099,
    221299, 234540, 31597, 284552, 115468, 244362, 245612, 286492, 174675, 162846, 38661, 251787,
    203017]
private theorem eq35 : m19 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [69879, 51551, 219205, 49450, 69938, 31648, 66, 47602, 20265, 27317, 20334, 70274, 20337, 8165,
    76734, 25358, 166044, 69929, 39378, 29127, 96025, 29097, 76936, 150908, 318, 248638, 35943,
    76972, 21575, 70109, 82741, 20979, 39559, 1479, 141230, 204131, 857, 85485, 47657, 29571,
    184345, 116272, 152201, 86017, 37439, 124675, 163906, 229394, 151176, 145413, 234909, 36650,
    212516, 21420, 96052, 143046, 93555, 61244, 29468, 33696, 151427, 144983, 75338, 61102,
    146122, 80600, 199196, 53026, 3548, 96156, 257682, 138654, 252704, 54931, 82017, 3831, 104768,
    86687, 48181, 155350, 186268, 169841, 225700, 182533, 323326, 307539, 317634, 327069, 220779,
    309669, 322642, 202500, 258587, 227421]
private theorem eq36 : m35 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [8081]
private theorem eq37 : m35 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [51551, 31648, 94130, 69938, 49450, 25481, 266589, 20334, 76650, 28359, 25358, 8165, 166044,
    27317, 74519, 168002, 47602, 120426, 510, 47959, 20265, 118532, 85156, 150845, 82752, 93294,
    20337, 32288, 33424, 28427, 59179, 248638, 76715, 104136, 20843, 76972, 836, 188948, 82741,
    59686, 53124, 35943, 82427, 204131, 180359, 184345, 120030, 242056, 79997, 29097, 21241,
    166502, 20979, 1333, 123880, 36492, 116365, 857, 9477, 83109, 131278, 61244, 96156, 71472,
    37439, 94697, 172545, 124921, 55968, 54028, 146371, 116317, 48510, 144448, 151176, 145413,
    39559, 234909, 85451, 141230, 36650, 21420, 85592, 21575, 96027, 214189, 143046, 145710,
    178998, 204972, 60932, 50202, 60977, 54277, 205025, 144983, 257682, 154078, 120105, 48023,
    131633, 252704, 54931, 105108, 34274, 104768, 103326, 224753, 203587, 204868, 236092, 83229,
    86687, 147319, 186268, 225700, 207036, 305451, 309669, 117749, 294216, 258587, 212848, 156111,
    270823, 291278, 322795, 150140, 328327, 162561]
private theorem eq38 : m35 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [8081]
private theorem eq39 : m35 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [81874, 69879, 74547, 207104, 35170, 51562, 27329, 25325, 36321, 230863, 82199, 334, 45722,
    102555, 28391, 25474, 47129, 28838, 130961, 47119, 150801, 48326, 76936, 20629, 75861, 47599,
    48485, 45774, 51842, 25660, 51897, 74654, 33548, 185611, 35223, 8405, 32685, 465, 8643,
    256037, 253914, 74628, 188285, 104433, 104463, 248634, 59399, 229173, 85511, 31912, 75048,
    1165, 52882, 70572, 9250, 59759, 48519, 168067, 906, 36566, 192756, 52609, 91499, 253535,
    217577, 80473, 60389, 216247, 204648, 116152, 168119, 196910, 144323, 194223, 9691, 52693,
    70783, 837, 272329, 144447, 207998, 93069, 38788, 21575, 198790, 82958, 21404, 857, 181509,
    96025, 31802, 142681, 77127, 71105, 9790, 1286, 109998, 3115, 780, 224140, 116219, 217203,
    21151, 144182, 9324, 1132, 32799, 21113, 93375, 46207, 48568, 166634, 60809, 168092, 61276,
    276488, 33644, 241791, 129117, 30213, 101685, 203248, 46277, 189274, 280376, 181997, 143112,
    151246, 143131, 1737, 10998, 22301, 151946, 29507, 129940, 231823, 60605, 219332, 131200,
    54337, 206729, 29247, 143807, 204735, 11742, 77473, 36781, 23139, 231002, 22428, 241348,
    86860, 36895, 146288, 45926, 151356, 258759, 60495, 71746, 151821, 102040, 173515, 3181,
    288971, 274045, 131407, 154091, 71818, 197045, 211323, 2110, 53301, 130401, 79379, 146918,
    94652, 10148, 86301, 180773, 128277, 123980, 191263, 85969, 107762, 11988, 29736, 116547,
    95370, 199625, 54956, 12112, 12157, 12379, 4200, 239516, 141622, 40315, 138735, 40872, 46397,
    5048, 83278, 86618, 260506, 156471, 41467, 237014, 11535, 151741, 203449, 91715, 12817,
    101014, 41565, 105468, 112004, 2951, 41595, 55646, 55659, 146699, 77883, 130341, 272336,
    11869, 231443, 93114, 96973, 100664, 103142, 138605, 217704, 86387, 172451, 235044, 104745,
    185859, 276732, 169597, 163859, 30300, 117011, 36978, 184973, 277308, 34169, 34177, 119064,
    166755, 242051, 248356, 37021, 105110, 259595, 86536, 216907, 185925, 13294, 63247, 72149,
    12394, 256997, 26896, 147143, 206582, 50287, 62599, 141634, 151668, 117407, 152451, 168518,
    111197, 186114, 199345, 242090, 246274, 146439, 244038, 80006, 40999, 259690, 71163, 29911,
    163755, 136131, 111923, 132114, 158818, 245489, 96786, 12752, 81177, 62937, 5091, 5106, 54184,
    62991, 56110, 76200, 86361, 11905, 100687, 112171, 137333, 266093, 13243, 211384, 246099,
    63379, 129404, 117353, 205818, 165749, 12486, 97587, 156530, 249902, 86749, 241995, 145917,
    96778, 216918, 4445, 77355, 97695, 13649, 194397, 138850, 12906, 12919, 188529, 216455,
    101083, 14130, 30733, 87450, 105496, 125055, 256687, 35744, 167378, 303603, 82089, 159030,
    230315, 249983, 87584, 219827, 328666, 143887, 310147, 205225, 194126, 208879, 200206, 82529,
    315432, 159249, 5552, 311514, 137516, 5711, 98527, 191729, 65299, 235792, 32145, 132733,
    184676, 320244, 259465, 220121, 304966, 254492, 319833, 190066, 242550, 98666, 156562, 244915,
    132820, 109236, 203721, 325073, 170043, 184382, 159977, 228488, 302692, 253878, 91936, 209269,
    200755, 200777, 186617, 289285, 254620, 160227, 303095, 194787, 276802, 310744, 265660, 56322,
    226093, 117501, 252142, 240693, 139956, 42747, 267120, 128527, 250448, 306963, 133312, 261191,
    320484, 164610, 309384, 43016, 81498, 278434, 129043, 180501, 125843, 284924, 325101, 28022,
    177146, 296231, 28036, 214104, 313395, 148756, 254886, 300884, 320553, 254929, 92021, 272784,
    197827, 262212, 320109, 262284, 309930, 133738, 204496, 126218, 175052]
private theorem eq40c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [226379, 283156, 261024, 247006, 277597, 122810, 272842, 34700, 117621, 187253, 7043, 190875,
    319910, 251998, 16404, 294508, 174392, 140599, 226575, 126461, 312316, 149184, 251377, 82389,
    202293, 167085, 92668, 90402, 212809, 290622, 134816, 115099, 184131, 311219, 247463, 259201,
    167847, 300165, 222110, 247581, 196794, 329612, 19040, 115389, 119713, 118008, 252391, 267862,
    19163, 19182, 213456, 19231, 19235, 227678, 284568, 99714, 324173, 313755, 284206, 320714,
    184010, 156222, 188242, 273388, 188913, 295883, 312159, 325787, 178755, 80199, 253210, 192582,
    92687, 253819, 178833, 92263, 196309, 107407, 279094, 315944, 234879, 212368]
private theorem eq40c450 : m40c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1,
  1) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat := [8081]
private theorem eq41 : m40 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [8081]
private theorem eq42 : m40 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [8081]
private theorem eq43 : m40 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [8081]
private theorem eq44 : m40 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,1,3) (0,1,1) R10.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq17
    sp17
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,2,5) (-2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,2,5) (-2,-1,-1) (0,1,1) R10.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,7,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,5,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,7,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,5,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,3,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,3,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,1,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,3,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,1,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,1,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,7,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,5,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,7,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,5,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,3,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,3,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,1,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,3,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,2,5) (-8,1,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,1,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,2,5) (-2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,-1,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,-3,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,-1,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,2,5) (-4,-3,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,2,5) (-2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo3.R10.NegX
