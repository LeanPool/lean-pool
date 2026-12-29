/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R10Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R10.NegX
/-- Packed bitset 0 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask0 : Nat := sunMask% [
  "f08f0effaf06f5df77f3cf06f3bf1ff2aff6fc8f17f4ff2ff19f37f0ff06f09f8ff0af06fabfa6ff8f06f1",
  "8f07fffffff2ef26faef2eff7fffff4f4fffdfffff6fffffef4fff6f6fff4f5fff4f6fffdfdfffffdfff4f",
  "4fff6f4fff5f4fffcf4fff4f4fff4f4fff6f6fffff6ff22f26ff2f26f3bff7f62f26faaffff22f26f62ff7",
  "f62f2ffbbfbff2ff26f33fb7f23f26fa2f27ff3f26fbafafff7ff7f22f26f22f6eff0f94fffffffd9fbdfc",
  "0ff6feef5ffffffffc0f15fe2fffff5f55ffff14fd0f94fc2f14fc1f14ff0f14ffffffff0f1cfeaf36ff2f",
  "fef18f04ff2fa6ffff35f50f04fbaf0ff32ff6f78f15f50f2ff11f15f1ff15f10f05fffffff90f0cff0f0c",
  "f10f0fff1f04f72f26fb2f3eg10/04f99f3df11ff5f2af0ffa2f26f44f55f62f2fff1f15fcff04f4ff04f0",
  "2f14f91f15ff8facf10f05ff0f04ff2f2ff22ffef00f04ff0f04f5ff75f88f8cf2af0fff2f26f44ff7f40f",
  "2ffffffff0ff04f00f04fffffff80f04ff0f44f14f05ff0f04fffffffa2f2ef32f26ff1f04f39f35f1ff24",
  "f7ff4g14/54f2ff11f15f1ff04fffffff12f04fdcfccff4f4ff56f45ffff0ff33f26f32f2efccfdcff8f8c",
  "fddffdf88f8cfaaf8ffaafafffffffffafaffd9f9dffff9df88f8cf8ef8cff8f8cff8f8cfbefafff8f8cfb",
  "afbefbafaefabfafffaffefffffffaafaefaafafffbfbffeafbfffafeffbbfbffaffaefaafaefaafaffbaf",
  "aeffafaefbafafffafeefaafaefaafaefabf8dff0f05fffffffc2f0ffaaf0ffa2fa7fffffffc1f2ffb1f15",
  "f8ff05fffffffc6f45fd4f45ff0ff5f90f05ff0f05fa2f37ffffffff2f36ff1f14ffdf35ff0f54ffaf1fff",
  "2f36ff2f77ff1f3g11/15ff2f1fff2f14ff0f16ff0f14ff0f17ff0f14ff6f7fffff3g110/0ff04ffff14f1",
  "ff35f1ff15f2ff0ff2ff27f4fff5f4ff2ff1ff15f0ff0ff0ff14f1ff84fcff44ffff05f3ff15ffff4ff3ff",
  "37f2ffaef15f15ff3f37f19fb5f5ff15f3bf1ff33f37f71f15f5dffff51f35f1ff15fffffff53f35f93f15",
  "ff9f9df15f15ff1f15f33f3ffffffff00f84ff0f84f19fb5fffffff6efcffffffff48f95fffffff33fb7f4",
  "ff94f22fa7f02f84fa2fa6ff8f84ffffffff1f95f22fa6f6ffeef10f5fff0f1ff19f3ff00f9ff3ff1ff66f",
  "7ff40f1ff4ff3ff3bfbff0fffff88f9ff03f1ff80f5ffffffff54f5fff8ffff22f3ff22f3g11/26fbff37f",
  "ffffffbff3ffaffa6ffff3fffff2g11/77fffffffaff66faffaefffffffbffafffff26fafffefbff3ff55f",
  "57ff1f5ffddffdff1f15f7ff5ff33f37f51ff5f51f3ff11f1ffffffff1ff1df9bfddfd7f5dff1f15f31f35",
  "ff1f15fffffff33ffff20ff4ff0f8ff39fb5f20ff4ffaffff22faff64f95f68faff31fb5f2ffc4f2ff84f6",
  "2f94fa0f84fffffff30f95ff0f86f23fb6f2afae"]

/-- Packed bitset 1 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask1 : Nat := sunMask% [
  "ffffffffafeeg16/dffeaffeg19/cffcffc9fcffdffffffbg22/eefefffefeeg116/2f2fffbfffff2f2fff",
  "afffffaf6eg22/3g12/eff3fbfff7feg15/6feeff2f7fffffbg11/bfffafffffeg10/effbg17/bfffefbff",
  "fffffffbfbg20/eafffffag121/3fffbf3fffdg11/bf3g11/3fffff3ffdff3ffdff7fffffffff9f7fff9fb",
  "fffdg17/bfffffff3fffef6fffff7fff8fafffbf9fffbf3g11/2ffffffff4fffffc8fcffffffffe4fcfff8",
  "fcg21/2f2fffff3g11/3fffffbfffffdg17/7fffff3g17/bdffffdfffdfdg23/bffefffeffffacg10/bcff",
  "ffbffeffag11/bg14/cffadfdffbdffffecffffadg17/effffbg113/bfff7f77ffffffff3f3fffbfffffbf",
  "b7g10/3fffffbg27/3ff7ff7f37g11/7g10/37ffff37fffff5ffff75ffff9fffff77g10/3g11/9fffff1g1",
  "1/1fffff95ffff3g128/6fff6fffff6g10/7fffffeff7fff7g10/6ffffffff6ff6fffff7ffffffefeffeeg",
  "10/77fffffff7fff7fffffeffffffff7f77ffbfb7ffffbdffffdg21/3ff7ffff1g15/3f1dff9f9dffdf5df",
  "fffffff7fbffffffff6ffb7ff2f85ffffb5ffffffffeg10/ebf9dffffffff3fb7f6ffffff2fa7fdfffdff3",
  "fbfffaf85g13/eefaefffffef7ffffffff1g11/bfffff9ff7g20/bff7fffffdff9g11/5g11/dffffffff7f",
  "fffffff7g11/66ffff7g23/bfffff6g26/effeeg23/effff3ffffff7ff3f5ffffffdff3f35ffffffffbf77",
  "ffbfffffff3fff3f3g11/1ffffffdff7f5dff3ff5ffbf37g14/3ffffffff6ffffeg12/6g13/effffffffaf",
  "ffffb7f6ffe6ffffa7g10/aeg10/b7fffffff7fff7ffffae"]

/-- Packed bitset 2 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask2 : Nat := sunMask% [
  "ffffffffafeg20/eg23/cffefff9ffffdffffffbg29/efeg117/2f2fffffffff2f6g11/7g39/3fffff7feg",
  "21/2f7g21/efffffeg301/3fffff6fffff7fffffefffbfbfffff3g20/6ffffffbg11/7fffffbfeg29/bg11",
  "/3g29/7fffff3g23/dfffdfdg23/bffeg26/bffeffbg29/bffdg14/ag23/bg113/bfffff7g11/7g11/bg11",
  "/7g41/3g263/eg17/6g11/6g17/eg39/7f7fffffbg33/3fffffff1g21/9f9fffdf5g20/effbfffefafffff",
  "bfffffffffeg11/bf9fffffffffbfbfffffffffbfbffdffffffbfbfffaf8g35/1g17/bff7g20/bff7fffff",
  "fff9g11/5g11/dg29/7fffff7g23/bg65/3fffffffff7fdfffffffff3g17/bg11/3fbg11/9fffffffff7ff",
  "fff3g23/3g61/eg17/eg29/ef"]

/-- Packed bitset 3 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask3 : Nat := sunMask% [
  "ffffffffafeeg20/eg22/dffefff9feffdffffffbg149/3f3fffffffffafefffafffffaf7g23/3g12/efff",
  "fbfff7feg15/7fffff2f7fffffbg15/efffffeg31/bfffeg11/bfbg21/bfffffag223/bfffffeg11/afffb",
  "fbg75/bfeg72/dffffffffdg32/effffacg16/bfffffbg11/bg17/adfdfffdg10/adg22/bg113/bfff7f7g",
  "11/bfffbfffffbfbg11/3g33/bfffff7f3g240/efffffeg16/eg17/7g11/6fffff7ffffffeffffeg11/7g2",
  "9/7fffbfbfffffbg35/1g21/df9dffdf5dg10/bg11/bfffbf8g27/bf9fffffffffbfbff7ffffffafaffdff",
  "ffffbfbfffaf8g17/bg125/7fffff7g23/bfffff7g59/3fffffffff7g23/bfffffbfffffffbfff3g13/dff",
  "ffffdff7fffff3ffdffffbg15/3ffffffffeg17/eg34/eeffffeg11/eg31/"]

/-- Packed bitset 4 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask4 : Nat := sunMask% [
  "f19fffffff1ffffffff3df5ff3bf3ff3bffffdff1ff5fffff3ff3ff1ff2fff9f9ff5ff7ffbbfffff9f0g20",
  "/bff3g111/3fffffbg10/73f6ffafffff2fffff63ffff63f6ffbbfbff2fffff33fbff6ff7ffa3fffff7f7f",
  "ffbfffff7g10/a3f6fff1g11/dfbffd1g17/9f5fffbg13/7ffd5fbffcff7fffbfdfff1f5fffffffff7f5ff",
  "fffffff3g11/bfbfffffffff3f6fffbf6fffffffff9f9fff5f6fff3f3fffff3fff3f3fffffffff1fffff1f",
  "ffff1fffff7f4fffffffff3g112/01fffffff7ffffffff99feff3bf3fff3fbff45g16/1ff2ff11f1ffffff",
  "ff81fdfff9fcfffdg16/a3fffff3g13/bfffff6fffff6g15/5f6fff3f3fffff3g11/7fffdfdfffffcg11/c",
  "g11/affcdfffffdg10/9dfeffabfaffabfbfffffffffbfag14/99fbffcg12/9fbg20/bbfag23/efffffaff",
  "fffbfffffbg11/bfffffafffffbg17/ag26/affffffff5g11/4ffaff2ffaffbffffffffdff2ffbff3ff8ff",
  "effffffffcff7ffdff5g17/4g15/bfffffbfbfffffbfff9fffffbfbfffbfbfffbfffffdg17/bfbg11/dfff",
  "dfffff9g19/bg110/8g14/bff1fffff6ff2ff2fffff5fffffcff2ff7ff7ff0ff2ff5ff1ff5fffffeff7g17",
  "/4ffffffffag12/bf3fffdfbffdffdff3bf3fff3g10/ddffff73f3ff1ff3ffffffff5ff7fffffffff9f9ff",
  "f5fffffffdg14/abg13/bffffffffeffefffffffffbf9ffffffffbbfbffdfffffbbfbffffffffabfffffff",
  "dg11/dg14/13fffffbf1fffffbff33fdff3ff3ff6fffff53f5ff4ffffffbfbff0g11/5fffffd3f5fffffff",
  "ff7g37/bg11/3ffaffbfffffbg17/7ffffffffeff7ffeg20/7ffffffffbff3ff55fffffffdfffffffff1fd",
  "ff7fffff73fbff51ffff51fbff73fbffffffff5ff9ffdfffffd7fffff1g23/3fffff5g11/dg17/7fffff5f",
  "9fffdfbfff7fbfffffefffff9fffffffff5g17/7fcg11/bf"]

/-- Packed bitset 5 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask5 : Nat := sunMask% [
  "g10/bfffffffffdg16/dffbffffffffbffbff9ffafffdfbffdg12/dfbg23/bg117/bg11/3f6ffffffffag1",
  "4/6ffffffffbfffffbffbfffffffff3fffff7g23/3f6g17/bfffbg23/bg19/bfffffffffbfffffbg23/bg1",
  "3/bfffffffffbfffffbg13/9fffdfffff3fbg21/1fffff3fffffbg17/3g121/7fffffffffbfefffbfbffff",
  "fbffeg20/affb3f3fffffffff7fffffffeg21/3g19/bfffff7g21/df7fffff3g23/dfffffdg23/bg27/bfb",
  "ffaffbfffffffffbfag14/99fbffdg12/9fbg21/bfag119/7g11/7ffffffffaffbg11/3ffbffbg23/7g263",
  "/bg11/aff3g14/2ffffffff0ff2fffffbffdg50/7fffffbfffffdfffbfbg15/dfffff3f3fffff3g21/9f9f",
  "ff5g37/bg21/bf9ffffffffbbfbfffffffffbfbfffffffffbfffffffdg33/bf1fffffffff3fdfffffbff7g",
  "18/bfbff1g18/3f5fffffffff7g52/affbfffffbg65/3g11/dfffffffff1fdg15/bfffffffbfff3fbg11/d",
  "fffffffff7fffff1g23/3g61/eg35/eg13/"]

/-- Packed bitset 6 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask6 : Nat := sunMask% [
  "g10/5ffffffff7dg22/5fffff7ff7ff5ff6fffdfdfffff7fffffffffdg25/7g128/7fffffefffff6g11/6f",
  "f6ffffffff6g14/7g11/7g20/eff6g20/ddg37/7g11/7fffffffffdfdg11/dg41/7g15/df7fffff7g33/df",
  "ffffffdg131/7g14/7ff7g29/6fffff7g17/eg69/df6fffff7fffff7g15/dfffffffcg50/eg20/eg15/dg1",
  "7/dg25/eg119/dg14/eff7g14/dff7fffff7ffeg14/7g23/5g248/5fffffeffeff6g11/cff6ffffffffdff",
  "7ffdff5g29/4ffffffffeg23/dfffff7ff7g14/ddg10/5ff7g11/7fffffffffdfdfffdfffffffdg41/eg53",
  "/dg11/dg23/7ffffffff7fffff7ff7g14/7g11/7g80/7ffeg38/7g23/7g11/7g21/dg43/dg101/eg35/eg1",
  "3/"]

/-- Packed bitset 7 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask7 : Nat := sunMask% [
  "g10/3ffffffff3ff7ffffffff7g11/5g14/2fffffbff5g38/3g131/effafffffag11/eff6ffffffffbffff",
  "ffffbffeff7g35/6g17/bffdg38/7ffffffffcff7fffffdg41/bg29/9g11/bg11/bg170/bffeff7ff3ffff",
  "fbg23/afffff3g65/7g23/7fffff7fffff7g17/dg50/bffeffaffag17/eg17/bffcg38/ag119/5g11/5ffa",
  "ff7ffbffbffffffffdff3fffff7g14/cff7fffff5g17/7g254/6ffaffag11/cff6ffffffff3ff3fffff1ff",
  "5g26/6g29/bffdffdff3ff3g14/dg11/7ff7ffffffff5g56/bg23/9g11/bg11/bg53/7ffffffff3fffff3f",
  "f3g23/bff3g11/5ffffffff5g65/bfffffbg29/7g23/7g23/dg11/dg11/bg11/bfffffbg11/dg137/eg13/"]

/-- Packed bitset 8 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask8 : Nat := sunMask% [
  "g10/dg26/dg17/dffeg188/efffff7fffff6ff6ffffffff6g14/7ffeg32/6g15/dffffddg19/dg20/ddg73",
  "/eg23/7fffff7g15/dg19/eg131/7ffffffffddg16/5dg16/5ff6ffddf7fffffffffdfffffffeg71/7ffff",
  "f7fffff7g11/7g68/eg14/eg59/eg164/eg72/dg214/5ffffffffeffefffff5fffffeff6ffffffffdff7ff",
  "dg11/eg89/5g30/dg61/dg77/7ffffffff7g11/efffff7ff7ff6g11/6g83/eg38/7g35/7g21/dg16/5g26/",
  "dffffffffdg92/eg35/eg13/"]

/-- Packed bitset 9 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask9 : Nat := sunMask% [
  "ffcfbfffefbfffdffffbffafffffffffefffffdfbg14/9ffafffdfbffdffefffffafffcfbg21/efafff7ff",
  "fff6g11/6fffffefffff6g11/7g35/efffff6feg17/efffefbfff3f3fffbfffff2f6fffafffff2f7g23/3f",
  "ffffbfffff2fff3fbfff7feg21/2f6fff2fbg11/bfff6fffffeg10/ebfffffbfffff7f7fffff3fff7fffff",
  "ff7fff3fbfff2g23/2g221/3f3fff7f7ff7ff7ffaffafffbf2fff3f3ffeg20/afffbfbfffffffff3f2ffff",
  "fefff7f2g15/3f6fffbg77/dg29/dfdfffbf9ffffffffaffbffaff8ffabfbfffffffffbfbg14/b9f9ff9ff",
  "afffffffff9f8fffffag17/ag113/9fffff1ffffffffdff3ffaff7ffaffbffffffffdff3fffff7g14/dff7",
  "fffff5g11/3g251/7fffffbfffffag17/3g11/0fffff3fffffafffffcg11/1g29/7fffbfbfffffbfffbf7f",
  "ffbg11/dfffffff3fffff1g21/df9fffdf5g21/afbfffffffff9fbffffffffeeg11/9f9ffffffffbbfbffc",
  "ff9ffbbfbff9ffbfffbfbfff8f8g23/efff1fdfff3f7ff39ffff11fbff3ff1fff7ffffd9fdffffffff3bfb",
  "ff3fffffb9f9ff1ffbfff1f5fffffffff5f5g15/3f3g11/7fffff7g23/bfffff7g11/7ffffffffbff7ffff",
  "fbg29/3fff5fdfff7fdg21/bfbfff9fffffffbfff3fbg11/dfffffffff7fffff1fffffffbg15/3fffff7g1",
  "7/6fffffeg23/7fffffffeg15/6feg27/efff"]

/-- Packed bitset 10 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask10 : Nat := sunMask% [
  "ffffffffefbfffdfffffffbfffffffffefffffdfbg17/afffdfbg11/bfffcg25/bg117/3f3fffffffff2f6",
  "fffafffffaf7g23/3g11/7fffffbfff7g23/2f7fffffbg15/6fffffeg10/eg20/3fff7g11/3fbfffag23/2",
  "g223/3fffff7fffff7fffffafffbfafff7f7ffeg24/bg23/7g17/3f6g81/dg37/bg14/effbfffffbg11/bg",
  "17/bffdffbg35/bg113/9fffff1g11/3g11/bg11/3g29/dg11/bg257/bfffffag17/3g11/2fffff3fffffb",
  "fffffeg11/1g29/7fffbfffffffbg35/3g21/dg31/bg20/eg12/bfbfffffffffbfbffeffffffbfbffdffff",
  "ffbfbfffag37/7g11/bff7ff9g23/bff7ffffffff9g11/5g11/7g17/7g11/7fffff7g23/bfffff7g59/3ff",
  "fffffff7g23/bfffffbfffffffbfff3g13/dfffffffff7fffff3fffffffbg15/3g61/eg17/eg31/"]

/-- Packed bitset 11 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask11 : Nat := sunMask% [
  "g10/bg47/afffffbfffffeg209/bfffff2g35/6g17/bg41/7g11/7g275/efffff2fffff3ffeg26/bg176/e",
  "ffeffbffbg29/bff9g38/ag119/1g11/7ffeff7ffaffbffffffffdff3g20/dff7fffff5g275/ag17/7g11/",
  "3fffff3g53/7g17/7g29/7g65/bg23/9g23/bg53/7g14/3ff3g26/3ffffffff9ff5ffffffff5g41/7g29/b",
  "g17/7ffffffffbff7g47/dg23/bg11/bg169/"]

/-- Packed bitset 12 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask12 : Nat := sunMask% [
  "ffffbfffffbg47/afffffbfffffeg149/bg59/bfffff6g41/bg53/3g11/7g257/3ffffffff7ff7g11/2fff",
  "ff7ffeg68/7g113/dg20/effdffbffbg11/bg20/9g38/bg113/9fffff9g17/7ffbffbg11/3g305/ag17/7g",
  "11/3fffff3g71/7g29/7g89/9g23/bg56/3g11/7ff5g26/3ffffffff9ff1ffbg35/3g47/7g11/7ffffffff",
  "bg44/dg29/bg11/bg169/"]

/-- Packed bitset 13 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask13 : Nat := sunMask% [
  "ffffffffefbg21/efffffffbg17/afffdfbffdg12/cg23/efbg117/3g11/2f6fffffffffaf7g29/bfffff7",
  "fff3fffff7feg21/2f7fff6g13/bfff6fffffeg17/bg13/7fff7g11/bfffffag23/3g221/3fffffff7ffff",
  "f7fffffefffbfbfff3f3ffeg20/afffbg11/7fefffffeg21/3f6fffbg130/effbffeffbg11/bg17/bffdg1",
  "4/ag23/ag119/5g11/7g11/bg11/3g20/dff7fffffdg11/3g263/ag17/3g11/0fffff3fffffbfffffeg41/",
  "7fffffbg27/dg13/1g21/df9fffdf5g21/ag13/bffffffffeeg11/bf9fffffffffbfbfffffffffbfbfffff",
  "ffffbfffffaf9g27/bfffff3f7fffdfffff1ffff7ffbfff7g17/bfbff7ffffff9f9fffffffff1f5g11/5g1",
  "5/7g13/7fffff7g23/bg65/3fffffffff7fdg21/bfffffbfffffffbfff3fbg11/dfffffffff7fffff3g23/",
  "3g61/eg17/eg31/"]

/-- Packed bitset 14 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask14 : Nat := sunMask% [
  "ffdca901d43f0556fff3773bffffffabfeab9f577985572affffff23f62a1f57b931f428ff76ba115428b3",
  "f77f5df46c0354ab0f5438g108/2f322a33b3fbaabafff3326a223f2a2237faaf322af6332aaabaaa22f6f",
  "a33333ff2f62a6f323a37f33abbbfff7ef6eeffffff223a2a0f1f080f9f1804f28ffd9888041448ffffff8",
  "f10088493f8ffffff26f62f9d9b9f14f408cf9f98f51f08fffffffcfdcc04108a041f2cg111/00800f0186",
  "4de4ff19028049f082af22acfd64c84930ccfd44c22f62a919319ffffff4f9018119008b1915f5df44c009",
  "0aafffffffff23bffffff32fa3ffbfaeb32f22f32ff2bfff76ffefbabffffff3ff62b3bff3b3ff62b7ff2b",
  "ff7f7eff3f37f7ef6ff33f3bb32f22f0f10480090d814524ff31048401048ffffff8f10498c1348011f483",
  "3f77b5df75d10f448cf98dcdddccc9115dfffffff223fea0010680f900f4090fffffffff73f2fc4544f333",
  "33fff110f8533cf44564f26f66f1f139f10f4ffffffff1110ff91115fffffff00308f44544f0f12090cd21",
  "9fffffff5170804fa0f66322f8f3ff8ffffff041f2876f62a15131ff4f6084f1258179f08d5135f5cf64c0",
  "61a8a1533598f10fdcf901dfffffff1100f88100fb3333faf3fff841f0d803f1da2f62f911f1fd4f64def1",
  "35d99110dff595fdcf64da0188g115/8f7048acf8fafffffffb70088971f8ba722a8f70388c73088c7008b",
  "bf73bb9fb199cf408cf7019dd744c99715ffdf44c88f08acd7c5cff3008f09018f4564ff31488f01008f23",
  "66aff100cfc574cf99999f3f73bf11319f0f4f8ff1118f99a89f3f15ffcf44ff0108affffff2ff22b00901",
  "908920ff19f0922b2ab22b22b8fd009849f09ffffff22f66bffffff11f5ff6fb2ff91d11999915fdcfecd0",
  "0908b44d44d8ff88affffff9f9b9fff988acfdeeeafbaaa8f988acfffca8f988abffebebfbbbb9ffd9bdf9",
  "89a9f988adfddffdfffdfffffff8ff88a3f139933bf3b31135ff333bbf5f75d3fb37bbf135ffffffff1139",
  "933ff3f311339b1f79f7f1b19311319bf135ffffffffd57df311319fffeff5fff5ffffffff3fa0f72fbffb",
  "ffa2f9ffa0ff6fb4f1efa9f3fff3f13fb3f12ff0fdffabf13ff0f9ffbdf5efe4f12fe8ff3fbff1f119b1f9",
  "19fffffffff15991f919b3ff3bb9f1199fff3991f5399bfffbb3ff3f93ff5d95f31f93f33bb9f51dffff5d",
  "d3f159b1f31995f555dffffffdf57ffff5c4c5f744c7ff66fdf546cdf57fc7f766f7ff77f7f577d5ff44c5",
  "f545cffffffdff55f5ff44c7f54dedf554e"]

/-- Packed bitset 15 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask15 : Nat := sunMask% [
  "ffdca901d43f0156fff3773bffffffabfeab9f577985572affffff23f62a1f573931f428ff763a115428b3",
  "777f5df46c0354ab0f5438g108/2f322a33b3fbaabafff3326a223f2a2237faaf322af6332aaabaaa22f6f",
  "a33333ff2f62a6f323a33f33abbbfff7ef66effffff22322a0f1f080f9f1804f20ffd9888041448ffffff8",
  "f10088413f8ffffff26f62f9d9b9f14f408cf9f98f51f08fffffffcfdcc04108a041f2cg111/00800f0186",
  "4d64ff19028009f0822b22acfd64c84930c4fd44c22f62a119319ffffff4f9018119008b1915f5df44c009",
  "0aafffffffff23bffffff32f23ffbfaeb32f22f32ff2bfff76fbefbabffffff3ff62b33ff3b3ff62b7ff23",
  "ff7f76ff3f37f7ef67f33f3bb32f22f0f104800905810124ff31048001048ffffff8f1049841348011f483",
  "3f77b55f75d10f448cf98dcdddccc91155fffffff223fea0010680f100f0090fffffffff33f2f44544f333",
  "33fff110f85334f44564f22f66f1f131f10f4ffffffff1110ff91115fffffff00308f44544f0f120904921",
  "9fffffff5170804f20f26322f8f3ff8ffffff041f2836f62a15131ff4f6084f1258171f0895135f5cf64c0",
  "6128a1533598f10fd8f901dfffffff1100f80100fb3333faf3fff841f0d803f1da2f62f911f1fd4f64def1",
  "35d91110dff115fdcf64da0108g115/8f7048a8f0fafffffffb70088971f8ba722a8f70388c7308887008b",
  "bf73bb9731998f408cf7019dd744c99715ffdf44c88708acd745cff3008f09018f4564ff31408f01008f23",
  "66aff100cf4574cf99999f3f73bf11319f0f4f8ff1118f99a89f3f15ffcf44ff0108affffff2ff22b00901",
  "900920ff19f0922b22b22b22b8f9009849f09ffffff22f66bffffff11f5ff6fb2ff11911991915fdcfecd0",
  "0908b44d44d8fb88affffff9f9b9fff988acfdeeeafbaaa8f988a8fffca8f988abffebebfbbbb9ffd9bdf9",
  "89a9f988adfddffdfffdfffffff8ff88a3f131933bf3b31135ff3333b75f75d3f337bbf135ffffffff1131",
  "933ff3f31133931f71f7f1319311319bf135fffffff7557df311319fffeff5fff5ffffffff3fa0f32fbff3",
  "ffa2f9ffa0ff6fb4f12fa1f3fff3f13fb3f12ff0f5ffa3f13ff0f9bfbdf5efe4f12fe8ff3fbff1f119b1f9",
  "19fffffffff15991f119b3ff3bb9f1199fff3991f1399bfffbb3ff3f93ff5d95f31f93f33bb9f11dffff5d",
  "d3f159b1f31995f555dffffff5f57ffff544c5f744c7f766fdf546cdf57fc7f766f7ff77f7f577d5ff44c5",
  "f545cffffffdff55f5ff44c7f54de5f554e"]

/-- Packed bitset 16 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask16 : Nat := sunMask% [
  "ffffb9fffdbg23/bbfffff9g15/eaaffffbffffca9fffffffffdf8g21/eg114/bafbg15/ef2fffff2g11/7",
  "ff7ffffffff3fffbffffbff2ff2ag11/ag19/bff2fffff19fffffffff3bfffffcdfff6g11/2fdfff3fffff",
  "ffffef62g11/6dg11/9g11/dg10/2g221/bffffffff3fb7fffffeffff32ff3ff3bfff76g16/6ffffffbg38",
  "/af23ffffffafff9fcfff7fffffffcfff0g17/7g11/7fbfffffffffcf8fffffffffdg30/dg20/6fedff3fb",
  "bffffbfff7fbfffffffff6g11/8fcg11/9g139/dfff99g11/5ffef44g14/dff1g20/cf66dfffffffff1fdf",
  "ffffffff66g233/98fff9fffff77fffffddfff3affff77ffff10cfff77g10/73fffff1dfffff9fffffffff",
  "bf9fffffffff76g17/3bfbffbg11/ddfbfffffbf77bfff51ffdffbffffffffbff7bfffffff9f5g11/df9g1",
  "1/dg27/bbfffffcffffeeg10/99g16/ebfffffbffffdbg10/9g23/eefffffdffbfffff3f37ffffffff7f75",
  "g26/3ff3fffff3ff1f7bg32/bf33g11/dg28/b9fffff5g11/7fffff3ffbff7g32/bfbffffff9bfff99g11/",
  "dffff19fffffbbfff1fffff39g12/bfffffbg15/3g11/7g11/3fffffffdg16/4cfffffffff77ffff56cfff",
  "7g11/77fffff7dg28/7cg12/"]

/-- Packed bitset 17 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask17 : Nat := sunMask% [
  "ffffbfffffbg47/afffffbffffdeg34/eg114/bg59/bfffff6g41/bg34/eg15/efe3g11/7g35/3g221/bff",
  "ffffff7ff7g11/2g28/eg47/e7g113/dg23/dg38/bfcg155/d9g17/7g17/1g293/7g11/ag11/afffff7g17",
  "/3g47/3fffffbg28/d9g17/7g77/eg10/d9g16/ebfffffbfffffbg34/eefffffdffffffff3g14/5g26/3ff",
  "ffffffbff3ffbg35/3g47/7g11/7fffff3ffbff7g41/dffffdg29/dffffff9g100/deg67/"]

/-- Packed bitset 18 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask18 : Nat := sunMask% [
  "fffffffffdg47/eeg10/ceg10/dg23/eg141/2g14/7ffffffff3ffffffffbff6ff2g32/bff2g16/7g11/7g",
  "11/efffff7fffffffffef63g11/7g35/3g239/efffffaffbffbffff7g17/6g45/af6g71/cg11/dg57/7g23",
  "/6g13/cg155/dbg11/5ffff7cg17/1g20/ef66g10/5g11/76g244/7g11/7eg10/54ffff77g10/7ffffff5g",
  "28/7g45/bfffffff73fffffbg11/7g71/dg16/dbg17/bg11/bg34/eg57/3g11/7g86/7g11/7fffff3fffff",
  "7g32/bg31/7g11/7g41/7g11/7g11/7g24/4g10/77ffff56ffff7g11/77fffff7g29/7g13/"]

/-- Packed bitset 19 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask19 : Nat := sunMask% [
  "fffffdg35/dg15/eeefffffffffdeg12/cg21/eg115/eg64/6g12/eg22/6g16/7g23/afffff3fffffffffe",
  "f66g11/6g35/6g245/eg10/77g16/6g47/67g10/bfdg124/dg40/cg151/dfff9g18/eg17/5g36/dg268/eg",
  "10/94dffff7g17/7g82/55g14/bff7g24/9g52/eg10/9dg64/eeffffffffbg47/3g11/3g86/7g11/7fffff",
  "7ffbff7g34/bg67/bg47/dg33/5ecg15/7fffffffdg42/"]

/-- Packed bitset 20 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask20 : Nat := sunMask% [
  "fffffffffdbg23/bg22/eafffffbffffceg34/eg141/2g23/bffffffffbff2ff2g35/6g40/eg15/efe3g11",
  "/7g35/3g230/7ffffffffefffff2fffff3g22/effffffbg40/eg177/8fcg155/d9g11/5ffffd7g14/dff3g",
  "20/cfe7g22/eg252/dfffffafffff7ffffd1fffff7g11/3fffff1g29/eg35/dg16/d1ffdg11/bff7ffffff",
  "ffdfdg66/eg10/d9g17/bfffffbg40/eeg14/3g14/7g26/3ff3fffffbff1ffbg35/3g41/bfffff7g11/7ff",
  "fff3ffbff7g47/dg11/dg11/bg11/bg100/dg68/"]

/-- Packed bitset 21 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask21 : Nat := sunMask% [
  "ffffff7ff77f7ff7ffffff7g11/eg19/7fff7f7ff7fffff76g19/7ff76fffffeffff77g217/7ffffb3fff3",
  "f7ff7fffffffff7f7fbfffffffffbfbfff3fbg12/bffbbg14/7fffbg12/77ffffffff3g112/3fffffffffe",
  "ffeff7ff6ffffffffaf3ag10/3fffffffff6ff6fffff3g14/7ff2g10/77ff3g13/bfbffffff7ffeffffffe",
  "f32faff32ff2g10/bbbffffff3fff2b3fff3b7ff77ffffffff7f7eg13/bbffbbfaf2fffffafabefbfag11/",
  "efbfbg26/bbg40/bbfffafffbfeg25/6f6g12/eg14/6ff6ffff7fffffefffffffff7f7g21/ef66f7ff2fb3",
  "ef33ffffffff7fffeb6fafff6fa2g19/76ff6efff33ffff62bffffffb7ff6afffffffefffefffffffff37f",
  "fffbg18/7ffef7g14/bfffbfffffffbaffafbfff3ffff77fffffffbff3fffffffffef76ff3ffag120/abef",
  "ffeg10/6ebbfffbfaff2fffffffbfff3bffffffbfff3bbfff3bbfff6ag10/6eg12/bbffbbffff7ffff2fbf",
  "ffffbfffffffffefff7f2g11/afffff7fffffffff3fffffff7fbfffeg11/bg11/7g143/efefffffebffaba",
  "fffafafffffbg10/bfffffffbfffbbg11/eg21/afe7ffffb7ffffbfffffff7g34/33ffff3ffffbg66/73fb",
  "ffbffa2ffffaefffff7fffffff3fff3f3fff3f3fff6fffffffb7ff2g11/ef33ffaffbfbff7ff3fb7ff3g14",
  "/7ff3fbfff3fffffbfbg18/7ff7fffff7g23/7fffffffbfff3ff7g14/7ffffff6e7ff6fe7ff66ffffeeg13",
  "/7fff7f7fff7g25/7ff77e7ffffefffffe"]

/-- Packed bitset 22 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask22 : Nat := sunMask% [
  "g54/7fff7f7fffffffff6g19/7fff6g239/bg49/bfffbg41/3g239/eg47/7g42/afffffag11/eg31/bg107",
  "/eff7g49/7ffffbffffbg12/ebg29/7effffffffbfffffeg12/efffffffefffeg54/bfffbfffffffbaffeg",
  "11/7g20/eff6g128/efffeg10/7fbffffffaff3fffffffbfff3bffffffbfff3fbfff3bffff6g12/eg22/7f",
  "fffffbfffffbg43/bfffffffffbg185/afffffbg41/eg29/bfffffbg42/3fffff3ffffbg258/7g21/7g11/",
  "7g19/7fff7f7fff7g25/7fff7g13/"]

/-- Packed bitset 23 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask23 : Nat := sunMask% [
  "fffefdfffffffffeg25/ddg17/dffffdffffecg11/cfffffffffeeeg232/5ffffffffef6efffffcffff6g1",
  "1/affdff3ffffffff3ef6eg32/effcg11/7g220/bfffffffffefeffffffeffffaeg10/77g16/eg11/76g32",
  "/bf37ffffafafffbf8g11/cfffag27/bfffffffffdfffefcg11/cg27/eg23/edff7fffffffbg15/6feg11/",
  "eg11/bg26/3ff3fbg17/ebffaeg25/76f6ffffff7ff6f66bffffffbffffafffffffefefefffffffff37f9f",
  "fafffffbg12/5fdff6cg13/9fffdfffffffbafeefffffffd6f64fffffff9ff3fffffffffef76g128/efffe",
  "g12/bfffffbag10/bffffbffffffbfffffbffffffeffeg12/eg27/6fbfffffffff6g11/7g11/6fdg15/7ff",
  "fffff9g27/6g17/77bg18/3ffffff3f77bfff77fbfff7bffffff77g10/37g10/bffffbg46/effffeefbffb",
  "fffffbg30/dg19/dfffdg10/bffbffbf9fbfffbg42/33ffff3ffff9f7g15/dg46/4ffffbffbffafffffecf",
  "ffff5fffffffbfffffdfff7fb7ff7g32/bfbfffff7fbg18/5ff7g11/7fbfff7fbg12/7ffffbg15/7g11/7g",
  "14/5fff5dg16/4cfffecffff67ffff66cfff7fdfffffffff7ff7fff7g25/5fff5cg12/"]

/-- Packed bitset 24 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask24 : Nat := sunMask% [
  "fffffdfffffffffeg25/dg23/dffffeg12/cg244/5ffffffffef6eg22/afffff3fffffffffefeeg32/effe",
  "g11/7g230/efeg12/eg10/77g16/eg48/7ffffffefffbf8g124/dg10/bg15/6feg11/eg11/bg143/bg18/e",
  "g17/dg34/3g12/6g244/eg23/efdg23/9g46/7g34/77fffff7ffffffff7g11/7g15/bg52/eg10/bg65/bff",
  "fffffdfbfffbg43/3fffffffffdf7g15/dg63/edfffff5g17/7fffff7g34/bg67/bg46/5dg33/77cg15/7f",
  "fffff7g29/7cg12/"]

/-- Packed bitset 25 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask25 : Nat := sunMask% [
  "g60/dfffffffffeg23/eg233/7g11/eg77/cg11/7g239/eg47/6g42/bfffff8g43/bfffffffffdg17/dg79",
  "/6g57/bg18/bg29/76g14/efffffffbffffafffffffefffeg12/dg21/5fdg17/bg11/baffefffffffdfff4",
  "fffffff9g12/eff6g128/efffeg12/bg17/bffffbffffffbfffffbfffffffffeg12/eg29/bg35/dg23/bg2",
  "20/dg23/dg18/bfffffbg42/33ffff3g87/dfffff7fffffffbfffffdfff7fffff7g145/dfff5g17/4g37/7",
  "fff7g25/7fff5cg12/"]

/-- Packed bitset 26 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask26 : Nat := sunMask% [
  "fffffdg35/ddg17/dffffdffffeg12/cg10/eeg232/7g11/eg77/eg11/7g323/7g12/8g43/bg27/dg79/6g",
  "52/bg23/bg42/6ff6fffffffbffffeg22/7f9g23/dg17/9fffdg31/9g15/7g270/dg23/bg46/7g19/3g21/",
  "7fffffff77g11/7g10/bffffbg94/dg37/bffffdfbfffbg42/33ffff3ffffdf7g15/dg64/dfffff5g13/df",
  "ff7fffff7g61/dg40/bg42/dfff5dg35/cg22/7g25/7fff7cg12/"]

/-- Packed bitset 27 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask27 : Nat := sunMask% [
  "g70/eg266/ef6eg10/6g11/efffff3fffffffffef6eg32/effcg11/7g230/efeffffffeffffag29/eg45/b",
  "f3fffffffafffbf8g11/cfffag41/efcg63/eg27/6g13/eg155/bg12/5ffff6g18/dg20/6f66g10/3fffff",
  "ffffef76g234/bfffffffff6g11/7g11/efdg15/7fffffff9g27/7g19/bg25/3f77bg10/7ffffffff7g11/",
  "7g15/bg118/dg10/bfffffff9fbfffbg43/3fffffffff9f7g15/dg51/bg11/edfffff5g17/7fffff7g32/b",
  "fbfffffffbg35/bg23/bg64/4cfffffffff77fffffeefff7g11/7ffffff7g29/5cg12/"]

/-- Packed bitset 28 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask28 : Nat := sunMask% [
  "fffcfff1f53ff7f6fff3ff3ffffffffbfebffff77ff5g13/62fffffbffff42ffff6bffff7fffff7g17/47g",
  "122/bbffff33feffaff3ff23fffff3f3ff63f6ffffffff2fffffb3fbfffff2fff3fffffff3fffbg16/23f2",
  "g14/7f7bffdbdfff735g10/35fff7b7fffffffff7f77fffffbffff57fffbf9fff3g12/ddffffffff73f3g2",
  "20/efffffffff2febffbffeff2ff2ff2ff3ffff7g17/62ffbff3ffff67ffff6bfffffeg20/2f6fffffefff",
  "ff5dfff77fffffceg15/344fff776g10/77fffffdffffeeffffcdffffdcfff37g16/3f6ffffcfff5f5ffff",
  "fffff77faff6f7efffffffff37eff53feffffffff6f7efff3f9ffff4g11/5ffff37g15/474cg10/71fffff",
  "ffffbf0fffff2fffbf3fffbg18/e2fffbf1ffff62fffffffffbf0fffb7fffff75fffffffffb75ffffeffff",
  "f51g10/c1ffaf52ff3ff3ffffffff4ff2ffffffff2f6eg10/66ffff75ffff51ffffffffcf64g128/eg12/7",
  "e2ffbf7fffa763fff7f3ffe776ffffffffbf77fffff3ffff66ffff63fff776fff77fffff76fffffffff7e7",
  "ffffdfffff7fff6f7eff3ffbff6f72ff6ff7ffff73ffcf76ffffffff3f73ff9ff1g10/55fffff8ffffdfff",
  "cf5g27/bf7bffdff9ff3f7bff3ff7ffff75ffdg11/7f77g10/5g11/d9ffff5fffdffdg27/bfbfffbd8ffff",
  "fefffffffffbdbg17/bfffffbfffffffffbebffffddg11/dg10/ccffffffffbbf3ff33ffff33fbff7ff7ff",
  "fff7fff3f7g14/3ff3ffbffffffffbfff3f3fff7f7fff7g24/eg21/effffffffbffffebfffff7g11/3ffff",
  "f3fffff3ffffebfffff3g10/e7ffffffffbg13/7dfffffffff3fdfffb7fffff7bfff37ffffffbg11/bg10/",
  "7ffff37ffff3fbffff7fffff7dfffffffff379ffffdg11/7ffff7d4fff776ffff77fff756fff77g11/77ff",
  "fff7fffffffff757g10/5ffffff4fffffffff75ff"]

/-- Packed bitset 29 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask29 : Nat := sunMask% [
  "g10/3ff7ffffffff3g11/bfffff7ff5g14/2fffffbfffff2g170/afffff2g11/7ff7ffffffffaffffffffb",
  "fffff2g32/bff6g17/bg41/7g11/7g23/dg11/3g230/7ffffffffefffff2fffff3g23/afffff3g173/aff6",
  "ffeg14/7g62/eg119/9g11/1ffeff7ffbff3ffffffffdff3g23/7g23/5g251/bffefffffeff7fffff3ffdf",
  "f7ffffffffbff3fffff1g65/9ff3fffff3ff7fffff5ffdg11/7ff7g35/dg29/bg11/eg11/bg17/bfffffbg",
  "29/dg23/7ff3ffffffffbff7ff7fffff7g20/3ff3g11/bg71/bfffffbg17/7fffff3fffff7g23/7fffffff",
  "fbg14/dg11/dg11/bg11/bg155/dg13/"]

/-- Packed bitset 30 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask30 : Nat := sunMask% [
  "fffffffffdfffff7ffffff7g17/7g16/66g10/46g34/6g233/7g11/5g11/5fffff7g11/77g35/dg11/3g23",
  "9/effffffffbffbffff7g17/6g45/af6g11/dg59/eg11/dg66/eg14/6ffeg10/cg11/dg36/9g11/5g34/e2",
  "fffff3ffff62g34/77g10/d9g11/5ffff5g18/bg22/67g10/5g11/76g244/7g11/7g11/77ffff77fffffff",
  "fbf7ffffff5g28/7g45/3ff7g20/7ff7g10/7g60/dg35/bg35/dg10/efffffffffbg47/3g86/bffffeffff",
  "ff7g11/3fffff3fffff7g32/bg26/dffff7ffffffbffff7ffffffbg46/7dg10/7bg23/4g10/77ffffdefff",
  "f7g11/77fffff7g29/5g13/"]

/-- Packed bitset 31 in the quad geo1r10neg x certificate. -/
noncomputable def certificateQuadGeo1R10NegXMask31 : Nat := sunMask% [
  "ffffff5d4f4e445fc6454ff64fff4ecdcfce5f5f57666ff6445f46f5ff46ffffff4f4fc7444ff6ff6f7645",
  "4f5f4fff56ffffff6f4f56g114/c54f4f44ffcc454ffcefcfcf44ffcff77f7f666f6e444f4c44fffc464f4",
  "c5f4f4cf45ffc6f7f7e444f5f55ff5dffffffec4f4fffffff454f4f444fc4554ff44fcf4c454fc45fff576",
  "66fe6444f445fff55555fd56f4f44444ff4ff7f6fffffff44ffc4ffffff7e4ff4ffffff4d4f4c4effc44d4",
  "ff44fcf4c4d4fcf5f5f556e6f664d4f444dff4fffffff6f6f664c4ff46f6ff64c5f5g13/6ccf44ffffff67",
  "ef6e66efe6ffffff6fef6e66efe677ff7ffffffff6ef76feff6666ef666fef6677eff6ffffff66ef7feeff",
  "66ffffff6eef66ffffff455f4ef55fce455ff65fdf4e4f5fc6555f57eeffeeefdfcff4ff46c45f464f5f46",
  "ffffff6f7f66ffffff44ff56ffffff6d5ff6ffffffe54f4f664fcf676fff7fcf4f64ffcff55f5f666f6f64",
  "4f4f64ff4f6f4f4f6f5f4f6f4fffef6fef64ff5g13/6c6f4fffffff676fef66ffef676fffefef7f66ffff7",
  "77f7f6fef6f676f6f77ffff676f6f6f6fffffffff6fef7f666f7f6fff6ffffffffe6f6fffffff45ff4c66f",
  "feff5fff44fff4e45ffd455ff5566ff6666ff7e44ff44c4ff446fffe744fff46fffe646ff7f57ff5ffffff",
  "ffcff44ffffff6fff6f4fffcd45fff54fff4d44ffcf55fff5f7ff6746ff4544ff45ffffff4fff4544ffff6",
  "ffff764ffdf44ff45ffffff6dffe5ffffffd55f5cc64fffc54ffccfdf5cdd5fddd55f5dee6f7effffffc4f",
  "f5ce66f7fffffffc4fffcef6f7ee66f7fc4ff5cffffffec4f5cffffff5d5fddf55fd55f7ff55fdfdd555fd",
  "5ffffff7f7ff7555fd555fffd5f5ff75f5ff5555ff77ffff757dfff55fff5ffffff7d5fd5ffffff45ff4cc",
  "ccfcc454ff44fcf5cdd5fd5575ff5666f66ffffff4cff44644f5fff5f44444ff46f6fef444f7f46ff44fff",
  "fff6c4f44ffffff454fec444fc4454ff44fcfcc444fc4777ff766efe6666fef44ffc444cfc44f5fc4666ff",
  "67f7ff76c4fff46ffc4ffffff6fcffcffffff4f6f4c6f6fff4f6ff44fef4c4fffc55f7f557f7f7f4f6f46f",
  "fffffcf6f44ffffff6f6fff6fef66ff6f7fffff44ffffff7f7f55ffffff676f6ff66ffee76ffe6fef6ee66",
  "fee77ff7f66ef7e667fee66ff6effffff6f7fee6f6ffe6f6f6e777f7f66ff6effffff7f6ffeffffff676f7",
  "e666ffeffffff4fcf5cc44fd45f5fd56f6ff6ffffff44fff4ffffff4f4fd5555ff5efeffe444f5f4cff5ff",
  "ffffffccf74ffffff555ffd555fd5f55ffd5fdfdf557ff5d5fff5777ff7555fdfffffff575fd57f5fd5555",
  "ff57f7ff7555fdfddfffdffffff7d5fd5g12/666fe667fff6ffeffe666fe6777ff766ffe6676fe666ffef6",
  "66fe66f6ff6666ff6ff6ff6777ffff6ffe6ffffff6f6fe6"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R10NegXMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R10NegXMask1
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R10NegXMask2
private noncomputable def m5 : Nat := certificateQuadGeo1R10NegXMask3
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := certificateQuadGeo1R10NegXMask4
private noncomputable def m8 : Nat := certificateQuadGeo1R10NegXMask5
private noncomputable def m9 : Nat := certificateQuadGeo1R10NegXMask6
private noncomputable def m10 : Nat := certificateQuadGeo1R10NegXMask7
private noncomputable def m11 : Nat := certificateQuadGeo1R10NegXMask8
private noncomputable def m12 : Nat := certificateQuadGeo1R10NegXMask9
private noncomputable def m13 : Nat := certificateQuadGeo1R10NegXMask10
private noncomputable def m14 : Nat := certificateQuadGeo1R10NegXMask11
private noncomputable def m15 : Nat := certificateQuadGeo1R10NegXMask12
private noncomputable def m16 : Nat := certificateQuadGeo1R10NegXMask13
private noncomputable def m17 : Nat := (sunMask% ["g2160/"])
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := certificateQuadGeo1R10NegXMask14
private noncomputable def m19c0 : Nat := certificateQuadGeo1R10NegXMask15
private noncomputable def m20 : Nat := certificateQuadGeo1R10NegXMask16
private noncomputable def m21 : Nat := certificateQuadGeo1R10NegXMask17
private noncomputable def m22 : Nat := certificateQuadGeo1R10NegXMask18
private noncomputable def m23 : Nat := certificateQuadGeo1R10NegXMask19
private noncomputable def m24 : Nat := certificateQuadGeo1R10NegXMask20
private noncomputable def m25 : Nat := certificateQuadGeo1R10NegXMask21
private noncomputable def m26 : Nat := (sunMask% ["g2160/"])
private noncomputable def m27 : Nat := (sunMask% ["g2160/"])
private noncomputable def m28 : Nat := certificateQuadGeo1R10NegXMask22
private noncomputable def m29 : Nat := (sunMask% ["g2160/"])
private noncomputable def m30 : Nat := certificateQuadGeo1R10NegXMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R10NegXMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R10NegXMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R10NegXMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R10NegXMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R10NegXMask28
private noncomputable def m36 : Nat := certificateQuadGeo1R10NegXMask29
private noncomputable def m37 : Nat := (sunMask% ["g2160/"])
private noncomputable def m38 : Nat := certificateQuadGeo1R10NegXMask30
private noncomputable def m39 : Nat := (sunMask% ["g2160/"])
private noncomputable def m40 : Nat := certificateQuadGeo1R10NegXMask31
private noncomputable def m41 : Nat := (sunMask% ["g2160/"])
private noncomputable def m42 : Nat := (sunMask% ["g2160/"])
private noncomputable def m43 : Nat := (sunMask% ["g2160/"])
private noncomputable def m44 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [45991, 134826, 13576, 31495, 150015, 13886, 110460, 38736, 50354, 67577, 13793, 31327, 145733,
    78907, 61012, 19558, 62778, 46117, 17313, 85621, 46160, 38846, 22107, 33932, 17513, 13926,
    46111, 153572, 13782, 60575, 39474, 25618, 17602, 90763, 193040, 113783, 130546, 1164, 50377,
    1056, 826, 14253, 72304, 14299, 127886, 60450, 31350, 137060, 94645, 6737, 24369, 49392,
    68655, 6596, 166511, 67622, 17599, 166494, 22635, 130225, 18052, 46516, 961, 90908, 62047,
    33533, 49672, 5923, 62991, 6679, 167832, 90796, 51021, 76743, 150067, 33276, 17457, 67695,
    6041, 52836, 39065, 1108, 62690, 34782, 14932, 51028, 5992, 22119, 81725, 46436, 62629, 23544,
    104562, 62049, 56360, 20516, 9479, 150421, 54730, 54833, 98640, 120888, 105638, 52670, 77290,
    95747, 90973, 80350, 71007, 73452, 40819, 20924, 56186, 46792, 71583, 40382, 7525, 47220,
    1671, 111679, 47288, 129933, 189700, 149873, 125953, 90142, 20136, 215217, 46690, 140379,
    34885, 124202, 56266, 7363, 78313, 155054, 137273, 20546, 62007, 26232, 103392, 1558, 215539,
    51320, 72776, 137092, 77028, 7815, 98998, 15702, 35321, 86804, 111781, 115857, 51664, 91735,
    202938, 121856, 56792, 140785, 63510, 159037, 176835, 63943, 114003, 2670, 95807, 52562,
    20016, 158739, 35466, 207745, 61960, 102292, 8095, 137520, 98803, 8770, 114247, 102424, 47616,
    112095, 24763, 114716, 67722, 2399, 40504, 22919, 8282, 121782, 135803, 18921, 56252, 190538,
    1842, 145663, 96827, 145886, 22357, 105356, 19114, 162937, 47394, 15203, 85217, 78410, 150905,
    147958, 110804, 51689, 9096, 124738, 180319, 2648, 36038, 187143, 77096, 47507, 85074, 141936,
    166147, 102397, 70907, 20089, 122802, 149963, 1386, 96897, 35176, 202477, 15721, 114862,
    27397, 60035, 141203, 26885, 101948, 155922, 183150, 57466, 110881, 66615, 203882, 116047,
    155949, 71866, 159103, 131991, 27542, 27562, 121578, 218309, 151046, 184906, 193079, 209738,
    211168, 204902, 94939, 187606, 116291, 106308, 187621, 16037, 215526, 204318, 136266, 185020,
    183914, 213667, 219986, 222693, 71251, 222500, 210254, 102680, 191011, 16083, 171614, 213870,
    43063, 102738, 43079, 146466, 10224, 163486, 106532, 163498, 80412, 186762, 191520, 148129,
    201058, 182112, 213225, 126514, 74115, 79638, 48466, 160083, 208089, 218558, 206783, 213966,
    11084, 4636, 86324, 190136, 128870, 151749, 124849, 177680, 28615, 148570, 48586, 183621,
    146957, 58525, 37472, 162001, 170013, 182369, 44456, 160576, 202414, 177790, 156694, 94311,
    187006, 44612, 218696, 179865, 19291, 195525, 193814, 188519, 24919, 136942, 12148, 75456,
    75502, 197719, 188621, 18542, 200215, 170179, 89395, 173059, 109920, 152380, 50744, 12262,
    168766, 100571, 59074, 195625, 144366, 193887, 45214, 195023, 68331, 192079, 12664, 68345,
    157004, 135554, 216755, 71332, 190439, 154227, 84551, 12747, 170696, 68408, 209608, 124928,
    206920, 121165, 108394, 78745, 171491, 45576, 220200, 188266, 162841, 65725, 103163, 167815,
    220771, 220114, 207394, 139189, 200706, 59401, 178106]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [13537, 32464, 17179, 5560, 140024, 46399, 153712, 25199, 135030, 38810, 134169, 31556, 23724,
    71961, 46214, 101328, 96614, 5645, 25428, 86117, 59542, 22571, 17256, 17310, 31056, 19604,
    140045, 130512, 33407, 46158, 126907, 39576, 121245, 17362, 5756, 13812, 19765, 6204, 153184,
    31593, 29852, 6095, 126863, 24298, 13671, 90633, 34414, 55498, 6478, 72355, 147861, 6375,
    39748, 144148, 22585, 39426, 55931, 122783, 144722, 13942, 35014, 1569, 38951, 108945, 25856,
    46350, 61132, 164694, 130942, 207106, 46592, 171677, 735, 39899, 36003, 72093, 26090, 31041,
    62900, 95267, 134951, 14526, 14094, 59707, 161800, 18101, 30002, 73719, 68773, 25615, 96847,
    96858, 31930, 49473, 134406, 23595, 1040, 60549, 14973, 40344, 18068, 91682, 2361, 40460,
    66008, 167939, 131327, 92440, 189717, 14691, 20528, 79192, 177287, 46887, 86066, 7355, 40598,
    145017, 178515, 36340, 153267, 31880, 81970, 34999, 150733, 161865, 78440, 2540, 9142, 66306,
    24639, 51373, 20776, 60621, 155606, 2129, 77425, 40771, 14473, 73573, 153604, 61822, 38900,
    890, 5897, 31799, 34338, 24523, 59636, 7169, 92599, 90547, 35067, 53108, 1772, 130155, 207593,
    141827, 7684, 135809, 50563, 124974, 40190, 1832, 104792, 125494, 135853, 47814, 119800,
    178540, 19007, 46972, 24477, 35288, 143731, 40701, 15740, 122918, 36371, 41097, 92716, 137603,
    82223, 120080, 85944, 162079, 145032, 3044, 71628, 32125, 111829, 82534, 40745, 112049, 24662,
    47482, 49878, 41204, 82296, 26849, 158394, 179488, 98798, 163154, 158447, 73013, 9353, 31902,
    15896, 87821, 189585, 69452, 9703, 137623, 131884, 149681, 191353, 181781, 166164, 189786,
    223063, 194369, 42489, 155093, 172225, 157718, 190646, 88741, 74420, 107143, 194758, 28762,
    162737, 201085, 44470, 220132, 80993, 141116, 155321, 201677, 154088, 162040, 168171, 152212,
    199389, 33132, 164140, 44710, 165605, 100387, 28974, 196581, 38185, 195713, 201772, 211014,
    45279, 196338, 154906, 203257, 210811, 12762, 65549, 152748, 194083]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [5489]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27, 33675, 50296, 49187, 49293, 50333, 76475, 19545, 31661, 65975, 31509, 46081, 134838, 61070,
    76665, 97554, 25649, 25688, 175567, 29733, 113755, 150224, 21537, 50855, 67588, 72193, 114814,
    14012, 78863, 110822, 178505, 76852, 39080, 103634, 104670, 68704, 118152, 54763, 1508, 35231,
    46994, 56769, 41753, 49611, 27422, 66326, 72950, 99142, 132054, 204832, 90417, 85401, 44789,
    84561, 153679]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [13596, 33675, 50296, 17198, 17147, 90054, 23795, 50333, 61025, 65975, 46187, 130724, 31509,
    130741, 175567, 97554, 18789, 61070, 39231, 17214, 126866, 78863, 111256, 29733, 34644,
    114814, 113755, 150224, 61192, 67846, 72475, 99135, 21537, 76852, 61315, 67596, 66094, 1202,
    61147, 39080, 103634, 26305, 94754, 47796, 1508, 27023, 102135, 22471, 82389, 110839, 20674,
    49611, 23034, 114223, 72950, 27235, 92934, 141915, 99142, 208503, 3327, 64510, 142339, 180551,
    152080, 190842, 107502, 44582, 157940, 28915, 147181, 85401, 204720]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5489]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [27, 46038, 33675, 49187, 140028, 19574, 23731, 110618, 29733, 19545, 50807, 121245, 130512,
    5610, 84987, 17256, 90633, 25534, 46081, 49293, 31534, 25649, 121769, 155370, 120920, 31661,
    126863, 26026, 154956, 33573, 65975, 67588, 144148, 178407, 14192, 85771, 35014, 114814,
    68639, 13812, 97554, 173525, 14012, 122783, 111515, 6095, 95267, 124173, 735, 63101, 168426,
    145754, 71628, 181738, 39080, 1592, 80019, 110822, 57115, 41777, 24662, 72950, 98368, 56957,
    76852, 6079, 72109, 34473, 70819, 46746, 92233, 66008, 40488, 50415, 46856, 20528, 79192,
    114109, 7355, 97765, 125494, 78288, 40200, 51620, 153267, 178540, 80795, 40244, 46972, 77043,
    17870, 56769, 90163, 90189, 66306, 2546, 36474, 51373, 150404, 155814, 173589, 179548, 41902,
    14473, 40795, 32191, 56513, 15896, 49942, 19027, 146045, 81185, 72093, 66094, 24523, 150224,
    54120, 1623, 68704, 105277, 92792, 47729, 118152, 161800, 40474, 154340, 104792, 125060,
    135853, 57047, 36340, 66265, 63304, 119597, 35847, 66055, 7877, 60748, 49611, 66326, 143787,
    87654, 144800, 166579, 82296, 179488, 178505, 158447, 71051, 8760, 64316, 15928, 3327, 97104,
    87915, 204230, 217475, 132055, 211190, 43028, 178688, 163453, 206350, 217098, 197388, 209293,
    146717, 179312, 128803, 217635, 160209, 123466, 80439, 107143, 141369, 99922, 90394, 28762,
    143983, 221280, 141116, 89151, 208843, 140876, 201669, 183157, 37639, 119130, 44710, 200790,
    85401, 212497, 180126, 114774, 140471, 138812, 196339, 84500, 222523, 182828, 84561, 197835,
    200653, 89851, 152974]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [136480, 50296, 17362, 38810, 50333, 23724, 101328, 50851, 22571, 5560, 31056, 25199, 134838,
    126907, 59542, 19765, 103677, 46399, 5645, 31593, 66037, 25428, 31509, 29852, 22585, 96540,
    78863, 158, 31281, 72161, 34518, 23595, 118983, 61132, 13671, 33407, 26090, 31041, 134406,
    31799, 52903, 103715, 161507, 131327, 178515, 40771, 158394, 148067, 165452, 98843, 130942,
    96847, 49473, 50927, 5897, 60483, 72193, 55931, 141787, 91682, 2361, 203492, 56393, 167939,
    96967, 189717, 94754, 40598, 35231, 30002, 153951, 68947, 112049, 20776, 60621, 97242, 98798,
    87821, 203027, 194369, 42489, 88741, 10986, 190842, 162040, 168171, 211424, 133513, 75609,
    45279, 157036, 118711]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [54002, 18685, 17076, 136480, 19511, 382, 50333, 54199, 50851, 31593, 33393, 50296, 96540, 5552,
    13671, 158, 55411, 61128, 113995, 33683, 150025, 864, 52893, 134407, 55975, 60483, 112140,
    46826, 96967, 34988, 34518, 49473, 50927, 5841, 38988, 67773, 72193, 40081, 56393, 72620,
    7466, 72807, 72844, 114161, 47107, 98843, 153313, 194369, 215653, 27949, 180556, 43791,
    169778, 182798, 156977, 45729]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [33663, 5723, 32490, 50851, 13657, 59570, 5560, 126907, 162169, 50296, 110153, 66037, 31593,
    5645, 31509, 96540, 103715, 158, 54047, 60483, 78863, 6953, 23724, 13671, 50333, 52893, 27286,
    33407, 150025, 26090, 134406, 53230, 67773, 112140, 144368, 1508, 76988, 166387, 21776,
    112049, 98843, 105583, 93151, 49473, 50927, 91325, 55975, 77885, 7169, 115594, 91682, 26137,
    1729, 96967, 78190, 47796, 125020, 104805, 72620, 7466, 32125, 23034, 20776, 60064, 60621,
    153313, 27949, 190842, 44550, 83919, 162040, 223322, 75609, 100534, 45279, 175335, 157036,
    201298, 23347, 70575]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [54010, 18685, 136480, 19511, 382, 17219, 38810, 24161, 17362, 54199, 103677, 19765, 5645,
    33393, 55411, 25445, 59542, 108851, 61132, 122211, 96540, 61363, 5560, 25428, 126907, 118983,
    171677, 18769, 150025, 103762, 112140, 158704, 141877, 47570, 34414, 34518, 49473, 134407,
    5841, 55931, 208713, 141787, 63117, 124706, 35067, 203492, 129566, 189717, 35231, 20776,
    66496, 98798, 73885, 40876, 194369, 106971, 190646, 180556, 88741, 104894, 205805, 45729]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27, 13537, 33675, 50296, 49187, 17179, 5560, 61070, 90054, 31509, 19545, 5723, 5756, 50333,
    29852, 101328, 38810, 13812, 18789, 90633, 31593, 21559, 29733, 49293, 23724, 33407, 13671,
    46081, 50851, 17256, 65975, 121245, 175567, 78863, 72161, 6717, 126907, 154956, 130918,
    114814, 26090, 164694, 108959, 25856, 22585, 126863, 55498, 111256, 5645, 76852, 67588, 1592,
    96540, 130942, 97554, 53230, 17549, 35014, 95267, 125465, 55931, 1569, 113755, 150224, 14192,
    81970, 71628, 24662, 41204, 72950, 148067, 92934, 98843, 41541, 38900, 134406, 54047, 890,
    207106, 60483, 39080, 6095, 39899, 18068, 96967, 78190, 7355, 108995, 47796, 1508, 125494,
    76988, 178515, 153267, 52848, 90163, 174848, 66310, 32125, 40745, 112049, 20776, 60621,
    173589, 179548, 40771, 31799, 34338, 66094, 24523, 60600, 92598, 91682, 118152, 67846, 203360,
    161507, 53108, 26305, 111754, 24556, 1772, 189717, 135809, 94754, 124974, 56490, 102135,
    104805, 46972, 17870, 2540, 67988, 57315, 49611, 97008, 23034, 144800, 82296, 78987, 158394,
    69303, 99142, 73013, 98357, 98368, 73573, 153313, 8865, 3327, 203027, 27657, 42489, 186614,
    178658, 116416, 169377, 156165, 183370, 88741, 184693, 127630, 80439, 11137, 204407, 107143,
    152080, 190842, 141116, 208843, 201677, 154088, 162040, 44582, 157940, 168171, 167435, 223322,
    96216, 28915, 147181, 200790, 24952, 85401, 187071, 75609, 140471, 22272, 45279, 65264,
    154906, 84500, 157036, 210811, 212806, 201298, 84561, 117679, 118730, 197835, 76219]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [135030, 32464, 19604, 140024, 32490, 46399, 71961, 110153, 31056, 61315, 144148, 19765, 122783,
    24328, 96847, 119507, 81871, 735, 79439, 96614, 17310, 130512, 25206, 72109, 91325, 144722,
    61192, 72475, 36003, 24639, 99135, 22571, 25550, 49473, 38951, 61147, 134951, 60549, 171677,
    72241, 59707, 26137, 161800, 40488, 207593, 40190, 104792, 22471, 31880, 30002, 34999, 162079,
    9142, 69180, 60022, 111829, 114223, 47482, 49878, 98798, 27235, 189786, 179606, 180551,
    162737, 44470, 220132, 107502, 155321, 100387, 84463, 70487, 76233, 194083]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [33663, 49159, 32490, 23731, 30710, 31056, 31661, 150025, 120920, 55426, 110153, 130512, 68639,
    122783, 13657, 25550, 91325, 131381, 159398, 21776, 56769, 80019, 82269, 35984, 141860, 36003,
    110822, 54410, 150404, 140028, 6079, 17729, 77885, 25649, 92233, 115594, 112130, 26137,
    161800, 40488, 104792, 125060, 125020, 81259, 51620, 105676, 57115, 50605, 19027, 187895,
    44550, 83919, 196339]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [33663, 60429, 49159, 21520, 32490, 30710, 50874, 150025, 110153, 119507, 81871, 96614, 13657,
    25550, 25206, 91325, 40235, 159398, 21776, 73695, 82269, 35984, 20739, 36003, 110822, 8572,
    140028, 22571, 136569, 115594, 112130, 26137, 40190, 125020, 56668, 72475, 81259, 34999,
    162079, 69180, 141860, 105676, 105535, 50605, 60064, 150404, 49878, 19027, 187542, 180551,
    44470, 220132, 187895, 83919]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [32464, 140024, 23731, 46399, 71961, 31661, 120920, 31056, 34414, 144148, 14012, 19765, 122783,
    96847, 6231, 735, 131327, 41753, 96614, 130512, 6079, 72109, 144722, 167939, 207593, 9142,
    110822, 24639, 150404, 178505, 22571, 49473, 38951, 134951, 60549, 25649, 171677, 92233,
    104670, 59707, 68704, 66008, 161800, 40488, 14718, 40598, 40190, 104792, 125060, 36340, 31880,
    77043, 30002, 34999, 56769, 69180, 141860, 60022, 57115, 8572, 98798, 14473, 71051, 105583,
    19027, 189786, 97104, 87915, 194369, 138444, 160209, 90417, 220132, 155321, 211424, 100387,
    216875, 196338, 166309, 70487, 76233, 194083, 84744, 185880]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [5489]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [5489]
private theorem eq18 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-2, -1, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [50296, 13537, 140028, 46038, 13586, 50333, 46174, 31509, 5610, 110153, 50364, 46117, 13671,
    46081, 21912, 49293, 31674, 50851, 59570, 5723, 46048, 19558, 21925, 134992, 13812, 31593,
    29733, 70707, 150025, 141667, 29818, 67577, 154605, 6041, 908, 52893, 72109, 54047, 155399,
    60483, 31930, 14373, 34782, 56186, 24523, 20060, 65975, 140057, 33533, 53230, 6953, 130792,
    62690, 124690, 54514, 81506, 1164, 76852, 62991, 154956, 92345, 39335, 95250, 62554, 51107,
    34245, 183461, 1226, 864, 121769, 51055, 521, 76608, 24302, 178407, 150306, 6679, 78863,
    79110, 6320, 120853, 157452, 122630, 149003, 1592, 31708, 173527, 136984, 25826, 34164, 72161,
    6375, 81185, 51021, 49674, 56049, 144194, 17602, 52823, 76636, 54558, 80231, 111254, 66094,
    77885, 196792, 54658, 122148, 181601, 39080, 33225, 90908, 175510, 14192, 55829, 34706, 26305,
    54863, 95522, 147907, 40235, 54120, 135111, 105277, 32844, 40081, 51293, 35109, 126136, 51613,
    1474, 1791, 17794, 18921, 94754, 26337, 125494, 96827, 137273, 159398, 7438, 40244, 63211,
    52670, 72807, 125034, 112130, 137155, 111649, 71714, 26137, 67846, 78279, 129933, 1729, 96969,
    1772, 78190, 125020, 96897, 104805, 119801, 120888, 101780, 77028, 77043, 180254, 98696,
    115572, 21776, 27120, 32125, 35984, 141860, 180319, 66362, 112049, 20329, 124271, 36075,
    166638, 82544, 30245, 134455, 163025, 161155, 35573, 99079, 66529, 97050, 56547, 40382, 92598,
    115594, 47220, 161800, 174070, 171941, 54730, 30157, 7371, 80795, 72620, 47381, 77288, 115694,
    87532, 110822, 146067, 1948, 50605, 166579, 149579, 154970, 8572, 36080, 2078, 155805, 115880,
    2757, 32170, 63616, 71735, 57387, 20384, 8095, 148066, 95702, 73013, 59808, 105561, 73808,
    68111, 47107, 98368, 98843, 102426, 93151, 98924, 20413, 2237, 105589, 181639, 24074, 54504,
    29946, 115546, 22359, 122672, 35321, 69134, 63418, 82178, 67953, 73246, 166743, 51689, 49611,
    67073, 105676, 36038, 150404, 72938, 63559, 41216, 98747, 186731, 150805, 77096, 173589,
    80323, 101615, 105754, 134967, 85074, 20925, 24707, 120143, 153313, 103856, 40911, 8190,
    141764, 49975, 73072, 26987, 15494, 24810, 77528, 20587, 49598, 66192, 15759, 41723, 147958,
    77349, 73364, 71849, 131764, 135182, 125040, 14840, 36224, 205544, 52940, 189585, 155922,
    126228, 187492, 208503, 111307, 71866, 217071, 125114, 97104, 131993, 217465, 217485, 209738,
    159752, 222773, 112344, 66673, 216888, 127458, 174950, 173993, 191112, 204273, 213452, 126299,
    191780, 190944, 198182, 27756, 183849, 198223, 142271, 146317, 99424, 217347, 127489, 106406,
    127510, 146466, 57791, 151320, 55201, 159953, 184013, 193670, 187699, 157718, 191509, 43360,
    83192, 112629, 187763, 201058, 146602, 83251, 149755, 160010, 28130, 43497, 185145, 85272,
    169564, 88555, 156342, 160074, 112730, 192632, 116751, 195515, 205288, 16326, 4226, 127362,
    74225, 178793, 211706, 186295, 208355, 77579, 193758, 218558, 185234, 193762, 185249, 28467,
    204407, 43923, 146895, 74492, 124849, 203227, 167244, 146932, 205301, 200162, 179722, 179737,
    4687, 184785, 91082, 158875, 11385, 44096, 185396, 118477, 193332, 58349, 211838, 181526,
    142802, 210421, 37328, 117185, 215760, 44202, 209337, 91985, 90394, 175161, 37522, 44456,
    187895, 185542, 80992, 152154, 44550, 141116, 83919, 48746, 140876, 222054, 208603, 157940,
    58596, 37660, 129062, 11895, 83971, 183180, 140893, 184580, 214043, 125179, 177854]
private theorem eq19c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [24901, 164140, 28915, 159296, 117365, 217174, 24952, 170119, 111029, 103028, 207299, 212537,
    186330, 44902, 18562, 187083, 29099, 18600, 16693, 170266, 115441, 104412, 113265, 152429,
    187960, 181315, 12362, 215935, 45163, 38337, 115210, 121130, 170426, 168186, 196339, 12668,
    84502, 219574, 216755, 144793, 190437, 140648, 200622, 12747, 84561, 68391, 210312, 117679,
    127668, 59260, 12784, 183660, 199458, 168197, 89673, 147619, 52766, 219634, 202007, 89741,
    211689, 194141, 196747, 221432, 197835, 45594, 89851, 18644, 129464, 217436, 105106, 164586,
    13269, 65740, 13284, 152974, 199609, 139189, 13331, 168272, 213174, 192995, 110128, 38601,
    118006, 134110, 195391, 195668, 205525, 119033, 101164, 140313]
private theorem eq19c450 : m19c0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat :=
  [134826, 33663, 33675, 31495, 5560, 49187, 30710, 21520, 49159, 19463, 32490, 31255, 61070,
    90054, 90633, 17313, 38810, 110460, 33932, 33260, 31327, 17513, 50874, 31058, 130741, 18789,
    5692, 13657, 13886, 126866, 31663, 13793, 13926, 25550, 25615, 26090, 162169, 19965, 80671,
    17729, 168430, 189683, 67425, 113810, 50377, 29927, 72198, 114814, 108945, 126863, 33276,
    31799, 19826, 81857, 85088, 97650, 155331, 46516, 91325, 1569, 33237, 130546, 61086, 49392,
    150224, 31817, 125953, 23034, 66469, 34438, 826, 79038, 76743, 150067, 71538, 6647, 67622,
    81259, 36003, 2670, 144800, 95807, 9591, 41541, 46436, 61309, 67588, 136569, 125465, 18052,
    14973, 7525, 91682, 118152, 47288, 40504, 15611, 111754, 215217, 124960, 111781, 78410,
    155529, 73259, 71594, 82389, 150606, 129820, 20739, 63510, 22348, 54410, 24662, 207745, 73351,
    36523, 17881, 105703, 141163, 41483, 17457, 890, 1040, 1342, 7169, 1386, 40460, 2399, 95505,
    136584, 98640, 47796, 190538, 56490, 135853, 40211, 175467, 51320, 72776, 46972, 115632, 7466,
    81970, 17870, 145900, 52848, 82174, 51664, 54910, 82269, 63957, 30238, 53555, 27205, 63741,
    189775, 9711, 187542, 142136, 132080, 151129, 146291, 102680, 186246, 116416, 77551, 172412,
    146717, 169578, 179668, 79679, 156448, 37280, 117211, 94219, 154069, 37380, 130102, 160580,
    194196, 75185, 208837, 154088, 168751, 223322, 44612, 172833, 140471, 135554, 180893, 140244,
    201298, 164402, 59244, 38453]
private theorem eq20 : m19 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 134130, 21956, 5529, 60429, 5756, 13741, 17179, 61762, 13746, 17369, 23724, 126907, 25206,
    153572, 29852, 166511, 73695, 61012, 34338, 119507, 90565, 60575, 90918, 140785, 27433, 41204,
    5645, 101328, 145733, 34644, 38900, 17549, 22585, 96540, 161507, 24556, 130147, 40190, 108995,
    56668, 103392, 215539, 7815, 60035, 176835, 60621, 2706, 51410, 64039, 90667, 69789, 180551,
    152080, 187006, 124928]
private theorem eq21 : m20 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 7, -1) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27, 21956, 23731, 72015, 17369, 79102, 33753, 101214, 54217, 46420, 61762, 111218, 33789,
    166511, 19896, 77896, 153572, 145733, 55810, 94656, 22560, 50417, 19762, 68639, 101293, 51142,
    166386, 148657, 80019, 1893, 176835, 39687, 19714, 34644, 67773, 6095, 78163, 68704, 98552,
    80270, 113863, 144376, 56668, 27433, 158739, 131749, 2706, 158220, 90667, 194396, 222143,
    177063, 212806, 12808, 117709, 174781, 38466]
private theorem eq22 : m20 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 5, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [55396, 60429, 5529, 13741, 17179, 13746, 23533, 5756, 80194, 23731, 39324, 61762, 111218,
    72015, 17369, 25206, 33977, 153184, 51129, 5645, 153572, 33789, 79102, 39417, 60575, 77896,
    101214, 38900, 19762, 68639, 101293, 6452, 90567, 161507, 40701, 51410, 90667, 22560, 17549,
    1108, 78163, 68704, 130147, 199069, 207586, 56668, 178514, 27433, 2706, 51427, 53542, 171159,
    87943, 69789, 222143, 83331, 62476, 163964, 18528, 172990, 117709]
private theorem eq23 : m20 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 7, -3) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27, 134130, 21956, 23731, 17369, 13746, 60575, 54217, 25649, 39417, 166511, 153572, 61012,
    145733, 25618, 68639, 96540, 51142, 90567, 54252, 6079, 17549, 24369, 113783, 119507, 166386,
    80019, 52570, 47616, 5645, 101328, 38900, 34338, 67773, 68704, 108995, 103392, 7815, 60035,
    176835, 90667, 171159, 146045, 58525, 187006, 18542, 212806, 108548]
private theorem eq24 : m20 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 5, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [23492, 33663, 158130, 19366, 30710, 21520, 144115, 49159, 22080, 33789, 5652, 101214, 135016,
    72187, 38873, 18789, 23731, 180221, 19511, 23723, 140045, 68661, 157461, 136417, 111218,
    187361, 72015, 50438, 77896, 134203, 79098, 78120, 72214, 54592, 6452, 90054, 25550, 29929,
    127227, 79162, 23997, 6508, 110350, 25611, 96937, 50417, 101265, 20482, 168430, 61128, 70745,
    22560, 13858, 29898, 38988, 19619, 72198, 39304, 55892, 101293, 6293, 94656, 56028, 19928,
    19714, 79038, 22127, 136569, 33237, 87180, 6635, 114109, 19812, 25596, 63101, 13956, 71538,
    63153, 34866, 24396, 148686, 81259, 131255, 80019, 95757, 39687, 59676, 22032, 70819, 68639,
    56534, 56585, 50590, 27366, 159432, 46952, 47354, 87507, 144468, 56741, 59989, 129820, 87799,
    67988, 113995, 60063, 157504, 131448, 161191, 158220, 66469, 90667, 54958, 41454, 139427,
    150687, 90694, 61565, 82499, 56033, 81721, 60576, 14544, 68704, 145803, 202057, 56490, 103966,
    159441, 115632, 40015, 15702, 145900, 40701, 47840, 150557, 53152, 51664, 159478, 73259,
    113972, 164849, 68904, 145406, 9074, 35392, 20739, 41777, 176835, 61534, 53542, 162136, 32711,
    118910, 106013, 2792, 137343, 118799, 155694, 15928, 155716, 48056, 109161, 170834, 30869,
    169091, 62460, 176866, 216574, 57470, 96431, 142136, 212426, 66649, 82841, 132080, 42488,
    210526, 127293, 198693, 158547, 52043, 205141, 217120, 37280, 107348, 158292, 94254, 133111,
    78576, 160580, 222972, 195586, 37794, 149058, 138812, 117504, 16720, 200240, 179155, 164378,
    192910, 59244, 38418, 173324, 199496, 183205, 38466, 59345, 201920, 212297, 25131]
private theorem eq25 : m19 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, 1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [5489]
private theorem eq26 : m25 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 3, -5) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [5489]
private theorem eq27 : m25 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 1, -7) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [45984, 22429, 49187, 33675, 17369, 154934, 19431, 110618, 97297, 81793, 55380, 71710, 126844,
    153184, 32482, 31326, 38965, 25809, 22555, 826, 34644, 36003, 50874, 17513, 31058, 111242,
    46207, 67588, 76761, 114814, 33977, 81857, 92544, 61055, 76665, 17457, 72501, 183313, 67695,
    6986, 118152, 136168, 21764, 98247, 154193, 137310, 94859, 54910, 82269, 159015, 66559,
    166718, 24143, 143981, 117469]
private theorem eq28 : m25 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 3, -7) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [5489]
private theorem eq29 : m25 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 1, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33663, 33675, 49187, 158130, 55396, 30710, 21528, 49159, 25155, 61762, 144115, 33789, 38810,
    72187, 22080, 17313, 153184, 135016, 5669, 85629, 101214, 50874, 33753, 17369, 32490, 68661,
    18789, 126844, 187361, 134203, 61070, 111218, 130741, 90054, 5692, 17513, 31255, 19431, 72015,
    31326, 154934, 96937, 61230, 13657, 79102, 25615, 80671, 126866, 111242, 38965, 34129, 191057,
    77896, 61309, 33977, 168430, 50438, 31058, 61006, 29929, 71710, 136569, 71536, 19762, 6452,
    85088, 150250, 97650, 22560, 114814, 108945, 33237, 46420, 149286, 113810, 141700, 826, 79038,
    81857, 39377, 34438, 38928, 50417, 72198, 76761, 111441, 78163, 101293, 6293, 67695, 145803,
    24396, 131255, 23034, 82499, 24143, 33683, 39687, 46436, 25596, 62629, 34644, 17457, 67588,
    59676, 17729, 183313, 7169, 118152, 92544, 95505, 1413, 115616, 114105, 56275, 144376, 135853,
    166386, 81259, 178514, 87507, 145900, 40701, 150557, 56741, 73253, 59989, 150606, 144800,
    60063, 63957, 73351, 17881, 66469, 2930, 61565, 187457, 166718, 24847, 54461, 19714, 91325,
    1040, 81721, 68639, 46516, 68704, 56585, 26256, 49567, 136584, 1446, 113863, 199069, 35746,
    98640, 149015, 148686, 56490, 56668, 51320, 72776, 46972, 115632, 17870, 98247, 15702, 154193,
    137310, 155529, 145406, 54910, 129820, 35392, 20739, 159015, 36003, 27471, 27169, 9591, 55568,
    53542, 53555, 27205, 69002, 106013, 41454, 41456, 118799, 66559, 188937, 109161, 30869, 91719,
    103453, 21005, 57470, 142136, 87943, 132080, 194396, 127293, 69789, 175721, 191228, 52043,
    222143, 146717, 177063, 157786, 154042, 213361, 37280, 195752, 94254, 117504, 125601, 16720,
    179155, 140244, 154237, 59244, 190450, 12808, 52736, 52990, 117709, 38453, 38466, 53180,
    212297]
private theorem eq30 : m19 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, 3, -3) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [134826, 5560, 60429, 5529, 13741, 19463, 25206, 31495, 39324, 23533, 80194, 26090, 51129,
    33932, 33276, 50377, 162169, 25621, 39417, 111781, 2670, 90633, 47166, 126863, 6175, 31817,
    67622, 51427, 92968, 143848, 77551, 83331, 107342, 154069, 163964, 70324, 68418]
private theorem eq31 : m30 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 7, -5) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [45984, 19366, 180221, 13858, 5529, 55380, 19511, 24161, 49260, 29898, 55411, 23533, 22127,
    23997, 81793, 23723, 55749, 25621, 6126, 39417, 24207, 158739, 94656, 56368, 161507, 135268,
    96987, 80019, 67328, 150687, 189577, 216574, 96431, 55618, 107342]
private theorem eq32 : m30 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 5, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [45984, 60429, 31495, 5529, 180221, 25206, 39324, 23533, 26090, 29898, 23723, 33932, 134736,
    1261, 162169, 46246, 55749, 50377, 25621, 6126, 39417, 24205, 1318, 1628, 171861, 56368,
    161507, 96987, 190538, 48069, 98498, 216574, 77551, 211808, 222920, 107342, 154069, 217603,
    124647]
private theorem eq33 : m30 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 7, -7) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [134826, 5560, 19463, 31495, 23723, 13858, 180221, 23731, 46246, 26090, 33932, 50377, 22127,
    568, 31817, 33276, 126863, 111781, 158739, 64092, 90633, 76743, 38988, 54592, 150224, 94656,
    6508, 110350, 67622, 80019, 137324, 198693, 77551, 132610, 55618]
private theorem eq34 : m30 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 5, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [134826, 27, 33675, 21956, 49187, 46030, 30710, 23731, 19511, 5669, 17313, 90633, 31327, 5652,
    33260, 19574, 19545, 25534, 62778, 19615, 121245, 33683, 103707, 67425, 51142, 77896, 55411,
    67773, 55975, 114814, 126863, 113783, 193040, 5692, 38988, 22127, 25649, 20482, 31817, 52535,
    39665, 39687, 46436, 33276, 824, 71538, 55449, 33237, 54217, 68639, 150224, 113810, 153572,
    25615, 49392, 61128, 90694, 63101, 67588, 76743, 50959, 67622, 129820, 80019, 1893, 67988,
    113995, 41777, 23034, 24662, 9591, 15928, 6079, 1623, 7525, 118152, 56585, 150421, 46826,
    90913, 15611, 113863, 24396, 114109, 51620, 72776, 7466, 35847, 17870, 66326, 150749, 63510,
    176835, 158739, 63957, 17881, 35542, 105913, 2858, 178505, 40819, 105583, 97554, 17457, 70819,
    76761, 68704, 155499, 96264, 47288, 111706, 26256, 8976, 203360, 15044, 105620, 111754, 80270,
    8309, 176664, 98640, 215217, 46690, 56252, 56266, 148686, 144376, 125060, 145663, 148378,
    135853, 78313, 26370, 86794, 119597, 46972, 20218, 144800, 26757, 157504, 158220, 53542,
    162136, 64092, 68978, 150634, 72950, 80810, 69303, 137343, 69337, 55022, 93002, 87915, 32284,
    66649, 69691, 21097, 132080, 181897, 151129, 190739, 128648, 218662, 197388, 177063, 160083,
    123432, 176252, 142601, 179668, 188404, 91962, 214522, 156448, 175880, 222972, 37560, 218981,
    143983, 221280, 11853, 75185, 208843, 153480, 44582, 187006, 212710, 44710, 200790, 85401,
    211471, 94465, 140471, 138812, 50744, 135554, 222517, 140244, 154237, 121298, 23347, 65342,
    29266, 126757, 124069, 174781, 76092, 38466, 23697, 79901, 179288, 152824, 59401, 104500]
private theorem eq35 : m19 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, 1, -1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [45991, 33663, 5560, 31495, 32490, 21520, 31058, 90054, 18789, 60567, 145733, 13793, 13657,
    46516, 110460, 26090, 22660, 13886, 24369, 168430, 96540, 140124, 47616, 41541, 31799, 17729,
    25618, 18052, 1671, 81259, 103392, 20739, 95807, 52562, 171159, 50377, 52836, 91325, 92233,
    2399, 40504, 47796, 190538, 72844, 9096, 82269, 60748, 57115, 2670, 54410, 166147, 63741,
    142136, 210254, 186246, 58525, 160580, 154088, 223322, 75609, 157036, 108548]
private theorem eq36 : m35 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 3, -1) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [5489]
private theorem eq37 : m35 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 1, -3) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [33663, 31495, 158130, 21520, 32490, 180221, 17369, 50874, 22080, 90054, 22560, 49159, 19463,
    110460, 111218, 33753, 101214, 31255, 72015, 26090, 80671, 13886, 31058, 101293, 33789, 13793,
    13657, 29929, 18789, 50377, 96937, 50417, 55892, 168430, 14973, 36003, 34644, 72198, 54592,
    61086, 94656, 19896, 131255, 32937, 128418, 148657, 20739, 66469, 25550, 34438, 19714, 1040,
    17729, 22660, 46516, 40460, 95505, 90579, 47796, 120039, 47354, 82269, 35392, 27433, 114223,
    131749, 15285, 141163, 53555, 27205, 142136, 212426, 120185, 28168, 180556, 160580, 194196,
    179155, 143348, 59244, 38418, 52736, 38453]
private theorem eq38 : m35 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 3, -3) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [5489]
private theorem eq39 : m35 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-8, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [54002, 45991, 49187, 136480, 140028, 18769, 17229, 24161, 46117, 94624, 33393, 55411, 25445,
    17282, 154607, 54199, 382, 29818, 67579, 19511, 17362, 68508, 19547, 31534, 150025, 31327,
    134992, 124173, 68625, 168426, 6387, 39719, 153765, 68655, 173525, 171930, 76685, 5992, 34518,
    103762, 23544, 134407, 49348, 39065, 6679, 175563, 198848, 150254, 72341, 6204, 6371, 34379,
    6079, 130225, 150166, 60567, 65975, 61363, 61231, 1164, 826, 22127, 94645, 735, 34414, 61316,
    150224, 67799, 96858, 111515, 66077, 14958, 196802, 866, 1170, 52836, 39080, 76852, 141792,
    2361, 78842, 126958, 2415, 98634, 161734, 176826, 51662, 47389, 92233, 1623, 7525, 29946,
    124706, 92634, 39943, 105421, 35067, 51293, 26188, 155567, 104753, 92150, 62433, 72807, 34999,
    95300, 114021, 1679, 20516, 130260, 86053, 66265, 15689, 8341, 70951, 150733, 140395, 82198,
    80019, 124738, 110822, 85061, 41902, 164807, 40795, 141944, 3245, 20909, 166143, 155831,
    150647, 47624, 174084, 134522, 174906, 36287, 18338, 53059, 2973, 3287, 27358, 35288, 35353,
    40701, 114153, 63886, 159466, 150905, 15258, 72883, 82389, 140772, 120106, 118776, 9074,
    85945, 56769, 127019, 95757, 181738, 141866, 143763, 41777, 159037, 1948, 109338, 66496,
    98798, 92918, 163154, 32191, 8749, 188306, 59810, 41974, 15877, 69337, 102397, 98409, 55018,
    47612, 163091, 19027, 73570, 93002, 20403, 40886, 51244, 73046, 141966, 2237, 188937, 57270,
    161599, 183511, 166713, 22374, 60543, 153382, 150421, 115857, 128112, 91664, 22958, 192404,
    60748, 112234, 2580, 118883, 87654, 57115, 68955, 82287, 2670, 141267, 47564, 56513, 127447,
    66529, 195850, 57466, 9703, 207904, 69501, 97104, 217465, 116116, 82801, 204230, 217475,
    203026, 151046, 193077, 62653, 3403, 209757, 159790, 60239, 194369, 57706, 220148, 10099,
    192472, 106308, 148091, 204318, 220956, 161690, 189935, 187633, 178612, 180413, 21868, 128618,
    213671, 99441, 215653, 42967, 109508, 192480, 71296, 207206, 88296, 99575, 102721, 163453,
    171623, 106485, 217106, 171536, 217120, 151283, 57812, 24100, 16165, 184432, 216798, 156210,
    189070, 114357, 196524, 153434, 155019, 106823, 43360, 217513, 58008, 190056, 160010, 151544,
    202097, 220431, 36826, 160019, 181502, 126567, 180556, 77557, 10961, 85315, 220180, 190090,
    178890, 128884, 177643, 58169, 177654, 186906, 205805, 200876, 177694, 185335, 205300, 183614,
    183627, 163849, 117151, 86083, 158875, 11375, 112909, 74739, 207890, 177945, 126684, 85484,
    108020, 201772, 141434, 214114, 65139, 108085, 219166, 84462, 70290, 214394, 152530, 12686,
    84500, 213354, 175340, 157004, 190437, 199918, 140244, 139800, 213705, 217962, 164500, 70467,
    184664, 108394, 157193, 12974, 198493, 189649, 220200, 184634, 162684, 209458, 208664, 105106,
    45729, 220114, 25089, 209024, 70568, 193146, 181291, 108632, 214701, 65800, 219280, 192383,
    118019, 199649, 29617, 217970, 220232, 205525, 78818, 208480, 101164, 113715, 191865, 124152,
    153567]
private theorem eq40 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-2, -1, 1) (0, 1, 1) c40 =
  m40 := by decide +kernel
private noncomputable def c41 : List Nat := [5489]
private theorem eq41 : m40 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, -1, 3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat := [5489]
private theorem eq42 : m40 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, -3, 1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [5489]
private theorem eq43 : m40 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, -1, 1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [5489]
private theorem eq44 : m40 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (-4, -3, 3) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,1,3) (0,1,1) R10.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq17
    sp17
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,2,5) (-2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,2,5) (-2,-1,-1) (0,1,1) R10.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,7,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,5,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,7,-3) (0,1,1) R10.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,5,-1) (0,1,1) R10.union m20 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,3,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,3,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,1,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,3,-7) (0,1,1) R10.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,1,-5) (0,1,1) R10.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,1,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,7,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,5,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,7,-7) (0,1,1) R10.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,5,-5) (0,1,1) R10.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,3,-3) (0,1,1) R10.union m19 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,3,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,1,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,3,-3) (0,1,1) R10.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (5,2,5) (-8,1,-1) (0,1,1) R10.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,1,-1) (0,1,1) R10.union m19 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,2,5) (-2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done25
    done30 done35
private theorem done41 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,-1,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,-3,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,-1,1) (0,1,1) R10.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (5,2,5) (-4,-3,3) (0,1,1) R10.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 19 dirs17 dirs19 (5,2,5) (-2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done40

theorem complete : Certified 17 19 dirs17 dirs19 (5,2,5) (-1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo1.R10.NegX
