/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R04Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R04.NegX
/-- Packed bitset 0 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask0 : Nat := sunMask% [
  "138f0f9bfff1ff8f001f8f0ffffff65fff40138f00938f01f38f02bb8f41939fd1179fb6139f1213ffaf57",
  "cffc138ffffffffbbbag14/0fbff0ff3fffffffff2f78ffff3af22ffff00f38f00ff8f03f38f01fb9f35f3",
  "9f55f7dfdcfb9f82f38f8ff7cffff3ff20ff9ff9ff8fc4f7ff5ffffff6138f4f03cfffff8f52078f4303af",
  "5f0bff42038f52838f63f3cf4f3faf63939f53139fd7f39f52038fcfc7cffe838f7603ff4bab8fc6cfcf4f",
  "fffffcdfdfdfcfcffcffcfccdfcfcffffffecfffcecfcfcdffcfcdffcfccdfcfcdffdfdfffffffcfdfcecf",
  "cfcfcfcfffefefeeefffedcfcfcfcfcfcffffff233af2f13dff2ffdf0647ff42038f0a0bff0223cff6838f",
  "0ff7cf4ffffffb9b9ffff39f97139f12138f8ffffffe038f2ffffffb8b8fcf838f0g13/03cff4ffff0497f",
  "f2503cf060fff062bef26abef2ffffff4ffcfc55bdf5513df9f8bdf8603ef8f47cffc03cffc8fdf8d8bcfc",
  "g12/11f8f1f27fff1ff8f1ffffff3078f130fff190faf1f8f8f9ffffff11fff11579f51179f95079f1b07a",
  "f9f47cffd07ff3ffffff98f8fffa78f1ffffff01b9f2f5fdff4ff8f215f9ff0ff8f2ffffff11bdf388b8f2",
  "1fb8f289bafa31b9ff99b9fb50b9fafffffff4fcffc0b8fa08b9f2dcfcfe08bcf2ffffff6f7cffff7cff2f",
  "f8f02f78f0af78f02ffff02f7aff2f78f4ff78f03ff9f1bf79ff3f79f9ef79f42ff8f8ff7cffeff8f2ffff",
  "ffbff8fc2f78f0ffffffddfcfcf47dffdffcfc547cf45c7df4ffffff547dfc5c7cf65f7cf555fcf6777ff7",
  "557dfd557df5747cfcf47cfff77ff65f7df4dcfcfcfe7cf4ffffff613ff8f23fff2ffff8a07ff820ffff20",
  "bffc2f3ffc2a3ffa3f3ffa21bff8f13ffd313ff96f7ff8a8bff9f57fffe03ffbfffffffefffe28fff8g128",
  "/7af0f43efffffafcf07ef0f03ff8ffbff8f13bfff83af8ff3bfff1baf0f13bf5f13bf9f0fbf0f03af8fff",
  "ffff83af2ffffffffbafcf83af0fffffffd7cfffc3cfffff8fffc7cfff838fff8bfffff38fffa3affff39f",
  "ffbbafff9f9fff93ffffc39fff8fffffc7cfff87afff839fff8fafffa38ffffffff273ff3f83dff0ffdf00",
  "07df200fff4f0fff0003df04c7df41f3df001bdf8f1fffd153df948bdf0203ff8f4fdffe23ff2203df198b",
  "dfc083df0ffffff89fcf8f8bcffeffefec8fcf888fcf9fefffe88b9f8f8b8f8dfbcf899b9fbbbbbffbfb9f",
  "9c8b9f8a8b8f8fcfcfffabaff88b9f8babaff89f9f8ffffff45fdf4f2fdff8ffdfca2fff6ffffff20fff41",
  "1fdf56efdf45ffdf511fdf415fdf51ffdffffffff20fdfffcfdffc0fdf688fdf59ffdfc08fdf4ffffff61b",
  "8f0ffffffaff8f023f8f021b8f021bff061b8f029b8f03fbff021baf0f5b9f531f9f971b9f1fffffffdfcf",
  "fe1baf221f9f1b9b8fc29faf8ffffff0d38f4f83cff0ff8f70878f40838f428bfff9939f5c83cf41f3ff40",
  "fb8f41939f5ffffff4839f42838fffc7cffdd79f7fffffff9b8fc0a39f4ffffff05faf2fc3cff0ff8f0047",
  "8f08438f024bff4063ff00c38f01f3ff005b8f01539f51539f9ffffff353bf9f4fcffffffff84f9f09cb8f",
  "f4c38f0ffffffa9f9f8f23fff2ff9f0657df4203df064fff4223ff22839f0bfb9fc21b9f1ffffff757dfd7",
  "13ff1647dfff67ffff03ff22f39f0b8b9fc2839f0ffffff9139f9ff3dffaffbfb8079ff8039f8b0bff8807",
  "9f8fe7dfc9f3ff981f9f8b33bff917ff9cf79fcaf39f8f47dffe0f9fa8139f899f9fd8839fdffffff89b9f",
  "ff9bdff8ff8f9affefaffffffe8bff8a8b8f9ddfdfddff8feg12/9ff9f9f8b9f9a8b8f9fcfcffc8b9fa8cb",
  "9f898b8ff88b8f8ffffffc138f0ff7cg14/4138f063bff2fffffff938f4df38f041b8f0733bf75139fd677",
  "ffff13ff8f57cffc57ff66139ffd9b8fc4978f0ffffff99f9f9f17fff1ff9f51179f11139ff3fbff11139f",
  "91b39f11f39f111b9f1313bf5113ff9ffffff7179f9f57fffd179fb99bdfb99bdfd1939f1ffffff45fcfcf",
  "abfff0ff8f4f0f8f022faf63fbff008b8f888bcff9fbff823bbf233bbf711b9f9fffffff4fcfcf4fcfffcb",
  "8fa00b9f098f8fc08b8f0g14/3eff1ffaf09ffaff1f3fffffffff1f3af0df7ef41f3af81fbaf0ff3bf73f3",
  "bfb5f7ff4ff7efcff7effdf3affdf3bf09fbafc1f3af1ffffff457cf5f67fff4ffcf4447dff467cf474fff",
  "4447ef46e7ef65f7cf4cdfcfc757dfd55fdfd467df575fdfff67effd57df744fdf6dcfcfc4c7cfcffffff1",
  "f38f0ff3cff4ff8f02f7ef2ff7ef4afbfff0f3ff04f38f01f38f04ffcf4ffffff1fbff96f3ff22f38f8ff7",
  "cffcf38f20f39f09ff8fc1f3df1g126/"]

/-- Packed bitset 1 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask1 : Nat := sunMask% [
  "138f0f9bfff0ff8f001f8f0ffffff65fff40138f00938f01f38f001b8f01139f51139f94139f1213ff8f57",
  "cffc138ffffffffbbbag14/0f3ff0ff3fffffffff0f78ffff38f02ffff00f38f00ff8f01f38f01fb9f11f3",
  "9f55f7dfdcfb9f82f38f8ff7cffff3ff20ff9ff9ff8fc4f7ff5ffffff2138f4f03cfffff8f42078f42038f",
  "5f0bff42038f52838f43f38f4f3faf63139f53139fd7f39f52038fcf47cffe038f7203ff4b8b8fc6cfcf4f",
  "fffffcdfcfcfcfcffcffcfcccfcfcffffffecfffcccfcfccffcfcdffcfccdfcfcdffdfdfffffffcfdfcecf",
  "cfcfcfcffeefefeeefffedcfcfcfcfcfcffffff233af2f13dff2ff8f0647ff42038f020bff02038ff2838f",
  "07f7cf4ffffffb9b9fdff39f97139f12038f8ffffffe038f2ffffffb8b8fcf838f0g13/03cff4ffff0407f",
  "f0403cf060fff0623ef26a3ef2ffffff4ffcf4513df5513df9f8bdf8603cf8f47cffc03cffc8fdf8d8bcfc",
  "g12/11f8f1f27fff1ff8f1ffffff1078f130fff11078f1f8f8f1ffffff11fff11179f51179f95079f13078",
  "f9f47cffd07ff3ffffff98f8fff878f1ffffff01b8f2f5fdff0ff8f211f9ff0fb8f2ffffff11b9f308b8f2",
  "1fb8f289b8fa11b9f799b9fb40b9f2fffffff4fcffc0b8f200b9f2dcfcfe08b8f2ffffff6f7cffff7cff2f",
  "f8f02f78f02f78f02ffff02f78ff2f78f0ff78f03ff9f13f79ff3f79f96f79f02ff8f8ff7cffef78f2ffff",
  "ffbff8fc2f78f0ffffffddfcfcf47cffdffcfc547cf4547cf4ffffff547cf45c7cf45f7cf555fcf4777ff7",
  "557dfd557df5747cfcf47cfff67ef65f7df4dcfcfcfc7cf4ffffff213ff8f23fff2ffff8207ff820ffff20",
  "bff82f3ff82a3ffa3f3ffa21bff8f13ffd313ff96f3ff8a8bff9f47fffe03ffbfffffffefffe28fff8g128",
  "/3af0f03efffffaf8f07af0f03ff0ffbff8f13bfff83af0ff3afff1baf0f13bf5f13bf9f0fbf0f03af8fff",
  "ffff03af2ffffffffbafcf83af0fffffffd7cfff83cfffff8fffc7cfff838fff8bfffff38fffa3affff38f",
  "ffbbafff9f9fff93ffff839fff8fffffc7cfff838fff839fff8f8fff838ffffffff233ff2f03dff0ffdf00",
  "07df000fff0f0bff0003df04c7df41f3df001bdf0f1fdf5113df9403df0203df8f47dffe23ff2003df198b",
  "dfc083df0ffffff89b8f8f8bcffeffefe88f8f888f8f9fefffe88b8f8f8b8f89fb8f899b9f9bbbbff9fb9f",
  "9c8b9f8a8b8f8fcfcffeabaff88b9f8babaff88f8f8ffffff45fdf4f0fdff8ffdfc22fff6ffffff20fff41",
  "1fdf54cfdf41ffdf501fdf411fdf51ffdfdffffff20fdfdf4fdffc0fdf600fdf59ffdfc08fdf4ffffff21b",
  "8f0ffffff2ff8f021f8f021b8f021bff021b8f029b8f03fbff021b8f0f1b9f531f9f961b9f1fffffff5fcf",
  "fe1b8f221b9f1b9b8fc29f8f0ffffff0938f4f83cff0ff8f40878f40838f428bfff1939f50838f41f3ff40",
  "fb8f41939f5ffffff4839f42838fffc7cffd939f7fffffff8b8fc0838f4ffffff05f8f0f43cff0ff8f0047",
  "8f00438f024bff0043ff00c38f01f3ff005b8f01539f51539f9ffffff3539f9f4fcffffffff04f9f09cb8f",
  "f0c38f0ffffffa9f9f8f03dff2ff9f0647df42039f064fff4223ff22839f0bfb9f821b9f1ffffff757dfd7",
  "13ff1647dfff67ffff03ff22f39f0b8b9fc2839f0ffffff9139f9ff3dffaffbfb8079ff8039f8a0bff8803",
  "9f8fc7dfc9f3ff981f9f8b33bff913ff9cf39f8af39f8f47dffc0f9fa8039f898f9fd8839f9ffffff89b8f",
  "ff9bdff8ff8f9affafaffffffa8bff888b8f9ddfdfd9ff8f8g12/9fb9f9f8b9f9a8b8f9fcfcffc8b8fa88b",
  "9f898b8ff88b8f8ffffff4138f0ff3cg14/4138f063bff2fffffff938f05f38f041b8f0733bf75139f9677",
  "ffff13ff8f57cffc57ff64139ffd9b8fc4938f0ffffff99b9f9f13fff1ff9f11179f11139ff3fbff11139f",
  "11939f11f39f111b9f11139f5113ff9ffffff3139f9f57dffd139f399b9f999b9fd1939f1ffffff45fcf4f",
  "abfff0ff8f0f0f8f022faf22fbff000b8f008b8ff9fbff823baf233bbf711b9f9fffffff4fcfcf4fcfff8b",
  "8fa00b9f098b8fc08b8f0g14/3eff1ffaf09ffaff1f3fffffffff1f3af05f7ef41f3af01fbaf0ff3bf53f3",
  "bfb5f7ff4ff7efcff7effdf3aff1f3bf09fbafc1f3af1ffffff457cf4f67fff4ffcf4447cff447cf464fff",
  "4447cf46e7ef65f7cf4cdfcfc557df555fdfd447df575fdfff67effd57df744fdf4dcfcfc4c7cf4ffffff0",
  "f38f0ff3cff0ff8f02f7af2ff7cf4afbfff0f3ff00f38f01f38f04ffcf4ffffff1f3ff96f3ff22f38f8ff7",
  "cffcf38f20f39f09fb8fc1f39f1g126/"]

/-- Packed bitset 2 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask2 : Nat := sunMask% [
  "g138/3ff8fffffaf23ffffaffffff9ffffffff9ff1ff9f35ffdg14/3ff9fafffefffffff63fffff9ff8feg",
  "13/5g17/2fffff0fffff0g35/dg11/8fffffcg11/3g11/cg10/ddfdfdg12/cffdfffffffffcfffcffffffd",
  "ffcfffffdffddfdfddffdfffffffffcfdfcecfdfcfcfefffffefeffffffdcfefefdfffdfffffffbfafag11",
  "/eedfffcfbf8fbedfffcffffffeff8fffffdffffffffbffffffffbf9g11/8fffffffff9fffffffffdf8fcf",
  "9g22/6ffff64ffff650fcfe68fffeffffff6ffeffffffff4ffcfedffdffd1fffff8fdfe73fffff4fcffcff",
  "eg11/efeg12/31f9f9ffffff3ffff3ffffff70f8f132fffbfffffffff8ffffffff11fff11ff9ff91f9f9f0",
  "f9f1fffffff4fcffdffff7ffffffdcfcfffefff1ffffff11g16/b7ffff5g17/bg11/d9ffff3fffffd9g28/",
  "bbffffddffff19g10/6ffcg11/ef23ff9ffeff8f0affff8ffffff2ffaffffffff3ff9f1bff9ffbffbf9fff",
  "9f53ffbfbfffdfffff8f6ffffffbffafcfffff0g21/efeffffffdffdfeg12/5ffcfffffdfff5fdf67g12/5",
  "fff777fffef5fcfffffff77ffffffffefefffff6fffffff9g10/3ffffaf8fff868ffff28fffcffffff3g23",
  "/bbfffb6ffff8effffdffffffeg12/efffe28g133/ag11/efffcfefffag19/bfffffbg15/9fffffefbfff9",
  "g13/eg11/afff8g11/dfcg15/cfcfff8f8fff8g19/9fffbfafffff9fffffffffcf9fff9fffffcfcfffffaf",
  "ffffffffcfafffag10/27g10/afffff20ffff60g16/6ffdfffffdff21fdffffffffb5fdfff8g11/cfdffef",
  "fffff3fffff8fdff2ag22/effefec8fcfdc8fcf9fefffefffffffffafffffdff99fffbbffbffbffdf9f8fd",
  "ffa8f9f8fcfcg15/afafff9fffag126/6ffcf6ffffffbfffffa3f8fb71f9f361fffeffffff6ffcg17/9fff",
  "1f9fbf9f9fbfffffffffcffeffbfe33fbfffffcfe29g10/cdfdfcffffffefffffeffffeffffffaag10/cff",
  "dffffffff9ff9fddff9ffffffffc8fdfea8f9fffcfdfffff9fffffffff9f9fcaafffeffffff1ffbf7fffff",
  "f6ffef6fffefecffcf2g12/1ff9ffffffff8ff8fa1ff9ffbff9fbffffff3ffbfbfffcffffffffbffbffdff",
  "cff4g11/e9f9f8ffffff2ffffaffffff64fdf874fffdffffff2ffffffff9g20/7ffff9e4fdfffeffffffff",
  "feffffffbffdfc2ffff8fffffffdg16/c8ffffc8fffff8g22/d9g16/cfffffeffffffeffffeffffffbffff",
  "d9ffffccg11/dfdffffffffeffeffaffefaffffffeffffcfffffffffdg20/bffdf9fdfdf9adfffffdfcfff",
  "ffffebfffffbffeffaffffaffffffcffdfag23/86g14/9ffffffff4ff9f87ffbffdffbfd6g10/8ffffffef",
  "ffff7ffbffdffdfc4ffff8g18/3ffff7fffdfd7ff9ff3ffff9fffffffff9ffffffff1ff9f1fffbff9ffffb",
  "ffffff7ffdfdffffffdff9g14/1g12/7g15/7fbfffbg11/bg31/7fffbg25/3g46/dg17/dg29/5g17/dg17/",
  "5g11/55fdf5ffffff6ffeffe5fdffffffff7cfffcffffff7ffffffffdffcdfcfcfffdffd5fdfd6ffff775f",
  "dfff6fefffffdf777ffffddfcfcfdfffdffffff1ff9f3ffffff6ffef22ffef2fffeg14/4ff8g11/cf6ffff",
  "ff9ffffbffffffbff9fffffefffffff67ffbffdff8fe1ffff3g126/"]

/-- Packed bitset 3 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask3 : Nat := sunMask% [
  "g138/7ffefffffef7g24/3ffff37g17/3ffffbfffeffffffff3fffffbffeg33/efffffefffffeg47/affff",
  "feg11/bg145/afbg24/eg11/effeg14/bffffffffbfbg11/bg21/ag26/6fffff6ffff7fefeff7g11/effef",
  "fffffff6g23/7bfffffefeg37/bg25/7g13/bfffffffff3fffffffbfff3fffbg41/7ffffffbbg17/7ffff7",
  "g17/bg12/bffff3ffffffbg28/bbg22/effeg13/b3ffffffffef7g12/affaffffffff3ffbf3bg17/3ffbg1",
  "1/effffffffbffafffffff7g61/7g22/7ffffffffeg17/eg26/7ffffbfefffb6effff6eg10/bg29/7fffff",
  "eg24/effff3g134/bg41/bg21/bg37/bg39/eg37/bg21/eg17/efbg153/efefffefefffeg13/afffffffff",
  "bfffbfffbfffffffbfffffffafbfbfefeg170/b7g11/7g31/bg32/33fbg20/eg17/eg11/eg11/eg11/bffb",
  "fffffbg14/aafbfffeg19/bg14/bffbg20/eg29/affbfbbffbffbffbffffffffbffbfbg36/ebfbfbg18/77",
  "fffff6g10/ag29/7fffffeefffffeg16/bfffff3g29/eefffffefffffeg23/bg22/effffffeffffeffffff",
  "bfffffbg34/ag59/bg23/bg62/bg11/bfffffbfffffbg13/bffffffeffffffffbg32/7g11/7fffff7g23/3",
  "ffff7ffffffbffffbg36/3g34/bg43/7fffbg25/7g130/7g23/6g17/7g23/effeg29/effffffff7fffffff",
  "feg14/bffbfbffffff7ffffb3ffff3g21/bg13/7ffffffbffffbffffffbffbg17/bfffffbg134/"]

/-- Packed bitset 4 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask4 : Nat := sunMask% [
  "g141/8fffffefeg24/5ffdf7g21/bfbg11/e3fffff9ff8g33/2fffffcfffff4g35/dg11/8g17/3g11/cg10",
  "/dffffdg67/efffefefffeg19/efefffdfffdg11/ag11/efdfffefffffffdfffcfffffffffdg25/9g11/af",
  "ffffffffdfffffffffdfeg26/7g10/7fdfdfffdg22/5g12/dg22/dg54/dfcfff7g13/9fffffffffdg11/5f",
  "dg33/dfcg14/3g18/7g22/bg24/bg40/7g28/efffffffffcfcg15/bg11/df5fffffffffbf9fffbf7fffbfb",
  "fffffffffcfefffffffffafffffff4g23/efffffffffdfeg25/dfdg19/7fffffeg21/efffffff6g18/7fff",
  "fefcfffafcffff7cfffeg35/b7ffffag30/7eg175/bg21/bfffffffbg33/dg29/cfffffcg47/efbfff9g23",
  "/cfbfffag147/efcfcfffefcfdfefffefffffffffbffffffffddg13/df9g31/afafff9fffeg126/7ffff7g",
  "13/7fdfffffffff7g13/dg21/5fdg26/77fffffffdg134/3ffff7ffffff7g14/dg29/dg11/dg11/bfbg21/",
  "dg19/9ffffff7g12/dfffd74fffdffffffbg29/7ffffbfcfdg20/bffdff3g30/cfffffcfffffcg22/ddg47",
  "/dfffffeg31/efag47/dfffffbfdg15/ebfffffbffefffffffeffffffdg28/cg15/bg23/bg13/8g15/bffd",
  "g377/7ffff5ffffff7ffffff5fdffffffff7cfffcg18/ddfcfcfffffff5fdfd7ffff7g15/dff7fffffdffc",
  "fffdfffdg11/7g39/9g11/df7g21/9g17/bg13/7g126/"]

/-- Packed bitset 5 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask5 : Nat := sunMask% [
  "g141/efffffeff3ffffbg18/7ffff7g23/bg12/3fffffbffeg33/6fffffefffff2g47/ag17/7g53/eg13/e",
  "g27/efffffeg23/efeg17/bfbg39/eg23/bfbg11/bfffffffffbg11/ag37/7ffffff7bg22/7g12/7g53/3f",
  "bfbg19/efefff2fffbfffffffffag21/7fbfbg23/7fffffffefffffffff7ffffff33g17/7g22/bg24/bg52",
  "/7g16/bfffffffffeg14/3ffaffffffff7ffff7fffffffffbfbfffffffffbg11/af7ffffffbffafffffff7",
  "g48/7ffeg49/7fffffffffefffffff7g18/3ffffbfefffbffffff3eg39/b7g30/effff3g134/bg41/bffff",
  "fbg53/bg33/efffffeg25/bg21/eg19/bfffffffffefbg153/efefffefefffeg13/ag25/bfeg166/7ffff7",
  "g13/7g11/7g10/7g53/77g52/bg42/efffffafbg11/bg26/3ffbf7ffffff7g56/bfbfffffffffbfbg39/bf",
  "bffffff3ffffbg12/76g10/3g29/7ffffffeg22/bfffff3g30/efffffefffffag109/efbg72/bfffffbffe",
  "ffbg41/7g14/bffffffff7g14/bff7g10/bg12/7ffbg32/3g17/bffffbg18/7ffff7g11/bg36/3g251/7ff",
  "ff7ffffff7g17/7g11/7g14/eg37/77ffffffffeg14/3ffbf7ffffff7g29/7ffag11/ef7g35/7fffffffff",
  "effbg131/"]

/-- Packed bitset 6 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask6 : Nat := sunMask% [
  "g141/cfffffffag27/df3g21/dfbg21/cg33/2fffff9fffff4g35/dg11/9g17/3g11/dg135/bg11/efdfff",
  "efffffbeffffeffffffeff9g25/dg11/8fffffffffdfffffffffdfbfff9g22/6ffffefffff6ddfcfffdg10",
  "/eg11/4ffcffffffffddfffffdfdg14/dg29/3ffff9ffffff7g17/77g13/dffffffffd9g10/d5fdfdf5fdf",
  "3g12/dg11/ddfdfffffff5ffffff7g18/7g22/bg12/bg52/bbg10/6g16/efffdffeff8f8g12/affbffffff",
  "ff3ff9f3g11/dfff9f53ffbg11/efeffffffbffafffffff5g143/efcfffaedffffecfffeg41/9effffdg19",
  "/efffffdg149/efffffbg19/bg29/bg29/ag39/9f8fffcg41/dfdg17/efffffffffcfafffbg10/eg11/eff",
  "ffff8g22/effdffffffffebg11/dfdg20/effffffbfffff8fdfffbg22/effffefcfeffc9fef9fefffeffff",
  "fffffbffffffff99fffbg11/dffffffb9fbf8g19/efafff9g130/7ffff7g13/3fdfffffffff5g35/5fdg26",
  "/bbfbfffffdg134/bg26/dfbg15/dffffffffbff9fbfffffffffdffffffffbffbfbg12/bffbg25/8ffffff",
  "effffefffffffffdf8g12/bg34/9fffdg13/effffffbffdffbffffdg25/cffffe9fffffdg22/d9g22/eg18",
  "/bfffff9fffffdg33/eg49/dfffdbdg15/effffffbg22/ag23/8g15/9ffffffffdff9f9g23/8ffffffeg22",
  "/dg336/dg17/7g11/7g11/6ffffffffdffffffff7ffffeg18/cffcfcffffffdffdfdg21/dff7fffffdffcg",
  "19/3ffffff7g32/9g11/dffffffffdg11/bff9g14/7ffbffffffff7ffff7g126/"]

/-- Packed bitset 7 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask7 : Nat := sunMask% [
  "g21/effffffffeg17/dffcffeg17/ef7dffff7fffffffffeffeg28/bfffff7g11/7bffffbbg26/dffdg14/",
  "dfb9ffffbbg14/bffbffbg18/33ffffdfcfffffffff17afff9bffff3bffffffcg11/cg15/139fffffffff9",
  "78ffffffffedbcffe3bfffbfbffffffeg15/cfeg27/efeffffffffdffdg21/cfdfffefefffffffffeg11/e",
  "fffffefeffffffffbfffffff7g11/7fffffbfffafbffffffcg11/cg16/3dg10/3fffffffffefbcg10/bfff",
  "fffeg27/d7g10/5g22/dg12/dfffffdfdfffd7fffffffffddfdfffffffffdg17/3g23/9fafff9fffffdg17",
  "/dg11/57dfff57dg15/9g11/dfffffbfbffffffffb3bffff5g11/5ffffeg12/dg16/edg11/9bffffdbg15/",
  "edbg10/dffffabg37/bg23/8fffffdg11/bfffff9fffffbg11/cg17/eg27/d7eg15/dfdg15/dfdg15/d7g2",
  "7/dg18/33ffff67g10/07g10/1g18/bg16/33fffff7ffffcg12/bg166/afeg29/bg15/bbbfffefbg16/beg",
  "10/bg17/7fffff7g10/cfffff9bg12/dg11/9g16/3ffffc7dfff9g17/ebbfffcfffffbg17/eg11/ag34/eg",
  "18/ebffffabfffffffffeafffffabffffabg135/d7g17/6g11/cfffffdfdffffffffdffdfff7g13/dfffff",
  "ffffeg17/eg23/7g17/7g11/7g23/5g11/5fdg21/dfffff7g29/c7dg15/9bbg11/dffffffff9g31/3bffff",
  "ffffddfdg14/eafbffffffffbfffffff7g17/bfffbfbg15/bfbffffffdg11/dg10/3bg14/bffbg11/bg33/",
  "dbffff4fffffeg12/bbg22/3ffffc7dfffffffffcbg10/cbg15/9fbg16/cffffedbffffdbffffcg10/dfbf",
  "ffddfdg22/bfffffffffefffffefbffffdffffeeg11/bg19/effffffffefbffffcfcffffffffdffbg21/df",
  "9fff9b9fffffffff9fdffaffbffbfbffffeg10/dfbfffff7g17/bfffe3bg15/dffdg16/bbffef7ffff93ff",
  "fffffffcfffffebfbffd9bg303/dg23/dg17/dg29/d7g17/7g11/4fffffffeg11/cffcdfdg14/c6fdg17/d",
  "ffe6g11/eg12/3ffffffcg10/7eg28/bg17/bg11/7cg10/beg146/"]

/-- Packed bitset 8 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask8 : Nat := sunMask% [
  "g141/bg32/dffdg38/bfffffbg24/dg11/1fffffdfffff7g35/dg11/9g17/3g29/dg65/efffffeg31/efff",
  "fffffbg68/dg23/cg17/eg27/dg11/dg22/dg12/dg22/dffdg27/3g23/dfefffdg23/dg11/5fdfff7g29/d",
  "g16/bg176/dg11/bfffffbfffffbg11/cg17/eg27/dfeg33/dfdg81/dg11/dg275/bfbfffefbg17/eg45/d",
  "fffffdg47/eg29/cg287/dg37/dg69/7g11/7g23/7g11/5fdg27/7g142/bg56/dg11/dg11/bg29/bg33/dg",
  "53/cg40/bg18/dfffffdfffffdg22/ddg47/dg37/eg57/dfdg11/dffbfffffbg86/bfffffffff9g17/bfbf",
  "fd9g377/7g17/7g11/4g22/ddfdg15/6g19/dfff7g43/eg59/dg11/eg146/"]

/-- Packed bitset 9 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask9 : Nat := sunMask% [
  "g21/eg32/eg17/ef7g47/bg18/bffffbg47/bbffffbbg14/bffbffbg19/7g16/bffffffbg41/7g10/bg17/",
  "bbfffffbg143/7g11/7g47/7g11/3g23/bffffffeg153/bfag116/eg29/eg53/ag38/bg47/bfffffbg29/e",
  "g82/7g47/3fffff7g10/b7g47/7g244/efbg28/bg23/7g16/bbg41/7ffffe7g22/efffffeg35/bg53/ebff",
  "ffeg17/abffffabg232/eg288/bg54/bg14/bffbg11/bg152/eg71/eg11/eg32/eg53/bfffbbbg14/affbf",
  "fbfbg17/bg23/bg45/effffffbbg15/ebfbffffbg429/eg17/eeg22/eeg24/3g17/7g59/7g159/"]

/-- Packed bitset 10 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask10 : Nat := sunMask% [
  "5ffffefffffffffdfcfffdffffffff6ffffdg18/6ffcfcfffffffffdff7ffdfdg12/effeg26/9ffffbg15/",
  "9fffffffbg24/5ffdf7g12/dff9fffff9fbg11/bbffbff9ff9g19/ef5fffffffffdf1fffef9fffdf4fffeg",
  "23/efffffffdfffdfffffff8g17/3g147/2f7ffff7ffdfcf7fff6bffffbe6fff4g33/dfdfffffffff9f8ff",
  "ffffeffcfaffffffbbfbfdg24/5ffffdfdfff6fffffdfcfff4g18/cffeffffffff5dfdg13/dffffffcffcg",
  "26/3g11/5ffdffffffffb9faff75g22/99g10/55fdff51fdfffdg10/dg11/ddfcg14/2g18/7ffffag29/eb",
  "g17/bg29/effffag20/cfffffdfcfffffffffbf8g27/9f9g15/9fdfffbfbfffffffffefafffffffffafdff",
  "fffcffffffdffffdffffffdffdfffdfdg33/5fdg15/5fff5g18/7ffffffffdfdfffffdffffffeg16/cf9ff",
  "faa9ffffedfffcg31/dfffdfffff9fffff9g11/bg12/eg140/efffffffdfffffafbfffeg43/bfbf9g15/ef",
  "bfffffffffefdfffffcg13/dfcfffffdfffdfcfff9fafffcg23/bfag15/df9g17/efffffffffcfag21/dff",
  "ffdffdfcf9fdfafffffffcfffcg18/c9fff8ffffffddfdfdf9fdfff8fff8ffffffeffffefbffffd8fdfdef",
  "fffeffffffcffffcg11/efdfefeabfef9fefffeg18/99fbfbg11/dfffffff8fbf8g12/bbfbffbafaffffff",
  "fcg11/cfffffffffdfcf3fff6fffffffcfffeg19/3fff6g35/eg17/cffffff7ffff7fffffffffdfff3fdff",
  "ffffff75fff7g18/33fbf3fffffff5fdg25/b33fbffbbf9g134/3ffff3ffffff7ffffdffffffbffbf97g26",
  "/9f9ffffff7ffdfdfffffffffbf9g12/bffbg13/dffffffeffff8fffffffffdfcffffffbdfffffefffdg18",
  "/bbfbfbfffffffdfdfdfffff9fcfdg13/abfffffb8fdfdaffffcffffffbffffbg18/affff8fdfffdg18/89",
  "g16/dffffdfffffag11/afbfffff9fffdaffffdg29/ag42/dffffdfdfff9f9g15/abfffffbfffffeg11/cf",
  "fffafffdg19/8effffeg18/d9f9f9g19/9fff8ffffffcffffffbfbg145/eg13/7fff2g11/6g23/afffffff",
  "7g11/efffeg11/ag78/7g11/7g23/dg29/6ffffff7ffff5ffffff5fdffffffff74g22/cdfcffffffff55fd",
  "ff57fdg17/dff77ffffdffcffeg23/5ffdg41/df7ffffff5g14/9fbfffffffffdfb3ffbg140/"]

/-- Packed bitset 11 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask11 : Nat := sunMask% [
  "5g20/dffffffff6g23/6ffdg11/dfffffdg14/eg34/bg15/dfffffffbg27/dg17/dfffffdfbg21/dg39/9f",
  "ffff4g35/dg177/bg17/effffffeefffeg35/dfffffffff9f8ffffffeffcfefffffffffbfdg35/7fffffff",
  "dfff7g30/5dfdg20/dg29/3g29/77g22/d9g10/55fdff55fdg14/dg11/ddfdg14/6g23/bg29/ebg17/bg29",
  "/effffbg38/bf8g27/9fbg15/9fdg15/efefffffffffafdfffffdg61/dfdg15/5fff7g18/7ffffffffdg27",
  "7/afbfffeg45/bf9g29/dfffffdg31/9fafffcg23/bfag15/dfdg27/cfag35/dfafffffffcfffeg18/cbff",
  "f8ffffffddfdfdg11/8ffffffeffffefbfffff8fdfdg273/dfffffffff5fff7g18/33fbf3fffffff5fdg26",
  "/bbfbffbbf9g134/bffff3g18/bffffbg27/9g11/dg11/bf9g12/bffbg140/bffffbg18/affff8fdg22/99",
  "g27/ag11/efbfffff9fffdfffffdg29/eg47/dfdfffdg18/bfffffbg17/effffag23/8effffeg18/dff9f9",
  "g23/8ffffffcffffffffbg163/3g11/6g23/afffffff7g27/eg90/7g23/dg206/dffffffff5g14/9g11/df",
  "f7ffbg140/"]

/-- Packed bitset 12 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask12 : Nat := sunMask% [
  "g30/eg23/eg35/eg29/bg20/bfffffffbg45/bfffffbg13/bbfffffbg42/bfffff7g65/3g147/7f7g22/e7",
  "fff7g54/effefbfffffffbg51/7g84/bg53/bbg11/7fffff7g46/eg53/eg48/effffag38/bfbg27/bfbg15",
  "/bg17/efbg101/7g357/bfbg15/efbg33/eg15/bg29/bfbg17/bg27/eg70/ebfffbg30/effffffbfffffag",
  "261/7g25/7fff7g19/7fff7fffffff7g29/7g142/bffff7g21/bfbg27/bg23/bg14/bg143/bg23/eg29/bg",
  "40/bg12/eg107/bfffffbg17/eg28/beg244/7g23/bg35/bg175/7g22/effeg15/7g23/7g81/7g21/bg158",
  "/"]

/-- Packed bitset 13 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask13 : Nat := sunMask% [
  "g120/9ffffbg15/9fffffffbg24/dffdf7g21/bg14/bfffff9ff9g33/1fffff9fffdf4fffeg23/efffffff",
  "dg11/8g17/3g147/ag23/beffffcg33/dfdg11/cffffffeffcfafffffffbfffdg35/7fffffdfdfff5g18/d",
  "g12/dg15/dffffffdffdg51/9fafff5g23/9g11/5fdfff5fdg27/dfdg14/2g18/7ffffeg29/ebg47/effff",
  "ag38/bf9g27/9f9g15/9fdfffbg11/efag11/dfffffcg61/dfdg15/dfff7g305/bg51/bf9g15/efbg11/df",
  "ffffdg31/9fffffcg23/bfbg15/df9g27/cfbg33/bfffbg30/ebfffag19/afffeffffffeffffffbfffffaf",
  "fffeffffeg131/cg13/bfff7fffffffcfffeg19/bfff6g35/eg17/cffffff7ffff7g13/7fdfffffffff7ff",
  "f7g19/7fff7fffffff5fdg26/77fffffffdg134/3ffff3g23/b7g26/9g11/dg11/bg14/bffbg140/bffffb",
  "g18/effffffdfffdg18/9dg27/eg11/afffffffdfffdeffffdg77/dfdfffdfdg15/ebfffffbg17/cg28/8e",
  "g48/9fffcffffffeffffffbfbg350/dg29/7g18/7g10/7cg22/effeg14/5ffdg17/dff77g79/df7g21/9g1",
  "7/bg140/"]

/-- Packed bitset 14 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask14 : Nat := sunMask% [
  "7g29/6g23/6g17/7g17/eg29/bffffbg15/bfffffffbg45/bfffffbfbg12/bfffffbffbg21/7g17/bfffff",
  "7g213/3g24/effff7g47/bffffffeffeffffffffbg137/bg54/bg11/7ffff77g46/6g23/bg29/eg53/bg20",
  "/eg17/bfbg27/bfbg15/bg17/efbg97/7fff7g18/7g288/bg49/bfbg51/eg15/bfag27/bfbg17/bg27/efb",
  "g68/ebfffbg23/bffffffeffffffbfffffag287/7g22/33fbfbfffffff7g27/bffffffbbfbg134/bffff3g",
  "21/bfbg27/bg23/bfbg12/bffbg140/bffffbg18/affffbg24/abg27/bg11/bfbg10/bg107/bfffffbg46/",
  "bg53/bg15/bg175/7g23/bfffffff7g27/bg345/bg14/7ffbg140/"]

/-- Packed bitset 15 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask15 : Nat := sunMask% [
  "g120/2b32f2ffffff2f3aff2e72f26a33f22ab2fa7ef6f6ffffff7e77ff3bb3ffee7eff2f32f2fffffffaf",
  "bfa2af2f2ffffff2a3ef23bfaff7f77f7effefefb3ff2fffffffb33fffe73f2fafbfafabffafffff6fb33f",
  "2fa33fffaf3fffa33fffa73fffe77f6fabbfafab3f2ff33f2febbf2fffbffff33fffffffe2372f3fffffff",
  "7f6f7f776f37ff7f332f2fb76fef73372f73272ff22f2ffe276ff2372f36e77f7fafbfbf6f2f33ff2f322f",
  "2f332feffbffbffffffffafbafaffffffefbafaaffafaffffffeffefefffefebfbafafffaffafbaffafbaf",
  "fafbafafffffeffbffabfbbfbbfbbfbfffffebffaffffffffeffefe3ff3f3ffffff2332f22f72f2f233ff6",
  "2baff7ff6f623f2f2ff32ff66f6ffe6f6ff263ff26e77f6febbfa26baf3ffffff22bff23ffaff3f33f3eff",
  "efe3373fbg12/aefafa6273f222f2fafefeff3372f2bafaff22f2ffa272ff227af2eefffefbfbfa22f2f22",
  "ffff2fff6f632ffffbf77f3effefe3333ffffffff333bff77f3ff7333fffffffff7f7ff3337ff7333ff33b",
  "bfff333fff733g14/bbf3ff3f33ffb333ff33fbff7f77ffffffff67f6f6ffffff3b73f3377bfb6273f222f",
  "2fa76f6fe23f2f2ffffff22f2ffa37fff2272f2fffffffafbff22f2f2ff72f26ff2f232faff3f7bf3effef",
  "eg12/2332f22772f26f33faffffff77f7f76776f63236ff32b2ffa233ff33f3f3fffffffafbfa22b3f22f3",
  "2f22232f272faff3ff3f3fffffff372f6fffffff37af2fefafaf2f3f2f2f3faf6f6f6f372f2f272fff2f2f",
  "ffffffff272f2ff7ff6fafbfafff2f2ff72f2fff2f2f2faffff7bf3fffefe677efeffffff6776f67776f66",
  "677ff66fefefefefe6777f6f77fff66f6ffe67fff6676f66f77f6feffffeefefeeffefe7676f676feff7f7",
  "7f7effefe2332f2fffffffbbafaa672f2e233f222b2ff76f6f6bbbafa3232ff33f3ffa232ff223ff26ff7f",
  "6fbbffbb3bafa2f32f366fff632faffbf33f3ffffff67f7ffffffffa3b7ffe6f7ff62bfff23b3ff7ff7fff",
  "bbbff36b3ff22b3fff2b3ff62b3ff6ef7fffabbff66f7ffffb3ff2ab3ffb2fbff3fb3ffefffff2332f6fff",
  "fff2332f67676f6623bf662b2fe76f6f62332f63733ffbabaffffffff3232f66f77f6fabbfe33b3f72f3ff",
  "62232f636faff3f33f7effeg14/a3b2f2e6f6fff23bf3f2bffaf6f6f6b332fab232ffb3bbffb232ffaf32f",
  "2ee77f6fabbfaa2b2f2af32f2a2b2f2g138/6f76f6g12/3773f36677f662b2fa76f6f63333fbg12/bf32ff",
  "ffffff7f77f7ffffff22b2f22f33f22232f276feff3fb3f3effefe6332f3ffffff2332f36776f7ffffff2f",
  "b2faffffffa33af2723aff33b3ffa232ff2232f26e77f6fbbbfaa2b2faff32f22232f232faffffffffeffe",
  "fe2f33f2ffffff7f33f36f73f26f3bf22fb3fa7ffff6ffffffbf33ffaffbffaff3ff2ff3f2ff7ff6ffbbfa",
  "2fb3f23f3fffffffff3ffbff3f33ffeffffe2f72f2ffffff2372f22772f26273f266f6fff6f7f6277aff32",
  "72ffaffaffaf72ff2f72f26e77f6fafbff2af2f2affafaffffff3ffaff3f73f3effefe2b32ffffffff3bf3",
  "ff2e76fffa33ff2ab2ff7ef6ff6ff6ff3a32ff2af2ffaa32ff2a72ff6e77fffbbbff2af2ff2f36ff2a32ff",
  "3afeff7f77ffefffffabbafbffffffabfafaaffafaffffffeffbfefffefeabbafabbbbg14/effffeffffff",
  "fbbbfbfbfbfbafbafaabfafabbfaffbffbfbeffeff2f36f3g12/af72f26f33f22fb2ff7ff6f63f32f2ffff",
  "ff2fb2ffaf32ff2f32f26f7ff6ffbbfa2fb2f26f76ff2f32f27fffffff33f3effefeg12/3333f33773f373",
  "33f333b7fb77f7f77333f33bb3ff33b3ffb33fff3333fb7f7ff7fbfffbffffff3f33f33333f377ffff3f33",
  "f3fffffff337f3fffffff33ff3fffbfbffffffffbbfbfffffff337f7f3b3fff7bffff333fff33bf7ffffff",
  "fbbbfbf3fff3ff33f3f373f3f7fbffffbbffffffff2bf2f2ffffff6777f6ffffff6f37f2f2b2fe76f6f623",
  "3affbabffff2b2ffb632ff233af26e77f6fffbfa63b2f2ffffffeefeff32faff3f33f3effffe7b33f7ffff",
  "ff63f2f6f672f66237ff66f6fe76fff6633ff67232ffeabafff232ff6236f66e7ff7fabbfefafafe7fb3f7",
  "623af672feffffbbffeffefe3733f3ffffff6732f22776f27633faf6b2faf6f6f677fbf3363fff27b2ffff",
  "ffffaebafafef7f6ffffff26b2f2fffffff632f276faff3f33f3effefe27fff2ffffff2f32f236f2f27633",
  "f2ffffff76f6f62336f23232ff32bfffa232ffaffffa6e7ffefabbfa2af2f22f32f32272f233faff3f33f3",
  "fffefe"]

/-- Packed bitset 16 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask16 : Nat := sunMask% [
  "g120/2b32f2ffffff2b32ff2e72f26a33f22ab2fa7ef6f6ffffff7e77ff3bb3ffee76ff2f32f2fffffffab",
  "bfa2ab2f2ffffff2a36f23bfaff7f77f7effefefb3ff2fffffffb33fffe73f2fabbfafabffafff7f6fb33f",
  "2fa33fffaf3fffa33fffa33fffe77f6fabbfafab3f2ff33f2fa33f2fffbffff33fffffffe2372f3fffffff",
  "7f6f7f772f37ff3f332f2fb76f6f73372f73272ff22f2ffa276ff2372f36e77f7fafbfbf2f2f33ff2f3227",
  "2f332feffbffbffffffffafbafaffffffafbafaaffafaffffffeffefefffefebfbafabfbaffafbaffafbaf",
  "fafbafafffffeffbffabfbbfbbfbbfbfffffebffaffffffffeffefe3ff3f3ffffff2332f22f72f2f233ff2",
  "2b2ff7ff6f623f2f2ff32ff66f6ffe676ff223ff26e77f6fabbfa22b2f3ffffff223ff23ffaff3f33f3eff",
  "efe3373f3g12/aefafa6273f222f2fafefeff3372f2bafaff22f2ffa272ff2272f2eefffefbfbfa22f2f22",
  "ffff2fff6f632ffff3f77f3effefe3333ffffffff3333ff3773ff7333ffffffff77f7ff3333ff3333ff33b",
  "3fff333fff333g14/33f3ff3f33ff3333ff33fbff7f77ffffffff67f6f6ffffff3373f33773f36273f222f",
  "2fa76f6f62372f2ffffff22f2ffa37fff2272f2fffffffafbff22f2f2ff72f22ff2f232faff3f73f3effef",
  "eg12/2332f22772f26f33f2ffffff77f7f76776f63236ff32b2ffa233ff33f3f3fffffffabbfa22b3f22f3",
  "2f22232f232faff3ff3f3fffffff372f6fffffff372f2fefafaf273f2f2f3faf6f6f6f372f2f272fff2f2f",
  "ffffffff272f2ff77f6fafbfafff2f2ff72f2fff2f2f2faffff73f3fffefe6776f6ffffff6776f67776f66",
  "677ff66f6fefefefe6777f6777fff66f6ffe67fff6676f66f77f6feffffeefefeeffefe7676f676feff7f7",
  "7f7effefe2332f2fffffffbbafa2672f26233f222b2ff76f6f6bbbafa3232ff33f3ffa232ff223ff26f77f",
  "6fbbffb33b2f22f32f366fff632faff3f33f3ffffff67f7ffffffff23b3ff26f3ff62bfff23b3ff7ff7fff",
  "bbbff32b3ff22b3ffb2b3ff22b3ff6ef7fffabbff66f7ffffb3ff22b3ff32fbff3fb3ffefffff2332f6fff",
  "fff2332f67676f66233f622b2fe76f6f62332f63333ffbabaffffffff3232f66f77f6fabbfe33b3f72f3ff",
  "62232f632faff3f33f7effeg14/a332f2e676fff233f3f2bffaf6f6f6b332f2b232ffb3b3ffb232ffaf32f",
  "2ee77f6fabbfaa2b2f2af32f2a232f2g138/6776f6g12/3773f36677f622b2fa76f6f63333f3g12/bf32ff",
  "ffffff7f77f7ffffff22b2f22f33f22232f276feff3f33f3effefe2332f3ffffff2332f36776f7ffffff2f",
  "b2faffffff2332f23232ff33b3ffa232ff2232f26e77f6fbbbfa22b2f2ff32f22232f232faffffffffeffe",
  "fe2f33f2ffffff3f33f32f73f26f33f22fb3fa7ff7f6ffffff3f33ffafbbffaff3ff2ff3f2ff77f6ffbbfa",
  "2fb3f23f3fffffffff3ffbff3f33ffeffffe2f72f2ffffff2372f22772f26273f266f6fff6f7f62372ff32",
  "72ffaffaffaf72ff2f72f26e77f6fafbff22f2f2affafaffffff3ffaff3f73f3effefe2b32ffffffff3bf3",
  "ff2e72fffa33ff2ab2ff7ef6ff6ff6ff3a32ff2af2ffaa32ff2a32ff6e77fffbbbff2ab2ff2f36ff2a32ff",
  "3afeff7f77ffefffffabbafbffffffabbafaaffafaffffffaffbfefffefeabbafabbbbg14/effffeffffff",
  "fbbbfbbbbbfbafbafaabfafabbfaffbfbbfbeffeff2f32f3g12/2f72f26f33f22fb2ff7ff6f63f32f2ffff",
  "ff2fb2ffaf32ff2f32f26f77f6ffbbfa2fb2f26f76ff2f32f27fffffff33f3effefeg12/3333f33773f373",
  "33f333b3fb77f7f73333f33333ff33b3ffb33fff3333f37f7ff7fbbffbffffff3f33f33333f377ffff3f33",
  "f3fffffff333f3fffffff33ff3fffbfbffffffffbbfbfffffff337f7f333fff3bffff333fff333f7ffffff",
  "fbbbfbf3fff3ff33f3f333f3f3fbffffbbffffffff23f2f2ffffff6777f6ffffff6f33f2f2b2fe76f6f623",
  "32ffbabffff2b2ffb232ff2332f26e77f6ffbbfa23b2f2ffffffeefeff32faff3f33f3effffe7333f7ffff",
  "ff63f2f6f672f66233ff66f6fe76fff6633ff67232ffeabafff232ff6236f66e7ff7fabbfefabafe7f33f7",
  "6232f672feffffbbffeffefe3733f3ffffff2732f22772f27633f2f6b2fa76f6f637f3f3363fff27b2ffff",
  "ffffaebafafe77f6ffffff26b2f2fffffff632f236faff3f33f3effefe23fff2ffffff2f32f236f2f27233",
  "f2ffffff76f6f62336f23232ff32bfffa232ffaffffa6e7ff6fabbfa22b2f22f32f32232f233faff3f33f3",
  "fffefe"]

/-- Packed bitset 17 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask17 : Nat := sunMask% [
  "21150ffffff401988501122f1f1f166d547g24/021100f015fa9159bffc110f8411c08fbd88ffffff04911",
  "0d5ff55b0514588f888ffffff4f90ff40902632bb22f5d55742b00bg12/10f0f00290400f941c91d1bf08d",
  "1000590f0ffffff3fb33f02f01033bf3fb4df04601010ffffff64d45c6010f22011f064d4f6201613g12/a",
  "cff98221090201018b9d1f12811142c30d0afbd987fb33bf89898755f553450f4g120/251810ffffff6814",
  "18f01f3220111066df56203413g12/22f23222101f201af8bff1f13911106ff4f4afbc98bfbfbb35b191f1",
  "1f1f305f1418f1f2ffffff48100af830324891236cd447089003g12/4cfc460a10421911fbffffff081102",
  "4c54c7ffffff3b3b3bffffff191f1338504631f511ffffff5915ffd9fdbf11153577f777111517g12/51ff",
  "319b9d991155199175b11f151f1d95f19fbd9b73373b55d55d171f1131551500f04fffffffc898cfc0906f",
  "0fd14f6fd4ff91915g13/40ff5f02926faabaff99f1fff8914f0490cf8fbccfbbbbff00925f119f5ff0f04",
  "f4ff001fffffffff00a4ff8220ff100ffffff2ff2fbg12/0ff1021ff0080ff2189ff1b12ff1f44ff8c08ff",
  "cf87ff77f0ff210ffff113ff004401044ffffffc898c840506f48114264d446711153g12/40f1c04a10c04",
  "01058d151f17a3762cf10c0efbeea73337bf09072733f73705044f8988affffffc89888fa98aa88998cecf",
  "cce8f98abg12/99f9998a9888899898dddbf9889989ccdced8fbc8abbbfbb989898999f99b9daac00f001f",
  "fffff455c4d513822ffffff6cdc4e223223g12/11ff156676662f10f89551bfffffff8c98c8ffbc88bbbfb",
  "b089010fffffff05f0404f00affffff50d818f0df2a22ff2affffff31d11bg18/62f22e00d01895d1b94cd",
  "54c04d0c89ffdf933ff3b04d01855df5d31f00c4c10ffffffff48140fffffff48110f6cdf4f5c10g14/68f",
  "00fcaf88f4c1f1ff955bfffffff4c10cfcfbc8f7b333f48921fd9ffdf78540f2090eaffffffca98c84090f",
  "a0095c864d4ce0c90fbg12/00f0d8ffffff1191d9fffffff891f80490c8ffbeeaf3b3fb0090dc33bfffbad",
  "fcd445654ffffff64565c4012320013f066f67600321bg12/00ff10021210201e18f153f91813904456d4f",
  "fffff33333b049210911f9134521662362fffffffeababfe2372f2f332fffffff223a3g14/2f22faabaafb",
  "ababfb37fffffffff2632ffbfbeefff777fffffff333f3ff7f22f119119ffffff51915b53953f11ff1175d",
  "55711f113g12/11f1113bdb11f193f991d1b9ffffffddfddd9fbf99bbbbbb91f33155df55ffffffccdccff",
  "fffffc89898c89afaccdfefefdcce88988g13/98f9888b9888889898bbfbbb8cd98a8c98c89fbd99bffbbf",
  "899898bbbfbfb8d88cf5f664fffffffa9ca8fffffff09120fffffff0f033g13/0f020f212a0f2103ff151b",
  "1f831f0f410e0ffbca8f3333bfffffff11f33f45f24c89888ffffffccdcccffffff889d88fcdfef8a9aabg",
  "12/99f9998bf8a8ccdcdc99d9b98cdd888c98d8ffbc8abbbbbb8f98989dff99bafeaf241100ffffff44118",
  "8cc99fa11390064d5462011f3g12/00ff04021f04005f1ff555f5aa37a20691c08fbda8bbbbbbf091f4119",
  "f11f27336f9df88ffffffcddfcccb9faf89ff8affffff899f8bg12/89ff888b9fc889df98ffffff999f998",
  "f9fc89fbf88bfbfbb89bf9fffffffb9df8d8f988affffffdf988fcfdcee8fd988efdcceg18/9ff999cf988",
  "aafbaba9fddff8f99889fdbd98fbe88bfbfbf9f99999f9fd9bfdf8dg120/701602fffffff012fa7113f33f",
  "f30274dec630f203g12/70f20232ff0231131bbf53bb7c574fbcfacabfbe8a77777f74d6f6f11f13315216",
  "101108ffffff50151f52112afffffffcddce10910bg13/2f10f12110938551affffff5c55fc1419c89fbd8",
  "e33f33bf09118333f3bf151fc041080ffffff4410084411f2ffffff6edc46041007g12/44f080f65544443",
  "458d555f50c1140041ffaffffff37333b0490189dff99b55126111193ffffff51119b5311b313119375d5f",
  "73333b3g12/51f1931b11bf11159bffffff1b11d39531d39fbd9b3333bb199193555fd7317197g12/4258f",
  "8c2182f02190466dc47061a03g12/02f8208a9c88131919d359b90a190f061cc09fbd99373b3b66fe76131",
  "f11f25804"]

/-- Packed bitset 18 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask18 : Nat := sunMask% [
  "1100ffffff401108401122f1f1f164d546g24/021100f011f89151bff8110f0411c08fbd88ffffff009110",
  "55ff5530510588f888ffffff4f90ff40902222b32275d557009003g12/00f0f00290000f901891d1bf0891",
  "000490f0ffffff33b33f00f01033bf3f30df04201010ffffff64545c6010f22011f064d4f6201013g12/a8",
  "ff98221010201018b151f12811102410d0afbc983f333bf89898755f553050f4g120/201010ffffff60101",
  "8f01f3220111064df56201013g12/22f23222101f2010f8bff1f12811106ff4f4afbc98bfbbbb319111f11",
  "f1f305f1408f0f2ffffff48100af810220811026cd446081003g12/4cf4460a10021911fbffffff0811024",
  "c54c7ffffff3b333bffffff191f1338500611f511ffffff5115ffd9fdbf11151177f777111513g12/11ff1",
  "19b9d991115199155b119151f1515f19fbd9933373b55d555111f1131551500f04fffffffc898cf40906f0",
  "f914f6fd4ff11915g13/00ff4f02904faabaff91f1fff8914f0490cf8fbccfbbbbff00905f119f5ff0d04f",
  "0ff000fffffffff0084ff0220ff100ffffff2ff2f3g12/0ff0000ff0000ff0189ff1b10ff1f00ff0c08ffc",
  "f87ff77f0ff010ffff113ff004401040ffffffc898c840106f40114064d446511153g12/40f04042104040",
  "1058d151f16a33624f10c0efbeea73337bf09050733f73705044f89888ffffffc89888f898aa889988ecfc",
  "ce8f988bg12/99f9998a988888989899d9f9889989ccdccd8fbc88bbbfbb889898999f99b8d88c00f000ff",
  "ffff44544c401022ffffff64d446223223g12/11ff116676660f10f89151bfffffff8c98c8ffbc88bbbbbb",
  "009010fffffff05f0400f008ffffff40d008f0df2a22ff2affffff11d11bg18/22f22a00d01891d1b94cd5",
  "4c04d0c89ffdf933ff3b00d01855df5d30d00c4810ffffffff48100fffffff48110f6cdf4f4810g14/48f0",
  "0fcaf88f481f1ff951bfffffff4c10cfcfbc8f7b333f48901fd9ff9f78500f0090c8ffffffc898c84090ea",
  "0091c864d4ce0090fbg12/00f0c8ffffff1191d9fffffff891f80490c8ffbeeaf3b3fb0090d833bffbb8df",
  "cd445654ffffff44565c4012320013f066f676001213g12/00ff10021210001218f153f10813104456d4ff",
  "ffff33333b009210111f1130521422322fffffffeabaaf62322f2f332fffffff22322g14/2f22faabaafaa",
  "babfb37fbfffffff2632ffafbeaff7777fffffff333f3ff2722f119111ffffff51911951913f119f1175d5",
  "5711f113g12/11f111139111f191f991d1b1ffffffddfddd9fbd99bbbbbb11f11155df55ffffffccdccfff",
  "ffffc89888c898faccdfcfefdcce88988g13/88f8888a9888889898bbfbbb8899888c98c89fbd99bbfbbf8",
  "89898bbbfbbb8d88cf4f464fffffff898a8fffffff01120fffffff0f023g13/0f020f21020f0103ff151b1",
  "f811f0f410e0ffbca8f3333bfffffff11f31f05f24889888ffffffccdcccffffff889988ecdfcf88988bg1",
  "2/99f9998af888ccdcdc99d9b98899888c98c8ffbc88bbbbbb8f989899ff99bafaaf001100ffffff401108",
  "c899fa00110064d5460011f3g12/00ff00021f00001f1ff555f52a33220411c08fbd88bbbbbbf091f0111f",
  "11f27326f99f88ffffffcddfccc99faf89ff88ffffff899f8bg12/89ff888b9f88899f98ffffff999f998d",
  "9fc88fbf88bfbfbb899f9fffffffb9df8d8f9888ffffffcf988fcfdcee8f9988efdcceg18/9ff9998f9888",
  "afbaba9fd9b98f99889f99d98fbc88bfbfbf9f99999f9f99bfdf8dg120/301202fffffff012fa7113f33ff",
  "30274d64630f203g12/30f20232ff0231131bbf53b37c574fbcfacabfbe8a77777f74d6f6f11f133052061",
  "01108ffffff50110f50112afffffffcddce10110bg13/0f10f121109101118ffffff5c55fc1411c89fbd88",
  "33f33bf09118333f3bf051fc041000ffffff4410084410f2ffffff64d446041003g12/04f000f654440410",
  "18d555f50c1100041ff0ffffff37333b0490109dff99345004111193ffffff51119b5111b311119375d5d7",
  "3333b3g12/11f19313119311119bffffff1911931511d39fbd9b3333bb119193555fd7315197g12/4218f8",
  "42182f02190066dc47021803g12/02f8008a98881319199359b10a190f0618c09fbd99333b3b66fe76131f",
  "11f25804"]

/-- Packed bitset 19 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask19 : Nat := sunMask% [
  "g25/5fdfff6dg28/6ddfff7f7fffffffffcfdfffc7ffffffdg10/d5fffffffff655g23/efefffffffdd557",
  "f6ff6g28/67ffff5fffefdeffdf4f4fffffffff77ffff5fffffffff6dg28/55df7f4dff7f5ff77g19/6ddf",
  "7feg11/cfdfffc7dfffffdffffff7ffcddfffddf77fe5g155/dffeg26/dg20/eg11/dg20/7g30/dfffff55",
  "fffff4g23/eg16/dffffffeg11/7g11/5ffff4g33/7f777f5ff57g25/7f77ff5f5fffffdfffdfffffffdff",
  "f7f77ff5f5ffffff55g32/d55fffd4fff5ff5g20/6dfeffffffffdfffffcfdeffcf4cffffcdffffffff4f6",
  "g11/6g23/efefff7f5g33/cfffff6fefffdg17/cfdfffffffff7fffffffdg147/efefdddfdfefcdeffffeg",
  "20/efeccfffefefffffffffdeg10/cdffffffffcdcg10/dg24/efefffffffcdefefeffeg22/eeefffffffd",
  "g11/efeccfffeddfffffffcdeg42/7g11/5g23/eeffffffffdffdffffeeffffecfffffdffff7fffffffffd",
  "f5dg38/dg30/cefffff7fff55g11/4effffcg11/6g10/d4g23/efefffffffdfddeg43/dfdfefdfcdcfffef",
  "ffffffffddcg39/777fff6f6fff6ff7g20/6f6dff6fefffffffffcfffffe76g15/4d6fffddffff756g66/e",
  "g208/dfffcffdg22/dfdfeg11/cfdffffffeffffdfffffffffddg76/edffefffffffdddfffcfdfffefdeg2",
  "0/ddfffffdg154/efffeg31/eg11/effeffeffeeg55/dg11/dffdg23/ccg13/dffffffffccg26/dg37/deg",
  "27/ccffffefefffdfffffdeg11/ddfffffffffdffffffddg153/777fffefeg38/7fffffffeffffeeefffef",
  "fff7f7ffff6g11/7g36/dfffff4g21/d7fffff77g15/7fcfffffdfffffffffd7ffffff7fff57g147/7d5df",
  "f7d5f7f7g24/d5g21/dfddg10/7fffdd5fffffffff7g124/"]

/-- Packed bitset 20 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask20 : Nat := sunMask% [
  "g31/7g35/7g47/7g37/55g35/7ffffdg24/7ffffdg39/55dfff4g29/6ddfffeg32/7ffcddfffddffffeg15",
  "9/eg26/dg32/dg58/dg77/dffffeg69/7ff7g28/77ffffdffffff5g33/dd5ffffdg27/6g11/dg20/dfffff",
  "fffdg13/eg23/efeg39/dfffffffefffdg19/dg17/dg147/efefdddfffefcfeg25/efffcg37/cdcg199/ef",
  "fffffffdffdg17/dg14/dffdg69/dffffff7fffddg41/eg35/dg69/ddcg39/777fff6f6g27/6f7dff6feg3",
  "9/ddffffffeg307/dfeg35/ddg77/dg10/dddg33/dg404/dg29/dffffefeg23/dg16/ddg224/7f7g53/dg7",
  "7/7g152/7d5fffffdg28/d5g35/7fffddg135/"]

/-- Packed bitset 21 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask21 : Nat := sunMask% [
  "7f7f7eg15/dffffffff66ff4g32/55dg15/e7feecffdfcfffffffffdfdg32/ddfffffffff7g36/dddffdfd",
  "ffffddddf7g19/dfdg16/7g15/dffffddffff4dg34/cg12/5f5ffe7g13/7fffdfffffffdg129/7ff7g14/5",
  "f76ffffffe6df56g31/45ffcffffffff7df4fffefeeffcfcfffffffdfffdffffdg127/7fff77g24/77ff7g",
  "19/d5fff5fffffff5fdfdd57df7dg11/dffdffffffffddfdfdffffddffffff7fff6g17/6fffffeg25/e7g2",
  "8/76ffefeg33/7g16/d7fcffffcg27/dg12/5cdffdff7g14/efe7fff7ffffefdffffddg146/dffecddffce",
  "ffffeg19/dfffdfffffffdfffeddfffdcfdffdg11/effffffddfffdg136/eeg14/dfeeffffeeg38/dffdff",
  "fffdffdfdcfffeeefffffdg16/ddffffff7f7g21/edffcf7cdg21/effefffffffffc7f5ffd5dfffffffffe",
  "7eeffffcff7fff7feefeffffffdg27/ddfefffffffcdfceg18/cffffcfffffffdddddfffffffffdfcfeffe",
  "ffffffeffffffccddfdg14/7f76g14/7ff6dfdffd76fff6g18/d5fff6fffffff45ffcffffffdfdfdc767ef",
  "6fffffff77f7ffefefffffffdffffff7fffeg15/7fefefffeg44/77g65/dd7fffffff75dfd7g19/7fff7ff",
  "fffff5dfffd5ddg14/dg11/ddg140/76g20/dfecg27/cg10/5d7g10/df5fffeg56/dfffcfffffeg34/dddd",
  "ffdfdfffddeg11/effffffcffdfdffffddg10/eeg18/dfffecfddg21/cdfffcg14/dffdeffffeffffeffff",
  "ffcg11/dffffddg10/eeg16/eg31/cdfffcfffffffddfdcffffffdfdfdfffffeg13/eg43/dfccffdfeeg18",
  "/dffdfdg11/effddffdfdfdcffffffdffffdg17/dg149/7fffffffeffe6g23/6g10/7fffffff7fff7ffeff",
  "fffffffeffff7g89/7fffffff7fffff7g12/7ff7ffdg136/7ffff7g51/dfffffffff5dfffffffffdfdddff",
  "7fff7ffffff7g15/dg127/"]

/-- Packed bitset 22 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask22 : Nat := sunMask% [
  "g31/6ffeg32/7g17/effeffffdg11/dg45/7g41/dfdfffffffff7g19/dg39/dfffff4g35/eg14/7ffeg14/",
  "7g174/eg35/eg11/eg11/cg175/7ff7g20/dg11/7fffff5g19/dfffffffffdfdfffffffdg28/eg62/6ffeg",
  "60/dg27/dg12/7efffdg17/efefffffffffefffffffdg149/efdfffdfffffeg19/dg15/eg23/efffffffdg",
  "213/dfffffefffeeffffffdg17/dg63/eg12/7ffffdg11/eeffffcffffff7ffffeg37/efffffffcfffeg47",
  "/efefffffffffefffffffcfdg37/efffffdf6fffeg19/5g11/6g15/ef6feg15/eg38/eg50/7g77/5g23/7g",
  "11/7fffff5fdg27/dg193/cg29/eg66/eg42/dg17/efffffffffdfffffffdg35/dg25/dg21/dfffffeffff",
  "effffffcg17/dg155/dffffeeg21/dg13/eg11/eg11/dg17/dg160/eeg46/7g12/effff7g89/7g226/dg18",
  "2/"]

/-- Packed bitset 23 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask23 : Nat := sunMask% [
  "7fff7g25/6g59/eg180/7g50/7g17/7g144/7g16/7fffffffefff76g47/effffffeffeg146/7fff77g61/7",
  "fffff7g46/7fff7g49/eg69/7g17/7ffffffeg63/efeffff7g408/eg160/7g29/7ffefeg68/eg48/eg39/e",
  "g11/eg47/eg19/eg166/77g23/7g11/7fffff7g170/77g64/7g198/eg24/eg28/eg11/eg173/efffffeg47",
  "/eg191/6g23/eg10/7g11/7g12/eg264/7g95/7g143/"]

/-- Packed bitset 24 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask24 : Nat := sunMask% [
  "7fff7g16/dffffffff6g38/dg20/cffdg47/dg47/dfffffdfffffdg23/dg39/dfffff4g35/dg14/7ffeg14",
  "/7g162/effffffeefffeg35/dfffffffffdfcffffffeffcfefffffffdg136/7fff77g25/7ff7g19/ddfffd",
  "fffffff5fdfdd5g16/dg11/ddfdfffffffdffffff7fff7g17/7g31/eg30/eg38/7g16/d7ffffffcg27/dg1",
  "2/7dfffdg17/efefffffffffefffffffdg149/ecdfffeeffffeg19/dfffdfffffffdffffdffffdeffffdg1",
  "1/effffffddg141/eg17/efffffeg47/dfffffffffeg25/dg31/dfffffcg25/eg12/7ffdfdfffffffffefe",
  "g12/7ffefeg35/dfefffffffcfffeg18/cffffcfffffffdfdfdg11/cfefffffffffeffffffdcfdg19/eg17",
  "/edffffdfefffeg18/ddg15/dg11/cfefeg15/eg157/dffffffff75g23/7g11/5g35/dg140/7g52/dg11/d",
  "7g12/dg60/dg44/dfddffffdfffdg13/effffffdffdfffffffdg30/dffffcfdg22/cdfffcg17/deffffeg1",
  "1/eg17/dg77/dg77/cfffffeg18/dffdg25/cffffffdg22/dg149/7g11/6g23/eg22/7ffefffffffffeg12",
  "4/7g139/7g56/dg23/dg14/7g143/"]

/-- Packed bitset 25 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask25 : Nat := sunMask% [
  "g34/eg170/7g101/eg17/e7g13/7g173/7g45/7g226/7fffff7g131/6ffeg101/7g22/eg11/eg461/eeg10",
  "1/7g14/e7eg12/7ffefeg99/effeg14/eg83/6g17/67eg12/7ffeg38/eg50/7g77/7g35/7fffff7g236/7g",
  "257/eg425/eg35/7g119/7g236/7g17/7g154/"]

/-- Packed bitset 26 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask26 : Nat := sunMask% [
  "cg12/6ffefddf5fff5f5ffe6ff6g25/cffdfff5f5fff5fdfffef76ff4f7efcffdffffffffccfdg11/56g20",
  "/5f4eff7ffe6f5g23/5f4f5fffffffff5fcfffffffdf5ecf5f6f4fffffffff7fffffcg12/e4g13/6ff7ff6",
  "fffff4fffff4g23/eg11/cff7ffffffffcff7ffcg14/7ffffffff5g133/efeg11/effffffeffdffeffffeg",
  "24/effcfffffffdfffffffffdfcffffffeffcfcfffffffffdg13/cg12/eeff6effff76ccf567fdff7g19/c",
  "cfc67fff467ddg10/dff57fdcfce7g18/ddfffffff6f7fffffdg25/7ff7g19/ddff7fffffffd5f5fdd5f5f",
  "5dff57fddf5f5dffdffffffffddfdffd7fff5fff777cfffeffffffffeffefe6ff6fdff56feg23/ccffffcf",
  "ff6feeffffddf5fffdf5ffdefcefeffeffffffffccfeffd5fffffff47feffeeg11/6efffd7ffff7f4g24/e",
  "ff567fff66deff77cfff5f5fff7fffffee6fffcfcffffffeffefffffff5fff667g13/effefffffffdcf56g",
  "26/4f5effffdefffffffd5f5fffff76fdff4eg10/7fffdfcfff7g23/effeffeffeeccfdececffeeg19/dfd",
  "fdffffedcdfdfedffffdcffdedg11/effffffdcfdffddfffffffffcg123/eeefffffffefffef4ff6ef6ff6",
  "eg33/66ff4fffcf5f7fdfcf76cfffeecfffffdfffffffcfefff5fffdffffffcffeffffffffeeff7fffffff",
  "cff57ffcff7g22/e7fcffcffccff7ffdf5ffffffffdcf4fffffcfffff77feefeffddfffffff57feffeffff",
  "ffffeefffec4f4fec4f5fce4fffeg18/c6f4ffffffffd5f5fdg12/dcfcfdfffefef7f7ffccfcfff7ffffff",
  "fffdfffefcfffffffefffefcfefefcfffdfefffeg19/dfffdfffefdfcfffcfdfffffcfffcfefefeg13/cfe",
  "fffdfffffffefeefffefffffffeeffffeff76g32/6f7g15/7g11/6f7g11/77ffffffff7fffffff76fdg17/",
  "d7f57fddfffff5g23/7fff7ffff77ffffffd5f5fffffffffdfdffdg11/ddffffd5fff7ffffffcfffefffff",
  "ffeffffecdfffeeeffffefffeeg18/dcfdedcffdfdccfdfcffffffccfdefdcfdfcfffdffffffffddfdg12/",
  "ecfffeeg11/eeg10/eeg27/ceffffeeffffdfffffdg11/ceeg28/eefffffcffffffefffeeffffffcffdecf",
  "fffeg31/cffdfddffffdcffdefdffdfcfffffeffffffcffdffdffffdffffeffffffdg18/d5ff6ce4fffeg1",
  "8/c4ff75dfff75fffffff5fff5eeffeef6ffe7cffffcfffffffdffffd5fff5ffff76ffffecg12/efffeg31",
  "/effffdffffeg14/dfffffffffcfffffcg22/edfffefeg10/efffffffcffdecffffeeg18/dffdffcffcfff",
  "ffffefffdffcfffecffffffcffffdffffffdffdffdffffdfffffdg124/eefffffff7fffef5fff7fffffff5",
  "ffeeg19/7ff67g19/dffeffdfffefffffef7ff7ffdg14/77g16/7g40/7fffff77dfff77fffffffdff7fddf",
  "fffdfffffffff77g16/7fdg120/dg17/dff5f7dff5g29/dffdff5g14/dff5ffdff5f7fffffffff7ffdffdf",
  "fdffff7fff5f7g120/"]

/-- Packed bitset 27 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask27 : Nat := sunMask% [
  "cg18/dfdffffffffe7g35/5fdg15/dffffcffdg47/cfffffffeg27/df7fffffffffdg11/dfffffeg17/cg3",
  "3/efffffdfffff4g35/cg11/dfffffcg23/5g154/effdffeffffeg35/dfffffffffdfcffffffeffcfeg149",
  "/dg25/7g22/ddg10/d5fdfdf5fdf7dffffffdfdffdg11/ddfdfffffff5g25/7g89/7g10/eg20/dfffffffc",
  "g27/df7g15/df5g15/efefffffffffefffffff5g145/efffecdffffecfffeg19/dfffdffffffddfffedfff",
  "fdcffffdg19/efffffdg135/eg13/efffefffffeg41/dfffffdfffffdfffeg25/dffffffcg23/effdfffcg",
  "25/effffffffdffffffdfdfffffffffcfcfffffcfffffffffefeg14/eg18/dfdfefffffffcfffeg18/eg12",
  "/dfdfdg13/cfdfffffffefffffffcfdg19/cg13/cfffefdfffdfefffeg19/dg11/dfffdfffffffdfffcfef",
  "eg15/efefffdg10/eg108/7g29/7fdfffffffff5g41/dfdg27/dg165/eg27/cg11/dg17/cg37/cg18/cffd",
  "fcg36/dffdfddffffdfffdfffffdfffffffeffffffdffdfffffffdg31/dfffcfdg22/cdfffdg17/deffffe",
  "g11/efffffffdfffffdfffdg11/cg73/dg15/eg51/dfcfffffeg18/dffdg13/effffffdffffcffffffdg22",
  "/dg131/eg29/eg23/7g35/eg264/dg56/dg20/dffdg20/dffdfffffff7g126/"]

/-- Packed bitset 28 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask28 : Nat := sunMask% [
  "g25/dfdfff6g31/dfff7g17/4fffffffdg11/dg35/eeffffffff5g49/dfff5feg17/cg39/dfffff4g35/eg",
  "17/cg14/7ffffffffdg165/eg47/eg11/dg175/7ff7g32/7fffff5fdfffffffffdfffffffdfffffffffdfd",
  "fffffff5g28/eg41/eg20/efeeffffeg15/7g39/dg34/effffffefffdg17/efdg17/dg149/efdfdfdfefff",
  "eg29/dfffffefffffffffdg21/cfdg198/eg12/dffffeeffffeffffffdg17/dg33/dg35/dffffff7ffffdg",
  "11/cfffffcffffff7ffffeg35/efefffffffdfffeg49/dfcfffffefffffffffdfcg39/dfffdfeg35/eg17/",
  "efeg15/cfefffdg32/eg50/7g11/7g23/7g41/5g41/5fdg27/dg223/dg59/dfdg47/dfffdeffffdg17/dff",
  "fffffdg88/eeffffeg178/dfdfffffeg27/dfffffffefffdffffffeeg11/dg17/dg161/eg46/eg17/7g89/",
  "7g196/dg35/dg23/dg17/dg134/"]

/-- Packed bitset 29 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask29 : Nat := sunMask% [
  "g31/6ffeg26/efffff7g17/6ffeeg25/6g35/5df5g35/7fffffffffdffff5fffdg10/7g14/7g29/ddffff4",
  "dg28/6dffffeg14/7ffc7g13/7ffedg10/67g154/edfdeg25/edffff6fffefffffdff7f76g10/ddg19/67g",
  "154/7ff7g32/7ff7ff57g10/dg12/7f7g11/5dg67/efeeg17/6ff6feeffffeg21/6g25/eeffffffdg33/ef",
  "fffff7eg21/eg19/dg149/efddffdfefefeg25/edefcfffffefdg11/cfefdfffefffffffffddeg198/efff",
  "ffffffdffdffffeeffffecfffffdg14/dfddg38/dg30/effffff7fff5g11/7eeffffeffffff7ffffeg35/e",
  "fffffffffcfeg51/cfedffffefffffffffcdefffffffffeg35/6feg27/6fefff6ff7fffffffffdffff67eg",
  "12/7ffcdfffffdffffeg26/eg50/77g10/77g28/7g35/5df5g32/7fffff5g36/df57g155/dg31/edef4f6f",
  "f7ff55ffdfffffff4g27/7g34/ddffffeg28/efeg11/dffffeffffefffffedg10/effffffddg190/ccg14/",
  "dfffffffccffffdffffffffdg48/dfceg26/decffffffeg22/ddg14/dffdg160/e6g44/7f6g15/7f7g11/7",
  "7g37/dffdg35/7g17/dg23/7ff7g155/5dff7g31/7g17/dffdfffffdffffffffddfffffdfdg127/"]

/-- Packed bitset 30 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask30 : Nat := sunMask% [
  "g31/7g35/7g21/eg25/7g35/dff5g35/7g14/dg14/7g44/ddffff4g29/6dffffeg17/c7g13/7ffedg10/eg",
  "155/efffeg25/edffff6fffefffffdg17/dg19/eg191/7ff7ff57g10/dg12/7f7g11/5g68/effeg20/efee",
  "g52/eg49/eg41/dg149/efddffffefefeg25/efffcfffffeg32/dg199/efffffffffdffdg10/ecfffffdg1",
  "4/dfddg76/7fff5g25/7ffffeg35/eg63/dfeg63/efeg27/6fffff6g17/e7eg22/dg431/dg10/ddg10/eg3",
  "38/ccg22/ccg64/deg28/cffffffeg22/ddg242/7f7g50/dffdg53/dg23/7ff7g209/dg17/ddfffffdg129",
  "/"]

/-- Packed bitset 31 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask31 : Nat := sunMask% [
  "g31/7ffeg32/7g17/effeg182/7g35/eg17/e7g13/7g219/7g226/7ff7ff7g38/7g92/6ffeg101/7g22/eg",
  "231/eg242/eg101/7g15/7g13/7ffffeg99/eg17/eg83/6g17/67eg12/7ffeg38/eg50/7g77/7g35/7ffff",
  "f7g320/eg52/eg17/eg288/eg239/eg65/7g89/7g41/7g158/7g35/7g172/"]

/-- Packed bitset 32 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask32 : Nat := sunMask% [
  "g31/6g35/7g17/eg114/dg64/ddffff4g35/eg17/e7g13/7fffdg406/7ff7g32/7ff7ff57g23/7f7g11/5g",
  "89/6ffefeeffffeg96/7g22/eg171/ddffffefeg59/efffffffffddeg208/dfffffffefffffeg21/dfdg77",
  "/7fff5g18/effffff7ffffeg35/efffffffffdg53/efefffffefffffffffcdeg45/6feg33/6g17/e7eg15/",
  "cdfffffdg31/eg50/77g76/5ffdg32/7fffff5g36/df5g201/dg73/dg53/eg11/dg17/dg207/dfffffffef",
  "ffffdg119/dg227/6g17/7g89/7g41/7g158/7g35/7g35/ddfffffdg129/"]

/-- Packed bitset 33 in the quad geo6r04neg x certificate. -/
noncomputable def certificateQuadGeo6R04NegXMask33 : Nat := sunMask% [
  "g31/7g35/7g86/7g35/7g29/7g50/7g29/6fffffeg17/e7g13/7ffeg216/7g226/7ff7ff77g23/7f7g11/7",
  "g68/effeg20/effeg52/eg48/7g202/eg27/eg23/efeg216/eg23/eg101/7fff7g25/7ffffeg35/eg63/ef",
  "eg65/eg27/6fffff6g17/e7eg54/eg51/7g112/7fffff7g38/7g194/eg17/eg121/eg336/eg275/7g11/7g",
  "77/7g41/7g194/7g172/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3600/"])
private noncomputable def m2 : Nat := certificateQuadGeo6R04NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo6R04NegXMask1
private noncomputable def m3 : Nat := certificateQuadGeo6R04NegXMask2
private noncomputable def m4 : Nat := certificateQuadGeo6R04NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R04NegXMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R04NegXMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R04NegXMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R04NegXMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R04NegXMask8
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R04NegXMask9
private noncomputable def m13 : Nat := (sunMask% ["g3600/"])
private noncomputable def m14 : Nat := certificateQuadGeo6R04NegXMask10
private noncomputable def m15 : Nat := certificateQuadGeo6R04NegXMask11
private noncomputable def m16 : Nat := certificateQuadGeo6R04NegXMask12
private noncomputable def m17 : Nat := certificateQuadGeo6R04NegXMask13
private noncomputable def m18 : Nat := certificateQuadGeo6R04NegXMask14
private noncomputable def m19 : Nat := certificateQuadGeo6R04NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo6R04NegXMask16
private noncomputable def m20 : Nat := (sunMask% ["g3600/"])
private noncomputable def m21 : Nat := (sunMask% ["g3600/"])
private noncomputable def m22 : Nat := (sunMask% ["g3600/"])
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := certificateQuadGeo6R04NegXMask17
private noncomputable def m24c0 : Nat := certificateQuadGeo6R04NegXMask18
private noncomputable def m25 : Nat := certificateQuadGeo6R04NegXMask19
private noncomputable def m26 : Nat := (sunMask% ["g3600/"])
private noncomputable def m27 : Nat := (sunMask% ["g3600/"])
private noncomputable def m28 : Nat := (sunMask% ["g3600/"])
private noncomputable def m29 : Nat := certificateQuadGeo6R04NegXMask20
private noncomputable def m30 : Nat := certificateQuadGeo6R04NegXMask21
private noncomputable def m31 : Nat := certificateQuadGeo6R04NegXMask22
private noncomputable def m32 : Nat := certificateQuadGeo6R04NegXMask23
private noncomputable def m33 : Nat := certificateQuadGeo6R04NegXMask24
private noncomputable def m34 : Nat := certificateQuadGeo6R04NegXMask25
private noncomputable def m35 : Nat := certificateQuadGeo6R04NegXMask26
private noncomputable def m36 : Nat := (sunMask% ["g3600/"])
private noncomputable def m37 : Nat := certificateQuadGeo6R04NegXMask27
private noncomputable def m38 : Nat := (sunMask% ["g3600/"])
private noncomputable def m39 : Nat := certificateQuadGeo6R04NegXMask28
private noncomputable def m40 : Nat := certificateQuadGeo6R04NegXMask29
private noncomputable def m41 : Nat := certificateQuadGeo6R04NegXMask30
private noncomputable def m42 : Nat := certificateQuadGeo6R04NegXMask31
private noncomputable def m43 : Nat := certificateQuadGeo6R04NegXMask32
private noncomputable def m44 : Nat := certificateQuadGeo6R04NegXMask33

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9069]
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 30 m1 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [22267, 9083, 75414, 75428, 219397, 75449, 37302, 221448, 50696, 163207, 22429, 75567, 9218,
    9239, 29907, 200152, 40321, 63275, 27564, 80284, 9210, 31572, 52952, 246931, 27746, 358,
    34771, 52557, 75721, 52532, 242681, 242780, 31106, 22491, 328, 127308, 9678, 49531, 29929,
    175642, 103818, 158933, 188598, 200165, 313281, 206925, 9621, 242886, 63707, 9651, 80360,
    22936, 9930, 37575, 281732, 63756, 271092, 257841, 91748, 117868, 202457, 104392, 85860,
    56125, 89312, 76594, 10176, 23889, 117884, 112102, 235944, 38192, 146803, 86045, 91884, 27739,
    103999, 1433, 64564, 99664, 83484, 86684, 232573, 247036, 303379, 197387, 317409, 23072,
    170999, 11005, 114089, 811, 83451, 64447, 170225, 153740, 35685, 80526, 40422, 104313, 77950,
    39147, 100872, 11082, 730, 224959, 163309, 10966, 38461, 50329, 127555, 135064, 91900, 64186,
    111507, 112233, 23817, 100923, 1272, 252582, 262541, 296424, 10579, 77171, 48450, 247066,
    248907, 10277, 203608, 101115, 23855, 87100, 1260, 160504, 160942, 23122, 48540, 191825,
    85938, 56916, 137525, 258907, 23373, 156550, 65082, 34539, 335220, 147029, 247272, 87379,
    65211, 170577, 293951, 98552, 92692, 121935, 252971, 256916, 252803, 56759, 120902, 207217,
    144313, 80898, 1867, 25184, 56350, 53328, 155188, 67627, 170695, 171217, 2604, 56876, 13041,
    2682, 3527, 219807, 152104, 151968, 147164, 144300, 197953, 56447, 30250, 39286, 224350,
    240340, 121540, 191353, 309701, 175721, 58717, 161673, 66674, 25582, 92295, 211318, 128247,
    105177, 215763, 102721, 242337, 207425, 253114, 170829, 242045, 24769, 30522, 251808, 331889,
    215944, 105712, 200440, 271251, 170952, 170529, 253160, 219972, 64879, 247262, 99969, 65660,
    38797, 2365, 147073, 12174, 2398, 90025, 243411, 76915, 220036, 1928, 2565, 81257, 92773,
    258895, 249088, 224420, 65508, 38001, 215344, 137815, 206608, 283075, 15202, 25494, 128268,
    67711, 66691, 36241, 58777, 181556, 52622, 106210, 215824, 67861, 226465, 42535, 67959,
    243647, 58489, 132053, 243657, 173868, 41863, 173216, 177103, 14882, 113893, 143273, 165051,
    275375, 147731, 177651, 105790, 13953, 57523, 202626, 14086, 302613, 177472, 191822, 14115,
    30566, 118457, 77871, 247676, 188852, 215243, 238187, 24351, 243142, 215307, 92686, 25138,
    13005, 53096, 210064, 256268, 250293, 170652, 261487, 135080, 101560, 1954, 173403, 91995,
    102922, 56977, 87193, 57027, 147332, 76985, 42332, 341802, 35997, 183636, 35796, 307530,
    32279, 181693, 122088, 263268, 250316, 242714, 121632, 66910, 135261, 184245, 138602, 192188,
    224097, 181780, 67894, 209316, 215850, 91105, 243903, 4643, 258842, 258850, 3975, 87341,
    161774, 4023, 12711, 171477, 122434, 115339, 293981, 154398, 300631, 4175, 257662, 4193,
    186071, 263443, 170915, 80998, 114856, 78716, 202720, 30543, 159616, 15045, 176711, 78773,
    281496, 57536, 276433, 201020, 3136, 92506, 128623, 130132, 39744, 155608, 28467, 98840,
    83670, 272352, 185356, 12445, 36012, 121254, 161656, 207402, 14247, 57445, 68020, 68609,
    202691, 87298, 54170, 261298, 279787, 78395, 171448, 165714, 161791, 52858, 129528, 131542,
    53465, 13659, 66194, 144764, 38911, 136289, 115357, 13691, 249428, 106554, 48846, 52071,
    148307, 106573, 67157, 122559, 24857, 248808, 251093, 185837, 100417, 319276, 332945, 319292,
    156704, 159718, 68964, 253467, 321827, 340995, 253491, 156789, 69036, 260950, 216260, 347979,
    296923, 192532, 118964, 162808, 307364, 252388, 139170, 192591, 320658, 26044]
private theorem eq2c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [241074, 353410, 148466, 305070, 238525, 49031, 227298, 167016, 339226, 87783, 345853, 249648,
    312103, 309775, 353425, 271431, 111753, 307741, 211140, 178199, 70081, 348319, 227531, 339274,
    94551, 220543, 193031, 167432, 70453, 311487, 273349, 306503, 182230, 227895, 116938, 44702,
    178615, 107735, 353445, 312192, 212353, 149495, 70794, 178668, 278920, 130587, 317639, 140062,
    217086, 256562, 342424, 264085, 79279, 59364, 182295, 154753, 254160, 251281, 348373, 59413,
    71097, 249766, 353468, 95464, 228210, 29509, 325632, 6575, 287827, 309983, 30595, 268382,
    345687, 149788, 146509, 95514, 271699, 233717, 309117, 154796, 311191, 6900, 264266, 308820,
    302828, 328892, 254449, 280604, 337578, 140634, 349085, 280640, 217663, 225498, 320985,
    268538, 353483, 145656, 264282, 308043, 289739, 7431, 7451, 124406, 343016, 300512, 179167,
    182492, 303521, 298547, 168422, 134019, 145216, 289808, 299459, 285992, 277127, 124738,
    321029, 135682, 72672, 82980, 353497, 140998, 233998, 187510, 286073, 60496, 312405, 83000,
    283679, 330029, 353518, 313119, 163346, 217969, 204966, 236483, 19244, 351704, 184465, 264469,
    335828, 305627, 46644, 8405, 306800, 353528, 61508, 264519, 353549, 319052, 46693, 73091,
    8469, 73130, 8486, 125411, 351239, 353565, 230348, 130745, 303087, 317854, 294470, 261152,
    53786, 316653, 347069, 260158, 26848, 79766, 272025, 347102, 277421, 258363, 34703, 182658,
    205165, 134504, 323970, 292513, 239617, 141704, 20064, 353572, 218455, 353584, 61670, 8903,
    73648, 33229, 256830, 296079, 314273, 315930, 337365, 221213, 292628, 205240, 9000, 180167,
    143808, 73806, 180189, 205288, 255229, 319074, 327242, 180238, 353604, 250637, 97535, 327825,
    129069, 353618, 107928, 341592, 246181, 74024, 239734, 117216, 20481, 299197, 47662, 266900,
    111443, 292889, 224799, 353642, 353651, 292951, 255774, 281374, 175200, 113556, 189916,
    277868, 246664, 199976, 353675, 326327, 80090, 293565, 353692, 75047, 347177, 30893, 181258,
    143990, 130966, 37146, 299388, 62916, 325597, 33510, 75293, 50181, 348512, 75304, 339749,
    343686, 347960, 339772, 195225, 30916, 175544, 126966, 275710]
private theorem eq2c450 : m2c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [54775, 55, 214796, 49470, 230812, 113772, 222128, 242793, 90931, 134117, 75520, 152983, 114059,
    22525, 91426, 63318, 103438, 48271, 137149, 22750, 63386, 54934, 206055, 63411, 75637, 9543,
    382, 55005, 100658, 85316, 169987, 22914, 86257, 146655, 22806, 127227, 40928, 215026, 111643,
    23107, 222224, 164333, 155095, 271079, 55639, 252618, 30955, 170502, 55658, 56053, 82233,
    232497, 111583, 104151, 104968, 41208, 54010, 222270, 64271, 222197, 23325, 32165, 55624,
    250425, 64253, 196592, 103412, 184605, 10293, 22577, 127435, 64741, 183174, 76283, 226104,
    131606, 119525, 82328, 203226, 23830, 56181, 75982, 154053, 38611, 300125, 215138, 76214,
    75827, 164676, 91848, 48379, 117824, 230645, 232979, 156143, 43070, 86325, 56105, 51125,
    232152, 23907, 11130, 226234, 173336, 41507, 265358, 81138, 65734, 101017, 130400, 65304,
    225870, 92144, 48524, 83507, 23786, 260752, 153597, 243479, 166200, 136992, 247177, 162761,
    318895, 37370, 226988, 316780, 43500, 165632, 93246, 161827, 270313, 39633, 78737, 85997,
    59094, 15142, 77913, 104519, 219622, 76363, 170410, 171037, 261818, 202465, 100283, 171042,
    42049, 340410, 165283, 101157, 98662, 35935, 144154, 209159, 65331, 2419, 260860, 146961,
    285159, 56863, 262156, 147136, 152914, 3536, 243494, 201628, 121082, 102652, 240872, 12491,
    144962, 90149, 12577, 198223, 156156, 36258, 24565, 262701, 306213, 177555, 225029, 58937,
    67986, 252941, 166855, 256928, 215596, 305912, 203819, 24764, 201577, 77051, 303657, 52143,
    323061, 67381, 41998, 148236, 39712, 201423, 24957, 57558, 4264, 284581, 3184, 145600, 215964,
    14187, 25084, 136686, 1498, 77232, 52822, 77259, 137653, 64897, 3315, 66509, 101486, 101003,
    303618, 78078, 153307, 195317, 251700, 144168, 65403, 201604, 76932, 102624, 247371, 215501,
    25289, 284413, 232620, 129984, 121515, 38836, 48558, 121153, 104884, 53399, 122069, 43517,
    177493, 67926, 83946, 49718, 154364, 195487, 13599, 13930, 78702, 68337, 112960, 13983,
    118951, 114951, 175865, 68424, 198090, 24930, 34431, 115601, 163661, 128658, 147754, 139008,
    139133, 309194, 115839, 261981, 353709, 259160, 353714, 339260, 118648, 167637, 227887,
    200474, 259343, 317578, 44738, 335617, 220613, 339367, 70885, 228052, 134368, 353739, 348493,
    272333, 353753, 233617, 45309, 353775, 6576, 276761, 324349, 249886, 206830, 283322, 341761,
    302780, 270685, 228471, 39825, 353779, 244959, 228523, 220855, 322477, 196332, 290532, 341848,
    353801, 263052, 168477, 262619, 251392, 174668, 72567, 150427, 184075, 276165, 234052, 353810,
    345278, 30726, 162250, 326872, 154977, 278260, 8433, 254961, 187608, 218235, 19814, 276027,
    26891, 347564, 189716, 73487, 335946, 206601, 221148, 61698, 305992, 131558, 169261, 332521,
    169388, 151112, 20433, 180346, 126213, 126237, 338432, 196122, 74912, 203405, 313318, 319903,
    294721, 281660, 188499, 136084, 75322, 109451, 176258, 195244, 346652, 353839]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [37182, 82017, 127022, 40847, 29873, 63160, 75493, 103805, 158848, 54810, 50742, 99537, 55098,
    54866, 50793, 22773, 86277, 52732, 27945, 236165, 9644, 49881, 75579, 22706, 49515, 27724,
    153260, 214808, 48474, 155522, 257839, 1544, 27885, 215126, 22982, 29828, 38330, 83319,
    127322, 51658, 76323, 55746, 102537, 88695, 35550, 203206, 1329, 129453, 38484, 55736, 10173,
    55793, 64628, 104552, 159090, 98651, 58072, 9498, 155258, 40406, 55710, 120533, 101428, 89397,
    215169, 155467, 127419, 38750, 30161, 2144, 266027, 55771, 55878, 112087, 109739, 111149,
    131688, 251117, 137968, 78013, 131940, 243773, 173410, 42183, 29049, 118056, 122103, 15292,
    92984, 77038, 258776, 201383, 243400, 132558, 287369, 105811, 29374, 289225, 103645, 67521,
    52159, 293225, 324679, 87808, 353851, 323487, 305829, 72758, 183472, 295979, 36858, 158570,
    125643, 325091, 288961, 26961, 187872, 126059, 246158, 345571, 53909, 188568]
private theorem eq4 : m3 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [235629, 30934, 34162, 127022, 37825, 63092, 40847, 9189, 91384, 119877, 40885, 119832, 34197,
    23003, 164293, 63137, 9328, 29873, 29828, 50906, 104163, 232483, 50742, 27681, 83095, 55098,
    54866, 22706, 83736, 27503, 104237, 85307, 82059, 236165, 120206, 75579, 99545, 49515, 63425,
    100249, 49881, 243051, 111545, 9917, 9644, 35551, 51056, 86879, 1099, 35640, 242811, 127341,
    10009, 64628, 275100, 76656, 131688, 262130, 27724, 146382, 203206, 1337, 89909, 100813,
    129453, 56204, 24283, 101428, 27847, 38750, 63982, 30161, 2144, 266027, 35576, 102536, 64921,
    161103, 131940, 185931, 138463, 258776, 51552, 243820, 287369, 120541, 10241, 231692, 52991,
    10533, 215126, 82552, 98651, 14198, 134161, 220018, 2507, 224868, 38631, 266078, 76975,
    190217, 175696, 267460, 98897, 13458, 90265, 210876, 36404, 309715, 13784, 35041, 68863,
    289225, 160970, 353865, 353884, 233534, 26306, 353901, 306583, 345141, 290610, 172067, 288139,
    341326, 278802, 158151, 264383, 183472, 33143, 246634]
private theorem eq5 : m3 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [37182, 82017, 235629, 127022, 30934, 91384, 40847, 63092, 119832, 63137, 50793, 50906, 103805,
    27503, 232483, 52732, 104163, 9328, 22706, 55098, 236165, 9644, 49881, 10634, 99537, 153260,
    1544, 83736, 48474, 275100, 155522, 22413, 64628, 131688, 83319, 82059, 9692, 203206, 127542,
    265803, 129453, 56204, 55736, 52991, 247043, 220073, 86085, 175696, 132558, 287369, 9498,
    10009, 40406, 1337, 120541, 24283, 1588, 77198, 215169, 27847, 159014, 127419, 10173, 27885,
    109646, 30161, 55847, 143113, 55771, 111149, 1521, 10533, 98651, 131940, 42175, 173428, 42183,
    190217, 29049, 122103, 138463, 258776, 211334, 177079, 253102, 263462, 289225, 219918, 204297,
    172956, 213039, 36858, 282681, 269274, 33143, 325091, 246158, 353912]
private theorem eq6 : m3 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [34162, 30934, 54814, 37825, 63092, 91370, 22396, 232483, 75493, 119877, 40885, 63137, 29873,
    34197, 158848, 50742, 27681, 27945, 22551, 29828, 85307, 99545, 83095, 270121, 54866, 109529,
    203551, 236165, 104552, 27503, 214808, 127322, 181297, 120206, 75579, 49515, 104237, 236697,
    102536, 83404, 155522, 75687, 49487, 63425, 214952, 27724, 9644, 1329, 55878, 173183, 22773,
    242811, 127341, 100813, 55793, 56021, 131688, 33702, 159090, 175696, 51552, 101849, 9964,
    1378, 56204, 101428, 215169, 55736, 155467, 10241, 251610, 2144, 266027, 265291, 215126,
    137639, 137968, 134161, 183583, 232018, 58072, 98897, 12649, 324679, 155258, 260705, 55710,
    1588, 27847, 10173, 131123, 52991, 164731, 109739, 89610, 270154, 251117, 82552, 11530,
    156090, 261834, 144866, 272838, 224868, 38631, 28526, 76975, 24449, 29049, 105029, 84156,
    153002, 122103, 106024, 77038, 128385, 66913, 202529, 106316, 171648, 68863, 39659, 29374,
    263012, 161341, 289225, 160970, 106852, 353927, 273404, 244605, 353851, 247808, 59287, 340523,
    353901, 343295, 337177, 193970, 46185, 81870, 158151, 72758, 61369, 295979, 36858, 353946,
    353955, 280984, 26961, 290120]
private theorem eq7 : m3 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [21, 261390, 75405, 63092, 30934, 257012, 22365, 37829, 27503, 80239, 54905, 91384, 22466,
    119877, 232483, 90931, 9492, 100632, 119832, 75579, 63137, 50906, 251517, 235651, 104163,
    22450, 63411, 9357, 37323, 22750, 9328, 226020, 63714, 85316, 164293, 242811, 144838, 231397,
    54954, 109529, 176291, 9839, 9844, 99545, 22577, 53937, 270121, 22506, 50233, 27681, 22820,
    111545, 55098, 9917, 27724, 127683, 64224, 173183, 76660, 35551, 243051, 215026, 301651, 794,
    146382, 1480, 76368, 49881, 75982, 89089, 241157, 35516, 56204, 27847, 104968, 51056, 35640,
    76190, 33702, 10533, 85360, 10009, 101096, 55604, 215138, 86879, 23885, 117989, 23146, 225915,
    54016, 120206, 211756, 243084, 127542, 24298, 236697, 127435, 120436, 76214, 55635, 249239,
    120428, 1099, 41208, 64045, 76816, 183172, 250425, 12158, 162410, 225029, 123069, 25813,
    177412, 13930, 287369, 80549, 80305, 260705, 265803, 56105, 127982, 101428, 76784, 111583,
    38728, 56021, 163081, 143113, 11105, 10046, 23293, 236601, 104790, 251117, 92655, 33907,
    25133, 161103, 89761, 34372, 23642, 2376, 262130, 134161, 247341, 163325, 121328, 224868,
    221822, 23786, 186142, 185925, 57800, 203675, 224454, 223644, 165560, 262701, 90265, 210861,
    13576, 243820, 87317, 225164, 155973, 240438, 270313, 201577, 271231, 252373, 35041, 68863,
    145600, 43080, 51125, 86835, 111123, 23470, 35576, 55845, 102536, 34933, 86990, 111254, 77259,
    261818, 155653, 242228, 11530, 93588, 147222, 247288, 35935, 225728, 15167, 143183, 209159,
    14198, 65331, 128055, 247088, 247344, 2507, 147272, 162537, 65403, 236583, 48524, 66583,
    11872, 175696, 121153, 296889, 147357, 25384, 106168, 197898, 177493, 267617, 57480, 171380,
    166855, 210876, 51552, 112821, 68745, 176627, 132111, 148144, 84302, 24093, 14800, 43629,
    87578, 118363, 3060, 87586, 173890, 309715, 13784, 215596, 175628, 176656, 336175, 323395,
    285200, 78702, 225185, 123284, 52143, 68351, 253384, 118951, 148236, 39712, 4266, 153978,
    15142, 115601, 287450, 336200, 353714, 227511, 353971, 307779, 331331, 339288, 107565, 268027,
    118648, 291454, 314684, 353999, 200474, 312344, 283322, 301759, 323301, 316451, 262443,
    123822, 320045, 354010, 217323, 193621, 323674, 228471, 354027, 349527, 132827, 72242, 288139,
    168220, 232289, 248054, 311229, 214190, 298580, 140842, 150619, 19055, 264383, 183472, 278260,
    335358, 29596, 19563, 288334, 187595, 187608, 286306, 150929, 49193, 97017, 50052, 33143,
    125813, 354047, 354051, 47293, 151064, 321887, 352448, 277810, 338030, 265134]
private theorem eq8 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [54775, 29828, 235629, 55, 9189, 242793, 34162, 48271, 63367, 127022, 29873, 40847, 50786,
    197620, 119525, 127047, 22525, 222197, 131688, 10512, 122751, 214796, 111643, 183241, 173113,
    129453, 215169, 1521, 263227, 131606, 161827, 305912, 49515, 22914, 82059, 382, 225843, 55624,
    41263, 155495, 215126, 130400, 87029, 131940, 164943, 56863, 67874, 106316, 256928, 303657,
    228523, 353801, 345278, 26891, 73487, 313318]
private theorem eq9 : m8 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9069]
private theorem eq10 : m8 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -7, -7) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9069]
private theorem eq11 : m8 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -5, -7) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [37173, 80210, 80199, 29828, 91370, 34162, 29873, 54814, 9138, 48271, 50717, 50786, 197620, 55,
    40885, 258487, 315, 50742, 49515, 75999, 382, 173113, 197269, 56863, 219840, 9321, 81029,
    215169, 34268, 55770, 164943, 121533, 29096, 202529, 106316, 66190, 32453, 219868, 128537,
    67123, 78600, 305912, 13943, 354077, 334130, 96967, 310313, 73487, 223352, 260644, 219144]
private theorem eq12 : m8 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -7, -5) (0, 1, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [9069]
private theorem eq13 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, -1, -3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [54775, 55, 75405, 29828, 63092, 34162, 37829, 30934, 54814, 242793, 91370, 90931, 232483,
    134117, 50786, 119877, 85307, 63137, 40885, 50906, 22525, 29873, 75606, 158848, 22806, 27681,
    54930, 83095, 48271, 99545, 23003, 50742, 23098, 75658, 9321, 75687, 231399, 109529, 127322,
    22914, 86261, 49515, 232497, 55001, 111545, 63411, 22820, 270121, 236165, 104151, 173113,
    9839, 22450, 22577, 49487, 22750, 37323, 197572, 197620, 127341, 242811, 158957, 214952,
    85316, 382, 9917, 9644, 236697, 127435, 75579, 63425, 35551, 27847, 64245, 222270, 27724,
    1378, 10241, 164676, 111583, 230645, 40928, 55710, 76214, 56021, 155182, 54954, 111643, 2144,
    102536, 83404, 173183, 120206, 82511, 33702, 109659, 146863, 100813, 81029, 11105, 64603,
    134161, 10009, 260705, 56204, 215169, 203226, 51125, 76784, 41208, 76816, 183172, 243051,
    215126, 144154, 127738, 102614, 162408, 48524, 231728, 215748, 263373, 185659, 316780, 243820,
    123069, 305912, 101849, 145600, 14187, 54534, 101428, 155467, 23470, 266027, 35576, 170502,
    1505, 109739, 1316, 89610, 173336, 137968, 11530, 114224, 34372, 209159, 83498, 56863, 11204,
    76975, 211781, 56609, 175696, 296889, 48714, 12513, 318895, 37370, 237306, 90149, 15265,
    138437, 106028, 105216, 98897, 77038, 156143, 163592, 51552, 309715, 215596, 270313, 271231,
    68289, 39633, 68863, 175865, 39712, 30557, 85997, 77827, 4264, 160970, 163661, 276471, 86325,
    1329, 160922, 64276, 34268, 55604, 232152, 23705, 23293, 1710, 77972, 251117, 261818, 137991,
    147070, 184674, 87142, 101001, 35935, 12158, 144866, 143183, 3393, 220018, 87029, 144168,
    272907, 163325, 147272, 162537, 272838, 153158, 38639, 303292, 185340, 121153, 112514, 92940,
    138463, 250922, 260883, 177493, 66913, 235829, 202529, 106316, 57488, 105535, 13784, 82674,
    203819, 201577, 78698, 171648, 252373, 249150, 68351, 156535, 114951, 39659, 29374, 148236,
    24930, 15142, 128658, 139008, 184290, 139123, 148462, 353927, 309194, 167054, 192773, 268027,
    44742, 247816, 17105, 26251, 204402, 344804, 95138, 268114, 155417, 353739, 348493, 59468,
    313998, 299766, 272323, 353901, 283322, 306583, 228300, 193621, 223464, 228471, 228523,
    340733, 341326, 232289, 354085, 214190, 158151, 174668, 72575, 33007, 293394, 310130, 353808,
    354104, 264383, 158508, 295979, 187608, 47023, 347564, 189722, 73487, 354051, 169261, 151112,
    199314, 246224, 317241, 208946, 313318, 269799, 293054, 126767, 117671]
private theorem eq14 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, -3, -1) (0, 1, 1) c14
  = m14 := by decide +kernel
private noncomputable def c15 : List Nat :=
  [257012, 22365, 9138, 63117, 52746, 91442, 100703, 230812, 9397, 155095, 22551, 75493, 9328,
    63390, 129926, 104552, 155522, 169987, 181297, 103412, 206055, 251610, 41142, 76033, 129467,
    55770, 55878, 164616, 184605, 93628, 232018, 222391, 13815, 22781, 183522, 56053, 23397,
    56181, 226104, 133979, 86924, 11442, 270154, 1791, 261834, 260860, 1983, 65403, 28526, 24449,
    84156, 162761, 284325, 122069, 190149, 15292, 240425, 13983, 118951, 133839, 57558, 289225,
    57623, 200474, 113308, 340523, 17337, 233617, 341761, 343295, 200513, 72758, 200603, 61369,
    278260, 218235, 19814, 353955, 290120, 62333, 347944]
private theorem eq15 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -5, -1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [37173, 82022, 261390, 22365, 9138, 91442, 119832, 52746, 54905, 226094, 100703, 23020, 145500,
    215026, 9328, 103785, 120093, 146382, 51056, 76033, 104552, 76660, 10533, 210876, 9472,
    206055, 164293, 243084, 104535, 163081, 55770, 10046, 275100, 35640, 144129, 86924, 114183,
    33907, 165283, 65403, 28526, 24449, 52814, 240879, 223644, 284325, 222391, 163504, 77520,
    121650, 25631, 240425, 36404, 87317, 52143, 35041, 118951, 184313, 210772, 331937, 200474,
    113308, 200603]
private theorem eq16 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -7, -3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [257012, 22365, 9138, 52746, 9357, 214796, 27503, 119832, 55098, 230812, 104163, 226094, 9328,
    51056, 307412, 169987, 50986, 196592, 146382, 215026, 49881, 103412, 102391, 55624, 120436,
    76660, 128037, 163504, 164293, 48379, 163081, 55878, 56053, 35640, 10512, 10533, 25133, 93628,
    247344, 258776, 120541, 104968, 56181, 1521, 154053, 275100, 131606, 104790, 247288, 165283,
    130400, 14198, 65403, 28526, 147798, 128239, 222391, 12577, 258694, 262701, 210876, 24764,
    77051, 52143, 35041, 118951, 289225, 200474, 312344, 301759, 288139, 353801, 182515, 354120,
    72758, 345278, 278260, 319903]
private theorem eq17 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -5, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [37173, 82022, 22365, 63117, 9138, 52746, 91442, 22382, 100703, 23020, 101072, 257012, 75493,
    104163, 50986, 103785, 146382, 184812, 104552, 9492, 51056, 221459, 76033, 104535, 55770,
    164616, 35640, 41142, 13815, 9397, 206055, 1588, 50947, 55878, 91733, 144129, 133979, 28787,
    270154, 33907, 28526, 24449, 240879, 147509, 284325, 34983, 25478, 122068, 122102, 222391,
    290814, 25631, 258694, 240425, 177084, 57554, 4827, 57623, 210772, 113308, 345278, 200603,
    290120, 62333, 347944, 29775, 209070]
private theorem eq18 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -7, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [37182, 22267, 75414, 230812, 49470, 214796, 50725, 103805, 80238, 134802, 22413, 75493, 31572,
    169987, 34197, 100658, 83127, 222128, 242793, 29955, 137149, 242780, 164333, 31046, 50793,
    50906, 50226, 382, 206055, 63411, 75637, 27756, 86257, 9498, 206925, 232515, 230825, 184822,
    63707, 9651, 55005, 111643, 49531, 164437, 153260, 215026, 203206, 103818, 158929, 83187,
    271079, 297365, 48181, 111851, 100738, 22928, 64350, 48474, 49881, 91064, 56105, 27885,
    237730, 249268, 86045, 197387, 161044, 206018, 23325, 22982, 342886, 88936, 56181, 76283,
    260747, 64642, 30161, 30188, 160504, 55658, 1498, 111149, 82233, 252626, 257548, 76518,
    120735, 53992, 38484, 1588, 10277, 129453, 1209, 222224, 23379, 64628, 64741, 101115, 76363,
    40406, 232152, 80387, 159014, 127417, 55624, 249216, 219622, 1272, 1544, 27737, 23855, 91900,
    100872, 77198, 55771, 290412, 11647, 77367, 266078, 120713, 56450, 166200, 183601, 202580,
    252748, 263342, 127653, 36008, 89909, 11164, 183039, 271285, 42049, 67631, 266307, 302556,
    171217, 39219, 200898, 25289, 258895, 56883, 137525, 151968, 260752, 188812, 137765, 224422,
    57027, 165447, 236226, 185308, 127782, 252846, 77417, 11268, 121526, 183544, 43233, 130035,
    121215, 129632, 240872, 12027, 99951, 64003, 1004, 39147, 103991, 156550, 226234, 243242,
    48502, 93501, 100283, 64865, 197282, 99969, 325880, 92621, 247272, 154249, 238193, 340402,
    165293, 66509, 163445, 65403, 131940, 76932, 92144, 40444, 243479, 76971, 185295, 11872,
    215352, 99653, 262327, 185947, 210035, 171296, 67640, 128232, 258765, 147362, 222400, 36279,
    77545, 324451, 106193, 52622, 67926, 83946, 201381, 52028, 225029, 49718, 216053, 68045,
    161827, 256928, 249132, 68268, 13842, 156649, 263443, 284865, 38118, 77713, 132558, 195393,
    78702, 68318, 105811, 68424, 310539, 198090, 67425, 57558, 284581, 43046, 201738, 213736,
    137653, 11481, 165247, 3315, 78013, 102624, 103863, 102652, 220150, 162761, 237306, 330888,
    122090, 122103, 12577, 147385, 14341, 114493, 176857, 274510, 211334, 90255, 30465, 54143,
    235821, 195375, 138229, 58924, 225126, 88758, 42547, 271204, 210868, 68625, 14780, 68695,
    84302, 214439, 253426, 105583, 4140, 114770, 161823, 53235, 48871, 145045, 215596, 12792,
    114813, 200957, 156436, 176681, 275375, 211622, 77051, 66352, 263462, 115533, 237694, 119286,
    99038, 29393, 290419, 77076, 202642, 185837, 93448, 67521, 52159, 25985, 14144, 89944, 309555,
    13126, 12566, 115100, 224890, 67792, 58868, 58449, 262701, 171345, 132431, 41783, 90265,
    68743, 166399, 191977, 68757, 68778, 253279, 118319, 253289, 88552, 224208, 136289, 253330,
    115357, 144411, 220269, 68186, 4189, 13756, 122534, 101364, 93281, 123232, 331889, 13922,
    162575, 34431, 94118, 211956, 192400, 242388, 192436, 319183, 184290, 164097, 253499, 139025,
    260948, 139133, 139170, 69248, 241074, 285388, 313809, 207695, 216457, 353709, 244250, 118548,
    336200, 201790, 237426, 299576, 238612, 319335, 198554, 346579, 330486, 212259, 331001,
    227627, 331331, 320788, 36581, 16823, 248821, 227721, 189318, 113957, 225258, 336227, 354134,
    70453, 167637, 44539, 326615, 273349, 99834, 139852, 268063, 182230, 44616, 178603, 256513,
    157217, 295447, 273425, 32806, 354150, 354077, 274797, 333060, 53625, 94841, 186710, 259352,
    178615, 335617, 17103, 94883, 178649, 331315, 117021, 70726, 295803, 152522, 194106, 335761,
    150425, 153520, 8160, 19090, 288213, 19140, 345278, 217984, 30726, 141211, 53704, 335818,
    96723, 19234]
private theorem eq19c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [264407, 279344, 303008, 203007, 141260, 46644, 289991, 324745, 8421, 201984, 46673, 8433,
    332718, 168826, 332726, 135758, 125386, 161211, 179800, 258473, 260107, 125411, 8539, 229033,
    130747, 339527, 91324, 150800, 229106, 39967, 96953, 290051, 282681, 79809, 245804, 269274,
    19864, 325091, 312844, 354170, 296016, 325127, 152682, 248410, 47174, 73531, 206601, 281045,
    229233, 323570, 187794, 61775, 206674, 97300, 20206, 290129, 47300, 296071, 218560, 221213,
    332521, 29642, 97375, 296081, 314293, 187872, 205240, 8962, 36902, 354180, 73865, 306964,
    300233, 327821, 223234, 354202, 277711, 319750, 20433, 240966, 229449, 338432, 50094, 347885,
    335421, 224290, 338521, 287071, 62619, 194743, 354214, 30804, 246429, 301478, 199618, 278346,
    354229, 296289, 199640, 336019, 50540, 194784, 97856, 74563, 260508, 267296, 205526, 301913,
    108735, 250188, 318643, 353227, 316695, 210994, 102114, 180720, 21334, 197200, 304842, 339051,
    354255, 37537, 142431, 142435, 292889, 310705, 293533, 342674, 111004, 354267, 354280, 307222,
    21783, 248562, 196122, 169602, 255906, 256015, 312612, 21903, 338588, 277938, 169842, 335171,
    109339, 281629, 293094, 221338, 229900, 142943, 348512, 117725, 126955, 103361, 270915, 22171,
    103750, 328537]
private theorem eq19c450 : m19c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat := [9069]
private theorem eq20 : m19 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [9069]
private theorem eq21 : m19 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, 1, -3) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [9069]
private theorem eq22 : m19 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, 3, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [9069]
private theorem eq23 : m19 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, 1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [29828, 75405, 230812, 75422, 37825, 54810, 90931, 29873, 75579, 75493, 22525, 158848, 82149,
    49513, 31574, 75687, 146655, 49487, 242793, 134117, 50762, 50742, 99537, 22781, 27756, 55001,
    51077, 52532, 9397, 35516, 127322, 206055, 38366, 285105, 536, 27724, 41034, 256236, 48300,
    257839, 671, 88665, 175642, 38386, 242976, 158981, 321808, 181297, 127341, 120043, 91550,
    111643, 164437, 160478, 100835, 100767, 56078, 63483, 111102, 9659, 35550, 136622, 1209,
    170502, 164731, 235674, 55710, 55964, 63999, 120069, 242886, 9644, 164676, 241187, 260705,
    27737, 215169, 11105, 55878, 131716, 28712, 64528, 83404, 146846, 326492, 203226, 155467,
    251610, 114345, 23470, 41208, 120180, 163309, 232573, 265291, 258535, 91832, 10813, 104313,
    76275, 76476, 297609, 163439, 275758, 10728, 34316, 170201, 10507, 99923, 112014, 317409,
    197269, 215126, 54534, 240881, 38484, 1588, 81029, 117864, 844, 901, 921, 794, 11005, 730,
    64253, 10176, 91848, 197406, 211743, 40471, 40420, 316177, 155258, 104519, 266027, 164616,
    184605, 100856, 129467, 2144, 143183, 144154, 144168, 66554, 261716, 201606, 243773, 2604,
    48540, 85938, 134234, 183217, 121082, 211789, 114252, 11991, 127659, 137991, 336151, 51387,
    156090, 80868, 2334, 80889, 98670, 101003, 155232, 134208, 53283, 120891, 134161, 57671,
    236220, 159213, 91038, 163133, 272838, 76708, 155188, 172867, 48524, 303292, 173410, 267521,
    2646, 258891, 53365, 249088, 137750, 11753, 265386, 165447, 134956, 104671, 252351, 25334,
    121515, 11276, 78229, 109799, 315191, 121153, 35987, 183638, 48714, 89610, 196249, 65082,
    270154, 323550, 196198, 89733, 93523, 137968, 238185, 154249, 87389, 89651, 1791, 2365,
    147073, 236638, 260860, 224868, 65872, 78144, 266719, 57791, 166151, 28985, 120980, 50380,
    3536, 232018, 232620, 38667, 76985, 33947, 12421, 260868, 243199, 105142, 252995, 122880,
    189107, 198230, 176905, 177313, 138535, 235807, 311079, 88527, 58337, 122324, 67785, 276394,
    266825, 83725, 154201, 87085, 48751, 209312, 3877, 106316, 258836, 256944, 156436, 77730,
    105712, 48629, 68863, 42995, 3121, 25942, 30557, 183202, 251117, 252788, 135080, 30438, 53399,
    37370, 307530, 240373, 252363, 92940, 103581, 66659, 15292, 92963, 98895, 200225, 13318,
    138086, 77545, 192291, 119160, 227022, 112668, 153340, 39487, 43388, 4483, 128312, 198251,
    267502, 247582, 243377, 102479, 118270, 114555, 3764, 67894, 93899, 128460, 115308, 177555,
    41822, 41825, 93937, 148065, 263391, 51570, 147676, 303418, 52071, 198045, 24747, 122559,
    145045, 161827, 243400, 67252, 156416, 215928, 251816, 176702, 93344, 78737, 68351, 156535,
    248808, 183694, 24930, 34431, 57554, 132206, 99071, 25972, 118464, 77913, 145614, 215960,
    77322, 51467, 177241, 190149, 177284, 153184, 77038, 236270, 13351, 66781, 33998, 256309,
    58220, 14451, 43465, 138556, 58829, 312674, 176947, 287313, 90255, 297643, 42535, 313351,
    243901, 132091, 211898, 201699, 226631, 129649, 52850, 68734, 253291, 170784, 24703, 42726,
    154398, 207519, 191743, 114758, 4193, 78600, 266987, 13815, 132559, 290923, 333547, 3092,
    137012, 67368, 133805, 90363, 57523, 206409, 323061, 221510, 41998, 3184, 165124, 58713,
    92894, 161673, 305288, 152939, 43343, 39447, 66856, 267399, 233004, 216157, 191374, 128385,
    165598, 260940, 112839, 253303, 219868, 25761, 278598, 175628, 67203, 177468, 161341, 132161,
    66458, 138981, 192400, 207526, 242388, 207574, 222648, 164097, 69036, 339133, 347997, 139133]
private theorem eq24c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [354292, 148462, 353927, 318530, 317480, 311958, 4859, 267672, 159896, 78966, 99129, 212020,
    212040, 261544, 354316, 300699, 99161, 161374, 178008, 342055, 329211, 69712, 265503, 233300,
    259160, 148716, 271431, 175903, 192824, 182101, 252481, 154670, 349141, 267925, 333845,
    339274, 211701, 167432, 193070, 208170, 266454, 167575, 44531, 333483, 149287, 113255, 272667,
    353999, 174324, 273404, 79110, 227887, 149403, 329408, 99844, 275998, 273456, 44738, 323487,
    17120, 70726, 309874, 5957, 297233, 167837, 298125, 184002, 157319, 344074, 186814, 291505,
    17233, 244674, 354334, 143467, 178713, 336525, 256562, 206303, 340523, 162940, 155417, 32924,
    59442, 348493, 178794, 17494, 320015, 132682, 208291, 228083, 6182, 146115, 283213, 146143,
    347253, 354336, 99283, 196652, 133861, 209883, 305367, 266210, 71418, 261572, 310566, 312311,
    330603, 354365, 228210, 272323, 306537, 256635, 29515, 353775, 349011, 344436, 283322, 341761,
    230180, 320027, 325720, 354375, 312722, 157602, 343177, 308820, 337744, 287895, 354388,
    230220, 228357, 334867, 45581, 7061, 128846, 299882, 273660, 354407, 280525, 254402, 300492,
    145112, 301777, 270719, 280604, 172140, 134727, 284285, 140621, 290512, 132865, 157943,
    124233, 256693, 45870, 337177, 272750, 168224, 328905, 18137, 309160, 145658, 145436, 228605,
    298499, 212754, 46077, 140803, 343016, 84879, 323365, 212798, 248111, 245267, 354430, 217842,
    174668, 312395, 72575, 339464, 271844, 283597, 354440, 158163, 200513, 330681, 334504, 264339,
    140925, 354450, 319554, 185017, 184462, 273901, 179372, 292184, 334538, 150472, 104090,
    158275, 124915, 232125, 96276, 314191, 242190, 146552, 354473, 354486, 7886, 158375, 150563,
    354506, 7914, 346748, 325039, 223097, 354512, 324370, 306126, 354538, 218009, 241863, 283813,
    284737, 61369, 61394, 141211, 282162, 154977, 199115, 282193, 8287, 264469, 46630, 335828,
    330036, 295979, 264494, 279505, 278302, 201988, 61508, 46673, 313121, 19415, 53715, 26820,
    229033, 344896, 230348, 130745, 34673, 153232, 294493, 221112, 261152, 325600, 354553, 288334,
    264590, 182632, 248355, 283998, 125585, 141467, 254961, 353946, 175524, 218235, 316868,
    187622, 354565, 174880, 141511, 97017, 292446, 30759, 19814, 354583, 301321, 19840, 347564,
    176104, 264713, 191004, 280984, 337941, 335946, 218352, 354600, 125887, 354609, 353598,
    136431, 34720, 30799, 61737, 353342, 349727, 293490, 331290, 88117, 169253, 290120, 255202,
    354630, 61976, 151104, 234356, 73776, 73806, 354651, 274862, 189770, 300233, 320074, 304694,
    344262, 196515, 205328, 299095, 277710, 330104, 300071, 62333, 213312, 20571, 286548, 324855,
    20759, 342215, 234510, 213335, 62471, 20784, 250138, 180632, 292800, 108575, 354664, 169516,
    135892, 354677, 21209, 208864, 119674, 85106, 354690, 317349, 205526, 344690, 176191, 342786,
    353227, 311415, 97904, 53887, 354704, 133928, 229667, 354255, 332530, 136858, 288835, 341433,
    353651, 21634, 21654, 194849, 354729, 181053, 255774, 354738, 345571, 246664, 208946, 142655,
    265112, 255869, 246696, 334283, 333309, 319903, 299330, 353692, 169770, 202141, 98153, 354762,
    169833, 318862, 30909, 335160, 126781, 262964, 21977, 126847, 126953, 188568, 169924, 30916,
    353839]
private theorem eq24c450 : m24c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1,
  1) c24c450 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  (c24c0 ++ c24c450) = m24 := (fastChain eq24c0 eq24c450)
private noncomputable def c25 : List Nat :=
  [88360, 221770, 27434, 257012, 9088, 22396, 63117, 75449, 127056, 9141, 102364, 98406, 249172,
    22413, 170066, 136880, 98429, 113, 34197, 54955, 214808, 85353, 129397, 118890, 54934, 75721,
    9498, 232513, 82222, 34760, 246958, 225999, 104122, 242816, 170030, 129926, 37654, 229977,
    9479, 9524, 109529, 338649, 296673, 158964, 153116, 100820, 75999, 242901, 91442, 196956,
    267327, 249198, 88420, 104552, 181283, 235741, 232497, 214894, 63672, 63751, 222024, 250425,
    91065, 257841, 267254, 63919, 85899, 55771, 28076, 34904, 114119, 338656, 252291, 104914,
    10241, 226160, 803, 196606, 137265, 64100, 162696, 243088, 99993, 136631, 51658, 80403, 38705,
    171016, 48474, 263228, 214088, 41167, 152045, 209238, 54639, 76544, 160938, 55604, 222221,
    56006, 51176, 82363, 232587, 1880, 25320, 3857, 89835, 76767, 89909, 3223, 89337, 10271, 1418,
    28401, 55662, 28781, 309677, 159189, 247320, 98682, 171183, 155754, 185295, 83831, 57132,
    112177, 36211, 207413, 242718, 101726, 215798, 88707, 306013, 177517, 130087, 159556, 262343,
    243726, 66303, 305912, 290982, 82326, 63873, 77171, 127435, 56675, 1505, 30055, 23686, 164740,
    112087, 41412, 190079, 261818, 173328, 209217, 65125, 2250, 159090, 166700, 312668, 35935,
    210111, 28012, 209159, 56324, 299550, 206382, 220150, 250492, 203749, 144518, 226812, 156122,
    247498, 198209, 248965, 122938, 186025, 176573, 138498, 308855, 57328, 186040, 42502, 258656,
    57412, 32417, 177344, 148016, 43500, 184241, 119193, 83946, 271204, 42600, 135293, 216205,
    28623, 119773, 53496, 147396, 42782, 226643, 29259, 92431, 94015, 24769, 285201, 334338,
    251859, 319197, 197585, 69426, 263548, 223812, 340493, 322043, 345813, 5188, 314665, 44374,
    327267, 287576, 227531, 227674, 307793, 116801, 110700, 333938, 59287, 351893, 182367, 238912,
    264218, 354772, 268276, 45106, 87963, 354796, 321869, 276826, 324943, 160194, 208624, 326099,
    197371, 274952, 354802, 337599, 228539, 320985, 324530, 288145, 191067, 252505, 199402,
    205427, 318064, 279211, 62617, 50107, 246462, 21238, 111788, 169541, 319130, 264915, 85185,
    319855, 338568]
private theorem eq25 : m24 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, -1, 3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [9069]
private theorem eq26 : m25 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -1, 7) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9069]
private theorem eq27 : m25 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -3, 5) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [9069]
private theorem eq28 : m25 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -1, 5) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [30929, 40264, 55, 37300, 119925, 75855, 22429, 257560, 163068, 215052, 164269, 145402, 91408,
    146717, 146749, 22822, 75768, 1551, 147357, 27482, 213, 22577, 63390, 55074, 203615, 131781,
    155063, 185351, 63325, 85360, 54037, 76333, 160543, 232152, 100905, 55544, 28797, 11492,
    90126, 54383, 31125, 158920, 100937, 160922, 202457, 55463, 86924, 342881, 103903, 87058,
    129620, 12577, 43801, 260770, 235085, 333734, 83930, 171436, 249312, 77626, 34020, 287207,
    321500, 259214, 228205, 174548, 74260, 338526, 142301, 308491]
private theorem eq29 : m25 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -3, 7) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [88362, 257012, 63092, 9083, 55, 219397, 22396, 54841, 63117, 75449, 127052, 22382, 37300,
    34162, 75606, 63139, 22429, 104163, 91442, 235478, 232483, 40885, 83095, 75599, 100703, 22822,
    63390, 54954, 9210, 40928, 54930, 129397, 119877, 34781, 63411, 219496, 9839, 226019, 235651,
    50786, 55074, 31106, 102384, 48271, 85360, 382, 214950, 22577, 203551, 197572, 170014, 80360,
    56021, 109529, 22551, 75861, 55770, 222270, 53923, 226160, 100872, 23397, 257841, 64603,
    41167, 270121, 34268, 171001, 10241, 1435, 50947, 111123, 23889, 83451, 91748, 102215, 80526,
    104151, 22914, 22750, 100813, 1378, 77950, 222024, 51125, 104552, 221459, 191293, 86924,
    146863, 41169, 11530, 170577, 121457, 127435, 55845, 114089, 811, 28781, 173183, 234851,
    42049, 210111, 144866, 102614, 87029, 25179, 64982, 114321, 57132, 222391, 42502, 232497,
    85860, 55604, 1272, 232152, 202457, 1505, 262541, 91733, 52967, 263228, 11442, 28797, 261818,
    65125, 2250, 114224, 35935, 242012, 209159, 210064, 256268, 12289, 76915, 11244, 165461,
    81300, 84156, 284325, 250492, 263373, 51951, 281795, 186044, 291019, 176928, 106573, 177084,
    215596, 89835, 320260, 13987, 171727, 39659, 310539, 29374, 263012, 99793, 1329, 80305,
    160922, 39147, 28401, 76033, 183174, 210057, 261834, 90025, 25184, 2481, 248783, 38001,
    173831, 341800, 325561, 185600, 184161, 132351, 90149, 247498, 206442, 115133, 300131, 316780,
    230065, 226897, 14503, 4500, 93138, 110142, 313047, 57357, 216176, 87513, 58384, 138602,
    215824, 224097, 66913, 42600, 165714, 78427, 130372, 53465, 66190, 115339, 128537, 68173,
    290965, 67232, 123108, 113893, 242045, 114831, 317310, 68289, 110319, 173306, 175865, 198090,
    67415, 130571, 38210, 85997, 15150, 176734, 57623, 209388, 14191, 139008, 344296, 160779,
    78834, 69084, 69169, 139170, 329366, 237768, 171911, 193031, 339344, 94879, 247808, 113308,
    354823, 59287, 302642, 79279, 82872, 214515, 343134, 154772, 353901, 312344, 30595, 71722,
    157689, 324981, 208624, 326099, 220808, 39820, 220830, 124060, 343295, 341326, 354085, 7494,
    60130, 314142, 229362, 348953, 318064, 21463, 354832, 109046, 276241, 74971, 181258, 246793,
    126729, 281650, 37146, 48088, 347960, 219389]
private theorem eq30 : m24 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [221770, 54775, 127056, 9112, 27434, 83127, 113, 34197, 242901, 98406, 229977, 27564, 119906,
    170066, 169987, 242816, 9492, 271079, 214808, 129926, 34276, 52557, 75721, 9479, 38705, 30055,
    31621, 136631, 77171, 10267, 112087, 196606, 185187, 209217, 92698, 289138, 137815, 122088,
    156122, 186025, 238117, 24769, 166486, 342097, 339367, 281842, 149766, 182923]
private theorem eq31 : m30 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [37173, 30934, 246894, 54775, 52952, 50696, 52746, 23020, 358, 274767, 23502, 50906, 9138,
    184812, 104535, 27681, 9492, 37323, 75658, 111545, 103818, 9621, 55289, 91900, 98489, 91513,
    52557, 75721, 136631, 64276, 27847, 23817, 35576, 30055, 77972, 64879, 137815, 175696, 25478,
    25492, 215748, 290814, 25631, 163592, 37725, 247595, 211084, 258694, 240425, 210772, 323018,
    143912]
private theorem eq32 : m30 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54775, 9112, 246894, 52952, 50696, 34197, 169987, 358, 29929, 27564, 37323, 111545, 127308,
    91900, 27681, 236697, 52557, 242681, 103818, 184812, 80284, 129926, 75721, 75658, 27847,
    99664, 240425, 9621, 64276, 77171, 160942, 23817, 230645, 77972, 64879, 92678, 293951, 92692,
    220018, 38836, 137815, 175696, 122088, 92984, 163592, 181556, 144919, 3645, 37725, 211084,
    238117, 52622, 165627, 192188, 24769, 186071, 263443, 201577, 165051, 331889, 251093, 78773,
    339367, 17337, 354852, 287827, 149766, 246153, 335989, 74259, 143912, 321782]
private theorem eq33 : m30 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [37173, 21, 221770, 27434, 113, 98406, 23020, 9088, 249198, 9492, 37323, 215075, 119998, 242816,
    100937, 22894, 104535, 9138, 27681, 9479, 64276, 77171, 136209, 35576, 153572, 30055, 854,
    185187, 186025, 14589, 333734, 247589, 238117, 240425, 223733, 201577, 221622, 197200, 221283]
private theorem eq34 : m30 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [88362, 54775, 9112, 261385, 55, 63117, 75449, 37300, 75520, 63160, 22429, 48181, 40885, 52952,
    9210, 63386, 169987, 214808, 52732, 34197, 38330, 48271, 91426, 40928, 129926, 86277, 55135,
    22551, 219497, 52557, 104151, 203551, 34781, 109613, 9821, 158964, 170014, 63411, 9498, 75721,
    242696, 22914, 382, 56053, 86676, 196606, 222270, 257841, 226104, 76214, 104552, 102215,
    271079, 64003, 63919, 854, 224959, 34276, 32165, 51125, 100820, 23889, 114089, 250425, 811,
    114104, 50967, 91748, 9627, 1004, 160506, 1505, 127460, 309298, 160938, 55624, 10173, 232152,
    100872, 64186, 54010, 173336, 42049, 86325, 85860, 89312, 77950, 89337, 10267, 27885, 222221,
    171016, 55639, 117880, 109739, 56177, 159090, 92686, 184191, 87029, 146961, 243354, 4651,
    113893, 112233, 77171, 127435, 1435, 88936, 262531, 112102, 261818, 65092, 232587, 92600,
    154239, 114224, 207086, 171086, 210111, 303618, 159189, 78064, 247320, 261270, 209159, 171137,
    256268, 183273, 247156, 38832, 129620, 84156, 137815, 341800, 36012, 122088, 58072, 242337,
    66761, 143355, 93138, 176928, 83946, 130087, 3908, 215596, 305912, 12832, 25878, 77051,
    310539, 29374, 128628, 324679, 106852, 82328, 136686, 112087, 41420, 64784, 77232, 64879,
    35935, 11612, 90025, 2565, 272352, 48558, 318895, 90149, 144518, 263268, 226988, 92984,
    130506, 198223, 156143, 144919, 316780, 207439, 177300, 85480, 196230, 222572, 232844, 291019,
    106116, 78344, 78369, 262585, 43500, 184241, 138602, 215824, 67926, 115270, 101793, 14882,
    24769, 30522, 143273, 166486, 156504, 67381, 68424, 198090, 106827, 165096, 133839, 102545,
    202626, 305265, 85997, 67474, 4264, 103645, 84041, 128658, 147754, 14187, 159684, 184276,
    139008, 160779, 307287, 69084, 251859, 139170, 309194, 139217, 305070, 87707, 329366, 69417,
    338148, 223812, 241803, 328757, 354873, 233209, 139530, 118548, 178199, 227531, 216776,
    171933, 347701, 198708, 167637, 32779, 312162, 247787, 157233, 272680, 353851, 94879, 113308,
    70794, 339367, 333938, 302642, 353739, 211655, 257790, 276761, 276775, 287827, 281842, 217261,
    223004, 324943, 354894, 244959, 228523, 354908, 343295, 341848, 140757, 60103, 7615, 60130,
    79487, 286432, 316293, 205427, 318040, 348953, 108376, 62619, 265696, 239939, 313318, 182923,
    354923]
private theorem eq35 : m24 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat := [9069]
private theorem eq36 : m35 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [22267, 219397, 34162, 22382, 63092, 9083, 257012, 27564, 22396, 83095, 164333, 242681, 54954,
    119877, 214950, 56021, 232483, 80284, 109529, 127308, 173183, 63137, 54930, 31106, 9964,
    103818, 83451, 99664, 22577, 80360, 270121, 219516, 41169, 1329, 226160, 203608, 221459,
    230645, 64271, 11530, 293951, 1378, 55945, 55746, 91900, 222224, 55847, 202457, 11442, 282543,
    65125, 25138, 66691, 201577, 39659, 263012, 232497, 222024, 171001, 23817, 10241, 76033,
    91733, 263228, 137653, 82550, 99969, 261834, 170577, 92692, 76915, 64982, 136992, 173831,
    240872, 325561, 206442, 52622, 66913, 42600, 36433, 123108, 242045, 110319, 251093, 201423,
    99793, 15150, 321827, 320827, 339344, 59287, 79271, 59458, 353901, 334058, 45309, 30595,
    328892, 81870, 314142, 74971]
private theorem eq37 : m35 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [9069]
private theorem eq38 : m35 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [221770, 219397, 9088, 9083, 257012, 27434, 113, 127056, 22382, 27564, 91442, 34162, 22396,
    63139, 100703, 85353, 54954, 229977, 118884, 296673, 98406, 83095, 242816, 242901, 170066,
    146716, 37654, 9479, 181283, 109529, 55074, 104349, 196956, 1329, 226160, 56021, 114119,
    225999, 136631, 55945, 222024, 30055, 31621, 28797, 82550, 11530, 89835, 232497, 51658, 80305,
    1378, 171001, 10241, 28401, 102537, 48474, 263228, 214088, 190079, 65125, 252803, 37996,
    35790, 57132, 156122, 247498, 206442, 242718, 186025, 15336, 226897, 51951, 42502, 119193,
    42600, 36433, 123108, 263548, 294165, 59287, 334058, 321869, 30595, 288145, 191067, 208735,
    189893]
private theorem eq39 : m35 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [88362, 221770, 40280, 219397, 27434, 257012, 9088, 55, 22396, 75449, 27482, 63117, 22382,
    37300, 127056, 54383, 34162, 63139, 98406, 113, 34197, 50786, 129397, 100703, 170066, 249172,
    63390, 257560, 98429, 40928, 22822, 54930, 83095, 118884, 55074, 242901, 170030, 229977,
    170014, 22429, 249184, 296673, 158964, 50866, 338653, 181283, 85360, 9479, 91442, 203551,
    63672, 63325, 267254, 100937, 222024, 104349, 222270, 137265, 48271, 53923, 10241, 100820,
    28781, 84083, 22577, 104151, 136631, 160942, 55770, 162696, 146863, 41167, 191598, 109529,
    225999, 89909, 28151, 49574, 222221, 51176, 56021, 811, 263228, 86924, 185187, 309677, 247320,
    252803, 155754, 36211, 250492, 242816, 104924, 80305, 55937, 77199, 55604, 171016, 55845,
    100872, 104552, 30055, 234851, 28797, 2250, 114224, 159189, 147240, 104838, 87058, 11244,
    83831, 57132, 184161, 207413, 144518, 122103, 242718, 122938, 215798, 333734, 42502, 223733,
    290982, 232497, 82326, 1378, 63873, 77171, 34268, 103999, 226160, 10271, 28401, 1272, 85899,
    153572, 112087, 65012, 190079, 209217, 65125, 154239, 210111, 28012, 144866, 92698, 184191,
    51871, 85601, 86084, 114321, 39312, 129620, 185600, 156122, 247498, 112443, 290814, 156143,
    230067, 237321, 43801, 186025, 260770, 185709, 308855, 250328, 226897, 51951, 147609, 58286,
    247589, 238117, 184241, 159556, 42600, 3908, 171436, 171448, 78427, 130372, 66190, 42814,
    77626, 34020, 156615, 89835, 42975, 110319, 303917, 69084, 197585, 148430, 329366, 69426,
    263548, 206127, 241803, 181971, 285596, 332669, 171911, 339367, 294165, 59287, 82872, 351893,
    71433, 45110, 217436, 354929, 324981, 232109, 208624, 326099, 322414, 197371, 174480, 168035,
    228476, 337578, 172146, 288145, 191067, 354958, 208735, 202398, 341985, 210977, 318064,
    197200, 137112, 21463, 354832, 322797, 277883, 265139]
private theorem eq40 : m24 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [40264, 9141, 102364, 214808, 146717, 145402, 119925, 82222, 252291, 2128, 63919, 203615, 91408,
    158920, 196956, 1551, 114119, 214894, 267327, 160543, 196606, 64100, 342881, 48491, 11492,
    48686, 185295, 147357, 243726, 54980, 37654, 10009, 38705, 3223, 89337, 214088, 89452, 35935,
    90126, 186040, 3006, 147396, 13784, 24769, 314665, 287576, 227674, 333957, 289065, 354802,
    324530, 174548, 74260, 85185, 319855, 117599, 327116]
private theorem eq41 : m40 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37173, 63092, 21, 9083, 119998, 23020, 214808, 83451, 31106, 215075, 102215, 22750, 63411,
    9492, 104946, 104535, 80526, 342881, 48491, 42049, 121457, 86325, 1329, 136209, 186044,
    240425, 216053, 215596, 221622, 279968, 348953, 74971]
private theorem eq42 : m40 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [21, 63092, 9083, 54841, 145402, 63411, 252291, 196956, 169987, 114089, 102215, 214808, 158920,
    9492, 63919, 64100, 80526, 48491, 42049, 25179, 37654, 214894, 75721, 86325, 38705, 342881,
    35935, 64982, 35790, 186040, 215596, 24769, 314665, 178416, 189495, 343134, 273631, 324530,
    348953, 85185]
private theorem eq43 : m40 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [37173, 21, 9083, 119998, 219413, 119925, 23020, 252291, 214808, 196956, 9492, 37277, 2128,
    22894, 1604, 104535, 80526, 48491, 22750, 226151, 1551, 38705, 104946, 203615, 342881, 89452,
    11492, 186044, 221622, 354963, 314665, 85185, 194997, 117599]
private theorem eq44 : m40 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R04.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 29 dirs19 dirs29 (2,1,4) (-2,1,1) (0,1,1) R04.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq1
    sp1
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-1,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-3,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-1,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-3,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq7
    sp7
private theorem done3 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,-1,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-5,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-7,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-5,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-7,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq12
    sp12
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,-3,-3) (0,1,1) R04.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,-1,-3) (0,1,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-5,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-7,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-5,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-7,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,-3,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done18
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,1,4) (-2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,3,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,1,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,3,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,1,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq23
    sp23
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,1,4) (-2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-1,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-3,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-1,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-3,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,-1,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-5,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-7,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-5,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-7,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,-3,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-1,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-3,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-1,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-3,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,-1,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-5,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-7,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-5,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,1,4) (-8,-7,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq44
    sp44
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,1,4) (-4,-3,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,1,4) (-2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done24

theorem complete : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo6.R04.NegX
