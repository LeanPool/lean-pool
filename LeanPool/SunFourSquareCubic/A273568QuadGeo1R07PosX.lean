/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R07Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R07.PosX
/-- Packed bitset 0 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask0 : Nat := sunMask% [
  "f046fffffff44244fffffff13041f10050fffffff88ac9f44fc4f0f052ff9cccf44646f0a040f0ff50ff11",
  "59f15155f800c0ff0041f1f15df04040fffffffffafaf05041f2626af04fc0f8cef9fffffff6f656ff5146",
  "f4f042f351f1fffffff04040f15355fc44c4ff40fffaf366f8f041ff1351fabfeaf810c1fc0140f802c0fa",
  "cacbfc0fc0f9f05aff1044fc4447f82040g13/d5153f800f0ff0041f0f045f44455f62263fefeeff11441f",
  "a98c9ff10c1fffffff44fc5f8f053ff1155f51153fa88c9f44051ff0049fffffff888f9ff0853f4ff4ef40",
  "64afffffffebaeaf492cbf40a4afffffffc9aebf5ffcafcfbdaff124ef4424aff02cafcebdaff024ef5575",
  "bfd13dbff464ff5f544ff0040f50242ffffffff1041f1f060f744c4f98ac9f72feff5f456ff1044f50042f",
  "10f40f94050f10061f9df53fd44c4ff0051g111/0f4ff0ff8ff02f0fffafeff99f9ff00ffff00f9ff9bf9f",
  "f0ff0fff6f6ff32f6ff00f2ff02f0ff40f0ff01f8fff3f3ff00f0fffffffff144ffa362ffabfcffbbeaff3",
  "1ffff2560ff21c0ffabc9ff2ff2fff952ffb1c5ff2142ff2f40ff71f2ffffffff795fffa1e0ffa941f1ff5",
  "dfffffffd1f51fbbbfbf999d9f1f151f119f1f99bddf51fd1fff153ff1155f51153f91151f1715ffffffff",
  "9d9d9f913d3ff1551f1ffcff30fc2f51fd1fbbfebf11fc9f10ff1f33fd1fffffff73ff2f9fffaff1fc4f50",
  "fcfff0fc2f14fd0f31fd1f15fd1f90fc0ff0fc1f3f1d5f5f5d5ff33fbfbbbfbfb99fff311d1f111f9fddfd",
  "dfffffff1f1d3ff11d5f511d7ff1fd1f1f1d1f111d1f951f1fb33f3ff13d1ffff66ffffffff6666fffefef",
  "ffeeg15/eeefff7ff6fff676ff766fff6666ff66efffffffff7777fffffffff7f7ff6667fff1f5ff5555g1",
  "4/1151ffffffff33f3ff9fd9ffbfdffff153ff9155ff11f3ff9159ff51d1ff3951ff555fffffffffd9d9f0",
  "f5f4f0efc2f4f3c3fabbeaf0b5c1f0afc0f0a1c0f9abc9f4afc4f0ffd2fffffff4a1c2f0a1c0f0e1dff0a9",
  "c8fbf3f3faa1c1ffe5c5fffff5f0ff6ff54f62ffffeaf05f61f8ffeff05fe0ffffe9f46feff0ff72ff7fe6",
  "fc4ff2f44f6ef04ff0f44f6ff15f75fa4fe2ff5fe9f0f444f00860f44240fabaeaffffffff0040f0f2c0fc",
  "cecdf60fc0f4f4f6ff1044f464c6f00052f44c5cfffffff15fd1f800c0ff0041g109/3f84ffa8c41f68a40",
  "fabaeaff9f49f28940f6abeffa8ac9fffffff2f85ffffffff689faf28c60f3d951f68a44f3d951feccc4ff",
  "9ff1fafaeef8f8ccfcffcdfafaeaf8f8c9fdf9d9f8f8c8f8fbd9ffffd9f8f8dafff9ddfcfacaf8f8c8g19/",
  "8f8ccfff8c9f"]

/-- Packed bitset 1 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask1 : Nat := sunMask% [
  "f046fffffff44244fffffff13041f10050fffffff88ac9f44fc4f0f052ff9cccf44646f02040f0ff50ff11",
  "59f15155f800c0ff0041f1f155f04040fffffffffafaf05041f2626af04fc0f8cef9fffffff6f656ff5146",
  "f4f042f351f1fffffff04040f15355fc44c4ff40fffaf366f8f041ff1351fabfeaf81041fc0140f802c0fa",
  "cacbfc0fc0f9f05aff1044fc4447f82040g13/d5153f800f0ff0041f0f045f44455f62263fefeeff11441f",
  "a98c9ff10c1fffffff44fc5f0f053ff1155f51153fa88c9f44051ff0049fffffff888f9ff0053f4ff4ef40",
  "64afffffffebaeaf4124bf4024afffffffc9aebf5ffcafcfbdaff124ef4424aff024afcebdaff024ef5575",
  "bfd13dbff464ff5f544ff0040f50242ffffffff1041f1f060f744c4f98ac9f72feff5f456ff1044f50042f",
  "10f40f14050f10061f15f53fd44c4ff0051g111/0f4ff0ff8ff02f0fffafeff99f9ff00ffff00f9ff9bf9f",
  "f0ff0fff6f6ff32f6ff00f2ff02f0ff40f0ff01f8fff3f3ff00f0fffffffff144ff2362ffabfcffbbeaff3",
  "1ffff2560ff21c0ffabc9ff2ff2fff152ff3145ff2142ff2f40ff71f2ffffffff715fff21e0ff2141f1ff5",
  "dfffffff51f51fbbbfbf999d9f1f151f111f1f99bddf51fd1fff153ff1155f51153f11151f1715ffffffff",
  "9d9d9f913d3ff1551f1ffcff30fc2f51fd1fbbfebf11fc9f10ff1f33fd1fffffff73ff2f9fffaff1fc4f50",
  "fcfff0fc2f14fd0f31fd1f15fd1f90fc0ff0fc1f3f1d5f5f5d5f733fbfbbbfbfb99fff311d1f111f9fddfd",
  "dfffffff1f1d3ff11d5f511d7ff1fd1f1f1d1f111d1f151f1fb33f3ff13d1ffff66ffffffff6666fffefef",
  "ffeeg15/eeefff7ff6fff676ff766fff6666ff666fffffffff7777ffffffff77f7ff6667fff1f5ff5555g1",
  "4/1151ffffffff33f3ff9fd9ff3fdffff153ff1155ff11f3ff1159ff5151ff3151ff555fffffffffd9d9f0",
  "f5f4f0efc2f4f3c3fabbeaf0b5c1f0afc0f0a1c0f9abc9f4afc4f0ffd2fffffff4a1c2f0a1c0f0e1dff0a1",
  "c8f3f3f3faa1c1ffe5c5fffff5f0ff6ff54f62ffffeaf05f61f8ffeff05fe0ffffe9f46feff0ff72ff7f66",
  "f44ff2f44f6ef04ff0f44f6ff15f75fa4fe2ff5f69f0f444f00060f44240fabaeaffffffff0040f0f2c0fc",
  "cecdf60fc0f4f4f6ff1044f46446f00052f4445cfffffff15f51f800c0ff0041g109/3f84ff28c41f68a40",
  "fabaeaff9f49f28940f6abeffa8ac9fffffff2f85ffffffff689faf28c60f3d951f68a44f3d951feccc4ff",
  "9ff1fafaeef8f8ccfcffcdfafaeaf8f8c9fdf9d9f8f8c8f8fbd9ffffd9f8f8dafff9ddfcfacaf8f8c8g19/",
  "8f8ccfff8c9f"]

/-- Packed bitset 2 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask2 : Nat := sunMask% [
  "3f3g21/3f3f7g13/bfbg29/dfdffffffffd5ffffd1g17/bfffbfaeg10/bg19/afefeg12/dffffffffefaff",
  "fffdfffffffffcfeeefffbdg124/afffcfcfffffffffefffffdfffffffcg23/9g11/9fffffefffefefffff",
  "cg21/6fffeg17/bfffefbffeefefffffffffafbfffffffffbfbfffffff6feffffeffaffebfaffe6fefffff",
  "bg13/7f7fefffag17/0fdfff7fdfffffffbfafbfffffffff5fffffffff7fdffffdff8f9d2f8f5dfffffdff",
  "bg232/eefffbeg10/bfafff1fffff5f6ffffeg16/9d7fffffffffdcg10/1f2g10/dg128/bg11/bfffbf3ff",
  "ebg37/7ffeg24/3g15/bfffdfddffffffffbfbfbfffffffffddffffffbg15/9dg10/bdffffffdf9f9d9ffd",
  "fffffd9g18/eeg53/7g10/eg18/7g21/3ffffdddg15/d5f7g11/3ffdfdbg11/3fffffffffbffffdffbffff",
  "fffffdffffd5g15/2f7ffffefcg14/2f5ffffefefffffeffbfbdffeffcfffffdffffffff7fddfffe7fff3f",
  "1dffeedeffff3g39/5fff7g10/e6fffffffcg24/effefccffcf4cfeg20/afeeef8c8effffffffeg12/cece",
  "fffffafccecffeffcbg14/eccfffecfffcccdeg133/bfaeg16/bfaffffebffcfccffefeffacfc9ffffffff",
  "fdg11/9ffffccf8fbf9d9fecefeg19/bfafff8f8dg14/af8f9fffdfdfffffaffffd9ffffdbfffffbffffff",
  "fefffffffcf8g31/"]

/-- Packed bitset 3 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask3 : Nat := sunMask% [
  "3f3g23/3f7g13/bfbg41/7fffffbg17/bfffffag31/afffeg39/cfeg237/6fffeg17/bfffefbfffffeffff",
  "fffffafbfffffffffbfbg17/afffffafff6feg23/efffeg17/efdfffffdg41/cfffefcfdg461/bg11/bfff",
  "bf3fffbg65/3g31/bfbfbg17/bg15/bg21/bfbf9fffffffffbg19/eg53/7g29/7g21/3g23/7f7g11/3ffff",
  "fbg11/3g17/bg15/7g39/2f7g15/bfbfffeg25/7fffbfbfffefffffff3g43/7g11/6g35/eg31/afffefbfb",
  "fffffffffeg15/efffffefcfffffffffbg25/efffeg133/bfag17/bfafffffbg13/afff9g27/ef8fbfbf9f",
  "efefeg21/afffbfag17/afbfffffdfffffafffff9fffffbfffffbg49/"]

/-- Packed bitset 4 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask4 : Nat := sunMask% [
  "bf3g23/3g59/7fffff3g17/bfffffag11/bg45/eg17/dfffffffbg253/bg35/bg17/bfffbfbg11/bg15/7f",
  "efffag17/2g49/8fff6fcfdg461/bg11/bfffbfbg69/3g15/bg15/bfbfbg17/bg37/bfbf9ffffffffdbg12",
  "5/3g23/7g13/3g17/3g14/dffbg14/dg23/eg16/ag23/eg24/effffbfbg11/bg55/6g32/effefffffdffcg",
  "348/afffffag15/afag25/bfffffbg49/"]

/-- Packed bitset 5 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask5 : Nat := sunMask% [
  "3f3g23/3fff1f5fdfffffff9fbfdfdg13/dfdfffffff9fdfdfbfffffff1fdf3f1g15/1f1fdf1f0g13/af8f",
  "8fff2f6fafafff2fffef9fffffff6f6fefff1f7fffafff3f5f1fffffff0f4fff1f3g11/1fffff3f7fff2g1",
  "3/bfff0fffff7f3fffff6fffefffffffafff2fffff0f4fffcfffffcfcg17/3fffffffff0g111/4g19/bfff",
  "4f2fff4fffafffffffcfafbfdfffafcfbfafffefefffafffff7fafcfffag21/6g11/ag17/cfff9fcf9ffff",
  "fff9fff9fffffffdfefefff8fffff9fffffff8f9faf8f9fff9fdg127/8fdg17/efff9fffff4g13/dfffffe",
  "fff6fffff2f6fff8fffffefcfff8fefff9fefff3f7g15/3fdfff3g11/bfbfffffffffdf1fffffbfffbfbff",
  "fffbfffbf7fffff5fff9g11/bfbfffffffff9g11/9g23/bfffffbfffff7g11/bg11/3fffff3fffffbfffff",
  "7fffffbg11/bg21/3g11/bfffbf1fffffffff1fbfff3g11/af9fffafffff4g11/2fffffff3fff9fffff1g1",
  "3/7f5f5f5f5fffffffffbfbfbfbf9fff3f5f1fbfffbg13/1f3fbg19/9f9f9f5f7f7fbf1f1g17/7g17/efff",
  "eg17/eg11/ef7fffefffffeg19/7g15/eg11/5g17/5g13/3fffffbfffffffff3f3fffdfffffbfffff5fbff",
  "fffffff9fffff5g33/efffef8fffff8fff8fefffef9fff9fcfffef9fffag13/dfff8f8fffffafff8fffffb",
  "g19/2g17/3fffffafffffafff6fffffdg17/7fffffff6fffefafffcf6g23/0fffff8g11/bfffbg11/9faff",
  "fafffffffefffaf4fffefffffcfffffff0fffafcfffcg11/9g121/bf8g15/efbfbfffffffbfdfbfefffffa",
  "fafbfffffffffeg11/9fffffcfafffffffefefefffffbg15/afffafag13/efcfafffdfff9fffffaf8fbf9f",
  "ffffbf8fefafffbfdfffag35/bfff"]

/-- Packed bitset 6 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask6 : Nat := sunMask% [
  "3f3g23/3g59/bfffff3g17/bfffffag25/efffffag27/afffffdfdfffffffcfefffffbg37/bfffdg13/eg2",
  "7/dfffffffdg139/6g25/efffffffefffffffffbfbfffffffffbfbfffffffffafffffffafffffag21/7g11",
  "/ag17/cfffffffdfffffffbfff9g21/dfffffff8f9faf8fdfffbg129/bg19/efffbg29/7g11/bfffffffef",
  "ffffffffbfffff3f7g247/bfffbf3g15/3g43/bfffffffff3g21/5fffffffffbfbfbg11/7fffffbg15/bg2",
  "1/9f9f9fffffffff1g37/eg35/7g57/5g17/7g13/3fffffbg11/3fffffffffbfffffffbfffffffff9fffff",
  "5g39/ag17/bfffffeg29/bfffffag63/6g35/efafffcfeg23/ag17/bfffbg11/dfffffafffffffefffbg23",
  "/afefffcg11/9g123/ag17/bfbg19/afffbg27/cfafffffffefefefffffbg15/afffffag17/afffffffdff",
  "fffafbfff9fffffbfffffbg49/"]

/-- Packed bitset 7 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask7 : Nat := sunMask% [
  "g26/7g63/7f7g17/5fdfff5g15/cfcfffffffffefff7fffffdg15/5f7fffffff7fff5fffffffffdfff5g43",
  "/cg35/cfdfffcfffffffdg163/4f6g15/cg11/dg13/efffffffffdg55/efffffffdg11/dfffffffdg21/df",
  "dfffdfffffdfdg171/dfffffffff7fffff6f7fffcg17/dfffff7f7g177/7fffff7g69/7fffffffff5fffff",
  "7g13/dfffffffff5g23/dfffff7g21/5g17/dg27/7g23/dfdfdfffffffff5fdg71/7g57/5g47/7fffffdg2",
  "3/dfffff5g33/efffffeg11/eg47/eg87/7fffffff6fffffffffdfeg57/dg19/dg17/cg21/dg123/eg33/e",
  "g47/eg47/cfefffffffdfffffffcfffdg17/dfffeg39/"]

/-- Packed bitset 8 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask8 : Nat := sunMask% [
  "ff7g23/7fffdfffdg41/dfffffffffdfffff5g17/dfdfffeg15/cfcg29/eg11/efffffffdfffffffefcg23",
  "/7g23/4g29/6g11/dfffffffdg27/7g135/4f6fff4g11/dfffffdg19/efffffffffdg25/7g11/eg17/cfff",
  "dfffdg11/dfffffffffeg11/dfffffffdfdfefdg159/dg19/dfffffffff6g11/cg11/dfffffdfffff7f7g1",
  "5/7fffff7g25/5g33/dg23/dg129/7g17/7fffffffff7fffff7g53/7g21/5g21/7fffdg43/dfdfdfffffff",
  "ff5f5g17/7g51/ef7fffffffffeg47/5g49/7g27/dfffff5g39/efffffeg53/eg47/7g53/efffdfeg29/cg",
  "41/eg29/efffdg11/dg123/cg15/eg23/eg13/eg27/efeg27/efeg17/eg15/efffdfffffffffeg11/eg39/"]

/-- Packed bitset 9 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask9 : Nat := sunMask% [
  "g26/3fffff7fffffffffbfbg27/bfffffbfffffff3fffff3g17/9fdfffbg13/af8f8fffffefafffffafffe",
  "g23/afffbfff9fffffffcfffffffbg37/bfffdg41/dfffffffdg17/bfffffffffdg111/6g25/efffffffaf",
  "ffffffffbfbg21/afffff7fafffffbg21/6g11/bg17/cfffffcf9fffffffbfff9fffffffdg13/dfffffff8",
  "fffffdfdfffbg153/bg25/efff7g11/bfffffffefffffffffbfffff3f7g247/bfffbf1fffffffff1fffff7",
  "g11/ef9fffbg25/3fffbfffff3g13/7f5f5fff5fffffffffbfbfbfffffffff7f3fbfffbg13/3f3g21/bfdf",
  "9f7f7f7fff5g37/eg35/7g29/7g15/eg11/5g31/3fffffbg11/3fffffffffbfffffdfbfffffffff9fffff5",
  "g39/ag11/efffff9g11/9g23/bfffffag63/7fffffdg25/6fffefbfffdf6g23/8g17/bg15/9fbfffag11/a",
  "fdg17/8fffafffffdg11/9g121/bfag17/bg13/bfefffffafffbg21/9fffffcfafffffffefffefffffbg21",
  "/bg15/efefffffff9fffffff9fff9fffffffbfffbg45/bfff"]

/-- Packed bitset 10 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask10 : Nat := sunMask% [
  "3f3f7g20/73g15/bfbg21/7f7fffbfffffbffffff73ffff73fffffff7fffffffff9ffffeag11/afaf8d8ff",
  "ffeefefaeffafeceg21/cf8fffbddfbfffffffcceffffdbffffcdfeg223/6fffeff66g13/afffeffff6efe",
  "g11/bfffffffffbfbfffffff6f2ffffeffafffbfaff6ffefffffbg20/62g17/0fffff5f5ff6ef6f9cbf9ff",
  "effff5f5fffffffff5f5ffff4ff0ffcefcf540f3ffdfffffc4g119/bfeg21/bffff7ffffffbg17/7g11/bf",
  "ffffffeffffffff73fffff3f7ff73f6g241/bfffbf1fffffffff5g19/9fffbfffffff5g17/3fff3fffff1g",
  "13/3f1f7fff5fffffffffbfbfbffffffff77f7fb7bfbg13/1f1fffffffff5f3fffffffffbf9f9f7f5f7ffd",
  "1fffff3f3g33/eg88/55g17/7g10/7bf3ffdff9g11/3fffffffff1ffffddf9ffd9f9ff79ffffd5g22/eg16",
  "/8fdfffffffffeeffff9fbfffceffff9g11/dfdffffeffffaf9fff8effffffbffffebg31/bff5g11/7ff2f",
  "ffff9ffeg17/efffff4ffeffcff8ff4g11/dffag223/bfafffffcg11/bfaffffffffcffcfeeffffafff9ff",
  "fffffbf9g11/9ffffccf8fbd9f9fecefeffffffffccfefffffffffafffffag15/afafffffffdfbfafffffb",
  "f9g11/bg49/"]

/-- Packed bitset 11 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask11 : Nat := sunMask% [
  "3f3f7g21/3g15/bg43/7fffff3g17/bfffffag11/bg11/efefffffffefeg21/efafffffffbg15/bg231/ef",
  "ffeg17/bfffeffffeefeg31/6feffffeffafffbfbffeffefffffbg20/e2g17/2fffff7g21/5f7fffffffff",
  "5ffffffcff8fffffdfdc7ffffdg466/bfffbf3g41/5g27/1g15/3f7fff7fffffffffbfbfbg11/7fffffbg1",
  "3/1f3fffffffff5fbfffffffffbfbf9fff7f7ffdbg131/7g17/7g13/3ffdg14/3fffffffffbffffdffbg14",
  "/d7g22/eg16/ag12/eg10/efffffbg18/effffbfbfffeeffffffbg37/bffdg14/2fffffbg26/effefffff9",
  "ffcg238/bfag17/bfaffffffffeffeffeffffafff9g21/bffffcefafbfbf9fecffeg21/afffffag15/afag",
  "19/9g11/bg49/"]

/-- Packed bitset 12 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask12 : Nat := sunMask% [
  "g26/3g15/bg23/7f7fffbfffffbfffffff3fffff3g17/9fffffbg11/afaf8f8fffffefefffffbfffeg21/c",
  "f8fffbfffbg15/bg231/efffffff7g13/bfffefffffefeg11/bg19/6f2fffffffafffbfag33/bg17/cg15/",
  "bfbfffffffffdg11/dfdfffffffafffffcfffffbg469/bfffbf1g29/dg11/5g17/bfff3fffff1g13/7f5ff",
  "fff5g23/7f7fffffbg13/5f3fffffffff5g11/bfdf9fff7f7fff1g41/eg89/5g17/7g13/3fffff9g11/3ff",
  "fffffff1fffffdfbfffffffff9fffff5g39/afdg15/9fbfffcg29/af9fffafffffffbg55/2fffff9g29/ef",
  "ffff9g241/bfag17/bg13/efffffffbfffbg21/9fffffcfafbf9fbfefffeg21/afffffbg15/efeg81/"]

/-- Packed bitset 13 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask13 : Nat := sunMask% [
  "3f3f7g21/3g15/bfbg33/bfffffff7fffff3g17/bfffffag11/bg11/efefffffafffeg23/afffffdffffff",
  "fffcfefffffbg231/6fffeg17/bfffefffffefeg11/bg21/efffffffafffffag33/ag17/cfffffdfdfffff",
  "ffbfbfbfffffffdg13/dfffffff8fffefcfdfeg471/bfffbf3g29/9g29/7fffffffff1g15/7f7fff5fffff",
  "ffffbfbfbfffffffff7f7fffffbg13/1fbg21/bf9f9f7f7f7fff1g131/5g17/7g13/3fffffbg11/3ffffff",
  "fffbfffffffbfffffffffdfffff5g39/afdg15/bfbfffefffffbg13/dfffffffffbf9fffefffffffbg55/6",
  "g35/efffffcg241/bfag17/bfag11/cfffffffafff9g21/9fffffcf8fbf9f9fefefeg21/afffffag15/efa",
  "fffffffdg11/9g11/bg49/"]

/-- Packed bitset 14 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask14 : Nat := sunMask% [
  "3f3f7g21/3g15/bg23/7f7g16/77fffff3g17/bg17/afag17/bffceg21/dfaffffdffbg14/dbg231/efffe",
  "g17/ag43/6f7ffffeffafffbfbff6ffeg68/effff5g11/5ffffffcffafffffdffcfffffdg466/bfffbf3g4",
  "1/5g21/7fffff1g13/3f3g33/bfbfbg13/5f7fffffffff5g11/bfffbfff7f7ffdbg41/eg107/7g10/7bf3f",
  "fdffdg11/3fffffffff3ffffdffbffdbfbff7fffffd7g39/ag12/eg10/eg24/effffbfffffeeffffffbg37",
  "/bg14/7ff2fffff9ffeg17/efffffeffefffff9ff4g238/bfag17/bg16/effffffffdg21/bffffcefafbfb",
  "f9feeffeg21/ag21/afefffffffffbfag69/"]

/-- Packed bitset 15 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask15 : Nat := sunMask% [
  "ff44cf4f44cf7f77ffff54cfcf45ffcff4cfffffdf4f54cfffcccfff45cf6f66efff64cg13/cfcfcf6f44c",
  "fffffff4f54cfff444f5f44cf6ff66f4f55ff4fc5ffeff44fcff44fff5c4fdfdddfff6f6f6f766fff544ff",
  "ff64fffffffcfccef4f446g15/444fffffffff766f5f544f5f4fffdff44fdff44f7f54ffffeccfff45ff7f",
  "6e6fff44cf5ff44f5f464fdfccff5f444fdffdcfffffffff666fefeeefffffff6f766f7f67ffeffeefeff6",
  "6fffffffefefefff67eg10/77feff66f6f666fefeeef7f676fefeeef7f6f6fff454fff4fcf6f676f4f55ff",
  "4f45ffcff54fcff54f4f55ffdffddfff5f4fefefefff4d4f4ff5ef4f454g13/cfcdcf4f554fffcfcfcfcfc",
  "fefffefcfdfcfffcfffcfffcfefffffcfdfcfefcfffffcfcfefefefffcfcfcfffcfcfcfcfcfffcfdfffffc",
  "fcfcfcfdfcffff75f5ff7df7ff77f5ff75f5ff7ffdff75fdff7df5ff75fffffdffff7ff7ff77fffff5ffff",
  "75fffffffdfffdffff75fdfffdf5ff75fffffff5f54efff666f5f544f5f5dffdffcffdff44f5f544fffeee",
  "fff45ff7f666fff444f5ff46f7f4c4fdfcccf5f444fdfdccfffffffff44cf6f66efef666fcfdccfffffffc",
  "ff44fcff44f6f7c4fcffccfff454f7f777fff46ffffffff5f7f5fffffff4fcc4fefeeef4f444fff44ff4f4",
  "fffffffffcfd4ff4f45ffeff4ffcff4ff6f7fffdfccffff45ff6fe6ffff6fff4ff4ffff44ffcfccff4f44f",
  "fdfddffcfccffff4cff6ffeffff6effff5cff4f4dffcffcffeffcffff5dffcfdeffff4dff7ffeffff4cff4",
  "fffff4f4cffefcdffff6effcfdcff4f4cffffcccfffcccfefeeefcfdccfcfcdffcffccfcffccg15/cdcfef",
  "eeffffcfcfffffffcfcfcfcfcccfffcccfefeeefcfcddffff44f5ff5df6ff66f4f55cf4f45ffcff64fffff",
  "ff4f544feffeefff454f7f777fff544fcffccfffffffcfccdfcf644fcfcfcfdfc4cfff4f6fcf44ffefeeef",
  "cf546fffffffcff46ffff6efcffc6fcfceefff456fef666fff646fcfff6fcf456fcfccefffc46fcfcdefcf",
  "446fffffff6ff6ef6ff76f6ff66f6fffffeff66feff66f7ff77feffeefffff6f6ff66ffff66f6ff66f6ff6",
  "6feffeefeff66fefffef6ff66fff44ff6f54cf6f666f7f555f7f45ffeff44fffffff7f5d7feffccfff555f",
  "6f7f6fffffff6ff44f6f4f5fefeeef7f444fefecff6f6f6fffdccfcfdccffffeefcffdcfffffffdffdffcf",
  "fccfcfdccfcffccfffddcfeffeefffdccfcffccfefdccfdfdcffcfdccfcffccfcffccfffcccfcfcccfffee",
  "efdfdecfcfddffeffcefdffddfcfdccfffffffffdddfefeeeffffccfcffccfcfcccfffffffcfcccfcfccdf",
  "cfcccfff4fcfffffff7ff77f4f54ff7f45ffdff55fcff4ff4f544fffffffff455f6f666ffff4cffff44fff",
  "ffffcfcdcffff4ffcfcfcf4f564fff444f4f4ccf6f667f4ff44f4f45ffcff44feff66f4f544fcffccfff55",
  "4f7f777fff444f6ff66f4f447fcfcceffff45fdfeccf6f444f"]

/-- Packed bitset 16 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask16 : Nat := sunMask% [
  "ffffffffbbff672b662a2f66f22b6ffb7b77322bf6aaebeff76f66f3fb776e6fee733bf7222b66bbfbfff2",
  "3b66f23f6ffffffeb23bf6021314f113fffffffff88faf888f8ff0230400f30fc8abccf10b044547c41913",
  "150003f419f315dddfdfffffff40130ff98f8c10f314g108/3113f5f113ff6123562a1f3620031ff00f142",
  "10314eeefddf547546003ff2813143f3bf7200334b99b9f313b1520f31ffb8f9c300316a2f336f373ffe32",
  "3262aff26222f2ff2632e333b37aabbaef3232662232f2ea3262f23f6f22326bbbbbfffffff22332ffbbfb",
  "f322f3682f31cf113ffc9cb9effffff0f0f0fff1315ffffffa8bb8cf18304400304ffffff0f13f420030f9",
  "99f9f0053040413fff98f9c1403148ffbdcfff3ff4ff3461fff770ff36ffffbcc2ff34f8ffbccfffbee6ff",
  "3451ff3440ff3f42ff366bffbff1ffb448ffbcffffffe9ffbdcfffffff913ffc98bfe0f0f6600fb4ff0075",
  "400034f88abccf103446223f669034e0003fc40f345999bdf989bcc00134ff98fcc10037g109/c8abdcf33",
  "3ffffffff4c2f3648fb0ff02304402f0fc8af9cf1a326402f0468231f4023f4f06304ffffff403304c8bfa",
  "fffaf8c502334f40b14fdfbff450b0f8c8fae040b0ff40b04041b25fffffff72b26440b040c0b0f444ff6f",
  "40b0c9d9b9f151b15f41b0fffcfcd140b360403f4f11bffc13326080f2600030ff2232f00030fffffffff0",
  "f0440070408031400f3f4ffffff99db9f02133c08534ffb8f8cffffffa003b6f5f7ff610307284f66a98b8",
  "ff00b06f08306fffffff1030662f306a80b06201ff668230fb99b9f3013062f130ff99f9f744757fffffff",
  "f57ff5f13ff5f1f373f733fff131f1f13159fbb9fff53155f131f1f13f51f1ff51f13959f9b9f5f13f51f1",
  "3ffffdfdd9ffb9ffffffffd13fff91306080f2628030fff030d080f0489af8cf92f4cca0304ffffff0803f",
  "4f80304999f9f0e171f0f132ff98f8c1c4314fffffff513ff7517066d1f26fd9b8ff51304351335adbb8cf",
  "f1704ffffff3f3b372513f465574cbd9f9f2513f46fbb2fff9f8c7513148ff394fff3ffcff3f69ffff78ff",
  "3fffff3159ff30efffffffff304cff754aff326cff7f4fff3249ffb9f9ff315fff30fffff8c9ff3150383f",
  "5ffdfff4193f7098ff6998bfff98bff4187f489fbfcf1c3f44383f44dcff4198ff4258bff9f9bff019bf46",
  "ff7fffbffffd5dff4aaabbeff9bfffffffff88ffef88b8ffabbbecccffc8aeb8cf98ffccccffc888b8c999",
  "ffdf88b8c9bbb9fcedfcc889b8ff99f9dffffff182b54fb3bff4d6f4f4cff6748eb4ff8ab64ffffff99bbd",
  "dffffff6a7be6082bd42afff6faff66g12/083b4ff9afcc197b55"]

/-- Packed bitset 17 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask17 : Nat := sunMask% [
  "ffffffff3bff632b662a2f66f22b6ff33b77322bf6aaabeff76f66f3fb776e6f66333bf7222b66bbfbfff2",
  "3b66f23f6ffffffe323bf6021314f113fffffffff88faf888f8ff0230400f30f88abccf103044547441913",
  "150003f411f315dddfdfffffff00130ff98f8c10f314g108/3113f5f113ff6123562a1f3620031ff00f142",
  "10314eeefddf547546003ff2813143f33f7200334b99b9f31331520f31ffb8f9c30031622f336f333ff632",
  "3262aff26222f2ff22326333337aabbaef3232662232f2a23262f23f6f22326bbbbbfffffff22332ffbbfb",
  "f322f3602f314f113ffc98b9effffff0f0f0fff1315ffffffa8bb8cf10304400304ffffff0f13f420030f9",
  "99f9f0053040013fff98f9c1003148ffbdcfff3ff4ff3461fff770ff36ffffbcc2ff34f8ffbccfffbee6ff",
  "3451ff3440ff3f42ff366bffbff1ff3448ffbcffffffe9ffbdcfffffff113ffc98bfe0f0f6600f34ff0075",
  "400034f88abccf103446223f62903460003f400f345999bdf989bcc00134ff98fcc10037g109/c8abdcf33",
  "3ffffffff482f3640f30ff02304402f0fc8af9cf12326402f0468231f4023f4f06304ffffff403304c8bfa",
  "ffbaf8c502334f40b14fdfbff450b0f8c8fae040b0ff40b04041b25fffffff72b26440b040c0b0f444ff6f",
  "40b049d9b9f151b15f41b0fffcfcd140b360003f4f113ff413326080f2600030ff2232f00030fffffffff0",
  "f0440070408031400f3f4ffffff99db9f02133400534ffb8f8cffffff200336f5f7ff610307280f66a98b8",
  "ff00306f00306fffffff1030662f306280306201ff620230fb99b9f3013062f130ff99f9f744757fffffff",
  "f57ff5f13ff1f1f373f333fff131f1f13159fbb9fff53155f131f1f13f51f1ff51f13159f9b9f1f13f51f1",
  "3ffffdfdd9ffb9ffffffff913fff91306080f2628030fff0305080f0489af8cf92f444a0304ffffff0803f",
  "4f80304999f9f0a171f0f132ff98f8c184314fffffff513ff7517062d1f26fd9b8ff51304351335adbb8cf",
  "71704ffffff3f33372513f4655744bd9f9f2513f42f332fff9f8c3513148ff314fff3ffcff3f69ffff78ff",
  "3fffff3159ff306fffffffff304cff754aff326cff7f4fff3249ffb9f9ff315fff30fffff8c9ff3150383f",
  "5ffdfff4193f7098ff6998bfff183ff0187f489fbfcf1c3f44383f44dc7f4118ff42183ff9f9bff0193f46",
  "ff7fffbffff55dff4aaabbeff9bfffffffff88ffef88b8ffabbbecccffc8aeb8cf98ffccccffc888b8c999",
  "ffdf88b8c9bbb9fcedfcc889b8ff99f9dffffff182b54fb3bff4d6f4f4cff67082b4ff82b64ffffff99bbd",
  "dffffff6a7b66082b542afff6faff66g12/083b4ff9afcc197b55"]

/-- Packed bitset 18 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask18 : Nat := sunMask% [
  "g18/bbbfffff3ffffb7f7fb33bf7bbfbg20/7b3fffbbbffffbfffff33ff7ff3g10/73bffff17bg14/bbfbf",
  "9f9ffff337bf91ff3fddg12/57ffffffff1f13ffb9ffbffddg10/91f7ffffffff1g220/afffbg13/bbffaf",
  "afbffffef72ff33f3ffaffbg19/2f77fffabfafbfbfbg20/67ff7g24/1f2fffff3f3fffffffb8bffefffff",
  "f5f7f77ffffffff7ffff8ffafffffffb8ffae9d3g10/ceffeg437/cg18/1ffbfff4ff3ffffff5fffffffff",
  "bfedffffdffffff5cfffffcffecfdffffb5ff35fdff3ffffffffefbfe2f9ffeg25/2b72f88932g13/5f97f",
  "7ffffff58f3ffffffffbfdbbfaf9f3e99g16/af8ffeg18/af8ffff14fffff83f6fffffffffbfe7ff3fffff",
  "ffffbdfffe9afffbdbfffbf1ff73f5g41/73ffff3fffff133fffbbbffffbbdff133fffffffff1fffff9fbf",
  "ff9fbfff1fffff5g12/bg20/effffeaf8fffffafffcecffd99bffdfffffcfffbg15/8afffbfdfffae9fffb",
  "fbg10/ccbfeg22/befffbfffdfffff5f33dfdfbbefffffcg13/df3fffdffeefdffbff5fffeg13/dfbfeg21",
  "6/bfaffeg21/bfffabfffeefffebffbbcffffffffdffdffffffb99ffffc8facbbbbbfeedfecg23/eg12/ef",
  "ffffefebg29/bffffffffbg38/bff"]

/-- Packed bitset 19 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask19 : Nat := sunMask% [
  "g36/bffff7bbg22/7bg17/3fff7g22/bg17/bfbg15/bffdg47/dg232/ag18/bffefbg41/6g11/bfffbg49/",
  "3g29/7fff7g26/8ffbg475/3g16/7g24/7g17/bfff35ffff3g13/3g35/bbff3g13/7g11/7bg10/bfffbfbf",
  "ff3ff9g83/bg21/7g58/3g17/3g23/bg49/ag11/eeg40/bfffffaeg59/7ff3fffffbffffffdg28/bff5g23",
  "8/bg35/eeg29/bg10/bbffbfeeffeg37/efffffeg83/"]

/-- Packed bitset 20 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask20 : Nat := sunMask% [
  "g18/bbbfffff3ffffb7ffff33g27/7f7g16/33fffff3g17/1g17/bfbfbf9fffff3fbffffffffdg22/7f1g1",
  "1/dg11/3f7g229/ag17/bbffefafbffffeffaff33f3ffeg22/6f7fffffffffbfbfbg20/67ff7g24/3fag16",
  "/cfffeg20/7g16/cfffebf3g10/ceg440/cg18/3ffffff6g21/eg12/7cg11/dffffbffffdg13/efffe6fdf",
  "feg25/aff2ff8df2g25/78g10/bfdfbfafff3ebg17/afag21/afaffffb6g21/7g12/bg10/bfbfffbfffff3",
  "g43/7fffff3fffff1f3g11/bfff5f3fffffffff1g17/1g39/effffeag11/eefffffdfffffffffeg24/bfff",
  "ffaeg17/cfffeg37/5ff3ffdfffefffffcg13/dg11/dffbg20/dfffeg216/bfag28/abfffeeg18/dg10/99",
  "g15/eedfedg36/efffffefeg81/"]

/-- Packed bitset 21 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask21 : Nat := sunMask% [
  "g18/bfbfffff3ffffb7f7fffffffbbg22/7f7fffbbg11/33ff7ff3g17/9g17/bfbf9f9fffffbfbfffffbff",
  "dg22/df9fffbdffbg14/d9g10/dg220/eg21/afffbffffeffaffffffffaffbg19/6f7ffffaffafffbfbg20",
  "/67ff7g24/1f2fffff7f7fffffffb8bfffffffff5f7f77ffffffff7ffff8ffafffffffb8ffbf9d3g10/ceg",
  "459/1fffffffff3g19/dffffdffffff5g17/bfff35ffff3g13/7fdg28/bbf3fbbbf3g13/5fbff7ffffff5b",
  "g10/bfdfbfbf9f3f99g42/ag40/bfffffbg12/bff7g44/7g11/bf3fffffbffffffdff3f3fffffffff1ffff",
  "fdfbfff9fbfff1fffff5g39/ag11/eeffff99fffdg25/8ffffbfffffaeg17/cg41/7ff3fffffbffffffdg1",
  "9/dffeffdffbff5g238/bfag28/abfffeeffffbfffbdg11/dfffffffb9ffffcdfafbfbfbfeeffedg42/efe",
  "g81/"]

/-- Packed bitset 22 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask22 : Nat := sunMask% [
  "g36/bg29/7bg17/3g44/bfbg18/dg22/bg257/ag17/bbffefbg18/eg22/2g11/bfffbg49/3g18/cfffeg37",
  "/cfffebg473/3g28/eg12/7eg11/dffffb5fffdg18/7ffffeg30/baff2g25/7ag10/bfffbfbfff3ebg17/a",
  "g23/ag29/7g12/bg10/bfffffbfffff7g57/3g11/bg79/ag11/eeg40/bfffffaeg45/eg13/5ff7g12/cg28",
  "/bff5fffeg234/bg35/eeg28/bg17/eeffeg24/eg12/efffffeg83/"]

/-- Packed bitset 23 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask23 : Nat := sunMask% [
  "g12/672b66fa2feff22f7fff7b77f22ffffeffeffffff7fbff776e6feefffffffbbffffffbfff73bffff3f",
  "6g13/3fb37g15/bfbfbfffffffbb3g17/37ffffff7fbb77ffffff3ff3f7g14/bf7fffffff7ff777g108/3g",
  "11/6fff762fffbe6g11/ag15/7f7fffffffff7fffffff3ffff7bg11/3fff3fffffff3fff7g121/ebebfeff",
  "ffffefeffffffbg13/efffbfffffbg10/bbffffbfffbfbfffeffffeg14/effffffffeg10/7ffffff7g10/e",
  "fffff6fffffeeg10/7fffffe7g22/6g237/bg15/7f3ff77fff3fff3bb7f73f3g10/33777ff3f7f3fffffbb",
  "fffffbg16/bfbffffffff777fff63bfeffffff6f6bffffffff2e3fffff2bf7f6bg11/7bf77ffff7g15/bff",
  "bfbfffbf3bffff3fffffffff362ff7666fffffffffebbfffaaafff222fffffbffff22g11/7ffffbffff6e2",
  "ffffag16/a63fff3g17/ae3g10/bff2fff7fffebffbfff3f2ffabfag11/3f7bff3fef3f6ffaffff7b3ffff",
  "fbfffbe3faf3fff3fffffff7eff7g13/7f33ff7ffff7ff773fff3b3fbf3f3fffffffff733f7ffb3f7ff7ff",
  "ffbfffbfbbg10/33ff3ff7ffffffffbg23/abfffeaafffffffbeffaffeffffffefffffffbg19/bffbfffff",
  "aeffffffffefffffffbeg17/7ffaeg15/ba7b7ff3fffffeeffffbg11/77fffffff7ffffbg15/2g11/77g10",
  "9/3a7fffffffffbbbfffbfffffbaffffffbfff7g13/bfffffbffffeffffbefffffbfffffbffff7fffffff7",
  "g14/eeeg22/eefffffffffeeeg22/eeg21/eeg34/6f6f6f6fffe77fff7fffeb67g18/7ffbf77f3bf6g24/7",
  "f7f6fffffff3fff77"]

/-- Packed bitset 24 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask24 : Nat := sunMask% [
  "g25/eeffffffbfffaeffffeffeg14/effeeg28/eg16/bg18/bfbfffffffffbg17/bg392/bebfeffffffffe",
  "g20/eg21/bffffffffbg10/eg14/eg37/eg11/eeg16/eg292/bbfffffbg10/bbg16/bg24/bg25/efeg10/e",
  "g11/eg40/bfffffbg17/bfffffffefffffffffebg10/baeg10/aeg51/bg159/bfbfffbg10/bbffffbg32/b",
  "g11/bg23/abfffebag11/afffffffffeg36/aeg16/bg21/eeg16/afbfffbfffffeeffffbg25/bg15/eg123",
  "/eg10/bfbfffffffffbeffffffbg23/bfffffffffbg65/eefffffffffeeeg45/eeg36/efefffffeg34/bg5",
  "0/"]

/-- Packed bitset 25 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask25 : Nat := sunMask% [
  "ffffffffbfffffffff2bafe6f62fffff7ff7ffffffaaffefffffeffffff76e6feeff7ff7aabfefbffffff3",
  "3ff7ff3g15/0f1ffcf51g11/afaf8c8ffff63faf05ff2ffcafecfdffaffffffffd1f7dfe2ffe1dff3ddddg",
  "11/1f6g229/e3ff7ef37fffe32f266fffa6622ffff26f2f733f37eabfaefbffbf7f3f3f7fbf77ff2ffff23",
  "f27ffbfbg19/723ff7fffffffbbfffc9efbeffffffcfcfffff9fbdffffffa8bfacfbffffdfbfbdffffffff",
  "dffca89faf9dbfbfa8ffbccfdfffffffff9ccffdg115/9ffffe9affefffffff8fffff80f75f11f6fa8ffec",
  "f9ffed7f7ff76f2f6ef80fffe8ffedbd9fffb89fec2f1f6ffffffff98g112/9affcff3g11/aff6f8fffffc",
  "2fb5f83f3ff8afbcffffbfff3f75f82f7ff83ff5f87fb5fffffff03f34ffbfbffffffff8effdf5fffcfdff",
  "ff4fff3faffffe04fffff6ff350fff37g10/bfdfffbd4cff7ffcfff6f4ff3dffffff35ff35ffff3fffffff",
  "14fff74d5ffeff5fffcbbfae2bbfa6281ffffa3f2ff85f2g13/7f3ff74c5f76f8fff6ffffffbfdfbf2f1f3",
  "e0f5f6g13/a3affef7fffff3ff67afffe6bbefffff2f67g13/bffef7fff77aa2f66fa3ff66a3f6fffbfff3",
  "23f66af7fffffffff766g11/7g17/7fffff3f3fff1f3fffbfbfffffbdff3f3fffdff5ff3ff5ff1fb5ff9fb",
  "fff1ff5ffdg22/dfffff9ffaeefffeea8ffffffffadceffef99ffbdfbffeddfffbffffffffdfffdf8ffaf9",
  "dffbfaeffbf8fffafffffffdcfffdffffffff1fff757f2efffffffddfffffbfff351f3fffbfacffffaffff",
  "fff3f3f7ffd1ffc655f6dbd9fbf6f5ffe6fbg10/d9ffd8ffffcffffffcffff6bffff78fffffffffb59fffa",
  "eg10/afdffff5afffeefffff4ffffa59fffbg11/afffffff9ffff5f3ag10/3bffffffffefbaffffbfffff7",
  "fffffbfffefbffffffbfffffeffefbbfffffbg10/7fffeg13/7ffffbbafffffdg10/baffff88ffffbbfbfe",
  "effff9befadfffffdfffffd888fedf99ffdf89fafbfffbfeedfedg26/bfffddffffefffefcceffffbbffdf",
  "fffffbbbg15/9dbffffafffeg30/99fffd"]

/-- Packed bitset 26 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask26 : Nat := sunMask% [
  "g18/bbbffff73fffff7g35/7fffbbbfffbffffff33fffff3g17/9ffffdbg11/afaf8c8ffffebfafafffaff",
  "ceg23/afffbdffbg15/9g231/effffff3g14/af722ffff2ef2ffffffffaffbg21/2ffff23fafffbfbg20/6",
  "7g10/bbg15/dfefffffffbfffffffb8bfbfffffffdg18/8ffafffffffb8ffbfdg12/cg443/dg10/bfffff1",
  "4fffff6ff3fffff7g11/bfdg12/cfffff4g10/b5ff3fffff3ffffffff4ffff6f5fffff5g15/a89ffffa3f2",
  "ffaff2g13/7f3g10/8g10/bfdfbfaf1f3f9f5g40/bg23/bffffffff7ffffffffbfffffbffffffbffff3bf7",
  "g14/7g12/7g17/7g13/3fffffbfffffffff3f3fffffffff3fffff9fbfff9fbfff1fffffdg22/dg10/effff",
  "fa8g10/eeffff99fffffbffffdg18/8ffffbdffffaeg17/dg29/dg10/b7ff7g31/77ffefbdg244/bfaffff",
  "fdg10/baffff8cffffbbfbfeeffffbfefbg20/99ffff8dfafffffffeeffeg27/bfffffffffefffffefefff",
  "ffbg75/"]

/-- Packed bitset 27 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask27 : Nat := sunMask% [
  "g18/bbbfffff3fffff7g35/7fffbbbg10/73ff7ff3g15/3fbffdg14/bfbfbd9ffff7bfbffffffffdfffdg1",
  "3/d9f7dffffff3dfffdfddg11/bf7g350/9effeffffffffeg16/dfffcg11/dg25/dfffeg13/deg329/affe",
  "g17/effffffff2fbfff3f3fffefffffffbfffffffffbfffff3fffff7ff7ffffffff7f76ffbfbg18/cfffff",
  "feg11/2cfffff6g27/dfffffffcfffffdfffdffffffbffff7g13/effff6f7fffffffffebbfffffffffa89f",
  "fffa3ffff85g21/7d5ffff8g10/bfdfffaf3fffbg17/afbg10/bffefffffffbbffffff7f6g17/ef7fffffb",
  "f3ffffaffff7b3fffffbfffbf3f6fbg12/eg30/7fffff3fbfff1fbg11/bfffffbffffffdff3fffff9g11/1",
  "g38/eeffffeaag10/eefffffdg29/9ffffbdffffaeg17/cg20/aefffffffdg10/b5ff3ffffffcffffeffff",
  "fffbfff7ffdffff75fffdbfffbg241/bfag22/8cffffbbfffeeg21/db9fffff99ffff99fffffffffeedg39",
  "/efffffefeg33/bfbg45/"]

/-- Packed bitset 28 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask28 : Nat := sunMask% [
  "g34/7ff2fffffeffeffffffefffffffeffee7g18/2fffeffff6g13/3ff37g17/bfbfffffffff3ffffffffd",
  "ffffffffbg10/33f7dg26/3g10/7g331/cfffffff9fbfeffffff3g18/dfffcg30/bffffffdfffc3g11/7ff",
  "7f7fffffcg28/efffff6fffffecffffeffffff7fff7e7g22/6cg234/effffeg12/effffe6fffffffffafef",
  "ff2g10/bbf7ffffffffbbf6ffbg18/6effffag10/7fffffffcffffffedg10/2g12/5g15/eg12/7g11/bdff",
  "ffbffffdg12/bffffeeffffcffffffe9ffeeg16/2ff8ff2g11/acfffffffaff3f6g11/bdffbfafff3cbfff",
  "eg13/ag12/bffefffffffafffffffffbfffffag11/af7fffffffffafebg10/bfffbfbbffef3fffag37/3ff",
  "7ffffff3fbfff3g10/bbf7ffbfffff3ff7g23/3g11/bg20/bfea9fffeag11/aafffffdfffefffffefffbg2",
  "0/bfffffaeg16/bffffeg16/eeg16/aff5ffbffdffecffffacg10/77fdg14/bg11/3g12/eg108/2ff7ffff",
  "fffffbfbffa9ffffbg12/5g16/7ffbffffffff79g10/bfffffe1ffff7g17/bg35/eeg23/afbbg19/eefffd",
  "g23/cffffffefffffefffffeg32/bfffffbffeg35/bfffff"]

/-- Packed bitset 29 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask29 : Nat := sunMask% [
  "g37/3g28/7g18/3g25/37g17/bfbg18/dg22/7g27/3g10/7g331/dfffffff9fffeffffff3g60/dfffc3g11",
  "/7ffff7fffffdg34/6fffffeeffffeg36/cg366/3g28/eg12/7g12/dffffbffffdg17/eg37/8ff2g25/7g1",
  "1/bdffbfbffffebg17/bg12/bg10/ag29/7g12/bg10/bfffffbfffff7g44/7g12/3g10/bbffffbg65/bfee",
  "dffffag11/eeg15/efffbg20/bfffffaeg21/eg17/eg19/5fffffdfffffffffcg28/bg241/bg35/eeg46/e",
  "eg27/dffffffefffffefffffeg83/"]

/-- Packed bitset 30 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask30 : Nat := sunMask% [
  "g37/afffffeffeg14/effeeg28/eg13/bffbg18/bfbfffffffffbffffffffdffffffffbg10/bbg380/bfbf",
  "effffffbg18/dfffcg30/bffffffdfffebg51/eg11/ecg16/eg24/eg268/bfffffbg10/bbg10/bbg29/bg1",
  "8/dffffffeg11/eg53/bdffffbg17/bfffffeffffdffffffebg23/ag15/dfffffffag28/bg17/ag12/bffe",
  "fffffffafffffffffbfffffag11/bg11/affbg16/bfffffbfffag47/bfbfffbg10/bbffffbg32/bg11/bg2",
  "0/bffa9fffeag11/aafffffdfffefffffffffbg20/bfffffaeg16/bg21/eeg16/afffffbffdffefffffbdg",
  "13/dg26/bg134/bfbfff9g37/bfffffffffbg17/dg58/eeg23/afbbg19/eeg27/dffffffefffffeg38/bff",
  "fffbg38/bfffff"]

/-- Packed bitset 31 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask31 : Nat := sunMask% [
  "g34/7ff3g28/7g18/3g25/37g17/bfbfffffffffbffffffffdg22/7g27/7g350/9fbfeffffff3g18/dfffc",
  "g37/dfffe3g11/7ff7f7fffffeg28/efffff6fffffeeg40/eeg347/cffffffeg11/2g41/7g12/dffffbg17",
  "/bfffffeg11/eg24/8g28/6g11/bfffffafffffbg17/ag12/bg10/ag29/7g12/bg16/bbffff3g44/7fffff",
  "f3fffff3g10/bbffffbg65/bfeedfffeag11/eefffffdg13/bg20/bfffffaeg16/bg22/eg19/5ffbffdfff",
  "fffffbdg13/dg14/bg241/bg35/eeg46/eeg34/efffffeg38/bg44/bfffff"]

/-- Packed bitset 32 in the quad geo1r07pos x certificate. -/
noncomputable def certificateQuadGeo1R07PosXMask32 : Nat := sunMask% [
  "g37/3g28/7g18/3ffffffff7g16/37g17/bg20/dg22/7g27/3g10/7g331/dfffffff9fffeg67/dfffeg17/",
  "7g46/eeg11/7g29/eg274/2g10/bbf7g11/7g38/7fffffffdfffffffdg10/2g12/7g28/7g11/bdffffbg22",
  "/efffffdg31/aff2g25/6g12/dffbffffffebg17/bg12/bg10/ag29/7g12/bg16/bfffff7g41/3ff7fffff",
  "fffbfff3g10/bbf7ffbffffffff7g23/3g11/bg20/bffa9fffeag11/eefffffdfffefffffffffbg20/bfff",
  "ffaeg16/bffffeg17/eg19/7ffbffdffefffffbdg13/dg14/bg11/3g265/eeg46/eeg27/dffffffefffffe",
  "fffffeg83/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R07PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R07PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R07PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R07PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := certificateQuadGeo1R07PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo1R07PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo1R07PosXMask6
private noncomputable def m9 : Nat := certificateQuadGeo1R07PosXMask7
private noncomputable def m10 : Nat := certificateQuadGeo1R07PosXMask8
private noncomputable def m11 : Nat := certificateQuadGeo1R07PosXMask9
private noncomputable def m12 : Nat := (sunMask% ["g2160/"])
private noncomputable def m13 : Nat := certificateQuadGeo1R07PosXMask10
private noncomputable def m14 : Nat := certificateQuadGeo1R07PosXMask11
private noncomputable def m15 : Nat := certificateQuadGeo1R07PosXMask12
private noncomputable def m16 : Nat := certificateQuadGeo1R07PosXMask13
private noncomputable def m17 : Nat := certificateQuadGeo1R07PosXMask14
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := certificateQuadGeo1R07PosXMask15
private noncomputable def m20 : Nat := (sunMask% ["g2160/"])
private noncomputable def m21 : Nat := (sunMask% ["g2160/"])
private noncomputable def m22 : Nat := (sunMask% ["g2160/"])
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := certificateQuadGeo1R07PosXMask16
private noncomputable def m24c0 : Nat := certificateQuadGeo1R07PosXMask17
private noncomputable def m25 : Nat := certificateQuadGeo1R07PosXMask18
private noncomputable def m26 : Nat := certificateQuadGeo1R07PosXMask19
private noncomputable def m27 : Nat := certificateQuadGeo1R07PosXMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R07PosXMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R07PosXMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R07PosXMask23
private noncomputable def m31 : Nat := (sunMask% ["g2160/"])
private noncomputable def m32 : Nat := (sunMask% ["g2160/"])
private noncomputable def m33 : Nat := (sunMask% ["g2160/"])
private noncomputable def m34 : Nat := certificateQuadGeo1R07PosXMask24
private noncomputable def m35 : Nat := certificateQuadGeo1R07PosXMask25
private noncomputable def m36 : Nat := certificateQuadGeo1R07PosXMask26
private noncomputable def m37 : Nat := (sunMask% ["g2160/"])
private noncomputable def m38 : Nat := (sunMask% ["g2160/"])
private noncomputable def m39 : Nat := certificateQuadGeo1R07PosXMask27
private noncomputable def m40 : Nat := certificateQuadGeo1R07PosXMask28
private noncomputable def m41 : Nat := certificateQuadGeo1R07PosXMask29
private noncomputable def m42 : Nat := certificateQuadGeo1R07PosXMask30
private noncomputable def m43 : Nat := certificateQuadGeo1R07PosXMask31
private noncomputable def m44 : Nat := certificateQuadGeo1R07PosXMask32

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 22420, 60, 21963, 30735, 17201, 76429, 130720, 13897, 31543, 97313, 5678, 80631, 62540,
    46277, 19548, 68660, 61044, 124665, 5716, 17334, 187374, 49302, 61156, 29738, 31669, 130768,
    1239, 130933, 130810, 134862, 62918, 33595, 49326, 60682, 5967, 130826, 126856, 155373,
    130960, 6101, 166496, 39648, 25939, 65908, 130908, 50980, 130917, 139249, 32631, 679, 18833,
    97468, 130883, 103295, 39515, 39088, 47703, 50931, 131056, 108939, 62836, 115497, 173522,
    6133, 103729, 66035, 39611, 155340, 30105, 24336, 148455, 49380, 404, 101264, 21624, 168989,
    34622, 85847, 131033, 87222, 34184, 30810, 33232, 191265, 130991, 131017, 14492, 81637, 19950,
    34732, 50418, 23982, 19815, 51022, 22039, 33534, 39070, 67789, 1268, 72506, 6027, 49655,
    134283, 196811, 17985, 67707, 96770, 60599, 131142, 22497, 85884, 131254, 77048, 98222, 40677,
    56541, 174798, 1636, 26528, 30128, 22063, 143685, 56402, 125935, 56423, 90914, 154347, 176692,
    79255, 8333, 40520, 131167, 56648, 78295, 96820, 102143, 135310, 124232, 7444, 7787, 188898,
    101801, 34955, 56327, 24308, 130573, 109273, 32100, 93068, 131727, 131738, 87599, 124634,
    86236, 173602, 87714, 174884, 114271, 131631, 154637, 175975, 60164, 17932, 1284, 61383,
    145786, 95490, 54828, 101699, 67827, 14624, 39987, 134430, 54860, 47325, 131245, 24399,
    131382, 40184, 109000, 91512, 159437, 35768, 2492, 72581, 26668, 201361, 91751, 1902, 112030,
    66220, 9161, 51745, 2598, 131427, 63513, 92875, 128464, 47487, 36076, 81330, 53496, 36188,
    197922, 99105, 41903, 131516, 2872, 104001, 141291, 51863, 79501, 2885, 64191, 131813, 73893,
    131615, 42041, 134530, 145085, 110790, 130297, 40937, 32250, 55059, 80370, 184653, 141799,
    111701, 51575, 40588, 121645, 1841, 169010, 114822, 98986, 87504, 22837, 105688, 23055, 9214,
    2057, 15794, 162279, 53353, 2714, 17884, 131775, 79440, 63607, 131468, 129964, 15305, 164891,
    3204, 131283, 69033, 14876, 166662, 126192, 8894, 82527, 87791, 79330, 131744, 173560, 21677,
    30250, 32173, 57375, 18217, 73462, 102364, 82466, 21695, 132010, 64475, 135387, 132016,
    145178, 146243, 132083, 202510, 219847, 42501, 64578, 166413, 191382, 165325, 53705, 132165,
    168605, 132213, 190632, 219387, 42714, 154013, 132250, 3641, 157691, 186466, 218507, 196477,
    30488, 69977, 99394, 120279, 210616, 196498, 146402, 132304, 146459, 222628, 109547, 204637,
    99624, 132351, 204847, 217115, 202520, 43212, 203962, 145524, 205604, 132496, 109562, 218522,
    83254, 154438, 219716, 119391, 3928, 88509, 206737, 112644, 215606, 217770, 112671, 191540,
    109604, 60969, 4086, 77562, 91950, 74188, 132636, 88609, 132661, 74208, 132716, 132726,
    138405, 161287, 80884, 52117, 145389, 52135, 132825, 88745, 144609, 142681, 88761, 132873,
    102796, 132937, 124854, 203230, 157867, 53907, 171335, 141312, 74515, 16393, 112784, 117113,
    132981, 185357, 83650, 219141, 86088, 19276, 133040, 133068, 119108, 4857, 142761, 189165,
    88999, 158943, 158953, 48606, 37163, 133091, 186973, 95124, 133129, 133151, 90426, 148252,
    176369, 62305, 177778, 154507, 133196, 107573, 152209, 148855, 218871, 100334, 185650, 133446,
    222648, 100392, 192796, 85394, 133514, 79764, 75497, 133532, 133555, 170226, 179092, 16700,
    221164, 123923, 133622, 133632, 113213, 92170, 113307, 75844, 115191, 167585, 121135, 213647,
    191628, 206865, 133813, 45264, 120632, 125242, 121985, 200605, 211159, 45322, 143361, 133824,
    210311, 62671]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [199937, 133868, 133882, 133899, 133909, 174596, 84615, 139021, 108323, 218490, 29353, 16852,
    221331, 173351, 152744, 23366, 111162, 147689, 211582, 189513, 213776, 50797, 117871, 201845,
    208663, 134044, 134053, 208244, 105130, 84820, 200718, 113684, 129507, 199617, 65799, 186369,
    32461, 45860, 168325, 161089, 188084, 101175]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [158135, 49190, 38707, 17096, 17113, 5563, 46002, 49201, 32470, 134134, 303, 134175, 110173,
    81771, 29747, 33863, 134185, 21551, 134144, 134221, 25431, 50812, 32606, 103301, 46068, 76460,
    59550, 33760, 52485, 134192, 25417, 71888, 5765, 55790, 55758, 76643, 22099, 33718, 49362,
    25181, 46249, 86579, 97602, 209811, 51171, 5968, 483, 14267, 39756, 30116, 39787, 158046,
    31340, 987, 34662, 34598, 55475, 6768, 87275, 161550, 149852, 6340, 60703, 134297, 39144,
    22454, 55821, 60502, 31818, 49496, 55737, 76863, 76876, 147820, 1593, 162971, 54039, 101545,
    54049, 18019, 178414, 208712, 39580, 131040, 115541, 128322, 22913, 92387, 91525, 24566,
    115939, 207831, 17895, 140418, 91720, 2306, 97638, 6076, 1076, 25906, 113795, 29887, 111637,
    63253, 168847, 47253, 165212, 79311, 167930, 111740, 98579, 129538, 134444, 26613, 15643,
    72761, 56682, 105377, 119673, 35417, 35973, 1947, 35459, 15317, 53570, 148073, 40812, 18245,
    22378, 1089, 134400, 164685, 46481, 67006, 15511, 458, 68797, 39940, 114058, 150418, 105606,
    98563, 157499, 30171, 163069, 53261, 49577, 1514, 32076, 14763, 98120, 7063, 56796, 3067,
    47883, 41744, 143786, 66346, 61498, 207754, 175593, 36509, 41233, 125075, 101595, 73401,
    19149, 35529, 105718, 27200, 186660, 109343, 103337, 137544, 73844, 139943, 115842, 82362,
    36335, 42077, 159828, 158791, 149716, 189828, 136209, 136641, 136237, 146368, 199249, 136284,
    48363, 3843, 194544, 134620, 53081, 112540, 151563, 28191, 112701, 212962, 127523, 160079,
    161709, 148548, 125542, 160238, 206776, 124837, 169637, 130345, 85322, 43868, 198614, 103589,
    185306, 167747, 212011, 208764, 16457, 174232, 80936, 44438, 219080, 185545, 161405, 5218,
    188521, 135522, 180714, 48843, 220354, 13498]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [5490]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [45992, 47, 46021, 18699, 17165, 18760, 81169, 55705, 13822, 134746, 39460, 932, 95266, 46360,
    103654, 17422, 38938, 206481, 92849, 166714, 77507, 76446, 134837, 34380, 14151, 154542,
    134752, 51718, 95356, 73080, 93038, 35700, 168998, 54310, 141104, 136345, 96602, 44777]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [5490]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [45993, 46021, 17139, 55384, 19376, 18699, 161533, 159, 17165, 180216, 81169, 29702, 13822,
    55764, 932, 76446, 67573, 59567, 135122, 90831, 50365, 23934, 95266, 167696, 46360, 8800,
    54187, 14151, 30749, 97386, 103654, 196631, 111749, 67857, 119849, 51718, 51444, 30360, 31139,
    77517, 35700, 168998, 87906, 202322, 183999, 107506]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 45992, 49190, 17165, 38707, 33862, 33827, 21547, 135029, 180216, 134746, 81771, 55705,
    29702, 50308, 29747, 76536, 144093, 17422, 71888, 17238, 33718, 46249, 110194, 39787, 932,
    108952, 200354, 96723, 126886, 19412, 34662, 487, 6954, 56164, 66074, 6782, 458, 137053,
    208712, 987, 46464, 136985, 87196, 39580, 131040, 34380, 46734, 5821, 5968, 95266, 18014, 748,
    56081, 51718, 34635, 51171, 14151, 53229, 95478, 72307, 20146, 134368, 114189, 159621, 40763,
    17895, 135188, 183810, 15460, 93038, 137447, 77507, 2306, 87499, 8235, 54642, 76872, 136566,
    135247, 40064, 15587, 86766, 135291, 96812, 119663, 79348, 2503, 77039, 30940, 56682, 29915,
    27084, 3067, 47883, 41744, 145450, 121343, 110825, 153288, 87123, 2162, 2846, 95356, 85675,
    134527, 49961, 120146, 98495, 168998, 67006, 174824, 124187, 68797, 91639, 135666, 148360,
    40058, 135258, 111740, 40503, 92387, 135790, 134444, 127002, 40529, 7390, 46920, 90950, 15643,
    145010, 162900, 18985, 98672, 135334, 35417, 73723, 87469, 85180, 40910, 9420, 51538, 82362,
    69651, 27641, 114329, 158791, 82868, 136641, 146368, 3806, 192574, 193610, 126476, 116550,
    134616, 3949, 3959, 74098, 62577, 148548, 195278, 160238, 169637, 43951, 212042, 44092,
    117136, 37536, 185545, 85378, 96602, 135526, 107674, 79748, 158481, 44777, 144025, 182654,
    140991, 144826, 84461, 66844, 203262, 71343, 12711, 125453, 78753, 162687]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [17113, 18699, 134185, 25417, 32606, 303, 19432, 134837, 110173, 134175, 76446, 134192, 5563,
    76460, 17949, 134144, 121221, 55681, 46068, 49362, 51063, 22450, 799, 25431, 134221, 6754,
    81886, 6340, 147820, 154542, 119673, 115939, 110462, 997, 95236, 105162, 195448, 105377,
    35459, 53570, 51827, 140418, 166714, 20998, 33760, 39756, 46481, 25906, 54049, 87275, 18079,
    26111, 126980, 111749, 91525, 135792, 174401, 1514, 26613, 98120, 7063, 35426, 112244, 66346,
    61498, 52560, 109343, 148073, 115842, 22378, 42077, 136233, 199249, 136284, 194558, 28191,
    112701, 125542, 124837, 194616, 16457, 104971, 169907, 88983, 219080, 123689, 75172, 205330,
    180714, 48843, 79786, 48935, 147552, 30638]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [54001, 153138, 134845, 76446, 134185, 18699, 25417, 17949, 32516, 33746, 19432, 18732, 121221,
    136074, 55679, 6754, 19530, 154542, 30711, 14499, 80175, 6620, 130864, 31725, 96545, 26078,
    30749, 67019, 56104, 22437, 80530, 101999, 7193, 95507, 14682, 102034, 98583, 56225, 126980,
    79277, 113960, 115569, 63496, 115939, 186002, 51827, 22869, 57294, 22382, 106649, 115265,
    138320, 28191, 204986, 104971, 185496, 45226, 192895, 147552, 30638]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [54001, 153138, 17113, 32606, 134845, 110173, 32516, 33746, 18732, 121221, 134144, 6754, 185982,
    25431, 154542, 119046, 110462, 46068, 14499, 95236, 80175, 885, 26078, 1593, 50956, 87275,
    46845, 91525, 166714, 98962, 5563, 52882, 54035, 96545, 61214, 25906, 147810, 54049, 80530,
    111913, 114058, 35749, 122910, 115939, 140102, 51827, 140418, 57294, 136262, 199249, 136284,
    142373, 138320, 28191, 112701, 104971, 169907, 143333, 192895, 30638, 167683]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [17113, 18699, 134185, 25417, 32606, 303, 19432, 55679, 76446, 5563, 17949, 55681, 134221,
    46068, 51063, 799, 60546, 46360, 81886, 19530, 13629, 147820, 610, 56104, 135122, 119673,
    115939, 150177, 50924, 46481, 34766, 26078, 80530, 30749, 87275, 118157, 126980, 164846,
    105377, 53570, 140418, 148073, 35660, 20998, 42077, 997, 47680, 25906, 54049, 14166, 14499,
    26111, 95507, 98583, 56225, 87367, 91525, 79277, 174401, 1514, 98120, 112244, 143780, 20790,
    113917, 63674, 109343, 119982, 188161, 115842, 22382, 137814, 136233, 136665, 137989, 115265,
    194558, 112701, 125542, 194616, 16457, 88982, 80936, 172685, 75172, 142962, 201676, 135939,
    119135, 205330, 179032, 180714, 79786, 170300, 147552, 78804]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [5490]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [45992, 17139, 158135, 17165, 5563, 18699, 32470, 38707, 17096, 17113, 303, 81169, 32606, 76446,
    29747, 55681, 55737, 76460, 21547, 33862, 17422, 180216, 134221, 25417, 81771, 19432, 29702,
    46068, 134185, 33718, 13634, 46249, 932, 67687, 24248, 81886, 6954, 59567, 72307, 34662,
    87275, 483, 55798, 31340, 987, 14151, 18014, 149852, 39580, 131040, 14224, 34365, 147820,
    95266, 165141, 87196, 76872, 34598, 54049, 18019, 25647, 46360, 136989, 196631, 113795,
    126980, 20146, 174401, 135122, 134368, 77039, 56682, 119673, 115939, 51444, 140418, 188161,
    120146, 91720, 997, 66074, 47680, 46481, 14166, 136566, 111637, 115541, 168847, 79311, 111749,
    134444, 91525, 119663, 164846, 18096, 32076, 7063, 105377, 27084, 119849, 41744, 143780,
    174870, 42201, 64097, 53570, 148073, 63699, 31139, 136620, 139434, 85263, 49963, 134547,
    77517, 22382, 168998, 42077, 15511, 68797, 63253, 32822, 98563, 129538, 79277, 40537, 32020,
    163069, 86165, 98120, 32503, 3067, 47883, 35417, 112244, 51718, 121343, 67263, 1947, 87469,
    32188, 195431, 90195, 15379, 103337, 15397, 137544, 146044, 115842, 51538, 82362, 146172,
    82822, 158791, 64706, 136641, 136233, 146368, 136665, 178628, 122712, 135641, 171261, 43000,
    136284, 183999, 126476, 194558, 151563, 112701, 151634, 4121, 125542, 160238, 206776, 130345,
    85322, 16457, 174232, 80936, 142962, 107506, 135526, 147210, 180714, 48843, 79786, 194955,
    180879, 121175, 78804, 198978, 207793, 13126, 215204, 134710, 180944, 186068]
private theorem eq13 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [46021, 49190, 49201, 46002, 22099, 55679, 103301, 14952, 134192, 6340, 50365, 71888, 49362,
    39787, 51171, 209811, 60703, 34421, 39144, 52824, 134152, 50924, 1024, 67006, 23934, 30749,
    208712, 49577, 103944, 35459, 36335, 6076, 1076, 25853, 25906, 5968, 6768, 150418, 111740,
    24544, 127819, 53261, 125021, 188894, 26482, 35426, 61496, 109343, 8800, 101886, 66593,
    149716, 52103, 28191, 103589, 12102, 84267, 78789]
private theorem eq14 : m13 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47, 49188, 55705, 46002, 134192, 19530, 50365, 71888, 60546, 51171, 34012, 34421, 56034,
    147779, 72134, 200354, 92353, 50924, 30749, 23808, 80175, 52824, 137053, 2503, 22860, 20790,
    2846, 34380, 46734, 67006, 5968, 108952, 139916, 63128, 103944, 145010, 194321, 26482, 61498,
    24682, 63674, 109052, 87904, 149716, 137952, 148548, 174541, 88982, 172685, 96234, 119135,
    107674, 12102, 179032, 140991]
private theorem eq15 : m13 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [47, 49190, 55705, 46002, 134746, 103301, 134192, 49362, 71888, 6340, 51171, 39787, 748, 200354,
    134175, 134152, 50924, 5968, 39144, 208712, 22913, 49577, 61498, 35459, 36335, 34380, 46734,
    67006, 25906, 6768, 111740, 24544, 53261, 145010, 35426, 66346, 2846, 109343, 93038, 149716,
    199249, 28191, 148548, 174541, 124837, 169637, 219080, 96602, 134917, 140991, 30638]
private theorem eq16 : m13 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [46021, 49188, 5534, 13561, 46002, 86528, 55679, 103301, 14952, 49362, 6340, 34421, 67006,
    34012, 33697, 17366, 56034, 147779, 185982, 72134, 25875, 52824, 134152, 1024, 23808, 136901,
    63128, 98080, 18997, 20790, 2846, 34380, 50924, 25853, 30749, 80175, 122157, 54373, 119082,
    139916, 150418, 24544, 53261, 103944, 125021, 188894, 26482, 24682, 8800, 101886, 103348,
    66593, 138308, 151758, 103589, 28920, 119135, 12102, 179032, 84267, 143223, 117912]
private theorem eq17 : m13 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [5490]
private theorem eq18 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [54001, 20, 47, 53198, 33682, 60441, 121221, 33714, 25475, 33746, 101329, 13688, 33762, 50812,
    55705, 180216, 32516, 71888, 134845, 134744, 110173, 18732, 19489, 144093, 5765, 17238,
    141674, 62836, 54214, 6754, 6782, 136985, 183316, 97602, 79143, 131005, 94689, 208714, 34184,
    65947, 39468, 96723, 56081, 150177, 5821, 134283, 134848, 14492, 925, 34380, 39756, 5968,
    50956, 31308, 76863, 6076, 14499, 67914, 59853, 14125, 24336, 77182, 6820, 34732, 23537,
    39062, 196811, 95478, 1208, 46734, 30810, 96545, 26078, 14151, 56181, 53089, 49326, 95266,
    40406, 95488, 141724, 1663, 135744, 70835, 62110, 119606, 22497, 77944, 141738, 110208,
    141759, 134422, 98672, 144466, 26243, 26528, 54707, 39940, 63253, 1381, 111656, 135247, 40058,
    111695, 14457, 95507, 204219, 26158, 54399, 95682, 135277, 92157, 162900, 105361, 34996,
    67881, 60751, 141871, 121343, 110825, 141886, 73723, 63513, 131727, 20790, 153288, 35469,
    36055, 131758, 23080, 105977, 68996, 8663, 15305, 80045, 2162, 51827, 69033, 73053, 40910,
    52873, 49961, 18328, 183506, 93024, 24054, 53646, 87499, 47231, 68709, 98222, 95728, 119849,
    63473, 95322, 36008, 131437, 68943, 68969, 166633, 35482, 9227, 51766, 162279, 154292, 102243,
    66434, 54919, 32155, 15284, 71736, 69254, 99105, 17895, 9323, 8103, 41949, 3191, 41344, 73462,
    32188, 141929, 85900, 73476, 162589, 140839, 9429, 15462, 98957, 63802, 48085, 169082, 80370,
    98962, 130263, 76831, 2622, 140102, 24671, 14807, 141900, 30229, 2735, 41268, 122970, 27204,
    69232, 142028, 14817, 79588, 79053, 139972, 68172, 21695, 181810, 168871, 142128, 27587,
    82802, 87904, 146216, 137754, 202510, 9907, 207161, 142236, 173984, 189830, 119265, 42529,
    203050, 99281, 142250, 132213, 190632, 120233, 216470, 102637, 220163, 210950, 126337, 187609,
    136237, 142282, 172200, 3641, 208349, 157691, 158263, 169281, 142297, 99394, 21885, 69993,
    142351, 219993, 207969, 57819, 95592, 106559, 122396, 206507, 55609, 10377, 54300, 110949,
    83136, 116551, 205604, 116579, 3874, 60982, 138224, 134616, 200514, 170634, 168626, 212992,
    138320, 28159, 28191, 222663, 4105, 203339, 134934, 116755, 142572, 10802, 10837, 142581,
    136876, 116848, 33077, 135471, 78033, 132786, 116914, 199006, 195278, 169639, 142681, 170877,
    175047, 142698, 193761, 99947, 44092, 86090, 104971, 11314, 174635, 97277, 142761, 189165,
    88997, 104263, 87145, 74846, 80449, 170396, 161457, 120632, 143280, 210406, 143333, 120647,
    84579, 124054, 125453, 143391, 217947, 135573, 141091, 143434, 195031, 143462, 52398, 143493,
    206182, 70388, 76167, 139071, 173351, 143526, 16889, 89892, 196690, 38553, 129507, 81468,
    76375, 29679, 90004, 143614, 139897]
private theorem eq19 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private noncomputable def c20 : List Nat := [5490]
private theorem eq20 : m19 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, 3, -1) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [5490]
private theorem eq21 : m19 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, 1, -3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [5490]
private theorem eq22 : m19 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, 3, -3) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [5490]
private theorem eq23 : m19 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, 1, -1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [18699, 158135, 13601, 25164, 13571, 60441, 17422, 76421, 55679, 19530, 134221, 76446, 46241,
    13899, 21547, 13629, 134185, 135029, 141674, 130752, 25558, 77923, 13644, 19432, 61065, 38831,
    17504, 33862, 31260, 33818, 54642, 81637, 34421, 14151, 33534, 22437, 66074, 34766, 67006,
    56177, 5967, 136566, 95266, 14499, 17985, 38864, 101388, 47680, 34012, 126886, 46734, 60546,
    21991, 61933, 191265, 136916, 81895, 103295, 101544, 76872, 131056, 110473, 140091, 87196,
    6954, 39570, 131125, 67789, 66093, 127220, 55499, 166504, 56156, 34184, 801, 18014, 39403,
    55997, 6435, 91574, 56141, 139916, 168456, 61131, 31838, 96723, 55517, 155332, 56104, 108952,
    30749, 56125, 131117, 55874, 101440, 53229, 139263, 51022, 34335, 18985, 70793, 99017, 59769,
    60599, 135670, 145792, 26111, 96797, 108922, 79277, 1479, 40537, 40978, 72401, 86165, 7444,
    131250, 113960, 56327, 29915, 145786, 111637, 26528, 96886, 168846, 92815, 105295, 26158,
    54725, 98583, 56402, 87367, 126980, 162484, 62132, 40588, 72433, 175752, 49576, 35772, 1849,
    104681, 21768, 40299, 145897, 119849, 109273, 153809, 60616, 47516, 145951, 2846, 190690,
    86236, 141200, 24704, 120002, 15397, 139434, 15460, 188161, 110790, 8235, 174824, 70857,
    56541, 67707, 114026, 63023, 91639, 118157, 40064, 56989, 81484, 145974, 79311, 145984, 98563,
    149858, 102034, 111749, 7368, 169010, 134368, 114822, 119798, 154360, 72602, 51655, 148670,
    68849, 20250, 137587, 20639, 63403, 66201, 63421, 67954, 87638, 120059, 73252, 59975, 7972,
    131711, 1902, 41744, 139397, 146006, 59798, 8529, 24682, 212983, 91220, 135586, 63674, 53570,
    95705, 119982, 162589, 2887, 41952, 137544, 124280, 146044, 114271, 82466, 183810, 3276,
    134540, 183778, 49963, 36265, 139962, 130297, 104041, 55059, 77517, 22382, 87791, 32986,
    40058, 76788, 35087, 143657, 26206, 20000, 131382, 91514, 2492, 22938, 51667, 140388, 71599,
    63912, 195240, 72920, 51745, 121343, 63513, 73317, 20790, 113917, 24649, 99033, 71852, 17884,
    164777, 26781, 53029, 102268, 136184, 32163, 92892, 163026, 36197, 87123, 3161, 42201, 30329,
    66486, 32188, 73476, 96089, 41472, 85263, 103859, 102507, 20998, 60886, 135790, 3039, 72837,
    35888, 115927, 36445, 82260, 35957, 81548, 36509, 131744, 131441, 53496, 122952, 98740, 73411,
    125043, 20971, 80353, 195431, 137338, 90195, 2972, 9637, 111405, 135367, 222235, 206200,
    217293, 142124, 116029, 42380, 146137, 131977, 146156, 69570, 146172, 146202, 27606, 94897,
    146220, 95396, 146235, 135397, 60940, 163288, 120182, 22228, 3542, 210946, 136233, 146368,
    71241, 208349, 178628, 137997, 146393, 30492, 209152, 222681, 204342, 158603, 222507, 169371,
    146432, 158456, 204839, 57786, 192534, 138145, 183738, 181027, 183557, 115265, 180473, 43237,
    109560, 53081, 55234, 196033, 146559, 142408, 77540, 216414, 132607, 209261, 190061, 61676,
    146601, 43482, 86856, 3949, 206737, 146668, 169563, 177056, 88561, 107039, 151630, 126568,
    166221, 86744, 107070, 200429, 33473, 146794, 28496, 146810, 146876, 146892, 168091, 151758,
    128900, 190965, 103589, 107135, 130505, 220270, 16393, 146917, 156455, 48574, 210765, 114735,
    123545, 179748, 125707, 205832, 37097, 169880, 88982, 171346, 172685, 152126, 62305, 142962,
    190209, 58611, 78593, 5011, 28833, 182409, 89208, 176654, 194815, 11954, 75355, 75388, 147084,
    147093, 129098, 147107, 135939, 96234, 119135, 220623, 160696, 135526, 147161, 33162, 205351]
private theorem eq24c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [12102, 139723, 117396, 179032, 147210, 147216, 206846, 133514, 147254, 147269, 195403, 147306,
    147334, 212500, 200227, 179083, 16702, 221164, 86461, 133605, 152397, 95215, 86663, 100651,
    192241, 50766, 216036, 194955, 177105, 140991, 38057, 75900, 89606, 217201, 216951, 155259,
    135551, 213631, 12544, 147440, 147488, 70256, 201789, 45278, 183193, 216758, 182809, 71343,
    117676, 147552, 139814, 193958, 52318, 77733, 67154, 12832, 147574, 139021, 89670, 89694,
    147606, 70374, 185818, 147622, 143493, 76136, 145275, 195335, 147708, 141466, 147721, 45589,
    139861, 220567, 215210, 134710, 167786, 124652, 84804, 139161, 191719, 147766, 186068, 162700,
    76335, 217016, 38640, 161089, 108826, 22404, 65862, 181593]
private theorem eq24c450 : m24c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (2, -1, 1) (0, 1, 1)
  c24c450 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (2, -1, 1) (0, 1, 1) (c24c0
  ++ c24c450) = m24 := (fastChain eq24c0 eq24c450)
private noncomputable def c25 : List Nat :=
  [17165, 46002, 5563, 17113, 38707, 22420, 5581, 17139, 60, 49188, 13561, 19548, 29702, 25417,
    33697, 33718, 49642, 29747, 46277, 180216, 17366, 130720, 23530, 31669, 5716, 30735, 59567,
    78260, 17334, 124665, 187374, 17201, 50817, 80631, 303, 5765, 29738, 81169, 33827, 60692,
    115518, 221, 92353, 147820, 46102, 147779, 130864, 95230, 34380, 121718, 31340, 50924, 72307,
    577, 15511, 25217, 46360, 24248, 147801, 24119, 56034, 153252, 80175, 136989, 136901, 113799,
    679, 108968, 97621, 18997, 39062, 108939, 53281, 122157, 130883, 135122, 49655, 34662, 23808,
    76565, 52824, 196631, 119537, 32631, 49430, 6530, 56423, 198017, 26612, 119663, 164846, 79348,
    24445, 87504, 34955, 141289, 15379, 31139, 112072, 87731, 180262, 69076, 42077, 34732, 46481,
    1284, 173522, 63253, 143685, 79255, 47325, 103944, 159437, 102170, 61446, 188894, 105377,
    26482, 148022, 41695, 147923, 3067, 143780, 174870, 131427, 1947, 92875, 40751, 36076, 81330,
    19149, 124634, 2872, 109120, 103337, 14876, 131813, 136620, 36249, 52585, 174798, 30132,
    87378, 86570, 56458, 79330, 124193, 163069, 35148, 57046, 15074, 82148, 147840, 20641, 112208,
    147948, 35417, 22860, 68949, 47487, 115826, 57137, 8605, 24024, 68977, 27204, 189732, 8688,
    148073, 63699, 101886, 131580, 109052, 115842, 176090, 137433, 168998, 145677, 181871, 146243,
    158791, 196477, 42857, 183999, 10365, 138213, 218522, 78511, 16239, 186786, 213901, 93865,
    206776, 127187, 148213, 28616, 202598, 133040, 80936, 133091, 133129, 124539, 164062, 191093,
    109809, 81404, 28920, 33138, 147141, 152279, 130197, 175923, 207547, 44851, 148275, 84267,
    117536, 176592, 126677, 191628, 211159, 199937, 190479, 189513, 205475, 117912, 70603, 65799]
private theorem eq25 : m24 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, -1, 3) (0, 1, 1) c25 =
  m25 := by decide +kernel
private noncomputable def c26 : List Nat :=
  [33660, 45993, 21531, 5534, 50285, 32673, 17096, 130768, 81771, 31543, 55737, 32606, 155358,
    1024, 14952, 62918, 6133, 46068, 25853, 149852, 130987, 85091, 98080, 139352, 73571, 5678,
    39758, 196811, 54049, 18019, 72239, 125021, 194321, 2598, 8800, 82362, 64475, 194558, 36693,
    148394, 219243, 117113, 62320, 83958, 79786, 143223]
private theorem eq26 : m25 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -1, 7) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [45992, 21531, 32673, 103373, 17238, 5678, 141523, 13806, 19489, 23934, 76551, 39354, 5823,
    6135, 14063, 150177, 34635, 6750, 51172, 94679, 121823, 196811, 24370, 46337, 33582, 6101,
    81658, 72239, 130991, 86065, 109000, 119180, 9284, 30367, 73819, 96587, 39758, 5846, 80530,
    56081, 122627, 56225, 54399, 114836, 79316, 2503, 63069, 73222, 92726, 127413, 30090, 26931,
    139972, 9673, 148559, 168124, 62320, 117334, 157204, 148601, 193136]
private theorem eq27 : m25 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -3, 5) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [45992, 50285, 17238, 81771, 55737, 32606, 130768, 5678, 31543, 62918, 33595, 130991, 483,
    131017, 1268, 200354, 34635, 196811, 149852, 6133, 134862, 50418, 118099, 105235, 6101,
    101264, 131040, 109000, 78333, 2503, 69033, 141523, 54049, 18019, 165141, 66035, 139924,
    14457, 79316, 194321, 15257, 115939, 2598, 73462, 166662, 136598, 93038, 51538, 64475, 194558,
    132825, 117113, 148611, 141422, 143223]
private theorem eq28 : m25 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -1, 5) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [33660, 45993, 21531, 5534, 17096, 32673, 103373, 141523, 13806, 23934, 155358, 19489, 62918,
    149852, 14063, 76551, 5823, 94679, 134313, 32606, 1024, 54049, 18019, 6101, 81658, 85091,
    86065, 139352, 15257, 27438, 73571, 5678, 51172, 39758, 130987, 79316, 1798, 194321, 2503,
    119180, 121823, 73222, 91670, 30090, 171117, 194558, 215481, 117113, 90720, 92103, 62320,
    170909]
private theorem eq29 : m25 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -3, 7) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [23495, 13540, 46002, 17139, 97322, 13561, 25190, 49188, 25417, 13840, 29702, 55703, 55433,
    103373, 49646, 19489, 5781, 55758, 19475, 154929, 150004, 17717, 55790, 135017, 46273, 81665,
    312, 17238, 29797, 14063, 134744, 21934, 54201, 13806, 67582, 60692, 77871, 76551, 29738,
    39099, 24185, 141523, 33887, 34635, 80530, 6750, 831, 175517, 81909, 101404, 55951, 136989,
    6620, 80224, 130991, 148451, 55851, 14018, 23530, 24370, 72307, 187381, 148337, 23808, 158187,
    122627, 1161, 144135, 130960, 17578, 101264, 94679, 155435, 65984, 175544, 51172, 23934,
    17730, 81658, 52824, 19847, 26053, 21717, 98122, 51642, 56682, 150338, 92353, 62691, 24361,
    53281, 55871, 14266, 96770, 109000, 73926, 34491, 153252, 6101, 127894, 20501, 1363, 178176,
    56458, 150360, 96812, 35129, 86065, 7390, 56663, 145010, 145883, 137290, 2503, 31875, 119180,
    7478, 23676, 72667, 35242, 82187, 105870, 67467, 23029, 79398, 127413, 137209, 47545, 131850,
    141929, 69338, 120138, 92995, 187466, 137573, 96587, 176090, 56968, 53637, 153377, 932,
    105419, 124212, 79316, 103944, 137270, 105357, 77849, 103416, 77308, 176108, 141975, 130583,
    137305, 73222, 8356, 40733, 109263, 27383, 174855, 148709, 144803, 51398, 123007, 60060,
    72933, 2715, 66434, 30229, 64040, 24024, 2804, 129824, 8688, 30308, 143792, 137523, 30367,
    56511, 115723, 61801, 73819, 64209, 101920, 26950, 36249, 15941, 211928, 82799, 132079,
    149455, 66686, 88161, 138006, 66728, 222702, 43129, 138163, 208535, 133129, 107540, 58647,
    120476, 147064, 176463, 96509, 148851, 89277, 200053, 33138, 164187, 148883, 179884, 104313,
    113091, 206430, 89392, 94516, 100636, 117536, 173179, 148906, 52709, 177991, 141424, 121480,
    217610, 126716, 124031, 207785, 143357, 25049, 122197, 193988, 76172, 139071, 78753, 173944,
    195102, 78786, 220765, 13338, 195489, 185936]
private theorem eq30 : m24 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, -3, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private noncomputable def c31 : List Nat := [5490]
private theorem eq31 : m30 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -5, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [5490]
private theorem eq32 : m30 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -7, 1) (0, 1, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [5490]
private theorem eq33 : m30 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -5, 1) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [12, 23507, 31502, 17165, 21531, 134237, 147779, 59646, 62765, 5716, 72509, 184674, 124665,
    18732, 303, 141146, 49224, 46271, 180216, 221, 126899, 49297, 54560, 679, 30132, 102373,
    20033, 19583, 71993, 39758, 19945, 46475, 22039, 119512, 95490, 206245, 71726, 159437, 147916,
    57046, 41733, 20341, 126070, 68977, 9324, 63727, 31139, 101646, 115317, 190773, 95125, 178954,
    180058, 138819, 80138]
private theorem eq34 : m30 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -7, 3) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [45992, 17165, 5581, 49190, 60, 25417, 19548, 134744, 17238, 153575, 33718, 55705, 180216,
    13806, 80631, 31669, 5678, 17334, 124667, 17717, 76536, 29702, 17201, 33827, 20069, 130991,
    72278, 33595, 14166, 59646, 173522, 150177, 196811, 80530, 6879, 148337, 150251, 131017,
    19706, 34635, 72307, 130960, 101264, 24248, 96539, 6530, 31341, 34380, 187381, 118099, 108871,
    55951, 56164, 139924, 31725, 80175, 53281, 32653, 94679, 606, 119537, 49430, 49655, 118970,
    6101, 56081, 7193, 1239, 987, 25871, 200354, 404, 19792, 95488, 77039, 56682, 96587, 932,
    1284, 96770, 63253, 30132, 109172, 111730, 98615, 56423, 114836, 97754, 119663, 79348, 102170,
    162900, 178535, 87504, 34955, 35242, 3067, 141929, 173602, 87731, 85244, 36241, 42235, 136197,
    105798, 39062, 22039, 7168, 115541, 39987, 125935, 85884, 134444, 96812, 35129, 30148, 109000,
    56663, 145010, 121801, 194321, 135296, 2503, 41700, 162989, 112229, 143780, 131427, 92875,
    87469, 137209, 26502, 31139, 57203, 174081, 131615, 66558, 32250, 93038, 82527, 153377, 62634,
    54707, 1381, 135247, 56225, 54834, 155556, 127819, 54860, 79330, 32020, 7390, 121645, 110642,
    137270, 122659, 105359, 201361, 171718, 41695, 94852, 35417, 105891, 60060, 36076, 17897,
    131806, 137523, 47545, 14876, 92995, 136598, 8894, 26950, 98495, 57471, 145677, 64475, 158791,
    220161, 198255, 30500, 88219, 116372, 183960, 64882, 70067, 106649, 138181, 218514, 78511,
    112567, 165299, 186786, 48408, 139471, 160238, 169639, 135477, 177180, 117113, 28608, 187210,
    168124, 183613, 130077, 158862, 48606, 133129, 149201, 148851, 218848, 81404, 205330, 118550,
    148883, 196576, 173005, 139733, 214354, 152379, 75608, 138819, 117500, 124384, 12347, 86983,
    60339, 60358, 59164, 143357, 211159, 199937, 139071, 78753, 205475, 214652, 59364, 113626,
    117945, 81468, 13460]
private theorem eq35 : m24 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, -1, 1) (0, 1, 1) c35 =
  m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20, 46002, 17113, 5563, 38707, 17139, 46277, 22420, 32606, 303, 130768, 29747, 187374, 81771,
    5716, 29738, 62918, 147779, 30735, 130864, 131040, 50924, 108939, 50418, 1268, 113799, 679,
    748, 71888, 134862, 47703, 52824, 6620, 32631, 135122, 42077, 130720, 5821, 46481, 56034, 885,
    46360, 136989, 25986, 47325, 159437, 164846, 24308, 22837, 115939, 9420, 92353, 6027, 130826,
    23808, 130883, 174798, 148360, 14457, 150418, 103944, 147916, 98120, 26482, 119673, 93068,
    2598, 56817, 159621, 124634, 73462, 63699, 30367, 85675, 69033, 101886, 47992, 131813, 136620,
    82362, 137814, 212610, 194558, 132825, 149318, 133040, 80936, 133091, 100334, 149338, 33138,
    133446, 149503, 117536, 133813, 161457, 189513, 206953, 199617]
private theorem eq36 : m35 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -1, 3) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [5490]
private theorem eq37 : m35 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -3, 1) (0, 1, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [5490]
private theorem eq38 : m35 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -1, 1) (0, 1, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [46002, 13540, 17139, 32673, 25535, 22420, 46277, 103373, 49286, 49646, 13561, 23530, 54201,
    19475, 19489, 29747, 303, 78260, 29738, 55435, 14063, 67582, 77871, 17264, 5716, 76551, 23934,
    53368, 130864, 30735, 187374, 147779, 65984, 60692, 76565, 115476, 52824, 6620, 679, 130720,
    51172, 5846, 153252, 33582, 17578, 14266, 67019, 6750, 5823, 831, 6236, 148972, 136989, 72239,
    122627, 21717, 76935, 135122, 61446, 188894, 98120, 81273, 101801, 24310, 8088, 73819, 64209,
    126192, 73928, 141523, 39758, 92353, 34662, 34732, 108939, 24270, 196631, 19847, 54125,
    101699, 87378, 14671, 26306, 86050, 79316, 86065, 32036, 35148, 164846, 57046, 137290, 26401,
    15074, 119180, 148022, 20641, 137305, 73222, 105688, 118886, 159012, 68949, 56817, 176131,
    127413, 124634, 148986, 30367, 115723, 101886, 69338, 204539, 163438, 204933, 142420, 148559,
    124539, 33138, 152279, 149503, 117536, 121564, 206953, 192381]
private theorem eq39 : m35 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -3, 3) (0, 1, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [33660, 21531, 17165, 46002, 13540, 5581, 32673, 17139, 49188, 25535, 25417, 17264, 13561,
    23530, 33718, 103373, 180216, 130720, 17366, 49297, 19489, 49646, 78260, 126899, 29797, 49245,
    29702, 5716, 13806, 21934, 124665, 312, 303, 76551, 80631, 141523, 50817, 81169, 53193, 221,
    33887, 60692, 154929, 115518, 46271, 14063, 101404, 46102, 81915, 6135, 29738, 147779, 175517,
    110154, 23934, 81658, 52824, 5674, 134237, 72509, 23808, 76565, 101264, 127894, 24240, 136989,
    94679, 14420, 61225, 71993, 92353, 25217, 113799, 679, 6750, 24370, 59646, 144135, 119500,
    55871, 196631, 19847, 85630, 5823, 51172, 147820, 153252, 119512, 6101, 130991, 26053, 31139,
    102373, 95230, 31341, 34662, 5846, 53281, 14266, 72239, 122627, 52598, 101699, 86065, 109000,
    1866, 178164, 102170, 61446, 188894, 81273, 119180, 87504, 121823, 77308, 82148, 115859,
    112208, 174855, 99057, 73819, 171117, 14880, 126193, 96587, 49655, 39758, 34734, 56034, 70768,
    22039, 173522, 40375, 95490, 1381, 177251, 56423, 96346, 86050, 56458, 79316, 76935, 163069,
    32036, 47329, 159437, 147916, 56663, 164846, 131402, 26409, 2503, 18997, 15074, 103416, 49593,
    148022, 137305, 73222, 128121, 67467, 109263, 27383, 148709, 68949, 56817, 72933, 20341,
    24024, 189732, 2804, 103337, 101886, 30090, 69338, 98348, 112072, 36249, 87754, 69076, 52585,
    73928, 97045, 9673, 211928, 204539, 112383, 66686, 19231, 22530, 218522, 215481, 28616,
    102915, 221411, 149813, 96509, 136354, 177150, 148904, 59126, 126716, 208642, 207785, 143357,
    117912, 185936, 85542, 18657]
private theorem eq40 : m24 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (4, -3, 3) (0, 1, 1) c40 =
  m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [17113, 22420, 5563, 5534, 59567, 31669, 92211, 29747, 19583, 39062, 5597, 14954, 134313,
    139285, 5765, 1024, 149852, 32631, 49430, 119663, 79348, 91670, 3067, 87731, 42077, 30735,
    155358, 29776, 34701, 47703, 18019, 85091, 128442, 149104, 154347, 1798, 198017, 135122,
    35148, 103851, 41114, 35417, 15379, 174081, 180262, 181871, 199090, 183999, 92103]
private theorem eq41 : m40 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -5, 7) (0, 1, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 97322, 19475, 150004, 17717, 54560, 115476, 90884, 33682, 134744, 187381, 17578, 19583,
    24361, 6473, 96770, 91670, 20033, 23758, 34491, 72307, 206245, 178176, 128260, 7390, 54907,
    14876, 15941, 14921, 56968, 24838, 99884, 133129, 80138]
private theorem eq42 : m40 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -7, 5) (0, 1, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [17113, 22420, 5563, 19475, 59567, 31669, 150004, 29747, 115476, 187381, 6473, 80530, 72307,
    49430, 119663, 79348, 91670, 3067, 92875, 87731, 42077, 139285, 150177, 63253, 178176, 149104,
    154347, 198017, 135122, 103851, 35417, 14876, 131813, 174081, 15941, 199090, 183999, 18420,
    50039, 133129, 124539, 52709, 149935, 211159]
private theorem eq43 : m40 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -5, 5) (0, 1, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [17113, 22420, 5534, 150004, 92211, 59567, 29747, 19583, 136430, 115476, 186149, 14954, 90884,
    128442, 30735, 5765, 62896, 149945, 119663, 91670, 20033, 42077, 139285, 23758, 29776, 34701,
    47703, 66030, 128260, 67828, 61997, 149104, 154347, 1798, 103851, 54907, 35397, 15379, 131813,
    82487, 15941, 14921, 55072, 24838, 183999, 18420, 75159, 37911]
private theorem eq44 : m40 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (8, -7, 7) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,3,1) (0,1,1) R07.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done14 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,3,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,1,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,3,5) (0,1,1) R07.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,1,7) (0,1,1) R07.union m13 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done13 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 17 19 dirs17 dirs19 (3,3,5) (2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 17 19 dirs17 dirs19 (3,3,5) (2,-1,-1) (0,1,1) R07.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done20 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,3,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,1,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,3,-3) (0,1,1) R07.union m19 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,1,-1) (0,1,1) R07.union m19 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done19 : Certified 17 19 dirs17 dirs19 (3,3,5) (2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-1,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-3,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-1,5) (0,1,1) R07.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-3,7) (0,1,1) R07.union m25 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,-1,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-5,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-7,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-5,1) (0,1,1) R07.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-7,3) (0,1,1) R07.union m30 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,-3,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-1,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-3,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-1,1) (0,1,1) R07.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-3,3) (0,1,1) R07.union m35 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,-1,1) (0,1,1) R07.union m24 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-5,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-7,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-5,5) (0,1,1) R07.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (3,3,5) (8,-7,7) (0,1,1) R07.union m40 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 19 dirs17 dirs19 (3,3,5) (4,-3,3) (0,1,1) R07.union m24 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 17 19 dirs17 dirs19 (3,3,5) (2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done24

theorem complete : Certified 17 19 dirs17 dirs19 (3,3,5) (1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo1.R07.PosX
