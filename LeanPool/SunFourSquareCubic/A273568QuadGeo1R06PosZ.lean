/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R06Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R06.PosZ
/-- Packed bitset 0 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask0 : Nat := sunMask% [
  "267f26244f0ffffffff44f0dff4f04266f36ffffffdddf9daeefae046f0c2f6f2e865f04g13/44f4ffffff",
  "f25ff050fff0f26fe3e3cf81fffffff84f81cfff8f4f6fe76ffffffccffdcaefabe45fc5c2fff3eg18/04f",
  "81f55f9f584f8142ff8342632a624020fffffff240f0effffff26223fffffffcc8f8cbfbbbfffffff6f6f2",
  "eg18/57131f9d9b9f0482042f6204a6bf3fa4801fffffff84f0ffff889fa6aa3fffffffccffffbebabf84a",
  "01fffef3f8680g14/9c801fb7919f85f01f9fe01f37333724280fffffff04000cff0404262276ffffffcfc",
  "fccaeaaae44654c2f6f2g19/15f11f5519154480040f6004g108/2fb3272c002g15/0024afaabeffffffdc",
  "8fbcfeabbe8c602c2f6f2fce082g13/0c012f1d1135ffffff2f602cffffff24f40fffffff24f20cfff1ffa",
  "efabeffffffdcff8faeffae04ff0c2fff2e86f0f4g12/0ff00f15f33516f0f40ff004ffffffb733fffffff",
  "fd5f5ffff11f5f733f7g18/9f31ffffffff9f11f5g12/bf33ffb511f5f5d5f59f71f56e32f6e400fffffff",
  "ff402fcff88fcf722f6ffffffdddffdeeaafec464fcffffffc608f4g12/4400ff5511f54580f44f70f4aeb",
  "afeafc8ffffffff4c54fcff80f52622f6ffffffcf8fffbfbbff0520ff3f7fffc6f4f4g12/8c00ff1ff1f50",
  "4e0f4cfecfc26f26f2f024fffffff1513ffffffff66227g13/aebaff0f224f2f7fff8e034g13/15535f351",
  "35f44c64f0f6f4f6e322635f11fffffff95911dff1104276236ffffffccffacfeaafe04200c2f6f6ef6080",
  "4g12/04000g13/0f60042736262f262fffffff4d454cff241427f6b6ffffffcdcfccafaeae45240c2f6f2e",
  "c74445g12/27040f151515f58405fffffff7b22ff6222ffffffff6a22fff32fff622bfffffffffafaffefa",
  "aff6222fffefffff666g15/226ff7333ff6b22fff622f263227ac88g16/040d262237fffffffeefffeeeef",
  "f0c200d3f6f2g25/151155f4800f2f622f2eb22624a08fffffff84800cff8004f6a236ffffffcecffcfeaa",
  "ae1fb1fdafeffe868804g13/4838f15b11526a2270fef04b737b7a406cfffffff8414acff0f84b636b6fff",
  "fffcc8fdcbeaefec4a48cffeffe86248cg30/8fec8c6e76662c08ffffffff0c00fcff8c8cbfbbbfffffffc",
  "c8f8daeaaae0c200c2f6f6e9f1115g12/0c000f1d1195ffffff0f6044g108/"]

/-- Packed bitset 1 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask1 : Nat := sunMask% [
  "g20/dfddffff77g24/7fffff7fff7fdffff5g14/dg14/d5fffffbfffbg16/d9g31/dffdfdg36/dffd9dbg1",
  "3/9g11/df9g10/7g30/7g21/d7ffffdfffffffbffff7ffbfffffbfbg17/bg27/dffdffffffffdg19/9dfff",
  "fddfffffdg12/bfffbg55/7g33/bfbg115/bfffffbg20/77g25/bff7ff7fff7g22/7fffff77fffffff3ff7",
  "g56/dffffd3fff3ffff5f7g18/5ffff5fffdfd1ff5ffffffffbg14/dg13/7g18/dffdg11/dfdg12/bfffff",
  "ffddf5ffddfdg132/dfdfffffbfffffbg21/9fbdg26/9f9dffffffffdffdg28/bg35/bg12/7dg16/7fffff",
  "f7g22/7g10/df9dfff73g28/5g11/ddg16/7g26/bg19/bfbg25/dffdffffffffdffdfdg14/bfffdfddfdg1",
  "48/7g31/3fff3g29/75ffffff3g119/bf9g11/9fbfffbff7g26/bg45/bg221/"]

/-- Packed bitset 2 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask2 : Nat := sunMask% [
  "g224/bg24/7g52/dg18/7g10/bg45/dffdffffffffdg20/dffffddfffffdg230/bg47/bfffff7fff7g29/7",
  "fffffffbg65/7fff7g25/7ffff7ffffff3ff7ffffffffbg50/dg26/bfffffffddffffddg170/9g29/dfdg7",
  "7/bg12/7g95/7g104/dffdffffffffdffdg16/bfffdfddg182/7fff7g29/77ffffff3g119/bf9g47/bg45/",
  "bg221/"]

/-- Packed bitset 3 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask3 : Nat := sunMask% [
  "g207/d9fbg13/9g83/dg21/bfbg57/dg19/9dffffddfffffdg230/bg47/bg39/7fffffff3g76/7g18/7fff",
  "f7ffffff3ff7ffffffffbg85/dfffffdg171/bfbg29/9g77/bg12/7g17/7g29/7g59/dg17/7g26/bg59/df",
  "fffdg14/bfffdfdffdg222/3g119/bf9g47/bg45/bg221/"]

/-- Packed bitset 4 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask4 : Nat := sunMask% [
  "g28/77g30/7fff7ffffff5g14/dg14/d5g121/bg91/bg15/bg17/bg27/dffdffffffffdg19/bdffffddfff",
  "ffdg108/bg143/7g25/bfffff7fff7g29/7fffffffbg65/7fff3g25/7g11/3g11/bg47/dffdg26/bffffff",
  "fddffffddg142/bfffffbg21/9g31/9g91/dg23/7g41/3g41/dg43/bg19/bfbg37/dffdg16/bfffdfddg15",
  "0/7g31/7g33/7fffffff3g119/bf9g17/bff7g72/bg221/"]

/-- Packed bitset 5 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask5 : Nat := sunMask% [
  "g224/9g11/dg93/bfbg45/dffdffffffffdg19/bdffffddfffffdg12/bfffbg89/bfbg209/7g103/7ffff7",
  "ffffff3g11/bg14/dg13/7g18/dffdg11/dfdg20/ddffffddg134/dfdg33/9fbdg28/9dg40/bg35/bg37/7",
  "g35/9dg90/bg47/dg11/dffffdg14/bfffffdg345/bf9g11/9fbg33/bg45/bg221/"]

/-- Packed bitset 6 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask6 : Nat := sunMask% [
  "g108/afffbeg12/8ffd9g12/eg11/effffffeffffeg33/dfddffdffaffdfcffffffff8g11/cg11/ag59/df",
  "ffffcfffffffffbfbg15/bg11/bg55/8dffffddfffffdg232/bg23/bg11/ag12/76g27/a7fffff77g10/7f",
  "fffffff2fff3fffffffafffaeffffffbg15/afffffffefffeg31/7ff777fff7f62ff7f6ffffffbg14/dg10",
  "/bff7g18/bfbg29/bfffffddffffddf5bffdf5fffffeg17/cg23/dg39/dfffffff7fffdfefffdf4bfbg17/",
  "ddfcg18/df8fffffffff3fb7g28/85fffff5f5fffffffffdfcefffffafcg11/bfffffffff7g23/afbf6g27",
  "/d7ff7fdf7f7ff76f8g11/3ff73fffffff9ffd9dffffff6ffff7g10/edffffffefffag28/5g17/5f5fffff",
  "f2fafffffffffcfcfffffffff2g11/cfcfffffffffefbg29/cfff7fdfffff9g117/bfbfffbf9g45/7g43/b",
  "fff3g115/bfffaf8g11/9fbfffffffbg11/efaffeffffffefafaeg42/bffffeffffffffcg11/eg23/cfaff",
  "fffffffe72g27/c5g17/5g110/"]

/-- Packed bitset 7 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask7 : Nat := sunMask% [
  "g108/bfffbg94/dffbffdfdffffffff9g83/dg101/9dffffddfffffdg281/7g28/b7fffff77g103/7ffff7",
  "ffffff3ff7ffffffffbg25/bff7g56/dg123/bg41/dg11/3fbg29/bg20/dffffffffdg78/7g29/73g76/7g",
  "19/dffffffffbg33/dg49/dg225/3g121/dg315/"]

/-- Packed bitset 8 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask8 : Nat := sunMask% [
  "g155/eg45/dfffffdfffffffeg194/ddffffddfffffdg310/b7fffff77g106/777fff7fffff7f6g32/bff7",
  "g56/dg167/9g41/bffffffff7g20/dg77/d7ffffdffffff7g18/bg24/7g51/7g17/5f7g44/dg47/dg125/b",
  "fffffdg215/dg98/effffffffdg35/dg41/ddg17/dg110/"]

/-- Packed bitset 9 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask9 : Nat := sunMask% [
  "g224/9g11/dg71/dfffffdfffffffffbg17/bg67/ddffffddfffffdg318/7g31/bg71/7ffff7ffffff3g11",
  "/bg14/dg10/bff7g56/ddffffddffbffdfdg23/dg63/dg11/dfffffdfdbg19/ddfdg30/bfbg29/9dg19/dg",
  "20/bg35/bg37/7g23/3g11/9dg81/dfdffffff3fbg47/bg33/7fdg225/3g119/bfdg11/dfbg79/bg221/"]

/-- Packed bitset 10 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask10 : Nat := sunMask% [
  "g129/d9g70/dg13/dg194/ddffffddg262/bg24/7g28/bffffff7g11/7g95/777fffffffff7f7g21/dg13/",
  "7g50/bfffffddg11/dfdg23/dg23/dg39/dfffffff7fffffffffdf5g21/dfdg20/dg12/7g28/d5fffff5f5",
  "fffffffffdfdffffffffdg77/d7ffffdg25/bg10/d9dg63/7g17/5fdffffffffbg35/dg11/bg35/dfffffb",
  "g125/dg215/dg107/dg48/7g28/d5g17/dg110/"]

/-- Packed bitset 11 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask11 : Nat := sunMask% [
  "g20/dfbdff7f55ff7ff7g16/bf1fffffbf7f3fff5f35g14/5fdg12/d1g113/bffbffff3bg22/7bg14/bfbg",
  "35/7g11/bbbfff7g12/bffffffffdffbffffd9fffffbg20/dff9ffffffffdfdg15/dff9ffffddffdff9fff",
  "ff9fffffbbg47/bffffdfdffffbg22/bffff593fffd9bdfffdg114/bf7f7bg16/597ffffbg18/bfbff9fff",
  "f7f3ffff93g15/59ff7ff93fffffffbffdg23/bg11/bg14/bfffff9ffffdbfffbffffbg20/9fffbfdffdfd",
  "bffbffffffffbf3fffffffffdg13/3ff7g18/9ffdg26/bf3fffbf9dffffddg11/bffff3bg10/9ffdfffbfd",
  "ff3bf7g14/bffffffffdffffffffdffdg14/1bffff3bffff9ffdfffbffbg17/dfffffff99g20/bfbfff9ff",
  "9ffffffffdffdg16/99ffffffffdff9ffdffdffffffffbg11/5ffbg26/bfffff9ffbffbfffff9fff5g13/1",
  "ffbdf3fff7fdfffdf1g25/dbbdff5b1dff7bg23/bffff7f7fffdb9g15/7bdg15/7bffbfffbf3f3ffffffff",
  "f5f5ffdff3d1ffffff7g18/5ffdfdbf7fffdf5d55g14/3fdf5f1d3g147/7d5dff7ff7g21/dffbf7g27/1f7",
  "97ffff9ff3f7fffbffbff3fbg11/dffdffffffffbbf7g16/bfffffffbfffffbf9ff7g14/9bff3fbf7fffff",
  "ff3fffffffffbfbf7fffffffffdf5fbfff5ff7ff7g15/bfffffdg11/bf7fbg31/9g221/"]

/-- Packed bitset 12 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask12 : Nat := sunMask% [
  "g22/bffffffdg24/bfffffbfffbfffdfbdg29/d9g146/bg65/bbg33/ddg40/dg18/dfffffdfffffdfffffd",
  "fffffbg53/dfdg27/bfffffdffffdbbdfffdg138/7g35/3fffff3g23/3g34/bg11/bg20/9ffffdbfffbg25",
  "/9fffbfdffdfdbffbffffffffbfbg45/dffdg26/bfffffbf9dffffddg142/b9g26/9ff9g28/99ffffffffd",
  "ff9g29/bg35/bg12/dg16/bffffff7g35/bfffff3dg34/7fffffbg43/bg19/bdbg31/bfffffdfddg16/bff",
  "fdf9dg150/7g61/3fff7fffffff3ffffffffbffbfbg23/bbf7g30/bf9ff7g14/9bff3fbf7fffffff3g27/b",
  "fffdg43/bg31/bg221/"]

/-- Packed bitset 13 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask13 : Nat := sunMask% [
  "g20/dffdffff77g24/7fffffffff7fffdf75g14/dg14/d5g121/bg153/dffdffffffffdfdg15/dffdffffd",
  "dffdffdg12/bg52/dfdg33/d7fffdfbdfffdg138/7g35/3fffff7g23/7g67/bfffffbfffbg25/bg11/bg11",
  "/bg25/bff7g18/9ffdg26/bfffffbf9dffffddg31/dg35/dg11/dg36/bg17/dg35/9ffdffffffffdffdg16",
  "/9dffffffffdffdg78/5g23/7g35/bdffff3g79/bfffbf3g21/3ffffff7g18/7fffffbfffffffff77g14/b",
  "fff7fbf7g149/7g31/bg29/9g23/7fbg11/dffdffffffffbg35/dff7g14/dfff3fbf7fffffff7g11/bg13/",
  "dfbffffff7g72/bg221/"]

/-- Packed bitset 14 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask14 : Nat := sunMask% [
  "g22/bfffffddg22/bfffffffbfffbfffdfbg30/d9g113/bffbfffffbg22/7g15/bg37/7g11/bbbfff7g29/",
  "ddg40/dg18/dfffffdfffffdfffffdfffffbg53/dfdffffbg22/bfffff9fffffbbdfffdg136/7f7g33/7f7",
  "fffff7g15/7fff7fff7g72/dg39/dfdg12/bfbg45/9ffdg26/bfffffbf9dffffddg11/bffffbbg10/bffff",
  "ffbfdff3ff7g14/bffffffffdg26/1bffff3bffff9ffdfffbg28/b9g26/9ff9ffffffffdg19/99ffffffff",
  "dff9g29/bg35/bg12/dg16/bdfffff7fffffdg29/bfff5f1dg34/7fffffbg15/7g17/7fffffffffbg19/3d",
  "1ffffff7g18/7fffffbf7fffdf5d7g15/3fdfff9dg148/7f7fff7ff7g26/7g27/3f7f7fffffff3f7fffbff",
  "bffbfbg23/bg19/bfffffffbfffffbf9g17/9bff3fbf7fffffff3g25/7g27/bfffffdg13/7g33/9g221/"]

/-- Packed bitset 15 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask15 : Nat := sunMask% [
  "g20/dffdffffddg24/9g13/dfbdg29/d9g113/bfffffff7g23/7g53/7g13/bfff7g29/ddg40/dg18/dffff",
  "fdfffffdfffffdg59/dfdg33/dffffffbdfffdg118/7g17/5d7g40/d3g15/5ffffffd7g10/dg116/bg11/d",
  "g13/bg21/9ffdg26/bf3fffbf9dffffddg16/3g11/9ffdfffffdff3ff7g23/dffffffffdffdg14/1fffffb",
  "fffff9ffdffffffbg17/dffffffffdg26/9ffdffffffffdffdg16/9dffffffffdffdfffffdffffffffbg47",
  "/9g11/9fffdg13/1fffdf7fff7fffffff1g28/dffff1dg40/bg43/3f7g17/7f3ffffff7g18/7g15/77g14/",
  "3fffff3g150/d5dg27/dg32/bffdg14/bfffffffbg23/bg33/bf9ff7g14/dfff3fbf7fffffff3g13/7g11/",
  "dg11/7g35/7g33/bg221/"]

/-- Packed bitset 16 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask16 : Nat := sunMask% [
  "ffffff777f7ffffffffddffdff7f777f7f77g18/777g10/75f57g13/55f5g13/5fff5g109/bfffffff3f3f",
  "ffffffbfbfffffffffbf3f3g50/77f7fbfbfffffffbfff7fffbfffffbfffbfffffffbffdffffffbfbfffbg",
  "19/bg11/dfdg15/9ddddfbfdddfffffbffffd9fffffffffbfffffffffbfbffffffff77f3f77g18/777g27/",
  "3fff7f5ffdd7ffbfbf1f7d15g116/7f3g15/7f7fffffbg21/7g11/7f7g15/5f7ffd5f7g11/bg11/bg23/bg",
  "71/bfffffffb7g10/ddfdffff7ff7ff3ff7g18/bf3g11/5df5g12/bf3ffff51dffffffff9f7df5fffffff7",
  "3g10/d9ffdffffffff3ff7g31/77ff7g12/551dg10/bfff5f7df5g18/dfddfdfffff77f7ff7g18/777ffff",
  "fffffdffdf5g12/df5dffdffdfdfffffffffdfdffffff3fbfffffffffbfbfffffffff7fff7g19/3fbfffff",
  "ffffdfdf5g13/15ffdf7fbf7fffffff1fff5fffffffb7ff3fffffff9dfdfdffff3fbfff3g19/b7g29/7ff7",
  "g16/dfdbfffff3f3f3g15/7f373fffb7g18/773g10/7ff77g13/77f7f373f77ffbfbg14/73f7fffffffffb",
  "g11/3fbg20/73g11/7g17/bffff73f7fffbfbfffffbfffffffbfbg19/3g25/7g35/9d9dddffbfffffff3fb",
  "fffff7fffbfffffff9ffffdffff37ffff3g19/3g11/dfffd5g16/df1fff55ffffbf1fff15ffffffbf7ffff",
  "fffffbfddffff7ff7bf7g35/7ddg31/bffd9fffffff3f3fffffffffbfbfffffffbfbfbfbg33/7f7g15/3ff",
  "f3f3fffffffffbg113/"]

/-- Packed bitset 17 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask17 : Nat := sunMask% [
  "g20/dffdffff77g24/7g13/df57g14/dg15/5g121/bg99/bg17/bg35/bg11/dfdg17/ddffffddg107/dfff",
  "fbfbffffdg120/3g17/7g41/7g23/7g127/bg11/dg16/7g18/bfbg11/ddf5g14/bfffffddffffffffbffdf",
  "dg23/dg63/dg17/dfdg20/dg45/dffdg16/ddg26/bg47/3g11/dfff5g19/7fff7fffffff1g15/3g12/dfff",
  "f3g76/dfdbfffff3fbf3g17/37fffff7g18/7fbg13/77g18/7fff7g149/7g25/7g37/dg21/7fffbg12/dg4",
  "7/7g18/7fff7fffffff7ffffdffffffbg13/dffffffff7g72/bg221/"]

/-- Packed bitset 18 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask18 : Nat := sunMask% [
  "g20/dffdg30/7g31/dg15/dg308/dffffddg121/dg194/dfffffdg141/dffdg13/7g56/ddg11/dfdg23/dg",
  "63/dg17/dfdg20/ddfdg30/7g31/ddfffffdfdfffffffffdfdg30/7g23/7g35/7fff7fffffff5g26/dfdg8",
  "1/dfdg347/dg71/dg32/dg303/"]

/-- Packed bitset 19 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask19 : Nat := sunMask% [
  "g10/7ffffffffddffdffff77g55/ddf5g17/5g119/7g74/7ff7g104/dfdffffddg11/dg95/dffffffff7ff",
  "d5g119/7g17/7g41/7g15/df7ffdff7g139/ddg51/7g19/5ddffffffffdffdfdg19/ddffdg47/7g13/5dg2",
  "0/dg18/dfdg65/ddg17/dffffffff7g47/7g15/7g13/d5ffff7fff7fffffff5fff7g20/dfffdg83/dfffff",
  "f7fff7g17/77g24/77g11/7ff77g13/7ff7f77g152/7g25/7g36/dddg12/7fffffff7g64/7g18/7fff7fff",
  "ffff7fff7g21/dg85/dg71/7g145/"]

/-- Packed bitset 20 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask20 : Nat := sunMask% [
  "g19/ddffdg61/5df5g17/dg304/dffffddg68/777g31/7f7g11/5fff55g342/ddg36/7g29/7ffff7g13/df",
  "5g19/dfffdg61/5fdg14/dffdg22/ddfdg30/777g29/5dg17/dfdg54/7g30/7ffff7fff7fffffff5fff7g1",
  "06/dfdg199/7ff7g67/7g107/7g35/7fff7fffffff7fff7g21/ddg83/ddg87/7g129/"]

/-- Packed bitset 21 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask21 : Nat := sunMask% [
  "18f208dcdcccbabaaa113519fffffff33f33ff11009898d8ffffff103000g13/8ff89fffffff0100955564",
  "411100254f44f38f080f8dc8ebfbeea323089ffffff373fe2ff1080fabaeag25/8ff89b3f280f830897454",
  "c4ffffff30f480g108/18f10fffffffbabfaf103f0fffffff37ff2ffff4ffbabaefffffff18380g14/8bf8",
  "f9210fff0100f545ccf9410fff0f00f18ff01989f8dbabfab103f09ffffff777f67ff1f01989fc9ffffff1",
  "f7f01g13/8bf89921f05f0ff0fffffff585f0f1fff1118f8009898acfefeeeg12/333f22ffffff98f8c8ff",
  "ffff18bf00g13/9bf89fffffff8180976fe66101802d5fc443cf24f98bbcfbabaef51335fffffff333f7ff",
  "f12ff9f9bdfffffff12324g14/8bfcffffffff812cf5556ff12124f10f24f1af0429affcebefaee12f04af",
  "fffff33fffffff2629afacaffffff12f0g18/cb92f0f2f6f04bdef46652f04f36f042faf2f3babafefefef",
  "e50f0f8fffffff3fff2ff50f29898f8ffffff3131f5g13/cfffd9311fff333fbf454ff1010fb32f0f0f8f8",
  "1098f89fbafafef0f818g18/99f8d8ffffff54fcf4g13/8fffdb2fc10f0ff195cfc5411f91354fc55defcf",
  "cg13/6f4fcg14/54f4dfdcfcffffff57f5g21/654f4f654fd5e54f45f55f7fefcfc1bf0f0b998fcbbbafa1",
  "331f9ffffff777ff7ff32f2df98f8ffffff1f38f0g18/9312f0f110fd5554f45110f211f0f038f2f0b9999",
  "dbabaaa303008ffffff337f22ff3322fefeeeffffff3030f0g13/8bf99f65444f01019745464ffffff30f0",
  "00g108/18f02ab8988ebfbaaaf474feffffffb33ff3ff10029f98caffffff123002g13/abffb921202f01f",
  "0b54544e98d88a1ffc221af930deddecbebbfa13312affffff333f72ff1f209e99ecffffff1231a4g14/bf",
  "fb923128f2332bg18/9ff888dff88ebffaaf9ff888g10/aafff8fc9ff8e8ffffff9ff88ag17/bfff999fff",
  "889dffccc9ff88efff8983af2f298d88cbbfbfb307008ffffffbffffbff710098d8c8g25/cff89fffffff8",
  "f8895454541ff002ffffff5cf44fb9988cbfbafa103008ffffff333fafff1404d898c9ffffff567446g13/",
  "8bf999f1200f01009g12/10f000f8f988d8998cfabbaa513108ffffff733f33ff1148d899efffffff71351",
  "1g13/8bf89d35111ffffff5455445f5102d8f100"]

/-- Packed bitset 22 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask22 : Nat := sunMask% [
  "g113/eg15/d9g12/ag11/eg39/dfffffddg10/dfag109/8ffcg14/bffbg11/affffffffeg11/abfag26/89",
  "dfffddddfff9dg121/2g41/ag11/3g35/7fffff3g13/abfeffffffffbbg11/bg11/bg10/2f76g26/a37fff",
  "f77fff7f7g15/efffeg31/eg11/eg37/7f7fff7fffff7f2fffffffefffefffffffcfdfefffffff7fff2g20",
  "/37f7g26/37ffff55g11/5f2fafff3fbg11/aff9eg19/dg15/eg25/2fffffdffd7fdfd9ffffdf7feg17/ef",
  "ffeg20/dffefffffffff7g27/e57fffff7f7ff57f7fffffeffffffffbg23/7g23/3g29/17ffffdfffffb7f",
  "ffff7fffffff3g15/d8bg10/a3g23/bg27/5g17/5f3g217/afff2fffffefffffffbbfaafffffffbbffafff",
  "ffffeg14/e6g25/ebg130/efff6fefffefffffffdg65/cg15/efffffffcfdcg14/bffafffffffff7fbffff",
  "ffff9dg10/6776g27/55g17/5fff8fffag13/bfffefffffff3fff3fffffff8g11/3fff3g31/dfff7fffff6",
  "fffff3"]

/-- Packed bitset 23 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask23 : Nat := sunMask% [
  "g201/ddg10/dfeg194/9dffffdddffffdg256/bg53/bffffff7fffff7g101/7f7fff7fffff7f7g35/6g56/",
  "dg14/efffff7g89/7fffdfffffdf7g44/dffeg47/7g125/7g29/7g51/7g17/7f7g221/7g80/bg134/7ffff",
  "feg100/eg39/dg41/d5g17/dg37/7g59/7g12/"]

/-- Packed bitset 24 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask24 : Nat := sunMask% [
  "g129/dg71/ddg10/dfeg193/cfdfffddg128/6g89/7g19/effeg74/e77g11/7g101/7f7fff7fffff7f6fff",
  "ffffeg11/cfffefffffff7g54/7g20/efffff7g99/dfffeg42/dffeg47/7g449/7g295/cg25/dcg81/7g18",
  "/dfffffffeg25/7g63/7g12/"]

/-- Packed bitset 25 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask25 : Nat := sunMask% [
  "g129/dg25/eg39/dfffffdg13/eg194/ddffffdddg286/76g27/7ffffff7g107/7f7fffffffff7f7g21/dg",
  "13/7g20/77g28/77ffff55g11/5f7fffff7g89/7fffffffffdf7g44/dg12/7g28/77fffff7f7g11/eg32/7",
  "g23/7g29/57ffffdg12/7fffffff7g15/dg65/7g17/5f7g221/7g215/7g106/eg51/776g27/75g17/dffff",
  "fffeg17/eg11/7g59/7fffffeffffff"]

/-- Packed bitset 26 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask26 : Nat := sunMask% [
  "g202/dg176/eg29/cfffffddg128/6g53/7g35/7fffff7g121/eg47/eg37/7f7fff7fffff7f7fffffffeg1",
  "1/efffeg32/77f7g26/7g18/7f6g23/eg35/eg34/dg14/eg42/dffefffffffff7g27/e77fffff7f7fff7f7",
  "g62/7g29/77g11/7fffff7g327/efff7g52/e7g25/eg215/cg26/cg51/7f6g27/77g21/cfffeg17/eg67/d",
  "fff7g12/"]

/-- Packed bitset 27 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask27 : Nat := sunMask% [
  "fffffeffffeg65/dg23/eefffffffefffffeg11/efdg17/ddg32/dffdffffffffcfdfffffddg10/dg129/7",
  "7g52/cffcfffd5fff4f5fff55fffff77g27/dg18/dfdg15/7f77g13/dffdff75ffff5g12/7ffffffff7fff",
  "ff6g39/dg12/67g16/dg10/dfffffff7ffffeffffdf7fffffffeffeffffffff777g35/76g26/eg11/7776f",
  "fffffffefffefeg11/7f7g19/eg37/7g13/7f7fff7fffff7f6g19/6f7feg17/efffffefffffff7fff7g37/",
  "7f7fff6f7f6g23/eg35/eg21/d7g11/dg10/dfffeg17/7f7g22/dg12/7g22/77g10/57f7ff77f7feg437/e",
  "fff6g17/eg14/dffeg16/e6g25/eg170/dg32/cffcffffffffcffffff5fdg16/dg17/5g17/dcg15/7f67g2",
  "1/77g22/dfffeg17/7f7g18/eeg37/777fffffffff777f7g11/e"]

/-- Packed bitset 28 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask28 : Nat := sunMask% [
  "g109/eg17/eg65/cffffffffdg201/dffffcfdfffddg128/6g89/7g97/eg13/76ffffffffefffeg73/7g13",
  "/7f7fff7fffff7f6g19/efffeg83/6g23/eg57/dg23/dfffeg93/7fffff7g439/efff6g17/eg61/eg215/c",
  "g25/dg77/7g23/dfffeg77/77g10/77ff7g11/e"]

/-- Packed bitset 29 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask29 : Nat := sunMask% [
  "g109/eg17/eg53/dffdffffffffeffffffffdg194/dffdffffffffcfdfffddg128/eg39/dg41/dg19/7g11",
  "3/eg13/7f7g57/7g13/7f7fff7fffff7g21/6g83/7fff7g23/eg57/dg27/eg19/7g71/7f7fff7f7feg437/",
  "efff6g17/eg61/eg203/dffdffffffffcffffffdfdg34/dg105/7f7g57/7f7fffffffff7f7f7g11/e"]

/-- Packed bitset 30 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask30 : Nat := sunMask% [
  "fffffeffffeg89/eeg100/dg206/cfffffddg128/6g53/7g157/efffeg13/7f7g57/7g13/7f7fff7fffff7",
  "feg19/6f7feg31/7fff7g45/7f6g23/eg35/eg34/dg14/eg17/7f7g22/dg12/7g22/77g11/7f7fff7f7g43",
  "9/efff6g17/eg34/e6g25/eg294/7f6g50/eg17/7g59/77g14/7g11/e"]

/-- Packed bitset 31 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask31 : Nat := sunMask% [
  "g100/eg26/eg20/dg32/dffdffffffffeffffffffdg194/dffcffffffffcfffffdg54/dfdg32/dffdfff5f",
  "fff5g12/7ffffffff7fffffeg94/eg120/eg13/7f7g19/eg37/7g13/7f7fff7fffff7feg19/6g21/efffff",
  "eg59/6g82/7g11/dg14/eg17/7f7g71/7f7fff7f7feg437/efff6g32/dffeg43/eg170/dg32/dg11/cffff",
  "ffffdg53/cg41/7g26/eg38/eeg37/7f7fffffffff7f7f7g11/e"]

/-- Packed bitset 32 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask32 : Nat := sunMask% [
  "fffffeg12/ddfffdg14/dffffddfdcfffffffefffeg25/4574df5d77fffffeefcffdfffffcdg17/dg16/dd",
  "ffffeg35/ddffffef7fffd5g10/d5g112/eg41/eg41/eg19/ddffddg12/ddfffdg14/dfddfddfddffffff7",
  "f7ff7g18/dfdf55f5ff5g13/5fff55ffffccfeg35/effccfffffffefffeg29/dfefffeffffefdfffddg109",
  "/effeffeg11/eg20/effeffeffffffffef7g21/7fff7fff76ffef777ffffef76f777g18/ddfffdg14/dfff",
  "fddffdfffffff777f7g19/757ffff77fff777fffffffff7f7f5fcfffeg13/cfffeg19/dffdffffffffefff",
  "eg19/7ff57f4ff5ffdffdeffffff54ff7fdeg17/efffcg14/dffdffdffcffffff77f7g22/57f5f657fd5ff",
  "7f4fffffffefffcdffffcg38/dffcffffff7f7ff6g18/dfdffdf557fdg11/e55f7f4fcfffcg34/effeffee",
  "fffffffefffeg22/ddfefffffcfffcg11/cg109/dffeffeg11/cg18/dfcfffffcffffffff67g22/75f7ff4",
  "5f4ff45f5fffffefffff7ffefffdg32/dffdfefffdfffffffef7f7g21/77dfef76g19/dfffdcg12/dffffc",
  "g22/ecg11/eg23/dffffefdfffdcffffeefffffefefffeg13/dg20/cg47/cf767776fffffeffffffdeffcg",
  "13/deg20/cffeffcfffffff7677g28/77g14/dfffdffcffccfeg10/ddfffcg14/dfcdfcdfeg31/dfdfdfff",
  "ffffdcdfdcffffeedfffdd"]

/-- Packed bitset 33 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask33 : Nat := sunMask% [
  "g86/7g116/7g11/7g235/dg36/7ff7g25/7g21/7g309/7f7fffffffff7g21/dg36/77f7g26/77ffff77g11",
  "/7f7g19/dg23/dg41/5fffffdffdg57/dg10/7f7g28/77fffff7f7g68/7g29/77g17/7g274/7g35/7g74/7",
  "g320/77g28/77g128/"]

/-- Packed bitset 34 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask34 : Nat := sunMask% [
  "g87/7fffff7ffffffeeg10/cg35/dg41/dg11/dg248/dg18/dfdg15/7ff7g20/df57f5g21/7fffffeg217/",
  "eg11/eg35/eg23/7fff7fffffffff7f7fffffffff7f7g59/7g19/7f7g23/7f7feg17/cg59/7ff5ff4fffff",
  "dffdg14/eg17/efffeg20/dg10/7g24/57f7fe77fffff7f7g11/eg56/7g29/77g17/7g219/dffeg51/7g23",
  "/dffffd7ffffdffdg14/eg36/dg20/7g25/eg149/dg20/dg54/7g16/cg35/cg15/7g29/77g21/cffcefeg1",
  "1/dfffeg14/dfcfffdg35/dfdffffffffdffdg13/"]

/-- Packed bitset 35 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask35 : Nat := sunMask% [
  "g18/ddfffdg61/55f5ffdg14/dg379/7f7ff7g28/7g13/5fff57g309/7f7fffffffff7g20/ddfffdg32/77",
  "f7g26/77g17/7f5g19/dg65/5ffdffdffdfffffffdg28/dg30/77g30/57ffdg16/dg54/7f7g28/7f7g14/5",
  "ff7g109/dg127/dg65/dffdffdffdg70/7f7g27/77g109/dfffdg32/dg174/77g128/"]

/-- Packed bitset 36 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask36 : Nat := sunMask% [
  "g85/df75ffff7g18/dg35/dg41/dfffffff7fffdg11/d7g220/dg33/dfdg13/7f7ff7g28/5g13/7fff57ff",
  "ffdg97/dfffdg196/7fffff7f7ffffff7ff7g57/7fff7g27/7g17/7f7fdg17/dg62/dff5ffdffdffdfffff",
  "ff57g58/77g24/dffff777ff5ff7f7g66/7f7ff7g20/dfffff7g15/5ffff7g82/dg134/dg78/dffffdffdf",
  "fdffdg72/7g28/7g146/dg20/dg47/df7ff7f7g66/7f7g29/7g22/dffdg13/ddg18/dfdg37/dfdfdffffff",
  "fddg10/dfffdf"]

/-- Packed bitset 37 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask37 : Nat := sunMask% [
  "fffffffffeefffffefff77g54/eg10/7fffff6c5ff76e7fffefffdfefdffffefffffeffef6g17/6d5fffeg",
  "30/cdfff6cffef7fffdf6cg10/6f5g121/efffff67g24/eg11/eg15/effeffffefffefefff6ffeff777g24",
  "/eff4g18/5f5dffdffdffffffff7fe7g13/effcdff5fc5f4g12/7fffffff75fffefcfefefffefffeg27/ef",
  "dg41/dfffffffffeeefffffdg111/eg15/7f6g17/6f7fffefffffffff7feg21/7fff7fff6fffff7f7f7f6f",
  "ff7f6fffffffffefffffefffef6f6g17/6f6g13/7g23/7f7fff7f7fffffffff7f6fffff6f6feg11/efffff",
  "6feg33/5feg15/efffff6ff5ff4fffffcffdff7ff7ff4fe7ffefffcg13/6f7g22/dffcfffffff7g35/ef7f",
  "6fff7f7fefffcfffefcfffefffffffeff7g17/7effffdefcffffffff7ff6g20/7ff7fffefffffefcff7ff6",
  "fffef4g217/cfffefefeffffffeg27/defeffffffff7ff7g13/efffffedff6fcfffffcffdefffffffffef6",
  "fefffdffffeffefffff7g18/dff5fffffdfffffff7ffe5g19/effedf6g151/7g16/775dffdffdg25/efffd",
  "fffffffcfffdf4f6ddfff6g29/eg16/7e45fffefdffffffff7ee7g16/ddfffe67fffefdg15/e7dfcfffcfe",
  "ffeffffffff577g17/74cffdg10/57ff5g13/efffdf75755fffffff5f7c4g10/7c"]

/-- Packed bitset 38 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask38 : Nat := sunMask% [
  "g10/efffffffff77g65/7fffff7dfff7fe7g46/dg35/cfffffdg11/dg140/eg53/effeffffffffefffffeg",
  "35/dg18/dfdg15/7ff7g16/dfff5fd7f5g12/7ffffffff7fffffeg229/7f7g57/7fff7fffffffff7f7f7f7",
  "fff7f7fffffffffeg11/6f7g33/7g23/7f7g15/7f7fffff7f6g82/5g11/dg14/eg17/6f7g22/dffeg43/ef",
  "7f6fff7f7feg24/7g35/7g23/7g244/dfffeg41/effffffff7ff7g20/dff7fdfffffcffdeg11/7feg36/dg",
  "19/e7g25/eg170/dg32/eg17/6g56/cg15/7feg50/cfffffeffeffffffffdg20/cfffdg28/effffffdfdff",
  "ffffffdffdeg11/e"]

/-- Packed bitset 39 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask39 : Nat := sunMask% [
  "fffffffffeg10/77g65/7fffff7ffff7ee7fffeg42/dg35/cfffffcg11/cg140/67g24/eg11/eg15/effef",
  "fffffffefefff6ffeff777g27/eg18/7g19/eg14/effefff7fe7f6g12/7g54/eg53/eeg154/7f7g41/7fff",
  "7fffff7fffff7fffff7g21/6f6g17/6feg55/7f6fffff6f6g21/eg35/eg24/7g11/dg10/efffefffeg13/7",
  "f7g69/ef7f6fff7f7feg329/efffefffeg34/defeg31/edff6fcfffffcffdefffffffffef6g41/7g16/eg2",
  "3/effeg170/dg44/cfffffcffdg51/7fcg17/eg17/dfffffeg26/eg37/7eeg31/efffff7f7f7fffffff7f7",
  "f6g11/e"]

/-- Packed bitset 40 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask40 : Nat := sunMask% [
  "g20/77g65/7fffff7ffff7feg12/dg33/7d5g39/7cffff7fffff7dg12/5g235/6g18/7f7g15/7ff7g20/7f",
  "e7f6g12/7g14/dfeg39/dg41/dg10/effffffdg147/7f7g41/7fff7fffff7fffff7fffff7fffffffffeg11",
  "/6f7g17/7g15/7g23/7f7fffff7fffffffff7f7fffff7f6feg17/6g59/6ff7ff4fffffdffdffffffff4ff7",
  "ffeg17/6f7g25/efffffff7g35/ef7f6fff7f7fefffcfffffcg14/7g17/7fffffdffcffffffff7ff6g20/7",
  "ff7g11/eff7ff6fffff4g221/efeg39/eg31/edff6fcfffffcffdeg11/7fffffdg41/dg11/7g23/dfeg151",
  "/7g16/775g50/ef7g52/7f4g15/7g25/eg26/cfffdg13/dg20/cdffdg35/dfdg12/cg11/c"]

/-- Packed bitset 41 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask41 : Nat := sunMask% [
  "fffffffffeg10/77g54/eg10/7fffff6ffff7eeffffeg42/ddg34/ddffffdffffffffdffdg12/dg128/7g7",
  "7/77g24/eg21/7f7g17/eg14/effefffffe7f6g12/7g12/efffefefffeg33/dg41/dfffffffffeeefffffd",
  "g147/7f7g41/7fff7fffff7fffff7fffff7g21/6f6g17/6feg37/7g17/7f6fffff6f6g21/eg35/eg24/7g1",
  "1/dfffff7ffffe7ffefffeg13/6f7g69/ef7f6fff7f7fefffffffefefffefffffffeff7g17/7effffdffcg",
  "11/eg27/efffffefcff7ff6fffef4g217/efffefefeffffffeg30/eg25/efffffefff6fcfffffcffdeffff",
  "fffffef6g13/efffff7g39/dg23/df6g170/ddffdffdg29/dfffffffcfffdfcffddg50/7f45g16/eg17/df",
  "ffffeffffffdg17/dfeg17/dg19/74cffdg28/efffdf7f7d5fffffffff7f6g10/7c"]

/-- Packed bitset 42 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask42 : Nat := sunMask% [
  "f6f666d4df45ddf464dcdccdf4f644fffffff7f666fffffff7f777d5d464fffffffefffefcdf46ffffffd4",
  "d447f6f766d5f4cdfff654f67666555f465df664fcdccc545464ffffff5fdf44fffffffcdcec555466ffff",
  "ff7f77f6f45f6455555d76766674544457d44c7fff767f77f6df55445df544g18/74dd4fffffff765544df",
  "f565fffffffefffef45f6455554455554674754455d54c7ff5f476766f545466dff666dcfceededcfeffff",
  "ff54d466ffffff76546655d576ffffff7777f6ff5f66545476d4746f7f546655f56e5ff47676f667ffffff",
  "5df445dcfccd5cf4c5fffffffcfccdffffff74f54555f465ffffff76f777f6ff6f56f44576fe67fefccf57",
  "f46d5ff455fefeeeffffffddfcdcdcdccedcdcccg19/cdcecg13/efffefcdfccdedcccfefefefcdcccffff",
  "ffdffcdc767f6676766f7ff666fefeee7f7666ffffff76f66efffffffefefe777666ffffff767776f77f66",
  "7e766e76766676f67677f66efffefefeffeefcddccfdfdccfcddccfcddccfffffffcddcdfffffffefffeff",
  "dfecg13/cffccfcddccfcdddefcdfccfdfdccfffffef67777f55475ddf455dcdfddff54d5ffffffd4d455f",
  "ffffff45f5fdf54f5ffffffff77fff45f55f45457df5457ffffffd5d55dfff4557677765455445df444dcd",
  "ecc5c5644ffffff5cdc6cffffff7fd555555464ffffff7e7776f55f555454447455f6f4544c75df4c5ff45",
  "476776fffffff5df44cdfdccc55555dffffff54d44cffffff74544c555f7dffffff76777ef45f4fd5546ef",
  "f545effffff55f45c5ff45c77ff6f77f7ff5df4fffffeef55f44fffffff55f4ffffffff75f55f55f4effff",
  "fff7ff77ff7ff6f75fc4f55f55f7ff76fffffff5ff45ffefffefcdfdcfdffccfcdfccfddfddfffffffeffe",
  "eg13/dffecfffffffefffefddfccfcdfdcfeffeffcdfccfddffdffffdc7676665474f45df444dcfcccg12/",
  "76f66fffffff767447557464ffffff767776f4ff4cffffff5475467575f5f5f44cdffcdcf7f7ff55f55f5d",
  "f55fddfddfd5f5ffffffff55f55fffffff75f7df5df57fffffff77f77ff5ff7f55f5ffddffdf75f75f55f5",
  "5f5ff57f7676665f5d555df4f4ffffff555555ffffff55d444ffffff7454f4dddcfcffffff767776f45fc4",
  "ffffff545446745444ffffff7ff47476766f5454445ffc44fcfcec545444ffffff55d6feffffff745f4455",
  "5464ffffff7677f7f45f44ffffff5455c6747c6455d44c5ff654767667f4744e5df666ddddg14/74d446ff",
  "ffff745666555466ffffff767776f45f4654f4465f54f6745ff6dddccedffcde7e7e7fff7efffff67ffefe",
  "fffe76g11/67fffffff7f767f7f7e7fffffff7f7f7ffeffff7e767f7e76ff7ff67f7ff77ffffeg110/"]

/-- Packed bitset 43 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask43 : Nat := sunMask% [
  "g28/ddg43/dffdg19/ddfffdffffdg117/7f7g38/7g23/7ff7fffffff777f77g12/7g31/ddg22/dff7fdg1",
  "5/7fffff7g15/dfffdfdfffffdg51/5ff7ffdfdfdfffffff7fffff7ff7g16/ddffffdfdfffdg116/7f7f7g",
  "15/7f77g40/7fff7f77ffffffff7f77g77/dg16/ddg21/dddg63/dg10/7ffffdffdfffffffff7f77ffffff",
  "dddddfffff7fffffff777g20/dg20/dff5fffffdg13/57ff5fffffff77ffff55ffffddffdg33/ddg20/ddf",
  "fffdg17/dffdg19/ddfdffdffddfffffff77g41/5ff7ffdfdg18/7fffffff7fffff7fff7g39/dfddg43/df",
  "fddg36/77g46/7dfffdfffffff7fff7f5fffdfffffff7fff7f5fdfffdfdfddg137/7f7f77g19/77ff7g13/",
  "77ff7ff7ff7ffffffff7ff7777f7fffffff7fff7ffffffff7ff7g38/5df7g20/5ff5dg12/75ff7fffffff5",
  "fff5g51/5ff7g14/7fffff7fd7g24/dfffdg53/7g17/7g13/7fffff7fff7g121/"]

/-- Packed bitset 44 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask44 : Nat := sunMask% [
  "g29/dg46/dg24/dffffdg243/ddg65/dfffffdfffffdg59/dfdg16/7g16/dfffffffdfffdg136/7ff7g40/",
  "7fff7f77g89/dg16/ddg21/dddg63/dg40/ddg37/dg23/7fffffdg14/7ff5g14/5fffffdffdg33/dg68/df",
  "fdg60/7g23/7g17/7g39/dfddg46/ddg272/7f7g21/7ff7g48/7g57/7g23/7dg12/7fff7fffffff7fff7g5",
  "1/7ff7g14/7fffffffd7g24/dfffdg217/"]

/-- Packed bitset 45 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask45 : Nat := sunMask% [
  "g28/ddg67/dfffdffffdg117/7f7g38/7g34/7f7g47/ddg65/dfffdfdfffffdg51/7fffffdfdfdg33/ddff",
  "ffffdfffdg118/7f7g15/7f7g41/7g15/7g80/dg39/dddg63/dg28/7g10/dddg16/7g20/dg29/dg26/7fff",
  "fddffffddffdg33/dg27/dg40/dffdfffffdffffffff7g42/7g34/7fffff7fff7g176/dg35/dfdg148/7f7",
  "g61/7f7f7fffffff7fff7g91/7fff7fffffff7fff7g51/7g17/7g33/dfffdg217/"]

/-- Packed bitset 46 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask46 : Nat := sunMask% [
  "g76/dg20/dfffdffffdg158/7g215/dg26/7g16/dfffffffdfffdg136/7ff7g40/7fff7f77g89/dg16/ddg",
  "21/dddg63/dg18/dg21/dddfffff7g75/7ff7g13/55ffffdg37/ddg20/ddg25/dg19/dg60/7g26/7g17/7g",
  "89/ddg270/7f7ff7g44/7ff7g12/7f7fffffffff7g81/7dg12/7g11/7fff7g51/5g17/7fffffffd7g24/df",
  "ffdg217/"]

/-- Packed bitset 47 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask47 : Nat := sunMask% [
  "g96/ddffffffffdg119/7g38/7g52/7g162/dg43/dg11/dg277/dg39/dddg63/dg10/7g29/dddfffff7fff",
  "ffff7f7g41/dg40/ddffffdg37/ddg21/dg45/dg17/7g42/7fffffdfdg32/7fff7g176/dg35/dfdfffdfdf",
  "ddg137/7f7f7g61/7f7f7fffffff7g95/7g11/7fff5g51/5g51/dfffdg71/7g19/7fff7g121/"]

/-- Packed bitset 48 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask48 : Nat := sunMask% [
  "g10/7fffffffdddffdg25/7fffff7fff7g25/5df57f7ff7g11/55g116/7f7g37/77g35/77f7777ff7fffff",
  "ff7ffff7ffffff7fff7ffffffffdg28/7fdfff7ffff7g18/ddddfffdfdff7fddffffffff5ffd77g18/ddff",
  "fdg24/75fdff77fff7g28/77fffddfffffff5ffd55g235/ddffdg55/dddfdffdddffdffdg23/7fffffffdd",
  "fffdg25/55fffff7ff7ffffffff7g10/ddddfff7f77g15/d55ffffff7f7fffffffffdddffdg24/7fddg16/",
  "7ff7fffffffdddddf55dfffddddfffffffdffdfdg18/dfdffdg24/775fff777g11/7f7fffffffdfddffff5",
  "d5g13/7ffd5dffffff7g41/75fdff77g14/7g14/5fdff7fff7fffffff5fff7g20/dfffdg83/dg114/7g11/",
  "ddg29/5ffff7g23/ddfffffdffdf75ff5g10/dg51/ddg34/57df7775g13/77ffffff7g12/dg28/7fffff77",
  "g29/7ffff75ff7fffffff7fff7g19/dddg28/55g40/75fffffffffdffddfffffffff7g39/7f7g17/7f7g15",
  "/7fff7fff7g121/"]

/-- Packed bitset 49 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask49 : Nat := sunMask% [
  "g19/ddffdg82/dg267/dg42/dg11/dg51/5ffff7g38/ddfffffff5ffdg237/dfffdg102/ddg48/7g17/7g2",
  "9/7g10/ddffdg26/dg34/77ffffddfffffffffdg23/dfdg29/dg54/dffffffff7g42/5ffff7g15/7g14/7f",
  "fff7fff7fffffff5fff7g20/dfffdg390/7fdg13/7g91/7fff7fffffff7fff7g19/dfdg29/5g51/dfffdg7",
  "1/7g19/7g125/"]

/-- Packed bitset 50 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask50 : Nat := sunMask% [
  "g19/ddffdg61/ddf5fffff7g11/ddg270/7g35/7g15/7g55/77g32/7ffffddfffffff5ffd57g235/dfffdg",
  "63/ddffdg34/ddg36/7g29/7g18/df5g19/dg65/57dfffdfddfffffffdffdg22/dffdg30/777g29/5dg14/",
  "7ffdfdg54/7g30/5ffff7fff7fffffff5fff7g108/dg127/dg68/dff5ff5g103/7fdg69/7g35/7fff7ffff",
  "fff7fff7g103/dffddg87/7fff7g125/"]

/-- Packed bitset 51 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask51 : Nat := sunMask% [
  "g19/ddg85/dg117/7f7g38/7g52/7g131/dg74/dffffffff5ffdg237/ddffdg94/7g39/5g17/7g37/7ffff",
  "fff7f7g10/dg30/dg40/ddfdg33/dg29/dg54/ddfffffff7g42/5ffff7g35/7fff7fffffff5fff7g20/dff",
  "fdg349/ddg39/777g13/7g91/75g10/7fff7g50/75g51/dfffdg71/7g19/7fff7g121/"]

/-- Packed bitset 52 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask52 : Nat := sunMask% [
  "g18/dddg73/7g11/5g157/77g40/7fff7fffffff7ffff7g157/7ffff77fff7g33/ddfffffff5ffd57g235/",
  "ddg110/dg26/7fffff7ff7g46/77g18/ddg28/7fdg17/7g22/ddfdfffffffdg25/dffdg26/5fffff7g13/7",
  "g34/dddg49/5ffff77g14/7g19/7fff7fffffff5fff7g108/dg127/dg29/5g40/7dg13/dg51/ddg39/7g16",
  "/7g54/7g35/7dg10/7fff7g50/75g41/5g63/7g167/"]

/-- Packed bitset 53 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask53 : Nat := sunMask% [
  "fffffffcdfcffffffffeffeffeg48/dfcg14/effffddg13/eg95/eg18/7g37/77ffffffff7g17/7eg142/7",
  "g14/effeg26/cffcg38/efcfffffeg229/effddccfffffffeffeefefffeg19/efffffffffcg16/ccg34/7f",
  "ffdg41/5fdffffdg10/7fffffdfdg21/dddg11/7ff55f5ffffffffeffeffefedg19/7fdfdfffff7g11/7ff",
  "f5f5g14/45e5g35/ee7ffd5g20/cdfcg14/7ff7fffdfcg24/eg13/7g41/5ffffffffeg17/7g17/7g20/ddf",
  "fdg47/dg14/dg40/cfcfffffffffefffeg31/dg21/dg13/dfdfffdfcfcg114/7ffef6fffff7g12/7f7ff7g",
  "19/eg24/7ff6g12/7f7eg21/55f5cg13/6fc5cg18/7e7ffffdfffcffffffff7fffffff5cg12/7g22/7g44/",
  "7ff7ffff7g17/76g23/eg31/eg22/7g21/7g19/7fff7g121/"]

/-- Packed bitset 54 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask54 : Nat := sunMask% [
  "g76/dg19/ddg167/7g215/dffdg40/dg289/dg16/ddg87/dg10/7fffffffdg21/dddg81/7g16/77g42/ddg",
  "20/ddfdg23/dg80/7g26/7g17/7g361/7f7ff7g44/7ff7g12/7f7g65/7g17/7fffffff7dg12/7g67/7ff7g",
  "23/7g100/7g19/7fff7g121/"]

/-- Packed bitset 55 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask55 : Nat := sunMask% [
  "g76/dg19/ddg166/77g26/7g188/dg43/dg289/dg16/ddg87/dg10/7fffffffdg21/dddg57/dg23/7g16/d",
  "dg39/7ffd5g21/dg19/7fffffdg80/5g26/7g17/7g176/dg21/dg13/dfdfffdfdfdg138/7ffff7g47/7g12",
  "/7g65/7f7g17/7fffffff5dg12/7g67/7g26/7g78/7g21/7g145/"]

/-- Packed bitset 56 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask56 : Nat := sunMask% [
  "g13/dfdffdddg203/7f77fffff7g30/77f7fffff7f7g30/7ff7f7g138/dg30/7f7g14/77f7g23/dff77f77",
  "g22/dg11/ddg20/ddg40/dddg238/7f7ffff5f5fffffdff75ddg20/7fffff77f7fffffffff7g11/dg18/7g",
  "15/7ffffdf7ffddffffdf775g19/7fd7g14/7f7f7g20/ddddg28/7fdffdffdg26/5fffff7g12/77g10/dg1",
  "7/77g20/df5ffffffff7ff7g20/77ffff77f7ffffffff7ff7fffffffffdg10/7ff77g26/dfffffdg59/dg4",
  "1/dfffdddfffdg67/dfdfdg30/ddffffdffdg21/7f7g26/ddfdffffffff75f7ff77f77g17/77fffdf5ffff",
  "ff7fd555g19/ddg39/77f777g20/7ffffffdfffffffff7f55g21/7fff77g10/7777g20/75fdg29/7f7g31/",
  "777ff7777f7g96/7fffff7g11/7g149/"]

/-- Packed bitset 57 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask57 : Nat := sunMask% [
  "g18/dddg205/7g37/77g184/dg74/dg29/dg33/ddg40/dfdg245/dg34/7g65/7ffffdfffffdg28/7fdg17/",
  "7g22/ddfdg33/dg29/dg19/7g50/dfdg32/77ffff7g35/7fff7g32/dg319/dfdg31/ddg65/7g41/7g17/7g",
  "21/7g67/7g105/7g167/"]

/-- Packed bitset 58 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask58 : Nat := sunMask% [
  "g233/7g72/7ffff7g213/dg29/dg33/ddg40/dddg245/df5fffffdg26/7fffff7ff7g21/dg39/dfffffdg2",
  "8/7fdg17/7g22/ddfdg30/dffdffdg26/5fffff7g13/7g10/dg39/dfdg32/7fffff77g23/dg10/7fff7g26",
  "/dfffffdg59/dg154/ddg58/ddfdffffffff7dg31/dfdg31/ddg72/dg38/77g34/7dfdg31/7g32/7g105/7",
  "fffff7g161/"]

/-- Packed bitset 59 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask59 : Nat := sunMask% [
  "g233/7g33/7fffff7g32/7ff7f7g216/77f77g22/dg11/ddg20/ddg40/dddg351/df7fffdffffff77g20/7",
  "fd7g14/7f7g22/ddfdg134/df5ffffffff7ff7g20/7g17/7ff7fffffffffdg10/7ff77g26/dfffffdg59/d",
  "g259/dfdg31/ddg82/7f5g22/7fff77g11/777g20/7ffdg31/7g32/77ff7f77f7g96/7fffff7g11/7g149/"]

/-- Packed bitset 60 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask60 : Nat := sunMask% [
  "ffffff9dd99f1d551f55519f3f733fffffff35513fffffff75511f37733f9fff9f95511fffffff9ddddff5",
  "515fbff33fd5719f9ddb9f9df99d9d9f9dbfbbffdd999d9db99ffffffffd999dfffffffd999fbfbbbfdf9f",
  "9dbdb99dffffff9d9dddffbbff9d99dfddb99f9d999dffffffbfbbbf3f33b7g18/373337ffffff77337f37",
  "b3373f3f37b73337ffffffbfbffff7337f3f3337ffffffbfbbff3f3737bfbfbfbfbfffff3fb73f7737ffff",
  "ff3f3737ffffff7f373f3f37373f3f3f3f3737g14/bfff3f3f377f373f3fb777175f179f999fdfdddf5711",
  "97df999fffffff1f191fffffff77119f3773373f9f17g12/bfbfffff195f9f9d9f57713f17d117f71515fd",
  "9dfd9d1515f7559f1df717g18/75151fffffff1f1f95551515ffffffbfbffffd15ff1d151d553517559515",
  "559f159f999d3f33b7559195f51f17ffffff151195ffffff75199f3f33371f1f95557555fffffffd9dfdfd",
  "9fdf1d1115d531179d999d1591959df99d9d91955595d7159197ffffffb7b3f7fffffff7999f37b3bfff9f",
  "951591d5ffffffdd9dfdf591dffd919555b59f17f19dffffff9dfd9d1d3115557fd5153117ffffff557555",
  "ffffff75311ff733371fff1557b195ffffff9dbdddf5315fffffff55315fffb155ddfdffddff9f5df55f55",
  "f1bf55f1ffffffff55f11fffffff75f1fffffbbfdfff9f5df31ffffffffdfddff5f15ffdfd9fffffff55f5",
  "5f5f51d59fdddd1fff55f751f5175157ffffffff5175ffffff77515f377f771f5f551fd155fffffffffdfd",
  "ff515fffffff577557f7d1551515159d9dddfd5557551195353397ffffff351915ffffff75111f373b375f",
  "5f55151115ffffffbd9dddf5115f1f31155d3f171d95f5fffbfdbdfbddfdf9ddfdfbddfff9dfffffffbff9",
  "fdfffffffff9dfbffbffbfffffbdf9ddfffffffdffddfffbfffdf9dffdfddfbdf9fdg108/1511159df99d1",
  "d1f1555119555b9f7ffffff151115fffffff5131f3f33bf1f1f15g12/9dddfdf5195f1d139d55311715953",
  "51fb11d9dd99d1d99955591951d9117g18/75999f77f7f71f9f1515911fffffff9d9dddf7b37f1d9ff577b",
  "337f591f555f55fdffdff5dfd7f75f5df55f55fffffff57f5ffffffff75f55f77f77f5fffdf55f5fffffff",
  "fddfddff5f5df5dfd5f55f55f77ff7ff557559d999d1d11f57733f7551117ffffff555555ffffff7511fff",
  "fffff1f1f35g12/9d9dddfd11df1d1115ffffff1591153f3f77bfbfffffffff7f3fbfbfbfbfffffff7f7f7",
  "7ffffff7f3f3f3f3f377f3f373f3f77ffffffbfbfffff3f7f3f3f377f7ff7bfffbf1511fd9d999d9dd11d5",
  "5119d9df99g19/75111f37333f1f3f1g13/9d9dddf7337f5d55fd5f311f15951d"]

/-- Packed bitset 61 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask61 : Nat := sunMask% [
  "g12/5df7ffdddg33/777g28/5575ffff77fffffffffdfdg271/7f7ff7ffffff7f77f7g18/7fff7g10/777f",
  "fffdfffffffdfffffdfdg33/777ff7g26/5f5fdfffdfffffff5fdf57ffffddffffffddg71/ddfffddffdff",
  "fffffdfdfddg109/dffdffffffffdfff7fddg33/7g11/77f7f7g13/5d7dffdf7f7ffffff7ff7g14/ddfff5",
  "ddfffdg31/77ff7fffffff7f7f7g10/ddfd775g16/755fdg10/5df7ffddg62/dff5ffdffdffdfffffff5ff",
  "7ffffffdfffffff5ffff5ffdffdg30/777fffffffff7ff777g11/dff575g15/dfddfdfffdfffffffdf7f7g",
  "36/777ff7ffffff7f7777ffffffffdffdf777ff7ff777ffffff5ff7f5fffffdfffffffdfffdg64/ddfffff",
  "ffdffdg12/dg109/dg11/dffffddg34/7g30/dffdf5dffdfffffffdg17/5ffff5g36/77fff7g25/7f77fdf",
  "fff5g13/dg10/5ffffffdg34/77g10/77g19/7ff5dff5fffffff7fff7g13/7ffff7g68/dfdfddfff5fffff",
  "f5fd7fdg54/7f7g29/7g129/"]

/-- Packed bitset 62 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask62 : Nat := sunMask% [
  "g18/ddg65/5d75ffff77g11/dg271/7f7g33/7g14/77g55/7f7ff7g26/7f7fffffdfffffff7fff57g235/d",
  "g68/dffdg34/ddfffdg32/7ff7g25/d77g17/7f5g19/dg65/5ffdffdffdfffffff5g28/dg30/77g30/57g1",
  "9/dg54/7g30/7f7ff7ff77fffffff5ff7fdg91/dg15/dg127/dg65/dffdffdffdg98/7f77g73/7g35/5fff",
  "5g11/7g92/dfff7g98/7g129/"]

/-- Packed bitset 63 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask63 : Nat := sunMask% [
  "g12/5ffffffdg65/5f7fffff77g283/7f7g105/7f7ff7g28/7g252/7g69/7fffff7g31/7g37/7fff7g27/7",
  "g21/dg10/5ffffffdg62/dff5ffdffdffdfffffffdg59/77g27/dg23/dfffffdg11/7g36/7f7ff7g25/7ff",
  "ff7ffff7ffffffdffffdg82/dffffffffdg209/dffdffdffdg30/5g37/7fff7g25/7ff7g215/dffdfff7g6",
  "6/7f7g159/"]

/-- Packed bitset 64 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask64 : Nat := sunMask% [
  "g12/dfffffdddg64/5d75ffff77g283/7ffff7g102/77fff7g28/5fffffdg25/ddg71/ddffffdffdg246/5",
  "fffffdg32/7ff7g22/dfff777g31/5fffffddg62/dff5ffdffdffdg30/dffdffdg32/7g29/dfdg32/dfff7",
  "g36/77g27/df7ffff7fff77g25/dg221/dg65/dffdf7dg28/dffff5g77/5g24/5g41/7g32/7ff7dg28/7ff",
  "ff7g68/dffffdg102/7g129/"]

/-- Packed bitset 65 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask65 : Nat := sunMask% [
  "g55/7g29/5f7fffff7g284/7f7ff7g102/7ffff7g28/7g23/ddffffffdg72/dg255/7g41/7g27/77g20/dg",
  "10/5ffffffdg65/5ffdffdffdg17/dg12/5g65/dffffdg20/dfffdg11/7g36/7g35/7fff77g94/dfffffff",
  "fdffdg206/dffdf5dg28/dffff5g67/7ff7g139/7ffff7g70/dfddfffdg66/7f7g159/"]

/-- Packed bitset 66 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask66 : Nat := sunMask% [
  "g12/5fffdf7f77g38/dfffdg13/dffffffff7fffff77fff77fffffffffdffddg32/dfddg20/dfddg16/dg2",
  "1/dfddg128/7g41/7f7g33/777g45/7f7g19/7fff7g23/7fffffff777g13/ddffffffdg47/dfffdg20/dg1",
  "6/dddfddg122/dff77g20/7f7g20/dg17/dffffff7fffff7ff7ff7g20/7ffff77g20/77g19/7fff7g20/7f",
  "77fffffff77f7ffffffffddg10/5fffdf7ff7g42/dg26/dffdffffffffdg25/7g38/7fff7g18/dffffdfff",
  "ffff77f777ffdfddddfffdffffffff5ff7ff7g17/7g21/5f5ffdg24/5ffff57f7ff7dffffdg16/dg65/dff",
  "ffffffdffdffffffffdg112/dfffdfffffff5fffd7g42/5f7f5g20/5ff5f5dffdg27/dff5g44/df7dg17/d",
  "f7ff7g139/dfdffdg19/ddfddg20/dffdg12/dfdffdfdffdfddffddffffffffdffdg38/7f77g18/7f7f7g4",
  "3/ddg16/7d7g39/5f7g15/dfdffff7ffff5ff7ff7f77ffdfdfff"]

/-- Packed bitset 67 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask67 : Nat := sunMask% [
  "g12/dfffff7f77g65/7fffff77fff7g13/ddg34/ddg40/dg24/dg128/7g77/777g45/7f7g47/7fffffff7f",
  "7g13/ddffffffdg90/dfffdg147/7f7g45/7fffff7ff7ff7g26/7g20/7g47/7fffffffff7f7fffffffffdg",
  "10/dg78/dffdffffffffdg25/7g74/7ff7f7fffffdfffffdg14/7g17/7g51/7ffff77f7ff7fffffdg301/d",
  "ffdffdffdg30/dg65/df7ff7g167/ddg43/dffdffdffddg138/7g71/7ff7g14/"]

/-- Packed bitset 68 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask68 : Nat := sunMask% [
  "g20/77g42/dg22/7fffff7ffff7g47/dffdg20/dfddg16/dg153/7g41/7f7g33/777g45/7g25/7g23/7fff",
  "ffffff7g264/7f7g45/7fffff7fffff7g47/7g57/7f7g24/dg47/dg29/dg34/7g77/7f7g20/dfffff7g17/",
  "7g23/5ffdg29/5ff7ff7g238/dg45/7fdg20/dffdffdffdg27/dffdg44/df7g18/df7ff7g141/dffdg22/d",
  "dg43/dg60/7f77g20/7f7g151/"]

/-- Packed bitset 69 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask69 : Nat := sunMask% [
  "g12/7g74/7fffff7g250/7g77/777g95/7fffffff77g14/dfffffffdg72/dg255/7g21/77g56/7g11/dg10",
  "/dfffff7ff7g69/dffdg34/7g61/dffffdg10/777fffffffdfffdg11/7g72/7ffff77g93/dffffffffdffd",
  "g206/dff5ffdg33/5g67/7ff7g164/dffddg43/dfffffdffddg138/7g66/7ffff7ff7ff7f77ffffffff"]

/-- Packed bitset 70 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask70 : Nat := sunMask% [
  "g12/7g51/dg22/7fffff7ffff7g47/dffdg20/dfddg16/dg153/7g41/7f7g33/777g71/7g23/7fffffff7f",
  "7g21/dg323/7ffff7g21/77g23/7g32/7g22/dg51/dg29/dg34/7g42/7g23/dg10/777g68/dffdg24/5fff",
  "f57g289/7fdg20/dffdffdg33/5g44/df7g18/df7ff7g164/ddffdg20/dffdg19/dfffffdfffdg74/7f7g1",
  "51/"]

/-- Packed bitset 71 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask71 : Nat := sunMask% [
  "g12/dffdg39/7g22/ddfdg11/7ffddfddg127/7ffff7g21/77g10/7g38/7ff7f7g168/7ff7ff77fff7g50/",
  "dfddffffffddfdffffddg28/dg40/dddg247/5fffffdg26/7dffff7ff7fffffffff7g11/ddg16/ddg19/dd",
  "ffffddfdg15/dfdffffffff7ff5g14/7g12/dfdfffffffffdfddg17/ddg11/dffddfdg14/757dffffffff5",
  "5ffff7g12/7g11/dg18/dg12/dfffffffdfdf7g19/7fd5dffffff7ffdff77g23/dffddffffff7ff777g25/",
  "dfffffdg59/dg141/dg11/dddg16/dff55g10/7g26/ddfdfdffffff5df7g26/dffdfdddddfdg26/ddg68/d",
  "ffdg21/7f7g14/77g10/77f7g20/5dfdffddfddfffffffffdfdfffffff7ffff7g19/d5557ffffffff57g38",
  "/dddddg61/7fffff7g11/7g89/7f7fff777g33/7f77g14/"]

/-- Packed bitset 72 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask72 : Nat := sunMask% [
  "g93/7g134/7ffff7g33/7g38/7ff7f7g278/dg40/ddg248/5fffffdg26/7fffff7ff7fffffffff7g12/dg3",
  "8/dffffddg28/7ff7g14/7g24/dffdg30/dffdffdg26/57ffff7g12/7g51/dfff7g30/7fffff7g28/dffff",
  "ff7fff77g25/dfffffdg214/ddg31/7g38/7df7g31/dg32/dg111/77g10/77f7g20/7dg28/7ffff7g32/77",
  "g104/7fffff7g11/7g149/"]

/-- Packed bitset 73 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask73 : Nat := sunMask% [
  "g55/7g37/7g134/7ffff7g33/7g38/7ff7g176/77fff7g52/dfffffffddg327/7g41/7g22/dg37/ddfffff",
  "dg28/7ff7g39/dffdg30/dg33/7g61/dfffffffdfff7g30/7fffff7g28/dffffff7fff77g25/dg207/dg11",
  "/dg65/dfffffffdg33/dg210/7ffff7g32/77g110/7g161/"]

/-- Packed bitset 74 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask74 : Nat := sunMask% [
  "g96/ddfddg127/7ffff7g21/77g10/7g38/7ff7f7g243/dfffffdg28/dg40/dddg351/dg23/dfdffffffff",
  "7ff5g14/7g12/dfdfffffffffdfddg134/dfdf7g21/dfdffffff7ffdff7g24/dfffdffffff7fff77g25/df",
  "ffffdg59/dg153/dddg16/dff5g38/dffdfdfffffffdf7g29/dfdfdddfdg26/dg177/7ffff7g32/77g104/",
  "7fffff7g11/7g149/"]

/-- Packed bitset 75 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask75 : Nat := sunMask% [
  "g10/df3fff3g37/bfffbg31/bff3fffffbg226/3737ffbfffbfffffff3g15/bfbg15/bfbfbfff3f3g43/3f",
  "ff37g30/bg17/bfffbfffff37g24/bfffff77g14/dfffffffddffffffffdg39/bfdg52/bg89/bg128/3fff",
  "37g19/df75g15/bfbfffff37g12/dfffdg15/bfffffffffdg11/5fffffffffbg41/dg29/dg18/7ffffdfff",
  "ff75fff7g42/77g17/dg15/777ffffff5fff55ffffdffdff77ffffdg13/bffb7g13/bfffbfffff55g16/df",
  "ffffff1ffb55g25/dg22/bg45/dffffffffdffdg121/5f3f55ffffffbdfffd7f3g15/9f335g21/3f5g18/d",
  "fffffffdg24/dfffffdffdffffdg39/9fdg33/bg119/dffffd9bffbg24/ddffdg20/9ffdg25/dfbfdg12/7",
  "f7ff7g14/7g44/7g42/3ff3g14/7g35/bfbfffff7g27/7ff7ff7f33ffffffff"]

/-- Packed bitset 76 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask76 : Nat := sunMask% [
  "g12/7g80/7g250/7g41/7f7g107/7g31/77g22/ddg50/dg276/7g19/df75g23/7g17/dg37/5g51/dg29/dg",
  "34/7g42/7g18/dg15/777g23/7g47/dg24/7ffff7g25/dg68/dg146/dfffdg44/7f5g18/dfffffffdg33/d",
  "g44/dg190/ddg23/dg28/dg142/7g43/7g27/7ff7ff7f77ffffffff"]

/-- Packed bitset 77 in the quad geo1r06pos z certificate. -/
noncomputable def certificateQuadGeo1R06PosZMask77 : Nat := sunMask% [
  "g12/7fff7g76/7g250/7g41/7f7g107/7g31/77g22/dg323/7fff77g21/77g23/7g55/dg51/dg29/dg34/7",
  "g42/7g18/dg15/777g71/dg24/dffffdg94/dffffffffdffdg138/dg44/7fdg18/dfffffffdg30/dffdg44",
  "/dg190/ddffdg20/dffdg25/dfffdg228/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R06PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R06PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R06PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R06PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R06PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R06PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R06PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R06PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R06PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R06PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R06PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R06PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R06PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R06PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R06PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R06PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R06PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R06PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R06PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R06PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R06PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R06PosZMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R06PosZMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R06PosZMask23
private noncomputable def m25 : Nat := certificateQuadGeo1R06PosZMask24
private noncomputable def m26 : Nat := certificateQuadGeo1R06PosZMask25
private noncomputable def m27 : Nat := certificateQuadGeo1R06PosZMask26
private noncomputable def m28 : Nat := certificateQuadGeo1R06PosZMask27
private noncomputable def m29 : Nat := certificateQuadGeo1R06PosZMask28
private noncomputable def m30 : Nat := certificateQuadGeo1R06PosZMask29
private noncomputable def m31 : Nat := certificateQuadGeo1R06PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo1R06PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo1R06PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo1R06PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo1R06PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo1R06PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo1R06PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo1R06PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo1R06PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo1R06PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo1R06PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo1R06PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo1R06PosZMask42
private noncomputable def m44 : Nat := certificateQuadGeo1R06PosZMask43
private noncomputable def m45 : Nat := certificateQuadGeo1R06PosZMask44
private noncomputable def m46 : Nat := certificateQuadGeo1R06PosZMask45
private noncomputable def m47 : Nat := certificateQuadGeo1R06PosZMask46
private noncomputable def m48 : Nat := certificateQuadGeo1R06PosZMask47
private noncomputable def m49 : Nat := certificateQuadGeo1R06PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo1R06PosZMask49
private noncomputable def m51 : Nat := certificateQuadGeo1R06PosZMask50
private noncomputable def m52 : Nat := certificateQuadGeo1R06PosZMask51
private noncomputable def m53 : Nat := certificateQuadGeo1R06PosZMask52
private noncomputable def m54 : Nat := certificateQuadGeo1R06PosZMask53
private noncomputable def m55 : Nat := certificateQuadGeo1R06PosZMask54
private noncomputable def m56 : Nat := certificateQuadGeo1R06PosZMask55
private noncomputable def m57 : Nat := (sunMask% ["g2160/"])
private noncomputable def m58 : Nat := (sunMask% ["g2160/"])
private noncomputable def m59 : Nat := certificateQuadGeo1R06PosZMask56
private noncomputable def m60 : Nat := certificateQuadGeo1R06PosZMask57
private noncomputable def m61 : Nat := certificateQuadGeo1R06PosZMask58
private noncomputable def m62 : Nat := (sunMask% ["g2160/"])
private noncomputable def m63 : Nat := certificateQuadGeo1R06PosZMask59
private noncomputable def m64 : Nat := certificateQuadGeo1R06PosZMask60
private noncomputable def m65 : Nat := certificateQuadGeo1R06PosZMask61
private noncomputable def m66 : Nat := certificateQuadGeo1R06PosZMask62
private noncomputable def m67 : Nat := certificateQuadGeo1R06PosZMask63
private noncomputable def m68 : Nat := certificateQuadGeo1R06PosZMask64
private noncomputable def m69 : Nat := certificateQuadGeo1R06PosZMask65
private noncomputable def m70 : Nat := certificateQuadGeo1R06PosZMask66
private noncomputable def m71 : Nat := certificateQuadGeo1R06PosZMask67
private noncomputable def m72 : Nat := certificateQuadGeo1R06PosZMask68
private noncomputable def m73 : Nat := certificateQuadGeo1R06PosZMask69
private noncomputable def m74 : Nat := certificateQuadGeo1R06PosZMask70
private noncomputable def m75 : Nat := certificateQuadGeo1R06PosZMask71
private noncomputable def m76 : Nat := certificateQuadGeo1R06PosZMask72
private noncomputable def m77 : Nat := certificateQuadGeo1R06PosZMask73
private noncomputable def m78 : Nat := certificateQuadGeo1R06PosZMask74
private noncomputable def m79 : Nat := (sunMask% ["g2160/"])
private noncomputable def m80 : Nat := certificateQuadGeo1R06PosZMask75
private noncomputable def m81 : Nat := certificateQuadGeo1R06PosZMask76
private noncomputable def m82 : Nat := certificateQuadGeo1R06PosZMask77
private noncomputable def m83 : Nat := (sunMask% ["g2160/"])
private noncomputable def m84 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [19396, 21529, 17083, 38709, 5548, 33672, 13570, 32478, 30721, 53191, 17254, 50357, 134171,
    33716, 76417, 19413, 357, 33750, 5694, 154596, 33814, 183761, 126905, 17360, 19491, 144087,
    25511, 76509, 71924, 33918, 49471, 13650, 77866, 153185, 14930, 130839, 17978, 62039, 6078,
    1057, 31684, 38913, 24381, 46322, 17967, 20063, 14127, 6741, 34492, 103650, 76584, 61297,
    25589, 32697, 39000, 114806, 22724, 105164, 24264, 149160, 200365, 162886, 762, 33267, 14497,
    149842, 46585, 17496, 65952, 166506, 55519, 147812, 39618, 149283, 72166, 185990, 174759,
    6628, 34204, 153226, 155414, 76864, 183057, 14410, 62876, 80216, 14037, 39607, 136004, 46546,
    141710, 61330, 111645, 47236, 7213, 92552, 35726, 98669, 134289, 154662, 177299, 175443,
    94837, 137125, 135246, 47746, 119605, 189678, 32012, 7305, 85043, 76816, 148666, 70808, 15709,
    92797, 14453, 9481, 127821, 46940, 35142, 215541, 61444, 105473, 72847, 77073, 32140, 154571,
    20796, 85127, 109292, 149915, 127939, 180297, 8172, 93012, 134532, 53634, 94829, 149522,
    134416, 121777, 7690, 32024, 158723, 35770, 125498, 111943, 131400, 137284, 32756, 35825,
    40687, 82154, 129599, 68903, 47881, 60026, 150746, 73299, 140797, 51372, 66413, 69209, 158742,
    131736, 41797, 30260, 79465, 99080, 175611, 94802, 51442, 15351, 98292, 155894, 154411, 73472,
    18284, 27501, 8880, 180268, 60174, 3292, 193398, 7370, 27363, 196648, 125015, 40195, 81269,
    202140, 150389, 81310, 70973, 82399, 73698, 145054, 143725, 61947, 134454, 164907, 42199,
    41331, 192417, 3258, 92966, 26519, 68589, 150660, 166155, 14896, 102438, 66538, 104731,
    187465, 20455, 79585, 176871, 50630, 63154, 59751, 24456, 93058, 90215, 41996, 41526, 47622,
    90697, 61814, 42023, 32248, 77491, 162334, 93163, 189593, 189772, 211934, 66620, 53682,
    213405, 203888, 220469, 9854, 190552, 204116, 199094, 200976, 60224, 104078, 177431, 51998,
    217998, 219118, 198218, 52011, 52032, 222429, 94944, 221014, 158575, 183895, 190994, 163407,
    172213, 138042, 42846, 91855, 42931, 166828, 217812, 219032, 146440, 122373, 171617, 128302,
    57815, 174179, 93473, 88375, 173645, 126458, 3855, 99690, 214505, 112483, 134612, 86710,
    93555, 106909, 186821, 199974, 220912, 95604, 107020, 213758, 128809, 90299, 151680, 219339,
    192034, 96021, 93821, 43739, 160277, 116984, 104194, 85573, 28570, 214516, 124848, 128924,
    11260, 74719, 156470, 60301, 130059, 212038, 60311, 123584, 221884, 109739, 156550, 130096,
    95134, 95147, 149039, 190847, 179799, 81001, 44564, 142974, 107534, 167433, 100277, 204496,
    187013, 220671, 58784, 201091, 164121, 187175, 16581, 89299, 152287, 147236, 208164, 100606,
    95207, 30578, 130212, 140915, 115170, 124400, 30592, 136395, 45110, 59001, 217278, 89561,
    65050, 183097, 207348, 202211, 219156, 211020, 212804, 192258, 108235, 23341, 25065, 45379,
    66873, 84611, 12822, 162643, 65414, 157150, 29338, 197979, 70391, 198492, 65636, 211593,
    162478, 222281, 164550, 53002, 16902, 113605, 16912, 201873, 115224, 206078, 168796, 170541,
    120769, 168292, 60404, 65827, 89961, 157384, 183396, 191868, 13463, 124510, 38679]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [24156, 39, 21955, 18686, 17149, 55388, 5561, 19369, 114672, 71872, 24162, 60442, 134219, 30713,
    13718, 33837, 46266, 33859, 19577, 5605, 62848, 130726, 50334, 197, 134183, 110609, 130782,
    97348, 126870, 101205, 31577, 50310, 32600, 19614, 71985, 33900, 80662, 59544, 76653, 19823,
    22626, 46312, 1286, 6834, 144938, 101472, 97583, 162173, 22620, 6261, 34118, 135047, 6656,
    157445, 17298, 49264, 34431, 34474, 6087, 728, 81495, 14652, 87053, 80684, 25204, 1311, 19616,
    130824, 136562, 18000, 143616, 8979, 115619, 32850, 1752, 171962, 40615, 135827, 125069,
    32072, 115675, 95732, 183477, 134525, 205547, 154629, 71946, 17543, 76736, 55976, 1595,
    162594, 22511, 15053, 1720, 8318, 26218, 46924, 103782, 104784, 121635, 119643, 47808, 166390,
    137274, 121854, 87012, 94774, 32062, 115524, 18987, 115634, 181710, 119173, 27026, 26658,
    114749, 102209, 72808, 166454, 63373, 161858, 51679, 140285, 8460, 115925, 35956, 139406,
    105680, 24486, 112057, 112259, 56864, 41808, 120906, 105697, 85779, 35585, 9288, 18226,
    140422, 150873, 119993, 82495, 153345, 68124, 98945, 137413, 162315, 124302, 2994, 87789,
    140149, 135428, 36813, 123384, 146691, 125533, 167873, 175860, 165563, 86294, 123444, 4656,
    44126, 107459, 220650, 187905, 154511, 222160, 161425, 218883, 194904, 170082, 194921, 157993,
    204163, 133497, 124921, 89523, 16745, 70277, 189450]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [60431, 18707, 140030, 17129, 55689, 13544, 134995, 121217, 81673, 19867, 153156, 21539, 141063,
    21611, 19921, 158022, 96630, 47336, 26340, 77118, 14226, 25889, 70913, 46449, 29922, 39032,
    60467, 29885, 79305, 104673, 127777, 110492, 43899]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [60431, 17117, 18707, 110158, 17129, 55689, 153156, 134995, 81673, 13544, 17939, 187357, 14210,
    21539, 71970, 34060, 19867, 80771, 59593, 21611, 25889, 29922, 79305, 105466, 138460, 201996]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [60431, 134140, 140030, 55689, 38826, 153156, 46164, 67581, 134995, 19867, 158022, 158357,
    32746, 47336, 8188, 141063, 46449, 19921, 34060, 29885, 104675, 98682, 68541, 3094, 170843,
    86750, 216034, 38112, 118060]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [134140, 17129, 140030, 17117, 18707, 55689, 154933, 187357, 21611, 71970, 21539, 14226, 158022,
    80771, 9507, 73597, 59593, 18724, 29824, 70913, 29922, 79305, 7470, 177557, 86750, 138460,
    216210]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 52464, 13544, 18707, 17149, 21955, 13611, 17129, 18686, 17117, 30713, 19369, 110158,
    187357, 71872, 33837, 19577, 5605, 130726, 50310, 72190, 21611, 61105, 31522, 55689, 154933,
    128, 32598, 141056, 76538, 50334, 197, 65901, 71946, 71970, 29824, 14226, 150066, 81813, 229,
    59544, 136064, 29932, 6834, 32639, 183421, 130848, 76593, 80662, 86121, 158148, 17939, 33900,
    71985, 31336, 76736, 154951, 78170, 81891, 47787, 77139, 17543, 19616, 18000, 22620, 49780,
    22511, 40151, 104784, 125069, 105466, 63373, 95732, 38964, 465, 162173, 21643, 6656, 105409,
    39965, 8979, 51202, 102082, 129999, 171962, 121635, 121854, 27026, 115675, 7913, 9507, 115925,
    3045, 27093, 115983, 150873, 15466, 174922, 34431, 71568, 119717, 122860, 63174, 77189, 8276,
    148374, 47808, 32062, 193269, 34926, 18987, 66135, 114749, 159475, 87540, 47483, 124268,
    36051, 41260, 186685, 42182, 41921, 119993, 82495, 153345, 68124, 93035, 9440, 24051, 2992,
    24069, 159688, 199121, 158106, 109464, 3676, 178652, 126401, 103568, 28055, 198600, 203398,
    138460, 143950, 4656, 216210, 99983, 212731, 161425, 129105, 218883, 194904, 157993, 133499,
    130119, 29163, 85442, 78076, 77725, 220358, 59289, 211617]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [24156, 60431, 55388, 164, 5561, 62848, 60442, 134183, 17298, 49264, 80676, 6087, 46266, 19614,
    56019, 1595, 13718, 130782, 19823, 60448, 19867, 34186, 14652, 135827, 183477, 55634, 76670,
    1231, 136562, 34060, 14210, 6946, 81495, 203365, 118850, 188882, 181710, 120906, 8690, 2186,
    18230, 140422, 53587, 167873, 86294, 123444, 170082, 86417, 80151, 16755, 70277]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [134831, 60431, 5511, 46042, 5561, 54022, 158133, 46129, 24277, 50867, 59593, 19483, 19867,
    14210, 164, 46243, 19823, 125621, 34186, 54183, 76670, 1231, 56019, 70772, 54561, 6111, 6946,
    22906, 203365, 119643, 136161, 81331, 18226, 53587, 87846, 167873, 96523]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [24156, 134140, 140030, 19388, 134183, 55388, 62848, 46266, 19614, 130782, 6087, 60448, 60442,
    80676, 1595, 144938, 80688, 97583, 19823, 1286, 135827, 97348, 59593, 136562, 101472, 125621,
    81495, 131256, 181710, 56864, 18226, 167873, 175860, 123444, 154511, 170082, 70273]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [24156, 134831, 38738, 164, 158133, 60442, 46266, 103375, 50867, 92129, 135070, 101472, 55634,
    6946, 125621, 81495, 6111, 22906, 80249, 47772, 118850, 135827, 136157, 136175, 188882, 27389,
    81331, 189758, 82419, 143873, 86417]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [24156, 39, 134140, 55388, 140030, 19369, 19388, 71872, 33837, 81620, 46266, 60442, 31577,
    153726, 38826, 197, 33859, 126870, 67581, 134183, 130782, 76653, 46164, 33786, 97348, 19614,
    29885, 76538, 46449, 49324, 46312, 1311, 25241, 95477, 52802, 514, 148958, 79104, 97583,
    125621, 19823, 1099, 15524, 200004, 110345, 80688, 162173, 55490, 22620, 158022, 101472,
    157445, 158357, 49264, 80684, 70913, 6261, 55941, 21643, 135047, 6327, 34154, 86121, 33900,
    80277, 134404, 34474, 130824, 136562, 728, 81495, 23968, 15053, 24570, 51731, 55976, 1595,
    39140, 34250, 85867, 203502, 115619, 86546, 145421, 92824, 104784, 26389, 36338, 87012, 2510,
    77255, 104675, 15084, 105849, 98682, 68541, 164862, 95732, 35956, 3094, 139406, 112057,
    105697, 47524, 95697, 137413, 8188, 205547, 124302, 170843, 6087, 6312, 49490, 51202, 1752,
    47320, 26218, 103782, 150504, 137274, 40993, 162909, 181710, 119173, 63373, 161858, 140285,
    92714, 131697, 20755, 49886, 60522, 79379, 41808, 120910, 36541, 190604, 166641, 8070, 119704,
    8681, 141907, 153359, 87053, 2321, 184065, 140149, 135428, 156308, 146691, 125533, 157816,
    123444, 140673, 86750, 127174, 16367, 44126, 50721, 75178, 187905, 154511, 176447, 163966,
    190863, 143027, 92286, 83969, 107658, 135512, 85375, 221850, 215082, 170082, 176529, 205060,
    212120, 107959, 38112, 16745, 84345, 173350, 200632, 89902, 173785]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [18686, 5561, 62848, 17204, 30713, 13718, 50334, 38808, 96716, 33742, 135014, 80714, 19577,
    154933, 141663, 25656, 32746, 71985, 29824, 6045, 25204, 6656, 62147, 72557, 32062, 141063,
    19921, 76736, 22511, 78273, 32850, 46907, 47336, 46924, 135827, 166390, 119802, 94774, 32070,
    113886, 68848, 1900, 112259, 166087, 35585, 86776, 91229, 18226, 189569, 49622, 123384, 83287,
    221653, 156424, 222160, 83962, 161425, 204163, 12164, 124583, 203387]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [21955, 18686, 114672, 62848, 46222, 30713, 31522, 110611, 55689, 50334, 101205, 154933, 25783,
    19577, 71985, 6656, 29824, 46767, 80771, 73597, 130726, 21611, 50310, 76736, 8979, 22511,
    122824, 32850, 171962, 46924, 72808, 77322, 166751, 105680, 112259, 56864, 86776, 18226,
    119993, 82495, 63814, 2994, 49622, 198600, 221653, 222160, 161425, 205051, 204163, 90860,
    200243]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [62848, 17204, 49246, 38808, 153172, 50872, 50334, 96716, 33742, 135014, 23523, 141663, 229,
    68524, 61050, 34547, 19778, 32746, 67871, 71985, 6045, 34661, 1286, 78273, 122824, 1506,
    72557, 113886, 18226, 70817, 6127, 72349, 80249, 20161, 47336, 166390, 94774, 32070, 1900,
    36123, 166087, 91229, 64130, 15340, 106018, 137206, 93110, 123384, 221653, 156424, 129054,
    213103, 83962, 204163, 12164, 124583]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [21955, 17117, 46222, 30713, 38808, 29824, 55689, 141663, 130726, 154933, 25783, 6111, 39219,
    370, 68524, 61050, 6656, 78157, 153599, 46767, 78273, 20161, 80771, 113886, 68848, 119993,
    73597, 76737, 6127, 77189, 80249, 122824, 129999, 119802, 72557, 131256, 32070, 77322, 1900,
    189758, 166087, 91229, 82495, 221653, 163709, 213581, 156426, 161425, 205051, 204163, 12164,
    107924, 200243, 124583, 12990, 79961, 203387]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [24156, 21955, 134140, 140030, 19388, 110158, 71872, 17117, 38738, 114672, 81620, 60442, 130726,
    30713, 13769, 110611, 46266, 46222, 61050, 370, 29806, 29824, 154933, 92129, 101205, 135031,
    55689, 46164, 33786, 6111, 46767, 19614, 25783, 514, 59544, 130766, 76737, 24113, 125621,
    81518, 51202, 46860, 80771, 86121, 31275, 52834, 79149, 80688, 97583, 81495, 23968, 80249,
    203502, 130270, 136157, 131256, 66157, 22620, 21643, 34250, 6656, 39219, 40473, 122824,
    129999, 124255, 86776, 65901, 72259, 86546, 104784, 53278, 104675, 26446, 14757, 15084, 70871,
    9507, 165410, 119993, 90676, 73597, 77139, 153345, 15487, 137413, 71946, 136562, 145421,
    47808, 131697, 77322, 73690, 95732, 163127, 32117, 154700, 112057, 73338, 186710, 105697,
    161879, 2186, 92956, 8786, 14890, 131616, 82495, 81530, 162314, 170843, 2321, 24069, 180483,
    212948, 127174, 163834, 48560, 117180, 187905, 79720, 161425, 129105, 107924, 113197, 84295,
    200243, 84330, 77725, 188795, 182796, 191843, 84496, 12990, 45615, 170956]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [18686, 39, 33837, 55388, 197, 5605, 187357, 19577, 134183, 19369, 31522, 31577, 38826, 52802,
    97348, 153726, 130782, 162173, 60448, 6327, 78865, 21611, 49324, 135047, 50334, 33900, 76538,
    50310, 19823, 80684, 34474, 1595, 150076, 130824, 71985, 62429, 1099, 38964, 95477, 46312,
    1311, 6087, 39140, 6127, 101472, 8979, 115619, 137274, 72808, 63373, 3045, 51731, 144804,
    56864, 82419, 9440, 24051, 177536, 184065, 143950, 194757, 170082, 157993, 78076]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [54008, 18686, 39, 52464, 18707, 50867, 33837, 19577, 33774, 187357, 25144, 31577, 197, 81813,
    34382, 60448, 6323, 33900, 31522, 76538, 29932, 34602, 162173, 19361, 84960, 61105, 81171,
    38964, 34474, 56143, 59873, 8979, 171962, 68758, 27389, 15466, 24051, 86750, 143950]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [54008, 18686, 38773, 5528, 97341, 38826, 19369, 52802, 97348, 76538, 162173, 6127, 60448,
    125776, 186110, 59873, 76653, 49324, 167909, 52818, 135047, 119074, 79104, 29993, 26658,
    33900, 135014, 141663, 80684, 1099, 95477, 46312, 6323, 56143, 6362, 199078, 66256, 32070,
    68848, 90111, 1900, 47524, 136106, 8188, 2301, 52086, 86750, 217682, 49032]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [54008, 52464, 5528, 50867, 18707, 25144, 51, 187357, 81813, 158133, 38826, 31522, 15519, 97341,
    162173, 6127, 59873, 126918, 136064, 84960, 17239, 31336, 119074, 632, 193054, 186110, 162909,
    55746, 80684, 8979, 199078, 35065, 68758, 77298, 162074, 165434, 41517, 136106, 24825, 24051,
    52086, 93774, 86750, 143950, 208970, 173346, 220757]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [52464, 17117, 30705, 18707, 25144, 158133, 46042, 144118, 50357, 33680, 5605, 33711, 76417,
    17278, 50867, 92129, 59569, 33774, 52486, 229, 136064, 19614, 187357, 134196, 86121, 153199,
    19487, 33918, 84960, 19491, 130766, 134154, 31522, 25509, 14930, 1231, 17978, 67919, 62630,
    1177, 39744, 49481, 31727, 17989, 135031, 22020, 34695, 81639, 53096, 111468, 103642, 31336,
    81813, 6877, 67004, 17592, 125644, 19824, 25694, 135070, 81660, 46585, 594, 34382, 150076,
    200365, 80188, 6298, 56052, 91586, 6946, 59673, 147803, 31810, 72231, 140335, 81891, 79149,
    72267, 72382, 26032, 38964, 26002, 72248, 80688, 56143, 6716, 76593, 19620, 171078, 140714,
    197023, 8249, 17801, 49580, 79344, 7433, 128454, 29932, 118850, 8276, 40151, 134416, 78341,
    190622, 56450, 86206, 27363, 148374, 98097, 26225, 97222, 41016, 215537, 114749, 161805,
    177255, 119601, 9481, 26997, 35751, 47808, 61444, 22356, 47833, 82379, 3045, 67997, 118888,
    23027, 115983, 52680, 165434, 188304, 49897, 126120, 9357, 60083, 149515, 26245, 128498,
    47189, 115589, 119717, 1664, 155471, 56991, 67826, 204208, 149886, 72543, 50572, 15709, 82154,
    73187, 9507, 159475, 53390, 120074, 148693, 35380, 27389, 66226, 35982, 67074, 121335, 90604,
    176840, 126001, 51392, 124268, 173576, 137517, 158192, 186677, 51442, 47911, 98799, 140440,
    27501, 41534, 153345, 3292, 40945, 191927, 40402, 30134, 122860, 92811, 47746, 22817, 85914,
    85219, 150389, 60731, 145403, 3075, 2563, 122934, 150764, 27230, 3165, 95351, 82419, 150873,
    192417, 47971, 155837, 105966, 157566, 137567, 111868, 166703, 81534, 57257, 77489, 168350,
    171529, 24051, 3015, 150422, 73132, 114122, 60067, 80367, 14898, 93148, 82495, 32225, 93035,
    60174, 35710, 168996, 82605, 169138, 53682, 116017, 145374, 95894, 15984, 181795, 159095,
    57583, 27588, 166767, 194190, 57663, 82861, 163280, 128207, 106237, 204132, 132193, 219201,
    175617, 189015, 181242, 217808, 207674, 186262, 10192, 16091, 109514, 43086, 130452, 198260,
    138115, 155117, 36664, 151416, 193350, 88461, 204960, 10670, 43435, 79000, 119358, 220912,
    36924, 193226, 215328, 156358, 180571, 78557, 127357, 138382, 144395, 55323, 36974, 186278,
    116843, 116899, 206646, 132838, 125540, 116930, 132925, 99845, 83515, 163776, 212644, 48522,
    130497, 88879, 118421, 220048, 88927, 143950, 83624, 90349, 28700, 185430, 97253, 83728,
    199881, 11497, 218440, 218461, 189193, 219262, 162338, 44203, 58414, 44263, 154066, 189537,
    109791, 113043, 107508, 160638, 204464, 28785, 83951, 107564, 205855, 92026, 205878, 172794,
    182434, 182451, 215718, 92061, 80467, 33126, 180189, 134669, 44687, 48792, 160724, 221145,
    152287, 216008, 159328, 23870, 175263, 212502, 177899, 29074, 100520, 22281, 117474, 18599,
    103497, 30562, 123896, 208160, 187937, 18613, 174316, 170981, 200243, 89593, 217674, 182708,
    190396, 61715, 68328, 219156, 149934, 220358, 118941, 108208, 124033, 216781, 162403, 122083,
    68419, 215265, 166302, 206464, 204737, 161067, 212872, 170483, 13142, 213166, 45649, 182873,
    214462, 183726, 220123, 157322, 192996, 186433, 167675, 108681, 212200]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -1, 2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [134831, 19396, 17129, 17083, 19369, 13611, 21955, 13544, 54022, 21529, 38717, 17149, 130726,
    126905, 81620, 19577, 33837, 30721, 110158, 55774, 153743, 76547, 29772, 77866, 59544, 22097,
    164, 50334, 46385, 38839, 32598, 46129, 65901, 29786, 29824, 86530, 56019, 14511, 61297,
    183761, 55689, 154596, 134289, 103706, 158148, 14037, 19867, 39735, 101241, 76509, 130848,
    17291, 33900, 71985, 25589, 70772, 6111, 60498, 39618, 34947, 25346, 62943, 39073, 136004,
    127224, 49780, 121260, 102082, 80764, 104788, 34926, 148666, 121865, 76864, 111413, 118985,
    39219, 19044, 46811, 63174, 171962, 61430, 54869, 72409, 188890, 18987, 105466, 70871, 27026,
    70973, 77073, 119825, 85127, 180276, 94802, 41921, 41975, 93122, 76670, 92797, 135246, 105427,
    8979, 22511, 192180, 7305, 96335, 141828, 196648, 32756, 121854, 35172, 76816, 77959, 115925,
    87540, 150770, 131736, 154963, 166641, 99080, 154411, 119993, 149592, 90215, 18284, 176788,
    101924, 166155, 47622, 131601, 181669, 9675, 188956, 93188, 137657, 106138, 71859, 64570,
    204584, 183962, 88314, 205224, 213758, 160100, 118437, 107373, 196978, 182332, 167357, 83829,
    161408, 133468, 172900, 52271, 12445, 84535, 29436, 124084, 222026, 84766, 16902]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [39, 5511, 60431, 13570, 50301, 18686, 33672, 197, 54561, 134171, 5709, 144083, 34186, 80662,
    128, 5666, 55794, 81848, 14210, 103375, 130839, 14226, 34431, 76736, 154951, 24277, 166506,
    128323, 203365, 166535, 136161, 111955, 176114, 189758, 192291, 195534, 190453]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [54008, 5511, 31496, 128, 50301, 25521, 38738, 22575, 78266, 81184, 97645, 30895, 33814, 370,
    14226, 81718, 33406, 31590, 55794, 6212, 14210, 80662, 21723, 72600, 85140, 97327, 130839,
    34431, 70826, 6280, 166506, 144726, 34186, 51210, 2447, 136161, 85043, 111959, 77298, 35354,
    176114, 161175, 2674, 200963, 169205, 64926, 126438, 176204, 59008, 123943, 190453]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [54008, 39, 60442, 128, 33672, 38738, 370, 54183, 134171, 19413, 162886, 119476, 97327, 81848,
    166506, 144726, 154951, 21723, 51210, 80249, 203367, 166535, 136157, 85043, 68840, 81310,
    47881, 81331, 189758, 169205, 188044]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [54008, 25160, 51, 5528, 22575, 31496, 25521, 33814, 370, 31590, 30895, 6212, 38738, 81184,
    81718, 183057, 22743, 49442, 55794, 31086, 21723, 25449, 5709, 70826, 119476, 81848, 144726,
    40473, 2447, 111955, 96356, 200963, 57614, 176204, 59008, 190453, 218208]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [54008, 134831, 13611, 54022, 19369, 31496, 50301, 17149, 23716, 81620, 29722, 38738, 38803,
    38717, 33406, 19577, 370, 23739, 33837, 30721, 25521, 110158, 32598, 46129, 22575, 55669,
    31590, 25449, 121758, 145, 55774, 25549, 50332, 33814, 33900, 71985, 19867, 55689, 90057,
    55794, 130714, 31086, 33596, 103706, 119476, 22743, 49442, 127224, 103313, 113742, 118985,
    94673, 39526, 19044, 78266, 76670, 97645, 891, 30895, 144726, 19708, 72600, 103548, 81192,
    14128, 34670, 39073, 70826, 136004, 46741, 135956, 60607, 21723, 121260, 1420, 61430, 18987,
    72763, 27026, 32924, 153946, 121865, 85140, 41441, 61795, 137328, 86530, 70772, 1129, 62943,
    81718, 70930, 104567, 59704, 7543, 92797, 1387, 128323, 49780, 46811, 63337, 68871, 105427,
    63174, 8979, 78272, 73107, 7305, 95685, 51593, 126139, 2447, 34856, 171962, 1775, 80764,
    76732, 34926, 119599, 7865, 27078, 51353, 111955, 70973, 161175, 87540, 127728, 147974, 49604,
    9581, 68951, 1979, 162260, 2674, 96356, 140357, 158219, 99061, 31128, 41921, 32190, 92937,
    47551, 47560, 149592, 114229, 90215, 18284, 26906, 111846, 101930, 98844, 9675, 188956, 93188,
    137657, 200963, 142120, 204523, 71869, 194366, 57614, 198528, 218818, 165841, 167736, 211794,
    114920, 176204, 10715, 59008, 123943, 180873, 147548, 84491, 59241, 190453, 218208, 122003,
    66932, 70480, 124084, 49062]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [5511, 21529, 17083, 130726, 13544, 59544, 19520, 19538, 17453, 17129, 17291, 126905, 34186,
    32491, 29786, 6280, 80662, 145982, 5709, 76547, 46528, 134303, 102082, 47357, 199752, 12445]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [5511, 17083, 51, 13544, 59544, 17129, 19538, 110453, 17453, 80662, 19520, 32491, 76547, 46390,
    97589, 14446, 14974, 124716, 59680, 20246, 56019, 46528, 32805, 981, 134303, 80540, 67680,
    18059, 91253, 79269, 47357, 110840, 201779]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [25160, 13544, 51, 21529, 17083, 59544, 22097, 126905, 76547, 29786, 32491, 56019, 14446,
    145982, 94802, 186745, 5709, 145728, 65901, 32805, 134303, 167923, 47357, 45174, 12445,
    196769, 222026]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [5511, 25160, 55, 59544, 29810, 19520, 55696, 49257, 19538, 80662, 170705, 14446, 124716,
    141538, 60760, 46390, 981, 97589, 6280, 67680, 91259, 165360, 129922, 20318, 131578, 43011,
    61636, 91416, 45174]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54008, 13611, 25160, 51, 5528, 130726, 81620, 21529, 60442, 23716, 71872, 38738, 110158, 38717,
    97341, 55675, 370, 80627, 55746, 46266, 33942, 65901, 22097, 19413, 145, 17967, 101330, 55696,
    59544, 14295, 154951, 33814, 131066, 71519, 55689, 49471, 70773, 53360, 81848, 6915, 145982,
    188890, 32781, 76509, 81171, 15519, 183057, 22743, 144726, 171053, 34204, 40473, 80249,
    135289, 136157, 68758, 35206, 127224, 21643, 131035, 39219, 19044, 131256, 52636, 70871,
    168540, 163127, 29824, 153218, 115290, 49780, 59873, 126918, 199078, 91259, 40088, 129999,
    87540, 73315, 94802, 47560, 20930, 25346, 186745, 18284, 3264, 86530, 70826, 125792, 92797,
    77298, 56703, 124255, 121865, 95458, 63489, 9192, 9581, 27170, 112283, 140357, 105749, 96370,
    92962, 90215, 26907, 131578, 131601, 32549, 136106, 137400, 194299, 97044, 181669, 188956,
    198528, 215964, 99417, 169353, 57766, 205224, 219178, 128302, 164930, 165702, 209255, 211057,
    61678, 146621, 74081, 113390, 179259, 162457, 45757, 85538, 162852]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [24156, 54022, 134831, 19396, 17083, 134171, 19577, 33837, 33750, 126905, 5548, 25549, 46129,
    61297, 33267, 6212, 155330, 77866, 71985, 38839, 134289, 25851, 118985, 17141, 71924, 31275,
    29772, 76864, 891, 39607, 203502, 14757, 18987, 27026, 47881, 41975, 166155, 45174, 16902]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [54022, 134831, 19577, 31496, 46129, 30721, 126905, 33837, 22575, 17149, 77866, 25549, 29810,
    127898, 25449, 50895, 31590, 6212, 118985, 70757, 155334, 76547, 35021, 39526, 32598, 71985,
    38839, 55774, 55794, 81192, 891, 81718, 14497, 46741, 33900, 18873, 34670, 76864, 5921, 33596,
    54051, 30895, 60544, 122151, 119476, 1387, 51593, 80764, 18987, 72763, 81310, 77073, 32098,
    66368, 96356, 176788, 166155, 93188, 200963, 132004, 204584, 194132, 111173, 16902]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [24156, 19396, 19388, 134171, 17083, 5548, 140030, 126905, 61297, 33672, 29810, 77866, 52834,
    13769, 118985, 122151, 26446, 14757, 154596, 13930, 71924, 25589, 85007, 101318, 81802,
    111541, 35065, 61050, 81192, 203502, 53278, 162909, 18987, 2530, 149915, 2186, 8786, 41517,
    166155, 24825, 36611, 184535, 37121, 45174, 66902, 164542, 16902]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [24156, 54022, 17409, 19388, 13769, 29810, 17149, 127898, 25449, 38839, 6212, 118985, 122151,
    6365, 101318, 14757, 90057, 35021, 6570, 433, 81802, 87229, 39526, 56397, 1775, 80199, 71985,
    90631, 81192, 5921, 33596, 54051, 39607, 155330, 125783, 135764, 1422, 90577, 53278, 63856,
    41729, 179543, 60760, 8786, 134812, 61690, 158860, 45174, 164542]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54008, 134831, 25160, 31496, 55, 17149, 5528, 81620, 19577, 71872, 370, 38746, 25549, 50895,
    46129, 23739, 29810, 49257, 121758, 22575, 31590, 90057, 101330, 55696, 25449, 33814, 67680,
    38839, 981, 34670, 35021, 33596, 557, 5921, 131066, 111446, 127898, 81848, 22743, 87229,
    55794, 1193, 54051, 14080, 183057, 87181, 127224, 118985, 34138, 94673, 119476, 170705, 14446,
    81192, 32805, 97645, 103313, 155361, 39219, 39526, 155334, 31746, 71985, 76509, 31905, 891,
    1049, 70826, 46741, 144726, 171053, 19708, 92530, 76732, 32098, 1129, 81718, 60544, 131035,
    125792, 115290, 22700, 54625, 49780, 63337, 92662, 63290, 191327, 91259, 40088, 195604,
    165360, 129922, 68758, 31763, 72763, 63856, 87644, 121865, 127728, 147974, 20318, 9581,
    140357, 30351, 47560, 60760, 61795, 131578, 111846, 30895, 61375, 166428, 96777, 70930,
    104567, 39929, 1387, 96789, 35065, 2447, 34856, 80764, 188890, 32924, 141844, 144971, 69227,
    121878, 199810, 119902, 162260, 2678, 93084, 41260, 32152, 92910, 131276, 105749, 92937,
    47551, 119970, 103548, 18274, 32549, 200963, 69506, 129621, 57614, 198528, 22226, 191381,
    184926, 102571, 116166, 172055, 193315, 213835, 146350, 151148, 211026, 106389, 204544,
    211865, 10262, 114920, 205245, 61636, 36615, 149468, 36675, 55268, 59008, 113344, 45174,
    113390, 127639, 170681, 84491, 59241, 214684, 66932, 111173, 70480, 49062]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [13611, 54022, 23716, 25521, 80627, 38717, 77866, 55675, 59544, 32598, 145, 22097, 71519, 33837,
    33900, 19044, 65901, 14295, 145982, 186745, 110158, 76547, 55774, 70772, 59704, 51593, 34926,
    18987, 52636, 27026, 153946, 111955, 168540, 87540, 49604, 1979, 96356, 96370, 80830, 90215,
    49934, 101930, 103879, 109347, 188956, 204523, 165841, 202328, 128302, 65361, 29436]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [54022, 50301, 25521, 46224, 38717, 33406, 134220, 32598, 63005, 13695, 80199, 110290, 33837,
    90631, 22097, 125308, 141538, 65901, 33900, 24345, 14128, 19044, 87307, 122649, 105427, 46390,
    97589, 70772, 124716, 14566, 59704, 7543, 21723, 68871, 111707, 1422, 87395, 90577, 115525,
    34926, 153946, 111955, 86812, 168540, 41729, 1979, 118911, 99061, 8805, 103879, 188956,
    204523, 22213, 165841, 82903, 93638, 164979, 201753, 147548, 170410, 65361]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [13611, 21529, 80627, 38717, 134220, 65901, 59544, 90631, 110158, 22097, 71519, 154951, 21643,
    46266, 13864, 55746, 19044, 78121, 134343, 14295, 40389, 145982, 87395, 90577, 115525, 87540,
    186745, 70773, 122151, 122649, 111707, 40473, 1422, 136157, 35172, 52636, 70871, 86812, 41729,
    81331, 118911, 96370, 90215, 109347, 188956, 204523, 22213, 169353, 128302, 165702, 93638,
    187197, 164979, 222441, 201755, 65361, 29364]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25521, 46224, 49638, 134220, 5648, 134172, 32598, 63005, 13695, 80199, 267, 90631, 183761,
    13864, 55746, 96546, 94666, 96318, 141538, 33900, 24345, 31086, 1300, 110783, 122649, 87395,
    115525, 52636, 111955, 136565, 122151, 101296, 40389, 124716, 7543, 68871, 1422, 136157,
    86812, 153807, 63389, 182987, 91678, 9066, 41729, 162278, 118911, 204523, 22213, 116118,
    71118, 82903, 93638, 201753, 147548, 65361]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [54008, 17117, 19388, 5528, 46042, 144118, 5548, 38773, 134171, 130726, 97341, 33786, 55696,
    13769, 50332, 17319, 52486, 126897, 77866, 136065, 136955, 134158, 65901, 17963, 135014,
    17239, 153726, 68524, 131066, 144146, 127226, 103315, 55885, 62818, 155369, 6127, 39288,
    51038, 97539, 51169, 39744, 34547, 26077, 39000, 19620, 101292, 1231, 80676, 81184, 115487,
    147803, 17754, 39140, 165151, 19854, 62998, 108880, 65952, 81859, 39635, 76781, 632, 39607,
    153218, 186110, 91586, 21643, 21596, 61050, 78157, 67004, 24381, 72209, 56143, 68769, 15524,
    161788, 193054, 1193, 59869, 125947, 30948, 181710, 51663, 19104, 155484, 1422, 101726, 91259,
    110223, 98592, 90912, 32070, 7096, 141789, 67814, 52600, 111924, 47255, 7231, 49776, 144997,
    162594, 203502, 27003, 129999, 20536, 35839, 7443, 104675, 35172, 14757, 29993, 194309,
    119719, 202048, 85867, 40473, 80249, 165675, 136147, 22964, 47079, 2530, 26693, 93058, 90604,
    115793, 150764, 155614, 24668, 26742, 68034, 2750, 93098, 19137, 131276, 125881, 200823,
    186745, 73810, 90215, 15890, 98416, 105763, 131616, 19921, 56537, 154660, 161832, 22817,
    148040, 63874, 78195, 147931, 51697, 47443, 47064, 73690, 1900, 32098, 66413, 73338, 60522,
    81331, 173561, 57389, 35600, 119708, 105934, 41996, 131823, 166155, 98391, 48036, 15933,
    131605, 56947, 8188, 35675, 125321, 87540, 69157, 163127, 95458, 51731, 60020, 97014, 105527,
    20755, 144804, 85125, 176079, 115969, 120910, 52680, 149915, 175611, 42199, 2171, 47524,
    131473, 15848, 14818, 154411, 92956, 57202, 30378, 136106, 137402, 194291, 90623, 137437,
    20465, 24825, 87789, 2301, 42065, 189595, 191332, 60783, 202986, 82685, 187498, 203888,
    201393, 146157, 27546, 217469, 120169, 189801, 209060, 187567, 57614, 190552, 22226, 193478,
    64606, 69742, 9923, 102571, 205214, 222351, 104078, 189845, 116176, 218996, 128096, 193540,
    120241, 33546, 211030, 218142, 114899, 30526, 206696, 209198, 217838, 211792, 151259, 151270,
    206344, 132342, 222316, 194513, 155117, 218664, 205245, 180483, 191477, 91914, 135423, 123347,
    36688, 209255, 216704, 43433, 116675, 79000, 156308, 197367, 88488, 156323, 36860, 151561,
    48434, 118311, 203565, 128794, 36956, 213758, 43595, 28215, 168036, 85561, 212915, 200746,
    10715, 116744, 10824, 151713, 208415, 4292, 10881, 219339, 189099, 192350, 167144, 93821,
    86908, 43731, 195187, 86750, 93854, 88749, 127609, 16367, 104900, 136749, 190159, 83537,
    214927, 157856, 222298, 112796, 159161, 128930, 219122, 172630, 74591, 189144, 143951, 156466,
    162537, 80920, 160379, 158860, 94094, 11471, 48614, 24854, 120559, 65014, 113388, 152473,
    193873, 167551, 147449, 66771, 130388, 76033, 170681, 211020, 190408, 133809, 124012, 203259,
    108165, 155002, 45314, 45329, 152621, 133884, 189450, 152661, 45411, 218210, 164472, 121682,
    220960, 197979, 133920, 29416, 157183, 70519, 147709, 68458, 134059, 16926, 49032, 129806,
    59361, 147760, 70618, 200708, 29569, 101088, 84915, 203706, 203307, 111201, 76408, 84952,
    153559, 17063]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [24156, 134140, 38717, 19396, 17083, 140030, 17204, 71872, 81620, 38752, 19369, 60442, 33742,
    33672, 97348, 46164, 38808, 126870, 67581, 144087, 38826, 17360, 31275, 31577, 141663, 72181,
    49324, 162886, 125644, 195418, 17496, 136094, 33814, 46266, 25816, 33954, 76653, 80277,
    164677, 95477, 185990, 174759, 62768, 54647, 147814, 39512, 46546, 130839, 70913, 1099, 55976,
    46312, 448, 135047, 72349, 62876, 46519, 118865, 17978, 61297, 25589, 868, 14127, 34661, 1595,
    6312, 79108, 40687, 98228, 33900, 134404, 95643, 20121, 72595, 105849, 7945, 90179, 71924,
    52834, 70817, 641, 141710, 111714, 162909, 119173, 85219, 129599, 140285, 131830, 35956,
    109279, 68001, 146084, 79379, 125073, 166087, 91229, 99127, 106018, 95697, 87025, 105553,
    26509, 8786, 47969, 9387, 155837, 15918, 118792, 93012, 174911, 137413, 87748, 205547, 40941,
    27332, 36788, 156426, 50127, 202192, 160789, 65050, 144063, 126694, 191843, 217682, 124583,
    155295, 192395, 200632, 210885, 79961, 183396, 203387]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 121231, 50872, 25139, 17254, 55388, 59544, 19491, 33918, 81822, 6045, 76832, 49490, 23523,
    357, 62848, 1023, 46449, 162173, 14037, 6327, 162065, 110658, 149564, 77404, 150820, 197144,
    111603, 42023, 221653, 130059, 183097]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [21529, 17254, 13725, 55388, 154596, 22307, 60863, 33918, 19823, 25917, 167909, 19050, 19491,
    148958, 199042, 131256, 187449, 51918, 357, 86121, 153185, 76538, 154933, 20063, 6741, 46449,
    1057, 49490, 14037, 6327, 7481, 51668, 80367, 27501, 111603, 42023, 221653, 48533, 104933,
    130059, 183097, 25065, 206583]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [49155, 25139, 50872, 17164, 50859, 53360, 55388, 22307, 6045, 50917, 25917, 25254, 39478,
    187449, 49490, 67794, 56228, 189708, 92396, 7481, 51918, 5730, 68667, 46449, 26082, 76683,
    61993, 30943, 2516, 149564, 82312, 150820, 80367, 90202, 144559, 221653, 88773, 151835,
    130059, 209379, 206583, 214700]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [21529, 49155, 17164, 51, 13725, 50887, 60863, 6045, 50917, 25917, 167909, 72267, 187449, 7481,
    13864, 67794, 147835, 189708, 131256, 51918, 22307, 5730, 68667, 105214, 53301, 61993, 92396,
    51668, 162065, 2516, 82312, 90202, 144559, 151835, 183097, 209379, 25067, 206583]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [24156, 134140, 38717, 18707, 17083, 21529, 140030, 25144, 38738, 110158, 71872, 81620, 17409,
    60442, 51, 33672, 46164, 60863, 187349, 22307, 38826, 46266, 17496, 370, 52802, 167909, 33814,
    185990, 174759, 14127, 134285, 105214, 49481, 72339, 81796, 46519, 199078, 97933, 56397,
    187449, 70871, 25589, 18873, 1057, 1595, 59873, 9481, 7481, 92355, 52834, 119074, 72267,
    141710, 14453, 189708, 53278, 162909, 131256, 3071, 109279, 71924, 29824, 38913, 62876, 31763,
    66224, 41797, 79379, 15811, 30255, 90967, 40764, 106018, 192417, 73038, 119993, 18284, 8786,
    15918, 14890, 73597, 15982, 52086, 156272, 61678, 144395, 175026, 174688, 142653, 123497,
    55329, 179997, 104933, 90349, 202192, 210303, 219156, 191843, 25067, 188002, 206583, 108763]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [19396, 38752, 158133, 19369, 97348, 38808, 126870, 141663, 130766, 136094, 33918, 31275,
    164677, 39512, 154596, 162886, 79104, 46860, 76653, 61297, 868, 6741, 134784, 25816, 105849,
    90179, 67581, 19491, 144087, 33900, 25509, 1099, 135047, 6312, 14037, 39219, 19050, 20121,
    175573, 91229, 3292, 53634, 68190, 48560, 202209, 217682, 203387]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [30713, 19396, 50867, 158133, 52464, 101338, 130766, 6741, 19491, 162886, 154597, 33918, 49471,
    61297, 22113, 126888, 125776, 46860, 50895, 25509, 15519, 68758, 153185, 85007, 51085, 14037,
    39219, 162074, 90205, 26519, 27501, 153345, 24051, 3292, 53634, 106909, 220912, 217278,
    202209]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [49155, 19396, 17164, 19369, 126870, 97348, 38808, 136094, 33954, 5730, 61297, 70913, 50917,
    39512, 2447, 50895, 868, 1099, 79108, 101318, 641, 20121, 90179, 67581, 13864, 33900, 90783,
    68667, 153599, 162886, 25816, 135047, 6312, 85007, 54552, 67794, 79310, 105849, 2516, 170997,
    53634, 93046, 209379, 124583]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [49155, 19396, 17164, 50867, 122151, 13864, 90783, 50895, 5730, 22026, 22113, 1300, 14321,
    20121, 55738, 31336, 868, 15519, 79104, 39512, 125776, 68667, 153599, 85007, 22488, 54552,
    101318, 6348, 65973, 39219, 61245, 79310, 178468, 162074, 170997, 202842, 43483, 108095,
    209379, 113498, 12994, 164513, 201936, 195735, 128084]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [49155, 38709, 17083, 19392, 17099, 134140, 17164, 51, 17204, 33673, 19369, 50859, 32600, 13725,
    21557, 33740, 46164, 5719, 50895, 60434, 38808, 68, 153574, 38826, 67581, 33954, 62845, 46312,
    71519, 108951, 80277, 50917, 147814, 55478, 25254, 19439, 46101, 13864, 72181, 31275, 17496,
    5730, 95477, 39172, 195418, 20074, 49406, 137062, 39618, 72349, 71924, 855, 70913, 26082,
    70817, 39478, 39512, 166423, 21744, 80199, 22105, 25589, 868, 155037, 134949, 611, 6312,
    141710, 76683, 189708, 7316, 7481, 31577, 17978, 105214, 6069, 25917, 148460, 95643, 162886,
    25816, 150334, 79108, 53301, 80298, 118865, 40687, 98228, 51918, 33900, 51188, 52834, 34661,
    153599, 18007, 18025, 135047, 177201, 67794, 47228, 92552, 119605, 92662, 147835, 56228,
    171150, 15195, 22933, 51668, 7945, 150592, 85946, 79379, 150803, 92905, 131489, 85078, 90202,
    134320, 68667, 130798, 61297, 66069, 134404, 147786, 87181, 119074, 49541, 18095, 92396,
    31872, 118170, 36451, 178136, 35956, 2516, 3080, 135683, 121340, 124267, 24674, 32667, 125073,
    51821, 95697, 119223, 18255, 15918, 118792, 139936, 40940, 36603, 61587, 212407, 131908,
    42447, 204247, 209883, 180426, 88305, 10283, 144224, 156426, 50127, 160789, 144063, 126694,
    209379, 155295, 108370, 45550, 129437, 149242, 117847, 134015, 206583, 183302, 13333, 211636]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [24156, 25139, 81620, 50872, 71872, 85623, 97348, 46266, 144087, 1099, 164677, 49324, 125644,
    136094, 49490, 62876, 61993, 30943, 140285]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [24156, 81620, 144087, 50872, 71872, 49324, 125644, 60863, 39219, 46266, 31336, 1099, 164677,
    131256, 22307, 72267, 62876, 140285, 14882, 153074]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [5501]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [5501]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [24156, 49155, 17083, 140030, 21529, 17099, 17164, 71872, 38738, 110158, 81620, 17409, 51,
    13725, 38808, 46013, 111238, 139287, 60863, 46164, 153574, 22307, 137019, 13930, 50895, 370,
    49406, 46266, 55738, 5730, 46312, 14321, 52802, 136444, 90783, 105214, 6069, 19439, 80199,
    34332, 167909, 56124, 39512, 79310, 7600, 130784, 92355, 22488, 39219, 56397, 7746, 47350,
    131256, 70871, 26659, 13864, 78121, 25589, 101318, 65973, 25283, 7481, 25917, 70817, 85007,
    189708, 178468, 103969, 161206, 85078, 61587, 68667, 14938, 31336, 153599, 46657, 177201,
    119074, 92396, 183793, 162982, 2516, 27403, 27134, 135687, 68554, 188119, 187139, 51763,
    105982, 30255, 20876, 40764, 81710, 106018, 159632, 9335, 170997, 121378, 99154, 139936,
    24738, 101975, 98455, 42051, 95866, 95032, 188670, 119382, 141086, 161317, 116891, 88727,
    74380, 177177, 58231, 107153, 102941, 221596, 133073, 12592, 193899, 209379, 113498, 117650,
    188002, 219346, 217416, 12884, 212167, 164492, 38527, 108370, 12994, 164513, 65649, 206583,
    164638, 199701, 201936, 128084, 212302]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [134140, 18707, 19369, 25144, 46091, 60442, 17496, 19392, 17278, 67581, 162886, 25816, 70913,
    135047, 6312, 67794, 129576, 98228, 51918, 33814, 31275, 52834, 1099, 67633, 14372, 79108,
    641, 81802, 166423, 53301, 141710, 79379, 99107, 15918]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [134140, 18707, 50867, 25144, 60442, 46091, 171675, 17496, 49481, 1774, 135027, 122151, 129576,
    1057, 1300, 79108, 641, 81802, 91347, 15918, 79046]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [5501]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [18692, 19361, 38720, 46091, 25144, 50867, 22642, 171675, 1057, 54807, 1774, 134220, 641, 81802,
    129576, 153810, 31275, 67633, 122151, 79108, 127321, 91347, 187429, 79046, 209956, 139839,
    134096]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [24156, 21529, 19388, 5528, 13570, 32478, 25144, 110158, 17409, 50867, 13769, 101330, 46164,
    97341, 32600, 182, 5694, 187349, 31522, 154597, 22307, 13654, 29824, 135027, 80199, 13930,
    50895, 13864, 514, 24362, 22610, 21625, 6267, 95290, 55949, 122151, 101292, 25600, 105214,
    92355, 1057, 34761, 96546, 67004, 136000, 39288, 130839, 80676, 81184, 49415, 72166, 22811,
    60544, 14183, 72275, 96711, 56052, 80500, 72259, 101318, 56143, 86510, 96075, 111541, 164688,
    22488, 55519, 39219, 55746, 78121, 49481, 39000, 134949, 39607, 130784, 1193, 85007, 39592,
    15524, 66089, 7600, 97992, 2447, 141812, 126962, 105379, 1422, 92396, 104675, 102182, 32070,
    56308, 103969, 162935, 59873, 77189, 34798, 204222, 91259, 56397, 150361, 148683, 104788,
    56671, 121839, 103849, 105321, 20577, 68758, 119599, 70871, 105475, 59772, 80251, 97748,
    86161, 32758, 136157, 131256, 31763, 101795, 162074, 78433, 3071, 143725, 27158, 66413,
    187429, 60067, 207757, 98727, 15811, 53413, 161206, 141179, 119704, 51821, 159632, 73597,
    82495, 51242, 9615, 104739, 176094, 27332, 97044, 97589, 190608, 40516, 1548, 81269, 95763,
    41729, 95458, 51731, 90604, 199810, 27170, 189758, 173561, 57389, 69005, 131276, 82300,
    135199, 118186, 155618, 51870, 173609, 51900, 60760, 32214, 32225, 52935, 60137, 24051, 95866,
    30448, 184642, 24065, 73187, 85914, 35331, 63856, 80005, 60704, 36383, 159475, 124255, 73690,
    168388, 32098, 66224, 143755, 66368, 22342, 69227, 85125, 188119, 115969, 109292, 2678,
    165434, 164893, 119993, 92946, 8786, 14882, 41517, 98844, 87740, 15434, 163113, 67349, 134812,
    137400, 85211, 153386, 174194, 202842, 116640, 79000, 156308, 88488, 185136, 160021, 156339,
    88565, 190652, 213924, 97171, 119090, 10715, 116744, 28290, 167073, 151713, 10876, 167119,
    175866, 132764, 178820, 116899, 4423, 88727, 127176, 219502, 4500, 43829, 11053, 206795,
    218736, 204412, 210749, 117052, 205787, 186940, 173657, 117125, 149386, 88907, 173871, 114730,
    158860, 90339, 83714, 199318, 158916, 94103, 188437, 48597, 118918, 86376, 153684, 83842,
    133120, 44448, 205175, 75178, 154511, 107564, 196214, 183454, 193793, 205855, 123716, 184566,
    75259, 143027, 5014, 120462, 133312, 185629, 221854, 188822, 124363, 221541, 118528, 191040,
    180179, 28914, 160724, 192795, 28971, 219520, 44793, 117429, 177030, 213134, 12346, 192843,
    177052, 58931, 207622, 89521, 143221, 181319, 180780, 187320, 59001, 5468, 84345, 45174,
    89593, 107985, 217666, 79819, 195007, 144668, 127639, 108024, 38320, 170681, 113498, 45243,
    211020, 124012, 144683, 126708, 198461, 220358, 210387, 143311, 129296, 152573, 120648,
    117650, 25043, 178076, 157050, 214955, 133884, 179451, 189450, 122083, 143411, 166278, 79884,
    117680, 147605, 212167, 220960, 164492, 179259, 12994, 164513, 195330, 161492, 45615, 171650,
    152820, 53000, 134019, 122557, 198988, 222460, 16903, 214458, 49032, 153531, 149366, 16951,
    211614, 127719, 201929, 76341, 103250, 59428, 108763, 157406, 217978, 23474, 140312, 216292,
    124138]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -1, 2) (1, 1, 0) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [54008, 25160, 30713, 17083, 18707, 17117, 51, 5548, 60442, 81620, 130726, 71872, 38773, 38738,
    158133, 140030, 55696, 139287, 126897, 136955, 29810, 370, 80188, 46266, 433, 127898, 19614,
    72231, 140335, 34695, 97539, 34441, 24381, 119072, 101310, 150255, 97933, 129999, 53278,
    187449, 29993, 31336, 39744, 62429, 81718, 161732, 61444, 14757, 51038, 15519, 171078, 81802,
    153226, 40473, 199078, 35065, 22356, 15176, 21783, 47079, 65901, 84960, 17989, 72248, 85867,
    183793, 9530, 150389, 9066, 20294, 87540, 60020, 68034, 119902, 173576, 131463, 186745,
    103430, 153345, 136106, 115318, 194299, 61678, 220912, 62579, 78547, 52116, 160210, 172630,
    129775, 173241, 193924, 191843, 84611, 139839, 139844, 164542, 164569, 152868, 16912, 81605,
    206957]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [38717, 52464, 134171, 33672, 19396, 33778, 49471, 22020, 33918, 135070, 136065, 19491, 130766,
    81813, 66069, 6365, 150165, 32781, 153185, 153726, 52834, 203502, 25509, 21643, 77897, 76593,
    193054, 2530, 18284, 27501, 166155, 60083, 166703, 64332, 3292, 119356, 132838, 219156,
    206464]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [52468, 22292, 33672, 17149, 25449, 134220, 121758, 90631, 49471, 125462, 19491, 81171, 34769,
    56124, 136064, 135070, 87229, 32781, 90057, 22020, 81813, 30096, 148996, 6860, 195604, 174850,
    49257, 153185, 19487, 33918, 71985, 54051, 21643, 6658, 76593, 166428, 39526, 23652, 86812,
    163073, 27501, 60083, 27302, 61690, 119356, 164979, 162852]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [17099, 52464, 46013, 134171, 6127, 68524, 5730, 153726, 90783, 6747, 66069, 34661, 6581, 23652,
    68667, 25589, 30096, 52834, 56124, 6365, 87229, 55738, 134343, 21643, 177201, 6348, 21596,
    193054, 61245, 175548, 186110, 1733, 47350, 41089, 2530, 191477, 91914, 197367, 43483, 128775,
    102941, 112847, 185360, 209379, 70519]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [17099, 52468, 46013, 17149, 121758, 25449, 134220, 125462, 13914, 90783, 81813, 32805, 72497,
    56124, 181710, 153726, 30096, 54051, 87229, 139925, 186110, 23652, 174850, 49257, 71985,
    68524, 55738, 5730, 134343, 135070, 6860, 59631, 166428, 39526, 193054, 175548, 195604, 47350,
    41089, 35408, 60083, 80590, 43483, 93638]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [54008, 25160, 30713, 52468, 18707, 51, 46224, 81620, 71872, 22292, 17149, 38746, 13695, 158133,
    25449, 134220, 55696, 49257, 121758, 19487, 29810, 134196, 81171, 90631, 25549, 153732, 35021,
    135070, 80188, 125462, 24264, 6434, 370, 19614, 6860, 13914, 90057, 31905, 5921, 34769, 72231,
    140335, 59613, 39103, 59675, 56124, 140714, 1231, 32805, 1129, 33596, 54051, 68628, 72248,
    101296, 150255, 39526, 77212, 34695, 14938, 31336, 81813, 30096, 1300, 81718, 87229, 166428,
    149886, 166432, 71985, 1049, 97435, 14651, 195604, 23652, 174850, 71053, 84960, 15519, 136565,
    171078, 139925, 35065, 34856, 26451, 86812, 67071, 87644, 9066, 21783, 127728, 57084, 119902,
    119904, 32716, 118911, 164907, 47911, 92937, 98315, 47560, 56503, 188304, 73792, 61795, 98416,
    79536, 20409, 24768, 136106, 36581, 115318, 104725, 61558, 187465, 22380, 149468, 61678,
    61690, 93638, 146647, 4083, 52116, 116930, 206663, 161601, 74423, 187197, 220048, 164979,
    74689, 201755, 193360, 193026]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [17117, 17278, 33401, 31496, 136064, 136955, 139287, 19491, 55794, 18937, 433, 6658, 33918,
    111446, 49354, 40473, 97933, 9423, 59569, 25509, 76509, 38839, 22097, 22020, 81639, 981,
    39744, 61375, 76593, 155334, 161732, 32181, 80367, 171179, 42023, 3292, 78557, 132925, 129775,
    65361, 170483, 152868, 13473]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [134831, 110455, 134172, 5547, 17278, 31496, 55689, 19491, 33918, 61302, 24345, 5988, 61375,
    267, 59569, 25521, 981, 22439, 118985, 76593, 155334, 109081, 78368, 2533, 91368, 66392,
    149578, 80367, 171179, 132925, 65361, 170483]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [17117, 17099, 46013, 140030, 33401, 153718, 139287, 24345, 18941, 72497, 433, 153226, 97933,
    161732, 68524, 59631, 40473, 34931, 15176, 9423, 136955, 55738, 90783, 97539, 108961, 7096,
    125976, 47404, 35408, 2533, 32181, 64331, 43483, 78547, 132925, 129775, 219346, 105110]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [17099, 5547, 134172, 46013, 49299, 24113, 31496, 136955, 24345, 18937, 72497, 130558, 111566,
    97933, 59631, 61375, 161732, 7096, 78000, 15176, 9423, 55738, 90783, 981, 6003, 101411, 80750,
    125976, 47404, 78368, 35408, 66392, 42023, 64331, 43483, 107112, 129775, 219553, 219346,
    65361, 170483, 105110]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [54008, 17099, 18707, 51, 17117, 49155, 46013, 81620, 60442, 130726, 71872, 38773, 140030,
    33401, 134220, 17164, 60702, 60863, 139287, 55696, 46091, 136955, 1110, 17239, 153726, 46266,
    136982, 370, 90783, 68667, 33596, 39160, 127898, 6581, 5730, 62625, 97539, 5719, 135014,
    96856, 433, 56124, 39512, 47350, 30948, 68769, 51038, 21643, 21596, 32819, 79310, 40473,
    129999, 1774, 29993, 68524, 78157, 31336, 177201, 186110, 161732, 67054, 18941, 136565,
    193054, 98592, 1733, 15176, 155534, 2750, 73851, 55738, 17970, 25589, 134343, 65973, 56165,
    81802, 7096, 183793, 47843, 53167, 41089, 91347, 22964, 9066, 119850, 35408, 66223, 113986,
    9158, 176079, 24674, 51763, 105982, 26808, 131463, 40764, 87598, 98391, 180139, 80735, 136127,
    79046, 102513, 57434, 16202, 191477, 91914, 163568, 197367, 43483, 128794, 62579, 144559,
    10824, 199799, 208415, 218732, 161317, 187812, 190138, 90726, 107153, 102941, 185360, 91286,
    129775, 167551, 184321, 115214, 12884, 127310, 160947, 79919, 197625, 108589, 152981, 199701,
    201936, 25133, 188095]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [25160, 17083, 134171, 5548, 38738, 153574, 80188, 419, 24381, 26659, 17963, 6127, 127321,
    39744, 34661, 119074, 87229, 139925, 121378, 98455, 115318]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [25160, 17083, 17149, 5548, 153574, 38746, 80188, 52468, 17254, 49257, 135070, 6860, 32805,
    59631, 166428, 39526, 166432, 127321, 9423, 19614, 81171, 34720, 52885, 54051, 15519, 6319,
    108961, 119074, 171078, 87229, 139925, 35371, 119902, 115318]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [38720, 17141, 18692, 153574, 5548, 134171, 5882, 419, 39744, 39023, 26659, 38808, 119074,
    139925, 127321, 69194, 81171, 52885, 6127, 87225, 129576, 115793, 121378, 98455, 175026,
    74509, 129504]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [5497]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [17099, 30705, 18707, 52468, 49155, 25160, 46013, 140030, 46224, 158132, 17149, 49299, 50332,
    33401, 61032, 13693, 55696, 19439, 153726, 38746, 134220, 22544, 46091, 29810, 49257, 13914,
    34025, 33596, 25783, 39775, 31905, 59675, 72497, 130558, 124702, 5719, 153732, 141665, 68524,
    81171, 80188, 90783, 5921, 31616, 6434, 14002, 136982, 101296, 24190, 81891, 84960, 62410,
    32805, 6003, 136565, 56124, 6319, 111566, 25300, 135014, 154941, 31336, 30096, 67769, 72209,
    171078, 101411, 78914, 166428, 161732, 73152, 15176, 25549, 14930, 62625, 97539, 18941,
    135070, 6860, 55896, 97427, 108961, 6934, 87229, 77212, 149886, 166432, 40647, 9423, 71985,
    103760, 134343, 15519, 1300, 39078, 72205, 59631, 65973, 39526, 129558, 72394, 49580, 194328,
    215537, 2510, 34931, 78000, 41077, 155534, 119902, 129963, 8077, 8081, 32181, 71053, 109124,
    24706, 64331, 24132, 55738, 68783, 81813, 1250, 22113, 1049, 110345, 81802, 125905, 96903,
    22472, 7096, 87644, 150591, 85927, 127728, 35408, 66219, 73705, 158749, 131731, 187139, 73347,
    32716, 125881, 131538, 162578, 8764, 73851, 79537, 57418, 115318, 102513, 22380, 16202, 10537,
    197875, 74047, 10679, 93570, 43483, 146647, 206663, 161601, 74423, 175125, 11441, 129775,
    105022, 147006, 204015, 94307, 104303, 5296, 29152, 173211, 129283, 201755, 143508, 193026]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [54008, 71872, 19487, 134172, 81620, 35021, 24264, 139287, 21643, 370, 25589, 54051, 34769,
    40473, 136955, 72248, 153226, 92937, 194291, 183610]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [54008, 5547, 81620, 134172, 71872, 25449, 50815, 370, 19487, 35021, 54051, 34769, 125462,
    24264, 72248, 61375, 80750, 125976, 92937]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [5497]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [5497]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 0, 1) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,7,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,5,8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,3,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,1,8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,7,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,5,8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,3,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,3,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,1,8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,1,4) (1,1,0) R06.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-1,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-3,8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (3,0,1) (7,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-5,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (3,0,1) (5,-7,8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-1,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-3,8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-1,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (3,0,1) (3,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-5,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-7,8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-3,4) (1,1,0) R06.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (3,0,1) (1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,7,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,5,8) (1,1,0) R06.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,3,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,1,8) (1,1,0) R06.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (3,0,1) (-5,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (3,0,1) (-5,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (3,0,1) (-7,7,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (3,0,1) (-7,5,8) (1,1,0) R06.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,3,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (3,0,1) (-5,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (3,0,1) (-5,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (3,0,1) (-7,3,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (3,0,1) (-7,1,8) (1,1,0) R06.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,1,4) (1,1,0) R06.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-1,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-3,8) (1,1,0) R06.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-5,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-7,8) (1,1,0) R06.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (3,0,1) (-5,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (3,0,1) (-5,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (3,0,1) (-7,-1,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (3,0,1) (-7,-3,8) (1,1,0) R06.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-1,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (3,0,1) (-5,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (3,0,1) (-5,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (3,0,1) (-7,-5,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (3,0,1) (-7,-7,8) (1,1,0) R06.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (3,0,1) (-3,-3,4) (1,1,0) R06.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (3,0,1) (-1,-1,2) (1,1,0) R06.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (3,0,1) (0,0,1) (1,1,0) R06.union 0 :=
  done0

end Sun273568.Quad.Geo1.R06.PosZ
