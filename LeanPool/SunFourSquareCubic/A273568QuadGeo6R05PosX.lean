/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R05Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R05.PosX
/-- Packed bitset 0 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask0 : Nat := sunMask% [
  "8ff2f5fffff19fff708fff4fdfff418ff6488ff3f0effafccffec89ffbcccffadffff2cg18/4cffef5cff7",
  "f3fff3f08fffc6fffe481ff26bfff2fe0fffc88fff5f3ffff80fff480ff2f91ff7faaffaeaaffbc98ffadf",
  "fffa4ffffffa3fff7ffffff80ffaffffffff6ff2ea2fffef5fff522ffb63fff3f32ffb6fffffff7fff6eaf",
  "ffeffffff66fff6aaffbeffffffaaffbfffff36ffffff27ff37g12/76ff7626ff3eb2ff3eeefffe2fff261",
  "fff2f0fff260fff26ffffff1fff668fff261fff268fffae9fffbecfffag13/0fffb7ffffff2ffff6ffffff",
  "3fff3f1fff3f6fffe6ceffef7fff6f66ff6ffffffff5fff544ff6dffffff45ff6dccffedccfffdg10/65ff",
  "ffff67ff67ffffff4dffe574ff75eeffefffffff64ffe5d5ff77ffff6f44fff64cff6ef5ffff45ff66c4ff",
  "6e56ff66ffffffcefffeccfffffffff7fffffff7ff67ffffff5ffff754fff66fff6e66ff6e64fff6f1ff66",
  "fffffff1ff64f8ff64f1fff4f4ff64f0ff64f0ff64f8ffecfafffcf9ffedg25/1fff5f0ff7df6ff6ef4ff6",
  "ff5fff542ff265fff2fcaffae4bff24f3fffc42ff64d6ff2442ff24cfffacdbfffddbfffdffff26ffffff5",
  "3ff25g12/56fff4ffffff4eff2ffeffec32ff663fffff63ff662affe6fffff63bff77a2ffe622ff6ffffff",
  "faaffffeaffefffff7fffffff23ff6fffffff66ffe67fff7626ff6ff3ff7ff6ffe642ff265fffaf42ff246",
  "bff24f3fff442ff64d2ff24caffecfaffacdbffbfdbffbfffff64ffffff63ff2fffffffe2fff453ff34eff",
  "faeg12/15ff3f1fff3fffffff3fff37f3fff715ff7591ff7511ff359bffbd99ffbd99fffdffff35ffffff3",
  "bff7fffffff11ffbd11fffdf7ff3ffffffff5fff554ffef1fffbf04ffaf08ffaff3ffff90ffefc4ffef40f",
  "faf88ffbf8affbf88ffffffffafffffff0fffafffffff01ffff10ffbf66ffaf00ffaf64ffef31ff375fff7",
  "f11ff3519ff37f1fff531fff5f5ff75ffffffd9ffbd99ffbf99ffbdffff35ffffff11ffbg13/d5fff73fff",
  "3f11ffbd7ffff582ffe69fffef81ffe4f8ffe4f3fff680ffe4a0ffe484fff4caffec88ffff88fffdffffe6",
  "ffffff81ffe5ffffffc0ffe4d4fff4a6ffef80ffece5fff509fffe5fffff02fffc2afffef1fffd23fffe80",
  "fffc20fffc88fffd88ffffc8fffdfffffcffffff01fffdffffff00fffcf0fffc26fffe10ffff66fffc82ff",
  "6f3fff6f02ffff0fff6ff1ffff89ffef9fffff10ff6f88ffef88ffff88ffefffff6fffffff01ff6fffffff",
  "57ffff10fffffeffef00ffefe4ffef08ff2e5fff6f28ff2f0cff2ef9fffe48ff6e8fff2e18ff2ecaffae88",
  "ffbf88ffffffff6effffff2bff2fffffff08ffae18ff3e3eff3f0aff2e6cfffe98fffe1fffff01fff6f9ff",
  "fff5fff648fff6f0fff640ffff88fffe88fffe88fffffffff6ffffff01g10/00fffe10fff62efffe73ffff",
  "effffef0ff279fff2fe4fff5aaff27f1fff5ffffff8fff25c4ff6f88ffad88ffbdeaffaffffff5ffffffc5",
  "ff6fffffff8fffa593ff75a6ff2f82ff2decffed00ff6e1fff2f00ff2c18ff2ef3fffe00ff6c88ffacf2ff",
  "ac88fffc88fffcaaffafffff2cffffff03ff2dfffffff0ffac98ffbcf6ff6e80ff2cg12/1fff3f2afff6f8",
  "ff34f9fff40fff74ccff742eff3f88ffbccefffc88ffbdffff3fffffff59ff37ffffff48ffb43afff6aeff",
  "bef8ff3c6cfff411ff371fff3f11ff3519ffb5f3fff711ff75b1fff7ffffff9fffbf99ffbd99ffbdffffbg",
  "19/99ffbd15ffb5ffffff11fffd75fff500ffa65fffef4fffac88ffacf1fff400ffe681ffe400ffa488ffa",
  "fccfffc88ffafffffa4ffffff89ffadffffff08ffa450ffb4ffffff0fffac6fffe6c8ffbe5fff3ff0ff344",
  "9ff34f1fff440fff4c0ff3640ff34g12/c8ffbdffffb4ffffff49ff35ffffff42ffb4f0ff3c66ff7efffff",
  "fecfffc11ff375fff7fffffff1dff7ff1fff511ff7591ff3d11ff35f9fffd99ffbd99ffbdfffffdffffff3",
  "1ff3dffffff11ffbfffffff37ff3f99ffbdffffff02ff2f1fff2f02ff250aff65f3fff58affed92ff250ff",
  "f25ffffff8affbdg10/2dffffff0fffa5g12/92ff35aeffaf42ff2d66ffe7f0ff26ffff2ff6ff66f8ff24f",
  "7fffff0fff4f0ff24f0ff24fffffff8ffbcg10/26fffffff1ff25g10/a4f8ffbcf7ff2eg10/e40fff2f7ff",
  "fff0fff240fff24fffff40fff648fff246fff66g12/8fffadffff64ffffff8fffadg12/1fff34ffff2efff",
  "f2c7fffe422ffa63fff2ff6ff6f2aff2ff7fff622ff7effffff26ff26aaffaefaffbeafffafffff26fffff",
  "f23ff37ffffff22ffaf32ff3766ff6eaeffaf76ffe644ffe77fff6f64ff64fffffff5fff444ff6cc4fff46",
  "ffff6ccffecfcfffccfffedffff64ffffff45ff75ffffffecfffc54ff7567ff6e44fffc66ffe6"]

/-- Packed bitset 1 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask1 : Nat := sunMask% [
  "8ff2f1fffff19fff508fff4f9fff408ff6488ff3f08ff2fccffec89ffbc88ffadffff24g18/4cffef5cff7",
  "f3fff3f08fffc6fffe481ff269fff2f80fff488fff5f1ffff80fff480ff2f91ff3faaffae88ffbc88ffadf",
  "fff24ffffffa3fff7ffffff80ffaffffffff6ff2ea2fffef5fff522ff363fff3f22ff36fffffff3fff6aaf",
  "ffeffffff66ff76aaffbeffffffaaffbfffff36ffffff23ff37g12/76ff7626ff3e22ff3eeefffe2fff261",
  "fff2f0fff260fff26ffffff0fff668fff260fff268fffae8fffbe8fffag13/0fff37ffffff0ffff6ffffff",
  "3fff3f1fff3f6fffe6ccffef5fff6f66ff67fffffff5fff544ff65ffffff45ff65ccffedccfffdg10/65ff",
  "ffff67ff67ffffff45ffe554ff75eeffefffffff64ffe555ff77ffff6f44fff64cff66f5ffff45ff66c4ff",
  "6644ff66ffffffccfffeccffffffff77fffffff7ff67ffffff5ffff754fff66fff6e66ff6e64fff6f1ff66",
  "fffffff1ff64f8ff64f1fff4f4ff64f0ff64f0ff64f8ffecf8fffcf9ffedg25/1fff5f0ff75f6ff6ef0ff6",
  "ff5fff542ff265fff2fcaffac4bff24f3fff442ff64c2ff2442ff24cfffacdbfffddbfffdffff26ffffff4",
  "3ff25g12/56fff4ffffff42ff2ffeffec22ff663fffff23ff662aff66fffff633ff77a2ff6622ff6ffffff",
  "faaffffaaffefffff77ffffff23ff6fffffff66ffe67fff7626ff6ff3ff7ff6ffe642ff265fff2f42ff244",
  "bff24f3fff442ff64c2ff24caffacfaffacdbffbfdbffbfffff64ffffff63ff2fffffff42fff453ff34eff",
  "faeg12/11ff371fff3fffffff3fff37f3fff711ff7591ff3511ff3599ffbd99ffbd99ffbdffff35ffffff3",
  "3ff3fffffff11ffb511fff5f7ff3fffffff75fff544ffef1fffbf00ffaf08ffaff3ffff00ffefc4ffef00f",
  "faf88ffbf88ffbf88ffffffffafffffff0fffafffffff01ffff10ffbf26ffaf00ffaf64ffef11ff375fff7",
  "f11ff3519ff35f1fff511ff75f5ff75ffffff99ffbd99ffbd99ffbdffff35ffffff11ff3g13/55fff537ff",
  "3f11ff3d7ffff580ffe69fffef81ffe4f8ffe4f3fff680ffe480ffe480fff488ffec88ffff88fffdffffe4",
  "ffffff81ffe5ffffff80ffe4d4fff4a6ffef80ffece5fff501fffe5fffff00fffc2afffef1fffd23fffe80",
  "fffc00fffc88fffd88ffff88fffdfffffcffffff01fffdffffff00fffcf0fffc26fffe00ffff64fffc00ff",
  "6f3fff6f00ffff0fff6ff1ffff89ffef9fffff00ff6f88ffef88ffff88ffefffff6fffffff01ff6fffffff",
  "55ffff10fffffeffef00ff6f64ffef08ff2e5fff6f08ff2f08ff2ef9fffe08ff6e8fff2e08ff2e88ffae88",
  "ffbf88ffffffff2effffff2bff2fffffff08ffae18ff3e2eff3f08ff2e6cfffe88fffe1fffff01fff6f9ff",
  "fff5fff600fff6f0fff600ffff88fffe88fffe88fffffffff6ffffff01g10/00fff610fff626fffe33ffff",
  "effffef0ff279fff2fc4fff5aaff27f1fff5ffffff8fff25c4ff6f88ffad88ffbdaaffaffffff5ffffffc5",
  "ff6fffffff8fffa591ff35a6ff2f80ff2decffed00ff2e1fff2f00ff2c08ff2cf3fffe00ff6c88ffacf0ff",
  "2c88fffc88fffcaaffafffff2cffffff01ff2dfffffff0ffac98ffbcf6ff2e00ff2cg12/1fff3f2afff6f8",
  "ff34f9fff40fff74ccff742aff3f88ffbcccfffc88ffbdffff3fffffff19ff35ffffff08ffb43afff6aeff",
  "bef8ff3c6cfff411ff371fff3f11ff3519ff35f3fff711ff7591fff5ffffff9fffbd99ffbd99ffbdffff3g",
  "19/99ffbd11ff35ffffff11fffd75fff500ffa65fffef0fffa488ffacf1fff400ffe481ffa400ffa488ffa",
  "fccfffc88ffafffffa4ffffff89ffadffffff00ffa410ffb4ffffff0fffac6fffe4c8ffbe5fff3ff0ff344",
  "9ff34f1fff440fff4c0ff3440ff34g12/c8ffbdffff34ffffff41ff35ffffff40ffb4f0ff3466ff7efffff",
  "fecfffc11ff375fff7fffffff19ff3ff1fff511ff7591ff3511ff35f9ffbd99ffbd99ffbdfffff5ffffff1",
  "1ff35ffffff11ffbfffffff37ff3f99ffbdffffff02ff2f1fff2f02ff250aff25f3fff58affed82ff250ff",
  "f25ffffff8affbdg10/25ffffff0fff25g12/12ff35aeffaf02ff2d66ffe7f0ff26ffff2ff6ff66f8ff24f",
  "1fffff0fff4f0ff24f0ff24fffffff8ffbcg10/26fffffff1ff25g10/a4f8ffbcf7ff2eg10/e40fff2f1ff",
  "fff0fff240fff24fffff40fff648fff246fff66g12/8fffadffff64ffffff8fffadg12/1fff34ffff2efff",
  "f2c7fffe422ff263fff2ff6ff6f2aff2ff7fff622ff76ffffff22ff26aaffaefaffbeafffafffff26fffff",
  "f23ff37ffffff22ffaf32ff3766ff6eaaffaf76ffe644ff677fff6f44ff64fffffff5fff444ff64c4fff46",
  "ffff6ccffecfcfffccfffedffff64ffffff45ff75ffffffccfffc54ff7567ff6e44fffc66ffe6"]

/-- Packed bitset 2 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask2 : Nat := sunMask% [
  "g12/3fffff2bg16/aag16/affffffeg28/eeg16/eeffff6g23/ccg16/d4fffff5g10/effffffcg28/eeg11",
  "/6ffffeeg23/eg34/bg12/ag16/ag18/effffaeffffbag22/5fffff5g17/dfffff7fffffdfffffdg35/eg1",
  "1/7g11/eg47/effffffdffffcg23/eg11/cdfffffcg16/ecg22/ccg16/ccffff77g10/dffffffcg17/7g10",
  "/dfffff55ffff6g11/64g17/7fffffbg17/3fffff3fffffbg11/bg41/efffffefffff7g16/dg23/dg11/df",
  "ffffdg23/5g17/5g11/eg23/77ffffaag16/aag16/affffffbg16/33g16/7fffff26fffffbfffff6g23/bg",
  "23/bfffffbg11/bg17/3g11/efffff3g40/3g17/d5fffff9fffffbffff9ffffff9g28/99ffff9g18/dg136",
  "/9fffff3bg17/5g10/dfffff9ffffff9g17/9g22/bfffff99g22/9dfffff8g22/adffffdbffff8ffffff8g",
  "16/dg23/afffff8cffffedg137/7g29/7fffff9g29/1g17/3g11/9fffff5g16/bcg22/8fffffb9ffffdbff",
  "ff8ffffff8g28/a8fffffbffffbeg11/cg16/7g29/7fffff9g29/5g11/9fffff1fffff3g30/cfffffag29/",
  "bg11/ag17/dg17/bg11/bg22/1fffff1g17/9g11/9g29/9g17/dg11/9g47/cfffffafffffdfffffcg23/dg",
  "11/dfffffbg35/5dg34/dfffffdg35/d9ffff7dg10/d9ffff7dg23/9g17/1fffff1fffff9g29/bg11/9fff",
  "ff9g35/5ffff79g16/d1ffff73g34/5g11/dbfffff1ffff77g11/dg46/b3fffffbg11/bg16/b7g10/9bg10",
  "/b7ffff9bg22/57ffff1bg16/97ffff3g35/1g18/3ffffbfffffdbffff77g17/6g23/8fffff1g35/1g17/8",
  "fffff7g28/1fffff8g23/6g35/8g17/1g17/7g23/6eg22/7g36/7g10/eeg10/66ffffeeffff76g17/7g22/",
  "e6g52/eeffff7fffff67ffffeeffff66ffff"]

/-- Packed bitset 3 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask3 : Nat := sunMask% [
  "g12/7fffff7g95/6g42/7fffff7g59/6g29/eg47/eg70/7g89/7g59/eg11/eg162/7ffff6g11/6g48/7g71",
  "/7g82/7g17/7g11/eg89/7g24/6g11/6g83/7g11/efffff7g1114/7fffff7g233/7g101/7g42/7fffff7g1",
  "13/7g40/7g18/7ffff77g59/7g59/7g34/7g59/7g18/7g16/77g17/6g29/7g35/7g23/7g28/7g29/6g53/7",
  "g17/7g96/eg136/eg11/"]

/-- Packed bitset 4 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask4 : Nat := sunMask% [
  "g12/bg23/ag53/eg17/efffffeg24/cg23/dg47/eg11/efffffeg58/bg54/effffbag28/dg29/dg41/eg23",
  "/eg54/dg40/cdg22/eg41/eeg58/dg18/eg41/bg11/bg53/efffffeg88/dg17/dg11/eg29/eeg59/bg22/e",
  "g96/bg11/efffffbg71/bg238/dg360/dg29/bg208/bg47/dg102/dg256/bg113/dg378/bg167/afffffdg",
  "53/bg34/bfffffcg59/dg59/eg138/eg82/"]

/-- Packed bitset 5 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask5 : Nat := sunMask% [
  "g36/eg77/eg24/cg17/4fffff5g59/6g113/efffffeg28/dfffffdg150/dg40/ddfffffeg155/7g29/7g59",
  "/eg28/dg23/dg41/dg17/dg41/eeg17/eg77/7g83/7g11/efffff7g299/dg41/dg436/dg161/dg17/dg36/",
  "dg65/dg52/dfffffdg17/dg41/dg17/dg11/dg47/eg95/dg77/dg17/dg294/7g35/7g23/7g34/dg17/dg41",
  "/dg18/7g10/dg54/7g53/efffff7g28/dfffffcg59/dg17/dg41/eg72/eg65/eg77/effff"]

/-- Packed bitset 6 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask6 : Nat := sunMask% [
  "g12/3fffff2g17/ag77/6g24/eg83/eg64/bg29/eg29/bbg22/7g29/7g71/eg83/eg35/eg23/eg17/eeg64",
  "/7g54/bfffffbg154/7g17/7g11/eg150/bg23/bg35/bg17/bg40/bg77/bg282/bg299/bg17/bg281/eg26",
  "2/bg53/bg35/7g83/7g17/7g24/bg17/bfffffbg35/bg11/bfffffbg41/bg17/bg40/7g12/bfffffbg65/b",
  "g47/bg17/bg167/afffffbg35/bg17/bg34/7g65/eg35/7g23/eg83/eg54/eg70/eg11/"]

/-- Packed bitset 7 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask7 : Nat := sunMask% [
  "bg11/bg27/bg53/eg13/bfffffffffeg24/dfffffffdg11/dg47/dg15/efffffeg18/bg18/bg16/bfffbg5",
  "3/3g13/7ffff7ffffff7fff7fdfff67g24/dfffeeg24/7ffff7ffffff7ffff7g12/5fff7f7fffefdg42/df",
  "ffffdfffdg65/5g36/ddffff7g39/77ffffff7ffff77ffff77fff7eg11/6g31/7ff7ffbff76f7fff7fbffe",
  "eg37/3fff7f7ff7ff7fffef7ff7fffffff7ffff7g10/bfffff24g10/7fdfff24fffff5ffffacg16/77ffff",
  "ff5fff75g12/7ffff7ffffff5g24/7ffffbbg59/7ff7g17/77ffff6ff7ff7ff7ffe7fffff7g10/3ffbff24",
  "fffffff7ff7fffff24fffffdffffacg16/77fffffff7ff7ffffffff3fffff3ff37g138/5g11/7fffff99g1",
  "1/bffffddg11/bffbg25/5g11/99ffff7fffff7fffef5dffef7fffeg241/dg17/bbg11/3ffff99fffff7ff",
  "ffdffffdg25/7g10/b3fffef3fffff7fffe99fffff7fffebg11/77ffffbfff7ffffffff9g17/dg29/7g10/",
  "77g23/7g124/9g30/dfffffdfff777ffffbg47/7fffff7fffff77g32/eg18/dg10/eg18/dfffffffdg28/d",
  "ffffdfffffdg142/bg18/eg11/eg16/bg20/bffbfbfffffffffbg31/9bffbg13/bg11/dg21/bg19/9fffbd",
  "ffffbfffffff9bg161/7fffffbff3ffffffdg23/dg11/dfffffff7ffbcf3ff3g18/dg19/dg16/d9fffdfff",
  "ffffbg21/dg11/dffffffd9g17/9ffbdffffff7g15/bfdffff5g46/bfffffff5ffff5g16/bfffffbf7fffa",
  "dg11/7g25/1fffffbff26f5fff5g22/37g22/effbffbfffff2eg10/e61g11/3fff3fdfff64g10/7g35/75f",
  "fffffdffffdg22/6efffffeffffe4g22/7g11/7ffffffff7fff7g22/77fffffff7fff7fffffff7g11/7ff7",
  "g12/efffff7ffffff7fff7g24/7g28/77g24/7fff7fffffef7fffff7ffff7"]

/-- Packed bitset 8 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask8 : Nat := sunMask% [
  "g12/bg150/dg214/dg89/dg288/bg53/bg106/dg258/bg220/dg29/dg342/bfffffbg71/dg238/bg449/dg",
  "17/bg53/9g288/dg17/bg71/9g173/dg53/bg34/bg65/dg281/"]

/-- Packed bitset 9 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask9 : Nat := sunMask% [
  "cfffe6ffffffff5fdd4fcfd45fffd46f7fe64f5ff4ff4fcfff4fc4cfffd46ffff7ffffff5f5ff5ffffff4f",
  "4fcf5f4fcc4f4fc44fefc4dfdffd6fffe6544feeffffff444ffc644fdcffffff6e6fee64dfcc644fcc4fff",
  "ccf6fffeecffcdffffff555fdd555fdd4c4fcc544fecffffff456fcddddfddffffffcccfdeffffff444fdc",
  "f4ffd44c4fd4666ff6ffffff7f5fdc666fff44ffd4e4ffd7ffffff55ffd7555fdf4f5ff45f4fdc4c4fd455",
  "6fd4dddfdfe66ff6cccfdeffffff666fee444fd64c4fc7666fe64c5fce644fc6544fc644fff664ffc7g18/",
  "4c4fc6744fce4c4fc6556fc7ddffdfffffffceffcfffffffccffccccffdccdffedfeffefffffffecffccce",
  "ffccccffdcfcffddffffffdfffddffffffccffccdcffccccffcdcdffcg11/ee676fe6g12/cdcfde4d4fc66",
  "76fee455fcf654fc6454fd655ffd665ffc7ffffff575fd7557ff74f5fce5f4fce4d4ff6456fc6ffffff676",
  "fe6ff4fc6fffffff44ffcfffffffd4fc4f66fe7f45fc4f44fc6f44fc4f6fff6f4ffc5fffffff55ff5f5ffd",
  "5fc4fc4f64fccfffffff7efd4fddfddf66fe6464fc6ffffffceffcc4e4fd4ce4fd466ffe6565fc4ffffff4",
  "64fc457ffdf66ffc5ffffff5f5fd5575fd54e4fc47f6ffe4e4fc447ffc4ffdffd7f6fe6cccfceffffffccf",
  "fcecccfdeccffceffffffcedfceefcfcecccfceecffffecffcfffffffdddfdfdddfdfccefeedccfcfcccfc",
  "efdefeedddfdfeeffeef64fe6fffffff6ffeef64fdffe4fc4ff6feff65ff5fe4fc6f6ffc6f7fff6f6ffcff",
  "ffffff75fd5f77fd5fe4fcff64fdcfe4fc4ffffccffdfddf6ffe6444fc6ffffff44ffcc666ff6cedfcc666",
  "fe644dfc4644fc4ffffffc5ffd464ffc5ffffff555fd5ffffff6e6fe6545fcc4d4fcccfffccffffffeeefe",
  "eg121/eg10/dccfdcfeeffedccfdcfeeffefcdfdcfccffcdfffdedcffdcfcffdfffffffdddfffdddfdffff",
  "ffffccfdddccfdcddefdcddffddffffffe66fe6ffffff444fcc544fd4cc4fc4666fe7445ff4644fc4c65fc",
  "4ccffdff7fff7ffffff55dfd55f5fd54f4fcg13/456fc5dddfdd7f7ff776ffe7ffffff44ffcefffffffdff",
  "d567ffe644ffc464fff46effe66fffd475ffd5ffffff55fff75dffd54fffd455ffccfdffc445ffcfddffdd",
  "66ffe6f46fc6ffffff444fcc444ff45d5fd5666fe64f5fc4764fc4c44fd4dcffdcecffcfffffff5d5fdf55",
  "5fd54d5fc6544fec4ccfc4c57fc4dddfdf6f6fe65c4fd6ffffffeccfde444fd65d5fdf66eff6467fd6666f",
  "f6444fd646ffd666ffd7ffffff555fd7777ff75d5ff7744fde6f6ff677fff7dfdfff666ff6f5dfd7ffffff",
  "f66g10/ccfd7ff6ffff45fd6f44ff7f44fd6fffffff4ffd7fffffff5dfd7f5ffd7fc4ff6f44fdeff4fd6ff",
  "6fd6fffffffe6ff6g13/ddfddfddffdfddffdffffffffdfddg13/dffddfdffddfffffffdffddfddfdfffdf",
  "dffddfddfddfddfdffdffddfdfffffff44ffceffffffc64fed454fdc4c4fccffffff445fccf4cfce445fcc",
  "44ffdcecffcdffffff55ffdd5d5fdd6fffee545fcccccfcc6f6feedddffde66ffe4f4fc6ffffffff4ffe4f",
  "4ff4cf4fc46fffe64fffc46fcfcccfcfcc4fffd46g11/5fffd5ffdfd5cfcfc45f4fccefffeecfefccdfdfd",
  "d7f7ff75fdff7ffffffdd5fddffffff7d5fd5ffffffff5fffffffff7fffff5dffd57dffd7g12/5d5fd75d5",
  "fd75d5fdf5d5fd57d7fd7ddffdd7f7ff7g120/555fd7ffffffdddfdf555fd75dffd7f77ff755dfd7777ff7",
  "555fd75fffdf7fffdfffffff555fd7555fd7dd5fd7555fdf7f7fff777ff7ffffff777ff7644fd6ffffff44",
  "4fdc444fd4ffffff666ff64f5fd4666ff6444fdf45ffdf74ffd5ffffff555fd5ff5fdf4c4fd4ffffffccff",
  "fcffffffdddfddff6ff67f7ff7g12/7d7fdf5d5fd5ffffff5f5fd5755fd5555fd5ddffddfdffddffffff55",
  "5fd55f5fd57ffff7555fddfd5fdd557fd5dddfdd77fff7667fefffffff445fcc467ff44c5fc4667feeffff",
  "ff745fc45f5ff544ffd474ffe5ffffffdddfdd555fd5ccdfcc745fcc4c5fc4457fc6dddfdd677ff6664fe7",
  "ffffff664fcdeecfddeeffcd776fefffffff664fc5665fc5ffffff77ffd5ffffff777fd5775fd56f4fc576",
  "4fcd6e4fc5676fcdfffffff66fe7646fc6g12/edefdc6cefc4666fe6647fc46cffc4746fe46fffd475ffd5",
  "ffffff757fd5f57fd5ef6fe6747fdc6c6fc5g12/66efe744ffc6ffffffe66fee644fdf4cffc466ffee447f",
  "c46f4ff4444fd4c4ffd46fffc5ffffff555fd5ffffff4ccfcc55dffdffffff656fc4dfdfdf666fe6"]

/-- Packed bitset 10 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask10 : Nat := sunMask% [
  "4fffc6ffffffff5fdd4f4fd45fffd46f7fe64f5ff4ff4fcfff4fc44fffd46ffff7ffffff5f5ff5ffffff4f",
  "4fcf5f4fcc4f4fc44f6fc4dfdffd6fffe6544fceffffff444ffc444fdcffffff666fee445fcc644fcc4fff",
  "ccf6fffeecffcdffffff555fdd555fdd4c4fcc544fccffffff456fcddddfddffffffcccfdeffffff444fdc",
  "f4ffd44c4fd4666ff6ffffff7f5fd4666fff44ffd464ffd5ffffff55ffd5555fdf4f5fd45f4fdc4c4fd455",
  "6fd4dddfdf666ff6cccfdeffffff666fee444fd64c4fc7666fe6445fc6644fc6544fc644fff664ffc7g18/",
  "4c4fc6544fce4c4fc6556fc7ddffdfffffffccffcfffffffccffccccffdccdffcdfeffefffffffecffcccc",
  "ffccccffdcfcffddffffffdfffddffffffccffccdcffccccffcdcdffcg11/ee676fe6g12/cdcfde4d4fc66",
  "76fe6455fcf654fc6454fd655ffd665ffc7ffffff555fd7555fd74f5fc65f4fce4d4ff6456fc6ffffff676",
  "fe6ff4fc6fffffff44ffcfffffffd4fc4f66fe7f45fc4f44fc4f44fc4f6fff6f4ffc5fffffff55ff5f5ffd",
  "5fc4fc4f44fccfffffff56fd4fddfddf66fe6464fc6ffffffceffcc464fd44e4fd466ffe6565fc4ffffff4",
  "64fc457ffdf66ffc5ffffff5f5fd5575fd54e4fc47f6ffe4e4fc447ffc4ffdffd7f6fe6cccfceffffffccf",
  "fcecccfdeccffceffffffccdfceefcfcecccfceccffdfecffcfffffffdddfdfdddfdfcccfcedccfcfcccfc",
  "efdefcedddfdfeeffeef64fc6fffffff6ffeef64fdffe4fc4ff6feff65ff5f64fc4f6ffc4f7fff6f6ffcff",
  "ffffff75fd5f75fd5fe4fcff64fdcfe4fc4ffffccffdfddf6ffe6444fc6ffffff44ffcc666ff6ccdfcc666",
  "fe6445fc4644fc4ffffff45ffd464ffc5ffffff555fd5ffffff6e6fe6545fcc4d4fc4cfffccffffffeeefe",
  "eg121/eg10/dccfdcfeeffedccfdcfeeffefcdfdcfccfdcdfffdcdcffdcfcffddffffffdddffddddfdffff",
  "ffffccfdddccfdcddefdcdddfddffffff666fe6ffffff444fcc544fd44c4fc4666fe7445ff4644fc4445fc",
  "4ccffdf77fff7ffffff555fd55f5fd54f4fcg13/456fc5dddfdd7f7ff776ffe7ffffff44ffccfffffffdff",
  "d567ffe644ffc464fff466ffe64fffd475ffd5ffffff55ffd555ffd54fffd455ffccfdffc445ffcfddffdd",
  "66ffe6f44fc6ffffff444fcc444ff45d5fd5666fe64f5fc4744fc4444fd4dcffdcecffcfffffff555fdf55",
  "5fd54d5fc4544fcc4c4fc4457fc4dddfdf6f6fe6544fd6ffffffcccfde444fd65d5fd7666ff6445fd6666f",
  "f6444fd644ffd664ffd7ffffff555fd7777ff75d5fd7544fde6f6ff6777ff7dddfff666ff6f55fd7ffffff",
  "f66g10/c4fd7ff6ffff45fd6f44fd7f44fd6fffffff4ffd7fffffff55fd7f5ffd7fc4fd6f44fdeff4fd6ff",
  "6fd6fffffff66ff6g13/ddfddfddfddfddfddffffffffdfddg13/dffddfdffddfffffffddfddfddfddfddf",
  "dffddfddfddfddfdffdffddfdfffffff44ffceffffff444fcd454fdc4c4fccffffff445fccf44fcc445fcc",
  "44ffdcecffcdffffff55ffdd555fdd6f7fee545fcccccfcc6f6feedddffd666ffe4f4fc6ffffffff4ffc4f",
  "4fd44f4fc46fffe64fffc46f4fc4cfcfcc4fffd46g11/5fffd5ff5fd54f4fc45f4fccefffeecfefccdfdfd",
  "d7f7ff75f5ff7ffffff5d5fddffffff5d5fd5ffffff5f5fffffffff7f7fff5dffd57dffd5g12/5d5fd55d5",
  "fd55d5fdf5d5fd55d7fd5dddfdd7f7ff7g120/555fd7ffffffdddfdf555fd75dffd7f77ff7555fd7777ff7",
  "555fd75fffd77fffdfffffff555fd7555fd75d5fd7555fdf7f7ff7777ff7ffffff777ff7444fd6ffffff44",
  "4fdc444fd4ffffff666ff64f5fd4666ff6444fdf45ffdf74ffd5ffffff555fd5ff5fdf4c4fd4ffffffccff",
  "fcffffffdddfddff6ff6777ff7g12/555fdf5d5fd5ffffff5f5fd5755fd5555fd5ddffddfdffddffffff55",
  "5fd55f5fd57ffff7555fddfd5fd5557fd5dddfdd777ff7667fefffffff445fcc445ff44c5fc4667fe6ffff",
  "ff745fc45f5ff544ffd474ffc5ffffffdddfdd555fd5ccdfcc545fcc4c5fc4457fc6dddfdd677ff6664fc7",
  "ffffff664fcdeecfddeeffcd776fe7ffffff664fc5665fc5ffffff77ffd5ffffff775fd5775fd56f4fc576",
  "4fcd6e4fc5676fc5fffffff66fe7646fc6g12/edefdc6c6fc4666fe6647fc464ffc4746fc46fffd475ffd5",
  "ffffff757fd5f57fd56f6fc4747fdc6c6fc5g12/666fe744ffc6ffffff666fee444fdf4cffc466ffe6445f",
  "c46f4ff4444fd444ffd46fffc5ffffff555fd5ffffff4c4fc4555fddffffff456fc4dfdfdf666fe6"]

/-- Packed bitset 11 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask11 : Nat := sunMask% [
  "e6f6eeffffff26f2aa26fbaaffffff23f2ee26f2ab22f2aff2ffaaaeffba6fffefffffffa2f2aaffffff33",
  "f3bbbbfbbb33f3bbffffff23f2ae32f6baf6f76ef3ff2bfff2faf2f32ffffffffaff6ef2fa2bfff3bbfff2",
  "2af6ff7ffaff2bfffffff2f2faf2f22af3f33ffbfbbffffffff6ff6ef3f2aaf2fe2aeffffebaffbeaeffaa",
  "g12/eafffaaaffabaaffaaeaffaaafffbbaaffabffffffaaffaaaaffbafbffbbg16/eeabffaabafffa6ff6",
  "7ebff22a2ff26a2ff32afffffffff26affffff2ff2af2ff22a2fff3a6fff6fffffffaff22affffff3ff33f",
  "bffbbb3fff3b6ff66e6ff2aa7ffe2b66f66fa2f22bf7f3abg12/aafaeb2fff2b22f2ab66f6ff2eff7b22ff",
  "2bfffffff2f32fa2f22b33ff7bbbfbfb33f3fb6ef66ff3f2ab33f62bffffffaaffeafefaeaeafbeaffffff",
  "aafaeaaafaebaaffeaaafaeaaefffaaeg10/aafeeeaafaeabbfbfbbbfbfbbbfbfbeeffeeabfafabffeee66",
  "f66ea2f27a26f26aa2f3eaffffffaafaeb22f26b66f6ee23f26a26ff7a22ff6fffffffa2f26aa2f26affff",
  "ffbbfffbg12/27f2ea33f67afff6feeff22aeff26a6ff33fffffff6ff26e6ff2fb6fffee6fff6a6ffffa7f",
  "ff6fffffffeff2faeff22a7ff33bfffbbb7ff73b6fff6e6ff2abffffaa76f6eeb2f26a36f26a32f3faffff",
  "ff76f66ebafaebffffff32f26b36ff7a33ff6bfffffff2f3eab2f26f73f37bffffff33f77f76f66ef3f2ea",
  "32f66a66ff6eeaf22bffffff63f32affffff62f26ae2f22beaffaa62f22a66ff3a73fffbffffffe2f22ae2",
  "f22af3f33bfffbbf73f33bf7f66ef7f6ef72ff2aeffeefabfaabaffaafaffbabffffffefffffeffeefabfa",
  "abfbffebaffffbabffabg12/abfaabbbfbffbbffbbbbfbfbffffffaffabbbbfeab76ff6ebfff3b26ff2f22",
  "ff2affffff67ff7effffff22ffeae6ff6e37ff3bf6ff2bfffffff2ff2bbfff2a33ff7fbbffbbb3ff3b66ff",
  "6e33ffaa32fffa66f66eeafbaa26f22a22fb2affffff22f26a66f66f22ffaaffffff26ff3a3aff2bffffff",
  "e6f66eb2f2aa33f33bg12/eefeee23f3aafaffaa66fe6fb3f3fb66f66f62f76bffffffa3f26b22f26baefa",
  "eb22f26b66ff7b62ff6bffffffb3f37ff6f66f33f37bfbfbff77f77f66f66f27f2eb77ff7g124/6ffaffa7",
  "b2ff27f2ff36bffffff3ffb7bffffff6ff6ff2ff26b2fff7bg12/aff26ffff26b3ffb7bffffff3fff7beff",
  "66f2ff2ebfff66b66f67eaaf22a26f22a22f32fffffff6ef66e23f22b22f2aa6af32a7fff7faafffbfffff",
  "ff2f2faffffff33fb3bbbfbbbf3f33bf7f77fffffff32f63a66f66eb3f33b67f22af2f32affffff2ff66a2",
  "2f22f22f2aa2af22baefffaabffabffffffb2f36aa2fa2ab3f3fbbbfbfb33f33bf6f66e23f2ae3af72af6f",
  "f6efaf22af6faaaf2ff2afffffff2f26af2f22ffff2effafaaaf6fffff2ff2bfffffffafa2afeffeef3ff3",
  "bfbfbbbfffb3bf7f77ff3f2aafafeaag126/bffbbg10/bbbg12/bffbbfbffbbbffffffbfffbbbfffbbffff",
  "fffffbfbbffbbbbfffbbbffbfbbffbfbffffffbffbbbbffffb66f66fffffff66f66ff2f32bffffff26f26b",
  "22f22b22f2ab22f2fb27ff3b32fffbffffffa2f22baaffaf33f33bbbfbbbfff3fbfff66g19/a2f2aa2ffae",
  "a22f3aaffffff22ffea32f2ab6af2be22f3aaaeffba22ffabfffffff6ffeeaafaaa33ffbbbbfbbfb3f3bb6",
  "ef6ef23f3aaf6f6eeffffffb3f33b37f33bf3f33bfffffff7f77fb7f7fbffffff33f33bbfffbbbbffbbfff",
  "ffff7ff7fbff3bb33f33bbbfbbbf3f33b77ff7f33f3bb33f73bffffffb7f33bfffffffff3fffffffff3fb7",
  "fffffffbbf3bbf7ffffb7ff7bb3ff3bffffffb3f37bb3f33bffffffbbffbbb3f37bf7f77fb3f3fbb7f77b7",
  "ff77fb3ff7b77f77f33fb7bffffff33f37b33f37bbbfbfb33f37bf7fffbf3fffbffffffbbf37bf7f7ff33f",
  "37bffffff33f37b77f77f33f3fb77f77f77f6feeeffba66f23ag12/66f27eeefabb66f2ba66f33a77ff3bg",
  "13/6f23ae6f23a77f73bffffff77f33b6ff67e67f2ba76f6ba66f7eea2f32a27f32ag12/66f7fe62f72f22",
  "f3aaf3f33f27ff3e22ff2bffffffaafbaaa2f32abbfbbbbbfbbb33f33b76f76f27f3aa32f76a66ffeea2ff",
  "2af6f22f22f72affffff22ff6a26f2fb6ef6ee22f22bf6ff3a2aff2bffffffa2faaaffffff33f33bfbfbfb",
  "ffffff66f66e33fbbf36f62a66f66ea6fe2aa6ff2a26f72affffff26f66abefeabffffff27f62e37ff3bf6",
  "ff2bfffffffef66ea6f63a37f73bffffff3ff73b66fe7e27f7abffffff"]

/-- Packed bitset 12 in the quad geo6r05pos x certificate. -/
noncomputable def certificateQuadGeo6R05PosXMask12 : Nat := sunMask% [
  "66f6eeffffff26f2aa22f3aaffffff23f2ea22f2ab22f2aff2ffaaaeffba6fffefffffffa2f2aaffffff33",
  "f3bbbbfbbb33f3bbffffff23f2aa32f6baf6f76ef3ff2bfff2faf2f32ffffffff2ff6af2f22bfff3bbfff2",
  "2af6ff7ff2ff2bfffffff2f2faf2f22af3f33ffbfbbffffffff6ff6ef3f2aaf2f62aeffffebaffbaaeffaa",
  "g12/aafffaaaffabaaffaaaaffaaafffbbaaffabffffffaaffaaaaffbafbffbbg16/eeabffaabafffa6ff6",
  "7ebff22a2ff22a2ff32afffffffff26affffff2ff2af2ff22a2fff3a6fff6fffffffaff22affffff3ff33f",
  "bffbbb3fff3b6ff66e2ff2aa3ff62b66f66fa2f22bf7f32bg12/aafaeb2fff2b22f2ab66f6ff26ff3b22ff",
  "2bfffffff2f32ba2f22b33ff3bbbfbbb33f3fb66f66ff3f2ab33f62bffffffaaffeafefaeaaafbeaffffff",
  "aafaeaaafaebaaffeaaafaeaaefffaaafffbffffffaafaeaaafaeabbfbfbbbfbfbbbfbfbeeffeeabfafabf",
  "feee66f66ea2f27a26f26a22f36affffffaafaeb22f26b66f6ee23f26a26ff7a22ff6fffffffa2f26aa2f2",
  "6affffffbbfffbg12/23f2ea33f67afff6feeff22a6ff22a6ff33fffffff6ff26a6ff2fb6fffee6fff2a6f",
  "fffa7fff6fffffffeff2faeff22a7ff33bfffbbb7ff33b6fff6e6ff2abffffaa76f66eb2f26a36f26a32f3",
  "faffffff76f66ebafaebffffff32f26b36ff7a33ff6bfffffff2f36ab2f26f33f37bffffff33f37b76f66e",
  "f3f2ea32f66a66ff6ee2f22bffffff63f32affffff62f26a62f22beaffaa62f22a66ff3a73fffbffffffe2",
  "f22ae2f22af3f33bfffbbf73f33bf7f66ef7f6ef72ff2aeffeefabfaabaffaabaffbabffffffefffffeffe",
  "efabfaabfbffabafffbbabffabg12/abfaabbbfbbfbbfbbbbbfbfbffffffaffabbbbfeab76ff6ebfff3b26",
  "ff2f22ff2affffff67ff7effffff22ffaa66ff6e37ff3bf2ff2bfffffff2ff2bbfff2a33ff3bbbffbb33ff",
  "3b66ff6e33ffaa32fffa66f66eaafbaa26f22a22f32affffff22f26a66f66f22ffaaffffff26ff3a32ff2b",
  "ffffffe6f66eb2f22a33f33bg12/eefeee23f3aafaffaa66f66fb3f37b66f66f22f36bffffff23f26b22f2",
  "6baafaeb22f26b26ff7b22ff6bffffffb3f37bf6f66f33f37bbbfbff77f77f66f66f23f2eb77f77g124/6f",
  "faff27b2ff27b2ff36bffffff3ff37bffffff6ff6ff2ff26b2fff7bg12/aff26bfff26b3ff37bffffff3ff",
  "f7b6ff66f2ff2ebfff66b66f67ea2f22a26f22a22f32fffffff66f66e23f22b22f2aa22f32a77ff7faafff",
  "bfffffff2f2faffffff33f33bbbfbbbf3f33bf7f77fffffff32f63a66f66eb3f33b27f22af2f32affffff2",
  "ff26a22f22f22f2aa22f22baefffaabffabffffffb2f32aa2f22a33f3fbbbfbfb33f33bf6f66e23f2ae32f",
  "72af6ff6ef2f22af6f22af2ff2afffffff2f26af2f22bfff2affafaaaf6fffff2ff2bfffffff2f22afeffe",
  "ef3ff3bfbfbbbfff33bf7f77ff3f2aafafeaag126/bffbbbfffffffffbbbg12/bffbbbbffbbbffffffbfff",
  "bbbfffbbffffffbffbfbbffbbbbffbbbbffbfbbffbbbffffffbffbbbbffffb66f66fffffff66f66ff2f32b",
  "ffffff22f26b22f22b22f2ab22f2fb27ff3b32fffbffffffa2f22baaffaf33f33bbbfbbbfff3fbfff66g19",
  "/a2f2aa2ff2aa22f3aaffffff22ffea32f2ab22f2ba22f3aaaeffba22ffabfffffff6f7eeaafaaa33ffbbb",
  "bfbbf33f3bb66f6ef23f3aaf6f6eeffffffb3f33b37f33bf3f33bffffff77f77f33f3fbffffff33f33bbff",
  "fbbbbffbbfffffff7ff7fbff33b33f33bbbfbbbf3f33b77f77f33f3bb33f73bffffffb3f33bfffffff3f3f",
  "ffffffff3f37fffffffb3f3bbf7f7ffb7ff3bb3ff3bffffffb3f33bb3f33bffffffbbfbbbb3f33bf7f77fb",
  "3f3fbb3f73b7ff77fb3ff7b77f77f33f37bffffff33f37b33f37bbbfbfb33f37bf7fffbf3ff7bffffffb3f",
  "37bf7f77f33f37bffffff33f37b77f77f33f3fb77f77f77f67eeeffba66f23ag12/66f27aeefabb66f2ba6",
  "6f33a77ff3bg13/6f23ae6f23a77f33bffffff77f33b6ff67e67f2ba76f63a66f76ea2f32a27f32ag12/66",
  "f7fe22f32f22f3aaf3f33f27ff3a22ff2bffffffaafbaaa2f32abbfbbbbbfbbb33f33b76f76f23f3aa32f7",
  "2a66ff6ea2ff2af6f22f22f32affffff22ff6a22f2fb66f6ee22f22bf6ff3a22ff2bffffffa2f22affffff",
  "33f33bfbfbbbffffff66f66e33f3bf32f62a66f66ea6f62a26ff2a26f72affffff26f66abefeabffffff27",
  "f62a37ff3bf6ff2bfffffff6f62aa6f63a37f73bffffff3ff73b66f67e27f7abffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3600/"])
private noncomputable def m2 : Nat := certificateQuadGeo6R05PosXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo6R05PosXMask1
private noncomputable def m3 : Nat := certificateQuadGeo6R05PosXMask2
private noncomputable def m4 : Nat := certificateQuadGeo6R05PosXMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R05PosXMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R05PosXMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R05PosXMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R05PosXMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R05PosXMask8
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := (sunMask% ["g3600/"])
private noncomputable def m13 : Nat := (sunMask% ["g3600/"])
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := certificateQuadGeo6R05PosXMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo6R05PosXMask10
private noncomputable def m16 : Nat := (sunMask% ["g3600/"])
private noncomputable def m17 : Nat := (sunMask% ["g3600/"])
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := (sunMask% ["g3600/"])
private noncomputable def m20 : Nat := certificateQuadGeo6R05PosXMask11
private noncomputable def m20c0 : Nat := certificateQuadGeo6R05PosXMask12
private noncomputable def m21 : Nat := (sunMask% ["g3600/"])
private noncomputable def m22 : Nat := (sunMask% ["g3600/"])
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9068]
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 30 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [75386, 54776, 9111, 22309, 30936, 50682, 164285, 131334, 100617, 63187, 34214, 104168, 50776,
    248681, 50722, 75562, 50856, 242775, 83525, 22713, 82091, 27948, 27957, 82050, 55099, 246945,
    34889, 83155, 34283, 209081, 9370, 9376, 201531, 242808, 30962, 31213, 31160, 99594, 63599,
    75945, 55243, 214428, 88662, 131355, 9997, 9783, 9818, 226009, 500, 9959, 270117, 270197,
    88850, 99966, 28079, 345728, 10880, 76401, 926, 222267, 183193, 184602, 34508, 76503, 219550,
    263246, 41221, 232551, 10948, 131138, 10965, 258540, 131084, 56135, 34261, 1483, 52960, 31662,
    83752, 211736, 64684, 31514, 55418, 10521, 76539, 10014, 11041, 1564, 23651, 302233, 206329,
    23579, 112027, 25087, 130285, 51017, 10452, 41387, 237116, 23602, 76131, 48358, 80314, 89914,
    240884, 89528, 154152, 55833, 136905, 112082, 1618, 159321, 1005, 104779, 127359, 222216,
    51066, 98595, 219617, 127979, 104969, 38500, 76230, 49576, 51322, 76364, 248910, 164758,
    160484, 221786, 23368, 88944, 35858, 1698, 137632, 100983, 226513, 86997, 163450, 243176,
    220153, 143300, 243194, 165563, 12042, 170812, 156399, 106590, 336160, 243737, 211097, 52136,
    270233, 106770, 148247, 340030, 243751, 265333, 11413, 170413, 165159, 261463, 251055, 137966,
    24320, 147206, 80647, 155829, 112349, 134219, 188880, 23771, 161607, 14202, 144263, 31864,
    303236, 66528, 28210, 249460, 41629, 232986, 251141, 166123, 41640, 2512, 11644, 137488,
    85933, 171241, 121394, 230709, 226554, 2694, 32251, 56410, 40370, 235752, 159417, 251735,
    51817, 56467, 2127, 226729, 318238, 247429, 171269, 86090, 340981, 109826, 121097, 247454,
    38814, 183602, 11247, 28545, 11826, 170736, 243517, 242298, 104904, 267444, 66054, 25493,
    109992, 207268, 98879, 92308, 215772, 295126, 14407, 252916, 13407, 14486, 92390, 57345,
    58342, 93166, 57380, 171539, 266748, 68267, 320548, 170929, 93343, 122743, 114879, 306232,
    32587, 323066, 67440, 313025, 48961, 53535, 165977, 266930, 93520, 65676, 271282, 42094,
    76701, 64939, 2379, 144149, 207216, 2437, 1879, 143289, 137467, 166128, 42172, 56860, 82622,
    316207, 48409, 34962, 56455, 161575, 247413, 34555, 56521, 336668, 336791, 315124, 42415,
    147491, 211067, 90119, 147513, 58006, 263275, 25530, 66666, 130511, 291004, 161310, 147361,
    101638, 231487, 14321, 210174, 222405, 147873, 98910, 58128, 153618, 12642, 115148, 33963,
    14372, 197008, 223649, 42436, 159500, 31968, 215784, 92363, 112680, 195445, 40528, 235120,
    177314, 202668, 266110, 78356, 36035, 122317, 235539, 36076, 112695, 232883, 77632, 152237,
    171566, 256939, 66313, 89031, 317295, 247624, 166518, 185402, 181600, 105705, 211429, 78738,
    112967, 115546, 68373, 221641, 210131, 85992, 127949, 39133, 131872, 88583, 137605, 2238,
    165998, 87164, 65751, 185236, 210073, 57670, 41466, 1943, 261294, 145917, 102633, 65887,
    164974, 39261, 28531, 197952, 188809, 226216, 66602, 118169, 132367, 267466, 189017, 122104,
    135152, 106012, 138455, 114433, 77035, 290866, 290887, 66754, 89780, 66801, 118206, 102239,
    192173, 235100, 93094, 181586, 303758, 15376, 243593, 14581, 305922, 165964, 242157, 156698,
    94255, 99118, 88606, 327554, 295214, 156859, 294902, 216314, 212001, 52164, 35070, 186368,
    302496, 330924, 206112, 358844, 272529, 216408, 208089, 346588, 220483, 216777, 118613,
    227583, 267983, 149143, 333878, 149231, 186548, 107595, 178423, 186587, 332405, 326622,
    341490, 291410, 82812, 44563, 266178, 101974, 16934, 345957, 330283, 107624, 216910]
private theorem eq2c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [227844, 291444, 167723, 280245, 332052, 5845, 118686, 53616, 70673, 178608, 162606, 212345,
    331513, 149476, 335620, 332615, 79142, 203496, 191305, 82853, 44809, 315494, 264039, 354828,
    249757, 335659, 256601, 254182, 311646, 340351, 351884, 233551, 327736, 40603, 270716, 302829,
    168029, 281958, 132831, 217564, 168136, 132891, 195811, 124201, 212732, 290242, 356486,
    232280, 335739, 288098, 228568, 72232, 288181, 193929, 217696, 298496, 18164, 88004, 337187,
    228651, 245126, 310047, 254544, 326757, 60158, 348052, 248108, 81847, 290334, 18399, 36808,
    60195, 343868, 46285, 212841, 60281, 300192, 294277, 60680, 338338, 46345, 249939, 152972,
    256759, 357062, 60981, 358859, 234116, 96477, 309349, 310193, 96916, 172973, 254962, 331703,
    229152, 325116, 313242, 152673, 335918, 336367, 311348, 272094, 331739, 335931, 19970, 248434,
    269365, 333722, 145321, 335953, 218446, 174935, 26970, 284090, 61638, 281076, 131561, 205217,
    345310, 97307, 305872, 33224, 213220, 310329, 27015, 281099, 332518, 97350, 358865, 306912,
    229290, 294778, 205255, 61947, 299085, 107848, 330069, 62095, 141875, 103311, 107881, 327814,
    358880, 328192, 180318, 74023, 335970, 293697, 326208, 33315, 188053, 199423, 358902, 333195,
    230950, 113377, 213313, 20529, 188189, 99446, 255347, 321246, 224002, 336001, 199467, 202427,
    97709, 358912, 230989, 325809, 326246, 200677, 20912, 329868, 182855, 310407, 271014, 274744,
    173001, 181030, 255748, 47814, 111019, 169629, 99473, 29726, 336050, 336094, 272772, 256022,
    335476, 27369, 246794, 304902, 336123, 130249, 219388, 191580]
private theorem eq2c450 : m2c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [22, 22260, 54790, 27425, 127021, 37311, 143014, 29912, 40867, 153140, 63414, 111938, 712,
    86284, 203550, 34744, 75607, 75580, 257558, 202228, 137142, 22628, 63361, 55039, 256856,
    111844, 158938, 158959, 33541, 160455, 242915, 80369, 169996, 63246, 30087, 35333, 41355,
    252617, 82223, 54973, 99538, 75616, 75694, 146652, 1353, 64155, 98538, 104477, 41321, 1506,
    76284, 111998, 23322, 117848, 185207, 112230, 81033, 55972, 119732, 1503, 249127, 12791,
    106628, 284557, 48626, 90400, 25920, 303331, 48940, 67546, 54630, 1017, 104397, 226148, 75883,
    10187, 120607, 30153, 1046, 170293, 75828, 222231, 175464, 63839, 275323, 89605, 247080,
    256907, 203644, 172864, 51242, 197854, 240367, 36013, 92419, 42895, 266763, 170911, 238244,
    14991, 67331, 177182, 15033, 262276, 114968, 77836, 77843, 106832, 15569, 219905, 88877,
    127407, 223593, 88702, 80600, 98639, 155786, 137624, 159389, 261811, 325873, 112133, 332935,
    184899, 220010, 11594, 131101, 101547, 229997, 145880, 153273, 12378, 43180, 197696, 104855,
    188715, 128139, 42277, 42360, 165531, 127844, 307427, 51903, 13116, 13777, 203368, 190305,
    111625, 222079, 92495, 105814, 177471, 165937, 247671, 16659, 275397, 315366, 189321, 294128,
    174288, 298033, 295400, 5755, 155380, 91287, 167773, 167787, 5938, 278234, 283492, 7395,
    190827, 348160, 303721, 140825, 338354, 277377, 343456, 284811, 358940, 301848, 8982, 109118,
    310464, 75025, 358951, 281653, 358966]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [37181, 88367, 40795, 9177, 49469, 126991, 91491, 206193, 86799, 41076, 29889, 52947, 22522,
    22573, 99562, 158888, 22578, 49472, 37322, 22552, 120250, 76783, 100808, 51693, 10433, 109641,
    23702, 104574, 82162, 64064, 1113, 136202, 51653, 1371, 51672, 57638, 77178, 170983, 89396,
    80776, 36142, 147013, 137837, 129635, 202516, 266399, 77655, 122703, 115474, 13984, 54204,
    115617, 333859, 332600, 75002, 219313]
private theorem eq4 : m3 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [80222, 261388, 49469, 126991, 63095, 9093, 82064, 126994, 37266, 37552, 27491, 63121, 75523,
    246897, 119817, 35307, 52548, 29866, 37322, 22552, 153119, 170059, 63640, 242873, 55690,
    164749, 22522, 22573, 9152, 102338, 75665, 275, 234866, 120636, 80390, 31801, 131665, 159332,
    51307, 48387, 175667, 81556, 99562, 158888, 120250, 51653, 100808, 170983, 86841, 236610,
    173181, 49631, 241540, 89510, 251525, 241263, 57720, 236579, 252318, 83505, 65924, 247395,
    105644, 315172, 67378, 57587, 52248, 198663, 79023, 341128, 90714, 237445]
private theorem eq5 : m3 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [88367, 261388, 22381, 126991, 9093, 63121, 75500, 28022, 37266, 119817, 99577, 41076, 63095,
    52947, 134093, 91491, 22573, 9152, 102338, 75665, 206193, 29866, 54380, 37316, 170059, 31801,
    100812, 48387, 82339, 23702, 93465, 158888, 22578, 49472, 1113, 160584, 104923, 136202, 80390,
    170983, 120636, 159332, 241176, 170381, 63854, 104574, 190081, 166709, 53325, 136690, 129635,
    211825, 122703, 165895, 81556, 13984, 82464, 99054, 4313, 52248, 198663, 79023, 354129,
    237441, 161430, 75002]
private theorem eq6 : m3 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [37181, 80222, 95, 49469, 63095, 27491, 110, 360, 37552, 35307, 63867, 86799, 9093, 29889,
    120319, 206193, 22522, 9152, 102338, 275, 91491, 52548, 142, 22552, 242873, 120254, 131665,
    51307, 10433, 55860, 122727, 99562, 22578, 49472, 51653, 234866, 80390, 1371, 1386, 51672,
    225849, 159332, 1238, 52985, 109641, 117875, 87123, 11726, 276378, 240281, 202516, 77655,
    215593, 175667, 288983, 77054, 148192, 81599, 115621, 198659, 309021, 341128, 90714, 237445,
    320874, 219313]
private theorem eq7 : m3 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [27517, 235631, 37266, 37552, 49461, 126983, 63095, 9093, 22284, 230805, 76, 52750, 40882,
    224844, 230848, 40898, 90929, 75539, 75523, 246897, 9152, 102338, 30000, 54946, 75694, 146652,
    257558, 202228, 33541, 75665, 160455, 275, 75813, 31015, 214874, 63272, 63389, 75759, 242915,
    80369, 76023, 252565, 50713, 48194, 9795, 158980, 9641, 185118, 22522, 22573, 9486, 103392,
    153117, 63640, 119732, 1503, 237922, 49552, 80390, 159332, 56009, 23902, 176329, 215130,
    111979, 50920, 63365, 55035, 251663, 76385, 83462, 80580, 252458, 22991, 23197, 251592,
    131665, 48387, 55690, 241176, 117875, 164749, 134093, 120319, 38612, 223542, 99538, 75616,
    37322, 22552, 104397, 51289, 38706, 120607, 1675, 27728, 176312, 257206, 23183, 190029,
    160584, 134586, 80551, 1386, 80488, 265793, 10549, 98515, 1063, 10284, 2354, 173380, 147467,
    56841, 65871, 120848, 283081, 147822, 110043, 237324, 89545, 155291, 175464, 1238, 32185,
    266030, 63825, 170381, 145522, 112105, 11101, 83567, 166090, 57720, 12279, 183058, 235996,
    181437, 247395, 152910, 131116, 137753, 99741, 43186, 240822, 102437, 112399, 220137, 166781,
    220171, 135116, 57269, 243783, 203799, 201594, 216129, 1021, 75887, 55751, 219701, 76796,
    49662, 1223, 134149, 35831, 76431, 86841, 38759, 170360, 236610, 76252, 64736, 49983, 146868,
    80600, 226301, 25094, 155786, 104612, 247275, 137676, 1782, 185481, 42062, 166703, 248943,
    241540, 251525, 262134, 211802, 12307, 226344, 215686, 236579, 286893, 252318, 266305, 65901,
    3489, 215700, 54433, 57034, 24474, 25341, 127777, 35791, 316371, 191601, 48570, 127844, 38693,
    241205, 51903, 100328, 92839, 57191, 190142, 93661, 105974, 190249, 93676, 297707, 39395,
    138071, 37675, 207431, 3588, 68510, 115225, 43350, 36350, 279824, 105369, 189157, 185777,
    226597, 338081, 253105, 177109, 175667, 315172, 270143, 24867, 42939, 175826, 156661, 251824,
    177182, 48927, 81556, 39706, 161854, 57587, 285044, 251182, 106832, 59113, 121905, 67557,
    166684, 299560, 156757, 275899, 4874, 110446, 296972, 70830, 134338, 254091, 212378, 285759,
    358990, 277032, 72221, 283492, 72291, 297013, 251399, 305972, 194028, 96316, 262076, 254720,
    212964, 304548, 275575, 158700, 187731, 19947, 354060, 97338, 141832, 8982, 53839, 359001,
    324850, 221242, 117596, 142856, 221422]
private theorem eq8 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22, 22260, 80222, 261388, 82068, 126998, 54790, 27425, 27773, 55011, 234866, 120636, 27491,
    63121, 9494, 376, 99577, 63867, 243072, 112242, 100691, 127037, 203550, 34736, 82339, 55860,
    256907, 172864, 7395, 259829, 277377, 264706]
private theorem eq9 : m8 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9068]
private theorem eq10 : m8 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (8, -7, -7) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9068]
private theorem eq11 : m8 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (8, -5, -7) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9070]
private theorem eq12 : m8 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (8, -7, -5) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [9068]
private theorem eq13 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, -1, -3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9070]
private theorem eq14 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, -3, -1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [88367, 75386, 40781, 82039, 230811, 37266, 37311, 75500, 22573, 158851, 54380, 27551, 75607,
    30998, 50755, 137140, 22628, 83525, 158888, 146652, 22578, 35502, 169996, 203542, 37322,
    48307, 55039, 55099, 80323, 214428, 348, 642, 40305, 242915, 9818, 500, 267316, 9608, 9641,
    281750, 225672, 100930, 252296, 111866, 41076, 11011, 219550, 263246, 234890, 222261, 183193,
    127365, 184602, 34508, 31662, 86923, 34744, 80428, 91698, 82162, 10575, 214019, 120161, 23322,
    103449, 185207, 82339, 136905, 10981, 196353, 164206, 315099, 226115, 31291, 56133, 120636,
    64155, 1178, 82352, 926, 119579, 100808, 63825, 76252, 89317, 119732, 30205, 117885, 31601,
    136202, 98514, 55972, 170360, 1017, 56153, 30135, 24290, 23597, 55833, 1506, 23702, 34263,
    51322, 51017, 222231, 80314, 64791, 147053, 226513, 238047, 236205, 23989, 41599, 241263,
    90045, 203644, 166121, 1890, 89914, 223593, 160542, 80600, 196240, 85453, 197717, 189924,
    165994, 86997, 176760, 64939, 24358, 266413, 188880, 247080, 303621, 2379, 161605, 78096,
    147467, 224855, 12279, 145546, 234989, 215686, 54430, 24010, 101038, 43180, 136237, 100027,
    173836, 307427, 13116, 92864, 112302, 24271, 38759, 23138, 213720, 64837, 221529, 32209,
    93537, 236822, 155829, 65258, 166024, 76701, 41569, 225739, 308654, 211347, 131101, 281773,
    101547, 83807, 53329, 336791, 247454, 39289, 104680, 54462, 50394, 184915, 56621, 136941,
    43217, 206615, 269942, 323257, 42396, 266399, 35990, 243194, 200337, 283026, 181698, 92926,
    226995, 32303, 207268, 98886, 200226, 138969, 213816, 232940, 198034, 105629, 66285, 53232,
    4194, 122582, 29275, 317281, 114824, 89060, 122661, 181600, 25839, 253361, 243735, 24154,
    323066, 82706, 170961, 121905, 12971, 101513, 266349, 11247, 260819, 49936, 37385, 188999,
    15270, 226985, 207256, 106012, 291000, 110011, 205702, 247532, 112588, 290811, 111207, 122132,
    58156, 102239, 147608, 40542, 201333, 138536, 267573, 236904, 78356, 114546, 58350, 210882,
    54190, 135309, 14793, 314580, 191988, 53483, 121774, 318965, 118360, 105580, 66240, 4157,
    220286, 148178, 42792, 137875, 67096, 177062, 177397, 122498, 81497, 42832, 243721, 67187,
    177109, 13824, 66313, 311092, 78651, 68279, 30498, 89031, 43660, 190305, 191760, 290160,
    211404, 238244, 14991, 122703, 225175, 123259, 48927, 81536, 13984, 15033, 81602, 263023,
    100087, 148247, 48940, 210147, 276476, 25431, 78244, 226746, 15190, 177271, 25530, 13184,
    226835, 114433, 127859, 105247, 24574, 189104, 92326, 3568, 114515, 237324, 252912, 82640,
    4437, 31986, 58270, 36321, 209302, 261500, 177314, 14636, 313042, 143233, 121729, 156294,
    110228, 181806, 359017, 253280, 278607, 51605, 105644, 39618, 13777, 183652, 276427, 85698,
    183677, 215933, 67331, 336160, 25889, 165895, 162545, 58587, 101830, 165964, 203829, 154434,
    94255, 297752, 330363, 88592, 336369, 184291, 327578, 110399, 320605, 320109, 320500, 115793,
    309197, 328723, 342724, 305069, 341066, 334761, 4938, 329948, 250963, 69431, 300672, 241792,
    216396, 346726, 202275, 15934, 296985, 315242, 304085, 70123, 279058, 331837, 346550, 359027,
    273135, 216627, 167276, 325980, 349121, 70176, 5558, 249715, 252482, 198663, 315366, 273237,
    311137, 70342, 227588, 273309, 216841, 332010, 172951, 178423, 116834, 238749, 354133, 191430,
    216910, 5693, 237441, 157230, 333048, 157272, 149467, 91287, 214635, 198781, 336904, 53616,
    167773, 331513, 107740, 157290, 149511, 268065, 352222, 70810, 17176, 233466, 59210, 160127]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [129754, 189366, 252446, 79233, 318479, 143460, 345487, 336930, 186836, 256578, 336945, 329166,
    336971, 336270, 182308, 254163, 32903, 333452, 251325, 312269, 251347, 348716, 340847, 71203,
    304260, 95260, 44869, 337035, 59607, 307853, 208371, 103209, 146170, 268244, 302712, 71411,
    238966, 59728, 95408, 228152, 95445, 313441, 187086, 268343, 225387, 300555, 132805, 140387,
    211250, 359040, 318675, 344512, 128877, 283396, 236401, 278216, 168029, 26480, 18078, 45802,
    187150, 326339, 132899, 232280, 72201, 283492, 321005, 286817, 245025, 18138, 228598, 337197,
    357427, 168307, 140766, 348160, 254544, 214195, 46165, 248108, 124417, 81867, 251640, 326773,
    299464, 343868, 301184, 354640, 337380, 299087, 107848, 333633, 250612, 260263, 326929,
    343558, 151227, 293697, 117193, 269548, 316276, 117206, 235445, 126407, 250226, 130208,
    234665, 197203, 180757, 255578, 85172, 137111, 234678, 126619, 267221, 229757, 315021, 180903,
    151756, 260596, 180948, 240983, 180989, 337410, 234746, 321378, 316066, 74806, 279114, 252526,
    281400, 169649, 75025, 188414, 142766, 338561, 169729, 109238, 172682, 98106, 343833, 322879,
    185044, 126782, 327161, 126797, 343996, 279708, 126848, 301638, 355302, 337480, 230576,
    297540, 355973, 48120, 234809, 358966, 75349, 133613, 109516, 353299]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1)
  c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, 1, -1) (0, 1, 1) (c15c0
  ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat := [9068]
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, 3, -1) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat := [9068]
private theorem eq17 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, 1, -3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [9068]
private theorem eq18 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, 3, -3) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9068]
private theorem eq19 : m15 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [37181, 54776, 22303, 82037, 22284, 37552, 127021, 22522, 110, 27908, 142, 169965, 75580,
    219409, 83117, 137142, 242775, 22630, 99562, 75694, 49472, 75772, 63246, 113789, 63361, 27957,
    34744, 22552, 52913, 131355, 48270, 287216, 134074, 80369, 9818, 63482, 500, 109610, 185118,
    41069, 160479, 50265, 136623, 129901, 86799, 305889, 258540, 131084, 51044, 41227, 232551,
    10948, 131138, 159003, 64684, 185193, 203550, 127998, 64364, 23949, 64064, 10769, 279055,
    117848, 77195, 81033, 55860, 112082, 104498, 104351, 309376, 11061, 197425, 51001, 234866,
    1353, 34263, 38929, 28759, 345728, 41273, 120250, 175466, 35833, 30135, 134938, 241178, 1503,
    137263, 51672, 265792, 112230, 76431, 75883, 89317, 234832, 1135, 120565, 10433, 41321, 1618,
    56133, 49576, 23602, 170293, 89528, 64837, 34957, 65238, 163450, 56879, 28517, 290653, 65924,
    3526, 137504, 159417, 197854, 154152, 88702, 91737, 170530, 155786, 101146, 226251, 100983,
    102838, 87160, 43137, 170450, 56860, 137488, 243434, 48409, 48543, 121394, 51242, 162738,
    120848, 57824, 33720, 40447, 215700, 131532, 147176, 220076, 131116, 48666, 104855, 252841,
    127515, 42360, 165531, 147346, 36220, 53997, 112073, 64736, 64791, 89450, 137952, 221550,
    104982, 105005, 336150, 206417, 132234, 92140, 262298, 316207, 25265, 128124, 153273, 326461,
    290787, 12378, 3562, 336668, 247429, 82635, 302074, 24524, 131974, 101210, 315190, 42317,
    171284, 226389, 137837, 185940, 243176, 183883, 104014, 53412, 290906, 31788, 143216, 35820,
    106104, 39492, 110084, 133744, 58342, 159529, 198010, 220207, 267647, 93922, 166368, 93956,
    58542, 3968, 320548, 122661, 24867, 191791, 225177, 57520, 3155, 122847, 85994, 82716, 30292,
    153647, 243753, 131886, 147745, 262175, 231739, 243517, 258548, 121179, 122104, 101251,
    101638, 13248, 207276, 77530, 121639, 242340, 153628, 163333, 192290, 93724, 222557, 51502,
    92367, 92368, 43402, 303758, 247229, 357030, 215822, 186270, 242382, 112713, 232901, 175743,
    13481, 3797, 85663, 253407, 110169, 13532, 58910, 106235, 90282, 215552, 221844, 4631, 152210,
    200290, 319958, 87297, 105530, 112815, 4668, 284432, 77655, 338081, 177086, 253097, 93252,
    42887, 34412, 173618, 211097, 48626, 12877, 53517, 202731, 78738, 68862, 251159, 156530,
    221641, 165906, 177471, 161854, 325514, 14041, 127925, 162572, 132619, 262731, 153979, 77843,
    115617, 219905, 12965, 181637, 242322, 198183, 307533, 284322, 226785, 147822, 66050, 122048,
    201660, 102451, 15243, 189064, 147527, 93054, 78272, 302595, 58128, 88493, 81412, 223649,
    159472, 185711, 58229, 93094, 250514, 106113, 118232, 216172, 211085, 267590, 243884, 90230,
    52621, 48763, 37435, 165661, 48885, 215593, 122637, 67222, 305922, 148219, 136332, 92495,
    272882, 67378, 213770, 122822, 294746, 57541, 284636, 25967, 15569, 340030, 273037, 26002,
    250861, 162585, 106930, 183934, 216299, 115725, 311928, 320500, 177792, 275911, 212001,
    279878, 159877, 321668, 4893, 313833, 186382, 186431, 351587, 32675, 5076, 312695, 341727,
    139460, 359062, 338184, 116090, 358611, 315240, 69582, 244172, 287445, 331910, 338196, 338209,
    148653, 216509, 312091, 336199, 359082, 111746, 69985, 207908, 178303, 198659, 216777, 227737,
    189321, 227756, 334634, 350122, 238697, 238719, 291395, 336236, 36632, 287706, 326622, 52666,
    291410, 298047, 50492, 113246, 272392, 338253, 157148, 237445, 155380, 359103, 81735, 227894,
    107695, 149419, 157256, 320878, 110705, 313305, 32842, 186741, 82853, 163887, 251985, 327438]
private theorem eq20c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [358573, 306729, 18527, 316721, 286022, 18542, 259863, 352421, 145262, 335745, 96104, 228771,
    136379, 268891, 335762, 335302, 268908, 295861, 214390, 283690, 150520, 234033, 304465,
    359108, 359121, 230298, 239297, 248289, 214289, 359148, 304490, 254785, 206265, 357194,
    256741, 351770, 324729, 359157, 346344, 335778, 7999, 245674, 254845, 18969, 306784, 330785,
    61200, 154960, 46450, 163937, 61390, 302998, 241459, 202346, 46651, 324742, 150877, 187553,
    134476, 338354, 254962, 150945, 134503, 335918, 97071, 331714, 281583, 277483, 248434, 205187,
    255116, 256994, 97132, 61638, 136428, 338397, 206673, 338404, 33226, 338423, 29629, 297105,
    358879, 314298, 20230, 8982, 246083, 359170, 99448, 97631, 255355, 359194, 250687, 260437,
    180585, 102307, 325188, 240740, 271014, 292811, 338510, 351667, 53852, 319774, 175079, 62523,
    240763, 129081, 97832, 27102, 328512, 311396, 255460, 281305, 62650, 229638, 239972, 205509,
    327045, 246498, 264874, 359206, 151468, 199690, 296314, 184121, 235913, 74808, 347531, 337437,
    225968, 328155, 143983, 255858, 277892, 331204, 338558, 181118, 181151, 230567, 75025, 172638,
    188390, 113630, 338561, 142806, 195111, 313722, 240139, 185044, 175281, 175301, 281642,
    142938, 98291, 182980, 321965, 352109, 173068, 358966, 256213, 353299]
private theorem eq20c450 : m20c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat := [9070]
private theorem eq21 : m20 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [9070]
private theorem eq22 : m20 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, -3, 1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [9070]
private theorem eq23 : m20 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, -1, 1) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9070]
private theorem eq24 : m20 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (4, -3, 3) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 29 dirs19 dirs29 (2,5,5) (2,1,1) (0,1,1) R05.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,5,5) (8,-1,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,5,5) (8,-3,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,5,5) (8,-1,-3) (0,1,1) R05.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,5,5) (8,-3,-1) (0,1,1) R05.union m3 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done3 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,-1,-1) (0,1,1) R05.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,5,5) (8,-5,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,5,5) (8,-7,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,5,5) (8,-5,-7) (0,1,1) R05.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,5,5) (8,-7,-5) (0,1,1) R05.union m8 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,-3,-3) (0,1,1) R05.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,-1,-3) (0,1,1) R05.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,-3,-1) (0,1,1) R05.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,5,5) (2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,3,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,1,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,3,-3) (0,1,1) R05.union m15 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,1,-1) (0,1,1) R05.union m15 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,5,5) (2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done17
    done18 done19
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,-1,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,-3,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,-1,1) (0,1,1) R05.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,5,5) (4,-3,3) (0,1,1) R05.union m20 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,5,5) (2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done22
    done23 done24
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done20

theorem complete : Certified 19 29 dirs19 dirs29 (2,5,5) (1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo6.R05.PosX
