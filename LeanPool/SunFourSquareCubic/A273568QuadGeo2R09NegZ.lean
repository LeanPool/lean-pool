/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R09Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R09.NegZ
/-- Packed bitset 0 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask0 : Nat := sunMask% [
  "g108/44445f666ffff4cc5fffffffdd575fffffff44f45fffffff5555df555f5fccfcdf6fe67f44647ffff",
  "fff4f445fffffffccffffffc4ffff010f4f454f1fa92fffffffbf3f3fff2f2f0f018f5f191f9f99df3f1f1",
  "f9f898f6fc54f0f010fffffff0f4f0f4f610fff050fffa98f00000f6666fff1c80g15/000f00000fffffff",
  "9111bf111f1f88f88fa3e22f15111fffffff2fe22f40400f80f00ff1913f00f04f45645f30a8ffffffffdf",
  "3fffff206f00240f1f3b9f5d7fdf113f1f88aa8fffffff04208fffffff0f610feaeaffafa22ff0a00g109/",
  "310fff5554ff118affffffffb337ffff02ff5544ffffddff1531ff931fff998cff33f2ff5544ffffffff1f",
  "4fff5148ff9100ffffffff2f2a2f66ee6f26aa2ffffffff77f7fff3b3fbf3f7f7f7fffffffff773f3fbfbb",
  "ff27ffef362a2fffffff2ffa2fffffffaf2a2ff6aa2fffffff4444ff00881fffffff91f31fff444f01200f",
  "1f191fb9999f1f1f1fffffff23f22g13/cfcccf5151ff80000ff0800ffff23ffc457ff08c3ffffffff1133",
  "fff00bfffffffff393ff1f9fff11f3ff999bffffffff404bfffffffff403ff1403ff0f03ff4907fdfdddf7",
  "f555f5fdf5fffffffdf575fff777f5fd55f5f5d5f5f55df7f7fffdfddffffd55fffd55fffffff5f555f5f5",
  "55fdf555fffdfdfffffffcfcdcf23bb2fffffff911bffff090f01890f9f999fffffff111f1f8999af81b9f",
  "f05690fffffff0f490f414d0ffffffffd898f22f22f66f66f2ffa2fffffffb3f33ffff32f32f2afffffff3",
  "7f7bf73ff3faafaaf23f22f26f22fffffff2ff22f6ffa3fa2f2aff6f6ff04910f44554f40994fffffff911",
  "31fff110f4cf54f9f999f111f9f111f1fffffffc5d54ff6118fffffff0f51ff76f32faf3f2fff99fff0f04",
  "fff464ff0884ffffffff11bffff004g14/111dffb9fdffccccff1804ff4104fffffffff4ffff0406ff000c",
  "ffea26f68800f64444f60a80ffffffff1531fff000f60010fff999f73919ff11f3fe8888ff1b51f64000ff",
  "fffff6f604f60400fea888fff810ff0380f447f4f11f93g15/382f12390f1f3b1f99bb9f113f1f98b88f89",
  "b8aff438cfffffff0f780f44fd4f8039fff0b8ff0f4a2f4f464f0f8a0fffffffff131fff020f0f822f3f1b",
  "1f1f139fffffffff8f8f4fc7ff8f033fffffff4f421f4f420faf8affff820fffffff4f644f46fc4fffffff",
  "d5575fff4c4fdddddf5fffdf55f5dg13/45c44fddefcfffffff5ff55f57555fd5555ffceccf00c00f44ff4",
  "f00880fffffff999f9fff911f1f111f1f191f11199f1fdf1f898c8f09801g13/8f40fff0400f80000ff4f4",
  "cf48080fcccecf40f8g16/0a2f50fa0f5f191f755ddf793f1fcc888f41880f44080g13/6049ffc0084ff18",
  "80ff4002ff6444ff48f1g15/044ff4a00fff3bfffd999ff55ffffc8a8ff5800fff622g14/448fff4414ff4",
  "804f11131f44564f008a1fffffff9f133fff464f0002ff1f9b1f13539fffffffe88acf11931f04420fffff",
  "ff4f420f40430fa0820fffffff01000f5f755f04980fffffff91335ffff40f00000f5f5f5f311f9f1fff1f",
  "88888f01810f04840fffffff0f40af62622ff0000ff0800f"]

/-- Packed bitset 1 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask1 : Nat := sunMask% [
  "g108/44445f666ffff4cc5fffffffd5575fffffff44f45fffffff5555df555f5fccfcdf67e67f44647ffff",
  "fff4f445fffffffccffffffc4ffff010f4f454f1fa92fffffffbf3f3fff2f2f0f010f1f191f9f99df3f1f1",
  "f9f898f6fc54f0f010fffffff0f4f0f4f610fff050fffa98f00000f6666fff1880g15/000f00000fffffff",
  "1111bf111f1f88f88f23a22f15111fffffff2f622f40400f80f00ff1913f00f04f45645f30a8ffffffff9f",
  "3fffff206f00240f1f3b1f557fdf113f1f88aa8fffffff04200fffffff0f610feaeaffaf222ff0a00g109/",
  "310fff5554ff118affffffffb333ffff02ff5544ffff5dff1131ff131fff998cff33f2ff5544ffffffff1f",
  "4fff5140ff9100ffffffff272a2f666e6f26aa2ffffffff77f7fff3b3f373f7f7f7fffffffff373f3fbfbb",
  "ff27ff6f362a2fffffff2ffa2fffffffaf2a2ff6aa2fffffff4444ff00881fffffff91f31fff444f01200f",
  "1f191fb9999f1f1f1fffffff23f22g13/cfcccf5151ff80000ff0800ffff23ff4457ff0883ffffffff1133",
  "fff003fffffffff393ff1f1fff11f3ff999bffffffff4043fffffffff403ff1403ff0f03ff0907fdfdddf7",
  "f555f5fdf5fffffffdf575fff777f5f555f5f5d5f5f55df7f7fffdfddffffd55fff555fffffff5f555f5f5",
  "55fdf555fffdfdfffffffcfcdcf23bb2fffffff911bffff090f01090f9f999fffffff111f1f8999af01b9f",
  "f05290fffffff0f490f414d0ffffffff9898f22f22f66f66f2ffa2fffffffb3f33ffff32f32f22fffffff3",
  "3f7bf33ff3faafaaf23f22f26f22fffffff2ff22f6ff23fa2f22ff6f6ff00110f44554f00994fffffff911",
  "31fff110f44f54f9f999f111f9f111f1fffffff45d54ff6110fffffff0f51ff72732faf3f2fff91fff0f04",
  "fff464ff0884ffffffff113ffff004g14/111dffb9fdffccccff1804ff4104fffffffff4ffff0406ff0004",
  "ff2a26f60000f64444f60a80ffffffff1131fff000f60010fff999f73119f711f3fe8888f71b51f64000ff",
  "fffff6f604f60400fea888fff810ff0380f447f4f11f93g15/382f12390f1f3b1f99bb9f113f1f98b88f89",
  "b8aff4384fffffff0f780f44fd4f8039fff0b8ff0f022f4f464f0f8a0fffffffff131fff020f0f022f3f1b",
  "1f1f139fffffffff8f8f4fc7ff0f033fffffff0f421f4f420faf8affff820fffffff4f644f46fc4fffffff",
  "d5575fff444fdddddf5fff5f55f5dg13/45c44fddefcfffffff5ff55f57555fd5555ffceccf00000f44ff4",
  "f00880fffffff999f9fff111f1f111f1f191f11119f1f1f1f898c8f01801g13/0f40fff0400f80000ff4f4",
  "4f40080fcccecf40f8g16/0a2f50fa0f5f191f755ddf713f1fc8888f41880f44080g13/6049ffc0084ff18",
  "80ff4002ff6444ff48f1g15/004ff4200fff3bfffd999ff51ffffc8a8ff5800fff222g14/440fff4014ff4",
  "804f11131f44564f008a1fffffff9f133fff464f0002ff1f1b1f13139fffffffa88acf11931f04020fffff",
  "ff0f420f40430fa0020fffffff01000f5f755f00980fffffff91335ffff00f00000f5f5f5f311f9f1fff1f",
  "88888f01810f04040fffffff0f402f62622ff0000ff0800f"]

/-- Packed bitset 2 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask2 : Nat := sunMask% [
  "g122/eg11/7g10/eg28/7g30/eg36/7g11/ebfffffbg40/efffff67g14/efffeg44/7g13/eefefffef7g11",
  "/eg11/effefff7fffffaffefffffffffeg22/eag49/effeeefffffffffeg136/bb3ffffff7fffff7ffffff",
  "ffbg11/bbbfff3bffff7g13/7fffffffffbfbbg33/7fffffffbffff7g23/bg36/effffbg15/eg20/7fffff",
  "6eg25/67ffeg13/efefefff77fffffffff7ffeg27/bg18/bg16/bg36/ag141/33ffffffbg27/bbfffffbg1",
  "7/7g17/bg36/bfffefbefffffffbg11/aeg10/eg23/effbfffeffffffffeg40/bg24/eg20/ef7g15/bg12/",
  "eg10/b3ffffff7g15/3g11/eeffff7efefffffefffffffffeg11/bbfffebfffffffefffffffeg27/efffff",
  "ff7g11/efffefffffff7g15/efffffffeg48/6bfef3fffffffbg15/afffeg13/ef7g10/effffffbg179/ef",
  "ffffffeg26/eg112/eebfefffffffeg20/bfff6faeffffbff777fffffffffefaffff7bfef6fffeg14/e6ff",
  "febaafff3bfffffffeg32/effeg29/efffffeg14/efefffefffffeg18/efffffffffbf3g11/62ff3ffbfff",
  "bg10/effeef33bfffag11/ef7fffff77ffbefag10/efeg28/7fffee6ffffffff7g13/eeefffffefffffeg1",
  "4/ee6fffffffffeffef"]

/-- Packed bitset 3 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask3 : Nat := sunMask% [
  "g134/7g70/eg36/7g11/ebfffffbg40/eg371/7g39/7fffff7g13/7g120/eg47/eeg26/7ffeg13/efefeg4",
  "5/bg18/bg16/bg36/ag141/33g34/bbg23/7g61/eg20/eg37/bfffeffffffffeg65/eg38/bg23/b3g34/ef",
  "ffff7eg17/eg11/bbfffebfffffffeg35/efffffff7g11/efffefffffff7g15/efffffffeg77/afffeg26/",
  "eg382/777g16/7ffff6g23/ebbefff3bg43/eg56/efffffeg114/efeg33/e6g24/efffffeg35/ef"]

/-- Packed bitset 4 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask4 : Nat := sunMask% [
  "g134/7g107/7g11/ebfffffbg40/efffff77g160/bg203/7g45/7g13/7g120/eg142/bg18/bg53/ag141/7",
  "7g59/7g124/eg97/7g39/bbg22/3g11/effffffeg17/eg11/bbg200/eg199/eg34/eg157/bff777g16/7ff",
  "ff6g19/7fffebbafff3bg100/efffffeg220/"]

/-- Packed bitset 5 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask5 : Nat := sunMask% [
  "g205/eg36/7g11/effffffbg40/eg130/eg101/eg136/bb3ffffff7g26/bbbffffbffff7g13/7g83/bg84/",
  "eg27/7g35/7g30/bg18/bg16/bg36/bg141/33ffffffbg34/bg17/7g69/bg12/eg34/effbfffeg113/bg23",
  "/bfffffff7g27/eeffff7eg17/eg11/bbg68/eg11/7g23/eg49/bg11/bg46/effffffbg327/eebg46/77g1",
  "6/7bfff7g24/bbefff3bg100/efffffeg114/eg35/e7g22/eg40/effff"]

/-- Packed bitset 6 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask6 : Nat := sunMask% [
  "g122/eg11/7g107/7g18/bg40/efffffe7g14/eg48/7g34/eg11/effffff7g18/eg77/eefffffffffeg138",
  "/7g45/7g13/7g83/bg41/bg137/bg18/bg16/bg36/bg141/33g59/7g17/bg75/eg23/effbfffeg97/7g15/",
  "bg23/bbg34/eeffff7eg17/eg11/bbg20/eg47/eg11/7g23/eg53/7fffffffbg33/eg19/bg372/bfff77g1",
  "1/affff7ffff6g19/efffebaafff3bg96/efffefffffeg114/eg59/eg29/eg10/effff"]

/-- Packed bitset 7 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask7 : Nat := sunMask% [
  "g108/4445g10/ecffffffffdf5g10/cfcg26/6fffff54g10/cf5g18/4ffff07g10/edg10/bg11/a7ffff5d",
  "ffff9dg34/cfffff65ffff8dfffffdffc55dg46/5dg20/ddg10/effffffd5dffcffdfff5fdfffff9g10/ec",
  "g10/bg10/8adfffffffffdg23/cg17/aebffffaefffcfcg110/7d7g23/7g10/df5fffffdfffdfdg14/7fff",
  "ff5g11/df7fffffffffdffdg11/bg69/eg24/eafffffag113/bg10/ddfffffffff9bg18/dfff9fdg21/dg1",
  "2/dffff9dbfff9f9fffdf9g134/b71g10/1bdfffffdg21/dffff37g12/7ffffbfdfffffffffdf9g14/eg11",
  "/bg12/2f7ffffffff77g16/67ffff66g19/bffeffbfff6ffffffb3g11/dg28/d9fffb3g16/ddffffeg17/e",
  "f7g11/dg16/cdfffffffff99g22/1f5g15/5cffff5g12/4ffff8f1fffc89g117/47g34/77dffff7bfff9bb",
  "g14/effffff4g10/ef7ffffdfdfffefffff7fdg176/7feg23/77fffffffffefeg110/5f39ffffffffeffcg",
  "21/2feff5f79ff7ffdg15/7ffff4g18/a69fffaa8fff3fbfffef7g33/cf5fffffbfffdf9g15/dg23/cf8ff",
  "fcfdfffdf4ffbbbbg10/efffffffffbfbg10/afffffffbffbbfbg32/efeffffbfbffaeg10/bbd9g11/dfff",
  "ffffff3g11/3f5ffffffff33g17/7ffffbg13/dg16/7f3ff"]

/-- Packed bitset 8 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask8 : Nat := sunMask% [
  "g134/7g10/efeg94/bg11/e7g10/bg35/efffff67g125/bg34/bg249/7g38/bg95/eg141/bbg22/bg191/7",
  "7g59/7g58/eg65/eg53/bg43/7g39/bbg22/3g18/eg17/6ffffff7fffefbg161/bfffbg34/eg199/eg34/e",
  "g114/bbg33/6fefffffbff7g18/7ffff6g19/7ffffafafff3fffffeg95/eg10/bbbbg20/bfbg18/bfffbg3",
  "4/eg131/"]

/-- Packed bitset 9 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask9 : Nat := sunMask% [
  "g108/dffdg35/eg32/5g11/dg25/eg23/bg11/eg47/efffffeg15/cg71/dg11/eg11/cffdg11/dg22/bg11",
  "/bg54/bg194/5g11/dg11/dg110/afffffeg136/bg261/7g20/dg53/7g53/bfffffbg101/7g40/bg24/7g1",
  "6/eg17/effffff7fffffbg167/bg32/eg199/eg24/7g11/eg149/eff7g29/7g20/bfffffag140/bfbg24/b",
  "g34/eg24/dg35/7g65/7ff"]

/-- Packed bitset 10 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask10 : Nat := sunMask% [
  "g122/eeg10/7g107/bg17/7fffffbg35/efffff6fffffefffffffffeg83/eg11/effffff7fffffffbg10/e",
  "g76/eeg10/eg138/7g45/7g13/7g24/bg95/eg119/bg22/bg72/bg141/77g45/7g13/7g93/eg23/effbfff",
  "efffffffbg87/ef7g28/eg10/bbg22/3g17/7eg17/6g10/eabg200/eg234/eg114/bbffffffffeffeg32/7",
  "g18/7ffff6g18/e6ffffaaafff3g95/efefffeg10/bbbbg10/efffffffffbfbg21/bbg46/beg118/"]

/-- Packed bitset 11 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask11 : Nat := sunMask% [
  "g147/eg44/eg25/eg11/eg11/bg11/bg47/eg21/eg83/eg11/eg25/eg23/eg66/eg182/7g134/afffffeg3",
  "50/bg47/3g32/bg14/eg11/bg71/effbg101/7g40/bg41/eg24/7ffffbbg437/eg122/eg26/eff7fffff7g",
  "23/6g19/efffffbag130/eg11/bg21/bg37/eg69/bg56/bff"]

/-- Packed bitset 12 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask12 : Nat := sunMask% [
  "g121/eeg39/77ffffeefeff7fef7g53/7fffffffbf7f7fff7f6fffffffff7b7fbfffff3f7fffffffff6fef",
  "6f2ff3g10/ef6f6fe76g13/eg32/bg15/3ffff73fffffafaffefffff7ff3ffffffffeff2ff6ef6ffe2f3ff",
  "f3ffffbeg10/3eag17/33ffffffffbf7bffff7g10/eaaffffffff3ff2g10/777ffeeeffbfa2fffebg113/a",
  "fffffffff7fefffffffffbb3fffff33g21/bffffbbaeff7fffff7g11/bf6fff7feeffff76ffffffffefeff",
  "fffffff6fff7g11/7fffbf7g19/77ffffbfbfff2g17/afff7fffffffeg23/6eg11/7ff7fff76eg19/7g11/",
  "67ff6g13/efeeef7ff7ffeeeefff6g18/bg11/bg18/bg53/bg128/6fff6ffffffff33fffff7b6g33/bfffe",
  "ffbefffffffef7bff6fff6fffffffffbfeg13/afffeg16/bg27/efaffffffffbffaeg16/effaafbfffefff",
  "faeffefffffff7effefffffffb3g16/bffffff7ffff77g11/7ffeffff3efffffffeff7fffef7eg14/bffeg",
  "11/6ffffffffbffffff377g14/33ffffbfffffeeefff3af6ffff26fffffffffeg10/aaag10/bfffffffffe",
  "ebfeg15/bg17/bfffffffffeeffefffbg19/efefffefeabfffffbfffffbg29/baffffffffbf7bffffbfff3",
  "bffffbafbffafbffffffeffffffffaffaff6efffffe7bffffbg123/eeffeg15/7g54/77g21/efeffffffff",
  "fef6fffffffffbffffffb7g10/bg16/efefffbf7g16/3ffffff6fff23g120/eg28/eeg20/7ffffffffeg10",
  "/6g15/efefff6f7fff7g124/aebfeffffffffbbg33/ebabefffafefag11/afffffeeeg10/abfef"]

/-- Packed bitset 13 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask13 : Nat := sunMask% [
  "g168/eg73/7g18/bg40/eg21/eg48/7g11/afaffffffff7ff7ffffffffeg12/afffff7fffffeg12/eg18/b",
  "g29/bg39/eg136/bb3ffffff7g26/bbbfffffffff7g13/7g141/6g20/6g33/7g35/7g30/bg18/bg53/bg12",
  "8/7g12/33ffffffbg34/bg17/7g82/efag35/bfffeffffag23/bg50/7ffffffffeg24/bg23/bfffffff7g2",
  "7/eeffff7eg17/eg179/bg46/effffffbg123/eg344/eg41/7g21/eg130/eg12/bbg33/ebabffffafffbg1",
  "1/eg18/ebfff"]

/-- Packed bitset 14 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask14 : Nat := sunMask% [
  "g122/eg119/7g17/7bg40/efffffe7g14/eg48/7g13/effffffff7g11/eg11/effffff7fffffeg12/eg17/",
  "bbg29/bg27/eeefffffffffeg136/bb3ffffff7g26/bbbfffffffff7g13/7g53/bg29/bg179/bg18/bg53/",
  "bg128/7g12/33ffffffbg34/bg17/7g17/bg36/bg27/efag35/bfffeffffbg11/7g71/effffffff7g15/bg",
  "23/bffffffb7g15/3g11/efffff7eg17/eg10/eabg148/bg11/7fffffbg10/effffffbg15/eg19/bg526/e",
  "fefffeg130/eg12/bbg33/ebabffffafffag11/effffffeeg10/ebfff"]

/-- Packed bitset 15 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask15 : Nat := sunMask% [
  "g174/7g65/bf7g18/bffbfffffff7fffffffff6feg17/efeg19/eg48/7g13/bffeg17/eg12/7g10/bg11/7",
  "g20/3ffffffffbg20/bg22/7f7g15/bg135/bb3ffffff3g26/bbbg23/6g33/7fff7g17/7g19/77ffffbfff",
  "ff2g17/efff7fffffffeg23/7g20/7g33/7ff7g32/7g49/bg186/7ffffffff33ffffffbg34/bg17/7g33/e",
  "g50/bg32/bbfbffffffffag48/7g17/7g16/eg24/bg23/bg23/33g16/3ag197/bfff3bg10/afbg29/7ffff",
  "fbg198/77g23/eg11/7fffffffffbfffffff7g10/bg24/7g16/7g10/63g120/eg29/eg20/7g43/7g142/bg",
  "35/abffffag15/eg18/bbfef"]

/-- Packed bitset 16 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask16 : Nat := sunMask% [
  "g168/eg73/7g17/7bg22/eg17/efffffe7g14/eg32/bg15/7g11/bfaffffffff7g11/effefffffeffebfff",
  "ff3g37/bg11/bg16/aaffffffffbg19/eeffbfaaffffbg135/bbfffffff3g26/bbfeffffffff7g26/eg70/",
  "bg198/bg182/7g12/33ffffffbg34/bfffeg11/ef7fffeg50/bg29/ag32/bffbg20/7g36/7g17/7g16/eff",
  "ffffff7g15/bg23/bfffffff7g15/33g16/7eg149/bg47/bfffffffffbbfbffffbg21/eg13/bg221/eg23/",
  "bffffffbg11/bg16/efffffbg29/abg149/eg59/eg147/bbg33/ebabffffafffag11/efffffefeg15/"]

/-- Packed bitset 17 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask17 : Nat := sunMask% [
  "g108/efeg10/6feg44/eefeffffeg15/efe7g16/e6g16/eg11/3g17/7fffffbg17/eg17/effffff7ffffaf",
  "ffffebffefefff6feeffffeeg33/7g10/eeg10/77g10/efeeffffffffeffffff7ffffaafbffefeffffeeg1",
  "7/bbg26/bfbbffffffffaeg10/efefffeeeeffafaafffeeg111/bbfffffffefffffeffffffffbbf7fffff3",
  "g14/bg11/bbfefffbffff7g23/bbfag10/abfffeefffffeeg16/bbg28/bbfffffffffeg13/eg10/aag119/",
  "bffff7g16/373fffff3g10/7ffffbg23/7g12/7ffffff7fffbfbfff7f7ffffffff7f7fff7g13/77fffff7g",
  "10/7fffff7g35/77ffff77g26/67g10/b73fffffbbg26/abbbfff7bfff27g10/ef7fffff7g12/bfffeffff",
  "effeffeffeffffffffbbfbfffffbg29/afffffffffeg13/effffffffeafafffefeffbefbff66ffff66g19/",
  "bg14/b3g17/7fffffeg10/eff7fffef7g11/bfffbffffffefffffeg10/bbfffffb3g15/33g10/efffff7eg",
  "22/e67fffaabg117/afbff6g41/bg12/afbfffffffffeg13/effeeffffeffffffbfbg116/6f6effeefeg33",
  "/7g37/7g15/eeeg111/aaffffeeg23/bg11/7ffff77g10/eaffff3ag23/6ffffaaffff7effffeaffff77ff",
  "ff6eg29/7fffffbg11/affff7ag22/e6ffffeeffff7e7ffbbbbfffe7efffeeeffffffffbf33fffff7g14/b",
  "b7g10/aaffffbbfff3eg12/7ffffe67ffbaafffffffffababffffffffeeg10/bbbbg20/bbbfffffffffaaa",
  "bfffbafffaeg10/efefffeeeg10/eebff"]

/-- Packed bitset 18 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask18 : Nat := sunMask% [
  "g123/eg44/eefeg70/3g17/7fffffbg35/eg11/efffffffffeg48/7g34/eg11/effffff7fffffafbg10/eg",
  "47/bbg27/eeeffffaafffeg145/7g38/7g67/bg29/bg156/bg22/7g17/7g41/7g12/bg141/73fffffbbg28",
  "/bbffffffff7g13/7g33/effeg47/ag32/effbfffeffffbffbffffffff7g20/bg59/7g15/bg23/bbfffffb",
  "g16/3g11/efffff7eg29/abg177/efbg255/eg113/bbg29/bg16/77g11/affff7g24/effffbaffff7g95/e",
  "g136/eg12/bg22/bbbfffffffffaaabffffefffag11/effffffeeg10/effff"]

/-- Packed bitset 19 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask19 : Nat := sunMask% [
  "g108/efeg81/eg37/eg11/bg17/7fffffbg17/eg17/eg11/efffffffffeg83/eg11/effffff7g18/eg83/e",
  "eg188/7g108/eg25/ag142/7g17/7ffffbg23/7g12/7ffffff7fffbfbfff7f7g134/bg47/37g12/7g18/bg",
  "158/bbg23/eg17/ef7g28/eg10/bbg22/bg17/7eg22/e67ffffbbg117/eg71/eg29/bfbg125/eg33/7g53/",
  "efeg219/eeg11/eg29/7fffffbg17/eg23/6fffffeg35/bg21/bbg46/bg11/efeg22/bg22/bbbg33/effff",
  "ffeg16/"]

/-- Packed bitset 20 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask20 : Nat := sunMask% [
  "g121/6feg52/eg65/3g17/7fffffbg17/eg17/eg11/efffffffffeg14/eg33/7g22/7g11/effeffffffffe",
  "ffffff7fffffag11/eeg17/bbg28/bbffffffffbg23/bfaafffeg113/bg13/effffffffbbfffffff3g26/b",
  "bfffffbffff7g23/bffag40/bg29/bg156/bg95/bg128/77g12/3fffffbbg29/bffffbfffeg11/ef7g36/e",
  "ffffffffbbfffffffbg29/bg23/eg11/afffefffffeg10/76g19/bg15/7g17/7g16/effffffff7g15/bg23",
  "/bffffffb7g15/33g16/7eg22/eeffffbbbg119/bg57/bg25/effeeg11/bg125/efeg33/7g365/eg11/7g3",
  "7/7g15/bg11/bfffffbg25/7g27/eg11/bbg21/bbbfffffffffbbbbffffafffag11/efefffeeeg15/"]

/-- Packed bitset 21 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask21 : Nat := sunMask% [
  "g108/efeg65/eg15/eff7g17/7g16/eg11/bg17/7fffffbg17/eg17/eg11/efffffffffefffff6ffeg39/7",
  "g22/77g22/eg25/eg57/eg23/efeeg140/bbg41/bffff7g23/bbg83/eg150/7g18/7g16/7ffffbg23/7g12",
  "/7ffffff7fffbfbfffff7g136/3g40/7g18/7g18/bg116/7g42/7g17/7fffffeg13/7fffff7g22/eg16/bb",
  "g22/33g16/7eg23/e7fffbbbg117/effff6g66/eg13/effefffffeffffffbfbg125/eg33/7g37/7g15/efe",
  "g219/eefffff7fffffeg35/bg16/7g24/efffffeg58/bg23/eg58/bg23/bbbg17/efffeeg12/efffefeg15",
  "/"]

/-- Packed bitset 22 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask22 : Nat := sunMask% [
  "eeecffcba8ffcaafffdbb9fffbbg11/beffdbbffffbb9ffcaafffffffffceeag11/effcfefffcaa8ffdbf9",
  "ffeafaffc664fcg12/5777f57f75f5fffffff666f6f6fff44f65f4466ff4g12/566ff4fffffc466ff44665",
  "f4cfecfc67fff6566ffc722ff69aafff133fff33bff5fffffff62ff6522ff41f2ff47f6ff4ffffff9a6ffc",
  "162ff4fffffc566ff5122ff49baffebafffe467efc4f7ef4cefeff577ff577fff5g12/667ff4c77ff4467f",
  "f4g12/577ff4fffefd667fff467ff4cffffc67fff7fe65fc5f75f5eeecff5f75f57f77f5ffffffff66f64e",
  "6ff44f75f4fe7ff4fffffffe67f65efff4fffefcffffff4ee4f5cfecfc6ef6f6g108/46fffc42fff4affff",
  "f13fff533fff7fffffff7fff7f2fffc0bfff6f2fff4ffffff8ffff65ffff4fffffc46fff413ffff8bffff2",
  "2fff67674g14/1331ff3331f5fffffff26ff6522ff4f331f51a2ff4g12/566ffffffefc57fff51221f4bba",
  "8fc76f6fff66efef62ef6febffff73ff7f73ff7fffffff62ef6f62ff6f7fff6ff6ff6fffffff6eef6f63ff",
  "6fffefff66ff6f62ef6ffaefef6fef677f7ff7f73f7bbfbff3373f737f3g14/737ff73377f7337ff7fffff",
  "fb37ff7377ff7ffffff777fff77f7ffbbfbff33f3f74f64fc6e36f6faa8ff137ff53b31f5fffffff226f66",
  "66ff40f23f4422ff4ffffff8262ff173ff5fffefc576ff502f8f48be8ff22f3f7ffffff7b31f5fbbbfffff",
  "fff3f31f5fffffff337f7ffffff3331f5ff3ff5ffffffb373f5373ff5fffffd777ff7f331f5bbb9fd33f3f",
  "766e7fef2a3f6aebbff33bbf733b3f7fffffff2f7feeaaffe23f3f666eff6ffffffa2e3f6f6eff6fffffe6",
  "6eff622e3f6abbbff32f3f6ff66fefa22f6fefeffff77f7g13/af6f6fa2ffefbaff6fa3ff6fffffffae2f6",
  "fe2ff6fffefeffeff6fa22f6fffffffaf2f6f76ffef22ff7fffffffbbbfffbbg10/3fff6f22ffff323f6fa",
  "6ff6fffffff266f6fffffffffefef66ff6f222f6fbaafef2f2f6g108/e6fcfde6f0f5aaf8ffb3fff7g15/7",
  "f7e2fff7f3f1fda2fff5ffffffaafaffb6fff5fffffde6fff5a3f0fdabfbffb3f3f74f6efc4f66fcefeeff",
  "5f77f5ff77f5ffffffffeefe4f6ff44f6ff44ffff4ffffffcf66f47f6ff6ffffff4f6ff4ffffffffeefdef",
  "fffeff64feffffffceecff5777f77775f7fffffffeeefe467ff64765f6466ff6ffffffce66f6566ff6fffe",
  "fe476ff64664f7cfecff66f6f6g108/6666fef222feafaaff7f33f73333f7fffffff2f6f66a2ff72323f62",
  "22ff6ffffffa262ff767ffffffefeffffffa622f6fbaafe23f2f6f66ffef62ff4feeffff73ff5f73g10/73",
  "ff7ff2ff6f72ff6f66ff4fffffff66ff4f62ff4ffffffff6ff4f76ff4ffeffcf7ffffdffdfddbb9fdfaa9f",
  "f9bb9fdfbb9fffffffffaaefedbaffc9be9fcffaffcg21/efcdeeffc9bb9fdfba8fcffffffeeedfc4221ff",
  "8aa9ff1331f53331f5fffffff237f6caaffd032ff4ff2ff4ffffff8267f4g11/e666ff60633f68ff9fc22f",
  "3f6"]

/-- Packed bitset 23 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask23 : Nat := sunMask% [
  "g108/cfe5g14/5fffff7ff7f7fffffffffeg32/5feff7ffffff4ffff7cfe7f7g11/7ffefffffafffffefff",
  "ffbfffffbff5ffffffffbfffffbff5fffff5g14/efffffaff7ffffffffeg21/efffffcffeffffffffdg10/",
  "7g18/dffff5g30/efffffdffff5cffffdfffff7ffedfdfffffdffecg13/dffffffffeeffffeffdfffffdg1",
  "4/effffffffdg14/effdfffffffffeg110/7g17/5g10/7g11/7ffffffdg22/7fffff5ffffffdffff7fffff",
  "fdg14/dg16/bbffffbg11/efffffeffffff9g22/eg17/bbg11/eg121/7g35/7g29/7g29/7ffedfdfffffff",
  "fedffdffffffffdfdffffffffefffffeffddg28/dffffffdffffdefffffcffdg17/9fdg12/3ff9f5g42/3f",
  "fff7ffffff7g20/bfffff7fffffff7efffff3fffff3ff7g11/7ffffffff3ffff7g15/7f7g12/efffffbfff",
  "f7g11/7ffe7fffffef7fffefffff7g22/affffffff7g14/eff7ffag14/7ffaef7fffffffffeg28/bg14/7f",
  "ffffffff3f7g14/e7g23/3f7g120/effdffeff8ffffffffbg32/bg17/eg14/efffffeffeffaffffffffbff",
  "4fefff4feeg17/7f5ffffffffeeff6feff5fffff5g14/e6f7ffeff7ffffffcfeff5fffffffffefdfffffff",
  "ff5g10/edff5ffffffffdg10/eefffffff75ff5f7g14/e6f75feff7g12/dff7f7fffffffffeg118/aaffef",
  "ffffffbbg17/ef7efaff7g44/abf7fffefffffef7g11/dffffffffbfffffbg17/bg23/efffffag17/effdf",
  "ffffdg11/dffbbfdffeg11/bbg16/effdbffbfdg32/effdbfbbg17/dfdfffffffffdfffff1fffff9f5ffff",
  "fffff7ffffffff3ffff7g17/7g12/7ffff79ffff7fffdfffff3f7"]

/-- Packed bitset 24 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask24 : Nat := sunMask% [
  "g324/eg17/dg65/eg11/cg14/dg101/eg110/7g17/5g77/dg32/bg83/eg350/bg47/3g11/7g20/bfffff7g",
  "20/bg86/7g17/7g137/3g41/3g125/dg47/bg32/eg11/eg137/7g74/7g11/eg131/bg17/effeg224/bg59/",
  "dg17/1g77/dfffff3ff"]

/-- Packed bitset 25 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask25 : Nat := sunMask% [
  "g263/5fffffdg23/7g36/effeffffffffdg71/dffff5cffffdfffff7g15/cg89/eg110/7g17/5g22/7g29/",
  "7g17/7ffffffdg116/eg157/7g29/7g29/7g117/dfdg12/3g47/3ffff7ffffff7g20/bg20/3fffff3g59/e",
  "fffffbg20/7fffffef7fffffffff7g49/7g17/7fffeg11/eg43/7fffffffffbg17/7g23/3f7g120/efffff",
  "effcg59/eg14/effffffffeffeg11/4fffff6ffeg17/7g19/dfffffdg35/7fffffffffefdg231/affeffff",
  "ffffbg17/ef7effff7g47/7fffffffffeg97/dfffffdg15/bg41/bg38/bffbg35/1g17/7g31/7g18/bffff",
  "ffffdfffff3f7"]

/-- Packed bitset 26 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask26 : Nat := sunMask% [
  "g108/cfe5g14/dffffffff7g11/eg32/7g11/cg25/eg11/eg11/bg11/bfffffbg23/eg17/eg21/eg17/dg7",
  "1/dfffffcg25/eeg22/efffffeg60/eg110/7g17/5g77/dg32/bg22/eg60/eg221/dg11/dg68/dg11/dffd",
  "g32/bg47/3g32/bg113/7g17/7g22/bg89/bg24/3g16/eg24/7g125/dg92/eg133/edff5g49/efffdg17/d",
  "ff7g11/eg130/bbg17/effefag47/effffffefffffeg124/eg11/bg21/bffbg34/eg24/dg11/dfffffdg26",
  "/bg50/dfffffbff"]

/-- Packed bitset 27 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask27 : Nat := sunMask% [
  "g263/5fffffdg23/7g48/dg71/dffff7cffffdfffff7g15/eg23/efffffffdfffffdg23/dg27/eg110/7g1",
  "7/5g29/dg22/7g17/7ffffffdg32/bg71/bg11/eg187/7g29/7fffdg11/dffdg29/dg131/3ffff7ffffff7",
  "g20/bg113/7g17/7g49/7g17/7g69/3g17/7g23/3f7g228/4g38/efffffffdfffffdg30/effff7ffffffff",
  "fefdg243/bg17/effeffff7g47/7fffffffffef7g101/dg54/bffbg38/bffbg17/dg17/1g26/3g22/7g18/",
  "9g17/"]

/-- Packed bitset 28 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask28 : Nat := sunMask% [
  "g330/effeffffffffdg71/dfffffcffffdg12/5ffffdeffcfffffdg17/ef74ffff55ffffdg39/effcfffff",
  "fffef7g108/5fffff7g11/5g22/7ffffffdg22/7g17/7dfffffdg32/dg29/9g41/bfffffdfffffeg11/eg5",
  "9/eg29/efffffeff7fffff7ffff7ffffff3g23/7ffff7g23/7fffff7g18/bg10/7fff5fffffefffff9g23/",
  "effefffff9ff3g38/affag23/9f5fffbg53/7f77ffff7ffffff7ffffffff7fffffdfdfff3g113/7fffffff",
  "7fffffffff7g17/7g31/7g17/7g15/7g43/7fffffffff3g17/6g19/7fff2f7fffffffffag218/4fffff4ff",
  "efdg27/eff5ffff5fffffdg30/effff7fffffffffefdg225/7fffffaffaffffffff3g17/6f7effff7g47/7",
  "ffffffaff6f7g101/dg15/bfffffbg32/bffbg38/bffbg32/7ff1g17/7f7ffffff5g20/7f7g18/dfffffdf",
  "fdffffffff"]

/-- Packed bitset 29 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask29 : Nat := sunMask% [
  "g330/effeffffffffdg77/cffffdg21/cfffffdg83/eg110/7g17/5g22/7ffffffdg22/7g17/7ffffffdg6",
  "2/9g53/eg11/eg59/eg35/eg13/7g35/7g29/7g29/7g48/bffbg65/df5g60/7ffff7ffffff7g14/dfdfffb",
  "g113/7fffffff7g59/7g17/7g59/7fffffffffbg17/7g35/bg218/6fffff4ffefdg41/dg35/7fffffffffe",
  "fdg231/affeg26/effeffff7g57/eg103/dg15/bg38/bffbg77/dg17/7g31/7g27/dffffffff"]

/-- Packed bitset 30 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask30 : Nat := sunMask% [
  "g330/effeffffffffdg77/cffffdg21/cfffffdg200/7g11/5g29/dg22/7g17/7ffffffdg32/dg29/9g47/",
  "dg17/eg59/eg56/7g88/7g48/bffbg38/ag26/dfdg72/7g14/dfdg117/7g35/7g31/7g17/7g87/6g23/6f7",
  "fffffffffbg224/4ffefdg41/dg35/7g11/dg225/7ffffffffag26/effeffff7g54/bg106/dg15/bg38/bf",
  "fbg38/bg88/7g36/"]

/-- Packed bitset 31 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask31 : Nat := sunMask% [
  "g330/effeffffffffdg71/dfffffcffffdg17/dfffcfffffdg17/ef7fffff5g59/7g126/5g22/7ffffffdg",
  "22/7g17/7ffffffdg104/bg229/7fffdg11/dg32/9ffbg38/ag26/9f5g57/7f7g12/7g16/dfff3g113/7ff",
  "fffff7fffffffff7g49/7g17/7g59/7fffffffff3g17/7g23/3f7fffffffffbg224/4ffeg32/5ffff5ffff",
  "fdg35/7fffffffffefdg225/7fffffaffaffffffff3g17/6f7effff7g47/7fffffffff7f7g101/dg15/bg3",
  "8/bffbg38/bffbg35/1g17/7ffffffff7g20/7f7g18/dfffffdg11/"]

/-- Packed bitset 32 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask32 : Nat := sunMask% [
  "g330/effeffffffffdg71/dfffffcffffdg12/5ffffdeg29/5ffff5g48/dg10/7g114/7g11/5g29/dg22/7",
  "g17/7dfffffdg32/dg29/dg41/bg193/7g35/7fff7fffffeg29/eg50/bffag23/dfdg72/7g16/dg117/7g6",
  "7/7g17/7g15/7g71/6g23/ef7fffffffffbg224/4ffefdg30/5ffff7fffffdg30/effff7fffffffffefdg2",
  "25/7ffffffffag26/efffffff7g54/aff7f7g101/dg15/bg80/bffbg62/dg22/7g18/dfffffdg11/"]

/-- Packed bitset 33 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask33 : Nat := sunMask% [
  "feeeffffecffffeffffbb9fffbbg11/befffffffffbg17/eeg17/effffeecfffffffffefaffc664g14/dff",
  "ffffffdg10/eeg32/766ff6ffffff4f6ff74665f6ffffffe7fff6f76fff776ff6dfefffb33fff33bff5fff",
  "fffffbfff5f2fff9faff4g14/6fff372ff7ffffffdf6ff55fffff9baffebbfffe467eff4f7effffffff577",
  "ffff7fff5g18/c77ffcg18/57fff6g12/577ff7cffffce7fff7ff6fff5ffdfdffeeffffffff7f77f5fffff",
  "ffffefe4f6ff4cffff6g14/7ff7fffff5g18/efeefefff6f6g108/57ffffdffffcffffff1ffff533fff7g1",
  "7/e9g22/65ffff4ffffff7ffff657ffff9bffffb3fff7g20/b9ffffbbg10/effeffeffeg25/eeg16/eedfe",
  "ffeafefefeg111/7f7ffff7ff7fffffff7f3f7fff3g21/bg23/77ff7ffffffff7ffff7f7fffbfbfff7f7ff",
  "4f74ff6f7ef6fffcff1f7ff5fff1f5fffffffffefeff7fff8g25/7ff5ffffff5f7ff54ffcff8ffeffaff3f",
  "fffffff7ffdf5g12/3f31f5ffffffffbfffffffffb33ff5g13/7f3f57f7ff7ffffffff7ffff775f5fffffd",
  "bffbg113/7fffffff6fffffffff7f7g23/efbfff6g13/afff6fefffeg11/7fef7f6fffffffbfbf6fffffff",
  "f6ff7fffffffbbbfffbbg22/33ff7g13/367g21/667f6fbaffeg115/efcffeffdffffffffbbg22/eg24/af",
  "affbeg16/effcffabfbffbbfbff4f6eff5f6effffeeff7f7fffff77f5ffffffffeefe4f7ff5cf6ff4g14/6",
  "7f47f6ff6ffffffcf6ff4ffffffffeefdffffffff66g10/eeff7777f77777f7ffffffffeefe6f7ff6e7fff",
  "6g13/e66f6776ff6ffffff7f7ff76667f7efeeffeefefeg218/6fffff6ff5ffffffff3fffff3g11/bfffff",
  "2ff7ff2ff7g14/6ff5ff6g17/6ff5ffefffffffffdfffffdffffdg14/bbg10/befeffffff9beffeg30/dfe",
  "ffcdffffffbaffeffffffeeedffcfefffdffdffbbbdffbff9g13/effffff8bag16/eeffeg12/efefffeeff",
  "feffffffaffbfe"]

/-- Packed bitset 34 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask34 : Nat := sunMask% [
  "g108/efeeg35/eg32/7g11/eg25/eg11/efffffbfffffbg11/bfffffefffffbg17/eg17/eg21/effeg92/e",
  "g25/eeg23/effffeg60/eg128/7g53/7g56/bg22/eg60/eg131/3fffff3g65/7g11/7g20/7ffffffff7g10",
  "4/3ffbg44/7g32/bg131/7g71/7g34/bbffffbg23/bg17/eg24/7ffffbg120/eg86/efffffeffffffffbff",
  "efeeg23/7g10/eeff6g25/eg15/efeg12/eg23/eff7g49/eg21/efe7g11/eg238/bg29/bg17/eg23/eg41/",
  "bbg10/bfffffffffbg37/eg21/efeg17/bfffbffbg20/bfbg17/eg15/efefffeg14/bff"]

/-- Packed bitset 35 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask35 : Nat := sunMask% [
  "g108/cff5g14/dffffffffdg11/eg32/7ffff7ffffff4ffff74ffff7g11/7g53/5g23/7g30/dfffffcffef",
  "fffffffdg29/cffffdg36/dffff7cffffdfffff7g11/dfffeg23/efffffffdg29/dg27/eg110/5g17/5fff",
  "ff7g23/dg22/7g17/7ffffffdg10/7g21/bg83/eg121/7g65/7g33/5ff7ffffffffdff1ffffffff9g20/8g",
  "28/5g11/74fffffag20/df5g12/7ffbg44/7ffff7g23/dfffbg113/7fffffff7fffffffff7g31/7g17/7g1",
  "7/7fffff7fffffffffbg55/7g15/7g23/7f7g228/4fffff5ffeg29/eff5ffff5fffff5g23/7ffffffcffff",
  "7fffffffffefdg449/dg15/bg11/effffffffbg59/effdg17/dfffff9g20/8g35/efffffeg17/"]

/-- Packed bitset 36 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask36 : Nat := sunMask% [
  "g108/eeeg69/766ffeffffffeg22/eg14/efffff7g29/effeg14/6fffff6g11/eg14/efffffeefffff6f7e",
  "g10/7g27/e7fffeg18/77fffeg12/7f7fffeffffeg20/eeg82/eefefffefeg119/effffff7ffffff3g46/7",
  "ffffeg11/efffffffbg83/eg18/effeffeefeg122/7g12/7g27/bg23/77g11/7ffffff7fffbfffffff7fff",
  "fffff7g83/7g41/3f3g22/33g16/7f7ff7f7g18/7g133/efffffffff7g27/bfffeg17/efefffeg15/7feg1",
  "1/effffffff6g16/bg23/37g16/767g22/67fffbg226/efefff7f6effffeeffff7fffff7g15/7f7fffef6f",
  "feg14/67fe7f6ffeffffffef6ffeffffffffeeg23/eff7f77ff777g15/7fffffe7g18/66fe777g15/6f67f",
  "ffffffffefefeg218/eg17/3g29/ag17/6fffff6g17/6fffffeg35/bg21/bbg36/effeffffffffaffeffff",
  "ffeeefffefeg15/bg23/abg18/effeg12/efefffeffffeg12/"]

/-- Packed bitset 37 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask37 : Nat := sunMask% [
  "feeg11/eg10/bg23/bg18/eg34/effffe677g68/766fffffffff6fffffef6ff7g11/7g108/777fff6f7eg1",
  "0/7g27/e7g40/7f7fffeg10/7ffeg11/eeg28/eff7fffff7g44/eefffff6f7g108/7g17/7ffff77g59/7ff",
  "fff7ffffffbg54/eg28/eg24/effffefeg118/7g12/7f7g25/bg23/77g11/7g10/bfffffff7ff6fffff7ff",
  "eg38/eg41/6ffeffeffeg227/7g17/7g51/eg19/7g39/bg23/b7ff7g13/767g22/77f7g228/efefff7f6ef",
  "fffeeg10/7g15/7f7ff7ff6ff7g18/7f6fffffffffeg13/eeg334/6g17/7fffff3g17/3g23/6fffff6g17/",
  "6fffffeg57/bbeg35/eg11/afffffffffeeefffefeg39/ebg34/efefffeg17/"]

/-- Packed bitset 38 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask38 : Nat := sunMask% [
  "effdffffffffefffffdffdg20/dffffffffdg32/efffffdg11/efffffcff5g14/7ff7f5fffdg11/6f6ffff",
  "f4fff5f4g23/effffff4ffff65ffff7fffefceffffeg108/dfffffcffefccffeffdg23/effffecffffcg27",
  "/effffffffdfffffcffffceg11/5ffffdeffcfffff5f57g14/6f64ffff44ff5f6g23/dfffeg14/dffffcff",
  "fff6g108/4fffff4ffffcefffff5ffff57g16/7fffffecffffeg17/7g11/cfffff65fffffcg32/5g19/6ff",
  "fff6g33/efefffffffff7f7fffffffff7g133/7g29/7g53/74ffdff7ffefeg11/5fffdg11/efe6fffff6ff",
  "ff4g23/dfffffcfffff71ffff7affeffag224/7g17/7f7g29/7g17/7g17/7fffff7fffffffff7g43/7ffff",
  "fffff7f6g15/6g11/eg11/7f7fffffeg222/cfffff4ffeffeffeg23/efe5ffff5fffff4g23/effffff4fff",
  "f6fffffffffefdg222/eff7fffffefeeffefffff7f7bg14/6f6g48/bff7f7fffefeeff7f6g47/6fffff6g1",
  "7/6g17/6fffff7fffffeffffffdfffffdffdfdfffdg11/dg11/effdffffcdffdg29/efcfffffe9g10/cfff",
  "fffeffdff4ffdffffffff3ff5f73ffdg11/7f6ffffff4ffff6g15/7f6g12/6ffff71fffff8ffffeffffff"]

/-- Packed bitset 39 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask39 : Nat := sunMask% [
  "g330/cffeffffffffdg71/dfffffcffffdeg11/5ffffdeffeg23/eff4ffff54g28/dg18/dg10/7g108/5ff",
  "fffdg11/5ffff5g17/7ffffffdg22/7g17/75fffffdg32/dg217/7g83/7dffdff7ffeg29/effffffff7g28",
  "/dg11/71g236/7g19/7g47/7g17/7g69/7g17/6g23/7f7g228/cfffff5ffeg29/eff5ffff5fffffdg30/cf",
  "fff7fffffffffefdg377/7g23/7g23/7g51/eg50/bg17/effdg14/3ff5f7g15/7f7ffffff4g20/7f7g18/1",
  "fffff8g11/"]

/-- Packed bitset 40 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask40 : Nat := sunMask% [
  "g330/effeg86/eg17/7ffffdeg10/7g17/77ffff5g59/7g108/7fffff7g11/7g22/7g29/7g17/7g39/dg21",
  "7/7g83/7fffdff7ffeg32/7fffff7ffffdg35/7bg11/bg224/7g19/7g47/7g17/7g15/7g53/7g272/effff",
  "f6ffeg32/7ffff7fffffdg30/6ffff7fffffffffeg227/7ffffffffeffefffff7f7g15/6f7g60/eff7f7g7",
  "1/7g23/7g51/eg50/bg17/eg22/7g17/7g29/7g24/eg11/"]

/-- Packed bitset 41 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask41 : Nat := sunMask% [
  "g21/dg86/eff7g35/7f6fffff6g36/6ffff77ffff7g11/eg114/effffcg36/effffcg42/efffffeg11/7ff",
  "ffdg27/7fe6ffff47g58/6g108/6fffffeffffeffffff7ffff7g17/7fffffeeg22/7g17/67g38/dg19/eff",
  "fffeg191/7g84/7fffff7ffefeg11/dg18/7fffff7g40/77ffffffffeg227/7g17/7f7g47/7g17/7fffff7",
  "fffffffff7g326/efffff7ffffffffeg25/e7ffff5fffffcg30/effff6fffffffffeg385/eg17/6g23/7g2",
  "1/dfdfffdg73/ebg17/effdff6ffdffffffff7ff5f7g17/6ffffff6ffffeg36/7g17/"]

/-- Packed bitset 42 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask42 : Nat := sunMask% [
  "g336/effeg37/eg42/eg17/7ffffdeg28/67ffff5g59/6g108/6g11/efffff7g22/7ffffffeffffeg17/7g",
  "17/67g38/5g19/6fffff7g47/7fffffffff7g133/7g83/77fffff7g35/7fffff7g40/77ffff7g231/7g19/",
  "7g47/7g17/7fffff7fffffffff7g326/efffff7fffffeffeg25/e7ffff5fffffeg30/effff6g413/7g17/6",
  "fffff7g102/bg17/eg22/7g17/6ffffffeffffeg54/"]

/-- Packed bitset 43 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask43 : Nat := sunMask% [
  "82f12046e4f44e646c42e0000224f102f240ffffffa27018a2211802ff0017311102a040232f001fa0f8c6",
  "645532e00c1331f1ffffffc76554ffffffef7465476c44cfecfd47f44fffffffe7f66effedcccfedecdffd",
  "dd67e6766766666f66f6ffffff67effcg24/4e64646220000224ff02f0c0fffffff3711fa329400e6040ff",
  "ffff82a4210220040ff8f0f6e44522e00ff764540a22808f2505ffffff4e6464caa88c06a4f503f044ffff",
  "ff8ae8cce22f24cae88f1335f50fa0040221041f31f5ef644da2e00e8321040a22048221140fa0154e6574",
  "4f20f04674f50af150ffffff83601affffff02601013b1f1ffffff0261900fa2f0c774552ae01c032230aa",
  "af98g108/82210002a0c2ceecec4f64469335f102f848ffffff82e408e22101f2600113359122e2bf1f353",
  "10f20f0ce64453ae00c8ff8882a2220ffffff22a2f2fe667666333ff666f72ff372ffffffeefffea223362",
  "262323333332ff2322a32322f7ff2e6f67723e23e232232ffffff8fa90f82a8f44e6c64422800826cf502f",
  "8c0ffffffc66c4caaa9888ae8889bb99922ba220228c4g12/62e80c13bd19aa2af286231002a0004f64654",
  "224010224f102f04fffffff82600fa2f100426008ffffff02a2004220f20fa0ffc66c5f22e00c032210fff",
  "ffff33f5df2aff6fe7f64faafddf32ff5f2ff45fffffff36f4cf22f6ff36f44f33f55faafccf2af4fff2ff",
  "6feefeff2ff4cf32f4ffa2f44c66101ffffff6e6677466445422fff4ff043fffffff66009e22113ffffff5",
  "ff1114fa1014260015f2ff1c6645562f42d4320014a2201faf9a88ff8a8cefcecfbfdbf8bfcf98af8e8fff",
  "ffffaf8acfefdeffff8a9fbf9f98efcb89af8af9ff8f8cefcedfbf9bd8bf8a8cafaa8aaf5012ff0416ef46",
  "56ff00367f4f522f041ffffffa2ff19e6f54533f11f33f111f2f001f2f0032ff1f1eef445b3f71dffffff2",
  "aff01a2211fafa9bc7eff74622934aafdfd32f154ffffffa26ffca231142ae11437311523a1b42f21552f2",
  "1f6e665d522effc232314ffffff8aadf846e4444e6466422040ffffff02f041ffffff8af888a223a20f640",
  "0ffffff02a4810220000f20f0c6644522efad0320000f22029b31f1fffffffe74f44aa0f00b2ff11bfff3f",
  "fffff8a62f8aa21f80a62f01b31f18ea0f04e64fc9f31f1ce64f72af1fc0b20f20a22f083710412f0004f7",
  "474f230008234f1g12/827009a23f000f700393311302b0820230000f70f8c6f54522fffc43b8400e320f8",
  "f25f1d7b511de7464c7240f8624f1c6f4f0ffffff8f6488a62500ff640097b51186ac20862600ffffffc67",
  "445a6ec0cc764448e2600a2af2f66e54f6e6f7feaf88f222cff3bf15fffffffa2f00faa250f32600f33311",
  "f22b01fffffff3f20ffe6644fffffff73313f2a22fff37f31f3bf11fffffff3bf11f33ff1f3fff1fffffff",
  "77f5df33f19f37f11f33f11f3bf11f3bf11ff3ff1f77f55fffffdf33f15fb3f91822d01cfe445ce6465fff",
  "fff93b5f18afcc9ffffff82e409aa2501c6fc4593351193b5518224138f24f9d77555ffffff8b25018b260",
  "fc6f56442f002fef464ffffff52f4f146f444g13/3f11ff7f4f45bf11942f008c2f0104ff0f1c6f44563f2",
  "6e47f013faf200ffffffaeababeeffeeffffffaaaffffeffeeffffffabefaaaaabfbaafbaabbbbbfffabaa",
  "aaaffaefabfaeeefefaeebaefbabaaaaabaa"]

/-- Packed bitset 44 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask44 : Nat := sunMask% [
  "82f10046e4f44e64644220000224f102f040ffffff827018a2211002ff0013311102a000032f001f20f0c6",
  "645532e00c1331f1ffffffc76554ffffff4f7465476444cfecfd47f44fffffffe7f66effedcccfedccdffd",
  "dd67e6766766666f66f6ffffff67effcg24/4e64644220000224ff02f040fffffff3711fa32100026000ff",
  "ffff02a0010220000ff0f0f6644522e00ff764540a22008f2105ffffff4e6464caa88c0224f503f044ffff",
  "ff8ae88ca22f048ae88f1331f50fa0040221041f31f5cf644522e00c0321040a22048221100fa0114e6574",
  "4f20f04674f502f150ffffff836018ffffff0260101331f1ffffff0221100f20f0c7745522e01c0320108a",
  "af98g108/82210002a000ceecec4f64441335f102f040ffffff826008a22101f2600113311122a23f1f311",
  "10f20f0c6644532e00c8ff8880a2200ffffff22a2f2fe667662333ff666f72ff372ffffffeefffea223322",
  "262323333332ff2322232322f3ff2e6f67723e23e232232ffffff8f290f02a8f04e6c64422800022cf102f",
  "840ffffffc66c4caaa9888ae8889bb99922ba22022800g12/22e80c1339112a2af282211002a0004f64654",
  "220010224f102f04fffffff82600fa2f100026000ffffff02a0000220f00f20ffc6645f22e00c032010fff",
  "ffff33f55f2aff6fe7f64faafddf32ff5f2ff45fffffff36f4cf22f6ff36f44f33f55faafccf22f4fff2ff",
  "6feefeff2ff4cf32f4ffa2f44c22101ffffff6e6677466445422fff4ff041fffffff26009e22111ffffff5",
  "ff1114fa1014220015f2ff1c6645562f00d4320014a2201faf9a88ff8a8cefcecfbf9bf8bfcf98af8e8fff",
  "ffffaf8a8fefdeffff8a9fbf9f98af8b89af8af9ff8f8cefcedfbf9bd8bf8a88afaa8a2f1012ff0016ef46",
  "56ff00167f4f522f041ffffffa2ff19e6f54533f11f33f111f2f001f2f0012ff1f1e6f44533f11dffffff2",
  "aff01a2211fafa99c6ef574622114aafdfd32f154ffffffa26ffca2311422611433311523a1142f21152f2",
  "1f4e6655522effc232114ffffff8aa9f846e4444e6464422000ffffff02f041ffffff8af888a223220f600",
  "0ffffff02a0010220000f20f0c6644522ef0d0320000f22009b31f1fffffffe74f44a20f00b2ff11bfff1f",
  "fffff8a60f8aa21f00a60f01b31f10aa0f04e64f41f31f1ce64f52af1fc0b20f00a22f083310002f0004f7",
  "474f230000234f1g12/827009a23f000f700113311102b0000230000f30f0c6f54522fffc0330000a320f8",
  "f25f197b511de7464c7240f8624f186f4f0ffffff8f6408a62500ff640097351186a400862400ffffffc67",
  "445a6e40cc764448e2600a22f0f66e54f6e6f7feaf88f2224ff33f15fffffffa2f00fa2210f32600f33311",
  "f22b01fffffff3f20ffe6644fffffff33311f2a22fff33f11f3bf11ff7ffff33f11f33ff1f3fff1fffffff",
  "77f5df33f11f37f11f33f11f3bf11f33f11ff3ff1f77f55fffffdf33f11fb3f11822501cfe445ce6465fff",
  "fff9335f18afcc9ffffff826409a22501c6f44593351193b5118224118f24f1d77555ffffff8325018b260",
  "fc6f54442f000fef464ffffff52f4f146f444g13/3f11ff7f4f453f11142f00042f0104ff0f1c6f44563f2",
  "2e43f011faf200ffffffaaababeeffeeffffffaaaffffeffeeffffffabebaaaaabfbaafbaabbbbbfffabaa",
  "aaabfaafabfaeeefefaaebaefbabaaaaabaa"]

/-- Packed bitset 45 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask45 : Nat := sunMask% [
  "bffbg38/bffbffbg11/bfbbffbg11/bg17/bfbbg20/eff7g38/eg11/7ff77g52/7ffffffffbf7g17/73ffa",
  "fffff2f6fffffffffefe7ffffffff2g11/7fe7ffff6fffffebffafafeg10/76g16/b7g14/7ff7febefff33",
  "f7ffafe3ffffffffbffffffff77fffef6fa3afffffffffaffbff6fef7f7ff77g16/3ffffffffbf737g13/7",
  "fb3g21/77f7f7fe7ff27a3ffffag111/abffff6fffffeg11/bbfffffbg10/bff7fffbfffffbffff3bf7g23",
  "/7ff7ff7ffeg17/67efffffff7g17/7g14/3afff23efff33ffff6g11/3fffffffff7fffffff2g11/bffbff",
  "ffffff7g11/b3fffff3fbg14/bbbfffbbg10/33fb7g19/7fff7fbbbffffbbbffbfbbff77ff7f7fff7fffff",
  "fff37ffff3f7ffffffffbf73ffbbfffff37fffffffffbbg10/bffffff7ff7f7ff77f3337g116/effbeffff",
  "fff6fff7ffffffff33ffffff3eg10/3fffbff7g15/bbffffffff7f7ffff777ff6ff76g11/efffffeffffff",
  "fefffefffffffbbfffffbfbg18/efffffeffbfbffeg11/bg17/bbfbfffbfbffabffefffffef7fffeffffff",
  "ff7fffffbfbeg13/e7ffff3ffffff3fbfff7f7efffffff6ff7fffff7fffff7g15/babffffeg16/bfffffff",
  "37fffffffff7ffff33f7ffbfffff77f7ff3a3g146/bfbbg20/bb3g21/afafff3b7fff3b7bffafabfffffff",
  "fbg11/6fffff6f6bfffbbbfffbfbeff7ff7ffff77ffffffffbg19/37ff7ff6fffffeg22/7fff7ff7ffffff",
  "ff3fbfffff37ffffffff7ff7fffffefffffffff7ffff7g20/7g32/7ffffefefefff77g10/efefffef6ffff",
  "f7fffffffff7ffffff77g17/6fff7fefff777ffff77fffffffff77ffff77g10/77fffff7g114/eg10/7eg1",
  "7/eg10/7ffff7feff7ffeffb3ffff3b7g10/77g15/b77fffbb7g12/eg14/bffffffffeg14/bg11/bfffffb",
  "g26/eg38/bbg15/bg17/bbbbffffbbffffffffeg11/eg12/bbbef"]

/-- Packed bitset 46 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask46 : Nat := sunMask% [
  "g240/bf7g21/ag17/efefffffffff6g13/eg15/ag15/eg32/7g11/7f7ffag20/7ffffffffb7g10/afffffe",
  "fefff7g20/7ffffffffbf7bg40/7f7fffefffefa3ffffbg135/bbg29/bffff3bf7g32/eg17/efffffffff7",
  "g17/7g14/7afff77ffff37ffff6g11/7fffffffff7g44/7g40/77ff7g37/bfbg39/bffbffbg47/bfbg142/",
  "37ffffffbg34/bfffffffff7f7fffff7g33/efffeg35/effffffffbfbffeg29/bbfbffffffffafffffffff",
  "efffffeffffffff7g22/e7ffff7g12/7ffefffffff6ff7g27/bbfffffeg16/bfffffffbg15/33g10/7ffff",
  "f7ag149/bg23/7g28/bfffffbffffafbg21/eg13/bffffbg14/7ffffffffbg19/b7ff7ff7g35/7ffffffff",
  "bffffffff7g17/efffffffff7g71/77g16/efefffff7fffffffff7ffffff77g17/6g10/7ffffff7g10/7ff",
  "fff7g10/77g150/eg62/bf7fffbg138/bg15/bg19/bbffffbfffffffffeg29/"]

/-- Packed bitset 47 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask47 : Nat := sunMask% [
  "g178/7g61/bg19/7bffafffff3f7g11/eg21/7fe7ffffefffffffffefffeg11/6g16/b7g14/7ff7fffffff",
  "f3f7g23/77fffff6fabg10/effbff6fef7f7g20/3ffffffffbf7bg14/7fb3g22/7f7fffffffafabffffag1",
  "35/bg35/3ff7g26/7g25/eg210/bg21/bg19/bfffbfffffbg41/bg118/effbffffffff7g12/bbffffffbeg",
  "33/bg17/7fff6fff6g11/eg17/efffffffbbg26/effffffffbfbg32/bbfbfffffffffbffefffffef7fffef",
  "fffffff7fffffffbeg14/7ffff7ffffff7fffff7ffeg16/7fffff7g15/bfbffffeg16/bfffffffb7g14/33",
  "g10/77f7ff3ag195/efffff3bffff3bg28/6fffffeg12/bffefffff7fffff7ffffffffbg20/7ff7ff6g35/",
  "7ffffffffbffffffff7g11/7fffffeg35/7g63/ef7fffff7g16/77g17/7fffffffff777fffff7g16/7g132",
  "/eg29/eg20/7g11/bg29/bfffffbg137/bbg15/bg17/bbbbffffbg21/eg17/"]

/-- Packed bitset 48 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask48 : Nat := sunMask% [
  "bg41/bffbffbg11/bfbbffbg29/bfbbg140/bg23/ag17/eg11/eg13/eg131/ef7ffff7g28/777g45/effff",
  "fb3ffffag135/bg71/eg18/7ffffffff7g17/7g14/3afff67ffff33g16/7g17/7g11/bg23/b7fffff7fbg1",
  "4/bfbg15/37fb7g25/bfbfffffbfffbg24/bg16/bffbffbbg16/bg29/bbg143/7fffffffbg15/bff7g25/7",
  "f7g39/efffeg35/effffffffbfbffeg29/bbfbfffbffffafffffffffefffffeffffffff7fffffffbeg13/e",
  "7ffff3ffffff3fbfff7f7efffffff6ff7g27/befffffeg16/bg18/7ffff37f7ffffffff7ff7ff7fbg148/b",
  "g23/7g28/bfffffbffffaffbg20/efffff7fffffffbffffbffffffff7ffff77ffffffffbg19/77fffff6ff",
  "fffeg22/7g33/7g18/7ffff7g58/efefffff77g16/ef6fffff7fffffffff7ffffff77g17/6g10/7ffffff7",
  "g10/7g16/77g183/7f7g27/bf7fffbg138/bg15/bg18/bbg15/eg29/"]

/-- Packed bitset 49 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask49 : Nat := sunMask% [
  "g123/7g38/eg11/7g89/efffffefefffffffffefeg23/efffffefffffefffefbfeg11/6g16/b7g14/7ff7f",
  "ffffff77f7g28/ef6fe7ag12/bffffef7ffff77g16/7g10/777g16/7g34/a3ffffag156/7g47/7ffeg18/7",
  "ffffffff7g17/7g14/7bfff67efff77g34/7g23/7g12/3fffff7g34/77ff7g23/7ffbbffffbbg10/7ff7f7",
  "fff7ffffffff3fffff7g13/3fffbfffff3g34/7fff7ffbg121/bffffffff7g20/3g11/3fffbff7g37/7fff",
  "7g17/eg11/eg14/bfbg18/effffffffbffffeg30/bfbfffbffffffffefffffef7fffeffffffff7ffffffff",
  "eg13/e7ffff7ffffff7fffff7ffeg22/7g15/bebffffeg16/bg18/7ffff37g10/77f7ff7eg173/7g21/eff",
  "fffff7fffffffffefeg21/6g21/efffff7ffff77ffffffffbg19/37fffff6g62/7g18/7ffff7g20/7g37/e",
  "fefefff77g16/ef7fffff7fffffffff7ffffff77g17/7fff7fffff77ffffff7g28/7g166/7ffff7fffffb3",
  "ffff7bg28/b77fffbg29/bffffffffeg14/bg11/bg71/bbg34/bbbg44/"]

/-- Packed bitset 50 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask50 : Nat := sunMask% [
  "fafffff6eefffefffff2e6fag19/3f7fff2fffefbfffff7b7fbf3a6faf7affaffffffffe6ffffe6fefbg10",
  "/efeg12/66feffeeg20/7f77g20/7e676676fe6g42/7ff76fff276ebfbg17/777fafaffe3f7g11/e7672f2",
  "fe7ffffffffe76f6ff76fffefffffafeaefafefffffff7ff66febbefeg18/bbffffe76f66ffffff33g10/2",
  "72fe6ffffffefeeefffef6fabag10/affffffee77fef77g26/37f7bfffffffbfffffbf7f3fffffff67ff2f",
  "fffffff777ffffffffbaefffaaffag108/efffefefffeefffeefeff66ebff7f3g12/bff77bffff77ffffff",
  "bff7fffff6ff3ffff3ffffffeff66f7ff6feaffeeg13/66eff6fff67feff77ff7f7f7g24/77ffff37b7f3f",
  "ffffffefff2ffffffeff67f6fe67eaffeffffffffefafefe6eef67fff7fe66e6eb3fff7g14/7fffeeefeff",
  "fffffbbbffbfbfe63777ff7g12/efeeeebbbffffaaefafffffff7ff777fff7ff7f77b7377f3g13/3777ffb",
  "fffff37g15/777ff3ffffffff7f7f7ff77ffbg17/6fff6feff6ffefffff7fff7g13/7fffff6ff6ff7fffff",
  "7fff7ffffeff6ffeg11/efffff6efffffffeffe6efffefffffff7ef77ff6676f7b3g16/7f7fbf2fff7ffff",
  "ff7ff773ffaff3eeeffbffffffef677f6ff76fefefeffaafebfeffefeffeeefefeefffffffbbfffbg19/ef",
  "feffffffffbfffffffefefeffeg10/eefffffffbbfeeffafeeafaffefefffef7effefeff7ef77f7g14/bbf",
  "ffbe6ffe733ffff73f7fbf7f7effeffebffffffeff7fffff7g13/3faefffffeffffeff7ffaeffffbg17/37",
  "ffff37ffffbfffff77f7ff7e7g22/effffbg10/eaafff66eee6fffffffbbffbg18/bbfffba2afe63f7g10/",
  "3b7f3373ff3ffffffef666fffffffabaeefffa66ffbbg10/efefffeafff3f3g15/bb7fffaf2fff3b7fffbb",
  "bfffffaefffeg13/eff6fffffabfffffbbfffefffef7ffe6ffff67fff3f6fff3ff3g14/777bef3f66fffff",
  "fffb773fff7e66f3ff2ffffffefff6fffffffffbeefffbeeg14/efeefe7666fb737f3g12/bffffbb7af66f",
  "f7g15/b73ff3ffffffef7f6fefeeeefffffffea662faaffff6ef7ffefffffafefffbbg16/3f77fff3f7ff7",
  "7ffff7777ff3be7g15/667ffffffffbbffffaf6g111/aafefffff7fffff6g26/7ff7fba2f6ff7ffffbf3f7",
  "bf3b77bbffffbg18/bbefeffbfefffeffeffefe6efff77ffffffffbf7fbg19/bff7ffffffffbff7bfbf66a",
  "fefffag10/6ffff76g11/7fffffffefefeffeffefffffffbbbg15/bfffffaaafffffffffbbbfffffffffae",
  "affeffffffffefefefeffeg12/"]

/-- Packed bitset 51 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask51 : Nat := sunMask% [
  "g123/eg54/7g63/bg17/7fffffbg17/eg24/7ffffefffffafffefag12/e7g32/7ff7ffffffffbg30/ef7fa",
  "bg11/affffffee7ffeff7g27/7f7g39/7f7ffffffffbaefffaag126/effffffffbff7g32/bg26/7ff7ff6f",
  "ffffeg15/eeg53/bg160/7ff7fffff7ffffffff377g16/7f7ffbg36/7f7ffff77ffbg118/eg11/7fff7fff",
  "ffffffbg22/bg18/bg17/7f7f6fff7fffffffffbffffeffffeffefffffeffffffffbbg35/bg34/bbfefffe",
  "fefffag10/7eg35/7g17/7g19/7fffff7g15/affffffeg16/bg23/37g16/7eg189/bfffffbg11/bbg28/6f",
  "ffffeffffffbg10/7fff7ffffe7g29/7fffff7g35/7g10/eg21/efeg36/7g56/eeffff6ff7ffeg32/7ffff",
  "f7g17/7g15/7g18/eg111/eeg59/bffff7bg29/eg16/eff7fffff7g10/7g21/bff7ffffffffbfffffbff7g",
  "17/7ffff77g38/bbg15/bfffffbbbfffffffffbbbg27/eg17/"]

/-- Packed bitset 52 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask52 : Nat := sunMask% [
  "g108/efeg65/eg147/efeg12/eg33/7g22/676g21/eg12/effffffeefffeg59/6g12/77g10/eefffeeg135",
  "/bg47/bg23/bg17/eeeffffffeg57/eg10/effeffffffffaffeg123/7g17/377g15/37ffffbg23/77g11/7",
  "ffffff7fffbg142/7f3g16/7fffff3g18/bg17/77fffff7g10/bg124/eg35/7g17/7fffffeg10/eff7ffff",
  "f7g22/eg16/bg23/37g16/7eg23/effffbg160/bbffffbg24/eg13/eff6fffffabfffffbffffefffff7ffe",
  "fffffeg10/3g17/7fffff3g33/eg13/beffffbg16/efeg33/7g59/eeffffefffffeg11/bg17/bffffff3g3",
  "5/6g10/bbffffefeg112/eg47/3g17/bg29/eg16/efeg17/7g21/bg23/eg19/7g20/efeffffeg11/bg23/b",
  "g22/eeeg11/efffefeg15/"]

/-- Packed bitset 53 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask53 : Nat := sunMask% [
  "g123/eg54/7g63/bg21/efag17/eg21/efffffffefffffafffefbg46/7ff7fffffff73g30/ef7febag10/a",
  "ffffffee7ffeg29/bg17/bf7g33/baefffbag117/effffffffeg77/effeffeg14/66eg45/77ffff77g71/3",
  "g44/7g26/bbffffbbg10/7ff7g14/377g15/37ffffbfffff77g33/7fff7ffbg118/efffeg38/7f7fffbg14",
  "/7fffbg21/6fff6fffffffffbffffeffefeffeeffefeeg35/effffffffbg35/bfeeffafeffffffefffffef",
  "feffeffffffff7f7g20/e7ffff77fffff7f7fff7ffeg22/7g22/eg16/bg17/37ffff37ffffbfffff77f7ff",
  "7eg173/7g21/eg41/6fffffeg15/ef7fff7ffffeg29/7ffffff6g11/7g34/efffffeg27/777g24/6fff7g3",
  "3/efeeeg15/efffffef7g41/7fff7fffff77ffffff7g34/6g111/affeg11/eg26/7ffffff7ffff7ffffffb",
  "ffff7bg28/bffeffbfefffeffeffeff6g14/bf7g21/bff7ffffffffbffffffffeg22/77g38/bbg23/bg10/",
  "bbg27/eg17/"]

/-- Packed bitset 54 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask54 : Nat := sunMask% [
  "fffffff7effffefffff6f7fbg19/3f7fff3fffeg14/a6faffeg17/eefefbg10/efeg12/eg27/7f77g21/ef",
  "76ffeg141/efeg12/effefbffeg19/bffffe7ef76g20/ag17/efffebag17/ee77feg84/eefffeeffeg114/",
  "effffffffeffefff7ffffff3g16/7bg48/effeg14/eeeffeffffffeff7fff7f7g45/eg16/efeefeeffeg12",
  "3/7fff7fffffff7ff7bf377f3g13/37ffffbg65/6fff6fefffffefffff7fff7g13/7g51/efffffffefff6g",
  "19/677g21/7f7fbf3fff7g14/aff3feeg23/effffaaffbg114/effffffefffffff7ff77f7g20/e7g19/7ff",
  "feg42/eg10/eeffffbg23/37g17/e7g22/effffbg226/efffff7fff7ffffeffff7f7fffbg17/77fbef3f7e",
  "g15/7f6g27/effffbeg20/e7677ff777f3g19/7af76g36/efeefeg14/effffeef7ffefffffeg32/7g50/ef",
  "6g120/7g35/7ffb3f7g15/b77bg26/effffffefffffffffeff7g16/7g21/bff7g16/67ffeg40/efeg16/bb",
  "g21/ebeg21/efeg15/efeffeg12/"]

/-- Packed bitset 55 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask55 : Nat := sunMask% [
  "fff968fff7fffff56cffffffffb5fdfff36g10/37fffb77effffffffb1f9fff9cg10/5g11/9ceffb7g11/5",
  "ddfffffffff7g36/effffdfffffffff7f7g53/dfdffffffffbffffffffag14/bffeffedg11/dg13/8g14/e",
  "g120/9fdffe55dfff77dffffffff7ffdfff7g10/7f7ffffffff76fdafffdfdg26/e9dfff33ffffag113/af",
  "ffffe7fffffdg10/b5g17/5g10/e5ffffbg29/e9g21/7fffaffff7ffffffff7ffffffff7eg13/3affef3ff",
  "faf7fffbg17/affffffffeffefbbg17/bdfdfffdfffffffff37dfdf3fffbg13/bbg11/bdfff7ff7g20/bff",
  "ddfbffdffbbg10/7f96ffff56ffffffff3f5fff3ff6g10/1fffbfffff7f5fffffffff7f36g10/dffffffff",
  "fbfbfffbg121/159g19/7fffffff3fbffffffff71f9fbf77g27/7ff9fffffffbfdfdfffffffbb77ffff9ea",
  "fff9e9fffdecfffffffffdf9fbfbeg10/9fdffffeg12/9fffdg13/dfffffffbf9fdfbfbfffbfbffffff6ff",
  "fffefffff6ffffffff7ffffffffeg14/7fffffbfffff7ff7ff7ff6g20/bg18/e75fffeg16/bg18/7ffff37",
  "f7ffffffff77f7ffffbg10/eg137/bdg11/dfcffffffff3ff9fffffbg13/bfffefb7ffbfffff9fffbg11/d",
  "f9fffffffbf9fcfffffffbabfffffd4cfff159fff57cfffffffbbff9g22/6efff5cbffb9dg15/75g15/7ff",
  "cfffbbfffff5fff7f5fffff57ffffffff775fff7g18/676eff65eeg32/edeeff67g12/7fffef5fffff7fff",
  "ffffff7ffffff77g16/77fff75ffff75dfffff5g10/5g17/7fffff7g113/dfdfff5g21/bfffbg14/77fff7",
  "fdffffbffff7f7g10/7ffbg13/b37fffbbffffffdfffffbg15/bfdg21/bfffffffdg23/dfffffffffbfbff",
  "ffffdffbfbeg27/bg20/bffbg11/bbg29/bfffbfbefffffff"]

/-- Packed bitset 56 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask56 : Nat := sunMask% [
  "fffbg41/37g15/b3fffffbg11/7g16/b7g23/7g53/7g257/bffffef7ffff7g10/7g17/7f7ffffffff7eg35",
  "/efffffb3ffffag235/7g17/7g14/3bffff7fffff7g30/effffbg35/b7g22/bbg11/bfffffff7g26/bffff",
  "fbbg13/6fffffeffffffff3fffff7ff6g10/3fffbfffff7f7g39/bg121/bg21/7fffffffbg15/bff7g27/7",
  "g43/eg16/bg18/eg44/bfbfffbg14/efffffeffffffff7ffffffffeg14/7g11/7ffffffffeg39/efffffeg",
  "16/bg23/37f7ffffffff77f7ffffbg148/bg23/3g28/bg13/bg34/bg13/7ffff77ffffffffbg26/6fffffe",
  "g22/7g15/7g36/7ffff7g24/eg35/efffff67g16/ef7fffff7fffffffff7ffffff77g17/7ffff7ffff77ff",
  "ffff7g10/7g17/7g183/7f7g10/7g16/b77fffbbg28/bg23/bg84/bg35/bbg35/bffffffff"]

/-- Packed bitset 57 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask57 : Nat := sunMask% [
  "g16/7g10/7g17/77fffbf7fffffffffb7fbg15/7g17/7g23/7g51/7f7g73/bg47/ag14/eg125/ef7ffff77",
  "g16/7g21/77g41/b7ffffag138/7g17/7g73/effff7g17/7g14/3bffff3fffffffffbg17/effffffffeffe",
  "fbg35/bfffffffffbg26/bfffffff7g26/bfffffbbg13/6fffff6ffffffff3f7fff7ff6g14/bfffff7g14/",
  "eg26/bg143/7fffffff7fbffffffff77fbfbff7g27/7ffbg19/bb77g11/efffffeeg11/bg22/eg44/bffff",
  "fbg14/efffffeffffffff7ffffffffeg14/7g17/7ffeg45/eg16/bg18/7ffff37f7fffffffff7f7g177/7g",
  "68/eg22/7ffff7fefffffffbfffbg22/6eg27/7g18/eg33/77fff7g18/7f7fff7g35/efeeff77g16/ef7ff",
  "fff7fffffffff7ffffff77g17/7fff7fffff77ffffff7g10/7g23/7g177/7f7g10/7g16/b77fffbg29/bg2",
  "3/bg56/eg27/bg35/bg45/"]

/-- Packed bitset 58 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask58 : Nat := sunMask% [
  "fffbfbg21/7g17/37g15/b3f9fff9dg10/7g11/9dg16/ddg10/7g36/effffdg67/dg17/bg33/dg28/eg120",
  "/bffffed5dfff7fdffffffff7g32/eg33/9dfff33ffffag119/eg17/bg35/bg29/eg26/effff7g17/7eg13",
  "/7fffff7fffeg23/effffffffeffeg20/bffdg14/7ffffffffbg14/bg11/bfffffff7g23/ddffffffffbg1",
  "2/9effff7effffffffbffffffff7g10/1fffbfffff7f5g11/bg11/dfffffffffbfbg125/ddbg27/bfbffff",
  "ffff71f9fbff7g27/7ffdfffffffbfdfdfffffffbb77ffff9fag11/cg11/bfffbg18/eg12/9fffdg13/dg1",
  "3/bfbfffbg14/efffffeffffffff7g23/7g66/eg16/bg23/37f7g16/bg10/eg137/bg14/cffffffff3ffbf",
  "ffffbg29/9g17/dfffffffbfbfcfffffffbabg11/159fff77cfffffffbfffbg22/eefffffffffbg17/5g15",
  "/7fffffffbfffffdfffffdfffff7g10/77g29/5feg32/edfeff67g16/efdfffff7fffffffff7ffffff77g1",
  "7/7ffff5ffff77ffffff5g10/5g17/7fffff7g113/dfffff5g47/dfffffffff7f7g10/7g16/b37fffbg138",
  "/bg20/bg14/bg45/"]

/-- Packed bitset 59 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask59 : Nat := sunMask% [
  "fffd7ag10/6efffffffff5fffff77g10/77fffff7effffffffb7fbfffdcg10/5g11/dcfffb7g11/7dg10/7",
  "g41/dg133/ag14/eg120/dffffed5ffff77g16/7g25/ag33/ddfff37ffffag113/afffffeg53/bg29/eg26",
  "/effff7g17/7g14/7fffff7fffeg23/effffffffeffeg37/b7ffffffffbg26/bfffffff7g20/bfffffbfff",
  "ffbbg12/deffff56ffffffffbffffffff7g14/bfffff7f5g23/dfffffffffbg235/dfefffdeffffdeeffff",
  "fffffdfbg15/dffffffeg12/bfffdg27/bfffffbffffffff7fffffefffff7ffffffff7g23/7g20/7g45/eg",
  "16/bg23/37f7g27/eg161/7g68/effffffffeg12/d5ffff5fefffffffbbffbg22/6effffffffbfdg15/75g",
  "22/bg18/dfffffffff775g22/6f6ffff5eeg32/edeeff67g16/efdfffff7fffffffff7ffffff77g17/7fff",
  "f7ffff77ffffff5g10/7g23/7g165/7g11/7f7g10/7g16/b37g142/bg23/bg11/bg34/bffefffffff"]

/-- Packed bitset 60 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask60 : Nat := sunMask% [
  "fff762f7fff7ffffeeffffe3f736f7f7f663fffffff3777ff37f7af3ff7fff37f3fffeeag19/bfeeef337f",
  "3fffffffff777fffffffffeffffef67fffffffff66g10/77g21/e676ffeeeg15/effeg25/efffefffffffa",
  "affffag17/baffbg14/eg29/effefaaffeffb7g13/efffffff7b7f7f3f677fffffffbfffff7ef76fffffff",
  "fbff7ffa676g19/beffff3ag11/afffffee77g11/3fffffffff773g11/bffffffff7f3ffffffbg10/bg15/",
  "eebfff2632ffafbag123/eefffff77fff7f3g15/73bg10/3fffffb3g10/bg16/eaffffeebfffeabfffffff",
  "6eff6g10/7ff666fffffff3g13/32ffef3ff3fff3f33fffffffffebg15/eefef3b733g10/7g20/37ff7f3f",
  "ff3ffffffff7f7g15/bffbffbf73g19/bfffffbfffbfb3fffffff77f6fefffffeefffff67f2f6f7ffff6ff",
  "ffffff3fffff3ff6ff7ff3g10/627fffeg15/bffbffffebg11/7ff6fff6feffeffffffff7fff7f6ff67fff",
  "ffff7ff7ffffffff7ff7fffff77ffffefffffeg17/eef7fffffeffeeg112/eefffeeffffeeefffffffbfef",
  "bfbffeffffffffbffbfffffeg16/efefffeag14/bffbffbfeabfbfeaaffffefffffeffeffefffffeff7fff",
  "fffffeg14/7fffff7g14/efffffeg26/eg12/eg11/6ff6fafffff6f777g13/37f37fbffbg39/77f6g117/7",
  "f7fffffffefefeg11/7fffff7ffffffff7fffff6ffeg15/7f7fffeg19/efffffefe66f6fff766ffff77fff",
  "efeffffffffbefbg20/3f2affffffffb73fffbeaag27/e66ffbeag21/2f6ff766f7f6f6g15/7ef26ff7f3f",
  "fff7f7ffbe27g20/eeaeff7777ffffffffef7fffef7g15/6efffff77g17/7fff7fffff77fffffe7g29/7ff",
  "ff6g118/eef7g14/b7f3fafffbfffffff7fffffffff7f7ffffffbffbfff7f3fffeg21/b27f3fffefffff76",
  "ff6ff6g14/2f6fff6f67g14/3ff3g10/73ffff73ffffebg14/bfeeff7ff7ffaff2ffffffffeeg16/aag16/",
  "bffbffbag11/bg11/ag17/efbefbafaeffffff"]

/-- Packed bitset 61 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask61 : Nat := sunMask% [
  "ffff6g11/efffffefffb6g17/77fffff7effffffffb7fbfffeeg23/eefff7g11/77g10/effffff6g46/67g",
  "24/eg37/ebg23/ag47/effffeafffffb7g45/7ff7fffffffffbffffff6feg20/effff3ag17/ee7g45/7g41",
  "/b6ffffag127/eg10/7g17/7g54/eg14/6fffeg10/7ff6g23/7bffff7fffffffffbg26/effeffbg34/3g36",
  "/bffbffff7bg25/bfffffbbfffffff7ff7g14/7ff3f7g21/bfffff7g56/7ff6fffefeffeffffffff7g29/7",
  "ffffffff7fffffeg23/eef7fffffeffeg113/effffeeffffeeg12/bg22/eg16/efeg25/bfeeffbfeefffff",
  "efffffeffeffefffffeff7g23/7fffff7g14/eg45/eg11/effffag23/37f7g45/77g129/efeg87/eefffff",
  "f76fffff7ffffeg10/befbg20/bf6effffffffb77g35/efffbeg22/6f6ff776g22/ef6eff7g35/eeeeff77",
  "g10/ef7fffef7g15/7g25/7fff7fffff77fffffe7g34/6g172/bffbfff7fbg25/b77fffffefffff77ff6ff",
  "7g14/2f6g21/3ff7g40/efff7ffffffff6ffffffffeg17/abg23/bg11/bg45/"]

/-- Packed bitset 62 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask62 : Nat := sunMask% [
  "fff77ff7g18/b6g15/7f77ff7ff7eg15/efeg21/efefbf7g11/77g40/77g22/677g23/eg123/7g22/b7f7g",
  "39/6g22/effffbag11/efffffee77g86/e676ffeffeg123/effffff7g23/7bg51/efbg13/6effeg10/7ff6",
  "f6g64/eefefffffbg31/3fff7g40/73g25/bfffbfbffffffff7ff7g14/7ff3f7f7g13/7fffffbg62/7ff6f",
  "ff6feg11/7fff7g13/7g51/efffffffefffeg241/7g23/7g66/eg11/effffag23/37g47/77g227/77fffff",
  "7ffffeg10/bg23/3f7ag17/ag32/beg352/bffbg39/7fbg26/67fffffefffff77g20/af6g21/bff7g16/77",
  "g22/effffff7fffff7ffffffffeeg16/abg23/ag23/ag17/effeg12/"]

/-- Packed bitset 63 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask63 : Nat := sunMask% [
  "ffff6ag10/efffffefffb7fffff77g10/77fffff7effffffffb7fbffffeg23/efffb7g11/77g17/6g72/eg",
  "38/bg23/affbg44/eg11/b7g21/7bffffbff7g27/bffffff7g21/bfffff3bg11/bfffffef7g22/7g22/7g4",
  "1/37ffffag127/eg28/7g48/efffffeg18/eg13/7g23/7fffff7ffffffff7g27/effef7g35/bfffffbfffb",
  "g29/bffff7bg19/bfffffbfffffbg20/efffff6g11/6g14/7ff6ff7g13/77g41/7ffffffeffffeffffffff",
  "7ffffffff6g20/7g14/eg23/eef7ffffffffeg113/eeffffefffffeg12/bfbffeg17/eg18/eg25/bfffffb",
  "ffefffffefffffeg11/eff7ffffffffeg14/7g66/eg11/6ffffbg23/37g47/77g227/77effff7g15/bffbg",
  "22/7effffffffb77g39/bg23/efeff7f7g22/ef6fff7g13/eg21/efeefff7g10/efffffeg233/bffffbfff",
  "bg19/7ffffffbffbfff7fbg25/b37g33/bg23/bg41/bffeffffffffbffeg26/bbg23/bg11/bg34/bffefff",
  "ffff"]

/-- Packed bitset 64 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask64 : Nat := sunMask% [
  "fff7g13/eg27/7fffffffeg15/efeg19/bfefefbb7g11/7f7g27/eg11/7g23/effffeeg16/effeg25/efff",
  "eg13/ag17/baffbg47/efffffffff7g27/bg37/7g27/bbg11/effffffef7g81/effff76f6ffeffeg123/eg",
  "29/7g53/efffffefffffffff6fff6g80/effeg43/bfffbg35/3g19/bfffffbfffbfbfffffffff7fefeffff",
  "fefffffff7g19/7fffff7g19/6f7g27/eg15/6fff6feg17/eg11/7g51/efffffffefffeg265/7g78/6ff6g",
  "25/37ff7g44/77f6g225/7f6fffff7fffefeg32/3ffag15/efag32/beg361/bg17/7g15/7f3g25/b37f3ff",
  "fffffff7g29/eg15/7g25/eg17/efff7fffffeg11/eg42/ag23/ag33/"]

/-- Packed bitset 65 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask65 : Nat := sunMask% [
  "f66776f6e676faaebafff633f226f2faaebffffffff22632f22f3ag14/6632f76ebfffffffff26fff266f2",
  "f33733f2f6326667766666feffffff7f7777eeeffefeeefeffffff6666767f7f77g14/6676766effffffff",
  "6f67ff666676f7ff76666676g108/67677f6666f6aaaebeef263e2226b6faaebeffffff22263662af36g14",
  "/66ff26ag15/2627362326362226b66f67766f6e76efeeffffffff6f66f6ffeefeffffffefeefeg26/7fff",
  "ffffff7f777fffffff6f66767f66f66767fff7e6ffabaebf7fa6bf2326bfffeeffffffff232fbf232fbg15",
  "/6ffff7febfffffff2f2fff33a6ff23f6bf2326bf6667f6e66776aaaeba6faf322226b2faaebafffffff62",
  "63a2faf32g14/6e32262ebfffffff2f267f2236ba233672222632666fff66667fffffff6f66322666b2ffb",
  "ffbffffff2e6e362f2f32g18/2e3ebfffffff2f267f262632afaeba262632f6ef76f77f77fbbfbbffee76f",
  "2feb2faaebafffffff22e36g20/6e32f66eg11/efffaaebef37f3bf22e3af66776f666f6faaebbfff632f2",
  "26f2ffaebafffffff22f32f22f32g14/6676f62ebfffffffff2e7ff22632fbfebaf2263266ff7666fe76ee",
  "fffeeffe7ef7fef6feg10/67fe7f66ff76g15/e7777g10/effeff66fe766ffef666fef7ffffff66f6f6aea",
  "eba6f26326f26b2faaebaffffff222632333fb3g14/6672666effffffffaff67f222632a3267222a732g10",
  "8/6ff7f667f6f6fafffffff7b262f6b2fffebaffffff62f6b262ffb2g15/6b2f6feffffffff6ff6ff63f6b",
  "263f6b262f6f2ffffff6666f7aaeefa6f66722ae6f2feeefag12/337ff7g14/667f3f7fffffffff6f667f2",
  "f66722366722e6672eeeffe6e6e76ffffff6f667f6666f6feeefeffffff666676666f76g14/6676666efff",
  "fffff6f667f66ff77676676666f76g108/6f67766ffe76ffaeba6f6f7f2f26f6ffaebfffffff2f37f2af3f",
  "3ag14/67322f2ebfffffff2fff7f3f3ff36f2632afaebg13/aaaeba6f26362666b2g12/232672f2afb6g14",
  "/6632262ebfffffff2f267f2266327377332a2e72g218/6776ff6676ffaebaff6677ff26bfffaebaffffff",
  "ff2672ff2f36g14/6772ff2fbg10/67fffffffff2732ffbeba666777666677fbffbb6f6677a236b3faaebf",
  "ffffff222efb226f3g15/663bg12/2f267f22267327263322ff33666776666676eaaeba6ff63262a6b2faa",
  "fbbffffff63263263ff72g18/662fbfffffff6f267f662672672632ff37f3"]

/-- Packed bitset 66 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask66 : Nat := sunMask% [
  "f6f7fff7eefffeeffffff6fbf33ffbg13/37ffbf2fffag14/66faf76g11/66ffff66fefbfffbfaf6faefe7",
  "7g13/7ff777g18/66ff76g24/76efffffffff6ff7ffefe6f6fffffe7ee676g108/6767ff6f6ff6fefeffef",
  "263ef3bfbg13/222f36e6ef7eg14/66ff36g16/7f677fabaebe3b36b66f6f7f6fee77ffeeg26/efeffeg26",
  "/7fffffffff7f777fffffffefeefeffeefeff7g15/7fffbf3f3fbg13/3f3fbfbf7g33/7f7fff7fffffbfff",
  "bf3f7fffefffffeefffefeffffefff72b3ffbbg13/6ff3aafff73g16/3fb6ffbfffffffefff7feffffeabf",
  "ffabaffbaffffff666effffffff6f67bf377fbbg12/aeeffeg24/3e3fbfffffff6ff6ff6f67f6afeeba7e6",
  "6g113/77ff77ff7fffffffff733f37ffbg13/37f3ffbfffbg19/77fbfffffffff7f7fff777ffbffbbfbffb",
  "b6eff7f6efef6feffffeffefeg18/6fff7feeff7g16/eg14/effeff6ffe76effeff7efff7g219/7fffffff",
  "ffefffffff7g21/efffffeg19/7fffeg13/7fffff7fffffffffef7fffffffffeeffffeefffffeffafbfffb",
  "g19/37ff7g14/677g21/6776fbfffag222/ef6f7f7ffe7fffeeffff6f7f7f3g15/6f3ff2ef3f7ag14/6732",
  "g12/efff7fffffffffaebbffaeg15/eeeff6f6636377fbbg12/2fff72f7eff6g14/6632373fffffffff6f6",
  "67f6f6e7effffff3e2e72g224/eg11/6f7fff3fbg15/af7bff2f7g15/7f7bffafbg11/7fffffffffefffff",
  "bfbf7ee77g20/bbfbbg18/baef7g15/e77g13/7fef7f7ff777ffafbbffffffeeefffeeeefffeffffffffbf",
  "fbbfbg14/bbfbfebfffeg19/eeg11/eeffefeffeg12/"]

/-- Packed bitset 67 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask67 : Nat := sunMask% [
  "fefffff7eefffeeffffff6fff7g17/3fffff2g18/eg18/efffff7fffffffffef6ffefeg40/7fff7g24/76e",
  "g141/efefff6f6ff7fffeffff6eg26/e6effeg18/77g16/7f7fffeffffeffffffffeg11/eeg82/eefeffef",
  "feg119/eg11/ebg23/bg23/bg55/eg52/eg10/effeffefeffeeffefeg121/77ff7fffffffff7fffbg17/37",
  "ffffbg23/77g11/7ffffff7g25/6g95/7g229/efffffff7g27/eg19/7fffeg19/7g21/eeg11/effffbg23/",
  "37g17/67g22/6g231/efefff7ffeffffeeffff6fffff3g15/7f7ff7ef3ffeg14/67f6g12/eg13/eeffffeg",
  "377/2g17/7g29/eg58/bg64/efeffffeg34/ebg36/efffefeffeg12/"]

/-- Packed bitset 68 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask68 : Nat := sunMask% [
  "f7f7fff7efffffeffffff7fffbbg16/37g23/67g22/77fffffffffaffffeff7g39/6fff7g25/eeffffffff",
  "f7g131/777fff6f7ffefffeffff7efff7g16/667ff7effffeg36/7f7fffeg10/7efefff7fffffffeeg26/e",
  "feg53/eefffffefeg115/efffeg11/6f3g17/6g84/eg22/eeg28/eg21/effeefffefeg118/7g12/7f7g62/",
  "7g21/6fffff6efefeg11/eg18/6fffffeg41/6fffffeffefffeg263/eg29/eg29/eg11/eeg11/effefbg66",
  "/77feg228/efefff7fffffffeeg10/3g15/6f7ff7ef3ffeg14/67f6g12/eg367/6fffff3g17/bg23/7ffff",
  "fag23/eg34/bg22/bfeg35/eg11/efffffffffefefffefeg17/bg21/eg37/efffeg17/"]

/-- Packed bitset 69 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask69 : Nat := sunMask% [
  "fff7fff7effffefffffff6fff3bg16/3fffffbfffeg14/e6feffeg12/6ffffeefeg12/efe7g39/7fff7g26",
  "/eg12/7g130/77g11/effefbefff7bg15/bb3ff7efeffeg14/66g26/efeffeffffffff6fffffeef7fffeg7",
  "0/77g10/eefeffeffeg108/efffffeg11/efffffbffffbg17/bg36/eg29/66efffffffff6ff7ff77g47/eg",
  "10/eff6ffefeffeefeefeg121/7fff7fffffffff7fbf37ffbg13/77ffffbfffbg32/7g28/efff6feg81/ef",
  "ffffffefff7g289/eg42/eg11/effffbg23/b7g41/eg231/ef7fff7ffffffffeffff7fff7f3g17/3ff3ef3",
  "ffag14/77f2g12/eg19/beg352/bg23/bg17/7ffbg26/eg12/7g21/bfffbg19/bg19/7g44/efeffffeg11/",
  "bbg21/ebg24/eg11/efffefeffeg12/"]

/-- Packed bitset 70 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask70 : Nat := sunMask% [
  "fffffff7efffffeg10/33g16/37g23/6g34/affffeff7g38/e7fff7g26/eg141/7f77ff7f7g11/37ffffbg",
  "15/bb3ff7g20/77g38/ef6fff7fffffffeeg26/efeg41/7g11/eeffffeefeff7g15/7fffff7f3g15/7f7ff",
  "fbf7g35/7g15/bfffffefffffeeg76/eg41/7f67ff777g15/eeeg27/beg10/eg11/efeeg123/77g12/7f7f",
  "bg60/7g21/7fffff6efffeg30/efffffeg47/effefffefff7g259/eg59/eg11/eeg11/effefbg298/efeff",
  "f7fffffffeeffffffff7f7g15/7f7ff7ff7ffeg14/6ff6g12/eg19/eeg352/bg23/bg17/7g29/eg12/7g11",
  "0/efeeg16/bg17/bfffeffffeg32/eg21/"]

/-- Packed bitset 71 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask71 : Nat := sunMask% [
  "fff7fff7fffffbfffffff7fffbg17/3g25/7g21/3g11/affffeff7ff77g10/7ff7f7g19/7fff7fffff7g30",
  "/7g10/7fffffff7fef6g108/7ff7ff7g14/7fffbg16/7bfff77g41/3g11/bbf7f7ffffff7fffffeg29/eg5",
  "3/effffffff7f6fffffff7feffebfeff7ff6g20/67ffff6g35/3ffffff7ffffeffeffa3f6ff6fffffe6fff",
  "fafffff7fffffbbg17/6ffffeg24/eg10/2fffff77g37/6f6bg17/eefff7g25/eg10/afffffb7fff7effef",
  "fe6f6g123/bfefffff7f7fbg27/6g45/efff7f6f67fffff76fefeg11/eg18/77ffff7ffff6g36/77fff7ff",
  "fefff6fef7g219/7fffffffefffffffff7f6fbg17/afffffffff7g37/bfff7fffffffaf7f7fffffff6g13/",
  "6f6g81/7f7g216/efffff7ffffffffeg26/7ffff7fffffeg15/7g14/6fffff7ffff7ffffffeffeg379/6g1",
  "7/6g49/bg11/bg64/bbfffffffeffffffff6ff7ff6ffeffffffff7ffff7g19/bffff6ffff6g30/6fffff77",
  "g16/"]

/-- Packed bitset 72 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask72 : Nat := sunMask% [
  "fffffff7fffffbg11/bg65/3g11/bffffeff7ff77g35/7fff7fffff7g30/7g10/7g11/6g222/7g35/eg64/",
  "6g108/6fffffeeg10/7ffffffbg17/6ffffeg35/6fffff77g37/7g21/efff7g25/eg21/7fffffffff7g123",
  "/bfffffff7f7g84/7fffff7efefeg11/eg18/77g46/77fffffffeg227/7g17/7g21/eg61/7g23/efeg81/7",
  "f7g216/efffff7ffffffffeg26/7ffff7fffffeg15/7g14/eg400/6g17/6g49/bg11/bg64/bbg16/efffff",
  "6g11/7ffff7g24/effff6g30/6fffff77g16/"]

/-- Packed bitset 73 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask73 : Nat := sunMask% [
  "g438/7fffffeg94/6g108/6g11/efffff7g29/eg41/7g112/7fffffffff7g133/7g84/7g47/7g41/7ffff7",
  "fffeg227/7g101/7g25/7g81/7f7g216/efffff7ffffffffeg26/7ffff7fffffeg30/efffff7ffff7g660/"]

/-- Packed bitset 74 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask74 : Nat := sunMask% [
  "fffffff7fffffbg77/3g11/affffeg42/7fff7g36/7g10/7fffffffffef6g108/7fffff7g14/7g25/7g66/",
  "7g100/6fffffffffefffffeff7ffeg20/7fffffeg35/7g11/effeffeffeffefffffeeg35/7g40/bffffff7",
  "g37/7ffbg48/eg10/efffffbffff7effeffeef7g123/bfefffff7f7g29/6g45/efffffefe7ffffff6fffeg",
  "78/77fff7fffefffefff7g319/eg25/7f6g81/7f7g216/efffff7ffffffffeg26/7ffff7fffffeg30/6g17",
  "/effeg533/effffffff6fffffeffeffffffff7ffff7g24/effff7g30/7fffff7g17/"]

/-- Packed bitset 75 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask75 : Nat := sunMask% [
  "fffffff7fffffbg77/3g11/bg220/7fffff7g35/7ffff7g54/bbf7f7ffffff7g100/6fffffff7fffffffef",
  "f7g23/77ffff7g42/7ffffeffeffeff7g20/7g24/7g29/eg10/efffff77g37/ef6g49/eg21/7fffefffff7",
  "g123/bfefffffff7g29/6g45/efffffffe7ffffff7g40/7ffff6g36/77fff7fffeg355/6g81/7f7g216/ef",
  "ffff7ffffffffeg26/7ffff7fffffeg15/7g14/efffff7ffff7g543/eg116/"]

/-- Packed bitset 76 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask76 : Nat := sunMask% [
  "fff7fff6eff6feeffefffff7f23ffeg13/636f7f76ffeg14/66f6ffeg17/eefeff77f7ffffffefe7f6g18/",
  "efeffeg13/7f6g23/6f6ffeg17/eefef7fff6g116/77ff7f7ff7ffeeffffbfffffbg17/26f7efeffeg14/6",
  "6g26/6f6ff6ffffffff67ffff6ef7ffeeg28/eeg52/66f6ffeffeef7fffffeeffffeeffffffff2f2g17/af",
  "ffaf2g17/eg23/eeff6ff6ffff3effefffffeg11/eg95/666fffffffff6f6ff2666g16/efff7afaffag18/",
  "eeg16/efeefeefeefeff2ff2g11/7g11/6fffffbg15/ef7g23/3g21/efefffffffffefaff6ff6f66ff6fef",
  "efffffff3f26ffag13/66ffff3fff2g15/6f6g27/efeg11/766fff6feg11/7g17/7feffeg20/eg20/effff",
  "e6ffff6fefff7g222/eg17/6g23/eg47/6g17/eeeeffffffff6f6ff2aafffag18/b37ff7g38/effe6776f6",
  "ff77ffefeffeeeeefeffffff6g24/e6ff7f77ff7g14/77ffeeeg21/6766f6feg112/efe7f67ffff7ffeefe",
  "ffffff7f3g17/37f3ff3ffag14/6ff2g32/aeg334/6fffffeg11/ag17/effffffff7g14/77f3g26/67f7ff",
  "fffffff7f7g19/efffbg17/bg21/7fbg18/effeff6ff6f7fefff3ffffffeeeefeffeffeeffffeefag17/be",
  "ffebfffeg18/efag15/efeefeg12/"]

/-- Packed bitset 77 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask77 : Nat := sunMask% [
  "fff7fff6fffffeg11/6bg16/6f6fffffffeg15/efeg21/efefff7g10/e7g39/7f6g28/eg17/eefeg123/7g",
  "22/bg17/aeffffeffeg14/66g28/6ff6ffffffffefffffeef7ffeg29/eg53/66f6ffeffeg223/6eg14/6f6",
  "6g16/eg48/eefeg122/effff6eff6g11/3f26ffag13/66ffffbfff2g45/efeg13/6fff6feg11/7g17/7g51",
  "/efffffffefff7g332/eg11/effffag66/effff777g15/efefeg31/e6ff7ff7ff7g165/7g11/eg10/3g17/",
  "37ffff3ffag14/7ff2g32/beg334/efffffeg11/bg17/eg23/77fbg26/67g11/7g21/eg43/7g23/efffff6",
  "g15/eeg17/ag17/bffffbg24/ag17/effeg12/"]

/-- Packed bitset 78 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask78 : Nat := sunMask% [
  "fffffff7efffffeg10/ebg41/6g29/7fffffffffeff7g20/efeg16/7g30/eg22/7g120/77ff7f7g11/bfff",
  "ffbg17/3ff7g20/77g26/7f7g11/6fffffeeffffeeg28/eg53/66ffffeffeef7fffffeeffffeeffffffffa",
  "fag17/afffaf6g45/6ffefffffeffefffffeg11/eg95/666fffffffff6f6ff2eg18/efff7g25/eg22/efee",
  "g118/6ffff77ffffffefffffff3feeg16/66ffffffff2g45/eg15/6fffeg36/eg20/eg26/6ffffffefff7g",
  "240/eg103/6ff2feg78/7fffefefffeefefeffffff6g24/e6ff7ff7ff7g19/eeg28/eg112/efe7ff7fffff",
  "ffeeg28/7ff7ff7ffeg14/6ffeg32/eeg334/efffffeg11/ag41/77fbg26/67g11/7g21/eg73/6g14/efee",
  "g14/efbg17/bfffeg59/"]

/-- Packed bitset 79 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask79 : Nat := sunMask% [
  "g11/7fffffeg26/7effff7ffeg39/efeff7ff7ffffffffe7f6g39/6g23/efeffeg17/effef7fff7g117/7g",
  "40/bg24/7g40/efffffeeg34/eeg52/66f7ffeffeg99/7g123/6eg14/2g19/effffffaffag38/eefeg83/3",
  "g35/bg115/6fff6feg81/efffffffefff7g344/6ff2g74/77f7g13/eeefeg31/e6ffff77ff7g15/7g27/77",
  "7f7g117/7f6fffff7fffefeg26/37ffff3ffag17/ag32/beg334/efffffeg29/effffffff7g15/7f3g26/6",
  "7f7fffffffff7g65/7g23/efffff6fffeg11/eeefeg32/befffbg24/ag17/eefeg12/"]

/-- Packed bitset 80 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask80 : Nat := sunMask% [
  "ffeffff6fffefbag35/6ffeg14/6ffeg19/3fff7ff7ffffefffe6fffff67effeg31/7g30/eeg19/7f7ffff",
  "ffe6f6g108/7f7fff7f77g34/3ff7g20/77g22/3fff7f7g11/6fff6f6effffeeg82/66ff7f6ff66f7fffff",
  "e6ffbfeeff7fag23/3fff7f6g17/6g21/3fbfff6ffeff6ff6ffefffffee6fffffbfff6fag23/3g28/eag15",
  "/777fffff7g15/666fffffffff6f6ff2g20/7fffffeffeg19/ebg15/3ffff3ffffff2f67f6g110/7ffefff",
  "ffffbfefffffff3g29/6g15/6feffaeg15/33ff7fffeffffffff7ffffef6fffeg36/7ffff6g15/eg20/77f",
  "ff77ffeff7efff7g216/7fffff7g89/6g31/6ff2g68/7ffbffffffff77ffffefffeeeefeffffff6f7g22/7",
  "7ff7ff7ff7g14/effffeeeg14/77fff7ffffff6efff6g108/efeffe7ffffffffeg28/7ff7ff7ffeg14/6ff",
  "eg30/efeeg334/efffffeg29/7ffffffff7g14/77fbg26/67fffffffbff6g15/6f6ff7g19/77ffb7f6g46/",
  "766ffffffff6f6fff6f6effffafff6ffff3g20/3ff37ffff7g36/7f3ff3g12/"]

/-- Packed bitset 81 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask81 : Nat := sunMask% [
  "fffffff7fffffbag53/6g22/3ffffff7g225/7f7fff7f7g35/3ff7g44/3fff7f7g11/6fff7fffffffeeg82",
  "/66ff7feff66f7g11/eeff7g25/7fffff6g17/6g23/bfff6ffeff7fffffeg17/eg72/7g22/777fffffffff",
  "6f6ff2g20/7g28/eg16/3ffff3ffffff7f67g112/7g12/efffffff3g29/6g15/6feg27/effffffff7fffff",
  "f7g45/6g36/77fff7fffeff7efff7g344/eff2g71/bfffffffff7g218/efefff7ffffffffeg28/7ff7ff7f",
  "feg14/6g35/eeg379/7g14/7ffbg26/6g11/eg47/eg47/e6g16/7fffffafff6ffff7g20/3ff7fffff7g36/",
  "7f3ff7g12/"]

/-- Packed bitset 82 in the quad geo2r09neg z certificate. -/
noncomputable def certificateQuadGeo2R09NegZMask82 : Nat := sunMask% [
  "fffffff7fffffbg77/3g232/7g46/7g48/7g17/7g100/66ffffffff7fffffeff7g77/6ffeg26/7g54/eg16",
  "/77g39/2g49/eg21/3fffffffff7g125/efffffff3g29/6g15/6feg27/effffffff7ffffff7g45/6g36/77",
  "fff7fffefffffff7g347/2g71/bfffffffff7g218/efffff7ffffffffeg31/7fffffeg48/eg536/eg116/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R09NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R09NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R09NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R09NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R09NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R09NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R09NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R09NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R09NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R09NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R09NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R09NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R09NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R09NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R09NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R09NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R09NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R09NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R09NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R09NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R09NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R09NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R09NegZMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R09NegZMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R09NegZMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R09NegZMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R09NegZMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R09NegZMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R09NegZMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R09NegZMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R09NegZMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R09NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R09NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R09NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R09NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R09NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R09NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R09NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R09NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R09NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R09NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R09NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R09NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R09NegZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R09NegZMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R09NegZMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R09NegZMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R09NegZMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R09NegZMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R09NegZMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R09NegZMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R09NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R09NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R09NegZMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R09NegZMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R09NegZMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R09NegZMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R09NegZMask57
private noncomputable def m57 : Nat := certificateQuadGeo2R09NegZMask58
private noncomputable def m58 : Nat := certificateQuadGeo2R09NegZMask59
private noncomputable def m59 : Nat := certificateQuadGeo2R09NegZMask60
private noncomputable def m60 : Nat := certificateQuadGeo2R09NegZMask61
private noncomputable def m61 : Nat := certificateQuadGeo2R09NegZMask62
private noncomputable def m62 : Nat := certificateQuadGeo2R09NegZMask63
private noncomputable def m63 : Nat := certificateQuadGeo2R09NegZMask64
private noncomputable def m64 : Nat := certificateQuadGeo2R09NegZMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R09NegZMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R09NegZMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R09NegZMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R09NegZMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R09NegZMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R09NegZMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R09NegZMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R09NegZMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R09NegZMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R09NegZMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R09NegZMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R09NegZMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R09NegZMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R09NegZMask79
private noncomputable def m79 : Nat := (sunMask% ["g2592/"])
private noncomputable def m80 : Nat := certificateQuadGeo2R09NegZMask80
private noncomputable def m81 : Nat := certificateQuadGeo2R09NegZMask81
private noncomputable def m82 : Nat := certificateQuadGeo2R09NegZMask82
private noncomputable def m83 : Nat := (sunMask% ["g2592/"])
private noncomputable def m84 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 24993, 77901, 118216, 25045, 33954, 184556, 24049, 117533, 97488, 33971, 149855, 38525,
    225585, 167160, 120532, 50411, 22654, 17216, 126792, 192217, 29370, 41114, 59435, 212463,
    59271, 29213, 17188, 59240, 7096, 24108, 175263, 7430, 33583, 63956, 50705, 7603, 119193,
    24115, 38623, 41346, 78893, 72850, 45008, 25596, 29394, 34136, 97913, 203947, 45252, 45145,
    501, 107198, 78216, 38565, 18904, 81429, 7980, 18006, 201870, 106397, 216270, 188649, 749,
    162938, 65095, 60039, 18236, 69059, 160021, 65996, 129329, 29485, 43941, 24566, 43534, 28075,
    68809, 50876, 30960, 69111, 193570, 222618, 25633, 184730, 33751, 25301, 162772, 17664,
    194707, 41152, 170113, 24179, 141823, 17769, 40994, 38726, 128789, 7646, 91862, 17624, 72929,
    87414, 117666, 61333, 79879, 18465, 135982, 202015, 109215, 1501, 164333, 71239, 79906,
    129828, 45659, 212142, 200729, 107047, 146830, 108556, 198868, 19700, 214379, 179492, 46637,
    129463, 173044, 18431, 118460, 18495, 40020, 9682, 108530, 9110, 118707, 91900, 129574, 2821,
    210734, 222659, 68621, 105932, 142357, 61003, 73804, 142135, 169475, 77232, 98018, 219189,
    217356, 179243, 86534, 45592, 26649, 3735, 61693, 79648, 80975, 140500, 97641, 183167, 200954,
    109286, 136663, 26755, 47584, 145569, 214440, 217107, 43970, 201914, 125774, 167888, 185200,
    102919, 222675, 239716, 35672, 157498, 20493, 142065, 47700, 114319, 2744, 78024, 1636,
    197976, 102380, 130173, 101050, 51554, 129533, 35326, 174314, 113312, 100184, 228187, 129597,
    65116, 201898, 79595, 151995, 97951, 155138, 127607, 201306, 81561, 200179, 102770, 61147,
    47458, 174568, 33829, 70909, 11225, 53820, 159125, 196894, 160096, 213285, 44011, 149444,
    122004, 125751, 173003, 122345, 102909, 96907, 70445, 100530, 125799, 11549, 150588, 67046,
    134803, 159170, 18810, 134630, 176302, 52370, 26309, 122153, 3566, 169078, 170653, 39314,
    19204, 195508, 52174, 150045, 183281, 134556, 197821, 32541, 69566, 92752, 96695, 96348,
    96716, 145597, 81956, 3838, 53925, 54493, 35550, 109009, 101833, 3431, 217388, 53012, 125353,
    85031, 35085, 200133, 28148, 190120, 61916, 4013, 90080, 185397, 200250, 86029, 2613, 40595,
    109529, 53480, 79822, 82319, 93206, 68867, 35442, 52789, 47024, 68153, 32592, 109388, 3853,
    106073, 125724, 20354, 54825, 118571, 27080, 54856, 214480, 232305, 138785, 185573, 125885,
    219344, 165204, 4446, 136385, 219372, 122439, 12664, 256162, 157633, 199119, 82944, 88536,
    109981, 12821, 23618, 207649, 209565, 83158, 148207, 156371, 142902, 254968, 210927, 222755,
    222793, 199184, 265143, 13280, 200346, 143113, 36612, 222803, 136020, 4897, 204345, 222854,
    190822, 227633, 5027, 190858, 192850, 55819, 231940, 222883, 131252, 213117, 233410, 202412,
    110582, 202417, 225934, 219668, 250545, 222927, 131416, 183600, 36840, 256274, 258254, 222970,
    186181, 143629, 186203, 186218, 198091, 216771, 252438, 113249, 255399, 30360, 163540, 14048,
    263089, 110816, 263597, 21244, 252500, 222976, 143798, 110853, 122917, 244650, 143844, 252024,
    196178, 239965, 32891, 211534, 239689, 143968, 223040, 163635, 223062, 219703, 208993, 67445,
    75300, 217168, 211591, 116973, 139387, 223103, 153357, 241284, 223136, 48544, 117015, 223180,
    81002, 120248, 144152, 202519, 104228, 226384, 111301, 177745, 191326, 186477, 63016, 168579,
    242531, 118958, 161494, 213801, 223203, 257979, 173353, 132270, 153608, 6060, 21535, 215364,
    212258, 200473, 171915, 111465, 173833, 221777, 200837]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [104681, 210843, 215823, 144430, 161595, 211877, 132562, 123787, 67662, 63206, 244729, 153756,
    223241, 126408, 135565, 230177, 202632, 262850, 189369, 189390, 250631, 63352, 15428, 75970,
    212278, 225019, 40822, 49243, 223285, 217005, 120308, 223299, 30637, 230928, 137325, 77793,
    105228, 230765, 223353, 220150, 202736, 262283, 15902, 231149, 241501, 156242, 220965, 262487,
    148918, 58091, 253812, 234317, 221203, 37980, 223729, 182888, 223423, 249357, 166806, 199958,
    85489, 133667, 261899, 259892, 41881, 237021, 183530, 218255, 16455, 238224, 197424, 182172,
    218908, 261038, 38178, 140128, 16587, 63670, 200033, 200057, 39719, 187167, 223498, 187672,
    133872, 218526, 91309, 50063, 187255, 145395, 38419, 133970, 58926, 172685, 41941, 67932,
    223525]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [30836, 33943, 72352, 16821, 30855, 95801, 6801, 137394, 91503, 167743, 67971, 42006, 77917,
    65827, 31221, 167189, 22789, 241, 42326, 70568, 65783, 31308, 25127, 59136, 220, 22444, 6894,
    22745, 17005, 127420, 44446, 38528, 187740, 50469, 63950, 17011, 25091, 17074, 150980, 163653,
    17048, 59258, 50493, 68439, 124882, 39821, 59394, 65015, 149226, 118230, 6939, 7148, 59353,
    59856, 70979, 44902, 113152, 43513, 120746, 8324, 17308, 124842, 60196, 91717, 86174, 115050,
    129418, 134077, 95979, 189715, 22752, 65875, 8087, 69147, 119958, 78725, 41218, 26381, 7471,
    91835, 983, 60322, 25938, 167292, 201956, 134121, 136328, 142097, 183674, 2321, 23409, 158550,
    137925, 68088, 17738, 1332, 7652, 22964, 51267, 17696, 97510, 7900, 149272, 119350, 18962,
    189218, 160391, 8739, 112863, 19686, 60973, 176479, 168045, 81546, 154653, 39028, 82400,
    92900, 137644, 183361, 2555, 201786, 31087, 38701, 23155, 19573, 80717, 7765, 45119, 17983,
    32076, 45033, 69018, 31359, 96409, 61288, 7671, 34349, 72907, 51083, 65386, 135959, 125231,
    78417, 66357, 8870, 46591, 127850, 138379, 45486, 78784, 24657, 121384, 99258, 151525, 179519,
    102710, 121393, 114506, 73426, 26662, 113917, 98792, 65497, 52716, 106710, 46918, 114564,
    68161, 149433, 69613, 218638, 98219, 190312, 208829, 61968, 129709, 125785, 200239, 121569,
    35164, 10522, 130113, 243726, 35654, 198844, 42106, 113061, 190156, 43861, 208840, 47259,
    4151, 242392, 116039, 148042, 140558, 210158, 239880, 130681, 88524, 130790, 4687, 199141,
    69797, 27171, 12954, 224207, 135143, 229628, 36354, 219480, 230878, 244132, 202292, 260643,
    232089, 85355, 199541, 15122, 224947, 195136, 201274, 107565, 144476, 153801, 29086, 225549,
    31127, 241374, 248941, 189438, 196378, 27657, 209271, 224291, 201518, 192053, 187130, 135793,
    239152, 124652]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [100714, 22266, 63832, 28507, 76873, 6823, 50283, 50339, 59280, 150480, 107655, 17141, 1105,
    8137, 189768, 95959, 923, 155726, 125055, 1521, 54530, 53411, 6967, 44363, 31912, 7170, 38588,
    42401, 1056, 43497, 175855, 28101, 120734, 51357, 73090, 53497, 102394, 19772, 142307, 109362,
    138249, 149909, 38306, 80657]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16805, 100714, 22329, 39829, 28507, 63832, 76873, 6823, 70315, 50283, 59303, 17420, 59280,
    44143, 167682, 107655, 50339, 146635, 31214, 40853, 95873, 923, 1521, 109362, 107147, 17141,
    43450, 86473, 43497, 69395, 120734, 170241, 19772, 160411, 138249, 13040, 190678, 154448]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16805, 100714, 22266, 63832, 76873, 167692, 50283, 189768, 1105, 168943, 183053, 72370, 41055,
    95873, 1782, 100153, 923, 175855, 194016, 73090, 11982, 54530, 155433, 40504, 29174, 51486,
    38588, 86473, 43497, 120734, 32005, 34452, 53497, 102394, 19724, 109362, 193272, 121512,
    122043, 127982, 185869, 149909, 215665, 38306]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [16805, 100714, 22212, 28507, 22329, 6823, 167692, 50628, 168943, 6967, 95873, 100153, 125055,
    68345, 1521, 54530, 138249, 155433, 40504, 146635, 40853, 41055, 29174, 43450, 38588, 86473,
    95911, 194016, 34427, 19772, 160411, 121512, 106001, 79851, 203638, 13040, 190678, 248859,
    139852]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [16805, 16821, 22280, 30855, 44143, 22329, 95801, 6801, 6823, 39821, 67971, 163653, 42006,
    167189, 31221, 241, 137394, 77917, 168888, 188287, 59136, 107147, 134063, 25149, 59303, 17074,
    63950, 31308, 187740, 17048, 28507, 50469, 17005, 17308, 6939, 40504, 59258, 150980, 91717,
    86174, 40853, 125108, 69395, 568, 59611, 68439, 162277, 8157, 22789, 38530, 39870, 24141,
    137751, 129418, 97551, 162271, 155688, 69147, 41218, 65875, 28012, 189798, 73050, 126874,
    95873, 43450, 91835, 112929, 97510, 201956, 134121, 142097, 80717, 68420, 17738, 1180, 95911,
    34484, 51083, 98918, 1521, 92048, 106720, 154653, 187934, 42714, 137644, 138249, 38701, 1196,
    32076, 69018, 7652, 34349, 50919, 528, 51267, 34427, 73253, 149272, 119350, 19004, 2055,
    114448, 9737, 45732, 112863, 127826, 78784, 179519, 160411, 42261, 82400, 130065, 173163,
    201786, 200239, 217457, 121079, 99726, 188879, 18193, 26371, 73108, 80777, 65386, 40003,
    73301, 162318, 140338, 18543, 81169, 38936, 66357, 138379, 45486, 121384, 74271, 67021, 68161,
    147697, 98219, 190312, 43729, 19410, 179566, 2555, 125785, 65528, 182479, 23137, 99510,
    113061, 65612, 47259, 203638, 202164, 88524, 169147, 162796, 12848, 199141, 69797, 142950,
    135143, 36354, 202292, 74874, 88820, 178725, 255069, 179591, 235350, 21190, 131537, 224085,
    93959, 162830, 244657, 157046, 200412, 262564, 235073, 154924, 101426, 37449, 123717, 123741,
    15122, 21540, 49134, 181815, 153801, 29086, 239753, 181914, 189438, 196378, 27657, 139852,
    160200, 201518, 161977, 255273, 200022, 124652, 16702]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [30836, 91503, 6894, 65827, 65783, 50283, 6979, 42326, 146635, 167682, 63832, 50339, 17420,
    59294, 44446, 107655, 50628, 113152, 8087, 22811, 59353, 8739, 22444, 193201, 22363, 72907,
    168045, 134839, 31214, 17183, 17983, 86473, 1056, 983, 7671, 22752, 120734, 120746, 17696,
    119551, 80872, 61518, 99258, 137925, 99685, 31087, 4687, 13040, 199541, 235485, 189677, 98647,
    154448, 239152]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [43, 59135, 23957, 50283, 187319, 22811, 221326, 6979, 136249, 155, 167682, 102048, 91503,
    16903, 193201, 393, 50339, 59294, 127126, 17183, 193219, 42326, 40620, 120746, 8195, 8324,
    20172, 45600, 76997, 64036, 118692, 120734, 8739, 217375, 42593, 113881, 134839, 143506,
    36852, 175656, 230115, 235485]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30836, 22212, 91503, 6894, 65827, 65783, 42326, 167692, 146635, 31903, 221322, 44446, 107654,
    59353, 65015, 189715, 8739, 59394, 60196, 72907, 40620, 8324, 168045, 99258, 393, 17983,
    38588, 7671, 22752, 120746, 8195, 125231, 78417, 8870, 176479, 61518, 92900, 137925, 243726,
    42106, 135099, 4687, 13040, 199541, 182724]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [30836, 43, 23957, 187319, 22811, 167692, 6894, 91503, 90672, 31195, 221326, 167183, 44446,
    193219, 146635, 31903, 193201, 25204, 40620, 8195, 8739, 20172, 393, 18214, 17722, 68412,
    17983, 38588, 18051, 26390, 217375, 213227, 168045, 11277, 3884, 99652, 134839, 121661, 23614,
    26965, 135099, 160673, 182724]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [30836, 22212, 72356, 16821, 100714, 39776, 95801, 91503, 146635, 22472, 65827, 42006, 31221,
    39821, 31903, 17298, 17011, 220, 25127, 6894, 25091, 187730, 59364, 65783, 120522, 34006,
    59353, 59394, 44446, 29140, 50493, 40504, 124973, 17005, 118230, 68439, 70979, 175797, 150980,
    41055, 115120, 34150, 44609, 8324, 184678, 60196, 41218, 68088, 38588, 41019, 59611, 68345,
    218945, 115054, 117553, 124986, 72961, 65015, 26381, 17983, 100153, 45100, 86174, 168943,
    194016, 149238, 7928, 34452, 69147, 95873, 51486, 44902, 45033, 51105, 156596, 167292, 183053,
    184695, 23155, 1031, 42401, 1332, 7652, 32005, 8336, 8749, 109555, 195358, 168045, 29174,
    43450, 882, 125108, 96409, 7671, 73108, 72907, 42426, 18962, 200149, 78417, 112875, 99428,
    182375, 176445, 38820, 8870, 176479, 121321, 207403, 198747, 34790, 32156, 160411, 69472,
    129540, 79007, 184283, 130042, 52820, 92900, 26264, 122320, 106001, 91461, 137925, 216281,
    121569, 82531, 99522, 121644, 190156, 54230, 93427, 74113, 155433, 141324, 60749, 18888,
    180759, 34543, 17730, 135959, 218656, 141854, 231307, 3671, 128912, 209322, 98007, 192383,
    23041, 219093, 155795, 154653, 114506, 113917, 46907, 46918, 175884, 79012, 195421, 146987,
    214748, 30097, 52874, 66228, 121512, 193631, 3956, 142220, 11982, 90106, 129709, 74056, 10480,
    214761, 195073, 152095, 243726, 122083, 183590, 11662, 42106, 176679, 46314, 43861, 127982,
    65612, 180041, 64655, 82807, 210158, 210934, 200265, 109842, 203638, 171037, 130765, 181189,
    36194, 130788, 245237, 217573, 142950, 250503, 219480, 143068, 152689, 232089, 131050, 223914,
    252600, 83542, 85355, 49000, 15122, 224947, 215798, 242558, 104752, 201274, 94798, 6398,
    199650, 31127, 126441, 248941, 124071, 76013, 111656, 221280, 43319, 27657, 128468, 257234,
    133349, 239569, 231608, 174922, 230297, 262732, 105458, 209271, 38063, 239705, 149000, 38306,
    187226]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16805, 22266, 6801, 30855, 44142, 167743, 167692, 241, 72370, 77907, 6939, 50469, 150465,
    137398, 59258, 163653, 183030, 124842, 78320, 189715, 17048, 95979, 63950, 22964, 119958,
    38528, 22444, 1782, 18261, 19686, 183674, 137644, 201786, 54530, 78725, 1159, 32076, 917,
    129258, 22752, 18072, 51083, 201956, 189218, 125231, 53497, 66357, 46591, 2321, 121393, 23502,
    109308, 68161, 193272, 66534, 208829, 190243, 224207, 244132, 83366, 260098, 151438, 132488,
    195136, 181754, 181815, 208321, 195000, 196378, 220052]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [16805, 22329, 6801, 67971, 30855, 59136, 167692, 6939, 59258, 31308, 137394, 77907, 241, 78320,
    50469, 71004, 22745, 124842, 17048, 189715, 59627, 163653, 126874, 38528, 95911, 119958,
    51083, 119350, 19686, 183674, 46591, 137644, 201786, 70568, 78725, 127420, 45119, 32076,
    97551, 22752, 51267, 120746, 97510, 201956, 189210, 125231, 112863, 66357, 2321, 68161,
    208829, 2555, 200239, 77480, 10823, 69797, 135997, 13040, 36354, 36423, 244132, 83366, 90494,
    181815, 29086, 196378]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22266, 27928, 22246, 16858, 44142, 167743, 193031, 126874, 170026, 149226, 178388, 189715,
    172792, 38528, 124842, 183030, 137398, 28393, 22444, 97551, 217309, 60059, 18072, 50690,
    28101, 184227, 183674, 218377, 184753, 149861, 179530, 208829, 90121, 62082, 51334, 1159,
    17722, 59992, 27971, 917, 137827, 129258, 22752, 18261, 1450, 9065, 53497, 96279, 137866,
    198353, 79952, 121393, 10033, 129690, 105904, 66946, 68161, 193272, 195173, 42388, 203741,
    86779, 64561, 53411, 82599, 77985, 138699, 150397, 204222, 257689, 135997, 83366, 260098,
    5001, 236157, 237951, 132488, 118984, 181754, 146145, 211999, 182857, 163085, 97407, 245533,
    208724]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [16805, 22246, 6801, 22329, 67971, 22363, 44142, 167692, 77907, 167743, 126874, 6939, 17048,
    137394, 50469, 183030, 78185, 172738, 39853, 170026, 917, 97551, 45082, 1159, 95911, 31453,
    19686, 121992, 78725, 80717, 17722, 129258, 18073, 51083, 18261, 26390, 97510, 189210, 53497,
    142097, 66357, 164533, 96279, 201786, 135997, 83366, 211052, 90494, 236157, 151438]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [30836, 16805, 22212, 44143, 30855, 95801, 22329, 6801, 137394, 91503, 67971, 42006, 77907,
    31221, 167692, 146635, 31308, 70568, 6939, 6894, 126874, 31903, 22363, 40504, 40853, 44446,
    17048, 44474, 107654, 59353, 17201, 150980, 169339, 59627, 50469, 39866, 129359, 68439,
    221322, 39853, 59611, 40620, 41218, 65962, 168943, 51083, 69147, 97551, 95911, 194016, 31963,
    95873, 51486, 17983, 218945, 84824, 42426, 167292, 97510, 8336, 119350, 119958, 882, 45033,
    7652, 72907, 201846, 142097, 64439, 18193, 43450, 17722, 43481, 38588, 1196, 125108, 84468,
    26390, 73253, 189210, 136808, 112863, 19686, 168045, 160411, 69472, 129540, 74271, 53793,
    47136, 99652, 217457, 26925, 121621, 71675, 23614, 155433, 80717, 98984, 7671, 73108, 84451,
    217375, 98007, 45486, 182271, 158993, 102710, 156618, 84585, 101225, 121992, 46298, 93284,
    200239, 112533, 10522, 243726, 28607, 11662, 91320, 10626, 47635, 121661, 46324, 47257, 77480,
    213017, 203638, 223609, 171037, 223625, 135099, 197038, 4687, 135997, 228299, 142950, 13040,
    262897, 190678, 152689, 202292, 200359, 223699, 90494, 111434, 221804, 255163, 144489, 181815,
    31127, 181861, 241374, 248941, 181914, 196378, 166739, 97414, 221983, 174961, 223791, 210710]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [100714, 16821, 187740, 28507, 65827, 39821, 163653, 65783, 63950, 241, 41055, 41019, 118230,
    17005, 65015, 38530, 60196, 158907, 59258, 59394, 22752, 125055, 8324, 59136, 68088, 68345,
    8223, 201956, 134121, 1521, 8739, 8870, 127850, 176479, 92900, 137644, 2555, 393, 17730,
    34349, 1180, 86174, 51267, 34427, 41380, 41207, 78417, 51770, 121384, 99258, 69613, 98219,
    85096, 106001, 137925, 201786, 74056, 35164, 175958, 42106, 113061, 190156, 43861, 65612,
    77990, 109842, 162796, 130790, 199141, 69797, 36354, 148232, 36423, 83542, 224947, 182724,
    29086, 225549, 245064, 27657, 97400]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22280, 16821, 187319, 6823, 39790, 74, 163653, 39821, 107147, 25149, 63950, 28507, 241, 168888,
    17005, 25261, 78185, 68412, 158899, 28012, 22789, 38530, 59258, 167169, 59136, 393, 45082,
    18214, 68420, 34349, 201956, 134121, 149272, 190023, 20172, 82400, 92900, 137644, 159832,
    22811, 8259, 1180, 25204, 18073, 34427, 41380, 129432, 138379, 121384, 85096, 149463, 121079,
    89944, 113061, 65612, 26965, 157679, 224053, 130790, 12848, 36254, 69797, 36354, 74874,
    154924, 182724, 153801, 29086, 228683, 255273, 200022, 210682, 222035]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [16821, 39776, 63917, 33634, 187730, 65827, 39821, 65783, 17298, 41055, 17005, 63852, 41019,
    118230, 78185, 72961, 158907, 59394, 65015, 18214, 68088, 31453, 8324, 18073, 172738, 68345,
    190023, 8739, 8870, 66812, 92900, 183590, 82531, 393, 45082, 29174, 86174, 103020, 117695,
    78417, 188331, 34790, 73922, 2456, 11439, 11982, 106001, 91461, 201786, 125785, 74056, 216281,
    175958, 42106, 127982, 65612, 157679, 135183, 74874, 83366, 224947, 215798, 212682, 115076,
    153801, 221280, 27657, 220250, 192142]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22280, 187319, 39790, 74, 6823, 33634, 22789, 50639, 72810, 168888, 40869, 17183, 86481,
    167169, 41055, 78185, 28012, 108850, 25149, 81342, 25261, 18214, 158907, 124959, 125055,
    68345, 203422, 38530, 393, 45082, 8259, 24308, 141202, 41019, 8324, 180247, 147571, 8870,
    34790, 92900, 66604, 22811, 68830, 167327, 34349, 1180, 25204, 18073, 41380, 141854, 190023,
    188331, 2266, 129432, 19330, 3470, 85096, 106001, 74056, 89944, 9569, 113061, 127982, 10823,
    235742, 157679, 220924, 167513, 153801, 250666, 228683, 38107, 192031, 255273, 222035]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [16805, 22280, 6823, 59134, 79442, 16873, 30855, 44143, 118208, 117533, 104, 77917, 22570,
    22789, 126874, 29355, 187319, 67971, 192219, 221322, 167189, 38530, 40504, 136249, 25149,
    196874, 255, 168888, 212463, 59271, 17074, 40234, 22654, 145452, 167183, 31308, 126794,
    102048, 89673, 22811, 17183, 393, 155, 120540, 59381, 107654, 22363, 22602, 17188, 59331,
    127126, 29383, 59503, 69032, 40254, 158899, 50751, 31994, 141202, 71028, 34051, 201856, 64036,
    118692, 22781, 86481, 65962, 568, 125055, 134141, 134121, 126836, 1196, 86197, 60290, 179180,
    95911, 187372, 155688, 194707, 64158, 60162, 60178, 68412, 167327, 141262, 28012, 118251,
    189798, 26390, 80777, 34349, 40620, 211160, 8259, 194016, 65883, 97976, 73088, 18904, 29485,
    119824, 17654, 28705, 97510, 68420, 43481, 902, 749, 78216, 18193, 91716, 97551, 18051, 25204,
    41346, 45145, 147571, 71041, 149272, 180247, 71239, 42215, 173044, 160415, 23084, 187934,
    122208, 38865, 79714, 73253, 108904, 38925, 184833, 81757, 197762, 119551, 113602, 213227,
    179860, 73782, 154637, 196921, 163746, 19192, 52160, 79595, 198211, 8956, 26126, 47331, 23471,
    114993, 159125, 43688, 74027, 74335, 211202, 19392, 209592, 201914, 30155, 4013, 24752,
    150588, 35634, 62072, 216340, 109529, 86814, 213073, 71723, 10823, 22922, 78401, 189912,
    19004, 1947, 185292, 2961, 151857, 113391, 154673, 9825, 19280, 107295, 79985, 219209, 176401,
    200110, 52612, 20097, 221370, 73825, 78975, 20172, 221402, 196892, 20258, 109388, 73993,
    93284, 43709, 26283, 35861, 209887, 218407, 103061, 198927, 65528, 114441, 115659, 134803,
    35626, 19481, 228192, 185049, 24474, 89944, 113949, 26925, 10597, 82519, 71675, 79493, 134835,
    188879, 77105, 47635, 23614, 62063, 169090, 251787, 97962, 47257, 141119, 52398, 2719, 73301,
    173714, 129861, 101050, 189929, 175927, 9737, 38936, 113312, 73804, 26106, 53596, 20121,
    119752, 3788, 28989, 34868, 125345, 179566, 185214, 220815, 138231, 20400, 113061, 26965,
    53480, 77990, 27008, 154798, 241236, 218688, 82667, 221439, 152183, 27041, 103124, 119242,
    254705, 54694, 54789, 169430, 154825, 165204, 203638, 251895, 185597, 177080, 254277, 150605,
    231194, 185669, 181231, 224053, 68702, 42810, 83057, 263415, 222360, 190615, 36309, 88624,
    185716, 235665, 142890, 221568, 72576, 142950, 254968, 195100, 55469, 110107, 36354, 259501,
    122597, 122612, 207723, 171203, 83240, 138906, 152691, 264139, 187470, 130998, 227624, 226354,
    255015, 221637, 32780, 13730, 147352, 20930, 141518, 171390, 222510, 222946, 158002, 197100,
    119782, 143687, 158051, 223105, 155583, 117015, 180406, 219724, 153406, 202527, 161407,
    100231, 221756, 126300, 6165, 123741, 221804, 219905, 221813, 153717, 132552, 94730, 63206,
    210057, 168232, 153756, 144476, 232836, 33095, 111561, 239753, 257263, 37701, 202690, 228683,
    15451, 239670, 186713, 212958, 27657, 221875, 233777, 83615, 186828, 160179, 221923, 57716,
    243127, 140904, 156534, 214128, 58157, 182888, 112000, 221983, 166830, 83920, 85534, 235810,
    200645, 192031, 219040, 255273, 214237, 24974, 172577, 89410, 209123, 133860, 172653, 223502,
    126681, 16663, 156346, 222076, 67932, 50258]
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -1, -2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [43, 64930, 23957, 6801, 25045, 22329, 225585, 17048, 78312, 6939, 184556, 137394, 64010,
    167682, 24997, 40853, 6979, 17216, 29213, 59303, 189642, 193201, 7096, 63950, 50469, 39870,
    24179, 188653, 78597, 179841, 101688, 201288, 34427, 193219, 65996, 18130, 73037, 120818,
    34501, 44808, 17769, 8115, 59258, 28507, 125108, 44527, 39853, 51267, 112929, 8195, 25633,
    107147, 95873, 43450, 7959, 69059, 184691, 119193, 1093, 72446, 50866, 91835, 18378, 23196,
    73108, 1180, 45268, 169339, 51083, 85686, 92326, 140390, 68809, 17722, 1302, 69018, 91862,
    528, 34484, 61341, 1521, 81169, 138325, 35326, 45927, 66191, 201898, 18599, 146703, 154653,
    179519, 86534, 84585, 77260, 46773, 66432, 11277, 42261, 121970, 92854, 42714, 173163, 87980,
    122153, 99744, 10737, 145743, 194260, 65612, 213017, 84799, 80717, 25389, 87414, 17624, 60314,
    69395, 189210, 119350, 118460, 41380, 125435, 115340, 69410, 76951, 129574, 25763, 23298,
    217375, 184900, 61003, 92180, 19204, 182271, 121384, 84858, 158993, 174682, 51622, 114372,
    46737, 212334, 9359, 167997, 190164, 185115, 188860, 9441, 107057, 35045, 3838, 119904, 3884,
    115613, 3471, 125751, 122345, 185353, 35672, 2613, 112438, 115803, 4391, 136385, 202164,
    162796, 222565, 160687, 148212, 55434, 83373, 222469, 5055, 47724, 251938, 106919, 74975,
    176427, 258281, 119607, 217817, 214317, 264221, 186181, 36979, 197112, 161292, 186309, 144144,
    226384, 154924, 37449, 215360, 196378, 197308, 218077, 189583, 262487, 160200, 126559, 58091,
    159723, 238193, 262377, 124631, 222336, 187255, 162252]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 44102, 16821, 68771, 95801, 39821, 16903, 50283, 17005, 59136, 31221, 188287, 31195, 50411,
    25596, 193570, 12092, 76997, 60039, 26371, 17738, 7646, 18006, 65386, 8999, 109215, 45732,
    142097, 34769, 129463, 20209, 32351, 142065, 219372, 169147, 220075]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [44102, 44114, 68771, 22682, 22702, 44190, 17266, 134063, 31414, 16903, 135892, 50905, 140317,
    28611, 124948, 41131, 86176, 7646, 210799, 127429, 19021, 8938, 22578, 61275, 60039, 24308,
    18365, 19584, 86342, 42070, 137751, 8999, 164390, 198769, 46599, 69266, 127474, 80914, 20209,
    35058, 92841, 86763, 147002, 157508, 169147, 177291, 254045, 154224, 218117]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 16821, 95801, 74, 6894, 42006, 59435, 146635, 187740, 31221, 38565, 17738, 72850, 222618,
    50919, 124948, 193570, 50411, 18006, 68439, 25596, 98920, 109215, 18214, 24308, 45008, 7646,
    50733, 210799, 78185, 1501, 129828, 198769, 200170, 45732, 142097, 129432, 129463, 32472,
    169535, 237272, 96907, 121661, 142065, 219372, 169147, 153178, 204827, 144409, 220075]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [44102, 23980, 16821, 44114, 68771, 74, 33536, 50940, 31195, 134063, 59455, 45080, 61275, 28611,
    112953, 193570, 22578, 41131, 86176, 7646, 18365, 19021, 8938, 24308, 45200, 137832, 18073,
    210799, 78185, 28475, 8999, 164390, 198769, 127474, 80914, 20209, 169535, 82087, 240472,
    153178, 154224]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 44102, 64930, 23980, 6801, 44114, 33536, 68771, 74, 97475, 25045, 134063, 64010, 40853,
    24997, 167692, 6945, 59455, 193201, 50940, 114173, 59303, 24358, 79744, 96100, 59258, 50354,
    50477, 39870, 179841, 28507, 188653, 169339, 203132, 193570, 155773, 184556, 22578, 61275,
    112953, 8115, 107147, 28561, 28611, 120818, 141798, 78597, 39853, 168416, 124851, 45080,
    72446, 23196, 137832, 1180, 96031, 44808, 20209, 41131, 86176, 45119, 1302, 25389, 18365,
    50866, 18382, 25444, 42070, 44527, 34484, 85686, 108557, 78932, 127474, 174682, 9441, 11277,
    42261, 3884, 99748, 53385, 32351, 145743, 46375, 84799, 25525, 28074, 24308, 69018, 178341,
    86342, 45268, 18429, 8999, 79877, 119350, 164390, 42546, 1521, 19021, 23298, 107257, 106655,
    60462, 45927, 46629, 109060, 158993, 154653, 114372, 73382, 80914, 77260, 9359, 179464, 53617,
    146530, 20185, 121970, 3838, 115613, 169535, 81278, 88000, 82087, 78377, 4391, 88548, 127033,
    5055, 106919, 161292, 67516, 189000, 6069, 215360, 254045, 208451, 154224, 49539, 222313,
    198188, 124631, 187255, 136528]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22266, 63950, 17266, 29213, 137394, 24179, 167128, 44190, 22682, 225585, 44582, 25578, 51083,
    34501, 17769, 8938, 78312, 17722, 19584, 91835, 121725, 81169, 46599, 69266, 84858, 46706,
    84585, 190164, 35045, 122153, 112438, 140390, 169147, 177291, 205847, 264221, 197112, 144144,
    80608, 262487]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [63950, 158445, 24040, 17266, 68784, 176249, 72829, 127370, 44168, 44190, 22682, 17420, 187721,
    34501, 45200, 7262, 128748, 170093, 25578, 193451, 69266, 8938, 78312, 59970, 19584, 84636,
    44590, 51226, 73750, 81169, 138379, 84858, 46706, 155346, 112438, 202164, 169147, 177291,
    205847, 144144, 123717, 80608, 262487, 208480, 253829]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63950, 24040, 29213, 200658, 22329, 44168, 28475, 170093, 34501, 78312, 225585, 7646, 51083,
    18214, 17722, 45200, 19584, 91835, 84636, 81169, 138379, 84858, 84585, 190164, 188860, 88256,
    112438, 140390, 177291, 139134, 197112, 246750, 262487]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [40760, 24040, 68784, 72664, 176249, 29213, 22329, 44190, 24054, 44168, 17420, 200658, 187721,
    7262, 28473, 170093, 7368, 25578, 167128, 59970, 45200, 19584, 44590, 22986, 51226, 42593,
    46706, 155346, 106073, 3656, 152729, 139134, 205847, 178793, 80608, 208480, 253829, 230281]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [6801, 39790, 74, 22329, 146635, 40853, 6894, 29370, 24993, 31195, 137394, 97496, 44446, 22578,
    167692, 149855, 59353, 24108, 29213, 22538, 188287, 76866, 7118, 189642, 18214, 72810, 50477,
    95873, 125108, 28475, 28669, 115146, 18382, 60314, 78185, 169339, 203132, 168943, 193570,
    101688, 8350, 41218, 50866, 70730, 17664, 44808, 43450, 69018, 50733, 65996, 32472, 25261,
    68809, 17722, 25389, 18236, 168416, 198273, 41152, 60462, 69480, 24308, 91862, 18073, 51083,
    128789, 119350, 118460, 201898, 19204, 158993, 84585, 212334, 185020, 167997, 52633, 86684,
    66432, 2613, 45200, 17624, 73108, 1180, 25633, 189878, 164282, 125169, 9110, 198769, 25763,
    151830, 213091, 19872, 222175, 53617, 192522, 46820, 170501, 149403, 188860, 74271, 121970,
    79070, 169535, 99652, 190124, 217410, 121612, 26309, 65305, 112438, 164901, 47700, 7646,
    45252, 91835, 19601, 41380, 190023, 42565, 129828, 200170, 23298, 204004, 140419, 68621,
    129432, 61003, 182271, 53579, 10914, 9359, 185115, 46149, 9978, 20185, 182326, 39060, 130330,
    135931, 3498, 157086, 217393, 3984, 85096, 195433, 187874, 163433, 157461, 167888, 185240,
    18810, 86029, 91320, 66604, 121661, 141127, 142065, 54608, 62136, 195623, 222182, 219263,
    62194, 130614, 157633, 165322, 217593, 215058, 169627, 160673, 83158, 138816, 222755, 219471,
    127033, 202337, 251938, 74975, 262500, 258281, 176519, 173252, 139134, 5343, 153178, 67516,
    222234, 111432, 150330, 100016, 144409, 222298, 132562, 186544, 262850, 189369, 194991,
    229577, 241374, 15428, 250666, 195026, 95195, 222313, 262487, 206192, 227944, 149048, 220232,
    222035, 124631, 133930, 206979, 222601]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [30836, 43, 16834, 23957, 64930, 16821, 25045, 184556, 225585, 91503, 17048, 59435, 31221,
    90672, 42006, 17216, 39853, 28507, 6939, 68439, 38565, 179841, 8195, 63950, 18006, 59611,
    98920, 17769, 34427, 117666, 109215, 85686, 92326, 194260, 28561, 60039, 188653, 30960, 23196,
    34484, 115340, 1501, 142097, 92180, 129463, 11277, 92854, 119904, 3471, 125751, 90080, 96907,
    35672, 140390, 4391, 219372, 233249, 23642, 222469, 154924, 57035, 182730, 220075, 187255,
    162252]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [44102, 43, 64930, 44114, 33536, 17048, 22698, 25045, 6939, 225585, 193201, 64010, 63950, 34501,
    18130, 201288, 34427, 28507, 86176, 141798, 78597, 28611, 188653, 39870, 125081, 84799, 28561,
    1093, 137832, 120818, 112953, 44527, 138379, 121384, 88256, 82087, 145743, 107147, 45080,
    23196, 86342, 45268, 179841, 164390, 85686, 164362, 198065, 45927, 45486, 51622, 114374,
    222405, 9441, 11277, 170580, 92854, 115613, 32351, 65612, 140390, 115803, 4391, 5055, 103962,
    197112, 263474, 126559, 187255, 136528]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [30836, 16834, 22212, 91503, 33536, 25045, 28378, 168357, 24049, 59435, 6939, 225585, 38565,
    40275, 150980, 40869, 17048, 50639, 125081, 84468, 39866, 203422, 68439, 8188, 64097, 17216,
    29392, 117666, 107147, 17152, 63950, 51486, 30960, 86342, 98920, 128752, 218656, 119362, 3470,
    175707, 45082, 28561, 28075, 80717, 27971, 112342, 160021, 84451, 18006, 59611, 45486, 97951,
    18640, 47346, 106740, 92921, 52979, 53012, 242802, 61916, 64531, 90080, 96907, 222675, 32367,
    140390, 206013, 157679, 36236, 181308, 202293, 153801, 178183, 38107, 162252, 255346]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [30836, 44118, 97475, 64930, 25026, 33536, 28378, 22212, 59180, 29460, 40869, 63950, 50639,
    22698, 40275, 39870, 150980, 64097, 201280, 17216, 16998, 28611, 28654, 101967, 203422, 8188,
    155773, 59962, 124849, 45268, 29394, 157214, 11442, 28074, 1093, 23196, 86342, 187721, 141086,
    98920, 65904, 164362, 32240, 168726, 3471, 175707, 107147, 86176, 41150, 87737, 164390, 84549,
    34673, 64457, 11822, 47346, 146530, 170580, 106073, 61175, 170756, 32646, 64531, 97689,
    100850, 19531, 239716, 127923, 82087, 145743, 147855, 4391, 157679, 233249, 222571, 36236,
    254903, 88677, 5055, 153801, 33315, 210650, 178183, 210682, 76738, 255346]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 44102, 28378, 6801, 44114, 97475, 74, 33536, 25026, 22329, 39838, 22578, 44168, 29213,
    22698, 50477, 167692, 6945, 51071, 39870, 125081, 112953, 141798, 28473, 187721, 169339,
    64097, 45080, 72446, 200658, 78597, 193201, 28611, 23196, 203132, 193570, 168416, 65904,
    18214, 7646, 18382, 137832, 127161, 8115, 28074, 86176, 1093, 28083, 157214, 44808, 52633,
    32351, 145743, 47659, 147855, 25525, 17722, 1302, 69018, 86342, 18073, 164390, 200170, 78932,
    154653, 81202, 178443, 222175, 53617, 146530, 9913, 170501, 188860, 106073, 169535, 82567,
    82087, 2613, 164901, 46375, 24308, 60210, 25389, 18236, 45200, 41239, 44527, 120890, 218603,
    164362, 42565, 198065, 217095, 23298, 125490, 217375, 69480, 32240, 114374, 53579, 80914,
    101674, 80003, 207119, 87814, 149403, 74271, 20185, 11277, 42261, 170580, 98358, 121970,
    182326, 92852, 115613, 10672, 65305, 54597, 54608, 195623, 209612, 204156, 4391, 256653,
    127033, 152729, 5055, 139134, 168536, 98062, 178793, 67516, 72107, 212638, 132958, 65742,
    205191, 63473, 49539, 240784, 95277, 126559, 230281]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [64930, 68771, 39790, 134063, 25045, 50940, 24997, 23980, 40853, 59258, 22986, 60314, 120818,
    41131, 18365, 1180, 61275, 25444, 96100, 85686, 68809, 50866, 45252, 42070, 102115, 127474,
    84585, 212334, 167997, 9441, 66432, 3838, 112438, 202337, 106919, 153178, 133198, 262487,
    232693, 124631, 59084]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [64930, 42313, 68771, 72664, 23980, 50940, 24997, 25045, 134063, 40853, 68784, 184556, 51226,
    59258, 22986, 76860, 59970, 155773, 24054, 59180, 61275, 41131, 70747, 25444, 1180, 39853,
    119798, 85686, 68809, 18365, 19584, 45252, 120818, 7262, 7368, 18429, 8999, 108557, 127474,
    212334, 88078, 162980, 3656, 27006, 205847, 140737, 213915, 196498, 232693, 59084]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [42313, 39790, 24993, 76860, 50940, 44446, 40853, 162927, 78185, 22986, 59180, 16998, 60314,
    155773, 64975, 17216, 7118, 41131, 41150, 101688, 32472, 68809, 70747, 50733, 50866, 119798,
    1891, 164338, 167997, 88078, 41218, 43450, 45252, 1180, 7368, 189810, 1811, 125169, 117799,
    204004, 84585, 10914, 212334, 46820, 20095, 3364, 211227, 71338, 62136, 177177, 153178,
    235605, 213915, 133198, 33313, 124631]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [42313, 68771, 39790, 24997, 25108, 76860, 24054, 72664, 50940, 23980, 25045, 68784, 134063,
    51226, 22682, 22986, 17216, 162927, 155773, 22483, 59180, 41131, 41150, 70747, 17994, 60314,
    7368, 119798, 1891, 41218, 38704, 61275, 45252, 25444, 68432, 136057, 18429, 1811, 141855,
    108557, 33791, 88078, 20095, 3656, 2624, 228250, 213915, 196498, 232693, 196859]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [22212, 118208, 59134, 79442, 63917, 126874, 137394, 146635, 31903, 179027, 126792, 41986,
    217309, 70691, 50415, 167743, 40254, 67992, 81342, 68830, 29140, 44472, 17201, 33634, 59353,
    7096, 95873, 18888, 183219, 164184, 45008, 51105, 27971, 7213, 84451, 100410, 84468, 72907,
    158907, 22635, 78295, 65350, 124973, 34049, 39866, 163670, 119016, 124959, 176592, 18382,
    59611, 84325, 68439, 218945, 51486, 18193, 101945, 24115, 87672, 120875, 50919, 34150, 7716,
    50705, 168943, 31861, 50733, 7326, 34136, 68345, 203422, 73088, 29227, 882, 45033, 81651,
    65962, 18073, 44574, 43450, 18314, 84520, 101975, 68088, 95998, 214727, 194016, 60098, 189778,
    17921, 176614, 113190, 107592, 1783, 51070, 28101, 51083, 115155, 211175, 18301, 108850, 8336,
    28669, 17638, 115050, 117561, 182991, 167292, 8324, 23239, 41019, 29632, 8248, 184849, 69413,
    119867, 188331, 71447, 185096, 218377, 85704, 184753, 149861, 46093, 121724, 108904, 189210,
    184463, 141854, 151127, 60389, 128912, 8870, 98007, 73328, 61003, 129443, 51813, 45943, 26547,
    168992, 198745, 152161, 198353, 158550, 160411, 69472, 45542, 9334, 32053, 145656, 61319,
    103020, 2719, 118777, 79891, 119362, 2748, 184469, 60374, 38669, 168017, 218361, 200162,
    212142, 2821, 107047, 169894, 182250, 174638, 38789, 164563, 142135, 140433, 66812, 97588,
    219189, 201298, 35023, 170485, 102710, 18640, 19901, 29816, 69526, 26609, 10002, 101174,
    79007, 35748, 69297, 11225, 183020, 20233, 11285, 184317, 108981, 54454, 30097, 38865, 71417,
    2807, 32203, 146830, 219141, 129597, 108038, 46017, 9825, 107295, 46795, 164710, 47346,
    114410, 9911, 167997, 176734, 82224, 81061, 46834, 221370, 53685, 11112, 140500, 117854,
    157443, 3185, 157298, 66894, 142368, 130034, 187440, 204079, 2417, 195421, 19330, 73922,
    170591, 99601, 28989, 167381, 115733, 121992, 26238, 92834, 146848, 68182, 9526, 122004,
    41546, 130102, 216281, 10480, 121569, 210805, 195073, 74093, 65269, 12033, 137936, 66604,
    32704, 109179, 121644, 155882, 3566, 157496, 46314, 169090, 82116, 81110, 20460, 206013,
    47257, 125863, 213017, 158523, 10854, 185020, 26110, 129944, 101107, 86684, 102757, 26150,
    46907, 80991, 35471, 96666, 101225, 115425, 125345, 35081, 11439, 40139, 164998, 10375,
    218403, 11982, 10431, 106001, 102919, 112533, 121052, 65528, 74056, 175958, 175973, 152095,
    60653, 121602, 9569, 26309, 10626, 79493, 122153, 93427, 74113, 155433, 74148, 32741, 101859,
    164674, 184495, 51716, 113602, 81784, 65249, 87879, 136663, 10194, 125714, 52979, 168726,
    173151, 122058, 125785, 106026, 28607, 176679, 129787, 12092, 134876, 217519, 103148, 91045,
    27058, 204099, 181051, 245177, 209620, 219263, 130388, 62194, 103241, 235846, 235719, 205835,
    217567, 242827, 109647, 197010, 227492, 12385, 109665, 214855, 109685, 219283, 264957, 246417,
    64632, 64655, 54856, 252279, 35951, 54917, 130578, 71802, 220376, 138749, 219338, 261105,
    148091, 12504, 138811, 103516, 219344, 203638, 219372, 251533, 224026, 165219, 130650, 200320,
    160538, 227582, 181191, 199135, 135099, 163485, 71899, 231390, 245237, 171124, 36236, 217573,
    195796, 152487, 215026, 169864, 225825, 244267, 118023, 83158, 245257, 194097, 91144, 228299,
    142950, 135183, 13100, 128094, 165429, 219471, 203875, 71957, 245281, 255709, 217648, 110176,
    158948, 171252, 248529, 251198, 217670, 62440, 151711, 110261, 148359, 127047, 171272, 85928,
    217727, 131050, 219552, 219573, 27252, 4987, 233332, 5001]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [86983, 202337, 116437, 251938, 140657, 262500, 230482, 139076, 237367, 178665, 177404, 216364,
    20924, 182591, 20952, 259752, 165655, 199251, 242311, 65679, 137084, 114745, 131205, 143356,
    181434, 131221, 114767, 222868, 216163, 143383, 264462, 212818, 257265, 110590, 213707, 55998,
    265707, 75174, 56010, 242475, 237787, 193882, 207833, 251761, 258120, 236548, 211419, 48251,
    143629, 219692, 234178, 30360, 48396, 202504, 155583, 75419, 128210, 222234, 80290, 201191,
    131889, 148484, 140850, 131999, 219795, 56814, 107488, 48820, 14860, 112680, 217936, 132137,
    150769, 260287, 232849, 226014, 213805, 178881, 14962, 248558, 157005, 219849, 37449, 215364,
    212258, 219862, 171915, 123665, 43210, 173833, 49091, 166303, 97196, 150215, 208232, 15186,
    98565, 166329, 212682, 117358, 108750, 230163, 123787, 97205, 15288, 243597, 169845, 215419,
    230177, 223255, 117416, 153801, 239751, 31127, 181861, 132759, 140879, 70091, 257405, 226930,
    72276, 212057, 117447, 126535, 57465, 156116, 6500, 250258, 263527, 139776, 220041, 210562,
    33181, 263448, 108665, 105093, 207284, 220108, 205997, 67738, 49479, 76107, 205219, 76112,
    85407, 188709, 160177, 101546, 172228, 161761, 87139, 133285, 159348, 105211, 238100, 182847,
    202736, 57967, 220170, 182857, 210589, 262929, 245709, 15902, 239569, 57996, 187622, 21758,
    166695, 166739, 180507, 23848, 232658, 199929, 133549, 220722, 237489, 262377, 135782, 16250,
    146274, 146294, 38063, 258754, 218224, 105564, 178132, 133667, 233147, 98739, 215727, 38107,
    237021, 178208, 219054, 200614, 223432, 21949, 192039, 218908, 21967, 245533, 220195, 126635,
    150267, 16516, 87286, 133771, 172577, 162048, 22017, 105650, 38279, 156303, 162136, 65763,
    223997, 187226, 162178, 196770, 58870, 145389, 50096, 63715, 255863, 220332, 162252, 167081,
    105787]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [30836, 16, 27928, 22246, 16858, 77901, 72356, 44142, 39821, 91503, 196866, 39776, 167160, 6894,
    24049, 25148, 28408, 97496, 44214, 225585, 117533, 29370, 40504, 192217, 59271, 170026, 22419,
    44446, 22363, 193031, 25091, 40768, 41114, 212463, 28034, 41055, 7087, 59364, 118307, 22654,
    59240, 7928, 150980, 17005, 119193, 182995, 149238, 25637, 51334, 45100, 169339, 120522,
    59458, 183030, 59992, 71028, 63956, 25596, 63852, 44609, 66060, 34452, 69147, 38588, 28612,
    70327, 69051, 18261, 32005, 201846, 29174, 60039, 173970, 96001, 22929, 100153, 7980, 34543,
    42401, 38726, 42426, 70979, 84858, 78216, 28075, 41218, 68809, 17722, 33751, 40994, 917,
    30960, 160021, 69111, 78385, 160006, 53497, 121384, 38565, 31359, 96409, 50876, 7671, 137827,
    120818, 96229, 18006, 117666, 86381, 183053, 19700, 100184, 8529, 164533, 134306, 108623,
    64439, 19204, 195358, 173755, 66387, 96427, 158993, 32156, 76964, 80904, 129540, 26702,
    179530, 53925, 92900, 122320, 39139, 96907, 185397, 93383, 62026, 108071, 216340, 20493,
    141324, 93121, 1159, 72912, 87414, 98160, 18050, 73253, 223882, 121149, 71387, 3671, 136808,
    164338, 8749, 99480, 147635, 172900, 68621, 170236, 65425, 52174, 168045, 155138, 127607,
    92339, 92365, 114506, 3735, 183289, 197821, 97641, 184283, 147648, 200954, 93206, 129649,
    96619, 176285, 179751, 175884, 79012, 74271, 242798, 46229, 106051, 81918, 53820, 79070,
    47136, 214748, 52874, 170534, 147003, 158931, 29272, 214440, 3431, 53012, 185183, 85031,
    44011, 190120, 19410, 173003, 115744, 222675, 243726, 108062, 164667, 82531, 12068, 211318,
    32367, 82599, 65612, 108085, 74606, 180041, 138699, 210934, 200265, 214480, 200287, 209937,
    110063, 83366, 221120, 265373, 4879, 223914, 252600, 83542, 5027, 236157, 219880, 184353,
    215798, 161595, 242558, 67662, 63168, 104752, 181754, 231532, 146145, 199650, 41787, 221865,
    221282, 182831, 262283, 221184, 189490, 220965, 231600, 163085, 234299, 95400, 105458, 249357,
    67866, 172471, 105606, 38251, 63670, 241383, 141059, 133811, 105673, 126652, 38306, 58926]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [17298, 220, 70618, 25045, 31221, 33954, 65814, 65827, 100714, 38528, 187730, 29349, 17011,
    38525, 59394, 134081, 589, 175263, 65015, 149855, 170176, 45082, 59552, 50760, 203947, 24566,
    41152, 172792, 61333, 138095, 28393, 124842, 28551, 23155, 188649, 112342, 1332, 118230,
    59514, 17769, 99023, 25656, 176479, 101724, 46335, 43861, 138294, 62082, 125385, 29772, 28451,
    79714, 18236, 17730, 91862, 78631, 129258, 247467, 73274, 1423, 129533, 38820, 125286, 26540,
    228187, 127853, 150045, 137866, 219093, 183536, 183244, 53719, 96307, 129690, 26755, 86750,
    145569, 193272, 43722, 26264, 26850, 179268, 42388, 137925, 125799, 214761, 203741, 64561,
    113067, 190156, 77985, 115801, 142065, 215084, 260098, 15122, 132488, 193994, 211999, 124071,
    76013, 256496, 111656, 135703, 231149, 189128, 186977, 97407, 58319, 231672, 208724]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [22329, 17298, 24993, 77907, 25045, 31221, 33954, 40853, 107654, 167692, 65827, 100714, 59394,
    70711, 31453, 175263, 7430, 187730, 50469, 149855, 38525, 78185, 29213, 45082, 18214, 7646,
    65066, 17664, 8378, 17769, 61333, 188649, 29485, 26390, 41152, 99023, 167888, 43861, 180759,
    18236, 38638, 91862, 7652, 86174, 129533, 38820, 228187, 219093, 217356, 121423, 84585, 96307,
    26755, 109126, 145569, 2456, 193272, 26264, 42388, 137925, 214761, 203741, 52370, 102611,
    232305, 231361, 222149, 90494, 15122, 236477, 27657, 135703, 231149, 189128, 253812, 97407,
    261899, 201932, 192142]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [63832, 17298, 63735, 70618, 63948, 33626, 65827, 16964, 589, 100714, 38528, 64159, 29349,
    187730, 70711, 167830, 25063, 64057, 134081, 28551, 45080, 38893, 115172, 59514, 106620,
    59552, 138095, 17176, 78725, 17322, 31994, 91854, 137820, 50760, 8188, 17769, 32430, 25656,
    125286, 176479, 43723, 26850, 159827, 46335, 122393, 138294, 125385, 29772, 180759, 23155,
    41150, 22836, 7471, 50556, 120754, 112342, 78631, 129258, 247467, 73274, 1423, 198545, 46532,
    1744, 228187, 174643, 19192, 150045, 101724, 183244, 47503, 26755, 109126, 92450, 47123, 2456,
    136917, 193272, 30137, 54011, 179268, 137925, 203741, 64561, 102611, 113067, 142065, 116232,
    74875, 15122, 181914, 76013, 111656, 226141, 124243, 124264, 151786, 231672, 189514, 208724]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [40415, 63735, 24993, 31414, 31221, 33626, 65827, 63948, 38528, 25045, 17322, 70711, 124849,
    25063, 167830, 59514, 65066, 45080, 38638, 115172, 78185, 8188, 41152, 217312, 18214, 31994,
    1196, 97976, 172792, 137801, 25656, 45864, 34999, 78712, 43723, 159827, 106458, 41150, 22836,
    141823, 50556, 120754, 112342, 247467, 73274, 1423, 78401, 180863, 198545, 174643, 65116,
    127853, 19192, 86750, 136917, 69606, 160097, 184065, 164820, 107804, 26850, 179268, 203741,
    102611, 86799, 138294, 29772, 62259, 109789, 215095, 74875, 90494, 97165, 75956, 212009,
    181914, 226141, 135703, 189128, 33385, 124185, 179352, 173565, 238654, 151786, 189514, 192142,
    160219]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30836, 6823, 72356, 24993, 28378, 77907, 24049, 33964, 39790, 91503, 117533, 40504, 167692,
    225585, 97496, 89673, 6894, 67971, 149853, 170026, 76862, 189685, 17188, 40869, 7118, 22363,
    70711, 59271, 63948, 189634, 59240, 22578, 59364, 78666, 201870, 87630, 192219, 44446, 101967,
    44609, 150980, 78185, 59536, 169339, 51334, 7646, 50639, 187756, 17216, 63852, 38588, 31453,
    91605, 7928, 17152, 29394, 63956, 1196, 25633, 45082, 28075, 18236, 33751, 30960, 60314,
    43941, 8188, 31994, 160021, 7239, 162772, 60129, 40961, 31963, 194472, 18214, 41150, 65066,
    193570, 64288, 26390, 201280, 97921, 34452, 218656, 18962, 121749, 41218, 120835, 38565, 7671,
    126823, 193451, 84447, 8642, 117666, 34790, 52556, 60178, 68809, 17722, 125108, 86481, 18006,
    41152, 73253, 40016, 190023, 127776, 136808, 45864, 8555, 134306, 168985, 19204, 46014,
    158993, 127607, 121423, 23084, 32472, 102735, 11365, 39139, 82580, 43481, 34543, 141823,
    120754, 113025, 71379, 60915, 60462, 150942, 222659, 19700, 68621, 209322, 164533, 96281,
    19192, 52174, 179165, 182271, 78712, 137577, 217356, 129540, 96475, 84585, 78052, 9978,
    188860, 117771, 200954, 46229, 53793, 106051, 39060, 160096, 74321, 107804, 3431, 43723,
    121512, 187863, 44011, 217393, 96907, 222675, 200250, 214760, 106788, 243726, 234114, 35672,
    38638, 87414, 175274, 117695, 125169, 19688, 155339, 196921, 64439, 168037, 81561, 11822,
    23471, 114506, 3731, 183167, 82319, 93206, 71495, 73893, 3239, 74271, 109126, 81918, 47136,
    214750, 136919, 32592, 68161, 73993, 147003, 29272, 46298, 99652, 113441, 85031, 208822,
    61912, 19410, 173003, 187874, 19453, 61205, 19518, 82496, 183590, 11662, 86029, 100552, 77105,
    121661, 23614, 211318, 32367, 102996, 165103, 134891, 222182, 12230, 74491, 220361, 199007,
    197647, 130498, 180041, 27080, 261224, 151310, 4446, 157633, 247805, 122499, 157679, 242905,
    246258, 4730, 260638, 148181, 152607, 83366, 211052, 220924, 223699, 106886, 233354, 139022,
    90494, 80396, 230073, 148525, 243939, 161595, 222298, 57074, 15341, 246090, 153927, 195026,
    37833, 217005, 257617, 64875, 235400, 155644, 76132, 220937, 135703, 162668, 221184, 220515,
    85972, 256724, 124243, 253838, 234299, 179924, 233111, 112145, 222008, 259892, 220985, 141059,
    201557, 16612, 192142, 263382, 50240]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [16, 187306, 77901, 27928, 44142, 22329, 25045, 33971, 6815, 28408, 184556, 29370, 31221, 40853,
    44214, 107654, 39821, 7087, 175263, 7430, 22654, 50469, 17048, 29174, 194707, 149238, 178388,
    25596, 41114, 41055, 212463, 7652, 42426, 17664, 61333, 29213, 97551, 73108, 18050, 120818,
    18261, 72929, 24347, 17769, 43970, 78216, 119193, 60039, 91862, 50876, 17624, 29485, 137827,
    34490, 84824, 66060, 117584, 201846, 223874, 164338, 71239, 8749, 129533, 2208, 183053, 99023,
    8529, 228187, 108623, 97951, 97641, 119752, 53820, 53012, 122320, 102909, 167888, 24771,
    10522, 18810, 82531, 43861, 65612, 93121, 20666, 190797, 262850, 199650, 181914, 221865,
    220052, 182831, 231600, 163085, 201932, 16579, 105673, 126652, 192199]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16805, 16, 77901, 44143, 22280, 22329, 25045, 97475, 6801, 74, 184556, 38530, 31221, 22789,
    187319, 24108, 22654, 17183, 107654, 31308, 40853, 22538, 167169, 221322, 17983, 29170,
    167260, 17664, 155773, 212463, 29213, 60039, 24308, 91862, 7652, 97551, 173703, 61333, 124849,
    29485, 73108, 69395, 24347, 137801, 31708, 129463, 184773, 22811, 17624, 119350, 118460,
    162296, 71239, 210734, 2266, 164921, 119752, 47100, 43970, 53012, 26283, 85096, 102909, 24771,
    89944, 121621, 113067, 47635, 109529, 167513, 238545, 197724, 262850, 100105, 178183]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 77901, 27928, 63735, 44142, 40415, 25045, 22789, 193031, 39821, 120522, 31221, 31414,
    33626, 7087, 29174, 41114, 41055, 44214, 50750, 149238, 124849, 28034, 60039, 25596, 117543,
    29596, 119193, 120818, 69395, 59514, 69051, 120389, 180863, 184773, 76964, 22654, 7980,
    137827, 66060, 18261, 117584, 160006, 9682, 164338, 8529, 84490, 26850, 159827, 78216, 28612,
    917, 96409, 50876, 18050, 69111, 42426, 72929, 201846, 137801, 73274, 223874, 41189, 129518,
    29234, 8749, 2208, 200911, 92365, 183289, 61693, 3179, 96619, 46939, 179751, 81956, 192442,
    184065, 122320, 190120, 185352, 115744, 159166, 113067, 108071, 93121, 29772, 74606, 62259,
    165296, 215095, 261382, 181754, 262850, 239795, 212009, 181914, 57939, 226141, 140996, 124185,
    179352, 172432, 16205, 133689, 63670, 105673, 126652, 38306, 85812]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [187306, 22278, 44143, 22329, 97475, 63735, 33536, 59180, 40415, 22789, 74, 44168, 70618, 6815,
    7003, 44214, 25075, 29170, 167169, 72384, 50750, 33613, 50432, 29460, 29596, 91862, 100741,
    29628, 184773, 84568, 187319, 167260, 17570, 24153, 173703, 180863, 92339, 44031, 159827,
    124849, 81322, 78208, 59992, 31351, 65055, 137827, 18050, 34349, 69395, 147521, 201957, 81757,
    207368, 29234, 164338, 38936, 2266, 45917, 32490, 10063, 46939, 179751, 81879, 192442, 52892,
    81995, 122320, 97689, 185352, 157368, 41327, 89944, 69385, 204183, 12615, 165296, 264404,
    229910, 160728, 138906, 150181, 88820, 5071, 239048, 132585, 182742, 238545, 191463, 238830,
    100105, 111748, 140996, 16205, 178183, 133844, 220319]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [167724, 27928, 77901, 16834, 22246, 16858, 72356, 63735, 63832, 44142, 39821, 39776, 22483,
    64950, 30925, 76862, 70618, 24049, 25148, 158450, 33626, 44214, 167830, 29370, 44364, 17247,
    170026, 41114, 16964, 193031, 7003, 41055, 17322, 50432, 78547, 70711, 59458, 22654, 17152,
    29460, 38528, 28034, 28473, 118307, 155314, 33708, 99324, 25633, 183030, 59598, 140288, 44609,
    31804, 119191, 195323, 187746, 182995, 59514, 63956, 100153, 168803, 30960, 31790, 187372,
    69087, 8028, 97976, 120522, 28612, 66060, 69051, 184245, 106397, 34452, 96001, 22836, 115172,
    137734, 167867, 18261, 32005, 8318, 247467, 187774, 40961, 45080, 29170, 28075, 167316, 38588,
    33751, 34543, 120754, 72912, 917, 96409, 137665, 65066, 164243, 8188, 189275, 180761, 60178,
    7959, 173980, 164262, 50556, 24153, 29528, 31359, 38726, 32422, 142099, 25656, 3015, 164591,
    158993, 92339, 92604, 19937, 68163, 214440, 26850, 60196, 22929, 41150, 59992, 112342, 18925,
    137827, 137820, 1423, 86381, 180863, 164338, 149322, 51986, 129872, 121270, 9174, 97996,
    121883, 8529, 170236, 127853, 180947, 108107, 19192, 217316, 173755, 19230, 84694, 101724,
    80904, 184818, 81197, 174509, 198822, 61621, 88073, 96528, 164728, 82266, 3731, 92682, 96619,
    30084, 47136, 2456, 174067, 128801, 136917, 69606, 54493, 160097, 213285, 164820, 43722,
    30137, 122320, 39139, 159827, 179268, 31994, 18050, 73274, 8657, 121149, 51947, 190023, 9065,
    78417, 84549, 198545, 200718, 164512, 92143, 173013, 51558, 151847, 183053, 52090, 174643,
    34999, 195358, 138109, 66387, 78712, 81561, 76964, 96475, 92365, 114399, 70388, 147896,
    130010, 77342, 179208, 183281, 53697, 3179, 93206, 47503, 136892, 35425, 176284, 179751,
    187960, 175884, 105966, 74271, 3770, 92450, 214750, 147419, 52874, 170534, 53925, 3853,
    211205, 3431, 54011, 185352, 248999, 115744, 96907, 222675, 82470, 203741, 159166, 108062,
    102944, 64561, 19518, 134630, 102611, 256634, 220660, 239857, 152254, 74606, 157605, 62259,
    193126, 210934, 262620, 106851, 82863, 109789, 200287, 116232, 209937, 110063, 218784, 99102,
    199286, 145961, 179591, 108352, 171493, 253441, 228405, 32842, 153178, 245750, 148525, 94298,
    139537, 132094, 118971, 236157, 100024, 75701, 236477, 166336, 57014, 260756, 104754, 181754,
    239795, 212009, 181914, 226141, 221184, 196638, 33385, 253285, 220528, 16038, 234299, 173565,
    97381, 58173, 182888, 50009, 238654, 265759, 235711, 105606, 250029, 151786, 133811, 105673,
    189514, 126652]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [30836, 16, 6894, 91503, 22363, 169339, 97496, 40768, 44446, 64057, 17005, 7087, 102108, 106620,
    50760, 180707, 98160, 134081, 7928, 34396, 84858, 25091, 17176, 70979, 53497, 19204, 200179,
    170409, 60749, 23155, 7471, 70327, 38893, 42401, 125108, 87414, 91854, 96229, 71028, 73253,
    78385, 78401, 60915, 125286, 134306, 64439, 38680, 170464, 105855, 79952, 129540, 211267,
    26755, 221402, 29272, 92900, 11442, 248989, 137925, 107361, 127713, 243726, 164667, 103292,
    221116, 200265, 15122, 161595, 231532, 105325, 249357, 30768, 63670, 231672, 38306]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [30836, 28378, 31414, 91503, 33964, 40768, 6894, 22363, 169339, 22578, 192219, 44446, 97496,
    7087, 106620, 189687, 16949, 180707, 134081, 7928, 34396, 78385, 84858, 41218, 182937, 70979,
    78401, 45864, 184773, 45530, 129540, 124849, 18214, 7471, 42401, 125108, 7671, 69395, 71028,
    113025, 73253, 117666, 1872, 60915, 45412, 65425, 134306, 84490, 159823, 192442, 29272, 74321,
    107804, 92900, 11442, 173003, 106458, 164667, 205818, 200265, 113115, 230073, 161595, 57074,
    183504, 76342, 249357, 231672, 38306]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [100714, 141097, 91503, 40768, 7026, 17176, 38559, 86139, 72873, 17497, 44442, 38522, 64057,
    141823, 96229, 70946, 29349, 25091, 7087, 65942, 18391, 16949, 180707, 87414, 98160, 141246,
    168927, 151017, 7928, 84858, 124849, 18026, 1045, 120789, 45135, 45191, 69395, 134081, 96138,
    70979, 78385, 78401, 164507, 184773, 73371, 170409, 90121, 59228, 86153, 25261, 7471, 38893,
    42401, 91807, 91854, 77965, 163684, 127551, 204004, 200911, 134306, 105855, 79952, 136760,
    125666, 92750, 26755, 253380, 3321, 52944, 107804, 11442, 248989, 157368, 164667, 89951,
    254669, 205818, 231335, 152466, 243503, 217807, 93779, 32870, 49150, 189009, 105325, 197684,
    111996, 90552, 30768, 231672, 38306]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [28378, 70303, 25036, 31414, 100714, 7026, 17176, 86139, 59503, 141823, 18391, 169339, 79685,
    44442, 69395, 141246, 70946, 106620, 97488, 16949, 180707, 391, 38704, 134081, 151119, 18123,
    84858, 124849, 65942, 1045, 18006, 182937, 91625, 70979, 34396, 78401, 45864, 164507, 184773,
    73371, 129540, 192442, 74335, 25261, 7471, 125108, 91807, 59681, 7671, 86481, 113025, 77965,
    163684, 1872, 34639, 163368, 45412, 60983, 134306, 64439, 125666, 42670, 115511, 82215,
    159823, 46214, 107804, 11442, 248989, 185224, 157368, 176949, 205818, 181094, 152466, 236028,
    235605, 183504, 197684, 76342, 30768, 38306]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [30836, 167724, 28378, 44142, 25036, 63735, 24993, 39776, 44168, 33964, 24049, 22789, 193031,
    33626, 25079, 97496, 70618, 7003, 31414, 65785, 40274, 16949, 40869, 59180, 167830, 44214,
    189687, 124849, 40423, 17322, 22363, 70711, 50432, 17188, 25261, 28034, 44364, 50750, 29170,
    51334, 192219, 44446, 182937, 169339, 7928, 29460, 120522, 50639, 40953, 7700, 117543, 17216,
    391, 45080, 31804, 164243, 31994, 23198, 29628, 51462, 8188, 170026, 41150, 70348, 59874,
    95844, 168415, 70747, 1045, 24153, 168803, 168818, 167260, 7671, 66019, 18006, 65066, 207073,
    117666, 180863, 217316, 60196, 1093, 59992, 141823, 18347, 125108, 31359, 91862, 7228, 68009,
    137827, 86481, 69395, 180745, 113025, 201846, 73274, 218656, 41189, 164293, 190023, 9065,
    164338, 8529, 164533, 19192, 92251, 84694, 78712, 184773, 92339, 107804, 101255, 93422, 7959,
    38638, 18925, 18050, 8657, 18488, 160327, 8749, 32422, 147635, 68621, 121002, 8555, 195508,
    195358, 155240, 101724, 92365, 26083, 114399, 235537, 78989, 77350, 54368, 46859, 115409,
    10063, 176284, 179751, 52747, 81879, 71274, 3239, 74271, 109126, 69606, 3431, 43723, 11365,
    20322, 11442, 122320, 216305, 185352, 100857, 102944, 18829, 60178, 43481, 129329, 120789,
    50556, 120754, 112342, 126823, 69126, 207368, 125183, 79582, 28745, 150942, 64439, 96281,
    81561, 84585, 81197, 11822, 23471, 70388, 96542, 140494, 82215, 32490, 175134, 92642, 3731,
    82300, 134570, 92682, 47503, 96619, 66917, 130277, 178369, 93238, 105966, 179534, 46229,
    214750, 136919, 192442, 170534, 160097, 184065, 74335, 164820, 214440, 187863, 113441, 208822,
    54011, 115744, 157368, 82470, 183592, 82667, 103169, 205818, 220361, 204183, 130457, 54789,
    152254, 199007, 197647, 180041, 262620, 141453, 106851, 82863, 190590, 88540, 165296, 142671,
    122499, 264404, 157679, 188065, 215095, 79189, 80327, 107483, 230073, 148525, 139537, 189631,
    118137, 5807, 204914, 254576, 249624, 161494, 260756, 132585, 182742, 254062, 63168, 263252,
    157061, 231533, 191463, 238830, 239795, 37743, 166454, 233718, 257617, 220422, 99196, 111748,
    158850, 205247, 218117, 154365, 226141, 158225, 140996, 172361, 166658, 76342, 124247, 124314,
    173565, 179924, 16205, 245824, 210628, 253652, 238654, 256584, 133689, 112145, 222008, 239784,
    105606, 133844, 16612, 58722, 126658]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [6823, 16834, 72356, 27928, 76862, 40504, 59458, 158450, 16964, 29370, 44609, 89673, 31790,
    6894, 195323, 40961, 22578, 41055, 41218, 28612, 235467, 17247, 38588, 30960, 160021, 187746,
    66060, 64329, 41152, 8318, 25633, 34452, 189634, 18214, 167316, 96409, 63956, 69051, 18261,
    81055, 78401, 160004, 84858, 158993, 76964, 107307, 26850, 96907, 22654, 17152, 28075, 33751,
    917, 25475, 201957, 1423, 183757, 78417, 136808, 23084, 117771, 26702, 3179, 93206, 86750,
    47136, 3853, 173003, 179268, 222675, 203741, 159166, 62169, 74606, 62259, 109789, 200287,
    109811, 39350, 116232, 185749, 161595, 57074, 181754, 107896, 212009, 220515, 220528, 50009,
    249357, 235711, 250029, 105673]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [6823, 187306, 72356, 22278, 44118, 33536, 74, 97475, 6815, 30855, 40504, 167169, 22578, 7646,
    59536, 6894, 16966, 201280, 17152, 486, 41218, 38704, 608, 22546, 194728, 40961, 31963, 81598,
    89673, 18236, 59681, 18261, 97921, 34415, 38936, 28075, 18214, 91673, 195323, 160004, 136808,
    158993, 68484, 26132, 187319, 65055, 78893, 41152, 29596, 34452, 201957, 84650, 162296, 60983,
    23084, 26703, 222675, 159166, 82496, 62169, 12615, 157633, 185749, 190770, 239048, 222298,
    57074, 107896, 156534, 180459, 135703, 220515, 85972, 231207, 249357, 203056, 58562]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [16834, 16858, 72356, 22246, 25148, 33536, 167209, 76862, 59458, 7026, 27928, 28440, 158450,
    29370, 44609, 16964, 486, 195323, 151119, 709, 40961, 89673, 31790, 66060, 64329, 8318,
    180707, 17247, 38726, 50573, 34452, 41055, 180761, 28612, 115172, 69051, 18261, 59904, 81055,
    78401, 170236, 164507, 68484, 76964, 68858, 107307, 22654, 17152, 28075, 65942, 33751, 96409,
    59681, 78893, 25475, 34396, 1423, 77965, 163684, 201138, 149322, 60983, 81546, 96166, 61061,
    115511, 164728, 20099, 53697, 26702, 175884, 66549, 82444, 179268, 203741, 159166, 62169,
    176949, 181094, 109789, 200287, 116232, 57014, 212009, 220830, 135703, 220515, 253285, 105458,
    231207, 237478, 50009, 58237, 235711, 133811, 105673]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [16805, 23980, 22278, 38489, 33536, 44118, 74, 6815, 28440, 167169, 7026, 167807, 194728, 16964,
    180761, 30855, 17247, 41218, 22546, 97921, 40544, 41055, 486, 38704, 84825, 105829, 40961,
    65055, 91673, 59904, 34415, 1423, 78401, 81598, 164507, 102306, 187319, 167316, 115172, 60314,
    69051, 201957, 1841, 201138, 162296, 60983, 68484, 125666, 26132, 179212, 46182, 42483, 92921,
    66549, 88181, 159166, 62169, 116232, 138817, 247358, 194923, 190770, 259217, 75951]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [30836, 24993, 22278, 6815, 22212, 187306, 28378, 39790, 30855, 33536, 74, 97475, 38489, 22789,
    97488, 187319, 127119, 17216, 167169, 126792, 188733, 59180, 149853, 25075, 40275, 167682,
    44442, 59353, 212459, 29213, 40234, 7118, 17255, 22538, 17188, 167164, 40869, 25261, 39866,
    87630, 25490, 197550, 91862, 158899, 661, 125055, 201856, 136057, 18347, 86481, 7716, 164184,
    68422, 34349, 18006, 69395, 41346, 120665, 211175, 65095, 8188, 7928, 81160, 65918, 73088,
    18214, 24308, 41150, 31986, 60314, 155773, 59922, 78800, 45008, 27971, 41152, 81598, 145656,
    7237, 178352, 162296, 19192, 217312, 184773, 69472, 117666, 38737, 40003, 125183, 117741,
    117799, 78024, 149306, 190023, 127776, 81717, 96281, 179165, 121724, 108906, 117695, 81757,
    207368, 213091, 106043, 73821, 34673, 45917, 168985, 53617, 20097, 155895, 19376, 164631,
    66571, 168726, 242802, 34881, 173117, 175707, 173003, 64531, 187874, 97689, 102575, 70458,
    89944, 209296, 29013, 109529, 150942, 120965, 19901, 26132, 9911, 52633, 192562, 164723, 9978,
    205560, 189606, 53668, 78975, 92642, 164951, 35748, 114420, 26703, 195531, 46939, 3239,
    164799, 96348, 11285, 81918, 35490, 66977, 192442, 10218, 39060, 9516, 217115, 217388, 99636,
    122058, 157461, 217420, 128853, 102944, 93422, 113067, 82567, 157496, 164901, 69385, 165089,
    71364, 32437, 8848, 192549, 175134, 26664, 54396, 96573, 115699, 200127, 130277, 163399,
    10144, 81879, 52789, 134783, 20225, 169507, 113412, 40099, 157335, 147003, 106073, 71582,
    130102, 138231, 47259, 27008, 217519, 115888, 220660, 235846, 217539, 204183, 217567, 54789,
    4355, 219344, 185597, 223609, 221508, 157633, 185632, 231076, 69734, 145808, 122499, 27130,
    36194, 235559, 36236, 177238, 217593, 217600, 148232, 165431, 169644, 255709, 236776, 217648,
    217670, 217681, 202293, 127025, 256387, 88820, 217775, 83542, 150667, 200463, 144253, 75473,
    205871, 211704, 239048, 231506, 163315, 228576, 242984, 118137, 56843, 217936, 239543, 75602,
    260287, 253239, 182716, 153556, 56986, 246067, 27526, 244506, 153608, 37541, 260756, 68522,
    218328, 182742, 153756, 250132, 191463, 255185, 246090, 200512, 202632, 111561, 153801,
    239753, 259217, 208384, 37743, 184131, 249803, 258636, 6496, 263448, 263474, 257617, 207284,
    189446, 205219, 111748, 101546, 262893, 57716, 33315, 219031, 133263, 220937, 140060, 161806,
    162647, 218140, 166629, 135703, 162668, 178965, 30726, 161856, 166739, 182036, 16188, 246140,
    105499, 245593, 111996, 218186, 70235, 199969, 222008, 223762, 178183, 174326, 218256, 40747,
    219063, 209095, 168336, 169875, 21967, 232005, 140128, 203056, 87286, 218277, 135801, 162121,
    158874, 95689, 133930, 22103, 167065, 124704, 218307, 154554, 255346, 196859]
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -1, -2) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [25026, 44143, 22329, 6823, 77907, 117533, 146635, 137394, 6894, 40504, 22363, 29460, 28175,
    221322, 59271, 22578, 17074, 78666, 126874, 16998, 17039, 17183, 124849, 7646, 50825, 22811,
    78208, 50733, 91673, 150980, 69126, 89673, 95873, 50639, 167260, 18382, 65962, 28494, 203422,
    137801, 41218, 28654, 169339, 51083, 193570, 86197, 18073, 78185, 28669, 97925, 147521, 59938,
    69210, 64036, 168943, 40620, 113025, 26390, 201280, 134121, 67971, 17722, 18236, 107592,
    60129, 17936, 213227, 121330, 198745, 158993, 23084, 60178, 60027, 31963, 167878, 197762,
    151127, 38936, 35023, 32053, 84585, 47346, 221362, 217393, 61912, 125108, 7671, 149272,
    218656, 182250, 2266, 164921, 164533, 92251, 46017, 96178, 19280, 11822, 167997, 176734,
    188860, 53793, 135931, 41546, 71675, 127923, 128892, 141127, 206013, 45082, 43481, 141854,
    137561, 18640, 9825, 107295, 11046, 157443, 82300, 35450, 204079, 47024, 74271, 42261, 86764,
    74321, 169535, 34868, 3470, 11422, 218403, 62014, 163433, 180980, 185200, 60653, 239716,
    134835, 77105, 2613, 26965, 4143, 218688, 130388, 109647, 197010, 199007, 251895, 232830,
    199135, 177177, 119442, 157679, 115059, 83158, 195100, 152607, 138906, 211052, 220924, 202337,
    107515, 75667, 188162, 222298, 157061, 210496, 186544, 15341, 261582, 83615, 95195, 166658,
    166695, 182888, 33458, 112123, 38107, 219054, 149048, 76738, 124631, 162899, 50258]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [16805, 44118, 16873, 24049, 40853, 118216, 91503, 31308, 68830, 70711, 120489, 101975, 17664,
    81342, 33634, 51334, 38565, 40961, 25149, 17152, 24108, 63948, 59331, 1196, 50866, 141202,
    172748, 51486, 41019, 59611, 59536, 28075, 68412, 71041, 30960, 7213, 188780, 129359, 194016,
    97510, 87737, 146433, 147571, 113391, 134306, 32472, 212334, 79070, 11365, 18888, 43450, 8259,
    69018, 160021, 68439, 108850, 119350, 119362, 136808, 71239, 61003, 142135, 79985, 219209,
    46820, 149403, 119752, 19330, 101225, 73922, 43970, 61175, 26283, 85096, 222675, 86029, 86814,
    53480, 219263, 235719, 157579, 203638, 242905, 207723, 265143, 62486, 194991, 250666, 100105,
    222313, 221983, 192031, 222035]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [16805, 44118, 16873, 40853, 118216, 31308, 78202, 44168, 50477, 255, 28012, 120489, 25149,
    168888, 72804, 17664, 76860, 101975, 38565, 81369, 157214, 31530, 97510, 59331, 28074, 134184,
    187721, 70747, 45200, 141202, 64097, 147571, 32472, 11442, 38704, 8259, 68412, 1196, 17994,
    69018, 23196, 188780, 203132, 64457, 215954, 212334, 61175, 86814, 71041, 167327, 25389,
    18051, 86342, 194016, 98920, 59962, 87737, 164338, 71239, 164362, 1755, 164466, 154653, 32240,
    53579, 80914, 219209, 149403, 119752, 20245, 74027, 170756, 65528, 64560, 86029, 82519, 11682,
    53480, 154798, 219263, 154825, 203638, 224053, 233249, 222571, 254903, 88677, 207717, 130998,
    62484, 189369, 228683, 213915, 210650, 192031, 222035, 230657]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [16805, 44118, 70618, 24049, 120489, 118216, 44168, 68830, 51334, 70711, 101975, 7003, 17152,
    81342, 33634, 63948, 51486, 183219, 100410, 84520, 50750, 29628, 194728, 31530, 38565, 24153,
    40961, 170026, 70747, 65055, 207061, 68439, 218953, 34452, 18888, 28075, 1093, 69018, 7213,
    41017, 59536, 31861, 194016, 164362, 8555, 142135, 46093, 11365, 38704, 43450, 18050, 214727,
    126823, 29632, 108850, 1811, 29234, 136808, 164338, 31722, 61003, 45943, 149403, 101225,
    179534, 46292, 164820, 107804, 61175, 113441, 222675, 41327, 86029, 26309, 82580, 219263,
    235719, 264404, 163019, 118023, 260638, 190770, 110261, 62484, 226930, 175732, 256113, 178208,
    237027]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [16805, 44118, 16873, 28440, 70618, 39838, 120489, 44168, 78202, 24071, 17247, 51332, 101975,
    141202, 7003, 33634, 51486, 72804, 44364, 68439, 145452, 76860, 86152, 81369, 187721, 59331,
    28074, 70747, 45200, 59695, 25444, 65055, 40934, 172748, 147571, 38704, 17994, 24153, 7213,
    23196, 41017, 188780, 203132, 29632, 34415, 8568, 61175, 11365, 118821, 18888, 68412, 1093,
    167327, 25389, 18051, 86342, 98920, 105829, 1811, 184849, 29234, 164390, 164338, 218361, 8555,
    61003, 142135, 206461, 32240, 164820, 107804, 3448, 11407, 64558, 11682, 145743, 99076,
    109957, 254903, 88677, 130998, 62484, 226930, 175732, 98652, 225430, 23863, 256113, 178208,
    192031, 222035, 218934, 85662, 230657]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [44102, 16805, 16873, 25026, 44118, 44143, 117533, 64975, 77917, 39838, 6823, 22329, 28440,
    25149, 78202, 22578, 59271, 255, 221322, 7003, 44168, 17074, 17247, 120489, 59331, 169339,
    76860, 7368, 187721, 22986, 67971, 28074, 81369, 40620, 251630, 145452, 22811, 72804, 89673,
    203132, 157214, 40760, 17183, 18236, 86197, 45200, 84636, 141202, 64036, 188770, 95911,
    193570, 189810, 29632, 134121, 34415, 78216, 7646, 137832, 96031, 120890, 164338, 81728,
    42215, 45080, 38704, 70747, 25389, 50733, 18051, 91673, 29687, 244155, 121802, 147571, 45765,
    91913, 164466, 64457, 32240, 19280, 9381, 81225, 86028, 47219, 86814, 4143, 10823, 8259,
    68412, 167327, 1196, 17994, 18382, 23196, 86342, 18073, 1811, 167878, 164390, 197762, 213227,
    179860, 92072, 8568, 197796, 163746, 154653, 9825, 80914, 11822, 88078, 54344, 170501, 114995,
    20185, 121980, 74027, 211202, 3408, 169535, 64558, 64560, 10597, 71338, 226462, 145743, 47659,
    26973, 141127, 205583, 157551, 183085, 165273, 138906, 253198, 62484, 189369, 243614, 262258,
    225430, 95042, 213915, 95195, 95290, 68545, 210650, 234347, 50258]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [118208, 6945, 50477, 29460, 40504, 31308, 124849, 200658, 247342, 203422, 24071, 64097, 32472,
    60178, 118430, 45268, 78185, 168943, 121330, 23084, 187934, 167997, 221370, 25525, 69018,
    194016, 158993, 84585, 53579, 212334, 74271, 82470, 65528, 4391, 199135, 152729, 228683,
    95277, 16663, 124631]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 118208, 6835, 68769, 6945, 50477, 106, 40504, 29460, 25570, 25108, 200658, 50940, 64097,
    31308, 24071, 7177, 68432, 121330, 24054, 7023, 72664, 25525, 28611, 206461, 53579, 33791,
    71485, 221370, 74271, 32351, 109190, 228250, 4391, 152729]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [24054, 29460, 17039, 7861, 127387, 51332, 22546, 203422, 168943, 137801, 65055, 78185, 124849,
    44364, 24071, 60178, 45268, 65962, 28661, 105829, 201280, 17936, 121330, 206461, 167997,
    221362, 12068, 86152, 24153, 125108, 118430, 59695, 25444, 86225, 109047, 184849, 69441,
    84585, 71485, 47024, 101225, 82470, 11682, 77480, 109188, 221489, 165280, 199135, 109953,
    220924, 260314, 111621, 100678, 23863, 218934, 244792]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [6835, 68769, 25108, 50469, 25578, 7861, 24054, 29460, 200658, 247342, 203422, 78185, 22546,
    127387, 68432, 64097, 7177, 107035, 105829, 8290, 115220, 121330, 206461, 33791, 12068, 29767,
    44364, 72664, 24071, 25525, 118430, 25444, 45268, 69441, 163722, 68484, 53579, 71485, 120101,
    82470, 11682, 109188, 155156, 100678, 231038]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [16805, 25036, 44118, 63735, 6823, 70618, 146635, 120489, 6894, 137394, 44168, 16998, 225585,
    44426, 29460, 17247, 40431, 22363, 7003, 33634, 486, 70711, 44364, 38548, 17183, 18888, 81369,
    50825, 17039, 51332, 168943, 31861, 65962, 50639, 63948, 101975, 183219, 38704, 608, 169339,
    81661, 50750, 28669, 91673, 78185, 22546, 134121, 1093, 89701, 113025, 194728, 69126, 31963,
    34415, 151594, 167260, 70747, 23198, 18050, 60027, 84825, 26390, 120890, 244155, 164293,
    32053, 124849, 59681, 7671, 18382, 7213, 41017, 18073, 203422, 29632, 105829, 8657, 40016,
    34949, 84650, 102486, 164338, 198745, 25807, 11442, 24153, 25444, 65055, 78893, 126823, 60129,
    137801, 1841, 218361, 164362, 164533, 60983, 8555, 142135, 102306, 102735, 142146, 167997,
    176734, 77350, 46182, 120433, 179534, 136941, 102875, 11365, 185172, 122004, 173151, 101728,
    62014, 41546, 64560, 26965, 141127, 45080, 120835, 43481, 125108, 1811, 103020, 184849, 18488,
    141854, 159771, 182362, 46031, 68484, 160415, 46093, 96475, 9825, 11822, 29839, 65249, 32490,
    47024, 101225, 10164, 73922, 20245, 190267, 164969, 136917, 10194, 86764, 74335, 87923, 46292,
    164820, 3408, 107804, 113441, 218403, 11982, 217472, 41327, 230855, 11711, 12068, 226462,
    145743, 212807, 99076, 12238, 205835, 130457, 165139, 197010, 109980, 264404, 27137, 157679,
    163019, 69796, 169600, 225825, 180580, 159906, 55444, 122659, 110261, 138973, 90494, 226930,
    49207, 175732, 98652, 146907, 33277, 15796, 254621, 23863, 218881, 38107, 95606, 178208,
    219054, 166874, 58562, 133844, 255297]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [167724, 118216, 22329, 22578, 17152, 25428, 50432, 51486, 164243, 214727, 97925, 40961, 18236,
    86197, 7646, 207061, 84520, 89673, 43450, 31804, 194016, 201280, 73274, 170485, 65785, 81342,
    95873, 17994, 18925, 51083, 52509, 107295, 190299, 216305, 965, 68009, 137827, 100410, 8642,
    60374, 151127, 8709, 84690, 35023, 23084, 188860, 68161, 29272, 184065, 169535, 180980,
    102919, 28607, 26309, 219263, 85174, 109647, 199007, 135099, 103575, 218857, 186544, 233718]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [39838, 76860, 64975, 22329, 28440, 22578, 221322, 59331, 59271, 145452, 78202, 25428, 22698,
    51486, 7646, 187721, 24071, 183025, 18236, 86197, 118430, 86225, 78216, 68412, 45268, 72804,
    7861, 2787, 167327, 17994, 64036, 134196, 52509, 3448, 217393, 134835, 54230, 109188, 89673,
    86152, 50733, 201280, 151127, 206461, 96178, 184288, 169535, 11407, 11422, 96926, 254903,
    181288, 252471, 83158, 103575, 88677, 165528, 138906, 167513, 210496, 148911, 149048]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [167724, 23980, 24000, 28175, 28440, 16966, 193031, 50432, 51486, 28515, 176592, 164241, 44957,
    17994, 214727, 45268, 31804, 84520, 207073, 169467, 98760, 40544, 65785, 81342, 95873, 60196,
    137827, 169980, 201846, 34618, 73274, 164313, 8709, 164505, 216305, 965, 168818, 68009, 50883,
    100410, 51083, 151127, 97583, 155240, 206461, 170485, 92365, 107295, 190299, 120014, 170591,
    102919, 100857, 219263, 199007, 186544, 87139, 253652, 58722]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [6785]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [16805, 23980, 25026, 44118, 63735, 6823, 24054, 39838, 22329, 76860, 28440, 44168, 40760,
    40431, 120489, 7003, 29460, 17247, 78202, 44426, 59271, 89665, 44364, 24071, 145452, 17183,
    18888, 187721, 203422, 86152, 107035, 69032, 127387, 17039, 28074, 91673, 7368, 69126, 78216,
    51332, 25428, 84636, 134196, 221322, 38704, 45200, 118430, 45268, 72804, 22986, 45080, 183025,
    167327, 64036, 28661, 124849, 70747, 86197, 23196, 18073, 78185, 86225, 194728, 134121, 34415,
    120890, 69441, 42252, 34122, 60178, 18051, 129359, 96031, 84825, 29632, 244155, 164338, 45765,
    91913, 102316, 68412, 167260, 59992, 17994, 24153, 125108, 65055, 60027, 22546, 89701, 44749,
    34949, 8555, 52509, 68484, 96178, 25807, 32240, 142146, 101225, 46292, 101833, 102875, 3448,
    172989, 11365, 185172, 11442, 122004, 93302, 53123, 26867, 90114, 11664, 71338, 134835, 11682,
    12068, 99076, 10823, 71119, 1093, 25444, 50883, 29687, 860, 105829, 51204, 1811, 141854,
    164433, 164466, 206461, 11822, 88078, 71485, 29839, 170501, 120014, 32289, 77350, 46182,
    47024, 179534, 79040, 86764, 114593, 11407, 187894, 11487, 82470, 118821, 122153, 226462,
    96926, 77480, 109188, 27066, 205835, 243303, 221489, 42787, 109957, 142848, 254957, 90391,
    55444, 88677, 135151, 167513, 85354, 90494, 230911, 149547, 33103, 107019, 260314, 213915,
    148911, 23863, 37996, 38212, 228795, 58562, 234347, 231038, 43383, 187220, 260077, 151515]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [25108, 44143, 68769, 22363, 18382, 59331, 17074, 41017, 168943, 59938, 22578, 28654, 113025,
    7946, 64457, 22811, 1196, 7646, 50733, 169339, 26390, 59918, 137801, 19280, 217393, 62014,
    47219, 183219, 25389, 608, 25938, 98920, 31963, 184849, 213227, 8568, 163722, 9825, 9381,
    163433, 26292, 41546, 12562, 254621, 248372, 38107, 38358, 244792]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [44102, 44143, 6835, 68769, 25108, 50469, 25149, 59331, 17074, 66270, 22578, 72664, 22811,
    247342, 188770, 203132, 168943, 59918, 64457, 151742, 19280, 47219, 67971, 7177, 25389, 1196,
    7646, 50735, 141202, 200658, 163722, 9825, 9381, 33791, 29767, 38358]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [6785]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [6785]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,7,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,5,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,7,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,5,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,3,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,3,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,1,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,3,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,1,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,1,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,7,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,5,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,7,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,5,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,3,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,3,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,1,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,3,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,1,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,1,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-1,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-3,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-1,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-3,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-1,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-5,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-7,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-5,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-7,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-3,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-1,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-3,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-1,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-3,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-1,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-5,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-7,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-5,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-7,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-3,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,7,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,5,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,7,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,5,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,3,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,3,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,1,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,3,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,1,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,1,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,7,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,5,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,7,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,5,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,3,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,3,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,1,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,3,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,1,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,1,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-1,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-3,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-1,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-3,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-1,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-5,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-7,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-5,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-7,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-3,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,-1,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,-3,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,-1,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,-3,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-1,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,-5,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (4,1,2) (-5,-7,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,-5,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (4,1,2) (-7,-7,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-3,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,1,2) (0,0,-1) (1,1,0) R09.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (4,1,2) (0,0,-1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo2.R09.NegZ
