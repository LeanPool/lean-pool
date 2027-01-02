/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R02Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R02.PosY
/-- Packed bitset 0 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask0 : Nat := sunMask% [
  "77f77f6fe66f6ee6ffffffff66ef6ff6f66f66ee6f6ef7ffffffffeefeefffe66f66e66ff6e66f7fe66f66",
  "ee6f76e66f66ff6f6fe66f6eee6f66e66f7ef67f6f545f66e6ffffffff010f5ffff05f444fff48f0ffffff",
  "ffca9fdfef447f04005fffffff8f88df00885f1f405f04ff5f6f227f04f25f00005fffffff6f64cfccdcff",
  "5d555f446f4ff4f44f64444f55f5ffffffffcedccfefeeeff454cff5444fcf644g14/4ff4f4f444ff446ff",
  "c4444fefffefefcdcfcfcdffdfdddf8f8fcffff9cfffcdcfcff9ffffffffcf99cfefffeg13/8f8fcf8f89c",
  "f9f89cf8fffcfffabef9f8bcfcf8fcf77f77f7ff77f55d7ff5dd55f199f5fffffff55d55g14/b9fdfdfd55",
  "f1191dff9dddf1f915f119f5ff1b15f91ffdfdf99df33bf7f11915f77f7ff6f645f5fc4ffffffff824f5ff",
  "4f85f44445g19/cf445f000f5ff00f5fff205f10085f10005f00ff5fff005f00435fffffff66f66f6ff66f",
  "66f6ff5df75ff0ff4ff0f24f44f64f01f2ffffffffefffcfcffe4f44f74ff8fbcf4ff64f00fa4f10f24f22",
  "ffef4ff64f88facf00f24ffff77ffff55fddfdffddf5fffffffff1f15ffff77fd1f9ffffffffdff9dfdff5",
  "5fd7f55ff1ff5fdff15f95f95ff7f77ff9ffdfdff17fbff37f91f17f66fe6fff444fcfccff5f555f040f4f",
  "f1f95f44444f46f4ffffffffcb98cfff5f5f00404ff3115f0f004f00084f10006f02ff6fcf004f22226f11",
  "11dffff66fff444f6fc4fffff77f2f0f4fffff4f6f444f6ff0ffffffffefdecfef444f2f00cfff337f2f10",
  "4f2f094f3f004f6fff5f6f004f6f4f4fff024ffff77ffff44ff4f4fffdff5ff0fffff1f15ff4f46ff2f2ff",
  "fffffffefccffff44ff0f84ff8f04ffff1dff2fa6ff0f04ff8ffcffff44ff0f24ff8f84f76f6ef6f66ef66",
  "e7ff7ff7ff2f2feff2f2efffffff22f2g10/baffef66ef2262efff22ef2f32ef222eefbaaaef22ffef6f66",
  "ef2332ef2a22efffffff6f456f46c4ff5f575f060f6ff6f04ff6464f02f0ffffffffea9fcfcf644f02024f",
  "fa88ffff024f564cff9600ff1fffff4f00ff06024f02204ff6f6ef6f445f64c6ff5d555f515fdff0f04f64",
  "444f40f2ffffffffeabaefcf646f40004ff4544f4f0f4f5539dff0004fd9ffdfcf88cf62236f4000cf66f6",
  "ffff44ff44d4ff5d55ff811ffff0f0ff444cff00f0ffffffffebbaffcfcfff0220fff880ff0f00ff0018ff",
  "9a88ff08ffff6f22ff00f3ff0804ffeefeffef4f4fc4c4ff5d555f000f4ff4f44f57555f66f6g14/ef666f",
  "13555ff2044f0f044fffffff5444cf11ff5fcf8dff000f6f19157fffffff6f666f77f7ff7f77ff222f6ff2",
  "f26f66f66f2ff2ffffffffeabaefef666fa2226ff2226fffffff326eff32226faaffef6f226f22ff6faaaa",
  "ef66f66f6f6e4f44c4ff5f775f111f5ff0f44f44644f00f4ffffffffca9ccfcf444f81044ff0ff4f0f074f",
  "000f4ff8044f0fffff5f1f5f11175f8044ffffffff6ffc5f44f4fffdf55f00fffff2f04fccfcdf01f0g14/",
  "cffccf21f2cffff14f1fff4f00f8cf10f04f10ff5f4ff44f54f6fff8f04f66f6efff445g13/115ffff5f15",
  "f44465f08g16/cf456f00004ff4004f0fff4f20086f1800ff44ff4fffffff44464f11117g122/7f77f6fff",
  "4f55f5ff5ff55f44ff6ffff45fccfccfc4f4ffffffffcefccfcff44fc4f44ff7f55f6ff44f64fc6ff5f55f",
  "46ff4f4ff44f44f66f44f4cf66ff6f7f555f46c4ff5f755ffffffff2f04f4e4f4g13/cb98cfffcf4fcedcc",
  "ff2484f0f204f1319ff12006f46ff6f4f444fcaabcf8a8feg13/54c4ffff55ff898ffff0f1ff44f4ff2ff2",
  "ffffffffcadaffcf44ff2002fff200ffaf22ff0008ff3222fff0ffffcff0ff1112ff8000ff66ff6fffffff",
  "75dffffd555f702f4ff0f04fffffff60f1ffffffffeaf8cfef444f6f004ff0f04fffffff622a6ff0004fff",
  "ffffff004f6446ff60104f66f6ffffffff66f6fffdf7ff00fffff2f2ff44f4ff01f0ffffffffcaf8fffff4",
  "ff00fffff0f0ff0ff0ff10f8ff55f4fff0ffff4ff0ff00f3ff00f1ffeff66f7f555fffffff5dd75f105f4f",
  "f4f44f445c5f51f5ffffffffcb9ccfcf544ffffffff016df1f155f081c4f111c4f00ff4f6f14cf08164f44",
  "544f66f6ef6f666f66f6ffffffffa22f6ff2f26f6ef76f62f6ffffffffeabaefef666ff2266ff2226fffff",
  "ff222a6f363affaaffefff226fa2226faaaaeffff66fefcfcf4fd4ff5f555g10/4ff4f44ff4ff4ffffffff",
  "cffccfdf755f5ff65fff4c6f6f6f4fcfcfcf5f464fffffff4fc44fefeeef4ff44fffffffff557fccccffdd",
  "fddf8c8fcff6f84f44445f04g10/ee9fcfffffff041fffff004fff004f04494f1624cf26ff6ffff04f2f26",
  "6f9c88cf"]

/-- Packed bitset 1 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask1 : Nat := sunMask% [
  "77f77f6fe66f66e6ffffffff66ef6ff6f66f66e66f66f7ffffffffeefeefefe66f66e66ff6e66f6fe66f66",
  "ee6f76e66f66ff6f6fe66f66e66f66e66f66f67f6f445f66e6ffffffff000f5ffff05f444fff00f0ffffff",
  "ffca9fdfcf445f00005fffffff8f88df00085f1f005f00ff5f6f227f00f25f00005fffffff6f444fccccff",
  "5d555f444f4ff4f44f44444f55f5ffffffffcedccfefeeeff4544ff4444f4f444g14/4ff4f4f444ff446ff",
  "44444fefffefefcdcfcfcdffdfdddf8f8fcffff9cfffcdcf8ff9ffffffffcf99cfefffeg13/8f8fcf8f89c",
  "f9f89cf8fffcfefabef8f8bcf8f8fcf77f77f7ff55f55d5ff5dd55f119f5fffffff55d55g13/db9fdfdfd5",
  "5f11915ff999df1f915f119f5ff1915f11ff5fdf99df33bf7f11915f77f77f6f445f4fc4ffffffff000f5f",
  "f0f05f44445g19/cf445f000f5ff00f5fff005f00085f10005f00ff5fff005f00035fffffff66f66f6ff64",
  "f66f6ff5df75ff0ff4ff0f24f44f64f00f2ffffffffceffcfcff64f44f74ff8fbcf4ff64f00fa4f10f24f2",
  "2ff6f4ff24f88facf00f24ffff77ffff55fddfdffddf5fffffffff1f15ffff77f91f1ffffffffdbf9dfdff",
  "55fd5f55ff1ff5f9ff15f91f95ff7f77ff9ffdfdff15fbff37f91f15f66f66fff444fcfccff5f555f000f4",
  "ff1f15f44444f44f4ffffffffca98cfff5f5f00004ff1115f0f004f00084f10004f00ff4f4f004f22226f1",
  "1115ffff66fff444f6fc4ffff777f2f0f4fffff4f6f444f2ff0ffffffffefdccfef444f2f004fff337f2f1",
  "04f2f094f3f004f6fff5f6f004f6f4f4fff004ffff77ffff44ff4f4fffdff5ff0fffff1f15ff4f44ff2f2f",
  "ffffffffefccffff44ff0f04ff0f04ffff15ff2fa6ff0f04ff8ffcffff44ff0f24ff0f04f66f6ef6f66ef6",
  "6e7ff7f77ff2f2feff2f2efffffff22f2g10/baffef66ef2222efff22ef2f32ef222aefbaaaef22ffef6f6",
  "6ef2232ef2222efffffff6f454f46c4ff5f555f020f4ff2f04ff6444f02f0ffffffffca9fcfcf444f02004",
  "ffa88ffff004f464cff1200ff1fffff4f00ff02024f02004ff6f66f6f445f44c4ff5d555f511f5ff0f04f4",
  "4444f40f0ffffffffeabaefcf444f40004ff4544f4f0f4f51195ff0004fd9ffdfcf88cf62236f40004f66f",
  "6ffff44ff44d4ff5d55ff001ffff0f0ff4444ff00f0ffffffffeabaffcfcfff0000fff000ff0f00ff0018f",
  "f9888ff00ffff6f22ff00f3ff0000ffeefeff6f4f4f44c4ff5d555f000f4ff0f44f55555f66f6g14/ef666",
  "f11155ff0044f0f044fffffff54444f11ff5fcf8dff000f4f11155fffffff6f666f77f7ff7f777f222f6ff",
  "2f26f66f66f2ff2ffffffffeabaefef666f22226ff2226fffffff222aff32226faaffef6f226f22ff6faaa",
  "aef66f66f6f444f44c4ff5f555f111f5ff0f44f44444f00f4ffffffffca9ccfcf444f00044ff0ff4f0f054",
  "f000f4ff0044f0fffff5f1f5f11175f0004ffffffff6ff45f44f4fffdf55f00fffff0f04fccfcdf00f0g14",
  "/cffccf00f04ffff14f0fff4f00f84f10f04f00ff5f4ff44f44f6fff0f04f66f66fff445g13/111ffff1f1",
  "5f44445f00g16/cf454f00004ff0004f0fff4f00084f1000ff44ff4fffffff44464f11115g121/77f77f6f",
  "ff4f55f5ff5ff55f44ff4ffff45fccfccf44f4ffffffffcefccfcff44f44f44ff5f55f4ff44f44fc4ff5f5",
  "5f44ff4f4ff44f44f64f44f44f66ff6f7f555f46c4ff5f555ffffffff2f04f464f4g13/ca98cfff4f4fced",
  "ccff2004f0f004f1319ff12004f46ff4f4f444f8a8bcf8a8fcg13/44c4ffff55ff888ffff0f1ff44f4ff2f",
  "f2ffffffffca98ffcf44ff0000fff000ff2f22ff0008ff3222fff0ffff4ff0ff0012ff0000ff66ff6fffff",
  "ff75dfff7d555f600f4ff0f04fffffff60f1ffffffffea98cfef444f6f004ff0f04fffffff622a6f70004f",
  "ffffffff004f6446ff60104f66f6ffffffff66f6fffdf5ff00fffff2f2ff44f4ff00f0ffffffffcaf8ffff",
  "f4ff00fffff0f0ff0ff0ff00f8ff54f4fff0ffff4ff0ff00f3ff00f1ff6ff66f7f555fffffff5d555f001f",
  "4ff0f44f44545f11f5ffffffffca9ccfcf544ffffffff0145f1f155f001c4f10144f00ff4f4f144f00164f",
  "44544f66f66f6f666f66f6ffffffff222f6ff2f26f66f76f22f2ffffffffeabaefef666ff2226ff2226fff",
  "ffff222a6f3232ffaaffefff226f22226faaaaeffff66fefcfcf4fd4ff5f555g10/4ff4f44ff4ff4ffffff",
  "ffcffccfdf555f4ff45fff444f4f4f4fcfcfcf5f444fffffff4f444fefeeef4ff44fffffffff555fccccff",
  "dddddf8c8fcff4f04f44445f04g10/ce9fcfffffff041fffff004fff004f04094f14004f26ff6ffff04f2f",
  "226f8c88cf"]

/-- Packed bitset 2 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask2 : Nat := sunMask% [
  "g129/dg23/dg24/dg21/bfffffffdffffddfffffdfffbfffffffdfffbfdg177/bbg28/bg91/dg16/ddg11/",
  "dffffddfffffdffff9dg99/bg61/dfffffdg23/dg17/dg11/dfffffdg11/dfffffdffffbdg250/dg18/dff",
  "fffdg29/dg23/dffffddfffffdffff9dfffffdfffffdg274/dg22/bfdfffffdfffbg24/dg24/dg29/dffff",
  "fdg21/bbg22/bfffffbfffffffdfffffdfffbfdfffffffffbbdg69/bg11/bg35/bg180/bg10/bg35/bbg70",
  "/bddfffffdfffbg11/bg13/dg17/dg28/dg54/dg16/dffffffdffffdg12/dg10/dg23/ddg40/ddg178/dg1",
  "8/dg22/ddfffffdg28/dg24/dg262/dg11/dg41/ddg16/ddg10/9dg10/bdg94/dg23/bg227/bg29/dg17/d",
  "g41/dg164/"]

/-- Packed bitset 3 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask3 : Nat := sunMask% [
  "g178/dg34/ddg17/dfffbg180/bg28/bg91/dg17/dg17/dg11/dg99/bg109/dg17/dg11/dfffffdg340/dg",
  "322/bfdfffffffffbg24/dg83/bg28/bg101/bg47/bg180/bg46/bbg70/bddfffffdfffbg25/dg17/dg28/",
  "dg54/dg16/dg102/dg220/ddfffffdg28/dg287/dg53/ddg28/bdg358/bg254/"]

/-- Packed bitset 4 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask4 : Nat := sunMask% [
  "g178/dg34/ddfffffdg11/dfffbg180/bg28/bg91/dg17/dg11/dfffffdfffffdffffbdg99/bg61/dg29/d",
  "g17/dg11/dg17/dg262/dg83/dg11/9g310/bfdfffffffffbg24/dg83/bg130/bg47/bg180/bg10/bg107/",
  "bfffffffdg29/dg17/dg28/dg54/dg16/dffffffdg28/dg66/dg220/ddfffffdg28/dg342/dg28/9g11/bg",
  "95/dg23/bg227/bg254/"]

/-- Packed bitset 5 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask5 : Nat := sunMask% [
  "g153/dg78/dfffbfdg177/bbg28/bg109/dg11/dg11/dffffbdg99/bg402/dg95/9g287/dg22/bfffffffd",
  "fffbg108/bg28/bg17/bg83/bg47/bg180/bg10/bg107/bfffffffdfffbg43/dg28/dg54/dg23/dg17/dg1",
  "0/dg65/ddg197/dg22/dffffffdg53/dg274/dg41/dg30/dg11/dg346/bg29/dg17/dg41/dg164/"]

/-- Packed bitset 6 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask6 : Nat := sunMask% [
  "g178/dg53/dfffffdg299/dg17/dg29/dg99/bg809/bfdfffffdfffbg49/dg87/bg17/bg83/bg47/bg299/",
  "bfdfffffdfffbg43/dg83/dg41/dg35/dg41/dg197/dg23/dfffffdg53/dg317/dg29/dg613/"]

/-- Packed bitset 7 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask7 : Nat := sunMask% [
  "g124/7g23/7ffff9g11/9g12/dg41/dg10/bdffffddg130/dfffffdg17/9g11/dg10/bbg28/bg17/bbffff",
  "bg12/77g10/7fffdffffffff5g11/7g14/bffdg17/dffffffff9ffdffffffff9ffdffff9dg16/7ffff77g2",
  "1/dfbdfff777g23/dff93f7fff3fdffffffff93g13/7fff7f5ffffbdg11/7g23/5g11/7ffbfbg12/dfffff",
  "fffdff7ffffbdffffffffdffdffffffffbffffffff5ffffbfffdff5ffff77ffff77g20/bfffffff77ffbfb",
  "g51/bfffffff37g10/77fffff7g16/7g11/bffff777g14/bbbg10/7fffff3bfffffffffb3g13/7fff3f7ff",
  "fbbfffff7ffffff7ffffd7ffffdg24/7g22/dfffff9g35/97g11/7g16/7g15/bfbfffff7fffff3g29/bg17",
  "2/7f7fffffffff7f5fff3f7fffffffff7f7g23/dfff3f7fffbg11/7g17/7g24/77g10/5dg10/9dg22/bg11",
  "/97ffff7dg11/dg11/dffff9dg10/ddg20/d7fffffbg41/3fffffbg10/9g11/9ffffff3g143/77fffff7ff",
  "ff77ffff3f7ffbffffffff7g14/bfbg10/3f7fffbg11/7g43/dg11/dfffbfdg16/dg10/bffffffddfffbg1",
  "7/bfdg23/dffffdg11/dfffffffffdf55g10/9dg10/1g21/dfbffffffdg20/dff5ffffdg11/5dg10/ddg65",
  "/dg35/dffdfdg125/77fffffdffff5fffff55g10/ddg10/5g23/dffffffdffffffffdg14/5ffffddffffff",
  "ffdfddfffffffff75g11/dg11/dffff7g30/dffff7g11/7g18/5g138/7g21/7f7ffbf9g23/ddfffffffff7",
  "9fffff3dffffffffb7g17/715g10/55g20/dg11/bfbg33/9g17/bg11/9g13/bfffdfdg11/77g10/77fffff",
  "7g14/bf7fffffffffbg44/7ffff7g17/7ffff777g15/3ffffbfbfffff77ffbf7g21/b3f7g14/b3g18/b7ff",
  "ffbg12/7fffffdg27/7g19/dfffffdfffffffff7g31/5g23/7g11/dfffffdg11/7g17/dg47/5g11/df"]

/-- Packed bitset 8 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask8 : Nat := sunMask% [
  "g220/dg11/dg213/bg121/dg11/dffffbdg77/dg21/bg19/dg41/dg59/dg17/dg262/dg95/9g322/bg108/",
  "bg42/dg87/bg228/bg10/bg107/bfffffffdg23/dg23/dg28/dg78/dffffdg23/dg102/dg148/dg407/dg3",
  "5/9g359/bg78/dg161/dg13/"]

/-- Packed bitset 9 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask9 : Nat := sunMask% [
  "g153/9g11/9g12/dg41/dg10/bdg136/dg23/9g22/bg29/bg52/dg35/bffdg29/dg11/dffff9dg47/dg29/",
  "dff9g17/9bg19/dg56/bg67/bg161/bg21/bbbg46/bg24/dg53/dfffffdg35/9g407/bdg22/bg42/dg104/",
  "9g209/bfbg88/bg18/dg17/ddg21/bfdg23/dg107/dg28/dg102/dg148/dg12/dg10/dg23/dg15/dg19/dg",
  "23/dg11/dg11/dg35/dg35/dg167/9g35/dg35/9dg176/bg11/bg90/bffffffbfffffffffbg23/bg17/bbg",
  "18/bfffffbg66/dfffffdg41/dg41/dg77/dg13/"]

/-- Packed bitset 10 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask10 : Nat := sunMask% [
  "g153/bg77/bdg136/dg23/bg22/bg29/bg17/bbg42/dg47/dg11/dg11/dffff9dg46/bdg29/dfffbfffffb",
  "fdfffffffffbg24/bdg280/bg22/bbg16/bbg53/dfffffdg47/dfffff9g35/9g280/bg37/dfffbfffffbg6",
  "6/dg11/bdg22/bg11/9ffffffdg11/dg11/dffffddg10/ddg298/bg88/bfdg27/bffffffddg23/dg23/dg1",
  "07/dg17/dg10/dg66/dg35/dffffdg137/dfffffdg12/dg41/dg28/dg11/ddg274/bg23/dg11/9fffffbdg",
  "28/9dg10/ddg267/bffffffbg34/bg17/bg18/bfffffbg72/dg161/dg11/df"]

/-- Packed bitset 11 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask11 : Nat := sunMask% [
  "g153/dg78/dfffffdg130/dg23/9g22/bbg28/bg109/dg11/dg11/dffff9dg46/bg52/bg402/dg95/9g318",
  "/dfffbg85/dg22/bg42/dfffffdg11/dg27/bg41/bg197/bg30/bg10/bg77/bg29/bfffffffdfffbg19/dg",
  "23/dg28/dg54/dg23/dg17/dg10/dg66/dg35/dg142/dfffffdg12/dg83/dg274/9g23/dg18/dg28/9dg11",
  "/dg34/bg232/bffffffbg52/bg18/bg240/dg11/df"]

/-- Packed bitset 12 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask12 : Nat := sunMask% [
  "ffffff7fff7f7g11/7fff7fffffff7fff7g37/7fff7f7fff7f7fffffffff7g11/7fffffff7fff7f7f5d5g1",
  "3/3f3f7fffff7g27/ddffff79ffffffff9fdfdf1fff7f3ffbg10/bbff9ffb5f1fdb5g10/ddg13/5f7fdffd",
  "ffdf7dfddg33/7fffdf7ddg19/dfdddfffffffdfdg12/dg10/ddffffbg12/dg16/99g20/9fdfffbfffffbf",
  "fbff9fffffffbbffff9bffffffff7fff7fffffff5dffff7dfdffdfff5ffffffffdfd5g14/bg17/dfddffff",
  "fff59ff5ffbffffd9ffdfdff9dffbff7fffffff7fffff7f7fff5fdfffffffff9bdg10/dg22/dfdffff91ff",
  "ffd1fffff7fff39ffff3fbbff99ffffffdbff997bffffffff7fff7fffffff7fffff7fff7ffbff7ff9ffff5",
  "dg22/dffffffdg10/5fffff5dff7fbfffffbbg10/99ffff9g125/7fff7fff7f7fffffff7fffffbfbffffbf",
  "f7fffff7g14/bbbg10/7fffff3b7fbffbff3bff7fbbbbffbfff7fffffffbb3b7g11/7fff5d5f7fddffffff",
  "7f3f1fffffff5f7fff7g21/dddfff79ffff3b7f3f595f7fff5f3fbfffffff5fff99dfff5f5g255/5f7f5ff",
  "fff7f5f5fff3f7g11/5g14/b9fffdfffdffb3fffff9fffff5f5f5fffffbfbg21/3fbfffffffff7f5dff7fd",
  "fff7f5d5f5f5fffffff5g25/dffdffff39ffffdddf5f5f5f5fffdfffffffdfffdfdf99dfff3bffff9bdf7f",
  "ffffff5fff5ddfff7d7fff991fffffffff5dg17/bffffdfdffffb3ffffdffff1f7fff19ffffbbbffff9fff",
  "fffbfff99ffff1f9g129/7f7fff7fffff7f7fff3b3f7ffbffffffff7g14/bbbfffffffffb3fffff3f7ffff",
  "fff7ffffffbbbg20/bfbg25/df9f9fdfffffdfdfffdg15/bfffdfdddfff9fffffffffdfdfdfffffdg13/df",
  "9fdfbfdfdf9fdfffffffff7fff7f5ffffffffd5f1bfffffbff5fdfffdg26/bfbfffff95fffffff3bffdfff",
  "fbff9bff5fdffddfdffffffffb5fffffffffdddg13/7d5ffffdff5f7dff5g19/dfdfffff7ffffd5f5fdfff",
  "5f7dg14/7fffffffdd5f5fffdf7g125/7f7fff5f7ffdff7ffd5f5fffffffff5fdffddg13/dffdg26/7g11/",
  "dfff5fdffddfdfff7f5fffdfffffff7f5f5f5fdfff7f7fdg11/5f5fffdg13/dfdfffffdfdfffdfffff5f5f",
  "5f7f5fdfffff7fffffdfff7fffffffdfffdg19/5fddffff5dffffdg27/dfdbg11/bffff79ffbffbff1ffff",
  "f3ffbg11/9ffffdbff9fdbff7fff7fffffff7ddfffffffff7f7f7ff9ffdg22/dfffffddfff3ffffdfdffff",
  "ffff7bfffffbg12/dddffd5fff7f9f5g20/dffff99fffffbffffddfdg15/bfffffffdfff9g10/9ff9ffddg",
  "11/bffffdfffff99fbfffffbffffffff7f7f7fffffff7fff7f7f7f7fffff7f7g19/bg17/bfffbf7f7f3fff",
  "7fffffffbfff7fffbfffff3f7f7fffff7fffffff7f7f7g12/b3ffffbff7fffff7g14/bfbfffffffffb7fff",
  "ff3b7fffffff3bff7f3fbbg10/bbffbb3b7fbfbbffffff7fffdfdf5fdg21/7g17/dffdffdffddfffffffff",
  "7f7f7f7f5fdfffdf7g23/5g13/5f7fddfffffdffdg11/7f5dff5g26/d5fffff7fffffffff3fffff3g15/df",
  "bf7f7fffdfdf"]

/-- Packed bitset 13 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask13 : Nat := sunMask% [
  "g120/7fff7f7fff5g13/7f7f7g39/7fffffffffbfffffdg19/bfffdfffdfdfffdg177/bg21/bg25/bg91/d",
  "fffffffdfffdg11/dfdfffdg37/dg35/dg47/dg39/7fffffff7g41/7fffffdg11/bg11/dfffffdg129/7ff",
  "fff7g23/7g21/bg11/7fffff7g21/bg27/7fffff7g11/7g11/7fffff7g37/bfffffffff7g281/7fffffff7",
  "f7f5g17/7g15/bfffdfffdfff3g15/5g29/7g17/7fffffff7fdfff7fffffff7g33/3fffffffff7f7f7f5ff",
  "fdfffffffdfffdfdfbfdg11/df7g11/7fffff7f7fffdfbg33/dfffffffbfffffffff3f7fff7g19/bfffdff",
  "fff7g131/7g11/7f7fffffbg13/7g27/bfffff7fffffffff7g57/dfffbfdg27/bfffffffdfffbg43/dg13/",
  "7fffff7fffffffffdf5fffffffff5g41/dfffffff7g11/9fffdfffffffdfffffffff5g11/dg23/5f7g23/d",
  "g13/7fdfffff7f7g23/dfffdfffff7g127/7fff5fffffff7fff5f5fffffffff5g49/7g15/dfffffffdffff",
  "fffffdg13/7fffffffffdg11/df7g17/dfffffffffdfffffffff7fff7f7fffdg11/dg35/7fffffff7g33/d",
  "g29/7g29/dfffffffff7g23/7g77/dg11/5g103/dfffffdg17/7fff7fffffff7fffff7fff7fffffff7g41/",
  "bfff7f7fff7fffffffbg49/bfffffff7fffff7g43/7fff7g43/7g41/dg23/7f7fffdg29/5g15/7g11/dg11",
  "/7f7fff7g43/7g33/df"]

/-- Packed bitset 14 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask14 : Nat := sunMask% [
  "g129/dg53/dg14/bfffffdg19/bbff9ffbffdfffdg130/dg29/dg16/bg47/bbg14/7fff7fffffff7fffff7",
  "dffffffff5ffffffffdff5g14/bg19/ddfffffff59ffdfffffffddffdfdff9dg13/7fffffff7fff7g11/dg",
  "12/dg22/dffffff93fffff3fffff7ffff9g19/bff9ffbffffffff7fff7fffffff7g15/7ff9ffff7dg40/7f",
  "ffff5dg10/bbg10/9fffffdg129/7g29/7fffff7g15/bbg10/7fffff7fffbg17/bfff7fffffffbfbbg12/7",
  "ffffd7f7ffdffffff7f7fffffffff7f7fff7g28/9fffffbffffff7f7g20/9g262/7f7fffffffff7f5fff7f",
  "7g11/5g19/dfffdfff7g13/7f5g29/7g17/7fffff7ffdff5fffffffff5g34/9fffffddf7fff7f5fffdffff",
  "fffdfffdfdff9dg11/df7g11/7ffffffdffffdg12/dg22/dg17/3fffff59g11/9g10/9fffff7g133/7fff7",
  "fffff7f7fff7f7f7ffbffffffff7g14/bfbfffffffffb7g15/7g57/dfffbfdfffffdg21/bffffffddfffbg",
  "19/dg19/bfffdg17/7g10/d5ffffffffbffdfffffdg26/bfbg27/bff7ffffddg11/5g245/7fffffff7ffdf",
  "ffffd5f5fffffffff5fdffddg43/7g15/7fdffddfffffff7fffdfffffff7fffff7fffff7g17/5g17/dg29/",
  "dg11/dg147/7g23/7ffbg25/dg17/dfffffffffbg19/ddg11/5g127/7fff7fffffff7fff7f7fff7fffff7f",
  "7g41/bfffff7g11/bfff7g19/7g25/3ffffbff7fffff7g26/b7g15/7bg19/bffbffbg12/7g49/dffffffff",
  "ddg15/7f7fdfffdg25/dg15/7g11/dg11/7f5fff5g65/dfbfffffffffdf"]

/-- Packed bitset 15 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask15 : Nat := sunMask% [
  "g12/7g11/7fff7fffffff7fff7g37/7fff7f7fff7g39/dfdg51/dg15/dfffdfdg19/bfffdg21/dg17/dffd",
  "ffdf7dg44/dg21/dfdg69/9g21/dg17/dg36/dg10/dfffdffffffffdffdg14/bg17/dffdfffffffd9ffdg2",
  "0/bg22/5fdfffffffffdbg11/dg22/dfdffff91ffffd3fffffffff79g11/9ffffffdfffd9g14/7fffffff7",
  "fffff7fff7ffbff7ff9ffff5dg22/dg17/5fffff5dg11/bg10/d9g130/7fff7g13/7g15/7g33/7fffff7g3",
  "5/3g17/dfff7fdfffffffff7g11/7g25/dfffff7fffff7fff7fffff7g19/dfffff5g257/dfff7fffff7f5f",
  "5fffff7g11/5g15/dfffdfffffff7fffffdfffffff5f5g43/dfffffffff7f5f5f5fffffffff5g33/3fffff",
  "dfdf5fff5f5fffdfffffffdfffdfdf9fdfff3g289/7g15/bg11/bg73/dfdfffdfffffdg27/dfffff9fffff",
  "ffffdfffdfffffdg21/dfdg19/5fffffffff5f5bfffffbffdfdfffdg26/bffffffffdfffffff7g12/bffff",
  "dfffdfdg255/7fffffdg11/5f5fffffffff5fdfffdg61/dfffdfdfff7g19/5fffff7g15/5fdfffdg13/dg2",
  "1/df5fff5fdg11/dg35/dfdg39/dfdg53/dg13/7fffffff7ddfffffffff7fff7ff9ffdg33/3ffffdg10/7b",
  "g18/dfdg151/7fffff7fff7fffff7f7g47/7fff7g23/7g19/7g18/bff7fffff7g26/bg16/7bff7g20/b3f7",
  "g15/dfffdfdg39/dg29/dg47/ddfffffdffdg11/7f5dff5g26/dg44/7fffffff"]

/-- Packed bitset 16 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask16 : Nat := sunMask% [
  "g130/dg51/dg45/dg227/dg36/dg41/bg17/dffdfffffffdfffdffbffffddffdfdfffdg25/5fdfffffffff",
  "dg35/dffffff91ffffd3fffff7g16/dffffffdfffdd7g31/7fffff7fffffff7g23/dg17/7fffffdg23/dg1",
  "49/7g55/7f7g15/bg17/7f7g21/dg47/dfffff7fffff7fffff7g23/dfffff5g261/dfffff7f5f5fffff7g1",
  "1/7g14/b9fffdffffffb3fffff9fffffff7f5fffffffbg41/dfffff5f5g11/7g33/3fffffdfdfff7f7ffff",
  "fdg11/dfff9fdfff7fffffbg15/dddfffffffffdg35/dfdg10/dg34/dg151/7g10/bffffffff7g14/bg11/",
  "bbfffffff7g14/bbg23/bg25/dfffffdfffffdg21/bfffffdfffffbg19/dg15/9fdfffdfdg19/5ffffffff",
  "fdf5fffffffff5g32/bffffffff5fffffff7g11/dbffdfdfffdg11/7g251/dfffffff7fff7f5fffffffff5",
  "g61/dfffdfffffffdfff7g19/5fffff7f7fdg11/5f7g17/dg19/7f7f7f7f7fdfffff7fffffdg35/dfdffff",
  "f5g33/dfdg27/7g25/dg21/7dg10/7fff7ff9ffdg38/dg10/7ffffffbg14/dffdffff7fff7g139/7fffff7",
  "fff7fffff7f7g43/7f7f7fff7g15/bfffff7f7f7g137/dfdg65/7fffdg47/dfffffffffdg11/7f7fff7g49",
  "/7g21/7fffffff"]

/-- Packed bitset 17 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask17 : Nat := sunMask% [
  "g130/5g23/7fe7g16/efffffefefffff6fffffffffefeg11/ef7fffffffefefffdfff5fcfefdg139/dfffd",
  "fffffdfffffdg49/bfffdfbfffffdg15/dfdfffdg13/dfffffffffdg32/bg11/bffffffffdfffffffdfffd",
  "ffbffffdbffdfdfffdfffffffdfffdg13/dg11/dg35/dffffffbg18/bg21/dg21/6g11/7g11/7fffffeg41",
  "/6fdfffefbfff6fbg11/dfffff9fffeg121/efffffffff7fffffffdf7fffcfffdg25/dbbg11/6fffff7f5f",
  "efefff9fafdfbbafff9bffffcfffdfff7f7fff7g15/eg11/eg35/eg17/ag11/bg159/efefeg13/efffffeg",
  "21/bfffefeffff36fffff7fefff3fefafafefbbafffbbg12/7fffffafefffffffefff6fc7efffdf7f5g11/",
  "4fffff7g14/bbfffcfff5ff32g15/dfffffbfag21/8f2f4g21/7fdg11/6fffffeg21/ef7ff37fffffffcff",
  "f2f6fff3fdff7ef6fffffdfffbfdfff7f7fff2fcfe7g10/d7ffffdf7fffcg29/ebffffcfeffffbafffffef",
  "ffff2fffafffffbbag15/dfffffbf3g133/7fffffffff7fffefffefffff6fe7ff6g13/ebffffefef7ff3af",
  "fff76f6fffffffbffffff3af6g19/afafefffffffefff6fffffffff7f5fffff7fffff6fffff7g13/efbfff",
  "efef5ff32ffff7ff4fff2f6fff6f6ffbaf6fffffffffbfdfffffdfag17/d7ffffffffdfdfffffffff4g32/",
  "3ffffffff4fffff6f9fffefffffffdfffdffffffff7ffffffff4ff7ffffffff5g23/5ff7g26/7ffbbffff7",
  "7f5fbfff7fbf3g22/77f5fff3f7g122/7ffffffff5g11/7fdfff6fffff5fefffeg19/efff5g19/effffff7",
  "ffffdfffdfffffffd7ff7fcfffcg13/cfefffdg17/eg17/cfffffffeg10/77fffff7fffdf7ffff7efffdg3",
  "5/dfefffff7fffcg29/cfffffdfefffffafffffffffafffffaf2fffbfafffffffffcg11/8f2ffff7g11/7f",
  "fffffff5fffff4fffffcg20/bffffffff5ffffffff7ff4g14/3ff7g11/dg11/5g55/dg12/bg34/dfffffdf",
  "ffff9g15/5g17/4fffff4fefff7g13/efffffffff7g13/bfff7fafff4fbbffefbbffdfffffdg11/4g11/7g",
  "23/7fefff7g19/efef7ff3g16/af2f6fb7bg11/affff77f7fafafefffffffefffffdfffffff7g53/efffff",
  "7fffcfefffffefffffffffeg11/cg15/7fcfeg19/7ff7ff7g13/eg12/77fffff7f5fff6f7faf6f7fb7eg19",
  "/7f9fefdf"]

/-- Packed bitset 18 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask18 : Nat := sunMask% [
  "g198/efeg21/efefffffffdfefeg237/dg81/dg103/dg25/bg73/eg41/eg11/efbg11/dg275/eg53/ag11/",
  "bg283/eg19/eg21/bfffdfffdg25/bg23/8fafcg81/afffffbg17/bg11/afffeg23/cg35/dg47/dg155/ef",
  "ffefffffffefffeg53/eg19/afeg79/dfffbg23/bfffffffdfbg29/dg51/dfffffeg13/dg21/cg35/dg41/",
  "dg187/dfffffffffdg29/dg43/dg25/eg21/eg17/dg41/dg101/eg35/efeg31/cfffffeg41/dg29/dg115/",
  "dfffffdfffffbg33/dfffffffeg41/bg11/bfffffbfffffffffdg49/eg49/bfffbg13/bg101/eg15/eg11/",
  "cg125/"]

/-- Packed bitset 19 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask19 : Nat := sunMask% [
  "g130/dg101/dfdfffdg217/dg99/dg11/dg11/dfdfffdg37/dg35/dg47/dg107/bg11/dfffff9g323/bg11",
  "/bg291/dg33/bfffdfffdfffbg21/bg23/bfbg25/dg77/dfffbfdfffffffffbfdg25/dg35/dfffffffbg21",
  "/bg17/dfffffbfbg191/bg45/bg27/dg33/bfffffffdfffbfffffffdg35/dfbg27/dfdfffffffffdg41/dg",
  "19/dfffdg17/dg11/dg23/dg41/dg173/dg13/dfffffffffdg65/dfffffffdfffffffffdg55/dg41/dg47/",
  "dg29/dg59/dg111/dg11/dg103/dfffffdfffff9g83/bg11/bfffffbg113/bg13/bg129/dg125/"]

/-- Packed bitset 20 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask20 : Nat := sunMask% [
  "g492/dg42/bg20/dfffffffdfffdfffffffdbg34/dg11/dg35/dg81/7g59/7fdg173/df7fffdg29/dg19/7",
  "g21/dfffffdfffffff7g381/dfffffdf7f5g17/7g14/bbfffdg23/dfffffffbg47/7g13/7g45/7f7fffffd",
  "g15/bfdfff7fffffbg15/dg11/dg35/dg199/7g19/7g14/bg18/7f7g14/bbg49/dg53/dg27/bfdg25/dfff",
  "ffffffdfdfffffffff5g41/5fffff7fdg11/dg21/7g35/dg41/dg185/7fdfffffffff5g61/dg15/7g19/dg",
  "41/dg19/7fffff7fffdg11/dg43/7g95/3g31/7fffffdg56/bg14/dg11/7g149/5fffff5g47/7fffff5g17",
  "/dg145/dg67/7fffdg47/dg61/7fffff7fffffff7g23/7fffffff"]

/-- Packed bitset 21 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask21 : Nat := sunMask% [
  "g154/7g19/efffffffeg15/efeg11/ef7fffffffefefffffff7feg147/dfffffdfffffdg49/bfffffbg41/",
  "dfffffffffdg53/dfffffffdfffdg43/dg11/dg35/dg25/bg55/7g17/eg41/6fdfffefffffeg23/eg139/d",
  "f7fffcg29/dg19/7fffefefffffefffffefffdfffffdg41/eg53/ag189/efffffeg47/efbfffefbfffffbg",
  "21/eg13/cfefffdf7f5g17/7g15/bfffdg23/dfffffbfag47/7g13/6fffffeg21/eg17/2f6fff3fffffffe",
  "fffffffffbfffffff7fff3fffeg11/dg11/cg29/efffffdfeg21/efffffffeg167/7fffefffefffffffeff",
  "f6g33/7f7fffffffbfffffffafeg45/7f5fffff7fffff6g19/efffffffeg13/5fff2f6fff6f6fffbf7g11/",
  "dfffffffag17/dg11/dfffffffff4g41/5fffff6f9fffefffffffdg21/6g35/5g39/7f5fbfff7fff3g31/7",
  "g143/7fdfff6fffff5fefffeg43/eg11/dg15/7g147/7fffeg29/eg23/efffffff7fffffeg21/ef7g25/df",
  "ffffcfffffeg41/dg29/dg161/dfffff4feg17/eg23/bfff7fefff4fbfffffbfffffffffdg11/6g133/dff",
  "fffff7g59/7fffcfefffffefffffffffeg11/eg125/"]

/-- Packed bitset 22 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask22 : Nat := sunMask% [
  "3bff333fff337fffff3bff37bbff3f3bff777fff7fffffff3bff7b3bff3fffffff7bff337ffff33bff733b",
  "ffb7ffffffbbff333bff7b3fff73ffffff7ff7771f99d3ffd5d73fd31f1993fb3b91f7g12/19bf5b199113",
  "dfdddf79b913d9f99b19db3b199397ffffff9f91139999bb1bb11f5df5577ff7779f9d9ffff7fffffffff9",
  "971f3995575ddd5fffffff199f1f199717ffffff599d1759959719d51f1f97f7g13/ddd1ffffffffdf5f73",
  "ff3b31f13375f55f73d113f3f333bfd31f7fdddffffffff1d1f7b1d9333dfddffdd19337f33b31d53333d3",
  "3bfffffff9d13331d193bffffffddfdff7bf373dff99bdffddf7931f759335bf93957dd775ffffffff93f1",
  "b5db117ffffff59ff13ddf5d7597153597f97ffffffd9319f59391b5b7f13ffffff7bf33f1f13135f57f7f",
  "fffff999b9f399357ff777ffffffff91f1b5dff5fdfdfdf591f53d9139fbb73333913f7fffffff91313f91",
  "bff1b331b5df7573bf33f1f3fb37f75f73911373b1b3bb951f77d557fffffff191f3b391133dfddff7b3b3",
  "b5911b35d55775d5ff7ffffffdd557719193b1b11f35df5777ff3331ff1137ff5d73df117fffffff9f9df5",
  "df55fffffff5dff5f9ff113dffddff9f91359f39f1bf11799fbffffffffbbf11399fd1b1bf113fdf5573bf",
  "b73ffffff7f7fffffb337fbbbbbffffff7f777fffffff3b3f3b3b3373ffffff7b3b377b33b33b73333b33b",
  "7ffffffbf3333bb3f3b3b33337ff7f7fbf3335f11335f55f7f911375933fb7d31775d55ffffffff7b3f3b7",
  "b7333dfddffd919335b11bf5d513f5953b7ffffffd911f359993bdf55775df777g120/3ff3ff1f11135f55",
  "d7ff11171f139b3f11575f555fffffff3f3f3b1f1113dfdddf5f5d57df119f5f53131f1f97ffffff9f1957",
  "ff191bff11175ff557fbff371f13177f55d73911171f131f3911575d575fffffff191f1f19f117ffdddf59",
  "39175911971b5f17f91397ffffff9911f71d193f1b11177ff7f73ff3739ff153fff7f73ff1571ff35ffff1",
  "575ff5ffffffff1fff5b1ff153ffffff5ff9535ff1d31ff1571ff3d7ffffff9ff9db1ff95b3ff1d3fff5d7",
  "3bfff39f9fff5fdff7ffffff199ffb3bbff7fddfffffffff59fffbdddff7dfdfff7bbff3599ff719dff319",
  "9ff7ffffff999ff33d9ffb1b9fff5dfff77fff775f75775f55f77ff7f75d77ff7d75775d557fffffff5d5f",
  "7f5d5577dfddff5d5d77ffffff7f7f775d57f7ffffffdd557ffd5d7fdfddff5df577fbf333ffffff7f77f7",
  "3b333f3b333b3b3ff7ff777fffffff3b3f7b3b3333ffffff7b3ff37b33bbfbff337f77f7ffffffbb33337b",
  "fb3b3b733b7ff777ffffffbfbbbfffffffbfb99fbf9f9bff99dg13/9f9ffbbfbbbbffdddfdf9f9fffffff9",
  "fd99b9f9bdfffffff9f999bffffff9fd99fffffdf3bf3731f131f5f57dfb9931719f31b39f3575d575ffff",
  "fff1f5f1b19331fffffff7bbb3359f393ffffff3f37b7fffffff91313991b5b1f17135ff7577bfb33dfb99",
  "b5f75dffb111f5f531b7911575d5dfffffffff91f1b7911f3dfdfff7b1913dd1193d9ff935d57d7g12/591",
  "91b5b111f5dfd77fff777ff7777ff55d7ff55f7ff5f5fff5557ff555fffffffff5f5fff5557ffdfdfff5d5",
  "7ff5dd7ffffffff7ff7ffffffff5557ff5d5fff5557fff5577ff77f5fd55f5fd5df7fd55f5dd75f7dd55f5",
  "dd55fffffff5ddf5g13/7ddd5fddd5df5dd55f5dd7g11/7ff5ddd5f5fd55ffdf55f3bf3331ff1135fffd73",
  "9fff719f31b3df5575dfddfffffff1dff1f19f51ffffddf59f91359ffd319f11719f3f7ffffff99f11319f",
  "91b3ff113ffffff3fff37ff5f37df5ff7fddf77f95f3f39ff77g12/195f3f195fffffffff7b7ff7595fb71",
  "9ff37395fbfffffffb95f37f95f3f1bff77ddffff7fff771ff1135f55d7bf337719131b39f1575d555ffff",
  "fff195f1b19551bfffddf59199359f193f9591f3b33bfffffffff111f3d191b1b511f5df557g120/bfffbb",
  "1ff5135ff5d739f517ddffdf3ff5df5df55fffffff19ff1b19f513dffddf79fd1359f59319f5f319f797ff",
  "ffff99f513f9fd1f1bfd13fffffffbf3f79f9f9f5f5dd7fffffff913ff3b11575d555fffffff191f1f5d55",
  "57dfdfdf5919f759119759f11739139ffffffff9511f39f91f9b1157ddfd57bbf33f9f911fdf5ddfffffff",
  "99f31fb9115fff7fffffffff991f1f99111fffdddfd91f1fd911df99d11f99139fffffff9f119fb91d1fbb",
  "3f3fddf75f3ff7f71f91135ff5d739911759931b3bb3775dd55fffffff199f1bffffffdfddff5d99135db1",
  "93ffffff1f93f7ffffffbbf33b19999f3bb737dffddf"]

/-- Packed bitset 23 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask23 : Nat := sunMask% [
  "3bff333fff337fffff3bff373bff3f3bff777fff7fffffff3bff3b3bff3fffffff7bff337bffb33bff333b",
  "ffb7ffffffbbff333bff3b3fff33ffffff7ff7771f9113ffd5d73f93171993fb3b91f7g12/19bf1b199113",
  "dfdddf59b913d9f99b19d333199397ffffff9f91139999bb1bb11f5df5577ff7779f9d9f7ff7f7fffffff9",
  "971f3995575dd55fffffff199f1f199717ffffff599d1759959719d51f1f97f7g13/99d1ffffffffdf5f73",
  "ff3331f13335f55f73d113f3f333bfd3177fdddffffffff1d1f3b1d1333dfddff5d19337f33b31d53333d3",
  "3bfffffff9d13331d193bffffffddfdff7bf333dff99bdffddf7931f759331bf931575d775ffffffff93f1",
  "b593113ffffff59ff135d75d7597113593f97ffffffd9311f59391b5b3f13ffffff3bf33f1f13135f57f7f",
  "fffff999b9f391357ff777ffffffff91f1b5dff5fdfdfdf591f1359139f3b73333913f7fffffff91313f91",
  "bfb1b33135df7573bf33f1f3f335f75f73911371b133b3911f75d557fffffff191f3b191133dfddff7b3b3",
  "35911b35d55775d5ff7ffffffdd557719193b1b11f35df5773ff3331ff1135ff5d739f117ffffffb9f9df5",
  "df55fffffff5dff5f1ff113dffddff9f91359f39f1bf11399fbffffffffbbf11319f91b1bf113fdf5573bf",
  "333ffffff7f7ff7ff3337bbbbbbffffff7f777fffffff3b3f3b3b3333ffffff7b3b337b33b33b73333b33b",
  "7ffffffbb33333b3b3b3b33337ff777fbf3335f11335f55f7f911375933fb7931775d55ffffffff7b3f3b7",
  "b3333dfddff5919335b11bf59513f5913b7ffffffd911f359193b5f55775df777g120/3ff3ff1f11135f55",
  "d7ff11171f131b3f11575f555fffffff3f3f3b1f1113dfdddf5f5d575f119f1f53131f1f97ffffff9f1113",
  "ff191bff11135ff557fbff371f13175f55d73911171b131f3911575d575fffffff191f1f19f117dfdddf59",
  "39175911971b5f17f91397ffffff9911f719193f1b11177ff7f73ff3731ff153fff7f73ff1571ff35ffff1",
  "575ff5ffffffff1fff5b1ff153ffffff5ff9535ff1d31ff1531ff3d7ffffff9ff9db1ff95b3ff153fff557",
  "3bfff31f9fff5fdff7ffffff199ffb3bbff75ddfffffffff19fffb5ddff7dfdfff7bbff3599ff319dff319",
  "9ff7ffffff999ff3399ffb1b9fff5dfff77ff7775f75775f55f77ff7f75d77ff7d75775d557fffffff5d5f",
  "7f5d5577dfddff5d5d77ffffff7f77775d57f7ffffffdd557ffd5d7fdfddff5df577fbf333ffffff7f77f7",
  "3b333f3b333b3b3ff7ff777fffffff3b3f3b3b3333ffffff7b3ff37b33b3fbff337f77f7ffffffbb33333b",
  "fb3b3b33337ff777ffffffbfbbbbffffffbfb99f9f9f9bff99dg13/9f9ffbbfbbbbdfdddfdf9f9fffffff9",
  "fd99b9f9b9fffffff9f999bffffff9f999fffffdf3bf3331f131f5f57d739131719f31b39f3575d575ffff",
  "fff1f1f1b19331fffffff7b3b3359f393ffffff3b33b7fffffff91313191b1b1f13135ff7577bf333dfb99",
  "b5f75d7fb111f5f131b7911575d55fffffffff91f1b5911f3dfdfff5b191359119359ff135d57d7g12/591",
  "91b5b111f5df577fff777ff7777ff55d7ff55f7ff575fff5557ff555fffffffff5f5fff5557ffdfdfff5d5",
  "7ff55d7ffffffff77f7ffffffff5557ff5d5fff5557fff5577ff77f5fd55f5fd5df7fd55f5dd75f7dd55f5",
  "dd55fffffff5ddf5g13/5ddd5f5dd5df5dd55f5dd7g11/77f5ddd5f5fd55ffdf55f3bf3331ff1135fffd73",
  "9fff719f31b39f1575df55fffffff19ff1b19f11ffffddf59f91359ff9319f11319f3f7ffffff99f11319f",
  "91b3ff113ffffff3fff37ff5f375f5ff7fd5f77f95f3f39ff77g12/195f3f195fffffffff7b7ff7595fb71",
  "9ff37395fb7ffffffb95f37f95f3f1bff37ddffff7ff7771ff1135f55d73b333719131b39f1575d555ffff",
  "fff191f1b191113dffddf59191359f193f9511f3b33bfffffffff111f39191b1b111f5df557g120/bfffbb",
  "1ff5135ff5d739f517ddffdf3ff55f5df55fffffff19ff1b19f513dffddf79fd1359f59319f5f319f797ff",
  "ffff99f513f9fd1b1bf513fffffffbf3f79f9f9f5f55d7fffffff913ff3b11575d555fffffff191f1f5d55",
  "57dfdfdf5919f759119719f11739139ffffffff9111f39f91f1b11175df557bbf33f9f111fdf55dfffffff",
  "99f31fb9115fff77ffffffff991f1f99111fffdddfd91f1fd9119f99511f99139fffffff9f111fb9191fbb",
  "3f3fddf75f3ff3f31f91135ff5d739911719931b3bb3775dd55fffffff199f1bffffffdfddff59991359b1",
  "93ffffff1f93f7ffffffbbf33319991b3bb333dffddf"]

/-- Packed bitset 24 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask24 : Nat := sunMask% [
  "g124/7g21/bfffff99g14/9fff5fdfdddg10/b7fffffff9fdbff9g17/dfddff9ff9dg10/77fffddg16/bf7",
  "fff9ffffdfd7ffffffffdbfffffbg21/dffdg21/dddg22/dg17/bfffffb9fffdddffffffff9fbfffdf9fff",
  "ffffffddfdg11/bffbfbg15/9d99g15/bff7g35/7ffffffffbff7g32/bg17/bff7g16/7ffff77g14/dfdff",
  "fff935g14/bbfffffffdfdfdfdfd9ff7fff1fdffffbfff91g12/37ff91bff9ffbffffffffbbfbg24/7ffff",
  "ffffdff7fffffff9bg19/b7ffffbffdfffffddg14/7fddff7fffffffddfffffff37ffff5fffffffffdff5g",
  "11/dffff77fffffffddff5fffffffdffddffbfb7fffffdf9ff9df99g10/bff9ff99fddg10/77ffbfb7g16/",
  "7g18/7fffffffbfbf7ffbbbg12/7fff33ffbffbffff7fffffffffbff37ffb3f7g10/7ffffff7ffffdg12/7",
  "fdffffffff97fdffdg12/7g10/dfffff97fffffffdff9ffdg11/dffdffffffffdfffffdg253/5g11/5f5fd",
  "f1f7fff9fffffdf5fffffffdf9f5fdfffffffdfdfffff7g15/1fffffffffdfffffdf5f7fdf9fdg10/bffff",
  "f5g11/5ffdffffffff15ffff5ffffffffdfff5ffffbffffffffdff97ffff3dfdfffdfdfffdg10/dffdff9d",
  "ffffbfffffddfbg23/dg12/dg11/9g10/dg17/9fffff99g10/9fffffbfffff9ffffffdffffffff7fff75g1",
  "4/df7fffff75ffdff57ffffffffddfffffffffdffdffddfd7g14/dg10/dffd7ffdddffdfddffddf57g21/7",
  "7ffff7f7g10/77ffffffffbff7ffbfbg28/7g21/bg33/dfffdfdfffdddg27/dddfdg11/dfdfdf9fdfdg19/",
  "9fdddffffffffbffffffdg11/dfdfffffdfffffdffddfdfffffffffdfdg14/bg35/ddfffffdfffffffdg10",
  "/dg27/dddfffffffffddfdfffdg17/dfdfffffdg27/dddffdfdfffff7g17/7ffffdf5fffd77fffdf7fffff",
  "ffffdfffffdg12/dffffdfdg22/d7fffff7g17/7fffdg11/d5ffdfffffffd55fddfddffffffffddg19/7ff",
  "fdfdfffdddffdg13/7fffddd5ffffffffdfddfbff3fffff5g14/dffffffff5ffddg17/bfdffffffffddfdf",
  "fffffff9ff9ff99g10/9ff1ffddfdfffff9g34/7g47/7g11/7g17/7g24/5g16/7ffffff1g16/dfffffdddg",
  "10/9fffff3dffffdffff3g12/1ffff19dg10/5dg121/bffffffff7g11/77g10/7g18/7ffbg22/bg17/bff7",
  "7g20/bf3g22/3fffff337ffff77ffffffffbbf7g14/bfbffff33ffffffffbb3g15/bbfb7fbffbfffffffff",
  "bff7fffdg23/1g16/9bf5fdfffdfffffdfd9ffffff1fffffdfdffb3g16/9ff5fffbfffddg13/5g11/5dfff",
  "ff5fffff7fddf55fffffffbbff7g13/ddfffffff7ffffffffbg17/99fddfbffffffffddf"]

/-- Packed bitset 25 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask25 : Nat := sunMask% [
  "g124/7g28/9g24/dg52/bdg153/bfffffb9fffffdg16/bg29/bg17/bg19/7g80/bg37/7g28/bf5g29/dff9",
  "ff7fff3g10/93g13/7fff7g43/7ffffffffdg32/7g52/77ffff7g29/7g77/7ffffff7g16/7g33/bbbg12/7",
  "fff33g10/7g13/7fff3f7g10/7ffffff7ffffdg24/7ffffdg23/dfffff9g298/7g11/7f5fff3f7fffbg37/",
  "7g58/5g11/5g11/b7ffff5g29/9fffff3g12/dg17/dffffbg45/dg47/bg42/75g16/7fffff75fffff5g45/",
  "dg31/7g22/77ffff7f7g26/bfbg28/7g61/dg34/ddg23/dg23/dg29/dg11/dffdg91/dg27/dg74/dg28/7f",
  "fffff5ffff77g65/7fffff7g17/7g16/5g11/57ffdfdg30/7g14/dg300/7ffffff1g23/ddg10/9fffff3g1",
  "0/7g17/7fdg10/7g143/77g10/7g21/bg44/7g22/7g22/3fffff337g32/bfbffff33fffffffffb3g19/7ff",
  "ffbg12/7g27/7g25/dfffffdfffffffff7g31/5g133/"]

/-- Packed bitset 26 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask26 : Nat := sunMask% [
  "g153/9g23/ddg10/bg41/9dg10/77g21/bf7fffbg16/dbfffffbg46/dg42/bfffffb9fffffdg10/bfffffb",
  "g64/bff7g98/bff7g16/7ffff77g24/dg29/dff9ffffff3g10/9g13/7fff97g16/bg26/7ffffffffdg11/b",
  "g20/7g44/dfffffff3fffff5g12/5g16/7g12/5g10/ddg34/dg17/77ffffb7g47/7fffbbg12/7fff33g23/",
  "7ffff7f7g10/7ffffff7ffffdg23/bfffffdg12/7g10/dffffff7g28/dg268/7g17/7f7g23/5g17/7g33/7",
  "f7fffffdg10/bfffff5g23/b7ffff5g12/7g16/9fffff3g12/dg10/dffffffdffffbg57/bg35/bg43/5g16",
  "/7fffff75fffff5fffffffffdg13/dfffffdg15/dg17/dfffffffdg28/77ffff7f7g23/7g209/dg11/dffd",
  "g14/dg50/dg14/dg10/dg27/dg11/dg61/dfffdg25/7ffffffdffff7g65/dg24/7g16/5g11/dfffdfdffff",
  "fffffdg20/7g14/dg13/7g15/dfdg39/dg29/dg17/9g17/dg145/5g16/7ffffff5g23/dg11/9fffffbg28/",
  "7g12/5g143/77g10/7g18/7ffbg43/7g23/3g22/7fffff337g15/bg18/bffff33g30/7ffffbfffffffffbf",
  "f7g27/7g16/9ff5fffffdfffffdff9ffffff7g10/bg17/9ff5g133/"]

/-- Packed bitset 27 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask27 : Nat := sunMask% [
  "g152/d9g35/bffffffffbffbff9g19/dfffdff9g11/77fffdg17/bf7fff9ffffffdg38/dffdg22/dg23/dg",
  "17/bfffffb9ffffddg14/df9g24/bffbfbg34/bff7g118/7ffff77g14/dfdfffffffdg27/dfdff9ffffff3",
  "g10/95g17/5fff9g12/bg26/7ffffffffdg32/7fffffffdfffffddg28/ddfffffffbfffffdg12/dg37/dff",
  "ddffffbffffffff9ff9df9g11/bfffffbfffdg16/b7g51/bbg12/7fff33ffbffbffff7fffffffffbff3fff",
  "f7f7g10/7ffffff7ffffdg12/7fdffffffff97fdffdg29/97fffffffdffdffdg11/dffdffffffffdfffffd",
  "g253/5g15/df5f7fffdg37/7g33/5fffdfdfdg10/bfffff5g23/b7ffff5g29/9fffff3ffdfffdfdfffdg10",
  "/dffffffdffffbg137/5g14/df7fffff75ffdff5g20/dffdfffffdg15/dg10/dfffffffdfffdfdg29/77ff",
  "ff7f7g10/7g46/7g21/bg119/bg12/bg20/dfffffdffffffffdg29/bg50/dg124/7g17/7ffffdfdfffd7ff",
  "ffdg17/dg42/dg24/7fffdg11/d5ffdfffffffdddffdfdg30/7fffffffffdddffdg13/7g15/dffdg10/dg1",
  "4/dffffffff5ffddg29/dfdffffffff9ff9ff99g10/9ff9g11/9g137/5g16/7ffffff1g22/ddg11/9fffff",
  "bfffffdffff3g12/3ffff5g12/5g143/77g10/7g65/7g21/bf3g22/7fffff37g33/bffffff33ffffffffbb",
  "3g15/bfffffbg15/7fffdg23/5g21/dfffdfffffdffdg38/5fffffffddg124/"]

/-- Packed bitset 28 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask28 : Nat := sunMask% [
  "g124/7g21/bfffffb9g35/b7g34/dfffffbdg16/dg18/7ffffffffdfd7g64/dg40/bfffffb9fffffdg16/b",
  "g29/bg17/bbg18/7g35/7g44/bg37/7ffff77g23/bdg29/dff9ffffff3fdffffffff93g13/7fff3bfffffb",
  "g36/7ffffffffdg32/7g14/dg29/dg128/7g16/7g18/7g15/bbg12/7fff33g10/7g13/7fff3f7g10/7ffff",
  "ff7ffffdg12/7g11/7ffffdg29/97g297/7g11/7f5fff7f7g11/5g23/dfffff7g15/7g17/7fffffffdg16/",
  "5g11/5g11/95ffff5g17/bg11/9fffff3dg11/dg16/9dffffbfffffddg38/dg47/9g42/75g16/7fffff75f",
  "ffff57g28/d7g14/dg14/7g39/77ffff7f7g11/7g16/bg28/7g55/dfffffdffffddg28/ddg23/dg23/dg29",
  "/dg11/dffdffdg26/bg50/dg10/dg27/dg38/dg35/dffdfffffff7g17/7ffffff5ffff77g41/dg23/7ffff",
  "f7g17/7g16/5g11/55ffdfddg29/7g14/dg29/dfddg10/7g23/7g232/7ffffff1g23/dg11/9fffff3g10/3",
  "g17/39g11/5g143/77g10/7g66/7g22/7g22/7fffff337ffff77g26/bffffff33fffffffffb3g18/bfffff",
  "bg12/7g27/7g25/dfffffdfffffffff7g31/5g35/dg11/7ffdff5g26/dg38/dg11/df"]

/-- Packed bitset 29 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask29 : Nat := sunMask% [
  "g126/9ffdg14/dfdfffffd9g14/bfffffdfdddfffdddffffbffdffbdfbffbff9fdfffffffffbffbffffdff",
  "fdff9g11/77fff9g17/bf7fff9g15/ddfffffff77ffffffffdfdg11/dffffdg16/ddg21/bf1g11/7fffffb",
  "fffffb9ffffddffffffffbfffffff9ffffffdfffffd7g10/bffbf3g17/5f7g14/bff7g15/7fffff3g13/7f",
  "fffffffbffffffff7ffffffffbg18/7g19/7g14/bf7ffdf17g14/df9fffffffdg19/dfff5fffdfdff9ffff",
  "ff1fdffffffff95g12/7fff95fffdg17/dg12/ddf7fff5f7fff7ffffdff7fffffffdfffffffff7g11/7fff",
  "ffffffdfffdd5fffffffffdg17/ddfffffff3ffbff5g12/5g10/bfffff7ffffffffdfff7fffffffdffddff",
  "ffb7fdff3dfbffbff9g11/bff9ffbfffdg10/77ffffb7g21/bg13/7g11/7g16/b7fff33fffffbffff7g12/",
  "3ffff7f7fffbffffff7ffffff7fdf9g11/5f7fdf3fffff3fffdfdg13/7fff7f7fdfdfffffff7fff3ffffff",
  "fffdf5fffffffffdg11/dfffffdfff7g127/9ffdg14/dfffdfbff9dfdffdg32/dffbdfffffdfdg14/dffff",
  "ffdffff9ffffffdfffffffdf57g14/df5fffffd7ffdff7ffffffffdfff7fdff77fffdfffffff7fdf5g11/d",
  "g17/5f7fdfdg12/37fdff5g23/b7ffff5g12/7g16/9ffdff3ffffffffdg14/dg11/9g132/7fdff5g14/df7",
  "fffff75ffdff57ffffffffdg10/dffdfffffd7g13/ddg10/dff7fffddfffdfddg11/77g15/777fff7f7g10",
  "/77g11/7fff77g28/7fffffffffbfffffffff7fbffbg116/bg12/bffffff7g13/dfffffdffffffffdg17/b",
  "3g10/bg18/7g16/d7g13/dfffffffdfbdg23/dffddddfffffffff9fffffb9g12/dffdg30/ddfffffddffdd",
  "fffffff7fffff7g11/5ffffdfdfffd5g22/d5g11/ddfffdfdg22/dg24/7fffd5g10/d5ffdfff7fffdddffd",
  "f5dfffffffddg19/d5fdfdfdfffdddfddg13/7g23/3fffffdg14/dfffffbffdffddg29/dfdg14/99g10/9f",
  "f9ffbdfffffff9g30/7fff7f7g27/7g17/7g31/7g22/dg16/bffffff9g22/ddg11/9fffffbffffd9ffffbg",
  "12/9ffffdg12/dg143/77g10/7g14/bfff7ffff77g19/bg17/bff7ffffff7g39/5fffbf15dg21/55dfffdf",
  "dffff9ffff13dffff9dfbf3g15/bfffdfbffdffffffdffbff7fdfdg15/dfffffff5g16/9ff7fdfdf5fffdf",
  "dff9ff7fff5g10/b7g16/9ff5g16/7ffdg12/dffdfdf9fdfffff7g13/bbff7fffffffffdffffdfdffdfb7d",
  "g31/bfbfffdffddf"]

/-- Packed bitset 30 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask30 : Nat := sunMask% [
  "g144/dffffffff9g35/bfffffbffbffbff9g26/9g11/77g21/bf7fffbg70/dg24/7g11/7fffffbfffffb9g",
  "14/bfffffffbg12/dg11/bffbg19/7g16/bff7g44/bffffffff7ffffffffbg38/7g14/bf7ffff77g14/dfb",
  "fffffffdg23/5fffffdff9ffffff3g10/9g13/7fff97g43/7ffffffffdg20/7g11/7g44/dfffffff3fffff",
  "5g12/5g16/7ffffffffdfff7fffffffdffddffffbg14/9g14/dffbfffdg10/77ffffb7g47/7g17/7fff33f",
  "ffffbg17/7ffff7f7g10/7ffffff7g19/dg11/dg15/7fffff7g11/7g13/dg11/dg17/dfff7g249/7g15/df",
  "7g21/dfff7fdfff7g11/7g33/7f7g16/bfffff5g23/b7ffff5g12/7g16/9fffff3g23/dg149/5g14/df7ff",
  "fff75ffdff5fffffffffdg10/dffdfffffdg15/dg10/dffffffdfffffffdg12/7g15/77ffff7f7g10/7g12",
  "/7g53/7ffffbg129/bg20/dfffffdffffffffdg17/bbg10/bg35/dg14/dg38/dfdfffffffffdg53/dfffff",
  "ffdfffdfffffff7g17/7ffffffdg70/dg24/7g16/5ffdffffffffdfffff5g29/d7g10/dffdg14/7g44/dg1",
  "1/ddg29/dg16/99g10/dffffffdg38/7fff7g29/7g17/7g31/7g22/dg23/dg23/dg11/9fffffbfffffdg17",
  "/dg17/dg143/77g10/7g18/7ffff77g40/7ffffff7g39/7fffff37g22/77g11/bffff33ffffffffbg17/bg",
  "18/bff7g19/dfffffff7g16/9ff7fffff5fffffdff9ffffff7g10/bg17/9ff5g133/"]

/-- Packed bitset 31 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask31 : Nat := sunMask% [
  "g126/dffdg16/dffffffdg20/dfddg11/bfffffbffbffbffbg11/bffbg11/dg11/7g28/bg113/bfffffbg1",
  "5/bg55/7g64/bg17/bg55/7ffff17g16/9g35/dffff9ffffff3g10/9g13/7ffff7g52/dg42/dffffdg29/d",
  "fffffffbfffff7g29/7ffffffffdg11/dffdfffffbg14/9g11/bffbg23/bg22/bg42/bffff33fffffbg17/",
  "3ffff7g51/dg47/dg29/dg131/dffdg23/dffdffdg44/dg41/df57g16/5fffffd7g14/dfffffdff7ffffdg",
  "41/7fffffdg12/3ffdff5g23/bfffff5g29/9fffff3g35/dg134/dff5g16/7fffff75ffdff5fffffffffdg",
  "10/dffdfffffdg26/dff7g10/ddg11/7g22/7g12/7g56/bg14/bg136/7g47/3g10/bg36/7g21/dfbg27/dd",
  "dg10/9fffffb9g89/dfffffdg23/dg95/ddfffff5g41/dffdg14/7g56/dg47/9bg10/9g49/7g29/7g17/7g",
  "342/7g41/7g46/5fffff15g22/55ffffdffffff9ffff33fffffdg29/dg16/dg23/5g16/9ffffffdfffffdf",
  "fff9ffffff7g165/"]

/-- Packed bitset 32 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask32 : Nat := sunMask% [
  "g129/dg16/dffffffdg14/bfffffdfddffffddfffffbffdffbffbffbffbg11/bffbg11/dg11/7g65/dg11/",
  "dg58/7fffffbfffffbfffffdfffffffffbg37/3g17/7g35/7fffff3g22/bg17/bg18/7g36/7ffff17g16/9",
  "g35/dg11/1g11/7g17/7g52/dg42/dffffd7g28/dfffffffbfffff7g23/bfffff7ffffffffdg11/dffdfff",
  "ffbffdff3ffbffbff9g11/bffbffbg20/bg22/bg42/bffff33fffffbg17/3ffff7g23/9g11/7fffff7ffff",
  "f3fffdg19/7fffdfdg11/3fffffffffdf7g27/dg155/bffbg41/bg52/5g17/5fffffdfffdg11/dfffffdg1",
  "7/dfdg29/7g18/3fffff5g23/bfffff5g29/9fffff3g35/dg137/5g23/dffdff5fffffffffdg10/dffdfff",
  "ffdg26/dff7g11/dg28/7fffff7g59/7g209/bg10/bg60/bg27/dddg10/9g73/7fffff7g11/7g10/ddg22/",
  "d5g11/dg58/d5g11/7g10/ddfffff5g29/dffffdffffffdffdg14/7g56/dg47/dbg10/dffbg11/bg34/7g2",
  "9/7g17/7g101/dg12/bfffffbffffdbffffbg12/bg161/7g26/bffffffff7g20/bg17/bff7g46/5fffff1g",
  "23/57ffffdffffffbffff13fffffbffff3g41/dg23/5g16/9ffffffdfffffdffff9g18/7g16/bg19/7g22/",
  "bg21/bbg25/7g44/"]

/-- Packed bitset 33 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask33 : Nat := sunMask% [
  "g129/dg14/dfdffffff9g28/dddffffbffdffbdfbffbffbg19/dffffff9g11/77g27/9g48/dg22/dg23/1g",
  "11/7fffffbfffffb9fffffdg29/d7g10/bffbf3g37/7g35/7g26/bg55/7ffff17g14/df9fffffffdg27/df",
  "dff9ffffff1fdffffffff95g16/b5g37/7fffff7ffffffffdff7g44/dg29/dfffffffbg18/dg10/bg26/df",
  "fddffffbffdfffdfbffbff9g11/bfffffbg20/b7g21/bg13/7g29/7fff33fffffbg17/3ffff7fffffbffff",
  "ff7ffffff7g17/7fdg11/dg33/7g13/dg11/dg17/dg253/5g15/df5fffffdg21/dg15/7fdfdg11/dg17/5f",
  "ffffdg12/bfffff5g23/b7ffff5g29/9ffdff3ffffffffdg14/dg11/9g132/7ffff5g14/dffffffff5ffdf",
  "f57g19/dffdfffffd7g14/dg10/dfffffffdfffffddg11/77g15/77ffff7f7g10/77g45/7g24/bg150/dg1",
  "4/dg17/bbg10/bg50/dg124/7fffff7g11/7ffffdfffffd7g22/ddg11/dffffdfdg22/dg24/7fffdg11/d5",
  "ffdfffffffdddffdf5dg28/d7fffffdffffddfddg13/7g29/dg14/dffffffffdffddg29/dfdg14/9bg10/9",
  "ff9g11/9g30/7fff7f7g45/7g54/dg23/dg22/ddg11/9fffffbfffffdffffbg12/9ffffdg12/dg143/77g5",
  "5/bg17/bff7g46/5fffff17dg21/dfffffdfdfffffffff13dffffbdfff3g31/dfffff7fffdg15/dfffffff",
  "5g21/dfffffffdfdff9g17/b7g16/bg136/"]

/-- Packed bitset 34 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask34 : Nat := sunMask% [
  "fbg16/bbfffffbffffbbg23/bg22/bffffffbg22/bg19/ddfffffdffbfdffffbdg21/bbffffdbf9ffdfddf",
  "ffffbffdffbffbbfbfffffbg14/bbfbffdff9g11/7g27/bffffdffdg27/bffffdf9ffffbf5g35/5g10/1ff",
  "fffffffbf31ffff3fffffbffffffdffffffffbg25/b3ffff73ffffb3g10/bbg17/dfffbg17/b3ffffb3g22",
  "/bg17/bg11/b7g17/3g22/bf7ffff17ffdg12/b9ffffdg22/ddffffffdffff9dfffdf17fffb77fff9f7fff",
  "ffffffd5ffffb7fffdfffffdffffffff7g11/dfffd55fffffffffd5ffffff5g15/dffffffddg16/5ffffdd",
  "g10/d57g15/df7fffff3fffff7fffffdffbdf3fffffffff9fffffff5g20/dffdfffbfbffdff3ffbbfbfff9",
  "fbffffffffbfffffbbfffffff3g11/bg52/bg12/bffff33ffbff3g14/bf33ffbf7fffbff7fffff7g10/9g1",
  "1/3fffff7fffff3fffdg23/dfdfffffdfffdf1fffff5fffffdfffffffffdf5fffffffffdfffffdg128/bg7",
  "1/bg23/bfffffbfffffbg16/5g17/5fffffdfffdg35/df5g11/dg17/7fffdg14/3fffff5g26/dff5ffffff",
  "ffbfffffdff9g11/9fffff3ffbff1fffff3ffffffff9g11/bff1g137/5ffdg23/dff5g20/dffdfffdddg26",
  "/ddf7ffffffffdffdg26/bf7fffff7g21/bg47/bf7fffffffffbg98/bffffffffbffbffffffffbg12/bfff",
  "fff5fffffffffbbdg10/9ffffdg11/bffffff9bg10/bffffdg24/d9ffffb7fff9fffffdffffffbffffffbg",
  "10/b3g10/91g16/bg54/7g10/dfffffff7ffff77fffffdg10/7fffff5ffffffdg16/ddffffdfffffddffff",
  "5g23/5g12/5g16/d5g10/d5g10/dffffff5g27/dddfffffffffdd5fffddg42/5ffffffffbg11/bfffffdff",
  "dg29/dffffffffbff1fffbg10/9ffbffbbfbfffff1g33/b7fffbbg16/bbg17/bffffff7fffbbfffffbg17/",
  "bffffbg37/dg29/dg11/dbfffffbffffdbffffbg11/9bfffffbg146/dffdfffffdg26/bg11/dffdfffffff",
  "fdfffffbffdg14/9g11/bg36/b5ffffb1ffffff7fffffffffbfffffddg10/9dfffff33fff9f3fff993g15/",
  "bfbfffff7fffdfffffbf3ffffd5fffffdfffffffffbfffffb5g16/bffffdfddffffdffff9dfffffffffbbf",
  "3fff9d3ffffffff9ff7fffbffffbffffffdf7fffff7ffffdfffdffdffb9f1ffff9fffbbbg15/bbg10/dfdf",
  "fffdf9ffdff3g20/bff3ffffffffbff7ffdffdff"]

/-- Packed bitset 35 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask35 : Nat := sunMask% [
  "g30/bbg23/bg22/bg29/bg19/ddffffffffbfffffffdg21/bg13/ddfffffbffdffbffbg29/dff9g11/7g32",
  "/dffdg41/dg35/dg10/1fffffffffbf3fffffbfffffbffffffdffffffffbg32/bffffbg34/bg47/bg17/bg",
  "53/bffffff1g17/9g27/dfffffffdffff9ffffff1g10/9g11/dfffffb7fffdg96/dg11/dg17/dfffffffbg",
  "27/9fffffffdg20/dffdfffbfbffdffbffbbfbfff9g10/bfffffbbg19/bg52/bg17/33fffffbg17/3ffff7",
  "g12/7g10/9g11/3fffff7fffff7fffdg23/dfdg11/3g11/dfffffffffdg11/dfffffdg253/5g17/5fffffd",
  "fffdg35/dfdg29/7fffdg14/bfffff5g29/5g29/9fffff3g35/9g137/5g26/dff5g20/dffdfffdfdg26/dd",
  "f7ffffffffdffdg26/bf7fffff7g69/bg11/bg119/bg12/bffffffdg22/bg23/bbg10/bg29/dfffffbg139",
  "/7fffff7g22/dg23/ddg11/dffffdg53/d5g11/7g10/dffffff5g40/ddfffdg43/5ffffffffbg17/dg32/d",
  "ffffffffbff9fffbg10/9ffbg11/9g34/7g47/7g101/dg12/bfffffbffffdbffffbg12/bg188/bg29/bg17",
  "/bg49/5fffff3g23/dg17/33fffffbffffbg41/dg23/5g21/dfffffffdffffdg55/7ffffdfffffffffbfff",
  "ffff9fffbbbg15/bbg12/dffffdfdffdff7g32/bfffffdffdff"]

/-- Packed bitset 36 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask36 : Nat := sunMask% [
  "g25/bffffbbg23/bg52/bg29/bfffffffdg21/bffffffffbffffddfffffbffdffbffbffbfffffbg20/dffd",
  "g44/dffdg41/dg58/7g11/bg15/bg25/bg11/bg52/b3fffffbg22/bg78/1g17/9g35/dg11/1g23/5g144/b",
  "fffff7g21/9fffffff7g20/dffdfffffbffdff3ffbffbfff9fbg14/bbfffffffbg77/bffff33fffffbg16/",
  "73g28/9g11/3fffff7fffff7g27/dg11/df1g33/dfffffdg200/bg52/5g23/dfffdg35/df5g33/dg14/bff",
  "fff5g29/5g29/9fffff3g11/3g23/9g137/5g26/dff5g20/dffdfffffdg26/dff7ffffffffdffdg26/bf7f",
  "ffff7g81/bg119/bg42/bg23/bbg41/bffffbg24/bg10/bbg94/dg13/7g16/7fffff5g29/dffffffdg28/5",
  "g29/d7g11/7g10/dffffff7g40/dffffdg43/7g26/dg48/bg10/dffbg11/bg34/7g47/7g333/bg11/dg11/",
  "dfffffbffdg14/9g49/dfffff1g41/33fffffbffffb3g40/dg16/bfffffb5g16/bg12/dg22/bg17/bg34/b",
  "bffffffbg21/bbg25/7g23/7ffffffffbg11/"]

/-- Packed bitset 37 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask37 : Nat := sunMask% [
  "g25/bffffbbg23/bg29/bg22/bg29/bffffffbdg21/bbfffffffbffdfddfffffbffdffbffbffffffffbg14",
  "/bbffffdffdg44/dffdg32/dfdffffffdg58/7g59/7g59/3fffffbg101/5g53/dg11/1fffff7g17/dg144/",
  "bfffff7g11/3g17/7g20/dffdffffffffdff3ffbffffff9fbg14/bbfffffff3g77/bffff33fffff3g17/bg",
  "28/dg11/3g11/3g27/dg11/df1g11/dg21/dfffffdg128/bg71/bg52/7g27/dg35/df7g33/dg20/5g26/df",
  "f5ffffffffbffffffffbg11/9fffff3ffbff1fffff3g20/bff1g137/5ffdg23/dff5g20/dffdg32/ddg10/",
  "dffdg26/bf7g87/bg119/bg19/dg131/bg131/5g29/dffffffdffffdg23/dg12/5g16/d7g11/7g17/7g40/",
  "d7fffddg42/7g26/dffdg29/dg11/1fffbg10/dffbg11/9g38/bbg16/bbg24/7fffbffffffbg17/bffffbg",
  "263/dg35/bg11/dg35/9g11/bg43/9g41/33fffff3ffff9bg23/7g16/dg23/5g29/dg22/ddfffffffffdg4",
  "1/bffbffffbfffbbbg16/bg19/bfffff3g32/bff7ffffffff"]

/-- Packed bitset 38 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask38 : Nat := sunMask% [
  "g25/bfffffbg23/bg29/bg22/bg29/bfffffffdg21/bg13/ddfffffbffdffbffbffffffffbg14/bfffffdf",
  "f9g44/dffdg32/dfdffffffdg35/5g10/9fffffffffbf3fffff3fffffbffffffdg41/3g63/bg23/bg78/5g",
  "17/9g35/dfffffdfffff1fffff7g162/bfffff7ffffffffbff3fffffffff9fffffff7g20/dffdfffffbffd",
  "ff3ffbffffff9fbg15/bg85/bffff33fffff3g17/bg17/7g10/9g11/3fffff7fffff7fffdg23/dg11/df1f",
  "ffffdg15/dg11/dfffffdg253/5g23/dfffdg35/dfdg33/dg20/5g26/dff5ffffffffbfffffdff9g11/9ff",
  "fff3ffbff1fffff3ffffffff9g11/bff1g137/5ffdg23/dff5g20/dffdg32/ddg10/dffdg236/bg29/bg12",
  "/dffffdg11/bffffffdg16/dg35/dfffffdg151/7fffff5ffffffdg16/ddg10/ddffff5g36/5g16/dg12/7",
  "g10/dffffff7g28/dg11/d7fffdg43/5g26/dg32/dg11/1fffbg10/dffbg11/9g39/bg16/bbg28/bffffff",
  "bg17/bg304/bg29/bg17/bg54/b9ffffff7fffffffffbffffffdg11/dfffff33fffff3fffbfbg15/bfbfff",
  "ff7g16/ddg22/5g21/dffdffffdg18/7fffdg10/dg18/df7g10/dfffdfffffbff7ffff9ffffbbg15/bbg19",
  "/dffdff7g32/bff7ffdffdff"]

/-- Packed bitset 39 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask39 : Nat := sunMask% [
  "7fff3f3fff3f7fffffffff3fbbff7fbbffff7fff7g14/bffbg11/7fffffff3fff7f3fffbg13/7fffffbg17",
  "/bf9ddfffddffbfffbf9f9fffbf9bg28/ddffffbbbfdff99f9fdfff9fffbg13/9f99ffdff9ffffffff7ff7",
  "7fbf9d9ffff7fffffffffbbf5f39975f5dfd5g31/5f959f9ff5g22/ddfffffffffdf5g10/9bffffffffbfb",
  "9ffbfbfffffbbfffffdg16/9g11/ddg11/bffbg11/9fbbg20/7bff7g13/7ff7ffffff7g10/77g16/bg17/7",
  "fffffbff7bffbg16/bfffbff7fffffff7bf7ff3f37ff5f57ffffffff9b9fffbg29/dfdffff91fffdf1ffff",
  "f77ff39g11/d7fffff1fff9bg10/7bff3fffffbf7fffff3dff3f3bff7fb9ffff7dff7g14/9ffbfdfffffff",
  "ff7fffffbf5fff7f5dg16/1fffff9bffff5dfffffffbbffffddffffffffdffdffffffff9fbdfddfddg13/d",
  "ff9bfdffddffbf99fdfff9f9ff99f99g10/bbffff9ffdg14/7ffb7fffffff7f7g21/7ff77g15/bbg10/7f7",
  "f7f33bf3f737g13/bf33ffff3fffbf337ffff7fffbf33fff113f5f55ffff333f5d7fffff737f5df5g17/bb",
  "fdfdffff9393f7f33bf5f557f59ffbfffffffdd75ffff9bffdf5f7fddg252/5f7f7f7fffff5f5f5f5f7f7f",
  "5fffffff5g27/7f5fdfdfff7f5f5g21/5fffdf5f5g16/1dffff7ff7ff77f5ffffffff35f7ff5g14/dff9g1",
  "1/95ffff1df5fff5f5fffdfffffffdffbffdff9fffff1dg127/7fff7fff757f5f5fffffffff5d7fff7f777",
  "f5ff57g19/dfddffff5d7fffffff7f7f7ffdg10/ddf5ffffddffdfdg12/33fffffff7f7fff3f33ff3f3f7f",
  "bfbffffff77g15/bbg10/3fff7ff7bfffffff7g13/bfffffffffbf7f7f7ff7ffffffffbfbbffffffffbfbb",
  "bfbfbfffffbbg23/bbfffffffffbfbg10/bbg25/bg11/7bffff3ff3bf5ff7fffdf39f19ffdf39f3ff5dffd",
  "g14/9fbbffffffffbfbbf5ff3bfffffffbfffbffffffff9ffffdfffffdff7df5fffdg124/77ffff77fffd5",
  "ffffd5ffffff7fffd75ffffd5g15/ddg10/dddfffdddg22/dg10/d57g10/77f7fdd5f7fd5ffffd55f5ddff",
  "fffdfdfddf5dg27/df5ffff7ffffd55f7dg13/7ff5ffdfffffffffdf5dfffffff3ff13f5fffff3g14/75f5",
  "dffdg13/d9fdfffffffffdfd5f5fffdf1ff11f19g10/9ff9g11/95g11/bfffffffdf7ffffdff7ff9ffff39",
  "g22/d9g11/b7fffffffffbfff7fb9ffbffffffff97fffff7ffffbff7fddffffffff7g21/7f7ff9f3dg20/d",
  "ddfffffddfff199ffff19fff791ffbffbfffffffff33ffff19ffff515ffdf55g125/bf3ff73f7ff7ff3ff7",
  "3fffffff3ff7ff7ff7g18/bg11/3f7ff7bfbff7ff3fffbfffffffbg29/bfbfff7f7g10/b7fffbb337ffff7",
  "7g26/b7fff7f33ffffffff3bg11/bfbffbffbffbb33g11/77fffdfdfdf5dg16/57g20/dffdffffdddffdff",
  "dg10/77fddffdfffffffdf75ffff5dffffffffddf77ffff7ff3f951fdffdff3d959fffffff3bb77f5df55g",
  "26/d9dffdfb59g31/bfb77ffffddf"]

/-- Packed bitset 40 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask40 : Nat := sunMask% [
  "g128/ddg16/bfffff9g29/ddffffbbffffffff9fdfff9g17/dffdffdffbg16/ddg22/d7fffdfdg38/dffdg",
  "23/dg22/dg17/bfffffbffffffdg44/bg39/7g23/7g11/7g44/bg37/7ffff77g14/dg35/dfdffff93fffff",
  "1g10/9g11/dffffff7fff9g15/7g23/7ffffffffdff7g29/7fffffffdfffffddg16/dfffff9g135/7g35/7",
  "g15/bbg10/7f7fff33ffbffbg14/bfffffff7fffbfbbg12/7ffffdg12/7g11/7ffffdg29/97ffffbfffffd",
  "g23/bg262/5f7fffffffff5f5fff7f7fffdfffffff5g27/7f7fffdg29/7fffdfdfdg16/5g14/dffffffff7",
  "5ffff5g17/bg11/97ffff9dfdfffdfdfffdfffffffdfffffdff9fffffbg136/757g13/df7fffff77ffdff5",
  "7g27/5f7g25/ddg10/dfdg29/7fffff7f7g11/7g16/bg10/7g159/bg33/dffffffffbfffffdffdg26/bg29",
  "/dg266/7fffdf7fffffffffddffdfffffffdfdfddfddg27/df7fffffffffdddffdg16/dffdg23/7g23/7ff",
  "dg17/dg23/dfffffdg11/dg147/7g21/7f7ffff7g22/ddg10/19fffff1g28/79g143/77g11/7g10/7g44/b",
  "g17/bg49/7ffffb377ffff77g26/b7fffff33ffffffffbbg19/bffbffbg11/77fffdg23/57g20/dffdffff",
  "fddffdg37/dg23/57g10/ddffffffffbff7fddfd5g26/dfffffff5g32/bg11/"]

/-- Packed bitset 41 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask41 : Nat := sunMask% [
  "g128/ddg14/dfdfffffdg29/ddfffffbbffff99fbfffffffffbg15/ddffdff9g11/77fff9dg16/bf7fff9f",
  "fffffd7g40/dg22/ddg11/dg10/9g12/dffffbfffffbffffffdg29/dg11/bg39/bff7g35/7g82/7ffff37g",
  "14/df9g35/dffff9ffffff1g10/9g11/dffffff5fff9g33/7fffff7ffffffffdff7g29/7g14/dg29/dffff",
  "fffbg15/dffdffffffff9g28/dffddffbfbbfffff9f9ff99ff9g10/bfffffbffdg17/b7g35/7g15/bbg12/",
  "7fff33ffbffbg14/bff3ffff7fffbfbbfffff7ffffff3g17/7fdfffffffff7fdg21/bfdfffffffff3fffff",
  "bfdfffffffffbfffffffdg11/dfffffdg253/5g11/5fffdf5f7fffdfffffff5g29/7fffdg29/5fffdfdfdg",
  "16/5g24/7ffff5g17/bg11/97ffff1dfdfffdfffffdg16/9fffffbg132/7ffff5g14/dg11/dff57g19/dff",
  "dfffffd7g14/dg10/ddffffffddffdfdg12/77g15/77ffff7f7g10/77g67/bg81/bg37/bg12/bg20/dffff",
  "ffffbfffffdffdg26/bffffffffbg20/dg14/dfffffdg124/7fffff7g22/dfffffffdg15/ddg11/dffffdd",
  "dg22/dg24/7fffdg11/d5ffdfffffffdfdffdf5dg29/7fffffffffdddffdg13/7g29/5g26/ddg29/dfdfff",
  "fffff9ff9bff9g10/9ff9g11/9g30/7g81/7g41/7g29/ddg11/9fffff9fffffdg17/3ffff59g11/5g126/b",
  "g53/bg17/bfbg17/bg49/7ffffb3ffffff7g27/bffffff33fffffffffbg19/bg18/7fffdg23/5g21/dffff",
  "fffdfdffdg46/ddg23/df5fffffffffbff7g32/dfffffff5g32/bffffffffddf"]

/-- Packed bitset 42 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask42 : Nat := sunMask% [
  "ffff3g17/bfbbff7ffbffffffff7g29/7fffffffbfffffffffbg19/bg19/9fffffffffbfffbf9fbg35/ddf",
  "ffffbbfdff9ffbfdfffffffbg13/bfbfffdff9g11/7ffffddg24/dfdffddg87/9fffffffffbfb9ffbfbfff",
  "ffbffffffdg28/dg12/bg16/bbg24/7g23/7g11/7g71/7g15/3g15/9bbg35/dffff95fffdf1fffff7ffff9",
  "g11/dffffffbfff9g254/b7g35/7g29/7fff33bfbf737g13/bfbbg11/77g10/77fff17fffff7ffffb37fdf",
  "7fffff7f7fdff7g20/dfdfffff7f7fff3bffff577g13/dg11/dfff7g255/5g11/5g11/5fffffff5g27/7f5",
  "fdfdfffff5f5g25/dfffdg16/5fffff7g18/5ffff5g14/dff9g11/95ffff1ffffff5fffffdfffffffdffbf",
  "ffffbfffff1dg131/7ffff5ffdg11/ddg10/dff57g19/dffdffffff7g25/ddg26/7g23/7g11/7g87/bg15/",
  "bfbg43/bg11/bg25/bg23/dfffffffff9fddfffffdffffdfffdg14/dg14/bfdg35/dfffdg130/7fffff7ff",
  "fff5g16/dfdffffddg16/dg10/dddfffddg35/5g12/7ffffdfffff7ffffd57fdfffffffdfdffff5dg27/df",
  "5fffffffffdddffdg52/bg15/7fdg30/dff7fffffffbff33ff9g10/dffbg11/b7g11/bg17/7ffbfffffbg3",
  "5/bg10/bfff7ffbg26/7g11/7g21/7f7fffffdg21/dg11/5f9fffffbfffff1g29/5g131/bg83/bfffffffb",
  "g54/b3ffffff7g27/b7fffff33fffffffffbg19/bfffff7g11/77fffdg23/5g21/dffdffffdffffdffdg10",
  "/77ffdffdfffffffdg26/7ffffdfffdffdffbdf5fffffffffbbfffdffdg27/dfdffdfb5g32/bff7fffffff",
  "f"]

/-- Packed bitset 43 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask43 : Nat := sunMask% [
  "7fff7f3fff7g13/bbff7ffbffff7fff7g37/7fff7g25/bg17/bf9g15/9fbfffffdg29/ddg11/9df9fdg23/",
  "99ffdffbg17/dg21/dffdf7ffddg34/7fffff5g22/ddg22/9fffffffffbfb9ffffbfffffbffffffdg28/dg",
  "51/7fff7g23/7g10/77g16/bg23/bfffbg23/bg10/7fffff3f3fffffdfffffffff9bbg35/dffff91fffff1",
  "fffff7ffff9g11/dffffffdfff9g251/7fff7g31/7ff77g27/7fffff33ffbffbg14/bg11/bfbbg11/77fff",
  "117fffd5ffffbb7fff7fffff7f7ffff7g22/dfffff7dffff3bffff557g21/9bffffdg257/5f7fffffffff5",
  "f5fff7f7fff5fffffff5g27/7fffffdfffff5f5g21/dfffdfdfdg16/1fffff7ff7fff7f5fffffffff5f7ff",
  "5g29/9fffffddf5fff5fffffdfffffffdffffffff9fffffbg136/757fdfdfffffffff5d7fffff7fff7ff57",
  "g27/5fffffffff7f7f7g65/7g11/7g16/bg17/7g50/bfbfffffffffbfbfffbfbg41/bg39/bg11/7fffff3f",
  "fbffdff7fffffbdf5bfffffbffffdfffdg26/bfbfffff3g21/bg10/dfffdg250/77f7fff7fffd5ffffdd5f",
  "5dffffffdfdfdffddg27/dg11/dddffdg19/dg20/3ffb7fdfffff3g15/5fdfffdg26/dffffffffdf1ff35f",
  "f9g10/dg14/bg20/dg12/9fffffdg22/dbg11/bg10/bffffff9g11/9g11/bg14/7g21/7f7ff9ffdg21/ddf",
  "ffffdffff3ffffff5fffffffffbg18/ddg140/bg11/bg77/bg31/bg22/b3f7ffff77g26/b7fffff33fffff",
  "ffffbg19/bffbbbg12/77fffdfffffdg17/5g21/dffdffffddfffdg13/77ffdffdg15/ddg20/3ffdffdffd",
  "ffbdfdfffffffffbffff5ffdg27/dfdfffffdg32/bg11/"]

/-- Packed bitset 44 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask44 : Nat := sunMask% [
  "33bb7f7ff77fb3b77fbfbbbfb3b77ff3bf3f33b33f33b33f77ffffbbbbbfbfbbff77f77fb3b33f3ff33ff3",
  "ff3fffffffbfbbffffffffbbffff33f73f9bd99fdfffdfdddddfbd999f999d9fffdf9fffffff9999ffbbbf",
  "ffbfbfbf9999ffdf999fd999bf9dd99ff9f99fbbbbbfdf99ffbbbfffd99dff99f99f5755df7f75dfdddddf",
  "7555dfd555dff5ffdf5575df755ddf777fffdddddfddfdff7777ff5555ff755ddfffffff5555dg19/75f5d",
  "f1313ff5f75ffb33fff3511ff3337fff99fff1171ff5151ff777fff9999ffffffff5757ff1191ff1571fff",
  "1ffff1111ff9d99ffffffff33b3ff91f1ff13111fffffff9115df77333f91151ff33fff55755f15115f333",
  "fbffffffff9dfff53311f55557f9df99ff1f11f11115g13/11997f11f11f131f3f5f7f7ff15fffffffff11",
  "1f3fff5f3f333f3f333f3f337fbfd9ffbfb99fff571f3f111f3f155ffff1ff7f555f7f9d9fffbbbfffbfdf",
  "7f19ff3g122/bf1ff5ff5ffb1f5ff35f1ff99fdfff1ffff19f1ff11f9ff77ffff99fbffd9f9fff3f1ff11f",
  "1ff15fffff1f9ff11f9ffbffffffbfbff51f1ff33fbff13111f5f755f93955fffffff1357fff31f1f5f755",
  "f13111f333fbf9bd99f9b99ff53111f1b133f17511fffffff9b999f9f99ffffffff13915ff3f11f1f715f5",
  "f755fbf15ff3f117f5f55ffff1f5f1f31ff1f11df3fffff9f99df9fd9ffdf555f1f197f5f555ffff1ff1f5",
  "15fdfddffbfbbff1f915f1ff17f33333f7f777ffb377fbf333f33373ff33f3fffffff3333ff33bffffffff",
  "fbbbbff7333bff3337fbffbbff3f33f33333fbffbffbbbbff73b37f3bf33g127/5f7f5fdf5f5f775f5fdfd",
  "ffff75f5f577f5f5f5f5f777fffdfdfdfdfdfff5f5f5f575f7f575f5ff7ff5f577f5g13/57ff5f57ff5fff",
  "ffff5f757f99155f35111f111f1ff11f1f1531ff111f1f37bfbf99999fffffff53191ff1113f1d511ff9f9",
  "9f11111f9dd9ffbfbbff11f15g128/3913fdff57fd19fff7df13f51953ff7ff7f71b13f55913f73bfbffff",
  "fffdfb9ff53933fd1913f55d93ff1f13f5193bfdd99g14/5ff13f37911fdffdffd5955f359f9f15951ffd9",
  "f9f15f11f3d911f37bfff9d999fffffff5791ff55f13ffffffff5f1ff17931fbf99ffbfbbff9d99df15f51",
  "f3f373f7f77ffbf377f3f773f3f373fff7fffff37ff3f3f3f3f3fbfbfffbfbfbfff7f373fff373f3f773ff",
  "ff73f3f373fffffffbfbfff3fbfff3ff7ff17133f5ff75f9d775f35531f5d171ff5ffff55331f15131f373",
  "fbffdfb9f9d9bff77333f55577ffffffff5f31f151b1fbfbbffffbbff5ff75f15fb1g121/13199f5f75df9",
  "115dfffffff11159fff1f9f11319f5555df333fbf99d99f9999ff5319df1111bff5f19ff1f1ff11319f9d9",
  "9ffbbfbff55d5ffb3f3bf13911f5ff55fb195ffb5951f11951ff99fff91b11f119fff33bfbf99b99fb999f",
  "f53911f99b9bf1fd11ff1f13f31919f9d99ffbbbbff11bf5fffffff37bb3f5ffd7f91bdff359d1ffffffff",
  "19f1f99b99f11991ff3bfbffffffffddfff739d5ff1997f15f91ff1f93f1d991f9f99ffbbbbff11995f1ff",
  "f1ffffd1f5f755f91355f3db53f99bd9ff1bf1fffffff11f51f333fff99bd9f9bbdff7337ff11353f957f5",
  "ff9fdff15f51f9dbfffbbbfff11b75f99ff9f57755f5f755fb9f55f3f11ff11151ff15f1f31313f11f11f3",
  "33fbf99999fff9fff53119f11913f15d13ff3f1fff9b99fffffffbbffff11915f13f11f57f5ff5ff5ffd5f",
  "5fffdf5ff55f5fffdffff55f5ff55f5ff77g10/ddfdff57f5ffddfdff55f5fff7f7ff55f5g14/d5f5ff5df",
  "5ff13511f5f755f93155fffffff1b151ffffffff3391f13111f33bfbf9b999f9ff9fff3111f33733f17511",
  "ffbf11f13311f9f99ffbbbbff33f37f93f1ff77555ffff5dfb115ff7f5g10/31f1ff1315f3f193f333fffb",
  "9999fb9d9ff7755ffb1113fbd511ff9f91f31f91fffffffbbfbff31915f39f91f77555ffffddff5d55f7f5",
  "f5f55555fff5f5f5575ffd7555f777fffddddffffddff57f55f55557f55d55ffdfddf555d5fdddffffffff",
  "f55d55fd5f55ff351ff5f75ff9135ff3551ff1515fff31fff1139ff999fff333g16/311ff1111ff155ffff",
  "3f3ff3333g14/33f7ff1ff1ff"]

/-- Packed bitset 45 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask45 : Nat := sunMask% [
  "33b37f7ff77fb3b77fbfbbbf33b77ff3bf3f33b33f33b33f77ffffbbbbbfbbbbff77f77f33b33f3ff33ff3",
  "ff3fffffffbfbbffffffffbbffff33f73f9b999fdfffdfdddddfbd999f999d9fff9f9fffffff9999ffbbbf",
  "ffbfbfbf9999ffdb999f9999bf9dd99ff9f99fbbbbbf9f99ffbbbfff999dff99f99f5755df7f75dfdddddf",
  "7555df5555dff5ffdf5575df7555df777fffdddddfddfdff7777ff5555ff7555dfffffff5555dg19/75f5d",
  "f1313ff5f75ffb33fff3511ff3337fff99fff1171ff1151ff777fff9999ffffffff5757ff1111ff1571fff",
  "1ffff1111ff9d99ffffffff33b3ff11f1ff13111fffffff91155f37333f11151ff33fff55755f11115f333",
  "fbffffffff9dfff53311f55557f9df99ff1f11f11115g13/11917f11f11f131f3f5f7f7ff11fffffffff11",
  "1f3fff1f3f333f3f333f3f337fbf99ffbfb99fff531f3f111f3f155ffff1ff7f555f7f9d9fffbbbfff3fdf",
  "7f11ff3g122/3f1ff5ff5ffb1f5ff35f1ff99fdfff1ffff11f1ff11f1ff77ffff99fbff99f9fff3f1ff11f",
  "1ff15fffff1f1ff11f1ffbffffffbfbff11f1ff33f3ff13111f5f755f93155fffffff1317fff31f1f5f755",
  "f13111f333fbf9bd99f9b99ff53111f13133f17511fffffff9b999f9f99ffffffff13915ff3f11f1f315f5",
  "f755fbf15ff3f117f5f55ffff1f5f1f31ff1f115f3fffff9f99df9fd9ff5f555f1f117f5f555ffff1ff1f5",
  "15fdfddffbfbbff1f915f1ff17f33333f7f777ff3377f37333f33373ff33f3fffffff3333ff333ffffffff",
  "fbbbbff73333ff3337fbffbbff3f33f33333fbffbffbbbbff33b37f33f33g127/5f7f5fdf5f5f775f5fdfd",
  "ffff75f5f577f5f575f5f777fffdfdfdfdfdfff5f5f5f575f7f575f5ff7ff5f577f5g13/57ff5f57ff5fff",
  "ffff5f757f91155f35111f111f1ff11f1f1131ff111f1f333fbf99999fffffff53111ff1113f15511ff9f9",
  "9f11111f9dd9ffbbbbff11f15g128/3913f5ff57fd19fff75f13f51953ff7ff7f71b13f51913f73bfbffff",
  "fffdfb9ff53933f51913f55d13ff1f13f51933fdd99g14/5ff13f37911fdffdff95955f359f1f15951ffd9",
  "f9f15f11f35911f37bfff9d999fffffff5791ff15f13ffffffff5f1ff17931fbf99ffbfbbff9d99df15f51",
  "f3f373f7f777fbf377f3f373f3f373fff3fffff37ff3f373f3f3fbfbfffbfbfbfff7f373fff373f3f773ff",
  "ff73f3f373fffffffbfbfff3fbf7f3ff7ff17133f5f775f95375f35131f15171ff5ffff15331f15131f373",
  "fbffdfb9f9d9bff77333f55577ffffffff5f31f15131fbfbbffffbbff5ff75f15f31g121/13119f5f75df9",
  "115dfffffff11159fff1f9f11319f5555df333fbf99d99f9999ff5311df1111bff5f19ff1f1ff11319f9d9",
  "9ffbbfbff55d5ff33f3bf13911f5ff55fb195ff35951f11951ff99fff11b11f119fff33bfbf99b99fb999f",
  "f53911f99b9bf1fd11ff1f13f31911f9d99ffbbbbff11bf5fffffff33bb3f5ffd7f91bdff359d1ffffffff",
  "19f1f99b99f11991ff3bfbffffffffddfff739d5ff1997f15f91ff1f93f11991f9f99ffbbbbff11995f1ff",
  "f1ffff51f5f755f91355f35353f99bd9ff13f1fffffff11f51f333fff99bd9f9bbdff7337ff11353f157f5",
  "ff9fdff11f51f9dbfffbbbfff11b75f99ff9f57755f5f755fb1f55f3f11ff11151ff15f1f31313f11f11f3",
  "33fbf99999fff9fff53111f11113f15513ff3f1fff9b99fffffffbbffff11915f13f11f57f5ff5ff5ffd5f",
  "5ff75f5ff55f5fff5ffff55f5ff55f5ff77g10/ddfdff57f5ffddfdff55f5fff7f7ff55f5g14/55f5ff55f",
  "5ff13111f5f755f93155fffffff13151ffffffff3311f13111f333fbf9b999f9bf9fff3111f33733f17511",
  "ff3f11f13311f9f99ffbbbbff33f37f13f1ff77555f7f755fb115ff7f5g10/31f1ff1315f3f113f333fffb",
  "9999fb9d9ff7755ff31113f35511ff1f11f31f11fffffffbbfbff31915f31f11f77555ffffddff5555f7f5",
  "f5f55555fff5f5f5575ff57555f777fffddddffffddff57f55f55557f55555ffdfddf55555fdddffffffff",
  "f55d55f55f55ff311ff5f75ff9135ff3511ff1115fff31fff1131ff999fff333g16/311ff1111ff155ffff",
  "3f3ff3333g14/33f7ff1ff1ff"]

/-- Packed bitset 46 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask46 : Nat := sunMask% [
  "7fbf7f7fff7fbbffffffbbbfbbbf7ffbbfbf7fff7fffffff7fffffffbbg11/77fffffff3ff77fffff3g19/",
  "bbg16/dfffdfffffffbd999f99bfffffdfbg13/bbbfffffffff9999ffffffffddf9ff9fdf9fffffbfbbbbf",
  "fffffffbbbfffd9bdffffffff7f77ff7f7ddffddddf7d55dfff77fffdffdf7ffddfffffff7f7g17/77ff7d",
  "75ffff5fdg39/bbg14/bfb9ffbfbfffff9fffdffdg16/9dg10/dfffdfddff9ffbffffffffbfbbff9fb9fff",
  "fffffbfbbffffffff7bg10/bbf7ffffffffbbf7g21/bg22/7ff7ffbffbfffbf3ff7bfbg15/bfbfffffffff",
  "b3fff7fffffff5fffffffff9bbg21/3b7fffffffffbfdfffff1fff9d1fffff7ffffdffff7f7fff9dbffffb",
  "ffffbfdg249/7f3f3f5fff5g13/1f7fffff5f5f5fff5fffffff7f7fffdfdg11/5f1f1f1f3f1f5f3fffffff",
  "bfbfffbfbfffffffff1f9g11/737fff755fff55ffff337fff77ffff5f5ffff5g16/bbffffdbffff7d5fff3",
  "97fff555g16/dffffbbffff9f5g253/5f7f7fff7fdf7f5f5fffffffff7fffffff5fffffffff7fffffdg11/",
  "7f5fdf5fffff5f5fffff5fff7g15/5fff5g15/75ff9f75df3f351f1fbfffff3f1f5ff5ffffffff7fffffdf",
  "bdg10/3d1fff353f1f751ffffd9f7f77ff9ffdffbfbfff7ffd5g128/bf33fdff57fd9ffff7df1ff59b77ff",
  "fff7f7ff57fffffff7bbfbg14/bd33fdfd57f7ffb7ffbf33fffbbbg28/33ffffffffddddffd9f9ffdb77ff",
  "d9fdffffd5fffffffffbffffd99g10/91fffff13ffffffffdf7ffffb3bfffb9g22/bfbg13/bfffbfbfbg23",
  "/bfbfffffffbfbfffffbfbg11/bfffffffffbfbfffffffbfbfffbfbfffffffff7fff7f7ff77f9df7df3df3",
  "1f5dff7ffdffff5fff5fffffff3fffbffdfbff9dfffffff33f5ff77ffffffffdf3ffbffbbfbffbfffffbff",
  "5ff75g248/bb77f5ffd5fb9d5ffbd955f19f7ffff9fffdffddffffffffbbffff9bdffbbbffffb9f5ffffff",
  "f9fdddff9f5fffbb7ffffffffbbbfff19ff7g19/b9ffffbdg11/bff9fffffdffffffffbffbg14/bffdffff",
  "fffbffb9ff9fbffffffffbffbffffffffbffbg12/bfdfffff9977ff7df77ff9bffff9ff3g13/3b3fffdfbf",
  "fffbbffffbb7ffffffff9fff7ff9ffffbff7bf9dbffffbbfff19b77fffffffff777ffffffff9fddfffffff",
  "fd777ff95f9fffff7ffffffffb7fbfffffffff9ffffb159ffdb5bffffffffbf7g15/bfffffdd5dg131/bfd",
  "ffddf9fdddfffffffdg14/dg14/df9dff9fffffff9f9fbfffbfdfddfffffd9fbfbfbf9ffdffffbfffbg20/",
  "7ffff77g16/7f7ffff77g27/77ffff777g11/7f7g17/7ff77fffffffff777ffffddffddfdffffffffdf77f",
  "ff5f7g19/ddddffffddfffff5g11/77ffdffdfff7fffdg12/dd5dffffffffbf3ff5ff5ff99fdffbdf1ff1f",
  "f7fffbffff5ffdffffffffbbg17/bf1ff9df1ff3g11/3bf3g14/3ff7ffffffff"]

/-- Packed bitset 47 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask47 : Nat := sunMask% [
  "ffffff7fff7g11/bffbff7ffbffff7fff7g37/7fff7fffffbg20/bg20/dg13/d9ffffffdg29/ddffffffff",
  "ddffffdfffffffffbg15/bfffffbg15/7f7fdg20/dffdf7g31/7fff7f7fffffffdg58/9g17/dg38/dffbg1",
  "4/dg104/bfffbg23/bg16/7fffffffdfffffffffdbg36/dfffff1fffdd3g10/dg11/dg272/7g21/7f7g39/",
  "3fbfffff7g27/bg17/75ffffd5ffffbbg10/7ffffff7g22/dfffff7dffff3ffffff5g22/bbg262/7f7ffff",
  "fff7f5f5fffffffff7fffffff5g15/dg11/7f5fdfdfffffff5g29/7g16/5fffff7ff7ffd1f5fffffffff5f",
  "7ff5g29/d1fffffbf5ffd5fffff9fffffffdg152/57fffffff7ffbff59ffffffff7f7ff57g26/bdb3fffff",
  "ff7fff7g50/ddffffd9fdffdfffffd9fffffff5g14/d9bg10/9fffffffbg65/bg45/bfbg11/bg27/bfffff",
  "ffff7fffff7fff7ffff7ff7ffb1f5g11/7fff7g28/b3f5g32/bfffff77g250/7ff7fff5ff9ddffff9d5f59",
  "g10/dffddg26/b9f5g10/ddffbg18/bg28/9fffffdg11/bffdfffffdg29/dg10/bdff9g25/bg27/dfffff9",
  "fffffdg22/dg12/bg17/9g23/bf7g21/9g11/dff7ff95fdfffff7g26/b3fbffdbfbffffffffbg25/7g184/",
  "bg11/bfbfffffbg11/bg15/bg138/7ffffffdffddg17/5g21/ddfdffffdg18/7fffdffdfffffffdg29/7ff",
  "dfff9fdfffdf9fffffffffbffff5ffdg29/bg50/"]

/-- Packed bitset 48 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask48 : Nat := sunMask% [
  "7fff7fffff7g13/bbff7ffbffff7fff7fffffff7g21/7fffffff7fffffffffbg19/bg21/dfffffffbfffff",
  "99bg21/bbbg11/ddffffffffdfffffbfdg21/bbbfffdffdffffffff7ff7g15/dddfffffffffdffff7ffdff",
  "ffffff7g23/7fffffffdg57/bfbfffbfbfffffbfffdffdg41/bg14/bfbbg45/bg23/bg31/bfffff7g46/5g",
  "35/7g11/dfffff1fffff1fffff7ffffdg11/dg266/7g35/7g29/7fff3fffbf7f3g13/bfbg24/37ffff77ff",
  "f57ffffb37fffffffff7f7ffff7g17/bg10/7f7fff3fffffdg23/bbffffff7g257/7fff7fffff5g11/7fff",
  "ffff5fffffffff7g17/7f5fdfdfffff5f5fffffdg19/dfff5g16/5fffff5g18/5f5ff5ffffffff7fffffdf",
  "fdg11/dffffffff3ff51ffffd9fffffff9fffffbfffff7ffddg130/77ffff57fdg11/ddg13/57fffffff7g",
  "21/7fffffff7g45/3g14/d9fdffdbf7ffd9fffffff5fffffffffbg17/9g29/bg45/bfbg23/bfbg15/bg13/",
  "bg25/bg23/dfffffbdfb9fddfffffdffffdfffdfffffffbfffbffdg13/bbfdg26/bfffffbffdfffdg251/7",
  "f7fff5fffd7ffff977f5bg14/dffffffffbbg17/9f5fffffffffdfdffbg52/bdg11/bg20/bg25/bffbbff9",
  "g13/bg11/bg12/bfffffffdffffffdff7ff9fffff9g16/bb7fffdg23/bfff7ff9g17/bffffffff7g251/bg",
  "83/bfffffffbg11/bg25/7g24/7g28/7fffff7g36/7g17/ddg21/5g21/ddfdffffdg18/77ffdffdfffffff",
  "dg15/dg10/7ff7fffffdffdffbdf1ff1ffffffbffff5ffdfffffffffbg19/9ff9g35/3ff7ffffffff"]

/-- Packed bitset 49 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask49 : Nat := sunMask% [
  "g141/bfffbg23/bbg10/bg41/bbg17/77g70/7g84/dg41/bg17/bg11/bg33/bg55/bg29/bg10/bg47/7g11",
  "/dg11/3g10/dg11/dg264/3g29/7g17/7g23/3g47/7ffffff5ffffdfffff7g11/5g23/bg17/3g305/5g11/",
  "7g17/7g23/dg54/5g29/5g41/5fffffdg155/3fffff5g11/9fff9g13/5fffffffffbbg23/dg64/d9ffffdf",
  "ffffd9g17/bfffffbg113/bg11/bg41/bg36/bg77/bfffffbg267/dfffffd9ffffbg23/bbffffbfffffbbg",
  "22/bg65/bg49/bfffbg13/bg11/bg21/dfffffdg11/9g24/bffffbbg22/9g17/bbg294/dg64/bg54/7g34/",
  "7g54/dg22/7g48/7g29/7g11/bfffffdfffdfffffdf9fffffffffbfffffffdfffffffffbg23/dg46/"]

/-- Packed bitset 50 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask50 : Nat := sunMask% [
  "g10/7g17/7g11/7g15/bbg23/77fffff7g20/bg20/dfffffffffdddff9g23/bbg10/b99g18/dg10/bg10/b",
  "g23/7fdffdffffffdfdffffffffdffdg15/7g22/d7fffffffdg76/dg17/dg35/bg17/bg33/bg59/bg23/bg",
  "12/7g46/b7g11/dg11/3g10/dffffff7ffffdg264/7fffffff5g21/7f7g15/7fffffdg17/1f7fffff7ffff",
  "fffffbg29/7fffff75ffffd5g16/7g23/bffffffbg10/3g29/bbg262/7g11/5fdfffffffff7fffffffdfff",
  "ffffff7fffffdg17/5fffffffdfffffffff7g35/75fffff7fffffddfffffffff3f7ffff5g34/bffffffd7f",
  "fffdg16/bfffffff7g136/57g10/dfff9ff7fffff7ffff57ffffffffbbg23/df7fffff7fffffffffbbg39/",
  "ddfffffdfdffdfffffdbfdfffff5fffffffffbffffd9bg18/7g15/b3g76/bg11/bg29/bg11/bg37/dg82/b",
  "g257/7ffffff5ffdffffffdf5ff9g14/dffffffffbbffff9fffffbbg19/dffbf7fffff7g10/bffffbff7g2",
  "0/dg17/bffdfffffdg40/bdff9g25/bg21/dg11/9fffff9g24/bffffbbg22/9fffffff7g10/bffffbf7g28",
  "7/dg16/ddg23/dg10/bg149/77fffffddg14/dg29/dfdg23/7fffdffffff7g36/dfffdfdfffffdg17/dg53",
  "/bg26/"]

/-- Packed bitset 51 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask51 : Nat := sunMask% [
  "ffbbfffff7ffffffffbffbffbbbffffbbfff7ff7ffffffff7ffffffbbbg20/7ff7fffbg22/bg23/dddfffb",
  "dd9ff999g21/bbffffffbfff9bddffffbbffd99bffbddffffffbffbbbfffffffffbbbfffdffdffdffdg20/",
  "7ddffffddfffffffff5ffdffffffff7g23/5dd7fffdddg33/df5ffffbfff7fffffff7fff3f3fff3fbfffff",
  "bfff7g11/7g23/7fffff3f7fffffffff7f5fffbfbfffffffff3g13/bbg14/7f3ffffbg23/bg18/bbff7f77",
  "ffbffbfffff7ffbbbg15/3ffbg10/bg11/5g47/9fffff9fffff1fffff5g11/5fffffdfffffbg138/bff7ff",
  "7fffdffff3df3ff99g13/7ffffffff7ffffffbfbffddfdfffffdff99f3ffbffffff9f9ff9bg11/bfbff7ff",
  "3g10/bg21/bg35/bfbffffffbffff33ffbff3g10/bfffbg20/7ffffffffdfffffffdfffff3fff5fdfffff1",
  "g15/7fffffffbfffdfffffffdfff5f1fffffdg15/dfdfffffffffdfffffdg19/7ffffffbfffbbffffbg17/",
  "bg11/bbbffffbbfffb33fffffffffbf3fffb37fffffffffbbbfffff7fffff7g128/dfffffff7fffffdfffd",
  "fffffff5fffdg35/df5fffff5g11/7g15/dg20/5g26/5ff5ffffffff3ffffffffbg11/9fffff3ff3ff1fff",
  "ff9ff9fffff9ffbffffffff1ff1g134/dff5g14/dddg12/5ffffffff7g11/dffdffffffffddd7ff7g17/dd",
  "dg15/7fffffffbg15/3d9fff1d9ffffd9fff5g11/3g19/9fff5g17/1f9fffbfbfffffffff9fffff5dfffff",
  "fbg21/bfbg21/bg11/bfbfffffbfffffffffbg13/bfffffffffbfbfffbg13/bbffdffffffdffffbddbffdd",
  "9ffffdffffdg11/bg12/d9fffffbbffddg16/bfbffffffbffffbbffdfffffdg139/7g17/5ffffffdg22/dd",
  "ffffddffff5g17/75ffffdg12/5g14/7ff7fffddffffd97ff5b9g12/7fffffffffbfffffbbbfff99bffff9",
  "bfffdffff7fd3fffbffff7997g35/dffffffff3g12/bffffdffdg29/dfffbfbff3ff9fffbg10/9ffbfffff",
  "fff5ff9g14/7g11/7g12/bbg15/3bffffffbg11/bfff7f7fffbf7ffffbffff3g11/bbffff3g254/bffdfff",
  "ffdfdfffffffff9g23/bg11/9ff9g11/bg11/9ff9fbfff9f9bffffbbffbg24/d5g17/dffffff7fffffffff",
  "bg11/bfbffffdfffff33fffd57fff9fbfff9g11/bfbfffff7g17/dg14/ddffffff5fffdff5g22/dg18/7ff",
  "fdfdfffd5dffddg10/dff5fffdf5ffffffff5fffffddffff3dd1ff9f9ffffb9fffdffdfffffffffbg19/9f",
  "f1df3ff3ddfffffffff7bb7g14/3ff7ffdffdff"]

/-- Packed bitset 52 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask52 : Nat := sunMask% [
  "g138/bfffff99bg21/bbg10/dfffffffbfffdfffffbg23/bbbfffdg86/7g64/7g174/7fffffbfffff7g94/",
  "dfffff9fffff1fffff5g23/bg138/bfffff7g11/3fff9g29/bfbfffffdfffffdfffff3fffffffff9f9g15/",
  "bfffffff3g77/bffff33ffbff3g14/bg29/dg13/3fffdfdfffff7g27/dg11/df1fffffdg15/dg11/dg257/",
  "dg25/7fffdg35/dfdfffff5g27/dg20/5g26/dff5ffffffffbffffffffbg11/9fffff3ffbff1fffff9ffff",
  "ffff9ffbffffffffbff1g134/dff5g14/dddg12/5g20/dffdg32/ddg42/bffffd9ffffd9g35/9g29/bg45/",
  "bg83/bg17/dg11/bfffffddfffffdffffdg11/bg23/dg35/dg163/5ffffffdg28/ddffff5g36/5g28/b7ff",
  "db9g12/7fffffffffbg18/9g11/dbfffbg43/dffffffffbg20/dg29/dffffffffbff9fffbg10/bffbg11/9",
  "g39/bg16/bbg28/bffffffbg17/bffffbg299/bg47/bg11/bg43/dffffff7g28/dfffff33ffff57fff9fbg",
  "15/bfbfffff7g17/dg14/ddffffff5g29/dg18/7fffdg10/dg29/dfffffdfffffbff3ff9f9ffffbbg16/bg",
  "19/9ff9ff3g32/bff7ffffffff"]

/-- Packed bitset 53 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask53 : Nat := sunMask% [
  "g132/dfffffbffffffbg22/bbg10/dg11/dfffffbg11/bg11/bbffffdg83/dfd7fffffdg58/7g59/7g11/5",
  "g47/3g69/bfbg15/bg73/dfffffdfffff1fffff5g17/dg150/7ffffffffbff3fffbg13/7g15/bfbffdffff",
  "ffffdffdff3ffbffffffff9g15/bfffffff3g77/bffff33fffff3g10/bg33/dg13/3fffffdfffff3g27/df",
  "ffffffdfffdf1g23/dfffffffffdfffffdg251/dg25/7fffdg35/df7fffff7g11/7g15/dg20/5g26/dff5f",
  "fffffffbffffffffbg11/9fffff3ffbff1fffff9ff9g17/bff1g134/dff5g16/dg12/5g20/dffdffffffff",
  "dfd7g20/ddg40/bfbfffff9g21/bg19/dg27/bfbfffffffffbffffffdg112/bg17/dg11/bg12/dffffdg11",
  "/bg23/dg17/bfbg15/dg163/5ffffffdg22/dfffffddffffdg17/7g18/5g17/7g10/b7fffb9g12/7ffffff",
  "fffbg12/dg17/d3g10/9g63/dffdg29/dg11/9g14/dffbg11/9g39/bg17/bg24/7g28/bg304/bg11/dffdg",
  "23/dffdfffff9fdfffffffffbg43/dffffff7fffffffffbg18/dfffff33fffff7fffffbg15/bfbfffff7g1",
  "7/dg22/5g29/dg18/7fffffdffff7fffdg14/5fffdg10/dfffffdfffffbff3ffff9ffffbbg16/bg19/9ffd",
  "ff3ffbfdg27/bff7ffffffff"]

/-- Packed bitset 54 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask54 : Nat := sunMask% [
  "g168/bbg28/bg11/bg11/bbg216/7g11/5g29/bg65/bfffff7g15/bfbg15/bffbg10/bg59/dfffff9fffff",
  "3fffff5g11/5fffffdg150/7g11/bfff9g13/7g15/bfbg11/dg17/9g15/bfffffff3g10/bg71/3g51/dg13",
  "/7g11/1g23/bfffdfffffffdfffff1fffffdg17/dfffffffffdg32/bfffbbg22/bg24/3g12/3g23/7g134/",
  "dg25/7fffdg35/df7fffff7g27/dg20/5g26/dff5ffffffffbffffffffbg11/9ffffffffbff1fffff9ff9f",
  "ffff9ffbffffffff9ff1g137/5g15/dg13/5g32/dg24/ddg23/bg17/bffffdbffffd9fffdg11/bg19/9fff",
  "dg17/bfbfffbfbfffffffff9g59/bg29/bg23/bfffffbg17/dg24/dffffdg11/bg12/dg10/dg17/bg17/dg",
  "163/5ffffffdg22/dfffffddffffdg17/7g18/5g17/7fffdffffffbffffbbg12/7fffffffffbg11/ddffff",
  "fbg11/dbg10/9g58/bg119/bbg16/bffffffbg23/7g22/bg259/bffdg41/bg11/dffdg26/9fffff9fdffff",
  "ffbffbg24/dg18/dffffff7fffffffffbg18/dfffff3fffff77g29/7g17/dg22/7fffdff5g41/7fffffdff",
  "ff7fffdg11/dff5g14/dfffffddfffffffbfffffffffbg37/9ffdfffffbg29/bff7ffffffff"]

/-- Packed bitset 55 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask55 : Nat := sunMask% [
  "g145/bg23/bg11/bg11/bg17/bg11/bg258/bg65/bg23/bg18/bg10/bg59/9fffff9fffff3fffff5g11/5g",
  "11/bg257/bg59/bg11/3g17/bg41/dfffff7fffffdfffff5g23/bg17/3fffffdg60/bfffbbffffbg17/bg1",
  "1/bbbfffffffffb3g10/bf3g23/7g148/dg11/7g41/dfffff5g48/5g29/5g29/dg11/5fffffdg23/dg137/",
  "5g15/ddg12/5g34/dg47/bg16/d9ffffd9ffffd9g35/9g23/bfffffbg23/bg23/bg35/bfffffbg23/bg11/",
  "bg46/dg29/dg11/dg198/5ffffffdg22/ddffffddffff5g17/77g17/5g21/ddffffd9ffffb9g12/7ffffff",
  "fffbfffffbfbfff99bffff9ffffdffffffdbfffbfffffb97g57/bfffffffdg29/dfffbfffffff9fffbg13/",
  "bg11/bg39/bg17/bffffffbg23/7ffffbg17/bg270/dg77/bfffffbfffffbg28/ddg17/dffffff7g28/dff",
  "fff7fffff77fffdg43/dg22/7g48/7fffffdffff7g18/5g21/dfffffdf9fffffffffbfffffffdg29/9fffd",
  "g37/7ffffffff"]

/-- Packed bitset 56 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask56 : Nat := sunMask% [
  "g260/7g53/7fffff7g58/dfffffbfffff9g41/bg48/bg29/3g35/bfffff7ffffffdg10/7bg17/9g10/9g59",
  "/9fffff9fffff3fffff5g11/5fffffdfffffbg138/dfffff5fffffffffdf9fff9g13/7g15/bfbfffdfffff",
  "ff9fff9g11/df9g15/bfbfffff3g10/bg22/bfffffb3g28/bbfffffbfffff3fffff7g53/dfffff7g11/3g2",
  "3/bg11/dfffff3fffffdg17/dg23/bbg16/bbfffbbffffbg17/bg11/bbbfffffffffb3g10/bf3g23/7g142",
  "/dfffff5g11/7g41/5fffff5g48/5ffffdfffffdg11/7ffffff5g28/ddffff5g12/dg10/dg12/dg131/dff",
  "fff5g15/dg13/5g34/dfffffddg10/d7g28/9g17/9fffffbfffffbg23/bg11/9g23/bfffffbg23/bffffff",
  "7g10/7fffffbfffff7g29/bfffffbfffff3fffff77g10/bg11/bg46/dg29/dg11/dg198/7ffffffdg21/dd",
  "dffffddfffd5g12/dffff7fffffdg12/5g17/7fffdfffffd9ffffbbg12/7fffffffffbfffffbfbfff99bff",
  "ff9ffffdffffffdbfffbfffffff3g46/9dfffffffffbg36/9dfffbbffffff9fffbg12/9bg11/bg39/bg29/",
  "bbg17/7ffffbg17/bbg138/dfffff7fffdfffffdfdfffffffffdg29/dfdfffffffffdg13/7fffff7g17/dg",
  "11/bg10/dg24/dg16/bffffff9g28/bfffff9fffffbbfffffbg47/7fffffffffbg11/bg12/3fffff7ffff9",
  "g17/bg25/dg22/7ffffff5g29/dg11/5fffffdffff7g18/5g11/9fffff5fffdfffffdf9g17/dg29/9fffdg",
  "37/7ffffffff"]

/-- Packed bitset 57 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask57 : Nat := sunMask% [
  "g260/7g53/7fffff7g58/dfffffbfffff9g90/bg29/bg41/7g18/bg17/bg10/bg59/dg11/3fffff7g11/5g",
  "269/bg29/3g29/bg11/3g59/dfffff7g11/3g23/bg17/3fffffdg59/bbfffbfffffbg17/bg11/bbbg10/3g",
  "10/bf3g23/7g142/dfffff5g53/5fffff5g48/5g29/5g47/dg23/dg131/dfffff5g15/dg13/5g34/dg17/d",
  "7g28/bg17/9g11/bg23/bg35/bg36/7g10/7g11/7g29/bg11/3fffff77g10/bg11/bg388/dfffffd9ffffb",
  "g13/7fffffffffbfffffbfbfffbbbfffffffffdffffffdbfffbfffffff3g57/bg41/bfffffff9fffbg13/b",
  "g11/bg39/bg29/bbg17/7ffffbg17/bbg269/dg77/bg11/bg54/7g34/7g10/dg43/dg71/7fffffdffff7g1",
  "8/5g11/dfffffffffdfffffdfdg17/dg33/dg37/7ffffffff"]

/-- Packed bitset 58 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask58 : Nat := sunMask% [
  "g260/7g59/7g58/dg11/dg90/bg29/3g35/bfffff7g18/bg28/9g59/9fffff9fffff3fffff5g11/5fffffd",
  "fffffbg138/dfffff7fffffffffdfffff9g13/7g15/bfbg11/dfff9g29/bfbfffff3g10/bg71/3g59/dfff",
  "ff7g11/3g23/bg11/dfffff3fffffdg17/dg46/bbg22/bg11/bbbfffffffffb3g12/3g23/7g257/5g29/5g",
  "29/dg17/dg23/dg131/dfffff5g15/dg13/5g52/d7g28/9g17/9fffffbfffffbg35/9g23/bfffffbg172/d",
  "g41/dg198/7ffffffdg21/dddffffddfffd5g12/dffff7g18/5g17/7fffdfffffd9ffffbbg12/7ffffffff",
  "fbfffffbfbfff99bffff9ffffdffffffdg12/3g57/bg41/bg77/bg29/bg18/7g22/bg259/bg10/dg48/dg2",
  "8/bfffff9fffffbbg53/7fffffffffbg11/bg12/3fffff7g48/dg22/7ffffff5g47/dffff7g18/5g11/dg3",
  "5/dg29/9g41/7ffffffff"]

/-- Packed bitset 59 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask59 : Nat := sunMask% [
  "g260/7g59/7g58/dg11/dg120/3g41/7g18/bg88/dg11/3fffff5g11/5g11/bg280/bfffffbbg28/bg12/3",
  "fffff7g59/7g11/3g23/bg17/3fffffdg64/bbg22/bg11/bbbg10/3g12/7g23/7g257/5g29/5g71/dg131/",
  "dfffff5g29/5g40/dg11/d7g46/9fffffbfffffbg23/bg35/bg36/7g141/dg41/dg299/dfffffd9ffffbbg",
  "12/7fffffffffbfffffbfbfffbbbfffffffffdffffffdg12/3g57/bg41/bg25/bg11/bg39/bg29/bg18/7g",
  "22/bg139/dfffff7fffdg17/dg31/dfffffffffdg13/7fffff7g29/bg10/dg48/dg40/bbfffffbg47/7fff",
  "ffffffbg11/bg12/3fffff7g48/dg29/dg52/7g18/5g11/dg35/dg71/7ffffffff"]

/-- Packed bitset 60 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask60 : Nat := sunMask% [
  "g260/7g124/bfffff9g120/bg59/7g89/dg11/3g17/5g299/3g29/bg11/3g59/dfffff7g11/3g23/bg17/3",
  "g65/bffffbg23/bg11/bbbg10/3g12/7g23/7g257/5ffffdfffffdg11/7ffffff5g34/5g36/dg131/dffff",
  "f5g29/5g52/d7g46/9g11/bg23/bg35/bg36/7g10/7g11/7g41/3g17/bg11/bg388/dffffff9ffffbg23/b",
  "fffffbfbfffbbbfffffffffdg19/3g46/9g10/bg41/bg37/bg39/bg29/bbg40/bbg269/dg41/bg35/bg11/",
  "bg144/dg101/dg11/9fffffffffdg25/dg33/dg46/"]

/-- Packed bitset 61 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask61 : Nat := sunMask% [
  "g241/777ffff7g16/7g11/7f7g33/77g46/3f3fffff5g15/3fffff9fffff3f5fff5f7fff7fffffdfdg15/5",
  "g19/3g15/3f3fffffffffbbg10/5f5fffffffff1fffff3bg11/55ffff3g10/dg11/77g17/d7g27/3bfffff",
  "ff7g21/7f7g14/37g10/ddg10/33f7ffffffff5ff7fff5ffffdfffffbg258/3fffffff5g21/3f5fffffdff",
  "fff7fff7g11/bg11/3f7fffff7g11/dg27/7fffff77ffffd5g16/7g11/5dg10/bffffffbg10/3g12/5g16/",
  "bbfffff3g10/3g12/7fffffffff3ff7ffbbg10/7f7fffbbg10/bbbfffffffff73f7g32/7f77g137/dfffdf",
  "dg17/dfffffdfffdfdfffffffffdg17/dfffffffdg11/dg33/75ffffd57g11/dfff7f7ffff5ffff5f5g27/",
  "5ffffff77ffffdffffdfdg17/7g128/3f1fffff57g14/bff7ff7ff7ff3f57ff7d5fff3bg22/7df7ffffd7f",
  "fbfdffffd7g27/7b1fffffffff5d57ffffffff5ff5ffdbfdff7fd5ffdd75ff7bffffd99g18/7g15/b3g28/",
  "7fffff7g19/7g15/7f7fff3g11/bg11/3f7ffff77ffff7ffff3g11/bg25/dfffffdg29/dg10/bg303/bb3f",
  "fffff5ff5f7fffffffff9g11/bffdfffdffff3bffff9fbfffbbbg17/bfff3f77ffff3dg14/7ff7ffffffff",
  "fbg10/dfdg15/bfffffbfdfffffffffbbg22/bfffffff9fff9g23/bfbg16/755ffdf55ffffffff9fffff9f",
  "f5g10/55g10/dfffbbg19/5ff9fdfffff7dffffffffbbffffbf7g21/df55ffffffffdff5ffdffdfffff7ff",
  "df55fff7g25/7ffffdg29/7g131/dg11/dg23/dg10/bfffff9dg34/bg11/bg144/ddfffffdg11/dfffffdg",
  "10/ddg10/dg36/dg26/7f9fffffdfff5fdfffffffff5g11/7fdfffdfffff7g23/dg35/7g10/"]

/-- Packed bitset 62 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask62 : Nat := sunMask% [
  "g265/7g47/77g46/bg23/bfffff9g23/dg53/bg11/bbg22/bfffffbbg17/bg70/3bg47/7g11/dg10/73g10",
  "/5ffffffdffffdg264/3g47/7g23/3f7fffff7g39/7g11/dg17/7g23/bg17/7g29/bg271/dg17/dfffffdg",
  "15/dg17/dfffffffdg11/dg41/7g57/dfffffff7fffffffffdfdg17/7g128/bg23/bff7g21/bg23/df7fff",
  "ff7fffffffffdg29/bg10/5dg10/dfffffdbfdfffff5fffffffffbffffd9g19/7g15/bg55/7g21/3g11/bg",
  "19/7fffffffffbg11/bg31/dg356/dg11/dg14/dfffffffffbffffdffffffbg31/dg17/7g20/dg17/bg18/",
  "bg34/bg23/bg23/dff5g14/9ff5g26/bbg19/7ff9g18/bffffbg23/dg11/dff7ffdffffffff7g249/bffff",
  "fdg35/bg163/dg77/dg26/7g118/"]

/-- Packed bitset 63 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask63 : Nat := sunMask% [
  "g242/77g35/7g34/7g48/bg21/bfffff9fffffffdg53/bg17/bg10/bg22/bfffffbbg17/bg71/bg46/b7g1",
  "1/dg11/3g10/dffffff5ffffdfffffbg258/3g29/3g17/7g11/bg11/3g47/7ffffff7ffffdg17/7g23/bff",
  "ffffbg10/3g47/3g22/bfffffbg17/bg11/bbbg10/3g36/7g202/dg54/5g22/7ffffff5g34/7ffffff7fff",
  "ffdg155/3fffff5g15/bg13/5fffffffffbbg23/dg17/d7g28/b5g28/bg23/bg35/b7g28/7g47/3g11/bg1",
  "8/7g10/bg11/bg388/dg11/9g23/bbffffbfbfffbbbg17/bfffbfffffff3g57/bfffffffdfffffffffbg23",
  "/bfffffff9fffbg25/bg39/bg29/bbg22/bg17/bbg258/dg35/dg10/bfffffbg35/bg11/bg144/dg113/bg",
  "116/"]

/-- Packed bitset 64 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask64 : Nat := sunMask% [
  "g314/7g70/bfffff9fffffffdg53/3g51/9fffffbbg17/bg119/7g10/ddg11/3g17/5ffffdg312/7g11/bg",
  "11/3g54/7ffffdg17/7g23/bffffffbg10/3g76/bbg17/bg10/bbbg10/3g179/dg59/dg54/5g29/5g34/dg",
  "168/5fffff5g15/bg13/5g34/dg17/d7g29/5g28/bg23/bg35/bg77/3g23/3ffffff7g10/bg11/bg378/7f",
  "ffffffffdg11/dg24/bg11/bbg17/bfffff7fffff3g57/bg18/bg22/bg77/bg29/bbg40/bbg258/dg35/dg",
  "10/bg41/bg156/dg230/"]

/-- Packed bitset 65 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask65 : Nat := sunMask% [
  "g265/7g11/7g36/7g46/bg23/bfffff9g23/dg65/bg23/9fffff3g18/bg70/3g48/7g10/ddg11/3g10/7ff",
  "ffffdg317/7g23/3g59/dg59/7g29/bg40/7g48/7g34/7g204/dg119/dg17/dg148/bg23/bg24/bg23/dg1",
  "7/dg28/7g11/7dg10/7g11/7g18/9g35/bg77/3g23/3g17/bg400/5g11/dg24/bffffdffffffbg88/bg18/",
  "bg100/9g29/bbg40/bbg305/bfffffdg35/bg268/7g23/7g83/7g10/"]

/-- Packed bitset 66 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask66 : Nat := sunMask% [
  "f76ff6fbbf8cf3ff2ef7cf46ffff25fbff04fbff44f74ffefffffff39f2df38ff6fffffff72ffff74f45ff",
  "1f14f78f1ffbff9dfffffffb8f9cf76f76ff6ff6ffefdcf5cf46f54f44f5ff45fdff64fffffff55ffef54f",
  "44ffffecfdcffefffffff56f6ff56f4cffffffffef6ffdffddffcfdeff6f54f76f76ffeffff9af8ff1afa2",
  "f54fc4f1ff91f9ff88f1fff0f31ffaf50f80f3bfaafffffafffffff51fbff10f80ff2ffff18f8fffffffff",
  "8f99f98ff8f32ff2fffffff9ff99fbffbbffffddf9ff99f9ff99f9ffd9fdfffffdfffdf9ffbbfbfffbffff",
  "fffdg14/bbfbg14/9ffbff99fbfffbfffffff9bf99f99f9ffffffff9ff9ff9ff99fdffddff9ffffd9f9ffb",
  "9fb9f99ffbfffffffd9fbff99f99ff9f9ff99f9ff9ff99ff9f99fbbfbbffbfbbf77ff7f9bff9f5dff7f55f",
  "f5f3fff1fbfff1f1fff1f99ffff11ff1f3bffff5dff3fffffff53ffff11ff1ff1ffff5dffff9fff9ffdff9",
  "f11ff1f33ff3f7fff6f9ffa8fffffffdffecf1ff21f9fff0f1ff60f1fffff1ff20f1fff8f1fff3fffffff5",
  "ffbff1ff28ffffa0f1ffaff9ffb9ffffb9f1ff34f3ff32ffeffff9aff9fffffffdcffdf9fff9f9ffffffff",
  "f9f98ffbf98ffffbbffff98ffbfffffffd8ffff9bff9ffcffff98ffff9fffdff8ffdf98ff9fbaffbf76fff",
  "f9ef88fffffff74fccf1ff09f9ff08f1fff9f54ffef10ff8f1df79g13/d4f6ff10f08ff0f08f38ffff9ff9",
  "9ff9f9df30f1af32f3aff6ff6ffaff8ff8ff2ff4ff4fffff1fffff0fffff6ff0ffaff4ff0ffffffff8g11/",
  "2fffff0ff0ff0ff0ff8ffffffff9ff8ff8ff0ff0ff2ff3ff6ff6fbafaaf18f03f54ff4f1ff11f9ff88ffff",
  "40f10ffff5cff4f5ff6cf3aff2ffffffff0f2ff10f18fffffff18f0ff9ff9ffffffff55f74f32f32g10/89",
  "ffff4fffffcdffff09ffff0dffff49fffffbffff0dffff29fffffbg10/2fffff09ffff09ffff1fffff9fff",
  "ffbdffff99ffffbbfffffff9af88f1af02ff4f44f1ff01f9ff80f1ff48f90ffbfb6f23f19f28f19ff2ffff",
  "fffd9faff10f00ff2f41ff8f0g14/10f10ffffffffeffefbaff9f38f02f74f44f3fff1fbff20f3ff41f30f",
  "faf70f00ffffffff8g11/8faff30f00ff0f0ff7dfcffbff99ff9f98f30f10f72f3affeffeffeffffdcffef",
  "ffffffdfffdfdfffcfffffcfdcffefdcffefddffefdcffefffffffdcffffddffdffcffefdcg17/cffcffff",
  "ffff6ff6f9afa8fffffffd6fe4f9ff31fbff22fffffffd6ffff93f31g19/d4f6ffd4f64fffffff98faff9f",
  "fb9ffcfb8f90ff8fb2f32f76ff6f9bf88fffffff54f47fdff89f9ff8ff1ff40f50ffaf10f00f19f29f18g1",
  "0/52f2fffffffff0f01f18f0ff9ff9fff8f9g20/baf88ffffffff4f44f1ff0ffdff00f5ff48f9cffff10f0",
  "0f19f28f98ff6fffffff71f2ff10f08ff4f00f19f1fffffffff8fdff11f19fb2ff2fffffffbafaaf1cf0af",
  "5cf4ef9fff9f9ff0cf1ff49ff8ffeffaf2afffffff98ffafffffff58f2ff98f08ff8f88f18f0ff9ff99ff8",
  "f98f5aff8f3af3afffffef9af88f99f8ffdcfccf9ff89f9ff99f9ffc8f98ffaf99f9af99fb8fdcffefffff",
  "ffdffaffbafefff8ffff9cffff9fff9ffaffaf98f98fbafbaf77ff7fdefccfffffffdcfccf7ffe7fdffccf",
  "5ffc4f54ffef54fc4ffffecfdcff7g13/54fc4ffcfecf7efeffdffddffffdcf54fffff6ff6f76ff6fbaf88",
  "fffffff54f46f9ff29f9ff14f1ff40f50ffaf30f08f19f28f3affag13/19f19ff0ff0f18f0fffffffff8f9",
  "ff10f10f33ff3fffffff9af89f58ff2f56f44fffff3fbff89f1ff40fffffff56f44f19f28f5cff6fffffff",
  "50f2ff10f4fff2f20f5cf6fffff99ffffbff98fb8f32f32fffffff9af98f98f0ff5cf64f1ff01f9ff11fff",
  "ffff3fffafffffff19f28f3aff2fffffff7ff2ff10f18ff0ff0f7af2ffbff99ff8f98f90f10f32f32ffeff",
  "6fffffff18f16f5cf44f5ff0df9ff84f1ff44f18ffef18ff4f19f3df18ff6fffffff5ff2ff98f8cff8f04f",
  "98f9ff9ff9dff8fbcf58ff4f3af36g122/6fffffaf98ffff02g10/01ffff00fffff0ff9ffaff3f11ffdfec",
  "ff8ff2ffffffff6f2fff8f00ff0f00ffaf0fffff99ffcf98ff0f10ff2f32g121/76ff6f9aff8f19ff3ffff",
  "fff1fff1f9fff8f9fff9f51ffbf1fff1f19ff8f18ff2fffffff7affff3aff2ff0ff8f38ffff9ffffff8ff8",
  "f98ff8f3fff6f7fff6f9ff99f1ff12fdffdcf1fff1fbff32f1ff53f5fffaf1ff10fffffff1g14/3ff1ff10",
  "ffff32f1ff1fffff9bfffffff1ff10f3ff32"]

/-- Packed bitset 67 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask67 : Nat := sunMask% [
  "f76ff6fbbf8cf3ff26f74f46ffff25fbff04f3ff44f74ffefffffff39f2df38ff6fffffff72ffff74f45ff",
  "1f14f38f1ffbff9dfffffffb8f9cf76f76f76ff6fdefdcf5cf46f54f44f5ff45fdff64fffffff55ffef54f",
  "44ffff6cfdcffefffffff56f6ff56f44ffffffffef6ffdffddffcfdeff6f54f76f76ffeffff9af8ff18fa2",
  "f54fc4f1ff91f9ff80f1fff0f11ffaf10f80f3bfaafffffafffffff51fbff10f80ff2ffff18f8fffffffff",
  "8f99f98ff8f32fb2fffffff9ff99fbffbbffffddf9ff99f9ff99f9ffd9fdfffffdfffdf9ffbbfbfffbffff",
  "fffdg14/bbf9g14/9ff9ff99fbffbbfffffff9bf99f99f9ffffffff9ff9ff9ff99f9ffd9ff9ffff99f9ff9",
  "9fb9f99ffbfffffffd9fbff99f99ff9f9ff99f9ff9ff99ff9f99fbbfbbfbbfbbf77ff7f9bff9f5dff7f55f",
  "f5f1fff1f9fff1f1fff1f99ffff11ff1f3bffff19ff3fffffff53ffff11ff1ff1ffff5dffff9fff9ff9ff9",
  "f11ff1f33ff3f7fff6f9ffa8fffffffdffecf1ff21f9fff0f1ff60f1fffff1ff20f1fff8f1fff3fffffff5",
  "ff3ff1ff20ffff20f1ff2ff9ffb9ffffb9f1ff30f3ff32ffeffff9aff9fffffffdcffdf9fff9f9ffffffff",
  "f9f98ffbf98ffffbbffff98ffbfffffffd8ffff9bff9ff8ffff98ffff9fff9ff8ff9f98ff9fbaffbf76fff",
  "f9af88fffffff54f4cf1ff09f9ff08f1fff9f54ffef10ff8f19f39g13/54f6ff10f08ff0f08f18ffff9ff9",
  "9ff9f99f10f1af32f3aff6ff6ffaff8ff8ff2ff4ff4fffff1fffff0fffff2ff0ffaff0ff0ffffffff8g11/",
  "2fffff0ff0ff0ff0ff8ffffffff9ff8ff8ff0ff0ff2ff3ff6ff6fbafaaf18f03f54ff4f1ff11f9ff88ffff",
  "40f10ffff54ff4f5ff6cf3aff2ffffffff0f2ff10f10fffffff18f0ff9ff9ffffffff55f74f32f32g10/89",
  "ffff0fffff4dffff09ffff09ffff49fffffbffff09ffff29fffffbg10/2fffff09ffff09ffff1fffff9fff",
  "ffb9ffff99ffffbbfffffff9af88f18f02ff4f44f1ff01f9ff00f1ff40f10ffbf32f23f19f28f19ff2ffff",
  "fffd9faff10f00ff2f01ff8f0g14/10f10ffffffffeffefbaff9f38f02f74f44f3fff1fbff20f3ff41f30f",
  "faf30f00ffffffff8g11/8faff30f00ff0f0ff7df4ffbff99ff9f98f30f10f32f32ffeffeffeffffdcffef",
  "ffffffdfffdfdfffcfffffcfdcffefdcffefddffefdcffefffffffdcffffddffdffcffefdcg17/cffcffff",
  "ffff6ff6f9afa8fffffffd4f64f9ff31fbff22fffffffd4ffff91f31g19/d4f6ffd4f64fffffff98faff9f",
  "fb9ff8fb8f90ff0fb2f32f76ff6f9bf88fffffff54f47f9ff89f9ff8ff1ff40f10ffaf10f00f19f29f18g1",
  "0/52f2fffffffff0f01f18f0ff9ff9fff8f9g20/9af88ffffffff4f44f1ff0ff9ff00f1ff40f98ffff10f0",
  "0f19f28f18ff2fffffff51f2ff10f00ff0f00f19f1fffffffff8f9ff11f11f32ff2fffffffbafaaf18f0af",
  "5cf4ef1fff9f9ff08f1ff49ff8ffaffaf2afffffff98ffafffffff58f2ff18f08ff8f08f18f0ff9ff99ff8",
  "f98f1aff8f3af3afffffef9af88f99f8ffdcfccf9ff89f9ff99f9ffc8f98ffaf99f9af99fb8fdcffefffff",
  "ffdffaffbafafff8ffff98ffff9ffb9ffaffaf98f98fbafbaf77ff7fdefccfffffffdcfccf7ffe7fdffc4f",
  "5ffc4f54ffef54fc4ffffecf5cff7g13/54fc4ffcfecf7efeffdffddffffdcf54ffff76ff6f76ff6f9af88",
  "fffffff54f46f1ff21f9ff10f1ff40f10ffaf10f00f19f28f3aff2g13/11f11ff0ff0f18f0fffffffff8f9",
  "ff10f10f33ff3fffffff9af89f18ff2f54f44fffff3f9ff89f1ff40fffffff54f44f19f28f5cff6fffffff",
  "50f2ff10f0fff2f20f5cf6fffff99ffffbff98fb8f32f32fffffff9af98f18f0ff54f64f1ff01f9ff11fff",
  "ffff3fffafffffff19f28f3aff2fffffff7ff2ff10f10ff0ff0f3af2ff9ff99ff8f98f10f10f32f32ffeff",
  "6fffffff18f16f5cf44f1ff05f9ff04f1ff44f18ffef18ff4f19f3df18ff6fffffff5ff2ff98f8cff8f04f",
  "98f9ff9ff9dff8fbcf18ff4f3af36g122/6fffffaf98ffff02g10/01ffff00fffff0ff1ffaff1f11ffdfec",
  "ff8ff2ffffffff2f2fff0f00ff0f00ffaf0fffff99ff8f98ff0f10ff2f32g121/76ff6f9aff8f19ff3ffff",
  "fff1fff1f9fff0f9fff9f11ffbf1fff1f19ff8f18ff2fffffff72ffff32ff2ff0ff0f18ffff9ffffff8ff8",
  "f98ff8f3fff2f7fff6f9ff99f1ff12fdffdcf1fff1fbff32f1ff53f1fffaf1ff10fffffff1g14/3ff1ff10",
  "ffff32f1ff1fffff9bfffffff1ff10f3ff32"]

/-- Packed bitset 68 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask68 : Nat := sunMask% [
  "g13/7ffffffcfeg17/6g14/3bffffb8g10/7bfffffcf6fff9f3fffaf3g23/7fffeg31/7g27/eg11/7f7fff",
  "ef7fffffffffef7fffffffffefffffff7fff7g17/effff7efeg11/eff7g35/77g17/efefffffffffeg11/7",
  "g91/bg17/bg38/dg11/dg17/bg17/dffbfffffbfffffbfffffbffdg20/bg15/dg22/7g17/3bffff5g11/73",
  "fffff9fffff1g17/dffff7ffffff3g25/eg17/eg41/6fffffefffffeg165/4ffffdg11/dg17/9dg17/5f7f",
  "ffcf7fffcfffffaffff9ffffffdfffffff7fffff3fffeg11/cfffffeg41/8g11/7fffff9fffff1g17/9g11",
  "/3g145/efffffefffff6g41/bfffff2fffff2fffff3g23/bg15/efffffdg34/b9ffffbbg11/9fffff9fbff",
  "fffffffag41/dffff74f6g11/6g27/ag11/dfffff8f6fff3f3fffffeffbffffff9fffffff7fff3fbfffeg2",
  "2/dg35/dcg10/ddg17/eg29/eg17/6g53/5fffffdg11/eg23/3g22/76f6ffffffffdffeff5ff6g14/3ffff",
  "f18g10/73f3g15/af2fffffffff9fbg33/4f6ffdff6ffdff6fffff6g14/ddffffdcg10/79f3fff8f2fff4f",
  "6fffbf7fffffffff9g28/7ffffffffeg11/6ff7ffeg20/b9g10/7df3fffff2fff9fag15/dfbff7ffffffbf",
  "3g14/ddg22/dg18/9ffffddg13/bfffffffff9g29/bfbg143/6fffff6fffff7fffffeg14/7fffff7g32/6g",
  "14/7ff7g21/cffff76f7g14/7ff7g15/dffff7cg10/75f7fffef7fffffffffef7g38/dfffff7cffffdg29/",
  "5dffff7ag23/1fffffag23/3g16/5ffffffff6ffdff6ffdffefffff6g20/5g11/5ff7g32/7ffffffff7g12",
  "3/eg31/6g21/dfffff8g19/2fff4f2fffafafffffffffcfbfffff7fff7f7g135/dg41/9g17/bfffffbffff",
  "fcfffffag103/7fffff3fffffbg20/7ff7fffffbf"]

/-- Packed bitset 69 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask69 : Nat := sunMask% [
  "g154/7g27/eg17/eg11/ef7fffffffffefffffff7g302/bg119/bg146/6g11/eg165/7g53/7fffffefffff",
  "efffffeg295/efffffeg47/efffffeg45/eg40/bg36/eg209/eg29/eg167/7f7g32/bg18/7g19/7g45/7f7",
  "fffff7fffff6g27/eg13/7fffef6fff6f6fffff7g59/6g41/7fffff6fffffeg29/7g263/7fffff6fffff7g",
  "77/7g213/7fffffeg23/7g25/7fffff6fffffeg83/7g155/6g47/6fffff6fffffeg23/7g361/"]

/-- Packed bitset 70 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask70 : Nat := sunMask% [
  "g40/eg41/efffffffffeg61/7g27/eg11/7g17/eg11/efffffff7g302/bg78/dg59/3g29/dg275/5g35/dg",
  "17/5f7fffff7fffffffffag11/dg29/cg47/cg11/7g29/dg269/efffffdg34/b9fffffbg11/9g17/ag41/d",
  "fffff5f7g11/6g27/ag11/dfffffff6fffff7fffffefffffffff9fffffff7g69/cg11/dg17/eg47/7g53/5",
  "g17/eg47/7f7g11/efffff6g14/bffffffag11/3f7g15/afeg59/efffffeg15/dfffffcg19/efffffefffb",
  "g11/dg49/6g41/7fffff6fffffeg29/7g263/7fffff6fffff7fffffeg71/7g21/cfffff7f7g33/dg17/5f7",
  "fffff7fffffffffeg47/dg35/dfffffag79/7fffff6fffffeg83/7g155/6g47/7fffff6fffffeg17/7g141",
  "/dg77/eg103/7g35/7fffffff"]

/-- Packed bitset 71 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask71 : Nat := sunMask% [
  "g13/7ffffffdg19/7g32/7bfffffff7fffff7g65/7g39/7f7g35/7g233/bg38/dg108/dg22/7g35/73g29/",
  "dffff7g270/5g53/5f7fffff7fffffffffbg11/dg29/dg47/9g11/7g29/9g310/b9g17/bfffffffbg297/7",
  "g53/7g65/7f7g14/7ff7g14/bfffffbbg13/7g15/bfbg45/5f7fffff7fffff7fffff7g15/dfffffdg11/9f",
  "3fffff3fffffffffbg11/dg49/7ff7g38/7fffff7g26/7g272/7g86/7ff7g140/dg11/dg29/ddfffffbg29",
  "/bg40/5ffffffff7ffdff7ffdffffffff7g32/5g35/7g164/7g21/dfffff9g19/3fffff7fffbfbffffffff",
  "fdfbg147/dg41/9g17/bg121/7fffff7g29/7fffffff"]

/-- Packed bitset 72 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask72 : Nat := sunMask% [
  "g20/dg133/7g39/7f7fffff7g29/7g233/bg86/dg60/dg46/dg42/dffff7g270/5g53/5f7fffff7fffdg10",
  "/bffffffdg77/dg23/dg17/dg211/bfffffbg11/bg81/dg443/7f7g39/dg11/7f7g17/3g11/bg33/5f7fff",
  "ff7fffff7g21/dfffffdg13/3fffff3fff5fffffff7g59/7g41/7fffff7g26/7g66/dffffddg13/bffffff",
  "fffdg262/7g150/dg65/5g55/7fffff7g44/dff7g32/7g164/7g47/3fffff7fffffbg11/bg147/dg41/dg2",
  "9/dg109/7fffffbg37/"]

/-- Packed bitset 73 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask73 : Nat := sunMask% [
  "fffffffbbf9ffbffffffdfdfffff3ffbff9ffbff5g15/9g17/3fffffff5fffff5g11/9ffffffffbg20/dg1",
  "4/dffdg33/dg10/dffffffffdg21/dg28/dfffffddfdffdffdffdffdffdg36/7fffffffdg21/dfdg146/dg",
  "11/9g11/dg17/bg17/dg17/bfffffdg11/bg12/7ffff9bfffffdg10/bg11/9g24/dg10/d3g22/9ffffffdg",
  "257/7fffffff9fffffffff5fdfffff5fffff3g21/dg17/5f7fffff7fffffffffbfffffff9fffdfdfffbg11",
  "/7fffffbfffffdg47/9g11/3g29/9g263/bf9ffbffffff5f5ffbff3ffbfffff9ff5g14/99fffffbg10/d9f",
  "ffffff1fffff5fffbfbg15/bf7g15/bfffffdfffff5f5g11/3g27/bg11/9fbfffff5fffff5g11/9fff9f9f",
  "ffbf7g146/d7ffff9ff3fffff7g39/5f7fffff7fffffffffbfbg33/bg10/d5f5ffdff9ff9ffbff9ff5g14/",
  "9dg19/3g14/bbfbg33/bfbfffffffff5f5ffbff1fffff5fffff5g14/bfffffb9g19/1fffff5ffbbfbfffff",
  "ffff9fdffbbf7g17/bg11/dg11/1g41/3fffff1g11/bfffffbfffff9g260/bffdg11/5ff9fffff9ff5ff9f",
  "fdg14/9fffffbg20/dffffffffbg14/dfffff7g20/dfffffdffdffffffffbff9ff9ffdg14/ddg16/ddfbff",
  "fffdg17/9ffffffffbbg22/9dffffdfffff9g29/9dffffbbg34/bg11/bbg22/9dfffffff7ffdff5ff9ff9f",
  "ffff7g20/b9g10/dffbg14/bg12/dfbfffbg131/7fffffbf9g17/5fffff1g21/dg19/3fffff1fffff5fffb",
  "fbfffffdfffdf9fffbf7g129/7ffffdfffffddg10/dg29/dffffffdg41/dg22/bffbffbffffffffdffffff",
  "ffbff3ffbff5g35/7fffff3ffffffffbg20/7fffffff"]

/-- Packed bitset 74 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask74 : Nat := sunMask% [
  "g22/dfffff7g11/7g41/5fffff5g171/dfdffffffffdffdffdg36/7fffffffdg21/dfdg146/dg23/dg17/b",
  "g17/dg23/dg36/dg22/dg35/d3g29/dg275/5fdfffffdg27/dg17/5f7fffff7fffffffffbg11/dfdg27/dg",
  "47/dg11/7g29/dg275/5f5fffff7g11/7g15/dg17/dfffffff5g29/7g21/dfffff5f5g11/7g27/bg11/dff",
  "fffff5fffff5g11/dfff9fdfffff7g147/7ffff9g48/5g65/7g10/bffffffff7g14/bg20/7g15/bg49/dff",
  "bffdfffffdg20/bffffff9g19/dfffffdg15/9fdg35/dg11/5g41/7fffff5g23/dg275/7g11/5g77/7g29/",
  "dg11/dg21/dg17/dfffffffdg17/dg75/dfffffbg70/dg14/7ff9ffdg38/dg194/5fffff5g21/dg25/5fff",
  "ff5fffbfffffffdfffdfdfffff7g141/dg139/7g41/7g35/7fffffff"]

/-- Packed bitset 75 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask75 : Nat := sunMask% [
  "g28/7g11/7g41/7fffff7g20/bg20/dg14/dg36/dg10/dffffffffdg21/dg28/dg17/dffdg39/7fffffffd",
  "g21/dg148/dg59/dg17/bg17/bg24/dg47/dg10/d3g22/dffffffdg275/5fdg11/7g21/dg17/5f7fffff7f",
  "ffffffffbg11/dfffffbg23/dg47/9g11/3g29/9g275/5f5g17/7g15/dg17/dfffffff5g51/dfffff5f5g1",
  "1/7g39/9fffffff5fffffdg15/bg154/dfffff9g134/7g35/7g15/bg49/dg39/9g19/dfffffdfffbg11/9f",
  "ffffbg31/dg53/7g293/dg11/5ff9ffffffff5g20/9g26/dffffffffbg20/7g20/dffffffffdffffffffbf",
  "fdg20/dg26/dg26/bbg28/dfffff9g29/9ffffffbg46/bbg22/dg14/7ff9ffdfffff7g21/bg10/dg17/bg1",
  "2/dg163/7fffff7g41/7g11/7fffbg19/7g140/ddg40/dffffffdg79/dffffffffbff7g41/7g14/bg20/7f",
  "ffffff"]

/-- Packed bitset 76 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask76 : Nat := sunMask% [
  "g20/dfffffff7g11/7g15/dg17/3fffffff7fffff7g20/bg35/dg107/dffffffdg10/dfffffdg36/7g178/",
  "dg11/9g11/dg35/dg35/bg12/7g22/bg11/dg24/dg11/3g22/dg264/7g17/5g13/7g21/dg17/5f7fffff7f",
  "ffffffffbg29/7g11/dg47/9g11/7g29/bg275/dg16/dg17/ddg17/dg119/bg29/bg160/9ff7g45/df7fff",
  "ff7g57/dffffdfffffdfffffdff7g14/9dg19/7g15/bg47/7f7fffff7g11/7g21/9g19/7fffffffffbg11/",
  "bg91/7g305/7ffdg11/dg17/dg56/7g20/dg17/bfffffdg36/dg34/bg23/dg11/9g29/9fffffbbg46/bg23",
  "/dg11/dff7ffdffffffff7g21/dg10/dg194/7g27/dg25/7fffff7fffbg19/7g129/7g10/dg11/dg29/dg9",
  "8/7g41/7fffff7g29/7fffffff"]

/-- Packed bitset 77 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask77 : Nat := sunMask% [
  "g20/dg19/7g15/dg17/bfffffff7fffff7g20/bg143/dffffffdffffdg11/dg36/7g29/dg148/dg23/dg35",
  "/dg35/bg12/7g11/dg22/dg36/3g287/7g17/5g35/dg17/5f7fffff7fffffffffbg11/dg17/7g11/dg47/9",
  "g11/7g29/9g310/b9g17/dfffffffbg11/bg45/dg13/bg39/dg29/bg155/7g53/5g76/9ffbffdff7g14/9d",
  "g19/7g15/bfbg45/5f7fffff7g11/7g21/9g19/3fffffffffbg11/dg91/7fffff7g299/7g89/7g20/dg17/",
  "bffbffdg17/ddg16/ddfbg32/bg23/dg11/9g29/9dffffbbg46/bg23/dffffffff7ffdff7ff9ffbfffff7g",
  "20/bg11/dffbg165/7g53/dg25/3fffff7fffbfbfffffffffdfbfffff7g129/7g11/dg181/7fffff7g29/7",
  "fffffff"]

/-- Packed bitset 78 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask78 : Nat := sunMask% [
  "g13/7ff7g11/7ffffffffbff7fff5g11/dffffbbg11/3fffffff7fffff7g20/bg12/7g10/5df7ffffffffd",
  "ffffffff7fffffffff7fffff5g23/7f7fffff7g29/7g20/dg11/5g11/5g12/5g22/d7g17/dg52/bfffff9f",
  "fbg20/dfffffbg47/bffbg20/dg11/9fffff9g12/dfffff9g41/9g16/bg11/77g22/3g11/5ffffffbg16/d",
  "dg11/3g34/7g252/7g41/5fffff1g23/5f7fffff3fffffffff9g29/7g11/dg29/1fffff5g11/9g11/7g29/",
  "bg17/7g10/7g11/7ff7g45/7f7g32/7ff7g161/bffbffffff9g11/9g17/dfbfffffbfffffffffdfbg69/df",
  "ffffdg23/dg17/dg172/bff3g21/bfbg21/df7fffff7fffffffffdg52/dfffff9ffbff3ff7fff9fffff9ff",
  "ff9dg19/7g15/bfbffdg50/3fffff3fffff7fffdfffff1fbfffdfffff9g11/1f3fffff3fffffffff9g64/7",
  "ff7g35/7fffff7g26/7g275/dfffffdfffffdffffff9fffff9fbffdffffffbg19/bfffffffff9fbg14/7ff",
  "bg20/dg17/bffbff9g17/99g16/ddfbg15/dg16/bffbg20/dg11/9ffbff9ff3g20/9bffffbbg19/7ffffff",
  "fffbfbg14/bffbg20/dff7ffffffff5ff7ffdfffffdff7g32/dff7g32/7g132/7g13/7g11/3g21/bfbfffd",
  "g25/3fffff7fffbfbg11/bg135/7g10/dg11/9g18/7g10/9bffffbg12/bg17/bffffdg11/bg11/7g23/7ff",
  "ffffff7g41/7g32/7ff7fffffff"]

/-- Packed bitset 79 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask79 : Nat := sunMask% [
  "g16/7g20/bff7g15/dg25/7fffff7g20/bg12/7g31/7g39/7f7fffff7g29/7g32/7g11/7g36/7g70/bg29/",
  "dfffffbg47/bg23/dg11/9g83/bg11/77g22/7g11/5g23/dg12/3g34/7g252/7g47/9g23/5f7fffff7ffff",
  "fffffbg29/7g11/dg35/dg11/9g11/7g29/bg289/bffbg18/9g19/bfffffbg11/bg315/bg23/dg76/9ffbf",
  "f3ff7fffffffffdffff9dg19/7g15/bfbg53/3g11/7fffffffffbfbfffdfffffdg19/3fffffffffbg64/7g",
  "38/7fffff7g26/7g281/dfffffdg17/dg53/7g23/dg17/bffbff9g17/99g16/ddfbg32/bg23/dg11/9g29/",
  "9fffffbbg46/bg23/dg11/5ff7g11/7g32/dff7g32/7g132/7g25/bg21/bfbfffdg25/3fffff7fffbfbg11",
  "/bg135/7g10/dg11/dg29/dg65/7g74/7g32/7ff7fffffff"]

/-- Packed bitset 80 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask80 : Nat := sunMask% [
  "g13/7ff7g11/7ffffffffbff7g15/dg17/bfffffff7fffff7g20/bg35/dg107/dg11/5g11/5g35/d7g70/b",
  "fffff9g23/dg53/bg35/9g24/bg58/bg11/77g59/dg11/3g287/7g47/bg23/5f7fffff7fffffffffbg29/7",
  "g11/dg47/9g11/7g29/bg311/dg17/dg119/dg190/bff7g21/bg23/df7fffff7g62/dfffffdfffff3ff7ff",
  "fffffffbffff9dg19/7g15/bg55/7g21/bfffffdfffff9g19/7fffffffffbg64/7ff7g35/7g308/dg11/dg",
  "12/bffffdffffffbg46/7g23/dg17/bfffff9g35/ddg34/bg23/dg11/9fffff9g23/9fffffbbg46/bg23/d",
  "g11/dff7ffdffffffff7g32/dff7g165/7g13/7g11/7g21/bfffffdg25/7fffff7fffbg149/7g22/dg95/7",
  "g107/7g10/"]

/-- Packed bitset 81 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask81 : Nat := sunMask% [
  "g37/bffffffdg11/dg52/bg155/7g11/7g12/7g94/bfffff9g23/dg53/bg35/9fffffbg12/dfffff9g41/d",
  "g28/7g59/ddg11/bg34/7g300/1g23/dg17/dg41/dg29/5g59/bg40/7g83/7g186/9g328/bg24/bg23/dg1",
  "7/dg64/3ffffffdfffff9ffffbdg35/bg71/dfffff1fffffdg17/9g17/9g412/dg18/dfffffdffffdg53/7",
  "g41/bfffffbg71/bg35/9fffff9g23/9fffffbbg46/bg23/dg11/dg264/bfffffdg35/bg268/7g23/7g83/",
  "7g10/"]

/-- Packed bitset 82 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask82 : Nat := sunMask% [
  "g16/7g20/bff7fff5g11/dg25/7fffff7g20/bg155/7g11/7g107/bg29/dfffffbg47/bg35/9fffff9g18/",
  "bg58/bg11/77g34/5ffffffbg16/dg12/bg34/7g252/7g41/5fffff9g23/dfffffff3g39/7g11/dg29/7ff",
  "fffdg11/bg41/bg289/bffbffffffbg11/9g19/bfffffbg11/bg293/bg116/dfffffdffbff7ff7fff9ffff",
  "f9ffffddg35/bfbg53/bfffff3fffff7fffdfffffbfffffdg17/9fbfffff3fffffffffbg64/7ff7g68/7g2",
  "81/dfffffdg17/dg53/7g41/bffbffdg17/9bg16/ddfbg56/dg11/9g29/9fffffbbg29/bg16/bg23/dg11/",
  "5ff7g11/7g32/dg35/7g132/7g25/bg21/bg31/3fffff7fffbfbg170/9g30/bg52/bg11/7g107/7ff7ffff",
  "fff"]

/-- Packed bitset 83 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask83 : Nat := sunMask% [
  "g16/7fffdf7g14/bff7fffdg10/bdfbdfbg20/77ffdf75g19/bg12/7ff7g13/77f7g11/77ffffffff7g29/",
  "7f7fffff7g29/7g20/7fffff7fffff7g11/3fffbfffffbg17/bffffffff7fbffffff7g10/bg53/bg26/dff",
  "fffbg44/bffbg23/dg11/dfffffdfffdfffffdg19/bfffbfffffffddg34/bg12/7ff7g19/7fffffffffdf7",
  "fff9g19/dg12/7g32/9f7g161/dfffffffffdg19/dg11/dg33/dg14/7g17/5g20/9ff5fffffdffdfffff9g",
  "14/5f7fffff3fffdg14/bffdfbdg14/7ff7ffffffffdg29/5fffffdffdg20/7ffffffff7ffdffdg14/dff9",
  "g148/7g17/7dffff7ffffffbfffffdffffbbg22/3fffff7fffffbg12/dffffbg42/dfbfffdffdg10/bdfbd",
  "ffdg13/bfffffbffffffdffffbg270/7g77/7g58/7ffffffffdfffff5ff7bffdfffffdfffffffbbffdg13/",
  "7g11/77ffffbg11/bg33/5f7fffff3fffff75ffff7fffdg11/dfbfffdg11/5f3fffff3fffdffdg64/7df7g",
  "38/7fffff7g24/df7g24/dfffffdg14/dfffffdffdfffffdfffffdffdffdg196/7g11/dfff5fdfffdg11/d",
  "fffffdg29/dg19/7g143/dfffff7fffffdfffffffffdg11/bfffffff9dffffbfffbg20/dg22/bg15/7ffff",
  "fff5ff7fffff7ff5ff7ffffff7ffff7dg11/dfffffffdg11/dff7g30/df7g132/7g25/bg12/9g11/dfffff",
  "fffdg19/37ffdf75ffffbffffffbffdfbdg134/7g10/dg17/dfffdffffffff7g10/9g33/dg19/bg51/bg11",
  "/dg22/7g32/7ff7fffffff"]

/-- Packed bitset 84 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask84 : Nat := sunMask% [
  "g20/dg35/dffffbg24/dg22/bg29/77f7g11/7g47/7g29/7g182/dg50/bg38/dg47/dg35/bg35/7g35/dg4",
  "7/7g270/5g53/dfffffff7fffdg17/dg29/dg71/dg17/dg169/7g47/3fffff7fffffbg17/bg62/bdg19/bg",
  "17/bg407/7g39/dg25/7fffffbg11/bg33/5f7fffff7fffff7g21/dfffffdg11/dfbfffff3fffdg67/7g47",
  "/7g51/dfffffdg35/dfffffdg286/7g143/dfffff7fffffdg29/ddg29/dg46/7ffffffff7ff5ff7g32/dg4",
  "7/7g212/3fffff7fffffbg11/bg373/"]

/-- Packed bitset 85 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask85 : Nat := sunMask% [
  "g40/7g15/dffffbg20/7fffff7g20/bg12/7g31/7g39/7f7fffff7g29/7g32/7g11/7g36/7g100/dg50/bg",
  "26/dg11/dg83/bg35/7g11/7g23/dg47/7g252/7g47/dg23/5f7fffff7g21/dg17/7g11/dg35/dg23/7g29",
  "/dg169/7fffff7g41/3fffff7fffffbg17/bg62/bdg19/bfffffbg11/bg422/7ff7fffffffffdg11/dg13/",
  "7g11/7fffffbg53/7fffff7fffff7g15/dfffffdg11/df3fffff3g74/7g38/7fffff7g26/7g359/7g143/d",
  "g11/dg29/9dffffbg47/bg23/5g11/5ff7g11/7g32/dff7g32/7g212/3fffff7fffffbfffffffffdfbg135",
  "/7g193/7g32/7g10/"]

/-- Packed bitset 86 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask86 : Nat := sunMask% [
  "g16/7g20/bff7fffdg11/dg31/7g20/bg12/7g31/7fffffffff7g37/7g29/7g32/7g11/3g38/bg17/bg80/",
  "dfffffbg47/bg23/dg11/dg83/bg35/7g11/7g23/dg300/7g41/5fffffdg23/dfffffff3g39/7g11/dg29/",
  "5fffffdg205/7g17/7fffff7g41/7fffff7fffffbg17/bg44/bg17/bdg19/bfffffbg11/bg422/7ff7fffd",
  "fffffdg11/dg25/7fffffbg53/bfffff7fffff7fffdg11/dg17/dfbfffff3g74/7g44/7g26/7g287/dg71/",
  "7g143/dg11/dg29/9dffffbg47/bg23/5g11/5ff7g11/7g68/7g158/bg53/3fffff7fffffbg147/7g10/dg",
  "30/7g10/9g53/bg119/7g10/"]

/-- Packed bitset 87 in the quad geo6r02pos y certificate. -/
noncomputable def certificateQuadGeo6R02PosYMask87 : Nat := sunMask% [
  "g16/7g27/dg11/dffdg22/77ffff77g19/bg12/7ff7g38/7g37/7g29/7g32/7g21/bg28/bffffff7g10/bg",
  "131/bg26/dg11/dfffffffffdg29/bg43/bg35/7g35/dg45/bg205/dg33/dg14/7g41/5ffffffffdfffffd",
  "g14/dfffffff7g18/bffdfbdg26/dg38/dg50/dffdg166/7g12/bfffffdffffbbg22/3fffff7fffffbg12/",
  "dffffbg42/dg19/bdfbdg16/bg17/bg270/7g77/7g80/dg13/bfffdg25/7fffffbg11/bg47/75ffffffffd",
  "g11/dg17/dfbfffff3g72/dg71/dg26/dg20/dffffffffdg11/dffdffdg230/dg55/7g143/dg11/dg21/bf",
  "ffffff9dffffbfffbg43/bg15/7fffffff7g21/7g71/df7g183/dffffffffdg19/37ffff77ffffbffffffb",
  "ffdffdg176/7g10/bg53/bg130/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R02PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R02PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R02PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R02PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R02PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R02PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R02PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R02PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R02PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R02PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R02PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R02PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R02PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R02PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R02PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R02PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R02PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R02PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R02PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R02PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R02PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R02PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R02PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R02PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R02PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R02PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R02PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R02PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R02PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R02PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R02PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R02PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R02PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R02PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R02PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R02PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R02PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R02PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R02PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R02PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R02PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R02PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R02PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R02PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R02PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R02PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R02PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R02PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R02PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R02PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R02PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R02PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R02PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R02PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R02PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R02PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R02PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R02PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R02PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R02PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R02PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R02PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R02PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R02PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R02PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R02PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R02PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R02PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R02PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R02PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R02PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R02PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R02PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R02PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R02PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R02PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R02PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R02PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R02PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R02PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R02PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R02PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R02PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R02PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R02PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R02PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R02PosYMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R02PosYMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 29829, 90912, 9137, 9179, 127049, 131335, 155140, 80228, 127002, 85308, 22449, 169953,
    22533, 143031, 222148, 40849, 145396, 50221, 100696, 214854, 224839, 151904, 33573, 91427,
    34221, 164322, 31059, 129871, 82146, 54560, 257567, 246930, 50224, 219441, 22666, 308, 27604,
    27639, 37252, 52552, 38344, 109558, 131699, 34280, 127140, 231394, 27666, 27963, 9268, 160452,
    215057, 297369, 41080, 75937, 83418, 231705, 63641, 90954, 89265, 170080, 86807, 103492,
    55791, 10120, 257209, 206005, 55410, 89398, 41317, 100864, 83558, 134893, 185140, 82270,
    260708, 154148, 28053, 55625, 173178, 35385, 114133, 191590, 231685, 109633, 119583, 101435,
    81038, 10031, 104452, 104417, 10868, 64519, 23738, 151962, 10772, 25075, 23374, 183521,
    170374, 930, 249246, 10855, 134934, 55840, 11108, 164744, 103465, 970, 10510, 266921, 37620,
    56075, 23139, 170387, 41392, 1530, 23585, 64508, 120312, 265794, 91742, 83547, 65023, 85572,
    177189, 11410, 243246, 48481, 282542, 65668, 65470, 221594, 297379, 42240, 173470, 320532,
    55861, 64826, 202478, 221521, 287340, 80842, 265349, 226181, 81134, 4354, 235968, 24342,
    92679, 76911, 12108, 65290, 81161, 215621, 161098, 15164, 243293, 303629, 287311, 252800,
    173741, 128031, 256271, 234897, 171189, 65807, 188775, 266076, 86093, 173777, 121095, 64973,
    49683, 127779, 105040, 33929, 176425, 130042, 11962, 12469, 243202, 112053, 29140, 48762,
    67866, 156211, 235816, 138875, 83948, 49640, 295169, 94209, 145560, 253245, 128511, 176999,
    219849, 123025, 206474, 177108, 198064, 29304, 220331, 257381, 287201, 235713, 15032, 221642,
    262278, 90408, 67450, 207360, 165199, 99712, 159059, 159371, 90964, 297332, 188849, 65181,
    112366, 147055, 170545, 226517, 3322, 111118, 262270, 163444, 166026, 242268, 89994, 12133,
    257578, 41585, 146580, 130426, 82596, 195322, 282995, 1916, 322029, 236739, 120842, 170448,
    243438, 316196, 257584, 186137, 3488, 224412, 153764, 38815, 247144, 12388, 25316, 83835,
    121530, 31771, 28289, 41773, 24064, 119585, 132303, 111604, 89020, 81415, 3595, 43804, 232820,
    3612, 138112, 33985, 230917, 251783, 110085, 93122, 78342, 14617, 68554, 12659, 119189, 33763,
    177519, 53155, 119209, 52026, 278712, 177582, 42561, 241347, 14747, 105503, 171399, 159571,
    138261, 265419, 170843, 220317, 94032, 156475, 43687, 284559, 166634, 200992, 59071, 253389,
    138329, 15069, 198110, 94096, 89897, 165961, 185862, 131100, 170649, 24408, 25210, 25217,
    286890, 38949, 229994, 11211, 133996, 147298, 2083, 153272, 101178, 232619, 101049, 243190,
    267378, 66808, 31953, 250505, 43336, 31984, 43478, 58314, 247588, 276508, 114572, 258674,
    258793, 295112, 220178, 84231, 58900, 145995, 201385, 260904, 243909, 249506, 58530, 156283,
    309528, 114713, 106457, 105640, 211938, 105656, 82458, 77759, 171702, 306239, 160657, 207323,
    39650, 310528, 132616, 121882, 105849, 170957, 115622, 118158, 25046, 32159, 220399, 67585,
    101854, 77923, 188847, 261849, 81254, 103847, 250809, 213748, 42542, 215911, 216081, 177450,
    238263, 41983, 50018, 240268, 100073, 211418, 216116, 181855, 186126, 128683, 285415, 87758,
    285469, 309634, 116005, 119340, 212023, 322032, 157011, 287411, 201027, 32725, 238564, 287429,
    15992, 287443, 322061, 322075, 87762, 90553, 322093, 244254, 16094, 322101, 5213, 253701,
    306366, 44155, 69851, 258246, 322113, 285664, 69989, 139578, 238631, 212187, 49087, 167223,
    257453, 155370, 5421, 322130, 162842, 206747, 171885, 201808, 195630, 167348, 16510]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [322145, 257180, 295346, 16606, 116707, 321542, 322171, 322188, 294107, 287654, 302206, 287669,
    178396, 221656, 94627, 247728, 111422, 287715, 81726, 322203, 99828, 167689, 295421, 178498,
    5681, 100166, 306525, 213857, 178604, 322218, 5773, 82845, 322236, 322249, 322265, 154741,
    5954, 322282, 82854, 17180, 322292, 6037, 135438, 287753, 212468, 82871, 287766, 244817,
    287786, 261561, 268200, 71237, 131237, 308724, 228102, 186966, 59653, 209876, 154781, 146178,
    274642, 322318, 322331, 157468, 266230, 312349, 280323, 287850, 287868, 217202, 206825, 17593,
    217246, 6771, 233692, 17697, 287881, 322347, 262178, 308740, 307938, 276887, 29546, 45461,
    308760, 228304, 287894, 225364, 322359, 129799, 322375, 301051, 287925, 211251, 53669, 322385,
    322405, 287962, 17894, 262045, 287974, 322424, 45694, 204669, 287984, 145759, 288010, 299946,
    217506, 322443, 322455, 32955, 288016, 288053, 288069, 140662, 286945, 290449, 313224, 225485,
    189541, 124252, 242736, 322476, 232290, 322488, 182472, 237673, 295742, 284710, 297029,
    322502, 168409, 322512, 322532, 289796, 132971, 81851, 292027, 204790, 96567, 19012, 315057,
    234172, 288230, 288249, 286218, 141207, 266382, 306834, 322552, 232473, 135753, 79694, 125450,
    265974, 322566, 125459, 19502, 322579, 322601, 302316, 300536, 302418, 85005, 288355, 254980,
    174889, 150908, 288371, 309504, 322622, 288396, 179905, 288403, 275739, 134516, 141615,
    158739, 322632, 288422, 288448, 256992, 284979, 97255, 303708, 322643, 218589, 304998, 8943,
    297468, 322658, 97588, 313163, 312930, 288499, 288522, 40019, 117295, 265688, 288531, 322674,
    262906, 74283, 188253, 310834, 202029, 288582, 97791, 288637, 292808, 108434, 108456, 108476,
    199570, 260462, 260472, 110896, 255468, 281306, 113449, 279229, 312952, 108652, 47578, 142340,
    110939, 219016, 301918, 175170, 85148, 302435, 307158, 322702, 266907, 322705, 246620, 307208,
    322721, 276095, 322737, 313700, 322757, 199904, 199949, 109102, 255780, 37130, 322769, 322790,
    199975, 142635, 29685, 322808, 21848, 322825, 188445, 181203, 321408, 322845, 98172, 322848,
    322867, 62787, 21935, 98217, 279643, 27380, 113680, 126819, 188518, 322884, 22039, 75222,
    322897, 22125, 151899, 169911, 109457, 256165, 297287, 322924, 310520]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 38256, 221771, 35, 75437, 89, 75452, 75516, 82074, 119871, 75402, 22439, 103806, 29840,
    119813, 63124, 22356, 209093, 75485, 27727, 29881, 170260, 75799, 31024, 31145, 134861,
    203310, 40838, 85829, 537, 241999, 76098, 155307, 258521, 64397, 37299, 75905, 342, 33628,
    9513, 155060, 10486, 9286, 85365, 117780, 63883, 76775, 160487, 10158, 24293, 76791, 75830,
    1479, 146802, 155530, 160629, 56775, 307387, 207116, 197951, 235511, 249487, 279, 129883,
    200891, 38566, 31806, 129454, 27842, 80782, 103998, 236688, 23358, 89538, 101112, 22834,
    247046, 88930, 39169, 28883, 207171, 28194, 164223, 163107, 232974, 303242, 266339, 173750,
    308638, 66549, 258203, 65786, 53348, 78156, 68485, 28992, 121011, 155081, 231737, 132014,
    103614, 176575, 176583, 132027, 242136, 190291, 267585, 30466, 159516, 257628, 67893, 156234,
    152174, 258837, 3926, 148102, 114646, 156271, 253411, 131460, 71161, 128778, 270603, 322936,
    71437, 29504, 194113, 158408, 286984, 228991, 260080, 221078, 322946, 303071, 316985]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [54784, 54368, 185179, 119940, 48162, 151935, 169, 75782, 86009, 308621, 412, 80490, 256247,
    224971, 55717, 120328, 104550, 127462, 192332, 58296, 32427, 25634, 3824, 161782, 68142,
    222603, 208490, 322975]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [54784, 54368, 185179, 9447, 75782, 256880, 151935, 54533, 308621, 256247, 87034, 412, 224971,
    104920, 55717, 103942, 127462, 226039, 257600, 234928, 192332, 32427, 222603, 308808, 284668,
    303044]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54822, 185179, 188651, 235487, 75782, 48162, 151935, 54533, 91843, 308621, 253187, 224971,
    55717, 56132, 103942, 127462, 226039, 166008, 87034, 32427, 68142, 284668, 256618]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [75387, 54822, 119940, 169, 202235, 75782, 98437, 22726, 151935, 224971, 104920, 54533, 120328,
    55807, 188651, 58171]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38256, 221771, 80221, 75439, 80207, 22356, 75485, 63124, 164278, 50726, 75605, 22404, 82074,
    91407, 37299, 119871, 75516, 143016, 119813, 209093, 83088, 9372, 22796, 48214, 29891, 50789,
    225987, 214813, 214797, 412, 33738, 9447, 9513, 196713, 100760, 85365, 229978, 100832, 33628,
    146750, 258502, 111939, 185179, 9286, 99638, 120058, 10616, 127103, 256880, 241999, 151935,
    241055, 31689, 55077, 242680, 342, 242835, 103942, 64680, 231044, 197270, 76775, 54533,
    155056, 23551, 22696, 230832, 55732, 89538, 76791, 230885, 182993, 118895, 55717, 75830, 1067,
    91843, 247046, 117879, 76834, 121011, 184585, 31806, 10158, 129455, 23358, 76322, 22834,
    76814, 120546, 41357, 185219, 209239, 163107, 256920, 303242, 87034, 207116, 121331, 103528,
    197951, 37912, 155081, 322987, 215531, 258622, 43250, 43275, 263357, 42407, 307476, 132014,
    58181, 103614, 105392, 15434, 66894, 249487, 159516, 4613, 252942, 258837, 153354, 3926,
    127873, 4040, 278862, 201399, 80401, 103443, 131678, 104434, 103998, 236688, 35837, 37963,
    170520, 166702, 211983, 236201, 23987, 164223, 308640, 232974, 226323, 120761, 196274, 173758,
    66549, 2498, 101545, 220056, 3426, 4380, 57786, 11676, 306080, 231737, 120711, 145849, 65480,
    85602, 131967, 173479, 29065, 252749, 65545, 81340, 92262, 81349, 28585, 197466, 87465, 54526,
    257600, 196234, 94167, 200775, 223675, 122231, 93740, 110106, 190301, 34561, 32382, 266106,
    3694, 4558, 90185, 87497, 258659, 67741, 251796, 67810, 38044, 207459, 191964, 307501, 177494,
    175756, 93902, 105483, 115280, 114615, 163633, 114634, 3905, 258849, 290656, 323005, 253331,
    67098, 122608, 249125, 309406, 143270, 66337, 106622, 36097, 284668, 271671, 19123, 312796,
    96759, 239399, 84951, 316985, 196908, 85049, 152659, 73396, 258364, 269598, 194582, 323011,
    199514, 20927, 97804, 308455, 269666, 135880, 272168, 307083, 85113, 264853, 206693, 286631,
    265056]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 35, 54784, 54368, 75402, 103806, 9188, 22439, 235487, 537, 40838, 89, 33565, 203310, 155307,
    75527, 64397, 31145, 160487, 10486, 235511, 29840, 170260, 103513, 308621, 160629, 39169,
    207171, 307387, 308638, 65786, 78156, 252908, 234928, 203151, 192332, 67893, 243628, 222603,
    71427, 71584, 286984, 260080, 303044, 303071]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 54368, 27488, 103806, 9188, 109571, 214824, 249193, 537, 29840, 33565, 188651, 64397,
    257021, 52751, 203306, 80333, 9538, 63344, 82313, 170238, 307387, 235511, 128094, 67253,
    88873, 222225, 129460, 163078, 30203, 86031, 39169, 207171, 258422, 100378, 165316, 252908,
    119155, 203151, 192332, 248986, 243628, 232753, 175785, 152174, 230721, 25845, 71427, 157974,
    286984]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 75402, 109571, 235487, 537, 146725, 188651, 80333, 76108, 155307, 27488, 86031, 52751,
    34224, 82313, 82572, 29840, 88873, 56132, 103513, 160629, 39169, 165316, 81278, 78156, 128094,
    119155, 186215, 67895, 243628, 106334, 44898, 312708, 286984, 303044]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 75402, 89, 134861, 103806, 22439, 235487, 537, 85829, 188651, 155307, 76098, 203306,
    64397, 31145, 160487, 165316, 235511, 52751, 29840, 279, 56132, 24293, 101112, 103513, 163078,
    155530, 160629, 39169, 207171, 28194, 308638, 145550, 65784, 78156, 242136, 32427, 67893,
    152174, 93944, 114646, 144765, 71427, 71584, 286984, 260080, 303071]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38256, 219396, 80221, 75402, 22356, 54822, 52749, 29840, 9372, 209093, 37299, 104164, 22428,
    27523, 29891, 164278, 119871, 48187, 31024, 232518, 33628, 85829, 9286, 342, 83278, 22796,
    206062, 111939, 229978, 225987, 63687, 33732, 63588, 91647, 235487, 146725, 134861, 91577,
    162343, 151935, 146383, 230832, 188651, 99638, 242680, 127103, 155307, 30329, 35593, 31806,
    27868, 752, 75719, 76771, 247047, 103942, 1620, 155056, 134092, 127593, 279733, 34860, 103513,
    34224, 56132, 98524, 130283, 89538, 155290, 38159, 160629, 170614, 270282, 136200, 1349,
    51290, 104772, 63883, 103998, 24293, 22834, 10206, 50956, 117869, 88940, 323031, 30222, 12254,
    252962, 256920, 87034, 90016, 66549, 145550, 232040, 165483, 43275, 176736, 77164, 252673,
    54533, 103443, 131674, 101087, 104434, 112231, 38586, 55807, 86834, 120546, 56087, 236600,
    166008, 2391, 28194, 120899, 91037, 288933, 173758, 144483, 65784, 81278, 65900, 185906,
    66575, 4380, 11676, 37912, 323055, 43185, 206103, 43250, 29089, 197466, 223635, 132010,
    223675, 34561, 87497, 105392, 34591, 249487, 67880, 210880, 123054, 171653, 290926, 85507,
    43720, 132582, 237690, 30536, 323067, 68417, 106816, 211847, 136659, 15145, 236688, 120407,
    252579, 295076, 28913, 134170, 220017, 100378, 196282, 41631, 144161, 209195, 257375, 155081,
    230032, 80698, 220097, 53135, 263321, 56562, 130348, 176502, 263347, 307478, 189114, 58181,
    94167, 83864, 84214, 226896, 36324, 110106, 138534, 32382, 3694, 4558, 90185, 251796, 43825,
    112720, 231513, 3824, 67895, 93883, 175756, 105483, 128484, 84269, 3926, 53451, 266844,
    131460, 52120, 106577, 211436, 32572, 243853, 283050, 43787, 165106, 123320, 208304, 323085,
    284668, 256618, 322936, 323100, 212587, 153648, 323108, 128826, 315553, 220801, 280471,
    299903, 172025, 204675, 254417, 315621, 323124, 157974, 323150, 193906, 36780, 254512, 305116,
    289766, 313499, 323159, 245289, 144049, 158408, 221005, 312796, 179694, 125331, 84951, 46712,
    316956, 323170, 239503, 172300, 239516, 240697, 152659, 310290, 194343, 141738, 323196,
    130808, 153876, 187847, 229457, 36967, 260407, 194630, 196697, 239880, 218882, 314361, 20927,
    307146, 323215, 277764, 265070, 151805, 269874, 246806, 323220, 310750, 219348, 323234,
    113737]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 75387, 75439, 80207, 75516, 75605, 82074, 50726, 22439, 75485, 214797, 127075, 9946, 83249,
    215035, 169991, 100760, 103806, 54853, 75760, 185179, 9513, 158918, 33844, 38426, 85365,
    99673, 117780, 163078, 127699, 236181, 258502, 160487, 10158, 27842, 257056, 117879, 64680,
    308638, 131967, 172887, 165462, 121958, 42407, 57190, 185800, 207337, 251550, 22655, 184585,
    136966, 55732, 23358, 101112, 83337, 232153, 127462, 219646, 166702, 28883, 84113, 163107,
    308640, 232974, 207116, 50353, 145849, 65480, 147763, 303854, 323255, 92262, 12015, 220164,
    114386, 165545, 290603, 103614, 93083, 242136, 122272, 235801, 202662, 190301, 266106, 14634,
    15434, 127873, 301682, 144765, 67098, 35050, 165912, 115573, 156015, 48970, 261747, 323265,
    209387, 244809, 128778, 238872, 228140, 45926, 289718, 289751, 303071, 316985, 196908, 97231,
    199514, 323290, 142419, 255616, 256177, 311526]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [75439, 80207, 37555, 27488, 63124, 75485, 50726, 75605, 75516, 75808, 34746, 214797, 50789,
    80333, 9447, 9513, 9946, 143016, 85365, 83249, 215035, 100760, 241055, 185179, 35310, 100832,
    33844, 99673, 48214, 22596, 22696, 86031, 64680, 111980, 258502, 117780, 52536, 76108, 242835,
    55732, 241999, 88873, 10158, 76793, 76814, 117879, 76834, 39169, 185219, 163107, 308640,
    77350, 134666, 121011, 114386, 81349, 159516, 243628, 207337, 184585, 234875, 56212, 222025,
    203227, 88919, 41353, 258534, 166702, 209239, 258420, 232974, 2498, 121331, 322987, 145849,
    243513, 196234, 112665, 190301, 67810, 258837, 132084, 127873, 225046, 67098, 68438, 25924,
    190181, 25979, 261747, 323265, 25990, 209387, 6139, 319453, 44898, 238981, 233650, 323300,
    307912, 45926, 60020, 323323, 46238, 307267, 196908, 290391, 290074, 258364, 20802, 199514,
    323339, 299370, 48070, 118851, 103730, 229941, 311526, 169943]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [75387, 50207, 127018, 9080, 37555, 52714, 113750, 80207, 27488, 98437, 104120, 169991, 75808,
    22596, 158918, 54853, 35310, 258503, 85365, 100760, 30982, 52536, 75663, 10158, 89379, 28127,
    76678, 111980, 231417, 88873, 1656, 57637, 222025, 55734, 88919, 323359, 253351, 210252, 1365,
    225846, 56212, 203227, 1028, 76814, 170504, 112081, 127462, 127699, 219650, 265253, 258420,
    308640, 252700, 134666, 121011, 56552, 121444, 128148, 65580, 236181, 122932, 112665, 235801,
    43816, 14634, 240292, 127873, 225046, 206412, 185800, 183565, 190181, 28698, 82486, 244809,
    6139, 319453, 128778, 315571, 259695, 60020, 230232, 289747, 158104, 323364, 60216, 60237,
    152639, 133060, 290391, 290074, 286537, 20802, 246578, 118851, 109494, 27408, 209069]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [75387, 50207, 37555, 52714, 63119, 75516, 82074, 113750, 54375, 98437, 27488, 75485, 214797,
    75808, 161540, 109520, 359, 48226, 169991, 22439, 127075, 117780, 158918, 63403, 38426, 54853,
    22726, 161230, 111980, 30982, 40909, 143016, 258503, 75663, 52536, 275750, 99673, 323345,
    64007, 160487, 38483, 222025, 308638, 165462, 225046, 202235, 1365, 10422, 56212, 1148, 1028,
    101112, 30203, 112081, 127462, 111139, 127699, 84113, 164223, 258203, 134666, 195300, 65480,
    236181, 12015, 266392, 235801, 148296, 14634, 192010, 83955, 173916, 132557, 35050, 185800,
    183565, 68439, 85999, 156015, 30309, 244809, 6139, 128778, 238872, 228140, 315571, 195747,
    45962, 289747, 60237, 316985, 133066, 73396, 290391, 323339, 142419, 255616, 323391, 256177,
    27408, 63083, 209069, 191577]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [75387, 261381, 27510, 75437, 102193, 22356, 75402, 75485, 214797, 52749, 104164, 40838, 75494,
    31024, 22439, 29840, 98437, 48226, 27699, 75760, 75905, 48187, 82074, 9515, 75516, 54822,
    103806, 22513, 235487, 127075, 22428, 232518, 113750, 158918, 54853, 40901, 117780, 278676,
    169991, 143016, 359, 27684, 29881, 63687, 9329, 202235, 267253, 33628, 242980, 163066, 85365,
    206062, 10577, 99673, 85829, 188651, 76468, 80564, 127103, 342, 63403, 104254, 37288, 22726,
    10660, 285132, 33844, 31806, 1148, 27842, 55734, 120205, 752, 63883, 163078, 82359, 38145,
    77164, 104772, 160487, 54533, 2135, 10422, 38483, 130283, 24293, 103513, 88940, 104572,
    252579, 166229, 206103, 266844, 144765, 1357, 131678, 104434, 56132, 136966, 155469, 22834,
    35615, 171020, 55807, 83337, 104550, 91791, 127462, 56087, 10071, 214616, 171029, 251114,
    287260, 92650, 206212, 165264, 3331, 30222, 303243, 308638, 38171, 258203, 232040, 39204,
    185906, 78156, 50353, 121011, 53121, 172887, 165483, 317100, 147763, 43250, 57320, 138502,
    83864, 84216, 148296, 14634, 242376, 15434, 34591, 122415, 303791, 4040, 303802, 301682,
    106577, 15514, 185800, 213768, 68439, 36495, 42999, 84002, 85999, 156015, 1365, 64283, 129454,
    101083, 80782, 101112, 120407, 117865, 232153, 219646, 82368, 92549, 65111, 248754, 247259,
    65636, 242229, 105013, 266036, 1806, 166702, 160629, 28883, 84113, 78111, 196282, 207118,
    145550, 209195, 81278, 197951, 121356, 11666, 28992, 37912, 195300, 83820, 247133, 43185,
    165462, 65545, 49943, 323255, 236181, 43279, 42407, 12015, 57926, 165545, 186193, 103614,
    176583, 227019, 226896, 122272, 235801, 90185, 283109, 25741, 131460, 173916, 111353, 173923,
    240437, 156445, 81526, 84379, 323392, 78727, 43720, 211436, 237690, 35050, 30536, 68350,
    77790, 156541, 68417, 106816, 39710, 173650, 66416, 243853, 159641, 303880, 52629, 30309,
    77124, 311971, 323422, 161937, 323426, 275964, 323441, 116053, 233156, 323467, 306479, 304100,
    300814, 5426, 161131, 224234, 201058, 44599, 216956, 197314, 212337, 323481, 139980, 44790,
    186737, 259398, 128778, 208374, 228140, 322936, 71437, 284341, 210403, 45962, 289718, 305116,
    289751, 323499, 95883, 323513, 163055, 322946, 303071, 316985, 286315, 73396, 97107, 151012,
    303352, 323196, 97231, 323525, 196697, 239880, 199514, 262953, 108769, 307146, 126595, 142419,
    277764, 255616, 219188, 319865, 21740, 113595, 75059, 319946]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 80281, 37299, 89, 75799, 99536, 82098, 75782, 82038, 75452, 230800, 169, 30992, 52753,
    158858, 164249, 537, 83535, 22655, 200891, 129482, 119940, 161540, 99638, 91577, 9286, 104920,
    76775, 1479, 184886, 56704, 202662, 38566, 1389, 127972, 104374, 75830, 86834, 35341, 77228,
    323544, 155670, 102597, 58171, 286910, 159462, 184933, 67007, 166933, 15003, 165912, 115573,
    165933, 67520, 323557, 227269, 287522, 202801, 263725, 210340, 228080, 6293, 289123, 270603,
    303255, 45926, 228991]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [38256, 3, 35, 80281, 89, 82098, 37299, 209093, 22655, 99638, 75452, 75799, 27523, 91577, 9286,
    151935, 200891, 76775, 10158, 166008, 136200, 38566, 75830, 103942, 35341, 207171, 163107,
    252962, 256920, 173758, 242136, 34561, 105392, 66393, 32572, 165912, 115573, 165933, 256618,
    289123, 45926, 228991]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [38256, 50207, 80221, 82038, 54375, 230800, 27523, 30982, 22477, 29891, 37299, 63119, 214812,
    130017, 119940, 161540, 169971, 103407, 63588, 99638, 109520, 64007, 27488, 75808, 75719,
    151935, 103942, 56704, 257375, 223675, 34561, 9286, 48439, 127972, 30179, 247047, 30203,
    173758, 25192, 155081, 85602, 127508, 296880, 189114, 242136, 110106, 32382, 4558, 105392,
    121730, 136272, 256618, 238990, 46061, 18400, 152639, 305659, 229457, 239826, 260407]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 75452, 63119, 82038, 230800, 54375, 37275, 63284, 30982, 22477, 158858, 52753, 22647,
    64007, 161540, 169971, 130017, 119940, 48439, 129482, 98619, 130259, 27488, 235652, 54912,
    109520, 160904, 34561, 144695, 197787, 51365, 323544, 56704, 226928, 1389, 127972, 88918,
    86844, 30203, 38941, 190073, 49603, 154227, 105006, 155670, 210055, 28913, 232977, 190220,
    121948, 296880, 235702, 110106, 32382, 121730, 166933, 115573, 52172, 323557, 227269, 116427,
    263725, 289123, 46061, 18400, 307301, 152639, 169199, 323576, 304598, 231126, 230515]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [38256, 88369, 80221, 80207, 75402, 27488, 52751, 50726, 155140, 80228, 85304, 127049, 164278,
    82156, 9372, 257567, 29891, 9268, 103763, 38284, 205, 75843, 219441, 34221, 34284, 55055,
    22796, 85365, 22596, 9447, 27666, 53938, 54989, 88727, 111939, 229978, 27772, 127191, 31167,
    100225, 234818, 146684, 100832, 100760, 196780, 91647, 37583, 49550, 175645, 91577, 55268,
    34803, 103788, 131357, 230831, 146750, 83285, 9832, 91427, 10138, 242835, 151935, 163422,
    240224, 185179, 188651, 120476, 99616, 23155, 111980, 51282, 129455, 38586, 98524, 34852,
    112035, 316180, 197270, 88873, 55861, 164744, 1620, 75635, 203543, 100896, 155056, 232547,
    940, 129958, 247047, 279733, 172817, 258534, 38159, 265253, 64508, 252637, 206069, 206088,
    86718, 80814, 76834, 164562, 10158, 266028, 303378, 184585, 77164, 76771, 236688, 10242,
    76814, 86844, 63763, 30203, 117869, 266315, 258880, 12133, 39169, 91037, 170448, 4380, 11676,
    11211, 282976, 121011, 56998, 155909, 147316, 114386, 29089, 32257, 88919, 10071, 166000,
    12108, 166026, 287297, 209239, 251524, 185246, 258104, 192093, 258420, 256920, 128031, 87034,
    266339, 80910, 196282, 240332, 101545, 270282, 209195, 51224, 165381, 322987, 83694, 80698,
    65456, 197710, 235781, 293955, 43275, 263347, 215385, 223635, 307476, 22834, 10206, 134170,
    240306, 308640, 145867, 81208, 144483, 2486, 252700, 207238, 50379, 284410, 226730, 48689,
    25316, 38842, 38002, 235709, 186215, 66808, 112665, 251692, 181598, 3694, 185729, 240292,
    105392, 258797, 29140, 221828, 284597, 152204, 261309, 127873, 123025, 222492, 253331, 53208,
    105584, 144546, 78589, 323592, 106757, 68342, 32572, 77790, 253379, 206412, 112981, 81612,
    77087, 165106, 15145, 210252, 129719, 1042, 53089, 41631, 109783, 247168, 162759, 147490,
    177242, 128176, 135121, 188997, 189010, 252354, 57222, 14277, 296439, 319137, 101260, 99753,
    155925, 122178, 163534, 112654, 105286, 192292, 257600, 196234, 94167, 250505, 78312, 200775,
    210758, 36337, 37703, 138519, 14531, 122272, 138534, 266106, 87497, 289264, 231780, 122961,
    87276, 102253, 88740, 58908, 93864, 224104, 93883, 132436, 114617, 153354, 202690, 323601,
    134303, 13603, 13652, 266844, 219849, 290690, 129688, 171500, 177025, 232188, 92428, 171568,
    207311, 323627, 30506, 175445, 166543, 138766, 42964, 253140, 3091, 132582, 133806, 90337,
    112962, 14004, 115554, 68394, 185800, 115590, 290427, 123309, 285042, 201496, 30296, 113051,
    261747, 105884, 48989, 118480, 105889, 144963, 177253, 66622, 289232, 25512, 201656, 15266,
    57232, 92976, 106023, 105198, 106043, 222406, 57290, 307543, 77531, 156151, 31936, 58181,
    84214, 192315, 110085, 267579, 148274, 32382, 247577, 313046, 166812, 175756, 83940, 249351,
    105483, 57479, 263376, 48785, 289289, 131443, 165782, 216081, 198050, 122608, 170810, 38094,
    29258, 41983, 240268, 190356, 171702, 123293, 211418, 4220, 190181, 121882, 43787, 211847,
    105849, 289216, 24207, 115622, 43063, 186126, 28699, 188833, 6045, 258456, 208333, 267089,
    290219, 103688, 312333, 312708, 266230, 289497, 144609, 323634, 323661, 95489, 6674, 271671,
    284911, 322347, 307912, 289561, 30611, 323665, 153648, 307251, 259535, 128826, 157753, 299889,
    172025, 7113, 239097, 157778, 149975, 135599, 289625, 289632, 145745, 254431, 323680, 17996,
    289658, 323704, 323725, 302843, 72111, 212710, 289673, 132874, 45861, 286847, 72267, 323150,
    285968, 60020, 18208, 248018, 95809, 306674, 158077, 289740, 323730, 214072, 289747, 313499,
    323499, 140802]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [18275, 263053, 18301, 179164, 323364, 18314, 323747, 289796, 323323, 46238, 228701, 289817,
    60216, 233856, 190848, 124567, 271858, 103700, 323767, 323783, 187401, 252015, 194074, 289849,
    319522, 323799, 198868, 72679, 204854, 205795, 289865, 141078, 96283, 60662, 259905, 273981,
    269064, 323809, 294356, 153848, 96422, 179477, 323832, 234102, 154878, 323842, 289872, 289903,
    7960, 154891, 309345, 46402, 323863, 282515, 284954, 19014, 179675, 282124, 19123, 220969,
    323878, 254867, 125180, 289942, 290009, 73067, 84951, 323899, 250060, 323911, 290026, 125406,
    46806, 322579, 323924, 293240, 267156, 19581, 300536, 256773, 319685, 290053, 175525, 292423,
    152659, 290074, 323940, 205138, 288388, 29613, 323960, 245884, 245890, 158721, 19943, 288422,
    248443, 323971, 323986, 61659, 125965, 97328, 324011, 97379, 180132, 324019, 299027, 231314,
    286442, 223187, 296143, 102486, 306984, 202374, 324036, 324062, 62257, 324077, 324089, 108050,
    97588, 313163, 229457, 209765, 142074, 188181, 288522, 97642, 194578, 194630, 324100, 34106,
    250908, 230528, 188319, 108481, 266892, 214561, 169400, 131299, 214227, 324126, 316022,
    117407, 47490, 108634, 126390, 74562, 267302, 111237, 318520, 250201, 281348, 206695, 201315,
    180711, 62748, 324143, 302435, 108823, 213514, 151629, 324153, 324161, 302457, 279234, 199860,
    237166, 265056, 312973, 98144, 62787, 324189, 304880, 98217, 113665, 323220, 130997, 301991,
    40741, 301624, 129846, 246824, 314460, 263141, 85255, 126887, 48070, 184572, 321779, 98311,
    109471, 324205, 109494, 324219, 324234, 311526]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [30, 261378, 90912, 37299, 257021, 129871, 131335, 127002, 75605, 209093, 22449, 80533, 22404,
    249193, 222148, 143031, 119871, 48214, 91482, 33565, 143018, 100696, 37252, 214797, 214824,
    225987, 9513, 54344, 246930, 412, 9286, 214813, 231705, 214854, 80333, 90954, 50789, 224839,
    109571, 258502, 196713, 34746, 170080, 342, 38348, 33845, 22655, 242821, 118895, 215035,
    63717, 241055, 134893, 242680, 88395, 102414, 9536, 80294, 256880, 98619, 162695, 120205,
    10616, 131699, 133970, 10510, 64680, 31689, 223572, 56132, 103492, 1011, 80401, 155290,
    197437, 151962, 164576, 86031, 31492, 28127, 234875, 260708, 80490, 104434, 28053, 49902,
    63955, 41317, 103465, 170387, 290776, 211983, 226323, 234897, 136200, 134919, 82313, 28358,
    54533, 103443, 131678, 101087, 27842, 55613, 50284, 104417, 23861, 23378, 91843, 55840, 11108,
    49911, 283019, 146925, 130317, 23987, 256271, 57685, 232411, 2498, 25217, 48521, 196794,
    128094, 283109, 23585, 55625, 55791, 89538, 100912, 249246, 82349, 114173, 257056, 103942,
    117879, 56075, 246976, 164512, 231044, 2333, 65290, 262141, 57666, 163107, 90016, 173758,
    66549, 103528, 121356, 3426, 266076, 37912, 2083, 231737, 284575, 130482, 65480, 42240,
    121095, 232617, 258622, 176425, 143304, 54526, 132014, 39496, 134256, 93130, 34561, 4558,
    90185, 312679, 256326, 67866, 177505, 156211, 163633, 3905, 14747, 106399, 323005, 215911,
    101435, 129460, 91925, 37620, 64036, 41392, 89994, 257578, 28913, 12254, 2418, 232974, 82592,
    155544, 282995, 261849, 220054, 103847, 262149, 31902, 147298, 28535, 323055, 221594, 85602,
    220097, 64973, 98711, 100025, 252749, 197455, 173262, 89020, 122206, 3587, 252908, 103614,
    230917, 223675, 251783, 250467, 118235, 14551, 32009, 128335, 190301, 13446, 258659, 248986,
    271193, 58838, 12659, 258674, 101782, 307501, 177494, 67895, 53155, 209339, 51527, 243628,
    42561, 106298, 265319, 132084, 253245, 309739, 249388, 253427, 213808, 133786, 119777, 67098,
    232955, 309406, 143270, 24826, 114826, 166550, 166569, 78719, 290926, 68858, 105818, 248742,
    207337, 160674, 68438, 101838, 39685, 67450, 25924, 14048, 155987, 3159, 305268, 173669,
    43771, 39112, 165961, 4303, 209387, 284668, 44886, 308724, 44898, 309551, 133856, 266213,
    146178, 71573, 324253, 312727, 312741, 259484, 312763, 307938, 143674, 53669, 290630, 239084,
    324260, 209757, 140472, 254401, 299946, 309266, 124252, 245055, 36766, 312383, 300374, 182472,
    259807, 39867, 7678, 163033, 81851, 292027, 96602, 312796, 306817, 168761, 322552, 85005,
    158662, 258364, 241479, 20067, 88097, 141738, 284979, 317336, 153876, 324287, 33230, 260354,
    312930, 218795, 318073, 251478, 97791, 20927, 108476, 250150, 324289, 196057, 242637, 110937,
    312909]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [221771, 75439, 29829, 75452, 22533, 50221, 54368, 54899, 63179, 75516, 169953, 127315, 83088,
    9188, 160452, 241999, 63124, 83418, 247002, 89241, 23738, 33628, 31079, 34225, 63371, 27963,
    31806, 155276, 76791, 136907, 64519, 249212, 170238, 182993, 256868, 207116, 290826, 104863,
    243365, 94209, 249173, 279, 52552, 51673, 215143, 23374, 55800, 183521, 119730, 170362, 1198,
    1524, 252800, 197951, 188775, 3488, 215531, 38815, 83835, 185598, 309696, 243579, 122231,
    192332, 67741, 247588, 177582, 230721, 71421, 287881, 45473, 168101, 288503, 85113, 312869,
    301918, 126577]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [221771, 75439, 75452, 127315, 27524, 63179, 54899, 75516, 127115, 9188, 63371, 119941, 241999,
    27936, 35310, 120090, 134819, 99945, 86953, 63124, 75808, 33826, 34225, 52536, 27963, 160492,
    30056, 196720, 279, 51673, 25075, 248908, 136907, 55881, 249212, 163436, 170238, 256868,
    89379, 247002, 65279, 290826, 185367, 104716, 156225, 127349, 215143, 23374, 55800, 119730,
    63819, 1184, 166702, 82283, 224851, 100399, 66529, 28988, 3488, 128125, 177217, 3532, 279759,
    185598, 143155, 243158, 309696, 4480, 192332, 192352, 267489, 67741, 232907, 276397, 119250,
    106557, 77619, 230721, 263450, 166489, 285208, 71421, 312980, 287881, 208534, 168101, 292372,
    313261, 324308, 85113, 312869, 153898]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [29829, 75452, 127115, 127018, 50221, 54899, 37555, 63179, 9188, 83146, 160452, 9861, 119941,
    104164, 27604, 99945, 63124, 35310, 63371, 134819, 50956, 30056, 170238, 33826, 34225, 41008,
    196720, 75808, 52536, 27963, 224960, 225846, 91902, 55881, 56087, 256868, 305903, 104264,
    247002, 136646, 41432, 14206, 236221, 290826, 128125, 185367, 104716, 91089, 106557, 75719,
    51673, 112231, 203227, 215143, 23374, 55800, 183521, 109697, 119730, 85892, 63819, 1198,
    28988, 238062, 215531, 38815, 83835, 185598, 232820, 4480, 226913, 267489, 114572, 119250,
    263450, 106816, 6139, 193406, 315551, 312980, 233650, 276936, 324335, 72254, 283552, 322532,
    248104, 302984, 141207, 204976, 265621, 292372, 284041, 102083, 108566, 324308, 312869,
    151510, 126577, 153898]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [221771, 75439, 29829, 22533, 50221, 75516, 169953, 83088, 83146, 33738, 241999, 160452, 155307,
    63124, 35310, 33826, 83418, 99945, 33628, 127140, 23738, 34225, 52552, 27963, 50956, 103513,
    64519, 1530, 136646, 3488, 104716, 94209, 75719, 52536, 51673, 215143, 23374, 183521, 1198,
    56087, 89379, 166702, 161098, 93631, 252800, 57887, 215531, 38815, 83839, 185598, 112053,
    232820, 4480, 128345, 276397, 238124, 106557, 263450, 71421, 233650, 287881, 141207, 292372,
    322622, 288499, 196697, 85113, 312869]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 261378, 90912, 257021, 127018, 127002, 75605, 119890, 209093, 22404, 249193, 222148, 80533,
    143031, 35310, 33565, 54899, 119871, 214797, 48212, 119941, 91482, 63285, 143018, 127115,
    38381, 100696, 54912, 30012, 412, 54344, 214813, 34225, 34746, 33845, 109571, 22655, 27936,
    203562, 38348, 29927, 226071, 104164, 75808, 242821, 63371, 242680, 90954, 88395, 9536,
    256880, 9861, 313282, 134819, 33826, 170080, 137266, 55468, 133970, 102414, 241055, 10510,
    196720, 50789, 27963, 163436, 162695, 120169, 55410, 129511, 223572, 118895, 275240, 215035,
    55811, 91759, 183504, 64680, 52536, 104431, 63955, 183013, 944, 170238, 86953, 256868, 104264,
    76207, 75719, 170051, 41008, 50992, 99945, 103492, 1365, 55800, 51161, 136907, 64140, 151962,
    89379, 38449, 164512, 80401, 160492, 51673, 56212, 23585, 55613, 91902, 104494, 119730, 30056,
    197437, 86031, 211983, 134919, 1011, 28127, 234875, 131678, 23861, 248908, 266921, 55881,
    10047, 246976, 23987, 159204, 243418, 234897, 48444, 224960, 80559, 28358, 80490, 103443,
    112231, 1413, 100912, 51145, 82349, 41317, 114173, 129460, 257056, 85892, 11108, 188681,
    63819, 103465, 1184, 219650, 2333, 283023, 130317, 87021, 13006, 41432, 12225, 130426, 57666,
    2428, 232974, 90016, 57685, 121356, 11192, 266076, 261634, 165426, 121095, 258622, 185367,
    104716, 241200, 143304, 132014, 251779, 4480, 93130, 99783, 312679, 67866, 243628, 37729,
    3905, 175797, 14733, 266960, 132084, 283109, 106399, 121768, 28622, 211372, 128567, 106557,
    68871, 91159, 136200, 101087, 27740, 27842, 100855, 55791, 23845, 219625, 23378, 91933, 91740,
    41392, 114159, 262141, 14206, 163107, 137348, 100399, 66529, 290826, 260863, 173758, 155544,
    65807, 285158, 3426, 249340, 222035, 128094, 28988, 128125, 56504, 252332, 48667, 64973,
    98711, 12388, 232617, 222282, 128148, 100025, 185598, 57125, 243158, 173262, 11965, 14220,
    197466, 122206, 103614, 143215, 250467, 143348, 209300, 39496, 14551, 32009, 32028, 105362,
    226913, 203787, 34561, 192352, 267489, 258659, 248990, 118241, 4597, 232907, 58838, 154176,
    276397, 253039, 105467, 307501, 257629, 156211, 166841, 51527, 42561, 106298, 165698, 119250,
    265319, 173535, 216064, 177004, 165759, 309739, 262715, 223740, 105562, 238227, 115355, 66230,
    133786, 68148, 4186, 232955, 67143, 52107, 24728, 77619, 309406, 263450, 114826, 78719, 67367,
    68371, 105818, 248742, 106816, 25924, 99032, 201415, 3159, 50040, 43771, 153983, 216137,
    82294, 312285, 284668, 44898, 214518, 178896, 266209, 154781, 6461, 312980, 324350, 324353,
    259484, 314040, 290631, 324335, 254401, 259695, 309266, 124252, 36766, 124334, 7383, 268596,
    299447, 283552, 39867, 248104, 81851, 88023, 311672, 302984, 19195, 96602, 324379, 312796,
    282180, 8335, 204976, 313126, 265621, 324395, 292372, 290370, 125642, 218238, 133096, 241479,
    264736, 141738, 284979, 284041, 97174, 33230, 324403, 134796, 218795, 310834, 264803, 324423,
    108245, 294643, 310393, 251478, 108476, 250150, 102083, 324303, 242637, 110937, 324436,
    312869, 151510, 126577, 234733, 312909, 47738, 260629, 153898]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75439, 75452, 37299, 27524, 9188, 129871, 127315, 9513, 231705, 100779, 22449, 63179, 131055,
    225987, 120090, 31470, 9286, 344, 50956, 249212, 134087, 49911, 224839, 99638, 37260, 82060,
    39140, 215143, 155290, 76042, 23254, 120205, 247002, 226323, 54526, 177505, 209339, 313346,
    82313, 101435, 49902, 50284, 63930, 91843, 64036, 65290, 12254, 247336, 57745, 103528, 190125,
    25217, 262149, 37912, 279759, 323055, 252749, 127652, 81349, 4558, 67741, 163633, 41840,
    211885, 67098, 230721, 160674, 305268, 85998, 173669, 45348, 312763, 36770, 212772, 245264,
    73667, 313261, 113423, 180565, 97791, 196057, 239966]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22257, 27524, 75452, 37830, 248686, 9188, 9513, 129419, 50782, 127315, 100779, 98415, 119963,
    136, 29956, 85531, 31470, 170075, 40884, 82060, 55115, 31254, 23729, 134087, 52115, 48163,
    224839, 342, 435, 159323, 10121, 39140, 155290, 76042, 23254, 89711, 214027, 226323, 57745,
    177505, 222604, 90317, 163384, 172724, 28707, 82313, 63930, 1256, 89576, 236573, 183249, 3362,
    247336, 42102, 209261, 190125, 67623, 175692, 33929, 211856, 163633, 14747, 118373, 48844,
    311090, 166640, 67414, 305268, 220399, 45348, 217418, 245264, 168691, 245868, 47227, 73667,
    239966, 208917]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22257, 248686, 231705, 50782, 100779, 33547, 54560, 211775, 170075, 119963, 9523, 170023,
    235652, 85531, 33592, 318936, 100888, 155296, 31254, 31470, 261263, 49911, 40884, 127146,
    225987, 172724, 55115, 104452, 23729, 134087, 52115, 48163, 159323, 10121, 203227, 23254,
    56087, 196376, 222604, 90317, 163384, 435, 28707, 222025, 76042, 109697, 63930, 89711, 214027,
    775, 183249, 236221, 42102, 2455, 209261, 190125, 67623, 279759, 323055, 183051, 33929,
    324461, 220246, 53477, 278617, 118373, 48844, 166640, 67414, 161329, 132174, 217418, 193842,
    245194, 168691, 252409, 245868, 47227, 208917]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [29829, 75452, 37299, 37555, 131335, 9513, 129392, 100779, 83146, 231705, 37260, 33652, 100888,
    40884, 342, 120124, 225987, 172724, 31254, 50956, 31470, 49911, 196713, 55141, 225846, 56132,
    203227, 155290, 89576, 89711, 56087, 196376, 183249, 54526, 91089, 14747, 222604, 224839,
    86296, 104434, 222025, 28053, 50284, 1256, 236221, 65356, 209261, 25217, 262149, 37912,
    279759, 323055, 220097, 33929, 252749, 4558, 177505, 215911, 48844, 160674, 161329, 305268,
    173669, 312741, 143674, 217418, 280456, 134726, 36770, 245264, 141203, 324469, 97791, 196057,
    108566]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22257, 16, 261378, 248686, 127018, 9206, 40828, 35310, 63285, 54912, 27782, 143031, 80286,
    131331, 235652, 48212, 38381, 119890, 50782, 232518, 80535, 54344, 54560, 85531, 231705,
    38348, 109571, 75719, 127115, 225987, 90954, 31254, 184816, 33592, 9536, 30012, 29927, 63743,
    242821, 37864, 22490, 40915, 104164, 50789, 172724, 33845, 55115, 256880, 313282, 134819,
    41008, 170099, 275240, 211775, 89379, 52536, 27963, 129511, 172803, 76207, 100888, 23729,
    170238, 75808, 203227, 173182, 120207, 86031, 256868, 196376, 131678, 109697, 31470, 183013,
    86953, 99945, 56132, 56212, 104452, 104431, 41203, 55881, 50992, 1011, 234875, 1365, 225846,
    112231, 10121, 222025, 28053, 54035, 91902, 63955, 55811, 266921, 89576, 63819, 89711, 219650,
    56087, 38449, 164512, 41432, 282966, 121768, 224960, 28358, 1656, 91656, 28136, 51114, 27740,
    27842, 50284, 82349, 129460, 103942, 30056, 10047, 283023, 80880, 242268, 183249, 14206,
    57666, 192102, 2428, 137430, 32233, 30379, 266076, 32247, 166163, 222282, 93199, 91089,
    110174, 226457, 14733, 266960, 153368, 132112, 222604, 106557, 220300, 42801, 90317, 4186,
    114826, 57637, 100855, 55791, 23845, 51145, 104494, 23861, 248908, 55682, 114173, 1256,
    170305, 91933, 188681, 109728, 1198, 262141, 225866, 12254, 56732, 236221, 2455, 2479, 282995,
    145550, 209261, 285158, 103847, 77350, 85924, 249340, 28988, 31902, 262308, 177217, 290788,
    323055, 183051, 65446, 56504, 56552, 101589, 28266, 241200, 14220, 197466, 145013, 57439,
    324461, 267607, 105467, 166841, 112743, 173855, 42542, 243628, 253060, 138695, 122397, 165698,
    265319, 283109, 177004, 4681, 29199, 12691, 66199, 223740, 220246, 225046, 224222, 211362,
    238227, 48844, 52107, 252467, 81513, 290172, 270136, 156475, 287201, 67345, 106662, 68324,
    159618, 68871, 207339, 25924, 161329, 132174, 132177, 43771, 32125, 216137, 284647, 77092,
    12931, 324482, 212542, 283351, 324498, 280456, 290631, 7138, 254401, 259695, 324518, 290515,
    288032, 290249, 324528, 168208, 36766, 124334, 283552, 322532, 212814, 144049, 60207, 270810,
    302984, 19062, 224134, 96602, 298677, 141203, 172217, 306136, 292372, 174861, 176073, 33123,
    169050, 205134, 133096, 179905, 322636, 248417, 19992, 284979, 169141, 284041, 297474, 134796,
    272276, 324550, 102083, 324289, 301878, 242637, 308513, 135984, 312909]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [222148, 22404, 160452, 37555, 170075, 27936, 257021, 119871, 22655, 249193, 75605, 34224,
    34746, 412, 37260, 37299, 209093, 83146, 242680, 54899, 342, 153248, 197437, 10510, 183504,
    223572, 143018, 38288, 170080, 23585, 55613, 55800, 50956, 246976, 103443, 101087, 49911,
    211983, 130426, 25217, 67866, 175797, 263179, 103492, 136200, 80559, 80401, 100912, 119730,
    13006, 243418, 188926, 260863, 173758, 121356, 241271, 37912, 171265, 33929, 54526, 67880,
    67895, 42561, 37729, 3905, 309739, 262715, 215911, 77619, 309406, 115448, 138823, 105818,
    248742, 3159, 50040, 284826, 4316, 276936, 322476, 299447, 81851, 261142, 258346, 269277,
    141738, 135824, 33230, 187883, 47738]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [75466, 144235, 63186, 22404, 33547, 37830, 119963, 22655, 412, 163384, 27936, 9523, 257021,
    75605, 249193, 63158, 170075, 22428, 40884, 242680, 170023, 91841, 155296, 261263, 54899,
    63897, 83590, 197437, 10510, 183504, 48163, 38288, 34740, 443, 55613, 261634, 52115, 101087,
    76598, 236616, 226032, 37925, 67866, 3905, 276404, 53477, 266119, 68178, 105818, 127140,
    170051, 263179, 28707, 185213, 34267, 55800, 51161, 119730, 114159, 86062, 49913, 146925,
    211983, 243418, 234896, 272839, 67623, 25216, 215470, 82613, 121356, 11192, 12388, 323255,
    50464, 37729, 59042, 262715, 238128, 147719, 77619, 68371, 166640, 101824, 50040, 113039,
    81851, 324379, 308180, 292246, 261142, 258346, 179941, 311687, 324569, 141738, 324587, 33230,
    187883, 223380]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [75466, 144235, 63186, 63273, 160452, 33547, 37830, 54853, 27936, 9523, 146694, 170075, 63158,
    249193, 34740, 412, 119961, 63417, 22428, 9500, 23305, 23544, 261263, 54899, 52726, 38288,
    443, 63897, 83590, 183504, 22448, 48163, 91841, 127140, 153248, 185213, 48385, 55672, 64035,
    226032, 30334, 215470, 252306, 262715, 52115, 176690, 40886, 28707, 82318, 76598, 34267,
    119730, 38752, 170504, 51169, 236616, 82370, 86062, 215639, 221967, 243418, 234896, 67623,
    25216, 82613, 65532, 112203, 68603, 67880, 50464, 59046, 276404, 238128, 78536, 77619, 170825,
    66326, 166640, 181877, 113039, 206969, 282601, 324379, 308186, 137066, 324597, 292246, 133060,
    324587, 33230, 187883, 169428, 62597, 194735, 324615, 151615, 194896]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [75466, 63186, 37555, 160452, 37830, 54853, 170075, 9523, 63158, 27523, 209093, 27604, 342,
    63897, 37299, 443, 100709, 23544, 261263, 38288, 242680, 75663, 83590, 11017, 197437, 183504,
    22428, 224839, 144398, 153248, 23585, 50956, 170504, 40886, 127140, 80401, 104772, 101087,
    10031, 51169, 64035, 226032, 76678, 121356, 163620, 175803, 266119, 263179, 82318, 103443,
    1028, 82368, 151960, 133696, 215639, 184186, 234896, 120842, 82613, 103538, 24419, 83839,
    185568, 33929, 112203, 243202, 3802, 68603, 67880, 42561, 59042, 138261, 13665, 238128,
    215911, 237690, 68365, 50040, 206969, 280471, 292242, 133060, 261142, 324633, 141738, 126070,
    169428, 62597, 194735, 324653, 324665, 250281]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 29829, 37299, 37555, 127018, 131335, 129863, 35310, 129392, 209093, 160452, 119941, 80535,
    27523, 246930, 50217, 104164, 34224, 37260, 119871, 143031, 48214, 33845, 127115, 83146,
    100696, 85829, 232518, 75808, 225987, 27604, 231705, 90954, 83278, 342, 146725, 146436,
    242680, 9721, 33573, 120124, 144398, 41008, 223572, 153248, 102414, 99638, 27963, 155290,
    103513, 170238, 10510, 118895, 1365, 100864, 213682, 89379, 52536, 99945, 234875, 80401,
    225846, 203227, 109697, 50956, 64519, 56087, 197437, 75719, 104772, 56132, 101435, 41317,
    103942, 63819, 103492, 1028, 104417, 55840, 82368, 41432, 93631, 224960, 103443, 101087,
    56212, 222025, 28053, 89538, 10031, 50284, 266921, 37620, 219650, 309629, 283023, 82572,
    130426, 173758, 282995, 145550, 103847, 266076, 37912, 56949, 56978, 220097, 65532, 185367,
    232727, 251783, 67866, 136200, 54533, 112231, 23585, 23845, 100912, 183521, 91933, 120546,
    130317, 257578, 2428, 236221, 2455, 103839, 121304, 261849, 77350, 85924, 238062, 31902,
    262308, 155081, 323055, 183051, 86093, 56552, 247144, 12388, 33929, 252749, 296880, 104716,
    176502, 41773, 119585, 243202, 145896, 93122, 34561, 4558, 90185, 93199, 12659, 258674,
    128410, 91089, 58876, 249506, 122397, 4656, 220223, 225046, 106557, 223746, 175619, 220331,
    237690, 136765, 156540, 160674, 39685, 25924, 132166, 201415, 165961, 284826, 4316, 134621,
    41392, 146580, 65784, 120842, 30379, 130482, 221594, 48667, 11226, 121444, 57887, 121095,
    64973, 38815, 128148, 197455, 197466, 122206, 230917, 31984, 192345, 130540, 110106, 226913,
    114572, 67880, 177505, 156211, 67895, 243628, 42561, 128484, 84281, 253062, 58530, 253245,
    12691, 215911, 105640, 309406, 114826, 41962, 156475, 171653, 78719, 138823, 290926, 211436,
    221642, 177459, 106816, 67450, 50040, 132177, 283050, 118150, 25979, 220399, 25065, 283155,
    324685, 3202, 59472, 290505, 285801, 6139, 284668, 44898, 146178, 240897, 322318, 316892,
    315551, 140307, 233650, 283351, 45549, 143674, 210674, 53669, 153379, 280471, 45694, 259695,
    315621, 299946, 290449, 225485, 124252, 124283, 217687, 319519, 157974, 232298, 193906,
    182472, 277083, 322532, 310583, 81851, 144049, 269096, 324688, 290336, 324714, 125024, 324722,
    282065, 35179, 264364, 19195, 312796, 141207, 324741, 155125, 52338, 322552, 239503, 152639,
    261142, 292372, 174861, 187568, 290391, 258346, 33142, 324764, 322632, 141738, 284979, 284041,
    317336, 153876, 324781, 322658, 260354, 318026, 312561, 264803, 239880, 294653, 251478, 97791,
    240743, 274379, 324785, 169428, 21115, 102083, 324289, 108566, 242637, 113996, 324653, 281620,
    246806, 126819, 188518, 203129, 324809, 297543, 297270, 324830, 219348, 118851, 297287,
    323234]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [261378, 90912, 29840, 257021, 9080, 9137, 22404, 22449, 63124, 75605, 127002, 22533, 9513,
    214797, 143018, 224839, 169953, 222148, 109571, 214854, 33628, 258502, 646, 162343, 215035,
    200184, 185140, 38344, 196713, 76108, 127140, 242821, 34746, 241055, 155307, 10616, 50789,
    9536, 144441, 28127, 55613, 23738, 86031, 35593, 63641, 89398, 55625, 162695, 164576, 64680,
    211983, 252800, 83418, 170080, 275240, 23374, 117879, 170387, 151962, 188897, 163107, 256271,
    196794, 312679, 222604, 207337, 55141, 1349, 10120, 55791, 249246, 120407, 82349, 56075, 1530,
    65290, 232974, 260863, 144161, 66549, 2498, 81278, 3426, 2083, 28535, 100025, 258622, 206103,
    176425, 14210, 112053, 3587, 223675, 190301, 256326, 238124, 145995, 307501, 106298, 14747,
    265319, 132084, 283109, 249388, 105818, 68438, 256618, 71573, 206969, 71802, 322476, 168208,
    245053, 36766, 292027, 46712, 316948, 85005, 318073, 135934, 85113, 110937, 312909]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [261378, 257021, 127002, 22404, 33555, 75605, 249193, 9206, 214797, 38381, 80286, 33826, 9513,
    54912, 22655, 222148, 143018, 34746, 54344, 38348, 31254, 214854, 224839, 412, 109571, 196713,
    172803, 242821, 258502, 55613, 55811, 9536, 9861, 215035, 241055, 313282, 134819, 50992,
    91902, 63955, 31470, 196720, 234897, 50789, 275240, 28127, 249246, 41203, 162695, 164576,
    86031, 256868, 196376, 172724, 80559, 27740, 27842, 222225, 55881, 215201, 104264, 64680,
    65290, 211983, 14206, 256271, 196794, 121356, 28988, 223675, 312679, 14649, 14733, 283109,
    222604, 55141, 170080, 131678, 55791, 76034, 170305, 85892, 10047, 56075, 246976, 164512,
    136646, 57666, 163107, 290826, 260863, 209261, 3426, 262149, 42240, 171265, 258622, 143304,
    132014, 267489, 248990, 58838, 307501, 106298, 14747, 265319, 132084, 252467, 105818, 248742,
    207337, 266213, 290233, 312980, 71573, 312727, 290631, 254401, 72254, 322476, 168208, 36766,
    36770, 158104, 283552, 248104, 292027, 269083, 60805, 72849, 131495, 302984, 96602, 313126,
    88097, 196057, 324308, 312909]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [261378, 29840, 75466, 9080, 33555, 9206, 248686, 22490, 235652, 80286, 54853, 224839, 109571,
    31254, 54344, 127140, 172803, 235922, 38348, 33592, 63743, 22428, 242821, 285109, 211775,
    155307, 86974, 146844, 127593, 23544, 40915, 29927, 313282, 241055, 86031, 196720, 196376,
    235487, 50789, 38288, 9536, 144441, 35593, 166163, 75663, 55115, 91902, 163073, 41203, 76678,
    170614, 30982, 40886, 172724, 55141, 275240, 80490, 170504, 55881, 215201, 151960, 104264,
    236580, 28988, 65446, 82636, 14649, 203427, 14733, 222604, 48844, 4186, 207337, 1349, 80397,
    131674, 25075, 130288, 55791, 170305, 85892, 109728, 252579, 10047, 215639, 247323, 81278,
    39258, 11301, 28266, 24064, 111604, 83864, 39434, 145013, 3802, 203349, 112743, 173855,
    106298, 42621, 3969, 265319, 224222, 13665, 83954, 66991, 105611, 220300, 290172, 85970,
    57546, 284647, 219908, 284257, 206969, 217294, 290631, 26450, 168208, 298480, 36766, 283552,
    212814, 270810, 60795, 324836, 257325, 302984, 308196, 306817, 46712, 133060, 33123, 26963,
    315919, 260214, 20533, 324854, 142095, 324308, 126318, 135934, 151517, 229737, 277764, 322721]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [90912, 29840, 75466, 9137, 9080, 80286, 75605, 9206, 224839, 22533, 31024, 214854, 172803,
    37881, 222148, 258503, 86807, 22428, 127140, 38344, 235922, 200184, 185140, 169953, 30329,
    75663, 76108, 89398, 155307, 86031, 40915, 38288, 144441, 9861, 28127, 151960, 35593, 10815,
    165483, 170080, 170288, 55807, 127593, 76678, 38427, 170614, 30982, 131699, 55141, 83418,
    63641, 80397, 1546, 38709, 76793, 91902, 249246, 170504, 252579, 170387, 1530, 232569, 28194,
    39258, 82636, 112053, 222604, 207337, 1656, 131674, 10120, 24293, 120407, 112081, 103467,
    65290, 288939, 144161, 81278, 103538, 206103, 31771, 65580, 176425, 130042, 12469, 24064,
    111604, 145995, 203349, 173855, 36091, 42621, 14747, 165698, 3969, 105611, 220300, 68225,
    85970, 238263, 90408, 219908, 123320, 244809, 256618, 206969, 26450, 217506, 290284, 283552,
    324868, 212814, 302984, 61375, 46712, 316948, 133060, 229089, 158707, 26963, 315919, 260214,
    187847, 318073, 126318, 85113, 151517, 175170, 277764, 322721, 103369]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [38256, 30, 37555, 127018, 37299, 75466, 248686, 40828, 22448, 22428, 54853, 164278, 131331,
    160452, 127159, 35310, 127140, 127115, 119809, 257567, 75808, 9206, 75843, 27523, 80286,
    224839, 235922, 214906, 99638, 38348, 38288, 27670, 34221, 205, 119941, 30982, 111939, 109558,
    225987, 22666, 37881, 91577, 63666, 10097, 144847, 49550, 86296, 224017, 164428, 23119,
    151921, 188622, 275240, 63897, 153248, 129392, 285109, 9721, 34443, 100896, 23544, 89379,
    89150, 240224, 240245, 64401, 173182, 164638, 120173, 219553, 151960, 196720, 35593, 100864,
    82370, 213682, 146844, 81036, 117869, 170504, 10829, 112035, 196376, 191591, 50992, 224960,
    34860, 1496, 41203, 63819, 146776, 76678, 80397, 91902, 1429, 56162, 63942, 86844, 164746,
    51282, 222025, 10031, 40449, 50284, 99616, 104417, 1256, 103443, 25075, 76598, 111959, 41406,
    131674, 28053, 256898, 78111, 282976, 133996, 130467, 137723, 170707, 24021, 56998, 41712,
    56572, 65517, 65532, 41773, 1365, 1656, 225846, 2330, 12108, 80880, 100300, 65768, 285101,
    282966, 144483, 77335, 145550, 42113, 152727, 81278, 30379, 231453, 12364, 164969, 262308,
    144959, 32247, 152909, 226730, 30428, 121444, 11301, 202500, 11394, 24064, 243202, 32257,
    1546, 64283, 75837, 283023, 215639, 2337, 221967, 134170, 192093, 144314, 303271, 162543,
    120842, 103847, 31902, 24419, 147157, 54103, 83839, 128148, 38817, 201463, 65580, 11981,
    111604, 65597, 189114, 83864, 43336, 37705, 119132, 138534, 93150, 226913, 176938, 186265,
    2881, 163620, 2903, 68603, 59005, 252942, 36091, 24653, 39608, 105584, 223746, 198050, 266739,
    42842, 68225, 41948, 122750, 115448, 211436, 263013, 57546, 132174, 81625, 283155, 324685,
    181634, 313361, 30222, 236194, 80910, 135073, 252306, 238062, 39258, 83680, 183051, 296880,
    241200, 89010, 39434, 250329, 248923, 98932, 251692, 36337, 238105, 210091, 110085, 185721,
    267579, 36023, 13446, 87499, 118260, 3709, 67768, 185755, 110155, 68554, 306004, 215834,
    195367, 306212, 49640, 210864, 148088, 2920, 122397, 201707, 136272, 211904, 225046, 138261,
    159600, 78540, 171500, 138975, 238153, 220300, 165778, 283126, 38094, 170825, 171607, 226696,
    41962, 287201, 112916, 15494, 105732, 123293, 29353, 40545, 58607, 66403, 174028, 290427,
    24953, 173633, 132177, 247658, 283050, 313037, 219908, 12974, 185367, 222434, 250843, 2804,
    39028, 43416, 67721, 122308, 235540, 251796, 3771, 57439, 3802, 128398, 91089, 53155, 177582,
    106334, 3969, 118107, 111280, 173535, 226633, 127887, 4681, 191983, 148175, 106455, 175627,
    207307, 81513, 283142, 66326, 123216, 222064, 159618, 68365, 190181, 121882, 84046, 324882,
    208304, 285801, 123471, 6137, 285844, 71233, 44893, 228112, 283257, 289450, 289465, 240897,
    209645, 59775, 324901, 324916, 279393, 254340, 261060, 206969, 208521, 95508, 324934, 6999,
    225376, 300558, 283385, 301037, 324948, 324960, 287925, 324980, 210674, 280456, 228394,
    290631, 254394, 254417, 223039, 240927, 7284, 7312, 283423, 26506, 168067, 174496, 217588,
    295664, 204724, 242736, 45861, 174580, 145772, 295715, 7448, 158104, 95847, 95883, 283552,
    168421, 168453, 298568, 324868, 212814, 283568, 144049, 270810, 233856, 311672, 324995,
    168525, 248296, 202204, 269096, 179477, 325015, 282822, 160301, 289901, 202956, 269137, 61040,
    325037, 194117, 61177, 19014, 242518, 325045, 163344, 283830, 8406, 289999, 322552, 46712,
    265966, 282244, 8553, 312504, 283919, 283923, 214777, 152639, 133060, 179837, 258326, 125502,
    298871]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [278318, 19585, 229089, 174861, 275556, 176073, 314245, 325070, 283952, 298903, 283978, 150855,
    8758, 187606, 275582, 325080, 325101, 179905, 312836, 325109, 325131, 19934, 325141, 190998,
    248414, 241479, 284021, 169141, 284041, 133184, 182696, 125986, 126012, 325165, 8943, 255192,
    260214, 180148, 325179, 40641, 231110, 117291, 194578, 194621, 108237, 97791, 325199, 208820,
    296228, 266888, 324785, 272276, 286580, 240768, 260473, 313785, 142272, 62597, 325209, 316024,
    194735, 126318, 325229, 202067, 180681, 288763, 312952, 151383, 135934, 108652, 260558,
    325235, 325258, 213514, 229737, 325270, 135984, 317049, 214588, 27218, 313606, 199860, 255674,
    266680, 142566, 194896, 47764, 74796, 199904, 213608, 47811, 182897, 322790, 325292, 80073,
    299312, 325307, 49352, 191245, 111035, 229831, 47900, 169737, 297161, 272237, 47920, 117615,
    49368, 319944, 75106, 325320, 229885, 235463, 99493, 234783, 62818, 277959, 325333, 126819,
    325348, 117653, 324809, 314460, 325372, 297543, 219348, 175347, 98311, 48140, 118851, 175548,
    175373, 297285]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [80221, 75402, 9080, 9137, 52751, 29840, 54822, 80228, 127049, 27488, 29891, 200156, 172803,
    129863, 80535, 246930, 55032, 104164, 49599, 258503, 33845, 235487, 75663, 27604, 229978, 342,
    22596, 27963, 31580, 85829, 75754, 144441, 75719, 52536, 9832, 144398, 611, 41008, 1028, 940,
    55141, 146436, 155307, 241154, 195267, 232518, 100696, 40915, 90958, 196780, 111980, 146383,
    63588, 144014, 127593, 203227, 231389, 1349, 76793, 131776, 226106, 232569, 57637, 38709,
    89398, 24293, 100956, 103942, 252579, 64519, 163422, 56132, 170288, 35615, 247047, 104572,
    219650, 41432, 320094, 102670, 104772, 120632, 38927, 56212, 89538, 230677, 183521, 109697,
    41380, 112081, 251524, 256920, 85924, 90062, 185906, 173765, 197836, 284575, 265373, 177217,
    50379, 155917, 24035, 170751, 82636, 222570, 258674, 198276, 67450, 54533, 236688, 129564,
    56087, 247323, 236221, 282995, 65784, 220067, 80698, 323055, 129612, 143155, 176417, 263347,
    307439, 122932, 112665, 191389, 34561, 240292, 313046, 236335, 67880, 67893, 252958, 42621,
    4656, 220223, 290690, 170810, 12815, 177136, 290162, 156475, 284559, 57529, 39658, 90409,
    14074, 39112, 285042, 165961, 15145, 14166, 23845, 10206, 50956, 266921, 163073, 88940,
    287297, 284389, 78156, 4380, 137775, 104716, 176502, 119585, 227019, 250507, 84214, 31984,
    36324, 110106, 4558, 34591, 220178, 203427, 284597, 128443, 216032, 223705, 128484, 267640,
    210862, 112785, 165698, 2967, 39539, 68731, 266844, 67051, 232188, 143257, 215578, 67170,
    105640, 92428, 29304, 166964, 85970, 67345, 138823, 137917, 68350, 32572, 253379, 15069,
    203462, 156015, 243853, 32125, 32594, 211847, 136659, 77862, 25065, 3202, 82486, 244809,
    212474, 284668, 90776, 305368, 322938, 322318, 325380, 323634, 235278, 233650, 233692, 307251,
    211251, 298258, 298295, 304325, 157753, 280471, 7129, 325392, 193738, 259695, 214539, 315621,
    285910, 140662, 124283, 232298, 193906, 18208, 291963, 322532, 60216, 268766, 325419, 325433,
    153848, 257317, 296869, 323863, 61341, 321083, 73067, 316948, 322566, 19502, 172316, 293240,
    261142, 282302, 187568, 255006, 79821, 258346, 61595, 321169, 315919, 153876, 126070, 74155,
    325441, 260407, 239880, 288582, 274379, 237568, 281276, 126333, 85113, 267302, 250707, 169546,
    286612, 113996, 53875, 324653, 206782, 325458, 277764, 180977, 318669, 240789, 323389, 325480,
    113680, 203129, 325492, 129846, 151881, 169922]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [50207, 80207, 29829, 22477, 169953, 222114, 209093, 63119, 9372, 9447, 119871, 113750, 98437,
    155140, 104120, 143031, 22734, 146750, 40909, 22533, 200184, 33573, 83278, 30329, 219441,
    231705, 131357, 1620, 50918, 50217, 82101, 100760, 279733, 86807, 76814, 27999, 104272,
    121304, 222148, 169991, 88727, 127191, 100832, 137308, 91836, 10815, 28198, 10120, 10242,
    55807, 120407, 38752, 103513, 38594, 1530, 232771, 2486, 270282, 300158, 91427, 88873, 10158,
    104953, 98524, 23585, 22834, 249246, 55840, 236600, 211775, 146580, 170614, 288939, 170448,
    2618, 266076, 37912, 86093, 33929, 236181, 77449, 24549, 112053, 230917, 198243, 235801,
    43816, 148274, 78342, 247577, 258793, 224104, 175756, 253062, 58530, 14747, 284447, 83955,
    215911, 111353, 170843, 171653, 41983, 185800, 39685, 325505, 50040, 105849, 267089, 71575,
    123773, 271671, 29546, 315571, 172025, 149975, 316921, 284281, 289740, 81851, 284479, 325534,
    324688, 290336, 282065, 325541, 256773, 213151, 323960, 158707, 317230, 172419, 255342,
    229457, 323011, 194704, 97895, 175170, 180711, 322721, 270924, 323234]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [80207, 37830, 146643, 209093, 222124, 9372, 38284, 155140, 85304, 9447, 33592, 219441, 98396,
    443, 235652, 50789, 242835, 50918, 143031, 146750, 55881, 83590, 265253, 33573, 231705, 86974,
    279733, 29935, 131357, 185179, 162695, 252611, 48212, 63186, 40886, 127191, 100832, 91933,
    241055, 121304, 55055, 88727, 85365, 234875, 91656, 76814, 76034, 85892, 226143, 82252,
    104264, 175413, 185568, 122211, 237690, 127080, 91427, 55115, 146694, 88873, 10158, 130288,
    98524, 10242, 23585, 38752, 266028, 55840, 38159, 23194, 270282, 65849, 28988, 166163, 325554,
    92841, 14649, 102253, 175803, 14733, 222604, 172724, 82318, 104953, 10121, 55791, 22834,
    170305, 55672, 63824, 76834, 10071, 98548, 192102, 190102, 2533, 77350, 103538, 37912, 272339,
    130482, 33929, 112203, 266393, 215385, 114386, 223635, 295152, 93122, 148274, 247577, 258797,
    110174, 267607, 224104, 112743, 243628, 253062, 265319, 13665, 83954, 238128, 215911, 253331,
    48844, 325579, 41983, 68394, 25924, 284633, 50040, 181877, 284647, 136785, 28699, 272965,
    267089, 284257, 149975, 135599, 284281, 298480, 305550, 282065, 79672, 282515, 125187, 323924,
    256773, 284979, 26963, 49276, 180132, 229457, 142095, 294653, 206695, 21557, 322721, 325586,
    48111, 270924]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [221772, 22257, 82038, 80207, 37830, 222124, 144235, 52726, 104120, 214790, 113750, 203533,
    235652, 9447, 9379, 143027, 200184, 50789, 33592, 22734, 85304, 30329, 40886, 86807, 83590,
    222148, 55115, 164404, 127080, 146643, 52547, 219618, 226114, 23729, 82252, 10815, 83418,
    10121, 160930, 38752, 51169, 145520, 164493, 127732, 190102, 65849, 102884, 92841, 175803,
    284447, 55055, 104953, 48385, 23254, 55881, 38594, 76247, 236080, 288939, 185568, 33929,
    241247, 112203, 325554, 267607, 112743, 110201, 202690, 319955, 266960, 238128, 249418,
    136303, 156341, 161809, 325579, 114878, 6621, 316921, 284281, 298480, 284796, 289930, 46516,
    125187, 282209, 174784, 325604, 256773, 179865, 252184, 296831, 219154]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [221772, 82038, 90914, 37830, 222114, 22477, 169953, 127002, 104120, 63119, 113750, 146643,
    98437, 22533, 164385, 143031, 22734, 85308, 33573, 200184, 83590, 40909, 214995, 30329,
    181397, 235652, 86807, 222148, 50217, 242797, 76309, 164404, 137308, 104272, 10815, 10120,
    219618, 27999, 226114, 35645, 91836, 169991, 104953, 55807, 10223, 1530, 10772, 127732,
    166137, 206103, 25388, 235801, 30128, 249246, 38752, 38594, 76247, 184642, 236080, 92708,
    232771, 288939, 166721, 2618, 195300, 57816, 86093, 185568, 241247, 236181, 77449, 24549,
    112053, 43816, 183327, 240416, 110201, 175803, 319955, 284447, 171479, 238128, 136303, 42761,
    161809, 111353, 170841, 216098, 171667, 90752, 228130, 6621, 123773, 29546, 71968, 316921,
    284281, 242453, 325628, 218092, 232473, 252184, 194704, 97895, 229701, 322721, 260643]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [22257, 80221, 75402, 37830, 27488, 144235, 80228, 85304, 63158, 50724, 127049, 103763, 80535,
    38381, 104164, 52726, 9372, 29891, 54344, 9447, 119890, 119961, 33592, 172803, 146643, 443,
    50789, 38276, 235652, 143027, 229978, 9523, 27963, 53938, 22596, 50224, 172724, 29935, 27727,
    90958, 41008, 146750, 37864, 40915, 256880, 88399, 127080, 146694, 252611, 63186, 40886,
    100888, 83590, 175413, 203543, 23729, 111980, 75719, 52536, 154147, 258534, 50918, 55115,
    183013, 129958, 55055, 57637, 104524, 203227, 55881, 56132, 38927, 48385, 55791, 38752, 91925,
    320094, 82318, 56212, 10121, 1042, 129564, 230677, 266921, 51169, 85892, 219637, 38594, 89711,
    265253, 215981, 41432, 251524, 270282, 25216, 65849, 85924, 56877, 267534, 121011, 296723,
    175866, 184585, 76771, 234875, 54533, 91656, 130288, 63763, 266028, 55672, 247047, 55861,
    63824, 64035, 145520, 170522, 284163, 242268, 183249, 225866, 2428, 56732, 236221, 234896,
    209261, 32233, 198159, 28988, 103538, 197836, 262170, 40442, 50373, 65456, 48689, 197774,
    185568, 12019, 110174, 267607, 67880, 258846, 24631, 14733, 220246, 224222, 25774, 106557,
    211933, 176690, 136324, 237329, 181877, 285042, 113039, 91159, 14166, 55593, 104953, 55976,
    236688, 76034, 82349, 55682, 23478, 109728, 80814, 226032, 56087, 166000, 247072, 98548,
    31546, 53089, 258104, 192102, 2455, 282995, 38628, 102884, 82613, 77350, 177217, 166163,
    272339, 155917, 220097, 121503, 101589, 127508, 112203, 252859, 266393, 215385, 114386, 14220,
    258654, 138219, 83914, 52012, 128443, 112743, 201385, 173855, 267640, 152204, 12680, 59042,
    153368, 66199, 222492, 13665, 83954, 238128, 249418, 222604, 48844, 144546, 266119, 12749,
    106562, 122596, 122608, 297724, 166964, 290172, 325579, 67345, 43698, 133806, 90337, 68350,
    68394, 67387, 198082, 203462, 161329, 284633, 39112, 284647, 136785, 77092, 136659, 115613,
    210252, 28699, 272965, 280308, 325640, 279419, 217202, 283347, 268455, 157753, 135599, 259695,
    325657, 315621, 284940, 284281, 212710, 242453, 298480, 60207, 60216, 304405, 302984, 154938,
    61275, 137066, 150629, 46516, 284352, 125187, 314235, 324597, 292246, 174784, 320353, 256773,
    169050, 205138, 325666, 187666, 284979, 183127, 8844, 49276, 250165, 214227, 47490, 242637,
    267302, 325689, 324189, 117678, 325703, 48111, 109478]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [261378, 80207, 52751, 214790, 170075, 9080, 155140, 22490, 48212, 63273, 9379, 75663, 209093,
    9435, 219441, 9464, 242835, 109571, 27604, 940, 342, 144398, 232139, 100694, 91427, 76207,
    10242, 76814, 41380, 226106, 279733, 85365, 9500, 98524, 55821, 38159, 184186, 102253, 10158,
    1028, 100855, 50956, 242208, 163073, 256920, 196282, 3516, 80698, 82636, 33929, 258797, 67895,
    132436, 220223, 266844, 290690, 92428, 137917, 32572, 32125, 105884, 45300, 280471, 325392,
    149975, 18208, 220969, 323924, 261142, 158721, 153876, 180132, 324653, 324665]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [261378, 52751, 50782, 214790, 170075, 155140, 22490, 48212, 63304, 242796, 63273, 48227, 48163,
    170099, 63743, 219441, 242821, 9464, 242835, 119934, 109571, 103407, 28088, 940, 100694,
    134819, 91427, 185213, 28380, 76814, 41380, 129460, 23305, 261263, 76207, 9500, 37583, 38481,
    55821, 222251, 183504, 120662, 78589, 106797, 120245, 134919, 1011, 10158, 56107, 27740,
    100855, 22834, 89576, 1198, 78053, 196282, 65900, 241271, 67895, 165678, 12691, 122427,
    266844, 262715, 223740, 128518, 232188, 92428, 235715, 166640, 32125, 163657, 6674, 325714,
    225401, 149975, 7344, 60020, 18208, 220969, 325741, 322601, 323924, 158721, 52424, 151615,
    151629]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [261378, 203533, 50782, 155140, 222124, 214790, 9080, 170075, 22490, 242796, 48212, 48227, 9379,
    63273, 127315, 27604, 9435, 119934, 258503, 63304, 232485, 109571, 76207, 103407, 144440,
    49599, 9464, 134819, 200184, 76814, 226114, 23305, 226106, 100694, 52547, 9500, 1395, 51296,
    170302, 55821, 112081, 38542, 222251, 261263, 12155, 241271, 284416, 37583, 56107, 89527,
    120604, 160930, 1028, 134621, 127732, 12328, 203856, 65876, 82636, 202527, 177346, 67893,
    67948, 132436, 220223, 38065, 23793, 316785, 320258, 172748, 190170, 4228, 166640, 39718,
    163657, 78805, 6674, 325714, 225401, 174443, 17866, 217631, 220969, 325741, 325604, 317872,
    151615]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [221772, 29840, 222124, 203533, 214790, 9379, 22734, 200156, 27604, 9080, 258503, 63304, 195267,
    27782, 109571, 144398, 940, 52547, 51296, 49599, 9464, 9500, 1395, 226114, 100694, 63548,
    275255, 200184, 170976, 41380, 112081, 38709, 89527, 160930, 1028, 170288, 76247, 12155,
    236080, 127732, 12328, 241271, 82636, 33929, 67893, 67948, 165678, 220223, 38065, 23793,
    136303, 232188, 172744, 138768, 140299, 235278, 225401, 298295, 280471, 325392, 140662,
    221014, 261142, 325604, 125735, 296831, 237568, 324653, 151629]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [221772, 22257, 80221, 75403, 37830, 9080, 27598, 222124, 80228, 144235, 83075, 52726, 85304,
    63158, 143027, 119890, 242797, 103767, 38371, 214790, 50789, 22734, 9379, 38276, 49599,
    258503, 235652, 119961, 27604, 33592, 229978, 9523, 54344, 109571, 9500, 40915, 172803,
    144440, 214995, 200184, 88399, 27782, 127080, 63548, 146694, 100694, 83590, 195267, 63186,
    100888, 226114, 164493, 137314, 40886, 38542, 75715, 23729, 89361, 52547, 55115, 23165, 57637,
    51296, 215173, 55791, 10772, 55055, 104772, 1395, 10121, 160930, 48385, 1028, 38752, 112081,
    145520, 65849, 38709, 170976, 38927, 154147, 91015, 63763, 55838, 51169, 55867, 91925, 38594,
    64035, 56087, 225860, 56732, 131747, 41635, 234985, 100310, 90062, 267534, 262170, 121011,
    40442, 129986, 202675, 284416, 110172, 267607, 253204, 220223, 171479, 257929, 25774, 170484,
    176690, 54533, 127565, 89527, 120604, 130288, 55949, 55976, 203227, 23665, 170288, 51161,
    219618, 23861, 89566, 88919, 55672, 219637, 134621, 76247, 219650, 242268, 247072, 98548,
    12155, 93614, 127732, 258104, 91947, 31701, 236221, 234896, 2455, 282995, 12328, 1964, 143197,
    38628, 102884, 165371, 65876, 77350, 241271, 2097, 177217, 50373, 185281, 196754, 82636,
    185568, 112203, 104716, 25388, 12019, 114386, 29110, 177346, 52012, 240416, 67893, 67948,
    112741, 165678, 38065, 13665, 23793, 243693, 238128, 198017, 136303, 232188, 211933, 12749,
    66265, 161809, 67170, 253112, 290172, 67345, 77736, 172744, 138768, 140299, 295578, 325714,
    325757, 268455, 145077, 225401, 298295, 284281, 45785, 140662, 298480, 8226, 221014, 284354,
    325741, 292287, 315889, 325604, 322613, 325666, 36877, 296831, 237568, 62569, 281276, 319780,
    242637, 267302, 206782]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [29840, 82038, 9137, 27488, 222148, 200156, 9447, 113750, 930, 22596, 52536, 30329, 80535,
    54355, 41380, 251524, 256920, 11786, 14733, 41432, 200906, 260802, 272339, 296723, 170751,
    185346, 12439, 265401, 152204, 14747, 66199, 249418, 235278, 211251, 316948, 179865, 301325,
    133073, 231657]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [27488, 76207, 119915, 219482, 48227, 22596, 9447, 91461, 63273, 127315, 52536, 275745, 266028,
    11786, 87548, 14733, 80533, 56107, 76034, 82349, 23563, 251524, 209261, 65828, 203856, 272339,
    296727, 138219, 177004, 66199, 318974, 83954, 293856, 241373, 249416, 320258, 217202, 174443,
    312364, 217631, 137066, 49171, 320353]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [29840, 82038, 76207, 222148, 119915, 75674, 219482, 219450, 221454, 91461, 9447, 54835, 63273,
    22596, 275745, 223573, 89915, 256920, 14733, 86327, 111133, 76123, 41282, 203856, 200906,
    272339, 11786, 296723, 303854, 265401, 14747, 177004, 173541, 53185, 318974, 293856, 241373,
    249416, 177065, 24775, 320258, 217607, 312364, 49171, 320353, 288677, 219129]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [29840, 82038, 9137, 27488, 104120, 63119, 119915, 222148, 219450, 219482, 221454, 91461,
    113750, 206206, 930, 52536, 164399, 30329, 54835, 35645, 10815, 256920, 80533, 120090, 127433,
    41380, 41282, 1936, 200906, 176417, 265401, 14747, 14763, 53185, 318974, 24102, 24775, 320258,
    235278, 316948, 125450, 133073, 231657]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [221772, 90914, 82038, 27450, 9137, 63119, 9080, 27598, 29840, 214790, 113750, 27488, 222124,
    242797, 246904, 9379, 172803, 22477, 206206, 146643, 85308, 22579, 49599, 229978, 9263, 22734,
    40909, 143027, 222148, 104120, 232518, 100694, 31580, 258503, 52536, 63253, 75754, 98437,
    27604, 63548, 214995, 164373, 164404, 235487, 235652, 134834, 83590, 279052, 98510, 54355,
    120090, 184642, 30329, 55115, 86807, 930, 10772, 52547, 63588, 1028, 226114, 164493, 41282,
    10815, 160930, 64519, 241055, 170286, 76309, 51296, 38927, 104953, 63905, 35645, 104772, 1395,
    87363, 30128, 24293, 170288, 100956, 219618, 231685, 114173, 55838, 38752, 76247, 64739,
    65849, 65500, 191633, 176417, 285151, 29110, 12043, 284447, 216098, 54533, 154147, 23845,
    55807, 183521, 23254, 54052, 88930, 38594, 104572, 12155, 41432, 12211, 93614, 127732, 191623,
    256920, 38628, 90062, 316196, 173765, 200906, 2097, 147475, 82636, 112282, 4558, 110201,
    252958, 14763, 171479, 166964, 290162, 115433, 111616, 100075, 1349, 82318, 57637, 127972,
    56212, 48385, 41380, 23478, 80814, 91740, 256247, 215983, 236080, 287297, 163106, 232771,
    288939, 65379, 143197, 2566, 65393, 261842, 262303, 48406, 2618, 11806, 185568, 29085, 166244,
    241247, 81415, 51497, 216175, 14592, 78342, 258658, 3741, 34591, 183327, 240416, 220178,
    110172, 223705, 42621, 319955, 165678, 14747, 309528, 101813, 123029, 238128, 118336, 198017,
    136303, 138734, 53208, 232188, 105611, 156341, 161809, 147437, 215578, 257378, 32557, 172927,
    140153, 90776, 140221, 228130, 273553, 71443, 6621, 325773, 123763, 235278, 193485, 233658,
    38248, 34627, 145077, 298295, 17894, 7129, 316921, 284281, 239164, 124283, 241440, 96867,
    316948, 292287, 125450, 317022, 315889, 261142, 179865, 260154, 205119, 79821, 301325, 133073,
    187666, 252184, 325784, 325794, 246321, 325814, 239880, 288582, 237568, 35245, 47451, 151364,
    85113, 85148, 206782, 229701, 126572, 108942, 231657, 240789, 219154, 225973, 281422, 316345,
    248606, 325824]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [75387, 75402, 52751, 230800, 9224, 40915, 169991, 76671, 80535, 246930, 55141, 266023, 33548,
    85829, 236688, 164543, 50217, 146383, 63687, 51169, 38018, 236181, 112301, 92413, 10120,
    35615, 76416, 170304, 56095, 10071, 195255, 243293, 146580, 252695, 195300, 78198, 206103,
    104716, 119593, 77449, 24549, 227019, 84214, 235801, 57361, 105640, 32069, 177136, 67345,
    305368, 289123, 315621, 134721, 218092, 315833, 260407, 111483, 47830]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [22257, 80221, 75403, 52726, 144235, 37830, 33548, 54344, 127080, 40886, 246930, 80228, 80535,
    50789, 55055, 231389, 89361, 38194, 22596, 10121, 236688, 23729, 114133, 102884, 78198,
    258674, 198276, 109571, 55949, 51169, 219637, 251524, 258104, 129986, 104716, 112720, 267607,
    165698, 265319, 177136, 280337, 17768, 315621, 316593, 325849, 19557, 325863]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [22257, 80221, 75403, 52726, 219450, 144235, 134115, 54835, 76671, 33548, 37830, 127080, 55162,
    9224, 40886, 54344, 221454, 80228, 83110, 50789, 89361, 48263, 63566, 266023, 23450, 114129,
    102884, 58890, 165698, 55949, 215173, 76609, 89566, 51169, 219637, 23165, 297630, 101525,
    195300, 165399, 129986, 81280, 206103, 235790, 38018, 104716, 92873, 257929, 24102, 156354,
    32069, 172844, 238316, 204959, 218092, 316593, 269261, 325863, 281276]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [75387, 22257, 75403, 219450, 9224, 145396, 129887, 203204, 76671, 230800, 246930, 89361, 54835,
    221454, 33548, 63211, 237868, 164543, 146383, 63687, 51169, 114133, 238316, 54974, 117780,
    35615, 164686, 120407, 89566, 76416, 241169, 10285, 30353, 101525, 252695, 195300, 127508,
    147776, 119593, 112301, 129661, 24102, 85496, 32069, 172844, 315621, 218092, 315833, 316593,
    269261, 111483, 47830]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [75387, 221772, 27510, 82038, 63119, 27488, 54375, 127049, 127002, 169953, 22428, 54853, 52714,
    214839, 22862, 30982, 151904, 232518, 145396, 113750, 22513, 48226, 103767, 161540, 202235,
    158918, 98437, 214906, 85829, 214812, 109520, 169991, 246930, 258503, 63285, 37260, 50217,
    222148, 31059, 27699, 75719, 27772, 38344, 40909, 83146, 9329, 34280, 222175, 231174, 214941,
    22734, 240167, 224017, 285109, 120124, 184813, 240151, 89265, 146383, 318452, 31192, 242980,
    137202, 63687, 267253, 63701, 86807, 278676, 81038, 219618, 99710, 23715, 104364, 86664,
    153561, 1349, 29973, 64585, 164543, 127462, 88940, 219646, 104572, 240238, 188651, 196720,
    35593, 63905, 104254, 31384, 118007, 10120, 249246, 38594, 64596, 48439, 64007, 104431, 55807,
    117869, 1148, 24293, 231685, 1496, 111139, 64519, 195255, 49911, 63883, 1395, 170288, 35615,
    99616, 76416, 86844, 247047, 88703, 75882, 57637, 101083, 112231, 127972, 38586, 30128, 91674,
    134621, 1365, 120407, 30203, 91742, 56095, 10071, 41392, 2135, 112081, 215621, 231424, 147463,
    236277, 38630, 2618, 133986, 57816, 129590, 173470, 121444, 283024, 195435, 90158, 145004,
    227019, 39434, 84216, 118235, 210630, 4538, 78342, 90185, 67768, 301682, 67051, 238153, 23147,
    164823, 197726, 114352, 24357, 243293, 185497, 256898, 41432, 120919, 82283, 90016, 196274,
    2463, 65784, 83664, 230911, 90062, 185906, 103538, 144959, 304936, 195300, 24419, 153272,
    153764, 166191, 86093, 274877, 147475, 206103, 33931, 236181, 12469, 262687, 127663, 54522,
    112297, 242123, 307534, 111654, 231466, 77483, 250494, 81391, 222357, 135034, 147835, 106009,
    12613, 138080, 181729, 81415, 3595, 138126, 226896, 210758, 36324, 58296, 43416, 110106,
    235801, 32382, 315208, 51998, 34591, 171399, 290658, 123029, 121768, 148175, 156341, 121869,
    240437, 230129, 24864, 251812, 106662, 10422, 197787, 214616, 11410, 190073, 51365, 82518,
    215240, 234970, 247259, 325874, 146885, 147041, 105009, 100584, 30222, 28913, 2391, 252962,
    256920, 170637, 135073, 145550, 57767, 231443, 173767, 134666, 200825, 29025, 41712, 196754,
    49943, 25373, 191633, 303854, 42373, 285151, 105960, 77501, 128209, 181678, 80970, 185638,
    136256, 144514, 147843, 131404, 231484, 203692, 176539, 290856, 164053, 317387, 58151, 286910,
    89010, 248967, 43800, 31969, 43816, 4681, 111353, 122636, 175627, 170841, 24775, 38135,
    176687, 66326, 166543, 111616, 177450, 171667, 50018, 175851, 65093, 102416, 242229, 238036,
    215269, 235968, 53310, 221959, 92690, 257076, 173741, 131100, 288939, 28484, 197836, 247133,
    87210, 129612, 101049, 28289, 184192, 296880, 110007, 106023, 241290, 39402, 138072, 163330,
    241312, 122178, 207438, 103595, 32027, 66991, 128551, 173916, 198064, 285215, 114892, 278743,
    100073, 285251, 285270, 285283, 156775, 115666, 325900, 325915, 113087, 295213, 81635, 325927,
    106962, 285340, 106989, 238472, 319298, 148440, 285356, 139227, 253566, 238507, 318558,
    323422, 161937, 325949, 241766, 285427, 285452, 323426, 156973, 285472, 157011, 285488, 82764,
    198433, 325967, 52193, 244343, 323459, 116427, 116470, 297949, 300814, 161131, 325968, 325995,
    70184, 227448, 222833, 44361, 26110, 233392, 204378, 232438, 298132, 326002, 285718, 182282,
    95121, 326023, 190696, 162933, 285756, 326046, 71083, 204427, 244809, 285801, 6125, 6174,
    123476, 285837, 6205, 261561, 285846, 128761, 228140, 322936, 154781, 291841, 289450, 123666,
    326048, 307251, 283387, 289583, 276936, 167915, 326068, 326095, 298295, 315571, 326107, 7138]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [228413, 231534, 71878, 299916, 287984, 326114, 315621, 71968, 134419, 285862, 316921, 195784,
    225436, 145148, 225441, 134744, 182460, 285959, 124283, 157974, 232298, 283510, 265871, 95748,
    95782, 315695, 200486, 72597, 233880, 286003, 135636, 259879, 153958, 187503, 292162, 135712,
    150442, 124849, 136386, 235355, 326128, 179470, 72828, 286159, 284479, 326155, 154879, 274963,
    218092, 182602, 316948, 163055, 84966, 168847, 8553, 172316, 133066, 46900, 8682, 326160,
    325070, 288306, 125582, 248381, 187568, 286277, 275582, 326183, 134508, 325131, 252184,
    284812, 286325, 313237, 303094, 73466, 286341, 286373, 286394, 286412, 141657, 240946, 230436,
    205283, 143836, 286457, 97500, 286470, 218690, 117119, 191116, 102486, 286499, 130893, 74037,
    326193, 326211, 142047, 20384, 326228, 316299, 79993, 231126, 230515, 265688, 286537, 33369,
    196044, 239880, 326253, 304803, 20899, 20927, 213514, 80015, 213530, 142419, 27218, 316313,
    199860, 234750, 286640, 74815, 142581, 21793, 299312, 111495, 246692, 286736, 49352, 286815,
    316345, 47900, 326267, 322835]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 9116, 29829, 230800, 75402, 52749, 235652, 100696, 242797, 29881, 235487, 29840, 85308,
    22439, 40838, 9137, 48187, 158858, 117780, 308, 33573, 63403, 52552, 131699, 54822, 22583,
    342, 80228, 119940, 160904, 22477, 127140, 252542, 164385, 133618, 27684, 203532, 33628, 9379,
    9263, 312642, 111870, 27963, 315092, 237279, 30329, 173178, 54912, 206996, 31616, 103467,
    10660, 23738, 113787, 257209, 275750, 134092, 285132, 303791, 1389, 155469, 101112, 164744,
    221485, 144014, 120237, 191590, 138502, 43336, 283109, 166905, 266844, 77164, 104434, 234847,
    28053, 10031, 10206, 100946, 134934, 10223, 104550, 202453, 252579, 76671, 80587, 48485,
    209991, 162403, 82596, 322029, 81278, 128095, 50353, 186137, 172887, 127508, 176425, 12015,
    24064, 192170, 138532, 122415, 121730, 42656, 110244, 303802, 66963, 166933, 85496, 171637,
    253363, 323392, 284559, 260708, 25075, 56119, 89398, 109696, 30179, 266921, 257056, 82359,
    11108, 170387, 82368, 1530, 236600, 64826, 64838, 323544, 243246, 11162, 159084, 171029,
    12052, 104640, 210055, 323031, 84113, 56300, 127740, 128056, 41630, 232977, 282995, 286890,
    229994, 302554, 316196, 78156, 43185, 173777, 53135, 191693, 82636, 171288, 235702, 43275,
    119593, 111604, 184933, 32325, 33985, 250505, 148296, 243613, 147703, 87625, 303637, 316367,
    315159, 29284, 290980, 177161, 36106, 105732, 41975, 238315, 227269, 225948, 154609, 155370,
    224234, 322375, 287927, 323108, 287962, 17894, 195747, 326285, 286959, 254477, 220914, 308004,
    18815, 308086, 60740, 325534, 254798, 286975, 318369, 73121, 46725, 46741, 326296, 326308,
    315837, 153236, 322601, 152639, 316985, 249030, 97588, 180421, 142187, 196697, 250908, 74696,
    310444, 126617, 322721, 260643, 319865, 326328, 181089, 195057, 75059, 319946]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [75437, 37199, 90912, 80221, 102193, 9179, 126984, 61, 37275, 214797, 75485, 85365, 9515, 22364,
    37847, 130017, 55410, 75452, 91427, 75760, 219441, 169971, 55625, 224199, 176583, 89723,
    49603, 265349, 105040, 57320, 31784, 260407, 262953]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [90912, 80221, 102193, 27523, 9179, 104120, 75843, 29891, 85365, 37299, 75485, 231394, 75466,
    31016, 37555, 219441, 27604, 63588, 91427, 160452, 82146, 257567, 52536, 23845, 183521, 41317,
    323345, 136272, 206474, 54533, 98524, 90964, 155635, 265349, 105040, 65580, 189114, 186193,
    122932, 176583, 35822, 215911, 322032, 145759, 307301, 286315, 260407]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [38256, 9080, 27523, 126984, 37275, 104120, 37555, 37299, 284, 52536, 127018, 164278, 131331,
    82146, 111937, 38360, 63588, 75475, 75754, 27604, 230677, 120044, 54533, 63942, 183521,
    215491, 225046, 75466, 127433, 1429, 213708, 231721, 170286, 203647, 51762, 105040, 232694,
    57320, 122932, 51497, 93150, 4558, 253351, 105640, 67211, 29304, 166964, 85970, 191776, 25876,
    236717, 135543, 7882, 307303, 229007, 303536, 260407]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [38256, 37199, 9080, 37275, 126984, 61, 75516, 38360, 203204, 143016, 134076, 164278, 131331,
    85365, 113831, 9359, 284, 31016, 27600, 55410, 75754, 206062, 111937, 75485, 52955, 224032,
    170056, 275279, 101421, 23610, 10868, 75466, 63942, 27842, 114349, 38941, 213708, 164638,
    89384, 101504, 252989, 203647, 215491, 57892, 232694, 33966, 57320, 122932, 51497, 129661,
    13603, 198307, 206474, 171600, 25876, 236717, 135543, 326340, 7882, 325109, 326361, 40188]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [16, 38256, 80221, 29829, 75402, 9080, 52749, 37555, 27523, 104120, 22477, 54822, 100696, 75466,
    33573, 37299, 29840, 131699, 127140, 75754, 160452, 9137, 235487, 52536, 27963, 342, 99638,
    308, 120044, 75808, 27604, 38360, 127018, 9721, 63588, 63666, 23544, 31580, 229978, 30329,
    611, 144014, 236688, 127699, 275750, 54533, 25075, 104434, 100956, 10056, 120341, 38709,
    111959, 230677, 164744, 103467, 37620, 240332, 80397, 1389, 1546, 103443, 56132, 222025,
    89398, 183521, 266921, 252579, 170614, 144161, 287110, 81278, 171244, 230717, 147157, 83864,
    43336, 138532, 34561, 251796, 225046, 159600, 253363, 177161, 252380, 35038, 106739, 104772,
    56212, 10031, 23845, 10206, 41380, 103513, 170387, 236600, 215639, 284389, 87034, 232771,
    282995, 209195, 80698, 323047, 82636, 176425, 176502, 12015, 24064, 112053, 122932, 192170,
    147934, 222570, 31984, 4558, 105445, 226633, 53451, 136272, 110244, 192010, 215911, 253351,
    105640, 203706, 92428, 316367, 166964, 85970, 41962, 115448, 284559, 192078, 208333, 90776,
    283259, 95356, 95387, 274642, 287962, 17894, 223039, 140662, 298468, 286843, 266240, 254500,
    326379, 325534, 324688, 254798, 237486, 86220, 174735, 46712, 125450, 322601, 152639, 316987,
    213151, 290391, 255006, 245828, 317230, 255130, 260407, 142187, 322721, 260643]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [90912, 230800, 22439, 82146, 35310, 206062, 29891, 80228, 242797, 203532, 134128, 219441,
    23738, 231394, 252542, 117780, 134092, 76671, 52552, 173178, 323345, 85308, 91427, 164385,
    173758, 230917, 85496, 171653, 33628, 98524, 130283, 155469, 101112, 41317, 10223, 103942,
    10772, 191590, 160629, 128056, 38171, 258203, 270282, 257375, 316196, 186137, 316217, 127508,
    43275, 119156, 148296, 243385, 166933, 287786, 287177, 195747, 145759, 71945, 193906, 97791]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [90912, 40915, 22449, 209093, 82146, 257567, 35310, 29891, 129392, 219441, 111939, 134128,
    55141, 85308, 252542, 119941, 91427, 1620, 89379, 34221, 275240, 34860, 10242, 213682, 161230,
    173178, 86312, 230917, 226913, 156475, 171653, 31804, 76598, 98524, 40449, 1429, 10223, 55840,
    163073, 103942, 76678, 191590, 160629, 173758, 147284, 316196, 316217, 38817, 43275, 112665,
    36023, 201707, 165782, 223746, 78719, 300158, 322318, 224270, 172025, 145759, 285910, 193906,
    326394, 73067, 229457, 296786, 97791]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [9116, 90912, 230800, 248686, 35310, 235652, 22579, 80228, 242797, 54974, 164385, 85308, 111937,
    76671, 9263, 231389, 275240, 91902, 38752, 226114, 213680, 196378, 76598, 34860, 155469,
    40449, 1429, 1256, 170304, 10223, 103942, 76247, 10772, 76678, 127740, 92708, 316196, 166229,
    127508, 307478, 51497, 226921, 36023, 176938, 223746, 93295, 315586, 145759, 285910, 193906,
    315833, 303536, 146392, 97791]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [9116, 230800, 235652, 80228, 22583, 242797, 284, 54974, 252542, 85308, 164385, 203532, 117780,
    111937, 9735, 146444, 134092, 76671, 52552, 30179, 173178, 113787, 275240, 155469, 1248,
    266023, 10223, 186137, 171653, 76598, 101112, 40449, 1429, 23478, 163073, 202453, 55901,
    231721, 76678, 191590, 160629, 127740, 203647, 316196, 215491, 316217, 166229, 127508, 235702,
    51497, 93150, 226913, 36023, 176938, 166933, 85496, 224270, 217388, 195747, 326285, 308004,
    262069, 18815, 60740, 7882, 307303, 229007, 179818, 315833, 303536, 158739, 97791]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30, 38256, 9116, 9080, 230800, 27450, 100694, 235652, 104120, 27523, 242797, 9224, 152977,
    85308, 75466, 37555, 29840, 131331, 37299, 9263, 284, 127140, 63253, 248686, 52536, 9137,
    22583, 129887, 111937, 127018, 54974, 22477, 31580, 75754, 119809, 63588, 164278, 203204,
    221454, 235487, 9735, 188622, 275240, 30329, 173182, 117780, 231721, 76671, 27604, 226114,
    10772, 113831, 111959, 10206, 275750, 76678, 196378, 63942, 155469, 127433, 1429, 170304,
    10223, 76247, 41282, 112039, 100260, 67069, 1335, 31804, 82318, 1389, 54533, 38927, 1028,
    23845, 183521, 54052, 41380, 241169, 1256, 266023, 163073, 236600, 213680, 81278, 316196,
    215491, 127508, 41773, 51276, 119593, 232694, 57320, 176938, 159600, 136303, 29245, 41962,
    80397, 104772, 1546, 1656, 25075, 76598, 56132, 56212, 222025, 104369, 40449, 100956, 55838,
    23478, 12155, 127740, 92708, 101504, 144314, 170656, 297630, 144483, 252695, 287110, 42171,
    235504, 2097, 137507, 137390, 57892, 65517, 176417, 66029, 266392, 111604, 24549, 119156,
    83864, 51497, 39028, 14568, 93150, 226921, 4558, 243613, 118241, 3741, 129661, 225046, 249387,
    147437, 85496, 166964, 32069, 85970, 115448, 287201, 233768, 304325, 17894, 315586, 135543,
    223039, 217588, 242453, 60662, 60740, 269096, 7882, 326411, 229007, 125450, 179818, 315833,
    152639, 316987, 303536, 174827, 301354, 125807, 158739, 325784, 326427, 317049, 108942,
    109158, 117615, 325824]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [75402, 54822, 52749, 160452, 131699, 100618, 9379, 252542, 236688, 203532, 308, 144014, 342,
    1088, 126984, 9721, 226166, 230677, 266921, 252579, 36023, 177161, 113787, 265794, 104434,
    30179, 103513, 202461, 170374, 302527, 206334, 57725, 92734, 316217, 235702, 92413, 136272,
    253363, 236707, 298487, 308004, 324688, 153236, 322601, 316602, 142187]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [90914, 75402, 54822, 40828, 75808, 52749, 160452, 100618, 236688, 91902, 235922, 35310, 131699,
    230677, 114173, 266921, 252579, 98510, 216098, 104434, 50284, 38752, 103513, 191591, 56552,
    302079, 185721, 36023, 92413, 136272, 171479, 198017, 38094, 92428, 177136, 114817, 253363,
    325628, 179107, 292287, 146392]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [40776, 90914, 27598, 52547, 164265, 219450, 9379, 246904, 126984, 164373, 91902, 89361, 160452,
    9269, 146643, 230677, 98510, 93614, 24102, 238128, 138975, 138734, 216098, 206206, 226166,
    50284, 114173, 38752, 10285, 191591, 143137, 92734, 303271, 101525, 48406, 136272, 171479,
    198017, 248784, 145077, 324960, 236707, 239164, 179107, 292287, 205119, 146392, 75106, 321419]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [164265, 27598, 54822, 9269, 52749, 131699, 9379, 100618, 126984, 76000, 1088, 89384, 206206,
    308, 53974, 155248, 246993, 162743, 24102, 114817, 177161, 216098, 129392, 113791, 265794,
    104434, 226166, 101112, 10855, 30179, 202461, 170374, 302527, 206334, 56761, 57725, 57735,
    143137, 120766, 92734, 101525, 51762, 48406, 120711, 286853, 302079, 11962, 235702, 33976,
    92413, 225158, 198017, 253362, 165087, 236707, 315604, 316480, 298487, 179107, 292287, 326445]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [38256, 37199, 9116, 9080, 230800, 52749, 126984, 75466, 37275, 22477, 91410, 29881, 100618,
    100694, 242797, 9137, 152977, 85308, 109539, 246916, 9224, 104120, 221454, 22583, 242899,
    131331, 9269, 54822, 203532, 284, 131699, 52536, 127018, 164278, 9379, 63417, 111937, 226089,
    183141, 262249, 9263, 308, 76002, 153121, 184816, 164385, 234818, 63588, 203204, 119940,
    235652, 117780, 275240, 252542, 75754, 27600, 27670, 302527, 30329, 173182, 53974, 206996,
    226112, 113831, 214379, 31321, 113791, 1429, 41380, 241169, 183190, 275750, 206089, 231721,
    76678, 1389, 234847, 155469, 101112, 109696, 1248, 10223, 76247, 252578, 10772, 89384, 85556,
    191590, 2097, 119593, 31804, 1546, 56212, 100956, 54052, 30179, 266023, 1088, 82359, 202461,
    56051, 164744, 170382, 38613, 100260, 206334, 303243, 162403, 57725, 92734, 262170, 57892,
    127508, 12015, 232694, 37390, 114431, 92976, 134014, 78284, 163468, 111204, 57320, 32325,
    122932, 94177, 176938, 253363, 51282, 265794, 104434, 63942, 28136, 130288, 183521, 10855,
    170304, 170387, 236600, 34511, 160629, 83774, 56300, 127740, 56761, 101504, 185250, 185275,
    166708, 57735, 232771, 144902, 86394, 92761, 144483, 203647, 287110, 42171, 286890, 165372,
    302554, 120963, 215491, 200906, 137507, 120711, 326459, 11260, 172887, 112280, 176425, 11962,
    235702, 112517, 190141, 66618, 81375, 226777, 58767, 200357, 58055, 13222, 92968, 153615,
    203773, 250926, 112626, 33976, 51497, 243613, 243385, 129661, 13603, 165759, 170788, 253351,
    166933, 211942, 171568, 185382, 85496, 67211, 32069, 30273, 242052, 175454, 191776, 177161,
    25876, 271486, 17836, 236707, 315604, 135543, 326285, 316253, 254477, 298487, 308004, 323767,
    18633, 233942, 212862, 60662, 231850, 60740, 7882, 295903, 89183, 125807, 326476, 300062,
    316275, 182781, 108050, 231936, 142187, 250908, 260643, 200047, 142815]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30, 61, 164265, 75402, 312642, 75475, 235487, 52552, 119891, 31016, 275279, 40838, 85365,
    120237, 29840, 33573, 172817, 342, 10206, 120740, 31725, 81278, 173420, 50353, 51786, 11993,
    33966, 52055, 38085, 238315, 40188]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [30, 27450, 75402, 54835, 235487, 52552, 37555, 275279, 80228, 40838, 33573, 29840, 127140,
    127433, 172817, 54533, 114349, 104369, 10206, 23930, 134092, 297630, 81278, 50353, 317117,
    33966, 226913, 159600, 48870, 85970, 17894, 126617]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [30, 27450, 164265, 54835, 37555, 235487, 91473, 248686, 29840, 127433, 75989, 54533, 104369,
    10206, 120740, 143137, 297630, 81278, 235504, 162743, 51786, 111604, 33966, 210187, 209284,
    226921, 118241, 92413, 159600, 24102, 48870, 17894, 315732, 326445, 316320]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [61, 27450, 54835, 164265, 91473, 119891, 224032, 40838, 209078, 10986, 127433, 184595, 172817,
    51786, 122000, 25606, 33548, 75989, 104369, 28431, 28747, 23930, 247037, 83755, 38470, 120740,
    143137, 31725, 102883, 173420, 50353, 162743, 165008, 57926, 32302, 115106, 33966, 210187,
    57338, 226921, 92413, 24102, 52055, 48870, 38085, 172844, 173603, 128718, 304351, 60446,
    274027, 326445, 279258, 40188, 316320]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,0,3) (7,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,0,3) (5,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,0,3) (3,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (1,0,3) (-5,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (1,0,3) (-7,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (1,0,3) (-3,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (1,0,3) (-1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo6.R02.PosY
