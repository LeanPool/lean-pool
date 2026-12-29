/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R10Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R10.PosY
/-- Packed bitset 0 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask0 : Nat := sunMask% [
  "f91df1ffffff3f1ff97939ffffffff7ff9ff391df5fdddfdbbf9f3b91ff33919f1bf99f9bb9df13f19f939",
  "19f1b9d9f939f9f1fd5df53919f1fd3ff1b91df1b999f9391dff39fdf3ff7ff7ffffffff7bfbg15/bf3bb3",
  "bf7bb3bf3ffffffbb3ff3fb3bf3fffffffb3ff3bb7bffff7ff7bbbbfbbffbf3ff7ff7bb3bf3fb3bf3bb3ff",
  "3ffffffbb3ffffbfbf31f1dffffffff1f5bffff3dffffffff5ff9ff5f5dff1f19ffffffff9f19ff5ffdff9",
  "f99ff1f1dff1f1bff1f19ff9f99ff1f19ffff7dff3f19ffffffff1f1fff1f1dff1fd9ff1ff9g146/555dff",
  "ffffff5f5dfd5979ffffffffddfffb9999fd333bf357dff7f119f3555df59f99f939fff1111bf91119f3bb",
  "bbfb5119f1fd5df5f119f1ffffff1f3df11f1bf11119f51ff9fb911df1ffffff9f1df9d9bdffffffffdfff",
  "f3dd5df5999df993fdffd99dfb911df59f9dfb99fdf1911df9913df9ddddfd911df1fd5df7b11df1915df3",
  "991fffdd5df9ffffff99fdfb999ff9ffffff9f9bfdf9bbffffffffddfbfbb99ffd999bff9fdbfbf99ffbb9",
  "dbf99ffbf9dddffd999bf9999ff9999bffbbbbfbfddffdbf9bfd999bf9dddffdf9dbf999bffdd9fbff911d",
  "ffffffff9f19fbdf79g11/bf79999fd9119f19359f3b33bff9119f59f9bf9bb3ff3f1b9f99519f1b9f9f9d",
  "319f1fd5df5b119f3ffffff999df99119f1d119f5b1f9f3555dffffffff9f19ff59f9ffffffff55f9ff111",
  "9ff5119ff1f59fff139ff9999ff9ffbff1d1dff1119ff1119ff9999ff1159ffff7fff3119ff91f9fffffff",
  "f575dff111dff1ff9fff55ff5ffffffff9ffbd9bg15/191ff5911ff1135fff991ff3111ff19f9ff9ffffff",
  "f11ff9111ff1ffffff111ff1fd7ff53f1ff1f11ff1ffffff111ff13b3ff799fffb111dffffffff1f19ff79",
  "39ffffffff55fdf755fdf53119f51359f79119f711f9f59f99fd191df59999fd9f9dfdbbbbff119ff5fd7d",
  "ffbbbbffb119fff91df51919f71119ff11f9f7f11df1ffffffff99f9fd7dg15/159f5f11ff1fb59f3f119f",
  "ff33ff3ff99f9f99df9f119f9f919f1f9fff9f919f1ff5df5f119f9f319f3fd1ff1f159f1fffffff1f9f3g",
  "156/3f3ffb7b3g14/b3b3ff7777ff7337fffb33ff3333ff3bffffb3bbff3373ffb33fff3fbbffb333ff3g1",
  "2/b73ff33b3ffb333ff3bbbfff33fff35ffdf5ffffff1f19fd5d7dffffffff55f9f7555ff53f3ff7g12/55",
  "19ff9f99fdfd5df5373bff9d99fd9f99ff15f9f5g12/951ff51d1df51559f51599f577fbf7555df5ffffff",
  "1f1ff9593dffffffff55f9f31119f5333bf31359f3915bff9999f9ff9df9191df1f119f91119f1bbbbfb91",
  "99f5ff5dffffffff913df1191df19119f1ffffff11f9f3g144/11fdf9ffffff3f99f9d9b9fffffffff5f9f",
  "3fffffff39df933d9f39d99f31399f19f99f919fdf3f199f91f99f1ddfdfd7bfbfbfdfdf5bd9bf99999f13",
  "d9df311d9f11199f591f9f3199df1ffffff1f99fbf9b9ffffffff55f9f33f3bf7g12/999fff1119f1fffff",
  "f195df1115bf9151bf19d99fd3f3bf3fd5dff331df1ffffff199df11319f31119f511f9f3111df1ffffff1",
  "f1ff9dbb9g14/1139f59139f5ffffff91b9f31919f1bfbbfb191df111f9f9911ff1b9b9f91119f1fd5df53",
  "119f59199f15f3dff1559f31119f511f9f37f5ff5ffffffdf5ffd5g11/57fff7555ff55f5ff5ffffffd55f",
  "f7555ff5fffffd7ffff7575fff755ff5ddfffd555ffdfd5ffff55ff5d55ff75d5ffd555ff5555ff755fff7",
  "55dff5ffffff1f99fd79b9ffffffff55f9f39ff9fdf19df153d9f395d9f31599f19fd9f939fdf15599ff19",
  "99f1ffffff3199fbfffff7f199f1b999f1199df11199f3f999f531fff3f11g11/19f9fb39fffffffff5f9f",
  "3f519f5f33bf3f3f9fff119f3f119f5fffffff99df1f139f9f119fff9f9f9fffffffd5ff5f999f9fffffff",
  "b3ff3f919f1fb99fff5f9fbg144/711df9ffffffbf99f97f39fffffffffdfbfb3119fdf11df9f35ffbf119",
  "ff31f9f9bf99f93f3fff3139f93f99f9b999fd333bfffd5dfd3119f9b139f93f1df9b9b9f9333bff3ffbfb",
  "g144/999dffffffff1f19ff5f3bffffffff55f9ff1119ff5119ff53f9ff951fff113bff9fd9ff19fdff119",
  "9ff1159ff999bfff33bfffd5dff373bffb33bff3f3fff1119ffffffff11ffff311ff1ffffff3f1fff793bf",
  "fffffff75fbf3311bf5b11bf1337bf3ffffff351bf1bffbf9391ff13f1bff3f1bf1b99bfd315bf1ff5ffd3",
  "f1bf1b51bf9fd1ff5319ff1311ff5b9fffb555df1ffffff5f19f9f93fffffffff55f9fbd99ffd515bf1dfd",
  "9fbd199ff733bf3df99fd591ff1733bff5119f1fdfbf95119f1fd5df77119f1f77ff7591df1d31df9531df",
  "551f9f37f3ff3ffffff3f3bfbff7g12/bf3ffffff3f3bf33f7bffbf3bf37f3ff3bfbfff3f7ff33f3bfb3fb",
  "bf3ffbbfb3f3bf3ff7fff3ffbf3ffffff3f3ff3bfbffb3f3bf73ffbf3"]

/-- Packed bitset 1 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask1 : Nat := sunMask% [
  "f91df1ffffff3f1ff97939ffffffff7ff9ff3919f5fdddfd3bf9f3b91ff33919f1bf99f9391df13f19f939",
  "19f1b999f939f9f1fd5df53919f1f93ff1391df1b999f93919ff39f9f3ff7ff7ffffffff3bfbg15/bf3bb3",
  "bf7bb3bf3ffffffbb3ff3bb3bf3fffffffb3ff3bb3bfbff7ff7bbbbfbbffbf3ff7ff7bb3bf3fb3bf3bb3ff",
  "3ffffffbb3bf7bbfbf31f1dffffffff1f1bffff39ffffffff5ff9ff5f5dff1f19ffffffff9f19ff5ffdff9",
  "f99ff1f1dff1f1bff1f19ff9f99ff1f19ffff7dff3f19ffffffff1f1fff1f19ff1f19ff1ff9g146/555dff",
  "ffffff5f5dfd5939ffffffffddfffb9999fd333bf3575ff7f119f3555df59f99f919fff1111bf91119f3bb",
  "bbfb1119f1fd5df5f119f1ffffff1f3df11f1bf11119f51ff9f3911df1ffffff9f1df9d9bdffffffffdfff",
  "f3d55df5999df993fdff999dfb911df19f9dfb99fdf1911df9913df1ddddfd911df1fd5df7b11df1911df3",
  "991fff911df1ffffff99fdfb999ff9ffffff9f9bf9f9bbffffffffddfbfb999ffd999bff9fdbfbf99ffb99",
  "9bf99ffbf9dddffd999bf9999bf9999bffbbbbfbfddffdbf9bf9999bf9dddffdf99bf999bffd99fbff911d",
  "ffffffff9f19fbdf39g11/bf39999fd9119f19359f3b33bff9119f19f9bf9bb3ff3f119f99119f199f9f99",
  "119f1fd5df5b119f3ffffff999df99119f19119f591f9f3555dffffffff1f19ff59f9ffffffff55f9ff111",
  "9ff1119ff1f59fff119ff9999ff9ffbff191dff1119ff1119ff9999ff1119ffff7fff3119ff91f9fffffff",
  "f555dff1119ff1ff9fff55ff5ffffffff1ffbd9bg15/111ff5111ff1135fff911ff3111ff19f9ff9ffffff",
  "f11ff9111ff1ffffff111ff1fd7ff53f1ff1f11ff1ffffff111ff1333ff799fffb111dffffffff1f19ff59",
  "39ffffffff55fdf755fdf51119f51359f79119f711f9f59f99fd191df59999fd9f99fdbbbbff111ff5fd7d",
  "ffbbbbff9119fff91df51119f71119ff11f9f7f11df1ffffffff19f9fd7dg15/119f5f11ff1f359f3f119f",
  "ff33bf3ff99f9f99df9f119f9f119f1f9fbf9f119f1fd5df5f119f1f119f3f91ff1f119f1fffffff1f9f3g",
  "156/3f3ffb7b3g14/b333ff7777ff7337fffb33ff3333ff3bffffb3b3ff3333ffb33fff3bbbffb333ff3g1",
  "2/b33ff33b3ff3333ff3bbbfff33fff35ffdf5ffffff1f19fd5d7dffffffff55f9f7555ff53f3ff7g12/15",
  "19ff9f99fdfd5df5373bff9d99fd9d99ff15f9f5g12/951ff51d1df51519f51519f537fbf7555df5ffffff",
  "1f1ff95939ffffffff55f9f31119f5333bf31359f3911bff9999f9ff99f9191df1f119f91119f1bbbbfb11",
  "19f1ff5dffffffff9139f1191df11119f1ffffff11f9f3g144/11fdf1ffffff1f99f959b9fffffffff5f9f",
  "3fffffff199f113d9f39199f31199f19f99f919fdf3f199f91f99f1ddfdfd33bbf3fdfdf5b99bf99199f11",
  "99df31199f11199f511f9f3111df1ffffff1f19fbf9b9ffffffff55f9f33f3bf7g12/999ffb1119f1fffff",
  "f191df1111bf9111bf19999f93f3bf3fd5dff3119f1ffffff191df11119f31119f511f9f3111df1ffffff1",
  "f1ff9d9b9g14/1119f51119f1ffffff9119f31119f1bfbbfb191df111f9f9111ff199b9f91119f1fd5df53",
  "119f19119f11f3dff1119f31119f511f9f35f5ff5ffffff5f5ffd5g11/55fff7555ff55f5ff5ffffffd55f",
  "f7555ff5ffdffd7ffff7555fff555ff5ddfffd555ff5fd5fff755ff5d55ff75d5ff5555ff5555ff755fff7",
  "55dff5ffffff1f99f959b9ffffffff55f9f39ff9fdf199f113d9f39199f31199f19f99f919fdf11199ff11",
  "99f1ffffff1199f3fffff7f199f19199f1199df11199f3f199f511fff3f11g11/19f9f939fffffffff5f9f",
  "3f119f5f33bf3f3f9fff119f3f119f1fffffff91df1f119f9f119fff9f9f9fffffffd5ff5f999f9fffffff",
  "b3ff3f119f1f999fff1f9f3g144/311df9ffffffbf99f97f39fffffffffdfbfb3119fdf119f9f35ffbf119",
  "fb31f9f9bf99f93b3fff3139f93f19f9b999f9333bfffd5dfd3119f9b139f93f1df9b9b9f9333bff3ffbfb",
  "g144/999dffffffff1f19ff5f3bffffffff55f9ff1119ff1119ff13f9ff911fff111bff9f99ff19fdff111",
  "9ff1119ff999bfff33bfffd5dff333bffb33bff3f3fff1119ffffffff11ffff311ff1ffffff3f1fff793bf",
  "fffffff75fbf3311bf5311bf1337bf3ffffff311bf1bffbf9391ff13f1bff3f1bf1b99bf9311bf1fd5ff53",
  "f1bf1b11bf1f91ff1311ff1311bf5b9fbfb511df1ffffff5f19f9f93fffffffff55f9f3d99ffd511bf1dbd",
  "9fbd119ff733bf3df99f9591ff1733bfb5119f1d9fbf95119f1fd5df77119f1f77ff7591df15119f15119f",
  "551f9f33f3ff3ffffff3f3bfb7f7fffffffff7ffbf3ffffff3f3bf33f7bffbf3bf33f3bf3bfbbff3f3ff33",
  "f3bfb3f3bf3ffbbfb3f3bf3ff7fff3ffbf3ffffff3f3ff3bfbffb3f3bf73ffbf3"]

/-- Packed bitset 2 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask2 : Nat := sunMask% [
  "g78/7g22/7g30/7g48/bfff7g31/bbffbbg12/bfffbfffff3g14/bffbffbg36/bg41/dfffffdg10/9g18/d",
  "fffffbg22/9fffffbdffffddg167/dg14/dffffffffdfdbffffb7ffff7fffdffffddffbfbffffffff37g11",
  "/bffffbdff9f7fffffdg12/9fbdff7fbbf35ffdg20/dg25/ddf5g18/dfddfdg12/dffffdffffffdfdffdg2",
  "4/dfdg36/bg27/9fffffffbfbfdfffffddg11/dfffff9g10/9dg23/9bf9fffffff9g17/bg10/dg22/7fddd",
  "fd91fffdfffbg16/9ffffbbff7g18/dff9f7fffffdg13/99fff9999ffd7fffdg18/dffdg14/ddfdfff1fff",
  "fdfffff7ffbffffffffddbffffffbffffffff5f9fffffffffd9d9ff5ff9g14/d9g17/dddg46/dff7f3ffff",
  "33g10/ddffff9fdffdffffffffdff9g12/1ffff3fffffdffffffffdff9ffffff55dff57g41/dffff7fffff",
  "7fffffdfffff7ffffffdffffddfdffdfffff7dfdffdg12/dg31/bff7dfdg14/bg37/bfff9fbfffbfffdfff",
  "bbffbfffffffbbffbffdff9g11/dfff9fbfffffdfffffffbbffbff9ffffbd9fdg204/b3g15/bbg10/b7g16",
  "/bbffffbg18/bfbfff33bffbg187/dfffff5fdfd77ffff7ffbfffdfffffdfdfdg17/dfffffffffbg21/dg1",
  "1/5b9f5g330/d7fffffffbg20/dfddfffffffffbffffbg12/dddffbffbg20/9d9fffb3bg15/bg11/dg24/d",
  "fbffddg16/d9bfffffbbfffbbfffdg12/9g11/dg16/dfffff9ffbffddg22/dg17/d7g10/dg12/dg22/dfdg",
  "10/dfffddffffffdg10/dddfffdddfffd5dffdg157/bg13/bg22/ddfff3fffff3g23/b9g16/bg35/b99fff",
  "fddg167/dg15/dg17/bfffbfdfffffffdfdffffffffbfffbfbg15/bffbg15/9fff9bfbg165/bg29/7fffff",
  "fbffff73fffff7fbg16/d9g20/bbfbg32/bb99g14/bbfffbg24/7ffffff9dbfdb1fff973fbfbfffffffd9f",
  "f9bffbfffbfff9ff9g10/9dbfdbffbfbfffffdfffffffddffdfdffff33bffbg27/dg15/dfdfffdfffdfdg5",
  "5/dfffdg17/dddfff7ddfdffddfdg21/bg32/3ffbg10/bfffbfbfffffffffbg17/3ffff7g18/bfbfffffbf",
  "ff7g11/"]

/-- Packed bitset 3 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask3 : Nat := sunMask% [
  "g101/7g79/bg36/bffbbg16/bfffff3g14/bffbffbg84/dg10/dg47/dg11/ddg182/dffffffffdffffffff",
  "7ffff7fffdffffddg13/77g20/dfffffffdg12/dffdffffffffdffdg20/dg52/dg12/dffffdffffffdfdff",
  "dg24/dfdg36/bg35/bfbffffffffdg11/dfffff9g10/bdg23/9bg38/dg22/7fdg30/9fffffbff7g23/7g19",
  "/99fffffffffd7fffdg18/dg17/dffffff3g24/bg27/dfdfffdg17/dbg76/33g16/bg29/bffff3g17/bg54",
  "/dffff7g30/dfdffdffffffdfdffdg12/dg35/dfdg14/bg43/bfffbfffdg16/bffbg21/9fbfffffdffffff",
  "fbbffbg233/bg11/bg17/bg229/dfdg11/bg31/dfffffffffbg21/dg347/7fffffffbg38/bg12/dffffbg2",
  "3/bddg21/bg11/dg24/dfbg20/dbbfffffbbffffbfffdg12/dg11/dg16/dg11/ddg22/dg17/d7g46/dfdg1",
  "0/dfffddffffffdg10/dddfffdddg166/bg13/bg23/dg34/9g16/bg42/ddg183/dg17/bfffbfdfffffffff",
  "dg12/bfbg34/9fff9bfbg195/7g18/7g18/d9g20/bbfbg87/dg11/3g12/bffdg14/bg10/9fffdg11/dffff",
  "fffdfffdfdg214/3g13/bfffbg11/bg41/bg23/"]

/-- Packed bitset 4 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask4 : Nat := sunMask% [
  "g101/7g79/bfff7g49/bfffbfffff3g99/dg35/dg224/dg17/7ffff7g12/bg10/7g12/bffffbfff9ffffff",
  "fdg12/bffdffffffffdg170/bg35/bg39/bg25/bfdg36/dg22/7fdg39/7g29/dg13/9g10/d7fffdg18/dg1",
  "7/ddfffff1g52/dg23/d9g17/dg51/7ffffff33g46/3ffff3fffffdg11/dg54/dffff7g17/7g42/dg35/dg",
  "16/bg43/bfffbg23/bg17/dfff9fbfffffdfffffffbg221/7g27/bg17/bfffffbg223/5g55/bg21/dg347/",
  "7fffffffbg51/dfdffbffbg20/bdg22/bg36/dfbg29/bg21/9g11/dg29/dg22/dg17/d7g59/dfffddfffff",
  "fdg10/ddg187/bg33/3g41/bg211/dg15/dg23/dg59/9fffdbg167/bg29/7ffffffbg11/7g19/9g20/bbfb",
  "g87/9g11/3g41/9fffdg19/dfffdfdg214/3g17/bg29/3g47/"]

/-- Packed bitset 5 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask5 : Nat := sunMask% [
  "g101/7g79/bfff7g36/bg22/3g360/dffffffffdfdffffff7ffff7fffdg19/77g17/dffff7fffffdg12/df",
  "fdffffffffdg23/dg65/dg41/dg38/bg27/9fffffffbfffdg61/bg38/dg22/7fffdfd9ffffdfffbg25/7g2",
  "1/9fffffffdg13/9g10/d7fffdg36/dffffff3ffffdfffff7ffbg17/bffffffff5g17/5ff9g14/dbg69/7f",
  "7ffff3bg46/3ffff7g72/dffff7g11/dg30/dffffdg12/dg35/dg16/bg37/bfff9fbfffbg23/bfffff9g15",
  "/9fbfffffdfffffffbg220/b7g16/bg10/bg42/bg198/dfffff7fdfdg41/dg31/dg347/7fffffffbg38/bg",
  "17/bg23/9dg22/bg11/dg26/bffddg25/bffffffffdg24/dg28/ddg22/dg29/dg35/dg17/dffffffdg10/d",
  "dffffdg168/bg13/bg27/3g275/dg23/dg22/bg17/bffbg19/dbg197/7g11/73fffff7fbg17/bg115/dfff",
  "ffdg21/bfffffffdg41/dg55/dfdfffffffdg57/dg21/dfdg68/3g17/bg11/bg17/3ffff7g18/bg23/"]

/-- Packed bitset 6 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask6 : Nat := sunMask% [
  "g78/7g22/7g79/bg39/bbg22/7g105/dg71/dg167/dg14/dffffffffdffffffff7ffff7fffdfffffdg13/7",
  "7g17/dg10/dg12/dffdffffffffdffdg20/dg47/dffdg14/dg41/dg38/bg35/bfbfdg61/bg38/dg22/7fff",
  "fff9ffffdfffbg25/7g59/dg36/dffffffbffffdg17/dg17/dg17/dg17/dbg76/bbg16/bg112/7g11/dg29",
  "/7dffffdg12/dg35/dg16/bg37/bfff9fbfffbfffffffbfffbg11/bg29/dfffffffbg237/bg11/b7g240/d",
  "fffffffdg15/dg27/dg31/dg347/7fffffffbg38/bg41/9dg34/dg29/ddg16/dbfffffffbffffffffdg24/",
  "dg28/ddg40/d7g46/dg17/dg17/dfffffdg168/bg13/bg27/bg275/dg23/dfffffffffdg53/dg198/7g11/",
  "7bfffff7g19/bg74/bffffbg36/bffffb7ffffbg11/bbg10/dg41/dg55/dg11/dg77/dg37/bg35/bg92/"]

/-- Packed bitset 7 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask7 : Nat := sunMask% [
  "g101/7g17/7g39/bg19/7fbfbg14/bg18/bg17/bfffbbffff3fffff7fffffffffbf7bbg17/bfbf3g57/dg1",
  "1/dg23/dg35/dg188/dffffffffdffffffff7ffff7fffdffffffffbfffff3ffff5g12/bffffb5ffbf7ffff",
  "f5g12/bffdf9bffbfb5ffffdg162/dffbg35/bfffffffbffffffdg23/dbfbg13/dffffffdffbfdfffffffb",
  "fffffffffdfbg16/9ffffbg17/7fdfdfdffffffb3ffffbg17/bbfff3g13/bfbfbdff9fffffffdg13/9fff9",
  "f9f9fff7fffdf1f9f3g15/dg15/5fffff1g13/bg17/bg21/dfdfffff9g15/1g17/5fffffff9g50/3bfffff",
  "ffffbg36/3ffffbfffff7g11/7g12/7fffffbbfffbbg11/dg17/dffff7fffffdg11/7bg11/dffffd9g17/b",
  "fffff9ffff7g24/bfffffdg26/9fbg31/bfff3fffbg15/bfffbg13/dfffffff9fbfffff5fffffff3fff7fd",
  "fffffffbfbfffffff9fbfbg161/bg30/b7ffffbffffbffffffbg10/bg18/bffffbg13/7ffffbbfffbbbfff",
  "bffffffbffffbg12/bg17/77fff7f5g28/9g10/7g12/9g35/9dfffd55fffdf7fff7g12/bg24/5fdfdg27/d",
  "fd3g17/bffbffbff9g15/5fff7fdfdffbdf9fdg252/7g35/77g40/77fdfffffbg14/bg17/bffdg14/bdfdf",
  "f3ffbg20/bdfdffbbg10/31ffffbg11/bg24/bfbg26/bffbffbbg17/bfbfffffffffdg29/dffffb9fbg14/",
  "dg59/7ffff7g13/dfffd5ffffffdg11/5fff7fffffdfdfffdg24/9g41/9g11/9ffffd3ffff1g23/bfffff7",
  "g11/5bffff99ffffbffffffbffffbg15/9g15/dfdfff5fdfffffffff3fbfffff9g15/bfdfbg13/df9f9fff",
  "ffffdfff5g21/9f9fffffffdf9fbg159/dg21/bfbg17/9g14/3g18/dfdff3ffbfffdg11/9ffffbg11/7g15",
  "5/bg11/9g17/dffdfff3fbffffffff77fbg17/9ff9g17/bbfbg26/bfffff9bf9ffffffff9g42/9fbfdffff",
  "fff3fbg19/dfbfff5g13/9fbfdfffbf7g13/5fffdfdfffdfbfffff5fffdf9g19/dg15/dfdfffdfffdg35/5",
  "g13/dfffdfffdf7fffff7fffffff7fff7fdfdfdfffdfdg17/bffffffbffffbg30/3fffffbffffbffffffbf",
  "ffff3g23/3ffff7g23/bfffffb7fffff7ffff7"]

/-- Packed bitset 8 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask8 : Nat := sunMask% [
  "g101/7g504/dg17/7ffff7g12/bg10/7g12/bffffbfffbfffffffdg12/bffdf9fffbfb5g206/bg39/bfbg2",
  "3/bfdfffffffbg28/dffffbg19/dfffdffffffb7g23/bfff3g18/dg10/dg13/9fff9f9fffff7fffdf1fff3",
  "g15/dg15/dfffff1g13/bg17/bg23/dfffff9g15/9g17/dfffffff9g50/3bg46/3ffffbg30/7fffffbffff",
  "fbg29/dg22/7g36/bfffff9ffff7g24/bfffffdg26/9fbg31/bfff3g19/bfffbg21/9fbfffffdfffffffbg",
  "13/bfbfffffffffbfbg193/7g27/bg23/bg25/bg15/bg181/7g52/bffbg21/dfffffdfdffbdf9fdg331/7f",
  "ffffffbg50/bdfdfffffbg20/bfffffbbg10/b1ffffbg38/bg29/bfffbg17/bg11/dg29/dffffbbfbg14/d",
  "g78/dfffddg18/dfffffffffdfdfffdg24/dg41/dg11/bffffdfffff5g23/bg23/99ffffbffffffbffffbg",
  "15/bg17/dfff7g11/3g23/bg55/9g173/dg41/dg57/bffffbg11/7g155/bg11/dg24/3g11/7fbg17/9g20/",
  "bbfbg32/bbf9ffffffff9g42/9fbfdfffffff3fbg21/bfff7g13/9fbfdfffbg15/dfffdfdfffdfbg11/9g1",
  "96/3g17/bg29/3g35/7fffff7fffff"]

/-- Packed bitset 9 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask9 : Nat := sunMask% [
  "g101/7g522/7ffff7g18/7ffff7g18/7ffff7fffff5g17/9fffffb7ffffdg201/bg39/bg15/dfffffffffb",
  "fdfffffffbfffffffffdfbg16/dffffbg19/dg10/b3ffffbg22/7g13/bffffdg10/dg13/9fff9f9g11/1ff",
  "f3g31/dfffff1g13/bg17/bg21/dfffffffbg15/9g17/dfffffffbg50/3bg46/3ffffbfffff7g24/7fffff",
  "bbfffbbg11/dg17/dg22/7bg17/dg17/bfffff9ffff7g30/dg26/bfbg35/bg45/bfbfffff5g13/dfffffff",
  "bfffffffffdfbfbg193/7g310/7g17/bg38/bfdg252/7g35/77g40/77fffffffbg14/bg35/bdg35/bg10/3",
  "1g41/bfbg29/bg21/bg11/dg29/dg22/dg59/7g18/dffff5g18/dfffffffffdfdg28/dg41/9g16/d7ffff7",
  "g23/bg23/9dffffbffffffbffffbg15/bg15/dfffff5g11/3fbg39/dg37/bf9g193/bg19/bg14/7g18/dff",
  "ff7ffbg15/bffffbg11/7g155/bg11/dg17/dffffff3g10/77g70/bfffffdbg10/9g180/dfffffdg53/dff",
  "fffffff7fffff7g17/dfffffdg60/3fffffbg17/7g23/3ffff7g30/7fffff7fffff"]

/-- Packed bitset 10 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask10 : Nat := sunMask% [
  "g101/7g17/7g39/bg21/bg16/bg18/bg22/bffffbfffff7fffffffffbffbbg17/bfbg320/dg17/7ffff7g1",
  "8/7ffff7g18/5ffbf7fffff5g17/9fffffb5ffffdg162/dg38/bg62/dffbfdfffffffbfffffffffdfbg16/",
  "9ffffbg19/dg10/b3g46/dg10/dg13/9fff9f9fffff7fffdf1g35/5fffff1g13/bg47/bg15/1g17/dfffff",
  "ffbg50/3bg46/3g35/7fffffbbffffbg11/dg17/dg22/7bg17/dg23/9ffff7g30/dg26/bfbg31/bfff3fff",
  "bg15/bfffbg21/bfbfffffdg11/7fdfffffffbfffffffff9fbg163/bg30/b7fffffffffbffffffbg10/bg1",
  "8/bffffbg13/7g11/bg10/bg36/7fffff5g39/7g55/dfffdg18/bg59/3g23/bffbg19/7fffffffffbg333/",
  "7fffffffbg14/bg17/bg54/bg10/b1g16/bg24/bfbg26/bg36/dg29/dg22/dg59/7g23/5g18/dfffffffff",
  "dfdfffdg24/dg41/9g11/bffffdg29/bg17/5bffff9dffffbffffffbg20/bg15/dfffff5g11/bfbfffffbg",
  "15/bfffbg25/dfff5g21/bf9fffffffdfbg203/bg14/3g26/bg20/bg11/7g155/bg11/9g24/3g10/77g22/",
  "9g47/bffffffbg10/9g180/dg45/5g29/7g11/7fffffdfffffdg24/bffffbg30/3fffffbffffbffffffbff",
  "fff7g23/3ffff7g23/bffffff7fffff7fffff"]

/-- Packed bitset 11 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask11 : Nat := sunMask% [
  "g101/7g57/bg21/bg16/bg18/bg27/3g15/bffbg152/dg188/dffffffffdffffffff7ffff7fffdg19/7g18",
  "/dffbf7fffffdg17/9fffffb5g170/bg35/bfffffffbg57/bfdfffffffbg28/dffffbg17/7fdg35/bfff3g",
  "18/dg10/dg13/9fff9f9fffff7fffdf1g35/dfffff1g13/bg47/9g15/9g17/dfffffff9g50/3bg46/3g35/",
  "7fffffbfffffbg11/dg17/dffff7g17/7g42/9g35/dg28/bg31/bfff3g19/bfffbg21/bfbfffffdfffffff",
  "bfffffdfffffffbfbfffffffdfbg194/b7g16/bg10/bg18/bffffbg18/bbfffbfbg10/bg186/5fdg56/bff",
  "9g15/dfffffdg341/7fffffffbg14/bg41/bffbg20/bdfffffbg10/b1ffffbg38/bg26/bffbg33/dg29/df",
  "fffb9fbg14/dg83/dffffffdg11/dfffffffffdfdfffdg24/dg41/9g11/bg10/1g23/bg18/bfffffdffffb",
  "ffffffbg20/bg21/7g11/bg23/bg55/bg11/bg161/dg80/bffbg20/bg167/bg11/dg24/3g11/7fbg17/bg5",
  "0/bffffffbf9ffffffff9g42/bfbg33/bfff7g21/bg27/bg11/bg35/dfdfffdg61/dg21/dfffdfffdfdg60",
  "/3fffffbg11/bg29/3ffff7g30/7fffff7fffff"]

/-- Packed bitset 12 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask12 : Nat := sunMask% [
  "g12/bg24/bfff7ffffffbbfff3bffffbffffffbffffbfbfff3ffffff7g11/39fff3fdg11/dfff7g12/bbff",
  "ff79g19/bfbg15/bf3fbfff7bbfbf3g11/bg13/bfff3g11/7ffffffbffbf3g13/bfbffbbg10/bbfffffbfb",
  "g290/dg14/dg14/dffffbfffdffffffff5ffff7fffdfbfffffffffbfb7ffff7ffffff7ffff7ffffff5ffff",
  "3fffdg14/5ffffb5ffff35ffff75ffdg39/dfdffffffff9bffffdffdffffffffbg36/dg10/99ffffdfffff",
  "dffdfffffffff9fdg14/9ffbg14/ddfbfbf9ffff99fbffbffbfffffffbg12/ddfffdg19/bfbg14/9ffbfdd",
  "ffffdf9fbff99fffdfbffff9g11/9ff9fbg17/7fff9fd9ff9f19ff9g14/bffbg19/7ffffffdff9fffffdfd",
  "g12/9ffff9dff9f1fffbf5fffdg35/bg11/9fffff9g47/9g29/dg11/9g39/bfff7f7ffff3fffffbg30/7g1",
  "0/33g17/7fff7ffffff7bfff73bfff7ffffff99g10/9ff9g14/55fdf7fffdf575fff533fff7g12/bffbff5",
  "dfff5g18/13fff5fdfdffffffffbbfffffbfffffbfbf711fbfffffffffdg13/bfbg19/1fbf7f1fff1fbfff",
  "3g15/bfbf9fff9g19/9fbf9fffffdfffffff3fff7fffff9f3fbf3fffffffdfbg158/bffffbg23/7ffffffb",
  "fffffbffffbffffffbffffbfbfff3fffffff7fff7ffffffbffff3g12/b7fff7bbfffbf3fffbbbg41/5fff7",
  "f5fff5g31/dfff7g19/5fff5g13/dfff5fffffff5fffdf5fff5f7fffffdg10/bffffbg12/75fff7f1fbf53",
  "3fbg26/39fff9ffffff7ffff7ffffffb1f9f5fffdfffffffff5fff73bfffbf1f9f1ffffff71f9g290/9g11",
  "/dffdg14/dff9fffffbg14/9g17/9dg11/7g10/bffbfffdg16/9bffffd3ffff93fbffd1ffffb9g10/bffff",
  "bg19/bfbfdf5fff5ffffffbffffbffffffbffbff7ffff3g11/7ffffff3ffff3fdfffdffffffb1fbf5g11/7",
  "31fbfd75g16/dg24/5fff55g29/7ffff7ffffff77g10/55fffdfdg10/d5fff7ffffff55fff5ffffffddg16",
  "/dff9g15/7fbfbfffbfdffffff53f9f39ffdffffffffbffbfb7dfff5ffffff7ffff7fffffff1f9fbg12/b9",
  "fbf51bffff5ffbf3fffffff9fffff9g13/bg15/dfbfff5fbfff3fbfffbfbg21/9g11/7g17/dg25/bfffbfb",
  "fff5fbg147/9fffbfffffffffdg17/bfbfffffffffdf9fffffffffdg14/3g23/b3fbg14/bffbfd3ffffbfb",
  "fbfb33fbg152/99g10/9g17/77fbfff5fdffffffff57fdg14/bffbff19g10/77g17/dg10/b3fbff3ffffff",
  "9f9ffffffff5fffffbffffbffffffbg17/7ffbf3fbfbf7b3fbf3g18/bffbfb3bfff7ffffff7ffff7ffffff",
  "33fbf3g12/bffbffffffff73fff333fff7fbffffddg10/dg17/57fdfffdfffd5ffff5fffdg20/5dfff5fff",
  "fff77g10/ddfdfdfffdfffffffff7fff75ffffdffffff77fff55ffdg14/bffffbg15/bfbffffff7ffff73f",
  "fbffbffffbffffffbfffff3ffff3g18/3ffbf7g18/3ffffbfffffb7ffff77ffbff"]

/-- Packed bitset 13 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask13 : Nat := sunMask% [
  "g59/bg13/bfff3g23/3g17/7g19/bg21/bg19/bg21/bg13/bg27/3g18/bg326/dg14/dffffffffdfffffff",
  "f5ffffffffdg19/7g18/dffff7g18/dg11/5g50/dg80/dg66/9fffffffbfffffffbg57/bg15/dfffdfffff",
  "fbg11/9ffffbg17/7fffdff9ffff9dg47/dffbfffffffdg17/9g11/dg57/bg47/bg41/bg45/7ffff3g47/3",
  "g35/7g11/bg34/7fffdfffffff5g29/7g18/9g35/dg28/bg25/1fff1fbfff3g19/bfffbg21/bfbfffffdff",
  "fffff3fff7fffff9g15/bg158/bg35/bg17/bg10/bg37/7ffffbbfffbg49/7fff7f7g39/7g55/5fffff7g3",
  "5/5fff7f7fffff7g55/bg15/5fff7g19/7fbg320/dffdfffffbg14/9g41/bg23/9g18/3ffffbg11/bg24/b",
  "fbfffdg22/bffbg33/dg29/dg22/dg29/5g53/5ffffffdg11/5fff7g36/dffdg32/dffdffdffdg19/5g42/",
  "dg24/bg13/bg21/7fffff3fffffbg23/bg67/bg203/dg38/bffbg14/bffffdbffffbg174/9g17/7g18/7fd",
  "g14/bffbg50/bg17/7fffffbffffbffffffbg26/bffbffff3g29/7g54/7g62/dg63/7fff7fffffdg11/dg1",
  "8/bg29/7fffff3ffbffbg11/bg29/3ffbf7g18/bg11/7fffff7ffbff"]

/-- Packed bitset 14 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask14 : Nat := sunMask% [
  "g53/7g23/7g23/7fdg11/dfff7g39/bfbg19/bfffffffff7g25/bg22/bffffbg15/bffbbg17/bfbg305/dg",
  "14/dffffffffdffffffff5ffff7fffdg14/7ffff7g18/5ffff7fffdg19/b7ffff35ffff7g165/bg26/d9fb",
  "fffffbg47/bg17/bfdg13/dfffdfbg16/9ffffbg21/dff9ff9fbbff9g44/dff9fffffdfdg17/9fff9fffff",
  "ff5g51/9fffffbg47/9g41/9g45/7ffff3g47/3g29/7fffff7g23/9ffdg14/dffdfffffdfffffff7g24/df",
  "fff5g18/9ffff7fffdffffffffbg16/7dg26/bfbg25/3fff7fbfff3g19/bfffbg29/dfffffff3fff7fffff",
  "bf7fbfffffffffdfbg158/bffffbg30/bfffffbffffbffffffbg10/3g18/bffff3g13/7fff7bbfffbf3g47",
  "/7fffff5g89/7fffff5fff5f7g16/bg26/bff3ffbg26/3g23/bg22/7fffffffffbf7ffffff7ffbg290/bg3",
  "2/dfffffbg14/bg17/bg54/3g11/1ffffbg11/bffffbg19/bfbfffdg22/bg10/bg23/bfdfffdg25/dfffff",
  "dg16/dg29/5g29/7ffff7g18/7ffffffdg11/dfff7ffffff75fff5g66/dg64/5ffffffdffff7g27/bg15/d",
  "fffff5fbfff3fbfffbfbg21/bg29/dg25/bg11/bg161/dg41/dg14/3g41/bfffffbg11/7g155/bg11/9g24",
  "/7g10/57fdg20/1bg53/bf9ffffffffdg180/7fdg13/7fffdg25/5g21/dg15/7fff7fffffdfffffff7g22/",
  "bffffbg29/73ffbffbffffbffffffbfffff7ffff7g18/3ffbf7g18/bffffbffffff7ffff7ffffff"]

/-- Packed bitset 15 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask15 : Nat := sunMask% [
  "g53/3fffffbg17/3g19/dfff3fdg11/dfff7g19/dg21/bg19/bfffffbfffbg25/bg22/bffffbg13/bg16/b",
  "bfffffbg292/dg14/dg14/dg17/dffffffffdg38/dffffffffdg20/dfffffdg65/dg11/bg36/dg10/9dfff",
  "fdfffffdg12/9fdg14/bg17/ddfffffbffff99fbfffffbg62/bffbfffffffdffffff99fffdffffff9g11/d",
  "g26/bff9ff9fbdffdg44/dffffffffdfdg12/9ffff9dffdf5fffbf5g187/bfffff7ffff3fffffbg41/33g1",
  "7/7g10/7bffffbbg10/d9g28/55fdffffffff75fff7g24/ddfff5g18/dbfffdfdfdffffffffbbfffffbfff",
  "ffbfbf79ffbfffffffffdg35/7fffff7fff7g25/dfffdg49/7g11/dg160/bffffbg36/bffffbffffffbg10",
  "/3g23/7g12/b7fff7fbfffbf3fffbbbg41/7fffff7g35/dg59/5fffff7g43/bg37/bg41/7fffffbfffbf3f",
  "ffffffffbg290/bg11/dffdg14/dffdfffffbg14/9g17/9g23/bg30/3ffff93fbfff1ffffb9g10/bffffbg",
  "19/bfbfffdfff7ffffffbffffbffffffbfffff7ffff3g23/3fdg10/b9fbf5g11/7b9fbfdg43/7ffff5g29/",
  "7ffff7g18/75fffffdg11/dfff7ffffff55fff5fffffffdg163/bg21/7fbfff3fbg27/9g29/dg25/bfffbf",
  "bfffffbg147/9g13/dg29/dg11/dg39/bg29/bfffffbg166/9g17/77fffff7g10/57fdg14/bfffff19g29/",
  "dg10/b3fbff7ffffff9f9g14/bffffbg31/bfbffbbfff3g18/bfffff7ffff7g36/bffbffffffff7ffff33b",
  "g10/ddg28/57g10/5ffff7g24/5ffff5g18/ddfffdg17/75ffffdffffff7ffff5g23/bg24/7ffff73ffbff",
  "bffffbg36/3ffff7g18/3ffffbffffff7ffff7fffbff"]

/-- Packed bitset 16 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask16 : Nat := sunMask% [
  "g54/bffffbg17/3g23/3g17/7g41/bg19/bfffffbfffbg11/bg41/3g13/bg331/dg14/dffffffffdg17/dg",
  "38/dffffffffdg26/dg50/dg26/bg53/dffffffffdg44/dffffffbffffd9fffffffbfffffffbg57/bfffff",
  "ffff9fbffddfffdffffffbg11/dffdg19/7fff9ff9ffff1dffdg14/bg29/dffffffffdfdg12/9ffff9g11/",
  "5g57/dg77/dg51/bfffff7ffff3g47/3g18/7g11/bg16/bbg13/bg23/dfff5fff5f7g27/7g18/dffffdfff",
  "dg21/bfff7f5g53/7fff5fffff7g23/dg29/dfffffff7fffffffffdf7fff7g168/bg53/bg10/3g23/7g19/",
  "bfffbf3g47/7fff7f7g39/7g23/5g17/7g13/5g27/bg13/7fffff3fbfff3g57/7g13/7fff7fbfffbf3fbf7",
  "g333/dfffffbg14/9g41/bffffffdg16/bbfffff7g16/bbg10/bg24/bfbfffdg25/bg33/dg29/dg22/dg29",
  "/5g53/7g17/dffff7g11/5g43/7g45/7g53/7g27/bg21/7fbfff3g85/bg193/bg21/dg61/dfffffbfbg172",
  "/9g17/77g16/57fdg75/bf9g14/bffffbffffffbg22/3fffbffbffff3g18/bg10/7g36/bffbg13/77g42/7",
  "g45/5g23/dg23/dg11/dg23/bg24/7ffff73ffbffbffffbffffffbg29/3ffff7g18/bg11/7ffff7ffffff"]

/-- Packed bitset 17 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask17 : Nat := sunMask% [
  "fbg16/7bg10/7g23/bbfffbbbg12/bff33fbffbg17/7g14/bff7bbbffbg23/7ffffffff7ffbg19/b3ff7bb",
  "fffbfffffffbfff3fbfffbffffffff3ff3bbg21/7g13/b3fffbfbg11/7g24/bfffffdg20/5g17/dffdg10/",
  "1fff5f3g15/5f5g21/df9g11/ddg166/5dffdg11/dffffffffdfdfffff77ffffffffdffffddfdg11/75f5f",
  "fdg12/df5ff7fffdfdg12/dffdfdffffff5f7g30/dg16/5dg20/dfddg14/9g17/dg23/dfdg35/9ffffbg13",
  "/bfffffffff9fffffffbfbf9fffbfbdg11/dfffff9g35/9bg26/bg13/5ffffff9g11/bf7ff99fdbffff1ff",
  "d9fbg12/bfffffff3ff3ffbff9g21/dfdg12/bf9ff9g11/5g24/dff9ffffffff5ff9fffffdffdfffff3fd9",
  "fffffdff9fbg11/5fff1f1g15/df5g15/dffbg14/7f5dfffffffff7fff7ffffffffbg22/b3ff7ffffff337",
  "fffbffff7bbffffbg12/bg16/7f7ff7g13/33ff7g25/3g13/bfffffdfffffffff7fff7f7fdf5fbfff5f3fb",
  "ffdbfdf7dbfdfdffffffffdff7dfdffdg12/dfdffffffdg26/d7ddfffffffff3fff3ffffffff9ffbfdg23/",
  "9fff1fb5ff3f1fffffbbffbffbfffff9ff9f91ff9g14/dffffffffdfffffff33ff7ff9ff9g174/bf3g33/b",
  "37fffffffffbbbfffbfffffffbff37f7g17/7ff7g18/bbbffbg49/5fdf7f7fff7g27/bfffffff5g23/7g17",
  "/7fffdfdfffffff5fdfffffffff7fff7ffffffffbffbfffdfffffffff5fff3f77df5fbg11/1fffffbfdfbf",
  "fbg11/7ffdg17/7fffdfffffffff1fff5fbbffbg325/9f9g11/9ffff3bg14/99ffffbfddg10/5fffbf7g17",
  "/7ffffdg16/9fdfffffffffd75dg20/9f3fffdbfbg15/73bffddg10/9fffff9bbfffffbbffff3fff5dg18/",
  "7ffffdg28/ddg22/dfffff7g23/5ffff7g11/7dffffdg12/5g17/5g17/d7fff7dffffdffffff57fff7ffff",
  "fff7g12/bbg17/bfbg13/3fbfbb7ffffbfffffbg10/bffbg15/7g17/bbbbffbbbg22/3g12/9bfffffbg11/",
  "bfff79ffffbg11/7fffffbg12/9ffffbbg53/dg167/bffbfff9fffffffffdfbfbg19/9fffffffdfdffffff",
  "ffbffff9bg36/bfdffbdf9g174/9f1dffdffbffffffff77fbffffffff7bfffff7g10/dffffffffbg28/7g2",
  "1/bfbg21/bffff3ffffffbffffffffbg11/bf3ff5ff5bffff1g14/dffbbg10/1ff5g33/bf5bfdffdffdfff",
  "fff7f7g10/7fff7ffffffffdbfffdg11/7fffffb9ffdf9fffffff9fffffdg10/bffffffff5ffbg17/dffff",
  "ffdg16/9dfdffffffffddfdg20/3g18/bffffffff7ffff7ff7bfffffff7ffbg15/7g17/7ffff7g20/bffff",
  "fffff7f7ff7ffffff"]

/-- Packed bitset 18 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask18 : Nat := sunMask% [
  "fbg17/bg10/7g29/bbg15/b3g22/7g17/7bbg27/7g31/bg39/3bg22/7g63/dg41/dg71/dg167/dg14/dfff",
  "fffffdffffffff7ffffffffdfffffdg13/77g17/dffff7fffffdg12/dffdffffffffdg32/dg38/dffdg14/",
  "dg41/dg42/bg23/9fffffffbfbfdg61/bg26/bg20/9g13/7ffffffbffffdfff9g25/7g59/dg36/dg11/dff",
  "fff7g11/dg17/5g17/dg17/dg220/dg11/7g17/7dffffdg12/dg35/dg16/bg37/bfff9fbfffbfffffffbg1",
  "5/9g29/dfffffffbg184/bg35/bg11/bfffffbg10/b7g41/bg172/7g25/dfff7fffdg15/dfffffbfdfbg17",
  "/dg31/9fff7g331/9g19/bg14/ddffffbg17/bg24/dg16/9g35/bffffffbg40/bbfffffffbg133/7dffffd",
  "g12/dg17/dg17/dfffffdg11/dg198/bg265/bfffffffffdg23/dfffffffdfdg53/dg180/bffffffffbfff",
  "fffff7g11/7bfffff7g19/bg50/bg23/bffffbffffffbffffffffbg20/bffffbg17/bbg10/bg85/dg23/dg",
  "93/dg150/"]

/-- Packed bitset 19 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask19 : Nat := sunMask% [
  "g77/bg23/7g17/7bbg59/bfff7g35/3g23/7g18/bg38/bg287/dg14/dffffffffdfdffffff7ffffffffdg1",
  "9/77g17/dffff7fffffdg12/dffdffffffff5g50/dg38/dg41/dg66/9fffffffbg65/bg26/bg34/7fffdfd",
  "bffff9fff9g25/3g29/dg29/dg57/9g140/bg130/7fffff7fffffdg29/7dffffdg12/dg35/dg54/dfffdg3",
  "5/dg23/dg228/bg17/bg10/bg241/5fff7f7fffdg41/dg17/7g13/5fff7g345/dfffffbg14/dg48/dg16/9",
  "g62/bfffdg25/bg33/dg29/dg22/dg29/dg35/dg17/dg17/d7g173/bg13/bg21/7fffffbg275/dg87/dg18",
  "0/dg17/7g11/7bfffff7g19/bg50/bg23/bffffbg29/7fffff5bffff9g18/bg10/5g41/dg12/7g52/dffff",
  "fffffdg71/dg13/dg57/bg44/7ffff7g30/7g11/"]

/-- Packed bitset 20 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask20 : Nat := sunMask% [
  "g30/7g23/bffffbg17/37g22/7g17/7bffffbg65/bg11/bg17/bg369/dg14/dffffffffdg17/dg38/dffff",
  "ffffdg14/dffdffffffffdg50/dg80/dg56/bfffffffffdfffffffbfbfffffbg57/bg26/bg34/7ffffffbf",
  "fff1fffdfbg29/dg21/dg14/bffff9g11/5g36/dffffffffdg11/dfffffdg20/dg17/dg17/dffbg171/7g3",
  "7/df5fffff5f7fffffffff7g17/7dffffdg12/dffffffffdg26/d7g15/7g37/dfff5fffff7g23/dfdfffdg",
  "23/dg11/7fffffdg174/bg53/bg10/37g46/bg53/7f7fff7g35/5g23/7g17/7fffffdfffffff5g41/dfff3",
  "fffff7g59/7g13/dfff7g345/9fffffbg14/9g48/dg16/9g179/dg34/7g30/5g17/5g17/dg17/5ffff7fff",
  "ffff7g31/bfbg15/bfbg12/bg47/bffbffbg342/dfbfbg43/dg37/bfdfffffbg174/9g17/77fbffffffff7",
  "ffffff7g19/bg74/bffff3ffffffbg20/bf3fffff7bffff3g18/bg10/7g36/bffbg14/7g12/7fff7g25/7g",
  "45/5g47/dg11/dg150/"]

/-- Packed bitset 21 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask21 : Nat := sunMask% [
  "g182/bg77/bg69/7g20/dg10/5fff7f7g15/7f5g35/ddg167/dg14/dffffffffdg17/dfffffdg14/dg17/d",
  "ffffffffdg14/dffdffffffffdg32/dg41/dg14/dg17/dg23/dg37/bg18/bfffffffffdfffffffbg10/dg1",
  "1/dfffffdg35/9bg26/bg13/dffffff9g11/bf7ffffffbffff5fffdg22/7ff7g42/bfbg14/dg36/dff9fff",
  "ffdffffffff7ffdffffffff9fbg11/5fff5f5g15/df5g15/dffbg16/7g154/7g45/df7ffffdffff7dg17/d",
  "ffffdg12/dfdg33/d7g57/dg26/dffffddg17/dffffffffdg14/dg177/bfbg45/bfbfffbg10/77f7g17/7g",
  "23/bg196/dfff7ff7dg23/dg16/7ffdg17/7g13/dfff5g331/dg13/bffff3bg14/dfffffbfdg11/7fffff7",
  "g22/dg16/9fdg35/bg47/bfffffbbffff7g23/7g63/7g41/dffffdg12/5g17/5g17/dg17/dg169/dg23/bg",
  "35/dg227/bg16/dfbg29/dfdg13/dg37/bfdffbdg176/bfbdfffffbffffffff7ffbffffffff7ffffff7g19",
  "/bg86/bffffffffbg11/bffff7fffbg23/bg13/7g33/bf7bg16/7g10/7fff7ffffffffdg23/bffffdfffff",
  "ffbg16/bg29/dg23/9g14/dg68/bg59/bg21/"]

/-- Packed bitset 22 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask22 : Nat := sunMask% [
  "fffdcbfffffffffdcbf6f6eff6f6f3fffffff4f5cffcfccbf7fff3fffce9f5ffd3f4f4cff6f4c1fffffff5",
  "f5dbfdffdff4f4c1fcfccdfcfce9f5ffc7fffffff4f5c1f4f4f3f5f5f19ffc8bffffff98f98afffffffefe",
  "feacfbafaafaefa8f88abbfbbb9ffa88f9ff9b88f88f8af889ffffffddfddff9ff9f88f8a9fcf8ace8f888",
  "cdfdcca8fff8ffffffa8ff9888f888g288/9ffd9fffffff99f9dfeaf2aff2f2ff00f18f00f48fffffff37f",
  "fbfbff99ff1ffbf22f2af02f08fffffff11f5ff33ffbf0ff08ff8f08fa9f98fffffff21ff8f44f18f00f09",
  "fffffff8ffc8affffff88fbcaeafaaffafafe99f99f88f88faafafabbffbb9ffa88ffffff88f8989af889f",
  "fffff99f99b99ff9f8af889f8f8f8a8f89889f98da9ff88ccfffcfffffff8f888g12/88f9df7bf3fffaf2f",
  "22afbef0ff0efa8f8ca3bfbf3bff8cfffffd70cffcg13/1dffd33bfffffcf0c5f8f0c0b9f9f98ff9cc6cff",
  "c4ffffff08f1d848f0c08ffc9fffffff88fd8ae2f2efffffff80f38f80f08fa9f88ab3fbf7bffeaaf3ffb3",
  "d4f6c482f081ffffff99f99bf1ffbf82f081f8f480a8fa88c5ffeca0ff80c0f180f0f0b080ff81fffdfeff",
  "fffff8f9fafffffffaf3fff0f1fff0f1fffffffff3fbf3fff9f8f1fff3f0f1f8g19/1fffff0f1f1f8f1f2f",
  "afffaf1f1f4f0fff0f2f7f2f0f5f0f0f1f0g12/eeffef62f6aff6feffffffffeafebfaafeaf33ffffbffea",
  "ff3ffbf2af6af26f6affffffff3f7bf33ffff22f7bffaffafaafeafffffff22ffaf62f7af23f6bf33f7bfc",
  "ffceeffffffccfdeef6f6effefeff55f5ff55f5ffecfceeffffffdffeedfffff7ffffff57f5f5ffffff5df",
  "5ff75ffff44ffe5fcf4efeefcec45f5e466ffef66f7ff4ff4f4ffffff8ffe8effffff88fb8a6ff6aff3f2f",
  "622f3af00f28fa8fa8af3ffb39ffaaffbfff300f28faff2abffffff11f39f5dffff00f381fbff80a8fa888",
  "ff384f1ff9362f3af98fa9888fa88affffbfffffff9ffff66g10/20fffff0ffffa8fffbg11/9f1fff3a8ff",
  "f12ffff1ffffff31fff339fffff0fff1ffffffa8fffd21fff531ffff68g10/20fff1g12/89f98bf3fbfff2",
  "fff382f18f80fc8fa8f88bb3fbb3fff999ffffbf80f0b1f2f081ffffff91f193d5ffff8ff081faf2f3ffff",
  "ffc5f5c5a8ff89e3f1c180f09180f1a1efffceffffff88ff8e62ffaff2fff600ffff04ff8fa8ff8ebfffb7",
  "fffffff3fff70fffa402ff87ffffff19ff9711ff9ffffffff9ffc4f8ff8f11ff8422ffa6f6ffe600ff9432",
  "ffa7fffeaaffffffaffbaf6ff2fffffff2affbaf2ffaafaffabf3ffbb3g10/b3fffaaa2ff2a3ffffff3ff3",
  "b33fffbfbffaaffff2a2effeee6ff7e62fffe26ff3a23ffff23ff3b39ffd9bffffff88f99a62f2aff2f2f2",
  "10f18f01f3ffaafaaabffbbbfffffff1ff9380f08022f881ffffff55f5df11ff9f00f081f8f08fe8f98845",
  "f5ccf6ffe740f1808ff090ffffffcffcfeffffffecfdfe66f6effff6f644f5ff44f4cfecfccg14/7ffff44",
  "f4c556f4f5ffffff55f5f7f5ffdf44f4c5ffffffeefeee45f5c46fffc474f5c445fff444f4c4affeaaffff",
  "ffaaffea62f2bff2f2f266f7ff22faaffffafa33fbb3bffaaafbffb3f2faa2aff2a3ffffff33f3f337ffbf",
  "fffffffaf2a2fafabag12/73ffb322f2b222f6a68ffc8affffff88fbfb62f2aff2f2f2f0f18f9bf9dff8f8",
  "fe3ffbb3bffaaaf9ffdb10f28022f4f1ffffff11f39311ff9f28f081f8f888ecfccfa9f99cf1ff8044f5c4",
  "00f19244f6c48fffaeffffffccfbaefffffff6f6f644f3af04f2afacffae37ffb79ffaacf5ffb7ffffff26",
  "f2a7ffffff15ffb715ffbf24f2a5fcf2b4acfaacf5fba42cffb444f3f4ffffff26f2a6g157/8f98ef2faaf",
  "fffffff0f98ff0f8cff8f88af3fbb3fff8f8ffff93fffffffafa89fffffff1f997f5ffdff0ff85f9f991ff",
  "f888f1fbf4fffffffff981f2fab2fff999g16/8afffaeffff2f3fff98g10/88affffbffffaf8ffffd7fff0",
  "80ffff91fffffffff193ffff9ffff081fff090fff88g11/80fff5c4fff490ffffffbffc8fffffffbff9aff",
  "2faaff2f2ff3ff98f32f2fff8f88fffffffbff99ff1ff9fb0f08f32f08fffffff35f5bf31ff9ff0f18ff9f",
  "88ff8ff8f33f3af31ff9f70f18f32f09f30f08fcffcceffffff8af9aafff2fff3f3ff82f18f82f88faafa8",
  "ab3fbb3dffcfaffffff82f080f2f0c1ffffff93f1b7d7ffdf92f081faf08feaf8aaa3f3a6a2ffc2eeff809",
  "6f490ffffffdfff9bffffffc8ff8afaffaff6fff640ff8f40ffcff8ff8f77g11/1ff9760ff8042ff81ffff",
  "ff51ff93ffffff4fff81f8ff80e8ff8c51ff9560fff040ff8040ffd0cfff88g144/cffccfffffffcff99af",
  "ffffff2f2f2c0f18f4ff88fe8f88a7bfbbbfff888f1ff93ffffff62f081ffffff51f193f9ff9f40f091faf",
  "480eaffaa45f1846fff804fff8062f2b240f0908ffc8affffff8fff8a6ff6effff2f60ff18f0ff08fbff88",
  "e3ffbb39ff999fffff3ffffff4ff4fdffffff1ff593ffff9f0ff085fff4c4ffffff0fff84ffffa24ff18f0",
  "ff0911ff9f1"]

/-- Packed bitset 23 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask23 : Nat := sunMask% [
  "fffccbfffffffffdcbf6f6eff6f6f3fffffff4f4cffcfccbf7fff3fffcc9f5ffd3f4f4cff6f4c1fffffff5",
  "f5d3f5ffdff4f4c1fcfccdfcfcc9f5ffc5fffffff4f5c1f4f4d1f5f5d18ffc8affffff88f98afffffffefe",
  "fe88f98faafaafa8f88abbfbbb9ff888f9ff9b88f88f8af889ffffffddfddff9ff9f88f889f8f888a8f888",
  "cdfdcca8fff8ffffff88ff9888f888g288/9ffd9fffffff99f99f62f2aff2f2ff00f18f00f08fffffff33f",
  "bbf9ff99ff1ff9f22f2af02f08fffffff11f1ff33ffbf0ff08ff8f08fa8f88fffffff20ff8f40f18f00f09",
  "fffffff8ffc8affffff88f98aeafaaffafafa99f99f88f88faafafabbffbb9ff888ffffff88f8888af889f",
  "fffff99f99b99ff9f88f889f8f8f8a8f88889f98ca8ff88ccfffcfffffff8f888g12/88f9cf7bf3fffaf2f",
  "22af3ef0ff0cfa8f8ca3bfbf39ff8cfffffd308ffcg13/19ffd33bfffff8f0c1f8f0c0b9f9d98ff9cc6cff",
  "c4ffffff08f0d008f0c08ffc8fffffff88f98ae2f2afffffff80f18f80f08fa8f88ab3fbb3bffaaaf3ffb3",
  "c4f4c482f081ffffff99f99bf1ff9f80f081f8f080a8f888c5ffc4a0ff80c0f180f0f09080ff80fffdfaff",
  "fffff8f9fafffffff2f3fff0f1fff0f1fffffffff3fbf3fff9f8f1fff3f0f1f0g19/1fffff0f1f1f8f1f0f",
  "afffaf1f1f4f0fff0f2f3f2f0f1f0f0f1f0g12/eeffef62f6aff6f6ffffffffaafeafaafeaf33ffbfbffea",
  "ff3ffbf22f6af22f6affffffff3f7bf33ffbf22f6affaffafaafeafffffff22ffaf62f7af22f6bf33f7bfc",
  "ffceeffffffccfdeef6f6effefeff55f5ff55f5ffecfceeffffffdffcecfffff7ffffff57f5f5ffffff55f",
  "5f755ffff44ffe5fcf4efecfcec45f5e466ffef66f7ef4ff4f4ffffff8ffe8affffff88fb8a6ff2aff2f2f",
  "222f3af00f28fa8fa8af3ffb39ffa8ff3ffb300f28f2ff2a3ffffff11f39f55ffff00f281f8ff80a8fa880",
  "ff384f1ff9162f3af88fa9888fa88affffbffffffb9ffff62g10/20fffff0ffffa8fffbffffffbffff9f1f",
  "ff320fff12ffff1ffffff31fff331fffff0fff1ffffffa8fff921fff531ffff60g10/20fff1g12/88f98bf",
  "3f3bff2fff380f18f80f08fa8f88bb3fbb39ff999ffffbf80f081f2f081ffffff91f193d5ffff8ff081faf",
  "2f3ffffffc5f5c5a8ff89c0f18180f09180f081cfffceffffff88ff8e62ffaff2fff600ffff00ff8fa8ff8",
  "e3fffb7fffffff1fff70fff8402ff85ffffff11ff9711ff9ffffffff8ff84f8ff8f01ff8422ffa6f6ffe60",
  "0ff9422ffa6fffeaaffffffaffbaf6ff2fffffff2affbaf2ff2afaffaaf3ffbb3g10/b3fffaaa2ff2a3fff",
  "fff3ff3b33fffbfaffaabfff2a2effeee6ff7e62fffa26ff3a22ffff23ff3b39ffd9bffffff88f98a62f2a",
  "ff2f2f200f18f00f0ffaafaaa3ffbb3fffffff1ff9300f08002f081ffffff55f5df11ff9f00f081f8f08fa",
  "8f88845f5c4f6ffe640f1800ff090ffffffcffcfeffffffccfdfe66f6effff6f644f5ff44f4cfecfcceg13",
  "/7ffff44f4c446f4f5ffffff55f5d7f5ffdf44f4c5ffffffeefeee45f5c46fffc444f5c444ffd444f4c4af",
  "feaaffffffaafbaa62f2aff2f2f266f7ff22f2affffafa33fbb3bffaaaf3ffb3f2f2a22ff2a3ffffff33f3",
  "f333ffbffffffffaf2a2fafaaag12/73ffb322f2b222f2a28ffc8affffff88f9fa62f2aff2f2f2f0f18f99",
  "f99ff8f8fa3ffbb3bffaaaf9ff9b00f08002f0f1ffffff11f19311ff9f00f081f8f888ecfccf89f98cf0ff",
  "8044f5c400f09044f4c48fffaeffffff8cfbaefffffff6f2f604f3af04f2afacfaae37ffb79ffaacf5ffb7",
  "ffffff26f2a7ffffff15ffb715ffbf04f2a5fcf2a4acfaacf5f3a424ffa444f3f4ffffff26f2a6g157/8f9",
  "8af2faaffffffff0f98ff0f88ff8f88af3fbb3fff8f8ffff93fffffffaf889fffffff1f993f1ff9ff0ff81",
  "f9f991fff888f1f9f4fffffffff980f2fab2fff999g16/8afff2affff2f2fff18g10/88affffbffff8f8ff",
  "ffd7fff080ffff81fffffffff193ffff9ffff081fff080fff88g11/80fff5c4fff090ffffffbffc8ffffff",
  "fbff98f72f2aff2f2ff3ff18f32f2fff8f88fffffffbff88ff1ff9f30f08f32f08fffffff31f19f31ff9f3",
  "0f08ff8f88fb8ff8f33f3af31ff9f70f18f30f09f30f08fcffcceffffff8af98aeff2fff3f3ff82f18f82f",
  "08faaf88ab3fbb39ff8f8ffffff82f080f2f081ffffff93f193d7ffdf82f081faf08faaf888a3f3a6a2ff8",
  "0c2ff8082f090ffffffdfff9bffffffc8ff8af2ffaff6fff640ff8f40ff8ff8ff8f77g11/1ff9340ff8042",
  "ff81ffffff51ff93ffffff4fff81f8ff80e8ff8851ff9560fff040ff8040ff90cfff88g144/cffccffffff",
  "fcff98afffffff2f2f240f18f4ff08fe8f88a73fbb3fff888f1ff93ffffff42f081ffffff51f193f1ff9f4",
  "0f081f8f080eaffaa41f1846fff804fff8062f2b240f0808ffc8affffff8fff8a6ff6effff2f20ff18f0ff",
  "08faff88a3ffbb39ff999fffff3ffffff4ff4f5ffffff1ff193ffff9f0ff081fff4c4ffffff0fff84ffffa",
  "24ff18f0ff0901ff1f1"]

/-- Packed bitset 24 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask24 : Nat := sunMask% [
  "ffffdg11/dg20/dffdg35/ddfffffffdffdffdffdffdffd7fdffddg11/7g456/9g29/5g17/3fffbg16/bbf",
  "5ffbdfffffff9fffff3fffbf5ffbffffffdfffff9fffffff3fffff7fffbf5g171/dg19/bffbffffffffbff",
  "bffbfffdg11/dg13/9fffdfbffffffffbfffffffdbffff9dffbfdg17/dfffffbffffbfffffff9fffbbg18/",
  "ddg10/b3ffffbfffbg13/9bfbf3ffffff9dfbbff3ffffd7fffffffff5bffff9fffffff9fff9fffffff5fff",
  "dbffff3g15/bg15/7fffff9g13/bg17/bg21/5fffff9fbfffdg11/1g11/7fffffdfffff1fbg50/33ffffff",
  "ffbg26/bg10/33ffbfffffffbfffbg13/7fffff77ffffbbg16/dg17/d5ffffdg35/dg11/ddfffffdffffd5",
  "fff7fdg28/dg11/9fffbfffffff9ffb9bg13/7ffffbbfbbffbffbbf3ffbfbg14/b9ffffffbffffff99fb9f",
  "ddffff99fbbbffffd5bfffbbdfffbdfffff3f7fbbfddffffb9fb9bbffffbg24/7ffffffdffffbg28/dg12/",
  "bdffff3dfffffdfff7ffffffbfffff7dfff53dffff7dg28/bffbfbg30/b7fbb3fffbbg11/bffffff3fffff",
  "fbffbbfffffffbffbb3g13/7fff7bbfffbf3fbffffffffbffbbbg12/9fff9g19/bdff9g29/bd1fffd7ffff",
  "ff9dffff15ff9g32/7fff7ddfffdf7ffb7g12/bffbg20/bffbbfbffbbg22/bbf7g11/bffbff3fffbfbffbb",
  "g18/77ffff77ffbf7g12/dffffbffffffdffffbg35/bg17/d7ffff1g12/dfffff5ffff3g23/7dffff1g12/",
  "dg83/ddfffffdffdf75ffdg13/5fffff7fffff75ffdf55g10/bfffbg25/77fffffffbbfffffff77ffb3bff",
  "bbg13/bffbfbffffffbbfbff77g15/7ffffbbg12/73ffb377ffff3ffff7g17/bg18/bbfbdffbfbg23/bbf3",
  "ffff3ffffffbdff9f33ffbff9ffb3fdffdfffffdff9fbbdfffff17fffd775ffff77ffd7dg11/dg23/dg35/",
  "7ffff7g13/5ffff75fff7g11/df5fff77ffffd75g175/bg15/dfffffdfbfffbfffbf3fbfffffbg15/bfbfb",
  "g13/5g21/bf1g13/bf1fffffffffbfbg180/bbg16/bffbg14/3bfbfffffffffdffff75fffffbfbfffdg10/",
  "73ffff3bg10/7fffffbffbg146/dfff9fffffffdg17/dfffdffbfffffbffbf77g20/9fdbffdffffffffbff",
  "bg23/9f53ffbf7fffff53ffffdg155/dg11/dg18/dffffdg35/7ffff5ffffffddfffffdffff5dfff7fffff",
  "7ffffff7ffff77ffff55ffffd7g11/dfffbbffffffbfffbbg12/dg11/bfffbf3fffbfbfffbg13/7g11/9ff",
  "fbfffffff1fffb7fffff5ffffff5ffff5g10/bf5fffff7ffff7"]

/-- Packed bitset 25 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask25 : Nat := sunMask% [
  "g77/dg25/dfffdg11/7g792/bfffffbg35/bg23/dffffdg17/dg43/dg10/b3ffffbg22/7g18/dg10/dg13/",
  "9fff9g17/3g31/7fffff9g53/5g23/9g17/dg58/3g47/3g77/dg41/dg23/dg35/dg42/7g22/bg41/9g10/5",
  "g30/bdfffbg193/7g27/7g143/7g12/37g51/7g72/7g17/3fffffbg23/7ffff7g258/7g17/dg17/55g40/7",
  "7g16/77ffffbg35/77g35/bg10/3g108/dg11/dg17/dg82/7g18/5g23/dfffffffffdfdg191/dfffffdg11",
  "/3g41/5g39/9g11/bg181/bg34/7g17/75g11/dg11/bffff7bg10/7g474/dg45/5g13/dg15/7g11/7fffff",
  "5fffffdg17/bg42/3fffffbg41/3g10/5ffffffdffff5g12/5fffff7fffff"]

/-- Packed bitset 26 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask26 : Nat := sunMask% [
  "g76/ddg19/dffdffffffdg11/7g532/dg35/9g17/bg205/bfffffbfffdg25/9fffffbg23/dffffdg17/dg5",
  "5/bffffbg29/9g11/d7fffffffff5bffffdfffffffbfffdg12/bffff7g31/7fffff9g53/5g23/1g17/dfff",
  "ff1g52/3g47/37g76/dg41/dg11/dg11/dg35/dg15/bg26/7ffffffffbfffffbbg36/dg11/dg21/bffffff",
  "bffffffddffffbdffbffffffbg36/bg41/bfffffbg17/bg84/7fff7g23/7g37/7fff7g64/bg31/7ffff7ff",
  "ffffbfffff37ffbg47/b7g42/bg29/7g11/bfffff3fffffbg118/dfffffdg12/dg35/dg108/dffdf77ffdg",
  "13/5g17/55g14/bg25/77g16/77ffb7bfffbg25/bfffff77g15/7g19/bffbfffffff3ffff7g40/dg56/dg1",
  "4/dffdg14/dffdffffffffdg73/7ffff7g13/5fffff7g15/dfdfff7fffffdfdg191/dg11/bfffbf3g41/5g",
  "39/9g193/bg16/bg35/7dg22/7ffffffbg10/7g474/dg45/5g13/dffffdg10/7g11/7fffffddg65/3g35/9",
  "g11/3g10/dffffff5ffff5g18/7fffff"]

/-- Packed bitset 27 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask27 : Nat := sunMask% [
  "g76/ddg19/dffffffffddg11/7g532/dg35/9g223/bfffffbg59/dffffdg17/dg102/d7fffffffff5fffff",
  "dg19/7fffffffff7g192/3fffffffffbg37/37g35/7g40/d5ffffdg35/dg23/d5g34/dg15/bg26/7ffffff",
  "ffbfffffbbg29/bg36/dfffbdfffffff7ffbfddffffbdfffffffffbg24/7ffffffdffffbg72/dfff5fffff",
  "ffdg64/b7ffb7ffffbg18/3g18/bg18/7fff7g22/bg41/9g31/dfffdg50/7fff7g10/b7g42/bg29/7g23/b",
  "g29/7ffff7g12/dffffbg65/dfffffdg48/dffff1g12/dg95/77g16/dg12/5ffdg43/77g16/77fff3bg17/",
  "bffffbg29/7g18/73fff377ffff3ffff7g40/dg65/dfffffdffffffdg10/dg11/dfdg35/dg35/7ffff7g35",
  "/dfdfff7ffffff75g191/dfffffdfffffbfffbg67/1g15/1g210/bg42/bg34/7fffffbg149/dg29/dfffdg",
  "37/dbffdg35/9fd7ffbfffffff53ffffdg155/dg30/dffffdg35/7g23/5g35/7g11/dg29/dg17/3fffbg19",
  "/7g23/1g17/dffff5g10/bfffffff7ffff7"]

/-- Packed bitset 28 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask28 : Nat := sunMask% [
  "g77/dg23/7fdfffdg11/7g504/7g23/7g23/7ffbg20/7g11/7g194/bffffffffbffbg47/bfffffffdfffff",
  "fdffbfdg17/dg18/dg24/dg11/7g46/dg10/5g13/dfffdfffffff7fffdfffff7g15/bg15/7fffff9g13/bg",
  "47/bg15/1g17/dfffffffbg50/3bg46/3g35/7fffffbbg16/dg17/dg41/dg23/dffff7g30/dg23/9ffbfbg",
  "31/bg27/bg29/dg17/bfffbffffffffb9fbg158/bffffbg30/b7g27/3g18/bffff3g13/7fff7fffffffbg2",
  "8/dg24/dg94/ddfffdfffff7g12/bg26/bg32/7g23/bffbg20/7ffffffffbg254/7g17/dg12/dffff57g10",
  "/bg29/77g16/77fff7bffbg69/bg10/3ffff7g17/bg19/bfbg37/bg23/bfdg11/9fbfdg13/dg22/dg59/7f",
  "fff7g18/7ffff7g13/dfff7fffffdfdg191/dfffffdg11/bg23/bfffbg53/9g193/bg19/bg14/3g26/bg20",
  "/3g11/7g167/dg17/dffffffbg10/77g22/dbg46/7ffffffbg172/dg18/dg40/7ffff5g18/5ffff7fffff7",
  "g11/77ffffdfffffd7g23/bffffbg12/dg17/3fffffbg17/7g23/1ffff7fffff5ffffffdffff5g12/5ffff",
  "f7fffff"]

/-- Packed bitset 29 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask29 : Nat := sunMask% [
  "g59/dg37/5ffffffffddfffffff7fff7fffffff5ffd5g11/5g436/9g26/7ffdg32/bfffffbg17/3ffbg17/",
  "9g14/7fffffbffdg199/bfffffbfffeg47/efbffffddffffdg17/ceffff4g30/dg18/bfff7ffffbg37/d7f",
  "fffffff95bfff9g20/3ffbfbffff5g190/ef3fffffbfffag17/eg13/77ffff37g34/b7ffbfffffffcfffeg",
  "25/d5g10/effffeffffffdfffedg31/dffff45ffffffffefefffedfffff7fffffff7ffffdffffdffffffdg",
  "30/7g15/affffffbg11/75ffffag23/47g16/dffffdffffff7fffff9dffffadfffceffffbg24/6g11/abg2",
  "3/bfffbag17/7bfffffbg10/affffffbfff7fffffffbg46/cfffcfffffffabffabb3ffb3ffffbffffffff5",
  "fffbfbffebg12/dfffff8g10/7ffffffd5ffd7g12/89fffbefffag43/bfffbeg24/afffeg13/57ffdg17/8",
  "g14/7fff7g10/a7ffffeeg36/afffbg24/befffeg13/7fffbfbg11/efffeg13/7ffff3g42/dg40/9g18/5g",
  "17/eg35/cg41/eg48/dffdf55g16/dfffdg11/dg13/efffaeg24/6g17/3ffff3bfffeeg11/befffebg28/a",
  "6ffffbg13/7fffb32fffba2ffff6g48/7ffff7ffffeeffffff7fffffeg24/dffffffffceffffcfffffddff",
  "ffff75ffdfe5ffde7fffcecfffeeg25/5ffeg37/efffeg13/55fffff7fffffffffeffffedfdfff7ffffff5",
  "5g191/dffdffffffffbffaag11/cg31/5ffdffdg17/1fff5g10/91g10/9dg34/eg11/ebg29/bg34/eg24/a",
  "g36/7g23/bg35/7dfffffdg34/3fffff39g34/cg11/abfffff3ffffdg12/3fffffbg16/d7g16/effffffbg",
  "16/97g14/bg25/efffeg37/ebffeg19/efffffffffbfefffaff7ffbfffffff73ffff63ffffeg149/eg30/d",
  "g10/effffffbg22/ebg17/9ffff6g18/dg16/7bg10/cffffag24/eg17/3g10/dg36/0g17/dffff5g18/7ff",
  "ff5"]

/-- Packed bitset 30 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask30 : Nat := sunMask% [
  "g97/7g17/7fff7g550/bg17/bg368/bffffffffbg38/7ffffffffb7bfffbg30/7g192/3fffffffffbg37/3",
  "7g77/7g65/7g77/7g15/bg101/bg36/bg65/bg84/7fff7g61/7fff7g96/bg18/7g50/b7g42/bg47/7fffff",
  "bg287/77g50/bg25/7g17/3ffff7bg51/b7g22/bf7fffff3ffff7g175/7g59/7fffff7g21/7g211/bfffbg",
  "43/7g23/3g15/bg186/7g23/bg35/7g41/7fffffbbg221/bg32/bfffffbff7ffbffffffffbg233/bg17/bf",
  "fff7g35/7g59/3g47/3g22/7g18/7fffff"]

/-- Packed bitset 31 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask31 : Nat := sunMask% [
  "g97/7g482/bg62/bg23/bffbg38/bg260/eg30/eg342/3g41/7fffff3g39/bg11/eg37/eg15/eg47/efeff",
  "feg78/affffffbg12/7g28/eg77/eg11/bg47/7g17/eg84/7g17/7g28/eg35/efffffefffeg73/bg69/eff",
  "ffffeg36/ag47/7fffffbg29/7ffffbg120/eg77/eg54/7g50/aeg24/eg17/3fffffbfffeeg46/aeg18/7f",
  "ffbfefffbe2ffffeg48/7g57/eeffffeg13/7g10/e7fffefffffeeg84/77g15/effffeg218/bfffag11/eg",
  "31/7g164/eg24/ag60/bg35/7g83/eg11/affffff3g17/3fffffbg17/7g160/eg17/7fffffefffffeg240/",
  "bg41/bg15/eg24/eg17/3g47/2g47/"]

/-- Packed bitset 32 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask32 : Nat := sunMask% [
  "g97/7g551/bg17/bg41/bg395/7g35/7g202/3g47/3g89/eg53/7g11/eg82/ag19/7g106/eg11/bbg23/bf",
  "ffbbg17/7bfffffbg10/eg18/bg58/abffbbb3ffbbffffbffffffff7fffbfbg22/ag35/abffffefffag73/",
  "bg39/eg29/afffffeeg36/ag28/bg18/7fffffbg29/7ffffbg83/bg18/7g17/eg77/eg54/7g50/aeg24/eg",
  "17/7g10/eg17/bg28/aeg18/7fffbbefffbf7ffffeg48/7fffffffffeeg46/eeffffeg13/7g11/7fffefff",
  "ffeeg84/77g15/effffeg218/bffbag11/eg31/7g38/bg11/bg78/bg34/eg121/7g41/3fffff7g257/efff",
  "eg13/7fffff67ffffeg198/bg83/bg15/eg42/3g47/2g47/"]

/-- Packed bitset 33 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask33 : Nat := sunMask% [
  "g97/7g17/7g587/7fffffbg395/7g35/7g202/3fffffffffbg37/37g34/b7ffbg103/7g94/bg101/bg36/b",
  "bg53/bg17/bg11/bg58/bbffbbb3ffbbffffbg14/bfffbg18/bg18/7g16/bbfffbffffbg43/bfffbg25/bg",
  "54/7g14/bg43/bg53/bg29/7ffffbg252/77g50/bg43/7ffffbg23/bg28/bg19/7fffbb7fffbb7g53/7g17",
  "/7g59/7g11/7g131/77g203/bfffbg67/3g15/bg210/bg77/3fffffbbg263/7ffbfffffff7fffff77g203/",
  "bg23/bg59/bg58/3g47/3g47/"]

/-- Packed bitset 34 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask34 : Nat := sunMask% [
  "ffffeg14/7fffff7g32/eg38/7ffffffffefffffeff7g11/7ffeg18/bffffffbg17/ag11/abfffabffffbf",
  "ffffefffffffbfffffbfffbg30/effffeg18/abg298/bg11/bg12/bffff23g41/bg22/7g11/eg18/7ffff3",
  "3g14/eg11/eeffffeffffffefbg17/bfffbffffeeg11/bg35/afffffffbg15/eg173/ef7ffeffffffff7g2",
  "7/efffffff7g29/7ffffffffeeefffeg20/7g170/efffffeg25/3g47/3g41/3fffffeg11/effffef7g11/7",
  "g10/effffeg48/77g10/efffffeffffefffffff7ffffeg28/bfffffff7fffef7g11/bfffeg29/bg55/bg10",
  "/affffbg25/3g10/bbfffbg19/bfffbbffffbg19/3g10/efffffe3g22/bbg16/afffeff7fffff3fffbf3ff",
  "efffffffabfffbb3fffbg13/7fffbfbfffbg18/ag10/bffffffe7g16/abffffebffeg23/eg19/bbffffbg2",
  "3/bbg38/eg14/7ffef27fffffbffefffffeaffffffafffeg25/efffffbg22/bg24/bg15/eeeffffeg11/bf",
  "fffff3g17/eg16/a3g11/effffabffffbg17/bbg35/effffeg18/ag11/effffeffffffeffffff7ffffffff",
  "fef7g10/eg53/77g10/efffffe7g11/7fffeg12/efffeaffffffefffeeg11/b6g16/a7ffffbfffffeg17/b",
  "g28/eag23/befffff7fffeeg12/affffbg11/ag18/3ffffbffffeeg17/bg28/eaffffefaffffeg10/ee2ff",
  "fff7fffefefffeeg10/eeg11/effffefffffffefffff7fffffffffeeg36/6g10/effffeefffffefffffff7",
  "g176/eef7ffeg20/bfffag11/eg37/7fffffffffbfffffff3g14/eg29/eag11/bffffeg12/bg23/bfffffb",
  "g34/eg17/eeg24/bg17/3g12/bg83/7ffff33ffff3bg160/effffafffffff7fffe77ffeg31/77fffbg24/e",
  "g10/eefffeef7g11/7ffea67ffffefffeeg175/bg11/bfffffbg23/bg59/bg22/bffffbffffeffffffefff",
  "feg13/3ffffbg42/2g17/bg15/efffffff7fffff"]

/-- Packed bitset 35 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask35 : Nat := sunMask% [
  "g97/7g509/7g41/bg53/7fffffbg395/7ffffffffeeeg24/7g202/3g47/3g47/eg30/7g10/effffeg48/77",
  "g10/eg18/7g47/7g11/bfffeg29/bg55/bg10/effffbg36/bbg27/bbg24/bg10/efffffebg70/abfffbbbf",
  "ffbg17/bfbfffbg18/ag18/7g16/abffffffffeg43/bfffffbg23/bg39/eg14/7ffff27ffffffffefffffe",
  "g37/eg28/bg24/bg17/eg16/bg83/bbg35/eg35/eg41/eg53/77g16/eg12/7g21/eg24/7g17/7ffffbffff",
  "feg17/bg29/eg23/bg11/eg48/7fffffffffeeg46/eeffffefeffffeg12/6fffffffffefffffeeg28/eg77",
  "/effffffefffffff7g203/bfffag11/eg37/7g17/3g75/bg29/bg34/eg61/7g101/33fffffbg178/77ffeg",
  "73/efffeff7g16/67g203/bg23/bg59/bg44/eg13/3g47/2g47/"]

/-- Packed bitset 36 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask36 : Nat := sunMask% [
  "g19/7g77/7g551/bg377/7g47/7g38/eeffffeg20/7g202/3g47/3g66/7g76/7g90/bfffeg29/bg108/bbg",
  "23/bfffbbg24/bg65/7g22/bbfffbb3fffbg13/7fffbfbg22/bg35/bbffffffffeg23/eg19/bfffffbg23/",
  "bg39/eg29/effffffbg65/bg24/bg34/bg83/bbg167/77g50/eag47/bg23/bg28/eeg23/bg11/eg148/eeg",
  "106/eeg196/eg20/bfffag49/7g93/bg29/bg34/eg163/3fffff7g281/7g321/eg25/3g47/3g47/"]

/-- Packed bitset 37 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask37 : Nat := sunMask% [
  "g127/7g521/bg22/7g30/7g20/eg17/eg30/bg53/ag202/eg83/eeffffeg223/3g47/3g143/7g30/7g59/b",
  "fffeg29/bg66/bg41/bbfffbg24/bffffbg19/3g17/3g23/bg46/bbffffbbfffbg19/bfffbg18/bg10/bff",
  "fffff7g23/bffeg23/eg19/bg29/bg39/eg14/7g14/effffffbg42/bg82/bg59/ag23/bbg40/eg35/eg109",
  "/7g76/7g93/eeg148/eg102/effffeeg196/eg20/bfffag59/bfffffff3g75/bg64/eg74/bg315/bg35/ef",
  "ffffeg17/bg322/eg25/3g47/3g47/"]

/-- Packed bitset 38 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask38 : Nat := sunMask% [
  "g25/7g71/7g503/bfffff7g41/bg53/7g20/eg44/bffffffffeg335/eeg228/3g47/3g64/eg13/7g15/eg4",
  "8/77g21/efffffff7g33/bfffffff7fffff7g11/bfffeg29/bg66/bffffbg36/bbg23/bffffbffffbg19/b",
  "g17/bg53/3fffbg18/bffffbg17/bfbfffbg18/bg10/bfffffff7g23/bffeg43/bfffffbg23/bg39/eg14/",
  "7ffeg11/effffffbffffffbg83/bg34/bg41/a7g17/bffffbg17/bbg40/eg35/eg23/ef7g95/7g21/eg11/",
  "eg12/7g16/e7g10/eg83/eg48/7g99/eg12/eg11/eg66/7g10/effffeefffffeg211/bfffag11/eg37/7ff",
  "fffffffbfffffff3g14/eg30/eg11/bg17/bg23/bfffffbg34/eg43/bg17/7g12/bg95/bg178/7g40/bg35",
  "/effffeg17/eag10/eeg300/bffffbg11/eg18/3ffffbg42/3g47/"]

/-- Packed bitset 39 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask39 : Nat := sunMask% [
  "fffddbg10/dbg11/3g13/dffdbfffff3fffdf9fffffffffddfffffd1g19/dffd5fffdddfdfdf9fdfff7g13",
  "/dfffffdfdf5g15/9dbg13/dfbffbfffffb9f9dbbffbfb9ffbdg14/bffdg19/99fff9fffdfdfff9d9fffff",
  "fb9fffbffffffb9ffd9f9f9ddg288/dffdffffffffdffddffffffff3fbff55f9ffd5ffdfffffff77g22/5b",
  "ffdg19/5ffffffffddff9f9dg13/57ffdf51g26/dg19/9dffdfffffffbbffffdfffdfffffff9ffddfffffd",
  "g19/dfffdffffdffb9fddf99g10/ddg11/9fddg13/bffbg11/bfbfffbff9ffbffbffbffbffbg56/bffbf99",
  "ffbfdfffffdffffff9ffff9ffffffdfffdfffffffdffddg13/dfffdfddffdffffdfff7g16/dfffd5g24/d7",
  "ffdffffdd5fdfffdfffffffdfffdd5fdd5f5fff7fffff5g169/7g22/3fffffbg17/7g23/33g10/bbg11/bf",
  "fff7bffff33fffffbffffdffdffffffffdffdg14/55fdffdffffffdfdg26/5ffff5g18/55fff5fffdg14/7",
  "g11/dffff5g21/bdbfffffff3fbf7f7fbfff5fbdffbfbdbfffffffffbg12/dffffffbg31/9ffd9fffbfff9",
  "fffbf3fbfff9fbddf9fbfdbffffbg31/dffffb9g15/dffffffbffff1g25/9fff1g12/b9fff539ffff7g29/",
  "dfffdffffffff7fff3fff9dfffffdfffffffbffbfbfffbfbffffff9ffdf1fbffd1g18/bffff3g12/d5fff7",
  "bbfffbf3fdd393fbd1f9f9fdg12/dfffdffffffff7fff777ffffd5ffdfbfffdffffff7g12/1ffff59g47/7",
  "ffffff7ffff15fff5f7fff7g12/bffbg13/bffffffbffbffbffbg25/b7g23/bg22/73ffffb7ffbf3fffff3",
  "fffbf79fffdbffffff9fffdbg11/35g17/bffffbg12/9ffff1bfffd9g18/1fffd1ffffdffffff9g12/dfff",
  "d1ffffd1ffffffdffdg11/dg15/5fdg11/ddg19/5ffdff5g23/77g16/ddffff7fffff75fddg13/bg24/3fb",
  "f37fffffb7g10/3ffff3bffbfbg12/bffff3g29/7fbfbfbg12/73fff333fbf3f3fff7g12/bffbfbg11/7ff",
  "fdffbffbffffffff3ffbf3bffbfbffffff3fffff7ffff3g23/3fffdfffffdffbffbfdfffffdfffdf73ffbf",
  "bfffffddg11/dg12/7fff7ffffffd5fffffdfffff7fff7g18/7ffff7g18/75fff5fffffffdfffffdfff57f",
  "fffd55fff5g171/bg15/dfbfff5fbfff9fbfbfffffffffbf9g13/bfff9g19/7fff7fffff5fffbfff1g15/3",
  "fbfbfbfffbfdg148/dg10/dfffffffff3ffff7ffdffb7fffffffddfffffffbffddg13/3g24/3ffdfffffff",
  "f9ffdfbfffff3bfffffbffff33fffffffddg145/dg11/dg17/75ffdfd5ffdfffffff77g16/7fffffdbffdg",
  "29/dfffffdfd3ffff7fffff51ffdf51ffdfffffdg145/dffdffffffffdg17/d5fdffdffffffffdff7g23/7",
  "g23/55g17/7ffff7g11/77g13/dffffffffbffffbfffffffffbf7fff9g14/3ffbf7bff9f9g12/7ffffdg18",
  "/3ffff5fffdf5g11/5fffffbffffff7ffff5fff9f5"]

/-- Packed bitset 40 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask40 : Nat := sunMask% [
  "g16/dg26/dffdffffff7g16/dfffffd7g19/dffd7g17/7g39/bdbg25/dffdfbffbfb9g18/bffdg19/9bfff",
  "bfffffdfffbdbffffffb9fffbffffffb9fff9g306/dfffdg13/5g17/7g23/7fffdg19/5g14/bdg13/7ffff",
  "f5g194/bffffffffbffbg56/bffbf99ffbfdg17/9g18/dg24/dg11/7g46/d7fffffffff5g13/dfffdfffff",
  "ff5g202/3g47/33g28/7fffff3bfffffbg16/dg17/dg41/dffff5g18/dffff7g30/dg26/bdbg25/bffdg23",
  "/dffffffbg35/bfffffffdfffbf7fbfff9fbfff9fbg194/bffbfffffbg19/3g18/bffff3g13/7fff7bbfff",
  "bf3ffffbbfbfbfffbg14/dfffdg20/5ffdfbfffdg19/dffffdg55/7ffff15fffdf7g16/bffbg23/bffbffb",
  "g50/bg23/7fffff7ffbf7g202/dg19/dfffff5g23/77g16/dfffff7fffff75ffdg66/3fffbg19/3g35/bg1",
  "3/3fff3fffffff3g16/bffffbg21/bg32/7ffff3g23/3g12/bffbfdfffffdfffff73ffbfbg18/dg24/5g34",
  "/7ffff7g18/75g17/dfff7fffffd75fff5g171/bg15/dfffff5fbfffbfbfbfffffffffbg15/bfff9g29/5g",
  "23/3fbfbfbfffbg183/7g20/dg13/3g24/bg14/dfbfffff3g11/3bg166/dg24/7g10/77g22/dbffdg35/df",
  "f3ffff7fffff73g172/dg59/7g23/5dg22/7g11/7g23/bffffbg30/3fffffbg17/7g23/3ffff7fffff7g11",
  "/7fffffbffffff7g11/"]

/-- Packed bitset 41 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask41 : Nat := sunMask% [
  "g16/dg26/dffdg29/dg20/dffffffffdg26/dg843/9fffffdg17/dg22/dg19/dfffdg55/d7ffffffffd5ff",
  "fffdg19/5fffffffff7g192/3fffffbg41/37g34/37g10/dg29/d5ffffdg35/5g23/57g34/dg28/bg13/7g",
  "11/bg33/bg49/7fffff9fffffdfffffffffbg31/dffffbbg15/dg37/bg16/b9fff5g40/dg17/dg13/bffff",
  "bg12/dffffffbffd1g18/bg17/d5fff7g12/9bfffbg22/dg23/dfbfffdg25/9g54/7ffff37g22/bg83/bg2",
  "9/7ffff3fffffbg18/bg17/5g17/bffffbg17/dbffffdg48/dffff1fffffdffffffdg45/dg19/dfffff5g2",
  "3/77g16/dg11/75ffdg43/7g17/7ffff3g23/bg29/7g18/73fff377fffbfffff7g17/bg36/bg11/7fffff7",
  "ffff3g36/bffffdg11/73ffffbffffffdg35/ddfffffdg28/7ffff7g18/7g18/dfff5ffffff55g191/dfff",
  "ffdfffffbfffbg11/dg47/7fffffff1g15/3g186/7g23/bg42/bg34/3bg154/dg30/dffdfddg10/77g16/7",
  "fffffdfffdg35/dfd7g10/55ffffddg154/dg30/dffffdg35/7g23/5g35/7g23/bffffbg30/3g10/dg12/7",
  "ffffdg18/3g22/5g12/7ffffdfffff7"]

/-- Packed bitset 42 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask42 : Nat := sunMask% [
  "g159/bfbg25/bfbfbbffbfbfffbg15/bg22/bbfffbg355/bfbff77g17/7g23/bg22/7g30/7g65/bg65/bg5",
  "08/3g47/3bg77/7g64/77g61/bfbfffffff7g17/bfbg31/bg49/7fbg11/bffbffffbg36/bbg53/bg16/bbg",
  "53/7fffbg18/bffbfbfffbg13/bfbfffbg18/bffffbg13/7g11/7g11/bfbg44/bg29/bg54/7g28/bffbg80",
  "/bg32/bfbfffffffffbg31/b7g17/bffffbg17/bbg23/bffffbg29/bg43/7g64/77g29/7g46/7g17/7ffff",
  "bg23/bg49/3fffbg24/bffbfbg33/bfbfffbg19/bg23/bg12/bffbg122/7g30/7g203/bfffbg49/7g17/3g",
  "202/7g66/bg220/7g17/7g395/bffffbfffffffffbg20/3ffbg44/3g44/bff"]

/-- Packed bitset 43 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask43 : Nat := sunMask% [
  "fffdg39/dg53/dfffffffdfffdfdfffdg17/dfffffdfdg17/9fbg25/9f9dbbffbfb9g18/bffdg19/9bfff9",
  "fffdfdfff9d9g18/b9ffd9f9f9dg289/dffdg11/dg14/5ffdg14/7g23/7g23/5ffffffffdfffffbg14/5ff",
  "fff5g51/dg13/dfffdfffffffbg29/dg11/b9fdff99g10/dg12/dfddg13/bg32/bffbffbg56/bffbf9bffb",
  "fdg12/9ffffdffffffdg14/dg80/dg10/dg18/dffdfdg204/3fffffbg41/33g11/bg16/7fffffbbfffffbf",
  "fffdffdg26/55fdfffffffffdfdg26/5ffffdg18/57fffdfffdg26/dg26/bfbg21/bdffbffdg10/bg19/bg",
  "34/d9g13/3fbfff9fbddfdfbg205/bffffffbffffffbfffbg18/bffffbg13/7g11/3fffbbbfffbg37/7fff",
  "fffffdfffffdg80/7fffff5fffff7g16/bffbg23/bg56/bg29/7ffbfbfffffffffbg320/7g17/7ffffffff",
  "bfbg17/bg31/bfffbg13/3fffb73fbfbf3g16/bffffbg21/bg14/bffbfbffffffbfffff7ffffbg23/bfffd",
  "fffffdffbffbfdfffffffffdff3ffffbg78/7g23/75g11/dfffffdg10/55fffdg171/bg23/bfffbfbg27/b",
  "g41/1g17/bfbfffffbg150/dg10/dg29/dffffffffbffddg38/3g14/dg19/33ffffffffdg145/dg29/7fff",
  "dfffffdfffffff7g23/dfffdg35/dfdg11/7g15/dg145/dg29/d7g40/7g23/5g35/7g28/bg30/3ffbffbff",
  "bfbg12/7g23/3g35/7ffffffffbff"]

/-- Packed bitset 44 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask44 : Nat := sunMask% [
  "2f60fff540fff1f1ffffffff0140g14/8b40ff0948ff014fffffffff89cfff11ffff89ccfffffffff9cfff",
  "0141ffff40ff4940ff1140ffffffff5554ff09f0fff9d8ff89d8c8fdc8f8a9f9f8fffffffdcdce89c8c8ff",
  "ffff89f9d88bc8c98fc8c8fffffff9cffff9ffc989ccc8fffffffdcfccc9c8e88fc8ff8fe9c899f8d8ffff",
  "ff89d8cc99e8f8fdc8c8016468f554fca94ff8ffffff01444f014648ffffff8144d8f1fc49454f4cffffff",
  "89cfff91ff4889ccc8ffffffc9cff801f46c0f44480946488dfcfcffffff11555f0166c8ffffff05f8f8f7",
  "62fab541f8ffffff4f40c805404cffffff8f40d82d48c9f55148g12/15ff48afeefaffffffcdcfca45444c",
  "0f4f680d40482540f8g19/5606809f84ff568ffe55dfffffffff1584f135f4fffffff8148ff454f4fa9c8c",
  "g13/11ff4f8fc8cfffffffebffef4f494fff484f094a4g13/455c4f0169cff1f95f23666af564ffa145fcf",
  "fffff45444c014448ffffff8144f9a36e6babeeeaffffff8fcfc899ffc889ccd8ffffffc9cfc845444c0f4",
  "44819f5f9014459ffffff8fdcca4164c8f5c448g152/62faaf41f8ffffff0f40482f626g13/0f484f2f404",
  "affffff8fcfc85fff4c8fc8d8ffffffcfffc80f40480f404a8fcac8g12/0f50480ff1c9ff4f49g144/01f0",
  "f8f560f8f161fcffffff016068016468ffffff91f4f82f6a6b416178fffffff9ffff55ff6c8bf8e8g12/19",
  "71790f60f80b60e889e8f8ffffff0170e90160e8f56069cf604cf54ffca1fffcffffff1f515d01405cffff",
  "ff81c0dcffffff21404cg12/11ffcc99d9dg13/43404c0f404c09404c89c8dcffffff01504c0f60ecff426",
  "cf14048fdc8f8f9c9f9fffffff14848f54049fffffff148dcfffffff1c048ffffffffcfc8ffff48ffd9f9f",
  "ffffffdcfc8f76f4cffffffff4f49g13/1515ff160c8f5c0f8a16068f540fca141f8g13/14049ffffffa1f",
  "0d8a14849e5444cffffffa9cffcbfffc9abeaeaffffffe9cfcab1d159ff404faf406fa36afaffffffaf505",
  "8f9efc8f14348fffffffdf0f9g12/11f1590ff049g12/11f95921f049ffffff99ffd911ff4989f8c9fffff",
  "ffdffcd23f26b2ff849ffffff01f55bffffff01f04981f0c9f1f049fffffff540ffa141ffffffff09405f6",
  "3404fffffff8940df014f4ff5404fffffff9fdfdf99ffff89d8cg19/0f404f0940cf11405fffffff115f4f",
  "0162dff1c04f1f715fff71f9bf71ffffffff1f715f1f715fffffffdf77dd1f79f91f7159ffffff9fffdg10",
  "/bd9g11/b9ff9d9ffffff1f71595f755dffffff3ff37b1f71d9ff7159ffffffff48ffaf69f8ffffff0f40f",
  "80f41f8ffffff8f60f80f4ff98fc8f8ffffff8ffff81ffff88fc9f8ffffffdfdff98f40f80fc4f80f40f84",
  "f44fcffffff0f50f80f60f8ffc0f8074458f544f8adc5f9ffffff054448054448ffffff8f4cd8054c49g13",
  "/defc915ff59cfccc8fffffffdcfcc0544481ff5fb0d4448355559fffffff554484564ccf54f487766fef7",
  "66fef767feg12/7766feg12/7f6eff7f66feg20/eefeffffffffeffe7f66fe7f66fefff7fe7766feffffff",
  "77f6fe7776feff66fe8fc8f8ffc8f8afc9f8g12/9fc8f8ffffffcfccfc8fc8f9afe8f8ffffff8fcfffbfff",
  "f88fc8f8ffffffefeffaffc8f88fc9f8cfccfc9fd9f9ffffff8fd8f88feff8ffc8ff05444ff544f8fdcdf8",
  "ffffff05444885444fffffffc564f8054c490f5fccffffff8dcfc815ff488dcccaffffffcdcfcf05444c1f",
  "44580df448fd4458ffffff0554480574caf5444811555ff575ffb151ffffffff15595f33737ffffffffbd9",
  "ffffffff11515fffffff9ddfdfffffff99d9dfffffffd9dfdf55555f1fd15f19515f31515g14/373ffff51",
  "5g13/ab63faffffff6b626a27626affffffa362faffffff236f6affffffefefee33ff6aebeaeaffffffeff",
  "fee23f26e3f737bffffff2362faffffff23736f2362eaf3737bff6a6affe2faff63feffffffff626bff6a6",
  "affffffff72fbff6a6g17/eaffff6afffaebffffffffefeaff6f6affffffff626ag14/7feeffeaeaff626a",
  "f1d559f544f8a15dffffffff2f44683144f8ffffffe9ccd8215c49f14448ffffffa9cfc87fff4ca9ecc8ff",
  "fffff9cfc82144c82f4c482fe66a2b667affffff2154482166eff15759g144/4f5048ff62faafc9f8fffff",
  "f0f40487f5d5dg12/4f4c4f8f414fffffff8fcfec1fff4cafffeaffffffcfcfcc8fc0480f50f88f40480ff",
  "058ffffff4f544c1f71d9ff60c8f1f04cfffffff1f1f8ffffff23ff6ea1f04fffffffa1f4f82ff84f21f04",
  "9ffffffb9ffc875ff4cabfaeaffffffe9fff821f04c2ff058ffffff21f058ffffff69f04833f3fbf1f45f4",
  "5e6fcf5f0f8afe1f8ffffff0fe05801e158ffffffabe2fa89fcf901e05cffffff89efd83fff5889e8d8fff",
  "fffc9effa05e458g12/01e4d8g12/27e6faf1f559fffffffdf2f8a143f8ffffff27626aff4248g12/2f4ac",
  "9a1424afffffffbcfc831ffc8abcaccffffffe9cfca2ff2692f424829fa58315359ffffff2152482162f8f",
  "142f8"]

/-- Packed bitset 45 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask45 : Nat := sunMask% [
  "f40fff540ffb1f1ffffffff0140g14/8140ff0148ff014fffffffff89cfff11ffff89c8fffffffff9cfff0",
  "140ffff40ff0940ff0140ffffffff4554ff0160fff9c8ff89c8c8fdc8f8a9f9f8fffffffdcccc89c8c8fff",
  "fff89f8d889c8c98fc8c8fffffff9cffff9ffc889c8c8fffffffdcfcc89c8c88fc8ff8fc8c889f8d8fffff",
  "f89d8c889e8f8f9c8c8014448f544fca14ff8ffffff01444f014448ffffff8144d8f1fc49454f4cffffff8",
  "9cfff11ff4889ccc8ffffffc9cff801f4480f444809444889fcf8ffffff11555f0164c8ffffff05f0f8f76",
  "2faa541f8ffffff0f4048054048ffffff8f40d8054849f54048g12/15ff48afeaeaffffffcdcfc845444c0",
  "f4f480d40480540f8g19/5404801f84ff548ffe54dfffffffff1484f014f4fffffff8148ff454f4f89c8cg",
  "13/11ff4f8fc8cfffffffebffef0f484fff484f09484g13/455c4f0168cff1f95f23666af544ffa145f8ff",
  "ffff45444c014448ffffff8144f8236e6babeeeaffffff8fcfc899ffc889ccc8ffffffc9cfc845444c0f44",
  "4819f5f9014458ffffff8fdcc80164c8f14448g152/62faaf41f8ffffff0f40482f626g13/0f484f0f4048",
  "ffffff8fcfc85fff4c8fc8c8ffffffcfffc80f40480f40488fc8c8g12/0f50480ff0c9ff4f49g144/01f0f",
  "8f560f8f161f8ffffff016068016068ffffff81f0f82f6a6b016068fffffff9ffff55ff6c89f8e8g12/117",
  "1790f60f809606889e8f8ffffff0170690160e8f160690f404cf54ffca1fffcffffff1f515d01404cfffff",
  "f8140dcffffff01404cg12/11ff4c99d9ddg12/01404c0f404c09404c89c8dcffffff01504c0f60ccff404",
  "cf14048fdc8f8f9c9f8fffffff14048f14048fffffff140d8fffffff14048ffffffffcfc8ffff48ffd9d9f",
  "ffffff9cfc8f54f4cffffffff4f48g13/1515ff160c8f140f8a14048f540f8a141f8g13/14048ffffffa1f",
  "0d8a14849e5444cffffffa9cff8bfffc8abeaeaffffffe9cfc8b15159ff404faf404fa362faffffffaf504",
  "8f9efc8f14048fffffff5f0f9g12/11f1590ff049g12/11f95901f049ffffff99ffd911ff4989f8c9fffff",
  "ffdffcd23f26b0ff049ffffff01f059ffffff01f04901f0c9f1f049fffffff540ffa141ffffffff01404f0",
  "1404fffffff8140df014f4ff1404fffffff9fdfdf99ffff89c8cg19/0f404f09404f01405fffffff015f4f",
  "0160cff1404f1f715fff71f9bf71ffffffff1f715f1f7159ffffffdf75dd1f79f91f7159ffffff9fffdg10",
  "/9d9g11/b9ff9d9ffffff1f71595f755dffffff3ff37b1f71d9ff7159ffffffff40ffaf41f8ffffff0f40f",
  "80f40f8ffffff8f40f80f4ff98fc8f8ffffff8ffff81ffff88fc8f8ffffffdfdff90f40f80f40f80f40f84",
  "f44fcffffff0f50f80f60f8ff40f8054448f544f8a545f8ffffff054448054448ffffff8f44d8054c49g13",
  "/dcfc815ff598dccc8fffffffdcfcc0544481ff5f90d4448155559fffffff554484564ccf54f487766fef7",
  "66fef767feg12/7766feg12/7f6eff7f66feg20/eefeffffffffeffe7f66fe7f66fefff6fe7766feffffff",
  "77f6fe7766feff66fe8fc8f8ffc8f8afc9f8g12/8fc8f8ffffffcfccfc8fc8f98fc8f8ffffff8fcfff9fff",
  "f88fc8f8ffffffefeffaffc8f88fc8f8cfccfc9fd9f9ffffff8fd8f88feff8ffc8ff05444ff544f8fdcdf8",
  "ffffff05444805444fffffff8544f8054c490f4f48ffffff8dcfc815ff488dccc8ffffffcdcfcf0544480f",
  "44480df448f54458ffffff0554480564c8f5444811515ff551ffb151ffffffff11515f33737ffffffff9d9",
  "ffffffff11515fffffff99dfdfffffff99d9dfffffffd9dfdf55555f1f515f19515f11515g14/373ffff51",
  "5g13/a363faffffff23626a23626affffffa362faffffff236f6affffffefefee33ff6aabeaeaffffffeff",
  "fee23f26a3f737bffffff2362faffffff23726f2362eaf3737bff626aff62faff63faffffffff626aff626",
  "affffffff62faff6a6g15/efeaffff6affeaeaffffffffefeaff6f6affffffff626ag14/7f6effeaeaff62",
  "6af15559f544f8a145ffffffff2f44482144f8ffffffa9ccd8214c49f14448ffffffa9cfc87fff4ca9ccc8",
  "ffffffe9cfc82144482f44482f666a23667affffff2154482164cff15559g144/0f4048ff62faafc9f8fff",
  "fff0f40485f555dg12/4f4c4f0f404fffffff8fcfc81fff48afefeaffffffcfcfcc0f40480f40f80f40480",
  "ff058ffffff4f544c1f71d9ff4048f1f048fffffff1f1f8ffffff23ff6a21f04fffffffa1f0d82ff84f21f",
  "048ffffffa9ffc875ff4cabfaeaffffffe9fff821f0482ff048ffffff21f058ffffff21f04833f3fbf1f04",
  "f45e4fcf5f0f8afe1f8ffffff0fe05801e058ffffffa3e2fa89e8f901e058ffffff89efd81fff5889e8d8f",
  "fffffc9efd801e058g12/01e058g12/23e2faf1f159fffffff5f2f8a143f8ffffff23626aff4248g12/2f4",
  "a49214248fffffff9cfc831ff48a9cac8ffffffe9cfc82ff2482f424829f248315359ffffff2152482162f",
  "8f142f8"]

/-- Packed bitset 46 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask46 : Nat := sunMask% [
  "afedffff4dg14/2dfcg14/afffffcd4cg14/8fcg27/0d4fffff4dff4d4dff9d5g15/1dfffffdfcff9fd9dd",
  "fffefffffbfafffffffffdfeffeeefffffffcff9d89fc8c9fffaf8ffffffffcfffffffdg19/cffffbcfcdf",
  "fffe9c8g14/d8ccbffff9ffc8cg145/8ffcfcffffffbfdbfaffffffeff8e8bfdccfffffff8fdbd8aff8c9f",
  "ffdccg12/dg23/cfdffddfdffdaffbeaafdag24/efc9f8ffffecffff5g10/1f8ff7f5fffffffffc5cdff47",
  "4ffffbfdg14/53g22/cf4fffff4dffc94g16/5dfff51g24/dfffffffffedfcedg25/bfeebffffff9fefdbg",
  "24/cfdffdefffed99fdf989defbffffffffddfff9ffdffddddg153/6effef7ffeffffff6ffcfc6f6e6g13/",
  "4f7c4ffffeffffffffcfefceg24/5f7fff5f6d6ecffffcg14/7c4cffffdfff6f4g145/89fcfffffcg14/65",
  "fc6g14/3fdff2fee6ffbg16/57ff7g19/19ffff6feffffbfdff89feg11/cef33fffff5ed6fcffcccff6fff",
  "effffeffffff7ffd7f757ddg20/7fe6g13/57g22/576ffdcf6d6c4d6d4ceffefeffffffff7e7efffffdff6",
  "e6ffdffddffeefffffbfbfffffff5fe6dffeecffffffff3efdcfffffffbfaefffffffffefffffff7g35/59",
  "g13/37b7ff3fbfbf5eaffabfffaff6fffff7ffbg13/36g10/3g11/7g10/abeffeg24/b3fffbffffffef6ff",
  "fa3fffaffffffff7g10/37g27/31ff79ffffdg13/5fff59f3ff6bffffffbbffdbf3ff5g19/2ffffb6fff6f",
  "ffffff81ff7bfffffff1ff4991ffd9f1ff4fffffffff6fffff5fffffffffadffffe3g10/abcfdfaf4f4g13",
  "/bfdfffbbg28/ef6ffff94fcfb1g11/55f5fb1fffff1cf4ffffbffff7fffbf7bffffffff3ffbff3f7g15/3",
  "f7bfbg42/bffffbg27/bfbfffbfbff7bg10/cfffeffffaffffffaffffag18/8fcffbfffffaffffff8ffffa",
  "bg23/8fffffcfefffcfcffag14/dffabffffbffffffdfdfffff4fffffdffbffffff35ff7bf54fffffffff8",
  "fcfd8074f49g16/cb17ff5g19/454ffdffffff0d4fe8b55f79fffffff5ff48fffffff54f4ffffeffff6eg2",
  "0/777g15/7f6ffffffeg38/7f6fff7f6g11/7efffffffff7feff77ffffff6effafc9f8ffcdffbfdbfag14/",
  "cdg16/c9fbfff9f9ffffffafcg29/cff9efcdfeffcdfcbfdbf9ffffffffddfebffff9ffebfffdcfcfff4ff",
  "fffdffeffffff6ffffcg12/e5efff25ffcdffffccffffffefcfce37ffdg19/254fff7f4ffc2dffcefd5ffc",
  "fffffff5fffc3dffdff55fdg160/bffffffff6bfa6g14/3fbfffffffff3ff6fffffffefffeffbg22/67fff",
  "f7fff7fffffffe3fafffffffff7ff6f73fbfffffbg147/9dfd9ffccffbf5fffffffff3ffd79bfccfffffff",
  "fe9cdd8fffffff3fcccg36/a36ffb6f6f6e2fef6ag18/33fffff15f5g145/dfd9fdffffffafdbfaffffffa",
  "ff8e87f5d7g13/4f4c6g13/afdfee3fff7g19/8fdff9ffddfd9f5979cffb78ffffffff5c6c1ffbf9ffe8ef",
  "fffaeefffffffffbfbffffffabffeeabfeefffffffabfffbfffffffbfeebffffffbbfffbg24/abg16/affa",
  "fag10/eabbfbfbffffffcdeg21/effeff67eg15/cdfefffffeg14/7g23/45eg18/eg14/77fffff5g13/eff",
  "af7ffaffffff2ffa6afffe6g13/2ffaebfffa6ag10/ea7g23/2ffffbffff6effffffff7ffbg10/ea3ffbfb",
  "ff7aff"]

/-- Packed bitset 47 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask47 : Nat := sunMask% [
  "bg26/dg68/7ffffffffdff7ffdg29/dffdfffdg12/bg28/dbbffffbg22/dg19/dffffbg10/dbg28/dg289/",
  "dffdg21/dfdg29/dg14/dg23/dffffffffdfffdg17/dg82/bg29/dg11/b9ffff99g25/ddg172/dff7g17/5",
  "ffddg43/5ffffffffdg23/dfdg181/7g22/3g47/3bg11/bg34/dffdg23/dff75fdg38/57g22/57fffdfffd",
  "ff7g36/dffdg41/dg65/dg14/7g185/1fff9ffffdg13/5fffdffffffbffffffbffffbf3ffdg19/7g17/d5g",
  "11/3fffbfffffff7ffdg26/dfffff7g14/dfffffdg62/5g23/7g19/bg11/bg101/bfbg29/bg11/bg18/9ff",
  "ffbg12/bffffbbg23/9g16/bg17/bg186/7g17/7g78/7g16/bffdfbffffffbffbfbg15/dg23/9f9ffffffb",
  "g34/bfffdffffffffbffbfdfffffffffdg15/dffdg24/dg19/7ffddffffddg12/77g22/75fffffffffdfdf",
  "fdffdg11/dfffdfffffff7g163/bg27/bfbg27/bg23/7g17/bfbg171/9ffdg22/dfffffdfffffffff9fddg",
  "10/ddg38/bg44/dg145/dg29/7g17/5g65/dg173/ddg28/77g64/55g41/7g21/bfffffffffbg20/3ffbfff",
  "ffbg14/7g23/3g34/bg12/"]

/-- Packed bitset 48 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask48 : Nat := sunMask% [
  "g144/bg14/bfbg27/bfbbffbfbfffbg399/3fbff7g18/7g22/73g53/7g131/bg508/3g23/7g23/3bg76/77",
  "g40/77g22/77g61/bfbfffffff7g17/bg13/bg69/3fbg11/bffbffffbg37/bg23/bg28/b3fffbg12/b3g23",
  "/bg29/3fffbg18/7ffffbg17/bf3g22/3ffffbg13/7g11/7g11/bg35/7g10/bfffffbg23/bg42/7g11/7g2",
  "8/bffbg80/bg32/bfbfffffffffbg31/bg18/bffffbg17/bbg23/bg78/7g40/7g35/7ffffff7g11/7g46/7",
  "7g16/7g78/7g16/bffffbfffffffffbg35/bfbfffbg43/bg12/bffbg75/7g22/7g23/77g10/7g18/7g175/",
  "bg27/bfbg51/7g17/3g25/bg175/bg13/bfffbg53/bffffff7g30/bg178/7g17/7g52/bg217/7g124/bfff",
  "fbg30/3ffbfffffbg14/7g23/3g44/bff"]

/-- Packed bitset 49 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask49 : Nat := sunMask% [
  "g144/9fffdg10/bfbfffffffffdfefffeg11/ddebffbfbfffafeg16/dg34/dceg15/8ceg171/bfafffffff",
  "ff8f8fffeg12/ddfff9f9ffffdeg42/dffffdfffffffffbg26/dffdfffffeg17/cg44/dg32/dffdg142/df",
  "fffffdbg13/dg175/efffffffffcfcfffeg36/ceg34/eeg21/cdcg165/dg33/bffff3g23/7g23/3bg16/9g",
  "14/ceg13/dffdddg27/dg38/dg32/dfddffddg16/eg18/ddg27/eg13/eg96/bffffbg37/bg22/bg29/b3ff",
  "fbg12/b3fffbg72/7fffdg13/bbfffff3ffdg19/7fffff7fffefffffffd7g14/eg44/7g14/dfffffdg20/b",
  "g38/cff7g43/bg11/bg23/bfbg75/bfbg156/dg16/bg11/bf7g10/bfffd8g23/b1fffdg31/dffffeb7fff9",
  "g10/d8g21/eg20/7g65/7fffff7g26/eg14/bffffbg47/bg12/bg34/bg12/bffff9g28/dg12/eg11/cg18/",
  "7fffffffffdcg10/ce7fffdg30/cg23/cg171/bfffffffffbfag45/bg23/7g17/3g201/9g16/d9g11/dg41",
  "/b7g202/efffffffff8f87ffdg14/5ffdg14/bfffefbg23/bffffbfffdfdfffffffffbf9fffffffffcfcg2",
  "7/bfbfffffffbfffefffeffffffffbbg52/bbg19/bfbg10/eag173/efffffffffefeg18/3ffbfffffafeg1",
  "2/7g23/3g34/eg12/"]

/-- Packed bitset 50 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask50 : Nat := sunMask% [
  "g144/dfffddg11/ag11/efffeg12/dcbffefbfffefcg16/dg35/deg174/dffdfdfffffffffbfafffffffff",
  "8f8fffeeg11/dcfffdd9ffffdg13/dg23/dffffddffffdfffffffffbg35/eg15/dfcg15/dfdg26/dg23/df",
  "fffffffdffddg17/dg112/dfffffffffefffffff9bg181/efffffffeffffff7ffcfc7ffeeg13/7ffe6g17/",
  "eeg30/dffdeedffffeg15/cfcg156/bg42/7ffff3fff6g43/3bffff7g11/bg29/dffdfdg25/dfdg23/eg14",
  "/dg23/dffffdfffdecddfdeeg15/efeg16/ddfffeg37/dg64/dg14/7g194/dg13/5fffdg13/bbfffff3ffd",
  "g19/7fffff7fffefffffff9dg11/7g41/dfffff7g14/dg62/dffcff7g43/bg11/bg73/bg27/bfbg309/eg2",
  "0/7g26/eg38/7g30/7feg461/bffffffff7bfag45/bg23/7g17/bg201/dg13/9ffd9g10/ddg41/bg189/df",
  "dg11/efffffffff8f87ffd7g13/5fffeg13/bfffef3fff7g19/9ffff9fffffdfffffffffb7dfffffffffcf",
  "cg27/bfbfffffffbfffeffffeffffffffbfffbg18/bg50/bg13/ag42/77g64/55g63/eg30/3ffbfffffb7e",
  "g10/ee7g23/3fffffffff6eg23/eg12/"]

/-- Packed bitset 51 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask51 : Nat := sunMask% [
  "g24/77g47/7g23/7g29/7g16/bffffbffffffbg16/eg17/ebffffbfffffefffffffbfffffbfffbg24/bg10",
  "/eg13/bfffeg167/bbffffbffffff7ffffb7g11/bffffbfffffbffffeeg12/7g23/7fffff3ffffbffffffb",
  "g29/bffffff7g17/3fffff7g23/bg16/33g22/7g30/7g33/eg37/bffeeg11/efbg33/efffffffbg15/eg17",
  "3/eg11/eg40/eeg34/eeffffeg217/bbffff3g23/7g23/3bg16/bbg45/eg29/eg107/bg13/7fffff7g11/b",
  "fffefffffffbg21/bg66/bffffbf7g23/7g10/bbfffbg24/bffffbg18/b3fffbg12/b3fffbg48/73fffbg1",
  "8/3bfffbg17/b73fffbg18/3ffffb3fffebfffffff7g11/7ffeg37/bbffff77g10/bbffffbg24/bg28/3ff",
  "fffffffeff7g11/7ffeg24/bbg11/bg23/bffffbg42/bg34/bg29/eg11/ag17/abffffbfffffeg11/abg23",
  "/bfffff3g10/eg17/eg17/bffffffbffffbffffff3ffffa77g39/b3ffffbg29/bffffffb7fffbfffffff7f",
  "ffag29/eg12/7g17/7g10/eg36/7g34/eg163/7fffffffffeffffff7ffffeg18/77ffffffffeeg10/ee7g2",
  "3/7g10/effffeeg13/7fffeg168/bffffefffffffbfffag13/bfffbfffffffbfffeg10/eeg24/b7ffffbff",
  "ffbffffffb3fffbfffffff7ffeg24/bfffffeg11/bg17/bg23/afffffbg23/bg28/eg25/bg11/3ffffb7g1",
  "2/bfffbfffffffbfffeg12/7g23/7fffff3ffffafffffeg185/bfffffeffffff3ffffa7g17/7g22/e3g23/",
  "bffffb3ffffag11/bg11/eg312/bffffaffffff7ffffeg18/3ffffbffffeeg12/7g23/3ffffbg11/efffff",
  "bg11/ag12/"]

/-- Packed bitset 52 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask52 : Nat := sunMask% [
  "g25/7g47/7g23/7g51/bffffffbg34/ebffffbfffffeg17/bg35/eg17/eg325/3fffff7g40/73g53/7g74/",
  "eg56/bg278/eeg223/bffff3g23/7g23/3bg63/eg29/eg121/7fffff7g11/bfffeg29/bg66/bffffbg36/b",
  "bg28/bffffbg18/b3fffbg12/b3g76/bffffbg17/bf3fffbg18/bffffbg13/7g11/7ffeg38/bg16/bbffff",
  "bg24/bg38/eg14/7g28/bg35/bg47/bg34/bg41/ag18/bffffbg17/bbg40/eg17/eg41/ef7g40/7g42/7g1",
  "1/7fffeg42/7g17/7g256/eg11/eg18/77ffffffffeeg36/7g10/effffeg14/7fffeg173/efffffffbfffa",
  "g13/bfffbg11/eg37/7fffffffffbfffffff3g14/eg169/bg16/bg13/bfffbg11/eg47/ag197/eg11/e7g1",
  "7/7g52/bfffffag23/eg312/bffffbg11/eg18/3ffffbg18/7g23/3g47/"]

/-- Packed bitset 53 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask53 : Nat := sunMask% [
  "g25/7g47/7g23/7g51/bffffffbg34/ebffffbg13/bfffffbfffbg35/eg13/bfffeg325/3fffff7g40/73g",
  "22/7g64/eg89/eg23/eg262/eeffffeg223/3g23/7g23/3g64/eg29/eg121/7fffff7g11/bfffeg29/bg66",
  "/bffffbg25/7g11/bfffbg24/bffffbg19/3g94/bbfffbg19/3fffbg18/bg10/bg60/bg17/bbg29/bg38/e",
  "g17/eg25/bg11/bg23/bg82/bg41/bg17/bbffffbg17/bbg95/7g47/7g58/eg29/eg12/7g17/7g82/eg205",
  "/7g62/eg187/bffffefffffffbfffbg13/bfffbg48/bg10/bg22/eg30/eg11/bg17/bg23/bg58/eg37/3ff",
  "fff7g281/7fffff7g76/eg23/eg312/bg35/3ffffbg18/7g23/3g16/eg30/"]

/-- Packed bitset 54 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask54 : Nat := sunMask% [
  "g73/7g75/bffffffbg34/ebffffbg48/bg10/eg17/eg198/bg59/bg41/bg24/3g46/73g143/bg57/eg262/",
  "eeg222/bfffff3g23/7g23/3g64/eg29/eg127/7g112/bffffbf7g23/7g11/bfffbg48/bffffbg115/3g32",
  "/eg23/eg37/bbg16/bbg29/bg28/bfffffffffeg42/bbg11/bg23/bg82/bg228/7g58/eg29/eg12/7g100/",
  "eg461/efffffffbfffbg77/bg22/eg24/bfffffeg11/bg17/bg23/bg29/bg66/3ffffbg17/bg54/bffffbg",
  "210/7g17/7g82/eg324/7g23/3g23/7g23/3g34/eg12/"]

/-- Packed bitset 55 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask55 : Nat := sunMask% [
  "g24/7g48/7g70/bffffbffffffbg16/eg17/ebffffbfffffeg42/bg10/eg17/eg173/bg11/bg12/bffffbg",
  "11/eg42/bg11/bg54/3g29/bg16/73g125/bg17/bg41/bg201/eg40/eeg34/eeg223/bffff3g23/7g23/3b",
  "g16/bg204/7g112/bffffbg25/7g11/bg52/bffffbg12/b3fffbg72/7g24/3g22/3fffff3fffeffffffff7",
  "g14/eg37/bbfffff7g10/bbffffbg24/bg28/bfffffffffeff7g39/bbg11/bg23/bffffbg42/bg34/bg168",
  "/bffffbg54/3g41/b7fffbg11/ag42/7g65/7g208/effffff7ffffeg18/7g10/eg10/eeg35/eg23/eg181/",
  "bg29/bg14/eg31/bg11/b3g14/eg169/bg11/3ffffbg17/bfffffffbg46/3g196/bfffffeg11/e7g17/7g2",
  "2/ebg23/bffffbg17/bg11/eg324/7ffffeg18/3g10/eg12/7g23/3g34/eg12/"]

/-- Packed bitset 56 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask56 : Nat := sunMask% [
  "g144/9ffddbffffffbffbfbg11/efffeg13/e9ff9dbfffag18/dfdffeg20/9fffffdffddeg15/8deg24/bf",
  "fffaffffff3ff7g17/efafffffbg18/bg23/3ffeg13/eg41/bfffbfafffffffff2fafff6g17/bfffffffeg",
  "39/effbg11/bff3g26/dffdfffffeg17/cffdg14/eg11/eg23/cg23/cffdg20/cg14/bffffffffeg23/cg1",
  "1/effbffffffbfffeg11/e9fffffbbfcg17/eff9ffeffffffff9ffffdfffffffffdfeg173/efffffffffcd",
  "cfffeg18/7g17/cefffffffffcg24/ceg21/cdcg159/dfbfffffffff7feg12/5ff5fffffffffbffff3fff7",
  "fffff7eg16/6ffbfeg14/3bg16/9ffffbfffffffffcebg12/dffdg26/dffcg38/dffffffffdg17/effdffd",
  "ddfffdffdffddg10/cdg16/5ddg11/dg13/7f4g21/7f7g12/deffffdg67/bff7fbfff7g21/7f6fffffffff",
  "bfbfbbffbfff7f77eg11/effffffbbfag14/bffffbg12/b7fbfbfffffffffa7ag42/dg17/3fff5ffbff7ff",
  "ffffffbffffb7ff4fbbg16/3bffffffff4fffffffdfffdg11/cg22/dfff7f7ffffffffbbfdff77f6ffffff",
  "ffbbffffb7ff7ff7f67g22/cg20/3ff45ffffdcff7f7fffffffffbffdg13/7ff7fffff7fbbff3ffffffffb",
  "ff3ff7ff7g14/bffbfbfff3g23/bg14/bffbfbg12/7ff7g13/bg156/3fffdfffffffbffff9g30/37ff59g1",
  "8/bfff5g37/37ff59g10/d8g12/7ffffffff6fffff7feg12/7ff6g47/eg14/7g17/7g14/efeg156/7ff55g",
  "12/effffff7fffdeg22/7ffffffeg10/cefffffffffdg23/5g23/ddeg171/bfafffffffbf2fag25/3ff7eg",
  "10/eef7ff6ffbg19/effbff3ffffffffb7fffbfffffffbffeg17/7g24/bg17/bg23/bffff7g24/bg51/7fb",
  "bg11/3ff7f9g17/bfbffd9f3f7g12/dfffffffbbg22/3fff7g181/7fff7ffff6fbfffffcffffffbff8f87f",
  "fdg14/5ffd7fffff7g12/ebfffffbg17/bffafb9ff9fddffdfffff179fffffffffe7cg29/9ffffff33fffe",
  "g12/bbffff3fff7g17/dg25/3bffff3fff5cffffff77ffd9g10/cag180/7ff6fefff6g14/3ffbffffff7eg",
  "12/bfffffbffag14/3ffbg18/7g10/afeg12/"]

/-- Packed bitset 57 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask57 : Nat := sunMask% [
  "g144/9fffdbffffffbffbg17/eg13/ebffbfbfffag18/dg25/9fffffdffddeg15/8deg167/bfffbfafffff",
  "ffff2fbfff6g17/bg65/3g26/dffdfffffeg17/cg77/cffdg44/eg23/cg21/bg49/effffffffdg14/dg175",
  "/efffffffffefffffeg18/7g17/ceg34/ceg21/cdcg159/dg11/7g32/3fff7g43/3bg16/9g14/ceg13/dff",
  "dg29/cg38/dg32/dddffffffdffdg11/cdg17/ddg11/dg13/7feg36/dfffffdg67/bffffbg25/7g16/bg47",
  "/bffffbg12/bffffbg10/7g61/7fffdffbg20/dg29/cfffffffdg15/cg37/bffffff7g16/b7ff7g49/bfff",
  "ffffffcff7g31/7fffff7fbfff3g11/3g23/bfbg63/7g13/bg156/7fffdg12/9g30/37ff59g18/bfff5g37",
  "/b7ff79g10/d8g12/7ffffffff6fffff7feg12/7ff7g62/7g32/efeg159/5dg19/7g45/dg34/5g23/dg173",
  "/bg11/2g27/bg46/bff3ffffffffb7g184/bg11/3ff7f9g19/bfff9fbg46/3g185/7ffffffff6fbfffffcf",
  "fffffbff8f97ffdg14/5ffdg19/eg24/bffffbdff9fdfffffffff179fffffffffe7eg29/9ffffffbg23/bg",
  "21/dg25/bbffffbfffddg11/9g10/cag204/3ffbfffffffeg36/3g34/eg12/"]

/-- Packed bitset 58 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask58 : Nat := sunMask% [
  "g144/9fffdbffffffbg34/e9fffdbg48/dfffffdfffdeg16/dg30/eg29/eg65/eg47/eg126/dg29/dg77/d",
  "g340/eg34/7g53/eeg223/bffff3fff7g23/7g19/3bg46/dg29/dg75/ddg22/dg30/dg13/7g112/bffffbg",
  "25/7g15/bg48/bffffbg90/7fff5g20/7ff5g20/bg32/cg37/bbffff77g10/bbfffff7ff7g49/7ffffffff",
  "fcg14/bg27/bbg11/bfffff7g17/bg82/bg156/7fffdfffffffbffff9g54/bfff5g53/d9g12/7g16/eg12/",
  "7g65/7g195/7g47/7g17/dg234/ag11/bg100/eg17/7g24/bg17/bg23/bffff7g24/bg66/3ffff9g17/bfb",
  "fff9g234/7g16/cg11/d7g17/5fff7g55/dg21/7g30/9fffffffbg17/bg26/dg26/bffffffffdg23/cbg18",
  "0/7g23/3g47/3g47/"]

/-- Packed bitset 59 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask59 : Nat := sunMask% [
  "g148/dbg41/efffffbg58/deg42/bffffaffffffbg22/eg65/eg41/bfffffag11/bg114/dg107/dg106/eg",
  "268/7g17/eeg34/eeg210/7g17/3fff7g43/3bg16/bg135/ddg67/7g38/dg73/bffffbg25/7g16/bg22/ef",
  "fffffbbg34/bffffbg11/bg60/7fff5g26/bg34/dg53/bfffff77g16/b7ff7g49/7fffffffffcff7g11/bg",
  "27/bg41/bg77/bg156/3fffdg12/9g30/77ffd9g18/bfff7g37/b7ff79g11/9g12/7g29/7g65/7g191/7ff",
  "f7g19/7g27/7g17/dg234/ag53/ef7g40/b7fffbg95/bg29/bg53/bg12/3ffff9g19/bfff9g24/bbg22/7g",
  "185/7fff7ffffffbfffffcffffffbffff97g17/dg22/eg24/bffffbg16/79g41/dffffff7g23/7fff7g17/",
  "dg25/7bffff7fffdcg11/9g11/bg204/3g23/bfffffbg17/3g21/7g25/"]

/-- Packed bitset 60 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask60 : Nat := sunMask% [
  "g144/9fffdbffffffbffbfbg29/efffffbg24/dffeg26/dfffdeg42/bffffaffffff3ff7g25/bg18/bg23/",
  "7g16/eg41/bfffbfafffffffff3fbfffeg17/bg65/3g26/dffffffffeg71/eg26/dg44/eg23/eg45/bg25/",
  "eg234/7g17/eg10/eg24/eg22/eg163/bfffffffff7feg12/7g17/3fff7g43/3bg16/bg14/efbg45/eg95/",
  "eg18/ddg11/dg13/7feg36/dfffffdg67/bffffbfff7g23/eg14/bffbg19/efffffffffeg32/bffbfbffff",
  "fffffafag60/7fffdg14/bffffffffdffbg26/efffffffdg42/7g17/7g17/7ff7g59/cff7g11/bg25/7fbf",
  "ff3g11/3g23/bfbg27/bg49/bg156/3fffdg12/9g30/77ff59g18/bfff5g37/37ff79g11/8g12/7fffffff",
  "f6fffff7g14/7g50/eg14/7g17/7g14/eg158/7g23/7g45/dg232/bg11/3g77/7ffffffffb7g183/bg17/9",
  "g19/bffd9g25/bg208/7fff7ffff6fbfffffcffffffbffbf97g17/5g47/bffffbg15/379fffffffffefcg2",
  "9/dffffffbg23/3fff7g17/dg31/7ffffeffffff7ffff9g11/ag204/3ffbg29/ag14/3g32/afeg12/"]

/-- Packed bitset 61 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask61 : Nat := sunMask% [
  "g144/9ffdd9fffeffbffbf8fffffffffdfefffeg11/ddcbffbfbg22/dfdffcdg11/dg13/9ff9d8g15/8fcg",
  "24/bffffaffffff3g26/e7bg18/bfff7g19/3g58/afffbf8ffffff5ff8f877feg17/8f9g18/d7ffdg13/dd",
  "ffff77ffff5fff6cffffff75f9fdg24/dffdfffffefffdg11/dfcg15/dfdg26/dffffffffcg23/cffddg43",
  "/eg21/dfcfffffffff9g22/dfffeffffffff9g10/ddffefffffff9fffeffffffffbg13/dg175/effffff7f",
  "fcfc7ffeg14/7ffa7g17/cefffffffff8dg11/eg10/8ceg21/8f8g156/1ffdfbfffffbfffffeg12/75fdff",
  "fffffff3fffb3fff6bg18/dg23/3bffff7ffcfffbfdef9ffdg11/cg14/dffdddfffffdg12/bffbfffdfcg3",
  "8/9fffdf99f9dg14/bfffffffdcdd9f9cd99fdg11/cfdg16/ddfffefdfdfffdg15/eg13/cg22/cfffffdg1",
  "4/dffcff7g14/ddg30/bfff7bfffbffbffbfag13/7fefffffffff3fbfeb7fa6g13/bbfffefffffffffeeg1",
  "1/efb3fffbg12/b3fbfbfffffffffafag60/7fffdg13/bbffffffffdff9g16/7fffffffffcfffffff99g37",
  "/9g15/9f9fff7g14/dff3ff7g52/94ff9f9cff7g31/d5ffffdf9fffbg11/bfffffdg17/9fbg16/dg10/bdg",
  "18/bfffffffff959fffd7dfffffffffbfbg156/1fffdffffff8fdfff9ffffff15ffff75g14/dc17ff59g17",
  "/b9fff5fdg12/dffdf37g10/1dfff8g17/8g12/7ffffffffefefffffeg12/7g50/eg14/7g10/efffffe77g",
  "13/efeg156/7ffddffffffdfffffdffffff7ffdfdg15/dfd7g21/ddffffdffffddg24/dg21/dfdg12/7ffd",
  "5g10/bffffffff5dffff77g11/bfdg24/dfffffff99f9dfffffffd9g10/5ff95f99f9dffbf97g40/bfffff",
  "fff7bfag44/bffffffbfeg14/77ffffbffbffffffff33g11/bg189/9fdg14/d9fdffddg25/9g11/dffdfff",
  "fffbffffddfffffbg174/7ffd79fffafafffffcffffffbff8f87ffdg14/5ffdeg13/bfffefbfff7fbfffef",
  "ffffffdfffefbffffb9ff9fdfffffffff979fffffffffcfcg16/7g10/bf8ffffffbbfffef7g11/3fff83ff",
  "a5g13/bfffd9ffffffbbfaeffffffffbg10/3ffafcffffff7ffbf9fffffffbfafag168/bffffeg30/3ffag",
  "15/bfffff7ffffbffaeffffffffbffef3ffffffffa6efffffff3g11/bfafeg12/"]

/-- Packed bitset 62 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask62 : Nat := sunMask% [
  "g147/dfdfffffffffbfbfffffffffdfefffeg12/dcfffbfbg22/dffffeg29/ddcg15/9fdg171/bfaffffff",
  "fffcf8fffeg17/9f9g52/6g10/bg35/eg17/eg53/eg23/eg71/cg45/bg35/bg13/dg175/efffffffffcfcf",
  "ffeg17/e7g17/cefffffffffcg23/eeeg21/cfcg161/bg11/eg25/7ffffffff6bg51/effffffeg34/dddff",
  "fffdg21/cg42/dffbf9g15/bffffffffeffffdcdfbg13/eg18/ddfffefdg21/eg13/dg64/ddg226/dg14/b",
  "ffffffffdffbg26/effffffffbg55/dfff7g14/dg64/dcff7g43/bg35/bfbg27/bg19/bg27/bfbg181/7g2",
  "3/7g103/eg71/eg47/eg305/d5g10/bg15/7g38/dffffffffbf9g24/7ffffddffffb7g40/bfffffffffbfe",
  "g51/bfeg45/bg189/dg16/d9g31/bg21/bg191/dg11/efffffffffcf8fffdg17/deg17/eg30/bg15/b7dff",
  "fffffffcfcg27/bfag11/eg17/ag23/bfffffffffag35/bg13/ag173/eg33/bg29/ag23/e6eg23/eg12/"]

/-- Packed bitset 63 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask63 : Nat := sunMask% [
  "g144/9ffddbffffffbffbfag11/efffeg13/ebffbfbg22/dfdffcg26/dffddeg15/8feg171/bfaffffffff",
  "f8f8fffeg17/9fdg63/9g26/dffdfffffeg17/cg53/cg23/effdg68/cg45/bg22/bg26/dg175/effffff7f",
  "fcfc7ffeg14/7fff7g17/cefffffffffcg23/eeeg21/cfcg159/dg44/3fff7g43/3bg16/9ffdg11/cg14/d",
  "ffdddg27/cg38/dffffffffdg29/ddfdffdg11/cfdg16/ddg27/eg36/cfffffdg67/bfff7bg25/7feg14/b",
  "ffbg14/bffffefffffffffeg14/bffffbg12/b7fbfbfffffffffag62/7fffdg13/bbffffffffdffbg16/7f",
  "ffffffffefffffffdg60/7g20/7g59/cff7g39/bfffbg11/bg23/bfbg27/bg19/bg29/bg156/7g16/bg30/",
  "37fff9g17/bbg40/eg17/8g12/7ffffffffeg20/7g50/eg14/7g32/eg461/bfffffffffbfag44/bffffffb",
  "g22/bffbffffffffb7g11/bg189/dg49/bg21/bg186/7g16/effffffbff8f87ffdg14/5ffdg14/bfffffbf",
  "ffffbg17/bffffbfffbg11/979fffffffffcfcg27/bfbffffffbbfffeg18/bg17/bg11/bbfag20/bffbg11",
  "/bfbfffffffbfffag173/eg30/3ffbg26/bffag14/3g34/eg12/"]

/-- Packed bitset 64 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask64 : Nat := sunMask% [
  "g149/bfffffffffbfbg11/eg17/eg63/dfeg47/ag58/7g78/afffbf8fffffffffcf8fffeg83/9g35/eg17/",
  "eg53/eg71/eg23/cg95/dg175/efffffffffcfcfffeg36/cefffffffffcdg22/eeeg21/cfcg161/bg11/eg",
  "15/dg83/dg11/cg18/dffffffdg21/cg47/ddg28/dg17/cfdg16/ddg11/dg15/eg36/cfffffdg72/bg27/e",
  "g13/eg23/efffffffffeg35/bfbfffffffffafag79/bffffffffdg29/eg46/dg21/7g14/dg59/7ffffdcff",
  "7g39/bfffbg65/bg19/bg29/bg173/9g53/bg41/eg17/8g21/eg71/eg47/eg306/5g10/bg29/dg24/dg34/",
  "b7g10/9g41/bg11/eg77/bfffffffff7g11/bg189/dg16/ddg53/bg190/7dfffefefffffcfffffffffcf8f",
  "ffdg67/bfffbg11/979fffffffffcfcg27/bf8g11/ef7g39/bg10/eg22/bfefffffffffbf9g11/ag229/7f",
  "ffffffaeg22/a6efffffff7g15/eg12/"]

/-- Packed bitset 65 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask65 : Nat := sunMask% [
  "g149/bfffffffffbfbfffffffffdfeg16/deg34/dg28/9dg16/dg169/efffbfafffffffffcf8fffeg42/dg",
  "29/6efffffffff9g35/eg17/eg53/eg71/eg23/cg95/dg175/efffffffffcfcfffeg36/cefffffffffag23",
  "/aeeg21/8f8g161/bg11/eg25/7g65/bg38/dffffffdg21/cg42/dffff9dg28/9ddg15/eg18/ddg27/eg42",
  "/dg17/eg17/ddg241/bg38/eg83/dg59/6ffffddff7g32/dffffffdfffbg17/dg36/dg10/bdg18/bffffff",
  "fffdddg17/bg309/eg119/eg317/bg54/dg10/9dffffffffbg13/b7g10/97g50/bfeg53/eg23/bffffffff",
  "f7g11/bg189/dg16/ddg46/dffffffbg11/bg179/9g11/efffffffffcf8fffdg36/eg11/eg18/bfffbg11/",
  "979fffffffffcfcg27/bg13/eg17/eg23/bg45/bfbfffffffffafag173/eg55/7fffffffaeg22/a6eg23/e",
  "g12/"]

/-- Packed bitset 66 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask66 : Nat := sunMask% [
  "332e2g13/377b3f33fa223f2aa2f77f77ffffff332a633f2f6ab32e2233aaeb332f23bfaeaa77ee66fbeae",
  "a732f22332b3a332ba2f33b37bbbbbb332a22bbaaabffffffd98c98ffffffbd8cfa9dfdfbb9fd98fbaefaf",
  "98c9899cf98bbeefaff8cd899fc9affffffdb8f9a998c9effeefe99ce98d98f9a999d99998d9c999d9fdfc",
  "cdc999db9998f99ffffff7f4f64ffffffff88fa7f5d557ff8007f0f00ff0afa7f4d647f0a40ffffff7f080",
  "6ffffff7f0f827f0c107f7e66ffe9887f1f11ff0f28fffffffff995ff888f7f39317f08f0ffffff1f1c20f",
  "fffffdf98fadfdddd3ff800151800ffffff115b003f3b73ffffff99988e11bcc8113f02191a20f77f6f99d",
  "8faffffff911f081319003119f59bff8c9998b8111ff8ffffff9b8c8fffffff9f99ffffd99fbbf8af9baf8",
  "ffb888f9bc98fbfaaef9f88ffffcccf9ba8cf9b8f8f9b888fffeeffbfeaaf9b8fff9b888f9b8b8fffffffd",
  "f888f9b8faf9baf8fffffff5ddf4fffffff9d88fffdd9dfb9f95f19884ff9cc4f99c94fffffff1f88cf198",
  "84f3baaef998fcf19ff4f7fee6fddfccf598f4f198f4f1989ff19995f9f8acfffa9ef19995fffffff333f3",
  "3ffffffbfaafbf77f33bffaaa332a22f3aa22336b23f33b737f3a62332a2277ffff336f223f2a227f6f66b",
  "beaaa33ff23332a2a333b3f333b37bbaaaa333a22bbafaaffffff114c60ffffffdfccfe9dd9f975fc64556",
  "e64f10820114920110c60ff1f60110a2655ecee110f221f08f0776e6f99c8a8111f3f1108a89999a8fffff",
  "f9b88a8114820511931ffffff1f1f91g18/3ff9911f1991ff19911f59b1dfddd53f19d19f19f31fb9d91f1",
  "f931f39917f7ff79fd9999f5ff11f19993fbbb3df999ddfdddd1f59b11f1999ffffff37ae22ffffffffeff",
  "e77fb3333fa66bbaaaaf36a22336baf3f2a6fbfaffa332a22f3aaef372f22fbfa22777f77bbefef332f323",
  "32e2a332b22333b3fffaaaa3b2b2fbbaeaaffffff118c00fffffffd88fa9dd9f931f802110800ff0800114",
  "f0033aa627faa6211484231a8c9d54f46190900776e6699c888db8f98d56d4c110920b9999f9faa8c19483",
  "0110808ffffff755e45ffffffdddeff775f5575fe45fffffff55e45555f45555e455f7e45555e4f55fefd5",
  "55f47fd5f457f7e67fffeef555f65555f5d55df45ffffffdfdeed555f7f777f67g151/30f00ffffffbfaff",
  "a15ff1131ff109f8f9cf52ff61f4f28510f401f0f40112f0f31ffc9f30f02194f20776f6effffff5f4f661",
  "f8f0af10f18111f15fb8fc8332f22110f08g25/5fb51f1f98ff3aa32f5e800ffe902ffffffffa8f0f3aa2a",
  "f9a8c8f1bff2f9a820ffeeeefffffff1ff00f1ff08fdedcff1b935ffa888fffffff1a84ffffffff10c0fff",
  "fffffd89faff5995f1f808f10a0ff10802f14b04f10840ff4a40f9c88af1a9ffff4ff2f9888aff6f6ff9c8",
  "88f11f11fffffff10900f1f915fbaaaaf11931f10800g150/110d0fffffff9dc9ff15591f31ff1ff1090ff",
  "3ab2f5ff90f310b4f9ff96f998faf19fbcf138f0f19298f776f6f9dc9ff110f4f11090f11998fffffffffe",
  "fef11f92f554d4fffffff1f0e21ffffffddccff9dd9b9b1f9311f1935ff0821114921ffffff1f88e11b882",
  "3f1a8ef1f0f23190821776ee7b9c8a9111f2bf1082911fd21f119f59bc8a991f821131931g150/350c98ff",
  "ffffbd88fa375991b9f898b1088ff30880f149843188c0bf88c8f54cc6f1f8ca394f87390880777ee6b9f9",
  "c8710f80310a89310b823159ffbb88aa71f8a0311880ffffff554c4ffffffffd89fa15591139fa00110f00",
  "ff08f0ffffff1108401f195115084291a8c855ff46f908807f6e6699caf8ffffff1108f899898811195f9b",
  "888f111b31110e01g20/baffffffff33faaffffffff73b3f336b2fffffff3f2e6f33af2f3baaefbbafaf3b",
  "2a2fffeeefbbfaaff72fff332affffffff333b3fbfaaaf3b2a2f3b2a2g151/999c89ffffff9d9cfa9fd9d9",
  "fdfdcc9988f8fd999f99c9c8ffffffffd9dd998cca9fe8c89f8f8e998888fffeee99c888bbaffa9f888899",
  "8bf89999bd9b999999a8a8998889ffffff73fcffffffff9ff8ff17f9ff31f8ff99f8fff1f8ff11f9ff15f8",
  "ff1ff8ff11f8ff51f8ffffffff99fcff77feffd9ffff1fffff33faff3bffff11f9ff9bf8ffddfcff13fcg2",
  "0/9fc8fa1f5b11bbf888334800ffffff736b2257fe44ffffff13fa0213e9c9134f821b4f00776e669bca89",
  "134f00935f19134948135915dbc888134820134800ffffff3f2e22ffffffbffafabffbbf3ffa22ff2a22ff",
  "2bf23ffbf23f2a723f2a623f2afa3fbeea3f2f233f2a22ffffffbfeaaa3fff2g13/3f3b77bfaaaa3f2a223",
  "f2a33ffffff55ce44fffffffdcefeffdf5d7dfe4457cf44f5ee4455dff5fddecc5fce4475ce4655eeccf5c",
  "f46ddce4477ee66ddfece55df6455cecf55cf4455ff57dfceccddceec57ce44ffffff3fff20ffffffff9bf",
  "a3f59317ff820bf98a8ff19b37f7f663f19713f18623f18a63fb8e8bf9ffa7f18207f7e66bfd8a83f1f21b",
  "f182f3ff920ffffffbfb8aa3f9c203f1a21ffffff"]

/-- Packed bitset 67 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask67 : Nat := sunMask% [
  "332e2g13/377b3f33fa223f2a22f77f77ffffff332a623f2f62332a2233aaea332f22bbaaaa776e66bbeaa",
  "a332f22332a2a332b22f33b37bbbbbb332a22bbaaaaffffff998c98ffffff9d8cfa9dddf9b9fc98bbaebaf",
  "98c9899cd98bbaefaff8cd899fc9affffff998f9a998c98ffeefe99cc98998f98999d99998d98999d9fdfc",
  "cdc999db9998f98ffffff7f4f44ffffffff88fa7f5d557ff8007f0f00ff08f07f4d447f0840ffffff7f080",
  "2ffffff7f0f027f08007f6e66ffc8887f1f117f0f08ffffff7ff915ff888f7f19317f08f0ffffff1f1c00f",
  "fffff9d98fadddddd3ff800111800ffffff1159003f3b73ffffff99988a11b8c8111f02191800777e6f99d",
  "8f8ffffff111f081119001119f59bff889998a8111ff0ffffff9b8c8fffffff9f99ffffd99fbbf88f9b8f8",
  "ffb888f9bc98fbbaaef9f88ffdfcccf9ba8cf9b8f8f9b888fffeeefbbeaaf9b8fff9b888f9b898fffffff9",
  "b888f9b8faf9b8f8fffffff5dcf4fffffff9d88fffdd9df39f95f19884ff9884f19c94fffffff1f884f198",
  "84f3baaef998fcf19ff4f7fee6fddfccf198f4f198f4f1989ff19995f9b88cfff88ef19995fffffff333f3",
  "3ffffffbfaafaf77b33bbfaaa332a22f32a22336b22f33b733f2a62332a2277ffff332f223b2a22776e66b",
  "beaaa33ff22332a2a333b3f333b37bbaaaa332a22bbafaaffffff110c20ffffffddccfe9dd9b975fc64554",
  "c64f10820114920110860ff0f6011082255ecec110f221f08f0776e6f99c8a8111f3f1108289989a8fffff",
  "f9b88a8110820111931ffffff1f1d91g18/3ff9911f1991ff19911f59915f5dd51f19d11f19f31fb9d91f1",
  "f931f19917f7ff79fd9991f1ff11f19993f3bb39f999ddfdddd1f19b11f1991ffffff332e22ffffffffeef",
  "e377b3333fa22bbaaaaf32a22336b2f3f2a6fbfafea332a22f3aaef332f22fbfa22777f77bbefaf332f223",
  "32a2a332b22333b3fbbaaaa332a2fbbaaaaffffff110c00fffffffd88fa9dd9f931f800110800ff0800114",
  "f00332a623f2a6211080211a8c8554f46190800776e6699c888998f88554c4c11090099999f9b888811082",
  "0110800ffffff555e45ffffffdddeff555f5575fe45fffffff55e45555f45555e455f5e45555e4f55fefd5",
  "55f47fd5e45777e67fffeef555f45555f5d555f45ffffffdfdecd555f7f777e67g151/10f00ffffffbfaff",
  "a15ff1131ff009f8f88f10ff01f4f00110f401f0f40110f0f11ffc8f10f02190f00776f66ffffff5f4f441",
  "f0f08f10f00111f15fb8f88332f22110f00g25/5f911f1f80ff3aa22f1a800ffe900ffffffffa8f0f3aa22",
  "f1a8c8f1aff2f9a800ffeeeefffffff1ff00f1ff08fdedcff1b915fba888fffffff1a80ffffffff10c0fff",
  "fffffd88faff5911f1f800f1080ff10800f14900f10840ff0840f9888af1a8ffff0ff2f98888f76e6ff9c8",
  "88f11f11fffffff10900f1f915fbaaaaf11931f10800g150/110d0fffffff9d89ff15591f31ff1ff1090ff",
  "32b2f1ff90f11094f1ff94f998f8f11f9cf110f0f19090f776f6f99c9ff110f0f11090f11090fffffffffe",
  "fef11f92f554d4fffffff1f0c21ffffffddccff9dd9b931f9311f1931ff0821114921ffffff1f086111082",
  "3f1a8ef1f0f23190821776e6799c8a9110f21f1082911f921f119f59b88a911f821111931g150/310c80ff",
  "ffffbd88fa355991b9f88831088ff10880f149803108c0bf88c8754cc6f1f8c8310f82390880776ee6b9f8",
  "88310f803108883109803119ffbb888831f8a0310880ffffff554c4ffffffffd88fa15591131f800110f00",
  "ff08f0ffffff1108401f195111080211a8c855ff46f90800776e6699c8f8ffffff1108f89989881119159b",
  "888f111931110800g18/bfaaffffffff33fa2ffffffff33b3f336b2fffffff3f2a6f332f2f33aaefbbafaf",
  "3b2a2fffeeefbbeaaff32fff332affffffff333b3fbbaaaf332a2f332a2g151/998c88ffffff9d88fa9dd9",
  "99fdfccc9988f8f9999f99c988ffffffff99d999888a9fa8c89f8f8a998888ffeeee99c888bbaffa9f8888",
  "9989f899999d9b99999988a8998888ffffff11fcffffffff9df8ff15f9ff31f8ff99f8fff1f8ff11f9ff11",
  "f8ff1ff8ff11f8ff11f8ffffffff19f8ff77feff99ffff1fffff33faff33fbff11f9ff9bf8ffddfcff11f8",
  "g20/9fc8fa175911bbf888134800ffffff336b2257fc44ffffff13f80213e8c8134f021b4f00776e669bc8",
  "88134f00135f191349001359159bc888134820134800ffffff3f2e22ffffffbffafabffbbb3ffa22ff2a22",
  "ff2af23ffbf23f2a623f2a623f2af23faaea3f2f223f2a22ffffffbfeaaa3fff2g13/3f3b37bfaaaa3f2a2",
  "23f2a22ffffff55ce44ffffffddcefeffdf5575fe4455ce44f5ce4455dff5ddcecc5fce4455ce4655eeccf",
  "5cf465dce4477ee66ddfecc55cf4455ce4f55cf4455df55dfceccddceec55ce44ffffff3ffc20ffffffbf9",
  "8fa3f59313ff820bf98a8ff19317f7f663f19713f18603f18223fb8e8bf9ffa3f18207f7e66bfd8a83f1f2",
  "03f182f3ff920ffffffbf98a83f18203f1820ffffff"]

/-- Packed bitset 68 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask68 : Nat := sunMask% [
  "g147/eg29/effffaefebffffeffffffffbffebffefeffffffffbffebffefefffefeg11/effffffffaffebf",
  "bg15/bg25/beff7ffdfffffeg11/eff7f5g15/7ffeg10/1fff7f5cff7f7g11/dg24/affff3ffffff9g10/1",
  "eg10/defffffdfffffffff5f9fffffffffdffffff7g11/beg10/3fffff3ag21/5g11/51g11/befff55g24/",
  "dfffffdffffffffdffffffffdg14/dffdg20/dffdg14/dffffffffdg14/dffdffffffffdg32/dg17/cg14/",
  "dffdffbffeffbffeffffffffdffffffffeg32/9ffeg20/bfbfffffffffbfaeg14/bffafffffffebfffffff",
  "fbffffbefebfaffeg11/effbaffffeg17/effeffbfffbfbfffbffafefffbfeg12/3f5g11/ddffbff9ff7ff",
  "ff57ffff7ffffff3f5ff5ffddfdff7g17/7fff3f39f57f7g23/9fffffffffbfbbg10/59f5ffffff9f9g26/",
  "d9ff9fffffdfdffdffddfddfdff9dffbfbfffffffff9fdfff9fbffdg12/dfdffdg12/df9ffdfffffffffbf",
  "fbg155/158ff5ffffffffeefeddfdff77fff7ffffffff0cf41f5ff437fbffffbef63feef6ffeeffffffff5",
  "d7df4g12/dfdffff5edfcf72ff6fffffffffefffffffff5f9fffffffffd5ef5g21/efdffffffff5ff5ffff",
  "f5ff7ef7ffffffff7efffffeffff5ffffd5ff5fffef7g13/dfffdfddff5ffffffffdfffff7g161/2ff7fff",
  "fffbfbfff37ffff7ffff7bffffefffffefffffff76ff6ffffff372fffbfffffff3ff67f7ff677g12/eg10/",
  "7ag11/affeff2ff6g37/5fffffffaf6f7fef6g21/efefffbfffffff6fdfff7fffefeg11/cg13/7fff7fff8",
  "fefffffff5f9fffffffffd2g11/8ffefff9fffdfefdfdfbffff08f6g20/eefeffabffff5ff6fd98feg14/d",
  "ffdg13/dfff5ffaafeg306/df8ff5ffffffddceff9df9fff5fff5fff9f7ff19f5g12/9f9ffdbfaef7fffff",
  "fff3ff7bf3bf7f77ff7g13/5effff5fff5f5bfff9fcafffffef79759f5g153/efdfffffffffefe7fffffff",
  "fefdfffefffffef4fffff6fffffffffefcfffff6g11/77ffef6fffff7g11/cg11/67g10/efffef77ffff5f",
  "fffff75g11/dg10/7dfff59dg16/17ffff9ffff53ffff7bg12/dfff5g19/5fffdfdfffd3fffff9g10/77df",
  "ff5g21/effffffff77g11/73bffbg13/7eff37ffffbfafffbfbfffff3afffffeg15/7g24/2affbffbg152/",
  "dfbefdffffffffbefedg10/dfdfafeg11/eg11/dfffefeffeafefffffefdb9fcg14/effeffffffffeffedf",
  "fffddfb9ffffaafedff9g20/9ffffffffbfffdfeff9ffafffffbffbfffff9dfbff9ffefffffeg15/dfffff",
  "ffeg26/9fffffdffeffffffff9g23/9fddff9ffbfffffffd37fbffffffff7f7ff757fff5ffffff77ffffff",
  "fbffffffff3f7ff7777ff7ffffffffdffdfffffdf77fff1f5g12/bg14/bg11/bfffffbffbff7ffff7fffbf",
  "7ff7ff7bffff7g12/3f7fffbfffffbf7ff7bf7bf7g30/3f7ff7fffffffffbf73f7bf7fffffff5eef5fffff",
  "ffdcefefffffffffef5f7fff7f7effefddff5ffdffdffdg11/effefffff7fffefff7eff6ffffffffdffcff",
  "fffffdcffcffffffffcfffffeefeffdff5ffffff7g16/eg11/7fffaffffffff7f7ff6ff7bffff7ff67f3ff",
  "7fffafffffffe7f3afeg29/6ffffffffbaffffbffe7f7bf7ffffff"]

/-- Packed bitset 69 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask69 : Nat := sunMask% [
  "g147/eg29/effffaefebffffeffffffffbffebffefeffffffffbffebffefefffefeg11/effffffffaffebf",
  "bg15/bg25/beff7ffdff7ffeg11/eff7f5g15/7ffeg10/1fff7f5cff7f7g11/dg24/affff3ffffff9g10/1",
  "eg10/defffffdfffffffff5f9fffffffffdffffff7g11/beg10/3fffff3ag21/5g11/51g11/befff55g24/",
  "dfffffdffffffffdffffffffdg14/dffdg20/dffdg14/dffffffffdg14/dffdffffffffdg32/dg17/cg14/",
  "dffdffbffeffbffeffffffffdffffffffeg32/9ffeg20/bfbfffffffffbfaeg14/bffafffffffebfffffff",
  "fbffffbefebfaffeg11/effbaffffeg17/effeffbfffbfbfffbffafefffbfeg12/3f5g11/ddffbff9ff7ff",
  "ff57ffff7ffffff3f5ff5ffddfdff7g17/7fff3f39f57f7g23/9fffffffffbfbbg10/59f5ffffff9f9g26/",
  "d9ff9fffffdfdffdffddfddfdff9dffbfbfffffffff9fdfff9fbffdg12/dfdffdg12/df9ffdfffffffffbf",
  "fbg155/158ff5ffffffffeefeddfdff77fff7ffffffff0cf41f5ff437fbffffbef6376ef6ffeeffffffff5",
  "d7df4g12/dfdffff5edfcf72ff6fffffffffefffffffff5f9fffffffffd5ef5g21/efdffffffff5ff5ffff",
  "f5ff7ef7ffffffff7efffffeffff5ffffd5ff5fffef7g13/dfffdfddff5ffffffffdfffff7g161/2ff7fff",
  "fffbfbfff37ffff7ffff7bffffefffffeffffff776ff6ffffff372fffbfffffff3ff67f7ff677g12/eg10/",
  "72g11/affeff2ff6g37/5fffffffaf6f7fef6g21/efefffbfffffff6fdfff7fffefeg11/cg13/7fff7fff8",
  "fefffffff5f9fffffffffd2g11/8ffefff9fffdfefdfdfbffff08f6g20/eefeffabffff5ff6fd98feg14/d",
  "ffdg13/dfff5ffaafeg306/df0ff5ffffffddceff9df9fff5fff5fff9f7ff19f5g12/9f9ffdbfaef7fffff",
  "fff3ff7bf3bf7f77ff7g13/5effff5fff5f53fff9fcafffffef79759f5g153/efdfffffffffefe7fffffff",
  "fefdfffefffffef4fffff6fffffffffefcfffff6g11/77ffef6fffff7g11/cg11/67g10/efffef77ffff5f",
  "fffff75g11/dg10/7dfff59dg16/17ffff9ffff53ffff7bg12/dfff5g19/5fffdfdfffd3fffff9g10/775f",
  "ff5g21/effffffff77g11/73bff3g13/7eff37ffffbfafffbfbfff7f3afffffeg15/7g24/2affbffbg152/",
  "dfbefdffffffffbefedg10/dfdfafeg11/eg11/dfffefeffeafefffffefdb9fcg14/effeffffffffeffedf",
  "fffddfb9ffffaafedff9g20/9ffffffffbfffdfeff9ffafffffbffbfffff9dfbff9ffefffffeg15/dfffff",
  "ffeg26/9fffffdffeffffffff9g23/9fddff1ffbfffffffd37fbffffffff7f7ff757fff5ffffff77ffffff",
  "fbffffffff3f7ff7777ff7ffffffffdffdfffffdf77fff1f5g12/bg14/bg11/bfffffbffbff7ffff7fffbf",
  "7ff7ff73ffff7g12/3f7fffbfffffbf7ff73f7bf7g30/3f7ff7ffffffff7bf73f7bf7fffffff5eef5fffff",
  "ffdcefefffffffffef5f7fff7f7effefddff5ffdffdffdg11/effefffff7fffefff7eff6ffffffffdffcff",
  "fffffdcffcffffffffcfffffeefef7dff5ffffff7g16/e7g10/7fffaffffffff7f7ff6ff7bffff7ff67f3f",
  "f7fffafffffffe7f3afeg29/6ffffffffbaffffbffe7f7bf7ffffff"]

/-- Packed bitset 70 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask70 : Nat := sunMask% [
  "g182/bg21/bg13/bfffbg35/bg71/7g31/5fff7f7fff7f7g11/dg76/7g11/dg59/5g11/5g17/5g25/dg14/",
  "dffffffffdg14/dffdg20/dffdg14/dffffffffdg14/dffdffffffffdg32/dg56/dg41/9g35/bfbg15/bff",
  "bffffffffbffffffffbffffffffbfbg17/bbg32/bfbg27/bg17/bff9g13/7g11/5fffdffff7g17/7fffbf3",
  "bfdg26/dfffffffffbfbg11/5ff5ffffffdg29/9ff9fffffdg11/dffffffffbg13/dfffffbg15/dfdg15/d",
  "f9g171/77fff7g41/777fbfffffff7g43/7g29/7g11/d7ff5g32/5ffffffff5g26/dffffd5ffdfffff7g17",
  "/dffdffdffffffffdg177/bfbfffbg11/bg29/bfbfffbfffffff3ff77f7fff7g37/bg56/7f7g31/bffffff",
  "f7fdg21/dg13/7fff7fffdfffffffff5fdfffffffffdg31/bffff7dg28/bbffff7ff7fffdg19/dg13/dfff",
  "5g312/dffffdffffffdfdfff9dfbg11/bffff3bg16/dfffbg13/3ff7bf3bfff7fff7g13/5fffffffff5f5b",
  "fff9fdfffffffffd75ff5g168/7g58/77g10/7g23/7g18/7ffff7g188/bg35/bfffffbbg220/bg16/dfbg4",
  "5/dbbg32/dffffddfbg33/9ffffffffbffffffff9ffbfffffbffffffffbffbffdg59/9fffffdg35/9ffdff",
  "9ffbffffffff37fbffffffff7ffff7f7fff7g15/bffffffff3f7ffff7fff7g66/bfffffbffbg11/bf7ff7f",
  "ffbffff7g18/bg10/7bf7bg32/bf7g15/7f7g14/5fffffffddg16/7g11/dfff5ffffffffdg20/7g20/dffd",
  "g20/dg14/dg48/7ffff7ffffffff7ff7ffbg15/7f3g32/7ffffffffbfffffffff7f7ff7ffffff"]

/-- Packed bitset 71 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask71 : Nat := sunMask% [
  "g183/efffffffeffffffffbffeg14/bffefffffefffefeg11/effffffffeg48/eg23/eg34/1fffff5effff",
  "7g11/dg76/7g11/dg59/5g11/5g17/5g25/dg14/dffffffffdg17/dg20/dffdg14/dffffffffdg26/dg50/",
  "cg29/eg50/dg35/bfaeg17/efffffffebffffffffbffffbeg19/effbaffffeg20/effffffbfbg27/bg13/d",
  "g20/7ffffffbffff5ffddffff7g21/bf39fdff7g23/dfffffffffbfbg14/5ffffffdg29/dffffffffdg10/",
  "ddffffbdg20/9fbg15/dfdg15/dg173/55fffdg32/5cf4ffffff77ffffffbef6fffffffffeffffffffddfd",
  "fcg12/dfdffff5edffffeg22/5g11/d5ef5g32/5ff5fffff5ff7ef7g15/effffdffffd5ffdfffef7g13/df",
  "ffdfddffdffffffffdg167/2ff7ffffffbfbg20/efffffeffffffff7g15/bfffffff3ff67f7ffe77g12/eg",
  "11/eg11/bffeg51/ef6f7fef6g27/bfffffff6g11/eg11/dg13/7fff7fffffefffffff5g11/dg12/9g16/d",
  "ffffff18f7g26/bbffff5ff7fd98g16/dffdg13/dfff5ffbg309/df8ff5ffffffdddg18/dffff3bf7g12/9",
  "f9g17/7ff7bf7bfff7g17/5effff7fffdf5bfffbg11/d7fff5g155/dg11/eg29/6g11/eg17/77g10/7g35/",
  "effffff7ffff7ffffff77g46/77ffffbg11/bg36/7g10/bfffffbg38/eg21/7bbg17/eg16/bfffffbaffff",
  "feg15/7g198/befeg13/dfefeg11/eg20/eafefffffffdbbg16/eg11/efffdffffddfbg33/9g17/dffefff",
  "ffbffbg11/dffeg29/eg26/9fffffdg35/9fddg14/77g10/7ffff777fff7g15/bffffffff3f7fff777ff7g",
  "17/df77fff9f7g39/bg22/7ff7ff7bffff7g18/bfffffbf7ff7bf7bg32/bf7g15/7g13/eef5fffffffddg1",
  "6/7g15/7ffdfffffdg11/effefffff7fffefff7eff6ffffffffdffcg20/dg14/dg23/eg15/effffffff7ff",
  "ff6ff7bffff7ff6fffffffffefffffffe7f3bfeg38/bfffffffff7ffff7ffffff"]

/-- Packed bitset 72 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask72 : Nat := sunMask% [
  "g177/efffffefefffffeg11/eg21/efefffffeg11/effffffffbg21/bg198/dg59/5g11/5g17/5g67/dg20",
  "/dffdg14/dffffffffdg26/dg50/eg17/dffffffffbg53/9ffeg20/bfbfffffffffbfbeg14/bffefffffff",
  "eg15/efeg20/bag25/effbg12/efefffffeg12/bf5g11/dg29/5ff5fffffdff7g21/bfbbf5ff7g23/bffff",
  "fffffbfbg12/9f7g295/7fff7g33/ef6fffffff7fffffffff6g23/6g19/7fffef73ff7g19/7g11/d5ef5g3",
  "5/7fffff5g26/dffffddff5fffff7g13/dfffdfdfff5ffffffffdfffff7g161/2ff7ffffffbfbg15/bg10/",
  "effffffffeg15/bfffffff7g23/eg11/bg11/affeff2ffeg45/ef6f7fff7g41/7fffffeg11/dg13/7fffff",
  "ff8fefffffff5f9fffffffffd3g35/baf7g26/bfffff5ffffd99g16/dffdg13/dfffdffbeg308/dfcff5ff",
  "ffffdddeg25/7g14/dffdg14/7ffffffff7ff7g16/5fffff7fff5f5ffffffeefffffef7d7fff7g191/7fff",
  "ff6g11/eg23/6fffff7g23/7g11/efffff7fffff7fffffff5g28/bg35/bg12/dg23/5fffffdg10/9g38/eg",
  "21/7bbg16/7fffffffffbfafffbfbfffffbag46/2affbffbg152/dfbefdffffffffbeg15/dfefeg11/eg11",
  "/dffffffffeffefffffffdbg17/effeg20/bbffffaafedffbg38/bffefffffbg17/eg56/dfffffdffeg32/",
  "9fdg15/bg13/7ff7dffff7g24/bffff7ff7g11/dffdfffffdffffffdf7g39/bg22/7fffff7fffff7g18/bf",
  "ffffbf7fffbffbf7g32/7g12/bf7bffbf7ffffffffeff5g25/7fff7f7fffffffff7fffffdg14/effeg14/e",
  "ff6g11/cg20/efffffeefefffff7g53/6g11/6g20/bafeg29/7ffffffffbbffffbffefffbf7ffffff"]

/-- Packed bitset 73 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask73 : Nat := sunMask% [
  "g204/bg13/bg83/bg59/5g23/dg24/bg51/dg71/5g11/5g17/5g40/dg26/dg20/dffdg14/dffffffffdg14",
  "/dg11/dg32/dg38/bfffffbg11/dg41/9g23/bg11/bfbg15/bffbg26/bfbg18/bg62/3g17/bff9ffffffff",
  "7g25/7g17/7fffbffbff7f7g33/bfbg12/dffffffffbfbg27/bffbg26/bg11/bg215/77fff7g18/7ffff7f",
  "fffffffbff7ffffff77fffffffff7g23/7g19/7g29/7g11/d7ff5g47/7ffffffff7g11/5ffffdfff5fffff",
  "7g17/dg182/3ff7ffffffbfbfff3fffff7ffff7bg22/7ffffff3fbfffbfffffff3fffffffff7g37/bg46/5",
  "fffffffbf7f7fff7g37/dfff7g17/dg13/7fffffff9fffffffff5fdfffffffffdg23/dfffdfffbffffbbf7",
  "g26/bfffff5ffffdfbg16/dffdg13/dfffdg312/dffffdffffffdfdfffdffbfff5fff5fffbffffbbf7g18/",
  "bffff7ffffffff3fffbffbf7ff7ff7g13/5fffffffff5f5ffffbffbffffffffd7fff7g168/7g22/7g23/7g",
  "17/7fffff7g23/77g29/75g11/dg10/7dffff9g29/3fffffbg36/5g10/7fffff9g11/7dg48/bbg20/3ffff",
  "fffbfffbfbffffffbg206/dfbg11/bg14/dfdfbg45/dfbfdg30/dfffffffbbffffffffdg23/9ffffffffbf",
  "ffdffff9ffbfffffbg74/dfffffdg11/dg26/dff9g10/dg23/5ffffff7g17/bffff7g17/dg12/5f7g39/bf",
  "ffffbffbff7ffff7fffbf7fffff7g20/7fffbfffffbf7fffbffbf7g30/7f7g15/7g16/5g23/5f7fff7f7g1",
  "5/dg47/dg35/7g39/bg25/77fbff7g15/bg31/7ffffffffbbffffffff7ffff7ffffff"]

/-- Packed bitset 74 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask74 : Nat := sunMask% [
  "3f3e7g19/7ffe7e3ffffaff7f7fffffffbf3a7b3f3f7affffffbfbffbffff7fbfbefa7fff7fffffff7f7ff",
  "affff7e7f3bfaff3f7fbfbbfbffffffbg11/df9fddffffffff9efag11/afffefbfffefeffcfd8bfeefbff9",
  "ff8g14/dfdfdfcefefffefeffffffdfdffaffffffffafdc9g17/9ffffdg152/1c78ffffffff9afafffffff",
  "ff858f7fc5afffffff15bd8ffff7bg19/53fdff93ef8f77f7g14/5df7cff1958f11ffdfbfffef99dg26/df",
  "ddg11/cffdfffffffecffffcdffffeeffdfddg14/dfdfffdfccfffffeffffffffdfcfffffddffdfcg11/ec",
  "ffffcfffdg24/d9dg21/bfcdg13/df9cdfffffffbbag10/9ffffffeeffffffffd9cfdfdfcfff999fff9ddf",
  "ffdfcedfffadg26/bfbeg13/abbfefffbeffefbebfffbbbfffffefag18/bfaafaffefffffffffbbfffffff",
  "ffebbbbffbbbbfffbfafafbfafabbg10/1f4e7fffffffdfdcfeffffff7ffcfc7ffe7fff397dff49781f0c7",
  "dff1f7fffffffffeffeffffff1f08f87f7effffffff1f5f7f5fcdfc9f99faffffff9f88f8ff4878fffbfdg",
  "150/37fe7eg11/effffff73fa7efffffffbfafef76fff3f2a7fbffffeg24/777f7fffffff337f7f77effe3",
  "32bfeb3bb7fffeefefb3b7fbbg10/91fcf8g19/9ff5affffffff4c5cffffff77ff7f7ffa7affffffbfffff",
  "d55fff1909fcg12/dbdfd9f5ed7c332b7abbbbffffaadff94af8f3fbdffffffffd7e5dfffffffffeffffff",
  "fffdfe5ffffffff77e5df77f5dfffffffffeg15/dfffffd7ffdff7e7ffffffff77f7ffffffff5ff5dfffff",
  "ffffefdf57f7ff7g159/affffffbffffaffffff71fff99ffffefffffeffffffdfffff3ffffaffffffbbfff",
  "bf7ffff1dfff8fffffeffffff7ffffefffffff9g11/bfffaf3fffa99g35/5f9dff3ff7ef7fd5dffef5g20/",
  "bbffff5bffffbbbffffeffefffffff3ff7dg13/1bf7fffa9defffffff1fbdffffffff93d5ffffffffd9ffb",
  "fffffffbf859f9fe5ffb1adfff7f7g20/bbfffff5ffff998fbff7f7ffffffff9dfddg13/dff7dfbbafbfbf",
  "b7bf9fbddg294/1f9ef9ffffffdddcfffffffff3f9f91ffdffff08fdg12/1f9g15/1f5fff3b7afb776efff",
  "fffff1f5ffbf5cffd93fdf9f11bfdbbeafbf3fafb13fbfdg152/6fdcg11/eg10/dcffffffff7fddff6fddf",
  "fffddffffdcg12/7f7fff7f6ffc7f7ffeffffff7f6fff7feffd7fffdeff7fffffeffefffffc7fffdffffff",
  "ff5fc5fffffffff99faffffff79fff837fffafff8fcffffff732a7b1f595fffffffbfeffafffffff908ff7",
  "f6e7eg12/55edff9989d8b91b7fdfccdg33/baffffffff73fafffffffff73bfff3fb7fffffff3f3f7fffff",
  "ffbbafffbfbfff3b2affffeefffffffff76fff77eg15/bfabfffb2a7fbbfbg152/d99cd9ffffffdd9cfaff",
  "fffffdfddcdffcfafffffff9cdd8fffffffffdddg18/d98ffffffefefffffffbeffadfcffcdbcffadf9ffd",
  "df9dd9fbaefadbffdffffffffbfeg11/afffffffff9faff9ffefffbfafff9fbffffffffdffefffffffffbg",
  "10/99fffffffeg20/bbffff9bfbff9bfafffffffffbg22/9fd8fafffffffbf8f833fcfafffffff36bfb57f",
  "efdg12/bbffff775fff1b4ff87f7fffffffff334ff8ffdffd376bff93fbfddfcffaf348f813fbfdffffff3",
  "ffe7affffffbffafaffffff7fff7efffe7afffbfefffffag18/bffffb3fff7f3ffafeg30/bffbfffffffef",
  "ffafa3ffbffffffff55cefcffffffffdfffffffff7ffe7c57ff5ff7ee5dffffffffdffd5fde5dffffffffe",
  "fffffdf5fffeeff77ef7effffff55ff7cg18/dfceddffffff7ffffdg20/bffafffffffffb7abffefaff3bf",
  "fff7f7e3f3b7fbf7b7effffffbfbg11/bafafffffeffffff3fff7bffff7g13/bfbafaffbffa3ffbfffffff",
  "f"]

/-- Packed bitset 75 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask75 : Nat := sunMask% [
  "3f3e7g19/7ffe7e3ffffaff7f7fffffff3f3a7b3f3f7affffffbfbffbffff7fbfbefa7fff7fffffff7f7ff",
  "affff7e7f3bfaff3f7fbfbbfbffffffbg11/df9fddffffffff9efag11/afffefbfffefeffcfd8bfeefbff9",
  "ff8g14/dfdfdfcefefffefeffffffdfdffaffffffffafdc9g17/9ffffdg152/1c78ffffffff9afafffffff",
  "ff858f7fc5afffffff15bd8ffff7bg19/53fdff93ef8f77f7g14/5df7cff1958f11ffdfbfffef99dg26/df",
  "ddg11/cffdfffffffecffffcdffffeeffdfddg14/dfdfffdfccfffffeffffffffdfcfffffddffdfcg11/ec",
  "ffffcfffdg24/d9dg21/bfcdg13/df9cdfffffffbbag10/9ffffffeeffffffffd9cfdfdfcfff999fff9ddf",
  "ffdfcedfffadg26/bfbeg13/abbfefffbeffefbebfffbbbfffffefag18/bfaafaffefffffffffbbfffffff",
  "ffebbbbffbbbbfffbfafafbfafabbg10/1f4e7fffffffdfdcfeffffff7ffcfc7ffe7fff397dff49781f0c7",
  "dff1f7fffffffffeffeffffff1f08f87f7effffffff1f5f7f5fcdfc9f99faffffff9f88f8ff4878fffbfdg",
  "150/37fe7eg11/effffff73fa7efffffffbfafef76fff3f2a7fbffffeg24/777f7fffffff337f7f77effe3",
  "32bfeb3bb7fffeefefb3b7fbbg10/11fcf8g18/79ff5affffffff4c5cffffff77ff7f7ffa7affffffbffff",
  "fd55fff1909fcg12/dbdfd9f5ed7c332b7abbbbffffaadff94af8f3fbdffffffff57e5dfffffffffefffff",
  "ffffdfe5ffffffff77e5df77f5dfffffffffeg15/dfffffd7ffdff7e7ffffffff77f7ffffffff5ff5dffff",
  "fffffefdf57f7ff7g159/affffffbffffaffffff71fff99ffffefffffeffffff5fffff3ffffaffffffbbff",
  "fbf7ffff1dfff8fffffeffffff7ffffefffffff9g11/bfffaf3fffa99g35/5f9dff3ff7ef7fd5dffef5g20",
  "/bbffff5bffffbbbffffeffefffffff3ff7dg13/1bf7fffa9defffffff1fbdffffffff93d5ffffffffd9ff",
  "bfffffffbf859f9fe5ffb1adfff7f7g20/bbfffff5ffff998fbff7f7ffffffff9dfddg13/dff7dfbbafbfb",
  "fb7bf9fbddg294/1f9ef9ffffffdddcfffffffff3f9f91ffdffff08fdg12/1f9g15/1f5fff3b7afb776eff",
  "ffffff1f5ffbf5cffd13fdf9f11bfdbbeafbf3fafb13fbfdg152/6fdcg11/eg10/dcffffffff7fddff6fdd",
  "7fffddffffdcg12/7f7fff7f6ffc7f7ffeffffff7f6fff7feffd7fffdeff7fffffeffefffffc7fffdfffff",
  "fff5fc5fffffffff99faffffff79fff837fffafff8fcffffff732a7b1f595fffffffbfeffafffffff908ff",
  "7f6e7eg12/55edff9989d8b91b7fdfccdg33/baffffffff73fafffffffff73bfff3fb7fffffff3f3f7ffff",
  "fffbbafffbfbfff3b2affffeefffffffff76fff77eg15/bfabfffb2a7fbbfbg152/d99cd9ffffffdd9cfaf",
  "ffffffdfddcdffcfafffffff9cdd8fffffffffdddg18/d98ffffffefefffffffbeffadfcffcdbcffadf9ff",
  "ddf9dd9fbaefadbffdffffffffbfeg11/afffffffff9faff9ffefffbfafff9fbffffffffdffefffffffffb",
  "g10/99fffffffeg20/bbffff9bfbff9bfafffffffffbg22/9fd8fafffffffbf8f833fcfafffffff36bfb57",
  "fefdg12/bbffff775fff1b4ff87f7fffffffff334ff8ffdffd376bff93fbfddfcffaf348f813fbfdffffff",
  "3ffe7affffffbffafaffffff7fff7efffe7afffbfefffffag18/bffffb3fff7f3ffafeg30/bffbfffffffe",
  "fffafa3ffbffffffff55cefcffffffffdfffffffff7ffe7c57ff5ff7ee5dffffffffdffd5fde5dffffffff",
  "efffffdf5fffeeff77ef7effffff55ff7cg18/dfceddffffff7ffffdg20/bffafffffffffb7abffefaff3b",
  "ffff7f7e3f3b7f3f7b7effffffbfbg11/bafafffffeffffff3fff7bffff7g13/bfbafaffbffa3ffbffffff",
  "ff"]

/-- Packed bitset 76 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask76 : Nat := sunMask% [
  "g161/bg15/efffffefffffffag11/ag20/eefefffefeg11/affffffffeffeg18/bg157/5eg10/deg17/cg4",
  "0/7fffff7effff7g23/5fffff5g11/ddg28/ddg14/dffffffffcg10/eeffffddg16/dfffdfcffffffeffff",
  "ffffdfcffffffdg22/dfffdg25/dg24/cg14/dfddffffffffbfeg27/dfdfffffeg11/dfffdfdfffffedg26",
  "/bffeg17/efffbfffefffffffffbfffffffag20/eeffffeg20/efbffffbbfffffbfffafbfag14/3f5g11/d",
  "g15/7g13/dff9ffddg28/7dfd7f7g23/dffbffffffbffffbfffffffffbfdg294/91feg34/dcfcffffff77f",
  "ffffffefeg14/7fffddcdfcg12/dbdffffdedfffbeffeg13/94afff3fbfffffffffd7eg33/7fffdf7fffdg",
  "31/d7ffdff7eg21/5fffdg11/df57g164/affffffbffffeg17/efffffeg24/bg11/7ffffeg17/efffffffb",
  "g11/bfffaf3g51/ef7g51/eg11/dg13/7fffffffffefffffff5g11/d7g11/dffbg13/dfffffbdag34/5fff",
  "fddcffff7g10/9dffdg13/dfffdfbfffbg306/dffeffffffffdfdcg17/dfffffbg14/9fdg17/5fffff7eff",
  "f76effffffffbffffbfdeffff3fff9ffffffbbfffbf7feff93fbfdg155/eg11/eg23/dg17/eg18/7fffff7",
  "ffffeg23/eg11/efffffd7g12/5g15/eg12/77fffefffbfdffffff73faff9g11/bffffefffffffdfeff7ff",
  "efeg13/dfffffdfffcbfffffdg38/eg21/7fbfff7g12/7g23/6efffffeg39/b6afffbfbg152/dbfffbffff",
  "ffdffefeg12/dffefag11/ag31/deffffffefefffffffbeg10/beffadffffdfffffbfbeefffbg40/dffeff",
  "fffbg14/dffeg20/dffffffffeg21/bffff9bffff9bg11/bg22/9fddg14/77g16/57g34/7f7g10/bdfffff",
  "ffff777fff9g12/bf9g14/3ffffbg29/bg11/bg18/bfffffbg41/bg14/bff3g12/5cefeffffffffdg16/7g",
  "18/dffdg14/eg11/eefff7effefffffffdfffcg20/dffdg11/dg23/ag15/eg13/eff7bffff7ffeg21/efeg",
  "17/bg30/7g11/"]

/-- Packed bitset 77 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask77 : Nat := sunMask% [
  "bg53/bg11/bg29/7g11/7g11/bg11/bg11/dg16/bg29/9g11/bg36/dffffbg11/dbg17/9ffffdg306/dg44",
  "/dg38/dffffffffdg26/dg65/dffdffffffffbg29/dg11/b9ffff9dffffdg35/bg30/bfbfffffbg44/bbg1",
  "0/bbfbffbffbfffbfffbffffffbg11/9g11/dg17/7g17/9ffdg44/1ffffffffdfdbff9fbffffff9fffffff",
  "fbfbfffbfdg193/7ffff3fffffbg41/3bg10/3bfffffbg11/bffffbbg10/d9fdg62/bg29/dbfffdfffdff3",
  "bfbffbbfbfffffffffbfbfffffbfffffffffdg41/7fffdg25/dg39/dg13/7g208/dfffffbffffbffffffbf",
  "fffbg24/7g24/bfffbf3fffb9bg41/7g41/dg41/5g17/5g27/bg79/bg27/bfbfbfbfbfbg296/bg53/bg17/",
  "bg23/bffffbfffffffbfffbg13/3fffbb3fbg205/dfffffdg12/7g23/7g34/dg171/bg27/3fbg83/bfffbf",
  "bg153/9fffbffffffdg20/dfffffffff9fdf9fffffffffdfdg37/bg15/bg11/bfbfffbfbg166/9ffbg14/7",
  "ffdg14/5g17/bfffff7g23/bg20/bg11/dg14/bffffbg41/bg18/bffffb7g41/bffbg11/bfb3g11/ddg28/",
  "77g21/dg42/ddfffdg30/7ffffdg23/bg30/3ffbffbg41/3ffffbg18/bffffbfffffbg12/"]

/-- Packed bitset 78 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask78 : Nat := sunMask% [
  "g144/dfdffdg11/bg11/efffeg12/dcbfeefbfffff8g16/dg19/dfdffbffffffffefdcg18/9ffffdg153/c",
  "f8ffffffffdafafffffffff8f8fffcdfffffffffdffffffffbg22/dg27/dffdffd9faffdg41/dg12/cg16/",
  "cdffffeffffffdg14/dg23/dfcfffffddffdfdg17/cfffdg77/bbeg27/ddcfffffcg23/edg160/6f7g10/e",
  "fefffffffffcfcfffeg14/df4c7g15/effeg24/dfdfffffeffedfddfeg14/48f8fffbfdg294/d1fcfcg51/",
  "b7effffffbfffffd5g22/dbdffdf7fd7cbb6b7eg14/5afcfffbdffffffffd7eddfffffffffefffffffffdg",
  "17/7fffdfffffffffeg15/dg38/ddg14/7ffff7g179/1g22/dg17/bbfffff7g95/5f9ffffff7fffffffffe",
  "fdg68/7g17/1fbfffffffffb7g22/bg41/bg29/bg31/bfbg303/eg11/eg87/7eg11/7g12/efff7g299/5fd",
  "5fffffffffdbfffffffffdfffff7g22/bff95fffffffbg35/d7fdff99d9dfffdf7g40/afffffffffbfag15",
  "/7fbg12/7g70/afffbfbg153/bfffbfffffffddg10/dfffdg13/ddfd9g10/ddg37/bg33/bdbg166/bfdafe",
  "fffffffff8f8fffdg14/dg17/bg29/bfdff9fffffdffffffdffffdffffffff4cfc9ffbfdg21/afag11/eff",
  "feg13/ag18/bffffbffff7g52/afabffbfffffffff5fffdg25/7ffdg18/dffff5dg16/5g19/ddfffdg35/d",
  "g23/afffffffffbfag18/bffb7fbffb7eg41/bffff7g24/ag12/"]

/-- Packed bitset 79 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask79 : Nat := sunMask% [
  "g144/df9ffdg11/bg15/efbfffefeffcffcffffffff9ff8g14/dfffdfcefefffefeffffffdfdffbfffffff",
  "fbffddg17/9ffffdg152/1eg10/deg15/7fcfffffffff55bg28/3ffffbbg22/5ffffff3ffff55g41/dg23/",
  "efffffefffffefffffdg17/dfffdfcg15/dfcg29/dfffdg50/eg17/dffffffffbg20/effffffffdfffffdg",
  "17/dffefffffdg26/bfbeg14/bffffffbfffeffebfffbfbfffffefag20/aafbg12/bg12/bbg10/bfefafff",
  "ffbg12/bf5g47/ddfdff7g21/bfbbf9ff7fffffffffbg13/bffbffffffbfbbg11/bfdg294/91fff8g32/ee",
  "fefffffff7fffffffffag18/ddcdfcg12/dfdffff5fdfcf33ffbffffffffaaffff4afaf3fbfffffffffd7e",
  "fdg31/7fffff7fffdg31/dfffdff7eg21/5fffdg11/dff7ffff7g159/ag24/bffffefffffeffffffdg10/b",
  "ffffffbffffbg17/eg19/9g11/bfffafffffag47/ef7g36/bffffbbbffffeffeg25/7ffffffabfefffffff",
  "1fbfffffffffd3g11/bffbg20/bbg28/bg10/999fbff7g11/dffdg13/dfffdfbbffbg306/dfdefdffffffd",
  "ddeg17/dg22/dg15/df5g10/76effffffffdfdffff5effff7fffdf5ffffffeefffffeffd7fffdg167/eg41",
  "/eg23/eg41/eg19/5g15/bg12/b7fffbg18/bg11/bffffbfffffff9fbg20/d5fffffdfff9ffffffdg38/eg",
  "21/7fbfffffbg20/bfffffbffffffbfafffffeg41/affbbfbg153/bbefbffffffdd9ffbg15/efaffffffff",
  "effag11/dg19/9affffffefeffffffffeg23/9ff9ffaefadbg166/9fdg15/bffdg10/7bffdg29/bfffffff",
  "7g11/dffdfffffdffffffdg13/ddg26/bffffbg17/bg11/bg18/bffffbbfffffbffbg47/bfbbffbg10/eff",
  "cg25/7fffff7eeg13/dfffeg10/eg17/effeffffffdffffdg20/eeg13/dg23/ag29/efffbfffffffeg21/a",
  "fag39/bfffffffafffbffffffff"]

/-- Packed bitset 80 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask80 : Nat := sunMask% [
  "g146/9ff9g11/bg11/effefffffffbeffcfdcffeffag20/df9fffcfdfffeffeffdfbfffcfbbffffffffbf9",
  "dg14/dff9fffff9g21/eg11/effff7f7fffbfffffff7fffbf7g21/3fbfffffffff7f7g11/bg22/effff3ff",
  "ffffeg11/efaffffffff9afafffffffffcfafffccg15/3f7bg16/eef53f9ffffffff77f6ff9dg10/3ff2af",
  "b39fbf55dfffbff8g12/ag20/dg12/effffefffffefffffcfffffeg23/dfffffcefffffeffffefffffcfff",
  "fffeg16/deffffcg16/ddfcfffffffffbag15/dcccfffffeg26/bafeffffffff9ffdfffeeeffdffcfffcfc",
  "fffffeg16/bcfffa9fff9f9dffffffff33f3bffffffffbeg13/af76f6ff3bf3bf7eb3ff37f7g20/77f3fff",
  "aaabfffffffbefafffffbbfffa2ffb3f3ff77f7ffbaeaaffbffbg14/6e7afffffffffefefffffffffcfcff",
  "6eefffbf7bffffffff2f6eg14/efeeffffffff8af9ff6eefffffafffdfbffffbaaffb9fbffffffffbaafff",
  "48f8fff9b9g298/88g23/affffffffefeefffffffbafeag13/bafcdfddfdff9898dffeeeff9cf8fffcf9ff",
  "fffeef9b9f9ffddffffaa8cfffafaf9f998fffffff55ecdg21/efffffffff7ffeffffffdg23/df55fdffdd",
  "ffdg10/eg14/dffddffffffffdfedff5ffff7ffeg152/38f88g19/9fff9g11/effffffff8fc8g13/bffd9f",
  "fffbff9cfa9ffefeeg10/efffffag14/b8fc8ffbffag37/5fdffffff7ff7ff3ffffd1g56/3ff2ffdfddff7",
  "ffffffffdffffffff1fbcffffffff93f1ffffffffdbbfbfffffff9ffffff5f5ffbbffbff7f7ffbfffbg13/",
  "bbg10/9999bg14/df99fffffffdfd5dfdfd7dfbbffbfffbfbf9f999g151/3g11/dfbfffffffff1g11/3fff",
  "ffffdfff3g17/bfffff7fffffbf9fffffffffdg17/df9g17/9g16/6efffffffffddeg16/7dfdg32/efffff",
  "5g10/76efffdcfffffdffff7fefffdfdfdf55dfdffeefffffefff7fdfdg295/5df5ffffffffd9bfbffffff",
  "f9fff9f7ff7fffbg28/bbfd9fffffff9d999fffffff9dg10/3fbfbf9f999ffdd7fffdfffff9ff9f5ffddg2",
  "1/afffffffffbfefffffffff7fffff7fbg21/bg11/bfafffffeg17/bg17/bfffffafffbfag153/bbfbbfff",
  "ffffd9ffbfffffffdfffdfddffdffbfbffddfd9g22/ddfffffff9bf99fffffffddf9ffffffbffffbbg14/d",
  "fdfffbffbf9ff9g165/dafefffffffffcf8ff4c7dffffffff6b3affffeeg20/7fbfffffa9ff7f7fffefaff",
  "fcfb9fffffbg10/7dffcfeeff4cfcfff9b9g21/afag11/effeeefffaffafffffaff7f7ag14/bffbff3f3ff",
  "fabag33/7fffffafaaff2afafffbbbfffffff5cffcg21/efef7cfcdf7ef6ffffffffddfccg14/effcffdf5",
  "fffffffffeffefdffcfffdfedg13/dff7fffeeeffffffff7feccg23/ag23/bffff7effff7bg16/eeffffff",
  "fffaebffffeeffffefffffebfffa6g16/beafffffafffafbffffff"]

/-- Packed bitset 81 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask81 : Nat := sunMask% [
  "g146/9ffdg23/eg11/effcfdcffeffag20/dfdfffcffffffffeffffffffdffbffffffffbfddg45/eg11/eg",
  "46/3g11/7f7g34/effff7g20/ag23/bg22/7bg22/dg26/7ff7efffffbf5fffffbg36/dg12/eg10/efffffe",
  "fffffeg23/dfffffcefffffeg10/cg23/deffffcg102/eg12/dg23/dffffdg28/bg14/bf7fffff3ff7bf7f",
  "ffff37f7g21/7fffffbbfbg25/b3f7g18/bg14/6f7afffffffffeg11/cfcfffeg16/affeg26/aaf9ff7eg1",
  "9/effbbfbffffffffbg12/9g301/9g23/affffffffeffefffffffbbffbg25/989fdfffeg10/dffffffffef",
  "9b9f9ffffffffaffdfffffffbf9fffffffffd7eddg21/efffffffff7fffffffffdg31/dfffdg25/dfffdg1",
  "1/dfffffff7g156/aff8g23/9g11/effffffffaff8g13/bfffbg17/eg31/baff8ffbffag37/5fdffffffff",
  "f7ff7g62/7ff7ffffffff7ffffffffdffffffff1fbdffffffff93f5g20/dg11/bbffbg26/bg10/999dbg14",
  "/dfddfffffffdfd5dfdff7dfbbffbfffffff9f9dg152/3g23/3g11/3g29/bg78/6g10/ddeg17/dg40/7g11",
  "/6eg10/dffff7fffffdfdfdf55fffffeefffffefff7fdg297/5ff5g20/bfffbg41/bfffffff9ffdg20/7ff",
  "fffdffd9ffff7g12/9fdffdg22/efffffffffbg11/7fffffffbg21/bg11/bfafffffeg41/afffbfbg153/b",
  "bffbfffffffd9g10/dfffdg13/ddfd9g31/9bfd9g17/bg20/dfdfffbffbffffdg165/deg11/cf8fffdg10/",
  "6bfffffffeg29/bff7g11/cff9g20/cg12/bg23/eg13/efffeffffeffefffffag20/bffbff3f7fffabg34/",
  "7fffffeffeff2afafffbg10/effcg21/efef7fffff7eg14/dg14/effeffff5fffffffffeffeg11/dg20/ee",
  "g61/bfffffeffff7bg27/afbfffffeg16/7g16/bfffffffafffbffffffff"]

/-- Packed bitset 82 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask82 : Nat := sunMask% [
  "g146/dffdg11/bg11/effeg13/dcffeffbg22/dfffcg31/ddg14/dff9g27/eg16/7f7g93/7g20/bfffffff",
  "fdefafffffffffcfafffeg16/7f7bg19/5ffdg26/7ff7eff79fbf55g41/dg12/eg16/cfffffeg29/ceg16/",
  "eg29/cg30/eg51/beg10/9g18/eg29/edg160/7f7bfffffffffefefffffffffcfcff6eg16/6f7g15/effef",
  "fffffffcag25/eg20/c8f8g305/9g23/bg43/dffdff9d9dg15/effffffffef9f9f9ffdg12/efag14/7fddg",
  "41/dg25/dfffffdg32/ddg14/7g211/dg14/bg11/9g89/5fdffffff7g11/dg56/7ff7ffffffff7g30/7f5f",
  "fffffffdg18/7f5fffffffff7g22/bg11/9fbdg18/bfffffffdfd5dffff7dfffffffffbfbg169/dg11/1g2",
  "3/3g17/bg11/bg29/dg36/7g12/eg16/7g82/77g12/eg306/5fffffffffdg19/7g44/9f9dg20/7fffff9f9",
  "dfffdf7g40/efffffffffbfeg39/bg11/bfeg211/bfffffffddg14/dffdg11/dfd9g31/9ffdg18/bg200/d",
  "efefffffffffcf8ff5dg64/effbg17/dffffffff4cfcg27/efag11/eg17/ag23/bfffffffffbg47/afag17",
  "/dg25/7ffdg18/dg22/5g84/eg29/effff7g28/ag24/7g24/eg12/"]

/-- Packed bitset 83 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask83 : Nat := sunMask% [
  "g149/9g11/bg11/eg11/effffdcfffffbg22/dfffffdg29/ddg17/9g27/eg36/7g96/bfffffffffafaffff",
  "fffffcfafffeg19/bg22/dg29/6efff9fbfffdg53/eg53/eg23/eg69/dfcg33/bg11/9g49/dg173/efefff",
  "ffffffcfcfffefffffffbg10/7eg16/eefffffffffag12/eg10/beeg21/cf8g304/dg24/bg40/ddfffffff",
  "9f9dg26/9f9f9fffdg30/ddg31/7fffffffffdg25/dffdffdg14/eg17/ddg226/dg17/dffffffffbg91/dg",
  "78/6ffffddff7g32/5ffffffffdfbg21/bg11/bfffbg25/9fbdg18/bfffffffdfd5dg17/bg181/3g11/3g1",
  "1/bg17/bg91/eg99/7g13/eg315/dfbg54/dffffffff9f9dffffffffbg11/3fbfff9f9dffffd7g40/affff",
  "fffffbfefffffffff7g43/eg23/bg195/dg15/dfdfffdg10/d9g31/9g14/dffffffbg213/cf8fffdfdg16/",
  "eg29/eg11/effffffbg16/7dfffffffffcfcg27/ag13/eg11/efffffaffff7eg17/bg57/afag49/7g38/7g",
  "84/eg29/eg33/ag23/ag25/eg12/"]

/-- Packed bitset 84 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask84 : Nat := sunMask% [
  "g146/dffdg34/beffcfdcg26/df9fffcffffffffeffffffffeg13/9dg62/7g41/7g11/7f7g39/7g20/eg70",
  "/bg29/7eg68/efffffefffffcfffffeg29/cg17/eg191/3f7fffffffffbg22/7ff3ff7ffffff7g23/7ffff",
  "fbg29/7f3ff77f7g27/effeg23/dff6g17/2ffeg26/affdff6g20/eg20/7ffeg338/effeg26/eg10/dfffd",
  "g14/eg10/dfffdffdg16/dffbeffffffff5fdg32/7g36/5ffffddg28/dffdg20/7g156/cfdcg35/effffff",
  "ffcffcg35/eg41/eg37/7g80/7ffffffff7g17/5ffdfffffffff3f5g27/7fffffbg29/bg10/d9fdg26/dff",
  "5dfffffdg13/dffdg176/7g11/7g108/6g10/dg54/efffff7g11/6g22/dfffdf55g16/7g300/dg10/d9g68",
  "/dg19/7fffffdffddffdf7fffffffffbffffdg47/7g263/d9g14/dfdfffdffbfffffdfddg31/dbfddg44/b",
  "fffffffbg180/dff6ffdffffffff6ffefffffeg32/7g11/eg20/dg56/efffffeffefffffeg20/bg11/ag35",
  "/7g11/3ffeffffbfffffffffeffeg26/effff7eg29/effeffff7fffffffffeffeg47/eg53/eg41/eg41/eg",
  "12/"]

/-- Packed bitset 85 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask85 : Nat := sunMask% [
  "g146/dffdg27/efffffebeffcfdcffeffeffcedeffffbfffffffff9f9ffffefefffffeffffffffcfdeffff",
  "ffffbf9dg44/9eg11/eg11/effffff7g15/7eg10/5fdffffeffff7f7fffffffffdfffffff7g16/abfff7ff",
  "ffffag12/36g25/dfffefffffffdg20/ag11/8fffff67ffffeg14/5ff6fffff97f5ffffffff8ffffffff5f",
  "ffeg20/dg12/eg10/eeffffefffffefffffddffffeeg17/cg16/cffffffdg16/deffffeg19/5g16/bg17/e",
  "7g16/ddffffag18/5fffff7g17/5g16/adg10/9dfffffffff3f77ffffffffbffff77f7ffffffff7fbfffff",
  "f77ff7f77f7fff7ff7ff7f73b77ffffffff7ffffffb77g25/73b7fff7f7g12/7g14/4f74fffffffffeffff",
  "fbfffffef5fffeg10/4b24ff8ffcff7f7fffff6fffffffff5f6ffffbf4ff6f6g17/eeffbbg10/afaefffff",
  "ffff9b7g296/eff6g23/7ffffffffab26fffffff7bfffffef76f77f77f7efeg10/be6ff7f67ffffffffeff",
  "ff7ff7ef73f77ffffffffefeefffffff7ffbefffffffd5e55g21/efffffffff7ff77ffff65g10/45ff7eef",
  "ffffffff5f6ffdff5dffff67g16/ddf5fff5g10/edfffffff7fff7g152/2fb4ffffffffbffff7ffbffffff",
  "5g11/eff6ffffdaff4fffffdffafaff7ffefff3fafffffffff7feeffffffffefeefffffff53fbfffffffff",
  "afeeff2ffeg34/7ff5fffffffbf6f7fa66g17/5fffag17/e66ffffeeg13/5ff4dfffffff7ffffffffccfff",
  "ffff5f8dffffffffd3f5g15/7fbffdfffdfffbffffbbf7ffdbfffffff7ffdfddfffbbfffbfffff5ffffdf9",
  "dg15/dfddfffffffdfd55fdff7dffbfbffffffffdf99g170/7fbfff7g13/bg41/bg21/7fffffffbg17/bg1",
  "6/eg10/ddefffffffff5fff5g10/77g17/dffee67f7efefff7f6fffff77ff6g13/eff5ff7ff5ff75f55fff",
  "ffeeeffffef7f7fff7g295/dg11/dg15/7fffff5g22/ddfffff7f7g11/dffd5g19/5fffdfdffddffff7fff",
  "ffdffffff7fdffd7g21/eg21/7bb3ffffb6fffffffff6f6ff7afffffafefffbffffffa6fffefeg39/2afff",
  "ffabg153/9e9dfffffffd9efffffffffdfffdfdfafcfffffffdcbccg10/ddffaefeffeffefffffffdffddf",
  "fffefffffffffeffeffffddg14/9b9dffaafefffa9g22/efff7fbfffffefffffafff7g19/efff7fefff7g1",
  "3/eg41/bfffffefff7feg22/dfffff7ffffffffdfffdfdffffffff7bf7fffff5fffffffffbf7g17/7ff7g1",
  "1/dffdfffffdffffffff7fffffdffdg11/7g28/bffffefffffaf6ffeff6fffffeffbff7ffffffff2afeffb",
  "fffff3f2ffffbe6g32/7fffffafaeff2af6fffabfffffffffeff4g16/7ffffef5f7fff5f7effffffff7fdf",
  "ffdffee4fffefefffeffeffff4fffffffffeff6g10/ecg20/eeefffeefefffef6g27/bg17/bf7fffff6fff",
  "ff5fffff6fffff7g15/af4fffff6g23/5fffffffffbfffffff6fffaf7ffffff"]

/-- Packed bitset 86 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask86 : Nat := sunMask% [
  "g146/dffdg27/efffffebeffcfdcffeffeffcedeffffbfffffffff9f9ffffefefffffeffffffffcfdeffff",
  "ffffbf9dg44/9eg11/eg11/effffff7g15/7e7fffffffff5fdffffeffff7f7fffffffffdfffffff7g16/ab",
  "fff7ffffffag12/36g23/7fdfffefffffffdg20/ag11/0fffff67ffffeg14/5ff6fffff17f5ffffffff8ff",
  "ffffff5fffeg20/dg12/eg10/eeffffefffffefffffddffffeeg17/cg16/cffffffdg16/deffffeg19/5g1",
  "6/bg17/e7g16/ddffffag18/5fffff7g17/5g11/7ffffadg10/9dfffffffff3f77ffffffffbffff77f7fff",
  "fffff7fbfff7ff77ff7f77f7fff7ff7ff7f73b77ffffffff7ffffffb77g25/73b7ff77f7g12/7g14/4f74f",
  "ffffffffefffffbfffffef5fffeg10/4b24ff8ffcff7f7fffff6fffffffff5f6ffffbf4ff6f6g17/eeffbb",
  "g10/afaefffffffff9b7g296/eff6g19/7fff7ffffffffab26fffffff7bfffffef76f77f77f7efeg10/b66",
  "ff7f67ffffffffeffff7ff7ef73f77ffffffffefeefffffff7ffbefffffffd5e55g14/7f7ffffeffffffff",
  "f7ff77ffff65ffffffff7f45f77e6fffffffff5f6ffdff5dffff67g16/ddf5fff5g10/edfffffff7fff7g1",
  "52/2fb4ffffffffbffff7ffbffffff5g11/eff6ffff5aff4fffffdffafaff7ffefff3fafffffffff7feeff",
  "ffffffefeefffffff53fbfffffffffafeeff2ffeg34/7ff5fffffffbf6f7fa66g17/5fffag17/e66ffffee",
  "g13/5ff4dfffffff7ff7fffffccfffffff5f8dffffffffd3f5g15/7fbffdfffdfffbffffbbf7ffdbffffff",
  "f7ffdfddfffbbfffbfffff5ffffdf9dg15/dfddfffffffdfd55fdff7dffbfbffffffffdf99g170/7fbfff7",
  "g11/7fbg41/bg21/7fffffffbg17/bg16/eg10/ddefffffffff5fff5g10/77g17/dffee67f7efefff7f6ff",
  "fff77ff6g13/eff5ff7ff5ff75f55fffffeeeffffef7f7fff7g295/dg11/dg15/7fffff5g22/ddfffff7f7",
  "g11/dffd5g19/5fffdfdffddffff7fffffdffffff7f5ffd7g21/eg21/7bb3ffffb6fffffffff6f6ff7afff",
  "ffafefffbffffffa6fffefeg39/2afffffabg153/9e9dfffffffd9efffffffffdfffdfdfafcfffffffdcbc",
  "cg10/ddffaefeffeffefffffffdffddffffefffffffffeffeffffddg14/9b9dffaafefffa9g22/efff7fbf",
  "ffffefffffafff7g19/efff7fefff7g13/eg33/7fffffffbfffffefff7feg22/dfffff7ffffffffdfffdf5",
  "ffffffff7bf7fffff5fffffffffbf7g17/7ff7g11/dffdfffffdffffffff7fffffdffdg11/7g28/bffffef",
  "ffffaf6ffeff6fffff6ffbff7ffffffff2afeffbfffff3f2ffffb66g32/7fffffafaeff2af6fffabffffff",
  "fffeff4g16/7ffffef5f7fff5f7eff7fffff7fdfffdffee4fffefefffeffeffff4fffffffffeff6g10/ecg",
  "20/eeefffeefef7fef6g27/bg17/bf7fffff6fffff5fffff6fffff7g15/af4fffff6g23/5fffffffffbfff",
  "ffff6fffaf7ffffff"]

/-- Packed bitset 87 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask87 : Nat := sunMask% [
  "g218/bg35/bg107/5g53/7ffffffbg39/dg71/7g11/5g17/5g67/dg23/dg119/dg100/bg18/bg28/bbg17/",
  "bg28/bg89/7g17/5ffffffbffff7g23/bg11/bg12/9g334/bg47/7g23/3g34/d7ff5g53/dff7g11/5ffffd",
  "fffdfffff7g47/7g152/3ff7ffffffffbg14/7g23/7ffffffffbg11/bg35/bg11/bfffff3g40/7fffffffb",
  "f7f7fbf7g21/bg51/7g17/5f9fffffffffdg27/dfffbffffbbf7g11/7fffffffffbffffbfffff5ffffdfbg",
  "16/dg16/dfffdffbg10/dfbg309/ddg10/7fff5g11/7g17/dg14/7ffffffff7ff7g16/7fffffffff5f5g15",
  "/7f7fff7g295/dg11/dg89/7g29/dg47/7bbg16/7ffff7ffffffbg12/bg46/3bfffffbg166/bg14/dfdfbg",
  "25/dg19/dfffdg38/bbffffbbfffffbg29/bg11/bg139/dfffdg19/dg29/7ff7g14/dg14/7g60/bf7fffff",
  "7g11/7ffffffff7g11/7ffffffbf7g32/7g12/bf7fffbg13/5g23/5f7fff7f7g15/dg47/dg35/7g45/bf7g",
  "39/bg31/7fffffffffbfffffff7fffbf7ffffff"]

/-- Packed bitset 88 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask88 : Nat := sunMask% [
  "g146/dffdg34/beffcfdcffeffeg20/df9ffffffefffffeffffffffdffeffffffffbf9dg45/eg11/eg18/7",
  "g27/7g11/7f7g34/effff7g19/3g71/9g26/7ff7fffff9ff5ffffffffbffffffff5g24/dg23/efffffefff",
  "ffefffffdg41/cg23/dg61/7g16/ddg29/7g17/7g17/dg21/bg11/bg66/bg28/bg35/cffcfffffffffeg11",
  "/efdfffeg16/8ffcff7f7g22/bfcff7f7g18/effbg11/bffefffffffff9g301/eg32/afbeffffffffbg32/",
  "eg23/effbg34/d5e5dg21/eg12/7fffff7dg10/5g15/5f7ffdfffdg25/dg15/dg164/2fbcffffffffbffff",
  "7ffbffffffdg11/effffffffaffcg22/bg12/eg11/efffffff5bg11/affeff2ffeg34/7ff5g11/7ff7g74/",
  "7fffffffffcfffffff5f9fffffffffd3f5g17/bffdfffdffffffffbbg28/bg10/df9g16/dfddg13/dff7df",
  "fbg10/df99g297/eg10/ddeg24/7g33/7f7fffffffff6g16/7ff7ff5ff7df5ffffffeefffffefff7g299/d",
  "g11/dg44/dg24/dg19/7fffffdffddffff7fffffdffffffffdffdg22/eg21/7fb7ffffb7fffffffff7f7ff",
  "fffffffeg12/affffeg41/7afffffbbg155/9dfffffffdbg10/dfffdfdg11/dffddg10/dg20/dfffdg38/b",
  "b9dffbbfffffb9g22/efffffbfffffefffffeg23/eg23/eg41/bfffffeg28/dg14/dfffdg10/7bfffffffd",
  "g32/7g11/dffdg20/dg48/efffffeffffeffefffffeg20/bfffff3f3ffffbfeg32/7fffffafbeff2afefff",
  "bbfffffffffeffcg16/7ffffefdf7fffff7eg14/dfffe5fffffffffeffeffff5fffffffffeffeg11/dg20/",
  "efffffeefeg33/bg17/bfffffffeg33/afefffffeg33/bfffffffefffbffffffff"]

/-- Packed bitset 89 in the quad geo8r10pos y certificate. -/
noncomputable def certificateQuadGeo8R10PosYMask89 : Nat := sunMask% [
  "g146/dffdg34/beffcfdcffeffeg20/df9g12/effffffffcg11/bfbdg76/7g27/7g11/7f7g59/beg70/9g2",
  "9/7g17/9g12/eg44/efffffefffffeg47/cg23/dg25/5g35/7g47/7g17/7g17/dg11/dfffffffff3f7ffff",
  "fffffbfffff7f7ffffffff7ffffffff7fffff7g27/7g34/73f7fff7f7g27/cffcg23/dg20/affeg29/dff6",
  "g20/eg362/afbeffffffffbg17/eg29/eg37/bffffffffd5fdg32/7g36/5ffffdffdg26/5g23/7g156/eff",
  "cg13/7fffffffffdg11/effefffffeffcg35/eg19/7g56/7ff7g80/7ffffffff7ffffffffdffffffff5ffd",
  "ffffffffd3f5g15/7g17/bg29/bg10/dffdg26/dff7dfdff7dffbg10/dffdg176/7g131/ddg53/efffff7g",
  "11/6g16/7fffff5fffdf55g16/7g299/dg11/dg21/dg47/dg19/7fffffdfffdffff7fffffdffffffffdffd",
  "g44/7g30/eg17/eg203/9f9dfffffffd9g14/dfdfffdffffffffdfddg31/dffddg38/dfdg11/9g171/7fff",
  "fffffdfffffdffffffff7ffffffffdg44/dffdg20/dffdg56/effefffffeg26/7f3g39/7fffffffbg11/bf",
  "ffffffffeffeg16/7ffffffff7fffff7eg29/effeffff7fffffffffeffeg47/eg53/eg41/eg54/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R10PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R10PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R10PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R10PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R10PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R10PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R10PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R10PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R10PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R10PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R10PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R10PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R10PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R10PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R10PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R10PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R10PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R10PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R10PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R10PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R10PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R10PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R10PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R10PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R10PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R10PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R10PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R10PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R10PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R10PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R10PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R10PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R10PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R10PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R10PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R10PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R10PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R10PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R10PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R10PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R10PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R10PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R10PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R10PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R10PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R10PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R10PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R10PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R10PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R10PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R10PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R10PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R10PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R10PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R10PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R10PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo8R10PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R10PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R10PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo8R10PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo8R10PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo8R10PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo8R10PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo8R10PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo8R10PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo8R10PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo8R10PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo8R10PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo8R10PosYMask68
private noncomputable def m65c0 : Nat := certificateQuadGeo8R10PosYMask69
private noncomputable def m66 : Nat := certificateQuadGeo8R10PosYMask70
private noncomputable def m67 : Nat := certificateQuadGeo8R10PosYMask71
private noncomputable def m68 : Nat := certificateQuadGeo8R10PosYMask72
private noncomputable def m69 : Nat := certificateQuadGeo8R10PosYMask73
private noncomputable def m70 : Nat := certificateQuadGeo8R10PosYMask74
private noncomputable def m70c0 : Nat := certificateQuadGeo8R10PosYMask75
private noncomputable def m71 : Nat := certificateQuadGeo8R10PosYMask76
private noncomputable def m72 : Nat := certificateQuadGeo8R10PosYMask77
private noncomputable def m73 : Nat := certificateQuadGeo8R10PosYMask78
private noncomputable def m74 : Nat := certificateQuadGeo8R10PosYMask79
private noncomputable def m75 : Nat := certificateQuadGeo8R10PosYMask80
private noncomputable def m76 : Nat := certificateQuadGeo8R10PosYMask81
private noncomputable def m77 : Nat := certificateQuadGeo8R10PosYMask82
private noncomputable def m78 : Nat := certificateQuadGeo8R10PosYMask83
private noncomputable def m79 : Nat := certificateQuadGeo8R10PosYMask84
private noncomputable def m80 : Nat := certificateQuadGeo8R10PosYMask85
private noncomputable def m80c0 : Nat := certificateQuadGeo8R10PosYMask86
private noncomputable def m81 : Nat := certificateQuadGeo8R10PosYMask87
private noncomputable def m82 : Nat := certificateQuadGeo8R10PosYMask88
private noncomputable def m83 : Nat := certificateQuadGeo8R10PosYMask89
private noncomputable def m84 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49204, 26586, 266306, 34351, 108714, 34382, 78798, 63128, 81, 69659, 233547, 42568, 161797,
    243482, 129149, 34712, 279242, 64528, 69751, 272132, 161228, 94072, 772, 26740, 282294, 94351,
    79163, 38953, 123082, 49288, 34421, 26870, 66957, 303808, 115452, 368866, 160760, 34813,
    402511, 714, 293816, 37704, 243125, 10807, 53578, 107197, 101528, 125690, 166963, 260829,
    298971, 104255, 150333, 39007, 150659, 45263, 80209, 269881, 287359, 79473, 49358, 166012,
    107849, 311064, 70375, 205658, 45273, 139949, 52925, 303041, 316027, 103338, 11632, 139874,
    409806, 248812, 67004, 267651, 377863, 112280, 189304, 53844, 1652, 104417, 49870, 299062,
    158372, 12301, 28091, 95620, 80389, 27534, 28050, 28217, 210952, 11705, 70919, 112315, 35950,
    321885, 300282, 28699, 12265, 97310, 266581, 169225, 158006, 103518, 49609, 70562, 205829,
    226556, 158298, 123231, 97486, 300396, 322557, 108391, 187062, 29562, 128773, 103611, 163911,
    111421, 206434, 348650, 13819, 28864, 36299, 233686, 329638, 161922, 206236, 1319, 38214,
    252819, 128759, 377563, 71578, 1978, 346536, 228089, 250051, 12812, 330276, 389756, 37945,
    320625, 327253, 169175, 61872, 312178, 3996, 50488, 200215, 267019, 2941, 64187, 163403,
    195300, 272635, 236605, 217668, 83018, 46373, 147387, 272857, 136569, 261275, 101878, 103734,
    130232, 104815, 12789, 378292, 198200, 340949, 82984, 107353, 337861, 71902, 315003, 54491,
    250156, 16439, 151482, 247750, 54537, 169201, 370670, 48976, 243671, 50159, 255322, 82452,
    130032, 31069, 101890, 109751, 136592, 116793, 96683, 73227, 143188, 180917, 341126, 201356,
    132132, 144155, 309147, 301983, 294872, 335419, 218411, 44324, 36732, 85138, 187819, 369544,
    132394, 131225, 334595, 218463, 181568, 35772, 304939, 147563, 40487, 5098, 113537, 338197,
    47178, 51245, 334914, 325322, 80609, 30928, 163950, 221168, 226588, 320040, 291588, 108978,
    206604, 271408, 72155, 268601, 14994, 286969, 270126, 46890, 124697, 131640, 261923, 147654,
    160970, 43151, 181658, 50668, 14436, 83109, 268628, 153173, 143891, 117607, 329989, 84533,
    107403, 300455, 304746, 273080, 300644, 290091, 200400, 281050, 381020, 218041, 16985, 72602,
    65583, 130971, 84892, 130991, 51012, 84902, 110199, 51037, 273199, 38421, 220430, 177971,
    267090, 266813, 286237, 270578, 159475, 190419, 252910, 164667, 334342, 83717, 229760, 151968,
    313033, 69061, 294884, 233675, 164673, 85120, 259412, 361632, 170999, 229847, 38465, 273579,
    109053, 85299, 137560, 226701, 299996, 97081, 206098, 250747, 206126, 187833, 31833, 38520,
    209392, 153559, 104731, 181170, 209721, 140563, 228069, 383026, 223488, 131533, 143726,
    131558, 36857, 107582, 247224, 138886, 84332, 54310, 50499, 104705, 71945, 180639, 147639,
    273349, 128890, 190030, 72303, 168616, 212233, 317802, 72513, 301925, 53111, 125959, 41072,
    250385, 3262, 127123, 149235, 309089, 4592, 36572, 17079, 118113, 286860, 233932, 28642,
    159492, 282588, 348697, 322635, 109944, 212659, 164763, 294714, 132641, 250549, 392921, 4981,
    4994, 131380, 201481, 137675, 287262, 262279, 3671, 128987, 51267, 186754, 74647, 178436,
    274805, 110612, 420002, 167681, 383135, 405329, 20656, 370809, 51281, 219109, 98935, 429900,
    371663, 380481, 263676, 423247, 176241, 385099, 275115, 187237, 315350, 419474, 346356,
    275149, 172520, 391503, 119567, 119578, 164994, 88441, 172528, 172554, 172562, 415837, 400717,
    275169, 172620, 191998, 263859, 251961, 387784, 58372, 21515, 58409, 315896, 108596, 330493,
    254430, 7630, 7699, 316426, 67965]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [336167, 390031, 347011, 416911, 192112, 252093, 275366, 336219, 224807, 411427, 340494, 289180,
    88989, 264019, 381487, 267780, 187442, 369882, 257110, 124186, 99120, 275494, 22165, 422045,
    398971, 33183, 423758, 347931, 166183, 283683, 349318, 8000, 259668, 22358, 264247, 328265,
    283700, 183835, 59198, 22449, 285599, 197027, 22583, 328360, 330518, 8375, 404472, 397123,
    348460, 22767, 313996, 380734, 375880, 324180, 347307, 332860, 173551, 365000, 173591, 89915,
    242238, 245825, 114479, 318526, 332913, 173935, 353119, 198052, 186998, 413988, 368786,
    370010, 155638, 23378, 289350, 387313, 155675, 342222, 414454, 289435, 289452, 423338, 423366,
    189005, 285874, 307223, 420575, 257455, 281481, 198099, 276319, 44501, 33504, 367159, 195057,
    417310, 403529, 60093, 276401, 394923, 367272, 375086, 366396, 23710, 357653, 381438, 203714,
    203741, 419827, 423381, 379290, 9335, 9416, 297426, 358811, 174300, 165388, 423401, 289607,
    411262, 106633, 23885, 353337, 345590, 331218, 246271, 336724, 111080, 47700, 166659, 232316,
    318762, 318783, 60318, 411149, 409231, 340288, 121305, 293619, 297540, 409233, 318784, 121358,
    33716, 397253, 378541, 403613, 340621, 77150, 160126, 361910, 257648, 265040, 340764, 414572,
    186317, 339610, 347750, 384195, 121665, 403656, 397675, 174662, 121699, 361988, 419610,
    289696, 276862, 77568, 216383, 238534, 106690, 51834, 257740, 91816, 420313, 134178, 77625,
    185054, 240202, 382816, 242883, 77904, 319041, 314658, 350080, 334152, 234769, 363645, 175240,
    64325, 384388, 287188, 308446, 314683, 279814, 413654, 135380, 102948, 386410, 416206, 366957,
    379383, 383473, 226101, 217115, 329387, 330727, 342996, 353579, 327047, 430058, 279073,
    207909, 221033, 277586, 409928, 93329, 227674, 282085, 239314, 334454, 205109, 135966, 122803,
    408252, 386049, 93704, 217345, 157496, 415646, 423494, 266246, 129660, 392046, 37490, 185706,
    157592, 298873, 26561]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [37510, 100653, 69619, 9954, 34410, 127260, 157769, 100632, 78861, 100714, 10036, 311019,
    280292, 125130, 124438, 142032, 94062, 107780, 314902, 195238, 293762, 285, 48508, 139845,
    94310, 26849, 377, 178917, 139328, 69803, 27052, 266336, 27266, 64468, 38853, 38887, 70001,
    94327, 157951, 199422, 26939, 10331, 266400, 205495, 195990, 68232, 293838, 79174, 10458,
    189111, 10779, 370652, 260681, 179927, 125139, 70267, 402481, 49334, 101222, 205679, 63216,
    128466, 44566, 220099, 12194, 80181, 104411, 11723, 94686, 37645, 107107, 136307, 128598,
    97335, 158100, 258414, 27448, 294002, 101539, 12002, 142805, 281642, 94763, 112049, 302306,
    299958, 70254, 150384, 293949, 268235, 49636, 66980, 49401, 189512, 385129, 220753, 54060,
    53878, 180332, 36002, 158268, 28258, 179058, 289940, 28021, 35491, 35529, 104858, 49886,
    100997, 125703, 260868, 101085, 123186, 158125, 39881, 357146, 259704, 71178, 261144, 2629,
    294192, 313162, 13944, 384884, 408606, 169249, 46365, 71394, 142291, 17483, 196009, 35873,
    294020, 1361, 43915, 199239, 39843, 70521, 107957, 28677, 79641, 11828, 12017, 1638, 293882,
    12166, 161371, 158973, 266951, 13612, 179351, 271515, 200132, 29577, 327187, 67387, 344104,
    13801, 81951, 248213, 62228, 127798, 236549, 13097, 337851, 95833, 82998, 82313, 223620,
    381001, 29775, 160851, 123688, 278048, 152276, 143215, 127452, 31326, 108051, 64228, 163235,
    177289, 272947, 259759, 405087, 273536, 190307, 97047, 331421, 84123, 143650, 387149, 294413,
    1382, 261040, 129948, 96128, 168474, 151035, 44755, 38120, 103318, 310213, 29543, 2600, 12843,
    116239, 39967, 12934, 113026, 292388, 271562, 54395, 237081, 209162, 67407, 82145, 378809,
    279312, 343406, 280940, 116379, 268335, 14934, 73010, 139092, 243787, 40759, 242290, 17821,
    404888, 72123, 381195, 304073, 253536, 54968, 286674, 131709, 341115, 72350, 378859, 196594,
    123388, 175951, 313087, 195888, 15287, 374443, 187799, 43219, 310494, 201249, 50963, 368570,
    130998, 83639, 4762, 164305, 178338, 17107, 317468, 50223, 15608, 136871, 206687, 187616,
    190215, 152697, 304531, 181095, 212592, 152758, 197716, 360541, 105149, 153455, 344180,
    186034, 65262, 304619, 147866, 16147, 85414, 73982, 261484, 129375, 260633, 262265, 85462,
    223476, 348133, 131469, 181634, 107565, 62017, 241453, 208988, 182846, 338293, 274829, 230912,
    364480, 396915, 318121, 361317, 355784, 355830, 227194, 419431, 127163, 384900, 75493, 21266,
    365921, 346124, 58330, 263904, 68898, 363004, 108622, 386083, 202889, 224849, 402423, 89318,
    225089, 324106, 400735, 360783, 401461, 59705, 423784, 332989, 399168, 184284, 192747, 155767,
    416651, 343612, 232016, 348012, 318623, 411963, 162736, 102842, 99713, 393251, 406531, 386358,
    396568, 330620, 174343, 246321, 370262, 60337, 418049, 337330, 400319, 410533, 264935, 267802,
    307706, 24354, 68129, 100012, 232671, 410590, 419152, 334216, 126904, 249458, 148619, 359749,
    354630, 175611, 142003]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [60, 34395, 9990, 193316, 27124, 63140, 38795, 208662, 199696, 157871, 208122, 317048, 303859,
    157790, 27105, 27726, 161274, 11794, 209411, 11037, 79951, 64729, 49255, 277817, 12152, 53806,
    162035, 266620, 37889, 208717, 235411, 71625, 40200, 84500, 107809, 34612, 71518, 124917,
    70550, 95278, 1671, 280396, 163790, 49599, 125673, 199669, 94897, 52933, 3965, 40022, 360449,
    43067, 136783, 72316, 95606, 127574, 143909, 67243, 50178, 115132, 385085, 65623, 15624,
    301996, 178218, 288142, 200616, 3586, 3647, 65777, 66638, 425813, 274881, 21191, 269211,
    183520, 203288, 225057, 156032, 386214, 219499, 215814, 414531, 387492, 377263]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [69615, 60, 34395, 63075, 34361, 9990, 63140, 26689, 208662, 157871, 208122, 248858, 27105,
    198487, 42771, 161274, 303859, 11794, 104286, 664, 150890, 157790, 12152, 68525, 37889,
    150697, 235411, 103346, 178218, 303824, 44737, 124917, 79653, 280396, 163790, 49599, 208717,
    222498, 321984, 129342, 254958, 136783, 95606, 277973, 250430, 17866, 197501, 115132, 56112,
    200616, 3586, 274881, 315396, 203288, 328475, 370277, 324473, 387492, 248473, 141426, 419302]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [69615, 60, 69646, 63075, 34921, 193317, 38795, 208662, 208122, 104286, 125578, 248858, 303859,
    161274, 69335, 111317, 199696, 331705, 157790, 162035, 68525, 158138, 101638, 217604, 235411,
    40022, 103346, 147400, 362015, 34612, 44737, 11166, 150890, 124917, 70550, 61721, 95278,
    79653, 163790, 266604, 189279, 94897, 321984, 343933, 3965, 288177, 43067, 131604, 40200,
    254958, 95606, 277973, 143909, 17866, 67243, 209627, 56112, 144313, 200616, 123424, 18125,
    152076, 119633, 75636, 203288, 370277, 387492, 100374]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [69615, 60, 69646, 48817, 34921, 27124, 79032, 193316, 270378, 63140, 38789, 208662, 248858,
    406956, 199696, 115374, 166236, 35445, 69335, 157871, 270731, 27726, 125578, 333727, 11794,
    64729, 111317, 277817, 107809, 161274, 53806, 162035, 163894, 189279, 150652, 209058, 103346,
    84500, 362015, 44737, 70550, 68525, 95278, 70981, 199774, 79540, 101638, 61771, 266604,
    169237, 217604, 199669, 54122, 300581, 343933, 97505, 44159, 3965, 67180, 288177, 131604,
    40200, 254958, 136783, 127574, 143909, 3246, 144313, 3581, 18125, 3647, 159569, 425813,
    330473, 21191, 203288, 120447, 277626]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [69615, 63075, 100653, 34361, 34395, 69619, 26689, 100632, 78861, 103111, 10036, 142032, 78866,
    314902, 107780, 157850, 150256, 280292, 311019, 128466, 27052, 377, 139845, 139304, 139328,
    195238, 38887, 27179, 193317, 94327, 199422, 123099, 49314, 208122, 27300, 94310, 52572,
    125139, 27266, 95452, 70267, 136307, 68477, 79174, 94146, 10331, 179927, 303106, 42771,
    402495, 107107, 37889, 260681, 248858, 150697, 208717, 104286, 68525, 104411, 157790, 100760,
    136331, 281642, 80181, 303859, 235411, 205679, 330146, 70254, 70589, 12194, 2278, 280396,
    94686, 34612, 150384, 54060, 125634, 95150, 158138, 289940, 123151, 94897, 147242, 70886,
    294002, 12209, 39134, 100997, 101539, 12002, 1833, 66982, 39881, 29522, 50424, 35529, 384884,
    35873, 39843, 28178, 123186, 95256, 11828, 12017, 123258, 28258, 163790, 188422, 259704,
    261144, 272727, 29577, 299387, 201004, 362092, 208895, 325740, 229444, 101353, 62245, 95833,
    268335, 96506, 109543, 82338, 67484, 242315, 277966, 105383, 278048, 217983, 254958, 341097,
    151626, 95606, 277973, 166834, 313087, 108051, 64228, 177289, 105768, 85198, 405087, 170562,
    65765, 348133, 278243, 1346, 94997, 294020, 1361, 44737, 1382, 12334, 70521, 293030, 147416,
    150890, 79641, 124917, 72786, 44755, 39151, 187052, 81795, 266951, 379415, 13612, 29543,
    12843, 163099, 321984, 81951, 198212, 243986, 13944, 237081, 199887, 279312, 103346, 280940,
    116379, 14934, 82998, 82335, 209528, 73010, 272200, 312850, 169774, 40745, 208259, 168550,
    17821, 54968, 131604, 15058, 282554, 14424, 229691, 137122, 17866, 131775, 82512, 97798,
    189787, 327209, 195888, 15287, 374443, 187799, 239896, 273165, 105588, 244089, 72620, 338268,
    117091, 110282, 360541, 56112, 273536, 97047, 331421, 241076, 3581, 16147, 84123, 316191,
    143650, 262265, 85462, 84168, 223476, 97190, 153626, 208988, 188113, 429258, 274829, 224398,
    374784, 338392, 414194, 58126, 396148, 420498, 365935, 119633, 88577, 224849, 177149, 425906,
    318427, 296780, 402423, 367134, 260142, 225089, 231807, 418143, 361969, 360783, 328475,
    311381, 379585, 417558, 240876, 59705, 238420, 399168, 184284, 419584, 412577, 155767, 347543,
    348012, 318623, 336704, 406539, 396568, 384113, 174343, 260464, 303743, 246321, 60351, 370277,
    392883, 248473, 419348, 316086, 102891, 77455, 390240, 381280, 232685, 368083, 139733, 100374,
    419152, 429922]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [157769, 34511, 9990, 94062, 100714, 266336, 38853, 27105, 370652, 11794, 27448, 93969, 70001,
    128598, 11723, 127260, 664, 293949, 12152, 125703, 49401, 28021, 27097, 220099, 303824, 95466,
    71518, 97335, 35491, 327187, 95732, 12934, 31326, 3586, 196009, 199239, 96128, 198150, 79653,
    357146, 299958, 158973, 286202, 116183, 179351, 97505, 292388, 271562, 339645, 240992, 223620,
    243787, 123688, 304691, 400917, 286674, 29888, 136779, 250430, 243931, 31652, 178218, 4961,
    30525, 131469, 62017, 274881, 318121, 361317, 384900, 202960, 358530, 410254, 120605, 332989,
    416651, 232016, 264833, 290532, 361076, 418049, 197196, 337330, 267802, 141426]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [52531, 78782, 157769, 34511, 48478, 78906, 266336, 78989, 79085, 271366, 370652, 142056, 11723,
    27123, 315971, 70001, 10756, 27105, 95466, 128709, 42645, 198324, 49472, 249742, 27097,
    293783, 303824, 94850, 28064, 125703, 95330, 49149, 127444, 199239, 129948, 61777, 96128,
    169234, 357146, 286202, 116183, 321153, 240992, 223620, 123688, 304691, 244233, 195694, 3241,
    243931, 309231, 299577, 31652, 271595, 4961, 380458, 318121, 403262, 358530, 372380, 156705,
    392118]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [52531, 69646, 78782, 169400, 69870, 66927, 271366, 196108, 27097, 49277, 315971, 288043,
    127260, 27123, 27105, 303824, 71518, 42645, 49149, 249742, 142056, 272396, 142805, 357146,
    28021, 123308, 362015, 267727, 199239, 61777, 169234, 125181, 179351, 12934, 321153, 81350,
    311513, 240992, 300089, 301793, 139092, 147616, 209180, 127828, 29888, 195694, 193705, 83120,
    220549, 299577, 31652, 142432, 318121, 202960, 358530, 410254, 382255, 334093, 204102, 372380,
    121611, 310406, 204331, 156613, 156705, 400238, 298498, 217125, 351495]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69646, 157769, 94062, 266336, 161381, 169400, 69335, 27105, 271366, 128598, 189279, 370652,
    11723, 27123, 69968, 38853, 80081, 27448, 127260, 331596, 61721, 28021, 37645, 49277, 70001,
    80337, 44077, 142805, 293976, 49149, 12934, 228225, 127452, 362015, 220099, 293949, 199239,
    70550, 38120, 101638, 357146, 299958, 158973, 116183, 179351, 223620, 139092, 243787, 40759,
    209180, 160851, 123688, 286674, 29888, 113207, 150108, 368570, 163235, 62017, 318121, 21266,
    75636, 410254, 120605, 416651, 232016, 334093, 264833, 290532, 361076, 386358, 204102, 418049,
    337330, 307706, 350351, 204331, 100012, 148619]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [69615, 63075, 34361, 69619, 127260, 69646, 100632, 109169, 208505, 93969, 103111, 314902,
    107780, 69335, 169404, 139304, 195238, 79032, 69870, 111317, 161381, 193317, 66330, 38853,
    94327, 111563, 10331, 27300, 248826, 271366, 52572, 125596, 303106, 11226, 248858, 331596,
    272241, 70267, 150697, 104411, 27266, 150380, 293976, 128598, 189279, 69968, 68525, 44701,
    28021, 94897, 220099, 104286, 70886, 61721, 70600, 150978, 150528, 150384, 260868, 142805,
    217604, 68481, 54060, 161527, 70731, 187052, 70676, 107957, 158138, 150931, 49149, 94401,
    108757, 199239, 1382, 288043, 12002, 28685, 1821, 261314, 266951, 12934, 74296, 255899,
    339642, 343406, 337851, 178797, 268335, 139092, 254958, 110282, 30329, 362015, 17371, 84017,
    147242, 79641, 95256, 293876, 101638, 53916, 81795, 29522, 179351, 405395, 223186, 249742,
    167039, 325740, 159097, 54395, 311513, 67180, 288177, 109533, 242172, 82275, 109543, 301811,
    381001, 49807, 35672, 278048, 228225, 166834, 116881, 83150, 313087, 209627, 108051, 130998,
    64228, 117091, 105760, 85198, 360541, 273536, 177448, 181586, 310293, 123424, 288251, 250720,
    208234, 50305, 65765, 74187, 35873, 150890, 124917, 129903, 12017, 70611, 12166, 151244,
    13612, 312949, 96284, 158490, 44136, 199841, 116379, 208917, 82338, 63242, 72001, 292318,
    40745, 46393, 209180, 55700, 277966, 12588, 193705, 130628, 110101, 96730, 235021, 131709,
    282572, 17866, 241245, 123388, 220549, 152339, 360494, 144047, 113207, 273106, 187799, 255335,
    31287, 272943, 43219, 150108, 17007, 200484, 126016, 229585, 83639, 212400, 267138, 294928,
    56130, 288266, 137620, 3581, 18125, 141021, 284927, 248073, 132766, 278243, 355731, 429258,
    403240, 274819, 44424, 374784, 364236, 191604, 414194, 309826, 306349, 183305, 249830, 119633,
    75636, 404412, 177149, 326057, 318427, 203154, 324012, 410254, 389631, 225089, 306797, 324106,
    418143, 361969, 423571, 120447, 328475, 215247, 186533, 306963, 178592, 417558, 210278,
    240876, 353205, 343608, 318623, 334093, 264833, 290532, 23920, 204102, 303743, 121482, 121611,
    350351, 204331, 9799, 156613, 134130, 24614, 278715, 381280, 185064, 342532, 232685, 139733,
    342987, 373389, 419152, 277643, 122825, 160588, 314801]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [60, 10036, 142032, 100653, 94062, 111816, 10210, 27123, 27052, 78861, 139328, 139845, 64468,
    199422, 70001, 125139, 125578, 107809, 260681, 34612, 136307, 293762, 34921, 179927, 128466,
    38795, 79174, 270731, 11152, 205671, 70254, 402481, 100997, 101539, 11723, 189512, 49314,
    2278, 168474, 281642, 94686, 289940, 71394, 311019, 37645, 10458, 294002, 95150, 44077, 1638,
    158268, 95278, 39881, 266604, 161371, 27448, 189492, 44159, 271562, 13944, 40022, 199887,
    31018, 67484, 217818, 127452, 277973, 196594, 338268, 177289, 84123, 62017, 49277, 272033,
    136331, 80337, 1361, 43915, 125634, 39843, 28178, 95638, 66982, 28258, 151035, 38120, 80181,
    272727, 29577, 362092, 3965, 248213, 279312, 162059, 280940, 95833, 82998, 73010, 169774,
    40759, 322727, 54968, 300629, 40200, 143909, 290885, 123720, 374435, 67243, 206017, 212343,
    163235, 229976, 405087, 97047, 147866, 316191, 261484, 143650, 97190, 364482, 114362, 347091,
    120605, 419584, 348004, 37234, 406539, 386358, 396568, 260464, 246321, 410533, 307706, 102891,
    100012, 77455, 232671, 249331, 91967, 334216, 148619]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [78782, 10036, 10210, 142056, 100653, 26689, 142032, 27123, 139328, 280292, 199422, 27052,
    260681, 78861, 125139, 208717, 66927, 128466, 123099, 272396, 70254, 27097, 179927, 70184,
    101539, 1833, 94146, 42771, 100997, 281642, 94686, 330146, 71394, 49277, 27179, 49314, 402495,
    136331, 35199, 2278, 196108, 80181, 157975, 105383, 34612, 70589, 39506, 42645, 269900, 28178,
    11828, 66982, 28258, 189500, 123308, 81350, 242315, 131604, 195694, 277973, 177289, 229976,
    79685, 94997, 294002, 12194, 1361, 125634, 61777, 95150, 158268, 280396, 39881, 379415,
    261144, 29577, 81951, 362092, 55619, 208891, 243986, 248213, 62245, 261190, 95833, 96506,
    169774, 81480, 12504, 127828, 29888, 83120, 229691, 109584, 137304, 239896, 110302, 405087,
    142432, 97047, 147866, 170562, 84123, 316191, 143650, 97190, 84266, 208988, 74608, 194737,
    114362, 347091, 208358, 367126, 260142, 395745, 376609, 283728, 231807, 360783, 99361, 422674,
    336704, 396568, 246321, 195157, 372380, 99967, 114785, 400238, 91967, 61183, 351495, 233377,
    146959, 298846]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [34401, 142056, 100652, 37651, 27123, 205380, 205443, 27097, 169413, 107809, 115467, 125578, 98,
    34612, 66927, 38795, 123099, 11152, 103150, 37645, 115391, 70184, 664, 64898, 150642, 125634,
    52902, 266604, 406956, 189512, 205556, 49277, 402495, 45223, 35199, 39506, 2278, 28178, 95638,
    157975, 11610, 200301, 40759, 179400, 240981, 80100, 269900, 162035, 163773, 360430, 40022,
    81350, 303145, 140181, 300629, 277973, 229976, 143654, 272082, 80485, 272033, 136331, 80590,
    61777, 95150, 151002, 208763, 71178, 362094, 55619, 280461, 95811, 329629, 223277, 169774,
    81480, 322727, 67484, 72234, 127828, 195694, 40200, 180853, 83120, 229691, 228280, 109592,
    107488, 117032, 177289, 405266, 171078, 227977, 294377, 363957, 316191, 123461, 141087,
    158888, 194360, 316729, 153607, 194737, 287083, 286305, 347091, 208358, 395745, 376609,
    429464, 37234, 337249, 292865, 246321, 195157, 427646, 24307, 265094, 100012, 121727, 114785,
    400238, 91967, 135557, 93217, 351495, 160553, 419293]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [9962, 10036, 142032, 100653, 94062, 10210, 37651, 27123, 208658, 78861, 205380, 139845, 106985,
    205443, 64468, 66927, 340026, 199422, 115467, 125578, 38795, 107809, 34921, 243503, 100924,
    1208, 101539, 128466, 10458, 150735, 100997, 11152, 168474, 330146, 70254, 49277, 402481,
    45223, 35921, 406956, 150642, 200301, 31018, 311019, 37645, 294002, 1361, 240981, 150805,
    43915, 44077, 1638, 162035, 95638, 158268, 95278, 38120, 39881, 266604, 161371, 80181, 27448,
    157975, 189512, 205556, 104823, 271562, 40022, 279312, 261190, 73010, 300629, 277973, 196594,
    261484, 143654, 129375, 294020, 269900, 28178, 281642, 151035, 37909, 163773, 180811, 49172,
    3929, 362094, 3965, 55619, 81350, 104897, 162059, 127556, 242334, 329629, 223277, 40759,
    140181, 322727, 72234, 273326, 217810, 40179, 40200, 180853, 143909, 15104, 229543, 50963,
    97011, 147864, 236992, 363957, 131469, 159569, 158888, 102354, 208358, 395745, 376609, 411050,
    215295, 120605, 380826, 163524, 429464, 37234, 326189, 195157, 427646, 24307, 307706, 99966,
    225619, 265094, 100012, 121727, 336860, 249331, 414609]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [100653, 60, 69619, 9962, 127260, 69646, 48817, 78861, 124438, 10036, 106985, 26849, 26939,
    69335, 128466, 107780, 94062, 311019, 68224, 94274, 69803, 208658, 193317, 142032, 139845,
    38795, 66330, 111317, 10458, 107809, 69870, 37645, 64468, 79032, 34921, 38853, 235399, 94327,
    100847, 70001, 189111, 68243, 199422, 10331, 266400, 331596, 217474, 220099, 125578, 49334,
    270731, 27726, 248858, 402481, 333727, 94512, 179927, 101539, 43915, 11723, 187741, 303106,
    11226, 68525, 281642, 189279, 112032, 287367, 63216, 128598, 53878, 95278, 101638, 70267,
    258414, 35162, 12099, 35445, 199557, 100997, 61721, 142805, 39881, 271381, 293976, 150652,
    53775, 70254, 79436, 294020, 35925, 101085, 158100, 44077, 168474, 179058, 217604, 229282,
    150384, 11152, 95258, 158268, 28258, 158138, 27448, 166236, 189512, 161433, 28021, 200301,
    111563, 199239, 1821, 162035, 66982, 151035, 74273, 37909, 169237, 80181, 180315, 200132,
    271562, 67407, 408606, 62228, 280940, 329629, 223277, 206687, 152758, 123827, 178395, 35873,
    1361, 150805, 12002, 300573, 180332, 229069, 1638, 70550, 95638, 150978, 293882, 161527,
    38120, 44803, 266604, 161371, 249962, 158973, 206316, 104823, 179351, 223186, 12934, 44159,
    113026, 71733, 159097, 209162, 82145, 279312, 166271, 127798, 209504, 67180, 337851, 288177,
    116379, 200279, 82998, 82313, 73010, 40747, 160851, 291347, 294100, 72234, 300629, 286674,
    152276, 143215, 341107, 196594, 83150, 360494, 212343, 130998, 4762, 67518, 317468, 250695,
    140892, 15608, 312977, 187616, 259759, 312993, 197716, 300708, 362015, 273536, 416294, 250720,
    322811, 17563, 261484, 143650, 44737, 28685, 43922, 80604, 72794, 150636, 260897, 150931,
    310213, 158490, 3929, 261340, 255524, 104683, 46351, 3965, 311513, 290133, 43067, 44194,
    63242, 139092, 40759, 381195, 322727, 55700, 277966, 158687, 164238, 56296, 81569, 140288,
    12594, 228225, 40200, 193705, 254958, 325788, 131743, 273027, 143909, 290885, 123388, 220549,
    175951, 144047, 15287, 273106, 255335, 31287, 272943, 144059, 50963, 126001, 43254, 105692,
    229585, 163235, 177291, 17107, 200567, 152672, 65623, 63452, 212592, 212386, 387363, 299577,
    144313, 233960, 190307, 110328, 147864, 30382, 17500, 18125, 129375, 152994, 131469, 138860,
    181634, 107565, 153037, 340808, 62017, 30586, 159569, 152076, 271426, 84266, 364482, 396915,
    318121, 330473, 292201, 227194, 364211, 384900, 75493, 251816, 365921, 231340, 75636, 37094,
    58330, 68898, 108622, 412142, 202889, 404412, 203029, 203154, 89318, 124838, 324106, 418143,
    311377, 306963, 215295, 120605, 155735, 163524, 194981, 419584, 343608, 348004, 234401,
    411599, 77015, 395425, 37234, 386214, 411963, 291981, 380914, 429487, 264655, 99713, 393251,
    90957, 162776, 406531, 386358, 227489, 299785, 337330, 156420, 345655, 174542, 24354, 99966,
    225619, 9799, 100012, 232671, 249331, 134425, 400031, 188029, 359114, 397417, 373389, 204957,
    249462, 387091, 148619, 354630, 175611, 142003, 243465, 160650]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [69615, 34410, 26684, 157769, 100714, 48508, 27052, 78948, 27124, 63140, 139328, 115374, 38887,
    377, 44566, 125130, 34531, 293838, 406956, 199669, 195238, 157951, 277817, 161274, 125673,
    94763, 161381, 79174, 49401, 220753, 302310, 299958, 71394, 260681, 243503, 115487, 136307,
    294002, 199774, 163773, 101222, 289940, 2629, 101327, 13944, 46365, 72206, 84500, 127452,
    293762, 42766, 49872, 260868, 36002, 70981, 1208, 40556, 79540, 13612, 300581, 343933, 294236,
    104876, 29660, 13097, 17821, 81489, 253550, 54968, 280473, 140669, 72350, 374443, 64228,
    125428, 84123, 294413, 274829, 425813, 230912, 225089, 120419, 399091, 59856, 155952, 396568,
    264935, 399359, 334216, 93790]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [69615, 63075, 100632, 34410, 157769, 103111, 205398, 48508, 27052, 314902, 139304, 37651,
    270378, 100714, 139328, 377, 293838, 38887, 150697, 27266, 195238, 79174, 104286, 370652,
    54060, 44566, 157951, 125130, 299958, 71394, 260681, 136307, 294002, 289940, 2629, 13944,
    127452, 181586, 49872, 260868, 150890, 79641, 12017, 103318, 94897, 13612, 29577, 39967,
    54395, 95833, 17821, 404888, 54968, 280473, 166834, 17866, 374443, 187799, 108051, 64228,
    105149, 405087, 310293, 123424, 125428, 97047, 84123, 103862, 294413, 274829, 230912, 249830,
    119633, 389631, 225089, 120447, 396568, 91369, 427646, 410590, 334216, 359749]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [69615, 66304, 63075, 100632, 48461, 26684, 103111, 205398, 115374, 377, 37651, 205443, 104286,
    161381, 94376, 115487, 45736, 150528, 406956, 199669, 157951, 27300, 199774, 42766, 243503,
    294002, 288043, 1208, 288007, 13612, 242334, 407832, 55429, 153045, 195238, 49872, 97326,
    28535, 260868, 95148, 208763, 163773, 2629, 72893, 237053, 29660, 339642, 208917, 123353,
    31018, 253550, 280473, 280802, 164545, 260280, 17007, 64228, 181586, 123424, 288251, 158878,
    85533, 355731, 274819, 425813, 153745, 245207, 249830, 389631, 225089, 407324, 120447, 429464,
    427646, 265094, 121727]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [66304, 26668, 26684, 34410, 157769, 260652, 205398, 78948, 115374, 161381, 44566, 205443,
    94376, 27124, 38887, 199465, 103111, 48508, 37651, 294002, 406956, 282347, 52572, 529, 480,
    64677, 70981, 199774, 302310, 199669, 44579, 115487, 161274, 104103, 125673, 360369, 101222,
    42766, 243503, 222030, 136307, 28096, 1208, 280990, 2586, 237053, 29660, 242334, 149949,
    41136, 338174, 100714, 277817, 49872, 97326, 1382, 95148, 12017, 208763, 40556, 28719, 79540,
    150927, 79797, 163773, 80174, 79754, 261125, 72839, 277926, 300581, 72893, 168894, 343933,
    104876, 209080, 123353, 253550, 54968, 280473, 280802, 84500, 127452, 164545, 304531, 14574,
    288251, 55462, 273280, 230912, 87885, 283481, 365978, 32962, 159886, 208358, 186957, 389631,
    225059, 407324, 429464, 59856, 155952, 301212, 427646, 265094, 121727, 366570, 319980, 334216,
    93790]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69615, 53379, 34361, 108714, 78782, 34401, 69659, 93969, 112224, 180166, 94425, 310127, 94318,
    108348, 260663, 150256, 161242, 103014, 27266, 64505, 52572, 314902, 27123, 27097, 69968,
    34421, 198422, 66927, 193317, 69751, 100734, 26868, 247940, 78989, 79085, 129710, 108720,
    103111, 94146, 315971, 27300, 272231, 128573, 772, 139304, 34612, 123099, 44579, 53447,
    161316, 94401, 94376, 142056, 69781, 49277, 287210, 217519, 142100, 136374, 249556, 314925,
    69351, 103135, 103152, 285672, 104518, 70184, 303106, 150380, 125139, 248858, 368870, 115596,
    243125, 163067, 39318, 271366, 293816, 94871, 103150, 42771, 303041, 346685, 66478, 260835,
    123186, 299040, 175785, 161812, 27730, 147416, 311064, 365063, 54060, 35199, 28178, 293976,
    166012, 136331, 150817, 49613, 35291, 94745, 248835, 49856, 35950, 189522, 45263, 49119,
    37834, 94897, 103338, 70886, 97308, 189306, 42645, 125634, 61777, 221081, 211526, 64005,
    111353, 369117, 11377, 139025, 35873, 39506, 377863, 64866, 11495, 70731, 30695, 44662,
    266544, 49893, 70513, 123217, 71084, 53903, 12265, 187052, 161421, 254492, 11999, 5308, 95334,
    95258, 45380, 129903, 11697, 158415, 48919, 103318, 1319, 12083, 163773, 287236, 199758, 1821,
    61740, 95376, 104103, 112369, 337183, 178074, 249742, 294313, 14005, 233686, 72962, 1852,
    130276, 2312, 170651, 312865, 2320, 196565, 200059, 68428, 1920, 269633, 130153, 3885, 104801,
    261125, 123308, 29522, 266951, 292184, 81163, 81180, 28795, 35529, 67364, 327253, 69461,
    159029, 325740, 163389, 279342, 40010, 248213, 158530, 38018, 299453, 81350, 400367, 82338,
    164169, 97607, 127828, 15033, 365498, 31190, 282558, 109584, 291664, 14482, 110282, 55317,
    143586, 85198, 299577, 132423, 177448, 247148, 164731, 142432, 288266, 316191, 141021, 284787,
    123256, 244192, 272692, 302511, 270067, 101712, 206267, 139407, 379815, 81114, 310451, 379415,
    243706, 259378, 286202, 250217, 42900, 29560, 29577, 13786, 13801, 201004, 261162, 71811,
    312178, 54393, 2820, 308985, 229444, 29693, 67170, 116385, 50557, 235309, 158619, 169774,
    163561, 142261, 12504, 35672, 130068, 221190, 262326, 195694, 127841, 95584, 236752, 131640,
    233732, 36469, 14444, 83120, 212283, 229922, 16655, 152393, 288303, 140408, 372255, 3156,
    300132, 4229, 117681, 372537, 105546, 316717, 105022, 126225, 194194, 278007, 212555, 43185,
    248968, 377891, 381012, 250382, 4664, 31467, 229976, 179400, 40404, 267727, 97002, 227977,
    40441, 346293, 55413, 65262, 334367, 326370, 200650, 404903, 322666, 341055, 137620, 3581,
    158851, 18125, 116589, 131380, 400642, 248071, 124789, 63254, 30756, 331695, 189674, 81064,
    142128, 81128, 389756, 81273, 320625, 123612, 82030, 164074, 196078, 30928, 115994, 71945,
    96506, 40110, 101862, 312850, 168548, 46097, 142291, 73193, 16471, 181327, 110101, 131743,
    143886, 127282, 83150, 278128, 190094, 228280, 181675, 341126, 180928, 123395, 160989, 340998,
    137258, 273407, 140746, 84702, 124746, 50846, 4265, 74491, 280821, 152487, 302651, 126223,
    65165, 313087, 346752, 281048, 115113, 239726, 313095, 229585, 63399, 273536, 31743, 424241,
    144431, 17460, 181156, 65710, 303310, 236966, 248057, 113507, 109065, 325808, 5035, 96093,
    109600, 84166, 223476, 284927, 228069, 220875, 30601, 56243, 16368, 74139, 228134, 312949,
    222810, 164057, 236590, 82335, 43086, 143797, 140700, 126101, 178287, 113140, 273066, 83337,
    16721, 317684, 123750, 193758, 107488, 337872, 5503, 400136, 72620, 200484, 3289, 131505,
    5646, 131558]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [5648, 140577, 423056, 426753, 250767, 415893, 113585, 212858, 181919, 282793, 177531, 391447,
    194438, 390813, 171517, 113781, 118327, 392253, 98601, 335735, 182017, 249627, 428750, 344305,
    295348, 253806, 118480, 56693, 171676, 300847, 320797, 282949, 248292, 379481, 380336, 268920,
    270437, 369068, 373623, 409652, 5995, 370743, 230420, 262809, 309426, 397916, 344423, 375497,
    331995, 344663, 288730, 349050, 393830, 394301, 360317, 331427, 237744, 267759, 305790,
    350508, 213825, 288876, 245042, 393901, 125453, 20227, 383786, 358098, 355218, 407103, 365885,
    305912, 87577, 395776, 182768, 245112, 388386, 395877, 62680, 74608, 363887, 227160, 194737,
    20622, 352534, 263561, 374784, 32674, 313557, 182990, 6963, 196915, 306170, 119156, 388456,
    88113, 431486, 384567, 313613, 423722, 394658, 341734, 172389, 364538, 255360, 338456, 329974,
    364554, 316372, 309823, 183088, 183107, 301060, 278331, 355916, 119549, 37056, 346918, 172554,
    7468, 306349, 286305, 254386, 167870, 433079, 75591, 372911, 271332, 21412, 345265, 257016,
    33088, 177149, 187442, 369882, 361750, 110809, 318427, 183672, 166608, 33217, 371202, 371437,
    75771, 376609, 43449, 411492, 125063, 361516, 398988, 275787, 338987, 22424, 41851, 8210,
    330514, 356271, 399010, 199073, 120392, 423307, 361969, 423760, 22767, 423571, 76202, 428263,
    22805, 367143, 89976, 225256, 245825, 247455, 22891, 375344, 379587, 351264, 366184, 241628,
    417954, 59382, 257329, 76451, 416948, 51640, 109146, 90359, 257378, 76634, 310005, 76656,
    51680, 337807, 348314, 349467, 241678, 411578, 413293, 8740, 8756, 417558, 366201, 428300,
    413988, 257414, 413565, 413684, 155680, 8910, 192779, 353252, 155796, 347543, 246137, 155866,
    232047, 318623, 369100, 347585, 197361, 342316, 339364, 384976, 91091, 60214, 121202, 292865,
    384113, 232316, 404988, 423795, 423408, 362041, 396440, 193147, 387260, 385814, 403613,
    114683, 115349, 357076, 91453, 372380, 63557, 310406, 347767, 340381, 77345, 187031, 375088,
    174736, 331535, 415538, 342532, 232670, 128402, 134337, 174816, 412395, 252396, 390163,
    375206, 422458, 377053, 92709, 360176, 368242, 359063, 389371, 243430, 284407, 204649, 232965,
    326620, 308304, 265981, 418547, 122483, 384448, 227661, 389380, 333545, 226121, 52445, 122602,
    430253, 135775, 399543, 380960, 370621, 419560, 298661, 417394, 298723, 423612, 314801,
    429922, 211415, 279154, 37458, 142701, 429655, 61510, 371884, 205323]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [49204, 52531, 266306, 26689, 34382, 34497, 63075, 10036, 78784, 34351, 100632, 27052, 233547,
    69710, 195238, 161797, 129149, 123082, 42842, 94072, 282294, 78843, 49240, 94351, 127347,
    34949, 10331, 279242, 100812, 100760, 109307, 222526, 112203, 179927, 136307, 10807, 70323,
    109340, 280292, 64528, 291323, 79144, 169477, 10756, 37704, 2278, 269881, 150728, 150697,
    49127, 115651, 189461, 80181, 39059, 827, 70254, 287359, 222485, 94850, 94686, 235411, 79378,
    272299, 303824, 27885, 107107, 64777, 80389, 45273, 248812, 402495, 68477, 12194, 112538,
    68525, 95411, 125181, 29665, 2941, 103489, 108757, 112282, 103518, 1382, 28091, 321885,
    198150, 272426, 158138, 39151, 269907, 163790, 169234, 128578, 95833, 79685, 70589, 39134,
    299062, 3705, 128709, 11828, 70562, 112315, 163894, 1652, 28699, 39480, 97486, 96284, 193683,
    288177, 116373, 85138, 259721, 94997, 12187, 35053, 12301, 12334, 300274, 158268, 67004,
    80604, 11260, 39881, 261144, 310870, 163099, 68576, 320466, 37945, 81951, 198200, 208891,
    384884, 52986, 116307, 104906, 268335, 240992, 240964, 250156, 54498, 300089, 40745, 242315,
    244233, 29888, 405707, 308999, 270126, 95602, 268628, 153173, 212321, 46207, 40266, 193617,
    164269, 319518, 360541, 110302, 361632, 325748, 153436, 29120, 85299, 241076, 16147, 143650,
    262265, 132729, 5147, 208988, 28489, 267651, 1361, 80609, 12002, 150890, 95150, 124917, 12017,
    95020, 81795, 151244, 13612, 243983, 1978, 81194, 193660, 250051, 12804, 50424, 49165, 293655,
    405395, 252836, 321984, 54139, 61872, 243986, 237081, 101353, 54408, 272635, 211724, 46373,
    226588, 206527, 147616, 129342, 242337, 17821, 101878, 291588, 277966, 109751, 143160, 40152,
    286969, 170768, 124697, 254958, 151626, 166834, 17866, 169994, 304416, 228398, 258471, 180958,
    50766, 105475, 110147, 96852, 84658, 97940, 123763, 108428, 218318, 374435, 115102, 187799,
    218041, 31359, 105620, 3241, 250385, 206644, 338268, 84861, 243931, 108051, 110199, 105768,
    322635, 56112, 105155, 344176, 98246, 299996, 97047, 65721, 132641, 294983, 84123, 110344,
    181170, 244185, 97190, 51253, 337379, 117947, 287002, 164805, 97274, 186623, 178436, 167681,
    420885, 370809, 287083, 224398, 114285, 119098, 352661, 75099, 224653, 344963, 364588, 202960,
    358530, 340837, 257153, 281763, 260142, 220274, 183811, 372474, 225089, 366046, 235173,
    363220, 318479, 225239, 366152, 381096, 430733, 379227, 8729, 386861, 240876, 382255, 59705,
    238420, 370071, 162711, 336704, 364940, 23986, 318783, 204102, 246321, 174406, 370277, 33716,
    340764, 297735, 431107, 174687, 361988, 216383, 106690, 232685, 392118, 368083, 61183, 217125,
    330727, 334819, 138587, 161201, 136020, 302941, 37490]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26586, 93888, 100653, 78866, 160677, 81, 142032, 63128, 26654, 44634, 48478, 69619, 260681,
    78906, 107780, 10156, 303686, 199422, 34395, 10234, 94327, 279254, 78861, 139328, 107197,
    28064, 49472, 187819, 139845, 294002, 28050, 158372, 97335, 360399, 357146, 310213, 217983,
    272305, 147242, 44593, 44755, 378292, 300371, 163909, 82998, 327300, 272200, 304691, 74362,
    143891, 18089, 405722, 271595, 144452, 132698, 41294, 212131, 47178, 287262, 74266, 22068,
    108630, 426848, 392883, 279489, 298498, 227674, 100372, 138666, 226358, 254638]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [93888, 26654, 160677, 78866, 78906, 44634, 10234, 10156, 48478, 63955, 128464, 303686, 260681,
    107780, 112091, 219, 129689, 286008, 139328, 70107, 49472, 26884, 303752, 70026, 186641,
    139896, 123062, 248572, 338040, 28064, 44033, 158394, 79736, 210730, 244124, 139845, 260749,
    272305, 294002, 44593, 80590, 97335, 288037, 151002, 151034, 94764, 360399, 310213, 52933,
    114978, 206483, 130481, 109003, 270826, 229093, 11229, 147242, 282176, 268251, 12226, 2298,
    49997, 112019, 300371, 400874, 2070, 285505, 14034, 267023, 29718, 270761, 327300, 304691,
    375276, 74362, 211956, 83438, 18089, 196660, 212141, 17620, 17678, 50350, 248340, 58083,
    178997, 428221, 126667, 183596, 419494, 231684, 89426, 165942, 359461, 100011, 385876, 298498,
    356647, 351495, 176775, 100372, 319241, 138666, 254638]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [93888, 69646, 100652, 63066, 160677, 98, 303686, 44634, 35174, 10234, 260681, 129689, 45204,
    129739, 107197, 69915, 100885, 49472, 26884, 186641, 95326, 79131, 338040, 12287, 44033,
    158394, 80590, 269900, 360399, 303752, 79932, 70684, 35827, 12226, 39377, 95245, 288037,
    189538, 162035, 151002, 299084, 70592, 151034, 259737, 14034, 270761, 130485, 81480, 83311,
    65474, 362015, 252920, 270826, 229093, 17678, 217497, 282176, 2298, 180227, 226511, 95062,
    28805, 322557, 38230, 2070, 63353, 50499, 267023, 362099, 74362, 55363, 102299, 310293, 36823,
    282604, 98345, 212141, 74266, 58083, 359812, 231684, 89553, 302063, 309904, 347688, 287942,
    339578, 359461, 249305, 351495, 319241, 138666]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26586, 100652, 69646, 78866, 142032, 63128, 81, 35174, 69619, 34395, 107780, 260681, 78861,
    157885, 107849, 272396, 107197, 186641, 269900, 198324, 139328, 115452, 272241, 71518, 100997,
    158372, 79736, 49149, 187819, 47178, 147242, 294002, 28050, 288043, 281642, 96683, 143891,
    362015, 104417, 158298, 151253, 378292, 29718, 180829, 82275, 327300, 301793, 81480, 209180,
    136592, 304691, 46890, 15058, 51037, 259412, 144452, 41294, 51193, 287262, 223488, 383135,
    21983, 224849, 166152, 410254, 228774, 409231, 287938, 121611, 234584, 359461, 298498, 217115,
    351495, 227674, 100374, 226358]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [93888, 34316, 63066, 160677, 45157, 100652, 34497, 26689, 63085, 100632, 34351, 98, 45206,
    49509, 303686, 37561, 68219, 27052, 129689, 252749, 10234, 199396, 42842, 193351, 44634,
    45353, 26884, 69915, 78843, 49240, 100741, 127347, 199448, 286008, 129149, 66372, 34949,
    61554, 282294, 100760, 112085, 79019, 136307, 68982, 217497, 12287, 169477, 107197, 280292,
    79144, 303824, 10756, 150728, 2278, 222485, 186641, 103268, 68270, 94978, 360399, 114849,
    94850, 338040, 49472, 107107, 12179, 35827, 236312, 150603, 37994, 70589, 103489, 64777,
    28489, 95326, 35416, 282176, 103518, 162035, 68525, 163894, 39151, 269907, 169234, 271406,
    226511, 259167, 79685, 68477, 267649, 12194, 112282, 44033, 128709, 97326, 97335, 124917,
    95020, 95411, 260899, 1044, 45273, 125181, 270826, 229093, 12226, 39377, 80590, 95245, 288037,
    54070, 125765, 95150, 70562, 112315, 151002, 70592, 1336, 189229, 150697, 364363, 39480,
    96284, 74362, 132472, 294983, 163648, 3705, 101208, 196130, 198150, 189538, 2298, 168477,
    299084, 67004, 280396, 127409, 49997, 235127, 94764, 13432, 304187, 229414, 259737, 243983,
    163099, 52933, 114978, 37945, 71252, 300412, 2070, 2113, 29665, 189342, 104906, 288177,
    272635, 229347, 248921, 242315, 244233, 272900, 308999, 294766, 268630, 212321, 169994,
    228398, 406968, 259721, 222673, 15852, 111675, 29120, 55363, 98246, 132641, 241076, 16147,
    212141, 143654, 51253, 212706, 70684, 129520, 53837, 150894, 158287, 180231, 95062, 827,
    105313, 123543, 288084, 29411, 199809, 2523, 158433, 261144, 81194, 299352, 28805, 200943,
    321984, 400874, 208891, 167039, 63353, 285505, 45491, 206487, 52986, 82966, 272768, 14034,
    267023, 240964, 250156, 46373, 223283, 206527, 71427, 277890, 147616, 139040, 101874, 277966,
    49711, 142150, 109751, 362099, 96699, 212215, 17866, 116881, 327209, 304746, 138795, 258473,
    341020, 163215, 309231, 105768, 178171, 110302, 249776, 105165, 294948, 310295, 199951,
    123424, 84017, 84054, 36823, 282604, 98345, 387149, 367110, 287002, 273734, 198809, 194488,
    274099, 230239, 283142, 6672, 263367, 118850, 253117, 305962, 315835, 274792, 259589, 47361,
    167681, 416025, 287083, 396135, 374188, 58083, 428221, 183596, 372472, 419449, 302063, 120453,
    366154, 381096, 166206, 430733, 379227, 240112, 399150, 342074, 347688, 225339, 102853,
    418035, 287942, 234586, 232498, 204330, 103973, 100011, 225663, 249305, 77605, 239223, 382571,
    356649, 351495, 176775, 334819, 100355, 319241, 26210, 160553, 138666, 160588, 106897, 37490,
    377293]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [48100, 49204, 78866, 10036, 78906, 34382, 115651, 260681, 10331, 402481, 26768, 70010, 79736,
    39059, 78784, 123082, 303752, 321885, 80604, 128578, 54498, 64528, 142818, 94997, 268251,
    12301, 80609, 112538, 193878, 94686, 70254, 270761, 211724, 40745, 29819, 304691, 405707,
    286969, 166834, 190264, 72662, 262265, 244185, 90579, 192667, 359461, 257701, 217114, 423909]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [48100, 26610, 78906, 100819, 37543, 48119, 38845, 94215, 10414, 322436, 34638, 179221, 79736,
    115651, 69762, 303752, 189262, 107092, 199413, 70010, 402481, 142818, 39059, 334896, 101565,
    11828, 11899, 11461, 220487, 40747, 111927, 79112, 53844, 12301, 1382, 193878, 205582, 70254,
    80964, 288151, 177406, 270761, 211724, 351051, 29819, 206557, 84404, 218278, 282453, 16542,
    252920, 31696, 171078, 227834, 132708, 162378, 315574, 178409, 16364, 305067, 290286, 385366,
    146125, 390416, 114497, 91183, 276780, 184915, 257701, 139791, 233379]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (7, 8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [48100, 26610, 100819, 34382, 26740, 93954, 35174, 48119, 94215, 10414, 322436, 78970, 34638,
    199413, 189262, 66364, 94666, 160872, 334896, 11461, 45181, 94258, 53844, 101565, 220487,
    299200, 177406, 111927, 79112, 79131, 142818, 1382, 269900, 300282, 62105, 205582, 288151,
    270761, 351051, 206557, 84404, 84518, 282453, 16542, 388302, 4134, 82612, 152434, 252920,
    31696, 171078, 132708, 5184, 16364, 305067, 389895, 146125, 390416, 225223, 114497, 90579,
    166659, 139791, 233379, 284487, 106918]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [48100, 49204, 26610, 69646, 34382, 34638, 94215, 26740, 35174, 402495, 123082, 160872, 78784,
    39059, 334898, 79131, 199413, 70010, 303752, 108757, 269900, 112538, 270761, 211724, 388302,
    252920, 31696, 90579, 192667, 91183, 257701, 239238, 330727, 233379]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (5, 8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [48100, 93888, 114804, 34316, 26620, 63066, 45157, 100652, 34382, 93954, 69646, 98, 63085,
    61554, 100819, 35174, 340027, 49509, 78970, 34638, 26740, 34531, 69915, 45204, 79131, 79019,
    34949, 189262, 553, 103254, 199413, 280292, 26884, 217501, 303682, 94072, 45353, 186641,
    94850, 10756, 107197, 45177, 42842, 277864, 79112, 310693, 334898, 360395, 129149, 193351,
    94666, 160872, 11461, 127346, 94258, 269907, 1219, 169234, 271406, 125181, 70589, 103489,
    80346, 104745, 95326, 150728, 2278, 112280, 97326, 11977, 62105, 162035, 151002, 28126,
    161527, 280396, 235127, 253887, 270826, 143654, 229095, 5184, 72739, 28489, 267649, 35852,
    3705, 254350, 282176, 39377, 115923, 80590, 269900, 95245, 12002, 125765, 189538, 299084,
    95411, 49996, 260899, 284686, 180500, 80919, 130380, 151317, 285505, 189342, 104906, 287801,
    54576, 151677, 189787, 196178, 85287, 212437, 226960, 209710, 241076, 16364, 79685, 80100,
    44033, 12236, 12240, 103518, 101208, 300282, 150894, 196130, 48903, 168477, 158287, 37909,
    161360, 1336, 267680, 272054, 40585, 130120, 407899, 5313, 288151, 2523, 211060, 130410,
    211645, 208891, 299200, 101761, 280125, 13960, 200205, 95811, 288177, 292437, 109722, 242162,
    180829, 46373, 71427, 147616, 206557, 160952, 209599, 84404, 244233, 362099, 96699, 233882,
    235021, 378859, 116881, 357180, 110135, 124735, 304746, 73385, 258473, 388302, 82612, 111927,
    392834, 73583, 294598, 105533, 113185, 309057, 187137, 362015, 105165, 55363, 252920, 282266,
    196642, 211037, 267153, 105817, 313049, 201485, 367110, 163648, 153607, 163965, 305067,
    230074, 250785, 348797, 396700, 198801, 357234, 356864, 18491, 230239, 423929, 105897, 283142,
    389895, 230732, 263367, 146125, 305962, 390416, 374328, 311786, 99301, 389663, 302063, 76225,
    99375, 421174, 376750, 264835, 246237, 225339, 399205, 418035, 210832, 321826, 287942, 257646,
    340764, 121611, 297735, 373276, 308588, 351493, 308666, 319241, 100422, 253525, 386042,
    284487, 160553, 138666, 226412, 78650, 377293]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [160677, 34351, 34497, 100632, 37561, 169413, 26689, 44634, 27052, 10234, 282294, 123082,
    236312, 129739, 114849, 103268, 95020, 48240, 45273, 39480, 124917, 2298, 67004, 129794, 2378,
    67317, 212141, 100760, 338040, 64777, 12194, 108757, 53844, 1382, 54070, 70562, 68525, 39151,
    13432, 69396, 123543, 272768, 272635, 142150, 109751, 270126, 212215, 83109, 268630, 212321,
    50766, 105768, 29120, 83864, 123424, 84017, 132641, 40501, 398661, 423856, 253117, 428207,
    366152, 381096, 239221, 239238, 353645]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [285603, 160677, 48461, 34351, 34497, 48119, 94215, 26689, 37561, 322436, 27052, 37526, 282294,
    66364, 9985, 94045, 44634, 103268, 12287, 236312, 45273, 68477, 64777, 100978, 54070, 2298,
    67004, 95020, 79809, 299959, 220487, 222673, 10414, 100760, 12179, 68525, 315681, 39480,
    272768, 217952, 167369, 308999, 270126, 84518, 212215, 16542, 169994, 98038, 105768, 85154,
    186605, 31696, 381391, 35785, 155321, 366154, 114497, 368034, 121374, 239223, 233379, 266225]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [285603, 160677, 195208, 166768, 34351, 48461, 34497, 37561, 169413, 37526, 53578, 79743, 94045,
    279242, 9985, 48518, 45273, 107002, 94109, 48592, 1587, 79809, 299959, 266997, 94164, 79032,
    12195, 115886, 158118, 67000, 315681, 49149, 101778, 82186, 351051, 103467, 147685, 14389,
    102007, 317676, 4310, 85145, 111669, 83864, 290100, 31696, 273236, 84004, 51213, 250897,
    352114, 306897, 167922, 155321, 114497, 252645, 353645]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [285603, 166768, 34497, 100632, 169413, 27053, 10234, 42578, 111317, 79743, 94045, 39275, 48518,
    94109, 66364, 217617, 44634, 9985, 279242, 129739, 293876, 45273, 39480, 79032, 129520, 1587,
    124917, 95020, 143257, 181586, 64777, 12195, 108757, 48592, 68525, 70849, 260860, 170118,
    101778, 351051, 109751, 16456, 14389, 45342, 31217, 112769, 55717, 50766, 29120, 83864, 40501,
    270835, 319547, 397563, 167922, 366152, 120590]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [49204, 114804, 266306, 100652, 34382, 98, 69646, 63075, 78784, 100632, 35174, 233547, 123082,
    195238, 169413, 94072, 282294, 79131, 205380, 26740, 220099, 34949, 111317, 42636, 129149,
    69915, 100760, 79144, 193351, 222526, 39275, 664, 10807, 49149, 64528, 26880, 272299, 79932,
    157975, 714, 107197, 70323, 291315, 361602, 205658, 104286, 186641, 37704, 226511, 45273,
    150384, 272241, 189279, 248812, 100812, 272396, 402511, 269900, 293876, 108757, 2278, 166963,
    150697, 64777, 112538, 162035, 68525, 64394, 103489, 95326, 112280, 288043, 206236, 151002,
    1652, 158138, 12166, 150931, 39480, 79685, 254350, 103518, 80590, 1382, 12002, 198150, 299084,
    70600, 169234, 261314, 96284, 322557, 71185, 71252, 167039, 360435, 235021, 85138, 70589,
    70676, 3705, 12301, 300282, 150890, 28685, 124917, 158287, 67004, 95020, 161527, 151034,
    284800, 97486, 1978, 151253, 71588, 176018, 159097, 13960, 104906, 288177, 29706, 261201,
    242172, 270761, 240964, 16439, 247750, 130485, 81480, 14994, 405707, 116842, 270126, 254958,
    277973, 229691, 72527, 113207, 259721, 187137, 322635, 170999, 362015, 17288, 171220, 312175,
    152932, 181586, 310293, 84017, 309233, 288251, 132641, 67317, 51175, 97161, 143654, 237023,
    201485, 117947, 31941, 36857, 74187, 128985, 97326, 80609, 62105, 79641, 70849, 260899, 81795,
    38214, 13612, 12804, 330272, 405395, 55619, 35580, 45491, 2159, 200205, 48291, 82177, 82984,
    72996, 109722, 268335, 180829, 163403, 272635, 250156, 151482, 206519, 277966, 109751, 101910,
    160933, 286969, 170776, 166834, 17866, 83311, 228398, 320167, 143309, 50766, 46207, 112489,
    84658, 3099, 166853, 46948, 166038, 193617, 65474, 164269, 317802, 144045, 187168, 115102,
    137304, 250385, 206644, 280480, 130998, 273199, 73878, 250510, 56112, 304921, 102299, 282266,
    212423, 123424, 179114, 331705, 250720, 65721, 363957, 40501, 223492, 270835, 16364, 72739,
    97274, 357599, 32587, 178436, 381913, 227180, 416025, 383135, 127977, 287083, 362793, 44424,
    309788, 365344, 344963, 364588, 75636, 415883, 177694, 372930, 378491, 356071, 58949, 208358,
    203169, 211309, 278500, 419449, 120320, 155323, 366152, 178588, 381096, 240876, 399879,
    359843, 215666, 334093, 156360, 339578, 121611, 121665, 225663, 134130, 24614, 232685, 412957,
    330727, 342987, 351495, 327047, 93240, 350806, 160553, 122825, 161201, 160588, 302941, 37490]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [52531, 63128, 34351, 26689, 81, 161797, 107780, 169404, 10331, 78861, 49240, 27052, 279242,
    280292, 136307, 109340, 42568, 104417, 294002, 139328, 94850, 150728, 80389, 44701, 80346,
    281642, 94686, 160872, 125181, 70254, 71394, 179927, 70026, 10756, 158372, 80181, 235411,
    28021, 79378, 28091, 95150, 11828, 70562, 163894, 39151, 269907, 261144, 310870, 240992,
    242315, 29888, 294983, 47178, 287359, 402495, 147242, 68477, 94997, 12194, 39134, 299062,
    1361, 12226, 95620, 112315, 158268, 272426, 158298, 151244, 71578, 243983, 250051, 169175,
    81951, 12934, 198200, 68616, 243986, 46373, 147616, 371273, 101878, 291588, 40152, 46890,
    180853, 268628, 143891, 212321, 46928, 273437, 3262, 84892, 110199, 105768, 110302, 259412,
    29120, 137560, 299996, 287262, 97190, 287002, 186623, 167681, 20656, 283339, 119098, 348107,
    203154, 410254, 260142, 183835, 99361, 59705, 69145, 384035, 336704, 345590, 246321, 249305,
    61183, 217115, 226358]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [93888, 34497, 63066, 26689, 34351, 303682, 161256, 44634, 10331, 70010, 49240, 70081, 136307,
    69727, 127346, 45353, 94258, 269881, 150728, 70336, 160872, 79110, 94850, 10756, 402495,
    94978, 80389, 334898, 360395, 125181, 100885, 95245, 95150, 49996, 229095, 45204, 217501,
    28489, 44033, 39377, 70562, 39151, 269907, 1336, 95062, 198200, 54498, 242315, 244233, 29888,
    308999, 95602, 105768, 309057, 252920, 17678, 367110, 338040, 68477, 12194, 12226, 28091,
    95620, 196130, 54826, 243983, 45467, 38230, 193683, 285505, 14034, 95811, 46373, 147616,
    242337, 371273, 101878, 40152, 362099, 268628, 110135, 212321, 301897, 406968, 73385, 388302,
    198735, 319518, 178171, 29120, 55363, 282604, 98345, 220562, 287002, 259589, 186623, 396135,
    119098, 114308, 58083, 359812, 326057, 412760, 214742, 336309, 231684, 366046, 328372, 422311,
    302063, 99375, 264835, 318713, 336712, 174687, 249305, 61183, 319241, 353737, 377293]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (3, 8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [48100, 26620, 166768, 63066, 45157, 34638, 93954, 49509, 340027, 280292, 94109, 45177, 115467,
    10756, 94850, 279242, 157885, 79032, 160872, 125181, 199413, 553, 217501, 80346, 95245,
    269907, 49996, 11461, 151317, 95811, 292437, 287801, 226960, 208553, 104745, 12195, 80100,
    158298, 285505, 189342, 14034, 147616, 168918, 84404, 14389, 85650, 151667, 151804, 319518,
    110302, 252920, 267153, 209710, 318479, 302063, 167922, 99361, 411950, 384035, 264835, 290532,
    336712, 232530, 121727, 308666, 100422, 249550, 386693, 377293]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26620, 63128, 63066, 34351, 127260, 161797, 81, 107780, 94109, 161256, 42568, 10331, 69335,
    69870, 38855, 79032, 42578, 115467, 69727, 70081, 109332, 94258, 48518, 125578, 160872,
    169404, 107849, 80389, 104417, 406956, 279242, 45204, 402495, 196092, 95638, 95811, 223277,
    361658, 29147, 55363, 79110, 94957, 70026, 12194, 80100, 28091, 101082, 95620, 107957, 70562,
    95411, 208763, 28699, 158298, 169175, 198200, 285505, 236561, 229475, 46373, 101878, 291588,
    268601, 180853, 143891, 159279, 46928, 144020, 130904, 272943, 15466, 3262, 65569, 84892,
    110199, 311456, 105760, 110302, 212400, 137560, 331548, 152970, 31922, 158888, 278264, 167681,
    20656, 183032, 385099, 41683, 172620, 326057, 348107, 203154, 410254, 395745, 183835, 179199,
    422311, 99361, 69145, 387313, 37234, 264835, 342355, 265094, 121727, 135557, 93225, 391139]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (1, 8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [63066, 100652, 63085, 45157, 100632, 34316, 114804, 48128, 26620, 34382, 98, 93954, 34712,
    160729, 279242, 68980, 325, 198422, 220099, 169413, 43623, 104184, 94045, 26880, 260674,
    94376, 79085, 115391, 42578, 517, 10280, 206, 26740, 79110, 44579, 161256, 444, 10417, 94109,
    34955, 142056, 79032, 127346, 48518, 128563, 93989, 79131, 39275, 247942, 129739, 69351,
    115586, 68270, 109227, 148672, 70081, 408047, 49334, 285644, 37853, 240718, 236291, 103254,
    189262, 64563, 109200, 45380, 42872, 1219, 70676, 11123, 53827, 70375, 160785, 369109, 260958,
    125634, 64898, 299084, 260899, 1336, 222531, 258409, 361395, 94871, 1349, 112280, 189304,
    1263, 12265, 48240, 45263, 157975, 157935, 205658, 101034, 80100, 35950, 150663, 49119,
    185734, 199626, 208527, 151002, 70600, 95411, 103318, 163773, 49996, 331602, 272380, 361602,
    268223, 282176, 80590, 293876, 70476, 162035, 1826, 94648, 53773, 97326, 61777, 123237,
    266646, 210721, 10931, 260860, 115923, 321885, 62105, 48903, 63201, 101565, 196108, 3719,
    101082, 198627, 67000, 13731, 81282, 158502, 50479, 243313, 2394, 196565, 130320, 200044,
    268507, 294125, 142922, 29479, 130174, 178074, 286202, 255885, 326659, 71185, 211767, 299366,
    2681, 74296, 198200, 326880, 292318, 128656, 40120, 255322, 107279, 130276, 170100, 148981,
    80919, 2362, 80954, 96212, 294128, 50005, 29510, 123567, 29562, 13669, 223207, 116264, 261556,
    293613, 48301, 116387, 115992, 29799, 169774, 303190, 109584, 15268, 270419, 273131, 36552,
    43247, 65569, 311641, 36822, 316191, 72692, 281095, 335694, 126402, 206182, 354972, 243680,
    3751, 81616, 290811, 29454, 62156, 42997, 163097, 108390, 96337, 116273, 104700, 63353, 12979,
    40014, 54393, 294313, 340062, 13962, 12442, 303145, 189342, 200205, 151180, 291562, 67180,
    267019, 337851, 95811, 117982, 109722, 163403, 253972, 35663, 81480, 82438, 116409, 101874,
    31035, 136580, 244303, 312903, 280380, 130552, 185935, 311149, 170776, 140647, 233882, 229670,
    235021, 130689, 233732, 236791, 294324, 112744, 228260, 107420, 178980, 279352, 112769,
    180936, 83311, 388302, 46948, 212079, 365422, 144020, 67039, 14469, 15466, 294615, 211009,
    268205, 266797, 51012, 4634, 311456, 304894, 38417, 196631, 38052, 401975, 158822, 179590,
    271641, 43282, 49019, 149299, 262175, 319408, 305048, 179400, 187137, 47065, 247148, 171078,
    40441, 346293, 261830, 164746, 337403, 14662, 211037, 226960, 101488, 322666, 187551, 50305,
    143654, 305009, 123487, 287262, 5184, 273287, 248878, 355285, 170684, 3981, 206483, 2843,
    229444, 291528, 96449, 163163, 286177, 242337, 140287, 84404, 195694, 72261, 40170, 14389,
    194141, 137130, 166834, 261604, 151667, 228272, 164559, 240580, 126139, 248282, 159279, 42917,
    16694, 65410, 65050, 223373, 112489, 299559, 320666, 3110, 97977, 55043, 262082, 267871,
    113250, 151776, 243172, 239737, 4753, 160993, 46545, 29057, 309135, 286852, 5590, 286236,
    309156, 209669, 137493, 167255, 153387, 212400, 171220, 29147, 312175, 153457, 327320, 102299,
    164731, 85287, 196642, 110328, 47125, 310295, 179114, 85339, 117228, 147567, 266833, 113534,
    109614, 110353, 223478, 144549, 113537, 201485, 123461, 200709, 51245, 72739, 189951, 316729,
    153607, 325322, 97274, 45424, 80755, 71811, 206505, 36299, 113089, 152188, 126101, 143886,
    152393, 116904, 73425, 270190, 84708, 341020, 4269, 236833, 198742, 181503, 196235, 267090,
    29080, 312977, 138824, 319518, 361658, 38465, 190538, 152932, 325808, 85889, 426753, 393378,
    111939]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [212858, 144608, 126444, 341177, 375327, 362348, 181905, 331737, 198809, 194403, 86139, 300791,
    391447, 356864, 18491, 133065, 86241, 113773, 213046, 295343, 249619, 125317, 262664, 322921,
    86430, 108487, 274133, 127924, 211190, 255051, 334983, 335857, 325855, 398714, 288586, 56857,
    380354, 251109, 106035, 86582, 283034, 244682, 317937, 56961, 145338, 410088, 86815, 401078,
    69288, 256347, 302025, 313398, 171781, 368406, 191167, 107614, 309524, 374149, 432984, 177640,
    335962, 267358, 392994, 47285, 249674, 387672, 305621, 221746, 41532, 213893, 358106, 349086,
    424102, 189402, 202656, 6750, 172056, 313540, 302748, 421316, 20493, 186754, 338292, 416025,
    179971, 425810, 159633, 389247, 20718, 291066, 162459, 179646, 283384, 338365, 292663, 236194,
    224619, 88012, 253136, 433786, 88080, 376477, 7037, 338430, 313613, 153992, 224700, 365344,
    358352, 119416, 372876, 429448, 385099, 263716, 278311, 376521, 402153, 313661, 355916, 41683,
    432210, 340124, 417521, 88577, 420967, 365262, 389984, 385571, 21581, 67961, 387818, 192114,
    417208, 357013, 367778, 418233, 231529, 380657, 172862, 7933, 69540, 361341, 264034, 183596,
    326057, 183621, 320441, 124197, 119868, 203130, 336298, 22202, 203169, 345388, 326967, 283683,
    120048, 155011, 419571, 125063, 361516, 317191, 338987, 225089, 225108, 41851, 306811, 211309,
    278500, 394786, 385724, 431102, 249108, 423760, 406175, 339132, 424375, 389663, 392819,
    167922, 129281, 231921, 99375, 186533, 168004, 247464, 120590, 184094, 421174, 22897, 354725,
    120882, 173935, 198052, 377988, 33448, 384016, 210298, 174008, 318581, 346208, 155839, 320521,
    417595, 342281, 361002, 198089, 264835, 290532, 342355, 339800, 300041, 33631, 361859, 174343,
    418316, 312662, 318822, 321826, 232355, 400808, 121521, 60489, 424147, 24307, 340764, 307706,
    160131, 114731, 257698, 60671, 395456, 392435, 24500, 359495, 216332, 423888, 114785, 240653,
    265344, 78014, 371938, 280225, 221884, 146426, 242664, 228888, 78147, 324654, 225985, 219835,
    216793, 157001, 247617, 25418, 252543, 33926, 138949, 243428, 207850, 314654, 298268, 92811,
    427938, 278949, 252593, 359090, 278973, 398237, 135194, 277353, 421007, 381158, 308355,
    138453, 385991, 235967, 139235, 319106, 432662, 279541, 308588, 372132, 356649, 351493,
    146876, 277604, 388915, 226179, 380982, 100411, 122709, 242775, 135911, 266078, 319267,
    377237, 52486, 277661, 175514, 146960, 277730, 249550, 205276, 233465, 240378, 175630, 391174,
    333702, 160668]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [34361, 266306, 93969, 69646, 34401, 78798, 63097, 340027, 112085, 45177, 205380, 268, 233547,
    169404, 10244, 26940, 45204, 314898, 161381, 27097, 66927, 94072, 42568, 195238, 49277, 94401,
    298920, 42636, 27300, 94258, 161242, 35174, 125476, 43781, 160760, 107849, 208153, 293641,
    430, 272231, 103042, 69915, 311425, 100819, 26868, 217519, 1821, 53447, 52610, 268043, 303780,
    260795, 12195, 123217, 38855, 193351, 254653, 114954, 277836, 220388, 79407, 376003, 107197,
    12002, 103150, 26732, 236389, 303106, 125139, 109361, 140324, 161527, 158138, 12166, 220348,
    161812, 104286, 150384, 266620, 80322, 248843, 27730, 168390, 115467, 35908, 254350, 150931,
    11559, 293976, 42656, 210921, 150697, 80207, 235432, 108292, 34777, 49430, 70026, 53620,
    64866, 61730, 95638, 208763, 34972, 61624, 299024, 272299, 34828, 95326, 108757, 158287,
    95020, 302154, 406956, 315598, 49149, 63197, 136331, 53844, 61721, 221974, 248812, 123319,
    3705, 269900, 288043, 107957, 95256, 11255, 189619, 45451, 379815, 211645, 325774, 266951,
    152970, 196092, 123186, 205861, 3733, 303956, 201558, 270067, 236469, 321435, 72805, 96284,
    151253, 250061, 176018, 250280, 68620, 292437, 82275, 168548, 291588, 12565, 293473, 14444,
    180990, 392834, 280821, 372537, 68703, 140929, 63456, 110303, 181156, 181586, 194311, 302554,
    248073, 132766, 36857, 16364, 272082, 30695, 44662, 287236, 129903, 170632, 130307, 254884,
    3787, 407899, 36127, 101688, 288151, 40649, 142128, 252819, 29522, 97486, 71252, 96378,
    325740, 177375, 151349, 112449, 236590, 82335, 151482, 201697, 236629, 143128, 72250, 262326,
    31190, 116881, 35719, 123395, 160989, 50766, 262053, 300342, 46928, 4298, 72527, 301925,
    113207, 108069, 250515, 177939, 162289, 85767, 40376, 220430, 177448, 288266, 330358, 267153,
    51175, 3581, 5035, 270981, 141060, 241453, 68812, 98396, 84277, 74187, 128985, 278264, 112538,
    176014, 180391, 294278, 149046, 104650, 81064, 127715, 112348, 139407, 38214, 185892, 321984,
    327253, 54344, 82030, 163389, 45491, 81350, 277950, 241319, 72996, 96506, 103694, 101910,
    128687, 50611, 365498, 330183, 180853, 254958, 83109, 320167, 180956, 185975, 288203, 164616,
    65165, 144045, 126225, 187168, 212555, 281048, 239726, 272943, 143401, 206644, 84892, 229585,
    85718, 73878, 67518, 181081, 132194, 143550, 167234, 362181, 30289, 198760, 15793, 333771,
    229976, 405266, 267138, 190485, 17428, 98327, 61993, 181604, 40501, 228311, 228071, 137690,
    208973, 309260, 228134, 230119, 282793, 144701, 198390, 18478, 113789, 118480, 423856, 337651,
    5873, 344366, 105947, 110482, 206950, 375497, 331910, 394494, 413497, 310784, 114094, 372690,
    263367, 350293, 146125, 332192, 214039, 87694, 375531, 357599, 178438, 405329, 127977, 287083,
    119050, 371181, 416049, 230970, 413978, 429533, 364538, 301060, 254386, 364592, 202768,
    278395, 374914, 356007, 361750, 89148, 365146, 58945, 208358, 424177, 203154, 75680, 377634,
    166608, 407244, 183792, 258927, 398984, 275787, 407307, 215208, 89913, 366152, 376750, 173672,
    424709, 291924, 8980, 413572, 9049, 215949, 333184, 9573, 357078, 339578, 121611, 234592,
    265094, 121727, 91604, 166767, 405453, 315640, 403790, 92253, 284338, 241992, 238793, 299934,
    359642, 175194, 366816, 25854, 416206, 387042, 330727, 93225, 334442, 405652, 160553, 372150,
    363793, 314801, 148619, 423494]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [49204, 69615, 166768, 127260, 53379, 69659, 78782, 81, 100734, 193317, 315971, 282294, 103111,
    34421, 66901, 123099, 69335, 205443, 111317, 258483, 303852, 37651, 303041, 189512, 38795,
    107809, 48151, 69870, 298936, 45273, 365063, 108714, 64505, 129149, 150380, 94957, 150642,
    37645, 79098, 248858, 80389, 199776, 175785, 80209, 222629, 70184, 260829, 368866, 45223,
    254492, 12301, 95620, 68525, 70731, 5308, 49951, 112369, 229438, 1978, 248213, 40022, 229691,
    143891, 123082, 772, 97308, 1382, 42645, 11493, 168477, 158298, 310451, 104801, 389756, 3929,
    2159, 288177, 82338, 250156, 67426, 280472, 131640, 212233, 268628, 228398, 36597, 85198,
    137560, 250720, 4994, 248618, 312941, 270835, 158888, 44424, 352596, 127162, 41672, 231196,
    275634, 306797, 361969, 22767, 382144, 247455, 77516, 258244, 93704, 302941]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [49204, 48100, 69615, 166768, 53379, 78782, 34638, 100734, 69659, 103111, 150256, 217501, 10756,
    34421, 64505, 248858, 94850, 315971, 45273, 280292, 94146, 368870, 68525, 27053, 129149,
    199413, 365063, 103338, 254492, 1587, 123256, 5308, 11461, 236363, 151325, 248213, 338229,
    278208, 111317, 772, 553, 80346, 97308, 42645, 95245, 150817, 161360, 112369, 249742, 280125,
    261181, 288177, 196078, 379773, 268335, 287801, 147387, 142291, 127828, 217999, 303266,
    113140, 115102, 4664, 85198, 55363, 175990, 303310, 270835, 334615, 361969, 22767, 155323,
    418035, 372380, 410662, 135855, 302941, 386693]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [69615, 285603, 166768, 9962, 53379, 126914, 63128, 260652, 34638, 100734, 310119, 127363,
    63974, 68213, 103111, 107171, 293740, 69769, 34764, 9985, 39286, 205443, 69781, 298936, 11712,
    27053, 63165, 322447, 123256, 37651, 64505, 38795, 107809, 69870, 279285, 255587, 45402,
    346685, 94850, 368870, 69443, 161360, 112369, 217617, 11272, 112032, 103338, 129145, 243499,
    199776, 95671, 49951, 158944, 235127, 222629, 339661, 379773, 103014, 94366, 61708, 12248,
    300353, 39377, 136433, 1587, 150817, 115819, 71036, 94666, 11569, 150642, 49551, 11617,
    304213, 71686, 177332, 248213, 169734, 71397, 278208, 94146, 45223, 1559, 44033, 12226,
    101208, 210953, 205707, 43945, 27534, 70731, 44760, 311097, 28273, 286163, 68395, 221081,
    11461, 286902, 170118, 228160, 13567, 322537, 229438, 50435, 294181, 67364, 3929, 82891,
    43973, 28914, 160820, 151325, 261181, 40022, 338229, 81401, 235549, 96699, 217999, 116875,
    303266, 55717, 222944, 262071, 138812, 115100, 130904, 53129, 73847, 55876, 200528, 405076,
    175990, 166452, 273236, 84022, 294708, 303310, 193642, 67612, 200690, 141045, 334615, 421579,
    190908, 431337, 237257, 315241, 371992, 255360, 432168, 22345, 249990, 59260, 22767, 368526,
    265022, 239331, 135855, 302941]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [69615, 285603, 166768, 9962, 127260, 10005, 48461, 260652, 63128, 81, 268004, 34638, 69780,
    193317, 63165, 68213, 63974, 103111, 293740, 34764, 205443, 107809, 39286, 11712, 94146,
    111317, 303852, 37651, 37645, 79098, 193404, 189512, 69335, 27053, 298936, 255597, 39175,
    38795, 69870, 11504, 71036, 199776, 45402, 64455, 94366, 368866, 97308, 61708, 12248, 112315,
    115819, 44760, 158298, 95671, 49951, 161360, 310693, 45273, 71686, 222629, 379773, 73066,
    248858, 94850, 45223, 300353, 11152, 136928, 68525, 28446, 150642, 70295, 218198, 28771,
    82891, 169734, 272207, 270746, 136433, 210953, 27534, 52902, 28273, 68395, 28301, 286902,
    236750, 322537, 229438, 104823, 3929, 43973, 151325, 40022, 288177, 71397, 243758, 67426,
    28978, 73102, 217999, 164590, 212542, 115100, 255335, 405076, 278208, 166452, 171092, 250720,
    193642, 98362, 139188, 126390, 248622, 158888, 421579, 381707, 408720, 106085, 315241, 427912,
    415083, 6149, 371992, 344862, 301008, 127162, 432168, 7492, 251808, 415700, 22345, 306797,
    8331, 8343, 368526, 207527, 246271, 265022, 281291, 77516, 242903, 253487, 329387, 93716]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [48100, 93888, 69615, 285603, 53379, 166768, 34361, 93969, 9962, 78782, 9985, 69646, 34638,
    27053, 48461, 100819, 340027, 34401, 94072, 45177, 63974, 314898, 49277, 129145, 280292,
    45204, 69769, 310119, 35174, 69781, 217519, 103014, 268037, 107197, 161242, 63165, 94401,
    27097, 68213, 27266, 94850, 26868, 10764, 11569, 94146, 49551, 64505, 103338, 42842, 34777,
    39377, 95245, 1821, 221081, 11461, 94258, 79019, 12195, 1587, 123256, 61730, 79809, 94666,
    11617, 45353, 254350, 150817, 12002, 95405, 95671, 235127, 376023, 310693, 285505, 248213,
    217777, 71397, 35852, 150728, 300353, 48592, 101208, 11977, 28126, 70731, 311097, 158952,
    201558, 170118, 151325, 261181, 81350, 338229, 292437, 379773, 287801, 365498, 31190, 189787,
    177448, 181156, 250564, 131550, 259618, 12236, 269900, 11697, 43945, 168477, 158138, 11255,
    123217, 49950, 260886, 68395, 161360, 112369, 189674, 308900, 228160, 45451, 180546, 62176,
    280125, 82030, 127540, 198534, 180829, 82275, 130485, 142291, 301622, 128687, 71479, 103748,
    158708, 262326, 73193, 293473, 16454, 236752, 362099, 96699, 14444, 116881, 123739, 72405,
    55717, 123395, 258473, 160989, 262053, 222944, 300132, 110303, 83864, 278208, 252920, 175990,
    273236, 84004, 212422, 288266, 212437, 267153, 303310, 40501, 193642, 67612, 129375, 137690,
    16364, 228134, 348797, 396700, 305115, 18393, 365582, 387594, 237257, 404931, 215208, 22767,
    302063, 299721, 379587, 341987, 324304, 240080, 376750, 215949, 399205, 418035, 47742, 299785,
    24446, 419348, 234592, 373276, 358899, 315640, 410662, 353645, 26183, 415647, 429655, 226412,
    61510, 281379, 373495]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69659, 150256, 34421, 100734, 61554, 78798, 108714, 103111, 248858, 302154, 293641, 772, 71036,
    34972, 94911, 254492, 95020, 269907, 365063, 49149, 302511, 127828, 108757, 64866, 42645,
    196092, 70501, 11493, 71084, 294278, 80988, 253887, 196078, 35363, 147616, 208258, 291588,
    330183, 378859, 357180, 110135, 31217, 50766, 340998, 85198, 282266, 181586, 229095, 241453,
    163965, 118207, 361969, 366152, 135855, 148619, 78650]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [48117, 37526, 69659, 34421, 61564, 150256, 293465, 108714, 78873, 107018, 303682, 285986,
    71036, 94638, 299959, 187496, 94897, 269907, 43775, 360395, 49149, 123675, 127828, 83272,
    35827, 42645, 189538, 236363, 82186, 147616, 208258, 218280, 378859, 143257, 31217, 340998,
    290100, 282266, 84022, 209710, 229095, 51213, 116589, 17678, 241453, 163965, 306897, 370339,
    91649, 271281]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [48117, 37526, 63128, 150256, 61564, 107018, 293465, 322447, 34764, 222588, 63605, 10244,
    285986, 11712, 299959, 94911, 11653, 293641, 10798, 11797, 243499, 115819, 112568, 269907,
    71036, 44778, 43775, 360395, 123675, 129520, 64866, 69443, 125696, 196092, 112538, 27534,
    80444, 199776, 11097, 149046, 189721, 45491, 82186, 147616, 140143, 208258, 291588, 143130,
    50611, 84458, 378859, 143257, 31217, 50766, 290244, 181586, 84022, 330358, 3589, 208317,
    309260, 153636, 163965, 149522, 399264, 297735, 370339, 91649, 122740]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63128, 78798, 38855, 322447, 34764, 298920, 302154, 11712, 37651, 39286, 103267, 80444, 10244,
    43781, 293641, 10798, 71036, 43775, 34972, 69443, 49149, 63197, 196074, 123675, 243499, 64866,
    196092, 70501, 112538, 27534, 115819, 112568, 140324, 199776, 294278, 149046, 45491, 81401,
    103694, 147616, 235549, 291588, 143130, 327364, 83272, 31217, 163637, 35719, 50766, 405076,
    290244, 181586, 84022, 330358, 248073, 241453, 309260, 153636, 311247, 387869, 366152, 276709,
    265094, 370339, 122740, 148619, 302941]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69615, 166768, 285603, 126914, 9962, 9985, 63128, 48461, 260652, 34401, 69646, 127363, 69769,
    27053, 34638, 94249, 78843, 45764, 10244, 340027, 63974, 103014, 45204, 157860, 293740, 10189,
    107849, 94401, 430, 310127, 63165, 46045, 205595, 161242, 35174, 66927, 68213, 27097, 37651,
    38953, 205443, 45177, 112085, 26763, 129145, 38795, 39286, 64505, 42568, 94146, 34764, 375980,
    193409, 26870, 217519, 268043, 142730, 95671, 94258, 236389, 39233, 10590, 107824, 277836,
    103267, 161812, 38876, 293641, 298936, 94850, 10764, 322447, 10798, 80322, 43781, 49430,
    266439, 79784, 39377, 101208, 80444, 142765, 255587, 80207, 11712, 11018, 254350, 322456,
    220348, 124528, 112032, 180253, 11653, 368870, 115819, 71036, 199776, 311097, 11272, 11569,
    70449, 34777, 12195, 35908, 293907, 28405, 49950, 266485, 161360, 279285, 11617, 103338,
    243499, 103199, 1559, 69443, 12236, 48592, 39401, 44778, 70655, 79809, 94666, 128546, 299024,
    70295, 11461, 43973, 79019, 1587, 11977, 70503, 288043, 210953, 205707, 95405, 271381, 11097,
    68395, 49588, 235127, 1016, 310693, 339661, 217777, 45491, 71397, 379773, 28976, 261107,
    291588, 15340, 65531, 117809, 193642, 138886, 35852, 12248, 300353, 44662, 163793, 63289,
    196092, 112538, 150817, 136609, 112568, 158138, 127405, 64949, 158952, 149046, 201558, 36113,
    286902, 170118, 288151, 104823, 151253, 101156, 304213, 71686, 68620, 186703, 151167, 198534,
    338229, 103694, 350456, 123675, 143130, 301622, 84458, 116875, 123383, 35719, 55717, 50766,
    73445, 40233, 288203, 212555, 115100, 130904, 16985, 53129, 72625, 43256, 390691, 261635,
    63395, 159452, 67054, 85718, 181586, 40501, 260102, 266587, 64866, 11682, 44033, 136928,
    150894, 43945, 27534, 140324, 52902, 286163, 294278, 198345, 190333, 80728, 267711, 13567,
    142853, 81878, 50435, 81901, 117398, 294181, 54310, 201600, 3929, 362092, 81305, 71766,
    125254, 28914, 151325, 261181, 248213, 2189, 52838, 127556, 180829, 236406, 29764, 272207,
    147616, 235549, 67484, 200341, 125825, 103748, 73193, 286969, 293473, 16454, 362099, 96699,
    327364, 284853, 304737, 402659, 118038, 273403, 185975, 262071, 392834, 164616, 73718, 212537,
    187176, 383535, 402436, 117766, 67242, 73741, 250680, 143401, 117060, 127122, 73847, 405266,
    110303, 290244, 175990, 166452, 273236, 31770, 84004, 84022, 212437, 341047, 67612, 338193,
    340074, 159565, 47169, 141045, 143726, 270836, 131550, 337919, 309260, 153636, 348799, 331746,
    98522, 250890, 18478, 391597, 431337, 98615, 344366, 311738, 253012, 230476, 315241, 244733,
    402269, 318064, 344853, 364538, 255360, 191846, 67748, 75420, 340590, 7532, 88641, 279950,
    395591, 203327, 99249, 258927, 245727, 407307, 59260, 192482, 403420, 397827, 368526, 324247,
    371445, 387869, 240080, 376750, 414389, 197331, 410383, 342462, 265022, 234592, 370339,
    351359, 386613, 9928, 42146, 403083, 122003, 392510, 42172, 399405, 403790, 404673, 128425,
    241865, 52111, 160299, 249432, 324787, 403157, 345924, 289931, 334588, 226412, 61510, 410799,
    373495]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [34361, 27266, 93969, 27300, 10050, 125476, 205380, 272231, 293465, 107809, 38855, 78798,
    124487, 49277, 49551, 94366, 272299, 376003, 38925, 42842, 123217, 11504, 221081, 302154,
    11797, 39175, 222629, 49759, 100819, 114954, 107197, 61708, 44760, 293968, 45402, 235432,
    160709, 63197, 262053, 72527, 113207, 69781, 94072, 64798, 107957, 109985, 3787, 81064, 40649,
    82030, 14900, 43113, 168550, 317605, 73066, 128687, 262326, 31190, 189787, 123395, 180956,
    65474, 244089, 200528, 83843, 177448, 98396, 305981, 405329, 75039, 22345, 183792, 22767,
    324304, 215949, 418035, 276709, 307735, 315640, 242903, 249419, 138712]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [93888, 48117, 37526, 34361, 61564, 43741, 233536, 293465, 157790, 125476, 123256, 104059,
    107018, 247834, 100819, 49277, 42842, 45353, 222588, 11797, 49551, 340999, 128523, 125696,
    95245, 123217, 37782, 299959, 303057, 193660, 143776, 262053, 69781, 94072, 285986, 61730,
    27960, 315681, 161869, 82186, 43086, 43113, 378859, 189787, 123395, 43158, 304773, 304474,
    65474, 337902, 16364, 228134, 305981, 22345, 183792, 89717, 324304, 418035, 307735, 91649,
    315640]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [93888, 37526, 268004, 10050, 43741, 26715, 293465, 233536, 107809, 104059, 104476, 49551,
    38925, 49277, 272299, 94960, 11797, 100819, 124487, 42842, 376003, 107197, 247834, 340999,
    163754, 94366, 37875, 38962, 27960, 37782, 303057, 281653, 193660, 317605, 103727, 262052,
    69780, 94072, 61708, 125696, 1447, 129947, 107957, 293038, 11504, 29306, 34962, 45402, 222629,
    193579, 161869, 304253, 73066, 355314, 290911, 31231, 267138, 83843, 153483, 5084, 98396,
    196722, 305981, 371298, 183792, 409098, 418035, 340328, 99994, 91649, 174962, 286140]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [52531, 37526, 268004, 78827, 10050, 233536, 205380, 293465, 28037, 107809, 69929, 27300,
    303760, 94498, 78798, 37645, 38855, 124487, 37623, 38925, 69870, 272299, 376003, 49551,
    100819, 114954, 11166, 37875, 104476, 39175, 69780, 94366, 38962, 1447, 11504, 34962, 302154,
    37782, 150652, 11797, 235432, 281653, 222629, 13064, 85684, 95484, 61708, 95498, 125696,
    107957, 12002, 44760, 45402, 40649, 320618, 14900, 304253, 168550, 317605, 73066, 272107,
    180956, 250350, 262052, 113207, 267138, 83843, 65726, 98396, 426394, 421573, 196722, 32089,
    63535, 310356, 6182, 249058, 256724, 417895, 371298, 120372, 59834, 340328, 307735, 99994,
    333247, 242903]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [69615, 37526, 166768, 285603, 266306, 9962, 9985, 63128, 260652, 48461, 127363, 78798, 10189,
    27053, 69769, 69780, 268004, 45764, 10244, 340027, 63974, 78989, 45206, 94146, 112085, 293740,
    124487, 43781, 205380, 69870, 42568, 111317, 68213, 107809, 430, 129145, 37645, 79098, 107849,
    243499, 293641, 94401, 205443, 27097, 38953, 37651, 38795, 100819, 63165, 34764, 277836,
    300353, 95671, 94258, 217519, 114954, 272299, 61708, 103267, 11018, 10590, 80322, 187409,
    125139, 255587, 11712, 161814, 150652, 52572, 38855, 236389, 376003, 322447, 128546, 112032,
    163073, 368866, 261031, 1435, 140324, 125690, 293968, 45402, 34824, 103199, 254350, 64866,
    80570, 293907, 1447, 28405, 11504, 71036, 235432, 94366, 12248, 136433, 199776, 158944, 11272,
    235127, 289991, 10974, 69443, 11682, 287236, 11166, 12002, 95638, 49951, 286163, 70655,
    310693, 104222, 220348, 39175, 222629, 12195, 44662, 1413, 63291, 39401, 115819, 208763,
    52902, 28273, 161360, 70295, 281653, 304213, 43973, 13064, 379773, 187160, 194154, 181586,
    193642, 152968, 35908, 1559, 28535, 136928, 288043, 107957, 27534, 44803, 271381, 149046,
    38173, 36127, 142853, 322537, 142873, 104823, 117398, 294181, 201600, 71686, 3929, 206434,
    82891, 38242, 12971, 261181, 294255, 350444, 45491, 40022, 103346, 71397, 261369, 210983,
    200301, 28978, 136703, 272207, 73066, 272107, 97704, 31190, 29981, 35719, 402659, 50766,
    250350, 40251, 65089, 138812, 113207, 272943, 5463, 127122, 85718, 267138, 405076, 84022,
    294708, 98327, 40501, 30456, 270981, 260102, 128952, 158874, 248073, 45223, 266587, 196092,
    112538, 150894, 180332, 44760, 158138, 48951, 150931, 1065, 130307, 54792, 114942, 40649,
    80728, 267711, 368887, 362094, 68620, 81305, 206458, 28914, 96382, 151325, 2103, 50488, 2189,
    95807, 72972, 381617, 71391, 3024, 195300, 103694, 235549, 168550, 317605, 73102, 143128,
    290186, 286969, 346747, 239673, 131653, 217999, 180956, 164565, 73445, 3085, 250669, 212014,
    187176, 115100, 31286, 250680, 73847, 43256, 170940, 229584, 67054, 113341, 110303, 278208,
    131253, 228297, 175990, 166452, 205796, 341047, 304965, 117252, 261484, 67612, 98362, 340074,
    337919, 309260, 84266, 98396, 354641, 421579, 32089, 320234, 383572, 126507, 18687, 344366,
    311738, 427912, 415083, 6149, 318064, 20656, 20756, 380467, 423722, 311352, 364538, 255360,
    301008, 414231, 75554, 352821, 88641, 312520, 89148, 208358, 424177, 289265, 22345, 407244,
    258927, 215008, 407307, 59260, 403420, 8343, 264319, 245789, 397827, 324247, 366152, 8845,
    353205, 410383, 285874, 342335, 102853, 412842, 265022, 400761, 179870, 307735, 281291,
    265094, 403790, 122076, 242903, 52111, 353578, 370567, 239331, 308682, 93716, 252710]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [267834, 126914, 81, 78827, 100758, 10005, 66927, 69646, 34638, 233547, 46045, 93969, 208153,
    161381, 104094, 34921, 613, 193317, 26868, 34972, 26944, 35174, 303106, 150384, 368302, 34777,
    61721, 112315, 299024, 107824, 268043, 248858, 44737, 1821, 150978, 46713, 266953, 288177,
    262053, 300342, 72513, 301925, 270746, 70791, 161527, 123217, 205861, 3733, 68395, 49588,
    28301, 218198, 28771, 13566, 44161, 243758, 67426, 123675, 293473, 288203, 65474, 3273, 5558,
    310274, 190485, 381677, 381707, 429533, 405955, 340590, 376750, 424709, 333184, 128424]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [34401, 126914, 78827, 10005, 69646, 34638, 66927, 93969, 78843, 161242, 310127, 10050, 125476,
    46045, 27300, 303106, 124528, 35174, 104094, 26868, 10798, 39377, 34972, 11653, 161381, 49277,
    298936, 79784, 311097, 205861, 34777, 123217, 80444, 299024, 138886, 64505, 107824, 268043,
    107197, 12236, 101208, 1587, 1821, 11097, 94666, 279285, 3787, 201558, 339661, 350456, 123675,
    262326, 262053, 72527, 301925, 181156, 103014, 260795, 266439, 44033, 95405, 112568, 3733,
    68395, 79809, 190333, 288151, 50435, 81901, 125254, 248213, 243758, 81401, 73105, 293473,
    116875, 284853, 163637, 118038, 185975, 288203, 65474, 383535, 190485, 290244, 273236, 139188,
    141045, 18478, 7532, 279950, 203327, 249990, 368526, 387869, 240080, 376750, 203509, 333184,
    276709, 315640, 128425]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [267834, 34330, 126914, 78827, 10005, 69646, 34638, 66927, 10050, 79784, 10994, 37623, 613,
    10798, 34962, 279285, 150478, 35174, 38925, 104094, 66395, 64505, 34777, 298936, 266439,
    311097, 53700, 368302, 299024, 161242, 107824, 1267, 12236, 38962, 95405, 112568, 11097,
    79809, 94666, 11776, 201558, 116875, 72513, 85684, 132011, 79019, 49430, 44033, 101208, 70791,
    44778, 266485, 49588, 180253, 11461, 190333, 13566, 62202, 201645, 125254, 169926, 201184,
    294111, 123675, 293473, 304737, 118038, 55806, 185975, 288203, 73718, 301925, 383535, 360517,
    180711, 3273, 405266, 83843, 273236, 65726, 426394, 98615, 288516, 63535, 344853, 191739,
    340590, 7532, 129064, 240080, 376750, 128425]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [267834, 34330, 126914, 81, 78827, 10005, 100758, 10050, 37623, 10994, 208153, 142032, 49286,
    613, 79784, 247672, 10023, 161381, 104094, 279285, 34921, 1267, 34962, 66395, 107824, 303106,
    95484, 44737, 368302, 11790, 79162, 34776, 270746, 112568, 205861, 11097, 299024, 266953,
    299452, 211831, 300448, 300342, 16842, 72513, 180711, 158006, 150858, 150978, 80444, 39857,
    49588, 94666, 46713, 288059, 13566, 52933, 14804, 320618, 201645, 50529, 293473, 304737,
    109845, 347842, 223388, 242376, 65474, 383535, 360517, 407640, 3273, 48664, 5692, 63535, 7046,
    405955, 231250, 340590, 318454, 129064, 339995, 424519, 122526]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [9954, 108714, 34318, 285602, 266306, 78784, 48461, 63128, 81, 208505, 109169, 128466, 34712,
    52572, 161381, 325, 193317, 260711, 311011, 195238, 37651, 68213, 43849, 270, 37645, 205443,
    94376, 100741, 100758, 111317, 66372, 266355, 27192, 205380, 220099, 103111, 107780, 42578,
    44579, 38853, 26868, 66330, 38953, 107809, 69870, 107849, 34921, 236389, 114954, 70132,
    300188, 157892, 368866, 205495, 163359, 27904, 147168, 286885, 94957, 279864, 277864, 11018,
    27534, 266604, 28301, 189229, 361602, 80322, 282347, 199557, 248858, 128598, 94978, 217474,
    150978, 34972, 310699, 221974, 39050, 11559, 70323, 109332, 406956, 293976, 250119, 80181,
    28535, 252760, 189512, 235432, 259242, 222030, 104518, 303106, 97326, 115866, 95256, 95278,
    205691, 193484, 53773, 377302, 79754, 260967, 11226, 260795, 109985, 104311, 45223, 112282,
    80570, 70550, 1821, 112315, 260899, 261031, 95638, 268072, 70619, 1263, 44737, 101565, 1413,
    206236, 208763, 158296, 104103, 158006, 282178, 180332, 162035, 163773, 80100, 189304, 44803,
    40556, 101638, 37909, 70821, 223186, 159009, 222629, 68620, 350444, 96474, 208917, 72807,
    250217, 250061, 52933, 176018, 261340, 3981, 29635, 169667, 29660, 211831, 40022, 339642,
    311513, 72972, 198571, 329638, 128811, 243758, 210983, 195300, 223277, 13154, 63242, 248006,
    292318, 136703, 29799, 40759, 38382, 109751, 330799, 206604, 250316, 73121, 211909, 142993,
    195272, 180500, 148981, 30756, 103414, 149046, 223150, 148722, 81699, 109494, 148747, 169851,
    189711, 211738, 13579, 229438, 280884, 206316, 29562, 211800, 3929, 112687, 362094, 67170,
    242334, 343406, 185911, 242162, 50557, 200301, 269677, 159142, 371559, 376077, 140181, 168550,
    12488, 261275, 236629, 101878, 55700, 143128, 315615, 164238, 300629, 254958, 112744, 50711,
    72361, 164545, 153211, 236643, 147739, 143369, 112481, 129212, 382691, 50907, 250525, 198738,
    177939, 29057, 67298, 147614, 270055, 46713, 337183, 116070, 357769, 236419, 218198, 28771,
    101688, 222720, 208879, 40649, 14757, 327145, 255626, 54857, 28889, 272756, 50490, 71391,
    4056, 81433, 261241, 376122, 247690, 272857, 299478, 123353, 211895, 290186, 228225, 15022,
    273349, 179460, 14389, 131743, 117607, 123388, 117665, 360494, 248282, 127318, 159275, 84614,
    319380, 46207, 3085, 45525, 40251, 223388, 131921, 180990, 392788, 153257, 46948, 144047,
    67502, 113207, 310248, 407640, 272943, 36554, 144059, 357817, 113250, 5463, 127113, 143411,
    51012, 43254, 67518, 160993, 38421, 304520, 206057, 312977, 206687, 159475, 209306, 212386,
    229760, 273513, 66857, 325195, 290235, 227977, 143621, 179114, 294708, 98300, 226697, 299996,
    288251, 250720, 117218, 208234, 85390, 85415, 29204, 249748, 98354, 152994, 248073, 124789,
    153037, 36857, 271426, 170623, 81616, 188283, 407897, 205718, 3833, 139407, 54921, 82438,
    301601, 195694, 280472, 181327, 179083, 111877, 162126, 181353, 84474, 243829, 36457, 194133,
    281667, 16582, 315085, 218301, 279382, 128922, 273403, 97911, 300342, 55836, 5400, 55037,
    176171, 212057, 317802, 126225, 255335, 316558, 339897, 295036, 143401, 65569, 126016, 188520,
    85737, 369561, 85757, 411336, 132132, 177971, 233932, 429393, 132187, 132194, 282588, 304585,
    3530, 300708, 212400, 102260, 177448, 211163, 102303, 132472, 310293, 205796, 14662, 250549,
    55462, 322811, 40472, 4998, 139188, 74077, 338197, 248618, 137675, 200709, 287262, 346829,
    141087, 153045, 159583, 107582, 3671, 326506, 84266, 102354, 236469, 326880, 180639, 286969,
    346747, 193705, 143221]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [137250, 334471, 147502, 250383, 3273, 212343, 267100, 351665, 279403, 326869, 304921, 170999,
    96056, 56130, 171027, 416294, 109045, 206098, 250747, 273253, 237225, 325305, 97161, 30474,
    144549, 17657, 68812, 158888, 194360, 309260, 250753, 432146, 212793, 190586, 273745, 413417,
    316193, 126444, 141089, 18286, 408645, 396716, 311973, 421579, 295242, 426550, 98497, 404061,
    408466, 190837, 36920, 268823, 113789, 194455, 86325, 113819, 226977, 344309, 352179, 86430,
    383572, 18732, 423856, 337651, 288552, 118567, 368618, 381707, 344366, 311738, 341494, 256255,
    293113, 145243, 115198, 206886, 335895, 19045, 323040, 6218, 244733, 410088, 283049, 262906,
    399669, 402021, 381730, 401076, 194528, 331893, 331910, 171744, 396843, 202124, 270649,
    350407, 283094, 182343, 413506, 413146, 374149, 392994, 148178, 389853, 138010, 74658, 355731,
    224340, 74688, 127977, 341588, 32614, 318094, 119050, 389247, 291066, 153753, 286303, 355786,
    20756, 283384, 269092, 332350, 245207, 405878, 419675, 230970, 274955, 256644, 323552, 358212,
    411324, 344862, 429416, 182998, 429438, 224653, 128081, 288976, 214369, 409891, 191795, 58022,
    75230, 401233, 161651, 406495, 429448, 20965, 398857, 309826, 187894, 187237, 358380, 127180,
    41683, 414231, 172520, 154304, 405009, 58229, 321322, 172566, 259830, 415837, 251808, 368480,
    338640, 417521, 364592, 365935, 275235, 75591, 322126, 191998, 325377, 345128, 58319, 21458,
    417713, 58330, 387784, 339909, 263904, 283518, 405999, 428433, 330493, 348424, 315373, 291843,
    418853, 281170, 183451, 386083, 291117, 183543, 162596, 224807, 115299, 404412, 388553,
    326057, 224938, 421730, 306605, 386778, 340843, 203154, 364739, 369301, 186957, 402181,
    346413, 120005, 349318, 155011, 275751, 407307, 33320, 338956, 225080, 415503, 306797, 22449,
    211309, 432963, 382122, 215087, 432181, 128144, 320975, 318454, 347307, 76208, 375896, 330088,
    365004, 237972, 366135, 89913, 400525, 178561, 299732, 306955, 306963, 339212, 332889, 326122,
    336348, 8556, 401510, 186266, 257374, 287584, 307044, 51640, 23081, 392677, 340498, 369981,
    427624, 243266, 337948, 326824, 184225, 411578, 128360, 366201, 173950, 425275, 168773,
    387313, 358716, 238445, 192833, 346208, 163524, 342263, 188981, 360953, 155823, 429464,
    318607, 411599, 395425, 90655, 90657, 115343, 386214, 310026, 394915, 367177, 386897, 90814,
    358784, 412816, 393251, 203773, 421821, 379288, 168798, 345527, 291138, 418282, 246186,
    387909, 373857, 247785, 399205, 428769, 423408, 293619, 382323, 396440, 197196, 33716, 193147,
    427224, 342488, 156381, 397766, 208430, 77150, 121565, 195157, 394326, 174542, 174559, 24307,
    174572, 307706, 353378, 307722, 388704, 430367, 399309, 350351, 204342, 265094, 174662,
    361551, 307831, 376916, 174691, 333303, 77516, 421224, 77536, 249274, 265183, 278722, 100107,
    390267, 402609, 411685, 219700, 174793, 400031, 100145, 383269, 281987, 259931, 188029,
    345666, 92253, 47904, 243087, 330119, 424496, 301363, 345720, 128424, 424517, 25119, 238777,
    284352, 52078, 411287, 176663, 390686, 299934, 388823, 357095, 161745, 366816, 290712, 298328,
    424588, 239104, 426564, 371099, 315560, 93007, 165737, 160486, 397417, 363664, 157285, 108251,
    188098, 100322, 226081, 329387, 330727, 342987, 371844, 207909, 221033, 410662, 148924,
    226149, 408356, 399543, 404827, 308682, 391139, 356677, 100509, 363793, 234945, 236002,
    387091, 286651, 239453, 419293, 26369, 163024, 78596, 277784, 427654, 419297, 185666, 333702,
    425003, 240404]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65c0 : List Nat :=
  [26586, 26668, 66304, 69646, 127260, 26684, 260652, 100774, 243482, 161228, 64528, 68243, 34493,
    448, 69335, 199446, 161799, 480, 26944, 233547, 45736, 79162, 94839, 340521, 260267, 27168,
    53403, 109185, 142077, 266330, 42568, 243503, 63097, 129149, 340026, 79032, 157793, 64468,
    199422, 38789, 26740, 69753, 48817, 267993, 279242, 100847, 94274, 208658, 34421, 43645,
    205478, 189111, 747, 10458, 150384, 68525, 169538, 249962, 150652, 331596, 115487, 1208,
    114875, 112032, 12099, 288007, 357729, 311033, 104417, 67004, 80240, 189522, 35445, 293470,
    27395, 235399, 53844, 254653, 199227, 266400, 101528, 267651, 39365, 49358, 66957, 10590,
    199774, 11311, 199669, 11632, 115568, 125596, 125578, 42735, 35921, 129903, 205658, 28021,
    142032, 333727, 35873, 158372, 129948, 28096, 229069, 158100, 11705, 44077, 61721, 70562,
    169225, 74287, 200132, 34545, 38089, 80081, 43915, 199239, 103518, 300282, 205829, 293882,
    226556, 12162, 271381, 280990, 136569, 49870, 150735, 70919, 150805, 260950, 300573, 210952,
    142805, 79797, 70647, 272526, 38151, 101664, 13566, 128759, 1978, 128773, 211766, 188329,
    28854, 206434, 3965, 271562, 338071, 82145, 279312, 49807, 160851, 291347, 294100, 36397,
    181658, 168670, 197716, 236992, 28050, 80609, 269902, 294037, 124589, 35971, 196108, 107957,
    147416, 123237, 80604, 161527, 72786, 200837, 62125, 123266, 293225, 29452, 136968, 147448,
    46770, 72839, 104823, 12789, 326659, 2586, 300396, 13735, 277926, 327253, 14821, 71733, 96449,
    290133, 200279, 16439, 381005, 148998, 201697, 147402, 104970, 53033, 109832, 262351, 341126,
    170884, 304822, 72602, 309089, 41136, 236911, 38402, 338174, 270578, 312993, 83717, 190454,
    194290, 3483, 152758, 310264, 310274, 17500, 261484, 97170, 152076, 31982, 29256, 269629,
    97310, 12301, 28527, 28091, 260874, 1315, 150931, 28446, 344221, 54095, 54099, 180428, 123295,
    69012, 254925, 222757, 40661, 196496, 97408, 330276, 163909, 13817, 72893, 12934, 43973,
    108924, 237053, 241230, 408606, 200223, 2215, 62228, 127788, 127798, 43067, 82984, 337861,
    30928, 14077, 83018, 151482, 103694, 50159, 158687, 311149, 268601, 273326, 95586, 137064,
    270126, 46890, 237110, 280802, 340966, 131689, 226872, 143215, 406665, 212233, 14436, 378834,
    268628, 143909, 83150, 15104, 179089, 220549, 72513, 161579, 185992, 186012, 117737, 53111,
    31287, 339840, 313095, 158755, 117809, 126001, 3246, 3262, 130991, 15497, 4623, 31484, 159416,
    105692, 51037, 167211, 15558, 164305, 96934, 30178, 137460, 250695, 220430, 294849, 152672,
    187616, 83711, 65623, 56042, 55347, 362015, 126330, 380281, 41233, 171092, 123858, 84054,
    55429, 211037, 85367, 97110, 126352, 261873, 3581, 17563, 209392, 40487, 209721, 158360,
    85502, 82794, 383026, 340808, 330389, 84243, 128985, 278264, 408445, 355385, 190679, 313198,
    301645, 212934, 426032, 221624, 355499, 423114, 418074, 188646, 313331, 315241, 368942, 56978,
    19198, 148813, 19375, 234159, 368445, 305621, 20656, 162463, 346849, 227194, 364211, 224591,
    384900, 315350, 183196, 402172, 183319, 172620, 410188, 58295, 365978, 395254, 32962, 390031,
    7917, 363109, 345265, 376574, 165116, 208358, 126724, 186145, 395362, 283683, 129401, 183835,
    407324, 324106, 264305, 413990, 400266, 382257, 353139, 400545, 207527, 291937, 234401,
    187343, 69178, 23710, 291981, 414497, 361824, 160088, 301212, 162776, 165388, 62785, 160141,
    286527, 99966, 121665, 100012, 121699, 336860, 375113, 174775, 111103, 366539, 428660, 342597,
    307989, 141698]
private theorem eq65c0 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 4, 3) (1, 0, 1)
  c65c0 = m65c0 := by decide +kernel
private noncomputable def c65c450 : List Nat :=
  [350080, 370439, 157177, 260021, 383473, 135557, 226101, 204923, 354630, 141938, 175611, 266246,
    421263, 399602, 185706, 243465]
private theorem eq65c450 : m65c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 4, 3) (1, 0,
  1) c65c450 = m65 := by decide +kernel
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 4, 3) (1, 0, 1)
  (c65c0 ++ c65c450) = m65 := (fastChain eq65c0 eq65c450)
private noncomputable def c66 : List Nat :=
  [49204, 34410, 34351, 150244, 60, 124438, 10036, 27212, 27124, 26849, 150333, 303816, 100714,
    49240, 754, 529, 34629, 94351, 100997, 258414, 103338, 94390, 94062, 42766, 150272, 208682,
    125673, 63216, 277817, 772, 79477, 79436, 255597, 169570, 180315, 287359, 107197, 53827,
    150835, 12017, 1638, 161371, 12265, 80174, 94747, 67407, 280940, 147387, 48976, 151816,
    233675, 206146, 85476, 49872, 1361, 128706, 12002, 49609, 95652, 299126, 28719, 150927, 38214,
    228089, 209080, 279310, 166271, 209504, 44194, 315003, 82313, 73010, 320040, 95927, 149949,
    103734, 253550, 31083, 56296, 269693, 13394, 72234, 152276, 143891, 175951, 316936, 177291,
    46545, 67534, 170495, 259759, 14597, 412515, 261767, 14646, 31847, 5050, 138860, 62017,
    347863, 273280, 361448, 231250, 283481, 68898, 356031, 187440, 203029, 196986, 264129, 59225,
    348004, 99713, 430222, 174300, 121727, 257740, 91816, 242883, 138477, 160445, 175663]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [63085, 34351, 60, 100632, 69968, 106985, 10036, 27212, 115467, 26849, 150333, 52610, 94351,
    160760, 114863, 104286, 714, 140324, 150272, 229272, 45836, 129794, 114923, 103338, 107197,
    53827, 268097, 161371, 772, 199486, 79314, 287359, 79477, 70521, 66982, 52902, 180315, 303057,
    127715, 28864, 333771, 93986, 79436, 1361, 49609, 1638, 187042, 63216, 269654, 180811, 228089,
    2681, 315003, 147387, 48976, 131640, 180853, 152278, 143891, 201356, 412515, 261767, 206146,
    68481, 288043, 38120, 49588, 255597, 94747, 255549, 239613, 82827, 325774, 38214, 103611,
    159097, 2189, 166271, 64187, 73010, 261377, 320040, 103734, 72234, 128890, 130648, 72303,
    168616, 277991, 17007, 407832, 177291, 46545, 166062, 167587, 281071, 181586, 31847, 363957,
    4981, 158878, 131533, 74580, 348859, 250923, 319640, 415869, 401042, 268970, 357999, 186764,
    88441, 355981, 252093, 381487, 196986, 289435, 366396, 381438, 174300, 63557, 397675, 121727,
    257740, 242883, 326233, 138477]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [63085, 315673, 98, 34351, 100632, 150244, 93969, 206, 27212, 10244, 10023, 205420, 115391,
    93986, 115467, 330954, 69682, 272382, 79098, 142761, 157947, 139068, 52610, 150272, 79184,
    300238, 100714, 311425, 27432, 94390, 94105, 79314, 10256, 287313, 277836, 376003, 222465,
    94530, 139869, 268097, 1826, 140324, 129794, 114923, 255597, 34865, 35908, 53827, 291506,
    125665, 63216, 161345, 272719, 180811, 2681, 152278, 143891, 344093, 333771, 206146, 31847,
    153592, 68481, 64162, 61708, 35244, 70967, 288043, 151002, 44760, 52902, 49588, 94747, 255549,
    82827, 127715, 325774, 103611, 74296, 55600, 2189, 64187, 261377, 320040, 110080, 180853,
    130648, 277991, 97763, 261604, 107224, 195899, 36499, 15287, 180735, 15470, 166062, 30258,
    167587, 190516, 181586, 14646, 294377, 363957, 158878, 391572, 431010, 322986, 182229, 206958,
    274918, 338572, 231250, 355981, 381487, 196986, 289265, 75751, 343201, 370025, 430043, 384817,
    278715, 257763]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [49204, 34395, 10167, 94198, 60, 150244, 10036, 27212, 93986, 205420, 69682, 100714, 49240,
    69929, 10244, 52611, 45750, 300238, 272382, 94390, 115391, 139068, 27432, 229272, 529, 150272,
    94105, 277817, 1826, 208682, 222465, 268097, 255597, 125673, 169570, 80174, 63216, 287313,
    287359, 34865, 139869, 49872, 1361, 70801, 150927, 104572, 161345, 180811, 123341, 147387,
    209572, 73105, 167413, 412515, 206146, 138860, 62017, 193848, 74152, 109289, 53827, 61708,
    150835, 290019, 291506, 281642, 299126, 28719, 1219, 49588, 180315, 55600, 2189, 279310,
    253550, 31083, 110084, 13394, 72235, 84438, 242434, 45338, 159254, 15287, 200448, 194223,
    151816, 177291, 220839, 170495, 147504, 167587, 14597, 198755, 261767, 190516, 293530, 85359,
    14646, 5050, 85476, 30566, 361448, 338572, 231250, 231340, 364637, 187440, 165174, 264129,
    75751, 222148, 99713, 430222, 351589, 186298, 340340, 333295, 257763, 414908, 242788, 205301]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70c0 : List Nat :=
  [298901, 63085, 114804, 26620, 69646, 127260, 100632, 98, 93969, 233547, 129149, 52610, 161218,
    69335, 64528, 38795, 10417, 340026, 79098, 79032, 115391, 100819, 142077, 42568, 243503,
    160760, 444, 293641, 279242, 46045, 63097, 48151, 94401, 107093, 157793, 26740, 298971, 68525,
    115467, 53844, 10244, 193404, 1208, 80242, 259360, 39175, 39365, 311425, 235399, 266620,
    129739, 254653, 70026, 104255, 301760, 140324, 303852, 150642, 240718, 268223, 53827, 67004,
    169517, 285644, 150384, 129903, 169563, 157975, 205658, 199669, 94258, 49358, 104286, 125578,
    107197, 68481, 52902, 103197, 108757, 240981, 158372, 288043, 210952, 11705, 151002, 12166,
    114923, 217604, 272299, 70676, 35921, 64866, 260958, 196108, 95620, 107957, 61721, 161527,
    129794, 311064, 186353, 49870, 103518, 268097, 1219, 28446, 104222, 1978, 200132, 261190,
    160785, 97310, 12301, 80590, 1447, 196092, 123237, 142805, 123231, 49951, 187042, 150931,
    123567, 180811, 12789, 128773, 206434, 163587, 136573, 294884, 80609, 136433, 11152, 12002,
    300282, 150890, 293876, 261085, 38151, 112960, 325774, 261314, 71178, 103611, 2681, 69463,
    74296, 30891, 49807, 320040, 130068, 130596, 137064, 152278, 160970, 83109, 341134, 170401,
    72602, 31480, 53171, 333771, 38465, 181586, 236992, 269629, 28527, 200837, 268499, 293225,
    29454, 101664, 304371, 272719, 127715, 81148, 97486, 96284, 71252, 321984, 355301, 159097,
    54395, 2189, 81350, 228182, 95811, 288177, 64187, 194085, 46373, 279898, 294082, 201697,
    95584, 16456, 180853, 212233, 282572, 143891, 179089, 185975, 311163, 55043, 212542, 180735,
    127123, 309089, 4634, 170930, 159416, 51037, 181503, 38402, 304894, 46545, 196631, 105756,
    166062, 167234, 56042, 85064, 167587, 153387, 362015, 126330, 171078, 84054, 288266, 261875,
    31847, 3581, 40487, 194311, 158878, 132766, 153592, 74187, 149407, 147416, 62105, 158138,
    196157, 255549, 36127, 81064, 136968, 112632, 42997, 284800, 71185, 389756, 198200, 187098,
    200223, 82984, 16439, 151482, 261377, 103694, 311149, 397521, 268601, 44871, 44230, 226872,
    109832, 250430, 268628, 241245, 261604, 45338, 278156, 126139, 65397, 164565, 16694, 143337,
    46928, 270190, 190131, 4298, 72527, 54631, 281050, 31287, 290198, 54641, 15470, 117032,
    229585, 38052, 41171, 322635, 259412, 105783, 132517, 171092, 123424, 211037, 322666, 294377,
    363957, 302554, 72692, 281095, 84243, 128985, 278264, 355385, 149442, 110389, 300723, 432048,
    311209, 250890, 383045, 300770, 426032, 369623, 400149, 413028, 383609, 408720, 365709, 6198,
    221664, 213438, 148813, 365746, 300940, 268970, 262968, 218865, 139665, 234159, 387634,
    310784, 256416, 241522, 186764, 119023, 403240, 306032, 20656, 234282, 410995, 236194, 423698,
    313613, 429533, 191816, 422882, 126648, 231196, 191922, 249830, 58295, 296685, 21515, 385571,
    234327, 7658, 259853, 21770, 183522, 202889, 363105, 345265, 115323, 376574, 390919, 381487,
    58782, 183596, 208358, 196986, 406765, 386787, 289265, 374021, 324012, 283683, 22345, 203270,
    258927, 340219, 22767, 423571, 237928, 370901, 392819, 382144, 242238, 89976, 349360, 178588,
    247464, 332913, 424709, 370010, 382257, 23438, 174008, 59787, 207527, 37234, 195057, 403529,
    187343, 366396, 381438, 384817, 203741, 414497, 423381, 339282, 184530, 393630, 114626,
    337249, 111080, 411149, 24035, 156327, 333184, 424147, 234565, 121665, 397675, 42146, 371938,
    221884, 219781, 134635, 286591, 122076, 92417, 259972, 176652, 379718, 363645, 383473, 135557,
    93225, 353579, 391126, 282085, 122729, 242789]
private theorem eq70c0 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 4, 1) (1, 0, 1)
  c70c0 = m70c0 := by decide +kernel
private noncomputable def c70c450 : List Nat :=
  [406446, 61471, 233465, 391525, 175611, 423494, 325623, 160668]
private theorem eq70c450 : m70c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 4, 1) (1, 0,
  1) c70c450 = m70 := by decide +kernel
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 4, 1) (1, 0, 1)
  (c70c0 ++ c70c450) = m70 := (fastChain eq70c0 eq70c450)
private noncomputable def c71 : List Nat :=
  [26586, 34351, 48128, 26684, 260652, 205398, 69968, 199446, 109185, 282294, 26944, 448, 243482,
    34777, 260267, 68243, 53403, 267993, 199422, 64468, 10458, 100924, 161797, 34421, 10746,
    249962, 208658, 772, 199486, 205478, 714, 300238, 112032, 28021, 123082, 43738, 150380,
    266400, 115487, 53620, 104417, 377863, 104131, 35445, 199227, 79314, 303041, 64545, 150735,
    168431, 125596, 402511, 243125, 267651, 53878, 44077, 205829, 70375, 94072, 287359, 331596,
    10590, 199239, 199774, 255597, 45273, 28864, 147387, 27300, 402481, 101528, 38089, 29256,
    43915, 39843, 129948, 79641, 94747, 239613, 189568, 13566, 128759, 13612, 72839, 2586, 300396,
    49172, 28854, 54352, 381005, 48976, 160851, 273326, 131640, 128890, 72303, 15104, 140452,
    41166, 55347, 310274, 261484, 82794, 100847, 28050, 95498, 28091, 49609, 70562, 70600, 226556,
    62125, 82827, 254925, 147448, 97408, 130174, 38214, 104823, 166027, 327253, 13817, 72893,
    12934, 167039, 279312, 43067, 2991, 268335, 235309, 103734, 46890, 340966, 131689, 143215,
    166834, 116881, 300455, 304746, 3246, 250385, 15497, 130998, 163235, 177291, 83639, 118113,
    137460, 250695, 194290, 198760, 164763, 55429, 4981, 209721, 131533, 340808, 316729, 250923,
    315241, 19198, 149587, 413497, 19375, 110612, 364211, 381218, 390031, 283583, 186145, 129401,
    183835, 411050, 324106, 120605, 381096, 186998, 400266, 326189, 387240, 319851, 232404,
    265040, 99966, 100012, 336860, 359200, 93704, 354630, 149881]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [69615, 49204, 26586, 34361, 34351, 34401, 69659, 45157, 34382, 198422, 94109, 69968, 282294,
    100652, 66927, 314902, 34421, 161254, 27266, 150380, 714, 26880, 123082, 772, 277836, 70375,
    27097, 49288, 303041, 376003, 109200, 104417, 95411, 45273, 28021, 10807, 35199, 39506,
    377863, 61708, 94072, 111563, 331596, 402511, 35908, 35950, 125634, 79641, 64898, 205829,
    260860, 266951, 71545, 81819, 13612, 49172, 167039, 139092, 113107, 179400, 27300, 199239,
    28091, 269900, 70600, 70731, 103318, 12265, 112369, 38214, 29522, 128757, 71578, 104700,
    13960, 303145, 241319, 268335, 136681, 123334, 164173, 160851, 270126, 131640, 128890, 83120,
    166834, 116881, 300455, 36572, 73878, 41207, 85198, 273536, 361658, 29147, 164763, 153559,
    325808, 123461, 131533, 316729, 97274, 194737, 332327, 127162, 177694, 361750, 120069, 183835,
    381096, 186998, 400267, 345572, 232404, 9573, 114785, 125467, 146876, 93704, 277730]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-1, 8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [34361, 63066, 45157, 315673, 48128, 26684, 100652, 260652, 93954, 10005, 198422, 34382, 206,
    66927, 293740, 94109, 298920, 69682, 26944, 27053, 34764, 34545, 93989, 69780, 26940, 10280,
    95411, 64455, 1826, 277836, 70375, 325206, 26732, 34777, 95179, 236291, 12248, 49588, 104184,
    268004, 27430, 376003, 70081, 53620, 38089, 61708, 255597, 315598, 163073, 2586, 109200,
    35908, 70600, 272380, 299024, 281653, 151253, 311615, 94045, 45204, 217519, 186671, 64545,
    267649, 11123, 35950, 125634, 64898, 70295, 13566, 326659, 81282, 270886, 49774, 167039,
    104700, 104893, 294255, 137493, 179400, 31717, 101488, 312797, 299084, 44760, 198627, 260860,
    139945, 142922, 180546, 29479, 104823, 103616, 81305, 13960, 303145, 151180, 294470, 169734,
    71397, 116385, 293473, 126101, 166834, 151667, 107420, 228272, 320167, 143950, 392834, 186419,
    4671, 250510, 102216, 167255, 262175, 310274, 190485, 29147, 190516, 55429, 123461, 316729,
    381677, 182229, 315241, 427912, 19091, 428548, 237613, 394494, 20684, 253136, 301008, 405955,
    364990, 120069, 183792, 8331, 215177, 238066, 400808, 42046, 310408, 114785, 403790, 265483,
    298094, 253487, 122709]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [26586, 34351, 315673, 26684, 260652, 34382, 206, 69682, 199446, 448, 109185, 26732, 205420,
    94839, 53403, 94109, 68243, 260267, 34545, 142032, 104184, 312797, 267993, 10023, 208658,
    10458, 112032, 94390, 277836, 217589, 35445, 160729, 266400, 10746, 150735, 291506, 95411,
    272380, 125596, 303041, 27432, 376003, 115487, 300238, 114875, 368302, 26944, 94045, 123082,
    217519, 34865, 64545, 104417, 267651, 38089, 199239, 1826, 205829, 255597, 104131, 325206,
    82145, 331596, 11123, 35908, 28096, 44760, 260860, 72839, 211766, 28854, 66957, 29256, 35873,
    70967, 129948, 101082, 199774, 49588, 369338, 147448, 112348, 13566, 81819, 128759, 2586,
    54352, 104893, 66505, 273326, 340966, 167255, 14646, 55429, 206146, 61708, 125634, 35244,
    80604, 226556, 72786, 79797, 62125, 271521, 54099, 189675, 104823, 281653, 13735, 327253,
    13817, 81305, 104700, 279312, 290133, 71397, 43067, 14077, 381005, 160851, 147402, 113107,
    104970, 53033, 46890, 74362, 229877, 181658, 112769, 195899, 53111, 250684, 3246, 15497,
    15558, 102216, 250695, 132220, 190454, 310264, 310274, 190516, 273566, 206089, 147864, 126352,
    209721, 85502, 408445, 407974, 431010, 182229, 315241, 19140, 206958, 149587, 334240, 305974,
    110612, 274918, 404957, 231250, 395254, 67965, 390031, 367806, 75751, 129401, 183835, 324106,
    8331, 215177, 343201, 370025, 361824, 156267, 387240, 418327, 232404, 160141, 99966, 310408,
    100012, 370439]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [267834, 63085, 10005, 26620, 37526, 26684, 260652, 100632, 98, 34382, 27053, 52610, 69780,
    78827, 206, 205420, 100819, 38795, 69682, 104184, 104094, 94045, 293740, 268004, 10189, 79032,
    79085, 10256, 115391, 26944, 63167, 78989, 94470, 34545, 10023, 160729, 42568, 26904, 79110,
    293641, 139068, 79162, 94109, 94258, 26732, 94366, 129739, 142032, 312797, 34865, 28405,
    277836, 613, 100846, 240704, 80354, 95411, 220348, 95179, 311425, 34824, 35950, 1826, 140324,
    199669, 10244, 79294, 125596, 38089, 293876, 161527, 49588, 42785, 280973, 300238, 151002,
    1208, 1065, 11311, 255597, 279242, 272299, 301760, 103197, 11123, 240981, 70967, 1435, 67004,
    52902, 157975, 70295, 94401, 109200, 35921, 61708, 150858, 217519, 189262, 29256, 70676,
    12248, 49909, 35244, 288043, 66395, 303852, 39175, 139945, 95078, 299452, 64545, 53837,
    196092, 196108, 107957, 48951, 198627, 1219, 104222, 368302, 199626, 261085, 280445, 206434,
    74296, 325206, 316684, 163587, 95326, 35908, 64866, 260958, 44662, 125634, 71058, 63291,
    39151, 11504, 49951, 260860, 79797, 28446, 243313, 112960, 195280, 123567, 266953, 81819,
    180811, 72839, 281653, 2681, 108920, 237053, 104893, 2227, 64187, 110080, 143950, 55043,
    212079, 105116, 333771, 262175, 218134, 181586, 293907, 136433, 11166, 124589, 101082, 44760,
    70655, 369338, 36113, 124957, 127715, 325774, 71178, 104823, 326659, 14804, 71686, 103616,
    43973, 55600, 270894, 280461, 49774, 104700, 2189, 95811, 71397, 311149, 113107, 330183,
    74362, 340966, 151677, 126139, 388302, 65042, 170057, 281689, 102167, 186012, 170401, 310479,
    181503, 304894, 280145, 286236, 82720, 190462, 167587, 167255, 310274, 190516, 233947, 171078,
    31717, 179618, 97110, 187551, 158372, 254350, 80590, 294037, 266631, 320576, 62105, 170100,
    235163, 243143, 96212, 29452, 170684, 147448, 272719, 42997, 13566, 261314, 12843, 250640,
    117398, 81305, 2843, 151167, 381617, 116379, 107353, 116387, 49807, 279898, 291347, 73105,
    116447, 83058, 223333, 44230, 261604, 45338, 181679, 240580, 82600, 404047, 164565, 50766,
    226669, 223373, 97977, 72513, 147768, 195899, 53111, 153314, 290206, 339840, 4634, 4671,
    31484, 159416, 229584, 15558, 17122, 295045, 3364, 67059, 41171, 190248, 85064, 105783,
    273566, 164731, 123424, 14646, 55429, 101488, 355385, 86015, 383045, 113753, 391627, 237269,
    262664, 268875, 380336, 113879, 431010, 400149, 421600, 317302, 415049, 341522, 359714, 19140,
    206958, 348900, 428548, 19321, 334240, 313398, 357971, 191221, 119023, 20656, 274918, 236194,
    98980, 313613, 7046, 224700, 364538, 362904, 301008, 405955, 402153, 286105, 345021, 231250,
    207356, 67961, 21815, 21862, 367806, 363105, 358522, 320441, 89148, 196986, 326967, 237928,
    370901, 89856, 392819, 99352, 89976, 349360, 178588, 391860, 324276, 247464, 238066, 8543,
    238128, 76690, 363912, 343201, 370025, 320521, 336564, 37234, 314210, 37274, 219524, 430043,
    384817, 381440, 392666, 174300, 47700, 102853, 333184, 403790, 286591, 122076, 242903, 265483,
    298094, 253487, 278999, 25797, 298411, 350119, 93225, 308650]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [298901, 114804, 69646, 161218, 233547, 157947, 27212, 69335, 69769, 150272, 448, 27237, 94839,
    150735, 287313, 298971, 63097, 157850, 208658, 10458, 115487, 64162, 236291, 291506, 187042,
    175785, 27168, 266620, 49358, 42735, 61721, 272380, 254653, 150384, 49870, 97310, 12301,
    199774, 169517, 280351, 185734, 312179, 158617, 107093, 139869, 150805, 95148, 68525, 169225,
    80604, 12166, 205658, 101664, 236099, 54352, 30891, 279312, 43067, 160851, 273326, 160970,
    36499, 15287, 222682, 244151, 85367, 206146, 261875, 129948, 28096, 300282, 123237, 142805,
    150931, 200837, 136968, 142922, 40661, 196496, 81140, 96284, 211766, 277924, 13817, 28959,
    113073, 337861, 66505, 320040, 147402, 104970, 53033, 229877, 212233, 278146, 211975, 48629,
    223400, 270190, 188472, 167211, 250511, 278018, 164305, 250695, 166062, 310264, 344093,
    126330, 304952, 132517, 171092, 206089, 288266, 85359, 126352, 410010, 190619, 311209, 334654,
    213438, 218865, 391656, 19379, 139665, 234159, 380509, 75150, 429533, 271170, 355917, 390031,
    115323, 289265, 22767, 423571, 302387, 424709, 336487, 387240, 219551, 337702, 135557, 226101,
    406446]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [166768, 63070, 93954, 298901, 48128, 114804, 100652, 69646, 45157, 127363, 45764, 94146, 63974,
    233547, 198422, 10280, 34764, 69335, 93989, 430, 115487, 64455, 444, 70600, 12166, 10417,
    285644, 150384, 236291, 11712, 254653, 49354, 12301, 64898, 272380, 266620, 107093, 61721,
    68525, 115819, 71036, 150931, 258409, 142922, 82891, 294255, 187176, 137493, 12195, 268223,
    39401, 300282, 123237, 169225, 199776, 12265, 289991, 205658, 208527, 294125, 29479, 267711,
    97478, 236099, 279314, 29764, 217995, 212233, 107420, 228272, 270190, 212542, 159354, 166062,
    53171, 310903, 29147, 175990, 132517, 171092, 84022, 288266, 85359, 226960, 6149, 218865,
    335962, 75150, 429533, 340124, 275193, 401356, 386787, 289265, 424709, 380829, 410383, 400808,
    337702, 371938, 405256, 135715]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [69615, 166768, 114804, 63070, 93954, 100652, 34764, 69769, 94146, 63974, 45764, 252724, 198422,
    93989, 34776, 64455, 286003, 430, 308890, 94666, 127363, 11272, 104450, 11712, 103267, 236291,
    95484, 998, 42735, 10931, 70600, 64934, 289991, 247672, 28096, 12002, 123237, 64898, 115819,
    80604, 271381, 1336, 294255, 316688, 300448, 304737, 16842, 187176, 83884, 53562, 12195,
    39401, 71036, 199776, 70632, 161360, 12265, 205658, 38173, 54792, 82836, 142922, 267711,
    114968, 222786, 13700, 82891, 64997, 95807, 279314, 43067, 261369, 301622, 217995, 31190,
    126101, 107420, 228272, 347842, 138808, 188472, 112804, 383535, 159354, 31286, 180711, 303288,
    278038, 29147, 226953, 405713, 83930, 175990, 84022, 18687, 6149, 311352, 340124, 412187,
    225267, 120950, 410383, 197183, 219551, 418036, 337702, 371938, 405256, 135715]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [93895, 26668, 298901, 66304, 63066, 69646, 252724, 127363, 27212, 100774, 94146, 94839, 69335,
    69769, 107093, 293470, 78897, 53413, 208658, 287313, 45206, 308890, 79451, 233547, 157947,
    236291, 44612, 34776, 109227, 229267, 291506, 39401, 175785, 68296, 27237, 10458, 79497,
    247672, 289991, 300290, 53562, 64162, 12301, 95148, 61721, 80604, 54008, 101664, 54792, 54169,
    316688, 304737, 223400, 16842, 205596, 286003, 139869, 42735, 150805, 107067, 28334, 35971,
    129948, 28096, 123237, 115819, 72794, 71036, 64934, 70632, 176842, 11900, 388268, 221454,
    294125, 136968, 277924, 236099, 279302, 113073, 43067, 95832, 83018, 327311, 147402, 53033,
    277991, 97834, 48629, 55802, 188472, 112804, 212542, 278018, 164305, 335419, 310264, 287470,
    344093, 261728, 178379, 222682, 310903, 83884, 293530, 84022, 126352, 295207, 391656, 19379,
    234159, 237691, 372753, 253136, 75150, 429533, 401356, 32962, 390031, 414820, 363337, 8794,
    203741, 122176, 52326, 25929, 226101, 405256]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80c0 : List Nat :=
  [267834, 26668, 66304, 10005, 69646, 26684, 260652, 98, 150244, 260663, 94200, 52610, 69780,
    161228, 10256, 69769, 34493, 104094, 205420, 94045, 107093, 100774, 104184, 26944, 27237,
    69335, 268004, 79162, 69682, 38795, 53403, 206, 286003, 94839, 94470, 115391, 448, 139068,
    10023, 53413, 79032, 10244, 312797, 150272, 27212, 100714, 157850, 94258, 27168, 69734,
    208658, 233547, 48817, 79184, 79451, 240704, 104450, 100846, 94105, 10458, 311033, 287313,
    43645, 613, 115487, 39175, 199669, 293641, 260760, 67000, 199774, 255597, 157947, 293470,
    34865, 222465, 42785, 125665, 163061, 69753, 254653, 300238, 64076, 70967, 80604, 140324,
    49588, 169507, 303852, 272382, 280351, 287210, 311425, 94530, 139869, 210952, 34545, 272299,
    277836, 333727, 42735, 150735, 35873, 53827, 1065, 11311, 331602, 142032, 291506, 196092,
    151002, 1208, 169570, 38089, 35921, 61708, 299314, 260958, 125634, 1826, 161527, 44760, 28446,
    176842, 81712, 186419, 64162, 150805, 35908, 158372, 12301, 269902, 35244, 28096, 95148,
    123237, 142805, 12162, 79797, 1219, 70655, 11900, 272526, 188299, 189675, 147448, 325774,
    72839, 103437, 104823, 103611, 280445, 338071, 299452, 71870, 340945, 211559, 163414, 147402,
    13394, 181658, 83108, 261604, 268364, 310479, 125596, 12248, 80609, 136433, 294037, 124589,
    129948, 196108, 169225, 39151, 74287, 28719, 52902, 330340, 54099, 36113, 29452, 392629,
    81064, 116668, 101664, 81819, 180811, 2586, 200132, 2681, 13817, 236099, 280461, 54352, 28959,
    312179, 96453, 279310, 43067, 337861, 83018, 301792, 272872, 50133, 124966, 291347, 110084,
    105410, 102007, 311615, 277991, 97763, 242434, 45338, 126139, 211975, 170057, 189830, 346059,
    124749, 65470, 188472, 102167, 55043, 16842, 212542, 107224, 186012, 170401, 15287, 158765,
    161978, 164305, 338174, 31558, 147504, 56042, 190454, 190248, 3483, 167587, 344093, 167255,
    310274, 85359, 85367, 97110, 95326, 261021, 11152, 28091, 260874, 107957, 28685, 62107,
    268097, 72794, 299126, 271381, 68556, 96212, 170120, 136968, 254925, 222757, 247110, 40661,
    127715, 13566, 284800, 281653, 300396, 211766, 13735, 277924, 327253, 55600, 81305, 261578,
    163391, 279312, 127788, 180370, 381617, 113073, 71397, 239798, 200279, 162067, 370670, 66505,
    50603, 50155, 160855, 272107, 103451, 73105, 72235, 131625, 273326, 223333, 104970, 53033,
    137064, 46890, 411222, 229877, 340966, 130648, 186407, 43151, 292494, 83150, 179089, 278146,
    164565, 50766, 48629, 56327, 123750, 223400, 281689, 299541, 188357, 83470, 162205, 72513,
    195899, 53111, 36499, 16901, 180735, 83614, 74559, 117809, 15470, 72602, 130991, 15497, 31484,
    261651, 194223, 151816, 105692, 36572, 167211, 15558, 250511, 181503, 278018, 220839, 46545,
    295045, 250695, 294849, 41171, 335419, 82720, 310264, 126330, 190516, 233947, 153493, 85287,
    380281, 41233, 244151, 14646, 55429, 211037, 17500, 404903, 126352, 206146, 319557, 355377,
    420450, 190679, 86015, 379461, 295207, 212934, 368343, 383045, 426032, 41426, 357883, 362557,
    235749, 378938, 431010, 359714, 133352, 106056, 182229, 315241, 395126, 201933, 206958, 19198,
    334240, 391656, 19379, 234159, 20656, 332327, 236194, 418758, 376477, 75150, 429533, 402106,
    301008, 405955, 271170, 338572, 345021, 245376, 355917, 231250, 154352, 355981, 21770, 363105,
    345265, 187440, 214721, 208358, 186145, 238128, 347468, 343323, 393957, 343201, 49037, 400545,
    320521, 165338, 203566, 222148, 314210, 392666, 301212, 351589, 278715, 257763, 406676, 77770,
    91945]
private theorem eq80c0 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 4, 3) (1, 0, 1)
  c80c0 = m80c0 := by decide +kernel
private noncomputable def c80c450 : List Nat :=
  [141484, 428660, 342597, 92015, 403790, 235117, 291451, 407935, 329907, 122076, 411719, 314522,
    246695, 235967, 333493, 135557, 226101, 351813, 373396, 380960, 353645, 243111, 329483,
    242788]
private theorem eq80c450 : m80c0 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 4, 3) (1, 0,
  1) c80c450 = m80 := by decide +kernel
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-3, 4, 3) (1, 0, 1)
  (c80c0 ++ c80c450) = m80 := (fastChain eq80c0 eq80c450)
private noncomputable def c81 : List Nat :=
  [49204, 26586, 34395, 64528, 93986, 78827, 49240, 127260, 69929, 46053, 243482, 12097, 161799,
    157793, 139328, 529, 480, 27395, 308890, 205658, 42568, 267993, 123082, 109185, 49358, 208682,
    52736, 150340, 80174, 94274, 53844, 129903, 281642, 104572, 249962, 167413, 412515, 277817,
    104417, 49870, 103518, 35080, 150835, 70801, 1435, 11697, 68296, 288007, 3965, 71733, 82145,
    62228, 127798, 30928, 49807, 209572, 103727, 268628, 159254, 151833, 270578, 167536, 312993,
    83717, 261767, 293530, 171100, 341615, 395254, 353139, 353191, 8952, 291937, 310042, 186298,
    375113, 350082, 370439, 157177, 279809]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [26620, 298901, 63085, 64528, 78827, 293740, 63167, 46045, 63097, 125531, 127260, 95411, 115467,
    379755, 53844, 279242, 10189, 39365, 49358, 249962, 290003, 42568, 157793, 95179, 49870,
    288043, 198627, 114875, 66395, 288007, 267993, 94274, 103518, 1435, 101082, 129903, 293876,
    150931, 217556, 368302, 388268, 205658, 199626, 109185, 293907, 320576, 71058, 63291, 300282,
    61721, 28405, 200837, 272719, 81140, 206434, 82145, 95811, 82984, 38291, 279898, 95586,
    167413, 97848, 82600, 404047, 302172, 46928, 185992, 151833, 96934, 304894, 280145, 166062,
    235681, 333771, 293530, 171100, 181586, 415906, 421600, 195529, 149587, 19321, 218865, 139665,
    119023, 313613, 395254, 196986, 51680, 189005, 291937, 430043, 384817, 174300, 310042, 122176,
    370439, 157177, 279809, 25929]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-5, 8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [93895, 26620, 298901, 37526, 63085, 60, 78827, 285439, 63167, 78897, 160729, 293740, 252724,
    34776, 95411, 79294, 44612, 70295, 95078, 34382, 10189, 79110, 94366, 129739, 293180, 308890,
    12097, 279242, 42568, 217519, 288043, 54008, 290003, 302519, 95179, 101082, 198627, 388268,
    71686, 316674, 316688, 44662, 28334, 293907, 193500, 64934, 68296, 206434, 308961, 294253,
    38291, 36406, 268601, 83058, 151677, 304737, 404047, 143950, 55802, 304894, 280145, 261728,
    198755, 333771, 83884, 293530, 181586, 164764, 84022, 35785, 16047, 313613, 380509, 397009,
    174161, 384817, 286591, 122176, 298411, 25929]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9937]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (5, 2, 5) (-7, 8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (5,2,5) (7,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (5,2,5) (5,8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (5,2,5) (3,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (5,2,5) (1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,8,-7) (1,0,1) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,8,-5) (1,0,1) R10.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,8,-3) (1,0,1) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,8,-1) (1,0,1) R10.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,8,5) (1,0,1) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,8,7) (1,0,1) R10.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,8,1) (1,0,1) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,8,3) (1,0,1) R10.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,8,1) (1,0,1) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,8,3) (1,0,1) R10.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,4,1) (1,0,1) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (5,2,5) (-5,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,8,5) (1,0,1) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (5,2,5) (-7,8,7) (1,0,1) R10.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (5,2,5) (-3,4,3) (1,0,1) R10.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (5,2,5) (-1,2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (5,2,5) (0,1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo8.R10.PosY
