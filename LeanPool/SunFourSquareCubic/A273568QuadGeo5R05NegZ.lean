/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R05Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R05.NegZ
/-- Packed bitset 0 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask0 : Nat := sunMask% [
  "fffbff11f11513f315fff115ffffff11f11511f11533f777g13/bf33755f1355ff91755ff5555fff515ff5",
  "5f1f155d9ff9f3ffb37fff7771f93f957d575139311f19111ffffff119113ffffffd5d5559bbf99fffffff",
  "3b33f1d911155fd55ffffff5dff55159f35f1911151915fb3bb7777f77g123/93fb9f9f9ffffffff19111f",
  "fffff11911533b3b399dd9dg18/bfbbbb51bd5155df55f5ff55359f15f1971551911f33bf3777f7771f9bf",
  "91f9311939f11ff931fffffff119719119311119f17999b99fffffff3b37315935111fb1155df5ff5ff559",
  "d9f9df1f39f519b1f33bb37ffffff3ff3f995f11113f11ff9f111ffffff15f11399f9f911ff1599fd99fff",
  "ffffff3bb15f11fffffff55fff555ff55fffffff3ff3351f31f33fb3777f7f79f9bff99f99f9b9bfff999b",
  "fffffff999b9f9999ffb9fd9f99b99ffffffffbbbbf9d9f9fddfdfffddfdfddffdf9d9f9fffffffd9999fb",
  "bfbbfffffffffd7ff5dd555f7df55f5d5g14/55d55555df55g13/7f7f755d555ffffffd5df5555ff557fff",
  "f7f5d5f577d55f7ffff777f7779fffff99fbf9bbfffbg12/99fbf9ddffff99fffd99fbf9fffffffbfffbff",
  "fbf999fbf9fdfffdffffff9dfffdfdfffddbfbffbbfbffffffff9fb7f9b19511939519f19f91ffffff9595",
  "31d5d555b3f737fdddddfffffff3b733dfd55591bd11d7df55dfff55f59f15f1d511d19d1ff3bf37ffffff",
  "3ff3fb33b3f333b333g12/bfbbbbffffff37b737bbbbbbfffffff3b3333fb33333bb3377ff7777ff77ffbf",
  "37f7f77777f77fbbbbbf77f7771fb3f957f5551fb151f3b351ffffff57f555ffffff13b5559fb9dfffffff",
  "f3bf7317b151f3b95157ff5557ff5f17ff55f3f77b53b15g13/3fb7fb119fb3139593f1f593g12/139593f",
  "fffffb9dd9bfffffff7b7b315b5df11bd9b55dfd755ffd7159f97f9979351959fbbbfff77f7f7ffb3f9f19",
  "1f9f3b1ffff9ff1fffffff395f3f193f1f19df5f99bf9fffffff3b7f3f5b3f1f1bff3fffffff5fff5f59ff",
  "5ff99f1f5f1fff3bbf7f7f7f7ffffff1193ff9f9bd9f5f755ffffff11b31191939911ff17bbbbbbfffffff",
  "3b373dd9b9913bb1175df5555ff55f59f15f1f31151b35f33bb3777f777ffffff119113139117g12/77f77",
  "7119f13f59517f9999bfffffff3f33715919377fd5755df57ddffdffffffffbb333ffffff33bf3777f77f5",
  "fdffd55dfff77dfd5fddf7dffffffd5df57d5dff555df55ddffddg12/55dff555ff5fffffff55ff5555dff",
  "5f5df5f55ff5f77ff777fff77ffffff33b333fffffff19913ffffff399111319111319f15b99999fffffff",
  "bb3b37dd55531b91975df557fff5537bf37ff9111ffffffb3bb3777f7771fd3f913971137b3f3f3b333g13",
  "/19f11ffffff9ff99bfffffffbb3b355f555ffffffd5df5d55ff5d9d9f9df1b11155d5ff3bbb3777f7ff1f",
  "f3f91f93191ff31bffd319ffffff3f93f91fd31b1f971ddfffddffffffffb33b1f93199fbb1fffdf5d7fff",
  "fd1f9f1dffb3bbff931f7fff7fffffff5f93ff1fd1191f911bfff159ffffff1f91391f951d1ff51dg14/bf",
  "3b1f91193fbb3b5fdf5f7fff5d1f9f1dff911f5f993f3ffb3f7ff77f1fb3f9ffbf11ffbf11ffb999ffffff",
  "5fff551fb1115fb53f9ff999ffffffffb33b1fb1913fb9115fff555fff551fbf15ffb333dfb5ff3fff377f",
  "f7773fbff9fdfff95f9f11f59f11ffffff159ff1159f315d9f159dbff9fffffff7bf3f159f1115bf1155df",
  "f5ddffdd179f17f5df55579fff37bfbg127/"]

/-- Packed bitset 1 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask1 : Nat := sunMask% [
  "fff3ff11f11513f315fff115ffffff11f11511f11533f777g13/3f33715f1351ff91755ff5555fff515ff5",
  "5f1f155d9ff9f3ffb37f7f7771f93f957d575139311f19111ffffff119113ffffff55d5559bbf99fffffff",
  "3b33715911155fd55ffffff55ff55159f35f1911151915f33bb7777f777g122/93fb9f9f9ffffffff19111",
  "ffffff11911533b33399dd9dg18/bfbbbb11bd5155df55f5ff55359f15f1971551911f33bf3777f7771f93",
  "f91f9311139f11ff931fffffff119711119311119f17999b99fffffff3b37315935111fb1155df5ff5ff55",
  "9d9f9df1f31f51931f33bb37ffffff3ff3f911f11113f11ff1f111ffffff11f11399f9f911ff1599fd99ff",
  "fffffff33315f11fffffff55fff555ff55fffffff3ff3351f31f33fb3777f7779f9bff99f99f9b9bfff999",
  "bfffffff999b9f9999ffb9fd9f99b99ffffffffbbbbf9d9f9fddfdfffddfdfddffdf9d9f9fffffffd9999f",
  "bbfbbfffffffffd7ff55d555f7df55f5d5f7g12/55d55555df55g13/7f7f755d555ffffff55df5555ff557",
  "fff77f5d5f577d55f7ffff777f7779fffff99fbf9bbfffbg12/99fbf9ddffff99fffd99fbf9fffffffbfff",
  "bfffbf999fbf9fdfffdffffff9dfffdfdfffddbfbffbbfbffffffff9fb7f9b19511939511f19f11ffffff9",
  "59531d5d555b3f737fdddddfffffff3b733dfd55591bd11d7df55dfff55f59f15f1d511d1951ff3bf37fff",
  "fff3ff3fb33b3f333b333g12/bfbbbbffffff37b737bbbbbbfffffff3b3333fb33333bb3377ff7777ff77f",
  "7bf37f7f77777f77fbbbbbf77f7771fb3f957f5551fb151f3b351ffffff57f555ffffff13b5559fb9dffff",
  "ffff3bf7317b151f3b95157ff5557ff5f17ff55f3f77353b15g13/3fb7fb119fb3139593f1f593g12/1395",
  "93ffffffb9dd9bfffffff7b7b315b5df11bd9355dfd755ffd7159f97f1979351959fbbbfff77f7f7ffb3f9",
  "f191f1f3b1ffff9ff1fffffff395f3f193f1f195f5f99bf9fffffff3b7f3f5b3f1f1bff3fffffff5fff5f5",
  "9ff5ff91f1f5f1fff3bbf7f7f7f7ffffff1193ff9b9bd9f5f755ffffff11b31111931111ff17bbbbbbffff",
  "fff3b3739d9b9913bb1175df5555ff55f59f15f1f31151b35f33bb3777f777ffffff119113139117g12/77",
  "f777119f13f59517f9999bfffffff3f33715911377fd5755df57ddffdffffffff3b333ffffff33bf3777f7",
  "775fdffd55dfff77df55f5df75ffffff55df5755dff555df55ddffddg12/55dff555ff5fffffff55ff5555",
  "dff5f5df5f55ff5f77ff777fff77ffffff33b333fffffff19113ffffff319111319111319f15b99999ffff",
  "fff3b33375d55531b91175df557fff5537bf37ff9111ffffff33bb3777f7771fd3f913971133b3f3f3b333",
  "g13/19f11ffffff9ff99bfffffff3b33355f555ffffff55df5555ff559d9f9df1b11155d5ff33bb3777f7f",
  "71ff3f91f93191ff31bffd319ffffff3f93f91fd31b1f971ddfffddffffffffb33b1f93191fbb1fffdf5d7",
  "ffffd1f9f1dffb33bff931f7fff7fffffff1f93ff1fd1191f911bfff159ffffff1f91391f951d1ff51dg14",
  "/bf3b1f91193fbb3b5fdf5f7fff5d1f9f1dff911f5f913f3ffb3f7ff77f1fb3f9ffbf11ffbf11ffb999fff",
  "fff5fff551fb1111fb53f9ff999ffffffffb3331fb1113fb9115fff555fff551fbf15ffb3335fb5ff3fff3",
  "77ff7773fbff9fdfff91f9f11f59f11ffffff159ff1159f31159f159dbff9fffffff7bf3f159f1115bf115",
  "5dff5ddffdd179f17f5df55579fff37bf3g127/"]

/-- Packed bitset 2 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask2 : Nat := sunMask% [
  "g12/37f3f7g13/3f9ff17f9f733f7f7g13/bfbff55fff7dffdff5ffff7ffffff1dg16/bffbf7fff7f7df9b",
  "ffffffff3bf337f9dfdffffffff99f1fffffffddd55fbfff9ffffffffbb33fdd999g19/9ddf37ffffff5f9",
  "3ffffffff7g127/bbfbg13/bfbfbffffffffbbff77fbfbbbg24/bbfb73bffb77g10/3fbfffffffff7fbbff",
  "3bbfff77ffffdffffbffffffb7fffbg13/1ffff5fffff51fffff9fffbg11/b55ffff57fffff5g10/9dg10/",
  "5g17/bffffbffffff3ff33ff9fbdbfffffffdf91f9ffdfb55ff57b9ff9bfffffffff3fbd5f1dfffffff55f",
  "ff7g18/5ff3ff33ff37f7f7f79f9bfffffffffbfbfffbfbfffffffff9ffbf9ff9fffdffdfb9b99g13/dd9f",
  "9fddfdg14/df9f9fffffffdfddfffffbbg247/dfb7ffffffffb3ffbff9ffdg14/7f5dfb3f7fffdfddfffff",
  "fff3b7ffdff5dfffffffd7ffdffffffffdbf9fffffffdfbdffffbfbfffffffbffffbffffff33f733g14/bf",
  "ffffffff37b73g14/3b7337fb7b333bf3377g12/bff7ffffff7ff7ffbfffbf77fff73fb3fbffffffbffbfb",
  "fbfffbfffffff7g10/b3f5ffbfb9fffffffff3bff3f7b1f7f3f9f377fff7g11/7ffffff7fb1g14/7g21/dg",
  "13/7ffdd7fffffffddfdffffffff7fff755fddf57fddf55fff7ffffff5ddfd7ffffff5fddffffffff77fff",
  "7ffb3fbfffffff7f7fffffffbfffffff3fdfff7f7fffffdf7ff9bfbfffffff3b7f3f5b3f3ffbff3g14/9ff",
  "7fffffffff1fff7fff7fff7g134/bbfbg20/57ff57f59517f9999bfffffff3f33755919377fd5f55dfd7g2",
  "5/3bf3777f77g14/7fff7fdg11/7ffffd7fff7dfffd7fdffdg37/ddg10/dffffff7fff7fffff7g120/1fd3",
  "fbffffff37f3f3g44/b7b3g24/9f9f9fffffffdfd5ff3fbb37ffffff1ffbfbffffff3ff3bg15/dfff1ff39",
  "bg10/dfffffffffb3bb5f9f9bg18/7g13/93ff7g23/3ff33bfffbdbffffffffdb3f5ff77f1ff75g17/7b5f",
  "db9bfffb3b5fdfdfffffff3fff7fffffff5fdfff3ffb7ffff77fffb7fbg28/5f1ff5135fb53fffffdfffff",
  "ffffb73b5ff5f3bfbf93dfffd7ffffff3fbff7ffffffdff5ff3fff377ff777g12/7ffff7fddg10/5dffff7",
  "ffff7dff57fdg16/55dfd7ddffdf55dfffffffff7fdf5fffffff5fdfff77g130/"]

/-- Packed bitset 3 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask3 : Nat := sunMask% [
  "g12/37f3g15/bffff9ffffffff7g15/bffff55ffffdg17/5dg16/bffbfffff7ffff9bfffffffffbf33ff9d",
  "fdffffffffd9f1ffffffffdd57g14/bbbbffddddg23/77g146/bbfbg15/bfbffffffffbffffffffbg26/bb",
  "fbf7bffbg12/7g17/3fffff7g10/bffffffbffffbg18/dffffffdg22/55ffff57g17/dg40/3ff77ff9ffdb",
  "fffffffdffff9ffffb5dff7g16/bffd5f1dg37/3fff7ff7f7ffff9bfffffffffbfbfffbfbfffffffffdfff",
  "f9ffffffdg22/dd9f9fddg37/bbg250/7ffffffffb3ffbff9ffdg17/dffff7g15/bfffffff5dg20/dg20/b",
  "g12/bffffff33f73bg24/7ff77g19/7fbffb33bf77g17/7g26/bbg11/bg46/bfffffb7fffffff7g17/7g93",
  "/dffdg19/dg26/7ffb3fbfffffffff7fffffffbfffffffbg30/bffbffb3fbffbff3g17/7g21/7g165/dd7g",
  "15/bfbffffffff77ff7g32/3ff3f77f77g14/7fffffdg16/dfffffdg47/ddg27/7g123/bfbffffff3ffffb",
  "g46/bbg28/dg16/b3g10/bfbg26/dfff9ffffbg20/bbbb5f9f9bg60/bfffbbffffdbffffffffdfbfdfffff",
  "dg22/bffffbbffffbbg30/bg45/5fffffdf5ff5g20/5ff5ffffffd7g17/7g18/7ff777g12/7g18/5g10/7d",
  "ff7g19/ddffdfddffdg13/7fff7g13/77g130/"]

/-- Packed bitset 4 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask4 : Nat := sunMask% [
  "g13/3f3fffffbdg10/99ffff9dffff7f7g13/bffbffdffffffff9ffffffff5fffffdff77g15/b37fff7fff",
  "f93fffffffff3b33bf99b9ffffffff19f1ffffffffdd5d7ffff9bfffffffbfbbffdf193g13/dff57ffff37",
  "g19/7f7g124/bbfbg14/bbfbg12/bffbbbg24/bfbbbbf7ff7bfffffff7ffff7fff7g13/3fffbfffffff1ff",
  "ffbffffffb7ff3bfffbbffffffff9ffbfdffffffdffff99fbbffffffffbfbff35fff3d5ff7ffffffff5ff7",
  "7ddg40/b3f33ffbffbfffffff7ffbffbffffb7ffff7bbffbbfffffffffbbbf7f7g14/77ff77g18/33ff3ff",
  "7f7ff9f9bffffffffbbfbfffbbbbffffffffdffff9ffffffdffdfb9b99g13/bd9f9fddg10/ddffdfddffbg",
  "14/bfbbg250/7ffffffffb3ff3ffbdf9fffffffffdd7ffffddffff7ffffddfffffffffbffbfffd5dfb3ff1",
  "g11/5fffdf3g14/3ff3fffffff3ff3fbffffffb3f33bg48/3fbfb333ff77g14/bf37g18/77ff77ffb3g16/",
  "bg29/bbfffffffffbbfffffb7fffbff77g10/7fffff77g46/dg16/ddfffffffffddg17/5ffdg15/d7ffdg2",
  "6/7ffb3fbfffffffff7ffff9ffbfffffffb9dfffffbfbfdfdf7ffbbg10/bffbffb3f3fffff3fffffffdfff",
  "7ff9ff7g17/7fff7g33/5ff5fdfffff5dffd7g24/57ff5fffffff55ff77g22/7777f77g13/bfbg15/77ff7",
  "ffffffffdf7dff99b9bfffffffbfbbfffffff77ff7fffffffddffdg19/33ff3777f77fffdg10/7fffffdg1",
  "6/dfffff5fdff7ddffdg19/5fffdfffffff77fff75dfff7g23/7g19/ddfffffffff7f9fffbfffff7ddff7b",
  "d9g16/ddfff35g10/7ffff73fbg16/7fff77ffff7fff7ffffffffbffffbfffbbbg24/bff9dbg10/bbg22/5",
  "fffffbg16/b37ffffff1ffbfbffffffbff33bg12/7fdfff9ffbfb7ff7dfdfffdfffffffffbbbb3f9f9bdff",
  "f5g31/7fff7g19/bfbfbbffffdbffffffff9dbfdffdffdg19/bfbbbffdbbffffbbg12/9f9g15/bfffbffff",
  "fffffbbfbg10/7bg12/7fff7ffff9bb5ff5g17/bbb3ff1b33fffb3g10/77ffbf37g12/3fff37g36/75g10/",
  "7ddfd7ddg16/75ffd7dfffdg13/7fff77g144/"]

/-- Packed bitset 5 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask5 : Nat := sunMask% [
  "g13/3ffffffffdg11/bg12/7g19/dg23/dff77g16/37fffffffffbfffffffff3fbbbfbg11/3ffbg12/7fff",
  "fbbg15/bbbg23/7g147/bg32/bffbg26/bfffbfffff7g13/7fff7g13/3g11/bg11/b7fffbg30/bbg16/37f",
  "ffbg60/bbfbbffbffbg10/bffbg11/bbffbbg54/33ff3fffffffff9bfffffffffbfffffbbfbg20/dg23/d9",
  "fbg20/dg17/bfbbg259/bfff3fffdfdfffffffffdd7ffffddfffffffffddg16/ddffbfff3g35/3fffffffb",
  "ffffbffffffb7ff7bg54/bbff77g16/77g26/bbg16/bg29/bbg16/bg90/dg10/ddg17/dg53/bg19/bg19/d",
  "fff7fffbg17/bfbfffff3g17/7g55/dffdg77/77g128/dg16/dg16/dfffff5fdff7fdffdg37/5dfff7g43/",
  "ddg11/dg34/dffffbg36/7fff7g126/5g15/7g15/dfffdfffff7fffdfffffdg15/dfdfffff7g31/7fff7g1",
  "9/bffffbffffdfffffffffddffdffdffdg23/bffdfbfffffbg12/dfdg15/bg45/7ffff9bb5g23/bff9ffbf",
  "ffbg17/77g12/3fff37g37/dg10/7dffdffdg16/75ffdg19/7fff7g145/"]

/-- Packed bitset 6 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask6 : Nat := sunMask% [
  "g13/7f3ffffffdg10/99g10/7g15/bffbffdg23/dff77g15/b37fffffffffbfffffffffbf33ff9dfdfffff",
  "fffddf1ffffffffdd5g21/df99g23/77g147/bg32/bffbbg25/bffbbff7ff7g13/7fff7g13/bg16/bfffff",
  "fb7fffbg13/bg29/bffff37fffff7g58/bff37ffbg13/bffbfffff7g20/bg44/b3ff7fffffffffbbffffff",
  "fffbfbfffbffbffffffffdffff9ffffffdg22/bdbf9fddg16/ddg19/bbg250/7ffffffffb3ffbffbff9g10",
  "/dfffffddffff7g15/bfffffff5dfb3ffbg35/bg12/bffffffb3f73bg54/33ff77g17/7g26/b3g57/bbfff",
  "ffb7fffffff7g16/77g63/dg29/dg22/dg29/b3fbfffffffff7ffffdffbfffffffbdg10/dg18/bffbffb3f",
  "bfffff3g17/7g17/7g169/df7g15/bfbffffffff77ff7g32/3ff77g19/7fffffdg16/dfffff5g47/5dg160",
  "/bffffbg46/bbg46/77fffffffffbfbffffffbffbfbg14/dfff9ffbfbfff7g16/bbbbbf9f9bg60/bfffbbf",
  "fffdfffffffffddbfdffdffdg22/bbffdbbffffbbg30/bg45/7ffffdff5ff5g20/7ff5ff7ffff7g16/77g1",
  "6/77g37/5g10/7ddg21/75ffdfdfffdg13/7fff7g145/"]

/-- Packed bitset 7 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask7 : Nat := sunMask% [
  "g13/7f7ffffffdg10/d9g10/7g15/bffbffdffffffffdg14/dff77g16/77fffffffffbg12/3bf9dfdfffff",
  "fff9df1ffffffffddfdg20/df19bg16/77ffff77g147/bg32/bffbg26/bffbbfffff7g13/7fff7g13/bg11",
  "/7g11/b7ff3bg16/bg26/bffff37fffbg60/bbf37ffbg13/bffbfffff7g65/b3ff7fffffffffbbffffffff",
  "fbfffffbbfbffffffffdg11/dffdg20/dbf9ffdg14/dffdg19/bg260/b3ffbfffff9g10/dfffffddg20/bf",
  "fbffffddffbff9g11/dg20/3ffbfffffff3ffffbffffffb3ff7bg54/3bff77g16/77g26/bbg16/bg41/bff",
  "ffff7g18/7g70/dg49/7ffdg29/bbg11/7ffffbffbfffffffbdffffffbfbfdg18/bffbffb3fbfffff3g11/",
  "7ffdff7g266/dg10/7fffffdg16/dfffff5fdg45/5dg47/ddg11/dfffbg30/ddfff3dg15/7g19/7fff7g18",
  "/bffffbg46/bbg22/dg23/77ffffff9ffbfbffffffbffbfbg14/dfff9ffbfbfff7dg19/bf9f9bdfff5g55/",
  "bffffbg14/ddffdffdffdg22/bbffdfbfffffbg30/bg45/7fffffff5ff7g20/7ff7ff7g15/77ffff77g16/",
  "77g37/5g10/7dffdg19/75ffdg19/7fff77g144/"]

/-- Packed bitset 8 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask8 : Nat := sunMask% [
  "f88f988f0f08dd5f5ff04fffc45fccaf0f04f40f10f01f28fffffff81ff0aa6ff3cf1f90c20ff0a23g34/8",
  "1f00f89b888a9988ccddffbad98fccddccccdfccfd9fb9cfddecfffffffff988eefffeccdfdcafb99feeff",
  "eg43/a1812cfd5575ff402fd55f7d8988acfffffff30028fffffff9313fabeafac3f2b0a32b22a3322g31/",
  "890ff0f003f09f11f9fcf5f49551ffef4ffc80f9f4f40ff08001f8fffffff8f1f0af6bf2c013ff8209f0e6",
  "77g32/8833f0f012208133f8ef7666905f0fc45ecd901804f43f00801228ffffffff9988af7af2c1f29082",
  "3f00a2332g31/881f01ffffffa02108ecf44cb0600fec6d4cf13915f42ff0af3028fffffff82104b26af2e",
  "03290a26800a2323g32/a6262ffffffa0250eec644690600ff46c4e802806ffffff80603effffffff21f3f",
  "fffffc8baba826f02a2322g31/8822f2fcfef8acf10bccfc44fcf20fcfff4c8cf804fcfff89df13dffffff",
  "fcf100aef2f2ccfe908ef810aeffag31/8cf20g122/0f202f4012acc4476f041ffc64c4efaaaaef55f1b80",
  "482ffffffff8f106a2eff2c81692ffffffa23f2g31/88021ffffffff11959cd44c6ffffffc44c4c88c8ecf",
  "51f5780006ffffffff80340a262f6c412f08e88c8a2326g39/8a988f0f18dff45c9f409fcf4d5c8f2f14ff",
  "0ff08f0038ffffffff0110ff62f2cf12d08f0c10af32g32/8f0210f002f0a263facc44f492c0ffcccefc98",
  "08f4g19/911f1a262f6f03ff08f88f0a2f2g32/9982f0f98b88f889fafccccefceccffccccfff988ffc8fc",
  "9g13/99bf9faeafafc9a98fa888afabbag32/aaaafffff11ffffffdffdd59ff11fdfff5f9ff935ffff319f",
  "f13bfffffffff1f1ffffffdff3919ff911bff37g31/9ff711f57ff5ddffdfdd5755d5575fffffffd55f75f",
  "55f5dd55ffdg13/77ff7d557d5d75f55f7777g31/dd5755f09b00901108dc5f449055fffcddcc9039f4f4d",
  "f44901129g13/6f7f6df33bffffffff2332g31/989b88ff4ff4ff5ffffe4ff4f64ffff65ffef76ff6f64ff",
  "6f75g10/e4ff4f66ff6ff7ffff74ff5f67g34/e4ff4f402f884016aec44f494507fe44c6cf44c64f60f60c",
  "4f0f8fffffffc89e8bf73f3c612f8ffffffa6326g39/8200c0810cffffffd0c00fc6cc6cc0880cfc8f00g1",
  "3/88900eae6f2c0df90cf9800e2b26g31/cf8220f273228443f8cccccc915f1fc4fc4c88c88cffffff80f0",
  "28fffffff94100a272f2c05a9082f800f2736g31/ea6a22f88a8ff9898ffcfccffffffffcfccff88f9ffe8",
  "ffff898affffffff889affeeffff8ba9ffa8a8g38/8fa8fff02208f8148ff54449f400fffffffbf2affff0",
  "f428f00a8ffffffff0120af6ff2effa9cff9840ff322g38/632628f1148cc544498504fc47d4cdf9c44fc9",
  "fc8801068fffffff899e8a2f2f2e272f2ffffffafbaeg31/8c1241"]

/-- Packed bitset 9 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask9 : Nat := sunMask% [
  "f88f988f0f08dd5f5ff04fffc45f4c8f0f04f40f10f01f28fffffff81ff0a26ff3cf1f90820ff0a23g34/8",
  "1f00f89b88889988ccddff98d98fccddccccdfccfd9fb9cfddecfffffffff988eefffeccdfdc8fb99feeff",
  "eg43/810128dd5575ff402fd55f7d8988acfffffff30028fffffff9313fabeafac3f2b0a32b22a3322g31/",
  "890ff0f003f09f11f9fcf5f49151ffcf4ffc80f9f4f40ff08001f8fffffff8f1f0af63f2c013ff8209f0e6",
  "77g32/8833f0f012208133f8ef7666905f0fc45e4d901804f43f00801228ffffffff9988af72f2c1f29082",
  "3f00a2332g31/881f01ffffffa02108ecf444b0600fe46d4cb13915f42ff0af3028fffffff82100b262f2e",
  "03290a22800a2323g32/a2222ffffff80210acc644690600ff46c4e802806ffffff80203affffffff21f3f",
  "fffffc8baba822f02a2322g31/8822f2fcfaf88cf10bccf444fcf20fcfff4c8cf804fcfff89df139ffffff",
  "fcf100aef2f2ccf2908ef810aeff2g31/8cf20g122/0f202f0012acc4476f041ffc44c4efaaaaef51f1380",
  "002ffffffff8f102a26ff2c01292ffffffa23f2g31/88021ffffffff11159cd4446ffffffc44c4c8888ecf",
  "51f5380006ffffffff80340a262f2c012f08a88c8a2326g39/8a988f0f18dff4549f401fcf4d5c8f2f14ff",
  "0ff08f0038ffffffff0110ff62f2cf12908f0810af32g32/8f0210f002f0a223facc44f49040ffcccefc90",
  "08f4g19/911f1a262f2f03ff08f08f0a2f2g32/9902f0f98b88f889fafccccefceccffccccfff988ffc8f8",
  "9g13/99bf9faeafaf89a98fa888afabbag32/aaaafffff11ffffffdff5559ff11fdfff5f9ff935ffff319f",
  "f13bfffffffff1f1ffffffdff3919ff911bff33g31/9ff311f57ff5ddffdfdd5755d5575fffffffd55f75f",
  "55f55d55ffdg13/777f7d557d5d75f55f7777g31/dd5755f01300901108dc5f449051fffcddcc9039f4f45",
  "f44901129g13/677f6df33bfffffffb2332g31/989b88ff4ff4ff5ffffe4ff4f64ffff65ffef76ff6f64ff",
  "6f75g10/e4ff4f66ff6ff7ffff74ff5f67g34/e4ff4f402f084016acc44f494507fc44c6cf44c64f60f608",
  "4f0f8fffffffc89e8bf73f3c612f0ffffffa6326g39/8200c08108ffffffd0c00fc6cc6cc08804f48f00g1",
  "3/88100e2e2f2c09f90cf9800e2b22g31/cf8220f273228043f8cccccc915f1fc4fc4c88c88cffffff80f0",
  "28fffffff94100a272f2c0529082f800f2732g31/aa6222f88a8ff9898ffcfccffffffffcfccff88f9ffe8",
  "ffff898affffffff889affeeffff8ba9ffa8a8g38/8fa8fff02208f0108ff54449f400fffffffbf2affff0",
  "f028f0028ffffffff0120af6ff2cffa98ff1800ff322g38/232628f1148cc544490504fc47d4c9f1844fc9",
  "fc8801068fffffff899e8a2f2f2e232f2ffffffafbaeg31/881241"]

/-- Packed bitset 10 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask10 : Nat := sunMask% [
  "g12/dfffdfffffffdf5fcfef4fcfffefdfff5fefffffffff5fffffefffff7fffff5fffff7g35/5fdg146/d",
  "ffffcdffeg11/eg10/dffeg17/effeeg63/5ffefffffff65ffeff5dfeg19/77ffff75dfff67g34/efff6ff",
  "fffffdf7ffff7eeed4dfffd4feefdeffefffffffc45eefffffffffddffeffffef7feffdf7ff7e67feg46/7",
  "fffffefff7efffffeg10/7effffffeg10/e7fff7eeffeffefff7fffff7f6g34/e7g11/dfffffcc6fe6fdff",
  "6fcfeceffcefffffff77g28/77fd7e6feeg33/6ef6g13/effe6g17/7g23/6effff6eefff6fffff7eeffeg3",
  "2/eg133/dffdf5effffd5fff65fcffffffff75fdfc45ceg13/e7ffffeeg10/e67feg32/ed6dffffffffdfd",
  "ffffeeeeffffffd44cdeeccffeffffffdccceffffffffd5ff7e76ef6e676fedfdddg58/cdeffccffff4dde",
  "efefd6ff4fffff5dg10/ddffff6ef6fffefeff7ff7effeg34/4ef6g19/7ffffffdfffff5ff7g20/5ff7ff7",
  "ffff7fff7dfdff7g68/cceg11/eg14/ddffffffeg10/ddg40/eg161/7fffff7g17/7ff7ff77f7ff7ff7g38",
  "/57f7fffffffff5ffdf5fdfdf75ffffdddfff7fffffdfdfdf5g18/7g16/77g36/dg15/cffffecffffeffff",
  "ffeffffecfffffdg17/eg11/dg40/ecg16/eccffdcfefffccdeffdcffffeffefccfcfffffffffccdg21/ef",
  "eg47/5dffffffff6f6ffd6ffffccfffffeffdg19/eff6f7e6ffffdffddff6f7g35/6f7fffffffdf7ffffff",
  "ffd55fdfd4fececccfceffffffccffeefffffffd4fffff77f7e67ffed7fff7f6f7eg33/6ef6fffffffdg17",
  "/efceffcefdffeg18/eg10/effffffdfdg38/efedg10/5fffffcffff45g10/7fffff7ffffffcg10/45f6ff",
  "6ff6fffefeffdfffff76g51/e5fc6ff55dffcfdcfffdfeffeffeg14/cddfef7f6f6f67ef6fffffffffeeg3",
  "2/efef7"]

/-- Packed bitset 11 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask11 : Nat := sunMask% [
  "g12/dfffdfffffffff7fefff6fffffefdfff5feg15/eg11/5fffff7g35/5g169/eg13/eg17/eg67/7g10/6",
  "5fffff5g22/7fffff75ffff77g34/eg18/7fefd6dffffefffffeffefffffffc75fefffffffffdfffefffff",
  "f7ffffdf7fffe77feg57/efffffeg10/7eg22/7efffeffffff7fffff7g56/cfffffdfffffffefffeg41/df",
  "efffeg289/df7g11/7g10/77fffc57g15/e7ffffeg11/ef7g34/eg18/efeg13/efeg107/efffff6fffefef",
  "ffff4fffff7g17/eg11/7fffeg73/7g23/dfffff7fffffffffdg103/dg17/dg227/7g53/5g382/6g10/eef",
  "ffffeg22/efffffe6g11/7g58/df5fdfffffffefefefffffffcfffefffffffffdfffff7fffeg15/eg33/6g",
  "10/dg23/eeffffeg29/effffffdfdg38/eg138/5fcfff7fdfffffefffffefffffeg15/dg25/eg37/"]

/-- Packed bitset 12 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask12 : Nat := sunMask% [
  "g16/dfffffffff7fefff4fcfffefdfff5feg15/efffff7fffff5fffff7g35/5g148/dg20/eg31/effeg64/",
  "5ffefffffff65ffeff5dg21/77ffff75dffff7g46/df7ffff7eeed4dfffd4fefffeffefffffffc45feffff",
  "fffffddfffffffef7ffffdfffffef7feg46/7g10/efffffeg10/7effffffeg15/7eefffffffff7fffffff6",
  "g47/dfffffdd7ffffdff7fdffdg42/7ffd7g59/7g17/7g29/7g11/7g171/dffdf7efffff7fff77g10/77ff",
  "fc47cg15/7g16/ef7g53/eeeefffffffffefeefeffeg27/ef6ff77g66/deffcfffff5fdeefeff6ff4g17/d",
  "fffffeff6ffffffff7ff7eg67/dfffffdg23/dfffff7fffffffffdg73/ccg28/dffffffeg10/dg234/7f7g",
  "44/dff7g32/7g11/7g208/efeffdcfefffccdeffdcg48/eg47/5dg13/d6ffffccfffffeffdg22/6fff7g13",
  "/7g47/7ffffffffdfdfdfdfffdfefffeeffffffcfffefffffffffcfffff77f7ff7ffffffff7fff7eg33/7f",
  "f7fffffffdg23/cefdffeg18/eg19/dg176/e5fcfffd7dffcffcfffdffffeffeg14/cddfffff7fff77g13/",
  "eg37/"]

/-- Packed bitset 13 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask13 : Nat := sunMask% [
  "g16/dg11/efff4fdfffefdfff5feg15/eg11/5fffff7g35/5fdg152/dg14/eg13/eg85/dg17/5g29/5ffff",
  "e7g38/7fffffffdffffff7feffcdfffdcffeg13/dd5fefffffffffdfffeg13/7ff7ff7feg57/efffffeg11",
  "/eg23/eg73/dg13/dg46/7g55/effe7g17/7g23/7fffffffefff7fffff7feg172/df5fffffdg17/5fffcd5",
  "g15/efffffeeg12/7g53/efefffffffdfcfdfefcg23/dfffffefffffffffdfdg61/dfffefffffcfdfffefd",
  "7ff4fffff7g17/eg11/7ff7g74/dg23/dff7ff7ffffffff7dfdff7g68/dg29/dg17/dg281/dff7g12/dfdf",
  "dg11/dfffffffffdfdfdfdg73/dg134/efffffcfffffcdfeffdcffffeffefddg35/eg59/efffffeffffeef",
  "ffffeg22/efffffeeg11/eg39/7g20/5fffdfffcfefefeg11/efffffffffcfffff7fffefffffdffff7ffff",
  "eg33/7ff7g32/efdg21/eg19/dg41/dg21/dg53/dg59/5fd7ff5fffffffdfffdg23/dg62/7"]

/-- Packed bitset 14 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask14 : Nat := sunMask% [
  "g16/dg15/4fcfffefdfff5fefffffffffdfffffeg11/5fffff7g35/5fdg146/dffffedffeg11/eg99/dg17",
  "/5dg28/5dffff7g48/7ffff7eeedcdffffcfeg14/dc5eefffffffffddfffffffeffffffdffff7ff7feg46/",
  "7fffffeg41/7fffffeg53/7g11/dfffffddfffffdffffdffffffdfffffffff7g29/7fd7g38/7ff7g252/df",
  "fefffffdfffeg14/dfccfceg32/effeg34/7dg15/eeeefffffffefefeeeeffefffffffeeeeg15/eefeg69/",
  "ddeffdeffffddfeffefd6ffffffffdg11/ddffff6ffeffffffff7ff7g41/7g32/dg23/dff7ff7ffffffff7",
  "dffff7g69/eg12/eg15/dffffffeg10/dg230/7g11/7g38/dff7g12/dfffdg23/dfdg75/dg134/efeffdcf",
  "efffffffffdcffffeffefccfcg33/eg49/5g15/effffecfffffeg25/6f7g13/eg47/dg10/dfdfdffcfefee",
  "cdfceg10/effffffffdcfffff77f7ffffffdffff7feffeg33/7ff7g32/efdg21/eg19/dg41/dg135/5fc6f",
  "fd5dffeffffffdfeffeffeg14/cddfffff7f6fffff7g47/7"]

/-- Packed bitset 15 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask15 : Nat := sunMask% [
  "ffffffbfff1bffff5ffbg10/bfff17ffff9bf3ff3ffffffffbfff3fbfffbffff97f3fff3bg36/bff53ffff",
  "ff9fd99ffffffffbdfdffffffffddfffffffffdfddg20/ddffdffff99g49/bfb33ffdd577ffd37ffddg16/",
  "3933g20/3ffb3f3bfb3bbbfbg31/bb9ffbg15/7ffbff3ffffffffb3fffff7fffbbffbfffffffffbf7fbbff",
  "bfbf3bbfff3bbg38/bbb3fbffffff9ff3fffff7779ddf5ff5dfffbfdf57ffffff91d33fffffffffd99bbff",
  "bfbd1fb9fd7ff57bfffbg31/bbff1ffffffff7f1fffff55fb9f75ffdfdfff1ff5ff7fffbg13/9f15fbffbf",
  "ff9f3dff3fb5fbbg37/77ffffffff7f5dffdf5ffbbfffff5fdfff9bfd7ffffff91f7bg10/5f7ffffffd9bb",
  "bbffffffbbbfbg31/bbb3f7g249/9bfdff7fff9f3fff7g11/7ffdf91f9bffffffff9f59fb3ffffdbf79fff",
  "fffffbg34/bbf39ffffffff3bf7bfff7f7fffffff7fffffbg10/b3b77ffffffffbb7f3b3f7f7f7b7f3ffbf",
  "fbbbbg45/9f9f3bdff55f9fd3dfffddffbfbf17ffffffff9dbfffffffff911bfff3f3ffb3d3ffbff3bg35/",
  "bfd393g18/bbg36/99f3f7fff7f1bff3dfb9f3bbg39/7ffffffffb9fbg15/dffffdg23/9bfbfffbffffbb9",
  "bff9f9g39/bfbg16/df7g17/7fffffbg15/9g11/bfbfff9fbbg35/bffff3ffffffdfffdfddd7f7g19/7ff5",
  "ff5dg16/7fff7d5f7d7f7ff77g38/df57ffffff95d11bdfdf579ddffffdddffb7fff7f7ff579fd13g35/bg",
  "31/bfdb9bg126/b7bffbfffff7ddff7ffffffff5df77ffffffddf9fffffffffd99fbbffff3g12/bfbg45/d",
  "1919g14/7ddfff5dfdfffff9bg19/bf7f3d5ff9bfffffffbbg45/9dd3fbddffdf9bdf5ffffffffddfdffff",
  "fff9ff33ffffffff9df1fbff3f3d9ff93dbfb33g37/bfb37fffffffffddg23/dg10/dg24/dfffffdg41/dg",
  "130/37ffff777fff37fffffffffbf77fffffffbbbg15/bf3f3f3f3f3ffffffffbg36/b73"]

/-- Packed bitset 16 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask16 : Nat := sunMask% [
  "g10/dfffffdg17/d7ffffdg30/7fffff7g41/7g145/ddg17/dg112/7g29/7fffff7g55/7ffffffffddffff",
  "f5g16/d5g13/dfffffffff7ffffd7g55/7g59/7fff7g43/7fffffffff7fdfffffdfffffffff7fdfffffff7",
  "g83/7g249/dffdg12/7g11/7ffffd5fdfffffffffdfffff7g55/7fffffffff7g17/7g35/7f7f7f7f7g66/d",
  "fffdfffffdffffffff7ffffffffdg11/dffffffff7fffff7fffff7g98/ddfff7fffff7ffffdffdg43/7g27",
  "/dffffdg23/dg252/7f7fffff7g289/7fffffffff7dg13/dff7g20/ddfffffff7g61/7f5dg14/7fffffdff",
  "ffffffdg22/7fff7g61/7ffffffffdfdfdg19/dg13/dffffffff7g11/7g41/7g34/dg41/dg184/7g45/7g5",
  "2/"]

/-- Packed bitset 17 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask17 : Nat := sunMask% [
  "ffffffbfff1fffff5g17/1fffff9ff7ff7g23/b7g46/77ffffffdfdddfffffffffdfdffffffffddfffffff",
  "ffdfddg20/ddffdg55/bfbfffffddffffdffffddg16/b9g28/bbffbg73/3fffff7fffbbg16/bfffffff3bb",
  "fff3bbg50/9ff3fffff77ffdff7ff5ffffffff5fffffffd1ff7g10/9dfffffffd1fbdfd7ff5g41/7g10/5f",
  "ffff55ffdff5ffdfdfff1ff5g22/15ffffffff9f3dg46/7fffffffff7f5g15/5fffff9bfdfffffffb9ffbg",
  "19/ddg49/7g252/bfdffffffdfffff7g11/7ffdf91fdg11/59ff7ffffdfff9g46/7fffffffff3bf7bfff7f",
  "7fffffff7fffffbg25/7f3f7f7f7ffbff3ffbffbg48/dfff7fdff55g10/dg16/bdbg10/11ffffff7ffb3f7",
  "ffbff3g99/dfff7fff7f7ffffdffdg43/7ffffffffbg23/dg26/bffffffffbffbffbfdg169/dfffdfdg27/",
  "5ffddg21/ddf7d7ffff77g40/7fffffff95fffbdfffd7fdfffffdfffff7fffff7fff79fffbg199/bfbffbf",
  "ffff7ffff7g34/9fffffff7g60/d193g15/7dffff5dffffffffbg21/7ffd5ff9bg54/9fd3ffdfffdfffff5",
  "g19/9fff7g11/1ffffff7ffffb3g46/77g10/dg23/dg41/dg283/"]

/-- Packed bitset 18 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask18 : Nat := sunMask% [
  "g16/dg13/bfff1fffff9fffff7ffffffffbg14/bg47/5g146/dg115/7fffffffffbg35/bfbg45/bfffbfff",
  "fffbff3ffffffffdddf7ffdg16/dddf7fffffffffd9fffffffffbfbbfdfff7g52/1fffffdfffdfffffffdf",
  "ff9g23/df5fffffffffbfbg47/7g11/dg21/bffdfffffffdg72/bbg253/bfdffffffff7g18/dfddfdfffff",
  "ffff9g11/bffbg44/bf39g12/bg44/bg11/bffbg54/bfffbbfffddfffdfdfffddffbfbf9fffffffffdg11/",
  "91fffff7ffffbff7fffff7g39/3f3g56/ddf7fffffffbfff3dffdf7g74/dg23/9g11/bffbffdg41/bfbg18",
  "6/7g11/7g38/df77ffffffbff1fbdfffd7g12/bffff7ffffdfdfff7g70/b9bg126/bffffbfffff7dfff7ff",
  "fffffffdf77ffffffdffdg10/99fffffff7g61/bf1g21/dg31/7f7g60/bdf3fbffffffdfdf5ffffffffddf",
  "dfffffffdfff7fffffffffdffffff7f7ffffbbdffff7g39/b37fffffffffdg247/7fff77fffffffffbg30/",
  "7f7fffbf3g45/b73"]

/-- Packed bitset 19 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask19 : Nat := sunMask% [
  "ffffffbfff9bffff5ffbg10/bfff17ffff9g14/bfff3fbfffbffffb7f3fff7g37/bff73ffffffdfdddffff",
  "ffffbdfdffffffffddg42/bbg51/bffffddff7ffdffffddg46/3bff7fbbg33/bbbffbg21/bfffffffffbg3",
  "1/bfff3bbfff3bbg39/bfbfbffffff9ff3fffff77fddff7ff5ffffbfff5g22/99fbffbfff3fbbff7ff5fff",
  "ffbg31/bbff3ffffffff7fffffff55fb9ff5ffdfdfff9ff5g20/df55fbffbfffbf3fffffffffbg37/7ffff",
  "fffff7fdffffffffbbfffff7fffff9ffdg45/bfbg32/bbg253/bfdffffff9fffff7g11/7ffdg14/9ff9fb3",
  "fffffff7bffffffffbg34/bbf3bffffffffbbffbg19/bg23/bfffbbbg12/bg51/dfdfffdff55f9fdfdfffd",
  "dg29/11ffff3fbffbff3ffbff7g36/bff3f3g18/bbg37/df3f7fffff3ffffdffdf7fbg39/7g32/dg26/bff",
  "ffffffbffbff9g41/bg20/7g17/7g78/bffffbg10/dffff7g21/7ffdg20/7fff7f7fff7f7fff7g40/7ffff",
  "fff95ff9bdfffd7bffffffdffffbffff7f7ffdg73/bfffbbg126/bfbffbfffff7dfff7g34/9ffbffff3g14",
  "/bg45/d3f3g15/7fffffdffdg26/bf7f3f7g11/bg46/9fd3ffffffff9fff5fffffffffdfdg23/1fbffbfbf",
  "fffb3g46/77g360/"]

/-- Packed bitset 20 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask20 : Nat := sunMask% [
  "g14/7f5fff6fffefffffff0f0fff4fdfff5f6fffffffff9fffbfefffffffbfff5fffbf3g35/5f5g22/bbff",
  "ffdddffdfffffffffdfdg84/7fdffff75g10/7deffeecg10/6g16/efeg11/7fffeeg45/dffffffffefff5f",
  "ffffffdfffdf4ffffffff5g20/bfff7ffff5dffff7g38/1ffffffbff3fdff7eeeffdfafeffefdg10/e4df5",
  "f6fffffffff99ffbffbfafffab6ffff75bf7f2g33/1f31ffffffbff5fffffcfeffffffeffdfeff3df7ff2f",
  "feg14/e5ffbf7ef2fffefafffdffbf36g34/77g11/dg10/7d7ffffdffbff99fffffffff7g29/7f7fbfbb3g",
  "48/bffff54g10/dcffff15g10/7g18/3fffff6fffff5ffffbg35/1g132/bdffef6fff9fffffc5eg10/dfef",
  "ff6g13/bffff2eff6f3g10/6g34/35fffffffffd9fdffeeefffffffeffcddefccedffffffdfcfeffffffff",
  "f9fffffeafffffefbdfddfdg50/dffdfffc5effdcffeffd5cffef54ff4fffffdg12/dffff6ffeeffff6ff7",
  "f77fffeg37/5g12/df5dfffffdg10/ddg22/d5ffbf77fffffff3dfddf5g38/d7g22/efeffffeffffdbffff",
  "ffedg14/9bfffffefffffbbbffdfffffbbg34/bfbg138/7fff7g19/dg23/7ffffffdfdff5g38/dff5fffff",
  "fbff1f9dfff5ffff7ffffffdfbffdffffffdfdfff7g34/33g34/b99g129/5fffffefffff47ffffdfffffc6",
  "fffffefcg14/dfffff7fffff7g11/eeg46/1fdfffffffff22fefff7feffe6fffffa7g21/6f3efffffdffd5",
  "ffff26g34/333ffffffbfdbf9ffffffff5ffffffcdcefccccg10/6fffffffffcfffbf73f7effbbadffdf5f",
  "fffeg33/7b33fffffffffdfffffddg10/effffefdg21/edg18/dg41/dfffffffffd5fdffffffff40ffffff",
  "ffbf2affff2ff6dfcg17/6ff6fffffeffdffdg56/5fd4ff547feffddfff9cfdffffdg15/99ffbffafaeffa",
  "faffffffbfbag35/351"]

/-- Packed bitset 21 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask21 : Nat := sunMask% [
  "g16/dg15/4fcfffefdfff5fefffffffffdfffffeg11/5fffff7g35/5fdg151/efffeg11/eg34/eeg45/dg2",
  "0/dg14/5g24/7ffff5fffff7g38/5fffffffff7fdff7eefffdffffffefdg12/df5fefffffffffdg12/ef7f",
  "ffff5ff7feg52/eg22/eg24/efffffeg11/6g35/7g22/7g13/dfffffffff7g29/7g62/7g17/7g35/7fffff",
  "7g174/dffeg11/edg11/dfefffeg19/eg15/eg35/dfffffffffdffffffeeg10/edfefdfffffffffdfffeff",
  "fffffffdg12/effdfdg53/dffdffffdg11/ddffefd5ff4fffffdg17/6g11/7ff7g54/dg19/dg29/77fffff",
  "fffdfdff5g39/7g29/eg12/eg15/dffffffeg10/dg182/7g98/dff5g11/ddfffdg11/dg11/dfdg75/ddg13",
  "5/efffffeg12/efffffefcg38/eg47/7g11/6ffffffffeg32/6ffeg14/7g35/7f7g11/dffffffff5ffffff",
  "eddefcfcdg10/efffffffffcfffff77ffefffffdffff5ffffeg33/7ff7g27/effffefdg21/eg19/dg41/df",
  "ffffffffdg11/cg23/cg17/eg11/dg59/5fd5ff57g10/dffdffffdg15/dffffffefffffeg11/eg37/5"]

/-- Packed bitset 22 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask22 : Nat := sunMask% [
  "g14/7fdg15/5fdfffffdfff5g11/dg17/5fffff7g35/5fdg249/dg12/5fffffffdfffff7ffffffff5g24/7",
  "ffff5dffff7g38/5fffffffff7ffff7fffffdg21/df5g11/ddg19/7ff7g48/7g47/7g23/7g35/7g11/dg17",
  "/dffffffdfffffffff7g336/dg18/dg76/7dfffffffffddfdg15/dddffdffdffffffdg29/dfddfdg50/dff",
  "dfffddfffdffffffdddffffd5ffffffffdg12/dffff7g11/7ff7g41/5g14/7g17/dg23/dfffff77fffffff",
  "7dffff5g39/7g58/dg17/dg182/7g47/7g11/7g41/5fffffffffdffffffdg11/dg11/dfdg75/dg163/dg14",
  "/dg71/7g53/7f7g15/7g35/7f7ffffffffdffdffffffffdfffffffddffdfddg20/dfffff77f7ffffffdfff",
  "f5g38/7ff7fffffffffdg24/dg41/dg41/dg21/ddg19/7dg19/7ff7ffffffffdg61/ddffd5g10/dffdg20/",
  "dg61/d5"]

/-- Packed bitset 23 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask23 : Nat := sunMask% [
  "g16/dfff6g11/4fcfffffdfff5fefffffffffdfffffeg11/5fffff7g35/5fdg154/eeg11/eg16/eg64/dg2",
  "0/dg14/5g24/7ffff5fffff7g38/5g15/eefffdfffeffeg12/efdfdfefffffffffdg12/eg12/eg72/7g104",
  "/7g23/7g330/eg11/edg11/dfefffeg19/eff6g12/eg35/dg16/eeg11/dfffdfffffffffdfffefffffffff",
  "dg12/effdfdg53/dffdffffdg11/ddffeff7ffffffffdg17/6fffefffffff7ff7g41/5g32/dg29/77fffff",
  "fffdffff5g38/d7g22/eg19/edg14/dg200/7g54/dffff5g41/5g42/dg212/efffffeg11/eefffffefcg26",
  "/7g11/eg59/effefffffeffeeg28/6ffeg14/7eg34/7f7g20/7ffffffeffeffeeg11/efffffffffefffff7",
  "7ffeg10/7ffffeg33/7ff7g16/dg59/dg41/dfffffffffdffdffffffffcg23/cg17/eg11/dffdg58/ddff5",
  "g11/dffdffffdg15/dg60/7d7"]

/-- Packed bitset 24 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask24 : Nat := sunMask% [
  "g147/dddffdg98/dffff75g10/7dfffffdg92/dg12/dfffffffdfffdf5g33/7g10/7g38/5g155/7g104/7f",
  "fffffdfffffdg347/dfffffdg12/dg24/7fff7f7g10/7g35/dg28/ddffffdg38/dffdg52/dffdfffd5fffd",
  "ffffffdddg32/7ffffffff7ffff77g41/5g14/7dg16/ddg23/7ffff77ffffffffdffdf5g38/d7g34/dg23/",
  "dg17/dg182/7g23/dg35/5g41/5g33/dg227/d7g10/dg23/dg125/7f7g15/7g37/7ffffffffdffdfffffff",
  "f5ffffffdddffddddg20/dfffff77f7ffffffdffdf5g38/7f77g15/ddg40/dg18/dg41/dg75/dffdg58/dd",
  "ff5d7fffffffffddfdffffdg15/dg61/57"]

/-- Packed bitset 25 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask25 : Nat := sunMask% [
  "g16/5g11/dfbfff1fffff9g19/bfffffffffbfffffffbg39/5fffffffbf9ffdffffffbfd9dfffddddffdff",
  "fffffbdg33/bbg52/7fdffff75ffff7fffff7dg46/77g41/5ffbffbfffffffff7f7bff3ffffffffbffff7g",
  "27/bf3ffb3fffffbf7fff7g35/3f3fffbbfbff3fffff77g40/bbfbffbfffffbbfffff7fbff33g31/bfff3g",
  "10/1fffff55dbfff5ffffdddffff7dfffffdg15/55fbffbfffffbfbfffbdfbff3g35/77fffffffbfbdffff",
  "ffffbffb7g11/dg43/bfbf3g34/bg246/3ffffffbfff5fffff1g12/bfffff9g17/1fbffff3fff7b3g10/7g",
  "31/9ff31fffffffff99f9g15/dddffdffdffffdg15/bbg14/df99fdg44/bbbbbf9ff9fff55fbfdbdfffdd5",
  "dg26/911ffff3fbffbff3ff9d55bfb3g32/bff3f1fff7fbfffffffffdffbff7g34/d5ffbff7fffffff3dff",
  "df5bff7g32/dff7ffffffbbg26/dfbg21/9g11/bffbff9fbg39/bg20/d9g11/bg10/dg29/bdffffdg41/dg",
  "15/777dff75fffffffffdffdffffddg35/7g36/dfff55fffb3b9ff1fbffff57bff7ffffffdfbffff7ffffd",
  "g40/bg32/9ffb9bg126/dfdffffffff7dfdf7fffffffffdf77g20/ddfffffff7g57/7ffdff1fdg15/dffff",
  "ffddfffffdg16/dffff7f3g15/3g32/dfffb1fff33b9fd3fdffffff9fdffffffd5dffdfddg20/df1fbffbf",
  "bffffb3dff9f5fff77g35/77fffffffffdfffffdg41/dg65/33g10/577bff37fffffffbg34/7ffffbfffdf",
  "75fff33g40/37bfff9fdfffddfffd15fffff7fff9f75fffffdg14/9ffffffbfbfff3f3g45/b53"]

/-- Packed bitset 26 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask26 : Nat := sunMask% [
  "g16/5g11/dfbfff1fffffdg19/bfffffffffbfffffffbg39/5fffffffffdffdg20/dg96/7ffffff75g10/7",
  "dg47/7g59/7fff3g13/7g27/bf3fff3g49/3ffffffbff3ffffff7g40/bbfbffbfffffbbfffff7fbfffbg35",
  "/3g19/bg41/bg17/bg50/dg24/dg43/bfbfbg34/bg263/1g18/dg17/dfbffffffff7g47/3dg10/bfbg44/b",
  "bg68/bfdff9fffd5fbfdbdfffdd5dg26/b1fffff3fbfffff3fffff7bfbbg35/3f1g18/bg37/d5ffbff7fff",
  "ffff3dffdf5bg38/7g34/dg23/9g14/bffdg41/bg140/7g23/dg35/7g41/5ffffffbff1fbffff57bff7fff",
  "fffdfbffff7ffffdg40/bg35/b9bg137/7dfff7g11/7g21/ddfffffff7g63/1fdg22/ddfffffdg21/7f3g1",
  "5/3g44/bfdbfdffffff9fdfffffffddffdfddg20/df1fbffbffffffb3dffff5fff7g36/77fffffffffdg12",
  "7/7bg11/bg34/7ffffffffdg66/77fffffffffbg30/bfbfffbfbg45/b73"]

/-- Packed bitset 27 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask27 : Nat := sunMask% [
  "g30/bfffbg25/bfffffffffbg57/dfffffffffbfdddfffddffffdg42/bbg59/77ffff7g53/7g42/7g15/7f",
  "7fffbg13/7g27/bf7ffb3fffffbf7fff7g35/3f3fffbbfbffffffff77g40/bbfbffbfffffbbfffff7ffff3",
  "bg31/bfff3g16/55fbfff5ffffdffffff7g22/55fbffbfffffbg11/3g35/77g19/bffbg12/dg45/bg36/bg",
  "257/5fffff1g18/dg17/9fbffffffff7bg43/9ff39fffffffffbffbg44/bg17/bg51/bfdffffff55fbfdfd",
  "fffddg28/b11ffff3fffffff7ff9df7ffb3g32/bff3f7fff7fbg15/7g35/5fffff7fffffff3fffdf7fff7g",
  "35/7fffffffbg26/dg23/bg11/bffbff9g41/bg21/dg11/bg40/bdg62/77ffff7g18/dg36/7g36/dfff5ff",
  "ffffb9ffffbffffd7bg11/bffff7ffffdg73/9fffdbg243/7ffdg20/dffffffdg28/7f3g15/3g32/dfffb3",
  "fff37f9fdfffffffff9g13/dfdg23/1fbffbfbffffb3fffffffff7g36/77g123/77g11/77fff77g42/7g15",
  "/7g158/"]

/-- Packed bitset 28 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask28 : Nat := sunMask% [
  "g34/bg25/bfffffffffbfffffffbg49/dffdfffffffffbfffffdddg106/75g10/7dg47/7g59/7fffbg13/7",
  "g27/bf7fff7fffffff7fff7g37/3ffffbfbg50/bbfbffbfffffbbfffff7fbfff3g35/3g18/dg23/dg18/bg",
  "10/bffffffbg75/dg45/bg290/bfffdfffff9g36/5fbffff3fff7f3g10/7g34/35g28/ddg43/dffdg46/bf",
  "bfbfffffffff7g39/b3fffff3fffffff7ffff77bfbbg35/7f7g15/dg41/7fffff7fffffff7fffdf5g39/7f",
  "ffffffbg26/dg23/bg14/bffdg41/bg140/7g23/dg35/7g41/5ffff7bbffffbffff57g12/bffff7ffffdg2",
  "07/dffffffff7ffff7g33/ddg73/dg22/ddfffffdg16/dffffffbg52/bbffff7bffdffdffffffffdffffff",
  "dddffdfddg20/df1fbffbfbffffb3g46/77g15/dg41/dg83/bffffffffbg34/7ffffffffdffdg46/7bg10/",
  "dfffdf7fffff7fff9ffdg20/9ffffffffbfffffbg46/53"]

/-- Packed bitset 29 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask29 : Nat := sunMask% [
  "g30/bfffbg25/bfffffffffbg57/9fffffffffbfdffffffddg119/7g47/7g106/bffffb3g11/7g35/3fbff",
  "fbbfbg50/bbfbffbfffffbbfffff7ffff33g31/bfff3g19/bfffffffffdfffff7g23/dfbg10/bg46/7ffff",
  "fffbg27/dg45/bg294/5g42/dfbffffffff7g44/bff3dg127/bffffffff7g40/b3fffff3g16/b3g35/3fff",
  "ff7fbg51/5fffff7fffffffbfffdfffff7g35/7fffffffbg26/dg23/bg11/bffbffdg41/bg138/7g98/dg1",
  "0/bbffffbffffffbfffffffffdfbfffffffffdg325/dg27/dg30/bg52/bbffff7bdfdfffffffff9fdfffff",
  "fddfffdfdg23/1fbffbfbffffbbfffffffff77g35/7g124/33g13/bg11/bg39/bg169/"]

/-- Packed bitset 30 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask30 : Nat := sunMask% [
  "f3f11f11f11715f11f1ff91f39ff1731f1179df99ffbf13711ff1711f11719ff1731f1371ff1175df117f3",
  "ffff75ff57g12/bff33711f1d7fb911f999117bbf337b9955fb99117bd9517ffffff99913f9ff117g12/b9",
  "9117fbb337d9911ff99f17dddf57g18/d9d117f39f7b119f7311df7b199f73f9df7b39ff7f9dfffb1b9f77",
  "119ff311bf7333ff73319f73139f737bbf77f19f73f5dff7g12/33bf77319f73f3b3bbffffff33f3b3bbbb",
  "fb3bb33333b337b7fb333bf33377f77733f33333b337b3b33373bf33fbb337f3ff3377ff77g12/33b37333",
  "b333f3f13b1ff13311f13319f1337dff7f3ff137d5fd7719f13351f53311f13311f33331f17313f137f9f1",
  "37ffffff55fff7g18/11f13fffffff51915b13d15f19955bb999db31915f95fd5b5ddf7f11915b19b15f1f",
  "b3fbb1915b1391df59915ff1bf5b55df5g13/33b77bf1935bf3911f91f11fb3f3ff99913ff99f1ff19f1f9",
  "5f91fdddf7fb9d99f99b71fffb3fffdd55f93f15fff919ff19f1fd5df5g13/bfb33fd5d55g122/b9d9ffff",
  "fff99f99b9d999bb9999fb9d99fddf99bb999bb99999b99b99bbbbfbbffffffbbbbbbd9f99ffbbfbbdddfd",
  "g19/9999dbf3f39f11f1bf1ff19f19f19fbbf19f75f5ffd5fddf1bf1bf19f1ff11f99f11f39f33f19ff3ff",
  "9f59ff9fffff9f55ffdg13/33f3bf11f19ff3951b1195f311d5331f951f3995f3ffffff9ffd5319953b11b",
  "51733b733ffffff3f9593139d1359d51ff19f13g19/bffbbg12/91911791d117999117b991f7ffffff9ff9",
  "1f99913f939f1f91b11793b317f191f79b91f7d991fff59f57f7ff77g14/b737f1d117f3f11b33bf3399df",
  "9b199113g15/993ffffff1191131fb11311b313339f13139113599317fd9f1355df5g13/33b37b55f757fb",
  "bffb19bf135dff57399f1339ff1339dff7fdff1f19bf333fbf3319bff3ffbf13399f131b9f13599f17f99f",
  "135ddf5g13/3fbf33199f53ff9f9f119f1315df13199f17ffffff339f1795ff33ffffff33bf33f1ff1311b",
  "f1333ff339b9f9b599f17f5df7755df57g18/119f13ffffff51935373f37b7f93ff7fff53719357d5ff5ff",
  "99bfb53935373b37371b35371935373bb77599357f99fdg19/73b77351bf5bffdfdf55dfd757dfd7dddfff",
  "7dffd775ffd7d5ffd75fdff77ffff755fff7f5ffff75dfdf57dfd75ddff7f5dfd755ffd7g13/7fff7d5dfd",
  "7g12/13f5f35b95f3bbb5f33395f79ffdf31fd5f39b9dfb13bff357f7f77b95f31395f35b9ff7fb9ff377f",
  "ff7g12/33b7f357d5f7ffd91b3fff333fd1135fd757ffffff3fd117ffffff5fd5771fd13b9ffd9f1ff3133",
  "fdf131ff11f5fd117ffdfdb5fdf5g13/bff333ffffffff999b1191f311d193ffffff39919377d5d79df9f3",
  "f9f3b3f1919b1fb19f11b3b375dfd713f19359b197f1ff9355dg21/119f93f3f11b11d11311f11319d1137",
  "bd113bdd99fd5fd5719d53311df1393f11311f35331d133fffffffdd557f1ff5377ff77g12/3fff3311f11",
  "3f7f7ff55f5575dfd77g12/75ff57fdfddf5df577f5f55755fd57fdffdf75f57757ff575ff557f7fff755f",
  "f57g12/77ff7775f557fbd11bffffff11d3533bf3333bf33333f33795f9ff19d13311d1f311f13315f3133",
  "1d1179bdbdb59d11ff1df1f55df57g12/33ff33f1d113g120/"]

/-- Packed bitset 31 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask31 : Nat := sunMask% [
  "f3f11f11f11711f11f1ff11739ff1731f1179df99ffbf13711ff1711f11711ff1731f1371ff1175df117f3",
  "fff775ff57g12/3ff33711f157fb911f999117bbf337b99557b99117b99517ffffff99913f9ff117g12/b9",
  "9117bbb337d99117f99f17dddf57g18/99d117f39f7b119f7311df73199f73f9df7331ff7f9dfffb1b9f77",
  "119f7311bf7333ff73319f73139f737bbf77f19f73f5dff7g12/33bf77319f73f3b33bffffff33f333bbbb",
  "fb3bb33333b337b7fb333bf33377f77733f33333b33733b33333bf33fbb337f3ff3377ff77g12/33b37333",
  "b333f3f13b1ff13311f13319f1337dff7f3ff137d5fd7719f13311f53311f13311f33331f17313f137f9f1",
  "37ffffff55fff7g18/11f13fffffff11915b13d15f19955bb999db31915f95fd5b5ddf7f11915b11b15f1f",
  "b3fb31915b13915f59915ff1bf5b55df5g13/33b77bf1935bf3911f91f11fb3f3ff99913fb99f1fb19f1f9",
  "5f91fdddf7fb1d11f91b71fffb3fff5d55f93f15fff911ff19f1fd5df5g13/bfb33fd5d55g122/b9d9ffff",
  "fff99f99b99999bb9999fb9d99f9df99bb999bb99999b99b99bbbbfbbffffffbbbbbbd9f99ffbbfbbdddfd",
  "g19/9999dbf3f39f11f1bf1ff19f19f19f3bf19f75f5ffd5fddf1bf1bf11f1ff11f19f11f39f33f19ff3ff",
  "9f59ff9fffff9f55ffdg13/33f3bf11f19ff3951b1195f311d5331f951f3995f3ffffff9ffd5319953311b",
  "51733b733ffffff3f951313951359d517f19f13g18/bbffbbg12/91911791d117999117b991f7ffffff9ff",
  "917999137939f1f91b11793b317b191f79391f7d991fff59f57f7ff77g12/bfb737f1d117f3f11b33bf339",
  "9df9b199113g15/913ffffff1191131fb11311b313339f13139113599317f59f1355df57g12/33b37355f7",
  "57fbbffb19bf135dff57399f1339ff1339dff7fdff1f19bf333fbf3319bff3ffbf13399f131b9f13599f17",
  "f99f135ddf5g13/3fbf33199f53ff9f9f119f1311df13199f17ffffff339f1795ff33ffffff33bf33f1ff1",
  "311bf1333ff339b9f9b599f17f5df7755df57g18/119f13ffffff51935373f3737f93ff7fff53719357d5f",
  "f57f99bfb53935373b37371b35371935373b377599357f99fdg19/73b77351bf53ffdfdf55dfd757dfd7dd",
  "dfff7dffd775ffd7d5ffd75fdff777fff755fff7f5ffff75dfdf57dfd75ddff7f5dfd755ffd7g13/7fff75",
  "5dfd7g12/13f5f31b95f33bb5f33395f797fdf31bd5f39b9dfb13bff357f7f73395f31395f35b9ff7f39ff",
  "377fff7g12/33b7f357d5f7ffd11b3fff333fd1135fd757ffffff3fd117ffffff5fd5771fd1339ffd9f1ff",
  "3133fdf131ff11f5fd117ffdfdb5fdf57g12/3ff333ffffffff919b1191f311d193ffffff39919377d5d79",
  "5f9f3f9f3b3f191931fb19f11b3b375dfd713f19359b197f1ff9355dg21/119f93f3f11b11d11311f11319",
  "d1133bd113b9d99fd5fd5719d53311df1313f11311f35331d133fffffffdd557f1ff5377ff77g12/3fff33",
  "11f113f7f7ff55f55755f577g12/75ff57fdfddf5df577f5f55755f557fdffdf75f57757ff575ff557f7ff",
  "f755ff57g12/77f77775f557f3d11bffffff11d3533bf3333bf33333f33795f9ff19d13311d1f311f13315",
  "f31331d1179bdbdb59d117f1df1f55df57g12/33ff33f1d113g120/"]

/-- Packed bitset 32 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask32 : Nat := sunMask% [
  "ffffff1ff11715f31ffffb5ffffff771ff1f9ff99ffbf33fffffff5ff157bbffff75f3bf5ff9f7dfff9fff",
  "fffffdff57g12/bffb3fb3f3f7fb93ffdfd557bbf337f9d7dffdd5f7fd9f1fffffffddd57g20/ddddffffb",
  "37db9f9fffffffdddf77g19/bfff7ffffff1f9ff711dffb39dff3fddg15/1b9g22/5fffb13bffb7bbff7ff",
  "fffffddff7g12/bfbfff33bff3f3bbfbfffffff7fffffffbfbfffffff7bf3ff7fbbb7bfb3fffffff7ffb3b",
  "77bbfff7bbbb73bffbfbbfbfffffff7fff7g13/7bbb7f73bb3bfbfbfb9ff3f31fff331df37ffdffff7fff3",
  "fdffd77fbfb3fffffffdff9bb3ff3f375f9ff13f977fbg11/dg22/33ff3ffffffff1f5fb13f55f19f75ffd",
  "ffff71ff5fdffdfb5dff7fffffff5ff15f3ff3fff5f1dbffffff5bg10/5dff5g13/3fff7ff7f7ffffffff9",
  "1ffbfb3f3ffbbfbfffddffff19fdf97fbfffddfffffffffdff7fffffffffdd7dg39/bbbff7f7g243/3f3ff",
  "9df9bf1ffffff9ffdg14/7fddf1bf9bfffffff5ffd9f33f7ff7ff19ffbffbf5bffdfffffff5dg17/3fbbf3",
  "3f7bfffbffb33b7f333f733fff7fffff7ffffffffbfff733bb73fffffff7ff7b3ffffff7fbffb33bf337bf",
  "fbg29/bg17/579ff11f9fff57fff5f7g12/9ffdbfffffffdff157ffb3f7ffb1ffffb9f7dg15/77g14/bf3f",
  "fff3b7f7ffff77ff77dddfdf7fff77g15/dd7g12/5ffdf7f7fff7f7ffff57fd5f5fffd7ffffff5ddf5g13/",
  "77ff7f77ff77fbbffbf9bffbfdffdff9ffdbfdfffffbdg26/bffbffbfd9ffbffbfdfffdfdg32/bbg15/dff",
  "fdf5dffd7ffffff73ff9f97ffbbg19/3g10/9bff9b7bff97ffffff5dffdg19/33ffb3ffffff71f35f7bf3f",
  "bg11/7ffffffd7ff5ff99bffffffff7ff373f3f3f37593db73bb775b9fd7g24/73bf7f73bf7bffdfff55df",
  "d757dfd7dddffffdfff777ffffd7fff75fdg45/5dffdg20/7fff7g122/dbfb3fff333ffb335fdf57g30/df",
  "fd9f3ffff37fffdf3ffbbf5fffb7ffffff5fdf7g13/bffb3fffffffff9bfb1193f3g13/dd7f777dfdf9ffb",
  "fbg18/33b3f375dfdfffffff5bbff7ffffff5ddg30/3fb1fdfff9ff3331fff53fff5f7ffdf9fdffd571ff5",
  "7fffffffdfff1fbffffb7fdfbbffffffffdfd7ffffff7fff7g13/3ffffffffb33fff7ff5ff557dffdg14/7",
  "fff5ffffddf5ff57fffffff7fff7fffffff7ff5ffffffd7ffffdfffffff5fff57g12/7fff7f7ff777g12/5",
  "fdf577fff77fffff77fffffdfffff5fff7fffffff5fff777ffff7ffdfdfdfffdf5fdfdfffffff7fdf57g12",
  "/7fffffffff77g120/"]

/-- Packed bitset 33 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask33 : Nat := sunMask% [
  "g12/57f7fffffbdffffffff3ff1fffff9ffbf77g10/1f7fbffff7fffbfdff9ffdg40/7g15/777fbdfdffff",
  "ffffd9f1fffffffddddg21/ddfdg61/57dfffffdffbg18/3b9g22/7fffb33bffb7ffff7g24/bfffff77fff",
  "7g21/bfbffffffffbffff7fffb7bg13/bfbffffffffbbff73bffbg30/7bbfff77g20/7g17/7ffffffffbff",
  "7g19/75ffff57ff7g55/5ff55ff9ffdffffffff1ff5ffffffbg15/15ffff3fffdf3dfffffff5g29/3fffff",
  "f7f7g15/7f7fffbg11/9bfdff7fffffdg13/7fffffffffdf7dg39/bbfff7g256/dffffff9g17/7ffdf9bfd",
  "bg10/d9ff3fffffff79fffffffdfffdg26/3fffff7f7g14/77f7f7g24/3fb73g10/7b7ffffff7fbffbbbbf",
  "bbg54/dff55fffffdg19/9ffdbg10/157fffff7ffffffffb9f7dg38/7g59/dfff7fff7f7ffff57fddf5fff",
  "d7g24/77ffff77fff7g32/dg26/bfffffbff9ffbffbg202/7ff5ffd9g16/3fbf3ffffff77ff775fdfd7g25",
  "/3bfff77ff7g13/77ffd7fdg11/7fffff7fff75g76/7g132/7fff77ffdg44/3g85/7dffffffffbg19/bf3f",
  "b75dfdfffffff7g53/dfffffffffdbffffffffdfbfffffff1ff77g11/1ffffffbffdfbbffffffffdfdg35/",
  "7g35/dfffffffdffdg30/dfffffdg277/"]

/-- Packed bitset 34 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask34 : Nat := sunMask% [
  "g12/17f3fffffbdffffffffbff9g10/73g12/7fbffff75ffffdffdg46/bbfffffffffbf337f9dfdfffffff",
  "fd9f1ffffffffdd57g20/dfddg61/dg29/5g24/5g54/bbfbg15/bfbffffffffbffffffffbfbg24/bbfb73b",
  "ffbg31/bg22/bfff7g26/bff7g19/77ffff77ff7g55/1ff55ff9ffdffffffffdffffdffffb5dff7g10/55f",
  "fff3fff5f1dg37/bfff7g19/bbfbfffbfbfffffffffdffdf9ffffffdg23/dffdg40/bbg250/7ffffffff9f",
  "ffffffffdg17/dfbbffbg10/d9ff3f7fffff5dg38/3ffbg142/11fffffdg22/dbg10/557ffbffffff1ffff",
  "f9f7g99/dfffffff7fffffffffdg46/bffbg17/bffffffffdg26/bffbffbffbffbffbg61/dg14/3ff9ffff",
  "fbg20/7g11/bff9g60/bg18/dfffdffdbg14/3fbf3f3ffffff77ff7g32/3g23/7ffd7fdg16/dfffff5g209",
  "/3fff73ffffdg35/9ffffff3g46/3g10/bfbg26/dfff9ffffbg20/b3f37fdfdg65/bbffffdbffffffffdfb",
  "fdfffdfdffdg12/9ffffffbffffbbg36/bg45/7fffffff5ff5g20/7ff5fffffff7g34/7g19/5fdf57g18/d",
  "fffff5fff7g11/77ffffffffdfdg169/"]

/-- Packed bitset 35 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask35 : Nat := sunMask% [
  "ffffff3fff3ffff7g15/bff3g25/bbffff7ff7bf7ffff7g37/3fff7fbbbffdfdddffffffffbdfdffffffff",
  "ddfdg43/dg36/bg10/1f9ffffddfffffdffffddg40/7fffbf3bffffbg30/bfff33bff3f3bbfbg15/bg10/b",
  "g27/7ffbfff7bbff73bg34/bbbff73fbfbfbfffffff3ffffff7f7fff7g34/bbf3ffbff77fbff77ff7g37/3",
  "3ff3ffffffff1fffffff55f39f75ffdfffff9ff5g22/15f3ff3fff7f3ffffffff7bg35/7f7ffffffffb9ff",
  "bfffffffbbfbfffffffffdffdg75/bbg249/3f3ffbdf9bfdffffff9g20/dg16/d9f33ffff7ff7bfffffff5",
  "bffdg26/3fbff33f7bg131/5ffff55f9fff5ffffdg29/15ffff3g10/bdf7dg38/3b7g57/df7f7fffff7fff",
  "ffffddfffffdg32/7fff7fbbffbf9bffbfdffdffffffffdffffffdg26/bfffffbffbffbffbfffffffdg32/",
  "bbg117/bffffbfffffff9fbdffff7g24/dg20/3f3ff77bbfb73bf77g31/bbfff77bf7bffffff55ffdfdfff",
  "d7ddfffffdg219/b3ffffbffff775fdf7g37/bffff3g12/dg43/dfff5393g15/ddfffffdfdg25/7bf7f377",
  "g10/5bg43/7ffffdfffffffff1fff5fffffffffdfdg23/1fbffffb7fffbbg10/dg35/33g132/dfdf577fff",
  "7g35/77g22/dg36/7g120/"]

/-- Packed bitset 36 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask36 : Nat := sunMask% [
  "ffffffbfff3fb7f3fffffbffffffff7fff3g22/bfffbffff77f3bf7ffff7g44/bffffff7fffff73ffbdfff",
  "fdddffffff5g47/dg50/dffffffdffffddg40/7ffffd7g48/bbfbg15/bfbg10/3g26/7fbffffbbbb73bg34",
  "/bbg18/3ffbfff3g17/bg22/bfffffbff77fbff73fb7g50/3ffffbbf55ff9fffffdg10/dffdg14/7ff15ff",
  "ff3fff7f3fbg54/bbffbffbfbfffbfbg12/dg19/dg55/bbg254/bfffbfbg26/ddg16/d9ff3g11/bffbffff",
  "fdg26/3g140/7ffff11g10/dg26/dff157fff3g10/b9f7g32/bg22/dg43/df7f7fffff7fffff7fd7g32/7g",
  "12/bffbfbfffbfdfffff9fffbfdffffffdg26/bfffffbffbffbffbg81/9g90/3f3fffffffbg18/dfffdg16",
  "/3f3fbf3ffffffff73bf77ffffd7g25/3bg22/7ffd7fdfffffdfff7ffffffdg208/bbfff3bbfff73g36/df",
  "ff9ffffff37fffff7fffbffffff7g38/9ffbffb3fbg14/dfffffdfdfdffbg23/7f3g59/bg10/bbfffffbff",
  "fdffffdf9fdffddg13/dfff9ffffffbffffbbg10/dg173/57g11/77fffffdg17/5fff77g22/dg157/"]

/-- Packed bitset 37 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask37 : Nat := sunMask% [
  "f7ffffbbf337b7f3fffffbfffffffffbfbbffffffffbf33fffffffbfffbffbffbf77ffff7fff77fffffffb",
  "ffff7fff77g15/777fffffffff3fffff7f7ffff37f9dfdffdf5fffddf1ffffffff9d13g20/df19g14/9ff1",
  "7fddf77g145/7fbg15/bfbg17/bfffbfbbfffffff7fff3ff7fb3ffffbbff3ff7ffffffff3ffff7fff7g14/",
  "bff7ffffffff7fffffff777b7ff37fbfbbg10/bbffffffffbfb3fffffff3ff7fff3f33737fbffb3fb7g13/",
  "7ffff7g31/3ff7bb3f37ffbfffbfffffffffbffbffffb7fff7fffffff3ff77ffff3fff7f3fbg13/3ff7bg1",
  "8/b3ff7fffffffffbbfffbffbffbfbfffbbbbffdfffffdffdffff9fffdg14/dfffbbfffdffdffffddfffff",
  "fffdffdg22/bbg248/7fbffb7ffbf9fff9fffff9ffffffff5fdffdffddfbbffbg10/d9ff1fb9ff7fddff3f",
  "f9g11/9g20/3fbbg136/777fff11fffbf9ffff5g17/dbg10/557ffb31ffff1ffffb9f7g17/7g15/7f7g20/",
  "dfffffdg18/dg17/5f7fff7f7fffffffffd77g10/7fffdf7g17/7fffffffffbffbfbfff3ddfffff99ffbfd",
  "fff77bdfffffffff19g10/1ffff3ffbff37fbffb1fbff3fffffff9fff35ddg20/7g133/3b3f3fffffbg12/",
  "77f77fffffdffdbbg11/7f3f9f353ffffff73bf7ffffffffdffdg20/3f7f7ffffffffdg10/7ffd7fdfffff",
  "dfff7ffffffdfffdf5fdfffffffff5ffff7g25/dffff5dffdg45/dffffffff777dfff9fffff1fdffffffff",
  "f3ffff7f7ffffff9fff17bg14/77ffff7g13/7g16/bfff33bfff33g36/bfffdfffff13ffffdf3fff3g11/d",
  "fffffdg17/37fffffffffbfbbfbff3g15/7ffffd7df9ffbfbfff3bg15/b3b3ffdfdg54/bbfffffbfffbbff",
  "ffdbffddffffdd9fdffddfdfddffffffffbffd9ffffffbbffdbbg16/dbg18/bfffbg20/dff77g12/7fff7f",
  "ffffff5df7ffffffffdffffffdffff75f7ff57fff7fffffff7fff7fdff77g13/7ff77ffffffffdffffffff",
  "fdfdf57g11/777ffffdffdff5dfd7fffffff5ffd77f5ffff75dddg19/5fdf57g13/7g130/"]

/-- Packed bitset 38 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask38 : Nat := sunMask% [
  "g12/b7f3fffffbg12/bg10/73g11/bffbffff77ffff7ffff7g16/77g16/77fffffffff3g12/3ff9dfdffff",
  "ffffddf1ffffffffdd57g20/dfddg14/9ff1ffddf77g147/bg17/bg17/bg18/bg10/bbff3ff7ffffffff3f",
  "fff7fff7g14/bff7g19/bfff3ffffbg12/bffffffffbff3g14/bfbff37fbfff7ff7g55/b3f77ffbfffbg12",
  "/bfffff7fff7g16/bfff7f3g15/3ff7g19/bfff7fffffffffbbfffffffffbfbfffbfbfffffffffdg11/dg2",
  "3/dffdg14/dffdg22/bbg259/9fffffffffdffffffffdfffffffddfbbg13/d9ffbffbffffddffbffbg11/d",
  "g20/3ffbg184/777ffbffffff7fffffff7g17/7g17/7g45/dg17/5g34/dg29/bffbg14/dffbfffffffbdg1",
  "0/9g15/3ffbffbffbffbfffff3fffffffbg27/7g143/bg12/77ff7ffffffffdbg14/3fbfbffffffff77ff7",
  "ffffffffdffdg20/3fff7ffffffffdg10/7fffffdg16/dfffff5fdfffffffffdffff7g25/dffff5dg160/b",
  "fff3bg36/bfffdfffffbbffffdf3fff3g11/dfffffdg17/37fffffffffbfbg26/dfff9ffbfbfff7bg15/bb",
  "bbffdfdg65/bbffffdbffffffffdf9fdffddfdffdffffffffbfff9ffffffbbffdbbg36/bg41/7fff7fffff",
  "ff5ff7g20/7ff7ff7ffff7g16/77g16/77g18/dfdf5g13/77ffffdfffff7dff7fffffff5fff77ffffff75d",
  "fdg19/7fff77g13/7g130/"]

/-- Packed bitset 39 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask39 : Nat := sunMask% [
  "g12/b7f7g29/77fffffffbffffffbffff77ffff7fff77g12/7fff77g16/77fffffffff3g12/7ff9dfdffff",
  "fffffdfdffffffffdd77g20/df1dg14/9ff57g153/bg35/bg14/7g14/bffffff7ffffffff7ffff7fff7g37",
  "/b7ff7g26/bff7fffffff7ff7fff3ff7737fbffffff7g56/3f37ffbfffbfffffffffbffbfffff7fff7g38/",
  "3ff7bg18/b3g12/bbfffffffffbfbfffbbg22/dg14/dfffbffffdffdg17/dg283/9fffdfffffdg10/dffff",
  "fddfbbg13/ddff3ffdffffddffbffdg11/dg20/3g150/bg36/77fffbf7ffff7g89/dg17/5f7fffff7g11/7",
  "g14/dg29/bg10/dffffffbffbffffffffdg10/9g15/bffbffbffbffbfffffbg11/bffdg269/dg10/7fffff",
  "dg16/dfffff5fdfffffffffdg35/5dg48/dfffffffff7fdfffbg17/3ffff7f7ffffffdfff3g16/7g19/7g2",
  "2/bfff7bg36/bfffdfffffd3ffffdfbfff7g11/dg23/77fffffffffbfbg26/dfff9ffbfbfff7g22/dfdg61",
  "/bffffbg14/ddffdffdffdg11/bffdfffffffbbffffbg17/bg18/bg27/7g13/7g11/7df7ffffffffdfffff",
  "fdffff75f7ff7g12/7fff7ffff77g13/7ff77g18/dfdf5g13/7fffffdfffff7dff7fffffff5fff77f7ffff",
  "75dfdg38/7g130/"]

/-- Packed bitset 40 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask40 : Nat := sunMask% [
  "ffffffbfff37g22/bg26/bffff77ffff7ffff7fffffffbffffffff77g16/77g15/7fffffffffbdffffdf5f",
  "fffff9g50/9ff9ffddf7g148/bg35/bg14/7fff3ff7fffffffbbfffff7ffffffffbffff7fff7g14/bff7g1",
  "6/7g12/bg11/bg19/bffffff3f7ff37fbffbffb7g50/3g11/bg16/bg17/3ff77ffff7fff7f3fbg36/bfff7",
  "g14/bffbffffffffbbfbg11/dg27/bffffdffdg40/bbg253/b7ffbg11/bg16/ddg16/d9ff3fffffffddg17",
  "/9g20/3g139/777ffffffffbfbffff5g29/55fffb7fffff1fffff9f7g17/7g17/7g63/5f7fff7f7fffffff",
  "ffd77g14/df7g17/7fffffffffbffbfbfffbfffffff9dffbfdffffffdg26/bffbffbffbffbfffffbffffff",
  "fbg161/3f3fbg28/dg16/7f3f9f7ffffffff7fff7ffffffffdffdg20/3fff7g25/dfffffdfff7ffffffdg1",
  "7/5ffff7g25/dffff5dffdg155/b3g42/bfffdffffff3ffffdf3g15/dg23/b7g11/bbfbff3g15/7ffffffd",
  "fdffbg22/bff3ffdfdg54/bg17/bffffffffdf9fdffddg13/bfff9ffffffbbfffbbg16/dg97/7fffffdfff",
  "f7g16/77g16/77g35/77fffffdg17/5ffd77f5ffff75dddg19/7ffff7g13/7g130/"]

/-- Packed bitset 41 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask41 : Nat := sunMask% [
  "f7fffffffb77g49/bffff77ffff7g12/bffffffff77g16/77g25/bdffffdfdffffffdg50/9ff5g152/7fbg",
  "35/bg14/7ffffff7ff7ffffbffffff7ffffffff3ffff7g21/7ffffffff7ffffffff7ffffffffbg34/3ffff",
  "ff3ff7f37fbffbg17/7g36/3ff7bfffffffbg16/bg17/3g12/7fbfbg16/7bg18/b3ff7fffffffffbbfffbg",
  "11/bbg13/dg23/dfffbffffdffdg290/7fbffb7g28/dfffdg16/ddff3fffff7fddfffffdg11/dg20/3fbg1",
  "48/bg37/7fffbf7g12/7g17/7g17/7g45/dg17/df7fffff7g10/77g10/7fffdf7g17/7fffffffffbffffbf",
  "ffbfffffffbfffbfdffff7fdg21/5fffffffbffb7fbffbfffffbg11/bg289/dfffffffff7ffffffdg17/dg",
  "35/5dg48/dfffffffff7fdfff9g17/3ffff7f7g10/1g16/7fffff7g13/7g21/3g42/bfffdffffff3ffffdf",
  "bg15/dfffffdg18/7g11/bbfbff3g24/dffbg28/dg56/bg26/dfffdffdg17/dfffffffbbffffbg17/bg60/",
  "7g23/dg11/7fffffdg16/7ffff77g16/77ffffffffdg26/77fffffdg17/5fff77f5ffff75dg40/7g130/"]

/-- Packed bitset 42 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask42 : Nat := sunMask% [
  "ffffffbfffbfbfffbg13/bfffbg20/bffffbbffffffffbg11/bg32/bffffffbfbfbf99ffbbfbbfbb9dfffd",
  "dddfffffdg39/bbbffbfbbg31/dbdfffffffff919fffb1ff7f7f9f7ffddf7fbg36/3fffbd39f7ffbff7g27",
  "/bfff3b9ffbf3f3fffffffff3fffbffbbff7fff7fffff7g25/7fbbfff3b3fb73fffffbf3g27/3f3fffbf37",
  "bfbfbbffff3ffbfff3f7fffbf7fffffbfffbg22/bbf3ffbff73fbff73fb3ffff37g31/3bff3fffffffd1ff",
  "7ffbf55f19f57ffdffdf3fff7fddfdg14/ddf55f1ff3fff3f3fbdbfbdffbf3g27/3f7fffff77fffffff99f",
  "fbfffffffb9b9bfffffdfffffdg27/bbg46/bbg249/3f79f95f1bfbff1fff9f1g15/dfddg13/51f99f33ff",
  "ff73f7bffffffffbff9g26/3f3ff1bf39g127/bfddbffff11fbfbf3fffddg28/b11fffb3g10/95fffff3g2",
  "8/bfffffd31ffbf71bfbffbff9ff9ffbf7bg34/59ff7f7fff3ffbbfffd1ffbf71g28/7fffff75ffbbffbfb",
  "bffbfdffdff9dfbffdffdfffdffffdffdg14/9bfffffbffbfbbffbff9g35/bffffbbffbffffffdfffffbff",
  "ffb9g11/bfffff9g34/bdg41/bg18/bf37f7fb3g14/ddffdg20/1b3ff77bbfb73bb7ffbf35g26/3bfff5bb",
  "f5bfffffff7fffff7ffdfddfffffdffdf7fffdfddffdg13/ddg308/9bd3f3g14/7dfddfffffdfddf9g14/5",
  "fffff7bf7fb7g12/bf39g31/5bffbbffffdbffdfffffffff9fdffffffddfbfdf9g19/dfff9f9ffffbffffb",
  "bg10/dg35/9bg122/d11g11/5f3ff33f7fff7fbfff3f9g17/5ff13f5ff3ffffffbg11/1g33/d3g122/"]

/-- Packed bitset 43 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask43 : Nat := sunMask% [
  "ffffffbfffffffffbg13/bfffbg20/bffffbbffffffffbg11/bg32/bg12/dffffbfbbffbdffffdddffffff",
  "dg40/bbg37/dbg12/bffffdg11/dffffbg42/3bffffbg34/3bbffbf3g11/bfffffffbg38/7ffbfff3bbff7",
  "3fffffbfbg27/bfbfffbfbfbfbfbg12/7f7g41/3ffbff73fbff73ff7ffff3g32/3bff3ffffffff1fffffbf",
  "55f19f77ffdffff7fff7ffdg19/55f3ffbfff3f3fbfffffffbf3g35/7ffffffffb9g10/bbfbg12/dg76/bg",
  "249/3f79f9dg11/9f3g15/dffdg14/9ff9f33ffff7bf7bffffffffbff9g26/3fbff1bf39g129/dffffff11",
  "fbfffffffddg28/b11ffff3g10/9dfffff3g35/3dffbf71bfbfffff9ff9ffbf7g35/5fff7f7fff3fffffff",
  "d1ffbf79g34/75ffffffbg26/dfffffffdg15/bffffffffbffbffbff9g41/bg21/9g11/bg41/dg41/bg20/",
  "77f7ff7g15/dffdg20/7f7ff77ffff77ff7ffff7g32/5fff5ffffffff7ffffffffdfddfffffdffff7fffff",
  "fdffdg323/dfd7g17/dffffffffdffdg22/7bf7fb7g12/bf3g32/5fffbbfffffbffdfffffffff9ffffffff",
  "dffffdfdg23/9fbffffbffffbbg10/dg159/dg13/7f7ff77g37/7g55/dg123/"]

/-- Packed bitset 44 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask44 : Nat := sunMask% [
  "ffffffbfffbfbg21/bg20/bffffbbg60/bfffffffffbfffbffb9ffffdddffffffdg40/bfffffbbg44/7fff",
  "fbfffffffdffffddg40/7fffbd7dg35/bg10/3fbfffffffff3ffffffbbg12/7g25/7ffbfff7bbfb73fffff",
  "ffbg27/bfbg17/bffbfff3fffffbg11/bg22/bbf3ffbff77fbff73fb7ffff37g44/3fffffbf55f99fffffd",
  "g10/ddfdg14/dff55f1ff3fff7f3fbfffffffff3g45/bffbffffffffbbbbg11/dg75/bbg249/3f7ffb7fbb",
  "fbg24/dfddg14/5f99fb3fffffff7g12/9g26/3fbg143/51fffffffffddg28/b15fffb3g10/9dfffff3g28",
  "/bg66/5fff7f7fff7fffffffd7ffff77g38/bbffbfbffffffffdff9dffffdffffffdffffdg17/9bfffffbf",
  "fbffbffbff9g181/7fffbbg14/ddffdg20/bf3ff77bbfb73bf7ffff35g26/3bg22/7ffdfddfffffdffffff",
  "ffdfddffdg324/bfffbg24/dfdffbg25/bg15/3g43/bg12/9g13/df9g19/dfff9f9ffffbffffbbg10/dg15",
  "9/dg13/5g17/7fdg17/5ffd7f7g21/5g157/"]

/-- Packed bitset 45 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask45 : Nat := sunMask% [
  "g16/bg13/bfffbg47/bg43/bf9fffffffffbfdfffffffdfffffdg40/bg181/bg45/bffffb3g11/3g29/3ff",
  "fff7g62/bffbfffffbg11/3g44/dffffffff7df9fffffffffdg29/dfbffbfffff3fbfffffffff3g35/7fff",
  "fffffbg21/dfffffdg76/bg254/9ffffffff3g42/9fbffffffff7bg11/bg28/bfffff7g128/bffffffff7b",
  "g39/b3bffff3g10/bffffff3g35/7ffffffbbg10/bg40/7bg11/bbfffffffff7g35/7fffffffbg26/dg35/",
  "bffbff9g180/7g47/7g50/dg21/dg11/dfffffdfffffdg323/dfdg27/dffffbg25/bg15/bg32/dg10/bg12",
  "/9fdfffffffdfffdfdg23/9fbffffbffffbbg171/3bg13/bg11/bfffbg35/bg11/bg33/dg123/"]

/-- Packed bitset 46 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask46 : Nat := sunMask% [
  "g16/bg13/bfffbg20/bfffffbg66/dg10/b9ffffddfdfffffdg39/bbg51/5g22/bg41/d7fffffbg41/3g11",
  "/3ffffffbg39/7ffffff7bbfbf3fffffbfbg29/bg68/3fffff77fbff73fbg50/d1fffffbffdfbbfffffdff",
  "ffbfffffddg16/dfffdf9ffffff7fbfbdbfbdffbfbg27/7g17/9g20/dfffffdg27/bg47/bbg249/bffff9d",
  "g29/dffdg14/dfb9fbbffffffffbffffffffbffbg28/bg136/dfffffff9fffffffffdg35/bg11/9ffffffb",
  "g28/bg16/bfffffbffbg50/7ffbffffffffbffbg38/bfffbg10/dff9dfbffdffdfffdg22/dffffffbffbff",
  "bffbff9g201/ddg35/7g35/7g17/7fffff7ffdfddfffffdffdf7fffdfddffdg13/ddg308/bbdg21/dfffff",
  "dfdffbg25/bg15/bbg42/bg12/9fffffffffdfffdfdg19/dfff9f9ffffbffffbbg170/dg33/dg203/"]

/-- Packed bitset 47 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask47 : Nat := sunMask% [
  "fffbffffffbg19/7fffbg17/77ffffffbbffff37fbff7g12/bffffffff77g16/77ffffffffdf7g14/bdfff",
  "fddd5fffff9g17/9g22/b7ffffffff9df3ffdff5g146/3fbg15/bfffbffff7g25/73ff3f73fffff7fbbbff",
  "ff7ffffffff3fffb7g18/bfb7bg16/7ffffffffbffbg11/bg17/3f33ff3f33ffff37fbff3ffbg14/7g36/3",
  "ff7bffffffbbfffffdg10/9dfddg13/3ffdff9ffffff5f9fb9ffbdg11/7bdfffdg14/3ff7bfffffffbb9df",
  "fbffbffffffff9bfbg11/dg17/9ff9bf9fffbffffdffdg39/bbbg248/3fbdfb7fbbfffffff9fffbg13/ddf",
  "fdg14/5fd9fb3ffffb7f99g17/bg19/b3fbg138/77g14/ddg24/5fdffd5fffbffffff9ffff99f7ffffffff",
  "df77fffff7g14/bfb7g13/bbfbffffffffbbfbg29/73ffbdbff3bff3f79ffffff977fffffffddf3fffdf7g",
  "17/7ffffffffbbffbfbg10/b9dffbfdffffffdffffdg15/bddffffffbffbbd9ffb9f9g202/dffdg11/5373",
  "ff7ff9g10/7fff77fffffffddg22/3fff3g24/ddfffffdffd77fffdfddg16/ddfffff5ffff7fdfdfffdfd7",
  "fffffffddfff5fffd7g149/bffffb3g40/bb9fffff9ffff33fffdb1fffdg31/bfffb3ffffffffbfdbbfbbf",
  "3g14/dfdfffffdfdffbg12/dbffffffbfbff3ffdfdf9ffbf7g11/7g35/bg12/9fffbbffffdfffdf9fdffdd",
  "g16/d9f9ffffbbfffbbg17/bg84/dg11/7fffffdffff7g11/77fff77g16/77ffffffffddg24/777fffffdg",
  "16/755fd7f55fff775ddg15/ddfff5dfff7g13/7ff7g127/"]

/-- Packed bitset 48 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask48 : Nat := sunMask% [
  "g10/bg50/bg23/bg36/dg16/bdffffdddffffffdg50/9dffffdffdg146/7fbg50/7fff3ff7fffffffbbg14",
  "/bffff7g18/bfb7g29/bg11/bg19/bffffff3ffff37fbff3ffbg14/7g36/3ff7fffffffbbfffffdg10/9df",
  "dg14/3ffdfffffffff5f9fbg17/bffffdg14/3ff7g14/bffbffffffffbbfbg11/dg21/bf9fffbffffdffdg",
  "39/bbbg248/7fbffb7fbbfffffffdfffbg13/ddffdg16/d9ff3fffff7fddg38/3fbg138/7g15/ddg29/d5f",
  "ffbffffff9ffffbdg10/dg23/bg66/dg17/d7g15/dg19/7fffffffffbffbfbg10/b9dffbfdffffffdffffd",
  "g16/dfffffffbffbffbffb9fbg202/dffdg20/9g10/7fff7ffffffffddg22/3g28/ddfffffdg10/ddg16/d",
  "g30/dffff7fffdg150/bffffbbg42/9g10/b3fffdb3g39/bg12/bbfbbfbg14/dfffffffdfdffbg25/bffdf",
  "dg54/bg26/df9g23/9ffffffbbfffbbg17/bg84/dg11/7fffffdg17/7fff7g17/7fffffffffdg33/dg17/5",
  "ffd7ff5ffff75ddg15/ddg22/7g130/"]

/-- Packed bitset 49 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask49 : Nat := sunMask% [
  "g61/bfffff7g17/bffffffff77g16/77g25/bdffffdfdffffffdg50/9df7ffdff5g146/7fbg50/7ffffff3",
  "fffffffbffffff7ffffffff3ffff7g21/7g26/bg34/bffffff3ffff37fbffbffbg14/7g36/3ff7bfffffff",
  "bg16/bg17/3g12/7fbfbg16/7bg19/3ff7g10/bfffbg11/bbg13/dg23/dfffbffffdffdg292/bffbffbg26",
  "/dfffdg16/ddffbfffffffddg38/bfbg154/ddg29/d5fffbffffff9fffffbf7ffffffffdf77fffff7g17/7",
  "g63/dfffffff7g10/77ffffffffdf7fffdf7g17/7g14/bg11/bfffbfdffffffdg21/dfffffffbffbffbffb",
  "9g207/dg20/dg10/7fff7ffffffffddg22/7fff7g25/dfffffffff7ffffffdg17/dffffff5g23/ddfff5ff",
  "fd7g155/3g42/bg10/3bffffbbfffdg36/7g11/bbfbff3g24/dffbg85/bg26/dfffdffdg17/dfffffffbbf",
  "fffbg17/bg84/dg11/7fffffdg16/7ffff77g16/77fffffffffdg25/77fffffdg17/5ffdfff5ffff75ddg1",
  "5/ddg22/7g130/"]

/-- Packed bitset 50 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask50 : Nat := sunMask% [
  "g61/bg23/bg53/bdffffddddfffffdg40/bfffffffff9dffffdffdg146/3fbg50/73ffff77fffff7fbfbg1",
  "3/bfffb7g20/bg27/bffbg11/bg25/33ffff37fbff7ffbg14/7g36/3g10/bbfffffdg10/ddfddg16/dff9f",
  "fffff5f9fbdffbdg12/bffffdg14/7g17/bg26/dg27/bffffdffdg39/bbg249/bfbdfbg11/dg17/ddffdg1",
  "4/dfd9fbbfffffffddg40/bg154/ddg34/bg11/9dg10/dg23/bg16/bg49/dfffffffff7dffffff9fffffff",
  "ffdffffffdg28/bfffbfbg10/b9dffffdffffffdg21/ddffffffbffbfd9ffbdf9g202/dffdg13/77fffffd",
  "g23/ddg22/7g28/ddfffffdffdf7fffdfddg16/ddg10/7fffdfffffdffffffffdffff7fffdg270/bfffbg1",
  "8/dfffffdfdffbg25/bffffdg54/bg22/dfffdfdg23/df9ffffbbffffbg17/bg84/dg17/dg50/dg32/dg17",
  "/55fdff77ffff7g18/ddg22/7g130/"]

/-- Packed bitset 51 in the quad geo5r05neg z certificate. -/
noncomputable def certificateQuadGeo5R05NegZMask51 : Nat := sunMask% [
  "g61/bg23/bg53/bdffffddddfffffdg50/9dffffdffdg146/7fbg15/bg34/73ffff73g23/3ffff7g48/bg4",
  "0/33ffff37fbffbffbg14/7g36/3fffbffffffbbfffffdg10/9dfddg13/3fffff9ffffff5f9fb9ffbdg12/",
  "bffffdg14/7fffbfffffffffbfffbg26/dg20/9ffdfffbffffdffdg292/bffbg11/dg17/ddffdg16/ddfbb",
  "fffffffddg37/bffbg154/ddg24/dfffffffffbffffff9fffffdg10/dg41/bg48/dffffbffbff9ffffff9g",
  "16/dg34/bg10/b9dffbfdffffffdg21/ddffffffbffbffbffb9g204/dffdg14/7fffffdg23/ddg22/7g28/",
  "ddffffffffdfffffffddg16/ddfffff5ffff7fdfdfffffdffffffffddfff7fffdg270/bbfbbfbg14/dffff",
  "fffffdffbg32/9ffbg49/bg26/dg24/dff9ffffbbffffbg102/dg17/dg50/dg32/dg17/55fdff77ffff77g",
  "17/ddg22/7g130/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2880/"])
private noncomputable def m2 : Nat := certificateQuadGeo5R05NegZMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo5R05NegZMask1
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := (sunMask% ["g2880/"])
private noncomputable def m5 : Nat := certificateQuadGeo5R05NegZMask2
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := (sunMask% ["g2880/"])
private noncomputable def m8 : Nat := (sunMask% ["g2880/"])
private noncomputable def m9 : Nat := certificateQuadGeo5R05NegZMask3
private noncomputable def m10 : Nat := certificateQuadGeo5R05NegZMask4
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R05NegZMask5
private noncomputable def m13 : Nat := certificateQuadGeo5R05NegZMask6
private noncomputable def m14 : Nat := certificateQuadGeo5R05NegZMask7
private noncomputable def m15 : Nat := certificateQuadGeo5R05NegZMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo5R05NegZMask9
private noncomputable def m16 : Nat := certificateQuadGeo5R05NegZMask10
private noncomputable def m17 : Nat := certificateQuadGeo5R05NegZMask11
private noncomputable def m18 : Nat := certificateQuadGeo5R05NegZMask12
private noncomputable def m19 : Nat := certificateQuadGeo5R05NegZMask13
private noncomputable def m20 : Nat := certificateQuadGeo5R05NegZMask14
private noncomputable def m21 : Nat := certificateQuadGeo5R05NegZMask15
private noncomputable def m22 : Nat := certificateQuadGeo5R05NegZMask16
private noncomputable def m23 : Nat := certificateQuadGeo5R05NegZMask17
private noncomputable def m24 : Nat := certificateQuadGeo5R05NegZMask18
private noncomputable def m25 : Nat := certificateQuadGeo5R05NegZMask19
private noncomputable def m26 : Nat := certificateQuadGeo5R05NegZMask20
private noncomputable def m27 : Nat := certificateQuadGeo5R05NegZMask21
private noncomputable def m28 : Nat := certificateQuadGeo5R05NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo5R05NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo5R05NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo5R05NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo5R05NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo5R05NegZMask27
private noncomputable def m34 : Nat := certificateQuadGeo5R05NegZMask28
private noncomputable def m35 : Nat := certificateQuadGeo5R05NegZMask29
private noncomputable def m36 : Nat := certificateQuadGeo5R05NegZMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo5R05NegZMask31
private noncomputable def m37 : Nat := certificateQuadGeo5R05NegZMask32
private noncomputable def m38 : Nat := certificateQuadGeo5R05NegZMask33
private noncomputable def m39 : Nat := certificateQuadGeo5R05NegZMask34
private noncomputable def m40 : Nat := certificateQuadGeo5R05NegZMask35
private noncomputable def m41 : Nat := certificateQuadGeo5R05NegZMask36
private noncomputable def m42 : Nat := certificateQuadGeo5R05NegZMask37
private noncomputable def m43 : Nat := certificateQuadGeo5R05NegZMask38
private noncomputable def m44 : Nat := certificateQuadGeo5R05NegZMask39
private noncomputable def m45 : Nat := certificateQuadGeo5R05NegZMask40
private noncomputable def m46 : Nat := certificateQuadGeo5R05NegZMask41
private noncomputable def m47 : Nat := certificateQuadGeo5R05NegZMask42
private noncomputable def m48 : Nat := certificateQuadGeo5R05NegZMask43
private noncomputable def m49 : Nat := certificateQuadGeo5R05NegZMask44
private noncomputable def m50 : Nat := certificateQuadGeo5R05NegZMask45
private noncomputable def m51 : Nat := certificateQuadGeo5R05NegZMask46
private noncomputable def m52 : Nat := certificateQuadGeo5R05NegZMask47
private noncomputable def m53 : Nat := certificateQuadGeo5R05NegZMask48
private noncomputable def m54 : Nat := certificateQuadGeo5R05NegZMask49
private noncomputable def m55 : Nat := certificateQuadGeo5R05NegZMask50
private noncomputable def m56 : Nat := certificateQuadGeo5R05NegZMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [7276]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 24 m1 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [33849, 26145, 7301, 18350, 7327, 107645, 46796, 18412, 35897, 43554, 181051, 63859, 85499,
    24174, 33516, 7423, 83703, 47405, 30285, 35994, 100506, 35970, 105901, 190390, 45440, 108193,
    24140, 134887, 134900, 18676, 100439, 100515, 127056, 380, 108075, 46485, 18889, 36028,
    139769, 169459, 47600, 193628, 128518, 126683, 466, 54102, 23986, 36061, 200247, 19030,
    257097, 109875, 106144, 27828, 199816, 141832, 140006, 25075, 45489, 893, 33946, 48209,
    183932, 151700, 108117, 33310, 151053, 69165, 64396, 92810, 151687, 8909, 47757, 227049,
    180420, 151447, 188709, 24677, 79015, 118356, 215464, 54301, 119853, 100833, 8771, 676, 55008,
    113623, 211874, 189861, 24643, 47986, 1111, 34141, 31497, 189164, 133205, 34043, 221990, 969,
    169608, 10762, 48495, 106234, 27940, 34190, 2411, 131929, 69579, 1210, 2179, 48406, 36668,
    28368, 1729, 10051, 55274, 1755, 10090, 79415, 168278, 20503, 205375, 3230, 204463, 142568,
    30833, 10790, 26646, 56187, 41683, 256055, 165433, 171980, 80319, 169646, 26797, 176114,
    206657, 106562, 19913, 188737, 9531, 133853, 135781, 119953, 164613, 36948, 176852, 48683,
    33004, 206618, 88952, 96207, 49200, 9267, 212397, 198462, 42464, 64602, 27439, 267254, 11865,
    200657, 101430, 65232, 212546, 46617, 72391, 49270, 119282, 263834, 129157, 69509, 79970,
    11109, 98948, 169993, 225823, 37754, 155648, 74216, 102304, 156800, 44616, 122334, 11513,
    110132, 25514, 21064, 12664, 12687, 84113, 12735, 80701, 94482, 106481, 231592, 25639, 58580,
    135622, 10068, 128748, 69425, 258986, 21537, 163892, 12041, 154614, 88546, 181738, 102755,
    50109, 205242, 206297, 145196, 205978, 3314, 262756, 174965, 131961, 84845, 86271, 3976,
    96790, 50294, 122652, 102801, 4023, 114403, 12244, 80444, 28679, 177058, 80102, 102283, 31670,
    145702, 21759, 25345, 187601, 25361, 215187, 101790, 129389, 49708, 114827, 28721, 102860,
    41714, 144494, 89569, 229850, 47119, 24874, 57180, 2882, 228926, 57184, 111013, 66853, 102435,
    46669, 21950, 175676, 66934, 43264, 190329, 187658, 135572, 22103, 4224, 58481, 96645, 257194,
    38072, 155577, 4240, 10590, 3922, 98875, 12877, 181683, 109973, 56833, 84041, 154777, 111365,
    2519, 87499, 250151, 211987, 102241, 164208, 12374, 20878, 58125, 42639, 170019, 90123,
    256007, 260966, 126037, 66841, 187619, 96911, 164232, 3761, 172147, 70007, 120109, 102912,
    122409, 114530, 219077, 181374, 215683, 152144, 11682, 103053, 249868, 248260, 107161, 178303,
    203958, 231667, 272801, 282390, 14635, 249204, 32171, 240391, 120717, 88243, 60335, 280271,
    272830, 203977, 146803, 213082, 60550, 51300, 222953, 81653, 231763, 283323, 271854, 260418,
    237400, 14769, 246476, 130428, 256027, 233032, 213187, 227437, 210282, 271106, 173880, 126523,
    246515, 60786, 244650, 60832, 283144, 22943, 237472, 25910, 231892, 224389, 251463, 289685,
    121635, 231949, 22990, 211296, 128333, 29157, 130657, 183535, 85370, 226236, 282627, 279515,
    84366, 216254, 270410, 232026, 153386, 213326, 185974, 188865, 265097, 153446, 124249, 283360,
    15519, 221341, 193035, 15583, 186029, 150016, 186091, 147392, 280312, 126282, 291934, 147591,
    52222, 245192, 235370, 61685, 274378, 213513, 258938, 230300, 280018, 39738, 182061, 252437,
    82420, 193322, 289738, 130987, 241754, 150692, 227879, 208731, 281449, 104474, 236412, 116945,
    126421, 284017, 265888, 147842, 246507, 127675, 16532, 276294, 62047, 210799, 16578, 220155,
    155246, 110603, 212153, 290060, 273477, 228787]
private theorem eq2c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [273502, 199456, 124975, 289657, 209098, 153772, 35064, 52725, 105091, 256868, 52827, 159137,
    189086, 221626, 217864, 248615, 271174, 117516, 85393, 165861, 105225, 282332, 289092, 258392,
    110751, 199775, 251836, 93537, 150148, 261789, 193541, 160532, 205899, 273108, 279930, 261813,
    274965, 223069, 236609, 171254, 209282, 17326, 253552, 29524, 100216, 245921, 160362, 267929,
    167817, 281300, 23511, 255418, 263713, 118010, 291949, 273520, 209593, 230913, 282227, 286372,
    168900, 203432, 284221, 269761, 98502, 95848, 87106, 228560, 118141, 105592, 68677, 283394,
    209728, 139584, 163658, 193204, 171408, 273610, 187463]
private theorem eq2c450 : m2c0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -1, -2) (1, 1, 0) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [7276]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (3, -1, -4) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [7276]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (3, -3, -4) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [188523, 23942, 76167, 68818, 105815, 27160, 24022, 23905, 63891, 33176, 83671, 7401, 183197,
    43082, 47497, 176196, 85584, 107668, 291, 188552, 190413, 88731, 85606, 36042, 78829, 42426,
    27545, 135123, 84649, 484, 259994, 1220, 180454, 26383, 79234, 88079, 19549, 169404, 225965,
    128538, 113648, 7726, 585, 118383, 180374, 134489, 73761, 19148, 24286, 76821, 74699, 119908,
    206418, 161238, 144290, 19835, 54016, 8020, 100982, 93887, 88821, 79152, 70836, 56761, 65392,
    24236, 128049, 113715, 8210, 189369, 107796, 24749, 34151, 79797, 36115, 27700, 24407, 27914,
    183376, 10117, 142413, 27792, 19964, 189029, 128140, 120600, 256397, 106693, 122076, 128110,
    101729, 22030, 44275, 76634, 1008, 43215, 88851, 10032, 166340, 30899, 206710, 161571, 211612,
    45981, 9652, 35565, 204706, 102000, 46959, 189503, 195006, 200800, 10323, 114811, 145839,
    149538, 2903, 195764, 25472, 164260, 177353, 80192, 169915, 223542, 145510, 120127, 152364,
    145572, 101287, 79725, 188975, 37093, 169982, 87660, 30011, 122129, 150900, 152012, 190485,
    99823, 75179, 274512, 37128, 84073, 75335, 189975, 44471, 251111, 261063, 118563, 161679,
    119173, 45870, 173492, 168594, 122286, 37817, 136828, 164880, 237998, 200861, 50852, 24813,
    72656, 45903, 99127, 21931, 225985, 80554, 184556, 136667, 173470, 109832, 37949, 22135,
    26537, 3937, 213065, 232891, 220945, 290400, 202122, 291953, 130504, 196542, 265194, 61180,
    143282, 130684, 246879, 15355, 241450, 245155, 261567, 256743, 124302, 39608, 246929, 15717,
    6269, 269379, 168714, 82350, 32266, 208653, 82547, 291968, 252676, 42998, 251584, 117024,
    252184, 30750, 198662, 113072, 62170, 131221, 225000, 6969, 125013, 242970, 270511, 284898,
    7225, 265956, 263991, 68374, 277861, 62588, 206233, 182188, 291990, 148432, 179546, 163155,
    161230, 98213, 175428, 267092, 139245, 240044, 289164, 266110, 68657, 187402, 18125, 268079,
    203504, 32749, 35318]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -1, -4) (1, 1, 0) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [7276]
private theorem eq6 : m5 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (3, -1, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [7276]
private theorem eq7 : m5 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (3, -3, -8) (1, 1, 0) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat := [7276]
private theorem eq8 : m5 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -1, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [31131, 26142, 35364, 85516, 134941, 182400, 35406, 212309, 203633, 88047, 106324, 113315,
    181461, 7472, 83737, 151623, 27503, 95966, 30298, 200146, 8009, 222414, 142319, 19398, 64830,
    274476, 176219, 181097, 206437, 149231, 8307, 18694, 71646, 92561, 209830, 187493, 9586,
    140368, 47018, 47082, 220017, 176375, 100247, 152187, 135716, 113806, 198236, 145002, 20039,
    113279, 225402, 136144, 133798, 181328, 33861, 35425, 71134, 20247, 106223, 100935, 34071,
    29749, 100896, 121934, 205996, 19253, 46530, 189355, 133839, 169599, 65546, 266674, 220296,
    48826, 239854, 56296, 12128, 102777, 215512, 28614, 56980, 35674, 184403, 212681, 250206,
    36769, 3698, 206065, 141979, 67036, 13072, 28884, 13099, 12738, 242836, 60503, 226267, 259251,
    224642, 258914, 15739, 124452, 168219, 160810, 128442, 162920, 224975, 289897, 275940, 235436]
private theorem eq9 : m5 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -3, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [188517, 23942, 31131, 76167, 35364, 85516, 24022, 134941, 203633, 83671, 63891, 74834, 23905,
    33176, 7401, 88047, 205230, 176196, 134776, 30298, 188552, 190413, 47018, 36008, 7618, 181461,
    291, 53997, 106324, 151646, 142319, 35425, 222414, 85602, 100606, 74100, 8009, 259998, 33861,
    88821, 26383, 41324, 424, 193389, 65392, 144284, 33653, 54676, 106223, 24575, 1309, 149231,
    176219, 88851, 274476, 206437, 28092, 229708, 8307, 49113, 1070, 71805, 19549, 1220, 24236,
    181095, 220017, 34071, 113723, 100896, 7726, 64800, 74908, 71001, 20247, 47082, 131576, 69207,
    142150, 205996, 19253, 161238, 8705, 27792, 145090, 211612, 198236, 36993, 79797, 19063,
    64777, 74699, 29749, 187493, 189369, 26737, 113806, 144973, 101026, 9652, 65660, 216186,
    189215, 56761, 25588, 13072, 76634, 36115, 100806, 121934, 152187, 135716, 204420, 166340,
    55998, 10117, 230856, 206710, 45981, 45848, 35565, 56219, 266674, 235570, 113279, 225402,
    12271, 10333, 56980, 101717, 101729, 37836, 114815, 184403, 142679, 36769, 11430, 232714,
    22030, 133798, 106465, 50897, 3937, 24975, 112146, 76581, 107796, 154708, 169599, 65546,
    48583, 168383, 108573, 220296, 11920, 74464, 37093, 48826, 145603, 87660, 57771, 239854,
    56771, 56296, 50072, 169800, 12086, 108609, 194285, 11144, 84073, 12958, 212227, 223514,
    11197, 44496, 80414, 102224, 173492, 35674, 136828, 237998, 212681, 200861, 136512, 50852,
    206819, 250206, 26858, 42687, 99850, 45903, 195733, 145839, 3698, 2903, 180626, 66866, 42911,
    154823, 145485, 141979, 136667, 80192, 102522, 10527, 79559, 37941, 232919, 22135, 38057,
    28884, 99242, 152364, 12738, 181328, 145574, 140882, 75712, 60503, 115874, 292009, 232891,
    111176, 22805, 141235, 116262, 153465, 256743, 150975, 258914, 124452, 15895, 269379, 168219,
    214685, 167278, 147705, 124595, 252801, 104304, 247050, 160810, 291972, 252676, 128434, 30750,
    104711, 226389, 73339, 148095, 209052, 289897, 131221, 125013, 6987, 265956, 273080, 221687,
    291990, 105201, 125185, 236569, 285610, 261798, 148432, 167720, 141550, 175428, 166276,
    139245, 198722, 181379, 274618, 291320, 32749, 244033, 270760, 149133]
private theorem eq10 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -3, -4) (1, 1, 0) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [7276]
private theorem eq11 : m10 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (3, -5, -8) (1, 1, 0) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27152, 47267, 180207, 53767, 7388, 47252, 74029, 47375, 7289, 35406, 74411, 64213, 74041,
    70714, 30529, 47497, 69643, 78783, 183196, 47450, 94667, 200146, 166023, 113215, 100852, 8726,
    190250, 252527, 106191, 64191, 84649, 273422, 9198, 53931, 88731, 113496, 8210, 180410,
    256379, 64830, 203674, 128538, 65039, 106396, 161571, 112226, 10895, 113250, 78829, 48151,
    26277, 1294, 135310, 484, 26386, 8647, 26322, 36654, 214898, 109652, 36942, 2432, 212408,
    248028, 169982, 102075, 88190, 200800, 42584, 99123, 80189, 38934, 199122, 15672, 280007,
    120339, 239244, 222780, 168344, 178961, 195136, 236536, 283036, 76003, 172402, 254161, 83533,
    291215, 63665, 279782]
private theorem eq12 : m10 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (3, -7, -8) (1, 1, 0) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26142, 27152, 105815, 68818, 182400, 7289, 212309, 35406, 74411, 95966, 78783, 69643, 183197,
    47450, 47497, 151623, 169404, 200146, 71565, 79234, 18694, 209830, 24286, 19835, 176409,
    113498, 484, 181454, 64191, 1294, 43215, 43946, 64830, 26396, 119908, 26407, 70836, 176514,
    128538, 134489, 106191, 46530, 144294, 27914, 161571, 37193, 102199, 195764, 223542, 78829,
    63971, 71134, 8210, 19148, 133839, 66383, 238200, 106693, 102000, 189503, 122129, 102075,
    88190, 65821, 195006, 184517, 80554, 80189, 11756, 246688, 15717, 15739, 239244, 82350, 32266,
    168344, 124805, 224975, 225000, 7225, 277861, 46457, 63665]
private theorem eq13 : m10 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -5, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26142, 47267, 68816, 182400, 7289, 35406, 74411, 74041, 95966, 69563, 78783, 69643, 222372,
    79234, 183196, 47450, 200146, 206248, 166023, 180225, 18694, 256379, 71565, 209830, 252527,
    64191, 19835, 26556, 190250, 46805, 64830, 19441, 106191, 73616, 83741, 54955, 24553, 1294,
    176409, 113496, 43946, 26386, 26407, 128538, 134489, 65039, 8844, 144290, 27914, 10714,
    238200, 102199, 135984, 44599, 94919, 63971, 71134, 24983, 189355, 200522, 66383, 109652,
    189788, 9260, 106674, 122129, 113250, 102075, 88190, 28557, 44445, 184517, 200640, 50478,
    42584, 46651, 99127, 80554, 44710, 26930, 199617, 152376, 137905, 15739, 280007, 120339,
    239244, 68013, 222780, 281243, 168344, 178961, 236536, 232445, 225000, 263991, 76001, 46457,
    94105, 291215]
private theorem eq14 : m10 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (1, -7, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [78318, 31131, 23942, 68795, 27160, 26142, 23919, 214876, 63909, 35897, 35929, 73530, 203658,
    113315, 77046, 121796, 159832, 142113, 53917, 107773, 18633, 105915, 205922, 212309, 189641,
    27232, 18812, 43837, 83737, 7606, 36042, 26237, 134776, 29681, 43053, 53989, 200057, 232897,
    18676, 36115, 71646, 83939, 893, 19835, 27545, 180454, 18934, 47600, 24041, 87352, 71600,
    43144, 30797, 121826, 27643, 982, 48209, 31497, 76265, 70922, 100896, 1409, 150371, 151621,
    31444, 42426, 42845, 131364, 144881, 169404, 225965, 197425, 259994, 183839, 19398, 242712,
    111889, 88821, 109457, 76286, 142361, 111654, 144391, 100974, 139787, 100935, 257097, 128049,
    181104, 36295, 151471, 76784, 74435, 85208, 88861, 252823, 128040, 19211, 54554, 126855,
    43822, 228582, 32854, 270969, 46827, 26290, 194824, 26407, 205745, 74893, 1262, 8752, 134506,
    199523, 36262, 257375, 64683, 134489, 120434, 198299, 27527, 73756, 121934, 135665, 79735,
    164613, 168489, 79607, 135656, 113931, 9395, 21264, 57682, 222865, 122214, 79707, 36674,
    10773, 19792, 9586, 195584, 65483, 200386, 161493, 220352, 199397, 150268, 200485, 140572,
    55994, 10152, 24789, 9149, 87625, 169553, 19816, 228884, 277748, 114228, 44225, 83817, 155389,
    29875, 169646, 176629, 89134, 101989, 89218, 246463, 274633, 50017, 200730, 194442, 233617,
    74527, 37193, 58609, 65907, 89330, 102809, 164393, 88489, 31906, 114598, 168015, 72470, 80050,
    214352, 37368, 2850, 151101, 28775, 57299, 26959, 90257, 149330, 98817, 25594, 90330, 98863,
    222511, 95988, 160019, 65503, 57669, 72145, 136791, 2387, 10206, 20035, 113859, 155631,
    197631, 28200, 152012, 56906, 44448, 111402, 219290, 98992, 225823, 89388, 235108, 49574,
    21740, 86382, 41708, 267943, 10333, 135984, 20824, 3461, 129379, 215037, 33268, 44629, 121027,
    31723, 30503, 20949, 24868, 72682, 96933, 28791, 270258, 102500, 282451, 164260, 189999,
    136641, 212016, 66024, 197704, 90306, 233744, 22103, 215687, 21111, 11763, 242836, 57640,
    55133, 161953, 190178, 9106, 144322, 169772, 87660, 25294, 107895, 149593, 11029, 189252,
    154644, 44486, 2577, 114403, 156961, 89402, 136846, 21825, 2703, 72656, 250206, 37388, 89624,
    107004, 122382, 260105, 180652, 12620, 218316, 84082, 67049, 37949, 109236, 11665, 56497,
    233232, 4294, 160096, 57586, 31813, 140395, 125897, 58530, 107086, 45719, 35751, 2212, 69403,
    157044, 28542, 102777, 102185, 122290, 28704, 157060, 11327, 96534, 44648, 216727, 184556,
    67036, 204477, 3911, 195853, 114858, 80758, 282981, 266297, 283005, 115080, 279403, 191019,
    59015, 267377, 283040, 220595, 191110, 97253, 284574, 115291, 115332, 173579, 157266, 4570,
    166740, 123007, 285729, 285306, 215702, 146238, 44985, 277285, 266763, 157463, 129714, 253842,
    235949, 180691, 123178, 204862, 283268, 4916, 170550, 275547, 207461, 212968, 240291, 75571,
    254946, 201526, 261313, 164331, 201685, 165647, 240097, 285821, 154958, 269570, 272774, 97849,
    170717, 262373, 29016, 170730, 261404, 249869, 225435, 178303, 128316, 225876, 282550, 240681,
    146688, 272146, 267594, 229029, 277726, 227410, 260400, 199879, 283592, 196416, 152995,
    133487, 252089, 111176, 290624, 242171, 249240, 81634, 244960, 5385, 199695, 202030, 5407,
    130356, 51447, 81767, 75779, 252598, 169303, 250532, 243559, 115994, 103446, 266253, 22833,
    246380, 260674, 172366, 108742, 27037, 283144, 60878, 111491, 270367, 243638, 116231, 196528,
    178630, 281784, 258527, 255089, 23026, 61214, 210768, 190036]
private theorem eq15c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [280851, 241450, 290550, 84362, 51799, 87925, 187887, 275251, 254738, 15532, 29169, 29192,
    291049, 15566, 25968, 126781, 52063, 168443, 186101, 104095, 151271, 104148, 15802, 147460,
    15915, 276408, 73267, 276719, 187911, 174209, 199711, 249554, 162796, 279127, 247017, 116881,
    196776, 6592, 275763, 280640, 32379, 160818, 250669, 199316, 280071, 174307, 132923, 111556,
    143621, 31072, 16528, 124799, 208875, 183112, 74320, 271980, 138635, 282909, 226597, 43386,
    104987, 141533, 246326, 6934, 52702, 153772, 254538, 186751, 287583, 292022, 160329, 70501,
    17036, 62743, 198951, 284416, 234844, 281638, 209299, 188482, 197109, 186974, 174575, 214765,
    161230, 258888, 17482, 125323, 255372, 192429, 290649, 179573, 258411, 63247, 167830, 91929,
    218827, 148762, 163334, 91970, 251981, 280200, 280713, 192511, 285659, 205632, 286357, 139358,
    179978, 203432, 63533, 148928, 18027, 40928]
private theorem eq15c450 : m15c0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [76155, 76167, 23857, 35869, 131347, 69541, 74668, 105849, 68818, 69053, 105860, 53841, 70668,
    84636, 35414, 7472, 96006, 205221, 189711, 64136, 193249, 18827, 64172, 76492, 150230, 113483,
    200247, 43657, 304, 24119, 7905, 183714, 85606, 7638, 936, 1395, 32937, 87296, 26200, 259750,
    127023, 7896, 48295, 45469, 220228, 43731, 135075, 189834, 864, 131471, 135123, 30428, 78381,
    19583, 27725, 43972, 183001, 33310, 211371, 19713, 192602, 206421, 19148, 19473, 106054,
    68842, 69579, 200203, 43215, 1308, 8210, 24407, 98697, 85766, 135455, 29720, 69275, 181071,
    54301, 45489, 228976, 70984, 29962, 75037, 54677, 79152, 31616, 206036, 190544, 48523, 145048,
    47485, 1220, 48021, 69228, 85163, 118387, 184176, 145255, 169599, 114024, 48446, 233769,
    21340, 120586, 99127, 140742, 43301, 199622, 29944, 93821, 198865, 8020, 1325, 106355, 33636,
    114162, 85994, 73786, 168549, 231220, 74060, 132797, 69729, 55637, 25221, 87632, 172875,
    189204, 20644, 136451, 56761, 174921, 79878, 150500, 177028, 214467, 86303, 165174, 136046,
    4136, 72603, 3539, 238238, 72608, 41714, 140309, 75362, 211925, 114479, 223485, 212358,
    229831, 183423, 102426, 87434, 140462, 113914, 219848, 254238, 10032, 171507, 72177, 79746,
    48738, 44181, 204706, 212431, 189222, 37078, 34490, 109961, 12033, 112065, 92713, 111354,
    112089, 216158, 34511, 199593, 122468, 89290, 110034, 37700, 92992, 269854, 206891, 28681,
    98815, 219303, 73813, 34652, 211449, 112987, 112276, 175028, 194060, 215158, 122326, 161845,
    170008, 3651, 57128, 3695, 42686, 128160, 120069, 183425, 165559, 207039, 122419, 98846,
    65337, 67006, 57487, 155577, 28261, 110197, 77785, 207059, 3898, 58520, 50549, 268648, 283739,
    59158, 290656, 4502, 201250, 201340, 220636, 229364, 38378, 251277, 254900, 99409, 137253,
    144546, 222880, 201560, 33114, 196250, 265684, 201804, 47162, 160988, 137664, 73909, 73112,
    51221, 246741, 234214, 185506, 266332, 51391, 130403, 292041, 233070, 191606, 170964, 236277,
    137871, 107233, 158305, 236316, 116263, 185745, 253099, 178725, 147084, 260470, 276219,
    278428, 189615, 242723, 275281, 23129, 286691, 250832, 33469, 91451, 179357, 197033, 87290,
    171285, 237027, 165095, 259500, 217975, 270539, 260943, 216365, 264495, 275461, 105468, 95790,
    159526, 215943, 17696, 148913, 209638, 225323]
private theorem eq16 : m15 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [63802, 22, 180261, 47263, 23953, 105811, 35447, 134889, 111628, 26260, 192585, 94597, 74066,
    24160, 204504, 24055, 92553, 118383, 109094, 199, 183, 7831, 134869, 183853, 94634, 209805,
    142319, 951, 214313, 94675, 64328, 26865, 69927, 85134, 182422, 44103, 107734, 93792, 263766,
    155342, 222202, 9481, 166457, 210677, 42618, 58231, 223527, 70116, 73832, 66084, 152364,
    200998, 35718, 4533, 162442, 146925, 236253, 147019, 158353, 125526, 159495]
private theorem eq17 : m16 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [111628, 134855, 43522, 24160, 64041, 134889, 105815, 87378, 192585, 78807, 109094, 113469,
    92553, 26260, 33938, 31361, 118383, 119057, 99732, 7831, 45638, 24055, 214313, 113715, 176399,
    183853, 24286, 951, 229656, 210604, 155342, 238625, 49847, 95966, 142319, 74699, 64328, 7726,
    199541, 211518, 151700, 1755, 212397, 112042, 26865, 69927, 85126, 182422, 27439, 47922,
    42496, 263766, 8909, 47814, 73761, 161238, 254221, 9481, 36552, 92686, 266684, 33260, 12059,
    166457, 93934, 210677, 31670, 12374, 42601, 58231, 66084, 152364, 140931, 26984, 123267,
    77965, 137473, 219146, 220947, 271319, 236253, 206217, 165861, 244657, 284853, 125526, 17693,
    242779, 280698]
private theorem eq18 : m16 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63802, 68761, 70623, 105811, 64041, 134889, 134855, 26260, 27252, 183, 94597, 29834, 204504,
    92553, 24141, 18664, 27399, 121890, 71932, 119057, 190385, 24055, 99732, 951, 54285, 42403,
    199, 105937, 183853, 64452, 19166, 94675, 238625, 49847, 84613, 37605, 112042, 219062, 28905,
    85134, 182422, 44103, 134821, 93792, 263766, 8909, 47814, 44351, 254221, 9481, 44081, 121723,
    166457, 96762, 114463, 58231, 223527, 12592, 73832, 145489, 200998, 35718, 140917, 13326,
    4533, 74568, 283707, 284687, 146528, 291033, 51242, 220947, 270342, 286589, 216083, 158353,
    153411, 229292, 206217, 239525, 125526]
private theorem eq19 : m16 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [68761, 111628, 134855, 43522, 24160, 64041, 24022, 105815, 43896, 18692, 100515, 120570, 84613,
    119057, 108079, 24140, 99732, 194029, 45640, 144284, 204504, 64452, 27399, 7873, 24286,
    109875, 113715, 54285, 121890, 229656, 95966, 64602, 19166, 206569, 19944, 1755, 112042,
    42601, 190670, 160011, 161919, 28905, 85126, 27439, 47922, 8457, 134817, 199982, 211518, 8909,
    47814, 161238, 233689, 36552, 49847, 266684, 33260, 222435, 121723, 166457, 113279, 37771,
    190298, 31670, 177159, 69927, 219062, 12592, 84113, 140917, 80258, 90683, 150825, 73867,
    94215, 26984, 123267, 212977, 91150, 217165, 291033, 275659, 280754, 266974, 227437, 236253,
    67829, 82997, 239525, 245508, 267757, 284853]
private theorem eq20 : m16 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [33851, 26145, 76167, 23857, 24022, 111628, 76757, 24160, 176196, 100515, 182400, 105815, 7472,
    43896, 190413, 326, 46485, 31361, 85126, 18694, 7726, 64280, 95966, 69275, 144284, 33229,
    93887, 43608, 24286, 76518, 113715, 127023, 85606, 64602, 84966, 47922, 135123, 209830, 24140,
    1220, 54797, 189355, 161238, 108079, 113483, 48295, 199816, 214313, 33310, 24407, 28315,
    194358, 585, 128538, 205391, 167942, 79234, 26305, 94659, 8457, 43215, 27604, 79152, 8909,
    85731, 88366, 100247, 161528, 24236, 125828, 74699, 194029, 19127, 47814, 183904, 19148,
    114024, 48549, 132797, 195509, 1918, 27439, 54301, 45469, 70836, 113648, 169599, 198968,
    166340, 1755, 55637, 176784, 27792, 219521, 56115, 36717, 45981, 92584, 212431, 140368, 84113,
    109875, 8020, 134817, 8210, 135773, 21340, 189013, 256397, 26646, 266684, 34488, 49297, 79878,
    150500, 76372, 184517, 131988, 119173, 2618, 31670, 120050, 175036, 3539, 190329, 247945,
    161919, 80200, 43303, 227161, 22253, 106144, 211371, 48446, 192802, 10032, 36552, 32888,
    161571, 214423, 214447, 36738, 256055, 204706, 188297, 195810, 199579, 136451, 33260, 83867,
    112065, 263834, 92713, 199593, 122518, 37700, 12244, 190298, 219303, 112276, 72603, 176949,
    140305, 161845, 109546, 31701, 189893, 160011, 120069, 11470, 37455, 12592, 25472, 216601,
    98846, 67006, 223542, 26537, 10571, 207059, 121087, 56518, 225416, 51221, 155968, 266332,
    236988, 14962, 253081, 191606, 236253, 5902, 126220, 147098, 67829, 81914, 238529, 278428,
    233277, 138036, 191745, 132412, 165707, 113282, 164016, 15739, 147548, 169034, 265428, 162780,
    261602, 188435, 283015, 257044, 291968, 162878, 208749, 138298, 247112, 147801, 128442, 42998,
    271893, 111546, 29273, 124805, 186502, 23325, 232403, 269713, 289657, 245281, 82870, 82943,
    33469, 179357, 197033, 239525, 204375, 179465, 213889, 117716, 171285, 217975, 270539, 234994,
    40835, 242779, 187294, 94581]
private theorem eq21 : m15 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [76159, 35869, 105849, 74668, 205221, 46796, 109094, 35414, 78807, 7905, 68818, 26200, 96006,
    113469, 139773, 120570, 291, 189834, 193249, 134889, 7896, 228976, 189814, 85766, 105860,
    118304, 171856, 54677, 118387, 73761, 120586, 72177, 76492, 64136, 33938, 1395, 206421, 31616,
    233769, 238625, 92555, 200203, 183001, 951, 19713, 106355, 69228, 33636, 36061, 75037, 151700,
    69729, 41683, 56761, 111354, 92992, 37754, 269852, 206891, 98815, 165174, 21759, 3477, 4136,
    49708, 238238, 122326, 238658, 152364, 219146, 220947, 226713, 276219, 283360, 221618, 165861,
    250832, 244657, 91451, 198093, 176054, 283924, 165095, 46447, 280698, 154348]
private theorem eq22 : m21 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [43554, 7327, 63859, 128594, 105830, 35414, 68818, 46796, 43587, 35955, 33176, 139773, 19361,
    188552, 951, 466, 183197, 190390, 47462, 120570, 134889, 33861, 108117, 189834, 230998, 29735,
    291, 19549, 112146, 188709, 211874, 189369, 107796, 56187, 18847, 131797, 7896, 74170, 131929,
    18889, 93821, 33946, 27828, 200247, 100833, 54918, 43786, 238625, 41683, 35565, 56761, 113279,
    37771, 28679, 94425, 177161, 18827, 36061, 79048, 151700, 181589, 88546, 84816, 108607,
    108314, 57847, 66654, 159968, 251111, 50294, 37754, 269852, 56980, 21759, 25345, 77650,
    237998, 49708, 238238, 200861, 122334, 228926, 10467, 102916, 43264, 238658, 60482, 60503,
    213082, 285386, 202045, 202231, 226267, 283360, 246929, 186159, 208653, 252437, 288033,
    270511, 221626, 165861, 198093, 162986, 261789, 91769, 280698, 154348]
private theorem eq23 : m21 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [68761, 203642, 88327, 63859, 128594, 105849, 105830, 74668, 68818, 193249, 182288, 84613,
    35414, 105860, 64172, 47485, 7905, 64240, 189711, 189485, 47462, 120570, 304, 29720, 19166,
    160628, 69579, 35570, 200247, 7896, 64800, 189814, 18889, 96006, 69228, 200267, 85766, 30442,
    31438, 31616, 28679, 18847, 76492, 43972, 1395, 94641, 54677, 206421, 135196, 19662, 233769,
    120586, 120502, 74725, 189222, 220185, 110034, 113279, 37771, 73813, 250190, 3477, 177159,
    24119, 200203, 183001, 131797, 33636, 75037, 187506, 79008, 128078, 19944, 177017, 87632,
    37078, 56761, 184114, 109961, 121723, 111355, 200736, 200791, 66654, 92992, 37754, 98815,
    165174, 4136, 77650, 238238, 190670, 2908, 229831, 220328, 86126, 73112, 292041, 275659,
    280754, 70283, 226713, 276219, 246929, 138179, 250832, 82997, 17227, 165095, 245508]
private theorem eq24 : m21 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [63817, 7327, 105849, 84609, 46796, 43587, 200137, 134887, 29735, 113537, 27411, 47462, 363,
    112146, 18847, 139773, 76492, 33861, 19361, 108117, 200267, 230998, 120570, 93821, 228990,
    200325, 31616, 107796, 56187, 18889, 291, 27828, 8471, 64800, 54918, 120584, 131929, 210929,
    864, 43972, 1395, 131797, 94641, 100833, 79008, 135196, 79688, 19944, 206702, 120502, 109533,
    74725, 177017, 20066, 88546, 113279, 37771, 250190, 3477, 237998, 49708, 177159, 24519, 24219,
    64777, 200203, 64454, 75037, 189369, 176871, 111355, 84816, 110008, 200736, 108314, 110034,
    77650, 238238, 200861, 170008, 2908, 71278, 43264, 37935, 99278, 285386, 202045, 229268,
    67817, 276219, 153421, 6205, 134842, 138179, 276331, 221626, 82997, 182774, 261789, 17227,
    245508, 154348]
private theorem eq25 : m21 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [38, 23857, 68816, 203642, 88327, 71507, 131347, 69541, 105849, 134855, 105815, 193249, 85791,
    29636, 95976, 64041, 18859, 95966, 182288, 18692, 190385, 176220, 84613, 64172, 47485, 43657,
    189711, 69053, 204504, 76492, 181477, 7638, 304, 212, 120570, 53979, 19166, 24119, 160560,
    54125, 7905, 182400, 144284, 7873, 189485, 1395, 27399, 200267, 200237, 150230, 24356, 45640,
    530, 92419, 119057, 79025, 71148, 64452, 19740, 45469, 69228, 79008, 8502, 18889, 936, 106552,
    131471, 94641, 54285, 34008, 8909, 19473, 151738, 864, 93821, 8020, 106355, 30428, 54704,
    71932, 31616, 114024, 106144, 131797, 132770, 75037, 54677, 187506, 204384, 118387, 145048,
    24236, 181071, 200203, 54301, 43215, 28315, 135196, 184252, 120586, 48549, 36717, 79779,
    71083, 109961, 122468, 175036, 238238, 177159, 140309, 114479, 132944, 29720, 69275, 43972,
    106346, 107734, 8457, 198865, 35570, 93792, 29962, 43152, 206421, 47814, 8534, 184145, 114162,
    184176, 206036, 219848, 79688, 79385, 36552, 2295, 69729, 79402, 120502, 57750, 101353, 26625,
    129005, 45981, 21437, 177017, 188973, 220278, 44081, 87632, 45473, 172875, 266684, 189222,
    112042, 20644, 57760, 12033, 112065, 199593, 89290, 195717, 206297, 110034, 37700, 200791,
    195521, 86303, 50769, 4023, 34652, 120532, 4136, 156800, 72608, 41714, 190670, 218411, 170008,
    96918, 235547, 238511, 28905, 80258, 29944, 27439, 47922, 134817, 151649, 44351, 85994,
    145255, 190544, 233689, 86011, 111967, 48494, 231220, 49847, 48523, 19944, 1755, 32888, 9079,
    74725, 1918, 48738, 44181, 204706, 20089, 136451, 154747, 194930, 85915, 37078, 222435, 87704,
    211075, 121723, 92713, 111355, 200736, 113399, 102110, 69497, 258687, 122518, 201042, 98976,
    131989, 119867, 190298, 219303, 74139, 73813, 109732, 31670, 112987, 250190, 215158, 28745,
    198483, 42686, 128160, 75362, 2908, 57184, 136715, 28261, 200998, 77785, 80622, 140917, 37595,
    226551, 268648, 283739, 191203, 150825, 229364, 254900, 137253, 100354, 212977, 284687,
    160988, 137664, 291033, 287599, 91345, 282390, 282404, 205721, 217233, 146820, 51242, 246741,
    155968, 255560, 280754, 266974, 191606, 257632, 245085, 236277, 137871, 193790, 191688,
    185745, 153421, 15717, 258531, 104177, 169034, 234532, 165046, 158797, 227957, 52513, 253275,
    278507, 124805, 286691, 250832, 82997, 179357, 125205, 87290, 203083, 197121, 203232, 98073,
    237027, 245508, 217975, 159425, 267757, 264495, 284853, 95790, 215943]
private theorem eq26 : m15 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [76155, 35391, 35869, 70623, 53841, 27252, 7472, 87296, 106054, 29834, 74668, 183714, 70668,
    69579, 70984, 128692, 72100, 183, 18664, 78807, 48295, 169599, 105937, 183853, 1308, 194780,
    100679, 165174, 140742, 72689, 35414, 18827, 113483, 68842, 33310, 211371, 19713, 8210,
    192602, 254221, 73786, 113914, 168549, 55212, 192802, 48682, 20009, 25221, 55732, 212431,
    88553, 107856, 193668, 194060, 161845, 31732, 59158, 4502, 220636, 177726, 38378, 99409,
    47162, 73909, 107233, 236316, 158353, 185768, 171285, 40633, 17696]
private theorem eq27 : m26 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [33851, 76155, 35869, 24022, 7472, 74668, 190413, 106054, 183, 205221, 229656, 64784, 108079,
    69658, 100247, 18664, 70641, 85602, 69579, 169599, 18827, 8210, 106078, 121546, 79152, 206569,
    140675, 194060, 35414, 84966, 48295, 194029, 113715, 33310, 194780, 48446, 48457, 74060,
    192802, 189535, 21340, 132797, 25227, 195810, 20101, 79878, 107856, 200638, 211449, 165174,
    2661, 72603, 3539, 150777, 161845, 99127, 31732, 3706, 233070, 227437, 172298, 236253, 236316,
    171285]
private theorem eq28 : m26 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [76155, 35391, 35869, 70623, 164, 190413, 7446, 53841, 73576, 64058, 27252, 106054, 29834,
    163722, 74668, 108079, 64784, 24090, 31192, 128692, 72100, 200355, 183, 105937, 70641, 78807,
    220062, 206317, 47462, 34429, 1308, 106078, 74977, 34103, 100679, 9066, 79725, 140675, 18664,
    43638, 68842, 69579, 84966, 192602, 19097, 132562, 55212, 176745, 48682, 25227, 88553, 107856,
    113279, 193668, 37271, 21775, 194060, 161713, 49674, 142853, 31732, 3706, 181533, 135607,
    59158, 220636, 99409, 26984, 137707, 149929, 236253, 236316, 158353, 290954, 17696]
private theorem eq29 : m26 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33851, 76155, 63817, 24022, 24090, 7446, 214253, 74411, 53856, 73576, 27252, 31192, 163722,
    113648, 108079, 183, 43638, 43665, 112154, 72100, 70641, 176357, 190413, 69658, 106078,
    121544, 34103, 100247, 188992, 55212, 206569, 113792, 48682, 140675, 200638, 194029, 174888,
    176745, 21340, 9315, 195810, 184101, 9820, 84803, 88553, 12060, 75179, 177073, 2661, 132703,
    149929, 227437, 249333, 265097, 93537, 171285, 94242]
private theorem eq30 : m26 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [33851, 38, 26145, 63817, 24022, 105849, 71507, 105885, 29636, 182288, 190413, 7472, 74411,
    176196, 24356, 47379, 64172, 182400, 105815, 46485, 18847, 76492, 84613, 47462, 326, 106078,
    144284, 70641, 7873, 113537, 120570, 200267, 33229, 27411, 18692, 69658, 169459, 113648,
    113483, 585, 79008, 24286, 71148, 112154, 94641, 54797, 100247, 18889, 121546, 75037, 135196,
    189355, 31616, 108079, 113715, 27604, 64800, 27663, 209828, 84966, 106346, 199816, 194029,
    101003, 54671, 187506, 8909, 206421, 726, 169599, 864, 24236, 200203, 19166, 1395, 131797,
    28315, 206569, 113792, 21340, 166340, 206702, 109533, 230998, 120609, 140675, 109961, 110034,
    200791, 175036, 3477, 238238, 177159, 65412, 29944, 1211, 93821, 27439, 43972, 47922, 74699,
    109875, 134817, 35570, 203718, 8534, 79688, 48457, 19944, 1755, 120586, 145048, 45964, 176784,
    9079, 120502, 119128, 36717, 177017, 220278, 45473, 20066, 189120, 74478, 169982, 122518,
    156772, 113279, 200638, 86303, 50769, 177073, 109732, 250190, 2661, 58091, 21879, 218397,
    140309, 190670, 37455, 37935, 64454, 77029, 33636, 215730, 47814, 70836, 169628, 48549, 69729,
    32888, 41474, 27792, 74725, 211602, 45981, 188973, 87632, 195810, 20644, 79818, 37078, 56246,
    87704, 12060, 92713, 111355, 99823, 200736, 75179, 102095, 102110, 69497, 195717, 50177,
    155638, 86271, 66654, 89321, 119859, 190298, 31922, 120532, 112276, 21775, 122161, 72603,
    77650, 176949, 161845, 218411, 170008, 132703, 2908, 160005, 69927, 89668, 149929, 22720,
    88419, 176132, 205721, 146820, 246741, 153043, 155968, 236984, 280754, 233070, 227437, 172298,
    193790, 75849, 73224, 51914, 15739, 147548, 205023, 202481, 265436, 269686, 188435, 202655,
    29273, 124805, 120363, 292062, 138773, 255295, 186722, 82943, 276331, 283885, 33469, 284605,
    82997, 93537, 17227, 29480, 197121, 171285, 94242, 245508, 217975, 285531, 87090]
private theorem eq31 : m15 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [23857, 73576, 24160, 76757, 47485, 68816, 88327, 189711, 7638, 160560, 108193, 85606, 18827,
    7905, 204384, 64602, 189485, 200237, 93887, 114024, 198968, 204504, 2295, 3337, 24119, 132944,
    106152, 43215, 33310, 79152, 79234, 21437, 44081, 189222, 73813, 34652, 69275, 106355, 8210,
    24407, 69228, 194780, 88366, 48446, 132797, 55637, 195509, 129005, 1918, 48738, 44181, 136451,
    154747, 222435, 112065, 184517, 201042, 4136, 219824, 120069, 56518, 25655, 191606, 257632,
    258531, 6335, 52513, 42998, 286691, 264081, 237027, 159425]
private theorem eq32 : m31 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [76167, 7327, 24090, 47252, 43896, 7401, 24160, 200137, 85606, 93887, 274476, 53856, 139773,
    63971, 19361, 171427, 214253, 24553, 83779, 54918, 79234, 24519, 108117, 188269, 128538,
    200325, 189369, 1918, 131929, 184517, 99032, 119399, 69275, 106152, 113498, 43215, 8020,
    24407, 79152, 88366, 142568, 26646, 55808, 263834, 145192, 2538, 66779, 237998, 46651, 229268,
    249113, 134842, 104206, 186310, 42998, 236458, 147998, 221626, 264059, 182774]
private theorem eq33 : m31 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [24090, 47009, 190385, 100460, 73576, 47485, 88335, 189711, 7638, 74706, 68816, 160560, 163722,
    7905, 204384, 53856, 64084, 43665, 274476, 33171, 180251, 41593, 19361, 189485, 214253,
    204504, 200237, 2295, 132944, 151738, 106152, 19740, 54920, 69026, 55212, 71083, 189222,
    184101, 2538, 3337, 73813, 34652, 95976, 63971, 24119, 54301, 113496, 106355, 69228, 530,
    34103, 188269, 19662, 111967, 48956, 55637, 111131, 56090, 3185, 21437, 48738, 44181, 44081,
    154747, 9820, 199593, 34524, 201042, 209844, 50346, 66779, 74139, 120036, 215158, 4136,
    237998, 219824, 33329, 120069, 80258, 25655, 249204, 269217, 141220, 134842, 104206, 186310,
    16955, 286691, 117522, 98073]
private theorem eq34 : m31 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [76167, 18376, 7327, 24090, 42354, 47009, 78783, 29708, 73576, 47252, 88335, 43696, 41593,
    204384, 68816, 83671, 274476, 53856, 160560, 63971, 151738, 79234, 180251, 85602, 83779,
    171427, 214253, 24519, 139773, 24553, 19361, 528, 54920, 200325, 2538, 3337, 119399, 250142,
    95976, 108117, 106152, 113496, 43214, 1043, 188269, 48956, 119945, 56090, 21439, 154747, 9820,
    174934, 184517, 74139, 4136, 150777, 28725, 28745, 46651, 33329, 102435, 25655, 38949, 84397,
    51672, 249113, 134842, 104206, 186310, 236458, 147998, 160847, 16955, 83143]
private theorem eq35 : m31 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [33849, 76167, 26145, 31131, 23942, 7327, 24022, 35406, 18412, 182400, 33516, 83703, 176196,
    100439, 68890, 212309, 134776, 33861, 27411, 47462, 363, 190413, 100506, 85602, 18889, 18694,
    291, 46485, 139773, 74100, 144284, 7873, 47546, 151623, 109457, 119898, 200137, 31361, 222414,
    94635, 64280, 225965, 169469, 18903, 171427, 183808, 30789, 113648, 189369, 79234, 27466, 484,
    151038, 176514, 209830, 30580, 189355, 71646, 69658, 54676, 36262, 8482, 19361, 106346,
    126855, 274476, 211874, 128538, 156597, 47832, 151719, 176409, 48209, 199816, 134817, 113715,
    121934, 8909, 726, 134489, 46530, 149231, 181097, 112146, 29749, 70836, 64591, 36115, 144294,
    94659, 194029, 128734, 64943, 140097, 27604, 71134, 65392, 8438, 83779, 100896, 48097, 74699,
    106152, 961, 71805, 215464, 8419, 88851, 54955, 77029, 221990, 142138, 161528, 120502, 65620,
    113792, 112160, 48549, 10773, 36913, 230998, 189029, 128140, 45981, 49129, 32996, 79797, 9754,
    29875, 74464, 27914, 190695, 127075, 79688, 48457, 142796, 28368, 204420, 79707, 48974,
    120584, 132797, 260089, 128827, 168383, 79281, 206710, 211602, 108573, 256397, 9652, 36738,
    44225, 46056, 9771, 55808, 101430, 9464, 169599, 10726, 109406, 199032, 32888, 142568, 9267,
    106241, 151948, 212431, 79818, 131961, 154644, 184517, 159968, 100259, 44482, 96790, 261063,
    131988, 134255, 188310, 177058, 102833, 177073, 21730, 80127, 187591, 135984, 10336, 161687,
    144475, 164880, 77650, 80148, 66932, 102916, 21019, 190329, 172168, 247945, 140368, 67006,
    84113, 42923, 37941, 152376, 86159, 44326, 214912, 11756, 242836, 19913, 31239, 254446, 9260,
    33260, 37672, 49297, 194265, 114268, 190284, 99823, 75179, 11060, 11082, 86241, 44471, 11197,
    113279, 99032, 12244, 37771, 190298, 3398, 110048, 21701, 122282, 101710, 10333, 35674, 44262,
    136828, 101790, 129389, 282269, 212663, 150777, 176949, 102860, 132002, 102389, 133199,
    238647, 45903, 195733, 108678, 10441, 160011, 102435, 57295, 25436, 136638, 80554, 21950,
    71278, 25514, 141979, 136667, 173470, 219856, 226055, 129464, 66979, 203880, 12687, 222511,
    2928, 50491, 11665, 120127, 86128, 100279, 108397, 127951, 140882, 50549, 71055, 174934,
    160037, 96254, 12031, 87704, 200730, 232685, 84816, 102755, 190485, 102095, 66526, 211918,
    189252, 50177, 114780, 12958, 129186, 156772, 49520, 220313, 102304, 161845, 24813, 206819,
    211470, 58207, 45886, 93069, 189893, 90195, 11470, 57248, 113141, 66866, 96577, 177353, 80200,
    66097, 33359, 165574, 94482, 50897, 75712, 60482, 60503, 213082, 170751, 133473, 244956,
    111742, 111176, 81653, 231763, 283323, 278811, 171899, 202016, 269233, 5458, 29073, 130407,
    175582, 283101, 233070, 120188, 252130, 39211, 172298, 111775, 111786, 130504, 171773, 116208,
    270363, 161041, 208200, 5902, 147029, 137905, 202231, 126220, 15244, 70283, 73188, 217427,
    219413, 23026, 291018, 124189, 23055, 147098, 280851, 81914, 138019, 263062, 73224, 202257,
    185972, 147214, 275688, 153465, 283643, 249113, 153496, 15532, 29169, 67891, 234334, 167259,
    242179, 52059, 134842, 151271, 165313, 269648, 234363, 272448, 165338, 147591, 202481, 116771,
    265428, 52222, 239244, 283853, 165005, 283867, 249554, 34898, 280018, 82350, 202592, 124595,
    168344, 121320, 292079, 141352, 238359, 281449, 126405, 199749, 253901, 241781, 252676,
    258326, 128442, 42998, 147842, 271893, 272486, 180947, 16472, 62018, 198011, 239367, 124805,
    229477, 275353, 138522, 73387, 68235, 217786, 168120]
private theorem eq36c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1, 0)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [16715, 265307, 224975, 217838, 124975, 225000, 112714, 245337, 117304, 209102, 29370, 16937,
    202885, 242970, 156208, 82943, 150328, 258775, 62492, 283885, 221626, 243852, 151579, 243860,
    221687, 206233, 182188, 105186, 73424, 209198, 62673, 30188, 160329, 105261, 53071, 87963,
    62704, 182774, 76734, 236569, 91644, 29480, 35186, 292085, 283905, 171264, 253580, 225203,
    17339, 168875, 292102, 91787, 279381, 283938, 148693, 192442, 175430, 278592, 139314, 260598,
    148897, 230917, 228491, 203432, 255450, 83471, 187274, 139437, 163543, 63533, 203460, 17997,
    172518, 291199, 270647, 188186, 266110, 32749, 244071, 231264, 276142, 139641]
private theorem eq36c450 : m36c0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1,
  0) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -1, -2) (1, 1, 0)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [26142, 27160, 105815, 23905, 46796, 7401, 33176, 35929, 107773, 35959, 24174, 100515, 35897,
    35994, 7472, 134887, 83737, 27232, 108079, 43896, 95966, 29681, 18676, 24140, 200146, 108193,
    43837, 19398, 93887, 88821, 24286, 78428, 188552, 32854, 216538, 135123, 42426, 26383, 140006,
    27503, 88366, 43608, 29735, 108117, 7726, 585, 424, 19030, 161238, 64602, 84966, 69275, 43215,
    47600, 169404, 188709, 107796, 109875, 193630, 54918, 200325, 189173, 43587, 19835, 125828,
    33946, 70922, 257097, 24236, 180454, 27828, 1409, 19148, 164613, 131929, 24219, 27700, 64777,
    47922, 33310, 215730, 36061, 131880, 21340, 3271, 56187, 83817, 1360, 128049, 87352, 100935,
    100974, 8020, 214313, 100833, 100247, 101134, 48446, 140546, 166340, 1755, 176784, 9586,
    25212, 20066, 112241, 26797, 34488, 37193, 168015, 112276, 175036, 200861, 28725, 102340,
    10376, 67036, 227161, 98861, 31813, 58530, 10032, 127744, 20503, 26646, 21464, 96207, 188612,
    204706, 266684, 169982, 28001, 150500, 76372, 129157, 108314, 28542, 84073, 237101, 111402,
    154800, 58609, 122652, 102801, 119859, 2618, 72470, 235108, 45870, 72603, 33268, 237998,
    49708, 44629, 20949, 216727, 136144, 164260, 109836, 152144, 13123, 80701, 42707, 181328,
    21158, 225416, 27439, 1729, 49852, 10117, 48771, 20035, 195810, 87660, 56287, 122129, 163892,
    127115, 83867, 79878, 79922, 192698, 125882, 25296, 12128, 86271, 66654, 223514, 102777,
    50294, 225823, 119173, 89388, 56980, 21759, 41503, 72656, 99127, 24868, 21931, 72682, 57275,
    75379, 22030, 180652, 43264, 22135, 13099, 126091, 110899, 56497, 10571, 164648, 233232,
    177239, 56518, 45719, 265359, 146803, 213065, 266569, 246688, 231748, 214961, 202045, 171917,
    252398, 233543, 51528, 202168, 173880, 22833, 158284, 172377, 283144, 229268, 196542, 282627,
    103703, 84362, 245155, 213326, 283360, 39608, 249053, 6201, 143470, 15739, 73267, 6269,
    174209, 162780, 230283, 82323, 116820, 272985, 208653, 188435, 158707, 291968, 219199, 162878,
    138298, 162920, 288033, 111546, 29273, 208835, 73350, 258601, 237197, 269713, 43386, 141533,
    229204, 153772, 226617, 150108, 165861, 264059, 258392, 204375, 261789, 193541, 225107,
    148432, 199229, 213889, 209282, 256948, 98058, 214765, 217975, 93601, 179573, 279305, 243027,
    267889, 139245, 154348, 240044, 273380, 139510, 105537, 253991, 203534, 264538, 76449]
private theorem eq37 : m36 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -1, -4) (1, 1, 0) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [188523, 68795, 68818, 73530, 23857, 111628, 43554, 18350, 83671, 63867, 105915, 53917, 109444,
    127056, 205922, 190390, 113315, 78829, 36042, 106324, 18847, 183197, 74893, 18934, 69165,
    45440, 893, 19549, 8457, 24407, 466, 31444, 183932, 19816, 120570, 69579, 47986, 54301,
    211371, 200247, 199523, 26407, 74170, 27940, 181454, 140403, 27545, 1111, 111654, 85208, 8210,
    85731, 227049, 151700, 151053, 127516, 27792, 188975, 35565, 206628, 101989, 56761, 65907,
    12271, 250190, 101729, 25345, 233744, 42845, 133213, 1210, 1220, 48295, 45489, 79152, 64683,
    24749, 200485, 79735, 231414, 165433, 263834, 194442, 44462, 219290, 37754, 31906, 74140,
    102241, 3461, 3539, 46651, 220330, 90226, 90257, 169915, 12664, 223542, 133798, 145512,
    136275, 222953, 255089, 290550, 221290, 147244, 221341, 237609, 252437, 16404, 212153, 290060,
    288318, 105125, 162984, 174575, 222832, 17482, 218166, 40835, 179978, 187294, 273608]
private theorem eq38 : m37 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [188517, 7289, 35364, 68795, 42354, 18350, 83671, 105915, 182295, 127056, 85516, 190390, 78829,
    88047, 113315, 36042, 106324, 35970, 183197, 18847, 71565, 74411, 47405, 181454, 134900,
    142319, 193605, 35425, 19549, 113498, 466, 176375, 119908, 74170, 45440, 63971, 893, 1111,
    200247, 64800, 64830, 26407, 27652, 19127, 227049, 69165, 127516, 27940, 12271, 176219, 30298,
    133213, 24553, 27545, 1220, 100806, 8210, 100982, 128710, 212321, 151053, 65546, 48495, 27792,
    198236, 27985, 35565, 92596, 220296, 56761, 206522, 65907, 101729, 25345, 247412, 46669,
    21064, 199617, 223542, 142444, 1008, 34071, 24407, 45489, 94710, 206437, 200485, 66383,
    109652, 119953, 142530, 21475, 165433, 37029, 171981, 113239, 48826, 189503, 263834, 102035,
    189550, 154789, 28614, 37754, 102241, 212681, 36769, 46651, 11430, 169915, 133798, 222953,
    153043, 141235, 15355, 255600, 221341, 214685, 61874, 198662, 23345, 212153, 196968, 288318,
    273502, 289897, 291990, 82999, 162984, 273283, 228506, 281342, 273608]
private theorem eq39 : m37 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63817, 68795, 42354, 73530, 105849, 53856, 53917, 105915, 18633, 85516, 205922, 109444, 203658,
    85640, 113315, 88715, 326, 47379, 36042, 33653, 74411, 47405, 18847, 63971, 121826, 27643,
    252526, 189641, 183197, 43053, 74893, 228990, 142361, 64800, 181454, 120570, 29944, 200267,
    31444, 33229, 64683, 151045, 89218, 211371, 24407, 113537, 183839, 19127, 257375, 198966,
    120609, 37055, 101989, 107092, 24519, 232897, 24553, 27545, 19549, 1008, 43972, 199523, 26407,
    206437, 73756, 19792, 27792, 198236, 195584, 87625, 12060, 250190, 214352, 210929, 233744,
    109236, 125897, 133213, 893, 1220, 111654, 85208, 113498, 28315, 79152, 200485, 188349, 66381,
    10152, 36717, 188975, 220278, 113239, 80634, 263834, 194442, 111355, 122518, 145192, 252837,
    92980, 44448, 31906, 12271, 216591, 3461, 20858, 136520, 170008, 46651, 12592, 282451, 90257,
    189999, 197704, 215687, 142444, 21173, 217261, 67817, 290550, 276213, 291049, 193035, 25968,
    15915, 283023, 158768, 6592, 275763, 32379, 104821, 276331, 68362, 82997, 197033, 117716,
    245508, 255372, 226483, 187193, 179978, 228849, 262055, 95903]
private theorem eq40 : m37 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [7289, 63817, 68795, 42354, 29630, 105849, 83671, 63867, 43698, 78795, 182295, 53856, 53917,
    127056, 85516, 109444, 190390, 88047, 71682, 85640, 18847, 33653, 74411, 35970, 326, 27643,
    528, 108140, 134900, 106324, 47405, 88715, 181454, 43972, 18525, 43053, 63971, 19549, 200267,
    31444, 64800, 64830, 227049, 37053, 45440, 144391, 113498, 33229, 183839, 8844, 47379, 24519,
    176219, 120570, 24553, 64454, 113537, 26407, 206437, 73756, 8818, 73620, 69165, 195584, 92596,
    113239, 101630, 12060, 12271, 250190, 212681, 20858, 3588, 199617, 30298, 85208, 1331, 45489,
    66381, 127516, 109652, 119953, 198236, 165433, 28173, 206522, 161370, 12004, 102710, 181738,
    111355, 69497, 122518, 154789, 131624, 84859, 102241, 214352, 210929, 4147, 136520, 46651,
    28774, 33329, 177323, 197482, 233744, 155554, 72300, 78540, 142444, 21173, 30993, 107092,
    153043, 290550, 189666, 224639, 61874, 158768, 32379, 179092, 289897, 68362, 91424, 82997,
    182742, 150122, 98095, 255372, 228506, 94104, 262055]
private theorem eq41 : m37 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26142, 7289, 35364, 42354, 107645, 68816, 23905, 35929, 29630, 33176, 88047, 7401, 205230,
    83671, 53856, 35959, 127056, 45440, 47405, 74411, 35994, 47450, 134900, 83741, 190390, 181454,
    85516, 23986, 53997, 134887, 95966, 43896, 33653, 142319, 106324, 188552, 35425, 74041,
    200146, 108140, 24286, 19398, 63971, 69275, 1309, 88821, 26383, 64830, 8844, 43608, 193605,
    140006, 424, 71565, 71001, 183336, 47890, 107796, 36008, 176219, 19549, 151671, 26407, 69149,
    206437, 193389, 30298, 19835, 108117, 7726, 47600, 64800, 188709, 106191, 229708, 200325,
    43587, 64191, 24236, 193630, 19441, 69165, 19063, 24975, 109875, 27828, 34071, 25075, 45489,
    27384, 36061, 257097, 205996, 37053, 92596, 220296, 106223, 135235, 113498, 33310, 100833,
    36654, 10051, 188807, 127516, 109652, 20503, 119953, 2411, 198236, 56187, 254460, 131929,
    37029, 113239, 56761, 20247, 92561, 189861, 24553, 27439, 33946, 73616, 65546, 48495, 9574,
    168278, 142530, 88952, 48734, 204706, 266674, 171981, 161370, 48826, 34554, 86095, 131624,
    122652, 12271, 101729, 114815, 200861, 28725, 94919, 210929, 136512, 50852, 46669, 199617,
    181374, 13072, 78540, 181328, 1262, 1331, 43946, 94710, 76581, 101134, 128609, 109158, 155515,
    166340, 1755, 66383, 48583, 10117, 156648, 190590, 56219, 165433, 109973, 122129, 150487,
    238553, 181738, 150500, 112088, 69497, 49497, 69509, 25296, 108314, 56341, 189550, 154789,
    154800, 28614, 145372, 84859, 99044, 173492, 102241, 145702, 72601, 237998, 49708, 212681,
    177161, 10376, 36769, 46651, 11430, 126037, 99127, 145839, 21931, 228926, 34364, 177323,
    22030, 155554, 133798, 152144, 21140, 72300, 231592, 146803, 291456, 283144, 141235, 61049,
    116262, 128333, 15327, 282627, 103873, 175740, 221341, 186065, 15739, 182702, 82323, 258938,
    214685, 130923, 116820, 238328, 222780, 82422, 252801, 230362, 158768, 138298, 34940, 193502,
    104711, 258601, 212153, 273502, 289897, 131221, 141533, 167562, 52727, 7233, 117429, 291990,
    105201, 29414, 82999, 150122, 193541, 53118, 261798, 148432, 163083, 234890, 154264, 217975,
    279305, 151018, 139245, 17882, 228506, 92157, 253759, 291320, 112777, 32735]
private theorem eq42 : m36 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -3, -4) (1, 1, 0) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [188517, 105815, 134941, 18350, 18676, 47018, 24140, 7472, 35897, 466, 8009, 181461, 35970,
    108193, 107709, 142150, 585, 151053, 41324, 47708, 169404, 105992, 19030, 227049, 152187,
    1360, 1111, 100692, 47753, 27792, 9586, 145090, 164613, 96207, 83817, 72409, 119859, 37836,
    136144, 21064, 84966, 220017, 200247, 48446, 21340, 205278, 27940, 189940, 48771, 176629,
    263834, 102075, 145196, 262756, 37193, 58609, 251111, 50294, 37754, 80414, 200640, 25345,
    175036, 24874, 43264, 25588, 12664, 67036, 126091, 142444, 75707, 246688, 291293, 251463,
    173940, 188865, 256743, 39608, 186091, 6269, 52258, 182061, 230349, 160810, 162920, 189059,
    196968, 43386, 193124, 165861, 162984, 93601, 273283, 83638]
private theorem eq43 : m42 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [78329, 188517, 47267, 18350, 18676, 180225, 47018, 78795, 92658, 8009, 69563, 466, 166023,
    187493, 100656, 181461, 78783, 35970, 108193, 77100, 1294, 107709, 190250, 65039, 151053,
    41324, 26552, 142150, 1111, 100604, 180410, 223098, 19030, 113623, 227049, 252527, 200522,
    27792, 96207, 37836, 44710, 24983, 84966, 259998, 24484, 192775, 49793, 134374, 205278,
    163873, 205375, 189940, 164613, 113250, 86192, 102075, 88190, 145196, 44403, 50294, 37754,
    80414, 24874, 57184, 154823, 26930, 43264, 41798, 21064, 12664, 41562, 126102, 95422, 291293,
    251463, 198582, 188865, 256743, 27066, 280007, 160810, 126421, 189059, 273080, 285610, 274965,
    225764, 291215, 83638]
private theorem eq44 : m42 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [63817, 210830, 105815, 27232, 107773, 41277, 41299, 78795, 111636, 7472, 24140, 18676, 35970,
    528, 134425, 41320, 18847, 47708, 223098, 19030, 92625, 48881, 140403, 1360, 204403, 84966,
    144391, 70922, 200267, 100649, 227049, 8818, 9586, 83817, 12060, 50710, 20858, 3588, 136144,
    24519, 120570, 85208, 43214, 49793, 133758, 48446, 21340, 96207, 125882, 122518, 200764,
    200780, 58609, 50294, 2618, 72470, 20142, 175036, 72194, 12385, 4147, 42648, 30518, 33329,
    72682, 216727, 102910, 43264, 197482, 98861, 126091, 101906, 107092, 246688, 251463, 173940,
    290550, 245155, 39608, 272985, 104733, 269713, 43386, 193124, 133101, 213769, 197033, 262388,
    17247, 93601, 203505]
private theorem eq45 : m42 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63817, 210830, 47267, 78329, 180207, 41277, 78795, 47018, 111636, 100656, 24140, 92658, 7472,
    69563, 181461, 78783, 1360, 77100, 92625, 41324, 18847, 108193, 26552, 48881, 144378, 204403,
    134238, 144391, 215074, 528, 200267, 223098, 183894, 8818, 200522, 1852, 184112, 44710,
    102910, 140403, 24983, 84966, 69087, 1344, 54671, 24484, 49793, 133758, 21340, 163873, 2318,
    9586, 113250, 152282, 86192, 125882, 262756, 30027, 238223, 50296, 12385, 4147, 3588, 30518,
    33329, 72682, 170049, 220342, 197482, 98861, 126091, 225388, 107092, 231834, 290550, 280007,
    160810, 104733, 43386, 193124, 133101, 213769, 285278, 197033, 263207, 17247, 225764, 291215,
    203505, 83638]
private theorem eq46 : m42 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [18376, 26142, 63817, 27160, 42354, 68795, 23919, 47252, 105815, 35929, 105849, 53856, 214253,
    88047, 326, 53917, 47405, 78795, 74411, 27240, 18676, 63971, 43053, 88715, 43837, 83737,
    18633, 7472, 43696, 108079, 109444, 134887, 85640, 29681, 19398, 85516, 33636, 24286, 127021,
    78420, 252526, 76492, 42426, 71507, 71682, 139781, 33653, 8997, 107773, 203658, 64557, 54422,
    216538, 33229, 206437, 79008, 74893, 47922, 144391, 70922, 528, 111889, 193630, 88821, 108140,
    135196, 120570, 200203, 43972, 109875, 1409, 113541, 200267, 64800, 200325, 47379, 18847,
    24140, 84966, 125828, 43214, 1395, 183839, 18525, 24519, 24553, 19835, 27545, 26407, 203718,
    73756, 9586, 83817, 232897, 1211, 168491, 111654, 85208, 100974, 1258, 131797, 21340, 87596,
    66381, 176784, 195584, 84012, 169982, 252837, 122161, 210929, 31813, 41593, 64724, 24236,
    27439, 113498, 215730, 150268, 188793, 133758, 119945, 74725, 198236, 9708, 20035, 48788,
    113239, 89134, 101630, 184114, 84071, 2538, 86271, 119859, 72470, 235108, 228616, 250190,
    3461, 72194, 237998, 214352, 119399, 28725, 28745, 10376, 4147, 72710, 75379, 282451, 164260,
    189999, 233744, 67036, 109836, 233232, 107092, 64454, 72145, 169418, 227097, 69729, 109652,
    119128, 161403, 176629, 113859, 145603, 12060, 111355, 120890, 195717, 56341, 122518, 237101,
    66654, 65907, 200638, 210677, 50769, 114598, 168015, 89388, 182531, 45870, 211986, 92775,
    31922, 175036, 72603, 33268, 250142, 3588, 170008, 132703, 46651, 28774, 33329, 72682, 12592,
    22026, 180652, 212016, 197482, 98861, 71309, 215687, 10571, 164648, 3860, 119763, 58530,
    21169, 95414, 199879, 217261, 38949, 175182, 153043, 5417, 236984, 51528, 266253, 187788,
    283339, 193790, 290550, 276213, 84362, 75849, 188889, 39608, 23129, 249053, 143470, 51914,
    15739, 82289, 205023, 15915, 73265, 104206, 230283, 15993, 247017, 61864, 187969, 186310,
    6592, 243739, 275763, 32379, 162920, 245254, 39968, 196854, 202655, 29290, 104733, 236458,
    147998, 226662, 126978, 110603, 269713, 43386, 141533, 245281, 255295, 226617, 276331, 209146,
    52826, 68362, 179413, 275912, 192309, 163151, 197121, 53307, 148612, 245508, 217975, 255372,
    192429, 23690, 179978, 273380, 94104, 228849, 53519, 262055, 262335, 98599, 108048]
private theorem eq47 : m36 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [142113, 7401, 85126, 43896, 24090, 105915, 205922, 29636, 70641, 585, 169404, 93887, 27663,
    107796, 35897, 113315, 193382, 43608, 108117, 7726, 31444, 29735, 47993, 93821, 71148, 19030,
    142361, 54671, 200861, 227161, 36042, 19166, 101003, 206702, 189939, 36717, 177017, 131929,
    120609, 37093, 154800, 3477, 136144, 99278, 64777, 128049, 87352, 211371, 45469, 32854, 47600,
    257097, 76286, 100833, 222865, 200485, 166340, 55994, 25212, 56187, 176853, 37078, 34488,
    87660, 88546, 194442, 223514, 225823, 102210, 267943, 20824, 218397, 190670, 247526, 89668,
    270258, 125897, 56518, 225416, 213065, 5251, 5326, 229268, 258136, 25968, 202479, 6248,
    174209, 82323, 6391, 29273, 138751, 31301, 287579, 204375, 261789, 125323, 226483, 139245,
    139358]
private theorem eq48 : m47 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [7289, 29630, 33176, 83671, 7401, 35994, 43896, 68816, 85555, 140006, 134900, 424, 43608,
    108117, 7726, 19030, 64830, 29735, 1043, 200240, 47657, 47890, 107796, 73620, 69165, 206603,
    131929, 200861, 74041, 128049, 87352, 100649, 100833, 28140, 56187, 184089, 92596, 212681,
    136144, 199617, 69275, 76589, 47600, 257097, 54918, 134369, 166340, 10117, 135524, 119953,
    10830, 28173, 206522, 161370, 57852, 12984, 12271, 2618, 20142, 12385, 49708, 177323, 133719,
    155554, 78540, 56518, 213065, 231748, 229268, 265011, 202479, 174209, 116820, 158768, 275807,
    179092, 29273, 208835, 239335, 144219, 289897, 138751, 139245, 139358, 228506]
private theorem eq49 : m47 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 24 m49 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [38, 35866, 214876, 35391, 43555, 142113, 68816, 78783, 182288, 47009, 24090, 63909, 105915,
    205922, 585, 29636, 64830, 27663, 70641, 31444, 169404, 35897, 193382, 108117, 71148, 100649,
    75037, 180251, 160560, 47993, 19166, 1453, 101003, 54671, 121966, 175003, 189939, 36717,
    177017, 120609, 184089, 66779, 20824, 218397, 95976, 31397, 128049, 1043, 35570, 46779,
    257097, 222865, 200485, 48956, 19944, 55998, 28116, 1852, 21439, 176853, 9315, 194442, 92713,
    12984, 99044, 173492, 267943, 3477, 21879, 89668, 207064, 99278, 244960, 196528, 185769,
    25968, 174209, 6391, 275807, 29273, 287579, 213981, 243011, 214862, 246432]
private theorem eq50 : m47 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [7289, 180207, 35866, 35391, 142113, 7401, 68816, 18799, 304, 140006, 63909, 134900, 127189,
    83671, 29636, 70641, 111636, 180251, 24090, 44103, 76589, 47993, 1043, 1453, 200240, 100649,
    195442, 200086, 64830, 177017, 184089, 78783, 74041, 93821, 71148, 19166, 47972, 101003,
    54671, 231031, 1852, 189939, 36717, 206603, 131929, 66779, 199617, 160560, 31397, 69275,
    54583, 205655, 108171, 134369, 55998, 10098, 10117, 135524, 28140, 56187, 9315, 92596, 206522,
    88546, 12984, 154800, 152120, 34653, 200861, 218397, 89668, 109819, 133719, 210043, 41580,
    144190, 207064, 78540, 56518, 99278, 231748, 229268, 185769, 265011, 281242, 6391, 275807,
    239335, 144219, 138751, 285278, 139245, 228506, 112777]
private theorem eq51 : m47 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [210830, 7289, 35364, 63817, 180207, 107645, 68816, 42354, 23919, 105815, 29630, 35929, 7401,
    88047, 107773, 53856, 96077, 7494, 27240, 78795, 83671, 74411, 41277, 85516, 63971, 282,
    108079, 83741, 71507, 45440, 47405, 134900, 7472, 100472, 18847, 24140, 134887, 64343, 74041,
    106324, 111636, 54037, 193605, 188552, 134425, 200146, 88821, 223098, 108140, 100649, 140006,
    424, 26383, 64830, 139866, 43608, 64191, 69275, 1043, 26407, 106191, 161238, 181454, 176219,
    109875, 33636, 76589, 7726, 71565, 64800, 200325, 8818, 92625, 106315, 144391, 528, 73620,
    69165, 204403, 85208, 113541, 54671, 100833, 48881, 195692, 56187, 131929, 24519, 140403,
    1360, 84966, 24653, 64454, 113498, 43214, 1258, 206437, 36654, 10117, 127516, 9586, 1852,
    109515, 254460, 37053, 101630, 106436, 102910, 106223, 92561, 24553, 24575, 1309, 1331, 27384,
    200267, 73601, 49793, 133758, 21340, 231031, 55998, 112031, 109652, 198236, 184089, 161403,
    35520, 48734, 204706, 37029, 48788, 161370, 169982, 274625, 150487, 12060, 66638, 238223,
    102156, 95115, 3588, 132703, 46651, 26959, 133719, 199617, 29920, 80701, 233232, 225384,
    78540, 27545, 118429, 43946, 192775, 188793, 227097, 101174, 188349, 156648, 149415, 88952,
    84012, 9315, 107754, 184110, 92596, 113239, 9820, 37093, 109973, 152282, 88546, 205799, 69497,
    215490, 125882, 108314, 57852, 56341, 189550, 200764, 50710, 200780, 80003, 30027, 223514,
    31656, 12984, 65907, 50296, 200638, 152120, 168015, 84859, 145702, 72194, 12385, 72601, 10376,
    210929, 20858, 4147, 42648, 110067, 30518, 33329, 72682, 177323, 170049, 72710, 37492, 197482,
    98861, 71309, 21100, 46986, 126091, 21140, 101906, 56518, 58530, 107092, 87373, 153043,
    204900, 5417, 156009, 236984, 231834, 51528, 229268, 116262, 39316, 283484, 227579, 78636,
    290550, 103851, 224639, 175740, 186065, 15739, 104206, 178911, 130923, 221494, 127649, 213533,
    61804, 252801, 158768, 104733, 144219, 155257, 141533, 121518, 193124, 133101, 276331, 213769,
    7233, 285278, 82997, 230678, 53118, 263207, 62822, 148440, 17247, 192309, 255634, 139245,
    276247, 17882, 228506, 203505, 112777, 95903, 262719]
private theorem eq52 : m36 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [18376, 26142, 33176, 35959, 127056, 43896, 214253, 41299, 70922, 47450, 108117, 1344, 18633,
    120570, 142319, 92668, 24286, 111650, 193630, 151671, 119953, 35994, 24236, 27439, 34071,
    36061, 134352, 33900, 101134, 65546, 83817, 35425, 19835, 19549, 215730, 47600, 166340,
    195584, 255666, 165433, 122518, 34554, 95096, 237101, 154789, 131624, 72470, 101729, 175036,
    102380, 46669, 133798, 152144, 72300, 175182, 283144, 6606, 290277, 258601, 269713, 43386,
    167562, 52727, 202938, 193541, 98599]
private theorem eq53 : m52 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [78329, 26142, 35959, 127056, 205230, 33176, 43896, 190390, 18799, 41324, 180274, 35994, 36008,
    47450, 7618, 92658, 24286, 151671, 142113, 69563, 142319, 24236, 26552, 193389, 7645, 19835,
    108117, 19549, 34071, 210559, 193630, 183894, 205996, 24484, 65546, 200522, 2318, 119953,
    83817, 184112, 35425, 24975, 1344, 94710, 199265, 695, 66357, 155515, 166340, 238200, 163873,
    165433, 113260, 181738, 154789, 72470, 101729, 50852, 220342, 152144, 13072, 72300, 38915,
    283144, 61049, 280007, 193502, 43386, 167566, 291990, 225764, 291320]
private theorem eq54 : m52 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [35866, 18376, 47252, 26142, 18799, 180274, 200203, 135196, 142113, 214253, 29636, 76492, 1344,
    127189, 70922, 33229, 120570, 92668, 31397, 44103, 111650, 33900, 195442, 100852, 181576,
    119953, 189939, 53917, 203658, 109444, 26237, 24286, 27439, 47972, 134352, 193630, 8997,
    73756, 134369, 83817, 250190, 41299, 85640, 78420, 10098, 195584, 255666, 122518, 154800,
    31913, 175036, 102380, 210043, 41580, 207064, 15915, 6606, 165361, 258601, 43386, 167566,
    52727, 226617, 202938, 179952, 262335, 98599]
private theorem eq55 : m52 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [35866, 78329, 18376, 47252, 18799, 142319, 142113, 41320, 180274, 7618, 183894, 47450, 69563,
    151671, 108084, 92668, 26552, 44103, 1344, 127189, 195442, 181576, 53919, 35994, 193389,
    26237, 28060, 111650, 34071, 134352, 199265, 65546, 134369, 119953, 189939, 83817, 214253,
    19524, 182417, 19549, 164803, 30543, 47972, 66357, 101143, 187567, 2318, 102380, 57412, 72300,
    60531, 61245, 15375, 280007, 16124, 6606, 165361, 167566, 202938, 291320, 98599]
private theorem eq56 : m52 ||| fastAccum 6555 maskTab 15 pool (2, 5, 5) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R05.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,1,-2) (1,1,0) R05.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq1
    sp1
private theorem done3 : Certified 19 23 dirs19 dirs23 (2,5,5) (3,-1,-4) (1,1,0) R05.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (2,5,5) (3,-3,-4) (1,1,0) R05.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done6 : Certified 19 23 dirs19 dirs23 (2,5,5) (3,-1,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (2,5,5) (3,-3,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,-1,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,-3,-8) (1,1,0) R05.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done5 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,-1,-4) (1,1,0) R05.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 19 23 dirs19 dirs23 (2,5,5) (3,-5,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (2,5,5) (3,-7,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,-5,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,-7,-8) (1,1,0) R05.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done10 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,-3,-4) (1,1,0) R05.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 19 23 dirs19 dirs23 (2,5,5) (1,-1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,7,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,5,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,7,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,5,-8) (1,1,0) R05.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,3,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,3,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,1,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,3,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,1,-8) (1,1,0) R05.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,1,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 23 dirs19 dirs23 (2,5,5) (-5,7,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (2,5,5) (-5,5,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (2,5,5) (-7,7,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (2,5,5) (-7,5,-8) (1,1,0) R05.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,3,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 23 dirs19 dirs23 (2,5,5) (-5,3,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (2,5,5) (-5,1,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (2,5,5) (-7,3,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (2,5,5) (-7,1,-8) (1,1,0) R05.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,1,-4) (1,1,0) R05.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,-1,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,-3,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,-1,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,-3,-8) (1,1,0) R05.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,-1,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,-5,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,-7,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,-5,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,-7,-8) (1,1,0) R05.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,-3,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 23 dirs19 dirs23 (2,5,5) (-5,-1,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 23 dirs19 dirs23 (2,5,5) (-5,-3,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 23 dirs19 dirs23 (2,5,5) (-7,-1,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (2,5,5) (-7,-3,-8) (1,1,0) R05.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,-1,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 23 dirs19 dirs23 (2,5,5) (-5,-5,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 23 dirs19 dirs23 (2,5,5) (-5,-7,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (2,5,5) (-7,-5,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (2,5,5) (-7,-7,-8) (1,1,0) R05.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 23 dirs19 dirs23 (2,5,5) (-3,-3,-4) (1,1,0) R05.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 23 dirs19 dirs23 (2,5,5) (-1,-1,-2) (1,1,0) R05.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 23 dirs19 dirs23 (2,5,5) (0,0,-1) (1,1,0) R05.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 19 23 dirs19 dirs23 (2,5,5) (0,0,-1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo5.R05.NegZ
