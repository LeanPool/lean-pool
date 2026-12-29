/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R03Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R03.NegY
/-- Packed bitset 0 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask0 : Nat := sunMask% [
  "b333bf377f33f73733333b3333bf33777777ffffff3b7b333f33f3fffffff7f7777333b733337fbbbbbfff",
  "ffff3f333bffffffbbbbbbff77775f5f55ffd5557f7d55fff7777f5f55dffddd7f55557fd555fffffffff5",
  "75ff55d55f5d5fdfddfdffffff5fd555ff555f5f55559f11f1ff5ff1ff35f1ff59f19f99fbffddfd9f99f9",
  "3f11f13f11f5fffffffff5ff7f11f51f51ff9f99fdffffffbff1f1ff15f19f99f9d5f5555dfff5f5ff55ff",
  "ffff7ff777ddfdddfdfdfdg19/5f55555f5d575f55fdffdddffffff55f555fdf55577f777b33f33f15f11f",
  "31511b11911f19113ffffff9999d9b19151f37b33fffffff7f777d9999d91115ffb9d99ffffff991131f95",
  "1f1919d11f15111115f11f15d19ffffff11df1155555599d9f9315111f3f111fffffff5f5755151959fd99",
  "g13/99ff99fd511119d11999999d115f11f1551131fd115f91115555759999b93111f931111ffffffff5f5",
  "d57333b731313f999999ffffff555555f91199195111f33333bbfffbf337b33f3f3333b33377f777bbbbbb",
  "333337333373g14/bbbf333b3g13/373373fb333377777g217/bf1111135f11f157193919111193117fff7",
  "7999f99b11511319111fffffff5f5555f919511111fff9999fffffff1f191f91f111f1111913111115f13f",
  "1151331391175d555dddddf9ff9993111113919f1fffffff5f55fd999bd11119f999999ffffff311111f91",
  "111555555f7df5d577f5df75ffdffdfdf57df5d777f7fdfdfdf77df5f7f5f5dg18/57ff5fdfdfdg15/5f5d",
  "ffdfddf35311f35f13f37733f1f933f3f111f55555f9f999f1d911f15511fffffff5fd5df1d195f1511ff9",
  "d99dfffffff15f11f9d111f15111911ff1b15ff1f55ff5b19ff191bff1dd5ff5999ffdb11ff1f5fff5ffff",
  "fff5fff5d11ff5911fff999ff9ffffffd5dff5fd1ff1911ff1d7ffdf775ffff7555f775f5f57ff5f7f555f",
  "ffdddffffffff755fffffffff7ff5f5755dff7777fdfdddfffffff57575fff5f5f575f5fd5575d555f5df5",
  "d55d755d5d7fff7f5f555fdddddd7d5f7d75555dfffffff5ff5d5555ddffffffddddddfffffffdddddfd55",
  "5d55557d953913fffffff91d1331f913519913f5df57f999bb319933g18/d3199719191f9999fbffffff99",
  "999ff9191b11391795f11995ff19ffffff35f9195fff5f55ff5d9dfd9935f5f935f1f9g12/55f19d5df55f",
  "9df99bffffff95f139fdf119fdf999d1113fd15f3ff5f53ff999bfd999ffd5557fd999bff91f3ff1117fff",
  "fffff5f57fd111bfd11b3fd9d9bfffffffd55d7ffb33fff1113f9f53191f5ff5ff57113f5b115fd7557f77",
  "779fdb993f57153f5311g10/557f73b71f531g13/9fff99ff5f551f5711ff55fdff5f9bff1599ff3fbbffd",
  "5fdff55ddffbbbbff33bbff1599fffffffff5ddff19ddff119fff99f9ffffffff5199fffffffff1bdd55f5",
  "75f5f57f5fd57757f5f75dddff55d57fdffdff55d57755d57fffffff5fdf7dd5dd7555d5fdddfdg19/5f5d",
  "57g108/d75ff5dddffdf197f3ffffffd191f175f5f5d9d9f97111f17131f1fffffff5fdf5ffffff5111ffd",
  "999f9ffffff5519f1f99bf9511ff1911513d9df99f5351171191ff1911f555555999f9f311591311111fff",
  "ffffdfddd51f995d9999f99f9b9fffffff11111f99511f11111f11f5ff17f51ff1551fffffff19171f755f",
  "5fb9fd9f5d555f11551fffffff5f5f5f999ddf3337g14/33373fd5555f11151g108/939f119b5ff1f1fd11",
  "b15995919911d55d5599ddb9b99f99b15911fffffff5ff55d9f9bd99999f999f99ffffff911913f9191191",
  "5d15951d11fffffff53511b51d1115951977f7779d9d993ff511g13/7f777551f9d37373f9d9df9g13/d15",
  "1115151f"]

/-- Packed bitset 1 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask1 : Nat := sunMask% [
  "b3333f337f33f33733333b3333bf33777777ffffff3333333f33f3fffffff7f7777333b733337fbbbbbfff",
  "ffff3f3333ffffffbbbbbbff77775f5f55ff55557f7d55fff7777f5f55dffddd7f55557f5555fffffffff5",
  "75ff55d55f555fdfddfdffffff5f5555ff555f5f55559f11f1ff5ff1ff35f1ff19f19f99fbffddfd9f99f9",
  "3f11f13f11f5fffffffff5ff7f11f51f11ff9f99fdffffff3ff1f1ff15f19f99f9d5f55555fff5f5ff55ff",
  "ffff77f777ddfdddfdfdfdg19/5f55555f5d575f55fdffdddffffff55f555fdf55577f777b33f33f15f11f",
  "31511b11911f19113ffffff9999d9b11151b33333fffffff7f777d9999d91115ffb9999ffffff911131f91",
  "1f1911511f15111115f11f15511ffffff11df1155555599d9f9315111f3f111fffffff5f5755151959fd99",
  "g13/99ff99f9511111511199999d115f11f1151131f9111f91115555759999b93111f131111ffffffff5f5",
  "557333b731313f999999ffffff555555f91111111111f33333bbfffbf337333f3f3333b33377f777bbbbbb",
  "333337333373g14/bbbf33333g13/333373fb333377777g217/bf1111135f11f1171131191111931177ff7",
  "7999f99311111311111fffffff5f5555f119511111fff9999fffffff1f111f91f111f1111913111115f13f",
  "1151331391175d555dddddf9ff9993111113111f1fffffff5f55fd999bd11111f999999ffffff311111f91",
  "111555555f75f5d577f5df75ffdffdfdf57df5d777f7fdfdfdf775f5f7f5f5dg18/57ff5fdfdfdg15/5f5d",
  "ffdfddf35311f35f13f37733f1f933f3f111f55555f9f999f15111f15111fffffff5f555f15195f1511ff9",
  "d99dfffffff15f11f95111f15111911ff1b15ff1f55ff5b11ff191bff1d55ff5999ffdb11ff1f5fff5ffff",
  "fff5fff5d11ff5911fff999ff9ffffffd55ff5f91ff1911ff1d7ff5f775ffff7555f775f5f57ff5f77555f",
  "ffdddffffffff7557ffffffff7ff5f5755dff7777fdfdddfffffff57575fff5f5f575f5fd5575d555f5df5",
  "555d755d5d77ff7f5f555fdddddd755f7d75555dfffffff5ff5d5555ddffffffddddddfffffffdddddfd55",
  "5d55557d913913fffffff11d1331f913119913f55f57f999bb311933g18/53199711191f9999fbffffff99",
  "999ff9191311391795f11915ff19ffffff35f9195fff5f55ff5d9df99935f1f935f1f9g12/55f19d55f55f",
  "9df99bffffff15f139fdf119fdf999d1113fd15f3ff1f53ff999bfd999ffd5557fd999bff11f3ff1117fff",
  "fffff5f57fd111bfd1133fd999bfffffffd5557ffb337ff1113f9f53111f5ff5ff57113f5b115fd7557f77",
  "779fdb993f53153f5311g10/557f73b71f531g13/9fff99ff5f551f5711ff55fdff5f9bff1599ff3bbbffd",
  "5fdff55ddffbbbbff33bbff1199fffffffff5ddff11ddff119fff99f9ffffffff1199fffffffff1bdd55f5",
  "75f5f57f5fd57757f5f75dd57f55d57fdffdf755d57755d57fffffff5fdf7555dd7555d5fdddfdg19/5f5d",
  "57g108/d75ff5dddffdf117f3ffffff5191f175f5f5d999f97111f17131f1fffffff5f5f5ffffff5111ffd",
  "999f9ffffff5111f1f99bf9511ff191111399df99f1351131191ff1911f555555999f9f311111311111fff",
  "ffffdfddd51f19599999f99f9b9fffffff11111f91511f11111f11f5ff17f51ff1551fffffff19171f755f",
  "5fb9fd9f55555f11151fffffff5f5f5f999ddf3337g14/33373fd5555f11151g108/931f11935ff1f1fd11",
  "b11915919911d55d559999b9b99f99b11911fffffff5ff55d1f9b599999f999f99ffffff911913f9191191",
  "1d15951511fffffff53511351d1115951177f7779d9d993ff511g13/7f777551f9537373f9d9df9g13/d15",
  "1115151f"]

/-- Packed bitset 2 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask2 : Nat := sunMask% [
  "bfbfbfbfffbbffffbbffffffbbbffbg12/bbffbg20/bbbbfbbfbfffbfbbfffffffbfbbg20/dffffdffffff",
  "fffdfdg23/dg15/dfdfffffddg17/dffdg122/ddfdffdffffdg19/dffddfdfffdg21/dddddffddfdfddfff",
  "ffddfffffffffdddfdffdg116/9f9f9fbfffbfbfffbfffffff9ffd9fdffddddg13/bfbfffffffffdfdd9ff",
  "dfbffbg21/dg10/9bbdfd9bfffffffffdbbfdf9ffb9f9dffdfdfffffdffb9f9bbbbg11/dfdfbbbffbbffff",
  "fffbfbffffffdffdffffbbfbfffffffbbfbbfbfffbfbbffbbfbfbbbfbbbbg12/bbbfffbfbbg16/bbbfbbfb",
  "bg20/bbbbg331/99b9ffbffffffdbg10/dffffddfdffffffffb9bbg15/dfdffd9bbffb9f9fffffdg11/dff",
  "fdg15/dg30/dg179/d9fffdbbfff9fdfffdb9fffbbbfffbffffffddfffdbdfff9g13/dffffd9fffdf9ffff",
  "d9fff9g13/dg10/dg15/dfffffffdfffdfffffdg31/dfffdfffffffdg30/dfffddffffdfffffdfdfffdg12",
  "/ddfffdfdfffdg13/dfffdddfffdg11/dg11/dfdg10/9ff9fbffffffffbf9fbffbfbdfbf9bg12/bfbbbg19",
  "/dfbb9f9ff99fdffbfbffffff9fb99fffbbfbfffffffffbbb9fff99ffffffbdf9f9fffffffdffdddffffdf",
  "fffffbffbfbg12/dffb9dfffdfffffbbbfffffffff9bffdfbdbg120/9ffffdffff99ffffb9g12/dffffdff",
  "fffdffffbbg10/ddffffbf9fffdg23/dg10/dfdffffdfffbf99ffffbbfffdfdfffdddfffffffffbbbg17/d",
  "ffbbddfff99g16/9fbg12/ddffffdfffdfffffdg11/dffffffffdffdffffdg15/dffffffffdfddfddfffff",
  "dg144/dfbbffbffffffffb9f9fdfdfdfffffffdfdfdfbfbfffffffffdfdfdfffffff9f9fffff9f9fffffff",
  "fb9f9f9bbfbffffffffbdbffffff9ffffb9ffb9ffffb9bffffdfdg10/b9ffbbbbfffffffffdfdfffbfffff",
  "fbffff9b9ffffffffbfb9ffbfbg14/bffdbffbfdg10/df9g10/ddg19/dfdfdffbfdffbg17/bfffbfdffdg1",
  "20/bfffff9fffff9fff9fffff9fdfffdfdfdfffdfdfffffffbfbfffffffdfffdfdfffdfff9fffdfffdffff",
  "fffff9fbfdfbfbffffffbfbdf9ffffffffbfb9bfbdb9ffbfb9g11/dbfffbg19/dfffbdbfffbg21/bfbbfff",
  "fff"]

/-- Packed bitset 3 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask3 : Nat := sunMask% [
  "g119/dg35/dg15/dfdg27/dg122/dffdffdffffdg22/ddfffffdg21/dddfffffdfdffdg16/dddg123/dfdg",
  "57/dfdfdg46/9g20/dfdfffdfdffffffffb9fdg15/dfdffbbffbg26/bg440/9ffdffbg23/dffdg29/dffff",
  "ffffbg40/dg30/dg184/dbbfff9fffffdg19/dfffdfffffdg13/dfffff9fffdg60/dfffdg85/dffffdg24/",
  "ddfffdg25/dfffdg23/dg12/9ff9fbffffffffbg11/bffbg14/bbg23/bff9ffffffffbfbffffffbfb9dfff",
  "fbfbfffffffffbbfbfffbg58/bg11/bbbfffffffff9bfffffdbg120/9ffffdffff9dg29/dg16/ddffffff9",
  "g27/dg10/dfdffffdfffff9dfffffffffdfffffdddfffffffffbfbg28/9g16/9g241/dffbg11/bffffffdg",
  "11/dfdfbfbfffffffffdfdfdfffffff9fffffff9fbffffffffbbfbfbfbfbg121/bffdbffbfdg23/ddg26/b",
  "ffffbg21/bffffdg223/bfbdfdffffffffbg11/bff9g11/dg66/"]

/-- Packed bitset 4 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask4 : Nat := sunMask% [
  "g129/dfdg192/dffdffdg27/dg41/dfffffdg134/9f9f9fbfffbg39/bfbg13/9g40/9ffdfd9g14/dfdffff",
  "fffffdfdffffffffbbffbfbbg16/bbffbffffffffbg17/bg440/bffdffbfffffffbg29/bg36/dg62/dg179",
  "/dffffdfffffdfffffdg18/dffffdg29/dg70/dg43/dg30/dffffdffffdg55/dfffdg36/9ff9g10/bfdg27",
  "/bg23/bfff9ff9fffffbffffffffbfbbfffffbg14/bfffbg40/bfbg15/bg11/bbbfffffffffbbffffffbg1",
  "20/9ffffdffff99fffffdg48/9fffdg34/dfdffffdfffff99g15/dddfffffffffbbbg27/d9g16/bfbg12/d",
  "fffffdfffdfffffdg23/dg31/dffddg150/dffbg18/dg15/bfbg23/9fffff9fbfffffffffbfbfbfbfbg121",
  "/bffdbffbfdg23/ddg26/bg258/dg10/bff9fffdfdg17/dg66/"]

/-- Packed bitset 5 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask5 : Nat := sunMask% [
  "g114/dg14/dfdg47/dg18/dffdg122/dfffffdg27/ddfffffdg29/dffffdfffffdg11/ddg121/9f9f9fbg1",
  "7/bfffbffffddg15/bg15/9g40/9ffdfd9g10/dbffdfdfffdfddffdfdffffffffbbffbfbbg16/bfffbffff",
  "ffffbffffffffdffdfffffbg443/9g10/bg18/dg10/bbg47/dg231/bfffdbbfffffffffdbbfffbbffffbg1",
  "1/dg25/bfffdg52/dfffffffdfffdfffffdg43/dg30/dg15/dfdfffdg43/dfffdg23/dg12/9ff9g10/bfdf",
  "ffffffdfbg17/bg23/bfff9fffdffffbffffffff9fb9dffffbg14/bg11/bffff9g10/ddfffffdffffffbff",
  "bfbg17/dfffffffffbbbfffffffff9bffffbfbg120/9fffffffff99fffff9g48/9g38/dfdffffdfffff99f",
  "fffbbfffdfdfffdddfffffffffbbbg28/9g16/dg14/ddg14/dg11/dffffffffdg34/ddffdfffffdg146/bb",
  "ffbffffffffbdf9fffdfdg13/bfbg21/dfffffff9fbfffffffffbfbfbfbfbfffffffffdg13/dfffdfffffd",
  "fffffdfdg45/dg13/dg19/bffffffbfdg10/df9g10/ddg26/bg258/dg10/bfbbffbfb9ffbfb9g11/dffffb",
  "g24/dffffbg31/"]

/-- Packed bitset 6 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask6 : Nat := sunMask% [
  "f777ff777f7ff7ff77777ff777fff7f7777fffffff7f7f77g18/7777ff77f77g13/7f77g17/7775fff5fff",
  "ff557fff55ffff77ffff5fffffdd7fff577ff7fdg15/7df5fff5ffffffdffffff5ff7fffff77g115/d5f7f",
  "f5fffffffff77ffffff7fff77ddffddfdfffdg24/57f7ff75f75fdffffdg10/d5fff777fffffff77f77f75",
  "f5ff7df55f55f55f5df57ffffffffdffdf5d7f5f77f7g14/ddffff5f75g15/5ff5g13/55775575f5ff5df5",
  "dffffff77ff77d57755g13/7f75dg12/d557ffdfffdg18/dg12/dddffd575f7ff5df55fdffdd7fdf55dddf",
  "fddddfff7f57fd7f5f5g19/75ff7fddffddffffff5557dfff77g335/7f7f7ff7ff5ff7dffff77f5ff7ffff",
  "f77fdfffdf5f775f5ff7dg15/7fff5f77ffffffdfffffff5f7fdfffff7fffffff5f77fffff7ff5ff5fffff",
  "fff5fffffdffdffffffff5f75ffdg17/dfffff5f7dffdg11/5ffdg14/7df7d577f5fffffffffdfff5fdf5f",
  "f77f7fffdfdff7ffffffdffdg24/dfffdg17/7ffffffff75ff5f75fdff7ff77f5ff77f7ff5df55755fdffd",
  "df5df5ff55f5dg13/5dfdff5f75ffdffddfffffff55fd5fff77ffffffff5dff5f75ffff5dff5f5fff7f7ff",
  "f7fd5ff5fffffff55ffdf5fffdg13/55ffff5fffffdfffdfffffff5dff5fffff7ffffffd7fffff75ffff7d",
  "f5f7f5f5f57ff5fff5f5g14/757g14/5757fffff77g21/7f7fffffffd557fdff5f5ffddfdd757f5d7fff7f",
  "dfdfdfdddfddg24/5d57dffffffffdffddfffffffddfddff777fffffffdfff77ffffffffdfdfffffffdfdf",
  "dfffff5fffdfff7fdf7g19/df5fdf5fff5g13/dfdfdg13/ddf7fdf7ff7fffffff75fffdffffffddfffdg12",
  "/75fffdg12/55f7ffdff77fdg12/df7fdfff77g121/5f5fffffdf557fdffdffff7fffffffdfdfffff5ff57",
  "f575dg14/7fff5ff7g22/7f77g114/d55f77fffffff5ff77757f7f75g11/dfffff55f77g19/d5fffddg144",
  "/dff5dfdfffffdff7ffffffdfdff5fdf7f5ffffff7d57fd7d77g20/5df7ffddfffdffffffdddffdg13/d57",
  "f7ffdffff5fff5f57ffff5dffff557f5ffffffff5ff5f557fdg13/dfffffdfffffdfffdfffffff557fffff",
  "7f7ffffffff7f7fff7fffffdf5ffffffffddf75fff7f7ffffddfdf755ff57ddg14/dfdffff77g21/7777g1",
  "19/ddg10/dffffffdfffffdffffddffffdfffffdg18/dfffffdfffffdffffdffffffdg17/dfdf75g10/77f",
  "fdf75ffdf7dfff7f7ffdffdg30/7ff77g22/777ffffff"]

/-- Packed bitset 7 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask7 : Nat := sunMask% [
  "g191/dffffffdg125/dg29/dfffdg31/dfffffffffdg17/dg126/dg61/dg27/dg12/dffffddg10/dg11/dd",
  "ffffdg42/dffffdffffffdg354/dg11/dg11/dg35/dg147/ddg71/dg39/dg17/ddfffffffdffdg26/dffdf",
  "fdffdffdffdg30/dg11/dg17/dg72/dg15/dfffffffdfffdfffffdg31/dg46/dg11/dg18/ddfffdg24/ddg",
  "15/dfffffffdfffdg12/dg15/dfffffffdfffdfffffdg31/dfffdfdfffdg13/dfffdg18/dg13/dg11/dfff",
  "dg30/ddg154/dfffffffffddg54/dg180/dg29/dffffdg149/dg17/dffffdfdfffdg36/ddffffdffffdfff",
  "fffddfffdg29/dg17/dg47/dg40/dg23/ddg28/dg282/dg11/dg66/"]

/-- Packed bitset 8 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask8 : Nat := sunMask% [
  "b7f3f337f3f3733f333333f3333b33ffffff337fbb373333g18/b33333ffffff33f3333377b73b333bg12/",
  "91f1f31ff17151ff399ff17391f93155ff7d99ffbf11f13311fff5g12/91f331f1f13f11f5b199fdf995f1",
  "3333f33g115/9ff9ff1f1df17f3f33ffffff1f5b315fdd559fbf995f5df5g18/9f1b313ff91dfff9119f59",
  "911f1915bffbb3g115/1f9f1f1f151fffffff1f113f9f999f5f755fffffff3ff3bf3f3b3g13/1f3f1fff11",
  "bf1f111f1f191f1f111f7f777ffffff91f1f133337f515f511f91931139915d5555511fbf5111111111b1g",
  "12/b33333f3f33b1ff11111199151f11133f333fffffff5f7f5fddddd557ff555575fffffff77f777555ff",
  "d575f555f55f7g18/5ff55d5df555555ff557555577ff77ffffffd1f1f111115173ff33111193311911555",
  "555b99f9g25/911b3f11f51b11f11111119111f11133f333ffffff91f1f1557575511f3111113311193155",
  "557f131fb93333331117f3g12/9153b111f1f911ff317555f5111f3133f333fffffff1f5fff111ffffffff",
  "f111fff119ffff55fff19ffff115fff1f1g16/13fff1f9fff1fffff55dfff111fff3g10/bff9f13f33737f",
  "1f19ffffff3f1991ffd555ffffff3f11113f19f1g12/bf1b393ff91b3ff1953f11d1ff555dbff333ffffff",
  "d1f1f3515151d9fff1515113777f33555d5df15f99ffffff5351b1g12/d9dbb9ffffff51ff15d9d9fd5173",
  "117bfb33fffffffff7f7f755d5f77f77f55557f55d5df55575f55fdffdddfffd55f5g13/55f75f5f55df5f",
  "f55f555f5f55555f7f777ffffffd3f1f1131151531f11135153131b115f57551f1f991391111391b5g12/9",
  "31b31f3f11b13f19f131191ffffff77f7f7ffffff91f9ff1119ff511f1f1f1f1f111f1f555d5f115f9f3bf",
  "f3ff119bg13/d55f7f11f91f11f91ff19b9f11f91f33fb3fffffff91f5f1111d51d99f99557557111d11ff",
  "ffff511fb9911511g18/9157311fff1931f511511591999d9933f733ffffff9ff1ffff337fff9f9fffffff",
  "9f199fdffddf1f1f9f1f9f1f3ff3g14/9f133f1ff11f9ff11f7f55ff9f999g14/9f9f991f15171ff1115f1",
  "ffffffffd5f55539fff9ffffff11f1b1g12/91f3315ff55d11f11133f3bff5f11533f333g120/119151511",
  "f1111111377ff7f555555g13/151b9g12/91333119f119ffffff11919f11111137f333ffffff99f9f99999",
  "d9d9ff9999f9bb99f999ddddddbbbfbb99f999ddddfdg12/d99bb999fd99ffffff9999d99999f9g13/3fff",
  "f11555ffbdfd9115593155d91ff777711ff99517531f355b1g13/1577199fd991ff5111155991f5f31g13/",
  "5f5f575df57ffffff755757755dd575f5d5755ffdfffffff555f5g13/5577577f77f75f7757555d7757555",
  "g13/7f7ff557ffdf33ff35555f71119f155f5f5111fff1111f91111g14/999bf911f1f99ff1f11111f111f",
  "1f1b3f3f3fffffffbf3f3f733f3f33ff3f333f3fb3bf3f777f7fffffff373f3ff33f3g13/bf3f3fbfffbf3",
  "f3f3f333f3f333f3f3f3ffffffffb9fdf1191d515d1f1f3b3f73193d115f5f57999f99191d11g18/df9f31",
  "3bff3f9bfdf1191f93ffffff7bff33ffffff9df5f11b1551d91f11193517191f115f555539ff99193511f9",
  "55b1g12/9d177199fd9919f511195591f93f11bbfffbfffffffbf9fb9999fbdb9ffb9999ff99bbffddfdff",
  "999ffb999fff999dfbg12/999bfb99f9fb99fdffd99bfbffffffbbfbfbfffffffdf1fff99ff9f93fb1f911",
  "33f91b31fd5575f91fb9fb3b33f919f3g13/91331f9ff39fff1f3f911f1fffffffbf3b3ffffff"]

/-- Packed bitset 9 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask9 : Nat := sunMask% [
  "b3f3f333f3f3733f333333f3333b33ffffff333fbb333333g18/b33333ffffff33f3333377b7333333g12/",
  "91f1f31ff17151ff311ff17311f93155ff7599ffbf11f13311fff5g12/91f331f1f13f11f53199fdf911f1",
  "3333f33g115/9ff9ff1f1df17f3f33ffffff1f1b315f5d551f3f995f5df5g18/9f1b313ff91dfff9111f59",
  "911f19153ffb33g115/1f1f1f1f151fffffff1f113f9f999f5f755fffffff3ff33f3f3b3g13/1f3f1fff11",
  "bf1f111f1f191f1f111f7f777ffffff91f1f133337f511f511f1113113911555555111fbf1111111111b1g",
  "12/b33333f3f33b1ff11111119111f11133f333fffffff5f7f5fddddd557ff5555757ffffff77f777555ff",
  "d575f555f55f7g18/57f55d55f555555ff557555577f777ffffff91f1f111115173ff33111113311911555",
  "555b99f9g25/91133f11f51b11f11111119111f11133f333ffffff91f1f1557575511f3111113311193155",
  "557f131fb93333331117f3g12/91533111f1f911ff317555f5111f3133f333fffffff1f5fff111ffffffff",
  "f111fff119ffff55fff11ffff115fff1f1g16/13fff1f1fff1fffff555fff111fff3g10/bff1f13f33737f",
  "1f11ffffff3f19117f5555ffffff3f11113f11f1g12/bf13313ff11b3ff1153f11d1ff55553ff333ffffff",
  "d1f1f351515151fff1515113737f33555555f15f99ffffff5351b1g12/d9dbb9ffffff51ff15d9d9fd5173",
  "1173f333fffffffff7f7f75555f77f77f55557f55d55f55575f55fdffdddfff555f5g13/55f75f5f55df5f",
  "f55f555f5f55555f7f777ffffff93f1f1131151531f11131153131b115757551f1f991311111311b5g12/9",
  "31331f3f11b13f11f131191ffffff77f7f7ffffff91f9ff1119ff511f1f1f1f1f111f1f555d5f111f9f33f",
  "f3ff119bg13/d55f7f11f91f11f91ff11b9f11f91f33fb3fffffff91f5f1111551d99f99557557111d11ff",
  "ffff111fb9111511g18/9157311fff1931f511111591999d9933f733ffffff9ff1ffff337fff9f9fffffff",
  "1f191fdffddf1f1f9f1f1f1f3ff3g14/9f133f1ff11f1ff11f7f55ff9f999g14/9f9f911f15171ff1111f1",
  "ffffffff55f55531fff9ffffff11f1b1g12/91f3315ff55d11f11133f3bff1f11533f333g120/111151511",
  "f1111111377ff7f555555g13/151b1g12/91333111f119ffffff11119f11111133f333ffffff99f9f99999",
  "d9d9ff9999f9bb99f999ddddddbbbfbb99f999ddddfdg12/999bb999fd99ffffff9999d99999f9g12/b3ff",
  "ff11555ffbdfd9115513115d11f7777711ff99117531f355b1g13/1577199fd991ff5111155911f5f31g13",
  "/5f5f5755757ffffff755757755d5575f555755ffdfffffff555f5g13/5577577f77f75f7757555d775755",
  "5g13/7f7f7557ff5733ff35555f71119f155f5f5111fff1111f11111g14/999bf911f1f91ff1f11111f111",
  "f1f133f3f3fffffff3f3f3f333f3f33ff3f333f3f33bf3f777f7fffffff373f3ff33f3g13/3f3f3fbfffbf",
  "3f3f3f333f3f333f3f3f3ffffffffb9fdf1191d51591f1f3b3f73193d115f5f57999f99191d11g18/9f1f3",
  "13bff3f1bfdf1191f93ffffff3bff33ffffff99f5f11b1551591f11193517191f115f555539ff99193511f",
  "955b1g12/99177199fd9919f511195591f93f11bbfffbfffffffbf9fb9999fbdb9ffb9999ff99bbffddfdf",
  "f999ffb999fff999dfbg12/999bfb99f9fb99fdff999bfbffffffbbfbfbfffffff9f1fff99ff9f93f31f91",
  "133f91b31fd5575f91fb9fb3333f911f3g13/91331f9ff39fff1f3f911f1fffffffbf333ffffff"]

/-- Packed bitset 10 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask10 : Nat := sunMask% [
  "bff3fbb7f3fbf73f3b3f33g14/bfffff373b73g18/b77f33ffffff37f333f7ffff7f777g26/5ff7fdff77f",
  "ffffff55ff7fddffff75ff7775fffdg13/5fff7ffff7f55fff5ffffffdff777fff77g115/dfffff9ffffbf",
  "fff3bg12/5fff5f9fff9b7ffff7g18/9fff333ffb1ffffb13fffb9bffff57fffbb3g117/bf9f3f3f9g19/7",
  "f777g13/3f3bbg13/3fff3fffb9bfffffff7f7dfffff55ffff77ffffff9ffbfdfffffff55fff9ffbffffff",
  "ff5d57f5d9ffff7f13f13ff3f9g19/3fbfb1ff3f1f5ffff55f7f5fff3fbfffffffff7f7g12/7ff77ffffff",
  "f77f777ffffff77ff777ff7g20/7ff77ffffffff7ffff77f777ffff7g115/bff7f7f77f7ff73f7f77777ff",
  "fffff77777fbbbfbff33f7777f7g14/b37fbf73f3ff3fff37f7f7ff777f77g15/7fff3f3fffffffff3f3g1",
  "5/bfffff3f7fff3f7g21/3fbfffffffff7fffff7f7g19/1ff7f7bff1f19g14/dfddffffffff1f55fffff9g",
  "14/9f3bffff1ffffff5ffffffff5f5ffffff7ffffffdffff7d77f5dffffffffdfffffffff777f7fffdfddg",
  "11/dg12/dfdfffffffff57ff55g29/7f757ddfffffff5ff7ffffffff5d775fddfdfffdffffdfffdg13/55f",
  "77f5f75df5ff55f5f7fff55f55fff77fffffffdffff5935ff9f75ffd935fffffffffdf5ff5ffffffbf9fff",
  "f7fffdg12/931ff3f3fffb93fffff3fffbg11/7ffffffdfffffd75ffff57fff5f5fffffffff7d5g16/dg16",
  "/d55ffffdffff55fffff5ffff55g16/dff7fdff5f5dfddfdd55777g13/dddffdg24/d55f777ffffd75f755",
  "f5f7dfdddfddfff777ffffff9ffbffff7bffff9f9g13/dfffdfffdfdfffff7g19/9f1f3f1ffb1g13/dfdfd",
  "g16/bff93fb5fffffff15g10/d5f75fb9g11/1fbg14/91ff3f5ff7ff13f31ff3f3bff5f75ffbf33g121/bf",
  "f35fffff191ff3g29/3fbg16/331ff319fffffffff3bf5fff55ffff33g132/5g13/7f77ddfffd7dfff5g19",
  "/d5f77dffffd7fff77fdg133/7ffdffffdf33ffbd557ffffffff75f7f5d9dfff7133f9f1f3g20/5ff3f9df",
  "fff1fff3fbfffffffbf3fbg121/bdff9fd9f9ffbbg16/9ff99f9ffd9g20/9fbbfbffbffffff9f9ff9bffff",
  "fffbffbfffffffbffffbbbfffbfb3f7bg12/7f7777bbfffbg30/bbffbb3bf733fbf7bbff7f77fbfffbffff",
  "fffffbfb9bfbfbfbffff99fbffffffffdfffff99fffbb9ffffb9g16/99fffbd9fbfbbbfffff9fbfbffffff",
  "fbfbfbg19/dbff9fdf77ffffffffdf7f5fbbfb9g25/9ffbbg13/9fbfbfffffffbf7b3ffffff"]

/-- Packed bitset 11 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask11 : Nat := sunMask% [
  "fffffff7fffff7ff7f7f77g20/7fff77g20/7f7g50/dff7ffff77g23/77fdg17/dffffffff7ffdfff5g15/",
  "7g132/7g23/df7ffff7g18/dg15/77g139/7g41/7f7g15/7ffffffffdg44/5dg27/7f77ff7g29/5ffff5g1",
  "5/7g26/7ff77g19/7fff77fff7g24/7g254/7g11/7g53/7g50/5g27/7f7g21/dfffffffdg39/7f5g29/ddg",
  "26/dfffffffff5fff5g33/5fdg11/7g45/df7ffff75fffff55g15/7g123/75ffff5ffff7f5g28/dg16/d55",
  "fffffffff5g37/5g29/dg27/dd5g10/dffdg16/7g24/dg21/dfffffff7g19/dfdf7fdfff5g38/7ff7fffff",
  "ff7g48/7ff7fffffff7fff7g151/7ff7g29/7g23/7dg24/7g132/7g28/7g19/d5f7fdfffff7fff7g171/df",
  "ffff77fffdf7g20/dff7ffdffff7g15/7g124/dfffffdfdg23/ddg26/dg213/dg58/dg81/7f7ffffff"]

/-- Packed bitset 12 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask12 : Nat := sunMask% [
  "g144/dg41/dg137/dfffffdg23/dfffdfdfffdg25/dg15/dg138/dg70/dg31/dffffdfffffffdg16/dffff",
  "ddg41/dg477/dg17/dg41/dg37/dg71/dg66/dg29/dfffffdffdffdffdg25/dffffddg10/dg12/dffffdg3",
  "0/dg11/dg142/dg13/dg46/ddg11/dg28/dg15/dg49/dfffffdfffdg37/dfffdffffffffdg10/dfffdg31/",
  "ddffffdg159/dg55/dg179/ddg29/dffffdg149/dg28/dg36/dfffffdg153/dg20/dffddg180/dg12/dg10",
  "/dfffffdg29/ddffffddg51/dg17/dg72/"]

/-- Packed bitset 13 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask13 : Nat := sunMask% [
  "g13/73f3bbf3g15/bfffffb73bf3g18/b7ff37ffffffbfffbff7ffffff777g26/5ff7ffff77g14/dg11/7g",
  "17/5fff7ffff7ff7g14/7ffff77g121/bfffffffff3g19/bfffbg25/dfffbfffff5fffff1fffff9fffff7f",
  "fffbbg122/3fffbg37/3f3bbg13/3ffffffffdg11/dfffff7g142/7g21/7fff7fff7g23/77ffffffff7fff",
  "ff7fff7ffff7g122/77f7ff73ffff77f7g13/bbffbff33ff7g19/37fbff7f7ffbfff3ffffffff7ff77g136",
  "/5g27/3g23/bf7g21/7f7g23/7dg29/dg24/dg11/dfff7g33/7g59/7ff7fff77fffff7fffffffff7f7ffff",
  "f7g15/7ffbfffffddf7g23/bg21/dfbff7ffffffdg10/bg11/7g13/77ffff7ffffff7g46/77g16/7g30/7f",
  "7g56/77ff7g10/7ff7g36/bfbg49/dfbfbfdfff7g38/bg10/d5g17/9g11/3fbg15/3ff3fffffffd7f39ff3",
  "fbbff7f7fffff3g134/dff3g29/7g19/7g15/bg13/3g161/7g19/d7f7g11/7ffdg141/df33fffdd77g15/9",
  "ffffff3bfff3fbg20/dff7ffdffffffffbfbfffffffbf3fbg127/dbfdffbg17/dffdffbg44/dffffffffbg",
  "16/bffffbfb3f7g19/bbg44/3ffbffbbffff77g141/77g64/bg11/7f7ffffff"]

/-- Packed bitset 14 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask14 : Nat := sunMask% [
  "g13/77f7f7g23/7ffff7g19/77f7g14/7g35/dg35/dg17/dg11/dfffdg174/7g23/dfffbfffff5ffffb9ff",
  "ffb9g10/bg123/3g43/3fbg13/3ffffffffdg10/7dg32/dg31/bfbg30/dffffdfdg15/bg27/77g19/77fff",
  "7fff7g23/77g146/77f7ff73fff77f77g15/bfbff33ff7f7f7g15/37fbff7g13/7g145/dg26/3ff7fffffb",
  "g14/bg47/7f5g30/dg24/dg11/dfffddg32/7fdg64/75dfffffffff7g135/77ffff7ffff7g48/77g47/7g5",
  "9/7g16/7f7g11/7f7g22/bg49/dfff3fdfff7g38/bg10/7g48/3ff3g10/bbff7g13/bg137/3g29/7g25/df",
  "ffffffff3g13/3g155/dfffff7g19/d7f7ffffffdfffffffdg148/ddf7g22/33fff1f3g20/dff7fddffffb",
  "fff3fbfffffffbf3fbg128/bf9ffbbg19/9ffbg26/bg17/9ffffffffbg23/b3f7g24/bg40/bbfbffbg37/d",
  "dg46/ddfffffdg47/dbffdg20/bfbg26/dg17/dfbg11/7f7ffffff"]

/-- Packed bitset 15 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask15 : Nat := sunMask% [
  "bg10/bfbffbbbbbbfbg12/bfffffbfbfbg20/bbbfffffffffbffbbffffffbfbfbg19/dffdfffdffffdffdf",
  "fffffffdfffffddg29/dg19/dg128/dffdffdffdffffffbg13/dfffdf9fff9g31/bffb9ffffd9fffff9fff",
  "fbbffffbbg118/9f9fbfffbg22/ddg13/bfbbbg13/9fbfffffddffff9dbfff99bg18/9ff9f9bg10/d9ff9f",
  "bffffffdffdfddfffffffbbfbbfbbfbg14/bbfffffbfffffbfbfffdg11/bfbg225/dfdfffffdfdbffdfbbf",
  "bg10/dffffffbdfbbfbg20/9fffdg10/bffffffffbffbg16/dfffffdg11/dg15/dg35/dfdg32/bfffffbfb",
  "fffffbfdg17/dfffffffbfbg31/dg11/dg19/dffffbdbfffbfffffffbffbg14/9ffbdfffffffbfffbg17/d",
  "ffffffddg11/bffbbg120/dff9f99fbdf9ffffd99ff9fbg12/9ffffdbfbbg23/bfdffffdfdffbfffff9g23",
  "6/9ff9g10/bfdg19/9fffdfbfbg23/bfff9ffbdffff9fffffdffbfbbg20/9bfdd9f9ffff9ff9ffffffffdf",
  "ffddfffffdffffffbbfbfbg13/bfbffdffddffbfbbbfffbbffffbbffffbfbg120/9bfddbffff9bdbfbfbg2",
  "5/bfbfbg13/bfbff9ff99g10/b9g19/dffdfddfffddf9ff99bfffbbffffffdffdddbbffffbbfbbbg24/9df",
  "d9g10/9dbfbfbfbg28/dg19/ddfffdg30/ddfddfdffddfffffdg138/dfbbffffffdg11/dfffbg11/bbbg15",
  "/9fffdfff9fffffdfbfffffffffbfbfbfbfbg121/bfddffdbf9g20/9ff9ffbg24/bfffffffbg11/9ffffff",
  "ffbffbg226/dg17/dg11/dfdffffffffbbfbg39/9fbg18/"]

/-- Packed bitset 16 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask16 : Nat := sunMask% [
  "g114/dg14/dg14/dg179/dffdffdfffffffffbg17/df9fff9g31/bffb9ffffd9g10/bbffffbbg118/9f9fb",
  "fffbg37/bfbfbg13/9fbfffffddg31/9ff9f9bg10/dfffdffffffffdffdfddfffffffbbfbbfbbg16/bbfff",
  "ffbfffffbfbg15/bfbg333/dg17/dg15/dg35/dfdg46/bg29/bg141/dg137/dffffd9ffff9fffffdg18/9f",
  "fffdbfbg33/dg245/9ff9g10/bfdg23/dg27/bfff9ffbdffffbg60/ddfffffdffffffbffbfbg15/bffdffd",
  "fffffbbbfffffffffbbffffbfbg120/9fffffffff9bg35/bg18/9g180/dg34/dg154/dfbbffffffdg11/df",
  "ffbg11/bbbg23/9fffffdfbg13/bfbfbg121/bffffffbfdg20/dffdg27/bg28/bg229/dg31/dffffffffbb",
  "fbg60/"]

/-- Packed bitset 17 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask17 : Nat := sunMask% [
  "bg43/bfbg20/bbbfffffffffbfffbffffffbfbg21/dg14/dg14/dg179/dffdffdg33/dg31/bffbdffffddg",
  "10/bg125/dfbfbfffbg37/bfbfbg13/bfffffffddffffbfbg24/9fffffbg11/dg25/bfffffbg17/bg477/b",
  "fffffffbg29/bg141/dg137/dg17/dg17/dg287/9ffdg10/bfdg51/bfff9fffdffffdffffffffbfbg33/df",
  "fdg12/dg13/bffbfbg15/bffdffddffffbbbg10/bffffbfbg120/9bffffffff9fdg30/bg17/bffff9fffdg",
  "31/dfffffdfffdff9ff9bg12/dffddg10/bbbg24/9dfd9g14/bfbfbg28/dg19/dg35/dffddg152/bbfffff",
  "fdg11/dg15/bg17/9fffffff9fffffffbg13/bfbfbg121/bffdfffbf9g20/dffdg27/bfffffffbg20/bffb",
  "g226/dg17/dg11/dg11/bg62/"]

/-- Packed bitset 18 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask18 : Nat := sunMask% [
  "g36/bfffffbfbfbg20/bfbfffffffffbg10/bfbg36/dffffffffdffffffdg29/dg154/dg29/bfffdg35/df",
  "fffddfffffdffffbg129/bg41/bfbbg14/bffffffffdffffbffffffdg386/bffbg35/bffffffffbffbg135",
  "/bg29/bg70/bfffbg25/9ffbg12/bg24/ddg11/bffbbg138/dffdg22/bg24/bg11/bfffff9g250/bg53/bf",
  "ffdffffffffdfffffdg33/dffffdffdg12/dg13/bffbfbg15/bg17/bbfffffbffffbfbg120/dg11/dg30/b",
  "fbg20/dg14/bg26/dfffdff9ff9bg18/bbffffbbfbbbg24/ddfddg11/dbg34/dg58/dfffffdffffffdg140",
  "/bbffffffdg11/dfffbg11/bbg24/dg21/bfbfbg127/dbf9g20/dff9ffbg24/bg19/9ffffffffbffbg256/",
  "dg10/bbg41/9g20/"]

/-- Packed bitset 19 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask19 : Nat := sunMask% [
  "g36/bfffffbfbg24/bg20/bfbfbg26/dffffdffdg15/dg29/dg154/dffdffffffbg19/bfff9g35/dffffd9",
  "g10/bbg128/bg41/bfbbg14/bfbffffffdffffbffffffdg357/bg25/bffbbg22/bg14/bffffffffbffbg13",
  "5/bfdg27/bg31/dg37/dg34/dg36/dg145/bffbfffffddg25/bg293/bg53/bfffdffffffffdfffffdg33/d",
  "ffffdg29/bffbg17/bg11/bbffffbbg10/bg122/dffdffffffffdg53/dg14/bg355/dfbbffffffdg15/bg1",
  "1/bbg24/dg21/bfbfbg127/dbf9g20/dff9ffbg24/bg19/9ffffffffbffbg267/bbg41/9g20/"]

/-- Packed bitset 20 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask20 : Nat := sunMask% [
  "g19/7g16/bffffbb7bbg20/b7f33fffffffb7ff7fffffffbfb73g25/ddff7fdfff7g14/dg11/7g17/5ff7f",
  "f7fd7ff7g14/7ff7ff7g123/bfffffbf3g49/dfff7fffff5ffffd1fffffffffbb3g128/bg43/bbg14/7f3f",
  "ffff75ff3fbffffffdffffffff7ff7g136/7g21/7g31/7g15/7g23/bffdffbffffdg18/9ff9g25/dffffff",
  "dffdffdfdfffff99ffbfbfffbffbg18/dddbffdg20/bfbdbbbbg20/9ffffdddfdff9dffbffffdffbbffbg1",
  "31/7fffff5dg48/bfff7dffff5fbg15/7fffff7g14/bff79fffffffff77g14/9ffb9fffffffffbfbg12/df",
  "fbb9ffffffddff7ffff9fffbf33g129/bffbdfbfbbdff7g18/bbffbbffffb7bg16/b3bfffffffffbbffff9",
  "bbg31/bg35/bfbg15/7fffff7ffffb7fffffffbfffffffff7fbg29/7g15/7fffff7g23/7f7g52/bg51/dfb",
  "77fdfff7ffffd7ffffdg39/7f7g14/b9fff9ffffffb3f3fbg12/b7f33bfffffff5fddffffbbff7f77ffff3",
  "fbg122/bffbffffffd7f7g27/7f7g14/9ffff9dg14/9fffffffff7g20/ddddffdddg47/ddfffdddfddg11/",
  "dg35/ddg33/7g18/7ffffddffffd5fffffdfffff7g132/dfbbg22/9bg10/3bg24/dg21/3fbfbg128/bfbg1",
  "9/bdff9fbbg22/dg14/dffffff9ffffffffbffbg14/bbf7fd9bf1g19/b9ff9fbbbffffbffbg13/bdbf7fdd",
  "ffdffdff5fffff9g135/bffdg10/7g21/bbg30/7g10/9g11/7ffffffff"]

/-- Packed bitset 21 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask21 : Nat := sunMask% [
  "g19/7g16/bfffffbfbbg21/7f3g20/bfb73g26/dg23/dg29/dg164/3g59/5ffffd9g10/bbg172/bbg14/7f",
  "3ffffffdffffbffffffdffffffff7ff7g136/7g69/7g137/dbg25/bfbbbg28/dfdffffffbffffdffbbffbg",
  "137/5g77/7fffff7g17/7bg10/7g14/bffbdg11/bg17/dffffffdg12/bff3g129/bffbdfffbbdg21/bfffb",
  "fffffffbg29/bfffffbbg85/7fffff7g23/7g31/7g15/7g29/7f7g52/bg53/bfffdfff7ffffdfffffdg39/",
  "7g31/bg15/7f3g11/ddffffbbff7f77ffff3g127/bffffffd7f7g27/7f7g20/dg24/7g135/dg33/7g23/df",
  "ffffdg145/dfbbg22/9g11/3bg24/dg21/3fbfbg128/bfbg19/bdff9fbbg44/9ffffffffbffbg20/bbf7g1",
  "9/bbg11/bffbg35/bg149/7g21/bbg41/9g11/7ffffffff"]

/-- Packed bitset 22 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask22 : Nat := sunMask% [
  "g44/bg37/7fffffffffb73g29/7fffff7g14/dg11/7g23/7ff7ff7g14/7ff7ff7g131/7g59/5ffffd7g10/",
  "bg129/bg43/bbg23/dffffbffffffdg202/7g45/bg23/bg49/bfffffbg56/bbg28/ddfdffddffbffffdffb",
  "bffbg131/7fffff5g59/5g17/7fffff7g14/bff7bg10/7g14/9g15/bg24/ddff7ffffffffbff3g129/bfff",
  "dfffffdg25/bbg35/bfffff9g33/bg35/bfbg21/7fffff7fffffffbfffffffff7fbg45/7g84/bg57/dfff7",
  "ffffdfffffdg68/b3fbfbg25/7fffffffbbffff77ffff3fbg133/7g29/7f7g20/dg14/9g30/dfddffdg55/",
  "ddfddg11/dg35/dg34/7g23/dfffffdffffffdfffff7g134/bbg34/3bg24/dg154/bfbg19/bdffffbbg44/",
  "9ffffffffbffbg14/bff7ffbbf3g19/bbfffffbbffffbffbg35/bg135/bg13/7g21/bbg30/7g10/9g11/7f",
  "fffffff"]

/-- Packed bitset 23 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask23 : Nat := sunMask% [
  "g44/bg47/b73g50/dg37/dg156/7g59/dffffdg11/bg173/bbg23/dffbffffffffdg248/bg23/bg49/bfff",
  "ffffffbffbg49/bbfbg26/ddfdffddffbffffdffbbffbg131/7fffff5g59/5g17/7fffff7g17/7bg10/7g1",
  "4/9g15/bg24/ddfffffff9fffbf33g129/bfffdfffffdg25/bbffffffbg28/bbffff9bg32/bg35/bfbg21/",
  "7g23/7fbg45/7g84/bg57/dfff7ffffdfffffdg71/3g35/bbffff77ffff3fbg133/7g29/7f7g20/dg45/df",
  "ddffdg71/dg35/dg34/7g23/dfffffdffffffdfffff7g134/bg35/3g25/dg21/3fbfbg128/bfbg19/bdfff",
  "fbbg44/9ffffffffbg22/d9bf1g19/b9ffffbbbffffbffbg19/ddffdffdffffffff9g135/bg13/7g21/bbg",
  "30/7g10/9g11/7ffffffff"]

/-- Packed bitset 24 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask24 : Nat := sunMask% [
  "g19/7g16/bffffbbfbg22/7f7ffffffffbg11/bfb73g26/dg53/dfffffffdg148/bfffffbf3g59/5ffffdb",
  "fffffffffbbbg172/bbg14/7f7ffffff5g11/dffffffff7ff7g136/7g21/7g47/7g29/bffffdg18/9ffbg3",
  "2/dffdffdfdfffff9fffbfffffbffbg19/dg27/bfbbfbg26/ddfdff9dffbffffdffbfffbg137/5dg76/7ff",
  "fff7g17/7bg10/7g17/b9g29/dffffffdg15/3g129/bffbdfffbbdg25/bbffffffbg28/bbffff9bbg31/bg",
  "35/bfbg15/7fffff7ffffbffffffffbfffffffff7fbg45/7fffff7g23/7f7g52/bg57/dfff7ffffdfffffd",
  "g39/7g21/bfffffffffbg15/7f7g17/bbff7f77ffff3fbg125/bfffffff7f7g27/7f7g20/dg24/7g135/dg",
  "33/7g23/dg18/7g132/dfbg35/3g25/dg21/3fbfbg130/bg19/bdffbfbbg37/dffffff9ffffffffbg18/bf",
  "ffd9bf7g19/b9ffbffffffffbffbg14/dffffddfffffdffffffffbg135/bg35/bbg41/9g11/7ffffffff"]

/-- Packed bitset 25 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask25 : Nat := sunMask% [
  "g12/773f3b77g17/77fff373ff3g19/7ff77ffffffbfffbf37f7bf3f373g26/dg53/dfffdfffffffdg142/",
  "bfbfff7fbf3g25/7g33/5ffffb9ffffb9fffbb1ffffbbg126/dfffffffff3g21/3fffffff3bg14/7fff7ff",
  "ffdffffb9ffff7d5fffffff7f777g135/7g14/77ffff77fff7fff7g23/7g14/77f7f7g22/dffbffbfd9fb9",
  "g14/9ff9g25/ddg10/ddfbbff9fbbff9ff9ffbfbbg15/7f75533ffd11b33g13/337fbd333bf7f777g15/57",
  "ffdd5f7ff9fffbf7df7f5317f3773ffb7g130/59g24/3f3ff77f3ffbg16/7dg10/dg11/5fffff7g17/59ff",
  "fff9ffff1g17/99g11/bg12/dffffdffffffdfffdffffffd7ff71g21/7g42/7g19/7fff77g10/7f7ff777f",
  "ffff7g15/bffbdfff99dffbg22/bbfffffbbg13/dffffdffffffdffb9ffffb99g24/7f7fff73ffff3g18/3",
  "7fff3bfffff3g17/77ffff7ffffbffbfffffbff7ffbff77fbg16/7fffffffff7ff7g14/777g28/77ff7g12",
  "/77f7fffffffff7f7f7g14/3fffffbfbg21/7fffffffff7ff7g14/df7f7fdfff7g42/bf3ff3f77g16/7bg1",
  "3/bfbg13/7ff77fffffffffbbff7f7fff7f7f7fbfbbbg133/5f3g27/7f7g19/7ddg10/35fbff35f3ff77ff",
  "f3g122/7ffffffffdfdf7g28/77g15/d7f7g14/df7g26/7fff77fffffff7f77g13/7g30/77f77f7f77ffff",
  "fff77f7f777fff7g20/7ffdf33ffbddf7g14/793fffff3bfff33g21/dff7ffdfffff7ff3f1fffffff3f3f3",
  "g126/ddff9fbbbg15/b9ff9fbbbg21/dg17/bfff9ffffffffbffbg15/bff9d93f79ffff3g13/b9fff9ffff",
  "fffb77bg14/dff75ddfffffdffbfb9ffb1f9bf35g157/bbfbffbbbfffbfbg15/dfffdg13/dfbfdfffffffb",
  "f7b7ffffff"]

/-- Packed bitset 26 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask26 : Nat := sunMask% [
  "g13/73f7bg29/bg19/7ff7g14/7g35/dg53/dg11/dg212/5ffffbbffffb9g10/bg127/dfffffffff3g21/3",
  "fffffff7g15/7ffffffffdg10/7g149/7g25/7fff7g23/7g148/7f7df33ffdd1f33g18/df33ff7f7f7g15/",
  "57fffd5f7fffffffffdf7g145/dg26/3ff7g70/dg11/dg93/7g67/7g10/7g12/7g123/7ffff3g29/bfffff",
  "7g18/7ffff7fffffffbfffffbfffffffff7fbg16/7g12/7g46/7g16/7f7fffffffff7f7f7g22/bg49/dfff",
  "ffdfff7g47/3ff7g61/bbff7g11/bfbg137/3g29/7g35/bg13/3g181/d7f7g14/dg32/7g57/7f7ffff7g11",
  "/7g31/dffffffddf7g22/7bfff7g22/dff7ffdffffffff3fbfffffff3f3fbg127/dff9fffbg19/9ffbg44/",
  "bffffffffbg18/bff9f93f79ffff3g18/9g30/ddfffffdffbff9ffbbg164/bfbfffbbg21/dg17/dfbg11/7",
  "f7ffffff"]

/-- Packed bitset 27 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask27 : Nat := sunMask% [
  "g13/73f3bf7g22/b73g22/7ff7fffffffbffffff7ffbg32/dg53/dfffdg160/3g59/5fffff9fffffdg138/",
  "dg39/7g15/7ffffffffdffffbbfffffdffffffff7ff7g136/7g21/7g31/7g148/7f7ff73ffff5f77g13/bf",
  "ffbff33g23/7ffff5f7ffbfffbffdg147/9g26/3g26/dg46/79g28/b9g24/dffffdffffffdg37/7g66/7g4",
  "0/bffbdfff9bdg25/bbg20/dg11/dffb9ffffbbbg26/7ffff7g53/77ffff7g23/7g18/7g12/7g45/77g16/",
  "7g30/bfffffbg51/dfff7fdfff7g50/7g17/bg29/7ff7g10/bbff7g13/bg135/5f7g29/7g33/dfbfffffff",
  "ff7g126/7g59/7f7g14/dg141/df33fffddf7g15/9bfffff3bfff7g22/dff7ffdffffffffbfbfffffff3f3",
  "fbg127/dff9g20/dff9ffbg44/9ffffffffbffbg15/bffbfb3f7g19/bbfffbg40/bffbffbbg170/bbg41/b",
  "g11/7ffffffff"]

/-- Packed bitset 28 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask28 : Nat := sunMask% [
  "g19/7g22/bg24/7g10/bg96/dg164/7g59/5fffffbg144/dfffffffff3g29/7g15/7ffffffffdfffffbfff",
  "ffdffffffff7ff7g136/7g21/7g74/dffbffffdg18/dffbg25/ddg10/ddfbbffffbbffffffffbg20/7ff3g",
  "26/bff3fbfff7f7g21/5g184/bg28/dg46/dg11/3g17/bg118/7g74/dg47/dffffdg49/3ffffbg54/7ffff",
  "bffffffffbfffffffff7fbg29/7g15/7g29/7g106/dfffffdfff7g42/bfffffff7g47/7ff7g10/bbg16/bf",
  "bg133/7f7g27/7f7g20/dg24/7g169/7g18/7g47/7ffffffff7f77g44/7ff7ff7ff7g42/dfffffffff7g15",
  "/dfffffffbfff7g37/bfbfffffff3f3fbg130/bfbg17/bdffbfbbg22/dg21/bffffffffbg23/bff7fffff3",
  "g13/bg14/7g15/dff7ffdfffffdffbfffffbg172/bg41/bg11/7ffffffff"]

/-- Packed bitset 29 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask29 : Nat := sunMask% [
  "g14/7f7g53/7g104/dg11/dg212/5fffffbg144/dfffffffff3g29/7g24/dfffffbffff7fdfffffffff77g",
  "136/7g96/dffffffffdfb9g17/9g26/dg11/dfbbffdfbg11/bg18/7dfbfffff9f3g19/dfbfbfffff7g19/d",
  "g13/df7fdfffffffbg189/dg46/dg11/5g17/9g75/7g42/7g24/7g10/7g136/7ffffbg29/bg24/7g18/bg1",
  "1/bg16/7g12/7g46/7g18/7g96/7g47/bg64/bbg14/bfbg135/df3g29/7g21/dg13/bg196/7f7g14/dg32/",
  "7g57/7f7g16/7g28/7ffdfffffffdf7g23/bg41/3f9fffffffbfbfbg130/bg23/9ffbg53/bg21/9fb7f7ff",
  "fffbg18/9fffffffff7g15/dff7dfdfffffdffbffdfff9g166/bffffbg25/dg27/7ffffffff"]

/-- Packed bitset 30 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask30 : Nat := sunMask% [
  "ffffff6e2f62ffbffb6e27ffefafeafe2f6fefafeeffffff6ef772fffffffff772ff3773ff377ffebfee6e",
  "ffeag14/afeaffffff6cff80defa8f4ff60fcdf2026cf20fecfa984df2c0ccf202fffffffef222ecf2f0ff",
  "f3204cf2004ff22affffff4cf2226dfaf0ffffffed0f01cc8acf4e020f4d02227d131feeaeaa4df250ccf2",
  "02fffffffef22fcc8aa8g12/5d1319ffffff4c0226cdfa88ffffff6c0f00eeaaaaffffff6f222f7c820fec",
  "fac84d82f06ef222fffffffefaaaccf2f0fc030ffc0200cc020affffff4c03226f2222ffffffecff89cc9a",
  "89ffffffcd9a8beffa8fec9b89ffffffccfafbfffffffefaabcf9ba9cc9f99cc9a89dddfddffffffccbaab",
  "cd9a89ffffff7c0f90cc8b884f03ff4f0bb2ec0f8fffffff4d83cf6ef3aafffffffff3aadc13a0cc0390ff",
  "ffff4c13a8ffffff4c03a34d0fc0g12/cc8b8fff0f8fcd0202ec020fecfaa8edf240cff302fffffffeff22",
  "cc0220cc8b88cc1204cd160fffffffcc02a2cd0f08ffffff6c8f03ffffff6e120f7df31ffe020fec8aaa6f",
  "82426cf202fffffffff3f3ef022fec030f6c0212g12/6c0b226d0202ffffffee8f00eeaaaa4e020f4d0f02",
  "6cf20fec8ba84d93404ffff2fffffffeff22cc8af8ffffff4e0a0f6e262affffffcc0222dd1311ffffff6d",
  "2f04cdfa8c4e020f6f2226ee8a8fee8a8cffffff4cf206fffffffef236fd1335cc0704ffffff4c020cffff",
  "ff4c0ba6cf0204g120/cf8f8c4e060f6f06026e060fee8e884f8f405ff713fffffffff63aef0760fffffff",
  "ef6006e262affffff4e06ff4f0f00ffffff7f1f19ffffff4f020f4f020a6f022fff9bb9ffffff5ff31bfff",
  "ffffff33aff0a39ef03084f664c4f03f8ffffffcf222a4f0208ffffff6f0f8fffbbbf4f0a0f4f22026f022",
  "feffeff4f8f504ff202fffffffffaaadf1331cf03004ff2004fc64cffffff4f02afcf8af8g115/e0f42cef",
  "aca4e0a4ffffffffe024fff9bdb4f8f525ff242fffffffef262ce0af2fe43424f02424f826affffffce02f",
  "26f6263ffffff6c0ff0cc8b884f228f4d0f826c46cfec8a8affffff5df393fffffffef2afcc03f0dc03804",
  "cffa44c56ccffffffcd42a6cd8a88ffffff7effa2ccff88ffffff4dff826cfe0ffcfeccfdfe50fdfe02fff",
  "ffffefe2addff31ccff10ccfe00ccfef8g12/4dfe00ffffffeeafaffffbbf6eef6f6fa32f6fa22g14/ef67",
  "ffffffffef22fffffffeea3ff7fa22f7ea22fffffffeebaaf6fe23ffffffffe2fffcc8bff4fffff4f12ff6",
  "c0fffec8afffd93ff4df2g11/3ffcc02ffcf03ff4c02ff4c02ffffffff6f66ff4f02ffffffff6cff8fccfa",
  "884ef28f6df2a26cf6cfecfa8ffff2c46ef6eg10/3f3fef2a0fcf3804cff806efaaeffffff4cf2a2ddfa88",
  "ffffffefcfdecffedecfcedfcfcefeefceffefcedeffcedecffedefffffffffefecfceffcfcfdecfcedecf",
  "eedg13/cfcedeffffff6e2ff2fc8ab8ffffff6ff6666c022fec8ab8cdb2f0g13/ef222cc0220cc03a05f13",
  "314c822fffffff4c0222cfcaa8ffffff6c0f24cefaacce8aafcd43267c02ffec8aac4df2f45df3b7ffffff",
  "fef226cc032cee33a74c42244c022fffffff4c02264f0b2cffffff6c3ff0ffffffce56ff4d9af26c3affec",
  "9bffffb2f0fcf2f6fffffffef3f2cc16f0cc13f04c9ff0cc12f8ffffff4c12fag121/c0f10fc9f88fe020f",
  "ff2203fe222ffcfa88fd8f40fff313fffffffef22afc8222fc8300ff0280fcf208fffffffdf223fd8a00ff",
  "ffff6c8f10cc8ac84e420fffffff6cf20fec8bf8ffffff4cf24ffffffffefa22fcf230dc03f04c0a044c02",
  "09ffffff4c0222cd0200ffffff6cff02ccfa8f4ef30f4df2026cf64fecffce4df642fdf212g10/32ccf222",
  "fcf3025cff024cf20affffff5df3f34df2f2g12/cc8a89ffffff4d02c7ec8a8fec8af9efaaebg13/ef22fc",
  "c1261ed0301ffffffcc8a89ffffff5d1333ffffff"]

/-- Packed bitset 31 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask31 : Nat := sunMask% [
  "ffffff6e2f62ffbffb6e27ffefafea6e2f6feeafeaffffff6ef772fffffffef772ff3773ff377feebfea6e",
  "f76ag12/efafeaffffff6cff00ccfa8f4ff20f4df2026cf20fecfa984df2404cf202fffffffef222ccf2f0",
  "fff3004cf2004ff208ffffff4cf2224df2f0ffffff6c0f01cc8a8f4e020f4d02027d131feeaaaa4df2504c",
  "f202fffffffef22fcc8aa8g12/5d1319ffffff4c0222cdfa88ffffff6c0f00eeaaaaffffff6f222f6c020f",
  "ecfa884d82f06ef222fffffffefaaaccf2f0fc030ffc02004c0208ffffff4c03226f2222ffffffecff89cc",
  "9a89ffffffcd9a8becfa8fec9b89ffffffccfafbfffffffefaabcf9ba9cc9b99cc9a89dddfddffffffcc9a",
  "abcd9a89ffffff6c0f90cc8b884f03ff4d03926c0f8fffffff4d83cf6ef3a2fffffffef3a2cc13a0cc0390",
  "ffffff4c1388ffffff4c03a34d0f80g12/cc8b8fff0f0fcd0202ec020fecfa88cdf240cff302fffffffeff",
  "22cc0220cc8b88cc1200cc120fffffffcc0222cd0f00ffffff6c0f03ffffff6e120f7df31ffc020fec8a8a",
  "6f82426cf202fffffffff3f3ef022fec030f6c0212g12/6c03226d0202ffffff6c0f00eeaaaa4e020f4d0f",
  "026cf20fec8b884d93404ffff2fffffffeff22cc8af8ffffff4c020f6e222affffff4c02225d1311ffffff",
  "6c0f04ccfa8c4e020f6f2226ec8a8fec8a8cffffff4cf206fffffffef236fd1335cc0304ffffff4c020cff",
  "ffff4c03264f0204g120/cf8f884e060f4f06026e060fee8e884f8f405ff713fffffffef632ce0720fffff",
  "ffef6006e262affffff4e06ff4f0f00ffffff7f1f19ffffff4f020f4f020a6f020fff9b99ffffff5ff31bf",
  "ffffffff33aff0239cf03084f464c4f03f8ffffff4f022a4f0208ffffff6f0f0fffbbbf4f020f4f02026f0",
  "20feffeff4f8f504ff202fffffffffaaadf1331cf03004ff2004f464cffffff4f022fcf8af8g115/e0f42c",
  "efaca4e024ffffffffe024fff9bdb4f8f524ef242fffffffef262ce02f2fe03424f02424f024affffff4e0",
  "2f26f2263ffffff6c0ff0cc8b884e028f4d0f826c46cfec8a88ffffff5df393fffffffef2afcc03f0cc038",
  "04cff804c56ccffffff4c02a2cd8a88ffffff6eff22ccff88ffffff4dff026cfe0ffcfeccfdfe50fcfe02f",
  "ffffffefe22ddff31ccff104cfe00ccfef8g12/4dfe00ffffffeeafaffffbbf6eef6f6fa32f6fa22g14/ef",
  "67ffffffffef22fffffffeea3ff6ea22f6ea22fffffffeebaaf6fa23ffffffffe2fffcc8bff4effff4f12f",
  "f6c0fffec8afffd93ff4cf2g11/3ffcc02ffcc03ff4c02ff4c02ffffffff6f66ff4d02ffffffff6cff8fcc",
  "fa884ef28f4df2826cf6cfecfa8ffff2c06ef6eg10/3f3fcf2a0fcf3804cff806ef2aaffffff4cf2a2cdfa",
  "88ffffffefcfdecffedecfcedfcfcefeefcedfefcedeffcedecffedefffffffffefecfceffcfcfdecfcede",
  "cfcedg13/cfcedeffffff6e2ff2fc8ab8ffffff6ff6666c022fec8ab84d92f0g13/ef222cc0220cc03205f",
  "13314c022fffffff4c0222cd8aa8ffffff6c0f24ccfaacce8aaf4d03266c02ffec8aac4df2f45df337ffff",
  "fffef226cc0324ee33274c02244c022fffffff4c02264d0324ffffff6c1ff0ffffff4e56ff4d12f26c12ff",
  "ec9bffff92f0fcf2f2fffffffef3f2cc12f0cc13f04c1ff04c12f8ffffff4c12f2g121/c0f10fc9f88fe02",
  "0fff0203fe222ffcfa88fd8f40fff313fffffffef222fc0220fc0300ff0200fcf208fffffffdf223fd0200",
  "ffffff6c0f10cc8a884e020fffffff6cf20fec8bf8ffffff4cf20ffffffffef222fcf230cc03f04c02004c",
  "0209ffffff4c02224d0200ffffff6cff02ccfa8f4ef30f4df2026cf64fecffce4df242fcf212fffffffeff",
  "32ccf222fcf3024cff024cf20affffff5df3f34df2f2g12/cc8a89ffffff4d0203ec8a8fec8af9efaaebg1",
  "3/ef22fcc1221cc0301ffffffcc8a89ffffff5d1333ffffff"]

/-- Packed bitset 32 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask32 : Nat := sunMask% [
  "ffffff6e6f7fffffff6ee7ffeffffeff7fffffeffeffffff6ef777fffffffff777g13/eg24/eg10/dffdg1",
  "4/dff9ag22/bbg23/efdfffdffffbbfffffffdg22/efeeffffeg12/bffefeebbffffffeffebafffffffffb",
  "bfefefbg16/bbbfffffffffbfeg13/c5f5g13/efbabfffbbffeffffc7dd7f57ff337fffffffefabg14/c5e",
  "f7fc121ffffffffc9fffff377g11/dg27/9bbfffffffdffbfbfffffffffbbbdfdfffddfffddddffdfdffdd",
  "g14/df9fffffffff6fffffcbf8ffffffff8bbfff3g11/d7dffef3fafffffffff3bffe5fbffe8f96fffffff",
  "e57fdfffffffefbfbg20/bg11/bffbfff7g30/7bffffffffbg11/777fffffffff3fffff3f7fffffffeccfd",
  "fffffffff97fffdfb9ffff6ffef8abfffd75ffef65g10/7ffefffbfecff5feceeg15/c9bffef9f5fffffff",
  "fecfdfeeaffa6ecfffefcfdeffffffff8fb8fdff7d6g12/eff7fffcfffffffff6e4ffffeff3bfffffffd5f",
  "fag12/efffdfcffafcffffffeffebefffafffffa9fffffffdffb9g10/bbfffffbfcfffdcfffffffffabdff",
  "fffffffbfeefff9g121/df8fff5e86ffef8edaff3fffeffedeffffff5ff757fffffffff63fefcg10/efef7",
  "fe2f3ffffffffe9eg14/7f7fdfffffffcffeg10/77ffffdffdffffffdfffdg19/eff7dcffffffffd7g13/e",
  "ef57dfffffff7f6fdfffbbff7f8affdfbb9fffbg11/dfddfff673g12/dfffbg15/c65dffffffff3fffff8g",
  "119/cfdfcffbfecffbg16/9bdbffffffdg16/bffcfffffcfdeg20/dffeeg11/7f5fffcf9bf8ffffffddfff",
  "aff77g14/5fff93g12/ce5fffdcf794fcg18/76fefd9f9fffffff7g10/9ffffffefff9ag10/dcffff55g16",
  "/7bffffbfffff15g11/bg12/efff9fffffffffefffffffff6fefffefebg23/7g20/efa3ff7ffefffff2bff",
  "fffffffbaff7fffbffffffffe6fffffabff7g13/3fffefabfffff7ff7ff2g11/3ffff7fffffbbff6efefff",
  "ef2g10/76ff6f27g12/dfeffafbfffffffffefffffeffefffdfffffd5eff6g11/bg11/3f5fffffffffbbg1",
  "0/2ffffff9g11/dffffffeffcfffffcffeg10/deffdfffffffdeg14/efffffefdfffffffffeg17/cg16/dd",
  "g25/bbfdfff7g18/df5fffffffb77f7ff7fddfbfffffffff5ffbffdfbfffffff6f6ffffefaffeeeag10/72",
  "ffefeabf7ffff77ff3b7g13/eefbfeef3b76efef7fe633ffffffffefaff7f7f7fffffff6c7fffffffffced",
  "6ffeddafffffbffefdbfffff7f5fef2f6fffffffff3f3cfffffecf3f4ffffffff52f9g143/afeeaffffeaf",
  "bfffafffffafbfffffffffbfbg11/bffeffffefbffffeffffffafbfffffffffafbg12/eccfffddg19/6ffe",
  "fcffeg19/efe77ffffffdcc7f6fc6efffdfedffffffffc56feed477g11/5fdfffffcfffffcfffbafffeffe",
  "fffdeffff57fffa12g10/3g10/bf6fffffffffa3bfffffffffbfbeg17/ccdefdg15/effefdeg21/effffce",
  "g17/cdfddffffffff57ffffffff"]

/-- Packed bitset 33 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask33 : Nat := sunMask% [
  "ffffff6e6f7fffffff6ee7ffeffffeff7fffffeffeffffff6ef777fffffffff777g13/eg24/eg10/dffdg1",
  "4/dff9ag22/bbg23/efdfffdffffbbfffffffdg22/efeeffffeg12/bffefeebbffffffeffebafffffffffb",
  "bfefefbg16/bbbfffffffffbfeg13/c5f5g13/efbabfffbbffeffffc7dd7f57ff337fffffffefabg14/c5e",
  "f7fc121ffffffffc1fffff377g11/dg27/9bbfffffffdffbfbfffffffffbbbdfdfffddfffddddffdfdffdd",
  "g14/df9fffffffff6fffffcbf8ffffffff8bbfff3g11/d7dffef3fafffffffff3bffe5fbffe8f96fffffff",
  "e57fdfffffffefbfbg20/bg11/bffbfff7g30/7bffffffffbg11/777fffffffff37ffff3f7fffffffeccfd",
  "fffffffff97fffdfb9ffff6ffef8abfffd75ffef65g10/7ffefffbfecf75feceeg15/c9bffef9f5fffffff",
  "fecfdfeeaffa6ecfffefcfdeffffffff8fb8fdff7d6g12/eff7fffcfffffffff6e4ffffeff3bfffffffd5f",
  "fag12/efffdfcffafcffffffeffebefffafffffa9fffffffdffb9g10/bbfffffbfcfffdcfffffffffabdff",
  "fffffffbfeefff9g121/df8fff5e86ffef8edaff3fffeffedeffffff5ff757fffffffff63fefcg10/efef7",
  "fe2f3ffffffffe1eg14/7f7fdfffffffcffeg10/77ffffdffdffffffdfffdg15/7fffeff7dcffffffff57g",
  "13/e6f57dfffffff7f6fdfffbbff7f8affdfbb9fffbg11/dfdd7ff673g12/dfffbg15/c65dffffffff3fff",
  "ff8g119/cfdfcffbfecffbg16/9bdbffffffdg16/bffcfffffcfdeg20/dffeeg11/7f5fffcf9bf8ffffffd",
  "dfffaff77g14/5ff793g12/ce5fffdcf794fcg18/76fefd9f9fffffff7g10/9ffffffefff9ag10/dcffff5",
  "5g16/7bffffbfffff15g11/bg12/efff9fffffffffefffffffff6fefffefebg23/7g20/efa3ff7ffefffff",
  "2bfffffffffbaff7fffbffffffffe6fffffabff7g13/3fffefabfffff7ff7ff2g11/3ffff7fffffb3ff6ef",
  "efffef2g10/76ff6f27g12/dfeffafbfffffffffefffffeffefffdfffffd5eff6g11/bg11/3f5fffffffff",
  "bbg10/2ffffff9g11/dffffffeffcfffffcffeg10/deffdfffffffdeg14/efffffefdfffffffffeg17/cg1",
  "6/ddg25/bbfdfff7g18/df5fffffffb77f7ff7fddfbfffffffff5ffbffdfbfffffff6f6ffffefaffeeeag1",
  "0/72ffefeabf7ffff77ff3b7g13/e6fbfeef3b76efef7fe633ffffffffe7aff7f7f7fffffff6c7ffffffff",
  "fced6ffeddafffffbffefdbfffff7f5fef2f6fffffffff3f3cfffffecf3f4ffffffff52f9g143/afeeafff",
  "feafbfffafffffafbfffffffffbfbg11/bffeffffefbffffeffffffafbfffffffffafbg12/eccfffddg19/",
  "6ffefcffeg19/efe77ffffffdcc7f6fc6efffdfedffffffffc56feed477g11/5fdfffffcfffffcfffbafff",
  "effefffdeffff57fffa12g10/3g10/bf6fffffffffa3bfffffffffbfbeg17/ccdefdg15/effefdeg21/eff",
  "ffceg17/cdfddffffffff57ffffffff"]

/-- Packed bitset 34 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask34 : Nat := sunMask% [
  "ffffff6eg13/7g26/eef7g11/7f7g71/eg47/eg45/eg23/eg75/eg33/eg21/eg17/eg151/eg27/7fffef7f",
  "eg13/efffffffff6fffffffff7g107/7g41/7g23/7g17/7fffffffffefffffeg57/eg11/eg81/efeffffff",
  "fffefeg47/eg165/eg11/efeg21/eg158/7g11/7g68/7g248/effffeg11/eg36/eg70/eg11/eg35/7g102/",
  "eg42/eg37/7fffffeg11/7g14/eefeg38/effeg32/eff6g23/7g49/eg11/eg11/eg11/eg101/7g29/7ffff",
  "f7g37/eg28/7ffff77ff7g15/effffeef7ff6efff7fff7g26/6eg19/eg19/7g17/7efffffeefff6g155/eg",
  "55/eg40/eeg33/eg19/efefffffffffef7fefffeg77/efeg23/eg42/eefeg23/eg21/effffeeg40/"]

/-- Packed bitset 35 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask35 : Nat := sunMask% [
  "ffffff6eefffffffff6ee7ffeffffeg106/beg47/eg44/efffffeg17/effbffffffefffbbg45/bfeg14/7g",
  "15/effebg12/e7ff7f7g32/7ef7fe7g10/ebg49/bg10/bfbg62/6ffffffbfeffffffffafbg16/7fffef3fe",
  "g13/e7fffffafb6fffffffef7fffffffffefbfbg32/bffbg44/bg11/77g10/7g30/7g23/7ffffff7g13/ef",
  "ffbfffff7feg36/efffffebffffeg18/bfbbffff7g33/7g17/7g24/bfefffffffffefeg21/bg35/eg13/eg",
  "128/affffeaeffffaefag11/eg26/eg16/eeg11/bg15/7f7g12/eg55/efffffffff7g13/eg12/7f6ffffff",
  "fff7feffffffbbg41/bg16/7g10/7g125/efffeffffeeg49/efffffeg26/eg14/7fffefbbfeg11/eg18/7g",
  "17/ee7ffffff7f6feg18/76g14/7g17/efffbag11/effff77g22/bffffff7g48/6feg51/efabff7ffeffff",
  "feg10/bag15/effffffag23/ag12/ag16/7fffffbbffeefefffefeg10/7eg23/ag31/7eff6g23/3f7g21/2",
  "g163/7g20/7fffffffb77f7ff7g14/7ffbg12/6ffffffefaffeefag18/bf7ffff7g19/effbfeef3bf6efef",
  "7fef7g11/ag14/6e7g15/effag17/7fffff3g14/efffffeef3f6fffffffff6g145/efffffffffafbg43/ef",
  "bg23/eg14/eeeg29/effeg31/ee7f6feeefffffeg38/efffffefffbg12/efffffffffebg22/bfeffffffff",
  "feg11/bfbg18/eefeg51/eg17/eg13/7ffffffff"]

/-- Packed bitset 36 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask36 : Nat := sunMask% [
  "ffffffefefffffffffeee7fffffffeffffffffeffeg21/777g13/eg53/dffdeg47/efdg163/effffbbffff",
  "fffcfdfff5g13/effbg14/cfefffc339g57/dfbfffffffdffbfbfffffffffbbbdfdffffdfffddfdffdfdff",
  "ddg26/7ffffffffaffffffffdfffff3g11/dffffff3fefffffffffbbffe5ffffe9ff6fffffffe57fdg51/7",
  "g31/bffffffffbg11/77g41/7fffdfffffff7ffffffbffff77ffff6g11/7ffefffbfecff7fecg17/dfbg12",
  "6/dfdg14/efefffag14/dffb9g17/bfcfffdcfffffffffabdfffffffffbfeg133/e86ffffcefeffbffffff",
  "ffeg22/3fffcg10/efefffe2fbffffffffefeg18/dfffffffcffeg10/77fffffffdffffffdg23/efffdfff",
  "ffffffd7g13/eg14/6fdg13/dfffdg17/ddfff7g14/dfffbg15/e7ddg134/cffffffffefffbg19/bg23/bf",
  "fcg32/eg14/dfffcffffeffffffdffffeg18/dfff9g13/cfdffffdff9g22/efeg34/dg11/ddffff7g18/bg",
  "10/b5g38/eg11/eg60/eg17/eg16/6fffffeg17/3g35/7fffffbbffeefefffefag11/eg18/dfeffffbffff",
  "fffffeg20/eff6g25/5fffffffffbbg10/2g159/dfff7g20/5g16/ddg34/effffeefag11/2ffffffbg26/e",
  "ffbfeef3bfeefefffef3bg10/bg26/dfdg12/bffffdffffffff5fffbg11/bf7fffffffdfff5ffffffffdbg",
  "145/efeeafffffefffffag39/efbffffeg33/efcfffddg19/6ffffcffeg22/7fffffffdcd7f6fceefffdfe",
  "g32/dfffffdfffffdg16/effffdffffe9g11/bg10/bfefffffffffabbfffffffffbfbg19/cg24/dg22/eff",
  "ffceg17/cdffdg18/"]

/-- Packed bitset 37 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask37 : Nat := sunMask% [
  "ffffffeg12/ef7fffffffeg21/7f7fffffffff777g71/eg47/eg69/eg78/7g30/cfffff5fff7f7fffffffe",
  "feg15/cfff7fcf7g17/77g49/dg17/dg11/dffffdfdfffdg35/eg27/7fffff7feg13/efffffefff6ffffff",
  "fef7fdg51/7g30/7g22/7g18/7g22/7fffdfffffff7g11/7fffef7g11/7fffffffffeff7ffcg17/dg28/eg",
  "10/eg11/cfdff7g17/7g13/eg18/dg22/dg14/efeg18/dg23/effffefffffffffefdg12/eg125/dffffffe",
  "fefffffeg11/efeffffffdg17/eg18/eg154/dg22/dfff7g14/dg20/6fdg143/eg102/cffffeffffffdfff",
  "feg18/dg17/cg36/dg33/eg11/cffff7g17/7g12/7g189/eg26/eefefffefeg14/eg17/eg35/eff6g25/7g",
  "21/7g129/dg29/dfff7g18/dg16/7fdg35/effffeefeg25/7fff7g15/effffeef7f7eefef7fef7g26/eg11",
  "/eefefffffeg19/5fffff7g11/7dfffffeefff6fffffffffeg145/efefefffffefffffeg39/eg13/eg26/e",
  "fffffddg19/6g30/7ffffffffef7fffdfefffdfeg15/df7g14/dfffffdfffffdffffefffefffffffeffff7",
  "ffffefeg10/7g12/efffffffffeg33/eg19/efffffeg26/eeg40/"]

/-- Packed bitset 38 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask38 : Nat := sunMask% [
  "ffffff6eg10/6ee7ffefeffeffefffffeffeg26/7g10/efffeg37/eff9ffff65ffdf216fef2ffffff9cfdf",
  "fd7fcf2feg13/cffffffff36fcfff4fff2befffffffff3b7g120/7f7g15/6ff23ffcbaffefffd87df7f5g1",
  "8/ccg11/cfa11cc329affffffffb3bg13/eeffdfef9f99ffffffcd9a9bffffffefdfbfffffffccfafbg12/",
  "df9fffec9f99eefebbddffdg26/efffffeff98fff3ffffffb2feg13/7fffef3fag13/efffffefb9affffff",
  "fef7fefffffffefbbbg19/ddg10/d9bf3ff33g11/7f5fff3fbg20/bbfbfdfbf5fdf7g11/7f3g13/eff7fff",
  "ffff6ff33ffffffffef6ffeffffa7ff777fff27ag18/eef33f6efa32g15/bb3g124/dfdfff9dcfeedffffe",
  "beefbaffffaf9fffffffcffa9eg14/bfbfcfff9cffffffcfaabeffffffffabbeg128/8f9ffe8effff8e9af",
  "f9g11/df57ffff9bg14/8g10/efe13fe26bffffffffea6g14/7f7f5fffffffcffeffffffff6f77fffffffd",
  "ffffffdg19/5fffeffffe4ffe5ccfd7feg11/eg12/6f4fdfffffff6fcf1f5ff317efcaffefffffffdfdd5f",
  "ff5g13/df5fbfcfc71f4ffaf4cfc7deffffffffe2bg123/5fffceffff4e9afffffffffe12ffff9ffffffff",
  "f5ff7g14/ce1fffffd3ff4ffag15/ef6g16/4fffcf8f9cffffff4d8f96ffffffff9fbfffffff5df79g13/d",
  "c0fffff87f46cffb4cc56deffffffffe6b6g12/7fffffdfff9dffffffcfff9b6ffeffffffddffff7dg18/d",
  "fffbfdfff11ffffffeffeg26/eg11/6fef7fffffff6fe7g18/7g25/7ffb3fffa3bfffffffffbbbg14/e7ff",
  "feeafff6fffff6fbaff6e2fffefag12/bg14/ee2fffefbbff6efaffee6ag10/eeg14/6fffdfefffbafffff",
  "f6ff6bg16/7d56ff6g18/bffff390ffffffeffabg10/ab6g127/ddfffffffff7fff77g13/dfff5g20/5fff",
  "dffffd7fff77dddg27/6f4f7ffeffffee8affedc3367f02ffefcfbcg25/e8fbfeeb3b76cfa34ec02bg25/6",
  "e7fffffffffced6ff4d9aff6cbaffff9ffffff7fdfcf2feg18/ccf3f04ffff2ffd2fafffffffeb2fag122/",
  "dfffff9fdbffbffffffffbg10/d9fddfddffffdg14/dfffffdbfdbffffddfdffdbg11/bg14/cfffdc8fff5",
  "ecf3fffffff7cf6ffff8ff8g30/dc87f45cfe3fdc06bg29/dfdfff9fcefb9fcdff9efdfeffeffffefdffdf",
  "fdfe9g20/cfb9afeffbefefabafffffffffbfbg19/caff9fffffffda2d7ecaag32/ccg16/ccaafbfffffff",
  "fb7b3ffffff"]

/-- Packed bitset 39 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask39 : Nat := sunMask% [
  "ffffff6eg10/7ff7ffeffffeg38/7g10/eg56/beg11/eg11/eg22/beg146/7g15/efffbfffffffeffffe7f",
  "fff7g19/eg15/7fe7ffeffffffffbg49/bg10/bfbg22/bg38/efffffffffeg27/7fffef3feg13/efffffff",
  "bfefffffffef7fefffffffefbfbg32/bbfbg15/7f7g27/bg11/7g41/7g14/effffafff77ffff37ag22/7fe",
  "g20/bg143/ebeg10/bg10/bbg17/bg16/efeg11/eg128/afffffbfffffaffag23/bg14/eg10/efff7fe6g1",
  "0/eaeg14/7f7g59/7fffeffffeg23/eg12/7f6fffffffff7ffffffffbbg41/bffff73f7ffef7ffe7feffff",
  "ffffeg129/efffff7fbbg16/bfffffffff7ff7g47/6g16/7fffefbffeffffffeffffeg18/7g18/e7ffffff",
  "7f6feg19/6g14/7g17/efffbbg16/7g23/bffffff7g48/7g59/7g19/bbg15/e7fffffag21/efag29/7ffff",
  "fffffeeg18/eg33/efffbg18/7eff6g24/b7fffffffffeg11/ag163/7g20/7fffffffff7ffff7g30/6f6ff",
  "ffeffffffbbfffffbbfffffffefefbg26/eefbfeef3bf6efef7feeeg26/6e7g15/effag17/7fffef2feg18",
  "/eef3f6fffffffff6fefffffffefafbg230/eg32/eg31/ef7f6fefefffffeg44/efffbfffffffeffffefff",
  "ffffffebg22/bfefffffffffefefffffffffbfbg19/eg53/eg17/eg13/7ffffffff"]

/-- Packed bitset 40 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask40 : Nat := sunMask% [
  "g18/7ff7g46/7g55/dfffff5g17/ddfdffd7fdg17/dffffffff77fdfff5g156/7fff7g12/d7dfff5g18/dd",
  "g14/55fdffdg29/dfffdfddffffffdddfdfffffffffdg34/dffdffffffffdg38/dg12/7g21/7g24/dg10/7",
  "g33/ddg11/dff7g15/7f5g31/dfff5fdf7g11/7f7g24/7ff77g19/7fff77fff7g24/7f7g369/dfffffffff",
  "dfdg15/df57g20/dg14/7g32/7f5g30/dffffffdg19/5fffffffff5fff5g33/5fdfffffff7fdf5f5fff5g1",
  "5/dffd5g17/dfdfffdff75f7ffff5fff7g11/7g124/5fffffffff7fdg17/dg27/df5fffffffff5g37/5g15",
  "/5fdfd7ffffffffdg27/dd5ffffff7f5fdg19/7g24/dfffffffdfffdg17/7g19/dfffffdfff7g49/7g59/7",
  "fff7ffff7g138/dg13/7g23/7ff7g23/7d5g23/7g157/dfff5g20/5fffdffffd7fff7ffdg154/dddg11/df",
  "fffff7fdfdf7g21/df7f5dffff7fff7g11/7g124/dfffffdfdg23/ddfdffddg34/ddfdg30/dffffddg26/d",
  "g31/df7fdfdff7ffdf7g36/dfffffdfddffdg14/dffdffdg23/dg47/dfffdfffffffdfff7g37/dg17/dg13",
  "/7f7ffffff"]

/-- Packed bitset 41 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask41 : Nat := sunMask% [
  "g18/7g49/7g55/bg23/bffffffffdg17/dffffffffbffdfffdg138/7g35/7g23/ddg11/dfb9ffdfb9g10/b",
  "g137/3g29/3fbg21/bdbfffffffff7g65/7f7fff7g23/bfbfffbg19/3g27/77g19/7fff77fff7g23/77g20",
  "9/bfffffbg22/bg169/bg14/9g49/dfffffffdg22/dffffffdg19/5fffffffffdffffdg30/7f7fdg11/dg2",
  "5/5g23/dfff5g10/7g136/5fffdfffff5fbg45/df5ffffffbffdffbg34/5g29/9fbg25/df5ffffffffdfff",
  "fbdfff7dg10/7f7g18/dfffbg29/7g19/dfffbfdfff3g49/7g62/bbg16/bg126/dg40/7g18/bfffff99fff",
  "ffffffbbg12/7g161/7g20/5ffffffffdfffffffdg28/7f5f7g27/dffdg33/7fffdfffdfdf7g28/7ffffff",
  "fffdfd7g16/9ffffff7fffdf3g20/ddf3f9dffffbfff3fbfffffffff3fbg130/dfffbg19/dg41/dfffffdg",
  "27/dfffddffff7fff7g18/9g30/ddfffffdffbffdffbg31/dfffdg104/dfff9g49/dg17/dfbfbfffffffff",
  "7f3ffffff"]

/-- Packed bitset 42 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask42 : Nat := sunMask% [
  "ffffffeg11/eee7ffeffffeffffffffeffeg37/eg41/effffffffdffdffdeg19/cfffeg13/effffffffbef",
  "cfffcfffffeg150/effe7fffbbffeffffcfdfff5g31/cfefffc7edefffffffffbg18/dg27/dfbfffffffdd",
  "fbfbg12/df9ffffddff9fffffffdffdg35/9ag33/3fag13/efffffefffafffffffef7fefffffffefbfbg35",
  "/7g17/7g26/bffbg51/77g10/6g12/7ffff6g20/eeff7ffefeg144/dfdfff9g10/efefffaffffffdffffff",
  "fcffedeg16/bfcfffbcfffffffffefefffffffffbfeg133/e8effffcefeff9g20/bg14/8g10/efeg15/efe",
  "g18/dfffffffcffeg10/77fffffffdffffffdg19/5fffffffffdffefcffdffeg26/6fdfffffffffefdfdff",
  "7dg18/ddfffdg22/77g10/7feg134/dffffefffffebbg10/9g18/7g16/9fffffd3g21/ef7g16/4fffcfefb",
  "effffffcfffdfffffffff9fbfffffffdff79g13/de0fffff87f4feg19/6feg18/dfff9fffffffcfffdg11/",
  "ddffff7g25/dfffb1fffffffffeg38/efeg78/bg126/dfefffbbfffffffffeg20/eff6g18/bfffff91ffff",
  "fffffeg11/bg159/dfff7g20/5fffdffffdfffffffddg27/ef6ffffeffffeeeeg11/6g33/eeffffff7f7fe",
  "fefefe76g28/7fffffffffdfd7g11/bffffdffffff7fdfdf3g21/df3f1ffffffffd7g11/3fbg130/dg23/d",
  "fffdfdfffffdg20/dbfdg11/dg27/cfffddg19/6ffffcffeg31/cc7fefcfefffdfeg30/dfdfffdfdfff9fc",
  "fffdfffffffeffffeffffdffffe9g20/efbbafefffffefefefffffffffbfbg19/cg11/df7f7g37/eg17/cg",
  "13/7ffffffff"]

/-- Packed bitset 43 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask43 : Nat := sunMask% [
  "g20/ag17/effeg21/773ff7f77ffbg14/ag14/bg19/8ffffecg10/bffffff9dfffffefdfffeg11/efdfffc",
  "fffbaffdffbcfffeeefffffffffaeg126/dg20/bbg10/eff4g16/aeffffffff3f0fffebaefffa8efffffff",
  "ffbfeg16/c9ffff8bg15/bffffdf89fffffffdfeg11/babfffffffddf99fffaa9fdffddg14/bfbg12/dfff",
  "ffffff3g29/7eefffffffff3aeffffe4fff396fffffffff7ecfffffffff3eg40/bfffffffbfffbf3g17/3f",
  "f7ff7ffbbfbg21/bfbff3g13/eg10/66g28/6eg10/7g11/77ffffeg18/7g17/cfffffaffffa9g10/bfffff",
  "fag23/bffdg13/abffffebg10/bffffffbg11/5dffff9fff933g15/dfddfffffffdf7f7fffffffff77ffdf",
  "ff5ffb737fffffffdf7ddfffffffffbffffb73g129/8eg10/8g11/8ff8fff7f7g14/cffcfffffffffefeg1",
  "5/6ffffbg11/dfdfffffffffce2g15/dfbg27/4g12/eeg21/773fffffffff6fcg11/dg21/effcfff7f7g10",
  "/eeffff77ffff44fffffffff6feg10/eg123/0ffefffffeffaag10/8bfffffffbfffff2fffefefffffffff",
  "bf2ff4ff6fffbf2ffcbfbfffag11/afaff7g11/0ffcg26/8fag10/7f7g14/4ff4ff0786fffffffff6ccfff",
  "ffffff6eeffffbg17/ag23/eg10/eg12/ag11/3fffffbffffeg18/7fffffffffafefffffbfffefefffffff",
  "ffabg29/bag15/ebag16/bffffffbg122/dfffbfff3g29/6g21/dfff1fffffffffag11/bg124/7g23/dfff",
  "ffdffffff7g17/777fd5f7ffffffdfffffffdf7g28/6f7fffffeeg50/7f7fff77f7fffeeefff6g11/7g16/",
  "7ffdffffffffd7g11/bffffdffffff3f3fdf7f7fffffffff3f7fffffffdf3f1fddffbfff3f9fffffffff3f",
  "bg127/dff9fffffdg17/9fff9fdg17/bffdffffffbfbfffdfbfffffbg15/bfbfffffffff8ff8fdefeaffff",
  "eg10/bffff8ff8fffffffff6eg10/b2ffdff74fdabfbfdcaaffdfaa9g15/7g12/4affff8g23/ceffffffff",
  "f6g12/3afffffffdf302ffffaefff2aafffffffff3fbg19/deg17/bfffffbfffffaaeg16/b2ffdffedg13/",
  "dfafdfffffffff7ffffffff"]

/-- Packed bitset 44 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask44 : Nat := sunMask% [
  "g20/eg17/effeg47/eg67/dfffeg22/bffdfffcfffffeg158/bbg13/dg33/bbffffafefffffffffbg41/bf",
  "fffdg10/dg27/bfffffdfdfffdg39/3g29/7feg23/6fffffffff7fcfffffffffbg41/bg40/bbfbg21/bg29",
  "/77g28/6g23/77g23/7g23/bffffag11/bffffffbg40/abg16/bg244/ceg10/cg14/dg20/cg12/eg17/6g1",
  "6/dfdg10/eg16/dg29/5g12/eg34/6fdg36/dfff7f7g33/6feg134/0ffffffffeffabg10/8bfffffffbg26",
  "/4ffffffbg23/bfag14/0g29/bfbg10/7f7g14/4fffff2fb6g21/6feg22/bg59/bg10/eg40/eg11/eg48/b",
  "g17/bg133/bg33/6g25/3fffffffffag11/bg184/5g16/dg30/6g65/77f7fffefefff6g28/7g11/d7g11/b",
  "ffffdg10/df7f7g21/3f3fffffffff3fdfffffffff3fbg230/8ffffdg24/8ffag32/affffdefbffdfeg30/",
  "dfffff9g23/defffffffffeg23/bbbffffbefffafafffffffffbfbg19/deg17/bg75/"]

/-- Packed bitset 45 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask45 : Nat := sunMask% [
  "g20/ag17/effeg26/7f7g18/ag39/eg18/bffffffffdfffeg13/dg11/dfffcfffefefffffffffag192/7ff",
  "ffbbffffa9g10/bg127/dfffffffff3g29/7feg22/defffffffff7feg147/6g29/6g23/7fffffeg36/dfff",
  "ffbffffag18/bg40/bbffffebg10/bg18/7dfffffffff33g18/dfffffffff7g23/7g11/7g196/eg14/eg34",
  "/dfffffffffeeg46/6g12/eg34/6fdg11/dg28/7g18/7fffff5g10/6feg134/7g11/bg30/eg16/7g12/bff",
  "fffeg11/bg16/6g29/bfbg27/6g18/6g11/6g24/bg59/7g10/eg36/bg64/bbg16/bg167/6g25/dffffffff",
  "fag195/d7f7ffffffdfffffffdg30/6f7g59/7ffff7g11/6g28/7ffdfffffffff7g27/df7g23/7fdfffffb",
  "fff3fbfffffffff3fbg127/dffdg23/dg26/dg48/aff8fdfffag23/8g31/dfffffdfebffdfebbg34/dg24/",
  "eg31/dffdffffffefffefeg56/bg28/dg31/7ffffffff"]

/-- Packed bitset 46 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask46 : Nat := sunMask% [
  "g20/eg20/eg28/77g17/eg34/bg50/dg11/dfffffffeg11/ag160/eg31/7fffffbffffag11/bg127/dffff",
  "fffff3g29/7feg17/7g15/7fcfffffffffbg137/7g96/dfffffbffffb9g17/bg26/dg13/bbffffeg11/bg2",
  "68/effafffff7g14/effcg76/bg40/eg34/6g42/7f7g17/7ffff7g10/6feg134/6ffefffffeffeg20/bfff",
  "ffbfffeg16/6ff6g15/ag11/bfbg14/6g42/7f7g14/6ff7g15/6g11/6g59/eg24/7g10/eg36/bg64/bbg16",
  "/bg137/3g29/6g35/ag196/7f7g14/dg30/6f7g57/7f7g16/6g28/7ffdfffffffff7g23/bfffdf7g27/dff",
  "fffff3fdfffffffff3fbg130/bg23/dfffbg22/dg48/aff8fffffeg23/9fffffffff6g15/dff75fffffffd",
  "ffbffdfaf9g29/eg29/eg45/efeg62/aag21/dfffdg27/7ffffffff"]

/-- Packed bitset 47 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask47 : Nat := sunMask% [
  "g41/eg22/77ff7g20/eg34/ag36/eg11/eg10/effdfffcfffffeg190/aeg16/affffffeg11/eg46/ddffff",
  "fffdg33/dfdfffdg70/eeg10/bg12/6g11/cg10/eg72/bff7g163/afffffbg17/eg41/bg294/7g14/dg47/",
  "dg11/dg47/5g13/eg33/7fdg42/7g35/eg134/7g11/bg20/bg23/7ff7g32/bg14/7g29/bfag12/7g14/7ff",
  "fffffeg23/eg23/bg23/eg23/ag51/bfefffffbfffffeg41/ag228/7g202/77ff5g16/dg30/7fffffffeeg",
  "59/7g38/7g40/dfff7g11/7g11/7g11/dg11/bg178/bg51/9g32/cg37/ddffffdfffdg34/bg23/eeg22/ba",
  "g16/aefffffag11/bg70/2fffffeg37/"]

/-- Packed bitset 48 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask48 : Nat := sunMask% [
  "g20/e7ffffffeeffffffffefeefffffffff7f7fffffffff777ff7g20/eg14/efeg14/eg11/dff8eg19/dg1",
  "1/effeefefffffffffefcfffcfffffefffffffeffeg125/4g21/bbfffffffffdfff5fef2a6fffffffeffae",
  "g13/cbafefc32fefffffffcf7feff732g34/bffffdffdfffffffdfbfbg14/dffffffffbffdffdfdfffdg26",
  "/7fdfffffaeff9bg10/bg11/dffffff3eefffffffffbbfff5fefff3ff6ffffffff57fcfffffffffbeg33/7",
  "ff3fffbg17/7f7g11/bff7fffffbbfbffbbffff37g11/bffff3g11/df5fffffffffd7fffdff5ffffeffffd",
  "effffd75ffcf6dg10/7fffffffffef77ffcg17/dff7fffffdfffffffffcffffeefaafe8affff4f46fffaff",
  "ffcfecfddf7g14/eff73fecg10/ecafffefffafffffffdfbfbg241/eceffffdffbffcffffffefcffffffff",
  "f7f7g11/affcg10/efef9fe66fffffffffef6g16/dfdg10/6g16/dg13/dg10/7ffff7fffff776ffffeffff",
  "77g11/eefff574fffffffff6fcg15/7fd7g16/5dfff7d7g10/eeg20/e6fcg10/efffeg119/6fefffffeefe",
  "g21/bffff77fff3fffffffffef3f2ff6ffffe77efffffffffe7fefffffffef3fafff36fffffffffcffffff",
  "faeffafffffffaeffdg35/cfffffffag22/eeeffff8g17/9bg10/82fffeffffffccg19/effaag10/b3ffff",
  "fffefeg18/dfffffffffeg11/efffffefag35/ag16/effffeg12/eefffffbfffffffff6ffffceg17/8ffff",
  "ffeg11/ag16/5fffff3bfffe8afffcfag11/effff6bg12/dfffffabg10/a3fffffffffe8g10/6eg10/bg11",
  "/3a3fffff9fffag11/2efffffdg123/efbg21/8eb9fdf7f7g16/efff5fffffbbabffbbfbfd82g11/2fbffc",
  "bg15/effeffeeeg51/e77e7fefefefe67fffffffffef66fffefeg21/dg12/bffffdffffffff5fdfbf7ffff",
  "fffffbf3ffdfffff7ff3fffffffddbfdfffffffffbfbg127/effeffeeaffffffaffffafffffeeg11/bg11/",
  "bffeffeffefbaffffafffefag12/efffebbfffffffffcffffdfffbg15/affff8ffag21/b3ffffffffeb3f2",
  "fc8ffffdfeg15/d13g18/bffffffffdff4ag10/cefdff5ffffe9ag10/3ffffffffefb2afcfffffefafafff",
  "ffffdfbfbg19/cg11/ddfc7ffffffffdeg21/eff6ffeffeg37/"]

/-- Packed bitset 49 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask49 : Nat := sunMask% [
  "g20/e7fffffffeg21/7f7fffffffff777g38/eg28/dffdg48/eg148/7g32/dfff5fef6f6fffffffeg17/cf",
  "ffffc77g16/777g39/dg29/dg11/dffffdfffdg26/7ffffffffeg26/dffffff7feg14/5ffffffffeffffff",
  "ff57fdg104/77g16/7g13/dfffffffffd7fffdffdfffffffffdfffffd75ffef6dg10/7fffffffffeff7ffc",
  "g17/dg18/cg10/ecfffffcfdffffeffffcffdfdff7g14/eff77ffcg10/ecefffeg11/dg245/eceffffdg12",
  "/efcg26/cg16/eeg137/6fdg17/dg17/5dfff7g35/6fdg14/eg119/effffffffeg50/eg47/dffffffffeg1",
  "1/eg38/dg37/dg29/deg10/dcg19/eg15/7g28/dfffffffffeg11/efffffeg89/6fffffeg24/eg11/eg16/",
  "7fffff7ffffefefffefeg16/6g13/dg29/dg10/6g25/7g28/dg152/dfff7g20/5g16/ddg34/efffffefeg5",
  "1/ef7f7fffffffef7g58/dffffffff5fffff7g11/7ffdfffff7ff7ffffffffdg148/efeg11/eg39/eg13/e",
  "g28/cg24/effffcg25/7ffffffffef7f7fdcffffdfeg15/dd7g31/eg10/deffff7ffffedeg10/7g12/efff",
  "ffffffeg33/eg25/eg27/eg40/"]

/-- Packed bitset 50 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask50 : Nat := sunMask% [
  "g20/e7ffffffeeffffffffefeeg21/777g23/eg14/efeg26/dffcg35/eg12/efdfffcfffffeg158/bbffff",
  "fffffdfff5fff2a6g10/ag14/dfafffdf3fefffffffdf7ffff776g39/dg12/bfbg14/dffffffffbfffffdf",
  "dfffdg26/7g23/bg11/dffffff3eefffffffffbbfff5fefff3ff6fffffffff7fcfffffffffbg37/7g35/bf",
  "fffffffbffbg26/3g13/dg10/7g24/5ffff6dg10/7g11/77ffdg17/dffffffffdg22/effffffcg11/effdg",
  "37/efffffffbfffffffdfffbg242/ceffffdfffffeffffffffcfffffffff7f7g14/cg12/ef9fff6g11/eg1",
  "24/6fcg17/d7g17/dfff7f7g10/eg22/6fcg14/eg119/effffffffeg23/bfffff7fff7g11/7ffffeg18/7f",
  "efffffffff3fafff7g10/cfffffffaeg50/cfffffffag22/efeffff8g17/9g11/cg11/cdg22/ebg10/b3ff",
  "fffffffeg18/dfffffffffeg11/efffffefeg52/eg17/effffffbfffffffff6fffffeg17/ag35/7fffff3b",
  "ffffeefffffag11/eg18/dfffffabg11/7g21/6eg23/b3fffffffffag11/bffffffdg152/dg24/5g16/dg1",
  "8/dg19/efffeeg52/77f7fffefefff7g11/7g28/dg12/bffffdffffffff5fffbf7fffffffffbf7g11/3fff",
  "ffffffbg11/bfbg135/bg11/bg41/bg11/bg28/cffffdg24/8ffag22/3fffffffffbffffdcffffdfeg15/d",
  "17g18/bg11/4eg10/cefffffffffe9g11/3g10/b2afffffffffafafffffffffbfbg19/dg11/dffdg35/eff",
  "fffeg37/"]

/-- Packed bitset 51 in the quad geo3r03neg y certificate. -/
noncomputable def certificateQuadGeo3R03NegYMask51 : Nat := sunMask% [
  "g28/eeg10/eg12/7g10/77g23/eg16/eg26/dffcg20/dg14/eeg11/eg11/eg10/eg147/bg14/dfffff6g11",
  "/eg23/eg11/eff7f2g39/dg38/bfffffffdfffdg26/7g11/9g11/bg11/dfffffffeeg10/bfff5ffffffff6",
  "g11/cg10/eg33/7ff7g35/bff7ffffffffbg26/7g13/dg35/dffdffdg23/7ffdg26/dg29/eg11/eg303/df",
  "ffffdfffffdffffffffcg11/7g14/dg47/dfdg27/dg13/dg15/7fffffff7g27/5f5fffffffff7fdg15/7fd",
  "7g17/dffffd7g35/eg134/7g32/bg23/7ff7g32/bg14/dfffffffaeg10/eg39/dfffffffag23/eeffff8g1",
  "7/bg11/eg11/eg23/ag11/bg59/eg35/ag41/bg126/bg59/3g176/dg29/5g16/dg38/eg60/7g28/eg39/df",
  "fffffffdfdfff7g11/7g11/3g11/dg11/bg230/dg29/9g40/ddffffdg17/d5g19/bg11/ceg10/ceg22/bg1",
  "1/aag11/ag11/bg31/dg38/6fffffeg37/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3240/"])
private noncomputable def m2 : Nat := certificateQuadGeo3R03NegYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo3R03NegYMask1
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := (sunMask% ["g3240/"])
private noncomputable def m5 : Nat := certificateQuadGeo3R03NegYMask2
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := certificateQuadGeo3R03NegYMask3
private noncomputable def m8 : Nat := certificateQuadGeo3R03NegYMask4
private noncomputable def m9 : Nat := certificateQuadGeo3R03NegYMask5
private noncomputable def m10 : Nat := certificateQuadGeo3R03NegYMask6
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := (sunMask% ["g3240/"])
private noncomputable def m13 : Nat := certificateQuadGeo3R03NegYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3240/"])
private noncomputable def m15 : Nat := certificateQuadGeo3R03NegYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo3R03NegYMask9
private noncomputable def m16 : Nat := certificateQuadGeo3R03NegYMask10
private noncomputable def m17 : Nat := certificateQuadGeo3R03NegYMask11
private noncomputable def m18 : Nat := certificateQuadGeo3R03NegYMask12
private noncomputable def m19 : Nat := certificateQuadGeo3R03NegYMask13
private noncomputable def m20 : Nat := certificateQuadGeo3R03NegYMask14
private noncomputable def m21 : Nat := certificateQuadGeo3R03NegYMask15
private noncomputable def m22 : Nat := certificateQuadGeo3R03NegYMask16
private noncomputable def m23 : Nat := certificateQuadGeo3R03NegYMask17
private noncomputable def m24 : Nat := certificateQuadGeo3R03NegYMask18
private noncomputable def m25 : Nat := certificateQuadGeo3R03NegYMask19
private noncomputable def m26 : Nat := certificateQuadGeo3R03NegYMask20
private noncomputable def m27 : Nat := certificateQuadGeo3R03NegYMask21
private noncomputable def m28 : Nat := certificateQuadGeo3R03NegYMask22
private noncomputable def m29 : Nat := certificateQuadGeo3R03NegYMask23
private noncomputable def m30 : Nat := certificateQuadGeo3R03NegYMask24
private noncomputable def m31 : Nat := certificateQuadGeo3R03NegYMask25
private noncomputable def m32 : Nat := certificateQuadGeo3R03NegYMask26
private noncomputable def m33 : Nat := certificateQuadGeo3R03NegYMask27
private noncomputable def m34 : Nat := certificateQuadGeo3R03NegYMask28
private noncomputable def m35 : Nat := certificateQuadGeo3R03NegYMask29
private noncomputable def m36 : Nat := certificateQuadGeo3R03NegYMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo3R03NegYMask31
private noncomputable def m37 : Nat := certificateQuadGeo3R03NegYMask32
private noncomputable def m37c0 : Nat := certificateQuadGeo3R03NegYMask33
private noncomputable def m38 : Nat := certificateQuadGeo3R03NegYMask34
private noncomputable def m39 : Nat := certificateQuadGeo3R03NegYMask35
private noncomputable def m40 : Nat := certificateQuadGeo3R03NegYMask36
private noncomputable def m41 : Nat := certificateQuadGeo3R03NegYMask37
private noncomputable def m42 : Nat := certificateQuadGeo3R03NegYMask38
private noncomputable def m43 : Nat := certificateQuadGeo3R03NegYMask39
private noncomputable def m44 : Nat := certificateQuadGeo3R03NegYMask40
private noncomputable def m45 : Nat := certificateQuadGeo3R03NegYMask41
private noncomputable def m46 : Nat := certificateQuadGeo3R03NegYMask42
private noncomputable def m47 : Nat := certificateQuadGeo3R03NegYMask43
private noncomputable def m48 : Nat := certificateQuadGeo3R03NegYMask44
private noncomputable def m49 : Nat := certificateQuadGeo3R03NegYMask45
private noncomputable def m50 : Nat := certificateQuadGeo3R03NegYMask46
private noncomputable def m51 : Nat := certificateQuadGeo3R03NegYMask47
private noncomputable def m52 : Nat := certificateQuadGeo3R03NegYMask48
private noncomputable def m53 : Nat := certificateQuadGeo3R03NegYMask49
private noncomputable def m54 : Nat := certificateQuadGeo3R03NegYMask50
private noncomputable def m55 : Nat := certificateQuadGeo3R03NegYMask51
private noncomputable def m56 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [8094]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 30 m1 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [36315, 74516, 8107, 58950, 58965, 20211, 69, 74570, 115813, 25760, 35511, 76709, 236044, 31739,
    20520, 36349, 33227, 59080, 184932, 70018, 207, 20232, 168017, 81907, 74591, 31885, 32335,
    28496, 36553, 185600, 29100, 25811, 102572, 20719, 75840, 52128, 380, 223952, 228193, 207904,
    20489, 28558, 104458, 52061, 36430, 8876, 59465, 20748, 8820, 197440, 207941, 36515, 52359,
    8833, 1167, 50922, 3117, 144435, 39701, 154621, 38906, 138229, 52520, 36493, 116357, 21171,
    144459, 21272, 204649, 249762, 239362, 123838, 136744, 28807, 76906, 38735, 104164, 120075,
    36690, 110018, 9642, 10001, 80247, 21484, 100408, 96187, 208101, 180753, 110125, 102699,
    39763, 47256, 217669, 39752, 26344, 984, 21541, 21101, 85339, 79203, 39539, 36651, 145678,
    166094, 163279, 206337, 33239, 85386, 79700, 261553, 116395, 236567, 245118, 163494, 157777,
    75316, 2212, 223383, 53586, 100754, 71482, 224426, 95309, 21835, 123455, 80879, 138315, 11102,
    120679, 3462, 79378, 146920, 123617, 306270, 131595, 166554, 96147, 146984, 54650, 268092,
    179236, 22959, 102663, 198447, 234916, 158157, 22309, 151972, 172211, 135870, 3320, 221674,
    53430, 266413, 61958, 71297, 61977, 86834, 80595, 236582, 85878, 169536, 62008, 146906,
    248146, 154058, 46087, 29625, 60629, 75417, 171893, 53676, 154396, 198967, 50966, 168965,
    228335, 116263, 49603, 169304, 30234, 248699, 94569, 199838, 230277, 124650, 229361, 54909,
    30364, 29824, 3784, 265416, 279509, 224642, 111547, 167324, 224663, 48968, 263427, 138703,
    244595, 61649, 111092, 5005, 96620, 4292, 5040, 40924, 107994, 165755, 146433, 175582, 223618,
    185526, 93507, 246310, 4438, 4454, 120862, 112056, 217515, 172375, 29717, 23389, 251904,
    242044, 266089, 40609, 97179, 94243, 4872, 34225, 208288, 295000, 34317, 158781, 37045,
    276379, 230507, 105159, 146322, 87262, 41755, 225022, 102437, 26813, 261654, 232452, 236086,
    218002, 81021, 118770, 243913, 235084, 158633, 175671, 13429, 107705, 199098, 107958, 242204,
    193493, 299858, 138773, 232526, 301843, 291859, 244776, 143072, 155322, 22805, 105351, 72280,
    91697, 147289, 169466, 41043, 12684, 147312, 111978, 72329, 97693, 91743, 118654, 152706,
    87407, 62974, 46518, 63006, 123492, 75022, 119142, 62135, 53727, 111446, 107786, 111470,
    172094, 142546, 213694, 12235, 193479, 192894, 80937, 205098, 191369, 87326, 81035, 63886,
    80765, 208590, 124478, 103466, 232262, 117362, 109477, 12444, 152522, 105366, 156801, 83338,
    259642, 94397, 224686, 103058, 87182, 41155, 55741, 112766, 221924, 211437, 312884, 228532,
    242728, 15540, 198211, 137585, 303124, 194837, 312899, 128507, 223999, 92899, 141951, 6115,
    165963, 192033, 306942, 122236, 94330, 240730, 252170, 42895, 133339, 242837, 312915, 42938,
    170461, 81501, 172961, 246760, 94926, 240506, 113116, 306032, 287820, 292016, 269867, 276653,
    216643, 6685, 265148, 6715, 195004, 312928, 43491, 296238, 214097, 28069, 239634, 126130,
    166351, 254903, 254919, 153159, 180836, 286805, 312949, 195138, 66917, 197299, 160581, 276193,
    276956, 260575, 204498, 67173, 246989, 121858, 295366, 302070, 259937, 149047, 283169, 6901,
    312968, 122828, 117618, 136427, 149091, 113552, 226519, 160903, 67352, 7146, 31187, 143583,
    187286, 201524, 201538, 129659, 229918, 226578, 265886, 247088, 305540, 307097, 182736,
    126670, 113859, 283030, 312983, 161227, 113978, 307136, 67736, 57098, 289504, 57192, 260597,
    226829, 161352, 67901, 16867, 313002, 313018, 137720, 260872, 47840, 306628]
private theorem eq2c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [134290, 313024, 203945, 28201, 122885, 275361, 287371, 16996, 279846, 177493, 265245, 305680,
    134379, 187619, 84560, 241499, 313052, 313060, 313085, 288740, 114564, 288019, 7796, 290600,
    313100, 44449, 177690, 38292, 17419, 285683, 164930, 195823, 279915, 44699, 258437, 177833,
    127158, 313119, 292383, 268658, 149950, 142503, 84724, 296376, 312320, 278839, 161983, 223343,
    298559, 210420, 18129, 313123, 313141, 58365, 179954, 313152, 101932, 162262, 127364, 31511,
    262856, 271403, 298419, 211746, 127551, 309748, 162476, 313172, 202592, 167893, 90669, 196050,
    18786, 45049, 291363, 106898, 202697, 223656, 290767, 303416, 227543, 58594, 99611, 255904,
    313190, 162654, 74238, 290651, 279386, 313205, 313229, 19138, 196181, 19252, 108716, 162693,
    313237, 293841, 69388, 227747, 313253, 167972, 178515, 104036, 101976, 265128, 234660, 284228,
    210821, 19538, 304914, 313267, 272193, 227907, 46951, 227927, 45466, 306587, 286039, 74384,
    313286, 127955, 180200, 234764, 188912, 173598, 95619, 123092, 100052, 293947, 69775, 120254,
    107414, 273861, 100170]
private theorem eq2c450 : m2c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [8094]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -4, -1) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [8094]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -4, -3) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [0, 69914, 25255, 49822, 32250, 115799, 35558, 69962, 27305, 25373, 8478, 141215, 102640, 82794,
    32709, 145143, 20454, 85262, 51997, 144414, 51705, 49471, 32359, 60400, 82615, 27479, 60285,
    79831, 60191, 110224, 9599, 141291, 222362, 20509, 145223, 145241, 59590, 52440, 31699,
    109864, 52536, 50892, 52385, 151081, 74736, 224203, 232034, 70177, 84805, 9004, 118185, 31791,
    157554, 116782, 110375, 218203, 141233, 1223, 2050, 95728, 136089, 71861, 77240, 52888,
    217975, 1490, 221707, 180259, 93587, 147479, 197003, 266286, 158497, 110646, 168105, 36770,
    203335, 96248, 92708, 232013, 154904, 29522, 257439, 222384, 119088, 228391, 129351, 121519,
    182272, 84999, 194292, 214345, 41294, 100861, 122473, 224780, 63342, 151701, 297715, 260787,
    46476, 76056, 147364, 83879, 75053, 1359, 20847, 52495, 70432, 240804, 39799, 277432, 61908,
    82443, 26537, 92581, 29544, 33345, 30048, 22500, 86334, 93616, 95549, 163558, 163365, 217527,
    224562, 34120, 96412, 191343, 54799, 182126, 212621, 158554, 129176, 240144, 13825, 172539,
    237621, 163896, 80692, 30391, 3863, 111520, 12248, 101743, 138964, 86600, 166104, 78123,
    282756, 103383, 33903, 194317, 105218, 107882, 4181, 232469, 199319, 191499, 23606, 4386,
    26934, 156706, 12635, 40977, 46433, 173530, 27910, 62778, 237002, 171931, 197664, 86731,
    131989, 199715, 40365, 246397, 211967, 138827, 172639, 147683, 4490, 208389, 41535, 94717,
    87107, 26285, 190625, 55629, 169177, 169186, 55637, 116759, 88192, 186642, 170256, 300715,
    282664, 265671, 286680, 242754, 229801, 88441, 300748, 264245, 271581, 120911, 200912, 294175,
    259861, 235411, 300797, 66752, 113256, 130675, 246954, 313307, 160824, 313319, 177372, 294376,
    248617, 181620, 180329, 293455, 177397, 292965, 288362, 173212, 285618, 233831, 209945, 89329,
    126739, 67951, 89440, 238845, 226935, 313334, 164875, 313358, 89889, 206487, 121919, 241139,
    268934, 134474, 291225, 121132, 243273, 307280, 17598, 295973, 153649, 149830, 313368, 31365,
    271864, 68537, 295202, 255742, 275530]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -4, -3) (1, 0, 1) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [8094]
private theorem eq6 : m5 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -8, -5) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [92293, 25353, 27269, 8149, 198453, 35154, 224040, 25565, 31672, 79175, 204100, 25699, 8264,
    21244, 52904, 213077, 129692, 8246, 51817, 59132, 59278, 109893, 288304, 110134, 279481,
    33436, 20440, 94453, 54248, 36600, 38877, 9848, 61279, 83153, 234928, 198007, 8800, 70660,
    123885, 76026, 60252, 110555, 83500, 135937, 180641, 168952, 204728, 2358, 130773, 54800,
    39345, 1287, 45950, 27577, 168064, 236546, 84910, 222196, 208027, 146778, 128288, 95647,
    110625, 154677, 173931, 206758, 290523, 107763, 237078, 12016, 208489, 117039, 120723, 228429,
    104775, 224743, 204698, 13471, 175801, 51056, 63695, 66318, 307474, 56429, 94906, 43137,
    307044, 133724, 291500, 134047, 284702, 313388, 255127, 167042, 277962]
private theorem eq7 : m5 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -8, -7) (1, 0, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [27248, 25353, 26311, 8149, 25276, 198453, 32302, 144386, 154532, 207703, 36331, 31672, 25565,
    58984, 204100, 80410, 59278, 25602, 8246, 51817, 213077, 129692, 9848, 28433, 74599, 94453,
    54248, 76026, 1562, 21055, 279481, 248251, 198007, 27369, 524, 20440, 245800, 47320, 21244,
    118164, 36612, 135937, 2358, 61984, 12065, 109893, 232074, 123875, 168064, 240185, 84910,
    52953, 146007, 123943, 110625, 154677, 173931, 50946, 156740, 263734, 237078, 12016, 208489,
    117039, 180946, 120723, 158037, 82625, 224743, 29876, 12277, 120741, 22694, 203641, 63695,
    15630, 245833, 134047, 228625, 243098, 165000]
private theorem eq8 : m5 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -8, -7) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26311, 8149, 198453, 25276, 115835, 36331, 58984, 51646, 31672, 79175, 25565, 204100, 71045,
    59278, 74599, 25602, 94453, 138149, 279481, 129692, 8246, 51817, 28433, 27369, 109893, 245802,
    21244, 1562, 74866, 248251, 83153, 524, 47320, 54248, 91339, 38891, 240185, 198657, 60066,
    60252, 36612, 110555, 204728, 50946, 121446, 2358, 130773, 12065, 26828, 59477, 232074,
    123885, 52953, 95647, 173931, 12002, 12016, 120723, 228429, 237649, 80708, 263797, 204698,
    120741, 22694, 128380, 37743, 46480, 22122, 34403, 37844, 15630, 295282, 176982, 307957,
    167042, 68364]
private theorem eq9 : m5 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -8, -5) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [81872, 38698, 25255, 25276, 58984, 35558, 69962, 76701, 25430, 51646, 49471, 189153, 35144,
    49539, 59132, 32709, 25416, 102640, 51993, 59140, 20454, 20509, 20385, 8667, 271490, 217,
    59378, 150819, 79831, 48035, 145241, 222636, 128236, 150946, 174827, 59590, 141215, 70177,
    145404, 192783, 60252, 80554, 91373, 203335, 110011, 203346, 45950, 52750, 74736, 9004,
    198657, 52536, 83153, 110974, 32764, 48061, 123885, 203362, 38891, 151081, 118621, 232013,
    266286, 110916, 147004, 108891, 47320, 27576, 35901, 92704, 39799, 93580, 168105, 120488,
    247998, 110955, 116492, 26701, 154986, 288695, 157554, 39578, 137810, 204471, 110582, 277424,
    33798, 230441, 154904, 158497, 71277, 119002, 40227, 123976, 289877, 11907, 217304, 93616,
    62122, 54799, 180996, 194292, 129176, 228429, 12151, 237621, 182146, 13262, 80708, 263797,
    13539, 29915, 86718, 131989, 4490, 87131, 112041, 37844, 27395, 20847, 204728, 29544, 86314,
    194273, 163365, 224562, 112147, 12016, 157959, 173997, 307463, 182126, 54893, 2539, 182049,
    219384, 55945, 221626, 80692, 29860, 37517, 12248, 55146, 55261, 203606, 2769, 236137, 78123,
    63861, 103383, 194317, 232469, 147155, 193509, 108993, 205113, 224860, 4363, 26934, 211941,
    83820, 46433, 260787, 175750, 174749, 146552, 61798, 169660, 147683, 147364, 26285, 101029,
    55629, 34403, 169177, 116740, 83367, 203316, 63037, 66275, 267096, 265671, 56324, 296206,
    135554, 192008, 209433, 307474, 42817, 264237, 264245, 259789, 221989, 125861, 240361, 313399,
    238459, 285560, 307044, 213951, 153326, 157165, 278513, 160824, 293433, 180329, 58143, 34862,
    313409, 171344, 219078, 188018, 167814, 298291, 230127, 18616, 183265, 68989, 313439, 310839,
    313443, 196033, 157422, 244301, 313471, 230648, 264999, 241303, 115340, 307422, 19360, 49768,
    293857, 285005, 284242, 309883, 150502, 247863, 128011, 69710, 166476, 119764, 36112]
private theorem eq10 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [8094]
private theorem eq11 : m10 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -8, -1) (1, 0, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [8094]
private theorem eq12 : m10 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -8, -3) (1, 0, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [0, 69914, 25373, 36331, 32250, 8478, 25565, 60191, 71045, 27479, 196905, 110224, 212076, 82794,
    136640, 60393, 20872, 524, 31936, 52440, 82615, 25602, 77923, 53372, 130500, 110646, 266725,
    27369, 84805, 96248, 91339, 70432, 183671, 2050, 93587, 29522, 207388, 36770, 248798, 33345,
    11751, 77983, 121519, 34094, 105021, 191343, 167210, 12065, 151687, 151701, 12635, 169430,
    211967, 112650, 87117, 46480, 169186, 203484, 55700, 245210, 313480, 246954, 313307, 313319,
    294376, 292965]
private theorem eq13 : m10 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -8, -3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [8094]
private theorem eq14 : m10 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -8, -1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [36315, 25255, 25276, 8105, 35558, 32250, 69962, 58984, 115815, 189153, 51744, 51738, 236044,
    20556, 59065, 26311, 35533, 51705, 20456, 217, 49471, 28433, 8244, 74599, 228197, 20872,
    102640, 25565, 25602, 27369, 48035, 524, 31885, 51930, 25815, 70539, 59148, 79827, 380, 49539,
    144414, 150819, 192691, 555, 212076, 59373, 109912, 222325, 240474, 190548, 59477, 283508,
    25935, 36430, 47320, 96248, 71217, 145420, 145456, 52888, 145404, 82944, 52359, 79203, 9004,
    9919, 47339, 92704, 151081, 36651, 118267, 157575, 26348, 91339, 60393, 71045, 36612, 80554,
    70432, 38891, 229228, 36673, 204625, 287166, 218203, 8976, 85452, 74736, 82980, 168788,
    110224, 36142, 30029, 217669, 116782, 52536, 1223, 221528, 104506, 59842, 145678, 39595,
    244787, 102409, 20847, 45971, 240185, 32461, 123875, 33288, 39609, 147479, 207345, 266286,
    29522, 11128, 144483, 296861, 236582, 123617, 268082, 95255, 100408, 137810, 119854, 198447,
    61904, 151436, 245695, 135870, 257727, 198053, 30048, 136089, 168965, 280335, 151269, 186010,
    76262, 217515, 138254, 154962, 35703, 47667, 230900, 289877, 21861, 261561, 22326, 136076,
    26537, 11094, 168105, 36840, 29544, 33345, 11751, 222384, 239422, 169536, 154724, 146920,
    253995, 247998, 108845, 72677, 60668, 53312, 95219, 77983, 61418, 22445, 10261, 116914,
    123976, 274127, 116518, 34094, 55884, 163365, 194292, 112220, 12065, 129176, 12091, 30391,
    34317, 276528, 204313, 175479, 55194, 55215, 40707, 120741, 22694, 111649, 123661, 121537,
    214518, 33908, 225084, 260529, 151701, 156706, 12649, 97518, 105351, 175582, 146552, 188517,
    208347, 33955, 11564, 120812, 147364, 37135, 87117, 83879, 46480, 112014, 32561, 190625,
    224686, 306270, 86264, 112072, 22500, 172375, 118732, 278081, 111426, 86430, 12016, 191343,
    219652, 86432, 214345, 157989, 100861, 271074, 266081, 184523, 182049, 12172, 234990, 83691,
    3863, 158771, 37047, 167324, 2722, 40637, 128442, 214448, 77582, 102443, 282756, 55317, 81017,
    243913, 4954, 259612, 13388, 96620, 158661, 199319, 83780, 103466, 232526, 130582, 72958,
    23606, 128380, 236989, 111773, 130518, 147209, 46433, 260787, 83850, 171931, 131755, 112569,
    292839, 26285, 34403, 83962, 203316, 55700, 84999, 62122, 105023, 307463, 182126, 199246,
    222447, 169363, 184588, 53823, 313495, 186041, 251920, 29824, 12151, 3816, 124674, 143815,
    248726, 78082, 224780, 55261, 80741, 137254, 205113, 109477, 224867, 207732, 208377, 29972,
    87407, 23717, 5161, 116759, 55741, 160179, 242611, 274189, 216594, 205375, 288400, 194783,
    81458, 265629, 88286, 24254, 66275, 225993, 285463, 15630, 242797, 238201, 112981, 142465,
    312561, 312915, 43022, 313516, 248439, 56533, 43195, 261284, 207037, 313530, 313538, 279683,
    66738, 66752, 215211, 302884, 246787, 246812, 209548, 143974, 258083, 291146, 241082, 130713,
    130939, 304295, 153123, 212700, 197475, 6819, 286778, 126120, 313554, 239656, 238459, 153159,
    264434, 220493, 295793, 308187, 252881, 250767, 173027, 237243, 143354, 258235, 280030,
    204498, 311567, 246954, 113492, 295366, 259937, 198305, 295817, 160824, 136427, 28178, 135594,
    233762, 299892, 275209, 56943, 161043, 308254, 260455, 309464, 288362, 133942, 268569, 292210,
    209871, 244671, 251070, 173212, 255117, 277049, 67816, 265933, 313576, 313597, 290179, 184328,
    313610, 309424, 114161, 231249, 255175, 308938, 44121, 49721, 243098, 262502, 149291, 7559,
    16996, 215603, 284010, 38277, 304800, 313625, 313638, 300043, 291615, 177592, 234071, 134474]
private theorem eq15c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [126999, 223291, 295456, 17311, 38292, 134521, 309683, 155926, 256849, 17601, 288538, 227162,
    302271, 255656, 134624, 177833, 134645, 261470, 149830, 46720, 227231, 252362, 136918, 260339,
    7948, 17757, 313368, 156059, 135749, 119638, 275530, 266064, 289650, 161979, 161987, 38396,
    303397, 34862, 253741, 304135, 289695, 219078, 273667, 243527, 313661, 306534, 179971, 259450,
    92212, 127427, 299761, 101330, 95609, 58502, 127534, 211746, 165265, 297586, 173366, 180901,
    213516, 264927, 212907, 68989, 99383, 313674, 99449, 239787, 313682, 294126, 18811, 27136,
    244305, 234434, 290767, 106945, 99545, 275854, 109303, 290100, 69268, 79016, 121332, 107053,
    251625, 162693, 49353, 239229, 222157, 119740, 282406, 267901, 178534, 313701, 292507, 19464,
    156655, 309442, 309245, 284252, 263073, 285814, 90975, 270954, 286037, 292521, 222939, 19715,
    247859, 294305, 180223, 166448, 289812, 100011, 58744, 58757, 79092, 91102, 276271, 100126,
    302601, 150720, 58857, 249155, 58880, 290497, 271054, 100170]
private theorem eq15c450 : m15c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [27252, 38698, 69, 25430, 58965, 25345, 8205, 118656, 184418, 184932, 141196, 20520, 36349,
    277650, 76709, 35511, 8271, 25534, 31739, 33227, 154332, 35546, 70126, 82794, 185614, 32335,
    74611, 168017, 20232, 20719, 25416, 231895, 49910, 50751, 20489, 288397, 75840, 52091, 123608,
    70177, 175168, 59378, 190694, 229169, 8876, 20385, 145241, 116318, 85339, 1313, 45950, 163295,
    109818, 20748, 203346, 21400, 3117, 116012, 59465, 36515, 198702, 96187, 27395, 144459, 48061,
    203362, 31936, 222636, 154617, 39350, 1011, 93356, 52703, 35901, 21541, 104216, 75885, 9466,
    154645, 110125, 21484, 47256, 173949, 53676, 25447, 84805, 157558, 206337, 1167, 8936, 59590,
    198657, 253521, 110270, 118621, 221674, 138265, 23095, 207904, 50922, 168770, 36493, 230441,
    290793, 213134, 228335, 173971, 12002, 63497, 203641, 29909, 131989, 198654, 70888, 53230,
    204471, 154904, 130500, 61977, 206633, 2378, 228391, 152096, 131595, 10649, 116492, 71482,
    147004, 154396, 123992, 179236, 116573, 229361, 54893, 87230, 3636, 2575, 80708, 248710,
    193479, 208554, 62375, 26828, 147155, 193509, 229446, 12479, 301843, 40924, 259672, 22805,
    111870, 298638, 245458, 4494, 94397, 216380, 112027, 39539, 39799, 145631, 197078, 158157,
    85743, 120679, 48761, 33714, 40591, 219582, 86314, 86334, 23337, 54695, 194273, 37357, 189234,
    12060, 167210, 30364, 172539, 41703, 236605, 34296, 263797, 138941, 240432, 192894, 224663,
    105159, 138954, 101743, 203606, 103383, 87326, 51389, 63350, 232469, 117359, 291859, 32991,
    211941, 12604, 11498, 169430, 27949, 40365, 112650, 169660, 91743, 63645, 12890, 152706,
    199415, 37844, 300692, 217741, 186748, 252170, 180514, 213405, 16044, 195138, 285560, 204264,
    261420, 226517, 160903, 113720, 182670, 299439, 123305, 280040, 285618, 307136, 233915,
    275290, 231242, 313720, 257524, 36056, 57787, 313738, 290600, 243273, 297347, 280179, 305746,
    171132, 255683, 306141, 278839, 297423, 74195, 267772, 192399, 258574, 230127, 45005, 244301,
    230648, 58594, 181471, 135004, 255904, 264999, 230162, 313759, 285005, 306587, 251783, 171670,
    45617]
private theorem eq16 : m15 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [81872, 8114, 25299, 74516, 115845, 20211, 207118, 36331, 144393, 211189, 35144, 8820, 91120,
    39281, 36365, 95155, 58950, 51646, 32709, 157491, 118163, 70018, 207, 154554, 8667, 21272,
    20447, 217088, 79263, 1593, 150946, 180803, 311445, 20509, 216267, 166489, 91373, 119820,
    47292, 1640, 120625, 76906, 59954, 92765, 108566, 59185, 39752, 21372, 38735, 234916, 155194,
    47770, 110918, 310023, 166554, 116970, 112143, 204825, 124714, 224642, 236137, 295220, 186072,
    194360, 111740, 97497, 249853, 185526, 97667, 55531, 79484, 49846, 64013, 125612, 211437,
    267030, 242712, 307474, 242837, 309560, 274967, 155597, 245296, 18129, 31511, 18786, 313229,
    309883, 247796, 128929, 19602, 296775, 251745, 91073, 69775]
private theorem eq17 : m16 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [0, 81872, 69914, 154532, 74516, 25373, 36331, 49934, 8820, 35120, 51646, 109893, 70018, 21059,
    32709, 20509, 1593, 52440, 248251, 52495, 60191, 2050, 232013, 47292, 166094, 27576, 21272,
    183671, 38906, 53372, 11739, 53727, 228429, 124714, 224646, 185526, 267038, 313770, 242837,
    148965, 280112, 7146, 292965, 201538]
private theorem eq18 : m16 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8114, 69940, 8149, 240042, 69914, 207118, 8219, 35120, 154532, 49820, 75865, 118946, 406,
    207703, 36331, 49934, 80410, 207, 32709, 20509, 211156, 214121, 211189, 25373, 35569, 154554,
    197440, 249762, 118205, 31954, 39281, 1331, 70018, 9298, 27742, 9017, 110207, 52440, 36537,
    119820, 108566, 739, 20447, 150883, 29419, 21372, 1274, 52915, 234911, 198686, 50138, 120625,
    9572, 9599, 59954, 27760, 2365, 104684, 81042, 111740, 46426, 203224, 129811, 145199, 213056,
    203335, 183671, 82856, 180259, 11083, 3385, 36770, 50946, 189722, 110918, 10223, 212132,
    246371, 95331, 93616, 23401, 277950, 277298, 29371, 72807, 241732, 191484, 131860, 2704,
    143163, 41399, 302792, 105173, 263681, 107950, 50096, 144574, 224898, 108019, 22784, 12634,
    97497, 96776, 108654, 79484, 14023, 285172, 228625, 233831, 153375, 294107, 177751, 268195,
    301817, 68537, 90369, 58377, 178099, 127416, 243570, 99247, 304414, 243686, 115268, 263004,
    24941, 269224, 19122, 252413, 282455, 259234, 154480, 91004, 309252]
private theorem eq19 : m16 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [8114, 25299, 47942, 25771, 115845, 207118, 69914, 8219, 142207, 75865, 49820, 35144, 91120,
    212491, 70211, 36331, 406, 48379, 211189, 51646, 144393, 49934, 33270, 207, 95165, 80410,
    214121, 39281, 217088, 36365, 49798, 168345, 70456, 739, 154554, 48344, 35569, 118163, 9572,
    1640, 110207, 10005, 181593, 291325, 20447, 150883, 29419, 21105, 9153, 50138, 9090, 216267,
    206753, 2365, 234939, 104684, 131851, 111740, 46426, 197671, 292563, 77793, 108566, 109961,
    141249, 183671, 82856, 120625, 9017, 129705, 79878, 189722, 110918, 268544, 136772, 199839,
    23401, 277950, 124714, 191484, 2704, 147044, 105173, 81042, 50096, 295220, 108019, 22784,
    175400, 249853, 185526, 96776, 55531, 79484, 12869, 64013, 37762, 125612, 236008, 267030,
    88546, 95036, 7353, 182935, 281127, 17212, 243570, 99247, 248504, 313229, 282455, 259234,
    309883, 128933, 91004, 251745, 234860]
private theorem eq20 : m16 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [0, 27252, 69914, 58950, 69, 8149, 154532, 36331, 25373, 184932, 20520, 36349, 25353, 75865,
    31739, 49934, 76709, 184053, 115799, 118516, 204102, 277650, 58965, 8271, 70018, 51851, 20509,
    82798, 214121, 32709, 49910, 80410, 207904, 31699, 31674, 59278, 75840, 197440, 175168,
    145241, 277748, 145199, 163291, 184426, 207703, 94453, 109893, 142824, 9839, 168017, 129811,
    109864, 50884, 3117, 213077, 129692, 20232, 245802, 54248, 52440, 9599, 20489, 39801, 1562,
    239362, 2050, 3320, 280425, 77240, 129351, 84805, 198654, 1011, 1387, 157558, 1167, 59590,
    52495, 27742, 36493, 198657, 121733, 180259, 197003, 36770, 50966, 23091, 62008, 9530, 39752,
    50922, 110375, 52915, 52520, 240804, 221707, 86183, 221674, 50946, 290793, 110716, 263734,
    189722, 152096, 128998, 13265, 143163, 40643, 224785, 263681, 111870, 146467, 199715, 232074,
    1331, 116357, 1490, 30034, 13009, 146007, 154904, 48761, 156740, 228391, 85917, 95549, 237078,
    12002, 34120, 208489, 142546, 167202, 180946, 242040, 97179, 87230, 30360, 55945, 158326,
    236605, 191484, 30445, 53972, 302792, 101743, 93729, 12277, 13901, 33903, 218002, 87326,
    107882, 63350, 107950, 108980, 236168, 193493, 147155, 40924, 22784, 155322, 22805, 203641,
    203663, 130016, 241992, 105408, 62849, 4490, 51058, 232337, 22122, 199415, 214244, 15427,
    313786, 213171, 300715, 217741, 186748, 313770, 309268, 308731, 297059, 133277, 278394,
    113131, 56589, 276848, 245833, 264330, 306689, 238381, 140426, 309321, 283788, 297123, 136007,
    149161, 113745, 188684, 228625, 233831, 212224, 233915, 16815, 136047, 57358, 126804, 138073,
    153375, 155840, 187561, 258355, 114407, 36056, 190234, 313052, 290485, 291225, 177707, 313803,
    164934, 121148, 280179, 68537, 301749]
private theorem eq21 : m15 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [25430, 74516, 212491, 20211, 32302, 33227, 207, 20719, 100608, 8820, 118185, 116318, 249762,
    21171, 185600, 20385, 52091, 222636, 82615, 21059, 203558, 234, 32335, 116012, 198702, 144459,
    154621, 130500, 2378, 228429, 152706, 28448, 141233, 21541, 141291, 52953, 257439, 228335,
    199838, 53727, 116563, 3636, 263797, 224646, 26828, 169430, 185526, 208389, 169186, 313809,
    176982, 113552, 248617, 7146, 201538, 285618, 177751]
private theorem eq22 : m21 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [74516, 81895, 32302, 20211, 27305, 32447, 33227, 207, 20719, 49822, 51817, 100608, 279481,
    219237, 118185, 135313, 21171, 217492, 9117, 82615, 21059, 61984, 33436, 32335, 198702,
    198806, 151312, 21055, 154621, 79700, 234, 586, 21244, 76026, 21541, 9017, 145689, 9572,
    141291, 224203, 213652, 257439, 2372, 228335, 158037, 224646, 299013, 138964, 23491, 56021,
    4292, 185526, 208389, 180314, 87182, 169186, 63695, 13754, 56555, 306032, 294376, 7146,
    201524, 201538, 285618, 209945, 308909, 89329, 114285, 268934]
private theorem eq23 : m21 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [207118, 69940, 81895, 32302, 8217, 203, 404, 219237, 39281, 100608, 49820, 35120, 82615, 21171,
    217492, 173676, 9512, 21372, 207726, 9117, 110207, 137781, 9447, 121446, 234, 59162, 739,
    198702, 144459, 151312, 85588, 82856, 21055, 9572, 31954, 138265, 252722, 2372, 131884, 87057,
    70660, 143753, 59731, 76026, 253521, 9017, 135313, 77963, 213652, 92581, 3385, 257439, 213134,
    158037, 142293, 131649, 278133, 299013, 208554, 105175, 138964, 23491, 185798, 141641, 72992,
    156801, 246172, 169186, 13754, 43274, 176982, 209945, 308909, 114285, 44154, 313738, 177751,
    171156]
private theorem eq24 : m21 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [25430, 69940, 207118, 32302, 8114, 8219, 33227, 20719, 100608, 141196, 404, 49820, 39281,
    35120, 222636, 21171, 217492, 70126, 52091, 173676, 9512, 21372, 9117, 82856, 110207, 137781,
    9447, 32335, 116012, 739, 39350, 198702, 144459, 198686, 253521, 154621, 9572, 75885, 31954,
    3385, 47757, 122501, 138269, 2365, 2372, 96461, 70888, 9017, 135313, 77963, 213652, 222210,
    213134, 228335, 142293, 208554, 105173, 23491, 26818, 169430, 72992, 246172, 43274, 176982,
    308909, 44154, 313738, 198362, 177751, 171156]
private theorem eq25 : m21 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [27252, 20118, 8114, 207118, 240042, 69914, 27233, 69940, 32302, 154532, 8217, 8149, 184053,
    36331, 203, 25373, 25353, 49820, 20520, 184932, 58965, 8371, 75865, 35120, 28371, 206323,
    277650, 31739, 231895, 76709, 33449, 404, 118946, 20540, 207703, 49934, 49910, 20509, 79645,
    31699, 175168, 35569, 211156, 79256, 80410, 277748, 145241, 248226, 214121, 39350, 184426,
    70380, 33475, 150839, 9572, 70018, 115920, 39281, 50884, 52387, 163259, 163291, 29120, 96019,
    154332, 70148, 84805, 213056, 50138, 216267, 59131, 198654, 198702, 21372, 144459, 39801,
    9117, 100608, 9447, 129692, 31954, 38943, 212305, 9470, 29137, 45816, 203335, 70660, 21377,
    131013, 110193, 213077, 9599, 135313, 166050, 52174, 252722, 26602, 77240, 33544, 739, 1011,
    1387, 52915, 198686, 1359, 3117, 82856, 52440, 137781, 154632, 110041, 75885, 77963, 180259,
    198086, 120048, 165504, 2365, 142293, 13265, 9308, 9512, 157558, 39539, 59590, 1331, 21400,
    27742, 116357, 253521, 121733, 110270, 27760, 36770, 50966, 47757, 122501, 138269, 30065,
    110716, 189722, 246226, 2372, 213134, 10649, 128998, 117170, 30445, 208554, 105173, 30479,
    22784, 203641, 197671, 87073, 77351, 51058, 29419, 32780, 70888, 198625, 35629, 110375, 52937,
    234911, 240804, 183671, 141228, 9017, 146007, 213652, 222210, 50946, 48761, 251898, 91565,
    23195, 40591, 212132, 216340, 95549, 237078, 12002, 34120, 167210, 96461, 87230, 216359,
    30360, 55945, 236605, 199663, 191484, 248710, 193479, 2704, 240432, 224663, 131884, 143163,
    103358, 302792, 229408, 23491, 203606, 12334, 81042, 107950, 50096, 236168, 147155, 97414,
    259672, 11498, 169430, 72992, 146467, 87057, 156801, 203663, 130016, 12684, 246172, 108654,
    101020, 158486, 199415, 15427, 309268, 297059, 56386, 6271, 267228, 265456, 43274, 245833,
    309321, 283788, 223547, 126426, 313837, 313845, 233717, 16530, 228625, 233831, 195475, 308909,
    57200, 304776, 228697, 233941, 126804, 153375, 44154, 89618, 149254, 258355, 197382, 313738,
    264678, 127028, 210208, 89982, 177751, 280179, 215680, 268195, 234255, 171156, 58377, 127416,
    304414, 109734, 313471, 150056, 18856, 154480, 309092, 99932, 91004, 309252]
private theorem eq26 : m15 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [69, 25430, 31674, 204102, 118656, 25771, 70211, 20719, 207904, 36349, 70126, 36370, 222636,
    219207, 20489, 197440, 129811, 109864, 25736, 1313, 168765, 32709, 20447, 145199, 240090,
    1274, 36493, 154617, 118205, 117203, 175818, 199715, 50751, 96187, 39752, 93356, 52703,
    120625, 158157, 271530, 131595, 10223, 173971, 41703, 101743, 26818, 193493, 12503, 111870,
    308731, 285560, 275290, 114407, 290485, 121148, 230648]
private theorem eq27 : m26 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [79159, 81895, 118656, 8333, 51673, 207904, 70259, 28558, 59162, 109864, 9839, 20489, 129811,
    25736, 85588, 219237, 10041, 2050, 71291, 145199, 184918, 245986, 189853, 92581, 158037,
    147664, 199715, 217492, 39752, 128315, 239362, 261093, 116263, 271530, 224550, 34162, 97179,
    131649, 101743, 12303, 33903, 193493, 141641, 12503, 221790, 22122, 77793, 13754, 307481,
    134147, 114407, 290485, 149559, 121148, 137918, 230648]
private theorem eq28 : m26 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [79159, 81895, 25771, 8333, 51673, 70211, 28558, 219207, 70259, 59162, 109864, 221719, 8558,
    20489, 129811, 25736, 45925, 219237, 165482, 10041, 184918, 118205, 92581, 117203, 175818,
    147664, 199715, 217492, 50747, 35219, 240090, 39752, 128315, 52206, 271530, 224550, 173971,
    163594, 34162, 158037, 131649, 278133, 111039, 33903, 12503, 221790, 77793, 13754, 269328,
    307481, 233679, 16695, 134147, 121078, 89577, 283439, 220919, 290485, 149559, 309371]
private theorem eq29 : m26 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [129778, 25430, 25771, 70211, 31674, 204102, 207904, 144393, 108566, 120046, 36370, 222636,
    219207, 8558, 1313, 165482, 100211, 20447, 157530, 240090, 121694, 1274, 35901, 118205,
    175818, 147666, 50751, 171794, 150883, 93356, 232072, 1640, 118164, 120625, 21441, 204471,
    158157, 146843, 138320, 23058, 271530, 10223, 60645, 173971, 163594, 26818, 152495, 199715,
    222979, 94710, 77793, 308731, 286129, 233679, 16695, 134147, 275290, 121078, 89577, 220919,
    290491, 227009, 230648]
private theorem eq30 : m26 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [27252, 8114, 207118, 69940, 38698, 69914, 129778, 25771, 8219, 25430, 25353, 8149, 49820,
    100211, 219207, 33449, 75865, 184932, 20520, 70211, 36331, 25373, 31743, 35120, 154332, 76709,
    231895, 144393, 74611, 207, 184426, 406, 108566, 118946, 80410, 49934, 51165, 739, 49798,
    35546, 59378, 95155, 198702, 52387, 154554, 190694, 35569, 49910, 121670, 39350, 150883,
    33475, 50138, 214121, 70148, 211189, 1313, 120046, 8800, 39281, 1640, 27742, 120625, 222636,
    31954, 70018, 50751, 198654, 70888, 9572, 163295, 118205, 166050, 9470, 25447, 213056, 9512,
    35901, 33326, 75885, 110125, 216267, 59978, 47770, 203224, 20447, 96187, 21377, 9017, 110207,
    110270, 9447, 205894, 21441, 110041, 70850, 38943, 118621, 108790, 33544, 31819, 109961, 9955,
    144459, 109984, 45950, 82856, 9599, 158157, 291325, 138269, 213134, 91565, 173971, 246371,
    216340, 116573, 212640, 63497, 77793, 29419, 93356, 21372, 1274, 49526, 198686, 183671,
    168770, 145631, 36493, 135313, 259537, 53406, 3385, 122501, 2365, 206637, 232041, 33714,
    237535, 131595, 10649, 116492, 104684, 268544, 191484, 248710, 193479, 158377, 23491, 26818,
    111740, 62721, 46426, 175400, 203641, 175818, 197671, 292563, 77730, 4494, 108654, 77351,
    51058, 12890, 103058, 208414, 199415, 285172, 157558, 70660, 47346, 253521, 38735, 213652,
    110716, 251898, 47479, 86314, 11933, 222428, 304478, 23401, 23416, 12002, 100817, 112175,
    167210, 97107, 185186, 55945, 41703, 236605, 199663, 117170, 138941, 2704, 48146, 147044,
    208554, 105173, 30465, 188364, 81042, 124453, 152364, 206588, 193349, 249798, 117359, 193509,
    185954, 152495, 108019, 259672, 111870, 169430, 298638, 72992, 222979, 172117, 12684, 94710,
    14023, 63645, 216380, 12869, 64013, 37762, 152706, 4686, 12950, 155056, 37844, 313868, 15427,
    286129, 56386, 204264, 233679, 313837, 133904, 308857, 123305, 280042, 308865, 235486, 296717,
    275290, 313720, 121078, 244224, 206892, 220919, 288014, 195740, 290491, 127028, 173233,
    179904, 127184, 121265, 308406, 313879, 185248, 90369, 101895, 309725, 181368, 313888, 178099,
    243570, 99434, 230648, 196093, 269224, 288125, 230162, 252413, 265088, 25037, 282455, 259234,
    309088, 28253, 91004, 309252, 128033, 58677, 45617, 190536, 234860, 192603, 206966, 128217,
    69845, 241604]
private theorem eq31 : m15 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25299, 240042, 69, 115845, 47942, 91120, 48294, 35144, 95174, 185614, 35511, 123608, 25534,
    33270, 175168, 48344, 168345, 70456, 151037, 110918, 168017, 116012, 171794, 1011, 9090,
    28915, 60645, 33227, 70126, 229169, 141249, 116318, 52703, 151141, 36190, 165482, 10005,
    197091, 87073, 75840, 8936, 240805, 181593, 21484, 151489, 53676, 154396, 240252, 55812,
    97311, 203606, 62375, 147155, 295220, 237552, 266460, 154760, 79484, 186748, 197764, 120127,
    88546, 95036, 149504, 251284, 306141, 229065, 299554, 45005, 309883, 171670]
private theorem eq32 : m31 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25299, 240042, 20118, 69, 48294, 32302, 118656, 58965, 35511, 36349, 211156, 175168, 25534,
    33270, 20509, 75840, 36370, 52440, 168765, 277650, 1011, 70126, 116012, 20489, 9308, 52915,
    59590, 1331, 39799, 131013, 29120, 59954, 47757, 30065, 13267, 87057, 87073, 28371, 20385,
    52703, 8936, 52937, 21400, 3117, 213077, 180259, 146007, 313906, 50966, 189931, 23195, 40591,
    53676, 154396, 34120, 240432, 203606, 147155, 22784, 104870, 203663, 79484, 112027, 186748,
    297059, 285482, 283788, 231626, 228625, 233831, 308909, 210002, 153375, 114407, 177751,
    280179, 45433]
private theorem eq33 : m31 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [25299, 240042, 27233, 20120, 35105, 51569, 48294, 184053, 143016, 211156, 141228, 20540,
    136063, 95174, 48344, 51852, 175168, 171794, 240090, 277650, 277748, 9117, 36370, 33270,
    20509, 31699, 157530, 168345, 110793, 84805, 9308, 1011, 39539, 59590, 36190, 28915, 29120,
    30065, 261597, 87057, 28371, 121694, 141249, 52937, 1331, 1359, 240805, 163259, 168806, 77963,
    180259, 146007, 50966, 47757, 1885, 23195, 40591, 60645, 100395, 55812, 237078, 34120, 96461,
    54920, 240432, 103358, 22784, 104870, 173530, 266460, 86083, 130016, 87073, 197764, 297059,
    261400, 95094, 210002, 228697, 233941, 89577, 153375, 201741, 251284, 99932]
private theorem eq34 : m31 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [204280, 25299, 74542, 20120, 35105, 115845, 48294, 91120, 51569, 28494, 95174, 35511, 48344,
    25534, 240090, 115786, 33270, 20509, 60295, 116012, 8558, 171794, 168345, 70126, 70456, 1511,
    9090, 28915, 94381, 197099, 119226, 25670, 9308, 141249, 52937, 59590, 116784, 240805, 181593,
    21484, 86176, 47757, 30065, 151489, 40204, 30189, 121493, 240252, 55812, 54920, 103358, 54005,
    219508, 173530, 87057, 87073, 181791, 135618, 231626, 95036, 252016, 210002, 228697, 153375,
    251284, 229065, 264960, 45005]
private theorem eq35 : m31 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [25299, 8105, 207118, 38698, 49434, 47942, 74542, 25353, 115845, 49820, 80363, 35511, 25580,
    118934, 74611, 25534, 207, 81907, 144393, 236044, 51744, 150815, 31885, 29072, 8369, 74591,
    70177, 50751, 70456, 59140, 102572, 75840, 70126, 36553, 211197, 108566, 594, 306320, 154011,
    74659, 85262, 217088, 20661, 39281, 39305, 154554, 39350, 95165, 25935, 39238, 192691, 123608,
    277759, 48013, 157558, 141249, 116318, 22158, 110287, 109961, 1274, 9955, 168280, 52655,
    151203, 1313, 45950, 53133, 145420, 36493, 120625, 104216, 76083, 217669, 1167, 110011, 1640,
    240805, 36651, 145631, 60035, 33288, 123885, 39695, 39799, 189038, 39883, 28915, 135313, 9855,
    21441, 180803, 168345, 313921, 145580, 143032, 144423, 39700, 216267, 100288, 151141, 193259,
    9565, 36737, 163295, 21484, 116784, 1679, 222636, 9004, 38891, 231436, 60393, 243863, 79684,
    82671, 38735, 47646, 27753, 27576, 217482, 258758, 124179, 60528, 274202, 61163, 35286, 61859,
    173505, 32494, 10290, 76172, 86122, 206013, 40411, 144070, 107603, 198931, 198818, 194157,
    302947, 224426, 197047, 22326, 198053, 168105, 276509, 241921, 154058, 53586, 119820, 53113,
    154382, 173795, 175238, 87199, 144600, 142520, 157747, 197078, 239393, 21861, 260767, 284785,
    80865, 11094, 71321, 274242, 146107, 110716, 188305, 152092, 271509, 33714, 310023, 53627,
    172295, 47479, 146229, 146966, 197091, 180449, 219459, 199566, 116573, 97107, 169350, 180961,
    169363, 271084, 105084, 13862, 40810, 50082, 77662, 112374, 21970, 152364, 206645, 46391,
    132094, 155310, 172157, 141350, 198967, 85743, 95219, 118321, 154904, 121431, 136615, 36840,
    2365, 129845, 219349, 146869, 80633, 47770, 91289, 96378, 86314, 268544, 222428, 172396,
    294571, 11363, 71533, 23379, 304478, 111436, 112147, 23434, 12060, 13193, 167202, 13201,
    54893, 3636, 204825, 109546, 33828, 12172, 232155, 41703, 158367, 212640, 117170, 2686,
    144115, 146322, 208554, 206428, 41399, 80939, 111046, 123231, 111071, 62346, 80741, 48982,
    261612, 81035, 62387, 78159, 241975, 39012, 141630, 289066, 237695, 213730, 193509, 229446,
    152444, 100963, 237761, 108019, 111744, 94710, 87117, 55614, 63645, 152690, 37762, 86791,
    12890, 21710, 10963, 240424, 120393, 234939, 213134, 224315, 281575, 186010, 104684, 199490,
    63116, 23362, 143620, 105021, 63130, 189234, 53778, 240151, 29371, 219675, 216357, 117139,
    188474, 172539, 124714, 83695, 124918, 105141, 79412, 105221, 26818, 166791, 186072, 40321,
    224860, 128380, 185420, 12604, 11498, 298638, 105366, 62743, 73021, 29909, 55531, 79484,
    94389, 208623, 46480, 4528, 101029, 49846, 216380, 271922, 208255, 81184, 54200, 112715,
    23717, 63012, 83367, 237535, 214412, 105048, 93478, 72105, 213158, 63328, 12482, 147640,
    22770, 175400, 156714, 97497, 175750, 292563, 168882, 154760, 138803, 46476, 305086, 188517,
    77730, 208345, 87355, 14023, 152706, 81209, 64072, 283119, 97778, 101063, 109039, 125026,
    14165, 218307, 284627, 87561, 237324, 82131, 214705, 84045, 313942, 272291, 139363, 168605,
    143263, 274325, 232672, 218788, 238005, 141827, 87777, 139396, 42020, 176039, 257811, 298009,
    101840, 102470, 225363, 307891, 269504, 194559, 192917, 269528, 246439, 313964, 186381, 78398,
    159389, 51248, 218824, 284829, 191653, 64920, 132568, 313976, 186416, 132591, 219962, 5442,
    290876, 232806, 282789, 298022, 313991, 200340, 167488, 250080, 264039, 301899, 225583, 98400,
    65147, 98431, 264074, 314009, 225639, 103668, 81365, 314030, 254343, 297759]
private theorem eq36c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [301934, 305991, 314042, 14965, 304974, 24006, 42479, 87891, 164382, 106327, 155495, 42505,
    164395, 155510, 148308, 106367, 153039, 200614, 246583, 109401, 148367, 274068, 142738,
    172831, 170063, 254563, 236719, 228482, 250253, 65892, 91942, 274641, 186593, 172865, 91999,
    157107, 184900, 24216, 209330, 170256, 242712, 186823, 120127, 314055, 314065, 192030, 88546,
    137609, 244945, 312915, 42946, 43022, 309397, 117505, 117534, 125816, 130699, 201104, 272758,
    140268, 180514, 212700, 187104, 126120, 126130, 238459, 220493, 295793, 246862, 220502,
    280099, 246867, 286175, 170569, 258235, 303160, 250841, 160683, 233650, 149039, 170611, 78637,
    238495, 261128, 28175, 281003, 233725, 275951, 143405, 143583, 278561, 308845, 67529, 271620,
    314086, 84489, 182736, 309353, 113859, 280040, 228621, 95036, 224010, 34708, 76505, 188708,
    130194, 240529, 275290, 288329, 114298, 257633, 155851, 314106, 291818, 215564, 185476,
    215622, 299475, 252986, 293560, 314125, 277224, 68084, 210189, 155906, 202273, 202314, 306141,
    216770, 106681, 162054, 171297, 99013, 217857, 90533, 313888, 162262, 99185, 181391, 229065,
    247496, 231157, 314133, 213286, 165265, 264927, 309287, 68989, 196780, 167108, 314145, 314175,
    115233, 313674, 99434, 45005, 115268, 69073, 284958, 255836, 284967, 308107, 221300, 234504,
    181774, 180034, 81763, 309776, 121332, 79036, 213992, 296452, 107053, 282406, 69405, 118037,
    273706, 287270, 268219, 128016, 275711, 128033, 314191, 19792, 74433, 118072, 100011, 79092,
    19919, 171758, 69775, 247925, 156384, 150690, 58861, 45617, 273481, 273737]
private theorem eq36c450 : m36c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37c0 : List Nat :=
  [228144, 75813, 35144, 192669, 51632, 277651, 33410, 35546, 20232, 27322, 148, 324, 154043,
    198481, 281, 20627, 33227, 203171, 49951, 91120, 45700, 8549, 211137, 118151, 192628, 8348,
    51165, 8525, 28330, 49445, 183651, 154332, 28402, 59109, 184387, 59054, 206324, 20447, 47144,
    49478, 52128, 524, 20600, 70297, 185614, 25840, 244572, 150870, 116004, 102640, 138133, 35628,
    123767, 36457, 108577, 163148, 212491, 74636, 80390, 52061, 102320, 75795, 51903, 49798,
    120279, 47292, 207296, 70211, 20804, 223816, 79263, 59996, 93356, 8936, 9541, 1405, 52496,
    1898, 21398, 118163, 9090, 154599, 249772, 119776, 110018, 59172, 104141, 20748, 9943, 26333,
    31716, 50922, 116143, 85360, 1611, 283150, 92429, 110270, 243875, 257658, 29102, 39554,
    118245, 84783, 204578, 221528, 50838, 75977, 509, 143479, 154779, 50021, 21105, 163279, 1525,
    145453, 21695, 3117, 28764, 9728, 33575, 38900, 92447, 80298, 168735, 165482, 163200, 288958,
    102699, 242111, 108895, 39578, 36600, 103085, 141227, 93005, 199029, 138265, 27395, 49557,
    49526, 168053, 32409, 94381, 228876, 60780, 169512, 246032, 22300, 242018, 10431, 116890,
    30113, 2403, 61495, 34058, 47667, 26242, 163428, 158057, 2704, 218002, 80998, 240287, 72838,
    62522, 117395, 108655, 97667, 192758, 244791, 39539, 70691, 82856, 198657, 185696, 206706,
    100472, 224225, 218962, 11660, 100633, 128329, 204471, 191426, 92765, 10438, 166221, 145849,
    219372, 152118, 252502, 109568, 53633, 204759, 116492, 53676, 172371, 208444, 112143, 92853,
    103143, 118736, 124888, 102086, 232211, 214328, 228429, 167304, 32073, 229405, 299022, 189824,
    105193, 175488, 47511, 40746, 280386, 83207, 242177, 12425, 211293, 168189, 26910, 217713,
    232469, 108980, 206588, 179032, 138779, 104841, 82647, 120777, 63497, 12703, 169660, 117438,
    95387, 50308, 203484, 92398, 145388, 52703, 48061, 222676, 47346, 27586, 52750, 120075, 9153,
    108791, 157708, 1950, 142538, 108822, 189884, 157731, 185726, 175200, 155140, 192751, 129705,
    53230, 60965, 21878, 155194, 232030, 290793, 168296, 185118, 110798, 157814, 146153, 185352,
    110916, 154945, 166548, 120293, 173869, 146988, 104695, 268092, 232368, 131603, 116970,
    214319, 26764, 72014, 136331, 34096, 208460, 13100, 29717, 116986, 105006, 230946, 112201,
    111482, 314195, 41666, 62214, 219384, 248354, 2625, 131851, 197949, 248710, 11464, 97289,
    111579, 260420, 217960, 189060, 63861, 138675, 158650, 237672, 108877, 112389, 294588, 242204,
    72941, 232522, 81120, 111167, 143103, 137358, 22767, 40347, 83865, 12680, 185526, 152622,
    93783, 248767, 105432, 32101, 232534, 64013, 97735, 158481, 182363, 208414, 116741, 203664,
    63006, 259156, 228355, 64171, 299264, 314209, 199962, 221822, 284310, 219916, 293093, 167450,
    132494, 108137, 167458, 292911, 236250, 275892, 191696, 245194, 314233, 34551, 174082, 283275,
    108295, 87887, 235262, 87991, 88040, 65984, 250284, 142436, 284748, 302804, 276028, 217591,
    244940, 303681, 81458, 265603, 267030, 117503, 128499, 6108, 238229, 314254, 259789, 228559,
    130915, 250547, 34669, 289976, 177133, 117580, 218342, 298200, 155597, 130952, 195138, 119389,
    264471, 277589, 88935, 88987, 260006, 135618, 292230, 215412, 168254, 170909, 166031, 140680,
    314258, 231645, 313597, 270161, 287924, 57306, 95057, 7353, 295416, 57335, 73907, 314279,
    283966, 282150, 302471, 244224, 28201, 128677, 57696, 281172, 142051, 244724, 67981, 179839,
    245730, 161667, 189654, 103832, 188879, 18753, 193656, 184275, 127647]
private theorem eq37c0 : m36 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -4, 3) (1, 0, 1)
  c37c0 = m37c0 := by decide +kernel
private noncomputable def c37c450 : List Nat :=
  [47924, 196050, 18796, 78952, 127738, 304886, 295013, 34986, 221365, 304193, 19760, 253809]
private theorem eq37c450 : m37c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -4, 3) (1, 0,
  1) c37c450 = m37 := by decide +kernel
private theorem eq37 : m36 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -4, 3) (1, 0, 1)
  (c37c0 ++ c37c450) = m37 := (fastChain eq37c0 eq37c450)
private noncomputable def c38 : List Nat :=
  [35101, 81872, 51544, 20084, 74556, 96, 32257, 25255, 8112, 203194, 273875, 228180, 32868,
    102351, 59378, 52165, 55, 75904, 8436, 47741, 241882, 181593, 39763, 248345, 296484, 189153,
    240406, 45922, 230828, 273752, 198067, 91260, 203606, 20385, 116334, 100421, 143746, 85386,
    151224, 123111, 85568, 166615, 144092, 3239, 145775, 184448, 85986, 55859, 97004, 224563,
    147061, 197653, 4101, 158696, 152522, 237003, 171931, 146565, 152721, 54232, 269328, 91787,
    291670, 50357, 200298, 263952, 304984, 169992, 164485, 281300, 210704, 24902, 239802, 298871,
    154311, 20034]
private theorem eq38 : m37 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35101, 25255, 25276, 8112, 154018, 51705, 275737, 25430, 32868, 102351, 189153, 198522, 79932,
    25447, 288318, 59378, 59185, 222325, 29419, 26348, 218203, 36349, 109984, 52518, 21272, 9389,
    131103, 123834, 76810, 92704, 82275, 181593, 39763, 248345, 94443, 20385, 1137, 85386, 85452,
    224164, 9251, 228258, 142225, 198067, 166615, 266413, 46058, 110761, 194273, 82630, 143163,
    203606, 51389, 78235, 70763, 116334, 1469, 168778, 181827, 51466, 118621, 194203, 145775,
    96354, 94516, 94611, 61936, 22381, 228391, 110955, 130422, 85986, 97004, 182049, 12151,
    163896, 143815, 3826, 37047, 248726, 78082, 197653, 263437, 119253, 308147, 100979, 130593,
    12540, 152522, 97514, 87131, 269328, 37844, 116759, 256686, 91787, 314303, 147819, 314314,
    275755, 14952, 304984, 271949, 214978, 284763, 164485, 307957, 251070, 173212, 304762, 314332,
    149289, 183030, 187700, 34862, 308070, 239802, 69315, 19067, 135148]
private theorem eq39 : m37 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [25255, 69, 139, 69962, 240043, 8244, 25430, 224054, 51705, 20456, 219207, 25447, 275737,
    189153, 75904, 198522, 25771, 273875, 59378, 163242, 52165, 31739, 79847, 85278, 731, 20826,
    222325, 240474, 29419, 21372, 80443, 76810, 20385, 219268, 39634, 60020, 109984, 26348,
    218203, 71217, 241882, 221551, 82608, 212504, 178930, 1044, 70803, 143746, 142212, 228258,
    236931, 9982, 123834, 181593, 31981, 166626, 191181, 180650, 152071, 96326, 55859, 29669,
    194273, 224563, 79973, 37047, 124393, 78082, 105173, 3977, 236799, 51389, 232496, 147182,
    155377, 82794, 45799, 198625, 144459, 198775, 8976, 91339, 203362, 92704, 156822, 29111,
    253521, 211914, 120046, 181827, 240197, 138515, 40461, 76188, 288975, 3239, 145775, 291317,
    239422, 27801, 46058, 247998, 110955, 156777, 71482, 53090, 55812, 85986, 96994, 11967,
    222447, 182049, 55945, 12151, 158092, 136973, 147061, 232416, 152231, 55317, 223079, 50096,
    191499, 111740, 136345, 237552, 171931, 197671, 104927, 22872, 26285, 152721, 116759, 91787,
    159348, 314303, 179401, 314347, 314357, 33391, 56429, 252170, 314383, 274967, 160563, 160578,
    246954, 261420, 309138, 161138, 307963, 244679, 135708, 149289, 187700, 180568, 210535,
    210704, 69315]
private theorem eq40 : m37 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [81872, 51544, 8135, 240043, 35594, 136948, 55, 219207, 203194, 273883, 32868, 31682, 79847,
    222325, 52165, 76810, 20456, 75904, 8436, 240474, 47741, 25430, 85278, 241882, 131030, 181593,
    248345, 296484, 29419, 71217, 45953, 85568, 85461, 230828, 198067, 166626, 40418, 191181,
    224563, 71196, 74815, 45799, 1044, 1511, 28687, 198625, 116334, 21372, 1469, 143746, 151224,
    156822, 211914, 22202, 10077, 60524, 166611, 50941, 138515, 144092, 1759, 232204, 172162,
    288975, 3239, 145767, 180650, 50065, 157659, 154942, 247998, 96326, 55859, 97004, 54741,
    297702, 2478, 163896, 147061, 105175, 3977, 223079, 197653, 51389, 163737, 197671, 37724,
    104927, 151772, 152721, 54232, 155377, 211410, 291670, 179401, 182437, 200298, 263952, 254430,
    238171, 314357, 33391, 160563, 160578, 137866, 269209, 180568, 210704]
private theorem eq41 : m37 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25255, 228144, 25276, 69, 69962, 35144, 25430, 51632, 35546, 20232, 148, 27322, 217, 154043,
    20627, 281, 70539, 91120, 33227, 189153, 58984, 51705, 206324, 20456, 154332, 31739, 25447,
    39204, 82794, 59109, 20447, 524, 228197, 20385, 185614, 102640, 59485, 93356, 100279, 76709,
    212491, 36457, 79263, 175168, 36515, 59378, 102320, 79628, 29419, 85360, 118163, 145241,
    52061, 95255, 27395, 47292, 8936, 26348, 249772, 222325, 79203, 70432, 104458, 49798, 50021,
    20847, 92704, 118245, 221551, 118267, 1223, 51939, 144459, 9090, 107522, 236931, 123838,
    116012, 36365, 108891, 21372, 50922, 218203, 84792, 28764, 154645, 277478, 110270, 228281,
    76810, 20748, 49557, 109984, 8976, 85452, 142212, 230415, 9728, 85482, 120046, 228258, 36673,
    48061, 52750, 203362, 39634, 181827, 246032, 110582, 145388, 52703, 91339, 120075, 32409,
    36142, 96258, 138515, 21737, 61243, 129705, 53230, 277424, 61904, 92765, 138265, 173949,
    116492, 47667, 173869, 152212, 53676, 116970, 136323, 212606, 232211, 307463, 277950, 41330,
    213690, 12151, 95661, 152341, 112041, 244791, 102409, 27586, 198657, 253521, 240197, 22230,
    173496, 218962, 191181, 155140, 145775, 96354, 204471, 155194, 241263, 257727, 10431, 282839,
    173847, 185118, 110918, 110955, 131595, 156777, 71482, 288695, 173971, 26764, 194273, 124888,
    102086, 230946, 222447, 2575, 34296, 37047, 11464, 138954, 101743, 280386, 188364, 51389,
    294588, 249822, 232469, 50096, 151676, 40924, 130518, 63497, 151701, 97514, 108043, 12703,
    208365, 277921, 64013, 155377, 37844, 116759, 145678, 21541, 168770, 214257, 2009, 155131,
    11660, 151436, 266725, 239422, 46058, 219372, 228391, 247998, 166554, 53090, 230474, 136772,
    116518, 111482, 182049, 219384, 55945, 158092, 136973, 143815, 263797, 248710, 248726, 203606,
    103383, 263437, 239499, 108993, 191499, 308147, 130593, 171931, 131989, 112639, 12680, 185526,
    96776, 248767, 169660, 32101, 26285, 169154, 158481, 208414, 185204, 230960, 125008, 232592,
    314303, 282895, 275892, 314389, 108225, 314405, 314416, 266906, 284879, 108321, 273986,
    297036, 34561, 314435, 214976, 125612, 198204, 81458, 265603, 66275, 267030, 226050, 186748,
    6108, 252170, 312561, 259789, 221989, 250547, 254748, 274899, 274967, 274108, 155597, 195138,
    250707, 187221, 283783, 220700, 311567, 198319, 160826, 261420, 288445, 260006, 113691,
    135618, 288362, 67541, 170798, 173212, 244679, 161352, 7353, 260083, 309424, 314462, 313720,
    182935, 134290, 314477, 149289, 244224, 57696, 281172, 264638, 264649, 140973, 187700, 34862,
    287028, 295540, 230648, 288103, 106990, 69315, 34986, 221365, 115453, 115715]
private theorem eq42 : m36 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [35101, 8112, 110, 154018, 75813, 33410, 28402, 28330, 49471, 277651, 70211, 20600, 49506,
    49445, 324, 109836, 80390, 79316, 150870, 184387, 8525, 8549, 163148, 9541, 84783, 288318,
    52496, 283150, 92429, 183651, 94443, 49478, 104141, 59185, 1405, 39578, 26333, 1137, 36600,
    93005, 168053, 163242, 165482, 75977, 60780, 169512, 96093, 2704, 39554, 85386, 103085, 3117,
    224164, 141291, 116171, 180369, 108791, 228876, 39763, 242111, 116890, 34058, 181728, 214328,
    82630, 189824, 105173, 111579, 72838, 97667, 509, 207904, 207296, 116143, 52520, 21272, 1611,
    168735, 163200, 181593, 100472, 192751, 94516, 116263, 268092, 130422, 86334, 131603, 214319,
    280471, 112143, 34096, 85986, 105006, 158057, 62214, 30364, 29824, 34281, 204698, 63861,
    138675, 242177, 12425, 206588, 33910, 82647, 81120, 152494, 152522, 152622, 87131, 50308,
    259156, 203484, 73093, 91787, 219916, 310770, 314487, 174082, 314506, 304984, 176472, 271949,
    191882, 284763, 302804, 307957, 73907, 142051, 308070, 188879, 127647, 47924, 18796, 78952,
    253809]
private theorem eq43 : m42 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [36315, 81872, 8112, 58965, 20211, 184418, 277650, 288397, 35558, 49471, 168017, 74599, 8515,
    555, 8820, 109836, 145404, 71217, 211211, 240474, 150819, 9541, 33979, 21398, 1593, 287166,
    21272, 198447, 124079, 123455, 112143, 87230, 108655, 224686, 207904, 20489, 27369, 151081,
    3117, 52536, 154396, 268092, 130422, 86334, 172375, 78016, 13121, 97148, 184588, 83656, 86924,
    3816, 131851, 30391, 12248, 189824, 236137, 282758, 55317, 147155, 33910, 291859, 111740,
    152522, 260787, 223628, 97667, 136281, 211437, 180689, 269638, 56429, 242837, 6278, 113473,
    246954, 247049, 88931, 245296, 106650, 219078, 18796, 313229, 58757, 107414]
private theorem eq44 : m42 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [36315, 27252, 8114, 25771, 32250, 36331, 184426, 141196, 142207, 26311, 20556, 35558, 70211,
    48344, 49471, 33270, 277651, 214121, 8244, 80410, 731, 59373, 145404, 59065, 20826, 198481,
    74599, 1593, 240185, 8525, 555, 240474, 110207, 110224, 212504, 83005, 287166, 59842, 55812,
    49910, 21105, 71217, 59605, 151081, 50138, 150956, 198447, 222384, 291325, 144481, 206637,
    151489, 119032, 105173, 33908, 147182, 224686, 20489, 27369, 739, 141291, 181593, 2096, 11115,
    280335, 34058, 154962, 22445, 268082, 86334, 184588, 313495, 131851, 30391, 193479, 2704,
    77582, 97311, 282758, 55317, 4954, 81042, 185954, 260787, 108654, 190625, 203664, 285172,
    83962, 214244, 198182, 265648, 281905, 269638, 6278, 153106, 24487, 148776, 263498, 246954,
    255021, 268569, 126652, 247238, 231242, 281127, 300043, 291615, 18117, 47924, 239787, 313229,
    206966]
private theorem eq45 : m42 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [240043, 35558, 139, 154018, 224054, 33410, 25771, 277651, 28402, 8525, 45700, 51165, 28330,
    8244, 20556, 26311, 79847, 198481, 33270, 9541, 70211, 214121, 47308, 212504, 203171, 85278,
    731, 20826, 21695, 21398, 59065, 51903, 8549, 138133, 290292, 223816, 28966, 184387, 163148,
    70888, 21105, 71217, 145453, 52496, 141227, 154599, 92429, 150956, 59842, 219207, 183651,
    171802, 240474, 49526, 1611, 93005, 83005, 243875, 180369, 144092, 180650, 27369, 47339,
    198775, 39554, 33979, 3117, 168053, 33575, 165482, 181593, 102861, 242111, 72563, 242018,
    206637, 34058, 55812, 112143, 53743, 214326, 79973, 167304, 13282, 2704, 105173, 194317,
    147182, 104841, 82647, 198654, 1405, 222676, 36600, 52493, 168735, 94381, 207362, 76188,
    185074, 92517, 91266, 192751, 2096, 11115, 151489, 157814, 154962, 119032, 268092, 131603,
    72014, 96961, 184588, 3816, 131851, 12184, 105193, 282758, 55317, 175508, 138675, 242177,
    204915, 206588, 130582, 81120, 237552, 266460, 197671, 138826, 93783, 108655, 136281, 116741,
    203664, 259156, 91787, 219916, 236250, 174082, 191934, 314357, 303681, 170307, 245225, 269638,
    56429, 265684, 314523, 148776, 263498, 203915, 246954, 88935, 179839, 260246, 106650, 219078,
    180568, 243640, 188879, 127647, 18796, 222567]
private theorem eq46 : m42 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [204280, 27252, 25293, 69962, 192611, 129778, 148, 35558, 8244, 166045, 25771, 184426, 48294,
    25430, 39204, 31743, 82794, 35546, 26311, 45681, 74599, 51705, 20456, 192669, 406, 33270,
    8279, 20556, 59065, 70148, 70539, 281, 154332, 231895, 51165, 33544, 76709, 198481, 70211,
    196923, 20627, 95174, 214121, 58984, 224054, 93356, 91120, 123767, 163148, 45700, 33449,
    39461, 48344, 59485, 229183, 219207, 25447, 171794, 240474, 49798, 47339, 1593, 555, 222362,
    1297, 51899, 85278, 20826, 222325, 118163, 168735, 236931, 59669, 29419, 9017, 93005, 1223,
    731, 20847, 59605, 240185, 212504, 110254, 287166, 59842, 198654, 198625, 49557, 144459,
    31716, 71217, 39634, 9572, 9447, 165482, 32461, 181593, 21224, 108891, 70888, 21105, 49526,
    22959, 26348, 8976, 21377, 9090, 253521, 230415, 120046, 110207, 83005, 28966, 79957, 86176,
    35569, 79203, 21372, 25644, 218203, 145456, 59731, 82856, 181885, 154645, 110270, 9805,
    228258, 36142, 205894, 94381, 31981, 261619, 138515, 144092, 190710, 96354, 198447, 22445,
    247998, 27836, 10649, 11967, 222447, 34296, 188364, 79293, 83780, 145678, 52468, 102409,
    109984, 70432, 39609, 266634, 4771, 10836, 91266, 129705, 204471, 242018, 291325, 144481,
    138265, 27801, 152071, 166221, 151489, 157659, 154942, 166548, 204759, 55812, 128427, 136331,
    278081, 29719, 194273, 2478, 117107, 184588, 229281, 158092, 37047, 2704, 138954, 105173,
    55317, 223079, 103383, 151621, 294588, 204915, 147182, 185954, 237552, 203262, 198775, 45953,
    9153, 207362, 72413, 240197, 102861, 77418, 144319, 246214, 40461, 185074, 84937, 53230, 2096,
    240218, 221678, 217515, 138254, 34058, 154962, 212585, 116492, 121493, 119032, 230472, 173971,
    268082, 172371, 199839, 245127, 116621, 138648, 112297, 251920, 12151, 3816, 169081, 143815,
    138941, 248710, 193336, 97311, 41754, 3977, 236799, 40707, 282758, 175508, 51389, 81042,
    12392, 211293, 225042, 61693, 50096, 206588, 108993, 104833, 63497, 169430, 151715, 208365,
    287471, 64147, 298487, 132227, 216486, 223714, 290800, 314541, 274307, 137404, 186311, 64561,
    242428, 314552, 182436, 314561, 42254, 191726, 106196, 196513, 314347, 135524, 125612, 236008,
    303681, 198182, 314588, 81458, 15427, 222271, 170307, 267030, 283282, 197764, 312561, 221997,
    137622, 201194, 274899, 300846, 51129, 148776, 263498, 160578, 311567, 246954, 233679, 135618,
    288362, 268569, 161138, 292230, 166031, 252016, 187437, 247194, 247238, 184328, 309424,
    313720, 187540, 135708, 179839, 295446, 187700, 223291, 260246, 90369, 68686, 92198, 202377,
    251394, 227310, 18117, 259450, 128822, 95609, 295540, 284130, 196093, 38619]
private theorem eq47 : m36 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [228144, 25276, 20216, 35144, 25263, 136948, 51632, 27322, 154043, 28494, 192628, 189153,
    115786, 8525, 223816, 52061, 1511, 9541, 39578, 47284, 154599, 249772, 36673, 212491, 84814,
    1405, 35628, 145453, 1611, 241907, 96994, 28402, 33227, 8936, 118245, 28764, 33575, 180786,
    242111, 207417, 185118, 156777, 13282, 105193, 130593, 116012, 185614, 45799, 95255, 27395,
    48061, 222676, 50922, 27586, 52750, 198657, 29111, 9728, 204578, 151376, 2009, 21737, 155194,
    248251, 61407, 271246, 173847, 146153, 110918, 53676, 131603, 136772, 102086, 277950, 230946,
    208497, 79973, 167304, 76293, 228993, 183743, 53994, 147061, 77582, 108877, 302988, 125008,
    232592, 275892, 259789, 34669, 140286, 155597, 309138, 170798, 180568, 188879, 221365]
private theorem eq48 : m47 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [228144, 25276, 69914, 8219, 32250, 35144, 25263, 8114, 228197, 27322, 154043, 142207, 59373,
    189153, 80410, 175168, 69940, 49471, 49910, 59378, 217, 70474, 168788, 249772, 36331, 115786,
    75865, 25815, 36457, 1511, 84792, 110224, 38943, 33227, 185614, 219226, 101687, 52703, 8936,
    118245, 151081, 36673, 212606, 76293, 4954, 33908, 116012, 95255, 27395, 70940, 50922, 145404,
    27742, 45971, 50138, 131353, 100748, 151376, 21737, 155140, 61263, 257727, 222384, 61407,
    251898, 110918, 131595, 53676, 240252, 213690, 136973, 191484, 13282, 193479, 158377, 77582,
    151701, 40347, 265648, 6278, 94058, 149504, 187758, 247507, 221365]
private theorem eq49 : m47 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 30 m49 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [228144, 25276, 20216, 32250, 69914, 8219, 70018, 25263, 8114, 136948, 69940, 35120, 142207,
    51569, 28494, 189153, 80410, 217562, 49469, 240090, 115786, 217, 49910, 1511, 70474, 168363,
    36331, 75865, 20520, 25815, 203224, 145453, 38943, 118946, 219226, 52937, 84878, 151081,
    82980, 110041, 131353, 41174, 186059, 53994, 116012, 95255, 101687, 27395, 70940, 45971,
    50138, 110224, 180786, 240487, 100748, 284618, 21737, 213652, 257727, 271246, 232041, 110918,
    240252, 118736, 23401, 12091, 62281, 193479, 103358, 147061, 4954, 102117, 33908, 144549,
    173530, 109019, 158952, 181791, 213747, 309138, 309464, 231626, 309860, 210002, 153375,
    243570, 252413]
private theorem eq50 : m47 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [69887, 69900, 20216, 8219, 35144, 136948, 25263, 28494, 51632, 51911, 8114, 51569, 154043,
    27322, 36331, 719, 223816, 70101, 28402, 115786, 189152, 84814, 52061, 35628, 49469, 75865,
    49934, 212491, 1405, 145453, 70474, 796, 818, 231976, 38943, 186059, 192628, 1511, 101687,
    47284, 151083, 1611, 156822, 151376, 60813, 241907, 123897, 207417, 208497, 228993, 33227,
    27395, 39578, 27586, 29111, 82980, 284618, 218962, 242111, 11660, 271246, 71418, 173847,
    135337, 2449, 77530, 251898, 240252, 131603, 55859, 96994, 80893, 86555, 62281, 33908, 281639,
    125008, 232592, 219814, 213747, 309138, 270126, 287924, 309860, 226889, 189654, 180568,
    188879, 221365]
private theorem eq51 : m47 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [204280, 20216, 69962, 129778, 148, 49445, 192669, 8244, 136948, 51632, 28494, 324, 35144,
    27322, 20290, 25430, 25771, 154043, 20627, 91120, 45700, 35546, 33227, 45681, 219207, 118151,
    20456, 26311, 192628, 59065, 8525, 198481, 20556, 33270, 184387, 224054, 28402, 51165, 214121,
    75904, 82794, 244572, 49934, 212491, 185614, 178930, 163148, 39461, 223816, 571, 240474,
    49798, 48344, 70227, 20826, 52061, 70211, 95174, 85278, 9943, 29419, 207310, 731, 47292,
    50922, 236931, 51903, 154779, 8936, 82240, 818, 28764, 9728, 212504, 83005, 168735, 9982,
    91197, 110018, 52165, 76810, 110356, 1511, 27395, 39578, 35628, 31716, 21695, 21398, 95981,
    93005, 80477, 71117, 85482, 241882, 75925, 9447, 36142, 104506, 1405, 93356, 21377, 85360,
    52496, 154599, 39634, 110254, 204578, 180786, 131030, 181593, 9541, 71217, 145453, 151224,
    1611, 9090, 9017, 168053, 219268, 110270, 228258, 165482, 39658, 266634, 144092, 242097, 2478,
    242177, 72838, 59996, 45799, 108891, 21105, 244791, 39554, 70691, 33979, 118245, 156822,
    33575, 94381, 288959, 261619, 166626, 138515, 189884, 246032, 11660, 242018, 61407, 241907,
    10438, 123897, 135337, 207417, 247998, 53633, 129930, 96994, 118736, 163428, 13282, 228993,
    12392, 62522, 232496, 211393, 71196, 198625, 49557, 1525, 109984, 8976, 1070, 45953, 183671,
    82856, 198657, 253521, 120046, 118621, 214257, 138473, 60780, 224225, 60813, 40418, 60893,
    185726, 185074, 81996, 218962, 3239, 204471, 180650, 138265, 1853, 61495, 40186, 157659,
    154942, 252504, 204759, 26242, 152212, 184448, 55812, 26764, 72014, 92853, 11967, 224563,
    297702, 232211, 119196, 103210, 117107, 41666, 228987, 29822, 12151, 34296, 124393, 2704,
    53994, 105193, 237672, 108877, 138779, 191503, 72971, 82647, 92398, 21372, 52695, 52468,
    49526, 47346, 27586, 39609, 9153, 29111, 22202, 168151, 206706, 32472, 144319, 2009, 40461,
    76188, 185761, 232204, 175200, 60562, 192751, 21598, 129705, 116395, 221678, 92765, 110646,
    47757, 291317, 249403, 166221, 2403, 185118, 217258, 146153, 152118, 253979, 110918, 34058,
    108845, 166548, 212585, 116492, 230472, 173971, 232368, 131603, 172371, 136772, 136331, 96961,
    55859, 230946, 112203, 111482, 79973, 167304, 158092, 138941, 144677, 183743, 147061, 232416,
    260420, 152231, 3977, 236799, 55317, 223079, 77621, 72850, 211293, 72199, 26910, 232469,
    50096, 206588, 147182, 108993, 109477, 104841, 81120, 117405, 168526, 111740, 136345, 237552,
    143103, 169421, 22767, 124806, 266460, 151715, 27928, 83865, 138826, 12680, 22840, 125008,
    97824, 271301, 137404, 290826, 293093, 159348, 167458, 157031, 236224, 275892, 232982, 174082,
    283607, 159867, 303685, 170307, 267030, 252170, 314254, 259789, 6230, 125838, 314523, 113287,
    196673, 250547, 218342, 298200, 240361, 155597, 119389, 160563, 308827, 160578, 311567,
    246954, 135618, 309138, 292230, 215412, 166031, 89197, 247186, 287924, 7353, 309860, 195541,
    226889, 134249, 149289, 313024, 260128, 80344, 230600, 314598, 179839, 189654, 227310, 180568,
    259291, 309740, 215946, 243640, 247579, 47924, 284130, 210704, 275582, 69315, 285771, 221365]
private theorem eq52 : m36 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [81872, 228145, 55, 35594, 49951, 75813, 25840, 35120, 49478, 281, 70297, 59207, 31682, 59109,
    198522, 32868, 143479, 283150, 104141, 85568, 84783, 75795, 28330, 509, 138133, 36600, 85461,
    9388, 82275, 9642, 229309, 198067, 155194, 131584, 211137, 60104, 1044, 28687, 50021, 48061,
    222676, 3117, 194197, 157708, 40386, 10077, 50941, 168926, 288975, 191426, 254052, 26524,
    261061, 109568, 268092, 54741, 102086, 53759, 158057, 248710, 189824, 97289, 107846, 105175,
    175488, 119253, 72941, 46417, 63497, 163737, 260788, 40347, 185526, 152622, 269401, 179401,
    263952, 225492, 304368, 148096, 254430, 33391, 121556, 228559, 148766, 277394, 18796]
private theorem eq53 : m52 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [25293, 55, 184426, 33544, 31739, 39204, 139, 28330, 281, 231895, 70297, 51705, 59109, 33449,
    123767, 25447, 49478, 196923, 143479, 222362, 85568, 249772, 122046, 243875, 91339, 85452,
    3117, 240177, 9389, 36673, 9642, 180369, 37047, 75795, 104458, 52680, 70803, 36600, 218203,
    1297, 118163, 142212, 154645, 185696, 155194, 71418, 22445, 208444, 194273, 3816, 105173,
    144459, 48061, 222676, 120075, 116158, 35668, 28966, 31981, 207362, 102861, 167172, 21713,
    92517, 191426, 172266, 109568, 288695, 268092, 116970, 29719, 102086, 53743, 53759, 277950,
    197949, 32073, 248710, 97289, 111579, 282758, 61693, 294588, 63497, 232592, 298487, 179401,
    33391, 170798, 161138, 187377, 244679, 231645, 121067, 270161, 135708, 244224, 210405, 251394,
    295540, 127647]
private theorem eq54 : m52 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [69887, 25293, 69900, 406, 35558, 184426, 8333, 139, 35120, 70148, 115786, 49469, 74599, 70101,
    31743, 39204, 20539, 48294, 25447, 110207, 150956, 9805, 20472, 189152, 33449, 222362, 85452,
    240185, 796, 249772, 37047, 51569, 281, 51911, 157539, 70940, 85568, 154645, 29719, 184561,
    41356, 12184, 58984, 231895, 33544, 59669, 60104, 144459, 25644, 222676, 1297, 118163, 35668,
    72413, 102861, 284618, 53351, 71418, 91565, 268082, 199839, 11409, 102086, 53743, 53759,
    12134, 3816, 248710, 61693, 281639, 63497, 163737, 300242, 269401, 135524, 309920, 161138,
    314612]
private theorem eq55 : m52 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [8085]
private theorem eq56 : m52 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R03.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-2,1) (1,0,1) R03.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-4,-1) (1,0,1) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-4,-3) (1,0,1) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-8,-5) (1,0,1) R03.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-8,-7) (1,0,1) R03.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-8,-7) (1,0,1) R03.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-8,-5) (1,0,1) R03.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-4,-3) (1,0,1) R03.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-8,-1) (1,0,1) R03.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-8,-3) (1,0,1) R03.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-8,-3) (1,0,1) R03.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-8,-1) (1,0,1) R03.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-4,-1) (1,0,1) R03.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-8,-1) (1,0,1) R03.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-8,-3) (1,0,1) R03.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-8,-3) (1,0,1) R03.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-8,-1) (1,0,1) R03.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-4,-1) (1,0,1) R03.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-8,-5) (1,0,1) R03.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-8,-7) (1,0,1) R03.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-8,-7) (1,0,1) R03.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-8,-5) (1,0,1) R03.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-4,-3) (1,0,1) R03.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-8,-5) (1,0,1) R03.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-8,-7) (1,0,1) R03.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-8,-7) (1,0,1) R03.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-8,-5) (1,0,1) R03.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-4,-3) (1,0,1) R03.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-8,-1) (1,0,1) R03.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-8,-3) (1,0,1) R03.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-8,-3) (1,0,1) R03.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-8,-1) (1,0,1) R03.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-4,-1) (1,0,1) R03.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-8,7) (1,0,1) R03.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-8,5) (1,0,1) R03.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-8,5) (1,0,1) R03.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-8,7) (1,0,1) R03.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-4,3) (1,0,1) R03.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-8,3) (1,0,1) R03.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-8,1) (1,0,1) R03.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-8,1) (1,0,1) R03.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-8,3) (1,0,1) R03.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-4,1) (1,0,1) R03.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-8,3) (1,0,1) R03.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-8,1) (1,0,1) R03.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-8,1) (1,0,1) R03.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-8,3) (1,0,1) R03.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-4,1) (1,0,1) R03.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-8,7) (1,0,1) R03.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-8,5) (1,0,1) R03.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-8,5) (1,0,1) R03.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-8,7) (1,0,1) R03.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-4,3) (1,0,1) R03.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,2,4) (0,-1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done36

theorem complete : Certified 17 29 dirs17 dirs29 (1,2,4) (0,-1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo3.R03.NegY
