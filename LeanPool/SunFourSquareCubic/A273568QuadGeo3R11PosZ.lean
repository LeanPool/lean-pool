/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R11Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R11.PosZ
/-- Packed bitset 0 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask0 : Nat := sunMask% [
  "f89f0fc00f0fd8cf8fc0fffdffffffc2ff0dc84g10/1ff9dc10f4dffffffff0ffdcc4f4dc02f0ff55f5dc8",
  "1f8dd11f1dc2ff0de45f4fe4444dfee66ff4f44dffffffc64f4dc444g14/c544ddg12/df555de66f7ff55f",
  "5dcc7e4fddddddg114/8011ff8f154f988f4f82f1g15/041g15/1094ffffffff44fffcc474ff00f4fb3195",
  "ff899cfd15f5f8f41g110/88989b8a8c89988c8988f889g12/aaeafbffffffb9bb99g13/8aff9ccccfd888",
  "ffbb999998c9899dddf998fc8c980381f808809b8ce0dc8fc1g13/80c8f9fffffff13b19a33a2ffffffff0",
  "0ff9fc4d4d9f1f1bf11919ffffffd1f959ba6a2b8010fbffffff98948f80f0fbffffff82508b9854fbffff",
  "ffb13f9fc574cffffffff01ffbdd57df80ff8bb1f99bae32ebdf119f8250fbcf744f8f04099f8409g12/cf",
  "444d8f46f9ffffffbf3719cff44dffffffff4ff9df555faf0f4bbf19199f1119ff1919ffffff99999b88c8",
  "89ffffff88f889ffffff9ff889a8c8f9g12/ebfaabfffffffaaffbffffffc88f9bbbffbb88f8afffffff8a",
  "caa9805f0f8f4f09b8e4098ff809g12/80c0f9ffffffb1f359g13/44ffdcc445d88ff2bf15919985109d15",
  "1598f5009c2ff4bc22f49faef59f2fff9ffffffc22f6bcffffbfffffff3ff59c32f69fffffff22ff9df7f5",
  "defff4ff73f59fa3f4df77f5be2ef6b8f101f8f200fffffff9ff81fffffff8f0f0f8f40g10/331f8f000ff",
  "fffffff0fffcf44cf8f0f0fff191fafb22fdf11ff8ff02fc455cf8001899f859991f199g12/aaf3fbg12/8",
  "50189fffffff44ffdcd55cf810f8bb199998a1f8fd113998241f9c4544f91111f9884g14/82802g14/b3b1",
  "f8f000ffffffff00fffcccfcf900f2fbf3b3faa72ffd131ff8a428fff108ff00f0ff884fff0f02ffffffff",
  "65f4ff7f2fffffffff9bf9ff1f80ffffffff00ffffd555ff01f0ff1191ff8f00ff1111ffad88fef322bef6",
  "66fbfb7bbaff2fbffffffbf223faf62fbffffffbf333bg14/2ffbefeeffafff2bff7f7faf3a2fffffffaf6",
  "22bc455fffffffffcf4fdc4f4fdg12/d5f5g14/c5f4fdfffffff44fffee77ffc4fffff55dfdcf74ffd555f",
  "dd77ffdg12/baaf2b88f989ffffff820199f041f9ffffffb3331981010ffffffff01ff9cc454dffffffb11",
  "9198811f9df1919a2430ba118fb83fcf9b9ac0981ff09ffffffc308098348f9ffffffbf3b198f0c19fffff",
  "ff11fffcd4e4da32f2bb1fb9d891889d119198348098a900b8af889ffffff97f319ffffffa39009a3d0f9f",
  "fffffb3b339g13/2fffbcfd44db39f1bb39939ced4fdd7d75d83d00991f19fb333bf99b71f91f11fffffff",
  "9311ffb373ffffffffb1f31f91111ffffffff11fffdd555ff91f1fb11f1f99111fd9111fdfd55g109/ef54",
  "cfdf444ffff44fcff44fffffffff44cfcf44g10/775fcff64g13/cf4f4fcf5f4fff5d5fdf554fdf5d5fcf4",
  "54ff99f9bff9999f99fb9f9f999fffffffbbbbbfbdff9fffffff9bfd9f99999fffffffbbffbffdddff99f9",
  "bf99999fdf999fbbbfbffddddffffffa2222bbaae2ba2f22bffffffa2222bg12/b73f7bg13/66fffee676f",
  "a22f2fb33f3baf322bf3333bf2623ba0100f800f0f98840fa2ff2fffffff82010f8040ffffffffb1331fa1",
  "040ffffffff80fffdc644f800f4fbf1d1f99131fd19f1f82450f809f2f848f0f98af1f84ff1fffffffa2af",
  "2fd5g10/b1bf5f919f1ffffffff4cffffecf4fc4cf4fb19f1fcdff4fd19f1f92cf0f8ff88baff2099ff409",
  "8ff889ffffff9ff00f8ff0f9ffffffbff319cff46dg11/9dff44dffff1bbfff198ff00fdff1198ff009843",
  "0fb88a8cbb8b46b80f04bffffffaa204bg13/1375baf205ffffffff46fffcceccf802f6fb1b95f8af0cbd1",
  "315b82f14b"]

/-- Packed bitset 1 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask1 : Nat := sunMask% [
  "f01f0fc00f0fd88f8fc0fffdffffffc2ff0dc04g10/1ff1dc10f0dffffffff0ffdcc4f4dc00f0ff55f5dc8",
  "1f0dd11f1dc2ff0dc45f4fc4444dfee66ff4f44dffffffc64f4dc444g14/c5445dg12/dd555de66f7ff55d",
  "5dcc544fddddddg114/8011ff8f114f988f4f80f1g15/041g15/1014ffffffff44fffcc454ff00f4fb1195",
  "ff899cfd11f5f8f41g110/88989b888889988c8988f889g12/aaeafbffffffb9bb99g13/88ff9ccccfd888",
  "ffbb99999889899d99f998fc88980181b800809988c0980f81g13/8048f9fffffff13b19a33a2ffffffff0",
  "0ff9fc4d4d9f1f1bb11919ffffffd1f919b26a2b8010fbffffff98948b80f0fbffffff82108b9050fbffff",
  "ffb13f9fc554cffffffff01ffbdd55df80ff8bb1f99baa32abdf119b8250fbcf544f8f00099f8409g12/cf",
  "444d8f40f9ffffffbf3319cff44dffffffff0ff9df555f8f0f0bbf19199f1119ff1119ffffff99999b8888",
  "89ffffff88f889ffffff9ff88988c8f9g12/abfaabfffffffaaffbffffff888f9bbbbbbb88f8afffffff8a",
  "c8a9805f0b8f4f0998c4098ff009g12/8040f9ffffffb17319g13/44ffdcc445d80ff2bb15919985109d15",
  "1198f5009c2ff4bc22f49faaf59f2fff9ffffffc22f4bcffffbfffffff3ff59c32f69fffffff22ff9df7f5",
  "dcfff4bf33f59fa3f49f33f5be26f6b8f101f8f000fffffff9ff01fffffff8f0f0f8f40g10/331f8f000ff",
  "fffffff0fffcf444f8f0f0fff191faf322fdf11ff8ff02fc455cf8001899f859991f199g12/a2f3fbg12/8",
  "10189fffffff44ffdcd55cf810f8bb11999881f8fd111998241f9c4544f91111f9884g14/82000g14/1331",
  "f8f000ffffffff00fffcccfcf900f2fbf3b3faa32ffd111ff82400fff100ff00f0ff884fff0f00ffffffff",
  "65f4ff3f2fffffffff9bf9ff1f00ffffffff00ffffd555ff01f0ff1191ff8f00ff1111ffad88faf322bef6",
  "66fbfb73baff2fbffffffbf223faf62fbffffffbf333bg14/2ffbefeeffafff2bff7f7faf322fffffffaf6",
  "22bc455ffffffffdcf4fdc4f4fdg12/d5f5g14/c5f4fdfffffff44fffee77ffc4fffff55dfdcf54ffd555f",
  "dd75ffdg12/baaf2b88f989ffffff820119f041f9ffffffb1331981010ffffffff01ff9cc454dffffffb11",
  "9198811f9df111982410b8118fb81f8f9998c0981ff09ffffff8308098148f9ffffffbf3b198f0819fffff",
  "ff11fffcd4c4da32f2bb1f919891809d1191983480982900b8af889ffffff93f119ffffff83900983d0f9f",
  "fffffb3b339g13/2bffbcfd44d939f1bb39939ced4fdd7d55d83d00991f11fb3333f99951f91f11fffffff",
  "9311ffb373ffffffffb1f31f91111ffffffff11fffdd555ff11f1fb11f1f99111fd1111fdf555g109/cf54",
  "4fdf444ffff44fcff44fffffffff444fcf44g10/775fcff44g13/cf4f4fcf5f4fff5d5fdf554fdf555fcf4",
  "54ff99f9bff9999f99d99f9f999fffffffbbbbbf9dff9fffffff9bf99f99999fffffffbbffbfddddff99f9",
  "bf99999f9f999fbbbfbffddddffffffa2222bbaa62ba2f22bffffffa2222bg12/b33f3bg13/66fffee676f",
  "a22f2bb33b3baf322bf3333bf2623b80100f800f0f98840fa2ff2fffffff82010f8040ffffffffb1331f81",
  "000ffffffff00fffdc444f800f0fbf191f99111fd11f1f82410f809f0f808f0f988f1f80ff1fffffffa2af",
  "2fd5g10/b1bf1f919f1ffffffff4cffffccf4fc4cf4fb19f1fcdff4fd19f1f92cf0f8ff88b8ff0099ff409",
  "8ff889ffffff9ff00f8ff0f9ffffffbff319cff46dg11/9dff44dffff1bbfff198ff00fdff1198ff009803",
  "0fb88a8cb98b44b80f04bffffff82204bg12/b1335b8f205bfffffff46fffcceccf802f6bb1395b88f04bd",
  "1315b82714b"]

/-- Packed bitset 2 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask2 : Nat := sunMask% [
  "ffbfbg11/bffffffdg11/dfb7g10/bffbg39/7g24/5fdfffffffdf5ffffffffdffffdg39/7fdg138/df75f",
  "fffbdfffdffdfdg54/d77dffdg12/bfdg121/cfbd9bfbbffbffffffabffbg26/bbfbbg17/bedeffdafffff",
  "bffd9bg18/efbdfffabefffcfffdeg17/aafcg27/e7ffbffffffbffffffffdfbg18/efbeg10/bebffffffb",
  "g60/bfffbffeg16/df74dfff66fbfff7fbg12/df75dd9f7efdffffffff7ffbg14/7fffff75dg15/7ffbg19",
  "/cedg29/dfdg36/eeg11/cg132/6fffffffdg13/dg18/bffdg14/e3fffff7fdfefffffffffdffeg131/cef",
  "fdfff7fdfdf7fdg13/eg36/77fffdg11/e7g18/6dffffffffef6g14/dg18/bffdg19/eeffdffeffffffffb",
  "g26/c7ffffffcfff9g14/dg32/effffff7fdffdfffffffddffcffdg16/ebbff6fffffffffeg17/bf7eg28/",
  "7fffffffffbg13/3g15/eff7fffffffffcf6fdg54/eeffffecg41/ebffbdffdg10/7dddff7dfdffffffff3",
  "f99g13/efffbfcefdg14/c7ffdg12/effefffffffbffbfffafffbfffffffff7fffaffeg10/bfbbg14/bfff",
  "efefffbfffffffffbg40/7bbfffffffff5ddfbfeg10/b7b9g18/eff4ddbbffffbfffbg27/77ffffffdffff",
  "5g16/7g29/7fffff75dg11/dfff7fdg278/bbffbg14/bffbg16/bbfffffbg120/effcfff8fffffefeffbbg",
  "10/dffdffa8g11/dg23/effffaaffffbffffffdg16/cfbffffcaffffcbfff8cg16/ddg11/9bg16/efffffe",
  "fffffcffffbffffffdg232/"]

/-- Packed bitset 3 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask3 : Nat := sunMask% [
  "ffbfbg47/bg64/dfdfffffffff7g13/dg180/dffdffffbdffffffffdg57/dffdg14/dg125/dffbbffbffff",
  "fffbffbg48/bffeg13/dg21/bffffbbg28/bg33/bffffffbg10/bg18/efbeg11/eg75/eg16/dfffdffffef",
  "bg24/dffffdg34/dg18/bg20/edg29/dg51/eg132/7g40/bg17/ebfffff7g149/effdfff7fdfff7g15/eg3",
  "6/7ffffdg31/6g11/6g14/dg41/eg43/7g58/effffffffdffdffffffffdffcffdg16/ebg33/7eg68/eg14/",
  "7fdg54/eg53/dg13/7dffff7dg10/3fbg21/efdg14/cg145/7bg10/5fdfbfeg10/b7fbg30/bfffbg107/df",
  "ffffdg297/bffbg17/bfffffbg120/effcfffbg10/bbg10/dffdfff8g40/bfffffbffffffdg16/cfbfffff",
  "afffffffff8g17/ddg11/bbg28/dffffbffffffdg232/"]

/-- Packed bitset 4 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask4 : Nat := sunMask% [
  "ffffbg30/dg16/bg64/5fdfffffffdf5ffffffffdffffdg180/dfffffffbdffffffdfdg57/dffdg12/bfdg",
  "121/cfffdffbbffbffffffabffbg48/befeg13/dg26/bg28/bbfdg31/bg17/bg18/effeg10/bebg74/eg16",
  "/dfffdfff7ffbfffffbg18/9f7g11/7ffbg20/7fdg15/7ffbg19/dedg29/dg192/dg32/bffdg14/ebfffff",
  "ffdg11/dg134/deffffff7fdfff7g15/eg36/7ffffdg11/e7g18/6dg10/7g14/dg21/dg19/efffdg11/bg2",
  "7/7ffffffcfff9g47/effffffffdffdffffffffdg22/efbffeg29/7eg52/7g15/eg71/effffffdg46/dg13",
  "/7fffff7g11/7fdg23/dg14/cg16/effeg18/bg13/affeg28/bfffffeg13/bg40/7g11/5fdg15/7fdg62/7",
  "g79/dfff7fdg445/effeg14/bg11/dffdfffcg11/dg34/bffffffdg16/cffffffdafffffbfff8g17/ddg11",
  "/bbg28/dffffbffffffdg232/"]

/-- Packed bitset 5 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask5 : Nat := sunMask% [
  "ffbfbg44/bffbg64/dfdg18/dffffdg180/dffffffffdffffffffdg60/dg138/bfbbfbfffbfffffffbffbg",
  "26/bbfbbg34/dg21/bffffbg10/eg17/eag51/bg20/bg81/bg23/dfffdffffeg20/dffddd9ffffdg33/dg1",
  "9/bg21/dg81/dg154/dg18/bg28/eg148/dfffffffdg17/eg41/dg58/dg18/bg22/eg54/9g47/eg11/dfff",
  "ffffddffdffdg17/bg13/eg17/bg143/eg53/dg14/dddfffffdffffffffbfbbg20/eg16/dg146/bg10/ddd",
  "fbg12/bfbbg21/cffffffffbg98/dg12/dfffffdg297/bg20/bfffffbg150/dffdffecg40/eg12/dg340/"]

/-- Packed bitset 6 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask6 : Nat := sunMask% [
  "ffbfbg18/dg28/bg64/dfdfffffffdg10/dffffdg180/dffffffffdfffdffdfdg60/dg12/bg238/bfffffe",
  "ffffeg17/aag29/eg21/bg20/bg11/bfbffffffbg60/bg23/dffffffffefbfffffbg12/dfffdd9ffefdg11",
  "/bg41/bg19/dfdg29/dfdg36/eeg11/dg140/dg32/bffdg25/efffffffffdg134/dfffffffffdfdfffdg13",
  "/eg41/dg41/eg16/dg41/eg42/dg11/9g47/eg11/dffffffffdg23/bg87/bg28/cfffdg60/ecg41/ebfffd",
  "g31/bf9g21/eg16/dg30/bfffffffbg13/ag13/bfbg15/bfffffeg13/bg41/bbfffffffffddffbg12/bfb9",
  "g21/cfffbffffbfffbg107/dfffffdg452/dg22/dffdfffcg11/dg28/eeg11/dg16/dfbffffdfffffcbfff",
  "8cg16/ddg11/9bg16/eg11/cffffbffffffdg232/"]

/-- Packed bitset 7 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask7 : Nat := sunMask% [
  "ffffbfffffffdfdffffffffdffffffdffffddg15/bg19/dg13/dffdffdfbg21/ecfdfeffeffcffedffffff",
  "cecfedeefeg15/dcg20/dffefffffdffdfcffeg121/9dfffffffdffd9ffdfdbg17/ddg16/9dfdg13/ddffd",
  "ff9dfffffdfdfffdfdg121/ddff9bffffbbfeffafaeffag13/aefffbg30/ccfdfdfccffbbffd99g26/ecf9",
  "feffffeag16/a8fcfffffffff9fff9fbg24/dffbfffdf9g18/bffffbfffffffbffafaafffbffffffefffef",
  "bbfffbg37/bfffbbffffbaefffbg12/dfffffffffbbffefebg18/9fdfffffffffbffffbffffeg13/dfffdf",
  "ffeffbffffffbfffbbg19/decg27/edcfdg16/eg20/ccg28/dffdfffffffffefefffffcdg13/cfcfdfffff",
  "ffdfffdg21/dddfefffffffdddg31/bffd9g13/effffcg12/bfff9g18/dfffdg11/dbfeffcdg121/dfffff",
  "dfffffffffdfdffddg13/eg41/dffffffffddfeg16/ddffdffdfddfd8g16/ceffeg23/eg13/dcffcg11/bf",
  "eg21/9ff9effff8cffff8g11/eg26/9g16/ddg11/dg24/bffefffffffbbg21/efbg41/bg10/ag31/ddfffd",
  "g31/dg16/eefffffcffffffdfffeg30/aefef9fff8ffffffffecffff9dfffffffffbbffbg23/cfffffffbf",
  "dfffacdg15/bg13/efefffffag13/affeg12/bfffffbg16/eeg11/bg19/dffffffffdfdg11/dffffffffdc",
  "eg18/dg18/dffcedffdg27/ddffdg13/ddg29/dffffffdg29/dfdffddfdg445/bdfffff9efffffffffbbg1",
  "0/dfddfff8fcfffffffffdffffffcg16/cfffffaefffbfddffbg17/ddfffffdefffd8efff8cg10/eeefffd",
  "dg10/b9fffff9g17/efffffccfffbfdffffdg232/"]

/-- Packed bitset 8 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask8 : Nat := sunMask% [
  "ffffbg18/dg28/bg64/dfffffffffdg35/dg35/dg124/dffffffffdffffffdg38/dffdg17/dffdg14/dg12",
  "5/9bfffffbffffffafffbg49/edfdg41/eg27/afcg15/bg68/bfeg76/bg12/dg10/bffeffbg18/9g16/bg2",
  "2/dg18/bg20/edg29/dfdg37/ceg151/dg19/cg12/bg26/dg14/eg141/dfffffdg13/eg53/eg20/dg71/dg",
  "35/9fffefffffeffffag38/9g17/dg36/bffefffffffbbg21/eg141/efffffdg42/eg61/dg14/cg38/bg35",
  "/bg16/eg85/dg21/cg126/dg452/bg11/bg17/8g11/dffffffeg22/eeg27/dffffffdefffffefffaeg16/d",
  "dg17/dg17/efffffceg10/dg232/"]

/-- Packed bitset 9 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask9 : Nat := sunMask% [
  "ffffbfffffffdfdffffffffdg12/dg15/bg41/bg22/dffffffeffcffeffffffffeffeffefeg54/eg121/9f",
  "fffffffdfff9ffdffbg17/dg17/9dfdg17/dfffdg13/dg125/dbfffffbffffafffffag13/bffffbg30/edf",
  "dffffdg36/df9fffffffag17/8g11/9fff9fbg52/bffffbg10/bffffffbg10/eg55/affffbg12/dg10/bg2",
  "4/dg16/bg22/dg17/bg22/dg29/dfdg16/eg21/cg41/effffffffdg13/efefffffffffdfffdg21/dg285/e",
  "g74/dfffffffddg17/effeg38/dffdg35/9ffffffff9cffffag11/eg26/9g17/dg36/bg10/bbg21/eg54/b",
  "g68/dg34/eg31/eg17/eg43/cg31/bg21/bg35/bg58/dfdg21/eg19/dg21/cffffdg83/dg35/dfdg445/bf",
  "fffffbg11/bg17/8fdfffffffffdffffffcg33/bg17/dffffffdffffddeg17/efffdg12/9fffff9g24/cg2",
  "43/"]

/-- Packed bitset 10 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask10 : Nat := sunMask% [
  "ffffbg18/dg28/bg64/dfdfffffffdg35/dg21/dg13/dg124/dffffffffdfffdffdfdg36/dffdg14/dffdf",
  "fdg257/effffeg17/aag86/bffffffbg66/bg17/dg10/bfffffbg18/9g16/bg18/dfffdg13/bffffbg19/d",
  "fdg29/dfdg37/ceg50/dg13/cfcfdfffffffdfffdg21/dddfeg44/dg19/dg12/bg22/dfffdg176/eg74/df",
  "fffffffeg58/deffdg35/9ffdg11/8g38/9g17/dg36/bg10/bbg169/cg41/effffdg30/bffbg23/dg14/dg",
  "38/bg29/bfffffbg49/dg22/dg29/dg18/dffcfdg49/dg71/dffdg452/dg29/cg11/dffffffeg22/eeg27/",
  "dg17/8g17/dg43/eg243/"]

/-- Packed bitset 11 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask11 : Nat := sunMask% [
  "ffffbfffffffdfdffffffffdg28/bg19/dg44/dfffefffffeg11/efffffefeg176/dffffffffdffdfffdff",
  "bg18/dg17/dfdg17/dfffdg254/bfefffffag17/afcfffffffffbfff9g26/dffbg37/bffbffafffbg12/bb",
  "g45/bffffffbg17/dfffffffffbbffeffbg18/9g11/bffffbg18/dfffdffffffbffffffbg26/dg28/dcfdg",
  "38/cg41/effffffffdg13/efeg13/dg21/dg285/eg74/dffffddfdbg17/eg40/dfffdg35/9ffbfffffacff",
  "ffag11/eg26/9g17/dg36/bg10/bbg21/eg43/bg208/dg53/bg29/bfffffbg49/dffffffffdfdg11/dffff",
  "fffffeg19/dg26/dg27/dfffdg87/dfdg452/bg11/bg17/afcg16/cg23/efffffffffbg17/dg13/eg17/ef",
  "ffdg11/bg31/cg243/"]

/-- Packed bitset 12 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask12 : Nat := sunMask% [
  "f9bfbfffffffd9ff9fd9fffdg12/dg12/9ff9dg17/dffffffddffdffffffffdbfdfffffffdfffddfdffdff",
  "ffdddfffffffdg10/dfffddddg37/dg20/ddffddg114/ddfffffffdfffeffffdeg47/cffffdffffffdffdg",
  "14/dffdg224/bbffffafffffaffffeag16/eeg11/9fff9g26/bffbfffffbg19/9bg10/cbf9ffffffbg13/c",
  "g11/bbf9g15/bg15/bffdbg11/dfffffffdfffdffffdddffffbbg12/cffdddcffffdffffffffbfbbg14/ef",
  "ffdffdffefefdfffffffffbfd9fffddfffffffddffdffefdg20/dffdfdffeffdg26/eg22/dg11/eefffd9f",
  "fffffff99faff9ddfffb9g12/dcfffdfffffffdffddg13/eg10/eafffbffffdfffffdddffff9ffffdfdbff",
  "dffffffffbffdffeg10/deg17/bffdg19/dfffffefffffffffdg11/dfeeffffffff9fffffbg11/bfffffff",
  "efffffcg45/dffffd9g13/eg12/efffdfffffffdfffdg13/eg41/defdg17/ddfffffdfffffffffdfffag16",
  "/ceg35/bg16/bg17/ceg11/efffff8fffff9g47/cg11/8fffffffddffdffdff9fdfffeffdfffffbbffffff",
  "ffbfbbeg49/eg14/bffffffffbfffffffffefeg16/cfffdg60/ccg16/dffffddffffdg13/abfffd8g10/ce",
  "fddg15/bf9bg14/bfffcfedg15/dbfffdffd9beeeffffdfffffbfdfffdbfff89g10/cffdffcfeg11/bg16/",
  "9bfffcfefffebag10/dbffff9fdffefefffdbbf9bg16/b9ffffffeffdddeg12/bbfb9g13/affffcffcfffb",
  "bfdbbffdg12/ddffffddffff9fffffbfffff9fbg49/bfffdffdffffbfdfbfff9fffbfdfdffd9fffffdg218",
  "/dffdffffd99fbbfbbfdg21/dfffffffbffdg14/bbffffffdffffbfdbffffbbfdffd9fbfffbffffddg540/"]

/-- Packed bitset 13 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask13 : Nat := sunMask% [
  "ffbfbg44/bffbg64/dfdfffffffdg10/dffffdg180/dffffffffdffffffffdeg59/dg246/bffffbg28/eg7",
  "3/bg81/bg23/dfffdffffdddg18/dffddddffffdg30/dffdg19/bg21/dg81/dg154/dg18/bg22/dfffffeg",
  "148/dfffffffdg17/eg41/dg58/dg36/bg59/9g47/eg11/8fffffffddffdffdg17/bg13/eg167/cg47/dg1",
  "1/dffddg15/bfbbg14/bfffffeg16/dbg145/bbfffffffffdddg13/bbfbbg21/cffffffffbffdg88/bfffd",
  "ffdffffffffbfff9fffffdg233/dg14/dg21/dg25/bbffffffdg13/bfdffd9g552/"]

/-- Packed bitset 14 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask14 : Nat := sunMask% [
  "ffbfbg18/dg12/dg12/bffbg25/dg38/dfdfffffffdg10/dffffdg180/dffffffffdffffffffdeg59/dg25",
  "1/bg10/eg17/eeg45/bfffffbg126/dfffffffffddg18/dfffdddffffdg11/bg18/dg22/bg21/dg28/effd",
  "g49/dg154/dg18/bffdg19/dfffffefffffffffdg138/dfffffffdfffdg13/eg41/dg58/ceg95/9g59/9ff",
  "ffffffdffdffdg17/bg13/eg64/bffffffffbg93/cg47/dg12/effdg15/bf9bg20/eg16/dbg33/ag17/eg9",
  "3/b9ffffffeffddg14/bbfb9g21/cfffbfffbbg27/dg13/bg53/dffdffffffffbfffdfffbfdg877/"]

/-- Packed bitset 15 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask15 : Nat := sunMask% [
  "g117/dfdg23/ddg179/ddfffffffdfffffffffeg59/dg251/bg28/eg179/dfffdffffdddg18/dfffdddfff",
  "fdg30/dffdffffffdfffffffffbfd9g21/dg20/dffdfdg55/dg17/dfffffffff9g29/dg36/eg30/bg47/bg",
  "22/dg39/9g25/efffffdg82/dg25/eg41/dffdg55/cg36/bg16/bg102/afffffffdffffffdg11/dfffffbg",
  "13/eg64/bg102/cg23/dg24/eg10/cefddg17/bbg18/cg18/dg17/dfffffbg10/eg11/cfffffdg13/bg16/",
  "9bg22/dg46/effddfeg12/bbfbbg13/afffffffdffffffffbffdg19/dffff9g63/bfffdffdffffffdfbfff",
  "9fffffdg230/dffdffffff9g37/bg17/bbffffffdfffffffbfffffbfdffd9g10/ddg540/"]

/-- Packed bitset 16 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask16 : Nat := sunMask% [
  "fbffbg47/bg39/bg16/dffdffffdfdg18/dfffddddg58/dfffddg114/ddfffffffdfffffffffeg59/dg20/",
  "dg230/bg10/eeg16/eeg11/dfff9g26/bffbg136/dfffffddg22/ddfffffdffffffffbfbbg38/bffbg12/d",
  "dffdffffdg20/dffdfdg55/dg16/ddffffffff9dffffffdffffdg12/dcfffdfffffffdfffdg25/efffbfff",
  "fdfffffdfdfffffffffdfdfffdg14/eg29/bffdg19/dfffffefffffffffdg13/eeffffffff9fffffbg19/e",
  "fffffcg65/eg16/dfffffffdfffdg13/eg41/dg20/dffffffdfffffffffdg20/ceg70/eg24/dg59/cg11/d",
  "ffdffbfdfffeffdfffffbbg12/eg64/bg18/eg83/dg17/dfffffdg24/cg11/efddg17/9bg21/dg15/dffff",
  "fffd9bfffffffdfffffbfdffffffffcg11/cffdg57/dfffffbfdffeg28/dffffffeffddfeg12/bbfb9g21/",
  "cfffbbfdbbffdg12/ddfffffdffffdg67/dffdffffbfdfbfffdfffbfdfdffddfffffdg865/"]

/-- Packed bitset 17 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask17 : Nat := sunMask% [
  "f9dfbfffffffdfdfbfc9fffdffffffcfffdffddg10/9ff9fdfdg15/cfffddc9ff9fffdfdff9dfddd9ff9df",
  "bff9dfffffffdfcddfefffffcg10/ceffddccfcg14/cdfcdg17/ddeeg16/ddffddg114/d9dffffffdff9cc",
  "fdf9ag18/dg16/dc9dg13/ddffdff8cfffbfd9dffbffffd9ffdfffcdg231/effffeag16/cedg10/9fff9ag",
  "18/cfffddfdffbffdffbffffffddfffdfaffffdddfffffffffdcdfffddg10/eeffffdcdcg14/cdfcg14/dd",
  "g22/dg11/dffffffffe9d9fdf99g12/cfceddcffeffffffffbfffd9g18/dfffdfefcfdbffdbdfbffffbg12",
  "/dddfdffdfcddg18/dffcddffccfdg12/effeg20/cccg10/dfdg10/dffdddff9fffff9dfcff99dfffb9g12",
  "/dcfdfdfffffffdffddg18/dffddddeffbbfffddffff9dfdff9dffff99ddfffdfffffdffbffdffag11/eg1",
  "7/bffdfcg17/dfffdfefffffffffdffbg11/affffdfdfdffffcdg19/cfefffcfccg14/dfecg17/dffffcfd",
  "ffffddg16/efffffffffdffffdfcfddddfffdg12/eeg16/cdcfdg13/cdfddfcdcg15/dfffddfecdfdfdffd",
  "ffdfddf98g16/cefdg20/9ff9g14/ccffdg10/bffffffffd9f9fffafbffffdb9ffdfffff8cffff8ffbg26/",
  "9ff9ffffabg14/dffdg10/bbff9ffdff9f9fffad99ffffbbbg10/bbag17/efeg33/effeffffffbbg21/aff",
  "fddg10/effffddfffdg54/dcffffffdfffffffffdffffdfffffdg12/baefbb98g11/ecfdg13/bbff9bbfef",
  "bg13/deg10/bfdfbbfddfffdfff9bfacfdff9fbfffbfdfdbdffbd8bg21/dffffffbffb9d9fff9g13/dfffd",
  "dfbffbfbffb9ff9f9fdd9f99dfff99ddbdb9bfbf89dg10/b9ffffffefdcdffffdfffffffffbfbb9g18/dff",
  "cddfbdf9bbfdbbbffffffdfffddfbd8fdd9fb9ffbfbffbbffbfb9g10/dfdg15/bdfb9fbffbbg13/ddfddff",
  "fff9fbfdf9ff9d9dff9f99fffdddg119/dg21/efdfffeg13/dfffffdg17/dfffffdfffffdfffffdfffffdf",
  "ffffdg218/ddfdffdffdfdddfdfeeg10/cecddfececfffffffffdffdfedcddg27/dddffddfdffdffdfffdd",
  "dg217/ddfffff9ffffbaffff88g10/eeefdg14/dffdfag17/ccg10/bfffdfbbffdfd9ffdffbffdf"]

/-- Packed bitset 18 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask18 : Nat := sunMask% [
  "ffffbfffffffdfffbffffffdg28/bg19/dffffdg37/dfdddfffffffdg10/dfffddddfdg37/dg138/ddffff",
  "fffdfffdffdfdg54/dfffffdfffffffddg248/effffeag16/eeg35/efffdfffffbfffffbg31/eg23/efeg6",
  "8/dg16/bg12/dfeffddffeg13/bg18/dfffffffefffffffffbffffbg19/dfdg28/edfdg36/eceg10/dg17/",
  "dffffffffdfffffddfffffdg13/cfdfdfffffffdfffdg21/dfdfefffffffddg32/bffdg14/eg17/bffdg19",
  "/dfffffefffffffffdg164/eg79/dfffag16/ceg40/ceg41/dfffff8fffff8g92/bbg10/bbg20/eg44/bg1",
  "03/cg41/affffdg12/eeg16/bff9g20/eg17/dg25/dfdffffff8g33/bdg18/dffffdg10/bg19/dfff9bg16",
  "/b9fffffffffddg14/bffb9g18/dffcfdfbfffbbg23/ddffdffbg10/b9g29/dffdg31/bfffdffdffdg131/",
  "dg23/dfffeg13/dg35/dfffffdg230/dffdffdffdg19/dffddffcg49/dg344/"]

/-- Packed bitset 19 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask19 : Nat := sunMask% [
  "ffffbfffffffdfdffffffffdffffffdg21/bfffdg15/dfffffffffbg34/dfdfefffffeg10/cefffdcefcg1",
  "4/cffcg19/deg137/dffffffffdffdfdffffbg18/dg17/dfdg13/dfffdfffdg256/efffffag16/eeg11/bf",
  "ff9g23/dffdffbg24/dg11/dfdg15/efffffdedeg14/cffcg14/dg35/dfffffffffbffffffbg12/dfcfffd",
  "g11/bffffbg18/dfffdfffdfdbg35/dg26/cefdg12/eg23/efcg31/dg18/dg13/efdfdg11/dg21/dddg358",
  "/dffffddfdag16/ceg25/dg14/deffdg44/afffffag37/ebg17/dg36/bg11/bg20/eg36/effffffbbg145/",
  "ag17/eg17/bffbfffffbg101/bfffffbg49/dfffdffffdddg11/dffffffffdfdg18/dg18/dffdddffdfdg2",
  "5/dfffdffbg11/bg28/bg33/dfffffffffdfdg482/efcg291/bg11/eg12/eg40/eg34/"]

/-- Packed bitset 20 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask20 : Nat := sunMask% [
  "fbffbg11/bffbg32/bg26/bg11/bg245/efffffeg59/eg257/effffeag16/eg12/bfffbg19/efffffffffb",
  "fffffbg142/bbg12/efffffeffeg13/bg24/efeg14/bg21/eg108/bffefffbfffffbg13/eg41/efffbg37/",
  "bfffffag11/eg17/bg28/eg24/eg34/efffffeg108/eg83/eg16/eeg40/eeg29/eg23/ag68/bffbfffffbf",
  "ffffeffffffffbbg10/bbeg64/bg37/eg65/eg41/afffffag11/eg20/bbg19/eg15/bg10/bbfeg11/bg10/",
  "bbg59/bg11/bfffffbg11/bffbbg16/bbg25/bffbbg25/bfffbbg24/bfffffbfffffbffffbbg64/bffffff",
  "bg779/bfffffag17/eg41/eg17/bfffffbg10/"]

/-- Packed bitset 21 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask21 : Nat := sunMask% [
  "ffffbg77/bg23/bg14/eg17/efffffeg190/bg66/bg11/bfffffbg239/eg22/eg196/bg12/efefffeg16/b",
  "g132/eeeg64/eg41/effbbg15/bfffffbbg139/efffffeffeg65/eg80/efeg39/beg16/eg66/bfffffafbf",
  "ffffbg45/bg47/bfffffafbbffffbbbg11/bg20/eg43/bbg21/eg81/eg41/bfffbg13/eg17/bfffbg46/bb",
  "fafffffffbfffbffffbg35/bffbg45/bfbg164/bffbg39/bg156/efffffeg616/bffffbag16/eeg58/bbff",
  "fffbg10/"]

/-- Packed bitset 22 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask22 : Nat := sunMask% [
  "aefc88bbf999bae8c8aaf889ffffffaae8c8faeaf8ffffffbff9f9abe8aabfefa8ffffffaae88faff888ff",
  "fffffaf888bee988fafacceefccefffdfffefeeefefceeffffffeeffcfeefcffffffffeefdfeffffffefff",
  "eg10/ddfeffceefffffffefccefefcceffffffbeffc8ffffffbac8c8baffc8ffffffbaccc8g13/ec9f8fff",
  "fffbfcfe8ffffffbad8ccbfc8c8ffffffbbd9d9bbc8c8fafcdcbef88fbbd9bfbac8cffaff8g14/ac8fffff",
  "fffbec9ffbfcf8fbfffafffffffbac88fbfc9affffffffac8ffbaff8ffaf88fbef898bbd9f9bff8c8eefcd",
  "effffffaac8c8eac8f8ffffffbfd9f9abc88affcff8ffffffaac88ceffcceffffffbbd999bac888fff8aca",
  "ef888bffbbbbef8c8aef8acffffffaef8cfeecaf8fffffffec9f8afcc8ebfffa9ffffffaec88fefc8a8fff",
  "fffaeec88bec988fef88cffffffbfd999bafafaaaffafffffffaac8c8eac8f8fffffffecdf8bbd99g13/aa",
  "cf8fafc888ffffffaac888feccccfafa8cbefcacffffffbad8e8aaf8a8ffffffaadfe8fad8f8g12/abdcaa",
  "afdfa9ffffffbbd9bdbff9b9ffffffaad9a8bad8a8faf8fcaeffa9bbff99bacfc9g12/eecfcceadfffffff",
  "ffaefff8ffffffafcff8ffffffbaff8cg12/aaefaebaff8afaff9caefad8bfdbd9bfdffdbefaf8ffffffae",
  "cec8eecaf8g12/afeacabg13/dbfdafcafdg12/becfc9fffaccfff999fffffffbc8c8fff999fffffffac8c",
  "8faeafafffffffec9fcffffffffcfa8ffffffffd99dffeeaag13/ac88ffafafcg216/affafafbfbbbbafae",
  "afafaabffffffaafafafafafaffffffaefbfaabffeaafffaaffffffaafaafaffaaag12/bafaaafbfafefef",
  "98abbf99bbee9ceaaf9faffffffaae9cbfaf9faffffffaee9faabe98affefabffffffbae98eaffb8afffff",
  "fafe9fafaff9afafbfeaffaffbbdf99bafac8aafa88ffffffaacac8eafff8ffffffaecff8afca8aafcfa8f",
  "fffffaafaccafca88g12/bacaf8fafb8cfefafafffffffaeaeafafaaffffffffaefeafaeafafffffffeebf",
  "afbfaaaffffbbfffffffaeaaeffefaafffffffaefaafffffffafefeaeff88bfd999ffffffbff999ffffffb",
  "fcfc8efc8f8ffffffafc9f8aff88aefcfa8ffffffbfd99dffc888ffffffaeeaaafeccdcfef8ccg13/acfc8",
  "eefff8fffffffecfccg12/eecff9ebcfaaffdfbfffffffefcf8cefff88ffffffeecfecfacf88faffaeaefc",
  "8cbbf99dbaffeefaf88dg24/bef9fcabff8eaffffcffffffbbf99dfff99dffffffaaf8fcfafa8cfaf88cee",
  "fcdcffddddfffceceefcfcffffffefcccfeeeefefffffffecdfcffffffefcfecg14/ccccffffffefccccfe",
  "cecdfffdccaef88fbbfbffbafaefaaf8g15/afaffffffffaeddfffbd88fafffafffffffaaf88faff88ffff",
  "fffaad88ffffffffaf88faff8ffbbd9ffbae9ffaaf8ffffffffbac8fffaf9ffffffffaeffffafc8ffafeff",
  "fffffffaac8ffafc8ffffffffaac8fffacafffeg113/efd99fbdd99facccffafc89fffffffaccc9g13/eef",
  "fbffcc8bffcfa9fffffffadc9dffce89fffffffaccf9fffffffefdfdaefc88fbd999baeaeaaafa88ffffff",
  "bfd9d9eec8f8ffffffeecdffabcf8fafcfb8ffffffaac98cafc888ffffffaac888bad888faf88caef8f9g1",
  "2/aaf8f9g12/eac8ffffffffaec9f9afc8ffafcff9ffffffafcffdafeafbffffffaaeafbbad8f9faf8fdef",
  "f889bff999ffc8d8afff88ffffffffe8c8efe8f8ffffffafc9f8aff88aafcfa8ffffffafc8ccffc888ffff",
  "ffaff888bfc888ffff8caef8f8bbd9f9fac8f8aaf8f8g12/ead8f8ffffffaed9f8efcdffafeff8ffffffaa",
  "c9fcg12/aac8f8fffffffbf9fdaef9c8bbd9d9bacfc8aefbeeffffffaac9c8eaf9f8ffffffaecff8abe9ca",
  "bfcfe9ffffffaac9fcafd9c8ffffffaac9c8bac9cffbf9dd"]

/-- Packed bitset 23 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask23 : Nat := sunMask% [
  "aef888bbf999bae8c8aaf889ffffffaae8c8faeaf8ffffffbff9f9abe8aabfefa8ffffffaae88faff888ff",
  "fffffaf888bae988fafa8ceefccefffdfffefeeefefceeffffffeeffcfeefcffffffffeefdfeffffffefff",
  "eg10/ddfeffceefffffffefccefefcceffffffbeffc8ffffffbac8c8baffc8ffffffbac8c8g13/ec9f8fff",
  "fffbfcfe8ffffffbad8ccbfc8c8ffffffbbd9d9bbc8c8faf8dcbef88fbbd9bfbac8cffaff8g14/ac8fffff",
  "fffbec9ffbbcf8fbfffafffffffbac88fbfc9afffffffbac8ffbaff8ffaf88fbef898bbd9f9bff8c8eefcd",
  "effffffaac8c8eac8f8ffffffbfd9f9abc88affcff8ffffffaac88ceffcceffffffbbd999bac888fff8aca",
  "ef888bffbbbbef8c8aef8acffffffaef8cfeecaf8fffffffec9f8afc88ebfffa9ffffffaec88fafc8a8fff",
  "fffaee888bec988fef88cffffffbfd999bafafaaaffafffffffaac8c8eac8f8fffffffec9f8bbd99g13/aa",
  "cf8fafc888ffffffaac888feccccfafa8cbef8acffffffbad8e8aaf8a8ffffffaadfe8fad8f8g12/abd8aa",
  "afdfa9ffffffbbd9bdbff9b9ffffffaad9a8bad8a8faf8fcaeffa9bbff99bacfc9g12/eecfcceadfffffff",
  "ffaefff8ffffffafcff8ffffffbaff8cg12/aaefaebaff8afaff9caefad8bfdbd9bfdffdbefaf8ffffffae",
  "cac8eecaf8g12/afeacabg13/dbfdafcafdg12/becfc9fffaccfff999fffffffbc8c8fbf999fffffffac8c",
  "8faeafafffffffec9fcffffffffcfa8ffffffffd99dffeaaag13/ac88ffafafcg216/affafafbfbbbbafae",
  "afafaabffffffaafafafafafaffffffaefbfaabffaaafffaaffffffaafaafaffaaag12/bafaaafbfabefef",
  "98abbf99bbae9ceaaf9faffffffaae9cbfaf9faffffffaee9faabe98affefabffffffbae98eaffb8afffff",
  "fafe9fafaff9afafbfeaffaffbbdf99bafac8aafa88ffffffaacac8eafff8ffffffaecbf8afca8aafcfa8f",
  "fffffaafa8cafca88g12/bacaf8fafb8cfefafafffffffaeaeafafaaffffffffaefeafaeafafffffffeebf",
  "afbfaaaffffbbfffffffaeaaeffefaafffffffaefaafffffffafafeaeff88bfd999ffffffbff999ffffffb",
  "fcfc8efc8f8ffffffafc9f8aff88aafcfa8ffffffbfd99dffc888ffffffaeeaaafeccdcfef88cg13/acfc8",
  "eafff8fffffffecfccg12/eecff9ebcfaaffdfbfffffffefcf8cefff88ffffffeecfecfacf88faffaeaef8",
  "8cbbf99dbaffeefaf88dg24/bef9fcabff8eaffffcffffffbbf99dfff99dffffffaaf8fcbafa8cfaf88cee",
  "fcdcffddddfffceceefcfcffffffefcccfeeeefefffffffecdfcffffffefcfecg14/ccccffffffefccccfe",
  "cecdfffdccaef88fbbfbffbafaefaaf8g15/afaffffffffaed9fffbd88fafffafffffffaaf88faff88ffff",
  "fffaad88ffffffffaf88faff8ffbbd9ffbae9ffaaf8ffffffffbac8fffaf9ffffffffaeffffafc8ffafeff",
  "fffffffaac8ffafc8ffffffffaac8ffbacafffag113/efd99fbdd99facccffafc89fffffffaccc9g13/eef",
  "fbfbcc8bffcfa9fffffffadc9dffce89fffffffaccf9fffffffefdfdaef888fbd999baeaeaaafa88ffffff",
  "bfd9d9eac8f8ffffffeecdffabcf8fafcfb8ffffffaac98cafc888ffffffaac888bad888faf88caef8f9g1",
  "2/aaf8f9g12/eac8ffffffffaec9f9afc8ffafcff9ffffffafcffdafeafbffffffaaeafbbad8f9faf8fdaf",
  "f889bff999ffc8d8afff88ffffffffe8c8efe8f8ffffffafc9f8aff88aafcfa8ffffffafc88cffc888ffff",
  "ffaff888bfc888ffff8caef8f8bbd9f9fac8f8aaf8f8g12/ead8f8ffffffaed9f8efcdffafeff8ffffffaa",
  "c9fcg12/aac8f8fffffffbf9fdaef9c8bbd9d9bacfc8aafbeeffffffaac9c8eaf9f8ffffffaecbf8abe9ca",
  "bfcfe9ffffffaac9fcafd9c8ffffffaac9c8bac9cffbf9dd"]

/-- Packed bitset 24 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask24 : Nat := sunMask% [
  "ffffbbffffffffeffcfffff9fffffffffaeffffffafffffffff9ffffeag17/ceffffaa9g10/bbfff9f9g15",
  "/dfffffffefeffeefffffffeffefeefcg41/efeg15/dg12/dbfffffffbcfd8faffc8ffffffbaeeeag14/d9",
  "f9ffffffbfffeag14/cef8ffffffbfdff9bfd9d9ffffffbffbfffffdfffbdffffbffdg15/dg17/dfdfbg15",
  "/dfffdbg10/dfffbfffdg124/bbbffffdafeffaeg12/eeebfag18/bfffbbffffffeefddfffcff8g10/9bbf",
  "df99g15/9b9fffffefag16/eafff8ffffffffddf9fbdbbg21/caa8g10/bbffddfdg20/dffcfefffcffffff",
  "feffeffedcfcg14/dcfeffffeg18/dg14/ddfdg10/bfffffbbffcfd9g35/bg11/bg10/ceg16/bfffffdbg1",
  "0/dfffffddg11/dg14/cefcg12/effefeg20/cefdg38/effefffffdffffffffeffffeeefefffffffffdfdg",
  "21/dffffeefeg15/dg227/bfbfbfbbbfffffaffffbbffffffbafbfag18/ebfffaaffffaffffffefffeffff",
  "baag12/bffbbbg13/bf99g19/baebeffff9ffffffffbffbffefe99fffffbg11/cffffbag25/bffbfffbfff",
  "ffbffdefaffeeffffffbaeffffafffeffffffbfffffefeafeafffeg11/dffffbbg13/bfdbg11/bfbffffff",
  "fbfffbfeg15/bfefafag13/bfabaffffbbfffffffeffeeffefaag10/bg22/dfdg10/ddg10/eeg14/ddfdef",
  "fcdfefffeefffffffffddffffedcg15/dddg20/effffeg11/eeg17/dg21/efffcg23/dfffffffbfffbffbf",
  "fbffbfffffbffbg32/bg34/bg26/dfdfffffffefffcfffffffffeg16/dffdg11/eg14/defcg14/dffdffff",
  "ffbffbdffbfbfffffffffbg17/bfbg15/bdbdfbg20/bdfffffffffdfdg346/bbbfffffffbg21/bg48/bfff",
  "bbbffbfbffffffbffbg15/bg17/af8ffffffffbfd9ffefccg22/eaffffffffbfffffbfdg18/9fbffefffff",
  "fffbffffffffeafbffeffbffffffbfd9fffff9fbfffffbffffffefffffffceg14/bfd9fbg23/cfffffcg12",
  "/effcfcfffffffffdfdfffdffeffffefffffffffdfdg33/bdbfbf9f9fffffffeffeeffffffffebeag14/df",
  "f9fbeffeffffebg15/becffffffffdfddffd9dfffffff"]

/-- Packed bitset 25 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask25 : Nat := sunMask% [
  "ffffbfffffffffeffffffffdg10/eg40/ceffffffdg10/bg22/dfffffffffeffeffffffffeffeffffeg189",
  "/bfffffbg18/dg17/dfdg17/dfffdg145/bbffffdfffffag13/effffbg30/effdffffdff9g33/df9ffffff",
  "fag30/ddf9fbg24/effdg58/effffeg72/bfffffbbg41/bg22/dg17/bg23/dg28/eg14/effeg64/effffff",
  "ffdg15/eg11/dfdg21/dffffeg274/eg85/d9g19/beffeg23/9g17/dg38/bfffffbfffffaffeffffffffeg",
  "24/eeg18/dg36/bg11/bfeg19/eg15/bfebbg13/efffffffffbg46/ddg26/dffdeffedg17/dffffffdg38/",
  "eg17/eg17/dg25/cg31/bfffffffffbg11/bg94/dfdg11/dfffffffffeg16/dffdg26/dffdg80/dg35/dfd",
  "g445/bg38/effffffffbffdffefceg32/bg31/eg17/eg15/bg23/efffffffcg63/effcg73/bg16/eg30/bf",
  "feg51/"]

/-- Packed bitset 26 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask26 : Nat := sunMask% [
  "ffffbfffffffffeffffffffdg10/eg40/cefffffag34/dfffffffffeffeffffffffeffeffeg197/bg18/dg",
  "17/dfdg17/dfffdg145/bfffffdffeffag13/eeeg33/eefdffffdffdg33/dfdfffffffag17/ag12/dffdg2",
  "6/cffdg43/eg14/effefeg72/bfffffbfffcfd9g35/bg22/dg41/ddg26/cefdg38/cffdg38/effffffffdg",
  "13/eeeg13/dg21/dffffeg360/ddg19/baffeg23/9g17/dfffffag32/bfffffbfffffaffeg53/dg36/bfff",
  "ffffbfffbfeg17/efefbg16/bbg13/effffffffag48/dg26/dffdg29/dg38/eg16/eeg17/dg25/eg41/bg1",
  "1/bg67/bg28/dg11/dg26/dffdg26/dffdg28/dffbg11/bg17/bg18/dg25/dfffffffffdfdg464/bg17/af",
  "cffffffffbfdfffffdg23/efffffffffbg31/eg17/eg15/bg23/efffffffcg63/effcg75/bg11/effeg30/",
  "bg54/"]

/-- Packed bitset 27 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask27 : Nat := sunMask% [
  "g17/dfffffdfffffffffafffffffbg33/ceffffaag34/dg26/eeg43/eg56/bbefebg17/dg38/dffdg15/bg",
  "10/dfffffffdg15/dg37/dffffbg150/dbffffeg13/eeebg32/eefdffffeffdg10/dg22/9bg25/eag13/df",
  "ffffbg23/bg40/dffdfffffdfffffffeffeg22/dg25/dg34/bfffcff9g35/bg22/cg69/ceg41/eg58/efff",
  "feeg41/eg250/bfbbg19/bbfbfbg23/bg12/effffffffbg35/99g20/eefeffff9g11/bfffff9g18/cfffff",
  "bg32/bfffffbffdfffffeg14/ag19/bg18/dg148/dfdg10/ddg27/dfdfffdg17/ddg45/eg16/eg40/efffe",
  "g31/bffffffbffbffbg105/dg11/dg29/dg29/dg24/bffffffbfbg27/bfbg16/dbg23/bdfffffffffdfdg3",
  "47/bg30/bg66/bffbg47/9ffffddg23/ag35/bffffeg17/eafbg15/bg20/efffffffeeg43/dfffffdg12/e",
  "ffcfdfffffffffdfdfffdg17/dfdg33/bfbfbfbg12/eg30/dg27/bedffffffffdfddg12/"]

/-- Packed bitset 28 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask28 : Nat := sunMask% [
  "fffcfefffbb9fffbfdfffffdffffffbffbf9fffff8g18/bfffaaffffffaffaaffff8ag13/bffff8g29/eg1",
  "2/eeg43/cg15/efcg13/eg16/eeffffffbbefeag15/9faffffffbfffeafffffffefbfeg18/bfd9caffffff",
  "fff9g10/dbffffffdg15/dbg35/bdffff9g10/dfffffffdg130/bd9ffffeeg12/eeeff8g15/dffbfffbbff",
  "ffffaffbafffeg13/cfbed9c8g15/bg12/efffffffffcfefeacg12/dffbfd9g23/9ffffffffefffeffedde",
  "ffffffffefcg10/dffdfffffcffffffffdfedg20/ddffffffeg16/dg10/dffcfefceg12/bffffbbg41/ag1",
  "1/eg10/8eg23/affffffaefefaffffffffdg21/effefag12/bffffbbg20/eg47/dfdffffffffcffcfeeffe",
  "g38/eg17/ddg224/bffbfbfbfbbbfffbffffffefffffffbbfbfbfafbfefffffffffbfafffffbg13/efffff",
  "ffbg14/bffbbbg15/b9ffffbg14/bbebcffff9ffffffffeffbffbff9ffffffafffffffbffbfffffb9g32/b",
  "ffbffffbd9fffeccg12/eafff8ffffffeffffabffbg14/aefbceg18/bedaf8g124/ddg10/ddffffffffdff",
  "dg29/eg10/ddg12/efeeeefffedcg20/dfddfffffcffffffffdffcg20/dg15/efffedg22/dfffffffaefcf",
  "ffbff9dfffffffffeeg28/dfdg18/bffffdfffd9g26/efcfffffffdfffffdfffefcffffffffcg20/cg11/e",
  "g14/eeg10/eefefedefdffffffbffffffbfbg27/bfbg16/dbffbg20/bdfffffffffdfdg13/affcfffbg22/",
  "bbfffffbg10/efffffbfffffbg11/bffffffffcffffffffeffffffeg226/aefffffbfbbg25/eeeafefffff",
  "feg26/bbg13/effeeebefaaeffffffaff8fbg15/cfdg24/eff9fdbfd9fffffffbg11/dfffaffffffffefee",
  "ffbfd9fdg11/bfffbf9fffff9fffffeffffffffeaf8ffeff8ffffffeff9g13/effffffaffffcffeeffffff",
  "ffeffefebfd8f9ffffffbefbfafffffffffbfbfffffeg12/ebfbfaffffffeffbfaffffffbffffaffffffaf",
  "fffeg12/eg24/bfbd9g10/eg30/dfffffbbffffbg15/bcfffffffffcfccg12/"]

/-- Packed bitset 29 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask29 : Nat := sunMask% [
  "g17/dg15/bfffffff8g23/ag15/aag18/8g42/eeg43/eg15/efcg38/bbefeag29/eg30/bfd9cag87/bg18/",
  "dg131/dbg18/eeeffag15/dffbfffbbg14/eg13/cffedfc8g15/bg24/efeag13/dffbffbg23/bffffffffe",
  "fffeffefdeg21/dffdg14/dfedg56/dffefeg20/bbg41/eg47/ag42/effefag12/bffffbbg20/eg58/cfff",
  "feeffeg38/eg250/bffbbg18/bbfbfbg23/bg21/bg14/bffbbbg16/9g28/9ffffffffefffffbff9ffffffb",
  "g17/9g35/bg26/efffeg11/eg44/dbfcg125/dg23/dg29/eg24/efefeefffedcg22/ddg14/dffdg64/dg14",
  "/bff9dg39/dfdg65/dg20/dg20/dg44/dffdg43/bfbg16/dbffbg20/bdfffffffffdfdg61/eg32/eg15/eg",
  "236/bg25/eeeafeffffffeg41/efffeebffbg56/effdg29/affffffffefefffbg20/bfbg20/eafbffeffbf",
  "fffffeg32/effffffffeg34/bg18/effffbffffffeffffeffffffbffffag24/eg27/ddg47/bfffffbg15/b",
  "efffffffffcfccg12/"]

/-- Packed bitset 30 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask30 : Nat := sunMask% [
  "fffffffffbbbfffbg14/bffbfbfffffag18/bffffag15/bg14/bffffag42/eeg43/eg15/efeg38/bbefeag",
  "29/eg30/bffbeag21/bg23/bg191/bfbg18/eeeffag18/bfffbbg14/eg16/efbfag15/bg24/efeag16/bff",
  "bg23/bffffffffefffffffffeg41/eg62/eg20/bbg53/eg35/ag42/effefag17/bg21/eg58/effefeeffeg",
  "38/eg253/bbfffbg14/bbfbfbg45/bg14/bffbbbg16/bffffbg23/bffffffffefffffbg89/eefffeffffff",
  "eg48/efeg181/eg33/efeg41/eg82/bg129/eg47/eg16/eg47/bfbg17/bffbg95/eg48/eg262/eeg52/eff",
  "fffbg92/affffffffeffeffbffbg17/bfbg21/bffffeffeg23/eg78/effffbffffffeg11/bffffag24/eg7",
  "6/bfffffbg15/bg10/eg15/"]

/-- Packed bitset 31 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask31 : Nat := sunMask% [
  "fffffbfffbbfffeff9g12/efeaefffeeg11/9fffffffbg12/effcefefffag10/9f9ffffbdfffaedfffffff",
  "ffdfffeg16/eeffcfeefcg36/dfefffeg16/ddg20/ecfddg12/bacfe9g14/dffdg19/efdcdffffedffffff",
  "bfddd9bbdbd9fbfdddfffbffbffdbfbfdg23/dg11/ddffffff9g16/ddfffdfbg13/bfff9g229/bff99dfeg",
  "22/eecdg10/ddfdbfd99g14/effcfefcf99ffffffbbf9d9ffddddfafbfdg13/bdffdg14/dfedfedefdg15/",
  "dg17/dfdffffbdfffffffbddffffffbdfafcfdg10/9dffcfd9g12/efcfffeg16/9g22/cg23/bbffff9dg10",
  "/ddg20/decdeecefdg36/efcffdg14/dffdffffddg31/eefdffeeg12/dg23/ddfffefeg16/ddffeg227/bf",
  "bbfbffffbg12/bbfbfbg18/bffffbg12/efffffeffffbg12/bbfbbbfbfbfffffbfbbff9dfbeeg15/eeefef",
  "fffdffffffffbff9fbbff9dbg13/effcg20/bfffbfafbfffffbfffbffbg39/dffffffbbg17/dg20/bdbfff",
  "afb8ffffbfbfffffffbfffbg13/bfffbfeeeg17/bbbg13/efeefffefabfffffffbfffbfffffffafeg52/dd",
  "fdfffdg17/dfdfffffdg14/ddfdg19/affdbg13/effdg23/bbg12/efffeg23/9bfaffefffffffbbfd9dbbg",
  "34/bff9fdbfff9g18/dffffbfffffffbff9fdfbfb9dfbf99dg10/ddg20/dfdg15/dffdg26/dfddg14/dfdd",
  "fffffdfffbffbbfbffbag23/efeffffffffbfddffffd99g13/effccfffffcffffffffbd9dg10/cdg15/eg1",
  "7/dffffeg18/dg15/effcffefcg11/dfffffdffffeg229/d9fbaeffbg18/eeccg10/ddg20/effdcdg12/bf",
  "d9d9bbd999faf88dfffbfbg30/eefcffffffffbfd9f9g24/efeffbffffffbbfbfbfbdffdfffdfffffbffbf",
  "fbbfffeg17/eaebffeeffffffffbffbfbbffbbbg12/efffefffffabffffffbffbfbg10/ag10/dfdfffffdg",
  "18/eefcfdfffffffffdfffffdg14/effffdg15/dg11/dfdfffbfbbbf9g20/aaebc9eefffdffffffffdff9b",
  "ff9fbg18/efffedffffffffddddbbd9fffffddf"]

/-- Packed bitset 32 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask32 : Nat := sunMask% [
  "g30/effeeg16/bg30/ag12/dffffbdfffaedfffffffffdfffeg16/efffffeeg181/bfffffdffffdg23/dg1",
  "9/dg21/dg19/dg234/dfeg22/eeg15/dbg28/9g17/dfbg18/dg19/effedeg17/dg45/efcg12/bfffdfd9g1",
  "4/cg20/bg46/bbg16/ddg26/dffdg38/cg26/dg37/eeg41/efeg16/ddg334/bfffffddffeg16/eeffeg19/",
  "bff9dg44/afbfffffbfffbffbg46/bbg39/dbfffffb8ffffbfbfffffffbfffbg19/eeeg40/efabg19/afeg",
  "52/dffdfffdg25/dg14/ddfdg37/eg68/dffeffeg11/bg40/bffbfffbg31/bffffffffbbfffffbg12/dg20",
  "/dg17/dffdg26/dffdg14/dffdfffffdfffffffbfbg46/d9dg23/dfffffffffdfdg10/ddg470/efcffffff",
  "ffbfdbg28/efffffffffbfffffffdffffffdg16/eg17/eg15/bfffffbg70/dg18/effcfdg15/dg47/dffff",
  "fbfffbfbg22/efeg18/bfffbg24/eg16/bffffffff"]

/-- Packed bitset 33 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask33 : Nat := sunMask% [
  "fffffffffbbffffffdg12/effag48/ag18/dg15/dg20/efffffeeg61/dg38/badfe9g59/dbfdbd9fffffff",
  "ffbg96/dg232/9bffeg22/eeg13/dffbffbg41/dfffffbg16/dffdg14/dfedg47/dffffffffdffffffffdg",
  "16/bdffcff9g12/efcfffeg16/9g46/bbffffbg12/dg24/efcefdg38/cffdg56/effffeeg12/dg28/efeg2",
  "48/bfbbffffffbg12/bbfbfbg23/bg36/bffbbbg15/ddffeeg24/dg11/9ffbff9g47/bfffffbfffbffbg46",
  "/bg40/dbfffffbbg160/dfdg45/dfdg22/dg14/eg68/dfffffeffffffffbfd9dfbg37/9fdbg27/bg12/dff",
  "fffffffdg13/dg20/dg20/dg26/dffdg14/dffdfffffffffbg52/dbg24/dfffffffffdfdg374/eeeg56/bf",
  "fbfbfffeeffffbg47/bg28/eg36/bffffeg17/eafbffeg12/bg92/eg74/bfbfbf9g22/efcdfffffdg11/df",
  "ffffbg22/edffffffffdfddffd9fffffdff"]

/-- Packed bitset 34 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask34 : Nat := sunMask% [
  "fffffbfffbfffffffbg12/effeg25/bg18/eg16/bfffffffffbg15/eg17/effeffefeg272/bg237/bffeg2",
  "2/eg17/bfffbg167/bffffffbg12/efefffeg63/bbg40/eg43/efeg64/eg44/eg248/bfbffbffffbg36/bf",
  "fffbg18/effffbg13/bfbbbfffbfffffbffffffffbeeg15/efefeg19/bg42/bfffffffbfffffbfffbffbg4",
  "6/bbg38/bfbfffffbag230/afffbg13/eg26/bg41/bfffffeffffffffbffffbbg40/bg35/bffbfffbfbg11",
  "9/bffffffffbag23/efeg17/bg24/effffffffbfbg524/efeg246/bfffbfbg20/efffefeeg16/bg23/efff",
  "eg13/bbfbffffffff"]

/-- Packed bitset 35 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask35 : Nat := sunMask% [
  "fffffbfffbfffffff9g12/effafffffeg38/eg14/bf9fffffffffbg11/dfffeg16/efffffeeg40/eg59/bb",
  "dff9g54/bfffd9bffbfbfffdfffffbffffffbfffdg23/dg19/dg41/bg233/bdfeg22/eeg52/bffffdg26/d",
  "ffdg14/dfedfedffdg40/bfffffffffdfffffffbg17/bdffcff9g12/efcfffeg63/bbffffbg11/ddg20/df",
  "ddfffffdg36/efcg61/dffeg293/bfbbfbffffbg12/bbfbfbg18/bffffbg18/eg17/bffbbbfffffffffbfb",
  "fffddfbeeg24/dg14/bffddbg45/bfffffffffbffbg46/bg41/bfffffbbg233/dbg13/effdg24/bg40/bff",
  "fffeg10/dddbbg40/bfffdg31/bff9fdfffbfffffdg13/dg20/dg47/dg30/bffffffffbag23/efeg16/dbd",
  "g23/cg10/bdg10/eg80/eg254/dffbbfffbg20/ddg52/ddddfffffffffdfffffbfbg72/efeg246/bfbfbf9",
  "g21/bfbc9fefffdg17/bg33/dddfffffffffdff"]

/-- Packed bitset 36 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask36 : Nat := sunMask% [
  "fffffbfffd9fbff9d9g12/bffbddfffeg14/bfffffbffffbg12/aff98g10/eddbffffbg15/dg20/efffffe",
  "eg13/dg26/effcg15/efeg38/bbdffbg26/eg31/dfbffbebfffffffffbffffffbffff9g48/bg35/bg130/9",
  "dbg12/bffbcfeeeg15/bfddffbfffbbg12/efcfag11/ddfefbabfff9ag10/dbdbbfbg15/bfffdeeg13/dfd",
  "bff9g20/aff9afffffffeffffdffffeffffbg16/dffdg14/dfedg20/dg25/bfffffffffdffffeffbg17/bd",
  "ffdff9g12/efcfffeg16/dffffffffeg37/bbffffbfbffbfbfffffdbfdffdg12/bffffbefeefdg15/bfbbg",
  "17/afcag15/efffbfffag34/cfeffeeg23/eg17/efeg248/bffbfbffbg14/bbfbfbg23/bg18/affbg14/bf",
  "fbbbg11/bfffddfbff9g21/efdffffffffeffdffbffdfbffeffbg16/dfffffffeg14/bg99/efeg126/ddg1",
  "8/bffffbefcg23/eg36/efffffaeg17/ddg14/cfddg12/eg51/efffffefbffffffffd9dbbg37/dfdbg26/9",
  "9g12/dfffffffffdg12/ddfffffdg12/efdfdfeg16/dg26/cg13/dffeg10/bffbffffffffbbfbg21/efeg1",
  "6/dbffbfffbg16/acfffffffffdedg10/abg10/dg23/efffffdffffffffeffffffffdg20/effeg15/efeg1",
  "21/bfffdddfffddg15/eec9g26/efbbg14/cfcfffffffffceg11/dfffffffffbg28/eedeg14/bfdg33/eff",
  "efdfffffffffeffbffbfbg42/eg29/affaffffffffeffeffbefefffffefffffffbfffd9fffdddg21/eefff",
  "fffffeffdffffffffbfffbbg15/eefffffffeffedfffffefffffafbffbfbg54/bffffbg39/bfffffbfbfbf",
  "ddg20/bcbc9fefdfdg11/dfffffbffeffbg14/d9g10/cfddfffffffffdff"]

/-- Packed bitset 37 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask37 : Nat := sunMask% [
  "g17/dg15/bg31/bg15/beg18/bg42/eeg43/eg15/efeg38/bbdffbg60/bffbebfffffffffbffffffbg53/b",
  "g35/bg259/eeg13/dffbffbg23/bffffffffefffffffffeffffbg16/dffdg14/dfedg20/dg35/dffffeg20",
  "/bdffdff9g14/cfffeg16/dg47/bffffbfbffbfbfffffdffdffdg18/efeefdg15/bfbbg20/ag23/bg34/cf",
  "fffeeg41/eg250/bffbg19/bbfbfbg23/bg21/bg14/bffbbbg16/dg28/dffffffffeffdffbffdg24/dg22/",
  "bg228/ddg24/efcg60/efffffeeg17/ddg14/dffdg12/eg57/efbfffffffff9dfbg37/dfdbg27/9g12/dff",
  "fffffffdg13/dg20/dg20/dg54/bg55/dbffbg31/dfdg10/bg50/eg32/eg15/eg262/eedg51/effffdg12/",
  "bffbfbg42/eg32/affffffffeffeg52/efffffffffeg11/bffffbg15/eefffffffeffeffffffefffffefbf",
  "fbfbg54/bffffbg39/bfffffffffbffdg21/efcdfffffdg11/dfffffbfffffbg15/bg10/cfddg12/"]

/-- Packed bitset 38 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask38 : Nat := sunMask% [
  "g30/bffbfffffeg20/bg20/beg13/bg47/eeg43/eg15/efeg38/bbfffbg26/eg33/bffbebg16/bffffbg48",
  "/bg35/bg130/bfbg18/eeeg21/bfffbbg14/eg16/efbebfffbg38/eeg19/bg23/bffffffffefffffffffef",
  "fffbg36/eg62/eg20/bffffffbg14/efffeg25/eg38/bffffbg37/effeg17/bfbbg20/ag19/bfffbg34/ef",
  "effeeg23/eg17/eg253/bffffbg14/bbfbfbg45/bg14/bffbbbg21/bg32/efffffbg50/bg248/bffffbefe",
  "g23/eg42/bg120/bg43/bg27/bg105/eg16/eg47/efeg17/bffbfffbg28/eg11/bbg34/eg14/eg311/eeg1",
  "6/bg35/eg98/affffffffeffeffbg179/bffffbg101/bg21/bg10/eg15/"]

/-- Packed bitset 39 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask39 : Nat := sunMask% [
  "g33/bfffffeg41/bg11/eg23/dg20/efffffeeg43/cg15/efeg38/bbdffbg58/dfbffbfbfffffffffbffff",
  "ffbg89/bg131/dbg15/bdfefeg17/dg23/cfag11/dffffbabfffbbg10/dbg25/eeg19/9g23/dffffffffef",
  "ffffffffeffffbg16/dg17/dfeg47/bfffffffffdfffffffbg17/bfffdffbg12/efcfffeg63/bbffffbfff",
  "fbfbg24/bffffbefeeg17/bfbg20/cag15/efffbfffbg34/dfffffeg41/eg250/bffbfbg17/bbfbfbg23/b",
  "g21/bg14/bffbbbg11/bfffddfbg24/efdg14/bffdfbg45/bg228/dg19/bffffbefcg66/aeg17/dg17/dg6",
  "5/efffffeg10/ddfbbg40/bg50/dg34/dg47/dg30/bffffffffbbg23/efeg16/dbg35/edg10/eg35/eg47/",
  "eg15/efeg261/edg15/bfdg33/eg20/bfbg75/ag15/efffffffeg215/bfffffbfbfbfddg20/bfbcbfeg21/",
  "bg20/d9g10/cfdg10/dff"]

/-- Packed bitset 40 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask40 : Nat := sunMask% [
  "g33/bg47/bg107/eg57/bfffbg63/bfbg16/bffffbg48/bg35/bg130/bfbg15/beg29/bbg33/bfbg19/bg1",
  "7/bg110/eg83/bffffffbg14/eg29/eg38/bg41/bg21/bg23/ag19/bg38/efeg27/eg271/bffffbg15/bfb",
  "fbg63/bbbg21/bg46/eg296/bg26/eg166/bg215/bfbg41/bffffffbg28/eg47/eg215/eebg28/bbg27/eg",
  "203/ag199/bg74/efeg46/bg10/eg15/"]

/-- Packed bitset 41 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask41 : Nat := sunMask% [
  "g108/74f744dcfdfc76ff66ffffff746544f44544546d44fffdcc767766ffffff7f6f66ffffff544564fee",
  "feeff6fc6f6ef675e77ccffffff04f201ffffff0f1805ffffff10200146c445454cc5fff311aabaebfffff",
  "f3f2f23ffffff9999b9c8888f8f0507008f0f0ab00180000950f6401ff86110f84076f6f651f951f4ff445",
  "6ff44fff26232f262ffffff3fff62ffffff15f775d8f8ca1ff14210ff4113ff44fffffff1f31ff1f00ffc9",
  "88ff7e66ff0650ffccccff44c4ffffacffabaafffffffff3f3ffffffff4006ff8a8afff050ff19f1ffbbc8",
  "ff0000g109/02ff8faaffafe67fe64edff405ff84f45fc444dfc4ffffff223faeg18/801fa4fddfdf0f1f9",
  "6889f8d4f7fc4af3fa6g108/54f65442f01040f810f4c45f40f01044f454444e54fff4d5623232ffffffff",
  "afbfffffffc888b8eaaefa4f0112409f11f23c10e88a98ccfecc44f44c555d5dc4c45c44644c4c644cffff",
  "fffff44cf67ffeffffff7f6f6efffffffccdecffffff6f454e44cfcd6674fcf4444c08f3f400f38000f980",
  "55f5f511f1f944f5c4ccffccfff1a266f7e6g18/8ff1b0eafbaa0ff9830cff8f4ff180a0f1810af24f02f1",
  "ff9bf9df46f44f66f66f66ff7g11/4fbafaefffffffbfff6fffffff22f07fcbf8cf0ff94f0bff6ff2f04fa",
  "2f26fccfa88f2f22200f80045f44418f22044fc4444fc4cfff223e2f223ffffffbfff22ffffff00f021fff",
  "8aa0ff18200ff0102f00088f8044ffef400f2f080188145d4c4c67cc46454cf4f5cc4fffffff23ff2fffff",
  "f3f3fa2ffffff0814a0c89f9a2f33a2ffffff02308488108000fa4f44fc4f06180ff4cf4f00204fccc44f4",
  "44c4fffff0ffefeffffffffbfbfffffffff8888afeabaaf0f010fffffff02302f80000fffffff22fc40fff",
  "fff46cc448fa850g15/84022fa62ffffff3faf62ffffff838970ca8aca0f996202ff4113bdf98a88c06ff3",
  "000ff000cf98004fcc4f4f644fffffff4f4f44fff00f2ff622ffffffbfbfb3ffffff0f0030cf8a8b0f0122",
  "ff8f01ff3f10cf000064f200fffa8848ff0064ce44402200g15/200623222ffffff7f2f22ffffff731331c",
  "88a8aff4322ffffff423300d01202f0f2f3fff08ff37b33f6d446f07002f45446fffffffff113f27222g10",
  "/22fffffff0542affffffff5112f0df03f3700afa722ff1f2f101f0410598c145cf5505af4145c4455fcc4",
  "5fff84f2fb26fffffff3faf6bffffff018061c9c8cb0f81c3018f43f3f0418f80412aff3228ff04f23ff26",
  "4ef44ffffff645f4f646f44ffff0f223f22g18/20ffa0e98f8a2f0ff6e4cff5afff88a00f00c8fa8862f22",
  "248180066e6f6406004444c44456c64fff000623222ffffffffafaaffffffcc88aad8888eff8102f08f035",
  "23000c4401419f3f548f0f40818f6fce4f41f31f55d75f54c4df4fff0f42a3ff6ffffff3f2ff6ffffff080",
  "0f4cdccfe3f33f71d9ffd0e30f48c00fcfdff99f1ff51f11ff1f5dff5f33f11fd5f5ff55ff5ffff11f33f3",
  "3ffffffffbfbbffffffff9f31fddfdfff1f13f19f51ff3f11f13f11fff200fff008ff3a22ffc444ff2808f",
  "f644fff6f66fff444ff722fffffffffafaaffffffff002aff888aff0302ff8f01ff3f84ff0100g216/0ff6",
  "004ff000ff18084ff445ff20005f64444f4c4cfff3112f3222ffffff3faf2fffffffff0820cf888a1f1113",
  "0f8f010f30008ff000g108/80f20f00f0f0201a0045e444002f0064f444445eccfff00f777777ffffff3ff",
  "f23ffffff8000a0cc888a0f015202ff01023284800540"]

/-- Packed bitset 42 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask42 : Nat := sunMask% [
  "g108/54f744dcfdfc76ff66ffffff546544544544544d44fffdcc767766ffffff7f6f66ffffff544564fee",
  "feeff4f46f6ef67567744ffffff00f201ffffff0f1801ffffff102001444445454c45fff111aabaabfffff",
  "f3f2f23ffffff9999b9c8888f0f0103008f0f02300180000110f2401ff06110f84076f6f611f151f4ff445",
  "4ff44fff26232f262ffffff3fff62ffffff11f371d8f8ca1ff14210ff4113ff40fffffff1f31ff1f00ff89",
  "88ff7e66ff0210ffccccff44c4ffff88ffabaafffffffff3f3ffffffff0002ff888afff010ff19f1ffbb88",
  "ff0000g109/00ff8faaffaf667fe644dff401ff84f45fc4445fc4ffffff223fa6g18/001fa4fddfdf0f1f9",
  "6889f8d4f7fc4af3fa6g108/54f65440f01040f810f4c45f40f01044f454444c54fff455623232ffffffff",
  "afbfffffffc888b8eaaaba4f0112409f11f23010c88a98ccfecc44f44c555d5d44c45c44644c44444cffff",
  "fffff44cf67ffeffffff7f6f6efffffffccdecffffff4f454e44cf4d4674fcf4444c00f3f000f18000f980",
  "55f5f511f1f144f5c4ccffccfff1a266f7e6g18/0ff1b0eafbaa0ff18300ff8f0ff18080f18102f24f02f1",
  "ff9bf9df46f44f66f66f66ff7g11/4fbafaefffffff3fff6fffffff02f07fcbf8cf0ff14f03ff6ff2f04fa",
  "2f26f88fa88f2f22200f80045f44410f02044f44444fc44fff22322f223ffffff3fff22ffffff00f021fff",
  "8aa0ff10200ff0102f00080f0004ff6f400f0f000188145d4c44474c44454cf4f5cc4fffffff23ff2fffff",
  "f3f3fa2ffffff0010a0c89f9a2f33a2ffffff02308080108000f20f44f44f00180ff4cf4f00200f44444f4",
  "44c4fffff0ffefeffffffffbfbfffffffff8888afeabaaf0f010fffffff02302f80000fffffff02f840fff",
  "fff46cc440fa850g15/84022fa62ffffff3faf62ffffff038970ca8aca0f996202ff4113b9f18288400ff3",
  "000ff0000f18004fc44f4f644fffffff4f4f44fff00f2ff222ffffff3f3f33ffffff0f0030cf8a8b0f0122",
  "ff8f01ff3f108f000040f200fffa8840ff0044c644402200g15/200623222ffffff7f2f22ffffff511331c",
  "88a8aff0322ffffff423300d01202f0f2f3fff00ff37b33f4d446f07002f45446fffffffff113f27222g10",
  "/22fffffff05022ffffffff5112f0df03f37002f2722ff1f2f101f04101984145cf5501af4145c4455fcc4",
  "5fff04f2fb26fffffff3faf63ffffff018061c988cb0f8143018f43f3b0418f804122ff3220ff00f23ff26",
  "4cf44ffffff645f4f644f44ffff0f223f22g18/20ff20e98f8a2f0ff264cff5afbf88a00f00c8fa8862f22",
  "240180066e6f6402000444444454c64fff000623222ffffffffafaaffffffc888aad8888aff0102f08f035",
  "23000c0001019f3f508f0f40818f6fcc4f41f31f55d55f54c4df4fff0f42a3ff6ffffff3f2ff6ffffff080",
  "0f4cdccfe3f33f7199ff50a30f48800f4f9ff99f1ff11f11ff1f5dff5f13f11f55f5ff55ff5ffff11f33f3",
  "3ffffffffbfbbffffffff1f31fddfdfff1f13f19f11ff3f11f11f11fff200fff000ff3a22ffc444ff2000f",
  "f444fff6f66fff444ff322fffffffffafaaffffffff0022ff888aff0302ff8f01ff3f00ff0100g216/0ff2",
  "000ff000ff18004ff445ff20005f44444f4c44fff3112f3222ffffff3f2f2fffffffff0020cf888a1f1113",
  "0f8f010f30008ff000g108/00f20f00f0f000180045c444002f0044f444445c44fff00f777777ffffff3ff",
  "f23ffffff000020c8888a0f011200ff01023200800100"]

/-- Packed bitset 43 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask43 : Nat := sunMask% [
  "g109/dffddfdfffdg22/ddddffddg30/ddfffdg10/dg11/ddg114/ddffffdfffffbefffffeg11/effdffff",
  "fdg31/ddffffffffdf9ffddg11/dg229/bbffffeg23/eg11/ag23/a9bffdg12/b9bffdffffffbfbg115/dd",
  "ffffddfeff99fefefffffffffefdddfeffddg10/bbg10/bffffffffbfdb9fefefffffffffbffd9fbfd9bff",
  "febfddffddddffddfdffddeefeffffffffdefdfdg37/ceffdg13/dfffdfffffffeeeffdffffd9fff99acff",
  "9dg18/dcfffdffffffeeg26/b9ffffffdfffdfffffdfdffff9ffff99dbffdfbbffffbbffdffefeg26/bag2",
  "2/bbfdffcffeffbffdg12/dfaafeffdfff9fffffbg10/effffffffefffffdg27/bfffffffbffdbffffefff",
  "ffdffbffffffffd9faffe9fffffffddfffdg28/ddg30/dcfdffdcffdg13/dffdddfefdddfdffffddffffae",
  "g16/cg18/eg22/88afffffffffbg11/dffdffafeg10/bffdg62/bfffffafefffffdffffffdffbfdfffaecd",
  "fffffbdffffffdfbfb9eg17/dffffdffffffeg15/bbg12/dffffbg16/b9cfaff9fffffbg11/bg47/bfffff",
  "fffbffbcfeefffffffbffffffdffffbdfbg34/efddg14/effbbg19/cfdfbg13/dfffffffd9bfeffbffffff",
  "f99fffffdbg18/dffdg11/bfbg22/9bfffffffff9ffffff9bffffbfdffbfbdfffbffbbfffffdg18/efffdf",
  "eeffdfffffffeeg23/affb9fbff9fbg15/ddfbbff9dfff9dffffbbffff99fffeffffffffdfffffdfeg11/b",
  "fbbg10/bbffffffdfacbbffee9ffffd9bffbfdffffd99dfec9dg220/ddffff99ffbfbbfffeg11/ddfffeg2",
  "5/bbffffffffacbbffeedbfffffbffbfd9ffffffffad99g438/9dffffadbfffeg11/efffdfcdffdg31/cda",
  "fffcfefff9fffdfbfffdfffffff9fbfdf"]

/-- Packed bitset 44 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask44 : Nat := sunMask% [
  "g324/ddffffdg12/eg11/eg298/bbg28/eg35/bg364/dbffff9g36/eeg51/9fffffffbg47/ag25/dg24/df",
  "eaffffffff9fffffbg19/eg41/bfffbg29/bg12/dg63/dffffffdg17/ddfffffdfdffffdg23/cg53/bg17/",
  "efeg82/efffffffdffffffdffbfdfffaffdg84/bg16/bfefbffbfffffbg72/cg10/bffffffdffffbdfbg34",
  "/eg17/eg41/dfffffffd9ffeffbfffffffdbg25/dg16/bg40/9bffffbfdg38/efffdg13/eeg29/bffdfbg1",
  "6/dfbbff9ffff9fffffbbfffffffffeffffffffdfffffffeg14/bg18/dffdbfffefdfffff9bffffdffffd9",
  "9dg225/ddffff99fffffffffeg16/eg36/dbfffeffbfffffbffbfd9ffffffffaf99g540/"]

/-- Packed bitset 45 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask45 : Nat := sunMask% [
  "g324/ddffffdfffffbeg58/dg11/9ffdg242/bbg28/eg35/afbffdg24/bfbg122/dffffbbg17/dfffffdg1",
  "0/bbg21/dbg18/9fffdffffffbfddffffdffffdg18/dffdfdg67/eefffdfffffdfffbdfcfffdg18/dcfffd",
  "g34/bdg18/dffff9ffffb9dg74/dg26/efffffdfffbfffffbg19/efffffdg39/bg25/afffbfffffffdffff",
  "dg60/dffdffddg21/dfffffdfdffffdfffffbeg16/cg53/bg19/eg82/efffffffdfffffffffbfdfffaffff",
  "ffffbfffffffffbfbbg65/bg16/bfefaffbg78/dg17/dfffffdg80/dg23/dbbfeffbfffffff9bfffffdg19",
  "/dffdg47/9ffffffbfffffbfdffbffffffbffbbg24/eg45/bdfbffffbg16/dfbbff9ffffbfffffbfffffbg",
  "13/dfffffffeg13/bg19/dfacbfffefffffffbg10/dbfffeg229/bdffbfbbg56/acffffeffbfffffbffbff",
  "9ffffffffeg543/"]

/-- Packed bitset 46 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask46 : Nat := sunMask% [
  "g324/ddffffdg65/ddg10/9ffdg242/bbg64/b9bg16/bbg339/dffffdbfff99adfffdg59/9g16/dffffff9",
  "ffffb9dfffdfbfffffbfffdg55/bffdg24/dfefffffdfff9fffffbg61/bg27/9fffff9g74/dfdffffffdg1",
  "6/dddffffdffdg10/eeg70/bg19/eg13/dg62/bfffffffeg12/dffbfdfffbffdg15/bfbbg65/bg17/befaf",
  "fbfffffbg11/bg56/bffbcfeffffffffbffffffdffffbdfbg78/dg23/d9fffffbfffffffdbfffffdg19/dg",
  "16/bg22/9bfffffffffdg12/bfdffffbg14/dg65/9ffffdfbg16/dffbff9ffff9dffffbbffff99g32/bffb",
  "g20/bdbbffeedffffd9bfffffffffdddfffffdg220/ddffff9dffbfbg16/ddg39/bdbfffeeg10/bfddffff",
  "ffffafbg541/"]

/-- Packed bitset 47 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask47 : Nat := sunMask% [
  "g324/ddffffdffffffeg70/9ffdg242/bbg64/bbg21/dg125/dfffffdffffbbg15/dfdfffffdg49/bfff9f",
  "bfdbbffffbg109/dfffffdfffffadg22/dg40/bg23/bffffbbdfffffbg65/bfffffcfffffbffdg14/effff",
  "fdfffbfffffbg19/eg33/bg22/dffbfffffffffbfefffbg42/dg37/dg21/dfffffffdfffffdffffeeg16/e",
  "g53/bg19/eg10/bg65/bg23/bfdfffbg18/bfbbg18/dffffdg22/bbg12/dg22/9cfaff9g102/dg104/dbff",
  "fffbfffffff99fffffdg19/dg39/bg10/9ffffffbfffffbfdfffffffffbffbbfffffdg18/eg42/bffbbfbf",
  "fffbg16/dfbbff9ffffbfffffbfffffbg13/dfffffdg13/bfbg21/bfbfffeffffffdbg10/dbg228/dffffb",
  "dffbfbg47/bfffffffffbfbfffeg11/bffdffffffffafbg439/9dffffbg17/efffffdg41/dfffffdfffffb",
  "g11/dfffff"]

/-- Packed bitset 48 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask48 : Nat := sunMask% [
  "g115/efffffeg23/eg35/efffffeg137/bfffffffaffbeg34/bbfbg20/bffffffaffffbffbfffbffffbbg2",
  "32/afffbfeeg22/eg35/aaffbg11/bfbbg10/bfffbg116/bfbbfebffbbg12/effeffeffefffffffffbffbb",
  "g19/bfbbbebeffbfffbbbfbfffbfbffbbebeabffffffffefeg22/eg70/eeefffffbffaeffbfaefffbg19/e",
  "g34/affbbbeeffbbffffffbffffffffbbbaffbbbfffbffeefbg41/bg23/bffeffffffffbg11/bffeefafff",
  "ffbbffffabfafffbg13/effffffffeg11/bbg23/bfffffbfbffbbfbfffffbffbbffffabfffffffaafbffaa",
  "ffbbg18/eg12/bfffbg18/abffbbeaffbbbffbbbfffffffbfbbfaafbbbfffffffeffffaeg16/efeg39/aae",
  "fffffffffbg18/aeg10/bg41/bg25/bg11/bfffbfffffbfffffaeafffffbbbaffabfefffbbg54/afeabbff",
  "efffbffbbbfffffbffffbbefeafbfffffffffeffeeg107/bffbbg15/eg41/eg23/bbbfafabffbfbffbbfbf",
  "fbg35/bffbg20/bbfbffffffffbffbffbbfffffbfbffbffbfffbffbfbbffbg38/bffbg19/bbffbffbffbfb",
  "g11/bfffbffbfffffbfbbfeafabfeaffbg13/efefffefeeg11/bbg19/efeabfffefbffffbbffbfffffbfbb",
  "feeeg187/bg23/bg548/bffffaaffffbag16/efffffeeg34/eaffffeeg10/bbffffbbffffbbffff"]

/-- Packed bitset 49 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask49 : Nat := sunMask% [
  "g336/beg34/bg30/effffbg252/eg22/eg36/eg158/bbg34/bbg34/bbfffffbffffbbfffebg10/eg108/bf",
  "fefffbg19/eg40/eeffbg18/bffffbbg78/eg23/eefeffffffbffffebg19/eg57/bfbg14/ebg104/eg16/b",
  "eg16/eg41/eeg10/bg19/eg52/bg47/bfffffaefffffffbbg10/bbg84/efeefbg208/bbfeg11/bg40/bg35",
  "/bffffffbfffffbffffbffffffbffbffbg41/bffbg26/bffbfbg18/bfffffbffbffffffffaffbg21/eg13/",
  "bg22/effffefbfffffbffbfffffbffbfffeg771/bg17/eg41/eg17/bg11/bfffff"]

/-- Packed bitset 50 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask50 : Nat := sunMask% [
  "g121/eg214/bg71/bffbg249/eg211/bbffffffbg12/effeg44/efeffbfffbbg11/bbefffbg122/efffbg6",
  "1/effbg16/bfbfffbbg224/bffffbffffbg60/effffbbffbbffffffffbfbbfeffbg14/beg16/eg84/bg79/",
  "bfffffffffbfffffffbfffffbbbg11/bg62/eg21/effeg123/bfffbg82/bffffffffbfffffbffffbg71/bf",
  "fbfffbfffffbfbfffffffffbffbffbffbg73/bg15/bg10/bbffffffffag66/efffffffbffbg224/bg548/b",
  "fffffbffffbag16/eg47/eeg10/bbfffffbg10/"]

/-- Packed bitset 51 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask51 : Nat := sunMask% [
  "g336/bg35/bffbg32/bffbg242/bfffffeg59/abg159/bg15/eg18/bg35/bbfbfffbfbffbbffffbg121/af",
  "fffbg54/bffffbefffbg16/bfbffffbbfffbg47/bg23/bffeffffffffbg11/bffeffffffffbbfffffbg19/",
  "eg20/bbg34/bbg11/bfffffbg13/bafffbg54/bbfffbfbfffbbffbbbg13/ag17/eg16/eg41/afeffffffff",
  "fbg19/eg10/bg41/bg47/bfffffaefffffffbbg11/bg62/eg20/befeffbg207/bbffeffbffbfbffbbg40/b",
  "g23/bbg10/bffbfffbfffffbfbfffffffffbffbfbbg64/bbfffffbffbfbg18/bfffffffbbffffffffag38/",
  "bg21/eaffffefbffffbbffbfffffbfbbffeg766/bfffffbg17/eg41/efffffeg11/bg11/bfffff"]

/-- Packed bitset 52 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask52 : Nat := sunMask% [
  "g333/bg74/bffbffffffffbg233/bffffffeg211/bbffffffbg15/eg53/bfffffffffbffbbfbg124/bffff",
  "bg64/bfffffffbffffffffbbbbfffbbg229/bfffbg69/bg33/eg16/eg53/bg18/bg11/bg79/bfffffffffb",
  "fffffbfffffffbfbbffbbffffffbg66/bffbg13/bfffffbg141/eg65/bbffffffffbffffbbfbg74/bffbff",
  "bbfffffbfbfffffffffbffffbbg76/bg11/bfffbffbfffffffbg87/bfffffbfbbg775/bg17/eg77/"]

/-- Packed bitset 53 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask53 : Nat := sunMask% [
  "g324/ddffffdffffffeffeafffffffdfffbg18/bffbfbg11/bffffff9dfffffffffb9ffdfbffffffbg228/",
  "bffbfbbffbfefffefffffffefffecg18/bfffbg19/a9ffadfdg15/dg336/dffffffdffff89fffaffffff99",
  "f9fbffffffdg35/affdfag16/bfffffaafbffab9fffffbfffff9g11/eeffeg19/bffbg20/aefdffcfffef9",
  "ff9ffbffffffefaffafffefdfffb9fbffbf99ffb9ffffff98fba9g42/9ff9f9fffffffff9fbbbffbbbffab",
  "e9bffacfffffdg19/efdecg11/dg23/efffffff9fdaff9fffbfffbbbfffffffafaaefbffaffdfffffdffff",
  "eeg58/a8affffaffffbg19/efffffffffbbfff9g62/bffcefffeag12/bbbffb8bbfe8g10/bbcfbfb8fffff",
  "fcg11/dffffdffffffbffffbg10/bbffffffbffff9cg16/dffbffacfaff8fdffbbg43/bfffbg11/effffff",
  "fbbbbbccffeeg18/dfbfbffdg25/bag35/bafffffffffdfeg21/aaeffffaffbffff99fffffdbfffffffffd",
  "dg10/dg11/bg23/99bfffffffff9ffbfffffffffbfbffbfbfffbbfffbb9fffdg29/dg31/affe8f9ffefbg1",
  "5/eefbafe8dfffb9ffffbbefbfb8ffffffdffdfcffffffdg13/bffbg10/baffffffffa9badffffefff9bbf",
  "fbfbffffefecffffc99ffffdfffffbbg10/bff9ffffffffdg11/bfbg21/99b9fffdg10/bfffffffbbff9fb",
  "g116/dffffbdffbfag11/adg21/bbg11/bfffffffffa9afffffeffffbbfffbfbdffbfafffafag433/bffff",
  "f9dffffag11/8dg10/dg35/8dffffedffffdfffffbfffffbfffffdfffff"]

/-- Packed bitset 54 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask54 : Nat := sunMask% [
  "g324/ddffffdffffffeg58/ddg10/dffdg237/bffffbbg64/b9g358/dg11/89fffeffffff99fffbg47/bg2",
  "3/bffffbbffffffbg17/eeg46/bffdffcffffffffdg14/eg10/bfbffff99g10/98g46/bffffbg11/bg43/e",
  "fdfcg43/9fdbffbffffffffbffffffffbffbfffffbffffffffdffffeeg90/eg10/bfffbg71/ag13/bfffbf",
  "bfffag12/efbfbeg60/dg16/dfffffbcfaff8fffffbg59/eg36/dfbg31/bg46/dg24/bfffffbfffffff99f",
  "ffffdbfffffffffddg47/9bfffffffffdg12/bffffffbg14/dg65/9g26/bff8ffffb9ffffbbffffbcfffff",
  "ffffdfcg44/bdbffffffefffdbbg17/cg221/dffffbdffbfbg11/bdg44/bdbg15/bffdffffbfffeg441/bf",
  "ffffag11/bg53/eg29/"]

/-- Packed bitset 55 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask55 : Nat := sunMask% [
  "g337/efffag35/bg29/bfffffbg240/bbffffeg59/abg370/affffag54/affffag23/bffffbbffffffbg41",
  "/bg23/bfffffeg23/afffffffffbfffffbfffffbg83/bfffffbg74/bffbg11/bbg13/bg76/afag40/bg89/",
  "bfffffbbg17/bg87/efag188/eg22/bfffffbffbffffbbffffffbg33/bg23/bbbg22/bffffbfbffffbffff",
  "bbg65/afffafbg23/bbffaffffbfffffffffbfbg33/bg23/afbg11/bg245/bfffffbg35/bg23/bg23/bfff",
  "ffbg439/bfffffbg59/efffffeg29/"]

/-- Packed bitset 56 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask56 : Nat := sunMask% [
  "g324/dfffffdg76/bdffffbg235/bfffffbg424/dg11/89g10/99fffbg64/bg11/efbfffffbg18/effeg49",
  "/cfffefdg17/efffeffffffbfbffff99g10/98g75/eg31/efdg61/bfffffffafeg15/dffffeg66/ag34/bb",
  "g70/efffeag13/bfffbg18/efbg87/cfeffffdfffbg96/dffffffdg26/ag36/bg33/ebeffffefffffff99f",
  "ffffdbfffffffffddg58/dg12/bg10/bg10/dg89/efffffdffffb9g10/bcfffffffffdfcg53/eg10/bffff",
  "ffefffffc99ffffdfffffbbg10/bg77/dg118/dffffbdffffag11/adg52/eg17/afffffeg445/ag11/bg53",
  "/eg29/"]

/-- Packed bitset 57 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask57 : Nat := sunMask% [
  "g341/bg11/bg53/bfffffbg235/bffbfffffffefffeg55/efffeg367/affffaffffffbbfbfbg42/eg33/ef",
  "bg24/effeg73/efffeg14/bg11/afbg105/effeeg46/eg12/bg90/efeg116/bg18/efffeeg12/efbg87/ef",
  "eg138/bag77/effbg12/bg84/bffffffffbbg71/eg30/eg19/bg57/eg27/eg237/ag11/ag77/eg541/"]

/-- Packed bitset 58 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask58 : Nat := sunMask% [
  "g324/7ff7f77fff77fffaeaffffff7ffb73g18/3ff3f3g29/b3fffff3ffff33ffff7g13/7f77ffffeeffff",
  "ffffe776ffffeeff77g47/7f7g14/77f7g113/bfbbffbfeeg10/2fffffffffef7ffff7g48/eeffef7g120/",
  "7f7f7f7f73bfefafafffffff2f333fffef7f7g11/3f337g34/7ff2ff7ff3ff33fafffbg111/bf7f7f7ffaf",
  "fffaffffffb7f3fbeg20/7g47/3b3ffffa33fffff37f7g14/76f76f6g17/bg35/afff7fafffeff7f3ffa7f",
  "f6ffffbbffbf737fafaeeffffff7af3fe7fffe7g15/337g30/7ffffffeff67ffff37faffafffffff77f7f7",
  "eeffefffffffeeffee6ff7ef7ffff7fffffff3fff3g30/eg12/7f7ffeefff633g11/eg16/efefff777g40/",
  "bffff2f6g27/73ff77g12/effb72g19/3fb73g30/7fff7fffffff73fffbeaefea7ff3b3bff733effbfafff",
  "fff6f677g22/7f3g30/afefffffff77fffff3ef6f3277f7g20/777777g18/777777g32/6f7g17/77f7f3ff",
  "fff7g15/6f32bfff6g54/7ff6ff6ffffbbffeffaff3fff3b3f7fbbffbfbfffffff7fffffff7f7fffff7fff",
  "fffbff7g31/bbfffffb3fff3fff3f3ffffff3bffb7bbfff7g18/6f7feg44/bfffb2f6fffe6fff7bfffbba3",
  "6ff3g10/7feffafffffffff2636fef6eeff77g12/bg27/bg11/2ff6ffb733fe67f7g220/3b3fff77ffffae",
  "ag10/6afffeeg16/33g30/bffff7ffffff3fffff7ffffa2g432/b7f3fff7f7fbbffbfaffffff27fffaeg17",
  "/77f7g31/b6ffffff7fffb37f3ffe7fffe"]

/-- Packed bitset 59 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask59 : Nat := sunMask% [
  "g341/ag30/bffbfbg29/bbg10/bbg231/bfffffffeg220/ag15/eg18/bg38/bfffffbfffbfffffbg120/af",
  "fffag83/bffffbbg48/bg35/bfffffbffffffffbffbffffffffbbg46/bbg53/bg50/bfffbg84/eg53/bg12",
  "0/bfffffbg16/eg206/bg29/eg65/bfffffffffbfffbg11/bg30/bg35/bg14/bfbfffffffbffbg74/bffff",
  "bg11/bffffffbg16/eg17/effeg57/bfffffbfbg776/bg17/eg65/bg11/"]

/-- Packed bitset 60 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask60 : Nat := sunMask% [
  "g341/bg11/bg23/bg29/bg11/bg241/eg215/efffbfffffffafbbbg19/bffbg38/bfffffffffbfffffbg44",
  "5/effeffffffffeffeg20/bfffbg55/bg11/eg18/eg53/eg70/bg53/bfffffffbfbg11/bffffffffeg26/b",
  "g47/bfffffbg86/eg24/bg23/bebg69/bfffffffffbfffbg11/bg73/bfffbfffbfbfffffffbg101/bg29/a",
  "ebefffeg58/bfffffffbg872/"]

/-- Packed bitset 61 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask61 : Nat := sunMask% [
  "g341/ag11/bg54/bg10/bbg239/eg431/effffaffffffbffffbg78/bg24/effeg55/ag36/bg11/afbg105/",
  "effeeg162/bg50/bg92/eg13/eg216/bag80/bfffbg11/bg66/bg14/bfbffffffbbg82/ag11/bffffbg31/",
  "eefeg62/bg248/eg11/eg619/"]

/-- Packed bitset 62 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask62 : Nat := sunMask% [
  "g339/ag107/efffffffffe776fffffffff7g47/7g223/eg136/afffffffff6f77g62/2fffff7ff7g140/7f",
  "7g312/effffffffeffeg68/7f7fffffffff3g36/7g47/6g49/7g82/7g11/bg10/6g84/7g82/7g22/7f3g21",
  "/6f76g59/7ff6ff6g14/3g13/bg83/3fffffffffbg84/7ffff7g41/66f6fffffffff7g52/2ff6fff7f7g87",
  "1/"]

/-- Packed bitset 63 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask63 : Nat := sunMask% [
  "ebfefbbff3ffbafafbe2fffba2f3fba3f2fffff7g14/e6g11/bfbffffffffaafaffa2f2ffa2f2fbf3f3ffa",
  "3f3ffe762fbff733ffeeaebffffffe7632be7622bff77g15/67f6ffffffff77fffffffffeeeaefef626fe6",
  "f22bf773bbe772fff373fff77fffbbfbfff37ffbb3733bb3733bg19/77f7ffffffff37bffffffffbbffbbb",
  "3737fb3f33bf3733bbf733fe362fbb3733ffaeaebf26f2ba26f2bffffffff77g15/6f76ffffffff77fffff",
  "ffffaafaaba262ffaafafbb773bbffffffff77ffb3733fbeeaebe66f6fa2672ba3622bff77g14/e677efff",
  "fffff37bffffffffaaeaaba2666fa3ff2bbb773bffffffef6ffbffffffffefebef7fabaf6f2bffff2bff7g",
  "17/7f6g19/efefabef6f6fafff2bff7f3baf7f2ffff2ffbffbbfbaffefeaffffb7f32fb3f37ffff7g15/6f",
  "76g20/efeeff6f26fa2f22fb3f73fa3f2g110/e362fbf3733ffeeafbf27f2bea632be3623bff77g16/777f",
  "ffffffff7fffffffffeaeeabe2626fe2f2fbf3773beb7e2fefeafbbf773fbfeaebf66f6ba6736ba76f2bff",
  "7g16/77f7ffffffff7fbffffffffafeaabg12/b7773ba7722fe767fff777ffffefeff76fffe767ffe7e7ef",
  "ff77g15/777effffffff77fffffffffefefefe767ffeff7fff777ffe77feg223/b3733fbaebebe26f2fee6",
  "f6fb363fbg18/e7776fffffffff7fffffffffafebfbe6736ff2f33fb3733ba373ffe362fbbb777fbeeaebe",
  "66f6ba2fffbffffffff77g14/e6776fffffffff7bg14/af626fa2f26bfffffff3f26ff372fff3733ffffff",
  "ff27f2ff37f3ff7666g20/e776ffffffff37bg15/3737ffffffff3ff3ff3732fe363fbb3733fbbfbebe26f",
  "2be36f2bb3f22bff77g14/eeffeffffffff3fbffffffffeeeeefaaeaefa2f22bb3f33be3722fe362fbb373",
  "bfffffffe26fbba263abb377bbff77g27/7fbg15/373g15/372aff362fbfffffffaeaebf26ffff2632bf36",
  "23bfff7g15/6f76ffffffff77bg15/6626ff2f62bfffbbff37a2ff3f7fbb3f37fbbfffbf7ffffbbfb7bb3f",
  "3fbfff7g15/7ff7ffffffff7g16/b3f37fb3f37bf3f37bf7f77ffbffffb3ffbffffffff37f3fffffffb37f",
  "bfff7g28/77fffffffffbfffbfb37f7fb3ff3fbf7f3fb37f3fef62fffb737ffaeaffe26fefe2632fe3622f",
  "ff77g14/e6776g20/aeaefe6676ff2f22ffb733fe7766g109/ebf2ffb3733fffffffe26f2bbb733ba3622b",
  "ff77g14/ee776ffffffff3fbffffffffabfaafa262ffa2ff2bb3733ba3722g115/b3777fbbfbfbf77f7bb3",
  "737bg25/7777ffffffff37bfffffffffbfbffb3737fb3f37bfffffff3f37fefeafbffffffbfeafbee6ffba",
  "76ffbff62fbff77g14/e677fffffffff77fffffffffafeefba676fffffffff777ffa776g110/e766fbb373",
  "3fffffffe27f2fb3733ba36f2fff77g14/e6f76g19/aaeaabaa627fa2fa2bffffffab722fe3e3fbb3f33fb",
  "aebebe2ff2ba2eb2ba3ef2bfff7g14/eff76ffffffff3fbffffffffaaebaba2e36fa2f32bffffffe7f76f"]

/-- Packed bitset 64 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask64 : Nat := sunMask% [
  "fbfffbfffbfffffffbfffffff6fbfbebfag20/e6g22/eaffffe2fffff3fffbf7ffffeffbfff7f3fffffbff",
  "feffebfffffff7f3ebeff2fbfff7g15/6ff7g19/efffefeffa6g10/bbffff3fff3g23/3fbbbbb77fbg19/7",
  "ff7g26/37fffb7fb7bf37b3bbf733ffff7fffffbbg47/7g19/bfffbfbffaffbfffffbffbbg229/bfffbffe",
  "ffeffffffff7ffefbbg23/6ffeg20/efffff6fffff7g127/3fffffbbffffffbfffffffff3bbeffefffff7g",
  "44/effe6g11/3befff3g10/77g14/6f7efef6g22/77f7g19/efeg16/77f7fff766ff7g23/7f7g27/7f7g24",
  "/eff7g244/b3f3ffbbefebfffffffeefefbb73fbg18/e77feg19/afeffbeffbeffffffff37bbbef73fff3f",
  "bfffff77fbeffeffffffff2g12/77g15/7777g25/af6a6fb3f37g10/a6ffbf3fff3ff3g14/7ffbg26/ef76",
  "g26/bfb7ffffffff3ff3ffffbaff7f7g21/7eg27/eeg23/eeffffeeefff7f77fffffffef767ff7f7fffff7",
  "g29/7g45/77g17/77g15/affebfffffff3f3abfff6g21/6f76g26/6fa6ffff7fffffbbffffffff3f7fbbff",
  "37fbbfffbg11/bbbf3fbg22/7g25/b3fb7fb3f37bf3fbfbfffffffbffffbbffbg19/bb7g45/bfffffbb7f7",
  "fb3ff7fbf7f3fbf7g13/7ffaeg11/efafeb6fffff7g15/e67f6g20/aefeffeefeff3ff7fffffffef7f7g11",
  "0/bffffbbg17/bffbbafeg21/eeffeg19/abffafafefffb3fffbb3ffbbg120/b7f77fbbfffbfffffff3f3g",
  "27/7777g25/b37b7fbffbg11/b7ffffffbffffffbffffbfffffff7effffff7fbff77g38/afefffff7g10/7",
  "7fffeff7g219/3f3fbb3f3ffbafffbfffffff2fbfbabfffbfff7g14/eg23/aafffbe6ffffb3f3ffffffffe",
  "ff7ff"]

/-- Packed bitset 65 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask65 : Nat := sunMask% [
  "fffffbfffbfffffffbg15/eg45/bg11/bfffbfffffffffbg15/effebg37/eg43/bbg211/bg237/bffeffeg",
  "38/effeg167/bffffffbg12/eg69/bbefffbg440/bfbffbfefebg36/efffeg24/bg18/effbfffffbffffff",
  "ffbeffeg88/beffffbfffbffbg47/eg38/bfffffffbag106/eg123/affebg37/effeg41/bg19/bg77/bbfb",
  "fffbfbg129/aeg39/eg24/bg11/bg10/eg145/eg22/effeg23/bg17/bg235/bffffbg309/bfffbfbffbaff",
  "fbg12/eg23/eg24/bfffbffffffbbfbg14/"]

/-- Packed bitset 66 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask66 : Nat := sunMask% [
  "g17/bg12/effag61/bffffffeffbfffffbfffffffffefffbg12/effffbg63/bbg37/bbfffbg54/bffffbff",
  "fbbbbffbbg11/bg85/bffbbg229/bffffffeg212/bffffffbg12/eg69/bbffffbg33/eg73/eg332/bfffff",
  "feffbg13/bfbfbg69/bfffffbfffffffffeg200/eg230/afffbg96/bfffffbbg76/bbfbfffffbg207/bg10",
  "/eg341/bbfffbg72/bffbg19/bffffffbffffbg17/bg291/bfbfbfffffag17/bfffbg55/bfbg14/"]

/-- Packed bitset 67 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask67 : Nat := sunMask% [
  "g111/bfffffbfffeffebfffffffffbfbfffbfbg19/eg32/eg11/bg32/bfbbbg69/bbbffffbg10/bg77/ag2",
  "49/effeg11/eg26/eg169/bbffffffbfffffffffbbbfffeg53/eg12/bbg451/bffebfffffffeffeffffbfb",
  "g22/eg28/beg20/bg11/effeffffffffeg60/efeg22/bfffbg47/effeg28/bg46/eg59/eg154/bfbebfffe",
  "g24/eg28/eg11/bfffffffffbfffffffbg77/bfffbfffffffbfffffffffbfffffbg83/bffffffffbg21/eg",
  "11/efafffeg46/bffffffefeffbg357/bfffffffffbg59/bg345/bfbfffbfbfffafffbfffffffafffbffff",
  "fbg47/bfffffffbg16/"]

/-- Packed bitset 68 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask68 : Nat := sunMask% [
  "g111/3fffffffffefffbg10/ebfffffbfff7g48/eg11/bffffffff7g25/bbbff77g24/7g32/7ff7bg70/7g",
  "40/bg237/eg212/bffffffbg10/bg71/3bg62/7f7g39/7f7ffffffff7g329/bfffffffffbg10/effff3fbg",
  "19/7g31/beg20/7fbfffffffffeg24/77g47/bfff3f3g72/7g38/7g239/eg14/ebg28/7g50/7fffbffffff",
  "fbfffbg11/bg28/7g28/bfff3fbfbfffbfbg38/7g58/7ff7fff7f7g35/afff7g23/7f7g29/eff3ff7g354/",
  "bfffffffffbg28/777g34/bg19/bg11/bg15/7fbg396/"]

/-- Packed bitset 69 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask69 : Nat := sunMask% [
  "g13/afbg11/bg53/bfffffffffefeg16/73fbfffffffefffbg11/bg51/bfffffefffffffff773bffffffff",
  "77g55/7fffffffff7g13/bffffffff7f77g16/3ffffffbffffbfbg11/bffffffff7g19/7fffffffff7g30/",
  "3bbffffffff77fff3ff7g15/effbffffffff77g28/7g12/bfffffeeff7ffffff773fffffffff7ffbg11/bf",
  "fffffffefefffffffff7g17/7f7g23/bfffffefffff7fff7ffbg19/bg25/7g51/6f7fffff7g126/bfffeff",
  "bg10/bbg58/eg11/3bfffffffffbfbffffbfffeg12/bebg51/bbg17/bbfffffff7g36/77g28/7g29/77g23",
  "1/3ff3ffffbfbg10/eg26/7ff7g40/33bfffffff7f7fbffff7ffeebg22/77g15/7777g34/6g21/7ff7g47/",
  "7g278/afffbg10/ebg28/7g29/effeg19/7fbfffffffbfffbfffffffffbfbg28/7g40/3fbg74/7g22/7ff7",
  "fff7f7fffffffff7fffffff7ffag14/ag27/7f7g29/eff6ff7g124/bfffbg19/bbbg51/bbffffefffeffff",
  "fffbfbg121/3ff7ffbfffbg11/bg38/7g22/7f77g16/bfbfffffffffbfbg11/bg67/7f7g118/77fff7ff7g",
  "16/bbbg25/7ff7g35/7g121/"]

/-- Packed bitset 70 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask70 : Nat := sunMask% [
  "g27/bg53/bg11/eg17/7fffffffffeg95/7g92/7g16/3ffffffbg47/7g40/bbg132/bffffffffefeffffff",
  "fff7g17/7f7g23/bg11/7fff7ffbg45/7g51/ef7g132/bfffeffbg10/bbg70/3bfffffffffbfbg21/bfbg5",
  "1/bg18/bbfffffff7g329/bffbg17/eg26/7ff7g50/7f7fbffff7ffeg24/77g15/7777g34/7g21/7ff7g47",
  "/7g278/afffbg10/ebg61/eg19/7fbfffffffbfffbfffffffffbfbg28/7g40/bfbg100/7fff7f7g20/ag14",
  "/ag27/7f7g32/eff7g344/7ff7ffbg15/bg81/bfbg23/bg67/7g334/"]

/-- Packed bitset 71 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask71 : Nat := sunMask% [
  "g15/bg11/bg53/bg11/eg17/7g93/7f7g119/7ffffffbffffbg22/7g29/7g30/3bfffffffff77g22/eg11/",
  "77g41/bg43/bffffffffeg11/7g43/bg15/7ffbg19/bg212/bffffffbg10/bg71/3bg33/bfbg51/bg18/bb",
  "fffffff7g36/77g28/7g29/7g235/bffffbg83/33bfffffff7ffffffff7ffffbg23/7g16/77g35/6g21/7f",
  "f7g424/7fffffffffbg13/bg174/7fff7f7g20/bg14/bg214/bbbg196/7ffbg54/7g68/bg67/7f7g332/"]

/-- Packed bitset 72 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask72 : Nat := sunMask% [
  "g13/ag13/bg53/bg11/eg17/3fffffffffefffbg11/bg51/bg18/bg65/7g34/77g23/bg47/7g40/bbg120/",
  "bg11/bffffffffeg29/7f7g29/efffff7fff7ffbg19/bg77/eg134/bffffffbg10/bg59/eg11/3bfffffff",
  "ffbfbffffbg16/bfbg51/bg18/bbfffffff7g329/3ff3ffffffbg10/eg26/7ff7g50/7ffffffff7ffeg25/",
  "7g53/6g21/7ff7g47/7g278/eg14/ebg28/7g32/eg21/bfffffffbfffbfffffffffbfbg28/7g40/bfbg97/",
  "7ff7fff7f7g17/7g17/ag27/7f7g29/eff6g350/7ffbfffbg50/7g42/bfbg11/bg414/"]

/-- Packed bitset 73 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask73 : Nat := sunMask% [
  "g13/bfbg11/bg53/bg11/eg16/73fbg11/bg11/bg51/bfffffeg12/bg65/7fffffffff7g22/7ff7g23/bff",
  "ffbg13/bg28/7fffffffff7g30/3bg10/7ffffff7g70/bffffffeff7fffffff7g25/bffffffffeg29/7g41",
  "/7g22/bg77/eg134/bffffffbg10/bg59/eg11/3bfffffffffbfbffffbg16/bfbg51/bbg17/bbfffffff7g",
  "332/bffffbg12/eg29/7g40/37bfffffff7ffffffff7ffffbg23/7g53/7g21/7ff7g47/7g293/ebg28/7g2",
  "9/effeg21/bfffffffbfffbfffffffffbfbg28/7g143/7fff7f7fffffffff7fffffff7g17/ag27/7f7g29/",
  "effeg127/bg23/bbbg69/bfbg124/7g57/7g44/bg11/bg81/7g123/7g19/bbbg25/7g160/"]

/-- Packed bitset 74 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask74 : Nat := sunMask% [
  "g110/73g10/eaefffffffff672fffefffff77g16/7f7g27/6feffffaag15/73g22/73bg27/7f7g23/bffff",
  "ffffbf33g28/ag41/7g41/3g10/77fffffffffefefffffffffe776fffffffff77g15/777g28/7f6fffff6f",
  "ff77g129/eg74/effeffeg122/bfafffffffffefafffffffffaf33g10/7g46/ee7ff2f2fff7f77g116/7f7",
  "g21/7f7g27/7f7g35/7fffff7g237/effeffffffffeffeg26/7g31/7eff3fffff7f7fffffffff37g10/eff",
  "effffffff6g12/7g47/6f6ff2ff6g16/eg21/77f7fffeg24/77g27/777ffffffff7ff7fffffffff77g21/7",
  "6g59/effffff7fff7f7g11/eg105/3f2fffffffffefeeffffffff2f36g10/7g17/77g28/67ff6f66ffffbf",
  "ffffffff3g37/7g18/7g28/77ff3f3fffff3fffffffffbg36/7g43/bfff7ffff3ff3fff7f7fffffffff7g1",
  "1/eg10/26f2fffeg23/7f7g27/efeff2ff6fff7f7g346/bg11/37g28/77g64/bfffffffff76fffffefffff",
  "77g46/7g12/7g332/"]

/-- Packed bitset 75 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask75 : Nat := sunMask% [
  "g111/3g12/efffffffff672fffefffff7g17/7f7g27/6g24/3g22/73g30/7g32/bff7g28/eg321/eg205/e",
  "fffffffffefefffffffffbf33g58/e7ff3fffff7f77g116/7f7g21/7f7g27/7f7g41/7g237/effefffffff",
  "feffeg58/7fff3fffff7f7fffffffff3g11/effeg21/7g47/6f7g47/7g29/7g29/7ffffffff7g13/7g22/6",
  "g59/eg24/eg105/7f2g21/7f36g28/77g28/67ff7fffffffbfffffffff3g85/7fff3fffffff3fffffffffb",
  "g84/7ffff3g41/26f2fffeg23/7f7g32/3ff7g364/37g28/77g481/"]

/-- Packed bitset 76 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask76 : Nat := sunMask% [
  "g111/3g10/eg11/efafffeffffff7g16/7f7g27/efeg46/bg30/7g23/bffffffffbf37g28/eg83/bg237/e",
  "g77/eg125/bfafffffffffefeg11/bbg10/7g47/e7ff2f2fff7ff7g116/7g53/7f7g294/eg58/7eff7g17/",
  "3g84/7ffff3ff7g70/77g28/77ffffffff7ff7g10/7g82/eg130/bf2fffffffffefeg11/beg10/7g17/77g",
  "28/e7ffefefffffbfffffffff3g56/7g28/77ff3fbfffffbg94/7ffff7ff7fff7f7g21/eg11/efafffeg53",
  "/efeff2ff7g364/bg29/77g88/7g392/"]

/-- Packed bitset 77 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask77 : Nat := sunMask% [
  "g111/3g11/bg10/776fffefffff7g17/7f7g27/6fffffffag39/77g30/7g32/bg31/ag41/7g53/7g11/eff",
  "fffffffe776fffffffff7g16/7f7g28/7fffffff7g212/effeg124/eg11/afffffffffef77g59/7ff2ffff",
  "f7f77g116/7g23/7f7g27/7f7g41/7g249/effeg62/3fffff7f7fffffffff3g36/7g47/6ffffaffeg41/7g",
  "29/7g29/7g22/7g82/eg24/eg105/7f2g21/6f76g28/77g29/7ff6ff6g14/3g89/bfffffff3fffffffffbg",
  "84/7ffff7g41/67f6fffeg58/2ff6fff7f7g346/bg11/77g511/"]

/-- Packed bitset 78 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask78 : Nat := sunMask% [
  "g110/73g10/eg17/effffff7g16/7f7g27/6feg77/7g32/bg31/eg94/77g11/eg39/7f7g30/efffff7fff7",
  "7g204/effeffeg122/bfag11/eg23/7g48/7ff2fffff7f77g116/7f7g51/7f7g41/7g312/eff7fffff7f7f",
  "ffffffff37g83/7ffff3ff7g45/eg24/77g27/7f7g21/77g82/eg132/2g54/7g29/7ffeg17/3g37/7g48/7",
  "ffbfffffff3fffffffffbg80/bfff7ffff3ff3fffff7fffffffff7g11/eg17/eg58/2g487/7g59/7g332/"]

/-- Packed bitset 79 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask79 : Nat := sunMask% [
  "g110/73g13/bg10/bbfffffffff7g41/bffff73g12/bg34/bfbg28/7ffffffff77g13/bffffffff3f33bg2",
  "6/eag10/efag29/7fffffffff7g24/afbff73bfffffffff77g22/efag38/bg17/27f6ff3ff3bff77g10/6f",
  "fbg11/bffffffffeffbg26/7g37/7bff7f7g20/ag71/efffffeg126/eg10/efffbg10/bg27/7g28/27f6ff",
  "2ffffffff3bfffffffffbfbg21/bfbg26/7g24/bbg16/73bfffffff7f7g95/7g239/bfbg10/eg26/7ff7g2",
  "6/6ff6ff6fffff7f77ffffffff7g13/bg23/7g47/bfff3f77g69/777g26/7777g237/72fbfffffffefeg11",
  "/bebfffffffff7g18/7fffffffff7g17/7e7ffafefffffbfffffffff7fffbfffffffbfffbfffffffffbfbf",
  "ffffffff7g15/7ff7ffffffff7g17/3f37ff3fbfbfff3fbg92/7f7ff7ff7fff7f7fffffffff7g25/ag56/e",
  "ffeffag127/ag23/bbbg37/bg23/efffbfffbfbg127/bfbfbfffffffffbg39/b7g16/bfbfffbg33/bg81/7",
  "g143/bbbg25/7g29/b73g128/"]

/-- Packed bitset 80 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask80 : Nat := sunMask% [
  "g110/73g35/7g126/7g23/bffffffffbffbg106/bfffffbg10/77g84/eff3ff3fff7g130/eg77/eg137/eg",
  "74/eg11/7g10/bg52/7g25/bg17/7ffffffff7g377/7ff7g29/eg11/7ffffffff7g37/7g53/77g69/777g2",
  "78/eg44/7g32/ag29/bg44/7g32/bfbfffffbg99/7ff7fff7f7fffffffff7g85/effag880/"]

/-- Packed bitset 81 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask81 : Nat := sunMask% [
  "g110/73g13/bg63/bfffff7g78/7ffffffff77g22/bfffbg27/bg42/7fffffffff7g24/bfbfff3bg10/7g8",
  "4/eff3ffbbfff7g10/7ffbg11/bg38/7g38/bff7g22/bg219/bg70/eg11/3bfffffffffbg52/7g24/bbg16",
  "/7bffffffff7g380/7g29/6g11/7ffffffff7g162/7f7g28/77g237/7ffbg52/7fffffffff7g19/7ffbg21",
  "/bfffffffbfffbg40/7g28/77ffbfbfbfff3fbg94/7fffffffff7f7fffffffff7g85/effbg127/ag63/bg3",
  "1/bfbg131/bg50/7g56/bg81/7g171/7g31/7g128/"]

/-- Packed bitset 82 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask82 : Nat := sunMask% [
  "g110/73g35/7g46/7g79/7g32/bg31/eg77/afffff3g11/7g84/effbff3ffff7g129/eg77/eg137/eg77/3",
  "ffffffff7g116/7f7g95/7g312/eff6fffff7g11/7g89/3ff7g69/777g27/777g238/2fffffffffefeg23/",
  "7g18/7g28/e7ffefeg15/7g37/7g15/7g31/77ffbfbfffff3g94/7ffff7ff7fff7f7fffffffff7g88/ag54",
  "7/7g171/7g30/77g128/"]

/-- Packed bitset 83 in the quad geo3r11pos z certificate. -/
noncomputable def certificateQuadGeo3R11PosZMask83 : Nat := sunMask% [
  "g110/73g35/7g41/bg84/7fffffffff7g22/bg31/bg52/7g29/73g11/7g63/bg20/eff3ff3ffff7g10/7g5",
  "3/7g41/7g238/eg74/eff7g19/bg95/77ffffffff7g380/7g29/6g11/7ffffffff7g162/7f7g28/77g237/",
  "7g10/eg44/7fffffffff7g19/7ffbg103/77ffbfbfffff3g106/7f7fffffffff7g85/effbg408/7g342/7g",
  "128/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R11PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R11PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R11PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R11PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R11PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R11PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R11PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R11PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R11PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R11PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R11PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R11PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R11PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R11PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R11PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R11PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R11PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R11PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R11PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R11PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R11PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R11PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R11PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R11PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R11PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R11PosZMask25
private noncomputable def m25 : Nat := (sunMask% ["g3240/"])
private noncomputable def m26 : Nat := certificateQuadGeo3R11PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo3R11PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo3R11PosZMask28
private noncomputable def m29 : Nat := (sunMask% ["g3240/"])
private noncomputable def m30 : Nat := (sunMask% ["g3240/"])
private noncomputable def m31 : Nat := certificateQuadGeo3R11PosZMask29
private noncomputable def m32 : Nat := certificateQuadGeo3R11PosZMask30
private noncomputable def m33 : Nat := certificateQuadGeo3R11PosZMask31
private noncomputable def m34 : Nat := certificateQuadGeo3R11PosZMask32
private noncomputable def m35 : Nat := certificateQuadGeo3R11PosZMask33
private noncomputable def m36 : Nat := certificateQuadGeo3R11PosZMask34
private noncomputable def m37 : Nat := certificateQuadGeo3R11PosZMask35
private noncomputable def m38 : Nat := certificateQuadGeo3R11PosZMask36
private noncomputable def m39 : Nat := certificateQuadGeo3R11PosZMask37
private noncomputable def m40 : Nat := certificateQuadGeo3R11PosZMask38
private noncomputable def m41 : Nat := certificateQuadGeo3R11PosZMask39
private noncomputable def m42 : Nat := certificateQuadGeo3R11PosZMask40
private noncomputable def m43 : Nat := certificateQuadGeo3R11PosZMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo3R11PosZMask42
private noncomputable def m44 : Nat := certificateQuadGeo3R11PosZMask43
private noncomputable def m45 : Nat := certificateQuadGeo3R11PosZMask44
private noncomputable def m46 : Nat := certificateQuadGeo3R11PosZMask45
private noncomputable def m47 : Nat := certificateQuadGeo3R11PosZMask46
private noncomputable def m48 : Nat := certificateQuadGeo3R11PosZMask47
private noncomputable def m49 : Nat := certificateQuadGeo3R11PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo3R11PosZMask49
private noncomputable def m51 : Nat := certificateQuadGeo3R11PosZMask50
private noncomputable def m52 : Nat := certificateQuadGeo3R11PosZMask51
private noncomputable def m53 : Nat := certificateQuadGeo3R11PosZMask52
private noncomputable def m54 : Nat := certificateQuadGeo3R11PosZMask53
private noncomputable def m55 : Nat := certificateQuadGeo3R11PosZMask54
private noncomputable def m56 : Nat := certificateQuadGeo3R11PosZMask55
private noncomputable def m57 : Nat := certificateQuadGeo3R11PosZMask56
private noncomputable def m58 : Nat := certificateQuadGeo3R11PosZMask57
private noncomputable def m59 : Nat := certificateQuadGeo3R11PosZMask58
private noncomputable def m60 : Nat := certificateQuadGeo3R11PosZMask59
private noncomputable def m61 : Nat := certificateQuadGeo3R11PosZMask60
private noncomputable def m62 : Nat := certificateQuadGeo3R11PosZMask61
private noncomputable def m63 : Nat := certificateQuadGeo3R11PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo3R11PosZMask63
private noncomputable def m65 : Nat := certificateQuadGeo3R11PosZMask64
private noncomputable def m66 : Nat := certificateQuadGeo3R11PosZMask65
private noncomputable def m67 : Nat := certificateQuadGeo3R11PosZMask66
private noncomputable def m68 : Nat := certificateQuadGeo3R11PosZMask67
private noncomputable def m69 : Nat := certificateQuadGeo3R11PosZMask68
private noncomputable def m70 : Nat := certificateQuadGeo3R11PosZMask69
private noncomputable def m71 : Nat := certificateQuadGeo3R11PosZMask70
private noncomputable def m72 : Nat := certificateQuadGeo3R11PosZMask71
private noncomputable def m73 : Nat := certificateQuadGeo3R11PosZMask72
private noncomputable def m74 : Nat := certificateQuadGeo3R11PosZMask73
private noncomputable def m75 : Nat := certificateQuadGeo3R11PosZMask74
private noncomputable def m76 : Nat := certificateQuadGeo3R11PosZMask75
private noncomputable def m77 : Nat := certificateQuadGeo3R11PosZMask76
private noncomputable def m78 : Nat := certificateQuadGeo3R11PosZMask77
private noncomputable def m79 : Nat := certificateQuadGeo3R11PosZMask78
private noncomputable def m80 : Nat := certificateQuadGeo3R11PosZMask79
private noncomputable def m81 : Nat := certificateQuadGeo3R11PosZMask80
private noncomputable def m82 : Nat := certificateQuadGeo3R11PosZMask81
private noncomputable def m83 : Nat := certificateQuadGeo3R11PosZMask82
private noncomputable def m84 : Nat := certificateQuadGeo3R11PosZMask83

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [25267, 28294, 27261, 75779, 20123, 240039, 35161, 32245, 69957, 8212, 35596, 32265, 224023,
    31671, 51668, 20278, 35536, 25542, 51731, 75860, 204107, 20549, 109783, 184931, 49482, 108560,
    49503, 27455, 206334, 70270, 224059, 76937, 70190, 115933, 49915, 82259, 188992, 26031, 79843,
    76730, 20529, 214116, 70060, 228200, 59159, 95173, 80407, 31710, 166065, 33510, 92796, 20720,
    121675, 59460, 157550, 145186, 8656, 20569, 33486, 9026, 109896, 207944, 211163, 91315, 47427,
    100621, 77124, 9527, 82419, 203490, 131107, 1559, 47968, 150834, 153997, 94456, 184923,
    151325, 20678, 50143, 9937, 45932, 71103, 1342, 76031, 32784, 85587, 92394, 71087, 35894,
    52820, 60271, 95132, 25967, 75084, 203272, 36747, 194201, 70923, 39796, 116360, 229215,
    217479, 154648, 213082, 9586, 74874, 10036, 38930, 76807, 205998, 1022, 1142, 26337, 137819,
    52482, 45984, 121736, 29133, 219240, 28971, 52926, 48064, 188957, 229259, 230402, 80472, 9297,
    60124, 76118, 82928, 193693, 61286, 29241, 92584, 3419, 79888, 3581, 50919, 1971, 181919,
    110452, 11688, 143067, 75244, 13018, 26000, 85801, 54343, 129119, 50971, 71316, 181683, 61484,
    77532, 30137, 137799, 32470, 77840, 83436, 49997, 75184, 60757, 77423, 3208, 84932, 166194,
    60949, 136294, 27602, 180270, 135861, 156896, 257714, 136668, 74938, 120407, 120061, 75353,
    130575, 194249, 46067, 40586, 60657, 71561, 83680, 237799, 278136, 63242, 63251, 124761,
    78173, 12345, 112350, 4157, 77702, 81116, 78233, 63507, 61792, 246027, 37102, 124821, 263444,
    77395, 189273, 41179, 29478, 189743, 21747, 229474, 11053, 230436, 129893, 48756, 189719,
    61082, 235022, 271527, 26214, 21944, 29047, 224555, 54656, 13204, 230484, 192840, 199239,
    54865, 77283, 53803, 142296, 124106, 72800, 95662, 241739, 122609, 111533, 224482, 37510,
    124394, 299016, 224670, 12259, 194314, 81020, 194425, 78153, 63353, 129011, 22683, 239492,
    111652, 72842, 257007, 117309, 77663, 21976, 77670, 72197, 36031, 4286, 194346, 131962,
    132065, 175363, 146446, 175377, 22797, 37670, 46431, 297726, 12640, 193698, 246155, 48180,
    27932, 147284, 12721, 4487, 41130, 87114, 182344, 22119, 87174, 158154, 26576, 30095, 26607,
    131328, 128337, 74973, 86352, 95342, 85968, 306450, 54714, 80678, 290722, 79971, 63814,
    240445, 53966, 131881, 40654, 46153, 131895, 22633, 158628, 13432, 131704, 22699, 107941,
    63433, 151636, 136840, 83766, 21605, 147172, 186068, 138776, 237764, 194358, 223096, 121787,
    124798, 72212, 80012, 47690, 242228, 104929, 246319, 208372, 49110, 136272, 292846, 54185,
    55666, 13751, 317855, 204438, 166567, 86371, 93629, 205063, 212594, 108915, 217534, 137848,
    111451, 86047, 23502, 189958, 224812, 120759, 33915, 81140, 104875, 265572, 55476, 118372,
    232340, 112682, 180311, 230973, 155069, 5175, 92883, 319368, 274318, 75632, 30799, 105786,
    176004, 232719, 244081, 64527, 188985, 142599, 64588, 185542, 190643, 194517, 190009, 14448,
    159300, 186339, 64645, 194550, 164231, 5332, 214788, 324270, 64760, 105947, 329671, 188570,
    176244, 33046, 264062, 108178, 30935, 78427, 318174, 42266, 164328, 106183, 188600, 152925,
    237206, 300631, 65550, 23987, 137537, 103695, 76355, 94288, 320287, 319852, 46576, 125402,
    73404, 200712, 191931, 314446, 172863, 191971, 322884, 312193, 66110, 133176, 310241, 194768,
    139777, 194809, 265661, 136851, 254654, 235330, 136371, 125715, 261163, 312242, 194860,
    319221, 133270, 221961, 82146, 198228, 194905]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [220347, 240304, 318007, 93187, 236334, 6299, 143526, 84364, 280295, 125929, 236337, 66531,
    43157, 194965, 43271, 287809, 81532, 245828, 215125, 136874, 264327, 216654, 311425, 302403,
    142013, 312941, 195020, 197981, 294185, 195062, 254737, 195113, 203886, 193413, 16001, 279205,
    220476, 195146, 66929, 6853, 187189, 67029, 195200, 88716, 94051, 309316, 88766, 43729,
    136014, 322338, 81574, 130149, 195263, 24522, 267291, 43895, 126423, 149121, 7060, 195328,
    288453, 113595, 113627, 149172, 324821, 239687, 94965, 170715, 133850, 293497, 56930, 195359,
    89016, 113750, 133893, 197342, 289442, 126550, 95765, 73770, 268564, 133993, 195434, 184719,
    16605, 307145, 224006, 326121, 275226, 57095, 270113, 57147, 195504, 188714, 57294, 201592,
    292263, 289554, 182953, 222970, 258337, 48204, 212771, 153404, 195622, 185458, 155858, 305692,
    319266, 183068, 134355, 284007, 121906, 195638, 140925, 7624, 300957, 197387, 68103, 81641,
    195756, 38291, 291220, 195769, 121121, 285694, 164939, 195814, 260706, 301076, 262628, 202014,
    114763, 324861, 327097, 121184, 134648, 121960, 68405, 202136, 195893, 117844, 190972, 127234,
    33145, 299249, 325195, 311228, 68835, 127383, 31492, 162356, 68928, 58507, 325930, 190393,
    127596, 162462, 127625, 162465, 184281, 298985, 188101, 217655, 243691, 78918, 150034, 196079,
    196092, 90817, 45159, 284146, 69287, 38621, 184307, 196122, 265068, 79033, 196186, 239230,
    241322, 196204, 239883, 329442, 243776, 234671, 245388, 19510, 251665, 69457, 35046, 302964,
    99921, 183468, 316759, 188240, 91013, 297511]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [25250, 8100, 74544, 39161, 69911, 228157, 74533, 32213, 49809, 69930, 8152, 51, 25348, 58968,
    115816, 8268, 28368, 69974, 82185, 212, 59112, 76661, 8382, 76712, 59060, 38858, 184423,
    59100, 49443, 184056, 168016, 79247, 59014, 20589, 25519, 32712, 79299, 25596, 76700, 82789,
    213535, 51910, 74649, 59443, 70369, 154505, 8677, 240180, 74739, 175181, 129822, 31818, 35133,
    219223, 39401, 38880, 141217, 76761, 71036, 27415, 369, 39493, 39315, 35878, 9190, 75928,
    110237, 59137, 36544, 59484, 47713, 36607, 60239, 217559, 84808, 52398, 70764, 145393, 74848,
    76970, 104503, 59232, 206338, 144179, 123886, 207725, 59742, 1588, 71703, 60058, 28793, 60459,
    79350, 59955, 52994, 146872, 120354, 60373, 208104, 102404, 52940, 168348, 9012, 70971,
    145684, 76862, 193249, 59898, 71048, 110036, 154347, 181584, 287165, 95230, 54358, 198056,
    138333, 11135, 36773, 186009, 169549, 199726, 188520, 50881, 244798, 52467, 217982, 198811,
    70445, 151076, 76953, 80522, 197033, 92838, 119849, 77939, 77206, 79711, 198434, 72572,
    135946, 198085, 122504, 71864, 74946, 76267, 80315, 181898, 109449, 230248, 13867, 261659,
    124936, 63897, 29889, 124456, 63398, 203650, 37733, 12681, 213622, 147694, 108649, 71600,
    3003, 203676, 71660, 49523, 1346, 82911, 118198, 61884, 61196, 32495, 181970, 10288, 60533,
    173812, 131402, 124046, 91267, 156878, 77930, 259510, 198037, 197082, 137303, 197066, 29543,
    71829, 61392, 165517, 2300, 46055, 232036, 251895, 152109, 75402, 154100, 240237, 33745,
    191254, 179243, 95538, 116523, 118721, 100786, 55873, 12029, 138617, 86445, 237114, 54851,
    83600, 214340, 116620, 184577, 80730, 30412, 158782, 124344, 37048, 30466, 111581, 111062,
    77622, 4951, 40772, 4252, 79907, 232509, 2893, 40893, 188496, 117421, 266763, 151704, 260798,
    147677, 112542, 22052, 11553, 4497, 72339, 158491, 263914, 78357, 109143, 65055, 318155,
    78437, 254381, 198172, 319143, 133105, 88154, 142633, 88300, 66378, 267117, 140105, 133461,
    133477, 193641, 265448, 88633, 197819, 67068, 280125, 67263, 325119, 135611, 56863, 149156,
    160951, 78688, 161236, 16635, 275248, 57398, 95099, 228692, 68009, 34794, 313735, 198359,
    210221, 68277, 121141, 303517, 231657, 308372, 68532, 142799, 162594, 69349, 74268, 316448,
    279408]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [35563, 33452, 198009, 76677, 20638, 513, 25370, 168000, 70117, 48399, 253908, 145236, 240087,
    79589, 74622, 290301, 59497, 59724, 70958, 70025, 32330, 33269, 32438, 70086, 79644, 70799,
    71919, 35230, 79214, 9145, 109973, 228248, 241837, 137784, 76789, 59977, 221726, 246087,
    138260, 105176, 172120, 183782, 236033, 28348, 31886, 102653, 20444, 52688, 82957, 70693,
    91476, 79923, 32374, 21062, 79649, 143050, 240129, 77445, 168100, 135340, 10160, 185090,
    124889, 120726, 54992, 208541, 86588, 111026, 22651, 123242, 75546, 120778, 11495, 63535,
    13581, 3057, 132578, 298027, 219989, 274479, 320248, 276618, 257224, 191108, 135752, 167916,
    38597]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47150, 198009, 95478, 35865, 76677, 20638, 28432, 70117, 48399, 253908, 290301, 109863, 240087,
    59497, 59358, 59724, 70958, 256875, 70025, 74622, 317, 94160, 203342, 70814, 25756, 138260,
    32876, 28348, 35216, 70086, 70870, 228248, 77049, 76789, 246087, 71919, 105176, 172120,
    183782, 13720, 52688, 76130, 91476, 120634, 197459, 79649, 181716, 59977, 143050, 207179,
    86803, 221726, 240215, 154680, 10160, 185090, 26728, 124889, 86431, 208541, 86588, 91664,
    111026, 55160, 197632, 22651, 72172, 75546, 179147, 165756, 63535, 13581, 62921, 3057, 148132,
    276618, 257224, 303127, 43001, 321036, 263309, 67961, 69408]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [13, 58943, 58955, 35563, 138001, 231, 79199, 109923, 51700, 76677, 513, 47163, 25370, 253908,
    59358, 74614, 145236, 197453, 70025, 79644, 109863, 70799, 32330, 32438, 102653, 141248,
    232071, 138260, 8293, 236033, 31886, 33269, 20484, 79214, 21233, 82957, 70693, 137784, 21062,
    79649, 4782, 50198, 11766, 261096, 121506, 124889, 120726, 197216, 53810, 11495, 27915,
    130029, 79477, 159768, 135752]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 20202, 138001, 231, 35865, 79199, 109923, 76677, 70117, 47163, 20459, 253908, 32438,
    109863, 47966, 32330, 59358, 70025, 94160, 35216, 70086, 203342, 241837, 197459, 154680,
    13720, 79317, 59120, 197453, 21233, 70693, 39604, 91476, 52907, 214269, 71261, 207179, 50198,
    221726, 61972, 120726, 53810, 208541, 86588, 91664, 111026, 41772, 27915, 183782, 3057,
    257224, 87972, 112872, 303127, 286244]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [13, 25250, 74544, 35113, 32213, 79160, 69930, 8152, 51, 35865, 58966, 25348, 138001, 59104,
    28368, 49443, 25394, 115816, 76712, 165415, 35216, 118525, 38858, 49461, 8382, 59060, 95478,
    79297, 76661, 234882, 47966, 20459, 184056, 51910, 82789, 25596, 25519, 28432, 70117, 76821,
    8813, 59358, 283515, 231197, 39493, 253908, 8450, 552, 52398, 70958, 197459, 74649, 70086,
    122021, 110237, 71036, 369, 48037, 39401, 70764, 46200, 141217, 70425, 80269, 59726, 59742,
    91476, 59232, 203342, 120634, 228248, 75943, 110651, 94160, 47150, 50881, 70870, 47721, 76130,
    151076, 221726, 54358, 52994, 198056, 74848, 52940, 198811, 207725, 25756, 116813, 145684,
    76862, 52907, 793, 193249, 81925, 60239, 82468, 92838, 197082, 135946, 174859, 91542, 154680,
    36773, 283541, 37733, 183782, 145393, 31833, 28793, 60509, 308523, 143776, 185712, 197033,
    76201, 91267, 95307, 77938, 146775, 72572, 138333, 71829, 131321, 46055, 61972, 61997, 86431,
    12019, 72723, 116620, 80730, 158782, 93727, 46438, 46458, 197609, 97633, 72339, 169185, 3057,
    13720, 59696, 9012, 39508, 77138, 59898, 60058, 61884, 61196, 203410, 207179, 131382, 156878,
    77930, 77059, 52962, 137303, 61392, 61468, 110907, 76267, 228396, 95538, 54755, 131488,
    172475, 13168, 83600, 277310, 63782, 13867, 208541, 87237, 76283, 30412, 91664, 124344, 37048,
    72828, 97256, 111026, 143162, 77583, 185823, 248840, 29889, 152344, 62549, 197109, 193507,
    229455, 2893, 40893, 111192, 100988, 188496, 186115, 266763, 296875, 62790, 124550, 33966,
    120809, 93819, 4497, 141427, 41537, 46493, 169160, 158483, 54224, 281669, 176029, 307713,
    197706, 179517, 148132, 254381, 109696, 193599, 319207, 87972, 88009, 133105, 244929, 212661,
    288413, 287775, 142633, 303127, 140038, 88522, 43001, 140105, 286244, 193641, 265448, 279694,
    293348, 177065, 309582, 192313, 197813, 67068, 250751, 67136, 258226, 247018, 160951, 161236,
    38223, 57398, 95099, 228692, 210221, 218148, 227197, 308372, 142799, 317790, 318100]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [74524, 228157, 69911, 198009, 49809, 82185, 20589, 75801, 69974, 8268, 59443, 317, 35133,
    32712, 59199, 8816, 168016, 35878, 36607, 123886, 36544, 51945, 39315, 8930, 9178, 76970,
    75928, 211904, 80273, 154347, 84808, 129822, 59484, 9234, 38880, 76761, 71703, 80522, 11135,
    261659, 188520, 204206, 28853, 150894, 31818, 74828, 70814, 144179, 240180, 82911, 71048,
    60459, 4782, 100737, 61203, 26436, 124046, 53399, 214340, 111581, 86073, 199726, 203650,
    112542, 307576, 55551, 260736, 71660, 75016, 324907, 317921, 81456, 66378, 267117, 140423,
    280125, 67219, 321036, 272923, 16635, 295959, 68544]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [74524, 35178, 47591, 69987, 75801, 28306, 20336, 8268, 25494, 317, 85196, 59441, 35133, 118955,
    51929, 59137, 59199, 231911, 706, 85583, 48089, 75928, 211904, 166059, 54305, 3380, 411,
    51945, 59484, 92413, 38880, 71703, 75960, 214269, 26436, 151517, 30396, 203630, 49027, 204206,
    31818, 96241, 59693, 48479, 70814, 9178, 27572, 80522, 77002, 33319, 100739, 61203, 137208,
    75254, 53399, 182086, 13109, 94678, 86414, 123240, 72853, 86073, 86094, 203651, 138806,
    307576, 71660, 75016, 132257, 237995, 87802, 242404, 205266, 190125, 317921, 66378, 133504,
    67219, 321036, 212007, 272923, 197516, 278747]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [74524, 20202, 228157, 69911, 25827, 82185, 20589, 47163, 75801, 118955, 79199, 231, 219223,
    213535, 8268, 32712, 35133, 168016, 32438, 36607, 39315, 31818, 35878, 38880, 71048, 154347,
    151517, 84808, 9232, 27572, 76761, 71703, 46236, 80522, 60459, 214269, 3380, 146872, 214340,
    261659, 12673, 188520, 213622, 213385, 203676, 129822, 59484, 185651, 206338, 74828, 217982,
    100739, 173812, 50198, 122504, 251895, 237114, 111581, 41772, 203650, 112542, 71660, 267117,
    6333, 280125, 136416, 149156, 226627, 16635]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [94137, 74524, 20202, 228157, 35178, 75801, 69987, 28306, 47163, 47591, 317, 25827, 25494,
    25822, 59137, 231911, 35878, 92538, 118955, 51929, 39315, 211904, 51945, 129822, 185651,
    214269, 50198, 54305, 11135, 84808, 9232, 9178, 38880, 77002, 100739, 26436, 86803, 151997,
    13109, 13451, 175703, 203651, 138806, 87074, 208410, 30655, 71660, 190125, 136416, 197516,
    226627, 16635, 243446]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [13, 8100, 69911, 32213, 228157, 20202, 20169, 69930, 8152, 58955, 25348, 58968, 8177, 115816,
    28368, 27300, 47163, 138001, 59060, 38858, 51700, 184056, 231, 76745, 69974, 25519, 102561,
    36544, 20459, 109923, 76677, 32712, 20589, 29085, 82789, 79644, 59358, 74649, 203217, 76661,
    20484, 369, 175181, 36502, 283515, 84812, 109863, 82658, 8251, 184423, 219223, 39315, 39401,
    31818, 35878, 76761, 110139, 32330, 196922, 145236, 197453, 32438, 217672, 141248, 206338,
    38880, 141217, 70025, 28467, 138134, 1033, 74848, 71048, 154347, 21130, 232071, 131132, 82911,
    28793, 110036, 169549, 25423, 32769, 60373, 21233, 208104, 145393, 39604, 9012, 203300, 93342,
    60933, 198056, 168100, 186009, 27915, 105371, 77372, 70661, 198811, 20834, 70693, 9190, 70971,
    46236, 60058, 118198, 197013, 32495, 131382, 21732, 131402, 235720, 50198, 259510, 119849,
    23001, 197046, 77059, 277437, 173838, 261556, 116846, 221671, 26540, 11097, 154680, 257426,
    71829, 94617, 71864, 61413, 165517, 2300, 35925, 76267, 251895, 261096, 163368, 214340,
    240157, 13846, 55940, 72114, 32985, 151704, 203650, 112542, 12681, 147694, 74989, 269371,
    41526, 78256, 77792, 199422, 50881, 47396, 109973, 80522, 28768, 142878, 214269, 168380,
    181970, 29497, 102048, 29177, 72572, 129881, 197066, 29543, 61946, 136084, 74946, 280322,
    61972, 61997, 129907, 121506, 95538, 116523, 118721, 123182, 12029, 237114, 129003, 83600,
    117088, 197216, 116620, 313488, 72751, 222668, 76283, 30386, 80730, 13278, 158782, 124344,
    37048, 11469, 111581, 124936, 77622, 78191, 13484, 180981, 175703, 128369, 111772, 117421,
    130005, 79722, 33942, 199726, 130029, 13592, 63551, 4419, 63552, 174011, 118630, 46493,
    158491, 203676, 63715, 71660, 131785, 42284, 252803, 159768, 200624, 198172, 196576, 190143,
    133105, 218596, 142633, 197257, 197276, 267117, 284388, 266318, 88436, 209428, 95409, 140105,
    196668, 15683, 317154, 129759, 187152, 196693, 195240, 223760, 280125, 328381, 324941, 121002,
    292769, 6904, 155762, 82602, 136447, 149156, 177382, 197356, 78688, 181322, 113967, 16635,
    134143, 134156, 34794, 268939, 122912, 303250, 231657, 303309, 44692, 38323, 149821, 308372,
    84699, 142799]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [58943, 74544, 25250, 35563, 49809, 236033, 51, 8258, 82185, 25370, 49443, 212, 76953, 74749,
    28307, 35133, 203211, 82957, 52940, 59742, 110237, 37733, 59014, 76712, 33269, 102653, 212065,
    52467, 36607, 143748, 71703, 76862, 224220, 92838, 54358, 79477, 72339, 59484, 79214, 102404,
    49523, 144179, 151076, 22166, 76970, 145684, 84770, 79350, 60541, 110679, 290788, 259532,
    232036, 120726, 53810, 101730, 188520, 4497, 3003, 112704, 133461, 136416, 220723, 313041,
    68009, 217852]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [58943, 74544, 25250, 49809, 35865, 79160, 51, 8258, 59112, 212, 26319, 49443, 74739, 45747,
    253908, 36607, 27415, 76712, 59232, 59742, 59898, 110237, 241837, 128980, 37733, 94160,
    102653, 145684, 76862, 71036, 79350, 92838, 54358, 188520, 79477, 72339, 169185, 144179,
    76130, 151076, 76970, 52907, 61196, 207179, 197082, 232036, 172467, 120726, 13867, 112554,
    4497, 72313, 87972, 88300, 286244, 261293, 193641, 136416, 238611, 68009]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [58943, 74544, 198456, 192622, 27276, 25334, 32295, 25370, 212, 74749, 51927, 28307, 203211,
    25814, 59484, 79214, 82949, 76858, 110237, 39704, 279476, 79317, 102653, 49523, 143748, 52907,
    224220, 21070, 77389, 120327, 38975, 271073, 34368, 79477, 62921, 49458, 207917, 59823, 70883,
    52803, 36607, 151076, 76970, 104479, 84770, 204644, 110214, 124207, 22974, 60541, 144075,
    232008, 123942, 61963, 110679, 95491, 120726, 117044, 172550, 101730, 13377, 232509, 12614,
    22808, 112554, 112704, 320959, 5837, 233200, 112872, 128510, 186831, 240715, 281911, 133461,
    136384, 133807, 136416, 7143, 113829, 220723, 313041]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [58943, 35865, 79160, 236033, 27276, 32295, 45747, 32675, 102338, 74739, 25814, 253908, 25710,
    241837, 128980, 28432, 102653, 143748, 204644, 120327, 60698, 92838, 40041, 11892, 271073,
    79477, 62921, 203211, 207917, 8448, 28710, 27717, 52907, 84770, 53151, 60985, 123944, 232104,
    290788, 304934, 95491, 172467, 117044, 54887, 103299, 101730, 246273, 30570, 12614, 112554,
    282859, 4497, 72313, 285392, 15132, 233200, 56149, 88457, 281911, 307476, 274693, 282050,
    133807, 136416, 241474, 126943, 268582, 31301]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 35113, 228157, 20202, 8152, 79160, 58955, 35865, 25348, 27300, 115816, 277972, 28368,
    138001, 47163, 47966, 59060, 38858, 79199, 26319, 49461, 231, 20459, 33221, 184056, 31900,
    82791, 32712, 32438, 8251, 59344, 8813, 94160, 45747, 51870, 74649, 95143, 84808, 59137,
    253908, 175181, 197459, 31744, 109863, 80432, 25423, 39315, 185651, 35878, 185625, 110139,
    241837, 196339, 70425, 157563, 39580, 9232, 76130, 9826, 120327, 59545, 74828, 141217, 46236,
    151997, 59120, 28710, 77372, 21233, 206338, 59689, 145393, 27572, 9012, 70971, 123813, 35241,
    60058, 47238, 50198, 77938, 193453, 50881, 96241, 70693, 52907, 77138, 104483, 82911, 60698,
    101749, 92838, 40041, 23001, 196377, 207350, 174859, 154680, 94617, 122505, 61413, 198647,
    47396, 198811, 20834, 39508, 93342, 80566, 214269, 168380, 60509, 207179, 185712, 76201,
    60933, 102781, 53151, 259510, 137303, 196410, 11135, 22373, 61972, 35925, 228396, 251895,
    61997, 11892, 95499, 117044, 240157, 3908, 175703, 296875, 203650, 112542, 185968, 41526,
    213385, 208410, 52932, 91212, 185701, 1965, 72487, 280372, 167290, 29497, 91267, 123944,
    95634, 12029, 172467, 237114, 189253, 54887, 72723, 313488, 119211, 163634, 63168, 55940,
    76283, 72785, 30386, 103274, 63231, 158782, 124344, 237809, 3890, 142730, 46138, 111581,
    48672, 280491, 50224, 41772, 47507, 175522, 248840, 29889, 78191, 62549, 185946, 97403, 13529,
    32985, 79723, 259320, 13564, 194375, 147694, 97633, 282859, 167277, 121659, 62858, 259639,
    4497, 118630, 72313, 94727, 46493, 190632, 158491, 169185, 199422, 71660, 14543, 208955,
    196476, 176236, 196506, 98591, 285392, 198172, 15132, 257224, 87972, 65947, 196576, 190143,
    88300, 197257, 252864, 245243, 273586, 303127, 196604, 267117, 325347, 88457, 209428, 307476,
    300737, 314816, 321597, 140038, 283730, 56458, 309400, 267186, 196645, 267211, 186867, 286244,
    196668, 125900, 15683, 317154, 113133, 125967, 193641, 196672, 180817, 250586, 274097, 187152,
    196693, 67052, 275036, 250751, 280125, 282050, 325105, 149156, 160951, 113736, 122843, 181322,
    299953, 89213, 134158, 222043, 297250, 317867, 157297, 227066, 44692, 243446, 218148, 68532,
    31396]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [74544, 25250, 8100, 69911, 69930, 32213, 51, 118955, 109923, 49443, 76712, 35216, 20589, 59232,
    118525, 283515, 76761, 25596, 48037, 59742, 76661, 25519, 70086, 70556, 39401, 31818, 74848,
    36607, 71036, 71048, 128980, 70117, 369, 219223, 122021, 38880, 91476, 76862, 59898, 82468,
    221726, 198056, 37733, 32330, 196922, 203342, 131132, 151076, 9190, 145684, 80522, 144446,
    154347, 118198, 197033, 95307, 72581, 138333, 261659, 33966, 8450, 208104, 207725, 39604,
    25756, 81925, 28793, 102048, 147458, 197046, 135946, 85781, 197066, 29543, 71829, 61392,
    30070, 165517, 198105, 261096, 95538, 116523, 54851, 83600, 197216, 116620, 13867, 208541,
    92596, 80730, 13278, 72114, 124936, 193507, 130587, 72339, 183782, 88211, 142633, 250372,
    197775, 274693, 140105, 67068, 286262, 136416, 238611, 212007, 57398, 228692, 308372, 142799]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [94137, 25250, 74544, 74524, 51, 69987, 32213, 35178, 59104, 118955, 95478, 58966, 28432, 47591,
    118525, 27364, 552, 39789, 49514, 39401, 283515, 25596, 79297, 25822, 70556, 52042, 59742,
    28306, 369, 122021, 48448, 110237, 71036, 128980, 198056, 76661, 92324, 25519, 8450, 48037,
    59898, 221726, 31680, 70117, 47150, 59232, 35216, 70086, 39279, 52369, 74848, 207725, 27735,
    91476, 116813, 76862, 80811, 91542, 138333, 253544, 108031, 37733, 203342, 80269, 47356,
    38880, 25756, 28793, 118199, 100739, 131794, 151854, 95307, 135946, 23102, 198105, 95538,
    63105, 53824, 208541, 92596, 80730, 248308, 72828, 3985, 13451, 193507, 229451, 46438, 193751,
    124550, 33966, 72339, 105471, 169164, 183782, 254268, 237354, 193599, 88009, 142633, 297050,
    140105, 248995, 192313, 197171]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35103, 32213, 8100, 8177, 20589, 20169, 27364, 49443, 283515, 27276, 92324, 138134, 128980,
    154347, 25519, 219223, 31818, 185645, 369, 141248, 203300, 8448, 203217, 20484, 32675, 196922,
    208104, 74848, 143748, 168077, 76761, 21732, 26562, 76745, 20375, 25494, 25822, 9190, 166059,
    197013, 102048, 229510, 136084, 30070, 165517, 23102, 76267, 261096, 129003, 197216, 116620,
    80730, 37472, 13278, 166772, 72114, 130005, 112509, 91909, 67524, 17408, 231657, 31301, 48240,
    149821, 308372, 142799]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35103, 92296, 8100, 74524, 95478, 31649, 20169, 35178, 49514, 35216, 27276, 28306, 92985,
    25596, 76661, 92324, 25822, 203217, 122021, 71065, 168077, 107515, 128980, 185645, 166059,
    25511, 47150, 32675, 47356, 143748, 25983, 229510, 1847, 198105, 129346, 130005, 206548,
    70086, 196922, 219223, 203342, 52369, 79342, 25756, 116813, 49575, 198823, 189214, 26562,
    206763, 261096, 253544, 72114, 86955, 56024, 232267, 147188, 112509, 93261, 176429, 109696,
    315027, 89502, 134223, 48240]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [13, 74524, 79160, 28294, 27261, 94137, 49893, 35113, 58966, 51, 35178, 28306, 92985, 51676,
    8224, 95478, 184931, 206548, 25538, 28432, 47591, 20268, 277972, 75860, 118955, 28463, 70052,
    80407, 94160, 47150, 141202, 79297, 70415, 153997, 675, 92796, 39476, 280070, 122021, 85168,
    31706, 70086, 48037, 70425, 115947, 59545, 80396, 75827, 49514, 45757, 59137, 25827, 203342,
    70878, 120273, 80269, 39856, 25756, 145000, 131016, 211904, 82448, 76140, 52907, 32800, 77002,
    80811, 116088, 118199, 48720, 100412, 47396, 47427, 9120, 39789, 207725, 151325, 45790, 77138,
    80432, 191152, 9771, 197459, 76837, 71065, 92538, 59693, 52932, 75084, 91472, 213082, 75943,
    8450, 9297, 142685, 52926, 156836, 80472, 93342, 131097, 75133, 276692, 91315, 27703, 9178,
    27572, 116813, 77124, 1559, 103101, 82973, 33992, 82862, 92394, 48479, 100621, 46265, 214269,
    151810, 191193, 109564, 100478, 60509, 77423, 1971, 151854, 76201, 191180, 22373, 261516,
    109982, 61884, 203420, 21721, 108816, 61216, 40424, 29497, 189040, 51186, 77063, 263757,
    154680, 36779, 169529, 241919, 75353, 91212, 80825, 129341, 95307, 92846, 77938, 85718,
    135946, 54305, 91434, 137303, 174859, 86211, 129119, 122505, 169272, 61484, 265561, 11892,
    86431, 204793, 124308, 136816, 93471, 124334, 240157, 75491, 72723, 53803, 92867, 76283,
    30396, 199650, 253544, 30453, 317460, 299016, 93727, 191270, 63305, 48686, 3984, 191370,
    248840, 188362, 63897, 83213, 22651, 22659, 29181, 60594, 135861, 92584, 185104, 32858, 94678,
    63113, 100681, 62085, 91584, 208274, 172475, 129429, 290722, 95366, 189253, 230484, 119211,
    163634, 232397, 103229, 168492, 80704, 119223, 3879, 72828, 97256, 86955, 158372, 3890, 41401,
    280491, 27880, 185823, 55993, 81012, 241971, 4086, 55411, 122138, 49004, 120759, 108867,
    61686, 79290, 96600, 81077, 165548, 197109, 194346, 278099, 191418, 102120, 103468, 147172,
    62608, 108031, 100988, 229630, 137348, 266763, 49027, 46438, 208353, 86783, 108649, 51066,
    23675, 139058, 73040, 180311, 118648, 93829, 13720, 208423, 71660, 199442, 136668, 212594,
    63756, 138420, 191446, 108915, 191328, 184524, 249416, 191477, 102101, 63231, 103299, 108972,
    12349, 51001, 13451, 62549, 72197, 77691, 138745, 111192, 12504, 147645, 30581, 46458, 86684,
    197609, 11523, 136129, 203451, 82527, 97633, 100993, 207741, 51049, 93819, 72313, 146569,
    190632, 224699, 208410, 169185, 164024, 13751, 158760, 30655, 249309, 130611, 296922, 257019,
    236815, 30740, 282572, 64230, 132167, 101091, 317476, 235961, 82060, 64304, 252786, 64358,
    105651, 109600, 189747, 316897, 87596, 225246, 109066, 87640, 41916, 317038, 216535, 185542,
    263266, 186327, 81296, 34512, 132378, 5279, 14543, 191593, 14576, 317495, 182435, 280565,
    214788, 159412, 176161, 191690, 65031, 207495, 65084, 98384, 232884, 272520, 109695, 218839,
    106155, 23847, 325992, 191763, 237202, 176429, 249646, 191792, 191829, 309895, 15067, 93964,
    301333, 88009, 148392, 5840, 133028, 269604, 88036, 191888, 292868, 280779, 191913, 191931,
    191942, 191961, 66040, 191990, 248416, 218597, 66122, 329640, 286496, 92906, 285479, 307478,
    220271, 92912, 283730, 278420, 266213, 192090, 186867, 286244, 84366, 317572, 133419, 186880,
    239953, 125929, 15648, 56558, 56580, 194167, 241745, 215169, 317588, 192233, 177129, 275819,
    280983, 192291, 133582, 28046, 187099, 264418, 265746, 299402, 197516, 262366, 173191, 282090,
    271128, 161236, 235917, 230811, 16635]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [247187, 89216, 258255, 315011, 79774, 182864, 89502, 57519, 218021, 184775, 281107, 177474,
    153404, 203951, 244230, 281133, 317758, 297291, 134376, 89884, 89888, 190227, 187761, 243292,
    294215, 256416, 280158, 227181, 302265, 31322, 48240, 44716, 215673, 215693, 17692, 149896,
    317790]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [25250, 32245, 47163, 138001, 35596, 35865, 35161, 8212, 224023, 75801, 47966, 20459, 26317,
    51731, 109783, 69987, 76661, 80353, 49461, 25394, 51910, 142194, 118525, 59104, 38858, 70117,
    183643, 85196, 59161, 59300, 25596, 27364, 189802, 20678, 59358, 76937, 217113, 283515, 20336,
    214116, 231911, 168703, 52042, 28368, 35216, 70480, 131107, 33579, 411, 51929, 70190, 71103,
    85466, 79687, 71036, 25494, 76821, 155076, 168275, 1334, 198811, 27735, 219240, 317, 49503,
    47356, 171868, 91311, 59726, 59742, 76031, 9012, 1650, 128980, 166059, 10036, 49999, 85689,
    207179, 93350, 71087, 26337, 91488, 110237, 1236, 61196, 60492, 185712, 49482, 1022, 47721,
    46200, 217982, 25967, 76013, 70958, 21428, 48078, 193249, 31833, 74915, 51474, 203616, 50881,
    45932, 145393, 32784, 50135, 85587, 82928, 59898, 70579, 77049, 151389, 51328, 189275, 77874,
    189743, 75244, 244580, 146775, 85648, 54343, 29241, 138333, 120407, 120061, 110907, 76267,
    228396, 29734, 191464, 54755, 199239, 142296, 3624, 37408, 297992, 82016, 55071, 124388,
    240445, 136803, 246112, 194314, 117309, 193507, 229455, 131744, 193749, 13581, 22090, 146621,
    224145, 92413, 96241, 1142, 52706, 31792, 76118, 168820, 81925, 29155, 265278, 75209, 86803,
    75254, 77966, 221726, 193693, 146061, 85749, 52994, 91542, 94634, 182086, 198105, 86352,
    86371, 13109, 199818, 304468, 194463, 71142, 124647, 62159, 86458, 63145, 93655, 53824,
    208541, 72800, 241739, 278136, 248308, 77583, 40654, 87322, 147579, 62458, 61669, 63433,
    175703, 144552, 205108, 81116, 48180, 203651, 112564, 12721, 37102, 62858, 199752, 41537,
    105471, 169164, 183782, 103069, 158483, 22131, 83379, 64144, 141735, 64298, 82069, 312460,
    274304, 214708, 300579, 307713, 186312, 313981, 242491, 23982, 23987, 237354, 73411, 5883,
    5944, 215042, 262014, 194768, 81449, 142633, 136851, 180693, 42738, 319221, 318007, 267211,
    277322, 325372, 281956, 81532, 245828, 193641, 56681, 265700, 215137, 249349, 265448, 142013,
    190849, 220420, 193413, 95765, 133993, 182842, 252029, 114023, 67754, 322381, 239712, 195504,
    67938, 161512, 279835, 230591, 89572, 126829, 307235, 48204, 187574, 89690, 284007, 277273,
    161826, 134637, 227218]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [74544, 75779, 32213, 69957, 25267, 49443, 59062, 91133, 20278, 31680, 76712, 25348, 20529,
    94151, 85583, 60388, 60271, 8382, 59232, 79843, 39493, 95205, 82789, 115933, 52398, 52733,
    60058, 74649, 59199, 369, 59696, 75928, 33319, 29266, 12019, 72874, 70166, 51945, 104146,
    120354, 9527, 70929, 218193, 35894, 203490, 116360, 71703, 76862, 793, 61203, 26436, 60757,
    61286, 54358, 61972, 130575, 86406, 111451, 13168, 62189, 79971, 63782, 212543, 122609,
    237799, 213163, 204322, 123240, 72853, 77663, 50303, 175691, 2893, 188496, 193698, 138806,
    37733, 12690, 72339, 5092, 75632, 245176, 91909, 79502, 190125, 235330, 320194, 176848,
    133504, 177201, 84484, 226912]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [8088]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [74544, 75779, 32213, 69957, 25267, 39173, 59060, 20278, 31680, 76712, 25348, 20569, 20529,
    76730, 82789, 94151, 185651, 35878, 60388, 60271, 28710, 39315, 70693, 59232, 245621, 52723,
    92324, 115933, 52398, 116360, 793, 61997, 12019, 4039, 118180, 74649, 79843, 369, 51945, 9527,
    157563, 39580, 35894, 82419, 203490, 141217, 76862, 35241, 61203, 26436, 60757, 41179, 50198,
    26000, 61286, 61972, 96969, 96410, 111451, 13168, 79971, 63782, 122609, 237799, 213163,
    204322, 77663, 188496, 124550, 37733, 75632, 103695, 190125, 235330, 300737, 320194, 177201,
    126650, 313385, 226912, 114763, 243446]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [74544, 75779, 25267, 47089, 39173, 32295, 8203, 256038, 25528, 20952, 35535, 109949, 70139,
    28710, 96063, 185651, 1465, 144184, 245621, 31821, 52733, 70693, 95205, 118669, 118180, 27397,
    40132, 59224, 35213, 39580, 93399, 26072, 218193, 96065, 70971, 104483, 84829, 206742, 10143,
    41336, 4039, 91168, 25600, 79843, 104146, 205880, 25983, 100447, 168740, 253921, 33319, 60554,
    185078, 50198, 172192, 246235, 131328, 96969, 96410, 29769, 138626, 32959, 182073, 55081,
    3947, 204322, 56024, 107701, 72853, 72874, 13959, 33915, 245048, 245651, 232659, 196417,
    291739, 106237, 209165, 300737, 300765, 286731, 203886, 254808, 305577, 16660, 7238, 190206,
    321628]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [25250, 32245, 20321, 32295, 35865, 39173, 8203, 47089, 35126, 35535, 51731, 26317, 25528,
    25394, 49461, 80353, 109783, 70139, 76937, 192652, 118525, 47609, 51910, 92688, 25596, 20952,
    59161, 168642, 283515, 20336, 69987, 28368, 189802, 93281, 93301, 245799, 213534, 108591,
    59323, 20678, 31821, 231911, 168703, 8798, 109949, 52733, 70693, 411, 59224, 85216, 317,
    51929, 39279, 59742, 204628, 20359, 35216, 224145, 1342, 1465, 1650, 71036, 76821, 185651,
    45795, 1022, 52773, 48078, 308139, 9428, 49503, 92413, 39580, 93350, 47721, 144184, 70958,
    193249, 60052, 118973, 104146, 155076, 75042, 70778, 59726, 39508, 100447, 95205, 171868,
    77049, 219240, 207179, 120354, 52369, 27397, 93399, 218193, 76023, 27735, 85583, 96063, 9191,
    100362, 104483, 84829, 1236, 166059, 60492, 3208, 92511, 32769, 91311, 50924, 26072, 76118,
    96065, 168820, 21428, 163304, 92421, 59898, 116155, 128980, 218244, 72418, 100451, 60554,
    74915, 265512, 110733, 3500, 121712, 304468, 91466, 3668, 249188, 147579, 70166, 25600, 96241,
    52414, 45928, 76015, 25983, 25879, 81925, 253921, 83431, 77874, 75209, 93578, 172192, 86197,
    171972, 53002, 259558, 2311, 119165, 86320, 93655, 41336, 142296, 63765, 208541, 86975,
    136803, 27894, 203616, 4039, 246112, 63887, 80761, 62434, 121544, 175691, 131744, 41537,
    317841, 91168, 70190, 205880, 52706, 71087, 91488, 70579, 72389, 151341, 93039, 71791, 75254,
    221726, 196377, 146061, 53399, 286556, 206742, 120061, 40505, 157805, 246235, 198105, 228396,
    138251, 86352, 93628, 191464, 163591, 13144, 36973, 158551, 36999, 277310, 3624, 32959,
    100890, 212543, 278136, 248308, 96504, 40633, 248823, 93702, 40661, 131519, 103412, 87299,
    87340, 204322, 77643, 56022, 4157, 62452, 96569, 137272, 124464, 72853, 72874, 13959, 62581,
    175703, 144552, 40989, 105349, 203651, 41506, 199752, 74994, 63980, 146621, 232583, 79737,
    105471, 54129, 83379, 252282, 300455, 289075, 93862, 143868, 93888, 64298, 191545, 23807,
    14242, 245651, 242366, 300579, 316536, 104293, 263977, 291739, 186517, 87866, 23982, 155522,
    106351, 88140, 101190, 88191, 215042, 170232, 81449, 139807, 286691, 300737, 300765, 284919,
    121840, 56569, 305253, 317800, 265700, 215137, 265448, 264332, 177019, 190849, 254808, 15981,
    193413, 182658, 84501, 195382, 218409, 305577, 252029, 260488, 16660, 89266, 7238, 75712,
    277112, 89572, 126829, 243095, 190206, 285707, 313110, 134750]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [8088]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [8088]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [31649, 92296, 138001, 228173, 48300, 92324, 118669, 20459, 217113, 59358, 31738, 35213, 92491,
    76661, 79843, 31770, 48448, 47356, 9012, 85466, 192831, 214116, 20650, 168077, 39644, 10036,
    39922, 29266, 116060, 70481, 150992, 228373, 29251, 129356, 71142, 53824, 124388, 240445,
    49482, 27365, 52848, 50135, 85587, 25991, 283220, 60084, 131066, 265278, 193453, 92570, 54343,
    110907, 182086, 297992, 22581, 3947, 80978, 78184, 47798, 205108, 96848, 122210, 329030,
    94281, 276151, 310958, 218866, 190819, 245243, 180693, 319221, 277322, 56681, 193135, 182842,
    114023, 321628, 183052, 134637]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [35103, 31649, 138001, 92296, 228173, 36347, 48300, 31738, 95829, 108778, 28659, 49443, 108755,
    168714, 92491, 31770, 47356, 39820, 118180, 9510, 192831, 39922, 35213, 48448, 48560, 107528,
    48602, 29251, 29266, 194053, 74718, 20650, 79246, 27365, 50880, 116772, 92999, 77027, 76871,
    199145, 229101, 138340, 152079, 182086, 129356, 120708, 297992, 3947, 107850, 146367, 78184,
    47798, 235569, 104895, 96848, 122210, 144705, 329030, 94281, 102211, 310904, 194074, 187409,
    57000, 183967, 183052, 195899]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [92296, 75779, 25267, 32245, 20202, 47163, 8212, 35865, 138001, 35596, 39173, 224023, 27300,
    20278, 20459, 118669, 49461, 35535, 109783, 31738, 142194, 183643, 38858, 228200, 118525,
    59344, 25596, 20678, 131107, 79843, 92324, 35216, 109863, 35878, 231, 76730, 49503, 185651,
    25822, 39279, 28710, 39315, 155076, 70693, 27735, 71036, 110139, 70190, 8442, 198811, 76013,
    70599, 10036, 25600, 45932, 39580, 21233, 168740, 166059, 25494, 118180, 21227, 96241, 93350,
    48448, 71087, 48078, 31833, 39922, 94634, 40132, 50881, 25967, 168077, 104483, 84829, 9834,
    9865, 49999, 185765, 185712, 74938, 228396, 185346, 188453, 10051, 9232, 145393, 25983, 85587,
    116360, 70971, 100445, 80566, 32466, 60698, 185078, 189743, 10912, 50198, 27602, 196377,
    122481, 189214, 2168, 245904, 10143, 96969, 54755, 41336, 92596, 124394, 86975, 46349, 117309,
    13959, 193507, 205108, 124552, 12721, 1142, 1346, 47356, 50143, 52820, 154872, 53151, 193693,
    136617, 10121, 79888, 182086, 86352, 163591, 29769, 86458, 63145, 138626, 117044, 116581,
    199239, 32959, 248308, 46138, 93702, 136803, 40654, 40675, 143848, 40718, 290744, 131519,
    47507, 96569, 121544, 61669, 175703, 22797, 37666, 72212, 147188, 76310, 169435, 154132,
    242228, 172634, 105406, 167277, 62858, 49110, 182342, 54129, 271314, 232659, 244085, 125243,
    14745, 108235, 322302, 306397, 169899, 23987, 193599, 159985, 191971, 24152, 194730, 218866,
    194768, 174285, 135888, 289965, 136851, 73570, 297050, 245243, 259754, 88409, 319221, 179611,
    286701, 300737, 321597, 220347, 125806, 6258, 267211, 325372, 15683, 240527, 265434, 287809,
    193641, 248995, 203886, 254808, 193402, 182668, 33107, 95765, 126650, 182842, 89213, 315519,
    195504, 44108, 321628, 319266, 284007, 149572, 134637, 285707, 117844]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [31649, 25348, 69957, 59060, 31680, 59104, 76661, 35161, 115816, 20569, 82789, 25394, 28368,
    317, 51910, 32438, 35213, 214116, 115933, 217479, 20336, 76937, 168703, 59742, 26319, 20529,
    59161, 411, 59224, 27364, 283515, 60271, 219240, 151255, 59232, 9937, 9527, 70923, 203490,
    123813, 74649, 1022, 217982, 9012, 59898, 138333, 61972, 4039, 62680, 49482, 33486, 74848,
    26337, 1334, 35894, 128980, 41179, 110452, 75244, 207350, 29241, 120407, 198105, 61997, 86371,
    219727, 62159, 53824, 208541, 246112, 138690, 56024, 146446, 193751, 245048, 87074, 169164,
    183782, 98591, 248029, 292006, 142633, 235330, 261163, 317154, 142013, 133993, 313385, 315027]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [31649, 8203, 47089, 192677, 51731, 70139, 192652, 35161, 25528, 192661, 168703, 25394, 28368,
    168674, 93281, 192636, 20952, 51910, 35213, 283515, 76937, 317, 31821, 59742, 96063, 59161,
    411, 59224, 20650, 224145, 92491, 91488, 171868, 231275, 26317, 214116, 115900, 151041, 93399,
    1465, 144184, 77049, 39644, 48602, 219240, 245621, 1022, 218193, 25879, 26419, 228373, 191058,
    129356, 40661, 4039, 91168, 49482, 104146, 192752, 27397, 74828, 26337, 116060, 46212, 21428,
    100362, 173501, 75254, 172192, 129958, 206763, 246235, 198105, 191464, 304468, 93655, 3624,
    208541, 138660, 55081, 203616, 246112, 204322, 147579, 51176, 203651, 193749, 112564, 245048,
    87078, 79737, 146628, 137387, 196417, 313981, 65272, 42738, 284919, 56681, 292942, 252029,
    16660, 297216, 183052]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [35103, 58955, 25354, 47089, 31649, 69959, 192677, 47087, 115816, 27276, 28368, 35662, 185645,
    35161, 32438, 47326, 219240, 151255, 8152, 59159, 25423, 115900, 9527, 1465, 107515, 214116,
    35213, 206763, 129346, 9937, 203490, 128980, 256875, 83436, 191058, 61997, 53570, 163847,
    54714, 124344, 112327, 246112, 55337, 112509, 93261, 12796, 188431, 274318, 105902, 323505,
    98591, 109244, 182682, 313385, 126805, 307234, 183959, 317867]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [31649, 47087, 58980, 58955, 47089, 192677, 8152, 35126, 192661, 123729, 32434, 168674, 168703,
    27365, 217031, 35662, 20359, 39339, 20650, 35213, 173665, 20336, 47202, 1465, 92491, 171868,
    185645, 151255, 411, 59224, 25423, 115900, 47326, 96063, 77049, 85859, 104146, 48602, 172164,
    129356, 40661, 4039, 87074, 192636, 45803, 32771, 74828, 9191, 279476, 129095, 46287, 204973,
    124593, 191058, 129958, 206763, 61997, 191464, 48876, 112259, 63268, 204322, 131704, 245048,
    96796, 34393, 97727, 137387, 105902, 323505, 106351, 109244, 293285, 113080, 284919, 43177,
    24361, 292942, 195054, 193740, 182682, 183959]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [31649, 92296, 75779, 32247, 20321, 8203, 138001, 39173, 58980, 27300, 48300, 192677, 35126,
    25528, 36347, 80353, 35535, 47089, 70139, 92688, 192652, 31738, 192661, 20336, 31770, 168642,
    93281, 59344, 118525, 20678, 168674, 59323, 142827, 28382, 108755, 108591, 28710, 20650,
    27365, 39279, 25596, 168703, 231, 118180, 185655, 155076, 35213, 8442, 317, 20359, 27397,
    92491, 96063, 25494, 192636, 47202, 107490, 70693, 104146, 39580, 100447, 91168, 59224, 35216,
    27735, 48064, 104483, 193249, 33583, 60052, 39644, 70599, 79246, 49503, 92413, 93399, 91488,
    25983, 70846, 84829, 171868, 60217, 77049, 9834, 166059, 92511, 39922, 8531, 21227, 151041,
    45803, 9510, 45928, 70778, 74828, 1465, 1346, 144184, 48560, 70971, 1650, 76871, 100370,
    308139, 60405, 9428, 48602, 172164, 172192, 115900, 25600, 224145, 32769, 52369, 48448, 50924,
    26072, 59726, 218193, 168077, 168820, 100362, 279476, 129681, 129095, 218244, 151341, 60554,
    109430, 107609, 254045, 54343, 275966, 131222, 259558, 191058, 120061, 229101, 29251, 182086,
    188453, 93655, 41340, 92596, 107850, 40661, 46349, 4039, 208583, 47798, 49110, 71602, 79843,
    192752, 10051, 100336, 52706, 75042, 217982, 116060, 47356, 96065, 168740, 46287, 185078,
    204469, 196377, 198984, 211335, 189214, 2168, 124593, 129958, 50010, 53509, 28988, 40505,
    121712, 217509, 129356, 94668, 246382, 191464, 163591, 137848, 105046, 63145, 138626, 93647,
    112259, 3624, 297992, 212543, 278136, 55081, 248308, 22581, 86975, 40633, 3947, 27894, 111600,
    203616, 47507, 211273, 232251, 13916, 204322, 147579, 105237, 137272, 40847, 124464, 13959,
    129406, 22709, 41450, 97403, 175703, 22787, 32552, 235569, 203651, 12721, 96796, 158460,
    96856, 122210, 62856, 192906, 199752, 79737, 75576, 179339, 63676, 54129, 71632, 63682,
    105482, 4720, 317841, 271314, 137387, 159061, 94281, 245651, 244085, 109372, 310904, 214883,
    5691, 155522, 106351, 137537, 240294, 160123, 218866, 139807, 135888, 289965, 73570, 297050,
    180693, 160367, 259754, 136371, 319221, 302042, 294909, 269763, 125806, 284919, 121840,
    305253, 292942, 193740, 187110, 192351, 286798, 193135, 182668, 281526, 182842, 315519,
    327070, 184893, 89572, 126829, 183967, 285701, 315643, 195899, 261002]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [20202, 35865, 25394, 20459, 8798, 283515, 76937, 189802, 118669, 217113, 71036, 92324, 20952,
    10036, 109783, 411, 95829, 109949, 236063, 283446, 231275, 26317, 231911, 39520, 1022, 116772,
    71087, 59742, 52773, 253921, 128980, 28921, 72389, 96241, 52414, 52748, 131107, 50143, 1236,
    80566, 60698, 72418, 83431, 154872, 75254, 198105, 228396, 86458, 91466, 48876, 138660, 96504,
    40675, 40718, 249188, 131519, 246112, 56022, 72874, 167277, 14242, 291739, 299162, 245243,
    42978, 56681, 193402, 252029, 16660, 7238, 277112, 134637]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [35103, 228173, 25394, 35865, 192613, 197998, 283515, 52733, 231911, 213534, 168714, 116772,
    28721, 60264, 26317, 95829, 39520, 59742, 236063, 283446, 28921, 72389, 53541, 142296, 25906,
    96241, 81925, 1236, 71728, 72418, 83431, 71791, 154872, 30107, 157805, 3500, 198105, 228396,
    3598, 91466, 48876, 193338, 96504, 72874, 199130, 175691, 97727, 144705, 14242, 172675,
    132391, 102211, 106081, 291739, 299162, 187409, 89266, 7238, 277112, 283991, 141057]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [81892, 25267, 58955, 35865, 25394, 20459, 47087, 35662, 35878, 92324, 116772, 79342, 10036,
    411, 95829, 60264, 25822, 8572, 39520, 47326, 85587, 36730, 204973, 74938, 206763, 228396,
    217031, 33282, 96241, 21233, 131107, 20908, 185645, 60698, 71717, 243972, 304508, 136617,
    122481, 75467, 48876, 40675, 290744, 131519, 37666, 167277, 97727, 146628, 232659, 322047,
    323505, 84414, 207046, 24361, 203886, 193402, 57736, 134637]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [35103, 204286, 25251, 35596, 27343, 228173, 198561, 58955, 82845, 52102, 168714, 9561, 60264,
    231275, 26317, 35662, 116772, 79342, 206763, 217031, 95829, 47326, 21119, 217211, 236063,
    185645, 72418, 50931, 30107, 91466, 141556, 142296, 63832, 40780, 291739, 277112, 283991]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [79160, 8100, 8152, 20169, 25354, 27276, 20202, 198456, 80357, 25370, 27300, 115816, 32295,
    25775, 76661, 25376, 231, 28432, 184056, 33433, 51812, 20375, 8224, 20268, 38858, 184931,
    59159, 32704, 32735, 70415, 31710, 32675, 32767, 118188, 32438, 25827, 8531, 26031, 203217,
    59120, 25423, 20484, 95143, 51870, 168077, 109923, 48435, 175181, 94456, 59344, 25710, 154503,
    108769, 59323, 121986, 120010, 8617, 79589, 49797, 248211, 156836, 108591, 20776, 21227,
    59642, 9190, 219223, 109863, 9510, 47396, 52482, 70693, 92394, 198811, 1346, 143748, 1687,
    27717, 9328, 96241, 70445, 163304, 28928, 184958, 45932, 27572, 60308, 29125, 32880, 104483,
    45984, 93342, 110412, 279476, 185645, 9586, 107515, 60444, 219240, 9468, 141248, 100336,
    84873, 20834, 49575, 110139, 39882, 231944, 166059, 82911, 60058, 36747, 29450, 79865, 185695,
    266598, 287165, 142685, 218641, 31800, 39704, 180383, 35641, 214269, 53435, 92584, 246235,
    53032, 111252, 48843, 10182, 30217, 131348, 218699, 93039, 185765, 102866, 191180, 110452,
    259510, 77966, 60985, 180270, 232104, 154680, 129119, 257426, 3419, 61972, 35925, 29001, 3581,
    94221, 118293, 29045, 167196, 29061, 54686, 111314, 38835, 85959, 3134, 83436, 1965, 29459,
    145997, 29497, 198823, 91267, 34012, 29177, 23001, 77063, 232008, 152030, 26540, 92761, 29241,
    11135, 22373, 2253, 228396, 61997, 137799, 26645, 120539, 123165, 156772, 10682, 116299,
    100575, 182281, 169067, 241401, 12074, 197230, 30424, 29864, 23484, 235067, 299016, 185801,
    79418, 46357, 97356, 151624, 79454, 30581, 12741, 103518, 37102, 4419, 232315, 265572, 259639,
    136276, 29989, 30641, 12991, 83407, 46265, 208013, 129341, 96295, 91414, 100646, 21757, 26169,
    33802, 11058, 123942, 10396, 3396, 131412, 206763, 77235, 34031, 223384, 122439, 11851, 29642,
    85927, 34071, 10255, 156961, 36917, 55825, 35989, 230270, 95491, 104973, 11952, 163368, 33816,
    208484, 172475, 97076, 53730, 129425, 158255, 117026, 29348, 13225, 77283, 103274, 185929,
    124344, 77554, 63249, 72114, 214461, 27880, 203611, 107879, 78153, 37066, 131704, 111652,
    32538, 232267, 132088, 222370, 194358, 111772, 13529, 130005, 32985, 40970, 23634, 48317,
    111962, 256290, 207741, 55476, 62856, 2936, 274270, 75577, 63682, 14034, 27002, 13742, 185984,
    37164, 29155, 41628, 154862, 224363, 103140, 289037, 105032, 240157, 83177, 37016, 124677,
    117163, 185391, 76283, 55070, 122609, 103299, 97256, 167234, 191290, 41772, 47507, 40742,
    194323, 79463, 224886, 185961, 12533, 221785, 235569, 27932, 96722, 211954, 13592, 11593,
    41526, 146569, 12872, 185214, 83959, 122590, 214340, 237722, 32053, 37472, 236091, 186089,
    123462, 186115, 93819, 34393, 232340, 236200, 319614, 298659, 186164, 30736, 143213, 35756,
    205145, 186195, 87521, 268818, 253586, 271318, 186243, 166844, 184644, 316814, 14285, 75632,
    249989, 169703, 30791, 105870, 81273, 261838, 125253, 186329, 186339, 132376, 132390, 104293,
    109382, 186431, 176161, 240834, 186444, 14715, 132645, 290898, 318874, 232884, 191721, 5691,
    186517, 65479, 314429, 169863, 200511, 65532, 303900, 266903, 274596, 326013, 209197, 91909,
    81397, 220160, 186566, 65784, 65804, 200692, 109292, 15245, 233200, 160070, 139774, 214998,
    125567, 186639, 88205, 88210, 31062, 289280, 283695, 186745, 226130, 267117, 56375, 6065,
    186831, 281911, 294294, 42900, 261199, 233437, 186867, 137644, 186896, 317154, 129759, 302374,
    200925, 245828, 186944]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [324049, 293332, 186975, 136874, 176965, 271988, 187018, 194990, 15907, 148519, 317197, 50499,
    258141, 28072, 187103, 187110, 140306, 279197, 187145, 166338, 254890, 187189, 226335, 133713,
    187232, 164685, 67176, 226381, 328381, 264513, 78630, 121002, 233681, 121024, 266348, 295808,
    329498, 177361, 113595, 67335, 7143, 113674, 133833, 149172, 187289, 113736, 292968, 113750,
    226577, 286845, 291489, 187308, 16492, 267394, 67520, 31232, 136473, 209858, 236428, 126689,
    113975, 16605, 226728, 134112, 278615, 57147, 289517, 260071, 67894, 212752, 184720, 187510,
    188724, 134223, 233944, 201620, 114311, 260894, 44139, 57552, 314478, 187548, 302465, 292298,
    126890, 187610, 317867, 130725, 220872, 294546, 187667, 313059, 268939, 149456, 24718, 187769,
    245101, 187798, 89940, 190263, 171005, 317246, 187824, 245573, 153627, 212037, 44700, 48240,
    264846, 317256, 127161, 174548, 187884, 188823, 301438, 157374, 294733, 31402, 121277, 17890,
    33145, 35817, 129671, 298787, 31418, 101217, 307553, 187973, 17997, 294791, 297383, 188000,
    317275, 106708, 300104, 99076, 120179, 115186, 106740, 306539, 306559, 259447, 251483, 90556,
    312787, 127379, 38484, 18412, 34880, 196010, 210549, 227426, 99336, 178152, 188090, 185311,
    258637, 188101, 188121, 99444, 321704, 27167, 247687, 99540, 221298, 127664, 239127, 309229,
    24934, 306747, 188202, 306568, 265006, 202799, 275862, 284556, 19170, 135033, 241322, 196204,
    323395, 178526, 90833, 297489, 19394, 298323, 150198, 249121, 323923, 45375, 190427, 128952,
    286040, 288196, 292981, 188240, 223493, 234753, 285009, 91013, 294485, 197922, 211853, 119754,
    35068, 289848, 28268, 19842, 178797, 293976, 189707, 35087, 183580, 183600, 234819, 271038,
    79139, 306683, 128185, 20028, 20063]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [13, 228157, 27261, 75779, 32213, 69911, 69957, 58955, 35161, 32245, 28294, 25334, 58968, 28307,
    138001, 59060, 35596, 47163, 32265, 36544, 20459, 25494, 108560, 79843, 102561, 95173, 31744,
    80405, 76730, 81918, 102653, 102338, 228200, 82791, 32330, 51700, 194, 33550, 109896, 39476,
    20589, 208104, 184423, 25542, 29085, 31900, 196922, 8813, 39315, 222359, 60178, 8251, 74578,
    9026, 59807, 92418, 10006, 21182, 217113, 35878, 203490, 33650, 224220, 213080, 154347, 31778,
    80231, 35894, 39796, 109973, 204644, 121736, 145336, 28793, 2363, 28467, 138134, 28675, 9542,
    70764, 21233, 50135, 120327, 11097, 50919, 82419, 230402, 48064, 82928, 75184, 235720, 221671,
    168100, 50971, 61413, 174907, 119135, 261096, 78256, 1022, 163266, 74848, 27680, 38880, 9145,
    21544, 100611, 1559, 70971, 77138, 188957, 110036, 91212, 168380, 60757, 21732, 84932, 77919,
    10955, 11688, 50198, 136294, 13018, 27606, 30051, 110679, 136084, 165517, 169549, 117044,
    117088, 271073, 30570, 112422, 152519, 73014, 74989, 269371, 63552, 174011, 118372, 79477,
    62921, 4700, 5156, 1033, 50881, 25967, 52926, 32784, 116360, 52907, 77395, 144075, 189743,
    60949, 197066, 29543, 290788, 110705, 136246, 30137, 30271, 121516, 86371, 208433, 212594,
    12029, 54777, 189253, 86047, 71561, 239479, 3635, 124106, 224651, 111533, 37510, 63814,
    111581, 40654, 248171, 101730, 124938, 77663, 180981, 128369, 146446, 79722, 147204, 12614,
    297726, 12640, 37074, 112542, 112554, 37730, 12721, 4459, 4487, 49110, 87118, 63653, 87175,
    199422, 55666, 269341, 71660, 108178, 220011, 237206, 76355, 320959, 320287, 198172, 196576,
    190143, 191971, 153074, 218596, 137572, 197257, 130054, 312242, 284388, 319221, 88436, 209428,
    88544, 238283, 193916, 93187, 84364, 125900, 194956, 194965, 287809, 125989, 280850, 280125,
    302075, 295155, 126350, 126364, 6904, 133807, 32653, 155762, 6943, 267254, 189468, 28162,
    190895, 128611, 177382, 174427, 94965, 293497, 177400, 190166, 135926, 136486, 113967, 126717,
    189513, 220723, 282121, 121897, 201592, 130220, 290492, 121121, 291616, 268582, 34832, 149821,
    117827, 218148, 277959, 301752]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [58943, 72, 69930, 20222, 25462, 76677, 123717, 70025, 76745, 49458, 25265, 51927, 20278, 75862,
    123756, 9527, 84764, 207917, 369, 60373, 77389, 74874, 145236, 74749, 110214, 80240, 36502,
    32771, 52803, 70661, 59756, 151076, 128297, 38975, 234941, 129907, 54865, 69974, 121701,
    31818, 70883, 145393, 76761, 84770, 116037, 74938, 304934, 251895, 84962, 111329, 119158,
    130426, 102932, 13204, 13846, 158782, 131881, 244606, 30522, 117309, 151636, 92773, 34368,
    147694, 83335, 3004, 5123, 63715, 131785, 176244, 65550, 254525, 137537, 157092, 128510,
    125715, 92003, 240715, 236337, 133461, 126390, 136416, 80337, 313041]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [8130, 69930, 76677, 92296, 25462, 76745, 70060, 224023, 75860, 25267, 20278, 109783, 49503,
    74874, 45747, 80396, 9527, 70661, 36707, 20678, 145236, 207917, 168642, 92796, 145220, 136668,
    28710, 36502, 31818, 32771, 52803, 1142, 85587, 47238, 94617, 234941, 29951, 69974, 70883,
    25936, 27703, 76761, 10911, 135861, 85801, 156896, 128301, 198056, 74938, 304934, 251895,
    130426, 85968, 54865, 204807, 166772, 131881, 117309, 151636, 92773, 12796, 94727, 3004,
    176244, 323811, 65550, 137537, 285392, 194768, 236337, 136384, 292769, 117712, 313041]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [72, 69930, 20222, 25242, 25462, 84764, 224023, 76745, 74567, 92296, 75862, 136577, 36707,
    82185, 123756, 70661, 207917, 185613, 52141, 369, 306333, 110214, 145220, 145236, 31818,
    52803, 60241, 116037, 69974, 120357, 70883, 25936, 32374, 80240, 10911, 128301, 229517,
    234941, 166772, 97491, 121701, 36502, 116221, 32771, 50024, 74749, 124063, 165733, 40022,
    3327, 11728, 74938, 168968, 228322, 251895, 84962, 229336, 93132, 2522, 62199, 13846, 244606,
    46438, 29951, 83335, 116712, 188431, 132429, 176244, 65550, 15068, 128510, 186800, 240715,
    126486, 182682, 205524, 313041, 191091]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [8130, 136946, 20222, 84764, 70060, 92296, 76744, 25462, 224023, 27343, 109783, 136577, 20278,
    123756, 168740, 36707, 45747, 237441, 306333, 369, 168642, 145220, 31818, 27397, 70661, 60241,
    2213, 83068, 3546, 136209, 36502, 82949, 47733, 110630, 11728, 234941, 97491, 116221, 33282,
    32771, 50024, 25936, 1294, 20908, 39952, 124063, 10911, 156896, 128301, 95634, 13027, 74938,
    122312, 118696, 168968, 228322, 84962, 229336, 2522, 62199, 103221, 166772, 244606, 29951,
    116712, 94727, 213383, 34405, 155069, 188431, 176244, 65865, 95695, 191017, 236337, 128528,
    292769, 117712, 182682, 205524, 313041, 311967]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13, 35103, 228157, 75779, 35113, 27261, 69959, 58955, 92296, 35161, 32245, 35865, 138001,
    109783, 224023, 25267, 35596, 47163, 154033, 32265, 20278, 20459, 25494, 92324, 108560,
    168642, 79843, 28710, 31900, 20707, 36707, 95132, 76774, 39315, 197459, 189015, 74872, 70060,
    228200, 189856, 31744, 80407, 32330, 47733, 217469, 188992, 35878, 48064, 120327, 59137,
    25936, 234941, 237441, 27397, 39580, 21233, 35894, 100611, 1559, 75184, 60757, 291315, 168968,
    174907, 1847, 32771, 1142, 52907, 91212, 32466, 168380, 21732, 4817, 102048, 74938, 122505,
    118696, 296875, 97633, 29951, 83340, 79342, 82419, 203490, 50143, 188301, 122312, 30137,
    117044, 189253, 117132, 166772, 237809, 112327, 189958, 175522, 124763, 112350, 79290, 175703,
    22797, 154132, 46438, 169127, 112509, 112542, 74989, 12796, 4487, 27644, 94727, 190632, 34405,
    159475, 193873, 23987, 320287, 198172, 196576, 190143, 191971, 95695, 203768, 268372, 190166,
    262466, 89586, 195622, 227066, 243446, 277959, 301752]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32213, 8212, 59060, 92796, 253908, 49503, 304249, 173679, 10006, 154347, 20589, 102338, 33486,
    33650, 59807, 92418, 51700, 49461, 82791, 138134, 21544, 230402, 47238, 60698, 71316, 33550,
    9297, 9527, 208104, 39796, 129346, 30570, 196922, 116221, 198647, 157563, 1342, 116360,
    188957, 21182, 60509, 11649, 217243, 50971, 110705, 165517, 77532, 251895, 261096, 86371,
    117088, 55940, 224651, 29889, 77663, 81140, 263164, 12721, 269371, 118372, 292846, 4700,
    14543, 113829, 89213, 284493, 291616, 149821, 218148]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [31649, 51, 28306, 47087, 192677, 27343, 35178, 92796, 173679, 25600, 142173, 49503, 48037,
    49508, 94160, 71316, 82791, 138134, 59545, 33486, 229510, 129346, 230849, 9297, 9527, 59807,
    191058, 77532, 104784, 263164, 12721, 192720, 116221, 203342, 52369, 25756, 116813, 60698,
    189214, 86371, 13205, 117088, 41340, 131873, 78191, 4157, 86632, 96840, 4497, 14543, 109696,
    182682, 113829, 315519, 121049, 89502, 319266, 284007, 89876, 90156, 218148]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [28307, 76744, 27343, 116016, 142827, 25600, 10006, 49508, 208104, 102338, 33486, 9542, 59807,
    92418, 20218, 25462, 82791, 33650, 30027, 120450, 83068, 33550, 138134, 25967, 21544, 25756,
    230402, 20908, 224220, 2213, 165517, 2363, 129346, 77532, 54497, 3546, 261096, 30570, 83835,
    269371, 32576, 58968, 31778, 116221, 203342, 26325, 39796, 21182, 39952, 60509, 189743,
    191058, 50971, 61394, 136246, 22384, 86371, 13205, 2522, 117088, 41340, 224651, 11462, 111581,
    30495, 112422, 73014, 96840, 55444, 4459, 4700, 176209, 323811, 317822, 182682, 113829,
    262407, 114293, 311856, 195609, 203940, 34832, 218148]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [31649, 192613, 51, 28306, 47087, 85102, 27343, 76744, 92796, 10006, 25600, 540, 49508, 35178,
    9881, 230849, 35535, 138134, 21119, 129953, 120450, 129346, 192720, 116221, 52369, 21544,
    2213, 165517, 54497, 3546, 41065, 58968, 223965, 102338, 45795, 203342, 25756, 33650, 20908,
    59807, 189214, 191058, 2522, 224651, 131873, 4157, 86632, 96840, 158472, 4700, 32576, 188431,
    122664, 192971, 182682, 305533, 113829, 136161, 315519, 121049, 277112, 89876, 34832, 316862]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13, 8130, 69959, 72, 58955, 92296, 8124, 32245, 28294, 69911, 20222, 28307, 224023, 27343,
    138001, 58968, 25462, 32265, 58980, 76744, 47163, 20459, 20278, 194, 31744, 36544, 276, 369,
    25494, 102561, 212, 217469, 345, 81918, 28357, 32330, 8959, 184423, 20707, 306333, 25756,
    136577, 74578, 31770, 8813, 33282, 151214, 36707, 599, 9026, 145220, 36502, 60241, 10006,
    21182, 28461, 82213, 136209, 32800, 168740, 31939, 154347, 31900, 237441, 675, 116221, 9542,
    25936, 80231, 116037, 51700, 8448, 50024, 38868, 50135, 60046, 33650, 28793, 32771, 203342,
    28675, 74848, 27680, 145085, 86161, 229517, 2213, 2367, 3546, 31778, 120357, 9228, 26325,
    116360, 142878, 168450, 168380, 110677, 234941, 29583, 229336, 212594, 94392, 1033, 38775,
    75042, 25967, 21544, 224220, 204644, 32466, 102709, 39952, 27606, 11017, 10410, 11097, 168100,
    11728, 50971, 122505, 2236, 290788, 26197, 168968, 28988, 30115, 145816, 80606, 130776,
    228322, 54497, 84962, 30141, 22384, 208433, 111467, 166772, 111580, 109469, 232573, 12549,
    97491, 46438, 260498, 41054, 147325, 74989, 29951, 269371, 118372, 75001, 79477, 4700, 37855,
    50881, 100611, 20908, 9260, 91212, 151824, 10911, 60949, 146775, 95634, 29543, 13027, 189214,
    74942, 122312, 118696, 94552, 169549, 152109, 30271, 11984, 53714, 12019, 36976, 11449,
    189253, 2522, 271073, 3635, 2562, 62199, 13846, 251933, 29814, 30412, 167313, 30495, 30511,
    244606, 26908, 158664, 30570, 12614, 29904, 223617, 12723, 132002, 12775, 4459, 208392, 71600,
    34405, 87175, 188431, 37856, 26300, 164049, 214684, 97928, 14260, 218584, 176244, 220011,
    23987, 301333, 15265, 137572, 189404, 194965, 287809, 15811, 279749, 295155, 126336, 126364,
    6904, 16284, 261409, 267303, 31198, 16460, 177382, 177400, 182682, 215342, 135926, 241108,
    301721, 205524, 305640, 311856, 243113, 195609, 203940, 130220, 153435, 311967, 190929, 31290,
    296344, 188757, 312661, 244529, 301752]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [228157, 35161, 32213, 84764, 35596, 47086, 31680, 74567, 25242, 185613, 28906, 52141, 79843,
    80405, 25626, 27397, 288317, 27677, 70661, 8251, 69974, 82791, 39315, 123756, 33472, 35878,
    208104, 79687, 32374, 277437, 28467, 121701, 85330, 21233, 21414, 109973, 181824, 129689,
    110036, 96105, 110630, 22344, 136667, 83554, 37382, 62921, 30637, 207917, 102653, 1294,
    163266, 74749, 70971, 82928, 124239, 92520, 124063, 80866, 95741, 54392, 71124, 136246,
    119135, 13093, 29749, 117088, 128383, 92773, 158102, 146446, 83335, 78256, 198172, 302075,
    189468, 80121, 313041, 149821, 277959]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [35103, 27261, 228157, 32213, 35596, 35161, 25267, 109783, 70052, 8403, 228200, 107458, 79843,
    25626, 189015, 30027, 82791, 108560, 39315, 35878, 27397, 8250, 33472, 669, 21233, 21119,
    59807, 120327, 75184, 120450, 83835, 45724, 208104, 109973, 82928, 189743, 71124, 136246,
    174907, 1847, 258782, 129356, 83554, 13205, 117088, 147586, 79291, 63653, 32576, 233122,
    198172, 95695, 327958, 226907, 264871, 277959]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [31658, 8182, 32213, 47086, 8403, 25242, 31680, 52141, 27397, 28906, 70321, 185613, 25626,
    36560, 170, 8250, 69974, 70292, 288317, 33472, 107458, 121701, 70846, 96105, 165739, 198696,
    85330, 9674, 198637, 21119, 1294, 21414, 283219, 9360, 287534, 32374, 119789, 124063, 22344,
    129356, 83554, 37382, 117088, 30637, 45724, 28467, 31916, 1523, 21535, 109973, 70971, 9715,
    82928, 79687, 129689, 92520, 80866, 110630, 54392, 71124, 29018, 29269, 119135, 21918, 29749,
    3717, 11462, 12240, 147586, 128383, 248737, 143671, 14249, 233122, 42656, 226041, 113249,
    302075, 244489, 155762, 80121, 188934, 260452, 187433, 327958, 226907, 149821, 240011]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [35103, 8223, 8182, 20106, 35596, 47086, 85102, 25267, 35161, 69931, 70052, 170, 107458, 48346,
    25626, 189015, 70030, 8403, 39520, 28906, 30027, 47591, 540, 96105, 165739, 109783, 70846,
    287534, 75184, 120450, 8250, 45724, 33472, 669, 198696, 21119, 21414, 41221, 62009, 83554,
    13205, 72064, 11462, 12240, 147586, 128383, 22780, 83835, 33961, 30637, 12931, 32576, 143671,
    41908, 233122, 42656, 188934, 327958, 216968, 226907, 118417]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [35103, 31649, 92296, 69959, 58955, 25267, 28290, 35113, 35161, 25462, 20218, 85102, 224023,
    28307, 27343, 138001, 25578, 35596, 58968, 230849, 76744, 109783, 170, 45702, 28429, 25494,
    70052, 217469, 32330, 25600, 102338, 107458, 142827, 20278, 8655, 82209, 203342, 38868, 51668,
    237441, 540, 188277, 49508, 92368, 189015, 36707, 52283, 20707, 8448, 222174, 36502, 116221,
    10006, 21182, 35676, 39774, 29087, 25822, 33550, 33282, 120327, 82677, 30027, 21510, 32771,
    9260, 9881, 28812, 29145, 4803, 189948, 35203, 50143, 25756, 145085, 143038, 33650, 27501,
    2367, 10230, 131477, 45724, 20908, 32466, 129953, 120450, 2213, 234941, 1847, 29583, 3546,
    62009, 47766, 46312, 26234, 11292, 117044, 75491, 33850, 30570, 158472, 27644, 25936, 39580,
    21119, 151325, 21544, 45776, 48064, 75144, 189214, 191058, 122505, 110677, 41221, 165517,
    94552, 258782, 129356, 54497, 121470, 217275, 35983, 33747, 54595, 10746, 83554, 93603, 2522,
    72064, 92875, 29814, 3845, 224651, 11462, 12364, 23557, 147586, 22780, 41065, 29951, 269371,
    4459, 4607, 32576, 122664, 26301, 27703, 1085, 271205, 258737, 74942, 122312, 118696, 152109,
    30156, 146903, 194251, 128257, 116280, 86431, 54776, 30290, 30307, 11449, 53772, 13205, 86043,
    54887, 117109, 13846, 86588, 166772, 102098, 23511, 175504, 124763, 109469, 107893, 199095,
    4192, 12549, 12614, 97651, 179197, 12796, 224679, 180311, 34405, 188431, 22131, 143671,
    188543, 23783, 109046, 105569, 97928, 244085, 125247, 176209, 81385, 237206, 323811, 188636,
    15265, 42656, 95695, 182682, 113829, 262407, 187433, 301721, 327958, 136165, 216968, 195486,
    76527, 229981, 307614, 114204, 126832, 227066, 17558, 34832, 316862, 301752, 135771, 253335,
    278846, 328884, 122951, 305810, 278911, 18317, 173298, 325134, 316721, 293714, 162278, 202531,
    297480, 162637, 18982, 302832, 316784, 197902, 245378, 19606, 253191, 101629, 19731, 19804,
    19811, 185514, 211857, 178873, 327470, 150762, 298359]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [13, 27261, 192613, 20106, 228157, 35865, 20459, 32265, 47163, 8403, 48346, 31744, 35878,
    228200, 108560, 189856, 61963, 31900, 138134, 74848, 92418, 84962, 32245, 92324, 192720, 9542,
    79342, 21233, 203490, 47733, 224220, 86161, 30137, 22384, 189253, 167313, 111062, 112422,
    296875, 73014, 12723, 74989, 4487, 4700, 233122, 190143, 203940]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13, 204286, 51, 35865, 192613, 20106, 20459, 47163, 118525, 75779, 69931, 32247, 150, 228200,
    48346, 35178, 35535, 187, 47591, 168703, 189856, 9808, 92324, 92349, 9542, 79342, 189253,
    117237, 189958, 27894, 243919, 232573, 112422, 308622, 195622]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13, 192613, 72, 8124, 47086, 20106, 69931, 8182, 47163, 20459, 35535, 28357, 48346, 136577,
    8403, 47297, 32247, 47591, 369, 245621, 669, 86161, 168703, 9542, 32800, 145983, 61963, 80598,
    30137, 92349, 39520, 1110, 224220, 252459, 96105, 229517, 111467, 30412, 167313, 232573,
    12723, 30637, 12931, 4700, 214684, 308622, 233122, 286293, 188934, 16581, 118417, 257165,
    270555]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [204286, 25251, 20106, 47086, 20144, 20123, 8124, 51, 69931, 35865, 35178, 137, 75779, 20812,
    48346, 198002, 145213, 8959, 35535, 47591, 168703, 92324, 118525, 92349, 216265, 41274, 76730,
    39520, 9542, 50024, 120653, 224220, 40384, 61963, 84962, 224322, 10569, 303767, 167313, 81031,
    48700, 317367, 118417, 287400, 292732]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [35103, 31649, 25267, 47087, 28290, 75779, 35113, 20123, 240039, 58955, 35865, 35161, 51, 35178,
    27276, 35596, 94, 27343, 28306, 113, 27300, 25775, 25578, 35535, 47966, 118525, 45724, 31671,
    123729, 92324, 25494, 217031, 8572, 36396, 79297, 35662, 192661, 230849, 204107, 197453,
    28710, 8851, 35878, 181811, 145213, 51668, 118180, 540, 49514, 35213, 115902, 92796, 95903,
    82209, 306330, 168642, 163131, 32675, 79843, 142173, 181795, 92491, 151325, 9510, 70878,
    184475, 256875, 35961, 45747, 110366, 21227, 118615, 203342, 27397, 21233, 276692, 48720,
    47202, 33282, 32771, 76013, 27717, 70971, 231944, 166059, 168437, 28942, 70060, 45795, 47326,
    45932, 39580, 48560, 45980, 25756, 189856, 279476, 185645, 74828, 168077, 100621, 45790,
    104483, 20908, 59642, 52820, 48064, 48602, 95946, 82862, 70481, 9834, 40384, 118696, 53032,
    79342, 49567, 54247, 96065, 258737, 60554, 311374, 96083, 189214, 206763, 47766, 46312, 45884,
    48051, 283530, 272216, 109430, 145979, 100646, 74938, 191058, 130575, 11204, 271527, 96229,
    55825, 46124, 100575, 13205, 188453, 180969, 303767, 249416, 30396, 55070, 48156, 55143,
    87290, 55337, 47690, 1346, 47356, 50143, 288991, 182019, 26607, 40165, 10704, 152171, 91443,
    36801, 92875, 117132, 96463, 41340, 93691, 182073, 172571, 230506, 175504, 46368, 81031,
    243919, 55362, 232573, 40780, 107915, 111145, 62612, 12448, 295614, 263210, 221777, 12598,
    263164, 35734, 37682, 193699, 182236, 96840, 97651, 231013, 29951, 46172, 27644, 4654, 55640,
    71384, 11803, 154100, 146995, 95342, 111378, 213554, 80678, 182122, 184178, 138626, 72064,
    13795, 117163, 72785, 86588, 158395, 48672, 63321, 46339, 4019, 239443, 211287, 107972, 36031,
    13458, 79907, 41450, 96668, 168514, 223096, 22787, 11500, 86632, 111864, 249915, 154427,
    307576, 97637, 179197, 246319, 167277, 4419, 96856, 41104, 62856, 274270, 4523, 49110, 34393,
    56059, 182342, 47808, 13742, 164024, 105482, 188431, 26301, 125165, 311411, 244085, 257825,
    176052, 64551, 159275, 14543, 105902, 155399, 313993, 14715, 254312, 5569, 139569, 301117,
    283598, 241724, 328244, 328366, 276407, 182518, 35360, 182531, 303597, 46574, 209197, 73370,
    233118, 316562, 249247, 65963, 172863, 46617, 144259, 78483, 66032, 182668, 182682, 33107,
    73764, 182746, 182842, 181322, 168614, 126689, 267435, 315519, 283463, 219128, 307703, 226849,
    283070, 182911, 182922, 289554, 258335, 184893, 89549, 233944, 182939, 201620, 114282, 182953,
    114311, 201668, 44139, 126829, 16986, 149259, 215593, 292298, 183024, 321628, 183052, 316660,
    57736, 89876, 190231, 312764, 149596, 320352, 49232, 266572, 255440, 292355, 212037, 44649,
    212425, 245757, 48240, 34832, 264846, 17651, 305114, 188819, 190275, 114889, 57906, 17692,
    121247, 17935, 92213, 90556, 294817, 106878, 196020, 183242, 183253, 310367, 18761, 270781,
    156103, 183280, 262984, 134941, 227583, 45102, 127664, 322608, 18992, 302832, 202845, 101503,
    99648, 99708, 183353, 156151, 286363, 245378, 183411, 45375, 150226, 258658, 301656, 247823,
    183427, 306213, 292732, 127945, 273445, 127983, 101629, 19731, 162872, 49395]
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [92296, 32247, 8152, 20202, 79160, 47163, 138001, 20514, 150, 192677, 359, 20459, 51870, 38858,
    20812, 32434, 109783, 49503, 25600, 217469, 185049, 211163, 104448, 231, 28601, 20278, 59137,
    25423, 100270, 28432, 39315, 25822, 10036, 80407, 20484, 145085, 185066, 47984, 213090,
    237441, 192720, 47396, 10051, 71065, 48448, 8958, 1559, 95931, 59159, 48037, 100412, 70693,
    85411, 29133, 184958, 10121, 52369, 1202, 180383, 280372, 22373, 122312, 185104, 23151,
    128257, 217160, 12565, 41037, 116221, 9297, 59693, 85587, 116813, 93342, 185701, 32466, 84914,
    311390, 188301, 122505, 2213, 61484, 228396, 185346, 61997, 194249, 11292, 104693, 109449,
    111314, 117044, 97267, 12349, 22659, 109007, 26969, 185968, 96796, 155076, 27572, 143748,
    156836, 185712, 185078, 102781, 2168, 50986, 199053, 129346, 46067, 10255, 33747, 154983,
    54595, 54656, 11357, 105032, 54813, 63145, 124334, 71561, 119211, 185900, 191347, 124344,
    103299, 104784, 86975, 46138, 280491, 3984, 50224, 191370, 97356, 138690, 4157, 100947, 97403,
    21605, 132088, 111772, 32985, 235569, 46431, 108041, 305078, 61824, 12796, 2936, 63583,
    271318, 87596, 316814, 232659, 232719, 219874, 64691, 182466, 32608, 109696, 308622, 192971,
    143943, 138058, 198172, 321374, 319259, 306354, 89137, 247177, 121049, 262485, 235492, 184720,
    126805, 260894, 273011, 297291, 317867, 243292, 222087, 149572, 68341, 316935, 134637, 90156,
    301752, 329210, 101925, 284710, 193145, 24838, 193797, 101369, 257268, 227500, 297480, 227596,
    306568, 81772, 79033, 227758, 293860, 45380, 204053, 188208, 185328, 203016, 253654]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [13, 74524, 27261, 115816, 85102, 69959, 95478, 25354, 95143, 122021, 109863, 173679, 197459,
    110339, 120450, 47150, 26047, 96241, 219240, 95132, 94160, 70086, 207725, 60698, 26031, 92394,
    77138, 49575, 185625, 107515, 91212, 80566, 53570, 12074, 240157, 299016, 63353, 97593,
    197609, 12721, 4487, 105807, 108235, 191971, 319266, 284007, 270348, 44692]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [13, 74524, 27261, 58968, 85102, 39173, 95478, 36347, 197, 27365, 183643, 122021, 197459, 9881,
    120450, 47591, 224132, 96241, 207725, 76140, 47089, 35126, 94160, 47150, 168703, 109863,
    131107, 75887, 81012, 41065, 92394, 103101, 9808, 80566, 197022, 124593, 242038, 112259,
    63268, 12721, 249309, 324242, 106422, 191971, 95440, 277112, 215693, 24831]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13, 204286, 198456, 58968, 85102, 184056, 76744, 45702, 197459, 76661, 20169, 20218, 168703,
    21544, 39882, 20707, 219240, 120450, 192613, 8473, 49575, 185695, 9808, 54497, 41065, 26031,
    96241, 21119, 76140, 9328, 1081, 291315, 123920, 285099, 137799, 104973, 12074, 158296,
    107838, 224651, 299016, 167234, 46357, 97595, 124821, 41507, 184644, 105807, 302630, 136161,
    277112, 49696, 171005, 44700]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [204286, 25251, 69931, 198456, 184038, 58968, 25486, 76649, 47089, 39173, 85102, 36347, 94160,
    47150, 184056, 21357, 45702, 95478, 183643, 75811, 197, 103101, 120450, 184343, 27456, 79246,
    122021, 76140, 219240, 70625, 219320, 81012, 8277, 8473, 47427, 48479, 185695, 9808, 287165,
    9478, 146159, 143153, 167234, 22780, 41065, 35126, 47591, 184095, 217211, 1481, 120653, 9328,
    48099, 96103, 123920, 86270, 97100, 240157, 53803, 12364, 40946, 266740, 97593, 156520, 12721,
    100716, 184644, 277112, 49696, 44108, 316948, 311229, 90657, 244361, 184000]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [204286, 8124, 92296, 25251, 184038, 75811, 8203, 47089, 69931, 85102, 197, 138001, 39173,
    25486, 184054, 47121, 145255, 233, 36476, 20812, 94160, 184422, 47150, 122021, 183643, 168703,
    35126, 35536, 47591, 206334, 108755, 25596, 49503, 21357, 36347, 27456, 28348, 79246, 25600,
    619, 8450, 70369, 10051, 8958, 213090, 151057, 95478, 25822, 47396, 1605, 224253, 48324,
    100412, 47427, 217211, 48479, 9191, 60264, 184486, 48099, 223664, 157867, 39520, 9319, 76837,
    48452, 96063, 168820, 52907, 235874, 100447, 103101, 33603, 9808, 184958, 180383, 311390,
    130774, 214200, 121712, 224376, 141556, 287110, 103299, 22659, 266763, 12721, 21119, 71065,
    35253, 59693, 1481, 9178, 38868, 25983, 116813, 156836, 1559, 129681, 75133, 84914, 29459,
    96105, 22373, 129356, 61997, 33736, 86270, 54656, 104693, 109449, 118708, 172373, 75467,
    63145, 129170, 184565, 71561, 53803, 83630, 184579, 97158, 112259, 86975, 97267, 107850,
    77597, 80978, 280491, 3984, 47507, 4039, 108972, 96559, 4157, 49004, 100947, 97403, 13516,
    266740, 32985, 235569, 249433, 97593, 156520, 96796, 40370, 100716, 242526, 155566, 235917,
    230811, 16741, 89424, 235492, 184720, 277112, 307212, 316948, 262543, 101925, 311229, 18705,
    90657, 101369, 35467, 49770, 101988]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [32247, 58966, 8152, 184931, 100270, 74524, 79160, 20459, 184915, 28432, 80407, 120450, 25423,
    46067, 23151, 181898, 185968, 39856, 91472, 85587, 1650, 77138, 59975, 173735, 10121, 228396,
    10255, 86895, 105046, 119211, 63231, 63268, 155319, 32608, 184981, 134637, 90537, 165245]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [228173, 20336, 8152, 70139, 74524, 20321, 184931, 222349, 168714, 108889, 317, 48371, 80407,
    224145, 74718, 59137, 95263, 52414, 101693, 91472, 197459, 103110, 96021, 163522, 95829, 1650,
    33992, 75887, 229265, 181898, 97100, 105046, 100851, 93149, 119211, 63231, 3879, 105237,
    40311, 51023, 97420, 48186, 97621, 96826, 184981, 171458, 156113, 216115, 101516]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [32247, 58968, 8152, 100270, 207944, 109803, 28432, 184343, 80407, 120450, 23151, 8277, 32434,
    25423, 120653, 146159, 46067, 41065, 59159, 20484, 141294, 39733, 10121, 163522, 54813, 97100,
    100851, 119211, 12364, 40311, 51023, 111772, 40946, 199672, 155319, 184644, 101850, 208929,
    32608, 89137, 247177, 49696, 134637, 90537, 184288, 306568, 184000]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [20321, 109803, 48371, 479, 168714, 184343, 224145, 85561, 46067, 23151, 74718, 25423, 101693,
    84840, 1650, 120653, 1221, 96021, 146159, 163522, 54899, 298, 8277, 59159, 48554, 163313,
    110308, 141294, 33992, 75111, 39733, 276360, 229265, 181898, 54813, 97100, 105046, 124663,
    100851, 93149, 53906, 63268, 206157, 12364, 40311, 40946, 155319, 96826, 183805, 101850,
    183836, 267394, 262449, 114831, 167853, 156113, 184288, 306568, 213899]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [204286, 92296, 25251, 20106, 20144, 45695, 58968, 69931, 8152, 79160, 85102, 184056, 198456,
    20218, 20194, 39173, 187, 20812, 150, 20514, 32434, 20707, 25600, 28429, 25423, 27456, 48346,
    145257, 45702, 20484, 25822, 8448, 8473, 223965, 33510, 168703, 92349, 8958, 213090, 21357,
    29133, 184958, 20278, 36347, 145085, 143038, 27501, 21498, 47591, 20416, 145374, 48448,
    120653, 1202, 216265, 184343, 108620, 109783, 9328, 1081, 9808, 2213, 146159, 29583, 185346,
    46067, 23151, 104649, 231000, 128257, 166709, 11292, 41274, 3845, 224670, 46138, 206157,
    143153, 167234, 246299, 41065, 25936, 1481, 102781, 120450, 122505, 165517, 285099, 53570,
    33747, 41296, 197230, 100942, 166772, 102098, 37492, 122468, 280491, 97356, 12364, 77698,
    132088, 222370, 111772, 40946, 22780, 32985, 97595, 41507, 184644, 159525, 32608, 320248,
    216968, 49696, 316948, 153627, 212056, 44700, 245598, 101925, 300152, 311229, 18412, 215973,
    249490, 262970, 184288, 184307, 210824, 188208, 298343, 253191, 228815]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [32247, 47163, 76661, 20169, 28432, 8655, 207944, 154503, 39315, 96241, 21544, 29087, 26031,
    219223, 100412, 38868, 33990, 21182, 287165, 180383, 137799, 118293, 299016, 33550, 9674,
    70693, 9190, 49575, 311390, 41254, 131477, 240157, 77283, 71561, 235067, 3984, 100947, 111962,
    308622, 121049]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [75811, 32247, 25486, 100270, 298, 28432, 207944, 109803, 95478, 108755, 79246, 183637, 10051,
    100412, 48099, 151573, 22659, 33546, 26030, 39315, 39664, 70693, 9191, 49575, 180383, 175416,
    48112, 41254, 71561, 97158, 12218, 3984, 50224, 4157, 100947, 82653, 266740, 12723, 326648,
    90657, 99400, 101369, 58572, 19080]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [76661, 137, 20169, 170, 28432, 198002, 8655, 51700, 183637, 237464, 207902, 29087, 26031,
    36502, 39520, 71080, 38868, 180383, 3419, 137799, 118293, 26645, 240996, 151573, 299016,
    33550, 9296, 9674, 70693, 21544, 9191, 49575, 33990, 21182, 46265, 224322, 22405, 41254,
    131477, 163522, 77283, 231297, 72925, 82653, 111962, 118417, 51524, 287400, 78918, 18982,
    212929]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [27254, 76661, 170, 198002, 109803, 298, 207944, 183637, 79246, 100412, 9296, 39520, 10051,
    9674, 71080, 33990, 48099, 48821, 151573, 163522, 100851, 71561, 299016, 33546, 27572, 21544,
    9191, 49575, 21182, 46265, 175416, 48112, 224322, 22405, 41254, 284267, 204856, 151602, 3984,
    22659, 100947, 118417, 326648, 307635, 45267]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [204286, 8124, 92296, 25251, 20106, 75811, 69931, 47089, 85102, 198456, 39173, 25486, 47121,
    20812, 47150, 109803, 32434, 25600, 298, 47302, 35126, 35536, 183637, 168703, 122021, 39585,
    10051, 27456, 25423, 47591, 109783, 79246, 21357, 36347, 8448, 108755, 145374, 84840, 120653,
    8277, 95478, 223965, 1605, 48099, 59159, 163313, 9191, 141294, 184958, 39733, 27501, 184343,
    100412, 154363, 1202, 103101, 218641, 33603, 9808, 9478, 120450, 48112, 146159, 231000,
    128257, 190599, 224253, 151573, 163522, 143153, 48324, 39520, 25936, 101693, 102910, 27552,
    9071, 48452, 47427, 48479, 8958, 85587, 235874, 1221, 311390, 175416, 26551, 2213, 3429,
    46067, 23151, 96127, 29620, 41274, 100851, 48646, 206157, 96559, 46431, 41065, 12721, 155076,
    21119, 71069, 35253, 110308, 96105, 291315, 40480, 130776, 53570, 11236, 46091, 33736, 224376,
    86270, 121516, 93603, 54813, 97100, 23424, 124663, 184565, 97134, 185196, 71561, 41296, 78044,
    97158, 12218, 122468, 224670, 78094, 77597, 151602, 280491, 3984, 47507, 219472, 12364, 22659,
    97373, 122138, 40309, 242078, 100947, 111772, 40954, 22780, 32985, 63480, 156520, 184644,
    183805, 101850, 208929, 159525, 242526, 273409, 183836, 267394, 321374, 306354, 89137, 312610,
    16612, 247177, 49696, 321976, 316948, 262543, 153482, 307761, 101925, 300152, 311229, 18412,
    234393, 271667, 99299, 167853, 90657, 99400, 101369, 58572, 184288, 306568, 49770, 213899,
    45376, 271199, 74381]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [27254, 184038, 20144, 184056, 79160, 94160, 100270, 20194, 145257, 58968, 48346, 207944, 25596,
    52369, 151057, 22405, 20278, 8473, 47396, 266763, 8152, 92349, 25822, 20484, 59693, 50224,
    4157, 266740, 14905, 44108, 245598]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [27254, 184054, 47152, 184422, 94160, 20321, 145255, 151057, 20707, 75111, 96021, 22405, 36380,
    79668, 79602, 479, 49503, 33992, 266763, 59224, 95829, 48554, 59693, 9178, 38794, 276360,
    163794, 174868, 10569, 48821, 105046, 77282, 80978, 4039, 4157, 49004, 14905, 44108, 90590,
    270673, 156113]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [27254, 20144, 184056, 79160, 20218, 20194, 145257, 58968, 207944, 33546, 479, 48346, 29125,
    22405, 20707, 25822, 20484, 8473, 33990, 20278, 92349, 79602, 9674, 9328, 21182, 224322,
    10569, 48821, 41254, 197230, 204856, 167234, 292595, 118417, 44108, 44700, 245598, 210824]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [27254, 20144, 184054, 47152, 184422, 94160, 154020, 58968, 48346, 151057, 20707, 75111, 96021,
    22405, 25596, 79668, 79602, 33546, 479, 33992, 2277, 266763, 8293, 92349, 95829, 8544, 992,
    276360, 21498, 2236, 253969, 10569, 48821, 77282, 197230, 204856, 167234, 80978, 4157, 97562,
    155566, 44108, 149565, 44700, 245598, 90590, 156113, 311271]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo3.R11.PosZ
