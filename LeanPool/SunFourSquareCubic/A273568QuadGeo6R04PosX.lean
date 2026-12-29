/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R04Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R04.PosX
/-- Packed bitset 0 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask0 : Nat := sunMask% [
  "f5fb00ff8150f18101f3a32g14/7a3f3fffffff58f00f19f22f18300ff8988ff81ffff85f0f1810ff18100",
  "f7a3b3ff8900fb814ff18f20g120/05fb000f83108f83814fe74g13/37fb2303930f89f300219760ffffff",
  "0f83800f87f00197c00183088f838037b3bf4f8380f3834f81832005f9100585508f851109899g19/03811",
  "0ffffff0191700183300985900f81ffffffff01811fc981102fe3b30f8110ffffff8381708ffff8898ff88",
  "b8ff9a98g15/bfaffb8f8ff889afff89dff8cfcffc898ff8afafff8b8ff8f98ff9cdeffcafbffbffffffff",
  "8fffc98ff805ff041d891485812f05c1g14/bfabab078f008d8b88f591f0f58300f585880f91f2ffffff0d",
  "810087c50827b3a34fc544f7a94f858120effbaaffffffffefefefabag14/bababebabeaebabbbfbbfbffb",
  "ababebabaaefaffaebafaaefabaaefabeaefababffbbbbfbebefefabaa45fff1c1f311c1f14f41f18g14/7",
  "f323cbf99fc1f30145f52141f34151f1914ff1f141f5814ff101cff10167f7a3fffffff3f14fd3f12107ff",
  "00238110c5cd4g19/33f3630385028183008999a8ffa3220181902fe3f2018f804dc54481c1f027a3a32fa",
  "b22g12/05f940f3f3508185413f915g19/a3a37a81834085916101cf40898dc80f81f023bfe20991c089a9",
  "c827f3fbfffffff3c34f8181f00ff9010ff191ff81014fc54g13/3fab238f8988ff93100f95200f83002f8",
  "f80ff99f8ffffff4fd54f8fc5042fa3a30f810fff81cfff8120affb2227af72b7a32327a32g13/37a363ff",
  "ffffafb3a23ff373ffffff27a3a22fe3f227b7a227a326a7e33237f3b32ff322f7a36fa7a32f45f9f045af",
  "f0c5e5f5f5a1g14/37f3f387adf085aff00fb1f0ffffff05a5f0ffa1f4ffffff05f1f095a1f027a3f31fa9",
  "f0f7a1ffa7a3ff05ff20ffffffc5a72111b73g13/33a7238bafb891b73f01b72001a7f0f1a7b09fb7f109a",
  "7a0ffffff8fa72027afbf0fa731ffaf6ff9a720g120/17f902178d1297890317890g13/37ab231ff9029ff",
  "b02g12/178f829f89f217cf92978902978902f7bbf39f8d02f7c94f978f22ffffffff8511cfc545ff810g1",
  "3/bfa3639f818f8f830f8f912fcfc7458f81818f81f1ff8581cf8101ffffffaff3ab8f8101ffe36f8f8f21",
  "37fb33118f31d5cd6df1890g13/37ab233bab2299af0075dd6f119b51f599b15fcdf4118da011890291890",
  "037aba71f8f0ff3c94f99c9b827fb620191f0859501g18/33b323039100899b8f019120ffffff0591900fd",
  "1fff1b59401f10081910c27b3a34f9100f3f14f8999a8ddfdcf898fdf99999f8d898g17/ef8bab8ffb8bag",
  "13/898b8f8fafffa98d8f8f898f89898fafabbfaf899ffb89cf898dff85f9ff8181bf89812f8d813g13/b3",
  "a32f83816ff1f32f919f2ff1832f81cfbfafa3ffa1a5af8989efc1852fa7a3af8fc12ff3937ffffffff5fb",
  "1f9193f1d1931111931g14/3b33353933191931115973111931f1193d11fd3f1999f99ffffff91931137bf",
  "b3ffbbbbfb9bdf91973135f9f06dc556a1810161f38g13/33f3f3ab8b88a1f7082191f02193002191802f8",
  "ff029858025a100a181f027ebab2f8110fb89cfffffff25fd4f01857fffffff01858g13/33a72f83850f99",
  "cf8f45d76f45cf4f11f58f0f97ff01958fffffff8f850f2fa7efffffffffa76f83876f2ffba32bb3b2efe7",
  "ef2ba3ag13/bba3f32bb3b3ffffff2bb3a26fb3a22bf3a22fa3f22ba7a2aba3a2aba3b26fa3a3fffffffba",
  "fefefe7f647fd5f0fa11f8fb13g19/33a33fffffff93a3ff03b13f23a31f03a1ff0fa1ff23a7bf23a3ff83",
  "a11f37f3bf0fa11ff3f17f8ba13f07f9240ff13481f12501f12g14/3f32783ff2691f33505f12c89fbac01",
  "ffa41ff1f505f5a441f13581f52527f3a70ff174f3f17f83fbf4fffffff3a3f2f3a72ffba72g15/afabf3a",
  "322fffffff3b72fffaf22f7e7efffabfafba7a6f7f766f3a322ffa3a3ffa326ffa3fff3af22g120/cdfffc",
  "cfcffcc7cf45f7ff6g13/77ef67f7cf44d5df5545dfe4f7ef6645cfc44fcff445cfc445ff44c5cf44f7ffe",
  "75fef44f7df5fc5cf66"]

/-- Packed bitset 1 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask1 : Nat := sunMask% [
  "f5f900ff8110f18101f3a32g14/3a3f3fffffff18f00f19f20f18300ff8988ff81ffff85f0f1810ff18100",
  "f7a3b3ff8100f3814ff18f20g120/05fb000f83108f83014fc74g13/33f32303830f81f300019320ffffff",
  "0f83800f83f00187800183008f830037b3bf0f8300f3834f81832005f9100181108f811101811g19/03811",
  "0ffffff0191300183100181900f81ffffffff01811f81811027a3b30f8110ffffff8181308ffff8898ff88",
  "98ff9898g15/bbaffb8f8ff8898fff899ff8cfcffc898ff8afafff898ff8f98ff9cdcffcafaffbffffffff",
  "8fff898ff805ff0005811085810f0581g14/bfabab078f008d8b88f591f0f58300f581800f81f0ffffff05",
  "810085810027a3a34fc544f7814f858120effbaaffffffefefefebabag14/bababebabaaebababfbbbbfeb",
  "ababebabaaefaffaebafaaefabaaefabaaefababffbbbbfbabefebabaa45fff141f111c1f10f41f10g14/3",
  "f323cbf98fc1f30141f12141f30151f1914ff1f141f5814ff101cff10167f3a3fffffff3f14fc1f12105ff",
  "00018110c5c54g19/33f3230381008183008999a8ffa3220181902fa3f2018f8045c5448181f027a3a32fa",
  "322g12/05f940f1f1508181411f915g19/23a362818340019161018f408989c80f81f023a7e20181408989",
  "c827f3f3fffffff3814f8181f00ff9010ff111ff81014fc54g13/3fa3238f8988ff83100f91200f83000f8",
  "f80ff89f8ffffff4fc54f8f81002fa3a30f810fff814fff81202ffb2227af32a7a32327a32g13/37a323ff",
  "ffffafa3223fb333ffffff27a3a22fa3f227a7a227a322a7a33237b3b32ff322f7a36fa7a32f05f9f005af",
  "f0c5e5f5f5a1g14/37f3f307a1f085aff00fb1f0ffffff05a1f0ffa1f0ffffff05f1f085a1f027a3f30fa1",
  "f0f7a1ffa7a3ff05ff20ffffff81a72111b73g13/33a7238bafa891b73f01b72001a7f0f1a7b01fb7f101a",
  "7a0ffffff8fa72027afbf0fa731ffa76ff1a720g120/17f90217891297890317890g13/37ab2317f9029ff",
  "b02g12/178f821f89f2178d92178902978902f7bbf31f8902f7894f978f22ffffffff8111cfc545ff810g1",
  "3/bfa3238f810f8f830f8f912fcfc7458f81818f81f1ff85818f8101ffffffaff3a38f8101ffa36f8f8f21",
  "37fb33118f11d5cd45f1890g13/33ab2333ab22918b0055dd6f119b11f199915fcdf4118d8011890091890",
  "037aba31f8f0ff3894f9989b827fb220191f0819101g18/33b323039100899b8f019120ffffff0191900f9",
  "1fff1959001f10081910027b3a30f9100f3f14f8999a8cdfdcf898f9f99999f89898g15/efef8b898ff98b",
  "8g13/89898f8f8fff898d8f8f898f89898fafabbf8f899ffb89cf8989ff85f9ff81813f81812f81812g13/",
  "b3a32f83812ff1f32f819f2ff1832f818fbfafa3ff8185af8989af81812fa7a3af8f812ff3917ffffffff5",
  "fb1f1193f191931111931g14/3b33313931191931111933111931f1193911f93f1999f99ffffff91931137",
  "bfb3ffbbbbfb9bdf91933125f9f065c554a1810121f10g13/33f3f3ab8988a1f3002191f02183002181802",
  "f8ff0218580218100a181f027a3a32f8110fb89cfffffff05fd0f01851fffffff01850g13/33a72f03850f",
  "898f8f45d56f45cf4f01f58f0f85ff01858fffffff8f850f2fa7afffffffffa76f81852f2ffba32ba3b2ef",
  "e7ef2ba3ag13/3ba3f32ba3a3ffffff2bb3a22fa3a22bf3a22fa3f22ba7a22ba3a2aba3b22fa3a3fffffff",
  "bafefefe7f647fd5f0fa11f8fa11g19/33a33fffffff83a3ff03b13f03a31f03a19f0fa1ff23a7bf23a3ff",
  "83a11f37f3bf0fa11ff3f15f83a13f05f9240ff13481f12501f12g14/3f32703ff2491f33501f12489fbac",
  "01ffa41ff1f501f5a401f13581f12527f3a70ff134f3f17f81f1f4fffffff3a3f2f3a32ff3a32g14/bafab",
  "f3a322fffffff3b32fffaf22f7e7efffabfaf3a7a2f7f766f3a322ffa3a3ffa322ffa3fff3af22g120/cdf",
  "ffccfcfdcc5cf45f7ff6g13/77ef67f7cf44d5df5545df64f7ef6645cfc44fcff445cfc445ff44c5cf44f7",
  "efe74fcf44f7df5fc5cf64"]

/-- Packed bitset 2 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask2 : Nat := sunMask% [
  "fffff4ffdffffffffdg20/eg11/8ff0ff9ff3ff9ff8g29/dffffffffaffeffbffffffffcg120/4ffff0fff",
  "ff1afag21/3fffff3fffffcffffcfffff0ffffff0f8ffcffffff4g11/afaffdffffff6ffff2ffbfff8ffff",
  "82ffff23fe7f2bfbff7g24/3ff3fag11/3fffbfe2fa7fag30/bfbffbffffffaff7fadfffffdfffff9f9fff",
  "bfag15/bfaffffffffe9fbfff9fdffafffffe9f8ffaffffffdfdg29/bffffffffb7ffff75fffffffbg27/3",
  "ffff99fbff9ffbff1ffbff9fffff9g18/9ffffdg14/bffffffffdg120/cffff9fff7fdcff5g26/dffdffff",
  "ffffefffffdff7fdg12/eg11/cg23/dff7f91fffff3ff7g26/3ff3ffffffffbf93ffdfdfffffb3ff9fdfff",
  "ffffff5fdg21/7g17/6ffff2fff7f48ffff5bg23/bffbfa9fcff0dfdff50ffff8afedf8g18/8feffdg24/4",
  "g13/81fdg18/7faffffff9ffff93f84ffffaffbbfa7f9ff9g18/dffffdffffffffafffffb1fffff3f8ffff",
  "feffffffbfabg37/bbffffbffffffaffffaffffffeg31/bfffaffbfffffff1g30/3ff7ffdffdfa8ffff8g1",
  "5/5feg18/dg16/2fff9ffag10/bffffffefffffbfbg17/efffbffffbffbfffaffffbffffffffbfffffffff",
  "eg11/efag147/1fffff1fddg10/bg15/7fbbff1ff9g20/1fdfffffffff5fdg21/bfbffffff9ff9g14/5f7g",
  "27/7ffdffdffcfdfffcfdffffff7ffffd5g11/dg32/cg125/3ffff33ff9f09ffdfdg18/3fffff1ffff08ff",
  "bff1ffff0ffffff0ffdf8g35/6fff9ffaffbfcg18/afbg21/9ffbffffcbg14/8g13/cfffffffff8fbfffff",
  "ffffafafffffbdffffffff8fffff9ff1ff8fb9g29/1fffffbffdfffffffb3ffdg11/eg23/effffffff7g13",
  "6/c5ffffcdg40/dffffff7fffff7g10/cdg10/eg11/eg135/bffffbfffbfaffffffbfbg15/bfbbffbffbfb",
  "ffffffffbffaffbffag26/bg26/efffffffff1ff8ff1g32/9fb3ffffbfffffffff8fb9ffffffff6g23/afb",
  "ffffff1ff8ff3ffefffffbfffffafffffeg35/efffffefffffbg11/eg11/eg11/bg28/effbg23/bg23/bff",
  "eg38/bfffffbffffffffeg240/"]

/-- Packed bitset 3 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask3 : Nat := sunMask% [
  "fffff5g11/dg20/eg11/8ff1fffff3ff9ffag38/affeffbffffffffcg125/bffffffffag44/3ffffffffag",
  "23/ag14/3ffbfffffffff2ffff2ffffffbfbff7g24/3ffbfeg11/3fffbfe2faffag32/bffbffffffafffff",
  "dg17/bfbg26/e9fbfffdg11/bfbffaffffffdfdg44/7ffffffffbg27/bfffff9fbff9fffff1fffffbg24/9",
  "g19/bffffffffdg125/dffffffdff5g26/dffdg44/dg23/dff7fd9g38/bg10/dg11/bbg14/dfdg39/6ffff",
  "2ffffff8ffff5bg23/bffbfe9feff0dffff58ffffaafeffag18/9feg27/7g13/81g20/7faffffffdffffb3",
  "ffcg11/7fbg35/affffff5fffff7fffffffeg47/bbffffbg11/ag42/ag10/5g30/7fffffdffffe8ffff8g1",
  "7/eg42/ag17/efffffffbg21/bfffffffbfffeg13/bfffffffffeg13/ag147/3g19/bg15/7fbbff3ffbg32",
  "/7g25/bfffffffffbg47/dffdffcfdfffcg26/dg32/cg130/3ffffffdg29/dffff7dffbffdffff6g11/eg3",
  "5/6ffffffeffffeg18/eg31/eg29/eg21/efeffffffdffffffff9g11/dffdg29/1fffffbffdfffffffbbg4",
  "7/7g368/bg17/bg19/bbffbg16/efffffag66/cff5g32/9ff3g26/eg23/affffffff5ff8ff3ffeg11/ag41",
  "/efffffeg17/eg11/eg11/bg55/bg23/bffeg53/eg240/"]

/-- Packed bitset 4 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask4 : Nat := sunMask% [
  "fffff4g11/dg20/eg11/8ff0fffff3ffbg41/effeffbg129/5ffff1fffffbbg23/3fffffbg10/dfffff1ff",
  "ffff7fefffffffff5g11/bfbg14/7ffbfffbffffb2ffff2ffeffbbfbff7g27/7feg11/3fffbff6feffeg42",
  "/aff7fbg125/7g41/bffbff9fffff1ffbg47/bg129/effffdffffffcff5g29/dg14/dg17/eg11/cg26/7ff",
  "9fffffbg29/bff3g10/dfffdfffffffbbg14/dfdg39/6ffff2ffffff8ffff5bg23/bffbfa9feff0fffff70",
  "fffffefeffeg18/8g29/7g13/83g20/7ffffffffbffff93ff7g11/7g43/b7fffff7g14/bfbbg37/bbffffb",
  "g18/eg31/bfffaffbfffffff1g30/bfffffdffdfag23/eg39/dffag17/efffffbfbg21/bffffbffbfffaff",
  "ffbg18/eg11/efbg147/3fffffbg13/bg15/7fbfffbffbg20/7g11/7g35/bg47/dffdffcfdfffeg59/eg13",
  "0/3fffbfbdffffdg18/7fffff5ffff0cffbff5ffff4ffffff7ffffeg35/6g32/bg24/bffffebg28/eg11/b",
  "g11/effffffdffffffff8g11/8fb9g29/1fffffbffdfffffffbbg14/eg32/7g368/bffffffffbffffffffb",
  "fbg17/bbffbffffbg11/eg32/bg36/bff8ff1g32/bff3g14/eg11/6g32/5ffaff3ffeg11/afffffeg35/ef",
  "ffffeg17/eg11/eg67/bg23/bg47/bg249/"]

/-- Packed bitset 5 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask5 : Nat := sunMask% [
  "fffff5g11/dg20/eg11/8ff5ffbff3ff9ffag38/affeg11/cg125/afffffbffag38/efffff7ffffffffaff",
  "eg20/bg14/2g11/e2ffffaffefffbfbg27/3ffffeg11/bfffffe2faffag32/bffbffffffaffffadg11/9fb",
  "fffbg28/e9fbfffdg11/bfaffag53/7g44/bffdfffff1ffbg56/dg125/dffffffdff5g26/dffdg68/dff7f",
  "d1fffffbg32/bffffffffbf9bg10/bbg14/dfdg39/6ffff2ffffff8ffff5bg23/bffbfe9feff4dffff5aff",
  "ffaafeffag18/bg29/5g13/c5fdg18/7faffffff9ffff93ff4ffffbffffff7fbffbg32/affffff1fffff3f",
  "8fffffeg53/bg11/ag42/affbfffffff5g33/7ffdffdfe8ffffcg15/7feg39/9ffag17/efffffbfbg21/bf",
  "ffffffbfffaffffbg18/eg13/bg147/3fffffbg13/bg15/7fbbffbffbg32/7g25/bffffffbffbg47/dffdf",
  "fcfdfffcfdg57/cg130/3fffbfbdffdfdg24/dffff4dffbffdffff0g47/6fff9ffeffbfcg50/eg29/cg23/",
  "eg15/8g11/8fb9g29/1fffffbffdfffffffbbg14/eg32/7g142/eg41/dg12/7g10/cdg22/eg135/bffffff",
  "ffbffffffffbfbg17/bbffbffbg10/bffffffffag26/bg36/bffcff5g32/bfb3g26/eg25/bffffff5ff8ff",
  "3ffefffffbfffffafffffeg35/efffffefffffbg11/eg11/eg43/bg23/bg23/bg297/"]

/-- Packed bitset 6 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask6 : Nat := sunMask% [
  "fffff5ffdffffffffdg32/dff7fffff7g35/dg23/dg120/4ffffdffffffeg23/7g16/dfffff5ffffff7g11",
  "/4g11/effffdffffffeffff7ffffffcffffd6ffff6ffeffefffff7g27/7feg11/7ffffff6feffeg42/eff7",
  "g127/7dg40/ddffffdfffff5g35/dg23/dg120/dffffdfffffddff5g26/dffdg14/dg29/dg23/dff7fddg4",
  "9/dfffdg23/dfdg39/6ffff6fffffccffffdg29/edfcff4dffff5cfffffefeffeg18/dfeffdg24/7g13/quadGeo6R04PosX_c5",
  "g20/7ffffffffdfffff7g14/7g44/5fffff7g68/eg11/eg35/eg10/5g30/7ff7ffdffdfeg21/7feg35/6ff",
  "fdffeg17/eg25/eg15/eg23/eg13/eg147/5fffffdfddg26/7fffff5ffdg20/7g11/5fdg30/dffdg14/dg3",
  "2/dffdffcfdfffeg59/cg130/7fffffedg29/dffff7dfffffdffff6ffffffeffffeg35/6g54/dg37/effff",
  "fffffeg11/efeffffffdffffffffdfffffdffdffdffdg29/5ffffffffdg56/7g379/eg47/eg59/efffffff",
  "ffdffcff5g32/dff7g26/6g23/effffffff5ffcff7ffeg11/eg41/efffffeg17/eg11/eg389/"]

/-- Packed bitset 7 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask7 : Nat := sunMask% [
  "f5fb50ffcd54fbf9f5g19/7abf3fffffff58ff0fbbff3f18b64ffffffffc9ffffcdf4f989g18/66ff8f4ff",
  "3af63g120/bffffadf8fd8bffff9dfefcg13/bfffebffffefbdfff8bdfff8g12/dfcffbdddffdfdffe89ff",
  "ff9g10/eeffbfdfbfafef47fff4f7e5f48f8ff14bcdg20/d7f5f4ffffff9b9ff1f38bf4ffffff1fd9fffff",
  "fff8f89ffcffff1ffffffffeff6ffffffa3a7f3g121/5ff56fdaf5ff7effffdeg17/affbffff44ffaff8fd",
  "bff0f5af4g12/bfffffffdbfc8f7ff49ffffffffef66ffafcff7ef67g132/ebf1ff49f5g23/dfffbf3f34d",
  "fff14ffbf5ffffff6ffbfb5df5fdcffff9cffff3g15/5ffffffff17ff7c238bf8g24/33f36bffffff8183f",
  "8899fe8ffab6effffff2febfb5dfffccdcfef81fff9g24/67fff2f3f3f2e7e7f73fb7g21/7f7fea3abf2ef",
  "fff723fff7ffffffefebg14/abfffbg13/7e7ffe7f7f7affbff3ff3d1ff83f97fc74g13/3faf63ffffecff",
  "93f12fdf622fab44ffffffffdbfdffffffefdfcfafff45g14/97cfffe36faffbfb27fffbb7a3fbffag27/a",
  "ff3fbg18/bffbfb7ff7ffafabffa7fffbfffffffff7fff7a7ffafa3fff5f9f0cdaff8cfedfdfdbg15/bfff",
  "f3dffdf4ffffffaffff2g15/bffffffffadf9fffffff1ffffffffeffef7adffa7afff8dff73fffffff7fff",
  "39fff7g13/b7ff67dfffff95ffff9dfff1c5fff5ffffff9g10/7ffffff8fff61g16/efffff63g120/37fb7",
  "b37bf73b7abf33faf7g13/3faf73ffffffbffff3g18/bfebff77eff7bfabebb7ff63ffffffffefffffefef",
  "bfaf63ffffffffddf5cfd5f5ffd5g17/7f7dff5ffcfd7ffcfdfffcfdff5ffffffcfddfdfff7ffcfddfdg24",
  "/efffff3ffb777dcf7fdfcdfdf9afcg15/ab677fff6699aff6fddfef39fb55ffffff5fcfff7feff6999bfe",
  "9bff45g14/cf4fbfefff27fb732bf3f4cffdfdg18/33f3e75fff448bfbff4fff64g12/8ff9fffffffffbf9",
  "c88bffcg10/766f7f5cffffffffdfddfedefdffbbfffafadcg17/efffffeffbabg20/afeffffdedffefa9c",
  "fedffcfffffffffefffffedcfefefff8df9ffffffff8f99ffcdddg18/effffdeff9fbffbb9fffffdfeg14/",
  "dfdff89b9efcdffeg15/9g12/b5f9fbff3dfd7ff1ff75g15/b3f35ff77f9ff3ffff9f731f9b5fffffff9fd",
  "bfbg12/9ffff3g14/9fdfffff77fffffefdc556f3b7f7f9f7cg14/bfbffffffeef9fffcf99ff4f99fddfff",
  "fffffeffffdcdfcfdf9ccf3fff5fffffffff776ffafefffffffedffdf45c57fffffffcdcdcg13/77ef6fdf",
  "f54fddefff4ddf6g13/5fdfffd5f5g28/e76fe7e76f7ffbff7bb3f6ffffff3fag16/ba3f37g11/3bbff67f",
  "fbffffffff3febfb7ff7f6bbabfabbfff3g14/afffffffff67fffffff1ff8ff1g20/77g16/1fffff37fbff",
  "ffffff0ff9ff77f7fffffbg21/7f5ffafffffa7fd7fffffffaffdff2bfd6g14/bf76fffffefffffff3fff7",
  "febffefffffff3g12/bfdffffff7g10/7fff7f77fb3g11/3b3f7f3b7fffbf77g20/7f777fffffffbbf7fff",
  "bff7g15/7f7fffffff3ff77fffffffff77fffb7ffffbf77g240/"]

/-- Packed bitset 8 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask8 : Nat := sunMask% [
  "ffff54ffeffffffff5g20/eg11/8ff0fffff3ff8f6g21/cg19/7effbfffffaff3g120/bffffbfffffbbfff",
  "fdg18/bfffefffffeffffffdfffff9g28/edg16/efffbfdfbfafff4ffff4ffe7f78f8ff5g24/dff5fcg11/",
  "1ffcg21/efedffeffff3g11/effffffafa7f3g124/76ffff7g35/c4ffbff9fffff1ffbf4g23/ccffff69g1",
  "0/66ffbfcffffff7g132/eff1ffeg26/dfffff3f3ffffffcg17/dffdffeffffdcg20/dffffffff9fff7dbf",
  "bffbg24/bff37fffffffffdffddffffdffbf7g13/dfffffdfdg33/6ffff2fff7f7efeff7bg28/ebffff3ff",
  "fff72g29/affffbg14/e7ffffffffag13/83g20/3fff6ffffffcff93f12ffff2ffaf6g19/efffeffffff5g",
  "14/b7cfffe7fffffffbffffffffag38/bg30/efefffeg19/afffafabfffffff1efeffbg24/bfffffdffdf6",
  "g39/dfffffff1g11/efffdffafafff9ffffbg12/bg21/efdg11/9ffff9cg29/8fffe9g144/3fff7bbfbfff",
  "ffffffbfbg15/7fbf7g37/7g35/bfbff3g11/7g30/dffdffcfdfffefffffcfdg21/cfdg27/efffffffff7f",
  "ffef7fffcfffffffeg15/ab6fffffefffag13/5g21/dfffffffeg15/ef4fffefff3fff732ffbf7cffdfdg1",
  "8/3fffff5fffd48ffbff4ffff4g27/ddcg16/76fffddg15/eg11/bfeg17/efffffefffabg28/efffffefcf",
  "ffffeg16/dffffefff8g11/8f99g29/dfffffbffbfffffffdg18/dffdffdffcg40/3fff7g22/bbfffff7g1",
  "3/b7fff7g25/bffffbg23/7g248/b3f7ffffffbfbg17/b3g14/bffff6g29/eg39/3ff8ff1g62/7g32/5ffa",
  "fffffafff7fffffffafffffefffeg17/6fffffefffffff3fffffefffeg29/7g17/7g15/b7ffffb7g46/bg4",
  "2/77fffb7ffffbff7g240/"]

/-- Packed bitset 9 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask9 : Nat := sunMask% [
  "fffffdffef76fffdf5g20/abf3ffffffff9ff1ffbff3g20/edf5ffdg19/66ffef6fffaff3g125/bfffffbf",
  "ffff9g22/ebg11/9fffff9g29/dg22/dfffafff5ffff5fffff7ff9ff5dffdg20/dffdfdffffff9f9ffdfff",
  "ff7ffffff9g11/dfdffffffff7g11/7ffffffbfbff7g125/effafffffefffffeg25/ccffaff8ffbff8ffff",
  "4g23/ddffff79g10/eeffefcfffeg138/3ff5ff5g23/dfffff3f3ffffff4ffff7ffffff6ffffbg17/3g15/",
  "5ffffffff9ffffebffffeg24/bff76bffffffbff3f89fffeaffff7fffffffbffffbdffffddg10/dg144/eg",
  "13/a3g20/3fff63ffffeeffb7fb6fff663fff66g29/7g15/7ffffe7ffag13/afffffag27/bff3g26/7ff7g",
  "23/7ffffe7ffafa3fffffff3efafffffefffffbg20/3dffff5ffffffaffff7g35/1g14/efffafafffcg16/",
  "7dg22/7dfffffdfffffdffff5cffff7ffffffdg10/7g11/7g144/3ffbfbg12/3fff7g13/7fbf73ffffffbf",
  "fffbg24/7feff7g10/73g16/efbfag14/7ffddf7ffddg20/dffdffffffffcfdfffcffff7ffffffeg11/dg2",
  "9/efffff3ffbf77fef7fffcffdffffdg15/ab677fffef9fbfffffdfff3fff57ffffff5fffff7fefffdfdg2",
  "3/ef4fbfefff6ffff76ffff6fffdfdg18/7fffe75fffd5cfffff4fff64g12/dg15/ddg16/eefff5cg29/cg",
  "17/efffffeffffbg36/dg23/cfffffff9ff9g10/99ffcfddg23/dfffffbffbf9g24/dffdg46/bffd7ff1ff",
  "75g16/3f3fff7fffff7ffffdf775fff7fffffff9g22/3g23/7fffffeffff76ffb7f7ffffeg24/eg11/6g35",
  "/7fffffffff776g18/6fef7g25/7fff7fdfffcfdfffff4fdf7g13/5fffffdg31/efffefeffffffbff7fbff",
  "6ffffff3fag17/abf3g12/3fffff7g11/7g37/efffffffff6g14/1g20/7g17/5fffff7g11/4fffff7ff7g2",
  "9/5ffeg45/6g17/7fffffeg47/7g18/7ffb7ffffff7g33/bf7g22/7f7g10/77fffffffff77ffff7ffffbff",
  "7g240/"]

/-- Packed bitset 10 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask10 : Nat := sunMask% [
  "ffff54ffeffffffff5g20/aff3ffffffff8ff0ffbff3fffffcg20/cg19/eeffef6fffaff3g125/eg11/dg2",
  "2/efffffeffffffcfffffdg29/dg16/eeffffdfffefff4ffffcffefffff8ffddg23/dffdfcffffffff9ffd",
  "fffffcg20/cg20/effffffag129/7fffbf7g35/ccffbff9fffff8ffff4g23/ccffff69g10/eeg147/1ffcg",
  "26/dfffff3f3ffffffcffbg14/dff5g29/5ffffffff1fff7f3g41/9ffbffdffffffffb7g13/5fffffdg35/",
  "effffafffffbffefffbfbg26/effbffaefffffag34/bg14/efffffffffeg13/a7g20/3faf63fffffeffb7f",
  "32fff62g28/effffff7g15/7efffe7ffag19/ag30/7g26/7ff7ffefeg18/7ffffefffafabfffffff1g30/b",
  "ffff7dffff5ffffffaffff7g35/1g18/afafffeg16/7ffff7g17/67g17/7eg33/77g23/7g120/3ffb7bbfb",
  "fffffffff3fff7g13/3fbf73g36/7feg29/efefbfbffbg11/7ffddf7ffdg20/7dffdffefffffcfdfffcg23",
  "/cg29/effffffffb7fffef7fffcfffffffdg15/ab6fffffefffbfffffdfeffffb5g21/dfffffffeg15/cf5",
  "fffefff7ffb736ffff7fffdfdg18/7ffbf75fffd4cffbff4fff74g28/dcg16/76fffddg11/dfffefffffbf",
  "ffffafcg17/efffffefffabg28/efffffefcfffffeg15/efffffefff8ff9g10/99g29/dfffffbffbf9g24/",
  "dffcg25/dg12/bfffffffbfff7ff3g19/bbfffff7g10/bffb3ffb7g30/3g23/7fffffeffff7fffb7f7ffff",
  "cg23/eefffffcffdff4ffffdg15/ddg13/dfffffffff777g132/7ffbff7fbff7ffffffbfbg17/b3f77g11/",
  "3fbfff7ffbg14/7ff7fffffffefffff7g39/1g38/1fffff3ffbg14/7ff7g29/5ffafffffbfff7g10/dffag",
  "20/76fffffefffffffbfff7fefffeg29/7g10/7g22/bff7ffb7ffffff7g33/bf7g22/7g12/7g10/77ffff7",
  "ffffbff7g240/"]

/-- Packed bitset 11 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask11 : Nat := sunMask% [
  "ffff71ffcffcfffff5g20/aff3fffffff5dff5fffff3f1af6g15/cff5f9dg19/76ffbf6ff3aff3g125/bff",
  "ffd9fffff9dfffcg17/ebg11/dfffff9g18/dffffdfffffd9ffff9g16/dfbfffff7ffff7ffffffff9ff1db",
  "fdg20/dff5fdg11/bfbg24/dfffdffff1g11/7ffffffbfb7f3g124/76fdefdfffeg23/affbffffc4ffeffd",
  "fffff1f5bf4g21/bfd9ffff79g10/e6ffffcff7eff7g240/9ffffebbfffeg24/bff76bfffffff5f7fcdfff",
  "feffff6g13/dffffdddffff9ffff9g144/efffffffffd9ff83ffffcfcg13/7fff63fffffcffd7fd6fff76f",
  "faf4g21/dfdffffff5g14/b7dfffe7fffffffbffffffffafffffag89/afffafabfffffff9ddeff8fffffff",
  "fbg15/bffffbdffffcffffffaffffag24/bg10/9g11/effafffafafff9ffffbg11/b9g23/dfffffdfffff9",
  "ffff9cg29/9ffff9g144/3fff7fbfbfffffffffbfbg15/7fbf7g37/77g10/b7ff7g19/bfbg11/dffdg30/d",
  "ff5ffffffffefffffcg23/dffffdg24/efffffffff7ffdcfffffcffff9ffcg15/eb6fffffeffdeg10/9ff5",
  "g20/9dg23/ef4fffefffffff73fffffcfffffdg22/e7ffffe6g10/76g28/d9g17/effffcg14/dffdffbfff",
  "fbffdcg17/efffffeg32/dffffffffdg22/dffffffff9g13/99ffffddg23/deffdffffbfffffffffeg19/9",
  "bfbffddg34/9ffffbffd7g23/3f3fff7fffff7fffffff75fff7g25/9ffffbg23/7g247/bbffeffffffbfag",
  "17/abfbg12/bg29/bbbbfbg20/afffffffff7g14/1g44/37g16/77fffffffbg23/5ffafffffffff7g17/eg",
  "17/6fffffeg11/7ffbffeg47/7ffbg11/bfffff7g29/7fff7g35/7g10/77g10/7fffbfffffbff7g240/"]

/-- Packed bitset 12 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask12 : Nat := sunMask% [
  "ffff54g10/55g20/ag11/8ff4ffbff3ffff4cg20/cfcfffff4fffeff7ffefeeffaf6fffaff3g123/b72fff",
  "373ff83c5g21/b6ffff3effffff4ffff64ffffffffa3f2g14/c74cffffffffb7ffffffe2ff9b5fffa3f70f",
  "fff8efefff8f8dfdbg23/9ffdf8ffffffff9ff9fffffc2fag15/efedffefffff3feffbffaffaffffffafaf",
  "fb9ffff8ffffff9faffdbg17/bfafff9ffff89fbfffdffffcffffffffeffeffffffffefffffefffdfffffb",
  "ffffbffffffffbfffffaffbffff77ffff77ffd56g29/c0ffbffdffdff0ffff4fffb7eag16/77fff74fffb7",
  "effff766ffbd4fffbff3g120/effff5fff37fcff16feg20/3effff9ffeg11/dffffdfff3f7ffffffdff5ff",
  "ffffffcff36feff7e7fffffffff1fffff7f71fff5f3ff7ffdfffdg19/3ff37fffffff9f9bffdfdffffffb7",
  "f3ff3ffffffff5fffffdfdf5fffffff3fb3ffffbbg14/0ffff0fffff78fedf5bg23/bffbfacffff4dffff5",
  "0ffffcafeffag18/8fffff2ffbg10/efffffffff6ffff7ffffffffa36g19/3faf6fbffbefffb3f62fffe2f",
  "fffff2fafe2g12/eff7effff7ff3fb3f3fffffffff3efffe7fffffbf22fff73g39/7ff7ffff3ffffffffaf",
  "e2ffffff6ff7efefefe6aff37f7ff7f7fff3f3ffafffafabffdffbf1g14/eg15/bff7ff9ffdf38faffdg14",
  "/e7f7g15/5f5dfb3ffafa3f3ffabfbfff9ffafabffag15/efbg23/bffffbbfffffaffffbeg10/bffffffef",
  "ffefffffffbfffffbg10/bg11/bg120/3ffb733fff77ffffffbfbg15/3fbb7g30/3ffffff7g19/bbf3ffbf",
  "fffffb7fbfbff3g11/7g30/dffdffcfdfffcfdfffcg10/7g12/cfdff7g24/effff7fffb7fffef7fffcd6ff",
  "fag17/ab6fffffefffafffffdfeffffb5fffbbg16/cd4fffbb6fffabefffffffffc94fffebff7ffb736ffb",
  "f3cffd75g18/7ffbff5ffdd0cffbff4fff70ffffff7g17/cffdd4fffffffffbf3ffff76fff9dg10/ddfffe",
  "g11/bg19/effffbefffabg18/efffffffffcfcfffedcfffbbcfffbbffffefffff9fffffefff8ff9fffffff",
  "f8fb9g20/bff37ffff1fffffbff9fbffffffb7g13/eff5ffcffdffcff77ffff7fffff37ffff77g10/b7fbf",
  "f7f3ffb7g22/bbff7ff3ffffffffbfbffb3ffb7f3fb3f3g18/bfbbff3fbff3fffbg11/7f77ffff46fe77ff",
  "ff7f7g28/ccfffffd6fdffdefffcf6ff7f6ffffff6fc5dfefef4eefffff7fefefffe777ffcdcg127/affbf",
  "feff3f7ffffffbfbg17/b3ffbff3f3ffffffafbfffeffbffbff3f3ffffffeff7fffff7f6eff7ffefbg30/3",
  "ff8ff1g20/bfbfffffffffbfb3ff0fffff6fffff2fb3ffffffff6g17/bff3ffffb3fffff1ffaff3ff6ffb7",
  "f3ffb7f8ff96fag20/b6fffffefffffff0fff6fcfffef2g11/efffeffffd7f8fff6f2ffbeffffbfffff9ff",
  "fffbg11/bffffb7g22/bg17/bf7g10/7g11/7fffff777fffbffffb3f7fffb77ffb3ffffbff7g240/"]

/-- Packed bitset 13 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask13 : Nat := sunMask% [
  "fffff4g11/dg35/4fffff3fffffeg35/7fffffeg137/efffff7g41/efffff6g11/7g35/6g12/2ffffaefff",
  "ffbg29/bffffag11/bfffffe2g23/eg10/bfffffaffffffaffffbdffffeffffff9fffffbg28/e9fffffdg1",
  "6/eg24/bffffbg267/7ffdff5g23/7fffffdg55/7g18/1fffff3ff7g38/9ffbg11/bff3g11/dg20/3g20/6",
  "ffff2fffff78ffdf5bg23/bffbfacffff4dffff5affffeaffffag18/afffffbffbg20/7ffff7fffffffff7",
  "g26/bffffffff7f62ffff2ffffff2ffff2g27/7f7fffffffff7fffff7fffffbf6g45/7ff7g16/6ffffff7g",
  "11/bffffffff7f7fff7f7ffffffaffbfffffff5g33/7ffdffdfbfffffdg15/7f7g24/eff7f3fffffffffdf",
  "fag23/bg23/bffffbffffffaffffbeg17/eg17/bg143/3fffff3ffff7g24/7ffbg31/bffffff7g20/bfbg1",
  "2/bffffbg11/7g30/dffdffcfffffcg16/7g42/eg128/bf36ffbf3dffdfdg18/7fffff7ffff2dffbff4fff",
  "f6g39/bf3fffff6fff9g11/dg116/8ff9ffffffff8ff9g23/bfffff1fffffbffdffffffffbg14/eg20/7g1",
  "1/7g11/bfffff7f7fff7g23/bfffffbg13/bfffbfffffbfbg29/3g15/7ff7fffff6ffffffff7g38/7fffff",
  "efffff6ff7ffffffff6ffdffffffffeg149/bffbg14/bg20/3ffbff3f3g81/3ff8ff1g32/bff3ff8g11/ef",
  "f7ffffffffeg17/bff3g11/5ffaff3ff7fffff3ffbffaffdffeg35/afffffefffff3g11/eg11/efffffaff",
  "bg11/9fffffbg11/bfffff7g53/7g29/7g11/7g248/"]

/-- Packed bitset 14 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask14 : Nat := sunMask% [
  "ffff54g11/5g20/ag11/8ff4ffbff3ffff4cg20/cg11/eff7ffefeeffff6fffeff7g125/effffffffdffdg",
  "22/efffffeffffffcffffecg28/ecg16/eeffffdfffffff4ffffcffefffff8dfdg24/dffdfcffffffff9ff",
  "dfffffe2fag35/effeffffffag129/7fffff7g35/c9ffbffffffff9ffff4fffbffbg22/6fffbfffffff6ff",
  "fffffffbffbg129/37ffff1ffeg26/9g32/dff5g11/36feff7e7fffffffff5fffffff71fff5f3ff7g38/9f",
  "9bffdfdffffffb7f3ff3ffffffff5fffffdfffdfffffff3fb3g20/cffff8ffffffffedfdbg23/bffbfafff",
  "ffcffffffafffffafeffag27/bg34/a7g20/7faf6fbfffefffb7f62fffe2ffffff2ffff2g16/eg10/7f7ff",
  "fffffff7efffe7fffffbf7fffff7g39/7g16/bff7ffffff7ff7ffefeffffff3ff7ff7f7fff7f7ffffffafa",
  "bfffffbf1g33/7ff9ffdf3ffaffdg14/e7f7g20/b3ffefa3f3ffeffffffdffafafffeg59/eg17/eg161/3f",
  "fb7b3fff77ffffffbg17/7fbf7g30/bffffff7g35/bfbffbg11/7g30/dffdffcfdfffcfdfffeg23/cfdg27",
  "/effff7fffb7fffef7fffcdg22/ab6fffffefffafffffdfeffffb5fffbbg16/dfffffbbefffafeg11/5fff",
  "ebff7ffb736ffbf3fffdfdg18/7ffbff5fffd0cffbff4fff74g28/dcfffffffffbf3ffff76fffddg10/ddf",
  "ffeg11/bg19/effffbefffabg36/dfffffefffbbffffeg11/efff8ff9g10/b9g23/bfffff9fffffbffbfbg",
  "21/efffffcg38/b7ffffffbffb7g22/bbff7ff3ffffffffbfbffbbffb7fbfbg27/3fbff3g23/e6fe77ffff",
  "7f7g28/ccfffffd6fdffdefffcf6ff7feg26/efefffe777fffdg131/bg14/bfbg17/b3ffbffffbffffffbf",
  "bffffffbg17/7g11/7ffffbg30/3fffff1g38/1g11/6ff7ffffffff7g17/bff3g11/5ffaff3g17/dffag35",
  "/1fffffefffff3g11/eg17/2g14/dg17/bffffb7g40/bg12/7g11/7g11/bffffb3f7fffff7fff7ffffbff7",
  "g240/"]

/-- Packed bitset 15 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask15 : Nat := sunMask% [
  "fffff4g11/dg35/6fffff7fffffcg35/7fffffeg11/7g125/efffff7fffff7g27/7fffffffefffff6fffff",
  "ffff7f7g35/6g12/2ffffeefffffbg29/bffffeg17/e2g40/effffffag140/5g83/7fffff7fffffdg137/b",
  "ffeff1ffeg26/9g23/3g23/bfffff7f7g17/71fffff7ff7ffdg35/9ffbg11/bff7g11/5fffffdg35/8ffff",
  "8ffffffcffdfdbg23/bffbfacffffcdffffdbffffcaffffag24/bffbg20/7ffff7fffffffff7g26/bfffff",
  "fff7f62ffff3ffffff2ffff2g27/7f3fffffffff7fffff7fffffbf62g44/7g19/7ffffff7g10/7fffbffff",
  "f7f7fff3f7ffffffaffbfffffff5g33/7fffffdfbfffffdg15/7f7g24/eff7f3fffffffffdffag59/effff",
  "feg17/eg161/3ffbf73ffff7g59/3ffffff7g35/bffffbg11/7g30/dffdffcfffffcg29/dg29/effff7g12",
  "0/7ffbf36ffbf3cffdf5g24/7ffff2cffbff4ffff6g39/bf3fffff6fff9g128/8ff9ffffffff8ff9g23/bf",
  "ffff9fffffbffdg23/efffffdg14/7fffffbfffff7g11/bg11/7g23/bfffffbg13/bfffbff7ff3f3g29/3f",
  "ffbg11/7ff7ffff56ffffffff7f7g29/dfffffd7ffffdefffff6ff7f7g33/7f7fffdg128/affbg14/bg20/",
  "bffbff3f3g12/effbffbff3f3ffffffeg10/7g39/3ff8ff1g35/7ff8g11/eff7g26/bff3fffff3fffff5ff",
  "aff3ff7fffff3ffbffaff9ffag35/9fffffefffff2g11/eg17/affbg11/9fffffbg11/bfffff7g53/7g19/",
  "7fffbfffff7fffffbf7fff7fffffff7g240/"]

/-- Packed bitset 16 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask16 : Nat := sunMask% [
  "ffff54g11/5g20/eg11/8ff4ffbff3ffff7cg38/effeffbffffffff7g125/afffffbfffffdg22/efffffef",
  "fffffcfffffcffffffffaffbg34/eeffbfdfffffff2ffffaffefffbfag32/eg11/bfffffe2fag21/eg13/e",
  "ffeffffffaffffb9ffffeffffff9fffffbg28/e9g10/eg59/bffff77ffff7g35/c3ffbffdfffff1ffff5ff",
  "ffffbg22/4g11/67ffbffffffff7g120/effff5fff7ffeff5ffeg26/dg14/dffffdg24/cg26/7f71fff7f3",
  "ff7g26/3ff37fffffff9f9bffdfdffffffb7fbg11/5g41/6ffff2fffff7cffff5bg23/bffbfafffff4ffff",
  "f70ffffcafeffag18/8g19/efffffffff6g13/a3g20/3faf6fbffbffffb3f72ffff2ffffff2ffff2g39/7e",
  "ffff7fffffbfbg53/bffffffffbffbffffffeg11/bg19/afffaffbfffffbf1g30/bfffffdffdf3g23/7g18",
  "/dg20/dffag23/bg23/bffffbffffffbffffbeg17/eg161/3fff7b3fff77ffffffffbg15/7fbf7g30/bfff",
  "fff7g35/bffff3g11/7g30/dffdffcfdfffcfdfffcg10/7g42/effff7g120/7ffbf36ffbf3dffdfdg18/7f",
  "ffff5ffff0cffbff4ffff4ffffff7g40/6fffdg11/ddfffeg11/bg19/effffbefffabg28/eg13/cfffffff",
  "ffeg15/8ff9ffffffff8fb9g29/1fffffbffdfffffffff7g13/effdg23/7fffff77g10/b7ffffff3fff7g2",
  "2/bbff7ff3g10/bffb3ffb7fbfbg59/e77ffff7g30/cfffffffffdfffffffdffff7g10/cdg22/e77fffefe",
  "g127/bffbfffff3ffffffffbfbg17/b3ffbffff3ffffffffbg72/3ff8ff1g32/bff3ff9g11/2ff3fffffff",
  "f7g32/5ffaff3ff6fff7fffffffafffffeg21/6fffffefffffff2fffffefffff3g11/eg11/efff6g39/b7g",
  "22/bg30/7g36/7fffb7fffffff7g240/"]

/-- Packed bitset 17 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask17 : Nat := sunMask% [
  "ffff50ffcdfcffc9f1g20/eff7ffffffff8ff0fffff2ffaf7g15/cdf5ffddfffffff8g10/76ffbfdfffaff",
  "8g120/6fffa3ffff99affffbg18/3fff63afffeffffff9ffff71ffffff6fffefffffff4ffff5fffffd8fff",
  "f9ffffffefffe7ffff4f9fff392fff72ffeffabfbff3bffbg20/eff7feffffffaffff2afefff6feffeg18/",
  "effffeg10/77ffffffafa77ag120/2fff06ffff9fefeg21/bffffb2fffc0afbff9fffff1ffaf0fffffeeg1",
  "2/bfbf99afffa8ffffffefff66ffffcfffeffceffffaffffffffeg27/effffaffbffbffffffffeg17/efff",
  "ffbffffffffbg24/5ffff9fffffddff5fffffdg20/dffdfffff7fb7ffffb5g17/7ff5fddffff9dg20/dffd",
  "ff7f98fffa0bffbbag24/bff363ffffffefc7f5cffffeffag15/cfdff5dfdffd9ffff9g24/6ffff2fffbfe",
  "afffffbffbg20/affbfaafebfafffff72fffffefeffeg12/bffffbaffffag14/efffffffff7fff0ffffb99",
  "ff83f1ffdfdg13/7fff63fffbd8ff93f97fff72ff8f0f7g19/dfdffffffcfffffffff77fffb7cfffe76fff",
  "ffebffffffffafffffbbeg28/bfbbffffbffffffefffefffffffefffffbfbbffeg19/afefafabbffffff9d",
  "feff8ffffffffbbg14/bffbfbcffdf8g20/effeg12/9ff9f9bffffaffffffffeffeffadffafafff9fffb8f",
  "fffffcfeffb9fbg15/7faf2b8ffffa9fbfff5fff7d5g17/6fefffffffff8fffe8g14/af6g127/1fff5f9fd",
  "ddfffffff9f99dg13/7fbf3f1ff9dg19/7g11/5fdfffffffffbfffbg11/7ffffdff9fbf3fffffffffddf9g",
  "24/bfabfbdff9ff8f8fffafffffefcg17/efffdf99f9g24/8faff9ffff3fffcfbfffcfffffcfcg15/eb2ff",
  "fffefffeg11/df5g15/dfffffdfdfffffafffffffffefefffef4fffefbfbfff73bffbfcdffffdg18/bff72",
  "78fffc08ffbffdfff74ffffffeff7fefffffffff7f5fffb999fffafffffffefffeefff74g17/df9ff9ff8f",
  "f9cg17/efaffbeffffbg18/eg10/dffffffdfafffafffffffeffffffffddfffffff9g11/dfc5ffffcdg20/",
  "9ff1effffbff9fff3fff8f2g15/e5ff9ff9ffdfffefffffffffe7fffff77g247/2fff4fffddffffffffafc",
  "dcg13/3fef2fffffffbfffff6fff7f6fdf4f7ff7ffffffff6fd5g28/e76g11/bfbffbbaffffffbfabeg15/",
  "abfbbg11/bfffbaffffag19/bfbbbbg20/afeffffffe5fffdffff99f8ff1g23/7ffffffff9ff3ffffffff3",
  "fff9feff7ffffffff6fffffbffbg14/effffffff5ff8fffbf2g11/afffffeg23/ag11/6fffffag17/eg11/",
  "eg67/bfbbg20/bg43/7fffbfffffbf3bg240/"]

/-- Packed bitset 18 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask18 : Nat := sunMask% [
  "ffffd5ffddfffffff5g32/dff7fffff7g35/dg23/dg120/7ffff7g30/7g16/dfffff5ffffff6g23/cffffd",
  "ffffffeffff7ffffffdfff7d7fff76ffeffefffff7g27/7feg11/eefefff6feffeg42/eff77g125/76ffff",
  "dg35/d4fffffdfffff5ffef5ffffffeg18/effffdffffffeffffeffffdffffffcg120/dffffdfffffddff7",
  "g26/dffdfffff7ffffffffdg29/dg23/dff7fddg39/7fffffffffdfffdg23/dfdfffffffffdg29/7ffff6f",
  "ffffeg35/efffffefffff76fffffeffffeg48/7fff7fffffffffd7g20/7fff7fffffffffd7ff7fffffffef",
  "ff7g38/77ffff7dffff77g67/eg11/eg35/eg163/eg39/eg161/5fff5fdffdg26/7fff7f5ffddg19/7g11/",
  "5fdg25/7ffffdffdfff7g10/dg35/dffcfdg63/cfffffffff7g59/5g47/5g12/7fffffedg34/7cfffffdff",
  "ff6ffffffeffffeg30/effffeg22/dg79/eg11/effffffffdffffffffdg11/dfdg30/dffffffffdfffffff",
  "dg27/dg273/5g57/df5ffff7g41/77g18/effffffffeg17/eg20/eg50/effffffffefffffffffddfdff7g3",
  "2/dff7g26/6g32/5ffcg59/efffffeg17/eg11/eg135/7g253/"]

/-- Packed bitset 19 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask19 : Nat := sunMask% [
  "fffff1fffdfdfffdf5g32/dff7fffff3ffbg17/dff5ffdffffffffdg11/7ffbfffffbg123/efffabffffff",
  "affffbg18/bfffefbg10/dfffff9g18/dffffdfffffd9ffff9g18/bfffbf7ffff7ffffffbfbff3g27/7g13",
  "/bbg46/7ffffffbfb7g122/2fff26ffff9fefeg21/bfffffbfffc0fffffdfffff1ffbf0g21/bf99bfffb9f",
  "fffffefff66ffffcfffeg123/5ffff9ffffffdff5g29/dfffff7ff7fffff5g17/7ffffddffff9dg20/dg12",
  "/b3fffbbg28/77g10/7f5g29/5g11/9g24/6ffff2fffbfeefffffbg23/bffbfag11/72g23/bffffbg20/eg",
  "13/affffb99ff83g20/7fff6ffffbf8ffd7fd7fff76ff8f0g21/dfdffffffdg14/b7dfffe76ffffffbffff",
  "ffffbfffffbfeg87/bfefaffbbg121/9ffff8g12/bfbg15/7fbfff9ffffadfffff5ffffd5g17/7g11/9fff",
  "f9g14/ag129/1fff7ffffddfffffffbfbg15/7fbf3f9ff9g32/5fdfffffffffbfffbg11/7ffffdffbfbf7g",
  "10/dfdg30/dffdffffefffffffffefcg26/dg24/efefffffff3fffffbg11/eg16/bg24/5g23/dfffffbg17",
  "/4fffffbfbfff73bffbfcdffffdg18/bfffbfbfffe2g10/76g27/b99g17/efff7cg17/dfffffffbfffeg17",
  "/efbffbeg41/dg22/dg20/dfddg29/defffffffbfffffffdfeg19/9ffbffdg269/2fff6ffffdffffffffef",
  "efeg13/3fff7g13/efffff6fdf4g45/e77g11/bffffbbeffffffbfafeg15/abffbg11/bfffbeffffag45/a",
  "fefffffff5ffffffff99f8ff1g32/dff7ffffffff3fff9g13/7ffffffffbg14/effffffff5ffafffbfag11",
  "/afffffeg23/bg11/6fffffeg97/bfbg65/7fffbfffffbfbg241/"]

/-- Packed bitset 20 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask20 : Nat := sunMask% [
  "ffff54ffcffffffff5g20/eg11/8ff0fffff3ffaf7g30/9g10/7effbffffffffbg124/ebffffd9bg23/bff",
  "fefbg10/dfffff9g18/dg11/bffff9g10/efffffcfbffffb2ffff2ffeffabfbff7bg26/7feg11/2ffeg51/",
  "aff7fbg124/66ffffdg31/bfffc0bfbff9fffff1ffbf4g25/bfffe9g10/66ffffcg127/dffffdfffffddff",
  "5g29/dfffff7fbfffffbdg29/dg26/7ff9fffffbg29/bff37fffffffffd7ffdfffffffbg15/dg41/6ffff2",
  "fffbfeafffffbg23/bffbfabffffbfffff72g29/affffbg14/eg13/efffffffff83g20/7fff6ffffbffff9",
  "3f97ffff2ffafeg30/dg14/b7cffff77fffffefffffffffbg38/bg24/eg11/eg19/bfffaffbg127/bfffff",
  "fcfffffbfbg17/afef9ffffbffbfffdffffddg17/eg11/8fffe9g144/3fff7fbg11/bfbg15/7fbf7fbffbg",
  "32/7g11/bg23/bfff7g10/dg32/dffdffcfdfffeg59/efffffffff7g17/eg16/b6fffffeg17/5g29/eg17/",
  "4fffffffbffff3bffbfcdffffdg18/bfffff9ffff08ffbffdffff4g47/eg22/dfffffffafffeg17/efbffb",
  "effffbg38/efffefffffffeffffffffdffffffff9g11/dfd5g29/1effffbffdfffffff9f6g25/dfffeg10/",
  "7fffff77g376/bfeffffffbfafeg15/abffbg11/bffffeffffeg45/efeg16/9ff8ff1g32/bff3g26/6g23/",
  "effffffff5ffafffffag11/afffffeg35/6fffffeg17/eg11/eg67/bg23/bg43/7fffbfffffff7g241/"]

/-- Packed bitset 21 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask21 : Nat := sunMask% [
  "fffff5fffdfdffdff5g32/dff7fffff7g23/7ffddfffffffdg144/7ffff7ffffffeg23/7fffffeg10/dfff",
  "ff5g29/ddffffdg11/7g10/7f7fff77g11/7g27/7g60/77fffffffff77g125/deffffdg31/efffdcfffffd",
  "fffffdg29/dfffffdffffffeffffeffffdg127/7ffffdfffffddff7g29/dfffff7ff7fffff5g17/7fffffd",
  "ffffddg26/7fffffff7g33/77fffffffffd7f5g26/dff7g11/dg24/7ffff6fffffeeg29/effffeg12/6g63",
  "/dfffffddffc7g20/7fff7fffffdcffd7fd7fff76ffeg23/dfdffffffdfffffffff77ffff7dffff77g115/",
  "eg130/eg30/7g23/7g17/7g31/eg129/5fff5fdffddg25/7fff7fdffddg59/7ffffdffffff7g10/dg35/df",
  "fcfdfffffffffefcg23/ddg26/efffffffff7g59/dg23/dg23/5g12/7fffffedg34/7g11/6g23/7g18/eff",
  "ffeg22/dfdg75/dg13/effffffffdg20/dfcfffffeg21/dffdg16/cg21/dfffffdg13/eg255/7fff7g15/e",
  "g33/7fff7f7g17/7g31/ef7g18/effffffffeg17/eg20/eg50/efffffffffdfffdffffddfcg35/dg62/dff",
  "eg17/eg29/eg11/efffffeg165/7g253/"]

/-- Packed bitset 22 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask22 : Nat := sunMask% [
  "1f19f11ffd035f4df5ff4f452f2ff3ffffff2f2bf3g12/2f2f234ffd450f0f210f2b210f09f1ff0f015f5d",
  "554f0f11cf1d49ff4d458f2f09cf55fffff5ff7f45ffff45ff6f67ff5f5dffffffffcffdff4f47ff4fcfff",
  "5ff5ff5f45ff4f75ffffffffcfdfff5f75ffff5fff4f57ffffcdg10/99faff9900ffa9f0ff890fffeff6ff",
  "9931ff89f1fffd44fffb33ff8f0ffffd55fff911ffffffff89f0ffbb33ffffffff8f10ff9d08ffdd55ffbf",
  "223f95f1ffffff3f15f1ff15133f37f73f1d113f15f17ff5553f1551bf9f997ff5553f15153f35313f15f1",
  "bf9fb93f97177f1f117f1519ff555dbf3f110f3ff11f3ff11f3ff1ff2ff1afaff35f7ff52f6fff6ffff50f",
  "2ff10f2ff57ffff58faff90f2ff18f2ff90f2ff31f3ff54f2ff1cfbff9ff7ff58f2ff5ff1ff1ff9989ff0f",
  "f1ff4545ff37f3ff1991ff05f1fffdcdfff101ff0ff3fff555fff111ffe565ff23f3ff8b0fff1111ff0f01",
  "ff15ffff4545ff2f03g120/1ff1ffffffff3ff3fffff1f12ff7f21ff9ff2ffbfffffdf42ff1f02ffff05ff",
  "5f71ff1f50ff1f02ff3ff4ffbfffff1f34ffff84ffdfffff5f5cg245/0f95f01f11001f01f0ff01006f67f",
  "f1f19112f8ff1cffdcc1f1119ffffff4ff5440f0119g12/0f0f0f9ff9995f2f144f9508ff55558f2f082f3",
  "ff2ffffff3f23faff23226f67f77f7f772f23f36ff7662f2322af6f3fffffff2f23233f23322f23f2fffff",
  "fff3333ffffff6f37aaff6767af2f2aafbbfe9fb98cdfabfcffbb9daffffe9ff99fffadfdcffdfc8fa9dc8",
  "fef8ccffdccafa98dffffff8fa9fc8febac9fb99ddfbf9ddfbd8cffedcf8fafcc4f55ff5f55f4ff67f6fff",
  "df47ff7f7ff7fffff77f74ffdf44f45ff4f4ff4cff5f4ff45fd5f65fcefeffe4f4ffc5ff5ff4f4ff45f55f",
  "effffffcf6ff46f5ffe7f55f67f75f6ff55466f77f67f5d777f55ff6ff7466f55466f7f666ff546ffffff6",
  "f756e6f55f66fdf467ffd57fffff67fd55fffffffff7f462f3bf2ffffff9f99f9fff9102f2ff61f1911af0",
  "9f1cffdccffffff0f0f204fff4f0f0b010f292f1f5bf11f0b0f1f1951ff2ff2df9d88ff5f45af2f220f91f",
  "1ff118f1ff1f1ff8101afaffb1f19152ff1f14ffdf5fff32f8f0f014ff5450ff1018fa9a90f21f13f3f33f",
  "f1f115f0f015f3d3bff45ff8f3f010f11f91f11f13f23f3fff1f12f27fb1f19f12f23f36ff5f71f11ff0f0",
  "ff9cff5f50f01f10f21f10f09f14f0ff1ffffff6f0ff14f15f9ff55f58f2ff1g126/1f5382ffffffff4382",
  "2f67f21f5b912f5bf56ff7c4ff43a00f4ff0cfffc48ffb893ff3b18f4bf05f7fd5ffffff7f7fb34fdf8fff",
  "67ef8fff811f11ff5f55441f09f0ff0100ffffff1f39112f21f94ff54f0ff1400f0f044ff5540f01010f21",
  "2f0f41f40f0b481f1111cf8f884f350fff455d8f2f020fd1f19ff1811f41f1ff41012f67f31f5f113f51f1",
  "4ff5458fc98fffffff4ff5450f41050f612f0fcfff8f5b411f559f5f4f014f550dffcdcdaf6ff10f11f25f",
  "f5cc3f01f0ff8fd82f27ff1f59d12f01f16ff7e60f01d02fafe24ff5c40f03c10f31e00f41f08f8bc81f11",
  "d17f6ff24f15d8ff67f78f2ff08f9ff81f1f201f21f0ffffff3f37f33f19117f55f54fff450f01040f0f00",
  "4ff5440f0f018ff1218f89f88ffb00ffffff6f2f404f1508ff4555afffaa1f1bf81f19803ff9f0ff09003f",
  "2ff25f5d553f09f15ffd551f09201f0f045ffdcf5f4d451fe920bf89ffffffff9fb9995f1f04df1d0fff4f",
  "45ffff006ffbf25ffd005ff9f0fff9007ffff35ff9116ff9f15ffdf5fffb2fdfff04cffd444ff9014ffde4",
  "5ff9f04ffb005ff9317fff33cffd88fffdc5cfff40ffb9f0fff900ff29f8ff2920fffff2ff3919ff69f1ff",
  "fd44ff29f0ff2f22fffd4cff29f1ff292ffff9f0ff2b00ff39f1ff2f1fff3d08ff7d55ff2f00ff1df8ff1d",
  "80ff05f0ff4544ff27f2ff3f3bfff5f1fff5f4ff150fff0f01ffffffff27f3ff2520fff5f0ff0f0fff1511",
  "ff8f8ffff72cffc545ff3f000f1fff1f1f0g13/2fafff1f1f1f3f1fffffffff0f0f0f0f0f1f5fffcf0f0f0",
  "f0f2f2f2f0fff0f0f0f3f3f3f4fcf4fcf9f8fff6f6fcf6f4f0f11f01f31001f1ff4ff0100ffffff5f3d192",
  "f01f54ff7440f05203f1f154ff5448ffd899f31315f03f3g14/0f00cf9d88ffffffcfff44"]

/-- Packed bitset 23 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask23 : Nat := sunMask% [
  "1f19f11ff9015f4df5ff4d452f2ff3ffffff2f2bf3g12/2f2f234ffd450f0f010f29210f09f1ff0b015f5d",
  "554f0f114f1d09ff4d458f2f014f55fffff5ff5f45ffff45ff6f67ff5f5dffffffffcffdff4f45ff4f4fff",
  "5ff5ff4f45ff4f75ffffffffcfdfff5f55ffff5fff4f55ffffcdg10/99f8ff9900ff89f0ff890fffeff6ff",
  "9911ff89f1fffd44fffb33ff8f0ffffd55fff911ffffffff89f0ffbb33ffffffff8f10ff9d08ffdd55ffbf",
  "223f15f1ffffff3f15f1ff15113f37f33f1d113f15f17ff5553f1511bf9f997ff5553f15113f35313f15f1",
  "bf9f993f15117f1f117f1519ff5555bf3f110f3ff11f3ff11f2ff1ff2ff12f2ff35f7ff52f2fff4ffff50f",
  "2ff10f2ff15ffff58faff90f2ff10f2ff10f2ff11f3ff14f2ff1cfbff9ff7ff58f2ff1ff1ff1ff9989ff0f",
  "f1ff4545ff37f3ff1911ff01f1fffdcdfff101ff0ff1fff555fff111ff6565ff23f3ff0b0fff1111ff0f01",
  "ff15ffff4545ff2f01g120/0ff1ffffffff3ff3fffff1f12ff7f21ff9ff2ff1fffff5f40ff1f00ffff05ff",
  "5f50ff1f10ff1f02ff3ff0ffbfffff1f14ffff04ff5fffff5f5cg245/0f11f01f11001f01f0ff01002f27f",
  "f1f19112f0ff1cffdcc1f1111ffffff4ff5440f0111g12/0f0b0f9ff9994f0f104f1508ff55558f2f002f3",
  "ff2ffffff3f23f2ff23226f67f77f7f772f23f36ff7662f23222f2f3fffffff2f23232f23322f23f2fffff",
  "fff3333ffffff6f372aff6767af2f22afbbfe9fb98c9fa9fcffb99daffffe9fb99dffa9fdcffddc8fa99c8",
  "faf8ccffdcc8fa98dffffff8fa9fc8fab8c9fb99ddfbf9dcfbd8cffedcf8faf8c4f55ff5f55f4ff67f6fff",
  "5f46ff7f77f7fffff77f74ff5f44f45ff4f4ff44ff5f4ff45f54f65f4efeffe4f4ff45ff5ff4f4ff44f55f",
  "cffffffcf6ff46f5ff67f55f67f55f6ff55466f77f67f5d577f55ff6ff5466f55466f7f666ff546ffffff6",
  "f75666f55f66f5f467ff557fffff67f555fffffffef7f462f3bf2ffffff9f99f9fff9102f2ff21f19112f0",
  "9f1cffdccffffff0f0f004fff4f0f09010f292f1f19f10f0b0f1f1911ff2ff2cf9d88ff5f45af2f220f11f",
  "1ff110f1ff1f1ff0101afaffb1f19112ff1f14ff5f5fff32f0f0f014ff5450ff1018fa9a90f01f13f3f33f",
  "f1f114f0f015f1519ff45ff8f3f010f11f11f11f13f23f3fff1f12f27f31f19f12f23f34ff5f51f11ff0f0",
  "ff14ff5f50f01f10f21f10f01f10f0ff1ffffff4f0ff14f15f9ff55f58f2ff1g126/1f5380ffffffff4380",
  "2f67f21f5b912f53f14ff7c4ff43800f4ff04fffc48ffb891f73b10f43f05f5fd5ffffff7f7fb34f578fff",
  "67ef8fff810f11ff5f55441f01f0ff0100ffffff1f19112f01f14ff54f0ff1000f0f004ff5540f01010f21",
  "2f0f01f00f0b001f1111cf8f884f150fff45558f2f000f51f11ff1011f41f1ff41012f67f31f5f113f51f1",
  "4ff5458fc98fffffff4ff5450f41010f612f0f4fff0f5b011f511f4f4f014f5509ffcdcd8f6ff10f11f05f",
  "f5c41f01f0ff8fd82f27ff1f19d12f01f16ff7e60f01d02f2fe24ff5c40f01c10f31e00f01f08f8bc81f11",
  "d16f2ff24f15d8ff67f78f2ff08f9ff81f1f001f01f0ffffff3f37f31f19117f55f54fff450f01000f0f00",
  "4ff5440f0f010ff1218f89f80ffb00ffffff4f0f004f1508ff4555afffaa1f19f01f19001ff9f0ff09003f",
  "2ff25f5d553f09f15ffd551f09001f0f005ffd4f5f4d451f29209f89ffffffff9f99995f1f005f1d0fff4f",
  "45ffff006ffbf25ff9005ff9f0fff9007ffff35ff9116ff9f15ffdf5fffb2f4fff004ffd444ff9014ffd64",
  "4ff9f04ffb005ff9117fff33cffd88fffd45cfff00ff39f0fff900ff29f0ff2900fffff2ff3911ff29f1ff",
  "fd44ff29f0ff2f22fffd44ff29f1ff292ffff9f0ff2b00ff39f1ff2f1fff3d08ff7d55ff2f00ff15f0ff15",
  "00ff05f0ff4544ff27f2ff3f33fff5f1fff5f4ff150fff0f01ffffffff27f3ff2520fff5f0ff0f0fff1511",
  "ff8f8ffff508ff4545ff3f000f1fff1f1f0g13/2f2fff1f1f1f3f1fffffffff0f0f0f0f0f1f4fff4f0f0f0",
  "f0f2f2f0f0fff0f0f0f3f3f3f4f4f4fcf9f8fff6f6fcf6f4f0f11f01f11001f0ff0ff0100ffffff1f19112",
  "f01f14ff5440f01001f1f114ff5448ff9891f31310f01f1g14/0f00cf9d88ffffffcfff44"]

/-- Packed bitset 24 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask24 : Nat := sunMask% [
  "9ff9f9bfff43ff4df5ff4f6g13/afabf3g12/afaff3fffdf5ffffff8fff61bf49f1ff0f6fffffffcf4f55f",
  "fff4dff4fc5ff2ffbcg41/dfffffdfffffefffffdg11/cg11/cg40/bffffd8ffffffff8fcg15/8ff9ffffd",
  "dffffffffefffffffddg17/bfffffbffffffff9fd8ffdfddffffddffbffffff5f5ffffffff15f5ffbg15/b",
  "f17fdfff5f5bfdffdbf9ffdfffdf5ffffffbffff5ff5ffdbf9ffdfff7f7ff1ff5ff57fdff5ffdbf3ff7g12",
  "5/9ff9fcfff0ff9ff454g15/07f9fffdcdfff1fdff0ffbfffddg11/6dffffffff9f4ffff559ff1f59ff57f",
  "fffcdcdff6ffbg135/7fffff1g23/df4aff3f6bffff0dffdf7ffffffaffff2bff3g11/1f3cffff8fffffff",
  "ff5f5g246/efffffbfffe3fff3fafffb6g13/affff3ffffeebff7g12/66g18/efff6fbffbfbffff77ffffe",
  "ffff777efffffaffffbffffffffabfbff23g14/afabfbffffffbf73g25/bbf63g11/3g11/7ffff67ffaf2f",
  "fbffffff9fbfcdffeffdffbfdg19/dffffdffeffd8fffeddfffddg17/dafefffffffdddfbfddffffefffef",
  "cfafafffcg16/6g23/7fffff6cfffffdffff5cffff4ffffffdg10/eg12/effff4g12/effff7efffffff7ff",
  "fff77f7g20/77g10/77f6ffffffefff66ffffffefffefff77f6efff6effff7ffffff6fff77g12/7affbf3f",
  "fffffffbbfbffff7g13/ef2bf3g12/afaf63g12/afff6fbf7bf7ffabefbffb73g14/7f67bf2ff7cffdf5ff",
  "5fcffffff7ffddg20/dffdf5ffffffcf5f6fcffdffffffffefffefffffffff7f7fffffdddfdf45ff7f7fff",
  "ffffef7fff9ff1fd9f1ffdff23f7fff1g23/5f79f51ffbf0ffffffdf5ffffff9fffff9f49f5df0ffdfffff",
  "fff2ff7ffffffff5ff5bfag143/4bcg13/ef5ff5ffffe6ff6bf68f4ff6ffffc4ffffffbffff59f4bf4df7f",
  "ddffffffff7ff7ffdfdfff6fefeffff79g13/99faffddg14/bffbf9fffdefeffbfeaf9ffccffdfcffffffa",
  "fffefbfd9fc8fbbe8ffffffff9fe8ffffefffddfdafbffb8ff1f19fffd9ff45ffff615g15/53f1dff5dfff",
  "f9ffffffffcffd75ffffff8g13/dbd9bff5g10/777fffcffdffeff7fff9fbffffccff37f2ffffdg15/33f3",
  "fffff6ff5ff5ffbff2fffdccg10/e0ffd9f8ff9bc8fff1f1ff7ffffff7dcff77f7ff3ff3cfffffdf7f6fff",
  "f5g22/77ffdfffcfcf75ffcf6f7fcffd4fffffffcfffefdffdffcfffcfffffffef6fffff77cfffeddfefff",
  "ffdffbf99f1fc4ffffffff2b6g13/bf0bf1dfffddff5ff59fff6fdffdefffffffdfff64bfc9g11/9d9df5f",
  "44ff5f4g13/effbfbffffc8fff9f8g21/bfbfffdfdffffffdfff6fdffd5dffffffcfffecfffbfafffb4fff",
  "f979ffff7bffffdcfffdcfeffffbg10/65fff9f8ff696g15/6ffdffffcfffffffff3f7ffffd4cg10/7ffff",
  "9f8ffab4afffdfdff2f5fff7ffcff7f57fffff3g11/0ff05f8fffd4g22/5f4ffffffff0f61g16/e8fff5f0",
  "ff0f4ffff555ffafcffff76cffd54dff3ff3g240/"]

/-- Packed bitset 25 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask25 : Nat := sunMask% [
  "9ffbf9ffff47ffcdf5ff6f6g15/abf3g14/aff3g12/dffff3ffcdf5ffdfffffffffdfcffdffffffff4fc5f",
  "f2ffbg54/eg70/bffffd8ffffffffafcg15/affbffffddg50/9fdg11/ddg11/5ffffffff95f5ffbg24/7fd",
  "ffffffbf9ffdg12/bg13/dffffff7f7ff9g15/bffff7g125/bffbfefffefffffefeg23/effffbfffffffbg",
  "34/7bffbg11/efefff6ffbg135/7fffff1g25/4aff3f6fffff1g12/effff6g15/1f3cffffcfffffffff5f5",
  "g246/efffffbffff3fff3fffffb6g13/effff3ffffeefff7g43/bg15/777ffffffaffffbffffffffaffbff",
  "23g14/effbfbffffffbf73g25/bff67g11/3g16/67ffaf2fffffffffdfbffdffeffdffbg21/dffffdfffff",
  "f8ffffdg35/dg14/efffafafffcg16/6g23/7fffffecg23/dg23/effffeg138/bffbfbg16/7g33/af63g12",
  "/bfffffff7ff7fffffffffb73g16/efbf2fffefffffff5ffffffff7ffddg20/dffff7ffffffcf5g15/eg23",
  "/dg17/ef7fff9ff9fdffdfffffe7f7fff5g25/79f51ffbfcg15/bfffffdf4df5ffdg11/eg11/5ff5ffeg14",
  "4/bcg23/effffbg36/dg23/eg21/99faffddg17/bffffffffeffbffbf9ffdg20/ddfdg14/9ffaffffffffd",
  "dfdbfbffbcffdfd9ffffbffc5ffff615g15/53f1dfffdffffbg20/8g20/5g16/cffdffeff7fff9g10/b7f6",
  "g29/6ff7fffffbff7g17/effddfdfffffffff1f5g24/efffffdf7ffffff7g22/77ffdfffcfdf75ffcf7f7g",
  "13/dfffffdffdg32/effffffffbffff7ff6ffffffff2g17/2bf3g12/bg22/6ffeg12/bfbfffffeg18/effb",
  "g11/9g38/dg17/eg20/dg17/dffeg20/9fffff9g16/eg17/bg24/dg11/dffffag32/1ffb7fbfffd5g22/7f",
  "5ffffffff1f71g17/bfff5f5fffffffffd7fffbg12/55dff3ff3g240/"]

/-- Packed bitset 26 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask26 : Nat := sunMask% [
  "9ffffdbfffdbffcffdffeg17/eg15/affffbg20/c9fdff8fffffffffcfeffdffffffffdfffffbg134/cfff",
  "fffffdg17/cg17/eg77/9dg22/dfffffffffbfdg29/dg17/bg11/dfffbg133/bfffffaffbffeg17/eg20/b",
  "g50/efffffeffbg141/bg25/caffbfefffff9g33/bfbcffff8g11/dg366/ag13/abfbffebg26/bffbg28/e",
  "bg11/bg16/efffafaffbffffffbfbfddffeffdg32/effdeffffdg24/efeffffffffdg14/efffafafffdg16",
  "/eg29/edg52/cg107/eg11/eg141/dfdffffdfffffffffddg25/dffffffffdg63/9ffdff9ffffdffebffff",
  "f9g26/bfd9ffbfcg21/dfc9fdffdg23/dffdffeg143/cg17/dffdfffffefffffeg24/dffffdg26/eg132/d",
  "fdffffdfffddfffffdg16/dffdffffdg39/dfdffffdg29/dg10/bffeg32/dfffffbg23/d9fdff9bfefffff",
  "dg20/bfffcfffffdffffffffdg30/dfeffdg26/dffdffefffdfffffffffeg11/efffefffffdg10/eg29/dg",
  "12/dg26/dg11/dfddffffdg18/eg10/8fff9f8g36/dg26/bg11/9f9g15/dffeg20/9f9ffe9g16/effdg14/",
  "bg30/bdefffdfdffefdg18/bg11/8ff8dfffffdg25/cffffffff8ff9g21/dfdffbffffffdffffafdffffff",
  "fffddfdffbffbg240/"]

/-- Packed bitset 27 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask27 : Nat := sunMask% [
  "9ffffdffff6bffcff7ff6feg15/aff3g12/afaff3g12/8fff63ffcfffff0fefffffffcf4ff5ffffffff5ff",
  "5ffag134/cffffffffeg17/cffdfffffdg50/dffcg23/7ffffffff1ff7ffbg17/1ffffffff7ffffffbfbff",
  "ffffff7ffffffbfffffff7fffbf9ffffffff7ff1ff7g12/bffff7g125/dff9fefff4ffbffcfcg24/dfffff",
  "dfffffbffffdg11/6dg17/dff1fd9ffffffffdffdffeffbg167/4affff6fffff1dffff7ffffffeffff6g17",
  "/7cffffcg11/5g287/7g22/77g47/7ffffffag13/affbff2g20/bffffffbg28/bffeg29/7fffafaffbffff",
  "ffbfbffdffeg35/eg14/dg18/afeffffffffdffbffdg12/afafffcg16/6g23/7fffff6cg11/cffff4fffff",
  "fdg23/effff4g17/7ffffffff7fffff7ff7g42/efff76ffffffefffefff7g20/6g17/7g120/dffffdff7ff",
  "ffffff7ffdg21/dffff5ffffffcf5fffcg25/7fffffffffdfdff7g12/efffff9fffffffdffdff6ff7g29/7",
  "bfdfffbf8ffffffffdffffff9fffffff4fffff0g11/2ff7ffffffff5ff5ffag143/4g17/5g11/eg35/7g11",
  "/7g11/7fffffffffdg13/dg26/dg14/dffddg28/dffffffffdffdffffffffdffdg11/5fffff9ff5fffff7g",
  "17/5fffffffdg17/75g20/dfdg21/dffdfffff7g10/efff3ff2ffffdg27/dff5ffbffbffffccg10/eeg10/",
  "ccfffff5ff7g27/df7g29/7fffdfffcfcfffffcf7f7fffffdfffffffdfffffdfffffefffcfffffffef7g15",
  "/efffffdfffffdf5ffcffffffff7g17/5ff5dffffdffffffdfffffdg16/6ffdg14/ddf5ff4g18/eg10/cff",
  "fffbg23/bg12/dfffffdg11/effffeg17/dfffffbg12/eg16/dfffffbg20/effdg23/cg23/efffffdffeg1",
  "4/7g17/9ffbffbffffdg24/5ffffffff1ff1g17/9ffffffff1f5fffffffffbfdg15/bff3g240/"]

/-- Packed bitset 28 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask28 : Nat := sunMask% [
  "bffffbffff67ffeff7ffff6g15/bbfbg12/bffffbg20/6ff7ffag19/6fff7fffff3fffeg53/eg70/bfffff",
  "bg26/affbg14/eg32/bg26/bffffff7f7g11/7g27/7ffffffffbfbg38/7g14/7fffbf3ff7g130/efffefff",
  "ffff6g15/affbg14/2ffbg26/bfeffffffbg14/efefff6ffbg141/bg25/eeffffebffffbg36/effffeg264",
  "/bffff3fffffffffb7g13/bffffbfffffffff7g59/777ffffffbffffbg15/3g14/bfbbfbg38/67g11/3g16",
  "/67ffafaffbffffffffbfefffeg39/ag29/efeg19/efffffffafag20/6g29/eg35/eg36/eg16/7g32/77f6",
  "g29/effffeeg29/7g125/7g11/7g29/7g72/bff7ffbfffffffebf7fff7g23/7f7ff77ffbfeg23/6ff7g26/",
  "7ff7ffeg170/efffffebg82/eg30/effffeg29/eeffffeg11/eg18/efffffbffffbffeffffff77g18/bg47",
  "/bbff7g10/7f7fffffffffeff7g11/effbff6g29/6ff7fffffbg26/efffbfeg17/eg12/efffffff7f6g35/",
  "efef77ffef6f7g51/eg17/7fe6g10/6g15/eg14/7ffff7g21/eg19/eeg18/effffbffffeefffbfag21/bfb",
  "g41/efffbeffffbfbg11/effffffeg20/bfffffb7g15/eg17/3g29/afeg15/7fffff7f7g18/bg10/7g22/7",
  "f7ffffffff3f7bg21/7ffffbffffff7g12/7fffff7fff3ff3g240/"]

/-- Packed bitset 29 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask29 : Nat := sunMask% [
  "ffddfdfffdffffcffdffeg17/eg29/dfffffffffefcffdffcfffffffffefeffdfffffdffddffefeg125/dd",
  "fffffffcffedfcffcg17/cdg23/dfdg14/cffeg20/dfffffddffffffffbfddg10/ddfbfffffbfffffffffd",
  "fbffddffffffffbfdg15/bf9g11/dg29/dfffbfbffffffffdfffffdfffffdffeg17/eg14/dfffffdfffffd",
  "ffeffdffffffffeffdffag20/dfffffdffbffdffffffffbffbfffffbg16/bbg82/bbg600/bg19/ebg26/af",
  "ffffbg11/bfbffbffffffffeffeg23/effefffafafbbafffffbffffdffeffdg12/bfffbfffeffdffffffff",
  "effdfffffdeg23/effffdg11/dg12/afaffffffdg13/efffffdg23/eg11/dfffffcfffffdg11/eg17/cg18",
  "/eg16/eg29/efffffeg29/efffffeg11/eg140/dffdffb9fffffffdffcbf9ffffffffdfbdfffdg16/bfbff",
  "ffdfffffff9g14/bfbfffffffffeg11/cdffffffffbffdffbffbf9ffebfbfffbf9ffffffbff9f9g12/bfff",
  "ffbg13/eff9ffffffffeffdffeffdg21/dfdffeffdg140/cg17/dffdffffffffcffcfffffdeffffeg12/ef",
  "fffcfffffdg14/dfffffefffeffffdg122/ddfdffffffffddfffffffbg14/ddfdg21/dfdffdg11/dfffffd",
  "ff9g11/dffdffdg11/9affdfffffdfdfffbfbfffff9fffffffffbfbeg13/dffdffbffbfffffdbfbfffffff",
  "ffefdffdef9g17/dffdffffffefbff9effffdfffffcffedfcg15/dfdfffdfdg11/cg11/cefeffdffffffff",
  "effdeffffcffffffeffffdfffffcffeffdffffffbg10/efffffcfffffdg11/dfffffdg12/bffffdg41/dg1",
  "7/dg134/edfdffeffdg11/dffedfdg21/dfcg17/efffffcg17/eg11/dffffffffbdfffffdg16/bfbg17/bf",
  "ffbg29/bg11/eg11/efffffbfbfafffffffbg23/dfbfffdfffffffffeg19/9g11/dfffefdg27/efffffag1",
  "0/affffffffebfbg10/bbeg11/bfeffebfffbfeffffeg32/effeg12/efffff"]

/-- Packed bitset 30 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask30 : Nat := sunMask% [
  "fffffdffffffffcffdffeg47/dg11/cffdffcfffffffffeffffdffffffffddffffeg134/cfffdffffdg17/",
  "cg44/eg27/dffffffffbg14/dg17/dffffdfffffffffbfdg17/dg11/dg29/dfffbg10/dfffffdfffffdffe",
  "g17/eg14/dfffffdffffffffeffdg11/dffag29/bffdffffffffbffbfffffbg101/bg600/bg19/ebg26/af",
  "ffffbg25/effeg26/efffafaffbffffffbffffdffeffdg12/bfffbfffeffdffffffffeffdfffffdg24/eg2",
  "9/afaffffffdg13/eg29/eg23/dg11/eg17/cg101/efffffeg11/eg143/dffbg11/cbg10/dffdg20/bg53/",
  "cdffffffffbffdffbffff9ffebfbfffbffffffffbff9fdg12/bg19/effdg11/dffeg24/dfdffeffdg140/c",
  "g17/dffdg11/cg29/cg26/effffffffdg123/dfdffffffffddg22/dffdg26/dg17/dg32/9affdg29/bffeg",
  "13/dfffffbg23/dffdef9g27/efbffdeffffdfffffcfffdg17/dfdfffffdg11/cg12/efeg14/deg11/eg13",
  "/effdg17/efffffcg17/dfffffdg59/dg17/dg134/edfdffeg17/effdg47/eg29/dg32/bfbg21/bg29/bg2",
  "3/efffffbg243/"]

/-- Packed bitset 31 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask31 : Nat := sunMask% [
  "g20/eg47/dg11/cffdffcg11/eg17/eg134/dffeffcffdg17/eg26/dg14/effeg53/bfffffbg24/bfdg74/",
  "dfffffdfffffdffeg32/dfffffdfffffdffeffdffffffffeffdffbg29/bg11/bffbfffffbg100/bbg620/e",
  "g27/afffffbg25/effeg32/afbbg11/dffeffdg16/bfffeffdg11/dfffffdg41/dg14/ag20/efffffdg23/",
  "eg11/dfffffcg17/eg83/eg35/efffffeg155/dg17/dg10/bdg90/bffbf9ffebfbfffff9g24/bg19/eg14/",
  "dffeg29/effdg140/dg32/dfffffdg23/dg35/dg134/dffffffffbg17/dg23/dffdg11/dfffffdg32/9eg1",
  "0/dfffbfffffffdfffffffffbffeg41/effffdeg34/deffffdfffffcffeffeg17/dfffffdg11/cg11/eefe",
  "ffdffffffffeffdeffffeffffffeg34/efffffeg236/effdffeffdg14/effdg86/bg23/bfbg17/bg33/bg1",
  "1/eg17/bfbfffffffffbg23/dfbg13/eg31/dfffefdg33/eg10/affffffffeffbg10/bfeg11/bfeffebfff",
  "ffeffffeg35/eg18/"]

/-- Packed bitset 32 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask32 : Nat := sunMask% [
  "fffffffffdffffeg53/dg11/cffdffcg11/effdfffffffffdffffeg134/dffedffffdg17/edg23/dfdg14/",
  "effeg27/dg11/dg11/dg23/dffffffffbfdg15/bfbg11/dg33/bg16/dg47/dfffffdffeg11/effdffag26/",
  "dffbffdffffffffbffbg107/bg621/bg26/afffffbg11/bfbg11/effeg30/efaffbffffffbffffdffeg15/",
  "bfffffffeg11/effdfffffdeg23/effffdg11/dg12/afaffffffdg43/eg17/cg17/eg119/efffffeg155/d",
  "fffdg25/dfffdg83/dffbffbf9ffebfffffbffffffffbffbg14/bg19/eg14/dffeffdg21/dfdffeffdg140",
  "/dg29/dffdg29/dfffffdg29/dg123/dfdffffffffddg23/dg23/dfdffdg11/dfffffdffdg11/dg17/9eff",
  "dfffffdfffffbg17/bffeg29/bg11/efffffeg29/effff9effffdfffffcffeg18/dfdfffdfdg11/cg12/ef",
  "eg14/deg11/effffdffffffffeffdg17/eg243/dg23/dfdg21/dfdg23/dg38/bdg76/bg11/eg11/efffffb",
  "fffefffffffbg23/dg15/eg19/bg11/dfffefdg33/eg10/afffffffffbg14/eg13/effebfffffeffffeg35",
  "/eg12/efffff"]

/-- Packed bitset 33 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask33 : Nat := sunMask% [
  "g20/eg17/eg39/efefffffefffffffffeg154/efffffeg20/eg98/bg17/bg78/bfbg23/eg17/eg29/eg17/",
  "ag29/bg11/bffbfffffbg16/bbg83/bg620/ebg26/efffffbg25/effeg23/effffffafaffbefffffbfffff",
  "ffeg15/bfffbfffeg45/eg29/afag20/eg29/eg35/eg53/eg65/efffffeg158/bg11/eg13/bg21/bg77/eb",
  "fffffbg58/eg35/eg452/bg29/beg14/bg17/bffeg19/bg21/efffffeg29/efbfffeg10/effeg38/eg12/e",
  "feg11/efffeffffeg41/efffffeg36/bg199/eg23/eg50/eg62/bfbg51/bg29/bg134/bfffffffffbg13/b",
  "g18/bg65/"]

/-- Packed bitset 34 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask34 : Nat := sunMask% [
  "fffdf5fffffbffcdffff6feg18/7g14/2fefffffffff1ff1fffbe3ffc9f5ff0fcfffffffff0ff1ffffffff",
  "5df5ff2g128/effdffcffedffffcdg16/cdg16/effffffdg16/effeg27/dg11/5f5ffffffff1dffff9dfff",
  "fffffbffdfdff55fdfffff7bf17f5fffffffff5f7bf1ff5ff3ff7ff5ff5g14/1ff5ffffffff5ffdbffff5f",
  "ffff5ff7ffdffffffff2g35/6ff5fffff5ffaffdff2ff7ffeffdffag29/3ff5fffffdff9fffff1fffffdfd",
  "fffffffffbg18/3fbfffffbfff5dfffffddffffffff73g16/1fd9ffffffff55fdff3ffbg135/bfffff9fff",
  "fffff9ffbffeg10/6aff1f0fffff1dff5f79ffff5fffff6g18/cffffcfffffffff5f5cg365/ag13/2bffff",
  "2bg26/bf7bfbaf6g17/2bf2ffebf6g26/7ff7af2ffbffffffbfbffdffafffffffdfffffffbfffffffeg11/",
  "affdffffffefffcdg17/dafeg11/bfddg12/afafffdff5g17/dg19/7fffff6dg11/dffff4fffffdg11/eff",
  "fffdffffffdffff4g18/effffeff7fffff7g23/77g10/77g11/7f7ffffffff7fefff77feffffe6g11/6g17",
  "/7g120/cffdfdg14/ddg10/dfddeffdfdfffff7ffffffcfdfe5efffeg11/eg12/7ffffffdfdffdg18/9ff5",
  "ff9f9ff9ff2bfffff1ffffffffdf99fdg11/7bf15ff8f0g11/8ff9ff2bfffff9f5ef0ff7g20/55f5ff2ff1",
  "g131/effffffff47ffffffffdffffdffdffdfff7ffffc7f4g17/dfffff7dffffcff7ff5ffffffff7ff7fff",
  "fffff7fffcffff5g123/df5ffffffff59ffff73g16/55f7fff7f7g15/5d5ff5fdfffffffffdfffff5bd5ff",
  "ffffff5fd1ffffffffdffdff7ff1fffdfefffffffffbffffffdg10/9ddfff7g11/3f0ffffebffffccffffe",
  "3fffbeafffbfeffffccg11/2fffffffff7f7fffff1cffffddf5ffdfffdg17/dddff55fdfffff7cf55f5fff",
  "fffdfffcdcf4fcffffff7dfddfdefffcfffffffef6fc5ffffffffddfdefffffdfffffdf5ffcfffdffffdfc",
  "fffffffdfddddff5df5fffff7ffffffdfdfffdffddfdf5fc5fffff6ffddg14/df5ff5g18/effff6fffffcf",
  "ff9g17/bfffffdf5g12/dfffffcffdf6cffff1fffff6g11/6g11/bfffffffffdffcg10/6fffff9ff69ffff",
  "69eg10/bdfff6df5g14/7fffffffdcff6ff9ff6beffffff6fffbd4ffffffff7fdfffffffff7df7ff6g11/3",
  "ffcff8dffff4ddg22/7f6fff5ffff0ffdg14/2ff6fff5f4ff1fdfffffffff8fdfffffffffd5ffff3ff58ff",
  "fffff9g21/bf9fffffdfffffffffefffff9fffffdfffefaf1fefff3fffff5fffef5feg151/"]

/-- Packed bitset 35 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask35 : Nat := sunMask% [
  "fffffdfffffbffffffff7feg18/7g14/bfefffffffff9fffffffe3ffcfffff4fcfffffffff0ff1ffffffff",
  "5ff5ffag134/cffeg23/cg86/5ffffffff1fffff9g17/5ffdfffff7ffdffdg11/7bf1g11/7g17/1ff5g12/",
  "bffff7g125/dff9g11/dg38/bg20/7g17/1ff9ffffffff5ffdffbffbg167/6effff6ffffffdffff79g10/6",
  "g18/cffffcg11/5g366/ag13/3fffff3g56/3ffeg29/7ff7afaffbffffffbfbffdffeg35/effdffffffeff",
  "ffdg18/afeg11/bffdg12/afag44/7fffff6g17/6g35/4g26/7fffff7g23/7g26/7g10/efff7g20/6g17/7",
  "g120/dffffdg30/effffdfffff7ffffffcffff5eg28/7ffffffdffffdg18/9fffffffdffdff6g15/df9ffd",
  "g11/7ffdfffaf0g11/8g15/ef4ff7g23/5ffaff3g365/5ffffffff5fffff7g17/5g25/d5ffdg11/dfffffd",
  "fdfffffffff5ff1ffffffffdffdfffff7g22/dg30/4ffffebffffccg10/eag10/ccg23/7ffffffdfffffdf",
  "7g25/dfff5fffffffffefdg13/dfcf5g11/dfffefffcfffffffef7g11/dfffefffffdfffffdf5ffcffffff",
  "ffdg11/dffdff5ff5fffff7ffffffffdfffdg16/6ffdg15/df5ff5g18/eg10/cg29/dg12/dfffffcffffee",
  "g10/eg11/eg24/eg10/7fffffdg26/6ff5g14/7ffffffffcffeg20/6ffffffff7g14/7ffeg11/3ffcff8ff",
  "fff5fdg24/6ffffffff2ffdg17/effffffff5fdfffffffffag17/bff7ffffffff9g21/bf9fffffdfffffff",
  "ffefffff9fffffdfffffbf1g11/5g159/"]

/-- Packed bitset 36 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask36 : Nat := sunMask% [
  "g68/dg11/cfffffcg11/effdfffffffffdfdffeg134/dffedffffddg16/edg23/dg16/eg30/dg11/dg10/d",
  "dffffddg17/dg10/dg15/bfbg11/dg17/bg15/bg16/dg47/dfffffdffeg11/efffffeg29/bffdffffffffb",
  "g107/bffbg614/ebfffffbg32/bg25/eg33/afaffbffffffbfbffdffeg23/eg11/effdffffffeffffdg18/",
  "eg16/dg12/afaffffffdg43/eg17/cg35/cg107/eg11/eg143/dg15/dg13/dfffdg83/dffbfdff9ffebfff",
  "ff9g10/99g22/dg11/8g17/cg24/dfdffeffdg365/dffffffffd9fffffbg17/dg23/dfdffdg11/dfffffdb",
  "g13/9g17/9fffdg11/bg17/bg19/dg47/ag17/9effffdfffffdfffdg17/dfdfffdfdg11/dg12/efeg15/eg",
  "11/effffdg11/dg14/dffcfffdffffdg11/ddfdg27/dg16/dg20/dg153/dfffffdg17/dfdg23/dg23/dg38",
  "/bffffffdg40/bg41/ag12/dffffffffefffffff9g23/9g15/eg31/dfffefdg153/"]

/-- Packed bitset 37 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask37 : Nat := sunMask% [
  "g11/bffffffff7g20/7g14/bg11/dfffffffe3ffcfffff4fcfffffffff2ff1g11/7ffag131/dffdffeg23/",
  "eg95/5fffffdg17/7ffdfffff7ffdg14/7bf3fffff3ff7ff7g17/3ffdg12/bffff7g125/dg14/dg59/7g17",
  "/3ff9g11/dffbffbg167/6effff5g11/79g10/6g35/7eg379/6fffff7g53/7ff7ffeg33/afaffbffffffbf",
  "bffdffeg35/effdffffffeffffdg18/ag13/bffdg12/afag44/7fffff6g17/4g35/4g18/effffeffffffff",
  "7g50/7ffffffff7fefff7g20/6g138/dffffdg30/effffdfffff7ffffffdffff5eg28/7ffffffdffffdg18",
  "/dfffffffdffdff6g17/9g14/7ffdfff9fdg11/8fffff6fffffffffef4ff7g23/5ffeff7g365/5ffffffff",
  "dg49/dfffdfdfffffffffdfffffffdg12/9g11/dfffff3g34/ddg17/5g10/ccffffefffffeag10/ccg11/a",
  "g11/7ffffffdffffddffffdg23/dff7ffdfffff7ffdff5g12/cf5ffffffff7ffdfffeg16/5g11/defffffd",
  "fffffdf5ffcffffffffdfffffffffdfdffdff7ffffffff7ffffffffdfffffffffdf5ffffffff6ffdg15/df",
  "7ff5g18/effffefffffcg29/5g12/dg10/6cg10/6g11/6g24/eg10/7fffffdff7g23/7ff5g14/7ffffffff",
  "dff7fffff7g23/7g29/3fffffcfffff7g26/7ffffffff3ffdg17/6ffffffff5fdfffffffffag21/cffffff",
  "f9g21/bf9g15/efffff9g19/bfffffdfffefffeg151/"]

/-- Packed bitset 38 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask38 : Nat := sunMask% [
  "fffdfdfffffbffcfffffeg47/dg11/cdffff8g11/effdffffffffddffffag134/cffffffffcg17/cg41/eg",
  "42/dg10/ddg14/bffdffffdfffffffffbfdg17/dg11/dg17/bg11/dfffbg133/bg50/bg59/bg141/bfffff",
  "fffbffbffeg10/eaffffefffff9g11/dg24/effffcg11/dg366/bg13/ebffffebg26/bg31/eg33/afaffbf",
  "fffffbfbffdffeg15/bfffffffeg11/effdffffffeffffdg18/eg16/dg12/afaffffffdg43/eg17/cfffff",
  "dg29/cg107/eg11/eg143/dg14/ddg10/dffdg20/dg63/bffdffbfdff9ffebfffff9g10/99fdg12/bfffff",
  "bfdg11/cffdfffffffffdffff8g24/dfdffeffdg140/cg14/dffdffdffffffffcffcg35/dg24/effffdg12",
  "5/dffffffffd9fffffbg16/dg24/dfdffdg11/dfffffdbfdg11/9g17/9fffdg29/bg19/cfffffbfffffdg3",
  "5/ag17/9effffdfffffdfffdg17/dfdfffffdg11/dg11/defeg12/dffeg11/effffdfffffffffdfdeg16/e",
  "g23/dfffffdg59/dg18/eg10/cfffdg44/effdfeeffffdg17/eg21/dffeg19/e9ffffe9g11/bffffeffdg2",
  "3/cffeffdg15/bfcg45/dfffffdg25/effffffffbffdg21/dffffbg11/ag12/dffffbffdafffffff9g23/9",
  "fffffdfffffffffefffffbg13/dg11/dg159/"]

/-- Packed bitset 39 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask39 : Nat := sunMask% [
  "bfbffbbfffbbffeg23/abfbg12/bffffbffffffffeg11/efffffafbbg26/bfffeg47/efffffeg70/bfffff",
  "ffffbfbfffbg10/bbfbffabfbg14/ag32/bg26/bffbbfbffbffffffbfbffbg12/bfffbbbfbffbg12/bfbfb",
  "bg54/bfbffbafbfffbfbg27/afeg15/afafffffffffefeg15/afafffffffffefffffeg11/bfbfffffbffff",
  "fbfbbffaffbg16/bbffaffbg14/eg29/afbg21/effffffffbg132/bffffffffbffffffffbffbffag10/eff",
  "ffffbffffbg18/efffffeg10/beffffeeg377/bfbffbg15/bg14/bfbbfbffffffefeffebfffbg19/efeffe",
  "fffffffffbffffffffeffffeffefffafaffbefbfffbffffeffaffeg12/bfffbfffaffffffffeffffffefeg",
  "21/efeffeefeg20/effffffafafffeg10/efffffeg32/efffefeg23/effeg12/effffefffffeg59/eg35/e",
  "fffffeg11/eg140/bffbffbfbg28/bg16/ag53/efffffbffbbfffffbfffffffebg14/bffbffbfebg14/bfe",
  "g11/eg11/eg33/bfeg170/efffffeg29/eg156/efffffffffbfffeg15/bfffbbbffffbg24/efeg15/affff",
  "bbg11/eg13/efffafbfffffffffbfbg15/bffbffafbbffffffffefffffafbg21/efffffafbbffbg23/efbf",
  "ffeg13/eg33/efffffefefffffffffefefffffffffefefffeg17/efffffffefffffffffbg10/eg42/bfffb",
  "g31/bg10/eg18/effffbfffffafffbfafffbg11/bfbfffbfbg24/eg16/eeffffffffbffffffffeffffefff",
  "fffeg19/bbfbfffbg10/bbfbffeffffffffeffeffefffffbg26/bbbafffbfbg11/eg11/bffbffbffffbeff",
  "bg17/bfbbfffffbfffffeffffffffbfbbg26/bg29/bffbg240/"]

/-- Packed bitset 40 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask40 : Nat := sunMask% [
  "fffffbffffbbg26/bbfbg17/bg20/efffffag29/bfffeg47/efffffeg70/bg33/bfbg47/bg47/bg18/bfbf",
  "fbg12/bfbffbg54/bfbffbg130/bbffeffbg20/affbg14/eg29/bfbg30/bg600/bffffbg15/bg14/bfbbfb",
  "g38/eg12/bg20/afaffbg11/effeffeg20/affffffffeffffffefeg23/effeffeg20/effffffafag20/eg6",
  "5/eg23/eg59/eg35/efffffeg155/bffbg47/ag69/bfffffffebg38/bfeg23/eg33/bfeg170/efffffeg20",
  "0/eg26/bg47/bbg25/eg17/bg23/bbg16/bg29/bbg28/bfffeg47/efffffefeg74/eg89/eg23/bfffffaff",
  "fffag21/bfbg51/bg13/effffffeg22/bfffbg25/effeg35/bbbg30/bg10/beg29/bfffffeffffffffbffb",
  "g26/bg29/bffbg240/"]

/-- Packed bitset 41 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask41 : Nat := sunMask% [
  "g86/eg168/bfbfffbg67/bg29/bg17/bg17/bg78/bfbfffffbg33/efeg27/efeg15/bfafffffffffefffff",
  "eg11/bfbfffffbffffffffbfffffbg16/bbg50/bfbg30/bg602/bffbg15/bg26/effffebg47/effffeffff",
  "ffafaffbefbfffbffffeffeffeg12/bfffbfffeg47/eg20/effffffafag14/eg89/eg65/eg41/eg152/bff",
  "bffbg47/bg77/ebg38/bg13/eg47/eg176/eg220/bbg53/bg30/eg32/bffeg19/bg30/bffbg23/efbfffeg",
  "13/eg116/eg42/bg70/bfffffafffffag48/eg47/eg43/eg11/eg38/eg17/eg23/eg20/bfbbg11/effffff",
  "ffbffbg26/bg29/bffbg240/"]

/-- Packed bitset 42 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask42 : Nat := sunMask% [
  "bfffffbfffbbffeg23/eg15/bffffbg20/efffffafbg27/bg144/bg10/bbfbffeg50/bg26/bg117/bfbfff",
  "ag35/efeg45/afafffffffffeg17/bfbg11/bfbbfffffbg16/bbg50/bfbg30/bg141/bffffffffbffbffeg",
  "10/eg11/bg36/effffeg378/bg20/bg26/efeffeg26/effefffffffffbg16/efffafaffbffffffbfffffff",
  "eg15/bfffbfffeg45/efeg27/afag20/eg65/eg17/eg101/efffffeg11/eg146/bg47/bg53/efffffffffb",
  "fffffbfffffffebg14/bffbg20/bg25/eg35/eg170/efffffeg196/bg23/bg54/bg63/bg22/bg29/bbg28/",
  "bfffeg83/eg25/eg20/eg108/eg10/afffbfafffbg11/bfbg47/eeffffffffbg20/eg20/bfbfffbg10/bbf",
  "bffeffffffffeg39/bbag29/bg10/beg20/bfbbg11/effffffffbffbg26/bg29/bffbg240/"]

/-- Packed bitset 43 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask43 : Nat := sunMask% [
  "g86/eg168/bfbfffbg67/bg29/bg17/bg38/bffbg56/bffbffbfffbfbg45/afag27/bfafffffffffeg17/b",
  "fbfffffbffffffffbfffffbg20/eg17/eg29/afbg30/bg602/bffbg15/bg26/efeffebfffbg43/eg11/afa",
  "ffbefbfffbffffeffaffeg20/eg15/efeg29/eg27/afafffeg10/eg38/efffefeg110/eg41/eg152/bffff",
  "fbg47/ag77/ebg38/bfeg59/eg170/efffffeg200/eg74/bg26/eg15/bfbg21/eg17/efbg27/bffbffbg23",
  "/efbfffeg13/eg33/efffffefeg188/bfffffafffffag96/eg19/bffbfffbg25/effeffefffffbg26/bbba",
  "g29/bffbffbfffffeg35/effffffffbfbbg26/bg29/bffbg240/"]

/-- Packed bitset 44 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask44 : Nat := sunMask% [
  "cf4d55cf1b61cffd47af2f63ffffff9f0945af8941ff49f9ff2bf3afabf38ff9f58f89438f4b418fc94f8f",
  "0bc9ff3b738f0b41ff2f63ffef67bfaffbg122/effeffdfecffcfcfffefcfffffffffcfccffcfccffcfccf",
  "fcffcffcfecffffccffdfdfffdfddffffffffefecffffffffdfccffefeeffffddffefff4f4df44f57f40f0",
  "5f7cf8ffeffffff1f05f4af8dfc1f25f40f45f41f95f5fff5f40f05f61f1df52f6fff8f8ffcffb5f70f05f",
  "4ff2ff6ffffff2ffff7g122/0958ff9befff414bff8fc8ffffffff2f6effffffff4148ff21f8fff368fff5",
  "4fff055eff0d48ff4f4fffffffff1159ff0148ff236eff454cffaffb0f09501f3ff10f01634f8f41ffffff",
  "9f0144bf21403f2f620f01f00f01700ff1459f03c26f4f440f414f8f0340ff11f10f0340ff2362ff4f446f",
  "eff7ffffff0f936f2f236f5f1fd1g12/2f0140ff414f0f21f0ffffff0ff1461f11572f3b620fc14fffffff",
  "ff11534fc564ffffffff45f42faff31f8dff2f13ff0f0f4fff4f4fffffff1f1f5g13/0f01ff8f09ef3ff37",
  "f2ff14f0f095f0ff95fcf474fff1f5f2f014fff236fff454fffbfff8f8fd88fdfe8cfcdcf8f8fc8ffffffd",
  "fddccaff9e89f89f8ff99f88ffbe88ff9cf8f89dacf89d88fc9cf8f9bf8ff99d99ff9f8ffbbfbffcdedefe",
  "fff6f6fff2f33622f236bg12/3f23f62f23723f23622f23f22fa3623ffb662fff62bfab622fffffbf2f6af",
  "f3bf33f3373ffffffff67666fefff0f0974ff97600f01634f0f60ffffff5f45642f0160ff01603f11f9fff",
  "fff0ff1640f01629fd9f90f417f8f0361ff11710f0161ff23e2ff6766afaff30f2bf18fbbf90f61ff4f2ff",
  "1ffffff1f21f52ff5f31f61f14f21f1ffffff8ff9fd8f21f30f2fffff7fff8f23f1ff31f10f21f1ffabfbf",
  "f65f52fafff4f4d5fff57f4ff45e74f4f4fffffff5f65446f6f66dfcdde4f47f44f45f44ff544ff45464f4",
  "f644f456fcfc744ff55554f4554ff676fffffff7feff76faf7a6f77ff6f6767afffefffffffbfabee3f236",
  "2ffffff3ff3fa2ff3f22ff3662f23622f2b6f2f636fffffffff337f2f6362ff2362ffefee3faff30f09522",
  "f33660f01430fff4affffff9f01463f1f53g14/0162ffffff8f01420f09424f454f8f0742ff1953fffffff",
  "fa762ff45462faffbdfddfc4f5ff44f5df7ff5ff4ffffff7f7ff66f7df45f7df44fddf44f5df44ffdf4cf5",
  "df6ff7ff64f7dffcf5ff4fffdf74f5df4ff7ff6ffffff6ffff71ff9506fd7744f45c71fff51g18/1f09f40",
  "f05f80f096f0ff145ff01420f09410f496f8f0342ffffff0f0140ffffffff45442faff32f2b72afbbea2fb",
  "3632f2f62ffffffff2f673f23623f63632f23f22f2366fffbfeff2363af6b63ffffffef6766ffb3732f23f",
  "2ff2362ffefeeffffffcf0d7f4f3b6f4f094f4f0f4fffffff5f094fef094f5f2b4f4f89g14/4ff96f5f195",
  "f4f494fdf3b5fff195f5f094fffabffff4d4f6fafff0f0955ffffff0f81438f8fc9ffffff5f01553ff9511",
  "f01490f09ff0f09f15ff54f0f0143af89c92f414f8f4341ffffff1f0141ff2367ff454d2faff31ff951dff",
  "bf91f11531f5f51g12/3f115f1f115f3f33ff1ff1711ff1551f13539f99d93f515f9f135fff11511f1353f",
  "f7f7fff55553fbff3ff99d8ff976fff3363ff9fc8ffffffff99ccffffffff1140ff11f0ff1160fffbccff1",
  "142ff1948ff514ffff340ff11f1ff114fff3362ff5554ffffffdfdddc4f57f44f5567cfdfccffffffdfddc",
  "c6f55455f55444f55f4cf55647ff5554fd5465ffffc4f574fcf574ffffdfd4f5544ff77e6ff55546ffff70",
  "f89ff4f57f42f23ff0f0ff0ffffff5f05f42f01f41f1ff1ffffff0f01f00ff9f40f01f24fc9f20f41ff9f1",
  "3f1ff11f30f01f4fff3f2g12/2f2bf3ff1bf50f49f30f2ff1ffffff1f89f52f09f1g12/0f0bff0ff9f52f2",
  "bf32f2bf31f49ffff2bf3ff1df10f19f1ff2bf3ff4df5afbff32faff20f33f12ff1fb0ffff0ffffff1f11f",
  "f2f05f03f01ff1f13f11f13f9cffffc0f81fa0f0bf02f63ff8ff7f2ff11f90f01ffff23f2ff55f72faffff",
  "f89d84f33700f85f34f4f55ffffffff015fffffff5fd5f4fff5f02f01780ff1541f91531f09502fe37faf1",
  "350ff11510f81d0fff376fff5542faff3ffffff2f1360g18/1f1f442f1140ffffff4f55f40f11f00ff1440",
  "f1f4a0f19400f534faf33e2ff11518f99cfffb366ffffff3fbff30ffd50ffffff0fff430fff40ffffff1ff",
  "5443ff5401fff420ff5f00ff7711ff5558ffdca0ffd402ff76f8fff4cfffdd90ff5f0ffffeaffffff2ffff",
  "3"]

/-- Packed bitset 45 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask45 : Nat := sunMask% [
  "cf4d558f1b61cffd47af2f63ffffff9f0945af0941ff09f1ff2bf3af2bf38ff9f58f09438f09418f494f8f",
  "0b41ff3b738f0941ff2b63ff6f67afaff3g122/effeffdfecffcfcfffcfcfffffffffcfccffcfccffcfccf",
  "fcffcffcfecffffccffdfdfffdfddffffffffcfccffffffffdfccffefeeffdfddffefff4f4df44f57f40f0",
  "5f78f8ffcffffff1f05f4af8dfc1f05f40f05f41f15f5fff5f40f05f61f1df52f6fff8f8ffcff15f50f05f",
  "4ff2ff6ffffff2ffff7g122/0958ff9befff014bff8fc8ffffffff2f6effffffff0148ff01f8fff168fff1",
  "4fff015aff0948ff4f4fffffffff1159ff0148ff236aff454cffaffb0f09501f1f710f01430f0f41ffffff",
  "1f01442f01403f2f620f01f00f01700ff1450f01424f4f440f414f8f0340ff11f10f0140ff2362ff4f446f",
  "eff7ffffff0f136f2f236f1f1f51g12/2f0140ff014f0f01f0ffffff0ff1441f11532f3b620f414fffffff",
  "ff11514f4544ffffffff45f42faff30f09ff0f13ff0f0f4fff4f4fffffff1f1f5g13/0f01ff0f016f3ff37",
  "f0ff14f0f095f0ff15fcf474fff1f5f0f014fff236fff454fffbfff8f8fd88f9be8cfcdcf8f8fc8ffffffd",
  "fcdccaff9c89f89f8ff99f88ff9e88ff9cf8f89da8f89d88fc9cf8f9bf8ff99d98ff9d8ffbbfbffcdcdefe",
  "fff6f6fff2f33622f2363g12/3f23f62f23723f23622f23f22f23622ff3662fff622f2b622fffffaf2362f",
  "f33733f3373ffffffff67666fefff0f0970ff13600f01630f0f60ffffff5f45642f0160ff01601f11f1fff",
  "fff0ff1640f01629f99f90f417f8f0361ff11710f0161ff2362ff67662faff30f29f18fbbf90f21ff0f2ff",
  "1ffffff1f21f52ff1f11f21f10f21f1ffffff8ff9fd0f21f30f2fffff7fff8f23f1ff31f10f21f1ffabfbf",
  "f65f52fafff4f4d5fff57f4ff45474f4f4fffffff5f45446f6f66dfcddc4f45f44f45f44ff544ff45464f4",
  "f444f454fcf4744ff55554f4554ff676fffffff6feff72f2f726f77ff6f6767afffefffffffbfabee2f236",
  "2ffffff2ff3f22ff3f22ff3662f23622f2b6f2f636fffffffff337f2f2362ff2362ffefee2faff30f09522",
  "f33620f01430fff42ffffff1f01463f1f53g14/0162ffffff0f01420f09424f454f8f0342ff1153fffffff",
  "f2362ff45462faff3cfddfc4f5ff44f5df7ff5ff4ffffff7f7ff66f5df45f5df44f5df44f5df44ffdf44f5",
  "df6ff7ff64f5dffcf5ff4fffdf54f5df4ff7ff6ffffff6ffff70ff9504f57744f45471fff51g18/1f01f00",
  "f01f00f016f0ff145ff01420f09410f414f8f0340ffffff0f0140ffffffff45442faff32f2b72afbbea2f2",
  "3632f2f62ffffffff2f672f23623f23632f23f22f2362fffbfeff23632f2b63ffffffef6766ff33732f23f",
  "2ff2362ffefeeffffff4f095f4f1b6f4f094f4f0f4fffffff5f094f6f094f5f094f4f09g14/4ff94f5f195",
  "f4f494fdf1b5fff195f4f094fffabffff4d4f6fafff0f0951ffffff0f01438f8fc9ffffff1f01552ff1511",
  "f01410f01ff0f01f14ff54f0f01438f89c90f414f8f0341ffffff0f0141ff2363ff45452faff31ff9519ff",
  "bf91f11531f1f51g12/3f115f1f115f3f33ff1ff1711ff1551f11539f99d91f515f9f135fff11511f1151f",
  "f3f7fff55553fbff3ff99d8ff136fff3363ff9fc8ffffffff99ccffffffff1140ff11f0ff1160fff9ccff1",
  "142ff1940ff514ffff340ff11f1ff114fff3362ff5554ffffffcfdddc4f57f44f5547cfdfccffffffdfddc",
  "c6f55455f55444f55f44f55645ff5554f55464ffff44f554fcf574ffffdfd4f5544ff7766ff55546ffff70",
  "f09ff4f57f42f23ff0f0ff0ffffff1f01f42f01f01f1ff1ffffff0f01f00ff1f40f01f20f09f00f41ff9f1",
  "3f1ff11f10f01f0fff3f2g12/2f2bf3ff1bf10f09f30f0ff1ffffff1f09f52f09f1g12/0f09ff0ff9f52f2",
  "bf32f2bf30f49ffff2bf3ff19f10f19f1ff2bf3ff4df52fbff32f2ff20f13f10ff1f30ffff0ffffff1f11f",
  "f2f01f01f01ff1f11f11f11f1cffffc0f01f20f09f02f63ff8ff3f0ff11f10f01ffff23f2ff55f52faffff",
  "f89d80f13700f01f34f4f55ffffffff015fffffff5f45f4fff1f00f01700ff1541f11530f09502f637f8f1",
  "350ff11510f0150fff372fff5542faff3ffffff0f1360g18/1f1f442f1140ffffff4f55f40f11f00ff1440",
  "f1f420f19400f514faf3362ff11518f99cfff3362ffffff2fbff30ffd50ffffff0fff430fff40ffffff1ff",
  "5442ff5401fff400ff5f00ff5711ff5558ffdca0ffd402ff76f8ff740fffdd90ff5f0ffffeaffffff2ffff",
  "3"]

/-- Packed bitset 46 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask46 : Nat := sunMask% [
  "ffdf55ffff6fffff5g17/6fff8ff1ffffffffeff7ffbff3fffff5ffaffbg14/cfcdffbfffffeff7ffbff3f",
  "fff6fffaffbg125/effffffffcg19/efffffedffffeffffffeffffecg26/efecg10/eg11/ddg12/6fffff0",
  "f8fffff8fffffffffbfbffeffffff9ffffcffffffff9ffdfffffe2fag29/affeg12/2g129/7bg10/6fffff",
  "f8g22/68g11/8ffff6fffbffeffffffffdfeg15/bfefffff7ffffffdffbffbg126/efff6fefff6fdffff5g",
  "22/6feffff6g10/66fffff7ffffffdg15/7fefffe6g11/7effff71f9fff2fffff0fff4fffcg27/efcfffcf",
  "bfefffff7f6g11/4fffffcfff4fffff7fffffffffbfffffff5fffbfff9fbff9fffffbcfffffafaffag11/e",
  "bffff99ffff8fffffc8ffff9bfffffafeffag24/bg23/7g11/3faf6g13/bfbffe6faf73bfffeaffeff62ff",
  "f6fffffff2ffff2g14/ef6fffffff3fbff3g10/e7ffefffffbfffffff67ffffffffaff6g10/6f2fff67fff",
  "fff7g19/bfffffffff7fffffefef67ffbf7f6fefe7fffff7ffffffafafffefbff5ffffffafefffffeff5ff",
  "ffffffbff7affff3bffffbffeffdg12/efeff7g14/efffffbfffbfaff3ffbffbfffff5afafffefff7fffff",
  "f7ffffeg17/e7ffff6fffffdffffffdeffff5efff67g12/efffeg36/7ffbf7affffff6fef7g13/bfbffe3f",
  "ff7bg18/afff7effafffffffff6feg11/bf7f2feffaffff7bg12/bfbffa3fffe7ffffff3ffffbffffffffb",
  "fee3fbff3g14/bfe2ffffffffaff2ffffff7fefffffefeeffbg11/bffbffffff3fbffbffdffefffff74fdf",
  "ffffdffeg11/6fffff75ffff66fdffe4fdfffeffff6g12/4fffffdfdfffffffffeg10/7ffffff6ffff7fff",
  "ff9ffffffffcfeffffff9g23/effefffffdfefffffddffbffbffffffffefefffcffeffffffffafeg11/ddf",
  "feffb7fbf73ffffeb6fbf6g15/bfe77fafe37fff63efefff6fbf66ffffffffaff3g12/efffe6ffbfff6fef",
  "f2ffff77g132/9f9fffffffffdf9g17/bfffbffff9g12/9f9ff9g24/dfdffdg23/dffffff9fff51fffffbf",
  "f9fff1ffff1g12/3f9fdf9g11/1fff79bfff5d3fbff3ffffff7fdfdfffffffffbf7f3fbff3ffff7fffffff",
  "7g10/cffff6g12/9g22/40fffff4fffffcffffccfffff2g16/4cg10/efffff73ffffdg127/2f9fff6ffff7",
  "ffffff3f9ff5ffffffffbff7ff9ff53ffff1g12/efffff3fbff3ffffff6fffffffdff5ffffff2fbg33/8fc",
  "g15/bfbfffafag15/8fdfffefffffefefffffffffdfefffffefffffffffbfbfffffbfffffffffafffff7ff",
  "ff62ffff7afffff0ffff6g12/2ffff5g12/9ffffdefffff2ffffeffffffeg10/7ffffff2g10/7g23/7ffbg",
  "38/7ffbffffffff7g23/7ffbfffffbff7fffff7fffff7ffbff7ffffffaffffbg18/bfbfeeefffddfffffff",
  "fdffd8ffffafffffdag11/cfffcfefffeeffbfffafbfffffbfffffffffbfbg15/0fff6g13/bffff7ffffff",
  "1fff6fffffff0ffff1ffff77affffeffffffefffefcfff7cffffff2ffff2fffffbffffff2ffff3"]

/-- Packed bitset 47 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask47 : Nat := sunMask% [
  "ffffd5g10/dg36/7fffff7g28/cg12/7g10/eg132/eg28/eg18/effffeeg28/eeg36/efffffag17/bffffe",
  "ffffff9ffffeg11/dffffff2g47/ag189/eg35/eg149/efffffeffffff5g76/e7g17/75fffff7fffffdg53",
  "/7g11/5fffffdg35/bffffbfffffbffffffbg16/efffffbbffffafffffebffffbbfffffaffffbg24/bg23/",
  "7g15/eg25/bg10/e2fffefffffff3ffffag16/eg12/bg10/eg17/e7g66/7fffffefffe7g11/7fffff7ffff",
  "ffafffffeffff5g17/dg11/7ffffffbffffbfffffdg47/3fffffbffffffag21/eg17/eg19/efffffeg17/e",
  "fffeg157/bfffff3ffff7g29/bg29/3ffffff7g35/bffffbg11/7cg29/dfffffefffffcg23/efffffdg29/",
  "effff7g120/7ffff3ffffebefffeg17/effffffb7ffff3efffff6fffe6g24/efffe6g11/3fffff7g132/dg",
  "11/dg41/dg29/dg53/7ffff7g35/bffffff7ffff3g24/7ffff3g23/cffffeg12/dg23/4fffff5fffffdfff",
  "fccfffff6g16/ccg10/effffff7ffffdg127/ag22/7g11/7ffffffbffff3g12/efffffbffff3ffffffeg10",
  "/7ffffffbg35/8g41/8g11/eg11/dg35/afffff7fffff6fffffafffff2g35/9fffffefffff2g11/eg17/2g",
  "112/7g11/7fffff7g11/7g132/cfffeg25/5g11/5ffff5ffffffeffffeffffffefffefcffffcffffffeg17",
  "/efffff"]

/-- Packed bitset 48 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask48 : Nat := sunMask% [
  "ffff5fffff6g27/cg11/eg35/cfcfffffffffeg13/6fffeg128/effffffffcg19/effffffdffffeg11/eg6",
  "7/7g13/dfffffffffbg11/dg13/dffdffffff2feg29/effeg12/ag129/7bg17/cg23/dg11/bffffeg35/eg",
  "12/dfffffbg130/eg12/5g22/7ffffff7g10/6ffffff7g28/e7g11/7fffff77fffff3g41/efefffeg11/7g",
  "11/efffffeg35/9ffff9fffffbffffffbg16/eg17/caffffbbfffffafeg27/bg37/eg23/efffffffeeffef",
  "fe6fff6fffffff7g21/efffffff7g19/eg14/7g11/6g62/eff7g26/eg17/effffffffdg26/effdg32/efff",
  "ffffffbg16/dafefffefff7g29/eg11/dffffffdffffffeffff7g12/efffeg36/7fffffag24/bffffeffff",
  "fbg18/affffeg12/eg17/bffffag24/3fffe7g29/3g16/e2g11/7g42/bffffbg11/7ffdg27/5ffff76fdff",
  "f4fdfffeffff7g12/6fffffdfdfffffffffeg17/effff7fffffdffffffffeg32/effffffffdfefffffddg1",
  "4/efefffdg11/efeg11/ddffefff7fff73ffffebg22/effffff37ffff7efffff6fff66g11/7g12/efffeff",
  "fffff6ffff3g138/dg13/dg26/dg14/dffdg24/dffffdg23/dffffffdfff51fffffbffdfff5ffff5g14/df",
  "ffdg11/5fff7fffffff7ffff7ffffffffdfdg13/7ffff3g23/cg17/dg22/44fffff4fffffcffffccfffff7",
  "g16/4cg10/eg11/dg127/7g17/7ffff7g11/7fffff7fffff7g12/efffff7ffff7ffffff6g10/7ffffff2g3",
  "7/cg23/eg15/cfdfffffffffefeg11/efffffeg27/eg10/6fffff7ffffff8ffff6g17/5g12/9fffffeffff",
  "fag11/eg10/7ffffffbg76/7g35/7g11/7g17/7g11/bg18/bfffeefffffdffffffffdffdg11/dbg11/cfff",
  "efefffeeffffffag58/7ffffff7fff7fffffffdffff5ffff77eg11/efffefcffffcffffff6ffff6g12/eff",
  "ff7"]

/-- Packed bitset 49 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask49 : Nat := sunMask% [
  "ffffdg83/dg156/eg28/eg11/effffffeffffeg67/6fffffbg17/bg11/9g16/dffffff3g47/2g189/eg17/",
  "eg17/eg149/eg12/5g22/eg17/effffff7g28/e7g17/77fffff6fffffbg35/eg17/7g11/6fffffeg35/bff",
  "ffbfffffbffffffbg16/efffffbbffffefffffebffffbbfffffag29/bg23/7g45/effffffe6fffefffffff",
  "7ffffeg16/efffffff7g15/eg18/7g11/6g17/7g47/7g11/7g18/eg11/bg10/dg11/7ffffffbg10/dg47/7",
  "g12/afffffeg34/7g24/efffeg13/efffeg42/eg24/bffffefffffbg18/affffeg12/eg17/affffag18/bf",
  "ffff3fffe7g23/efffff3g16/e2g11/6g42/3ffffbfffffefffff7dg10/eg18/5fffff6ffffe4g23/4ffff",
  "fdg11/eg17/6ffff7g120/7ffff3ffffebg22/e7fffff37fffffefffff6fffe6g24/efffeg12/3g138/dg1",
  "1/dg28/dg12/dffffdg24/dffffdg35/3g12/7ffff7g30/7g11/7g11/7g17/7g17/7g10/cg17/9g22/c4ff",
  "fff5fffffdffffccfffff6g16/ccg10/eg11/dg150/5g11/7fffffdbffff5g12/efffffbffff7ffffffeg1",
  "0/5g42/9g41/8g11/eg47/afffff7fffff6fffffbfffff0g35/9fffffefffff2g11/eg17/7g76/7g11/7g2",
  "3/7g29/7ffffffeg27/eeg42/efffefffffeeffffffeg35/9g17/bffff7ffffff1g11/9ffff1fffff7afff",
  "feffffffefffefcffffcffffffaffffeg12/6ffff3"]

/-- Packed bitset 50 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask50 : Nat := sunMask% [
  "ffff55ffff7g30/7g11/7fffff7fffff5g22/cg12/7g10/6g132/eg34/efffffeffffffeffffeg29/ecg22",
  "/dg13/eg35/dffffcg11/dfffffe2g47/ag129/7bg40/6cg11/8ffff6ffffffeg28/eg18/bg130/7g35/7g",
  "24/7g22/7fffffe7g17/73fffff2g41/efffffefffefffff7f7g11/6fffffefff6g31/9ffff9fffffbffff",
  "ffbg28/efffffcaffffbbfffffaffffbg24/bg63/73ffffeffffff62fffefffffff2ffff2g16/6fffffff3",
  "ffff3g10/eg18/7g66/7fffffeffff7ffffff7ffff7g12/ag10/5g35/3g11/dg42/bffff3g12/afffffeg3",
  "9/eg19/eg17/efffeg157/bffffa3ffff7ffffff3g22/3g29/2ffffff7g35/bffffbg11/7g29/7dfffffef",
  "ffffcfffffeffff7g12/efffffdg29/effff7g58/efffffdg17/eg17/eg11/dfffffff7fff73fffffbg29/",
  "77fff77efffff6fff66g24/efffe6g11/3g138/9g53/bg29/dg39/7ffffffbffffff3g35/bffffbffffff3",
  "ffff3g24/3ffff3g23/cffff7g35/44fffff4fffffcffffccfffff2g16/4cg10/eg11/dg127/6g17/3g22/",
  "7fffff7g12/eg17/6g10/7ffffff2g77/9fffffefffffeg29/bg17/ag10/6effff7ffffff8g22/7g12/9ff",
  "fffefffffbffffeffffffeg10/7ffffffag88/7g23/7g11/7g17/7g166/6fffffffeffff5ffff77effffef",
  "fffffefffefefff7cffffffeg17/effff7"]

/-- Packed bitset 51 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask51 : Nat := sunMask% [
  "fffff5ffffe1ffffffff3fe7g17/3ffffffffeff7ffaff3ffffffffafcfff5fc1ffcfffff4fcfffffffff0",
  "ff1g11/7ffaffbg125/effdffcffeg17/cfffffcffcfffffeffffffffcg44/cg24/7fffffff1fffef9ffeg",
  "12/ef8ffc7fffff6fcffd3fbfffffffff2f2fffbf1fffaf6g17/0ffcg12/ag130/dg14/9fedffffffffefe",
  "g24/bffffefff2fffff0fe9ff4g17/0ff9g11/dffaffbfffff4ffffffff3fffff9ff5ffffffdfaffcffaff",
  "9ffffff6fcff56ffff8fffff5dfafffffffff5fffffdffff5ffffff7f4ff0g11/4efeff7g14/6fffdf7fd5",
  "g24/7feff5ffffff6fffc61f7fffff7fe6g18/6feff4g11/7afeff7g120/9fffff9fdfe8ffffff8f9fccff",
  "ffffdfdfcceffffag12/affffbbfffcf8fafdfdf8fd8afefffdffffcg23/dffffffeg34/e6ffff7ffffff6",
  "g11/7ffff77fffefffffee7fffffffffeeffffff7g16/7ffffff2g13/3fffef3ff6ffffffffeffeefbffef",
  "ffffe7g11/7ffff7ffffffbfffffffefffbf7ff7g23/7afaff7g14/effffffffdg11/dg14/effdffffffaf",
  "fffdg18/afeg11/bffdg12/afafff6g17/efffcg11/cf6ffff6fffffe6g11/6fffe6ffffefffffe4g23/4g",
  "18/6ffffeff7fffff7g19/eeg23/67ffff7efffefff7fefff7g17/7ff6g36/bfffeeffffffbfaffeg20/6f",
  "e2ffffffff2fefbf2fe27f7fffffefeg25/bfaffbdffffcfffff5g11/4g12/6f7ffc7ffff6ffffffcf5ffc",
  "6ffff6ffffffff7ff66f7fffdf5ff5ffffffff5g15/effff79fffffffdff5ff6fff9ffff5g23/7ffffff8f",
  "8fefbffffdffafef9f0fe9ff6fffcf4ff7ffffffff8ffbg11/5ffaff3g240/1ffff5g24/dfffdffffff9ff",
  "ffff7fdfffbf9ffd7fffdg13/7fffff9f7ffdffffffff9ff9g11/dbfbff3fffff5fffff9ff5fffff5ff5g1",
  "4/5g25/d7ff7fdfffdfd9ffdfffffffdfffffffff5ff3g11/5fffff7fffffcffffeg11/dcg10/ccg11/6ff",
  "fff5ffffecffffccffffefffffc8g10/ccg23/4ffffffdffffc5f7ff5ffffffcfffdcffffffffdfcc6f5ff",
  "d7ffff76fdff5cf5fe47fffd55fffcfdffffdffdfffcf5fcfffffff6f7ff4g11/4efffff5fffff5f5ff4ff",
  "7fffcf5ff5ffffffdfdffd6f5ff4fffff7ffffff6fdfff6fffff4f7fffffdff66f5g15/6f5ff4g18/effff",
  "fffdff5ff4fffcf3ff5ffffffdf8fff7f0ff1g12/df4fff6ffff56f2fffff6ff7ffffffff6ff7ffffff7ff",
  "ffbg12/efbffffffff6fffff1g11/4g14/6ff4g14/7ffffffffcffefffff6g14/6ffffffff7g14/7ffeg11",
  "/3ff4ff8fffff5fd5g23/6fffff5ff2ffcffffd6g10/dcffffffff5fd5ffffffff8g20/7ffffff7f1ffcg1",
  "8/9f9fefefbffcffffff6ffffd1ffffd7fffff6fffef9f9fee8fdfffaf7feeg48/afffc4ffffffdfffdcg1",
  "8/9ffff1ffffd58fffdf9ffff02g17/6ffff0g12/effff7"]

/-- Packed bitset 52 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask52 : Nat := sunMask% [
  "fffffdffffefffffffff7ff7g17/3ffffffffeff7ffeg17/5fcfffcfffff4fcfffffffff4ff1g14/affbg1",
  "25/effffffffeg17/effffffffdfffffeffffffffdg44/cg36/efdffeg12/ef8ffdg12/7g43/0ffcg12/ag",
  "145/dffdg40/efffffffff4fedff4g17/0ff9g11/dffaffbg143/5g29/7g10/e6g10/e6g23/4g17/7g120/",
  "bg10/bffffffbffffeg11/eg18/eg19/effcefeg39/eg35/6g11/6g11/7g15/ee7fffffffffefffffff7g4",
  "3/7ff6ffffffffeg14/eg38/7ff7g26/ag17/effffffffdg26/effdffffffeffffdg20/eg11/bffdg12/af",
  "efffeg17/eg15/efeffff7fffffeeg11/effff6g10/e4g23/4g18/7ffffeff7fffff7g20/eg23/67ffff7f",
  "fffffff7fffff7g17/7ffeg36/bffffeffffffbfaffeg20/6fe6g14/7ff67f7g33/bfaffbg11/7g11/7g18",
  "/7ffff7ffffffcf5fff6g13/7ff76fffffdf5ff7ffffffff5g15/effff79g10/7ff6fff9ffff5g23/7ffff",
  "ffcfcfeffffffdffffffff4fefff6fffcf4ff7ffffffff8ffbg14/aff3g240/dffffdg35/dg14/dffdg24/",
  "dg28/dg11/5fffffbff5fffff7ff5g14/dg35/dfdfffdg17/7g14/dfffff7fffffcg17/dg10/eeg11/efff",
  "ff5ffffecffffccg11/eg10/ccg23/dg12/7f7fffffffffcg15/ef6f5fff7fffff6fffffcf5feg25/cf5fc",
  "fffffffff7g15/efffff5fffff7f7ff7ffffffdf5ff5g14/5ff5fffff7ffffff6fdfff6g16/66g17/6f5g2",
  "1/eg13/4fffef7g11/afffff0ff9g12/df4ffffffffdffffffff6g11/6g14/bg12/eg10/6fffff3g11/4g1",
  "7/5g23/cg23/6g41/7ff9fffff5ff5g29/5ff7ffdg16/ddffffffff5fd5ffffffffbg20/7g30/bfbfefffb",
  "ffdffffffeffffdg22/eeefdfffefffeeg84/dffff5ffffd5g11/56g17/6ffff0g12/effff7"]

/-- Packed bitset 53 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask53 : Nat := sunMask% [
  "g11/bffffffff7ff7g17/7g32/7ff9ffdfffff4g11/4ff1g14/ag134/dffeg23/eg17/eg77/5fffffdg17/",
  "eg11/cg15/bf2g11/7g17/0ffcg12/bg130/dg14/dffdg50/dffdff5g17/1ff9g11/dffbffbfffff4fffff",
  "fff7ffffffff7g14/effdffffffffcff5g11/5ffag20/5ffffffff4ff0g11/dfffff7g18/dfffd5g29/5g1",
  "0/d79fffffffffe6g41/7g305/7g22/eg31/bg13/7fffff7ff7g23/eg36/bf7ff7g24/bfag17/eg35/effd",
  "g11/dg18/bfeg11/bffdg12/bfag44/7fffffeg17/6g11/cg23/4g23/effffffff7g44/7fffff7ffffefff",
  "7fefff7g20/6g138/dffffdg17/5g17/dfffff7ffffffdffffdg17/7g11/7g29/79fffffffdffdff6fff9f",
  "fff5g23/7ffffffdfcg11/afffff0g11/4ff7g23/dffaff3g240/dg29/dfffdffffffdg14/dffdffffdg21",
  "/7g11/dffdg17/7fffff5fffff9ff5g23/7g25/dfff7g11/dfffffffdfffffffff5g14/dfffff7g23/dg11",
  "/dg17/5ffffefffffccffffefffffe8g10/ccg30/dfffffdffffdffffffdfffddffffffffdfddff7ffdfff",
  "ff7fffff7g23/dffdfffffffdfffffffff7ff5g11/dffffffdfffffdf5ffcffffffdfdffdffffffdfdffdf",
  "f7ffffffff7ffffffffdfffffffffdf7fffffdff6g20/5ff5g29/dg11/5g17/5g12/dg10/7g11/7g11/7g3",
  "5/6fffff9g11/5g14/6ff5g14/7ffffffffcffefffff6g23/7g17/eg11/3ffcffcfffff5fd5g23/7fffff5",
  "ff6ffdg17/cffffffff5fd5ffffffff8g29/9g21/bf9g21/dg19/9fffffdfffffffeg90/7fffff7bg10/3g",
  "23/2g18/"]

/-- Packed bitset 54 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask54 : Nat := sunMask% [
  "g20/7g29/eg23/7fffffdfffff4g11/cg17/ag137/eg17/cffffffffcg14/cg83/dffeg14/ag11/cg15/bf",
  "2g29/8ffcg12/bg130/dg14/dffdg44/bfffff1ff9ff5g17/9ff9g11/dffbffbg14/3ffffffff7g14/affd",
  "ffffffffcffffffffdfffff5ffag20/5ffffffffcff0g11/dffeff7g14/6fffff7ff5g29/7g10/c6ff7fff",
  "ff7fe6g20/eff4g14/eff7g120/bfffffbffffbg11/effffffdffffcfffffag24/9fffffffaff8g35/dg76",
  "/efffffeg11/eg51/7ff6ffffffffeg14/eg38/7ff7g26/ag17/effffffffdg11/dg14/eg14/dg20/eg11/",
  "bffdg12/bfeg44/6fffffeg16/e6g10/ecg23/6g23/eff7fffff7g19/eeg23/7fffff7ffffefff7fefff7g",
  "20/eg41/effffffbffffeg20/6fe6g10/efffbfebg36/bfaffbfffffcg17/4g17/cfffff6ffffffdffffcf",
  "ffffeg11/6ffffffdffff5g29/7dg13/6ffffffff5g23/7ffffffdfcfeffffffdffefffff6fefffffffdf5",
  "ff7ffffffffcg17/eff7g240/dffff5g24/dg10/dffffffffdfffffdffdg24/df7g32/7fffff5fffffbff5",
  "fffff7g17/7g25/dfff7fffffdfd9ffdfffffffdg24/dfffff7fffffdg17/cg10/ecg11/efffffdffffeef",
  "fffccg11/ag10/ccg23/cffffffdg22/cffffffffdfdcff7ffdfffff7fffff7g23/dffdfffdf5fdg12/eg1",
  "1/cg14/7g11/5ff5ffffffdffffdff7ff4fffff7ffffffffdfffffffffdf7fffffdff6g20/dffcg32/4fff",
  "ff7ffdffffffdfffffff2ff1g12/df4ffffffff7ff6fffff6ff7ffffffff7ff7g35/6fffffbg11/4g14/6f",
  "f4g23/cffefffff6g41/eg11/bfffff9fffff5ff5g23/7fffff5ff7ffdffffd7g10/ddffffffffdfddffff",
  "ffff9g29/bg21/bfbfefffbg35/bfeeffffffbfffeeg60/dfffdg24/5ffffdfbg10/0g23/0g18/"]

/-- Packed bitset 55 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask55 : Nat := sunMask% [
  "g11/bffffffff7g20/7g14/ag19/e1ffcfffff4fcfffffffff0ff1g14/affbg125/effdffdffeg23/cffdg",
  "14/dg77/1fffff9g17/dffdffffffffdffdbfbg15/bf7fffff7g17/1ffdg12/bg130/dg14/9g38/bg14/ef",
  "edff4g17/0ff9g11/dffaffbg138/dg34/7ffffffefffe6g10/e6g18/effffcg258/eg35/eg51/eg31/ag1",
  "3/3fffef3g26/eg32/eg33/afag17/eg35/effdffffffeffffdg20/eg11/bffdg12/afafffeg17/eg17/ef",
  "fff7fffffeeg11/effff6g11/dg23/4g23/eff7fffff7g44/7fffff7ffffffff7fefff7g20/6g36/bg13/b",
  "g23/efe3g12/bf6fefff7g33/bfaffbfffffdg30/effffdfffff7ffffffcffffdeg28/7g24/efffff9ffff",
  "fffdffdff6fff9g28/7ffffff8f8ffffffffdffffff9f6fffffffffef4ff7ffffffff8ffbg11/dffaff3g2",
  "40/9g40/dg14/9ffdffffdg19/bffffdffffffff9ff9g12/bfbffbfffff5fffff9ff5fffff7g17/5g25/d7",
  "g14/dfffffffdfffffffff7ffbg11/dfffff7fffffeg16/dg24/efffff5ffffefffffccg11/ag10/ccg30/",
  "dfffffdg11/cfffdg15/5fffffffffeg23/dg11/efffcfffffffff7g15/efffffdfffffdf5ffdffffffdf5",
  "g17/5ff5fffff7ffffffffdg20/6ffdg17/5ff4g18/eg10/dffffffcg22/dg12/dfffffeg40/bg12/eg10/",
  "6fffff9g26/6ff5g14/7ffffffffcffffffff6g14/6ffffffff7g17/eg11/3ffdff9fffff5fdg24/7fffff",
  "5ff3ffdg17/dffffffff5fdfffffffffbg20/7ffffffff1g21/bfbg15/efffff9g17/9fffefffffffef7fe",
  "g49/ag35/bffff1ffffd5ffffffbffff1g23/0g12/effff7"]

/-- Packed bitset 56 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask56 : Nat := sunMask% [
  "ffff5fffff7fffffffff7g11/cfffffdg11/efffffeg17/5f5fffdfdfff4fdfffffffff6g17/eg128/efff",
  "fefffcg17/cfcffffffcffffeeffffffffcfefffffcfffffffffdfddg22/ecg24/7g11/dfdffeg14/cffcb",
  "fffff7fcffc5fdffdffffff3f6g29/6ffcg12/3g129/7bg17/8ffffffffefeeg14/efffffff7fffffefff6",
  "fffff4f6cff5feg15/6f69g11/cffeffbg14/7ffffffff7g14/effbffffffffefffffff7fffff77ffeffff",
  "f6f66ffffefffff76ffffffff6f72g11/7ffeff7g10/efff6ffffffff5g14/6ff4ffff6fffeff6g10/4fff",
  "7fffff7f66g20/ef64g11/7ffeff77fffff3fffffbg17/bg19/efffff6fefffff7f7fffffffef7g11/eg31",
  "/bffffbbffffbffffffbffffag11/efffffabg10/efffffeffffffbfefffffeffebg17/bg23/7g13/eg21/",
  "7feffe7fff6e7feffe7fef6fffff7f7fffffffefee7fffffffefeeffffff7fff7g12/effeg23/7ff4fffff",
  "fffeffffffff4g11/dg32/7ff5ffffffff7ff5g11/7ffeg17/effffffffdffffffffefffffffffbfffffff",
  "eg14/dg20/efffffffffbg16/dbfefffffff5fff7ff7ff5fffff5g13/cfff7g11/dff5g10/67g11/5ff5fe",
  "fffdf47ffffffff7f7dg18/7fff7e7f7g21/bffffefffffag17/6fffffe7f7fffff7f7fbf7g15/bffffag2",
  "4/3f7fe7ffffffbffffag11/e7ffff3g14/6fe6g14/7ff6ffffcfff7fd7g24/3ffffbfffffefffff7df5ff",
  "ffffffeg18/7ffff67fdff65f5ffffffff6ffffffff7ff65fffffdf5ff7ffffffff7g15/7ffff7dfffdcff",
  "ffffdfefffdffffdg23/effffffdfcfefffffcdffefffffefefffffefdfdfdfffffffffefecg14/efff3ff",
  "f73bfffebg20/efef7f6ff23ffff7ffffff7fff66g14/6f67g10/efffffff7f6ff3g138/5fff75ffffffdf",
  "dg15/dfffff7ffff5ffffff7fdfffdfdffdffff7g13/7fffffdf7f75g23/dffffffdfff51fffffbff5fff5",
  "f5ff1g12/7f5g15/5fff7fffffff7f7fffffdfdd7f5fdg13/7f7f7g12/57g10/cg17/9g10/ecg10/e6ffff",
  "f4ffffecffffccg11/eg10/ccg10/eg12/cffffffdfffdc7f7g14/effffffffdfcc7f5ff57ffff77ffff6d",
  "fdfecffffff7g10/cffffefdf5f4g11/eeg11/c7ffff7dfffffff7ff7ffffffdf5ff5ffffffdfffffff5ff",
  "4bffff7g20/7ffffffff69fffffdf5ff5g35/bfffff7df4fffff7fffffffffdfcffdff6ff1g12/df4fffff",
  "fff7ff6fffff6ff7ffffffff6ff7ffffffff7ffbg18/7ffff27ffff7bfffff1ffff0ffffff9fffff7ffff0",
  "bfffff7fffffdg11/3g11/bg10/6ffffff3g16/7g11/d7ffff7ffdfff5f5ff5g29/5ff7ffdffffd73fffff",
  "ffffd53fffffff5fd5g11/dg17/7ffffff7f7ff3g18/bfffeefffffbffffff7ffff6g10/777fffffffff76",
  "bfffefff7fe6ffffffbfffeg13/7ffff7g12/9g17/9fffdg19/dffff5ffff55bfffffffffc43fffefdfffc",
  "cffffff3ffff4g12/7ffff3"]

/-- Packed bitset 57 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask57 : Nat := sunMask% [
  "g82/dfffffdg185/effffffcffffeg11/eg41/eeg24/7g34/cbfffff7ffffcfffffdffffff7g34/eg12/3g",
  "189/eg17/eg17/eg149/eg12/5g22/effffff6g10/eg35/e6g11/7fffff77fffff7fffffbg17/bg35/7g53",
  "/bffffbbffffbffffffbffffeg11/efffffbbg53/bg23/7g45/ef7ffffe7fffefffffff7g21/eeffffff7g",
  "46/eg17/4g11/dg35/5g11/7g60/bg71/bg58/dg10/e7g16/eg42/eg24/bffffefffffag23/eg30/bffffa",
  "g24/3fffe7g23/efffff3g16/e6g54/3ffffbfffffefffff7dg10/eg23/77ffff65g23/5fffffdg29/7fff",
  "f7g120/7ffff3ffffebg29/27g11/7fffe6g28/eg12/3g138/7g11/dg28/5g12/dffffdg24/dffff5g35/3",
  "fffffbffffff5ffff1g30/5g11/7g11/7fffdg13/7g17/7g28/9g10/eg11/e6fffffdfffffdffffccg22/c",
  "cg10/eg162/5g17/cbffff7g41/5g42/dg41/dg65/7ffff27ffff7bfffff1ffff2g17/4g12/dg11/7g22/7",
  "ffffff7g76/7g11/7g60/7ffff3g18/bfffeffffffbffffff7ffff7g11/77g15/efffffeeffffffbfffeg1",
  "3/7ffff7g12/9g17/bg23/dffff5ffffd5g16/efdfffdcffffff3ffff6g12/7ffff3"]

/-- Packed bitset 58 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask58 : Nat := sunMask% [
  "g20/7g29/efffffeg17/7fffffdfffffcg11/eg17/eg137/eg17/cffffffffcg14/cg17/dffdg48/7g13/d",
  "g17/efffffffff7fcfff7g11/7f6g29/effcg12/bg148/cffffffffefeeg14/eg13/efff6fffff4fedff5f",
  "eg15/eff9g11/cffeffbg23/7g14/effbffffffffeg14/7ffeg20/7ffffffffeff2g14/eg13/eg12/5g29/",
  "7g10/cg11/e6g23/4g74/6fffffffff7fffffffeg45/bfffffbffffbg11/eg11/efffffag26/efffffeffe",
  "g78/7ffffeffffff7g17/7fffffffffee7fffffffffeeffffff7g46/effffffffeffffffff6g47/7g11/7g",
  "14/eg17/eg35/eg35/eg27/bfefffffffdg48/dg10/e7g11/5ffffeg37/7ffffeff7g50/6ffffff7f7ffff",
  "f7fffff7g20/eg24/3f7fe7g11/eg11/eg20/6fe6g54/bffffbfffffeg17/eg23/6ffffff5g10/6g11/67f",
  "ffffdffff7g30/dfffdfffffffffeffffffffdg30/dfcfefffffddffefffffefefffffefffdg29/eg243/7",
  "ffff7g24/dg10/dffffff7fdfffdfdffdg18/7fffffdffff7g23/dffffffdfffd5fffffbffdfffff7g15/7",
  "f7g15/dg11/7f7fffffdfddffffdg13/7g16/dg11/dg17/dg10/ecg11/efffffdffffeeffffccg11/eg10/",
  "ccg23/cg10/dg18/effffffffdfdc7f7ffd7ffff77ffff7dfdffcffffff7g10/cffffffdfdfdg12/eg11/c",
  "g14/7ff7ffffffff5ff5ffffffdfffffff7ff4fffff7g20/7ffffffff6ffffffdfdff5g41/7ffcfffff7ff",
  "fffffffdfcfffff6ff1g12/df4ffffffff7ff6fffff6ff7ffffffffeff7g30/7ffff6fffff7g11/4ffffff",
  "9fffff7ffff0g12/dg11/7g22/6ffffff7g28/dfffff7ffdfffff5ff5g29/5ff7ffdffffd7g10/d5ffffff",
  "ffdfddg11/dg24/7f7ff7g18/bfffeg13/7ffff7g11/7g11/6ffffefffffeeg60/dfffdg19/dffff5ffffd",
  "g12/47fffefdfffccffffff7ffff4g18/"]

/-- Packed bitset 59 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask59 : Nat := sunMask% [
  "g281/cg59/eg24/7g35/bfffff7fffff7g11/7g34/eg12/bg159/eg29/eg11/efffffeg78/bg34/eeg23/e",
  "g28/eg12/5g17/4g11/7g10/cg11/eeg23/6g30/bg17/bg35/7g21/eg31/bffffbbffffbg11/eg11/effff",
  "fag17/eg17/ebg41/7g40/efffffe7fffff7fffefffffff7g11/7fffffffffeeffffff7g46/eg17/4g11/d",
  "g35/5g11/7g60/bg71/bg58/dg10/e7g11/5ffffefffffcg31/7ffffeg35/eg59/eg24/3fffe7g23/eg22/",
  "e6g29/7g24/bffffbfffffefffff7dg10/eg23/67ffff7dg10/6g11/65fffffdg165/ebg29/2g12/7fffeg",
  "17/e7g23/7g138/7ffff7ffffffdg28/5ffffff7fffffdffffdg18/7fffffdffff7g35/3fffffbg42/dg11",
  "/7g10/dffffdg13/7g46/9g10/eg12/6fffffdg10/ccg11/eg10/ccg23/eg29/eg11/efffff77ffff77fff",
  "f7fffffeffffff7g10/eg23/eg11/eg17/7g11/5g17/cfffff7g29/6g11/5g42/dg41/dg65/7ffff37ffff",
  "7bg10/3g17/1ffffff7fffffdg11/7g11/bg10/7ffffff7g29/7ffff7g11/7g29/7g11/7g11/73g47/7fff",
  "f3g18/bfffeffffffbffffff7ffff7g11/7g11/6bfffefffffeeg42/9g17/bg23/dffff5ffffdg12/43fff",
  "efdfffdcffffff7ffff6g17/b"]

/-- Packed bitset 60 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask60 : Nat := sunMask% [
  "g50/eg23/dfffffdfffffcg11/eg17/eg137/cg19/effffffcg16/eg15/dfddg23/eg24/7g13/dg17/cffc",
  "g12/7fdffdffffff3feg29/effeg12/bg148/cg26/eg13/efffeffffffffdffdfeg15/eg14/dffeffbg130",
  "/eg12/5g29/6g10/eg11/e6g23/6g17/7g30/bg19/eg15/7fffffffeg45/bg10/bffffffbffffeg11/efff",
  "ffbg24/bfefffffeffebg55/eg21/7feffffffffeffeffe7fffefffffff7fffffffefeeffffffffefeffff",
  "fff7g19/eg26/6g17/eg47/7g26/eg17/effffffffdg26/eg35/eg27/bfefffffffdg48/dg10/e7g11/5ff",
  "ffeg42/eg24/bffffeg23/effffff7g34/eg24/3fffe7g46/e6g17/6g36/bffffbfffffefffff7ffdfffff",
  "fffeg23/67fdfff5fdffffffff6g11/67fffffdfdg32/7dfffddffffffffefffdffffdg23/effffffdfdfe",
  "fffffcdffefffffefefffffefdfdg11/effeg14/efff7ffff7ffffebg22/efffeff27ffff7ffffff7fffe6",
  "g14/efe7g18/7feff3g138/dffffdffffffffdg26/dg14/dffdg24/dffffdg23/dffffffdfffd5fffffbff",
  "dfff5ffff5g12/7fdg15/dg11/7fffffffffddffdfdg13/7g28/cg17/dg10/eeg11/6fffff4ffffecffffc",
  "cg11/eg10/ccg23/dg137/7ffffffdfdff5g14/dff4fffff7g29/6ffffffdfdff5g44/cg23/eg15/dfdg11",
  "/efffffeg11/eg38/6fffff7ffffff9ffff6g17/0g12/dg11/bg11/bg10/6g41/7g11/7g29/7g35/7g29/7",
  "g11/bg18/bfffeffffffbg35/ebfffefffffeeg84/dffff5ffffd5bg10/43fffefdfffdcffffff7ffff6g1",
  "7/7"]

/-- Packed bitset 61 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask61 : Nat := sunMask% [
  "fffff5ffff67fffdf7ff6f6g15/8bf1ffffffff2bf3ffaff3fff9f5ffffffff4bffffcdffff4fcffffffff",
  "f0ff1ffffffffefe7ffaffbg125/effffffffdg17/efeeffdffdffffccfffffcg35/dffffffffdfdcg10/d",
  "dffefff4ffff4ffffffff0df7cf8fffffffff3f2ff6ffffffdffdf5ffffff1f9ff5fffdf4ffffff1f5dfff",
  "fffffdfcffcfffdf7ff0ff4g12/affff7g125/8ffbfefff4fffffcfcg22/54cff23f8fffffafffd4ffffff",
  "fff4df8g14/5559ff0fcaffffffff45ccffaffbg135/3ff5g26/56f2ff3f2ffffff0ff966ffffff6ffff6g",
  "15/1734fffe4fffffffff5f5g126/8ffff8fffffbffcdffaf8g14/eg14/9bf8affffb8g11/cfc9f8dfddg1",
  "0/ddfd9g13/cfffefffffeg13/23fbg12/3f2bf66faff3ffffeeff33fb6fef663ffb66fffffffffbf6ffff",
  "ffff6f6ffffbf73fbff3ffffffff6777efefff2ffff7ffbff7ffffffff2fffffffff7f6fffeffbfffffff7",
  "3f73g26/7f77ffef6ff7ff73g16/67f7afaff7fffff3afbfffff6fffff3fffffffffbf2ff7effff3dffff5",
  "cf2ff1ffffff8ffffdffffffdf7fffff7fffff6fffff7ff19f3ff1ffffffff6fffafafffcg16/7cfff4g11",
  "/efeffff7dfffdecg11/cffff4ffffffdffff4dg15/dfcfffd4g17/7fffffaffffffff67f7g12/bfabee7f",
  "f7f7ffffff3ff3ffffffff2ffb66ffffffafebffff67g10/7f7fff6fe2g12/bfaff7bffbfag12/3fff7fff",
  "ffffbf2b6f7f3ff3g14/af62g12/3f6bf27f7fffffefefff7b73g14/efefbfaffbfffdff6f7ff7ff5df7ff",
  "dfffffffff7f7ff76f7ff75ffdf76fffff4f5ff74ffdf7ffffffff7fff7fffffcf7ff7fffdff4ffff7g12/",
  "efffff1ff9f17fff77ff67f71fff5g19/7ffdf61f17fb9f8fef1ffd55ffffff1f4bff7f6fffdf4ff6fffff",
  "fff0fc0ffffffff4d44bfaff36ffff7ffffeffff7f7g14/7f677ff7f77fff77efffff6f7f66fffffefffff",
  "fef7fffffffffefff66ffff7f6f7ff6g26/7fefff5fffff4fcfffffffff6befff7fffffffefffebg22/dbf",
  "fffcfffff7fdfff7fdfff7g11/6fefffefff9ff9g10/99fbcfdg11/bbfffffbf9fffdefcffbffaf9ff9dff",
  "dg16/ddffcfffedffffff9f9fe9ffffffffddedffffff1ff9f1fffffbff11fb1f7f5g13/7f93ff5ff55fff",
  "b7ffffff711ff955ffffff9fd9fb7f5g11/51f13f3ff3ffffffffdfddfffff7fff9fcffff6fff37f3ffffd",
  "g10/beeg10/44ff3ff0ff5ff4fffbccffffffff7ffaffddffffffccff51f1ff5fcfffffffffdddeg12/6f7",
  "ffffff5ffcfffdg11/ef6f57ff5ff54f4f57ffcf5f6g13/dfffffdg17/6f7g11/555fefffff4ff9ff6f7ff",
  "7ffffff1f0fffffffff7f3ff7ff03f5dffff5ffffff0f8fff4ff9ffffffff6feff67ff5g10/d5f70f0ff4g",
  "18/6ffbfbfffffffff9fbg12/7fffff7ffff9g12/5fffff4ff9fdffffff6fffff7g14/df97ffffbfffffff",
  "ffdffeg10/2fffff3fff9fbg15/bfffff7f1g23/cfffffffffbfffff7fffffff6fff5fdg15/5f7g14/3ff7",
  "ffb7f7ff5f5g22/5f5fffff5ff1f7dg15/dfdfff7ffff5f55ff5d5dffbfd5fffffffff55fffbff7ffffffa",
  "fbfebg18/bfbfeeg12/cfdffc8f9ff8cff9ecffffffcfd9f8ffffffefffeefffbfb8f9g21/6ffff4g11/7f",
  "fff4fffffff7fff7fffffff7fff4f6ffff4effff57fff55ffffff7ffff57g15/dd6ffff4g12/effff7"]

/-- Packed bitset 62 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask62 : Nat := sunMask% [
  "fffff5ffff7ffffff7g20/aff3ffffffffaff3ffbff3fffff5ffffffffcg11/cg11/aff3g10/efffaffbg1",
  "25/eg40/effffffcg35/dg22/dg21/8fffcfcg21/dffffdffffffff9ffdfffffcg32/affeg12/ag130/bff",
  "ffffffdfffffdg25/6cffbff8fffffaffff6fffffffffdffbg17/bffbg17/bffbg138/dg29/effff3g11/7",
  "g11/7g17/3effff7g258/eg13/ag21/7faff3ffffeeffbffb6fff66g17/eg10/6fffffff3fbff3g14/efff",
  "ag19/ag27/bg29/7fffffefeg27/afag17/eg26/3fffff5ffaffbg32/effffffff1bfbff3g12/afafffeg1",
  "6/7ffff7g18/7g18/effff7g11/7g41/7g120/bffffbg12/3fff7g13/7fbff3g32/eff37g15/73g16/efbf",
  "bffbg11/7ffdff7ffdg20/7dfffffefffffcfdfffeffff7g18/dffff7ffffffeg17/eg15/7fffefffffffd",
  "g27/bfffffdfefffff5fffffffffcfffffefffffcg11/afeg11/5fffefff7ffff7g30/7ffff77fff77efff",
  "ff6fff66g24/efff66ffffff6ffff6g32/dfffffcfcg23/efffeg29/cfffffffdfffffdg17/efffefff9g1",
  "3/9g39/af9g27/cg11/bfbg32/bff9fff1g17/7fbfff5fff7g11/79bfff5fffffffffdffbg14/dff13fbff",
  "3g17/7fffffcffff7fffbff7ffffdg23/44fffff0ffdffcffffccg11/ag10/ccffdff1ffffeg139/6fffff",
  "6ffff7ffffff3fbg17/bff7g12/2fbfffeg16/67g16/72fbg75/5g23/7g17/7g17/eg10/6fffff7g53/cg2",
  "3/7fffffdg35/7ffbfffffff7g33/bf7g30/7ffff7fffbff7g10/7fffbff7g137/7ffff6g23/6fffffffef",
  "fff5ffff77g11/5g17/dfffff6g12/effff7"]

/-- Packed bitset 63 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask63 : Nat := sunMask% [
  "fffff5ffff67ffffffff7f7g15/aff3g14/aff3g20/cfffff4fcfffffffff0ff1g11/7ffaffbg125/eg32/",
  "dffdffffecg50/dfdcg32/1fffff9g26/5ffffffbf9ff5fffff7ffffffbg22/7ff1ff5g12/bffff7g125/d",
  "g14/dg25/edfffffdfffffbg17/dg20/1ffbg11/dffaffbg138/dg29/effff6ffffffcffff6ffffffeffff",
  "6g17/7cffffcg11/5g246/eg35/effff7g22/77g22/eg24/7efffffag19/3g15/eg10/7g65/7afafffffff",
  "ffbfbfffffeg32/dffefffffffffbffffdg20/effffffffdffbffdg12/afafffcg17/cg22/7fffffeeg11/",
  "effff6ffffffdffff5g18/dffff4g17/7fffffeffffffff7g45/efff76ffffffefffffff7g13/7fffffe6g",
  "17/7g18/bg37/afe3g12/bffff7ff7fffffefeg25/bfag11/7g11/dg15/ef7fffdffff7ffffffcf5ff7eg2",
  "3/df7ff7ffffffdg17/efffff9fffffffff7fff6fff9fff7g24/7ffdfff9f8feffffffdffffff9fffffff6",
  "fffdf4ff7ffffffff0fe7g11/5ffaff7g240/9g13/9g26/9g12/bf9ffddg23/dffffdffffffdf9ff9g11/d",
  "g11/5fffffbff5fffff7f7g15/dfffffff5g17/55g14/5g14/5ff7ff3g11/dfffff7fffffeffff6g11/dg2",
  "3/66fffff5g10/ccg11/ag10/ccfffff5g32/7g29/5fffdfffcfefdfffcf5f6g13/dfffffdg17/ef7g15/e",
  "fffffdfffffff7ff7ffffffff7g17/5ff5dffff5ffffffefdfffcg11/effff6g18/cf5ff4g18/eg40/9g12",
  "/dfffffdffffdffffffeg22/dfffffbg12/eg10/6fffff3g29/dg23/cg23/6fffffdg17/7g14/3ff7ffbff",
  "fff5f5g24/5ffffffff1ffdg17/dffffffff5f5fffff5fffbfdg15/bff7g240/"]

/-- Packed bitset 64 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask64 : Nat := sunMask% [
  "fffff5ffff6fffffffff7f7g15/aff3ffffffffeff7ffaff3g14/5fffffcfffff4fcfffffffff6ff3g11/7",
  "ffaffbg125/eg26/efeffffffdffffeg87/1fffcf9fffffffffbf3fffffffffdg11/5f9ffdg38/2ffeg12/",
  "ag130/bg40/ecg11/affffefffffffff5ffdg20/2feag11/dffaffbg173/6g10/e6g11/6g22/e6g11/7g12",
  "6/9ffffbfffffbffffffafbg14/eg17/eaffffbbg13/effcg42/eg34/e6fffffffffeeg29/eg10/effffff",
  "f7g23/2g10/7ffffffff3g11/6fffeg11/7g35/ef6ff7g23/7afag17/eg17/eg14/dffeffdg32/eg11/bg1",
  "5/afafffeg21/5g11/efeffff7ffffdfeg11/effff7g11/5g41/7fffffeg29/eg24/effffeg35/eg36/bg1",
  "3/2g23/efe2g14/6ff67f7fffffefeg25/bfbffbffffffff7ff7ff5fffffdg17/7ff75ffff7ffffff4f5ff",
  "f6ffff7g12/7fffffdf7fffffffffeg17/eg19/eg32/effffffff8feffffffdffffffffcfffffefffffcff",
  "effffffffafeag11/dffaffbg240/9g13/9g26/9g12/bf9ff9g24/dffffdffffffffbffbg11/dffffffdff",
  "ff1fffffbff5fff5g17/7fdfff5fff7g27/dfffffdg15/7f7ff3g17/7fffffcffff6g11/dg11/eeg10/44f",
  "ffff4fffffcffffccg11/eg10/ccg36/7f7fffffffffcfffdg11/ef6f5fff5fffcfefdfffcf5f6g19/dg17",
  "/6f7g15/efffff5fffff7f7ff7ffffff5f5g11/7ff7ff5ff5dffff5ffffff6fdfff6g16/67g17/6f7g21/e",
  "g53/dfffff6g17/7g17/7g17/eg10/2fffff3g29/1g23/cg23/7g23/7g17/7ffbfffff7g32/7ff3g32/7ff",
  "ffffffbg20/7g30/bfbfeeg12/efdffc8f9ffcg17/effffffefffeeffffffefbg63/7fff5g12/5ffff77g1",
  "1/5g18/6ffff6g12/effff7"]

/-- Packed bitset 65 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask65 : Nat := sunMask% [
  "fffff5ffff67fffdf7ffef6g15/abf3g14/aff3fffbf5g14/edffffcg11/8ff9ffffffffefe7ffaffbg125",
  "/eg40/cffffffdg44/dfdg11/ddffffff5ffff5ffffffff9df7df9g21/dffdfdffffff9f9ffdfffff5ffff",
  "ff1g11/dfdffffffff7ff9ffdg12/bffff7g125/bffbfefffcfffffcfcg22/dcdff23f9fffffbffff4g28/",
  "57dff9fdbffffffffedfdffeffbg135/3ff5g26/5ff6ff3f2ffffff4ffbf6ffffff6ffff6g15/5f7cffffc",
  "fffffffff5f5g246/eg14/7fbg18/6ffff3ffffeefff7fbffffff3fff66g11/eg10/effffff7g15/7f7fff",
  "fff2g19/ag15/effbffffffff3f73g26/7f77g11/7g16/67ffafaffffffffbafbfffffefffffbg20/bdfff",
  "fdg38/effffffffdg14/efffafafffcg16/7cg22/7fffffecg11/cffff4ffffffdg23/effffeg17/7g120/",
  "bffbfbg12/3fff7g13/7f3ff3g14/af63g12/bffff77f7fffffefefffff77g16/efbfafffffffffef7ff7f",
  "fddf7ffdg21/dffdf7ffffffcf5fffcffff7g18/dg11/cg17/efffff1ff9fd7fff7fffeff7ffffdg19/7ff",
  "ff61f3fffbf8feffffff5ffffff5fffff7f6fffdfdffeffffffff8fccffffffff4f54bfag133/eg11/cg23",
  "/effffbg36/dg23/efffffff9ff9g10/99fbcfdg18/bfbfffdffcffbffaf9ffbdg19/ddffcg11/df9ffbff",
  "ffffffdfffffffff5g10/bffd7ff1fff5g13/7fd3ff5ff7fffff7ffffffff5ffb5fffffff9g20/7f7fffff",
  "bffffffffdffffffff7fff9feffff6fffb7f7ffffdg23/e6ff3ff5ffdff4ffffccg11/eg10/ccfff5f5g17",
  "/eg12/6f7g27/7f7fffdfffcfdfffffcf5f6g13/dfffffdg17/eg17/efffff7ffbff7f7ff7ffffff3fag17",
  "/2bf7g12/3fafff7ffbffffffff7ffff6g20/effeg18/eg14/9g20/7g17/dfffff7ffbffffffff6fffff7g",
  "14/dg17/dffeg10/6fffff7fff9g23/7fdg23/cg15/7g11/5fdg15/7f7g14/3ff7ffb7ffffff5g22/dfdff",
  "ffffff1f7dg17/dfff7ffffffdffffd7fffbfdg10/5dfffbff7g240/"]

/-- Packed bitset 66 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask66 : Nat := sunMask% [
  "9f3f1155fc441088f0540e44ffffff98888832aa22ffffff544eff1f88f2180f2g13/744cf5191bf95dfdf",
  "5ffffff1cfe60f02f0a722b232fff321fff1f01fff0g12/80ff8233ff3302ffc4ccfffc4fff00g12/08ff0",
  "9ffffff99ff1d3fff33fffffffcffbff8ff8822ff236f2ea306320124f3f1042245ffffffa48201f622230",
  "6f2d14446f50f0af10c8f01ffffff2f2f2ffddfdd1d1f391ff3f1ffffff1df731f426013737337f7f77fd7",
  "5551991f1193175ffffffbd3ff1ffffff9bf1d1ffffff9f99d91b1f15ffffff9d1b195d55d55d577fd9f33",
  "1ffffff1d1731f935153f37338f8c8f88b88b8f88ff89a8cg13/aaaaabaafaebddceff8f88cba89f9bffff",
  "ff888a8bdcdcdf999f9b99fdbbffffff8c8eaff8bc8bafaaaf0f0f06007f0088cffc464f4fffffff8fff90",
  "222f620fffc0444ff40f0f81f81f00ffffff0f8f09feefee391f1b39ff31ffffff040f20f82f00326f23g1",
  "22/0c21ffffff4884f0591175ffffffc801206a2fa2caf8f86d46f64f08604a0f30ffffff6802295c44e45",
  "91f395dfd75ffffffcc0620fa3420eaaaefff1c82f23a26f298f0f01844fffffff45f4fff3623fff0c0f45",
  "7f6ff1882f8bf20fffffff01209f4d4c4fffffff9f131ffffffff9faafff400ff32272faff2ff33f26feff",
  "63f23f6ffffffaf23f22f23f2affbfaffffff2f2bf62ffff3ffffff2f23fbffeffe3f3ffb3ffbf3ffffff2",
  "f27f2ff27f22f63f38f8e88013281c082ff151b55ffffff800f4022ff6202f2c0f456fc4f4e440a0f00fff",
  "fff00220955ffc53913197df775ffffff140f20f1371122222f2f0cf8203088a28ffa2000cfffffffa410c",
  "82222aa66f4cc6f46fcffffff280f8fffffff7113997f45ccffffff79f1bdffffff64f6a8ff25882222ab8",
  "f8f988cbfa88c8ff8cd8fdcffffff8ccfc8efafaa8effc8ffffff8f8f889d9f99ffffffeeffefddcfcebff",
  "fbffdffb9ffffff9c8facfcaff8aeafab4f4cf4f4f4f454f4f646f5f4ffffffc444ff6676f6cefcfc444ff",
  "44f4cf44c4ff4ffffff5557ff7f66f65dd7fd5ff5f5ffffff546ef4ff64f4ffffff0fac04ffffff2080f02",
  "00044ffffffa0000073232222f2e24446f42f2a22080f00ffffffc89a8fdccdcc3b333bddf57fffffff040",
  "620ffffff2222232f2e2200f400ffffff0f0f44ffffff8000f0622f238af8ca444ff40f8a00888f98fffff",
  "fa2222f5645c41d13995df577ffffff040630f024002223678f0cf0f030f4a2a2f2g12/e644f4ffffffc2f",
  "0f2f446f48f08ff880ff0ffffff8002f9f644fc9f33f9g12/a626f2f025ffa223fb1f4df11070ff10c0f11",
  "044f5ffffffb262f332e2f332f2f35446ff3f48f118fff1ffffff3662fb5444f5195ffd99f9f9ffffffbcc",
  "ef9f26ff13262f30f8c1004310445ccf4c40044ffffff8644013f2a2226ffe24547f43f2f26g12/8c8a8f5",
  "c64c51d9f199dffbffffffffcaeb8f42400f622a7ffffffdcffcc98f8f89af8ccffffffdcfc88bafafebaf",
  "aeafefffe9ff98bf8ff88ffffff98fa89fcfccdddffddg12/9cffb8f9fc88bafefbff8da888f8ae8888fa8",
  "c88fcffffffaaaaaaaaeaafcefcedcceffcbf88a8888fa8ffffffa88aa9ffccec999bb9ddfdfdffffff8c8",
  "ea8f9bdb9baaaabffffff88ff8844c4f400414fffffff844000f26322fafacccccefc5f4c4459df3ffffff",
  "f104209ffffff19531919f135ffffff044620f8eff022e2231f0d060f35442f95f40f0f4dffffffaf23ae2",
  "f33260ff1c44f47ff0f8904g12/0f170d5f45c41f131d1ff1bdffffff0ff724ff2f042f23270fcc4845704",
  "0ffffff414f44ffffff8148c03373730ff0cf4566fc4f4c500b4f40ffffff0542c95544c4f9d3d919f971f",
  "fffff054660f964502362631f0e02113002ffffff160246ffffffb41002322a2332ffcff4fff61ff8021ff",
  "f22ffffff10020bdcccce993f1b19f933ffffff140622f024063f72238fad8889bc888fb8f88aa8dcfffff",
  "f88a888aaaaaa8bf8f8cfffff8fa8ca99bf99ffffffc8ea89dcedfe99bbdf99f9b9ffffff8dafb8fcac88a",
  "aefabaf0c00ffffff2f98f0280064ffffffe800086e666e2af0c06f46f42f3a222a0f00ffffff28f68ffcc",
  "cdcb9131939f139ffffff3c2ff4f936102a22238f9cc889b8a845d4ff45fc46ffffffa1900063b32203f0f",
  "0ffffff0f1a00091ff0ffffff899b89f554c43b333f5df575ffffff0d162fff34283f3f230f4c040430000",
  "880ff0f00f4ffffff8400022f22f28afac86446f40f6801080f04ffffff0022097444c45f57dd3bf333fff",
  "fff848620ffffff666667g120/"]

/-- Packed bitset 67 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask67 : Nat := sunMask% [
  "1f1d11547c441088f0100844ffffff988888322a22ffffff544eff1f08f0180f0g13/544cf5191bf95dfdf",
  "5ffffff14fe20f02f00322a232fff221fff1f00fff0g12/80ff0033ff3302ffc0ccfffc0fff00g12/00ff0",
  "9ffffff19ff193bff33fffffffcffbff8ff8822ff232f2e2304320104f2f1040245ffffff840201f622230",
  "6f2c14446f50f0af10c0f01ffffff2f2f2ffddfdd1d1f191ff3f1ffffff15f731f426013733337f7f77fd7",
  "5551991f1191155ffffff991ff1ffffff1bf1d1ffffff9f9999191f11ffffff1913195d55d55d575f19f13",
  "1ffffff1d1731f935113f33338f8c8f88b88b8f88fb8888cg13/aaaaabaafaebccceff8f888b888f8bffff",
  "ff888a8bdcccdf999f9b99f9bbffffff8c8eaff8ac8bafaaab0f0f00003f00888ff8444f4fffffff8fff00",
  "222f220fffc0444ff40f0f01f80f00ffffff0f0f09feefee191f1919ff31ffffff040f20f02f00222f23g1",
  "22/0c21ffffff4880f0591175ffffffc800206a2f22caf8e84c46f44f0820480f20ffffff4802295c44e45",
  "91f395df575ffffff4c0620f82420eaaaabff1c00f23222f090f0f01044fffffff45f4fff3223fff0c0f45",
  "6f4ff1800f81f00fffffff01209f454c4fffffff9f131ffffffff9fa8fff400ff32232f2ff2ff33f26feff",
  "62f23f6ffffffaf23f22f23f2affbfaffffff2f2bf22ffff3ffffff2f23fbffeffe3f3ffb3ff3f3ffffff2",
  "f27f2ff27f22f23f38f8e880032010082ff111355ffffff800f0022ff2202f2c0f446f44f4e44080f00fff",
  "fff00020954ffc51913195df775ffffff040f20f1371122222f2f0cf8203088208ff82000cfffffffa0008",
  "82222aa66f4cc6f46fcffffff280f8fffffff3113997f44ccffffff39f1b9ffffff24f6a8ff24882222ab8",
  "f8f888cbf888c8ff88c8fccffffff8c8f88afafaa8effc8ffffff8f8f889d9f99ffffffeeefefdccfcc9df",
  "f9ffdffb9ffffff8c8fa8fcaff8aeafab4f4cf4f4f4f444c4f444f4f4ffffffc444ff6666f6cefcfc444ff",
  "44f4cf44c4ff4ffffff5557ff7f66f65d57fd5df5f5ffffff4446f4ff64f4ffffff0f0c00ffffff0080f00",
  "00044ffffff80000022222222f2e24446f42f2a22080f00ffffff888a8fdccccc3b333b5df57fffffff040",
  "620ffffff2222232f2e2200f000ffffff0f0f44ffffff8000f0222f238af8c8444ff40f0800888f88fffff",
  "f22222f5444c41913195df575ffffff040630f024002222238f0cf0f030f0a2a2f2g12/c444f4ffffff82f",
  "0f0f446f48f08ff880ff0ffffff8002f9f444f49f13f9g12/a626f2f024ffa222f31f4cf11070ff10c0f11",
  "040f5ffffffb262f33262f332f2f35446ff1f48f118fff1ffffff3262fb5444f5195ff999f9f9ffffff9cc",
  "ef9f06ff13262f30f0c0004300044c4f4040044ffffff8400012f222226ffe24446f42f2f22g12/8c8a8f5",
  "444c51d1f199dffbffffffffc8eb8f42400f62223ffffffdcffcc98f8f898f8ccffffff98f888bafafabaf",
  "aeafefefe9ff889f8ff88ffffff98fa89fcfccdddffddg12/9cffb8f8fc88bafafbff8ca888f8a88888f88",
  "888ecffffffaaaaaaaaaaafcefcedcccefc8f88a8888fa8ffffff888aa9dfccec999bb9ddfdfdffffff8c8",
  "ea8f9bdb9aaaaabffffff88ff8844c4f400404fffffff804000f26222faf8c8cccefc4f4c44195f1ffffff",
  "f004209ffffff19531919f131ffffff044620f06ff02262230f0d040f31040f81f40f0f45ffffffaf23262",
  "f23260ff1c44f47ff0f0904g12/0f030d5f45c41f131d1ff135ffffff0ff724ff2f042f23270f4c4001704",
  "0ffffff014f44ffffff8140403373730ff0cf4546f40f4840094f40ffffff0142495544c4f9535919f171f",
  "fffff054660f164502362631f0c02103002ffffff100046ffffff90000232222312ffcff4fff61ff8021ff",
  "f02ffffff10020bdcccce191f1b19f133ffffff140622f024023f22238fac8888b8888fa8f888a8ccfffff",
  "f88a888aaaaaa8af8f8cfeeff8fa88899bf99ffffff88aa89dcecfc99bb9f99f9b9ffffff8cafb8f8ac88a",
  "aafab2f0c00ffffff2f80f0280044ffffffa800006e66662af0c06f46f42f2a22280f00ffffff28f20ffcc",
  "cdc39131939f131ffffff2c0ff0f824102a22238f9c8889b88845d4ff45f444ffffff81100023322203f0f",
  "0ffffff0f1800091ff0ffffff899a89f554c43b333f5df575ffffff05162fff34002f3f230f0c000030000",
  "080ff0f00f4ffffff8000002f22f28af8c84446f40f0801080f00ffffff0002095444c45d575d3bf333fff",
  "fff040620ffffff666667g120/"]

/-- Packed bitset 68 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask68 : Nat := sunMask% [
  "ffffb3fffffff7fff7g23/7fffffff7fffffffffbg23/7fbbffbg17/7fbbfbff3bfbg121/6fffa3ffffff2",
  "6fffbg22/23bffff3g11/baeffafffffff6fff6g12/bbffffbffffff7fff77f6ffffb7ff3f7fff77ffffff",
  "bbfff3g27/7ffffffffbffffb3bbf3g18/7g10/bbffffff7fff77fbb7ffbfb73g121/2fff26beffbfbbg22",
  "/afaff63ffff377fff7ffffbbfabf2fffffff6fffefffffffffbffbffffbbffffff6fef67ffffafffeg247",
  "/a2fefbbg28/767fff7f7f7f7f7ffffbafabg10/6f76ff6fff7g11/bg15/7afffffff6ffff2fffbfa6ffff",
  "6bffbg14/3ffff3bffbfbffffffafffff2g11/6ff7fffffffebffffbg12/6ff7f7fff7ffbff3ffffffafff",
  "fbbbf3a3g20/7fff63fbfbfbffffff7fff7efbaf2fffffffffefeff7fff7g18/7fff7ffbb73ff7e76fffff",
  "fbg12/affbeg13/afabebg20/bfbg15/eg29/afafaeabafffffbbfffffafffffaffbg15/efffaag12/afff",
  "babfffbfffffffefffefffffffbfffbg15/efefffbfffafafaffffffefefffe7g28/effffff7fefff7ffff",
  "f7g17/7ffffeg18/7fffffffeg13/37fffffffff3g23/337fff3f3f7f7f7ffff3bg28/bbg25/7f3ff3fff3",
  "bffffbbffffffbfbg15/7fbf33bbfbfbffffff7fff7g19/77fff7bfbbfbg16/7ffbffffbbb37ffffffffef",
  "ffeg31/3f3fff7e7ffffffffeeefffffffffe6e7fffeeffeffbbfbg12/efe7f7ffffffeeefff3fffffbefb",
  "ff7ee7ffffeg15/3fe3f7ffffff7fe7ff7fffff3ag10/77efff7ffff7bbffffbg13/efffffefffbaefffff",
  "ff32fffffefffffeffffeeg16/36f7fff3f7fffffffffeg19/efff7ffffbbffffbg17/2g14/effffbafbfb",
  "bfffeg31/bffffbfaffaffffffffeffeffeg35/efffffffffebefbbefeeffeffeffeg26/effebfffbafaef",
  "affffffffeefeffffffebbbffbg14/effffbbfbfffefefffffffbffffa66f7f6bbfbg17/3fffbfbg13/e7b",
  "g11/7f7g14/bg18/bffffa2g124/2fff6g13/ebefeg13/3fff7g13/6fff7f6befefffffff6ff7g34/ef7g1",
  "1/bfbffbbaffffffbfabg16/abebg12/bfffbabfffaffffffffeefefffffffbbffbbg19/eafafffffffeff",
  "faabfffbeaffffag22/efbffbfbg12/bfffbfffffffefffeffffffebffbg24/bfafffafafff3fffffff2fb",
  "fffeg17/7fff7fbfffff7fffff6fff3f2fbf3fffffff7ffffffefffffbbfbg13/7fffffffbf3ffabfffbff",
  "ffbbfffff77g22/7fbf3377fff7g35/7bfbfbg13/7fff7fffbfffbfbfbg241/"]

/-- Packed bitset 69 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask69 : Nat := sunMask% [
  "fffff7g11/7g23/7fffffff7g33/7g156/7fffe7ffffffeg28/7g19/effeg37/7ffff7f6fffff7ff7f7fff",
  "77g11/7g84/7fff77fff7fffff77g125/eeg58/eg37/efffefffffeg251/e6feg31/7e7fffffff7f7f7fff",
  "ffeg23/7g36/7ffff6fffffeeg47/6g22/eg18/6ffff7fffffffff7g16/eg21/7fffe7g12/7fff7effefeg",
  "18/7g18/7fff7g11/7g23/eg89/efeg185/7g22/eg18/7fffffffeg129/7fff7g31/7g42/7g26/7g11/7g6",
  "1/efeg39/efefffffffffeg12/eg28/7g23/7g63/76fffffeg10/eg18/7f7fff7g35/7g28/6g14/eg14/eg",
  "110/eeg46/eefeg39/eg255/7g21/eg13/7g17/7fff7f7fffeg45/ef7g18/eg26/efeg18/effffeg45/efe",
  "g19/eg101/eg17/eg41/efffffeg41/7g377/"]

/-- Packed bitset 70 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask70 : Nat := sunMask% [
  "ffffb3g53/bg26/bffbg20/bfbfffbg123/efffabffffffaffffbg22/abg17/bafffag49/bfffff7ffff7f",
  "fffffbffff3g36/bffffbbfbfbg29/bbg14/b7ffbfbg123/6fff6fbfffbfbg23/bfag19/bfffbfbg21/bff",
  "fffffbfffffffefefffffffafffeg247/aaffffbg29/eg10/7ffffffbag190/bbfffbg24/ebg12/7fff7ef",
  "fffeg37/7fffffffff3g12/bg12/bffbeg39/bfbg45/afafafabffffffbbfffffafffffaffbg19/aag12/a",
  "fffbabfffbg39/efffffbfffafag14/eg29/effffff7fefff7fffff7g41/7fffffffeg13/77fffffffff7g",
  "31/7g69/3ff3fffbbffffbbffffffbfbg17/bfbbg12/7g29/bfbbfbg24/bfbg65/eg23/bbfbg14/eff7fff",
  "fffffefffffffffbfffff7fe7g20/bfebffffffff7ff7ff7fffff3g43/efffffffffbfffffffff32fffffe",
  "fffffeg22/befffff7g40/bfffffbg17/2g24/bffffeg41/ag65/bffffffeg36/bfffbag24/bfbffbg20/b",
  "fbg13/bfffff6ffff7fffbg38/7g29/bg149/2g35/bg17/6fff7f6fefeg45/ef7g11/bfbfffbaffffffbfb",
  "bg16/eg15/bfffbfbfffag19/bfffbbg20/afag11/aaffffbeeffffag22/eg23/bg47/bfefffffffff7g57",
  "/bfbg21/bfbg21/bf3g12/bg32/bfbbfffff7g38/bfbg21/bfffffbg243/"]

/-- Packed bitset 71 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask71 : Nat := sunMask% [
  "fffff3g11/7g23/7fffffff7fffffffffbg23/7fbg23/bbffff3bg123/efffabg11/bg22/abg17/bg12/eg",
  "17/bffffbg13/effffbfffff7ffff7g11/3g27/7ffffffffbffffbbbffbg29/bbg11/7fbf7ffbfb7g122/2",
  "fff26bfffbg25/bfaff7fffff7g11/bffbfafffffff6g13/bffbffffbbffffffefff67ffffefffeg247/a2",
  "feffbg28/767fffffff7f7f7fffffefag13/7fffffff7g11/bg154/bbffa3g20/7fff63g12/7fff7effafa",
  "g45/b7ffffe7fffffffbg12/affbeg41/bg15/eg29/afefafabffffffbbfffffaffffffffbg19/bbg12/af",
  "fffag24/bfffbg15/efffffbfffafag57/7fffff7g17/7g31/eg129/3fffbfffffbfffffffbfbg15/7fbf3",
  "g37/77g26/7fffffffbfbg53/efffffffffefefffffffffeg13/bbfbg12/efefffffffffefefff3fffffbe",
  "fffffeefffffeg15/3febf7ffffffffefffffffff3bg10/7fffff7ffff7bbg18/efffffffffbbffffffff3",
  "2fffffeg28/b7f7fff7g11/eg19/efff7ffffbbffffbg17/eg14/efffffbffffbfffeg56/eg47/effbffeg",
  "40/bfffbffaffag19/bbg23/bbg249/2fff6g13/ebefeg13/3fff7g13/6fff7f6bffefffffff6g37/ef7g1",
  "1/bfbfffbaffffffbfabg16/abfbg12/bfffbfbfffag19/bbffbbg19/eafefffffffefffbfffffbg49/bff",
  "fbg19/bffbg26/afffffafff7g13/eg21/7g13/efffbfeg11/7ffffffeg30/bf7ffbfffffffffbfffffff7",
  "g24/bfbbf7fff7g35/7g22/7fffbfffffbg243/"]

/-- Packed bitset 72 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask72 : Nat := sunMask% [
  "fffff7g246/eg94/7g12/7ffff7g11/7g93/7fffff7g160/eg63/eg13/eg248/eg45/7fffffffeg234/7ff",
  "ffeg42/7g53/efeg71/efffefeg134/e7g28/eg60/7g22/7fffffffff7g31/7g69/7ff7g116/7g104/efef",
  "ffffffffefeg17/eg23/eg15/7g49/eg20/6fffffefffffeg23/efffff7g206/eg101/eg14/e6ffff6g41/",
  "eg180/7g53/6g76/eg26/eg71/eg14/effffffeg101/eg17/6g41/eg47/7g377/"]

/-- Packed bitset 73 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask73 : Nat := sunMask% [
  "ffbffbffff66g26/bbbbg15/bfag26/bffbg20/6f6fff3bffag11/7g29/7fffffefffff6g35/3g23/3g15/",
  "e7fff3f3fff7g17/babfffff7fffff7fffbfbg28/bbg15/7f7fffff7fff7ff7f7ff7ffffff3ff7f33fff7g",
  "31/bfbffbg34/33ffffffffbffbff7ff73f3fffafbfffffffffefffffbg17/ag17/afbg27/bfbffbg12/eg",
  "11/afbfff2f3ff7bfffabefefff7fff7g13/bfafebg12/2f2g29/bffb7fff7g15/efefbg490/bffffaffff",
  "3fffffbg18/ebg16/7eg27/bbffff777g11/3ffff77fff7ffffbffbg12/bffbeg13/afababffffffefeffe",
  "g48/efffffffefefafafffafbffbafffeaeffffag20/afabg12/efefbag34/bfffffffffafffffffffafaf",
  "ff7f7ff7fffff6fff7f77g29/7ffffe7f7ffeg30/7g11/7f7ff7g12/bffff7g12/3ff36g15/efef7ffff7g",
  "36/bfffbbfff77g19/3fe3g124/bfffff3ff7ffa3f7g29/7ffffffff2bg46/2ff3ff6fffffefffffffff7f",
  "7fff3fe3f77ff7g14/bfebff7ffff77fe7ff3f6bg32/bffbg10/efffff7ff7bfebg140/bfffeg30/ebfffb",
  "g53/efffffffffbfffffffbffffffeg38/bbbeg26/bfbbg26/bbffffffffafffff6fe7ff7ff7g19/bg14/6",
  "g27/bffffb3ff7f7ffffff6f67ffffffff3fe7g122/efffffefffeg37/6fffff6f6f7g43/6f67ffffffff7",
  "f77ffff7fff7f7fe6g26/eg14/67fff7g51/6f677f77ffffbffbefbffaefbffafffbg16/ababg12/efabg2",
  "8/bbg14/efaffbffefffefffffff7g11/bff2ffff7g17/effffff7ffeff6ff3bfbg26/bbbg15/3fffff7f7",
  "ffffbffffbffbffffaefff7ffffff6g15/bbabfffff7ffffffff3b3bg26/bbbffff777ffffffffb7ffff7f",
  "6fff3g243/"]

/-- Packed bitset 74 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask74 : Nat := sunMask% [
  "ffbffbg32/bbbbg17/bg26/bffbg26/bg140/bg22/abg17/bg28/bbg30/7ffff7ffffff3ffff33g35/bfff",
  "fbg34/b3g18/bf3g123/6f3ff7bfffafefefff7fff7g15/affbg12/2g31/bffbffff7g17/eg497/bffffbg",
  "24/ebg16/7eg34/77g16/7g12/bg12/bffbeg13/afababffffffefeg61/efafaffffffffbffffeafffffag",
  "20/afabg12/efffbag44/efffffffffafafff7f7ffffffff6fffff77g29/7fffff7g35/7g11/7ffff7g17/",
  "7g34/effffff7g46/7g22/3g130/3ff7ffa3f7g89/7ffffffffefffffffff7f7fff3fe3f77ff7g14/bfebf",
  "fffffff7fe7ff3g35/bg13/efffffffffbfebg144/eg31/bfffbg53/efffffffffbfffffffbffffffeg40/",
  "beg26/bfbbg26/bbffffffffbfffff6fe7ff7ff7g67/b3ffff7ffffffffeg11/eg123/efffffffffeg37/6",
  "fffff6fff7g43/7ff7g139/bfffffaeffffag22/eg73/efffffff7g11/bfffffff7g17/efffffffffeg35/",
  "bfbg23/7fffffffffbffbffffbg11/7g15/bfbbfffff7g38/bfbfffff77g16/7fff3g243/"]

/-- Packed bitset 75 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask75 : Nat := sunMask% [
  "ffbffbg32/bbbbg17/bg26/bffbg26/bg93/bg44/bfbg21/bfbg17/bg29/bg47/bg38/bffbg34/bg21/bff",
  "fefbg33/bg17/afbg27/bfbffbg24/bfbfffffbffffffffbg26/ag17/ag29/bg635/bffbg30/bfbbbbffff",
  "ffefeffeg48/eg11/afafffeffffbaffffefffffag20/afbbg12/efeg37/bfffffffffefffffffffafag14",
  "/eg356/bfffffabg40/bg75/bfebg20/bfebg10/efffbfeg47/eg188/eg200/eg41/eg32/bg14/eg11/eg1",
  "29/eg41/efffffefeg45/efeg140/beffffafffffag22/bbg12/eg59/eg19/bffbg32/effefffffbg26/bb",
  "bg33/bffbfffffeg28/bbg14/bfbg27/bg29/bg243/"]

/-- Packed bitset 76 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask76 : Nat := sunMask% [
  "ffbffbg32/bbbbg17/bg26/bg29/bfffag47/efffffeg35/bg46/bg21/bfbg17/bg29/bg42/bffffbg36/b",
  "fbffbg34/bg19/bfbg125/bfffffffbfffeg23/affbg14/ag29/bg523/bg10/bg19/bg80/bffbg15/bg14/",
  "bfbbbbffffffefeg51/eg11/afafffffbffbeffffefffffag20/afbbg12/efefbbg54/afag14/eg350/bff",
  "fffbfffffabg40/ag75/bfebg20/bfebg14/bfeg57/bfeg260/eg108/afffffffeg26/bg14/eg32/bbg11/",
  "eg13/eg123/efffffeg41/efffffefeg74/eg26/eg86/beffffafffffag21/bbbg45/bg14/eg11/eg19/bg",
  "35/efffffbg29/bfbg33/bffbffffbeg27/bbbg14/bfbbg26/bbbg27/bg243/"]

/-- Packed bitset 77 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask77 : Nat := sunMask% [
  "ffbffbg32/bbbbg15/bfbg26/bffbg26/bbg137/bfbg21/bfbg15/bfbg29/bg47/bg38/bffbg34/bbg20/b",
  "g125/bfffbg29/bfag15/bfag29/bg600/bbg33/bg15/bg17/bfbbbbffffffefeg63/afafffeffffbaffff",
  "afffffag20/afbbg14/efbbg44/efffffffffafag14/eg41/eg183/bg130/bfffffabg40/bbg46/eg27/bf",
  "ebg20/bffbg10/efffbfebg32/bg13/eg312/bbg29/bg28/bg16/eg41/eg32/bg14/eg11/eg129/eg41/ef",
  "ffffffeg45/efeg140/beffffaeffffag20/eg17/eg47/efffffffffeg19/bffbg32/effeffbffbg26/bfb",
  "g33/bffbfffffeg28/bbg14/bfbg27/bfbg27/bg243/"]

/-- Packed bitset 78 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask78 : Nat := sunMask% [
  "bffff37fff66feeff67f6f6g13/3aab22ffffff7f7fff3faff2ba2f2g13/7f6ff7bbbbg15/eff66fe6f6ef",
  "a2ff3affffeg11/eg18/3bffffeffffeffffff6ffffeg12/2bg10/bfffff3g12/efffffffffeeeffffffff",
  "fbffbfbbfefffbffbg16/effabfffffffeffffffaffbffafabg20/bfbbfffffbg13/eefefffbfff7ffff7f",
  "fffffffbff37f33g23/7ffffffffbfbffb3b3fb7ffffffbfffbg14/bffb3ffffffff77f7ff77ffbf3ff3g1",
  "20/2ffff72e7f2ffeefff7f7f7g15/2ff3efffef6f6ff72f2fa3febf23ffffff6fff6fffffffffbfbb3fff",
  "33fffffffeef67ffefeffe6ff7g134/a7f67f33g20/effffe7f77f76faff26bfff2ffffff6bfffb7f67fff",
  "bbffbfffff7g14/77f7fbabfffffff2faff26g27/723fff7e6fef7f6ffffaafaff22fffffffbff2bfefff6",
  "fffffffbffb3g10/effff766g126/afffff3bffb3fff3ff3ffb7g13/2aff62eeffeefff7ff6fff663aff22",
  "fffffffbffag13/7fff77g15/777aaf3fffffffbaebfebfeaffb2f23eg13/aeabebffffff6f67g24/bb7f6",
  "7ffffffff7fffbffffffffeffffff67efaea3fffffffaeebffafffffaffbg19/baeffffeffffffafffbabf",
  "bfbbg18/bfffbg14/eeffefeeffeaeafff6ffff6fffffffefff66g18/e7ff6eefffe7e7fff7f7ff76f7ff6",
  "ffffff7fffff7f7ff6ffffff7g12/efffefffffeg126/3ffffbbeffabffffff3f2f7g13/7a2f33feg10/3f",
  "af23g12/bbff2f7f6ff7bfbbbb7fff77fffffffe6f77feffffba2ff7affff3fa3ff7fea3f3g24/eef7f7fe",
  "f7ffff2fffeeeff7ffffffaffffffef7ffffbbfbg14/7ff7ffffffee67ff3fffff3f7fffffe7f73ff7g14/",
  "3fe3f77ff7f77f67ff3f6ff73ffff7ffffff7fffff7f67f7ffffffbg13/efffff7ff7bfebfffffff2fe3ff",
  "6fffffeff3f7g15/3fa6feffe6ff7fffff7f66g16/bffefff7ffbfbbffffbffffffffefffefeffe6g13/ef",
  "feffffffbbffbeg14/efffffeffeffeffffffffeffaffabffffffbbffbbfeg23/effffffffeffeg10/eeff",
  "efffbbfaeg17/bafbaffeffefeefffebfbfbaeefffeg17/ebbbbfbg17/effffffbabbfbffffffabfffbffe",
  "7ff2b637g14/b7333g14/6f777fff3fffffffbbffbg13/3bfff7ffffffffefffffefffffeff7fffff6ff7f",
  "6effb7f6ffffeg16/3a6fffffeffffffffaff6g16/3fffeffefffbbg16/776ffefeeffffff2fffff6f7f6g",
  "25/3b7f7f6ff7ef6f77ff6f6f7f6b6f6fffffff2fffeg27/777fffefffab63ffffffff3b3fa2ffffff3f23",
  "6g14/a2bf3g12/3fff2f3fff2fffffff7fff6fffffffbbbfbb3bff33fffffffe6766fe6f66ffffffeffffa",
  "efffaefffbfag18/eeffeeeffffeg10/eaffffbbffffffefffeffefffefffbg19/efefffeeefffbg19/bff",
  "6g14/e6f6fffffffff7fffff3f3ffa2f2ffffffffbffbffeeffffbbfbg14/e6fffff7f7ffafffffffffbfb",
  "fffbfff7ffffff7g15/b333fff7f7ffffffff3f33g13/bffbbff77f7ffbbbfffff77fffffffff77fff777f",
  "ff3ff3g240/"]

/-- Packed bitset 79 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask79 : Nat := sunMask% [
  "fffff3fffffeffeff7ffffeg15/bbf3g17/affaf6g15/eff7fbbg20/6ffef6ffbag128/bffbffbfefffbg2",
  "2/ebfffffffefffffffffbg35/bg13/eefffffbfff7ffff7g11/3ffbbg23/7ffffffffbffffbfbbfffffff",
  "ffbg22/3g11/7ffffffbfbg128/7fefffffeeg23/aff3g17/bfebf6g21/bffbffff7bffffffffef67ffffe",
  "fffeg248/2fefffeg27/767fffff7fef7f6fffffafag15/bfefff7g11/3g15/7eg127/eg10/bfff3g20/7f",
  "ff63fffffffff7ff6fff7effff6g25/7fff77g15/77ffff7fffffffbg12/efafeg25/eg28/bffeg29/efef",
  "afabfffffffbfefffafffffbffbg20/bg12/affffag24/bg19/effefeefffafag20/7g23/7ffffff7fffff",
  "7g23/7ffff6ffffff7g149/3ffffbfffffbffffffbfbg15/7fbf73g36/7ffff7bfbbfb7fff77g18/bfbg16",
  "/ef7f7g27/7fffeg10/eeg10/effffffeg27/7ffffffefffff3fffffbfffffffeg23/ebf77fffff7feffff",
  "fffff3g11/7fffff7ffff7ffffffbg13/efffffffffbfeffffffff2fefffeg29/7fffff7g10/7eg19/efff",
  "7fffffbg17/effffeg14/eg10/bfffeg26/eg22/bffffffeg32/eg56/effffbffffffeg22/bbbg27/bfbbf",
  "fffffffbffffbffe7ffbffbg17/3f3g18/7g11/bg17/3ffff7g14/efffffeg123/2g35/3fff7g13/6fff7f",
  "6bffefffffff2g37/eg15/bfbffeffffffbfafeg15/abfbg12/bfffffbfffeg19/bbfffbg19/eefeffffff",
  "feg39/eg31/eg14/bg26/eg45/7g17/7fffbg16/efffffbbg25/7ffbg51/7g35/7g10/77g10/7fffffffff",
  "bg243/"]

/-- Packed bitset 80 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask80 : Nat := sunMask% [
  "bffffb7fff66ffeff6ff7f6g13/bfbbfbg12/7ffffag18/7f6ff7ffbg19/6eff6f6fff3ff3ag53/6g35/3g",
  "34/bfffffbfffffbg22/ebg17/bg29/bg30/7ffff7g11/3ff37g32/bfbffbg35/3g14/7fffbf3ff3g125/7",
  "ffffefffefffff7f7g15/affbg14/2ffbg26/bfffffff73g14/efefffeg248/bffff7g48/bg35/bg16/7g1",
  "38/3fff3fffffb7g17/ebg69/777fff7fffffffbg14/abg14/afabfbffffffefeg29/eg29/efffafafffff",
  "fffbefbffffffffbffbg20/bg12/affffbg54/afafff7g16/6g30/7fffff7g23/7ffff6ffffff7g16/eg13",
  "2/3ffffbg16/7g15/bffbg12/3fbffbg18/7f7ff7ffbbff7fff77g20/3ff7ffffffff3ff7ffb3f3g29/7ff",
  "ffffff3g24/7g22/7g21/3f7fffffe7f7fff7g14/bfebff7ffff77f77ffbfeg21/7f6ff7ffffffbg19/7ff",
  "7bfeg145/eg89/eg13/eg10/eg30/effffefffffeg23/eg42/affffbffe7ffff677g18/bg14/6g33/3g25/",
  "eff7g120/efffffefffeg31/7fffff7f7fff6f6f7g45/77ffffeg15/7f7fe6ffffffff676g15/eg15/7fff",
  "7g51/6f67ffffffeffffbfffffefffffag22/eg42/efffbg19/effffffeg27/7g17/eg15/3g29/bg17/7ff",
  "fff7f7g22/7ffffff7g24/7ffffffff3f7bg21/7ffffbbffffff77fffffffff77fff7f7fff3ff3g240/"]

/-- Packed bitset 81 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask81 : Nat := sunMask% [
  "fffffbffff76ffeff6ffff6g15/bbfbg14/aff2ffbg17/eff7fbbbg18/66ffef6effaff3g54/7g17/7g17/",
  "7g34/bfffffbfffffbg22/ebg17/bg60/7ffff7ffffffffbff7ffbg24/7ffffffffbfbfffffbff7ffffffb",
  "g18/bfff7fffffffff7f7ffffffbfbff7g125/7ffffffffefffffff7g15/affbffffefffeff7ffaff3ffbf",
  "6g21/bffbffff73g11/7ffefefffeff7g134/b7ff7fb3g25/e7ff7f77fbff3g12/6ffffb7ff7ffffbffbff",
  "fff7g15/7f7g11/7g34/ebffffe6fffff6ffffeaffff66g25/bfff7g10/efffffe6g126/afffff3ffff3ff",
  "f3ff7fff7g17/ebffffeefff7ffffffff3fff66g24/7fff77g15/777bff3fffffffbffbffbffaffb6fa3g1",
  "7/bfbffffff6ff7g25/b7fe7g28/e7ffafa3fffffffbefbffffffffbffbg20/bg12/affffbbfbg21/bg25/",
  "efffafafffeg16/6eg28/eg11/7effff6g17/7g156/3ffffbg12/3fff7g14/baffbg36/7ffff7ffbbff7ff",
  "f77g18/bfag14/7fffff7g42/effff7ffffffeg34/7ffffffefffff3fffff7fffffffeff7bg19/ebff7fff",
  "f77fffffffeffffffff7ffffff7fffff7feff7ffffffbg22/7bfebfffffff7fffffefffffeg40/66g47/ef",
  "fffeg25/bfffeg23/eg25/bg39/eg21/bbfaeg18/bfbffffffffeffffebfbffaeffffeg18/bfbbfbg17/eg",
  "18/affffbffe7ff2fe37g16/bfbg14/eff77fff7fffffffbg17/3ffff7g14/efffffeff7g11/effb7f6g21",
  "/bfffffffeffffffffbff6g27/bg17/7f6fffffeffffffefffff6fff7g31/7ff7efffffff6fef7f6fff6ff",
  "fffff6g32/7ffffeg15/3fbff6ffffff3fa76g14/babfbg12/3fff6f3fffefffffff7g17/bbfffbfffffff",
  "ff766ffef6fffffffeg14/bg56/eg14/bg26/eg24/bff6g17/eg17/7fffffeg20/bg26/7g18/bfff7fffff",
  "f7g22/7f7ffffffffbf73g17/bfff7f7ffbbffffff77fffffffff77ffff7ffffbff3g240/"]

/-- Packed bitset 82 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask82 : Nat := sunMask% [
  "fffffbffffffffeff6ffffeg15/bbfbg17/ag20/eff7ffbg23/efefffbg140/bg22/abg17/bg29/bg30/7f",
  "fff7g11/37fbg33/bffffbg34/b3g15/7ffbfbg123/2ffff7bfffbfffefff7fff7g15/affbg17/bg26/bff",
  "bffff3fffffffffefefffffeg252/bffffbg40/7ffffffbbg35/bg15/77g137/bbfff3ffffff7g17/ebg16",
  "/7eg34/77g15/777fff7fffffffbg12/bfabeg13/afabebffffffefeg29/eg29/efefafabfffffffbffbff",
  "afffffaffbg19/bag12/afffbag44/efffffffffafag20/77g22/effffff7fffff7g23/7ffff6ffffff7g1",
  "49/3ffffbg12/bfbf7g15/bfbbg12/7g23/7ffff7bfbbfb7fff77g18/bfbg11/bfffffa3f3g89/7fffffff",
  "fefffffffffbfffffffe7f7g18/bfebff7fffff7fe7ff7g23/7ffff7ffffffbg13/efffffffffbfeffffff",
  "ff3fffffefffffeffff7g17/befffff7g10/7eg23/7ffffbbffffbg17/e7g24/bfffeg89/eg24/eg36/bff",
  "fbeg23/ebfbffbg24/bfbbffffffffbfffffffe7ff7fe7g68/3ffff7ffffffffeg11/eg123/2g35/bg17/6",
  "fff7g46/77fffeg20/effffffffeg17/eg71/efeg12/bffffbefffffag22/eg46/bg26/eg27/7g63/bfbg2",
  "3/7g12/bg16/7g15/bfbbfffff7g38/bfbfffff77g10/7fffffffffbg243/"]

/-- Packed bitset 83 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask83 : Nat := sunMask% [
  "ffbfb3g17/7g14/bbbbg15/bfbg26/bffbg20/bffbffbbg122/efffabffffffaff3fbfff77g16/babbffff",
  "3ffffffaffbfbg28/bbg15/7f7fff7f3bff7ff7fff77ffffff3ffff37fff77g23/bffffffbffffbg34/33g",
  "14/b7f73fb7g122/6fbf6fbfffafffffff7fff7g13/bfag15/2fffbg27/bfffffff3fffffffefefffffffa",
  "g492/bffffbbfffbffffff77g16/ebfffffbg10/7eg27/bbfffff77g11/7ffff3bffffffffbg15/bfffeg1",
  "3/afababffffffefeg59/afabafafffefffbaffbfeafffffaffbg15/efafaag12/afffbag44/efffffbffb",
  "afag14/e7ff7ff7ff7g19/effffff7ffffe7g35/7g11/7feg19/36g15/7e6g16/eefffff3fffffffffbfag",
  "34/7g22/3ff7fbfb3ffffbfffffffbfbf77g14/bfbfbffffbffffff3ffbbg25/bfbbbb7fff77g14/bffb7f",
  "bg11/bfffffa3g41/bg28/bbfbg14/eff7ffafffffeg15/3fe3f7fff7f7g12/bfebffffffff7ff7ff7g49/",
  "efffffffffbffbffffbf33ffbfafffefffffbf7g15/afbbfffff3ffeff7g32/bfbfffffbfffffffffeffff",
  "faf23g16/efbffbfbffffeg31/bffbg54/ebbfffffffffaebfffafffeffefffffeg30/bfffbag24/bfbfbb",
  "g20/bfbbbfabffffffffbffffe6ffff77ff7g32/7ffffeg24/bffffb3ffff7fffffffff7ffffffffbg125/",
  "6fffffffffeg11/6g13/bg11/6fffff6fff7g35/7fffffffefefffffff7g131/aaffffaaeffffag22/eeff",
  "fffbfffffffffbg54/bbefffffefffefffffff6fbfff7g29/6fefff6g29/bfbfbf3g11/7fffffffbfbffff",
  "fffffbffbbfffbf7fffff7fff77g14/bfbb7ffff3g36/bfbfbf7fff77ffffff7fffffffbf3b7fbg243/"]

/-- Packed bitset 84 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask84 : Nat := sunMask% [
  "fffff7g246/eg34/7g59/7g252/7g101/eg556/eg35/7g60/eg77/eg16/efffffeg18/effffeg17/eg54/e",
  "g16/e7g28/effffff7ffffeg36/7g11/7g22/7g41/7g69/7ff7g53/7g35/7g136/7g60/7ff7ff7g310/eg1",
  "1/efffffeg35/eg71/e6ffff7g41/eg35/7g144/7g53/7g190/efffffeeffffeg23/eg72/eg485/"]

/-- Packed bitset 85 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask85 : Nat := sunMask% [
  "ffbff3g17/7g14/bbbbg15/bfbg26/bffbg23/bffbbg122/eg11/aff3fbfff7g17/babfffff7ffffffbffb",
  "fbg28/bbg15/7f7fffff3bff7fffffff7g11/3ffff77g35/bg34/33g17/7ffbg125/bfffbg11/7fff7g13/",
  "bfag15/3g31/bfffffff7fffffffefefffffffeg527/eg17/7g28/bbfffff7g17/3fffffffffbg15/bfffe",
  "g13/afababffffffefeg61/abffffffeffffbffbffafffffag20/afabg16/bag44/efffffffffbfbg14/e7",
  "ff7ff7g29/7ffffe7g35/7g11/7feg20/7g15/7e6g16/effffff7fffffffffbfag34/7g22/3g130/bfffff",
  "a3g41/bg46/eff7ffffffffeg15/3fe3f7fff7f7g12/bffbffffffff7ff7ff7g49/eg157/eg34/bg54/eg2",
  "4/efffffeg34/beg28/bbg22/bbfffbg13/eg47/eg29/bfffff7g166/7g25/6fffff7fff7g186/bfffffae",
  "ffffag22/eg71/bbeg19/bg35/eg35/bfbg23/bg12/bbg31/bfbg43/bfbfbg23/bbffbg243/"]

/-- Packed bitset 86 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask86 : Nat := sunMask% [
  "ffbff3g53/bg26/bffbg20/bffbffbg140/bg23/bg17/bg29/bg23/bffffff7ffff7ffffff3ffff3g36/bf",
  "fffbg35/3g14/bff7bfbg123/6fbfffbg29/bfag15/2g31/bg15/efeg506/bfffbg25/bg17/eg35/7g17/b",
  "g24/bg17/afabfbffffffefeg59/affbafaffffffffbfffffafffffag20/affag12/effffag44/efffffbf",
  "fbafag14/e7g28/effffff7fffff7g35/7g11/7feg20/7g35/efffff7g69/3ff7fbffbg12/bg19/bg15/7g",
  "29/bfbbfb7ffff7g20/bg17/a3g88/eff7ffffffffeg15/3fe3f7g18/bfebffffffff7ff7ff7g49/efffff",
  "ffffbg10/3g41/7fffff7g59/3g60/bg82/eg41/eg26/bffbg20/bffbffbbffffffffbffffe6g46/eg29/b",
  "fffff7fffffffff7ffffffffbg125/6g35/bg17/6g190/bfffffaeffffag23/eg71/beg19/bg35/eg35/bg",
  "23/bg14/bg32/bffbg44/bg23/bffbffbg243/"]

/-- Packed bitset 87 in the quad geo6r04pos x certificate. -/
noncomputable def certificateQuadGeo6R04PosXMask87 : Nat := sunMask% [
  "fffff7g246/eg34/7g59/7fffff7g300/7g47/eg653/eg11/eg88/eg18/effffeg17/eg72/7ff7g25/efff",
  "fff7ffffeg36/7g11/7g22/7g17/eg17/efffff7g11/eg57/7fffffff7g48/7g35/7ffff7g39/7g91/7g24",
  "/7ff7f7g30/7ff7ff7g322/efffffeg35/eg119/eg35/7g144/7g47/efffff7g197/effffeg23/eg72/eg4",
  "85/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R04PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R04PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R04PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R04PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R04PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R04PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R04PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R04PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R04PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R04PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R04PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R04PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R04PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R04PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R04PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R04PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R04PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R04PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R04PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R04PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R04PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R04PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R04PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R04PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R04PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R04PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R04PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R04PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R04PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R04PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R04PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R04PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R04PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R04PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R04PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R04PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R04PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R04PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R04PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R04PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R04PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R04PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R04PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R04PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R04PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R04PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R04PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R04PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R04PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R04PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R04PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R04PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R04PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R04PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R04PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R04PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R04PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R04PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R04PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R04PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R04PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R04PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R04PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R04PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R04PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R04PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R04PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R04PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R04PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R04PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R04PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R04PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R04PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R04PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R04PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R04PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R04PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R04PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R04PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R04PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R04PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R04PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo6R04PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo6R04PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R04PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R04PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo6R04PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo6R04PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [54792, 22280, 22329, 27512, 29822, 9126, 127017, 27597, 90936, 82078, 109545, 246913, 98387,
    100769, 201521, 129857, 63204, 54561, 214878, 214809, 50800, 169988, 219445, 50211, 48218,
    83523, 40955, 27624, 80245, 103384, 235953, 172730, 75757, 85367, 27672, 111877, 28021,
    111528, 33736, 242817, 241991, 63458, 89267, 83192, 9727, 275238, 185096, 91610, 111063,
    104204, 271056, 9766, 63484, 104210, 40985, 281731, 246962, 37882, 75932, 120115, 31147,
    22754, 10140, 120062, 28038, 22846, 170295, 129558, 248716, 77160, 76555, 80780, 30143,
    104429, 1157, 80480, 28382, 252656, 104933, 76122, 76375, 63816, 131080, 275108, 23557, 27852,
    55974, 113796, 1059, 202556, 10286, 738, 181349, 98511, 55591, 23044, 10477, 146837, 219560,
    195264, 314629, 127347, 170391, 250462, 91689, 237274, 191292, 137307, 226099, 98611, 1385,
    184651, 247008, 83591, 10708, 231391, 23298, 82243, 248694, 31289, 51139, 38510, 76340, 76433,
    241172, 104352, 85915, 64391, 170143, 91811, 38546, 154006, 82311, 104448, 76565, 137267,
    76505, 88875, 41291, 1651, 23286, 219654, 144145, 154125, 128088, 188796, 134987, 31757,
    121067, 247421, 299531, 181413, 56304, 185510, 120763, 1999, 87395, 197947, 136984, 57784,
    164970, 164979, 42209, 197857, 137731, 31560, 215338, 118066, 165505, 185948, 173513, 127848,
    89935, 28820, 138364, 166006, 136652, 102859, 38161, 36178, 28945, 38973, 53113, 154294,
    164992, 36206, 235526, 336658, 215533, 215537, 82633, 109942, 226399, 127838, 240355, 348188,
    12500, 121587, 231462, 226760, 201650, 92916, 159428, 136723, 103578, 293885, 145937, 227023,
    98969, 338071, 232911, 39696, 103005, 58598, 34047, 77068, 128629, 173665, 25983, 220387,
    156034, 243223, 101138, 81116, 155621, 336156, 104577, 197719, 185875, 117980, 78010, 176754,
    78033, 236195, 146935, 127619, 191618, 258896, 265387, 318232, 173462, 224434, 196763, 197730,
    136707, 102690, 251677, 122060, 92958, 222378, 134007, 185963, 40497, 122112, 77008, 131398,
    66074, 222417, 15304, 112629, 189108, 209295, 13412, 130535, 80725, 135229, 145965, 236908,
    144784, 15432, 271187, 43824, 87525, 284607, 216038, 57461, 67947, 209329, 253053, 328073,
    4627, 156261, 38066, 13680, 232918, 89818, 222321, 195512, 112883, 77600, 87604, 226663,
    25812, 13832, 29273, 123143, 81506, 341886, 186082, 172912, 112939, 12861, 192072, 24896,
    132579, 91136, 15116, 115591, 24933, 43017, 216124, 53016, 123305, 77851, 350752, 243755,
    58668, 84040, 67579, 3200, 92018, 2165, 165181, 165197, 11470, 215248, 65256, 24516, 29071,
    191701, 105127, 192261, 13162, 66092, 36261, 101687, 92320, 84180, 110044, 84202, 147958,
    93164, 231782, 154183, 83876, 145011, 295114, 152155, 85689, 3834, 67913, 249346, 249373,
    166337, 198008, 41852, 58556, 2944, 59045, 114659, 3988, 237971, 173520, 25734, 78426, 276414,
    290675, 30486, 303806, 289164, 78545, 166433, 106476, 119781, 42861, 132502, 38109, 276419,
    13883, 105666, 173956, 253129, 165873, 106707, 122785, 190049, 4229, 3157, 81630, 284654,
    99085, 3237, 58067, 35399, 89788, 68572, 13558, 223617, 42548, 148143, 48819, 4182, 68248,
    165807, 123103, 33801, 230735, 171602, 172847, 82448, 284882, 152094, 111631, 112956, 78725,
    189962, 68852, 77090, 94247, 291059, 216209, 291092, 113083, 238414, 207627, 69211, 285369,
    249598, 106995, 350936, 311983, 82747, 285407, 340472, 94442, 350959, 253568, 350966, 87746,
    286941, 323423, 161943, 265477, 4996, 204005, 338129, 267018, 259025, 209414, 5055]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [342846, 107126, 312030, 273076, 340273, 233183, 349965, 253796, 350989, 26049, 182036, 300793,
    257447, 155362, 266172, 273159, 294932, 280088, 162834, 207989, 116497, 5535, 249706, 253866,
    70182, 350999, 5620, 5650, 216904, 351021, 157176, 139869, 49158, 160055, 160073, 70629,
    331877, 118682, 254062, 186733, 254077, 113335, 117044, 59156, 79230, 135400, 103164, 251264,
    184019, 348390, 6107, 330577, 351034, 71323, 345508, 244863, 302688, 334819, 270626, 103680,
    274646, 328095, 319460, 228175, 217139, 280281, 254327, 220656, 204569, 230175, 6775, 309098,
    6844, 193595, 265555, 225334, 26407, 153662, 123917, 351040, 129797, 289576, 149875, 174429,
    351064, 84809, 241420, 280482, 124106, 212676, 275467, 270043, 87997, 327796, 189999, 228559,
    190005, 179108, 351076, 187169, 212750, 328912, 304352, 350568, 7513, 7582, 351101, 84910,
    292008, 18385, 323517, 96004, 321573, 326814, 153721, 304440, 305800, 18513, 140879, 158218,
    191478, 72796, 153708, 271949, 235345, 179444, 351112, 335330, 79633, 228851, 273992, 349933,
    60901, 179520, 349272, 245572, 260003, 250005, 125089, 282040, 61023, 214323, 254835, 141175,
    154904, 103278, 340888, 199011, 351131, 323867, 217960, 230323, 310668, 330799, 349682,
    154957, 154966, 61219, 199103, 168627, 280804, 183498, 282181, 152560, 351145, 52325, 347008,
    295961, 351160, 179698, 96689, 224657, 218037, 351182, 280873, 300012, 96827, 290558, 351185,
    282662, 239377, 306842, 84955, 323891, 265606, 174731, 351205, 282239, 306860, 150748, 150752,
    174765, 351220, 298856, 318843, 46846, 351244, 326316, 307320, 158632, 229055, 283916, 280902,
    182621, 162275, 179843, 168974, 26866, 218248, 269316, 313525, 282694, 333493, 324762, 288405,
    47068, 351261, 286350, 311358, 286374, 317202, 281573, 275602, 333468, 49231, 333148, 282889,
    277514, 141717, 351268, 234267, 218467, 284086, 298970, 323577, 187809, 351288, 221188,
    169347, 73743, 47381, 246087, 277611, 338965, 351297, 277685, 319738, 73838, 252503, 151148,
    180267, 136501, 110806, 74108, 74171, 218797, 20651, 327484, 344668, 234571, 347161, 62506,
    314359, 234617, 288603, 329858, 108423, 74383, 199563, 237575, 281244, 118758, 135882, 266605,
    102084, 74472, 49306, 242756, 267303, 346441, 225577, 119681, 74791, 277788, 109100, 97988,
    292981, 74929, 74959, 281386, 325280, 172604, 80076, 301943, 181141, 221264, 255984, 219248,
    351320, 195082, 195097, 75082, 344771, 241526, 185042, 260658, 126814, 117654, 40230, 82004,
    75290, 221390, 195206, 126922, 339730, 200129, 175382, 336647]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [22266, 39, 50681, 30929, 27469, 102356, 27482, 63120, 75442, 75469, 232005, 119925, 248687,
    75841, 83107, 91468, 40855, 33620, 75743, 170270, 9339, 246958, 232502, 75548, 31125, 22507,
    30005, 54968, 34758, 119876, 704, 144821, 261604, 219459, 48264, 88733, 170064, 38291, 130261,
    219483, 27608, 63502, 214983, 88851, 242860, 296673, 127295, 155103, 80566, 197260, 1003,
    30079, 236554, 664, 250768, 23330, 37955, 28461, 120299, 10375, 98408, 75622, 63576, 38400,
    164687, 219636, 33861, 89430, 49616, 223560, 75568, 242893, 83369, 112308, 28409, 49663,
    222223, 38723, 10870, 63849, 89411, 309381, 302519, 323353, 80434, 134856, 83209, 35835,
    10678, 214248, 105083, 1556, 10554, 91770, 81050, 134932, 188680, 37595, 219583, 183191,
    252627, 35684, 82266, 152076, 14052, 262721, 159320, 54541, 41111, 104518, 112243, 76612,
    104564, 23406, 127601, 165158, 159402, 170625, 32224, 30405, 185549, 249099, 102434, 203682,
    83930, 84303, 121871, 49745, 243845, 302622, 293932, 173315, 105901, 120597, 1668, 101091,
    1245, 114167, 1630, 236617, 219713, 236809, 238169, 25104, 114310, 196260, 224333, 12238,
    195283, 120923, 147282, 207132, 101030, 197906, 152733, 81264, 226547, 147304, 165020, 92207,
    170722, 136227, 38986, 43209, 210034, 198181, 200943, 316779, 271323, 58950, 29168, 114652,
    195494, 274882, 29229, 128549, 115354, 156355, 177056, 216095, 333536, 159623, 136755, 220371,
    195540, 128612, 68477, 198131, 340028, 219909, 25052, 77927, 4340, 1355, 84050, 240883, 34854,
    51321, 76228, 89559, 176444, 81090, 321442, 236829, 80640, 23963, 11560, 146900, 261837,
    196618, 92134, 230901, 170456, 134968, 261843, 65896, 198158, 85945, 173429, 306090, 236866,
    152908, 65455, 236677, 89108, 221575, 66005, 200198, 336793, 220122, 270289, 173258, 13074,
    263333, 181527, 83849, 232695, 164046, 156175, 122350, 122985, 249479, 32409, 256347, 29142,
    110186, 89797, 209149, 93909, 87282, 66948, 122390, 106321, 145027, 131441, 243694, 154381,
    238129, 118342, 232951, 135319, 131219, 224191, 200982, 165903, 115547, 29386, 114961, 90418,
    216136, 58632, 114996, 67540, 138345, 68901, 351343, 300359, 81639, 279068, 253834, 263757,
    212208, 351358, 161404, 195644, 26096, 351363, 157259, 99845, 291466, 149533, 52301, 291522,
    336541, 144421, 351389, 271518, 53677, 280467, 71974, 289656, 137050, 302892, 310062, 187270,
    128920, 143719, 268676, 217845, 168504, 104053, 202881, 307234, 338302, 351398, 351419,
    160278, 268870, 196339, 18771, 351436, 320444, 124904, 18788, 310645, 351449, 96588, 311766,
    184083, 96715, 349293, 317783, 125297, 265596, 322564, 125463, 19488, 303065, 315864, 338914,
    135801, 152640, 245741, 86614, 236725, 61637, 285017, 317899, 350694, 338421, 169282, 285036,
    281179, 175043, 306931, 303738, 73807, 107807, 188033, 308354, 108051, 79999, 182815, 175064,
    201447, 246477, 151371, 62861, 209029]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [230814, 377, 127057, 23213, 37277, 9282, 50754, 129492, 52941, 152850, 34902, 164276, 164326,
    225999, 338658, 23573, 222167, 309312, 164476, 10271, 28447, 76258, 88461, 120285, 50921,
    214837, 63881, 161558, 64477, 177218, 53371, 82222, 22667, 249223, 100905, 145508, 120201,
    10304, 130456, 41676, 12377, 135117, 84403, 272958, 102384, 28719, 89906, 120635, 51306,
    10196, 51159, 98532, 303363, 10599, 82533, 89970, 312999, 31541, 251724, 176406, 120829,
    91977, 37914, 13035, 132240, 276372, 24454, 215374, 131993, 238290, 161765, 127877, 249402,
    297657, 112971, 106771, 310538, 174019, 159280, 94125, 289303, 48962, 329186, 259023, 175975,
    208252, 351464, 329428, 140099, 300469, 236640, 194021, 292118, 18567, 305838, 312434, 326827,
    150585, 298716, 19260, 172314, 310268, 97180, 351483, 328013, 301612]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34187, 127057, 91362, 52716, 33529, 132, 100665, 37277, 54382, 23213, 51086, 50754, 89290,
    129492, 445, 52941, 242964, 127990, 35526, 309312, 34902, 214837, 27663, 55168, 154046,
    153995, 83479, 50921, 177218, 200830, 82222, 54628, 63881, 249223, 64044, 23713, 164546,
    100905, 145510, 55531, 266343, 293907, 266136, 22667, 1404, 63963, 98532, 1196, 31818, 303363,
    175418, 31541, 2377, 101519, 25158, 176406, 65803, 132240, 276372, 24454, 215374, 130527,
    238290, 203347, 86103, 249402, 272958, 121891, 136781, 25070, 165980, 208252, 140099, 174640,
    237470, 194021, 305838, 334935, 150585, 298716, 283967, 263154, 117696, 329737]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R04.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo6R04PosX_c5` for the quad geo6r04pos x case. -/
noncomputable def quadGeo6R04PosX_c5 : List Nat :=
  [377, 127057, 52712, 33529, 54830, 9282, 129492, 27663, 235656, 52941, 152850, 164276, 445,
    262247, 164326, 35526, 23573, 51086, 154046, 222167, 164476, 10271, 249223, 28447, 338658,
    63881, 23159, 33880, 64477, 214703, 82222, 40319, 51159, 64044, 303363, 54596, 101534, 41676,
    12377, 200840, 92238, 252865, 227005, 89693, 297657, 195376, 84403, 272958, 10196, 98532,
    127709, 82378, 88441, 175418, 137940, 82533, 89970, 2377, 128054, 25158, 24389, 176406,
    120829, 222525, 37914, 13035, 24454, 215374, 131993, 200913, 130527, 36383, 127877, 82473,
    319156, 106931, 329186, 259023, 175975, 208252, 351464, 329428, 140099, 187254, 194021,
    292118, 350891, 334935, 326827, 298637, 318395, 88054, 84981, 283967, 277583, 351483, 328013,
    195187, 263154]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 7, 5) (0, 1, 1) quadGeo6R04PosX_c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [88362, 127056, 52716, 34187, 37277, 100665, 27929, 23213, 34902, 164276, 164326, 120285, 23573,
    50754, 127990, 88461, 50921, 89233, 100905, 83479, 214703, 82222, 49584, 297197, 54628, 23713,
    164546, 145508, 10304, 121891, 232542, 102384, 10271, 89708, 31818, 89452, 312999, 28012,
    31541, 2377, 101519, 135117, 203347, 219881, 293917, 310538, 159280, 175975, 17034, 351464,
    305327, 300469, 349566, 174640, 250651, 351483, 117696, 329737]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [82045, 90926, 27469, 75442, 34187, 246911, 75469, 48148, 248687, 75548, 54382, 132, 119921,
    33571, 75807, 63244, 158866, 54890, 83107, 445, 52941, 214703, 704, 75680, 232502, 38312,
    22507, 102515, 214907, 27663, 38291, 119996, 22649, 22667, 9443, 309312, 35353, 296672,
    314615, 99640, 214983, 163286, 109560, 98438, 256231, 136633, 88408, 112308, 27608, 211019,
    31240, 242843, 200162, 237867, 35835, 80566, 242964, 257028, 55168, 75943, 127990, 137172,
    1052, 64044, 23272, 28461, 89290, 232380, 63945, 134932, 942, 104400, 89430, 265278, 153999,
    302519, 120201, 83479, 120208, 118012, 64592, 76857, 85873, 48264, 101401, 34854, 104341,
    145510, 64405, 11032, 85390, 82510, 143074, 54628, 236617, 104564, 1196, 23713, 23056, 76543,
    33834, 1578, 98601, 309381, 30328, 252627, 55531, 202436, 89509, 170685, 1404, 36126, 1556,
    76228, 242223, 246988, 175418, 43135, 235756, 56968, 49745, 293932, 25070, 164756, 10144,
    91665, 104486, 103962, 101154, 2377, 12214, 155582, 303398, 101534, 42119, 43167, 131925,
    176406, 226535, 132240, 147304, 131108, 83708, 252322, 80917, 130483, 41730, 185571, 57910,
    65576, 232695, 165561, 281782, 92899, 200913, 200943, 106413, 266136, 121871, 293283, 156007,
    113047, 54541, 130275, 23612, 263192, 165141, 332917, 92562, 154219, 104980, 224073, 41512,
    93601, 165297, 137372, 128054, 120940, 196618, 215694, 197906, 65896, 56362, 185549, 56436,
    56479, 92238, 247437, 147322, 56545, 121101, 183627, 243507, 171294, 50649, 104008, 53416,
    198162, 58764, 98725, 25553, 127869, 12633, 130527, 316779, 176591, 106064, 51494, 13382,
    138158, 216170, 58404, 87547, 29169, 176987, 106321, 14750, 106379, 66197, 24105, 115354,
    211990, 177040, 297664, 122597, 240433, 327548, 112488, 58577, 135341, 122818, 313031, 28689,
    105901, 1355, 119740, 275340, 209995, 261620, 311033, 237949, 104655, 170573, 41441, 337686,
    65803, 241673, 30405, 232170, 30445, 104861, 278835, 236775, 198181, 57998, 138427, 57215,
    176520, 241286, 210190, 203149, 92341, 250469, 110075, 222463, 105376, 67803, 57430, 201685,
    249479, 101760, 209149, 67978, 3888, 253200, 132466, 86103, 87282, 122367, 112775, 283101,
    284438, 266968, 210888, 290661, 195494, 42672, 130550, 266842, 249402, 238131, 253337, 77638,
    186293, 156393, 170492, 320550, 13911, 257385, 146052, 287348, 248787, 192376, 222071, 4758,
    68477, 136781, 77106, 148410, 81639, 207694, 69374, 286912, 307653, 139394, 244338, 276651,
    273127, 300807, 244401, 90648, 5672, 201062, 49142, 331869, 281540, 311840, 44811, 345046,
    186832, 144421, 244750, 149604, 39766, 275185, 348029, 337025, 208391, 71382, 300976, 349844,
    327761, 287865, 268394, 307948, 276884, 6948, 351496, 134704, 193696, 259559, 145749, 26461,
    7275, 351517, 152373, 338792, 132889, 84817, 285969, 72283, 277071, 323374, 344129, 163027,
    237470, 233868, 168504, 104053, 79496, 292118, 286020, 310106, 296657, 305838, 268893, 190939,
    302955, 334935, 271924, 234072, 202973, 310645, 351449, 8259, 96645, 317783, 298782, 218072,
    130757, 245741, 239574, 340101, 283967, 351528, 248444, 304600, 191029, 284832, 317899,
    350355, 281179, 282723, 331134, 306931, 62004, 205307, 73893, 36917, 74092, 62274, 108036,
    108083, 180389, 328571, 264813, 142181, 102069, 224755, 113497, 74637, 332809, 21312, 322749,
    74994, 209974, 172654, 286787, 333523, 321420, 195117, 342700, 126817, 301993, 343820, 301626,
    310857, 263154, 117696, 322912]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [39, 50681, 37277, 63120, 221455, 33529, 170064, 98408, 100665, 144821, 219459, 50754, 119876,
    48311, 232005, 249171, 75622, 85345, 219413, 80258, 237889, 235479, 54968, 34758, 35526,
    219636, 51086, 250768, 63963, 37955, 33674, 117854, 261604, 88733, 120106, 185110, 83209,
    164687, 63849, 34902, 76413, 236554, 104518, 120597, 154154, 10678, 223560, 50921, 177218,
    163395, 1003, 63922, 76612, 219583, 55493, 2267, 249099, 137569, 252914, 68425, 128612,
    262721, 240883, 64699, 222223, 1245, 188680, 63794, 1630, 23406, 323353, 82266, 137928, 42068,
    12165, 41595, 317430, 219782, 165020, 164046, 155115, 303767, 29229, 293907, 340113, 224191,
    243845, 90418, 216136, 4340, 224969, 234871, 84050, 114167, 1510, 10870, 145523, 54582,
    183191, 34520, 38537, 184634, 35886, 80640, 224333, 146900, 170625, 101030, 152733, 28939,
    236866, 65455, 146994, 102434, 11827, 129991, 127810, 215374, 210034, 176427, 58001, 86337,
    152076, 3576, 57383, 222470, 29142, 58950, 225138, 114652, 145027, 340226, 51586, 333536,
    112979, 302622, 121891, 39745, 340028, 14139, 344024, 317466, 227217, 272377, 334398, 351358,
    70555, 54244, 351389, 325390, 259529, 301152, 323497, 174640, 128912, 268870, 311598, 18771,
    18788, 150585, 96715, 349293, 125297, 265596, 315864, 351551, 324638, 234317, 285036, 351557,
    351578, 107807, 308354, 74124, 182815, 117352, 151371]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 22397, 221455, 27910, 33529, 136154, 82106, 30994, 119821, 222119, 249171, 48242, 40910,
    27581, 27706, 222, 22436, 63258, 82058, 48277, 219413, 281, 106, 35517, 377, 83295, 55041,
    261604, 51086, 222166, 185110, 63963, 23888, 10051, 181314, 55493, 75784, 225988, 9789, 39146,
    63794, 38597, 183865, 34902, 38469, 50921, 120106, 236554, 37955, 64066, 55576, 185132,
    190017, 163395, 114167, 1630, 76413, 144453, 183191, 134096, 57070, 147472, 77133, 154154,
    56233, 64699, 64469, 287332, 42017, 207030, 312992, 104608, 271284, 247391, 133995, 11790,
    87426, 129991, 12414, 13238, 227005, 231486, 226587, 14638, 225138, 293907, 165790, 224191,
    39119, 276456, 39745, 224969, 10246, 55605, 22900, 89559, 243008, 159349, 28811, 25104, 65670,
    65210, 76896, 56297, 176484, 24000, 120683, 317430, 188937, 230713, 65439, 226200, 78201,
    57048, 41715, 285194, 202518, 81351, 243367, 104763, 176842, 189042, 76740, 102740, 86337,
    238290, 14374, 260768, 43435, 152197, 59036, 275123, 258877, 340113, 144572, 127927, 93479,
    303926, 347412, 344032, 240465, 211633, 351591, 279921, 5310, 5516, 26174, 272687, 6007,
    278500, 244659, 293651, 340524, 316447, 6156, 146154, 29522, 17827, 351607, 259686, 128912,
    228716, 349587, 284454, 205786, 351628, 133026, 19221, 125248, 234317, 285036, 158790, 351578,
    296111, 218694, 141952, 79953, 308354, 218781, 194551, 133302, 307127, 118778, 136565, 260673]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 50681, 63120, 221455, 136154, 33529, 82106, 30994, 219459, 119821, 224033, 232005, 127144,
    27581, 249171, 91468, 80258, 85345, 48311, 22436, 63258, 130261, 75743, 83295, 33880, 35526,
    249223, 237889, 33674, 88733, 35517, 63963, 225988, 51086, 38400, 185110, 55684, 38596, 28447,
    76413, 38469, 55493, 163395, 120106, 104518, 136214, 63794, 1630, 89411, 37955, 183865, 10678,
    181314, 185132, 155516, 129492, 56233, 63922, 76608, 41215, 144453, 183191, 55576, 223560,
    82266, 137573, 77133, 10122, 64699, 1245, 114167, 63849, 23406, 64469, 80441, 219956, 271284,
    54077, 11230, 127810, 176427, 54518, 164046, 227005, 3576, 252910, 155115, 226587, 14638,
    220236, 29229, 165790, 198335, 243845, 216136, 39127, 250768, 1003, 84050, 154154, 89559,
    54596, 137940, 35886, 42017, 65670, 196260, 224333, 12165, 234979, 101030, 317430, 230713,
    165020, 146994, 11790, 87426, 87200, 57091, 129991, 215374, 210034, 202518, 81351, 135154,
    247522, 132384, 152076, 312681, 57383, 58950, 59036, 303767, 171494, 258877, 340113, 51596,
    333536, 112979, 39745, 347190, 106936, 317466, 233103, 344032, 300663, 272377, 294914, 351637,
    351655, 44646, 5950, 186739, 182271, 29522, 17827, 323497, 7650, 284454, 273905, 124819,
    311598, 96715, 351578, 296111, 107807, 117078, 218781, 339555, 323284, 327020, 109469]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [50681, 37277, 63120, 22397, 29843, 129939, 52716, 27910, 82106, 100665, 34748, 98408, 106,
    50754, 40893, 119876, 249171, 27706, 246958, 48311, 40865, 30005, 80258, 27581, 34758, 48277,
    40912, 219413, 75622, 109580, 35517, 89233, 82058, 22576, 83295, 240206, 119906, 49616, 75786,
    261604, 120106, 236554, 22961, 172713, 185110, 219636, 34902, 127295, 225988, 88733, 498,
    88851, 131064, 134096, 9779, 10122, 103909, 1510, 38597, 303607, 164591, 104306, 100366,
    50921, 293835, 262721, 163395, 243008, 104475, 63849, 219583, 111996, 64066, 86663, 23543,
    87117, 207030, 98564, 121283, 145915, 317432, 219782, 165020, 276372, 57070, 86337, 3576,
    293907, 177126, 128612, 276456, 39745, 340028, 4340, 224969, 77941, 22900, 51321, 81050,
    145523, 34520, 159349, 28811, 35886, 2301, 65220, 146900, 76896, 137351, 147282, 152757,
    152733, 3432, 51230, 162731, 65439, 133995, 152908, 65455, 11827, 129991, 285194, 210034,
    109876, 227005, 14374, 260768, 155115, 57383, 84235, 93909, 225138, 258877, 340127, 198335,
    144572, 308887, 87634, 38081, 66319, 85709, 123154, 36468, 156668, 175843, 243845, 302622,
    39119, 216136, 82725, 59122, 173315, 344024, 317466, 94448, 227217, 272377, 279921, 174097,
    334398, 208029, 278500, 54244, 340524, 316447, 6156, 146154, 17827, 45776, 309145, 287134,
    323497, 174640, 128920, 318628, 351628, 150585, 125248, 322553, 221064, 8513, 315864, 351551,
    324638, 172422, 234317, 285036, 73807, 79953, 308354, 218781, 188259, 351677, 327899]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 90926, 50681, 63120, 75442, 75469, 127057, 33529, 214837, 248687, 221455, 232005, 54382,
    170064, 40851, 377, 83107, 219459, 98408, 33620, 54894, 27663, 30994, 144821, 119821, 214703,
    75622, 54968, 445, 75548, 22507, 102515, 52941, 88733, 232502, 48311, 85345, 80258, 75743,
    98438, 51086, 9443, 249171, 242860, 154046, 99640, 91468, 130261, 27608, 63544, 30079, 109560,
    55493, 35526, 214983, 250768, 54393, 112308, 129492, 223560, 127277, 242964, 211017, 262247,
    38400, 185110, 55168, 76413, 237889, 111599, 664, 200162, 56233, 164687, 33674, 89430, 33880,
    64469, 33834, 1003, 101401, 63963, 134932, 28447, 83369, 10678, 170234, 117854, 249223, 63849,
    37955, 54596, 1404, 1558, 35835, 219636, 183865, 86908, 323353, 10622, 10554, 154154, 49663,
    63922, 127440, 10870, 38596, 89411, 309381, 23159, 82266, 10144, 104518, 120597, 64699, 1245,
    188680, 64044, 23406, 214248, 303363, 175418, 98674, 101534, 49745, 243845, 164756, 10196,
    76228, 76608, 41215, 252627, 164029, 43167, 120683, 215484, 65866, 317430, 173429, 302574,
    11790, 127810, 252865, 227005, 121871, 272958, 293932, 234871, 10122, 34854, 101091, 215139,
    89559, 98532, 114167, 63794, 236617, 23612, 183191, 263192, 137928, 165141, 11150, 137940,
    170421, 35886, 65103, 89644, 25104, 42068, 224333, 54077, 41441, 89509, 2377, 303398, 234979,
    101030, 176406, 152733, 285152, 261843, 85932, 146469, 147304, 165020, 41676, 92800, 170722,
    92238, 121101, 11827, 57910, 88465, 210034, 176427, 83849, 114384, 128190, 226768, 267662,
    135154, 200913, 176520, 203682, 137868, 152076, 130527, 43305, 237314, 155115, 235097, 138158,
    67770, 36383, 122985, 221802, 132047, 110165, 89797, 215866, 284438, 303767, 161765, 195494,
    29229, 84303, 115354, 195376, 333536, 68386, 4758, 112979, 84403, 58632, 68477, 4340, 84050,
    54541, 1630, 92045, 99726, 80640, 23963, 111104, 196260, 146900, 12165, 128054, 25158, 24389,
    337686, 196618, 170456, 82608, 28939, 30405, 152908, 146994, 24454, 11230, 66005, 104861,
    57091, 171294, 270289, 215374, 81366, 25553, 132384, 238290, 3576, 210190, 188826, 31961,
    198237, 243559, 92341, 250469, 110075, 213744, 128366, 3700, 185759, 112703, 57383, 87274,
    78374, 262578, 3782, 170780, 88738, 216025, 58442, 29142, 110186, 50472, 209149, 58950,
    253200, 87282, 266968, 145027, 127877, 165721, 130009, 24652, 4710, 118312, 274882, 83956,
    128549, 66254, 198335, 177403, 297664, 216095, 235712, 177469, 135341, 220371, 14052, 247659,
    216136, 106840, 136781, 57603, 28689, 138345, 347190, 139087, 300359, 81639, 303933, 317466,
    233103, 111733, 202165, 251233, 341075, 16303, 351637, 351358, 90648, 26096, 208218, 313628,
    16945, 70555, 227864, 208252, 157259, 118718, 208281, 309898, 236357, 351389, 313989, 143521,
    270608, 271616, 268472, 217329, 17809, 259529, 348742, 211272, 323497, 187254, 194021, 202881,
    292118, 283590, 273881, 307234, 266270, 350891, 334935, 311598, 18771, 18788, 351693, 220995,
    311766, 194158, 96715, 158475, 351711, 280831, 317783, 265888, 317799, 125297, 265596, 254941,
    312486, 231290, 322564, 88054, 84981, 245741, 86614, 283967, 285017, 317899, 277583, 310679,
    281179, 224999, 292668, 107807, 351723, 269532, 195992, 74092, 108044, 180389, 99875, 339555,
    265692, 214211, 189842, 346145, 274363, 108241, 21037, 175064, 327020, 237587, 97800, 260474,
    47432, 169515, 246477, 246798, 246812, 117696, 221393]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [54783, 22266, 30929, 88421, 119925, 48264, 31125, 170270, 102356, 23330, 91641, 164476, 63576,
    28461, 54830, 164326, 38291, 83209, 10375, 252621, 91770, 219583, 155516, 127144, 40319,
    120299, 181314, 223615, 88441, 9282, 222167, 55684, 64517, 338658, 121288, 65541, 32596,
    164276, 28409, 82378, 104400, 80566, 12238, 207132, 11650, 138022, 25348, 271323, 83930,
    198131, 226151, 63881, 41111, 222223, 111963, 51159, 37595, 104564, 65621, 82533, 321442,
    89963, 114221, 89970, 92134, 120829, 230901, 91977, 171211, 32224, 65896, 222525, 226547,
    183587, 77401, 65455, 51832, 89108, 173258, 263333, 121190, 232695, 198181, 177249, 243886,
    122350, 249479, 32409, 256347, 165674, 68059, 14017, 207341, 297555, 114961, 90418, 283067,
    114992, 165980, 105901, 190531, 351464, 149533, 52301, 186739, 329428, 95105, 314170, 196339,
    340823, 326827, 124904, 298637, 278247, 184083, 279507, 73554, 61637, 169282, 306931, 303738,
    107814, 351742, 73966, 108051, 79999, 108083, 351483, 131316, 195187, 109383]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [34187, 63244, 82106, 132, 136154, 48148, 33571, 22436, 127144, 75680, 85426, 63258, 235656,
    224033, 38291, 83293, 260728, 164476, 28461, 942, 38469, 35353, 136214, 91770, 185132, 40319,
    38710, 51112, 98601, 55684, 250794, 181314, 155516, 54830, 31036, 28409, 242223, 64517,
    104400, 23713, 11650, 138022, 65543, 252910, 32596, 77133, 297371, 321720, 63945, 87370,
    104486, 1196, 302519, 104256, 159039, 89963, 266343, 230901, 56362, 81351, 53416, 281782,
    106002, 51494, 13382, 3888, 220236, 106413, 23792, 340113, 207341, 293283, 39127, 119996,
    22667, 134925, 119740, 137628, 1714, 276270, 82533, 261620, 104980, 224073, 237949, 104655,
    42119, 226535, 132240, 200830, 130483, 147322, 129991, 78238, 232695, 92899, 66658, 153604,
    67803, 243886, 57430, 249479, 29169, 86103, 111305, 165790, 90387, 68414, 297555, 201732,
    25070, 105901, 344032, 300663, 276651, 212208, 322155, 190531, 351655, 330313, 139891, 281540,
    186739, 329428, 182271, 160165, 244810, 337025, 45342, 344129, 310645, 19168, 332422, 73554,
    305714, 351578, 331134, 306931, 306945, 296111, 126158, 351742, 36917, 108083, 349227, 322912]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54783, 22266, 34187, 136154, 88421, 27911, 127144, 102356, 170270, 63258, 251510, 224033,
    75568, 91641, 37553, 83209, 185132, 223615, 215061, 181314, 155516, 252621, 83293, 40319,
    64517, 338658, 88441, 38710, 77170, 130290, 260728, 104400, 104326, 38189, 121288, 271323,
    134925, 100944, 104486, 55684, 242223, 64589, 12238, 138022, 37914, 177212, 25348, 81351,
    92899, 32596, 297371, 1637, 63881, 321720, 222223, 111967, 51159, 38723, 91935, 82378, 238014,
    82533, 206347, 89963, 104980, 114221, 91977, 76581, 171211, 81264, 226535, 226547, 183587,
    77401, 56968, 51832, 132287, 89108, 336793, 24493, 78238, 109848, 173258, 53151, 263333,
    133664, 121190, 138402, 177249, 78268, 234922, 32305, 243886, 256347, 86103, 15482, 165674,
    119258, 68412, 207327, 207341, 297555, 201732, 319156, 190531, 330313, 149432, 52301, 186739,
    329428, 95105, 305316, 316813, 233858, 314170, 340823, 326827, 278247, 73554, 169282, 296111,
    333182, 79999, 351483, 327861, 213460, 109383]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [27469, 30929, 102356, 132, 63244, 75855, 33571, 34758, 119925, 170270, 31125, 704, 309312, 336,
    261604, 48264, 119996, 235479, 219483, 28461, 38291, 83209, 91770, 10375, 31036, 104133,
    214907, 163068, 127990, 250794, 120299, 80566, 22667, 236554, 41113, 63945, 1196, 219583,
    65541, 252910, 266136, 321720, 28409, 222223, 23713, 197662, 302519, 55531, 12238, 266343,
    207132, 226547, 200830, 235756, 121190, 271323, 83930, 3888, 23792, 39127, 198141, 77927,
    1668, 51321, 38723, 242223, 104564, 103962, 145510, 38537, 65621, 321442, 224073, 311033,
    92134, 197906, 230901, 65803, 65896, 56362, 226535, 132240, 185549, 236866, 65455, 131108,
    56968, 147320, 232695, 198181, 66658, 247213, 200943, 316779, 252914, 67803, 122350, 249479,
    29168, 86103, 114652, 14750, 68059, 177056, 114961, 156007, 90418, 136669, 114992, 82296,
    25070, 105901, 291140, 272377, 334398, 212208, 330313, 281540, 149533, 52301, 140099, 244810,
    208391, 132975, 233868, 338302, 196339, 124904, 310645, 332422, 184083, 349293, 303065,
    135801, 61637, 169282, 285036, 350355, 306931, 306949, 351742, 250096, 108083, 188127, 209029,
    85243]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 50681, 27469, 37277, 27482, 75442, 34187, 91362, 132, 127056, 27910, 52716, 33579, 75548,
    248687, 48148, 54894, 119925, 75807, 100665, 40855, 98408, 83107, 170270, 158866, 214907,
    34758, 246958, 102515, 232502, 50754, 214703, 80258, 85429, 48311, 219413, 48277, 75568,
    119876, 261604, 30005, 75622, 22576, 38291, 89233, 119996, 89227, 48264, 22667, 309312, 82222,
    88851, 242860, 9746, 54628, 35835, 80566, 98438, 490, 498, 120106, 224969, 28461, 164326,
    9779, 185110, 232540, 41093, 1003, 279294, 127295, 10122, 127990, 81050, 34902, 197662, 88461,
    164546, 129472, 83479, 10375, 63580, 242893, 64044, 153995, 302519, 49616, 223548, 85873,
    34231, 27608, 36126, 164687, 10447, 134932, 219636, 38597, 23713, 100905, 34520, 31350,
    240206, 146660, 236554, 104924, 104475, 63849, 104564, 164591, 127601, 23573, 1556, 120635,
    1578, 1630, 237882, 323353, 202438, 50921, 147282, 197906, 177218, 262721, 134856, 101091,
    76612, 144862, 236617, 219583, 54582, 279731, 250934, 165158, 159402, 266940, 155225, 224333,
    2377, 43135, 219782, 51230, 293835, 162731, 132240, 130456, 165020, 200830, 185549, 236866,
    56436, 53371, 57070, 198162, 316779, 215798, 43712, 302622, 121891, 54541, 105083, 240883,
    55790, 91770, 28409, 49663, 51321, 103962, 275321, 219713, 89452, 249283, 251045, 236829,
    224073, 118920, 114310, 332940, 2301, 146900, 31541, 12214, 101519, 120923, 337686, 196618,
    30405, 147304, 56479, 80917, 220122, 39333, 232695, 54518, 138427, 164046, 200943, 66766,
    248964, 155115, 106064, 92341, 105376, 58404, 29169, 119278, 293917, 106499, 198335, 333536,
    293283, 216136, 113047, 293932, 25052, 173315, 4340, 1355, 23604, 1196, 137928, 176444,
    173707, 35884, 203317, 261622, 80640, 311033, 104655, 65220, 276284, 28012, 38794, 152733,
    65896, 241673, 198158, 284561, 34973, 152908, 65455, 166160, 236677, 276372, 48692, 200198,
    56545, 181506, 41730, 121118, 171294, 173258, 207419, 191895, 93015, 183285, 203149, 115215,
    13382, 138158, 57383, 201685, 249479, 222470, 84235, 198282, 13545, 87547, 58442, 203347,
    93909, 3888, 68011, 132466, 86103, 87282, 66956, 225138, 114652, 106321, 210000, 42672,
    106425, 146022, 14808, 249402, 238129, 177056, 118394, 122818, 29386, 68458, 220371, 14052,
    128612, 66433, 136781, 340028, 67540, 14139, 138345, 25070, 93479, 105901, 344024, 311934,
    317466, 295216, 69374, 272377, 139540, 139577, 244338, 174097, 334398, 5338, 167234, 263757,
    212208, 233326, 209854, 351750, 161404, 192972, 44360, 329907, 341122, 216928, 162908, 99845,
    5946, 149533, 52301, 54244, 144421, 340524, 217096, 149604, 39766, 271518, 348029, 337025,
    276884, 134704, 237669, 268627, 273853, 174640, 128920, 7692, 168504, 104053, 268893, 318628,
    245459, 204835, 271924, 18771, 351436, 312434, 280692, 245533, 323822, 249957, 351768, 234126,
    198982, 351782, 274086, 351793, 202973, 310645, 150585, 351449, 96620, 349293, 218072, 322553,
    221064, 8513, 8626, 315864, 245741, 344926, 213090, 283967, 35466, 350694, 351816, 169282,
    285036, 351557, 297135, 61910, 175043, 306931, 73807, 79953, 308354, 250651, 108051, 230493,
    188127, 252236, 351677, 274750, 117352, 218929, 246477, 151371, 333679, 310857, 117696,
    329737]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [88362, 246885, 30929, 69, 170064, 102339, 27929, 23213, 75743, 76198, 103395, 130261, 119906,
    214983, 232005, 75680, 54968, 226019, 104133, 75841, 219459, 100706, 75469, 296673, 89430,
    120285, 82266, 144821, 235479, 9511, 23406, 294832, 185187, 223560, 203465, 49584, 297197,
    222223, 37616, 89708, 309381, 183191, 80434, 10304, 170625, 38986, 102434, 43805, 154381,
    84050, 112243, 10870, 37955, 31818, 238169, 184149, 312999, 146582, 121283, 101030, 43209,
    285194, 210034, 197753, 135117, 152076, 3576, 252914, 185726, 43808, 138565, 271323, 131441,
    29229, 121871, 131219, 300248, 68425, 310538, 77792, 195540, 132198, 243845, 68477, 253834,
    178233, 294078, 175975, 291466, 305327, 71382, 300976, 323705, 168429, 107807, 301436, 296210]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [69, 129939, 82045, 106, 170064, 98431, 144821, 76198, 111537, 27706, 27929, 75469, 22507,
    63244, 119906, 219459, 75680, 75786, 214983, 31240, 131064, 163286, 54382, 89430, 77366,
    35517, 224020, 89708, 83295, 103909, 31818, 100343, 185187, 2267, 121283, 86337, 185726, 1404,
    77941, 28151, 34854, 104486, 111996, 28811, 104608, 137351, 226535, 130468, 226201, 130483,
    42311, 281782, 43805, 176987, 68425, 24981, 276456, 77106, 28689, 78812, 106860, 10144, 22900,
    131121, 243008, 23272, 76494, 120506, 159349, 184149, 171247, 50458, 133995, 306090, 37934,
    56968, 92238, 247437, 285194, 112397, 210034, 58764, 85471, 3578, 138496, 250469, 216170,
    87277, 128487, 131441, 121871, 159623, 135341, 24920, 132198, 243845, 68477, 347412, 94448,
    279921, 322042, 253834, 208029, 84533, 224228, 305327, 316445, 71382, 17827, 345175, 344129,
    237468, 248134, 305838, 334935, 351628, 96241, 125248, 351826, 169197, 305153, 301410, 281179,
    301436, 180389, 142181, 256133, 322912]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30929, 63120, 90926, 69, 82045, 52941, 75743, 75841, 75469, 63244, 76198, 22507, 104133,
    170064, 54382, 144821, 219459, 214983, 119906, 54968, 232005, 296672, 163286, 250768, 89430,
    82129, 89290, 242964, 10870, 37955, 112308, 82266, 109560, 99640, 88733, 84050, 2267, 203682,
    235479, 1404, 120597, 222223, 104486, 188680, 23406, 309381, 31818, 237889, 223560, 170625,
    281782, 86337, 152076, 29229, 121871, 68425, 49745, 243845, 90418, 68477, 77927, 82485, 10144,
    114167, 183191, 252627, 238169, 25158, 101030, 176406, 56362, 50458, 226547, 24454, 121101,
    102434, 210034, 3576, 43305, 252914, 271323, 58950, 66197, 154381, 156355, 131219, 159623,
    195540, 58632, 81639, 342764, 279921, 253834, 275185, 71382, 300976, 302892, 237470, 305838,
    268870, 334935, 320444, 18788, 96715, 265596, 73061, 281179, 107807, 296210, 263154, 256133,
    322912]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [88362, 246885, 82045, 69, 170064, 27706, 27929, 76198, 106, 54382, 130261, 119906, 219459,
    75768, 75461, 127094, 75680, 104133, 54337, 31240, 120285, 144821, 111537, 226019, 100706,
    75841, 242901, 181283, 127085, 75786, 297197, 83743, 2267, 98431, 222022, 89708, 31818,
    221467, 99603, 183191, 76494, 185187, 223560, 80434, 312999, 184672, 170625, 35785, 197753,
    281782, 86337, 43805, 24981, 9511, 222223, 64627, 243008, 28811, 184149, 104608, 80855, 56324,
    137351, 121283, 251750, 285194, 112397, 58081, 3578, 200780, 222463, 185726, 43808, 271323,
    191939, 211907, 29229, 300248, 68425, 24920, 203465, 132198, 106860, 291258, 253834, 208019,
    178233, 84533, 305327, 316445, 344129, 168429, 237468, 194030, 107807, 301436, 169408, 274467]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 22331, 34170, 22397, 87, 75469, 219433, 22436, 155146, 246911, 106, 50717, 119996, 63169,
    33579, 40910, 232484, 22576, 54561, 161547, 63258, 202236, 30994, 40855, 100769, 50848, 54988,
    48169, 22528, 83105, 22667, 27673, 172730, 82058, 445, 377, 27706, 9417, 83163, 214901, 75757,
    400, 242817, 75784, 63337, 158897, 9807, 63484, 163395, 63523, 630, 83295, 146660, 40961,
    31152, 215067, 318934, 158949, 88852, 55203, 23330, 164420, 40985, 285114, 63642, 131041,
    76612, 99705, 146819, 265263, 56213, 234846, 120567, 10051, 206082, 134096, 41308, 111575,
    64270, 183021, 170981, 1578, 55974, 76810, 23888, 160527, 76565, 250785, 345738, 55576, 64119,
    23298, 23157, 64686, 183839, 111588, 85394, 55474, 235738, 10220, 109978, 137257, 176318,
    190017, 202438, 103909, 219688, 28461, 314629, 77941, 159340, 10877, 219582, 54582, 31635,
    38535, 80762, 49888, 55605, 54604, 34448, 154154, 120581, 103509, 64165, 23272, 202556,
    243086, 30145, 22900, 247042, 84050, 23044, 86843, 63831, 166109, 171247, 77377, 279745,
    290785, 191846, 11848, 258610, 202591, 201638, 1015, 92045, 159058, 159039, 92555, 243248,
    221544, 311033, 101154, 39153, 323024, 220012, 285168, 12214, 91936, 131813, 128054, 25158,
    90037, 120940, 188917, 290822, 101551, 252688, 120812, 249073, 51230, 188937, 159105, 236677,
    2713, 226200, 247421, 224434, 240818, 104684, 41715, 173497, 57115, 190237, 317103, 285194,
    240365, 236186, 243367, 165561, 77460, 177254, 156104, 289243, 90139, 122056, 185645, 189003,
    15260, 192243, 58030, 226987, 240839, 147535, 232639, 222417, 226888, 181576, 286909, 186220,
    78324, 80725, 261490, 106359, 13658, 146022, 14808, 232918, 67066, 114714, 106456, 340127,
    165790, 223747, 32055, 165088, 123307, 89584, 165181, 85447, 219956, 12051, 119112, 51205,
    102593, 104651, 1833, 284175, 236563, 295075, 78050, 53301, 185242, 131824, 256281, 144899,
    215694, 24000, 252421, 190202, 260763, 271139, 152904, 226731, 57869, 121101, 101190, 263251,
    112397, 191634, 42401, 85624, 102946, 105930, 32278, 181541, 15194, 81384, 15241, 189042,
    25553, 226845, 122903, 197994, 76740, 77008, 147363, 183285, 128246, 290857, 152128, 66692,
    66734, 238290, 114525, 89788, 231760, 260768, 251680, 181590, 122263, 191913, 93752, 181764,
    58885, 106233, 138610, 87286, 200300, 258851, 25726, 3988, 43856, 127879, 166902, 301689,
    224209, 14830, 258877, 211928, 294872, 36429, 190049, 191806, 15533, 106785, 34039, 276456,
    185419, 106840, 67583, 3237, 159349, 165141, 64847, 24328, 225062, 42017, 119756, 112266,
    104608, 92634, 51421, 54652, 207101, 166030, 12229, 137429, 82593, 176484, 146459, 155599,
    30463, 109834, 38806, 247150, 121961, 147472, 314808, 144496, 183893, 226789, 127869, 122112,
    345591, 235113, 267621, 48781, 152169, 152197, 283101, 230102, 59036, 177601, 4014, 226939,
    253253, 176625, 257921, 114684, 84303, 68170, 266126, 12771, 230009, 51596, 24722, 81550,
    4229, 323058, 183685, 297521, 82725, 165954, 115022, 51719, 159147, 165221, 147204, 36136,
    88979, 77270, 65210, 76896, 176406, 112296, 162754, 12551, 57267, 147563, 14416, 145011,
    114567, 84235, 170780, 105480, 43525, 222329, 28693, 330857, 233018, 350005, 317451, 223785,
    69232, 115820, 347414, 344046, 296942, 340472, 15758, 86482, 139252, 286941, 289048, 271367,
    260968, 251237, 282859, 344310, 235203, 177918, 345762, 222739, 107183, 139394, 211520,
    318986, 203295, 107327, 5310, 171848, 280043, 291223, 304103, 5447, 167274, 350999, 84529]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [5611, 237655, 90702, 298053, 329034, 157178, 208218, 298072, 313904, 268044, 276292, 5735,
    330313, 37784, 342384, 84623, 70595, 346686, 281540, 100525, 278508, 6024, 264003, 162113,
    123371, 247880, 345046, 293651, 236357, 351841, 182271, 59376, 29472, 351856, 351874, 341533,
    313979, 17486, 238816, 313989, 228074, 285815, 270499, 351902, 71255, 259426, 100535, 270529,
    309232, 244863, 302706, 351915, 157448, 283289, 328095, 249846, 45245, 149729, 26353, 220656,
    258146, 339895, 206960, 230201, 17651, 222950, 163002, 276884, 314024, 330622, 329046, 208613,
    71711, 299865, 39792, 301036, 196431, 17809, 276946, 45661, 193720, 351933, 124118, 341306,
    71969, 254443, 45930, 289728, 245118, 295737, 326763, 245192, 230261, 187270, 322527, 311001,
    7692, 18343, 317680, 7736, 26697, 283569, 350200, 46281, 249895, 326814, 283590, 275214,
    124676, 72631, 194052, 152451, 257796, 266270, 18592, 190912, 198851, 305838, 187472, 198874,
    18654, 198893, 183442, 351940, 351962, 18704, 150487, 248224, 283703, 273970, 351112, 259942,
    79628, 79633, 214313, 214406, 289881, 217995, 241646, 96620, 315800, 234220, 317783, 61458,
    218059, 277338, 335857, 315052, 306850, 351968, 229022, 53714, 46846, 53740, 301260, 280902,
    317077, 292347, 315892, 266293, 81938, 184103, 305729, 20144, 27024, 317946, 20257, 277669,
    292664, 274235, 296125, 187926, 107869, 304646, 296146, 62139, 218728, 203047, 223216, 33285,
    199292, 351989, 79953, 103317, 293711, 117191, 269540, 292727, 342251, 97574, 248504, 341417,
    347144, 62326, 321594, 342269, 230973, 231117, 274323, 272120, 97677, 201170, 208817, 328122,
    117329, 288614, 97822, 117369, 352002, 315992, 194682, 311398, 344673, 262927, 312945, 74568,
    172500, 21286, 346449, 239985, 180692, 180741, 74686, 352029, 255548, 302383, 229719, 47653,
    288822, 213521, 325265, 180814, 199738, 335467, 260581, 260598, 180979, 223388, 332547,
    352046, 321380, 352048, 109024, 113537, 352065, 352093, 327163, 85218, 323231, 248631, 203128,
    321438, 49851, 33480, 109357, 343990, 85232, 136111, 181275, 109419, 352105, 219349, 200129,
    314481]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [82045, 261390, 54792, 75442, 90926, 22280, 34187, 9126, 246913, 119821, 103384, 75680, 222119,
    219445, 249171, 52941, 22507, 27581, 48242, 54890, 704, 75807, 132, 27663, 54382, 9443, 27636,
    9356, 63244, 22649, 63303, 82106, 99640, 48264, 225988, 85873, 262668, 242964, 214983, 89257,
    31240, 38469, 274767, 131645, 262240, 55168, 35353, 57642, 144453, 247010, 85390, 31442,
    183865, 89430, 185132, 163221, 151923, 27968, 28113, 88925, 64380, 118012, 120115, 127177,
    76228, 738, 252644, 213687, 55493, 38710, 91042, 23612, 23713, 231046, 185110, 41113, 63945,
    80780, 76122, 64044, 104400, 112308, 214380, 10144, 28038, 130275, 104486, 38510, 34301,
    119740, 30199, 248716, 83619, 275123, 1355, 56233, 170303, 243008, 242223, 219656, 104341,
    261620, 104980, 136652, 146935, 2377, 100593, 240333, 101520, 57048, 56545, 243507, 242280,
    181446, 185608, 227005, 258764, 226864, 36278, 58144, 210190, 147903, 92353, 226587, 4580,
    209149, 159248, 128577, 156345, 144572, 183556, 39119, 32597, 164756, 28811, 137628, 209995,
    154169, 224073, 311883, 25104, 112359, 242004, 81199, 171126, 56297, 155582, 24389, 303398,
    337686, 258711, 2496, 43167, 120683, 85931, 65896, 247391, 183586, 42209, 56436, 11790,
    318232, 136227, 121944, 11251, 65503, 24518, 121208, 202518, 57934, 53416, 281782, 92916,
    57214, 98725, 135029, 92964, 111184, 185963, 176520, 122189, 200943, 138158, 93160, 57430,
    207469, 145989, 58930, 48599, 59017, 290661, 42672, 211990, 166433, 112883, 166941, 266136,
    224189, 133820, 135331, 90410, 105836, 3170, 127947, 105901, 98601, 164019, 137662, 11470,
    78102, 127763, 131925, 80469, 271300, 57784, 131108, 56486, 130483, 128147, 11315, 57910,
    81351, 104763, 13133, 57998, 147799, 92899, 138434, 200913, 134015, 14374, 145951, 176591,
    230924, 130535, 250469, 222463, 216170, 2886, 201685, 216025, 166367, 3888, 58990, 215884,
    42592, 3948, 25734, 106413, 266842, 131441, 253337, 66254, 29345, 58577, 160679, 127927,
    92507, 85717, 59076, 68477, 293932, 294008, 303926, 250362, 69300, 249598, 267697, 94434,
    286912, 240465, 351591, 233181, 116092, 253767, 119380, 273127, 5516, 336241, 347726, 216904,
    313628, 272687, 216962, 44718, 162604, 317587, 352113, 320886, 352133, 149604, 285728, 333444,
    95170, 342453, 337046, 146154, 291880, 329897, 349844, 271685, 351496, 228380, 134706, 350401,
    300569, 245103, 254536, 277071, 350570, 46095, 7556, 344129, 84910, 268663, 346968, 228716,
    292118, 18464, 293679, 338051, 334931, 61219, 19221, 298782, 125276, 8448, 350534, 294509,
    282267, 298970, 255154, 301850, 234349, 285036, 331134, 62004, 180182, 319111, 352152, 205307,
    208691, 36917, 85071, 151225, 352170, 108044, 85075, 230486, 103332, 326991, 199445, 352177,
    246391, 74383, 118778, 129126, 246519, 133366, 343637, 74719, 47683, 142473, 142529]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63103, 35265, 234, 27910, 75548, 54862, 63204, 221455, 127017, 80245, 48277, 98387, 111883,
    214703, 232502, 85426, 48148, 109560, 40955, 51086, 152878, 102515, 86802, 76419, 120208,
    33834, 164477, 203534, 120151, 89559, 114167, 241172, 164591, 75911, 197671, 183191, 225017,
    136154, 9789, 242703, 9895, 271056, 77160, 88875, 112238, 30143, 55792, 1157, 38597, 294846,
    191292, 170245, 131744, 78201, 173462, 147322, 105127, 171494, 224969, 104933, 91665, 76340,
    127990, 76415, 176754, 13002, 120665, 2548, 314502, 161581, 80917, 13108, 144985, 136723,
    161296, 241308, 86337, 132384, 15422, 220236, 145715, 106860, 120104, 252656, 39146, 161599,
    170573, 87172, 101491, 249449, 188911, 225861, 225074, 93601, 131797, 241249, 36178, 176776,
    82608, 31757, 252322, 207149, 171294, 25347, 185948, 112210, 24555, 251677, 226768, 88992,
    12633, 130527, 66818, 144784, 58418, 253200, 122367, 225138, 266968, 3007, 78426, 106379,
    115354, 118140, 221643, 118444, 181864, 77851, 313436, 49126, 49142, 160073, 331877, 309451,
    291498, 178725, 90738, 26407, 123859, 231530, 124106, 79496, 321573, 349607, 352204, 295978,
    283967, 306079, 61716, 145331, 246087, 296111, 308354, 108083, 260474, 288757, 21482, 151770]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 246894, 9138, 63103, 50680, 80239, 234, 22365, 35265, 52746, 9256, 34502, 127144, 117779,
    27599, 55336, 75656, 9789, 226069, 152878, 120208, 127274, 104448, 164591, 145500, 55153,
    242875, 75597, 83523, 120151, 144391, 226094, 112238, 99601, 9290, 31076, 9895, 206922, 87370,
    51056, 86879, 230884, 682, 38189, 241159, 215665, 36261, 109560, 75911, 242703, 224020, 55266,
    234876, 38591, 55792, 111996, 23517, 302176, 13002, 77359, 132384, 276495, 43510, 85668,
    78473, 219840, 171494, 67035, 31322, 38291, 64276, 101072, 28382, 101422, 39146, 76340, 63920,
    1059, 231692, 1470, 1196, 87133, 238009, 3269, 173370, 36178, 145915, 66572, 226372, 241623,
    121606, 237298, 128214, 144985, 112424, 161296, 202605, 130523, 176554, 43435, 144532, 2943,
    220236, 219881, 221643, 181864, 59140, 349334, 207933, 276651, 149568, 240616, 351386, 235262,
    251343, 263024, 287168, 26407, 237221, 217760, 128933, 154863, 221054, 306079, 174999]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75376, 22365, 35265, 232007, 85426, 103768, 99563, 111883, 131578, 33834, 214703, 82085,
    109560, 55336, 34502, 27599, 9256, 102515, 127144, 51086, 129882, 40955, 63502, 230842, 63721,
    31322, 31076, 214938, 145500, 114167, 75597, 31231, 63609, 101422, 38189, 225017, 40296,
    76100, 242875, 28392, 89559, 171494, 83523, 9895, 55266, 164477, 91610, 77160, 104448, 55792,
    164687, 76340, 10678, 222249, 247522, 219840, 242703, 88875, 230685, 1159, 231692, 294846,
    49606, 302176, 225074, 120749, 314502, 252322, 173462, 247477, 144985, 202605, 132384, 251622,
    15422, 106379, 260730, 129558, 1059, 64795, 262133, 93601, 98565, 236284, 65350, 36178,
    131744, 82608, 31757, 11290, 207149, 131972, 101214, 171294, 13108, 24555, 241623, 121606,
    153005, 237298, 80961, 284219, 136723, 207248, 130527, 176554, 66818, 42488, 118214, 220236,
    132092, 78473, 211912, 138319, 145715, 118140, 4210, 14045, 181864, 59140, 349334, 177759,
    222732, 327652, 49142, 6007, 352220, 70804, 190635, 140012, 79230, 178725, 284245, 351386,
    284261, 124106, 352234, 289790, 204780, 217760, 79496, 321573, 305513, 265876, 266549, 283967,
    61951, 269532, 346159, 265986, 21482, 352255, 74766, 151770]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [37173, 50680, 22365, 63103, 54862, 75548, 100624, 9311, 103768, 214703, 48148, 9256, 129939,
    222151, 82085, 83141, 232502, 214809, 54905, 9584, 86802, 120208, 102515, 55153, 164591,
    75597, 48277, 242703, 55254, 184812, 28440, 76415, 99603, 76673, 31322, 38291, 75658, 498,
    77160, 31288, 111996, 197671, 241159, 28939, 173462, 86400, 75911, 31797, 252656, 89559,
    241172, 1196, 34902, 87133, 302176, 257599, 293835, 276372, 80917, 78201, 38681, 112218,
    43510, 67035, 127094, 31076, 224969, 234876, 2128, 55711, 10419, 185206, 1151, 30143, 127990,
    1292, 146872, 191656, 155863, 247130, 197410, 171294, 25347, 185948, 114395, 57182, 121606,
    144985, 14255, 161296, 86337, 176890, 13382, 186249, 43435, 251622, 106168, 53183, 111687,
    106379, 68789, 221643, 59140, 78835, 87722, 207933, 276651, 313436, 312184, 160073, 82863,
    308841, 349607, 265876, 153708, 46462, 295978, 283967, 352257, 324636, 306079, 174999, 246087,
    329634, 352276, 308354, 183744, 110966]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 52911, 9107, 246894, 50680, 9138, 52746, 22365, 27503, 80199, 22280, 75549, 80239, 29843,
    22649, 164240, 85322, 127144, 234, 33545, 27599, 128, 156, 23098, 9290, 117779, 231399, 91352,
    198, 34794, 83523, 9356, 186, 9443, 75656, 34502, 225988, 83327, 104321, 120025, 699, 54905,
    145500, 183865, 144453, 738, 213687, 119913, 27968, 614, 279019, 31035, 33567, 100687, 9328,
    55336, 242964, 9844, 127274, 27659, 354, 307412, 274753, 262240, 206922, 224206, 82106,
    144391, 164591, 55153, 87370, 86879, 224020, 48434, 75902, 76340, 38767, 28440, 153566,
    241159, 38291, 234876, 38591, 27847, 23238, 230685, 76228, 23479, 1196, 248716, 767, 258711,
    92743, 101534, 78136, 99640, 48364, 101072, 101422, 55790, 111560, 183522, 63920, 983, 206346,
    2241, 93547, 302176, 195288, 162410, 54085, 258196, 36178, 221564, 302574, 226372, 41482,
    170729, 112522, 185627, 283031, 134015, 25631, 226864, 276495, 114611, 3948, 219840, 144766,
    230114, 200797, 14063, 247660, 32597, 224968, 28113, 1370, 100813, 91774, 155289, 51056,
    55991, 248896, 175458, 1470, 119740, 88925, 31442, 219656, 77221, 65035, 104790, 87133,
    238009, 3269, 171034, 154105, 154218, 65180, 188761, 242004, 41441, 2377, 220026, 173742,
    90023, 203632, 2496, 215665, 41676, 201623, 161573, 102688, 121606, 237298, 57998, 128214,
    135125, 92916, 66658, 15293, 57262, 135029, 112443, 185963, 67686, 293894, 37405, 122189,
    58144, 130523, 176554, 230924, 118214, 213752, 237958, 176926, 106168, 144532, 207469, 223617,
    154324, 2943, 14729, 14750, 48599, 211876, 4693, 42672, 112821, 78473, 303797, 210234, 131441,
    67044, 166925, 128577, 112883, 34014, 4748, 102775, 43000, 159291, 24933, 85717, 59140,
    284580, 284822, 30289, 324887, 333552, 340768, 227108, 110378, 307606, 349334, 320293, 350985,
    5516, 5524, 280143, 167355, 190515, 312184, 214175, 81732, 227904, 197323, 251262, 331886,
    348347, 149568, 160125, 79195, 190661, 313655, 235262, 346006, 352298, 352304, 308753, 45483,
    340552, 193767, 326790, 18499, 228725, 135654, 295812, 60397, 337232, 254757, 352320, 8448,
    141386, 218197, 19594, 218384, 187792, 174999, 352345, 47265, 352367]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75442, 63103, 9126, 35265, 246913, 91362, 27581, 120151, 131645, 219445, 34809, 249171, 222151,
    31240, 120208, 215205, 9256, 138081, 36278, 219881, 105901, 54890, 55266, 57642, 112238,
    104946, 130275, 120321, 55792, 34301, 111996, 23517, 185132, 90975, 81100, 173370, 215628,
    266403, 171126, 131390, 145915, 43135, 58740, 258750, 227005, 161296, 202605, 105192, 132384,
    57488, 314586, 171505, 166941, 266136, 144572, 133820, 135346, 250362, 300793, 266172, 95170,
    26407, 351496, 352379, 352392, 298782, 257818]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [40280, 91362, 232080, 326, 248687, 169962, 27681, 91801, 22466, 22606, 120151, 34781, 86292,
    34809, 91467, 120208, 235651, 1604, 81056, 27622, 50827, 49574, 236601, 191700, 9256, 55266,
    1378, 10419, 104946, 120321, 23369, 41190, 1316, 247036, 38192, 11145, 265767, 90975, 173370,
    266403, 39176, 171112, 262130, 171126, 57662, 13008, 252971, 153301, 145915, 43135, 247477,
    242319, 284206, 57243, 105192, 289288, 314586, 219881, 118363, 297650, 171505, 122516, 135346,
    101849, 250362, 344234, 192850, 186859, 291602, 149658, 95170, 59458, 352379, 352392, 257818,
    240698]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [119849, 90926, 35265, 246913, 326, 27681, 169962, 129379, 22606, 40930, 197602, 86292, 34809,
    91801, 219445, 27622, 236545, 1052, 236601, 38192, 207117, 191700, 58740, 9256, 55266, 75954,
    10419, 55792, 80791, 34301, 91905, 1099, 1316, 41404, 76648, 203850, 78033, 11584, 171126,
    57662, 192096, 128014, 131390, 153301, 43135, 247477, 202605, 105192, 132384, 57488, 289288,
    314586, 297650, 171505, 135346, 181883, 344234, 300793, 330277, 186859, 311632, 291602,
    285742, 6930, 352379, 352413, 257818, 240698, 97114]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [37173, 164313, 91370, 27681, 41015, 9126, 246913, 129939, 63103, 235651, 120208, 249171,
    222151, 1604, 252325, 104946, 231718, 38192, 1378, 10419, 41190, 34301, 81056, 23517, 85390,
    90975, 81100, 155863, 173370, 284206, 191700, 15265, 138081, 143354, 106380, 38911, 118363,
    266136, 144572, 133820, 221643, 135346, 207933, 276651, 266172, 240698]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [261390, 9138, 35265, 40771, 52746, 75442, 22365, 80199, 90926, 22280, 27599, 119849, 246913,
    80239, 91352, 9186, 219445, 22606, 22649, 22507, 186, 34794, 704, 91397, 27581, 55336, 33567,
    249171, 127144, 9443, 9256, 27622, 131578, 9290, 54890, 9356, 83523, 9328, 225988, 31231,
    214863, 109560, 314613, 242964, 145500, 9584, 38469, 63244, 242703, 31240, 226094, 38189,
    222249, 31322, 63502, 51056, 100687, 31084, 55266, 34809, 151923, 101072, 1421, 76228, 76340,
    224206, 82106, 9895, 55153, 23664, 104448, 250446, 183865, 99601, 55493, 76677, 99640, 242875,
    91019, 120321, 111560, 164687, 80791, 10678, 89359, 129509, 252606, 120436, 51139, 230685,
    86879, 88925, 114167, 155474, 112308, 48434, 28113, 265803, 38591, 101422, 87370, 91042,
    119740, 104400, 252627, 185132, 128014, 226348, 120115, 224968, 89906, 55792, 63920, 231692,
    34301, 38767, 23479, 30199, 248716, 219656, 93547, 25104, 2377, 171126, 24403, 258196, 57048,
    247477, 241623, 135125, 219840, 314586, 131857, 215908, 171494, 67044, 28329, 4210, 24933,
    164756, 56233, 39146, 24298, 41404, 238009, 2241, 104980, 302176, 78033, 41441, 11584, 195288,
    232410, 258711, 36178, 234979, 78134, 314502, 170729, 81306, 243507, 316381, 131972, 57910,
    315120, 121208, 13108, 202518, 53416, 121606, 153005, 13133, 58740, 92916, 57214, 258750,
    66658, 92964, 111184, 227005, 134015, 99749, 202605, 258764, 25589, 132384, 276495, 200943,
    163528, 15331, 4581, 207469, 145989, 154324, 206457, 48578, 220236, 78473, 297650, 171505,
    200793, 166941, 147429, 24125, 159291, 181864, 32597, 324887, 35353, 51649, 155289, 98601,
    1059, 1470, 91909, 65035, 80822, 3269, 48490, 137662, 215220, 156061, 276283, 65256, 236195,
    101520, 43135, 82608, 66572, 41676, 41482, 65993, 130483, 25335, 42281, 65533, 207149, 303847,
    12485, 243203, 57182, 24555, 102688, 237298, 138434, 135029, 200913, 337518, 188725, 105192,
    122179, 176554, 66822, 230924, 42488, 36375, 85668, 50472, 175789, 326528, 114611, 196841,
    3948, 171406, 48623, 135331, 300260, 293932, 25053, 161878, 307606, 69300, 265477, 205746,
    198375, 186435, 312015, 350985, 300793, 5516, 330277, 312184, 197323, 79125, 162604, 348347,
    352113, 79230, 195727, 284245, 160165, 311632, 285728, 235262, 346006, 309932, 251343, 270607,
    290583, 193484, 352298, 316451, 204627, 352304, 324367, 348139, 155431, 351496, 350401,
    161499, 276983, 350640, 352234, 124330, 289790, 332909, 7628, 217760, 301809, 352417, 60397,
    60401, 352320, 96689, 316590, 245741, 266549, 332520, 337382, 351302, 205307, 248472, 347510,
    97539, 269532, 195992, 141993, 180310, 328625, 197494, 151225, 288757, 118778, 175149, 117420,
    265986, 21482, 352440, 27214, 352255, 74766]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [75376, 37553, 34187, 129379, 232007, 48242, 103384, 129944, 31035, 54382, 119947, 230842,
    85426, 274767, 197602, 63721, 262660, 33834, 102515, 326, 51702, 104486, 40338, 40955, 85337,
    88875, 28392, 91774, 63963, 1306, 252322, 181446, 263423, 77160, 1279, 1091, 294846, 240241,
    92743, 11251, 279791, 156345, 121857, 127161, 99579, 28038, 64699, 242223, 129468, 1630,
    92566, 154105, 221535, 49606, 11548, 262133, 215650, 308650, 303398, 43167, 161639, 31757,
    56486, 24518, 65543, 242280, 104763, 284219, 136723, 176520, 247522, 132092, 166433, 118140,
    224189, 281494, 133840, 327652, 44332, 216904, 6007, 352220, 70804, 320886, 228380, 140411,
    300346, 204780, 263133, 84910, 18364, 79496, 282267, 260568, 74732, 352449, 142473]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 52911, 9107, 50680, 29843, 246894, 27503, 37553, 232007, 129944, 129379, 119913, 234,
    164240, 40930, 231399, 34502, 236545, 144391, 86292, 614, 85322, 23098, 197602, 89342, 279019,
    213687, 169962, 198, 326, 75656, 274753, 85337, 206922, 75954, 1091, 236601, 133633, 92743,
    221564, 77359, 185627, 121857, 28345, 200888, 48364, 234876, 91774, 1052, 75902, 1196, 1316,
    76648, 738, 154218, 188761, 192096, 173742, 162410, 57722, 247344, 302574, 128214, 284219,
    283031, 67686, 144532, 36412, 2943, 265317, 211876, 112821, 303797, 275123, 224189, 102775,
    135346, 284580, 133840, 344234, 167355, 331886, 186859, 295541, 316564, 152634, 19594, 73311,
    174999]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [75376, 37553, 34187, 129379, 232007, 235656, 164240, 129944, 40930, 131700, 54382, 127274,
    144391, 230842, 86292, 40317, 614, 89342, 112040, 119947, 63721, 33834, 197602, 56204, 169962,
    206199, 85426, 102515, 326, 354, 75954, 85337, 28392, 252322, 134318, 40955, 28345, 206922,
    200888, 77160, 55905, 104486, 63963, 1279, 1091, 117998, 10090, 236601, 294846, 240241, 92566,
    221564, 284219, 31923, 159126, 263286, 263423, 121857, 85322, 127161, 99579, 83307, 48364,
    88875, 28038, 64699, 1052, 173184, 242223, 129468, 1521, 221535, 188761, 242258, 54077,
    211975, 262133, 192096, 247344, 162670, 38966, 161639, 87201, 104670, 81342, 102668, 42425,
    176520, 247522, 290809, 181552, 112821, 309743, 303797, 118140, 221644, 281494, 289230,
    133840, 177672, 344234, 262425, 331886, 6007, 352220, 256582, 140411, 300346, 263133, 79496,
    136838, 307320, 303079, 152634, 338965, 151125, 286496, 352449, 246600, 142473, 21703]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 52911, 9107, 50680, 246894, 34187, 232007, 91362, 234, 164240, 198, 117779, 131645, 34502,
    614, 279019, 213687, 75549, 274753, 83327, 48264, 144391, 262240, 127161, 75656, 27968, 682,
    206922, 234876, 51702, 1196, 92743, 2496, 221564, 77359, 85931, 185627, 263286, 48364, 28038,
    91774, 104486, 31442, 738, 23517, 154105, 154218, 188761, 173742, 57722, 303398, 127763,
    215665, 128214, 15293, 57262, 185963, 67686, 36412, 2943, 265317, 211876, 159248, 279791,
    112821, 303797, 67035, 128577, 266136, 144572, 224189, 284580, 167355, 216904, 331886, 149568,
    298782, 125276, 8448, 316564, 152634, 19594, 73311, 174999]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8, 37173, 246894, 50680, 9138, 22282, 52746, 22365, 91370, 129939, 75549, 75442, 9126, 128,
    22649, 222151, 9311, 246913, 63103, 9290, 75656, 117779, 242966, 214982, 55254, 9734, 55153,
    242703, 274753, 249171, 75597, 127274, 75807, 144453, 738, 27581, 104321, 120208, 85390,
    164591, 103384, 197671, 28440, 34902, 111996, 153566, 225988, 63303, 33861, 23517, 31076,
    83327, 48277, 87370, 241159, 38291, 104946, 127990, 1196, 48490, 66572, 131522, 201623,
    224969, 130275, 63920, 23612, 65035, 81100, 206346, 336156, 237949, 302176, 43167, 226372,
    183586, 131108, 161573, 31909, 36261, 159248, 67035, 266136, 234876, 31797, 55713, 28382,
    1151, 80780, 55790, 41190, 1440, 31442, 1292, 104400, 137584, 87133, 90975, 104980, 155827,
    271300, 28945, 2576, 103566, 147197, 121606, 198181, 185608, 14255, 185963, 106024, 67686,
    276495, 156168, 58144, 294979, 230924, 186249, 143354, 138158, 202666, 58364, 43510, 249493,
    262549, 66956, 3948, 106413, 131441, 230114, 144572, 34014, 209210, 133820, 221643, 58577,
    67395, 209827, 14063, 66433, 59140, 24215, 115669, 156837, 307606, 349334, 250362, 207933,
    70140, 276651, 266172, 263757, 5516, 352472, 178252, 224228, 352487, 336241, 216904, 32780,
    227904, 17070, 293734, 82863, 308841, 196471, 18464, 154863, 135654, 337232, 204835, 286088,
    153708, 254757, 249957, 319661, 345634, 295978, 298782, 125276, 8448, 301241, 84981, 19594,
    19601, 283973, 218384, 174999, 351578, 326904, 277611]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [54796, 34187, 29843, 704, 219445, 82045, 89247, 235651, 27663, 9254, 219496, 9443, 27624,
    31240, 88925, 23713, 99603, 104486, 25104, 314741, 65896, 130483, 163567, 82106, 102515,
    99640, 10419, 185206, 28151, 243008, 76122, 81056, 248716, 219656, 145523, 144002, 176444,
    191656, 276372, 92916, 190157, 92964, 250959, 36278, 13382, 24625, 43581, 15482, 278720,
    166941, 183556, 284654, 112500, 57623, 105901, 78835, 273127, 292118, 146636, 279533, 262570,
    282267, 283967, 352257, 324636, 246087]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [80239, 40264, 85322, 164240, 29843, 231399, 83523, 41015, 219496, 614, 33567, 235651, 104151,
    89247, 86879, 9328, 55336, 27599, 82106, 354, 48434, 160922, 243056, 1604, 219656, 41676,
    287089, 170729, 130483, 99640, 9443, 1378, 10419, 112248, 10448, 88925, 81056, 983, 238009,
    2241, 65182, 191656, 80855, 261834, 221564, 252325, 57998, 250959, 13360, 118214, 213752,
    106380, 4748, 29345, 284824, 30289, 112500, 110378, 5524, 331886, 318786, 326790, 320418,
    324636, 187792, 47265]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [80239, 164240, 704, 35265, 82045, 219445, 145500, 614, 55336, 9328, 9256, 31240, 86879, 183865,
    185132, 27599, 82106, 83523, 9443, 48434, 104486, 76228, 99601, 65896, 41676, 170729, 99640,
    56233, 34301, 88925, 248716, 215205, 238009, 137662, 221564, 257599, 130483, 92916, 92964,
    36278, 118214, 15482, 78473, 166941, 181864, 30289, 105901, 78835, 300793, 331886, 292118,
    150438, 350534]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [80239, 54796, 40264, 231399, 29843, 82045, 37829, 219496, 197572, 41015, 33567, 235651, 89247,
    55336, 27599, 104151, 113812, 185206, 294859, 314741, 65896, 130483, 160922, 1378, 1651,
    10419, 112248, 81056, 287261, 191656, 80855, 184674, 65244, 261834, 221564, 276372, 252325,
    185993, 13360, 43581, 106380, 278720, 4748, 112500, 106965, 318786, 245572, 283967, 352257,
    324636, 47265]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [39, 22280, 22329, 90926, 34187, 27599, 54382, 248687, 106, 22436, 232007, 30994, 224033, 63244,
    163390, 9356, 119821, 27663, 54890, 91468, 100783, 136154, 111883, 75743, 258500, 83523,
    22649, 22507, 63258, 127144, 704, 445, 249171, 48169, 85426, 109560, 33834, 102515, 40955,
    99640, 377, 63523, 314613, 271056, 242964, 104210, 83295, 86008, 230842, 214983, 607, 54393,
    80450, 214938, 151923, 55203, 200162, 34809, 211019, 120115, 76100, 38710, 38469, 104486,
    63963, 164717, 127440, 119740, 88925, 56233, 1603, 1279, 63831, 1306, 104400, 294846, 144453,
    112308, 23298, 197435, 54596, 86708, 98601, 76340, 76608, 247042, 64044, 183865, 176310,
    185132, 83619, 55493, 202436, 197689, 48264, 1059, 100248, 155474, 89123, 170303, 164687,
    35835, 89559, 55684, 114167, 38767, 99958, 85394, 28392, 101414, 34301, 224206, 84050, 41113,
    159340, 104448, 63794, 188692, 51649, 10144, 1404, 127347, 85915, 34854, 34448, 28113, 88875,
    51139, 164756, 54628, 1355, 155582, 343843, 122853, 185948, 121559, 104875, 81351, 130059,
    64699, 164029, 92566, 215256, 65670, 271284, 65210, 54077, 34373, 211975, 275798, 225074,
    56297, 128054, 241249, 236853, 256281, 225097, 226348, 36178, 176486, 234979, 215694, 82608,
    249330, 2075, 41482, 34972, 31757, 155899, 56968, 226200, 161581, 252322, 226212, 11790,
    87426, 166218, 24476, 38649, 11302, 131506, 11341, 202591, 101055, 235791, 42372, 50649,
    262681, 166277, 104008, 165550, 165561, 156104, 181446, 134007, 258764, 66092, 132384, 137868,
    130527, 78473, 84303, 83956, 171494, 28329, 66254, 118140, 165790, 156345, 42826, 90410,
    24933, 49745, 118444, 153981, 261749, 293922, 77133, 77160, 154154, 165141, 181477, 276270,
    159039, 243248, 1755, 215232, 34360, 89963, 196983, 49606, 104980, 41512, 197719, 25104,
    109920, 137409, 236195, 284398, 41441, 262133, 215650, 56304, 31722, 101534, 43135, 120683,
    170685, 146597, 128088, 290785, 155553, 152908, 240826, 104861, 28555, 173497, 215338, 57910,
    11352, 42401, 202518, 243367, 53416, 24555, 77500, 58740, 284219, 138434, 276351, 111184,
    88992, 176520, 247522, 147551, 105192, 190258, 200943, 238290, 237314, 101711, 42488, 226587,
    51511, 339094, 216013, 221830, 231514, 224106, 3888, 86103, 93932, 138922, 48787, 132092,
    127877, 223727, 276414, 106379, 66197, 23792, 136288, 131466, 343902, 177033, 166433, 278615,
    340113, 121871, 122516, 211427, 297555, 34047, 39127, 251179, 106840, 128651, 58668, 28689,
    14163, 48987, 3237, 287332, 119756, 226527, 261286, 2609, 50449, 226535, 92238, 130483,
    275283, 13108, 247477, 102690, 111653, 57998, 147799, 207248, 106002, 200913, 127869, 37673,
    232639, 35399, 102740, 222417, 122179, 316779, 211036, 145951, 308860, 248922, 2754, 222438,
    250469, 143364, 110075, 138158, 191911, 66879, 32366, 3700, 15422, 181766, 34579, 112703,
    177338, 48725, 223691, 84240, 257619, 67947, 49636, 232755, 114594, 196841, 200300, 261301,
    284438, 220236, 173565, 123017, 301689, 263476, 51586, 135331, 14045, 237343, 82712, 48932,
    12933, 137662, 138005, 152117, 198162, 235084, 4515, 78374, 101760, 145989, 37439, 49708,
    13558, 50472, 326528, 48599, 230102, 136274, 249528, 94301, 222626, 156826, 347980, 326596,
    352511, 113083, 211483, 263512, 115771, 227145, 274780, 244035, 69300, 347414, 344032, 94442,
    350966, 87746, 32670, 139287, 103043, 333772, 281813, 260968, 148555, 139326, 312026, 272518,
    333796, 161356, 349362, 212175, 306423, 315296, 119380, 202810, 182036, 244393, 351637]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [308965, 352512, 222856, 330277, 90702, 44582, 352528, 313628, 79074, 190531, 351655, 330313,
    254012, 49142, 352550, 227935, 279161, 272687, 79125, 320876, 317587, 94851, 317609, 295459,
    6007, 191307, 352220, 44811, 352113, 344094, 29460, 140012, 345046, 293651, 320886, 79230,
    316898, 182271, 296543, 149604, 285728, 341533, 267070, 103663, 196865, 337027, 330577, 90761,
    44913, 123534, 352566, 45180, 71448, 135484, 291919, 123717, 289478, 228243, 149753, 193445,
    287869, 258154, 17579, 17600, 352292, 193497, 6728, 6747, 233684, 306582, 222001, 309084,
    6844, 217329, 351496, 304307, 17809, 45578, 276946, 7173, 211272, 280482, 144367, 167967,
    128867, 124031, 352585, 236415, 124106, 350640, 140527, 289656, 323715, 291952, 214064,
    284718, 350568, 7556, 245219, 84892, 204780, 213955, 84927, 46184, 316813, 72517, 79496,
    96004, 161024, 326814, 60342, 323781, 275214, 202917, 266270, 60397, 314170, 18699, 273905,
    265876, 311598, 60587, 320439, 310668, 352603, 352204, 46462, 232461, 241646, 61380, 183498,
    183113, 205838, 96689, 352612, 317783, 279355, 280873, 46670, 277344, 125297, 141293, 280888,
    326402, 218101, 221062, 53740, 326316, 307320, 8586, 206892, 150824, 283948, 331800, 313141,
    141365, 264562, 86615, 282267, 283967, 282284, 303209, 191029, 310327, 347334, 221227, 169372,
    187870, 187873, 293788, 350365, 205249, 351578, 61951, 126083, 296111, 274235, 296125, 319111,
    333639, 304661, 189778, 20328, 352624, 187994, 347510, 97539, 180267, 133242, 239719, 195992,
    326933, 352647, 151278, 342251, 108044, 321594, 103332, 230963, 191528, 194551, 282451,
    346159, 324475, 189885, 234619, 20981, 210821, 230536, 315973, 349227, 288729, 352661, 311398,
    286592, 126350, 201443, 352673, 269704, 74522, 246477, 288757, 242625, 352699, 307154, 108803,
    264904, 108833, 275012, 229719, 85190, 52428, 223341, 21482, 325265, 305189, 246581, 74722,
    277760, 352449, 319831, 302459, 142473, 27214, 40660, 151704, 142529, 265019, 260639, 352255,
    74739, 279619, 80037, 151770, 194921, 292936, 352046, 337645, 213584, 278403, 80100, 109281,
    343820, 22004, 75224, 188534, 344984, 278459, 275044, 248888, 129350, 343693, 22106, 321783,
    113742]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [75376, 29822, 50681, 75469, 63120, 37553, 90936, 27547, 127057, 214837, 221455, 49490, 33529,
    129944, 40851, 48311, 127277, 75680, 172730, 99563, 31036, 119849, 206201, 27622, 54830,
    235656, 80245, 54561, 85367, 9443, 29899, 214703, 129857, 52941, 27672, 22606, 75548, 63484,
    630, 98438, 35526, 260691, 40319, 111063, 242860, 297371, 31176, 100944, 33880, 99579, 91610,
    56073, 246992, 158899, 242223, 89275, 28038, 55817, 237118, 76375, 191292, 183191, 247008,
    181314, 104256, 88441, 76543, 175418, 82266, 28447, 37953, 309381, 35361, 237889, 181349,
    129492, 211732, 77170, 87370, 23044, 1159, 241174, 41215, 10090, 10678, 240241, 303363,
    252627, 83307, 249223, 91040, 1220, 76122, 38596, 35391, 40338, 38189, 131080, 234871, 104933,
    101401, 129558, 100960, 10477, 152023, 236617, 23612, 55427, 55591, 28719, 101091, 30143,
    215139, 113796, 76228, 266016, 89411, 23406, 86908, 206347, 221535, 43167, 215480, 173429,
    171261, 240355, 25553, 76993, 203772, 236898, 177403, 333536, 207341, 39741, 243845, 136781,
    40574, 4340, 1003, 31289, 80480, 260728, 55974, 41191, 202556, 1282, 85447, 82533, 65103,
    89644, 81116, 102420, 43116, 176448, 314641, 308650, 90037, 101030, 261843, 65866, 85932,
    138022, 146994, 173462, 226399, 25348, 112059, 128190, 105110, 128221, 81366, 226768, 92899,
    80708, 36225, 58061, 185957, 76736, 153604, 293875, 115110, 152076, 163528, 252910, 51494,
    209295, 130535, 80725, 67770, 185759, 226603, 111305, 29229, 215909, 138319, 145715, 119781,
    112911, 91136, 4758, 272958, 77851, 58632, 43789, 25032, 113047, 201732, 67583, 220387, 99095,
    134925, 40414, 225842, 22844, 63922, 1245, 1630, 117998, 219656, 35870, 165181, 99726, 155621,
    138364, 154254, 318944, 203648, 185875, 196260, 65256, 242258, 89509, 181413, 303398, 185510,
    54428, 176406, 197947, 243430, 317430, 12345, 48405, 164970, 37914, 121003, 146465, 230713,
    188796, 40446, 11230, 121101, 183627, 197760, 65503, 78238, 185594, 197730, 215374, 263333,
    285147, 307431, 236885, 138402, 251677, 78254, 242326, 105127, 78268, 122060, 13162, 267662,
    40497, 253022, 276223, 156157, 226888, 203141, 303125, 88496, 66818, 236308, 198237, 352714,
    100406, 2824, 338079, 25734, 118312, 30486, 130550, 138257, 128549, 115354, 222321, 177040,
    177056, 263423, 112979, 84401, 3157, 216124, 94125, 32596, 43047, 185834, 133840, 25983,
    118490, 216209, 262764, 238414, 78911, 334720, 207694, 233103, 300663, 87733, 186340, 204005,
    339175, 341075, 294914, 154689, 149404, 149432, 273457, 118718, 220610, 101989, 186739, 94903,
    329428, 153837, 160165, 338681, 351389, 291638, 307821, 302688, 123612, 178916, 270626, 71484,
    301053, 337549, 149875, 135544, 352732, 84809, 273635, 135552, 18385, 315690, 254668, 153422,
    163255, 293693, 326827, 254941, 306842, 282239, 260086, 324601, 351220, 318843, 172288, 88054,
    316861, 352736, 351288, 79882, 47313, 81969, 224999, 277611, 329634, 223973, 351723, 194493,
    286503, 269532, 107907, 205350, 327978, 343545, 352755, 126203, 205870, 74175, 99883, 234439,
    265692, 264813, 142181, 108280, 20800, 352771, 191548, 130973, 297261, 246812, 109383, 117696,
    310524]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [54783, 40771, 9126, 251510, 127017, 102356, 88421, 85345, 201521, 232502, 219459, 151910,
    75622, 158869, 234822, 109545, 9425, 252621, 117854, 38400, 37882, 76565, 235953, 40985,
    64589, 63183, 63204, 33620, 54968, 9766, 154006, 91935, 338658, 35684, 130261, 103769, 23664,
    104429, 38723, 188680, 63849, 64517, 156034, 117980, 316999, 252865, 203682, 112629, 68386,
    68412, 82078, 91571, 246962, 82311, 54541, 80780, 111967, 230685, 51159, 38510, 129468,
    215092, 38932, 82378, 104352, 238014, 243223, 221544, 114221, 170549, 263311, 2377, 145540,
    159408, 92800, 200840, 121067, 56481, 51832, 132287, 57026, 82633, 127810, 38690, 200858,
    114384, 176813, 92916, 66074, 114474, 156190, 51927, 13412, 235097, 235548, 57383, 177469,
    15512, 132608, 347644, 278907, 207585, 303933, 148597, 26220, 274799, 190684, 239023, 273881,
    352797, 134542, 27053, 326890, 107807, 333182, 74071, 175310, 221393]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [37184, 82106, 251510, 35265, 33579, 246911, 129934, 63183, 9362, 63204, 201521, 35353, 86652,
    22576, 22610, 9807, 129882, 130026, 9425, 103790, 76565, 252621, 109522, 197602, 88852, 40985,
    75902, 35684, 80441, 103769, 237274, 219688, 190017, 219445, 10122, 41375, 55792, 38745,
    82225, 104352, 219956, 80199, 119824, 80762, 80780, 23664, 76433, 10220, 91935, 64517, 41404,
    206082, 161264, 207064, 117980, 263311, 266343, 177269, 215756, 240839, 13412, 3669, 147982,
    22900, 243015, 129468, 248716, 89359, 80822, 159058, 12051, 154104, 266940, 221544, 104594,
    42017, 119112, 261396, 170549, 185465, 232687, 53301, 146935, 2377, 145540, 252421, 77379,
    56481, 57026, 191688, 11290, 82633, 114326, 121208, 200858, 114384, 281782, 153005, 234922,
    92964, 185971, 13679, 4065, 127917, 156731, 207585, 233048, 321670, 139252, 340273, 15900,
    26049, 314685, 26220, 262425, 282591, 59376, 190684, 296558, 134706, 71961, 344129, 262462,
    326890, 246066, 331134, 239745, 352177, 352815, 110870, 195188, 126856, 260673]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [54783, 40771, 251510, 102356, 129934, 88421, 85345, 35265, 158949, 129882, 232502, 33579,
    158869, 160454, 109545, 209079, 9362, 22610, 37883, 252621, 117854, 9425, 86652, 35353,
    152857, 103769, 197662, 35684, 63183, 130261, 111967, 91935, 104352, 338658, 25085, 10122,
    23664, 75902, 55792, 51159, 129468, 64517, 206082, 219956, 117980, 316999, 238066, 177269,
    66074, 156190, 185651, 68386, 89342, 243015, 37942, 10658, 80822, 243223, 266940, 221544,
    114221, 261396, 207064, 185465, 263311, 146935, 145540, 290412, 92800, 56481, 51832, 132287,
    54436, 57026, 247150, 131185, 114326, 88465, 133664, 213791, 114384, 241217, 156575, 252865,
    147837, 234922, 215756, 240839, 101633, 3669, 203781, 42497, 147982, 15512, 303868, 132608,
    156731, 291053, 278907, 207585, 303933, 341025, 233048, 26220, 162066, 274799, 282591, 190684,
    289834, 352797, 352818, 134542, 27053, 326890, 331134, 342934, 74071, 337457, 126856]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [54783, 82106, 54792, 9126, 246913, 127017, 251510, 33579, 35265, 246911, 85345, 109545, 35353,
    201521, 54968, 80258, 82078, 9362, 9425, 63458, 40985, 80441, 235953, 9766, 91770, 104429,
    76565, 64589, 154006, 130261, 64517, 303595, 63204, 10122, 23664, 41375, 104352, 266343,
    120763, 316999, 127810, 252865, 240839, 112629, 235097, 68386, 246962, 82311, 120597, 80780,
    55792, 38510, 134932, 76433, 156034, 243223, 266940, 117980, 146935, 2377, 82633, 88465,
    114384, 281782, 92916, 234922, 92964, 66074, 176591, 13412, 128366, 177469, 350752, 3200,
    105901, 278907, 341025, 94522, 340273, 139891, 281540, 344129, 268893, 88128, 331134, 274363,
    126856, 260673, 221393]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [75376, 40771, 80199, 34170, 35265, 37553, 87, 82106, 40851, 219445, 129379, 82058, 91397,
    235656, 129944, 91352, 9443, 172722, 55336, 27622, 99563, 54561, 119849, 129882, 52941, 22576,
    22606, 119947, 119996, 33579, 9256, 63169, 161547, 131578, 246911, 28345, 236754, 103790,
    89227, 27636, 9879, 55266, 40985, 31084, 91521, 88852, 40319, 145500, 85337, 63721, 136613,
    40910, 197602, 99579, 164477, 131041, 242223, 252567, 190017, 33880, 23286, 250785, 10678,
    219688, 183021, 222249, 85555, 170330, 35353, 80762, 56213, 28038, 10051, 56073, 38189,
    275108, 252606, 87370, 39146, 91665, 54036, 215139, 1421, 55792, 1091, 10220, 41215, 23272,
    160527, 64119, 134096, 234846, 91019, 111575, 55991, 55819, 76419, 82225, 120456, 40338,
    275092, 252627, 120397, 23664, 1220, 91905, 89411, 219582, 37953, 10090, 89359, 240241,
    192243, 134318, 211368, 265803, 49888, 120321, 76810, 175458, 52989, 1081, 38596, 248716,
    117998, 41404, 181314, 89716, 221535, 93547, 104684, 99659, 81342, 121208, 153005, 177254,
    128221, 81366, 25553, 227005, 148143, 191996, 215908, 171505, 263423, 36429, 281494, 36484,
    84007, 113070, 1003, 55605, 120436, 230685, 76228, 30199, 219656, 175561, 206082, 159058,
    85447, 11169, 219956, 12051, 155621, 104807, 170446, 156061, 42017, 314641, 144145, 308650,
    266343, 98565, 81206, 90037, 252421, 190202, 314502, 232025, 65503, 65007, 147770, 303847,
    121191, 129643, 42425, 241623, 13133, 78254, 337518, 92964, 240839, 77008, 147563, 276223,
    192149, 176554, 163528, 223679, 134284, 309743, 173578, 166902, 211912, 138257, 127917,
    166941, 263103, 32055, 177056, 52121, 4210, 323058, 248748, 207331, 160679, 43000, 209827,
    84401, 3157, 166663, 314893, 30307, 67583, 83307, 224968, 134925, 243084, 41191, 100960,
    38745, 129468, 203850, 11439, 80822, 165181, 1737, 221544, 104594, 119112, 318944, 161246,
    104655, 11548, 215413, 232687, 242258, 295075, 53301, 2377, 13008, 128014, 288940, 144899,
    101551, 25204, 43167, 191824, 83815, 230713, 183586, 161639, 65993, 226731, 101190, 57115,
    82631, 24518, 29067, 316381, 196961, 101214, 281782, 12551, 237298, 80961, 90139, 92916,
    136723, 76740, 57267, 51494, 155333, 121748, 118321, 13658, 67066, 253346, 12771, 32596,
    165962, 133840, 318719, 303896, 350005, 207585, 238414, 223787, 233048, 352833, 274907,
    156871, 78911, 15693, 332996, 69448, 116040, 15900, 352862, 107183, 204078, 276660, 327667,
    347726, 49124, 103085, 313904, 345969, 84601, 276719, 49160, 26220, 149432, 281540, 5859,
    162604, 5924, 282591, 327394, 195727, 352864, 265537, 152342, 256582, 160165, 59376, 86119,
    241584, 348361, 341222, 140143, 128758, 123506, 193347, 284261, 299865, 134706, 149903,
    140411, 239080, 84811, 273635, 351933, 7220, 71969, 300346, 352234, 326763, 279342, 332911,
    263133, 344129, 289793, 26697, 251646, 202869, 344841, 187472, 334126, 350278, 229078, 266293,
    266549, 352818, 184103, 130811, 352343, 205850, 191044, 126013, 27024, 246066, 337382, 304646,
    304689, 269532, 239670, 199341, 79953, 141993, 328625, 197494, 265986, 142424, 352440, 246600,
    266013, 345560, 130973, 209023, 126856, 85232, 136111, 260673, 324238]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [82045, 75469, 27547, 103384, 33529, 103798, 91384, 127277, 22610, 63484, 214703, 103769, 9425,
    31201, 75680, 85367, 27672, 206201, 206922, 76565, 262660, 214862, 98438, 1159, 237118,
    183191, 35526, 242875, 76543, 155146, 101401, 30143, 23915, 88441, 128190, 221455, 242860,
    56103, 23595, 22900, 1052, 41375, 76433, 152023, 28447, 35361, 303363, 214031, 35684, 113847,
    93601, 235000, 238066, 103578, 152076, 130550, 119781, 221644, 136781, 158897, 104933, 23044,
    1245, 37942, 23612, 247008, 86908, 82533, 92555, 112266, 43116, 76703, 39183, 120749, 34390,
    303398, 101030, 165514, 104762, 251677, 242326, 122056, 189042, 57215, 99751, 115110, 122140,
    267392, 13412, 147982, 266842, 131441, 225165, 232918, 145715, 112979, 43789, 25070, 118490,
    334720, 216327, 280064, 327652, 262425, 118718, 295053, 70804, 352890, 338681, 307821, 228380,
    300569, 326769, 18385, 321573, 298580, 254941, 317811, 125370, 187888, 107834, 352902, 142497,
    142564, 117696]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [235629, 261390, 22397, 22365, 22667, 50717, 91384, 33545, 31201, 326, 80239, 214863, 9328,
    54988, 37655, 27673, 31231, 103769, 63484, 307412, 51056, 75784, 242703, 86292, 9895, 206922,
    83230, 614, 101072, 24298, 76565, 83163, 158897, 242875, 56204, 23595, 22900, 1052, 237118,
    173080, 31456, 155146, 206199, 285114, 196707, 38591, 55905, 99705, 231692, 236601, 250446,
    11057, 10881, 24328, 34390, 258196, 248781, 188937, 12485, 238066, 57214, 159124, 226888,
    106359, 130548, 14808, 4065, 33567, 127161, 200888, 89342, 111560, 23044, 1470, 1521, 265335,
    238009, 92555, 215220, 321792, 101154, 285168, 131813, 211351, 260859, 176406, 78134, 28543,
    102668, 121606, 242122, 92953, 135029, 99749, 31923, 112603, 66720, 258778, 240294, 253253,
    314586, 232918, 223747, 4776, 177672, 344234, 313811, 271367, 44332, 352890, 284245, 235262,
    351856, 233549, 17486, 238816, 238906, 210515, 295737, 297027, 301809, 326771, 125370, 269418,
    277669, 203047, 199277, 191128, 330121, 199738, 313556, 21703]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [235629, 261390, 33529, 129934, 91384, 127277, 214862, 232484, 301651, 9328, 209079, 119824,
    31201, 214703, 103769, 326, 98438, 37655, 206922, 31231, 51056, 86292, 83230, 104540, 35526,
    242875, 22610, 9425, 55098, 196707, 101401, 23595, 1052, 237118, 23915, 164653, 11057, 10881,
    303363, 13679, 302635, 155146, 206199, 56103, 38591, 55905, 10113, 28447, 247008, 35684,
    93601, 131794, 34390, 258196, 248781, 252846, 206365, 238066, 222361, 67678, 112603, 258778,
    42497, 130548, 4065, 41888, 33567, 200888, 83736, 30143, 89342, 1470, 23604, 1521, 111261,
    161264, 65115, 183028, 104577, 112266, 302176, 43116, 76703, 266403, 39183, 290466, 131819,
    283001, 144344, 243772, 138022, 39293, 135093, 131185, 165514, 102668, 251677, 242122, 92953,
    226850, 66672, 31923, 115110, 243559, 314586, 249410, 219897, 145715, 119781, 53210, 112979,
    118490, 297776, 139090, 313811, 216327, 78950, 238652, 280064, 44332, 333924, 352890, 284245,
    217096, 317649, 238906, 210515, 297027, 322527, 298580, 179373, 254941, 317811, 125370,
    172288, 269418, 203047, 352902, 136498, 20457, 330121, 199763, 142564]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [261390, 82045, 22397, 75469, 246913, 103384, 22667, 27547, 50717, 27706, 326, 214703, 54988,
    31201, 27673, 40961, 31231, 80239, 63484, 28461, 267326, 256231, 51056, 76565, 285114, 9895,
    262660, 75680, 75784, 242703, 31240, 242875, 103909, 226987, 155146, 33567, 83163, 35526,
    38591, 10113, 24298, 120567, 22900, 99705, 236601, 86908, 303595, 35684, 41426, 289243, 57214,
    99749, 106359, 314586, 112979, 158897, 1052, 23044, 1470, 23612, 11057, 92555, 165221, 311033,
    112266, 104608, 302176, 101154, 39183, 285168, 93601, 131813, 34390, 303398, 258196, 176406,
    78134, 188937, 2713, 147472, 258610, 165514, 102668, 77460, 242122, 135029, 66720, 226888,
    253253, 266842, 131857, 232918, 190049, 221644, 127927, 118490, 161878, 216327, 327652,
    216904, 70804, 284245, 17486, 238816, 290234, 228380, 213202, 218596, 62004, 277669, 218660,
    107869, 203047, 199738, 47683]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [75376, 37184, 235629, 80199, 35265, 37553, 91397, 129379, 127057, 91352, 214862, 219445, 33529,
    33579, 235656, 29899, 127277, 214878, 63183, 131578, 91384, 221455, 31036, 40851, 158869,
    119849, 129944, 22610, 209079, 22576, 129934, 9425, 9362, 85367, 214703, 103798, 99563,
    144384, 164477, 111063, 37883, 63721, 155146, 9879, 297371, 103769, 35526, 83230, 197602,
    35353, 22604, 27622, 129882, 40317, 119824, 80290, 203580, 99579, 152857, 56073, 309381,
    35684, 33880, 117854, 29946, 82225, 183191, 219612, 190017, 252621, 275108, 76543, 100944,
    237118, 219688, 213705, 88441, 25085, 77170, 175458, 1091, 76375, 197662, 247008, 40338,
    64686, 98438, 56103, 104933, 87370, 55817, 23915, 35361, 10678, 83461, 38189, 206082, 181314,
    104256, 129975, 83307, 1052, 41375, 75902, 55792, 1220, 1081, 243015, 164653, 10090, 240241,
    252627, 246992, 135093, 131185, 91019, 39146, 30143, 23595, 104540, 41215, 10286, 38596,
    37953, 23286, 76172, 161264, 113847, 219956, 146582, 131794, 36161, 42311, 99659, 303847,
    81342, 192243, 25553, 226850, 122140, 163528, 263423, 55591, 260728, 91665, 215139, 23664,
    1421, 41191, 1245, 100960, 10477, 91905, 37942, 23604, 28447, 41404, 175561, 221535, 170446,
    104577, 104594, 42017, 119112, 207064, 43116, 89509, 93601, 308650, 34390, 90037, 252421,
    56481, 247150, 65007, 57115, 114326, 250811, 226399, 25348, 129643, 241623, 138402, 153005,
    13133, 78254, 238066, 128221, 81366, 177269, 58061, 234922, 337518, 215756, 185957, 240839,
    250959, 67678, 153604, 115110, 276223, 267392, 242132, 52596, 3669, 203781, 2824, 30486,
    111305, 173578, 130548, 211912, 134318, 121784, 13679, 78537, 145715, 119781, 127917, 177403,
    48921, 333536, 207341, 323277, 224968, 1003, 134925, 40414, 101401, 49888, 98582, 120321,
    22844, 63922, 129468, 30195, 38932, 89411, 117998, 11412, 173694, 203850, 11439, 111261,
    159058, 156034, 85447, 92583, 2241, 164849, 188879, 112266, 215413, 314641, 76703, 242262,
    295075, 266403, 313365, 53301, 271127, 120786, 101030, 37914, 54436, 57026, 191688, 11290,
    29067, 185594, 196961, 215374, 137402, 53404, 42425, 251677, 92964, 76993, 40497, 76740,
    66672, 253022, 240388, 32304, 66822, 147982, 122969, 338079, 131441, 191996, 138257, 211368,
    43631, 53210, 220282, 171520, 293985, 112911, 118397, 52121, 36429, 91150, 4758, 84401,
    314893, 185834, 133840, 40574, 67583, 118490, 156731, 329336, 207585, 223787, 233048, 274907,
    328698, 78911, 334720, 207694, 233103, 244056, 267751, 242169, 216327, 294914, 259258, 280064,
    276660, 154638, 352912, 59204, 233478, 195727, 152342, 284245, 160165, 59376, 217096, 317649,
    340535, 298178, 238906, 6382, 134706, 298266, 140411, 84809, 135552, 71961, 26697, 289834,
    153422, 18722, 293693, 352818, 352930, 20120, 317884, 352343, 61756, 54737, 326890, 169387,
    20257, 246066, 224999, 331134, 234383, 343488, 337382, 223973, 351723, 269532, 199341, 205870,
    246246, 265692, 352947, 40073, 352177, 344668, 352815, 110870, 265986, 142424, 277759, 324159,
    292897, 142564, 266013, 345560, 130973, 246812, 337457, 195188, 126856, 311022, 109383, 75290,
    117696, 310524]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [54783, 50681, 63120, 40771, 102356, 75469, 27541, 127047, 88421, 129861, 80245, 75548, 90936,
    251510, 172730, 134048, 49544, 28038, 242223, 91935, 35391, 129492, 52941, 89205, 158899,
    111967, 129558, 91040, 10658, 114221, 243845, 200890, 234871, 28719, 50941, 55974, 76228,
    152023, 64517, 1282, 86908, 12051, 102420, 232657, 154254, 196260, 147442, 35950, 290412,
    132287, 11230, 153744, 39005, 240355, 133664, 307431, 121238, 114384, 241217, 78268, 90139,
    67651, 101633, 293875, 156157, 226886, 42497, 68386, 15512, 39741, 53016, 58632, 4276, 43047,
    201732, 99095, 216209, 238414, 303933, 341025, 352833, 156871, 148442, 313809, 186340, 207798,
    291638, 179344, 352797, 286451, 136498, 297261]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [40771, 34170, 134802, 232484, 9443, 184818, 31084, 27672, 82106, 326, 28345, 27636, 242875,
    301651, 119947, 103790, 131041, 246911, 54561, 86292, 145500, 49544, 31201, 54036, 37655,
    10881, 27780, 89205, 252606, 28038, 76419, 242223, 160527, 119065, 98565, 52941, 130026,
    38591, 111575, 55991, 52989, 48379, 10220, 76846, 275092, 257549, 258196, 100314, 82631,
    206365, 121191, 121238, 102668, 222361, 112603, 258776, 223679, 42497, 89227, 83736, 89342,
    76228, 1470, 266016, 248716, 89716, 155621, 93547, 161246, 147442, 131819, 144344, 243772,
    252846, 127813, 39005, 165514, 281782, 90139, 31923, 57267, 156157, 66720, 176554, 51494,
    38891, 66153, 279860, 263103, 4276, 58675, 318719, 297776, 243981, 238414, 156871, 313811,
    327394, 333924, 352890, 348361, 210515, 71969, 84862, 326763, 304378, 321573, 202869, 27024,
    286451, 136498, 328625, 330121, 324238, 63072]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [54783, 40771, 102356, 134802, 127047, 27541, 88421, 232484, 129857, 80245, 31084, 28345,
    251510, 54342, 90936, 50800, 131041, 119947, 49544, 134048, 31201, 23144, 164013, 10881,
    37655, 252606, 55255, 1510, 52941, 89205, 9256, 91040, 76419, 48379, 91935, 35391, 129492,
    321792, 114221, 222361, 101252, 112603, 223679, 50941, 83736, 89342, 120436, 38745, 183021,
    257549, 159348, 89716, 1737, 93547, 147442, 170616, 131819, 35950, 132287, 82631, 206365,
    127813, 112376, 39005, 133664, 121238, 102668, 241217, 258648, 78268, 283036, 266092, 31923,
    101633, 293875, 156157, 258776, 15361, 138140, 226917, 42497, 68386, 43000, 39741, 58632,
    4276, 165943, 43047, 32154, 297776, 156871, 148442, 313809, 186340, 271346, 352890, 291638,
    352797, 286451, 327236, 136498, 348514, 63072]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [29822, 40771, 63120, 75469, 129857, 27547, 206201, 80245, 90936, 82106, 75680, 89275, 260691,
    80441, 246911, 119947, 172722, 103790, 131041, 9443, 27672, 145500, 40985, 1159, 54561, 37655,
    252606, 31201, 158899, 28038, 76419, 242223, 93504, 52941, 130026, 129558, 152023, 91935,
    76846, 183021, 257549, 129492, 122112, 223679, 9256, 234871, 80762, 55974, 22900, 113792,
    1282, 248716, 86908, 211732, 12051, 93547, 102420, 154254, 196260, 65256, 147442, 144899,
    144344, 65503, 82631, 24518, 127813, 39005, 240355, 121208, 281782, 226768, 78268, 122056,
    67651, 293875, 57267, 185971, 156157, 51494, 42497, 39586, 115354, 177040, 43000, 77851, 4276,
    59117, 43047, 99095, 238414, 352833, 156871, 186340, 271346, 94936, 291638, 280462, 352732,
    326763, 304378, 344129, 202869, 27024, 187888, 63072]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [82045, 75469, 35265, 87, 27547, 82106, 40851, 219445, 246913, 221455, 22528, 33529, 83105,
    206201, 75680, 82058, 33579, 119996, 98387, 281, 22667, 63169, 54561, 246911, 85367, 9443,
    75548, 103384, 27672, 172730, 27581, 52941, 51086, 27622, 40910, 225988, 201521, 214703,
    35353, 31240, 170149, 63484, 131645, 256231, 85873, 22754, 164477, 35526, 40985, 262660,
    91610, 1159, 89430, 215067, 55168, 76543, 98438, 37955, 76565, 237274, 303595, 252627, 33736,
    80762, 28038, 10051, 738, 183191, 41308, 190017, 175418, 318934, 252656, 91665, 242223, 10220,
    38596, 28447, 183839, 56213, 22900, 23044, 91042, 41383, 152023, 247008, 55576, 181314, 63945,
    234846, 104933, 101401, 55792, 76228, 241174, 76375, 23612, 23272, 191292, 55591, 39146, 1052,
    129558, 38745, 76433, 91909, 23713, 86908, 78050, 173462, 224434, 147322, 226399, 240365,
    121208, 192243, 227005, 207331, 243086, 80780, 30143, 55817, 76122, 30199, 1630, 1282, 219656,
    64469, 219956, 311033, 266403, 39183, 89509, 120749, 93601, 252421, 43167, 314502, 133987,
    295150, 65503, 57115, 171294, 81366, 57215, 103578, 25553, 77008, 51494, 13412, 258851,
    130550, 81585, 323058, 156007, 105901, 98582, 55605, 202556, 89359, 38535, 98637, 92045,
    159058, 92555, 35743, 42017, 43116, 318944, 104655, 236563, 295075, 41426, 146935, 2377,
    266343, 303398, 131744, 101551, 176406, 65896, 317430, 12345, 190202, 247391, 230713, 56436,
    80917, 197760, 101190, 243507, 24518, 11315, 112059, 153005, 92899, 136723, 92964, 240839,
    202605, 203772, 185971, 147563, 66818, 176591, 130535, 80725, 106233, 249373, 209149, 328073,
    58990, 87286, 3988, 78426, 115354, 232918, 222329, 138319, 145715, 112883, 166941, 112979,
    39119, 77851, 136781, 99085, 113043, 220387, 25070, 99095, 1578, 55974, 248716, 314629, 11439,
    165181, 12051, 275340, 155621, 312992, 78010, 65256, 24389, 337686, 24000, 42209, 2713,
    247421, 121944, 42285, 281782, 241623, 77460, 13133, 78254, 242326, 90139, 122060, 92916,
    40511, 122112, 147363, 115110, 15304, 192149, 226888, 88496, 100406, 222463, 93160, 258678,
    30470, 284607, 175772, 29169, 215884, 253200, 138631, 176987, 283101, 59036, 266968, 210888,
    114684, 30486, 266842, 131441, 134318, 258877, 253346, 52121, 36429, 58598, 68477, 25983,
    118490, 318719, 238414, 233048, 207694, 321670, 4944, 139252, 282859, 352862, 107183, 233183,
    139394, 116092, 257443, 294932, 350999, 302259, 322155, 216904, 44646, 37784, 281540, 162604,
    118718, 101989, 278500, 153837, 94936, 70902, 244659, 327188, 59376, 244750, 29472, 6202,
    290582, 268394, 26407, 228380, 178955, 279272, 134706, 17827, 231530, 130159, 300569, 326763,
    344129, 7654, 317680, 18385, 321573, 304430, 305800, 310106, 205786, 293693, 228927, 61219,
    26714, 133026, 298782, 306860, 245741, 315892, 179843, 303191, 321193, 205850, 351288, 301850,
    331134, 62004, 343507, 117078, 319738, 182738, 205323, 306982, 79953, 293711, 74092, 325799,
    230486, 352771, 288700, 260474, 313784, 315992, 74637, 332260, 255563, 180814, 352440, 47683,
    229753, 142497, 264996, 260598, 332547, 337457, 321438, 126856, 260673, 117696]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [75376, 29822, 54792, 22397, 9126, 90936, 63120, 127017, 48311, 80258, 214862, 129857, 235656,
    109545, 63204, 130261, 82078, 33880, 154006, 80245, 104429, 235953, 214907, 40319, 297371,
    237889, 63458, 83192, 87370, 249223, 1220, 56073, 10090, 10678, 240241, 118012, 250768,
    242860, 309381, 104352, 76413, 55431, 89275, 113796, 41215, 236617, 181349, 82266, 112629,
    243845, 3200, 99579, 10122, 130275, 89411, 23406, 41404, 104341, 131080, 137628, 185875,
    241546, 196618, 128190, 92958, 13382, 312681, 29229, 190049, 246962, 134925, 234871, 260730,
    23595, 22844, 38510, 63922, 1245, 38189, 243223, 85447, 93504, 261620, 138364, 101154, 181413,
    236284, 101030, 188796, 146994, 183627, 29071, 270303, 210034, 236775, 232695, 128221, 226768,
    89672, 185957, 66074, 293875, 36261, 152076, 252910, 98969, 13680, 266136, 91136, 94125,
    53016, 32596, 350752, 67583, 216209, 233103, 300663, 294914, 26049, 352961, 94903, 135400,
    302688, 149875, 351064, 84809, 306842, 340101, 223973, 269532, 107907, 36917, 85071, 74175,
    234439, 350709, 297261, 336647]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [75376, 261390, 54792, 22397, 9126, 75442, 34170, 37553, 235656, 48242, 129944, 131578, 119849,
    75807, 22576, 27706, 27636, 55336, 22606, 145500, 40296, 99563, 9256, 250785, 75784, 214901,
    183021, 161547, 99579, 63721, 111575, 240241, 129882, 197602, 88852, 103909, 76810, 76419,
    160527, 219688, 38189, 23888, 104341, 10678, 120456, 134096, 246992, 263423, 267326, 131041,
    87370, 120567, 230685, 38510, 99705, 52989, 41215, 219582, 117998, 10090, 85390, 206082,
    137628, 170446, 308650, 120940, 144899, 240333, 101214, 177254, 289247, 176554, 14416, 32055,
    92507, 158897, 242703, 55991, 82225, 85447, 261620, 154169, 165221, 119112, 104608, 241546,
    53301, 12214, 128014, 131813, 236284, 90037, 188937, 183586, 41715, 129611, 11848, 11290,
    191634, 237298, 128221, 80961, 144985, 189042, 135029, 57267, 66734, 163528, 118214, 3007,
    253253, 211912, 67066, 266136, 4210, 32596, 82725, 165962, 161878, 303926, 222732, 313904,
    352963, 282591, 327394, 160165, 238816, 123612, 284261, 263133, 268663, 228716, 286020,
    187472, 266549, 126013, 277669, 107869, 269532, 85071, 197494, 85075, 234439, 352177, 180538,
    265986]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [75376, 80199, 34170, 90936, 29899, 37553, 214862, 129944, 235656, 131578, 119849, 22576, 27636,
    109522, 48311, 129857, 9425, 40319, 9256, 22606, 99563, 161547, 31176, 35684, 33880, 103798,
    197602, 131041, 41375, 219688, 80245, 88852, 99579, 242860, 87370, 249223, 111575, 1220,
    76419, 56073, 10090, 303363, 267326, 63721, 76810, 309381, 10678, 40338, 129882, 158899,
    113792, 82225, 35361, 240241, 206082, 134096, 104256, 246992, 221535, 263423, 23595, 230685,
    55991, 129468, 237118, 41215, 120456, 275092, 252621, 137287, 93504, 185465, 314641, 181413,
    144899, 82633, 128190, 153604, 293875, 176554, 312681, 43789, 1003, 134925, 234871, 1245,
    89411, 117998, 38189, 85447, 221544, 119112, 261396, 185875, 232687, 242258, 53301, 144145,
    308650, 81206, 90037, 101030, 146994, 11290, 258610, 136707, 172754, 210034, 137402, 42425,
    251677, 177254, 128221, 105127, 78268, 185957, 276223, 152076, 163528, 14416, 2824, 134284,
    48819, 211912, 225165, 67066, 119781, 220282, 177040, 112911, 177056, 91150, 84007, 3157,
    32596, 165954, 185834, 133840, 67583, 216209, 207585, 233103, 340273, 15900, 294914, 276660,
    352963, 149432, 282591, 59204, 352864, 265537, 160165, 190684, 140143, 302688, 123612, 84809,
    71969, 263133, 125370, 350278, 266293, 234323, 246066, 223973, 269532, 352177, 180538, 352815,
    108280, 265986, 142564, 130973, 297261, 85232, 310524]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [54792, 22397, 9126, 127017, 75442, 34170, 54862, 48242, 63204, 48148, 48277, 40296, 27636,
    222119, 75807, 27706, 22576, 31147, 55041, 80245, 250785, 154006, 75784, 214901, 86802,
    111575, 127990, 99705, 28461, 131041, 279719, 265278, 267335, 118012, 185110, 112238, 113796,
    76413, 83591, 181349, 85390, 134096, 120106, 130275, 76810, 243008, 23888, 104341, 120208,
    155516, 101154, 78201, 98725, 92507, 243755, 103909, 260730, 38510, 131080, 23557, 137628,
    176754, 39153, 249449, 120940, 120665, 144899, 131108, 57048, 56545, 41715, 147472, 285194,
    136707, 12414, 105127, 293875, 252910, 13382, 163602, 28382, 49888, 170391, 85447, 261620,
    119112, 104608, 53301, 12214, 185510, 101030, 80469, 38973, 188937, 258896, 318232, 29071,
    191634, 236775, 42425, 177254, 144985, 289247, 201650, 189042, 92958, 185963, 93015, 36261,
    12633, 112629, 14374, 14416, 57430, 3007, 48819, 128577, 266136, 297664, 276456, 82725,
    165954, 216209, 303926, 300663, 5310, 276651, 49126, 331877, 135400, 238816, 302688, 349844,
    280281, 149729, 153662, 351607, 259559, 84809, 261095, 351101, 84910, 268663, 228716, 124676,
    286020, 96645, 8448, 234317, 308354, 85071, 62326, 312563, 74171, 133302, 335467, 117650,
    85232, 221390]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [27469, 82045, 22282, 75442, 75461, 106, 27910, 54382, 82078, 75548, 129939, 33579, 219413,
    40855, 40865, 40893, 100783, 127094, 75680, 214809, 22576, 169988, 27706, 158866, 63258,
    54890, 75807, 38291, 9463, 111537, 83163, 102515, 63303, 31422, 98438, 225988, 75786, 38347,
    48277, 242966, 257028, 103790, 31240, 120048, 63523, 236554, 224020, 9987, 185061, 120104,
    89257, 83295, 256881, 22754, 9746, 490, 309312, 23330, 55153, 127177, 136633, 86802, 31176,
    1196, 1292, 23272, 127201, 271056, 30020, 252290, 27835, 226167, 111059, 185110, 22846,
    104486, 104475, 23612, 10286, 38597, 51649, 243086, 266919, 145523, 202546, 130275, 23844,
    103909, 100828, 243008, 38510, 103461, 111908, 86852, 91806, 120299, 118012, 160527, 34902,
    85538, 111996, 738, 80566, 120208, 164591, 131080, 154006, 222022, 241172, 345738, 33861,
    50293, 296419, 28461, 38775, 120506, 279731, 134096, 91821, 246988, 202438, 197671, 247010,
    10708, 23543, 55408, 87117, 143074, 100366, 28382, 30159, 54582, 86904, 153999, 137307,
    224969, 77941, 127990, 1157, 120420, 114310, 65210, 252421, 78136, 293835, 183586, 92238,
    80917, 57070, 114395, 81351, 275321, 2173, 159349, 28811, 92562, 261620, 232586, 154169,
    104608, 13002, 84125, 12214, 185242, 170598, 165301, 170623, 137351, 82597, 92741, 127637,
    207114, 190109, 120804, 145915, 271302, 241673, 316199, 222505, 28939, 171247, 51230, 133995,
    131522, 220066, 276372, 83698, 247437, 181506, 136701, 147472, 86400, 35785, 24516, 92015,
    11315, 201638, 209995, 101138, 156071, 1804, 76896, 225729, 78050, 131797, 137429, 337686,
    121283, 183068, 147282, 43135, 257599, 290647, 65439, 130468, 41684, 152904, 131108, 56479,
    56968, 130483, 109790, 183627, 41730, 185571, 105037, 184925, 285194, 42338, 25347, 112397,
    185948, 176501, 165546, 281782, 144500, 198181, 13238, 185963, 248944, 153624, 86337, 14374,
    92341, 222463, 138158, 203778, 3890, 267507, 42592, 225138, 290661, 25734, 42672, 192005,
    249402, 275123, 106545, 221497, 68209, 123186, 115453, 112925, 114865, 128629, 256905, 24389,
    185510, 215327, 261875, 236677, 30449, 129991, 53379, 243168, 173513, 109876, 340903, 92958,
    226850, 161296, 39391, 93015, 147563, 128278, 58770, 121648, 36261, 12633, 155936, 186014,
    210190, 13382, 110080, 110116, 106129, 87277, 154183, 2886, 57430, 32442, 29169, 86103, 87282,
    66948, 165657, 138922, 261504, 152197, 14750, 195494, 123017, 24105, 238131, 68789, 293907,
    294872, 266136, 81493, 83976, 42861, 38109, 320550, 171602, 152094, 14977, 287354, 78669,
    123219, 112492, 106707, 238319, 98764, 235712, 159623, 68379, 106810, 77851, 39745, 284654,
    59122, 67579, 14163, 220387, 106860, 181633, 198162, 138427, 147799, 185608, 92899, 192243,
    159428, 138434, 197994, 76740, 241308, 293894, 92320, 106064, 104031, 209295, 191913, 235113,
    122287, 58404, 122350, 201685, 43841, 101316, 183324, 54157, 13524, 84235, 198282, 87547,
    262549, 84240, 52032, 58930, 67978, 206461, 41852, 68097, 303806, 128577, 53216, 122597,
    177647, 188740, 123132, 123154, 190319, 30523, 211392, 77711, 257385, 336174, 58577, 145742,
    105832, 127947, 276456, 25070, 37381, 289247, 201650, 226987, 98725, 203238, 294979, 236319,
    249479, 32039, 258696, 58904, 114652, 147715, 86382, 308887, 29273, 248787, 29386, 115591,
    203465, 78835, 352980, 69037, 325903, 148410, 223771, 258971, 344024, 184959, 162831, 338103,
    353007, 227147, 334720, 249598, 207709, 274534, 347412, 267711, 94442, 94448, 286914, 227200,
    115945, 107096]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [161982, 15810, 300686, 240465, 340273, 279921, 5093, 296513, 233183, 340749, 216416, 139559,
    328773, 192666, 154542, 279965, 263118, 69605, 192691, 69755, 253675, 349907, 210951, 44107,
    16187, 250560, 178084, 353020, 353029, 258242, 238592, 320395, 259214, 69920, 271441, 178185,
    69977, 307747, 5276, 148782, 139577, 321505, 5325, 16301, 174136, 304103, 256484, 300807,
    208019, 157058, 261008, 91191, 249706, 253873, 84533, 107471, 184776, 178252, 5620, 90648,
    224228, 337796, 172933, 178315, 291352, 91229, 202834, 209547, 202293, 94639, 339337, 331021,
    313096, 244552, 182194, 99191, 208201, 16903, 342376, 107630, 313436, 341122, 294150, 329034,
    157176, 272666, 353041, 200465, 160073, 99845, 293734, 94851, 317609, 295050, 326660, 113335,
    149568, 186780, 353068, 17256, 189380, 240616, 232398, 352133, 340524, 103164, 70936, 217096,
    129768, 70975, 241584, 339404, 17377, 333450, 39766, 71109, 294206, 238816, 316447, 348029,
    353081, 351902, 71255, 337025, 337046, 146154, 331546, 208391, 283289, 268294, 193365, 322309,
    349844, 149729, 6706, 328874, 334842, 71605, 348139, 314024, 329046, 26407, 210459, 157670,
    224269, 353095, 17827, 174429, 353109, 208626, 182402, 146197, 259559, 352732, 135584, 124089,
    259686, 124106, 86586, 228443, 168003, 88641, 239121, 18062, 132842, 309145, 298410, 285889,
    317152, 295667, 303514, 217626, 273728, 322474, 298451, 150209, 239250, 285969, 72283, 287134,
    72329, 273792, 266526, 248044, 270777, 349566, 277071, 190844, 313500, 295737, 350570, 46095,
    7552, 150269, 187270, 344129, 84910, 7628, 7692, 130170, 217794, 18364, 217818, 344824, 95969,
    135609, 268734, 350200, 350772, 168504, 202881, 228716, 250986, 344841, 249895, 60316, 353122,
    323772, 135621, 296575, 18464, 18499, 96054, 140917, 160278, 314170, 319583, 252033, 72722,
    183442, 349607, 317316, 150524, 271924, 228823, 351628, 124888, 259899, 153708, 96241, 60617,
    273970, 60762, 249957, 128951, 324731, 245572, 234126, 198963, 349673, 269168, 353136, 245687,
    8088, 230323, 351451, 228874, 183463, 312475, 282152, 311302, 125248, 289963, 160365, 295978,
    280863, 298782, 125276, 277330, 46670, 282662, 254941, 353166, 168794, 8448, 353180, 146328,
    329626, 347042, 266289, 283967, 324638, 73313, 353191, 255010, 353201, 336321, 30782, 133086,
    180028, 330874, 277477, 134524, 319721, 289189, 248444, 275602, 26908, 205191, 340850, 172447,
    152691, 174933, 294585, 298970, 160880, 336763, 97284, 234317, 8927, 169271, 351816, 297107,
    285036, 126020, 158790, 324402, 292599, 301410, 348915, 169372, 126079, 27068, 61910, 73807,
    62004, 180182, 329634, 319111, 352276, 205307, 182757, 79953, 85071, 269542, 299111, 239762,
    272102, 269584, 20609, 282451, 313180, 286512, 262896, 326991, 189885, 301455, 108241, 294641,
    264818, 201170, 20830, 74383, 351677, 274750, 21097, 229616, 21128, 151326, 142283, 21193,
    133302, 307127, 272580, 118778, 129126, 353216, 74637, 199688, 225577, 21312, 246519, 229672,
    307154, 294702, 219078, 85190, 266652, 199738, 151637, 293209, 264984, 335467, 47683, 142475,
    126669, 213553, 142529, 117511, 353247, 74773, 314991, 353249, 213584, 353265, 142590, 111480,
    316323, 175185, 229809, 333221, 21806, 21814, 331246, 98183, 113678, 336107, 183812, 353287,
    260658, 188484, 117650, 136565, 117696, 324203, 176285, 256200, 322912, 353297]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [37173, 54792, 29814, 22329, 9126, 29843, 37277, 103798, 34187, 27597, 98408, 132, 9164, 52716,
    75568, 109545, 75622, 271, 100665, 40912, 48148, 98431, 219445, 27929, 30005, 50754, 214703,
    50211, 34758, 232502, 34748, 119969, 103384, 55014, 83107, 22667, 27624, 197568, 48264, 9511,
    89233, 197621, 184812, 261604, 63458, 214961, 219642, 256858, 40985, 119996, 127295, 9479,
    498, 119925, 88851, 172713, 41093, 237274, 119906, 304, 242860, 131121, 28440, 104564, 49616,
    109580, 119569, 88461, 164546, 80335, 76555, 1355, 1385, 219583, 64362, 99603, 35321, 240204,
    185187, 118884, 54628, 51321, 81050, 63816, 170391, 181362, 85390, 42131, 57784, 53371, 85873,
    104933, 22900, 170295, 10447, 64627, 76122, 89708, 23713, 23943, 290770, 104807, 184672,
    314741, 120682, 200830, 185549, 236866, 37934, 226201, 29071, 240365, 2142, 1556, 120635,
    28151, 80772, 10246, 230684, 76612, 1630, 38546, 173707, 184149, 104655, 2301, 154125, 197906,
    164979, 261867, 34973, 65455, 56436, 31759, 147320, 215533, 136707, 173258, 247529, 43805,
    215798, 303643, 173665, 302622, 105083, 252656, 27852, 63920, 230884, 10448, 181469, 89452,
    35884, 11470, 101444, 236829, 154254, 80855, 276284, 146900, 131925, 65896, 153768, 42209,
    166160, 36206, 318232, 42242, 206105, 28297, 232695, 111188, 40511, 122112, 66074, 34915,
    200943, 316779, 189108, 99768, 66766, 110044, 3578, 33968, 155965, 105376, 271187, 67803,
    132466, 148059, 106321, 166433, 166460, 12758, 77653, 38081, 68233, 173949, 333536, 262721,
    132198, 25994, 4340, 36126, 1578, 76340, 30199, 80620, 215603, 104798, 219713, 297335, 224073,
    197719, 210616, 311033, 89500, 102822, 117980, 219782, 132240, 188796, 2717, 92208, 56545,
    192122, 54518, 306165, 226760, 34983, 147814, 77008, 58138, 190258, 66751, 248964, 33989,
    227023, 200780, 42495, 186262, 93164, 15432, 87525, 238117, 101761, 53183, 24660, 211907,
    301694, 39586, 52059, 106476, 308868, 132502, 93994, 85709, 81506, 315154, 272492, 89857,
    13911, 270366, 251839, 154412, 300248, 68852, 112971, 110336, 4758, 24920, 122828, 94231,
    25928, 43017, 128612, 156007, 216136, 121891, 66433, 136781, 82725, 78812, 93479, 105901,
    101874, 238414, 311934, 110424, 352833, 311983, 87722, 69374, 322042, 174097, 253834, 5516,
    5535, 202826, 16872, 36650, 331877, 268893, 319613, 135709, 60466, 204835, 265876, 312434,
    60591, 79633, 212932, 353318, 338871, 304552, 61009, 214323, 345634, 202973, 163951, 46470,
    96620, 279533, 351185, 265606, 322553, 152614, 352257, 73369, 187576, 350686, 169197, 305153,
    353343, 191044, 350694, 246087, 61983, 306931, 308354, 74108, 108051, 62326, 108083, 301436,
    235394, 313551, 205975, 314975, 169408, 353355, 27138, 322749, 21754, 109100, 325280, 246687,
    74989, 181141, 40707, 188429, 75093, 301993, 82004, 75290, 329737, 274492, 196581]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [88362, 50681, 27482, 127017, 75768, 69, 63117, 235953, 76198, 111894, 82222, 226019, 75841,
    210837, 9956, 37882, 80245, 85429, 111528, 63484, 197609, 297197, 50259, 246972, 134932,
    250462, 23557, 183851, 80262, 246958, 28021, 9530, 104210, 181283, 9571, 82311, 51139, 104429,
    76433, 248716, 76565, 31818, 221467, 131410, 112939, 246913, 83192, 55589, 30143, 35835,
    82346, 155621, 80640, 251131, 138364, 78010, 262261, 48692, 200198, 215338, 220122, 184207,
    171294, 226399, 207403, 101263, 293885, 290908, 43808, 83876, 203167, 106499, 152250, 36468,
    173956, 58613, 57621, 115868, 342764, 5338, 291258, 233326, 178233, 291414, 315402, 250651,
    74171, 218797, 321420, 274467]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [41, 22397, 50680, 100624, 246911, 40264, 249171, 82058, 88420, 129397, 172730, 134932, 63244,
    27636, 89430, 27581, 190017, 100720, 181283, 75658, 197609, 82311, 91042, 137257, 64603,
    183851, 103566, 246913, 297197, 154154, 55991, 41190, 202560, 129571, 295150, 102441, 227005,
    147609, 186241, 131410, 78374, 83876, 57623, 35517, 159335, 248896, 56675, 81056, 76561,
    100343, 165223, 251131, 42026, 92657, 43167, 66572, 162731, 155898, 38986, 220116, 191634,
    207403, 101263, 186191, 226888, 230924, 147958, 276503, 176987, 159248, 122403, 156345,
    165954, 77106, 28693, 112500, 115868, 352848, 107327, 336241, 333569, 349588, 124717, 249919,
    152973, 282091, 353372, 18996, 184103, 174999, 151087, 296080, 214366, 299034, 240720, 21071,
    117369, 344707]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [22397, 27482, 127017, 246911, 249171, 82106, 63244, 98387, 9727, 235953, 48218, 82222, 172730,
    134932, 89430, 80245, 246958, 111528, 27581, 9530, 210837, 232540, 129558, 48242, 63484,
    181283, 246962, 51139, 28021, 10122, 23557, 3432, 50458, 111877, 9779, 104210, 83192, 82311,
    113796, 104429, 35835, 248716, 250462, 315101, 170143, 100343, 92657, 136984, 165020, 184207,
    348188, 227005, 78374, 83876, 36468, 35517, 1404, 159335, 55974, 30143, 49888, 248896, 63849,
    76565, 31350, 155621, 138364, 78010, 162731, 129571, 215338, 220122, 171294, 226399, 207403,
    92916, 80725, 147958, 37439, 176987, 159248, 122403, 156300, 131441, 156345, 172912, 112939,
    261424, 81630, 293932, 115868, 107327, 5338, 233326, 60971, 282091, 221064, 8513, 8612,
    315864, 214366, 180389, 74171, 142181, 21071, 321420, 256133]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [88362, 22266, 41, 22397, 50680, 100624, 40264, 63103, 69, 235953, 88420, 226019, 100720,
    100651, 197609, 246972, 82222, 297197, 64603, 183851, 251586, 9444, 27636, 225843, 41190,
    166772, 246913, 22912, 82311, 226144, 104429, 55991, 81056, 76565, 251131, 42026, 38986,
    184207, 191634, 112296, 207403, 227005, 101263, 293885, 14356, 138100, 132052, 122403, 134296,
    57621, 82485, 115868, 107327, 5338, 336241, 333569, 274467]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [37173, 41, 54796, 50680, 63103, 22329, 37277, 22355, 9126, 34170, 29843, 22397, 87, 40264,
    100624, 22436, 249171, 9164, 246911, 48148, 9311, 129397, 9254, 40910, 98431, 377, 82058,
    246913, 34758, 172730, 50233, 103384, 27581, 27636, 89247, 9417, 53937, 27624, 197572, 498,
    626, 63484, 274767, 91042, 75658, 158897, 119969, 63642, 184812, 221484, 100720, 63337,
    297197, 22878, 190017, 22649, 75757, 63714, 2128, 55711, 219582, 41190, 28440, 81056, 89430,
    161558, 85390, 242817, 31288, 248896, 241157, 154154, 55991, 103945, 10877, 120551, 137257,
    203580, 99603, 54596, 243107, 111588, 102441, 243367, 1556, 104946, 81050, 23888, 109978,
    35598, 65896, 231448, 295150, 53371, 318232, 56545, 41715, 102667, 159248, 234876, 84050,
    226144, 63920, 31442, 226033, 76561, 250785, 23517, 146872, 191656, 314741, 219782, 28945,
    42223, 201623, 31909, 42242, 240285, 57048, 38649, 191634, 104763, 111653, 207403, 111188,
    230055, 58144, 185993, 13360, 186241, 57357, 58364, 67035, 12754, 57623, 63945, 1151, 98601,
    99705, 230884, 86843, 76415, 137584, 88948, 104798, 176444, 104980, 251131, 311033, 92634,
    155863, 2301, 173370, 80855, 36159, 131925, 120682, 286883, 155875, 65455, 56436, 166160,
    54098, 252325, 48569, 240355, 165561, 32278, 226789, 34981, 15205, 163567, 122056, 227005,
    222391, 106028, 222319, 128246, 226864, 186191, 130523, 33968, 43805, 260768, 230924, 200780,
    80725, 147958, 51997, 276503, 240425, 197898, 162425, 53183, 36412, 43581, 278720, 144572,
    34014, 156007, 66433, 165954, 28693, 112500, 93479, 317451, 87722, 212175, 207933, 238638,
    107327, 5516, 336241, 333569, 254077, 82863, 187472, 337232, 204835, 249919, 60591, 345634,
    277172, 163951, 46470, 96620, 336392, 346379, 279533, 26758, 301260, 292347, 352257, 283973,
    184103, 174999, 305153, 284782, 151085, 20257, 297134, 277624, 141866, 97479, 327978, 308354,
    62326, 328120, 117369, 27138, 272193, 346440, 133364, 308497, 316078, 352048, 281481, 314481]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [50754, 37829, 34187, 27597, 235651, 132, 63244, 83107, 232502, 22667, 55014, 119921, 214703,
    111103, 27929, 127295, 88851, 30199, 40985, 51321, 185549, 261604, 48264, 80335, 41015, 41093,
    131121, 100343, 185187, 183851, 183203, 202560, 57784, 215533, 85873, 119960, 105083, 1404,
    56675, 76122, 89708, 181362, 23713, 64847, 224073, 170573, 43167, 197906, 66572, 65487, 77008,
    66074, 200943, 152075, 238290, 316779, 33989, 105376, 87531, 290964, 278600, 300248, 68852,
    110336, 183556, 211849, 25994, 105901, 281540, 19340, 19706, 296080, 246087, 205295, 299057,
    187926, 301922, 113537]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 246894, 9138, 22667, 52746, 128, 161547, 445, 83107, 55336, 235651, 232484, 37829, 113812,
    242703, 158949, 287226, 41015, 117824, 201540, 33567, 9290, 31076, 127295, 80335, 131712,
    159340, 302176, 226372, 163287, 1015, 160922, 1649, 56675, 91733, 176318, 65035, 64847,
    294859, 184674, 81384, 77008, 112589, 114714, 290964, 278600, 349334, 318986, 233352, 194052,
    335757, 205786, 254757, 301241]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8, 246894, 34187, 22667, 103768, 132, 161547, 445, 83105, 235651, 242703, 163395, 232502,
    232484, 158949, 287226, 9290, 31076, 80335, 159340, 302176, 57784, 105901, 261604, 1015,
    76122, 181362, 23713, 176318, 183203, 42017, 43167, 81384, 92916, 77008, 316779, 33989,
    111687, 15482, 114714, 183556, 156837, 318986, 281540, 194052, 205786, 72796, 246087]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 246894, 34187, 132, 55336, 27597, 235651, 134902, 242703, 33567, 55014, 113812, 302061,
    163287, 260746, 37829, 9290, 88420, 127295, 261604, 131712, 201540, 235962, 23213, 31076,
    80335, 41015, 302176, 184674, 202560, 185549, 119921, 27929, 105083, 56675, 91733, 181362,
    23713, 197906, 163529, 33989, 111687, 290964, 278600, 300248, 25994, 82485, 349334, 318986,
    233352, 349422, 335757, 266355]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [37173, 54792, 22329, 9126, 127017, 80214, 22397, 34187, 22436, 132, 246911, 63244, 249171,
    219445, 48148, 48242, 82106, 40910, 704, 222119, 232502, 103384, 82058, 214703, 27581, 246913,
    119921, 27663, 111942, 34748, 27636, 214901, 377, 83107, 63337, 22667, 172730, 188630, 35517,
    197621, 119996, 80373, 40985, 261604, 23044, 242223, 250785, 191292, 104341, 23713, 89430,
    237274, 190017, 109580, 137257, 181362, 76565, 64311, 85390, 82510, 170295, 23888, 64380,
    225904, 258186, 86925, 100343, 164756, 77160, 91665, 315101, 203580, 38546, 82253, 85873,
    1404, 127347, 104933, 22900, 76612, 10477, 104564, 314741, 57784, 226535, 54628, 1355, 1578,
    30143, 63816, 314629, 43167, 247391, 164979, 215533, 48264, 76555, 248716, 173707, 237949,
    2280, 2301, 131925, 188937, 129571, 185549, 42209, 56436, 226200, 191846, 318232, 57048,
    173462, 147322, 56545, 57115, 243507, 240365, 121208, 137573, 25553, 227005, 130523, 130535,
    147958, 15432, 159248, 249313, 118142, 112883, 58598, 211853, 4340, 1556, 63945, 252656,
    55974, 80780, 55605, 76122, 109978, 104400, 183203, 64847, 137662, 224073, 311883, 311033,
    207030, 119756, 104655, 173370, 170573, 197906, 42151, 65896, 190202, 132240, 30445, 64967,
    165505, 191634, 58696, 15260, 40511, 77008, 200943, 226888, 316779, 176591, 105376, 132466,
    106321, 131441, 253337, 13680, 258877, 78545, 166433, 119781, 340127, 12758, 132198, 136781,
    82725, 115022, 93479, 105901, 49888, 98601, 11439, 11470, 243262, 104980, 197719, 78010,
    38973, 2713, 31757, 224434, 29071, 118066, 314808, 232695, 102690, 251677, 118163, 226789,
    92916, 189042, 136723, 122112, 186191, 248964, 188820, 260768, 145937, 33989, 43435, 216170,
    93164, 144784, 67803, 83876, 276503, 87531, 145011, 93832, 85689, 209149, 176987, 173520,
    106379, 266842, 66965, 211990, 222329, 156345, 144572, 68233, 161832, 12812, 81506, 170909,
    230130, 77722, 13911, 146052, 25833, 211617, 270358, 172898, 114893, 192376, 222071, 48908,
    192072, 127927, 156007, 39119, 68477, 87722, 340472, 69374, 216327, 94466, 282851, 213830,
    351591, 307653, 308927, 139394, 116092, 107327, 5310, 5516, 291273, 174219, 100469, 149129,
    253996, 336241, 216904, 272687, 281540, 17062, 317587, 70696, 292118, 179265, 187448, 310106,
    268893, 331659, 265876, 79633, 61023, 345634, 103278, 125551, 350686, 333437, 351261, 229186,
    184103, 187809, 305153, 353343, 350355, 246087, 187926, 239709, 308354, 74092, 248504, 62326,
    108083, 180389, 20639, 199445, 194638, 142181, 314359, 328120, 117369, 213492, 308497, 264888,
    151648, 292894, 180851, 281460, 301993, 182967, 260673, 314481]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [29814, 90926, 29843, 37277, 9164, 98408, 27597, 100665, 40912, 50754, 30005, 445, 52716, 75622,
    80245, 22507, 98431, 109545, 210837, 98387, 50211, 27624, 63458, 184812, 235953, 127295,
    48218, 34758, 498, 134932, 88851, 41093, 49616, 63484, 214961, 23557, 27608, 104210, 172713,
    104429, 119740, 28440, 219583, 119569, 119969, 111528, 31289, 51139, 129558, 81050, 64362,
    112308, 203615, 88461, 99603, 111877, 83192, 1385, 113796, 51321, 248896, 170391, 50972,
    191656, 102822, 317432, 162731, 53371, 121101, 136707, 48569, 54518, 303134, 215798, 173949,
    49745, 313031, 119906, 38312, 88875, 36126, 10246, 64044, 219656, 170143, 219713, 35884,
    138364, 146900, 188796, 65455, 166160, 36206, 197857, 42242, 206105, 215338, 171294, 231486,
    66074, 110044, 43805, 236908, 101761, 93909, 53183, 112775, 165721, 48819, 24660, 308868,
    38081, 34402, 154412, 91136, 128612, 78812, 101874, 115868, 322042, 174097, 233326, 5535,
    70285, 353387, 331877, 314153, 135709, 204835, 334931, 202973, 150585, 163951, 96620, 298761,
    279533, 352257, 351551, 187870, 73838, 74108, 235394, 205975, 345399, 343990]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [41, 63103, 90926, 29843, 100624, 50680, 34170, 37277, 232484, 9164, 103768, 9254, 445, 34758,
    219460, 50233, 75622, 184812, 89247, 31288, 183865, 64603, 100720, 158897, 498, 163395, 31152,
    219582, 22649, 63484, 9417, 35353, 9443, 75658, 287226, 104946, 248896, 119740, 28440, 112308,
    41715, 102667, 274767, 1551, 55711, 111575, 99705, 10051, 76415, 241159, 41131, 146872,
    191656, 226731, 42242, 240285, 102441, 11848, 171294, 243367, 111188, 185993, 67035, 165790,
    57623, 1015, 234876, 226144, 154154, 1151, 76228, 86843, 10877, 31442, 219656, 99603, 54604,
    104798, 165141, 42017, 155863, 165561, 104763, 15194, 90139, 81384, 14255, 238290, 176890,
    186241, 51975, 106168, 207469, 162425, 53183, 13658, 166902, 278720, 53513, 160679, 165088,
    66433, 293932, 207818, 207933, 70285, 331877, 308841, 135709, 204835, 205786, 96620, 279533,
    352257, 174999, 145331, 240720, 311398, 262651, 27138]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [27512, 29814, 90926, 100624, 445, 80245, 98387, 22507, 63458, 27624, 48218, 89247, 22649,
    214983, 104429, 183865, 76543, 85367, 200162, 170032, 281, 202236, 163395, 151950, 111575,
    9417, 75911, 63484, 214961, 23557, 55493, 9789, 274767, 164477, 234846, 112308, 86894, 185132,
    42141, 35353, 38312, 83192, 223587, 119740, 144453, 41131, 41715, 111877, 109560, 10051,
    170391, 76415, 146872, 24328, 155825, 191656, 176406, 36206, 121101, 39312, 171294, 136707,
    202518, 247182, 222417, 66751, 186220, 226587, 145715, 165790, 92507, 49745, 77133, 111528,
    1015, 84050, 88875, 154154, 34854, 10246, 51139, 129558, 104448, 76375, 64044, 219656, 54604,
    165141, 219713, 12051, 161599, 42017, 87172, 162731, 134661, 188796, 252322, 226731, 166218,
    215338, 236775, 130059, 243367, 165561, 53416, 104763, 90139, 200913, 66074, 238290, 110044,
    176890, 51975, 80725, 53183, 84307, 123139, 183685, 160679, 293932, 243932, 322042, 233324,
    16424, 5535, 70285, 49126, 275989, 331877, 349587, 334935, 205786, 234072, 298761, 281573,
    187870, 296111, 286491, 235394, 97677, 102069]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [41, 63103, 29814, 50680, 37277, 29843, 100624, 9164, 9254, 50754, 52716, 27597, 30005, 50233,
    98431, 219460, 34758, 63458, 184812, 27624, 127295, 197572, 498, 88851, 158897, 64603, 100720,
    75622, 89247, 41093, 274767, 297197, 248896, 81050, 170391, 290770, 119969, 104946, 51321,
    28440, 10051, 219583, 185187, 191656, 261867, 53371, 173665, 119906, 31288, 1551, 56675,
    89708, 251131, 89500, 38986, 102441, 136707, 236775, 54518, 15205, 111188, 186241, 175804,
    110336, 57623, 75658, 234876, 154154, 55991, 10877, 99603, 241159, 137584, 104798, 176444,
    90975, 35884, 155863, 80855, 120682, 219782, 188796, 166160, 36206, 42242, 48569, 104763,
    207403, 14255, 190157, 231486, 66074, 152075, 13360, 110044, 43805, 303134, 227023, 230924,
    200780, 80725, 236908, 186262, 53183, 66433, 112500, 110424, 352833, 322042, 207933, 174097,
    70285, 331877, 187472, 135709, 204835, 249919, 212932, 353318, 214323, 202973, 163951, 96620,
    279533, 352257, 174999, 151087, 205295, 240720, 27138, 299413]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [37173, 41, 54796, 50680, 29814, 22329, 63103, 37277, 9126, 37829, 29843, 22397, 87, 34187,
    40264, 27597, 132, 100624, 9164, 249171, 52716, 48148, 75622, 98431, 50754, 100720, 232502,
    55014, 88420, 129397, 214703, 103384, 50233, 119921, 27929, 34748, 626, 34758, 22667, 80335,
    27624, 119969, 89247, 197572, 163287, 27636, 75658, 297197, 184812, 190017, 27581, 498,
    197609, 251586, 261604, 88851, 41015, 28075, 85390, 240204, 127295, 109580, 304, 158897,
    41093, 81050, 28440, 219583, 51321, 221484, 181362, 98489, 55991, 81056, 89708, 99603, 183851,
    53371, 1551, 225843, 154154, 41190, 248896, 131121, 82346, 56675, 76561, 23713, 88461, 185187,
    202560, 185549, 295150, 147320, 43805, 333536, 54628, 234876, 2142, 1556, 63920, 76612, 10447,
    64627, 10448, 219560, 241157, 251131, 184672, 262261, 314741, 188796, 42209, 65455, 56436,
    37934, 65487, 318232, 197413, 173258, 111188, 66074, 290873, 185993, 33968, 143364, 131410,
    83876, 106321, 159248, 12758, 68852, 284615, 110336, 58639, 243755, 25994, 226144, 105083,
    159335, 63945, 98601, 76122, 137584, 34933, 104798, 176444, 224073, 42026, 311033, 155863,
    104655, 2301, 173370, 80855, 170573, 120682, 197906, 219782, 66572, 132240, 2717, 252325,
    42242, 240285, 38986, 240365, 191634, 232695, 54518, 112300, 111653, 207403, 34981, 122060,
    222391, 101622, 190258, 232639, 186191, 163529, 248964, 252914, 260768, 33989, 230924, 200780,
    186241, 105376, 78374, 144532, 12668, 209329, 175804, 122403, 134296, 166460, 144572, 290964,
    278600, 300248, 122828, 262721, 121891, 54192, 66433, 115631, 219909, 78812, 112500, 57623,
    4340, 352833, 26043, 115868, 87722, 322042, 308927, 69565, 107327, 174097, 5516, 349128,
    336241, 333569, 124717, 311568, 204835, 249919, 311599, 60591, 271958, 338871, 345634, 282091,
    18996, 277172, 163951, 96620, 321072, 279533, 322553, 352257, 283973, 294555, 133180, 229219,
    184103, 174999, 305153, 350694, 303710, 284157, 151085, 296080, 292652, 214755, 246087,
    205295, 299057, 308354, 205390, 108051, 62326, 325799, 314975, 240720, 142211, 21071, 237575,
    117369, 316681, 344707, 299413]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [88360, 22266, 75422, 98408, 54814, 82058, 100651, 271, 75700, 48264, 302061, 226019, 166772,
    246958, 109545, 22912, 85873, 40985, 1385, 219642, 146900, 136707, 226760, 39659, 156007,
    173665, 216136, 331877, 274467]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [34170, 22355, 40910, 100651, 82058, 33567, 235651, 23213, 55336, 113812, 246911, 53937, 63484,
    274753, 302061, 76767, 104946, 10877, 22912, 119960, 131712, 91733, 89430, 260746, 213725,
    183203, 82485, 9311, 22649, 22878, 31797, 201540, 35598, 131925, 287114, 231448, 57048, 38649,
    162754, 226864, 13360, 80725, 51997, 36412, 111687, 77827, 165954, 352848, 349422, 187472,
    273901, 353405, 284782]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [22266, 98408, 82058, 246911, 83107, 100651, 63244, 377, 290770, 158893, 53937, 274767, 104946,
    10877, 236866, 246913, 9311, 48264, 172730, 242860, 40985, 1355, 1385, 91042, 89430, 171211,
    39659, 85873, 22878, 146900, 131925, 65803, 57784, 261867, 136707, 226760, 77008, 226864,
    316779, 13360, 276503, 87525, 183556, 156007, 165954, 331877, 187472, 268893, 202973, 353405,
    19706, 284782, 108083]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [88360, 22266, 75422, 98408, 54814, 82058, 100651, 75700, 55336, 35527, 274753, 302061, 226019,
    235741, 23213, 22912, 76767, 1385, 213715, 136707, 226864, 53513, 82485, 274467, 219389]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,7,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,5,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,7,5) (0,1,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,5,7) (0,1,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,3,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,3,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,1,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,3,1) (0,1,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,1,3) (0,1,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,1,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,7,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,5,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,7,1) (0,1,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,5,3) (0,1,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,3,1) (0,1,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,3,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,1,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,3,5) (0,1,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,1,7) (0,1,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,1,3) (0,1,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (2,1,4) (2,1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-1,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-3,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-1,-3) (0,1,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-3,-1) (0,1,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,-1,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-5,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-7,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-5,-7) (0,1,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-7,-5) (0,1,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,-3,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-1,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-3,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-1,-7) (0,1,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-3,-5) (0,1,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,-1,-3) (0,1,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-5,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-7,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-5,-3) (0,1,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-7,-1) (0,1,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,-3,-1) (0,1,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,1,4) (2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,7,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,5,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,7,-3) (0,1,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,5,-1) (0,1,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,3,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,3,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,1,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,3,-7) (0,1,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,1,-5) (0,1,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,1,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,7,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,5,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,7,-7) (0,1,1) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,5,-5) (0,1,1) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,3,-3) (0,1,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,3,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,1,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,3,-3) (0,1,1) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,1,-1) (0,1,1) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,1,-1) (0,1,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,1,4) (2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-1,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-3,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-1,5) (0,1,1) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-3,7) (0,1,1) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,-1,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-5,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-7,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-5,1) (0,1,1) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-7,3) (0,1,1) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,-3,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-1,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-3,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-1,1) (0,1,1) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-3,3) (0,1,1) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,-1,1) (0,1,1) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-5,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-7,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-5,5) (0,1,1) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (2,1,4) (8,-7,7) (0,1,1) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (2,1,4) (4,-3,3) (0,1,1) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (2,1,4) (2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (2,1,4) (1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo6.R04.PosX
