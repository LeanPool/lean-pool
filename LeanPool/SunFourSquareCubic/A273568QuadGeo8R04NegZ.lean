/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R04Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R04.NegZ
/-- Packed bitset 0 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask0 : Nat := sunMask% [
  "1102ffffffffdf8afcf113f9102ff81a06f0fffffff117f11f82f0g18/9ffefff022f09f12f0500ff01002",
  "f0g12/3002ffffffff1047f0ff22ff9802f077f2ff5342ff5f0ffff002ffd88fff5816ffffffffdf0fff5f",
  "82fffaaag14/d8faff5002ff5f12fff80fffffffffd0f2ff58f2ff7082ffffffff5006fff403ffdb13ff7f",
  "a2fff4c2ff5f8ff5f482f8548ff8fe86f0ffffffd4d2f05fc6f4dc8af8g18/dc8af87f92f254fff054a3f8",
  "d482f05cf2f9f482ffffffff548ff0ff92f0fc83f01f028f145fa97ff39df002f8100f88989e88ffffff91",
  "13991f83aa9eca88g12/98fa8f5446dc1f12d8304ff8100288951288ffffffbc8a8fffffff10f6cfff02f8",
  "dccffc1133ff306281fffffff02a98d46fc49faea8ffffff9022809fba8898aa88g12/98fa8f3222a2ffff",
  "ff1f2f90102280902ac21ff28830238fffffff102680f823f8982280516aafd8caff7f2fa6f62aaa580f80",
  "580680ffffffd402c05f9391d8fe88g12/dcfa895002865f52d0504f90500280d003f25cf6cc700f8fffff",
  "ff520f80f002f1dff3f1ffffff7446cf7f1684f0f288f98f883a2fa2ffffffb00288bff2c0fccecdg18/30",
  "12a03fbff2300f90302280b88a8f38f28830028fffffff310f8ff002f1b802845546df98cf9d5f0684f006",
  "8f140f849b17d5ffffff90068c1f8f84df8eacg12/9fff9d1016863f56dcd80f9610278498068418ff8cg1",
  "2/120684f006f49f1684ffffff1173917f2a84f02288102f803a26a3ffffff913f9f9fb391b8aa88g18/98",
  "aa8a1ff2d0546fdf102280bf22a01af2d830268fffffff5466c4f232f29822a0110a8f10fa857ffaa6f00a",
  "88300f90ff0e80g12/1faf909c8a89g12/98fa88ff0aa01f1ad0100f92300a80b20a80ffffff300a8fffff",
  "ff322ea3f00ff0980a8035428f34c2837f5f84f44298354f81bd5791fffffff442f43fc280fccecdg12/bc",
  "fa88f672a23f52d135cf903f4280b4c2903cff8834628fffffff3c4f84f4c2f0bc4280f1f2fff152f1ff02",
  "f6f40ffaf04ff0f826f8fffffff446f4fffffffffbf8g19/002f0ffd7f5ffdff4f312f0f002fff8f2f8f01",
  "2g15/002f1f802f01f02ff1242f55f02f4f002fc100ff45a06f4g18/988bfcg12/98fafc1002f65fd6f41f",
  "0ff41002f69802f4ffffffb8fafffffffffc46f4fc47f4fffffff1028f3262a37f0286f02a8fffffff7c46",
  "c4ffffffb002803f9f91b89f89g13/cfeccb88a883f92d0380ff0301a84b882803cf6c830028g14/222f2f",
  "8028013139f9adafb7f128ff2328a131f93fafeaaffffff933a921f928a9e9a8eg12/9efafa121a829f12f",
  "2ffffff13128f9232831bf2aaba9a8fffffff1616a2f212f29af2823f238f3573917f2784f133df322f823",
  "86780g12/bfb380f8af88g12/b9ff99b8fb883f33d4302ff0302f80b12380f8f38830238fffffffb02788f",
  "f33f0b8339f5546df5456d55f46d4f4c6dc5c4fde5c46d4ffffffd446d4g24/ddfffd7666f65fd6f4555fd",
  "5f447dcd4c6d45cf6dcff4fdg14/557f5ffffffd55fcf326fa75f0686f006f8988ff8191680ffffff902e8",
  "05fc6c498cf88g12/98fef81006801f16d0108f9f100fa0901680ffffff30068fffffff100ef0f557f5b80",
  "6f81126ff9f77d1ff26a6f126f9102fc01826a0ffffff9026801fb6ff98ae9ag18/1f26889fb6d014ff901",
  "82681b227a21af69f30268ffffffff22684f066f4d8ae885546cf54f6dfff46c6f557dd544fcf5c4fe4g12",
  "/5fe6c4dececcg13/efeeedcfecc5f56d4ffffff7446c4d4c6c45cf7cc7f66ffffffff5446f5fc46f4dc46",
  "c4554fdf5546d55f56d5fd46dd55cfd55d46d5ffffffdf56d57fe6f7ddceddg12/ddffddf546d55ff7d755",
  "4fd55546d5d5c6ddfdf6dd7546dfffffff5546g10/66f715028fd557d55f93b5f40a88ff4f845c46ccffff",
  "fff44ed43f8a809cfe8g13/9cfa881402801f12df140f90f40282b402801efa8834028fffffff1f0e80f40",
  "2f0bc82f011fa8f15f3915ff3f5fffa8810ff805ff6c4ffffffbff3b35ff6c498fa88g12/b8fa8810f2801",
  "ff3d311fff011f2af90f3803af2aa30f28fffffff12f680ffffff98f290150f9fffffff5f1f95f44f99544",
  "fd41c0ff0ffffff950f9f1f9f90g18/9cff98beaffa5f1fd1548ff014cf90959f91g18/144f90f40ff09cf",
  "f94ffffff16f2f1ff02f4f00af85f4ff41917f9ffffff9002f01fc2f0g18/bcfaff1002f2fffefc544ff41",
  "113f19002f258f2f83026ffffffff3137f1f88af898f2f0fff2affffaf9ff0284ffffffff4fc4fffe88fff",
  "fffff0381ff8280ff9b98g15/b89ff0281ff12d0ffffffff0290ff0280ffffffff2a8fffffffffa6a2ff12",
  "f0ff029813ffff544ff55f2ff5f00ff9565ff41f0ff0g12/1f8fffdccffeg12/98fff8100ff11f1fffffff",
  "ff191ff5919ff118fffc311fffffffff184ff8f0fff0df0ff07f33bf1042815f0284f447cf100f8f184e80",
  "ffffff9802803fa2a298fbf8g12/d8faae1812813f32f2322ff21193b391139f5cf6ccf0268fffffff1206",
  "80f002f0999b995f46cf5f56c55f028ff102a8104f8ff84690ffffff9082811f8280d88a88g12/dffa8818",
  "02803f32f2f00f901f02809022fffffffff88a8g14/002f0980288998e8f5446c5fffffff0068c744fc438",
  "26f0g12/1f96c1baaeaag12/98fefa10f6801f16d2106fd0110680g12/3f068fffffffb0068ff046f2f906",
  "91"]

/-- Packed bitset 1 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask1 : Nat := sunMask% [
  "1102ffffffffdf8afcf113f9100ff01806f0ffffff9113f11f82f0g18/9ffafff002f01f12f0100ff01002",
  "f0g12/3002ffffffff1006f0ff02ff9802f073f2ff5042ff5f0ffff002ffd88fff5806ffffffffdf0fff5f",
  "82fffaaag14/d8faff5002ff5f12ff500fffffffffd0f2ff58f2ff7002ffffffff5006fff002ffd913ff77",
  "a2ff54c2ff5f8ff4f482f8548ff05c86f0ffffffd482f05fc6f4dc8af8g18/dc8af85f92f054fff05482f0",
  "d482f05cf2f87482ffffffff5486f0ff82f0dc82f01f028f104f895ff39df002f8100f88988e88ffffff91",
  "13991f8288988a88g12/98fa8f5446cc1f12d8100ff8100288900288ffffffb88a8fffffff10f68fff02f8",
  "dccefc1133ff106281fffffff02288546fc49fae88ffffff9022809faa8898aa88g12/98fa8f3222a2ffff",
  "ff1f2f901022809022801ff28830228fffffff102680f022f098228051028fd8caff7f2fa6f222aa500f80",
  "580680ffffffd002805f9391d8fa88g12/d8fa885002805f12d0500f90500280d002f05cf6cc700f8fffff",
  "ff500f80f002f0d9f3f1ffffff7446cf7f0284f0f288b88f883a26a2ffffffb002803ff280fcceccg18/30",
  "02803f3ff2300f90300280b88a8f38f28830028fffffff300f8ff002f0b802805546cf98ce8d5f0684f006",
  "8f100f84191795ffffff9006841f86849f8e8cg12/99ff9d1006841f16d4100f9410068490068418f68cg1",
  "2/100684f006f49f0684ffffff1173915f2284f02288102f803a26a2ffffff91339f1fb39198aa88g18/98",
  "aa881f32d0546fdf1022809f228018f28830228fffffff5466c4f222f2982280110a8f10fa817ffaa6f00a",
  "88100f80ff0e80g12/1f8a80988a88g12/98fa88ff0a801f1ad0100f90100a80900a80ffffff300a8fffff",
  "ff322ea2f00ff0980a8035428f3442817f4f84f44288344f803d5791ffffffb442f03fc280fcceccg12/bc",
  "fa883662a23f52d0344f903f4280b442803cff8834428fffffff344f80f442f0bc4280f1f2fff042f1ff02",
  "f4f00ff8f00ff0f806f0fffffff446f4fffffffffaf8g19/002f0ff57f5ff4ff4f002f0f002fff8f2f8f00",
  "2g15/002f0f802f01f02ff1042f55f02f4f002fc100ff41806f4g18/988afcg12/98fafc1002f45f56f41f",
  "0ff41002f49002f4ffffffb8faffffffff5446f4f446f4ffffff31028f3262a37f0284f0028fffffff7c46",
  "c4ffffffb002803f9391b88a88g13/cfeccb88a883f12d0300ff0300280b0028038f28830028g14/222f2b",
  "8028013139f9adafb5f128ff2128a131f93babeaaffffff9212821f92829a9a8ag12/9afafa1212821f12d",
  "2ffffff12128f9212821af28aba9a8fffffff121682f212f29af2823f238f3173917f2384f1339f302f803",
  "82780g12/3fa380b8ab88g12/b9fb99b8ab883f33d0302ff0302380b0238038f38830238fffffff302780f",
  "f23f0b8238f5546df5446d55f46d4f446dc544fd45c46d4ffffffd446d4g24/ddffdd7666f65f56d4555fd",
  "55446d4d446d45cf6dc7f46dg14/557f5ffffff5546cf3266a35f0684f006f8988ff8180680ffffff90068",
  "05fc6c4988e88g12/98fef81006801f16d0100f9f100680900680ffffff30068fffffff1006f0f557f5980",
  "6f01126ff1f77917f26a6f026f8102f80182680ffffff9026801fa6ff98ae88g18/1f26801f36d010ff901",
  "02680b226a218f68f30268ffffffff02680f026f098ae885546cf54f6cf5f46c4f557dd544fcf5c46c4g12",
  "/5fc6c4dcceccg13/efeeedccecc5f56d4ffffff5446c4d446c45cf6cc7f46ffffffff5446f4f446f4dc46",
  "c45546df5546d55f46d5f546dd554fd55d46d5ffffffd546d57fe6f7ddceddg12/ddfedd5546d55f56d555",
  "4fd55546d5d546d55df6dd7546dfffffff5546dfffffffff66f715028f5557d55f1395f40288ff0f805c46",
  "c4ffffffd446c41f82809cfa8g13/9cfa881402801f12df140f90f402809402801cf28834028fffffff1f0",
  "680f402f09c02f011f28f11f3915ff3f5fff28810ff805cf6c4ffffffb3f3b35ff6c498fa88g12/98fa881",
  "0f2801ff2d010fff010f28f90f2803af2aa30f28fffffff10f680ffffff98f280150f9fffffff5f1f95f40",
  "f98544fd41c0ff0ffffff940f9f1f8f90g18/9cff98beafba1f1fd0140ff0140f90951f91g18/140f90f40",
  "ff09cff90ffffff10f2f15f02f4f002f85f4ff41917f1ffffff9002f01f82f0g18/98faff1002f0dfdefc5",
  "44ff41113f19002f018f2f83002ffffffff1117f1f88af898f2f0fff28fffcaf9ff0284ffffffff4fc4fff",
  "e88ffffffff0280ff8280ff8a88g15/a88ff0280ff12d0ffffffff0280ff0280ffffffff028fffffffff26",
  "a2ff02f0ff028011ffff544ff55f0ff4f00ff8544ff41f0ff0g12/1f8fffdccffcg12/98fff8100ff01f1f",
  "ffffffff111ff1911ff118fff8311fffffffff100ff0f0fff09f0ff03333bf1042815f0284f446cf100f8f",
  "180680ffffff9002803fa2a298faf8g12/98fa881002803f32f2322fb211139191139f5cf6cc30028fffff",
  "ff100680f002f0999b995546cf5f46c55f028ff00288100f8ff80680ffffff9002801f8280988a88g12/9f",
  "fa881002803f32f2f00f901f02809002ffffffffb88a8g14/002f0980280998e8f5446c5fffffff0068854",
  "4fc41806f0g12/1f8680baaeaag12/98fef810f6801f16d0100f90100680g12/3f068fffffff10068ff006",
  "f0980680"]

/-- Packed bitset 2 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask2 : Nat := sunMask% [
  "1102ffffffffdf8afcf113f9102ff81a06f0fffffff117f11f82f0g18/9ffefff022f01f12f0500ff01002",
  "f0g12/3002ffffffff1047f0ff22ff9802f077f2ff5342ff5f0ffff002ffd88fff5816ffffffffdf0fff5f",
  "82fffaaag14/d8faff5002ff5f12ff700fffffffffd0f2ff58f2ff7002ffffffff5006fff403ffdb13ff7f",
  "a2fff4c2ff5f8ff5f482f8548ff8fe86f0ffffffd4d2f05fc6f4dc8af8g18/dc8af87f92f254fff054a3f8",
  "d482f05cf2f9f482ffffffff548ff0ff92f0fc83f01f028f145fa97ff39df002f8100f88989e88ffffff91",
  "13991f83aa9eca88g12/98fa8f5446dc1f12d8304ff8100288951288ffffffbc8a8fffffff10f6cfff02f8",
  "dccffc1133ff306281fffffff02298546fc49faea8ffffff9022809fba8898aa88g12/98fa8f3222a2ffff",
  "ff1f2f90102280902ac21ff28830238fffffff102680f023f89822805162afd8caff7f2fa6f622aa500f80",
  "580680ffffffd402c05f9391d8fe88g12/dcfa895002865f52d0504f90500280d003f25cf6cc700f8fffff",
  "ff520f80f002f1dff3f1ffffff7446cf7f1684f0f288f98f883a2fa2ffffffb002883ff2c0fccecdg18/30",
  "12a03f3ff2300f90302280b88a8f38f28830028fffffff310f8ff002f1b802845546df98cf9d5f0684f006",
  "8f140f841b17d5ffffff90068c1f8f84df8eacg12/9fff9d1016863f56dc500f9610278490068418ff8cg1",
  "2/120684f006f49f1684ffffff1173917f2284f02288102f803a26a3ffffff913f9f1fb391b8aa88g18/98",
  "aa8a1ff2d0546fdf102280bf22a01af2d830268fffffff5466c4f232f29822a0110a8f10fa857ffaa6f00a",
  "88300f90ff0e80g12/1faf909c8a89g12/98fa88ff0aa01f1ad0100f92300a80b20a80ffffff300a8fffff",
  "ff322ea3f00ff0980a8035428f3442837f5f84f44298354f813d5791fffffff442f43fc280fccecdg12/bc",
  "fa88f672a23f52d1354f903f4280b442903cff8834628fffffff344f84f442f0bc4280f1f2fff152f1ff02",
  "f6f40ffaf04ff0f826f8fffffff446f4fffffffffbf8g19/002f0ff57f5ff5ff4f312f0f002fff8f2f8f01",
  "2g15/002f1f802f01f02ff1242f55f02f4f002fc100ff45a06f4g18/988bfcg12/98fafc1002f65f56f41f",
  "0ff41002f69002f4ffffffb8fafffffffff446f4f447f4fffffff1028f3262a37f0286f0228fffffff7c46",
  "c4ffffffb002803f9f91b89f89g13/cfeccb88a883f12d0300ff0301a84b002803cf6c830028g14/222f2f",
  "8028013139f9adafb7f128ff2328a131f93fafeaaffffff933a921f928a9e9a8eg12/9efafa121a821f12f",
  "2ffffff13128f9232831bf2aaba9a8fffffff1616a2f212f29af2823f238f3573917f2784f133df322f823",
  "86780g12/3fb380f8af88g12/b9ff99b8fb883f33d4302ff0302f80b12380f8f38830238fffffff302788f",
  "f33f0b8339f5546df5456d55f46d4f446dc544fde5c46d4ffffffd446d4g24/ddfffd7666f65f56f4555fd",
  "5f447dcd446d45cf6dc7f4fdg14/557f5ffffff555fcf326fa75f0686f006f8988ff8191680ffffff902e8",
  "05fc6c498cf88g12/98fef81006801f16d0100f9f100fa0901680ffffff30068fffffff100ef0f557f5b80",
  "6f81126ff1f77d17f26a6f126f9102fc01826a0ffffff9026801fb6ff98ae9ag18/1f26881f36d014ff901",
  "02681b227a21af69f30268ffffffff22684f066f4d8ae885546cf54f6dfff46c6f557dd544fcf5c4fe4g12",
  "/5fe6c4dececcg13/efeeedcfecc5f56d4ffffff7446c4d446c45cf7cc7f66ffffffff5446f5f446f4dc46",
  "c4554fdf5546d55f56d5f546dd554fd55d46d5ffffffdf56d57fe6f7ddceddg12/ddffddf546d55ff7d755",
  "4fd55546d5d546ddfdf6dd7546dfffffff5546g10/66f715028f5557d55f13b5f40288ff4f845c46ccffff",
  "fff44ed43f8a809cfe8g13/9cfa881402801f12df140f90f40282b402801efa8834028fffffff1f0e80f40",
  "2f0bc02f011f28f15f3915ff3f5fffa8810ff805ff6c4ffffffbff3b35ff6c498fa88g12/b8fa8810f2801",
  "ff3d311fff011f2af90f3803af2aa30f28fffffff12f680ffffff98f290150f9fffffff5f1f95f44f99544",
  "fd41c0ff0ffffff950f9f1f9f90g18/9cff98beaffa5f1fd1540ff0144f90951f91g18/144f90f40ff09cf",
  "f94ffffff16f2f1ff02f4f002f85f4ff41917f9ffffff9002f01fc2f0g18/bcfaff1002f2fffefc544ff41",
  "113f19002f258f2f83026ffffffff3137f1f88af898f2f0fff2affffaf9ff0284ffffffff4fc4fffe88fff",
  "fffff0381ff8280ff9b98g15/b89ff0281ff12d0ffffffff0290ff0280ffffffff2a8fffffffff26a2ff12",
  "f0ff029813ffff544ff55f2ff5f00ff9565ff41f0ff0g12/1f8fffdccffeg12/98fff8100ff11f1fffffff",
  "ff111ff5911ff118fffc311fffffffff104ff8f0fff0df0ff07f33bf1042815f0284f447cf100f8f184e80",
  "ffffff9002803fa2a298fbf8g12/d8faae1012813f32f2322ff21113b391139f5cf6ccf0268fffffff1206",
  "80f002f0999b995f46cf5f56c55f028ff102a8104f8ff84690ffffff9002811f8280d88a88g12/dffa8810",
  "02803f32f2f00f901f02809022fffffffff88a8g14/002f0980288998e8f5446c5fffffff0068c744fc438",
  "26f0g12/1f96c1baaeaag12/98fefa10f6801f16d2106fd0110680g12/3f068fffffff30068ff046f2f906",
  "91"]

/-- Packed bitset 3 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask3 : Nat := sunMask% [
  "ffag47/bg41/dfffff4g17/6g173/eg17/cffeg23/cg11/dg56/eg27/bg19/6ffeg22/bfffbfffffdfddg1",
  "6/eg13/bfffff7f4fffffffdfffffffff8f8fffffff7fffdg159/eg17/afaag22/efffdfb9ffffb9g17/9g",
  "14/7ffbff1fffffeffeffffefff0fag11/bg35/bfffffffff6g13/eeffffddffdfdg45/bf8g11/8g27/eff",
  "fffff9dffffffff6g11/7g19/95fffffdg38/6fffffff84ffffbg17/dg19/bfffbg19/7g19/bfffbg35/7f",
  "7fffbfafffbf2fbfbfffffff2fafffffff7g19/efffffffbfffffffffaffag26/bfbfffbfbbg16/eag18/b",
  "fafffbfffeag34/efffeg29/7g14/eg29/eg18/7f6fffffeffeffffeg42/dffffffff2ffeffffffff7g14/",
  "cg56/2ffffffffeffbg27/bfbfffbg13/3g11/6g39/bg17/7ffff73f2fffffeff7g38/9fffbffffbffffff",
  "ff3fefffffffff7g14/9ff9fd1ff9fd9g16/eg13/bf3ff3bf3fffbfbffdffffefffdfcg23/eg21/3fbg23/",
  "beffbg21/bffffeg18/3f3fffbf3ff7bfffbeg16/bfffffffbfffbfbfffffbfff9bg40/97g36/7f7g11/6f",
  "82ffffaeff6feg11/9g36/effffff7g11/dffffdg24/dffffdg12/5ffff7g17/eg30/dg22/eg22/ccfffff",
  "fffdfddg30/5fdfff5f4g19/cfffffff5g17/bfafffbffffbffffffff3fffffffff7f6g21/bfffbbg30/7f",
  "fff7ffffffbfaffaffffbfff2g13/bg11/ag156/dg35/d7ffff7fffffdg30/df5ff75f5ffffffffdffffff",
  "ff7fffffffff5g37/5g25/dd7fdf91ffff9g33/dfbbff5fffffffd9ffffbbff7fdg21/dg13/9bg10/aag22",
  "/bbg10/9dg16/e8g17/7g34/9g11/dg21/7fffffffff7f7fffffffffdfff9f5f9f97g36/5f9ff7ffdfff9f",
  "bf95g30/bfff9fffffff9ffffdffffffff9ffag23/bdfdff1g18/bg17/df5fffdfffff9ffff2fffffbff3g",
  "21/bg52/9g50/6g17/ag27/9g19/cffbffffff7f7g15/7fdfffffdg39/9fdfffbffff7bfffffffdfffffff",
  "ff7g13/dfffffbfff9fff9dg20/6g26/dg12/dffffeg12/bfbfff5fdfff9f3f9ffffffeff2f9fffffff5ff",
  "f9g59/ebffffffffbffbg16/eag14/3ff3ff3g45/9fbfffdffffdffffffff7feeffffff7f7g15/7fbfdg19",
  "/dffffeg12/dfffff1f3g17/3f8g11/bg13/"]

/-- Packed bitset 4 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask4 : Nat := sunMask% [
  "g335/dg11/dg84/bg57/ddg16/eg29/dg19/7fffdg269/efffffeg131/eg89/d5fffffdg46/c4g22/dg43/",
  "7g59/7g27/efffffff7g40/bg35/bg16/eag28/eeg83/eg29/eg29/eg83/cg65/eg30/bfffffbg100/7g83",
  "/dg10/ddg16/eg18/7g11/dffffeg103/bffffeg29/7fffffeg36/bffffbg78/7g15/e2ffffeeffffeg67/",
  "dg47/7ffff7g17/eg204/7g28/bg30/7ffff7g11/eg227/dfffff7g41/7g11/dg18/5g75/dg47/dg11/dg3",
  "6/bg35/bg11/dg17/bg52/dg11/dg31/7g17/7ffff7g36/7ffff7g11/7g30/bg58/5g53/6g180/9g29/7g1",
  "7/7g47/9g29/7g23/bg106/eg12/7g63/ebg28/eg18/3g48/9g29/7g17/7fffdg19/dg23/9g21/eg25/"]

/-- Packed bitset 5 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask5 : Nat := sunMask% [
  "g98/cg17/6g218/cg11/dg56/eg85/ddg38/cfffffffdg23/dg179/bbg26/dfb9ffffb9g17/9g17/bffdff",
  "fffeffeffffefff4fag11/bg45/6g121/bg21/7g19/95fffffdg38/efffffff94g22/dg109/bfefffbf6fb",
  "fbfffffff6fbg48/bg35/bg17/ag24/bffffag83/eg29/eg34/eg63/7g14/cg56/7g45/bg25/eg71/eg71/",
  "7g23/dfddg16/eg35/eg29/eg23/bg49/bffffeg26/7ff7ffffbeg16/bg11/bfffffffbfffbbg41/7g50/6",
  "f82ffffaeff6feg67/dffffdg24/dffffdg17/7g17/eg76/efffffffffdfddg38/cg19/cfffffffdg23/bg",
  "25/eg21/bfffbg36/7ffffffbfeffaffffbfff6g13/bg204/dfffff7g41/7ffdffffffffdffffffff7ffff",
  "fffffdg111/bbffdfffffffd9ffffbbff7fdg21/dg13/bg47/9dg16/e8g17/7g34/dg11/dg33/7ffffffff",
  "fdfffdfdfdf97g44/dfffdfffd5g84/dfdff5g42/dfffffdffff6g134/eg77/7g17/dfffffdg39/9fdffff",
  "fffffbfffffffdg23/dfffffffffbfffbg21/eg26/dg12/dffffeg12/bfffffdfdfff9f7f9ffffffeff6ff",
  "fffffffdfff9g89/eg119/dg19/dg23/9g21/ag11/bg13/"]

/-- Packed bitset 6 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask6 : Nat := sunMask% [
  "g311/eg143/eg72/7fffffffffdg11/dg359/eeg58/eg89/d5g52/c4g22/dg43/7g77/bg17/7g40/ag53/b",
  "g28/eeg34/eg48/eg59/eg83/cg65/eg30/bg71/bg23/3g94/9ffffd1g36/bfffffbg10/dg10/dg97/bg23",
  "/3g41/bg57/dg37/7g15/c2ffffeeg53/eg53/dg12/7ffff7g17/eg204/7g59/7ffff7g11/eg227/dfffff",
  "7g41/75g10/dg18/5g63/dg119/eg24/bg29/bg52/dg11/dg54/7g41/7g11/7g83/bfffff1g18/bg34/2ff",
  "fffbg24/bg52/bg96/9g29/7g17/7g47/9g11/bg125/bg22/eg12/7g64/bg29/bg17/3g71/effffff7g17/",
  "7fffdg19/dg23/1g47/"]

/-- Packed bitset 7 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask7 : Nat := sunMask% [
  "g92/dfffffeg17/eg191/cffeg23/cg68/eg50/eg22/bg51/5fffffffdfffffffff9fcg215/efffdfb9g23",
  "/9g17/bffdfffffeffeffffefff0feg11/bg60/efffffdg100/9dg40/d5g52/84ffffbg17/dg19/bfffbg8",
  "5/bfafffbf6fbfbfffffff2g37/bg12/ag28/bg24/ag20/bfffbfffeeg34/eg48/eg29/eg86/6g26/cg56/",
  "6g11/bg33/bg65/bg22/7bf2fffffeff7g112/eg13/bfffffbfffffbfffffffffeg53/bg23/bg25/bffffe",
  "g18/bfffffbffff7ffffbeg16/bfffffffbfffbfffffffbfff9bg40/97g50/6f82ffffaeff6feg11/9g36/",
  "eg18/dffffdg29/dg12/dffff7g17/eg180/bg13/7g74/7ffffffffeffeffffbfff2g13/bg168/dg35/dff",
  "fff7g36/dfdff7df5ffffffffdffffffff7fffffffffdg37/7g25/dg45/dfbfff5g13/bg27/dg13/9g11/a",
  "ag22/bbg29/9g52/9g11/dg21/7g21/dfff9fdfdf97g36/df9ff7ffdfffbfff95g30/bfff9fffffffdffff",
  "dffffffffdffeg24/dfdff5g36/dfdfffdfffffdffff6g83/9g50/6g17/ag77/dg45/9fdfffffffffbg31/",
  "dfffffffffdfffddg60/dffffeg12/bfbfffffdfff9f7f9fffffffff2fdfffffffdfff9g60/bg28/eg18/b",
  "g54/dg45/dg19/dg17/dfffff9f3g17/3feg11/bg13/"]

/-- Packed bitset 8 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask8 : Nat := sunMask% [
  "g23/bg26/bff9g38/dff7ffeg17/2g11/dff7ffffffffcg170/eg24/dffffdfffffdg56/efffffffffdg23",
  "/bffffbg11/ag26/8ffffffffdg29/cffcffaffcfffffbg11/8g23/cg13/99g46/dg33/efbfffffffffaff",
  "bffffbbffbf9g21/efbg24/bffffffff7g17/dfb9ffffb9g17/9g16/b3ff9ffffffff7ffffffff1fbfffff",
  "ffff9fb7g35/ag29/8ffdg32/2g14/bg45/9fff9g21/7fffffffffdfff8fffffb5ffffbdg24/bffffeffef",
  "b69fefff9fff96bfffaeg12/dfff97g10/eg51/bff3bfbg27/bffff2ffffffbfafffbf2fffbffffaff2g33",
  "/dffffdg11/ag24/dfbf95ff9f99g12/bffffag11/5ffdff7ffbfffbfbfcag20/bfb3g10/cg53/c5fffffd",
  "g16/cdg17/7g10/dfffffefffffdg12/7g10/cg12/9g11/affffffff7g56/5ffdfffff9fffff2g11/9g33/",
  "bffffdg11/effffffff6g44/cg11/4ffdff6bf8fffffeff6g90/bfff99g16/cg12/cbfffffbfffffbfffff",
  "bfffeag28/afffffffbg15/aeg22/bffffffeffffbg13/bg11/bffff6ffffffbfffffff7fb7ffffaeg16/b",
  "7ffffffbfffbfffffffbfff9bg20/6g20/affffdg17/dg12/6ffeg11/2fa2ffffaeff2f8g11/bbg10/dfff",
  "ffffdg16/eg18/dg29/dffffdffffffdfffffdffff7ffffffdg10/eg36/bg16/ag18/dfffcfffffffbfdfd",
  "9g12/9ffff8ffffffbffffadfcfffbf8fffdf7fe6g10/cfffffffdf9ff3g18/bg25/eg17/bfffbfbfbbg24",
  "/bffff2fffff6ffffffff2fb2bfffbfff2g13/bg11/bg151/dffffdg41/7ffffddg12/dfffddffffffdfff",
  "f7dfdff7dfdfffffffdfffffffff5fdfffffffffdg21/dfffddg10/bg23/dfffdf91g38/dfbbffdfffff7f",
  "d3ffffbbff7fdg21/dg13/9g11/aag22/bg11/99g16/c8g11/3fffff3g34/b3g10/9g33/7fffffffffdfff",
  "dfdfdfd2g36/dfdff29fdfff9fffd3g20/dfd3g10/dfffffffdg16/effffffff7fffffffffdfffffdfdff4",
  "g35/cdfdff6dfffffdf7ff6fffffeg17/7g71/bg29/cffffffffefffffaffaffffffff2g50/bffffffff6g",
  "15/dfcfffffdg15/9ffff9ffffff9g11/9fdfffbffff7bffffeff5g23/dfffffffff9fff9dg20/6g17/afb",
  "6bffffdg12/dffffeffffffbffff6bfbfff9fdfff9f3f9fffffffff2fffffffffdfdf97ffffffbfdf9ffff",
  "fffdg15/aeg18/dfffbfdfffffffdfbdg12/dfffecffffffbffffeffdfbe9fdg39/bfffag33/6g19/e7g18",
  "/bg11/bfffffffeffebfeg17/6fag11/bg13/"]

/-- Packed bitset 9 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask9 : Nat := sunMask% [
  "g50/bg47/eg17/2g194/eg35/dg56/eg50/eg35/dg38/eg212/bg28/b9ffffb9g17/9g20/9g17/1fbg11/b",
  "g69/dg47/bg49/9g21/7g19/b5fffffdg38/efffffff96g22/dg63/bfffbg41/bfafffbf2g11/2g50/ag28",
  "/bfffbfbbg17/ag20/bfffbfffeag23/bg10/eg77/eg35/eg42/dg11/effffffff7g71/3g11/9g33/bg25/",
  "eg71/eg97/ddg16/eg35/eg29/eg23/bg49/bg31/7ff7ffffag17/b7g10/bfffffffbfffbbg92/afafffff",
  "afff7g14/bg18/dg16/eg18/dg29/dffffdg112/efffffffffdfddg38/cg19/cfffffffdg316/dg41/7g44",
  "/dg17/7g37/ddg34/dfffff91g44/dfffffffdfffffbbff7fdg21/dg13/9g11/eeg34/9dg16/e8g53/7g10",
  "/dg33/7g15/dfffd7g44/dfffdffff7g34/dfffffffdg16/eg24/dffff5g42/dfffffdf7ff6g23/7g110/e",
  "g77/6g63/9g11/bfffffff7g33/9fff9dg20/6g17/bfbffffffdg12/dffffeg18/9fdfff9fff9fffffffff",
  "2g13/97g34/eeg52/eg19/bg143/bg21/ag11/bg13/"]

/-- Packed bitset 10 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask10 : Nat := sunMask% [
  "g50/bffdg62/6g14/7ffffffffcg206/dg56/eg86/dg29/cg50/cg200/dffffb9g17/9g38/7fbg11/bg102",
  "/bg60/9fff9g41/b5fffffdg24/bg17/9fff96fffffeg12/dfffdg205/dfff9dff9f9g13/bffffag28/eag",
  "22/bbg10/cg54/7g22/eg35/eg18/7g116/3g71/eg44/dg11/dg14/eg115/eg12/cg52/eg23/eg30/eg35/",
  "eg14/7ff7ffffeeg17/7g162/dg35/dg29/dffffdffffffdg28/eg84/bfdg27/bffffbg12/dg23/dffffbg",
  "306/dffffdg41/7g18/dffffdffffffdg21/dfffffffff7g38/dg34/dfffff91g52/d7ffffbbg26/dg13/d",
  "g11/eg35/d9g16/eag11/bg52/dg54/6g48/dffff7g23/7g18/dg46/4g48/df7ff6fffffeg119/dg14/eff",
  "eg152/7g33/9fff9dg20/eg17/afbfbffffdg12/dffffeffffffbffffeg12/9fff9g23/97ffffffbfdf9g2",
  "3/ag19/dfffffdfffffffdfbdg16/efffffffbffffeg48/bfffbg53/e7g18/bg11/bg31/6fag25/"]

/-- Packed bitset 11 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask11 : Nat := sunMask% [
  "g50/bg41/dfffffeg17/eg194/eg35/dg56/eg50/eg26/bffffffffdg38/cg17/8g23/cg179/7g17/dfb9f",
  "ffffdg17/9g16/bbg20/1g11/bfbg66/9ffdg97/9g21/7g19/b5fffffdg34/b7g10/96g22/d7g62/bg47/e",
  "fffbf6fffbg58/eg26/bfbg19/bffffag24/bfffeag23/bg64/ddfffffdg16/edg28/dfffffefffffdg57/",
  "7g65/dfffff6g11/9g33/bg25/6g62/7ffefffffeff7g112/eg35/eeg52/ag23/bg25/bg31/7ff7ffffaeg",
  "16/b7g10/bfffffffbfff9bg41/bg50/6fa2ffffaeff6feg11/bbg10/dg24/eg48/dffffdg12/dffff7g17",
  "/eg53/eg22/cfffffffffdfddg30/dfdfffffcg19/cfffffffdg316/dg41/7fffffdg30/dfdff7dfdg17/5",
  "g37/ddg34/dfffdf91g38/dfbbffdfffffffdbffffbbg26/dg13/9g11/aeg22/bg11/ddg16/ecg17/3g34/",
  "b7g10/9g43/dfffffdfdff3g36/dfdfffffdffffffff3g42/dg16/eg24/dfdff5g36/dfdff7dfffffdffff",
  "6g23/7g110/efffffeffaffffffffag59/7g17/dg45/dfdg41/dfffffffffdfffdg21/6g26/dg12/dffffe",
  "g12/bfbfffffdfff9f7f9g23/97g34/eeg52/eg99/7g39/bg43/7feg11/bg13/"]

/-- Packed bitset 12 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask12 : Nat := sunMask% [
  "g50/bg41/dff7g20/6g11/dff7ffffffffdg195/dg10/dg56/efffffffffdg28/bg38/affffffffdg32/cf",
  "fag20/eg23/cg13/b9g80/eg14/bffffbbg26/eg62/dg17/9g16/bbg20/7g11/9fbg163/dg52/dg32/eff6",
  "g11/6fffffeg12/dfffd7g10/eg197/bg19/bffffag17/7g10/eag20/bfb3g64/eg23/eg18/7g16/eg18/7",
  "g116/6g45/bg25/eg44/cg26/effeg112/eg65/afffffffbg15/ag49/bg31/7fb7ffffaeg16/b7ffffffbf",
  "ffbfffffffbffffbg80/eg11/6ff2fffffeff7g14/bg18/dg35/dg29/dffffdg17/7g94/efffffffffdffd",
  "g12/dffffdg14/cg25/efffffffdfdg314/dg83/7g20/7g11/dg26/dg34/dfffff9g39/dfbbg11/3ffffbb",
  "g26/dg13/bg11/ag36/dg16/ecg64/dg93/dff2g11/3g20/dff3g18/dg35/dg49/dff7g17/eg17/7g116/e",
  "ffeffffffffeg104/dg29/7g32/dfffffffff9fffbdg20/eg17/afbffffffdg12/dffffeg14/bfffffffff",
  "bfffbg23/97ffffffbfdf9g23/ag33/dffdg16/eg15/dfbg47/bg33/eg19/eg19/bg19/effeg20/6feg11/",
  "bg13/"]

/-- Packed bitset 13 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask13 : Nat := sunMask% [
  "9bg41/9ffffdg23/bg18/9g22/bbg11/1g22/57g11/7g10/7g41/dg18/dg11/5g10/7g12/5g16/7ffffffd",
  "g15/cg18/ddfff8g30/dffff8ffffff5dfffc5ffffff5fffcfffffbf7g10/55fff9g11/bfffffffdffbdff",
  "fffff5fffcffffffbfffbfffffffbdff9dffffbg23/eg13/75fffe77fffff5ffbfffffffbfffdg24/e13ff",
  "ff35ff9g11/9fffffffbfffbfffffffb9ff9fffffbg19/9bffff3fffbfffffff9fffdf9bfffff3ffffbfff",
  "bf3bg10/55ffdff9ffffffff9ff3fffffdg38/efffff9bg22/e9ffff9ffffffff3ffbbf7fffff1fffaffff",
  "fffbffdffffffffbff9dfdfffffffffbg19/9ff9ffffffffbffbg11/afffffdg29/bffffffffdffdff3fff",
  "ff9ff8ffbfffff7ffdg14/bffffffffdff7fffffdff9dfffffff9ff9ffffffffbg20/dg24/dffff9g11/bg",
  "11/9dffffbg17/9df7ffffffff9fffffffbfffbbg18/7bffbg18/bg28/baffffff77ffff33ffffffffbfbb",
  "fffabbg10/77fffff3g16/bfffbffffffffbffbag10/bg17/bg20/bfffbg12/bbfffabffffffbffeeg30/b",
  "fffaafffffff5ffdffffffffdffdg24/effffdg24/cfffffefffffff5ffdffffffffdffdcfffffff7ffdff",
  "ffffffdffdff5g17/dg11/dg11/bg11/dfffcg35/ag19/9fffffffffeg19/9g10/3fffff37g23/bg40/bg1",
  "7/3fffff33fffffbg41/7g17/5g22/bdffadffff9bg22/efbfffbbffffffbdffffbg10/dffffefffffdg23",
  "/bbg19/bff8g20/bff9fdfffdg19/9fffff5g17/13fffff3fffffbffafbbffdg11/bff3ffffbfffbf7ffff",
  "f3fff9bfffffff7ffdg29/9bg36/37fffefffffff7ff8affffaa77g14/9bg10/9fdfffff77g11/5ffdcfff",
  "fff7g12/dffdcg29/d7g11/55ffdffffffff7fffcfffffeg19/7g11/7ffff77g11/5fffcffffff7g15/cc7",
  "g28/c7ffffcfffffffdffdg19/77ffdfffffff7ffffff5fffffffffe33ffffbffffbg11/bffffff3fffbg1",
  "1/aag30/7fffbaffffff77fffeg12/bbffbf33g11/3ffbff7ffffffffaef7fffff7ffdffffffff7ffdg29/",
  "dg29/dg23/dfffffeg14/7g16/57fffff7fffdg30/dffffd7g34/dffffffd7fffd57fffff7fffdffffff7g",
  "11/57g23/5ffdffffffff5ffcg20/dffdf7fff9g23/ef5fff9ffffffffdff9ff7g14/bg20/dg10/17ffff1",
  "dff9bg10/88g22/bbg30/7fffbbffffff11ffff1ffffff9ff9dffffffbbffdfffffff53ff9fffffffbfffd",
  "ff7g17/5fffdg22/bfffff9bg37/5fff9f7fffff5ff99g19/5ff99g10/9effffffbg12/1g10/bg11/bbg28",
  "/bfffffbg12/7fffffbfffff5fffffbffffbg18/bffffbg39/bg12/9ffff9bg22/e9ffffbg23/ag11/dg12",
  "/bg10/9a13ffff75fffdfffffff1fffdffffff3g17/5g29/5ffffdg12/9bfffff1fff9bbffffb7g11/9fff",
  "9f1fffffffffb7fffff5fffddfffffff5ffcg19/99fff8g24/dbffeeffff99ffffffbbfffaf3fffff1ff9f",
  "ffffeef3ffdfffffff53ff99fbg41/bg15/bfffffbg22/eafffffafffffff7fffafffffff3g29/3fffffff",
  "fea9fffffdfffdg11/8effffff3g17/7fffdg19/dffffe3fffbfffffffdfffde1g47/"]

/-- Packed bitset 14 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask14 : Nat := sunMask% [
  "g43/dg47/9g35/1g46/7g41/dg18/dg22/7g52/eg18/dffffeg42/5g35/7g40/cg72/7g17/bg30/3g41/dg",
  "29/bg53/5g17/3g89/bg35/bg35/9g89/bg35/7g17/dg57/dg29/dg23/dg42/7g22/bg54/bffffabg11/7g",
  "40/ag53/bg12/bffffbbg10/eg83/eg59/eg55/dg23/dfffcg96/bg71/bg17/bfffff3g90/dfffdfffffbg",
  "36/bdffffbg10/dg35/bg19/bg52/dg23/1g12/bg28/bg95/77g15/afffffe7g16/bg300/b3g28/7g59/77",
  "g17/bffff3g12/3g202/dffffd7g41/d7ffff5g29/57g35/dg28/7g42/dg53/7g45/bg43/1g215/dg52/bg",
  "18/7g17/bffffbg23/bg149/9bg17/9fffdffffff7g17/7g47/9g11/bbffffbg12/bfff9g11/bg90/bg35/",
  "73g63/bg43/7fffbg71/eg24/7g23/dg17/dfffff1g47/"]

/-- Packed bitset 15 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask15 : Nat := sunMask% [
  "g43/dg47/9g35/1g22/dg23/7g41/dg78/dg15/eg18/ddfffeg65/bg12/77fffbg31/5fffeg19/dffbffff",
  "fbg38/dffff77g20/dg32/dff9g62/bg38/bg29/9ffffffffdg38/efffffbbg23/9g13/3ffbbf7g29/bffb",
  "g32/9ffbg29/dg98/dff9dfffffff9g32/dg41/bg17/bg17/ddg18/bfffbbg18/7g22/bg42/bg11/bffffa",
  "g12/77g22/bfffbg12/eg28/bg24/bg12/bffffbbg45/eg11/dg36/effffdg24/cg40/dg11/dg20/dg35/d",
  "fffcg102/bg65/bg17/3fffff37g98/9bg22/eg13/bfffffbg15/eg29/bg20/bffbg23/bg25/bg23/37g14",
  "/bg17/bfffffffbfffbfffffffbfff9bg40/9bg36/77g20/aeg16/9bg35/effffff7g12/dfffdg29/dg12/",
  "57g21/eg53/eg22/cdg43/dg23/7ffdg31/bffffbg18/7g59/77g20/bff3g11/3ffbg11/ag156/dg30/dff",
  "ffd7g41/d7ffff57g29/7g23/dffdffffffff7g23/dffdf7fff9g38/dffbff7g14/bg38/dff9bg10/aeg22",
  "/bbg43/5g35/7ff9g11/dg20/5g26/bfffff9g38/5fffff7g29/5ff9dg10/9g20/5g71/7g99/9g83/bg19/",
  "dg11/5g10/7g17/7g47/dg18/7g11/dfffdg18/dfffdffffffff7g22/ddfffdg24/dffffeg12/bffffff7g",
  "17/3ffdfffffff53ff9g89/eeg13/7g50/efffffffdfffdg11/eeg24/7fffdg19/dffffeg12/dfffff1g47",
  "/"]

/-- Packed bitset 16 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask16 : Nat := sunMask% [
  "bg42/bg28/bg101/7g136/eg23/ag42/7fffff7g16/bg53/eg119/ebbg40/bbg28/bbg71/bg51/bg41/bg4",
  "7/bg31/bg77/bg208/7g65/3g70/bg53/bg12/bffffbbg46/bg47/eg127/bg15/eg96/bg30/bg40/bg17/b",
  "fffff3g100/bg36/bfffffbg46/bg43/bg52/3g12/bg147/ag318/bbg28/7g16/eg42/7g18/bg33/eg192/",
  "7g47/7g95/7g95/bg46/bg42/3fffff3g190/eg30/bg12/bg28/bg118/bfffffbg89/eg191/eg127/bg15/",
  "bg47/bg47/bg23/eg24/7g47/3g47/"]

/-- Packed bitset 17 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask17 : Nat := sunMask% [
  "g127/bg46/7g136/eg23/ag65/bg29/bg23/eg22/bfffffbg90/ebbg32/bg37/bbffffffffbg13/bbg10/b",
  "fffbg20/bffffffffbffbg44/efffffbbg22/ebffffbg11/bbf7g29/bg15/bg31/bffbg11/ag35/bg14/3g",
  "11/bg23/bg143/7g16/bffffbg18/7fffbg18/bg28/bag29/eg36/bfffbg12/ag28/bg20/bfffbg12/bfff",
  "fbbg45/eeg47/eg29/efffffeg49/7g41/bg15/eg35/ag60/bg30/bg40/bg17/3fffff37g98/bbg36/bfff",
  "ffbg45/bbg22/ag73/33g11/bffag20/3ffffffffbfffffffbfffbbg40/bbg58/beg17/bg179/eg22/eeg2",
  "9/eg55/7g10/bbffffbg40/eg34/beffffff7g17/bbffbg14/bfffff7ffffffffaeg192/7g47/77g68/eg2",
  "5/7fffbg23/efffffbg11/bff7g14/bg31/bfffffbfffbbg10/aag22/bbg34/bg13/3g100/bg41/bg35/bg",
  "11/effffffbg23/bg41/bfffffbg18/bg11/bg23/bg44/bg12/bfffffbg22/eg54/bg11/eg133/7g87/eg1",
  "9/7g77/bg44/eeg55/7g32/beg24/7g28/ebfffbg13/3g47/"]

/-- Packed bitset 18 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask18 : Nat := sunMask% [
  "g14/9afff193fdf5bff9fa8ff8fffffff597ffffaaf1g21/eg15/8cff8ffe6f6g13/7e6fffffffff0c7f0f",
  "fafffffd2f2ffffffdg12/eeeffddffffdcf6ffffffffdfdfffdfceg20/dcfeffdfcg10/eeg22/6e6fffff",
  "ffff4d6ffffcffffff7fffffffffceaff5fafffffa2fcf5fffdfeb6ffffffffdcf2ff5feef5g24/dfaff8g",
  "13/4e7fcffffff7ff2fbfeebffffffff54aff4ffbff4fff3f3g12/7ff3fff023fcf1ffffb89efcfffffff5",
  "53ff3fabg38/75cffc7446fcg13/eaaffffffff74f7ffff4ffcfecffefffffffdff99fffffff57fddd57fd",
  "d9fbfb9g12/9fbb99g26/3fb3ffffff9fff9fd577ffffffffbff3bff773g15/9bfffdb7393g14/3ffff73b",
  "fff93fbffd57fffffffffdfbffffbbb3g19/dfbf9ffffbffffffff3ffb3g19/b3g10/33fb1f55ff5fff3f3",
  "g19/1fb9ff99f9ffa2fbfffffffff9abffffadg29/bffffffff88f9ff46g12/abffefefffffffff13f9ff2",
  "ffffff4a9fffffff99df9ddf57fffddf9fd5dfdd9b57d5ffffffdfffff9fdf95g23/d9fff9ffffffffddf9",
  "7d5fff5g10/bg13/935795f3fff79f57d7ffffff9bfbd97faafff6fedc17fff97a2fbfffffffd73f9fdfbb",
  "93g26/afbag24/3ffafag19/67ff6bafab2ffffffbaffaf7ffefff73efe333fffff7ef7g12/3fbfb3g19/a",
  "fffag12/32bfb276fef6g13/67eefffffff323ef3f23g16/ccecf7ffffff5f6dc755fdffd57d5ffffffff5",
  "6ff7fcecdg19/cfeecff7ff6fffffff5cfdf7f46f4ffffff7fffefff66effffffffc4fc5f5fff5ff57d7ff",
  "fffffddaffff0afff62ffff5fff9fcf7fcfffffff456g34/3ff6g13/75g12/2ffff32g15/44ff5ffcg10/e",
  "eeff7f6efff3befe3b3ffffa2ef7g37/afefe3f2ff6ffffff3feff6777g28/e6ef6fe6ff6g27/ag12/d4g1",
  "2/bfff91g21/eefbfff98ffffffbg10/6g35/6fff393fffffffadeff7f1ffff2368e575fdg15/bfdfdfdeg",
  "20/deffff5f5ff6g12/dfdeffffffff7ff7aefabeefffffffbfb6a7f23ff69af796ffffffbdff997f27fff",
  "fffff777fff3a67b2g12/bfbb83g19/9fff9bfff98ffffff71aff07f7g12/3aef223ffffffffb02798ff3f",
  "f5fff7dfffffffdcfedf5ff6fff4f6dc5dffdf7cf6dfffffffd4f6dg25/ddfffd7ffff6ffffff57ffd7fff",
  "ffdg11/eg19/5fff7g13/eefefff46fffccefcfddffdfdd6fcfffffffcfecg26/cfefcg13/4cfdff44ffcg",
  "13/666efffffffff6efef55g15/9fffffff26fff327ff1b3ff91abff8ffffffde36eg31/9fafb8ffffff16",
  "ffb0g12/3ff6bff226effffffff276a4f2fff5daefaeg152/cefd5f56ffff46ddf7ffdd7f46d5ffffffdf5",
  "6ff7feff7g26/cfdfffffffd7cfd55757f5g13/766fffffffff746g10/66f7fffffffddfdd5f93fff45ecc",
  "ffffff5c56dcfffffff45edf3f9a81g18/dcfaea1f1fb1ffffffbc9f98f55ff6ffffff3fffaafebaefffff",
  "ff1ffe84fc9ffcffd3f7ffffff9ffb995ff7fffffa8c15ff995ff6d6fffffffffbbf5ffec5g19/cfefc1ff",
  "f95ffffff9dfff9fffeg15/ef2effffffff6f68affffff9ef292g14/5ffff47fff557ffdg12/d55fff1f9f",
  "f3g18/dcfff8bfbfffffffff559ff1f4dff4g24/145ff0f41ffc9efff6ffffffdefefdfffffff44efcdf5f",
  "fddfdffdffffffdcdfffdfcffdg19/cfeffff6ff6ffffffd7dff5ddfffdfffffffffefefffeg10/7ff5fff",
  "fffdffef6g29/dfffef8ffffffff13fffffff9g26/0ff1g14/e6f7g14/aag11/6f2fffff4ff4ffaffffffd",
  "ddfffff7ffff5fffd777fff5f5ff5g12/5fdg21/ddfffd5f5ff5g12/dddffdffffff7ffffff7g11/dfffdf",
  "5fff5df5ff7ffffff9fea9fdf9bffff57df11ff9f184e95ffffffdd1g27/d8fbfeg12/baafff75d7f7ffff",
  "ff7ff7g14/120694feaffe9bdb9fffffffffdfcfff8bffff8faef9df9ff8df9ffffffffd9b9fffcbbdg21/",
  "becff8f9efffffff88f9cffcffcg13/aabeg14/c8ffcfacbaefffffffeeeeffffffffb77bf7f7fff3a66f6",
  "g12/3ffee7g19/afefebfffbfffffffbaeffe7f66f6g14/66efffffffba7fbffeeffefb77b7"]

/-- Packed bitset 19 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask19 : Nat := sunMask% [
  "g14/9afff193fdf1bff9fa8ff8fffffff597ffff8af1g21/eg15/88ff8ffe6f6g13/7e6fffffffff0c7f0f",
  "fafffffd2f2ffffffdg12/6e6ffdddfffdcd6ffffffffdfdfffdfceg20/dcfeffdfcg10/eeg22/6e6fffff",
  "fffd4d6ffffcffffff7fffffffffceaff5fafffffa2fcf5fff9feb6ffffffffd4f2ff5feef5g24/dfaff8g",
  "13/4e7fcffffff7ff2fbfeabffffffff54aff0ffbff4fff3f3g12/7ff3fff003fc31fffdb89efcfffffff5",
  "13ff3fabg38/75cffc7446fcg13/eaaffffffff74f7ffff4ffcfecffefffffff9ff99fffffff57fddd57fd",
  "d9fbfb9g12/9fbb99g26/3fb3ffffff9fbf9fd577ffffffffbff3bff333g15/93fff9b7393g14/3ffff73b",
  "fff91fbffd57fffffffffdfbffffbbb3g19/dfbf9ffffbffffffff3ffb3g19/33g10/31fb1f55ff5fff3f3",
  "g19/1fb9ff99f9ffa2fbfffffffff9a9ffffadg29/bffffffff08f9ff46g12/abffefefffffffff11f9ff2",
  "ffffff4a9fffffff99df9ddf57fff9df9fd55fdd9b57d5ffffffdfffff9fdf95g18/dffffd9fff9fffffff",
  "f9df97d5fff5ffffffbfffbg13/935795f37ff79f5797ffffff9bfb997f2afff6fedc13fff93a2fbffffff",
  "fd73f9f9fbb91g26/afbag24/3ffafag19/67ff69afab2ffffffbaffaf7ffefff33efe333fbfff7ef7g12/",
  "3fbfb3g19/afffag12/32bfb2767ef6g13/67eefffffff323ef3f23g16/ccecf7ffffff5f6dc755fdffd57",
  "d5ffffffff56ff7fcec5g19/cfeecff7ff6fffffff5cfdf7f46f4ffffff7fffefff66efffffff7c4fc5f5f",
  "ff5ff57d7fffffffddaffff02fff62ffff5fff9fcf7f8fffffff456g34/3ff2g13/75g12/2ffff32g15/44",
  "ff5ff4g10/eeeff7f6efff33efe333fff7a2ef7g37/afefe3f2ff6ffffff3faff6777ff7g25/e6ef6fe6ff",
  "6g27/ag12/d4g12/bfff91g21/eefbfff98ffffffbg10/6g35/6fff393fffffffadeff7f1ffff2368e575f",
  "dg15/3f9fdfdeg20/deffff5f5ff6g12/dfdeffffffff3ff7aefabeefffffff3f36a7f23ff69af796fffff",
  "fbdff997f27ffffffff777fdf3a67b2g12/bfbb81g19/9fff9bfff98ffffff31aff07f7g12/3aaf223ffff",
  "ffffb02798ff3ff5ff77dfffffffdcfedd5ff6fff4f6dc5dffdf5cf6dfffffffd4f6dg25/ddfffd7ffff6f",
  "fffff55ffd5fffffdg11/eg19/5fff5g13/eefefff46fffccefcfddffdfd56dcfffffffcfecg26/cfefcg1",
  "3/4cfdff44ffcg13/666efffffffff6efef55ffdg12/9fffffff26fff327ff133ff91a3ff0ffffffd636ag",
  "31/9fafb8ffffff16ffb0g12/3ff6bff226effffffff236a4f2fff5daefaag152/cedd5f56ffff46ddf7ff",
  "dd5f46d5ffffffdf56df7feff7g26/cfdfffffff57cfd55757f5g13/766fffffffff746g10/66f7fffffff",
  "ddfdd5f93fff45eccffffff5c56dcfffffff45edf3f9a81g18/dcfae81f1f91ffffff9c9f98f55ff6fffff",
  "f3fffaafebaefffffff1ffe80fc9ffcffd3f3ffffff9ffb995ff3fffffa8c15ff995ff6d4fffffffff3bf5",
  "ffec5g19/cfefc1fff91ffffff9dfff9fffeg15/6f2effffffff6f680ffffff9ef292g14/5ffff45fff555",
  "ffdg12/d55fff1f9ff1g18/dcfff8bfbfffffffff559ff1f4dff4g24/145ff0f41ff49efff6ffffffdefef",
  "dfffffff44efcdf5ffddfdffdffffffdcdfffdfcff5g19/cfeffff6ff6ffffffd5dff5ddfffdfffffffffe",
  "fefffeg10/7ff5ffffffdffef6g26/dffdfffef8ffffffff13fffffff1g26/0ff1g14/66f7g14/aag11/6f",
  "2fffff4ff4ffaffffffdddfffff7ffff5fffd777fff5f5ff5g12/5fdg21/ddfffd5f5ff5g12/dddffdffff",
  "ff7ffffff7g11/dfffdf5fff5df5ff7ffffff9fca9fdf9bffff57df11ff9f184e95ffffffdd1g27/d8fbfe",
  "g12/baafff55d7f7ffffff7ff7g14/120694faaffe9bdb9fffffffffdfcfff8bffff8facf9df9ff8df9fff",
  "fffffd9b9fff8b9dg21/becff8f9cfffffff88f9cffcffcg13/aabeg14/88ffcfacb8efffffffeeeefffff",
  "fffb77bf7f7fff3a66f6g12/3ffee7g19/afefe3fffbfffffffbaeffe7f66f6g14/66efffffffba7fbffee",
  "ffefb77b7"]

/-- Packed bitset 20 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask20 : Nat := sunMask% [
  "g43/dffffffbg40/dcfffffeg17/eg10/5g12/dg170/eg18/ddg34/dfeffdg13/dg18/efffffffffddfffd",
  "g31/1fffeg19/dffffffbg39/75dffeff5g17/bg23/dg10/dff9g69/bg31/bfff7g23/7fbg33/7g17/bfbb",
  "g23/9g13/3ffbbg20/3g11/3fbdg31/3ffbfffffffff7g13/bfffffdg44/7g52/9dff9dfffffffdffbffff",
  "fffff7fffffffffdfffffffff9g41/bfddg14/bg13/df7f9dffffffbf7fffffffffbffffbg18/7g19/bffb",
  "g26/bg27/bffffag24/bg15/bg12/eg26/bfbg24/ag17/eg32/bffbg64/ddg23/cg73/dg35/dg36/3g17/5",
  "g17/bg23/cg22/7g12/7g40/bg16/7fefff777g121/efbg11/bg51/bg20/3ffag55/7g33/aeg16/bffffff",
  "fbfffbfffffffbfff9bg40/9bg36/73eg19/aeff6g13/9bg10/dg24/effffff7g12/dg28/dffffdg12/57g",
  "75/eg19/dffcg30/cg13/dcffffdcg16/7ffefffffffff7g21/bg23/7g49/afffffffff77fffeg12/bfffb",
  "ff32g10/77fbfffffffffefag156/dg36/7g31/dfffffffffd7dfffd75g16/7g11/7g12/7g10/dffddffff",
  "fff7g23/dffdf7fdf99g24/5f5g10/ddfbbf55g13/bbg26/dg13/9g11/aeg22/bfffffddg23/cg13/dg35/",
  "7ff9g11/dg20/5g22/dfffff5f9ffbg24/bfbfffffffffd59ffbf5dg27/757ff9ffffffbg11/dffffdffff",
  "fff5fffeg18/ddffffdfdffdg36/d7dfffddg30/7ffdg92/8g17/eg17/ag34/dg11/5g10/7f7g15/7fdg45",
  "/dddg16/7g11/dfffdffffffff5fffffffffdfffdg21/7g39/dffffeg12/bfbfff75dg27/577f9g35/aeg2",
  "2/bffffffdg22/ecff8g10/98fbeffcg41/efag31/7f7g15/7g28/ebg16/e7f7g17/7fefffffffff7fbfff",
  "ffffff7fff"]

/-- Packed bitset 21 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask21 : Nat := sunMask% [
  "g19/9g12/dg10/ddg46/dcg23/eg11/dg11/dg195/dfeg27/dfeg35/efffffffffdffffdg31/9g10/b9fff",
  "cfffffffdffffbfeg41/cffeg20/eg23/cg13/b9g20/bff9g58/bg17/bg26/bg35/ddg17/bfbg24/9g13/b",
  "ffbbg34/b9g31/bff9ffffffffbffbfffffffff9fffffffdg41/bg17/bg15/bf9g19/ddfffdfffffffdffd",
  "fffffffdffffdffffffdfffffffffdg73/dfffdg44/bg18/bg29/bffbg24/bffffag24/bbg52/bfffbg20/",
  "bfffag17/eg22/efffffffffbffbg43/dffddg16/cg24/dg34/efffffeg12/dg19/dg35/ddg130/bag40/b",
  "fffebfag14/eg82/ddg40/eg74/bg11/bffag89/aeg12/bfffbfffffffbbg155/dg34/ddg28/dffffdg12/",
  "dg72/dg11/ddffdg10/eg30/cg13/dcg25/eg324/dg32/dg35/dg47/dg22/dfffdg19/dffdffffffffdffd",
  "fffff9g38/dffbbg16/bbg36/9fffbg11/8fffffffdfffdg11/bfdfffcg24/cg52/bbffffffbg24/dg22/d",
  "fdg27/dffff8bg11/dddffbg30/bfdffbg18/dg12/dg10/dg11/dddg45/dfdg20/eg181/dg11/dg28/dfdg",
  "21/dffffdg53/dffffffffdfffffffff9fffbg11/dffffffffdefdg37/dffffeg12/bbg34/9fff9fffffff",
  "bbg26/affffffff9g11/d9fbg29/ecff9g10/99fbg20/bffeg55/bbeg19/eg24/eg14/effeg20/efefffff",
  "ffbfffbffffffffbffff"]

/-- Packed bitset 22 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask22 : Nat := sunMask% [
  "g43/7bfffffbg40/bffffffeg35/bg89/eg77/efffffeg59/affag13/7fffeg11/bg14/affeffbg21/7fff",
  "ffff7fffffffffbbg11/7g46/77ffff777ffeg52/bbg23/bg14/bfbbg26/bfbbg14/7fffffffffbfffbg20",
  "/bbfffffffbg15/7g35/bfbbg23/bffffbffffffff3ffbbg35/bg34/bffffffffbffbfffffffffbfbg35/b",
  "g14/7eg13/bg15/bffffbg160/bffffb7g17/7g19/bffbg26/bffag66/bfffbfffffffffbg29/bfbg20/bf",
  "ffbg12/bbbfbbfffffeg24/bfbffbg89/eff7ffefffffff7ffffff6ffeg26/effff7g30/3g59/3ffeg14/7",
  "g76/bg41/bffff3f6fffffffff3fffff777g29/eg67/bbg22/eg24/eg40/bg13/7fffffffffag55/7g33/a",
  "g17/eff3ffffffffbfffffffbfffbb7f6g37/bbg58/beg12/bffffag170/7fffffeg25/eg30/eg20/effeg",
  "29/eg18/bfffffff6fffff2g23/bfeg33/afbaffffff7g17/bfffbg17/eef7ffffffffag157/7f7fffff7g",
  "27/7g31/eg10/7ffff777g29/eg27/7fffffffffeg20/7ffff7fffbg23/ef7fffbg11/bff7g14/bg37/bff",
  "fbb7fffffffffeg23/bf7g29/3fffbfffffffbg39/eg11/bg15/7fffff7g29/bffbg23/bffbg10/7bffbf7",
  "fffeg29/ag32/eg59/6g98/bffffffffbffffffffbg44/eg32/ag26/7g15/7g17/7g29/7f7g52/7g83/bff",
  "feg12/bbg34/bffffeg32/afaffffffffbffbfffffffffbfbg29/eeffbfbffffffffbbfbg39/bfffffffeg",
  "23/bg25/7g28/eg18/7f7g27/bg15/bf"]

/-- Packed bitset 23 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask23 : Nat := sunMask% [
  "g31/bdff9ffffffffdg46/ecffcg32/cff8ffefffffdfffffffffdg35/dfdfffdfdg27/dfcg10/eeg41/cg",
  "23/eg28/eg36/effcg44/effcg42/b9fffdffffffffdfffbg43/cffcg38/cffffecg13/bg11/dfffffffff",
  "bff9g76/bg20/bbg23/bg16/ddg17/bfbg20/dfff9g16/bbg35/9fddg31/9ffffffffbbfbfffffffffbfbf",
  "ffffdg38/b9f9g17/bg15/bfdffaffffffdg25/dg11/ddg14/dfdg39/dfdg33/dfdfffffffffdg17/bg17/",
  "bfffffffffdfffffffbg29/affag108/bfbfbg20/bfffag12/babfbag30/bfbffbfag32/dffffffffdffdg",
  "17/dg20/dfffdg14/eg19/eg15/efcdfdg24/ag16/dg11/edg88/ccfffffcg34/bbg40/bfffebfaffeg11/",
  "eg37/eeg85/eg74/bg14/ag89/aeg12/bfffefffffffbag170/dg20/effdg26/dfffdg12/dg42/dg24/eg1",
  "6/dfffdfffffffeffeg30/cg14/cfdg36/effdg15/9fffffffeg27/deffeg31/9faff8ffffff9fffb8g12/",
  "bfffbg17/ecfeffffdaeg158/dg30/dfdg47/eg35/cg11/eg10/dg14/dfffffffdg12/effdfbfff9g23/ef",
  "9g11/beff9g13/bfffag17/cg19/9fffbg11/cfffffffdfffdg11/bfdfffdg20/dfffc9ffffdg46/efffff",
  "ff9eg46/dfdg28/dfff8bfbfffffffffdf9ff9g30/bfdffafc9fffbg11/dg23/dfdfffffffffdfdg28/dff",
  "ffffeffeffffffdfdg20/eg24/dg155/ddg40/dfdg26/ddfdffdg47/dfdg16/dg35/dg30/9fffeg12/bag3",
  "4/9ffffdfeffff9bg18/bfffffffaffffffff9ffdfffffffffdfdfffdfbg24/cff9g10/b9f9dg43/ecg34/",
  "bg16/bg24/bfffeg12/baeffeg30/bfffffffeffffbffff"]

/-- Packed bitset 24 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask24 : Nat := sunMask% [
  "ffffff99f9f9aabfaa99999fcceccc9b8cc8ffffffa898af88aa8f88a8e8cecccf8bf888ffffff8c88fa89",
  "88f8ccccccffffff99fb9ffafaeafffffff889888f898a898888aeebaaffffffdffdfdffffffccdcffcccc",
  "fcdcdcecddddfdccdcefcfeeeefceceecccdffcffcfccfccedccccfecdecfcccccecffffffddg16/ddddfd",
  "cfdcefccccecg18/efeefecfccffcdfcfcddfcffdfccffeffeffcdeefcddccfccdccffcdfcfccdccfcdddd",
  "ffffeefeg12/dfdfffeffefeffffffcdcdfccfccfecdccfcg12/99fff9bbaafa88a8ff88f8fa98fff8d98a",
  "f999d9ff88aaf8f888f8ffffff89fef8b99ff9ff89fa8988f8cfccfcffffffdg17/8c89f8cfcdfeefccfca",
  "aebfafffffffff9b9fffffffba88ffaa88ffbbdf9fba888fffffffaba88faffabfeeecffbf889g13/ba8f8",
  "fae88cffffffffbb9bfffaaafffffffae988fffaaafbb988fbebag15/bbbbf9999ff99999f9df9fffbbbbf",
  "ddddff9bb99f9fdb9ffdfdffbf999f999fbfd99fbfd99fff99999fffffffddfdffbbbbbfffffff99d99ff9",
  "99bf9d9d9g12/ddfdffeefeee88f88f898888ffffffd988a9c898af88aac888c8a8cfccff89fc88aabaaa8",
  "888fa8988f8999999fffffff99b9bbbfbbffffffffa89989f999f88c888effbaaffffffddfffdeeeeefcce",
  "ecfccccecdccccdffcccfffffffcceeccffdcecccecefedfcccefccfcccfcfecdccfcfcccccffffffddffd",
  "feefefeffffffcccdcccfcccecccceefeffeeg12/aaaafa88f8ff8888fa9b8efafbfafa89d8fffbbbfb888",
  "ffaccccff89f8fa8988fa8888facdccfeg12/999bfbfabafaffffff88abfaaffbff9999fbaaeg15/eefeee",
  "8f988f889888fffffff99f8888f98f99bb999898afccdcff89faa8aabafac8f8faabfafe889888fffffff9",
  "9b9baabaaaffffffc899c88f9a8a989888feffeeffffff99f9f9aaafebd999ff8888cd9c8c89db8c8b8898",
  "ff88aa898888adccccffffffff88c889f898fb8988f9a98889ffffff999b9baabaabffffffa889898f888b",
  "99f99beeefefffffff9df9bdfeaaaa9c888f8c88fa9d9d99dd88888c98ffcceeccffffffcccccf8ff9a88f",
  "88888c98ffcdccfc8c8f88ffffffbfbbbbfebaag19/8c88f8g12/bffffbfaaffaaabfafaf8f8afa8f88f9c",
  "fa8aabfafa8af88a89fa8eccfcfabffaaa88f98aaaffae98ff8g12/b99fbbfbffbbffffffa88f88ffffffa",
  "ccfc8aaefaafffffffffdfdfababafabaeffebaaafaddc8ff9888fffffffabaf8ffffffffdddffffff8fe9",
  "88ffa98fafbd8fcfa9a8ffffffffbbbbbg13/a9988ff98cffffffffafbaaffffffbbfbbfaaefaeaaebafbb",
  "fbbfbaefaefbebaeabfbafeeefeeaaebaeefefffabfbaeaaebafaaebfeabebfeeeefeefffffffffbbfaafb",
  "aeffffffaaebaeafebaeaefbbeaaebbeffffff99fff9aaaffa888fff898ff8988ffafbaffa889fff88afff",
  "cf8ffccccfffdbfff888cff8888ffe89fffc89eff8ffffffbbbffbfebffeffffffcccffc8f8ffad99ff9ee",
  "fffeffffff99fdbdaafaaa88f88fc8f888bafeaaddf88a88f88fffffff88faacccfecfffffffccfffc88f8",
  "fa89f8f88afc88ffffff99ff9ffafaaeffffff88f9cfcff88a88ff88g12/9df9ffaeaaea8c88ff8c98c89d",
  "9dd9ddccccccdccf8cafc89d9ff9ccccfffdfccf8c98f88f88faafaafa8eccc9ffffffdd9bfbeefeeeg12/",
  "8f88da8d89c8bffbfbffffff9bfbf9abaaaa8aa88f8aa8f89a8c88dff8c88ad8cf9abf8a8f88a8cfcdcf8b",
  "f8988a8fc88a88faabfafa8a8888fffffffb9b9bafbaaaffffff8a8988afc88acecccdaafbaafffffffdfd",
  "fdffffffddfdffddddfdfdddfdddddfdffffffddfffddfddfddfddffddfdfdddddfdddfdffddfdfdg30/dd",
  "ddffdfddffddddg14/99f9b9aaabbaccccdff99999dcccdcd98a9888989f98fa9898f8b8ccccdff9f8988f",
  "89f88888ffc98ff8aaaebaffffff999b9faababafffffffc8f98ff999fbd9999aaebbaffffffb9f9b9baba",
  "aaa8888ff88c98f8accff98c88a8d89fa8aa88ffffffeecdcff9f8a8a88a8abd99fbedecfeb9d999ffffff",
  "b99b9baabaaaffffffb9f9f9bf8a8aa8988afaefaag18/acf88f8cf8889cfe88ddff88aeffafccfecc8cf8",
  "a8ccfccf8df8888cf8888dfffa8df8fb9df999ffffff9dfb9bfefaaaffffff8cf98afffaaafcf988aefbba",
  "g12/aabeffccccffccedfcffffffd988f8ccdcff8afaf88888fcfccfffffffff88a8f88888fa898cf8a888",
  "f8ffffffd99bfbaabafaffffff8889f88f88faa888fcfaeffaffffff9bf9ffaffaee8889cfccccdc99bdfd",
  "d988cc8899cff8eacc9888eccffccfabffee899cec8898fea988fcc888fcffffff999bdfeabafefffffff8",
  "ffcf9f99df8988ccaffbeeg151/dfdfffffffffdfddffffffffdfdddfdfdddfffffffdffdffdfdfdfdfddf",
  "fdfdddfdfdfdfdfdfffdfdfdfdfdddfffffffdg17/dffdffffddffdfdddg12/d9fbb9ffffffd9b99fd8a88",
  "8f8ac8adbac88d8b88fd8aa88daf8a8feeeefd9f888d8a888d8bafad9eff8f8ef8fffffffd9bf9bfefeeff",
  "fffffdfa988fffffff8a888faebbag12/aeabae8f89ff88e99c98fddcdb898c889f8f88eb8cfa8faccccdc",
  "f89f98cc8a98cf889fea989fcf9999dffffff999b9feeffeeffffff99999d9fcffe88898caefbaeg12/abe",
  "abebaeaffbaeaaebaefaefbeaaefafaafaaefeeaaeaaeeeeeeffffaeeaaeeeeaafafeafeafeaaebfefffff",
  "ffbffffaafffeg12/afeaaeaaebaebbfbbf"]

/-- Packed bitset 25 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask25 : Nat := sunMask% [
  "ffffff99f9f9aaafaa99999fcccccc988c88ffffff88988f88aa8f8888a8cccccf89f888ffffff8888fa89",
  "88f8ccccccffffff99fb9ffabaaafffffff889888f888a888888aaebaaffffffddfdfdffffffccccffcccc",
  "ecdcccecddddfdccdcefcfeeecfcccecccccffcdfceccfccecccccfecdccfcccccecffffffdddg15/ddddf",
  "dcfccefccccecg18/efeefecdccffcdfcfcddfcffddccffeffeffcdeefccdccfccdccffcdfcfccdccfcddd",
  "dffefeefeg12/dddfffeffefeffffffcdcdfccfccfecdccfcg12/99fff9aaaafa8888ff88f8f898fff8d98",
  "8f89999ff88aaf8f888f8ffffff89f8f8999ff9ff88fa8988f8cfccfcffffffdddg15/8889f8cfccfecfcc",
  "fcaaebfafffffffbf9b9fffffffaa88ffaa88ffbbdf9fba888fffffffaaa88faffaafeeccffbf888g13/ba",
  "8f8faa888fffffffbbb9bffbaaafffffffaa988fffaaafaa888faebag14/bbbbbf9999ff99999f99d9ffbb",
  "bbbfddddff9bb99f9f9b9fddfdff9f999f999f9f999fbf999fff99999fffffffddfdffbbbbbfffffff9999",
  "9ff999bf99999g12/ddfdffeeeeee88f88f888888ffffffd9888888988f88aa888888a8cfccff89f888aaa",
  "aaa8888fa8988f8999999fffffff99b9bbbbbbffffffff889889f999b888888afebaaffffffddfffdeeeee",
  "fcccccfccccccdcccccddcccfffffffcceeccffcceccccccfcdfccccfccfcccfcfecdccfcfcccccffffffd",
  "ddfdfeefefeffffffcccdcccfcccecccccceeefeeg12/aaaafa88f8ff8888fa988cfafbaafa8898ffbbbbf",
  "b888ffaccccff89f8fa8888fa8888facdccfeg12/999bfbfabafaffffff8889faaffaff9999fbaaeg15/ee",
  "feee8f988f889888ffffffd99f8888f88f99bb998898afccdcff89f888aabafa88f8faabbafa889888ffff",
  "fff99b9baabaaaffffff8899888f988a889888eeffeeffffff99f9f9aaafab9999ff888889988c89d98889",
  "8898ff88aa898888a9ccccffffffff888889f888fb8988f9888889ffffff999b9baabaabffffff8889898f",
  "888b99f999eeefefffffff9df9b9feaaaa8c888f8c88f89d9d99dd88888c98ffcceeccffffffcccccf8df8",
  "888f88888c88ffcdccfc8c8f88ffffffbfbbbbfebaag19/8c88f8g12/bbfffbfaaffaaaafafaf8f88b88f8",
  "8f98f88aabfafa8af88a88fa8eccfcfabffaaa88f88aaaffaa98ff8g12/b99f9bbbbfbbffffffa88f88fff",
  "fffa88f88aaefaafffffffffdfdfabaaafabaaffabaaafa9c88fb9888fffffffabaf8ffffffffdddffbfff",
  "8fa988ffa98fafb98f8fa988ffffffffbbbbbg13/a9988ff988ffffffffafbaaffffffbbfbbfaaefaeaaeb",
  "afbbfbbfbaefaefbebaeaafbafeeefeeaaebaeeeefffabfbaeaaebafaaebfeabebfeeeefeeffffffbbfbbf",
  "aafbaeffffffaaebaeafebaeaaebaeaaebaeffffff99fff9aaaffa888fff888ff8988ff8fbaffa889fff88",
  "afff8f8ff8cccfff89fff8888ff8888ffa89fff8888ff8ffffffbbbffbfabffaffffffcccffc8f8ffa999f",
  "f9eeeffeffffff99f9b9aafaaa88f88f88f888bafeaad9f88888f88fffffff88f8a8ccfccfffffffccfffc",
  "88f8fa89f8f888f888ffffff99ff9ffafaaaffffff88f98f8ff88a88ff88g12/9df9ffaeaaea8c88ff8c88",
  "c89d9dd9ddccccccdccf8cafc89d9ff9ccccfffdf8cf8c88f88f88faafaafa8c88c8ffffff9d9bdbeefeee",
  "g12/8f88ca8c88c8bffbfbffffff9bf9b9aaaaaa8a888f8a88f89a8c88dbf8888a988f8aaf888f88a8cecc",
  "cf8bf8888a8f888a88faabfafa8a8888ffffff9b9b9bafbaaaffffff8a89888f888aceccccaaebaaffffff",
  "ddfdfdffffffddddffddddfdddddfdddddfdffffffddfffdddddfdddddffddfdfdddddfdddddffddddfdg3",
  "0/ddddfddfddffddddg14/99f9b9aaaabaccccdff99999dcccdcd9889888989f88fa9888f8b8ccccdff9f8",
  "988f88f88888ff898ff8aaaabaffffff999b9baababafffffff88f98ff889f999999aaebbaffffffb9f9b9",
  "aaaaaaa8888ff88888b88c8ff98888a8988fa8aa88ffffffeccccff9f888a88888b999fbedccfcb99999ff",
  "ffffb99b9baabaaaffffffb9f9f9af888aa88888faefaag18/8cf88f8cf8889cfc88ddff88aeffafccfecc",
  "8cf8a8ccfccf8df8888cf8888cfffa8df8f89df999ffffff9dfb9bfefaaaffffff8cf988fffaaafcf888ae",
  "fbaag12/aaaafaccccffccccfcffffffd988f8ccdcff88faf88888f8fccfffffffff8888f88888fa8988f8",
  "8888f8ffffff999bfbaabafaffffff8889f88f88fa8888f8faeffaffffff99f9fdaffaee8888cfcccccc99",
  "9dfdd988cc8898cff8aacc8888eccffccfabffee8888cc8888fe8988fc8888fcffffff999bdfaabafeffff",
  "fff8ffcf9f99df8888ccafebeeg151/dfdfdfffffffdfddffffffffdfdddfdfdddfffffffdffdffdfdfdfd",
  "fddffdfdddfdfdddfdfdfffdfdfdfdfdddfffffffdffdg14/dffdffffddffdfdddg12/d9f9b9ffffffd9b9",
  "9fd8a888d8ac88d9a888d8b88fd8aa88d8f8a8feeeefd9f888d8a888d8a8fad9aff8d8af8fffffffd9bf9b",
  "fefeeeffffffdfa988ffffffd8a888faebaag12/aaabae8f89ff88898c98fd8cd9898c889f8f88ab8cf88f",
  "accccdcf89f98c88898cf889fe8989fcf9999dffffff999b9feeffeeffffff99999d8f8ffe88898caaebae",
  "g12/aaeaaeaaeaffaaeaaebaeeaefbeaaefafaafaaefaeaaeaaeeeeeeffbfaaeaaeaaeaaeafeabeafeaaea",
  "feffffffbbffffaafffeg12/afeaaeaaeaaebbfbbf"]

/-- Packed bitset 26 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask26 : Nat := sunMask% [
  "g26/eecdffdeddffffffffdcefffeecfffecedffeg24/dfdg21/eg10/cfcfffcdcfffffffffeg165/dffff",
  "ffffefcfffeffdffdffffffffdfffffffeffcffeg24/efeg12/dffffffffefeffffffffefffdg23/bffffb",
  "ffffffbffffffffefafffff8ffbff9ffddffbfaffcffacfcg24/bf8ef8fffffeg32/cdfeffffffbfeg12/b",
  "f9g14/afffffbff9ffbg23/eg30/dg10/bbfbfffffbffffffffedg16/ebg28/9bb9ffffbfffbbbbffddfff",
  "ffffdfffdb9ffdg12/9fbffffffff99fffffbbg27/dfffffdfbbg30/9fffffff8ff8ffffffdf9fffdfdg17",
  "/cfffffffffbffffaffffffbfaffafffffbg11/bg14/efffbfdg321/dfffffff9a9affffffff9ff9ffffff",
  "9fff99ff98afffdcffffffffbffefafffffffffefffffceefffffffffbdbg14/dddf9ffa9bg162/bffbfff",
  "fffffbfffffbffafbffbffbfffbfbfffefffffffeg18/bg13/eefeg12/bfbbfbffbeg50/bfffffbf8f8fff",
  "cffdfffffdffffffbffffcffffffffeg13/9cffffffffdffdg22/bfffffffffcfeg28/dfdg22/d8fffdddg",
  "21/ddg10/c8g10/cfcffffeg11/bg16/ddffffcg36/eg12/eg17/eg22/eg12/eg22/eeg10/efffffeeg162",
  "/dffdffffffffdfff8g10/ebadfffdfdfffdg16/eefffffffdffffdffffffdffcf8fffffaffffffdfff9ff",
  "fffaeg10/cfdfff8bg18/bg11/9fffffbf9af9ff9ff9g18/bf9ff9ffdcffffffff9ff8f9ffffffbfbbfbg1",
  "2/dfbbfbfffeg14/9fe8fbg453/9b9g22/dfffffbbffdfdffffb99fffffffffddg10/bg11/dfffff9bbg10",
  "/9bffffbbg14/dfdg31/bfffcg10/ed9fffff9fffffffffecebff9f9fffccg22/bfbg12/bffbdffffffbff",
  "fffffffddg16/bg20/dfffffffeffcg21/afabfeafeffcfffffffff9ff8g17/efaffffffdffbfbbg13/eff",
  "fbfcafaffffffffefffffffffdffdffffffffdfffcfffdedefffffdffffffdfddcfffffccg18/dffceefff",
  "ffffffcfffffcfeg17/eg10/cfffdfdg179/dg12/dfffdddg10/dffffdfdfffddg10/dfdfffffffffdg36/",
  "dffffddg23/bdg10/9fffae9fffee9fffbdddffffffffae9cfffdfcffeeg11/dfeffffffffeffcg16/9fff",
  "feg10/edg38/bfffffbffb9dffffdcffdddfdfffdfdfffffff9facg12/dff9acffffffbf99fcfffbbg17/e",
  "g25/bffbg26/bfeaaefffffefffbbfffffffbfffeeffeeeefffeefffffffbffeffffffffbfebfffffbfeg1",
  "7/eg12/bfeaag13/"]

/-- Packed bitset 27 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask27 : Nat := sunMask% [
  "g44/dg77/cfffffdg11/eg206/dg62/eg27/bg52/dg29/dg65/9g92/bffbfffffbg26/eg56/dfffff9g17/",
  "bg50/dffbg56/dg44/bfffffbg26/efffffdg597/bg46/eg35/eg12/bfbffbg68/eg56/dg32/eg97/cg12/",
  "cg34/dg41/eg30/eg35/eg22/eeg10/eg169/dg11/dg23/dg29/dg11/dg77/dg35/bfdg15/bffffbffffff",
  "bffffbg12/dg23/dffffbg455/dg32/dfdfffffd9g41/bg17/bg52/eg36/9g29/bg23/bg10/dg72/eg48/d",
  "g47/dg11/dg23/dfdffffffffcg41/eg17/eg14/dg218/dg95/dg20/eg17/bffffffffdg17/eg11/eg96/d",
  "fffffdfffffffdg15/dfffefffffffbg27/eg25/bg57/eg19/bg11/bg10/eg48/"]

/-- Packed bitset 28 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask28 : Nat := sunMask% [
  "g26/effdffdg11/dfffffefffffeg30/dfdg32/cfffffeg11/eg176/dg26/effdg62/eg32/bffffffbg40/",
  "dg29/9g38/ddffffffffbg31/ag113/eg29/bg32/bg17/bg53/bg41/dg429/bg20/bg14/dg29/dg13/bg15",
  "/dffbffbfbg165/bg14/bffbfbg77/bg54/bfffffbfafffffeg15/bg40/dg32/eg84/dg23/dfdg33/dg395",
  "/dg74/bfffffbfdbffffdg21/bfdfffffddg23/bfbg36/bfe9fbg453/9f9g32/dg18/dg23/dfffff9g113/",
  "dg23/bfbg51/bg28/effdg26/efffffdg77/eg12/dg16/dg17/dg42/dfffffdg34/dg218/dfffdg65/dg40",
  "/afffffeg17/bffffffdg64/edg38/bfffffbg31/9g81/bg29/bfebg28/eg36/bg32/bffbg14/"]

/-- Packed bitset 29 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask29 : Nat := sunMask% [
  "g32/defdffffffffdfffffeeg76/dg11/eg165/dg14/eg14/dg10/dg51/eg14/dg23/bffffbg23/dg12/bf",
  "affffffffdg29/dg50/eg12/bf9g23/dg68/bffbfffffbg26/ebg61/dg15/bfbfffffffffbfffffbbg35/b",
  "bg56/dg44/bfffffbg32/dg321/dg29/9fff9g19/bffefbg15/eg13/bg22/bbg162/bffbg35/eg56/bffff",
  "bfffeg64/cffdg41/dg11/dg88/ddg40/cg12/dg16/bg59/eg89/eg181/dg11/dg14/effffffffdg29/dff",
  "ffdg84/dg13/dffdg20/dffdg12/dffefdg48/dg460/dg22/dg11/dffffb9g22/bg17/bbbg10/bbffffbbg",
  "16/dg46/eg17/efffffffdg27/bfbg23/bg27/bg20/dg53/9g22/bg11/bbg19/dffbg18/dg11/dg23/dfdg",
  "30/eg17/eg34/dg236/dg76/bg21/eedg15/aebg53/bg79/dfffffdfffffffdffdg12/dffbfdffffffbffb",
  "fffffbbg17/eg83/eg19/bg11/bg45/bg13/"]

/-- Packed bitset 30 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask30 : Nat := sunMask% [
  "g29/dffdefdffffffffdcffffeeffffeeg31/dg21/eg10/cfffffcdg10/eg165/dg10/dfffeg14/dffffff",
  "feffdg51/eg10/efffdg28/bg26/bffbffddg10/bffdg24/bf9ff9g38/ddffffffffbg31/bfffffbff9ffb",
  "g65/bffbfffffbffffffffeg17/eg29/bbb9ffffbfffbbbbffddg11/db9g15/9fbffffffff9bfffffbbg27",
  "/dfffffffbbg30/dg10/dffffffdg47/bffffbfffffbg11/bg18/bg323/dffffffffb9bg11/9ffffff9fff",
  "9ffffebffffdg29/deg10/bfbg15/ddfbffabbg165/bg14/bffbfbfffffffffbfbfffeg26/bg32/bfbg60/",
  "bf9ffffffffdfffffdg44/dffdg32/cg55/d9fffdddg33/cdg12/dffffeg28/ddffffcg36/eg89/eg11/eg",
  "172/dg12/cg10/ebfffffdfffffdg16/eg13/dg11/dg34/cfffff8g31/dfffffbfbffbffbffbg18/bfbfff",
  "fffcg11/8f9ffffffbfbbfbg14/bffbg18/bffafbg453/9b9g22/dfffffbbffffdffffb9g10/ddg10/bg17",
  "/9bbg16/bbg63/ef9fffff9g12/bffdf9fffdg23/bfbg12/bffbfffffffbfffffffffdg17/bg20/dg10/dg",
  "26/eg15/dg55/cg11/eg21/dfffcfffffdg13/dfffcfffffcg23/eg47/dg202/dg19/dfffdg11/dfdg51/d",
  "g36/dfffbf9fffee9ffffddfffffffffbf9g10/eg11/dg46/edg44/bffb9dffffffffddffdfffdffffffff",
  "fdfadg12/dff9fdffffffbf9bfdfffbbg17/eg55/bg15/bfffffffbfffefffeeeffffeeg10/effffffffbg",
  "41/bfeeag13/"]

/-- Packed bitset 31 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask31 : Nat := sunMask% [
  "g27/dffffceg10/dcffffeeffffecfdffddg25/dg21/eg10/cffdffefffffeeffffeg165/efffffeffdfff",
  "ffeffffdfffeg13/cffcffdg12/cfeg11/eg18/effefeffffffffcdfefffdffefeefeg17/bffffffbfffff",
  "bffdg10/bffbffffffbfbfffffbg15/bffffbffffffbf9ffbg32/ddffffddffffffffbffffbg32/bfffffa",
  "g74/bg20/bffbffeg30/bffffffbfffbbbbg16/bbg15/bfbffffffffbffffffbbg34/bfbfffbfbg24/bfff",
  "ffag16/bg12/ag29/bffff8g18/bg17/bfffffbffffbfffffbg306/effffffff9bg11/bbfffdffbffbbfff",
  "febffffcg20/affffefffdbg12/bfffefafffffffffdfcaffababffbbefffffeg153/bffffffffbfffffbf",
  "fbffffbfbffffabfeffeffeg23/bffffbffffffeffffeffffbg12/bg24/afbafag24/afffffbfffbfffeff",
  "ffffffeffffffafffbg19/effffeffffffffbffdg12/bg22/cffffffeffffeg45/dfeg33/cg13/cg33/dfc",
  "g17/eg18/eg22/effffffefffffeg17/eg11/effffeg18/effffeg23/eg159/dbg22/ebffffffefffdg11/",
  "efcfffeg13/eg11/cfffcg17/ebeg16/bfffffbeg15/9ffffffffbfffffbfffffffbg15/bfbfffbfbfffff",
  "fcg11/cffffffffbfbffbg36/bff9fbbg10/bg153/dfdg14/ddffffdfffffddg16/ddfdfffdg11/dg46/dd",
  "fffffdg167/db9g15/dfffffefffffdbbfffefffffebg10/dg11/eg17/dbg17/bbg21/eg26/bg14/efffff",
  "fffefffffeg14/dg25/bg23/bfffffffffdg17/bfbg18/efffffeffdg26/efedfcffdg12/dffffffffefff",
  "fefffdg14/effffeg12/efeffeffeffeffeffeg77/eg59/eg189/dg19/dfffdg11/dg17/dg35/dg42/bfff",
  "eebffffdbfffffffffafbg22/cg35/eg10/edg10/afbfffffbg19/afffffafffbfffffffffdg17/9fbg17/",
  "bfffffffaf9fffffffbg13/eg27/bg31/bffbg10/eabeffffffafffffafeefefffeg11/effffffffafffff",
  "fffbg14/effffeg12/afeabfafebfeffffff"]

/-- Packed bitset 32 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask32 : Nat := sunMask% [
  "g32/dg12/dffffefffffedfdg29/dg32/cfffffefffffefffffeg185/dg17/effdffdg12/dg46/cdg10/eg",
  "20/bffffffbg19/bffbg44/bffbg32/ddffffddg46/bfffffbg101/eg37/bfffbfbbg16/bbg17/bg16/bg3",
  "6/bfffffbg47/bg12/eg34/9g36/bg323/eg22/bfffdffbfffbfffffbffffdg29/dg13/bg15/dffaffbbbf",
  "ffbbg160/bg29/bffefffffeg23/bg34/bg24/eg29/ag13/eg15/ag23/eg16/dg42/eg50/dg35/dg13/dg3",
  "3/dg68/eg23/eg249/bg10/dg43/dfffdg18/bg17/bfffffbg16/bffffffffbg13/bg21/bfbffffffdg11/",
  "dg10/bffbg36/bff9fbg453/df9g27/dbbg21/dg29/dbg17/bg79/eg14/dg25/bg51/bg20/efffffeg29/e",
  "feg18/dg58/efffffeg330/dg19/dfffdg11/dg100/efbffffdbg34/dg46/edg10/afbg25/afffffeg13/d",
  "g17/9fbg27/9fffffffbg88/bbfffffffafffffafeg36/bg32/affbbfffebffffffff"]

/-- Packed bitset 33 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask33 : Nat := sunMask% [
  "g32/dg17/efffffeffdg29/dg32/cffdffefffffefffffeg185/dg17/effcffdg14/eg11/eg32/cffeffff",
  "ffffeffeg17/bffffffbg19/bffbg14/bg15/bffffbffffffffbffbg32/dfffffdg14/bg32/bfffffbg101",
  "/eg37/bfffbfbbg16/bbg17/bg53/bg36/eg16/bg12/eg34/ag360/eg22/bffffffbffbg55/bg18/effffa",
  "fffffefffffeg153/bg29/bbfefffffeg23/bffffbg11/eg42/efbbfag38/eg44/effffffffbffdg35/cg1",
  "1/eg95/cg35/eg36/eg29/eg23/eg16/eg208/bg23/bg54/dg22/bg17/bfffffbg16/bffffffffbg35/bg3",
  "4/bg41/bg11/bg155/dg20/dfffffdg17/dg65/dg176/9g82/bg17/bg79/eg40/bg53/bg18/efffffeg29/",
  "efeffcg29/eg47/effeffeg77/eg59/eg209/dg116/efbg87/eg11/afbg25/afffffeg13/dg17/9fbg27/9",
  "fffffffbg41/bg46/bbfffffffafffffafeffeg66/efffbffffbffffffff"]

/-- Packed bitset 34 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask34 : Nat := sunMask% [
  "g27/dffffdeg11/cffffeeffffedfdffdg26/dg21/eg10/cffdffefffffeeffffeg165/eg14/effffffffe",
  "g13/effdg15/eg32/effeg10/edffffffffefeeg19/bffffffbfffffbffdg10/bffbffffffbfbfffffbg29",
  "/9ffbg32/ddffffddg46/bfffffbg74/bg20/bffbffeg37/bfffbfbbg16/bbg17/bg16/bg36/bg30/bffff",
  "fbg16/bg12/ag34/9g36/bfffffbffffbg312/effffffffbbg11/bbfffdffbffbbffffebffffdg29/dbg12",
  "/bg15/dffaffabbbfffbg160/bg14/bffbg11/bbfeffeffeg45/bg12/bg24/effeg97/dg35/dg57/dg35/c",
  "g13/dg33/dfdg36/eg29/eg59/eg188/dbg22/ebg22/efdfffeg25/dfffcg36/bfffffbg16/9ffffffffbf",
  "ffffbfffffffbg21/bffffffffcg11/cg10/bffbg36/bff9fbbg452/df9g27/dbbg21/dg29/dbg17/bbg63",
  "/eg14/eg14/dg25/bg23/bfffffffffdg38/eg35/efefffffdg45/eg17/efeg11/eg330/dg19/dfffdg11/",
  "dg53/dg42/bfffeebffffdg10/afbg22/cg35/eg10/edg10/afbg25/afffffbfffbfffffffffdg17/9fbg3",
  "5/bg13/eg27/bg31/bffbg11/bbfffffffafffffefeefffffeg11/eg17/bg32/afeabfbffbffffffff"]

/-- Packed bitset 35 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask35 : Nat := sunMask% [
  "g32/eeg11/effffeeffffeg54/eg10/cfffffefffffeeffffeg165/efffffeg13/dfffeg13/cfffffdg45/",
  "eg13/cg39/bfffffbg13/bfffffffffbfbfffffbg29/9g35/dfffffdg53/ag95/bfffffeg37/bfffbg19/b",
  "g35/bg73/ag29/ag53/bg434/eg17/eg388/bg132/eg86/eg29/efffffeg29/eg23/eg189/bg22/ebg95/b",
  "fffffbg16/bffffffffbg29/bfffffbg20/eg250/dg17/dg65/dg198/eg11/efffffeg23/eg18/bg17/bg4",
  "9/bg14/eg14/eg113/efffffeg59/eg23/eg19/eg11/eg467/eebg15/afbg22/eg35/eg10/eg11/afbg25/",
  "afffffbfffbfffffffffdg17/9fbg25/efffffffffbg13/eg27/bg31/bg13/eaffffffffafffffafeg18/e",
  "ffffffffeg23/eg17/effebffffbffffffff"]

/-- Packed bitset 36 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask36 : Nat := sunMask% [
  "g11/dffffffffddfffdfffdffcefdfffffffcdcffffeefffcecfdfefdg15/ccdfffddffdfcccfdg15/efff",
  "ffffffccffdffcdffffefffffefffffffffdffdfdfffffffffefffdfdfddcfeedddddfddfdfefdfeeeffee",
  "eeffcfdffffffffdffcefdccdffdffffffeeeg26/ddddfddfdcefffefeg21/eeffdfecfffdfdfdddffffdf",
  "ecfffffeffdfeeffddecfdddg16/ddfdg29/effffffffddefffdfefffdffffdg13/bfffbbffbffbae9fff9",
  "f9fbb8fff9ffcaf9bdd9ffbfeafff9ccf9g24/bffbfbffccfdg25/cc9f9ffcdffffeffdbaeffbg11/dffff",
  "fffbb99ffbbf9ffbbff9fbf98fffffffffbb8ffffffffeffcg39/bbfbfffbbbfffffffaebabfffbebffbfc",
  "fffeg18/bfffb99fff9b9b9f9dfbfffbbbbfdddffffbbbff9fdb9g13/9f9fbfffbfbfddbfffbfbbbg25/99",
  "db9ffffbbfbfff9g24/9af99fbb9999ffffffdfcdfffa9bbfffafdf9addbffffdg14/9a89fbbffbfb9b999",
  "9fffffffbbbbbbffbbg13/9f999ffaffbbfffbffffffffddfffdffefffdeeecffdddfddddfddffeeffffff",
  "ffdfffdfffdceddcfdeg14/eg11/cccdg16/effffffffdccdefdfcdcfdeffeg19/bfeaff9af8ffbfb9fb9b",
  "aefbfbfafb99f9ffffbbff98affbdcfcffffffffbbfafbd8a9fbdg17/bfbbfbffbafbfffffff8abfbg12/b",
  "ag19/eff9f98afb99999fffffff99f89bff9df9ffb9fbabeaffcfdffffffffbafafbffffffbbffff989899",
  "fffffffbbbfbffbaabffffffd999fbbfbaab9aff8g157/9df9ffffeaffbeaaefbdf9fbfffffffd88c99c98",
  "ffdfffcfffffffdcfccfffffffdffefdfffffffddffd9c9fdfffffffbffbfbfffaeg20/eeffdg20/efffbf",
  "bfafbf9ffbfb9f99f9cff9feffefffffffb89fa9fcffdfffffffb8ff9bbaaffbf99ff9g31/98fafffffffb",
  "eefc9g21/bfffffbg12/c9fffd8g10/bg11/ddg10/dcffffdfffffbfdfffb9g10/bbg16/dfdfff9g11/bfb",
  "g14/effffeefeffffffffeefffffefefffffffffeffffeeg16/efffffeeg31/efffffffffefefffefeffef",
  "ffffeg155/dfdffbffbff9ffa8ff9f999bbfeafddffcf9dfa8fffffff99feadfffeefffffffddfffd99f9f",
  "bf9fbf99bfcf9ffffffbbffbg13/d9f9effffdcfdbff9bg12/dffdffffefffdeccfffddffdfddfffddcccd",
  "fefeefdfffdfdddffddcfcffffffffddfcfdg12/deccdg34/effdfefcdg13/bg11/aac8ffbbdf9faaeffff",
  "fceffafccfffbfffffacb9fffddg15/adfbfbfffbfafc99fffffffbbfbbffbebbfffffffbbdb9ffec8bfef",
  "fcdfafffbfffffffdfffdffffffdffdfffdddffffffffddddg14/dfddfddffdffffffffddfdfdddfdffddf",
  "ffdg30/ddddffdfddg165/9f9b9bffbffbbf99ffffffff8fecff9fca9b8fadfbffa8ffffffffefdcffffff",
  "fb8facfbffdfbfdffffb9f999ffffffbbfbbbbfffabg15/a8g31/bef8cfffffffdffecffdffa9ffffbfdff",
  "fcf9cffa9fcfccffffffffcfcfd9dffffddfbfbg12/bffbbffffeabffffffdcfdfbfffaabffffffbefbfbg",
  "18/deeffffdg10/d98ff9dddg10/89ffdfcg10/98fff9bbafffffffffb88ff9fffffffbbffbbfbffffffff",
  "fda8fff9f8ffbbaaffdfaeffbffffffdffdffffffffdecdcfffdddfdfffffffeeefdcddcfffefcfffffffd",
  "ffcdffffffffdfcefdedffffdffffdcccg17/efffffffffcffefdfdfffffffdg158/dg33/dg13/dfffdfdg",
  "11/dfffdfdfffffdg35/dg15/dg12/ddfbffffffffdfb99ff9b99ffcee9fdbecdfdcfedfdfaa9ffffffffe",
  "feffffffffd9f9fffffffffdfffffaefbffffffffbbfbg13/dfa9bffffffffeafbffbebg17/bffff99fff9",
  "f99df8ffdfffddedf99f9ffffbfffadfadfcffeffffffff9f9fdf899fffb9bfdf9999dg16/effffffff999",
  "bdffffffffbf8dg18/bffafffaeaffbffbbfbaefffffeabfffffffbfffeffeeeeffefeefffffffbafefffa",
  "fbffbffbffbaebfffffffffbg22/bfeaafbaefaffbfbff"]

/-- Packed bitset 37 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask37 : Nat := sunMask% [
  "g25/dfffdffdffdfffffffddfffffeeg27/ddg10/ddffdg32/cg177/dffefffdfffdg18/dg62/eg43/bfff",
  "ffffafffff9fffbb8fff9fffffffdffffbfebg40/cffdg43/eeg31/dfffbff9g68/bbfbfffffbg26/eg24/",
  "bfff9bfbffddg10/ddfffffbbbg20/dfbfbg13/bfbbbg34/bbg33/b9fff9f99g14/dg35/9ffbffffffff9b",
  "99fffffffffbbbg20/9f9g10/bg164/dfffffbfbffbbbbffbg14/bbg28/bffbg18/bfbbfbfffffbg48/dff",
  "fffb99f9bg18/9fff9g19/bffefbg13/89f9bffffffffbbfbg18/bffebbg163/dfbfffffffffefffffdfff",
  "bg13/ddeg46/dg12/bfbfffeg56/bf9ffbffdffdg37/9ffffbfbffbg94/ddg40/cg29/bg56/effeg50/eg3",
  "8/eg17/effffffffeg155/dg10/dffeg11/effffffffddg28/ddfffdg17/dg66/defefffddffdfddg10/ef",
  "feg25/ddfefdg13/ecfdg34/eg453/dfffdg19/dg11/dffdffffb9g22/bg15/dfb99g10/bbffffbbg16/dg",
  "34/affffffffdffeg14/dg53/bffbfffffefbg24/bffbg20/defffffdg16/dddg27/9dfffbg13/ccff9g11",
  "/bbg17/bfcffbfffffffeg10/dg11/deffffffdfffdg11/dcdg28/dfeffdfdg10/cdg35/dg236/dfdg86/d",
  "ff9bf9ffcee9g15/aebg20/dg17/aeg10/bffbg32/bg25/bfffbffbff8ffdffffffffddfdffffbg23/bfdf",
  "d9g10/99b9dg72/bfffbfbag16/bfffeg19/bafeg15/ag34/bffeag13/"]

/-- Packed bitset 38 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask38 : Nat := sunMask% [
  "g21/dfffdfffffffefffffffffefcffffeefffdecg21/dfffffddg24/efffffffffecfffffeg11/eg165/d",
  "ffdg17/dffffffffdffffffdeffffdg49/efffffffffdeg39/bafffff9fdfffcffffffeafffffdffbfebff",
  "fdeg27/bfffffffcg28/dcdffffcdffffffffbeeg28/bbffffbbffffbg13/bfffffffffeg42/bbg15/eeg1",
  "7/eg22/bfffff9bdbff9ffbfffbfbffffdfffffffffdfdbg14/9fdfffffffffddffffbffbg35/bg31/9eff",
  "ffff999fffffffffcdfffeg10/dffdfffffdg14/dfffffbfffffff999g10/bg20/bfd99g10/bg308/dffdf",
  "fbd999ffffffffd9fffffffff9fff9fffbfbffdfdg20/bfffffff9d9g10/bg15/dddffbffbbg163/bffbff",
  "ffffffbeffefbffbg10/aaeffffeffffffeg52/bg64/9g10/dcg22/eg11/eg12/dg35/cg55/dffffdcg34/",
  "ddg17/dg28/dfffffdg33/effeffffffffeefffffefefffffffffefffffeg16/eg50/eg170/dfdg11/ecg1",
  "0/ebffdffcfffffdg16/efffffffffdfffffdfffffdfffffffcg27/dffefffffcg32/efcfffffffffdg11/",
  "eg11/dfffffdfcfffffffffdfcg16/eg36/eg45/effffffffeffeffeg44/effdg344/df9bg20/cfefffdfc",
  "affefedffffa8g10/dfffffffffcfafffffffffdfffffdf99g17/eg49/bffcg11/eg20/9ffffffffcg14/d",
  "g26/bfffffeg11/dg38/defffffdg35/cg11/dg17/ccg15/bg13/dfffbfcg11/efffffffffdg15/dg19/de",
  "ffcfffffcg20/dffefdffffffdfffffcdg28/dffffffdg214/dg17/dfffffdfffffdg35/dg43/dfffbbfbf",
  "ffeebffbfdg10/aebffffffffefefffffffffdfdfffffffffdfffffaeg29/edg15/bg25/dfffbf99ffefff",
  "fffddefffffdfffffffffdfaffeg13/9fffbfffffbffffffdb9g17/eg55/bffffffaffffffefbfffffffbf",
  "ffefffeeeffefefffffffffefeffffffffbffffffag11/bg22/bfeeag13/"]

/-- Packed bitset 39 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask39 : Nat := sunMask% [
  "g25/dg17/cdfffffeg77/cg21/dg18/dfffffcffffddffffdfdfffdfeg27/dceg10/eeg35/dg29/eg35/eg",
  "28/dg76/bg12/9ffffb8g10/bfdfffbfeg41/cg46/eeg25/bfffffdfffbfffffff8fffffffffbf8g59/bg5",
  "6/9bfbffddg10/ddfffffbfbg20/9g20/bg71/dffb9f9g15/bfffffafdg26/eeg10/b9f9g17/bg187/bg17",
  "/dfaffffbffff9dffffffbg28/eag57/bag26/bfbf9f9ffffffff9g10/9fff9g20/bg16/9b9f9g31/bfbg1",
  "66/dffffffefffffffeffdg14/effcdg46/effdg17/eg45/efffffffbfff9ffffbff9ffdg35/8ff9g107/c",
  "g35/cg17/9g71/eg50/efffffeg50/effffffffeg155/dffffbfffffffff8ffbffbfbbffbffdffcfbdff8g",
  "26/dg16/9bg66/eg16/dfffffdffcffeffeg45/cfdg74/bbg13/effeffeg33/ag13/9g15/bfbg17/cfffff",
  "fffag299/dg14/dffffffff8fffffdffeffcffdfbfff8g23/efbg11/bbff9g13/bfffag17/cg35/cffffff",
  "fdfffdfffffefffffbfdfffcg20/cffff9dg32/ag25/bg30/dg10/d9fffffddg28/8ffffbbafffffffffba",
  "8g15/bfbg15/bf8g10/bg10/dg23/dg11/dcdg28/dg16/dfcg35/dg166/dg65/dfffffdg89/dbffffceg40",
  "/dg17/aeg46/bg35/8ffdfffffeffddf9g32/8g11/bdf9g73/bfffbffaefffffffbfffffffbfffeg20/ag1",
  "6/baeg33/bfefeffffffffbffff"]

/-- Packed bitset 40 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask40 : Nat := sunMask% [
  "g25/dffffffeg10/efeffffeeffffeefffeg17/ceg30/efffffffffecfffffeg11/eg165/dg11/dfffffff",
  "feffffffffdfeeffffeffffdg16/ddg31/effffffffddeg39/bffffff9g13/affbffbg10/eg35/ceg27/dc",
  "bffffcg10/eeg29/bfdfffbffffffbcfffffffffbbcg11/eg57/ebfffffbefffffffffeg28/dbffffdg18/",
  "bfbg20/9g20/bg26/9ffbg45/9f9g16/bbg32/eeg11/9b9g46/bg178/bffffbfbfffbfbffffbbg21/bfbff",
  "ffbbg28/bg10/bbbg15/bg28/bf9f9ffffffffdff9fbffbdg14/dg30/9b9g15/bfffffffffdd9bfffffbg1",
  "64/bg11/bfffffbg15/dfbfffffffffdg41/dg71/efff9ffffbfffffdfffffeffeg11/effcg11/eg47/b8f",
  "ag53/cfffffcg35/dg17/9g71/eg17/efffffffffefffffeg16/efffffeeg43/eg14/eg155/dg10/dffecg",
  "10/eeffdffcffffecg10/eeffffefffffffffdg19/eg26/ddffefffffcg34/efffffffffdfffffdfecffef",
  "feg14/cfeg11/eg16/efdg34/eg21/bg17/bbg13/effeffefffbfffffeg23/ag13/9g26/bbfbfffefcffff",
  "ffffag299/dffbg20/cfefffdfeeffefedffffe8ffffffffeffeffffffffcfecg17/9g17/eg49/bffeffff",
  "ffffdffeg27/cfeg14/ddg31/effffffffdcg16/bg23/dffffffdg11/9g23/cg11/9fffffbeg11/cg15/bg",
  "11/dfcfffdfcg10/bg10/dg23/dfffffffffefdeffeg26/dffefdg13/cg33/dfdg220/dg11/dfffffdg41/",
  "dg29/dfbg15/dbfffffeg10/efeffffaefffffffffefefffffffffdg18/eg29/eg16/bg35/effdfffffeff",
  "bff9g11/effeg11/bfbfffafbg10/db9g17/eg55/bffffffafffffffabfffffffbfffefffeeeffffefffff",
  "ffffefeg17/bg35/aeffffffffbfbff"]

/-- Packed bitset 41 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask41 : Nat := sunMask% [
  "g20/dffffdfdffffecg11/cffefeeffedecg11/dg16/cg24/efffffffffecfffefefffefeeffefeg189/ef",
  "ffffefefffffefffffefffefffffffeg11/eg21/eg13/efffefffffefeg16/9g10/afecffb9fdfffffffff",
  "9cafffffdffafebfffddfffffffffabg17/9dfffffceg27/dc9ffefcdffefeeffaeebg22/ag11/bdffffed",
  "g22/eg23/ag17/bg17/eg11/bfffffeg23/dffffdfdfff9ffbfffbffffffdffffbfbffdfdbfffdffffbfdf",
  "ff9ddfffffffffddfffffbfbg17/bffffffff9ffbffffdg21/dfdffffffffaffdffbff9fffffffffd8deff",
  "fffefffffffaffdafffffffadfdag13/bdcfffff99bg40/bbffffbg167/cfffffbfffffffffbfafffffcff",
  "fffbg21/9f8fffffffffdg17/bfffffbfefffffffffbfbfffffffffbg30/ddffbffbbffffffffd9ffffffd",
  "ffffffffbfbfbffdddg20/bfffffff99bfffffffffbbg15/d99fffffbffbfffbg315/bfeffffffffbfffff",
  "dcfefffffefffeffffd9fbffccg10/eeg11/8g16/bbg16/a8faffffffffeffeffeeg23/bfefffffbffadfe",
  "fffddeg32/eddfffffffffbdfffff9faffffffffbbg17/ddg15/ag22/efefeffffffffeefefffefefefffe",
  "fefefffefefeg14/eefefffffffefefffffefeg13/eg15/eg170/dfdbg10/eeffffffffbfeaffdffeffffe",
  "eg10/eeffffefffffffffdg11/9fffffffcag26/9ffeg11/ag16/9ffffffffafacfffffffffdbdfffdecef",
  "ffffffbfbfffbdfffffdfcfffffdeffcb8ffffffffbfafffffefefffffffffbfffefffeg13/efecffafffe",
  "ffffbfffffffffbg12/afeffbfffffa8fafffffefffffefffbfbfff8fffffdg10/a8feffffffffbfffffff",
  "faffffffffbbfffffffeffffffffa8fafffcffffeefeffbg11/dg19/dfffdfdfffdddg16/ddfffffdfffdf",
  "dfffdg11/dg35/dddffffddg167/dbg20/efcefffffeffffefffffebg10/dfffffffffefeeg16/dbg17/eg",
  "49/bffcg11/effffffffefffffefffffaffffffffcffbff9g35/bfffffeg11/9g14/ag23/efcdfffdfdfff",
  "ffffffdedfffffdg10/ddffffcg10/9fbffffffffabefffffc9fffffffffbffffeg12/9d9ffefefffbafbf",
  "ffbg35/dg14/eg26/dffeffffffffdg35/dg10/efffeg302/dfbg10/bdg10/acag10/cefffaebffffffffe",
  "eefffffffffdecefffffffffefffffeg10/bbffffffeg10/edfffffffffaaaaffbg22/af9fffbbf9bffefd",
  "fffb99eg15/9fafffffffabffaffaf9ffffffffafffffff9bbfffffffbbbbffefffeg15/dfffafffeg31/b",
  "bfbfffaffafffeafffffeefafefffefeeeffefefffffffffefeefffffffafeffffffbfffffffffbffffeg1",
  "7/effabfbbfbffbbffff"]

/-- Packed bitset 42 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask42 : Nat := sunMask% [
  "g25/dfdffffeeg11/cffffeefffdecg28/dg24/efffffffffecfffffeg11/eg203/eg65/eg39/bfffffb9f",
  "dg10/eeffffffffbfeffffdg29/ddg34/dcdffffcdffffffffbeeg35/bfffffeg83/eg17/eg28/dfdfffdf",
  "fbfffbffffffdfffffffffdfdbfffdg10/dfdfffffffffddfffffffbg67/bfffffbg29/bfffbg25/bfffff",
  "ffffbg364/bbg16/dg12/bffffdg20/bffffffff9bg10/bg17/dfffffbg324/eg17/eg20/edg10/eg12/9g",
  "35/cfeg47/bffeffeffffdeg32/efdg18/eg28/dg15/eg26/effffffffeefffffefefffffffffefffffeg1",
  "6/effeg47/eg170/dfdbg11/eg10/eaffdffeg16/eeffffefffffffffdg11/dfffffffcg27/dffeg28/dg2",
  "1/dg23/dfffffdfcfffffffffcfcg219/dg19/dfffffffffdddg16/ddfffffdfffffffffdg11/dg36/ddff",
  "ffddg167/dg21/efeefffffeffffefffffebg10/dfffffffffefeg17/dbg17/eg49/bg14/eg20/bfffffff",
  "fcg41/bg17/dg45/dg36/dg10/9g29/bg18/dfffffeg10/bg35/dg14/eg26/dffeffffffffdg35/dg342/e",
  "ebg15/afbg20/dfcg35/eg10/edg15/bg29/bf9bffeffffffddeg15/dfag14/ag19/bbg17/eg55/bffbfff",
  "affffffeaffffffffbfffffffeeeffffefffffffffefeefffffffbffffffffbg35/abg13/"]

/-- Packed bitset 43 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask43 : Nat := sunMask% [
  "g25/dffffffeeg11/effffeeffedeg29/dg24/efffffffffecfffefefffffeeffefeg189/efffffeffffff",
  "feg51/eg13/eg28/dg10/bfffffb9g29/ddg28/9dg34/ddfffffdg53/eg47/bg47/bfffffeg28/dfffffff",
  "fbg20/dffbfffdg22/ddfffffffbg17/bg49/bfffffbg29/afffbg25/bfffffffffbg41/bg349/bg29/bff",
  "ffffffbg38/bg355/9fbffedg23/9g16/bg17/edg160/eg22/eg13/efffffefffffffffefefffefeg27/eg",
  "23/eg212/efffdfffffffeg17/eg21/dg35/dg31/bffffffffbg35/bdfffffdfeg20/bg47/bg162/dg29/d",
  "dg17/dg28/dg36/dfffffdg192/eg17/eg42/bg67/bg14/eg14/efffffag114/dg36/dg21/abfffffffbff",
  "fffffffbffffeg12/ddfffffefffbffbfffbg89/dg353/dg24/beg16/eg60/eg10/eg10/aafbffbg22/aff",
  "fffbbffbffffffffbdg17/9fbg25/affffffffbbg13/eg23/bg35/bg13/eaffffffffefffffefeg27/ag23",
  "/eg17/effebfbbfbffffffff"]

/-- Packed bitset 44 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask44 : Nat := sunMask% [
  "g20/dffffdffffffeeg11/cffffeefffdedg53/efffffffffecfffffeg11/eg197/efffffefffffeg11/eg",
  "47/eg39/bffdffb9fdg11/afffffdfffffffffddfffffffffbbg24/ceg27/dc9ffffefffffffffbeeg23/b",
  "g18/dg22/eg59/eg17/eg23/dffffdfdfff9g13/dfffffffffdfdffffdg10/9fdg45/9g29/dg10/bfffffb",
  "g12/dg16/bfffbfffffffbg242/cg15/bfag33/bfag35/efffffffffbfbg40/ddffbffbbffffffffdg16/b",
  "fbfbffdddg28/9bg27/d99fffffbg322/bfeffffffffbg24/9fbffecg10/eeg46/b8fag53/effffdeg34/d",
  "g18/eg28/dg40/efeffffffffeefffffffefffffffffefffffeg16/effeg15/efeg200/dfdg11/eeg10/ee",
  "ffdfffffffeg12/effffeg57/dg31/dg10/ecfffffffffdfffffdfcg15/dfffffdfcg11/cg16/eg58/bg17",
  "/bfffffa8fffffffeg15/8fffffdg10/a8g19/eg17/eg15/cg10/bg11/dg19/dfffffffffdg18/ddfffffd",
  "fffdg54/ddffffddg167/dbg20/efeg17/eg11/dfffffffffefeg86/bffcg11/eg20/bffffffffcg74/bg2",
  "5/ddfffdfdfffffffffdfdfffffdg10/ddffffcg10/9fbg16/cbg28/dbffffeg10/bg35/dg41/dffeg362/",
  "dg13/dg10/eg12/cffffeg10/eeefffffffffdecg16/eg29/edg15/bg24/dg10/efffffbfbeg15/dfag14/",
  "af9g16/dbg18/eg55/bffbfffafffffffag16/efeffffefffffffffefeeg16/bg35/abfffffffbbffff"]

/-- Packed bitset 45 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask45 : Nat := sunMask% [
  "g20/dg24/efffffefffdeg29/dg24/eg10/cfffffeg11/eg203/efffffeg59/eg28/9g10/bffeffbbg12/e",
  "ag15/ddfffffffffbbg17/9dfffffceg27/dcbffffefffffffffbeebg22/ag17/eg23/eg23/bg77/dg10/9",
  "g23/dffffffdffffbg17/ddfffffbg28/9g29/dg10/bg18/dg16/bfffafffffffbg17/bdg223/eg15/bfaf",
  "ffffeg57/bfffffbfefffffffffbfbg47/bbg29/bg34/bg11/bg17/bg328/bfeffffffffbffffffeg17/9f",
  "bffecg23/9g16/bbg16/a8fag14/eeg23/bg10/bg60/bg10/bbg34/ag24/efeffffffffeffefffeg17/efe",
  "g33/efeg214/eeg11/effdfffffffeg12/effffeg21/dg35/dg42/eefffffffffdg29/dfeg28/eg85/eg21",
  "/cfffffdg31/eg33/cg22/dg23/dfffffdg18/dg28/dg36/dfffffdg169/bg20/eg19/eg110/bffeg32/bf",
  "fffffffeffbffbg35/bg58/dg16/deg23/cg22/bffffffcbfffffffffbg17/ddbffffeg10/bg470/eg10/e",
  "g16/eg29/eg11/bg17/eg16/bg24/bffffffbbg27/9faffffffffbg24/9bfffffffffbbbffffffeg55/bff",
  "ffffaffafffeag16/efeg25/bg44/ebfffffffbbffff"]

/-- Packed bitset 46 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask46 : Nat := sunMask% [
  "eeeeffcffccfcfcccfcfcccfcccccffccccfccecffcccccfcccccfcdcdcffeeeefdfefcfffffffcccccfff",
  "dfdg13/cccccfcfcccfffffffccccefeeefefffffffeeeeffaaabbf88f88f9fbfdfaf8acf89a88ff8888f8",
  "8a98f888a8f8c8c8f9d8d8f88c9afc8af8ff8888f88f9cf888f8f8c8f8fffffff8888ef8fff8fffffff8ce",
  "8af8f988fffffffaffafffbabbff9f88f8988ef9f99ffabaaaf8b898f89a88f99888fcdcccfcdcccf8988a",
  "f89ff9ff9888f9988cfabafbf898fafffffff8989cf8f88cfffffff89a8bfa98f8fffffffaffbffaaeaff8",
  "ff8cf88c8cf8fc8cf88fdcfcccccf9fe8cf8fc8ef8cc9ff9dddff88e8ef88efcff8cfdffffffff8cfcfc8c",
  "aefffffffcccfcfffc9ffffffff8cc8ef88c8cfffffffaaefffffaabfffffffff88cfff88dfff9b9fff88a",
  "fffe88fff888fff888fffffffff88afffbfafffa88fff88cfffafag15/a8ffffc88fffffffffaabfff888f",
  "ffffffffeag14/ddddffdfddffddddffdddfffffffffddddffddddffddddffdddffffdfffffdddffddddff",
  "fddffffddfffffffffddddffdfddffffffffddfdfffdfdg14/aaabff8cf98fffffff8f89cf888d8f88a98f",
  "ccedcffeabaf8c8f8fdfdddfa889afaaffafff8fcfcecfdf888faf888b8ffffffff889cfff999g25/baabf",
  "fbeeabfa8f88fa8c9cfafc8cfeccccfa8f88ffffffffcc88facc88fffddafa8cfafa8ef8ff8c88fa8c8cfa",
  "8cf8fa8ca8fffffffa8c8cfafc88fffffffa8c8afafc88fffffffafeaffbaaabf88fa8f88a8cf8fa8cfefe",
  "effafabaf89e88f88a88fffbbbf8daccf98acef8aaf8ff8e8cf8ca8cfccefcf88afffffffff88acef9fa88",
  "ffffffffaaabfa8a98fffffffaaaafffbbbbfffffff9999dfff99df9f999fdb999f99bf9fffffff9d999fb",
  "fbfbfb999bf99bfdffbd99fffffff999f9f9d9b9fffffffd999df9f99ffffffff9999bf9b9bg14/eeefffc",
  "dffffccffcfcfefcfccffcfffffffceefcfccefcfccefcfcdefcfcceg10/dffdfccffcfcfefdfcceffffff",
  "fffccefcfcfefcg13/ddffdg13/aafaffa8f8cfeccdcfaf88cfa898cfaabaffa8a8cfa88acfed88cffd9dd",
  "fa888efafafefff88cfffffffaa8fffa8aacfffffffa888cffffccfffffffa8f8effaafefffffffaaaaffb",
  "ababf8efaff888fcf8f8acf988aff99fb9fcceecfccceefcccfcf8d9e8f888aafc8afcff88a8fffffff8a8",
  "f8f889aafffffffa89acf8f8a8fffffff888aaf889affffffffaaaaffeabbbff8f9cfc889cfefabefc889c",
  "fc9898fdfa98fc8898fcc89cfdf9fffc889afc8af8ff9999fffffffc88fafc8ab8fffffffd889cfdfffdff",
  "fffffddddffc8898fffffffebabfffeeeffccfccfcccccfefeeefcdccffcccccfececcfedcccfcccccfcdc",
  "ccfecccffdfefcffcdccfcccccfccefcfcccecfffffffccccefcffcg10/ddffcccccfffffffeefeffaeaab",
  "f98ff9fa889cf8f9fcfc8888faaaaafa8a88f88888f8e8f8f8f8c8ff888bf8aafcffaaaefa888cfeaafaf8",
  "8aa8fffffff8988cfcfedcfffffff8888af88cf8fffffffeeaaffeffeffedfccfdffddfcffccfddfdffcdf",
  "ccfcdfccfedfccfdffccfcdfccffffeffcdffeffdffcfcffccfcdffcfcdfeffffffffcdfccfeffeeffffff",
  "fcdfcg20/eeeeffecfccfeccccfefccfffffffffdddffececcfececcfecdfcffddddfecccefeeffcffffcc",
  "fecceffeccfcfefcecfffffffecedcfefcccfffffffeccfefeedccfffffffeeeeffeeeeff88f8af8888df9",
  "fb9fff8a88f88888f8ca8af98c88f8e9f8fcf8cff9d99bfccefcff88f8f888fcff88f8f8f8a8ffffffff8f",
  "fcf8fa88fffffffd999bff8888fffffffaaaaffaabbbf88fb8f8899cfafbbefc899cf88998fc8b9ff88998",
  "fac998f8d9d8f88b9ef88bf8fffffff8899cf8a9fef889fffffffff8899cf9f9d8fffffff99d9bg13/afbb",
  "ffeeeeffc8f88f8888cf8f88ff88888fccdccf88a88fc98a8facf88f8dce9fa8c8af88af8fffffff88f9cf",
  "888f8ffecfcfffffff8888cg14/ccceff899afffffffaaaaffbeaabf8cfc8f8c88cf9f99dfccccdfccdcff",
  "8ce88fdccccfac888f8dfd8ffccdefacaf8ffc888f8e88cf8c8f8fcc8a8fffffffcc88ff8f988fffffff8c",
  "88affe988g13/eefeff8cf89f9cf9df9ff8dfffffff8cf89ffef89f9cfbbf8cfc9f8dff9ffcf8bf8cff9ff",
  "cfcff8cfedf8dff9g13/ccf8df8ffc9fffffff8cf8bf8ef89g13/aaabbf88f99fa8a9df8f89dfccdddf898",
  "99f88abdffdcddfaeebbfffdd9f888bbfdcefdff88b9fba89dfc88f9f888bffffffff9999df8fa99ffffff",
  "f9f99bf8e8f9ffffffffbbfffeeeeffdcfccfffffffffdddfccccdfcccdcfcceccfccdccfffffffcdcfffc",
  "cccefccffcffccccfcdcecfecffcfcfcecfffffffcccccfcfcccg13/dddddfffffffeeeeffeeefffccfcff",
  "ffffffcfcccfccccdfccfcefeefccfddddffcccccfcfcddfddddffcfffcffcccefcccccfcccfcfcccecfff",
  "ffffcccddfcfcccfffffffcccceg13/eeeeffaffabf8df88f8de8cf8fc8cf8de88f8dc88f9fe88ffdd99f8",
  "dc8af8dccfffdc8affdef8ffdc88f9dc8cfadcf8ffdceffffffff8dcfcfcfc88fffffff8dcaaf8fc88ffff",
  "fffaffafffaaaffccfcffc888ffdfd9ffcd88ffcfcdffc8e8ffcfccffcc8cffdd9dffc88affcaaffffdccf",
  "fd9f9ffffffffc88fffffffffc88fffdf99ffffffffdfccffc8c8ffffffffeaaffffeg11/8cccfffcffffc",
  "cfcff8c8cffaeaaffddfdffecc8ffddcaff8c8aff8ef8ff8c8fff9d9dfffef8ffddg10/aebefffc88g14/8",
  "c88g13/eeeeffaafaaffaf8cfafa9cf9aa88f8aa88f8aa88faaa88faeaf8fcfeccf8ba9af8aaf8ffab8af9",
  "bb9ff8faf8f8aaa8fffffff8af8cg13/8afaefaaba8fffffffaaaaff"]

/-- Packed bitset 47 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask47 : Nat := sunMask% [
  "eeeeffcffccfcfcccfcfcccfcccccffccccfccecffcccccfcccccfcdcccffeeeefcfefcfffffffcccccffd",
  "dfdg13/cccccfcfcccfffffffccccefeeeeefffffffeeeeffaaaabf88f88f9f9fdf8f88cf88888ff8888f8",
  "8a88f88888f8c888f8d8c8f8888af88af8ff8888f88f8cf888f8f888f8fffffff8888cf8fff8fffffff888",
  "8af8f888fffffffaffafffbaabff9f88f8988cf9f99dfabaaaf89888f89a88f89888fcdcccfcdcccf8988a",
  "f89ff9ff9888f8988cfabafbf898f8fffffff8988cf8f888fffffff8988bf898f8fffffffaffaffaaeaff8",
  "ff8cf88c8cf8fc8cf88f8cfcccccf8fe8cf8fc8cf8cc8ff9dddff88c8ef88efcff8cfdffffffff8cfcf88c",
  "acfffffffcccfcfffc8ffffffff88c8ef88c8cfffffffaaefffffaabfffffffff88cfff88cfff999fff888",
  "fffa88fff888fff888fffffffff88afffaf8fff888fff88cfffafag15/88ffff888fffffffffaabfff888f",
  "ffffffffaag14/ddddffdfddffddddffddddffffffffddddffddddffddddffdddfffddfffffdddffddddff",
  "fddffffddfffffffffddddffdfddffffffffddfdffddfdg14/aaabbf88f98fffffff8f89cf88898f88898f",
  "ccedcffaabaf8c8f8fdfdddf8889afaaffafff8f8fcccfdf888f8f888b8ffffffff889cfff999g25/aaabf",
  "faaeabfa8f88fa8c8cfafc8cfeccccfa8f88ffffffff8c88facc88fffcc8fa8cfafa8ef8ff8c88fa8c8cfa",
  "8cf8fa8ca8fffffffa8c8cfafc88fffffffa8c8afafc88fffffffafeaffaaaabf88f88f88a8cf8fa8cfefe",
  "effafaaaf88a88f88a88fffbbbf8dac8f88a8af88af8ff8a88f88a8cfccefcf88afffffffff88a8cf8fa88",
  "ffffffffaaabf88a88fffffffaaaaffbbbbbfffffff9999dfff99df9f999f99999f99bf9fffffff9d999fb",
  "fbfbf9999bf99bf9ff9999fffffff999f9f999b9fffffff9999df9f99ffffffff9999bf9999g14/eeefffc",
  "cffffccefcfcfefcfccefcfffffffccefcfccefcfccefcfcdefcfcceg10/dffdfccefcfcfefdfcceffffff",
  "fffccefcfcfefcg13/ddffdg13/aafaffa8f8cfeccccfaf88cfa888cfaaaaffa8a8cfa888cfac88cfbd9dd",
  "fa888efafafefff88cfffffffa88fffa88acfffffffa888cffffccfffffffa8f8effaafefffffffaaaaffa",
  "aaabf88faff888fcf8f8acf888aff99fb9fcceecfcccecfcccfcf8d8e8f888aaf88af8ff88a8fffffff888",
  "f8f888a8fffffff888acf8f8a8fffffff888aaf888affffffffaaaaffeaabbff8f98fc889cfefabefc8898",
  "fc8898fcfa98fc8898fcc898fdf9fffc889afc8af8ff9999fffffffc88f8fc88b8fffffffc889cfdfffdff",
  "fffffddddffc8898fffffffeaabffeeeeffccfccfcccccfefeeefcccccfcccccfcceccfcccccfcccccfcdc",
  "ccfccccffcfefcffccccfcccccfcccfcfcccecfffffffcccccfcffcg10/ddffcccccfffffffeefeffaaaab",
  "f88ff8f8888cf8f8fcf88888faaaaaf88a88f88888f8c8f8f8f8c8ff888bf88af8ffaaaaf8888cfaaafaf8",
  "88a8fffffff8888cfcfcccfffffff8888af888f8fffffffaaaaffeffeffcdfccfdffddfcffccfddfdffcdf",
  "ccfcdfccfcdfccfcdfccfcdfccfeffeffcdffcffdffcfcffccfcdffcfcdfeffffffffcdfccfeffeeffffff",
  "fcdfcg20/eeeeffecfccfeccccfefccfffffffffddddfececcfeccccfeccfcffddddfecccefecefcfffccc",
  "fecccffeccfcfefcecfffffffeccccfefcccfffffffeccfefeccccfffffffeeeeffeeeeff88f88f8888cf9",
  "f99dff8888f88888f88a88f88888f8c8f8f8f8cff9999bfccefcff88f8f888fcff88f8f8f8a8ffffffff8f",
  "fcf8f888fffffff9999bff8888fffffffaaaaffaabbbf88f98f8899cfafbbef88998f88998f88b9ff88998",
  "f8c998f8d9d8f8899af88bf8fffffff8899cf889f8f889fffffffff8899cf8f998fffffff9999bg13/aabb",
  "ffeeeeff88f88f8888cf8f88ff88888fcccccf88a88f88888f8cf88f8d8c8f8888af88af8fffffff88f8cf",
  "888f8fcccfcfffffff8888cg14/ccceff8888fffffffaaaaffaeaabf8cf88f8c88cf9f99dfcccccfccccff",
  "8ca88fcccccf8c888f8dfc8ffcccef8caf8ffc888f8c88cf8c8f8f8c8a8fffffff8c88df8f888fffffff8c",
  "88affc888g13/eefeff8cf89f8cf8df8ff8dfffffff8cf89ffcf89f8cf89f8cf89f8dfc9ffcf8bf8cff9ff",
  "cfcff8cf8df8cff9g13/8cf8df8ff89fffffff8cf8bf8cf89g13/aaabbf88f99f8889df8f89dfcccddf888",
  "99f88a99ffccddfaeabbfff9d9f8889bfccefdff8899f8889df888f9f888bffffffff9999df8f899ffffff",
  "f9f99bf888f9ffffffffbbfffeeeeffccfccfffffffdfdddfcccccfcccccfcceccfcccccfffffffcdcfffc",
  "cccefccffcffccccfcccccfccffcfcfcecfffffffcccccfcfcccg13/dddddfffffffeeeeffeeefffccfcff",
  "ffffffcfcccfcccccfccfccfccfccfddddffcccccfcfcccfddddffcfffcffccccfcccccfcccfcfcccecfff",
  "ffffccccdfcfcccfffffffcccceg13/eeeeffaffabf8df88f8dc8cf8fc8cf8dc88f8dc88f8fe88ffdd99f8",
  "dc88f8dccfffdc8affdef8ffdc88f8dc8cf8dcf8ffdceffffffff8dcfcf8fc88fffffff8dc8af8dc88ffff",
  "fffaffaffeaaaffccfcffc888ffdf99ffc888ffcfccffc8a8ffcfccffcc88ffdd9dffc888ffc8affffcccf",
  "fd9f9ffffffffc88fffffffffc88fffdf99ffffffffcfccffc888ffffffffeaaafffeg11/8c8cfffcffffc",
  "cfcff8c88ffaeaaffddfdffcc88ffdcc8ff8c8aff8ef8ff8c8fff9d9dfffcf8ffddg10/aeaefffc88g14/8",
  "c88g13/eeeeffaafaaffaf8cf8fa8cf8aa88f8aa88f8aa88f8aa88f8eaf8fcfeccf8aa8af8aaf8ffaa88f9",
  "bb9ff8faf8f8aaa8fffffff8af8cg13/8af8af8aa88fffffffaaaaff"]

/-- Packed bitset 48 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask48 : Nat := sunMask% [
  "ffffffdfffffdfcfffdfdfffddfffffccg15/ddeg10/effffdg37/eg15/dccffffeeg11/efffffffffdg17",
  "/ddfffffcefcfddffdfffffffddcfcffffffffcffefddffdffccfdfdcffcffffffffeeg11/efeg13/dceff",
  "fffdfcg25/dfffffdg11/dfffdfdfffdfffffffddffdfffffffddg11/dffdfddffdfffffffdg17/dg11/dd",
  "fffffdffdg25/dfffff9fefdfd9ffdfdcdfefdfffcfffffffbfeg15/bbg22/dfcg17/dfffffffff9ccfeg1",
  "3/bfeg17/9fffffbfffff9f9fff9fafffff8fffffffff9f8g57/dfbg15/dfcg27/dfffffdffffdfffffddg",
  "40/dg36/dg10/dfffffdg23/dg12/afdff99f9ff8af9ffcg11/d8f9ffffffffdfffffbffbffffffffeg24/",
  "efffffdfbg26/aag17/dfffffffdfffdfffffffdg15/dfdg17/dg23/dg15/dg11/dfffffdfdg19/99ffff9",
  "aafff9g11/bfaffffbg12/bfffffffffdcg11/8ffffbeafffffffffdabg11/efffdg12/eag33/9bbfffff9",
  "fdf9f9f9fdb9f9fd9ff9g20/dffff99ffdffbdfdg13/bfbfbg15/9fffffffff999fffbbg22/ddfffffefff",
  "fffefcfddffdffffffffeffefffffffddefcfffffffdcg11/dffdffeffefffffffdfeg11/efefdfffeg13/",
  "ddffdg19/b9fffffedfffbf8fcfb99fdfbabffffcffcffffffffd8fcffffffffcffeg25/baffdfffffffff",
  "efefffffefffffffb8ffeffaefefffffffbaag21/bfafef999fffd9ff9fdcg10/ddcfcfffffffdcffeffbf",
  "ffffaafbg13/daffbg25/988faf98dg10/ebg37/8fffffcg11/cg11/eg11/dg17/9g35/cg19/ddfffffecf",
  "ffffefefdddfffdccfcffdffdfffffffddcg15/dfffdffcdfcfdeefffffffffdecfdfffffffffefefdg13/",
  "dfffffefeffffffffeg155/dg10/dfffcfddfffffdffdffdffdfffffffdfffcg20/dffcg13/dg15/eg13/d",
  "dg35/ecfffffcg10/dfffffcffcffffffffddfcffffffffcffffffffdfffffeg15/cfdfffffffffefffffd",
  "fefffffffffcfeffeffeffffffffeefffffffff99ffbf9aafff9fbg16/cffeg19/ddffffddffdffccg15/9",
  "fff9g11/ef9fbfafffffffd99fbffbcfcfffffffbaafffffffffb9ffffbadfffbffffffddffffefffff8g1",
  "0/bdg16/b9g10/b8g10/bag16/bfdfffffffffb9dg15/bg15/bfdfafffdf8fffff9f9fdfdfdfffffbg11/9",
  "g17/9g11/dfffffffffeg11/eg23/dg11/ag10/dffbfffffffbg11/dcffffdcffcfffffffbdff9ffffffff",
  "cffefbdfffffcffcf9g12/eff9g13/bfffag14/effcg25/beffffbfffdfffffffdcffdg13/9dff9fffffff",
  "fcfffffdffdffcffff9dffdg25/9fffbfffffff9cffbfbeg23/bfffffaafffdfcfffddg10/d8g22/dcffff",
  "ddfffff88ffffbag10/aag15/dfbfffffffffdf9fffdecg10/bbfffffffffddg12/dfdfdddfdfdfcfcfdcf",
  "fcg19/dcg11/ddfcg13/dfcfdg13/dfdg28/eg155/dg17/dfffffdg17/dg11/dfffffdfffffdfffffdg41/",
  "dg29/dfffffaag10/dg11/8g11/dag10/cg11/deg16/aag17/bg11/effff8eg10/bag16/acfffffcg10/8c",
  "fcffaffefffffffffcfbffffffffcffeffdff9ff8cffff9ffdfffffffffdg11/efefffdfag37/bbffbffaf",
  "fffbfafefbfbfbffaafaffaffbfffffffbfffag11/efbbffbffabfag13/baag33/bag10/bbbfff"]

/-- Packed bitset 49 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask49 : Nat := sunMask% [
  "g18/dfdfffdg23/dfeg10/effffdg53/deefffffeg11/efffffffffdg17/dfffffffffeffdg10/dfefefff",
  "fffffeffffddffffffcffffeg40/dcefffffdfeg31/dg29/dg11/ddg17/dg40/ddg40/9fefffdbg40/bbg2",
  "2/dfcg27/ddcg17/eg23/bfffffbfdg11/dg11/cg77/cg33/dg10/dg41/dg47/dg29/dg14/dfff9f9ffcff",
  "fffdg41/eg32/bg212/bg35/8g47/eeg41/9fdf9fffdffffffff9ffdg20/dffff99ffdffbg16/bfbg17/bf",
  "ffffffffd99g27/dg15/cfdg15/efffffffdfffefffffffdcg11/dffdffeg32/eg13/dfffdg31/bf9fdfbf",
  "9g13/dg11/dg37/bg73/bfefffbffffbfffffdg23/cfffffbfffffaafbg44/b8g16/eg38/8fffffeg35/dg",
  "17/dg69/efeg27/eg22/efffffeeg11/eg35/efeffffffffeg166/dfffcg14/dffdfffffffdfffcg20/dff",
  "cg13/dg29/ddg42/eg10/dfffffdffcg11/dffffffffcffffffffdg21/efdg56/bg32/eg29/dffeeg19/dg",
  "33/efcffffffffabg10/9g18/dg10/9g29/dg11/bg28/bg13/dg31/bfffffffffcfffff9f9fffffdfffffb",
  "g11/dg17/bg21/eg35/dg22/dffbfffffffbg12/cfffffdffeg11/dffffffffeg11/cffcg17/dg67/bg42/",
  "cfffffdfffffcffffbdg40/ddg40/dfdfffdg12/9g23/cg11/dfffffbag11/ag17/bfffffffffdf9fffdfc",
  "g10/bbfffffffffdg13/dg16/dffcg19/dcg11/dffeg13/dfcfdg200/dg53/dfffffdfffffdfffffdg41/d",
  "g72/eg10/eg11/deg17/ag29/eg16/bag23/dg10/cffcffbffeg32/9fffff9g12/dg19/eg51/efffbfffbf",
  "fafffffbffbg11/eg20/effeg13/bfeg45/bbffff"]

/-- Packed bitset 50 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask50 : Nat := sunMask% [
  "g18/dfddffdffdfffffcg14/dceeffcdedfffeffffdg11/ecefffffdg21/cffeffffffffceecffefefffff",
  "ffffefefffffffff99f9bfffffffbfdfff9bb9bffffdbffdfdffffffffddffff9dbfbfffffffd9ffbffb9f",
  "bfbbfbff999g15/bbbg15/dff9bfdfdfbg31/9fbdffbbffbffbfd8ffbb88fffffffcdeecfcdeccfcdefffc",
  "fffdff9aa8fbda9cfbbafbg13/bbfbffcffccffffffff9acbfefef9fffffffbffbg11/9ffffffff8ffcff9",
  "bfddfffffffffeacg14/dg10/baffeg14/9dfffdfceeg15/dfffffffffedc8efefefffffffffaeeg23/aef",
  "fff9ffffffcffffec9fffffffffefdg17/bg15/afbg15/bfffffdc9fffffffffeeffffffdfffffffffeg23",
  "/ddfffffdfffdg23/dfdffffdffffdfffffdfdfffdfffffddg23/ddfffffffffdg29/df9ffffffff9ffdcf",
  "9f9dfff8fdfffcedcfffffffccefcfdffddfffffffbbg10/eeefdfddcfff9f9bdffffffffbbbffff9d9g26",
  "/aabg22/eeeg10/eeg23/efefefffefffefffeeffefffefefffefffeeeg13/effeg10/efefefeg11/eg24/",
  "cg15/bfag15/dg17/aeag10/eg16/bfffffffcfffffffffaeag40/9ddfdfffdffffddffdbfdg15/bffffdd",
  "dg11/bdg15/bbg10/bbfffffdffffffffdd99g42/dfffffdffffffffeffeffffffffcffeffdffcffcg11/d",
  "ffdffcffcfffffdg23/eg17/dg177/aeefffbbfffbfffffeeg10/eefcfffbeaffecfeffaffeffaaabfffff",
  "fffb8f8fffbbfffffffffbbbg15/a8fag14/eeg10/bfdg10/afeffffffff9fd8fffedafffffffdcefcfdg1",
  "8/dfddfffffffd9efafdfafcg13/dfffdfffffffddfdg15/bag21/efeeefdfddfffcfccfffeccfffffffdc",
  "eeffcdeccfffffffdfffcffcfccfeeedffefefefdfcecg13/cffdg14/dfffdffffffffeg166/cffccg10/e",
  "effdfddfffffffdfffcfeffeeffffefffdfffffdffcfeffdcffdffffdg29/ddfdg29/dg11/dfffffffffdf",
  "dfffdfddffffffffdffdffffffffdfdffffffdffffddffdg14/dg17/dg37/dbg17/bbfbffaff8ffcbfafff",
  "ffffeeffefffafffdddfffccffdff88fffe8afcffbbfafdfffcffffffffbffffffffeg15/cfffffffffefb",
  "g10/9g18/dbfffdfdfff9fbg14/dffdffddfdffddg11/bfbff9bg22/9fdfffffffffdfd9g29/dg10/8cfff",
  "f999ffffcdfffaa9g10/edfffff9fffecffffffbg10/9ffff8fdfffeg11/bbg16/ccffffffbg22/dbfffff",
  "ffbg12/efcfffeff9fffffffeefedf8ffd9ffefdfffefffffefcdffffdffefffffdfffdg67/bffcfffffff",
  "ffcfeg14/efffffaffffffcfcff8cfffffcfcfffdfffffdg19/bff8ffcffffffffdff9g38/df9ddfdfdddf",
  "fffffff8abdg16/d9fffcfffdcffdfffdfdffaa9dfc98f9fffabfffffffffbbbffcffddfffffffdf9bbfdf",
  "dfdffffffffbbfffffffffddfdg10/ddfffffffffcfdfffcfccg13/cdefffccccefccffcffdfceffdffcff",
  "dffffdfcecg13/dffccg13/dfdfffffffffeg158/bg10/eg17/eg11/efffffefffffeg11/ebfffffbffffe",
  "g41/eg36/dg11/dg15/ceefffffffffceefffafffffdecg16/ag10/bbffffffdg10/eeg15/bbg23/cg10/e",
  "fccffaeaaffffffffeeeefffffaffffffffafffffac8fffbf9ffffff9fffdg10/bfbffffdccg15/eg35/ad",
  "ff9fb9dffafeaffaa89fffffffeeefcfefeeefcfefff8affdffefceffbb9ff8faf8f9fabffffffffbbfbg1",
  "4/eafaefefff9fffffffaaabff"]

/-- Packed bitset 51 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask51 : Nat := sunMask% [
  "g18/dfddffdffdfffffcg14/dceeffcdedfffeffffdg11/ecefffffdg21/cffeffffffffceecffefefffff",
  "ffffefefffffffff99f9bfffffffbfdfff9bb9bffffdbffdfdffffffffddffff9dbfbfffffffd9ffbffb9f",
  "bfbbfbff999g15/bbbg15/dff9bfdfdfbg31/9fbdffbbffbffbfd8ffbb88fffffffcdeecfcdeccfcdefffc",
  "fffdff9aa8fb9a9cfbbafbg13/bbfbffcffccffffffff9acbfefef9fffffffbffbg11/9ffffffff8ffcff9",
  "bfddfffffffffeacg14/dg10/baffeg14/9dfffdfceeg15/dfffffffffedc8efefefffffffffaaeg23/aef",
  "fff9ffffffcffffec9fffffffffefdg17/bg15/afbg15/bfffffdc9fffffffffeeffffffdfffffffffeg23",
  "/ddfffffdfffdg23/dfdffffdffffdfffffdfdfffdfffffddg23/ddfffffffffdg29/df9ffffffff9ffdcf",
  "9f9dfff8fdfffcedcfffffffccefcfdffddfffffffbbg10/eeefdfddcfff9f9bdffffffffbbbffff9d9g26",
  "/aabg22/eeeg10/eeg23/efefefffefffefffeeffefffefefffefffeeeg13/effeg10/efefefeg11/eg24/",
  "cg15/bfag15/dg17/aeag10/eg16/bfffffffcfffffffffaeag40/9ddfdfffdffffddffdbfdg15/bffffdd",
  "dg11/bdg15/bbg10/bbfffffdffffffffdd99g42/dfffffdffffffffeffeffffffffcffeffdffcffcg11/d",
  "ffdffcffcfffffdg23/eg17/dg177/aeefffbbfffbfffffeeg10/eefcfffbeaffecfeffaffeffaaabfffff",
  "fffb8f8fffbbfffffffffbbbg15/a8fag14/eeg10/bfdg10/afeffffffff9fd8fffedafffffffdcefcfdg1",
  "8/dfddfffffffd9efafdfafcg13/dfffdfffffffddfdg15/bag21/efeeefdfddfffcfccfffeccfffffffdc",
  "eeffcdeccfffffffdfffcffcfccfeeedffefefefdfcecg13/cffdg14/dfffdffffffffeg166/cffccg10/e",
  "effdfddfffffffdfffcfeffeeffffefffdfffffdffcfeffdcffdffffdg29/ddfdg29/dg11/dfffffffffdf",
  "dfffdfddffffffffdffdffffffffdfdffffffdffffddffdg14/dg17/dg37/dbg17/bbfbffaff8ffcbfafff",
  "ffffeeffefffafffdddfffccffdff88fffe8afcffbbfafdfffcffffffffbffffffffeg15/cfffffffffefb",
  "g10/9g10/bffffffbdbfffdfdfff9fbg14/dffdffddfdffddg10/bbfbff9bg22/9fdfffffffffdfd9g29/d",
  "g10/8cffff999ffffcdfffaa9g10/edfffff9fffecffffffbg10/9ffff8fdfffeg11/bbg16/ccffffffbg2",
  "2/dbfffffffbg12/efcfffeff9fffffffeefedf8ffd9ffefdfffefffffefcdffffdffefffffdfffdg67/bf",
  "fcfffffffffcfeg14/efffffaffffffcfcff8cfffffcfcffbdfffffdg19/bff8ffcffffffffdff9g38/df9",
  "ddfdfdddffffffff8abdg16/d9fffcfffdcffdfffdfdffaa9dfc98f9fffabfffffffffbbbffcffddffffff",
  "fdf9bbfdfdfdffffffffbbfffffffffddfdg10/ddfffffffffcfdfffcfccg13/cdefffccccefccffcffdfc",
  "effdffcffdffffdfcecg13/dffccg13/dfdfffffffffeg158/bg10/eg17/eg11/efffffefffffeg11/ebff",
  "fffbffffeg41/eg36/dg11/dg15/ceefffffffffceefffafffffdecg16/ag10/bbffffffdg10/eeg15/bbg",
  "23/cg10/afccffaeaaffffffffeeeefffffaffffffffafffffac8fffbf9ffffff9fffdg10/bfbffffdccg1",
  "5/eg35/adff9fb9dffafeaffaa89fffffffeeefcfefeeefcfefff8affdffefceffbb9ff8faf8f9fabfffff",
  "fffbbfbg14/eafaefefff9fffffffaaabff"]

/-- Packed bitset 52 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask52 : Nat := sunMask% [
  "g20/dg29/efffffeffffeg59/eefffffeg11/eg40/dg29/dffffffdg53/dg49/efffffefffffffffefefff",
  "efefffeg11/efeg35/efffffffffefffffeg33/bfffffbbg12/eg27/bbg24/cg28/dcg15/bfeg23/bg17/e",
  "fdg11/dg69/efffffffdfffffffffeg23/dg10/dg30/dg10/dg47/dg29/dg23/cfffffdeg40/eeg244/bg3",
  "5/ag47/ag42/9fdg14/dbfdg15/bffffddg29/bg28/d9g43/dg17/effffffffcffefffffeffdg17/eg32/e",
  "g17/dg177/bfeffffffffbffffffeg10/eefcfffbfbffecffffbfffffeeg46/b8fag14/eeg25/eg11/8fff",
  "ffaffffffffeg26/dg17/dg69/efeffffffffeffefffefeffffffffeefffffefeg14/effeffeeg11/eg46/",
  "eg170/cg11/effdffdg11/cfffffeg17/eg44/dg53/dg17/dffdffffffffdffffffffdg23/dg56/bg17/bf",
  "ffffaff8fffffeffffffffeffefffafffffdfffffffdffa8ffffaag13/dg17/eg15/dg11/bg10/dg29/9g4",
  "1/bg28/bg13/dg41/cg41/eg29/eg61/bfffffffbg12/effffffffdffffffffeffdfbfffbffeg11/effdg1",
  "7/dg67/bg35/bffffffcfffffdfffffcfffffdg84/dg16/9ag23/cg16/bag11/ag29/dg16/bbg23/dg10/c",
  "fffffdffcg15/eg16/dffeg15/cfdg33/dg352/ceg10/eeg10/deg17/ag29/eg16/bbg23/cg10/effeffbe",
  "g10/eefffffffag14/beffffbg12/dg19/eg15/eg35/efffbffffffaffaffbefbffffffffeffefffefeg14",
  "/effeg15/eg45/bbffff"]

/-- Packed bitset 53 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask53 : Nat := sunMask% [
  "g20/dffffffdg28/eg29/dg24/eg10/ecffffeg11/eg203/efffffeg23/eg41/eg36/cg16/eg27/bbffeg1",
  "4/9dfffffceeg26/dc8ffffefffffffffbeeg23/bg17/ecg46/ag24/eg10/eeg40/ddfffffdfffdg30/dff",
  "ffdg17/ddg34/dg29/dg23/dfffffcg11/cg16/bg18/dg223/cg15/bfag63/bfffffffefffffffffafag40",
  "/ddg15/dbg17/bffffdddg29/bg10/bbg15/d99g69/dg11/dg246/bfeffffffffbfffffeeg10/effffffbf",
  "bffecg22/b8fag15/bg16/a8fag14/eeg10/bg12/bg10/bfffffffdfffffffffeg73/dg15/bbg23/eeefff",
  "fffffeffefffeefffffffffefeffffefeg27/efefffeeeg214/eeg11/effdg20/effffefffdg17/dg35/dg",
  "31/dg11/dfffffffffdg17/dg11/dfdg87/bg17/bffbffaffaffcg11/effffffaffffddffffdg17/bffaff",
  "fffeffffffffbg24/dg22/dg23/dfffff9fbg21/dfdg20/bbg36/ddg40/ceg29/eg34/cfffffeg29/ceg29",
  "/dbg20/efffffeg11/efeffffffbffefdg134/bffffffffcffbg38/bfffffeg52/bg16/eeg23/eg22/baff",
  "fffebfffffffffbg35/bg457/dg40/eg29/eg11/bg17/eeg16/bg23/eg37/affffffffbg20/bfffdg10/bf",
  "bg22/eg39/bffdfffaffaffae8fffffffffeffffffefeffffffffbg16/bfeg34/afeefffffbfffffffbbff",
  "ff"]

/-- Packed bitset 54 in the quad geo8r04neg z certificate. -/
noncomputable def certificateQuadGeo8R04NegZMask54 : Nat := sunMask% [
  "g24/dg23/dg29/efefffffdg39/efeg11/eg27/9bffbfffffbffdg10/dffffffdg11/9ffbffffffffbffff",
  "bbbg15/bg21/bfdfdg39/bbffbffbffbffbbfffffffffeg11/eg17/bfaffffbafbg13/bfffffeg12/bffbf",
  "efefbg31/cg19/eg16/dg11/eg22/dfcg47/eg41/eg13/dg33/bg23/dfdg17/dfffffffffeg34/dg23/dff",
  "ffffdg22/ddg23/dg64/dfffffdg10/edffdg27/effffdcg23/9f9g27/ag184/bg83/ag44/dg11/dffdg24",
  "/dg59/bg43/dfffffdg20/dfffffdg74/dg188/bfffffeeg10/effdfffffffffdffffeg18/cfdg32/eg17/",
  "eeg10/bg26/9g14/cg35/9ffffffffdg45/bg21/efffffdffffffcffdfffefffffffffdcfffffdg14/dfff",
  "ffffefefffffffffdfefdg13/cg21/dg194/dg14/dg14/dg17/dg89/dg17/dffdg17/dg41/dg38/bg17/bf",
  "fbffaff9ffcg24/dffffcffdffffffffbaffffbbfbfffffdg33/dg11/bg10/dg29/bg41/bffffbbg92/dg1",
  "7/dg33/cfdfffeg82/efffffeg10/eeffdg14/eg26/dg80/cg35/dg17/dg22/8g53/dfffdfdfffdfffffff",
  "fceg23/dg16/bfffffbbfffffeg15/cfffdg15/dfdffffffffbg378/eg106/cg42/eg47/bg91/9fffdg17/",
  "dg57/bffffffaffbffaefffffffffeeg17/ag16/afefffbfefffffffffbg17/eaffffefffbfffffffbaeff",
  "f"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R04NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R04NegZMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R04NegZMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R04NegZMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R04NegZMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R04NegZMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R04NegZMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R04NegZMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R04NegZMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R04NegZMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R04NegZMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R04NegZMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R04NegZMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R04NegZMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R04NegZMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R04NegZMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R04NegZMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R04NegZMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R04NegZMask18
private noncomputable def m17c0 : Nat := certificateQuadGeo8R04NegZMask19
private noncomputable def m18 : Nat := certificateQuadGeo8R04NegZMask20
private noncomputable def m19 : Nat := certificateQuadGeo8R04NegZMask21
private noncomputable def m20 : Nat := certificateQuadGeo8R04NegZMask22
private noncomputable def m21 : Nat := certificateQuadGeo8R04NegZMask23
private noncomputable def m22 : Nat := certificateQuadGeo8R04NegZMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo8R04NegZMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R04NegZMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R04NegZMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R04NegZMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R04NegZMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R04NegZMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R04NegZMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R04NegZMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R04NegZMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R04NegZMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R04NegZMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R04NegZMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R04NegZMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R04NegZMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R04NegZMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R04NegZMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R04NegZMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R04NegZMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R04NegZMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R04NegZMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R04NegZMask45
private noncomputable def m43 : Nat := (sunMask% ["g4320/"])
private noncomputable def m44 : Nat := certificateQuadGeo8R04NegZMask46
private noncomputable def m44c0 : Nat := certificateQuadGeo8R04NegZMask47
private noncomputable def m45 : Nat := certificateQuadGeo8R04NegZMask48
private noncomputable def m46 : Nat := (sunMask% ["g4320/"])
private noncomputable def m47 : Nat := certificateQuadGeo8R04NegZMask49
private noncomputable def m48 : Nat := (sunMask% ["g4320/"])
private noncomputable def m49 : Nat := (sunMask% ["g4320/"])
private noncomputable def m50 : Nat := certificateQuadGeo8R04NegZMask50
private noncomputable def m50c0 : Nat := certificateQuadGeo8R04NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo8R04NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo8R04NegZMask53
private noncomputable def m53 : Nat := (sunMask% ["g4320/"])
private noncomputable def m54 : Nat := certificateQuadGeo8R04NegZMask54
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63066, 38766, 63075, 45157, 285613, 52531, 53379, 49509, 27270, 129145, 10234, 26923, 107002,
    94093, 260696, 63955, 61592, 94070, 10484, 79079, 115403, 10272, 100664, 34531, 26734, 10377,
    10304, 107090, 42842, 53451, 45353, 38876, 79001, 48519, 315971, 69889, 108277, 26738, 268037,
    169456, 331047, 45836, 236142, 94537, 217497, 109200, 247665, 303804, 79329, 63605, 408047,
    10891, 157995, 266418, 115463, 370654, 95311, 42695, 103221, 70684, 35827, 39391, 299084,
    272350, 1195, 71038, 180227, 80276, 199689, 27669, 233644, 193467, 125208, 11841, 94797,
    199350, 208722, 266536, 258409, 95062, 104471, 40560, 94764, 300292, 150546, 94544, 163712,
    299150, 49551, 199566, 222302, 64779, 112276, 189559, 226495, 104405, 11757, 185734, 319343,
    64878, 53827, 12236, 300359, 95332, 44770, 95432, 187052, 52818, 247970, 11596, 35414, 35852,
    107063, 101557, 70592, 158287, 163786, 127400, 42808, 11406, 11977, 70872, 70525, 101009,
    43758, 158940, 161360, 260835, 45246, 158236, 28369, 28186, 48907, 61740, 235411, 28489,
    49901, 11693, 68370, 95352, 2296, 151002, 54060, 53789, 11489, 196114, 293030, 248892, 2162,
    65308, 149928, 303967, 3790, 211609, 101701, 228160, 270067, 130380, 130410, 310451, 176861,
    223155, 300329, 71614, 29592, 125254, 61872, 261347, 101353, 255633, 101820, 163608, 338229,
    29755, 38295, 319441, 346177, 115988, 355368, 299473, 38358, 236453, 103744, 97663, 168565,
    35461, 269946, 189597, 223127, 147311, 62156, 127070, 136557, 308910, 101278, 200895, 322495,
    248907, 308928, 62180, 242018, 39917, 110007, 161842, 29541, 178822, 169902, 288108, 2629,
    405395, 54310, 304213, 169174, 81973, 159029, 163118, 13854, 270881, 14853, 38243, 97573,
    384888, 54410, 71354, 13113, 81382, 71365, 166333, 151223, 321368, 196074, 243753, 39751,
    14087, 164133, 4096, 82295, 294071, 101841, 35363, 49777, 14176, 272842, 46391, 303181,
    137017, 44862, 136599, 338004, 315604, 242428, 269690, 97664, 15005, 127836, 278048, 111886,
    14337, 50641, 261908, 83092, 176074, 126101, 152292, 282459, 278127, 15127, 268433, 170462,
    304837, 193785, 132127, 15611, 351098, 85797, 62372, 181120, 270612, 5608, 56107, 218136,
    15852, 326697, 233803, 55363, 131250, 271591, 96057, 171063, 351010, 84033, 30369, 64812,
    149042, 61825, 127015, 290803, 29411, 140114, 117956, 261096, 97429, 12389, 2551, 81114,
    124631, 250194, 167277, 46801, 362092, 186385, 317638, 3975, 294446, 112440, 13047, 2853,
    201669, 268532, 169928, 54480, 217952, 97646, 110091, 217703, 140352, 130592, 362099, 143776,
    74362, 72276, 16500, 168621, 316133, 242354, 159225, 282573, 261968, 167166, 104982, 222899,
    31251, 386707, 394223, 42816, 105442, 288303, 273393, 140746, 112491, 15218, 241277, 163215,
    39800, 40289, 73597, 98004, 337605, 326645, 127660, 278205, 4311, 117766, 107161, 250376,
    3272, 194225, 311457, 83645, 243174, 194270, 85719, 280526, 209268, 211126, 143505, 50223,
    151947, 300552, 132248, 344261, 304898, 147535, 152824, 177431, 312215, 138847, 110282,
    259721, 190479, 30329, 249776, 325807, 361438, 31696, 171078, 36796, 47112, 250708, 294359,
    209684, 330354, 226960, 97090, 199976, 38508, 325253, 64408, 85383, 85842, 65767, 96085,
    338203, 103862, 287002, 5208, 350919, 272700, 109636, 116155, 212159, 280981, 2044, 29687,
    54888, 301614, 244237, 389545, 151706, 164537, 170800, 17926, 16629, 279348, 170019, 170816,
    107466, 128900, 65433, 16715, 4136, 16731, 40245, 300482, 130800, 164266, 190148, 369144,
    195888, 107488]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [161580, 286247, 159354, 179534, 130913, 63377, 64221, 291603, 338268, 229568, 5513, 143437,
    168635, 3289, 198240, 158811, 267116, 309141, 315036, 15760, 343878, 29178, 206094, 137555,
    212437, 206145, 61991, 228425, 282604, 69433, 105817, 313049, 229093, 164425, 47160, 16300,
    337919, 315059, 334621, 357491, 170621, 116105, 170660, 151244, 16396, 167373, 65050, 44256,
    40266, 83454, 68696, 200417, 244093, 158798, 152642, 63456, 210792, 228317, 30477, 147882,
    51241, 30621, 303081, 149414, 273734, 149431, 196690, 396022, 111939, 357455, 420449, 295144,
    290958, 86015, 144669, 125298, 137745, 98472, 212923, 392201, 282795, 295270, 348858, 371976,
    270233, 397901, 330017, 262583, 250940, 351132, 331088, 86170, 47212, 239950, 144786, 268807,
    337427, 98603, 213056, 357876, 213073, 322921, 362538, 362552, 310580, 65803, 274099, 237423,
    171687, 251044, 392587, 398674, 322386, 380336, 415930, 145167, 334987, 357934, 110458, 86505,
    133304, 317302, 423981, 378952, 300860, 18967, 218773, 268928, 295534, 426768, 249033, 417050,
    230476, 106057, 425129, 410840, 302006, 313349, 6298, 407694, 351159, 379533, 213470, 36932,
    6343, 258663, 413113, 288654, 230515, 263029, 110497, 288693, 255109, 234199, 171836, 287833,
    230574, 305504, 344532, 114102, 426789, 381351, 274421, 371142, 237690, 191235, 263074,
    370761, 195570, 133637, 351168, 374237, 267391, 362718, 390402, 271751, 263121, 124035,
    230608, 293150, 303359, 242533, 344727, 227064, 422072, 118711, 124087, 20048, 390852, 218997,
    296001, 20117, 332117, 230709, 167663, 43386, 51286, 381942, 182866, 219106, 176206, 309734,
    20729, 290453, 219142, 362824, 405428, 291736, 32651, 153768, 230919, 426814, 214228, 274891,
    87890, 411005, 20789, 248396, 230955, 312434, 166097, 106247, 391732, 224552, 403279, 412089,
    254129, 75025, 417148, 293554, 57941, 224635, 394650, 306225, 341774, 402092, 256740, 362930,
    407183, 376480, 344963, 251672, 106285, 219261, 349276, 387782, 67896, 418187, 58409, 395977,
    88733, 251984, 334704, 32950, 393133, 58434, 385584, 394692, 221306, 364694, 252109, 202876,
    252137, 21849, 166571, 275380, 381567, 338784, 172873, 214579, 381407, 416116, 289172, 264007,
    125022, 231568, 381487, 178859, 421959, 183596, 319788, 382802, 296796, 338893, 343171,
    183685, 416925, 386787, 326958, 421147, 119976, 328246, 423752, 89306, 245687, 75722, 214866,
    306704, 407246, 259919, 43449, 347944, 264264, 426817, 210242, 397098, 426835, 407292, 415496,
    340232, 76012, 231814, 89610, 186844, 89628, 339050, 357632, 76111, 426848, 366087, 192530,
    183987, 199087, 225175, 283792, 219416, 352965, 120447, 283855, 365327, 414383, 324290,
    240094, 373009, 59367, 120712, 324340, 240120, 23044, 355189, 420396, 90441, 99557, 360881,
    337751, 276080, 393208, 8852, 392598, 410358, 8874, 387189, 246088, 286454, 286476, 121084,
    405570, 37239, 365012, 174139, 99671, 68020, 366334, 395851, 33549, 376825, 249939, 395610,
    232150, 23791, 311923, 99741, 9376, 9430, 260413, 90913, 393590, 221814, 160074, 203849,
    207700, 276541, 381498, 337277, 384093, 121188, 232306, 409229, 24023, 340306, 312670, 299787,
    409254, 276649, 307586, 297617, 307616, 289676, 387560, 406271, 42000, 397275, 99860, 77106,
    287942, 115349, 204228, 174599, 276757, 204262, 372179, 248488, 354906, 316086, 204330,
    392435, 91574, 361221, 390240, 398544, 420174, 408196, 259357, 394056, 77605, 77633, 411668,
    134230, 77676, 290619, 91967, 149681, 51922, 139733, 301326, 290628, 398588, 388740, 279526,
    252424, 411733, 148469, 398170, 122257, 409740, 389355, 385964, 252535, 345901, 314616]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [232965, 426877, 308304, 324764, 238989, 204681, 126836, 321630, 298287, 141705, 278982, 157156,
    239071, 277406, 265744, 233084, 308365, 298321, 162916, 135334, 175210, 384380, 409772,
    424744, 290728, 138474, 373886, 426888, 345996, 424978, 420845, 138506, 351473, 163337,
    308535, 135514, 334318, 62948, 239217, 239238, 418547, 330733, 426904, 337049, 397429, 395673,
    357417, 52418, 333566, 204791, 388902, 402629, 208447, 403989, 226267, 93517, 363729, 408253,
    93673, 205209, 259068, 48082, 53375, 327015, 226412, 419302, 325613, 377291, 373475, 266260,
    411208, 337158, 128458, 334331]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1,
  0) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [39, 93888, 34353, 34351, 160677, 100652, 166770, 43579, 27097, 303686, 169403, 300212, 48449,
    26861, 293757, 27064, 45206, 301585, 63108, 310127, 27052, 112224, 125496, 301745, 94166,
    252727, 34511, 193317, 161242, 94296, 768, 150264, 150253, 10337, 10156, 66376, 10162, 104179,
    198430, 112085, 34614, 553, 64633, 64505, 470, 104194, 186591, 235255, 222461, 266407, 272324,
    94512, 37561, 270369, 10848, 103014, 157784, 66364, 94351, 70010, 377, 70044, 169485, 271366,
    220125, 138, 94968, 695, 161262, 53473, 282365, 150488, 261022, 128709, 44662, 151021, 266544,
    311069, 222588, 114880, 303901, 124491, 44050, 123258, 208781, 210921, 64749, 150509, 199413,
    27431, 272088, 44686, 42645, 129950, 115874, 61721, 268110, 95411, 104097, 12083, 45297,
    221974, 270574, 243580, 107899, 299040, 289985, 266620, 268073, 147198, 272040, 129520,
    268223, 254492, 282176, 158394, 293908, 125698, 286833, 79617, 67004, 1694, 369109, 247965,
    217634, 94911, 270905, 4793, 127347, 222485, 53978, 100909, 97341, 12324, 129903, 162039,
    169225, 280396, 28578, 221081, 189474, 11286, 351616, 303859, 46052, 49525, 206458, 272464,
    52984, 200249, 136745, 360290, 96540, 268630, 152393, 28638, 179564, 206056, 262174, 139173,
    35199, 150814, 2278, 260945, 70501, 115762, 27522, 12164, 103318, 53903, 53916, 128747,
    260899, 2378, 81661, 201560, 130153, 229422, 193660, 71632, 28854, 12909, 159082, 101175,
    2070, 61899, 71325, 198673, 12440, 237079, 304235, 81350, 104906, 151349, 113074, 30928,
    65322, 136993, 82411, 71427, 129328, 248943, 294111, 14379, 130670, 16606, 180928, 218295,
    96811, 340998, 65467, 84743, 98038, 229602, 236278, 316574, 3367, 139127, 163251, 78892,
    79685, 103499, 70884, 95005, 12221, 35960, 288037, 44082, 158415, 123231, 49957, 199213,
    80988, 180788, 116685, 38006, 211666, 266917, 243983, 200943, 71198, 222795, 159021, 13803,
    254972, 293609, 197614, 360424, 371385, 54393, 248213, 97557, 2159, 367343, 185905, 223291,
    28977, 206527, 299230, 378065, 181297, 12535, 291592, 259185, 96650, 158733, 84518, 311608,
    290922, 244045, 291654, 170793, 262053, 185969, 279634, 392836, 362150, 138807, 294598,
    287220, 44313, 206668, 84957, 152587, 401981, 153328, 55946, 304569, 268459, 143573, 31582,
    85120, 412516, 248057, 325808, 67604, 299306, 378425, 132727, 97186, 273638, 153042, 334925,
    163648, 36862, 127686, 98402, 113575, 138886, 396700, 18393, 194403, 337994, 268970, 141257,
    421067, 32254, 312341, 274459, 323487, 426914, 74821, 404293, 354045, 291807, 365363, 214457,
    386064, 88715, 357003, 159845, 358462, 58568, 360640, 88873, 360004, 338775, 410249, 363153,
    33372, 75947, 59308, 398321, 99301, 297010, 376725, 198018, 89928, 120523, 420939, 371445,
    349360, 186219, 324304, 173688, 426930, 283946, 329841, 90405, 245934, 60087, 376802, 367266,
    420753, 419698, 321079, 203927, 265032, 372380, 232467, 340787, 310406, 400819, 193309,
    377783, 174816, 377101, 92933, 138432, 265760, 280715, 157371, 271249, 160588, 234961, 252710,
    391174, 42503]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [69615, 114814, 127252, 43847, 107767, 34427, 111317, 68982, 10200, 78906, 93989, 26955, 161377,
    260718, 111506, 66925, 10750, 63705, 160868, 100741, 35922, 1573, 35201, 1833, 163894, 220391,
    45263, 29399, 127452, 1474, 38961, 124925, 11260, 94670, 105303, 200004, 46743, 189692, 2696,
    236541, 272485, 2921, 82266, 194126, 151626, 378849, 212296, 169994, 304416, 300130, 4265,
    241074, 212131, 311693, 62529, 260633, 383037, 270845, 228134, 32089, 224392, 291100, 398988,
    231915, 392306, 326140, 404563, 276780]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 7, -8) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [48128, 315678, 43847, 38775, 26955, 94286, 107767, 111506, 112107, 10049, 10200, 78906, 148671,
    123062, 1833, 1573, 63705, 26768, 34580, 35922, 287364, 260718, 312788, 1474, 38961, 101614,
    2696, 200177, 222396, 82266, 3051, 169994, 50730, 164564, 97982, 248199, 104534, 142186,
    124925, 163894, 195263, 11541, 101681, 189692, 38257, 294244, 67484, 330190, 131636, 168936,
    31172, 151626, 127452, 29942, 262008, 319466, 4265, 30181, 229626, 241074, 98370, 212131,
    250581, 311693, 383037, 144609, 254006, 6363, 145433, 292989, 357276, 224464, 291100, 172453,
    41784, 392306, 423945, 404563, 414586, 276780, 425944]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 5, -8) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [69615, 114814, 108714, 37526, 127252, 100819, 34427, 68982, 93989, 111317, 103254, 161381,
    111506, 128571, 129671, 79110, 226511, 128542, 11123, 1833, 95020, 299133, 1219, 45263, 31172,
    212296, 64146, 12240, 1474, 1502, 35201, 161329, 227851, 158944, 129876, 94670, 403186,
    160868, 236541, 272485, 142150, 194126, 378849, 261994, 169994, 50730, 4265, 97146, 294386,
    311693, 62529, 16193, 270845, 228134, 32089, 305243, 224392, 292989, 291100, 323631, 398988,
    231915, 392306, 423945]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [37526, 315678, 38775, 161223, 127252, 10200, 10419, 112107, 93989, 317005, 66947, 27905,
    148671, 53537, 227851, 63705, 34580, 1833, 1465, 11557, 377302, 248199, 35922, 1474, 260886,
    148690, 229285, 29399, 236541, 4081, 31172, 127452, 169994, 250694, 237182, 11123, 1502,
    142186, 94670, 11541, 300250, 293987, 105303, 268481, 189692, 200964, 288174, 13962, 272485,
    201184, 71446, 209599, 73124, 167410, 330190, 131636, 194126, 151626, 261994, 262008, 319466,
    143931, 112798, 164629, 304882, 30181, 311693, 305243, 19693, 224464, 291100, 323631, 33265,
    7982, 398988, 231915, 309921, 392306, 310005, 307316, 267549, 423945, 401850]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 93888, 34361, 34351, 315678, 160677, 166770, 38775, 27097, 303686, 94286, 169403, 26861,
    128484, 48449, 45206, 37561, 42943, 63108, 301585, 94296, 27052, 301745, 161242, 112107,
    34511, 26955, 10162, 42569, 10419, 10156, 66376, 198430, 768, 44634, 104179, 124456, 52637,
    27064, 10200, 222461, 266407, 10848, 186591, 148671, 10128, 70167, 272324, 235255, 211444,
    94166, 34580, 161322, 271366, 157784, 70044, 27431, 215, 34614, 695, 53473, 169485, 335150,
    470, 66364, 220125, 138, 123258, 311069, 124491, 222485, 268223, 254492, 268096, 28114,
    270574, 112207, 303901, 128709, 115874, 11265, 189474, 148690, 289985, 49117, 287372, 303859,
    150602, 177922, 293987, 150509, 330148, 248199, 205444, 78892, 63705, 107899, 210921, 208792,
    959, 114880, 127347, 35036, 150814, 282176, 128735, 288037, 115762, 412986, 11286, 268073,
    270905, 360468, 28638, 4793, 103499, 269623, 35922, 260945, 293908, 42645, 125698, 151021,
    70725, 1465, 260886, 351616, 335507, 348722, 71632, 50435, 187427, 52986, 14042, 338088,
    62245, 330190, 237110, 14379, 31172, 261923, 73272, 143799, 84495, 153181, 152393, 340994,
    97982, 65467, 261704, 142828, 53978, 272040, 115784, 35199, 2274, 158394, 28664, 30723,
    101614, 44082, 67004, 104097, 1804, 211534, 308926, 205894, 170135, 13661, 101175, 2068,
    71325, 198673, 12442, 237079, 36296, 304235, 95786, 38287, 193603, 2879, 104906, 151349,
    82266, 96518, 167410, 365489, 411217, 178962, 341095, 96719, 151626, 130670, 84518, 239682,
    165868, 16606, 262008, 164564, 218295, 188343, 270181, 279656, 362150, 164629, 84743, 98038,
    137284, 206668, 316574, 206056, 170473, 300699, 304569, 139127, 36676, 268236, 140313, 294036,
    70800, 142186, 158132, 123231, 28136, 1852, 2378, 268481, 189963, 85601, 147328, 282398,
    200866, 101681, 268124, 229422, 211086, 96269, 165854, 243983, 193660, 261527, 200943, 254698,
    222795, 158461, 293609, 371385, 2159, 55665, 338102, 206527, 136745, 96540, 116005, 261258,
    279890, 12535, 294111, 12584, 131636, 188461, 378836, 83124, 97721, 112763, 290922, 84579,
    15162, 319466, 112798, 262370, 167477, 186031, 63437, 30181, 179564, 401981, 108455, 82727,
    31582, 229626, 72670, 97146, 85401, 299306, 98370, 31900, 311693, 144501, 84174, 284927,
    335688, 97190, 153042, 150123, 181868, 126467, 56518, 367438, 86346, 41425, 98622, 254006,
    148142, 397731, 268970, 401103, 213521, 421067, 333806, 32685, 74821, 47401, 74933, 163286,
    341689, 57825, 253173, 166875, 166895, 256762, 346971, 88715, 382034, 41784, 88865, 264211,
    183784, 220275, 363153, 415855, 283728, 59308, 89711, 329789, 419506, 398321, 99301, 387844,
    76202, 198018, 371445, 90153, 426956, 426930, 283946, 163540, 358772, 426676, 307316, 60087,
    376802, 267549, 9187, 51745, 330582, 321079, 423945, 33770, 232467, 414586, 24345, 276780,
    400819, 406565, 129423, 265237, 307966, 368083, 106799, 92933, 138432, 265760, 425944, 280715]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 1, -4) (1, 1, 0) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [69637, 100652, 43562, 43579, 310127, 193317, 150264, 252727, 10337, 150253, 78906, 114863,
    10873, 375997, 66925, 27257, 312788, 44662, 10049, 161262, 272088, 261022, 38961, 129950,
    299040, 80167, 94351, 79685, 104534, 1573, 12324, 221081, 124689, 112085, 26768, 270369, 377,
    94968, 266383, 95005, 129520, 1474, 70501, 161329, 68531, 95411, 280396, 217634, 222588,
    64749, 46052, 49525, 169813, 54216, 151283, 38257, 54393, 222396, 136993, 170793, 84949,
    144128, 3367, 70216, 70884, 100909, 44686, 79617, 124925, 268474, 169225, 158268, 12164,
    74276, 195263, 39359, 81661, 221135, 185765, 360424, 294244, 294259, 272464, 81350, 200249,
    29775, 13314, 291592, 127452, 268630, 189769, 50730, 258473, 40841, 262055, 392836, 236278,
    132303, 241074, 40457, 178801, 139173, 212131, 17606, 132727, 127686, 98402, 223523, 6363,
    357003, 75947, 89928, 420939, 419698, 340787, 289811]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 3, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [69637, 52558, 26637, 43562, 69746, 103, 43579, 196411, 166, 94223, 351837, 150253, 78906,
    103034, 10873, 375997, 45369, 39059, 163748, 104091, 12324, 27257, 95410, 53394, 157817,
    94968, 266383, 161329, 221081, 69361, 270369, 377, 70698, 70938, 35951, 129950, 124925, 44078,
    268474, 266485, 195263, 80167, 39359, 49525, 139944, 104841, 294244, 235715, 278071, 35704,
    15103, 137130, 4773, 144128, 10049, 26768, 70216, 70884, 100909, 1573, 1474, 44686, 158268,
    68531, 74276, 176009, 11075, 222588, 243687, 12645, 292425, 101666, 378049, 376043, 228342,
    151283, 311544, 360424, 294259, 272464, 29775, 82420, 212469, 127452, 55726, 392836, 236278,
    3348, 132303, 40457, 85447, 143713, 149383, 348825, 380332, 6363, 419922, 224399, 420300,
    340424, 306937, 394963, 204389, 193309]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 1, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [100652, 43562, 100705, 43579, 48820, 112224, 310127, 193317, 252727, 338053, 10337, 317005,
    10873, 150264, 78906, 163754, 94968, 44662, 112085, 107018, 94351, 161262, 272088, 64749,
    270369, 53537, 70938, 79706, 12324, 61721, 95411, 221081, 221974, 299040, 46052, 49525, 53394,
    377, 70884, 95005, 129520, 129950, 70501, 44078, 280396, 222588, 81661, 4081, 136993, 168936,
    143931, 304882, 199413, 100980, 100909, 1474, 44686, 260877, 35960, 129903, 169225, 10944,
    150488, 39359, 229285, 105303, 80988, 130153, 159021, 28854, 159082, 360424, 97557, 294244,
    52836, 65322, 223291, 201184, 291592, 127452, 268630, 261994, 212509, 258473, 262053, 250694,
    55946, 241074, 40457, 139173, 334925, 5134, 340540, 127686, 98402, 223523, 291386, 171505,
    323631, 291807, 334388, 33265, 7982, 75947, 379554, 195042, 180124, 185412]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [100652, 52558, 100677, 43562, 69746, 100705, 78824, 303753, 103, 166, 94223, 35174, 193317,
    45369, 317005, 26802, 375997, 150253, 150264, 199413, 103034, 176827, 109269, 163748, 35951,
    44662, 10049, 53394, 94968, 53537, 70698, 199232, 35201, 49525, 70938, 168458, 70501, 139944,
    151283, 233624, 127452, 143931, 107018, 157817, 26768, 70216, 354, 70884, 100980, 40533,
    35960, 44078, 136612, 68531, 280396, 74276, 195263, 39359, 243687, 169813, 149134, 177385,
    415795, 368886, 180354, 228342, 311544, 185765, 151147, 52836, 235715, 223291, 317768, 166853,
    143449, 304882, 144128, 132303, 40457, 85447, 143713, 127686, 223523, 380332, 86815, 334388,
    180124]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [69615, 93888, 34316, 26620, 34351, 37526, 100652, 160677, 301585, 303686, 78970, 301745,
    125130, 45206, 27089, 125496, 139831, 34427, 37565, 310127, 150264, 161242, 252727, 198430,
    193317, 10162, 93989, 10337, 44579, 123095, 128571, 26870, 175739, 64505, 553, 293185, 11243,
    27787, 70010, 103254, 112085, 161262, 42615, 270369, 79110, 125149, 53537, 103014, 269886,
    272324, 125545, 64686, 79486, 94968, 169477, 271366, 199453, 64567, 138, 139851, 199413,
    222485, 205679, 242104, 124528, 220125, 27985, 147198, 64146, 369109, 299040, 64749, 208527,
    303901, 288014, 236365, 282176, 48592, 44662, 140017, 129950, 104097, 45263, 222588, 94911,
    38823, 128542, 53972, 35199, 1502, 95411, 266544, 227851, 260899, 107899, 166237, 320052,
    53691, 11714, 272088, 268223, 11123, 80360, 260886, 300250, 159082, 70886, 12221, 42645,
    125698, 1453, 115874, 61721, 162039, 158415, 280396, 28578, 71051, 53916, 222795, 163989,
    13803, 52984, 52836, 117431, 4081, 15033, 194126, 262053, 340998, 392789, 169279, 164629,
    187132, 294386, 143675, 28465, 112514, 254492, 12240, 35960, 63270, 70501, 169225, 269907,
    103318, 54036, 158944, 199213, 94670, 196573, 201558, 29399, 292462, 28805, 81238, 13709,
    3929, 12909, 63353, 61893, 196452, 2159, 39732, 199869, 186689, 104906, 117444, 338102, 67438,
    201184, 376114, 127004, 360290, 96540, 200368, 200385, 127813, 104954, 237110, 31172, 153120,
    73309, 195840, 261998, 291654, 143931, 180928, 343691, 55717, 15826, 111669, 364973, 362007,
    344178, 290096, 381391, 144350, 319375, 206817, 140537, 97146, 248057, 167626, 40509, 117325,
    62034, 181218, 127686, 98412, 223523, 95005, 150814, 3705, 27522, 64919, 53903, 105303, 1871,
    64960, 337183, 261058, 311454, 190321, 96197, 130153, 229414, 50011, 38214, 259737, 158974,
    327145, 200964, 81878, 71632, 28850, 54326, 211544, 299200, 185867, 54393, 248213, 68436,
    101191, 239790, 206483, 13962, 12440, 237079, 272485, 113062, 367343, 82186, 198534, 65322,
    200267, 4058, 46373, 13156, 211876, 142946, 326880, 28977, 40704, 71427, 147616, 286866,
    140144, 378065, 67484, 209599, 250312, 73124, 81571, 128687, 14319, 81604, 35685, 73193,
    368839, 180875, 236771, 186715, 304762, 83372, 46457, 250659, 72419, 140414, 4181, 294598,
    85205, 267727, 282135, 177440, 40441, 123438, 177474, 65702, 179114, 123870, 140980, 288266,
    250724, 322244, 137594, 16100, 109600, 144549, 85483, 132727, 137690, 56243, 5134, 278243,
    163648, 340540, 138886, 396700, 181881, 194403, 56518, 282874, 337994, 305243, 287047, 32579,
    172189, 323487, 291066, 245179, 419415, 354045, 75020, 291100, 323631, 291807, 376473, 423720,
    224677, 154186, 58018, 332700, 166589, 257078, 224882, 275625, 418446, 363153, 398988, 306770,
    33372, 155063, 59308, 399018, 379554, 329789, 406158, 297010, 231915, 411069, 371445, 309921,
    392306, 173688, 66743, 283946, 51646, 411119, 245934, 310005, 318713, 384725, 347690, 422421,
    345645, 166659, 184849, 324473, 208418, 229204, 225556, 423945, 372380, 160131, 24377, 307729,
    340397, 9929, 64337, 226098, 351493, 377511, 265990, 277495, 233252, 26008, 384448, 279091,
    242748, 252645, 334819, 42473, 135690, 253525, 343105, 329514, 207975, 420877, 148609, 233450,
    234961, 61510, 252710, 398287, 42503, 205350, 384551]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26587, 108714, 34361, 26880, 166770, 142036, 63134, 127252, 44634, 199384, 768, 27052, 53578,
    112224, 111317, 161381, 68982, 94512, 139976, 150253, 34614, 64546, 403186, 11867, 100819,
    157784, 34777, 38955, 695, 247965, 247942, 66330, 303859, 360399, 212296, 48449, 97308, 67004,
    1219, 128747, 2070, 85192, 144501, 35174, 139336, 222461, 79685, 2278, 1263, 128709, 95502,
    293908, 44050, 108808, 79743, 2466, 54242, 193660, 365073, 303145, 129328, 175895, 248943,
    130670, 378849, 311608, 152881, 261875, 50313, 316191, 325808, 16193, 5184, 144608, 292989,
    338820, 336298, 326091, 347262, 398321, 99301, 120523, 307613, 220306, 232467, 24436, 93595,
    337134]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 7, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [157741, 34353, 38775, 166770, 27052, 27064, 94166, 169403, 70044, 768, 44634, 112224, 10200,
    107018, 10848, 53473, 10156, 66376, 139336, 248572, 48449, 49245, 277822, 64546, 28664, 67004,
    287372, 338053, 695, 35036, 70725, 189474, 289985, 303859, 247965, 37790, 360399, 205578,
    54242, 34614, 222461, 100909, 97308, 140313, 12324, 79836, 45297, 37834, 293609, 2070, 129328,
    248943, 130670, 65467, 30385, 85401, 144501, 127347, 272040, 2274, 35922, 79706, 189306,
    44050, 288037, 142186, 268110, 28114, 49957, 1804, 211479, 403186, 268481, 2476, 116685,
    211666, 158312, 209470, 288174, 254972, 2749, 101175, 360424, 97557, 303145, 113074, 30928,
    40124, 96650, 167410, 311608, 212509, 15162, 152393, 346266, 279634, 84743, 98038, 44313,
    152881, 325808, 5184, 177534, 318075, 224464, 365363, 264057, 275610, 75947, 398321, 238023,
    337256, 232467, 233192, 396342]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 5, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [48110, 26587, 157741, 48117, 108714, 62, 34361, 314904, 166770, 142036, 38934, 208654, 112224,
    107018, 127252, 239544, 63134, 100819, 169409, 241222, 103035, 289970, 247965, 79743, 11653,
    212296, 68781, 5184, 35174, 66330, 1263, 279574, 108808, 36027, 1219, 360399, 243680, 268297,
    240750, 2804, 400367, 159198, 130670, 294539, 378849, 126120, 361658, 50313, 325808, 178402,
    144608, 120523, 340764, 24436, 60671, 246446, 315426, 337134, 260549]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 7, -8) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [48110, 157741, 48117, 314904, 27064, 78873, 38934, 208654, 239544, 107018, 45746, 112224,
    35174, 63134, 66330, 94703, 287372, 169409, 64546, 695, 79743, 129671, 163754, 291514, 48619,
    189474, 103035, 382, 34614, 46121, 63289, 36027, 205578, 11653, 243680, 268295, 2070, 241222,
    137644, 68781, 5184, 48449, 34777, 103499, 1263, 140313, 279574, 290018, 46240, 142186, 1219,
    129876, 990, 37790, 205510, 198640, 2476, 101175, 341060, 267023, 112453, 2961, 112466, 28963,
    167410, 130670, 65467, 84743, 44313, 50313, 340065, 348705, 5788, 22657, 398321, 421983,
    419817, 405114, 314132, 168076, 382228, 242626, 300041, 225371, 24436, 315426]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 5, -8) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [157741, 100652, 37526, 38775, 48449, 48820, 27064, 125130, 78806, 128484, 69799, 166, 161299,
    157950, 301745, 38823, 10128, 42579, 150264, 42569, 10200, 193317, 161242, 199453, 10419,
    94166, 112085, 248199, 45206, 27787, 277822, 242104, 107018, 470, 49245, 66376, 34614, 553,
    269886, 53394, 124456, 107243, 115596, 258487, 298960, 148671, 70010, 285644, 186591, 199413,
    293185, 338053, 53541, 268236, 35036, 163754, 10952, 199226, 100980, 46121, 66364, 249491,
    163797, 70725, 208792, 94968, 42645, 61721, 136297, 140046, 124528, 220125, 150509, 229285,
    169477, 64546, 695, 70938, 79706, 282176, 28664, 148690, 311069, 180241, 46240, 123258, 49957,
    211479, 166237, 70386, 351554, 147198, 103499, 35951, 260877, 140313, 54020, 252764, 289985,
    39438, 103330, 1453, 80360, 158898, 260886, 71051, 189474, 351616, 34904, 11714, 287372,
    37790, 49472, 211489, 139875, 142186, 27522, 269907, 105256, 303859, 222588, 269967, 161814,
    959, 70443, 205578, 94911, 66431, 130394, 255720, 35922, 35960, 30723, 44791, 54042, 3742,
    199700, 39359, 53865, 28201, 200044, 101175, 117444, 50534, 96491, 112466, 40730, 31172,
    137152, 17095, 112514, 29300, 136451, 105303, 64960, 36049, 13430, 357773, 415795, 50011,
    38214, 259737, 13586, 200964, 222795, 223216, 97534, 293607, 68436, 97557, 186703, 82186,
    2961, 65322, 266741, 160920, 201184, 71427, 147616, 139040, 360290, 200313, 96540, 82455,
    96650, 73124, 200341, 104954, 44230, 153120, 46900, 97757, 65467, 164629, 54622, 130872,
    117038, 233906, 380026, 110216, 55225, 17186, 206676, 102225, 47036, 161467, 313125, 163251,
    132336, 15826, 212655, 123870, 140980, 208953, 206817, 140539, 39815, 69443, 30706, 70501,
    11541, 1852, 268481, 68566, 311454, 101681, 130153, 46756, 123308, 200943, 71585, 209470,
    13694, 81878, 71618, 158502, 2749, 54326, 82903, 185867, 236500, 2794, 272485, 52836, 210988,
    28963, 136681, 158617, 40124, 14201, 136745, 378065, 54560, 357222, 101434, 31038, 130200,
    12584, 170741, 167410, 140666, 136776, 180875, 195848, 130670, 84518, 268648, 190065, 130709,
    17900, 319466, 143931, 258473, 362150, 392791, 166853, 250453, 84743, 72519, 286263, 270932,
    43245, 5478, 368573, 309109, 341137, 137454, 83660, 63437, 365466, 30181, 304596, 179615,
    365474, 221432, 237182, 164672, 271639, 30293, 395579, 178170, 187132, 111669, 85205, 362007,
    267727, 105155, 51114, 179423, 331705, 55470, 97146, 85401, 139173, 144501, 355348, 30680,
    74155, 166469, 98402, 218186, 369329, 189963, 190325, 405467, 2476, 189692, 36137, 54826,
    158974, 71198, 159021, 167039, 341060, 404024, 151370, 14912, 201139, 223291, 286866, 181297,
    270102, 291592, 103440, 286673, 36435, 178962, 72295, 236771, 188461, 178273, 256065, 16559,
    290922, 261994, 84579, 212509, 15162, 109575, 72419, 346056, 112798, 193754, 167477, 83579,
    229528, 111592, 252894, 288317, 105610, 130967, 400132, 164641, 84902, 159428, 17060, 113343,
    50200, 233776, 186943, 304882, 4793, 179564, 250694, 136870, 85076, 266816, 85145, 319535,
    201382, 294717, 288266, 206129, 149976, 65749, 378425, 84166, 85483, 340065, 181218, 340540,
    127686, 348709, 223523, 41312, 190606, 199277, 396700, 18262, 397539, 212966, 86136, 292544,
    56518, 362483, 141163, 237381, 201770, 407679, 355479, 365636, 381721, 310959, 201805, 282984,
    413780, 256293, 19126, 6198, 356900, 249077, 65860, 86815, 32137, 145381, 369478, 369720,
    209889, 349010, 6629, 312341, 182455, 344680, 240529, 408770, 415791, 354859, 219018, 325082,
    305812]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, -4) (1, 1, 0)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [362751, 323421, 32579, 423220, 214206, 380458, 74821, 380467, 354006, 372769, 356980, 303404,
    74933, 296427, 99030, 188808, 166881, 306279, 224750, 154203, 256762, 426966, 339915, 88873,
    7838, 214547, 44470, 21913, 376557, 360004, 338775, 347041, 224882, 264057, 316436, 22294,
    7982, 363167, 359454, 296988, 8179, 425356, 399018, 155156, 22657, 398321, 421983, 426988,
    426201, 41880, 426956, 405114, 314132, 337948, 382228, 370143, 358772, 350317, 420578, 393571,
    51747, 367266, 365403, 203819, 300041, 187379, 365185, 204058, 343846, 417023, 208594, 394419,
    216083, 225556, 423945, 216156, 232467, 60653, 340397, 359499, 326196, 165597, 284214, 24850,
    225799, 77771, 134486, 204624, 398221, 278938, 366775, 398236, 135226, 322175, 364281, 289829,
    319993, 329314, 425944, 280715, 93060, 286625, 235977, 61204, 377509, 42473, 239291, 404809,
    427000, 93496, 396342, 422515, 160588, 234961, 359749, 42503, 427017]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, -4) (1, 1,
  0) c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, -4) (1, 1, 0)
  (c17c0 ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [93888, 34351, 166770, 34316, 26620, 160677, 301585, 94286, 27052, 26861, 37561, 303686, 42615,
    169403, 46034, 34580, 34511, 94296, 10848, 270369, 768, 79285, 310127, 10156, 125149, 222461,
    70044, 53473, 312135, 272324, 103014, 104179, 320568, 271366, 64505, 198430, 10162, 139831,
    161262, 139336, 44634, 35199, 138, 10873, 222485, 272040, 268223, 53878, 63270, 28114, 270905,
    124491, 78892, 64567, 272088, 150814, 115874, 63705, 11557, 107899, 114880, 150488, 157784,
    26870, 11123, 2274, 28578, 221081, 94670, 221974, 210921, 53691, 37893, 303901, 159082, 52984,
    39732, 206668, 44579, 125698, 129950, 268110, 169225, 151011, 280396, 104097, 1804, 112207,
    288014, 104906, 4081, 142946, 127004, 294111, 14379, 262008, 28638, 206056, 261704, 247148,
    177463, 319375, 30385, 127347, 70886, 269623, 115784, 254492, 40533, 261042, 140017, 288037,
    67004, 158415, 1465, 227851, 64949, 11286, 293987, 360399, 377302, 40585, 80990, 188422,
    229414, 211086, 96269, 13709, 193553, 71632, 13803, 288174, 254972, 101342, 54393, 237079,
    304235, 95786, 303145, 200267, 206527, 46409, 84414, 73193, 194126, 73309, 160964, 166840,
    291654, 180928, 244252, 218295, 270181, 170473, 401981, 304569, 143573, 139127, 364973,
    212411, 152881, 144350, 123438, 177474, 273638, 153042, 5134, 163648, 291386, 401103, 86966,
    318075, 57825, 264211, 75947, 283728, 59308, 329789, 198018, 371445, 173688, 66743, 411119,
    245934, 163540, 337256, 24377, 195186, 400819, 61110, 168853, 106801, 48009, 185447, 233192,
    265992, 277495, 426349, 334819, 122848, 220032, 387105, 217378, 252710, 391174]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 3, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8, 93888, 34316, 34351, 166770, 52558, 26627, 43562, 160677, 69746, 94286, 34383, 37561,
    100677, 226456, 34511, 35174, 169403, 94296, 46034, 34548, 459, 79285, 125149, 104179, 34580,
    70216, 53473, 109269, 10156, 161262, 44634, 10162, 222461, 124491, 222485, 138, 157784, 79471,
    45369, 270574, 210921, 270905, 168458, 136612, 151011, 127347, 161322, 358, 268223, 28114,
    108383, 158132, 266485, 222183, 115705, 317051, 108319, 117431, 261704, 142828, 272040, 53878,
    261042, 29273, 63705, 1465, 74276, 12053, 1804, 11286, 112207, 37893, 335507, 293987, 195812,
    200056, 368886, 161548, 151283, 250257, 261162, 237079, 262008, 139127, 36676, 40533, 158086,
    195350, 288037, 158415, 28136, 64949, 299040, 189226, 40585, 177385, 200866, 211062, 165854,
    193553, 13803, 163929, 360404, 304235, 95786, 112065, 408605, 303145, 55665, 15106, 83190,
    50697, 262036, 270181, 101464, 165991, 178341, 28638, 304569, 132303, 268459, 56454, 40417,
    187533, 144350, 312753, 164396, 177474, 250549, 30385, 229626, 98345, 153042, 159572, 262558,
    300793, 401103, 213521, 86966, 333806, 318075, 305990, 182843, 20881, 57825, 258841, 363082,
    291882, 264211, 283728, 59308, 8288, 198018, 292719, 99579, 163540, 264639, 337256, 184725,
    385814]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 1, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [48110, 93888, 34316, 26620, 34351, 48117, 78873, 161223, 38934, 112224, 63101, 169403, 35174,
    310127, 69746, 138, 42615, 269588, 94590, 53630, 63134, 93991, 94703, 235251, 103014, 270369,
    312135, 272324, 139831, 459, 100840, 104194, 161262, 444, 169409, 161322, 49909, 280396,
    66324, 290018, 140017, 291514, 48619, 303901, 128542, 26870, 64146, 311097, 94670, 150488,
    288014, 52984, 39732, 117431, 123095, 79110, 382, 64567, 28465, 260915, 125698, 279574,
    158086, 101086, 227851, 11557, 195812, 11942, 48269, 116087, 198640, 241222, 4081, 127004,
    84414, 31622, 5188, 358, 272088, 272040, 268223, 158138, 1804, 28578, 124615, 990, 221974,
    270394, 260094, 378820, 29399, 292462, 198656, 36167, 127715, 360404, 331620, 237079, 200267,
    4058, 35642, 136987, 13156, 211876, 67484, 331076, 194126, 270180, 181503, 178343, 311663,
    401981, 351671, 55384, 381391, 226957, 271568, 177474, 250549, 248057, 294386, 278243, 126444,
    282874, 394470, 86966, 427033, 295842, 371445, 302232, 293346, 184484, 410451, 24377, 315426,
    185447, 157371, 279091, 334819, 252710, 398287]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 3, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [8, 93888, 34351, 52558, 26627, 48117, 42615, 38934, 34548, 94286, 69746, 78970, 138, 100677,
    226456, 169403, 34522, 35174, 46034, 34383, 93991, 459, 310127, 444, 287963, 125563, 37745,
    10156, 109269, 44634, 94703, 157784, 10337, 28549, 42656, 94057, 161322, 48619, 94296, 108365,
    222183, 108319, 382, 168458, 291514, 136612, 115705, 293987, 368886, 69945, 53972, 63705,
    28114, 108383, 158138, 266485, 177385, 199719, 68494, 12285, 115784, 279574, 195350, 29273,
    48957, 286163, 11265, 189226, 195812, 13532, 198640, 161548, 163929, 68620, 159082, 241222,
    95786, 103670, 84414, 262008, 331671, 85832, 358, 12304, 40533, 158086, 1774, 288037, 311097,
    64949, 299040, 220451, 136516, 260094, 200060, 3869, 127715, 261518, 165854, 71285, 151283,
    12909, 218218, 101342, 28916, 360404, 199850, 331620, 242172, 4081, 302332, 83214, 239865,
    40892, 273096, 338150, 50917, 218340, 178343, 46522, 153328, 268459, 35752, 98168, 56454,
    46576, 30314, 271568, 405725, 149325, 17412, 175990, 317618, 84022, 5134, 5188, 133489,
    394470, 295842, 305990, 182843, 154819, 264211, 168046, 99579, 302232, 427042, 293346, 207615,
    410455, 257601, 373803, 330106]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 1, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [8, 48117, 52558, 38775, 34383, 43606, 138, 111821, 301745, 34522, 27078, 107018, 10234, 35174,
    157784, 242108, 53394, 34641, 10128, 42569, 10156, 128484, 69746, 215, 46034, 34444, 34548,
    115419, 272228, 354, 44634, 26734, 470, 94119, 163748, 303753, 161322, 124456, 94296, 557,
    38876, 211444, 70167, 79471, 205614, 115503, 210871, 627, 640, 375997, 311416, 180193, 292405,
    199226, 27646, 27708, 176827, 109269, 115463, 186587, 100885, 37782, 101038, 49472, 247834,
    103034, 70531, 285474, 49117, 11714, 287372, 187502, 311069, 871, 177922, 94799, 136297,
    104213, 147156, 34904, 108775, 189226, 959, 293987, 72779, 101614, 44082, 123223, 284661,
    11265, 243580, 35063, 140313, 151028, 148690, 79904, 317051, 80167, 27671, 39274, 35852,
    35201, 150877, 2298, 150468, 38082, 30723, 61781, 10952, 44078, 44019, 1146, 158031, 115784,
    293885, 163786, 142828, 35041, 35951, 300359, 28664, 29273, 95410, 70725, 39866, 266485,
    80381, 176009, 127400, 3726, 222183, 3742, 29300, 195368, 13532, 228328, 368886, 50435,
    113012, 331620, 95786, 194082, 50554, 241000, 80346, 30716, 158236, 1848, 105275, 407609,
    13430, 243334, 189597, 369329, 103551, 127696, 272517, 337182, 177385, 189963, 405465, 29436,
    282398, 127070, 200895, 211062, 81768, 268124, 249513, 117956, 325017, 248905, 46756, 13661,
    376043, 200121, 67093, 343932, 163929, 185782, 335553, 2068, 404024, 247094, 261347, 198673,
    272464, 272485, 159105, 82123, 115031, 284714, 167101, 39751, 222055, 304255, 346177, 104745,
    64949, 105287, 218186, 130103, 54753, 414025, 36137, 303927, 206377, 71662, 169174, 115972,
    250257, 95740, 187076, 97534, 177250, 236500, 243984, 299435, 82968, 2853, 81382, 82186,
    151370, 198534, 243755, 338102, 14087, 14111, 1283, 70592, 64960, 64128, 228160, 165854,
    379414, 261527, 38230, 303991, 113053, 243731, 101175, 381618, 35603, 164492, 178962, 31172,
    84518, 327370, 15103, 378858, 124712, 50697, 97788, 268662, 83348, 299281, 170342, 16736,
    163215, 40936, 18010, 73562, 84765, 339711, 15363, 67253, 313090, 136856, 15388, 365519,
    209232, 197490, 288320, 315730, 346548, 132147, 108455, 85028, 268459, 56454, 313125, 164672,
    85797, 62386, 212683, 253990, 200609, 326375, 55470, 208289, 17539, 85401, 96074, 84111,
    294376, 73998, 111631, 47160, 159563, 137674, 305014, 131514, 126405, 143713, 261142, 28784,
    299373, 71285, 311544, 137052, 237099, 244237, 29888, 170754, 83059, 167410, 84495, 72295,
    84501, 405416, 150088, 130709, 137152, 217863, 53084, 291361, 40856, 84632, 131910, 140746,
    83454, 112798, 72442, 279634, 248230, 222990, 229077, 223002, 165991, 40970, 98004, 176164,
    140430, 194198, 68717, 117742, 16900, 288211, 118089, 252796, 181017, 132045, 200417, 132060,
    206643, 113271, 190182, 84851, 14534, 311457, 273198, 85719, 186943, 105702, 30166, 369575,
    83694, 4846, 312982, 136870, 218407, 151947, 344263, 41198, 30246, 140942, 209665, 31582,
    266816, 17256, 85145, 395579, 218136, 31686, 361438, 164396, 304951, 346289, 29178, 317618,
    186039, 424250, 190532, 250710, 212422, 341044, 229626, 149976, 39815, 18151, 164799, 313049,
    109977, 178801, 30500, 85447, 171126, 96085, 84166, 123469, 363980, 43313, 153038, 346822,
    50338, 350919, 355348, 140583, 165896, 2658, 211921, 84420, 82502, 179086, 365489, 273366,
    188461, 126107, 31231, 16629, 127319, 50767, 180974, 124750, 72466, 46959, 212056, 130838,
    147755, 110166, 130855, 290088, 143991, 170402, 270215, 309086, 285749, 197681, 341137,
    158798]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [178318, 334859, 144127, 30198, 316574, 132113, 151926, 144320, 85817, 293689, 170552, 229867,
    320678, 41234, 178398, 136902, 206817, 140996, 148709, 65733, 132698, 72662, 304999, 270981,
    98370, 103486, 350902, 159572, 284788, 41312, 295122, 218606, 290958, 362347, 144685, 327424,
    352104, 405774, 330294, 355437, 133058, 268805, 56518, 86245, 273999, 86296, 405685, 118479,
    237354, 65803, 237423, 427068, 408697, 118522, 426538, 150160, 427084, 267232, 145148, 320803,
    334987, 107591, 320485, 407679, 110456, 67636, 240821, 404158, 288601, 201859, 221654, 416830,
    413780, 357945, 56959, 295606, 237507, 244763, 254743, 288630, 57013, 271037, 313349, 6298,
    86821, 189378, 425473, 369476, 244856, 263029, 368385, 369720, 110497, 145537, 237658, 333789,
    133573, 413511, 305504, 114102, 427095, 237690, 19624, 312341, 213609, 313437, 87110, 195578,
    182455, 368642, 87183, 331999, 374470, 188710, 408770, 422074, 227075, 223951, 357551, 300013,
    124087, 87357, 394605, 334510, 344809, 218997, 209978, 331552, 62588, 202551, 221742, 365803,
    191298, 400433, 133979, 333945, 57731, 370783, 332236, 391460, 305942, 242551, 255152, 359807,
    374310, 20482, 188121, 186616, 357599, 224332, 420343, 219142, 74726, 380458, 286726, 332322,
    306069, 398826, 352575, 129232, 20881, 292659, 346887, 87967, 356980, 404293, 47401, 196915,
    358278, 253173, 374843, 402228, 327889, 403295, 258724, 119188, 415286, 306279, 119305,
    344943, 316368, 427118, 309831, 372022, 245369, 336088, 347883, 410163, 427121, 256819,
    360637, 381040, 245434, 397509, 390637, 346125, 119646, 253344, 416507, 321514, 21433, 256912,
    245504, 306430, 379114, 338742, 401360, 283572, 374932, 255230, 367087, 313818, 291882,
    386765, 328091, 44470, 328107, 166571, 68932, 291121, 332687, 338775, 326765, 33106, 264057,
    374344, 228669, 296722, 119916, 203054, 343541, 203062, 58911, 347124, 306629, 427138, 58970,
    257160, 154813, 296796, 281763, 183685, 326958, 356173, 75666, 165227, 89338, 51513, 120026,
    372962, 397072, 374988, 411495, 89438, 287340, 359454, 249990, 394783, 120212, 377694, 22561,
    427156, 192496, 377708, 306853, 398321, 106498, 387844, 219420, 406185, 129022, 235068,
    238014, 228735, 249122, 406771, 248099, 120591, 402891, 394963, 281225, 328593, 417958,
    391893, 22936, 22983, 184148, 128281, 238228, 238284, 420396, 90441, 405114, 336432, 99579,
    238315, 120862, 421385, 427171, 241674, 393949, 393208, 285191, 340277, 360942, 386545,
    422030, 380856, 289395, 425256, 412584, 342270, 286476, 203543, 360036, 291942, 220296, 59903,
    232071, 427197, 114605, 366308, 259660, 358772, 169068, 347635, 174178, 264639, 203666,
    361054, 9187, 51745, 232133, 339273, 215765, 90809, 102843, 393622, 365403, 99741, 234495,
    207615, 410455, 203813, 193045, 106614, 9442, 165358, 393590, 264826, 387221, 91083, 246225,
    312556, 393325, 156268, 400749, 165404, 203997, 246307, 326574, 60306, 377760, 396249, 246334,
    24088, 427205, 427223, 378254, 178733, 156355, 406557, 324457, 403610, 307678, 339498, 24200,
    115349, 180124, 33770, 421353, 361579, 165509, 60596, 427241, 372187, 314357, 316082, 371016,
    176994, 91574, 384247, 9854]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 285603, 166770, 43562, 34361, 38766, 66778, 10002, 160677, 37539, 103, 26637, 34511, 94232,
    69667, 239, 69361, 10049, 48449, 280295, 104179, 196411, 94286, 34467, 10272, 94261, 43719,
    10200, 48509, 112107, 169403, 26802, 64035, 45353, 222461, 43636, 226456, 104091, 260788,
    10419, 95247, 208122, 53473, 27411, 266407, 128735, 189474, 247970, 279884, 27431, 5309,
    289985, 220125, 303859, 233568, 27873, 70872, 208198, 266536, 39059, 70216, 66364, 12236,
    101009, 11489, 115762, 123258, 161329, 48925, 211534, 114880, 34614, 42781, 260945, 28114,
    270574, 49463, 69380, 266383, 70698, 293030, 142802, 105256, 71038, 195263, 114864, 208792,
    70684, 80232, 63705, 68531, 1195, 1662, 272403, 829, 321347, 235715, 35036, 142186, 151021,
    11286, 335507, 148978, 97353, 197459, 170135, 81812, 167277, 29608, 151283, 169193, 97573,
    71325, 270905, 14042, 82165, 82229, 208897, 218278, 83124, 170847, 84743, 229515, 103499,
    64777, 199232, 101557, 79951, 299084, 74276, 189559, 412986, 85601, 36102, 266895, 375434,
    96227, 116677, 127513, 81144, 346718, 125254, 208895, 2842, 116372, 12449, 236752, 341095,
    278071, 239682, 180907, 82512, 15127, 73385, 40888, 97890, 96914, 126189, 270181, 108428,
    73620, 107488, 166355, 282200, 30046, 49004, 170907, 211016, 56019, 82738, 365474, 149383,
    158200, 158394, 233644, 95332, 1465, 71051, 149928, 101132, 104783, 369135, 29389, 29411,
    101681, 308910, 189692, 288144, 36213, 348497, 222795, 354747, 293607, 247990, 36296, 151147,
    13047, 303145, 65308, 228206, 261225, 163624, 127836, 31123, 330190, 185941, 73272, 83092,
    151626, 170267, 97721, 190082, 362051, 279908, 273393, 15218, 362150, 39800, 212041, 40281,
    164629, 167477, 105525, 161580, 343433, 236871, 69244, 43189, 229528, 294831, 105619, 83611,
    130967, 72615, 291603, 212746, 249528, 31488, 144128, 236278, 3348, 152642, 3400, 241407,
    143546, 218427, 132303, 212618, 153360, 126373, 284927, 97190, 54741, 240516, 303081, 267200,
    362219, 111939, 355406, 126467, 212966, 273921, 86136, 262560, 198398, 373572, 212997, 319612,
    191018, 171689, 56844, 369283, 396452, 310959, 249033, 425133, 255098, 6483, 419922, 333806,
    274891, 159671, 74821, 214265, 420302, 248357, 164844, 300967, 74933, 318169, 352687, 402092,
    364563, 119467, 256782, 315886, 275148, 256808, 358385, 420439, 421131, 336108, 67847, 88553,
    258826, 7566, 165062, 283494, 58505, 245535, 21726, 378305, 41784, 210180, 7814, 328077,
    214866, 264211, 22282, 76060, 198018, 120453, 44994, 387862, 283946, 47589, 238189, 245948,
    353241, 203467, 8921, 221800, 318619, 210347, 260413, 156544, 276780, 204389]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [93888, 34351, 45157, 114814, 26685, 27097, 63075, 63108, 42943, 37561, 42842, 301585, 27257,
    127347, 293808, 48519, 34794, 69916, 107090, 377, 222027, 27052, 26923, 199190, 271366,
    272324, 28186, 94629, 53451, 768, 70044, 268223, 61740, 351616, 40560, 222588, 116669, 54310,
    187427, 35704, 279656, 229275, 35414, 1497, 44686, 70800, 115874, 196114, 43758, 11075,
    221081, 112207, 27538, 330148, 36093, 382673, 292425, 200866, 372480, 128641, 169902, 330272,
    13801, 243644, 14852, 248892, 2879, 151349, 54421, 164133, 74362, 168936, 360468, 168621,
    153181, 165868, 16731, 112489, 193785, 272947, 357453, 371976, 176232, 363082, 124256, 330582,
    23791]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [102998, 26603, 9971, 114814, 298910, 45157, 66879, 27097, 42943, 27257, 346, 220097, 69811,
    100677, 94430, 10471, 48239, 400, 293777, 222027, 96128, 34794, 10718, 312809, 27052, 26923,
    268030, 43624, 69916, 27290, 49251, 308864, 27538, 95104, 95631, 205882, 354405, 71268, 14852,
    187427, 178060, 54421, 35704, 187165, 78986, 331591, 268222, 49572, 44035, 1497, 196114,
    42978, 44118, 116669, 372480, 229435, 344109, 284695, 96431, 81351, 151349, 55665, 222396,
    256065, 290205, 16978, 53134, 159383, 127679, 248255, 32137, 176234, 177653, 7327, 418820,
    375358, 377398, 336646, 23791, 311552]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [34351, 52531, 102998, 45157, 63075, 63066, 150264, 37561, 63108, 100705, 42943, 27052, 100677,
    127347, 78824, 42842, 180166, 69889, 293808, 94358, 48519, 10718, 271366, 26923, 27290,
    107090, 53451, 235411, 164133, 459, 95311, 79682, 28186, 112207, 40560, 176861, 2879, 338150,
    768, 266418, 229275, 35414, 107063, 196114, 43758, 61740, 108383, 260886, 351616, 115705,
    330148, 268481, 101278, 178822, 54310, 223233, 248892, 255633, 55665, 38295, 74362, 360468,
    268648, 83190, 112489, 65514, 31359, 178341, 193785, 5057, 17670, 415666, 176232, 87890,
    363051, 154532, 363082, 336646]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [102998, 78806, 27257, 180166, 64519, 48519, 78824, 100677, 94358, 48239, 10695, 10471, 94008,
    293808, 107090, 104335, 69889, 34794, 293777, 235411, 199190, 43624, 27290, 299100, 147107,
    95631, 891, 459, 10673, 331591, 79682, 40533, 44035, 28186, 35133, 158301, 260886, 205874,
    116669, 13586, 176861, 223183, 71268, 54421, 35704, 270017, 338150, 189862, 209315, 268222,
    45218, 107063, 11693, 1497, 210945, 193878, 61740, 108383, 376029, 115705, 30767, 44118,
    268481, 112618, 344109, 13836, 81351, 255633, 44835, 111911, 268648, 112489, 102186, 131973,
    31300, 16978, 53134, 206020, 149262, 188519, 178341, 261683, 17224, 127679, 17670, 31933,
    274041, 274078, 86429, 368379, 400684, 394470, 197956, 416052, 341667, 58043, 21913, 124256,
    397712, 401487, 377398, 155570, 330582, 405192]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 66879, 298910, 9971, 34353, 43562, 10002, 66778, 38766, 160677, 103, 26637, 37539, 34511,
    69667, 217463, 239, 280295, 100677, 27150, 38897, 10049, 27257, 34794, 196411, 78986, 94286,
    10272, 27089, 10200, 43719, 34467, 48239, 459, 27290, 104335, 94008, 69361, 346, 70216, 400,
    10471, 26802, 198494, 147107, 69916, 94358, 94261, 303760, 35812, 112107, 10419, 169457,
    189455, 222027, 45944, 27411, 220358, 802, 247974, 199190, 34614, 221959, 96128, 35293, 891,
    27538, 291479, 233576, 10673, 95247, 169543, 211534, 266536, 49463, 64035, 42849, 79528,
    95631, 115762, 129777, 195263, 412986, 114864, 94456, 27873, 64777, 270574, 69388, 43624,
    10718, 28186, 48925, 5309, 42790, 299100, 49120, 148978, 78824, 79682, 70698, 268222, 49572,
    44035, 210945, 193878, 68531, 1662, 205882, 96227, 170135, 127513, 208895, 97573, 178060,
    235715, 83124, 331591, 266383, 53943, 103290, 28489, 70684, 45218, 158200, 1366, 260945,
    95104, 168458, 161329, 151021, 208198, 189559, 115705, 1870, 82815, 140199, 44118, 266895,
    378819, 190001, 372480, 354405, 197587, 284695, 14852, 108919, 187427, 44843, 82229, 12449,
    136795, 35704, 102033, 229515, 166355, 49004, 211016, 212746, 249528, 149262, 188519, 144100,
    82738, 153360, 126373, 152970, 159550, 201462, 240516, 35036, 11693, 1497, 39522, 279574,
    35133, 79947, 198152, 63705, 299084, 142802, 80429, 1465, 149928, 105321, 85601, 112618,
    109501, 181238, 101681, 116677, 189692, 288144, 189575, 130158, 229435, 81812, 111410, 344109,
    13836, 261557, 294442, 247990, 303143, 291549, 208897, 116372, 228206, 261225, 130564, 127836,
    322743, 31127, 330190, 73272, 83092, 278071, 217843, 151626, 299534, 170267, 178987, 195415,
    65051, 40888, 97890, 39800, 311164, 131973, 259274, 69244, 286263, 49837, 30046, 105619,
    16978, 53134, 312196, 206020, 72615, 31488, 132096, 63411, 31525, 144128, 261683, 143546,
    218427, 144209, 212618, 17224, 85052, 137603, 248021, 140551, 127679, 44341, 97190, 149383,
    241446, 31929, 362219, 367417, 390391, 254364, 408713, 310941, 365622, 425107, 368379, 372463,
    213360, 255098, 56943, 378976, 258617, 6583, 419922, 118764, 207195, 352483, 267768, 6838,
    38623, 327796, 315886, 358385, 336108, 88553, 258826, 231385, 58505, 21735, 315388, 41784,
    76113, 334783, 76146, 44994, 227449, 411537, 108652, 336430, 184188, 155570, 8699, 210261,
    120925, 194932, 60066, 215786, 260413, 373226]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [102998, 26603, 48449, 266331, 180166, 43636, 312809, 10030, 49251, 179221, 169403, 48509,
    268030, 112266, 45353, 61726, 341060, 94232, 42708, 142186, 123258, 42978, 101751, 29608,
    54421, 226456, 281605, 108367, 158394, 95334, 11489, 158301, 258391, 308910, 258446, 364397,
    125255, 71325, 270905, 13047, 151349, 222396, 17835, 338150, 273410, 170847, 108428, 161580,
    5440, 291603, 62351, 131099, 123909, 270826, 335688, 303081, 248255, 32137, 333806, 241552,
    256808, 418820, 360640, 406496, 120453, 204349, 38707]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [52536, 26603, 266331, 94182, 10030, 94232, 43677, 123062, 49251, 179221, 268030, 271373, 94625,
    112266, 199663, 266421, 61726, 38130, 42978, 72795, 158301, 54421, 260718, 26854, 267, 272089,
    272040, 158394, 80585, 95194, 123258, 188386, 128547, 258391, 308908, 284801, 364397, 101751,
    176873, 185867, 222396, 143756, 17835, 233895, 338150, 273410, 170847, 317781, 205972, 301954,
    62351, 84964, 131099, 123909, 248255, 262420, 98453, 126477, 333806, 62667, 360640, 406496,
    392348, 425268, 420419, 204349, 38707]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [102998, 48449, 43677, 180166, 49251, 312809, 104179, 94232, 78806, 169403, 69889, 208792,
    341060, 94057, 40533, 12236, 123258, 158301, 38130, 140908, 226456, 26854, 158394, 95334,
    142186, 61740, 105256, 128547, 308910, 140074, 286953, 29608, 294222, 185867, 13047, 14042,
    222396, 338150, 273410, 189862, 317781, 205972, 161580, 170907, 301954, 131099, 123909, 30483,
    335688, 248255, 400684, 365719, 333806, 67847, 7515, 120453, 245948, 425268, 23777]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 52536, 48164, 43677, 123062, 49251, 312809, 94430, 310425, 61583, 302480, 179221, 271373,
    199663, 266421, 271407, 115404, 94057, 40533, 48908, 169598, 38130, 29321, 140908, 226456,
    26854, 267, 68494, 61740, 267664, 258391, 290804, 308908, 195666, 101753, 338150, 273410,
    189862, 317781, 205972, 301954, 84964, 131099, 43276, 209315, 123909, 20244, 166546, 425268,
    420419, 189085, 333252, 38707]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [102998, 285603, 66778, 10002, 38766, 26627, 280295, 78806, 196411, 10200, 78824, 150264, 61592,
    161299, 10272, 180166, 64519, 69889, 100677, 44556, 459, 49245, 94070, 199413, 226456, 42579,
    27290, 322419, 48519, 10419, 10695, 37848, 52773, 260788, 277822, 27411, 11757, 311044,
    211456, 34614, 95309, 1366, 189474, 317547, 220125, 157950, 315971, 168458, 279574, 101009,
    158301, 289985, 107090, 112140, 128735, 195350, 28186, 5309, 270574, 37893, 331591, 272309,
    68494, 1453, 105256, 63625, 136346, 115705, 80276, 11905, 195808, 28489, 158202, 163797,
    28369, 210945, 61740, 299084, 211479, 114864, 199689, 208792, 64777, 12304, 70872, 80360,
    142186, 293030, 198152, 209470, 151283, 201004, 71325, 229475, 40533, 46240, 130380, 13586,
    222795, 158461, 344109, 2749, 97573, 112702, 52836, 178842, 112357, 82229, 53943, 288037,
    71038, 200796, 348722, 140074, 3869, 158974, 176861, 167273, 364390, 300329, 193553, 13716,
    303938, 354747, 331658, 300412, 54326, 341060, 280121, 39995, 50516, 14042, 208911, 151223,
    163624, 322569, 338150, 270181, 241269, 193754, 201393, 79682, 268236, 107063, 11693, 95334,
    101557, 136612, 108383, 260886, 71051, 36049, 104783, 181238, 101681, 46281, 269661, 62180,
    254906, 196058, 223155, 46801, 293607, 199850, 408605, 255633, 28963, 170741, 286673, 127842,
    341095, 83124, 83159, 82512, 277990, 319466, 73385, 40892, 346056, 312689, 84735, 39800,
    189862, 107488, 161580, 286263, 49004, 15458, 3272, 249528, 31488, 178341, 143505, 83788,
    365474, 178368, 171063, 211178, 212437, 304629, 5057, 241428, 141086, 100980, 161499, 70684,
    64878, 80398, 44791, 269946, 101132, 268481, 270770, 189692, 114932, 308928, 50011, 68685,
    15005, 117485, 236752, 330190, 261908, 322599, 83092, 222883, 195848, 299530, 277970, 187790,
    180907, 268648, 97757, 143931, 188343, 273393, 112489, 180977, 362150, 372537, 40289, 164629,
    167477, 68696, 250476, 236871, 69244, 83611, 130967, 72615, 200469, 188515, 171190, 4708,
    280526, 137454, 83660, 218340, 17095, 45564, 152642, 206676, 143546, 218427, 132303, 14561,
    259721, 178170, 15826, 109895, 233803, 230000, 293531, 206094, 46648, 226960, 208953, 132664,
    228425, 294991, 85832, 46672, 152970, 74048, 17670, 17681, 17742, 338209, 31933, 340099, 5175,
    36862, 161642, 166469, 340540, 212997, 98601, 86346, 56676, 319612, 362552, 18696, 335818,
    362580, 293080, 148068, 310959, 400684, 410911, 213360, 86647, 300899, 427252, 249077, 402015,
    108510, 106125, 213470, 394470, 230515, 385206, 413137, 57230, 213701, 65928, 202304, 206995,
    133728, 87336, 118711, 202443, 354857, 323209, 323421, 278275, 390877, 357288, 327792, 74780,
    405885, 372769, 197956, 312427, 296360, 74933, 341667, 402092, 75160, 58043, 364563, 58059,
    327927, 224736, 301048, 408134, 427266, 176347, 336108, 67847, 335307, 422213, 352835, 365959,
    7566, 7838, 21913, 376557, 360004, 328131, 58797, 389518, 360689, 389308, 411929, 296780,
    356144, 416573, 357027, 392100, 192390, 199048, 407292, 59197, 420734, 8288, 426848, 351252,
    406158, 421983, 299739, 166197, 349425, 8520, 283946, 307057, 336402, 176483, 238291, 245948,
    293346, 348119, 336488, 69145, 8921, 194949, 232047, 336646, 376825, 370195, 232150, 330582,
    350608, 260413, 187379, 368046, 423795, 60299, 179827, 186850, 187977, 232355, 414988, 385814,
    400219, 121512, 156544, 24413, 297772, 359499, 193308]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [52531, 45157, 37526, 63066, 166770, 63075, 43562, 100652, 37539, 34511, 160677, 10049, 94286,
    26923, 114, 104179, 48449, 26802, 94358, 115403, 42842, 127347, 70010, 266356, 53451, 266418,
    293808, 235668, 11001, 12236, 94548, 69799, 45353, 34934, 208122, 70216, 28114, 49463, 233568,
    335507, 169403, 27873, 70525, 151011, 1465, 1804, 49415, 150546, 163729, 161329, 74276,
    266536, 101105, 103616, 12449, 29755, 164133, 70698, 35036, 261042, 1774, 63282, 95247,
    196114, 123258, 158415, 208198, 11286, 128548, 235411, 85601, 170135, 101278, 71618, 71632,
    211093, 248892, 117444, 261225, 96491, 17900, 16731, 194225, 193785, 271591, 171078, 83963,
    66364, 229275, 53827, 45246, 39389, 193467, 1195, 269907, 189559, 149928, 378819, 116677,
    54310, 81973, 125254, 208895, 169193, 29687, 291342, 112065, 303145, 163608, 38295, 43168,
    65050, 84743, 43189, 294831, 291603, 212746, 236892, 170462, 31525, 144128, 3348, 149325,
    140980, 330354, 140539, 337919, 373572, 425133, 255098, 6198, 376254, 86815, 32137, 335951,
    419922, 333806, 402800, 355682, 202502, 427280, 293158, 427302, 363082, 343171, 264171,
    214866, 264211, 154984, 352965, 275981, 243024, 194932, 221800, 195042, 297501, 340306,
    307616, 42000, 276776]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [21, 103, 166768, 37539, 34511, 48449, 69667, 69361, 201, 94286, 160677, 10049, 126940, 94358,
    10121, 94261, 94008, 114, 34934, 10735, 69799, 104335, 26802, 125557, 38897, 94057, 94770,
    1662, 26854, 45875, 205642, 335507, 94548, 208122, 10673, 1130, 115762, 208198, 165978,
    150546, 360399, 199190, 64035, 70216, 79213, 327112, 268222, 124542, 235411, 49463, 233576,
    205649, 112161, 163729, 150355, 42781, 27873, 11489, 48925, 891, 104091, 43677, 66364, 315700,
    161329, 1465, 39637, 376029, 11286, 287450, 12449, 107787, 266383, 70698, 45218, 1539, 44035,
    12236, 63282, 95247, 79947, 151011, 1195, 74276, 1804, 109405, 30767, 44118, 170135, 116677,
    190001, 2531, 354413, 223183, 29608, 344051, 294222, 13047, 44843, 65308, 235715, 325291,
    97890, 108428, 166355, 30046, 53134, 211016, 331418, 103290, 35036, 63265, 95631, 80234,
    35133, 193878, 142802, 80444, 149928, 308926, 148978, 378819, 96227, 12669, 288144, 206298,
    346718, 101753, 220145, 163118, 125254, 208895, 197477, 128786, 291342, 13080, 81351, 303143,
    116372, 228206, 261225, 125847, 43168, 65051, 102186, 40281, 162249, 205972, 229515, 343433,
    294831, 291603, 212746, 194225, 236892, 255830, 105108, 144128, 236278, 3348, 266810, 140908,
    56019, 144209, 209315, 171207, 405725, 271591, 171078, 132570, 140539, 126373, 127679, 159550,
    97190, 282612, 303081, 274041, 425133, 255098, 56916, 323059, 335951, 6583, 419922, 333806,
    138037, 256459, 224001, 355682, 427302, 315886, 275148, 88553, 32836, 75620, 41784, 7814,
    166546, 187274, 356057, 323914, 183603, 224898, 257142, 343171, 192296, 264171, 214866,
    264211, 22282, 154984, 245743, 415512, 410268, 425563, 238189, 155570, 194932, 318619, 232054,
    393976, 203963, 166660, 184829, 342493, 42000, 216168, 399278, 160130]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [93888, 21, 63066, 37526, 166768, 63075, 100652, 157741, 34463, 94286, 38934, 34531, 104055,
    94057, 69945, 48449, 42842, 70010, 199453, 37745, 94703, 10121, 79001, 382, 150355, 64546,
    63265, 266536, 208114, 66364, 1774, 48619, 124542, 49414, 101105, 10324, 35188, 1130, 158898,
    109405, 73597, 17412, 35414, 11123, 12236, 158086, 95230, 61721, 151002, 151011, 1195, 376029,
    220451, 71618, 193683, 103616, 222827, 2722, 248892, 13080, 101423, 117444, 201128, 97593,
    29755, 164133, 108428, 266810, 209315, 271568, 171078, 206792, 43677, 35036, 53827, 70525,
    1814, 27522, 123258, 1676, 269907, 48957, 44770, 196417, 149928, 288145, 272719, 220145,
    12909, 344051, 294222, 209083, 241222, 303143, 166333, 43066, 228206, 65322, 316156, 125847,
    50917, 31525, 35752, 229969, 226957, 405725, 175990, 140980, 85329, 55448, 140539, 38508,
    50290, 282612, 51241, 5188, 68807, 86815, 145381, 333806, 295842, 360584, 166546, 192249,
    343171, 214866, 264211, 22294, 155044, 391809, 292719, 51688, 326803, 168076, 257601, 216045,
    24168, 340393, 156621]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [21, 52531, 166768, 37539, 34511, 100652, 233536, 100705, 208654, 160677, 94249, 34463, 94286,
    38934, 26922, 48449, 94358, 266356, 10121, 37598, 10735, 26802, 69945, 26854, 94057, 125557,
    139305, 115403, 70010, 126940, 45875, 327112, 10324, 208114, 94703, 10673, 1539, 291477,
    104335, 70216, 27873, 63265, 169598, 205642, 124542, 70483, 205649, 335507, 94548, 34597,
    150359, 35188, 268465, 48619, 36028, 70336, 49414, 233576, 360399, 107787, 66880, 271373,
    268222, 35867, 1130, 158086, 95247, 161329, 891, 163729, 43677, 70698, 45218, 1774, 1814,
    188386, 269907, 208198, 39637, 109405, 220451, 223183, 248892, 30882, 13084, 303143, 44843,
    117444, 201128, 50917, 40281, 105108, 266810, 209315, 294650, 331418, 97213, 266383, 95631,
    193878, 123258, 1676, 80444, 1465, 149928, 378819, 80643, 2531, 206298, 354413, 178086, 71618,
    197621, 189187, 220145, 103616, 344051, 294222, 288175, 209083, 197477, 81351, 84393, 101423,
    228206, 97593, 338114, 125847, 195415, 43168, 84695, 96914, 72454, 162249, 205972, 166355,
    53134, 211016, 212746, 84964, 31525, 255830, 171207, 229969, 175990, 55448, 206792, 50290,
    282612, 5188, 255098, 6149, 6198, 335951, 419922, 256459, 332050, 330822, 202427, 166546,
    187274, 323912, 192249, 343171, 264171, 154984, 245743, 410268, 155044, 425563, 326153,
    326803, 155570, 8699, 173928, 203505, 427324, 216045, 184829, 24168, 184841, 333229, 160130]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 66879, 9971, 34353, 66778, 10002, 160677, 48164, 37539, 26627, 34511, 78806, 196411,
    280293, 10200, 217461, 61592, 38897, 10049, 38934, 10121, 208654, 126940, 459, 94358, 44556,
    78824, 26970, 94261, 10186, 94057, 45789, 43677, 104335, 139305, 94008, 34934, 226456, 267,
    70216, 147107, 10735, 26802, 45875, 61583, 94770, 45944, 48519, 335494, 94548, 10324, 94921,
    259174, 302480, 220356, 311568, 291477, 335507, 199190, 94104, 35812, 270574, 891, 233576,
    205649, 360399, 163729, 79213, 10673, 331591, 1539, 136346, 103203, 26854, 1366, 114864,
    195808, 138723, 27873, 271373, 158255, 188386, 63625, 205642, 64035, 42849, 266383, 28186,
    161329, 267664, 208198, 317547, 79682, 68494, 35188, 40533, 1130, 300570, 46701, 210945,
    193878, 169598, 80444, 38130, 82815, 303143, 272309, 103290, 95247, 142186, 52895, 229060,
    39548, 136612, 36028, 5309, 1465, 49120, 12716, 140074, 344109, 30882, 39995, 44843, 127546,
    143505, 331418, 43624, 53972, 12285, 70698, 268222, 45218, 11693, 168458, 279574, 95631,
    12003, 35133, 101009, 142802, 95509, 105256, 189559, 149928, 220451, 30767, 44118, 101132,
    378819, 199808, 236747, 181238, 101681, 2531, 3869, 206298, 372480, 229435, 354413, 222795,
    197597, 223183, 101753, 64858, 46840, 255633, 129171, 14042, 325273, 290145, 261225, 65051,
    338150, 226685, 229515, 166355, 137423, 15458, 367300, 249528, 144100, 105108, 140908, 209315,
    178368, 218452, 47076, 304629, 159550, 17656, 53943, 268236, 158202, 44686, 43921, 205882,
    308926, 97376, 12669, 270770, 294167, 176861, 178086, 196058, 223554, 253904, 354747, 176873,
    151283, 12909, 344051, 288175, 249714, 321405, 209083, 14852, 270789, 185867, 280121, 197477,
    81351, 291549, 116372, 228206, 325291, 258473, 125847, 195415, 43168, 125270, 222944, 40281,
    189862, 16789, 162249, 131973, 205972, 236706, 316714, 56387, 67038, 343433, 286263, 36535,
    31300, 16955, 212575, 310496, 55150, 53134, 206020, 309109, 31488, 84903, 5527, 132096,
    301954, 63411, 218340, 84964, 178341, 31525, 255830, 3323, 144185, 241407, 262147, 83750,
    144209, 43276, 171207, 178170, 109895, 117142, 273559, 45569, 132570, 63789, 46648, 237207,
    206792, 199961, 317733, 131358, 137603, 56213, 294991, 304361, 152970, 147882, 38545, 241428,
    282612, 31933, 16290, 295317, 144842, 274041, 301686, 362552, 335818, 425107, 213360, 425133,
    335951, 317980, 213541, 383671, 413137, 6583, 419922, 47304, 256459, 206995, 224001, 118764,
    395177, 207195, 182727, 404286, 358175, 38623, 315886, 420699, 275148, 180057, 275152, 336108,
    67847, 7515, 345100, 378472, 88600, 21735, 183499, 328044, 166546, 187274, 323912, 224898,
    418349, 229184, 51477, 411537, 155409, 108652, 326157, 336402, 399148, 155570, 8699, 8814,
    173928, 155618, 425268, 342186, 76834, 203505, 203559, 232054, 427324, 90759, 370195, 232150,
    425184, 289591, 23777, 189061, 203871, 393976, 179294, 232243, 225405, 184829, 184841, 400219,
    99855, 396514, 216168, 399278]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [285603, 43554, 166768, 38766, 103, 34467, 94286, 69667, 150264, 239, 180166, 69889, 43715,
    27411, 10272, 10471, 10419, 189455, 1662, 48239, 199413, 115762, 27984, 49307, 260945, 151011,
    211479, 37893, 69380, 82229, 104091, 64777, 128735, 299084, 48925, 189474, 208703, 112161,
    103299, 140199, 116677, 208895, 71325, 235715, 40892, 39800, 125964, 85052, 211178, 70684,
    39389, 95104, 101557, 61740, 49463, 170135, 189692, 288144, 13586, 284695, 300412, 293607,
    97573, 12449, 97890, 372537, 164629, 317781, 107488, 30046, 312196, 144128, 143546, 62425,
    200638, 140539, 126373, 97190, 240516, 191018, 365622, 372463, 213701, 330822, 88553, 315388,
    41784, 7814, 328131, 398912, 356057, 238189, 215786, 330582, 260413, 203963, 60299, 42000]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [52536, 298910, 66, 43554, 34794, 38766, 34467, 94286, 103, 26836, 69667, 187, 169457, 10471,
    26922, 10419, 189455, 115404, 123062, 48239, 260945, 802, 310425, 239, 43715, 49307, 1663,
    208703, 37893, 199663, 27984, 94458, 266421, 10718, 64777, 28252, 48925, 49463, 69388, 29321,
    140199, 13836, 208895, 85052, 46595, 126373, 103488, 70684, 35861, 49572, 39389, 95104, 48908,
    299084, 151011, 1676, 35293, 105321, 148978, 290804, 112618, 308908, 198499, 189692, 229403,
    130158, 39800, 317781, 164288, 312196, 130990, 144128, 143546, 82738, 46612, 62425, 211178,
    200638, 31813, 123909, 311673, 240516, 254364, 365622, 258617, 418730, 425280, 20244, 103917,
    398912, 356057, 8664, 420419, 60066, 259501, 189085, 203963, 42000]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [285603, 166768, 100652, 233536, 34463, 187, 43715, 150264, 189260, 260806, 27411, 39513,
    115389, 10419, 277822, 26922, 104091, 107824, 180208, 79837, 201128, 61690, 39637, 211479,
    208703, 109405, 48239, 199413, 64777, 35882, 158415, 189474, 252774, 303936, 117430, 281681,
    39800, 193754, 130892, 175990, 211178, 50290, 49245, 70674, 35861, 39133, 310438, 158118,
    61740, 268465, 299084, 150977, 103391, 268481, 229403, 46281, 96305, 221502, 72884, 300412,
    103616, 151180, 304462, 40892, 351913, 222936, 84735, 372537, 164629, 68696, 107488, 312196,
    151844, 294867, 143546, 229814, 191018, 148029, 365622, 133328, 6149, 249077, 394470, 283102,
    213701, 330822, 248625, 191975, 317174, 422213, 328131, 398912, 328669, 376817, 189085,
    260424, 343904, 330636, 232355]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [52536, 285603, 66, 166768, 201, 187, 10471, 169457, 150264, 64483, 161223, 189260, 27870,
    260806, 48239, 26922, 107038, 199413, 37743, 94458, 107824, 308884, 39513, 48805, 104091,
    43715, 49307, 61690, 124525, 1663, 280340, 208703, 312823, 266421, 28252, 39637, 63210, 79837,
    140199, 290804, 281681, 222936, 211176, 95467, 35882, 39133, 49572, 268241, 39389, 95104,
    71089, 48908, 299084, 150977, 1676, 150764, 103391, 280362, 115846, 243528, 268481, 229403,
    271494, 252774, 71215, 221502, 169600, 38287, 117430, 304462, 164288, 312196, 229814, 361639,
    62425, 200638, 211038, 303086, 365622, 57028, 327691, 259860, 420419, 289494, 260424, 343904,
    203963, 204262]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9949]
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 1, -2) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c44c0 : List Nat :=
  [8, 21, 166768, 48117, 52558, 111821, 78862, 10121, 10128, 157817, 10200, 150264, 26922, 196411,
    161246, 293771, 280293, 38897, 115389, 94296, 49245, 38934, 94057, 69945, 26734, 199413,
    44634, 10324, 226456, 470, 38882, 211456, 327112, 180208, 279859, 37743, 260761, 45875,
    331591, 39219, 79452, 10673, 43882, 94770, 100868, 286071, 109405, 268073, 150509, 195808,
    247826, 11797, 11845, 39029, 220356, 61627, 63625, 136346, 211512, 317547, 79904, 124542,
    49414, 112033, 107824, 330911, 334896, 37790, 94548, 115892, 208781, 42656, 199689, 11905,
    288029, 35188, 266862, 1366, 63265, 195350, 80360, 44110, 69443, 291514, 70501, 199769, 64878,
    269628, 1539, 310438, 1814, 1195, 5309, 54020, 44791, 35867, 168458, 1130, 1453, 80444,
    176009, 279574, 1611, 70531, 198152, 266485, 53943, 35414, 61781, 1204, 294027, 205882, 79682,
    95467, 189597, 200796, 29342, 266688, 112599, 270770, 127070, 81086, 211062, 140074, 13563,
    354413, 344109, 308946, 12909, 223230, 294222, 54159, 82955, 151370, 112357, 228206, 229475,
    167091, 39751, 97593, 270760, 226823, 82993, 100980, 380106, 101132, 177385, 375425, 198640,
    64822, 228328, 286902, 236747, 101681, 268513, 2531, 3869, 38007, 206298, 29530, 292303,
    81204, 200121, 272728, 101753, 71285, 261163, 81969, 179435, 249714, 81987, 113053, 39995,
    299447, 82123, 13080, 272770, 129171, 371538, 325273, 201669, 101816, 321372, 261369, 210988,
    194096, 1676, 3742, 220451, 66431, 44118, 12608, 268481, 112580, 337182, 61825, 80643, 200056,
    209035, 189668, 112935, 270877, 3853, 36137, 80747, 178086, 81846, 221488, 354747, 72884,
    46163, 30882, 61893, 196453, 272466, 109698, 206505, 303143, 14042, 65308, 291554, 103670,
    178842, 117430, 195859, 201128, 115988, 71927, 304773, 65066, 56346, 338150, 198617, 82608,
    304795, 189860, 130838, 383535, 161576, 4408, 309086, 255336, 31286, 190171, 15390, 118089,
    74548, 132060, 206643, 267083, 84903, 151811, 17060, 220836, 17137, 200557, 331669, 200560,
    300552, 140942, 364965, 281631, 271568, 273559, 346289, 166437, 85289, 85329, 309246, 211176,
    50290, 85832, 85403, 85846, 152989, 98362, 171126, 30542, 17656, 348132, 201500, 17681,
    295087, 241428, 340099, 68807, 45602, 158884, 357491, 260834, 196058, 198362, 52836, 4089,
    258473, 125847, 195415, 143946, 188343, 109847, 65433, 40892, 273096, 44272, 250659, 262069,
    40921, 138812, 73543, 50917, 73562, 367365, 98006, 326645, 147747, 68696, 67038, 255763,
    40333, 36555, 339711, 317702, 50187, 273162, 288211, 359356, 126014, 113271, 200469, 315730,
    105652, 45539, 194270, 201329, 233776, 40352, 96947, 45564, 181081, 152642, 143526, 334343,
    55999, 351098, 209315, 98168, 313125, 14561, 270612, 259721, 229991, 62386, 294650, 226957,
    405725, 85262, 273572, 175990, 190288, 164730, 205770, 218478, 331418, 55448, 206792, 327339,
    236968, 132664, 162378, 84111, 117275, 17593, 200667, 17699, 153038, 5642, 282612, 347856,
    31933, 178224, 97213, 124812, 237029, 199808, 299388, 96825, 126165, 346056, 72450, 124750,
    222990, 118062, 169271, 56375, 159320, 250453, 130855, 107513, 137382, 139487, 112828, 197681,
    63377, 31435, 190182, 372520, 113353, 212579, 280526, 178343, 105108, 105724, 190239, 335652,
    290209, 55264, 62378, 319348, 109895, 262385, 152926, 63789, 190532, 200617, 51149, 250710,
    176969, 62467, 304629, 31787, 229626, 302674, 109977, 218480, 17634, 38545, 170601, 103486,
    233989, 213011, 197803, 190918, 325828, 394253, 213130, 327498, 322909, 133146, 253810,
    315807]
private theorem eq44c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, -2) (1, 1, 0)
  c44c0 = m44c0 := by decide +kernel
private noncomputable def c44c450 : List Nat :=
  [362538, 337455, 18757, 408697, 118522, 274139, 392587, 191063, 133277, 209731, 415930, 107591,
    320487, 110456, 106001, 375865, 244625, 427337, 427354, 290382, 113908, 401045, 427375,
    201859, 416830, 417050, 369640, 424002, 106093, 365704, 365718, 425129, 133370, 427379, 6149,
    6160, 19126, 427254, 376237, 341547, 188663, 399668, 404182, 108510, 114002, 323149, 32135,
    19253, 425473, 394470, 19284, 369476, 177594, 114046, 213525, 110497, 213541, 237650, 283102,
    6460, 87027, 234184, 133573, 413511, 305504, 425244, 253069, 427404, 253848, 421066, 317368,
    271708, 182444, 171858, 370765, 287846, 274459, 425690, 309573, 124039, 319712, 332050,
    206995, 330822, 20013, 118711, 401133, 124087, 207093, 330921, 327683, 218985, 344828, 404259,
    254763, 230736, 202617, 263364, 237832, 66641, 329729, 148367, 182695, 146172, 408835, 182727,
    404286, 332218, 191375, 191391, 230817, 191430, 210057, 191450, 335110, 214053, 256615,
    421946, 242551, 267768, 38623, 114258, 271118, 325915, 134033, 385245, 251561, 146274, 382769,
    141413, 254129, 191689, 352645, 293562, 384572, 406470, 323665, 214335, 341744, 411389,
    154063, 358307, 397623, 346308, 427412, 75188, 256740, 318223, 162556, 374867, 365363, 327927,
    166527, 224736, 344962, 191846, 318262, 154244, 344011, 245338, 245354, 372030, 286093,
    325362, 408134, 338600, 21129, 275160, 119609, 409546, 346102, 172579, 408930, 416084, 395897,
    367284, 275204, 253344, 369312, 346661, 365959, 88630, 58392, 414784, 44439, 332571, 21550,
    357392, 231446, 306430, 358462, 270306, 252037, 390009, 283587, 361288, 21735, 202857, 252109,
    385617, 336233, 328107, 376557, 291123, 338784, 192156, 235824, 338820, 347074, 416116,
    381077, 214614, 348375, 427436, 22085, 224898, 203001, 427452, 166602, 203016, 323959, 395330,
    58850, 418349, 374344, 427458, 348021, 361766, 228675, 154778, 368770, 192249, 257160, 264111,
    343171, 421147, 75722, 173211, 214895, 154984, 275719, 260341, 383990, 287340, 197014, 120147,
    215008, 332799, 215029, 279444, 313904, 59197, 33372, 340232, 363171, 8104, 427476, 155044,
    302804, 364030, 225134, 366041, 352915, 425563, 427488, 8284, 22609, 8288, 342017, 369945,
    414429, 215470, 186556, 316637, 380799, 347435, 347440, 90366, 76552, 90402, 370947, 417979,
    99579, 238336, 328669, 173915, 8798, 173928, 69145, 343738, 76834, 410383, 321045, 155831,
    203505, 416652, 59832, 192922, 232054, 59872, 361002, 264608, 163540, 426676, 375364, 9101,
    174178, 328761, 291982, 107696, 328779, 23762, 60137, 349580, 207615, 350608, 360132, 106614,
    189061, 260424, 349675, 355097, 328928, 156268, 386353, 204045, 276577, 216045, 324422,
    307534, 399216, 24088, 24168, 324457, 246380, 232411, 387496, 229204, 156494, 9601, 399264,
    179857, 193288, 397287, 414586, 204262, 24345, 427511, 121631, 307765, 359470, 370329, 395456,
    347786, 392453, 385292, 359486, 60709, 265134]
private theorem eq44c450 : m44c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, -2) (1, 1,
  0) c44c450 = m44 := by decide +kernel
private theorem eq44 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, -2) (1, 1, 0)
  (c44c0 ++ c44c450) = m44 := (fastChain eq44c0 eq44c450)
private noncomputable def c45 : List Nat :=
  [93888, 285603, 100652, 34396, 26627, 37526, 38775, 78824, 34383, 27078, 61556, 78806, 157784,
    242104, 64519, 42579, 138, 233536, 199453, 107090, 34463, 243496, 35174, 459, 277822, 161322,
    10419, 285630, 39274, 37745, 381637, 26880, 163754, 48519, 42569, 70010, 79372, 293175,
    208114, 109269, 150359, 95309, 292405, 107018, 358, 48619, 101217, 150702, 11942, 53394,
    196417, 317051, 53740, 79031, 553, 266383, 11121, 150858, 34444, 94703, 100885, 94799, 80167,
    208792, 70674, 44053, 27522, 169598, 311097, 211479, 196034, 158202, 11693, 142186, 10952,
    53972, 268236, 95230, 196114, 198627, 12195, 35041, 158898, 28186, 30723, 80381, 3726, 123308,
    158086, 46240, 1774, 29273, 300570, 151028, 105256, 208837, 310178, 209470, 288108, 223175,
    67093, 38230, 253904, 54289, 159021, 103616, 243741, 151335, 143505, 112504, 30716, 45246,
    163797, 288037, 150877, 43921, 1852, 330337, 201558, 405465, 272719, 414025, 165854, 13586,
    176861, 54846, 368886, 71618, 158502, 168900, 39966, 187078, 300412, 288175, 209083, 54326,
    43995, 241222, 151180, 151223, 72993, 14076, 72419, 351913, 226685, 299281, 362150, 84735,
    153328, 266810, 143546, 164672, 152824, 123780, 40400, 288266, 152970, 340540, 223523, 40533,
    80608, 287242, 158118, 62109, 101103, 136612, 28549, 29300, 64949, 190325, 193980, 208868,
    103586, 222795, 193553, 200154, 13716, 292389, 311544, 272485, 255633, 101423, 261210, 338102,
    28963, 55717, 127319, 42916, 40856, 292954, 40952, 164617, 164629, 212056, 287220, 169284,
    286236, 17194, 167566, 294867, 35752, 161459, 178170, 85205, 166456, 38488, 164425, 315575,
    338209, 337379, 117940, 5188, 355348, 74141, 199999, 127686, 221239, 86346, 301677, 405687,
    392848, 56676, 5727, 237381, 335818, 148029, 309357, 337784, 57013, 220223, 201981, 256384,
    145537, 371138, 213613, 419953, 331970, 57230, 414096, 422074, 415787, 65928, 223951, 182596,
    415359, 202551, 99030, 330192, 188808, 364563, 119392, 427118, 221306, 88873, 7838, 44470,
    21913, 166565, 332687, 395799, 338775, 427529, 414819, 192169, 289172, 89118, 390943, 343541,
    356144, 119976, 22294, 363167, 385385, 303088, 8179, 22561, 186844, 330536, 22936, 247708,
    336402, 297197, 292735, 51688, 336432, 326803, 169068, 347635, 215905, 215953, 330636, 216059,
    232355, 336756, 330106, 246397, 91574, 359499]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, -4) (1, 1, 0)
  c45 = m45 := by decide +kernel
private noncomputable def c46 : List Nat := [9949]
private theorem eq46 : m45 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -1, -8) (1, 1, 0)
  c46 = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [160677, 10156, 161223, 37598, 34548, 301745, 187, 208654, 43606, 308884, 61592, 43677, 210871,
    44556, 104055, 64035, 34597, 46034, 107787, 139305, 375997, 100812, 150468, 34904, 94358,
    124456, 38868, 260806, 272309, 959, 282334, 70483, 163729, 34576, 271373, 39513, 1267, 101577,
    229060, 61740, 123223, 28278, 270574, 891, 344051, 34641, 70582, 142828, 268222, 35825, 1146,
    150963, 46701, 161329, 188386, 269907, 36028, 80276, 27671, 180270, 107149, 105275, 378819,
    320073, 163929, 81351, 375673, 160897, 170342, 39800, 46959, 40273, 15235, 178318, 256108,
    85797, 361639, 317618, 212437, 331548, 201439, 68305, 44019, 115784, 35063, 107063, 158236,
    28664, 28341, 293030, 35133, 39548, 268465, 108383, 63210, 127400, 189559, 200771, 181238,
    229403, 116218, 217950, 71662, 267957, 272623, 2722, 159082, 249729, 270789, 248892, 247092,
    261347, 222055, 140746, 112489, 112798, 281681, 222936, 84695, 83465, 72466, 165991, 18010,
    3178, 40970, 291708, 85145, 395579, 293689, 326375, 16075, 18151, 153003, 123461, 43313,
    161642, 84303, 56263, 273999, 98601, 319612, 197856, 271037, 312341, 213701, 256459, 202304,
    334510, 316331, 327889, 172441, 392225, 58059, 114315, 245283, 359380, 283572, 172762, 374932,
    333972, 187274, 323912, 296796, 183685, 326958, 411495, 410268, 326153, 238228, 393208,
    427324, 207650, 184829, 317015, 385304]
private theorem eq47 : m45 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -3, -8) (1, 1, 0)
  c47 = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9949]
private theorem eq48 : m45 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -1, -8) (1, 1, 0)
  c48 = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat := [9949]
private theorem eq49 : m45 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -3, -8) (1, 1, 0)
  c49 = m49 := by decide +kernel
private theorem sp49 : fastSparse 24 30 m49 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c50c0 : List Nat :=
  [34396, 160677, 26637, 48164, 38775, 34383, 78824, 43606, 78806, 138, 27078, 27220, 187, 124473,
    64035, 107787, 104055, 161223, 34671, 208654, 35174, 34548, 43677, 107090, 459, 161322,
    243496, 103034, 139305, 34641, 34444, 126940, 68305, 94358, 48519, 64153, 208114, 175763,
    308884, 648, 375997, 10735, 39274, 115463, 150468, 292405, 150359, 282334, 79266, 27873,
    79837, 842, 205614, 109269, 266383, 94104, 138723, 311050, 311568, 103203, 53740, 311416,
    260806, 272309, 94799, 1053, 49623, 35133, 80381, 317051, 80167, 208703, 107149, 34576, 79031,
    553, 271373, 158200, 1267, 30723, 229060, 43921, 39548, 188386, 71036, 891, 180270, 360399,
    35825, 39513, 11693, 28664, 142186, 36028, 233576, 45944, 11950, 160879, 312823, 101577,
    28186, 46701, 268465, 151028, 10952, 3724, 64949, 208792, 205642, 291477, 53972, 28341,
    163797, 29273, 101103, 28278, 124497, 348720, 376041, 272623, 176873, 344051, 82139, 81351,
    375673, 29730, 70582, 40533, 30716, 158236, 210953, 136612, 169598, 267664, 105256, 280340,
    200771, 81704, 248905, 252774, 310178, 206377, 373826, 223554, 253904, 29592, 169600, 163929,
    288175, 209083, 54343, 270789, 55644, 255633, 201099, 351913, 281681, 15235, 288320, 143505,
    85797, 159550, 80346, 70698, 268222, 39133, 80608, 300570, 63210, 280362, 189559, 149928,
    42985, 200811, 375263, 13532, 190325, 405465, 378819, 28763, 111580, 103552, 229403, 271492,
    176861, 304200, 54846, 368886, 52953, 13661, 116218, 217950, 223183, 303936, 408405, 67131,
    187078, 400874, 103616, 2722, 243741, 249729, 64858, 189238, 159105, 160897, 325291, 40856,
    338131, 44256, 181388, 72419, 226685, 84735, 46955, 40273, 16789, 163571, 40970, 337611,
    46210, 125987, 49004, 132045, 367300, 268389, 139530, 149268, 30166, 3323, 256108, 229814,
    319511, 361639, 47076, 132597, 240436, 331548, 153543, 201439, 161619, 5057, 363980, 43313,
    84217, 126405, 161642, 340540, 84303, 322692, 223523, 44019, 115784, 268236, 35063, 95334,
    140313, 95633, 64960, 195368, 208868, 325017, 125721, 13586, 81122, 39949, 222795, 71215,
    38230, 222614, 39966, 84358, 300601, 268279, 247092, 261347, 272485, 193603, 162058, 243600,
    109534, 72993, 28963, 83350, 338114, 50767, 74419, 116940, 127646, 72442, 222936, 84695,
    165877, 130787, 165991, 378439, 287220, 170402, 15294, 343433, 140825, 40337, 36515, 65525,
    5468, 151769, 209232, 206020, 268194, 151776, 140857, 5527, 151857, 304339, 30198, 140908,
    151926, 85007, 218088, 136870, 291708, 294867, 266816, 164672, 85145, 178170, 279406, 281696,
    178398, 144420, 200638, 326375, 199961, 317733, 16075, 241077, 56213, 152970, 147882, 74048,
    105828, 153003, 354844, 68831, 378885, 405685, 301686, 118479, 126496, 335818, 148029, 365638,
    67636, 133328, 213356, 213360, 397915, 57013, 271037, 19311, 67689, 317980, 313399, 145537,
    383671, 57180, 202176, 427095, 6583, 256459, 223951, 334510, 141375, 41527, 375653, 57603,
    427547, 207195, 400433, 395949, 253754, 103917, 253128, 341667, 344853, 99038, 372837, 327889,
    172441, 88230, 369835, 392225, 114319, 245283, 323714, 248625, 352779, 21164, 114340, 379089,
    7489, 254398, 397509, 317174, 390637, 346125, 323860, 359380, 172762, 427567, 252065, 333972,
    21913, 166565, 407909, 323912, 89118, 306604, 296739, 343541, 154813, 402416, 183685, 290519,
    154887, 179746, 411504, 410268, 173325, 22561, 66728, 349425, 326153, 99476, 336402, 238228,
    155570, 279956, 393208, 353190, 269269, 269293, 386889, 169068, 427324, 379277, 339277,
    320374, 207650, 222160]
private theorem eq50c0 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -3, -4) (1, 1, 0)
  c50c0 = m50c0 := by decide +kernel
private noncomputable def c50c450 : List Nat := [393976,393338,184829,210452,160130,317015,385304]
private theorem eq50c450 : m50c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -3, -4) (1, 1,
  0) c50c450 = m50 := by decide +kernel
private theorem eq50 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -3, -4) (1, 1, 0)
  (c50c0 ++ c50c450) = m50 := (fastChain eq50c0 eq50c450)
private noncomputable def c51 : List Nat :=
  [93888, 66879, 100652, 285603, 242108, 157784, 94249, 233536, 61556, 301745, 37539, 10186, 267,
    46034, 10156, 210871, 163748, 10419, 53394, 129144, 42569, 124456, 161329, 34904, 959, 70010,
    95309, 299042, 108775, 35041, 44053, 158898, 70483, 27985, 163729, 44843, 45789, 112504, 1663,
    211479, 1852, 96305, 49175, 67093, 197621, 170342, 178318, 226533, 212437, 26802, 94703,
    11121, 35201, 158086, 46240, 95631, 158255, 1150, 71089, 150877, 158118, 123223, 54753,
    294167, 304370, 46281, 372480, 288108, 13716, 71662, 272742, 300412, 54326, 151180, 101423,
    338102, 127319, 140746, 40936, 3178, 162249, 241403, 218407, 143546, 85028, 395579, 123780,
    293689, 186039, 320678, 212424, 18151, 123469, 56676, 319612, 237381, 427574, 145380, 114102,
    312341, 213701, 65928, 202304, 407988, 316368, 312023, 283572, 374932, 360689, 326958, 119976,
    66743, 292735, 336432, 156051, 347635, 330636, 333212]
private theorem eq51 : m50 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -5, -8) (1, 1, 0)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [9971, 66879, 66, 34353, 285603, 34511, 48805, 157784, 107038, 301745, 37539, 94249, 64483,
    129144, 48239, 68977, 27870, 94921, 115503, 267, 43715, 61583, 53394, 94458, 34934, 205490,
    103061, 10156, 272228, 124525, 243580, 189527, 48155, 293815, 108775, 959, 163729, 10186,
    163748, 94261, 38876, 61690, 39389, 38987, 205545, 290145, 26802, 45789, 35882, 52881, 1663,
    150764, 1465, 1848, 136971, 304370, 46281, 50782, 55857, 85719, 164737, 107012, 70216, 79213,
    53961, 103290, 268241, 95104, 35231, 71089, 28252, 294167, 304179, 71662, 321405, 14852,
    261210, 261225, 270165, 125270, 162249, 284865, 305038, 36535, 164288, 72584, 312196, 249528,
    170463, 311188, 338167, 4846, 108332, 85028, 18151, 117306, 123469, 303086, 213028, 105998,
    323039, 251193, 57028, 145380, 335951, 312341, 148196, 330458, 367716, 88600, 259860, 66743,
    8814, 161696, 353160, 420419, 289494, 176526, 203983, 333212]
private theorem eq52 : m50 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, -7, -8) (1, 1, 0)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9949]
private theorem eq53 : m50 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -5, -8) (1, 1, 0)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [93888, 298910, 66, 48805, 94281, 158, 64483, 52581, 45177, 10186, 267, 37675, 45725, 27870,
    37539, 100705, 26880, 42569, 199485, 317005, 66349, 189448, 205490, 78923, 26940, 44556,
    147121, 176827, 129144, 94010, 293815, 40560, 48155, 358, 243580, 293963, 959, 197597, 68364,
    44053, 1146, 150702, 70483, 163729, 71217, 48960, 13040, 3035, 103061, 11121, 320590, 158255,
    38987, 150606, 116109, 364390, 72940, 290145, 4873, 14670, 30506, 43624, 45789, 1355, 35947,
    43685, 158086, 71089, 158118, 28244, 124525, 95277, 66977, 1663, 150764, 205545, 303971,
    35477, 97376, 195280, 127424, 300412, 321405, 294318, 311121, 164130, 270165, 50782, 84649,
    170342, 162249, 170463, 311188, 338167, 85030, 178356, 123780, 212424, 261845, 248056, 55516,
    73998, 346797, 303086, 206209, 374715, 145380, 145973, 138158, 310838, 87613, 251607, 344987,
    41756, 44453, 202811, 229184, 119976, 264216, 363153, 47539, 291146, 121154, 333212, 24422]
private theorem eq54 : m50 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -7, -8) (1, 1, 0)
  c54 = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9949]
private theorem eq55 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -1, -4) (1, 1, 0)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [9949]
private theorem eq56 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, -3, -4) (1, 1, 0)
  c56 = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,7,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,5,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,7,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,5,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,3,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,3,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,1,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,3,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,1,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,1,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,7,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,5,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,7,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,5,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,3,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,3,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,1,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,3,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,1,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,1,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-1,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-3,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-1,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-3,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-1,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-5,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,-7,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-5,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,-7,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-3,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-1,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-3,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-1,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-3,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-1,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-5,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,-7,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-5,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-7,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-3,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,-1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,1,-2) (1,1,0) R04.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq43
    sp43
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-1,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-3,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-1,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-3,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq49
    sp49
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-1,-4) (1,1,0) R04.union m44 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq45 done46 done47
    done48 done49
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-5,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-7,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-5,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-7,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-3,-4) (1,1,0) R04.union m44 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq50 done51 done52
    done53 done54
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-1,-4) (1,1,0) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,-3,-4) (1,1,0) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,-1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done50
    done55 done56
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,1,4) (0,0,-1) (1,1,0) R04.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done44

theorem complete : Certified 23 29 dirs23 dirs29 (2,1,4) (0,0,-1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo8.R04.NegZ
