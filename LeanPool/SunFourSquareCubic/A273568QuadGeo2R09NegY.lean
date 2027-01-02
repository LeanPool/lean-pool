/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R09Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R09.NegY
/-- Packed bitset 0 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask0 : Nat := sunMask% [
  "f020ff9f20f01430ff452fff0024f42420f49020f0f268f888a8f422a0fffffff00820f40020f00021fc44",
  "66f0f023f64466f0103ff88fa898ffa89cdffdd88faf988faefcafa99ddffcf88ff8988fbf98afa8decfec",
  "dfdfecdc8fa89a8fa9d89faa988fe9becfeedf9fb9910f70511060d11470598eefd11f64f52060511060f1",
  "02f05b8cf9d122e05fccecf12060d54c6c5f0061590463510f63774f66511879dffffff47464d236733004",
  "7f1ffffff62263301060f0f260f08060b062e05644e451017014906011f571dd11f310f06f3644665a377b",
  "32012f1813239ffffff0952f1f0126f52122121922fffffff119b39027a2564d7750052214012212112358",
  "012a100f2736456f50313bf6a6a2bf3f22b33632b6667ff22226f67666fabfaaf6666efffffff223a2f666",
  "66f23222b62a22bffffffaf222bffffff77777f23f3fbf5575521221f2f4321a8caf928024f775ff5fffff",
  "f20260f200f09222a25ffffff200281ffffff200215a42221a0f2137c4f65ffffff444665115b1d214f055",
  "157f564474f42420501424f00f60511535f8aef9d644745204a0741c2050042159042ad80f237ecceed014",
  "39511f3191f13391f77111153f1ff1b5fdf9f99191f1f113719111319133bf57557555113f17913111f131",
  "5911331153313777777999b99f197f1f18f4901f74fffffff80865f5797d94f864f08a64140c64f0afe456",
  "4d645889ec9f0ce45008e558f866146c65764c6654387d1f202f10702fd1353f10a42f1aa8fff4242f1474",
  "fff0226f10602f9577ff566f6fdffffff5a02f14646fd8202f12222f36666f78b8bfd2002512102bd21431",
  "1204af32002ff73021121021f22273323a23bffffffeccedd2012136002f121021fb00231222213644e75f",
  "32b9f00f2858112994547c5104ff10202cf42029131139g13/032e857446cf000281401a8108229f888abd",
  "15f3936446e501139101f605b9cffd814781014ef191464f53d75101462f89ee8f01460983fe0567666715",
  "5711494f118ffe9d814ff589ce9f676667214799f113f1311319115311115ff11f135f5313151113fff13f",
  "393333bbf33b1575575d11131155131115131fbb333f1113f7fddffd511391ffffff010a09454f6588caf9",
  "008a4f464e45130a0f502e09080a09022f05644e47f00a0f400a01ffffff804a21602a1365ce65010bf31f",
  "13119f9b999fdf9f1f53f11f135f5f13919fdf9f3f3f111f13191f3bf57f57f51f1ff55f5f55ffffff9f9b",
  "b11f33f3ff57751f1f91g108/00023f0142ff01432f1153ff2022ff42026f21832f042e2f44466f566e6f7",
  "d577f00022fc0023f40023f880a3fffffffe6466f8503bf40f20163f22f41f30151f3f160f24f42f201f3f",
  "22f51f711c0f20943fa0564f64562f32f4cff4540f215f1f3315ff313ffffff59f391g14/77ffcf4ff5df5",
  "75fffffffdf575fcfe645cf4f4ddf7f55ff4645cfc665cf4745df465dffffffff4f57eff665cff7ff22f23",
  "3ffffff33f3f3f2e2f362a27ff2ff3bffffffa2b67322e23b3faa37eefeffffa2f372a2b322a2f7f6e677f",
  "2b23366f6f7a3aff3fffffff10219f15331f8cafbf0f25ff31311f1021ff466d5ff021dff2a15fcdeddf00",
  "211f01219f00215f00e3df20213f64775f10391g108/"]

/-- Packed bitset 1 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask1 : Nat := sunMask% [
  "f020ff1f20f01430ff052fff0024f42020f01020f0f260f888a8f022a0fffffff00020f40020f00021fc44",
  "66f0f021f64466f0103ff88fa898ffa89cdffdd88faf988facfcafa99ddffcf88ff8988fbf98afa8decfec",
  "dfdfecdc8fa8988fa9d89faa988fa9becfeedf9fb9910f70511060d11470598cefd11f64f52060511060f1",
  "02f05988f9d122e05fccecf100605544645f0061590063510f61774f665110795ffffff45464d236733004",
  "7f1ffffff62263301060f0f260f000609022e056446451017014106011f17159117310f06f36446652337b",
  "30012f1011239ffffff0152f1f0126f52122101122fffffff111339023a256457750012214012210112358",
  "0122100f2336456f50113bf22222bf3f22b33632b6667ff22226f67666fabfaaf66666fffffff223a2f666",
  "66f23222b62222bffffffaf222bffffff77777f23f3fbf5575521021f2f4301a8caf920024f775ff5fffff",
  "f20260f200f09222a05ffffff200201ffffff200215a0022120f213744f65ffffff44464511531d014f051",
  "153f544474f42420501420f00f60511531f8aef9d64474500420541420500421590422500f217ecceed014",
  "39511f3111f13191f53111153f1ff135fdf9f99111f1f113711111319133bf57557551113f15113111f131",
  "5911331111313777777999b99f197f1f18f4901f74fffffff00865f5397510f864f00a64100864f02fe456",
  "4d645889ec9f086410086558f866144c65764c6650187d1f202f10302f91353f10242f18a8fff4202f1474",
  "fff0226f10202f9577ff566f6f5ffffff5202f14646f58202f12222f36666f78b8bf920021121021921431",
  "12042f12002ff73021121021f22273323223bffffffeccedd2012116002f121021fb00231200213644675f",
  "1039f00f2810112994547c5104ff10002cf42029111139g13/032a857446cf00028140128100029f888ab9",
  "11f3936446e501139101f60199cff90147010146f111464f53571101460f89ee8f01460903fe0567666711",
  "5711414f118ffe9d814ff189ce9f676667014791f113f1111319115311115ff11f135f5313111113fff137",
  "1133333bf33b1575575511131151131111131fb3333f1113f3fddffd111391ffffff010a09454f4588caf9",
  "000a4f464e45110a0f102e01000a09022f05644e45f00a0f400a01ffffff800a21000a13654e65010bf11f",
  "13119f9b999fdf9f1f53f11f135f5f13119f9f9f1f3f111f13191f3bf57f57f51f13f15f5755ffffff9f13",
  "311f13f3ff57751f1f91g108/00023f0102ff01432f1153ff0002ff42022f01032f00262f44466f566e6f7",
  "5577f00022f40023f00023f80023fffffff64466f0103bf40f20163f22f41f30151f3f140f24f42f201f3f",
  "22f51f71140f20943fa0564f64562f32f44ff4540f215f1f3315ff313ffffff51f391g14/77ffcf4ff5df5",
  "75fffffffdf575fcf6645cf4f4ddf7f55ff4645cf4645cf4745df4655ffffffff4f57eff665cff7df22f23",
  "3ffffff33f3f3f2e2f322a27ff2ff33ffffff22b63322a23b3faa37eefeffffa2f372a23322a2f7f6e677f",
  "2b23366f67723afb3fffffff10219f15311f8caf9f0f25ff31311f1021ff46655ff0219ff2a15fcdeddf00",
  "211f01211f00215f00231f00213f44775f10391g108/"]

/-- Packed bitset 2 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask2 : Nat := sunMask% [
  "ff3f3g15/76ffff6fcfefefcfff6f2fefefffffff9fff2e2g23/bfffe66fbf3fffef77efbff7g113/76g16",
  "/effdff64g10/66fdffffdffffdffffffdffffefdfff4dffffeffffefdfffffffffefffffffddff7g16/7f",
  "fbbffffbffffffff7fffbf7fffdf7fffffffffbf3ffdff5ffddffffdg18/bfffffff5fffbfffffff32fbg1",
  "2/af72ffff5effdfdfbffff67g10/bffbffb3fffdf7dcffffdff777fef9fbdfff6efcff7ffff57fd9ff3ff",
  "ffeaafffffffff73bbeff7ffffffffef6fffag26/7ffffffffefe6efffffffafaaebffffffff77ffbffbfb",
  "ffff7fffffffffeffdffeffffffe6g15/efffffffdfffff6dffffffffcfcdffffffffeefdffef6ffffefff",
  "fff6dg10/7g11/0fffffffefffdfcfff0fefff6ffffffdffffdfffffffefff4defff6fefff6fdfffbdbfff",
  "ff8fffffefffef9fffffffffbg12/dbg21/bffffffdfffbbffffbfdffffffdffffdffffbfdfffffbffbbfb",
  "fffbfffffff9ffbffffbg21/dfff5g13/efffffffffdfbfff7fefdf4fcfffefffffffffbg21/dfffdbffba",
  "g11/bffffebffffffffefffffefefffffeffffffaffffffffeg13/bfffcfeeffffafffffffffeg29/af6bf",
  "bg14/7bbfef6ffffffabg15/dfdfffffffefcaffffeabbef669fff7f7dfffffffff6g16/6fffcf6g11/7g1",
  "7/effdffcfffefefffef7fffffefffefeeffdfffffefdffdfff7g16/77f9af6effffffffdfdfffafe6ffdf",
  "eg12/effef6fffdf5ffdef6ffffffefdafffff8fceffef77ffbff7fbg124/edafeaffcfcfefffffffbfeag",
  "11/a9fffbffdefffcfffcg19/bbefae9fffffff9ffffbfff3fbg12/bff3ffdfdf5fffffffbfffbffffffdf",
  "fffdfffbbffffd7ffdffffdffff7fffffffbfffbbffffffffdf7ddfffdg112/abg10/3affff3g17/7efcff",
  "ffffffefffffeeffff7ffdg11/cffabfaffabfffffffefffff9ff3ffffff6g11/09g10/4fffff0g17/dg13",
  "/efff6fefff6fefffbfffff3bffffbg11/dg25/dfd7dg10/7g19/dff47ddcfcffdffeg24/7fdfffffffff6",
  "g11/7ffffe6ffefe77fffff7fffffffeffffffffeffffee7g16/7ffeffeffffeefffff6ffeff7g23/3f9ff",
  "eefbfff6ffff5fffff66ffffeffffffag16/cffdff36fffffbfdffag18/3g110/"]

/-- Packed bitset 3 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask3 : Nat := sunMask% [
  "g40/7feg14/e2g28/66fffffffeff7g119/7g89/eg125/bfbg24/dfdg21/bffbffffffffcg13/bffffffff",
  "fcg11/9ffffffffbg11/3bg15/6g41/e6g11/ag10/77g76/dg55/0fffffffefffffefff0fffff6g25/efff",
  "6feg11/bfffff8g11/9g45/bg16/bffffffffdffffdg12/bffbbfbfffbg15/bg21/dfff5g13/eg11/bg11/",
  "efffeg31/dfffdbffbag11/bg14/efffffffefffffeg29/bffffffeg14/eg81/dg16/efffff6dffffffdff",
  "fffffffeg34/7g17/eg17/7fffffeffffffeg10/dffdg23/9g12/dfdfffbfffffdg23/df5fffef6ffffffe",
  "ffbfffff8fceffef7fffbg130/dffffffcg31/bg11/dg20/bffbeffffffff9ffffbfff3g20/dfff5ffffff",
  "fbg20/bffffffffdffffdg12/bffffbg11/ddfffdg112/ag11/bag23/efdg14/eefffffffdg14/abg41/09",
  "g16/0g31/efff6fefffffffffbfffff3bffffbg40/7dg37/efdffdffeg24/7fdfffffffff7g11/7g18/7g2",
  "1/eeg17/7fffffefffffefffff6ffeff7g23/3f9fffffbfff6g43/dff76fffffbg134/"]

/-- Packed bitset 4 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask4 : Nat := sunMask% [
  "ff7f7g15/7g17/7f6fefeg12/e2g23/bfffef6fbfffffef77g119/76g34/eg36/eg16/eg152/dfdfbg19/b",
  "ffbbfffffffeg13/9fffffffffeg11/9g20/3bg15/6fffbg37/e6g10/eg11/77ffbg73/dg55/0fffffffef",
  "ffffffff0fffff6ffffffdg18/efff6g13/bfffffafffffefffff9g22/dg22/bffffffdfffffffffbfdg11",
  "/dg12/bfffbfbfffbg41/5g13/eg11/bfff7fffffffcfffeg31/dfffdffffeg11/bg22/efffffeg29/bfff",
  "fffeffffafffffffffeg31/7g65/efffef67ffff7ffdfffffffffeg34/7g17/eg11/efffff7fffffefffff",
  "eg36/7ffff7g18/6ffffeg23/7fffff6ffffffeffffffffefeeffef77g248/dfff5fffffffbg10/dg18/df",
  "fffdg12/bg16/ddfffdg221/6g11/0dg16/0g31/efff6fffff6fffffbfffff3fffffbg37/dff7g31/dffff",
  "ffcfdfffffeg24/7fdg30/eg17/eg13/eg29/efffffffffeg26/3fdg20/66ffffeg23/cffdfffffffffbfd",
  "g132/"]

/-- Packed bitset 5 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask5 : Nat := sunMask% [
  "ff7g23/eg11/7f6fffeg12/e2g27/e66fffffffff77efbff7g113/7g36/efdffffdg11/dg10/edffffffff",
  "feg11/efffffffddff7g34/7fffbf7fffdf7fffffffffbf3ffdffffffdg31/5fffbfffffff77g16/7g11/d",
  "ffffff7g14/bffbffffffffcffffdff77ffffbffffff6ffeff7ffff77fd9ff3g17/3bg13/efffffbg38/ef",
  "fffffffafaag10/77fffffbg19/dg41/dffffffffdg32/dg22/0fffffffefffffefff0fffff6ffffffdg18",
  "/efff6g13/bfffffag11/9g52/dfffffffffbfdffffffdffffdg12/bffbffbg45/dg13/eg11/bfff7fffff",
  "ffefffefffffffffbg21/dffffffffeg11/bg14/efffffffefffffeg29/bfffffeeffffag59/7g51/ef7ff",
  "fff7f7dfffffffffeg22/eg11/7g17/eg11/eg17/eeg17/7g17/7ffff7g18/6ffffeg23/7fffff6ffffffe",
  "g10/eeffff77fffff7g126/edffffffcfefefffffffffeg17/bffdg28/bfefaebfffffff9g31/dfdffffff",
  "fbg10/dffffffffbfffffffffdffffdg12/bg13/df7dg238/0dg16/0g31/eg15/bfffff3fffffbg37/dfdg",
  "32/dffffffcfcffdg27/7fdfffffffffeg38/eg13/eeg23/effffeefffffeffeg26/3fdfffffffffeg10/6",
  "fffffeg23/effdfff6fffffbffffag18/3g110/"]

/-- Packed bitset 6 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask6 : Nat := sunMask% [
  "g34/cfffff7g11/dfffff2g29/6g13/bg141/eg11/eg29/eg54/bg14/7fffbf7fffdg11/bf3fffff5ffddg",
  "31/5fffbfffffff3ffbg12/eg11/dfdg21/bfffffffdffdcffffdffffffefbfffffffffcfffffff7ffd9g2",
  "1/bfeg11/efffffag35/eg11/affffbffffffff7fffbffffbg28/7g23/dfffff7fffffffffdg19/7g35/0f",
  "ffffffefffffcfff0fefff6g19/efffcdefff6feg11/bfffffag11/9g71/dffffdg12/bfffffbg19/bg21/",
  "dfff5g13/efffffffffdfbfff7fefdf4fefffefffffffffbg21/dffffbffbg17/eg15/efefffffeg15/eg1",
  "3/bg51/effffbg16/bg29/dfffffffefffffffffbbffff9ffffffdg26/efffdg13/7g17/efffffcg17/eff",
  "fffffffdfffffffdffdg23/9ffeg11/dg29/6fffff5fffff6g17/cfffff7ffffffffbg125/dffffffdg11/",
  "bg15/9fffbg31/bbg12/9ffffbg28/5fffffffbg15/dg13/dg273/0dg16/0g17/dg13/efffefefffffefff",
  "bfffff3bffffbg41/dg33/4fddffdffdg29/dg62/eg21/eg17/eg28/bfffffbffffffff5g41/3g141/"]

/-- Packed bitset 7 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask7 : Nat := sunMask% [
  "fff6g22/cecfffffffff766g16/e6fffffff6fef6fffffffffcfffffcf6fbf267fff576fbff7g113/7e7ff",
  "f65dfff745g21/66ffffff7g10/65g10/cdffffeffffefdffff7ffff67ffff7f5fff7ddffffffefefddefe",
  "fffbg11/efefbfbfefeg13/afeg11/dffdg18/afffffffcfedbfffbffffeffeffefdffffffffdg11/deedf",
  "ffeeg25/effffdffffffffdffdffffefeffefffffffdffffffffeeefffffff3f63af7fffffefeeef6f66ff",
  "bffaag13/7f7f7g15/ef6fffffffafaf2fffffffff777ffff3fffff7ffffe6ffffc7f7ffdffffffeg28/ef",
  "f7ffffffffcff7ffffffffceffffeff7fff7ffffcg12/6efffffff2fff0d7fffffefffcf6ffa0d7ff66f7f",
  "fffdffffffafffbdffffff6fff6g13/bfffffbff7ffffffedbff79dfff7ffbf17fdbf7ff5bf5g11/dfffff",
  "3f3fff7ffdffffffbf3bf5ffffffffdff5ff3f37ffdfffbfff37bfbfbfffffffbffb9dfffff7g20/dfdf7f",
  "dffdffafeffffffdffffff3fff7fffffffefffedg16/efffef7g11/d5fffeffffbbfffffbffffffffeffff",
  "feffaffffeg35/bfffffeeffffag11/eg12/7ff7f57fd6f4ff57f5ff7efceg10/6efffffff7g38/cfffef6",
  "77fff4f7dfffffffffeffef56ff6fc7fffffff7efcfff6f46fd7f7g15/efeefdffffff6feff7ff7ff7ffee",
  "ffffcffffff7ffff47f5fff7f7fff6ffffffffef67f77f7fffffeeff7fffff7ff6g26/7f7ff7ff6ff7fffe",
  "fffffff7efeeffff67f7fff7g223/7bffbbfffffff3f5ff7ffdfdfffffffbfffbf7f7ff5ffffffff3ff5ff",
  "ffff7f7ff5ff7f77ffffffbf9fbfbf37ffff5f75ffffd5g222/7ffa3ffffb05g10/df6ffa0dffffff7ffff",
  "5g18/6fffffffffe7fffabfffff37ffffbg10/b9g15/7fffff7ff7ffdg20/7g11/dffffffefcfffff6f77g",
  "21/775fff7g26/eg31/eg17/efffffefffffeg30/a9dfff3f5g20/667ffffff5ffffffffaabdffffffff4f",
  "55ffffffffaabdff8f3fffffffffeffffff3dg109/"]

/-- Packed bitset 8 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask8 : Nat := sunMask% [
  "fff6g34/7e6g16/eg28/ef6fbfafffff77efbff7g236/bg17/bg17/bg16/dg18/bfffffffdfffbffffffff",
  "eg28/dfeg45/dfffffffffeg32/bag15/6fffbg37/efefffffffffeg11/77g76/dg43/eg11/0fffffffeff",
  "fffffff0fffff6ffffffdffffffbfffbg25/bfffffbfffffffffedbg22/dbf7g17/7f3fff7ffdffffffff7",
  "g11/dffdff3f3fffdfffbfff3fbfffbg41/dfffdg21/bfff7g29/efffef7g11/dffffeg11/bg22/eg35/bf",
  "fffffeffffeg11/eg29/7g65/cfffef677fff7f7dfffffffffeg34/7g17/eg11/efffff7g11/eg11/dffdf",
  "ff7g22/7g18/6g28/7fffff6ffffffeffffffffeffeffff67fffff7g236/bfffffffffdfffffffbg10/dg2",
  "3/dffff7fffffffbg16/dffffdg233/0dg16/0g47/bfffff3fffffbg81/dfffff6g24/7fdg30/eg31/eg23",
  "/eg44/dg20/66g16/aabfffffffffcffdfffffffffbbdff8f3fffffffffeffffff3g110/"]

/-- Packed bitset 9 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask9 : Nat := sunMask% [
  "g336/eg21/bfffffeg30/dg28/edffffbg35/eg198/7g53/7g17/7g22/efffffff7fff0f7g15/0f7ffe6ff",
  "ffffdg36/bfffffbfffffffffedbfff9dg113/7g65/dg22/7g11/d5fffefffffbfffffbg104/6ffff57g20",
  "/eg50/efff7ffffffdfffffffffefffff6ff7g10/7fffffffff6ff7g34/7fffff7g15/7fffffffdfff7fff",
  "ff6ffffffffeffff77g17/7ff6g31/7fffff7g11/7effeg11/7g223/7bffbbfffffff3ffff7g12/bfffff7",
  "ffff5g23/7ffff77ffffffbg21/d5g222/7fff3fffff0g17/0fffffff7g34/7g10/37g41/7g23/7g28/7g1",
  "48/abffffff7g29/7g23/7g16/bg16/3g110/"]

/-- Packed bitset 10 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask10 : Nat := sunMask% [
  "g332/efffefefffbg13/efbfbfefeg13/afeg11/dg21/bfffffffffedbfffbg33/dfeg184/7fffff7fffff",
  "ff7g41/7ffffffffdff7g17/7fff7g18/eg11/0g16/b0fffff6ffffffdg10/bdg33/7ffffffedfff7ddg11",
  "3/7g26/dfffffafeffffffdffffff3fff7g12/dg16/efffef7g11/d5fffeffffbbfffffbg22/eg35/bg11/",
  "bg33/6feff7g21/eg46/dfffefef7ffffffdfffffffffefffff6ff6feffffffff7ffffffffe7ff7g17/efe",
  "eg10/eff7g14/effffff7g11/7f7g12/effff77g17/7ff6g31/7ffeg14/7effeg11/7g548/7ffa3ffffb07",
  "g15/b0fffffff7g45/37g16/dg48/7g11/dffffffffefffffeg26/dfff7g58/eg17/eg42/abffffbf7g20/",
  "e67ffffff7ffffffffaabg12/7g14/af3g16/3g110/"]

/-- Packed bitset 11 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask11 : Nat := sunMask% [
  "fff6g23/eefffffffff7e6g16/e6g27/ef6fbf36ffff77efbff7g113/7e7g33/76ffffff7g11/5g10/cdff",
  "fffffffefdffff7ffffefffff7f5fff7fdg30/efffffbg17/bg13/dg21/afffffffdffdbg37/dfedg35/df",
  "fffffffdfffffffefeg10/dffffffffeeg10/63bg13/ef6fffbg47/afag11/77g22/eff7fffffffffeg31/",
  "7ffffffffcff7ffffffffceffffeg24/7eg11/0g11/dfffff0dfff76ffffffdg22/6g13/bfffffbff7ffff",
  "ffedbffffdg17/7bg21/bffffffdfffffffffbf5g11/5ffffb7ffffffbfffbfbfffbfffffffbffbbdg32/d",
  "ffdffafeffffffdffffffbfff7g11/edg16/eg17/d5fffeg11/bffffffffeg13/eg35/bfffffeeffffag59",
  "/7g47/efffef6f7fff5f7dfffffffffeg19/7efeg11/7g17/eeg10/eff7g14/eg18/7g16/77f7ff7g18/6g",
  "28/7fffff6ff7fffeffffffffeffeffff77f7fff7g236/bf7fffffdfdfffffffbfffbffffffdffffffff3g",
  "11/7ffdff7f7fffffffbfffbfbf37ffffdf7dg238/0g13/efff0dg11/7g28/e7ffffbfffff3fffffbg11/9",
  "g15/7g11/dg20/7g11/dffffffffcfffffeg24/7f5g62/eg29/eg36/3f7g20/66g28/cffdfffffffffbfff",
  "fag18/3g110/"]

/-- Packed bitset 12 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask12 : Nat := sunMask% [
  "ff66ffffffffa363fff6fefffaffef63ff6ffb3e6f2f7fffffffff62fa6g19/aeaaffffffff3f337ff667e",
  "fbffbfffffeffbffbffeffffffffaffbg17/eg29/effbffaffaffbffbg21/6f7f7b1971db3e72fbeeefff9",
  "ffcff38f05b3a72fbcaff7ffffffb2ae05ffffffff8f0ff4c6cff88ffdb1f73fbbffbff4f7f5f5f7fdffff",
  "ff7f777fefefbf6f6ff7ffffff6f2f372f276f2fafffffffff2f2f85ffffff3f1f0fff070g15/77f7ff476",
  "5bff7f7f65ffff5f77dffffff7f7g10/7dfe577f76g13/667f65ffffff6fff6764576ffddfffff77f577f7",
  "77f477f5f7f7fffe6efff3f73ffb633f66efffffffffefffffabfebf6f6fffffffff223affffffff2f2f3f",
  "62b2bfffffffbfbbbfffffffff7f7ffffffff7d7ff7df7dfefe7efeeeeffecefdf77dff5ffffff6eg10/77",
  "fff5ffffffefcfc7ffffffedcefdf7f7f7f7f7f7fdcfe5fffffffe4g10/96f0fff7ffffccfcffb4f05fbf7",
  "6ff9g24/4f07fbf3g10/73bffff3f7fffffffdfff5f7f7ff3f333fffffff337bf7g12/3b3f3f393ffdffff",
  "ff333bf5ffffff7f1ff779933fbf9fbdb933b537f337ff7777bdfbfdffdffffbdffdfbg10/aa8fff77fffd",
  "efafff2afffdffffff3afff5ffffffaf9fffffffffaa8ffdbfbff577fff7g11/5f7f6f73733ffb3f3fffaf",
  "ff7aaafff7f7ff7676fff3a2ff7ffffff777ff7g12/7f33ffeeeeffffb3f7f3f3f7g13/646ff3117bda16f",
  "1faafeffa88fff733f1f233e3f2a3g21/afffbf6206ffb99f9ff13735333f37f44f75fffffff6fef7f777f",
  "fe767ef766ff7eeefff6f6ff77777g14/67eee7ffffff7f6fe7eefeeg14/7f7f7f667f7f7f7f7g12/ef77f",
  "f6f6effffefff7ffff76f76ffefefffffffffeffef7ffffff7f7ff76f6fffeffefffffff7ffffffff67f7f",
  "ff7fff757f7f11fffbbfbdf337fffbf9fdff31f577777fff9bg10/33b5g13/75135g13/bbbbfffffffffdf",
  "ff7ffffff313b5fe57f6fffffffa8ffef6f6f453f3eff782ffdffffff223f25g10/3ff9bb9fffffffb37f3",
  "7733b3fffffffb5fbf7ff5fffbf9b9dbfffdf3f7bffff9fdf7f1ffdbfffbfbf3ffdffffff3f3fffffffff3",
  "f3fff7f7f7fffffffbfbbbd3f33ffffd77dg223/7f7ff73f33fe9f30f73fbf7e9ffdfe3ff0ffbfeaff9fff",
  "5g18/6fffff6cffcfebfabff1f3357ffb37fffffffdfbf5g14/77g10/dfdg11/7fefeff7g10/ddffffffef",
  "cff7ef676fffceddg15/76dfffffff7f6fffffffff7f7fff6eef7feeg15/eefff7ffffffffee77g12/77f7",
  "ffeefefff7f7f7f7f777f6f7f7f7fff7fffffff33b3df3f33ffaeefffeffdff35f35f7667ffe6ff5g25/2f",
  "71ffa8b9df33f3ffffffff667f7fff3g110/"]

/-- Packed bitset 13 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask13 : Nat := sunMask% [
  "g30/efffffff3g39/bg19/7fffbg118/7ffff7dg28/6g18/5g10/efffffeffffffdffff7g12/5fffffdfff",
  "fffff7fffefffffff7ff7g12/af3g15/bf3ff5ffffffff5g23/7fffff5ff5bg16/dffffffff7g11/dffdg2",
  "3/7ffffffefffffff7fffffdg17/7ff5g20/6fbg13/efffffag17/bf3fffffffffefefffeg11/bfbfbffff",
  "fffff7g23/eg17/dg26/7ffffffffdg11/dg41/7f0fff7fffffdfdfffff0dffffeg27/7f6g36/5ffffffbg",
  "11/bg17/bg10/dg11/5g18/bfffffbfffffbg10/7bffffdg35/defaffffffffdffffffbg11/efdffffffff",
  "fbf9ffdg23/5ffffffffbg15/efefffffffffefeg35/bfffefefffffbg29/5ffdg12/efeg11/7g53/7ffff",
  "f5f7dg11/7ff7g11/7ff7efeg11/7g17/eg11/efffeg25/7ff7fffff7g14/7fffff7g47/7fffff6g23/7ff",
  "7g14/1fffbfffdfbf7fffffdfdfffffffff7g17/3f7g15/3f7g13/bfbg27/ef7fefffffffefffeffffffff",
  "f3g17/3ff5g32/bfbfffffffbffff7ffffffbfbfbfbfffdfbf7fffffdfdfffffffbfffbfff7ffdffffffff",
  "3g11/7fffff7f7fffffffbfffbfbf3fffffdf7dg238/0fffffffefffdfefff0g12/7g18/efffffefffefef",
  "ffbfffff3fffffbg27/7g11/dg20/7g11/dffffffffcg32/dg32/eg29/ef7g19/eg40/dg20/5ffdfffffff",
  "f7ff5g38/bg11/7ff7g114/"]

/-- Packed bitset 14 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask14 : Nat := sunMask% [
  "ffe6ffffffffbff3g14/6fffffffbeeg16/a6g31/bfbf7ffff7efbffbg230/efefbg13/efefbfbg17/eg13",
  "/dfdg27/cfedbg16/dg20/dfffffffeg60/dffffffffeeg14/7g11/efffffbffeg14/2fbag10/ef7g13/bf",
  "bfbg11/7g10/7ff7ff7ffefe7g14/7g11/7g11/7ffff7ffffffffcff7g17/7ffffffffcg23/ef0g17/0dff",
  "f76g27/cf67g16/bg162/dffafff7ffffdffffff3g13/dg38/5ffffffffbbfffffbg22/eg35/bg11/bg249",
  "/efffff7g11/7fffff7ffeg31/76feg14/7ffffffffeff7g14/9fffbffbg16/dfdf7ff7g17/b7g15/bf7g1",
  "3/bfbg21/3ffb5g19/6fffedffffff7g27/7g17/37ffffbfffffffbffbf7g333/b3ffffb0g13/efff0g12/",
  "7g24/6g15/37g33/7g31/7g20/cfffefef7g22/77dfffffffffeg52/eg267/"]

/-- Packed bitset 15 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask15 : Nat := sunMask% [
  "g12/a3g16/6bg22/62g34/3ffffffeffffbg11/bg65/eg11/bg30/3fffdf3g17/bg23/2g17/6g11/3g11/6",
  "fff7f7fffdffffff7fff7fefffbf7ffff7g12/afffff3g11/6fffb7g10/5g29/e7bffff7f6fffff5ff7dg2",
  "3/7ffffeg13/eeg14/6g18/7f7ff77f4fff5f7fffffefffff3ff3fffffff7g11/efffffabffff7g11/22g1",
  "0/efff7f66g14/bg11/7ffffffff7ffff7fffffeg17/7ffff7ffffff7g11/77fff7g25/7fffff7fff7g28/",
  "0g17/0fffffeg29/6g17/bffffff7g11/7g143/deffffffbfffdffffff3afff7ffffffag40/5fffff737g3",
  "4/3bg45/7f3fff7g263/7g23/7g29/7g11/7fffffff7fff7f1ffffbfffdfbg12/bffdffffffff9g11/3ff7",
  "g13/75ff7g26/dfff7ffffff35ffdg19/6fffe5ffffff7dg29/dg20/bfffffffbg336/bff3fefff0g14/bf",
  "f0ffbffeff9g22/efffffedg11/bff3g14/dg51/7g52/7dfffffff7g21/7g23/7g10/77g25/7fff7f7ff77",
  "f7fff7fffff7g216/"]

/-- Packed bitset 16 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask16 : Nat := sunMask% [
  "g19/6g11/3fffffbbg16/3g22/bfbg16/effffbg114/7fffff1dffff3efffffeg10/3cfffbfafffffeffff",
  "fffffb3ag17/cffff9dfffbfffffbbfffff5g20/7fffffbfeg17/afbfffeg15/bfffffffbf9f1g27/dfefb",
  "g12/dg24/dg33/efffffeeffffffdg16/cg11/efffff3ffbffbefbfe6g10/efffffabg16/bfbfffffffffa",
  "fafbfeabfffffffffbfbfbg20/7ffffffffdfffefeg14/7dfffffffffeeg11/7g12/dfdfffffffffdffff7",
  "fffff7ffffffffeg23/0g17/0g33/df0g38/7ffffbg11/b3g16/bbfffffdg10/b3g17/9ffffbfffffbbfff",
  "fb7g10/bdg11/bdg22/7g10/eeg10/bg11/eg11/bbdg28/7fffff7bg10/ag16/efeffffeeg29/bg34/efff",
  "ffb9g10/ag17/bbg34/a8ffffb9fffffbffffbbffffedg137/eg23/eg29/eg40/19ffffbffdfbg24/dg12/",
  "bf7g14/7g17/bbg10/dg17/5ffeg13/efefcfbfbffffcg11/3g14/bg20/7bfbfffffffb5g10/bf9f9fffff",
  "dfbg13/dg23/bg27/bfffbfbfbfffffdf7g230/bff3fffff0g17/0ffbfffffdg22/efffffecfffffbffbff",
  "fff3fffff3ffffffffdg72/cg31/eg65/7g35/7g229/"]

/-- Packed bitset 17 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask17 : Nat := sunMask% [
  "ff6g16/6fffffabfeff76f6ffb6f2fff6ffffaafeff32f2g14/eefefb73f7ff6ff6ffffffff6ffefbfeg11",
  "8/1ff3g13/99ff6fd3ff2f93ff2fd5fffffdffffb3ffffffffeffbffafdfffeff3ffffb7ff3ff9ffbff5ff",
  "7g13/dfdf5dff7f7ffffffbg12/9f7f5fdfffffff3f5bbf3f7dff5ffd9fff5bg18/dfdfffff5ffdbf7fffe",
  "f7fff9ffff9ffffffafffffff1fffff9fffefdg11/9ff9bfffffefdffdcffffdcf5fffaf7fffbffffb8fff",
  "ffef7ffdaf7fffee6ffff7fffff36fbfe6efffffffffefffffabg23/7ffffef6fffefbfbbffffffafffbbf",
  "ffffff77fffa7fffbff7ffff77f5fff7f7ffeeffffe6f6ff75g10/66fffffcfcdf7ff6dffffffff5fddfff",
  "ffff67f7ff6ff6ff6ff7ffeff6dffffffefffffdf5f5dff7f0fff7fffef5f5fcf5f0faf7feffffffdff7f7",
  "fffffffef5f4daf7f2fffff2fafff3fbfffffafff3fffffffaf7ffdg18/b3g16/bbffffd5fffdf5fffdb3f",
  "ffdf5fffddffffdfbffffbfffffbbffff95g10/bdfffdfffffff19ffbfbg10/b1fffff7g10/ecfffff0cff",
  "fbbffffe4dfffaabffbffcfffb3bg21/efeffbf66ffff73ffdffffffaafffbbeaffffbffffc76ffffe6ffd",
  "f63ff9f77ffdeefffdffffffdf3ffbe66ffffffffbg12/efeffdff6fffb31fbdffffffaaeffbaaag10/37f",
  "bfe66ffff3affbg13/aff3bf31ffba32f7fffffbbe23f1be6df7df7g10/911ff9fffffff36ffba32ffffff",
  "fffb35g15/bfaffdf54fffbbaffbc99ffbffffffabffff95fffbe55ffda5fff9g13/77ffff76g10/7ff7ff",
  "77f6fffeffff7ff7fffff6ff76f6fff7f7fff6f7ffffffff7g12/7f6ff76fffffffffb11f39fbffbfb37ff",
  "f9f1g10/75ffffd7ffdf33ffbffff3df57f7d9b1ff9f73f3bfffffffbff3f913g10/57ff9g13/77feffeef",
  "fbccffefffffff9f6fffd46ffffd3fd9b72fade6efeffeffag19/e66fffffffffa56ffbg16/dfbf7fffff1",
  "f5fdf1fff9fdfdfff7ffdff5f5dff3fffff5fffdf1fffff7f7fffffffbffffb9f3ffbffdf7g224/6fffff3",
  "fffff3ff0ffffffff1ff5ff7ff0ff3ff2ffdfffff0ff49ffffffefff5deaffafecff4fe2ff3ff7ff3bffff",
  "9bfffffffdg18/7fffffffffdfdfdfffffffff5fdffffffdff4fedfffffdff5fdddfcfedffffffff6g11/d",
  "fdfefffedffffffe7g11/7fffff6effff6ef7g13/eefffff7ef7fffefffeeffffffeffff7ffffe6fffff6f",
  "ffff7ff7fe6fffff7eg10/bfffbg11/bf3fffff31g10/77fffff1g11/dffffbbffbf71ffbf33ffffbg12/5",
  "ffff77g111/"]

/-- Packed bitset 18 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask18 : Nat := sunMask% [
  "g19/efffffaffefffffefffff7ffffffffbfffffbff2g19/bfff7ffeff6g11/efbg137/dfffefdfffeffff",
  "fffddfffffdg20/eg20/dfffffdg120/7g15/efffffff5fffffdg21/bfffffffdfffcfffffcfffffaf7fff",
  "bfffffcfffffff7g11/7g10/b7fbfeeg10/efffffabg28/efffffefbfffffffffag13/7fffbfffffff7g11",
  "/7f7ffeefffffff6g15/6fffffffdfffff6fffffffff5g11/7ffffeff6g11/6g23/0fffffffefffdfcfff0",
  "feg15/7fffffffefffcfefff6g13/bfffffag11/bg137/bdg16/edfffff9ffffbfffffecdfffeg11/bbg29",
  "/eeg16/efffffefffffbffffefeg21/eeg10/dfbfffeeeg45/efffffbg15/bfeg35/afff7fffffbg11/7g2",
  "7/efffef6g10/b7g17/affffdcfffffffffc9bfffffffffebffffddg30/7fffffeg41/6fffff7fffff6g23",
  "/7g141/ddg10/bg19/bg45/bdg30/df5fffdfffbg15/7fffbfffffffffdg25/bfffffdg226/eg11/bff0g1",
  "7/0fffff7ffffffff8ff5g13/eeffeffcffffefffbfffff3fffffbffffffffdg18/7fffffffffdfdfdffff",
  "fffff7g23/5fdfffdg25/dfffffeg33/eg25/7fffeg21/eg54/bfffffb5g11/7g29/3ffffbfffffbg12/5g",
  "117/"]

/-- Packed bitset 19 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask19 : Nat := sunMask% [
  "ff7g16/6fffffefffff7ffffff7g11/affff72g21/bffffff6g16/bg141/6ffffffff7ff7ffdfffffdffff",
  "f7g14/efffffeffffffff7g11/dg24/7ffffffffbg12/bf7g11/3fffbf3ffdg38/5fffbfffffff7g15/ag1",
  "3/dg17/9fffbg11/eg22/bffffffff7ffdaffffffe6g11/6fbfe6g10/efffffag29/efefffefbfbfffffff",
  "affffbfffffff77fffeg24/eefffffffeff7dg11/efffffcfdff7ffedffffffffdfdffffffffefffff6ffe",
  "ff7ffffffffedg22/0fffffffefffdfefff0feg15/7g13/efff6fffff6fafffffbfffffbg11/affffdg18/",
  "b7g16/bffffffdg11/7fffdg18/bfffffbfffffb7g10/bdfffdg24/b5fffff7g10/edffffffcfffbg11/ee",
  "g10/bg23/effffbg19/efffffeafffffffffefefffffeg29/bfffeeeg45/affffbafeg11/7fbfff7fffffe",
  "g27/bfffffffffbbff7fbfffdf7dg26/6fffefeg10/77g17/eg11/efffeg18/7g10/eg19/7fffff6g47/7f",
  "ffff6g23/7g133/effeeffbecffefffffffbfeffffdfffffdbfdfffbffdfffffffeg34/bdg22/bfffffff9",
  "f5fffffffbg13/df5fffbg19/7fffffffbffffbffbfffffdf7g224/7g11/7ff0g17/0ffffffffdfffff5ff",
  "5g13/efffffedffcfefffbff7ff3bffffbffffffffdg18/7g11/dfdg30/dffffffffcg32/dfffffff7g11/",
  "7fffff6effff6ef7g13/efffffffef7fffeg16/7ffffeefffffefffff7fffff6fffff7g27/bf7fffff75g1",
  "1/7g28/7g24/7g117/"]

/-- Packed bitset 20 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask20 : Nat := sunMask% [
  "ff7g16/6fffffabffff76ffffb6g10/aaffff32g21/bf3g16/effffbg120/9g16/b9fffffbg17/dg29/bg1",
  "1/9fffffdg120/7g29/dfffeg13/dfffffffffefffffefffffefdfffef7g17/7g10/e7ffff7fffff36fbfe",
  "6g10/efffffabg23/7ffffef6fffefbfffffffffbfffbffffffff77fffb7g11/7ffdffffffffeeffffeefe",
  "ff7dg10/eefffffcfcff7g12/dfdffffffff7fffff7fffff7ffffffffeg15/7f7fff7f0fff7fffef5f5fef",
  "5f0fbg13/7f7g13/bf7f3g11/7fbfffffbfff7fffffffbg23/b3g16/bbfffffdfffff5ffffb3fffff7g11/",
  "bffffbfffffbbffffbg11/bdg11/7g16/b1fffff7g10/ecffffffcfffbfffffecffffafbfffffffffb3g29",
  "/67ffff73fffffffffaaffffbeafffffffffef6ffffeeg15/eeg12/3fffe66g29/7fffb37fbfffffffaaff",
  "ffaaeg10/37fbfff7ffff3eg19/bff37fffb37f7fffffbff37f3ffeff7ff7g125/77ffff7eg10/7ff7ff77",
  "f7g11/7fffff7ff76f7fff7f7fff6g10/7g12/7f7ff7g11/19ffffbffffb3ffffbf9g10/7fffffdg14/7ff",
  "5ff7ffffffff7g16/b1bg10/5g17/77g10/dg17/dfffffd3fdfb7g14/bg20/77fffffffffb5g22/bf7ffff",
  "f9f7fff3g11/7fffff5f7fff3fffff7g11/7fffffffffbfffffbf3fffffdg241/0ffffffffdff5fffff0ff",
  "bff3ffffffff8ff4fffffffefff5feffffffcffffeaffbfffff3fffff9ffffffffdg18/7g11/dfdfffffff",
  "ff7g11/5fefffffffff7fdfffcg23/dfdfffffeg35/7g23/7g41/7g20/bg17/7fffff31g11/7g28/75ffff",
  "f3ffffbg12/7g117/"]

/-- Packed bitset 21 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask21 : Nat := sunMask% [
  "ff7g16/efffffebffff76fffff7g10/eaffff72g21/bg18/effffbg120/9ffbg13/bfffeffbffafffffbff",
  "ffffffdg17/bffag20/9ffbffdg124/bg19/bfffff9fffefdg11/9fffbg11/efffffefffffafffffbfffff",
  "bg19/7g10/37fffeeefffffffffefffffabg23/7ffffefefffefbfffffffffbfffbffffffff77fffbfffff",
  "ff7ffff77f5fff7f7ffeeffffeff6ff7g11/66fffffcfdff7ff7fffffffff5g10/7fffff7ff7ff7fffffff",
  "f6g15/5f5fff7f0fffffffef5f7fefff0fbg13/7f7g15/7f3g11/3fbfffffbg11/bg120/7bg15/b1fffff7",
  "g10/ecffffffcfffbfffffe4dfffeabfffffffffb3g29/77ffff73fffffffffafffffbeafffffffffe76ff",
  "ffefffff63fffffffffeeg12/3ffff7g30/7fffbf7fbfffffffbfffffafeg11/7fbfef7fffffeg19/3fff7",
  "fffafff7fffffbg11/7g14/7g12/effff76g10/75g17/effffddg10/ddfffffffffeffffff5g30/7fffffe",
  "g10/7ff7ff77f7ffffffff7ff7fffff7ff76fffff7f7fff6g10/7g12/7f7fff7fffffffffb1ff3ffbffbff",
  "fffffbf1g10/75ffffd7g13/3ff57f7g20/bff3fb13g11/7g28/dg17/dg10/bg15/bg31/bg23/bfffffff1",
  "f7fff3fffffdfffff7fffff5f7fff3g11/1fffff7g17/3fffffdg241/0ffffffff1ff7ff7ff0ff7ff7ffff",
  "ffff0ff4fffffffefff5feafffffeffffeaffbff7ff3fffff9g27/7g11/dg11/5g11/5fefffffffff5fdff",
  "fcg25/dfffffeffffffff7g11/7g11/6eg15/eefffff7ef7fffefffeeffffffeffff7ffffe6fffffefffff",
  "7fffff6g17/bg17/3fffff31g10/77g22/bbffff75g10/bg12/5fffff7g111/"]

/-- Packed bitset 22 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask22 : Nat := sunMask% [
  "6fc546ffffff20c144g13/0f1f4bf99ef31955565c54c62f36620ff44f2a366ef9fccffffffa48146b0c36",
  "7f0c54c21ff4c6fd4f63fa02c2fe0043f9115ffffffff80043f802f3fd5f57fc44cff80042fff04ffaf66e",
  "fafaeffffffafa046efc656ffc404ffff6cg109/ccccebaeaaea8c88dbfdfbffffffff8e88ebad8ffb9ddd",
  "dfcccccabeaaeefff8cfdd9dg19/a8fa8ef8ccacb9f99d66efff71af2c608fbcff9f35fffffff08f24738f",
  "af719f35f4cf7c64cf2c60ff2cf08f64608f24fffffff48f26f0ff66f0cff461fff674c64630f61c308206",
  "3f9315fffffff082f4b2c22f319755f4c64d309214b1ff15f4c644708f0ffffffff0a206fffffff0ce04ff",
  "ffff6fc4f63fa0fc2280f43f91fffffffff0f0f53b91ff37f7ff64cffc3193f520fff4f080f5g13/2a2f6b",
  "193f7f0c4fffffffff4cf46fffffff08004ffd557fffffff18804fa842ff1f515f4e44cf19115f0ff44f0c",
  "064f2af26ffffffffa22ef59397f0c504f5f544g108/64cff6g12/7f9f55fffffff0cf44ba8fef31df5564",
  "cf4c30ff74a8ffccf08f44f8ffccffffffa08f46b08f46f4cf45ffff44e7d4f632a0fc2280f4g14/80fc32",
  "8fff3b9ff56ff4fc2380f422fff4f28ff46f8ff6ffffffe282f6a2e2f6ffffff23f0f474c44f74e44c64c4",
  "447fd555fffffff4e44c76c46fffffff66e66e64c444ecffccf6e66664cf44ffffffe4c446e6e76ff4c464",
  "67fe6feffcef3fa03f6fc46d3f913dffffffffc46d3f822fbf9dbd6fc46f2f802dffff3dff806d6fcf6dff",
  "ffffff88bfafa22fffc62d2ff02d6fc4f67fe4fcefeff77fddf5ffffffffcff47ff4ff7fd5ff6fcffcffd5",
  "fd6ffff4ffcff56fcff4fffffffff4f7efdefeffc4f46ff4f567c446ffffff2f808f3f9117fffffff28086",
  "328f2f399d37eee66f20c00fa8ff8ef4c446608f06fffffff1911fafa206ffcc8f29f80664f4f634a00c24",
  "8004g13/48004f6b42f359515eccccd66800424ff04f4e0446ccf44ffffffb58007acfa9effffff27f004g",
  "108/64c4d734ac1c35f5553fb737g18/75f555e4e65c64d45424ff15ffffff658f16ffffffa48416a48636",
  "fccc9cg114/64c44e30b00fff81043f9115fffffff0800ff2802f75d55564c44d20812421ff05f0804664e",
  "ff4ffffffa0c006b2a6f6f2c42431f11576f54676a00e26800fff9115g12/3e802f3795157ff55f37915d2",
  "6ff04f680446faf2fffffffb680fffffffff6f44c27f00464c446f2ff2ef88a8dfff155g19/19515e4c44c",
  "608004f5fff5f391f5728f84ffffffef8406e2a206f1cc0461f00464d446b0a00c20f0043fb3b7fffffff0",
  "c42432a22f31951564d44ca0801420ff06f0f04462ff2fffffffa08f06a29206f0c48421f004e6ef76f0af",
  "4cffffffff9f57fffffffaaf26f28f2ff19f95e4cf4ce08ff4e0ff04f4cf44ef8f04ffffffe88f9ee18f0f",
  "f0ef04e9ff04"]

/-- Packed bitset 23 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask23 : Nat := sunMask% [
  "6fc546ffffff208144g13/0f1f4bf99ef31955565c54c22f36620ff44f2a366ef9fccffffffa08146b0c36",
  "7f0c54421ff446fd4f63fa02c2fa0043f9115ffffffff80043f802f3f95f57fc44cff80042fff04ffaf66e",
  "fafaeffffffafa046efc656ffc404ffff64g109/ccccebaeaaea8c88dbfdfbffffffff8e88ebad8ffb9ddd",
  "dfcccccabeaaeafff8cf9d9dg19/a8fa8ef8ccacb9f99d66efff71af2c608f34ff9f35fffffff08f24738f",
  "2f719f35f4cf7c608f2460ff24f08f64608f24fffffff08f26f0ff66f0cff461fff674c64630f61c308206",
  "3f9315fffffff082f432822f319755f4c64d30921431ff15f4c644708f0fffffffb0a206fffffff0c604ff",
  "ffff6fc4f63fa0fc2280f43f91fffffffff0f0f53391ff33f7f764cffc3193f520fff4f080f5g13/2a2f6b",
  "193f7f0c4fffffffff4cf46fffffff08004ffd557fffffff18004f2842ff1f515f4e44cf19115f0ff44f08",
  "064f2af26ffffffffa226f19317f0c504f5f544g108/64cff6g12/3f9f55fffffff08f44ba8fef319f5564",
  "cf4c30ff74a8ffccf08f44f8ffccffffffa08f46b08f46f4cf45ffff4467d4f632a0fc2280f4g14/80f432",
  "8fff339ff56ff4fc2380f422fff4f28ff46f8ff6ffffffa282f6a2e2f6ffffff23f0f474c44774e44c64c4",
  "447fd555fffffff4e44476c46fffffff66e66e64c444ecffccf6e66664cf44ffffffe4c446e6e76ff4c464",
  "67f66feffcef3fa03f6fc46d3f913dffffffffc46d3f822fbf9dbd6fc46f2f802dffff3dff806d6fcf6dff",
  "ffffff88bfafa22fffc62d2ff02d6fc4f67fe4fc6feff77fd5f5ffffffffcff47ff4ff7fd5ff6fcffc7fd5",
  "f56ffff4ffcff56fcff4fffffffff4f7efdefeffc4f46ff4f567c446ffffff2f800f3f9117fffffff28006",
  "328f2f31953766e66f20800fa8ff8ef4c446608f06fffffff1911fafa206ffcc8f21f00664f4f634a00c24",
  "8004g13/48004f6b42f359515eccccd26800424ff04f4a04464cf44ffffffb58007acfa9effffff27f004g",
  "108/64c45734a41c35f5553fb737g18/75f55564e65c64d45424ff15ffffff658f16ffffffa48416a48636",
  "fccc9cg114/64c44630b00fff81043f9115fffffff0800ff2802f75d55564c44d20812421ff05f0804664e",
  "ff4ffffffa0c006b2a6f6f2c42431f11576f54636a00e26800fff9115g12/36802f3795157ff55f3791552",
  "6ff04f680446faf2fffffffb680fffffffff6f44427f00464c446f2ff2ef88a8d7ff155g18/71951564c44",
  "c60800471fff5f391f5728f04ffffffef8406e2a206f1c40461f00464d44630a00c20f0043fb337fffffff",
  "0842432a22f31951564d44c20801420ff06f0f04462ff2fffffffa08f06a29206f0c40421f004e6ef76f0a",
  "f4cffffffff9f57fffffff2af26f28f2ff19f15e4cf4ce08ff4e0ff04f4cf44ef8f04ffffffe88f9ee18f0",
  "ff0ef04e1ff04"]

/-- Packed bitset 24 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask24 : Nat := sunMask% [
  "g333/eefeffeg17/efffffeffffffdfffffffeg38/efffffffdg40/efffffeg13/efffeg163/7g10/77g23",
  "/7g28/7g17/7g22/eg10/a0fffff5g11/0ffffe6fffff1dg10/1g29/7g11/cfffff5dg113/7g28/dfbffff",
  "f7fff55ffffff3fff7g12/dg34/55ffffffbffbffbffbg74/bffeg17/77ffff66f6ffff57g14/6fffffeeg",
  "29/ef7g11/efff67efff7fffffedg15/6ffeffeff7ffffdfffffffff6ff7ff6g14/eg16/d7g20/7fffffff",
  "dfff7fffff7fffffeffeffff77ffff7g12/7ff6g31/77g16/7effeg11/7fffff7ffffffff7fffff7fff5g1",
  "0/3df3fff7g13/3fff7g11/57ffff7g16/7ffffffffbffbg223/7ffff7dffff77ffff3g23/77g10/7g17/3",
  "g11/77ffff3ffffffdg118/6fffff2fffff0fffff1g11/0g11/7g11/2g11/5g29/efffff5g13/eg10/7g22",
  "/77g23/7g33/777g17/dffffddg22/bfffffffeg29/efffffffffbfffffddffffddffffffbffaaf3ffa273",
  "fffb7fffffffffeff7ff66f7ffff7ffffffbfffbg11/67g16/67bff67fffffefbfff3fffff7fffffdg12/7",
  "g10/7fffff3fffff9dg22/55ffff3g17/3g11/37"]

/-- Packed bitset 25 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask25 : Nat := sunMask% [
  "g336/eg33/dg54/dg40/eg198/7g53/7g17/7g22/eg10/b0g17/0ffffe6fffff5dg52/effffffdg113/7g3",
  "6/7fff57g23/dg34/55fffffffffbfffffbg95/77ffffeff6ffff57g14/efffffeeg47/efefff7fffffedg",
  "15/6g23/6ff7g56/7fffffffdfff7fffff7g13/7g21/6g31/7g17/7fffeg11/7g552/3fffff0fffff9g11/",
  "0g11/7g59/dg47/77g82/dg77/dfffffdg10/abf3ffff73fffbg19/7ffff7g23/7g30/bfffbg11/dg29/bf",
  "ffffddg28/bg17/bg11/bf"]

/-- Packed bitset 26 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask26 : Nat := sunMask% [
  "g333/eefeffeg17/efffffeg61/dg46/eg181/7g11/7g23/7g28/7g17/7g22/eg10/a0fffff5g11/0ffffe",
  "6fffff1dg40/7g11/eg157/7fff77g58/77fffffffffbfffffbg77/eg17/77fffffef6ffffdg22/eg43/ef",
  "ffefefff7ffffffdg117/7fffffeg29/6g31/7g17/7fffeg11/7g336/7dffff7g59/7g11/77ffff7ffffff",
  "dg124/6fffff0g17/0g11/7g73/eg33/77g77/dffffdg71/bfffffddg12/bffbbfffffbg25/7ffff7g41/7",
  "fff7ffffffffbfffbg35/7fffff7fffff9g24/7ffff3g17/3g11/37"]

/-- Packed bitset 27 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask27 : Nat := sunMask% [
  "g333/eefeffeg17/efffffeffffffdg54/dg46/eg181/7g11/7g23/7g28/7g17/7g22/eg10/b0fffff5g11",
  "/0fffff6fffff1dg40/7g11/cfffff7g151/7fff77g58/77fffffffffbg83/eg17/77ffffeef6g20/6ffff",
  "feeg29/ef7g11/efff67efff7fffffedg117/7fffffeg29/6g31/7g17/7fffeg11/7g14/7fffff7fff7g10",
  "/3g42/7g25/bffbg228/7fffff7g29/77g28/7g11/77ffff7ffffffdg118/7fffff6fffff0g17/0g11/7g2",
  "3/7g35/7g13/eg33/77g57/777g22/dg23/bg47/bfffffddg12/bffaaffffbafbfffbg10/efffffeeg29/e",
  "g17/efbffeffffffefbfffbg35/7fffff7fffff9g23/57ffff7g17/3g11/37"]

/-- Packed bitset 28 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask28 : Nat := sunMask% [
  "g336/eg33/dfffffffeg46/dg40/efffffeg13/efffeg163/7g11/7g23/7g28/7g17/7g22/eg10/b0g17/0",
  "fffff6fffff5dg10/9g41/efffff5g114/7g36/7fff55ffffff3fff7g47/55fffffffffbfffffbg77/eg17",
  "/7ffffffff6fffff7g14/6fffffeeg29/eg17/efefff7fffffedg117/7ffffffffefffff7g17/7ff6g31/7",
  "g17/7effeg11/7fffff7ffffffff7fffff7g14/3dg23/7g17/7g28/bg444/3fffff0g17/0g11/7g11/3g47",
  "/5g24/7g22/77g57/777g23/dg70/bffffffdffffddfffffffffabg28/67ffffff7g10/bg11/77g16/7g17",
  "/3g11/dg35/ddg22/dg23/bg11/bf"]

/-- Packed bitset 29 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask29 : Nat := sunMask% [
  "g333/aefeffadg29/ddg45/bfffffffdfffbffffffff7fff7dg10/7g17/ef7ffff5g22/6g23/67g11/7g11",
  "4/7g11/7g23/7g28/7g17/7g22/eg16/d5g16/e2fffff5dg40/7ffffbfffffdcdffff7g127/7fff7g83/77",
  "fff7fffff8fffff9g74/bffaffffffffbff3g11/e6feffeg23/eeg28/e6f7fff67ffffffefff47eff76fff",
  "fdfdg117/7fffffeg29/6g31/7g17/7fffeg11/7g20/7fff7g17/2g28/6677fff2g11/7feff667ffffefbf",
  "fbbg10/bfdg33/7f5g21/7f77ffff7g12/bffbg11/7f7g118/5dg34/77g28/7g11/77ffff7fffffddg118/",
  "6fffff6fffff8g29/7g23/5g17/eg17/7ffff77fffffffafffbfffffbg16/ebfffff37g54/bff737ffffeg",
  "11/8fffffdg23/bg29/eg13/efffefffffcdffffbg10/aaffffbag22/eeg28/eeg17/efbffaefffffefbff",
  "fbg23/5g17/7fffff9g23/57g22/7fffffddffff37"]

/-- Packed bitset 30 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask30 : Nat := sunMask% [
  "g333/effeffeg85/dg228/7g11/7g23/7g28/7g17/7g40/dg16/effffffddg52/ddg220/77fffffffffbff",
  "fffbg77/eg24/7feg59/7fff77ffffffefff77eff77ffffffdg117/7fffffeg29/6g31/7g17/7fffeg11/7",
  "g42/7g29/777fff7g13/eff677ffffffbffbg228/7dg64/7g11/77g11/dg124/7fffffdg29/7g23/5g49/a",
  "fffffffffbg16/ebfffff37g54/bfffbg23/dg23/bg53/ddg15/bbffffbbg73/bg11/bfffbg41/7fffffdg",
  "23/57g22/7g11/b7"]

/-- Packed bitset 31 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask31 : Nat := sunMask% [
  "g333/ag91/dfffbffffffff7g35/7g179/7g11/7g52/7g17/7g252/7g88/7g90/bg89/7ffff7g11/7g11/d",
  "g117/7fffffeg29/6g31/7g17/7fffeg83/6f7g18/eff6f7ffffffbffbg229/dg77/7g11/dg225/7ffffff",
  "ffag26/efffffff7g54/bg106/dg15/bg80/bg88/7g36/"]

/-- Packed bitset 32 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask32 : Nat := sunMask% [
  "g333/ag83/bfffffffdfffbffffffff7ffffdg30/7ffff5g59/7g114/7g11/7g52/7g17/7g39/dg71/bfff",
  "ffdg223/7fff7fffffeg80/bffbg233/7g35/7g31/7g17/7g15/7g107/bg265/7g41/7g11/dg234/ag26/e",
  "fffffff7g54/bff7f7g101/dg15/bg80/bffbg85/7g36/"]

/-- Packed bitset 33 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask33 : Nat := sunMask% [
  "g333/aefeffag30/dg46/bfffffffdfffbg12/7g29/ef7g27/6g23/7g127/7g11/7g23/7g28/7g17/7g40/",
  "dg17/6ffffffdg45/bffffffcfffff7g215/77fffffffffag80/bffbg233/7g35/7g31/7g17/7g15/7g20/",
  "7fff7g49/7fff6g25/bffbg11/bfdg35/5g23/77g17/bffbg11/7f7g118/7g36/7g28/7g12/7g11/dg234/",
  "afffffffffbg16/ebfffff37g54/bff737g16/9fffffdg77/ddg15/aaffffbag22/eeg47/efbffbffffffe",
  "g47/7fffffdg23/57g22/7g13/"]

/-- Packed bitset 34 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask34 : Nat := sunMask% [
  "g333/efeeffeffbg14/efeg17/eg11/cg24/bg11/bg11/7ffffdeg10/5g18/7ffff5g17/dg29/7g11/6g10",
  "8/6ffdff7ffcff6ffcff7ffdg11/cf7fffdffffffffeffffeg11/efffef7g17/6fffffffffcg29/7g13/6f",
  "ff7fffffff5fffefeg11/cfffff6g23/7fffffffff7g110/6g17/7ffff7g11/6g12/6ffffeg11/efffff6g",
  "12/eg22/6fff7ff7ff6feg21/7ffffffff7ffff77ff7g13/eg23/7bffff7ffffffbff7g221/7fffff7g25/",
  "7fff7g31/7g17/7g15/7g23/7f7fffffffffefeg15/6g13/eg41/7effdfffffcfdg21/4f5ffffff7ffff7e",
  "ffeg13/dfff4f7g17/7bg14/7f7g108/efffff7ffeff7g29/7ffff5fffffeg11/dg18/effff6fffff7g239",
  "/eeffefffff7f7g15/6fffffff7g51/effaff7f7g48/eg16/dfffff7g12/effff6fffff7ffffffeg14/efe",
  "bfffffbg14/efffffeg11/eg13/eg23/ebffffffffeffffffffeg22/7g11/6g12/effffeg11/efffff6g36",
  "/"]

/-- Packed bitset 35 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask35 : Nat := sunMask% [
  "g333/effeffeg17/eg31/dg48/7ffffdg11/5g18/7ffff5g17/dg29/7g123/dff7ffdfffffdff7ffdg13/7",
  "g35/7g17/7g65/dg216/7g58/7fff7ff7ffeg23/7ffffffff7fffff7g41/bg11/bff7g253/7g35/7g17/7g",
  "51/eg85/dg23/5g29/dfff7f7g33/7f7g155/7g17/dg23/7g246/effefffffff7g15/efffffff7g54/bff7",
  "f7g65/dg51/effffffffbg14/efffffeg50/bg40/7g11/7g35/7g36/"]

/-- Packed bitset 36 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask36 : Nat := sunMask% [
  "g333/effeffeg98/7ffffdg11/7g18/7ffff5g59/7g114/7g11/7g52/7g17/7g65/5g47/7fffffffff7g18",
  "1/7g35/7ffffff7ffeg32/7fffff7g41/bg11/bg224/7g67/7g17/7g15/7g373/7g41/7g246/effeffffff",
  "f7g15/eg62/bff7f7g71/7g17/7fffff7g51/eg50/bg40/7g47/7g36/"]

/-- Packed bitset 37 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask37 : Nat := sunMask% [
  "g336/effeg37/eg60/7ffffdeg10/7g18/7ffff5g59/6g108/6fffff7fffffefffff7g29/effffeg17/7g1",
  "7/6g113/7fffffffff7g133/7g47/7g35/7g48/7g41/bffff7ffffffbg224/7g67/7g17/7g15/7g25/7g83",
  "/7g216/efffff7g35/7ffff7fffffeg30/effff6fffff7g240/effeg23/7g59/effeff7f7g48/eg35/efff",
  "f6fffff7ffffffeg221/"]

/-- Packed bitset 38 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask38 : Nat := sunMask% [
  "g336/effeffbg46/dg36/bg11/7ffffdg11/7g18/7ffff5g17/dg41/7g108/6fffff7fffffefffff7g16/7",
  "g35/7g17/7g53/7fff7g25/dfffff6g23/7fffffffff7g110/6g17/7ffff7g11/7g12/7g22/eg35/7g48/7",
  "g41/bffff7ffffffbg256/7g35/7g17/7g41/7g83/7eg32/7f7g33/eg19/7g17/7g155/7g17/dg23/7ffff",
  "f7g243/eg23/6g65/7f7g65/dg23/7g234/"]

/-- Packed bitset 39 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask39 : Nat := sunMask% [
  "ffe767ffffff23e3g15/2f3f7ffbbef7bff7767e76g15/af67g18/b7fb77f6e76fbffffffff6ff3ffaff2f",
  "faff3ffbg11/2ff7ff6ff7fffff7ff6g20/eg11/bg14/7g124/eeefe9ca9fbfffbffffffffaeaafbbfafff",
  "fdfdffccfcg11/adffdfdg26/ccfedbdfb9df6effff5ff6df5ffffffff77fffffffecf6777efeffffffffd",
  "dffdg10/7dffcf67g17/7f7ff77f4eff5f5g114/d7f77ff6ffe7d6ff7fdg10/7f7f7ffffff7fffff64cg17",
  "/cff7g13/7fff7f7fff7fdcg10/6df47ffffffffe30fffdf5ffffffff3cf07fbf76ff9fffffdffddg10/65",
  "ffcf67f6ff2g11/bff7fbb7f4c74ff5f75g110/7dff7g14/dfddfffffff3ff55bbefef7fdf5d66cf4dg10/",
  "efffcfcg13/bfdffff7ff77g10/55fff6f7f7a2ff33f3g17/7ff33afff7bbff77ff6g16/aff77fbg11/bff",
  "7b3fbf7g231/ef7ffefffffeg20/7fffeg10/eg14/7fffff7ffeg14/7ffffffffeff7fffff7f7f7fffffff",
  "f3fdbdf3fdb5ffffffff3b3f7fffffff9dfffffff7g19/759f7g13/bfbbffffffffbdff57fff7f7bffa8dg",
  "21/645fff66f7fff1defffcdg10/25ffff676fff6fffffffbfffb7fffbbg10/3f5g109/6cff7f5ef7ff7ff",
  "7fffff37g22/77f4effdg10/75fffffff58f3ffffffff7bfb7ffbf37fdcffdg116/d7dff9b20fffc30fffd",
  "bfffffffffbd20ffba26ffddf5ffdc64g11/6fff8f6ffdeg10/9dffffbbfffffc76ffdf75g13/27c2ffffd",
  "ff5g12/bfbbff7fbf777fff7g12/dffffff6faf7fffffffb7g11/7f77db7f375f7f677fffffff9fb9fffff",
  "55g19/9bf15f4f6fdg11/dffffff728g11/9ff7f3bf37f5cfd5f5f355g110/efffffefcg21/afafffefeff",
  "f9f9fffcfedg14/cfcfffdfeg11/bfffbfbfffefcdffff9d"]

/-- Packed bitset 40 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask40 : Nat := sunMask% [
  "g333/eefeffe9g17/bfbg63/edbfffbg11/eg23/efffffeg29/eg148/7ff7ff6ffeffeff7g16/7ffffff7g",
  "28/7g17/7g22/eg10/b0g17/07fff76g59/effff7dg114/7g28/ddffffef7ffffdg22/cg23/7g11/d5ffff",
  "f7fff3ff3ffbg20/7fffff7ffff7g24/7g16/7g269/7fffeg31/7g17/7g21/7ffffffff7fffff7g14/3f7g",
  "40/7g13/bg15/dfffffffbffacdg22/e5ffffff7g27/7fefffeg12/7ffffbg10/bf7g333/a0ffffb0g16/b",
  "0g71/dg24/7g23/7g24/efff7g22/77dg21/bg78/bffffffdfffbddg118/dg23/bg35/dg23/bg13/"]

/-- Packed bitset 41 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask41 : Nat := sunMask% [
  "g333/eefeffedg16/eg12/dg53/edg16/7dg10/77g16/eg29/6g23/7ffffffdg120/7g11/7g16/7ffffff7",
  "g28/7g17/7g34/0fffffdg11/0fffff6g59/cfffff7g143/7g71/77fff7fffff6ff3g29/7g29/7g17/bg26",
  "8/7fffeg31/7g17/7g21/7g14/7fff5g10/7f7g36/7fff7g25/bg11/bffefdg21/6f5g35/76g16/7g15/7f",
  "7g118/7fffff7g29/77g28/7g12/7ffff7ffffffdg124/0fffff0g17/0g35/7g29/efffff7g13/affeffff",
  "fff7g22/77g54/bff777g16/9fffffddg70/bfffffddg124/cg29/efffff9g23/cg23/bg13/"]

/-- Packed bitset 42 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask42 : Nat := sunMask% [
  "g111/7ff7fffff3ffeff3g14/6fffff6g11/7g176/effebfbg14/eeg30/dg36/bffffdg10/7dg11/7g16/e",
  "g24/dffff6g23/77g123/7ff7ff7ffeffeff7g14/7f7ffffff7g28/7g17/7fffff7g28/0g17/07fff76g29",
  "/67ffffag18/7fffffffff7g144/77g12/7fff7g11/efffffeg36/7fffffffff7ff3g20/7ffffffff7ffff",
  "f7ff7g37/7bffff7g263/7fffeg31/7g17/7g21/7g29/7f7g66/bffff7fff7g29/6f7ffffff7g29/eg16/7",
  "g15/7f7g118/7fffff7g29/77g17/dg23/7fffff7g123/7fffff75fffff0g16/60ffff67fffffdffff77g6",
  "7/7ffefffffffdg18/7fff77g24/eg38/77g11/9ffffff5g22/7ffff7g13/dg23/7g15/7f5g216/"]

/-- Packed bitset 43 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask43 : Nat := sunMask% [
  "g111/effbfffffbffeffbg20/eg188/e9febg19/bbfeg62/bffffff6fffff5ff7dg19/efff777ffeg23/7f",
  "ffff67g17/7f7ff77f5fff5f7g115/7ff7ff7ffe7f6ff7g16/7ffffff7g28/7g13/7fff7f7fff7fdg25/70",
  "g17/0ffff76g29/67g23/7fffffffff7g111/7fff7g25/bff7fbfffefffff7f77ff7g11/efffffeg20/7ff",
  "77g11/7fffff7f7f7ff33f7g17/7ff7fffff7bffff7ff7g20/7g16/7f3fff7g263/7fffeg25/7fffff7g17",
  "/7g11/7fffffff7f7ffffffffbfffdfbg12/bg11/9g28/75ff7g26/dfff7ffffffbfffdg22/7e5ffffff7f",
  "ffbdg16/67ffffffefffeg12/7g15/7f7g327/7fff9f71ffff70g14/bf70ffbf66ffdff7ffff77g11/7fff",
  "fffffdg11/dg13/77ffdg16/7ff7fffffffdg18/7fff777fff7g19/6fff7g24/dfffffff7f7f7fffffff9f",
  "f9ffffff5g19/dff75f7f7g13/dg23/7f3ff77f5fff5fff7f5g216/"]

/-- Packed bitset 44 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask44 : Nat := sunMask% [
  "f6f640f1f71923f6afffffff08fe000cf602f8fec8ffffff2ff62240f710fff71301f66244f62f04f602ff",
  "ffff22fe7366f66f00fff80ff5f011f5f901fdff01fdfc98fdf8fcf5f080f7f851fff12ff7f2f8fdf9fff5",
  "f701f5f244f5ff00f5ff8ffff0fafff2c4f5ff45f5f445f4f011f5f923f7ff8ffcf829f4f1ffffff85f5f8",
  "51fff3affefa01f4f0fffdfb01f6fa4df4ff09f4f1a3f7f2affefa45f4ff01f4f00df46119f5b989fcaf18",
  "fcf0faf62208f42089f4685fff33affeaa0ff4a0fff533g12/08f4208ff5ff2afe724cf46f99f5f1f4ff44",
  "55ff5d65ff4ffefff6fcfffcfcfff4d4ff4cddffddffffff44ff4fffff5755ff4666ff6f44ff44e7ff67f6",
  "ff7644ff4f44fff424f458f3f51921f4ff20fdf8fff41a28f418a0f45f75ff5f2ff6baf0f438fff53b21f4",
  "5effffff20f518f1f51822ff7a64f4df64f5fc04f4f219f5fb01f4ff11fdf3fcf4f688f4f280f4fa71fff3",
  "2ff6f200f4f3fff5f3f5f4f644f4ff00f4f681f5f277fff75df5ff00f4f2cff648fff73bfff60fcffef0cf",
  "f740cffe02cff748dfff1feffeaaefff32ffffffcff642cff62fffffffcff700effe72fff64fcff7f266f6",
  "6233f73ff3f73fe7fef66ef666aafeaaa2f6fa73ff33fff6f222f622fff77323f67267f66fa2f662a7f7a2",
  "22fef276f66f22f6f226fe62b3f73b23fe2f22fef22ef6623bf733a2f66effffff2ff62233ff37fff73b23",
  "f666ffffffa2f623a3f72226fe7266f66f22f6f23cff40f5f55931f54fffffff38f7417ff445b0f45f73ff",
  "7b3ff662fffffffff55331f64274f46fffffffb1f54032fe72f6f45f30f4f0g108/3ff6633ff73bfff62f2",
  "ffef3fffe232ff62faff66bffffff2ff62f2ff62fffff332ff6636ff6ffaffeabaff7232ffe736ff66f2ff",
  "6f344f4c011f51903f60f26fcf008f50008f481f0f44851ff1f2ff72280f400fff51305ff424ffc2f02f48",
  "f91ff4023fe7a4cf45ff0f4f136f662ffffffabfeef22fef26ff6672af662a2f66a73ff73ffffff22ff72f",
  "ffff3f7fe6f66f66f22f66fa3f7622afef2ffffff26f7f236f66fbbffbffffffff6fef62af6262af626a2f",
  "66e7fff3fbff737fffffffff737abfeee66f62f22f62ebff73762fe7666f6ff6ff6f604f44f19f51f45f46",
  "f11fdfff8f42f08f4fff4f44f59ff1f2ff62f00f49ffff51f45f54f44f42f00ff0f81f50f3bff7f44f44f0",
  "0f4ffccfccc55f55d45f44f44fcf44cf445ccfcccddf55d57ff55fff66e44f546fff557fff44e44f46ffcf",
  "cccc5f54466fe76ffffff44f4f4d5ffff13ff1f11ff1f11ffff5dff5f19ff1f9fff5f51ff1fffff3f91ff1",
  "fffff1f51ff5f55ffff13ff1f91ff1f3fff7ff5ff5f11ffff0cf64f39f51f0ff40f88fcff1df51f08f40f9",
  "8f44ff9ff1f6ff66f2af62ffff55ff9f46f4cf46f0ff40f89f54f2afeff4cf44f08g10/55f55d45f4cf46f",
  "cfd4cf444ccfcccc4f44c55ff556ff66644f444fffddfffffff64f46f44f444d5f55566fe7fccfcef44fff",
  "58cf45099ff9989f41f48fef008f410f8ff108ff4f85dff5d2ff67f08f410fff513ffffffccffff4cf4f48",
  "9f5102aff724cf45f0ff4f044f6c555f5fd57f5ff64fcf74cf6c54cffcfe7f6ef55ffd56ff6e744f4d5fff",
  "ddg13/44ffcff5f5cde6feff46f4cf44f4f5g108/"]

/-- Packed bitset 45 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask45 : Nat := sunMask% [
  "f6f640f1f71923f62fffffff08f6000cf602f8fec8ffffff2ff62240f710fff71301f66244f62f04f602ff",
  "ffff22fe7366f66f00fff80ff5f011f5f901f5ff01fdf498fdf8fcf5f080f7f851fff12ff7f2f8fdf9fff5",
  "f701f5f244f5ff00f5ff8ffff0f2fff244f5ff45f5f445f4f011f5f923f7ff8ffcf829f4f1ffffff85f5f8",
  "51fff3affefa01f4f0fffdfb01f6f245f4ff01f4f1a3f7f2affefa45f4ff01f4f00df46119f53989fcaf18",
  "fcf0faf62208f42089f4685fff33affeaa0ff420fff533g12/08f4208ff5ff2afe724cf46f19f5f1f4ff44",
  "55ff5d65ff4ff6fff6fcfffcfcfff4d4ff4cddffddffffff44ff4fffff5755ff4666ff6f44ff44e7ff67f6",
  "ff7644ff4f44fff424f458f3f51921f4ff20fdf8fff41a28f418a0f45f75ff5f2ff63af0f438fff53b21f4",
  "5effffff20f518f1f51822ff7a64f45f64f5fc04f4f211f5fb01f4ff11fdf3fcf4f608f4f280f4fa71fff3",
  "2ff6f200f4f3fff5f3f5f4f644f4ff00f4f681f5f277fff755f5ff00f4f2cff640fff73bfff60fcffef0cf",
  "f740cff602cff748dfff1feffeaaefff32ffffffcff642cff62fffffffcff700effe72fff64fcff7f266f6",
  "6233f73ff3f73f67fef66ef666aafeaaa2f6fa73ff33fff6f222f622fff77323f67267f66f22f662a7f722",
  "22fe7276f66f22f6f226f66233f73b23f62f22fef22ef6623bf733a2f66effffff2ff62233f737fff73323",
  "f666ffffff22f623a3f72226fe7266f66f22f6f234ff40f5f55931f54fffffff38f7417ff445b0f45f73ff",
  "733ff662fffffffff55331f64274f46fffffffb1f54032fe7276f45f30f4f0g108/3ff6633ff73bfff62f2",
  "ffef3fff6232ff62faff66bffffff2ff62f2ff62fffff332ff6636ff6ffaffeabaff7232ffe736ff66f2ff",
  "6f344f44011f51903f60f26fcf008f50008f401f0f44851ff1f2ff72200f400fff51305ff424ff42f02f40",
  "f91ff4023fe7a44f45ff0f4f136f662ffffffabfeef22fef26ff6672af662a2f66a73ff73ffffff22ff72f",
  "ff773f7f66f66f66f22f66fa3f76222fef2ffffff26f7f236f66fbbffbffffffff6fef62af6262af626a2f",
  "66e7fff373ff737fffffffff737abfeee66f62f22f626bff73762fe7666f6ff6ff6f604f44f11f51f45f46",
  "f11fdfff8f42f08f4fff4f44f51ff1f2ff62f00f41ffff51f45f54f44f42f00ff0f81f50f33ff7f44f44f0",
  "0f4ffccfccc55f55d45f44f44fcf44cf445ccfcccd5f55d57ff55fff66644f546fff557fff44644f46ffcf",
  "cccc5f54466fe76ffffff44f4f455ffff13ff1f11ff1f11ffff5dff5f19ff1f9fff5f51ff1fffff3f11ff1",
  "fffff1f51ff5f55ffff13ff1f91ff1f3fff7ff5ff5f11ffff0cf64f39f51f0ff40f08fcff1df51f08f40f9",
  "8f44ff9ff1f6ff66f2af62ffff55ff9f46f4cf46f0ff40f89f54f2afeff4cf44f08g10/55f55d45f44f46f",
  "cf54cf444ccfcccc4f44c55ff556ff66644f444fffddfffffff64f46f44f444d5f55566fe7fccfcef44fff",
  "50cf45099ff9909f41f48fef008f410f8ff108ff4f85dff552ff67f08f410fff513ffffffccffff4cf4f48",
  "9f5102aff724cf45f0ff4f044f6c555f5fd57f5ff64fcf74cf6c54cffcfe7f6ef55ffd56ff6e744f4d5fff",
  "ddg13/44ffcff5f5cd66feff46f4cf44f4f5g108/"]

/-- Packed bitset 46 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask46 : Nat := sunMask% [
  "f6fff6fffffff3g16/2efff2fbfffaffffff6ffff673fff3fffffb2ffff2eeg16/33fff3ffffffbbfffb6f",
  "ffff7g11/2ffffeg11/aeff7feffffffeffffefffffffff7ff6ffffaeg11/bffffbfffffffff7fffff7ffe",
  "ffffefffffdfbffffaffffag12/affff8fbfffbeffffeabfffffffffbeffffaeg11/bbfffbbffffbffffff",
  "fbfff96ffce77ff7fff9fcaf38fcf2fffffff8fcf6a9f4faffff73effeeefff6a2fff5g20/bff5ffffffff",
  "fdf57fb9f7f3f6ff4f75ff5df5ffcffefff6fffffffefff6f5ff4cfdfffdffffffeeffffffff5f7fff46g1",
  "3/7fff7fffffff5ff7ff5fff566ff5ff7f75dffffff24fffaffffffaafe9ca1fe7ffdfffffff6fff2f67af",
  "ff73b6ff75eg13/5f79db3ff7bf7g11/6fcf67ff5fff5f4ff33g10/b8fff3a9f5fafbfffbfffffff3f7f3f",
  "ffffffff5f6fffdfffffffff1f5fbf7fff7fdf5fffff5f7fffe4efffffffff60ffffff7g10/0ffff748fff",
  "ffffffeeeffff33g10/42ffffag10/7b3ffff73fffffffff7g111/6ff66g12/66fff6ffffffbbff33a3ff6",
  "effffff6fff6633ff37ffffbbafff66g12/bfffbf37ff77ffffff33fff3fefff6f7f7fff3f7g14/7ffff7b",
  "bfffffbffff7ff6f7g17/6g12/bff7f7b3fff7ffffff33f7f7g219/ee6fffddg10/cg11/c83fffcffffffb",
  "fffffe6fffef2fffd93ffffd2fffcag11/d7fffffbfffdfffffff377g16/bffffbffffffbbfffbfffffffb",
  "fffbffffff73ff73fffff7g36/b7fff376g28/2efea6affeeeffffbg17/37affffeeefeefffffffbfffb77",
  "7ff77f7ffff7fffffe6fc4ffdf55ff5ff6fb1fdffffffffbbfcfffdffcff9ff3feff66fb2f6fffff59ffff",
  "fffeeffefffffffb9fd9fbbfffff5f57fb1ffffeefdfefdfffffffdffecfcfcg13/dfffdfffffffffefefe",
  "fffefffdfffffdg56/bdg10/bdffffbffffffdffbfffffffbg18/dg11/dg11/dfffffdg11/df55ffff50fb",
  "afcfffffffffafc0ff9f46ff9ff3feff66faaf62ffff55ffff5ffedfeeffffffff9f7dfbbfffffff57fb9g",
  "10/75fffdf5f4fff6fffdffffffecfcccf5f55ffdff756fff6677f7fffffddfffffffeefeeg20/dfdff7df",
  "ff5fffd57fffffff9ff9ffdfff5g15/5fdfdff7d7ff77ffff73bfff51bg19/9f5d17bff73fdfdff7ff5f1g",
  "216/"]

/-- Packed bitset 47 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask47 : Nat := sunMask% [
  "g13/3g17/efffffbg10/6g17/ag23/37g10/bfffff6fffff7g11/3g17/eg35/eg11/bg131/6g12/9ffbf7d",
  "g16/a9g10/efffeg44/dff7fbdfffff6fffff5ff7ff5ffeg14/efffff5ff6g29/6g26/5fffff5ffff66fff",
  "ff7ff7fffffff77g16/abff7g25/efff7g17/bffffffff7g11/6ffff7ffffff7ffff37g11/ag11/bg41/7f",
  "ffff7g32/0g17/0fffff7g29/6fffffag11/bfffff7g122/eg16/77g11/bff7fafffefffffff6fff6g13/a",
  "fffeg19/37ff7g20/7fffffbg22/bbfffffbffff7g35/bffffff7g341/7g16/bg12/bg11/bg58/bg36/eff",
  "efefffefffffbg19/efffffeeffeg13/77ff7g14/7g17/7g26/7g53/7g233/5fffff0g14/aff0ff9ff6ff9",
  "g28/edg11/9g14/7ffdg10/7g27/cfffff7fffff7f6fff7g19/efffeg47/9g29/7fffff7g271/"]

/-- Packed bitset 48 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask48 : Nat := sunMask% [
  "g327/dfffffffffdfcafbdfdg26/efffeeg48/b9ffffffff6fffff7dffffeffffff7g16/6g23/7g24/7g17",
  "/7g111/dff7ff5fffdf4ff3g12/8g11/bg41/dg11/df7g23/78g17/cffff7eg29/e6ffffag11/bffffff7f",
  "ffffffff7g128/7ffff7g16/efffffff6fff6g17/66g12/bfffffbg16/7g48/7g22/6g23/7g11/7g255/eg",
  "25/7fffff7g35/77g17/bg12/bg11/bg58/bffff77g32/efeg10/bg24/effffeg12/7g126/effdfffdffff",
  "fffdg37/eg169/df55ffff5fffffdfffffffffafc8ffff47ffdfffffff66g11/5g20/9ffdg10/77ff9g10/",
  "7dfffffdf4fffffffdfffffffcfcccfffd7ffdff75g16/dg11/eg20/dfffffdfff7g13/9ff9ffdfff5g19/",
  "dff7ffff7g36/d7fbfffffdfffffff7f7g216/"]

/-- Packed bitset 49 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask49 : Nat := sunMask% [
  "g13/7g27/effffff7ffff6g17/efeg16/77fff7g228/7ffdf7fffffffdfdff7dfdf7g23/7g39/dg11/7fff",
  "df7f7fffffff5fffffdfffffffff7g17/cg47/7fffffffdfffff5fff76ffffff7f7fdfffffff5g15/cfdfe",
  "g11/6g17/7feg17/df7fffff7g13/cfe7ff5fffff4ff7g20/dfeg33/dg23/7g23/eg25/dfffffffffefeg1",
  "7/eg15/7fffffff7fffffffff7g115/6g12/77fff7g24/7ffff6g49/7fff7fffff6f7g40/7ffff7g17/eg1",
  "9/7fff7fffffff7fff7g221/efffdg29/cg31/efffcg32/7g102/7fff77g70/efefeg13/77ffff7g15/dff",
  "fdf5fffffffffdfdg15/dg13/6g21/eg23/df7fffdffffeffdfffdfffffffdg37/eg193/eg19/eg62/75ff",
  "fdf5fffffffffdfffffffcfffcfdfdfffffff7g27/eg21/dfffffdfff7g39/dfdffffff7ff7g35/df5g17/",
  "7g216/"]

/-- Packed bitset 50 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask50 : Nat := sunMask% [
  "g13/7g40/77g17/eg16/77g142/eg17/eg35/eg48/dffff7g84/dg11/5ff5ff7ffdg23/dg13/eeg14/5g14",
  "/7g11/dff7ff5g11/7ff5fffffffe4g10/efffdfeg18/7g10/efff5g23/7ff7g16/7g11/7g17/eg335/7ff",
  "f7f77g34/77ff7fffffff7g12/7g83/7g10/77g382/77g47/7g34/eg35/efffffeeg16/7g11/7g15/7ffff",
  "ffff7g26/7ffffffffeg16/eeg23/7ff7g242/eg11/eg22/eg17/eg42/5fffff5fffff6g10/eeffdffdffd",
  "fffff7fffff7ff7g16/eeg23/dg26/dg29/7f7fff7g49/7g221/"]

/-- Packed bitset 51 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask51 : Nat := sunMask% [
  "fffffffdfffff3g77/3fffff6fffff9g220/7ffdff7ff7ffbdfdff3ffdfffffffff9g10/7ffff7g36/bffd",
  "ffffffff7ff7ffb9f7f7ffffff7ffffdeg10/7g17/cfffffdg36/effff7g17/67ffffff7f7ffffffff3g12",
  "/efefffff6ff75ffff6ff6g33/1f7fff7ffff64feffe5f7ff6fffff7fffff21ffff3g12/8fffefffffef5f",
  "fffeffffeg11/7fffff7fcg10/abfff677ffff7dg45/efff7fcfffffffffefeg17/6g15/7fefffff7fff6f",
  "ffff7g133/7g15/6fefffffffffef6g15/7f6g13/3f7g15/7f7f67ffffff7ffff77g34/7ffff7g17/7g18/",
  "77fff7fffefff7fff7g219/dfffff5g29/cg11/7f7g17/7fffcg13/7fffffffff6fffff7f7g23/7fffffff",
  "afffefffffffbg21/7fffffffffefffffffff3g17/7f7f77g32/efeffffff7g26/efefffeg11/7f77ffff7",
  "ffffffeffff6g108/effdff75f7ff6ff5g15/dfcfcfff5fd77fff5fffffeg11/7fff6fffffcffffffffedf",
  "5f67ffff7g24/b9g17/9g11/9g29/dg11/9ffffbg12/9g118/75fffd65f4ff7ffdfdfffffffcfcfcfff4fe",
  "75fffdg25/efefffffffffdfdffffffffecfeffe7fff7g12/ag22/cffffff7fffff6g16/7g18/affff6fff",
  "fff6fffffaffff6effffffdfdfdfffdfffffdfffffffffcfffffffefffdfffdeffeg33/dg11/efeg116/"]

/-- Packed bitset 52 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask52 : Nat := sunMask% [
  "g327/dffffffffbffdffbg12/bg70/bbg10/7ffffdg11/7g23/dg41/7g17/77ffffffff7ffffffff3g20/7",
  "ff7ffffffff6g62/7fffff6fffff7g12/bg115/7g11/efeg17/6g23/7fffffffff7g133/7g29/eg17/6g35",
  "/77g11/7g35/7g46/7g231/dfffffdg29/dg31/7g35/7g31/bg11/bg63/7g42/7g26/efeg17/7g126/effd",
  "g11/dg37/eg15/eg269/4fffffdfdfffffffffdfdfff5fffffffdg59/7g35/dg53/7g17/7g216/"]

/-- Packed bitset 53 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask53 : Nat := sunMask% [
  "g336/bg89/bbg10/7ffffdeg28/efffffdg59/6g51/eg56/6fffff7fffffefffff7g29/effffeg35/67g58",
  "/eg29/eg23/7fffffffff7g133/7g29/eg53/67g47/7g41/7ffff7g317/7g15/7f7g23/7g81/7f7g216/ef",
  "fdff7ffffffffdg26/7ffff7fffffeg15/eg14/effff67ffff7g348/eg35/6g35/effff6ffffffefffffeg",
  "14/dfdfffdg31/dfffeg47/eg116/"]

/-- Packed bitset 54 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask54 : Nat := sunMask% [
  "g13/bg77/3g11/bg220/7fffff7ff7g32/7ffff7g54/bbf7f7ffffff7g100/67ffffff7f7ffffffff7g23/",
  "77ffff7ff6g39/7g34/7g24/7g29/eg16/77g67/efeg17/eg23/7fffffffff7g133/7g27/ef6g15/7feg31",
  "/7f7f67ffffff7g40/7ffff7g36/77fff7fffffff7fff7g225/7g95/7g107/7f7g216/efffff7g35/7ffff",
  "7fffffeg15/6g20/7ffff7g660/"]

/-- Packed bitset 55 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask55 : Nat := sunMask% [
  "fffffffdfffff7g77/7g11/dg220/7g17/7g23/7ffff7g48/7ff7fffff7f7ffffff7g16/7g65/7g17/67ff",
  "ffff7f7ffffffff7g23/77fffffff6g33/5fffff7ffff77g16/7ffffffdffff7g12/dg11/7g46/77ffff7d",
  "g61/efeg17/eg15/7fffffff7fffffffff7g133/7g27/ef6g15/7g15/7g17/7f7f67ffffff7ffff7g35/7f",
  "fff7g36/77fff7fffffff7fff7g225/dg43/7g21/cg31/7g103/7fff77g41/7g26/efefffeg13/77ffff7f",
  "fffffeffff6g108/effdff77f7fffff5g26/77fff7fffffeg15/6g15/df5f77ffff7g371/dffffff7fffff",
  "7g40/7ffffff7g10/7g216/"]

/-- Packed bitset 56 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask56 : Nat := sunMask% [
  "777g10/20fff400fff889fff000fff889fffffffff988fff232fffffffff000fffc80fff311ffff32fff15",
  "fffff8ffffbddfff667fff111ffff00fff444fff020fff040fffcedfff000fff988g10/46fff000fff400f",
  "ff355fff222ffff51ffff01fff351fffe6ffff91bf9ff08f8f80af8f80ff8f808f8f8f9f8f8f8fbf988fcf",
  "b3afafc4efcff0af8fc0cf8ff19f9faaffaf9dff9ff0ffcff59fff667fff111f1ff82f1f400f0f000f0fff",
  "ffff889fcf408f3f10ff4ff3ff3f44efff9c8f8f400f4f331f1f222f3fd51f5ff45f4f351fff667fff91ff",
  "1ff88f8ff00f4g13/a89f8f100f3ff00f5f232fff446f4f444f4f402f0ff15f1f322f2f153f1ff41f4ff51",
  "fff667fffb13f1ff46f6fa42f0ff02f0fafbf8faabf8f646fff302f4f232f2ff57f5f202f0fe02f8f3fff1",
  "f3f2f2ffffffff03f4f353fff667fff131f1fff4f4f020f1ffa2f4f020fff8fff8f020f3f9a8fcf333f3ff",
  "fffff131f1fffffffb31f3f33bf3f575f5ff3ff4f3f3fffef7fffdf1f1fff0f0fdf0f0fcf0f4fef0f0fdff",
  "f9fcf0f3fdf1f5g13/cf0f0fff2f2fffff1fef2f2fdf5f1g13/667fff733f3fffffff400f0f440f8ffffff",
  "fe89f8f400f3f500f6f633f2fc66f4f400f0f62af2ff11f1f733fbf55ff3ff21f4f759ffffeffff115ffff",
  "fffff444fff200fff11g10/180fff5f4fff232fff446fff000fff44ffff311ffff22fff151ffff41fff373",
  "fff667ffff11fbfffffff00ff8f000f8f1f0f8f88df8f008fbf940fcf232fafc4ffcf010f8fff1f8ffffff",
  "f236faff71f9ff2ffef755fff667fff331f1ff31f9f820f0f062fff131f1faa9f8f223f3f128fff333f7f4",
  "66f4f232f2f420f0f331f1ff33f3f373f3ff29f6ff71fff67ffff111f3ff10f0ff54f4ff10f0f1f0f0f999",
  "f9fff0f3fb3ff6f232f2f456f4f810f0g13/232f2fb73f3ff55f5f351g10/ddf5ffe6ffff6ef7ffffffff4",
  "4f5ffcdfdff44f7ffc4f5ff76f7ff66f7fff4f5fff4f5ffdffdff66f7ff55f5ffc5f5ff55fff66ffff139f",
  "fff89faf249f8f0fdf0fc89fffccdfcf009f3fffffff23bf2f44ff4fffffff44df4fb99f9fffffff5dbf9f",
  "ff9f4fb59fff777fff1f1ffff11f1ff00f0f000f0f002f0fffffff000fbf100f4f23ffff6f6f6f80ff2f40",
  "0f2f311f5fffffff151f1ff01f4f351fff667fff111f3ff00f2f000f2ff00f2f111ffff8dfaf282f3f100f",
  "ff232faf5c6f6fffffff444f6f393f3f222f2f1d1f3ff01f6g223/eeffff9bff1fffff0f88ff1f8dff0ff8",
  "ff0f88ffaf88ff3fffffffabff2fccff4faaffffccff4fb9ff1faaff2f9fff1fffffcfbdffff66g11/11f9",
  "fffffff000f0f022f8ff99f9f000f3f100f5fbbafaff57f5f988fff400f0f311f1f333fff15ff1ff01f4ff",
  "fffff667fffd13ffff04f8f400f8f400f0fffffffcf9f8f400f3f514f4fefaf2f44ff4f406f0f400f4f71f",
  "f9ff22f2f573f1ff0ffff751fff77ffff131fffffffff1b1fff131fff135fff9bbfff133fff13g10/577ff",
  "f333fff57dfff331fff333fff9f9ffff73fffbf9g111/"]

/-- Packed bitset 57 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask57 : Nat := sunMask% [
  "777g10/20fff400fff889fff000fff889fffffffff988fff232fffffffff000fff480fff311ffff32fff15",
  "fffff8ffffbddfff667fff111ffff00fff444fff020fff040fffcedfff000fff988g10/46fff000fff400f",
  "ff355fff222ffff51ffff01fff351fffe6ffff91bf9ff08f8f80af8f80ff8f808f8f8f9f8f8f8fbf988fcf",
  "b3afafc4efcff0af8fc0cf8ff19f9faaffaf9dff9ff0ffcff59fff667fff111f1ff82f1f400f0f000f0fff",
  "ffff889fcf408f3f10ff4ff3ff3f44efff9c8f8f400f4f331f1f222f3f551f5ff45f4f351fff667fff11ff",
  "1ff88f8ff00f4g13/a89f8f100f3ff00f5f232fff446f4f444f4f402f0ff15f1f322f2f153f1ff41f4ff51",
  "fff667fff313f1ff46f6f242f0ff02f0fafbf8faabf8f646fff302f4f232f2f757f5f202f0f602f8f3fff1",
  "f3f2f2ffffffff03f4f353fff667fff131f1fff4f4f020f1ffa2f4f020fff8fff8f020f3f9a8fcf333f3ff",
  "fffff131f1fffffff331f3f33bf3f575f5ff3ff4f3f3fffef7fffdf1f1fff0f0fdf0f0fcf0f4fef0f0fdff",
  "f9fcf0f3fdf1f5g13/cf0f0fff2f2fffff1fef2f2fdf5f1g13/667fff733f3fffffff400f0f440f8ffffff",
  "fe89f8f400f3f500f6f633f2f466f4f400f0f62af2f711f1f733fbf55ff3ff21f4f759ffffeffff115ffff",
  "fffff444fff200fff11g10/180fff5f4fff232fff446fff000fff44ffff311ffff22fff151ffff41fff373",
  "fff667ffff11fbfffffff00ff8f000f8f1f0f8f88df8f008fbf140fcf232faf44ffcf010f8fff1f8ffffff",
  "f236faff71f9ff2ffef755fff667fff331f1ff31f9f020f0f062fff131f1faa9f8f223f3f128fff333f7f4",
  "66f4f232f2f420f0f331f1ff33f3f373f3ff29f6ff71fff67ffff111f3ff10f0ff54f4ff10f0f1f0f0f999",
  "f9fff0f3f33ff6f232f2f456f4f010f0g13/232f2f373f3ff55f5f351g10/5df5ffe6ffff6ef7ffffffff4",
  "4f5ffcdfdff44f7ffc4f5ff76f7ff66f7fff4f5fff4f5ffdffdff66f7ff55f5ffc5f5ff55fff66ffff139f",
  "fff89faf249f8f0fdf0fc89fffccdfcf009f3fffffff23bf2f44ff4fffffff44df4fb99f9fffffff5dbf9f",
  "ff9f4f359fff777fff1f1ffff11f1ff00f0f000f0f002f0fffffff000fbf100f4f23ffff6f6f6f00ff2f40",
  "0f2f311f5fffffff151f1ff01f4f351fff667fff111f3ff00f2f000f2ff00f2f111ffff8dfaf282f3f100f",
  "ff232faf5c6f6fffffff444f6f393f3f222f2f1d1f3ff01f6g223/eeffff9bff1fffff0f88ff1f8dff0ff8",
  "ff0f88ffaf88ff3fffffffabff2fccff4faaffffccff4fb9ff1faaff2f9fff1fffffcfbdffff66g11/11f9",
  "fffffff000f0f022f8ff99f9f000f3f100f5fbbafaff57f5f988fff400f0f311f1f333fff15ff1ff01f4ff",
  "fffff667fff513ffff04f8f400f8f400f0fffffffcf9f8f400f3f514f4f6faf2f44ff4f406f0f400f4f71f",
  "f9ff22f2f573f1ff0ffff751fff77ffff131fffffffff1b1fff131fff135fff9bbfff133fff13g10/577ff",
  "f333fff57dfff331fff333fff9f9ffff73fffbf9g111/"]

/-- Packed bitset 58 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask58 : Nat := sunMask% [
  "g19/6g11/26fffbbbg10/aaffff33g16/eefffbf3ffff7g11/affffbg120/9bfbffaafaffeefef99ffffdf",
  "8faf9f9fbfdf8ffff8cfffffefffddefefffffafdfcffffbffffffffbffdffbff8ffefff9g226/b7f3fff6",
  "fffeeefffffffffefffffabffffff7ffffb3f7fbf2fffffff7fef6f7febbfffffffffbfffbffffffffb3f7",
  "fbg12/33f1fff7f7ff26ffffe6ffff60g10/20f7fff8fcff77g11/1f9ffffffff77f7ff7ff3ff75fdffbff",
  "6fff3g11/7f7fff3f0fff7fbfef1f7fef1f0fffffbfff1f7fdfbfdg15/3f3fffbfffffff3fefff2fffffbg",
  "32/3g17/9ffffd1ffffd5fffff7ffffdg12/bg11/3ffffdg12/5g11/77fffffffffeeefffb5fffff7g10/d",
  "cffffdf4fffbfffffcc6fff8f8fffffffffb7fffff7g12/5fffffbg10/51fffffffffafffffbfffffffcff",
  "fcfdfffd88fffd41fffffffffccffff9f1fffff3fffffffffaffffff71g10/55g10/35ffffbfffffbfffff",
  "66ffff75ffffbdffff27ffff3effff77ffffeg11/24ffff37ffff7fffff77ffffadffff75fffffffffd55g",
  "10/76ffff76fffdfcffffddfffff4g11/6fffcdg22/e7fffff7fffff55ffff5g11/ddffffe7ffff6eg10/7",
  "df7ffddffffecffffeff7ffffffffe6fffff5f5fff6g10/6fffff55fdffe7f7ff55fffffffff9b9ffff9bf",
  "afbfffaf9fdfefffffffdddffffd9f7g11/affdff7fffffffdddfffbbbfffffffffddbfbfffbfeffd9g16/",
  "13f9fffffbf99ffffd37f9fffffffd13ffff93fdfb3ffffff7fffffffbfd9bg15/b77fbff13fffb53g17/7",
  "f7fff7fffff5f7fff7fffffdfffff7f7fff5fffff7fffff7g11/7g17/5fffffdg231/bbff3fffff0fbfffb",
  "f9dff7ffeff0fabfffffcff7fffffffbbffafeeffdfaffffffeffffbbfffffeff2f9fff9fffffefbdg18/7",
  "fffffffffcf0f6fcf2f8fff9fdfffffffdf0f7fbfbfbfff7f5f9f8fffffffffbf3f3fffffff9fff9fff1f6",
  "g14/7fffff7ffffefffeff6ef6g13/e6fffff7ef6fffefffeeffefffeffff7g11/6ffeff7fffff6fffff7g",
  "220/"]

/-- Packed bitset 59 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask59 : Nat := sunMask% [
  "g19/6g11/76g17/afffffbg16/eefffbg161/b9ffffff8fafffdfbfffefffffcfffffeffffdefffffffag1",
  "7/bffdffbg236/bff3fff6fffeeefffffffffefffffabg28/ef6f7fefbfffffffffbfffbfffffffff7f7g1",
  "4/33f1fff7ffffaeffffe6ffff7g11/7ffffff8fdg15/1g10/7fffff7ff3ff7dfffffff7g15/7f7fff3g11",
  "/1f7fefbfag33/3f3fffbfffffff3g140/7g16/b5fffff7g11/cffffffcfffbfffffecg16/b7g35/7bffff",
  "fffffafffffbfffffffefffeg13/bfffffffffeeg12/bfffffffffaffffff7bg22/bfffffbfffffbfffffe",
  "eg16/effffffeg10/eg11/aeffffbg36/5g11/6fffff6g17/eg11/eg27/eg37/7ffff7g11/7g20/7ffffff",
  "fff7fffff7f7fff6g10/7g28/bbfffffbbfffffffffbfdfefffffffffdffffdg14/affdff7g26/dbg28/bb",
  "g10/9g17/dg10/bbg14/bg26/dg24/7fffff7fffff7f7fffffffffdg11/5g23/7g17/5fffffdg232/bg17/",
  "dff7g31/efffdfeffffffefffffbffffffff3fffff9g27/7g11/5fffef6fcfffdg11/4g11/7fdfffcg25/d",
  "g20/7g10/effffff6ef6g13/eeffffffef6fffefffeeffefffeffff7g11/6ffeff7fffff7g226/"]

/-- Packed bitset 60 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask60 : Nat := sunMask% [
  "g19/6g11/7fffffbg11/afffff3g17/effffbg18/effffbg120/9ffbffffffffeffffbfffffffffafbg12/",
  "8g11/dffefffffaffffffffbffffffffbffdffbffcffeg230/bff3fffffffeeg10/efffffabg11/bff7fbf",
  "ffffffff7fefff7febg10/bfffbg11/7fbg12/3ff1fffff7ffag11/7g11/bffffffffcff7g14/9ffffffff",
  "7ff7ff7ff3ff7ffffffff6g17/7fffff0g11/7fffff0g35/3g23/bg32/3g17/bfffff9fffff5fffff7g29/",
  "bg29/7g16/bffffff7g11/cg10/bfffffecg16/b7g35/7g10/afffffbg11/effffffafffff6g11/eg22/bf",
  "fffff7g23/bfffffbfffffbg17/bfffffbfffffbg11/eg11/afffffbg17/eg137/7g11/7ff7g17/7g17/7g",
  "14/7g17/7g10/bbfffffbffffbfffffbg18/dg17/dff7g26/dg11/dg17/5g20/dffffffff9fffff9ffdfb3",
  "g14/bg20/7g10/b5g20/7g11/7g302/bffffffff0g11/7fffff0ffbg22/efffdfeffffffefffffbfffffff",
  "f3fffff9ffffffffdg34/efffcfffffdg23/dg29/dfffffeg35/7g23/7g271/"]

/-- Packed bitset 61 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask61 : Nat := sunMask% [
  "77g11/3g16/2afffffbg11/affff33g16/eeffff3g11/37g10/bfffff6fffff3ffffffbffff6g11/3fffff",
  "efffff6bfffffbg16/2fffffebffff7fffff3bg28/b1fffff3ffffbg11/bbffffbg12/8ffffb3g17/cffff",
  "f1ffffbbffffbffffff5fffff5ffff6g12/9ff9f7fff0g13/a9ffcf6fffff78ff4fffffbfffffffbfff9ff",
  "8g10/3bff3ffffffffdffff3dg112/66ffffb3ff3fffffffe6ff7fffffffafffbfabffff66fffffaff7f23",
  "ffbfffffff6fff7ff3ffff3fff3f3fff3ffffffff7ff7ffffffff6ffff3fff9fffffef33ff9fffffff2aff",
  "ffafffcf62ffbffaffcf33ffbfffffff3fff9ffffffff7fffff7ffbff7g10/3g21/0fffff5g11/0fffffdf",
  "ffff3fffff5g17/0g11/dfffff3fffff7g13/77ffff7fff3fffffff71ffbg14/9ffff71ff3f79ffff73ffb",
  "fffffff7fffff77ffffffff3f77ffbf77ff7fffff7ffffffffeffff33g10/eeg10/bg12/affff7fffff3g1",
  "1/eg11/33g10/37g10/3fffff66fffff5g10/28g10/3fffffa9ffff70fffffcg34/3ffffff7g10/77g242/",
  "7g11/7g17/7g17/7g17/7g11/7ffffffff7ffff33fffff9ffffbdffdffffffff9fffffdfffff9g10/73g16",
  "/75ffffb9ffdg19/b5g10/3ffffff1ff9ffcff8fffffff68ff8fffffff70ffbf79ffdg13/afffafe8ffff3",
  "1ffdfffffff77fffff5ffff3fffff66ffff3bff3ffbff6f22ffafffffff3bfffffbffefeaff3ffaffff2bg",
  "16/66g10/33ffbf3ffffff7ff7g229/bbff3fffff0fbaff1ffffffff8ff0fa9ffefe8ffbfffffffabffaff",
  "fffffafffffecffffb9ff1ffbff3fbfff7fffffffbdg34/6fffcfffffdfffffff7fff5g25/7fff7g17/7ff",
  "fffff7g15/9f7fffdg19/7fff3f7fff5fffffbg19/7fffffffff3g13/7g221/"]

/-- Packed bitset 62 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask62 : Nat := sunMask% [
  "g31/bfffffbg11/afffff3g22/bg23/bg120/1fffff3g17/bffffbg12/8ffffb3g23/3ffffbfffffbfffff",
  "f5fffff5g20/bfffffag13/afffffefffffffff4fffffbg11/9g31/bg120/bff3fffffffeeg10/efffffab",
  "ffffeefffffbffffbg11/efff7ffbg10/bfffbg11/7g17/9ffffffffbg23/affffffffcff7g14/9fffffff",
  "f7fffff7ffbff7g32/0g17/0g11/7fffffdg17/0g17/7g38/3g17/bfffff9fffff9fffff3g35/7g22/bg36",
  "/eg10/bg23/b7g35/7g10/aag16/effffffafffffeg34/bffffff7g266/7g17/7g17/7g29/7g14/bfffffb",
  "ffffbg24/9g29/dg29/dg17/5g20/dffffffff9fffff9ffdg17/bff9g17/7g10/bg21/7fbfffbg23/7g37/",
  "bfffffbg240/bff3fffff0ffbffbg11/0ffbfffff8g29/cfffffbffffffff3g14/dg34/efffcg17/7g29/7",
  "g17/7g59/7g271/"]

/-- Packed bitset 63 in the quad geo2r09neg y certificate. -/
noncomputable def certificateQuadGeo2R09NegYMask63 : Nat := sunMask% [
  "f7g11/3g16/6afffffbg11/effff33g34/3g11/bfffff7fffff3g11/6g11/7g41/eg11/bg29/bbfffffbff",
  "ffbg12/bffffbg12/effffbbg17/eg10/bbffffbg33/bf7fff2g13/abg11/effefffffbg14/9g23/dffffb",
  "g113/76fffff3ff3fffffffe6ff7fffffffefffffabg11/effff63g10/efff7ff7g14/3g11/7ffffffff6f",
  "fff3g11/bbg10/7ag11/bg10/33g29/7fffff7g32/0fffff5g11/0g11/7g23/5g17/3fffff7g127/bg41/7",
  "fffff3g60/7g22/7g12/bfffffeg34/bffffff7g341/7g16/bdffdffffffffbg11/9g10/73g16/75g29/5g",
  "10/3g23/6fffeg31/eg23/77g16/77ffff3bff3fffff7f3bffbfffffff7bg11/bff7fffffff3bg16/77g10",
  "/bbffbf3fffffffff7g230/bff3fffff0ffag11/aff0ffbfffff9g10/ebffag14/cg11/bff3g14/dg34/6f",
  "ffcg13/7fff7g47/7fffffff7g15/bg29/7fffff7fffffbg29/7g235/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R09NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R09NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R09NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R09NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R09NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R09NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R09NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R09NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R09NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R09NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R09NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R09NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R09NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R09NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R09NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R09NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R09NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R09NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R09NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R09NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R09NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R09NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R09NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R09NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R09NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R09NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R09NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R09NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R09NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R09NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R09NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R09NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R09NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R09NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R09NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R09NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R09NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R09NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R09NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R09NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R09NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R09NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R09NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R09NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R09NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R09NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R09NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R09NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R09NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R09NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R09NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R09NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R09NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R09NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R09NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R09NegYMask55
private noncomputable def m54 : Nat := (sunMask% ["g2592/"])
private noncomputable def m55 : Nat := (sunMask% ["g2592/"])
private noncomputable def m56 : Nat := certificateQuadGeo2R09NegYMask56
private noncomputable def m56c0 : Nat := certificateQuadGeo2R09NegYMask57
private noncomputable def m57 : Nat := certificateQuadGeo2R09NegYMask58
private noncomputable def m58 : Nat := certificateQuadGeo2R09NegYMask59
private noncomputable def m59 : Nat := certificateQuadGeo2R09NegYMask60
private noncomputable def m60 : Nat := (sunMask% ["g2592/"])
private noncomputable def m61 : Nat := (sunMask% ["g2592/"])
private noncomputable def m62 : Nat := certificateQuadGeo2R09NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo2R09NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo2R09NegYMask63
private noncomputable def m65 : Nat := (sunMask% ["g2592/"])
private noncomputable def m66 : Nat := (sunMask% ["g2592/"])
private noncomputable def m67 : Nat := (sunMask% ["g2592/"])
private noncomputable def m68 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [6835, 95806, 64930, 33522, 120489, 63780, 17056, 44201, 135867, 108765, 193036, 63980, 188248,
    428, 70625, 63847, 173946, 176251, 22702, 120500, 59419, 87403, 167816, 59329, 28074, 24504,
    86176, 51104, 120770, 87421, 149931, 76916, 89692, 42068, 197577, 34200, 159758, 68432, 42224,
    43496, 34238, 108792, 44483, 112844, 39876, 197497, 96027, 187721, 25291, 25389, 160020,
    60325, 200666, 627, 207334, 112953, 91556, 201693, 44636, 17540, 50940, 118243, 33669, 8074,
    64257, 164038, 164075, 247342, 159084, 72804, 239191, 194699, 8113, 25536, 65329, 90877,
    172757, 209170, 1085, 64119, 17909, 189800, 41061, 73054, 145465, 86342, 89700, 184254,
    187693, 207344, 197520, 98920, 68129, 136744, 164026, 84601, 41239, 180097, 34472, 51432, 794,
    8395, 1320, 50997, 85677, 141279, 8062, 175011, 17959, 18905, 7262, 18546, 2323, 109554,
    81596, 127474, 84677, 175767, 80892, 81560, 155846, 89877, 180769, 61346, 78410, 167361,
    180793, 1542, 227422, 91882, 178404, 183259, 99465, 24404, 38807, 1727, 8566, 106670, 46589,
    106032, 189963, 26047, 106682, 138559, 195519, 101001, 84859, 134682, 164584, 81621, 127606,
    176670, 8631, 101075, 70890, 172838, 96474, 189201, 29786, 118776, 77964, 170259, 229709,
    1891, 66693, 121781, 120926, 203759, 71126, 120375, 180469, 51707, 45298, 156774, 1628,
    188800, 60891, 156789, 134669, 179860, 98184, 66759, 128919, 125557, 184900, 150549, 175597,
    96144, 207392, 146703, 151880, 206464, 9298, 52555, 184805, 195557, 99658, 170756, 117912,
    11487, 71322, 100304, 157486, 122069, 165069, 39204, 24461, 128870, 18776, 87479, 64598,
    138522, 130154, 211342, 102669, 85886, 84799, 51658, 9666, 180545, 79909, 99383, 225214,
    113848, 96259, 142134, 73382, 46106, 19991, 138403, 30045, 20150, 212493, 117845, 53712,
    183156, 170676, 189240, 102557, 89970, 151029, 26713, 203493, 150953, 211291, 11233, 105961,
    3348, 202041, 227278, 127888, 3448, 196960, 92925, 134796, 172989, 66555, 69344, 10441, 11500,
    115751, 54150, 194790, 53144, 173204, 114434, 53228, 115789, 73441, 10569, 93011, 10603,
    71658, 81278, 71338, 12063, 62045, 78377, 41615, 170667, 195584, 35728, 68682, 71365, 87496,
    90742, 18446, 76956, 204034, 198065, 60865, 66412, 155346, 80001, 140459, 93178, 60561,
    117821, 20027, 54344, 159822, 9445, 87840, 96551, 2349, 92657, 120038, 138197, 52748, 146949,
    33828, 164780, 213042, 212516, 106431, 147943, 20209, 34860, 182423, 121961, 115574, 136132,
    23110, 118542, 162980, 168064, 197993, 99059, 120101, 175330, 207430, 192610, 91001, 159143,
    173140, 88140, 87959, 26867, 185353, 24745, 26939, 99748, 53425, 44065, 54327, 190022, 99555,
    65470, 102742, 26145, 228029, 11080, 136656, 9490, 85869, 29861, 81976, 96806, 170529, 31391,
    92866, 90040, 35187, 190155, 29730, 3604, 61258, 29767, 54833, 232297, 242846, 74641, 138668,
    213364, 148063, 206032, 200258, 210947, 178549, 138768, 27118, 106850, 249888, 142563, 185572,
    55020, 109839, 188055, 12675, 207536, 207558, 195737, 55117, 198593, 157657, 168742, 228279,
    155158, 152452, 251424, 36181, 67188, 119442, 260830, 258219, 136156, 207657, 90330, 201362,
    27170, 204272, 160632, 254903, 207674, 210013, 206537, 128103, 110136, 126096, 207711, 207717,
    55499, 240442, 203727, 207743, 219495, 36465, 215160, 13256, 204305, 207760, 36596, 24875,
    126160, 30289, 177317, 88811, 185890, 28828, 192827, 231428, 251931, 4961, 152813, 141473,
    155268, 62574, 242354, 83562, 167517]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [116436, 146866, 200372, 107624, 110449, 47892, 242449, 116600, 118922, 158683, 181443, 214676,
    48053, 36812, 226669, 204518, 93678, 131439, 162809, 157925, 239344, 186114, 207916, 211463,
    163181, 21192, 225086, 143785, 247896, 261316, 207973, 158840, 197161, 263131, 199374, 207999,
    228487, 161068, 215767, 237870, 200413, 208019, 248621, 113100, 32914, 207150, 97061, 177546,
    194628, 123331, 131789, 208076, 208095, 139409, 197892, 156912, 191230, 37350, 119287, 48635,
    198415, 180631, 240668, 113279, 189113, 156042, 203593, 148459, 62825, 208106, 153448, 14677,
    249163, 202566, 199485, 180186, 206377, 113292, 117140, 111310, 67521, 56961, 153557, 223202,
    104522, 235054, 189347, 227778, 150784, 49058, 123696, 254045, 208268, 119151, 236347, 43258,
    249755, 192950, 183496, 132612, 205036, 208291, 37601, 104806, 254461, 174365, 239486, 218002,
    208305, 132676, 153834, 21601, 208348, 240703, 224983, 186680, 262081, 208377, 75957, 240746,
    186717, 259410, 196354, 70139, 206166, 208444, 196406, 169268, 208451, 240774, 161719, 6701,
    27668, 230232, 95066, 243089, 139999, 33237, 205187, 243111, 208479, 95180, 196457, 186830,
    27748, 154277, 249268, 15732, 232632, 177980, 186835, 253278, 144848, 162632, 83716, 163043,
    230959, 133346, 210582, 135702, 175474, 149733, 240826, 178094, 220962, 214110, 159703,
    208480, 135733, 37896, 166719, 154417, 208499, 95348, 124225, 111890, 95386, 79564, 124282,
    179923, 159374, 259428, 76384, 133558, 232693, 146250, 233135, 208528, 206792, 208556, 166842,
    208576, 208595, 38075, 178986, 169304, 98744, 208623, 263111, 112190, 21913, 163592, 206805,
    249843, 27846, 228795, 133734, 124452, 87582, 16559, 223463, 150286, 206841, 200024, 210668,
    158322, 162086, 208650, 222018, 76614, 187179, 90579, 106376, 149125, 202942, 76715, 147407,
    27863, 208668, 30801, 180153, 235287, 91478, 90629, 124692, 198525, 38454, 220308, 208723,
    124806, 151100]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [43, 197477, 16829, 16841, 63805, 68769, 107147, 114173, 164001, 59209, 22716, 168888, 50306,
    22309, 22564, 31214, 102048, 167128, 28447, 168397, 16903, 29574, 257, 137413, 76888, 142,
    7163, 126889, 22732, 17141, 31218, 365, 41044, 28501, 98124, 34007, 22467, 193203, 78312,
    28907, 221326, 24040, 44190, 7131, 168365, 234473, 158441, 59455, 481, 128748, 89716, 71041,
    137819, 34038, 120548, 141687, 84416, 81167, 1148, 90683, 95867, 140256, 187765, 50369, 974,
    46390, 41353, 72819, 91599, 371, 68373, 31333, 44959, 136269, 1225, 29197, 189749, 691,
    179117, 120590, 227389, 189845, 229269, 156566, 76997, 129334, 189742, 97550, 98140, 69006,
    150474, 180203, 38596, 19572, 50965, 7807, 100158, 73136, 90707, 120806, 127446, 189779,
    44683, 193431, 29597, 99429, 25428, 41337, 59970, 40538, 25893, 120862, 98991, 33770, 135910,
    8137, 9035, 28561, 25886, 7630, 31514, 45043, 17599, 24324, 45242, 7651, 59829, 17900, 8195,
    38754, 207369, 87748, 102337, 60825, 206435, 151904, 188674, 19183, 2404, 101246, 105991,
    45600, 1092, 42378, 44921, 73109, 29917, 8427, 66674, 87694, 218667, 81756, 77013, 151136,
    159447, 206276, 1917, 179439, 190044, 66325, 45732, 34738, 137559, 183069, 129439, 195488,
    77077, 121358, 232889, 188829, 92278, 121379, 51572, 147607, 45531, 225640, 84945, 3090,
    26174, 147760, 89934, 174032, 11163, 141358, 160430, 214602, 185390, 147804, 109300, 162357,
    127883, 163420, 130217, 142327, 42751, 69372, 192651, 142265, 112439, 121689, 176908, 7177,
    72446, 197559, 184940, 18988, 117621, 25986, 9103, 80789, 216098, 163702, 156747, 158537,
    69431, 80834, 113391, 107732, 138053, 158988, 8925, 29656, 127595, 109225, 51596, 197440,
    179440, 32230, 188566, 152142, 119227, 26124, 53596, 20048, 80949, 194606, 129986, 192588,
    185302, 224430, 92635, 11062, 73855, 102400, 114419, 96324, 35796, 79023, 142305, 97661,
    43673, 109133, 53792, 185331, 200967, 145574, 66493, 96737, 109320, 196951, 108996, 196892,
    26230, 90027, 10243, 3884, 121507, 180133, 54021, 67026, 121533, 201906, 2513, 10415, 28587,
    224371, 118344, 40164, 211309, 82087, 18847, 79079, 176753, 74163, 11778, 74182, 109539,
    93079, 195450, 24821, 147855, 103367, 210175, 109744, 159189, 243678, 265712, 4323, 229498,
    202175, 109859, 264722, 169131, 244615, 55192, 85282, 193305, 209660, 160558, 4660, 55286,
    103521, 90344, 243763, 116316, 88652, 91123, 195855, 209331, 208912, 91403, 199162, 185868,
    152729, 148358, 204321, 209381, 110279, 87525, 74951, 103721, 36682, 180336, 110360, 75018,
    192847, 140694, 237131, 55826, 204437, 253354, 55874, 201054, 190992, 158770, 147113, 56264,
    224583, 162513, 210368, 232538, 204655, 48410, 256061, 153390, 198145, 5800, 196281, 194552,
    150745, 63049, 199534, 232592, 250014, 40338, 15248, 232975, 175713, 227007, 196425, 129159,
    226074, 233173, 199861, 239636, 76289, 166683, 58080, 235785, 155664, 198294, 85473, 166762,
    97780, 243143, 262747, 41874, 40202, 173913, 209093, 254159, 192032, 231824]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [22280, 39805, 104, 63833, 6939, 43434, 59252, 22301, 31233, 65835, 17420, 22463, 70599, 150448,
    447, 163972, 59280, 42038, 135846, 22602, 65174, 25090, 59157, 146653, 107673, 44590, 41115,
    44412, 113180, 7565, 17478, 189817, 17236, 98167, 45056, 223570, 44656, 66074, 31531, 10022,
    64995, 170029, 107655, 95957, 61290, 43571, 124989, 51267, 60093, 189184, 173692, 192297,
    198342, 52769, 11305, 11316, 69245, 34122, 72757, 1014, 84508, 7989, 42085, 41380, 79890,
    86316, 195456, 26457, 138035, 219163, 51878, 114372, 81218, 174563, 114513, 109362, 245074,
    23525, 40158, 173163, 53371, 47636, 73732, 74149, 42776, 175371, 108204, 125944, 255470,
    55229, 130962, 157896, 196089, 211512, 14452, 48617, 226787, 255143, 108646, 133414]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [44143, 22280, 44114, 39805, 63833, 104, 6939, 16873, 59252, 22811, 187315, 22406, 29383, 65835,
    241, 439, 22602, 17420, 41115, 120540, 124851, 167142, 17236, 25090, 68422, 98167, 65174,
    223570, 90703, 127370, 50354, 994, 45070, 189701, 44590, 7727, 25578, 42085, 189817, 60093,
    165005, 170029, 107655, 95957, 66015, 84508, 61290, 188663, 173692, 198342, 159021, 217124,
    39039, 41414, 10022, 52769, 19408, 8259, 1014, 38615, 17860, 129396, 876, 41380, 79890,
    195456, 219163, 34765, 46706, 174682, 51878, 200110, 35373, 2375, 147697, 23525, 4012, 113928,
    53371, 53409, 74149, 255367, 255470, 199141, 185716, 157896, 196089, 21476, 48617, 123493,
    248350, 43219, 77871]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [22280, 44114, 39805, 104, 16873, 17075, 64975, 59252, 22301, 187315, 70599, 17420, 50354,
    31233, 127370, 44412, 22602, 7727, 90703, 29383, 120540, 41115, 98167, 44590, 25578, 44296,
    170029, 33985, 95957, 72757, 64036, 223570, 165005, 34122, 994, 61290, 45056, 7676, 238971,
    34379, 98992, 173692, 117712, 209257, 198342, 159021, 39039, 106698, 52769, 41468, 11305,
    11316, 28994, 19408, 78744, 61275, 84508, 59644, 7989, 42085, 129396, 81664, 79890, 125213,
    26457, 52032, 219163, 78038, 39927, 51846, 34846, 51612, 51878, 147697, 4012, 113928, 97689,
    203197, 74149, 42776, 60732, 175371, 26341, 142628, 185669, 209194, 165361, 178602, 185716,
    90372, 71924, 13730, 120193, 157896, 196089, 211512, 48617, 123493, 242676, 255143, 43229,
    260314, 203791]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [59091, 44114, 43434, 17075, 71003, 22463, 59252, 31233, 22301, 70599, 150448, 439, 135846,
    44412, 7727, 25090, 90703, 33985, 17478, 43571, 44656, 163972, 33627, 44296, 170029, 17236,
    107655, 1152, 45056, 238971, 34379, 95947, 95957, 7565, 180165, 38970, 52769, 78744, 61275,
    34122, 72757, 84508, 59644, 91796, 7989, 42085, 98992, 173692, 192297, 86316, 198342, 52446,
    101705, 26457, 9134, 100987, 52032, 219163, 100786, 78038, 40569, 34846, 225631, 81218, 31322,
    80034, 174563, 52734, 23525, 40158, 47636, 39243, 73732, 74149, 91028, 175371, 108204, 26341,
    165361, 90372, 247854, 27221, 32779, 120193, 157896, 196089, 211512, 14452, 94373, 260256,
    226787, 255143, 178870, 168272, 76227, 133414, 168319, 205391]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 39805, 42313, 44143, 44114, 63805, 22280, 16873, 68771, 22570, 6945, 6939, 107147, 64975,
    24054, 17420, 78312, 114173, 31214, 167169, 168888, 29574, 50354, 365, 28501, 17141, 104,
    167128, 59209, 241, 67971, 24040, 102048, 168397, 31218, 17048, 16880, 167142, 41115, 142,
    29383, 22602, 187315, 22682, 7131, 126889, 193201, 68373, 98167, 1148, 141798, 158445, 127370,
    50369, 128748, 120862, 61290, 73136, 1225, 173955, 140256, 168365, 221326, 223570, 187765,
    124851, 76997, 77934, 203132, 184718, 24347, 128602, 98991, 84636, 141202, 127161, 189749,
    41337, 38596, 71041, 25893, 178341, 81494, 44590, 227389, 39853, 119798, 18171, 22811, 371,
    45242, 72829, 25578, 8427, 95979, 50965, 1014, 84510, 68422, 31514, 73109, 72715, 31805,
    168408, 229269, 47291, 77077, 121379, 169032, 59970, 994, 7630, 46390, 1092, 7676, 65174,
    189091, 8137, 178319, 151136, 119202, 102703, 125239, 46462, 34738, 129894, 179165, 91446,
    127595, 109225, 46706, 41414, 79023, 11347, 165005, 24308, 24320, 188663, 44847, 135910,
    114346, 41380, 79890, 206276, 198554, 73484, 179439, 206435, 159021, 107240, 45732, 137559,
    107732, 188829, 149252, 51596, 197440, 51878, 188566, 152142, 200110, 232248, 142289, 84945,
    82287, 3090, 106698, 129654, 240360, 35792, 150071, 2397, 11223, 4012, 69372, 113928, 97689,
    28587, 23590, 138289, 185073, 26354, 45600, 28561, 45119, 7177, 129396, 81756, 31556, 25986,
    10895, 163702, 156747, 61431, 66325, 121843, 169062, 187706, 219163, 167947, 213233, 51846,
    79999, 46773, 53596, 151169, 80949, 187792, 78982, 200206, 26174, 154737, 134758, 109133,
    147804, 99630, 203458, 3884, 158936, 147697, 101246, 98219, 19408, 195433, 87997, 121675,
    82087, 151541, 18847, 74149, 176908, 74182, 92516, 141286, 210175, 229498, 255367, 12615,
    264722, 169131, 207611, 55264, 185716, 88652, 71924, 91403, 199162, 74883, 148358, 209381,
    210282, 159225, 140694, 188959, 253354, 226650, 196089, 116766, 224583, 162513, 224594,
    196159, 191111, 113558, 229645, 178899, 230115, 43229, 148760, 94680, 232975, 227182, 260314,
    265389, 98085, 33262, 144813, 214004, 175103, 57776, 146199, 168260, 189168, 133341, 199861,
    189043, 58018, 198292, 85473, 210636, 259442, 197734, 243143, 235810, 41874, 209095, 187048,
    196825]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [16841, 16829, 97475, 197477, 170029, 107655, 257, 28447, 439, 59252, 27945, 167692, 137413,
    135846, 41044, 98124, 95957, 189701, 7426, 22309, 50429, 22732, 81167, 17266, 90707, 98140,
    95867, 198342, 217124, 136087, 34765, 34007, 17183, 40538, 29917, 120548, 120590, 180203,
    156566, 81664, 102337, 125213, 60825, 121358, 11062, 194255, 11163, 162357, 105991, 8259,
    136269, 45070, 97550, 59829, 137819, 41353, 90703, 17860, 51410, 197559, 38754, 87694, 2730,
    19661, 195456, 113361, 210726, 115220, 158988, 29656, 174682, 20048, 185302, 79648, 109286,
    246353, 52769, 97661, 214602, 108996, 23525, 42751, 148023, 243678, 202175, 109859, 244615,
    85282, 181220, 157684, 171099, 199141, 116316, 180336, 110360, 237131, 157896, 158770, 147113,
    56264, 97024, 182693, 166308, 209797, 210042, 233173, 58080, 111974, 253977]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [44102, 97475, 118216, 22329, 25045, 6815, 23980, 24997, 167692, 77907, 167164, 134063, 22732,
    98124, 17183, 72664, 27945, 184678, 184730, 44274, 81469, 245566, 7426, 40504, 17266, 40538,
    96092, 86534, 190102, 155, 8259, 41353, 90689, 17654, 125213, 179051, 195456, 18543, 108557,
    210726, 45882, 187433, 225620, 176401, 192402, 206877, 185302, 46866, 147754, 65515, 246353,
    97661, 41468, 71583, 221127, 211052, 229183, 166308, 128474, 253602, 196513, 238587, 218568]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22329, 118216, 33536, 25045, 97475, 23957, 24997, 23980, 50477, 6979, 134063, 77907, 167692,
    167164, 120540, 59258, 72664, 98124, 27945, 162739, 50803, 7426, 22309, 17266, 245566, 72799,
    29917, 691, 72467, 159111, 108557, 210726, 51612, 86534, 8259, 902, 59829, 41353, 96092,
    156566, 125435, 125213, 26432, 213227, 45882, 26132, 46866, 65515, 41468, 71582, 53984,
    157684, 171099, 248430, 116316, 208912, 221127, 211052, 253602, 233826]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [16829, 197473, 481, 257, 120540, 137413, 7163, 25630, 167692, 90683, 120806, 42085, 50428,
    129334, 137819, 22309, 34007, 22732, 45043, 72799, 101956, 28007, 81167, 50306, 44959, 90707,
    98140, 154622, 29597, 60825, 121358, 92278, 78744, 66270, 19572, 97550, 59829, 33770, 29917,
    120548, 72467, 17654, 81664, 125213, 78038, 29656, 51612, 20048, 11062, 89934, 162357, 105991,
    136269, 45070, 41353, 691, 189844, 156566, 38754, 87694, 179051, 220551, 187433, 29793, 26132,
    192402, 73855, 114419, 26686, 11163, 92716, 97661, 120442, 41468, 121507, 180133, 54021,
    10415, 32646, 175371, 243678, 202175, 109859, 244615, 142624, 185669, 157690, 4660, 165361,
    116316, 208912, 165628, 140679, 237131, 147113, 204655, 196281, 226074, 175440, 64864, 196513,
    233173, 140077, 58080, 235785, 111975, 253977, 251586, 192006]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39805, 44114, 42313, 22280, 16873, 22570, 64975, 28400, 25075, 31214, 167169, 59209, 39838,
    22309, 168888, 187315, 102048, 28507, 25116, 31218, 120540, 29383, 257, 168397, 124851, 50477,
    59180, 31456, 50428, 31233, 16880, 89665, 221326, 16998, 84404, 450, 25363, 24040, 127370,
    44296, 22682, 71041, 128748, 124899, 120862, 50582, 22890, 158445, 29574, 193201, 44527,
    17502, 203132, 84510, 129334, 141202, 7334, 25578, 25622, 78331, 76997, 70751, 137702, 113730,
    170151, 187765, 208771, 63817, 25428, 17713, 167327, 44959, 691, 201969, 17613, 31841, 41337,
    86037, 98140, 125067, 575, 168408, 61275, 34122, 24308, 31514, 45043, 7989, 42085, 189810,
    179129, 81044, 7630, 44921, 98992, 69178, 65097, 18965, 52431, 160372, 66270, 8440, 7676,
    59829, 127161, 81664, 86518, 109575, 121379, 34846, 51612, 42651, 41414, 59970, 44847, 29917,
    72467, 229788, 147627, 87694, 81756, 163702, 108557, 129894, 180929, 8925, 78038, 127595,
    208796, 156621, 106698, 174032, 28994, 3477, 165005, 147855, 78744, 28561, 183025, 7177,
    91796, 189844, 179051, 198554, 179439, 141887, 184882, 198769, 70857, 125456, 121829, 159021,
    3702, 2954, 52032, 115238, 164466, 220551, 188566, 46773, 71475, 184503, 174027, 84945, 82287,
    174545, 200206, 150375, 46945, 136909, 163399, 184295, 74027, 211202, 19392, 61764, 142327,
    121533, 185198, 61942, 39172, 9548, 32646, 61998, 167353, 151580, 113664, 93406, 122364,
    20423, 92516, 127998, 9592, 92547, 7734, 45600, 214461, 201315, 66325, 23298, 213227, 180894,
    99420, 138077, 147726, 23426, 197440, 241018, 99547, 200929, 26132, 175143, 192402, 53653,
    129986, 221362, 192588, 101149, 235545, 78982, 77357, 217012, 41468, 200967, 53852, 127651,
    158936, 71582, 169535, 180133, 3498, 24726, 201906, 97689, 28587, 26292, 187392, 71646, 52357,
    90131, 107611, 211309, 81099, 203197, 54305, 112587, 60732, 169118, 175371, 26341, 47678,
    20474, 190408, 103367, 116147, 103430, 245230, 109859, 12641, 202189, 142624, 36228, 165361,
    90344, 116303, 225827, 235343, 83073, 116316, 185716, 90372, 229912, 209331, 208912, 91395,
    241884, 110117, 241040, 143014, 231847, 264139, 23668, 210282, 156388, 222839, 103721, 70506,
    27281, 165628, 140679, 116545, 258097, 204437, 202407, 171426, 201054, 159652, 196089, 224583,
    208969, 93969, 155540, 241693, 79405, 178899, 163221, 204976, 229354, 211767, 43229, 250014,
    174180, 239063, 186546, 108503, 94836, 104877, 57338, 124016, 212045, 119663, 257736, 117481,
    175440, 265389, 105114, 85422, 57776, 146199, 181943, 228722, 233173, 241094, 49680, 133341,
    186865, 146211, 173533, 253127, 241125, 174923, 203791, 85473, 111975, 197734, 112004, 235793,
    251586, 83920, 209077, 168295, 261018, 205391, 172525, 209093, 209109, 166891, 218511, 140130,
    58544, 149087, 58649, 89433, 105724, 242182, 187664, 231038, 84126, 162186, 84206, 198646,
    220288, 112314]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [43, 59091, 197473, 17420, 168357, 34007, 481, 24054, 7163, 104, 78312, 365, 107147, 126889,
    33985, 44412, 50369, 72707, 142, 78669, 101956, 114173, 167128, 30918, 189742, 90683, 120548,
    31805, 68769, 50306, 41115, 25353, 184572, 59644, 115173, 137819, 227389, 120341, 28007,
    34379, 7131, 17075, 68373, 50965, 73136, 1148, 96055, 119798, 81167, 72757, 46390, 90707,
    1225, 164219, 98991, 33770, 29496, 141687, 46462, 105991, 95898, 974, 1092, 45242, 120806,
    84636, 189749, 8427, 156566, 66674, 38752, 206276, 156739, 112355, 137559, 152142, 232248,
    147760, 89934, 100490, 53102, 169032, 39902, 24320, 97550, 69394, 140256, 8137, 129396,
    207369, 19645, 209257, 46617, 84838, 188829, 69466, 51846, 109225, 51596, 40569, 119227,
    79999, 29793, 53596, 9428, 80949, 3090, 11163, 121507, 180902, 67026, 2509, 19408, 4012,
    10415, 69372, 18847, 138289, 42776, 176908, 243678, 214990, 27221, 131077, 140694, 237131,
    147113, 204655, 232975, 196425, 226074, 15616, 98085, 144813, 236969, 175103, 199861, 76248,
    243143]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [43, 23957, 97475, 25036, 22329, 33536, 24997, 74, 100705, 23980, 6939, 6945, 78312, 50354,
    24054, 104, 167692, 67971, 135848, 68771, 126889, 34583, 114173, 107147, 241, 72829, 167128,
    41115, 22745, 77129, 223570, 72707, 50369, 1092, 39853, 31531, 45242, 7239, 81494, 141798,
    7368, 18171, 24339, 45119, 84636, 69394, 8137, 119798, 8427, 79890, 151136, 84662, 137561,
    152142, 19280, 46866, 129654, 102849, 53102, 209296, 185073, 42776, 974, 24320, 72676, 44590,
    135910, 31556, 210726, 45927, 78932, 84836, 51596, 46706, 40072, 23079, 79985, 200108, 232248,
    9428, 80949, 65515, 130018, 175885, 105905, 53881, 11316, 211227, 194116, 156802, 2512, 40164,
    23592, 141286, 26354, 126928, 250461, 55264, 72590, 237131, 189661, 153029, 224223, 94661,
    210057, 210570, 33260, 144813, 90517, 105279, 97438, 247326]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [44102, 59091, 25036, 22329, 23980, 100705, 74, 24997, 33536, 28037, 24054, 31187, 40275, 34583,
    135848, 17328, 17075, 67996, 17048, 78669, 45119, 151119, 95898, 236641, 30918, 41115, 164219,
    7239, 68054, 91536, 40904, 41073, 25353, 137577, 106, 50306, 19572, 59644, 164204, 25906,
    77129, 22771, 173703, 200127, 118430, 84636, 72676, 119798, 78763, 137561, 84836, 38840,
    172825, 102264, 106775, 82215, 46866, 102924, 78502, 42125, 185274, 24086, 170051, 25444,
    178341, 25203, 8137, 65082, 7875, 19645, 31556, 159781, 206016, 8848, 38778, 105951, 23079,
    9794, 102728, 79985, 30018, 61621, 9428, 65515, 175885, 185224, 102575, 30238, 24474, 121621,
    23592, 2622, 38700, 42776, 109539, 46375, 152349, 249876, 177053, 27236, 262993, 106098,
    226364, 153029, 224223, 139627, 37786, 100678, 210570, 33260, 77755, 236969, 15849, 203404,
    156346, 254166, 247326]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [59095, 27, 23957, 197473, 23980, 100705, 74, 28037, 126889, 72624, 70597, 81320, 137413, 31187,
    22538, 33613, 481, 173679, 33985, 44412, 17328, 28007, 126835, 167128, 78669, 96055, 115173,
    126815, 120548, 25353, 68769, 70733, 23001, 173703, 17075, 95898, 164219, 90683, 29496, 81167,
    50306, 135848, 24086, 974, 45138, 1148, 34210, 72676, 135910, 120341, 78763, 19645, 149884,
    169010, 38596, 72757, 50965, 59644, 1092, 28635, 1131, 24320, 137819, 25906, 238971, 61392,
    18527, 112355, 120965, 147761, 11521, 127709, 203738, 114211, 78502, 19572, 164204, 1225,
    178341, 69394, 156566, 31556, 136585, 26457, 134244, 105951, 39927, 23079, 3090, 115434,
    121507, 130230, 194116, 2509, 160459, 19490, 30238, 23580, 138248, 38700, 165077, 142063,
    109539, 47687, 109188, 32384, 249876, 195855, 153228, 167563, 210033, 94719, 100282, 15349,
    263792, 153864, 206729, 202650, 161711, 29098, 37786, 227007, 196425, 203404, 207297]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [59091, 197477, 16841, 44114, 68769, 29383, 22301, 126889, 17328, 150448, 22309, 25260, 187315,
    167128, 28447, 50428, 124851, 28501, 7163, 84404, 365, 168397, 481, 50306, 33985, 16903,
    137413, 7131, 44412, 59209, 25363, 98124, 39902, 89665, 25116, 31233, 974, 129285, 44296,
    96055, 70733, 17075, 64132, 234473, 50582, 31826, 120341, 238971, 25353, 136269, 98140,
    129348, 180738, 34379, 156566, 38596, 189742, 115173, 1225, 137819, 183707, 120590, 201969,
    8280, 68373, 95898, 44959, 120862, 90707, 120876, 90683, 691, 180165, 193431, 81167, 95947,
    59644, 1092, 100158, 1148, 184442, 28494, 42085, 180195, 78674, 41073, 25428, 76997, 19572,
    72757, 86037, 68847, 120806, 17900, 78763, 41337, 45043, 24320, 97550, 113298, 156716, 98992,
    8849, 78744, 61275, 34122, 45138, 126815, 137702, 120548, 23001, 189779, 173692, 26910, 31333,
    7630, 164217, 59829, 129375, 33770, 25906, 127161, 189749, 66674, 85845, 19645, 87750, 34955,
    119200, 206278, 96255, 125456, 61392, 121829, 206435, 121238, 38970, 52032, 150536, 46617,
    203763, 154652, 215954, 42651, 89934, 174032, 3477, 3498, 42751, 169032, 167353, 190272,
    102937, 129334, 91796, 69394, 38752, 87694, 81756, 170246, 150927, 52446, 26457, 156747, 9134,
    100987, 24210, 151904, 71169, 2952, 183069, 203968, 129439, 180929, 138053, 120428, 164466,
    86518, 188829, 78038, 109225, 40569, 102264, 34846, 225640, 51612, 152142, 3090, 138480,
    157299, 100490, 158563, 115434, 142327, 169912, 54021, 11457, 9548, 10415, 61998, 26292,
    11521, 127709, 203738, 23580, 100547, 118344, 82087, 18847, 203197, 176753, 112439, 121689,
    176908, 91028, 26341, 146460, 109188, 32384, 7734, 44921, 29917, 78890, 77139, 183773, 206486,
    117712, 101705, 127562, 162346, 158537, 53512, 125264, 129894, 19183, 121337, 29656, 26589,
    127595, 19242, 147607, 149892, 241018, 184792, 220551, 188566, 119227, 225631, 26124, 9428,
    80949, 194606, 192588, 117859, 174563, 52734, 11163, 46945, 137437, 224167, 180133, 67026,
    121533, 61942, 53127, 97689, 224379, 52357, 152088, 70461, 113664, 127922, 28265, 54251,
    211309, 102964, 109539, 60732, 175371, 12091, 47687, 119942, 88312, 116102, 235875, 243678,
    157690, 209194, 214990, 165361, 12895, 243763, 83073, 116316, 88652, 90372, 180591, 209331,
    208912, 152582, 231847, 204321, 136019, 27221, 23668, 180336, 156028, 229956, 32779, 120193,
    75010, 140694, 237131, 55826, 204437, 204451, 241248, 201054, 190992, 196089, 99935, 196137,
    256925, 204613, 143883, 204655, 93969, 208988, 256061, 94147, 227218, 123493, 48721, 205877,
    194552, 41647, 255143, 114087, 153864, 206729, 202654, 57338, 186620, 156103, 231563, 161711,
    132813, 94905, 212045, 119663, 175713, 105033, 227007, 263467, 175440, 203404, 233173, 168266,
    241094, 141633, 168272, 256065, 199857, 76248, 206332, 251586, 233876, 218493, 209520, 95507,
    224263, 243143, 263732, 262747, 205391, 173913, 209093, 179008, 145218, 245044, 242167, 58544,
    21979, 58649, 133816, 76574, 241393, 41925, 209541, 234009, 133900, 91333]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63748, 27, 63805, 16829, 63833, 22716, 71003, 22322, 107147, 22463, 43434, 168365, 76900,
    29574, 17141, 158441, 102048, 70599, 89716, 29678, 22467, 78312, 156444, 33627, 16880, 24040,
    108811, 84508, 45056, 29197, 34210, 7565, 157038, 59525, 7727, 168888, 134421, 7807, 126855,
    135910, 141687, 163972, 50965, 173984, 17599, 100750, 198342, 73535, 219163, 105991, 2513,
    69372, 73638, 127949, 1152, 31514, 71041, 42378, 29529, 73109, 8427, 60825, 1917, 80789,
    112856, 80834, 107732, 189977, 121379, 69466, 51572, 179440, 200206, 31322, 80034, 147761,
    179775, 183351, 40158, 126960, 125790, 88206, 160459, 19485, 99726, 19531, 85757, 79079,
    73732, 227592, 91123, 247854, 195855, 171163, 241040, 160158, 114721, 254324, 128669, 87525,
    103721, 116428, 131309, 224583, 212868, 14452, 191241, 5800, 196281, 94719, 228684, 139714,
    196425, 252305, 91210, 76227, 76277, 133414, 168319, 40202]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63805, 16829, 22280, 41980, 42313, 22570, 107147, 28907, 78669, 31214, 76900, 22467, 168888,
    120540, 78312, 29574, 17141, 89716, 168365, 34007, 39838, 127370, 78331, 81044, 187765,
    102048, 16880, 126855, 17478, 65082, 8195, 30918, 24040, 72446, 45242, 45056, 157038, 69006,
    22890, 50369, 98991, 7676, 135910, 141687, 53047, 39223, 22682, 71041, 41353, 29197, 34210,
    8137, 113191, 8427, 147627, 121358, 147760, 28994, 39172, 88206, 209571, 81099, 28561, 50965,
    46390, 31514, 7177, 73136, 73109, 207369, 179439, 80834, 113391, 107732, 158988, 232889,
    121379, 69466, 51596, 179440, 61542, 84945, 82287, 3113, 106698, 105991, 2509, 40158, 201906,
    69372, 32646, 126960, 125790, 35894, 19485, 195046, 99726, 19531, 85753, 121589, 127949,
    121675, 151541, 74149, 147855, 103367, 90344, 116303, 225827, 185716, 229912, 195855, 91403,
    199162, 254324, 264139, 122730, 103721, 110360, 224583, 204851, 196281, 118146, 94719, 232975,
    259400, 260314, 196425, 226074, 133341, 168319, 40202, 230631, 218511, 202870, 242182]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [27, 74, 42313, 63833, 71003, 24086, 28037, 78669, 70597, 22538, 7946, 167169, 158445, 25075,
    173703, 33627, 81044, 187765, 102048, 86075, 8194, 39838, 168888, 184162, 22890, 28400, 29496,
    184232, 65097, 39223, 16880, 28635, 70751, 64278, 17994, 70967, 158925, 174240, 136585, 17713,
    50965, 31514, 71041, 164200, 118430, 84618, 7676, 34210, 147627, 203478, 176705, 164698,
    154636, 106698, 130230, 20351, 71617, 99498, 19485, 73718, 8440, 167327, 29529, 178341, 52431,
    1500, 198554, 179439, 102359, 138033, 134244, 138077, 105951, 189977, 121379, 137879, 200206,
    147761, 163399, 2509, 40158, 185184, 125790, 74037, 160459, 100885, 19490, 30238, 93406,
    78502, 108159, 93428, 142063, 46375, 92547, 147083, 229912, 195855, 241040, 128669, 225559,
    207055, 5800, 118146, 94719, 94836, 244110, 186735, 191672, 252305, 168319, 178206, 239784,
    39680, 218511, 234330, 85541, 16630]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27, 42313, 63833, 76900, 22322, 71003, 31215, 78669, 33627, 298, 22467, 70597, 158445, 115029,
    163972, 158475, 108811, 86075, 6928, 16880, 70751, 134421, 17994, 34210, 34161, 8194, 41031,
    39223, 39838, 64278, 173998, 141685, 184232, 158925, 174240, 135938, 8440, 71041, 164200,
    118430, 100750, 7593, 109047, 120899, 203478, 219175, 176705, 154636, 73535, 189977, 39913,
    51572, 106698, 64514, 183351, 53094, 2513, 69372, 92964, 99498, 85753, 78502, 108159, 73718,
    46375, 1152, 42372, 29529, 84618, 178341, 81494, 1500, 86316, 1917, 192481, 112856, 138033,
    134244, 45979, 105951, 232889, 69466, 3113, 200206, 31322, 46216, 80034, 147761, 102829,
    32567, 179775, 26272, 61851, 130230, 40158, 185184, 125790, 10448, 74037, 160459, 19490,
    30238, 93398, 114239, 77418, 151962, 127949, 93428, 23615, 79079, 142063, 46364, 100198,
    262002, 242657, 251168, 147083, 116299, 227592, 247854, 241040, 253198, 128669, 158113,
    225559, 165849, 206627, 5800, 186735, 191672, 252305, 91210, 133414, 178206, 16643]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [24997, 23980, 44114, 33536, 22329, 97475, 42313, 16873, 23957, 24054, 106, 40760, 187315, 6945,
    67971, 6967, 124851, 17420, 173946, 41115, 127333, 31456, 176249, 168888, 70315, 16880,
    167692, 167164, 68784, 193201, 72664, 40275, 29574, 78331, 50477, 59970, 64257, 45268, 127161,
    141798, 17502, 223570, 50940, 25525, 66270, 25428, 28611, 91796, 1320, 87673, 141202, 112953,
    68432, 41239, 19584, 137832, 178341, 84636, 107930, 96031, 245566, 65862, 39853, 60102, 51432,
    24308, 247342, 78597, 113298, 40904, 39876, 187721, 179841, 17909, 28074, 129270, 87439,
    140317, 86176, 1093, 125067, 50883, 17887, 8157, 41073, 61275, 157214, 179129, 187683, 168408,
    28735, 902, 715, 117605, 51226, 25444, 18171, 210086, 155773, 169395, 17860, 8378, 25955,
    170259, 1457, 114346, 38925, 141855, 31556, 189889, 52431, 85686, 159021, 107240, 61431, 1657,
    188800, 9794, 25757, 18429, 184874, 79890, 193466, 184886, 219120, 121831, 107043, 178404,
    23298, 121857, 169062, 151826, 108604, 108557, 99420, 42477, 26033, 150044, 109554, 84836,
    145552, 203771, 89760, 175767, 137879, 18613, 40072, 46866, 61135, 65515, 3204, 35792, 20172,
    53793, 29842, 20258, 162980, 102575, 198923, 41327, 78502, 121621, 67064, 87750, 189912,
    102359, 198769, 70857, 200170, 2911, 107257, 213227, 19686, 8848, 189944, 1755, 51770, 147726,
    34769, 61522, 198211, 197440, 51878, 79999, 188844, 184511, 26145, 26664, 2341, 35393, 134746,
    102849, 195414, 213042, 215863, 47058, 121970, 44031, 196892, 3348, 203458, 159036, 71582,
    99636, 66555, 64514, 53984, 159143, 2512, 39172, 28587, 187394, 100850, 71646, 52357, 53195,
    130113, 93398, 127923, 87477, 88000, 71338, 155433, 39261, 26354, 80789, 8813, 66759, 206016,
    66357, 140427, 127474, 146703, 73382, 80914, 77260, 46767, 134364, 176401, 175143, 54344,
    47396, 84921, 228029, 77357, 120038, 130018, 105961, 112517, 117894, 147002, 196960, 101246,
    130065, 29004, 165005, 20337, 173140, 93302, 187902, 87980, 10439, 204054, 145603, 71320,
    217457, 19481, 24474, 121675, 32337, 3656, 44069, 42776, 141140, 60865, 180894, 19126, 155346,
    26132, 31004, 101108, 149403, 43729, 180002, 24726, 23137, 54251, 151541, 78377, 4090, 2624,
    46375, 32379, 205583, 182492, 30244, 237295, 103108, 213314, 88347, 209612, 147329, 54678,
    182496, 157533, 136974, 90186, 88387, 213345, 165139, 12371, 62246, 117981, 202083, 210127,
    232295, 210153, 202123, 210175, 152329, 28796, 262532, 249888, 247780, 103503, 221489, 4391,
    255367, 55096, 130773, 210188, 72575, 157684, 210200, 229756, 160636, 27213, 235343, 83073,
    12904, 185716, 126037, 20646, 91395, 88677, 152530, 249479, 241562, 185786, 222797, 71954,
    210224, 254324, 13219, 165488, 13282, 152691, 264139, 137044, 74883, 221127, 148358, 122754,
    232088, 202315, 177317, 210282, 27260, 210294, 13543, 139034, 240472, 55706, 258344, 179809,
    180364, 98413, 187478, 262657, 55774, 264856, 13842, 230890, 188959, 190937, 181425, 204419,
    159258, 108333, 181443, 153029, 241085, 260248, 36812, 171426, 114810, 216439, 157955, 195993,
    42912, 215985, 75225, 163853, 217140, 225060, 99935, 225126, 93894, 131499, 93932, 222976,
    257156, 174118, 143863, 204629, 208969, 159044, 244657, 236411, 241664, 261276, 237870,
    263305, 14280, 37154, 56480, 106192, 210442, 216834, 79409, 186473, 67521, 163950, 117194,
    156966, 101403, 178883, 166197, 98078, 174855, 210457, 117243, 168772, 235111, 178940, 210479,
    239063, 245455, 218332, 21574]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [161630, 243824, 210057, 132620, 112801, 43846, 197261, 108503, 6389, 226889, 258617, 104877,
    210531, 111583, 252832, 210549, 139681, 208384, 257736, 100678, 175745, 196425, 169264,
    197292, 118661, 65742, 95085, 105114, 218472, 205191, 101506, 147253, 144813, 156180, 57718,
    135627, 88995, 146755, 57776, 146199, 228722, 49625, 230959, 259636, 199877, 105279, 215604,
    133441, 210602, 27773, 230987, 208480, 41823, 148911, 76384, 210636, 232693, 105499, 230992,
    140130, 145256, 210682, 241393, 41925, 187663, 187163, 38271, 210700, 84222, 90620, 58958,
    90629, 99220, 124704, 253707, 198525, 189071, 114147, 208723, 210710, 59084]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43, 44102, 64930, 33522, 22280, 39805, 44143, 68771, 118216, 25045, 50354, 7125, 22732, 17183,
    158445, 6939, 192219, 78312, 189685, 24040, 44201, 77907, 108765, 241, 134063, 31218, 98124,
    59364, 22420, 114173, 155, 67996, 31214, 65097, 126874, 50520, 40504, 167169, 22811, 64036,
    85677, 8275, 184678, 184718, 167128, 28507, 108792, 66033, 8137, 8115, 127370, 120489, 17266,
    128748, 39870, 25578, 7430, 8395, 29383, 22682, 50369, 51104, 65329, 50803, 203132, 44867,
    221326, 68422, 90877, 72829, 40620, 22986, 102080, 31986, 45242, 7262, 50997, 119798, 184730,
    129894, 23426, 174682, 19273, 41414, 176878, 187955, 2397, 28561, 41337, 44590, 189201, 60408,
    91882, 73750, 197976, 159111, 184900, 29989, 78932, 109060, 121379, 46706, 184793, 96474,
    206877, 170676, 183272, 174568, 185151, 10102, 164780, 134758, 3239, 190102, 59258, 45600,
    183025, 17713, 8259, 59643, 45119, 7177, 87421, 43496, 86342, 42068, 29786, 121781, 179051,
    204042, 125239, 71239, 73484, 108531, 25986, 60891, 175927, 210726, 42593, 179860, 125557,
    154687, 31714, 150549, 107732, 45882, 45927, 52123, 64457, 24640, 91446, 127595, 109225,
    42215, 81560, 138117, 86450, 188566, 114372, 92588, 9978, 53653, 142289, 185302, 26634,
    114995, 226596, 187792, 78982, 82287, 200206, 26703, 129654, 136656, 105905, 11233, 41468,
    3884, 158936, 12063, 38865, 195598, 185410, 130498, 118583, 54856, 250461, 210947, 185573,
    211052, 205847, 131125, 116664, 218847, 195959, 111310, 217947, 111323, 153575, 15693, 258511,
    205270, 175474, 220962, 105280, 77857, 97438, 192178, 162880, 124806, 136528]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63805, 6815, 95806, 146636, 27945, 371, 17074, 81469, 184564, 76997, 189091, 126889, 68373,
    627, 59536, 180105, 8427, 149983, 69266, 167142, 188829, 86534, 11060, 242775, 81256, 168397,
    38596, 45145, 61290, 173955, 90689, 61324, 120926, 125213, 180545, 206435, 79953, 45543,
    200937, 200110, 3090, 154737, 150071, 29730, 130255, 251424, 24875, 195218, 229183, 188445,
    166308, 230936, 198292, 196825]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [63795, 6815, 74, 136249, 27945, 64010, 17074, 81469, 156590, 59381, 180105, 34484, 149983,
    145452, 18378, 162772, 8427, 69266, 64243, 22578, 188825, 8938, 86534, 81256, 47257, 167142,
    167189, 68809, 1302, 91855, 23196, 60290, 120818, 44527, 61324, 69450, 79953, 187934, 182414,
    11060, 47443, 32534, 11846, 185589, 188445, 104495, 100366, 166308, 205223, 230936]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [6801, 25149, 74, 136249, 89673, 17074, 59381, 127126, 145452, 167189, 59536, 8427, 64243,
    22578, 70751, 72467, 170051, 1302, 45252, 91855, 23196, 60290, 120818, 44527, 7368, 169339,
    61324, 184463, 198554, 2266, 187934, 19872, 182414, 188860, 106073, 47257, 150605, 152914,
    153006, 104495, 100366, 159703]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [95806, 74, 146636, 63847, 428, 89665, 180097, 371, 126889, 76997, 70751, 45252, 189091, 8427,
    167142, 34238, 77934, 72467, 188829, 86534, 106698, 150071, 170667, 17959, 1302, 45145, 61290,
    72676, 190022, 180545, 102703, 198554, 160372, 81621, 9298, 19280, 200929, 129986, 154737,
    29730, 54305, 265159, 251424, 24875, 195218, 236370, 254423, 166308, 259410, 83716]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 44102, 6801, 64930, 22280, 39805, 6823, 68771, 74, 118216, 25045, 25149, 241, 136249,
    22789, 22732, 146653, 158445, 50354, 17183, 24040, 167128, 77917, 134063, 155, 114173, 126874,
    167189, 22811, 50520, 127126, 67996, 59455, 59364, 22420, 59381, 59303, 71004, 29383, 22578,
    59536, 89673, 17074, 31986, 40918, 95911, 40504, 7262, 34256, 167183, 1302, 60290, 18051,
    34349, 128748, 39870, 64036, 203132, 44527, 141258, 8137, 108847, 28705, 184730, 127370,
    45119, 169339, 8275, 184678, 184714, 107147, 145452, 28507, 68809, 8259, 68412, 59643, 45200,
    45242, 18378, 120818, 69395, 41346, 568, 40620, 22986, 24358, 119350, 159111, 45927, 23426,
    41414, 64243, 102048, 68420, 7239, 86342, 25578, 197976, 42593, 78932, 64457, 109060, 46706,
    174682, 182414, 2397, 3884, 59258, 41131, 1196, 84619, 91716, 23196, 42070, 179184, 44590,
    119798, 8115, 61324, 184833, 115310, 147571, 71239, 19021, 175927, 210726, 179860, 184900,
    129894, 24640, 81560, 25807, 187934, 145656, 114372, 88058, 220613, 179464, 146530, 47443,
    183272, 142368, 66917, 3239, 29725, 138274, 47257, 213073, 185410, 130498, 27118, 150605,
    88548, 106919, 205847, 152914, 140739, 47970, 218847, 36788, 195967, 158051, 111323, 57004,
    104495, 100366, 6069, 199535, 189446, 154224, 27742, 80608, 15693, 254592, 105280, 77857,
    214128, 253829, 264437, 136528]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [187306, 44143, 6939, 33522, 40853, 31218, 72829, 28561, 34484, 162772, 65097, 8395, 69266,
    17266, 65329, 50997, 44867, 73750, 8938, 23084, 185151, 164780, 78312, 17713, 34544, 8427,
    125239, 142357, 107732, 19822, 121379, 11846, 136656, 134758, 81256, 12063, 131125, 188982,
    111310, 159337, 230928]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [16805, 44143, 38530, 33522, 17266, 72829, 34484, 28561, 1180, 170093, 34501, 44808, 69266,
    78312, 45080, 78216, 43481, 50866, 73750, 138379, 8938, 23084, 109388, 12063, 109529, 219905,
    262487]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [16805, 44143, 25036, 39838, 59271, 28561, 70747, 1180, 34484, 22682, 170093, 193570, 44808,
    160372, 45080, 78216, 168416, 125490, 45563, 180483, 81197, 188860, 109388, 109529, 219905]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25036, 30855, 39838, 17266, 70747, 33522, 85677, 45080, 28561, 45252, 182967, 160372, 31218,
    78216, 50997, 193570, 44867, 65097, 73750, 45563, 35450, 185151, 78312, 221326, 183025,
    167327, 18073, 50803, 142357, 8555, 107732, 92588, 188860, 35748, 46939, 187442, 136656,
    134758, 106073, 36142, 131125, 111310, 33370, 151090]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [16805, 43, 44102, 6801, 28378, 68771, 30855, 25036, 25045, 74, 118216, 25149, 39838, 63929,
    76860, 59180, 22578, 241, 89673, 136249, 22483, 59271, 22811, 221322, 17074, 155, 134063,
    29383, 167189, 33975, 22682, 29596, 39870, 64036, 44527, 95911, 8115, 7239, 200658, 141258,
    188289, 28705, 126874, 44168, 70751, 7430, 18081, 40620, 22986, 59381, 1302, 23196, 7368,
    203132, 51071, 749, 77917, 45080, 84619, 91855, 193570, 168416, 119798, 64097, 145452, 78216,
    41131, 8259, 167327, 25389, 45200, 18051, 69395, 179051, 172825, 25807, 32240, 145656, 9825,
    53579, 19280, 26106, 146530, 88078, 170501, 188860, 20185, 145597, 28989, 92481, 138274,
    213073, 32764, 10823, 38704, 72446, 34349, 86342, 120890, 125435, 119958, 1891, 157239,
    190023, 147571, 2821, 179729, 179860, 160372, 64457, 102316, 154653, 23426, 170389, 180483,
    114374, 219209, 69503, 9913, 33791, 182414, 129986, 221370, 114995, 9441, 167381, 190102,
    106073, 145743, 109529, 54580, 54624, 228250, 219268, 203638, 167408, 36142, 127033, 116540,
    131124, 202355, 5345, 132958, 265389]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [64930, 184556, 59258, 24040, 22420, 108847, 184714, 31531, 71004, 50354, 59455, 25578, 184678,
    158445, 28400, 128748, 184730, 45563, 102048, 22789, 50520, 169339, 78932, 46706, 46106,
    88058, 220613, 53653, 147943, 31017, 47257, 185410, 250535, 205847, 216770, 70139, 15693,
    249268, 186835, 105426, 83895, 264437]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [64930, 44143, 17183, 6823, 184556, 24040, 22280, 22420, 65904, 59455, 29213, 25578, 184678,
    158445, 128748, 22789, 59258, 50520, 60178, 18214, 31994, 18382, 169339, 184463, 180247,
    78932, 46706, 45563, 53653, 31017, 109388, 47257, 185410, 205847, 140737, 63473, 230283]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [44143, 6823, 22280, 17183, 25108, 6835, 40504, 65904, 7023, 31308, 29213, 34051, 25570, 22789,
    31994, 162927, 206461, 71475, 44201, 18214, 7177, 17994, 7646, 169339, 136057, 97588, 109388,
    109190, 109839, 205845, 140737, 63473, 49580, 230281]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [184556, 17183, 100705, 70568, 63913, 25108, 70587, 28400, 6835, 65904, 158445, 22420, 31531,
    25578, 52509, 206461, 71475, 44201, 18214, 170051, 7177, 17994, 128748, 184983, 99447, 97588,
    185410, 109190, 254535, 205845, 70139, 15693, 63473, 249268, 49580, 239836, 264437, 162880]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [6801, 100705, 118216, 25036, 64930, 74, 33522, 28400, 39838, 16949, 25075, 450, 108765, 50428,
    63929, 146636, 28507, 167169, 24040, 127420, 59419, 86152, 158445, 241, 31218, 127370, 89673,
    22745, 29383, 63817, 67996, 22682, 59180, 59364, 120489, 22420, 7262, 173703, 221326, 41337,
    7239, 65097, 102048, 50520, 45119, 96141, 182967, 1302, 72804, 95911, 7368, 22890, 203132,
    44867, 50997, 42070, 128748, 44527, 25578, 65082, 91758, 28561, 17713, 149931, 45252, 86342,
    91556, 197499, 17540, 129396, 29437, 31514, 159084, 108792, 113730, 50582, 85677, 8137, 98920,
    31531, 170051, 8440, 70751, 91536, 72676, 72467, 119798, 26390, 138559, 71041, 7177, 184583,
    84601, 207330, 117657, 22986, 69178, 78410, 167363, 198554, 102316, 23426, 46706, 45563,
    25807, 87840, 35450, 64243, 11662, 102080, 183025, 43496, 1891, 121781, 179051, 180793, 76956,
    204042, 1542, 227422, 19021, 66325, 179729, 184983, 210726, 179860, 2266, 175597, 106670,
    45882, 52123, 164466, 160372, 129476, 109085, 19280, 92588, 71475, 96307, 136909, 11233,
    52993, 11442, 142226, 185353, 167353, 39204, 151580, 128870, 185410, 109190, 8999, 81756,
    77964, 203759, 60891, 175927, 26503, 31722, 34673, 46106, 64469, 30045, 53653, 129986, 221362,
    114995, 188860, 53685, 185151, 136656, 184295, 147943, 108963, 23110, 31017, 167381, 190102,
    99059, 98219, 185198, 61942, 163433, 127685, 26292, 167888, 11500, 138274, 92516, 213372,
    27118, 152408, 251424, 109997, 129013, 36228, 231406, 254957, 72590, 215105, 241884, 231847,
    165596, 110463, 139150, 205845, 202355, 189661, 153006, 204437, 224518, 36842, 196089, 126201,
    241658, 135367, 191111, 123033, 111036, 111310, 37381, 246696, 111323, 56913, 259572, 250115,
    186546, 186567, 209020, 254470, 126418, 240703, 195310, 186717, 70139, 265389, 33260, 15693,
    99191, 154277, 172207, 249268, 85422, 144848, 162733, 189008, 105280, 202757, 135784, 231641,
    133596, 228795, 203082, 156303, 156346, 162880, 151090]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [44102, 43, 39805, 25045, 68771, 22280, 95806, 50354, 59209, 6939, 22309, 44201, 24347, 66033,
    126874, 25291, 50369, 45242, 84619, 72829, 7430, 8395, 428, 7734, 31986, 162739, 39870, 34238,
    145465, 8115, 41414, 167128, 17266, 17959, 44590, 180545, 60408, 91882, 29989, 81596, 109575,
    106698, 164780, 25389, 89692, 29917, 134151, 77934, 125239, 73750, 197976, 210902, 150549,
    45927, 78932, 114372, 19991, 9428, 78982, 82287, 26703, 105905, 164986, 157328, 170529,
    211227, 122364, 103367, 210947, 116436, 224223, 204976, 259410, 161719, 175440, 186835,
    181943, 90517, 220962, 97438]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [44102, 43, 39805, 28378, 25045, 22280, 68771, 146653, 50354, 136249, 22732, 77917, 59381,
    22578, 126874, 50369, 167189, 7430, 8275, 59258, 145452, 59455, 59643, 31986, 91855, 18051,
    18073, 39870, 29596, 41414, 155, 45200, 45242, 84619, 23196, 184678, 184730, 8115, 73750,
    197976, 78932, 167128, 45080, 8259, 1196, 45145, 184714, 160327, 147571, 8555, 45927, 64457,
    145656, 114372, 146530, 9428, 82287, 183272, 164986, 157328, 192673, 42140, 54856, 210947,
    218847, 153575, 37786, 186835, 140998, 33370, 264437]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [44102, 43, 28378, 25045, 146653, 6835, 44296, 430, 184556, 22483, 77917, 25108, 44168, 33975,
    22578, 59381, 167189, 126874, 70587, 76860, 7430, 7734, 39870, 31252, 97488, 91855, 18051,
    18073, 34256, 44895, 86073, 72446, 45200, 84619, 34238, 120746, 197976, 99447, 64457, 106698,
    157299, 44201, 145452, 8259, 17994, 45145, 23196, 121774, 157239, 8555, 45927, 52509, 154653,
    23079, 114374, 23471, 146530, 69503, 88078, 35748, 81254, 19322, 211227, 47659, 109739,
    254535, 246724, 37786, 77755, 49580, 140998, 85662]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [44102, 25045, 95806, 28378, 6835, 22483, 184556, 17328, 44296, 17056, 25116, 430, 126874,
    59381, 31252, 31233, 7734, 164219, 86073, 140295, 120500, 34122, 162739, 34256, 151119, 7875,
    41414, 24086, 44201, 76916, 89692, 29917, 164098, 120746, 44895, 180545, 8555, 150549, 60475,
    38840, 109575, 154653, 172825, 106698, 120053, 174032, 175885, 11316, 211227, 185224, 25389,
    17994, 34238, 121774, 91882, 9134, 136860, 23079, 42651, 19991, 69503, 100459, 106775, 192588,
    101149, 78982, 157299, 19322, 170529, 200239, 157486, 115789, 122364, 185274, 116436, 224223,
    228487, 204976, 259410, 37786, 175440, 243089, 77755, 186835, 49580, 181943, 205324, 90517,
    16630]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [44102, 28378, 6835, 25036, 63913, 24054, 25108, 127370, 22483, 120489, 59180, 89673, 44296,
    430, 70587, 127126, 120540, 59381, 59503, 6921, 17328, 7023, 44201, 145452, 167169, 76860,
    78202, 41115, 28037, 450, 63929, 67996, 189642, 16949, 72664, 127333, 167816, 221322, 167776,
    68432, 170044, 40934, 7368, 25570, 151119, 141086, 44822, 7177, 1196, 164204, 201946, 72804,
    91568, 187723, 90877, 96031, 95911, 29392, 8440, 201870, 100729, 149983, 84510, 50997, 34256,
    72676, 7700, 233190, 25336, 1302, 98984, 25444, 50883, 164083, 91536, 43821, 188289, 173703,
    251630, 167327, 34583, 40896, 78899, 800, 175011, 201957, 34415, 38704, 87439, 42087, 22986,
    119798, 44895, 174286, 1093, 17994, 118430, 136057, 85677, 68420, 71119, 7237, 70730, 65097,
    31514, 44527, 182989, 183025, 45200, 45268, 86073, 87421, 51948, 121154, 167363, 8813, 45493,
    52509, 32240, 18429, 38925, 34955, 119202, 149884, 198785, 91967, 138309, 193649, 45412,
    227093, 60475, 174458, 149857, 68484, 184775, 201993, 98954, 155846, 42651, 25807, 26126,
    86625, 178437, 46945, 11678, 129775, 122371, 54327, 169116, 26341, 82619, 93145, 1811, 79859,
    9011, 9035, 1891, 127755, 190023, 127776, 217095, 156735, 140412, 184983, 3702, 140360,
    164698, 115220, 180894, 45765, 19688, 8555, 8568, 45882, 179725, 197796, 168985, 28541, 86518,
    38840, 129476, 102316, 109085, 127606, 40072, 125634, 69480, 70888, 156621, 96178, 80001,
    198887, 33791, 54344, 71485, 20095, 84902, 117858, 72500, 80054, 175885, 32567, 97661, 19322,
    42504, 9468, 121980, 35826, 202041, 211227, 185224, 102924, 54160, 73638, 64558, 202058,
    24785, 185061, 61247, 128892, 226462, 115442, 127511, 39261, 125396, 142063, 77462, 92516,
    60732, 46364, 71699, 141126, 146460, 157508, 85878, 10823, 18527, 134260, 182383, 167775,
    189596, 134680, 80892, 115487, 29797, 53625, 138148, 101108, 192549, 96528, 32289, 32523,
    92657, 82296, 10093, 202028, 70902, 183022, 47058, 34860, 92434, 113420, 147418, 136132,
    250914, 121566, 121052, 32320, 109481, 128870, 93406, 250776, 78502, 41552, 82544, 53385,
    10672, 43557, 147985, 29013, 145743, 112586, 138522, 46375, 237070, 164678, 109190, 71364,
    136860, 66755, 127826, 46866, 117845, 108963, 174067, 159036, 185240, 73441, 54580, 205583,
    237287, 170795, 241408, 254668, 209621, 198951, 259342, 235848, 79115, 258328, 82724, 115998,
    103278, 12393, 79128, 197647, 91083, 202127, 242006, 142480, 148059, 180302, 12490, 242032,
    221489, 12562, 229873, 145797, 136415, 90231, 125995, 229511, 36142, 142624, 248754, 165256,
    228279, 155156, 88544, 177154, 55459, 148232, 142993, 13215, 162458, 126132, 207128, 202293,
    130951, 202307, 253198, 27236, 116368, 103721, 70504, 150312, 85354, 13555, 229956, 106098,
    199236, 182589, 165639, 131124, 116545, 202353, 131161, 185981, 47888, 93582, 153006, 182624,
    79539, 181499, 160160, 93678, 131414, 159652, 263021, 143555, 167529, 69947, 242074, 143676,
    251819, 168536, 260536, 161068, 37095, 202464, 143998, 111036, 236865, 69964, 208063, 201445,
    106959, 131708, 107877, 242083, 118929, 242676, 131801, 236908, 202527, 97718, 48762, 161434,
    228515, 14701, 151727, 146082, 137191, 56814, 246696, 202586, 202604, 150773, 56913, 234561,
    98851, 27526, 63097, 202630, 75854, 181851, 57338, 224983, 202698, 126504, 166454, 244110,
    228683, 217061, 119112, 186717, 247179, 70139, 100678, 244424, 169264, 137287, 239502, 113018,
    63405, 57637, 95085, 177926, 148809, 33245]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [261566, 235638, 186830, 85380, 111748, 33277, 249268, 77755, 49580, 154319, 181943, 133309,
    140939, 49680, 249336, 221299, 240920, 146211, 156227, 89052, 15987, 135718, 178965, 202781,
    16142, 124259, 234303, 236321, 210628, 232187, 97780, 163905, 231641, 210650, 242165, 228795,
    202880, 245543, 234347, 207186, 16572, 172601, 251380, 149125, 151085, 231038, 156346, 208668,
    38358, 101608, 175683, 247028, 172665, 202975, 90625, 260077, 162216, 70269, 124790, 239169,
    50240, 203002, 187289]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [24997, 23980, 42313, 22329, 74, 100705, 39838, 158445, 44168, 31252, 97488, 137413, 77937,
    135848, 78331, 28400, 40760, 22682, 33627, 108765, 64993, 31456, 78669, 25075, 187315, 24086,
    17075, 68322, 173950, 193201, 393, 127387, 182967, 72843, 17887, 80777, 159084, 140295,
    113730, 7929, 50428, 16880, 87673, 218953, 7834, 50477, 91796, 81389, 17502, 34238, 31531,
    18905, 184254, 44867, 107587, 98760, 68054, 170051, 17713, 167250, 28635, 45252, 157214,
    51281, 236641, 113191, 66270, 125067, 178341, 77129, 22890, 715, 7875, 169395, 170259, 64119,
    121781, 198554, 25525, 59970, 86342, 41073, 184854, 207368, 52431, 169409, 71379, 19013,
    68464, 8900, 46629, 137577, 18613, 154653, 151880, 87760, 172825, 23079, 106775, 129986,
    152033, 137437, 31391, 165077, 46351, 61275, 41337, 34122, 141202, 81756, 180469, 184886,
    70857, 125456, 159781, 108557, 92055, 38978, 175599, 34673, 164466, 160372, 167947, 158545,
    23426, 34846, 9794, 19280, 26106, 71470, 61621, 77268, 47396, 77357, 106698, 157299, 35770,
    35450, 130018, 136656, 214829, 81254, 195414, 106431, 23110, 81976, 162980, 170529, 99059,
    92481, 11513, 167353, 39204, 40594, 38865, 4090, 109539, 141140, 90742, 29767, 70751, 18051,
    189889, 179051, 23298, 77043, 99420, 206016, 8848, 92180, 147726, 121326, 105951, 137879,
    164607, 9381, 100459, 250994, 29831, 188860, 53685, 92633, 193242, 212493, 120053, 115408,
    89970, 165031, 81875, 184295, 160444, 217012, 200967, 73950, 79040, 29842, 44031, 109338,
    190102, 9516, 147002, 3408, 102575, 106029, 67064, 69245, 125832, 3536, 71338, 3604, 32337,
    54305, 3641, 44065, 84799, 228250, 90186, 243303, 65619, 119439, 82978, 130773, 86868, 88564,
    109997, 229922, 203242, 260747, 259810, 116394, 145903, 205845, 203547, 264856, 75074, 202395,
    203558, 226669, 242281, 114825, 27360, 36884, 153118, 193925, 163853, 165749, 261276, 123108,
    14280, 72057, 192939, 107161, 210431, 111060, 72608, 203593, 149547, 62825, 56695, 56707,
    154876, 243242, 258194, 37381, 168584, 155592, 56956, 178883, 104514, 166211, 132709, 212362,
    29098, 94934, 119663, 175420, 37786, 225026, 212066, 111678, 263042, 173456, 99191, 154277,
    246870, 147253, 57718, 87166, 144912, 205324, 149733, 90517, 210602, 238164, 166656, 239836,
    41823, 124280, 83881, 208524, 133596, 247233, 16630, 38271, 187664, 202928, 202956, 174351,
    235287, 187232, 84188, 247326, 114147]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [27, 59095, 6801, 22278, 31233, 167164, 97475, 120500, 31414, 44118, 106, 29574, 135867, 188248,
    22538, 105876, 95806, 50582, 203132, 78763, 64265, 129270, 22771, 17778, 43496, 164219, 89692,
    108792, 34176, 100741, 51432, 68129, 28561, 71041, 73109, 187683, 66345, 99447, 197440, 69689,
    87477, 78744, 25428, 24308, 125108, 149931, 100401, 158925, 78410, 1500, 8580, 106670, 96144,
    84859, 9313, 220551, 2349, 65515, 190196, 35792, 187392, 226620, 54150, 151580, 115789,
    122364, 23592, 53425, 87496, 35955, 27118, 264139, 153029, 214611, 67586, 21601, 196354,
    247433, 175440, 140996, 240813, 87199, 140130, 150445, 99220, 151100]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [6801, 33536, 118216, 16873, 63748, 25045, 97475, 68769, 106, 6945, 29574, 44114, 38489, 22578,
    76866, 176249, 167195, 255, 6967, 17216, 29383, 7003, 167164, 45008, 72446, 164219, 67971,
    31218, 59364, 28473, 203132, 51432, 192242, 147521, 167682, 39866, 65904, 73893, 28074, 29227,
    23196, 60027, 95866, 100741, 50940, 39853, 187683, 78410, 35393, 127420, 24115, 41239, 84619,
    43496, 91716, 91855, 18073, 64036, 129270, 51071, 60253, 164362, 42477, 99447, 84836, 64457,
    213042, 198923, 101945, 24308, 149931, 141798, 44566, 72467, 43532, 106670, 97588, 89760,
    197440, 88078, 221370, 2349, 241792, 96307, 28989, 167381, 187392, 200239, 217457, 88000,
    209612, 205801, 109739, 180237, 167408, 195784, 230894, 153029, 211750, 21601, 75956, 124054,
    253963, 205191, 140998, 203791, 99220, 151090]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [70274, 16805, 6801, 106, 68769, 7003, 22278, 164, 97475, 28440, 38489, 31195, 265, 70711,
    31761, 167682, 134196, 44118, 167209, 28473, 64036, 107035, 203132, 65904, 167195, 167164,
    22538, 91766, 8336, 28074, 72446, 23196, 95866, 64457, 3885, 164184, 1159, 84618, 91716,
    91855, 98167, 100401, 60027, 18073, 119824, 60253, 175863, 168021, 141907, 170501, 46182,
    145569, 54150, 24115, 45008, 164217, 73109, 44566, 163684, 19645, 102337, 1500, 43643, 97588,
    46014, 9313, 174271, 170389, 106760, 221370, 120014, 35490, 28989, 73973, 74014, 10294,
    151580, 217457, 20400, 69689, 113949, 157537, 12371, 167408, 36453, 205191, 16038, 49834,
    182036, 151790, 237435, 151100]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27, 59095, 70274, 169386, 187306, 22278, 50306, 31195, 70711, 68769, 164, 167209, 107035,
    105876, 44118, 95806, 38489, 44608, 31761, 231724, 8113, 28440, 29383, 22538, 22781, 238971,
    147521, 24292, 164184, 18235, 158925, 175863, 121802, 45562, 7734, 78744, 84618, 45138, 91716,
    91855, 164219, 25906, 100401, 87633, 176668, 118496, 190196, 187392, 54150, 20400, 69689,
    137936, 147835, 203197, 203727, 151628, 36453, 165508, 247095, 204767, 62699, 165971, 240813,
    151790, 128557, 140160, 84053, 237422, 237435, 151100]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [16805, 6801, 24997, 23980, 42313, 16873, 68769, 33536, 97475, 22329, 30855, 74, 39838, 106,
    76866, 7003, 17183, 22578, 167164, 25149, 44168, 29213, 78331, 40275, 17074, 22811, 25075,
    38489, 22682, 28440, 59271, 7118, 25261, 24071, 22538, 167195, 64993, 6967, 97488, 17216,
    59331, 25525, 17255, 17887, 28074, 167682, 77129, 39866, 65904, 127420, 247342, 64036, 72446,
    95866, 141798, 127387, 203132, 40760, 200658, 31453, 50469, 25428, 41337, 170051, 23196,
    28473, 51071, 51281, 78216, 164184, 84619, 45252, 91716, 178341, 108557, 32222, 59970, 7777,
    45008, 41239, 91855, 98167, 18051, 34349, 84636, 44566, 7906, 70857, 64457, 97588, 18613,
    154653, 23426, 206461, 19280, 155346, 26106, 170501, 221370, 149403, 145597, 66977, 28989,
    203458, 147002, 92481, 88180, 53195, 106029, 47219, 18214, 70751, 29227, 125067, 86342,
    141202, 60027, 119824, 43532, 120890, 125435, 179051, 117630, 198769, 106043, 164466, 160372,
    46014, 170389, 219209, 9381, 90939, 71470, 88078, 129986, 47396, 188860, 164799, 53793, 79040,
    29842, 162980, 190102, 200239, 102575, 203158, 130102, 67064, 69245, 134835, 109529, 27016,
    115888, 209612, 228250, 12710, 167408, 213550, 86868, 127033, 152729, 143225, 203547, 262657,
    203807, 227707, 165749, 215767, 210431, 189369, 243614, 208384, 75956, 124054, 113702, 186789,
    205191, 154277, 101506, 63473, 57716, 148911, 166721, 221203, 230283, 203082, 166902, 16516,
    202928, 203355, 114147]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [79450, 63748, 70568, 31252, 77937, 6945, 100705, 158445, 28400, 126874, 176249, 255, 67971,
    44114, 77917, 193201, 8115, 25045, 162927, 50940, 39853, 60253, 31531, 24086, 87673, 169395,
    64097, 71379, 4090, 29767, 66270, 59643, 25389, 184854, 141907, 84836, 89760, 23079, 145656,
    53579, 184295, 117894, 10597, 165089, 185410, 254535, 205845, 230890, 263042, 253963, 99191,
    99220, 198525]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [39776, 79450, 63748, 6823, 44143, 59319, 6945, 126874, 193201, 44118, 102048, 67971, 134196,
    22280, 25045, 77917, 22789, 163996, 255, 162927, 7716, 50940, 17860, 29385, 8259, 7646,
    158899, 169339, 40620, 169395, 9825, 61275, 86176, 91862, 45145, 18382, 60314, 193570, 64097,
    189912, 155241, 8956, 53579, 217012, 196892, 109388, 10597, 32351, 165089, 54624, 142460,
    4391, 205845, 198525]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [30836, 39776, 6823, 22212, 44143, 212459, 31252, 188733, 77917, 149853, 22789, 44118, 134196,
    22278, 255, 100705, 28408, 67971, 66270, 78185, 7716, 29460, 17188, 24153, 64097, 29767,
    24086, 24308, 91862, 60314, 107035, 91913, 96281, 23079, 196892, 10597, 105499, 140128,
    255346, 196859]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [39776, 70274, 22212, 100705, 70568, 31252, 28408, 163996, 44118, 134196, 22278, 31761, 24086,
    66270, 31531, 87673, 78185, 17247, 167250, 107035, 9332, 151742, 29767, 108765, 34122, 17713,
    184854, 163684, 105951, 23079, 120014, 184295, 200967, 35490, 10294, 4090, 165089, 123108,
    72057, 32952, 253963, 166739, 238895]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [6785]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [6785]
private theorem eq55 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [27, 59095, 6835, 44118, 95806, 158445, 39838, 72624, 25108, 50306, 135848, 167128, 63782,
    187315, 31187, 16880, 137413, 44296, 70633, 17328, 124851, 7163, 84404, 450, 78669, 39902,
    17075, 31233, 184162, 64132, 59851, 96027, 90683, 34076, 29496, 126815, 107035, 50582, 34176,
    134220, 140295, 7946, 17613, 173699, 28635, 91796, 44921, 91855, 164219, 7676, 59829, 40918,
    28494, 172812, 86176, 70751, 201969, 23001, 76937, 178389, 68054, 251630, 31841, 51175, 78763,
    17994, 800, 95898, 118430, 7989, 7262, 184232, 180738, 158925, 169395, 170139, 17713, 68847,
    84618, 25906, 233186, 44822, 64119, 64257, 127161, 84601, 141744, 17778, 45138, 97550, 178341,
    102139, 7734, 78744, 86075, 45043, 34122, 129334, 129375, 9011, 117712, 60770, 109047, 19645,
    170246, 87748, 184468, 201323, 157438, 127554, 9697, 2954, 203968, 8568, 180929, 71263, 46647,
    203996, 127595, 154652, 34846, 106698, 129691, 52748, 33828, 64514, 3477, 173125, 61942,
    61998, 100850, 52357, 39223, 19490, 93398, 73441, 20455, 26341, 46364, 82617, 146460, 46375,
    29917, 200888, 52431, 121777, 180545, 102672, 180265, 198065, 102359, 121829, 159021, 9134,
    113903, 2909, 45765, 128919, 134244, 175599, 8900, 193693, 121326, 163722, 70765, 164470,
    42252, 173756, 84677, 158545, 176668, 215954, 170395, 220551, 193242, 200206, 157299, 147761,
    165031, 52734, 10126, 248440, 163395, 107324, 92866, 115434, 179775, 61764, 114593, 180133,
    10324, 130230, 194116, 53047, 209885, 117912, 26292, 93329, 54150, 100871, 64554, 136348,
    129735, 24787, 30238, 107611, 69689, 78502, 53312, 122364, 226462, 23592, 82107, 2622, 203197,
    26322, 165077, 3656, 142063, 109539, 71699, 12091, 109188, 120918, 1500, 8709, 71160, 1560,
    162346, 156774, 225214, 53512, 9753, 101633, 138033, 66755, 195477, 105951, 172825, 42651,
    61135, 190196, 46945, 179996, 92925, 99658, 20291, 24711, 90040, 69344, 185198, 85074, 60618,
    53228, 212427, 10603, 81278, 3536, 29738, 211309, 81099, 61258, 102964, 179439, 194222,
    206497, 137437, 192620, 130083, 204054, 71322, 11513, 157486, 62045, 82581, 90742, 190408,
    116032, 249876, 35955, 64665, 28796, 145777, 141455, 27110, 55322, 195816, 36302, 116299,
    90372, 180591, 241884, 122618, 171181, 204288, 36384, 152582, 55547, 143014, 253198, 204325,
    27221, 185890, 4906, 55609, 247095, 23681, 122799, 204362, 152820, 69884, 204371, 204419,
    47939, 258097, 139203, 204437, 204470, 204505, 203558, 241481, 188109, 261479, 259649, 56196,
    100593, 225056, 99935, 143745, 233480, 204572, 237144, 204602, 251032, 198003, 204613, 122985,
    159314, 204655, 93969, 207973, 157165, 165862, 183931, 21368, 263305, 169995, 204707, 204735,
    207047, 204767, 203433, 62699, 202483, 212583, 214611, 225188, 139409, 173814, 227218, 191230,
    48616, 123493, 117057, 227981, 204915, 94434, 111323, 204938, 204950, 178899, 63097, 28310,
    194574, 119340, 57077, 205018, 210033, 114087, 250167, 188540, 254060, 205036, 104806, 262424,
    108503, 216178, 33103, 94836, 153794, 189676, 250905, 94878, 252836, 262081, 126504, 244110,
    181917, 205110, 29098, 94934, 119663, 37786, 263697, 6641, 175431, 175440, 37846, 205270,
    49680, 15863, 186865, 240920, 205324, 149733, 205350, 180534, 137372, 260328, 205953, 15987,
    189129, 205366, 233876, 260994, 254812, 168295, 227934, 239586, 208615, 178206, 205391, 39680,
    16501, 242167, 202880, 245543, 233896, 207297, 223446, 87296, 146407, 30798, 23909, 172601,
    222018, 90579, 203617, 16643, 250411]
private theorem eq56c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [242192, 202956, 84126, 162186, 172669, 112262, 58888, 97440, 145394, 158396, 22127, 85646,
    90620, 50159, 158411, 237422, 16759, 237435, 134010, 89657, 151090]
private theorem eq56c450 : m56c0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [197473, 63833, 22378, 68769, 100705, 169386, 22309, 87403, 25079, 70597, 7131, 481, 120500,
    63980, 33985, 81320, 31409, 168397, 71003, 150448, 173946, 31215, 50428, 33613, 22301, 68373,
    135867, 188248, 193036, 8194, 33627, 31480, 42085, 34379, 25353, 33669, 1131, 691, 120548,
    78568, 118243, 98992, 19572, 115173, 98140, 159084, 197499, 34200, 141685, 120341, 59904,
    105821, 59644, 164200, 1148, 34238, 34161, 34296, 28083, 95910, 44608, 72739, 25326, 238971,
    86221, 24506, 34210, 91556, 197577, 125001, 44959, 1367, 33770, 96055, 154636, 121533, 195438,
    10415, 61275, 1085, 120876, 78674, 87694, 137977, 76956, 52446, 101705, 156747, 2060, 176705,
    164698, 34665, 8849, 125576, 40046, 81560, 61851, 159143, 157375, 26910, 127709, 77418, 95968,
    72757, 164026, 134445, 203478, 170259, 31695, 203759, 119200, 159771, 206278, 9666, 219175,
    150927, 79909, 192481, 113848, 121238, 71169, 70865, 134669, 150536, 150549, 106032, 189586,
    96152, 120428, 121337, 109575, 102306, 19860, 52555, 51612, 45562, 86439, 109277, 120038,
    114547, 69324, 136656, 211291, 224167, 3448, 52309, 3498, 169010, 106086, 11432, 91001, 11456,
    97689, 71617, 167353, 11585, 194790, 74037, 70461, 10569, 114239, 71658, 118344, 3606, 78377,
    64598, 112587, 121689, 32384, 18905, 1152, 2677, 120770, 41239, 89877, 176768, 77964, 169413,
    96255, 125456, 206435, 188800, 3702, 19126, 172924, 136092, 42470, 46572, 117646, 8925, 39927,
    203763, 84859, 164584, 126958, 147584, 102264, 206464, 183156, 100475, 46216, 174563, 150375,
    89934, 32534, 11163, 52764, 187855, 32567, 134796, 172989, 169912, 9548, 11521, 203738,
    152088, 160459, 114211, 23580, 26949, 93428, 41615, 173230, 195584, 91028, 115664, 175371,
    35728, 102669, 71365, 242846, 116102, 262959, 206032, 243678, 62322, 165365, 12895, 254903,
    247854, 208912, 65632, 181343, 219495, 160248, 13256, 152649, 128669, 23668, 222839, 241248,
    226669, 224547, 162809, 37017, 153208, 174118, 225559, 197161, 56453, 24883, 37232, 247383,
    205782, 208095, 156912, 198415, 41647, 14935, 179893, 6304, 100282, 37601, 197251, 206681,
    254461, 174365, 206697, 206718, 153864, 206729, 21601, 111583, 156103, 206761, 161711, 208402,
    208418, 132813, 217061, 186717, 196354, 111678, 169268, 95012, 252305, 137324, 241094, 210582,
    87167, 206332, 251586, 208584, 262747, 206805, 209093, 234330, 228795, 206825, 206841, 133816,
    162086, 41925]
private theorem eq57 : m56 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [42313, 22233, 173679, 44201, 172735, 78202, 22467, 22322, 29383, 31252, 126889, 127330, 120489,
    68129, 59194, 428, 17900, 59209, 298, 18235, 172757, 40485, 89700, 174240, 156566, 30956,
    120804, 84479, 8074, 102841, 2513, 974, 120862, 136269, 25537, 7188, 189742, 65329, 137702,
    41031, 71126, 3090, 18192, 134421, 86037, 66278, 25389, 173998, 29529, 90707, 156716, 120590,
    154589, 17909, 29786, 29944, 147446, 61392, 222626, 38970, 127474, 101075, 31322, 100490,
    196960, 135938, 41337, 31333, 8440, 25402, 170075, 113298, 45619, 100987, 173737, 73535,
    138539, 19242, 89779, 117845, 80034, 102829, 183349, 40158, 170621, 70431, 10441, 190272,
    102937, 44065, 101860, 100198, 242657, 36262, 204272, 126160, 28828, 55826, 223038, 5800,
    223202, 243855, 191672, 6701, 263467, 91210, 215700, 255288, 240143]
private theorem eq58 : m57 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [44102, 42313, 22538, 74, 173679, 22498, 68129, 24086, 44201, 89700, 120489, 29383, 428, 28400,
    59209, 17909, 156566, 108765, 120806, 120862, 137702, 22890, 65097, 50477, 25428, 86037, 974,
    18235, 29529, 65329, 113298, 72676, 71126, 38970, 106662, 189963, 3090, 100490, 17959, 18192,
    31333, 8440, 25389, 136585, 29944, 61392, 100987, 150934, 138053, 195519, 101001, 127474,
    86333, 137901, 101075, 102937, 212942, 44065, 55826, 131439, 206618, 79405, 118146, 6701,
    263467, 58649]
private theorem eq59 : m57 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 18 24 m59 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [6785]
private theorem eq60 : m57 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [6785]
private theorem eq61 : m57 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [44102, 23980, 42313, 22378, 25036, 74, 22278, 25075, 100705, 70597, 22538, 120500, 28037,
    78331, 173946, 193036, 108765, 28400, 127370, 31252, 188240, 44201, 24086, 34415, 128771,
    68322, 105876, 81044, 120489, 28083, 95910, 50428, 34238, 29633, 25353, 100401, 34256, 72676,
    44608, 42085, 69178, 29383, 7630, 159084, 151119, 118243, 164026, 34583, 164204, 72804,
    207061, 65097, 50477, 31514, 7177, 189844, 250776, 66270, 44959, 1131, 141202, 34665, 194790,
    128870, 147835, 127150, 40594, 59970, 8440, 59644, 77129, 50997, 89692, 8675, 34955, 149884,
    198554, 96152, 101001, 109575, 23079, 45562, 92657, 102557, 89970, 102924, 167353, 39204,
    74037, 160459, 71658, 67064, 42125, 71338, 32337, 20423, 92516, 211342, 29767, 183025, 61275,
    41337, 170051, 18905, 41239, 31556, 170259, 169409, 180469, 108022, 206430, 156789, 3702,
    134669, 150934, 150536, 120965, 34673, 147726, 160372, 86333, 38840, 61522, 84859, 81560,
    52555, 156621, 96474, 212493, 61716, 80054, 142370, 203493, 187392, 93422, 26939, 3604, 4090,
    195584, 185274, 87496, 160248, 202293, 210282, 251931, 222839, 77679, 145903, 150312, 162809,
    206618, 169817, 111060, 118146, 189323, 178883, 163227, 181849, 21601, 161677, 186680, 217061,
    186717, 70139, 15504, 217035, 111678, 163269, 203404, 215503, 162632, 140996, 240813, 49763,
    250347, 58544, 228795, 16572, 140160, 241393, 106378, 84053, 151085, 112224, 235287, 178224,
    198646, 247326]
private theorem eq62 : m56 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [197473, 87403, 169386, 68769, 25363, 22309, 33985, 71003, 68373, 22301, 102048, 68129, 135867,
    34296, 34200, 31480, 72739, 120862, 22890, 86221, 22682, 168397, 24504, 1085, 120876, 34210,
    137702, 91556, 59904, 63980, 25428, 19572, 72757, 86037, 71041, 65329, 1148, 141685, 125576,
    150549, 106670, 189963, 117859, 109277, 127709, 70461, 28561, 18235, 115173, 125067, 96055,
    120548, 238971, 31695, 9666, 150927, 183259, 147875, 106032, 8925, 102306, 101075, 147757,
    183156, 150375, 10067, 32534, 187855, 203738, 114211, 64598, 24494, 112587, 44065, 47687,
    92547, 71365, 32384, 128669, 143152, 241248, 131439, 79405, 153864, 202650, 161711, 208402,
    259410, 196354, 206166, 227007, 169268, 252305, 241094, 58649, 206841, 187664]
private theorem eq63 : m62 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [24997, 22329, 41115, 24054, 135867, 70587, 40760, 34200, 22483, 102048, 218953, 68129, 29574,
    25444, 203132, 33627, 24308, 34296, 31456, 45268, 70967, 22890, 68432, 236641, 19572, 1196,
    125067, 7237, 22771, 64253, 63980, 22682, 71041, 43496, 65329, 179140, 34210, 91556, 40904,
    44895, 59904, 18965, 150549, 106670, 68484, 101075, 121621, 10610, 53425, 28561, 28074, 25428,
    18235, 24153, 42068, 1542, 91882, 18546, 206016, 137561, 182383, 127826, 106032, 28541,
    167947, 18613, 102316, 46866, 150375, 10067, 226620, 165069, 109481, 44065, 71364, 84799,
    93145, 207717, 36453, 264139, 128669, 143152, 262993, 152813, 116394, 247179, 259410, 196354,
    100678, 247433, 57561, 149087, 189547, 187664, 156346, 99220, 114147, 50240]
private theorem eq64 : m62 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 18 24 m64 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [6785]
private theorem eq65 : m62 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 24 m65 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [6785]
private theorem eq66 : m62 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [6785]
private theorem eq67 : m56 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [6785]
private theorem eq68 : m56 ||| fastAccum 5865 maskTab 15 pool (4, 1, 2) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-8,5) (1,0,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-8,7) (1,0,1) R09.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-8,1) (1,0,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-8,3) (1,0,1) R09.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-8,1) (1,0,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-8,3) (1,0,1) R09.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-4,1) (1,0,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-8,5) (1,0,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-8,7) (1,0,1) R09.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-4,3) (1,0,1) R09.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-8,-3) (1,0,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-8,-1) (1,0,1) R09.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,1,2) (7,-8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-8,-7) (1,0,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,1,2) (5,-8,-5) (1,0,1) R09.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-8,-7) (1,0,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-8,-5) (1,0,1) R09.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-4,-3) (1,0,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,1,2) (3,-8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-8,-3) (1,0,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-8,-1) (1,0,1) R09.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-4,-1) (1,0,1) R09.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,1,2) (1,-2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-8,-3) (1,0,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-8,-1) (1,0,1) R09.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-4,-1) (1,0,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-8,-7) (1,0,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-8,-5) (1,0,1) R09.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-4,-3) (1,0,1) R09.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-4,-3) (1,0,1) R09.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-4,-1) (1,0,1) R09.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-2,-1) (1,0,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-8,7) (1,0,1) R09.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-8,5) (1,0,1) R09.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-8,5) (1,0,1) R09.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-8,7) (1,0,1) R09.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-4,3) (1,0,1) R09.union m56 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-8,3) (1,0,1) R09.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-8,1) (1,0,1) R09.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-8,1) (1,0,1) R09.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-8,3) (1,0,1) R09.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-4,1) (1,0,1) R09.union m56 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-4,1) (1,0,1) R09.union m56 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (4,1,2) (-3,-4,3) (1,0,1) R09.union m56 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 23 dirs17 dirs23 (4,1,2) (-1,-2,1) (1,0,1) R09.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,1,2) (0,-1,0) (1,0,1) R09.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 23 dirs17 dirs23 (4,1,2) (0,-1,0) (1,0,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo2.R09.NegY
