/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R09Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R09.PosX
/-- Packed bitset 0 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask0 : Nat := sunMask% [
  "f0c0cf23efa29fd0af13dff909cf8ffffffff8c88f4fcce40fff8031ff9f28c2fc00c88000d0f4f2e6aff0",
  "faa020cf8010e280b1d39f05cff83bf3fff0008fabefaaffffff3f2faa19119fffffff8888cc4f4ce4ffff",
  "ffddfddf0002f4000180fffffff2a7a3f010e4fc8cf8000280g12/aaaafeg241/8418f45ffc5ffffffc8ff",
  "a8ff339fffffffc88b8f4fffec4ff5c8d9b99f622ff6480b8040f1d4fffffff851b0601580f0038071f1d5",
  "438b886a23f6g121/2f88ff7ef8ff7b99ffaafffffb99ffffffffeedcfffeceffffafff7fddff6eefff2a9",
  "8ff2e8cff2feaff2b8aff2ac8ff2aa9ff7fddff7a98fffaafff22fff377ffba22ffb262ffa6ag10/eaaffe",
  "6ffff63ffff3ffffff222ff6666ff6362ffffaaffaf63ff2626ff2aaaffa333ff733bffa3a2ff6ff50cfc9",
  "cf88f222a3400fa948888fffffffcccccc4f44eccff888d5319f4002f44080805311f5f2a6a2f410a06004",
  "804023c15115954180887b33f7f2f09f23ff84b3ff9133ffb92af08fffffffaffc8c6ff4e6fff0af3ff19f",
  "f2f2f4aaf88f66ffe4f2f6a2f6f0a82afcc022f29fbbf99d23f0882ff6f6f00f8f014fc0820f81ffffff2a",
  "0f8fffffff8a8fcc4f5fe40fff80113f9ff10ff488ff88ffffffffafa2f41fa0644fc4100f81755ff5018f",
  "883b3ff7f5c4cf45cfcfd6f4c744efec7fcfdfffffffcceccc4fc4e56ff6e6ffffff54c6f4f4c4cf44c4c6",
  "feeff6f4d4e4efccccf4c6c4dddddd65cdcc7ff7f7f0088f515f9fc2008f444feg13/cf888fcf4cef4ff08",
  "f51f1ffc006ffffffff4000cfffa6fff111bf60048f40228fdbf19f41828f6efefff2a6af67efeee3efab6",
  "2afae6aa2ffffffffeaaeae6ff6ef6ff2aa73b3bf66e6fe7bf3bbe2a2eefffffff2b2abf2a6aa6aa2bf73f",
  "3ff63a2aaeab2fef00fbf034fb0821fb108ffb8080fbfffffffaaffbecfcffcfffff0113fbf010ff4000fb",
  "0020ff4fffffff0ffb0a88ff8800fbf111fb5919fb9aa3ff6f8accf296fc4822f85002fac08248fffffff9",
  "8ac8c4f64ef0ff68411359f2226f6ffffff0f2fc4ffffffff34a4a8ac8c1026841f359511a4fc3a27f6fff",
  "fff454fc4ffffff445ffc5c44cfffffffeeeeef4f44e44ff4c4ffffff54fff445c4c4fffffff6e6e6f455e",
  "4eccccc4447c4dddddd45d4cc6e6ef6f9199f155f9f93119ff31fbf1911bfffffffdddddf7ff5ff1ff99f1",
  "1319fffffff11119ffffffff3b7fff111bf313f9fffffff9ff9bf31d19fffffffff219f2f6f9faff39f6f6",
  "fff2f219fffffffafa99fefedff2ff19f3f3f9faf23ffff219f3f3fdfffa7bfff31bfafad9f2f2b9f3f319",
  "f2fa1ff2f23fff44cdff56fd4c644d7c45ffccc4fdfffffffeeeefecfccfceff6f6d5f5dfc466f4e444d4f",
  "f44d4f6e6f6fff6f6e464dce446d4ffffffc5f4dcff77f7ffffff01cf808300f10a0ff80842ffffffff8f8",
  "c9ccfccec0ff0f81131ff0082ff0f20f01511dff2a6a2f011a02006a00f02a05555df1191993f62f6f3119",
  "f474f82b233ab0a2fa8aa898fffffff8a898e4f45e40ff1c03333bf0a03f522f980028ff4f7efe6f219a06",
  "645d6f2038c13119503898a2af3feffc4cf4defc4d6c5c544cfedcccccfffffffcecccf4fc4e46ff6e67ff",
  "fdf54cff444f4c745cfc4f7fff7f4d4e4f4c4d4cccfec55f7df45c4cf6ef6f6f444ffffffffef44f564fff",
  "d6e66ffffffffecccfcffffff6ff4f4fdfdff64c6f4644cf46444f4f6fef6ff54f47555f56456fff557f56",
  "5ccfefffffff240dfffffff82f0d1131ff96a22ffffffff8f8fdd4f45f50ff0d11335ff2222f7f210d18a8",
  "8dff2f6f7f210f1aa8cddcaaad93333f71380d96a22f7f444dfffffffd777f5444ffc4ce4dfffffffccccf",
  "c4f44f4eff6fe55f5ff4446f45555d5fffffff7f7f7f5f5ff6444d44cc6d4ffffff45c4dc6e67f6f20faf4",
  "76fec8240a5020fe81a00afffffff8a88afffffff0ff0af3335bf8b8afc0204a0aaafeffaafaaf315b9f20",
  "4e00f02a01311b583cfe8bbbbg14/a222a3322fabfa2fafffffffaaeaaf6f67e72ff2a3b373bf2222f7222",
  "3a73222e7fffffff333f32636a3666ee73333b723b2abafaaffff22aff14fa0f201b9fffffff804affffff",
  "ff898acff44e4fff0a0fffffff892f4ff88a8f008e4f2a6a2f030aff11ff5f002a0f1f1b7f581a8fa22f6f",
  "0009f095f94c20097000fbd09009fffffff88989c4f4cff0fff9491319f2222f60f0f940020dffaa6b6f33",
  "2b622fc9411139591119541809c2a22f6"]

/-- Packed bitset 1 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask1 : Nat := sunMask% [
  "f0c08f23efa28fc08f11dfb908cf8ffffffff8c88f4fc4e40fff8011ff9f00c2f400c08000c0f4f2e6aff0",
  "f0a020cf8000c28011d19f01cff83bf3fff0008fabefaaffffff2f2faa19119fffffff88888c4f44e4ffff",
  "ffddfddf0002f4000080fffffff2a6a2f010a0f88cf8000280g12/aaaafeg241/0018f45ffc4ffffff40ff",
  "a8ff018fffffffc8898f4fffe44ff180d9b99f622ff640018040f1c4fffffff011a0600580f0038051f195",
  "4181886a23f6g121/2f88ff3ef8ff3b99ff2affffbb99ffffffffeeccfffeceffff8fff7fddff6eefff2a8",
  "8ff2a8cff2feaff2b8aff2ac8ff2aa8ff7fddff3a88fffaafff22fff337ff3a22ff3222ffa2ag10/aaaffe",
  "6ffff62ffff2ffffff222ff6666ff6222ffffaaffaf23ff2222ff2aaaffa333ff723affa2a2ff6ff008fc9",
  "cf88e222a3400fa848008fffffffcccccc4f44e4cff88851319f4002f44000805111f5f2a6a2f010a06004",
  "804002805111954180887b33f7f2f08f23ff80b3ff9133ffb92af08fffffffaff88c6ff4e4fff08f3ff19f",
  "f2f2f4aaf88f66ffc4f2f6a2f2f0a022f48022f28fbbf99d23f0882ff2f6f00f8f014f80820f81ffffff08",
  "0f8fffffff888f8c4f4fe40fff80113f9ff00ff488ff88ffffffffafa2f01fa0644fc4000f80555ff5018f",
  "883b3ff7f4c4cf45cfcfc6f4c544cfec4fcfcfffffffcccccc4fc4e46ff6e6ffffff44c6f4f4c4cf44c4c4",
  "f6efe6f4d4e4efccccf4c6c4dddddd45c4cc7ff7f7f0008f515f9fc2008f444feg13/cf888f4f44ef4ff08",
  "f51f1ff4002ffffffff4000cfffa6fff111bf60048f40028f51f19f41808f6ef6fff2a2af67efeee2afab6",
  "2afaa6aa2ffffffffeaaaae6ff6ee6ff2aa73b3bf66e6fe73b3bb62a2eefffffff2b2aaf2a6aa62a2af73f",
  "3ff63a2aa6aa2fef00fbf014fb0820fb100ffb8080fbfffffffaaffbecfcffcfffff0113fbf000ff4000fb",
  "0000ff4fffffff0ffb0a88ff8000fbf111fb5119fb92a2ff6f8ac8f016f84822f85002fac08248fffffff8",
  "8ac8c4f64ef0ff48411359f2226f6ffffff0f2fc4ffffffff34a4a8ac8c0026841f359501a4fc2a26f6fff",
  "fff454fc4ffffff444ffc4c44cfffffffeeeeee4f44e44ff4c4ffffff44fff44444c4fffffff6e6e6f454e",
  "4eccccc4446c4dddddd45c4cc6e66f6f1119f115f9f93119ff11fbf19119fffffffdddddf5ff5ff1ff19f1",
  "1319fffffff11119ffffffff3b7bff111bf311f9fffffff9ff99f11919fffffffff219f2f6f9faff19f6f6",
  "fff2f219fffffffafa99fefedff2ff19f3f3f9f2f23ffff219f2f2fdfffa7bfff31bfafad9f2f239f3f319",
  "f2fa1ff2f23fff444dff54fd4c644d5c44ffccc4fdfffffffeeeefecfccfceff6f6d5f5dfc446f4c444d4f",
  "f44d4f6e6f6fff6f6e444d4c446d4ffffffc5f4dcff77f7ffffff014f808200f1000ff80800ffffffff8f8",
  "88ccfccec0ff0f01131ff0002ff0f00f01111dff2a6a2f010a02004800f02805555df1191992f22f6f3119",
  "f034f80a223a3020fa88a898fffffff8a898c4f45e40ff1803333bf0203f402f180020ff4f6e7e6f211a06",
  "645c4f203801311950381882af3f6ffc4cf45cfc4c6c4c544cfeccccccfffffffcccccf4fc4e46ff6e65ff",
  "fdf44cff444f4c444cfc4f7f7f7f4d4e464c4c4cccecc55d5df45c4cc6ef6f6f444ffffffffef44f564fff",
  "c6e66ffffffffecccfcffffff6ff4f4fdfdff6446f46444f46444f4f6e6f6ff54f47555f56446fff555f56",
  "5c4fcfffffff200dfffffff82f0d1131ff92a22ffffffff8f8fdd4f44f50ff0d11331ff2222f7f200d18a8",
  "8dff2f6f3f210f1aa8cd98a8ad93333f70380d92a22f7f444dfffffffd755d5444ffc4c44dfffffffccccf",
  "c4f44f46ff6f65575df4446f45555d5fffffff7f7f7f5f5ff6444d44446d4ffffff45c4dc6e66f6f20faf4",
  "74fe48200a1020fa80a00afffffff8a88afffffff0ff0af1331bf8a8afc0200a0aaafeffaafaaf311b1f20",
  "4a00f02a01311b5038fa8bbbbg14/a222a3222fabfa2fafffffffaaaaaf6f66e72ff2a33333bf2222f7222",
  "2a32222e7fffffff333b32226a36666e73333b723a2abafaaffff22aff14fa0f200a1fffffff800affffff",
  "ff888acff44e4fff0a0fffffff002f4ff88a8f000e4f2a6a2f010aff11ff1f002a0f1f1b5f180a8fa22f6f",
  "0009f014f94820095000fbc08009fffffff88889c4f44ff0fff9411319f2222f60f0f940000dff2a6b6f23",
  "2b620f49411139511119501809c2a22f6"]

/-- Packed bitset 2 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask2 : Nat := sunMask% [
  "ffffffbfffffbffbg23/bg20/bffbg23/bffbg14/bffbg17/bg29/bg17/dffddfbfffff9ffdddg292/dfff",
  "ffddg11/dffffdg10/bg17/9dfffffffdfffd9fffddg12/9ffffddfffffffff9dg136/9dfffffdffff9g12",
  "/dg28/ddg10/dfffff9dfffffffffbbffffbddg15/bbg10/bfffbfffffbg47/bg19/bfffffbg17/bg201/b",
  "g22/bg41/dffbffdg47/dfffffdffffffffbffffffffdfffffdg14/bg12/dffffffdg12/dffffdg36/dg23",
  "/dfffdfdfffffffffddg135/bg53/bbg13/bg15/bffffbg12/bffffbbg10/bffffffffdffbffdfffffdg32",
  "/bffffffffdfffffdg17/dffbffdg14/bg12/dfffffffddg11/dg29/dffdg19/dg11/dfffdg11/dg137/dd",
  "g10/dg41/ddg46/dg20/bffffffffbg23/bg14/bfbfffbffbffffffdfffbg11/bbg18/dg17/dfffffdddg1",
  "0/dg34/dfdffffdg10/ddg16/ddg147/9dfffffdffffbfffffffdg33/bg12/ddfffffdfffffffffbf9fffd",
  "dg10/9dg16/dfffffffdg11/dg41/dg11/dg15/dfdg147/dg19/dg30/9ffdg11/dd9ffb9dg10/bf9bfffdf",
  "ffffffffbbg146/bffbg20/bffbg14/bffffffffbg19/bfffffbg18/bg26/bg23/bg50/bg14/bfffffbg19",
  "/dffbg50/dfffffdffbffdffbfffffbfffffbffdg14/bg129/"]

/-- Packed bitset 3 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask3 : Nat := sunMask% [
  "g108/bg17/bg29/bg20/ddfbfffffbg321/dg28/ddg16/ddg17/dg10/ddg136/9ffffffdg46/ddg10/dfff",
  "ff9dfffffffffbfffffffdg15/bg15/bg53/bg25/bg219/bg163/bg12/dffffffdg17/dg213/bg53/bg35/",
  "bg17/bg11/bg53/bg53/bg12/dg53/dg47/dg149/dg41/ddg46/dg20/bg32/bg14/bfffffbffbg299/9fff",
  "fffdg94/9dg256/dg50/dg14/dffffb9g18/dg10/bg170/bffbg14/bffffffffbg95/bg65/bfffffbg82/b",
  "g17/bg17/bg129/"]

/-- Packed bitset 4 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask4 : Nat := sunMask% [
  "ffffffbg32/bg65/bffbg17/bg29/bg17/dfffdfbfffff9g297/dg34/bg17/9dg35/dg10/9dg136/9dffff",
  "fdg17/dg28/dg11/dfffff9dg15/bddg15/bbg14/bg53/bg19/bg225/bg133/bg29/bg12/dffffffdg17/d",
  "g267/bbg47/bffffbbg64/bg35/bg30/dffffffffdg11/dg29/dffdg47/dg137/ddg10/dg42/dg46/dg70/",
  "bg17/bg31/dg256/9g53/bg35/dg11/9g107/dg149/dg65/dffffb9dg17/dg10/bg293/bg71/bg82/bg17/",
  "bg17/bg129/"]

/-- Packed bitset 5 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask5 : Nat := sunMask% [
  "g126/bg29/bg17/dffdffbfffffbffdg294/dg23/dg28/ddg17/dg17/dg10/9dg136/9dfffffdg17/dg28/",
  "ddg10/dfffffbdg15/bddg15/bbg14/bg53/bg245/bg163/bg12/dffffffdg17/dg64/dg202/bg35/bg12/",
  "bffffbg65/bg66/dffffffffdg11/dg32/dg47/dg138/dg10/dg41/ddg46/dg53/bg16/bffffffbg10/bg5",
  "5/dfdg45/dfdg15/dg167/dfffffdg112/dg89/dg149/dg53/dg11/dffffbbg14/bfffdg10/bg170/bffbg",
  "14/bffffffffbg44/bg50/bg50/bg20/bg82/bg17/bg17/bg129/"]

/-- Packed bitset 6 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask6 : Nat := sunMask% [
  "ffffffbffffffffbg23/bg23/bg41/bffbg17/bg29/bg21/dfbfffffbffffdg292/dfffffdg17/dg10/bg1",
  "8/dfffffffdfffdbg22/dg10/bdg136/bdfffffdffffbg42/dg16/bdg15/bfdg15/bg15/bfffffbg47/bg1",
  "9/bg23/bg201/bg67/bffdg53/dffffffffbg14/dg34/dg17/dg36/dg40/dg189/bg14/bg20/bg17/bg20/",
  "dffbffdg38/bffffffffdfffffdg23/dg14/bg20/ddg11/dg29/dg189/dg53/dg67/bg47/bfbfffbffffff",
  "fffdg35/dg384/dg53/dg29/dg198/bg16/bffbbg28/bbg170/bffbg14/bffffffffbg71/bg23/bg65/bff",
  "fffbg19/dffbg50/dffffffffbffdg14/bffdg144/"]

/-- Packed bitset 7 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask7 : Nat := sunMask% [
  "fffedfbfeffadffbff9ffff9g34/bfbfeffd9ffa99dffefcffeebffffababfefbaffea9fbffb9fffeff8ff",
  "fffffffbcfbfefffffffffbfefefbfbbg26/dfffdfbfabff9ffbcfffffffffefefffbbefffbfffdfbbcg13",
  "/bfabg246/9fdffffdffffffdfffa8ffbg27/dfbf9fffaffedfff88dfffddg10/baffbf88ffaf8ffffffff",
  "fef88ffeg126/a8fffefffffbbffffafffffbb9g33/effffffb8fffefcfffffbfffbbafffeecfffaa9ffff",
  "fdfffbb9fffag127/cfffffffffafffdfafag33/bf9fffffffdfffdfdfffffffafffffbfafffaf8fdfafcf",
  "dfbf9fffffffffbffffffaffffffffbfffffbffff9fffag26/bffbfffffafcbffafffffffefffefefffbfa",
  "fffff9fffag11/af9bffeg130/effffffeffffefeeffeg38/efffefffffeeefffffffffeeeg22/eg10/edf",
  "dfffffffeeffffefeg31/dfffffdfeeffffffffdfeeffffeeg11/effdfffdfffffdfffeeeffffeg10/efff",
  "fffffbffafaeg32/bbbg10/bbbffeeeeffffffffbaabffefeefffabg16/ag10/eff89fbfff9ffff8dfeg27",
  "/9fbfff9faffc9ffffcdffffcg11/bffaff8dfafff9fbfffffffffbfbffffffeffbffffe9fbffdffaffc9f",
  "aeg26/9fbfffbfaefeg23/ebfaefcffaeff9fbfffffaefcbfbg14/dg11/cffeecg36/effffceffffffffee",
  "eeffffeeffeeceffefcfffffdffffeceffeeffffffffdfffffdg110/b9g10/bg10/bb9g27/bfffffbbffff",
  "fb9g23/9ffffb9fffffdfffffffffbbfffffeffffeffedfeffffffffdffeg27/dfffffdffefdfffffeg15/",
  "efeffeffcffeeg11/efcg12/9fffff9ffafd9ffffc9ffag26/9ffbffffffff9ffafcdfffdfffffbffffbae",
  "bfffbddffaafdfffdffffb9dbffafffffbfffffffefffbfbffffb9fffbg30/bg12/9fffffcffffeefffbff",
  "fffffefffbaffffbffffffeefffffffffecfffeffeffffffdfefeddffecg33/effcdffecfdfeffdfffffff",
  "ffeeefffffddfefefffffdfffeecg10/eg10/eefdfffffdffeg35/eefcfffffdffeefffffefefffefeffff",
  "fdg14/effefffffffffadg13/9fbff9ffaag28/bfffbfaafffffad9dfeedfffffffffbafbbffeddffaadfb",
  "fbbffffaefbg10/dfffffffdfffffdfefffdfeeg32/dffeffdfffdg21/eedeg14/efdeffeg135/bfeafbbf",
  "efag31/bffbbfffffffbffbafffeeeg10/bfbbffeabffeeeg10/aabbfeag10/eff8ffaff9ffffffffafag3",
  "6/cffffffffefecffafaaffbfafffbffdffafffffffbfffafaaffag123/"]

/-- Packed bitset 8 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask8 : Nat := sunMask% [
  "ffffdfbfffffdffbg50/bffffdg18/bfffffffffdffffbdffffffdg12/bg47/dfffffbfbfff9g29/dfbg26",
  "5/dffffffdg42/dfbfdfffbfffdffff9g20/bfdfffbfdg11/d9g129/bdg10/bg12/dg47/dg17/dfffbfdff",
  "fffffffbbdg259/bg53/bg469/bbg13/bg59/99fbfffffffffdg29/9fbfff9fbffd9ffffdfffffdg14/bff",
  "fdfbg33/dffffdffffffdg29/dg58/dg302/bg195/dg11/dg29/dg11/dfffffffffdg25/dfffffffffddg7",
  "7/9fffffdg107/dg11/dg233/bg18/bg14/bffffbffbg10/dfffffffdg53/dg27/dg17/dg142/bg50/bg23",
  "/bg20/bfbg17/9ffbg50/dg11/dffbffbffffffffbfffffbg11/bffbg126/"]

/-- Packed bitset 9 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask9 : Nat := sunMask% [
  "fffedfbfeffbdffbff9g41/bfeffdbffaf9fffefdffeeffffffffbffffffffedffffbdfffeff9g60/dg41/",
  "dg267/dfdffffdffffffdg35/dfbfdfffaffedfffc8g20/bfdfffafcfffffffffefe8ffeg126/bdg10/bff",
  "ffafffffffdg40/bcfffffcg17/dfffaedfffffdg137/efffffffffafffdfag35/bg35/bfffdfbg17/bfff",
  "fffeffffffffbfffffbg35/bffbfffffafcbffafffffffefffefeg15/eg14/bffeg130/effffffeg10/eg4",
  "2/efffffeeeg34/eg10/edfdfffffffeeffffefeg37/dfeeg11/efffffeg14/dfffdfffffdfffeeeffffeg",
  "10/eg11/ag35/bbg13/bfffeeeg21/eg17/ag10/eff99fffff9fffffdfeg27/9fffffffeffe9ffffdfffff",
  "cg18/dfefffdg11/bg11/bfffffbfbfffffafffdfeg27/9fbfffbfag35/afffdfffffffafffffbg14/dg53",
  "/effffceffffffffeeeeg14/efcg10/eeeffeeg14/dg163/bfffffbg60/eg10/eg39/dg43/eg14/eg18/9f",
  "fffd9fffffdffeg26/9ffbffffffff9ffafcffffdg19/dffeffdffffffffbfdg23/bg53/9g52/cfffeg19/",
  "cg33/effcdfffcffffffdg18/dfefefffffdfffefeg24/dffffffffeg35/effcg17/eg26/effefffffffff",
  "bdg58/bfffffbd9ffffdg17/dfffffdffffbg26/dfffffdfefffdfeeg32/dffeffdfffdg23/dg15/effeg1",
  "38/bffbffbfffeg31/bffbffffffffbffbfffffeeg13/bfffffffffeg11/eg15/eff9ffeff9ffffffffefe",
  "g36/cg11/cffafeaffffffffbfffffag11/afeaffbg123/"]

/-- Packed bitset 10 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask10 : Nat := sunMask% [
  "fffedfffeg14/dg38/effffffefdfffefffffeg18/dfffffdfffeffdfffffffffbffbg17/bfbbg26/dffff",
  "fbfafffbg25/bfffdfbg265/dfdffffdg11/cffbg27/dfbfdfffaffedfffe8ffffddg11/bffbfdfffafcff",
  "fffffffefc8g129/acfffffffffbbffffefffffbbdg33/efffffffefffefcfffffffffbfefffffdfffafdf",
  "ffffdg265/bg10/dg41/cbg10/efffffefffffbg23/9g134/effffffeg10/eg42/eg18/eg23/eg135/eg11",
  "/effeg32/bbg13/bffefeeg10/eg39/eff99g10/cdfeg27/9fffffbfeffe9g10/cg18/dfeg24/eg13/dfff",
  "fffdfeg27/dfffffffeefeg32/eg11/eefcg71/effffeeffffffffeeeeg14/efeg10/eeeg129/bdg10/bg1",
  "0/bbdg27/bffffffbg36/dfffffdg16/eg10/eg48/eg34/eg33/dffefdfffffcdffeg26/dg11/dffefefff",
  "fdg25/dg40/dg47/9g11/eg16/eg11/eeg10/efffeg14/ddfffeg33/effcdfffefffeffdg10/efffffffdf",
  "efefffffffffefeg69/effeffffffffeffffffffeg26/effefffffffffedg18/dffabg32/bfaafffffffdf",
  "feedg13/bfffdg10/bg18/dg15/efffdfeg33/dffeffdg27/dg15/effeg141/bffffffeg43/bffffffffee",
  "g12/bbfffffffffeg10/aebg14/effbffbg11/afeg36/effffffffeffeffaffaffbfefffbfffffag11/afe",
  "ag126/"]

/-- Packed bitset 11 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask11 : Nat := sunMask% [
  "fffedfbfeffbdfffff9g41/bffffdbffe99dffffdfffebfffffffbfefbbffffbffffb9ffffff9g10/efbfe",
  "fffffffffbfefeg31/dfffdfbfbfff9fffcg27/bfeg13/bfeg247/9fdg11/dg35/dfbf9fffbfffdfff8ag2",
  "0/bfdbffbfag11/abffeg126/bdfffeg11/afffffffdg41/8fffffcg15/eecfffbfbg11/bg259/bfffffbg",
  "47/bg16/eg11/bg18/bg133/effffffeg10/eg49/eg35/eg135/effffffffbffag35/bbg13/bg20/effeg2",
  "1/ag10/eff89fbfff9fffffdfeg27/9fbfff9fbffd9ffffcdffffdg14/aff8ffbfffdg11/bfbg15/dfffff",
  "ffefffdfeg27/dg37/efffffffffdg43/eeeg42/effffffffeeeeffffffffeeeeffffeg15/eeg178/bffff",
  "fbfffffffbg23/bfffffbg22/eg10/eg11/eg99/9fffff9ffffd9fffffdg29/9ffbffffffff9fffffdfffd",
  "fffffbfffffffbfffbfffffffdfffffffffbdg129/ecfffeffeffffffffefeffffecg36/dg11/dg17/dfff",
  "feg10/eeg10/eg77/eg41/bg67/bg33/bg26/dfffffdfefffffeeg32/dfffffdfffdg21/eedeg17/effeg1",
  "37/eeffbfefag31/bffbbfffffffbfffbg19/bffeabffffeg11/eg15/eff8ffbff9ffffffffeg38/dg10/e",
  "dffffaaffffffffbffdffbg13/aaffag123/"]

/-- Packed bitset 12 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask12 : Nat := sunMask% [
  "g121/9f9ffbg17/bffbffffffffbbbbg14/dffdffbfbfffbdfdg22/bdffdfbg265/dfdffffdg11/dffbg11",
  "/bffffffffdffffffdfbfdfffbfffdffff9ffffddg11/9ffbfdfffbfdfffffdfffbffbg127/bf9dfffffff",
  "ffbbg10/bbdg28/ddg10/dfffbfbdffbfffffbbfffffbddfffbffffffddfffbbfffffffffbffffbffffbbg",
  "24/bg10/bffffbffffffbg18/bfffbg17/bfbffffbffffbg127/bg10/bbfffffffffdffffdg25/bg10/dbg",
  "12/bfffffffff9ffffdfffffdffbffdfbffffbg17/bfbbg11/bg11/bg14/bffffffffbffffffffbfffffff",
  "fbfffffbffbffffffffbffbffffffffbffbg13/dg11/dfffdffffdg36/dfffffffdffdg12/dfffdg159/bg",
  "39/bfbbbg13/bg26/bffffbfbffffbbfbfffffffdffff9ffff99fbffffffffddfbfffffffffbg10/dfffff",
  "bdfbfff9fbffd9dfffdffbffdg11/9ffbfffdfbfffffffffbffffbfffffffffdfffffffddg11/dg29/dffd",
  "g19/dg11/dg11/dfffdg137/ddffdffffbbfdg10/bg21/bfffffbfffdg21/bffffbbg18/dffbg26/bg10/b",
  "bdfffffffffbbg16/bffffffbg10/bfdg21/bfdffffddfffbbfffffffffdfddffdffffdffdfffdg27/dfff",
  "ffffffddfdffffdfdfdfdffffddg16/dfffffddg30/dg10/ddg22/dffffffdg11/dffffffdffdg12/dg12/",
  "ddg27/bg11/dg23/dg23/dfffffdg11/bg11/dg21/dg19/ddg40/dg11/dg15/dffdffffddg140/dg19/dff",
  "bbg20/bffffffffdffbfbbfffffdfdfbbbdg12/dbfbfdg10/bg267/bfbg21/bfbg20/bffbffbg23/bg17/b",
  "ffbfbg13/dfffffbbg11/bg10/bbg34/9bffffbbfffffbfffffbfffffbffff9ffffffbg129/"]

/-- Packed bitset 13 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask13 : Nat := sunMask% [
  "g126/bg29/bg17/dffdffbfbfffbffdg26/dfbg265/dg51/bfdfffbg13/dg15/bfdfffbfdfffffdg136/9d",
  "g23/dg28/ddg17/dg15/bddfffbffffffddg19/bg53/bg273/dfffffdg117/bg317/bg41/bffffffbg70/b",
  "fffffbg29/bfffffbg24/dffffffffdg11/dg32/dg47/dg138/dg100/dg53/bg16/bffffffbg34/bg33/dg",
  "45/dfdg15/dg23/dg31/dg11/dg29/dg11/dfffffffffdg25/dg140/dg89/dg149/dg53/dffbfbbfffffdf",
  "fffffdg13/bfffdg10/bg293/bg50/bg115/bfffffbfffffbg141/"]

/-- Packed bitset 14 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask14 : Nat := sunMask% [
  "g121/dfdffbg17/bffbg26/dffdffbfbfffbdfdg23/dffdfbg265/dfdffffdg11/dffbg27/dfbfdfffbfff",
  "dffff9ffffddg11/bffbfdfffbfdg140/bf9dfffffffffbbg10/bbdg28/dg18/dffbg13/ddfffbfffffffd",
  "g265/bg10/dffffdg36/dg23/bffffdfffffdg146/dg15/dffffdg36/dg10/dg219/bbg63/dfffffffff99",
  "g10/ddg22/dffffffdg11/9dfffffffffdg45/dg20/dg29/dffdg19/dg166/dg130/bg11/bdg27/bffffff",
  "bg34/bfdfffffdg14/dfdffffffffdffdg44/dffffdfdfdfdfffffdg54/dg10/ddg29/dg11/dfffffffffd",
  "g25/ddg27/bg11/dg23/dg23/dfffffdg65/ddg52/dg18/dg146/dg22/bbg29/dffbffbfffffdffffffdg1",
  "3/bfffdg10/bg320/bg66/bbg11/bg52/bbfffffbfffffbfffffbffff9g136/"]

/-- Packed bitset 15 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask15 : Nat := sunMask% [
  "g121/dfdffbg17/bffbg26/dffdffbfffffbdfdg26/dfbg265/dffffffdg11/dffbg31/dg12/9ffffdg12/",
  "9ffffffffbfdg140/bf9g22/bbdg28/ddg17/dffbg25/ddg19/bffffbg48/bg18/bg21/bg161/dg41/dg23",
  "/9g16/dg478/bg25/9dg10/ddg41/9dfffffffffdg11/dg33/dfffffffddg11/dg32/dg19/dg11/dg15/dg",
  "138/dg21/bg59/bg18/dg41/bg28/bffffffbg34/bg33/dffdg44/dffffffdfdfdffffddg54/dg10/ddg29",
  "/dg11/dfffffffffdg26/dg27/bg11/dg47/dfffffdg11/bg53/dg53/dg23/dg141/dg22/bbg29/dffbffb",
  "fffffdffffffdg28/bg453/bffffffbg11/bffff9g136/"]

/-- Packed bitset 16 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask16 : Nat := sunMask% [
  "g126/bg29/bg17/dffdffbfbfffbffdg26/dfbg265/dffffffdg11/dg32/bfdfffbfffdffff9ffffdg15/b",
  "fdfffbfdfffffdg136/9dg23/dg28/dg11/dffffffdg15/bddfffbffffffddfffbbg14/bg53/bg202/dg41",
  "/dbg27/dfffffdg30/bg59/bg26/bg11/bg32/dffffdg36/dg230/bbg13/bg33/bffffbbg19/9dg10/ddg1",
  "1/bg19/bfff9fbffd9ffffdffbffdg14/bfffdfbfffffffffbg14/dfffffffddg11/dg29/dffdg19/dg27/",
  "dg137/ddg10/dg42/dg46/dg53/bg16/bffffffbg10/bg23/bfdfffffdg145/dg10/ddg29/dg11/dffffff",
  "fffdg25/dg40/dg47/dfffffdg45/dg19/dg41/dg11/dg15/dg149/dg19/dg33/dffbfbbfffffdfdffbbdg",
  "13/bfffdg10/bg293/bg50/bg17/bffbg82/bg17/bfffffbg11/bg129/"]

/-- Packed bitset 17 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask17 : Nat := sunMask% [
  "ffffffbfefbbdffaff9fffffffefdg10/bg20/bffffdffee999ffffffffebfffffffffef98fffffffffb9f",
  "bfeg13/efbfefafffffffbfafeg13/bg21/dfbfffffbfefcg45/eg247/9fffffcfffffffdfffefffffdg10",
  "/bg14/dffb9fffffffdfffcafffbg18/dg10/bdfffff8ffffffeg123/bdfffef8ffffbffffag47/ef8ffff",
  "bcfffffafffffffffaecg15/bb8g13/bfffffbfag45/bg11/bg46/eg126/bfffaefffffbbfffbg43/bfffb",
  "fffffefffffeg12/bg23/effffffffefd99fbff9ffffffffefdfffffffbg29/9fffb9ffffffffbffafffff",
  "fffefdcg11/dg15/eefffefeffffeg10/eg85/eg135/efffffeffbffag35/bbg13/bg20/affafffffffffb",
  "ffffbafffffefeffffbfbfefb89fbff99fffbfdfefffffffffbg17/9fbfffbffffd9fefbcg20/aff8fffff",
  "fdfffbdbfbfbffffffefffefffffffcdffffdffffffdfeeg26/dg17/dffffdg14/eefcffffffdffffdg258",
  "/bfeg11/efffffeg27/bfbfbfbfffffffffbfbg19/afbg21/effffffefffffffeffeeg110/9fff9fffffff",
  "9fbfffdg11/bg17/9fbbff9fffff9ffffbdffbdfffbfbbffffffffbfb9ffffffdfffffffbb9g130/eefffe",
  "fccffffffffefefffefcg36/dg28/ddg14/eecffffefeg123/bg14/bfbg33/bg16/bbffbg28/bbffbfbg13",
  "/dg13/dffffffffeg38/dfffdg22/edeg16/dg141/eaffbfefag16/bg14/bffbbfffffffbfefafbffbg29/",
  "bbfbffag11/aafffefb8ffbff9ffffffffeeg35/bfdffeeaaffffedffffaaffffffffbffdfffffffffbfff",
  "fafafffeeg122/"]

/-- Packed bitset 18 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask18 : Nat := sunMask% [
  "ffffffbfffbffffbffbg20/bg20/bfffffffffbg23/bg10/bbfbg17/bfffbg25/bg21/dfbfffffbg297/df",
  "ffffdg17/dg10/bg17/b9g12/bfffbg18/dg10/bdg137/dfffff9fffffffffbg49/bfffffdg15/bfdg31/b",
  "fffffbfbg45/bg189/bg59/bg60/bffbff9g53/bffffffffbg14/dg11/dg269/bg38/bbg13/bg20/bg18/b",
  "g18/bdffbffdffffbg42/dffffbg21/bffdg35/ddffffdg36/dg52/dg258/bg47/bfbfffbfffffffffbg41",
  "9/ddg16/dg36/dg28/ddg268/dg13/dg75/dg160/bffbfffbg16/bg26/bfffbg34/bbffffbg11/bffffffb",
  "dffbffdg45/bfdffffbg11/bfffffffffbffdfffffffffbg134/"]

/-- Packed bitset 19 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask19 : Nat := sunMask% [
  "ffffffbfefbfdfffff9g41/bffffdfffebbdffffffffebfffffffffef99fffffffffb9fbg15/eg13/bfffe",
  "g13/bg21/dfbfffffffffeg45/eg247/9fffffefffffffdg20/bg14/dfff9g11/eag22/dg10/bdfffffag1",
  "31/dfffefafffffffffag49/afffffcg15/afcg17/ag258/effffffbg76/bg32/effbg14/efffffffffbg3",
  "4/bg11/affffffffeffcg27/eefffefeffffeg10/eg85/eg135/effffffffbffbg35/bbg13/bg20/effeg2",
  "1/eg10/eff8dfbffbdfffffdfeg27/dg10/dfffffeg20/aff8ffffffdg28/edffffdffffffffeg27/dg37/",
  "effcffffffdg313/bfbg11/bg52/efffffffeffeg111/9fffbfffffff9g17/bg17/9ffbg13/bdfffdfffff",
  "bbg10/b9ffffffdfffffffffbg130/eefffefecffffffffefefffffcg36/dg28/ddg15/eeffffeg246/dg1",
  "3/dffffffffeg66/deg158/eeffbfffag16/bg14/bffbbg11/ag37/bffeg12/afffefb8ffbff9ffffffffe",
  "g38/dffffafffffedffffaaffffffffbffdg16/efffeg123/"]

/-- Packed bitset 20 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask20 : Nat := sunMask% [
  "ffffffbfffbffffbffbg20/bg20/bfffffffffbg23/bg10/bbfbg17/bg29/bg21/dfbfffffbfffdg293/9f",
  "ffffdg28/bg17/b9fffffffdfffdbg22/dg10/bdg136/bdfffff9ffffbffffbg49/9fffffdfffffbffffff",
  "fffbfdg16/bg266/bg47/bg64/9ffbff9g53/9ffffffffbg14/dg281/bg38/bbg13/bg33/bg24/b9ffbfff",
  "ffffbg33/bffffffffdfffffdg20/bffdg10/bg25/dffffdffffffdg29/dg22/dg338/bg13/bg419/ddg16",
  "/dg36/dg28/ddg162/bfbg33/bg16/bfffbg28/bbffbg15/dg61/dfffdg23/dg160/bffbfffbg16/bg26/b",
  "fffbg40/bg12/bfffffbdffbg50/dffffbffffffdffffbfffffffffbffdg144/"]

/-- Packed bitset 21 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask21 : Nat := sunMask% [
  "ffffffbfffbfdfffff9fffffffffdg31/bffffdffffbbg20/ef9dfffffffffb9fbg15/eg31/bg21/dfbfff",
  "ffffffeg45/eg247/dfffffeg17/dg10/bg18/9g12/ag22/dg10/bdfffff9ffffffeg124/dfffffaffffff",
  "fffag49/afffffdg15/afcg17/9g258/eg107/eg11/bffbg11/eg44/bg20/effcg11/dg15/eefffffeffff",
  "eg10/eg343/b8ffbfffffffbfffeg38/dffffbeg20/affcg16/bg18/edg13/eg27/dg37/effcffffffdfff",
  "fdg258/bg13/efffffeg31/bfbfffffffffbg60/effeg348/eefffffedffffffffefefffffcg36/dg28/dd",
  "g21/eg246/dg13/dg93/dg145/bfffbg16/bg30/bg52/aefffffbcffbg11/eg36/bfdfffebg11/afffffff",
  "ffbffdfffffffffbg10/eeg122/"]

/-- Packed bitset 22 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask22 : Nat := sunMask% [
  "fcfef5f8e201fafa01fa2261fc7645g20/3311f8aacff822f1fcaaf9ffa201f8b205f82211fcee55faf24f",
  "f9f251ffaba9faaaabg120/4ff88908e0a11efacf2af2afef6cc5g18/0821b10820ff38a0811c20c90faf8",
  "1f8a0c3fbf091ccfccf1bf1df092299fcedfdfa22afffffff6af233fef8414e6465cc2001g18/4f2011cf2",
  "fcf5931115d3159g13/c64654c6545faf04feb6233f8a9a9fe66ef28ff0f28ff4ffbff1f2a2f6fac2f0g19",
  "/a8af9f282f4fa82fff3c6f4faf2f0ff8af0ff82f0f6c6f4fffff4f2f6ffff8afaffa2f2ffcfc45feefeff",
  "effc5fff575fd6645g19/c6455fce44ffceccdfcec4dff6445ffe4cdfe6667fe6667fef74fffecddfceded",
  "ffffff09f80109f0058bf8110b20f18d2009g18/49201109206fff20031f31592f2009ffe44ffb23235d64",
  "4f0ff05f092111fffffffb622b5bfff11dfff15fffff1b3ff1dd7ff5g18/193ff1193fff193ff31d3ff91f",
  "3ff1fffff5f9fff15d7ffd3bffff9ffff9fdfff9ff7ff788f989ffffff2afa230a2f218c2001g18/092811",
  "0824cf2a22231db1591f3311fffffff820014d64650af04f09f011fffffffa2e232ffe730fe5410ffc450a",
  "2f618cf445g18/0f345108244f4834613ca4ff4f2441ffffffff2541ccfccd0af54ff9f451f8ade9fa2663",
  "f8f889bafeebcfffcd8aafafaea889g18/8bac99acaaffc8f8899ca8f99fb999f8a98bfcfccdcceccd9af8",
  "cf8be899f8ada9faaaab29fa0109e201fbfa21ffffff8d2a01g18/09221109a24f09f201ffffff0f2281fd",
  "f6c5f922014dff45fffffff9f211fdefedfb22230cf82f2ce02ffef82f1e602f8c60ag19/8c603g13/1f60",
  "6f0f60fffcf03ffd602fccedef0ef06f1d603ffce9affe6a2f5ffd5559fd1ffffffffb3935dd3911g18/79",
  "7911593b5f5939f1dd39597f7bb3f9fd1ff939117d7d555bf95fd9f9f9fffffffb3fb30afcc508e0f10afc",
  "410a30618d2841g19/a2a51082f4ff820411c20490f2061ffa051fca0414c66450ff04f097053g12/09ff0",
  "d09ef0d2bff1d2b3f6d8d2f2dg18/092f5dffffff0d2f0dffffff0fff0df9af0df92f1d6f6f6f8bff4f092",
  "f1ff9efadfb2f2f4efc45cee4454efe45deecedg36/4e6645ff654dfffffffee445fe6445ceeccddefccf4",
  "f6555fefdedfe66673ffb37fff1131ffd11ffb13f9ff999g18/5f31f11fb15fff3111ff31591f3113ffb15",
  "1fff1115ff5553ff1df3f333bffb9b9ff333bf8f82ff8e82dfff865fa2f65fca825g19/ceef5fc286ff828",
  "25fc2f6dffff25fcac65f82827fcecedfaf86ff96835fdededfb2a2f4dfc456ff6674ffc4dffffffede447",
  "g18/6d6f556f6f4f4d6445ffffff6f6667fde4d5fd64454d64454ff44f5d6455fdededffffff88f8afffff",
  "ff0afa2f0af22f9cf02g19/08f03f08f0ff08f06f1cf06f0ff22ffff46ff8f0af5cf67f0ff0ef09f83ff8f",
  "9fffff22f88f94188e8892afa238a2f21bdb111g19/c655f08204ff82f011d2169fffffff8e081fe6c454c",
  "6655faff4ffffffff8a9a9fe2a2308fa4128e2411afbc18a2261ac2241g18/082255ffffff8822411c2f49",
  "8f2261f9bbd9f933514e66f58afaef292251fcabedfa32630af90148f1090af9010af1a1dcf101g24/08f5",
  "4f08f1f1g13/af363f8f9016ef7670af16f19f311fcffeffaf32319f9195ff5d55fff55bbf3339db195g18",
  "/bbf3f319b15f99b9d91db1591fb111f9b111fdb1137df5f59bf15f19b911f9b9b9fff77fffffff2ae2a32",
  "aff233a2223af2a23g18/2a2233ffffff2a22233ef2fb3fb333faaf23fb22236e66672af26f2b2233faafa",
  "ffaf223fefef72fe2f33bfbf32a23f3g24/2f22f32a22ff2a22f3beaefb2f62f3faeafbfa22f7fe66ff2af",
  "2ffabaafffaabfbfa2ff308fa41ffffff0afb012a2227bd3331g18/2822130822ff4ce6451fa2c94f666ff",
  "8e341ffffff4c66450ef24f0f2211fcefedfa22236dfcf5cceced4efcf54e64e5cf6445g18/4c64d54f64f",
  "f4c6445ffffff4f64f5ffecf7fe66674ce4454eff4f6f6677fdededff777709fc8fffffff0ffc0f8e242f8",
  "e240g19/0a24ff19355f08f40f9caccf4f6f5ff8a40ff8260f4c644f2af46f09a41ffaadaffaaeaf"]

/-- Packed bitset 23 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask23 : Nat := sunMask% [
  "fcfef5f8e201fafa01fa2221fc6645g20/3311f8aacff822f1fcaaf9ff2201f8b201f82211fc6655faf24f",
  "f9f211ffaba9faaaabg120/0ff88108e0810af88f2af2afcf64c5g18/0821910820ff0820811c20c90f2f8",
  "1f8a081f8f0914cf4cf1bf1df092091fcedfdfa22afffffff6af233faf8014e6465cc2001g18/4f20114f2",
  "f4f5931115d3159g13/c64454c6545faf04f6b2233f8a9a9fe666f28ff0f28ff0ffbff1f2a2f2fac2f0g19",
  "/a8af9f282f4f282fff3c2f4f2f2f0ff8af0ff82f0f6c6f4fffff4f2f2ffff8afaffa2f2ffcfc45feefeff",
  "eff45fff575fc6445g19/c6455fc644ffceccdfc644dff6445ffe445fe6667fe6667fef54ffdecddfceded",
  "ffffff09f80109f0010bf8110b20f18d2001g18/09201109204fff20011f31590f2001fde44ffb23234d64",
  "450bf05f092111fffffffb222319fff119fff15fffff1b3ff1dd7ff5g18/193ff1193fff193ff11d3ff91f",
  "3ff1fffff5f9fff15d7ff53bffff9ffff9f9fff9ff7ff788f989ffffff2afa230a2f218c2001g18/082011",
  "08204f2a22231d31591f3111fffffff820014c64450af04f09f011fffffffa22232ffe730fe5410ffc410a",
  "2f618cf441g18/0f245108244f0834411c24ff0f2441ffffffff2541ccfccd0af54ff9f451f8ade9fa2663",
  "f8f889aafaabceffcd8aafaf8ca889g18/88a89988a8ff88f8899ca8f99fb999f8a989fcfccdcceccd8af8",
  "cf89a899f8a9a9faaaab09fa0109e201fbfa01ffffff8d2201g18/09221109224f09f201ffffff0f2201fd",
  "f645f922014dff45fffffff9f211fdefedfb22230cf82f0ce02ffef82f0e602f8c602g19/0c603g13/1f60",
  "6f0f60fffcf03ffc602fccedef0ef06f0d603ffce9affe622f5dfd5559f91ffffffffb3931dd3911g18/59",
  "391159395f5939f15d39597f3b33f9b91ff939115d7d555bf95fd9f9f9fffffffb3f3308f84108e0f10af8",
  "410a20618c2041g19/82051082f4ff820411c20490f2041ffa051f820414c64450ff04f093051g12/09ff0",
  "d09ef0d0bff1d0b2f2d8d2f0dg18/092f1dffffff092f0dffffff0fff0df9af0df92f1d6f6f6f0bff4f092",
  "f1ff9afadfb2f2f4efc454ee4454efc45ceecedg36/4e6445ff654dfffffffee445fe6445ceeccdcefccf4",
  "f6555fefdedfe66673ffb33fff1111ff911ff313f9ff999g18/1f31f11f315fff3111ff31591f3111ffb11",
  "1fff1115ff5551ff15f3f3333ffb9b9ff3333f8f82ff8e825fff825fa2f25fc2825g19/c6c75f8286ff828",
  "25fc2f6dffff25f8a825f82825fcecedfaf86ff92835fcededfa2a2f4dfc456ff6674ffc45ffffffcd6445",
  "g18/4d6f554f6f4f4d6445ffffff6f6667fde455fd64454d64454ff44f4d6455fdededffffff88f8afffff",
  "ff0af82f0af02f8cf02g19/08f03f08f0ff08f02f1cf06f0ff02ffff46ff8f02f4cf47f0ff06f09f03ff8f",
  "9fffff22f08f90188e8892afa230a2f219d3111g19/c655f08204ff82f011c2149fffffff8a001fc64454c",
  "6455faff4ffffffff8a9a9fa222308fa4108e2410afb410a22618c2241g18/082251ffffff0822411c2f49",
  "0f2241f9bbd9f933514c66f58afacf092251f8abe9fa326308f90108f1010af9010af1218cf101g24/08f1",
  "4f08f1f1g13/af323f8f1016ef7670af14f19f111fcffedfaf32319f9115df5555ffd553bb3339db111g18",
  "/3bf3f319b15f99b9991db1591fb111f9b111f9b1115df5f51bf15f19b111f9b9b9fff77fffffff2ae2232",
  "aff232a2223ae2223g18/2a2233ffffff2a22233ef2fb3f3333faaf23fa22236e66672af26f2b2233faafa",
  "bfaf223fefef72fe2f33bfbf32a23f3g24/2f22f32a22ff2a22f3beaafb2f22f3faaafbfa22f3fe66f72af",
  "2ffabaafbfaabfbfa2ff308fa01ffffff0afb012a22239d3311g18/0822110822ff4c66451f22494f664ff",
  "8a301ffffff4c66450af24f0f2211fcefedfa22234cfcf5cceccd4efcf54e6465cf6445g18/4c64554f64f",
  "f4c6445ffffff4f64f5ffe4f5fe66674c64454eff4f6f6677fcededff777708fc0fffffff0ffc0f0a242f8",
  "c240g19/0824ff19355f08f40f9caccf4f6f5ff8a40ff8240f4c644f0af44f09241ff8adaffaaeaf"]

/-- Packed bitset 24 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask24 : Nat := sunMask% [
  "fffef7ffeff1fffb91fffbf9g32/eedfffeff5fffaf9fff6f5fff395fff2g11/afffff3dfffebf9g129/ec",
  "d6feef7fffecffffeefef6ecg25/4f66ff7fe6efffffcd6fffeffff7d7fffff7ffffff5ff7ff5ff7dfffef",
  "fdffe6g17/affcfeeeg31/ef2fcf5f33df5ff3dg28/2ffff73g10/e6ffffff8f2g11/afafefef3g27/2f2f",
  "cfaf2fffbfffcfffffdfffbf9fffffag13/3f7fffffefafffeg126/a8ffffafffffa9fffeaffff228g28/2",
  "efff628ffff3dfffffeg11/ag10/2ffff33bg10/7g126/8dg10/af8faff9g32/afcfafafafffffff5fffdd",
  "ffffffff2fabffffff5g19/afbbfffef74fefff8ffef58faffffff7fdg24/0f26ffcf36fd3ffeff4ffef5f",
  "fffffff27f3ffffff4ff7g10/aff9ffb6f3fffb9dbffefbffffff8fafafafbbfbg24/efaaffffffffbffaf",
  "9dffffdffbbfbg12/dffaff9ffbdfffafa9ffbabbffffafefeafffffaafffffffef2fag25/6fa2eg13/7ff",
  "6eg28/3bfffffefffa2bfffffffffeefffffeefdfeeefdfeeg38/dffeff4ff6fffff7fffff7ffffffff4ff",
  "6ffdfffffffefeffffeffffffff5g17/dffbd9g24/7fbbffffffffdffbd9fffff7ffff9fffbbb3ffffff5f",
  "fbg19/3fffefdffeaf30ffef38ffaf98f6ffbg24/0f2fffff2ff71ffff94ff6f5ffb3fffffff7ffffff4ff",
  "2ff9g23/0fffffffff9fffbfff8f2g33/0f2f9g15/bf9fff3fbg13/1f3fbfffefffffeffffffef7efeefd6",
  "ffec5g42/6ff6c5fff7cg10/7d5ffe6e7fffffffffeff7ff7ffffffefffeefffffbfffffbf3dffff9fffff",
  "fdffbf9g24/5fbfffff77f5ffffff5ff7f7g11/3fffffffff3ff7ff3fffffbg12/ag17/efffbfag27/bfef",
  "ff3feg21/7g25/efffbfbffffeedffffffefffefffffffefe6eg52/7fdff66efffffffcfffffdf77ffffef",
  "fdg18/0ffaaf8ffbff9ff2ag25/0ff2ffffffff1ff2ef4ff6effff7fffff2afffffff4ff2ff1ffbfffffbf",
  "fffffbffffbfddffffd3ffbb3fffffdbfb3bdg24/dfffffff3fb55ff3f9fffffffff7f5ff7ff7g20/bbb9f",
  "ffff7fffacf2feaf3ffffffffeaebaff2cbg32/62c71fffcbcffefffffbdbff7bf3ffffffcffaffff7bdff",
  "febeffff6f3ffffb7fffffd8fff959fffbdfff79dg30/cff7f5g15/7f7ffffbfffffffeff7ffdfff9g16/b",
  "9dfffff55fffd5fffbbb9fb3bdg24/5fb3dfbfbbdd1ff3d9dfffdfffffffffbbb3ffffffdff3ff3fbbffff",
  "bfbg13/3ffbff2fffefbfaaffaf2ag32/2fa2ff3ff2g16/a2ag10/3ff3ff3bfffafaffff2bg133/0ffbf1a",
  "faaeg31/0f22ff5fe6c51ff2df4ff6eg19/6ff2g10/efedffe6f7fffef5ffeffdfffefdffffffff66cdg26",
  "/effffff6c7fffffffff6f5ffffffff66e7g14/77ffffefeffff7f7fffeefffffff4ffeefcfeeefef67eg2",
  "5/7f77ffcffeefffffff4g13/6fefffffff7ff7ff5ff7g10/eeff"]

/-- Packed bitset 25 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask25 : Nat := sunMask% [
  "fffeffffeff3fffff1fffffbg38/eff5fffaf9fff6f5ffffbffff2g11/afffff3dfffebfdg261/effcfefe",
  "g31/efafcfdf77ffdff3dg28/2ffff73g10/e6ffffff9f6g19/3g27/2f2fcfffffffbfffcg11/bfffffag1",
  "3/3fffffffefafffeg126/bdg15/efffff228g28/2efff63fffff3dfffffeg11/ag10/2ffff33bg137/eg1",
  "3/8fag35/afefafafffffffff5g13/3fefffffff5g19/afffffffffefefffbffff5afag33/2fa6ffffb6fd",
  "3ffeff6ffef7g18/6ff7g16/b6g126/efefeffffffeg10/6feg46/eeg35/efffe6g20/dfefeg43/dffeff4",
  "ff6fffff7g14/4ff6ffdfffffffefeffffeffffffff5g47/7g11/dffbd9g14/bbb3ffffff7ffbg28/effb0",
  "ffff38ffff98f6g27/0f6fffff6ff71ffffd4ffff5g18/cfffff9g23/0g13/bfff8f2g33/0g25/3g15/1f3",
  "fffffeg12/effffeffdfffef5g42/7ffff7fff7cg10/7f7fff6f7g12/7ff7ffffffefffeeg13/7dffffdg3",
  "6/5fffffff77f7g23/7fffffffff7g24/ag21/bfag27/bfefff3g23/7g29/bffffffeefffffffeg14/6g53",
  "/7fffff6efffffffdg16/dg18/0ffeff8fffff9ff2g26/0ff2ffffffff1ff2ff5ff7g11/3ffffffff4ff2f",
  "f5g141/cf7ffff7ffffffffefffffffcg33/6fff5fffefcg13/7ff7ffffffcfffffff7fdfffefeg19/afff",
  "f59ffffdg36/cffff5g57/bdffffff5g11/bfff3g29/7fffffbfdfff3d9ffffdg10/bf3fffffffffbfffff",
  "bg20/3fffff2fffffbfafffaf2ag32/6fa2g23/3bg10/7g10/afbffffag134/2ffff3afbfeg31/3f73ff7f",
  "f6f7bff3ff6ff6eg19/6g15/eg15/effdfffffdffffffff77dg34/7f7g11/5ffffffff77eg16/7ffffefef",
  "fff7g122/"]

/-- Packed bitset 26 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask26 : Nat := sunMask% [
  "g11/3fffff1fffff9g33/eg13/9fff6fffffffdfffag11/eg11/bg134/6ffef7fffeefffffffeffedg25/d",
  "ff7ff7fffefffffcdfffffffff7f7g12/5ff7ff7g10/dfff6g17/eg42/cfffffdg34/2g17/6ffffff9f6g1",
  "1/ag35/2fffeg11/cg11/9fffffag13/3fffffffffag136/bfffffe9ffffafffffacg28/aefffffbfffffd",
  "fffffeg11/ag17/bg137/9dg10/afcffffdg34/cfefffafffffff5fffddg10/bfffffff5g21/bbffffffcf",
  "ffff8ffefd8ffffffff7g26/0ff6ffffffff3fffff5ffef5fffffffff7ffffffff4ff7g17/efbffffdffff",
  "efbg45/ag19/dfffbfbg29/bfffafbg15/eefffffffefffeg25/6ffeeg53/effff6g11/eg11/effdffeg44",
  "/4ff6g11/7ffffffff4ff6ffdfffffffffeffffeffffffff5g17/dffbdg25/7g11/dfffd9g10/dffffbfff",
  "fffff5g22/bfffffdfffffb9ffffb9ffbfd9g29/1g16/95ff7f5g18/5ff3ffdg23/0fffffffff9fffffff8",
  "g35/0g21/9fffffbg13/1fffbg22/eff6ffec5g63/7d5fffeg11/eff7fffffffffeffffeg11/bf3fffffbf",
  "fffffdffbg47/7f7g24/7ffffffffbg12/bg23/ag83/efffffbffffffdg21/6g53/7fdfff6ffffffffdfff",
  "ffdg29/1ffeff9ffbffdff3g26/0ff2ffffffff1fffff4ff6fffff7fffff2ffffffff4ff2ff1g141/df7ff",
  "ff7g16/cg35/dfffffffcg23/cg15/eg11/bfffffff9fff95dfffffffffdg31/dg22/7ffffbg13/dfff9g1",
  "7/9ffffff7fffff7fffbfbfff3g30/dfffffdfffffd9ffffdg22/bg12/bg13/7ffbff2fffffbffaffaffag",
  "32/2g26/2g11/7ff7fffffffffbffff2g134/0ffff1ag35/2fffff5fffdf9fffdg25/eg16/dg11/5ffffff",
  "fffefdg46/cg10/6f7fffffffff6eg23/effff7f7g12/4ffeffcffefffff7g26/7ff7ffcg11/4g23/7ff7f",
  "f7g14/eff"]

/-- Packed bitset 27 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask27 : Nat := sunMask% [
  "g11/3g11/9g33/eg11/ef9fff6f5g21/eg13/dg261/eg42/cffffbdffff7g29/2g17/6ffffffdf2g17/eg2",
  "9/2fffcfefffffbfffefffffdfffffdfffffeg13/3g140/bdg10/afffffefffff2eg28/2effffbfffff7ff",
  "ffffeg11/eg28/7g126/dg13/cffffdg34/cfeg11/5ffffdg11/bffffff5g29/cfffff8fffff9g35/0ff6f",
  "ffffeff3ffeff7g23/4ff7g17/eg137/affffffffefffeg25/effeeg58/2g23/effdg47/4ff6g20/4ff6ff",
  "dg14/effffffff5g17/dfffdg25/7g11/dg10/7g11/7g41/b0ffff38ffff98g29/0g11/9ffffd4ffff5fff",
  "3g14/4ff2ff9g23/0g17/8g35/0g41/1g29/7ffff5g46/dffff7eg28/eff7g14/efffffbfffffffbfffffb",
  "ffffffdffbg44/dg75/eg115/eff6g53/7fdffffefffffffefffffdg10/dg18/0ffaff9fffffdff3g26/0f",
  "f2ffffffff1ff6ef4ff6eg11/efffffff4ff2ff1g141/df3ffff7g16/cg35/df1fffffcfffffffffdfffff",
  "f7ffffffcg35/effff5dg41/cg41/dfffdg145/2ffffffffeffaffag32/6ffeff3ff6g29/7g17/2g134/0f",
  "fff9ag35/1fffff5fffdf1fffff4fffeg19/eg16/dg23/dfffffffff7eg35/dg10/7f5g10/e7g27/7g122/"]

/-- Packed bitset 28 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask28 : Nat := sunMask% [
  "fffff7fffff3fffff1fffbfbg41/dfffff9fff6fffff7f7fff2g11/efffff3fffffbg133/d7ffff7g16/dg",
  "25/dff7ff7ff7ffffffddfffffffff7f7g12/5ff7ff7ff7fffffffdfff7g17/eg42/cffff7dfffffdg28/2",
  "fffff3g11/6ffffff9f6g11/ag35/2fffcg11/cg11/bfffffag13/3fffffffffag131/dffffbfffffeffff",
  "fafffffa8g28/aeffff2afffffdfffffeg11/ag16/3bg151/8g41/ag11/5g23/5g29/6fffffefffffaffff",
  "ffff7g26/2ff6ffeff6ff3fffff7ffef7fffffffff7ffffffffeg20/efbffff9ffffffbg10/affffffbg27",
  "/ag13/dfffffdfffbfbg21/bdfffffabfffafbffffeg10/eg12/eg25/effeeg13/7ff6eg28/7ffffffefff",
  "f6g17/efffffeefdffeg38/dfffff6ff6fffff7g14/4ff6ffdfffffffffeffffeffffffff5g47/7ffbffff",
  "ffffdfffd9g15/bffffffff5g22/3fffffdfffff30ffef38ffefbg30/0g11/1ffffd4ff6f5g18/dffaffdg",
  "23/0g17/8g35/0g41/1g22/7effffffffef5g42/6fffcfffffeg10/7f7fffeg14/7ff7ffffffeg18/7dfff",
  "fdg11/dg33/7fdfffffffff7f7g46/ag23/ag29/eg53/eg11/edg18/eff6eg58/6ffffffffcfffffdff7ff",
  "fffffdg18/0fffff9ffbff9ff2g26/0ff2ffffffff1fffff4ff6g11/3ffffffff4ff2ff5ffffffffbg132/",
  "cffffff7g15/6cg34/7dfffffffcffeg20/cffeffffffdfffffeffff6ffffffbfffffffaffff59fffbdfff",
  "f9g31/cffffdg17/7ffffbg13/dfff9g17/ddfffff7fffffffffbfbfff3g29/7dffffbddffffd9ffffdg10",
  "/bg11/bfffffbg20/3ffbff2fffffbffaffaffag32/6ff2g23/2bg10/7ff3fffbfffffbffff2g134/0ffff",
  "9affaeg31/2ff2ff5ff6dd9fffdf4ff6eg19/effbg12/edg11/5fffffffffefdg45/edg12/7fffffffffeg",
  "31/7g120/"]

/-- Packed bitset 29 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask29 : Nat := sunMask% [
  "g11/3fffff1fffff9g27/bf1fffag13/9fffbfffffffdfffag11/eg11/bfffffafbg120/7fffbb4ffbf3ff",
  "faffffffffeffcdg19/dff9b14ff8ff7fffbf5ffff9fffffffffbfbg12/5ff9g11/dfdfffeg17/efdg33/b",
  "91ffffdfffff9fffffd9g15/eg23/bb9g10/bf2g11/afffffafffbg19/bfffffag11/bfffffag173/8ff9f",
  "f8ff89faffaffcff8dg25/8ffcffffffbf9fffdfag23/8g20/bff7ffff3ffffff7fffff9ffff9dg23/9fff",
  "f13fffff9fffff9ffff9g41/9g18/effff7cffffddffddg19/dfffd5fff5dfeg11/5ff7dg19/7ff7g19/7g",
  "11/bfffcfdfffffffff4g23/5f5fff5g17/4g11/5g11/5g11/dfdfffefbg135/eg101/effffffbg10/8fff",
  "ffaff8ffcbg19/9ff3bg19/0ff0fffff3bg13/0ff0g18/bfffffff5ffdg14/dff99g22/9f15fffdf7fffff",
  "dfffdd7ffbffffffdffff9ffffffffdffdg18/bb3ffff53ff1f39ffffbfffbfd9g26/bfd9g16/95ff5g20/",
  "1ff3g26/0fffffffff9fffffffag27/dfffffff0g11/1fffdfffffbg13/8g29/cffcffcffed5fffefdg57/",
  "7ddg12/dffdg17/6f77fffb7fff3f37fffb3fffbffdffbbg19/dffbf9fff7g17/7fffffbf9fff3g23/bbg6",
  "0/5g17/dg52/ddfff7g17/5dg23/ddffffdg16/7fffff7dffff5ffffffffdff5g32/9ffabf9ffbff9fffbg",
  "19/9ff1bf8ff2ff9g11/8ff2fffff7fffff0ffffffff8g20/bbfbfffffbffbfbaffabbefffffbffbbg25/e",
  "g16/bg15/eg23/bbbfffabb7fffd76ff6f7fffff7dfffffeff6dg23/dg11/dfffffffeffeg20/cffeg17/7",
  "ffbfff9fdffffffffbb7dfffffffffdg25/bffddf9g20/bfffffbg29/3b73fffbf7ff5ff7ffff7fffffb9f",
  "f1bg28/9ff9fffff1ffff9g10/b9fff5ffffffff9ff9g12/bffff7g11/3ff2fffbfbffaffaffabg31/2fff",
  "ff3fffffbffbg11/2ffffffff3ff3g17/2bg133/4ffff5effeg29/7f76ff6ff5fffffdffffdfffffffff7f",
  "dg12/cffeg13/dfff7fffffff5effcff4ffcf5cffefdg24/dffddd4g17/eg14/6g23/dfdfff7f77g11/1ff",
  "cffbffefffff7g20/bfffff3ff5ff9g11/5g14/6ffffffff3ff7g11/dfffffeff"]

/-- Packed bitset 30 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask30 : Nat := sunMask% [
  "g11/7fffff5fffffdg29/7fffeg13/dg11/dfffag11/eg11/bfffffeg128/4ffff7g12/effedg24/7dffff",
  "f7fffff5ffffdg24/5g16/dfffeg19/dg35/7ffffdfffffdg48/dg10/bf6g11/afffffeg29/ag17/eg176/",
  "bfffffb9ffffafffffadg35/bfffffdg187/cffffdg34/dfeg11/5fffdg19/7g40/dfffffffff6g23/7f7f",
  "ff7g29/7g11/7g281/effdffeg44/6ff6g20/4ff6g26/dg17/dffbdg24/7dfffdfffffffdfffddg10/dfff",
  "fbg37/57ffbf7dffffffffbfddg29/dg16/d5ff7g20/5ff3g26/0fffffffff9fffffffag35/0g21/bg13/c",
  "g29/cg14/efdg57/7ddg12/dg20/6f7fffffffffbf7g12/dffbg47/7g11/3g23/bg133/dg21/7g53/7g14/",
  "dg35/9ffbff9ffbffdg26/7ff8ff2ff9g11/cff6fffff7fffff2ffffffffcg147/d76ffff7fffff7ffffff",
  "efffdg35/dfffffffeg64/7dfffffffffdg29/dfdg188/bff3fffffbffaffaffabg31/2fffff7g20/2g11/",
  "7g17/6g247/5efffff5ffff5g36/eg17/eg14/6g25/dfff7f7g12/dffffffffefffff7g29/7ffdg11/dg14",
  "/6g11/7g17/eff"]

/-- Packed bitset 31 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask31 : Nat := sunMask% [
  "g11/7g11/dg29/5fffbg13/dfffbfffffffdfffag11/eg11/bg139/7g41/5g17/dg41/dg59/5g59/dg12/6",
  "g11/bg47/bfffffag173/8ffbffffffffaffafffffag38/9fffffag23/8g23/7ffff7g12/9ffffdg24/dff",
  "ff7ffffff9fffff9ffffdg41/dg24/cffffdg24/dffff5fff7ffeg11/5ff7g20/7ff7g19/7g53/5g327/ef",
  "ffffeg44/6ff6g20/4ff6g26/dg20/bg25/dg12/dffffdfffbg11/bg37/53ffbf7fffffffffbfdg29/ddg1",
  "6/d5ff7g20/1ff3g26/0g53/0g11/1g23/8g29/dg16/dg72/dg22/77ffff7fff3f7fffffffffbfffffbg20",
  "/dffffdg29/dfffbg23/bg133/dg21/7g25/dg21/7g62/9ffbg26/dff7ff9ff3ff9g11/8ff2g11/affffff",
  "ffcg143/7ffff7g132/dg41/dg58/7bg26/bg32/bfffffbg29/bffbg29/3ffffffffbffafffffag32/2g11",
  "/bffbg11/affffffff3ff3g266/effeffffffffcg29/dffffd7g32/eg25/dfffff7g18/bffefffff7g26/b",
  "ff7ff9g11/dg14/effffffffbff7g20/"]

/-- Packed bitset 32 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask32 : Nat := sunMask% [
  "g11/7fffff5fffffdg27/bf7g17/dg11/dg15/eg11/bg139/7g15/eg25/7fffdff7fffff5ffffdg24/dffd",
  "g11/dfdg23/dg35/7g59/dg12/2g11/bg35/bg11/bfffffag173/8fffff9ff9ffaffafffffag38/9fffffa",
  "g23/cg161/cffffdg33/dffeg11/5ff7g20/7ff7g395/9fffffafffffeg44/0ff0g20/0ff0g26/dg44/bg1",
  "4/dffffffffbg11/bg11/dg25/5bfffff9ffffffffbfdg30/9g16/d5ff5g20/1ff3g26/0g53/0g11/1g23/",
  "8g46/dg59/dg12/dffdg19/7fffff7g11/7fffbfffffbg23/bg35/bg23/bg133/dg21/7g47/7fffff7g50/",
  "9ffbg32/bff3ff9ff3ff9g11/8ff2fffff7fffffaffffffffcg148/76ffff7fffff7g54/eg64/7dg41/dg1",
  "91/3fffffbffafffffag32/2fffffbg20/affffffff3ff3g265/5efffff7fffffcg35/dg32/eg23/dfdfff",
  "ff7g12/dffdffbffefffff7g26/bff5ff9g11/dg14/effffffffbff7g11/dffffffff"]

/-- Packed bitset 33 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask33 : Nat := sunMask% [
  "g17/5fffffdg29/5fffbg13/dg15/ag11/eg11/bfffffag126/bffffff7g16/dg24/5g17/dg41/dg23/dg3",
  "4/d7ffffdg11/ddg41/dg10/bf6g11/afffffag29/bg17/ag176/bffffffdffffafffffadg35/bfffffdg6",
  "1/7fffff9ffffddg23/dffff5ffffff9fffff9ffffdg41/dg23/7cffffdg24/dffff5fff7ffeg11/5ff7g2",
  "0/7ff7g19/7g17/dfffffffff6g23/7f5fff7g17/6g11/7g11/7g17/eg266/dffeg20/dg23/6ff6fffff7g",
  "14/4ff6g26/5g17/dffbdg24/d5fffdfffffffdfffdd7ffbffffffdffffbffffffffdg21/bffffff57ffff",
  "7dg10/ddg29/dg16/d5ff7g20/dg29/0fffffffffdfffffffag35/0g11/9g23/cg29/cfffffdfffd5fffef",
  "dg57/7dg13/dg20/6f7fffffffff3f7g12/dffbg20/dffffdg21/7g11/3g23/bg61/5g17/dg53/dg21/7dg",
  "24/dffffdg16/7g11/7ffffffffdff7g32/dfffff9ffbff9g23/dff7ff9ff3ff9g11/8ff2fffff7fffff2f",
  "fffffffcg147/d76ffff7fffff7ffffffeff6dg23/dg11/dg52/7ffffff9fdg10/7dfffffffffdg29/dfdg",
  "20/bg42/bg12/7fffffffff3bg53/bffff7g24/bg16/3ff7fffffbffaffaffabg31/2g11/bffbg11/2g11/",
  "7g17/6g248/efffff5ffff5g30/dfffdd7g17/eg14/7g25/dg18/dfffffbffefffff7g26/bff7ff9g11/dg",
  "14/6g11/7g17/eff"]

/-- Packed bitset 34 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask34 : Nat := sunMask% [
  "g10/a3g11/9ffffcg22/bb3fffecg12/9fffff5fffb9dfffabbfffffffffeffffffdffffbafffffabg120/",
  "5fffdd4ffff75ffecfffffffeffedg22/7f74ff4ff7ffeef5fffedfffffffff5f7fffff7ffffff5ffdff7f",
  "ffddfffdfdffffeg16/efdg33/3bbffffcffffb9ffffffbg27/2ffffffbbfffbf9ffffefffffbf2fffefff",
  "ffffafffffafffeg23/bf2fffefffffffbfffefafffeg11/ag13/3fffffffffag12/7g11/5fffffdg47/df",
  "ffff5fffffdfffff7g17/dfffffdg12/4fffbfcff89ffffaffeff2eg19/eff6ff4ff0effff8bf5fffffeff",
  "feg11/afffffff4ff4g18/bg121/dfffddfffffffffeefcffffdg24/effeffcffccf6ffeffffffff5ff7fd",
  "fffffffff6ffffffff7ff7ff7g15/efffffffcfffff0ffcff9fffff8ff6g23/6ff0ff4fffffcff3fffff5g",
  "14/7g11/5g11/dg12/d9ffffebfffffdfffffffffag23/efbfffafffffbg11/dfdfff9g17/dfffffffdfff",
  "ffbffffebg16/b9fffffffffb9g25/5fffdf5ffb9fffffffdffbddg35/dffffbf1fffbfffffaffff9fffff",
  "aff8ffaag19/bff3bg19/0ff0ffffffbffff2bfffffff0ff0ff1fffbffffbefffffafffffffdg17/dffb9g",
  "22/bf3dfffdfffffffdffffffffbf7ffff9ffffbbg10/dg18/bb9ffff58ffffb0ffff38ffaf98g26/afb8f",
  "fffffffaff9ffff90ffff5fff1g14/0ff2ffdg23/0fffafffff9dfffffdag35/0g11/1fffddffff9dg12/8",
  "fffff3fffbg11/afffffd5fffff76ffee7fffefdg39/ecfffffeg10/5d5g15/cffffffd7ffffefffffe7ff",
  "fff7fffffbfffffbfffbffdffbg23/bfbfff7g13/9dff7f7fffffffff3g23/bg12/bfffffaffffbeg10/ee",
  "g22/efffff8fffff8ag16/dfffffeg24/efffffefdffffdg18/eff6g20/efffffffffeg13/eff6effff5fd",
  "fffeeg13/dffffdfffdfdg18/8ffaaf9ffbffdff3bg19/aff2bf9ff0ffaffaefffffff8ff2effff5fffff2",
  "afffffff8fffff9g15/bg121/5fffdd7ffff7g16/cg35/df5ffffdeffff5ffffddfffff7ffffffcg10/5ff",
  "ffedg11/7ffffffdfffd5dfffffdfffdg29/dfdg22/7fffff7g12/dfffd7g142/bf2fffffbffaffaffag20",
  "/aff2bfffffff2ffaff3g20/3ffffffff3ff7ff3fffbfffffefffffeg121/1ffff9ffffff0fffe9ag34/b0",
  "fffff5fffef9fffff4fffeffffffdg12/cfffff1ffff9fffffdffffeb7ffff5efffef4ffdf5cfffffeff7e",
  "g19/eff7f7cffdff4ffdcfffffffcff5f5fffffffff7e7g12/7ffffffffdeffffff77g11/4ffcffcffeffc",
  "ff7g26/5ff5ff4ffcffffffff4ffffffffdfffff6ffffffff6ff7ff7ffffffffdffffffff"]

/-- Packed bitset 35 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask35 : Nat := sunMask% [
  "g11/3g11/9g33/eg13/9fffff5fffffdfffffbfffffffffeg19/bg125/d6fffff7ffeg11/eg26/4ff4ff7f",
  "fefffffffdfffffffffdf7fffff7ffffff7ffdfffffffdg138/2g11/ag35/2g11/bg35/3g143/5fffffeff",
  "afffffefffff2g26/4ff0fffff8ff5fffffeg23/4g166/dg30/cfffff6g11/5ff7fdg18/7ff7g26/cfffff",
  "2ffcff9ffffffffeg26/0ff6fffffcff3fffff5g221/7g86/efffffbg44/4ff6g20/4ff2ffdg23/dg47/dg",
  "11/dg32/dg19/bfffff5fffffb0ffff78ffef9g30/8ffffffffaff9ffff94ffff5fff1g14/4fffffdg23/0",
  "g53/0g11/5g29/3g22/5fffff76ffef7fffffdg39/eg35/cfffffff7g23/bg15/bg44/dg62/bg11/eg29/8",
  "fffff8g17/dg43/dg21/6g53/5fdg18/dg10/dg18/8ffag11/3g26/9ff0g14/cff6fffffdg14/cfffff9g1",
  "43/7ffff7g54/5fffffeg16/7ffffffcg10/7g24/dffffddg41/dg28/7g12/dffff7g144/2ffffffffefff",
  "ffag32/6ffeff3g32/7ff7g149/8ffffdag35/1fffff5fffff9fffff4g23/cfffff1ffff9fffffdg12/eff",
  "fffdffdf5fffffffff7g32/6ffdffffffffcff7f5g11/7g12/7g16/7g120/"]

/-- Packed bitset 36 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask36 : Nat := sunMask% [
  "g11/7g11/dg27/bf7fffeg13/dg11/dg15/eg167/eg26/effcff7fffff5g32/dg37/dg95/dg12/2g11/bg3",
  "5/ag11/bfffffag173/dffffffffbfffffafffffag20/efffffcffcg14/eg23/cg166/dg24/efffffeffff",
  "feg11/5ff7g20/7ff7g145/dg45/efffffag17/dfffffbg55/dg54/dffbg59/9fffffafffffeg44/0ff0g2",
  "0/0ff0g26/dg44/bg14/dg32/dg20/bffff5bfffff9g10/dg30/9g16/d5g23/1g29/0g53/0g11/1g23/8g4",
  "6/dg75/dg41/bfffffbg23/bg83/bg41/9g67/dg21/7g47/7fffff7fdg48/9ffbg32/bff3ff9ff2ffbg11/",
  "8ff2fffff7g14/cg149/7ffff7g54/5fffffeg16/7ffffffcg41/dg41/dg22/7g168/3fffffbffafffffag",
  "32/2fffff3g29/3ff7g265/5efffff7ffff7cg29/eg70/7g12/5ffdffdffffffff7g26/dff5ff5g11/5g23",
  "/7ff7g20/"]

/-- Packed bitset 37 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask37 : Nat := sunMask% [
  "g11/7g11/dg33/eg25/dg156/dfffff6ffffffffeg11/eg26/cff4ff7ffeg32/7ffdg146/2g47/ag11/bff",
  "fffeg29/3g22/7g17/dg47/dg11/dg29/dg12/dffffffffbfffffbg32/dffdfffff9g32/dg158/efffffff",
  "dg36/6ffeffffffff5ff7g20/7ff7ff7g311/dg17/dg40/dffffffdg20/ag50/4ff6g20/6ff6ffdg23/dg5",
  "9/dg32/dg20/dffff59fffff9g10/dg30/9ffffffffbff9ffffd5ffffffff7g14/5fffffdg23/0g53/0g11",
  "/5g23/cfffff3g38/eg41/eg127/ddg62/bg11/eg29/8fffff8g17/dg38/dffffdg21/7g47/7fffff5fdg1",
  "8/dg10/dg18/dffeg11/7g26/dff6ffeffeffffffffcffefffff5g14/cfffffdg137/dffffd7ffff7g54/5",
  "ffffdeg16/7ffffffcg10/5g24/dfffffdg41/dg22/7fffff7g12/dffff7g144/bffffffffefffffeg32/6",
  "ffeff3g29/7ff7ff7g263/efffffdfffffcg41/4g11/cg16/7g12/7g16/7g120/"]

/-- Packed bitset 38 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask38 : Nat := sunMask% [
  "g11/3g11/9g33/eg13/9g11/dfffafbfffffffffeg19/bg126/4ffff7fffedg10/edg25/4ffeff7g10/dg1",
  "1/7fffff7ffffff5g16/dg64/dfffffdg59/bf2g11/ag35/2g11/bfffffeg15/bg157/cfffffeffabffffa",
  "fffff2g26/cff2ffffffbfdfffffeg15/bfffffffcg21/bg125/ddg12/cffffdg34/dfeg11/5g23/7g38/e",
  "g11/eg29/7g29/7g11/7g24/ddfffffbg15/eg29/ag23/bg31/bfffffbg141/efffffeg44/4ff6g20/4ff6",
  "g26/dg20/bdg25/dfffdfffffffdg15/dffffbbg29/bbfffff5bffffb9ffffbfffbfdg30/9g16/95g23/5f",
  "f3g26/0fffffffff9g43/0g21/9g13/cg44/efdg95/7g11/bfffffbfffffffffbg29/7g17/7g11/3g157/d",
  "g21/7g53/7fdg48/9ffabg11/bg25/9ff2ffbg11/cff6fffff7fffff2bfffffffcg21/bg125/df7ffff7g1",
  "6/dg35/df5fffffeg16/7ffffffcg35/dfffd5dfffffffffdg29/dfdg22/7g168/2fffffbffafffffag32/",
  "2fffff3g20/3g11/7g265/5efffff4ffff5g36/cfffff4fffdfffffffeff7g11/7f7g29/7g12/4ffeffcff",
  "efffff7g26/7ff7ffcg11/4g23/7ff7g20/"]

/-- Packed bitset 39 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask39 : Nat := sunMask% [
  "fffff7fff3f7fffff5fffafdg27/7f5fffafffffffdfffffdfff6fffff6f5fff2fffffff5fff6fffff3fff",
  "ffbfffffag126/bf4ffbf7fffaffffffffeffed7g18/eff7f59ff3ff3fffff3fffddfffffffff3f7ffffdf",
  "cffedf5ff3df2ff6fffffffdfff6g11/bfffffacg35/dfffffcfffffdfffffdg16/eefffffcffffafffffb",
  "ffffffeffffeffffff1f6fffffffff5f2fff6g25/efffffafff6fffffff7fff7fefffefffff5fffff6f7ff",
  "fcfffff4f2fffffffffafffff3g126/dfffbfffffa5dfffafffffa8g23/5dffffefffff2fffff5fffff4df",
  "ff65ffff36ffff64fffff5ffff75g25/7fffff9ffffddffff7g23/7ffffff9fffff9ffffdg18/5fffff7ff",
  "fffdg10/dg10/bdffffff3fffe70ffffdg24/cffff5ffffefafffafffffff5ffff5g12/dffff54fffeg18/",
  "7ffffff5ff7f7dffecd1fff6fbff7c7g18/dffe551ff6ffffff6d3fffff5ff645fffffffff76fdffeed5ff",
  "74ffff6dg10/effffff9dg16/afffffcg23/ddfffaffffffddfffffdffffddfffbg11/ecdfffecffffa9ff",
  "fffaffffabfffff7g10/e7g11/6g19/eff77f6ff76g13/6ff6eg28/77fffffeffff67g16/eeffffeefdff6",
  "g20/cff6g14/5fffef6ff6fffff6ffffffffcfffef4ff6efdfffffffffeg13/5g14/b3ddffb5g24/55ffb5",
  "fffffffdfff5d7fffffffffdffffbdf7ffffd5fff5g18/7ffffddfffff75ffff75ffb7ddffb5g25/5fff5f",
  "ffff5d5fff7d5ff775fffffffff3dfdfffdddffbdfdff7dg17/3f0fffff2fff5fafffef8fff2g23/7fffff",
  "ff0g21/1fffff7f6fff6fcfff4f0fff1fffffefffff7fffffffcfffff4ffe45g42/4fff4dffff7g10/655f",
  "ffedfcffecddffecf6ff7ffffffeffff677fffffffff7f7dffffdffffffdg23/dffffdg11/dfffffffff7f",
  "7fffffffff7ffdffffdfffffffff7g18/bg12/7g10/a7g23/5g11/dffff7dffff7fffff77ffffefffffedf",
  "fffeg11/efffff3ffffffdg21/6cg24/d7fff5g22/6fffff6ff5ff6455ffe6fdff75fffffeg19/1ffaff9f",
  "fbff9g23/dff7ff0ff2ff1fffff1fffff4ff6fffff6fffff2ff7ff7ff4ff2ff0ffafffffbg132/576ffff7",
  "5fffefffff7feff647g18/cffedfffffffdfff5fffffffcffeg12/5f5ff7f7cffeeffff65fffffeffff7ff",
  "ffffbfffffff5ffb551ffbbdffff57g28/5f5ffffdg15/b77fffbdf7fff775ffb7f5fff5g17/9ffff7f7ff",
  "ff55fffbbffff3b7g21/7f7fff75fffffddffff5dfff7d5ffff9dfff35ffffffdfffbdffffb1fffffbdg12",
  "/2ff3ff2fff7fbffaffaffa3g19/effeffffffff2g11/7ff7g11/27ffff6fffff37f2fff3fffffbffff2g1",
  "34/0ffbf52ffa6ffffff7g21/75faff2ff5fff5d9fffddg18/4fff4fcffbcf0ff6ffffffedg11/5fffffff",
  "ffef5g33/eddg10/5g12/7fffff7fff67fffff55ffff5g12/dfff777ffffbfffffff0ffe6faffe2ffff68g",
  "22/6ffbff7ff8fff4fffffff4fff5ffff71fffff5f4ffe4f7ff77f6ff67fffffeffffeff"]

/-- Packed bitset 40 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask40 : Nat := sunMask% [
  "fffff7g11/5fffeg29/7f5g11/dfffffdfff6fffff6fffff2fffffffdfffffffff3g138/bf7ffbf7g16/dg",
  "22/7f79ff3ff7fffffffffddfffffffff3g12/df5ff7df3ff7fffffffdg21/eg36/dfffffcfffffdfffffd",
  "g16/eefffffcffffefffffbg11/effffff9f6fffffffffdf2g39/eg13/eg15/ef7fffcfffffcf3ffffffff",
  "fag136/bfffffedffffefffffb9g23/dg11/afffffdfffffcg10/7effff6cfffffdffff7dg138/dg12/0g2",
  "9/dffffdffffffag11/5g22/d5g29/7g11/3ffffffff7g26/3ff6ffffffff3g20/7g17/7g11/effffff9g1",
  "7/ag29/dffffag13/dfffffffffbg11/ecdffffdffffbdfffffag22/eg35/7fffff7eg13/7ff6eg28/7fff",
  "fffeffff6g17/effffffffdff7g20/dg17/5fffff6ff6fffffeffffffffcfffff4ff6ffdg23/5g15/bg30/",
  "57ffbffffffffdfffddg15/bffffffff5fffdg18/7fffffdfffff75ffff75g35/dg11/5ffffd5ff7f5g12/",
  "dffffddfffffdff7g18/bf0fffff7fffdfffffefbg35/0g29/6fffefcfffcf1fffffffffeg13/cffffffff",
  "ec5g42/4fffcg16/6fffffeffcffecddffecf7ff7ffffffeffff7f7g11/7dffffdffffffdg23/dffffdg11",
  "/dfffffffff7f7g27/7g18/bg23/bg65/efffffeg11/efffffbffffffdg21/7g25/dg36/dff6eddffeefdf",
  "ffffffffeg19/5fffff9fffff9g23/dff7ff1ff2ffffffff1fffff4ff6fffff6fffff3ff7ff7ff4ff6ff5g",
  "141/dffffff75g14/7dg19/dfffdfffffffdfffdfffffffcffeg14/5g14/7dfffffeffff7g14/7fffdf1ff",
  "fbfffffdg31/5g29/7fffff7fffff5fffdg17/9ffffff7ffffd5fffffffff3bg35/ddfffffffff7d5ffffb",
  "ffffbfffffffdffffdffffbg20/3ffbff7fffffbffeffbffbg32/2g26/2g11/7ff3g14/6g134/4ffffd2ff",
  "eeg28/7dfbff2ff5fffdd9fffdg19/4fffefefffcf5ff7ffffffedg11/7fffffffffefdg34/ddg10/dg12/",
  "7fffffffffeffffffddffffdg12/dfffff7ffffbfffffff5fffefafffffffffbg25/bfffff8fffefffffff",
  "4fffffffffbfffffff4fffeg17/efffffff"]

/-- Packed bitset 41 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask41 : Nat := sunMask% [
  "g17/5g35/5fffbfffffffdfffffdfffeg11/afffffff7fffeg17/ag126/bffffff7g16/dg24/5g17/dg22/",
  "dg18/dg21/eg36/dfffffdg11/dg16/eefffffcg22/effffff3f6g11/afffeg43/7fff7feg15/7f7g21/ef",
  "ffff7g130/bfffffedffffefffffacg35/bfffffdfffffeg11/effffecg37/7g11/dg28/7ffffff9fffff9",
  "ffffdg18/5g22/dg18/7ffff7cg29/dffff5ffffffeg11/5g22/d6g22/7fffffffff7f7fffeg11/7g29/7g",
  "17/6f7fffffffff7fffffeg161/e7g34/77g19/7ff6eg35/effff67g16/effffffffdff6g20/dff7g14/5f",
  "ffff6ff6fffff7ffffffffcfffff4ff6g26/5g17/dffb5g24/55ffb5fffffffdfff5d7fffffffffdffffbf",
  "f7fffff5g28/dfffff7dg11/dg29/5g16/d5ff7f5g12/dffffddg29/0fffffffff5fffffefag27/7ffffff",
  "f0g21/3fffff7f6fff6fdg15/efffff7fffffffcfffffcffed5g42/cg20/6dffffeffcffeeddg20/7f7fff",
  "ffffff7f7dffffdffffffdg23/dffffdg11/dfffffffff7f7fffffffff7g85/5g11/dfffffdg23/dg29/dg",
  "21/7dg24/dffff5g35/dddg35/5fffff9fffff9g23/dff7ff5ff3ff1g11/5ff6fffff6fffff2ff7fffff5g",
  "147/57fffff7g15/7dg23/dg11/5g23/7f7ffff7g16/effff7g14/7fff77dfffffffff5g29/5f5g20/b7g1",
  "1/7g29/bg11/77fffffffff3bg53/bffff77g40/3ff6fff7fbffeffeffe7g31/2g26/2fffff6fffff7g17/",
  "6g134/4ffff5effeg35/7ff5fff5ddfffddg18/6fff5fcg16/dg23/5g34/ddg23/7fffffffff7fffffff5g",
  "17/dfff7f7ffffbfffffffcffe7faffefffff7eg25/bff7ff9fff4fffffffcfff5ffff71fffffffcffe4ff",
  "ff7g12/effffeff"]

/-- Packed bitset 42 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask42 : Nat := sunMask% [
  "g11/7fffff5fffffdg29/5fffeg13/dfffefffffffdfffag11/eg11/bfffffag128/6ffff7fffeffffffff",
  "effedg22/7f7dff7ff7fffffffffddfffffffff7f7g12/5ff7g13/dfff6g17/ag36/dfffffcfffffdfffff",
  "dg16/eeg28/effffffbf6g11/ag35/afffeg13/efffeg35/eg136/bfffffadffffafffffacg23/dfffffef",
  "ffffbfffffdfffffeg11/eg43/7fffff9ffffdg29/7ffffff9fffff9ffffdg53/dg12/cffffdg24/dffffd",
  "ffffffefffefffffff5ffffdg18/7g29/dfffffdffefd9fffffbff7g20/dffff51ff6ffffffff3fffff5ff",
  "6f5fffffffff7ffffffff5ff7g17/eg137/eg35/7ff6ff7eg13/7ff6eg35/effff6g17/efffffeffdffeg2",
  "0/dff7g20/6ff6fffff7g14/4ff6g26/dg17/dffbdg24/5dfffdfffffffdfffddg10/dffffbffffffffdg2",
  "8/dfffff7dffffffffbfddg29/5g16/d5ff7f5g18/dffbg26/0fffffffffdfffffffag35/0g21/9g13/cg2",
  "9/cfffffcffed5g63/7d5fffeffffffffdffeg12/effff6f7g11/7dffffdffffffdg23/dffffdg21/7f7g4",
  "6/bg23/ag83/efffffbffffffdg21/7g25/dg33/7ffffffffdg35/1ffaff9ffbffdg23/dff7ff0ff2ff1ff",
  "fff1fffff4ff6fffff7fffff2ffffffff4ff2g144/df6ffff7g12/eff6cg23/dg11/dfffffffeffeg36/ef",
  "fff7ffffffbfffffffdffbd5dffffdffffdg31/dg20/bf7fffbg36/9g12/7ffffbffff3bg29/dfffffdfff",
  "ffddg10/bg16/bg12/bg16/bff2fffffbffaffaffabg31/2g26/2g11/3g17/2g134/0ffff5affag32/aff2",
  "ff5fffdf9fffdg25/cg15/edg11/5fffffffffef5g34/ddg23/7fffffffff6g25/dfff7f7g12/cffeffeff",
  "efffff7g29/7ffcg11/cg26/7g17/eff"]

/-- Packed bitset 43 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask43 : Nat := sunMask% [
  "fffff7g11/5fffeg31/5g11/dfffffdfffefffffefffffag17/bg11/ag126/bffffbf7g16/dg22/7f59ff3",
  "ffffffffbfffddfffffffff3ffffffdfffffdfdff7dfbg10/dg15/bfffffedg35/dg17/dg28/eg17/effff",
  "ff1f6g11/2g39/6fffffff7fff7feg15/7fffffcfffff4fbfffffffffefffff7g126/dfffffffffedffffe",
  "ffffffdg35/afffffdfffffedg10/effffecfffffdfffffdg138/dffffff7ffff74g34/7ffffffeg34/d5g",
  "29/7ffffffffeff3fff6ffff7g26/7ff6ffffff6f3g20/76g11/effffeg138/7g10/e7g34/77g19/6ff6eg",
  "35/effff67g16/effffffffdff7g20/dg17/5fffff6ff6g20/4ff6ffdg23/5g15/3g30/57ffb7g23/dffff",
  "bdfffffff5fff5g24/dfffff7dfffff5g35/dg10/d5ffffdg23/ddfffffdg21/3f4fffff6fff5fefffefff",
  "ff3g23/7fffffff5g21/3fffff7fffff6fdfff5fcfffffffffefffff7fffffffcfffffcffedg43/cfffcg1",
  "6/6dffffedffffeefdffecfeg14/7g11/7f7g12/dg23/dffffdg11/dfffffffff7f7g17/dg52/bg24/5g11",
  "/dfffffdffff7fffff7fffffefffffedffffeg11/efffff3ffffffdg21/7dg24/d7g39/dd5fffffdfffdg2",
  "5/5fffff9fffff9g23/dff7ff5ff2ff1fffff1fffff7ff6fffff6fffff3fffff7ff5ff6ffdffeg138/57ff",
  "fff7g10/7ffff75g23/dg11/5g23/5g17/dg10/7g18/5f1fffbfffff5g29/7f5g20/b7fffffdfffff7f5ff",
  "fffdg143/2ff3ff7fff7fbffeffffff7g31/2g26/27g10/77g16/6g134/cffffdaffeg32/bffaffdfffdd9",
  "fffddg24/efffdfdffefffffffdg23/dg34/ddg23/7g17/dffffdg12/dfffff7ffffbfffffff5fff7fefff",
  "ffffffbg25/bfffff9fffcfffffff4fff5fffff1fffff5fffff6fffff7fefffffffffefffffff"]

/-- Packed bitset 44 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask44 : Nat := sunMask% [
  "f22040f16ff1f82064ff2069ffffffff644g10/860fffffff32440ff2f55f02868f566c4f03f40fc2f61ff",
  "fffff3f448f1204fff2040ffffff4020ff89efff0020ffffffff0022ffcfecff1221ff0f20ffffffff8bac",
  "ff2fa6ff0021ff4566ff1131fff9g10/5335g10/60ff40a0ff5f64c46f6fff4f64c4ffffff6f6edf4f66cf",
  "5f64c46f64c6ffffff4f64c44fe4d4ffffff4f66c47f64c44f6ff5ffffff4f64dd4f64c4ef66f64fe4c4f0",
  "2248ff6ff9f4644cff216affa24fff644fffa26aff2f48fffffff32fccff215ef06068ff664cff204fff3f",
  "fbfffffff7644ef92248fffffff0a0c871755129fff1ffffffffa460212eff6f65ff313cc0g12/232cc02f",
  "2656296468757755352448392f61ffffff63245a29f4f0af644061a44f6e6fe6576ff5576fc44f6f64ceef",
  "ff4f6f4f566f645f7f57ffffff476f444f6f54466f6dcfefcc566f444e6f65ffffff476f4c67ff67cf6f44",
  "4fef44442041117ff1222277ffe06100224f6f6f6f5f254f0f6041ffffff0320414fe455012069c5664512",
  "2045082f61ffffff432449016041ffffff4fa0c15f7153137ff31771571f7173ffffff5f755fffffff1ff1",
  "53g12/1f735713717b57775713715b1b7ff3ffffff53757bffffff9f795b57f15343224103fffff322664f",
  "e66403224fffffff576f44cf6644ffffff0322c02f2276ffffff4f76e41322402b2f61ffffff53264823f6",
  "62ffffffcfa240412048416fff05205f0f216001aa4fff664f51f040ffa8cfffffff0720f1ff345421206f",
  "456e44f5a04489efe9ffffff43244fffffff8fa8c94fb440g126/456ffdf120440ff06f21624f5f755f736",
  "2660f6044ffffff032f440ff454ff206c55764611f0d44d6f67g20/704441a0445f33514f6fffff264c4f6",
  "664dfbbdf4fe6ff7f2f44cfeac8ffffff5f3f514f22544f22e84f66f45f22404faf71ffffff6ff66a4f224",
  "0ef22e25ffe404f20404f6ff1ffffff0f20f44f664f6f64cf5f64441fa040ffffff0f20624f20540f30684",
  "f6644ffffff4f2f61fffffffffc48ffffff8f20c06ff0484664cf89eff900604f0ff260006acf4f644f9cf",
  "8c80f6040ffffff0760c0ff62761173f945f7441f6040286f65ffffff47645a0360408fff44e8e8c8caa8f",
  "80feff1022ff40ff8f80222ff4f64ff12f0f29f3ff1ffffff0320f00f20f42f22fa5777f5122ff08a2ff1f",
  "ffffff324f80324ff8f60f062f2fa617040716ff16960446f7f6063626f7f755f7560486f6f40ffffff63f",
  "0f07ff854ef6168f5664f756040696f71ffffff6b644861e042ef7040e9e8c85132c811fff92ab2eefffff",
  "f003acf4f76ff5474ccafbaeaffffff233feaff32fef030ea45ffceffffff083ff9fffffff736ea0530c88",
  "fb0ca40b0ccc43844817ffd9831f48f386480b24fcf744f90b0448f30c5ffffff8bbcfd8f70548030ecc77",
  "6f6923044ec7ff5ffffffc3354c85f0448f7044c0b044c46448c16fffcc644ecf6468c0f6ffcf644fd0644",
  "9cf6c48ffffffdf64f8cff45cf064f8c5664ef06448eaef6bffffffef6548d164fccf6458d0e448ffa8ccf",
  "fffff0420440f206404224fff644f1421768fa8ccffffff0720f40fa8f404206c55664415284c0cff65fff",
  "fff47a45e052045ffffff46b8464f30e0cfeff91f33f58f20e0afaaef5f64ff1f31e04ff4e4g12/0f20f70",
  "f20e84fe6e41f20f00f2ff1ffffff4f35e8ff21e08f20e04fa4e84fff483b7ff3ffffff1f3f71f82f4fffe",
  "f4fffffff0f2f40ffffff2bff418f2f5c082f684d6ff599afcf082ff1ffffffcbafc8092f408f2f40c8af4",
  "0666f66456ff5456f44cfff75f77fff7fff7f54ef444f6f44ffffffff6f4c4fef54ffffff456f47dfefcc4",
  "c6f65ffffff67ff6fc56f44cf6f4644ef44c420c4836ff12222660f206800224f4f645f3020604f2240fff",
  "ffff764542fa0d41131f9cfeeccffffff8f2ff1ffffff43a448232262ffffff40a040722262fb6ff322226",
  "62f226f222aff6fe6ff32a26a6f676g13/6f66762b326a6fe666fffffffbbf73ffffff73f77b6766f6afaa",
  "ee62f262g120/4f3f4045ffff0238f40f307a11335f4f744ff030401f3151ffffff0330400ff05600347c4",
  "57644ffffff983f61ffffff47f44c23b2628f304040b0406a636f2b6ff31931550f236008234f4f65ff58f",
  "9410f214fffffff0b21480ff154ffffffcd67f41f216a2b2f63ffffff4bad4c092148ff214259b3d1g120/"]

/-- Packed bitset 45 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask45 : Nat := sunMask% [
  "f02040f16ff1f02044ff2061ffffffff644g10/040fffffff32040ff2f55f02068f56644f02f40f82f61ff",
  "fffff3f448f1204fff2040ffffff4020ff89efff0020ffffffff0022ffcfecff1020ff0f20ffffffff8ba8",
  "ff2f22ff0020ff4566ff1131fff9g10/5335g10/20ff40a0ff4f64c46f6ff74f64c4ffffff4f66cf4f64cf",
  "5f64c44f64c4ffffff4f64c44f64d4ffffff4f66c45f64c44f6fe5ffffff4f64cd4f64c4ef66e64fe4c4f0",
  "2048ff6ff9f4644cff2068ff224fff644fff226aff2f48fffffff32f48ff205cf02068ff664cff204fff3f",
  "f9fffffff7644cf12048fffffff0a04871355121fff1ffffffff24602126ff6f64ff312440g12/2324402f",
  "2454212468757755312440292f61ffffff63244821f4f0af244061a44f666f66476ff5466f444f6f64ceef",
  "ff4f6f4f566f445f7f55ffffff476f444f6f54466f6dcfefcc566f444e6f65ffffff476f4c67ff67cf6f44",
  "4fef44402041117ff1222267ff206100224f6f6f6f1f204f0f2041ffffff0320414f645500206945664510",
  "2041082f61ffffff432449012041ffffff4fa0415f7153137ff31371571f7173ffffff5f755fffffff1ff1",
  "53g12/1f715713717b5777571371531b7ff3ffffff53755bffffff9f715353f15343224003fffff322664f",
  "666403224fffffff576f444f6644ffffff0322402f2276ffffff4f66441322400b2f61ffffff43264823f2",
  "62ffffff4fa240412040016fff01204f0f206001224fff644f11f040ffa8cfffffff0320f1ff205401206f",
  "456644f1204089afe9ffffff43244fffffff8fa8c94fa040g126/456ff5f120440ff06f01224f5f755f332",
  "2660f2044ffffff032f440ff054ff206c45664411f0444d6f65g20/204441a0445f33514f6fffff22444f6",
  "664dfbbdf4f66ff5f2f40cfaac8ffffff5f3f514f22544f22684f66f45f22404f2f61ffffff6ff66a4f224",
  "0ef22624ff2404f20400f6ff1ffffff0f20f04f664f4f644f5f64440f2040ffffff0f20400f20540f20684",
  "f6644ffffff0f2f61fffffffff448ffffff8f20404ff04040604f89eff900604f0ff06000624f4f644f98f",
  "8c80f6040ffffff036040ff62761171f945f6441f6040086f61ffffff4364480160408fff40c8e8c8caa8f",
  "80f6ff1022ff40ff0f00222ff4f64ff12f0f01f3ff1ffffff0320f00f20f42f22fa5777f5122ff00a2ff1f",
  "ffffff324f80320ff8f20f062f2f2616040616ff16160446f6f6063626f7f755f7160406f6f40ffffff63f",
  "0f06ff0546f6068f5664f716040696f61ffffff636448616040ef6040e9e8c84030c801fff92232eefffff",
  "f0032cf4f74ff5474ccafbaeaffffff233feaff32fef030e845ffccffffff083ff9fffffff336ea0130c88",
  "f30c840b0c8c03044817ff58030f48f306480324fcf744f9030448f3045ffffff8bb8fd8f305480306cc57",
  "6f4903044cc7ff5ffffffc3344c81f0448f3044c0b044c06448c16fffc0644ccf6468c0f6ffcf644fd0644",
  "9cf6448ffffffcf64f8cff45cf064f8c5664cd06448ea6f6bffffffcf6448c164f8cf6448c0e448cfa8ccf",
  "fffff0420440f206404224fff644f1420448fa8ccffffff0720f40f20f404206c4566441420440cff65fff",
  "fff47244c052045ffffff44a0444f20e08feff91f31f50f20e08faaef4f64ef1f20e04ff4e4g12/0f20f50",
  "f20e84f66e41f20f00f2ff1ffffff4f24e8ff20e08f20e04fa0e04fff403b7ff3ffffff1f3f71f82f4fff6",
  "f4fffffff0f2f40ffffff0bff410f2f54082f684d6ff598afcf082ff1ffffffcbafc8092f408f2f4048af4",
  "0666f66456ff5446f444fff65f77f7f7f7f7f546f444f6f44fffffff76f444f6f54ffffff456f45dfefcc4",
  "c6f65ffffff676f6f456f44cf6f4444ef44402040016ff12222660f206000224f4f644f1020400f2040fff",
  "ffff764440f2054113179cfeeccffffff0f2ff1ffffff432448232262ffffff40a040622262f36ff322226",
  "62f226f2222ff6f66ff3222626f666g13/6f667622226a676666fffffffb3f73ffffff73f77b6766f6afaa",
  "ea62f262g120/4f3f4045ffff0030f40f306011335f4f744ff030401f3151ffffff0330400f30540030684",
  "57644ffffff083f61ffffff47744c2332628f304040b0406a236f2b6ff31931550f216008234f4f65ff18f",
  "1410f214fffffff0b21400ff154ffffff4d67f41f21402a2f63ffffff4b2548092140ff214059b151g120/"]

/-- Packed bitset 46 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask46 : Nat := sunMask% [
  "f7ffdfff6ff7ffffffff7ffdffffffffefdg12/7ffffffff64dg10/effff66ddf6fffffefff5fffffff7fe",
  "fff777dg13/cdf4ffag17/2fb3g16/afffffffffcfecffaffeff2bf1ffffffff3bbbg14/dfbdg264/df6ff",
  "ffdg11/c6f2fffff7g21/efffcfeffffefffff9ffffdd7ffffbffbfe9ffffffff2fdeg138/cef9ffbfffff",
  "b3bbffffefff3fbbdfefeg21/cfecdfcffdff63fbffdfffdf33fbfffeg10/63eeg20/dfffff37fffbfffff",
  "f7f7g26/3g12/9fffff5fffff5f7fffbbfffffffff3fffffffbfffbg18/effaff2ffffff322f7ffefff2ff",
  "feg15/6ff6ffffffe322eg13/7f77f73fa2f2ffbff3ffffff7726ebb3f7g14/dff1ffffffff3ff3ff7ffff",
  "dcffbfffff7dg19/5ffbfffffddcfff9ff7fffe6fffff6fffff9ffffff4ff5dg145/45effdffe6f76fffff",
  "6fe6cf7ff7dfffffffffeg15/dffddcffffffdff7d77ffff6ffffe7g36/7f7ffffff6ff6f7ffffffbff7fe",
  "6g10/efffffffff7fffffffbbffffffff6fe6ff7fbfffffbfffffffff6ff6effffbg14/dff4cfdf6ff1fff",
  "fffff6ffcdf66ffff6eeg12/1g18/9ffaefdf6fc5g10/eg10/ccg19/d7ffff8feff9177fff6ffffccfefff",
  "6f6g11/eff8ffffff476ffffffffe97fffb4ffff4fffffffefff5ffffff676ffabg17/cffcffefefffcf6f",
  "ffffffff4f6effff64g10/7fffffffffcf64ffeffcfd6ffeff5f77f5ffeffffffffdfffffffffcfeff77g3",
  "2/6f7fff7f66efff77g31/eefffebff77g13/7ffffff6b66eag18/dfffcf5fffff2ff2ffffffff1f3acfff",
  "f6g20/7f7feffffefffff2g16/bg15/9ffbdg16/9cff57fffffb1f5ff7ffcfff3dfff75dfffffffffbg10/",
  "bbdfffff9defafbedff7ff6fffffffefffdg13/dffdg13/c5fccfd57fffff65g31/9fffffffff4ffcffcff",
  "fbf4f9cf66cef3e6fag39/cffffffff57f7f56ffffe4ff6effff6eg19/57f5ffffffffcffceddfffdd77ff",
  "fffeffe5fffffffffcfefdf7dg133/efffff3ffff7g11/dffafefffefefffffffffaff4ffffff6fffefffb",
  "ffe4effedcfeff5bbbffffabff7ffffffcbafec99g30/6ff5fffffdff7g17/6g11/7ffffffffcffffffffe",
  "ffffffffefffff5g14/7g15/cff4dg15/7fff8f22dfef64dg21/64dfaffaff9ff1ffcfeedfffffffffbg15",
  "/bf73g266/76fef7ffffff3ffbff6ffeeg12/3fffffff7ffffeffbff22ffff7ffee7fffffffbfff3ffffff",
  "f7feeg19/eaffefef6fff9fbfffffffffaf2fcfef6g11/3g15/efffdfffffffcf6fffbfafffffbfeffffff",
  "ffbafef99ffdg133/"]

/-- Packed bitset 47 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask47 : Nat := sunMask% [
  "f7fffffffff7g35/7g41/7fffffff7fffff7g17/dfdffbg17/3g29/dfffffbfffff3g11/bbg16/dfbg287/",
  "3g44/bg17/bffffffff3g144/9g22/bfdg29/dffffdg12/dff3g17/3g28/37fffbffffff7g28/7g12/bg18",
  "/bg21/bg21/bg40/7ff7fffffff77g17/7ff7fffff3ffbff3fffffff73ffbfbg34/7g15/dg19/7ffffffff",
  "fdg24/bg456/bg54/7ffffbffffbffffff7fffffdg29/577fffffffff97fffffffff7g11/7fffffff77g24",
  "/dffffffffdg11/5f7ffffffdg40/7ff7g26/7g33/7fffff7f7g62/7ffffffff7g45/bg102/57g47/bg46/",
  "dg23/57ffffffdg44/dffdg10/7fdff7g52/dfffff7fffff5g29/57g10/dfffffffffdg12/7g13/dg147/7",
  "g65/7g11/7g153/dg22/7ffffffddg21/7fffbffbff9fffffffffdg27/7bg382/7g35/7g29/7g11/bg10/b",
  "bffff9g136/"]

/-- Packed bitset 48 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask48 : Nat := sunMask% [
  "f7ffffff6ff7ffffffff7ffdg32/66dg15/77fdf6fffffeg11/7fefff77fdg379/6g16/e6f3g27/efffefe",
  "g10/bffffff7ffffbffffefffffffff3ffeg138/eef9ffbfffffbfbbffffefff3fbg27/effeffcffdff6g1",
  "1/77fffffeg10/67feg143/bfffffffffbbbffffeg33/ebabg16/77ffffabfaffbffbfffffff737fbf3g16",
  "/dff1ffffffffbffbff7fffffdg29/5ffbfffffdffffffff7ffff6fffff6fffffbffffffdg269/7g11/6g4",
  "3/bbffffffff6fe6ff7fbfffffbfffffffff6ff6g26/dg17/dfeg39/9fffffdfefc5g21/cg20/d7ffff8fe",
  "ff99fffff6ffffccfeg27/476fffffffff97ffff4ffff4fffffffefff7ffffff6f6ffabg17/cffdffefeg1",
  "5/4f6g27/ef66ffeffcffffffff5ffff5ffeg18/cfeff7g81/efffebfff7g20/6be6fag18/dfffff5fffff",
  "effaffffffffdfffdg25/7ffffffffeg60/cff77fffffbfffff7fffffffdg27/bg10/bffefff7g31/dg13/",
  "c5fdeg10/dg41/6fffffdfffbffffdf77fff3e6feg48/dffffd6fffff4fffeg25/57f7ffffffffcfffeddf",
  "ffdf77fffffefff7fffffffffcfefdg136/efffff3ffff7g11/dffffeg25/efffefffffff4effedcfeff5b",
  "bbffffbbff7ffffffcbaffcf9g33/dfffffdff7g47/effffffffeg516/eaffffefefff9fbfffffffffbf3f",
  "dg35/dfffffffcf6fffffafffffbfeffffffffbafff9bffdg133/"]

/-- Packed bitset 49 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask49 : Nat := sunMask% [
  "f7ffffff7ff7g44/7g17/7ffff7fffffffff7fffffff7fffff77g399/7g46/bg11/bg159/bffbfffffbffb",
  "ffffffff3g33/dfdffdff7g11/3g164/bfffffffffbfbg58/7ffffffffbffbffbfffffff73ffbfbg34/7ff",
  "fffdg29/7fffffffffdg18/7fffffbffffffdg269/7f7fffffffff7g11/7g31/bbg14/7fffffffbg41/7ff",
  "bg12/df7fffff7g14/bg18/9fffffffffd7g21/dg21/7ffffbffffbbfffff7fffffdfffff7f7g21/577fff",
  "ffffff97fffbfffff7g11/7ffffffff7ffbbg41/5f7fffff7dg29/dff7g10/7g21/dffff7g33/7fffff7g4",
  "6/bg25/bfffbg30/bg11/9fffdg73/9g24/57g35/bg11/bg46/dg23/57ffffffdg47/dg10/7g57/dfffff7",
  "fffff5g29/dg11/dfffffffffdg12/7fffffffffdfffdffdg144/7g14/bg50/7fbfffffbbff7fffffffbbf",
  "fff9g42/7g29/7g126/bg22/bg394/bffffff7fff9g11/bf7fffff7g41/7fffbg23/99g136/"]

/-- Packed bitset 50 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask50 : Nat := sunMask% [
  "f7fffffffff7g35/7g31/7fffffffff7fffffff7fffff7g17/dfdg20/7g29/dffdffffffff7ffdg26/dg26",
  "9/7g19/3g44/bg11/bfffffbffffffff3g144/9g10/bbg10/bg30/ddffffffff7fbfffffffff3g17/7g145",
  "/bg70/7fffffbffbffbffbffffff773ffbfbg28/bfffff7ffffdg30/7g10/dg11/7fffff7fffffbffffff7",
  "g449/bffbg51/7fffffffff99fffff7ffffddg29/577fffffffff97fffffffff5g11/7ffffffff7g24/dg2",
  "0/5f7g27/df7dg19/5g26/7g86/bg17/7ffffff7bfffbg22/df7g19/3g27/7f7g66/9dfff7ffffffbg12/d",
  "g27/bdfffffbfffffbffff7g31/dg14/5fdg11/dg31/dfffffffffdffdffffffffdffff7g57/dffffd7fff",
  "ff5g29/57fdffffffffdffdfdffffdff7fffffffff7g13/dffdg139/7ffff7g11/dffbg20/5ffffff7ffff",
  "fffbfff5ffffdfffff5fbbffffbbff7ffffffdffffdf9g42/7g77/7g18/dg22/bg30/dffbffbff9ff9ffff",
  "ffdfffffffffbg18/bg301/7fffffff7fffffffbff37g29/7g30/7fffffbg11/3fdg15/7g29/7fffffbfff",
  "ffbg10/bbffff9ffdg133/"]

/-- Packed bitset 51 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask51 : Nat := sunMask% [
  "f737fbf56ff3ffffffffbff9g32/24cffffffffefffbfff7f5f5bfddfeffebfffffff7f4fff73fdfffaffd",
  "g126/5f75df6f6fffeffccfffffff6f6fdg25/4fe4ff5fffdfffffffcfefcfffffffff6fffffffff7f7dff",
  "ff7fdfffefff4fefcg14/efefcffeffaffafeg26/32fcfff39dff7fffbfffffffffddg14/764fffb3ffbff",
  "fffff4efcf737ff32bfff3ffffffffbfff273g27/27ffef2f7fffbffffbff7ff7f7bffbff7fe7ffffffef3",
  "fff3bg18/7ff7f76ffffffffcfffffdffeg35/6ffffffffdg11/5ff6ff7fffffff7fffff7fff7fffffcfff",
  "ffffdb9df11ffffbbfbffffefff6f2g27/03f0ffffecff2fffffef6g10/a2fffffffff4f74g14/4fffdg12",
  "1/7333fbdbfffffbfafeffeffcefbfeg25/cbaacf6f2affffffff5f77fdffffffff2ffbffffff5b37ff73f",
  "ffbffffffcfefccffffffcfffffbff9ff9fbfff0fbg27/0fb2ffff3cff2fffff5f7g35/bfff4g131/456ff",
  "ffbffeeffffff676fcg25/47efcf5fffdfffffffdfffdfffffffff6fe7g23/c55efcf5ffbg14/cfeeffdg3",
  "7/eaffffffff4fe6g10/efffffffff6ff6ffdg11/5fffefffffffcf7g15/cf7fcg25/cfffefcf6cdf8ffff",
  "fcfefcdg21/cg14/efffccd7f5ff89effb8affff8ffef8076g27/8fefffff6aff9ffff94ffff4fff1f1fee",
  "fffffffff4f6fff9ffff9ffffffeceffcffffff0feffffffffdfffef80f2g27/2f22ff0ff8ff3fffff5ff7",
  "f5ffbffdg15/4ff1f7fffffefff6ffffe73f7f3ffffffebfaeefffffag39/affffffeafff6eg19/6be6g13",
  "/bfffffffbfbfbfdffffeefaffffffffdg38/efffffffbcg12/ag13/efffffffbffffffccfffdff39df9f7",
  "ffffffbff9fbfffdfffcg25/efbcfffff8ff9fffffff7ffffff9dfff7g15/dfffdfffffffcfffcfd575fdg",
  "48/df64g16/77fff7f5fdffefeg13/d57ffffffffcd5effcg12/cefeefcfffffd7g28/c7f5ffeffeffceff",
  "efdffeeffffdfffeg10/cfffffd5g10/dg125/5ffff93b7ff3g11/9feffeg25/abffefff6fff0efff84f6f",
  "f5f9fffffb7ff3ffffffcbeffffbfff1ffeff8g13/77ff7cfffccdffffff77g29/efcfcg11/cfffe7ffffd",
  "dffffe7ffffffe7ffffd5ffd5ffffffe7efe6g120/7f37fffb7ff3bbffffefeeff2f2g33/6f6eff2fffeag",
  "13/bbff7ffffff73f7ff777ff7ffaffeeeffeg121/dffff9ffffff8ffffcaffffeg30/dfffffcfffff8fff",
  "ffcfffeg11/ebffffffcfffffbffffbffffffdfffec7b7fffabeffb9ffffdafeffa2f6feg31/4fffdfffff",
  "ffcf6ff4fffffbff6fe3fffffffbefff5b7fd9ffeffe5fffd5g120/"]

/-- Packed bitset 52 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask52 : Nat := sunMask% [
  "f7f7ffff6ff7g11/dg32/64cffffffffefffffff7fdf7ffdffeffeffffffff7f7fff77fdg266/efeg10/bg",
  "28/3bfffff39fff7g29/776fffb7g16/3ffff2ffffbffffffffbfff2f3g27/efffefefffffbffffbffffff",
  "ffbffbffffefffffffff3fffbbg139/9ff9fffffbffbffffffff7g29/cff8fffffdff7g29/4ff4g143/3ff",
  "dffffffbfbfeffeffcg51/7fdffffffffbffbffffff5f37fff7g22/dfffffbffbff9fffffdg29/5ff2ffff",
  "feff3fffff7g173/45effffbfffeffffff6fefcg31/5fffdfffffffdfffdg11/e7g30/dffbg14/cffeffdg",
  "37/eaffffffff4fe6g20/6ff6ffdg23/cf7g15/cf7fcg37/8fffffcfefcdg21/cg20/dffdff8deffbcefff",
  "f8ffffacg29/cfeffffffaff9ffffbcffffefff9fbfeg10/efefff9g23/cfeffffffffdffffff4f6g27/ef",
  "eeff4ffcff7fffff5ff7f5g21/cffff7g30/eg47/effffffeeg24/efeeg21/bfbfffdffffeffaffffffffd",
  "g38/effffffffcg12/bg38/dfff7g11/bfffffffdg27/bg17/7g31/dg13/d5f5g52/64g16/77fffff7g20/",
  "d57g27/dfffffcfffffdg29/c7f5ffffffffcfffefdffffffffdfffeg17/dg136/dfffff3ffff7g11/dfff",
  "feg25/efffefff6fff4efffccf6ff5f9fffffbfff7ffffffcbeffffbg23/77ff7effffcffffffff7g31/df",
  "cg11/cfffefffffddffffe7fffffff7fffff5ffdg141/7ffbffffffefeeff2f2g33/6f7eff2fffeeg13/bb",
  "ff7ffffff73f7g152/effffcag41/efffffafffffffffeg12/bg31/bffffefeffb9ffffdffffffbf7g33/e",
  "fffdfffffffcf6ff4fffffbffffebfffffffbefffdbffdg133/"]

/-- Packed bitset 53 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask53 : Nat := sunMask% [
  "fff7fff5eg11/bg35/24fffffffffefffffff7fff5fffffeg11/7f5fff7ffffffag129/dff5ff6fffffeff",
  "cg10/6g27/4fe4ff7g11/cfeg21/7f7dg10/efffffeg16/efeg40/2fffff3dfff7g29/766fffb7g10/dfff",
  "ff3ffff2bg12/bfffff3g27/6fffffff7fffbg19/7g11/3fff3bg23/7eg17/eg35/eg23/6g10/7g23/df9f",
  "f51fffffbfbg10/3g27/5ff5fffffdff7fffffff7g21/5f75g141/7f7g11/effffeg39/6f6eg11/7g10/6f",
  "ffffffff7f77ff7g13/efffffffffcg11/dfbg33/4fbfffff3fff7fffff5f7g35/bg135/55fffffbg11/77",
  "g27/5fffff5g11/dg13/7g28/dffffdffbg17/eg50/4ff6g20/6ff6ffdg23/dg59/dg32/dg20/d7f5ff89f",
  "fffcffffffffefff7g28/cfffffff7aff9fffff4ffffffff7g14/4f7fff9g12/dg10/0feg12/effff2g33/",
  "0ffeffffffff5ff7g23/4ff3f7fffffeg10/7f7g59/eg32/efeeg23/bg68/dg50/bff9ffffffffbff9g35/",
  "efbefffffaff9g14/bffff7g15/dg17/d7f5g50/df6g17/77fffff5ffffeg15/d77g11/eg15/cefeffffff",
  "fff7g28/dff5ffeffeffffffffdffefffffdfffeg10/cfffffd5g136/dfffff7g18/eg36/7fff5effffef6",
  "ffffdffffff7fffffffffcfeg28/7ffffdfffffdffffff7g34/dg11/dg24/7ffffd7g139/7fffbffffbbff",
  "ffffeeffffeg33/6f6eff3g18/bg10/73f7ff777fffffeg489/"]

/-- Packed bitset 54 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask54 : Nat := sunMask% [
  "f7fffff76g47/64fffffffffefffffff7fff7fffffeg11/7f7fff77g268/efeg39/3bfffff39fff7g29/77",
  "6fffb7g16/3ffff2g13/bfffff3g27/efffffafffffbg29/ef3ffffbg23/76g53/6g34/7g25/9ff9fffffb",
  "ffbffffffff7g29/cffcfffffcff7fffffeg23/4ff4g141/bfbfffffffffbfaffffefffffbg59/eg10/bbg",
  "27/dg11/9fffff9g29/5g11/3fffff5g173/55fffffbg10/7g29/57ffff5g11/dg47/dffbg14/cffeffdg4",
  "7/4ff6g20/6ff6ffdg23/cf7g15/df7g33/cf7eff9g32/eg20/dffdff8dffffcffffffffeff9g29/cfffff",
  "fffaff9fffffcg23/cfffff9g23/8feg15/1f2g27/6f26ff0ffeff3fffffdff7g23/4ffbf7g16/7f7g11/e",
  "g47/eg11/7g20/6fe6g21/bfbffffffffeefaffffffffdg38/effffffffcg12/ag40/9g47/efbg17/7g27/",
  "dg17/d5f5g52/67g16/77g26/d57g27/dg11/dg29/dff5ffffffffdeffffdffefffffffffeg10/cffffffd",
  "g136/dfffff7f7g45/ebffffff7fff5effffef6ffff9fffffbg11/beffffbg23/7ffffcg47/cg11/cg24/7",
  "ffffd5g139/7ffff7fffffffffefeeffbfeg33/6f6fff3g18/bg10/73f7g152/efffffag41/efffffbg35/",
  "bg29/9fffffbfffffbf7g45/df7g22/bfffffbg136/"]

/-- Packed bitset 55 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask55 : Nat := sunMask% [
  "fff7fff5eff3ffffffffbff9g32/24cffffffffefffbfff7fdf5bfdffeffebfffffff7f5fff7ffdfffaffd",
  "g259/efeg40/2fffff39fff7g29/766fffb7g10/ceffff3ffff2ffff3ffffffffbfffbf3g27/2fffefef7f",
  "ffbffffbfffff7ffbffbff7fe7ffffffff3fff3bg24/effffffffdffffffffeg35/effffffffdg11/dff7f",
  "f7fffffff7fffff7fffffffffdfffffffff9df57fffffbfbffffefffff2g27/4ff0ffffedff7fffffefeg1",
  "0/ag10/4f74g18/dg124/7fffffffffbffffffeffdg30/cfafcg13/5ff7fdffffffff2ffbffffff5f37ff7",
  "3g12/efcfffffffcfffffbfffff9fffffdg29/0ff6fffffeff3fffff7g173/55fffffbg12/7fdg25/5fffd",
  "f5fffdfffffffdfffdfffffffff7ff7g25/dffdffffbg14/dffeffdg47/4ff6g20/6ff6ffdg15/efffffff",
  "dg17/dfffdg25/dg11/9g32/dg18/dff7f5fffdfffb8fffff8ffff99f7g27/8fffffff7aff9ffff94ffff5",
  "fff1g14/4f7fff9g12/dg10/0feg12/eff9f2g33/0ffeffffffff5fffffffbg18/cff3f7fffffeg10/7f7f",
  "fffffffeffeg47/effffffeg25/efeeg23/bg20/dg46/bdg50/9df9ffffffffbff9fbfffdfffcg25/efbcf",
  "ffff8g22/7g31/cff5f5g50/df6g22/7f5fdg18/d57ffffffffdg18/cefeffffffffdg29/dff5ffffffffd",
  "effefdffeeffffdfffeg10/cfffffd5g142/3ffff3g11/9ffffeg33/7fff1ffff9cfeff5f9fffffb7ff3ff",
  "ffffcbeffffbffffffeffdg13/7fff7effffddg39/cfcg11/cfffe7g10/e7fffffff7ffffd7ffdg145/bbf",
  "fffffeeffbf2g33/6f7eff3fffeg14/bbfffffffff77f7g10/affffeffeg133/affffdag41/efffffbffff",
  "fffffeg12/bffffffeg21/efffffffefefffdffffdffffffff6feg31/6fffdfffffffcfeff5g10/e7fffff",
  "fffefff7g137/"]

/-- Packed bitset 56 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask56 : Nat := sunMask% [
  "f76fffff6g11/6f7fffffffffeccg10/cg10/664ffffffff6ffffff77dff6ff4ffeffeffffffff7f7fff77",
  "f5g374/3ff7f2g13/bfff2f3g11/bfeg13/efffef6fff7fbbffffffff7f3fbf6fffffefffffff6f3fffbbg",
  "136/eff9ff9fffffbffbfffff37f3fffffefff7f5ff57f3ff6ffffffffeffadf4ffcff6fff7fffff7f5ff5",
  "5f6g11/4ff4g142/ebffcffffffbfaffffefffcfbfefffffffffefcfdfeg30/eefffaaffffafffffffffdf",
  "aeg23/16fdfffffbff9ff3fffffdffffffff6ff5ff0cffffdffffffff5ff2fffffc5fffff7f7fff6fffffe",
  "fffffeg157/4feg15/2fefcf5ff75f7fe66f1fe4ffffffff4fef4f1ffd5fffffffdfffdf5ff6df6fefeg49",
  "/6ff6ffdffffffff7ff7faf6fffeeg16/ba7fffffff4fe6ff5fbf7fffafffffffff6ff6ffdfff7g15/21ef",
  "df7g15/df6fcfff6eefdf644fdff5g16/3f7f9fffffdfef4g22/cg20/dffdff8defffceffffafffffcfefc",
  "fcfeecf9ffacg13/cfefeffffaff9fffffcfffef9fe8dffeffefffffffefefff9fffdg13/cfedffcfeg15/",
  "4f6fff6f64ff5g17/6f66ff4ffcff6fffff5ff7ffdfefffeg14/4ffff7g15/e3f76g10/effffff7f7fef6f",
  "fff77f7fe66g22/e7fefff6ffff77g19/6be6g20/dbffffdfffffaafaffffffff9fffdffffefffffeffbff",
  "efffffffffbfffffffaffffffffcfffdffffffffag16/9g19/3f6fff7g11/3f7fffff5fff7f7fffff6fffb",
  "g11/bg17/7g31/dg13/c5ed6fd57ffffffdfffff77fffffffef677g21/66fffffdfff3ffffff777g25/d57",
  "g27/dfffffefffffdffffffffeeg19/cff7ffffffffcfffefdg11/eeg13/cfffdg136/efff7f3g13/3f7ff",
  "f2f6fffef7fffffffffafffffffff6fff6fcf7f7f4eff6fcf6fff99afeffaafffffffffcbafff99g23/77f",
  "ffdg13/7g11/efefdfeg11/7f5fcg11/cfef6fdfffcfefffeffffffff7fffff5ff5g493/ea7f7fef6fff9f",
  "ffffaf6f7fbf7f5fef6fffdfffffbg17/efff5fffffffcf6fff9fef6fefefefffffffffefff99ff5g133/"]

/-- Packed bitset 57 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask57 : Nat := sunMask% [
  "f77fffff7g13/7g33/7f7g15/77fff7ff7g14/7fffff77g379/7f7g17/7g57/7g13/7g146/9ffbfffffbff",
  "bffffff7f3fffffffff7g22/bdfdffdff7fff7fffffff5ff55g16/7g143/bfffffffffbfbg64/bbffffbg1",
  "1/bg24/b7g10/bff7fffffdffffffff7g20/7ffbffffffdfffff7f7fff7g169/5g17/3fffdf7ff7dg25/9f",
  "ffdfffffffdfffdf5fffdg55/7g14/7g28/bbffffffff7ff7ff7fbfffffbfffffffff7ff7g22/75ffdf7g1",
  "5/df7fffff7g29/bfffdfffffdfffdg22/dg20/dfffff9g17/dg29/dg11/dfffffdfffffbg23/bg17/dffd",
  "ffdg17/5f7fffff75g22/77fffffdff7fffffdfffffdg20/dffff7g37/7f7g45/7ffff77g19/7ff7g20/df",
  "ffffdfffffbffbffffffff9fffdg73/9g21/7fff7g13/7g11/7fffffffffbg11/bg63/d5fd7fd57ffffffd",
  "ffffff7g33/77fffffffff3ffffff77g56/dg11/dg29/dff7ffffffffdfffffdg26/dfffdg140/7g17/7ff",
  "f3fffffff7g23/7g11/7fff7ffff9bffffbbg10/bbffff9g24/7g17/7g29/7g19/7fffffdg23/5g494/b7f",
  "ffff7fff9g11/bf7fffff7g39/df7fff9g23/99g136/"]

/-- Packed bitset 58 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask58 : Nat := sunMask% [
  "f77fffff6g23/efeg21/66effffffffeffffff77fff7fffffeffeffffffff7f7fff77g376/3ffff2g13/bf",
  "ffff3g27/efffefffffffbbg20/efffffff6f3ffffbg139/bffbfffffbffbfffffbff3fffffeg23/effaff",
  "fffeff6g29/6ff6g293/6ff7ffeg14/7ff2fffffeffffffff7g173/6feg15/7g11/7feeg14/6fefeg27/ef",
  "eg49/effeg11/7ff7g35/6ff6g20/6ff6g22/33ffff7g17/6fefff6eefff66g22/7fffbfffffffeg24/eg1",
  "46/efeg15/7f6fff6f66ff7g17/6f66ffeffeff7ffffffff7g23/6ffff7g30/eg17/7ff7fe6g23/effffff",
  "effff7g20/6fe6g21/bg10/eefag17/efffffeg15/bfffffffeffffffffeg12/ag36/3fffff7g23/7g23/b",
  "g17/7g46/7g30/67g22/66g16/77g27/77g33/eg14/eg23/7ffffffffefffeg14/eg160/7g25/eg21/efff",
  "efffffff6effffef6ffffbfffffbeg10/beffffbg24/7g17/7g45/efeg13/effffffff7fffff7g498/7fff",
  "ffffffbfffffbfffffbf7fffff7g41/7g28/bg136/"]

/-- Packed bitset 59 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask59 : Nat := sunMask% [
  "f77fffff6g23/eeg22/66eg15/77fff7fffffeg11/7f7fff77g376/3ffff6g19/3g11/bg15/eg12/bg28/6",
  "f3ffffbg139/bffbfffffbffbffffffff3fffffeffffffff7g14/effaffeffeff6g14/7ff6g11/6ff6g275",
  "/bg17/6g20/7ffafffffeffffffff7g173/6g17/3g14/6g14/6fffefbg23/6fffeg64/7ffffag33/6fe6g1",
  "0/bfffffffff6ff6g22/33ffff7g17/6fefff6eefff76g34/eg24/eg146/efeg15/7f6fff6f66g20/6f66f",
  "feffeff6ffffffff7g23/effff7g16/7f7g11/effffffff7fefeg10/7g23/effefffeffff7g20/6fe7g32/",
  "affaffffffffbffffffffefffffeg23/eg38/bg25/7g47/bg64/7fffff77g21/ef67g22/66fffffffff3ff",
  "ffff77g62/eg14/eeg22/7ffffffffefffeg13/eeg186/eg25/effffffffeffefff6ffffbfffffbbg10/ba",
  "ffffbg24/7g29/eg35/eg13/eg512/b7fffffffffbg11/bf7fffff7g41/7g27/bbg136/"]

/-- Packed bitset 60 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask60 : Nat := sunMask% [
  "f7ffffff6g23/efeg21/66cffffffffeffffff77fff7ffdffeffeffffffff7fffff77fdg379/6g17/6f3g2",
  "7/efffef6g27/efffffffff3g144/9ff9fffffbffbffffffff3fffffeg23/effadf4ffdff6g29/4ff4g143",
  "/bffdffffffbfbffffefffefbfeg51/bbffffbfffffffffdfbg27/dfffffbffbffffffffdffffffff7g20/",
  "5ff3g14/7g173/4feg15/6fefcf7ff7g26/5ffddfffffffdfffdg11/eg49/efffffdffffffff7g29/bffff",
  "ffff4fe6g20/6ff6ffdg23/df7g15/df6fffff6eeg31/9fffffdfefcg22/cg20/dfffff8defffceffffeff",
  "fffcfffffefeg21/cfefffffffff9fffffcg12/eg10/efefff9g17/dffdffcfeg15/4f6fffff64g20/ef66",
  "ff6ffcff6fffff5ff7g23/cffff7g16/bg31/7g29/effffffeffff7g20/6be6g21/bffffdfffffebfaffff",
  "ffffdfffdffffeg21/bfffffffeg21/bg42/7g19/dfff7g23/bg17/7g31/dg13/d5fdg52/66fffffdfffbf",
  "fffff77g56/dfffffefffffdffffffffeg20/dff7ffffffffcfffefdg12/eg13/cfffdg142/3g21/efffeg",
  "21/efffefff7fff4effefcf6ffff9fffffbg11/beffff9g24/7g17/7g31/dg15/efefffffdfffffeg17/dg",
  "494/bg10/9g11/bf7fdfff7g31/dfffffffdf7g27/99ffdg133/"]

/-- Packed bitset 61 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask61 : Nat := sunMask% [
  "fff4fff76ff3ffffffff7ff9g31/364cfff7ff5faf8f9f766f5f27feffeffe3fffffff3fcf9f3f1dfffe8f",
  "9g259/674ffff6fffffa2g27/3afffff31fff1f1g10/2affff3g10/764fff973fffffffff4e6ff7fffdf2d",
  "fff9g10/ec252g27/232fcf2f2ffea9ffe8f5ffdd3fffeafb7febffffffff2ffe39ffffffefc867eg123/c",
  "ef9cf17ffff26b2ffffefef17b3dg25/03e0cf4fe5df03f0efe7efeffffffffabfefffffff43a4ff77f7ff",
  "ffffff4fa2g122/cff3cffffffff333fe4fefedg30/8babcg13/5f77fd3fabfaff3febffffff5f37ff33f7",
  "ffffffffcfafff4ff0ff45ffff0ff2ff1ffff945fag26/0ff0fffff4f421f0ff67fff6f7f2f6fffffbffff",
  "ff43f5g11/8f94ff6g128/456ffdf332fe4fffef6f6fcg31/5ff5d5fff8ffddfeceffffffff7fe7g21/8cf",
  "43a2ff5ffbdf4f6fffff36ff4f6fefdfbbdg33/22ffffffff4f66ff7f2fffffbfffffffff6ff6ffdfbbdff",
  "faaef5ffeffffffff4g13/affccff6cg25/2ff6efffffff8ff8f8efeee6g10/e7fffffffffcf8g12/6ff2f",
  "f57f5fffdeff906ffff0ffff8446g27/076fffff62f615f3fd45f7f43f73fffffff7ffffff4f64fa9ff9ff",
  "ffffffeceaffcbfcff0feffff33fffffffff0f2g27/032cff0ffcg14/bfaffffb3g11/2cff1f3dffffecff",
  "63feffeffecfffeff57ff7f5ffffecg36/7fffd4eff7ecffffff77e6e6fffff7ffffffefeefdffffdffffe",
  "ceffeeff51faff55ffffebbaffffffff55fbg26/633fffff76fff3f2ff45g11/bg11/736ffffbbffffbfff",
  "41b2fff6f9cff77fffff33ffff3feff6b3cg27/bdffff71dff2f1eff77ffff677effe7g16/7f5dffffdfff",
  "2b3ffc5fcefffffffcf75fefffffff5f7g26/dff4ffcff4fffdfcfffffffff766eeffffefffffffef6ffdd",
  "575fffffcfcd5f7g14/0ff2ff0fffff0cf2cg25/0ff0ffffffff0ff0ef5df7df3ffbfffeffefffffff4ff4",
  "ff1df1ffffffff4ffaff5ff1ffcfefff1f33f78f2fe8bfbbg34/3ff71ff1f9ffffffff66f6ff3ff7ffffff",
  "ff3ff8ffffffffb9f94faeff4fffef3ffff7ffffffff3ffdfcffeg33/2ffc0cffeccd6ff5bbbffffb3ff7f",
  "fffffcbaffcf93fffffafecc8ffffe6ffefff6ff5e77ff4dffffdf77g29/efefcfefd4ffffffc56fcfffff",
  "eeff7fe7fffffff7fffff57fdfffefceffffffd7f1dff7fff577f7f71ffff917b3dg26/7f5df3fb1d513f1",
  "f9dfffddffffffffbff3ffffffdbbdfd33b3g14/7ff6efff7ff3223ff62f6fef272ag32/6f76f72bf2eag1",
  "3/bbff7fffffff3f7fbffffffffafeee2fag122/7fffcf7fffff22fff52g35/33ffff6fffd720ffff65ffe",
  "g12/3ffffff6ffffdg10/cfe0ffffeeffffef6ff39f7ffdffffff8c2fcg31/afffd6ffffffcd6ff4ff2fea",
  "ff3fe3ffffffefaffe9fffdfffafcaffbg123/"]

/-- Packed bitset 62 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask62 : Nat := sunMask% [
  "fff6ffff6ff7ffffffff7ffdg31/77g10/efefff766fdf6fffffeg11/7fefff7f7dfffeffdg259/efeg10/",
  "bag27/bbfffffbbfffbfbg11/effffbg12/efff9fbg18/df6ffffdg10/ecff3g31/dfefaffefffff9ffffd",
  "dffffeaff7febffffffff2fff7fffffffefecg127/efbdff7fffff7bbffffefffffbbg30/dfffeffff3fbf",
  "ff7g11/abg10/3aeg263/3fff7ffffbfffff7ffffdeffbg26/3ff3fffffffcabfbff77fff6f7fff6fffffb",
  "ffffff63g15/dg132/45effdfff6ff6fffff6fefcg31/dffffdfffeffffffdg11/eg23/eg13/5f7ffffff6",
  "ff6f6feg39/eeffffffff6f66g20/6ff6ffffffdg33/effefff6g38/bffbffffefeeg10/eg10/eg21/7fff",
  "fffeff906ffff6ffffccfeg27/177fffffeffe97ffff67fff4g11/7ffffffcf6fff9g20/effefffffff7ff",
  "fffffff4f6g27/df7fffeffeg22/7g11/6eff7f7fffffeeg30/eeg41/eefffeeg17/7ffffffefeg22/bfaf",
  "f55ffffebbag11/bg26/737g10/3f2g15/bg19/bg17/bdfff7ffffff3ffff7ffffff3dg27/bffffffbfff2",
  "f3fff77g10/e7g18/7dg14/5feefffffffff77g41/7ffcffeg16/e6eeg14/7g12/efcg18/5ff7ff6fffff4",
  "ff6g26/5ff7ffffffff4ff6ffffffdffffffffeffeg10/efffdf7g138/ef3ffff7g11/dffffeg33/affc0f",
  "ffedefeff5fbbffffbbff7ffffffcbaffff9ffffffeg21/ef7ff7ffffffff7g33/efeffeffffffff6fffff",
  "fffeff7ff7g14/7fffffeffeg129/6g14/6f6fff2f2bg32/effeff3bg29/bg12/effeg138/32fff77g36/3",
  "g10/32ffff77ffeg12/3g22/eg15/6ff3fffffdffffffff2fcg36/effffffff6ff4ffaffaff3feffffffff",
  "fafffffffdfffefeeg126/"]

/-- Packed bitset 63 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask63 : Nat := sunMask% [
  "fff7fff7eff3g11/9g32/66dfff7ffffefefbfff7f5f3fffffefffbfffffff3fefff3ffdfffeffdg259/6f",
  "effffefffffa3g27/3afffff3bfff7f7g27/766fffb7g10/4e6ffffffff2ffffbg10/efaf3g27/23ffefaf",
  "3fffbffffbg11/bffffefffffffff3fff3bfffffffffag129/bdff7fffff7fbffffefffffb3g27/3f2efff",
  "effffff7ffffffeffffffffaffeffffffff7b6g16/e6g126/dffffffff7fffeffefedg32/afcg13/5ffffd",
  "ffffffff3ffbffffff5f3fff77g12/affffff7ffcfffff2fffff9g35/0ff6fffffeff27f6ff7ffff6f7fff",
  "7fffffbffffff47g15/9fff6g128/67effffbfafeffffffef6feg31/7g25/7feg26/3a2fffffbg14/dfeff",
  "fdffbg44/4ff6g20/6ff6ffdg14/effffffff5g17/dfffdg25/3g11/9g10/7g11/7g31/7f7fffdeffb06ff",
  "ff8ffff8cf6g27/076fffff6fff9ff7fd4ffff4fff3g14/cf66ff9g12/ceaffffffff0ffffff3g10/8f2g3",
  "3/0g19/bfffff7g11/6fff1f3fffffeffff7g16/7ffff5ffffecg40/dffff7eeg24/efeeg23/bg20/dffbg",
  "44/dg44/bfffffbfff7fffffffbffffbfeffff7eg27/bffffffbfff7g17/e7g16/7g11/7f7fff5g52/dg26",
  "/7g20/d57ffffffffcg18/0ffaff8fffffdff3g26/0ff3ffffffff0ff6efdg12/eg10/4ff6ff1dg13/bg12",
  "8/3ffff7g11/dffffeg33/6fff0fffeccffff5ffffffff7ff7ffffffcfeg11/effcfffffff7fffffffff7e",
  "7fff4dg39/efcg11/cfffeg11/e7fffffff7fffff5ffdffffffeg138/27ffffffefffaf2bg32/6f7eff2ff",
  "6eg15/bg10/7f7g10/affff6fag126/df7fffff22fffdag35/73ffff6fffdf26ffff7fffeg12/bffffffeg",
  "18/4g10/efeffbdffffdffffffef2fcg31/efffdfffffffcffff4ffbffbff3fe3ffffffffafffdfffdfffa",
  "ffeffbg123/"]

/-- Packed bitset 64 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask64 : Nat := sunMask% [
  "fff5ffff6ff7g11/dg32/64cffffffffefeffff77fdf7fffffeffeffffffff7fefff7ffdfffeffdg259/ef",
  "eg10/bg28/bbfffffb9fffbg31/cfffbg22/6g15/ef6f3g27/efffefef3ffffffffbg11/bffffeffffffff",
  "f3g141/eef9df9fffffbfbbffffefff3fbg27/cbf8ffffedff63f6g15/abfffffffff47f4g140/dff3cfff",
  "fffffbbbffffefedg30/cbabcg13/5f77fdffbbfbffbffbffffff5f37fff3g16/cff1ffcfffffbffbff9ff",
  "ff9cg29/4ff3fffffdff2ff5ff7ffff6fffff7fffffbg23/dg132/45effdffbeffffffff6fefcg31/5ffdd",
  "fffffffdfffdg11/e7g48/cfffffdg37/eaffffffff4fe6g20/6ff6ffdg23/4g17/cg41/8ffeffefefe7g2",
  "1/cg20/d7ffffffeff98effff8ffff8cfeg27/476fffff6fff9fffff4ffff4g11/7ffffff6f6fff9g17/cf",
  "fdffcfeg15/4f6g27/cfecff4ffcg35/cffff7fffffefffffffffefffeg17/eeg46/eeg24/efeeg21/bfbf",
  "ffdffffeffaffffffffdg29/73fffffffefffff6g15/bg37/9cff77fffffbbffffbfefffffdg27/bdfffff",
  "9fffbffffff7g10/eg17/7ffdg13/d5fdeg10/dg41/4g11/cfffffffff7f7g31/cg18/dfffffcfffffdg29",
  "/cff5ffffffffcffcefdg12/eg13/cfffdg136/cfffff3ffff7g11/dffffeg33/6fff0effedcf6ff5fbfff",
  "ffbfff7ffffffcbeffff9ffffffeffcg18/effffdffffffff7g33/efefffffffffcfefeg11/e7fffffff7f",
  "ffff5ffdfffeffeg130/eg15/efef2f2g33/6f7eff2bf6eeg14/bff7fffffffbg12/effeg130/efffffffe",
  "fffffag41/6fffff2fffff7fffeg12/bg30/eeffffefeffb9ffffdffffffaf2fcg31/efffdfffffffcf6ff",
  "4ffbffbffbfe3ffffffffafffdfffdfffeffeg126/"]

/-- Packed bitset 65 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask65 : Nat := sunMask% [
  "fff6ffff6ff3g11/9g31/b6fffff7ff5fafaf9fff6f5fbfffffefffbfffffffbfefffbf3dfffeff9g259/e",
  "7effffefffffag28/bafffff33fffbf3g16/3g11/eefffb73fffffffffee6ffffffdf6dfffdg10/effd3g2",
  "7/ebafcfefaffee9ffe8ffffddfffffbfb7febffffffff2fff79ffffffefe8ffeg124/efbcfffffffffbbf",
  "fffefffffbbdg28/eefffeffffbfbefffffeffffffffabfeffffffffbaeg16/eeg126/cfffffffff3fffcf",
  "eg35/afcg13/5g13/3fefffffff5f3g17/affffff6ffefffffbfffffbffff9g30/2ff6fffff6fcabfeff6f",
  "fff6fff7f7g12/6bf7g13/9fff6g128/efeffffbbeg10/efeg40/bfffffeeeg10/eg22/beffbb3g10/7fff",
  "ff7fffdfefeg49/4ff6g20/6ff6g17/effffffff4g47/2ff6efffffff9ffbf9effee7g10/e7fffffffffeg",
  "28/eff90fffff8ffff8cf6g27/0f6fffff6ff61ffffd4ffff4g18/cf6fff9g13/effffbffff0ffffffbbff",
  "fffffff8f2g27/abafff0g25/7g11/2fff1f3fffffeg17/effdfffff5g42/7ffff4fff7eefffffffff7f7f",
  "ffff7ffffffefefffffffdfffffeeffeefffffbg23/bg26/7f3g12/3ffdg32/bg10/bbfffeffffff7g16/e",
  "bg29/bfffff7ffffbg18/7g28/abffffdfeefffffffcf7g10/df7g26/dff7fffffffffdg13/7ffffffefff",
  "ffffff6g14/cg18/0ffaff8fffff8cf2cg25/0ff2ffffffff0ff2ffdfffdffffffffeffefffffff5ff6ff5",
  "dg22/dfffff7f7fffdffffdg38/7ff75ffffdg11/7ff7ff7ffffffff7g14/dg10/ef3ffff7g16/eg33/eff",
  "e0fffefcffff7g11/7ffffffcfeg11/efeefffffffeg10/ef7ff5dffffdff7g29/efffefeff4ffffffeg13",
  "/7ff7g13/dffffffeffefffffffff3dffffff5g11/bbfb3g29/7ffbfbbfdfbf3f9dfffdfffffffffbff3ff",
  "ffffdbbfff3bb3g22/7ff73f3ff7bfefffaf2ag32/6f76f73ff3g29/7g10/affefefag134/2afff7bg35/b",
  "bffff6ffff72fffff7fffeg12/3ffffff6g15/eg15/effbff7ffdffffffff2fcg36/6g11/4ffbffbff3fef",
  "ffffffffafffffffdfffafeaffbg123/"]

/-- Packed bitset 66 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask66 : Nat := sunMask% [
  "6f46562fe2321f57512f6a32ffde988fca9g13/1f5351ffffff1fff10ffca984ff6d4fff6770f42301f421",
  "84ffa100f529f1ff6303f73b3ff5f5f1f9f3f1f1f5f1f3f3f9f1f1f9f9f9f1f1fffffffff3f7f3f1fbf1f3",
  "f3f3f9f9f5f5fff5f7fff7f5f5f5fffffff5fff1fff1f1fffffff3f3fbf3f13913fb333ff1771ff3bb19f1",
  "3119f9b9g13/3f73339ff31f1f135fff9f997ffff73fb7331ff3511f1b1f5ff3111f171f1ff7313f3333af",
  "128f0f82af6f06cf8f0aag13/1f13ffffffff9f539f8faa8f5f47cf0f438f4ff6cf2faaaf0f028f0ff28f4",
  "ff2ff3f22af5ffeef2f22af2f03004ff620ff06410f0ff8ff12f28f8a8f1f13ffffffff9ffb990f260ffff",
  "fff0f0f006ff6f62faf260f02201f175b4ff2040f028f1ff6216f667eff4240ffca68ffcf40ff4a60ff424",
  "0ffdbdfff73f1ffffffff7373ffeaffff4a42ff4240fff644ffeaeaff6262fffffffff260ff424ffff660f",
  "fffffff1351ff9a20ff1751ff8a20ff8a88ffffffff13f1ffffffff7b11fff22fff1200ff0204fff644fff",
  "fffff0200ff0208fff304ff030ffff620g126/afcfff0f8fff2f2fff0f0fff8f8fff9f8fff1f1fffffffff",
  "1f5fffff2fffaf8fff8f0fff5g11/0f0fff0f0fff5fffff8f8fff1fffffafafff2ff2f22fa2f3bf37f32f2",
  "af2ff23f2ffaaff3f33f3fffffffffbfb2f22ff2f22f22f2aff6ff6f62fa2f66f67f63f33fbeffafeafaaf",
  "fffffff2f32f2af8a8f2ffe236f2e628f0aa0af2fa2ffffffff9bf1ffffff1f5b110f2a0fffffff0f0a204",
  "ffeff2faa620f0a000f0a085fff110f4a0f3ffe223f3b33ef666eefeeee6f666e7f7f7fff666eefeeef7f7",
  "7ffffffff7f777f6f666fef666e6f667f6ff66effffff6f66eeffffff6ff76f6f666f7ff7eeff666e2f520",
  "f0fc2680f6648ff4a248f4200cfceff1f53f1ffffff1f5311ffffff0f46f04f42006ff644affaaa0f4f008",
  "fca884ff2200f422f3ff6a22ff2226f020f6fb26f6f26624f0a20ffffffdf9a8f5f33f1ffffff5f53f16f2",
  "22f4f0f00cf1210eff6c47fb3336f22624f03084ff200ffffff5ff6606ff2f2affa8cff86200f06f20ffa3",
  "08fcaa88faa8f9f1bf3ffffff1f53110f220f0f0f000f06204ff644ffffff1ff2200f0208cffa880f420f1",
  "ff620ffffff2f0f040fff261f9f550f0f6c8f0f049fdfbf1f3ff5ffffff1f5f1f1f3f1f0f0f042f0f16g12",
  "/1f1f152f2f0c4fff040f0f0f9fffacff2f262f62228fcaa8ff4640ffffffff42008ffb8f3f73f3ffffff1",
  "ff311ffffff0fcf020f5200fffecf6fe6660f42000fca88cffa882fe2af3ffe203f7f33ffffff5fd7f55f5",
  "7557fff77ffdfdddfffff5f5ff5ffffff5f57f55f7f5f5f57555f5f557ff777fff7775f5f55dfdfdd5ff75",
  "5dfdfff7fff757f7f772f0ff90f8f33ffff534f4ff58f0f158f8f9f9f9ff9ffffff5f5f550f2f1f0f0f518",
  "f8f997fff5f6fef770f0f110f0f194fff118f0f1f1fff316f6f772f02486ff2202f276a1f1b318f0680fff",
  "fff1f1ff1ffffff1f53310f22ff0f0600g18/0f02000f2208fffa008f8b8f1fffa02f6a232f02f80f82280",
  "f0f688f0a2c8f42088f8a8f3f33fbffffff1f53190f220f1f02080f02084ff64e6fa22a1ff3190f02184ff",
  "2ff4ff66f3ff6286f7feeg120/3f02020f82201f175f0f1a3f8ff2008ffa8fff33ffffffff1f5351afaf8f",
  "0f02004ff744cffefc3fa2220f02f21f531dcff2212ff20f5ff6642f22aa2f8236ffffff2f87540faa348f",
  "82148f8a9f3f93f5ffffff5ff3152fa23f4fc7f40f821fcffedc2fb2368f8e9c2fa23e4ff2144fc21f5fff",
  "34ffffff2ff2806ff664ffffff3ffa28aff2a6affa8f3ff3f1ffffff3ff7112ff21f2ff2002ff201eff6c4",
  "2ff222eff202aff2f8fffa882ff20f3ff620ffffff6f46544fc67c5f57554f4ef4efe676cfcedf5f57f5ff",
  "ffffdfd7554f665f4f4654g12/6fe6774f66544f465ccff6556fff7f5ff7746f6f76ff122fff86afffffff",
  "ff0a2fff02ffff8aafff13g10/533fffafafff8aafff122fffff6fffe22fff026fff122ffff33fff12ffff",
  "f66fff223g13/0f06480f0a28g12/1f93f9ffffff1f73190f320f4f464c8f03084ff64cg12/0f022a6ffb0",
  "85f464f1ff6a8ffffffffaa22ff8f20ff0e48ff1bf1ff0f11ff8affff1bf1ffffffffdf99ff6a0fff0a80f",
  "f8aa8ffff44ffaa22ff2a2fff0f09fffa00ff0afffffe20ff2a2f2fff804fff2f0fff400ffff1efff228ff",
  "fef9ffff1ffffff1fff512fffff8fffc88fffca4fff442fff220fff000fff085fff198fff2f5fff642fff6",
  "2"]

/-- Packed bitset 67 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask67 : Nat := sunMask% [
  "6f46542fe2321f57512f6a32ffca988fca9g13/1f5311ffffff0fff10ffca984ff654fff6770f42100f421",
  "84ff2100f521f1ff6303f73337f5f5f1f9f3f1f1f5f1f1f3f9f1f1f9f9f9f1f1fffffffff3f7f3f1f3f1f3",
  "f3f3f1f1f1f5fff5f7fff7f5f5f5fffffff5fff1fff1f1fffffff3f3f3f3f13113fb333ff1751ff1b319f1",
  "3119f9b9g13/3f73331ff31f1f131fff9f997fff773fb3331ff3111f131f5ff3111f131f1ff7313f33332f",
  "028f0f82af0f06cf0f0aag13/1f13ffffffff1f539f8faa8f4f47cf0f038f4ff6cf2fa2af0f028f0ff28f4",
  "ff2ff2f22af5ff6ef2f22af2f03000ff220ff06410f0ff0ff02f08f8a8f1f13ffffffff9fdb990f220ffff",
  "fff0f0f006ff6f62faf220f02001f13194ff2000f020f1ff6216f6676ff4240ffc260ff4f40ff4a60ff424",
  "0ffdbdfff53f1ffffffff7373ffeaffff4240ff4240fff644ffeaeaff6262fffffffff240ff424ffff660f",
  "fffffff1311ff8220ff1751ff0a20ff8a88ffffffff13f1ffffffff5311fff20fff1200ff0200fff644fff",
  "fffff0200ff0208fff300ff030ffff620g126/af8fff0f8fff2f2fff0f0fff8f0fff8f8fff1f1fffffffff",
  "1f5fffff2fff8f8fff0f0fff4g11/0f0fff0f0fff5fffff8f8fff1fffffafafff2ff2f22fa2f33f37f32f2",
  "af2ff23f2ffaaff3f33f3ffffffbffbfb2f22ff2f22f22f22ff6ff6f62fa2f26f67f63f33fbeffafaafaaf",
  "fffffff2f32f2af8a8f2ffa232f2e620f0a20af2f22ffffffff1bf1ffffff1f5b110f2a0fffffff0f0a004",
  "ffeff2faa220f0a000f0a085ffb110f0a0f3ffe223f3b336f666eefeeee6f666e7f7f7fef666eefeeef7f7",
  "7ffffffff7f777f6f666f6f666e6f667f6ff66effffff6f666effffff6ff76f6f666f7ff76eff666e2f420",
  "f0fc2200f4640ff4a208f4200cfceff1f53f1ffffff1f5311ffffff0f42f00f42004ff644affaaa0f4f008",
  "fca884ff2000f420f3ff6222ff2226f020f6fa22f6f26624f0a20ffffffcf8a8f5f13f1ffffff5f53f16f2",
  "22f4f0f004f12104ff6447fb3336f22224f03084ff200ffffff5ff6206ff2f2affa88ff82200f06f00ffa3",
  "08f8a888f8a8f1f13f1ffffff1f53110f220f0f0f000f02004ff644ffffff0ff2000f0208cffa880f020f1",
  "ff620ffffff2f0f040fff241f1f550f0f248f0f049f9f9f1f1ff5ffffff1f5f1f1f3f1f0f0f040f0f14g12",
  "/1f1f150f0f0c4fff040f0f0f9fffacff2f262f62228fcaa8ff4640ffffffff42008ffb8f3f73f3ffffff1",
  "ff311ffffff0f4f000f5200fffecf6fe6660f42000f4208cffa882f622f1ff6203f7f33ffffff5fd7755f5",
  "7557fff77ffdfdddfdfff5f5ff5ffffff5f57f55f7f5f5f57555f5f557ff777fff7775f5f55dfdfdd5ff75",
  "5dfdfdf5fff757f7f772f0ff10f8f31ffff514f4ff58f0f118f8f9f9f9ff9ffffff5f5f550f2f1f0f0f118",
  "f8f994fff5f6fef770f0f110f0f194fff110f0f1f1fff316f6f772f02000ff2202f27621f1b318f0200fff",
  "fff1f1ff1ffffff1f53110f22ff0f0200g18/0f02000f0208fff2008f8b8f1fff202f22232f02f80f82280",
  "f0f480f0a288f02088f8a8f3f33fbffffff1f53190f220f0f02080f02084ff64c2fa22a1ff3190f02184ff",
  "2ff4ff64f1ff6286f7f6eg120/2f02000f82201f175f0f0a3f8ff2008ffa8fff33ffffffff1f53118faf8f",
  "0f02004ff744cffefc2fa2220f02f01f13194ff2010ff20f5ff6642f22222f8214ffffff0f87540f8a348f",
  "82148f8a9f1f93f5ffffff1fd3152fa23f4fc7f40f821fcffedc2fb2368f8a9c2fa23e4ff2140f821f1fff",
  "34ffffff2ff2006ff664ffffff2ffa20aff222affa8f3ff3f1ffffff3ff3112ff21f2ff2002ff2016ff644",
  "2ff2222ff2002ff2f8effa882ff20f3ff620ffffff6f46544fc6745f57554f4ef4ef6676cfcedf5f57f5ff",
  "ffff5f57554f665f4f4654g12/6fe6774f46544f465c4ff6556fff7f5ff7746f6f76ff022fff822fffffff",
  "ff0a2fff02ffff8aafff13g10/533fffafafff8aafff122fffff6fffa22fff022fff122ffff33fff12ffff",
  "f66fff223g13/0f06480f0a28g12/1f13f9ffffff1f53190f220f4f464c0f03084ff64cg12/0f02084ff30",
  "84f464f1ff628ffffffff2a22ff8f20ff0e40ff1bf1ff0f11ff8affff1bf1ffffffffdb99ff2a0fff0a00f",
  "f8a88ffff44ffaa22ff2a2fff0f09fffa00ff0afffffe20ff2a2f2fff000fff2f0fff400ffff1afff228ff",
  "f8f1ffff1ffffff1fff112fffff8fff888fff884fff442fff220fff000fff085fff110fff0f5fff642fff2",
  "2"]

/-- Packed bitset 68 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask68 : Nat := sunMask% [
  "fffedfbfefbfdfdfffafefffffdfdcg30/bffff9fffebbdffffffffeg10/cf98ffffffaffb9fbfffbbg28/",
  "bg15/bg19/dg47/9g256/b9bffffeeg14/dffeffffffffdbg18/9g11/aag20/dfdfffffffffebdfffffbbf",
  "feffeffeff8ffdffcffefffffdfffffeffcg11/dg20/dg41/effffffff9g10/dfff9fafffffffff8g41/df",
  "ffffffafffffcg15/8fcg17/bg139/efffffcfdfffcg13/dg23/dfffefffffdg29/dfffffdfffffeg10/eg",
  "12/ag10/effffffbg26/bfbg48/affbfabfee9fbfffbbefaeffffffffefeffeffffffff9ffdg24/effebff",
  "fffffffeeg10/cfdcffffffefeeffffffffbfbffbfffeefffefefffeeg10/eefeg42/efffeg25/efeeg10/",
  "effeffffdfffffffffeeg10/cfdcffffffffdg30/effffffcdfffeg10/cfccfffffffffeg11/efeg123/a9",
  "cff8fb8cf9effcfffbfcfcefcg24/dffbffffdff9efffbeg20/8fb8ffffffcffa9fffffbbffffffffeffcf",
  "ffffedfbfffffafffefeg11/bffdg12/dg16/eg20/affcffffffcfafffdffffdffaffeg126/dfdg45/dfff",
  "dg35/dg25/bfeff9bfaffbffffffefefffefeffdffffffbfbffdg12/bfbfbfbfffffefffbg21/afbdfffff",
  "fefefffffffffefffffffeefeffffbaafag11/effeffffffbfbg15/bffbfffffffbg26/bfbbg17/befeafb",
  "ffffff9fffffcfffff9fffffeffeffffffffbg17/9ffbff9ffbffeffefadffffffffeg13/9ffffffdffeff",
  "bffff9fffffeg122/eeceffcfecffdfffffdffffffecdg32/dffdg26/dfddfffffffffefffffffdfffefeb",
  "ffbffffffffbf9fffbfffffffdfffffffffbfbbg14/bfbbffffdg17/bg11/bg149/efdcffcffcffffffdfc",
  "fffefeefeffffffffdffdg18/dfdffdg26/cffcg12/dffffdffefffffffbfffcfefffffffff8g17/9bg16/",
  "bfbfffdbg12/efffefafffffffff9g11/bg11/bbg14/afeeffbfffbg13/bffbg14/bffbbfffffffefffafe",
  "g31/eeg16/eaaaff8fb8ff8g11/cg30/bbfffdbfdfffebfffffedfffeafffffffff9ff9ffffffffaafffff",
  "ffdffabg122/"]

/-- Packed bitset 69 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask69 : Nat := sunMask% [
  "ffffffbfefbfdfdfffbfefffffdfdg31/bffffbffffbbdg19/cf99g10/9fbg374/bdfffffeg28/bg18/9g1",
  "2/ag22/dg11/dfffffbffffffeffeffffffffcffefffffdg20/dg62/effffffffdg10/dfffbfafffffffff",
  "ag49/afffffdg15/afcg17/bg283/bg77/bg11/bffffbffag26/dg28/bg21/efdcffffffffefffffffffbf",
  "fffbffffefffefeg93/eg11/eg247/ddff8fb8df9fffdfffbfdfdg27/dg10/bffffbg21/8ff8ffffffdfff",
  "ffffffbfffffffffeffdfffffedfbfffffbg20/dg12/dg16/eg20/affcffffffdfaffffffffdffbg129/df",
  "dg45/dfffdg35/dg25/bfefffbfeg11/eg37/bfbfffffffffbg21/afbfffffffffeg17/effffffffeffeg3",
  "47/eecfffefecffdg13/dg65/ddfffffffffeg11/efeg26/dg217/ddg14/dg20/dg50/dffcg17/dg14/efe",
  "fffffffffcg18/bg18/bffffbg18/afffffffffdg23/bbg20/bfffbg16/bg30/bg51/eaebff8fb8ff8g11/",
  "dg36/bfffffebg10/eafffffffff9ff9ffffffffaag10/abg122/"]

/-- Packed bitset 70 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask70 : Nat := sunMask% [
  "ffffdfbfefffdfdfffafeg39/bffffbfffefbdffffffffeg10/cf98ffffffaffbdffffffbg370/9g21/dg1",
  "1/dg19/9g11/eg21/dfdfffffffffefdfffffbfffeg127/dg15/ag49/efffffdg15/efcg17/bg145/cfdff",
  "fdg13/dg33/dg29/dg139/ef9fbffffbg29/dg39/eg12/ddffffffefeeg10/bffbffffffffefffffeg87/e",
  "feg11/effeffffdfffffffffeeg10/dfdfffffffffdg30/effffffddg14/cfcg10/eg11/eg126/9cff8ff8",
  "cfdeffdfffbg31/dg10/beffffeg30/cffag16/efffffffffdfffffffag33/dg37/afffffffffcfag11/ag",
  "129/dfdg45/dg70/dfffffbg46/bg33/bfbdg26/effeffffffefeg101/eeg14/efffff9g35/dffbfffffff",
  "feffefafffffffffeg13/bffffffdffefffffffdfffffeg122/efdeffcffcffdfffffdfffffffdg65/ddff",
  "fffffffefffffffdfffefeg14/dfffbfffffffdg30/bg22/bg167/effeffffffffeg107/cg11/8g17/dg24",
  "/bg28/dg11/bg11/bg15/efeg42/bbfffffffeg37/eeg16/efbeff8ff8ffcg54/eg11/eg10/9ff9fffffff",
  "faafffffffdffabg122/"]

/-- Packed bitset 71 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask71 : Nat := sunMask% [
  "ffffffbfefffdfdfffbfeg39/bffffdfffebbdffffffffeg10/cf98fffffffffb9ffffffbg369/b9ffffff",
  "eg46/9g11/aag22/dg10/bdfffffbbfffffeg124/dg15/ag49/afffffcg15/efcg17/bg265/bg95/bffffe",
  "ffff9fbffffbg14/eg11/dffdg28/bg21/cfdcg18/bffffffffeefffeffffffeg10/eg49/eg47/dfffffff",
  "ffeeg22/dg37/cffffeg10/cfcg22/eg130/8ff8df9fffdfffffdfcg27/dfffffffdffdfffffeg20/8ff8f",
  "fffffdg29/dfbfffffafffffeg65/afffffffffdfbg11/ag131/dg167/bfbg11/bg21/bfbg39/eg11/eg99",
  "/bfffffdfffff9g35/9ffbg13/bdg22/bffffffdg10/9g129/ecfffeffcg15/ecg33/dffdg26/dfddg21/e",
  "feg26/dg35/dg195/dfcfffffeeg10/dg21/dfdg29/cffeg28/bfffeg11/8g17/dg17/bfbfffdbg12/efff",
  "ffafffffffffdg23/bbg16/eeffbfffbg31/bffbbg11/ag52/abfff8ff8ffcg11/cg35/dbfdfffeffffffe",
  "dffffafffffffff9ff9fffffffffbg10/abg122/"]

/-- Packed bitset 72 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask72 : Nat := sunMask% [
  "ffffffbfffbfdfffffbg41/bffffbfffffbdg21/98ffffffbfff9fbg375/9fffffeg27/dbg18/9g33/dfdf",
  "ffffffffefdfffffbfffefffffeffcfffffcffeg26/dg62/effffffffdg10/dfffffag59/efffffdg15/cf",
  "cg17/bg312/bg56/ef9fbfffbbg26/bffdg39/eg12/dcffffffffeeg22/efeg93/eg11/efffffffdffffff",
  "fffeeg10/dfdfffffffffdg30/effffffdg15/cfccg148/9cff8fb8dfdeffdfffbg31/dffbfffffffbg36/",
  "dffaffffffbfffffffffeffdfffffeffffffffbg17/bffdg12/dg16/eg20/affcffffffdfaffffffffdffa",
  "ffeg126/dfdg45/dg67/effdbfbffbffffffffeg37/bfbg31/afbfffffffffeg17/effeffffffffeg50/bg",
  "26/bfbbg20/effbg18/9g35/dffbg11/efafffffffffeg13/bffffffdfffffbffffdfffffeg122/efdeffc",
  "fecffdg13/dg65/ddfffffffffeg11/efeg26/dg224/eg116/cfefffffffff8g17/dbg23/bg18/efffffff",
  "ff9g11/bg11/bg127/bfffdfb9ffdg11/dg31/bg23/bfffffffff9ff9ffffffffbbfffffffdffbbg122/"]

/-- Packed bitset 73 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask73 : Nat := sunMask% [
  "ff5ff7ffe3ffff77f5ff6eg10/cg17/57f5g11/dfffffffff6fffff6ffffcaffffcffdffffffff53g10/73",
  "f7g122/7f9d7fb3f7ff777fffffbf9f33179f9bg14/7f77779ff3ff7ff75g13/7fb7ffbfffdfffff5f5ff7",
  "5fbf377ffffffdff333g10/3ffff6fcfff3g17/77g10/77dfffaafffff7dffff3g10/eeefffbbdg10/6fff",
  "f33g10/a6ffff6f1f6fffffff7f5f2f0ffffffbffffcfefff5g17/2e4fffffff6fff6feffeff7fff7feffa",
  "efff5fdffffe4f2f0bdfffffbfff6f7g123/7f5dfffffdffffffffaeffffbf9g21/7f5dfffffffffe2dfff",
  "76fffff4dfffffffffeefff664dffff5fff675fffffbg139/6f7fff0f5fff9f9fff9f9fffff5fffffffff5",
  "fffffff3fffag11/5g19/7fff5g29/6feff7ffffff2f2fffff37f7ffaefffff7g17/efffff6ff6ffeg14/e",
  "feffffff7ffefffffafaeg10/76f7ffff9g15/bfbfffbfbg12/dg10/dfffbbdg10/bg11/bg12/ddfffffff",
  "ffbdfffffbg11/6fffffff6f677f7f7f7fffff7fffefefff7fffffffff7f777fff676g13/6ff76fffffffe",
  "feg15/efeg11/677fffffcfffffffff66cfff5fffdf57d7efceffff57g10/5fd5ffffff4ff6ff6ff6ff6ff",
  "6cfeffeefdfdfdfffcecd4ff6efdfceg11/6f7g124/cdff8ff5cf66f75ffe7fffffffcffaefff7ff7g12/d",
  "f2f4fffff4d6fff6g16/bffffeecddffecf4f42g16/6f2f4fffff5fff5f6f6f6fff7f3fdfdfbg13/5f5f7f",
  "ffffff5fff1fffff7g21/6f4fcfff4f4f4f7fffffbfffef7fffffffcffffffff66g13/cfffeg25/4fff4f6",
  "ff67ffffecfeff66fcffecffffecfdffecf6ff7g12/7fffffffdfd7f5g26/5ff7ffffff5ff7fdffffffdff",
  "7fdfffffffff7f7fff7ffffdfffffdffddff7g13/dff7fffffdffdffdff7fffff7ffffffff1fb7ff9fbg15",
  "/dff5ffbf7ffffffdg10/7fffff7fff9fffffdffdffff7fffdfffffffbfffff7fff6ffdffffffefefeffff",
  "fff9f97dg19/dfdffd3fffffcffe8dg18/bf8ffffff64dfffeff9fbbdfffffbdffffffff6ffdffffff4f6f",
  "fd9f7fff9f7fffafeafffff7ffffffffdff7ff1f62ff1ff3fd6ff2ff6ff6ff6fe6fffffbffff77ff4ff6ff",
  "5ffefffffffdff7g125/4f07ff8bf75ff7dfff1f3fbff317affbag13/dfdfdfffffff0ff20fffffffcffeg",
  "10/dbffff5f5fcff66f3ff2dfffffffff26ffffdg13/df9fffbfffdfdfffbbbg21/bfffdg19/bbffdfdfdf",
  "ffffffdfffdfdfdg141/6fe7ff7f777fffefffffff77efffffff77f7fffffffff777ffffff6ff6g22/eeg1",
  "1/77f6fff7g21/87g10/8g11/8bffff57g10/5fffffbffffffbg16/e3ffff8bffff57fffff7ffff1bg10/3",
  "g15/cfefddaffeg16/dffdffffffdfffdfbfbaffcffeddeffbffcffeddg14/ceffefffdfdfeefffffffdg1",
  "1/7ffcffdff6eddg14/eeffff7ff7ffffffffdfddff6ffffffedffffefffffff7ffefffffeeffffcfddfff",
  "fdfff6efffffffdff6fffffffaf4fffff5fff6f6fffffffff3f8fffeg13/5fff5fbfffff9fffcfffffff4f",
  "ff5f7fff3fafffdfffff6fffff7fafff7g11/7f"]

/-- Packed bitset 74 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask74 : Nat := sunMask% [
  "ff5ff7ffe3ffff77f5ff6eg10/cg17/57f5g11/dfffffffff6fffff6ffffcaffffcffdffffffff53g10/73",
  "f7g122/7f9d7fb3f7ff777fffffbf9f33179f9bg14/7f77779ff3ff7ff75g13/7fb7ffbfffdfffff5f5ff7",
  "5fbf377ffffffdff333g10/3ffff6fcfff3g17/77g10/77dfffaafffff7dffff3g10/eeefffbbdg10/6fff",
  "f33g10/a6ffff6f1f6fffffff7f5f2f0ffffffbffffcfefff5g17/2e4fffffff6fff6feffeff7fff7feffa",
  "efff5fdffffe4f2f0bdfffffbfff6f7g123/7f5dfffffdffffffffaeffffbf9g21/7f5dfffffffffe2dfff",
  "76fffff4dfffffffffeefff664dffff5fff675fffffbg139/6f7fff0f5fff9f9fff9f9fffff5fffffffff5",
  "fffffff3fffag11/5g19/7fff5g29/6feff7ffffff2f2fffff37f7ffaefffff7g17/efffff6ff6ffeg14/e",
  "feffffff7ffefffffafaeg10/76f7ffff9g15/bfbfffbfbg12/dg10/dfffbbdg10/bg11/bg12/ddfffffff",
  "ffbdfffffbg11/6fffffff6f677f7f7f7fffff7fffefefff7fffffffff7f777fff676g13/6ff76fffffffe",
  "feg15/efeg11/677fffffcfffffffff66cfff5fffdf57d7efceffff57g10/5fd5ffffff4ff6ff6ff6ff6ff",
  "6cfeffeefdfdfdfffcecd4ff6efdfceg11/6f7g124/cdff8ff54f66f75ffe7fffffffcffaefff7ff7g12/5",
  "f2f4fffff4d6fff6g16/bffffeecddffecf4f42g16/6f2f4fffff5fff5f6f6f6fff7f3fdfdfbg13/5f5f7f",
  "ffffff5fff1fffff7g21/6f4fcfff4f4f4f7fffffbfffef7fffffffcffffffff66g13/cfffeg25/4fff4f6",
  "ff67ffffecfeff66fcffecffffecfdffecf6ff7g12/7fffffff5fd7f5g26/5ff7ffffff5ff7fdffffffdff",
  "7fdfffffffff7f7fff7ffffdfffffdffddff7g13/dff7fffffdffdffdff7fffff7ffffffff1fb7ff9fbg15",
  "/dff5ffbf7ffffffdg10/7fffff7fff9fffffdffdffff7fffdfffffffbfffff7fff6ffdffffffefefeffff",
  "fff9f97dg19/dfdffd3fffffcffe8dg18/bf8ffffff64dfffeff9fbbdfffffbdffffffff6ffdffffff4f6f",
  "fd9f7fff9f7fffafeafffff7ffffffff5ff7ff1f62ff1ff3fd6ff2ff6ff6ff6fe6fffffbffff77ff4ff6ff",
  "5ffefffffffdff7g125/4f07ff8bf75ff7dfff1f3fbff317affbag13/dfdfdfffffff0ff20fffffffcffeg",
  "10/dbffff5f5fcff66f3ff2dfffffffff26ffffdg13/df9fffbfffdfdfffbbbg21/bfffdg19/bbffdfdfdf",
  "ffffffdfffdfdfdg141/6fe7ff7f777f7fefffffff77efffffff77f7fffffffff777ffffff6ff6g22/eeg1",
  "1/77f6fff7g21/87g10/8g11/8bffff57g10/5fffffbffffffbg16/e3ffff8bffff57fffff7ffff1bg10/3",
  "g15/cfefddaffeg16/dffdffffffdfffdfbfbaffcffeddeffbffcffeddg14/ceffefffdfdfeefffffffdg1",
  "1/7ffcffdff6eddg14/eeffff7ff7ffffffffdfddff6ffffffedffffefffffff7ffefffffeeffffcfddfff",
  "fdfff6efffffffdff6fffffffaf4fffff5fff6f6fffffffff3f8fffeg13/5fff5f3fffff9fffcfffffff4f",
  "ff5f7fff3fafffdfffff6fffff7fafff7g11/7f"]

/-- Packed bitset 75 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask75 : Nat := sunMask% [
  "g15/7fffffeg29/7g13/dfffffffff6fffff6g13/dfffffffff3g268/6fffff7g29/77dg10/7dffff7g34/",
  "77g11/6ffff7f1fffffffff7fffff2g11/efefff5g19/5g11/eg11/7fffffffff5fdfffffffff2fdfffffb",
  "fff7g127/ddfffffdfffffffffeffffbf9g23/5dfffffffffeadffffefffff4dg14/ee4dg16/bg139/efff",
  "ffcfdfffdg13/dg21/eg11/dg80/eg29/efffffeg54/9g15/bfbfffbfbg12/dg10/dffffbdg10/bg24/ddg",
  "10/dg17/7fffffffffefffff7f7fffff7fffffffff7g18/77g13/eff76g39/67ffffffdfffffffff66g10/",
  "5fdfefceffff57g10/5fffffffffeff6ffeff6ffefffcfffffefffffffffcecg10/eg11/6g126/ddff8ffd",
  "cf66ffdffe7fffffffeffaefff7g15/dfffdfffffcdeg28/dffffffcf52g16/6f3fffffffdfffffff6f6ff",
  "f7f3fffffbg13/dfff7g11/bg27/efcfffffffcf6g11/eg18/6g48/cffff6fffffecffff66g10/ecg31/df",
  "dffdg26/5fffffffffdff7fdfffffffff7g11/7g16/dffdg17/dff7ffffffffdffdg17/3fbfff9fbg23/7f",
  "fffffdg10/7fffff7fffffffffdffdffffffffdg17/6fffffffffefefffffffffdfd7g20/dfdfffffffffc",
  "ffeg29/77fffffffdg29/cfffff9fffffbffffffffbfffff7ffffffffdff7ff9ff3ff9ff3fdeff2ffeff6f",
  "ffffeg11/7ffffffffdffeg136/7f5fffdffffff7ffff5f7fffffdg21/dfdg10/7dg27/5f5g10/7g10/77g",
  "20/9fffbfffdffffffbbg25/dg41/dg151/77ffffefffffffffeffffffff7g20/eff6g38/efff7g21/ag11",
  "/ag17/77g10/7g12/bg16/eg11/77g10/3bg10/3g15/efeg23/dffdffffffdfffdfbffbffffffffeffbffc",
  "ffefdg14/cfffffffffdfeeg22/cffdff6g17/eg17/dfddg38/cffdffffffff6ffffffffdff6fffffffbfd",
  "g11/efffffffff3fafffeg13/dfffffbfffffbfffefffffffefff5g17/6fffffffafff7g13/"]

/-- Packed bitset 76 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask76 : Nat := sunMask% [
  "g21/eg43/dfffffffff6fffff6fffffafffffffdfffffffff3g11/bg126/bg10/77fffffff9ffb9g22/777",
  "9ff3ffffff5g16/7ffffffdfffff5fdff7dfbff7fffffffdg15/bffffffdg35/dg34/bg11/eg17/effffff",
  "1g11/5g41/4g11/7g11/7g11/dfffff4g11/bfffff7g125/5dg15/effffff9g23/5dg10/2fffff7fffff4d",
  "g10/effff64fffff5ffff75g145/7fffff4g41/ag35/5g50/7g11/7g204/7g10/77g55/6ff7eg40/77g16/",
  "6ffffffffdff7g11/7g26/7fffff6ff6ffeg17/4ff6ffdg141/ddfffff7dff7ff5fff7g31/dfff5fffff5d",
  "7fff7g16/bffffffdddfffdfdff7g18/3f7fffff7fff5f6fff6fffff3g23/7fffffff5g33/6fdfff5f4fff",
  "7g11/7fffffffdffffffff67g43/4fff4fffff7fffffffeff67ffffedffffecfdfffdf6ff7g12/7g10/7f7",
  "g36/dff7fdg11/dfffffffff7f7g17/dg17/dg17/7g16/bg24/5ffff7ffffffdg10/7fffff7g12/dg16/bf",
  "ffff7ffffffdg18/dff7dg24/d7fffffdfffcdg27/ecdfffeffdfffdg25/5fffff9fffff9g14/7ffffffff",
  "dff7ffdff2ff1fffff7fffff7ff6ff7ff6fffffbfffff7ff5ff6ff5ffeg138/57fffff7fff7ffffff7ffff",
  "75g23/dg11/5g37/7ff7dg10/7g18/df9fffbfffffdg31/dg20/bffffffdfffffffdfffffdg143/7ff7ff7",
  "ff77g11/7g10/7g20/6g26/eg11/77f6fff7g22/7g29/7g59/7g32/cg41/bffaffdfffddg30/efffdfdffe",
  "g66/ddg10/dg29/ddg17/dg10/bf5fffff7fff7f6fffffffff3g25/bfffff9fffcfffffff4fff5f7fff3ff",
  "fffdfffff6fffff7fafff7g13/"]

/-- Packed bitset 77 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask77 : Nat := sunMask% [
  "g21/eg29/7f5g11/dfffffffff6fffff6g13/dfffffffff3g139/d7ffff7g12/dfffdg19/7ff7779ff3ff7",
  "fff5g16/7g12/5f5ff75fbff7fffffffdg57/7dg11/dg34/6fffff7g11/6ffffff1g53/5g11/7g11/7g11/",
  "dfffff4g11/bg131/5dfffffdfffffffffeffffff9g23/5dg10/2fffff6fffff4dg15/64fffff5g151/7ff",
  "fff0g29/7g11/ag11/5g23/5g29/7g11/3ffffffff7f7g36/7g38/eg11/effffff9g17/bfffffbg23/dfff",
  "fbdg22/bg12/ddfffffffffbdfffffbg11/6g23/7g19/7ff77ffff77g13/7ff7eg40/7g17/effffffffdff",
  "7g38/7fffff6ff6fffffeg14/4ff6ffdffeg11/eg126/ddfffff7dffff75fff7g31/dfff5fffff5d7fff7g",
  "23/dddfffdfdff7g18/2f4fffff7fffffffff6fffff3g19/5fff7fffffff5g33/6fffff4f4g23/cfffffff",
  "feg44/4fff4fffff7g10/67g10/ecfdffecf6ff7g25/7g36/dffffdg11/dfffffffff7f7g17/ddg40/7g10",
  "/b7g23/5ffff7ffffffdg10/7fffff7g12/dg29/dffffffeg14/7g25/d7fffffcfffedg27/66dfffeffdg2",
  "9/4fffff9fffff9g23/dff7ff1ff3ffffffff7fffff6ff6fffffeg11/7ff4ff6ff5ffeg138/5ffffff75ff",
  "fffffff7ffff75g19/dfffdfffffffdfff5fffffffdg23/dffffffff7dg10/7g20/9fffbfffffdg31/dg35",
  "/dfffffdg143/6fffff7g47/6g38/77f6fff7g106/7fffff7g32/cffffdg30/dfffdfbffbffdfffddg30/e",
  "fffdfdffeg19/7fffffdfffefdg34/ddg23/7g16/ddffffdg12/dg10/afffffff5fffff6fffffffff3g19/",
  "7fffffbfffffbfffefffffff4fff5g17/6fffff7fafff7g13/"]

/-- Packed bitset 78 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask78 : Nat := sunMask% [
  "g21/eg43/dfffffffffefffffeg13/dfffffffffbg11/bg137/7ffffffff9ff3ffbffbg17/7ff9ff3g23/7",
  "g14/dff7ffbff7fffffffdg20/6fdfff7g17/7g11/7fdg46/eg17/effff6f1fffffffff7f5fff6ffffffbf",
  "fffefefff5g19/5g16/effffff7fffffffff5fdffffe4fffffdfffffbfff7g127/ddfffffdfffffffffeff",
  "ffbf9g23/5dg10/bfffffefffff4dg14/ee4dffff5g11/bg280/eg35/eg174/7fffffffffefffff7f7g15/",
  "7g33/eff7eg25/eg13/67g16/66g10/5fffefceffff57g10/5fffffffffefffffeffeffefffffeg13/ceff",
  "effefffffeg11/6g126/ddff9ffddf77ffdffe7g10/aefff7g15/dfffdfffffcdeg29/dfffdfcff2g18/3g",
  "11/5fef7f6fff7f3fffffbg13/df7f7g11/bg27/6f6fdfff5fcfff7fffffffffeg18/6g18/eg29/cffff6f",
  "ffffecffff67g10/ecfffffdg57/5fffffffffdff7fdffffffdffffdfffffffff7fffff7g10/dffddg16/d",
  "ff7fffffdffdffdg19/bfffdg25/7ffffffdg10/7fffff7fffffffffdg29/6g11/efffffffff9f97dg19/d",
  "fdfffbfffffdg38/eff9ffbdg15/6ffdffffffcfefff9f7fffbffffffffbfffff7ffffffffdff7fffff3ff",
  "9ffffdeff2ffeff6ffefeeg10/77ffcff6ffdffeg10/7g259/df9fffbg10/bbg25/dg35/dfffdfdg151/77",
  "g12/7fffffffff77g20/eg41/efff7g21/9g11/8g17/5g11/5g29/eg11/5g23/3g15/efeg23/dg27/effff",
  "fdffffdg14/cfffefffdfdffeg22/dffdff7g35/dfddg38/dffdg17/dff7fffffffbfdfffffffff7feffff",
  "fffff3fefffeg19/bfffffbfffefffffffefff5fffff3g11/6fffff7fafff7g13/"]

/-- Packed bitset 79 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask79 : Nat := sunMask% [
  "fff6d62feff25ff7ff2feg39/1ffff0fffad8cff6f4fff6ffffffff1fef98fffa9faff29ffffef0g369/79",
  "f4g11/0fffffff36ffffffff5f7g15/0f279fffffff0fffcfeff6ffffffafffffff1f37dffff68f0f26fff",
  "fffafff67g125/bddfffff5ff3ff1ffafffffaa89g32/7bf1fffacdfffec5g14/6ecffffb9fff3b9ffffea",
  "3g140/2fff0f2g15/5f7g17/afffafafffffffff5g17/0f2fff5fffff8fbfffffffffafafffffffff6feff",
  "fbf3ff32f2fffff27ffffffff7f77f7g12/2ff7fffff6fe2ffeff6ff6f6fff6f6ffffff3f3ffbeffeg14/a",
  "f36f2fffa8faffffbffffff8fafafafafaag11/dg14/ab9fffffff8ffae8dffeffffaefaffffffffeeccdf",
  "ffdfafea9ffffeaabfbbfbfff6eeefeffeff66ff7f7fffff6feeffffff7f77g16/67ffefe6fe6ff6ff6ff6",
  "eeg21/7ffffe6fffff7efff66fefffedfffffffcf66fdff7g15/7f77f5g18/cf66f54ff6fd6ff6f5fffeff",
  "ffffffcfeecd4ff6effffefffff6e7eff6f7ffffff6g13/afag13/5ff7fdg12/6fb3bfffffffdff3d9eff6",
  "e6g14/e7ee4ff29g10/6f4eff6f2fffafcffaff00f26f30fffff8feafag11/7g12/0f2fff0f2ff00ffffcc",
  "ffefcg12/0f2af8cffaff0f72g20/0fffff1fbfffff2fff8f2fffffffff5g17/bf3fff2f2g27/afafffcff",
  "fff0f2g11/2ffffff6e6cfeffcfff6f5ffffffffe6c6ffffff7g23/4feff64ff6ceffffffffe6e6ffffffc",
  "feececfffcf6fe7fffffee6g12/5ffff5dffffdg11/dffffff5f7ff5g12/5fffffff77f5ffffff7ff7f7g1",
  "2/dffffd5ff7g13/5ff7g23/7fffff3fbg27/3fbfff3g29/bfbfffffbfff7g11/7ffffffeecffffff6f67g",
  "10/e6e4ffffff5f7ff5g12/7ff7ffcffefdg24/4f66ecfffeeg12/4g12/2fffff0ffff98fffff8ff28g10/",
  "7g14/0ff3ffffffff0ff2f85ff7dffffeaaffffff3ff3bb4ff2ff4ff6fffff7b9fffffeg123/e8effeff0f",
  "fffffff3fbfaffe88ffffffff77g22/26f04fffeccffefcffffb3ffffff1f779dcffeaffffe9ffff6e4bf6",
  "6fafff7b6ffffff2fe7f58fffbfffe3b6g11/dg14/ebbf4fe7f40ffbdg10/7b6ffffff2fe3be7ff39f5ff3",
  "9fffffb4fffffffff3d5fffff5g15/3f7fffffffff7f5g15/3fffffbf9fff3d9fff7dffff7f7fffffffffb",
  "fdfffbdffff3fffff7f1g12/4feffe5f77f74fefffefe6f6ffffff5ff7f7g14/67ff4fe6f7g14/eeffffff",
  "ff4f66dedff7dg12/eff7ffffff6ffffeg11/2g17/77g16/bfffffaafffff6g10/eg11/76fffff3ffff32f",
  "ffff6ffffbbg14/2f27fb3f2fag13/7ff7g14/2f33bfffffffaff3ff6ff6eg13/2f62ab6fffef7f66fffff",
  "7eg10/af6ffaff0ff6ff9ffffffff2fb1g11/5g20/2ef0fffaf8ffffe4fffee2ffffffffaff9fffaffff2a",
  "ffffffa0ff2bg122/"]

/-- Packed bitset 80 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask80 : Nat := sunMask% [
  "fffedfbfefffdfffffbg41/bffffdfffefbdffffdfffeffffffffbfef99ffffbfbffbdffffff9g370/9fdg",
  "11/dg37/bf9g11/eg21/bfdfffffafdfffffffffafffeg127/dg15/afffffffdg41/efffffcg15/eecffff",
  "fbg10/eag141/efffdfeg41/efffffffffdg19/efffffffffdg34/bbg44/efefffeg11/effffffffbffffb",
  "fffeg14/bffefffffe9fbffffbg14/eg29/bf9g10/efafffffffffeg10/eedcg18/bfffffffffefffeffff",
  "ffeg10/eg35/effeg10/eg35/eg10/edfffffffffeeg47/eg17/eg10/eecg16/eeffffeg22/afag33/bbbg",
  "12/bffffeg15/efeefffabg16/eg10/aff89fbffb9fffffdfeg27/9fbfffbfeffcfffffedffffdg12/bfaf",
  "f8ffffff9g29/dfbfffffafffffeg65/afffffffffdfbg11/afffffffffdffffdg15/ecg31/dffffffffeg",
  "11/eeg10/ecfffffeg10/eeg183/bfbg35/bfffffbg22/eg10/eg11/eg36/eg35/eg26/bfffff9ffff99ff",
  "ffffffedg25/9ffbg11/efadfffdg13/bffffbfffaffdg10/9g129/ecfffeffcg15/ecg33/effcg11/dg17",
  "/dffffeg10/eeefffeg254/dfffffdfefffffeeg32/dffeg28/eefeg158/efffbfffag31/bffbbg31/bfee",
  "abffffeg27/aff8ffeff9ffffffffeg38/cg10/edffffefffffffffbffdg16/a8ffag123/"]

/-- Packed bitset 81 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask81 : Nat := sunMask% [
  "fffeg61/dfffaf9fff6fdfff6g13/dfffffffff3g378/9f6g11/2g39/dfffffff7fffeg11/afffffff7fff",
  "dfffffcf2fffffffffbg131/dg22/e8g40/ecfffffcg16/ecfffffdfffffdg151/0g41/ag11/5g23/5g29/",
  "6g11/2ffffffff7g26/3ff7fffff6ff7ffeg26/eg20/6fbfffb9ffffffbg10/affffffbg27/bdg10/afdg2",
  "1/ecdfffffffffadfffffbbfffbfbffffeg10/eg12/eg43/7ff6eg28/eg11/6fffffedg10/eg50/5ff6ff6",
  "ff6fffffeffffffffcfffcf4ff6effffeg11/effffffff7g15/bg31/7ffbg11/bfbg47/bfffafdfffff1cf",
  "fef75g35/dg10/d5ffffdcffefdg12/cffefddffaff4ff2g20/4fffff5g11/eg35/7g29/eg11/4g22/7cff",
  "ffdfffef5g42/4ffffffff7eg10/6efffffffcffecfdfffcf6ff7g25/7dffffdg11/dg33/7fdfffffffff7",
  "f7g17/dfff7g48/bg94/eedffffffeg14/6e5g24/7g35/5ff7fdfffeg13/dg18/0fffff9fffff9ff2g26/1",
  "ff3ffffffff5ff2ff5ff7fffffeffffffff7ff7ff4ff2ff5ffeg137/ecffffff7g12/affecbg33/6ffffff",
  "ffcffeg14/5ff7ffcffeeffffedg10/6fbffffbfffffff2fffffbfffbfffffbg31/7g29/6fffff7fffff7g",
  "21/ddfffff5g15/3f7g27/7g11/3d9fff7dffff7g13/dfffbdffff3g20/7fffff7g11/effef7g30/6ff6g1",
  "7/eg17/7g23/eg59/eg29/6fffff7fffffeg26/2fffff3fffeg31/bff3g11/bff6ff6eg13/6ff6efefffef",
  "7ff6g17/efffffffdfffffdg45/eg13/5fffeg13/dg17/dg126/"]

/-- Packed bitset 82 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask82 : Nat := sunMask% [
  "fff6dfffeff3fff7g49/5fffaf9fff6f5fff7g12/9ffffabffff3dffffffdg370/9f6g11/efffffff3g27/",
  "ef2fdfffffff6fffcg11/bfffffff7f7fdfffffaf7fffffffffafff6g126/bdfffffffffbfffffafffffbb",
  "9g34/bfffffbcfffffcg17/dffffbbfffbb9g147/2fff0fag35/afffafafffffffff5g17/3f7fff7g19/af",
  "ffffffffefefffbffffbbg35/affffffffefeaffeffeffffeg18/effeg17/eg126/efefefffffe6g10/efe",
  "g40/7ff7ff6eeg34/effff7fffffedfffffffff66ffff7g39/cf66ffcffeff6ff6g20/6ff6eg10/eeffff6",
  "ffffffff7g13/bfbg31/7fbbg13/bg24/7ffbbg27/eff10f3ff30fffffcfeg27/0f2fff6f2ff60ffffccff",
  "ffcg24/1f7g21/2fffff1fbfffff2fff8f2g33/2f2g39/1f3g11/6g11/effdfff6f5g42/7ffff6fff7ceff",
  "fffffff7f7g10/dfefffeg10/eeeg18/dg41/5g61/7g23/7fffff3fbg27/bfffff3g31/bfffffbg15/7fff",
  "fffeefffffffef67g83/eeg12/eg18/0fffff8fffff9ff2g26/0ff3ffffffff0ff2ff5ff7g14/3ff3ff6ff",
  "2ff5g141/cfffeff7g12/efffcg33/eff64fffefcg23/efffefffffdfffffeeg18/2feff5bfffffffeg29/",
  "efff6feff4g24/3fffff7g16/efffffffff3dffffff5g15/bg29/3fffffbfdfff3d9ffffdg16/bfffffbff",
  "fff3g20/7fffff5f77f74fefffefe6g32/4ff6f7g24/7f77dffff7g152/2f67fb3f2fag31/bf73ffffffff",
  "aff3ff6ff6eg13/3f73bf6fffeg11/eg15/eff1ff6ff9ffffffff3g38/6g11/4fffffbg28/eaff3g123/"]

/-- Packed bitset 83 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask83 : Nat := sunMask% [
  "fffedf7fefffdff7ff6feg39/7ffff8fffafbdff6fdfff6g10/efdcffffffeff3dffffffbg370/9g21/7g1",
  "1/7g17/2fdg11/eg21/7fdfffffffff2fffffffbfff6g127/ddfffff5ffffffffafffffffdg36/1ffffeff",
  "fffc5g14/6ecg17/bbg144/4g17/5g23/eg11/5g65/ag35/effffffffefefffeg11/eg37/affff9ffffffb",
  "g29/dg14/bfdg35/ddg10/dfffffffffbffbffffeeffeffeffefff7f7g17/7g17/67g14/6ff7eg39/77fff",
  "ffedfffffffff66g22/77g23/6f7fff6fffffffdfffeg10/eecdfffffffffeg11/6f7g123/afcffaff0cf6",
  "6ff5g22/7g12/cf2ffffffff06ffffeg20/eefcffffff4f72g20/7fffffdfffffff2fffff7fffffffff5g1",
  "9/7fff7g31/efffffffff4f2g11/afffffffffdffffffff6g44/5fffff6ff6eg10/6eg10/ecfffffff6g23",
  "/5g29/5f7g36/7g40/7g23/7fffff7g29/bg47/7g18/eeeffffffefeg12/7f7g24/7fffffeffeg29/7g38/",
  "cfffff9ffffffff7g11/7g14/8ff3ffffffff6ff2fa7ff7fffffeg11/7ffffffff5ffefffffffdfffffeg1",
  "23/eceffeff4ffffffff7fffffffddg33/6f4ffffffeffeg16/77ddfffffffffefffffffdfff6feffffbg1",
  "3/bfffbg223/7feffeff77ffffeffffff7f7ffffff7ff7f7g18/6ff6f7g50/7g11/eg11/ag17/77g16/bff",
  "ffffag16/eg12/eg10/33g10/bg15/ef6g21/7ff7g14/bf73ffffffffeff3ff6ff6g16/66efffffff7f66g",
  "17/efeffeff4ff6g48/ef4fffeffffffe5fffeg10/effdffffffff6efffffffdff6g123/"]

/-- Packed bitset 84 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask84 : Nat := sunMask% [
  "ffff5fbfff3fdfff5faffeffffffffafff9g13/dfffdfffffffbfffbafffffbdffffffffe7g11/18ffffff",
  "affbdfbffffbfffbfbg135/7ffffffffdff7ffbffbg17/7ffdff3g20/bff7g23/7ffdff7fdfff3ffff7g11",
  "/6fffff7g17/77g10/77dg10/7efff77g10/efeg22/6g11/6ffff6f1fffff7fff4e5fff4fffff5fffffeba",
  "fff5bg18/1fffffffffefeg21/5f5g11/cfffff3fff7fffff6f5fffdf7fffcf7g11/7fffdfdfff77g10/77",
  "7g16/6g11/eeg22/e4g15/dfddffff39fffffffffe7fffdfdg23/5dfffffffffeabffffefffff5dg14/ce4",
  "dg16/3bg267/eg11/eg29/efffffeg11/eg42/9fbfffbbffffff9fbfbg15/bbfdffffffdfffdffffb9g10/",
  "bffffffffbg15/9dg10/dg21/effeffefffff7f7ffff77fffffffff7g18/77fffffeeef67fffff77g25/ef",
  "ffeffff7ffff6ffeffffdfffffffef66dfffffffff5fdfefceffff53g10/5fffffffffaff6feefeeeaffff",
  "dfafffefffffffffcecaffffffaffaefbff7fbfff2feg124/9cff8fb8cf46ffdffe3g10/a9fff5g15/dffb",
  "9fffffbaef2ffeg30/cff2fffff73bffffffffef3effff7edfff5fcf2f6fff7f7fffffbfff7ffdffffffff",
  "7f7fdfff5fffffbfff3ffeg20/afaeffffffcfff6fdffffdffaffeffff3fffffbffff7g18/9g29/bffff7f",
  "fffffdffff77g11/9g17/3g13/dfdffdg26/5fffffffffdff7fddffffffff7ffff7ffffff7fffff7g10/df",
  "fdg17/dff7fffff4ffdbf9ffbffffffef4fffff7fffffcg25/3faffffbefffffffff7fffff7fffffffff0f",
  "3g11/7g15/6f5effffffffefffffffffdf57dg19/dfdg12/efbg36/9ffbdfffffffffeafbfffffcffffffe",
  "fffff9g14/bfffff7ffffffffdff7fffff3ffbff3fbeff2fafff7ffeffeg11/6fbffffffdff6ffbff7fdff",
  "fffeg242/dg11/dfdf9fffbfdfdfffff9bdffffbffffffffdfffdffffbg10/bbffffffffbfbg21/dfffffd",
  "g139/ef7eff77ffffeffffff77fffffffff77g23/6feg36/efff7ffff7ffff6g11/8g11/8g17/5g11/5g29",
  "/eg11/9g23/3g15/efcfdg21/dffdg10/dfdg11/efeffedg19/ceffffffffdffeg18/bfffdfb9ff5fdg15/",
  "dg17/dfddffff9fffffffffbbg22/9ff9fffffffffbfffffffdff3bffffff9fdfff3fffff7fefffffffff7",
  "fafffeg13/dfff5fffffffbfffefefffefffff7fbfff3g11/2fffffffafff6fdfff7fffffff"]

/-- Packed bitset 85 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask85 : Nat := sunMask% [
  "ffffffbfffbfdfffdfag11/bfff9g25/bffffbfffffbdg21/98ffffffafffdfbffffbg328/eg22/eg11/ef",
  "fffff9fffffffffeedfffcfffffdfffffebafffdbg18/9fffffffffeg23/dfdg11/cfffffbfffffffffeff",
  "fffdfffffeg17/dg91/dfffffbg10/eg48/efffffdg15/cfcg17/bg371/9fbfffbbffffffdg19/bbfdg27/",
  "bffffffffbg15/dg11/dg27/eg87/efffefffffffffefffffffdg11/dg11/dfffdfffffdg37/dfffffefff",
  "ffffffdfceg10/eg137/9cff9fb9cfeeffdfffbg10/a9fffdg15/dffbfffffffbffbg33/cffag16/eg17/a",
  "g20/dg12/dg13/bffeg20/affeffffffcg10/dffaffeg126/dfdg29/dg15/dg67/effdbf9ffbffffffefcg",
  "11/eg25/bfbffffbeg25/8fbg27/effeffffffffeg50/bg36/bffbg10/eafbg12/efffff9g14/bg23/bffb",
  "ffbfbeffafafffffffffeg13/bffffffdfffffbffffdfffffeg256/dfbfffffffdfffffbffffffbg17/bg1",
  "1/bffffffffbfbg287/dg11/8g17/dg53/9g23/bg15/efeg51/efeg36/eg18/bfffdfb9g20/dg25/bfffff",
  "ffffbbg22/9ff9fffffffffbfffffffdffbg123/"]

/-- Packed bitset 86 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask86 : Nat := sunMask% [
  "g21/eg59/eg13/dfffffffffbg11/bg137/7ffffffffdff7ffbffbg17/7ffdff3g23/7g23/7fffffffdfff",
  "fffff7g11/6fffff7g17/7g11/7fdg11/eg15/efeg34/effff6f1fffffffff6e5fff6g11/efefff7g19/1f",
  "ffffffffefeg21/5fdg11/cfffffbfff7g125/dfddfffffdfffffffffe7fffdfdg23/5dg10/bfffffeffff",
  "f5dg14/ce4dg518/efffff7f7g15/7g18/77fffffffef67fffff77g25/efffefffffffff6g17/77g10/5ff",
  "fefdfffff57g10/5fffffffffefffffeg11/eg13/dfffffffffeg14/7g126/9dff9ffddf77ffdffe7g10/a",
  "bfff7g15/dfff9fffffbfff3g33/cff2g16/ef3g13/cf6f6fff7f7fffffbg15/7f7fdfff5fffffbfff7g23",
  "/efefffffffcfff6fffffffffeg18/7g18/bg29/bffff7ffffffdffff77g11/dg63/5g12/7fdg21/7fffff",
  "7g10/dffdg17/dff7fffffdffdbf9g17/7fffffdg25/bfafffffeg15/7fffffffff5f7g27/6g11/effffff",
  "fffdfd7dg21/dg51/9ffbdg25/efffffdg14/bg23/bffbfffffeffeffffffffeffeg20/dffefffffffdg24",
  "8/dg13/dfdfffffffdfffff9bg18/dffffbg10/bbg10/bg21/dg151/77ffffefffffff7fffffffff77g62/",
  "efff7fffffffff6g11/9g11/cg17/5g11/5g29/eg11/dg23/3g15/efefdg21/dffdg10/dg13/efefffdg29",
  "/dffeg22/dffdff7fdg33/dfddg38/dffdg17/dff7fffffffbfdfffffffff7fefffffffff7fefffeg17/5f",
  "ffffffbfffeg17/3g11/6fffffffafff6g13/"]

/-- Packed bitset 87 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask87 : Nat := sunMask% [
  "ffff5fbfffffdfffffag11/bg29/bffffbffffffdfffffffff7g11/5dffffffafffdffffffbg266/7g17/7",
  "7g23/7effff7g12/eg22/7g11/6ffff7f1fffffffff6effff6fffff5fffffebafff5g19/1g11/eg21/5fdg",
  "11/dfffffbfff7g127/ddfffffdfffffffffeffffffdg34/eabffffefffff5dg14/ef4dg16/bbg370/9fbf",
  "fffbffffff9fbfbg18/dg15/b9g10/bg24/ddg10/dg21/efffffefffff7f7g15/7g18/77fffffefeff7fff",
  "ff77g25/eg13/6fffffffdfffffffff66g10/5fdfffceffff57g23/6fffffeffffffdfffffefffffffffcf",
  "cg10/eg11/6g126/9dff8ff9cf66ffdffe3g10/abfff5g15/dg10/bg36/cff2g16/eg17/2fffff7g27/dg3",
  "7/efffffffffcg13/ag18/7g53/7g12/7g11/dg31/dfdg29/5g24/7g11/7fffff7g10/dg23/7ffffffffdb",
  "fdffbg14/7fffffdg25/3faffffbefffffffff7fffff7fffffffffdg13/7g15/6f7fffffffffeg48/efbg3",
  "6/bffbg26/efffff9g14/bfffff7g17/3ffbff3fbeff2fffff7fffffeg20/dffefffffffdg264/bfffbfff",
  "dfffffbg24/bg11/bg10/bg167/efffff77ffffeg18/7g23/6g52/eg11/8g11/8g17/5g53/dg23/3g15/ef",
  "eg51/eg25/eg12/eg22/dffdff7g77/dffdg17/dff7g123/"]

/-- Packed bitset 88 in the quad geo6r09pos x certificate. -/
noncomputable def certificateQuadGeo6R09PosXMask88 : Nat := sunMask% [
  "g16/dg17/dg17/dg12/bg16/7g11/5dg10/dffffffbg248/7g11/7fffff7g17/77g10/77dg10/7fffff7g1",
  "2/eg22/7g11/6ffff7f1fffff7fff6e5fff4fffff5fffffefafff7bg18/1fffffffffeg23/7fdg11/cffff",
  "fbfff7fffff6f5fffdfffffff7g15/dfdfff77g10/777g16/7g36/cg15/dfdfffff3g10/e7g29/5g17/eff",
  "fff5g15/ef4g519/efffff7f7g34/77fffffffff67ffffff7g29/efffffffff6g17/77g16/dfffff57g10/",
  "5g12/7g53/7g126/9dff9ff9df77ffdffe7g10/a9fff5g15/dffbfffffffbff3g33/cff2g16/ef3fffff7f",
  "ffffffff6f6fff7f7fffffbfff7ffdg10/7fdfff5fffffffff7g23/efefffffffcfff6fffffffffeg18/7g",
  "18/dg34/7ffffffdfffff7g11/dg31/dfdg29/5g12/7g64/7fffff5fffbf9g17/7g31/bfafffffeg25/7f7",
  "g11/7g15/6f7fffffffffeg48/efbg36/bffbg10/eeg14/efffffdg14/bg23/bffbffbfbeffeffffffffef",
  "feg20/dffefffffffdg262/dfdfffffdfdfffff9fdg17/dffffbg11/bg10/bg21/dg147/7fff77g12/7g10",
  "/7g23/6g38/efff7g21/dg11/cg17/5g11/5g65/3g15/efefdg21/dffdg12/dg11/efefffdg29/dffeg22/",
  "dffdff7fdg15/dg62/dg17/dff7fffffffbfffff3fffff7fefffffffff7fefffeg17/5fffffffbg21/3g11",
  "/6fffffffafff6g13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R09PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R09PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R09PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R09PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R09PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R09PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R09PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R09PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R09PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R09PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R09PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R09PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R09PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R09PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R09PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R09PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R09PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R09PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R09PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R09PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R09PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R09PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R09PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R09PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R09PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R09PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R09PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R09PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R09PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R09PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R09PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R09PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R09PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R09PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R09PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R09PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R09PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R09PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R09PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R09PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R09PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R09PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R09PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R09PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R09PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R09PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R09PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R09PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R09PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R09PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R09PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R09PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R09PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R09PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R09PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R09PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R09PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R09PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R09PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R09PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R09PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R09PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R09PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R09PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R09PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R09PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R09PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R09PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R09PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R09PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R09PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R09PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R09PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R09PosXMask73
private noncomputable def m70c0 : Nat := certificateQuadGeo6R09PosXMask74
private noncomputable def m71 : Nat := certificateQuadGeo6R09PosXMask75
private noncomputable def m72 : Nat := certificateQuadGeo6R09PosXMask76
private noncomputable def m73 : Nat := certificateQuadGeo6R09PosXMask77
private noncomputable def m74 : Nat := certificateQuadGeo6R09PosXMask78
private noncomputable def m75 : Nat := certificateQuadGeo6R09PosXMask79
private noncomputable def m76 : Nat := certificateQuadGeo6R09PosXMask80
private noncomputable def m77 : Nat := certificateQuadGeo6R09PosXMask81
private noncomputable def m78 : Nat := certificateQuadGeo6R09PosXMask82
private noncomputable def m79 : Nat := certificateQuadGeo6R09PosXMask83
private noncomputable def m80 : Nat := certificateQuadGeo6R09PosXMask84
private noncomputable def m81 : Nat := certificateQuadGeo6R09PosXMask85
private noncomputable def m82 : Nat := certificateQuadGeo6R09PosXMask86
private noncomputable def m83 : Nat := certificateQuadGeo6R09PosXMask87
private noncomputable def m84 : Nat := certificateQuadGeo6R09PosXMask88

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [54784, 40775, 22369, 54811, 75473, 49498, 164249, 54368, 75516, 246903, 100625, 91419, 22681,
    91458, 27575, 119891, 9227, 80281, 258488, 127154, 22655, 33628, 9286, 22509, 29958, 99536,
    129871, 130263, 83088, 152978, 50909, 83120, 30989, 9513, 63344, 22788, 31111, 75703, 103433,
    23004, 164302, 55089, 249173, 22737, 80256, 131699, 214909, 63667, 133629, 170184, 111856,
    83174, 86793, 173110, 37880, 104220, 76318, 185080, 537, 209118, 242845, 31203, 55294, 55627,
    155276, 55104, 31145, 163229, 242858, 82333, 76260, 252579, 120004, 23672, 27727, 241999,
    120569, 163078, 91549, 188601, 200170, 242940, 103984, 23820, 63802, 64513, 55717, 86304,
    31689, 137192, 23882, 52966, 104248, 830, 33678, 35369, 10994, 250422, 64140, 28780, 10498,
    183505, 146779, 76521, 23629, 224061, 191586, 219634, 91696, 250458, 31605, 146795, 213710,
    64403, 134082, 219538, 30081, 129482, 173101, 185138, 980, 38159, 41137, 101087, 236688,
    54059, 247046, 34476, 89355, 184643, 181380, 41353, 970, 31500, 240196, 83731, 83545, 160921,
    101427, 215170, 27868, 111563, 10443, 10043, 219662, 170387, 260706, 37628, 10331, 41091,
    32174, 75896, 76040, 76302, 131723, 104492, 63955, 253159, 202470, 65113, 267357, 297629,
    25246, 77228, 65023, 232654, 177189, 80629, 2167, 102591, 219730, 114190, 251118, 252789,
    336804, 114227, 101010, 220033, 41660, 103534, 252708, 134966, 90077, 28937, 231737, 181658,
    64957, 39295, 41713, 121948, 129614, 134999, 100025, 11865, 215332, 160607, 265774, 185854,
    176398, 117972, 159159, 242243, 215419, 30220, 23987, 221965, 181423, 303242, 25152, 153308,
    24397, 145871, 176466, 173750, 121306, 81254, 48521, 51454, 3488, 2083, 137727, 252822, 56480,
    221594, 42231, 131967, 181516, 33755, 247448, 128141, 232617, 49683, 127779, 252751, 92829,
    109940, 42307, 77428, 87444, 53149, 258651, 87465, 231757, 81374, 159227, 250957, 67650,
    138211, 201691, 177494, 235822, 25672, 198012, 320568, 48595, 122420, 24696, 128518, 263486,
    195380, 223753, 253119, 165823, 146047, 200958, 156654, 68822, 105793, 165914, 154423, 128620,
    85723, 173681, 3265, 2194, 155601, 102804, 33908, 243145, 92685, 163107, 252800, 144932,
    162712, 164918, 30413, 30108, 243474, 147000, 2720, 170728, 183617, 41728, 215364, 30259,
    101217, 252720, 137558, 112055, 58710, 253004, 135014, 232801, 249309, 207258, 203764, 241282,
    31937, 32315, 248972, 252918, 242359, 134249, 134256, 32009, 98945, 78354, 13504, 284593,
    307499, 159516, 3843, 52038, 253045, 252950, 154347, 166874, 43556, 122396, 195480, 114646,
    253226, 283111, 39559, 165745, 4044, 23800, 154379, 138272, 147695, 253348, 147699, 216093,
    118928, 278015, 132516, 51622, 305911, 29287, 42899, 192062, 248795, 171653, 253142, 77762,
    92469, 68865, 115581, 173309, 297565, 272948, 305270, 39123, 59136, 165111, 115604, 243749,
    143188, 197809, 101595, 252761, 307525, 105931, 207397, 191709, 185612, 58018, 14277, 58111,
    188735, 128242, 92316, 3587, 105323, 15374, 36327, 250467, 93741, 90185, 289265, 58328, 43497,
    250531, 105465, 191964, 53163, 205686, 306218, 115280, 51548, 253415, 171431, 129652, 253292,
    130558, 191984, 133761, 253329, 13704, 129542, 138311, 13730, 122554, 122605, 308878, 82663,
    156606, 67193, 341682, 276423, 166489, 256382, 253363, 106636, 43685, 300146, 310542, 176706,
    29394, 25046, 121605, 192253, 253173, 203151, 32343, 176575, 15346, 273003, 114532, 201679,
    105358, 4582, 85669, 171422, 161782, 53470, 198307, 78525, 121823, 32572]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [77906, 203917, 159736, 253483, 357521, 100439, 253535, 340439, 100110, 211114, 307603, 253545,
    359458, 311948, 334728, 118509, 330909, 350964, 87754, 244060, 253590, 52184, 364046, 32666,
    282411, 272520, 339853, 341709, 263613, 307673, 287429, 154534, 166986, 69603, 69618, 257233,
    253658, 171775, 53546, 257121, 204140, 148662, 253701, 258235, 359473, 44157, 211518, 198541,
    107277, 202795, 244324, 253765, 16266, 5319, 253785, 49087, 116449, 300785, 207952, 276663,
    139628, 44307, 297963, 280136, 107435, 249734, 351348, 253900, 220468, 16496, 253909, 346567,
    87882, 275784, 227620, 339281, 167449, 208154, 204307, 44470, 100503, 70423, 186598, 82810,
    342919, 313426, 347727, 216896, 355083, 139811, 220587, 113271, 268040, 160025, 353990,
    254010, 26168, 116933, 157242, 193207, 160043, 5863, 274563, 322265, 355338, 139980, 5893,
    355949, 208285, 254041, 254058, 70789, 103132, 153833, 254090, 157331, 304190, 217065, 359506,
    254175, 311640, 254218, 103177, 71119, 90746, 228082, 244823, 254255, 341245, 254300, 140206,
    213913, 71427, 334817, 358525, 359522, 204535, 26317, 26334, 6505, 309060, 276782, 341762,
    289535, 259452, 307918, 290617, 307929, 193606, 45450, 230217, 217393, 193648, 178968, 71759,
    279266, 157704, 334866, 128826, 71778, 303142, 344536, 167990, 217458, 300575, 145119, 281910,
    140523, 290713, 289658, 172093, 343245, 32945, 157865, 286959, 273765, 288125, 245039, 254495,
    145661, 72304, 270052, 254512, 72416, 196459, 302877, 295704, 262234, 18275, 263055, 145203,
    214189, 259793, 303528, 317694, 81865, 355364, 79471, 72541, 152950, 254598, 194037, 96058,
    248154, 264330, 254693, 228791, 18781, 79581, 308086, 141117, 308102, 308124, 254752, 96385,
    254768, 356715, 39907, 234112, 254831, 308149, 79679, 351778, 81918, 274088, 282515, 325028,
    158402, 19131, 46460, 282173, 50507, 284352, 254867, 179713, 308211, 311319, 125236, 254901,
    308266, 194234, 326397, 84947, 254947, 46808, 130733, 322948, 240701, 266356, 221088, 262572,
    213088, 347070, 361489, 260179, 96924, 254966, 125619, 150908, 255020, 255036, 308313, 96999,
    322610, 278935, 264644, 277464, 255094, 323975, 49244, 277493, 255130, 194392, 50520, 218372,
    61547, 218475, 255139, 158806, 73707, 61876, 332254, 351572, 306955, 218657, 189748, 255247,
    300052, 97530, 308336, 255260, 129820, 113354, 180312, 203519, 74082, 255308, 62295, 262987,
    287044, 175062, 169416, 119559, 86756, 286586, 335416, 97838, 74434, 151320, 308468, 255450,
    301858, 110922, 319794, 255468, 255487, 194770, 21206, 255494, 272187, 255514, 49310, 255526,
    301895, 308485, 62748, 357648, 151582, 278379, 180799, 255616, 339079, 357351, 180825, 264972,
    274430, 240004, 260620, 250752, 255744, 327058, 21778, 255798, 248581, 349792, 255839, 255846,
    200759, 255868, 296907, 326324, 358286, 195076, 296375, 343796, 169759, 240110, 344775, 47953,
    338587, 308602, 88836, 75151, 62811, 144106, 129247, 278584, 352085, 126742, 293060, 40226,
    272792, 142901, 126858, 311010, 248890, 200120, 195200, 62980]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [38260, 3, 35, 75439, 90912, 27467, 29829, 75452, 9139, 89, 22465, 82074, 75396, 65, 9076,
    40836, 127002, 82156, 158868, 209093, 27502, 257567, 119825, 38284, 55022, 63134, 412, 214854,
    109539, 30992, 55334, 232518, 50224, 83285, 203306, 346207, 155099, 250776, 63743, 241051,
    252536, 85365, 314, 708, 9838, 63641, 34202, 55077, 38376, 55579, 99673, 10486, 22612, 23614,
    91577, 10552, 23139, 55303, 155530, 342, 1597, 275103, 257546, 76171, 258182, 64585, 236739,
    120842, 80409, 51666, 50929, 1149, 251604, 98590, 55791, 23352, 1419, 22898, 104374, 257064,
    109728, 164223, 226333, 66549, 261877, 261849, 186137, 121011, 220215, 1645, 30149, 55734,
    10174, 111580, 120406, 241185, 41317, 76443, 91925, 170522, 236598, 65326, 86069, 65786,
    65392, 170448, 121405, 282976, 130435, 42203, 51826, 56998, 58005, 283028, 189018, 192269,
    85634, 42434, 3624, 43398, 4546, 78342, 113883, 87276, 258793, 32429, 58908, 67901, 287275,
    53445, 122506, 211385, 87625, 52134, 122814, 94096, 30548, 283048, 59108, 323275, 293230,
    181902, 220385, 163670, 353064, 309888, 256588, 178752, 131261, 123683, 17551, 264248, 17593,
    190811, 323747, 132961, 257797, 348855, 46778, 8507, 26807, 258309, 322587, 8753, 317893]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 85308, 63220, 119870, 31024, 119927, 40903, 75550, 30971, 88731, 27600, 86273, 9923,
    236152, 134827, 105086, 184886, 104139, 89540, 104550, 25210, 155081, 48722, 171362, 177547,
    101809, 176632, 3174, 272971, 146114, 256622, 157468, 268478, 19050, 286978, 19379, 46725,
    260174, 141738]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 85308, 30941, 63220, 22350, 196713, 249212, 219453, 34746, 9923, 109572, 9471, 134827,
    105086, 191616, 28734, 104514, 112246, 89540, 25210, 185909, 155081, 248986, 101798, 145552,
    144721, 3174, 196653, 157470, 6753, 268478, 263123, 96676]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 85308, 231396, 22923, 196713, 119871, 120391, 34746, 256880, 75550, 219453, 236152, 105086,
    104139, 63339, 134827, 28734, 104514, 89540, 54577, 25210, 249340, 11676, 155081, 170707,
    119155, 138112, 101809, 145552, 176632, 118432, 146114, 256622, 157468, 18291, 263123, 19050,
    46725]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [40274, 30941, 27472, 63220, 63214, 246917, 219453, 109572, 9923, 120289, 236152, 184886,
    226093, 80310, 112246, 10240, 249219, 104550, 191616, 272840, 290434, 226821, 80719, 135207,
    48722, 43579, 176632, 144721, 145619, 19050, 286978, 326312, 305885, 214765, 362852]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 43, 235618, 75439, 40274, 52, 29825, 75452, 22350, 75396, 52751, 29847, 33555, 119825,
    22809, 33569, 103794, 98436, 249193, 75731, 219453, 100777, 252536, 54567, 35297, 49588, 412,
    314, 53924, 9423, 55334, 54840, 98430, 34285, 242823, 34746, 237272, 10486, 84058, 163436,
    206315, 34202, 197656, 249212, 28090, 131055, 10229, 23614, 52560, 297606, 226136, 82313,
    89330, 202462, 120458, 164752, 112246, 171000, 10240, 22908, 100912, 85889, 28734, 51117,
    40462, 35615, 170497, 109728, 82379, 159059, 156036, 114192, 159381, 2228, 65392, 261849,
    185909, 249340, 252687, 80490, 55959, 76838, 111249, 165173, 77247, 1741, 203321, 161078,
    102820, 3330, 12121, 34375, 66549, 163320, 120843, 65820, 164949, 121404, 250309, 34914,
    250913, 186177, 241332, 88502, 33995, 84214, 198225, 14469, 31992, 43398, 4546, 248986, 57407,
    171324, 147618, 130379, 53445, 114964, 114993, 32157, 80748, 89398, 91903, 164787, 11163,
    219969, 266932, 175596, 54644, 87007, 261833, 56693, 3348, 130426, 164223, 226333, 120897,
    128060, 121319, 120818, 266712, 51826, 152781, 36246, 122134, 24588, 119155, 36295, 196820,
    145943, 3624, 200241, 43391, 81453, 87276, 68554, 2867, 144530, 30464, 13564, 67901, 175746,
    128459, 115301, 59032, 148126, 112844, 43589, 249388, 253425, 166407, 191732, 156353, 53226,
    181624, 136763, 115556, 4237, 261942, 122814, 121883, 99805, 57582, 176735, 77875, 25973,
    25990, 220385, 249530, 160770, 216267, 341015, 235141, 359588, 148423, 139565, 154576, 5180,
    244241, 244257, 259092, 308937, 295307, 360058, 317540, 307749, 294920, 212183, 256476,
    116446, 330369, 256486, 5432, 148956, 217033, 70858, 217047, 140004, 300400, 217073, 256588,
    268088, 271527, 196653, 298525, 84908, 245289, 347858, 256707, 314564, 258281, 212981, 179637,
    217952, 150600, 296004, 250060, 229036, 141416, 256773, 229252, 281131, 362852]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [38260, 90912, 30941, 89, 246919, 38284, 9076, 40838, 214841, 103763, 127002, 196713, 65, 22533,
    203306, 63214, 82156, 91577, 214854, 63220, 209123, 38376, 250776, 241051, 63134, 63339,
    22923, 109572, 708, 63643, 104374, 64585, 158868, 9471, 134827, 99673, 191616, 121011, 51666,
    25075, 1597, 222219, 120406, 232153, 89994, 257078, 207238, 170448, 155081, 56998, 13239,
    101676, 211385, 290185, 3174, 323275, 163670, 132649, 178752, 345501, 190811, 26647, 258402]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [30941, 90912, 98, 246919, 40838, 214841, 202226, 242783, 22826, 91561, 120084, 48246, 83535,
    243119, 117783, 35534, 226073, 209123, 103960, 55055, 109572, 91511, 33842, 246959, 63339,
    127315, 200883, 11047, 64177, 22923, 63643, 51145, 33865, 134827, 104922, 28358, 104514,
    37895, 176304, 117900, 117950, 77287, 66504, 191616, 154262, 42137, 91982, 68642, 28380,
    24292, 243062, 23352, 55755, 23050, 164683, 55902, 31448, 23403, 196601, 77208, 89738, 225737,
    299527, 131841, 251726, 191844, 130332, 247168, 197014, 143211, 198244, 256326, 242372, 93188,
    138585, 209313, 135288, 78451, 25754, 42811, 166933, 211385, 68812, 53519, 248807, 57606,
    32132, 37749, 198417, 249636, 244180, 154563, 353426, 16232, 161136, 345501, 18291, 26647,
    248122, 217851, 214267, 330195, 279555, 205225]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [90912, 9076, 98, 89, 65, 22533, 127002, 119871, 214841, 38284, 231396, 38376, 103763, 63339,
    119721, 82156, 35534, 196713, 91577, 63220, 91561, 203306, 243119, 55055, 54340, 127315,
    22923, 250776, 28127, 33865, 64252, 241055, 28358, 25075, 64177, 91925, 23725, 27628, 63643,
    80559, 38566, 24292, 176304, 99673, 153560, 92574, 117950, 154262, 121011, 134827, 10552,
    1149, 30149, 120406, 257064, 103465, 31448, 184638, 89638, 89738, 102597, 105013, 109928,
    89994, 257078, 1916, 207238, 155081, 56998, 283028, 15283, 13239, 43295, 43332, 115220,
    154316, 143211, 256326, 49700, 78451, 209368, 166451, 166933, 290187, 323275, 285358, 69380,
    37749, 342297, 198417, 209473, 44181, 308957, 16232, 313902, 257180, 132649, 212383, 345501,
    190811, 18291, 217851, 250993, 46524, 46778, 258402]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [30941, 89, 163200, 246919, 65, 27472, 40838, 22529, 38284, 90932, 235659, 38376, 63504, 242783,
    63214, 203306, 75782, 48246, 99564, 63220, 82156, 246959, 257024, 117783, 49532, 226073,
    23112, 120289, 209123, 54340, 91511, 33842, 708, 200883, 158868, 109572, 9471, 309318, 1349,
    10174, 176304, 63643, 104922, 38566, 30149, 31448, 99673, 89951, 226227, 77287, 66504, 191616,
    42137, 91982, 105399, 144721, 11045, 51666, 1597, 104975, 23352, 1419, 104374, 120406, 241185,
    23403, 102597, 105013, 185490, 1856, 261877, 251726, 247168, 203732, 203753, 98912, 279823,
    197014, 37644, 99782, 98750, 166933, 211385, 323275, 249537, 37749, 36529, 249636, 110555,
    313898, 132649, 345501, 26647, 330195, 248297, 130715, 125329, 260080]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38260, 3, 75439, 90912, 75452, 89, 22350, 65, 22465, 82074, 103763, 231396, 82156, 9076,
    257567, 38284, 27502, 119813, 127002, 40830, 119871, 63134, 9499, 143018, 214843, 214820,
    22923, 242786, 91437, 412, 38376, 55334, 242823, 214854, 33555, 314, 34746, 196713, 100722,
    170171, 120391, 33569, 249193, 50789, 100672, 9419, 50224, 250776, 91577, 151962, 10486,
    35323, 219453, 252536, 38306, 27799, 64252, 34202, 9838, 170080, 203306, 63643, 25075, 23614,
    241055, 99673, 275095, 207, 129416, 249212, 23738, 22533, 63339, 22612, 256880, 214967,
    131055, 28127, 134827, 105086, 10552, 109728, 23139, 41281, 153560, 207238, 137473, 186137,
    121011, 155081, 28734, 80754, 50929, 1149, 30149, 10174, 1419, 111572, 41317, 257064, 89994,
    164223, 163320, 257375, 120977, 3516, 92201, 196632, 56998, 303654, 104514, 89398, 34860,
    100912, 230885, 231685, 91925, 82379, 257578, 65326, 78071, 130426, 226333, 266339, 66549,
    86069, 25210, 207126, 65392, 261849, 185909, 249340, 181428, 3532, 252332, 283028, 185638,
    189018, 143321, 101676, 85634, 34914, 250913, 226409, 241332, 42434, 43398, 248986, 30464,
    101798, 145552, 209368, 249388, 119768, 256363, 90320, 99007, 81526, 106674, 100073, 290185,
    4237, 122814, 24935, 114964, 77824, 283048, 113037, 176735, 323275, 220385, 309449, 228039,
    309888, 132649, 256588, 351872, 345501, 123683, 17551, 17593, 190811, 18291, 197335, 140853,
    152825, 257797, 258281, 46524, 46778, 152635, 196908, 319685, 252407, 309504, 286361, 264735,
    229252, 237534, 281131, 176134]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16, 35, 90900, 40838, 55022, 85308, 103794, 232518, 119825, 104139, 55579, 37299, 708, 29829,
    75550, 1597, 22898, 155530, 231705, 236152, 90954, 80490, 89540, 56034, 54577, 258418, 87034,
    101545, 261877, 57786, 11676, 35760, 138112, 32429, 101809, 53445, 94096, 155987, 118432,
    132961]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22434, 52, 52751, 29847, 103794, 119825, 54840, 243119, 163436, 22809, 38348, 89253, 29825,
    229978, 131586, 91441, 98459, 127315, 154262, 11676, 276375, 155909, 32157, 111939, 80748,
    80490, 112246, 120406, 10854, 258418, 87034, 249462, 337688, 101545, 272904, 121319, 164949,
    191892, 36295, 3624, 249350, 51521, 101809, 130379, 53445, 132108, 249403, 78581, 181624,
    155987, 14095, 212383, 186852, 271527, 196653, 7426, 217851, 256707, 250993, 285003, 350861]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [90900, 80207, 85308, 52, 52751, 103794, 37299, 29825, 231174, 104139, 243119, 63118, 98459,
    38348, 708, 55806, 54577, 163300, 48214, 111939, 151935, 90954, 129455, 154260, 11676, 155909,
    32157, 91441, 127315, 229978, 127349, 55934, 55840, 258534, 258422, 87034, 82592, 101545,
    272904, 66618, 192269, 191892, 279309, 36295, 196234, 181596, 87497, 58838, 32429, 51521,
    101813, 130379, 249403, 118340, 238225, 78581, 211418, 110322, 14095, 118432, 344082, 212383,
    186852, 288201, 278828, 7426, 250993, 289849, 334123, 174784]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 30941, 63220, 40838, 85308, 29825, 109539, 22809, 232518, 75396, 75550, 708, 119825, 1597,
    22898, 155530, 120843, 32157, 80490, 112246, 98590, 249219, 120406, 56034, 76171, 82592,
    261877, 170448, 131951, 51826, 192269, 3624, 78342, 32429, 13564, 130379, 53445, 94096,
    163670, 196653, 132961, 250060]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 43, 235618, 75439, 40274, 27467, 29829, 30941, 89, 75452, 27472, 22350, 75396, 65, 40789,
    163200, 49465, 40836, 109539, 82074, 50734, 246919, 119825, 33573, 38284, 219453, 99564,
    63134, 48246, 63220, 54567, 158868, 242783, 63214, 252536, 75782, 38376, 9423, 257024, 203306,
    35567, 232518, 708, 63743, 63177, 209123, 49532, 214951, 63643, 9923, 76453, 109572, 9471,
    342, 88703, 197656, 120458, 99673, 80310, 240887, 111580, 83363, 120289, 112246, 39150, 30149,
    297606, 184882, 10486, 40407, 11045, 51117, 251604, 10174, 23352, 1419, 241185, 23680, 23610,
    236598, 76171, 114192, 89951, 200883, 104922, 1597, 28411, 22908, 104374, 120406, 170497,
    85889, 170522, 85580, 88969, 77233, 77979, 226227, 77287, 66504, 191616, 1856, 131951, 261849,
    121404, 189018, 186177, 110042, 14471, 144721, 30548, 77147, 38566, 80490, 51666, 98590,
    222219, 249219, 75830, 91903, 41389, 76443, 257056, 56034, 104550, 23139, 82379, 203660,
    105013, 28859, 54644, 2306, 261833, 66549, 1916, 261877, 186137, 103567, 130332, 138390,
    241621, 135146, 226821, 103580, 13342, 24588, 98912, 279823, 2764, 37644, 143368, 99782, 2867,
    258793, 119189, 57452, 148040, 109960, 42612, 177366, 220215, 177616, 53445, 66961, 207288,
    275135, 211385, 24123, 53226, 99064, 114993, 323275, 293230, 163670, 257946, 341015, 249590,
    15698, 281821, 204079, 154576, 341643, 220420, 212183, 16283, 257445, 212204, 313898, 140073,
    132649, 345501, 44957, 196653, 283306, 329547, 95991, 72633, 258281, 330195, 335336, 248297,
    200544, 346117, 256735, 240668, 325541, 179625, 130715, 283793, 353511, 150600, 348855, 96676,
    260080, 262083, 79849, 338385, 297117, 255186, 355406, 362852]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [38260, 9139, 55022, 37837, 127060, 257567, 214854, 22465, 235663, 55077, 50224, 155099, 9721,
    275103, 265293, 63626, 51315, 10552, 56061, 103465, 257546, 64585, 226093, 203220, 55734,
    10240, 55880, 155750, 11205, 250913, 251072, 43398, 54126, 52134, 155992, 165130, 220385,
    59216, 353064, 145619, 190811, 132961, 153846, 46886]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [127060, 37837, 103794, 235663, 33710, 412, 29847, 249193, 34285, 98436, 98430, 226073, 76108,
    49543, 76137, 237272, 53924, 309318, 226043, 34202, 119927, 55077, 34746, 23112, 91511, 28734,
    10552, 104975, 10240, 100912, 202462, 185909, 80719, 3076, 84058, 80748, 63994, 265293,
    185879, 87007, 155750, 83665, 272840, 250913, 152077, 248986, 105399, 191732, 156353, 220385,
    258117, 317540, 261993, 251321, 271527, 179191, 309295, 239471, 46886]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [38260, 9139, 55022, 257567, 214854, 235659, 50224, 29847, 22465, 55077, 155099, 9721, 275095,
    34202, 98436, 412, 34746, 121011, 91577, 28734, 10552, 103465, 64585, 34914, 84058, 226136,
    185909, 120977, 282976, 56998, 250913, 213793, 43398, 248986, 87512, 13564, 294875, 52134,
    220385, 353064, 178752, 271527, 190811, 132961, 152825, 153846]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [9139, 126976, 55022, 37837, 127060, 75494, 127075, 119840, 29847, 103794, 249193, 98436,
    214699, 232004, 55077, 49543, 103465, 119927, 235663, 76108, 155099, 63626, 23112, 10552,
    51315, 226043, 164612, 158858, 50764, 214854, 85520, 91511, 34787, 309318, 104975, 104324,
    275103, 203867, 90945, 83306, 24256, 155248, 203220, 10240, 63994, 232153, 56061, 83475,
    265293, 219949, 155750, 83665, 272840, 103537, 80719, 152077, 251072, 147914, 128318, 105399,
    176971, 49996, 191732, 283058, 220399, 258117, 309635, 361643, 59217, 271527, 309295, 239471,
    27060]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [75396, 52, 54784, 82018, 75439, 80212, 27593, 40292, 54368, 75605, 80281, 50909, 160461, 9288,
    22509, 242810, 22809, 83120, 222159, 22490, 219453, 48214, 232092, 100777, 242783, 99536,
    104110, 164328, 209101, 54937, 49482, 91511, 242821, 34746, 27620, 85428, 214909, 22737,
    33643, 235952, 103433, 34836, 214893, 53924, 435, 111940, 226075, 537, 170051, 164388, 242835,
    133625, 109598, 225664, 9598, 271068, 242953, 242981, 137242, 170160, 153122, 242889, 119707,
    9740, 478, 50823, 242858, 219518, 160492, 188683, 10043, 76838, 24292, 23591, 113793, 50934,
    1413, 91903, 164683, 219625, 10084, 101100, 37903, 30139, 188688, 83344, 35592, 1035, 64034,
    48343, 83382, 243045, 155296, 197431, 130387, 243062, 55989, 64177, 209123, 100881, 243091,
    64440, 76302, 223554, 86701, 83306, 23820, 89330, 75826, 76040, 183178, 64217, 247012, 163300,
    31643, 84089, 23352, 104424, 11114, 55902, 23403, 55468, 10731, 146839, 82313, 80754, 155276,
    164730, 91815, 10498, 195262, 243078, 28360, 34319, 35343, 89374, 103488, 84058, 159327, 2649,
    181429, 112334, 221536, 92654, 171069, 160628, 161092, 243290, 56310, 166092, 121319, 83665,
    152759, 207133, 154127, 53351, 91968, 56835, 155197, 51424, 57786, 293831, 25261, 11205,
    120977, 155591, 37925, 134991, 200835, 161583, 121950, 215547, 170764, 77208, 243229, 243233,
    251118, 311118, 321796, 202470, 266932, 243130, 2296, 3348, 38796, 241542, 211983, 207191,
    98675, 146581, 131153, 2405, 220033, 41660, 83492, 87394, 2041, 120843, 243468, 137389, 89117,
    224417, 87438, 48691, 114412, 64975, 38988, 185553, 202587, 11908, 114269, 243359, 243209,
    81349, 200269, 58278, 226577, 152157, 32440, 128459, 66920, 243628, 335499, 243818, 77788,
    156540, 165914, 24965, 14095, 166669, 85723, 25990, 14135, 155218, 207038, 65704, 11567,
    240327, 162666, 176414, 191838, 243455, 243327, 215717, 133740, 65458, 98707, 128141, 12389,
    183617, 243513, 81320, 197740, 121171, 243158, 243365, 92860, 153480, 77033, 36280, 24588,
    36291, 145943, 115231, 143211, 31992, 243568, 13418, 222446, 118208, 237952, 14535, 58328,
    210202, 181760, 57407, 138197, 224881, 83891, 58441, 171352, 159516, 90262, 135041, 51526,
    243638, 152214, 243909, 200373, 135288, 25740, 181792, 209358, 42680, 106403, 222491, 53198,
    91133, 42704, 166407, 291025, 105619, 29262, 243395, 89041, 173608, 315170, 166569, 118407,
    166622, 115573, 207337, 24935, 92501, 39113, 243749, 14149, 32132, 215959, 247346, 41742,
    309696, 138042, 267538, 240368, 189029, 249309, 127865, 93068, 232631, 222425, 13346, 243541,
    203151, 147935, 3638, 161680, 198244, 250477, 81439, 222449, 118224, 68581, 68628, 111695,
    258853, 159273, 29212, 253300, 88547, 147403, 308878, 309722, 13807, 156619, 253115, 78616,
    67204, 93265, 123166, 87654, 138751, 283150, 28659, 114830, 211402, 67303, 92454, 13939,
    66353, 156509, 177172, 12863, 166605, 173309, 220374, 48971, 147759, 48993, 183207, 2349,
    131994, 122021, 135110, 306162, 231800, 2867, 144540, 173878, 161782, 135299, 28602, 110251,
    25754, 153816, 68785, 200406, 112896, 24123, 77612, 68812, 216093, 52123, 14916, 143266,
    24826, 171646, 15716, 244060, 52184, 244070, 325948, 113102, 244111, 241761, 263520, 262779,
    297230, 207735, 139458, 111389, 251917, 307673, 206645, 5148, 69671, 256400, 244234, 69697,
    244241, 244261, 16067, 16101, 197072, 259111, 342305, 167131, 356637, 16232, 107277, 307742,
    355890, 359227, 285703, 244310, 16266, 300782, 26061, 313902, 263776]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [351647, 361643, 116582, 244421, 336209, 315346, 189968, 44424, 244454, 330994, 16786, 202188,
    244505, 296651, 167552, 81724, 327706, 167660, 149264, 363924, 233438, 157170, 313906, 268040,
    244575, 244579, 29448, 167806, 247810, 44752, 333595, 244630, 208285, 203498, 157301, 103132,
    59217, 244677, 195696, 95066, 240607, 32871, 190663, 244720, 182257, 32895, 212401, 17328,
    163840, 350174, 143489, 244821, 268195, 71253, 6261, 238868, 307847, 193342, 342196, 196643,
    268232, 45076, 251389, 358733, 268315, 45191, 26317, 359266, 328862, 149724, 309060, 45270,
    193416, 281841, 261069, 359284, 360669, 6811, 276836, 244917, 157629, 312759, 143652, 149867,
    53650, 209669, 221684, 102041, 310006, 351511, 284280, 244970, 290515, 357567, 72185, 335741,
    99322, 245039, 95712, 275518, 278828, 88012, 280687, 259727, 245075, 245116, 39852, 46028,
    245225, 310063, 245253, 323748, 60131, 310064, 7647, 26677, 301178, 248120, 81865, 245289,
    79471, 245305, 273863, 217851, 18427, 32970, 324994, 18462, 190881, 245338, 323762, 158177,
    189609, 72681, 268942, 245455, 179391, 254695, 245462, 245500, 310131, 259891, 273980, 354472,
    269095, 141135, 254768, 228859, 179514, 60859, 245606, 310191, 245651, 240663, 79675, 269226,
    18965, 240681, 81914, 245701, 8090, 179637, 46429, 359325, 61287, 280787, 282169, 311304,
    357208, 19223, 174719, 201972, 310255, 279536, 264536, 134036, 265604, 318372, 260080, 26738,
    26762, 312831, 225523, 260100, 144193, 245727, 8552, 332737, 222108, 205045, 310263, 288338,
    187587, 172971, 182653, 311336, 73434, 19795, 97018, 277442, 245868, 83055, 205170, 169133,
    347384, 194392, 191027, 33202, 298996, 61826, 256846, 169308, 61904, 324017, 73805, 300168,
    269460, 79949, 195944, 319105, 319073, 229336, 73909, 246149, 246220, 62270, 246245, 62312,
    347146, 351482, 97591, 142055, 246288, 191177, 246316, 286547, 97646, 237842, 20688, 246326,
    180430, 20747, 189875, 252226, 142114, 33394, 328961, 310393, 246341, 62502, 246373, 255392,
    246389, 328114, 310415, 282365, 246411, 175062, 108496, 169487, 110880, 37054, 289105, 21142,
    308468, 279600, 328978, 234653, 133289, 47594, 318642, 62726, 277736, 246557, 117427, 301516,
    47659, 199711, 288832, 199749, 246587, 108864, 339079, 199767, 250727, 264986, 246598, 180846,
    111797, 180876, 52437, 21639, 265055, 349092, 246780, 109317, 126721, 175337, 356157, 246820,
    27403, 211293, 246842, 310859, 131034, 133572, 169923, 109464, 246853, 118859, 229905, 229938,
    310515]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 29825, 40775, 40274, 80193, 22350, 103794, 258492, 22369, 98415, 29847, 49496, 34202,
    33555, 22565, 249193, 119949, 127150, 54840, 55089, 48246, 35297, 201535, 83535, 49588,
    164300, 54567, 23004, 109572, 318463, 80244, 86771, 34285, 230840, 83161, 75703, 55188,
    146680, 98436, 200170, 131055, 51145, 10229, 87095, 219566, 103905, 120256, 246959, 145488,
    28734, 23050, 55426, 89398, 100912, 249219, 170497, 109728, 237272, 240210, 40462, 10886,
    206069, 86304, 101437, 27740, 171000, 55755, 202462, 219662, 839, 163436, 28090, 118008,
    37343, 252687, 88873, 36112, 87362, 76137, 197656, 249212, 64602, 41137, 10240, 27878, 247044,
    104473, 55881, 109976, 52966, 181312, 31477, 31654, 56821, 43165, 92811, 99805, 32157, 41101,
    23240, 82379, 80496, 76685, 76521, 155601, 258603, 170609, 221558, 51454, 65429, 51826, 98691,
    104863, 11865, 127815, 209276, 241332, 14617, 248986, 3708, 210641, 58469, 119207, 147618,
    173580, 170785, 211373, 121883, 93411, 77875, 57606, 135381, 77906, 80748, 91011, 104975,
    103992, 170362, 76260, 31448, 82229, 237876, 265343, 92030, 102591, 165173, 165214, 219969,
    114227, 146901, 262267, 128020, 256271, 2532, 1976, 2554, 175661, 146601, 120818, 249340,
    243328, 42254, 207145, 105063, 109800, 11364, 84155, 11395, 166769, 247168, 144963, 13164,
    200238, 234928, 2764, 101732, 81453, 58826, 289265, 242372, 36054, 138585, 202674, 84227,
    166812, 262551, 13564, 24617, 101798, 68612, 43556, 87336, 59032, 171471, 129652, 4034,
    198307, 249388, 78525, 191732, 181624, 4237, 89897, 114993, 247669, 24254, 129715, 159660,
    164752, 80490, 55959, 309620, 80604, 117900, 113841, 92591, 309674, 87007, 225737, 171098,
    207214, 252987, 137465, 261849, 121404, 243474, 128149, 57891, 263249, 42307, 236008, 118076,
    65594, 58694, 104902, 166293, 203236, 337506, 137849, 132410, 248972, 252918, 43324, 222571,
    13380, 14471, 3624, 36327, 14510, 181596, 247577, 36041, 118283, 145013, 58536, 148126,
    165732, 195488, 68172, 53226, 81589, 15137, 15575, 170975, 309417, 37749, 116078, 343085,
    320407, 90595, 353426, 276633, 317540, 330453, 306405, 139593, 212183, 16386, 249721, 249734,
    342388, 139917, 160848, 237822, 217033, 70858, 316902, 217073, 265551, 359902, 212439, 103177,
    251323, 204462, 299765, 135449, 210353, 209621, 306676, 217735, 289736, 7578, 179164, 322519,
    310588, 356471, 124483, 268743, 250993, 124732, 296707, 60567, 337277, 60887, 250016, 61096,
    168547, 223090, 301212, 199147, 84947, 250060, 8630, 141416, 274125, 344913, 97157, 235592,
    353341, 47262, 314258, 262866, 187892, 189786, 229371, 327960, 203519, 269561, 20502, 250150,
    126261, 129084, 74406, 314856, 47454, 74449, 126316, 126330, 250240, 126591, 274405, 29659,
    246784, 40226, 151840, 85290]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [75473, 52751, 27472, 75452, 127315, 33569, 30989, 33842, 91458, 29958, 119825, 22788, 22681,
    75512, 98430, 91419, 129871, 131699, 397, 185138, 27575, 117783, 83174, 104492, 109667, 23112,
    160921, 10256, 10199, 33865, 120218, 980, 75731, 55055, 11047, 249173, 252536, 260706, 241199,
    85889, 163078, 103960, 243119, 81287, 137007, 53491, 200883, 23610, 250458, 10956, 10414,
    253159, 43099, 65682, 242243, 24342, 66504, 134966, 163473, 25273, 181516, 11331, 226464,
    205684, 195380, 90445, 165133, 24225, 104922, 80559, 105082, 83731, 215170, 75896, 37628,
    56178, 164787, 2194, 147069, 215419, 33908, 261833, 131799, 130426, 191630, 147239, 36190,
    252708, 25246, 155081, 247423, 170728, 39295, 247165, 57105, 285192, 14220, 159227, 253004,
    98721, 3587, 58318, 176959, 278694, 57452, 272871, 283111, 165759, 253292, 200399, 68136,
    42811, 32572, 305270, 176735, 115604, 67575, 15776, 107173, 198417, 154563, 253658, 53544,
    148662, 295307, 53581, 79086, 193207, 233453, 139980, 268088, 123518, 44970, 254540, 206866,
    358571, 258281, 130715, 19163, 335803, 240701, 145802, 50069, 251424, 251032, 47422, 335416,
    318120, 269757, 137107, 117492, 108891, 126742, 206181]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [54774, 27473, 219417, 178, 54899, 48196, 33629, 100670, 27552, 33842, 127284, 127272, 50235,
    260, 91419, 29958, 397, 127315, 113820, 37649, 55219, 119887, 235928, 23112, 55741, 10174,
    55841, 22624, 55055, 55607, 250452, 111986, 10756, 3813, 39742, 11047, 32174, 10256, 76330,
    10199, 219576, 183504, 92574, 112341, 147069, 31726, 101545, 43123, 201615, 220096, 11331,
    53403, 39345, 103580, 92357, 270958, 58838, 131431, 226478, 40546, 195541, 305270, 135352,
    200883, 104922, 80559, 260731, 23672, 37594, 1628, 10869, 170388, 56178, 164027, 52830,
    154222, 98653, 185475, 24342, 236561, 152038, 53284, 171124, 2396, 191630, 192110, 128039,
    197933, 51232, 155081, 222534, 50373, 85609, 247142, 39295, 64988, 52808, 65560, 175708,
    197882, 183640, 14220, 284519, 98721, 130521, 258779, 316781, 135188, 279812, 32343, 207450,
    84201, 226907, 4518, 43398, 58318, 221832, 121697, 101337, 138938, 165680, 4292, 90445,
    115604, 25973, 67575, 267688, 321664, 15776, 36528, 110449, 111226, 139383, 227390, 363063,
    81776, 299719, 44935, 59640, 178866, 123677, 163020, 271910, 273932, 124968, 132994, 61026,
    141164, 19163, 96602, 154941, 61193, 298677, 26988, 163984, 9018, 260230, 358450, 251032,
    20513, 255453, 359399, 142918]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [54774, 90912, 75473, 37830, 52751, 27473, 75452, 127315, 119871, 127284, 54899, 48196, 100670,
    33569, 38333, 27575, 131582, 29891, 91419, 22681, 98430, 113820, 163069, 196713, 55182,
    127272, 203297, 163284, 120218, 55219, 81036, 81071, 109667, 134114, 37649, 55055, 3813,
    22655, 252536, 160921, 104951, 23672, 183504, 92574, 98653, 4356, 101545, 146475, 11331,
    121130, 253004, 191892, 226464, 123004, 248742, 195541, 305270, 90445, 165133, 293930, 215170,
    37594, 10869, 219576, 250937, 164787, 2194, 43099, 104625, 185475, 147069, 24342, 323028,
    130426, 87034, 86385, 162712, 154295, 133721, 196632, 56417, 152119, 137774, 220096, 247142,
    247165, 57105, 14220, 279812, 51933, 43398, 58318, 131431, 221832, 177494, 205686, 121697,
    154367, 14715, 114646, 25973, 67575, 282544, 295307, 363063, 295049, 299719, 343767, 59640,
    261569, 206866, 358569, 18511, 294309, 258281, 19163, 96602, 61193, 163984, 251032, 318120,
    269757, 75234]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [54774, 27472, 75452, 178, 33569, 33629, 235645, 27552, 33842, 119887, 158868, 50235, 130031,
    75512, 29958, 119825, 38407, 397, 113820, 183242, 120526, 75731, 252536, 55219, 23112, 85889,
    980, 10174, 55841, 56031, 23441, 249173, 37649, 200883, 76387, 3813, 32174, 10256, 10199,
    222235, 37594, 23610, 250452, 154222, 117951, 127727, 134966, 220096, 181516, 247142, 131192,
    184229, 121130, 39345, 103580, 249487, 205684, 40546, 24225, 91154, 104922, 11047, 51117,
    215170, 55607, 241199, 76370, 10869, 219578, 56178, 64769, 164787, 164027, 184624, 185475,
    66504, 261833, 152038, 2396, 191616, 128039, 173750, 36190, 197933, 103537, 25273, 56972,
    39295, 64988, 52808, 175708, 197882, 183640, 284519, 98721, 135025, 258779, 316781, 226907,
    4518, 105399, 211083, 131431, 68566, 278694, 57452, 101337, 68642, 114646, 165680, 90445,
    176735, 58652, 115604, 25973, 15776, 110449, 154563, 253658, 314677, 363063, 17319, 59420,
    44935, 59640, 254566, 206866, 258281, 33015, 132994, 130715, 19163, 154941, 61193, 254866,
    205001, 26988, 50069, 260238, 352160, 318120, 142918]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 54774, 40775, 246890, 35277, 80193, 52744, 22350, 219417, 100666, 178, 27552, 91413, 98415,
    119873, 22861, 22369, 55027, 169970, 30944, 29958, 33629, 85352, 200155, 33555, 109572, 54567,
    50815, 235928, 48196, 119949, 98467, 260, 9618, 246965, 27695, 37649, 113820, 55219, 76318,
    63563, 38353, 80244, 23004, 22565, 54956, 9840, 120004, 127272, 34527, 164512, 34285, 55446,
    64107, 91659, 120256, 120458, 129517, 235732, 202434, 41137, 246959, 135060, 55841, 87095,
    50410, 27902, 131372, 206068, 31477, 248695, 22624, 98436, 55741, 76346, 247062, 23264,
    109976, 64556, 118008, 37343, 104138, 32174, 55607, 101117, 98597, 10869, 170388, 82229,
    82379, 64478, 176783, 260881, 278694, 102264, 156270, 104951, 10174, 23672, 1628, 219576,
    219662, 31654, 221558, 3813, 210641, 262551, 57452, 13564, 41797, 166863, 25722, 105818,
    185813, 39742, 195541, 114964, 99805, 135381, 159660, 80559, 56200, 23240, 215142, 27878,
    51145, 23050, 235670, 55881, 37594, 56178, 88679, 165173, 92574, 117951, 185475, 258603,
    165275, 12121, 236561, 78037, 207378, 57685, 247104, 31726, 101545, 43123, 120702, 11711,
    65429, 50373, 92809, 137774, 87421, 220096, 247142, 201465, 85956, 136596, 128160, 53403,
    65594, 14220, 144963, 39345, 200238, 106060, 130521, 258779, 270958, 3653, 58838, 267594,
    295099, 131429, 253397, 58452, 68613, 138938, 2939, 87336, 40554, 104042, 121883, 135352,
    181848, 67496, 114993, 25035, 25973, 30116, 247669, 105896, 14184, 86334, 103905, 91011,
    260731, 39136, 104975, 170497, 202462, 76370, 114151, 154003, 64764, 80604, 265343, 213734,
    102591, 159041, 117900, 98768, 98808, 32219, 92603, 147200, 247292, 12132, 159188, 261269,
    171124, 2396, 207214, 308651, 128020, 128039, 120914, 38168, 248779, 176494, 82409, 175661,
    120818, 65826, 51232, 222526, 243328, 154295, 188797, 222534, 85609, 247427, 39295, 172892,
    57895, 207145, 11331, 52808, 76983, 263249, 39318, 65564, 42307, 262321, 77429, 340158, 11395,
    183640, 251769, 284519, 247168, 25436, 132371, 29127, 154316, 281807, 186061, 4496, 101732,
    92357, 247231, 247577, 113862, 36054, 232739, 145013, 106227, 226478, 115301, 121697, 41814,
    210704, 14715, 220359, 4292, 15137, 15575, 58664, 101851, 113071, 329214, 259152, 320407,
    227390, 70021, 81776, 17265, 143458, 217073, 299719, 251321, 299765, 267072, 44935, 59640,
    334043, 123677, 217169, 258142, 340216, 265561, 45479, 248079, 322519, 311237, 261359, 187342,
    72521, 60249, 95991, 103249, 252026, 248195, 248217, 271910, 286082, 358375, 286132, 248278,
    280713, 141164, 248325, 96602, 61193, 298677, 224146, 199075, 295952, 19308, 298764, 281144,
    206908, 9018, 27076, 239713, 111764, 20513, 250150, 74449, 301859, 311392, 308484, 21959,
    339709, 117644, 200105, 62919, 328267, 142993]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [40274, 22313, 37830, 40830, 63118, 55089, 27473, 29847, 129949, 102340, 35297, 22655, 103794,
    50726, 127146, 127325, 258492, 201535, 33696, 83161, 55188, 247044, 219637, 163436, 55365,
    76529, 49588, 131055, 10240, 64602, 75703, 397, 119961, 183242, 41101, 320516, 27740, 10229,
    237876, 112341, 192110, 166769, 177494, 30034, 171000, 222235, 170362, 10078, 56777, 1976,
    138031, 195329, 84155, 270294, 242328, 248986, 88518, 138585, 221834, 42537, 248742, 57606,
    129715, 192686, 237822, 254566, 250016, 19163, 199147, 26988, 163984, 262866, 260230, 246784,
    142918]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [257010, 22261, 40274, 22313, 50768, 48163, 63118, 129949, 380, 164248, 38371, 27473, 215066,
    35297, 127325, 63214, 22655, 30012, 48267, 83202, 55365, 76529, 37844, 75703, 127704, 119961,
    320516, 129447, 63960, 163594, 145592, 99102, 11045, 222235, 55806, 153575, 215226, 11482,
    3301, 192110, 56777, 236286, 102871, 215487, 138031, 270294, 29088, 101782, 248742, 43745,
    297894, 317641, 217103, 310921, 254566, 254866, 237529, 260230, 327983, 353348, 88826, 333668]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22261, 22313, 37830, 63118, 40830, 50768, 48163, 27575, 102340, 29847, 38371, 164248, 27473,
    22655, 9838, 215066, 127146, 302001, 127325, 102389, 54840, 38333, 119961, 129447, 127989,
    41203, 219637, 64602, 55365, 76529, 144334, 173312, 37844, 75703, 320516, 27740, 103992,
    306002, 221834, 145592, 55055, 41101, 222235, 55806, 1218, 153575, 170334, 215226, 3301,
    192110, 102871, 266319, 31734, 206399, 118076, 57178, 191892, 42537, 132077, 210866, 248742,
    285046, 67575, 99102, 297894, 310921, 292003, 348855, 199147, 311506, 327983, 203508, 251034,
    353348, 182955, 333668, 324234]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [40274, 22313, 63118, 55089, 27472, 129949, 85303, 102340, 380, 33842, 146, 35297, 164248,
    258492, 48267, 232004, 41101, 247044, 103960, 55365, 83161, 183242, 320516, 33696, 397,
    119961, 50283, 63960, 146805, 11482, 99733, 131192, 166769, 163594, 30034, 63214, 164752,
    104922, 11045, 252667, 27740, 40462, 222235, 10229, 170362, 10078, 109672, 226097, 237876,
    56777, 224849, 138031, 53109, 206358, 270294, 29088, 57966, 152077, 135188, 153339, 295152,
    248986, 148005, 93188, 106310, 54160, 165688, 93409, 237822, 70958, 327205, 244857, 178885,
    254566, 259978, 250016, 96550, 348855, 254866, 26988, 260230, 327983, 194684, 151512, 246784,
    333668]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 54774, 40775, 80193, 37830, 27473, 22350, 54899, 40830, 29847, 48196, 27575, 100670, 178,
    91419, 54840, 98415, 48163, 169970, 119949, 127150, 33629, 22655, 22565, 127272, 235928,
    119887, 38333, 50235, 30034, 23004, 127284, 38295, 80244, 83161, 85835, 55182, 9838, 246965,
    34285, 98436, 49496, 75703, 22624, 113820, 201535, 127325, 9840, 120004, 275106, 55219,
    196713, 76108, 55055, 10869, 81071, 109667, 10756, 55607, 51145, 114151, 34527, 28090, 31477,
    31654, 37329, 248693, 137192, 129447, 120614, 10229, 87095, 109728, 219576, 82229, 64107,
    250937, 64602, 202434, 170334, 76529, 105082, 103905, 27740, 131362, 163436, 309620, 33882,
    41137, 51673, 104951, 55959, 103992, 23672, 82379, 64556, 80496, 260895, 123004, 13564,
    166640, 80748, 56120, 87362, 104975, 215142, 55755, 40462, 1218, 153575, 52966, 299525, 1976,
    11331, 207397, 209276, 270958, 210641, 221832, 177494, 105818, 305270, 135381, 159660, 80559,
    76330, 55881, 37594, 1628, 31448, 109976, 56178, 165173, 117900, 2194, 165214, 98768, 98808,
    154208, 170434, 176377, 98653, 185475, 147069, 258603, 24342, 78037, 152038, 170579, 207378,
    184186, 170628, 128020, 86385, 101545, 190102, 197933, 249340, 54617, 183220, 137774, 98695,
    84155, 118076, 128160, 251667, 144963, 39359, 119145, 13164, 191892, 248972, 33983, 101732,
    81453, 247577, 14617, 88518, 3738, 36054, 58838, 131431, 166812, 262551, 147618, 68612,
    138938, 14715, 195541, 153983, 67496, 39123, 285046, 114993, 25973, 30309, 77906, 14184,
    41101, 127548, 10121, 91011, 248908, 170497, 129517, 64764, 80604, 265343, 65027, 164027,
    92591, 147200, 155660, 119104, 56701, 53284, 12132, 266407, 207214, 290477, 192110, 154260,
    87034, 272904, 102871, 11625, 56801, 251721, 221558, 120818, 25246, 175682, 243328, 154295,
    85609, 247142, 195329, 247165, 38830, 56585, 57895, 52808, 263249, 262321, 11395, 166769,
    57178, 14220, 57185, 284519, 78240, 279812, 43324, 32343, 84201, 222571, 2764, 281807, 14471,
    3624, 36327, 43398, 3653, 58318, 251806, 105442, 119198, 67866, 121697, 320568, 225149,
    181624, 248742, 121883, 93411, 90445, 67575, 118491, 267688, 309417, 321664, 250373, 244093,
    37749, 282544, 191422, 111226, 139383, 338187, 5152, 320407, 216523, 363063, 139917, 160074,
    160848, 318797, 295049, 217033, 247860, 123375, 217073, 310921, 299719, 251321, 348018,
    211203, 210353, 343767, 59640, 261569, 71508, 217169, 45450, 163020, 248079, 187342, 355364,
    289817, 72568, 292138, 334096, 250993, 294309, 152825, 248230, 85802, 248278, 141164, 154885,
    248325, 252112, 260058, 19163, 96602, 154941, 355477, 61193, 199075, 288272, 348855, 306128,
    61439, 199147, 163984, 9018, 187892, 210535, 229371, 358450, 136510, 239713, 97572, 251034,
    269561, 20513, 224299, 301599, 117644, 338622, 75234, 142993, 324234, 281474]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22261, 29825, 75452, 50768, 119871, 52751, 258492, 22369, 103794, 134114, 54567, 163284,
    120256, 86769, 119961, 131055, 29891, 246959, 250776, 81036, 100912, 171000, 75896, 50411,
    91759, 224081, 3813, 32157, 27878, 23050, 247044, 41203, 25210, 146475, 163597, 115262, 4237,
    89897, 261747, 256880, 145488, 36112, 101437, 91740, 263194, 23522, 31500, 240207, 219969,
    43099, 104625, 105015, 109928, 263301, 2532, 88898, 56821, 201615, 56417, 42254, 104863,
    57105, 207145, 133693, 266393, 32280, 43556, 36081, 206412, 336983, 233692, 174609, 313513,
    270810, 168500, 359371, 264502, 126245, 318120, 194735, 269757, 246784, 230596]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22261, 63118, 35277, 22313, 50768, 219419, 119871, 102340, 22861, 55027, 38371, 22369, 134114,
    260, 50815, 63563, 82213, 63387, 412, 98467, 164316, 119961, 302001, 98597, 27695, 102389,
    120256, 29891, 246959, 101117, 127989, 41203, 250417, 235732, 173312, 37844, 32174, 23050,
    75896, 143117, 50410, 251123, 144334, 176783, 25210, 53403, 224081, 3813, 102264, 39742,
    25033, 261747, 247669, 127563, 81036, 27878, 76137, 170388, 263194, 240207, 215226, 92603,
    3301, 109928, 236561, 2396, 88902, 11711, 271141, 128149, 85956, 266393, 152781, 159228,
    226478, 49700, 132076, 58960, 210866, 40554, 181848, 105896, 258142, 174609, 7589, 212786,
    46169, 292003, 95991, 295952, 19308, 205000, 311506, 272096, 182955, 62919]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22261, 29825, 63118, 75452, 50768, 22313, 119871, 22861, 55027, 103773, 52751, 38371, 119841,
    22772, 262, 103794, 134114, 82213, 50815, 63387, 412, 164428, 82156, 119961, 131055, 37881,
    302001, 51161, 27695, 29891, 102389, 23050, 91759, 246951, 120084, 41008, 75896, 219637,
    25210, 88898, 146475, 56417, 163597, 89897, 25033, 261747, 155259, 88873, 41203, 170362,
    91740, 23522, 31500, 159041, 307459, 104625, 3301, 105015, 159158, 65303, 313371, 173382,
    171124, 84132, 201615, 2088, 104863, 39301, 131508, 32280, 90156, 224081, 3813, 206412, 81776,
    258142, 174609, 7589, 212786, 168500, 311670, 299952, 205000, 264502, 180146, 194735]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [246890, 29825, 40274, 35277, 63118, 50768, 219419, 22861, 35297, 55027, 258492, 54567, 22369,
    260, 37649, 103794, 29958, 49588, 109572, 119961, 33555, 27695, 86771, 131055, 81036, 219637,
    120256, 29949, 246959, 10240, 41203, 170388, 134114, 104138, 32174, 27878, 247044, 235732,
    25210, 43123, 53403, 3813, 202674, 278694, 102264, 39742, 89897, 99805, 25035, 247669, 131582,
    145488, 260731, 171000, 23050, 55841, 170362, 76137, 237876, 102591, 159041, 92601, 236561,
    2396, 175661, 51232, 128149, 65594, 104902, 258779, 92357, 226478, 40554, 181848, 259152,
    81776, 322519, 95991, 271910, 250016, 280832, 269757, 246784, 200105, 62919]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 54774, 40274, 22313, 27472, 22369, 22350, 258492, 33555, 219417, 129949, 103794, 178,
    55089, 27552, 37649, 48196, 34202, 83161, 260, 164300, 397, 54567, 35297, 50235, 33842, 49588,
    109572, 113820, 33629, 29958, 38407, 143059, 22624, 119825, 318459, 55292, 200183, 246965,
    55219, 86771, 183242, 214095, 75859, 38353, 131055, 224949, 120256, 181406, 100339, 111986,
    103960, 118008, 80244, 246959, 34436, 250452, 23441, 64478, 119873, 55741, 55607, 1628, 10869,
    76387, 33696, 200883, 101427, 32174, 171000, 10240, 51145, 10229, 104922, 36112, 10174, 55841,
    87095, 914, 41101, 112246, 103905, 23240, 55755, 23050, 104473, 23264, 219662, 170388, 82379,
    263213, 49682, 270958, 248986, 99805, 63914, 27740, 40462, 222235, 63960, 202462, 76370,
    76137, 31448, 89416, 219576, 309620, 237876, 102591, 117951, 102627, 220096, 247142, 131192,
    129985, 147476, 207145, 136596, 183640, 226907, 4518, 155328, 3704, 58838, 93188, 249487,
    3813, 262551, 42537, 102264, 93411, 4292, 247669, 164752, 11047, 127548, 80740, 39136, 10256,
    10199, 247044, 37594, 56178, 165173, 114192, 249292, 155601, 154222, 112341, 251123, 185475,
    53284, 225737, 127727, 128020, 224851, 303394, 43123, 120702, 261717, 48526, 222534, 104863,
    39295, 41713, 64988, 85956, 38850, 128160, 11943, 197882, 240865, 137400, 166769, 65594,
    144981, 159430, 14277, 103580, 258779, 135188, 247552, 235057, 250819, 104021, 2764, 101732,
    100404, 43398, 3653, 242372, 36041, 3717, 148005, 230080, 43497, 37412, 202674, 105457, 57452,
    13564, 41797, 58960, 154347, 101337, 2939, 165680, 181624, 15054, 40554, 185813, 305266,
    67496, 115604, 25973, 129715, 32157, 260731, 27878, 10078, 64764, 24310, 165155, 159381,
    52830, 34338, 92591, 37357, 92601, 170434, 311027, 236561, 78037, 152038, 54074, 185490,
    247312, 171124, 2396, 191630, 128039, 57685, 176494, 11625, 120814, 82409, 249077, 175661,
    91965, 201564, 197933, 51232, 103537, 53109, 35760, 56972, 92214, 272976, 247427, 247461,
    128149, 38830, 52808, 76983, 39318, 175708, 56662, 166293, 57966, 284519, 25436, 144963,
    98721, 13171, 147533, 90170, 106042, 200238, 13342, 130521, 345595, 132410, 186200, 98912,
    37694, 207450, 153339, 237198, 14469, 135222, 247231, 3685, 58826, 232739, 267594, 13470,
    131431, 13518, 278694, 119198, 58452, 251157, 153983, 165111, 15137, 58652, 57606, 186349,
    15776, 94474, 37749, 36528, 110449, 156962, 116078, 329823, 339215, 340301, 154563, 210291,
    311717, 250559, 16195, 309757, 313757, 353426, 116905, 139917, 251248, 237822, 81776, 216989,
    345042, 17265, 143458, 217073, 265551, 359928, 249769, 251321, 299765, 6198, 359953, 84690,
    247983, 44935, 95309, 123559, 59640, 178866, 244857, 178885, 209621, 249817, 334043, 123677,
    360566, 254566, 349579, 322519, 163033, 7753, 251643, 286132, 294364, 60820, 259978, 250016,
    72988, 150601, 19089, 33055, 96602, 154941, 61193, 254866, 169177, 26988, 206908, 260230,
    282732, 363043, 117100, 200800, 189817, 33333, 191154, 188210, 194562, 265687, 311782, 326975,
    260415, 201137, 282425, 97759, 255382, 266721, 237040, 229568, 274368, 314389, 74438, 74449,
    242592, 224765, 151512, 50121, 206781, 256052, 103724, 246784, 21959, 75197, 200105, 62919,
    126858, 311010, 126903, 142918, 62971, 353838]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [40775, 117, 158868, 29847, 49496, 30944, 85303, 75512, 33742, 163285, 54840, 146, 75703,
    103376, 34285, 98436, 40956, 130031, 235645, 9600, 146680, 55188, 232004, 246917, 23004,
    302055, 31265, 320516, 159009, 55426, 163436, 64602, 224308, 100912, 85889, 41137, 24225,
    309318, 252687, 28116, 1552, 51117, 104975, 103992, 91766, 249219, 241199, 76346, 56031,
    28767, 219566, 120526, 164027, 65326, 256271, 134966, 184229, 36363, 36054, 261928, 222464,
    210641, 89899, 114993, 91154, 134916, 88873, 83731, 64490, 109976, 250930, 64769, 117900,
    77233, 184624, 28859, 258603, 23982, 252987, 90047, 155750, 137465, 2532, 143188, 120818,
    76585, 203867, 241577, 153594, 275282, 37990, 263249, 65564, 39335, 156118, 247502, 13164,
    135025, 316781, 234928, 222571, 232995, 216146, 81453, 247577, 105399, 131414, 84227, 166339,
    106310, 68642, 114646, 310528, 198081, 43745, 77875, 77906, 342388, 202858, 52885, 332826,
    359902, 303430, 135448, 250892, 44970, 217735, 289736, 302894, 206866, 96550, 224146, 203519,
    341655, 269561, 151297, 47454, 129247, 248608, 40226, 85254, 181269]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [35277, 119949, 52744, 55027, 98436, 63214, 380, 48267, 164248, 30944, 34285, 85303, 50807,
    104138, 98415, 163285, 232004, 91413, 27695, 146, 246917, 524, 76318, 226097, 202434, 158868,
    234863, 200155, 169970, 23004, 40956, 76057, 64107, 91835, 55365, 263314, 215140, 104487,
    38498, 155481, 176783, 153172, 247577, 309318, 91659, 104975, 135060, 76346, 235670, 23680,
    28767, 82229, 109672, 88449, 41137, 154003, 77992, 65326, 50373, 201465, 65564, 53403, 247502,
    163594, 92357, 36363, 260881, 210641, 39742, 114993, 135381, 86334, 28116, 320516, 56200,
    252667, 91766, 50283, 247062, 55881, 109976, 88679, 10657, 234895, 64769, 170415, 159041,
    165188, 48506, 137652, 11482, 258603, 207378, 23982, 34374, 251535, 207214, 155739, 247104,
    155750, 120818, 65826, 153594, 85609, 184229, 56574, 77429, 340158, 39335, 215389, 297690,
    330881, 135025, 106060, 29127, 94173, 84201, 281807, 216146, 4496, 36054, 131414, 175731,
    253397, 138600, 222464, 226478, 68613, 106310, 138938, 68642, 54160, 284621, 198081, 43745,
    25035, 30116, 235178, 163176, 111226, 320407, 342388, 116955, 359888, 268187, 362470, 248060,
    245149, 269186, 141164, 96550, 298677, 224146, 213208, 9018, 20513, 194654, 151297, 194684,
    142993, 229933]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [40775, 80193, 35277, 52744, 119949, 235928, 30944, 98436, 100666, 127146, 91413, 54840, 22565,
    98415, 202434, 27695, 169970, 75703, 524, 201535, 23004, 34285, 267318, 55188, 135060, 64602,
    76529, 91659, 320516, 23672, 55881, 64107, 55365, 50373, 195541, 135381, 104975, 103992,
    38498, 76346, 839, 163436, 37343, 41137, 12199, 31726, 53403, 14220, 92357, 253397, 210641,
    166812, 138938, 39742, 114993, 30116, 86334, 80559, 88873, 56200, 235670, 109976, 82229,
    154003, 117900, 48506, 258603, 207378, 207214, 155739, 252987, 90047, 2532, 120818, 65826,
    25246, 80912, 85609, 57895, 263249, 65564, 340158, 11395, 247168, 211057, 13164, 29127,
    222571, 138143, 247577, 36054, 84227, 121697, 68612, 57492, 89899, 121883, 207345, 25035,
    77906, 314830, 111226, 320407, 342388, 248079, 261359, 187342, 141164, 298677, 199147, 298764,
    163984, 9018, 229371, 358450, 269561, 20513, 47454, 194684, 142993]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37837, 52744, 22427, 136153, 117, 158868, 29847, 34285, 30944, 85303, 50807, 100655, 33742,
    255, 232004, 163285, 146, 27695, 235645, 103376, 40956, 130031, 159009, 202434, 9407, 9600,
    251606, 104487, 226097, 89137, 91835, 234863, 91413, 246917, 524, 127418, 37605, 85889,
    155481, 88449, 251590, 160926, 265293, 153172, 184229, 36363, 169970, 302055, 309318, 1552,
    24286, 104975, 103992, 241199, 247062, 56031, 88941, 28767, 109672, 120526, 154003, 165188,
    77233, 160950, 256271, 83788, 134966, 263314, 39335, 53403, 163594, 281799, 181596, 209299,
    105399, 113862, 210641, 53523, 31265, 76551, 134916, 86334, 51117, 31303, 50283, 64490, 38498,
    235670, 64769, 170415, 117900, 184624, 48506, 137652, 41492, 23982, 34374, 251535, 127631,
    155739, 252987, 247104, 155750, 2532, 120818, 65826, 203867, 162683, 241577, 260809, 121086,
    85609, 37990, 203331, 109800, 106060, 186229, 216146, 131414, 175731, 101771, 261932, 222464,
    84227, 166339, 106310, 68642, 253079, 43745, 77875, 30116, 91154, 235178, 157146, 247770,
    116955, 202858, 52885, 329257, 128748, 135448, 251354, 268187, 250892, 362470, 204472, 217735,
    141164, 96550, 213208, 218554, 203519, 341655, 269623, 151297, 248608, 85254]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [80193, 29825, 75439, 90912, 75452, 22350, 52751, 103794, 29874, 91419, 119871, 27575, 50789,
    91437, 152978, 91441, 164328, 54937, 230854, 33555, 91482, 22655, 242802, 127150, 113821,
    27628, 9419, 127315, 252536, 63339, 38306, 229978, 118895, 55055, 38295, 31095, 230840,
    120074, 242889, 119721, 35534, 83268, 163069, 31246, 83188, 76318, 196713, 541, 242858,
    256880, 9838, 200170, 250776, 120084, 252298, 225678, 82200, 188636, 80359, 173110, 170051,
    170080, 41001, 131055, 41008, 105082, 80490, 101437, 89398, 27740, 76260, 114151, 89330,
    55755, 80748, 76808, 10854, 63994, 237272, 28090, 252683, 28127, 80559, 82313, 28358, 80754,
    215170, 89561, 170362, 109728, 55902, 33865, 35592, 41137, 23577, 127349, 91011, 75826,
    242219, 86934, 163300, 113832, 63955, 109667, 41298, 86031, 243119, 104293, 88873, 55717,
    91759, 31654, 202462, 11087, 235939, 249212, 64440, 944, 86716, 779, 31500, 33886, 243062,
    64508, 1628, 64034, 263194, 31673, 155288, 103465, 41281, 120365, 206313, 35636, 120391,
    76181, 100269, 266024, 164630, 181312, 10655, 263221, 75977, 263242, 64217, 50418, 154062,
    89638, 89738, 11865, 81340, 309696, 77208, 165175, 219969, 197281, 105015, 3322, 146901,
    261833, 25124, 101010, 163134, 31726, 101545, 25210, 143188, 201615, 155081, 181658, 137727,
    42254, 51470, 57105, 240347, 236008, 53149, 263343, 243178, 112053, 2194, 98782, 51394, 64885,
    207060, 155670, 260794, 92654, 102597, 104625, 117950, 263301, 81191, 147239, 154262, 87034,
    185508, 247342, 1968, 196812, 137520, 153772, 92201, 152119, 185290, 200199, 81287, 243513,
    87444, 11395, 263347, 28585, 242309, 306162, 207397, 93006, 300132, 119180, 166322, 226464,
    147618, 41821, 243628, 4613, 175785, 36081, 122396, 115325, 156606, 89041, 14957, 106641,
    68317, 118417, 68858, 15127, 24935, 272948, 305270, 90445, 30309, 14133, 77906, 159139,
    160945, 82557, 146891, 284171, 56701, 299527, 65303, 266407, 313371, 211983, 23987, 12266,
    56310, 260863, 162712, 272904, 163320, 101032, 25246, 121356, 249340, 222045, 146475, 30108,
    196632, 147000, 137774, 137785, 128141, 25372, 122011, 137558, 81349, 87465, 81374, 90156,
    14269, 138058, 249299, 101654, 115101, 122134, 293898, 34914, 250927, 159445, 241332, 66741,
    163597, 103585, 36295, 143211, 14469, 3624, 31984, 250477, 181596, 143344, 155329, 93130,
    34571, 13448, 58318, 248986, 3708, 36041, 101798, 14684, 211856, 209358, 165759, 130379,
    166390, 78451, 243673, 323003, 153816, 249388, 166407, 42738, 3054, 138303, 133786, 278617,
    165782, 166451, 4750, 82663, 90320, 93265, 143270, 263450, 256947, 87353, 24892, 92469,
    137906, 106763, 66391, 4237, 248742, 211454, 92501, 14095, 114964, 93411, 202747, 283050,
    284826, 261523, 4798, 165133, 25990, 293930, 24342, 109928, 226323, 261478, 92120, 41650,
    2532, 173441, 25581, 263292, 226409, 66776, 83867, 250505, 222571, 4478, 147610, 43398,
    159235, 36030, 81453, 258659, 256326, 33763, 278710, 106296, 114634, 135288, 272871, 148126,
    253415, 145552, 165732, 198295, 148135, 123042, 253427, 154383, 253326, 144400, 42811, 253350,
    263482, 118393, 216083, 83980, 77663, 25792, 170488, 42885, 32068, 171646, 249151, 263461,
    211418, 81589, 135339, 14047, 159287, 119074, 58710, 84214, 51496, 78314, 232708, 154316,
    213793, 206478, 129542, 138311, 144564, 34877, 166953, 326555, 15145, 249530, 299554, 160757,
    197054, 350007, 216267, 139061, 340439, 148423, 139083, 275879, 238404, 263504, 106987,
    192559, 311948, 341621]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [311957, 309417, 15716, 69380, 251900, 148487, 139250, 15776, 250373, 244111, 32666, 37749,
    312005, 272520, 15884, 157011, 139383, 312041, 352852, 213989, 111389, 312064, 69661, 263638,
    167007, 44095, 259111, 258233, 171793, 227336, 238606, 299581, 211518, 69890, 116285, 278778,
    353713, 216523, 70100, 139593, 16266, 212183, 253785, 319352, 313902, 5432, 204245, 175935,
    263747, 263776, 291275, 116563, 253900, 263854, 107505, 190509, 119652, 149106, 263907,
    263920, 263962, 280199, 94735, 94736, 107632, 233438, 178552, 44619, 118658, 44681, 342388,
    193207, 160848, 139940, 312195, 149529, 322282, 227972, 174369, 254071, 311541, 278502,
    191299, 117061, 264009, 217033, 103132, 264025, 123375, 309449, 59269, 228039, 291492, 190643,
    264051, 240607, 178714, 335634, 228049, 244720, 217065, 359796, 152340, 256588, 264080,
    160175, 264105, 140103, 251282, 184784, 241389, 17389, 341523, 103177, 196875, 305341, 343767,
    264176, 59700, 283255, 133856, 59724, 358525, 312325, 353746, 306568, 325719, 162971, 309996,
    259466, 208534, 259484, 59956, 299827, 217291, 306621, 6992, 347789, 326733, 343275, 290515,
    140650, 256698, 328478, 95712, 278828, 212763, 312383, 321767, 262234, 289766, 213947, 46063,
    7505, 158110, 310063, 179164, 259793, 168450, 298571, 245264, 158120, 81865, 355364, 245305,
    295758, 198830, 190881, 271847, 334923, 264316, 250993, 314564, 145450, 264330, 195870,
    124831, 254693, 312432, 217952, 310651, 158402, 310658, 19131, 141202, 299975, 289930, 46524,
    125187, 8335, 199147, 264460, 264502, 264536, 172264, 265604, 349696, 250060, 264544, 73076,
    125402, 222108, 19508, 312499, 258402, 283938, 130785, 360513, 46924, 164164, 344913, 73325,
    260179, 264595, 125642, 312522, 332442, 73378, 258346, 255047, 323936, 264637, 73443, 324764,
    264698, 264710, 47120, 241906, 264735, 287165, 264736, 141709, 20071, 288962, 125941, 206683,
    218567, 246000, 246044, 160445, 305952, 351572, 311496, 187892, 306955, 296107, 230440,
    191076, 210535, 229371, 264778, 73889, 62129, 251424, 199306, 260261, 246182, 197492, 194508,
    260301, 151264, 274701, 62276, 62312, 196005, 126245, 269561, 108118, 201131, 312550, 142051,
    229463, 20535, 237842, 250677, 269633, 194584, 74279, 205428, 97671, 264799, 189875, 234526,
    252234, 200658, 234594, 352775, 180565, 251456, 255392, 229568, 282365, 108466, 250150,
    175062, 117348, 281256, 313736, 318120, 126308, 255494, 218989, 261235, 74542, 172481, 301895,
    108634, 264853, 47594, 272217, 318642, 269757, 357453, 277736, 172544, 151435, 206693, 302365,
    21329, 308503, 250234, 302377, 264908, 129141, 21409, 151589, 250240, 137107, 126591, 334702,
    199711, 180799, 250727, 234695, 180825, 264972, 343652, 264986, 196566, 151724, 255655,
    151750, 265004, 136035, 265011, 313607, 265034, 312907, 265055, 345432, 47738, 265056, 260629,
    199873, 223394, 153898, 337435, 183765, 255771, 328159, 199998, 200759, 200021, 200055, 49371,
    75099, 252281, 321412, 219284, 201270, 312630, 362701, 328225, 21935, 133494, 260668, 126804,
    117634, 338622, 75222, 211293, 263152, 129342, 270920, 118859, 310755, 27410]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [9076, 52, 90900, 40775, 27473, 54811, 75473, 22369, 27488, 49496, 75516, 83134, 164278, 143018,
    80281, 100672, 22681, 91458, 100722, 249193, 219453, 38284, 129871, 34202, 127002, 151904,
    48214, 22788, 34746, 82156, 53924, 9513, 231396, 103433, 98459, 412, 33569, 23004, 111939,
    242823, 103405, 54979, 22737, 38348, 184824, 9372, 9536, 9499, 89211, 103773, 83174, 252589,
    75858, 267318, 302001, 29958, 80264, 296, 133629, 232532, 197262, 55806, 206052, 9806, 91577,
    55294, 104220, 214967, 90954, 51673, 25075, 129455, 56120, 86850, 131699, 113784, 175637,
    34860, 81036, 40462, 75896, 23614, 219634, 81071, 27799, 10107, 104492, 91843, 176355, 31689,
    224061, 260706, 55625, 76040, 170387, 197656, 250422, 99606, 241055, 181380, 23435, 111980,
    242845, 32174, 23672, 100912, 35615, 134619, 80804, 35369, 38159, 146779, 23629, 76529, 89253,
    134827, 101087, 236688, 1413, 219592, 11114, 64513, 48343, 120218, 214909, 28734, 54529,
    35575, 257064, 91925, 37628, 91696, 176304, 35323, 342890, 117846, 202470, 215419, 28132,
    230893, 247046, 10047, 31605, 38199, 35648, 197270, 1741, 253155, 219758, 92574, 238273,
    43099, 176398, 53079, 266038, 257572, 171115, 130426, 2083, 276375, 232617, 131508, 197455,
    191709, 283028, 248949, 143321, 221832, 262348, 138675, 101809, 2961, 238225, 67098, 12757,
    93383, 290187, 155987, 121883, 220385, 230677, 55861, 219662, 41392, 309309, 30081, 29973,
    3265, 2228, 81098, 37354, 137992, 171053, 117926, 102804, 117972, 160568, 33908, 78021,
    271112, 258422, 163107, 290818, 86069, 103534, 4380, 11676, 266076, 243328, 121011, 231737,
    155909, 57057, 181516, 98695, 104863, 173473, 114322, 101595, 203332, 175707, 101217, 252720,
    293955, 92262, 197466, 191892, 279309, 241290, 85634, 66110, 90185, 87497, 271193, 105457,
    94193, 49700, 12699, 78525, 253329, 121823, 36469, 132157, 13873, 156509, 105793, 14012,
    115573, 289216, 185838, 261747, 77110, 1149, 251118, 137652, 137979, 325886, 114231, 242243,
    89994, 2349, 164223, 303242, 249462, 121286, 146951, 66549, 209259, 252708, 39217, 120993,
    147147, 252332, 170728, 56998, 224417, 109940, 263249, 77428, 30259, 176500, 104747, 57185,
    306181, 253004, 250309, 14277, 155925, 51933, 192319, 2788, 58838, 159516, 106241, 175756,
    205686, 283109, 266844, 191984, 200399, 24696, 249403, 118340, 249435, 78581, 195380, 256363,
    241007, 253119, 207311, 123147, 156654, 166489, 225797, 110322, 105818, 112997, 77824, 300266,
    24207, 57606, 253483, 161880, 311911, 184944, 211114, 285356, 118505, 87754, 296947, 78958,
    281821, 207792, 242731, 358354, 113120, 307673, 315220, 253701, 265498, 265512, 308937,
    295307, 257727, 317540, 148809, 257471, 116595, 257180, 342140, 254004, 363063, 160043,
    162093, 274791, 107751, 363363, 355338, 113313, 87925, 254122, 309888, 212383, 256567, 186852,
    36719, 291659, 254255, 266213, 294253, 313447, 17593, 217224, 59851, 233692, 312741, 271732,
    149865, 318309, 270052, 190811, 7426, 18291, 313513, 290306, 305938, 289817, 270810, 72541,
    301826, 124513, 140853, 289849, 266266, 337315, 334123, 174784, 152635, 19629, 152659, 252407,
    97001, 180046, 305999, 90884, 350861, 281131, 176134, 246068, 73856, 180211, 199265, 262987,
    324303, 196057, 314856, 117407, 354686, 202067, 74504, 312869, 250181, 62748, 302435, 199716,
    142433, 359677, 255674, 279625, 312922, 255839, 265919, 80081, 277921, 21872, 356157, 301616,
    246822, 75234, 311010, 136869, 248890, 321789, 256165, 229905, 297285]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [38260, 219394, 88383, 63118, 37299, 27782, 85308, 214854, 65, 33628, 178, 258488, 91407, 55089,
    130263, 109571, 111544, 246903, 131650, 38376, 708, 131067, 279725, 63134, 29891, 164302,
    143027, 257567, 9286, 209128, 191586, 22533, 80533, 22509, 231705, 241999, 151935, 170171,
    63643, 91643, 55840, 54577, 185138, 240196, 76521, 165010, 83088, 76193, 56237, 63763, 27868,
    89355, 99673, 173752, 323055, 75703, 129416, 80294, 155276, 231685, 23738, 151962, 23551,
    252808, 2720, 136696, 105040, 35953, 258618, 11879, 112386, 32263, 231757, 189018, 57222,
    114532, 222492, 118119, 24826, 68822, 290431, 118432, 115604, 345501, 228080, 71427, 350781,
    258281, 46778, 46808, 196908, 169003, 97259]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [54784, 37830, 27593, 37299, 75396, 63118, 27782, 29847, 178, 143027, 100670, 119949, 54840,
    80533, 109571, 54899, 75703, 82379, 131650, 50411, 50926, 243254, 76207, 83244, 64177, 55881,
    31448, 183504, 9686, 196359, 31477, 64602, 76685, 76521, 65685, 11205, 118076, 24580, 98436,
    130020, 155276, 161565, 91725, 224958, 163436, 30322, 214370, 98810, 11503, 3348, 207214,
    28988, 115262, 191738, 24826, 181624, 58664, 135381, 104951, 28034, 164683, 10229, 52966,
    103410, 117900, 243233, 147069, 35916, 243302, 266319, 144959, 42307, 258556, 243209, 58018,
    15283, 289253, 43324, 36327, 122211, 57407, 216181, 138197, 3843, 177004, 53198, 211372,
    78616, 101824, 190181, 159903, 16352, 195652, 44805, 182362, 196643, 261569, 343218, 95897,
    289792, 72568, 258281, 245868, 49244, 296143, 189786, 286594, 237262, 334237, 142867, 339783]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [38260, 219394, 88383, 127049, 27585, 63118, 29847, 37299, 27782, 214854, 178, 708, 109571,
    111544, 63400, 38376, 342, 33845, 131650, 279725, 86953, 9286, 29891, 91643, 143027, 257567,
    231705, 240153, 265239, 55446, 209128, 195262, 76685, 119949, 54899, 22490, 151935, 89355,
    64602, 165010, 80533, 76193, 241999, 63763, 104431, 23551, 118076, 37256, 104951, 51114,
    164683, 34297, 54577, 163436, 151962, 258534, 207214, 266339, 92733, 28988, 144959, 323055,
    136696, 32263, 58736, 159425, 57222, 192352, 177004, 222492, 53198, 127895, 105584, 92428,
    78608, 176685, 130564, 135381, 228080, 261569, 95897, 289792, 350781, 74134, 267219, 185004]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [38260, 219394, 29847, 37299, 27782, 54784, 214854, 202226, 65, 130263, 55089, 80533, 38376,
    257567, 246903, 50909, 258488, 54840, 63643, 143027, 279725, 9286, 75703, 164302, 31145,
    31448, 64602, 191586, 30989, 22533, 54340, 170171, 50929, 104572, 99673, 185138, 151962,
    240196, 195262, 76685, 76521, 165010, 241999, 170497, 10229, 163436, 30322, 31483, 173752,
    38949, 118076, 32157, 119949, 155276, 10443, 34297, 35829, 64177, 52966, 23551, 261262,
    183505, 3348, 207214, 252800, 266319, 2720, 136696, 42307, 112386, 258651, 231757, 58736,
    189029, 58018, 15283, 114532, 253300, 53198, 147699, 78608, 115495, 68822, 181624, 115604,
    58664, 71427, 261569, 123683, 45450, 217851, 258281, 46808, 49244, 73707, 279110, 126742,
    339783]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [52, 75396, 40775, 37830, 27473, 54784, 27593, 29847, 48196, 49496, 27782, 22565, 83120, 48163,
    178, 98415, 80281, 100670, 134114, 249193, 22809, 143027, 54899, 50734, 100777, 50909, 100644,
    119949, 54840, 131582, 22490, 75605, 82156, 63355, 80533, 29891, 103433, 435, 48214, 103773,
    75703, 23004, 38348, 113784, 235952, 38333, 63387, 412, 267318, 127284, 133629, 34285, 27936,
    55182, 9288, 98436, 85835, 83161, 82379, 53924, 9840, 163284, 153122, 77164, 75896, 10084,
    55219, 55959, 37903, 10869, 81071, 242821, 76207, 10107, 170099, 170160, 51673, 103992, 23591,
    55881, 118908, 161565, 55468, 240210, 34319, 248693, 296, 104975, 76042, 80804, 56178, 247020,
    86953, 76529, 242845, 56120, 28034, 64177, 11114, 31448, 82229, 176355, 131362, 241055, 82190,
    112001, 37329, 84058, 54529, 129455, 104951, 81036, 51145, 160523, 31477, 183504, 64602,
    243254, 159158, 48444, 103488, 76771, 23352, 23672, 230677, 257064, 188681, 163436, 202470,
    98810, 1825, 98695, 11331, 262321, 118076, 57185, 121697, 87362, 114350, 1413, 109976, 91740,
    82170, 80496, 76685, 80604, 243229, 92574, 37354, 243130, 98653, 215419, 3348, 161092, 87394,
    88898, 56801, 28988, 51864, 28266, 43279, 243209, 251667, 153007, 78240, 191892, 260895,
    224081, 115262, 94193, 66922, 14715, 225149, 12699, 106399, 198307, 53491, 68136, 211372,
    181624, 105818, 166640, 121883, 237341, 112997, 166669, 114993, 135381, 159660, 243078,
    164683, 170497, 10047, 176304, 296417, 48343, 240207, 144470, 117900, 243233, 92591, 104803,
    265349, 2296, 114227, 147069, 242243, 171124, 207214, 184190, 243302, 86385, 209170, 76918,
    102871, 266319, 28993, 30413, 133721, 183220, 56417, 252332, 247165, 185341, 14220, 135110,
    90143, 189029, 13164, 112566, 25621, 66096, 290885, 222449, 36054, 221832, 159516, 49700,
    13564, 121690, 276412, 131543, 106357, 301681, 238225, 191738, 67204, 123166, 285224, 148223,
    206412, 57606, 261747, 293221, 52966, 243091, 23522, 164769, 104789, 51714, 112334, 309674,
    54644, 258603, 35916, 131153, 258422, 192110, 144484, 247346, 120993, 2649, 243328, 130449,
    104863, 114322, 131508, 197455, 109844, 263249, 197740, 42307, 258556, 241621, 144963, 32280,
    119145, 24588, 92332, 250329, 51933, 36327, 122211, 198244, 200261, 118208, 210202, 185789,
    123004, 177494, 32440, 152214, 243818, 68628, 171431, 216064, 177004, 290656, 66963, 262719,
    225041, 53198, 293856, 119768, 148175, 171500, 68812, 173902, 77619, 308878, 14871, 253115,
    78616, 12795, 87654, 39101, 270334, 24826, 85982, 92454, 220372, 195541, 135352, 58664,
    129715, 32132, 161880, 282544, 214123, 276633, 116361, 211545, 16352, 266435, 320206, 192973,
    195652, 16530, 167552, 81724, 107626, 44607, 26175, 363063, 162057, 29448, 213881, 100178,
    257990, 295049, 101991, 256567, 299719, 71119, 249798, 182362, 59640, 196643, 261569, 358733,
    233692, 149865, 45450, 361308, 343218, 296810, 232261, 168132, 174609, 140784, 100211, 289817,
    270810, 168500, 46303, 72568, 251998, 187385, 358569, 335285, 124688, 293673, 189609, 179391,
    46682, 313126, 182596, 283921, 340097, 252409, 19795, 97001, 305870, 245884, 180046, 47146,
    206602, 351272, 331281, 347313, 281144, 136452, 189786, 358450, 260326, 20513, 224299, 37056,
    208863, 194735, 151582, 267219, 199749, 180846, 108891, 142462, 300101, 221304, 277923,
    279647, 246822, 75234, 102191, 281474]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [9076, 75473, 22369, 90900, 34202, 22681, 219453, 38284, 109520, 37256, 109571, 63400, 34746,
    51161, 231396, 22509, 302001, 40462, 35615, 104492, 120169, 9513, 83174, 214967, 184824,
    33569, 143018, 86769, 99638, 90954, 232532, 247046, 10903, 224958, 146823, 120218, 23820,
    55806, 10229, 91925, 35648, 65685, 53079, 136939, 160921, 100912, 23708, 111510, 86960, 29973,
    23629, 111980, 253155, 137979, 231424, 155893, 12389, 175707, 77428, 24549, 105793, 290187,
    284633, 80264, 134819, 28734, 131674, 28132, 34860, 30139, 50411, 164787, 65068, 307459, 3265,
    238273, 155218, 176398, 171115, 130426, 276375, 83838, 104747, 197466, 42429, 306181, 253004,
    250309, 36246, 290870, 58838, 154367, 283109, 24696, 118340, 4173, 123182, 203810, 156654,
    166481, 32572, 110322, 115573, 77824, 115622, 24234, 285356, 358354, 295307, 148956, 348645,
    116595, 254004, 289497, 190811, 7426, 313513, 206866, 295797, 232305, 152659, 145803, 90884,
    317907, 281131, 176134, 246068, 199265, 250085, 196057, 277755, 302457, 80039, 312922, 21872,
    356157, 246842, 297285]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 22261, 9121, 50768, 232092, 63118, 169970, 22772, 219453, 104110, 33629, 109598, 104424,
    99536, 40869, 30034, 38371, 302001, 219682, 22624, 22509, 219474, 111940, 219518, 90954,
    170191, 51161, 100896, 104113, 40462, 114126, 265749, 134897, 258534, 275106, 51526, 25033,
    134819, 23820, 215142, 155276, 113793, 87095, 41203, 219637, 213734, 155893, 12389, 173580,
    106403, 284633, 25973, 214893, 155259, 55709, 30139, 37594, 76838, 23173, 971, 307459, 154208,
    147200, 114218, 170579, 207378, 173382, 2405, 128020, 154295, 2088, 114269, 316763, 195488,
    42680, 222491, 121793, 4173, 68172, 291029, 294992, 224188, 81484, 188743, 123182, 203810,
    171650, 138830, 115573, 160074, 44752, 289497, 6695, 248079, 212786, 299952, 53707, 174719,
    332198, 61768, 151628, 356157, 246842]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 22261, 9076, 75473, 35496, 219453, 50743, 37256, 109520, 109571, 63400, 102378, 90900,
    38371, 219518, 51161, 120169, 30034, 9513, 214967, 90954, 184824, 302001, 219682, 143018,
    35615, 231396, 219474, 232532, 10903, 9372, 214893, 51114, 53079, 25033, 104113, 85335,
    160921, 100912, 113793, 55806, 41203, 23708, 203578, 114126, 224958, 64388, 29973, 38199, 971,
    261263, 23629, 111980, 155893, 175707, 77428, 316763, 90391, 132166, 297565, 115603, 118152,
    134827, 55709, 131674, 28132, 30139, 87095, 91925, 23120, 134897, 164787, 65068, 307459,
    170429, 219758, 154208, 77266, 160628, 170579, 171115, 173382, 303293, 2088, 276375, 137739,
    56972, 220095, 87186, 104747, 197466, 283109, 24696, 118340, 294992, 68200, 188743, 203810,
    176685, 110322, 77824, 4840, 115624, 24234, 329959, 44097, 254004, 160074, 289497, 45336,
    6695, 193519, 248079, 313513, 299952, 296041, 90884, 246068, 325250, 302457, 312922, 356157,
    117653, 246842, 297285]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [75473, 82018, 232092, 34202, 104110, 22681, 219453, 30034, 258492, 160461, 98430, 40869,
    104424, 99536, 22509, 102378, 215080, 109598, 242953, 99638, 35615, 219682, 143018, 246959,
    9513, 219518, 214967, 120169, 33569, 80244, 219474, 111940, 170191, 40462, 275106, 86769,
    214893, 160921, 34860, 23820, 91903, 114126, 134644, 2405, 209276, 51526, 173580, 32157,
    159327, 127548, 28132, 155276, 100912, 113793, 10229, 87095, 247046, 41203, 50411, 86960,
    30081, 130387, 314625, 160628, 146581, 12389, 42680, 207495, 105793, 297565, 41101, 51651,
    28734, 30139, 171000, 37594, 76838, 23173, 971, 35327, 76521, 164787, 307459, 3265, 170429,
    154208, 152739, 170579, 130426, 154295, 114269, 243365, 42429, 152781, 253004, 154367, 283111,
    203810, 186072, 138830, 115573, 295307, 148956, 254004, 160074, 44752, 244630, 71094, 289497,
    6695, 313513, 206866, 245338, 174719, 312831, 96977, 152659, 176134, 73909, 199265, 356157,
    246842]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 9076, 90900, 37830, 63118, 27585, 54811, 27473, 27488, 75473, 22369, 29847, 27782, 109520,
    35496, 49496, 178, 143018, 151904, 109571, 119949, 34746, 38284, 37256, 40914, 53924, 29891,
    9513, 143027, 54899, 63400, 249193, 412, 63355, 82156, 48214, 231396, 242821, 54840, 103773,
    33569, 38348, 22490, 267318, 131067, 55806, 111980, 214991, 91577, 51114, 9686, 100832, 76685,
    248693, 76529, 80533, 75896, 51161, 224958, 27772, 197262, 184824, 84077, 55881, 176355,
    112001, 37329, 76207, 113784, 214967, 9950, 63763, 81036, 188681, 99606, 131650, 552, 90954,
    55182, 265239, 76042, 91740, 161565, 86953, 196720, 10107, 242845, 232532, 302001, 196359,
    241055, 55468, 23629, 133629, 129455, 28132, 35615, 34297, 41392, 51673, 104951, 34860, 23672,
    100912, 164683, 64634, 91925, 247020, 38199, 35323, 183504, 243254, 78021, 94193, 54529,
    28034, 230677, 100964, 266921, 81071, 80804, 48343, 163436, 120341, 29973, 137652, 219758,
    98810, 161244, 65685, 53079, 308640, 11331, 175707, 77428, 176500, 110085, 192352, 87497,
    115262, 86097, 121726, 200373, 138938, 14715, 225149, 112997, 43027, 159660, 134827, 56120,
    1413, 219592, 257064, 52966, 253155, 92574, 238273, 37354, 11503, 104803, 137979, 41522,
    98653, 215419, 160568, 130426, 207214, 343851, 243412, 54082, 290826, 102871, 28988, 25261,
    11205, 266076, 144959, 263249, 101049, 112184, 57185, 198229, 122211, 198244, 200269, 138197,
    224081, 221832, 49700, 154328, 66922, 154367, 12699, 118340, 153207, 67204, 156654, 39101,
    105818, 290187, 166640, 15544, 112981, 284633, 155987, 289216, 57606, 58664, 77110, 135381,
    296417, 34527, 164787, 65068, 307459, 325886, 265349, 176398, 53060, 147069, 242243, 171115,
    144147, 258422, 243302, 143123, 143144, 165313, 2479, 88898, 56801, 120993, 133721, 251731,
    137739, 155893, 252332, 57057, 81297, 114322, 131508, 104747, 14220, 197466, 279812, 250329,
    51933, 192319, 185721, 14649, 105392, 177494, 13554, 101813, 283109, 177004, 290656, 106399,
    4044, 198311, 266844, 53198, 24696, 53491, 238225, 121823, 110261, 78581, 155977, 92428,
    253119, 36469, 203810, 166481, 176685, 85982, 105793, 32572, 110322, 106816, 195543, 77824,
    235847, 136659, 300266, 115622, 43067, 261747, 24234, 129715, 77924, 188847, 262779, 267017,
    281821, 267027, 161988, 207792, 358354, 113116, 113120, 315220, 341643, 214123, 195571, 69810,
    313381, 253736, 116346, 116361, 317540, 157028, 320206, 116595, 192973, 195652, 16530, 178265,
    342140, 312188, 216952, 162093, 355338, 44805, 228080, 249798, 307847, 182362, 59640, 350465,
    266483, 178900, 128815, 45117, 261569, 144623, 59905, 312743, 313465, 271732, 71672, 149865,
    190811, 7426, 46066, 245194, 313513, 95897, 289792, 275533, 152812, 233843, 301817, 124434,
    290330, 305938, 289817, 270810, 124513, 72568, 19629, 361489, 190965, 232305, 152659, 252409,
    97001, 245884, 180046, 90884, 317907, 143798, 281131, 176134, 246068, 20676, 37017, 62494,
    327492, 294643, 288582, 250908, 360898, 62502, 199524, 108462, 324303, 242627, 142356, 312869,
    62748, 325250, 199716, 267219, 80039, 27259, 312922, 21872, 356157, 246822, 279653, 321789,
    297285]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [38256, 52, 164278, 708, 100672, 158919, 127002, 100722, 257567, 342, 38159, 89211, 34284,
    22796, 206052, 111939, 9499, 103405, 279725, 260706, 104492, 91458, 9372, 109617, 91843,
    86960, 24549, 80281, 40951, 175637, 49542, 236688, 209128, 89379, 257572, 224417, 206353,
    296880, 138527, 156369, 51145, 221487, 243096, 258534, 89994, 266339, 243328, 303121, 90185,
    105457, 222492, 127895, 105584, 67098, 13873, 130564, 185838, 220399, 270052, 7534, 290306,
    301826, 338477, 246333, 33369, 201142, 205464, 196057, 314856, 74504, 266617, 172584, 341476,
    136869]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37172, 40775, 127018, 82, 75396, 50743, 48196, 22565, 98415, 63177, 80281, 50909, 219474,
    240210, 297361, 98396, 102378, 64177, 31477, 129517, 80231, 23352, 23845, 144859, 31448,
    56178, 261263, 80496, 258534, 66486, 24549, 191738, 115603, 98436, 151935, 104975, 223607,
    147200, 104622, 114227, 303293, 243328, 30413, 56972, 220095, 197740, 42307, 258556, 12463,
    243209, 148270, 4530, 260895, 262350, 90391, 220372, 166669, 160689, 282544, 265510, 70364,
    162057, 197317, 160074, 176065, 47146, 79830, 206602, 296041, 327877, 169788, 117653]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [37172, 40775, 127018, 82, 75396, 50743, 48196, 708, 22565, 98415, 63177, 127002, 50909, 111939,
    55239, 63285, 297369, 38159, 98396, 206052, 103405, 102378, 151935, 76443, 191738, 83174,
    267253, 260706, 56178, 900, 89379, 65652, 12463, 156369, 13873, 91458, 49542, 10121, 236688,
    261441, 223607, 258534, 147200, 137992, 66486, 114227, 42307, 296880, 41767, 243209, 4530,
    260895, 105457, 222492, 52050, 105584, 115603, 241761, 148599, 253658, 265512, 84538, 70364,
    244625, 26710, 283897, 196057, 74504, 117653]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [40775, 52, 75396, 48196, 50909, 22565, 50743, 98415, 34285, 127002, 80281, 219453, 22796,
    104492, 103405, 206052, 9499, 83174, 260706, 91843, 31448, 240210, 38159, 98436, 104975,
    236688, 64177, 82379, 56178, 86850, 50411, 34319, 31477, 120140, 175637, 55959, 40462, 111510,
    86960, 80496, 24549, 90185, 262348, 191738, 181624, 90391, 115573, 121883, 185838, 91458,
    10869, 219634, 117900, 202470, 137992, 114227, 35916, 3348, 209170, 87394, 243328, 317095,
    197740, 42307, 258556, 243209, 36327, 148270, 200399, 4173, 220374, 265512, 295307, 70364,
    290306, 196057, 314856, 136869]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [52, 75396, 40775, 54784, 75473, 22369, 27593, 29847, 49496, 98430, 83120, 22681, 75512, 91458,
    80281, 249193, 219453, 242783, 75605, 34202, 249173, 100777, 119949, 54840, 34746, 127284,
    246959, 22509, 9513, 412, 53924, 103433, 242823, 33569, 75703, 23004, 235952, 83174, 153122,
    86769, 34285, 296, 40462, 98436, 99638, 134858, 214967, 10229, 81071, 80264, 104975, 247046,
    9288, 83161, 83244, 171000, 35615, 104492, 120169, 242835, 84058, 24292, 75896, 55294, 55959,
    82379, 250422, 302227, 111980, 164752, 103992, 23820, 64177, 27999, 314625, 224061, 41101,
    23672, 100912, 11114, 10084, 91696, 50411, 48343, 970, 86304, 195262, 56120, 91903, 31448,
    83382, 30322, 30081, 120218, 64647, 76685, 76521, 37343, 160492, 76040, 164683, 170497, 76838,
    52966, 176304, 111510, 241055, 35327, 31477, 176398, 11331, 28734, 160921, 10240, 23591,
    155276, 89374, 29973, 64602, 35648, 215609, 161078, 171069, 51454, 134991, 181516, 98695,
    118076, 128459, 66920, 14715, 24965, 114993, 48971, 135381, 163436, 34527, 41353, 80496,
    82513, 202470, 104803, 4356, 92677, 78021, 171098, 2405, 130426, 53351, 48521, 121404, 64957,
    104863, 39295, 24549, 57185, 112532, 24580, 221832, 43556, 68628, 200399, 53491, 191732,
    148223, 166605, 189966, 138830, 181624, 165914, 121883, 112997, 57606, 32157, 243078, 109976,
    65023, 3265, 251118, 2228, 253155, 243130, 43099, 80842, 265345, 117972, 114227, 152739, 3348,
    271112, 207214, 256271, 86069, 120818, 243328, 161583, 12389, 317095, 166769, 153007, 152781,
    209276, 253004, 189029, 15283, 232801, 279309, 3587, 252918, 36327, 138197, 2867, 57438,
    152157, 138585, 13564, 68612, 171422, 283111, 253300, 78525, 68136, 200406, 195380, 118928,
    265439, 67204, 211833, 36469, 156654, 43685, 156509, 171688, 177652, 105793, 115573, 58664,
    129715, 164787, 117900, 243233, 11163, 112334, 155635, 309674, 206209, 258603, 164223, 252987,
    252708, 120843, 261849, 51826, 80938, 263249, 197740, 42307, 250309, 13164, 36246, 43324,
    198229, 43391, 198244, 192332, 58278, 118208, 289265, 57407, 159516, 177494, 205686, 42680,
    4044, 209368, 198307, 24696, 308878, 78616, 183648, 132524, 243399, 203810, 256382, 152280,
    177172, 137019, 32572, 101824, 39685, 24254, 67575, 227063, 68963, 235141, 118509, 297230,
    259039, 69671, 295307, 308957, 317540, 148809, 53581, 300785, 148956, 280124, 266435, 195652,
    167552, 186598, 44790, 70858, 265551, 152361, 90746, 6261, 208395, 149867, 45450, 318309,
    356513, 239110, 343218, 313513, 245289, 206866, 275204, 140853, 124688, 256707, 294315,
    258281, 346083, 46429, 335803, 46682, 296004, 312831, 46808, 130185, 344875, 310263, 340097,
    279555, 152659, 97001, 176087, 245868, 49244, 350861, 281131, 176134, 246070, 203519, 97572,
    47422, 246411, 108496, 314856, 286594, 208863, 21182, 202067, 62748, 357648, 151582, 265718,
    266646, 302457, 265078, 80039, 246633, 300101, 313724, 98158, 80098, 246784, 281672, 356157,
    40226, 246820, 27403, 48118, 63082]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [9076, 37830, 27473, 89, 40274, 164278, 164249, 55089, 143018, 258492, 38284, 22809, 246936,
    22434, 54340, 103773, 164300, 231396, 22788, 35297, 9499, 23708, 127002, 82156, 50909, 131586,
    81036, 86850, 130263, 206052, 10107, 91561, 133629, 117809, 185138, 38159, 31689, 30989,
    131699, 260706, 101087, 33678, 176355, 29958, 226073, 91577, 250458, 10903, 99606, 146779,
    23629, 104220, 34860, 236688, 55806, 219634, 83545, 37628, 164769, 104789, 92574, 252789,
    37354, 109940, 290187, 129871, 241999, 134827, 163078, 80804, 170387, 197656, 240196, 164543,
    92041, 65113, 53079, 215419, 33908, 2083, 11821, 131508, 77428, 92262, 159227, 98945, 138877,
    114646, 147699, 93383, 110322, 176735, 115604, 77110, 220385, 51673, 28132, 83731, 111563,
    257064, 10047, 219662, 41392, 219538, 118008, 137652, 238273, 242243, 252800, 128060, 170728,
    175707, 104747, 185612, 191892, 13239, 115165, 115220, 134249, 90185, 201691, 115262, 94193,
    49700, 175746, 253047, 253292, 238225, 78581, 12757, 53226, 186072, 225797, 115495, 68822,
    136763, 14012, 77824, 203917, 253533, 342297, 69603, 253658, 259092, 253701, 209473, 249734,
    49138, 363063, 153833, 212383, 256567, 261569, 270052, 79364, 190811, 72541, 295797, 213087,
    152635, 355188, 331281, 189786, 199265, 324303, 255674, 219214, 279110, 21872, 338587, 126742,
    75234, 311010, 136869, 85290, 297285, 311526]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [37830, 27473, 40274, 232092, 48196, 22565, 55089, 100670, 143018, 104110, 29891, 22490, 48214,
    131582, 258492, 98415, 22809, 54899, 48246, 50909, 134114, 80533, 203297, 31412, 9598, 104424,
    54567, 111940, 55182, 99536, 80244, 214893, 170160, 49588, 133625, 242953, 240210, 109598,
    161565, 34319, 76207, 10107, 130387, 113793, 209123, 82500, 133975, 91511, 55219, 159327,
    129455, 81036, 51145, 10869, 55468, 64660, 86701, 92574, 37354, 98653, 251721, 99805, 159660,
    48444, 87362, 34860, 37903, 55881, 188681, 80804, 197656, 247020, 250937, 92591, 155218,
    215419, 146601, 266710, 28988, 28993, 183220, 131508, 14220, 191892, 200238, 119207, 51526,
    238225, 85982, 77875, 261747, 76771, 54529, 51673, 28132, 104951, 23352, 257064, 23403, 82229,
    219538, 302539, 183504, 118008, 80604, 164769, 104789, 98810, 147069, 161092, 2554, 56821,
    175661, 191838, 56417, 247142, 247165, 243209, 25621, 250329, 51933, 200269, 58826, 14649,
    58328, 231800, 115262, 94193, 123004, 135041, 114646, 173580, 170785, 119768, 211373, 53226,
    270334, 24826, 93383, 105818, 220374, 195543, 32132, 314540, 214123, 209473, 353426, 263698,
    16352, 16530, 336209, 178433, 254004, 363063, 44752, 244630, 217073, 256567, 299719, 249798,
    59640, 196643, 261569, 305938, 270810, 251998, 358569, 174719, 298838, 311336, 331281, 163984,
    189786, 136534, 279110, 339687, 126738, 75234, 246842]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [9076, 37830, 27473, 27782, 22565, 100670, 143018, 54899, 143027, 48214, 134114, 38284, 22809,
    131582, 98415, 22788, 50909, 80533, 231396, 246936, 103773, 22434, 27936, 38348, 203297,
    55182, 184824, 302001, 82156, 76207, 9686, 90954, 133629, 23708, 176355, 240210, 34319,
    248693, 9499, 55806, 161565, 38159, 104220, 10107, 232532, 260706, 51145, 55881, 37628, 91740,
    86850, 10903, 129871, 129455, 101087, 81036, 236688, 188683, 83545, 41392, 112001, 92574,
    37354, 215419, 136939, 175707, 191892, 166640, 166669, 159660, 131674, 28034, 34860, 1413,
    80804, 247020, 55468, 23629, 238273, 98810, 92591, 137979, 98653, 53079, 258422, 87394,
    266319, 28993, 11821, 203332, 77428, 92262, 243209, 197466, 90185, 115262, 94193, 12699,
    39101, 93383, 290187, 261747, 77110, 32132, 51673, 28132, 104951, 87362, 230677, 10047,
    183504, 250937, 164769, 104789, 51714, 147069, 242243, 33908, 161092, 171115, 192110, 28988,
    120993, 56417, 276375, 170728, 131508, 197455, 104747, 14220, 42429, 25621, 250329, 51933,
    200261, 14649, 49700, 175746, 177004, 290656, 119768, 211372, 238225, 78581, 270334, 85982,
    225797, 110322, 105818, 220374, 195543, 77824, 115622, 161880, 253533, 358354, 113120, 214123,
    16352, 116595, 254004, 363063, 162093, 44752, 117041, 44805, 212383, 256567, 299719, 249798,
    182362, 59640, 196643, 261569, 17593, 217224, 59851, 233692, 361308, 270052, 190811, 7426,
    204778, 305938, 289817, 270810, 72568, 295797, 330055, 355188, 47146, 206602, 90884, 189786,
    199265, 324303, 199716, 188478, 21872, 338587, 75234, 246842, 311010, 339783, 297285]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [80212, 40274, 232092, 22565, 258492, 55089, 9266, 22809, 98415, 48246, 22788, 109572, 31412,
    164300, 50909, 54567, 35297, 111940, 9598, 99536, 131699, 242953, 83535, 49588, 225680,
    133625, 129871, 119707, 130387, 240210, 31689, 85889, 185138, 38159, 30989, 75731, 91511,
    120256, 82500, 104220, 131586, 260706, 51145, 113793, 55881, 37628, 250458, 33678, 23629,
    22923, 226073, 36112, 101087, 23050, 104473, 170387, 209123, 55468, 219538, 146779, 252789,
    65113, 11908, 231800, 42588, 154423, 99805, 159660, 54368, 241999, 200883, 111563, 188683,
    23610, 23403, 197656, 10344, 232654, 104789, 159159, 242243, 215419, 173750, 240327, 146601,
    134966, 266712, 2083, 222276, 131508, 109940, 121549, 136939, 77428, 243209, 159227, 25621,
    253047, 147699, 138737, 92454, 32132, 159327, 83731, 37903, 163078, 10043, 219662, 118008,
    80604, 92591, 147069, 33908, 161092, 92689, 192110, 243302, 128060, 220033, 42137, 175661,
    163473, 243474, 170728, 247165, 137007, 65594, 58694, 14220, 185612, 253173, 134249, 114532,
    242372, 58328, 201691, 177004, 129652, 253292, 211373, 256362, 53226, 94014, 68822, 136763,
    220374, 176735, 77875, 115604, 15575, 24225, 161880, 253535, 253658, 259092, 314540, 253701,
    44097, 353426, 249734, 313620, 79086, 254010, 139980, 5893, 44752, 244630, 217073, 196643,
    204778, 174719, 330057, 84947, 213087, 277464, 284008, 189786, 327960, 74082, 126261, 110880,
    307231, 126742, 311010, 85290]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 75396, 40274, 27472, 29847, 30944, 40789, 103794, 91407, 54368, 75512, 34202, 83134,
    235659, 222159, 127154, 119825, 29958, 48246, 230854, 63177, 99536, 235645, 22826, 164300,
    82060, 55089, 435, 98436, 130031, 54567, 232504, 75731, 86771, 258502, 117783, 33742, 109572,
    91511, 49588, 158868, 9423, 9471, 133625, 109598, 226073, 537, 76108, 209118, 9600, 242953,
    34436, 27982, 200183, 98467, 37200, 131055, 309318, 23112, 50934, 23352, 249219, 10199,
    170497, 85889, 219662, 104473, 10043, 37628, 250458, 33678, 197656, 100339, 120526, 10886,
    35384, 159001, 10498, 183845, 200883, 83306, 76302, 34311, 38444, 86304, 300114, 118008,
    41091, 80748, 101437, 51117, 32174, 76042, 28069, 10256, 164683, 87095, 184647, 206069, 86031,
    164752, 104922, 38483, 241199, 23610, 50308, 104975, 171000, 136911, 91907, 91843, 37937,
    1096, 103488, 83731, 103992, 63994, 112246, 1597, 10240, 250930, 55959, 104539, 170376, 10078,
    11047, 82333, 37895, 64769, 160607, 114192, 226227, 184624, 77252, 175596, 77287, 28859,
    42137, 120818, 266077, 2649, 57125, 197740, 243156, 166293, 80629, 164027, 77247, 113841,
    173346, 159159, 54644, 242243, 215419, 87007, 66504, 243290, 207171, 90047, 1856, 137465,
    131841, 252696, 225774, 251726, 203867, 134966, 163473, 121404, 147117, 103537, 53109, 25273,
    243474, 161583, 87438, 275282, 181516, 39295, 12389, 131192, 129985, 185553, 128149, 37990,
    28246, 207145, 258618, 203331, 258556, 39335, 243359, 92262, 197882, 252777, 65594, 281784,
    159227, 153192, 122167, 24588, 238296, 185650, 98912, 197014, 147935, 250503, 192332, 100404,
    181596, 248986, 271193, 290663, 118314, 4034, 191732, 263486, 147699, 99805, 25973, 293230,
    24225, 147759, 32157, 102591, 64868, 206425, 159093, 222350, 225737, 161092, 98675, 131799,
    191616, 170609, 226333, 232412, 66534, 258707, 243418, 297629, 247104, 65362, 36190, 83665,
    2532, 252708, 143188, 2554, 91965, 153152, 68485, 121423, 243470, 188960, 155918, 147314,
    247440, 184235, 105027, 202587, 252751, 109800, 215334, 184203, 185331, 285192, 85956, 130042,
    58694, 138390, 128206, 156118, 258748, 249299, 337506, 128252, 13342, 316781, 132410, 210176,
    235057, 232995, 3653, 93128, 99688, 36363, 105399, 3717, 98750, 278694, 262702, 132435,
    205684, 119207, 154328, 147618, 148126, 4680, 243673, 106403, 133761, 49731, 211373, 220270,
    24123, 53224, 216093, 173902, 258585, 53519, 68371, 81581, 30548, 283058, 224487, 115604,
    99064, 170975, 247669, 80823, 56701, 152038, 211983, 252987, 256271, 173750, 41660, 121335,
    201564, 56535, 136691, 11364, 92860, 267538, 159430, 138058, 256298, 188735, 14469, 216146,
    200261, 80735, 14535, 34571, 106137, 58400, 93188, 43832, 144540, 36368, 249487, 43497,
    191964, 258821, 115280, 173865, 176971, 101337, 258837, 68642, 258853, 58536, 253411, 171471,
    115358, 258867, 127679, 77612, 67361, 25946, 14047, 89899, 134324, 4784, 77875, 117900,
    100381, 290434, 181665, 36016, 58826, 176959, 232739, 57438, 84227, 57452, 32440, 93874,
    24619, 101798, 84258, 25754, 340119, 36494, 176735, 330861, 249537, 279128, 94282, 238340,
    78826, 325895, 78850, 91176, 139156, 359458, 297828, 249590, 177798, 282836, 303988, 244070,
    214448, 259039, 237206, 312001, 192611, 107173, 261537, 15996, 69603, 244213, 5148, 154563,
    107216, 259059, 154576, 244241, 148662, 259081, 198464, 346212, 171793, 259184, 353426,
    110555, 317540, 259247, 70100, 139595, 347211, 171838, 249673, 300785, 313898, 253846, 182052,
    263755, 161136]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [183978, 259280, 249734, 361643, 70240, 195658, 107491, 259311, 139778, 265833, 157146, 5687,
    5704, 184430, 312188, 174348, 26168, 259324, 279160, 221668, 322248, 94864, 36696, 139980,
    118706, 113333, 146073, 244694, 195696, 309902, 291565, 103136, 95081, 268088, 128691, 291620,
    353732, 249769, 251321, 35099, 271527, 348490, 238830, 299765, 95218, 345501, 228082, 258449,
    244821, 257744, 259381, 250892, 289061, 247983, 342455, 214514, 95309, 44957, 196653, 244857,
    349464, 359339, 86520, 132759, 123677, 360566, 279274, 259514, 135535, 149945, 259557, 7185,
    241410, 273657, 259594, 124036, 259603, 174487, 7253, 124096, 340951, 315618, 314095, 254512,
    158051, 259727, 217735, 18246, 140784, 46122, 254566, 343019, 259781, 259807, 248087, 206866,
    190873, 245322, 150381, 259845, 140853, 182517, 314564, 248169, 200532, 268942, 258288, 79536,
    275148, 259891, 286097, 314182, 248297, 259967, 132994, 353314, 46351, 249117, 256735, 60820,
    60887, 259976, 205808, 72903, 7955, 260021, 245661, 260058, 345638, 310199, 130715, 33055,
    154941, 183469, 346621, 242530, 333315, 96658, 50507, 309295, 314218, 158450, 278259, 8370,
    223135, 19372, 279536, 223143, 312494, 314236, 260080, 26738, 335346, 260108, 19508, 146320,
    288290, 221088, 141416, 361489, 321124, 97157, 306898, 281084, 90869, 97324, 310681, 97380,
    27060, 47400, 352353, 290157, 260238, 248457, 218647, 223185, 260293, 151264, 260316, 203519,
    62270, 62276, 250084, 314323, 260326, 189817, 260345, 108132, 260362, 323525, 199425, 312571,
    341987, 20533, 231079, 230498, 20574, 339553, 117277, 214219, 260415, 246326, 180446, 269633,
    272116, 328961, 97759, 196530, 142226, 20935, 182839, 296235, 310415, 229568, 274740, 214574,
    85090, 142267, 335416, 314389, 314856, 169491, 37054, 208863, 126330, 151346, 235412, 47578,
    50121, 119695, 250238, 47633, 255643, 151658, 260579, 310712, 126661, 260592, 240004, 260620,
    260629, 307231, 133463, 279252, 129247, 304887, 246784, 175287, 27390, 260668, 47978, 40226,
    206181, 27403, 209039, 98258, 98275, 142918, 200120, 88332, 109392, 48070, 62971, 175543,
    98343, 85290, 336641, 188590, 314495]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 30941, 27467, 54784, 29829, 54811, 49465, 126976, 37837, 75452, 75475, 163200, 40836,
    127060, 164249, 33628, 75494, 246919, 136153, 119840, 35297, 249193, 22624, 63220, 91458,
    33573, 53925, 129871, 252536, 34787, 389, 119927, 27575, 169971, 23004, 30989, 9513, 34780,
    654, 708, 54354, 38295, 232004, 85835, 249173, 131699, 257024, 49532, 226027, 88855, 89137,
    242983, 242940, 203306, 120026, 33710, 50909, 35567, 63802, 85540, 173101, 184857, 184882,
    222179, 80264, 241999, 49543, 260706, 240887, 111580, 52966, 35369, 76453, 64140, 129482,
    103376, 55212, 51666, 104546, 89416, 86850, 209123, 40407, 251604, 41389, 830, 146795, 89355,
    213710, 232142, 155508, 265293, 10486, 252687, 24256, 80310, 80490, 27868, 55784, 164734,
    11114, 30061, 120289, 251114, 42045, 261833, 261849, 28937, 265391, 130332, 186177, 91010,
    10174, 1419, 111563, 75830, 120406, 102529, 247044, 88941, 111138, 76260, 76838, 226043,
    77228, 219730, 89951, 100995, 54074, 252800, 155750, 1916, 272840, 81254, 56480, 272976,
    170728, 80719, 13164, 39365, 207258, 135177, 263372, 152077, 260778, 143368, 14634, 58328,
    43845, 48595, 144721, 138311, 195380, 58606, 114993, 160921, 159009, 114341, 55625, 91903,
    64490, 88918, 252589, 159381, 253159, 185475, 2291, 3348, 131915, 66549, 144272, 261877,
    102627, 261871, 252822, 53363, 78184, 241621, 147816, 226821, 103580, 39008, 200916, 92294,
    198215, 147867, 32315, 163521, 115136, 3580, 279823, 32343, 176575, 147914, 105323, 37644,
    36327, 14510, 83727, 85669, 58465, 166874, 243900, 320568, 42612, 177366, 49996, 39559, 52859,
    28605, 66961, 39571, 52051, 78525, 67098, 253350, 3076, 24741, 122581, 84408, 155992, 305270,
    14133, 257946, 341015, 306258, 309645, 116078, 339853, 204079, 359713, 139565, 84434, 340301,
    253701, 306394, 244311, 300782, 16496, 329911, 359490, 313426, 328823, 161176, 186688, 233453,
    44752, 336944, 44862, 261078, 261093, 261113, 196453, 295704, 329547, 145203, 179191, 187351,
    72541, 304442, 72633, 18574, 258281, 33015, 140919, 308086, 335336, 125086, 79679, 179625,
    308211, 254889, 125236, 125329, 239471, 46886, 360434, 275074, 353575, 237825, 355406, 362852]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [235618, 9139, 117, 65, 40804, 9286, 22655, 232518, 274762, 89, 75703, 22788, 214699, 31111,
    63626, 83363, 27593, 158858, 91413, 88731, 342, 236169, 51315, 83545, 170522, 219676, 28780,
    50764, 85520, 38376, 83229, 214951, 75896, 181332, 85580, 105286, 251080, 128316, 63643,
    90945, 155248, 1645, 203220, 136922, 56061, 236598, 240177, 33683, 89729, 203660, 166026,
    65900, 65447, 252918, 15346, 25644, 2978, 263406, 166933, 13730, 170953, 323275, 356264,
    258117, 330911, 148825, 287988, 140523, 290713, 299946, 124908, 81918, 141445, 297117]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [117, 80231, 40804, 22369, 9286, 54937, 119873, 33555, 246959, 34746, 478, 158858, 85303,
    164659, 34836, 91413, 232082, 237272, 27593, 100777, 85428, 50764, 211008, 90945, 76137,
    28780, 258492, 83161, 55027, 83229, 145488, 31265, 1552, 100912, 75896, 56031, 202462, 55870,
    64034, 23403, 183871, 240177, 219676, 33683, 130387, 159406, 65820, 115231, 1583, 55755,
    136922, 55841, 31448, 155481, 185490, 127631, 170678, 65900, 164949, 121630, 252918, 251080,
    224895, 25644, 66920, 57492, 263406, 114678, 68812, 77906, 321828, 204127, 212167, 117022,
    291532, 7821, 314992, 363637, 355788, 141445]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [235618, 22369, 80231, 49498, 91419, 9286, 33555, 22655, 246959, 89, 34285, 219453, 22788,
    274762, 297606, 99564, 75703, 27585, 100777, 103433, 31111, 342, 34746, 237272, 28780, 200170,
    100912, 163078, 83545, 83161, 85520, 38376, 83229, 91549, 145488, 75896, 202462, 76137,
    236598, 99673, 232654, 258492, 63643, 1645, 23672, 109728, 31448, 23403, 65023, 166026,
    185490, 243302, 65820, 65900, 164949, 300132, 252918, 191380, 119189, 43556, 2978, 283111,
    166933, 13730, 68804, 323275, 113116, 212167, 153833, 287988, 140523, 290713, 214267, 279555,
    141445]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [235618, 117, 40804, 50736, 22655, 54937, 119873, 200155, 89, 478, 164659, 85303, 91413, 34832,
    127186, 27593, 214699, 236169, 83363, 158858, 251513, 85520, 88731, 145488, 90945, 224310,
    31448, 272806, 170678, 114764, 50764, 258492, 83161, 211008, 83229, 100912, 136922, 56031,
    76137, 64034, 240177, 219676, 33683, 213713, 251080, 68812, 38376, 55027, 214951, 155248,
    63885, 203220, 202462, 164737, 88703, 38605, 23403, 236598, 89729, 159406, 185490, 127631,
    164949, 42213, 138425, 276345, 252918, 128316, 224895, 25644, 41797, 263406, 114678, 166933,
    13730, 356264, 340761, 262602, 320689, 204127, 116577, 118984, 217458, 287988, 299946, 355788,
    317085, 213113]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70c0 : List Nat :=
  [22313, 82018, 126976, 37837, 22369, 27593, 48158, 136153, 75605, 249193, 30992, 117, 40292,
    258492, 129949, 33555, 119873, 80231, 127060, 49511, 34746, 54937, 397, 82087, 113820, 49482,
    100655, 27628, 146, 22809, 232092, 22624, 160461, 85428, 37649, 246917, 75494, 85303, 35297,
    22509, 251513, 100777, 33643, 335, 9407, 246959, 83161, 50235, 183242, 34836, 127263, 163285,
    242981, 143059, 31265, 120026, 27552, 50823, 38407, 260731, 76387, 209123, 302055, 38353, 478,
    251606, 64034, 237272, 85540, 181406, 55561, 49543, 101100, 793, 219676, 91835, 159327, 11114,
    155481, 28780, 163300, 130387, 89137, 91010, 89416, 33683, 265293, 33696, 263213, 103376,
    318459, 120140, 10174, 75830, 104424, 88941, 31448, 76838, 120256, 214241, 41334, 10731,
    232004, 36112, 80754, 1552, 222030, 159009, 91903, 164730, 111138, 120383, 136596, 38850,
    11943, 242879, 24286, 1413, 23050, 64490, 84070, 55841, 23403, 237876, 260748, 224851, 260761,
    222534, 33755, 260876, 57606, 91154, 242889, 224310, 63914, 222235, 144863, 64185, 56031,
    243247, 155601, 160950, 81098, 185475, 104647, 42079, 11567, 127727, 247312, 155750, 104863,
    49682, 260821, 251744, 205671, 183640, 186229, 58328, 148005, 51526, 66922, 170785, 78525,
    12742, 128591, 14095, 305266, 25990, 1035, 55607, 23240, 55784, 219625, 89561, 136922, 247044,
    76370, 219578, 262530, 309620, 24310, 165155, 165175, 159381, 34348, 1745, 41492, 2396,
    128039, 166099, 91026, 120814, 162683, 241278, 28992, 241577, 272976, 57062, 183617, 276345,
    103580, 92294, 36280, 251072, 226907, 232720, 209299, 222449, 118283, 215991, 224895, 13518,
    222464, 13554, 58469, 267619, 262348, 102264, 106325, 135288, 129666, 29212, 173580, 343890,
    4124, 279858, 226642, 105619, 52123, 278602, 24741, 115573, 15544, 84388, 84408, 43745, 32605,
    203839, 76551, 243078, 243062, 27878, 55755, 243014, 202462, 170362, 56178, 243130, 92601,
    112334, 117951, 340411, 131895, 54074, 53292, 160628, 185490, 207191, 127631, 56777, 176466,
    153315, 92751, 127635, 207116, 247346, 175661, 170678, 2041, 155197, 102627, 261849, 48526,
    191838, 260809, 341794, 243209, 56662, 241621, 122021, 138042, 25436, 147533, 247548, 90170,
    102739, 152077, 135188, 345595, 247552, 176886, 223653, 42459, 115207, 14510, 101732, 4518,
    247231, 138551, 36041, 131414, 83891, 3813, 261932, 166819, 41797, 166339, 138630, 48581,
    200373, 57492, 165680, 253079, 49996, 129652, 110251, 232914, 66246, 133786, 278617, 302627,
    200406, 12720, 253348, 68812, 122529, 122570, 251165, 135339, 106823, 40546, 93411, 181855,
    94129, 24206, 15137, 244060, 186339, 207735, 36528, 329823, 190481, 84434, 271033, 206645,
    16028, 340301, 69671, 358120, 348209, 253700, 238609, 116285, 294790, 261018, 279385, 32782,
    328823, 157170, 313906, 314677, 330301, 116955, 44752, 117022, 202858, 265551, 336944, 123413,
    303430, 71004, 135448, 350174, 251354, 95279, 59640, 178885, 249817, 273554, 242433, 280410,
    298239, 338739, 261078, 261093, 161493, 45686, 326119, 145122, 131483, 344569, 245075, 300374,
    237673, 213947, 268606, 245253, 323748, 290330, 248122, 251647, 273863, 269095, 360430,
    168547, 351453, 61261, 311304, 161204, 239471, 168956, 141445, 182673, 237825, 218554, 282732,
    300168, 133245, 113971, 351482, 338449, 194562, 33394, 255382, 246373, 169464, 110880, 151297,
    279217, 21252, 235436, 47594, 62726, 151510, 364063, 52384, 117437, 301516, 219109, 180876,
    21639, 199842, 136059, 33460, 248608, 21959, 126735, 336139, 246822, 109353]
private theorem eq70c0 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -3, 1) (0, 1, 1)
  c70c0 = m70c0 := by decide +kernel
private noncomputable def c70c450 : List Nat := [126858,85254,99524,48139,49449,248670]
private theorem eq70c450 : m70c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -3, 1) (0, 1, 1)
  c70c450 = m70 := by decide +kernel
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -3, 1) (0, 1, 1)
  (c70c0 ++ c70c450) = m70 := (fastChain eq70c0 eq70c450)
private noncomputable def c71 : List Nat :=
  [75475, 261381, 27467, 30941, 22297, 50764, 33569, 33628, 127186, 255, 9513, 53925, 75662, 9288,
    27575, 209101, 34797, 249173, 169971, 63278, 55027, 224032, 211008, 176294, 104200, 181291,
    51666, 22908, 109672, 196601, 119840, 175637, 163436, 226097, 225708, 242821, 506, 88855,
    54354, 241999, 30139, 120621, 55870, 213710, 38182, 77964, 50909, 252687, 98524, 215099,
    30061, 145700, 279733, 31689, 89951, 206732, 181423, 252800, 147468, 129614, 42331, 235781,
    252761, 57926, 57190, 237952, 257628, 39559, 114764, 24256, 80310, 80490, 27740, 65027,
    138004, 155668, 261833, 83788, 166720, 303264, 1901, 261295, 120843, 81254, 41728, 262320,
    242124, 163580, 39389, 226894, 248972, 279823, 267384, 176575, 352718, 192318, 14564, 81453,
    243900, 220227, 25740, 144721, 90296, 67098, 110275, 77788, 92501, 261523, 114993, 14133,
    36556, 192677, 148626, 204127, 300782, 44862, 6261, 95397, 123933, 228365, 146226, 124087,
    124361, 179191, 217838, 163963, 174839, 117375, 318120, 356740, 294718, 180943, 255655]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [54774, 54784, 219417, 52744, 260, 178, 40956, 34797, 33629, 55027, 255, 80281, 119840, 242821,
    91413, 9288, 246965, 64478, 144830, 55741, 88449, 226097, 80336, 103433, 524, 55219, 134916,
    89704, 50736, 235952, 211008, 219518, 23820, 113793, 104487, 55870, 939, 251590, 270958,
    75859, 320516, 127418, 38498, 120621, 10229, 188683, 28767, 111986, 159041, 165188, 57685,
    43123, 220096, 48691, 263314, 57165, 145943, 267594, 14135, 80244, 24256, 28360, 27740, 30139,
    155276, 50283, 120406, 235670, 1628, 155218, 37357, 32219, 236561, 271107, 81191, 38796,
    83788, 1901, 101524, 209188, 261295, 197933, 152118, 65458, 247461, 215547, 41742, 121630,
    39389, 163594, 13346, 115136, 36291, 207450, 66850, 237952, 135222, 210202, 3708, 175731,
    13470, 101771, 131431, 37412, 52007, 2939, 77788, 220372, 92501, 67496, 30116, 15776, 297860,
    244234, 244261, 204127, 261322, 216989, 244677, 32895, 143489, 71253, 7647, 217851, 286132,
    321080, 213208, 341655, 310349, 180430, 182821, 242592, 277736, 103724, 211293, 184999]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [54774, 54784, 30941, 33569, 219417, 178, 260, 52, 34797, 27575, 255, 40956, 33629, 249173,
    9598, 50909, 9288, 103433, 242821, 219518, 55741, 235952, 176294, 224949, 163436, 252687,
    51666, 23820, 100912, 113793, 55870, 188688, 155591, 42331, 270958, 63278, 75859, 506, 134916,
    98524, 10229, 188683, 939, 181423, 57685, 209188, 220096, 128141, 128160, 31937, 145943,
    211083, 4237, 114993, 14133, 80244, 24256, 28360, 27740, 30139, 155276, 1628, 219566, 37357,
    236561, 38796, 83788, 120843, 197933, 247460, 215547, 41742, 144963, 137849, 155927, 13346,
    115136, 267384, 36291, 207450, 352718, 237952, 81453, 230080, 131431, 37412, 181624, 77788,
    156540, 220374, 92501, 244234, 342388, 139917, 216989, 244677, 32895, 204462, 143489, 7647,
    245289, 217851, 286132, 20415, 341655, 269561, 180430, 182821, 175062, 318120, 277736, 103724,
    211293]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [37269, 261381, 30941, 31055, 22297, 89, 50764, 52744, 31077, 219417, 127186, 40956, 80336,
    89241, 27575, 50736, 75662, 9513, 261600, 249173, 55027, 34797, 77937, 64478, 202434, 63278,
    176294, 104200, 164659, 119840, 200155, 224032, 214889, 524, 211008, 175637, 181291, 22908,
    196601, 38182, 506, 51666, 30139, 120621, 1255, 206732, 266045, 209188, 57926, 192318, 78581,
    134916, 104487, 38498, 215099, 55870, 111986, 145700, 213710, 31689, 159041, 165188, 207050,
    49666, 181423, 252800, 57685, 147468, 163494, 11821, 42331, 57190, 257628, 122482, 114764,
    67458, 144830, 75859, 241999, 24256, 38566, 50283, 41389, 160537, 222179, 65027, 37357,
    271107, 38796, 303264, 1901, 261295, 43123, 120843, 261642, 235765, 105056, 262320, 258637,
    242124, 138425, 39389, 248972, 211031, 176575, 352718, 237952, 210202, 3704, 175731, 25644,
    131431, 243900, 220227, 90296, 221861, 261523, 30574, 14135, 36556, 111229, 297860, 148626,
    204127, 233366, 116582, 16587, 32895, 6257, 95397, 124087, 124361, 179191, 217838, 217851,
    180430, 20975, 180595, 117375, 318120, 356740, 74737, 194950]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30941, 40775, 29825, 75439, 54784, 54811, 75475, 75452, 22369, 27585, 22809, 80231, 246919,
    258492, 249193, 100777, 219453, 242783, 9286, 30989, 35297, 34746, 27575, 22509, 34836,
    252536, 91458, 34285, 49482, 50909, 246959, 53924, 33569, 33555, 75703, 129871, 85428, 33842,
    176294, 104220, 478, 40979, 163078, 31689, 249173, 242981, 40462, 130387, 506, 100912, 55902,
    237272, 241999, 242889, 183871, 183178, 980, 22908, 11087, 297606, 209123, 222198, 145488,
    252687, 243078, 91903, 164730, 202462, 109728, 76838, 82379, 279733, 83161, 159327, 80490,
    215170, 1035, 75896, 10229, 76137, 76260, 31448, 89416, 23403, 52966, 163436, 28937, 56178,
    91696, 89355, 35636, 76685, 76521, 191586, 251118, 253159, 185909, 164949, 260821, 166769,
    121883, 57606, 114993, 91154, 260706, 23820, 155276, 55755, 144863, 11114, 2167, 159381,
    65113, 185490, 23974, 272976, 104863, 11317, 197756, 263372, 81398, 31937, 186177, 13518,
    238139, 343890, 195380, 181624, 115573, 261942, 305270, 262729, 93411, 42003, 15137, 48971,
    77906, 160921, 27740, 247044, 183207, 165173, 156036, 104647, 2405, 164223, 91968, 261849,
    25246, 65900, 2083, 42231, 185290, 129614, 48545, 11908, 252761, 241621, 253173, 36291, 88502,
    176575, 31992, 134249, 14510, 250477, 289265, 58328, 57407, 258793, 85669, 58469, 66920,
    43556, 144721, 262719, 200399, 78525, 136763, 77788, 310528, 29373, 92501, 181855, 14133,
    170362, 89921, 164787, 261833, 131891, 3348, 252800, 243302, 120843, 190121, 262149, 56480,
    2720, 42254, 128133, 41713, 183617, 42307, 118076, 152781, 13164, 67680, 3580, 185676, 252918,
    234928, 105323, 2764, 36327, 191380, 250524, 90262, 43548, 42612, 114646, 39559, 253425,
    67007, 133786, 138311, 253348, 32054, 68804, 68865, 24935, 211963, 210898, 235141, 359588,
    350964, 244060, 37749, 139565, 84434, 90515, 271033, 166986, 249636, 206645, 253658, 295307,
    16232, 294790, 212167, 300782, 306472, 261018, 320307, 359490, 297309, 313426, 107648, 352558,
    160848, 233453, 5893, 70858, 140004, 244677, 217073, 17319, 162959, 212439, 123518, 44970,
    95397, 196459, 295704, 289736, 323748, 245264, 248122, 245289, 214267, 194037, 258281, 363637,
    245500, 81872, 146553, 79675, 354519, 282173, 355788, 284368, 8434, 320232, 363132, 229008,
    8630, 279555, 125547, 141445, 362852, 300168, 358451, 327960, 213292, 341655, 269561, 338441,
    260459, 74406, 315984, 151320, 110922, 318120, 255487, 264853, 314411, 62748, 151582, 126506,
    117437, 274405, 301524, 180943, 255655, 21639, 199842, 352085, 126735, 151807, 246820, 324802,
    142901, 136869, 270920, 256176]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 235618, 40838, 127060, 90932, 22350, 37837, 49498, 22655, 52, 33628, 91419, 169971, 22681,
    49532, 412, 163229, 232004, 22788, 98430, 164249, 23004, 9513, 257024, 103376, 203306, 49543,
    63802, 89137, 80264, 335, 80310, 76569, 176304, 63220, 103433, 35567, 51666, 830, 76453,
    155508, 38159, 200170, 84058, 129482, 99673, 127570, 265293, 10486, 89951, 176398, 242823,
    34780, 31265, 27727, 91010, 27868, 89330, 10174, 219634, 170387, 232654, 159063, 2228, 258607,
    261932, 131699, 708, 24256, 120569, 23672, 1419, 120406, 111138, 177189, 219730, 114190,
    49607, 41492, 102597, 114227, 155750, 81254, 261871, 32315, 152077, 279823, 32343, 147914,
    145943, 37644, 201691, 53163, 166874, 59032, 171422, 2978, 283111, 165759, 43589, 52051,
    166933, 13730, 323275, 357906, 253446, 36529, 356610, 339853, 257233, 253701, 308937, 212204,
    44307, 148956, 261993, 16496, 153833, 329547, 145203, 132961, 179191, 187351, 72541, 254598,
    330195, 239471, 355406]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [54774, 82018, 52, 40292, 75605, 75494, 27620, 23004, 50235, 160461, 242821, 104096, 219518,
    232004, 38407, 9598, 54937, 103433, 397, 37649, 120256, 33696, 23441, 232092, 130259, 103376,
    235952, 9740, 50823, 163300, 265293, 89137, 86701, 302055, 49543, 271068, 159009, 64185,
    56031, 31643, 219566, 200170, 1552, 51145, 113793, 129482, 939, 250783, 31265, 36112, 10174,
    1413, 23050, 64034, 89951, 198081, 14095, 63568, 101100, 89330, 55784, 243062, 104372, 222235,
    55841, 76387, 262267, 247168, 39345, 152077, 14617, 261932, 81589, 4237, 220374, 43745, 25990,
    32132, 28360, 80754, 75830, 188683, 219578, 309620, 321796, 219969, 49607, 41492, 309674,
    185475, 258603, 155750, 2041, 56972, 247423, 114412, 33755, 247142, 25315, 215547, 52808,
    121130, 260876, 183640, 243209, 144963, 98721, 115136, 176886, 186229, 223653, 145943, 161680,
    118283, 230080, 83891, 68566, 13564, 51526, 59032, 40546, 340301, 69671, 244234, 16101,
    259111, 70045, 328823, 313906, 314677, 342388, 247814, 44752, 117022, 265551, 163840, 143489,
    44935, 123559, 251564, 33015, 269095, 254866, 357577, 199270, 113971, 236503, 347146, 175062,
    110880, 47594, 336109, 311010, 85254, 48139, 49449]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [52751, 52, 98, 22350, 49496, 91419, 224032, 22565, 90932, 75605, 22681, 27620, 33628, 104110,
    214841, 23004, 22788, 131699, 242821, 127315, 235952, 412, 163229, 23441, 98430, 80264, 397,
    35534, 170159, 103433, 219566, 86701, 232092, 23050, 64185, 120256, 163300, 38159, 23629,
    130263, 200170, 50823, 243062, 51145, 176304, 323359, 146779, 224061, 28360, 28734, 36112,
    89330, 75826, 104424, 64034, 170387, 129482, 28090, 41137, 176398, 249388, 242858, 101087,
    89398, 111563, 104492, 51027, 232654, 117972, 258607, 154262, 64957, 263321, 49683, 137007,
    105063, 247168, 166874, 59032, 283111, 165759, 220374, 272948, 25990, 32132, 80754, 104514,
    188683, 196601, 240196, 77208, 219969, 43099, 65682, 309674, 114227, 175661, 33749, 57105,
    243513, 11865, 236008, 13121, 145943, 33995, 143211, 198244, 58318, 201691, 177494, 13564,
    209313, 51526, 135288, 171422, 165732, 154379, 42811, 32572, 4237, 122814, 67575, 216267,
    253535, 259111, 314540, 253701, 148956, 330478, 16496, 314677, 342388, 193207, 247814, 217033,
    103132, 265551, 187351, 72541, 358571, 273980, 240701, 294537, 229252, 205225, 281131, 229371,
    110880, 97878, 265056, 293060, 311010, 126902, 62980]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [27467, 126976, 117, 136153, 37837, 40838, 30992, 82087, 224032, 40292, 34797, 75494, 127060,
    85303, 49511, 75605, 160461, 9407, 22624, 80264, 33628, 34780, 242821, 119840, 63220, 169971,
    232004, 50235, 88855, 37880, 55870, 219676, 54937, 257024, 397, 50823, 49543, 51666, 1552,
    85540, 155508, 335, 9513, 271058, 251606, 10174, 89137, 33696, 10799, 225708, 89951, 232092,
    103376, 31265, 1419, 23050, 75830, 84070, 55841, 129482, 265293, 152077, 14095, 206990, 80310,
    36112, 91010, 27868, 159009, 55784, 222235, 41389, 89561, 64185, 63802, 64034, 232654, 53135,
    260876, 57926, 92294, 257628, 171422, 243062, 111563, 243014, 56031, 30061, 88941, 111138,
    262530, 226097, 176436, 41492, 43099, 185475, 54074, 127631, 155750, 2041, 102627, 261871,
    33755, 49683, 341794, 226821, 80719, 115136, 176886, 279823, 115231, 37644, 118283, 224895,
    13554, 121669, 51526, 57492, 49996, 25740, 129666, 12720, 40546, 155992, 341015, 192677,
    340301, 70045, 328823, 186688, 193207, 44752, 117022, 336944, 345083, 145203, 179191, 72541,
    314992, 33015, 269095, 311304, 239471, 240701, 218554, 300190, 199270, 97530, 110880, 117375,
    235436, 364063, 219109, 311010, 184999, 85254, 85264, 48139]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [30941, 261381, 27467, 22297, 37269, 126976, 37837, 89, 27593, 117, 40804, 127060, 129949,
    40836, 31055, 158858, 75494, 119873, 136153, 119840, 30992, 246917, 50764, 397, 27575, 53925,
    82087, 63278, 37843, 249173, 50736, 54937, 258492, 85428, 31077, 261600, 22624, 200155,
    100655, 34797, 49511, 9513, 89241, 251513, 33643, 88426, 127186, 85303, 232092, 49482, 34832,
    55027, 164659, 91413, 77937, 9407, 83161, 113820, 31265, 163285, 176294, 175637, 478, 335,
    63459, 181291, 224032, 211008, 88855, 242940, 27726, 120026, 90945, 91835, 181406, 31689,
    55561, 232004, 75662, 524, 302055, 209123, 130387, 202434, 242802, 145488, 49543, 104200,
    11114, 89416, 173101, 506, 1552, 55870, 30061, 164737, 219676, 213710, 41334, 222179, 89137,
    241999, 38566, 40407, 91010, 251604, 41389, 144863, 64034, 31448, 33683, 33696, 103376, 51666,
    24286, 27868, 22908, 84070, 88941, 111138, 23403, 11087, 35369, 145700, 38182, 31375, 38201,
    224851, 224310, 80310, 114341, 64490, 55985, 120621, 136922, 1255, 160537, 215099, 55841,
    64177, 247046, 240177, 155481, 111986, 41492, 42079, 164949, 163494, 38850, 11943, 260876,
    57926, 128536, 114764, 24256, 1583, 1035, 55784, 10847, 75830, 164734, 56031, 89704, 262530,
    196601, 265293, 65027, 34348, 243130, 92601, 206732, 185475, 100995, 54074, 38796, 147468,
    166712, 303264, 155750, 1901, 120814, 272840, 155197, 81254, 241577, 219813, 33755, 129614,
    105056, 262320, 42331, 57190, 138425, 152077, 252918, 251080, 176575, 192318, 57347, 15434,
    25644, 58469, 267619, 51526, 262348, 106325, 49996, 220227, 207288, 14802, 4124, 265416,
    226642, 176653, 68812, 278602, 24741, 159617, 206413, 155290, 243014, 202462, 24310, 131891,
    53292, 3348, 185490, 127631, 102608, 3419, 261295, 43123, 170678, 2041, 102627, 261871,
    267435, 260809, 272976, 170728, 104832, 104863, 53135, 260821, 114368, 57165, 341794, 138042,
    147816, 121630, 103580, 80719, 147533, 39389, 163521, 115136, 43284, 248972, 247552, 176886,
    115231, 36327, 352718, 209299, 14564, 247231, 36041, 36061, 131414, 83727, 175731, 101744,
    13518, 257628, 166819, 121669, 121691, 41797, 166339, 102264, 243900, 48581, 57492, 114678,
    144721, 66961, 39571, 23800, 90296, 12720, 253350, 58606, 84408, 14095, 122841, 42003, 203839,
    261523, 30574, 14133, 329765, 296455, 68983, 341015, 359588, 186311, 260960, 204038, 297860,
    340301, 204127, 261004, 116285, 294790, 359383, 118984, 329919, 313419, 328823, 5766, 116959,
    262422, 278186, 44752, 117022, 202858, 152328, 123413, 303430, 71004, 135448, 251354, 208354,
    308723, 6257, 95279, 337057, 95397, 310574, 273554, 103694, 87945, 146226, 145122, 72014,
    131483, 196453, 295704, 124361, 323748, 310075, 179191, 251647, 217838, 7821, 179225, 314992,
    305802, 18574, 258281, 33015, 140919, 319563, 363637, 269095, 60956, 315039, 201371, 351778,
    168631, 355788, 308211, 254889, 239471, 317085, 292318, 213113, 237825, 325805, 33394, 255382,
    20975, 180595, 99917, 191536, 117375, 272171, 318120, 235436, 111790, 364063, 117427, 356740,
    50138, 180876, 199842, 194950]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 29829, 75452, 163200, 35297, 49465, 75475, 252536, 80344, 129871, 23004, 63220, 219530,
    85835, 34780, 127263, 88731, 86850, 32198, 129482, 30989, 119927, 80264, 38295, 54354, 111580,
    89729, 36198, 83229, 1419, 104550, 83363, 89355, 261478, 65821, 226894, 143368, 114993, 31246,
    214951, 252687, 160921, 240887, 38605, 23906, 236598, 91696, 213713, 103891, 261833, 28937,
    56480, 251672, 89671, 39008, 14510, 128316, 4563, 88713, 159566, 28605, 38068, 266116, 262602,
    320689, 332609, 274956]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [82018, 22369, 22313, 52744, 37649, 27628, 75605, 219417, 33555, 40956, 40292, 160461, 35297,
    64611, 127003, 219530, 100777, 127263, 99572, 64478, 80344, 76370, 86850, 32198, 120140,
    242879, 159327, 38605, 237272, 266045, 209188, 80231, 246959, 134916, 23240, 120383, 89729,
    260761, 258637, 148005, 118283, 24644, 12742, 27878, 23050, 222235, 165155, 159381, 56777,
    128039, 176466, 153315, 82417, 65821, 85944, 261642, 57062, 236003, 56662, 226894, 223676,
    3631, 66922, 133786, 15137, 25990, 111229, 148626, 242433, 354411, 124087, 270985, 194562,
    47594, 359842, 21639]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [29829, 75452, 82018, 22369, 75475, 252536, 249193, 40292, 33555, 34780, 75605, 33569, 129871,
    160461, 63220, 80231, 119927, 86850, 100777, 22509, 35297, 88731, 120140, 127263, 159327,
    76370, 80256, 242983, 54354, 226050, 237272, 129482, 246959, 83229, 86645, 242879, 243078,
    160921, 23906, 28780, 31351, 183617, 143368, 114993, 31246, 252687, 23820, 75896, 222235,
    38605, 165155, 89729, 261833, 153315, 261478, 56662, 226894, 14510, 81453, 58328, 66922,
    159566, 133786, 122570, 332609, 124087, 245500, 361401, 141445, 194562, 250907, 234626,
    110880, 194700, 126400, 255663, 21639]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [82018, 52744, 75475, 40292, 27628, 75605, 34780, 30989, 160461, 40956, 63220, 23004, 667,
    64621, 219530, 127003, 127263, 35297, 86850, 80344, 100777, 80256, 88731, 99572, 76370, 32198,
    215200, 119927, 75696, 226050, 134156, 38605, 209817, 237272, 266045, 22613, 83229, 86645,
    242879, 314612, 104546, 28767, 236598, 83363, 120383, 196192, 89729, 131921, 65821, 143368,
    266116, 114993, 222235, 38498, 134934, 55675, 31351, 165155, 232676, 261833, 166047, 56781,
    1968, 85944, 261642, 56480, 38988, 130360, 316382, 101206, 236003, 243365, 121605, 226894,
    57338, 98941, 223676, 3631, 128316, 58792, 181760, 28314, 132467, 159566, 135283, 24644,
    38068, 263420, 128675, 242433, 354411, 274956, 270985, 346500, 194562, 180636, 234627, 194700,
    359842, 294718, 255663, 21639]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,3,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,1,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,3,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,1,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,1,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,1,2) (2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-1,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-3,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-1,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-3,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,-1,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-5,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-7,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-5,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-7,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,-3,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-1,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-3,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-1,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-3,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,-1,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-5,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-7,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-5,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-7,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,-3,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,1,2) (2,-1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,7,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,5,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,7,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,5,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,3,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,3,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,1,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,3,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,1,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,1,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,7,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,5,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,7,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,5,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,3,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,3,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,1,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,3,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,1,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,1,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,1,2) (2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-1,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-3,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-1,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-3,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,-1,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-5,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-7,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-5,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-7,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,-3,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-1,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-3,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-1,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-3,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,-1,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-5,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-7,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-5,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (4,1,2) (8,-7,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (4,1,2) (4,-3,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (4,1,2) (2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo6.R09.PosX
