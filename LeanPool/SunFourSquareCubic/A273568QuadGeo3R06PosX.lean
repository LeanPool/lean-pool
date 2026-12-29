/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R06Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R06.PosX
/-- Packed bitset 0 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask0 : Nat := sunMask% [
  "f1cf8ff1cf3ff18f8g14/5ff8ff5df4fffff7fff8f0ff18f0ffd8f4ff5cfcff5ef4ffffffff58ffffddfdf",
  "ff8f1ff1ag111/0f828fffffff9faa8cg15/2f48ff2040f82359f9b150f8a160f82059f9f94ffe645fffff",
  "f1f82f6ffd6443f830f2fa315f98da8ffeefef98cc8g15/c88f9dc88fffffff99c88f98c88f98c89f99f99",
  "ffefccg19/98c8ff9acb9b98ff8f9cfffd98ff9g12/bdfffc9f9fff998ff99d8ff8f98ff8998ff999cff8d",
  "deffcffffff9fffffdddffcb99ffff9fff92181802fc4b02f8880g12/25f880a1f0812fa2b3a1888fa380f",
  "02ba2a3a18480g18/75dfcc31919ff1e49163f6a363e23267a2e2g12/67fba2e3ba266ba233fbbbbb63e62",
  "2eba223efe6e667e666ffffff73a2f277fe6673b33f6fa23365f08241f03041ff8g13/cdf88fc1f104f3f2",
  "33f1ff1161f1004df4c5c1f480d5ff55ffffff5ff1f177f66675f55f6ff23f23aaa20dc830018880g12/85",
  "f88083b800298a31a1ca4889888affffff998f804fee44ffffff11b8f055fcc431880f09fc312181a021e1",
  "3175c5c4g12/a7f190b39111b18333a3eb222181002981f3a1958f65ef54ffffff3191f175d54439810f21",
  "a9110fc0800fc8b00fc880g12/4ff4c48f98c80f82338f88011f95f10f8101ffffff5fff55ffffff1f8ff0",
  "5fd44c3f800f0faf3127e2f22fe2f227a2f2g12/27f2f2ffb2f2f7aaf3a7aaf237b3f32fa2f3ffffff67e6",
  "f6ffffff3fa3f277f6f63fa2ff2fa2f389a8f801e0f101a0f0g12/9df8f881f0f1fbaafb91a8f0ffffff09",
  "a2f1ffffff45f6f4ffffff11a1f077f6f6b9a8ffffffff01828005c630018281g12/45f6c4819200018631",
  "8f8b2123a2f20982059586804fe644ffffff1382ff55d64431931f01af15b98ff8bbefbaffeffeg12/bfff",
  "bab9ffb8b98fb9b99f99b98fb8b98f9fb98f98fdefdcg13/ddfdcb98f9fffffff07818213d5330380cg19/",
  "93b002839233d7df570388029b9513ab9c9ag12/1384f257fc56338f0f47f4571580a023e23245c4c4g12/",
  "05f0c081f0400182318d884023e2f20b800181849145e664ffffff1180f0f5f444fdc64f01a01119919119",
  "c27f39808g13/1df481ddf444998235f988001980005dc4459b86805de645fffffffd80ff5dd454fb800f1",
  "9a0118dcf884de0b0g18/05f0809790004f8235959f194581100ff0818584804fe666fffffff580f055d46",
  "4fde44f8da9bd89a889f5ec7df1a089g12/15f199d1f1990fa23985a80909a029f9a00985b48fc7ef5dfff",
  "fff33b3fbd5f44dffffff01a01bf38c8ff1c43ff5848g14/5f59ff1940fff8e7ff19d1ff1842ff9840ffba",
  "6fff5ef6ffffffff184fff5d64ff3ae6ff1a4ff059f801fd7ff018680g12/0ff28091f311018231f98a008",
  "98f8819820189869f55f755ffffff1182f0f5de4431860ff1a2131fb19101c0b0118080g12/55f4c4f5d4d",
  "401a2f1f1c880018080098081a3a6a275f7dg13/77f6e631808f45a09109f48f23ef3f2184cg14/5f48fff",
  "ffff01863fa9cc8f41842f4dc44f9795df5fe64fffffff1184ff5dd44f31840f01a51f3fa3a23be2323fa2",
  "e2g12/3ff3bbbbb3333bb2b3ffffff3ba2223ba223bbb7b77fe666ffffff7ff6f67fffff3ba2ff3ba23311",
  "b1912be03001a090g12/35f195f5b11401a6b595b91101af1109b15191bf9167e676ffffff31a0f255f474",
  "ffffff89a8d9g108/63aaa2ffffff67a2a2g24/63a233e3aa3263f222efeeeffbbfbfe7f676ffffff73a2f",
  "a77fe66ffffff63f2332ba3ea01c07001c1c0g12/05f4c8c190400f8271898fe88b98caf9f0f18f8ec245e",
  "6c4ffffff91c0f0dddcfcb1805f01f0516fcfc6edcffcg18/65ffc4e5df4f65cf75e5efc4e5ef447ddf45e",
  "5cfc4f5ef44ffffff75cff475df757fef4f75ffd5"]

/-- Packed bitset 1 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask1 : Nat := sunMask% [
  "f18f8ff1cf3ff18f8g14/5ff8ff5df4fffff3fff8f0ff18f0ff98f0ff5cfcff5ef4ffffffff18ffffddfdf",
  "ff8f1ff1ag111/0f828fffffff8f8a8cg15/2f48ff2040f82359f9b150f82140f82058f9f94ffe645fffff",
  "f1f82f4ffd6443f830f0fa315f98d88ffeefef98c88g13/dfc88f99c88fffffff99c88f98c88f98c89f99f",
  "99fdefccg19/98c8ff9ac99998ff8f9cfff998ff9g12/9dfff89f9fff998ff9998ff8f98ff8998ff9998ff",
  "8ddeffcffffff9fffffdddffcb99ffff9fff92181802fc0b02f8080g12/25f080a1f0812fa2b3a1888f218",
  "0f02ba2a3a18480g18/75dfc431919ff1a09163f2a363e23263a2a2g12/67f3a2e3b22263a233fbbbbb63a",
  "2226ba223e7e6e667e666ffffff73a2f277f66673b33f6fa23341f08041f03041ff8g13/cdf88fc1f100f3",
  "f233f1ff1141f1004df445c1f48055f755ffffff5ff1f177f66675f55f6ff23f23aaa201c830018880g12/",
  "05f880819800018a31818800898888ffffff818f804fee44ffffff1198f055fc4431880f01f81121818021",
  "c13165c5c4g12/25f190b19111218331a3ab222181002981f1a1958f65ef54ffffff3191f175d54431810f",
  "21a1110f80800fc0300f8080g12/4ff4c48f98880f82318f88011f91f10f8101ffffff5ff755ffffff1f8f",
  "f05fd4443f800f0faf1127a2f22fe2f227a2f2g12/27f2f2f7b2f2f7a2f3a7aaf237b3f32fa2f3ffffff67",
  "e6f6ffffff3fa3f277f6f63fa2ff2fa2f389a8f801e0f101a0f0g12/8df8f881f0f1fbaafb81a8f0ffffff",
  "09a0f1ffffff45f6f4ffffff11a1f077f6f6b9a8ffffffff01828001c230018281g12/45f6c48192000182",
  "318f8b0123a2f20982018186804fe644ffffff1182ff55d64431931f01af11b98ff8bbefbaffeffeg12/bf",
  "ffbab9ff98b98fb9b99f99b98f98b98f9fb98f98fdefdcg13/ddfdcb98f9fffffff03818213d13303808g1",
  "9/839002038233d7df570380021b91138b9c9ag12/1380f257d456338f0f47f45701808023e23245c4c4g1",
  "2/05f08081f00001823181880023a2f209800181849145e644ffffff1180f0f5f444f5c44f01a011199191",
  "19c03f19808g13/1df081ddf444198231f988001980005dc4459984805de645fffffff980ff5dd454f9800",
  "f19a0118d8f8805c030g18/05f0808590000f8231959f110581100df0018584804fe644fffffff580f055d",
  "444f5c44f8da99989a889f5e47df1a089g12/15f19991f1190fa23981a80901a009f9a00981b48f45ef5df",
  "fffff33b3fb55f44dffffff01a019f1848ff1c43ff1848g14/5f59ff1940fff863ff19d1ff1840ff9840ff",
  "3a6fff5ef4ffffffff184fff5d44ff3a62ff1a4ff018f801fd33f018280g12/0ff28091f311018231f18a0",
  "0898f8809820181869f55f755ffffff1182f0f5d64431820ff1a2111f919101c0b0018080g12/45f4c4f5d",
  "4d40182b1f18880018080098081a3a6a255f7dg13/77f6e631808f01a09101f48f23ef3f01848g14/5f48f",
  "ffffff01863f898c8f01840f4dc44f91959f4fe64fffffff1184ff55d44f31840f01a51f3ba3a23be2323f",
  "a2a2g12/3ff3b3bbb3333bb233ffffff3ba2223ba223bbb7b37fe666ffffff7ff6f67fffff3ba2ff3ba233",
  "11b19101e03001a090g12/15f191f1b11001a23191b91101af1109b11191bf9167e676ffffff11a0f055f4",
  "54ffffff89a899g108/63a2a2ffffff63a2a2g24/63a233e3aa3263f222efeeeffbbfbb67f676ffffff73a",
  "2f277f666ffffff63f23323a3e201c0700181c0g12/05f0c08190400f8271898fc88998c8f9f0f18f84c04",
  "5e644ffffff1180f0dddcfc31805f01f0516fcfc4edcffcg18/65ffc4e5df4f65cf75e5cf4465cf446ddf4",
  "5e5cfc4f5ef44ffffff75cff475df557fcf4f75ff55"]

/-- Packed bitset 2 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask2 : Nat := sunMask% [
  "g573/bfbg24/7ff7fffff5f5g23/d7ff1bg160/7fbfffffffff5f8fff7fffffffcg15/5g11/5g10/efffff",
  "dg26/3fffffffffb33ffffffcffdffffffffdfefddffeg15/dffdf5ffffff9ffdffefefff7ff7g23/7f6ff",
  "fffffff7f7ffffff6fe77e7ff7ffefffdg13/7fd5ffffd5757fff7fffffffefefeg37/7ff77g12/bffdg21",
  "/9fcfffffffff3fc3af4fefffefffff2g23/affbfag11/7ffffff3fb3fbg15/7f7fffffffff7ff7ff7f7ff",
  "b3ff3fb7ffeg32/bg29/7g11/7f6ffffff1ff1g28/cg21/effffeg18/efeffaffffffdfeffdffefeefffff",
  "fdfdg11/dfffdfefffffeg32/bg20/effdffdfdg27/dffdg18/bfdg36/b3fffffffffb9bfffdfffefffdg1",
  "3/dffdffdffd7fbfbfag13/6g23/eg11/7ff77fffffff6ff7ff7ff7ffeff7fffff7ffffffff5fd7g14/4g1",
  "13/efffff6g35/7ffb3fffffff6ff91fffffffeffdccg15/9ff7ffd7dfffdffaff9g35/3g11/3g10/e5fff",
  "ff79ffff5cfffeg12/bfffff57fffffffffag111/efffefbg23/effffbg10/bfffffffafffbafffbffeg17",
  "/bffbffffffffbfffag13/6ff7g23/7f6g18/6fe5dc7fd7dfffe7eg19/7ff7f7ffc5efffe5ffffffff3feg",
  "24/7ffffffff7ff7ffffffff5fa5g17/7ffffffff3feg15/7feg33/bffffbg10/b3ffffffbfefbbffff3g3",
  "1/bfefffbfefffffffff2feg36/7g14/bff3g10/e7g11/3ffdff7ffffffff8ff9g152/7ff777ffffff6ff3",
  "3bg15/7f7ffffff7fe3g14/6ff3g218/"]

/-- Packed bitset 3 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask3 : Nat := sunMask% [
  "g609/7f5g231/dg11/dg16/dg45/dg11/dg35/bg175/dg51/bg23/bg23/bfbg41/bfffbfbg87/9ffdg28/d",
  "g57/dg19/dg11/dg68/dg32/dffdg68/bg37/7g97/dg17/dg119/7g47/7ffdg29/dff7fff7ffffdfffffdg",
  "35/7g23/5ffffffdffff5g23/5g344/3g26/7g22/b5g44/7g35/bg23/bg41/bfffffbg11/3g95/9ffdg212",
  "/7g221/"]

/-- Packed bitset 4 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask4 : Nat := sunMask% [
  "g575/bg33/5f5g23/dfff5g161/7fbg23/cg15/dg11/5g62/cg11/dffffdg23/5ffffff9g11/7g28/6g18/",
  "6fef7g27/ddffffdd75ffff7g49/7ff77g15/dg33/3ff7ff7fefffffffff2g23/bffffbg18/7g35/7ffff7",
  "ffffff3g89/9ffdg28/dg26/eg18/efeg14/dg26/dfffdfeg38/bg20/eg57/bg39/7g19/eg27/7g19/eg47",
  "/eg11/eg17/dg17/cg119/6g47/6fffdg12/dg15/dff7ffd7dfffdfffffdg35/7g11/7g10/efffffffdg28",
  "/dg10/eg117/bg28/bg18/eg41/bg125/3g47/5feg29/eg15/7feg107/efffffffff2g53/bg41/8ffdg164",
  "/6ff77g27/eg15/6ff7g218/"]

/-- Packed bitset 5 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask5 : Nat := sunMask% [
  "g575/bg27/7fffff7f5g27/3g163/bg23/cg15/dg11/dg16/dg37/77ffffffcg11/dffffdffeg20/5g47/6",
  "g11/7ffffff6fffff7g25/dg63/7ff7g16/dg33/3ff3ff4fefffffffff2g47/7ff7g19/7g15/7f7fff7ff3",
  "fbg36/bg50/9ff9g28/dg57/dg31/dfffdg40/bg56/dffdg58/7g19/eg27/7g19/eg47/eg11/eg35/cg119",
  "/6g35/7fff7fffffff6ffd5fffffffeffffcg15/9ff7ffd7dfffdfffff9g35/7g11/7g11/dffffffdffff5",
  "g23/dg10/eg165/effffffffbg23/bg12/eg42/6g21/ddg36/7ffffefffedffffffff7g35/7g11/5g29/bf",
  "eg15/7feg50/7g66/2g53/bg26/bg14/8ff9g152/7ffff7ffffff6g22/7ffffffffeg15/6g221/"]

/-- Packed bitset 6 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask6 : Nat := sunMask% [
  "g609/5f5g24/7ff5g203/5g11/5g62/dg11/dg23/dg11/9g209/7fd7g14/bg23/bg71/bg184/dg12/dg139",
  "/dg37/bg37/dfffffdfff7fbfffbg91/dfdg135/7g39/bfffffff7ffddg28/dff7ffd7ffffdffbffdg35/7",
  "g59/5g128/bg77/bg11/bg125/3g47/7g29/7g17/7g51/bg49/bfffffbg11/3g80/7ffdg11/9ffdg167/77",
  "g25/7ff7g14/7ff7g218/"]

/-- Packed bitset 7 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask7 : Nat := sunMask% [
  "ffffffffeffffbffeg17/cffdffefffffffffafeffffffffdfffffdfffffdffcffffffffdfffffdffdfffb",
  "ffffdag127/dg19/8fffef4fcf7f9f9g11/df5f9fffffffefdfffffff1fcfffffdf4fff9f6f2faf5g225/e",
  "dfcg21/dfafbfffbfffffff3g12/effff1f5g21/dfffef9f7fffdedf5g114/7bf7fa5bg16/ddffffd9fdff",
  "fff7g27/dfffdffffff5ff5f97ff7fe7df5g14/0dcff003ffc0g12/9fffc8efffee2dcf7fa3ff6eg12/9ff",
  "ff4ffefc4g11/055ffc4399f6f0dff75ffffff67e7f777f7e6g17/ag12/a3efe7fffffffbefffa3f7ffffe",
  "ff6ffffff73f7f377f77f7bb76g13/afcff8g22/ccefdfee2fe77fff9f75ffffff2fcfdg11/d5g12/7fd74",
  "fffffff2faf7fffffff2ffff7g18/bfffffffbffbffffffa7bff7g21/7f7ffffff3ff7f3f7f7f73ff7ff3f",
  "f7f3ffffff01edff47g16/9dfff899fdfbffefff91aff4ffffff09eg10/dfff4ffffff11fdfffffffef9bd",
  "g14/07cg21/dfffcc899feag18/0bcfff9ffff4ffefc4g12/77ff7f399f7f05af55ffffffbbeffafffffeg",
  "12/bffffabdfffabdcfffb9fffdfffffffdffffbdfffcfdffddg17/eb99g15/b7fff3g24/bbbfeab7ff7ff",
  "7ff77fffffffbff7fabfffeg12/b3fff2f7ff76bbg16/6fffff5fffcg13/ddfdcfcdffef4ddf7fefff6fff",
  "ffff4fdd5fddfdfffdffefffffff7dfdfffdfd4fffffffedffdfffffffbbefffbbffeg13/9dfdddddfdee9",
  "g19/efffdbfffcfdefcdfffffffdcdffdddddffbddeffdedddffffffeffdf9g21/dccbffdfbefffffbffff",
  "dg12/bffffdg15/df8ffffedfffdefbffdfdfffffff5edg20/9dfddfdffdff9ff77ff5ad6ffffffff9fd5f",
  "bfffffffefdfffffffb3f7fffdfdcfffffff9fa57ffffffff1c5fffff7eg16/dfff9fdfffffffff1bd7fff",
  "fffffdcd7ffffffffdefeffffffff5c5ffffdfeffbbf6ff5b5ffffffff3ff7ff0fffc2g12/dfffce9ffffb",
  "4ff77fffff6g11/5f9ff7fffff7d7fffffffff7f2ffff473fff6ffff773ffffff09c7ff9bffc8g19/dfdfe",
  "8deffff9cde5ffffff09cddfb3f7fffdf7dg13/7ff7e6b99dff45a5d1ffffff63efff7ff7dg14/dfdcffff",
  "fff65df7fe9cdefffffff4dcd5fdff5ffffe7ffffffff51c7ffddf55f79f56f45e57g13/3fffeg13/bffff",
  "bbbbffb3ff7g14/3bff7fbbf7f7ffe7e6ffffff7ff7f67fffff3fb7ff3fa7f3ffffff2ffdfa0ffff8g15/d",
  "fdfffdfe47g16/8fffff97g16/37fdfafffffeffffff8ffdf9g121/7f7f3g30/efef76ffffffeffffffbff",
  "fffff7f6fffffff3e7faf7ff66ffffffe7f7f3ffffff89fff80bf7f0g13/dfff8c9fffa0ff7ffa9fffdfff",
  "ffff9ffffcffff6fffff6ffffff91f7f0fffffffdf7ff8dfff9g108/"]

/-- Packed bitset 8 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask8 : Nat := sunMask% [
  "g258/7g21/5fdg37/eg230/dg23/ag33/5g29/7fffffffdg120/5g32/7g41/dfdffffff7ff5g14/8ffff0d",
  "ffff5g48/dffffcffeff6g11/dg12/9g11/6fe7f7fff7f6g17/ag60/7ff76g42/effffff3ff7g16/dg39/6",
  "fefffffffff2ffff7g18/bg46/7g18/3fffff3ffff3g12/5g64/6ffffff9ffdg26/dfeg26/eg35/dffeffe",
  "g20/dfffcfeg38/bg78/bffff3g30/bg23/effffeg17/eg24/6fffff5g29/7g17/7ffd5g22/dg14/eg13/e",
  "g65/eg11/cg11/dg15/effffdg59/dg15/dg11/dffbffdfdffffffffeg36/7g17/ddfffffffffeg29/a7g1",
  "16/bg82/effffffbfffeg121/7fefff7g29/7g41/dfcfffffffff7fffff6feg15/bg17/bffffbffffffbg2",
  "1/7ffff7f7g24/bfb7ffbfb7f7ffffff2g53/bg23/bg17/8ffdg125/7f3g57/7f7ffffffffeffeg12/eff7",
  "f7ffffff9ffffd1ffff1g17/bffffff3ff7g31/7ffffff9ffffdfffffffff7ffcffffdg108/"]

/-- Packed bitset 9 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask9 : Nat := sunMask% [
  "g50/ag53/ag155/ef7fdg13/df5g39/af5g250/dfeg33/7g29/7ffffedf5g117/7fag18/dg14/7g31/dfff",
  "ffffff5f9ffffff7ffdg14/5ffff05fffdcg24/7fff7fffff7g13/dffff4fffff4g11/0ffffff7fffff5ff",
  "f7g155/7g13/7g16/7g24/7g11/6ffff7g36/efbg24/7f7ffffff7ff7f7fffffffff7ff7ff7f7ffffff6ff",
  "fffcg31/efffdfbfffffffff7g53/dg23/dffffcg30/dffffdfffffcg24/cfag14/afffffeg17/bfffffff",
  "feg26/efffffdg96/effffeg69/dg12/7g15/dd5g78/dg30/dffffcg14/cdg11/dffffedddfffffffffdf9",
  "g21/dfcffffffeg28/dg15/df8fffffffffdfffffdfdg45/7ffffag36/7g17/7g11/dg23/dg16/bg11/ddg",
  "10/eg11/cdg26/7ff7ff4fffdg13/dffffeffffff6fff7fffff7g11/5fdffffffff7g11/7faffffff7g17/",
  "eff7fffffffag42/7g14/7g26/6fa7f3g16/dg29/7fffcg11/df5fffffffffeg11/cg17/ef7g36/bffffff",
  "fff7g23/7g17/7fefffffffff7ffffafffffffff7ffffbg54/dg17/7ffdfag12/cffdfdg123/7f3g32/eg2",
  "4/7f7ffffffffe7feg15/7f3ffffffcffffc4ffff4g17/cffffff6ff7g20/effff6g15/7g11/7ffcffffdg",
  "108/"]

/-- Packed bitset 10 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask10 : Nat := sunMask% [
  "g104/ag175/5g37/6feg230/cg23/ag33/5g29/7fffffffdg147/dfffff7g41/dfdffffff7ffdg14/1ffff",
  "01ffff9g12/bg10/e3fff7fbffffeg12/dffff4fffff6g11/cg12/1g11/eg10/eg17/ag12/efeg15/eg76/",
  "efffffebfff7g55/6fefffffffff2ffff7g26/bfffffffffafbg26/7ffffffbg11/3ff7ff3ff7f7g12/dg3",
  "5/dfbffdg30/9g29/dg28/effbffag18/dfffffdffffdfffffeg24/cfaffdg17/eg12/bffffbfffffabfff",
  "ffbg65/bffff3g26/bffag24/effffeg42/7g35/7fff7g13/dfff5fdffdg17/dg14/eg44/dg34/eg11/cdg",
  "11/dfffffdffffffffeffdf9g27/dfbg11/dg33/dg11/dfffffdfdg45/77fffag13/dg40/7g116/bfffffe",
  "ffffeg71/effffffbg20/7fffffff9g21/dg11/dg12/dg34/dffffb5f9ffffff6fffff7g29/7fff7fefcg2",
  "3/efffffffffdfcfffffffff7fff7f5feg15/7g17/bffffbffbffb3g17/3fff7ffff7f7g17/effffff3ff7",
  "ff3fafffffffff2g32/dg20/bg41/8ffdg125/7f3g30/efeffeg21/7f7ffffffffeffeg15/7f7ffffff9ff",
  "ff90ffff0g17/afffffa3ff7ffbffffdg12/cffff6fffff6g11/cfffffffff7g116/"]

/-- Packed bitset 11 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask11 : Nat := sunMask% [
  "g258/5g21/df9g33/7g234/dg21/dfag31/3f7g21/dfffffdf7fffdeff5g114/7ff7fbdg17/dg14/7g38/7",
  "ff7fd7fffff7ffdg14/9ffff0d7fff4g17/affffffbg23/9ffff4fffff7g11/4dffff5ffff7f9dfff5g150",
  "/3ff7g16/dg29/d75fffffff3fbfffffffff2ffff7g65/7ffffff7ffff7fffff7bfffff3ffff3ffffffa7e",
  "fff67g102/cg21/dffffeg35/dg22/7fffff7fcfefffffffffbbeffag18/bffffaffffffbdg70/b7g34/b7",
  "g22/ag17/b3fffff7ff7fbg42/dfdg29/ddffdg17/dfffffffdg21/beffffbg53/bg17/dcffffddfdfffff",
  "fffdeg14/dg54/bffffdg15/dfffffffdfffdffbffdfdfffffff5eg21/9dfdg29/ddfbfffffffeffffffff",
  "fb3f7fffffddfffffffdfedg116/3ff7ff6ffff7g17/effffff5ff7g18/df9ffffffff7f7fffffffff7f6f",
  "fff573fff7g122/3eg24/dg28/ddfffffdffffeg22/dfdfff5edg44/bff7g20/bff7ffffe7g11/7fffffff",
  "fbff7ffbfb7ffffffff2fffff5g47/bg23/37g16/8ffdg125/7f3g49/bfffffff7f7fffffffbe7feffff77",
  "ffffffeff7f3ffffff89fffd0bfff1g13/dfffbffffff1ff7g20/eg10/7ffffff91f7fffffffffdf7ff8ff",
  "ff9g108/"]

/-- Packed bitset 12 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask12 : Nat := sunMask% [
  "g40/6fffff7g21/efdfffeg11/dg13/7fffag444/dfdg21/efafff6g17/cfffff7fffff4g29/7fffffffdg",
  "141/efffff777fff773ffffff7ff5df5ff5dffff6c4fffff7fffffffffdffffffff7ffdg14/6ffef0fffff",
  "1g15/efffffe763fff73affefecg11/dfeffcffeef6g24/1ffeffffffff2ffdf1fffdf4g17/affbff3ffff",
  "ffafefee2fad5f3fffffeffdcg15/ddg11/d6fafadf9g42/3ff7fffffeff3ff7fffff7g32/3ff6ef6feff3",
  "ffffff2ffff6fff6f2g20/b6f2ffffffafbefe3fb7g19/7ffffffbg11/bff6ff2ff6f3ffffff6ff6f3fffc",
  "g14/bffefafff7f3ffffff9fbdfdg30/9fedffffffffbffcg14/dg31/bffbg11/dffbfffdfdfdfdg35/dfb",
  "ffdg35/bfffffafffffbff9fffffeg11/efdffffffeg36/bff7f3g26/bffafff7f7ffffffffbffffff7ffe",
  "ffffeg42/6ffffffff6g24/6f7ff7ffffdcef6ff6ff5ff5ffeff6fffffeg26/4g14/6fffffeg23/6effff7",
  "ffff9dfffff5g10/e6dfffeeg10/ccg11/cfffff4ffffffff6ffcf1g29/37ffff7fffffd6fff5fffffffef",
  "ffccg15/dg11/c6ffffdfdfffffffffcg29/7fffff77fffacefffacfffff5dffff4cg33/a6g116/bg40/bf",
  "ffeefafffffbffffffffeg17/effffffffbfffeffffeg11/4fffff4f4g15/efefff6f6ffffffffccefffe5",
  "dfffffffffe6e6g27/4eg13/2g35/3fffffafcfffcfeg27/9fcfffffffff7fffff6feg12/efefff6g23/77",
  "7fffff7g15/77g22/eg11/6ffffeeffffffff2g31/bfffffffffdfbdff8fffff9g13/eeg26/8ffcg125/ef",
  "3g30/efeefe6ff67g16/6f6ffffffffeeg14/6ff6f7ffffff1ff7f1fff7f0g17/afff7623ff7739fffed8f",
  "ffdg10/ec6fffff6ffffff9ffeg11/6g116/"]

/-- Packed bitset 13 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask13 : Nat := sunMask% [
  "g575/bfff7g29/7g29/7g156/7fffff7bg22/eg70/efffffef7fffff7efffffeg13/efffffeeg29/efffff",
  "fffag10/6g20/bffbffffffafeffe2fbfff3fffffeg86/7fffffeg44/3ff6ff6fefffffffff2ffffffff6f",
  "6g21/6f6ffffffafbffe3fb7g19/7g21/6ff3ff6g17/eg23/7f3g42/bg61/bg17/bg47/bg38/bfffffeg72",
  "/bg34/efffff7ffffffffbfffffffffeg47/6g33/7g10/eefeffeff7g41/6g119/7g34/bg12/6fff7fffff",
  "ffeg32/eg47/7fffff77fffeg12/7fffff7eg33/eg162/eeg16/eg17/eg12/eg16/6fffff6f6g15/efefff",
  "6f6fffffffffeeffff7g11/6eg28/6eg13/eg35/bfffffafefffeg29/bfeg15/efeg117/2g53/bg14/eg26",
  "/affeg127/bg36/6ff7g17/7g10/eg15/6ff7g218/"]

/-- Packed bitset 14 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask14 : Nat := sunMask% [
  "g40/eg27/eg35/ag470/ag33/7g29/7g161/77fffffff7ff7ff7ffffffff7f6fffff7g18/7g22/2fffffbg",
  "23/ebfffffbffffeg14/effeffeff6g36/affffbfffffeg20/bffbffffffefefefafafffffffffeg83/bg1",
  "1/3ff7g44/7feff3ffffff2ffff7g26/bfffffffffefffff3fb7g19/7ffffffbg14/7ff2ff7f7fffffffff",
  "7g40/bg33/bg166/bfffffag14/eg11/eg45/bffffbg26/bffag14/bfffffffffeg47/7g33/eg11/ef6fff",
  "ff7g41/eg14/7g30/effff7g11/7g10/e7ffffeg11/eg18/7ffffffff6ffff3g29/b7g11/6fff7g11/eg29",
  "/6g52/77fffafeg17/eg34/7g116/bg45/efffffffbg35/bfffeg16/7fffff7g53/7g44/6g35/7fffffefe",
  "fffefeg29/efffffffff7fffff6feg117/2g47/efffffbg41/ag130/3g30/efeffe6ff77g16/7f6fffffff",
  "feg15/7ff7f7ffffff3ff7f3fff7fag17/affffea3ff77fbfffefag16/6fffff6g21/7g116/"]

/-- Packed bitset 15 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask15 : Nat := sunMask% [
  "g68/efffffeg25/7fffag470/bfff7g29/7g186/77ffff73ffffff7fffff7ffffffffefffffff7g41/2fff",
  "ff3g21/ef6g11/eg14/efffffeefeg27/effffffffaffffbg26/bffbffffffafefeeefefffffffffeg83/b",
  "ffffffffefffff7g38/3ffeef7fefffffffff2ffff6fff6f6g21/6f6ffffffeffffe7ff7g19/7g21/eff2f",
  "f6g41/7f7g54/bg154/bfffffeg14/eg11/effffffffeg36/bffffbg33/7g20/eg47/6g33/6ffff7fffffe",
  "efeff6ff7ff7g38/6g119/7ffff7g29/3g12/6fff7fffffffeg32/e6g270/bfffeg17/eg17/eg17/eg116/",
  "eg35/bfffffafefffefeg29/eg15/efeg117/2g43/bfffffffffbg14/eg26/ag130/bg36/6ff7g17/7feg2",
  "4/7g221/"]

/-- Packed bitset 16 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask16 : Nat := sunMask% [
  "g549/dg25/ag21/dfffff7fffff5g29/7fffffffdg153/7ffffffff7ff5ff7ff7fffff7fcg15/dffffffff",
  "7ffdg14/eg10/1g24/bfff7fffffffcg11/dffffdffeg27/9g11/2g10/6g17/ag18/6fef7f3g25/dg13/6g",
  "49/3ff7g11/7g44/6feff3ffffff2ffffffff7f3g36/7ff7g19/7g21/7ff3ff7f3g15/dg68/9ffdg26/dg5",
  "5/dfffdg35/dfbg38/bg20/eg57/bg59/eg47/6g35/7g11/6fffff7fffffeg35/6g119/6ffdg32/7g11/6f",
  "ff5g12/dg15/dg11/dfffffdfdfffffffffdg35/77fffffffffedffffffdffff7g34/a7g116/bg47/eg41/",
  "bfffeg16/5g25/eg20/e5dg10/7g44/6g35/7g11/cfeg27/dfcfffffffff7fffff6feg66/77g34/7ffffef",
  "ffffffff2g53/bg41/8ffdg127/3g36/6ff77g16/7f7ffffffffeg15/6ff7f7g216/"]

/-- Packed bitset 17 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask17 : Nat := sunMask% [
  "g220/cfffffffbg29/4fffbdffffff4fff5fffffff9ffffcg24/bfff0ffffff5ffafffffeg49/eg41/afff",
  "ag114/df9fffff1effffag12/7ffff2ffffff6fe7g20/bff7f6g24/7fb5ffffeff5g113/b6ff7g35/7fbff",
  "ffff6ff7g26/7ff5ffffffff7ff5g10/afefafff3feg41/cfcfcfffffff9g23/dfffffffff4f8fffffefaf",
  "ef2fe733fffffeg12/bffff2ffffffbfb7bbffffff6fe76g25/3fb7ff7ff7773fff2fffffffbfcfcg12/eg",
  "17/effffff3fa7bbffffff7ff7g26/bfcfffffffff3f8fff3fafffaffffb2fffffaffffbg12/3ffff7g18/",
  "7g29/7fbfff7ffff73fbfff3fbff3afaffbffffffag31/affbg60/dfdfddffcf7ffffffbg17/eg18/efeg1",
  "4/dg12/dfffffffff7fffdf1fcfefffffcff9ffefbag23/affffffff9fb9ffffffffcg51/9f9fdf3fdf7g3",
  "1/8f9fbfffffff4fcf4fffffffeg17/1fafff5fff7f3fff0fcfffffdf8ffbefeffffffffeg17/affffffef",
  "afbbffffffefefffffffffeg17/dfcdg10/cfffefaffbffffdfffc77g34/7g10/cf6g27/cfffffd77fffd7",
  "0ffff7ffffffffeffffcg30/efffbdffffffefffdfffffffbffdfdg15/dfffffffdfffdffbffdfdffadcff",
  "fef7g33/b7g10/ef6g27/b7fffff5g10/edg110/affffbbfffffeg22/affffffag11/eg11/ag17/bg11/bg",
  "122/dff3fefffag31/8fffffffff6fefffffffff9ffdg14/7fafffdfffff7ffdff0fafffbfbffbffffffbf",
  "fffbg17/bffffff3fb7bbffffff7fefeg10/7f7g12/7ff7ff7fffff3fe7ff3fb7f79ffddf2ff73feg29/0g",
  "41/3ff7ffdff57fffffff8ffdg122/effffag36/eff76g25/7fa7ffffff77ffffff6ff7f7efffffefffffe",
  "g17/7g11/4ff7fdg18/eg17/dff7fffffffdfff7ff4ff7f5g108/"]

/-- Packed bitset 18 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask18 : Nat := sunMask% [
  "g262/bg11/7fffffff9g33/4g258/effffff7g26/7f6g24/7fb5g203/5g11/5g18/3g43/efefffffffff9g",
  "23/dg11/9g11/7ff77g24/7g18/6ff77g25/7ff7ff7ff7f77fff7g49/7g41/bfefffffffff7feg15/ag23/",
  "bg67/bfffbg148/eg18/eg29/dg17/eg61/eg61/7g35/bg19/eg27/7fbfffbg13/efeg37/bg19/eg17/dfc",
  "g29/c7g46/eg29/cfffffd7ffffd78ffff7ffffffffeg47/eg32/dg11/dffbffdg12/7g76/7fffff5g128/",
  "bg47/eg11/ag17/bg11/bg125/3feg45/7fefffffffffbg23/dg11/bg51/bg40/7ffffffffbff7ffbff7f7",
  "ffffff2ff7bg73/bff7ffdg11/8ffdg164/eff77g25/7ff7g14/6ff7f7g216/"]

/-- Packed bitset 19 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask19 : Nat := sunMask% [
  "g258/dfffbg53/5g234/7g18/7ffff2ffffff7g53/7ff5ffffeff7g114/7ff7g74/7g11/7ff5g108/5g13/",
  "6feff7g23/bffffffbfffbg37/3ff7ffffffff7fffag42/effffff3fffbg55/3fafffffffff2g77/7fffff",
  "7ffff73fbfff3ffff3g143/eg58/7fffff1fcg40/ag78/bg35/bfffbg37/bfffffffff7fbfffffeg13/eg2",
  "6/eg51/dg16/eg11/eg77/cfffffdfffffdf8g18/eg75/dg11/dffbffdg89/7fffff5g11/dg116/bg28/af",
  "fffffbg41/bg11/bg125/3feg81/dfffff7ffdff0fag45/7g41/7ff7ff7fffff3ff7ff3ff7ffffffff2ff7",
  "g74/3ff7ffdff77fffffff8ffdg212/eg11/eg35/5g44/7g11/7ff4ff7g110/"]

/-- Packed bitset 20 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask20 : Nat := sunMask% [
  "g258/5g23/9g29/bfff6g234/dg18/7ffffag33/7f6g24/7ff5fffffff5g153/7g41/5g11/5g74/9g23/dg",
  "11/9g11/7ff7f7g23/2fffffffff7g38/7ff7ff7ff7777fff7g49/7ff7g50/3fdfff7fefffffffff2g23/b",
  "g53/7fffff7ffff7ffffff3ffff3g116/cg26/eg35/dg26/dfffcfeg38/bg78/bg59/eg27/7fbg17/eg59/",
  "eg17/dg17/eg13/cg77/cfffffdfffffdfeg13/effffdg75/dfffffffdfffdffbffdfdg45/7g41/7fffffd",
  "g10/eg117/bg28/bg30/eg17/bg11/bg125/3feg57/bg17/7fefffdfffff7fffff7feg38/bg51/7fffffff",
  "fbff7ffbfb7f7ffffff2ff7g32/5g41/3ff7ffdff7ffffffff8ffdg194/7fe7ffffff77ffffff6ff7f7g21",
  "6/"]

/-- Packed bitset 21 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask21 : Nat := sunMask% [
  "g220/eg37/dg57/4fffffffffbg97/ag120/bg29/ag63/dg122/7ff7g37/bg48/7ff7g18/3g97/efffefbg",
  "23/bffffbg11/bg36/bg11/bfffag49/7faffbg36/bfefffffffff7g11/effffb2g77/7fbfff7ffff73fbf",
  "ff3ffff3affffbg41/bg95/eg48/dfffffffff7fffff5fcg10/bg29/ag72/bfbfff7fff7g33/bg39/3ffff",
  "f7fff7f7fff5fefffffffbffbg29/affffffffaffbg59/bffffffffcg77/cfffffdfffffdf8g18/eg75/dg",
  "11/dffbffdg12/7g76/7g17/dg110/effffbbg28/ag48/bg11/bg125/bfeg35/ag57/bfffffbfbg39/7g41",
  "/7ff7ffffffff3ff7ff3ff7ffbfffff2ff73g73/3ff7ffdfff7fffffff8ffdg434/"]

/-- Packed bitset 22 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask22 : Nat := sunMask% [
  "g13/01f13f3f33ff22337f8fb9bf32333ff677ff08115fffffff333f3f44555f00f59f1151ff0011ffffff",
  "ff8011ff40311f803fffffffff89b9af1f319f0f314f9fb9ef22332f2233ff88f9cffdf55f153fffdf755f",
  "11ff9f11751f02310fffffff98b9ff40311f409fffffffffc9b9ff7f33ff62115fcf99af62332f6f33af40",
  "114ff45f4f511f1ff4574fffffff51d11f4f190fffffff62b3ff60111f223fffffffff27f32f3f33bf2a33",
  "6fffffff26372g14/6776f333f3fef776ff6ffef33773f22332fffffff3233ff62333f44g10/01ff2f1fff",
  "9f02ff4f8fffaf22ff6f66ffef11ff5ff4ffcf11ff5f55ff5f23ffaf11ff1f00ff0fffffff05ffff44ff5f",
  "f89g15/dfddff62115fcf99bf62333f6233bffffffff4f55ff11f9fc455ff40ffbfd1555g13/4f55fff455",
  "5g110/33g18/99fff994ffffffffa3b2ffa3bafff194ff6ff6fffff1ff55d5fffffffff591ff2590ffffff",
  "ff099fff0993g217/d99fffffffff9f317f1f1fdf13f15f9f99fffbbfff3733g10/777f111fff55f55f31f",
  "5df55555f951f5fffffff1111ffd111ff223g15/3f33ff22336fffffffa2336f2633ffaabbeff6776f333f",
  "3f67776ff6f7af33f3ff33333fffffff223bff7b333f823fffffffff8fbdef9f19df8219ff8f9feff3337f",
  "a633ef8a99eff7555f931fffcf55ff82f5ff93515g13/8611ffffffff085fffffffff197f3fff7fbf0a5f4",
  "fffffff2a7f2faaffaf4f5f5ffd5f5f3b7f3f5d5f5f4cffcf19dg21/5dff1fcd5fffffffff557fefff5fdf",
  "475fcfffdfeff77fefffffff6f7fefff5fdfffffff4d5fcf5fffcfffffffcf5fcfffffff677fff655fff4f",
  "5g15/1f51df22336f8f99bf2233ff3333bfffffffff555ffffffff4554f00f58f55555f01510fffffff001",
  "1fff0111feabfffffffff89bfbf9fd9ff9bb9ffafb9bfaafbbfbbbbbffffffffcfddf999fdfccdddffffff",
  "f99d99fc9999ffffffff899ffffffff003fffffffff013f2f1f1fdf421f4fffffff323f2fffffff001f6ff",
  "f7fef111fff555fdff2ffff115f1f001fffffffff889fff445f5faebfffffffff23f32fffffff66776faff",
  "faf2f332f2633ef3f337ff6776f777f7f77f77faaffaf33733f2fb32fffffff22b3ff73333f88g10/0fbf2",
  "fbfbf9f423f5f9fbfbf227f2f667feffffffff57fcf99bf9f447f6f00ff9fffffff207f0ffffffff03fff4",
  "03f1f0f5fffffffff4575ff1f519f0a51cfffffff33737f227faf40514ff6776f575f5f66554f00f58f99d",
  "99f00f10fffffff0051ffff519f011fffffffff01317f1f11df57555f8f99ff22337f2233ff4455fff4555",
  "f111f5f44555f00f5df19535f00195fffffff1111ffc899df441fffffffff45392fdf999f5f3f5fcfbfaff",
  "63b2fe67bafdd99dff47dcfffffff44fd4f54fd9f55791f44190g13/44591f021fffffffff0f312f1f119f",
  "22114f9ff9efffffff3373bf11115ff45d4f733f3f45754f00f5ff1f711ff0118fffffff00f1ff60191f88",
  "9fffffffff89f9af9fd99f8ad9ef8f99afefffefbbbbbffffffffcddcff99f9ffdddcfffffff9ff99fc899",
  "8fffffff9899ffc8d99f9f9g11/b12f3fbbbf1f956fff99ef7ff76f7fffeffffbefffd54f3fbfff5fd54f1",
  "ff5ff1fd11f9f999g13/dfd55f13bfffffffff47f5ffff91ff46d5ff8f99ffe6f7ff22b3ff0291fff6ddff",
  "57ffff6fffff02f5ff13f1ff02f5ffffffff029fff5f91ff015fffffffff097f2f9fddff0f554g13/3377b",
  "f44f54ffc554f115f1f54554f02f7cf11551f44554g13/51551f001fffffffff23336f1f11df02514f8f99",
  "ef62336ff233ff0f134ff45f4f555f5f4f554fffffff11517g13/2215fff01f5ff01fffffffff2f3f2f1f1",
  "f9f031f4fafbfef333f3f32ffaf001fcff45f4ff19f9fc45f4f21ff8fdddfdg13/001fff501ff"]

/-- Packed bitset 23 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask23 : Nat := sunMask% [
  "g13/01f13f3f33bf22337f8fb9bf32333ff677ff00115fffffff333f3f44555f00f59f1151ff0011ffffff",
  "ff0011ff40311f003fffffffff89b9af1f319f0f314f9fb9af22332f2233ff88f9cff5755f113fff5f755f",
  "11ff9f11711f00310fffffff98b9ff40311f401fffffffffc9b9ff7f33ff42115fcf99af62332f6f33af40",
  "114ff45f4f511f1ff4574fffffff51511f4f110fffffff6233ff40111f223fffffffff23f32f3f33bf2233",
  "6fffffff22332g14/6776f333f3f6f776ff6ffef33733f22332fffffff3233ff62333f44g10/01ff2f1fff",
  "9f02ff4f8fffaf22ff2f66ffef11ff5ff4ff4f11ff1f55ff5f23ffaf11ff1f00ff0fffffff01ffff44ff5f",
  "f89g15/dfddff42115fcf99bf62333f6233bffffffff4f55ff11f1f4455ff40ffbf51511g13/4f55fff455",
  "5g110/33g18/99fff194ffffffff23b2ff23bafff194ff6ff6fffff1ff55d5fffffffff591ff0190ffffff",
  "ff019fff0193g217/999fffffffff1f317f1f1fdf13f15f9f99ffbbbbff3333g10/777f111fff55f55f11f",
  "5df55555f111f5fffffff1111ff5111ff223g15/3f33bf22336fffffff22332f2233ffaabbeff6776f333f",
  "3f67776ff2f7af3373ff33333fffffff2233ff73333f821fffffffff8fb9ef9f11df8211ff8f9feff3337f",
  "a233ef8a99eff7555f931fffcf55ff82f5ff93515g13/8211ffffffff085fffffffff197f3fff7fbf0a5f4",
  "fffffff2a7f2faaffaf4f5f5ffd5f5f3b7f3f5d5f5f4cffcf195g21/59ff1f455fffffffff557fefff5fdf",
  "475fcfffdfeff77fefffffff6f7fefff5fdfffffff455fcf5fffcfffffff4f5fcfffffff677fff455fff4f",
  "5g15/1f119f22336f8f99bf2233ff3333bfffffffff555ffffffff4554f00f58f55555f01110fffffff001",
  "1fff0111faabfffffffff89bfbf9f99ff9bb9ff8fb9bfaafbbfbbbbbffffffffcfddf999f9fccdddffffff",
  "f99d99f89999ffffffff899ffffffff001fffffffff013f2f1f1f9f021f4fffffff323f2fffffff001f6ff",
  "f7f6f111fff555f5ff2ffff115f1f001fffffffff889fff445f5faabfffffffff23f32fffffff66776fafb",
  "baf2f332f2233af3f337ff6776f777f7f77777faaffaf33733f2f332fffffff2233ff73333f88g10/0f3f2",
  "f9fbf9f023f5f9fbfbf223f2f667feffffffff57f4f99bf9f447f6f00ff9fffffff003f0ffffffff03fff4",
  "03f1f0f5fffffffff4575ff1f519f02514fffffff33733f227faf00514ff6776f555f5f44554f00f58f99d",
  "99f00f10fffffff0051ffff511f011fffffffff01317f1f11df57555f8f99ff22337f2233ff4455fff4555",
  "f111f5f44555f00f5df11535f00115fffffff1111ffc899df441fffffffff45392fdf999f5f3f5fcfbfaff",
  "63b2f663bafdd99dff47d4fffffff44fd4f54fd9f55791f44190g13/44191f001fffffffff0f312f1f119f",
  "02114f9ff9afffffff3333bf11115ff4554f333f3f45754f00f5ff1f711ff0110fffffff00f1ff40111f88",
  "9fffffffff89f9af9f999f8a99ef8f99afefffefbbbbbffffffffcddcff99f9ffdddcfffffff9ff99f8899",
  "8fffffff9899ffc8999f1f9g11/b12f3fb3bf1f916fff99af7ff76f7ff7effff36fffd54f3fbfff5fd54f1",
  "ff5ff1fd11f9f999g13/5fd55f139fffffffff47f5ffff91ff46d5ff8f99ff66f7ff22b3ff0291fff6d5ff",
  "57ffff6ff7ff02f5ff13f1ff02f1ffffffff029fff5f91ff015fffffffff017f2f9fddff0f554g13/3377b",
  "f44f54ff4554f115f1f54554f00f78f11551f44554g13/51551f001fffffffff23336f1f11df02114f8f99",
  "ef22336ff233ff0f134ff45f4f555f5f4f554fffffff11517g13/0011fff01f5ff01fffffffff2f3f2f1f1",
  "f9f031f4fafbfaf333f3f32ffaf001f4ff45f4ff11f1f445f4f01ff8fdddfdg13/001fff501ff"]

/-- Packed bitset 24 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask24 : Nat := sunMask% [
  "g111/7g12/dafffffffff7d4ffffdffff77afff77ffffffcg15/755fffffdfff759fff772g16/d9g125/2f",
  "fffffffa7f6ffffffff67fag20/3ffbfff7f7ffeffefff7f7ff67f2fffffffff7ffffeg113/9dg22/25dff",
  "ffddfffa7g22/5fffff45dfff4fffff15dg16/5ffffcddg111/77g23/df4ffffffffa7fbffa7g19/9ff55f",
  "5fffffffff5f1ff77f3fffffffffdg252/7g16/77g23/77ffff7ffff777fffff7g44/3777ffffffff277ff",
  "fef7fffag17/7777ff6f7bffbf7fff7773fffffffff7fffffffbffbg13/dfffffffff2fdfffffffff3f7ff",
  "fef7fffbg11/7fffffff5fffffffff3f77g26/dg23/affcffffffffbffaffeg17/bffffffffdfffffcff9g",
  "23/dffdg14/5ffeffffffff7ffcffffffff7ffeg29/cg62/2f76fffffbff2f7fffbf7g23/76ffff7aff7f7",
  "fff7f72g32/dg13/dfffffdg33/ddfdffffffffdfddg26/dg24/dfcg32/ddffffdffdg27/dffffddfdg17/",
  "affffffff6776fffffefff7fbffe77fffff77g16/77ffeffaff77f7fffff2g14/bffbffbg23/37g10/37ff",
  "fff7g22/7g17/67g23/5g10/57g10/a57eg14/afffffadfcffffffff7dfdff6d74ff4f7cff9ffdff6f76ff",
  "fffffff7fffffdfdg15/7f7fffffffff555ffffdffff77g10/d7g12/dfffd77ffffddfffd75fffff7fffff",
  "ffff5fffffdddff55g10/57dag20/e7faffe7fffffdfdg14/6ff6ff5ff9ff57d1ff67f6g14/cfd9fff5g11",
  "/7dfffffffff655fffffdfffffffffb77fff3d7fffffffff3fffff775fff6f5ffff7dfff677g15/adg16/d",
  "fdeffffffffedfefffddbfffffeffbg23/ddfcg10/d9fffffag14/8df9fffdg12/dbfffffffffd5efffdde",
  "fffffeg28/5fffff5fffff5dg21/dddff3g11/7g13/5fffffdfff7f7fffff7fff3f7fffffffff7g11/7f5f",
  "ff3f5fff7f7g17/dfff95g10/97f3g32/cffeffffffff1df9ffcfdcff6f7cff3f73ff6777g14/9dd9g14/3",
  "ff6ffffffff2574fffddeffaf7effa77fffff74g15/d54ffffffff9757g15/5fffffdfdg108/"]

/-- Packed bitset 25 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask25 : Nat := sunMask% [
  "g125/ag35/eg35/ag344/9dg23/7fffffdg34/67g10/55g17/7ffffcdg155/7g22/55f5fffffffff5ffff7",
  "7f3fffffffffdg252/7g17/7g24/7ffff7ffff7g52/3f7g17/7fffbg29/bfffff7773fffffffff7g10/bg2",
  "3/3g23/bg11/7g17/3g56/eg41/dfffffcff9g23/dffdg17/effffffff7ffeg41/cg71/bg35/6fffffeff7",
  "fffff7ffag52/dg33/ddg10/dg29/dg26/eg38/dffdg27/dffffddfdg44/eg44/ag14/bffbg45/7g22/7g1",
  "7/77g23/dg10/77g10/a77eg20/adfcg14/6df4fffffcffdfffff6f76g35/7g16/dg17/7g12/dg23/7g16/",
  "dffff5g11/7fag33/dfdg14/eff7fffffdffd7ffffe7g16/cff9fffdg12/dg11/7fffffdg11/7ffffd7g23",
  "/5g11/7g16/dg19/effffffffeffefffffbg53/eg14/affffffdg13/bg15/dg71/dfdg122/9ff3g32/cffe",
  "ffffffff3ff9ffeffeffff7fff7fffff6777g14/9dd9g14/7g11/3776fffddfffffffffb77fffff75g17/6",
  "ffffffff9g18/5g116/"]

/-- Packed bitset 26 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask26 : Nat := sunMask% [
  "g136/ddffffdg18/cg23/dfffff9fffffag143/bffffffffbg14/ag20/bg11/effeg164/bdfffffdffffbg",
  "42/dg161/dg16/ag20/9g15/dfdfffffbfffffffffdg358/bg17/efffffag23/eg71/bg113/eg80/eg226/",
  "dg106/dg71/dg49/bg65/bg86/eg157/ddg35/dg59/eg23/eg11/dg20/dg11/effeg46/dg21/bdg10/bg11",
  "/efdfffffffffeg38/eg15/dfffffffeg41/dfffffeg154/dg21/bg25/dg45/bffbg32/cffeffffffffbff",
  "9ffffffffeffefffffbffeg35/bg11/bdfdfffddfffbffeffbffffffffcg45/dg116/"]

/-- Packed bitset 27 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask27 : Nat := sunMask% [
  "g135/7ffffffdffffffeffff7ffffffcg15/755fffffdfff75dfffff6g368/25fffffdffffb7g28/75ffff",
  "efffffd5g17/7ffffeg138/dg11/7fbffe7g19/9ff55f5fffffffff5f9ff77f3fffffffffdg252/7g17/7g",
  "34/77g51/7g11/77g28/77f7g14/7ff3fffffffff7g46/3g41/7g71/eg17/bffffffffdffffffffdg44/eg",
  "53/cg178/dg34/dg65/dg43/dg27/dg25/bffffffff777g10/7fbfff7ffffff7g17/7fffffffff77f7ffff",
  "f3g14/bffbg39/7fffff7g22/7g53/7g12/57g22/dg16/7f7fffff7fffdfffff7g72/d7g12/dffff7fffff",
  "ddg11/7g33/7deg21/7feg11/dg17/6ff7ffdffffffffe7g16/eg18/7dfffffffff757g40/77fff7f5ffff",
  "7dfff77g34/dfdeffffffffeffffffdfffffffeg26/ddfcg10/dffffffeg14/eg233/9ff3g32/cffefffff",
  "fffbff9ffeffeff6f7eff7f73ff67f7g14/bffbg14/3g11/357ffffddeffbffeffb77fffff74g16/77ffff",
  "ffffd75g16/5g116/"]

/-- Packed bitset 28 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask28 : Nat := sunMask% [
  "g137/7ffffdg18/eg29/bfffffag344/9dg22/27fffffdg28/dg17/15g17/7g118/7g41/ag36/5ffff77g1",
  "1/dg252/7g47/7ffff77g52/77g53/7ffff77g10/7fffffffbffbg23/2g17/efffffbg29/3f7g51/affeg5",
  "0/bg41/7ffeffffffff7ffeg296/dg26/eg32/dg36/dg34/effeg59/ag17/bffbg83/67g23/5g10/7g11/e",
  "77eg20/edfefffffffffdg12/7fffdfffff7f7efffffffff7g25/7g16/dg17/7g58/5g11/7feg33/dg35/7",
  "feg21/dg22/6f7fffffdg15/3f7g23/5fffffffffeg38/effffffffeffeg59/eg46/7ffffddg41/7g33/3g",
  "73/dfff3fffff7g35/bffbg32/cffeffffffff9dg22/eg20/bg14/7ff7ffffffff2ff6fffddfffffffffaf",
  "ffffff77g26/9f7g16/dg116/"]

/-- Packed bitset 29 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask29 : Nat := sunMask% [
  "g34/dg41/ddfdfddg14/dddg39/dffdg14/effdcfffffffffbg13/dfdffd9g21/bg15/eg17/cfdfefffffe",
  "fffffffeddfefffffffdfdfdg15/dg16/eg22/efffag19/efffag20/bg11/eg47/bffag13/dfffffffffef",
  "feffffffffdfffffffdfffdg11/efdg17/dg44/dfffbfbbfffbbg16/9g17/dddg171/bfbfffffffffbdcg2",
  "7/d9dg14/adbffffbg257/bffffffbg16/bg23/bg12/bg44/efffeffeffffebbfeg28/bg14/eafbg45/bg5",
  "8/ceg26/bg19/ebffbfeag20/bg41/bg229/ebg16/effdfffbfbbg20/bg35/adbg57/bdg10/bg20/bfffbg",
  "11/dg133/ag26/eg28/dfffdg20/8ffffffbfbg145/efffffeffffffdg10/dbg34/dffbg20/eg36/dfddg2",
  "0/cffdg45/bg19/eg15/9fdg20/eg12/bg10/ag22/efffeg23/eg37/dffddg13/d8g154/efffffeffbffeb",
  "fdffffffffdg11/cefffffffbg14/eag23/bg37/dcffffffffbff9fffffffeeffefdffd9g37/ebbbg14/df",
  "dfeffffffffbfbffefffcg11/dg13/dfd9g15/bdfffffbg15/efbg22/bbg22/b9g10/dffffdfdg15/c8dff",
  "ffffff"]

/-- Packed bitset 30 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask30 : Nat := sunMask% [
  "g161/eg29/bg57/dfffffffefffffffffdfeg27/dg43/eg23/ag20/bg11/eg175/dfffbffffffbbg34/dg1",
  "73/bfbg39/dbg16/dbffffbg264/bg102/effefffffbbfeg28/bg17/bg45/bg113/ag20/bg296/bffbg20/",
  "bg36/dbg57/bdg10/bg36/dg133/eg26/eg60/bfbg158/dg11/bg97/dg21/eg84/9g35/bg37/eg23/eg220",
  "/bfffffdg21/efffffffbg77/deffffffffbffbffffffffeffefffffbg57/dg10/bfbffffffeg27/dbg16/",
  "dg116/"]

/-- Packed bitset 31 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask31 : Nat := sunMask% [
  "g97/dg41/dg21/eg25/dfffbg55/cfffffffffefffffffefffeg71/eg23/bg32/eg50/eg13/dfffffffffe",
  "ffeg16/dg15/efdg17/dg55/bbg16/bg193/bfffffffffbfeg28/bg15/afbffffbg257/bffffffbg16/bg2",
  "49/cg53/eag20/bg41/bg229/eg17/effffffbffbg56/ag59/bg11/bg20/bg237/bfbg158/dg11/bg34/dg",
  "23/eg38/dg129/eg12/bg10/eg26/eg23/eg37/dg17/dcg160/effbffeffdffffffffdg11/eeg22/eag61/",
  "deg11/bfffffffeeffefdfffbg37/eg17/dg50/bg15/bg22/eg83/cg10/"]

/-- Packed bitset 32 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask32 : Nat := sunMask% [
  "g34/dg41/dffdfdg15/dfdg39/dg21/cg23/dfdfffdg55/efdfefffffefffffffefdfeg27/dg39/efffeg1",
  "9/efffbg32/eg50/eg13/dfffffffffeffeg16/dfffdg11/efdg17/dg55/bg35/ddg172/bfbg39/dddg15/",
  "dfffffbg257/bg47/bg57/efffeg55/eg107/dg53/eag20/bg271/eg17/effdg27/bg36/dg58/bdg10/bg3",
  "6/dg189/dfffdg175/eg12/dg10/dbg34/dg62/ddg23/dg117/bg37/eg23/eg37/dfffdg13/dg170/dg20/",
  "dg86/dcg11/9fffffffeeffefdffddg37/eg17/dfdfeffffffffbffffffffdg11/dg15/ddg16/dg21/eg48",
  "/bg16/dfdg15/cfdffffffff"]

/-- Packed bitset 33 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask33 : Nat := sunMask% [
  "g142/dg17/deg29/bg55/cfffffffffefffffffedffeg67/efffag19/efffbg32/eg175/dg10/bbg16/bg2",
  "03/bdeg28/bg17/bffffbg264/bg266/cg53/eag20/bg271/ebg16/effffffbffbg58/bg57/bg11/bg24/b",
  "g145/bg87/bfbg145/efffffeffffffdg46/dffbg57/dg23/cg48/bg58/eg12/bg37/eg23/eg55/dg155/e",
  "fffffefffffebfdffffffffdg11/eeg22/eg63/effffffffbg10/eeffefffffbg37/ebfbg14/dg17/efffe",
  "g28/bg22/bg40/bbg34/dg33/"]

/-- Packed bitset 34 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask34 : Nat := sunMask% [
  "g14/7f7g10/bfffffbdbff3f7fffff7fff99f7g14/dddfffff5fff5d5fff7g17/9g30/3ffffffdffffffff",
  "fe77fffffdcg15/755ffdffdffd755ffeff6g17/dg122/7ff6ffffffffeg14/ag20/bffbfff7feffeffeff",
  "77f3ff67f2fffffffff7ffffeg17/7ff6ffffffff3ffffffffaff7ffeffefffffbg14/dffffffff7ffeff7",
  "fffff7ff2g14/effdg26/21fffff9fbff337bfff77bg20/757fffffffffd575g15/7ffffcdfdg135/9g11/",
  "3faffe7g19/bff55d5fffffffff5ddff77f3fffffffffdffffebg263/37g34/77g22/bg28/33g11/7feg26",
  "/77f6ffeffeffffffff7ff7fffffffff7g46/3f7fffff7g23/5fffffffff7f5g63/bffaffeffbfffdg10/b",
  "ffffffdfdffffffffddg22/dffdg71/cg17/eg160/dg34/ddg28/dg34/b9g34/bffffffffdg11/bg15/dff",
  "ffddfdg16/77g21/3fbfff3ffffff7g17/7fffffffff7777g20/bbfbg17/eg26/e7g22/47f6fffffdfffff",
  "fffeffefffffffff7g142/7dg10/3b7fffffffffcf5g15/4f5fffcfddffffffff6bf7fffffffffdffffa9g",
  "17/7feg17/efff7fefff7ffffffddg23/dfffffffff7g35/777ffffffff65ffffffdfffffffffb7fbg14/b",
  "ffbfff777ff5f5ffff751ffebfbg14/8df9g17/effffffffeffffffdfffffffeg26/dddcg10/ddg20/cg13",
  "7/6fffffffdfffff7fffffffffa95g21/6f5fff7f5g40/7f7g32/cfd6ffffffffbff9ffcddcff6f7cff777",
  "3ffe7f6g14/9ff9g14/7f77ffffffff35fffff9feffbffeffbfffffff74g11/dfff555ffffffff555g16/5",
  "g116/"]

/-- Packed bitset 35 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask35 : Nat := sunMask% [
  "g135/7ffffffdg11/7ffffffcg15/755fffffdfff77ffffff6g368/25fffffdfbfff7ffffff7g21/757fff",
  "ffffffd775g15/7g143/dg11/7fbffe7g19/bff55d7fffffffff7ddff77f3fffffffffdg270/7g87/77g11",
  "/7feg26/77f6fffffeffffffff7ff7fffffffff7g88/7g68/affeg26/dffffffffdg98/cg178/dg34/dg64",
  "/bdg34/bg36/dg49/bfff7ffffff7g17/7fffffffff77f7g23/bg256/7g11/7g17/7ffffffdg11/7g57/7f",
  "eg11/dg23/dfffffffff7g35/7g10/75g16/bg17/bffffff77fff5ffffff7dg51/effffffdfffffffeg26/",
  "ddfdg10/dg159/6g23/bdg22/6fffff7g44/7g32/cffeffffffffbff9ffeffeff6ffcff7773fff7f7g17/b",
  "g14/7g11/35fffffdfefffffeffbfffffff74g15/d55ffffffff575g16/5g116/"]

/-- Packed bitset 36 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask36 : Nat := sunMask% [
  "g34/dg15/ddg16/dddfffffdfffffdg78/cg17/dfffffdg155/eg23/ag20/bffffffffeffeffeg47/eg17/",
  "afffffeffeg20/dg11/eg71/bg27/dg13/dg171/bfbg26/dddg11/ddg15/dfffffbg263/bg103/eg32/eff",
  "eg100/dg78/affeg17/bffffffdfdg107/cg178/dg34/dg29/dg70/bffffffffdg27/dg49/bfffbg59/bg2",
  "68/dfdg17/dg89/ddg23/dg92/bffbg21/bg37/eg23/eg26/dddg11/dg167/dg16/ddg29/dg77/deg11/9f",
  "feffeffeffeg63/bfeffffffffbffffffffeg162/"]

/-- Packed bitset 37 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask37 : Nat := sunMask% [
  "g14/7g18/bdbg14/bbg16/dddg11/dfff7g17/bg30/7g16/e7fffffffdg17/dfffffffff7f7fffff7g368/",
  "21g18/7g21/7d7g10/775g15/7ffffeg138/9g11/3fag23/bff5ddg10/7ddff77f7fffffffffdg269/b7g5",
  "8/bg29/bg11/7feg29/effeffeffffffff7ff7fffffffff7g295/cg178/dg34/ddg63/b9g34/bg36/dg49/",
  "bfff3g24/7g10/777g279/bg10/dfdg15/ef5fffeg12/bg16/ebg37/efff7g12/ddg71/7g26/bg17/bffbg",
  "17/1fffbg19/bg26/effffffdfffffffeg26/ddddg10/dg159/7g131/dg11/bff9ffcddcff6ffefff773ff",
  "fff7g51/bfeffffffffbg171/"]

/-- Packed bitset 38 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask38 : Nat := sunMask% [
  "g135/bffffffdg18/cg16/ddfffffdffffddg149/eg23/ag20/bffffffffeffeffeg164/b9fffff9ffffbg",
  "30/dg11/dg161/9g11/bfbg23/bffddddfffffffffdddg15/dfffffbg323/bg28/bbg13/eg32/effeg68/b",
  "g31/dg75/bffaffeg24/dfdg107/cg178/dg34/dg29/dg34/b9g34/bffffffffdg27/dg49/bfffbg59/bg1",
  "9/eg26/eg23/effefffffdg208/dg54/eg35/dg23/dg92/bffbg21/bg37/eg23/eg26/dddeg10/ddg182/b",
  "g23/efdfffffdg78/effffffffbff9ffefffffeffefffffbg50/bdfffff9feffbffeffbffffffffcg11/df",
  "fffddfffffffffddg16/dg116/"]

/-- Packed bitset 39 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask39 : Nat := sunMask% [
  "g133/aff9effffdffafffafffffffafffefffffffbg17/bfffbfafffag10/9ffffffffd89fffffffffebbg",
  "10/b9fffcfdffffbbfafefbfffecdfefffffffddbfbg15/dfbfdf9fbfffffffefbfffffbfbfaeg10/affbb",
  "fbfffbfeeffefffffffag23/bbg16/bfffffaeffafffffffbffbg117/89g15/dfddfffeddffffddfffffff",
  "ffebbg15/99g17/dg15/dffdg117/bbg23/9g10/bbffffabfffffbfeg27/dfffffdg11/9fffffbg219/dg1",
  "3/bbffbf9fffdff9ffffdg12/bg14/bfbg21/9g25/bg22/abg13/effefffffabfeffffffffbbfbg16/bfff",
  "fbg11/bbffffbbbfeag22/cbfdffcffffffbffffeefffffbg10/dbg34/cffdffffffffaag20/bfefffeg13",
  "/ebg16/bfffbg13/bg27/bfffdg13/efffffffcfdfeg57/dfffffffffeg119/eabg10/bbfff9fdffffffff",
  "feffffffbffbffbg16/bbg26/bfffffffff99ffffffff89bg15/dfdfffcb9feg19/a9dfefffffff99g22/8",
  "d9fffffffff9f9g117/8ag10/bfbfafbfffffcg15/bffeg18/bfbfffffffeg11/aeffafffffffffbfffffb",
  "fbg109/89g16/bfffffdffdffcffdffffffffeffffffdg11/9g22/9g11/9ff9fffffbfffcdg17/dg28/ddg",
  "34/cdg21/af9fffffffffefbg10/ag22/bbg22/eg12/e9fffffffffafffffffbfff9d9g13/ef9ffdffdefd",
  "eg11/eg37/bfffffffffefffffff9f99fffffbg110/9bg10/effffffffdffcffdffffffffefffffefffffa",
  "bg10/dg11/cffdffbffbffceg10/eg23/bbffbf9fddg26/eeffefffffffbbdfffffffffefffefbfffbfceg",
  "22/ccdfffffffffaffbffbfbfff9adbefdfddffffffeffafbffaf9fefffffffddg16/bfdbg16/9fffffbg1",
  "10/"]

/-- Packed bitset 40 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask40 : Nat := sunMask% [
  "g136/9fffffdffffffag11/eg29/bfffffag19/d89fffffffffebbg10/b9fffcfdfffffbfafefbffffedfe",
  "fffffffddbfbg17/bfdf9g17/bfbfaeg10/bfffbg19/ag41/bg138/89g29/ddg10/bbg15/dbg17/dg136/b",
  "bg23/9g10/bbffffabg35/dg257/bbg11/bg17/bg16/bg21/bg25/bg23/bg23/bg30/bffffbg11/bbffffb",
  "fbg26/bg11/bfffffefffffbg58/eeg76/bg31/dg13/eg213/bg15/effffffbffbffbg44/bfffffffff9bf",
  "fffffff8dbg23/9g34/dg22/8d9g11/9g117/8g15/eg23/bg21/bfbfffffffeg11/ag13/bfffffbfbg109/",
  "9g29/dffdg50/dg11/dg13/dg47/dg35/dg21/eg13/bg34/bg22/eg12/ebfffffffffefffffffbg30/dg50",
  "/bg19/bbg116/bbg25/dg44/dfffffbffbffdg35/bbffbg32/effeffffffffbdg21/deg34/effbffffffff",
  "bbdbffdfddfffffffffafbg14/dg20/bg16/9fffffbg110/"]

/-- Packed bitset 41 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask41 : Nat := sunMask% [
  "g142/dffbfffag11/eg25/bfffbfffffeg49/cfffffffffeffffffffdffefffffffddbfbg19/dfbfbfffff",
  "ffffbfffffbfbg13/afffbg19/ag41/bfffffaeffag160/dg10/bbg16/bg191/bffffabfffffbfeg51/bg2",
  "64/bg38/bg180/bg46/eg53/ebg34/bg125/eg133/bg15/effffffbffbg47/bfffffffffbbg69/bg24/bg1",
  "41/bfffag45/bfbfffffffeg11/afffafffffffffbfffffbfbg151/effffffdg11/dg22/dg11/dffbg57/d",
  "g35/cg36/bg70/ebg37/eg23/eg37/bg19/bg153/efffffeffffffbg22/efffffbffbffeeg10/eg23/bbg3",
  "8/effffffffbg16/bfffbffeg34/effbg14/dg12/effffffbfeg28/bg16/bfffffbg110/"]

/-- Packed bitset 42 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask42 : Nat := sunMask% [
  "g142/dg18/eg29/bfffffeg10/bg21/bbg17/dfffffbfafffffffffdfefffffffffbfbg15/dfffffbfbfff",
  "ffffffbfffffbfbg17/bg44/bg187/dg10/bbg16/bg17/dg173/bffffabg35/dg17/9fffffbg264/bg16/b",
  "g85/effefffffbbfeg28/bffffbg11/bbg45/bg407/bbg22/bffbffbg17/bg26/bfffffffff9bg57/9dg10",
  "/bg24/bg11/dg133/ag26/eg18/bfbg23/afffffffffbfffffbfbg208/bg93/eg36/bg70/ebg37/eg23/eg",
  "224/bg25/dfffffbg39/bg38/effffffffbg14/efffffbffeg37/bg16/ddfffffffffafbffffffeg27/dbg",
  "16/9fffffbg110/"]

/-- Packed bitset 43 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask43 : Nat := sunMask% [
  "g142/dffffffag11/eg29/bfffffeg10/9fffffffff8bfffffffffebbg15/cfffffffbfaffffffffdffeff",
  "fffffddbfbg17/bfdfbg17/bfbfaeg10/affbbfbfffbg13/ag41/bfffffaeffag148/dg11/dg10/bbg16/b",
  "g154/bbg34/bbffffabg59/bg219/dg13/bbffbfbg24/bg38/9g168/bfffffefffffbg11/bg46/eeg76/bg",
  "125/eg133/bfff9g11/effffffbffbg20/bg26/bfffffffffbbffffffff8bbg15/dg33/effffffffbg22/8",
  "fbg11/bg117/cg15/eg45/bfbfffffffeg11/ag19/bfbg109/eg17/bg11/effdg50/bg14/dg130/bg70/eb",
  "g17/bfffddbg15/bg59/bg19/b9g197/bg38/bbffbf9g33/effffffffbg23/eg237/"]

/-- Packed bitset 44 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask44 : Nat := sunMask% [
  "ffffff2ffcf02f3f62ff5f578f8cc88ffcc80f1c4f6fbe6f2fae664f6c4f4f6ff44f4d544ffcf57f5d5f1f",
  "4c40ffffff6ffe620f0c48g12/0f5442ffffffcfccc8fffdd98fdcc82fee6f0fcf44cffccf0f6f504ff544",
  "cfccfc1f55511f4c40ffffff2ff4400ff440g333/cfcff146fff9ff9ff8ceaffaceaff166g15/6f6ffffff",
  "fff456fff4fffff5575ffc660fffffffff660ff0568ffffff1ffff14f5ff4ff3ff18f9ff89fbff90f1ff82",
  "fafff0f8ff44f6fff8faffc4f4ff44f5ff45f5ff51f5ff1ffffff0ffff50f0ff0fffffffff6f2ffffffff5",
  "f519fccc89fecc89f54483fe66fffffff7ff77f1feff07f5554ff64f43ff551ff5551ffffff1ff55g13/1f",
  "f6f01f1440ff15f19f8cc89faccf9f54483fa66f3ffe66dffccfffffff5f47445f44f4ff15d19f4440ffff",
  "ff9ffec81f046fffffff8ffcf8ffffffff9dd98f8cd9ffffff8f9ccaffffff8f8fcdcfeccfffbff9cfcddc",
  "cfccfcbf9ddf9fccc8ffffffcffcc88f8cc8ffffffbffefaffffffff7f73afefeaefeeee6ffe6eafee6f2f",
  "eef66ff76fffffff6f67666f76f63f7773g15/6623f6666ffffff0ffcf00f94f0ffbdffcf8cf8ffffff1f1",
  "4f8ffffff0f8cf44f74fffffff84f45f44ff4f45f75f51f55f1ffffff2ff6f20ff4f0ffffff3ff5f79fbdf",
  "fff75ffffbdfdffffff1f35fdffb7ff5fbdf5ff75ff5f3g15/1f35f79ff5f5ffffff9ffdfd3f35ffffffff",
  "1ff5g10/555f8ffcc8cfeccc8f9cc82fe66fffffff4f754f0f2f505f5555ffffffff1551ff4440ffffff0f",
  "f4400f0544ffffff2ffcf82fb66aff555dffdcccafbcc92ff4682fb6ff2fbe7f6f746f2fff586f554c6ff4",
  "fc3ff55g13/2ff449g12/0ff5f21f55ffff55f78f8dfaafaffa0f15faffffff4fcdf6ffedff1f3ff34ff7f",
  "6cfcdfe5f55f75f4ff7g24/7ff6f6ffffffffdddffffefecffccd4f5f4c6ff66f6fdc4f4f74ffcf7f545f5",
  "5554ff4f45f5f557ff444ffffff4ff4446f54f5ffffff8ffcf8afbeeaff9dd9af9cc88ffcc98f9cc8g12/c",
  "ffccfffafd9cfffcccfccfc9f9ddddfccceffffff8ffce8cfccccffffff2ff6f2ffffffff3773bfbfffefe",
  "eee2fb76a2fa66f2faf666f676fffffff6f6f6fff66f6ff37773f6762ffffff6ff6623f2662ffffff6ff6f",
  "fffbfefff175fdf9fdfdfbfff4f965fffb66fff8e4fcfeeef4fff5f4f474fcffeff5f175f7f575g13/6f66",
  "6fffffff1ff4f17f7667ff3d71ff8ce9bfade95f5cff3faeff1f8c657f666f5f6f715f4d65ffffff1f1f71",
  "1f4561g12/1f0461ffffff0ff4f84f5444ff1571ffffffcfedcc8f14486fbf6f0f8c4f4f644f0fff504f4d",
  "4fdfccfc1f1d559f4460ffffff0fff40ff2440ffffff0ff5ff1f1540ff9dd9cfddcc8fadf80f354affffff",
  "1ffd554f654f0f2f506f67665f55fd9f1559ff654fffffff0ff5400f0f40ffffff0ff4f41ff551ff55518f",
  "dcc88ffcc85f555d2ff66f0fdc444f744f0f7f504f55c64f54f41f55513f7662ffffff4ff4440f5460ffff",
  "ffaffefbcfdccfff9dd98f8ccf8fbcc99f9dd9afafff8f8fccffffffafaffacfcdccdfddfddfdfdddfcccc",
  "ffffff8ffec88f8ecfffffff2ffff2ffffffff3df58f8df89fbdf91f5cf86feeff0f8effef6eff0f6ff0ff",
  "ffff6f6ef61f9df11f4cf0fffffffffcf08f0df0fffffffff4f00f34f0ff15f1cfccfccfaff80f14fcafbe",
  "ff8f8cff4f64ff8f2ff47f77f7ff66f43f15f15ff4f0ffffff0ff4f0g12/0ff5f41f1f51ff1553ffffffcf",
  "eddc0f155fffffff0f8df66ff77f0f3fd84f45544f45f45f15515f4554g12/1f1551ffffff0ff4f00f14cf",
  "ff15f19f9cc8fffcc80f15482fb66f8f9ccc4f744fffffff4fd5445f55f51f155fff54f0ffffff8ff458g1",
  "2/4ffefc0ff648fff779bfffd98ffec81ff7592ff66f1fff5dfff64f0fff584fff4c5ffffd9fffff5ff64f",
  "ffffff0ff6f80fff58"]

/-- Packed bitset 45 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask45 : Nat := sunMask% [
  "ffffff0ffcf02f3f62ff5d558f8cc88ffcc80f1c4f2fbe6f2fae664f6c4f4f6ff44f4d544ffcf55f5d5f1f",
  "4c40ffffff2ffe620f0c40g12/0f5440ffffff8fccc8fffdd98fdcc82fe66f0fcf44cffccf0f6f504ff544",
  "cfccfc1f55511f4440ffffff0ff4400ff440g333/cf8ff146fff9ff9ff8ce8fface8ff146g15/6f6ffffff",
  "fff456fff4fffff5575ff4460fffffffff460ff0560ffffff1ffff14f5ff4ff1ff18f9ff89fbff90f1ff82",
  "fafff0f8ff44f6fff8faff84f4ff44f5ff45f5ff51f5ff1ffffff0ffff10f0ff0fffffffff6f2ffffffff5",
  "f519fccc89fecc81f54483fe66fffffff7ff77f1f6ff05f5554ff44f41ff551ff5551ffffff1ff55g13/1f",
  "f4f01f1440ff15f19f8cc89faccf1f14483fa66f3ffe66dffccfffffff5f45445f44f4ff15511f4440ffff",
  "ff9ffcc81f044fffffff8ffcf8ffffffff9dd98f8cd9ffffff8f9cc8ffffff8f8fcdcfeccfffbff9cfcddc",
  "cfccfc9f9ddf9fccc8ffffff8ffcc88f8cc8ffffffbffefaffffffff7f73afefeaefeeee6f766e2fe66f2f",
  "eef66ff76fffffff6f67666f76f63f7773g15/6623f6662ffffff0ff4f00f14f0ff9dff8f8cf8ffffff1f1",
  "4f8ffffff0f8cf44f74fffffff84f45f44ff4f45f55f51f55f1ffffff2ff6f20ff4f0ffffff1ff5f59fbdf",
  "fff35ffffbdfdffffff1f35fdffb7ff1fbdf5ff75ff1f3g15/1f35f51ff5f5ffffff9ffdfd1f35ffffffff",
  "1ff5g10/155f8ffcc8cfeccc8f9cc82fa66fffffff4f754f0f2f505f5555ffffffff1551ff4440ffffff0f",
  "f4400f0540ffffff2ff4f82f366aff555dffdcccafbcc92ff4482fb6ff2fbe7f6f744f2fff586f554c6ff4",
  "fc3ff55g13/2ff449g12/0ff5f21f15ffff55f78f8dfaafaffa0f15faffffff0f8df6ffedff1f3ff34ff5f",
  "6cfcdfe5f55f75f4ff7g24/7ff6f6ffffffffdddffffefecffccd4f5f4c6ff66f4fdc4f4f74ff4f7f545f5",
  "5554ff4f45f5f555ff444ffffff4ff4444f54f5ffffff8ffcf8afbeeaff9dd98f9cc88ffcc98f9cc8g12/c",
  "ffccfffafd9cffdcccfccfc9f9dd9dfccceffffff8ffcc8cfccccffffff2ff6f2ffffffff3773bfbffbefe",
  "eee2f376a2fa66f2faf666f676fffffff6f676fff66f6ff37733f6762ffffff2ff6623f2662ffffff4ff6f",
  "fff9fcfff175fdf9fdfdfbfdf4f165fffb66fff8e4fcfeecf4fff5f4f474fcffeff5f175f5f575g13/6f26",
  "6fffffff1ff4f17f7667ff1571ff8ce99fade95f54ff3fa6ff1f8c657f666f1f2f715f4565ffffff1f1f71",
  "1f4561g12/1f0461ffffff0ff4f04f5444ff1551ffffffcfedcc0f14482fbf6f0f8c4f4f644f0fff504f45",
  "4fdfccfc1f15511f4440ffffff0fff40ff0440ffffff0ff5ff1f1540ff9dd9cfddcc8fadf80f1548ffffff",
  "1ffd554f654f0f2f506f67665f55f51f1551ff454fffffff0ff5400f0f40ffffff0ff4f01ff551ff55518f",
  "dcc88ffcc85f555d2ff66f0fdc444f744f0f7f504f55444f54f41f55513f7662ffffff4ff4440f5440ffff",
  "ffaffefbcfdccfff9dd98f8ccf8fbcc99f9dd9afafff8f8fccffffffafaffacfcdccdfddfddfdddddfcccc",
  "ffffff8ffcc88f8ccfffffff2ffff2ffffffff1df18f8df89fbdf91f1cf86feeff0f8cff6f6eff0f2ff0ff",
  "ffff6f6ef61f1df11f4cf0fffffffffcf00f0df0fffffffff4f00f14f0ff15f1cfccfc8faff80f14f8afbe",
  "ff8f8cff4f64ff0f2ff07f77f7ff44f41f15f11ff4f0ffffff0ff4f0g12/0ff5f01f1f51ff1551ffffffcf",
  "eddc0f155fffffff0f8df46ff77f0f3f504f45544f45f41f15515f4554g12/1f1551ffffff0ff4f00f144f",
  "ff15f19f9cc8fffcc80f15482fb66f8f9ccc4f744fffffff4f55445f55f51f155fff54f0ffffff0ff450g1",
  "2/4ff6fc0ff648fff7599fffd98ffec81ff7592ff66f1fff5dfff64f0fff584ff74c5ff7fd9fffdf5ff64f",
  "ffffff0ff6f80fff58"]

/-- Packed bitset 46 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask46 : Nat := sunMask% [
  "g12/afbfffffffffafafffffffffafbf6fffff7g19/efefffeg27/6fafag444/efeffbeg11/efefffefaff",
  "f6g29/7g17/eg11/6fffff7g119/6f2g21/eebfff77bfff77fffffff7ff77g10/7fffff6f6g18/7fff7g13",
  "/7ff6f2bfb7f3ffffffffaefebffefffff6fe3ff7ffbffefeg14/e7ff7feef7ffffffffeeffffffffbffef",
  "f7fe6ffffffffaffffbg12/ag11/bfbffbffffffafefefefefffffffffefffffeffffeg18/efffefafaffb",
  "ffffffbffefag14/effefffffeffffffbffffffffefe6ff7g14/effffeg21/66fffefffffffff2ffef6afb",
  "7f6g18/3fb6feg12/7ff7g14/6ffff6g18/6ff6ff2ff6f7fffffffff7g26/3fb7g10/bg45/bffffffff7g1",
  "16/bffffafffffeg11/ebffffb3fff7e3g29/7ffffeg18/3fff7g13/affffag18/bffffebfbg17/effffff",
  "fffefffffefeg11/eg27/7g27/ef7fff6ffff7fffffeefeff6g14/effeg26/6g14/effffbefaffffffffbf",
  "fffffffbfffefag28/efffeefeffffffffeeeg10/eeffffeffffffff6ff6f7g14/bfffffffff7fbf7bffff",
  "ffffbfff6fff7fffffffeg21/efffffff6ff66fffbg120/7f3fff7f7g39/7g47/7f3ffffffaff6ffeffffe",
  "g23/affffffbffeffffffffbg26/effffffffaffffffff6fbg114/2ffff6fffff7g12/bfffff7fff7f3fff",
  "7fffffffeg22/6g10/efffffff6fff6f6g119/2ffffag14/effffffffb3g11/efaeffefffffbg13/eeg10/",
  "eeg11/effafaffbg120/bfbffbg30/efeffe6ff77fbfbfffefefffeff7feg24/3ffffbffffff3ff7f3afb6",
  "g10/bfffffffea6fb7ea7ff77fafffefeffeffffffffeff7ef7ffff7fffffffffeg11/6g14/6ffffeaffff",
  "effffffbfffffbfffff3fff7fffffffbfffffffff7f3fff7fefffef7g23/bfffff3ffffb"]

/-- Packed bitset 47 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask47 : Nat := sunMask% [
  "g14/bg11/ag19/7g21/eg31/6fffbg444/efeg15/efefffefag51/eg161/eeg11/7g11/7g16/eg41/ef2ff",
  "bff7ffffffffaeg14/3fffffbffefeg14/efff7feef7ffffffffeeg14/7ffeffffffffaffffbg12/ag23/a",
  "fefefefefffffffffeg35/afaffbg26/effeg12/bffffffffeff6g22/eg21/eefffefffffffff2ffefeffb",
  "g39/7g22/eg21/eff2ffeg98/bg136/eg11/efffffbg41/eg36/bffffbg54/eg47/7g27/eg16/eefeffeg4",
  "4/6g119/7ffef7g42/eg11/eg32/e6g274/eg35/eg17/efbg114/bg35/bfff7fffffffeg45/7feg119/3g4",
  "3/bfffffffffbg13/eeg10/eeg14/ag127/bg33/efeffe6g22/eg29/bg178/eg37/"]

/-- Packed bitset 48 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask48 : Nat := sunMask% [
  "g14/bg31/7g21/eg31/efffbg462/efffffefag33/7g17/eg11/6g149/eeg11/7g22/7fffffeg46/b7g10/",
  "aeg17/7fffffefeg15/7ffffeeg10/eeg11/effffeeg52/eg26/eg56/effefffffeg15/efeg23/eg21/6ef",
  "ffeg18/7f6g59/eg21/7fffffeg247/eg220/eg40/eg46/befeffffffffbffffffffbg34/eg28/eeffffeg",
  "28/bg23/bg272/bg51/eg53/efbg208/eg150/bg14/ag23/eeg10/eeg11/effffag125/bg38/effffffffb",
  "fffffeffffffffeg29/bg14/bg19/eafffffffff77fffffeg16/7eg16/eg11/6g25/eg46/7fffffeg37/"]

/-- Packed bitset 49 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask49 : Nat := sunMask% [
  "g14/bfffffffffefag19/7g19/efeg35/bg449/beg11/efffffefag51/eg161/eeg11/7g28/eg46/bff7ff",
  "ffffffbg15/3g29/7feef7ffffffffeeg11/eff7feeg26/ag23/afeg15/eg35/afaffbg26/effeg12/bfff",
  "fffffeg47/eefffeg80/eg27/eg98/bg136/eg78/bg41/bffffeg30/eg75/eg67/eg139/bg23/bg15/eg32",
  "/eg133/7g89/3g51/eg53/efbg125/7g12/bg46/7g18/7fffef7g161/efafffffffffbg13/eeg10/eeg11/",
  "effafag125/bg33/effffeg12/efeffffffffeg29/bg14/beg19/bffffff7fffffbfffeg17/eg16/eg11/e",
  "g25/effffffbfffffbg29/bfffffefffeg25/bfffffbffffb"]

/-- Packed bitset 50 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask50 : Nat := sunMask% [
  "g14/bg11/ag13/6fffff7g21/eg35/ag444/efeg15/efefffefafff6g29/7g155/6f2g21/eeg10/77g22/7",
  "fffffef7g36/7ff6f2ffb7fbffffffffaeffbffefffff6fe3ff7ffbffefeg14/efff7feef7ffffffffeeg1",
  "4/7ff6ffffffffaffffbg12/ag23/efeg15/eg67/effefffffeffffffbffffffffeg47/6efffefffffffff",
  "2ffef7g27/6g37/7g21/6ff2ff6f7fffffffff7g40/bg182/eg11/efffffbfffffeg72/bffffbg54/eg75/",
  "efffffeg10/eeg22/eg26/eg14/efffffeg23/eg30/eg15/eeg11/eeffffeg42/7g25/eg32/eeg124/7fff",
  "ff7g89/7ffffffffbg10/eg33/effffffffbg26/effffffffbffffffffefbg114/6g35/7fff7g49/7fffff",
  "7g119/2g19/eg23/bfffffffffbg13/eeg10/eeg11/effag127/bffbg30/efeffeg21/7feg24/7ffffbg34",
  "/eaeff7ee7ff77fbfffeg17/ef7g14/eg11/6g14/effffeg28/7g19/7fffffefffeg31/7fffff"]

/-- Packed bitset 51 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask51 : Nat := sunMask% [
  "g14/3f7g16/ddbfffcffffff7g15/7ff7ff5d57ffffffff5d5fff7g17/9ffbg14/d6f6g10/dcffffdffffe",
  "ffffee7fffffddg10/5ffff755fffffffff777fffff6g17/dg350/acfffffdfbfff6g28/757fffefffff55",
  "75fffefbfffffffff7ffffcdfdg17/effffffffbffdfffffbfffffcffafffff9ffdffffffffbffdfffffdf",
  "f7g11/7ffbg14/8ffdg26/ecdcffeddffff4f8ffe6g22/55d7fffffffff5ddff77f3fffffffffdg142/ag1",
  "4/bffffffff9ffdffffffffbffbffcdfdffeffeffbdfffffffbfffffffffdffff8df9g46/7g34/77g16/7g",
  "47/6feg26/effffffffeff7fffff77f7fffffffff7g88/3g23/bg139/dcffffdg35/5dg10/5g40/7g10/af",
  "feffeffbg33/7f7fffffeff77ffff7ff7g51/cdg34/ddg16/eg46/bdg11/cfcg20/bffbg14/9dfdg15/dff",
  "ffdffdg26/bg14/bfff7ffffbg17/7f7fffffffff3777fffff3g140/7f7fffffffffbdfffffdg10/bfffff",
  "bdg10/7g42/dg34/edfefff5f9ffff7fffdddg11/55ff4d5fffeffeffdddfff67f2g14/eefbg124/53ffff",
  "fffffedcfffffffff7fdg20/7f73g16/51fff6fafffffffff7ffffdef9g16/dfffffffffecfffffcg16/df",
  "dg15/ddddg10/dfffeefeg51/dfbg14/bg11/7g17/9df1g15/dffffbffbg122/9f73g32/ddg10/3fd9ffcd",
  "ddff6ffeff3773ff6ff6g14/9dfbg14/1fdfffffffffbffefffffefff5fcffb6ffffdfddg15/555ff7ffff",
  "f555g16/5g23/65ag10/dg12/9ffff7g17/59ffff5dg36/"]

/-- Packed bitset 52 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask52 : Nat := sunMask% [
  "g14/3g24/effffff7g15/7fffff7f7fffffffff7f7g483/eeg11/6g28/777fffefffff7777fffeg11/7g14",
  "5/efffffffff6fefff6g23/7g11/7g160/ag23/bg11/bffbg11/effbg73/7g34/7g17/7g47/6feg35/eff7",
  "g18/7g88/3g164/eg52/7g51/affefffffbg44/77g113/eg46/bg12/efeg20/bffbg68/bg23/bg17/7f7ff",
  "fffffffb777g146/7g35/bg11/7g119/effeg27/eg192/7g51/effffffeg53/eg55/bg14/bg11/7g17/bff",
  "bg146/bg47/bffbffefffff6ffefffffbg38/3g11/bffefffffefff7feffb6g23/77fff7fffff7f7g16/7g",
  "25/eg46/7bffff7g37/"]

/-- Packed bitset 53 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask53 : Nat := sunMask% [
  "g14/7g18/dfbfffdg28/ddg10/7g23/dg18/efeg26/ee7ffffffdg16/7g10/777fffffeg17/dg350/acg11",
  "/6g28/7d7fffeffffff775g15/7ffffddfdg142/dffff4f8g26/5ddg10/7ddfffffbfffffffffdg270/7g3",
  "4/77g64/6feg35/eg21/7g88/3g384/edg52/eg46/bdg11/eg22/bffbg14/bg18/dffffdffdg26/bg14/bf",
  "ff7g24/7fffffffff7777g146/7f7g10/dg16/bg98/eg14/dg17/4fffffeffeffffffffeg18/eg126/77ff",
  "fffffffeg37/bg16/5bfffefbg15/eg28/effffffcg34/dddg11/dg258/7g44/bff9ffcddfff6ffeff3773",
  "g20/dg38/effffffffbeg103/dg66/"]

/-- Packed bitset 54 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask54 : Nat := sunMask% [
  "g14/3g47/7g17/7g42/7f7g28/7g17/7fffff7g10/777g374/eeg40/7f7g10/777fffeg11/7g34/bffffff",
  "ffbffffffffafffffbg11/bg11/7g59/eg41/7g12/7g160/ag23/bg11/bffbg11/effbg73/7g34/7g17/7g",
  "85/eff7g18/7g88/3g217/7g51/affffffffbg41/eff77g59/eg100/bg35/bffbg68/bg23/bg19/7g10/77",
  "7g146/7f7g45/7g119/effeg27/eg126/77g64/7g51/effffffeg53/eg250/bf7g45/bffbffffffff6ffff",
  "fbffbg38/bg20/effffffffbeg77/77g29/7g23/7g37/"]

/-- Packed bitset 55 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask55 : Nat := sunMask% [
  "g14/3g19/dffffdffffff7g15/7ffffffddfffffffff5d5g21/9g461/edfffffdfbfff7g28/7d7fffeffff",
  "fd575g15/7ffffcdfdg135/dffffffdffff5f8ffe7g22/5dd7fffffffff5ddg15/dg270/7g34/7g65/7feg",
  "35/eg21/7g88/3g206/dg62/affffffffbg35/7ffffffff7g61/dg99/bdg11/dfdg20/bg17/9dfdg15/dff",
  "ffdffdg26/bg14/bfff7g24/7fffffffff77f7g146/7g11/bdg34/7g42/dg37/efff5fdfffffffffdg13/5",
  "fffd7ffffffefffddg149/dg11/dg33/7g19/dg21/dg19/dfffffffffeffffffdg34/ddfdg10/dfffeg251",
  "/bff3g32/dg11/3ff9ffcdddff6ffeffbffbffeg17/ddg16/1fdfffffffffbffffffffefff5fcffb7fffff",
  "ffdg15/d55ffffffff575g16/5g23/7feg23/9g23/9fffffdg36/"]

/-- Packed bitset 56 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask56 : Nat := sunMask% [
  "g12/bf3f7g25/7fff7g15/7fff7f6f7ffffeg11/eg66/7g15/7f7f7ff77g25/7ff7f7g344/3e7fffffffff",
  "eeg40/776g16/eg11/7eag20/7g11/bffffffffbffffff7fffffffaffeffffffffbfff7fffff7f7g21/7g3",
  "7/efeefffeeg11/7g21/777ffff6g44/bfb7f7ffffffffbg15/3fb7ffbg20/7ff7f77g25/bg30/bfag21/b",
  "fag14/bg11/eg56/efeeg12/bfff7fbffffeg23/eg21/7eag21/7feg50/effffffffeg21/7fffffeg247/e",
  "g66/3ffffbg30/bfeffebffffag14/eg23/eg11/eg48/effffffeg40/eg24/effffeg14/bfbefeffffffbf",
  "bffffffffbg34/eg25/bfffeag32/bg21/bfbg15/7f7f7g25/7ffff2g128/7f77g30/bg13/7ff3g56/76g2",
  "8/bffffffeg13/bg35/afffeg127/7ffffffbfffffbg41/7ffffeg18/7fffeg150/bg14/afffffffff7f7g",
  "23/eeg13/2g33/efeg18/bffeg13/77ff7fffff6feg18/3ff7f2g20/3f7g36/effffffbfbffb7f6f7fff6f",
  "feg42/bf3g19/eeffffff7fb7ffbffeeeg12/7ff76fff7g12/eg11/7feg18/bfff7effffffbfffffbfffeg",
  "25/3ffffbffffef7g23/bffffaffffff"]

/-- Packed bitset 57 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask57 : Nat := sunMask% [
  "g14/bf7g29/7g21/eg485/be7g53/eg16/eg12/eg148/eeg11/7g28/eg44/bfbff7ffffffffbg15/3g89/b",
  "feg21/bfag14/bg68/effeg12/bfffffbffffeg46/eg24/eg59/eg27/eg314/3g41/bffffag38/eg67/eg2",
  "07/bg23/bg45/7g136/7g47/3g93/eg13/bg39/eg127/7ffffffbfffffbg65/7fffeg165/eg35/eeg47/ef",
  "eg35/7g56/bg45/bfbffbffeffffffffeg42/bfbg27/7fffffbfffeeg16/eg16/eg32/bfff7effffffbfff",
  "ffbg29/bffffbffffff7g23/bg11/"]

/-- Packed bitset 58 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask58 : Nat := sunMask% [
  "g14/3g27/7g19/7fff7f7g85/7g17/7f7ff7g26/7ff7g358/eeg40/777g16/eg11/7g34/bffffffffbffff",
  "ff7fffffffbg11/bfff7fffff7f7g21/7g44/eg35/77g49/bfb7g10/bg15/bfb7g23/7g62/bfeg21/bfbg1",
  "4/bg84/bfff7fbg28/eg21/7g23/7feg59/eg21/7g320/7g41/bffffag38/eg60/eg77/eg26/bfbg69/bg3",
  "7/bg23/bg15/7f7g27/7g133/7f7g45/7g150/eg127/7ffffffbg47/7ffffeg18/7g179/7f7g93/bg17/7f",
  "f7fffffffeg18/3ff7g22/3f7g43/bfbffb7f7f7fff6g47/7g20/effffff7fb7ffbg20/77fff7g24/7g24/",
  "7g43/7g47/"]

/-- Packed bitset 59 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask59 : Nat := sunMask% [
  "g14/bg27/7g23/7feg135/7g349/beg10/eg43/eg16/eg12/eag32/bffffffffbffffff7fffffffbg11/bf",
  "ff7fffff7g23/7g44/eeg40/eg44/bfbg11/bg15/3g91/eg23/bg14/bg68/effeg12/bfffffbg52/ag23/e",
  "g50/effffffffeg342/3g41/bffffag38/eg11/eg48/effffffeg40/eg166/bg23/bg15/7g29/7ffff3g13",
  "0/7g31/bg124/bg35/bfffeg127/7g59/eg18/7g205/eeg68/bg47/3g25/bf7g43/bfbffb7fefffffeg75/",
  "7fffffbg21/eg30/eg18/bfff7g13/bfffeg25/bffffbffffff7g23/bffffaffffff"]

/-- Packed bitset 60 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask60 : Nat := sunMask% [
  "g14/bg53/eg497/eeg41/7eg16/eg11/7eg144/efffeeg11/7g22/7g52/b7g10/bg18/7g23/7g64/ag23/b",
  "g14/bg11/eg56/effeg47/eg21/7eg22/7feg59/eg21/7g253/eg113/ag38/eg67/eg87/befeffffffffbf",
  "fffffffbg34/eg29/eg33/bg23/bg181/7g48/bg57/6g89/eg127/7g59/eg173/bg14/bg35/eeg142/bf7g",
  "45/bffbffefffffeffeg44/bg19/eefffffffff7g23/7eg28/7g24/7g17/eg30/bffffeg37/"]

/-- Packed bitset 61 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask61 : Nat := sunMask% [
  "fffffffffdffff3g11/addffffddfff1d7fffff7fffaf7fffffffff7fffff6d5fffffffff5d5fff6f7g15/",
  "8ddg442/dfdg14/edfafffdfaff17g28/45ffff6fffff55f5g15/7ffffcdfdg117/7f6g15/dfafffffffff",
  "578fff77g18/1fff574fffff5fff571fff773fffffffff5g142/adf9ffffffff9dfaffffffff8g11/bffbf",
  "fddffffeffcffddfffffffbfffffffffdffff8df9g40/7fffff7ffffff7g14/7f77ffffffff77f7g35/7g2",
  "6/37g35/7f7ff7ff7ff77f7fffffffff7g34/bffdffffffff3ffdffffffffbff5g26/3g55/d8ffffdeff9f",
  "d8ffeg17/afdfffffddffffffff9fdg21/8fddg11/efffffeg10/dcffffdbffff78g10/7g15/dfdcfffffd",
  "ffff5g36/7g14/affefffffbff3ffag20/3ffffffff6fffffeff7fffff7ff7g51/ddfffffdg23/dfffdddf",
  "ffffffffdfdg21/dg20/afffffffffdd8ffffdbffdddcg20/efd9ffffdeffffffffddddffeg12/dffffcdd",
  "dg26/bffffffffeffb7fbffe77fffbf77g14/6f7fffffffff37f7ff67f2g14/ag12/7g16/bg11/b75fffb7",
  "7fffef7g11/5fff7f5g11/5fff777g28/5f5ff77g10/adfbfffdfbg14/ad75ffffffff6ff5ff4d75ffffff",
  "ff9ff9ff6f73g14/9df9fffffffff5fffff7dcg15/ddefff559ffff7ffffd7g11/59fffd7ffffffcfffd5d",
  "fff7fag15/dd9fffffffff5ffff37fag17/affb5dafffffffffdf5ffffffff3fd1ff7ff6ff77fdff17d9ff",
  "77g11/dffff9fd9g15/7dg10/ddfffffffff555fffff7fffddg10/7f7fff57dfff7fffffd7dfff777g10/5",
  "ffffdg17/dfdfffffffffedfffffddbff9dd9ffbfffffag11/affbffddfdffffffffdfdfffeffeg14/8g14",
  "/eg15/dfcfffdfffffdfcg41/dg21/df9g117/5f6ffbff3g32/cdf6ffffffff3fd9ffcfdcff67f4ff3f73f",
  "f6776g14/ddd9g14/1fdfffffffffbfdafffddaff15d8ffb77fff9ffcg14/dd56ffffffff175fff77g11/5",
  "g19/cffffdcg10/ddffffdfffff5fffff7ffffffdg10/5dffff5cfffffdg10/7g17/dd"]

/-- Packed bitset 62 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask62 : Nat := sunMask% [
  "g14/bg23/dfffffff7g21/eg35/ag446/dg23/ag33/5g29/7fffffdfdg117/7f6g27/df8fff7g23/5f4fff",
  "ff7g21/dg343/7g26/bg38/7g21/7g46/bffdffffffffbffdg173/efffffeg17/bfffff8g28/dcg74/bffa",
  "g29/eg76/dg23/dffffddg76/ddg29/dg15/eg12/dfffffddg39/bffbffffffffbg53/bg43/dffff77g17/",
  "dg52/5fffff7g34/bdg52/bdg11/7ffffffdcg22/d9ffff7g17/5g42/bfffffffff5ffffb7fbg20/bddbg1",
  "1/dg10/dffffff7fff7g23/dffffbfddg16/dg29/7fffdg95/bffbg44/eg17/ag14/eg93/df9g122/bff3g",
  "32/effeg21/7f6ffffffffeg20/bg14/dfdg18/aff9ff8fff77fffdffdg16/d6g27/7g19/cg52/7ffffffc",
  "g35/d"]

/-- Packed bitset 63 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask63 : Nat := sunMask% [
  "g14/3g11/bfffffffdffffdffffff7g15/7fffff7d5fffffffff5d5g21/9g461/edfffffdfbfff7g28/65f",
  "fff6fffff55f5g15/7ffffcdfdg135/dfefffffffff5f8fff7g19/bfff5f7fffffffff5fdfffffbfffffff",
  "ffdg270/7g34/7g65/7g40/7g18/7g58/bg29/3g164/cg41/dg71/bg35/7fffffeff7g61/dfffffdg28/dd",
  "g64/dfdg11/dg38/ddfdg15/dffffcffdg26/bg14/bfff7ffffbf77g16/7fffffffff37f7fffffbg14/bg1",
  "25/7g11/bdg22/bd7fffffffff7ffdg14/9ffffffffbg15/dfbg39/5ddfffffffffd7g11/5dfffd7g10/dd",
  "g22/dfdg15/7g23/5dg12/dg10/dffffff7g10/ddg23/dg15/7dg45/7f7fffffffff7fffffffdg21/dg19/",
  "dfffffffffedfffffdfffffdddffffffffeg17/ddfdg10/dfffeffeg14/cg30/dfffffdg49/dg146/bff3g",
  "32/cff6ffffffffbfd9ffcfddff6ffeffbffbffeffeg14/ddf9g14/1fdfffffffffbffefffddefff5dcffb",
  "77ffffffcg15/d57ffffffffdfdg16/5g116/"]

/-- Packed bitset 64 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask64 : Nat := sunMask% [
  "g14/3g23/7f7fffff7g15/7fffff6g35/ag470/afff7g28/77ffff6g24/7ffffeg140/efffffffff7fefff",
  "7g23/7g172/ag14/effffffffeg11/bffbg11/eg70/7g106/7g59/7g58/bg194/eg113/bg197/ag17/bfff",
  "ffeg23/bg68/bg18/7ffffbg17/7g35/bg125/7g11/bg23/bg14/7g38/bffbg15/7feg22/7g23/7bg11/eg",
  "29/bg146/7f7g33/7g59/eg59/eg128/bg122/bff3g32/effeffffffffbffbffefffff6ffeg29/bg14/3g1",
  "1/bffefffffeff77fefff77ffffffeg45/7g25/eg22/7g23/7g43/"]

/-- Packed bitset 65 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask65 : Nat := sunMask% [
  "g14/bg35/ag53/ag468/dg35/5g10/55f5g15/7ffffcdfdg117/7f6g27/dfffff7g23/5f5fffffffffdf9f",
  "ff7f3fffffffffdg270/7g24/7fffffffff7f7g35/7g26/bg41/7ff7ff77f7fffffffff7g46/bffdffffff",
  "ffbg29/3g71/eg17/bffffffffdffffffff9g23/affdg11/efffffeg23/cg29/cfffffdg68/bg23/3fffff",
  "fff6ffffffff7fffff7ff7g52/dfffffdg23/dffffdg10/dg44/eg16/dfffffdcg29/eg27/dffffcdddg38",
  "/bffbffefffffbg38/ag14/bg12/7g35/7ffffeg35/77g29/5ffff77g34/adg10/7ffffffdf7ffffffffdf",
  "fbff6ff3g15/dfbfffffffff7fffff7dg17/dfffffdfffff7fffff7g11/5g22/7g18/dg10/7ffff37fag20",
  "/bddafffffffffdfdffffffff3ffffffff7ffffffff17f9g20/9fd9g16/dg29/7fffdg23/7g13/7g15/dg3",
  "8/bg50/effeg14/ag36/dg49/dg21/dfdg122/bff3g32/cff6g10/dffffffdff6ffcffbffbff6776g14/dd",
  "d9g14/5fdg16/ddeff9ddcfff77ffffffdg17/6ffffffff9g18/5g116/"]

/-- Packed bitset 66 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask66 : Nat := sunMask% [
  "g108/4fffc34fff23ffff024fff025fff17ffffdfffffff5fff2f4fff22ffffff5fff1bffffff7fff125ff",
  "f334ffffa7fff77ffff425ffff27002c3c88aaa4a2a1362a222c2020e684ac2ffffff52022f400222fffff",
  "ff11b1bg12/660f226043cf55133f4cf2024402fe4844cb4804a2ca8e8b480402ce44464eccc2ffffffda0",
  "46f5d1533ffffff591f5bffffff68c4f24af52648464a5d15176cf4024c44f6c988cbc9c9afefeeeec9898",
  "bcb9a8ee9c8caffffffd98eafd988baffffffd9999bffffffebc88afb99bbf9c8cadd9b9fcdfccecd88fa4",
  "100cf59802f4f4f4f49040f43140fcfc8cfffffff73f22f41ff2fffffff575f5fffffff71513f43012ff9f",
  "8cfdd999f5df55ff544ff6ffff36e2ff2762ff26f2ff2f6fff6666ff2ffffff7e3fff676ff2ffffff773ff",
  "bffffff666ff2662ff36f6fff773ff76efff6f6fffff801e34804224af222ca00f24a402ff8c8eaffffff5",
  "8022ff80222g18/e8c8aa4a01224f416b5d3f374cf466g13/0f822f65e46f09a42f2180ff058c2ffffffff",
  "18fff63a2affffffff591bfffffff05802f61f66f85c4aff1917fcfc02f498f2ffbbfb6f27a26f23266f23",
  "226f2327g14/232f6f2332ffffffff3f3bffffff6f63226f6f666f63eaffffff6ff322ffffffc888cb5400",
  "a2720212c888fb42001f4048c2ffffff50003f511133ffffff51199bffffffe0400242416240404a5f111f",
  "7ff9134400f264f8d36444666f020264000277111f6658c2ffffff74412f6cf022ffffff75591bffffff75",
  "5113e6092264404a751157eff0027ff0f2eeafeb6e2ff26e6f666e2fe26e2fef6e6fe2fffffffeafefffbf",
  "fbffffff7f3f7bffffff6eff626e2f62ffffff7f3f776eff62ffffffc4c5c7d08422d7df57c08202c6800e",
  "c2c8c6g12/c0f032g18/e6c546eaa366d1d15fd5935fccff02c481f24040fb6222fa4602faffffff4240ff",
  "efeafaffffff7622ff4000faffffff5119ffffffff6048fag12/dd99ff6ef2fa4404fa5009c3400822f24e",
  "82c888fa4208064049c2ffffff51193f404822fffffff1191bffffff605802560922405f4a5519174cfc46",
  "c4f8f2f002e3f00023f24202f445f6f22236f0c8c2fffffff1113ff00223fffffff55f5ffffffff04402ff",
  "fffff04fcaf53117fcf002f40ff2f888fbd888fbda8afadcccfeff88fedfcafaffffffd888ffd888faffff",
  "ffd999fbfffffff8c8fafffffff8c8fadd99fffcf8fafc8cfaec88cbfc8caaffffffec888aeeccceecc8ee",
  "fffffffceceffc88bafffffffd999bffffffecc88aeeddeeecc8cafdffffecf8fafd99ffe800cb44446e56",
  "464e404f4a5f144e4059eaffffff5c546f40006affffffd999dbffffff60445e464f6e62627a5511dfffff",
  "ff4c80fa4000e3f4446e4f02234000225f11774048faffffff55113f440022ffffff5dfd7fffffff604022",
  "ca89aa51406add99bf4cf022ffffffc8ffcb60f12f6af32341f182ffffff40f9c2ffffff5ff12f48f132ff",
  "fffff5f91bffffff71f113d6f57640f54a75f1174cf10244f1f24ff1c3cff3224ff7464ff1824ff106fffb",
  "d2ffffff5ff56f5ff122ffffff5fff9bffffff6ff102eff9fa4ff1fa5ff917cffb9a4ff1f2f4fdf7500f26",
  "6f0a02622f22464c4f4048c2fffffff0082f400922ffffff555d5fffffff64480262f9624fc84a5f1b174c",
  "f9024408f27100eb722f23566f46510442d60006f158c2ffffff50002g14/1999bfffffff0402f52012272",
  "76ea5511977ff11b5f00f25f73db62622a52620a60608a47646ff068caffffff54646f4f602affffffd37f",
  "5bffffff6f600a52f12e40e04a57711fffffffccecfe7b3ff3f99f335b1f3b5b1f1b5bff17595fd3ffffff",
  "591f3g13/5f1f1bffffff7d5f175b1f335d5f7f5d5fd7fdff1b5d1ff3ffffffc98aaacb8acac9888ffffff",
  "fc9c8cag12/d988aaffffffdb99dffffffffbfbbbefffeec9c8cfdd9b9fffffffcda8fa4000d3e8acba622",
  "fb2e2a236430016f048d2ffffff50213f400433ffffff51193bffffff6f40fff28b3240405f7733f74ef05",
  "24600f3g108/"]

/-- Packed bitset 67 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask67 : Nat := sunMask% [
  "g108/4fffc34fff23ffff024fff025fff17ffffdfffffff5fff2f4fff22ffffff5fff1bffffff6fff125ff",
  "f334ffffa7fff77ffff024ffff24002c3c88aaa420213622222420206404ac2ffffff50022f400222fffff",
  "ff11b1bg12/420f2240434f55131f4cf2024402f24804c3480422ca8e8b4804024e4446484cc2ffffff580",
  "42f591533ffffff591f1bffffff6844f24af52248444a5d15174cf4024c44f6c988cbc989afefeeeec9898",
  "bcb988ec9c8caffffffd988afc988baffffffd9999bffffffe9c88adb99bbf9c8cadd999fcdfccecd88fa4",
  "100cf41002f4f4f4f41000f43100fcfc8cfffffff73f22f41ff2fffffff555d5fffffff71511f43012ff9f",
  "8cfdd999f5df55ff544ff6ffff3662ff2662ff26f2ff2f6fff6666ff2ffffff763fff662ff2ffffff773ff",
  "bffffff666ff2662ff36f6fff773ff76efff2f6fffff801e34800224af2224800f24a002ff8c8eaffffff5",
  "8002ff80022g18/e8c8aa4a01224f416b5d1f374cf466g13/0f822f65e46f01802f2180ff058c2ffffffff",
  "18fff23a22ffffffff191bfffffff05802f21f22f0584aff1917fcf802f418f2ffbbfb6f23226f23226f23",
  "226f2327g12/7f232f6f2332ffffff7f3b3bffffff6f63226f6f666f636affffff6ff322ffffffc888cb40",
  "0022420212c888fb42001f4048c2ffffff50003f511133ffffff51191bffffff60400242012240404a5f11",
  "1f5ff1134400f264f0d36444666f020264000277111f6458c2ffffff74012f64f022ffffff75191bffffff",
  "75511366012264404a7511176ff0026ff0f2eeafeb6e2ff26e6f666e2f626e2f6f6e6fe2fffffffeafefff",
  "bffbffffff7f3f7bffffff6eff626e2f62ffffff7f3f776eff62ffffffc4c5c7c08022d7df57c08002c280",
  "06c0c8c2g12/c0f032g18/e4c546e2a322d1d15fd59117ccff02c481f24000fb6222fa4202faffffff4200",
  "ffefeafaffffff7222ff4000faffffff5119fbffffff6040fag12/dd99ff6ef2fa4400fa4009c3400822f2",
  "0a02c888fa4208064049c2ffffff51193f400822fffffff1191bffffff605802420922405f4a5519174cfc",
  "4644f8f2f000c3f00023f20202f445f6f22236f048c2fffffff1113ff00023fffffff55d5ffffffff04002",
  "fffffff04f4af51117fcf002f40ff2f888fbd888fbda8afadcccfedf88fedfc8faffffffd888ffd888faff",
  "ffffd999fbfffffff8c8fafffffff8c8fadd99fffcf8fafc88faec88cbec88aaffffffec888aeeccceecc8",
  "cafffffffccceffc88bafffffffd999bffffffecc88aeeddeeecc8cafdffffecf8fafd99fb4000cb44446e",
  "46464e400f4a4f104e4059caffffff54546f40006affffffd999dbffffff60405a464f6e62627a55115fff",
  "ffff4400fa4000e3f444664f02234000225f11374048f2ffffff51113f400022ffffff55fd7fffffff6040",
  "22ca89aa41406add99bf4cf022ffffffc8ffcb40f12f62f32340f102ffffff40f9c2ffffff5ff12f40f132",
  "fffffff1f91bffffff71f11346f57640f14a55f1174cf10244f1f24ff1c34ff1224ff7464ff1024ff106ff",
  "f9d2ffffff5ff12f4ff122ffffff5fff1bffffff6ff102cff9fa4ff1fa5ff117cff99a4ff1f2f4fdd7400f",
  "224f0a02622f22464c4f4048c2fffffff0082f400922ffffff555d5fffffff60480242f9224f484a5f1917",
  "4cf9024408f25000c3722f23564f46500002520006f058c2ffffff50002g14/1191bffffff70400f520122",
  "72726a5511175ff1135f00f25f71db62622a42620a40600a46644ff068caffffff54646f4f602affffff51",
  "7f1bffffff6f600a42f12a40604a55711fffffffccecfe7b3ff3f91f335b1f13591f135bff17595fd3ffff",
  "ff591f3g13/5f1f1bffffff795f135b1f335d5f5f5d5f57fdff135d1ff3ffffffc988aacb8a8ac9888ffff",
  "fffc9c8cag12/c988aaffffffd9999bfffffffbfbbbefffeec9c8cfdd999fffffffcd88fa4000d3c888ba6",
  "22f32622232420016f048d2ffffff50013f400033ffffff51191bffffff6f40fff2013240405f7733f74cf",
  "0124400f3g108/"]

/-- Packed bitset 68 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask68 : Nat := sunMask% [
  "g217/affcfffffbafffffff3ff33g25/bg29/6fffff2fffff7ffffffff1ffffffff8cdcbfbffbafffffff9",
  "fd9bfffffffeedeefffffffe8fffffbg40/ddddffcff8ffcfdfeg109/9fdffffeg10/9fdg10/edg63/df5f",
  "ffdf5g112/4fffff67g21/9fdfbfffffffd8ffffbag28/e9dffff5ffbfffffffdf5feg16/3ffffffff1ff5",
  "ffffffff17feg14/eg29/63fffff5g10/eff0g12/bfffffag10/bg66/ag10/affffffffbfffbf7eff2ffff",
  "fffbfffbfffffffbefeaffffffffafffffbg28/bfffffbeffag11/3f7f7f3fffdd3ffff7g11/93ffffffff",
  "fdg53/dfffffdd7fffd07fffff3ffafebff6ff3g11/3ffffffff6fe6ffffffffag64/cffd7f6ff76ffffff",
  "f1ff13fffffff2ffe6g43/bfffff3fffff5ffdffcff0ff4fffafffffffaeffag20/effag13/ag62/d3f77f",
  "77fffffffbfffbg20/bfffffeg29/7ffff3fffbffffdfffff47f7g11/eff33fffffffdfdfffffffffcedea",
  "ffffffffbfffffbg34/cfffafffffffcfff2fefff3f8fffffaeg10/dg23/cdffffaeg34/ccffefddffffcf",
  "ffefdfffefffffffeeffefffffffdffbbfffffffcedeeffffffffeffffeeg29/ddfffcddfefdfffffcfdfb",
  "fdfdfff8fdcff6f77g20/0g17/bg35/2f7fff7f5dffffffffcfdg111/cfffbfff7fffffffff9fffbg11/2g",
  "13/ag29/6f7fff0fffaf7fffffdf7fffdfffag109/efffffaeg10/bg11/ag12/affffbg29/ag17/efffffe",
  "fffffb3g16/bff7ffffffffb7feg44/e77fffe77ffff7ffffff7fffff7ffffffdbfff73ag10/9bffffffff",
  "fdfeg51/7fbfff5g11/dfeg127/bfd9g26/bag34/9ddffffdfdffffffffdfdfafbfffffbg23/17dfffffff",
  "ffdfffffbg29/bfffff15dffff7ffffffdfff7fdg110/"]

/-- Packed bitset 69 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask69 : Nat := sunMask% [
  "g220/cg104/efffffbffbg21/eg10/eeg52/effaffeg113/dfdg28/eg64/dfdg124/eg35/ag54/7g18/bg2",
  "0/7g68/1g18/eg88/ag15/effeg20/effaffffffffag41/eg26/3g89/7ffff27fffff3ffffffffeg35/ag6",
  "4/dffdffefffeg23/eg49/bfffffdffdffdff5ffcg11/aeg23/eg119/bg40/3ffffffffdfffff5ff7g35/d",
  "effag61/dfffffefffbf8fffffbeg76/ccffffddffffcfffefdfffefffffffefffeg19/dg53/cfdfffffff",
  "ffcfdfffdfdfff8fdcffeg77/2f7fff7ffdffffffffcfdg111/efffbg29/ag49/eg131/efffffbeg35/ag5",
  "2/efffffeffffffbg82/ef7g11/7fffff7ffffffdg82/7g17/dg434/"]

/-- Packed bitset 70 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask70 : Nat := sunMask% [
  "g295/6fffff6fffff7g17/dddg29/dg10/8g46/ddddffdffdffdfdg143/dg65/5fffff5g112/7g40/dag35",
  "/9dffff5g10/df5g39/5g47/6g17/eff9g116/bg77/bfffffbg17/7fffffffff3g89/7ffffb7fffff3g44/",
  "eg64/eg77/bg14/dffeg123/3g38/bg35/7ffff3fffbg11/7g37/dfdg51/dfffbfffffffcfff7fffffff8g",
  "41/eg41/ccffffddg10/dg48/eg40/eddfefffffffefdfffffdfff8fdg27/5g53/2f7fff7fdfffffffffcf",
  "dg111/cfffbg73/efffffdfffbf7fffffdfffffdfffbg109/eg42/eg34/bg17/efffffefffffb7g82/e77f",
  "fff7ffffff7fffff7g35/dg55/bfff7g11/dg195/9ddffffdfdffffffffdfdfbg216/"]

/-- Packed bitset 71 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask71 : Nat := sunMask% [
  "g316/5ffffffff9dffbg25/effefffffffffeg52/dffaffcfdg111/dfdg93/df5fffdg114/dg28/dg11/d8",
  "g41/dffbfffffffdf5g39/7ffeg65/5g120/bg38/bg44/bg15/7fffffffbg89/7ffff27fffff3g44/ag64/",
  "eg29/effeg50/bffffffffdffefffffeg156/bg40/3ffffffffdfffff4g38/cffefffffffffbg40/cfffag",
  "19/8g83/ccffffddffffcfffefdg35/dg53/cfdfffdfffffcfdfffdfdfff8fdg81/2f7fff7fddffffffffc",
  "fdg111/cfffbg79/0fffaf7fffffdf7g117/eg29/eg12/ag52/efffffeffffffbg82/ef7g11/7fffff7g89",
  "/7fffff5g11/dg195/bg23/bg29/5g53/1fdg11/dfffffdg110/"]

/-- Packed bitset 72 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask72 : Nat := sunMask% [
  "g220/cg14/bfffbg55/6fffff6fffff7g17/dfddg14/9fddg21/dg46/dddfffdffdffdfdg209/5fffff5g1",
  "41/dg12/bg35/9dg15/df5feg28/dg11/eg44/6g20/1g116/bfffbg28/eg44/bg23/7fff3fffdf3g17/bg6",
  "3/dfffffdf7fffd27fffff3g23/bg88/dg29/eg44/bg14/dffeffeg134/bg24/bg40/bg17/7g35/dg65/df",
  "ffbfefffbfag41/eg41/eg15/eg40/eg50/eddfffffffffefdfffffdfff8fdeg80/2f7fff7g11/efdg111/",
  "cfffbg13/dfffbg55/efffffefffff7g125/eg17/bg59/ag17/efffffefffffbg17/bg65/ef7g11/7fffff",
  "7ffffffdg88/5g11/dg129/bfddg62/9ddg15/dfdg218/"]

/-- Packed bitset 73 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask73 : Nat := sunMask% [
  "g136/9fffffdg30/bg16/7bfffffag10/dffffff7f90bfffffffffabbfff3ffffff9bdffccfdg10/bffff4",
  "g11/9bfbg13/73ffbf4fbg21/847fffffffffabfbbf8f75affcffeg14/afffff17g21/cfffffbf73ffa67f",
  "afffffffff79ffff7f7g127/df57fffdddfffcddg10/bg16/dg10/5f57fff193g14/df7fffff7g112/77g1",
  "7/3fffff9g16/abg29/dfffff1ffff7g12/dg225/9g13/3b7f9f9ffffff9ffdfdg17/9g11/bfffffffff5f",
  "5fffbf9fff1g25/9g11/7f6fff5fffff9bffffdg17/bg11/bfbg15/97bfff1g11/3fffff3f3g17/6fffffb",
  "ffafffffeg11/eg17/bg19/7bg25/ecdg19/effaffeffddg41/dfffbbg28/9c9fffffffff677feffffffff",
  "cdg15/eabfffff3g45/ef3fff6f7fbf7g12/7ffffffffeffeffeg43/7ff77f7fffff77ffeg33/bfffcfdff",
  "fffffffcfdg41/dfffffffff9cffbfffffffcf9bffffffff89g10/abbfefcfdfeff89feg20/89g10/dg22/",
  "8c9fffffffffef9fffeffffffbbg22/dddfffdg18/9g23/ddg10/bfbfffffffff9fffffbfff8g11/7f7fef",
  "2fffffffffeg33/bfbfffffff6g11/2f3g23/1g11/3b3fff57bff99g16/bbffff11g28/99bbg15/1bfffff",
  "fff8g11/afff3f3fffbfffffffcg53/9fffbfffffffdfffff6fff3g109/eg13/bbffag12/eg40/efffffff",
  "bfffffbfffffffffeffbffffbfff943g10/7ffff9ff5fffcffffddg46/b3f3fff77g11/39ffff7fffff3g1",
  "1/3bafff3fafffdfffffddg40/57ffff13ffff9fag139/bbbfbf9f9dg27/cbg10/99g21/9d9g17/bfbf44d",
  "fffffffff67fbff2ff7fff8d9ffccddfffffffffafffff0dg10/9g17/9b3g16/9fff6fbg110/"]

/-- Packed bitset 74 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask74 : Nat := sunMask% [
  "g217/bg17/3g11/effdg15/4g14/bg13/77ffff6g23/8g17/9ffdbg20/afffff9g22/cg26/9ffffff7g127",
  "/df5g11/dg39/dfdffff3dg15/df7fffff7g113/7g17/7g22/ag30/dfffff5ffff7g12/dg225/9g17/9g11",
  "/dg41/dfffffbfffff9g153/bg20/eg64/eg77/bg79/7g51/6f7fff7g75/7f7fffff7fffeg39/dffffffff",
  "fcfdg51/9cffbg19/8g17/dfdg28/cdg10/dg22/ccdg11/dg83/ddg12/bfffffffffdfffffffff8g71/eg1",
  "1/2f7g23/5g17/57bg20/bg36/dg27/9g17/3fffbfffffffdg53/9fffbfffffffdfffff7fff3g109/eg17/",
  "bg77/effbffffffff9f7g15/9ff5ffffffffdg48/7fffff77g11/7fffff7fffff7g17/7fbfffffffffddg4",
  "1/7ffffdfffffdfag145/9fddg27/cg11/ddg21/9ddg19/bg216/"]

/-- Packed bitset 75 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask75 : Nat := sunMask% [
  "g173/bg17/bfffffag10/dfffffffff8g11/bg11/9bg22/cg11/bbfbg17/bfffbg21/aeg10/abfbbfbfffb",
  "ffeffeg49/bg155/dffffffdfdfffcfdg27/dg10/dfffffffbg161/dg16/eg36/dg243/9g13/bbffbf9fff",
  "fff9ffffdg39/dfdfffffffff9g153/bffbg17/eg17/bg20/bg25/eeg30/dg45/bg54/ddg69/eg133/bfff",
  "ffdfffffffffeg53/dfffbfffffffcfbbffffffff89g10/bbffffdfdffff99g22/99g10/dg22/8f9g11/bg",
  "117/8g15/eg45/bfffffffffeg11/ag131/bg11/afffbfbfffbfffffffeg53/bfffbg17/bg123/bg16/eg4",
  "8/bfffffbg17/bfffddg16/9ffdfffcg52/bg19/b9g242/9fdg28/eg11/bdg21/dg238/"]

/-- Packed bitset 76 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask76 : Nat := sunMask% [
  "g136/bg54/bfffffag20/8g10/ebg11/bffffeg18/eg11/9ffbg14/bffbg25/aeg10/bffbbfafffaffeffe",
  "g20/bg28/bg155/dfdg11/ddg27/dg10/dffffff9dg15/dg162/ag36/dg17/dg225/dg14/bff9ffffffffb",
  "g44/dg11/bg25/dg17/dffffffbffffdg31/bg15/dfbfffdg19/bg23/bffag17/eg38/bg25/eeg20/effaf",
  "feg49/bg31/dg13/eg85/eg131/cfdfffffffffeg53/dcffbg19/8dg10/bfffffcfdfefffffeg32/dg22/8",
  "ddg11/dfffeg113/8g17/bg53/eg11/ag25/dg47/dg29/dg27/9g11/bfffbfbfffbfffffffdg53/9fffbff",
  "fffffdfffffffffbg109/eg14/bg56/eg23/effbffffffff9cg16/9ffdfffeffffdg50/bg17/9g23/bag15",
  "/ddg47/bffffdg141/bbffbf9fddg27/cg11/9dg21/dddg19/bfccdfffffffffeffbffaffffffafbffcfdd",
  "fffffffffafffffadg10/9g17/9g18/dg116/"]

/-- Packed bitset 77 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask77 : Nat := sunMask% [
  "g229/bfffffbffffffdbffffdg12/bg17/bfbg17/bfffbg21/ag11/abffbf8fffeffeffeg20/9g22/cffff",
  "fbg164/dfffefdg47/bg160/dg16/eg36/dg17/dg225/9g13/bbffbfbffffffdg44/dg11/9g156/bg17/eg",
  "64/eg21/effbfffffdg46/bg54/cdg23/bg51/eg27/efffffeg59/eg33/bg17/dg51/9fffbfffffffcf9ff",
  "fffffff8g11/abffefcfdfeff99g22/99g10/dg22/cf9g11/9g117/8g61/bfffffffffeg11/afbg23/9g11",
  "/bbffffdffff99g16/bbffff99g29/9bg16/9bffffffffbg11/afffbfbg11/eg53/bfffbg13/efffbg123/",
  "bbg64/bg18/bffffbfffdg17/9ffdfffeg52/bg19/bg25/bfffffffffdfffffddg40/dfffffdbffffffbg1",
  "45/9fdg28/eg12/dg21/9fdg19/bg216/"]

/-- Packed bitset 78 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask78 : Nat := sunMask% [
  "g113/bg10/baffffff7fffbg17/3fefffbfffffff7fff3fffffff7fffff7fffff7ffffa7fff7ffffffe7ff",
  "fff700ff3ffffffcabf9ffffffffbbfbf78ffd3fffffff62f3fc00f3fffffffff1f3bg13/61fff705fdf55",
  "1f3f6cff96ff0fffd9ddfbffffffcadfbbg26/afffdd9dbfffffffff9ffbffffffeffffbcafdffffffffdd",
  "fddfedfd9ecdcdg110/edadg20/67f7fffffdffffffff77ffffe5g10/7f7g28/dbdff7df5fff565g112/37",
  "fbffffffcg11/efeg17/a7g31/b4ff5ff7f57fb7fbfff6ffdg21/6fff6fffffff2ffbff1ffd3g16/7g11/7",
  "bg10/57f6fffff8ff5affff17ffff96f4fff3g109/9g11/bff9fffffff73ffbf71ffd7ffffff77f73ff5ff",
  "3fffffff7fffbffffffff1f75777f7ff7bff7f7ff71fffffff7df7ffeefffbg18/77b7bff6g10/76777fee",
  "ffbfffffff7f7f3bg11/be73fff7f777b77f777eff7b77ff7f3eeaffbffffff6e7fffffffff7eafff7efff",
  "3fffffffeafffffbfffffffff7f7f7fffffff7fffff7e3g11/bfff6efff6ffffffdecfffffffffdfdfdfff",
  "ffffeeafbedeffdg37/efffdfeabfffffffffdf9fdfeeffffce8fff40f7fbffffff461ffaffffff66e7fff",
  "ffffbffffff762fffd1g10/7f1fffffffff60fffbg14/bfff6ff7fe44f7ffd0fff3g18/62afb6g13/73f3g",
  "15/1f3bffffffe0fff3f61fff505f5addffdf6cffd6fffffffa2ff3ffffffff5fd6fffffffbbfb7f8fddbf",
  "fffffff3f3g15/5f7ffffffff8ff73fffffff8ffdafdfd17g13/8dfffffffffdadffeffffffffeffeg13/e",
  "g18/ddg21/ccdffdfddfffcfdfffccdg26/eeeffefcfdfffffffffeeffffcffbfffffffff9dbbffffffecf",
  "fdfeeddfffccdfafdfffffcfdfefd9dfff8a7g22/b7ffd1g12/77fff02g22/2ffffd6fffff267ffffbffff",
  "fffffdca7ff60fdf3ffffff6f57b3ffffff7fb7ff72fffbg12/e62f3fffffff7ffd7fffffff60f773cefdf",
  "f51457afd9dbf6ef7f6ffffffc9fffbffffff6bf7b3g12/59ffd7ffffff7ff73ffdfd7g10/dfbffffff71f",
  "753f7f5ff51f5db77f55f6df59f45fdf34ff5f3ffffff4ff7deffffff6ff7g17/7fffffdbfffffff7fffbb",
  "ffffff7ff7d3ffffff5ff5feffffb7efff9e5ff5f3fcfdg12/9ffffffff6effff1fddffffffff7bf3ff08f",
  "3fffffffffdd7g11/5ff6fdffffcddfffdf1ffcff9fff8dfffb67fffffffffe7g10/ee7fffbg12/373g32/",
  "e7ffffe77ffff7fbffff7bfff27ff5ff7fbffffff5ff79afffffff7f7fff6fddfffffff76f77g17/7bffff",
  "ff6ff75ffefffff6f5da7ff73fffffffcefdg123/b9fdbg30/dfcdg10/9dfffffffffbffffefffffdbcdff",
  "df9f9fffffffcfadfb622fffffffff6a7fffffffff63affff0fdffffffff7f2fffe00dg10/9fffffffff6f",
  "fffff39fff726fffffffff7ffdff460dg110/"]

/-- Packed bitset 79 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask79 : Nat := sunMask% [
  "g217/60g28/eg12/afffd71g11/dg16/61fff765ffff75fffffffdfff1g220/dedg29/dfffffffff7fffff",
  "7g41/dfffffdf7fffd7dg112/7g41/a7g32/cffdff7f5ffb7fffff7ffdg39/5g44/7ff6g20/dg157/7ff7g",
  "29/77f7g14/7ffffffff7fffffeffffbg42/eg29/efffff7ffffb7fff77ffffff7ffff3eeaffbg24/7eg11",
  "/eag63/deg28/deg47/ag10/dfffdffeffffceffffdafffbg42/d9g63/3g37/7bg35/7ffff3fffbffffdff",
  "fffdg38/cfdg43/7fffffffcfffefffd57g13/8dg59/dg22/ccfffffdffffefffffddg34/efdg29/dfbg13",
  "/efdfffefdfefffffffefdfffffdfff8g47/5g23/eg11/2f7g14/dcg112/cffffbg39/7g19/bfffffffff7",
  "f7fff7ff5ff7fbffffff7ff7g117/cfdg27/5fdg10/bffff9dg11/ddg12/7ff6g12/df5ffcffdfff9dffff",
  "7g76/e7ffffe77ffff7ffffff7fffff7ff5ffffbg36/76f7g19/bfffffffff77ffefffff7f7fbfff77ffff",
  "fffcefdg160/cdg10/ddg14/effffffbcdffffdfdfffffffefbdfb627g28/4fdffffffff7fefffe04g11/d",
  "g16/bfffff26fffffffff7ffdff46fdg110/"]

/-- Packed bitset 80 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask80 : Nat := sunMask% [
  "g197/ag19/40g10/ebg11/bffffcffdffffffffefffff46g11/9g16/71ffff4g18/3ffffbg11/bfffbg26/",
  "afffffbg28/bg163/7fffffdg63/df7ffff77g112/3g41/ag36/5ffff7g12/dg84/5ffffffff9fffbg127/",
  "dg29/dffdg38/7ff5ff7f7fffbg19/7g29/7g37/bg21/7g11/7fffff7f3g13/eg12/affffeg11/eefffffb",
  "g58/ecg23/affeg49/bbg40/77ffeg31/7g53/6fffff7g24/affeg14/bg17/bg10/7fffff77ffff37ffag4",
  "4/bffffeffdfffffffffbg40/9fffbg19/8dg10/afffeg11/eg32/dg22/cddfffffffffcfdfffeg30/effe",
  "fcg11/eeffffdg23/cffdfffddfffcfffafffffffcfdffffbffff8g25/7g45/eg11/2f7g23/dg11/7g11/7",
  "g22/6g25/7fffffffff65fefffffffff7fffffffff9g11/bfff3g13/dffdg14/dg15/bg19/5fffbfffffff",
  "dffdff7fff3g109/eg47/bbg46/effffffbffffb67g10/7g11/e7g58/77g11/7fffff7g19/ag15/ddg41/7",
  "g10/dg141/bbffbg32/cdg10/ddg22/ddg16/bffbf66g10/e7g11/affffcfdg10/affff00g11/9g16/39g1",
  "8/dffff3g111/"]

/-- Packed bitset 81 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask81 : Nat := sunMask% [
  "g125/ag71/ag19/50g13/dg14/dffdg14/53f7fffffffff1g16/71ffff5ffdffffffffdffffff0g221/adg",
  "29/dfffffffff7g18/7g34/df7ffff65g154/b7g35/dffff57fbfffffffffdg21/7g20/dbg40/57g10/5ag",
  "160/dg10/7g29/757g74/7g34/73fffff777bfffffffff7fffff7f3ffag32/bffffffffefffffbg11/7g17",
  "/bg106/bbg28/9g11/7fffeg17/bg13/3g23/dg35/7g41/73g17/3g16/77ffff3fffag52/dg27/dg10/dg1",
  "1/dg23/9dg10/bfffeg44/ddg21/dddg11/dfffdddg35/dg10/eg36/dfffffffafffffffffdffffbdfffde",
  "g76/7fffff377g15/da7fffbfdg46/ag12/dfffffffffdg11/9cdfag35/3g16/dg17/7g12/bg10/57g10/d",
  "bg17/3fff7g13/eg27/7g19/bfffffffff7f7g27/7f3fdfdg12/dg14/9ffdffffffff7bffff1ff7g10/dg1",
  "2/5ff7g17/dffffffadffff67g27/bg12/37g34/7fffff77g11/7ffff27g19/ag15/dg53/dg17/dg127/bg",
  "32/cdg10/ddg22/cdg16/bdfbf33g28/9fdg10/3ffff11g28/b9ffff37g12/dfffffdg110/"]

/-- Packed bitset 82 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask82 : Nat := sunMask% [
  "g217/20g46/75g11/9ffbg13/73ffff6g18/7ffff9ddfbg38/afffff9dg45/dfd9g148/dg15/5g47/df5ff",
  "ff77g112/7g41/ag36/5ffff7g12/dg39/dg44/5ff7fffffffffbg127/9g29/dg17/5g23/df75ffffffffb",
  "g19/7fffffffbg59/bg35/7fffff3g44/eg64/ecg28/eg47/bbg23/bg52/5g12/9g40/6f7fff7fffbg38/b",
  "g17/bffbg14/7ffff3fffbg11/7g37/cfdg10/bg32/7fffffff9fffbg19/8dg40/eg18/dg22/ccg10/cg41",
  "/eg11/eeffffeg26/dfffddfffeddfefffffffefdfefffffff8g71/eg11/2f7g15/eg113/dfffbg25/dg17",
  "/dg35/9fffbfffffffdfffff7fff3g109/eg95/effbfffbffffb7g77/7ffffe77g11/7fffff7fffffffbg2",
  "7/dg31/bfffffffff77g10/dfag176/cdg10/ddg21/bddg16/bffbf67g28/cfdg10/effff44g11/dg22/37",
  "g12/dfff67g111/"]

/-- Packed bitset 83 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask83 : Nat := sunMask% [
  "g221/7fffffbfffffff3f7g10/cecfffffffffcg20/bg13/77f7bf6f7fff757g15/dfdfffbfffbfffffff9",
  "bddbffffffffddg10/9dg27/dfdfffbff7fffffffff55d7fdffdffdf5f7g128/25g10/edg41/dffff3g18/",
  "5fffff5g154/eeg27/dfdffff55g10/7ffffdf4eg224/9g17/9fdfffffffffdfddffffffffbg19/dffffff",
  "fffdfdfffbfdfff1g17/5fdf7g119/bffffffff7ffbg20/eg31/77g14/7ff7g13/efff7g15/6eeffffffff",
  "fecg42/7fbff7ffffffff7f7dffeffaef7f7fffffffffbg37/eg16/9dg11/dg27/4f4fffffff3g13/baffb",
  "g19/bbg17/bfbbg13/77ffbf7fffbg11/7f7fff7fffffffbffbbffffffffeg10/dfddg42/7fffffff1fffb",
  "fffffffcfca3f6fff3f8fffffbg11/cecfeffffffffdg10/aaeg16/ddg21/cfdfefdddfffffcfefffdg21/",
  "eefebffffffffcfeffffffffeeg31/cffffffffefffbfffffffefffbfffffff8fffbg27/dg29/dfbffffff",
  "fefcfffffffff2f6fff7fdg11/cfff9fdg15/9357bg20/9dg27/dfd77fffdbbfff5fbfdddfffff5b3fffff",
  "ffcfffbg13/5f5fafffffffdfdg11/dg17/dg21/dfffbg13/cfffbg109/efffffbffbffffffffaafeg11/e",
  "ffffffffbeg30/efffbg17/effaffefefff9fffffbg11/9f64ffffffffdfecg44/b373ffaf6fffd77dffff",
  "7fffff6g23/5fbfffffffffcg11/cg19/bfffffffffd6ffff53ffffffafff5dg10/eg129/9eccffffffffd",
  "dddg27/ddg21/9fcg15/dfcfbg216/"]

/-- Packed bitset 84 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask84 : Nat := sunMask% [
  "g235/7g59/7fffff6fffff7g331/5fffff5g190/55g15/df5g327/7fff7g221/7g28/eg56/7ffdffeffeff",
  "7g192/7g22/7g101/dfdf7fffffffeg41/eg41/eg56/eg50/eg11/eg11/cg83/6f7fff7g13/dg111/cg17/",
  "dg65/dg17/dg113/eg95/efffffefffffdg17/df77g11/eg50/ef7fffdf7dffff7fffff7g47/dg47/5g143",
  "/ddg62/dfdg15/dfdg218/"]

/-- Packed bitset 85 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask85 : Nat := sunMask% [
  "g221/7g13/3g12/dfdg30/bg13/77g11/5g34/9g12/dg11/9g28/dg33/7g140/eg47/3g18/7fffff7g154/",
  "eg30/dffff5dg17/cg225/bg17/bg59/bfffff3g174/eg47/7ff7g46/dg44/bg14/dg58/eg57/6f6ffffff",
  "f7g73/7fffff7g15/7g37/dfdg43/7fffffff1fffbfffffffcfcfffffffff8g17/dfdg40/dg22/cfffeffd",
  "dfffffdg40/dg76/8g71/eg11/2f6g17/eg23/77g21/9g42/7fbffdfffffffbffffffffdg17/5g11/dg53/",
  "dfffbg13/efffbg127/bg55/eg24/bffffefff9g17/9f75ffffffffdffdg44/b3ffffff6fffd77dffff7ff",
  "fff6g23/7g11/dg11/dg30/7ffff5fffffffbfff7g141/9g11/ddg29/dg22/9g21/bg216/"]

/-- Packed bitset 86 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask86 : Nat := sunMask% [
  "g235/3g59/77ffff6ffffff5g16/dg17/9ffdbg20/9g47/57d7ffffdffff7f7g140/edg46/3g18/5fffff7",
  "g154/eg35/55g10/7ffffff5g225/bg17/bg59/bfffff3g17/7g135/bg20/eg64/eg32/dg44/bg14/dg116",
  "/6f7fffffff7g13/bfffbg20/bg35/7ffff7fffbg11/7g37/dfddg42/7fffffffdfffbfffffffcfdffffff",
  "fff8g17/dg23/eeg40/cfffffddg104/bg19/8g71/eg11/2f7g129/cg17/5fffbg61/dfffbg17/bg109/eg",
  "17/bg24/eg52/eg11/9g17/9ff7g57/7ffffff7fffd77dffff7fffff7g25/bfffffffffdg11/dg30/7g12/",
  "bfff7g141/9fddg62/9fdg19/bg216/"]

/-- Packed bitset 87 in the quad geo3r06pos x certificate. -/
noncomputable def certificateQuadGeo3R06PosXMask87 : Nat := sunMask% [
  "g221/7g13/7g59/7fffffeg337/7fffff7g190/5dg327/7g17/7g132/7g71/7ff7g35/eg70/dg116/6f7ff",
  "fffff7g73/7g21/7fffff7g77/7g31/eg17/efffeg19/eg41/efffeg11/eg25/eg23/eg41/eg11/eg11/cg",
  "83/6f7g129/cg19/5feg21/dg39/dg239/dg17/df7g65/7fffdffdffff7fffff7g23/5g23/dg30/7ffff5g",
  "11/5g207/dg238/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R06PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R06PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R06PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R06PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R06PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R06PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R06PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R06PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R06PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R06PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R06PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R06PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R06PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R06PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R06PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R06PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R06PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R06PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R06PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R06PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R06PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R06PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R06PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R06PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R06PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R06PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R06PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R06PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R06PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R06PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R06PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R06PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R06PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R06PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R06PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R06PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R06PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R06PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R06PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R06PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R06PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R06PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R06PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R06PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R06PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R06PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R06PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R06PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R06PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R06PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R06PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R06PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R06PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R06PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R06PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R06PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R06PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R06PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R06PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R06PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R06PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R06PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R06PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R06PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R06PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R06PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R06PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R06PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R06PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R06PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R06PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R06PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R06PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R06PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R06PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R06PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R06PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R06PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R06PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R06PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R06PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R06PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R06PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R06PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R06PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R06PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R06PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R06PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28276, 27251, 92303, 25288, 27246, 20170, 25469, 8197, 8220, 91145, 28489, 118657, 59092,
    51441, 198480, 204295, 184385, 100210, 150804, 228186, 82271, 50758, 26040, 95128, 217489,
    118607, 39227, 31896, 20704, 224065, 102376, 29093, 104147, 33267, 70285, 25448, 166075,
    39495, 36517, 277999, 70295, 95862, 198558, 163199, 231191, 673, 258823, 247948, 129296,
    138158, 223016, 190984, 52054, 188284, 104442, 92370, 198610, 93319, 25928, 206574, 207927,
    171832, 118554, 52028, 21545, 93300, 217073, 75997, 165708, 38772, 118220, 70689, 94505,
    47213, 224153, 166084, 76108, 223828, 156840, 80516, 145636, 93047, 70797, 35936, 145565,
    277689, 60254, 168758, 28640, 70527, 77047, 60231, 39707, 119832, 252452, 39651, 91371, 29412,
    107499, 914, 21017, 27525, 79691, 123867, 257322, 229229, 116096, 51456, 36714, 27733, 163298,
    33201, 26111, 9412, 130384, 277498, 203288, 21177, 60375, 232077, 168046, 20914, 60346,
    224139, 9327, 978, 188965, 100300, 249176, 205004, 29512, 248287, 54380, 172236, 246050,
    28990, 203582, 110765, 213121, 154711, 1871, 100454, 61893, 60499, 94207, 131271, 71777, 2000,
    185839, 296480, 34004, 154094, 75238, 199466, 203427, 61005, 83533, 232017, 71133, 2313,
    228323, 173962, 248098, 146907, 180283, 219554, 151570, 77413, 248660, 60527, 261626, 93560,
    137135, 308513, 199146, 60840, 157723, 217233, 4829, 268530, 175415, 228889, 60947, 130346,
    276056, 158148, 197060, 143800, 261065, 230459, 48799, 54417, 122106, 129162, 244457, 40543,
    204676, 166714, 169034, 269277, 146253, 60663, 274116, 85956, 129925, 169555, 23358, 54689,
    86388, 212612, 23452, 11431, 37438, 147035, 230501, 155038, 63311, 56007, 2914, 104259, 29954,
    54187, 175610, 4699, 218245, 108906, 141334, 190623, 155124, 137193, 151257, 191189, 157735,
    232086, 33793, 204657, 136073, 196994, 3376, 61950, 61450, 157934, 110827, 252499, 172023,
    166673, 191247, 192811, 10250, 288709, 23309, 11339, 100824, 102081, 80900, 240935, 245455,
    184970, 138631, 117054, 105070, 86033, 2593, 63805, 83678, 185894, 86497, 55032, 207136,
    105167, 111592, 56018, 112356, 122154, 129407, 186087, 295221, 295607, 147654, 128475, 63962,
    253471, 72273, 143516, 168881, 27628, 249841, 93788, 154204, 105425, 101001, 76067, 246330,
    274266, 63978, 32573, 63987, 37836, 146624, 63023, 91200, 240202, 167154, 96219, 151368,
    60727, 143107, 120520, 39003, 119150, 94669, 96987, 306452, 138916, 72062, 75489, 62216,
    163928, 123210, 105182, 82314, 55236, 179128, 182191, 236074, 163693, 131901, 199304, 129388,
    151630, 77297, 163950, 197119, 179035, 103476, 97421, 4329, 242217, 123250, 143102, 130001,
    158797, 120612, 23645, 46440, 82331, 156472, 154174, 245632, 131769, 72294, 184541, 306287,
    55466, 62854, 259645, 175592, 62902, 4584, 152689, 37816, 91752, 87366, 11611, 123496, 72428,
    248175, 199268, 189954, 237675, 274141, 123656, 232501, 21613, 186100, 284802, 248746, 63939,
    249602, 147682, 5066, 232305, 64008, 64160, 101084, 164069, 164088, 299273, 289117, 205184,
    280524, 214670, 87520, 97945, 278217, 245163, 221842, 174969, 327500, 174032, 105735, 225291,
    73227, 167395, 289147, 290133, 64470, 259334, 87725, 139389, 265310, 257814, 139422, 169771,
    194544, 200266, 64680, 284312, 313956, 263896, 186352, 132477, 176116, 283577, 245170, 64888,
    292583, 263964, 263978, 64953, 219194, 293171, 65037, 246508, 137474, 321227, 317088, 282622,
    182478, 318151, 108683, 318164, 42286, 108197, 200389, 106095, 141849, 98453, 65193, 141862]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [317511, 204373, 36256, 253885, 318180, 109723, 5842, 302010, 272232, 176568, 88082, 15257,
    191944, 269628, 189355, 5981, 164487, 88144, 56126, 261974, 256728, 259724, 205349, 189362,
    303080, 200868, 166982, 318469, 283685, 233329, 66405, 262065, 245013, 186809, 281897, 139896,
    193292, 130640, 92908, 324481, 300750, 295626, 326197, 66464, 262142, 140034, 274681, 235361,
    278397, 311798, 95749, 281966, 56526, 285500, 327518, 300777, 205437, 176816, 193059, 187028,
    318221, 238415, 222947, 192303, 314849, 212697, 250598, 288426, 286815, 148816, 295792,
    130828, 187158, 263509, 286166, 297880, 187230, 276198, 16112, 296687, 92092, 223567, 16182,
    258234, 213766, 303155, 196715, 246999, 326473, 295044, 149073, 56801, 238568, 317958, 16357,
    118827, 288860, 272887, 164750, 312319, 239683, 16479, 89025, 24566, 281350, 317815, 290553,
    76437, 289474, 67619, 170844, 161186, 183910, 321287, 217364, 226718, 231603, 327521, 134106,
    201575, 236749, 38239, 283043, 222045, 327542, 326742, 320620, 238760, 309656, 187487, 228678,
    314455, 308916, 231254, 251184, 182927, 187503, 258320, 137885, 215521, 134269, 283956, 50550,
    318334, 122893, 47869, 324321, 215592, 275442, 255273, 126892, 303240, 134361, 206482, 81600,
    315066, 34807, 189615, 165671, 17146, 149408, 195711, 291199, 282192, 129769, 177693, 290062,
    27113, 206299, 264764, 187767, 308978, 305703, 277254, 49277, 17481, 234155, 202012, 227079,
    127091, 153536, 280154, 46710, 114847, 245599, 127144, 316849, 134671, 202071, 155971, 157327,
    260316, 136566, 266229, 157350, 165020, 280236, 202221, 301736, 68597, 58128, 218445, 18024,
    115108, 282271, 210481, 290628, 90501, 318353, 258544, 218943, 127469, 68903, 210587, 298417,
    90592, 106862, 127588, 185297, 252094, 168564, 295549, 157405, 211782, 69045, 327552, 294123,
    18792, 202681, 78922, 134937, 50716, 18892, 153758, 178286, 216042, 288583, 99608, 316499,
    263031, 300221, 244717, 286360, 245392, 150182, 288503, 45351, 318404, 271189, 258662, 309816,
    188220, 210919, 263067, 45442, 315670, 228788, 227994, 323622, 150522, 312264, 49403, 292536,
    312136, 49787, 135205, 253243, 81848, 38684, 231178, 211028, 315986, 268008, 115727, 239299,
    318429, 156373]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 58933, 47081, 25243, 20139, 94356, 8154, 69967, 69949, 228164, 69922, 203147, 129777, 8169,
    51638, 75797, 51561, 25378, 230852, 32249, 198457, 109760, 74700, 51621, 51661, 192662,
    203166, 51768, 47153, 38848, 51749, 79217, 20523, 120421, 31732, 48495, 198539, 8299, 77116,
    8432, 136951, 36322, 51683, 149, 25816, 82801, 241814, 27321, 8786, 118565, 49961, 245991,
    71081, 8400, 82877, 115960, 181592, 39233, 240925, 135782, 104417, 107486, 74719, 444, 59310,
    33530, 294988, 84772, 154546, 271502, 95248, 80259, 71099, 228206, 59585, 110394, 116242,
    116809, 28774, 9863, 9872, 59791, 102563, 49544, 51824, 198655, 70762, 163268, 287167, 181685,
    79601, 151135, 9307, 32773, 77809, 35259, 224124, 203492, 9382, 84791, 204123, 26115, 154627,
    28806, 116161, 48431, 36561, 45815, 1144, 47410, 31713, 76005, 240120, 9330, 276677, 165475,
    123833, 229253, 224283, 10986, 77932, 151912, 1798, 193683, 214081, 75365, 61466, 154701,
    146126, 120507, 96162, 54712, 228977, 199861, 54105, 62957, 203227, 154775, 39675, 21367,
    84869, 145423, 76945, 1368, 145073, 33668, 145763, 10891, 39990, 285291, 158164, 188298,
    145814, 266622, 223056, 231473, 62016, 71477, 228897, 169317, 117077, 86481, 229286, 37418,
    101788, 158382, 13896, 181035, 105213, 111079, 54091, 145008, 97372, 223415, 265574, 121830,
    77745, 95404, 41606, 228360, 9206, 3096, 70903, 144452, 76974, 77122, 207961, 155094, 3149,
    75198, 21589, 86816, 13003, 61406, 116467, 30147, 100766, 30195, 53628, 40544, 154987, 265393,
    204861, 163669, 37026, 29866, 189823, 216438, 3927, 117197, 2785, 175534, 29891, 83225,
    240286, 163952, 83235, 50123, 111695, 131958, 26922, 12777, 22908, 232329, 87139, 13675,
    56053, 23688, 107756, 252537, 118392, 135389, 289093, 73119, 81260, 97840, 237874, 241032,
    312439, 235957, 14424, 5568, 314410, 148136, 93168, 87962, 106419, 125439, 325750, 101185,
    179629, 220306, 27973, 209501, 229845, 293356, 113373, 85074, 324700, 129243, 315029, 57488,
    245939, 217822, 89782, 189635, 142141, 119580, 318766, 297399, 90382, 162155, 259277, 167817,
    101938, 295497, 193649, 281298, 115609, 299247, 251839]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [36316, 32211, 20214, 35165, 115777, 20150, 84750, 32872, 75918, 49933, 184033, 39199, 31657,
    92362, 70149, 231949, 31667, 70138, 25939, 241833, 115923, 39523, 123140, 151147, 137788,
    294002, 83714, 269375, 194389, 8386, 457, 118196, 144475, 95527, 251891, 216417, 237724,
    55448, 155370, 26268, 12818, 250321, 222247, 258108, 307010, 121032, 210328, 311220, 150622]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [35165, 32211, 120, 31657, 207109, 184033, 84750, 39199, 49933, 75918, 231887, 31667, 8361,
    214135, 9662, 51857, 231919, 25939, 118316, 47148, 204535, 39523, 1325, 20319, 108590, 123140,
    198709, 145457, 143059, 224327, 40210, 172484, 48676, 83714, 109873, 525, 166499, 49978,
    47628, 20881, 145490, 77383, 118196, 10355, 191070, 117093, 237725, 13321, 151603, 138705,
    50269, 199126, 163727, 155370, 2931, 119278, 87443, 268623, 15158, 200723, 258108, 315879,
    121918, 57902, 165235, 35413, 192536]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [120, 75918, 207109, 84750, 95807, 184033, 31667, 36636, 9647, 231887, 49933, 115923, 748,
    181794, 8361, 51857, 8386, 70871, 25939, 79372, 52239, 108590, 231919, 39523, 47338, 241832,
    231949, 259149, 20319, 91175, 525, 204535, 9536, 198709, 110062, 70674, 137788, 95908, 110488,
    71841, 34019, 224327, 172484, 107456, 123140, 116237, 166499, 22950, 39553, 70976, 118196,
    61239, 246070, 54463, 151526, 251891, 172312, 108853, 216417, 13244, 124919, 29873, 13321,
    232434, 83714, 155370, 109209, 268623, 15158, 250321, 258108, 121032, 210082, 327583, 141134,
    215917, 306147, 192536, 115646]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [36316, 32211, 20214, 35165, 115777, 120, 25277, 32872, 20150, 75918, 31657, 82915, 31667,
    70149, 85125, 47148, 8454, 25939, 231887, 206544, 109873, 151147, 21327, 143059, 53302, 95527,
    48676, 83714, 269375, 79667, 102408, 145457, 110141, 2027, 10355, 251891, 122466, 163727,
    217686, 215052, 32651, 315879, 74014, 121918, 57902, 311220, 165235, 35413, 150622]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8103, 207109, 20139, 84750, 32211, 69949, 69922, 32249, 51561, 35508, 45690, 207899, 51807,
    20319, 51621, 141186, 203166, 8400, 49933, 27461, 36552, 31667, 130960, 525, 70305, 20523,
    59257, 198539, 444, 224080, 108590, 229192, 118565, 141212, 70176, 31771, 546, 49961, 180598,
    157523, 104417, 25816, 39233, 190758, 59656, 25719, 85226, 47982, 168769, 51682, 102563,
    197442, 231919, 102408, 25952, 84869, 25974, 28342, 79667, 8872, 151135, 25939, 213640, 50921,
    154627, 52179, 60003, 198709, 21421, 76945, 310104, 70751, 26392, 77383, 10031, 47148, 20427,
    52746, 168068, 20881, 84772, 28774, 9769, 9935, 49544, 45736, 36561, 1325, 243870, 137067,
    241332, 79372, 79601, 102671, 52930, 53128, 94476, 75118, 52219, 77932, 53257, 9307, 39588,
    163268, 240186, 102582, 70585, 228242, 276679, 116175, 128242, 108787, 59791, 143059, 53329,
    61029, 151501, 135330, 54532, 230909, 230920, 214309, 29755, 112213, 97110, 163788, 85125,
    224124, 71218, 39767, 35311, 242100, 206031, 10355, 205009, 36841, 77990, 207406, 138241,
    79384, 224327, 120507, 96162, 129913, 157950, 95365, 36985, 158116, 2931, 118628, 232329,
    101043, 77368, 21367, 95506, 104563, 95224, 54338, 138337, 145828, 151526, 185119, 189915,
    271508, 61533, 30252, 228897, 269042, 95497, 85978, 62098, 240146, 13821, 37418, 257758,
    199126, 193491, 299864, 167350, 97400, 13525, 37690, 40351, 96725, 152603, 182235, 138455,
    169152, 3032, 211415, 79278, 145429, 168156, 1904, 22211, 205911, 151237, 144072, 60548,
    118982, 224531, 196409, 214273, 188298, 244815, 305204, 231326, 214081, 142896, 100766, 23214,
    13080, 163565, 86001, 237725, 297997, 86531, 234977, 216438, 166235, 53922, 212166, 13321,
    232434, 55326, 41771, 229433, 103433, 138705, 239440, 240286, 152317, 50269, 225033, 83235,
    4227, 23580, 143660, 191423, 4304, 169410, 62704, 40987, 96673, 72995, 11551, 139044, 112594,
    112636, 276068, 105417, 231019, 142576, 87139, 73058, 71640, 252537, 311497, 23742, 289093,
    73119, 87443, 64253, 315242, 214636, 327161, 64379, 235122, 312388, 299664, 169723, 263865,
    318865, 152880, 286609, 284345, 144230, 268623, 87962, 125439, 15156, 200723, 215008, 215052,
    200861, 216609, 259750, 245258, 281862, 319125, 43230, 176801, 236726, 66719, 192169, 193089,
    212719, 16143, 286020, 43765, 295370, 165590, 43871, 250889, 195301, 250929, 233773, 67443,
    190168, 76467, 113996, 123508, 121918, 303665, 292348, 90079, 114857, 284082, 142112, 294228,
    266203, 268198, 78831, 17776, 308407, 90382, 234366, 316734, 127474, 252197, 297424, 285071,
    290234, 313462, 255882, 321724, 284224, 196231, 178575, 25072, 301558, 315755, 156241, 69605,
    115609, 312382, 115646, 251838]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [39, 47081, 25296, 25243, 35165, 75797, 184033, 8169, 136951, 51749, 74700, 27321, 36322,
    211143, 129777, 51661, 245079, 51857, 149, 51768, 74719, 35568, 116809, 82206, 245991, 116242,
    185666, 48494, 45767, 92784, 135782, 107486, 198457, 115872, 120421, 51824, 8786, 77809,
    77122, 9872, 48431, 79217, 74594, 145371, 1144, 91490, 76974, 60056, 118316, 32773, 198655,
    35259, 166499, 31713, 219265, 154659, 123833, 158164, 129831, 198109, 146164, 122530, 118731,
    169317, 172484, 271292, 163727, 257284, 129461, 13675, 95404, 231900, 9206, 39523, 70903,
    47410, 47628, 145457, 110394, 32810, 229253, 269253, 3141, 242005, 155137, 4832, 285291,
    21589, 13003, 61406, 116467, 29612, 53628, 229339, 117077, 41291, 199861, 105140, 180476,
    97372, 163952, 4209, 50123, 286277, 22908, 107756, 41606, 269339, 81260, 312439, 235957,
    214688, 223847, 84156, 132647, 106419, 312207, 325750, 113373, 130957, 315879, 188666, 236395,
    287347, 189635, 180728, 296379, 298554, 101938, 234466]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 47948, 25300, 25243, 228150, 20221, 254, 74696, 238, 95148, 32691, 8253, 70092, 51857,
    36322, 149, 82206, 51769, 75891, 70070, 109821, 91490, 107484, 29084, 59894, 52312, 218532,
    36357, 9206, 145371, 77808, 52616, 231900, 207908, 135782, 47338, 240480, 136751, 172040,
    172484, 33549, 153970, 48494, 178976, 82923, 1416, 27672, 47628, 102824, 76005, 145626,
    163250, 229253, 96343, 122530, 36969, 72144, 208308, 257284, 286277, 22928, 70328, 21339,
    31919, 70768, 145406, 1598, 52320, 9446, 3149, 218698, 10295, 142523, 4834, 129696, 2093,
    138301, 213653, 85737, 124595, 135953, 61406, 198109, 146164, 36892, 23322, 229339, 124320,
    111512, 111546, 54025, 2785, 191363, 180476, 111079, 141419, 146393, 204912, 278108, 152649,
    62970, 41606, 116752, 64088, 235957, 214690, 5903, 172887, 325751, 283696, 170495, 43232,
    6455, 56896, 273236, 167754, 68914, 313665, 106903, 90748, 180222, 120240, 101677]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 25296, 228150, 75797, 184033, 203188, 8169, 748, 136951, 51749, 238, 74700, 27321, 8253,
    51612, 36322, 129777, 51661, 206321, 74719, 51857, 245079, 51769, 211143, 20467, 109821,
    115880, 48494, 45767, 223585, 71195, 52312, 284, 74594, 207908, 77809, 31713, 91490, 116809,
    77122, 59894, 9872, 79217, 245991, 145371, 22950, 76974, 37167, 8233, 231900, 1144, 218206,
    1450, 52616, 1598, 145626, 163250, 229253, 118196, 155137, 198109, 23322, 122530, 118731,
    229352, 172484, 72158, 62885, 95404, 33549, 39523, 32773, 3096, 47338, 70903, 47410, 47628,
    39548, 110394, 204616, 219265, 154659, 189020, 22197, 3141, 218698, 10295, 242001, 13003,
    256613, 265544, 85797, 61406, 266645, 29612, 36892, 111339, 175441, 37354, 235052, 96405,
    97060, 271292, 111546, 105140, 29873, 108952, 180476, 111079, 141419, 146393, 204912, 278108,
    121830, 286277, 152649, 4600, 64088, 235957, 132647, 143280, 5903, 217598, 325751, 239672,
    188666, 189635, 157369, 270510, 298795, 296379, 167754, 101938, 313679, 109743, 90748, 178788,
    120240]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [47081, 25243, 35165, 228150, 20221, 8169, 136951, 95148, 82746, 70092, 198457, 74696, 39199,
    51661, 8253, 74719, 25378, 20262, 149, 91164, 228206, 45767, 168693, 35568, 75891, 82769,
    245079, 21327, 47153, 35604, 168659, 185666, 107484, 48417, 211143, 163326, 60056, 9872,
    118316, 120421, 59193, 8749, 8786, 82915, 35259, 116809, 9907, 70643, 74594, 33549, 9206,
    70903, 47628, 1057, 59894, 221598, 96018, 146164, 257284, 63577, 135782, 32773, 110394, 80279,
    213653, 191070, 198109, 172040, 118731, 169317, 175469, 124972, 235558, 41606, 130619, 21339,
    27672, 70768, 76005, 123833, 85501, 10295, 13003, 2093, 174851, 94609, 145814, 185132, 266645,
    116467, 30147, 123624, 100556, 224412, 229339, 29678, 13107, 303769, 199861, 105140, 3927,
    180476, 204912, 50123, 237701, 63487, 244046, 266451, 158130, 108046, 81160, 83327, 22908,
    217686, 41822, 3063, 214690, 223847, 218306, 216490, 84156, 88119, 172887, 176718, 125950,
    43232, 125959, 6455, 66995, 130143, 143342, 324463, 226420, 315879, 287347, 293618, 180728,
    17711, 251366, 298554, 313665, 323927, 180222, 156278, 128210]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 207109, 25296, 84750, 32211, 69967, 69949, 51561, 69922, 8169, 123721, 231887, 74700,
    168022, 75797, 32249, 27321, 230852, 207899, 8253, 129777, 51621, 45690, 203166, 82206, 36322,
    211143, 51768, 95807, 184033, 238, 51612, 51661, 109821, 8400, 49933, 51857, 51749, 25378,
    203188, 74719, 748, 79217, 8361, 48494, 525, 118565, 74594, 45767, 229192, 49961, 120421,
    25816, 59310, 39233, 149, 51682, 70176, 546, 20523, 71195, 77122, 102571, 231919, 33530, 444,
    294988, 60109, 9872, 181592, 9662, 136951, 231900, 51824, 116809, 49544, 245991, 59714,
    240186, 154604, 84772, 310104, 154627, 79372, 107486, 77809, 33238, 1325, 1191, 241832, 31732,
    36561, 77368, 9307, 9536, 47338, 110062, 163268, 22950, 49978, 59704, 218206, 53128, 110394,
    204616, 25974, 28774, 95939, 29747, 79667, 21367, 1144, 31713, 224124, 59585, 94476, 9330,
    219265, 229253, 59791, 208115, 142523, 131380, 155137, 158164, 257431, 122530, 157950, 112215,
    216438, 105140, 198709, 25939, 70674, 47628, 102824, 39553, 203492, 91490, 168769, 76974,
    84787, 70585, 95718, 257663, 118196, 155094, 72509, 143786, 242005, 4832, 60606, 205023,
    135330, 151526, 104580, 247978, 108846, 172312, 157672, 154399, 228897, 229352, 37354, 254084,
    96405, 172484, 95365, 97110, 229286, 297997, 29873, 13321, 41771, 111079, 29891, 54091,
    145008, 137962, 131958, 118628, 129461, 95404, 62957, 4600, 73058, 39523, 3096, 70903, 47410,
    145532, 52930, 84869, 145423, 168068, 269253, 1904, 144074, 60548, 285291, 21589, 13003,
    196409, 188298, 77990, 48736, 61406, 61466, 145828, 282838, 198109, 29612, 53628, 60624,
    224246, 54578, 131444, 111339, 62098, 296895, 97060, 53777, 41291, 3606, 86481, 199861, 75533,
    3778, 13244, 234977, 166235, 232434, 77594, 151603, 108952, 87295, 175534, 103433, 138705,
    163952, 146393, 83235, 50123, 194345, 191423, 142576, 121830, 2931, 286277, 72363, 87139,
    75569, 37786, 3032, 71640, 252537, 41606, 225148, 64253, 235957, 105614, 214688, 223847,
    64379, 314686, 287142, 159355, 280562, 84080, 152796, 132573, 98286, 132647, 302235, 268623,
    106419, 15156, 5903, 250321, 81478, 319125, 318204, 318641, 192284, 291646, 315481, 188666,
    233776, 84528, 113891, 113996, 123508, 206919, 189635, 142112, 294228, 235668, 260361, 78831,
    195914, 138114, 296379, 101258, 167817, 101938, 324024, 289731, 99374, 123363, 313679, 290234,
    134905, 31537, 178293, 99585, 306607, 180220, 192536]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35100, 8154, 94356, 35866, 51638, 198457, 35139, 192662, 39823, 8299, 91175, 181794, 46224,
    52179, 52239, 151135, 52616, 116242, 231949, 35197, 8386, 8432, 9382, 116175, 287167, 48431,
    137216, 118528, 203227, 198655, 52580, 71081, 9007, 85578, 163250, 122298, 230819, 3254,
    34019, 243942, 62016, 117077, 9206, 70891, 35259, 39902, 1598, 70976, 28806, 95908, 3149,
    168454, 21734, 246070, 71841, 61970, 23069, 208153, 266622, 146126, 260669, 37297, 108853,
    123195, 181035, 105213, 23518, 111056, 83225, 63376, 138778, 56053, 228360, 289093, 125106,
    49670, 193538, 109209, 244891, 87962, 85074, 312980, 218407, 141134, 297399, 18169, 24840,
    271764, 91101, 120248]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [35100, 20139, 35508, 51803, 284, 8233, 206321, 35866, 151135, 115801, 60003, 21421, 10031,
    52179, 20467, 20427, 20881, 59894, 189020, 48431, 28342, 85125, 39902, 163250, 231470, 72158,
    51038, 118528, 1012, 52582, 50921, 52616, 22197, 246070, 71841, 61970, 260669, 271508, 61533,
    166703, 36985, 212166, 4227, 62885, 101043, 112676, 37167, 289093, 87443, 81247, 214636,
    125106, 314665, 242338, 14302, 176503, 200733, 217598, 284082, 270469, 270510, 90382, 99134,
    298261, 167754, 103911, 90748, 91101, 120248]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [35100, 8154, 35162, 35553, 94356, 35866, 122, 206321, 20467, 192662, 39823, 35139, 8299, 52239,
    151135, 35197, 115801, 25616, 100257, 52580, 59894, 189020, 231949, 48431, 137216, 109872,
    118528, 9007, 1598, 163250, 230819, 3254, 23069, 231470, 34019, 243942, 1012, 21668, 31807,
    228227, 71081, 39902, 192705, 52616, 70946, 181886, 95908, 22197, 168454, 246070, 71841,
    208153, 266622, 260669, 116465, 47387, 37366, 297711, 213141, 199584, 211376, 225016, 23504,
    111056, 12350, 175791, 83225, 138778, 101043, 56053, 37167, 125106, 236208, 242338, 14302,
    299915, 193538, 109209, 176503, 312980, 195716, 141134, 297399, 103911, 31459, 296011, 90748,
    192545, 271764, 91101, 120248]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [20139, 47081, 25243, 8154, 51638, 94356, 31667, 120, 51803, 198457, 36636, 151135, 85630,
    52179, 135782, 60003, 20319, 198539, 85125, 82877, 116242, 10031, 48431, 198655, 71081, 9382,
    116175, 169317, 117077, 20427, 203227, 70891, 166499, 20881, 168799, 3149, 110488, 10355,
    61533, 229339, 219616, 37418, 105213, 229435, 265574, 232329, 56053, 107756, 289093, 73119,
    87443, 235122, 87962, 200723, 304632, 165590, 297399, 90382, 306147]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 25277, 47081, 25243, 20139, 31657, 32211, 35165, 69939, 120, 51568, 69922, 75797, 8169,
    230852, 109760, 31667, 20319, 25582, 231887, 51661, 32251, 207899, 198457, 47153, 211143, 149,
    75918, 70149, 130960, 48495, 141186, 79217, 142204, 51749, 45767, 74719, 8735, 82769, 82801,
    74594, 25816, 120421, 84869, 150910, 198539, 116809, 85125, 70176, 231919, 85237, 444, 240925,
    214135, 116242, 102563, 20427, 94149, 35568, 76945, 228206, 80415, 102408, 8786, 151135,
    80259, 82915, 1325, 145457, 1557, 895, 9872, 21327, 70643, 141212, 79667, 79601, 51824,
    154546, 28774, 118316, 109873, 45736, 197442, 32773, 70762, 71081, 38809, 165807, 60056,
    276677, 154627, 77383, 145429, 221598, 198655, 185666, 145490, 310104, 123833, 48417, 193825,
    117093, 119278, 47148, 77368, 166499, 71099, 110394, 20881, 39990, 224283, 77932, 151912,
    22351, 94609, 136098, 120501, 230920, 129913, 97106, 257758, 239440, 257284, 63577, 118392,
    131544, 83383, 70903, 35259, 76005, 116069, 145073, 137067, 300551, 10891, 2027, 143059,
    158164, 213653, 53302, 223913, 198109, 182111, 116467, 77526, 54605, 104972, 169317, 29755,
    75482, 117077, 105140, 97372, 122132, 119263, 167350, 163727, 77333, 49648, 217686, 224711,
    135389, 75020, 9206, 39675, 32810, 116161, 206713, 60849, 77862, 194158, 175262, 13003, 2093,
    10355, 1798, 224531, 191070, 244815, 71324, 74781, 280334, 2381, 185132, 146164, 54510, 3577,
    30147, 231473, 100766, 30195, 229339, 62153, 2513, 175469, 112312, 101788, 37506, 189823,
    158382, 53922, 3927, 12278, 48676, 166581, 152317, 163972, 237701, 86762, 120813, 141684,
    41822, 107756, 41606, 130619, 55732, 81260, 214688, 223847, 200071, 84019, 216490, 84156,
    132647, 5507, 290375, 144230, 87962, 65891, 215008, 312207, 215052, 81478, 125950, 6719,
    291142, 293356, 66924, 226422, 315879, 188666, 236395, 85074, 123304, 76467, 113996, 57067,
    230589, 44291, 140913, 195656, 24662, 130749, 315121, 142141, 57902, 180728, 17776, 318766,
    293697, 278820, 298554, 305778, 270650, 311220, 295497, 156118, 255814, 35413, 288759, 304178,
    240030, 174801, 239276, 115609, 150622]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [207109, 58941, 20146, 8146, 25378, 206544, 81894, 165454, 32872, 38848, 59310, 27321, 272305,
    8432, 107486, 118565, 115960, 59791, 51638, 8454, 77834, 95939, 51561, 51768, 245991, 109814,
    59257, 45751, 8551, 95248, 9307, 45815, 163326, 144452, 151147, 47630, 76974, 84791, 204123,
    205981, 156848, 10349, 95527, 29566, 62016, 265393, 122466, 269375, 269324, 22935, 228360,
    8400, 20877, 271502, 36561, 154775, 49976, 21259, 77122, 240120, 26115, 196326, 9605, 198851,
    145763, 285291, 21589, 86816, 61406, 11788, 54463, 251891, 172312, 40544, 248302, 265574,
    62957, 312439, 235957, 125113, 237942, 35786, 235248, 106419, 32651, 162155, 259277, 312797,
    31620, 267961]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [207109, 8103, 79152, 58941, 25378, 81894, 51682, 272305, 35604, 51807, 93269, 27461, 102337,
    118565, 51561, 60003, 20523, 8454, 70876, 77834, 59791, 240146, 70092, 25939, 47630, 76974,
    91164, 45751, 108590, 163326, 77233, 138241, 50269, 3063, 51876, 59257, 9307, 70585, 196326,
    9833, 38796, 36841, 222386, 54463, 154738, 107790, 152282, 266707, 138705, 37603, 138457,
    12818, 3024, 252537, 125113, 159065, 219796, 35786, 172887, 209501, 125959, 160781, 123508,
    278605, 142112, 178038, 202650]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [207109, 8103, 58933, 84750, 8146, 25378, 51807, 27461, 27321, 51682, 49933, 118565, 115960,
    107486, 51561, 59257, 8432, 39233, 84772, 59791, 20523, 25939, 151147, 76974, 51768, 108590,
    245991, 59585, 229253, 145763, 10349, 188298, 138241, 108846, 71477, 240146, 265574, 228360,
    8400, 49544, 36561, 9307, 198709, 203492, 77122, 240120, 84791, 219265, 204123, 26115, 285291,
    21589, 54266, 61406, 48768, 11788, 224327, 228897, 138705, 240286, 50269, 252537, 312439,
    235957, 64379, 314410, 106419, 209501, 123508, 121918, 189635, 142112, 294228, 162155, 234466]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [8103, 79152, 58941, 203147, 8154, 206326, 206544, 58953, 81894, 70001, 27461, 70264, 33508,
    35604, 102337, 115960, 272305, 51153, 47125, 91164, 45751, 8551, 76974, 77834, 8454, 203227,
    70092, 245991, 21259, 109814, 76716, 28704, 163326, 47630, 110188, 196326, 10417, 95527,
    26665, 71477, 122466, 40266, 50269, 37603, 269375, 192754, 198699, 203498, 1368, 204123,
    26115, 198851, 143615, 151333, 145763, 131172, 189054, 222386, 77233, 251891, 154738, 36993,
    103290, 4304, 204338, 138457, 3063, 125113, 237942, 152915, 172887, 189435, 262462, 278605,
    127268, 305129, 135769, 68990]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [204287, 25300, 20097, 228150, 20139, 20221, 71, 69949, 36322, 123726, 129777, 122, 45690,
    91145, 25798, 25541, 85093, 74696, 32310, 35530, 79181, 204291, 189171, 27446, 75913, 143019,
    144398, 51441, 150901, 98, 59193, 20427, 214112, 224065, 217466, 29084, 76731, 70328, 70285,
    75891, 32323, 277999, 219228, 229194, 218175, 142177, 59648, 59365, 214137, 70392, 168658,
    85275, 85230, 120013, 116027, 247955, 82923, 118220, 74853, 59714, 94503, 1512, 198709,
    168068, 240186, 29408, 145670, 70810, 26070, 104500, 79362, 1416, 168281, 35936, 223829,
    38935, 70627, 110053, 75047, 70797, 145406, 26350, 978, 21421, 48528, 231952, 116096, 228222,
    60350, 29142, 21339, 79343, 20850, 203400, 60087, 178952, 27550, 77808, 208103, 59704, 21148,
    145626, 123783, 52312, 168134, 52320, 36679, 221532, 75949, 194218, 104603, 157614, 20914,
    283450, 47213, 1435, 203372, 70465, 218532, 189010, 21232, 70674, 107497, 52485, 237026,
    230689, 82424, 204616, 131125, 151324, 21260, 278116, 136598, 232055, 122524, 156781, 241429,
    10250, 288711, 191248, 53174, 141363, 218213, 53290, 80863, 1798, 76233, 146066, 265544, 3344,
    280459, 211228, 206738, 223508, 244815, 304943, 131561, 296859, 142896, 165521, 144496,
    135980, 71885, 80605, 85872, 39940, 2456, 46074, 198833, 228412, 146216, 116480, 36892,
    129925, 224823, 240286, 26890, 152405, 147600, 222449, 244782, 22771, 12570, 158437, 184541,
    269246, 1977, 300549, 32484, 10295, 35682, 138502, 86121, 60828, 71777, 61220, 96302, 146727,
    141486, 151245, 173497, 207175, 144072, 102869, 93099, 26485, 151941, 256613, 191321, 11716,
    93447, 13032, 124595, 77990, 135953, 11139, 2267, 110727, 136247, 120693, 229094, 231326,
    10485, 53564, 119006, 230993, 246240, 121490, 184173, 23309, 274112, 158217, 219569, 94565,
    71997, 224476, 96974, 13080, 85990, 172443, 31866, 29704, 141403, 213141, 37385, 169345,
    158010, 13800, 37481, 29379, 80958, 147091, 80763, 158654, 12418, 211286, 72198, 4995, 117340,
    77709, 249807, 213728, 96660, 39038, 100961, 33922, 182319, 237770, 165754, 225072, 154113,
    62666, 62682, 124799, 111839, 224929, 266451, 152535, 61761, 143516, 157008, 276068, 22197,
    206713, 197014, 91529, 154372, 72452, 235703, 166148, 181992, 151399, 232084, 100492, 72550,
    10318, 116397, 61323, 53452, 222386, 145824, 71897, 11213, 47665, 239383, 248693, 129913,
    94591, 29678, 157950, 100669, 11995, 142701, 62098, 36156, 80668, 172503, 129426, 54840,
    13191, 79978, 41673, 41686, 100906, 237616, 124724, 188489, 53867, 29852, 213593, 207138,
    78084, 117215, 54025, 36170, 97331, 194094, 23525, 40725, 224810, 158637, 4136, 204905, 78213,
    83235, 50107, 104247, 206654, 280438, 194345, 97389, 131969, 86075, 248386, 62753, 62770,
    83843, 249855, 22818, 131756, 203454, 93260, 248409, 13577, 100692, 80567, 26009, 95639,
    282838, 112093, 84996, 167229, 13790, 163654, 245478, 83717, 46146, 40716, 41775, 229433,
    12367, 236186, 193491, 224848, 236983, 155341, 300475, 242284, 87418, 324195, 241033, 299275,
    125101, 303600, 97888, 87520, 317088, 264046, 318865, 189768, 14792, 305241, 176309, 214897,
    179514, 327584, 65280, 42359, 204373, 181216, 176403, 249464, 314426, 232997, 304944, 23974,
    200541, 65661, 24060, 148317, 244631, 73355, 233133, 192965, 299681, 200832, 81460, 129504,
    170279, 211448, 318932, 142448, 73592, 261181, 319107, 174299, 274673, 186886, 66560, 56546,
    207039, 306046, 43306, 6492, 317802, 113208, 276888, 113243, 113258, 6621]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [56764, 318600, 318952, 126023, 280963, 148520, 201199, 304291, 133546, 319377, 246852, 285546,
    153241, 155650, 277564, 92059, 250736, 170570, 43756, 164686, 233656, 297154, 282051, 233807,
    170788, 282732, 283020, 170844, 170867, 195422, 300348, 255079, 226718, 247133, 76487, 170915,
    238693, 262443, 300518, 114015, 296699, 212230, 215466, 283470, 309660, 130200, 140793,
    218894, 322653, 257251, 272951, 255139, 134265, 318978, 142770, 153410, 126851, 275413,
    288473, 167048, 285661, 213497, 210105, 268412, 140898, 241489, 195656, 153442, 44370, 308333,
    234081, 24662, 302488, 282192, 180536, 290062, 277879, 149615, 320146, 303507, 277625, 197585,
    153620, 275514, 155971, 90134, 106592, 58184, 255790, 210399, 99019, 210441, 101278, 58253,
    178029, 294811, 134819, 314615, 251469, 275546, 68866, 284707, 320794, 165222, 210564, 231140,
    298417, 234409, 181414, 38522, 193649, 298979, 313665, 311262, 58573, 50673, 181661, 270824,
    94106, 284131, 327610, 318572, 234517, 34964, 38615, 205846, 19123, 107080, 221434, 19278,
    115429, 279024, 180111, 230238, 128900, 49772, 268260, 197901, 323479, 162788, 178622, 99825,
    247772, 227867, 270903, 288173, 162837, 101583, 228794, 293910, 247860, 94340, 150548]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 32211, 84750, 8101, 69967, 198457, 92289, 69922, 32249, 8253, 32659, 59003, 444, 59143,
    109821, 27461, 95128, 102563, 49933, 51807, 207908, 138010, 20523, 51769, 20704, 25412,
    109913, 48010, 224080, 81948, 39233, 118565, 703, 36357, 546, 104442, 85125, 36444, 52644,
    145429, 39205, 198614, 77368, 80538, 228242, 92344, 240412, 79601, 31919, 84839, 20881,
    130384, 100300, 27401, 145532, 52930, 91330, 196343, 189861, 241332, 131311, 172023, 198539,
    36561, 224114, 50921, 1325, 33978, 25749, 168769, 52666, 120650, 29512, 83496, 40571, 189947,
    129388, 52746, 25974, 84772, 60727, 142523, 21809, 190588, 252727, 266645, 261594, 80653,
    163565, 242153, 56028, 72144, 107973, 146393, 79292, 204912, 242192, 4248, 4304, 295607, 9307,
    60003, 163268, 213640, 25952, 79278, 100454, 143107, 137193, 157735, 81991, 242100, 151885,
    228893, 211320, 174851, 11171, 166666, 257622, 111259, 111270, 100333, 199476, 96951, 208183,
    80888, 54785, 181006, 29755, 29367, 2632, 240821, 234977, 93669, 317463, 131879, 155038,
    53987, 55182, 41394, 175339, 55236, 212166, 12278, 166098, 111592, 2785, 79419, 55326, 146353,
    180476, 147585, 138705, 236164, 206591, 143660, 191500, 12483, 204957, 121791, 97788, 289093,
    139152, 327161, 191531, 175892, 235957, 325764, 282622, 318166, 144230, 281768, 81374, 130045,
    315828, 139871, 246701, 245258, 291053, 306927, 140000, 228544, 299731, 240507, 144861, 56567,
    56638, 125986, 220442, 193089, 317813, 289470, 73774, 161073, 95557, 318638, 211617, 7702,
    201817, 7785, 114621, 267533, 90321, 298261, 294249, 213812, 127417, 305047, 213426, 202681,
    106903, 313462, 218458, 178406, 311297, 302517, 319431, 178431, 104031, 302548, 265131]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [25243, 51561, 173472, 35127, 20170, 31667, 49451, 49457, 130960, 59092, 20805, 185598, 21327,
    49544, 8519, 151202, 47990, 131007, 8220, 257663, 8233, 231900, 222165, 223589, 232077,
    269134, 80493, 244821, 20467, 70407, 39227, 79667, 71195, 178976, 102597, 102671, 102824,
    71218, 102832, 21545, 206496, 28774, 60926, 2093, 38950, 213653, 222431, 63133, 189233,
    147581, 72962, 62625, 26922, 8400, 59993, 25939, 21367, 70768, 228227, 39548, 84869, 1598,
    80478, 110101, 96219, 3149, 60527, 21840, 92764, 197060, 261076, 71133, 120055, 3456, 77232,
    80319, 180425, 263774, 71949, 23322, 23358, 234950, 230273, 83593, 313494, 169084, 193476,
    40752, 87334, 243923, 138723, 77325, 73119, 64253, 105586, 56126, 319125, 264425, 130828,
    50599, 129769, 273236, 90748, 45101, 244717, 45340, 107172]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 79152, 166037, 8162, 141159, 207109, 219, 25349, 51568, 20189, 206544, 171806, 141180,
    39491, 8360, 31731, 20805, 223589, 60375, 47354, 8220, 8233, 8386, 102597, 35631, 93049,
    46214, 221567, 20467, 82746, 8400, 222165, 245972, 59993, 28676, 50911, 116778, 38871, 21545,
    206496, 72522, 246222, 21848, 154906, 116837, 268748, 261076, 23069, 2412, 104723, 131619,
    63133, 94698, 158364, 107656, 27873, 109458, 214398, 81057, 289056, 147627, 62625, 83803,
    97907, 269463, 223242, 302021, 319127, 197373, 229922, 321295, 182816]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [166037, 51561, 20189, 207109, 25778, 20170, 25349, 217494, 141180, 39227, 222360, 50911, 52460,
    92331, 8360, 39199, 39495, 39256, 236930, 28487, 31731, 116778, 109993, 269134, 76790, 8233,
    95480, 79667, 190984, 223589, 190556, 198632, 47354, 28774, 257663, 2093, 38948, 83803, 8220,
    8386, 35631, 76108, 102824, 102833, 46214, 206496, 110109, 147517, 222431, 189233, 63376,
    62625, 291871, 20467, 8400, 59993, 93390, 25939, 110369, 38871, 212525, 1598, 96219, 71764,
    21848, 10349, 158149, 116837, 92764, 197060, 23069, 2412, 131587, 72011, 61600, 23358, 175441,
    131619, 62206, 188473, 158364, 166235, 189839, 167239, 124418, 27873, 109458, 97359, 40752,
    87334, 199285, 79445, 116668, 36028, 97421, 72962, 314010, 125605, 133360, 319125, 277513,
    15931, 195118, 17251, 307331, 74134, 115114, 312068, 255882, 90748, 320387, 282396, 309785,
    324437, 316352, 45340]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [79156, 25243, 81894, 51561, 166037, 20189, 173472, 115777, 49457, 51576, 93269, 130960, 20357,
    171806, 206544, 59130, 123612, 20805, 198426, 39199, 8360, 91199, 21327, 95480, 8521, 8749,
    8216, 118938, 38809, 70597, 110028, 59092, 50911, 52881, 102832, 21545, 46214, 120055, 181742,
    63133, 72962, 79667, 116778, 198632, 102597, 1278, 70768, 71218, 84869, 110565, 154906,
    261076, 54417, 151559, 71451, 11862, 230273, 83593, 313494, 107656, 93749, 33869, 97359,
    199285, 243923, 289056, 64253, 105586, 97907, 225564, 139509, 42794, 319127, 318619, 299423,
    197373, 319167, 251142, 129769, 101329, 298820, 202898]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 49433, 27256, 79156, 207109, 92289, 8103, 166037, 59003, 8162, 20189, 32226, 51576, 32262,
    115821, 206544, 219, 115880, 212487, 25349, 8220, 51807, 109821, 31731, 39491, 143484, 218099,
    59142, 120420, 306324, 31759, 20805, 223589, 118565, 207908, 25516, 8565, 39233, 245084,
    51663, 20775, 28487, 240412, 102650, 32394, 198632, 102599, 35631, 137136, 31919, 52717, 1162,
    100427, 145448, 59751, 46214, 47338, 27689, 218201, 1180, 9172, 25749, 21307, 951, 28901,
    51460, 28500, 25412, 50911, 116778, 70670, 224114, 25952, 234910, 52746, 212515, 271065,
    45989, 196343, 136590, 21809, 83496, 54417, 213121, 2412, 51169, 92344, 59993, 1278, 93049,
    102669, 92487, 39797, 25974, 95969, 206510, 21031, 143107, 72522, 223403, 242096, 77946,
    52949, 21848, 154906, 116837, 77232, 146128, 111376, 141532, 116985, 93749, 111592, 146393,
    4300, 147165, 199317, 4304, 156494, 110283, 245972, 33188, 1389, 70892, 47220, 27672, 1325,
    1450, 52731, 76136, 91474, 283228, 241243, 939, 156656, 80279, 207974, 138377, 102716, 91406,
    208115, 82477, 4788, 60911, 86809, 190588, 47758, 123894, 207422, 119150, 122581, 219471,
    22559, 104723, 131619, 169326, 54785, 277936, 131655, 2632, 86522, 23477, 206131, 53985,
    41753, 27873, 102439, 26803, 79419, 103420, 55418, 13345, 81057, 81084, 63471, 289056, 147627,
    229464, 111171, 253748, 265597, 158713, 169436, 175736, 104205, 166133, 96706, 124976, 219698,
    191529, 175892, 97907, 103605, 249643, 154221, 152982, 233067, 284867, 170295, 66446, 295785,
    194912, 319125, 137891, 141970, 176767, 192124, 66744, 276447, 258120, 66849, 311061, 309323,
    235616, 304271, 73664, 271614, 170743, 229922, 161073, 95016, 167619, 57327, 258971, 187528,
    233977, 16998, 264615, 211617, 17140, 205721]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [39, 8253, 81894, 168012, 69922, 171806, 8233, 32249, 198457, 118938, 52930, 51674, 59231,
    47348, 81948, 71195, 60003, 9229, 27405, 261076, 46060, 207406, 107656, 155038, 278108,
    208308, 98428, 274908, 317813, 263422]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [81894, 38696, 35168, 168012, 171806, 193428, 118938, 25489, 20366, 969, 51674, 59231, 35655,
    47348, 141463, 75391, 76711, 8360, 81948, 71195, 9229, 157556, 39744, 116335, 118226, 109993,
    76024, 96053, 28761, 145344, 130384, 128981, 25892, 261076, 30097, 46060, 213671, 117093,
    107656, 155038, 290749, 51220, 35273, 22718, 208308, 4329, 128385, 166125, 103591, 5489, 5542,
    166293, 303698, 191869, 187028, 155705, 279155, 243129, 155869, 142083, 294551, 212403, 7721]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [8253, 84750, 168012, 8233, 39202, 109802, 110369, 52930, 59231, 20366, 245622, 109993, 25489,
    8386, 81948, 118226, 47348, 141463, 8400, 71195, 9229, 39553, 76024, 96053, 145344, 32906,
    154653, 61277, 123445, 46060, 172516, 12107, 285326, 290749, 22718, 208308, 105405, 103591,
    305270, 98428, 155448, 166299, 303698, 155668, 187235, 317813, 7721]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [8253, 81894, 38696, 35168, 32249, 171806, 121708, 198457, 118938, 47348, 51674, 25489, 8521,
    45807, 27733, 30097, 75391, 81948, 70407, 25918, 60003, 39744, 27405, 21532, 118226, 96053,
    145344, 283138, 120032, 21065, 70597, 25892, 1838, 213671, 207406, 29572, 107656, 155038,
    33869, 180476, 4329, 166125, 103591, 155705, 317813, 319167, 16813, 155869, 245002, 212403,
    226992]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [39, 84750, 8101, 207109, 92289, 69967, 8162, 20189, 69922, 32659, 8253, 59003, 25778, 39199,
    25349, 168012, 266585, 8233, 8220, 51576, 27461, 109821, 207908, 20366, 20523, 8360, 8386,
    39491, 222360, 109913, 48010, 31731, 20704, 218099, 51663, 39233, 223589, 118567, 109993,
    141180, 25412, 36357, 76790, 28487, 20467, 51769, 185060, 52930, 145448, 123818, 71195, 50921,
    95864, 116778, 52460, 92344, 59523, 198632, 35631, 102728, 110369, 1325, 230398, 80538, 32906,
    21031, 51460, 131311, 172023, 59993, 28676, 25939, 47338, 93049, 39553, 9172, 212525, 25974,
    221567, 236930, 110109, 235542, 181506, 52949, 10341, 213135, 147517, 154111, 141532, 111592,
    146393, 8400, 52796, 60109, 1389, 76108, 224114, 27689, 92716, 91474, 206496, 60727, 21589,
    154094, 204470, 116837, 190588, 214080, 257581, 77251, 2412, 181742, 96129, 111259, 29629,
    33754, 222431, 61600, 230881, 23358, 172448, 34239, 189839, 167239, 163683, 102439, 146353,
    208193, 87026, 278153, 50081, 4227, 213712, 147165, 199317, 4304, 72962, 62625, 83803, 81131,
    224139, 9229, 52717, 33978, 38871, 25749, 46214, 84772, 71764, 81991, 41195, 86809, 50190,
    116818, 124070, 151956, 219339, 268744, 252727, 123894, 207406, 207422, 151526, 185119,
    128282, 23326, 72011, 175441, 22559, 116985, 163596, 54750, 131619, 34154, 54785, 131655,
    62206, 188473, 2632, 3778, 234977, 94698, 30450, 111546, 285312, 23471, 23479, 167320, 97268,
    124418, 12278, 27873, 117234, 62337, 2785, 81013, 109458, 97359, 232574, 180476, 72144, 36028,
    236164, 206591, 22014, 12483, 125063, 191531, 327305, 235957, 97907, 105614, 47839, 98428,
    314010, 56126, 315828, 194912, 319125, 226278, 295740, 277513, 15931, 195118, 317813, 255039,
    161016, 197373, 229922, 289474, 187528, 161629, 44223, 190221, 220825, 287300, 211617, 7785,
    210180, 295471, 307331, 74134, 175093, 298261, 318713, 210605, 268980, 68947, 268996, 319082,
    178406, 324437, 180067, 243740, 311297, 302517, 245351, 49368, 267873, 45340]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [198457, 51561, 32249, 32211, 166037, 444, 35553, 95128, 79298, 206544, 109802, 39227, 82206,
    59143, 546, 217118, 38948, 104442, 51807, 79601, 80238, 85621, 269134, 180263, 9307, 9327,
    145532, 102824, 52746, 102833, 60527, 144603, 40571, 131457, 261594, 96405, 189233, 95365,
    29367, 158364, 166235, 55326, 204874, 87334, 242182, 116668, 97788, 175892, 125605, 139790,
    164529, 306927, 140000, 136485, 273061, 17251, 90321, 213812, 127417, 18575, 202681, 90748,
    320387]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 27256, 206544, 32262, 166039, 192655, 35553, 109802, 219, 212487, 59231, 20805, 217118,
    245084, 245622, 102599, 38948, 51803, 120420, 20775, 76024, 59142, 46060, 96639, 39202,
    245972, 33188, 102669, 25952, 1180, 100427, 52746, 85621, 241243, 196343, 60527, 145701,
    21809, 180263, 21848, 156897, 111376, 29694, 104723, 29367, 204874, 103420, 22718, 63471,
    289056, 175892, 125605, 233298, 164529, 66446, 271614, 281352]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [51561, 32251, 166039, 189159, 35553, 115801, 136951, 192655, 109802, 219, 32262, 79298, 59231,
    224024, 120420, 39227, 181814, 168808, 51612, 163162, 217118, 192729, 52890, 76024, 103112,
    51803, 51677, 39202, 245084, 245972, 77368, 80238, 1180, 85621, 269134, 208036, 222402,
    152222, 261594, 204874, 103420, 82206, 76080, 102824, 100427, 52627, 102833, 123116, 120446,
    84902, 60527, 145701, 180263, 131457, 214410, 96405, 277936, 95365, 111512, 166235, 235068,
    147050, 53974, 48666, 55326, 87334, 4106, 163959, 125605, 139790, 164529, 254761, 136485,
    316955, 305089, 17251, 90748, 296455, 230171]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 206544, 198457, 32249, 32262, 166037, 444, 141159, 20805, 546, 219, 81948, 38948, 120420,
    245084, 51807, 240412, 59143, 20775, 102599, 111376, 245972, 27405, 25952, 1180, 59751, 52746,
    241243, 196343, 130384, 145701, 21809, 21848, 154906, 124285, 104723, 29367, 103420, 214398,
    81057, 289056, 223105, 175892, 233298, 137891, 327509, 271614, 281352, 161073, 16998, 177495]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8, 81894, 79156, 198457, 8162, 20189, 69922, 32249, 8101, 32226, 166037, 25349, 115821, 8253,
    51576, 49457, 206544, 219, 31731, 28489, 20805, 207908, 25567, 120420, 121708, 51807, 59143,
    198539, 28500, 25918, 39491, 8216, 240412, 95128, 8521, 171806, 143474, 118565, 25719, 306324,
    48406, 21065, 51460, 85501, 118938, 51674, 25412, 546, 60003, 52644, 85359, 25749, 38809,
    145344, 75932, 136590, 70597, 32394, 47354, 46214, 21307, 198632, 31919, 212515, 80538, 28901,
    213121, 27405, 102597, 47338, 59751, 26358, 27724, 95969, 103097, 241243, 130388, 80279,
    142523, 197555, 151924, 83496, 146810, 77232, 122416, 214194, 29021, 266645, 29572, 155221,
    81948, 70407, 33188, 116778, 70670, 25952, 234910, 39797, 196343, 258766, 143107, 137193,
    274042, 242100, 29187, 154906, 53434, 190588, 261076, 54417, 10133, 223056, 129841, 146128,
    2412, 94551, 189901, 112185, 155038, 93749, 33869, 214398, 4155, 147165, 62625, 295607,
    121791, 253748, 47691, 166125, 145858, 124976, 145883, 12698, 199735, 100715, 245972, 52792,
    80238, 1278, 93049, 1325, 76136, 92487, 258725, 271202, 72522, 157723, 154868, 10885, 110565,
    21848, 25892, 268748, 286548, 22347, 266401, 50980, 207406, 2425, 136774, 96951, 212603,
    219471, 104723, 83593, 63133, 138610, 53781, 172516, 62206, 2632, 86522, 107656, 13254, 72806,
    186048, 206131, 53987, 41753, 102439, 26803, 103420, 109458, 111643, 78151, 180476, 179318,
    62502, 143660, 81057, 289056, 232498, 4329, 265597, 82331, 27628, 104885, 96725, 112604,
    33964, 175860, 191529, 175892, 97907, 269463, 282622, 268276, 258927, 139547, 209082, 81374,
    98528, 98635, 152982, 326005, 284867, 182558, 274056, 253293, 203754, 269771, 228544, 319127,
    130067, 141970, 325956, 192124, 296267, 299423, 311061, 304257, 126217, 166369, 201424,
    197373, 161073, 319167, 167619, 16813, 283890, 233977, 16998, 319184, 24650, 44430, 17222,
    129769, 78771, 266003, 46672, 283357, 228745, 17620]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [92289, 141159, 92702, 74687, 39205, 108564, 223964, 39233, 120309, 20357, 444, 59130, 168693,
    60375, 84839, 52666, 109821, 45751, 50921, 151789, 51661, 91164, 59863, 145429, 248594, 51153,
    51876, 92344, 21359, 224114, 52930, 84869, 82247, 28614, 20881, 48081, 120055, 54517, 272388,
    37567, 111592, 82746, 8565, 8749, 77368, 9325, 70768, 21532, 52881, 102832, 38871, 194188,
    128978, 71279, 53531, 11171, 122549, 41649, 128432, 83708, 129396, 4304, 242217, 169410,
    128385, 169454, 152603, 254394, 191862, 144861, 56636, 148626, 187160, 262276, 317813, 89288,
    211617, 7702, 167705, 267533, 243316, 279895, 263571]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [207109, 27256, 38696, 92289, 35168, 92702, 102650, 39233, 120309, 168693, 96053, 271065, 939,
    60418, 154619, 123919, 51663, 92344, 45751, 20775, 1450, 25974, 48081, 283138, 181835, 223403,
    116837, 27794, 75391, 81084, 109821, 8565, 8749, 1379, 22148, 21532, 100419, 9172, 91474, 951,
    207974, 70612, 208115, 4788, 86809, 1838, 71425, 213671, 277936, 41649, 246101, 37567, 55418,
    129396, 4304, 147627, 169410, 128385, 175736, 249643, 284888, 250660, 187528, 89524, 245002,
    212403, 211617, 17140, 205721, 167705, 279895]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [39, 207109, 27256, 92289, 59003, 39233, 223589, 51663, 20775, 60375, 224114, 8360, 92344, 444,
    59993, 52930, 25974, 111592, 39205, 109821, 1379, 1450, 100419, 9172, 208115, 223403, 246222,
    86809, 116837, 27794, 23069, 122581, 80888, 277936, 27873, 55418, 81084, 4304, 147627, 242219,
    145093, 240507, 176767, 56638, 66744, 220442, 148626, 317813, 182816, 187528, 89524, 211617,
    17140, 7785]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27256, 38696, 8146, 35168, 70168, 223964, 108564, 120309, 92702, 20357, 444, 168693, 45753,
    151789, 1658, 271065, 939, 75961, 91164, 181835, 248594, 51661, 8565, 20771, 21359, 52930,
    84869, 1450, 28614, 48081, 50070, 120055, 54517, 272388, 81084, 39205, 82746, 8749, 224153,
    1040, 21532, 52881, 45936, 21293, 1494, 120032, 128978, 86809, 27794, 1838, 71425, 174926,
    80308, 122549, 141566, 41649, 37567, 4304, 242217, 168520, 169410, 235587, 41508, 88381,
    172978, 187160, 250660, 262276, 17140, 267533, 134660, 202076, 263571]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [39, 25296, 207109, 84750, 32211, 32249, 51561, 69967, 85093, 98, 36322, 45690, 75814, 231873,
    8253, 238, 8220, 129777, 51803, 82206, 51682, 8233, 69995, 144398, 109821, 20467, 27446,
    27461, 206321, 122, 525, 102571, 237444, 32437, 79298, 49544, 231900, 33267, 82793, 20523,
    39227, 95877, 39495, 219218, 247940, 229192, 118567, 223585, 294988, 129133, 109913, 198614,
    59523, 48010, 31771, 71195, 224131, 77368, 168769, 145626, 9327, 52796, 36561, 25952, 52930,
    29412, 93390, 91490, 1598, 253920, 52314, 145532, 75997, 52644, 102833, 79691, 221567, 92529,
    35631, 50921, 59738, 21545, 25974, 85590, 102676, 59894, 228246, 60254, 80244, 185060, 25939,
    70903, 253530, 154604, 81926, 189020, 35679, 163268, 31807, 59714, 204616, 27724, 93000,
    39823, 269134, 84772, 70585, 20914, 257663, 79372, 39523, 138162, 235542, 194218, 224153,
    228227, 102824, 206496, 203402, 229253, 47338, 166084, 49978, 1325, 39553, 110101, 21148,
    39548, 53128, 59585, 52616, 138896, 60926, 151919, 29512, 205023, 208036, 245106, 196409,
    214273, 60727, 249277, 10295, 93024, 60828, 173497, 155124, 144089, 191189, 232084, 92516,
    22248, 104563, 116818, 276056, 151941, 265544, 92764, 197060, 253982, 111259, 10161, 111282,
    172312, 166714, 61552, 224388, 112067, 239383, 86302, 184173, 128282, 36892, 122530, 86326,
    222431, 189233, 13172, 112213, 97110, 138705, 2914, 169499, 96881, 141705, 22197, 96219,
    269246, 91406, 151377, 100454, 74891, 22211, 137135, 108831, 83128, 109425, 21589, 138278,
    151956, 175274, 76233, 131241, 155204, 83533, 61029, 77990, 50001, 304943, 37200, 206762,
    2302, 257581, 110513, 119110, 151526, 185119, 244457, 71885, 152095, 285100, 266645, 198109,
    2456, 228384, 252499, 198833, 10145, 11265, 40544, 191247, 230477, 30252, 23322, 166726,
    72011, 94680, 23358, 157950, 231495, 91586, 62098, 111412, 34134, 96405, 34154, 172484,
    232208, 184185, 240935, 189260, 116578, 78037, 63805, 166235, 105190, 97331, 41771, 278153,
    50081, 34322, 116668, 4227, 4248, 280438, 22014, 143660, 117315, 97421, 62625, 116711, 62885,
    54114, 12818, 286279, 73035, 197247, 41541, 22917, 56036, 169152, 3032, 240202, 83416, 242100,
    230365, 204153, 156881, 80863, 237045, 48736, 135953, 71133, 239421, 61406, 3456, 142896,
    54488, 207406, 40543, 40191, 182256, 232044, 29270, 47369, 228899, 83565, 218227, 34095,
    219718, 96974, 175441, 11995, 142553, 32045, 95365, 117138, 297997, 111512, 75533, 237616,
    55021, 86531, 124724, 184030, 76290, 105120, 317463, 111034, 206429, 41394, 23490, 191289,
    40716, 2785, 208193, 80763, 87334, 50269, 72198, 146393, 26905, 83235, 13463, 199126, 197119,
    236186, 278108, 191423, 205112, 81112, 237770, 111994, 72341, 169146, 101043, 62957, 199389,
    208246, 37816, 146663, 116746, 83944, 4699, 116752, 91262, 122319, 36877, 253487, 296895,
    112148, 129426, 29755, 37438, 163693, 147095, 257182, 168497, 55418, 4136, 111079, 225037,
    131958, 235001, 81088, 94745, 261692, 229642, 97765, 64088, 257034, 286410, 214636, 327305,
    214670, 269420, 235957, 237924, 97958, 259091, 174967, 242338, 14302, 287142, 164201, 87773,
    310678, 33372, 252572, 299915, 322989, 64666, 254239, 159355, 283577, 291933, 5389, 310913,
    132573, 259116, 327626, 263978, 292715, 250120, 164280, 314231, 152880, 5619, 84161, 98475,
    300510, 323007, 303881, 144230, 84207, 42328, 102235, 42342, 256472, 268623, 176503, 102250,
    106464, 106482, 98893, 65989, 189355, 217598, 66059, 244943]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [211435, 268894, 315828, 283287, 244134, 216609, 66340, 326156, 262050, 303926, 308728, 245258,
    281899, 298066, 267129, 319218, 262142, 140034, 278397, 226229, 298510, 248432, 267184,
    280809, 240507, 316166, 319125, 176741, 56546, 81515, 300777, 229845, 254700, 6545, 241752,
    177010, 193296, 295740, 201124, 294614, 254743, 192243, 212719, 313398, 254893, 254905,
    294633, 126147, 279211, 165590, 155760, 267263, 126384, 250889, 7016, 302095, 266131, 28137,
    160853, 267342, 113617, 181623, 283810, 302896, 56896, 126496, 317813, 287430, 182692, 136465,
    123293, 136485, 230796, 31260, 183892, 318292, 241122, 277023, 181329, 123508, 80339, 244242,
    44360, 7748, 7785, 195716, 210164, 327643, 114653, 296355, 90188, 142114, 267585, 295675,
    271849, 68484, 255710, 276225, 157369, 78831, 90259, 320377, 17832, 260409, 296379, 316028,
    327663, 245307, 94082, 90407, 327669, 178115, 231705, 192411, 128837, 167134, 213426, 294952,
    178228, 106903, 313462, 94106, 50716, 90748, 320387, 101394, 184297, 197186, 290088, 306748,
    321724, 19061, 234548, 291284, 107056, 316352, 234580, 239228, 45340, 301519, 153896, 292538,
    99984, 58690, 285197, 298866, 19875, 178788, 47019, 120248, 183510, 196314, 228124]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [35100, 27246, 28276, 25469, 35162, 115801, 20170, 69949, 92289, 35866, 184033, 35553, 27321,
    91145, 51612, 51621, 230852, 35139, 92331, 51661, 51857, 20704, 45767, 109872, 25928, 204295,
    118607, 118528, 79667, 50758, 218171, 74700, 31896, 82269, 444, 277985, 231919, 52054, 150922,
    59310, 25616, 80512, 21017, 181869, 266578, 25378, 8400, 104442, 9307, 110369, 35936, 1191,
    145565, 218646, 219265, 118196, 119832, 183634, 218206, 151202, 21507, 21367, 76108, 109995,
    33201, 163250, 81989, 232077, 31713, 70674, 39902, 59704, 9007, 189037, 239365, 230819,
    241332, 59791, 71777, 2000, 131380, 151257, 143786, 60884, 155137, 228323, 146907, 86240,
    29612, 219554, 415, 25448, 9536, 47410, 22950, 192705, 39606, 168068, 136751, 151368, 1904,
    61893, 308521, 85695, 60548, 311365, 96084, 4808, 242001, 246070, 145828, 135330, 199181,
    189915, 21947, 54578, 47474, 213141, 185177, 245455, 11431, 216438, 29873, 131910, 103433,
    29891, 151677, 83331, 142576, 22074, 96873, 73058, 41795, 62980, 37167, 214243, 1516, 21668,
    52582, 33238, 102669, 47628, 145423, 107497, 91200, 35285, 72509, 72550, 188298, 71841,
    281570, 11171, 163376, 116465, 166673, 204684, 60624, 45888, 157676, 205955, 53710, 13080,
    96997, 97060, 230282, 63133, 53777, 199584, 229286, 54964, 185902, 13244, 41742, 158364,
    138658, 147035, 3965, 175339, 63311, 151603, 111592, 204874, 87295, 87323, 191384, 12350,
    151630, 129023, 249819, 11475, 111695, 137962, 21613, 4329, 41113, 87139, 4600, 91752, 71640,
    208629, 120849, 216450, 64253, 305270, 64302, 64379, 245163, 293065, 200266, 152788, 98286,
    200349, 132649, 318151, 108197, 302235, 15156, 321332, 319149, 15261, 281350, 233776, 183858,
    183910, 312980, 270067, 95447, 81600, 288747, 195711, 17261, 17264, 189635, 260361, 17718,
    268955, 280236, 117873, 270542, 138114, 103911, 31459, 289731, 268996, 296011, 313679, 290234,
    78880, 99608, 115569, 135205, 271764, 241669, 91101]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [25244, 203132, 8154, 94356, 27372, 26040, 51824, 74785, 168022, 95128, 217489, 673, 74717,
    116809, 77122, 231949, 38739, 35197, 25816, 84787, 199146, 28489, 8433, 288315, 245991, 70689,
    70946, 240186, 76974, 188965, 94207, 217233, 155278, 294568, 145008, 184385, 100210, 49961,
    47213, 1012, 1144, 71081, 203492, 27733, 36494, 9402, 95908, 71242, 168454, 85702, 91269,
    96336, 23069, 55900, 80900, 97101, 3606, 100885, 240439, 77297, 5066, 54187, 228352, 214688,
    272473, 312200, 172880, 133163, 167817, 259210, 268208, 180220, 323424]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [204287, 20097, 25244, 8101, 32659, 36357, 59361, 28487, 288319, 151135, 27674, 141180, 95128,
    91180, 9229, 145406, 240186, 180476, 184385, 75913, 192731, 70946, 52635, 59616, 71242, 86809,
    23069, 40131, 26614, 258779, 131457, 294568, 80900, 97091, 214323, 46146, 199285, 79292,
    242065, 191396, 289093, 125101, 214688, 282576, 155404, 318865, 257604, 173137, 211698,
    167754, 298979, 321703, 18790, 103996]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [20097, 25244, 203132, 8101, 94356, 168022, 20386, 74785, 36357, 673, 82945, 231949, 38739,
    52266, 47251, 311383, 28487, 74719, 91180, 288319, 145406, 70946, 84787, 188965, 10042, 71242,
    76183, 40131, 131457, 294568, 75913, 8433, 49961, 192731, 1144, 92448, 1162, 52635, 59616,
    31935, 181886, 204112, 168454, 92751, 91269, 23069, 260720, 258779, 172416, 80900, 214323,
    100885, 41361, 240439, 46146, 191396, 5066, 55532, 129461, 101058, 289093, 191515, 289117,
    319789, 214688, 282576, 155404, 5903, 46739, 78844, 268208]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [8101, 27311, 168022, 207927, 184385, 51824, 26040, 74785, 36357, 95128, 217489, 74594, 673,
    151135, 156831, 100610, 75913, 74719, 21421, 116809, 28489, 25816, 20881, 10031, 199146,
    51749, 91180, 70176, 245991, 27674, 144191, 70689, 240186, 76974, 145429, 188965, 94207,
    217233, 240439, 180476, 145008, 100210, 8433, 49961, 94505, 118220, 145636, 1144, 223828,
    21167, 27733, 9402, 181592, 60499, 157723, 60663, 172416, 80900, 97101, 100885, 105140,
    179128, 77297, 5066, 62902, 129461, 63987, 289093, 237854, 289117, 272473, 327500, 318865,
    143280, 5903, 133163, 284082, 270510, 167754, 18792, 202681, 180220, 323424]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [204287, 228150, 92289, 20097, 8101, 71, 35162, 115801, 20170, 59003, 91145, 32659, 109802,
    136951, 35553, 224024, 51677, 79181, 74700, 51612, 51441, 75913, 217494, 20704, 75891, 141180,
    123738, 95852, 168658, 120013, 218171, 92331, 207908, 156683, 28487, 277999, 59365, 36357,
    212525, 8360, 8400, 39233, 120446, 51663, 49933, 143019, 231952, 123116, 240186, 236930,
    247955, 21421, 165436, 47410, 110200, 91180, 85275, 79212, 76108, 75047, 107497, 25749, 80512,
    163250, 84902, 241871, 181506, 131311, 172023, 76080, 21339, 9229, 70674, 102669, 109993,
    145406, 52485, 59616, 230697, 157614, 123818, 32906, 38935, 81991, 291305, 180263, 100513,
    166545, 100669, 180476, 50280, 25412, 192729, 1516, 121689, 198632, 27674, 1162, 27704,
    154813, 218532, 151368, 77412, 1977, 243979, 4808, 118982, 221705, 158149, 141363, 284786,
    244815, 230993, 96118, 102798, 131457, 94565, 71997, 141403, 251914, 213141, 131619, 191331,
    185177, 105025, 80900, 316868, 13287, 63815, 23471, 23525, 249194, 87295, 280389, 229435,
    224823, 211286, 236164, 232165, 111188, 59993, 82915, 145609, 110369, 218206, 91330, 21167,
    52320, 131806, 60527, 146727, 141486, 72550, 96102, 146066, 3424, 23069, 213135, 110771,
    30166, 46074, 10622, 246240, 131587, 157676, 199476, 83576, 208183, 61600, 85990, 163371,
    93487, 229286, 3778, 94698, 158364, 124109, 93669, 285312, 224751, 235068, 147050, 48946,
    167239, 97268, 48666, 204702, 111592, 33889, 232455, 204874, 4022, 175509, 40725, 4106,
    199285, 12422, 78213, 163959, 217725, 4995, 295221, 83803, 33922, 229464, 108022, 289093,
    105536, 298679, 125101, 155404, 289181, 235776, 193545, 235191, 302681, 132649, 318865,
    225575, 209036, 220010, 314010, 321010, 125605, 139790, 164529, 73531, 303080, 211448, 226031,
    272673, 302021, 267100, 164619, 194912, 228548, 259801, 274881, 15931, 195118, 193089, 50493,
    160999, 229922, 89096, 288747, 177590, 308333, 234081, 17251, 157263, 58184, 195949, 307331,
    74134, 268980, 313665, 270862, 121606, 128896]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [35100, 230852, 25469, 69949, 8190, 184033, 95128, 27311, 51857, 104442, 35139, 25448, 230368,
    109872, 142168, 204295, 118607, 31896, 288319, 31727, 96628, 21664, 232077, 71218, 9007,
    76024, 168068, 230819, 241332, 136751, 236577, 22453, 204684, 47474, 96997, 97060, 48879,
    131910, 191384, 47801, 249819, 98286, 5439, 282620, 299302, 108197, 126949, 17264, 321681,
    284955, 285978]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [20221, 69939, 184047, 192655, 25349, 20189, 39199, 189159, 25778, 35139, 8190, 217466, 35655,
    168012, 109872, 32323, 217118, 110236, 51576, 109938, 181814, 1389, 1180, 27730, 216252,
    266585, 204291, 184394, 142168, 21664, 118220, 52582, 75057, 76024, 168134, 85714, 135866,
    86198, 191248, 109458, 191384, 32310, 28676, 100427, 223829, 145448, 203372, 52627, 230398,
    76790, 116837, 252727, 236577, 154111, 22559, 29852, 30450, 144686, 29379, 167320, 124418,
    194094, 117234, 248838, 143586, 191396, 131969, 100961, 268789, 191531, 321507, 214897,
    229667, 299375, 276888, 252253, 178406, 324437, 311297]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [35100, 25244, 230852, 8190, 184047, 189159, 25349, 25778, 35139, 20591, 35655, 51857, 142168,
    8686, 181814, 31727, 230368, 204291, 109872, 288319, 1180, 118606, 91240, 111383, 184394,
    21664, 9536, 93049, 75057, 71218, 76024, 52627, 168068, 230819, 136751, 252727, 236577, 22453,
    154111, 204684, 40213, 55846, 97060, 12055, 48879, 109458, 191384, 117302, 249819, 96628,
    282620, 299302, 17264, 103958, 285978, 324437, 311297]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [25469, 20221, 69949, 20139, 184033, 95128, 25349, 444, 217466, 230852, 25778, 32323, 32310,
    118607, 104442, 181814, 230368, 546, 204295, 85125, 52582, 75057, 168134, 154111, 94503,
    60003, 1416, 71218, 223829, 203372, 85714, 116837, 26515, 252727, 151539, 53694, 29704, 48879,
    2632, 29379, 194094, 248838, 109458, 152405, 131969, 100961, 319345, 191531, 214897, 306925,
    140000, 122743, 144861, 276888, 113243, 275797, 245064, 17264, 213812, 127415, 178406, 324437,
    311297]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [35100, 217021, 25244, 28272, 20097, 8101, 92303, 184033, 32659, 35162, 115801, 35866, 51612,
    8190, 27321, 230852, 35139, 203212, 20591, 35553, 74700, 204295, 75913, 92331, 218171, 156683,
    150920, 118606, 109872, 25616, 51857, 79239, 277985, 59361, 20704, 184936, 8433, 142168,
    36357, 28487, 288319, 51663, 31896, 20386, 183634, 76108, 31727, 75047, 252452, 145609, 21367,
    218206, 9007, 52627, 123116, 91474, 70674, 110369, 76024, 59616, 154813, 46221, 31935, 33201,
    80512, 21507, 8400, 118528, 27674, 47410, 52471, 22950, 109995, 71218, 39606, 168068, 218646,
    173697, 231949, 136751, 61893, 4808, 81989, 29612, 22453, 268549, 91180, 9229, 93049, 33238,
    102669, 145406, 192705, 145423, 218534, 239365, 241871, 60884, 96084, 145828, 281570, 40131,
    189915, 10642, 166545, 204684, 47474, 131457, 100669, 185177, 96424, 105025, 80900, 29873,
    180476, 217725, 96628, 50280, 37798, 192729, 74808, 151040, 21668, 138211, 9536, 224124, 1162,
    141235, 47628, 107497, 70946, 181886, 110040, 230819, 38739, 33668, 59791, 71734, 151368,
    131806, 96102, 61341, 94520, 229094, 23069, 271449, 260720, 36855, 258779, 96997, 294568,
    163596, 118747, 97060, 214323, 12055, 93487, 158364, 138658, 147035, 224737, 3965, 175333,
    46146, 2773, 87295, 191363, 87323, 191384, 199285, 184198, 163959, 249819, 242065, 111687,
    191396, 5030, 295221, 83803, 142576, 41113, 55532, 83881, 152625, 232541, 231352, 62970,
    62980, 63706, 132143, 289093, 319789, 214688, 194119, 101843, 155404, 98286, 200349, 299302,
    303871, 108197, 314010, 291724, 302235, 288747, 168321, 17261, 17264, 46739, 268955, 286979,
    17865, 270542, 202343, 98940, 167717, 103958, 268980, 262957, 313665, 290234, 321703, 284955,
    103996, 99608, 234655, 115569, 135207, 91060, 213331, 268724]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [91145, 203132, 27246, 94356, 69949, 52054, 25928, 25469, 25378, 151200, 266578, 115829, 82269,
    999, 52881, 60741, 76183, 415, 25448, 50758, 9307, 1144, 9962, 59764, 232073, 82945, 219265,
    118196, 10042, 95908, 181869, 168454, 2000, 72550, 92751, 60624, 63133, 13244, 216438, 111592,
    103433, 96873, 101058, 191515, 254116, 293065, 98313, 318865, 318151, 251263, 178781]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [91145, 228150, 224024, 79181, 184394, 25778, 25749, 240186, 217494, 35655, 8686, 212525,
    123738, 115829, 25448, 9962, 151200, 157823, 25412, 59993, 247955, 82945, 1180, 52485, 118196,
    181673, 181506, 91240, 26217, 36897, 55846, 163856, 199584, 109539, 97270, 46377, 190633,
    93885, 318865, 89096, 44430, 251263, 7884, 187914, 235939, 204080, 163067]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [203132, 27246, 94356, 224024, 52054, 70336, 25378, 115829, 217494, 145005, 266578, 59231,
    35655, 151200, 76183, 157823, 141180, 70271, 25448, 59993, 247955, 9962, 59764, 48496, 60119,
    82945, 1180, 212525, 9393, 236061, 118196, 241332, 1904, 60741, 92751, 91240, 60624, 172368,
    55846, 11389, 63133, 163856, 2513, 13244, 216438, 46377, 96873, 129461, 252559, 261707,
    191515, 93885, 274283, 280589, 98313, 182661, 271230, 251263, 270505, 187914, 235937, 234288,
    178781]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [204287, 91145, 27246, 224024, 20170, 52054, 79181, 69949, 25469, 25378, 240186, 266578, 35655,
    151200, 25448, 59993, 9307, 247955, 232073, 1904, 72550, 91240, 54840, 163856, 13244, 216438,
    200102, 318865, 89096, 262728]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [204287, 20139, 228150, 92289, 71, 25469, 8101, 20170, 69949, 91145, 59003, 32659, 95128,
    118607, 51441, 75913, 444, 20427, 51769, 204295, 20704, 118146, 75891, 49933, 8400, 207908,
    168658, 120013, 93300, 25448, 277985, 70295, 39233, 36357, 546, 104442, 79601, 190984, 35936,
    20881, 184385, 85230, 118220, 163250, 60346, 91180, 31896, 85125, 21367, 156831, 80440,
    145429, 241332, 1416, 232077, 33978, 240186, 129313, 130384, 136751, 131311, 172023, 79667,
    198709, 27674, 74853, 110369, 91330, 107497, 21421, 100610, 154818, 26515, 10403, 122524,
    29612, 172040, 145406, 71218, 52320, 151368, 60527, 71777, 85714, 36841, 244815, 228323,
    22453, 199476, 224476, 54689, 100669, 199796, 138916, 80888, 80900, 245455, 237725, 199304,
    168185, 9307, 60003, 77808, 94476, 168068, 28774, 157723, 4834, 120670, 141363, 60606, 147481,
    231326, 145828, 94537, 54463, 213135, 199181, 189915, 61533, 11260, 39003, 129925, 214309,
    208183, 61600, 13080, 163371, 100824, 11431, 36985, 48879, 234977, 158364, 93669, 100929,
    189823, 216438, 117215, 53987, 55182, 103328, 204702, 12266, 175339, 212166, 36170, 111592,
    40725, 191363, 248838, 280389, 180476, 72144, 129023, 79292, 206591, 193491, 295221, 103478,
    289093, 237854, 327161, 223133, 125101, 272473, 5462, 318865, 318166, 108197, 286609, 141862,
    125605, 189362, 139790, 88279, 272673, 139871, 231767, 15568, 248963, 246701, 306925, 140000,
    133359, 144861, 207039, 306046, 43306, 275797, 193089, 281350, 73774, 183910, 226718, 16588,
    245064, 326548, 211617, 201824, 234081, 114621, 17251, 17264, 298261, 211698, 68866, 294249,
    213812, 127415, 95113, 210587, 268996, 298979, 18790, 202681, 109743, 255882, 210761, 319431,
    128900]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [28276, 27251, 27246, 20221, 184033, 115801, 35508, 75797, 51621, 51612, 118657, 59092, 217489,
    52054, 230852, 74594, 223016, 51857, 33530, 136951, 141180, 52535, 77047, 284, 82269, 49961,
    74700, 25378, 145565, 219265, 310104, 130960, 52471, 70797, 218206, 223828, 27733, 94207,
    118982, 251914, 4329, 198539, 145636, 47410, 76108, 31713, 33238, 52746, 70689, 1904, 61893,
    190623, 10355, 166673, 47474, 97060, 105070, 13244, 29873, 27873, 232455, 103433, 141419,
    2846, 232501, 21613, 64253, 132649, 318151, 280654, 265626, 170421, 133328, 267384, 161201,
    288747, 223290, 129769, 103911, 101938, 313679, 316499]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [184033, 20221, 115801, 20097, 109802, 69922, 35553, 20366, 8360, 32323, 95852, 52471, 110200,
    141180, 31731, 136951, 218175, 190556, 123818, 51663, 92331, 47410, 212525, 120446, 168134,
    79181, 284, 198539, 39256, 59365, 36444, 76108, 151202, 123783, 79278, 180425, 230368, 131619,
    74700, 123738, 198632, 75047, 218206, 223829, 203372, 230697, 218532, 291305, 208436, 143623,
    213141, 224823, 152405, 143019, 25412, 21339, 145670, 9229, 109993, 26070, 21167, 25749, 4808,
    86809, 219339, 124595, 3424, 96129, 100521, 204684, 146216, 116480, 131457, 83576, 11969,
    29704, 251914, 37385, 229286, 2632, 124109, 63815, 23471, 29379, 48666, 194094, 27873, 232455,
    204874, 111604, 199285, 78213, 211286, 4995, 236164, 83803, 191531, 233293, 164529, 211448,
    318932, 133360, 125986, 276888, 113243, 286744, 15931, 195118, 286786, 229922, 195949, 307331,
    74134, 312068, 313665, 311297]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [35100, 28276, 184033, 35162, 27311, 20097, 35139, 35553, 51604, 115801, 230852, 52054, 8360,
    218171, 92331, 141180, 51857, 59365, 151135, 151202, 74700, 79181, 123738, 31713, 75047,
    102669, 218206, 38935, 143019, 100210, 25412, 70305, 76080, 21664, 9229, 47410, 52471, 70797,
    21167, 218532, 1904, 4808, 86809, 281570, 26614, 204684, 47474, 131457, 157676, 96997, 213141,
    131619, 97060, 214323, 2632, 3778, 13244, 131910, 204874, 199285, 249819, 4329, 83803, 132649,
    314010, 65335, 257604, 288747, 195711, 313679, 307650, 267873]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [27251, 20221, 35508, 20319, 69922, 49451, 31667, 51621, 59092, 130960, 51857, 28342, 77047,
    29084, 82271, 47354, 243870, 246007, 74696, 123783, 79181, 70328, 70305, 59365, 27401, 9769,
    168134, 86001, 143019, 415, 32323, 198539, 247955, 38772, 93047, 31713, 70797, 223828, 52746,
    203372, 218532, 79278, 136598, 180425, 230382, 87201, 251914, 213141, 135874, 276777, 224823,
    152405, 4329, 25412, 21339, 9229, 145636, 1435, 31919, 26070, 70689, 82424, 230689, 9446,
    206713, 1904, 94207, 72452, 60884, 96343, 2093, 199446, 53257, 124595, 252727, 2313, 204676,
    146216, 116480, 96987, 36969, 105070, 249384, 96496, 194094, 111604, 141419, 12418, 211286,
    72894, 232501, 21613, 73119, 64253, 211448, 283696, 113177, 276888, 192169, 196944, 50599,
    223290, 129769, 303405, 304152, 313665, 121606]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [79152, 8103, 25243, 81894, 47948, 69922, 198457, 47153, 74696, 51661, 8253, 93269, 130960,
    27461, 150804, 51807, 39205, 82746, 141186, 198480, 8519, 25918, 223964, 32323, 20357, 444,
    59143, 240412, 207908, 32437, 36459, 70092, 102337, 81948, 76731, 82793, 143459, 218175,
    82801, 35604, 534, 75831, 8735, 118567, 703, 165438, 59656, 168693, 39407, 50790, 171806, 546,
    171832, 118554, 85226, 121708, 74687, 190758, 59455, 123612, 36444, 188284, 92370, 8872,
    70797, 224080, 85237, 168281, 32792, 178976, 77368, 84869, 47213, 224153, 9325, 198632, 21232,
    102832, 110188, 51456, 70768, 102671, 52644, 21545, 38809, 9412, 36615, 80557, 29142, 92830,
    75932, 137136, 123867, 154627, 21327, 287167, 70643, 29408, 1315, 70729, 102676, 80516, 922,
    85501, 36714, 120337, 39651, 70627, 128242, 52881, 9724, 79922, 26109, 28901, 122298, 21175,
    241332, 28640, 151135, 27401, 228242, 185638, 194218, 94503, 82915, 59738, 48081, 80440,
    70876, 279290, 75190, 35311, 199031, 124025, 81989, 194150, 79384, 122524, 232135, 230920,
    146296, 206713, 151333, 3149, 142523, 268530, 85635, 197555, 130346, 146810, 53418, 120055,
    54417, 231326, 53531, 76271, 266645, 29572, 146164, 27815, 119120, 100766, 96118, 82290,
    123435, 276313, 158217, 198851, 224503, 61893, 3154, 221602, 151399, 151245, 21840, 1817,
    136073, 196994, 206738, 155200, 3376, 71279, 224722, 172256, 252727, 2284, 110727, 214081,
    11171, 189893, 248594, 11196, 173962, 37263, 54517, 3577, 248098, 61533, 241003, 96128,
    228412, 116480, 38844, 100573, 163654, 216438, 2705, 206131, 4015, 78151, 237675, 138705,
    211286, 107973, 136832, 299864, 240944, 121791, 12570, 40987, 76314, 83843, 235587, 158130,
    141334, 72434, 80838, 166195, 93099, 131311, 110565, 205009, 245106, 93447, 32819, 131241,
    10417, 61950, 26546, 142910, 165521, 54463, 199181, 85872, 29021, 151559, 169034, 120021,
    146253, 152181, 85956, 194098, 172423, 205071, 54785, 245455, 117077, 136118, 313494, 158053,
    208652, 72814, 80726, 37481, 241733, 3927, 111028, 180476, 13376, 199306, 30515, 249807, 4304,
    191500, 224885, 163727, 295607, 123250, 128450, 284802, 128475, 146482, 81160, 305076, 152603,
    105417, 108055, 76067, 49102, 41122, 64008, 3032, 71640, 87397, 146661, 224719, 4709, 285181,
    131544, 55733, 259516, 174851, 124595, 244815, 190588, 222386, 61354, 50980, 189915, 172040,
    136774, 172390, 122549, 110995, 37385, 180992, 97101, 63133, 172503, 184970, 72054, 71557,
    158044, 62284, 53922, 103328, 86999, 83708, 232434, 86598, 4066, 229433, 163705, 56028, 72169,
    184198, 107952, 242192, 138723, 248746, 244046, 79721, 124972, 121799, 169454, 93260, 112604,
    211934, 71587, 188524, 87349, 97660, 37104, 167273, 83350, 123477, 22908, 232329, 87139,
    163788, 119278, 217686, 54196, 124861, 141705, 169256, 95497, 104972, 169555, 230273, 219040,
    83593, 55184, 236791, 4122, 169410, 32981, 93788, 231019, 55458, 274266, 216378, 61850,
    305954, 175860, 256671, 64253, 166809, 237924, 237127, 249967, 214690, 319460, 269463, 200071,
    97958, 269165, 84019, 97976, 235122, 307589, 327695, 73225, 87671, 87743, 238014, 87744,
    223732, 303854, 318119, 172670, 139422, 319480, 33372, 14380, 219883, 263865, 222471, 293079,
    322989, 14549, 327705, 164244, 214800, 322426, 181173, 225452, 240633, 282873, 197134, 254278,
    182458, 200381, 246508, 254296, 261949, 282622, 318879, 14749, 225601, 220010, 144230, 65259,
    42328, 325595, 287626, 81374, 65343, 256112, 307822]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [15020, 91864, 274056, 172761, 73390, 282929, 194705, 87962, 5807, 78479, 42601, 109294, 305341,
    182627, 307950, 31015, 209239, 42642, 88127, 302808, 179579, 284596, 312207, 172887, 325751,
    66059, 184904, 327724, 27029, 42740, 197765, 250441, 300767, 291063, 226229, 42980, 327734,
    299731, 43093, 6304, 311798, 239961, 120889, 125950, 297089, 66548, 130784, 144861, 176771,
    56636, 201023, 192124, 81538, 324054, 113208, 319528, 280870, 269874, 304669, 113273, 192169,
    318619, 6719, 15900, 295636, 133497, 316229, 43536, 286784, 286807, 277537, 66995, 155660,
    67020, 311096, 67090, 304257, 256179, 325900, 226345, 315969, 43767, 279772, 196715, 175040,
    149018, 240964, 6974, 92111, 88895, 257148, 16288, 275089, 56796, 286334, 164750, 67354,
    283808, 160936, 312319, 94963, 133852, 67443, 160990, 89010, 281010, 281350, 266518, 182692,
    73760, 305542, 140625, 161073, 292215, 187341, 319167, 271363, 318638, 244175, 161217, 230813,
    181329, 114013, 89288, 238735, 7204, 211523, 312750, 211537, 57150, 117731, 236739, 226795,
    327542, 89411, 209982, 205577, 57385, 275286, 57484, 317680, 233948, 283890, 263332, 114300,
    311865, 314272, 164884, 149282, 153410, 114445, 177519, 89832, 285661, 286906, 275468, 273035,
    122905, 303240, 316659, 117802, 24625, 325652, 317432, 7748, 31293, 24662, 237380, 81656,
    187740, 167705, 296365, 238938, 130749, 266003, 210217, 127043, 327376, 177738, 149634,
    155956, 303507, 34831, 164953, 179884, 17592, 237260, 282234, 283357, 48252, 202052, 31419,
    234288, 306137, 308407, 282263, 115149, 219086, 18226, 287047, 162165, 304152, 179972, 68788,
    90568, 297816, 311220, 310513, 58445, 18380, 284717, 215910, 272085, 127474, 234409, 181414,
    180900, 183233, 38522, 128845, 171541, 252094, 259030, 202577, 156118, 90648, 321686, 181661,
    230137, 210724, 290107, 265036, 299608, 276478, 121606, 218458, 243740, 289777, 162705,
    282405, 251632, 180129, 216846, 320705, 227813, 294437, 153776, 210860, 82165, 210919, 227915,
    46959, 315670, 178696, 69598, 223489, 307443, 204078, 325061, 188263, 174801, 180222, 135174,
    100030, 319444, 28263, 251838, 178812, 239299, 102315, 107422, 318578, 163102, 319592, 234855,
    101677, 107439]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [204287, 31657, 58941, 27251, 32211, 25277, 20139, 8169, 32251, 108, 51604, 20170, 115777,
    35165, 206544, 123588, 35127, 49451, 25366, 28489, 25543, 69939, 32691, 25469, 8197, 92991,
    70001, 109814, 82769, 59092, 8471, 228186, 47125, 48328, 51153, 25567, 45751, 231191, 70149,
    36517, 91164, 59130, 109873, 70689, 206326, 79667, 151789, 51876, 79601, 217073, 25719, 95128,
    129135, 174825, 21434, 102563, 20427, 51972, 28545, 1557, 8454, 8551, 116316, 154570, 224139,
    39675, 60375, 107497, 116069, 76945, 77156, 20903, 77047, 39707, 141212, 198539, 85125,
    108564, 154522, 60056, 79278, 120421, 47148, 82842, 192754, 198641, 21293, 145565, 20881,
    196326, 116161, 118316, 118679, 91371, 9935, 32775, 95997, 277669, 80458, 83018, 110028, 2513,
    77333, 72294, 45736, 118220, 27563, 96034, 22163, 145429, 198869, 288970, 143057, 54380,
    251891, 54510, 232060, 241944, 205959, 278022, 86308, 50269, 244778, 112429, 158112, 154204,
    83327, 163772, 79343, 26323, 1057, 145457, 9605, 52179, 86121, 206007, 10891, 189054, 223913,
    50015, 116467, 120507, 30195, 10592, 87201, 54605, 10782, 199783, 116968, 103120, 107790,
    193825, 138631, 86033, 128432, 123656, 193499, 5025, 204338, 253471, 154174, 138820, 96808,
    294137, 80259, 163326, 276677, 266594, 214184, 155094, 60727, 10073, 39958, 22232, 296480,
    61241, 4829, 39990, 2027, 40021, 75238, 13003, 71133, 203582, 118278, 206069, 3518, 30147,
    180425, 71451, 154987, 86302, 290521, 232224, 36993, 117093, 303769, 218488, 72092, 103290,
    299014, 123210, 105167, 131879, 204702, 78128, 26849, 37603, 40941, 249426, 253561, 211936,
    235558, 245464, 102174, 105424, 124819, 261692, 268779, 257013, 214670, 278217, 327753, 35778,
    5555, 139531, 327770, 5708, 152915, 23896, 322294, 159676, 159717, 232985, 252821, 252854,
    209140, 170000, 130640, 56477, 242894, 56526, 133441, 129546, 6655, 291142, 295090, 309578,
    66914, 166360, 130141, 263509, 133750, 299435, 288815, 182728, 197375, 226718, 220888, 17140,
    17167, 291199, 206299, 243234, 308978, 297323, 24756, 202071, 252056, 270648, 18654, 211782,
    263031, 240030, 108424, 284238, 248543]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [92303, 28276, 47081, 76643, 8154, 150910, 230852, 58957, 27246, 149, 51441, 76716, 28704,
    129296, 29093, 168652, 181, 79217, 51749, 74719, 80415, 25816, 28614, 96018, 228206, 59155,
    102376, 21359, 52611, 75918, 70264, 33508, 9206, 76134, 156840, 221598, 143615, 218245,
    304509, 36209, 229339, 129913, 122466, 40266, 283239, 92403, 70762, 45938, 100604, 70611,
    166491, 240202, 60885, 224283, 110618, 230459, 232017, 95527, 77526, 71904, 152107, 80900,
    75482, 37506, 237701, 63485, 11551, 237942, 159065, 326288, 184877, 322061, 282982, 57067,
    262462, 295453, 134671, 304851]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [20097, 92303, 47073, 228150, 8154, 118938, 204295, 51441, 115821, 35530, 51769, 277985, 168652,
    26390, 20221, 33549, 8564, 36357, 80279, 52320, 75891, 21339, 1395, 28614, 49932, 95702,
    21359, 131125, 70465, 271202, 1765, 2054, 36209, 152107, 100521, 265402, 32558, 41516, 29084,
    25412, 36561, 60003, 198709, 45936, 1658, 181839, 70597, 219244, 70611, 166491, 197014,
    229300, 203416, 206031, 61317, 37282, 230993, 128259, 129913, 86326, 129925, 37725, 158886,
    181216, 148144, 314420, 98635, 130666, 314867, 308258, 114591, 234081, 78771, 49259, 90665]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [20097, 92303, 28276, 47081, 118938, 27246, 35530, 181, 129296, 204295, 118657, 51441, 29093,
    277985, 20221, 9307, 75891, 228206, 249176, 80279, 96018, 265402, 102376, 21339, 76134, 28614,
    74719, 25816, 95702, 9206, 60885, 1765, 129913, 11551, 70176, 33549, 60003, 287533, 110216,
    75949, 221598, 240202, 157735, 110618, 80653, 229339, 118731, 129925, 4962, 167350, 62682,
    63485, 143508, 37725, 159065, 181216, 314420, 257090, 292958, 188658, 67744, 278605, 295453,
    134671, 285071, 90665, 156153]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [20097, 47081, 69898, 8154, 118938, 230852, 27246, 198470, 115916, 25588, 48406, 115821, 181,
    8564, 26390, 277985, 168652, 80279, 28446, 228206, 82619, 96018, 20221, 49932, 21359, 75918,
    74719, 80415, 33549, 9206, 100404, 60003, 45823, 1395, 45920, 76134, 28614, 144441, 181839,
    70611, 143615, 266630, 207380, 2436, 100521, 240149, 40266, 283239, 139055, 83304, 41516, 457,
    25412, 59670, 198709, 109967, 52611, 237036, 1658, 145073, 219244, 221598, 166491, 197014,
    203416, 157735, 224283, 211228, 11716, 52998, 230459, 152107, 30180, 230993, 128259, 32558,
    13577, 296745, 209417, 314867, 280109, 195184, 188658, 262462, 114591, 234081, 295453, 256388,
    49259, 204051]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [204287, 20097, 25300, 228150, 20139, 71, 32249, 20221, 20170, 35165, 75821, 25543, 8216, 92702,
    115777, 69949, 115821, 32691, 206544, 91145, 85093, 49457, 36322, 20262, 32310, 45690, 92991,
    49932, 36343, 166037, 25798, 51576, 28489, 75913, 25412, 51769, 20805, 51153, 118938, 25472,
    45751, 185608, 47125, 141181, 8470, 59193, 277985, 59130, 25567, 8749, 219228, 91164, 109873,
    48406, 36357, 70001, 35530, 51876, 104442, 75891, 247955, 1658, 20419, 25719, 198426, 95128,
    70392, 121689, 77156, 194188, 60070, 39199, 70328, 108564, 151789, 29084, 21359, 52930,
    145626, 52312, 26390, 52320, 178952, 110028, 91371, 1278, 163269, 107497, 85359, 217148,
    92320, 33188, 60003, 198709, 118220, 77808, 92534, 70670, 70674, 145406, 96034, 21148, 151324,
    237026, 27724, 46214, 82619, 79278, 193499, 198539, 102597, 27672, 31919, 21532, 213640,
    131125, 70465, 80279, 70597, 33994, 122416, 228323, 258779, 155221, 10592, 199023, 155038,
    128432, 26890, 72198, 222463, 21339, 36561, 47338, 70810, 74853, 45936, 203372, 76136, 52485,
    28614, 123783, 145344, 181835, 75949, 33694, 141486, 274042, 119840, 248674, 2054, 268748,
    211228, 95735, 61317, 191070, 10133, 214194, 2425, 166660, 111270, 288711, 272388, 138610,
    13790, 62206, 41673, 208557, 93749, 147091, 12367, 22643, 4155, 225052, 131969, 213728,
    111136, 100961, 108002, 244782, 263200, 128385, 97512, 13577, 12698, 33964, 104603, 116778,
    79343, 1416, 100348, 25952, 70689, 92487, 240186, 197014, 154372, 271202, 269246, 86121,
    86146, 242100, 91262, 172200, 25892, 83496, 53434, 265518, 144096, 63057, 261076, 223056,
    285090, 30147, 230993, 128259, 156781, 129925, 13107, 100669, 22548, 11995, 32045, 13191,
    53781, 54883, 141566, 212997, 2561, 94698, 107656, 93669, 213593, 29379, 82314, 33869, 102439,
    189062, 218012, 138674, 111643, 26867, 289056, 237770, 236983, 242091, 13534, 124785, 253748,
    87043, 82331, 143516, 27628, 37725, 102174, 124530, 213621, 257343, 35778, 268276, 200420,
    14827, 23896, 181216, 148144, 314420, 98635, 244631, 148336, 253293, 225794, 203754, 88381,
    42794, 269771, 313510, 278428, 194955, 319127, 141970, 143549, 211461, 51297, 215143, 219013,
    280963, 126050, 187160, 170540, 197375, 167619, 161318, 283470, 257251, 305658, 16998, 288473,
    201732, 319192, 255368, 177590, 17140, 17167, 234081, 129769, 78771, 277879, 49259, 46672,
    279895, 262712, 179942, 18654, 313665, 239096, 162549, 123397, 178749]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [32211, 58941, 27251, 8146, 28446, 35168, 49451, 108, 204291, 25469, 109832, 60375, 75062,
    137067, 47982, 9307, 35127, 79667, 79601, 240089, 21434, 59863, 277671, 32775, 21293, 276679,
    50846, 86033, 5025, 102563, 59155, 74803, 27563, 145429, 93431, 228889, 2313, 118300, 71451,
    3650, 77577, 163683, 37603, 112372, 32558, 23645, 245464, 145889, 6427, 304390, 264367,
    134106, 205643, 50599, 211617, 308978, 264795, 123036, 178622]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 8146, 8162, 25349, 35168, 32226, 98, 150901, 143019, 184430, 36687, 219, 26307, 137783,
    60375, 75961, 20189, 306324, 32357, 80224, 203400, 271065, 277671, 228222, 182084, 120420,
    28500, 26070, 59751, 80538, 241243, 107611, 246046, 11654, 86809, 169550, 245968, 1040,
    208103, 1435, 21260, 1450, 26358, 21293, 39797, 120032, 207974, 258725, 258766, 138393,
    175206, 208141, 10885, 138307, 135953, 1838, 144210, 172516, 55044, 97308, 194324, 219476,
    105239, 179318, 22669, 124510, 124775, 62625, 86075, 145889, 199735, 303600, 98528, 49174,
    130067, 276888, 264367, 296267, 299423, 201269, 43756, 126217, 201424, 133981, 212230, 215466,
    255139, 161626, 7764, 295450, 149615]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8, 32211, 173472, 204291, 95480, 79181, 150901, 32226, 60375, 20189, 9307, 50921, 59863,
    137067, 143019, 102563, 203400, 277671, 145429, 228222, 185598, 79601, 26358, 80538, 11654,
    199478, 124646, 28500, 1040, 80238, 21260, 21421, 258725, 258766, 138393, 86170, 228889,
    30032, 253671, 135953, 141403, 55182, 204957, 154113, 86075, 12704, 199735, 254394, 153025,
    191862, 276888, 304390, 250566, 193089, 148626, 299423, 43756, 126217, 161309, 212230, 215466,
    205643, 326375, 211617, 295450, 180536, 149615, 264793, 90134]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 8146, 35168, 32226, 28446, 25469, 219, 184430, 36687, 26307, 92351, 28858, 137067, 137783,
    184484, 60375, 21260, 21434, 271065, 75961, 123738, 8564, 60231, 276679, 277671, 50846,
    182084, 59155, 28500, 32775, 80224, 116050, 59751, 21293, 163298, 80538, 241243, 107611,
    246046, 207380, 169550, 86033, 74803, 163326, 26323, 26070, 26358, 120032, 191006, 198756,
    258725, 258766, 138393, 185718, 175206, 86809, 86170, 208141, 156725, 110657, 2313, 1838,
    23086, 208436, 144210, 172099, 54003, 77577, 194326, 219476, 22669, 145889, 41516, 327770,
    81391, 98528, 49174, 43212, 264367, 233597, 43756, 126217, 201424, 133981, 238707, 282126,
    161626, 211617, 295450, 308978]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [92303, 20097, 32211, 228150, 20139, 32249, 20170, 69949, 20221, 173472, 36322, 32691, 204295,
    35127, 49457, 228186, 20262, 25412, 51769, 51441, 95148, 49451, 59092, 59193, 222165, 75891,
    33549, 79667, 95128, 93300, 95702, 277985, 219228, 51876, 141208, 8749, 116027, 104442,
    115941, 28603, 104462, 91164, 247948, 231919, 36357, 206574, 135782, 198610, 74853, 35530,
    20427, 82842, 25719, 116316, 145406, 70689, 168068, 185598, 198539, 52028, 21339, 60375,
    94476, 21421, 137067, 91371, 36561, 9307, 50921, 1557, 59863, 110028, 9935, 107484, 39767,
    102563, 45736, 25952, 71218, 77383, 79278, 52320, 145429, 80493, 29084, 47148, 198709, 107497,
    52312, 130384, 52179, 47990, 85125, 93047, 213640, 151324, 240186, 102582, 237475, 241944,
    71949, 60003, 39584, 77808, 52930, 276679, 9787, 80279, 257322, 75118, 75949, 116175, 60346,
    145993, 274042, 129696, 85737, 54380, 120507, 23285, 219569, 147585, 193499, 222449, 244782,
    156472, 79601, 27672, 52746, 70751, 269246, 72550, 1765, 206031, 205004, 143059, 3322, 145824,
    154711, 224327, 71451, 288709, 80653, 50269, 72198, 131969, 204957, 242091, 263200, 23645,
    86075, 257284, 118220, 31919, 168373, 143107, 146727, 141486, 242100, 228889, 30032, 13032,
    61317, 152042, 296859, 10762, 224412, 278022, 29678, 107790, 224588, 29755, 23452, 265402,
    3650, 13833, 274141, 124458, 123234, 237770, 63487, 73023, 143516, 276068, 121825, 63586,
    108071, 63987, 120849, 269075, 20881, 28774, 137152, 271202, 60727, 100454, 77413, 232084,
    75238, 203542, 261076, 137832, 2267, 83071, 223056, 244449, 285100, 181742, 156781, 241429,
    154987, 112093, 129913, 86308, 86326, 290521, 129925, 13080, 100792, 11995, 141403, 80900,
    13191, 242153, 41673, 93669, 53867, 29379, 123210, 155038, 55182, 208557, 82314, 33869,
    163693, 248838, 147091, 168185, 143660, 244821, 253748, 63939, 82331, 27628, 37725, 12698,
    5066, 122212, 208395, 49109, 104259, 32573, 169152, 91754, 22928, 46504, 3063, 158886, 98380,
    139531, 23896, 181216, 148144, 254394, 314420, 42435, 303902, 244631, 209140, 275877, 84264,
    139767, 80077, 286230, 325350, 295626, 293284, 93201, 125959, 306046, 141970, 125986, 318600,
    238415, 304390, 195174, 130141, 43622, 286166, 318535, 43871, 226420, 135572, 195301, 238638,
    260851, 272913, 317813, 170788, 95557, 226718, 236413, 134106, 216960, 296564, 287923, 222045,
    315350, 121101, 205643, 50599, 211617, 114621, 129769, 177666, 180536, 78771, 277879, 308978,
    264795, 46672, 121927, 24756, 314623, 298261, 227374, 68866, 245878, 313665, 78974, 101383,
    202757, 244717, 108424, 288137, 115429, 279422, 197901, 196231, 178622, 99941, 285849, 156241,
    49403, 289847, 69760, 115713, 203106]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [58941, 27251, 8169, 84750, 51561, 35165, 39199, 36552, 100210, 102376, 25469, 136951, 8220,
    91145, 28489, 45751, 118938, 203166, 70001, 25816, 8454, 25567, 673, 51972, 20523, 70149,
    142175, 77047, 8197, 129296, 48011, 26392, 277669, 80458, 92991, 9206, 77156, 60056, 118316,
    109873, 525, 49961, 154570, 224139, 26323, 151789, 39707, 110171, 59257, 59130, 163326, 79343,
    76005, 76136, 196326, 77834, 228222, 296480, 112429, 158112, 47982, 198641, 96034, 59791,
    155094, 86121, 87201, 303769, 129388, 266707, 5025, 102174, 124819, 175592, 41822, 25939,
    145636, 224124, 1057, 95997, 21017, 198869, 26446, 22232, 71777, 10891, 147468, 13003, 207192,
    95224, 304943, 30147, 180425, 39003, 13107, 199796, 36993, 175469, 2561, 105167, 128432,
    111592, 37603, 50123, 199126, 46440, 235558, 154174, 11551, 138455, 62854, 73035, 271926,
    37836, 175610, 83383, 282923, 159676, 155479, 132830, 254570, 319125, 295090, 187158, 143342,
    263530, 323887, 182728, 17146, 17167, 243234, 322154, 227087, 134671, 127366, 270772, 285071,
    211782, 221247, 284224, 248543, 115607, 156278, 49787, 273943]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [204287, 25300, 84750, 115777, 166037, 25472, 35165, 185608, 39199, 51153, 25798, 8216, 115821,
    91145, 51576, 45690, 85093, 28489, 150901, 20805, 45751, 142175, 49933, 92991, 143019, 75913,
    203212, 8470, 25567, 59365, 247955, 79372, 95480, 20704, 59130, 102597, 163269, 70810, 151789,
    1658, 77156, 228222, 47125, 9939, 21359, 70670, 28614, 199735, 79181, 70328, 21532, 26070,
    59714, 21260, 70946, 46214, 70465, 80538, 145344, 86121, 155221, 199478, 266707, 12418, 26890,
    225052, 213728, 154113, 97512, 59257, 104603, 198641, 116778, 79343, 100348, 70674, 96034,
    21148, 76136, 82424, 203400, 70597, 60331, 197014, 71777, 83496, 265544, 135953, 304943, 2305,
    40498, 10133, 30147, 10145, 245425, 36892, 100669, 199796, 54840, 91464, 48946, 128432, 93749,
    111592, 218012, 12367, 243923, 26867, 78213, 289056, 146424, 100961, 108002, 13534, 124785,
    213613, 33964, 35778, 98635, 233133, 191862, 42794, 319127, 56567, 276888, 275779, 280963,
    148626, 250736, 43748, 197375, 268412, 234081, 243316, 279895, 157327, 90134, 221516]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [204287, 25288, 25300, 27251, 84750, 51561, 70070, 8220, 25798, 36552, 91145, 207899, 102376,
    20805, 45690, 70001, 32310, 49933, 254, 20523, 75913, 70810, 26392, 49544, 206496, 228222,
    79372, 39233, 9939, 163326, 163268, 21260, 70328, 20704, 47982, 70674, 196343, 59908, 129388,
    213728, 59257, 25834, 8470, 224131, 38772, 145532, 224124, 59714, 1057, 203372, 76136, 70465,
    80538, 80319, 199476, 163856, 26890, 77325, 124785, 158112, 139044, 231900, 25939, 21367,
    145636, 26070, 25974, 84772, 80478, 22197, 197014, 96219, 86121, 296480, 265544, 304943, 2313,
    40498, 228323, 166666, 54532, 180425, 119801, 87201, 230909, 100669, 199796, 54840, 112244,
    29852, 48946, 206429, 111592, 79419, 40725, 12367, 243923, 12418, 37603, 213613, 96706,
    102174, 100692, 314522, 319125, 207039, 276888, 196944, 148626, 187158, 43748, 326473, 268412,
    17146, 234081, 279895, 134671, 157327, 327479, 270772, 221247, 107172, 94340]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [204287, 58941, 25300, 27251, 8169, 115777, 166037, 35165, 39199, 51153, 8220, 115821, 45690,
    92991, 85093, 28489, 142175, 20805, 70001, 49932, 45751, 51972, 151789, 32310, 21359, 21434,
    80458, 8470, 25567, 280068, 47982, 26390, 25469, 203204, 109873, 108564, 154570, 163269, 1658,
    77156, 277671, 47125, 59130, 9939, 21532, 70810, 28614, 60056, 118316, 32775, 198641, 26323,
    27563, 102597, 95997, 70597, 60331, 218687, 86121, 296480, 10592, 138631, 91464, 266707,
    26890, 5025, 213728, 158112, 128385, 97512, 83827, 70328, 104603, 163326, 116778, 79343,
    96034, 76136, 116069, 70465, 266594, 197014, 10891, 172200, 83496, 63057, 2305, 10133, 155221,
    166660, 30147, 230993, 128259, 116968, 13107, 22548, 103141, 86033, 54883, 2561, 128432,
    111592, 37603, 124785, 46440, 37075, 245464, 102174, 35778, 5555, 282923, 159676, 98635,
    42794, 130666, 280963, 295090, 182728, 197375, 220888, 17140, 17167, 114591, 234081, 49259,
    202071, 157326, 287017, 319305, 248543]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [204287, 47073, 58941, 27251, 32211, 35168, 8146, 71, 32249, 28304, 20170, 76643, 85093, 35165,
    28446, 115777, 20221, 118938, 206544, 69949, 25469, 123588, 8216, 49457, 28489, 184430, 20262,
    49932, 8197, 25588, 51153, 75891, 47125, 109873, 92320, 8471, 79667, 26307, 94168, 8564,
    39199, 45690, 35531, 70001, 91164, 36517, 204558, 115821, 277985, 8749, 154570, 21359, 21293,
    25412, 168652, 240089, 194188, 115941, 36357, 174825, 47982, 26390, 95128, 45751, 48406,
    198426, 70392, 52320, 59670, 154522, 100404, 39675, 22163, 8454, 96034, 131125, 151789, 21434,
    193263, 77156, 80279, 79278, 29084, 20427, 108564, 192762, 32775, 77808, 60231, 204705, 85125,
    198641, 60003, 60375, 26323, 27672, 163269, 45936, 191006, 276677, 277671, 181839, 50846,
    70611, 166491, 91371, 45823, 198709, 116778, 102597, 21532, 1057, 25995, 70465, 95997, 219244,
    33994, 116161, 77413, 198905, 185718, 74913, 86146, 143059, 3322, 251891, 232060, 152130,
    241944, 86302, 29659, 2561, 32949, 281644, 219517, 13577, 59155, 80259, 109967, 31919, 70689,
    92487, 100604, 1557, 156656, 9605, 271202, 26446, 60548, 175206, 40021, 36209, 207380, 61317,
    116467, 54510, 152107, 128259, 10592, 116968, 272388, 296911, 86033, 212997, 3650, 62206,
    218488, 299014, 54003, 107852, 77577, 12367, 22643, 5025, 13534, 172581, 32558, 97512, 102174,
    41516, 163326, 79343, 45920, 100348, 28614, 1658, 276365, 197014, 10891, 2027, 75238, 13003,
    172200, 224531, 11716, 191070, 2313, 28982, 30147, 30180, 230993, 86326, 13107, 219471, 22548,
    11995, 13790, 135874, 240149, 63210, 179113, 182065, 172546, 112329, 105167, 131879, 155038,
    189062, 40725, 4155, 22669, 221789, 23645, 46440, 83827, 82331, 245464, 37725, 152588, 145889,
    294137, 163772, 307864, 286579, 14523, 181121, 147732, 214790, 166894, 327770, 232985, 98635,
    301256, 252854, 88381, 296745, 42794, 56477, 113098, 176741, 304390, 264367, 314867, 130141,
    197815, 286167, 190148, 308258, 260492, 117756, 50599, 220888, 211617, 114591, 234081, 155908,
    24730, 114652, 308978, 134532, 49259, 121927, 121189, 157326, 252056, 287017, 247481, 296634,
    90625, 90665, 50673]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [81880, 20139, 51566, 8169, 75797, 108, 31657, 115916, 69902, 109814, 25277, 224139, 49451,
    82769, 228206, 79601, 45736, 21339, 230852, 25543, 120421, 1395, 77047, 143615, 120507, 10782,
    78128, 168506, 283239, 198539, 116316, 116069, 178969, 224283, 30195, 71451, 138631, 40266,
    154174, 158886, 278182, 322294, 130640, 133387, 133441, 133750, 108424, 204051, 248543]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [108, 109814, 20097, 228150, 36343, 166037, 49451, 109832, 138231, 25543, 51769, 115931, 185608,
    28858, 141181, 20805, 123738, 21339, 249183, 52312, 137783, 95702, 25719, 104603, 70674,
    271065, 217148, 3193, 35127, 92351, 59193, 59567, 36561, 33188, 92534, 47338, 120032, 52232,
    258725, 107611, 206031, 118300, 213728, 70116, 120352, 27563, 70670, 91305, 52485, 145344,
    198756, 258766, 141486, 157735, 224283, 211228, 110657, 2383, 107656, 124415, 208557, 82314,
    93749, 168506, 145029, 199666, 322439, 249546, 49174, 300745, 6427, 170540, 43622, 133981,
    277879, 46686, 294776, 123397, 202988]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [8169, 20139, 108, 25277, 20097, 166037, 228150, 136951, 109814, 51769, 49451, 25543, 141181,
    129135, 60070, 20805, 25719, 21339, 60056, 45736, 59567, 104603, 107497, 35127, 95702, 36561,
    120352, 116069, 206031, 156906, 120507, 78128, 168506, 213728, 120421, 59193, 27563, 76136,
    237026, 145344, 145429, 83018, 9935, 155094, 71451, 129913, 129925, 29678, 138631, 2513,
    242153, 208557, 111643, 242091, 199666, 72294, 158886, 322294, 133387, 133441, 170540, 205643,
    277879, 264795, 46686, 294776, 248543]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [81880, 20139, 51566, 8169, 75797, 228150, 69902, 115916, 109814, 51769, 166037, 136951, 25277,
    58978, 82769, 271065, 49451, 322, 21339, 217149, 115931, 104603, 120352, 1395, 52232, 120490,
    168506, 283239, 241985, 123738, 20877, 145344, 143615, 224283, 123635, 242152, 145029, 81144,
    62682, 199666, 175404, 304972, 130640, 133750, 294776, 90362, 123397, 256255, 202988]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 0, 1) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,7,7) (0,1,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,5,5) (0,1,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,7,5) (0,1,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,5,7) (0,1,1) R06.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,3,3) (0,1,1) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,3,3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,1,1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,3,1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,1,3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,1,1) (0,1,1) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,7,3) (0,1,1) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,5,1) (0,1,1) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,7,1) (0,1,1) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,5,3) (0,1,1) R06.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,3,1) (0,1,1) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,3,7) (0,1,1) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,1,5) (0,1,1) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,3,5) (0,1,1) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,1,7) (0,1,1) R06.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,1,3) (0,1,1) R06.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,0,1) (2,1,1) (0,1,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-1,-1) (0,1,1) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-3,-3) (0,1,1) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-1,-3) (0,1,1) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-3,-1) (0,1,1) R06.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,-1,-1) (0,1,1) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-5,-5) (0,1,1) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-7,-7) (0,1,1) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-5,-7) (0,1,1) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-7,-5) (0,1,1) R06.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,-3,-3) (0,1,1) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-1,-5) (0,1,1) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-3,-7) (0,1,1) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-1,-7) (0,1,1) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-3,-5) (0,1,1) R06.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,-1,-3) (0,1,1) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-5,-1) (0,1,1) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-7,-3) (0,1,1) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-5,-3) (0,1,1) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-7,-1) (0,1,1) R06.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,-3,-1) (0,1,1) R06.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,0,1) (2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,7,-1) (0,1,1) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,5,-3) (0,1,1) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,7,-3) (0,1,1) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,5,-1) (0,1,1) R06.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,3,-1) (0,1,1) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,3,-5) (0,1,1) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,1,-7) (0,1,1) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,3,-7) (0,1,1) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,1,-5) (0,1,1) R06.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,1,-3) (0,1,1) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,7,-5) (0,1,1) R06.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,5,-7) (0,1,1) R06.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,7,-7) (0,1,1) R06.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,5,-5) (0,1,1) R06.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,3,-3) (0,1,1) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,3,-1) (0,1,1) R06.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,1,-3) (0,1,1) R06.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,3,-3) (0,1,1) R06.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,1,-1) (0,1,1) R06.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,1,-1) (0,1,1) R06.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,0,1) (2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-1,7) (0,1,1) R06.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-3,5) (0,1,1) R06.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-1,5) (0,1,1) R06.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-3,7) (0,1,1) R06.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,-1,3) (0,1,1) R06.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-5,3) (0,1,1) R06.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-7,1) (0,1,1) R06.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-5,1) (0,1,1) R06.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-7,3) (0,1,1) R06.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,-3,1) (0,1,1) R06.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-1,3) (0,1,1) R06.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-3,1) (0,1,1) R06.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-1,1) (0,1,1) R06.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-3,3) (0,1,1) R06.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,-1,1) (0,1,1) R06.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-5,7) (0,1,1) R06.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-7,5) (0,1,1) R06.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-5,5) (0,1,1) R06.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (3,0,1) (8,-7,7) (0,1,1) R06.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (3,0,1) (4,-3,3) (0,1,1) R06.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (3,0,1) (2,-1,1) (0,1,1) R06.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,0,1) (1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (3,0,1) (1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo3.R06.PosX
