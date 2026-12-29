/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R07Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R07.NegX
/-- Packed bitset 0 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask0 : Nat := sunMask% [
  "g145/25c5812fff08bde9882f4186776f6f35c102276ba8bfcf8g12/93759b465f5c2276321674105f55f5",
  "22f6322276f20f559242d6f0ffffff33f591ffffff02541003d650fffc4f22f76f05f45f20ff0f47f44f00",
  "f40fffffff29f4g14/10fdfffffffff2f62f05f41fddfdff11ff1f20f4ff0ff40f02f4fffffffff1f59g13",
  "/01ff0g146/31f5122f662a3161g13/2614006f54cc2b3ff2g12/221d9222772222376f26f6107f55f7331",
  "5112214f022142222f4f0ffffff33f591ffffff665444223622g145/61d4026f4406754549fbd9947564f4",
  "635200614cc2f36f2g12/4655cf067401263622f715315f5ff50614009f9cf807540ag12/17f591ffffff0",
  "f1408171793g146/3e722ff6f22f36322f3e3aeffeff2f36322f3fba3f36f2g14/3fb22ff6f26f76f62fb7",
  "32ffffff2f363f2f36f22f76322fb6f6ffffff7ff7f7ffffff2f36f3ff7676f99ddb00f448ffffff183f08",
  "45544c0f54183236aa2b36fag12/28558f15f5192f366bffffff5f55fd80140cffffff06140a0294f9ffff",
  "ff31f599ffffff001408889e88f03ef44ffff4ffffff0136fc4d56f4f1f6f40016g20/2017f602f6f4f2f7",
  "f6ffffffff77f7001ff66036ff4656fff296g20/4456f4fffffff73f73ffffffa73732263faa7777663737",
  "332637aa6f37f2g12/26f7a2267732263722ffffff7ff7f73737f7ffffff37373f26b7f2fffffff7f7b3ff",
  "ffff26bfb2263ff2f89cc889ffc8a99cf888bf8acfdccd889e8c889cc8g18/8a9d8a88dc88aabeaacedcfc",
  "ddddfd889d8f889cf8ca9c8a8afcf8g18/dcdccc889e88f03e5288f470113511ffffff4554fc4016100f54",
  "98g18/803d93f07430ffffff041f307df5f5ffffff1416f00294160294f0ffffff33fff3ffffff20f41044",
  "5654f4de565ff744555574f4744c5f5446545444ffffff5f74f4g12/5455c6755444767f66f45454ffffff",
  "5455445555ff56544656d4f4ffffff55f5f5ffffffd45444545644f19d5fffffff11159f99fd9fffffff11",
  "1d1f9bfddf1935g15/1159f11551f77f77f15151f5d55ff57555f1115ff53151f33f7g20/19171f51171ff",
  "03c5ffffffff5745f903c0f55f44ff0f48f1034ff1b34g14/10358f10740f32363f3f373f5d75ff303f0f3",
  "236g20/37f7bfffffff90340f14364ff81cc010f4c111159410b5c85554c41454821116881934f0g12/151",
  "f93105480babfaa14b4b05f55f5ffffff1f1ff17676e61296ffffffff1bf5f1ffffff1f14c09f9e88f01cf",
  "001f4f04114f40434f84fd4f48014f0001ef8a9bcf9g12/4015f21155f12236f2ffffff5d55f5ffffff021",
  "4f00234f20394f4ffffff91f5f1g12/8816f0f0fc4820f4482154f820770867f6ee605418327faf2974g14",
  "/6277aa245408337f3b2456187f55fd205448205ff8f6544e66d4fcffffff3ff599fffffff8df8820560cg",
  "12/4ff5544f744f4f54457f5555ffffff4f74g14/4f5fc74f5444ff766f4fd4545f55f5df55754f56f44f5",
  "4464fd5f4ffffff5ff5d5ffffff4f5f4f4f5744f1dd5111f5515197f119b519dddddf999df911fd9939b5f",
  "1g12/11959311d51137b733159511ffffff9f95113195f177ff7ff395f1g18/159f19119711f35d510ff54",
  "001541f00760a55d44680d48011548f2ff6g14/005f82105400f3773b3454185df5fd0054000154f022540",
  "2g12/11f599ffffff005400805600ffffff56ff445fdf5df6ff7e67ff6fcedfccffffffcffffcg12/4effc",
  "64eff64feff6fffffff5fdffd46ff4466dff4ffffff46dff4ffffff5ffff5ffffff4fdf55eeffeef89cd80",
  "0f450015490003418677f76161410ffffff0934f0g12/001592805410f636320414105d55f500f4140014f",
  "046d4f647f5f4ffffff11f5f1ffffff8f9c98105e10f11f5100fe4f0116300036084556440016f0f056890",
  "93ef0g12/04178792f6292236ff0456105d77f50016400416f006160f0296f0g18/001600005600ff7c448",
  "ffccf1f34110fb5097f76660f36080f34980f34f0g12/0f35f21f7480efbefa4ff4105f75f5ffffff0f34f",
  "40ff502g12/9ffd99ffffff4f74fc1f3711f4dc44f0f4c023b73604b40a45f44600948f40f48a09b4f0g12",
  "/0095a210d4f0f2bf2a24f4305dd5fd23b622f294f08a9cca1395f1ffffff15f591g12/919711f09c42f0f",
  "440111711ffffff455ff4005640ffffff0934f0g12/00fd82005400a236224454107f77f700140f0015f00",
  "214ff0a94f0ffffff31f599ffffff809480121610f01c6044f4640514340036284554e400f4200077f86b3",
  "6f2g12/0015a288dca927f622841430ffffff8014f00814f0323f260294f0ffffff11f5b1ffffff0f14201",
  "816f4"]

/-- Packed bitset 1 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask1 : Nat := sunMask% [
  "g145/25c5002fff08bdc980274186776f6f254102276ba8bfcf8g12/135593465f542276320654105f55f5",
  "22f6322276f20f541202d4f0ffffff13f591ffffff025410025610fffc4f22f66f01f41f00ff0f45f44f00",
  "f40fffffff09f4g14/00f5fffffffff2f62f04f41fddfdff11ff1f00f4ff0ff40f02f4fffffffff1f59g13",
  "/00ff0g146/31d5122f66223141g13/2214006f54cc2b3ff2g12/22158222762222362f26f4107f55f5331",
  "5112214f022140222f4f0ffffff33f591ffffff665444223622g145/61c4006f4404754549fbd9947544f0",
  "614000614882f36f2g12/4655cf065400263622f715115f5ff50614008e9cf8061402g12/17f591ffffff0",
  "f1400171711g146/3e722ff6f22f36322f363aeffeff2f36322f3fba2f36f2g14/3fb22f76f26f76f62f36",
  "32ffffff2f363f2f36f22f36322fb6f2ffffff7ff7f7ffffff2f36f2ff7676f99dd900f448ffffff003f08",
  "45544c0f14082236aa2b36fag12/00158f11f5192f362affffff5d55fd001408ffffff02140a0294f8ffff",
  "ff11f599ffffff001408889e88f01ef44ffff4ffffff0036fc4556f4f0f6f40016g20/0017f600f6f4f2f6",
  "f6ffffff7f77f7001ff40016ff4656fff296g20/4456f4fffffff73f73ffffff273732263f2a6777663737",
  "332637aa2f37f2g12/26f7a2267722263722ffffff7ff7f73737f3ffffff37373f26b7f2fffffff7f7b3ff",
  "ffff263f222637f2f89cc888ffc8899cf888bf88cddccc889c88889c88g18/889d8a88dc88aabeaaccdcfc",
  "ddddfd889c8f889cf88a9c8a8afcf8g18/ccdccc889e88f01c5000f450111511ffffff4554f40014100f14",
  "98g18/001592f05410ffffff041f105df5f5ffffff0014f00214120294f0ffffff33fff3ffffff00f41044",
  "5654f45c445ff444555454f4744c5f5444545444ffffff5d74f4g12/5455c6545444767f66f45454ffffff",
  "5454445555ff56544656d4f4ffffff55f5f5ffffff545444545644f11d5fffffff11151f99bd9fffffff11",
  "151f99fd9f1935g15/1159f11551f77777f15151f5d55ff55555f1115ff13151f33f7g20/11151f11171ff",
  "03c4ffffffff5745f10340f55744ff0f40f1034ff1934g14/10358f10740f32362f37373f5d75ff103f0f3",
  "236g20/33f7bfffffff10340f10360ff01cc010f4c01114901034885554c41014801014881934f0g12/111",
  "f93105480babfaa1414905d55f5ffffff1f1ff17676e61294ffffffff11f5f1ffffff1f14809f9e88f01cf",
  "000f4f00114f00034f84f54f40014f00014f889bcf8g12/0015f21155f12236f2ffffff5d55f5ffffff001",
  "4f00214f20294f0ffffff11f5f1g12/0016f0f0fc4820f4482154f820740867766e205408227faf2974g14",
  "/2277aa205408337f3b2454187d55fd205408205ff8f6544e66d4fcffffff3ff599fffffff8df88205608g",
  "12/4ff4544f744f4f54445f5555ffffff4f74g14/4f5fc64f5444ff766f4f54545f55f55f55554f54f44f5",
  "4464fd4f4ffffff5ff5d5ffffff4f5f4f4f5644f19d5111f5511195f111b519dddddd999df911f59919b5f",
  "1g12/11959311d51133b733159511ffffff1f95111195f177ff7ff395f1g18/119511119711f15d510ff44",
  "001541f00740845544400540000548f2b76g14/005f82005400f377330454105df5f50054000054f002540",
  "2g12/11f591ffffff005400005600ffffff46ff4457df55f6ff6e67ff6fcedfccffffffcffffcg12/46dfc",
  "646df44f6ff6fffffff5fdff546ff4446dff4ffffff46dff4ffffff57fff5ffffff4fdf44eeffeef89cd80",
  "0f450011410003418677f76001410ffffff0934f0g12/001592005410f236320414105d55f500f4100014f",
  "04654f646f4f4ffffff11f5f1ffffff8f9c98001610f11f5100f64f0116100036084556440016f0f016880",
  "936f0g12/00178200f6002236ff0416105d57f50016000016f002160f0296f0g18/001600001600ff7c448",
  "ffccf0f34100f34086f76660f34000f34880f34f0g12/0f35f20f7400afbefa0ff4105f75f5ffffff0f34f",
  "00ff402g12/9ffd99ffffff4f74f41f3711f4dc44f0f44023b63200b40845d44400940f00f48809b4f0g12",
  "/00958200d4f0f2bf2204f4105dd5f522b622f094f08a9c8a1395f1ffffff11f591g12/119711f01c40f0f",
  "440111511ffffff455ff4001400ffffff0934f0g12/00f5820054002236220414107f77f700140f0014f00",
  "214ff0294f0ffffff11f591ffffff001400001600f01c6044f46401143000342845546400f4200014f82b3",
  "6f2g12/0015a288dca822f622041430ffffff0014f00014f0223f220294f0ffffff11f5b1ffffff0f14200",
  "016f0"]

/-- Packed bitset 2 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask2 : Nat := sunMask% [
  "g156/efffbbefffffeg47/efffbbg16/bg11/bbeg23/efffbg11/cfffffffdfffdfeeffefffffdg14/dg16",
  "/dg12/effbfffffffdfffffffff9feeffffffffafeg12/dffdg164/bfffffbffffebbfbg19/efffeg20/ef",
  "ffffaffefeeffefeeg12/bffffefffffaffffeg12/bg176/dg49/dfffdg25/efffdfdfffffdg17/dfffdff",
  "fffffeg157/bffbffffffefbfbbefffffeg11/efbfbbg50/bfbfeg11/efbg21/efbg11/dfdff9g11/effef",
  "fdffcg32/effeffdffdg15/dfffff9f9dfffffffedfcg14/9fffdfffffffebfeg25/efffffcdfffdg43/eg",
  "22/eefffffeg54/bfbbg20/bg35/bfbbg14/bg11/bfffffbffbg20/bfbfffffffffdfddddffdfffffffeef",
  "fffeg11/eddffdg20/dfdffcdfffffffffcfdffddfdffdcfffffeeffffdfdfffeg24/eg24/bfb9g22/bg48",
  "/dffffffffdffdffdg40/eg17/effefffffeg32/effefffffeg23/effffffffeffeg26/eg11/bdffffffff",
  "fdbdf9g45/dfdfffdfdfffffffdfdfffdfdfffffffdfdfffffffdfbg131/9g341/ddfbg10/efffffeg12/b",
  "g30/dfdffffffbefdfddffdffdffffffeedg34/eg155/bdfffd9g29/9ffbffdg16/ddfffff9dfffffbfbfd",
  "ddfffffffffdf9ffffdg12/bg23/bfbffffffffbfffbffffdg13/ddffdffffffffddg21/dddfdffddfffff",
  "ffbffddffddffffdffffffffdffdfbdf9bg12/ddffddg24/dfffdfffdfdg30/dg13/effeffeffeffeffeg2",
  "4/dg66/eg22/dg26/bfbg12/defff9g30/9g19/bbfffffffdff9ffbfffffffdddfdffffffffdffbg26/bg1",
  "1/dffffdfffffdf9fffddffffffbfbg43/dfffffffbf9dg10/efffffffeffffdfffffdg12/dfffffffffef",
  "efffffdfffdfdg11/cffffddg17/dffffdg19/edfedfdffffefffffeeffefcdffefffffffedffeg26/cdff",
  "fffffeffeffffddfffdefffeffedffddfdfeg38/a9ffff9ffffdbbfb9ffffffcddg33/dfffdffeffefefbf",
  "abg12/ef9f8fccdfffdbg20/d9g10/affffffffaffefffffffdddffdffffffdddffdg30/dfdffffadfffff",
  "fffbccfffdffffffffbffbecdffdfabfbffffffbffffffd9fff9ffffffefbfafffffff"]

/-- Packed bitset 3 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask3 : Nat := sunMask% [
  "g156/efffffefffffeg47/eg33/bfeg23/eg15/efffffffdfffffeeffeg37/dg12/eg32/bfeg191/efffbg",
  "19/efffeg37/eg29/eg281/dg17/dg11/eg167/efffffeg17/eg71/eg23/eg13/dffffdg11/effeffdffeg",
  "32/eg24/dfffffdg10/edg28/eg28/efffffcg135/bg129/dfffddg10/eeffffeg53/cfdfffdfdfffcffff",
  "ffeg10/eg51/bg23/bg57/dfffffdg40/eg17/effefffffeg32/effeg29/effffffffeg29/eg11/bdg13/b",
  "g69/dg496/bg10/eg18/bg40/eg18/eg191/bfffffbg32/bg104/bg35/dg22/ddg18/dfffdg13/dffffbdf",
  "bg13/dg84/effeg103/eg65/eg54/bg14/bg23/bg65/bg53/bg11/eg55/dg60/effeffdffffeg11/cdffef",
  "ffffffefffeg35/efffffffddffffeffffffedfffdfdg40/adffffbffffffffbg43/dg29/efdffffcdfffd",
  "g53/dg12/dg52/ddg17/cdffffaffbg13/dg23/"]

/-- Packed bitset 4 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask4 : Nat := sunMask% [
  "g160/bbg58/bbg28/bbg28/bg26/eg53/eg23/eg23/dg167/bfffffbfffffbbfbg23/eg26/effeffeffeff",
  "eg12/bffffefffffag17/bg456/bffbffffffffbfbbg74/bfbg15/bg35/dffff9g11/effeffdffeg38/dg1",
  "8/dfffff9fbdfffffffedfeg14/9fffdffffffffbg34/dg47/eg23/efffffeg54/bfbbg20/bg35/bfbbg26",
  "/bffffffffbg20/bfbfffffffffdffdfdg11/eg17/ddffdg25/cg12/dffdffdg10/effffffdg53/bfbbg22",
  "/bg48/dffffffffdffdffdg40/eg17/effefffffeg41/eg23/effffffffeffeg38/bdg10/bdg71/dg151/b",
  "g342/dg31/bg39/bg11/dfffffffeg335/bg101/bffbg51/dg52/effeffeffeg114/dg26/bfbg12/dffffb",
  "g30/dg19/bg11/bffbg23/bg26/bg38/bg51/bfbg11/eg12/dg28/eg30/dg23/dg19/edg16/effefffffeg",
  "11/eg26/effffffffeg12/dfffffffedffdffdfeg195/dg11/dffdg37/bg11/efffdffffffffbffbfeffff",
  "fabffffffffbfffffffbfffdg18/"]

/-- Packed bitset 5 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask5 : Nat := sunMask% [
  "g156/efffffefffffeg47/efffbg29/bfeg23/efffbg25/eeffeg20/dg29/effbg29/efeg12/dg173/bfff",
  "febbg21/eg35/eeffefeeg28/eg12/bg286/dg11/eg157/bfffffffffefbfffeg17/eg71/efbg21/eg13/d",
  "ffff9g11/effeffdffeg57/dfffffdg10/effeg14/9g11/ebfeg32/dg77/eg54/bg23/bg35/bfbg27/bg29",
  "/bfbfffffffffdfffddg10/eeffffeg11/efdg39/cfdfffffdg21/eg24/eg24/bg148/effefffffeg65/ef",
  "fffffffeffeg26/eg12/dg10/bdg71/dg19/bg547/eg54/eg401/bg46/dfffffffdg58/effeg91/eg49/bf",
  "bg13/eg66/bg92/bg51/bg13/eg49/dg41/dg47/dg121/9ffff9fffffbbg57/efffeg13/efffeffffffffb",
  "g32/ag20/ddfffffffffdg53/ddg23/abfbg13/d9g10/efbfafffffff"]

/-- Packed bitset 6 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask6 : Nat := sunMask% [
  "g307/eg53/eg230/bg23/eg540/bg11/bg128/dffff9g11/effeffdffeg57/dg16/edfeg18/dg91/eg23/e",
  "fffffeg56/bbg59/bg68/dg16/eg60/dfffffdg10/eg62/bbg22/bg57/dffdffdg40/eg17/effefffffeg6",
  "5/effffffffeg41/bg84/dg526/bg42/dfffffdg10/eg191/bdffff9g32/bffdg35/ddg11/dffffdg47/bf",
  "ffbg73/ddg17/dffdfbdfbbg83/dg25/effeg24/dg187/bg14/bffffffffddg13/bg38/dg12/dffffdffff",
  "ffffbg65/eg72/dg43/eg26/eg11/eg35/eg17/effedffdffdfeg38/adffffbffffffffbbg58/ebg14/dfe",
  "ffcdg26/9g19/ag24/dffdg49/cg17/efffdfaffbffffffbg11/dg18/"]

/-- Packed bitset 7 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask7 : Nat := sunMask% [
  "g149/affffffffde9affff5ffff6f6ffdfdag34/5efff632fff692fffff7ffff33fff6f3ffffb3ffdffeg1",
  "1/3ffffffffdf13ffd657g289/bfff3fefe6ffbf63g17/aefff6eg26/ef76efef76ffef73ffff7fffbff73",
  "fef7f2faffa3fbfffafffffffbfff3g163/e1ffffef6fffff5fffffdffff56fffefffffedg28/ef4g10/9d",
  "ffffdffffe9cffff9cg23/7g10/5fffffdg149/3ffafff6ffff3632fffe7efffefffffefefffffffff7f3g",
  "27/6feffffbfffffffff3f3fffbefaffffffffbffefffffffff7f7ffffffff3ff3ff7677ff9ffffefeefff",
  "fffffcff4g14/ef7effb77g21/df75fffbf7fffffffff57fffb1f5ffffffffe3f6g14/9f7dffffffff91f7",
  "ffcdedffffff6g15/6fefdf6f6f9fffffdf7g27/af6feg17/7fffffff8f6fffeg29/dfff7ffffffff3ffbf",
  "fffffff373aff7fefffffeeffbffbfeffffff77g21/ef7fafeb722g14/3ff7ffffffff3ffffeg13/7f3fff",
  "fffffbfb3fe7ff6fcdffeffffeffddffefcfffeffffeffdffcefcdfcg26/cfffefeffeefedffefddffffef",
  "fcffcdffefeffeffefffeg20/dffffcffcffebffffeffffff3733fffffffff7feffbfbafff7g27/eff7aff",
  "fffffe7f32fff7f7g13/ebfb7febffag22/33ff7777fefff6fff77fffddfefe747efffd7fffddg13/7g21/",
  "67fffff7ffe5f76fffffffedffeffd5fffe7f7ffedffefffffffff7f7ffffffffdf7ffe7676fb9g10/b15b",
  "ffffdfffffffffb9dbffffdfffb37g23/57ffff77fff9dffff5fffff5d7ffbf5fffbfffffbg24/9fffff7f",
  "7g16/c7ffcfccffdfefffafeaffcfcfffbfdg30/3fffff3ffffffffaff2ffffeg33/9ff1ffdfe4ffd5ffff",
  "ff6fffd55fefcfdfefd56fefedffeg31/ef4fffefffefef7feffd7g15/eg19/7g10/7fffffdefefc1ff6ff",
  "f6fff934fffc7ffefff4f6f89cfefcfefffbbg28/eb7f6fffffffdg11/bb7f7fa3ff7ff9ffefffffff9f7f",
  "7g14/76f6f8fffbg21/6eefafefafeffefff75g23/64effff7bfffffffff7fffa5d4afddffafe7f6g16/7d",
  "bg13/c566eg15/7f7ff745fff5457ffdddg34/55fffffffffd456fffff7ff5d77ffdefeff7f7fffdffefff",
  "ffffff7f7ffffffffdf5fff5756f9dff3fff77fffb7f7fff55ffddfdff9bffbfffddff9bff3g19/9f55fff",
  "bffbfd9593ffffffff9d13f99df3fffffffb9ffbg25/dd757fb7ff7fffffffbf7bffe76fefff6e6fafefff",
  "ff6effff7g33/e76befff7fffafeaefbfff6fa7fa7g15/7fffffffffb7ff7fe7ee6fffffffeffefffdfdg1",
  "4/effcg32/effeefeffeg14/efff6fedff6fffffffedffeg11/7ffffffffdfdffeffeef99g10/9d597fdf5",
  "5fff7f77ff9dg10/37f7g19/9f57fffffbffdf557fd7ff7fbfd1ff9bdf7g19/9fff7g13/d7f5ff95ff3fef",
  "efff9d6fffc76fffd56f7ff9efffdd6fff9bff3g19/afffbfebeffff77f3fdfffffa1ef3fc96fffe3ffffe",
  "g23/91ff3fdf7f7ff7ff7fffeffff3413fff5cfff7666ffbefafff5dfff3df3g21/4ceffbefafff45afff7",
  "g10/b6f6g22/dbffffffff7fffff7fffffdff6fffffffff776fffffffff4c6ffdceg10/5f7g21/4feffff6",
  "efff676ffd7fffffe66ffd4f6ffffeg16/7f7g15/757g146/dffeffffffff1537ff76ffff5ce6fffcaafff",
  "7ffff37f3g21/dfbffff32ff153bffffffff3efaffb6faffbf67ffbffafffffffff7f3ffffffff1f33ffde",
  "ff"]

/-- Packed bitset 8 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask8 : Nat := sunMask% [
  "g160/9bffffdfffffffffdfdbg34/dfffffbbg16/bg12/bg28/bg296/bg11/bffbg17/efffffeg26/effef",
  "feffeffeffbg14/efffffag17/bg456/bffbffffffffbfbbg64/bfffffffffbfbg15/bg35/9g16/effeg20",
  "/bg23/dffdg15/dg16/effeg14/9g12/bg34/dg71/efffffeg54/bfbbffffefffffefffbffbg38/bfabg14",
  "/bg11/bg29/bfbffffffffcdg16/cffffffffeg11/eg26/cfffffeffefffdffffddfffffffcffcdfffffff",
  "eg39/bg29/bffbg46/bbg61/eg17/eg83/eg41/bdg10/bdg16/bdg10/bg42/dfffffdg70/dfffffdg17/bg",
  "38/bg11/bg338/dg26/effag38/cg23/cffdffffffffeg59/dfffdfffffdfdg35/dfffffffffdfdfffffff",
  "ffdfffffdg46/bfffbffffffffbg16/bbffbfffffffbbg22/bffffffbffbffbfbbg11/bg14/bg34/bg17/e",
  "ffffffffeffaffffffffeg38/eg23/affag51/dfdg14/effcg32/effeffeffeg20/edg190/bfffbfffffff",
  "9fffffdfffffdg17/bg23/bg27/bfdg60/bf9fffffcfffffefffbffbg34/efffbffbffffdg63/dg25/efff",
  "dfeg41/eg21/dfffffffeg195/dg11/dfefffffefffffffffbg32/bffffbfffffffffbffbffffffffbffff",
  "ffffbg20/bfbfffffff"]

/-- Packed bitset 9 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask9 : Nat := sunMask% [
  "g149/afffffffffefaffff5ffff7f7ffffdag34/5efff632g16/3ffffefffffff3g26/df13fff65g578/e3",
  "ffffef7fffffdfffffdffff76fffffffffeg31/cg10/bdfffffffffebcfffffdg23/7g166/3ffafff7ffff",
  "fefafffefffffefffffefeg39/6feffffbfffffffff3f3ffffefeg11/efffffffff7g10/7ff3fffeffffdf",
  "fffeffeffffffffdff5g14/effeg29/5g15/dfffff7g11/7g16/dffdffffffffd5ffffcdfdg22/6fffff6f",
  "ffbg37/eg76/3ffbffffffffbfffff7feg14/eg33/afef722g14/7g11/bg29/bfbbfe7ff7g145/efffffeg",
  "19/7fffffffag34/7afffffffefffbg23/7fffffbg22/7bff7777fefff6fff7fffffffeg10/7g41/7fffff",
  "fffefffefffffffefffefff7ffff7f7ffefffefffffffff7g12/7ffefefffb9g12/dfffffdg11/dbffffdg",
  "30/7ffff77fffffffffdfffff7d7ffff5fffffffffbg24/9fffff7f7g16/dfffcfdcffdffffffffaffffdg",
  "36/bfffffbg11/2g38/9ff1ffffffffd7ffffff7fffdfdfefefdfefd76fffffffeg33/cfffefffefffffeg",
  "50/7ffffffeffff3ff6fff7fffdfcfffc7ffefff7f7fbfcfeg37/efffeg29/7g13/9f7g17/6fff8g25/6ef",
  "fffffffeg31/e6fffff7g14/afd6g11/7g34/66g21/7c5fffd457fffddg46/efeffffffff7d7fffdefeff7",
  "f7g16/7g16/5757fddff7g15/55ffddfdg10/ddffdg25/ddffffffffdddg11/d5fffddf7g37/dd7d7ff7ff",
  "7g23/7fffefffffeg41/efefffffffffefeffffffff7ff7g15/7g10/7fffff7ff7g14/dg19/cg35/effeff",
  "eg14/effffffdg10/eg26/dffeffeg146/9fffffefffff9fffffcf7fffff7fffffffffdg53/afffffff7ff",
  "fffffffeg23/9fffffdf7ffff7ff7g15/5ffff7f77fffffffffddg30/efffffefffdfeg50/7g11/dg24/4c",
  "ffffcg42/6ffffeffffdffffffe6fffdcg41/75g159/9dffff76ffff5ee7ffffbg34/dfbffff32ff9fbbff",
  "ffffff7ffefff6ffffbf77g15/7g10/1f33ffdeff"]

/-- Packed bitset 10 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask10 : Nat := sunMask% [
  "g149/eg11/affff7fffffffffdfdag34/deffff32g11/7ffff37fffffbffffb3fffffeg20/df13g295/bff",
  "fffeff6ffbg20/eg35/effeff6ffeffbg11/7ffefffffbg17/bg168/7g287/3ffbffffffffbffag17/eg11",
  "/7g29/effffbfffffffff3f3ffffffag11/eg20/7ff3ffffffffbffffeffeg26/effffff7g22/dffdfffbg",
  "11/7fffff3fdg26/dffdffffffffd3g106/eg48/7g11/bffaff7g11/bffbfeg33/afebf22g26/bg29/bfb3",
  "g157/efffffffffbg16/bag35/ag17/7g16/b7fffffbg22/73g11/6ffffffffdffeff7f7fffffffffdg14/",
  "7g43/efffeffdfffffff7ffffffeg20/df7ffffffffbdg11/dg16/bdfbg45/dg53/dg28/dg11/affaffcg4",
  "4/bg11/2g38/dff1g153/3ff7fffffffbbfffff7g10/bbg70/bg17/bg23/dg68/efffff7bg23/affff7g57",
  "/7f5fffffffffdfdg45/dffefffff7ff7f77ffdffeffff7g183/7ff7g14/7g62/eg20/7ff7g26/7g16/eff",
  "efffdg16/effcg35/effeffeg20/edg35/dfdfffffffff9g29/9g43/bg12/7ffff1fffbff7g43/bfff3fff",
  "ffffbg53/bfffbfeg17/efff3feg39/3ffffffff7ff7ffffffffbg17/bffbffffffff7g25/efffbffbffff",
  "fbg14/bff7g32/7g11/dg29/dfeg41/6g17/7fffdg260/bffff32ffffbfffffffff7ffaffbfffffbf77fff",
  "ffbg20/1f33ffffff"]

/-- Packed bitset 11 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask11 : Nat := sunMask% [
  "g161/effffdffffff7ffdfdg35/5effff76g11/7g11/7g23/7g307/bg11/bg56/7g11/bg38/bg456/3ffaf",
  "fffffff3ff2fffffeg23/bg29/effffbfffffffff3f3g18/eg32/dffffeffeg26/effefff7g22/dff5ffff",
  "f7fffffffff5g34/dffdg24/6g23/7fbg35/bfffeg17/7fffffffeg60/7ffaff7feg14/eg29/efffafeff2",
  "6g14/7ff7g13/eg35/cdffeffffefffdffefcffffffffeffdffdffeffeg26/efffefffffffedffefddffff",
  "fffdffcdffefffffffefffeg31/efffffeffffff7g20/bg35/affffffff7f3bfffff7g55/efff6g11/eg10",
  "/7g41/7fffff7ffe7ff6fffffffefffeg13/efffeg11/7g19/b9g10/b5g16/b9g10/b3g25/7fffff7fffff",
  "ffff5fffff5f7g14/bg53/dfffffdg56/3ffffffffbff3g195/3ff6g13/e7ffefffff7fbbffffefffffbbg",
  "28/ebffeg23/7g19/bfff7g19/8g26/effbfffffeffefff7g25/6fffff7g14/adf6ffddg65/7f5fffdf77g",
  "52/76fffff7ff5f7fffdffeg23/7g23/7g16/7g71/77g49/b7ff7fffffffbfffffe7ffeffffe7fbfffffff",
  "feg38/e7fbeg10/aefffff7g56/dg19/dg32/effeffeffeg18/7fedff7g187/b7ff3fefffff9dffffcffff",
  "ff7fffffdg10/bbffbg19/bfffbg11/3fdfffffe1ffbfcdg10/eg36/7ff7ffffffff7fffffffefffffefff",
  "bffbffffffff3ffbg22/eeffbffag47/bg20/dg14/6g10/cfffdg43/6effff76ffdfffffff66ffdg191/dg",
  "11/5ff7ffffffff5fe7g14/bffbg23/bffff7bff5f3bffffffff3ffbg29/3g18/"]

/-- Packed bitset 12 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask12 : Nat := sunMask% [
  "g146/dffag11/afffffafffffeffdf9ag34/deffff32g11/7ffff37fffffeffffb2fffffag20/df13g10/e",
  "ffaff6ffffffffaff6fffffdg14/dg32/3g20/effffffff6g14/dffdg14/dg149/bfffffaff6ffbbg19/ag",
  "32/affeffebf6ffeff3fff7fffffbf7ffe7ffffa3g16/bg18/7g149/7g23/7fefffffeg35/dg23/9g11/eg",
  "27/7f9g153/3ffbffffffffbffaffbffag11/eg11/6g29/eg14/bf3fff7ff6ff7f76ffbffeg11/7fffffff",
  "f7ff3fffffff99fdbf9ff5ffffffffa3febfd5fceffdf9fffbfffff7ffeg19/dffdbffbffbffffffff5fff",
  "ff9f1g11/aag13/9g11/d3f3g30/efdfffefdfffeg31/efff6fffff6g11/7fefff6fefffffeg29/dfff7g2",
  "0/bffaffbffbff7f6effbffbfebffbfffff6g19/efff2febf22g14/bg11/bfbffffffeg20/bfb3ff7ffffd",
  "dfdefdffdffffffffeg17/cdg28/cfffefefffeffdffefddffffedfdffcdffeg11/eg20/dffffdffffffbf",
  "fffeffffffbffbg13/ebfbag31/eg21/7fffffffe7ff6ffbfb6ffbffbg22/73ff7fffffffd6ffffffffdff",
  "efeff6effffceffdfdfffffffff7ff7g22/c6g19/edfceff5ffffeff66fffffeg11/7ffffffffdf5fff7ff",
  "ffbdg11/dffffbg11/bdf9fffffffff7g22/bffdfffff7fff5fffff5fffffff5g11/3g27/dfffff7fffff3",
  "g10/dfffffbbffffdfffffbffafffbg35/bfbfff3f3g11/2fff7g34/d7f5g299/cffbg20/eefefffeg31/e",
  "ffcfffff7bffff9ag10/4afefffefeff6eg16/dg11/9bg26/7f7fff7f7fffdfdfffffffff7g25/d7ffffff",
  "ffdf56fffff7ffdf77ff5ff6ff7f76g17/7ffffffffdfdfff7g148/b7ff7ffffeffffffffe7ffefffffefa",
  "g47/e7ffeg10/bffffffefa7fa6g26/7fffff7g10/effcfffdfffffff7ffffffffeffcg32/efffffeffeg2",
  "0/eg36/df5fffffffff9fdag11/affbffbfffffeff9f9ag11/eg26/bfbg17/9ffffffeg43/bfff3fbff7ff",
  "bffffffff7fffff7ffbfffbg31/bfffbg22/73fffff7ffff3g30/3ffffffff7fd7ffffcfffbg11/7fefffb",
  "f8bffffffff7g25/e3g10/93fffff7ffffffff7ff7ffffe7g26/7g11/dfe6ffffeffffffeffff6effff6ef",
  "fdfeg12/6g28/6effff77g11/6ffdff6ffffeeg17/7g175/ddg11/5feef8ffebfeffffff7ff6g19/affebf",
  "fff22fcff36fffffffe9ffafe7ff6fabf66ffbffbfffffff9g12/1f33fdffff"]

/-- Packed bitset 13 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask13 : Nat := sunMask% [
  "g280/bg11/eg14/effeg20/dg77/dg173/bfffffbbg52/effeffffffffeg41/bg302/bg165/bg95/bg35/d",
  "ffff9g11/effeg15/bg28/dg24/dg28/9g14/bg110/eg54/bg23/bg65/bg31/bfffffffffdffffdg11/eg1",
  "7/ddg28/cg12/dg11/dg65/bg143/dffffeffeg47/eg23/effffffffeg42/dg577/effbg59/effeg23/eg1",
  "41/dg353/dg52/eg233/bg144/bg55/eg374/dg53/eg11/dg23/ag17/9g14/bfffffff"]

/-- Packed bitset 14 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask14 : Nat := sunMask% [
  "g146/dg29/df9g35/dfffffbg17/3g11/bg27/df1g302/aff6ffbg20/ag35/effeff6ffeffbg11/7g26/bg",
  "456/7g11/bg77/bf3g15/bg23/7g11/bffffbff7ffffffffbg12/dfffffbfffff7g22/dffdfffbg11/7fff",
  "ffbfdg11/eg14/9g11/d7f7g110/eg54/bg17/bffffebg34/ebf2g15/bg11/bg31/bg158/effffffbg16/e",
  "bfbg69/bfbfffbg25/7g29/7fffffffffdg58/effefffdffffeff6g27/df7fffffffffdg16/bg11/bdfbg3",
  "2/bffdfffffffffdg13/dg39/dg43/eg47/bg11/ag38/dffdg299/eg26/eg38/cfffff7g26/eff6g17/dg1",
  "1/dg39/dfdg35/dfffffffffdg13/7fffdg37/dg302/effefffdg16/effcg38/effeg59/dg39/9g43/bg17",
  "/9g62/bg53/bg78/7fdfffffefffbg29/7g25/eg63/7g19/eg21/dg43/eg21/dfffffffeg212/affeffeg2",
  "9/bffffffff2ffeffbffffffffebg10/ebf6fffbg10/bg12/5f3fffffff"]

/-- Packed bitset 15 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask15 : Nat := sunMask% [
  "g280/bg302/bff7g59/eg50/bg302/bg153/7g107/bg23/7g11/bg35/bfffff7g22/dg18/7g34/9g12/7f7",
  "g110/eg54/bg23/bg65/bg31/bg339/7g58/eg32/7g153/3g433/effbg62/eg32/eg32/bg453/dg121/7g1",
  "64/bg132/7g11/bg29/7g25/eg63/7g334/eg32/effffffffdg23/eg17/9g14/bffdffff"]

/-- Packed bitset 16 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask16 : Nat := sunMask% [
  "g149/bg11/bg52/dfffffbbg16/bg11/bbg28/bg296/bfffffbfffffbg53/effeffeffeffeg17/efffffag",
  "17/bg456/bffbffffffffbffbg74/bfbg15/bg35/dffff9g11/effeffddfcfffffffffbg28/dffdg15/dff",
  "fff9fdg11/eg14/9g12/bg34/dg71/efffffeg54/bffbg20/bffbg32/bfbbg14/bg11/bg29/bfbffffffff",
  "ddffffdffdffffffffeg17/ddg28/cfffffeffffffdfffffdg10/cg60/bffbg145/effefffffeg41/eg23/",
  "effffffffeffeg38/bdg11/dg55/dfffffffffdfffffdfffffffdg143/bg365/eg41/cffffffbffffdg11/",
  "cbfeg26/dg89/dfffffffffdfdfffffffffdfffffdg190/bg101/bffbg47/dfffdg52/efffffeffeg20/eg",
  "122/bg17/9g50/bg11/bg53/bg38/bg51/bg13/eg41/eg11/dg63/dg19/efffffeg47/eg21/dfffffffeg1",
  "95/dg11/dfeg38/bg11/eg12/bffbfefffffabfffffbffbfffffffbg12/bfbfffffff"]

/-- Packed bitset 17 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask17 : Nat := sunMask% [
  "g158/dg20/dg11/dg20/dg17/dffdg14/dg20/dg37/cg53/ag23/dg11/ag11/9g167/bg12/bfbg15/9ffff",
  "fffeg26/effeffabfeffeffbg14/edffffadffffeg11/bg189/dg11/dg41/bfffffbg11/9fffffdg23/dg1",
  "64/bffbffffffffbffbg14/bffbffbffffffffbg32/bffbffffffffbg53/9ffffdg11/effeg20/bbg22/df",
  "fffffbg11/dg16/effeg14/9g27/dfffffdfffffffdfffdfdfffdfffffdg31/bg29/efffffefffffeg50/b",
  "bffffeg12/bg40/abg35/bg31/89ff9fffffdff9ffbfcffefffdfedf9bffdfabfebg25/adffffaffabfedf",
  "fffddfffffffeffeffffffdfaffefffbg32/bffbg23/dff9ff9ffffbg39/bfbbfffffdffffffffdffdffdg",
  "20/bg19/eg17/effefffffeg41/eg23/effffffffeffeffeg35/99g11/dffffdg11/99ffffbfffffbbg23/",
  "dg16/ddfffffdffffddffffbfffffbg53/dg60/bfbfffffffffbfbg338/9g12/dg16/9dffffafffff9g42/",
  "dg10/cdg10/eg179/9dff9fdg15/dfddffffbbff9ffffbbf9bff9g19/9dfffffbfbbfd9fbbffffffff9fbb",
  "fdg11/bfffbg31/bfffbfffffdffdfbffcffeffdffeffbdffffbffag26/ddfeffffffffcdfbbfffffdffff",
  "fffddffdfadfabg13/bfffbg29/dffdg17/dg14/dg19/effeffeffeg18/dfedffdg187/bbg16/dfffffddf",
  "ffff9g10/bbg22/bg11/dfffffdffffff9ffffddfffff9g44/dffffffffbffffffffdffffefffbff9ffffb",
  "bffbffbg22/efffbffbffffbffffffdg11/dfffffbg17/bg19/edg11/bfbffeffefffffefffdg10/bbffbg",
  "19/adffffabfabfeffbbffdffdffffaffedffdfbdfebg182/dffffffffdffdg11/dfedfffffdffffffffbf",
  "fbg20/dffffffffbffffbbffffffffbffbfffffdffbfbffffffbg11/9g18/"]

/-- Packed bitset 18 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask18 : Nat := sunMask% [
  "g361/ag230/bg23/eg63/dg476/bg11/bg29/bg98/dffffdg11/effeg20/bg23/dg18/dg19/eg104/bg29/",
  "eg62/bbg58/bbg68/dffdfffffdg14/dffdg38/dffffeffffffdg16/effffffdg44/bg34/bg57/dffdffdg",
  "40/eg26/eg77/eg38/bg41/bg24/dg17/dfffffdfffffdg139/bg374/bfffffbg42/dg202/bdffffdg32/b",
  "ff9g23/9dfffffffbfffdg11/dfbffdg47/bfffbfffffdg25/bg29/ddg11/dg17/dffdffdfbbg47/dg35/d",
  "g25/effeg24/dg211/ddg65/dffffdffffffdg67/eg12/bg59/dfffffbg37/eg26/eg39/dfffffffeg20/e",
  "dffdffffeg192/dg56/dffffffffbg17/bfffffdg23/bg18/"]

/-- Packed bitset 19 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask19 : Nat := sunMask% [
  "g158/dg20/dg32/dg20/dg343/bg12/bg17/9fffffffeg26/effffffbfffffffbg14/edg10/eg468/bffbf",
  "fffffffbffbg29/bg35/bffffffffbg53/dg64/dg18/dg82/dg41/bg29/eg63/bffffeg12/bg109/cdffdf",
  "fffffffdffffcffffffffedfdfffdfeffeg26/edg11/dffffddg10/eg11/eg36/bg26/dff9ff9ffffbg41/",
  "bbfffffdg35/bg19/eg107/eg35/b9g11/dg17/bg10/bbg23/dg17/dfffffdfffffdg10/bg53/dg62/bg11",
  "/bg338/9g29/9dffffeg251/9dff9g17/dfddffffbbff9fffffff9bff9g19/9dfffffbffbff9g11/9ffbfd",
  "g47/bg17/effffffffeffbfffffbffag41/bg75/dg17/dg14/dg19/efffffeffeg18/dfedffdg205/dffff",
  "fddfffffdg52/dffffffdffffddg68/dffffefffbff9fffffbffbg29/bffbg11/dg35/bg20/dg19/efffff",
  "efffdg35/dg20/dffffffffdffdg188/dg11/dg11/dffdfffffdffffffffbffbg20/dffffffffbfffffbff",
  "ffffffbffbg29/bg18/"]

/-- Packed bitset 20 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask20 : Nat := sunMask% [
  "g158/dg53/dg56/dg37/cg53/eg47/9g167/bg12/bfbg23/eg26/effefffbffffeg17/efffffag17/bg456",
  "/bffbffffffffbffbg74/bg53/9g16/effeg44/dg18/dg16/effeg14/9g27/dg13/dfffdfdfffdg37/bg29",
  "/efffffeg56/bbffffeg53/abg35/bg32/dffdg13/cffffffffeg11/eg26/edffffeffeffedfffffdg10/e",
  "ffffffffeg77/bg48/dffffffffdffdg43/eg26/eg41/eg23/effffffffeffeg38/b9g11/dg53/dg17/dff",
  "fffdg70/dg74/bg374/bg60/dg190/bfffbg34/bg26/bffffffbfbbg14/bfbbg17/bg31/bg35/bg65/bffb",
  "g51/dg32/dg19/effeffeffeg21/dffdg187/bg17/dfffffddg40/bg11/dg12/9ffffddfffffbg53/bffff",
  "ffffdffffeg12/bg28/eg18/dg11/dfffffbg17/bg19/edg16/effefffffeg38/edfffffffeg12/dffffef",
  "fedffdffffeg195/dg11/dfedg38/dffffffffbg14/bffbffffffffbffffffffbg11/9g18/"]

/-- Packed bitset 21 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask21 : Nat := sunMask% [
  "g361/ag230/bg15/dfffffffeg32/bffffffffbg14/eg213/dg11/dg65/dg191/bg11/bg17/bg11/bg98/d",
  "g16/effeg20/bg42/dg19/eg104/bg29/eg62/bbffffeg12/bg109/bdff9g13/dfffffffffdf9fffdfbfff",
  "bg25/edg11/dg16/effffffffbg42/bg26/dffbg62/dffdg23/bg19/eg26/eg116/bg17/dg17/bfffffbg2",
  "4/dg17/dg10/ddg64/dg62/bg11/bg368/bdffffbfffffdg245/bdff9g17/dffdffffbfff9fffffff9fff9",
  "g29/bffdg11/dffbfdg47/bg14/bffffffffdffffffdffffbffbg26/ddg11/dg16/ddfffffffbbg17/bg65",
  "/dg19/efffffeffeg24/dg205/dfffffddg70/dg69/dffffeffffff9ffffbbg40/bg24/bg64/efffdg35/d",
  "ffffffffbffffbg11/bfffdffdffffebg324/"]

/-- Packed bitset 22 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask22 : Nat := sunMask% [
  "g144/9f9a8a3f2b3g13/3f2a269f8ac85fdf449f1b1f3f4a545f4ef5ffffff3ffe2a1f4a801f1b119ffa8f",
  "9f0a2c3f3e2f5f8a00bffaaf5f0e201f0ea29f0a161f1b111f0b0f9ffb9fbefbafbafeef9ef89fbafc8f9a",
  "f8cfdffccf9bf99f9bf8cf9bf8ffffffffbafaef9af88fffffdf9bf88f9af88f9ffd9f9afa8ffafeffdbfd",
  "bfdbfe8fbaf89f9af88f9af98ff6eef677ffff76eef657ddfd56ccffdfecfc57ddf5f7ddffffffff56cff5",
  "ffffff76ffff56ccfe5fddf5deccffd6cfffdfdff5d6cef476fefe5fddf55fcef656cef4f6fef75fddf4g1",
  "44/1808123efb3f322a223008b8322a32d888c854cd44111f7ff04f441008f1ffffff74fc4e1008a859191",
  "fbaeaafbf0c0c1f0f04ffffffbaeaaa5f0cf41f0f82100c151119111f1951f04802376b2f327b2ff059181",
  "0f800ffffffd4cd46115f1fffffff326ff3ffffff30fc4a1048801f591198c88f95480d5f4c44baeaaa32f",
  "afa504c20314e8210c81498d888dfcdcc1f1f02363f2f72ff3f101f18141f00ffffff54df6f151f1f107f6",
  "6101ff5ffffff32ff0a1f1f81193f1998dfaf941ffc1f1fc4101ff0baffee545f64111f82b89fdc301f001",
  "83f00104822f66b2f3f6a22104838bfc80098f8c8d4ec4f91f91f104846124af1ffffff30f8fb505880195",
  "9f5d9d9bf98488dfffc8c745e44776e6e504c22194e8a115915327a2298c980df4f4e766f6f7f6f6656cf5",
  "c76ff66feefee5fcf45775fdf564f44decfffffffff76ff5e566fc45f5f55fecfeff66f6e5f5fff565f44f",
  "eefeeg12/565f54dedfff5e4f4c9a8cff3e3fff362eff520cff5e5cffffffff5fccffff1fff326eff120cg",
  "14/120cfffffffffefeffffffff3f2eff120eff3a6eff522cg14/9addff9f8dff9cc88bfeebafbeeaaf9dc",
  "8999cc8c99cc8ffdccccd9dd99f9cc8cddcccfdffffffbcf88b9cd8999dd9f99dd99ffddbbdffffff9fdb9",
  "9bfeeabfcccb99dce8bbcc89d9ed8899cc989f54e46ff6b2ff22f2ff00818f00a08faaaeaf4cc45f73b3ff",
  "2fa66ff08f1fffffff0ff2af119d1ff5d55f8c88ff0f84dff0c06f00af0f26a2ff88ca8f14e82f00814f21",
  "900ff0980102a4fbfbfbf32aa221008181f2804f88fc8d4cc441f193ff048441408f1fffffff0f80e98498",
  "0191f11f8c88f90180c5f0c04110af2326e2a504c3f554ed610081414f808180d06766e6f766fff7f6e66f",
  "6ff7e76ee66ffeeee7eef66ffffff766e66777ff7ffffff77ff7fffffff7fff77feeeefff6e6eff6e6f766",
  "e66766e6f766e66f76ef676fe76767e667e6f661119ff3f3bff733bf35159f99999f99fd9f9f5ddf51119f",
  "f1959f5111ff3fffffff3fffb1119f9191ff1b9dbff9119ff1f1ff5ffffff337bfb531df5ffffff1119f55",
  "119f11959f1326a32366fff7f6e66ffffff326aa2f8c8c85fcc44f9591ff0484454fcf5ffffffbcf89e104",
  "9903959f998c8ff98cf8d1f4c24f5fa00326a2a504d209fcffa1f4c14105800ffffff502862762b6f7f2b6",
  "250a8f85139f1faafea54ec6f557d7ff46c64546cf5fffffff0f8ea722fe25f397dd9fffff0286fdfacec5",
  "22a627f6aea546c6f732ef254f8745f3b68dfe9e83028f236fbffffffff1008f8180af099a8f877fff7111",
  "9ff1058f63028f1ffffff30fcfaffffff1919f1dcccff9808fffffcf411fbf17f6afa580cf0110efafffff",
  "f32baf21f09f0f26a22g12/322a3a332a22ffffff76eef6333b3f326f66322af7fffffff2faaa322aea3b3",
  "b33baebafffffff3f2f26326af2326a2a733f3b332fa23a2f36f23f223f2b22fffffff6ff6ff6fe6ffcdcf",
  "cf01c80f89cc8ffddfdf11d1ff2fe76g13/8ff8af45dcffb3f3bfefeeff11c0cff1c64f45e44f37f7bffff",
  "fff11ea3f45c56f01c81f81d0fd44c57f66f7ff6eefff44c5ddccc55dccefdd4fc57d55d5fd64fd5d44cf5",
  "fffffff5fd5fdcecdddd5dffdcccdfffffffdf5d55fffffff66e7fd44c7fddcedfd46c75fffe77dc4dd532",
  "2a32362b3g13/722f32faeaff76fe76ffffff326f76322af3fffffff2ff3f3b3bb33f7b33bfffbfb2fa3ef",
  "fffff3f2f32326a3a722e32776efebaaabe3f3a723a2b3610fc0f362f2f7f7f77105c19300c81baaeeb54d",
  "c45151f1f164c45100ef5ffffff31fd1b989c89ffffffbaeeaf948f2dffffff928e013a6efb500d21110e8",
  "bf84d3550fc113a2f2398c88a36fbff326a22f45818104c2098cafc54cc64ffffff30484411f8f1g12/10f",
  "98819599198c88ff0480c1f5c04504a04f6fe6effffff114e82104835545c44184d00b62affbeabff3f2af",
  "f36fag14/76eeff373bff366aff362fffffffff36ffff7f3bff3f3bffbfeaffb66affbf3eff362aff36faf",
  "f776effb72fff366aff3f3fff3e2bff554c56f66f7ff66e76dfccde544c54dccffd55fc54555ddf544f745",
  "44cf5ffffff74fcde544cd65d5d5dffffffd64c5f5f4c545d4ef476fe7e544c745f4ed6544c5654fe555cc",
  "d54511f3fffffff766f6672af3f500f14d88fcc54cf4471ff1f51ff44500ff5ffffff70ff0e500fc47f3f3",
  "7dacf8fd44f4c5f0f04500f0c766f6ed88facd98f9ed88fbcdf9fac5c4f4432fa2f36fb2f3afa2232fa3a3",
  "6fffebbfafafefeeef3fbbf32fa66b6faf3ffffff3ffafa32faff3bfbffbafaafb2fa2e3ffe2632fb2232f",
  "f2a72fe2f33fea232fa36b2faef3afbb298988a3e2b2f3a2a2218081a191933998afa5ccd46ffffff5848c",
  "61c08f3ffffff38f80a580a82191f1bffffff9c0f0e1f0c0f180a023a6b2bd88caa990e82ffffff789f229",
  "a898f"]

/-- Packed bitset 23 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask23 : Nat := sunMask% [
  "g144/9f8a8a3f2b2g13/3f2a229f8ac85fce441f1b1f1f4a445f4ef5ffffff3ffa0a1f0a801f1b119fca8f",
  "9f0a0c3f2e2f1f0a00bfeaaf5f0e201f0e821f0a141f1b111f0b0f9bf99fbefbafbafaaf9af89f9af88f9a",
  "f8cfdefccf9bf99f9af8cf9af8ffffffffbafaaf9af88fdffddf9af88f9af88f9ffd9f9afa8fbafaffdbfd",
  "bf9bfe8f9af89f9af88f9af98f76eef677ffff76eef657ddfd56ccffdeccfc57ddf557ddffffffff56ccf5",
  "ffffff76fcfe56ccf45fddf5deccffd6ccff5fddf556cef476eefe57ddf557cef656ccf476fef65ecdf4g1",
  "44/10080236fb2f322a22100818322a229888c854cc4411191ff04f441008f1ffffff74fc4e10088019191",
  "fbaeaaf9f080c1f0c04ffffffbaeaaa5f0cf01f0e82100814111911191911f04802366b2f326a2ff048181",
  "0f800ffffff54cc4411591fffffff326af3ffffff30f80a10488019591198c88f90480c5f4c44baeaaa326",
  "afa504c20114e8210481498d888dccdcc1f1f02363f2f323f2f101f18101f00ffffff54df4f111f1f105f4",
  "4101ff1ffffff30ff0a1f1f80191f1198df8f901ffc1f1f04101ff0baffaa545f64111f82989f9c101f001",
  "81f00104802366b2f3f6a221048181f480098c8c854cc4f11591f1048441048f1ffffff30f8fa104880195",
  "9f199d99f90480c9fcc8c544e44766e6e504c20114e82115915327a22184900564f46766f6f766f66564f5",
  "c766f66feefee56cf44575f5f564f44decffdffffff76ff4e564fc45f5f55decfcff66f6e5f5fff564f44f",
  "eefeeg12/564f54dedfff5e4f449a8cff362fff322eff120cff564cffffffff56ccfff31dff326eff120cg",
  "14/120cfffffffffeeeffffffff3f2eff120eff326eff520cg14/9a9cff9a8dff9cc88bbeebafbeeaab9cc",
  "8999cc8899cc8ffdccccd9dd99f9cc8cddcccfdffffffbcf88b9cc8899dd9f99dd99f9dd99dffffff9ddb9",
  "9beeaabdccca99dce8b9cc89d9cd8899cc989f44c46f62b2ff22a2ff00818f00800faaaeaf4cc44f33b3ff",
  "26a66ff08f1fffffff0ff0af11991fd5d55f8c88ff0f80cff0c04f00af0f26a2ff88ca8f10e82f00814f01",
  "800ff090010080fbfbbbf322a221008181f0800988fc854cc441f191ff048441008f1ffffff30f80a10088",
  "019191198c88f90080c1f0c04100af0326a2a500c2f554ec610081410f800180900766e6f766fff766e667",
  "66e7e766e66feeeee76ee66ffffff766e66777ff7ffffff77ff7fffffff7f7f77feeeeff66e6e7f6e6f766",
  "e66766e6e766e66776ee6766e76767e667e6f661119ff373bff333bf31119f99999f99999f955ddf51119f",
  "f1159f51119f1ffffff33fbfb1119f11919f199d9ff9119fd1f1df5ffffff337bfb511df1ffffff1119f51",
  "119f11919f1326a22366bff766e66ffffff326a2298c8c85fcc44f1591ff0484454fcf5ffffffb8f88a104",
  "8801959f198c8ff98cf8c1f4c04f0fa00326a2a504c2099cefa1f4814105800ffffff502862762b6f7f2a6",
  "2502878513971faaaea54ec6f557d7f506864546cf5ffffff70f86a722ae2593971d9f9ffd0286fdfacec5",
  "02a607f6a6a546c6f732ee250f8745f3860dfa9e81008f236fbffffffff1008f81008f09888f877fff7111",
  "9ff1048f41008f1ffffff30f8faffffff1919f1dcccff9008fffffcf411fbf13f6afa500cf0110ef2fffff",
  "f323af21f09f0322a22g12/322a3a322a22ffffff76eef6333b3f326a66322af3ffffff32fa2a322aa23b3",
  "b33baeaafffffff3f2e26322af2326a2a733f33332ea2322f36323f223a2b22fffffff63f2ff67e6ffcdcd",
  "cf01c00f89cc8f5ddf5f11d1ff27e66g13/8fc8af45ccffb3f33fefeeff01c0cff1c04f45e44f37f3bffff",
  "fff11e82f45c54f01c00f81d0fd44c57f66f7ff66e77d44c5dd44c55dcccddd4cc55d55d5fd44c55d44cf5",
  "fffffff5fd5fdcccdddd5dffdcccdfffffffdf5d55fffffff66e7fd44c7fddcedfd44c55f67e77dc4d5532",
  "2a32362b3g13/322a32baaaff76ee76ffffff326a76322af3ffffff32fa3f333bb33b3b33bbfbbfb2fa3ef",
  "fffff3f2f32326a3a722e32776ef6baaabe3f3a323a2b3210fc0f362f2f777f77100c19100c01baaeeb54c",
  "c45111d1f104c45100cf1ffffff31fd1b988c89ffffffbaeeaf900c0dffffff100e01326efb500c21110e8",
  "3f00c1510fc013a2f2398c88a366bff326a22f0481810480098c8f854cc44ffffff10484410f8f1g12/10f",
  "88019591198c88f90480c1f4c04104a00766e6effffff114e82104814545c44184900362affbeabff362af",
  "f36fag14/76eeff373bff366aff362affffffff36faff373bff3f3bffbeeaffb62aff3f2eff362aff366af",
  "f762eff372eff362aff363fff3e2bff544c56766f7f766e76dcccdc544c54dcccdc54cc54555d5f544c545",
  "44cf5ffffff74fc5e544cd45d5d55ffffffd44c5f5f4c54544ef4766e7e544c74554ed6544c54545c545c4",
  "d54511f17ffffff766f66722f3e500f04d88fcc54cf4451ff1f50ff44500ff5ffffff70ff0e500f847b3f3",
  "7d8cf8fd44f4c5f0f04500f04766f6ed88facd98f8ed88f9cdf9f8c5c4f4432fa2f36fb2f32fa2232fa3a3",
  "2faf2bafaeafefeee33fb3f32fa6632faf3ffffff3ffafa32faff3bfbffbafaafb2fa2e3ffe2632fa2232f",
  "f2a72fe2f33fea232fa3632fa2f3afb2298888a3e2b2f3a2a2218081a1919139888fa5ccc46ffffff18484",
  "61808f3ffffff38f80a180882191913ffffff980f0e1f0c0f180a023a6a2ad88caa190e82ffffff181f029",
  "8898f"]

/-- Packed bitset 24 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask24 : Nat := sunMask% [
  "g144/9f9a8a3f2b3g13/3f2a269f8ac85fdf441f1b1f3f4a545f4ef5ffffff3ffe2a1f4a801f1b119ffa8f",
  "9f0a2c3f3e2f1f0a00bffaaf5f0e201f0ea21f0a161f1b111f0b0f9ffb9fbefbafbafeef9ef89fbafc8f9a",
  "f8cfdffccf9bf99f9bf8cf9bf8ffffffffbafaef9af88fffffdf9bf88f9af88f9ffd9f9afa8fbafeffdbfd",
  "bf9bfe8fbaf89f9af88f9af98ff6eef677ffff76eef657ddfd56ccffdfecfc57ddf5f7ddffffffff56cff5",
  "ffffff76ffff56ccf65fddf5deccffd6cfff5fdff556cef476fefe57ddf55fcef656cef4f6fef75fddf4g1",
  "44/10081236fb3f322a22300838322a329888c854cd44111f7ff04f441008f1ffffff74fc4e1008a019191",
  "fbaeaafbf0c0c1f0f04ffffffbaeaaa5f0cf41f0f82100c151119111f1951f04802376b2f327b2ff059181",
  "0f800ffffff54cd46115f1fffffff326ff3ffffff30fc4a1048801f591198c88f95480d5f4c44baeaaa32f",
  "afa504c20314e8210481498d888dfcdcc1f1f02363f2f32ff3f101f18141f00ffffff54df6f151f1f107f6",
  "6101ff5ffffff32ff0a1f1f81193f1198dfaf941ffc1f1f44101ff0baffee545f64111f82b89fdc301f001",
  "83f00104822f66b2f3f6a221048383f480098f8c854ec4f11f91f104846124af1ffffff30f8fb105880195",
  "9f599d9bf90480dfffc8c745e44776e6e504c22114e82115915327a221849005f4f46766f6f7f6f66564f5",
  "c76ff66feefee5fcf45775f5f564f44decfffffffff76ff5e566fc45f5f55fecfeff66f6e5f5fff565f44f",
  "eefeeg12/565f54dedfff5e4f449a8cff363fff362eff120cff565cffffffff5fccffff1fff326eff120cg",
  "14/120cfffffffffefeffffffff3f2eff120eff326eff522cg14/9addff9f8dff9cc88bfeebafbeeaaf9dc",
  "8999cc8c99cc8ffdccccd9dd99f9cc8cddcccfdffffffbcf88b9cd8999dd9f99dd99ffddbbdffffff9fdb9",
  "9bfeeabfcccb99dce8bbcc89d9ed8899cc989f54e46ff6b2ff22f2ff00818f00a00faaaeaf4cc45f73b3ff",
  "2fa66ff08f1fffffff0ff2af119d1ff5d55f8c88ff0f84dff0c06f00af0f26a2ff88ca8f14e82f00814f21",
  "900ff0900102a4fbfbfbf322a221008181f2804f88fc854cc441f193ff048441408f1fffffff0f80e10498",
  "0191f11b8c88f90180c1f0c04110af2326e2a504c3f554ed610081414f800180d06766e6f766fff7f6e66f",
  "6ff7e766e66ffeeee76ef66ffffff766e66777ff7ffffff77ff7fffffff7f7f77feeeefff6e6e7f6e6f766",
  "e66766e6f766e66776ef676fe76767e667e6f661119ff373bff333bf31159f99999f99fd9f9f5ddf51119f",
  "f1159f5111ff3fffffff3fffb1119f1191ff1b9dbff9119ff1f1ff5ffffff337bfb531df5ffffff1119f51",
  "119f11959f1326a32366fff7f6e66ffffff326a22f8c8c85fcc44f1591ff0484454fcf5ffffffbcf89e104",
  "9903959f198c8ff98cf8d1f4c24f5fa00326a2a504d209fcffa1f4c14105800ffffff502862762b6f7f2b6",
  "25028f85139f1faafea54ec6f557d7ff46c64546cf5fffffff0f86a722fe25f3975d9fffff0286fdfacec5",
  "22a627f6a6a546c6f732ef254f8745f3b60dfe9e83028f236fbffffffff1008f8100af099a8f877fff7111",
  "9ff1058f63028f1ffffff30fcfaffffff1919f1dcccff9008fffffcf411fbf13f6afa500cf0110ef2fffff",
  "f323af21f09f0f26a22g12/322a3a332a22ffffff76eef6333b3f326f66322af7fffffff2fa2a322ae23b3",
  "b33baebafffffff3f2f26326af2326a2a733f33332fa2322f36f23f223f2b22fffffff6ff6ff67e6ffcdcf",
  "cf01c00f89cc8ffddf5f11d1ff2fe76g13/8ff8af45dcffb3f33fefeeff11c0cff1c64f45e44f37f7bffff",
  "fff11ea3f45c56f01c01f81d0fd44c57f66f7ff66efff44c5dd44c55dccefdd4fc57d55d5fd64f55d44cf5",
  "fffffff5fd5fdcecdddd5dffdcccdfffffffdf5d55fffffff66e7fd44c7fddcedfd46c75fffe77dc4d5532",
  "2a32362b3g13/322f32baeaff76fe76ffffff326f76322af3fffffff2ff3f333bb33f7b33bfffbfb2fa3ef",
  "fffff3f2f32326a3a722e32776ef6baaabe3f3a723a2b3610fc0f362f2f7f7f77105c19300c01baaeeb54d",
  "c45151f1f164c45100ef5ffffff31fd1b989c89ffffffbaeeaf940f2dffffff120e01326efb500d21110e8",
  "3f04d3510fc113a2f2398c88a36fbff326a22f45818104c2098cafc54cc64ffffff30484411f8f1g12/10f",
  "98019591198c88ff0480c1f5c04104a04f6fe6effffff114e82104835545c44184d00362affbeabff3f2af",
  "f36fag14/76eeff373bff366aff362fffffffff36ffff3f3bff3f3bffbfeaffb66aff3f3eff362aff36faf",
  "f776eff372fff366aff3f3fff3e2bff554c56766f7f766e76dfccde544c54dccffd55fc54555d5f544f745",
  "44cf5ffffff74fc5e544cd65d5d55ffffffd64c5f5f4c54554ef476fe7e544c745f4ed6544c5654fe555c4",
  "d54511f3fffffff766f66722f3f500f14d88fcc54cf4471ff1f51ff44500ff5ffffff70ff0e500fc47f3f3",
  "7dacf8fd44f4c5f0f04500f04766f6ed88facd98f9ed88fbcdf9fac5c4f4432fa2f36fb2f32fa2232fa3a3",
  "6fff6bbfafafefeeef3fb3f32fa6636faf3ffffff3ffafa32faff3bfbffbafaafb2fa2e3ffe2632fb2232f",
  "f2a72fe2f33fea232fa3632fa6f3afb3298988a3e2b2f3a2a2218081a191933998afa5ccd46ffffff18484",
  "61c08f3ffffff38f80a180a82191f13ffffff9c0f0e1f0c0f180a023a6b2bd88caa190e82ffffff781f229",
  "a898f"]

/-- Packed bitset 25 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask25 : Nat := sunMask% [
  "g144/bf9efag18/bfffbebfffcaffffffbf9fbfbfdedffffeffffffffbffeaabffeaafffffffffedfffffb",
  "fffbeffffffbbbfffafffdffebf9eaabf9f9eff9f9bffffdg434/9dffbfffffffafefafefcfffafffafbfc",
  "fafcfdg13/ef8fcg11/dfefefefff9fdfffefeffffdcffffdffefffffffbfffbffdcfeffdffaf8ddfff9df",
  "fbfffffff8ddfffffffffafffffeddg15/cdg16/ag13/cg10/ddfffedffffddcffffdcfffbg11/edcfffff",
  "eg22/dffeg19/cdfcefffffffcdfefffdfffffffeefcg23/dffdffcdffffcdfffffdffefffffffeffeffef",
  "ffffddfcffcdfdefddfdffcffcebffefafffffffffefabffebbbfffaffffeeeffffffbfffbfbffeeebffeg",
  "17/eaabg14/eaffffefeg10/eefffffebffeafbfffbg15/dffffeffeg11/dg15/dfeg14/eg14/dffeffeff",
  "ffffffedffffeffeg14/effeg14/edfdfffdffffeffdfbbfcfffefffffefffffafefffedg11/ddffffdfff",
  "bffefffefcg27/eg13/efffbg11/efcg16/ddfffffffffddcfbfeffefffffffffde9bfedffbfffdfffcdcc",
  "fffdfbfffdfcffcfcg11/e8bfefebbfddffbg10/bg12/bffffaffcdcfffddf9bfeffffffdd9bfeg148/bef",
  "fffbffffffefffabfffbbbfffaeffffeaffffefbg11/beg14/aebeffaabfffbbfeffbg18/bbfffabfeg10/",
  "beffbeffffbbffffeefefefffefffffffffefefffefefffefffefefeg55/efeg13/efffffefefefffefeff",
  "fffefffffffefffef99dffbfbffffbfffffbfdffffffffbg11/bbdfffbfddffb9g16/bfffffb99ffff9dff",
  "ff99dffbg11/bbfffffffdffffffffb99dffff9ffffdfffffafefabefffffffefeffffffbaffaafbfccaff",
  "fffffbffbffffccefdfcffffffffbffcfeffffbfb9fffbf8fefff8ffafbffeg15/cfdfeffffffbffdfef9f",
  "f9bg16/effffffefefcfefdffffffffeefffceg10/ceffcfcg11/ceeffffeefffdfffdfffffcfdeg20/efc",
  "fffffefefcfdfeg10/eebfbffebeg11/afffeb8dffebbfcfeffffffffdfffbffcfebffcffffffffbffffeg",
  "13/cdefff89efffffcfefbg12/dcfeb9befeg17/efafefag13/efefebbffaafffffffeffffbfbfbffffffe",
  "bafeg11/eaabeffeabbbfbbbaffbfffffffbfbffeffffffbbffbbg12/babfbeg10/eeg20/dfffffdf8afff",
  "fdbg44/bfbbffffffff9faeffbffeg11/bffffffff9ffbffdfdeff9fffffffcffddcg11/effffdcdffddfd",
  "ffffefffffcdfffdfffffdfdffdfcg11/ddffffeffffddfffddfdfffffffffddg15/dddfffdfedffdg11/d",
  "ffdfbabefebebg16/affbefbfefffffeg13/ebag14/bfffffbfbfffbfbfffbffafebeffffffbfffbffefff",
  "ffefffefffefefabfbeffbffffefffeg24/b8dfcfbbffeffddfffffdfffffffffbbg10/bfffffbeffeffff",
  "fffbafffffcg10/bbffffbg12/9ffffffdffff9ffffffffefffdffeg11/effdfdefffffefffffeffdfefff",
  "ffffffdfceg28/dfffffdg12/eg10/efffffffffdfdfffdfffffdfdfffffffbefeffbebfffbffeffbefeg1",
  "7/effffbfffbffeffbeg10/bg11/bfbfffbffffffefeffbfbeffbfbfffbefffffffeffffffffbfffffffbg",
  "10/ddffffefffffefefefffefefcdfdefffffffdffdfffdfffffdffffefeg11/edefefefefddg34/cdefef",
  "ffedffefffefdg27/eg10/deffffeeg16/ceg22/eeg16/eefffffeg10/eeg10/deg16/ceg144/bffcffbg1",
  "0/bbffcffbfffbbfffffffffddg10/ceebffcffffffffbffc8affffaabfff9bg10/cebffeffbffffbffffe",
  "ffffcfeg16/bbffffcf"]

/-- Packed bitset 26 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask26 : Nat := sunMask% [
  "g149/ag28/daffffffff9fffffdfdg17/bafffebeg21/eg19/effffbfffbfffff9f9bffffdg434/9dffbff",
  "fffffbfffag13/bfffbg35/efffffffdg12/dg16/bfffbffdffefffffff9fffff9dffbfffffffcg35/cg31",
  "/cg11/dg11/cfffffcg17/cg185/eg17/eg41/eeg17/affffeg12/eg11/bg21/dffffeffeg11/dg17/eg45",
  "/dfffffffeg14/effeg21/dffffeffdffbfffffeg109/eg27/ddffbg14/df9bffdg10/cdfcfffdg24/e9bf",
  "ffffffdfffbg28/affffeffffffbffeffffffdf9bfeg149/eg11/efffbg16/eeffffeg29/eefeffeefffff",
  "bg29/bg23/bfffffffeg15/eg15/efefeg57/eg13/efffffffeg21/efffefb9g10/bg29/bdfffffdg28/b9",
  "fffffdfffffddg15/bfffffffdfffffffffbbdffff9g10/ag13/eg17/eg17/ddg23/bffbfffffdffffffff",
  "affffeg15/dfdg15/9ff9g24/efffffffdfffffffffeg15/dg17/dg47/cfffffffffcg15/effbg22/dffff",
  "fbfcg10/dg40/ddg29/dffff9bg22/eg35/eg35/effeeg23/eg40/eeg20/dfffffdfdg51/bfbfffffffff9",
  "fbg39/9fffffffdffddg17/dfdffddfdg10/ddfffdfffffdfdg16/ddfffffffffddg16/ddg17/dg21/dffd",
  "g34/efffffeg53/efeg47/eg26/dg17/dg28/effeg14/eg29/bg11/bffffffffefffdg17/dfdg27/dfdg71",
  "/dfffffffffdfdg14/efffffffeg23/eg51/efefffffefffffffffeg36/dg14/effffffffdfdg11/dfffdf",
  "ffffdg19/dffffffeffdg35/dffeg41/eg10/dfffffeeg16/dg24/eg46/dg17/ceg213/caaffffbeffffbb",
  "g10/eefffeg12/effffcfeg16/bbffffff"]

/-- Packed bitset 27 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask27 : Nat := sunMask% [
  "g172/bffffffag10/bffffeg17/eaag15/eg11/eg12/bg10/eeffffffeffffbbg595/bg41/bg13/dg15/ed",
  "ffffffeffffdcg15/eg30/dg23/dfcffffffffeffeg12/efdg30/dffffefffffffffeg13/eg12/dfdffddf",
  "dg35/afffffeg11/bfffffeg71/bfffffbg15/dffffeffeg11/dg17/eg32/effeffffffffedfffffffeg33",
  "/dfdg16/dg22/dg17/dffffffefffffdg59/cg16/ddfffffffffdfdfbfeffefffffffffdf9bffdg10/efee",
  "fffdfbffffffffdfdg11/e8bfefffffdfffbg10/bg17/bffefeg18/9bg178/eg11/eg29/eefeffeeffffff",
  "feg75/eg15/efefeg57/eg19/efeg13/eg56/dg41/dg30/dg10/dfffffdg24/eg12/affffcg17/ccg16/cf",
  "fffffbg10/eg11/eg17/dg36/effffffeg16/eeg15/eeg62/efefffffeg141/bbg185/dfffffdf8g65/aeg",
  "26/bfffffdfdeff9g10/dddg11/effffdfdfffffdffffefffffeffffdfffffffdffdfdg11/ddg10/dfffdd",
  "g12/dg23/eg22/bfffffbg24/efffffeg53/efeg27/effffbffeffbg34/ddg17/dg10/bg20/effffffffag",
  "35/bffffffdffffbg12/dg14/eg17/eg16/ceg47/eg26/dfffffdfdg14/eg83/efefffffeg17/eg27/ddff",
  "ffefffffefffeffffffffdg17/dg25/dffefffffdg35/cg15/efdg27/eg16/eeg16/ceg47/eg189/dg24/b",
  "g22/cfffffdg11/c9fffffbg40/cg26/"]

/-- Packed bitset 28 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask28 : Nat := sunMask% [
  "g178/dag10/bfffffdg16/efeg16/dfffffbg17/bffffffeg16/9bffffdg578/eg11/bg23/cg31/cg11/dg",
  "11/efffffcg17/dg28/dffeg20/dfdffffffffedg47/dffffeg17/effeg14/efffffddfdffdffdffffffag",
  "11/afffffbg10/eeg10/bg30/ag16/ag17/eefffffeffffbg21/dffffeffeg11/dg50/eg12/dffffeffeg1",
  "4/effeg15/dg13/dffbg37/dg59/eg17/cg17/dfffffffffdfffffeffefffffffffdf9fffdg10/efeffffd",
  "fbg22/e8bfffffffdfffbg10/bg17/affdfeffffdffffeffffffff9bg151/eg32/eeg34/eefeffeeg34/eg",
  "32/eg15/efffffefffffffffefefeg57/eg13/efffffffefeg26/9fffffbg35/dffffffdg28/9fffffdfff",
  "ffbg24/dg10/9dffff9g10/bfffafffffffffefeg13/bfefffffffffbffbffffddg16/cfeffffbffdfffff",
  "9ffffffffaffffeg15/dfdfeg13/9ffdbg16/effffffefffffeg10/eefffeg36/eeg39/efffffffffeg23/",
  "eg23/bfeg83/efffbbg22/eg44/bg26/effeefbffbffbffbg38/ag36/dfffffdfdg63/bfbeg17/bfffffff",
  "f9g11/9g10/dg13/effffdfdfffffdffffeffffffdfffdfffffffdg16/ddffffefffffdfffddfdg10/dg21",
  "/dffdg14/dffdg34/efffffeg53/efeg23/eg50/dfdffbffeffddfffffdg31/eg14/eg29/9ffffffdffffb",
  "g12/dffeg11/efffffeg11/eg16/dg35/dg12/eg22/dfffdfffffdfdffffffffeg37/eg51/efefffffeg17",
  "/eg27/ddffffeg18/dfdffffffffdffdfffdg25/dffefffffddg34/dg11/efffffdg27/eg10/dfffffeeg1",
  "6/dg23/eeg16/eefffffeg22/dg17/dg162/bg51/ccaffffeafffffbg10/eeg21/cfeg17/bffffdf"]

/-- Packed bitset 29 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask29 : Nat := sunMask% [
  "g149/ag22/bfffffdag33/ebag15/eg11/eg12/bg11/bbg10/9bg583/8dg66/cg11/dffffdfffffdcffffd",
  "cg191/eg11/effffffbfffffag28/eg17/eag47/bg21/dffffeffeg11/dg17/eg14/eg17/effeffffffffe",
  "dfffffffeg32/eg73/cg59/eg17/dfffffffffdfffbfeffefffffffffdf9bfedffbfffffffeffefffdg10/",
  "dfdg11/e9bfffffffdfffbg28/bffffeffffffbbfeffffffdd9bg151/eg38/eg14/eg14/effeffeeg67/eg",
  "31/efefeg55/efeg21/eg13/eg14/ddg40/dfffffdg35/dfffffddg23/dg16/dg12/eg11/eg12/bffffeg1",
  "7/ddg23/bg10/eg11/eg17/dg18/dg42/eg33/efeg45/efffffffffefffeg37/bg18/dffffffdg33/ddfff",
  "fb9ffffffdg16/dffffbbg185/dfffffdg65/9fbeffbffeg29/eff9g10/ddg17/dfdfffdfdg15/dfffffdf",
  "dg16/ddg10/dfffdg13/dg45/abefefeg17/afffffbfefffffeg15/ag35/afefeg31/abfffffbg34/edg17",
  "/dg10/bg17/effeg14/eg29/bg11/9g161/efffffffeg23/eg15/eg35/efefffffeg45/ddffffefffffeg1",
  "2/dfdg15/dfffffdg18/edefefefffdg35/ddefffffffffefffefdg45/eg16/dg24/eg213/cg24/bg22/df",
  "ffffcg11/d9fffffbg17/dg22/cg26/"]

/-- Packed bitset 30 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask30 : Nat := sunMask% [
  "g177/eg36/eg16/effffffeffffeeg10/eeg10/eeg32/affeffffffffeffefffffcg14/bffcffbg14/efff",
  "ffcg14/effeg14/ag11/bffffffffdffbffdg459/dfdffdffcg26/eg13/dcffcdcdfffffffffddg10/dceg",
  "14/cffffffffefffdffffddddg20/bffbfff9ffbff9f8bg10/efffbf9ffafffffedg23/bfdbffdffffebff",
  "fffdfeffd9ffbfaffeffcfffffbbfbbff9fdff99fdg23/bfffffffffdf9ffffddffffffffbffbffbfddffb",
  "g11/dfdfff9fdfff9ddffffddffffffbg20/dfffffbg32/eg11/dffffffffeffefffffeg14/eg26/dfffff",
  "fffeffeg14/effeg17/dg33/dfffffdg17/bg11/9g17/dg79/afffffbffffffffedfebg14/dfbffffffffe",
  "fcfffffffffdffabfffdfffdfffbffddffffffbg12/bfffeabfcfeg10/dfbffffffbg16/efffffffffdfff",
  "ffbfbffffeefffffeg15/ddg12/eg27/deffffbffffffeaffffefffffeefff9f9fff9dg36/eg26/eg14/ef",
  "feffeg35/eg46/eeefffffffeffeeffffeeffffeffffffffeffeg41/eefffeeg14/efefffffffefffffeg1",
  "71/eg12/bffffcg12/9ffffdcffffcg11/dfffffd9ffffdfffffcg11/cefffffbfffffaffffdg34/bfffff",
  "fffafffffeffbffbfefffag13/eg17/bfffffffffag14/bffffffffefffffbfffffffeffffffbffbg188/b",
  "fabg14/bfbffeffeffabefffffffffbfffffaffebffbffbg23/bfffffbg10/efffbfbfffbffbg26/dffefc",
  "9f8bg13/b9f9g26/cffdg17/eeffffeffddfdffbfffbg11/bffdfdefbbffbg21/effffdfdffdffdffffeg1",
  "2/dfffffffffdcfffffffffdfddg10/dffffddg11/dg23/eg28/bfbg14/ebfbag19/afffffabg16/bffbbg",
  "13/afebeffffffffbfbbfaffbafffffffffefffffffeffbg34/ebffffeffefffffefffdfbffefffffbbg12",
  "/ddff9ddcg15/bfbfffffffffdf9g14/bffafffdfbff9ffdg23/eeg11/eg46/dfffdfdfffdg11/dfffffdf",
  "dfffffeg11/eeffdfffffdfdg15/bg71/bg12/efffffeffffbg12/eg39/efffeffdffeffdffefeg14/dfff",
  "fffffedeg12/dffcfeg33/efefefffefffffefefffffefdffdg20/effeeg16/ceg10/dfffffcg20/cffcg2",
  "3/eeg11/eg11/efffffeg169/efeeeg22/effffffffefdeffefdfffffffffdfdfffcffeefdg15/efffffff",
  "dg11/cfcg26/"]

/-- Packed bitset 31 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask31 : Nat := sunMask% [
  "g177/eg65/eg640/dg48/dfffddg11/ddg10/dcg15/eg41/bg12/dg17/bg11/dg26/bffdffffebg16/bfff",
  "ffeg12/9ffff99g317/dfffffdg17/bg11/dg17/dg95/dg17/dg12/dg13/bfffffffdfffbffddg25/bfffe",
  "g19/bg26/dg12/eg22/ddg40/dg18/eg16/ddg167/efeg17/eg59/eg19/efeg13/eg171/eg17/cg17/dg17",
  "/dg17/cg11/eg17/dg43/eg17/eg65/eg13/eg336/dfffffdg17/9g50/eg32/dffeffbg24/effffdg12/eg",
  "22/ddg11/dg11/dffffdg12/dg52/bg47/bg36/efeg35/effbg53/dg10/bbg17/dg53/dffff9g138/dffff",
  "fdg102/efffffeg17/eg39/efffeffffffffdg46/dfeg41/eg13/efdg27/eg17/eg65/eg330/"]

/-- Packed bitset 32 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask32 : Nat := sunMask% [
  "g337/bg59/bg486/dg48/dg17/dg10/ddg28/dffffdddg21/bffffffbfffffdg17/bg47/bfffffdg10/bff",
  "fffdg12/9ffff99g35/dffffffdg15/bfffffbg13/dfff9fdfffbfdg33/dg192/dfffffdg17/bg11/bg113",
  "/dg17/dg12/dg13/bfffdfffffffbfffdg19/bg20/dg35/dfffffbg29/ddg76/9dg473/dg23/dg11/dg11/",
  "dfffffdg11/dg496/dfffff9g16/b9g64/bg18/dffffbg30/dg35/ddg11/dg11/dfffffdg11/dg52/bg17/",
  "bg22/bfffffbbg16/bg33/bfbfffbg20/bg35/bg17/dg10/bbg35/bg35/dffff9g108/dg29/dfffffdg17/",
  "bg268/dg83/dg358/"]

/-- Packed bitset 33 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask33 : Nat := sunMask% [
  "g301/bg119/bg511/dg17/dg11/dg15/dg41/bg12/dg17/bg11/dg23/bfffffdfffffbg10/dbg17/bfffff",
  "9ffff99g35/dffffffdg17/dg17/dfffffdfffffdffffddg220/dfffffdg17/bg11/bg113/dg17/dg12/dg",
  "13/bfffdfffdfffbffddg19/bfffffffdg12/dffffffffbg26/dg35/ddg40/dg29/dfffffddg473/dg23/d",
  "g11/dfffffdfffffdfffffdg399/bbg16/bffffffbg47/bg35/dfffffdg17/9g83/dg35/dg35/ddg11/dg1",
  "1/dffffdg12/dg52/bg47/bg20/bg29/bg26/bg53/dg10/bbg71/dffff9g90/dfffffdg41/dfffffdg286/",
  "dg83/dg358/"]

/-- Packed bitset 34 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask34 : Nat := sunMask% [
  "g177/eg36/eg16/effffffeffffeeg22/eg616/dg34/eg13/dfffddeg10/ddg10/dcg15/eg12/dg28/bffb",
  "ffffffbff9ffbg14/bfbffffffffeg27/bffdffffebfffffdfeg14/cg12/9ffff99g25/bfffffffffdffff",
  "ffdfffffffffbffbg22/dfff9fffffbfdffffddg27/dg38/eg44/eg38/eg69/dfffffdg17/bg29/dg79/af",
  "ffffbfffffffffdfebg14/dfbg10/cg12/abg11/bffddffffffbg17/bbfffeg46/dfffffbffffffeg23/dg",
  "41/eg17/efffffeg10/ddg167/efffffffffefffefffffeg13/eg45/eg19/efefffffffefffffeg171/eg1",
  "7/cg12/bfffffeg16/dffffffbg10/cg11/ceg11/bg48/bffffffffbffbfffffag13/eg42/bffffffffeg1",
  "3/effffffbffbg326/dffffc9g16/b9g28/dg20/eeffffeg24/bffdffefbbg29/dffffdg31/dg11/dg11/d",
  "ffffdg12/dg52/bg16/ebg22/efffffag17/bg49/eg10/bg34/ebg17/dffffefffffbg17/9dg17/bg31/ef",
  "ffdffff9g162/bg84/efffffeg57/effffffdffffffffeg25/efeg15/dg43/efffffefefffffefdg23/eg2",
  "0/eeg16/eg20/dg26/eeg23/eg306/"]

/-- Packed bitset 35 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask35 : Nat := sunMask% [
  "g172/effffefeg15/efeg16/eeg21/efeg16/efffffeeg11/eg25/bfeeg11/8ffffecffffdg11/ccffffdg",
  "15/afe9ffffffffbfcafffffaffffdfffbffdffefffffffdfffbffbffbfd9ffbffdg452/bffbg10/c8ffff",
  "ffffcefeg14/bg13/dfff9ff9ffffdfffefd8fffeeafffecfffbffbffffffffcfdefffffbfffefdg15/9ff",
  "bfffffffbffbffffffeff9f9ffffffffcdfefffbf9ffefffefddg23/bffbffdfaffebffffffffefd9ffbfa",
  "ffeefeg12/9fdef99fdfffffffffdffbg10/baffcffbffdf8ffffdceffefeffffdbffffdcefffffbffffff",
  "fffdffffdffafffdffffddffffefafffffffffdfdfffefeefffdeeffffbfffddbg15/dffffeefeffffffff",
  "fcfdfffffeffeffefffefeg29/defeefcefffffffedffffeefefffffffffdffffeffeeg14/dfdeg13/bbff",
  "fffbg11/cfffffdcg10/ecffffbg10/bbdg15/ecg24/efffbbfffffeffffefcg15/bddfffffffffdfffbfe",
  "efefffefafffcf9bffdefffffffffeeeefffdd9g10/dg12/8bfffffffddffbfddd9fffffbfffffffffdffb",
  "ffefaffcfcg10/cd9fffffdbg14/efefffffffffeffffffefffffeefffcfcg15/ddg12/efffdfdfffddfff",
  "fffdfffffefffdg11/efeffffeefffffffffcddfffdddg21/efeffffffeffffeffeffeg35/eefeefeeffff",
  "fffeffeg21/efeg15/eg23/efffffefeefffffeffffeffffeeefeefeffffffffefeeeg38/efeeg13/effef",
  "fefeeeg11/eg14/bg14/bffffffffbffffffffbfffdg11/dffffbffbg20/bg11/bg24/dg10/bdffffbffbf",
  "ffffffbffffffefffffeefefffffffffeaffdfccfffdddffbffbffdfccefdfdg11/dbef9cf9afdddfff9dc",
  "g10/defffdff9ffbefaafdfdfefffffffffddefbfffbg22/eefffffefffffffeffeefefeeffffffffefeee",
  "g19/effeeg21/efeg13/efeeg26/bbffffeg18/befffffefbfffffffbg27/bfffffffbbffbfefeffffag10",
  "/bfffbfffffbfefefffbbg47/beafffffffffeefffbbfbffefffefbbg14/efaffeeffbfbffaffag20/bg17",
  "/bafbeg28/efffdfffffdf8fffffffffdfffff9fbg45/bfaeffdfffffdfdffffffbffffffffbfffffdfdef",
  "f9g10/dfffffeefffffeeffffcfdfffffdffcfffffcffdfffdfdfffffdffdddg11/ddffeeefffffdfffcdf",
  "dg10/dfffffffffeeg17/eg17/bffbffag17/bffffffefffffeg16/bffbg14/bffbfffffbfffffffffefeg",
  "11/bffeffafffffeffffffffaffeffbg10/dfffffeafeg15/9ccffefeeffddcefffdfdffefffffbbg12/df",
  "fff9ecffffffffafeeffeg11/bdfdfffeg10/bbfffffcdfffbg12/dg11/efeefffffeg11/effefeg11/ceg",
  "22/dfffdfffffdfdg23/eeg14/cfffffdfdg14/eg29/efeg51/efefffffeg17/eg27/ddffffeeffffffffe",
  "ffffdeffdedffcfffffdffdfffdfdffdg20/dffffffffddg10/efeffffeefefdg13/efeffffffffeffefdf",
  "fdffffffffddg13/eeg10/dffcffceg16/cefddg16/ccfceffffffffdffffeefeefffffeffffffffeffeg1",
  "4/cffeg157/9fffbfffffffbfeeag22/eg10/cdefffffbfffffffffdcaf8fecaf9fffbfffffffeffeefffd",
  "fffdfffbfbfffbfcfcfefbg15/bffffff"]

/-- Packed bitset 36 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask36 : Nat := sunMask% [
  "g179/eg15/efeg65/eg11/eg601/bg13/dfffffffffcg31/dg11/dfffefffffffefffffcfffbg42/bffbff",
  "fffffbg12/df9ffffffffedg41/bffbffdffffebg11/bffbfefffeg14/9fdef99fdg24/ag10/bfffffeeg4",
  "1/ag16/ag18/efffffeffffbfffffbg20/effeg20/effeg38/effeefffffffefffffeffeg14/efffeg14/d",
  "fdeg13/bg24/ddg11/cg59/efffbg13/cg16/ddfffffffffdfffffeffeg15/dg10/effffffdg25/8bfffff",
  "fffdffbg10/bg12/bfffffffdfeg12/bfffffdbg181/effeg35/eefeffeefffffffeffeg72/eg17/efeg57",
  "/eg13/eg21/eg14/bg32/bg44/bg11/bg24/dg10/bdffffbffbfffffffbg13/eg12/bffffccg16/eeeg15/",
  "dfeffffbbfdfffff9feg11/eg15/dfdg13/efbfffbg23/eg13/effeefffeg11/eg24/eeg39/eg28/bffffe",
  "g25/eg51/efeffffbg10/bg13/efffbbg49/bg24/eg19/effeeffffbffaffag38/bffbeg38/df9ffffffff",
  "fdfffffdg47/bfaeffdg23/bfffffdffeffbg10/dg13/eg12/dg11/dfffdfffffffdg16/ddffffefffffdf",
  "ffddfdg10/dg46/bfffffbg24/efffffeg34/bg18/efeg23/effffffffbffeffbg170/eg17/eg16/ceg32/",
  "dg26/eg14/dfffffdfdg44/efeg59/eg17/eg27/dfffffeg18/dfdffffffffdffdfffdg25/dffffffffddg",
  "52/dffdg35/dfffffeg17/cg23/eg17/eg210/bg34/deg15/dcafeffeafdfffbfffffffeffeeg11/bfffff",
  "ffdfdfefbg15/bffffff"]

/-- Packed bitset 37 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask37 : Nat := sunMask% [
  "g301/bg37/dg21/bg11/bfdg11/dfffbg13/dfffbg11/bg469/dg41/dg11/dfffffdg11/dg15/dg41/bg12",
  "/dg17/bg10/ddg23/bfffffdfffffbg10/dg24/9ffffb9g35/dffffffdg11/dfffffdg17/dg11/dffffddg",
  "29/dg196/dg28/bg47/bg84/ddg11/dg13/bffffffffdffbfdddg27/dfdg10/dffffffffbg44/dg17/ddg4",
  "0/dg29/dfffffdg474/dfffffffffbfffffffdfffdfdg11/dfff9fffbfdfdfff9fdg15/dg11/dfdg15/bff",
  "fbg185/bg35/bg11/bg19/bg18/bg76/bbg16/bffffffbffffbg42/bg41/dg17/9g53/dg23/bfffffdffff",
  "fbg65/ddg11/dg11/dfffddg12/dg52/bg47/bg20/bfffffbg44/bfffffbg17/bg17/dg11/dfffffdg10/b",
  "bg28/bg17/bg18/bfffffdffffbg90/dfffffdg41/dfffffdg202/dg53/dg29/dg83/dg12/dg41/dg210/d",
  "g21/dfffffdg19/dfffdg11/dfdg26/"]

/-- Packed bitset 38 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask38 : Nat := sunMask% [
  "g933/dg11/dfffffdg11/dg57/bg72/dfffffbg35/dfdffb9fdg40/ddg10/dffffffdg28/dffffdfffffff",
  "bg11/dg10/dffffffbg89/dg57/dfdg227/9g14/dff9fffffbg20/dg14/dg620/dfddg34/dbffbffbbfdfd",
  "fff9fdg18/dffffffffdfdg12/dffbg189/bg35/bg11/bffffffffbg10/bg18/bg94/bffffffffbffbffbg",
  "38/bg54/dfffffdg49/bfffdfffffffdg15/bfffffdfffffbg40/dfffffdffdfffdfdfffffdg28/dfffddf",
  "dg10/dg384/dg33/dg41/dfffffdfdg182/dfffffdffdfffffdffdg20/dg62/dffdg41/dg17/dg252/bg55",
  "/bfffbfdg19/dg15/dfdfffbg22/"]

/-- Packed bitset 39 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask39 : Nat := sunMask% [
  "g177/eg17/eg60/eg44/bfeg12/effffecg16/ccg22/edffffffffbfcffffffeffffdfffffffffefffffff",
  "dfffbffffffffdffbg511/dfffdg11/efdfffffefffffcg15/eg41/bg12/df9g11/efffbfbffffffefddg2",
  "3/bffbffdffffebffffffffefd9ffbfaffeefeg12/9fdff99fdg35/afffffeg11/bfffffeg41/ag17/eg11",
  "/bg29/eg11/dg17/eg44/efffffeffeg14/effeg17/dg39/dg17/bg29/dg29/bg29/dg19/eg15/dg12/eef",
  "ffdfbg10/dg12/8bfffffffddffbfdddffffffbg12/bffffaffdfcg12/bfffffdbg16/eg22/eefffffeg15",
  "/ddg12/eg27/dg13/effffeg10/dfdfffddg31/effffeg41/eefeffeefffffffeg26/eg48/efffffeg11/e",
  "g59/eg19/efefeg11/eg171/eg12/bffffcfffffffffbffbffffccefdfdg11/dfefdff9ffdfffff9fcg11/",
  "efffffffffbffaafdfdg13/efbfffbg23/efffffeg10/eeffffeg11/eeg22/eeg37/eg61/efbg35/bg13/e",
  "feg15/bfffbfffffbfffeffffbg49/ag10/effffbfbffffffefbg15/efeffeeffbfbffag42/bfbeg32/dff",
  "fffdf8g15/9fbg47/aeffffffffdfdffffffbffffffffbfffffdfdeffbg24/effffdfdfffffdg15/dfffff",
  "ffdffdddg11/ddg10/dfffddg12/dg52/bg24/efffffeg16/bg36/efeg17/eg14/bffeffbg35/dfffffffe",
  "fffffffffdg10/bg18/dfcffffffffag17/bdfdg14/bffffffdffffbg27/efffffeg11/effffeg35/dffff",
  "fffffdg25/eg15/dfffffdfdg98/efefffffeg17/eg43/efffffeffdg17/dg25/dg46/efeg11/efdg27/eg",
  "16/ceg16/ceg22/ceg23/eg11/eg189/efag33/cfefffffbfffffffffdcaffffcafffffbg10/eeg11/bfff",
  "ffffffcg19/bffffff"]

/-- Packed bitset 40 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask40 : Nat := sunMask% [
  "g146/9eg24/bffffedbffffffff9fdg12/dfffffffffeabg10/dbfffeg10/beeg11/bfffdefdffbeabffff",
  "ffff9fb9g151/efefffffffffefefffffdfffefffffffcg21/eg19/efffffdfffffdfffeg25/dfffffefff",
  "eg306/dg17/ddddffffdg17/dffffffffeg13/cdeg10/dffcdcfffddfdffffefeg23/efedffcg14/dffeff",
  "fffffeg12/dffeg14/dfdffffffffcfffdg14/dfcdfffffffcdffffedffcffdfecg13/cdffdfffffffedff",
  "ffddfddfffffffffcg11/efffffdbfffdf8ffffcdg11/9g10/eg11/dffffde8ffffdffffddffffdg24/eg1",
  "2/9g20/effeg11/dg29/cffeg20/cffffffffeffffffffeg32/effdg15/bcg11/eg10/dg17/bffffffefff",
  "ffcg16/deg41/eg16/ddfffffffffdfeffffffafffffffffdfb9ffdffbg14/df9fffffeffdfcfdffffffff",
  "fc8bfffffffdfffbg10/bg17/bbfffeg16/dd99fffffffddeffffffafffffffffdd99ffffbffffeebg16/e",
  "ffffffbg10/eg10/ddffdfffffdfddfffdcag11/bffddcfdfffeebffdf9dffddf9g151/eg13/efffffffff",
  "efffefffffeg15/efeg39/efeg19/efefffffffefffffeg14/ddg22/dffffffdfdffffffffdffffffffdg2",
  "0/dffdffffffffdfffffdfffffdg17/ddfdffffffffdffdffdffdfffffffffeg11/eg12/affffcg17/eeg2",
  "3/9g10/cg11/ceg11/bffffdg17/ddg14/efffffffffbfbbfffffbffbfffffag15/efefeg13/efeg19/abe",
  "g21/efeffffbffbfefffeg31/b9ffdfffffbg14/dffffffdfffffffdg11/bfffffffbfdfbfdddfffdddfff",
  "ffffdg11/bffddfdffbffbg11/bg157/eg12/dffdfe9g43/8eg20/9f8cffbfeeg22/bffedfdefbbfbfffff",
  "fffddg17/dfddffdfdffffffdffffffffdfdffffffdg15/ddffffffffdfdfffdfdg11/dfdg29/dg13/abef",
  "efebg16/ebffeg25/ag17/bg17/afefeg27/efefabffeffbg28/bdfdffefffbg14/dfffffffcdfbg17/9df",
  "cg14/ddg20/bfeffffffffebffdffdf9ffd9g152/bffffebfffffbg36/efffeg35/efefffffeg17/effffb",
  "g11/bg10/ddefefefffffeffffffdfffffdffefffffdg10/dffffffdfcfefdg10/defdfedffdg35/cdefdf",
  "ffefefefffefdfffdg40/ccg10/dfffffccg16/8eg28/aeg22/befffffdg159/cffffffbg10/dbfffffbff",
  "ffeg17/cfffffcg11/d9fffff9g23/bg16/cg26/"]

/-- Packed bitset 41 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask41 : Nat := sunMask% [
  "g172/bfffffdfffffffff9g24/eag16/eg11/eeg11/bg21/9ffdg602/ddfdg45/cg16/deg11/efeg44/dff",
  "efffffffeg12/dg17/dg10/dg18/dfcdffffffffdg13/eeg13/cdffdfffffffefffffdffddfffffffffeg1",
  "1/effffffbfffffag28/eg18/ag40/eg33/effeg11/dg32/eg20/cg50/eg67/efffffdg59/eg17/dffffff",
  "fffdffffffffag11/b9ffdffbg14/dg10/dfdg11/edffffffffdfffbg10/bg17/bffffeg16/ddd9fffffff",
  "ddeffffffafffffffffddffffffbg69/dcag11/bffdfeg12/bfffddg153/eg13/efffffffffeg89/efeg13",
  "/eg14/ddg31/dffffffffdffffffffdg20/dffdffffffffdg11/dg17/ddfdg14/dffdfffffffffeg11/eg3",
  "5/eg24/dg10/eg11/ceg16/dg17/ddg24/bfbfffffffffbg21/eg17/efeg20/bg22/efefffffffffefffeg",
  "31/bfffdg20/dffffffdg29/dg19/dg14/dg191/dffdffdg43/9eg26/bffeg29/effbg10/ddg17/dfddffd",
  "fdffffffdffffffffdffffffffdg15/ddffffffffdfdg17/dfdg43/abffefeg17/eg29/ag71/abffeffbg2",
  "9/dfdffeg18/dg10/bg17/ddfcg36/bfeg17/9ffddg152/bg131/bg10/ddffffefffffeg12/dffffffffdg",
  "17/dfefeg12/defdffdffdg35/cdefdfffffffefffefdfffdg41/dg17/cg46/bg190/cg17/dg29/cfffffd",
  "g11/dg47/cg26/"]

/-- Packed bitset 42 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask42 : Nat := sunMask% [
  "g188/dg14/dg10/eg16/eg11/eeg15/dffdfffeg10/dg605/dffdg45/dfeg14/ddg11/efeg23/effdffcg3",
  "8/dg28/efffdg14/dfedffffffffdg11/dfedg13/cdffdffffffffdffffddg24/eg10/dfeffffdg12/bg10",
  "/eg11/dg11/dffffddg29/eg33/effeg44/eg132/bg109/ag15/dffbg14/dg12/dfdg10/effffffffdfffb",
  "g10/bg17/bbg50/dg78/cg17/efffffeg10/ddg167/efffffffffefffeg21/eg63/efefffffffefffffeg3",
  "8/dffffffffdffffffffdg29/dffdg38/ddfdffffffffdfffffdg24/eg17/dg17/eg24/bg10/cg11/ceg11",
  "/bffffdg43/bffbfffffbffbfffffbg56/bg22/eg323/eg12/dffdfe9g101/dffefbbg29/dffdg11/dffff",
  "ffffdg24/dg11/dfffffdg11/dfdg67/eg29/ag17/bg17/bg72/dffffefffbg14/dg10/bg17/9dg38/bg10",
  "/efffdffdf9g162/bg142/efffffeffffffdfffffdffefffffdg19/efefdg13/dfffffdg36/defdfffefef",
  "ffffefdg110/eg24/efffffdg300/"]

/-- Packed bitset 43 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask43 : Nat := sunMask% [
  "g177/eg36/eg16/eg11/eeg22/eeg615/dfdfffffdg40/ddg15/ddg11/eg57/eg12/dg19/dffffffffdg30",
  "/dffffeffffffffeg14/eg12/dffffddfdg35/ag17/bg104/effeg11/dg32/eg20/cg17/eg35/dg39/dg17",
  "/bg29/dg59/dg19/afffffffffdffbffdffbg14/df9ffffffffdfcg12/8bfffffffdfffbg10/bg17/bffff",
  "eg18/dbg16/afffffffffdfffffffbffffeeg35/eg28/eg12/bffffefffffeefffdf9fffddg177/efffeff",
  "fffeg15/efeg41/eg19/efefffffffefffffeg56/dg41/dg30/dg10/dfffffdg24/eg12/bffffcg17/eeg2",
  "3/9g10/cg11/eeg11/bffffdg61/eg17/eg61/eg336/dfffffdg43/ceg22/aeffffeg27/dfdeffbg29/dfd",
  "fffffdg15/dfdg22/ddg10/dg17/dg51/ebg16/efffeg25/ag17/bg17/afefeg27/efffffffeffbg34/eg1",
  "8/dfffffffeffbg17/9dfcg47/efffdffff9g162/bg42/eg41/efffffeg17/eg33/efffffeg12/dffeg16/",
  "dffffffffefeg12/dffdfedffdg36/defffffefefffffefdg44/ceg10/dfffffceg71/eg306/"]

/-- Packed bitset 44 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask44 : Nat := sunMask% [
  "g188/9g25/ag11/dffffeg11/eeg11/bffffeg16/9g154/eg19/dfffefffffffdg21/eg25/dg45/eg324/d",
  "ddg46/ddeg10/dfffdcfffddfdg32/efffeg25/eg12/dffeg14/dg10/dg18/dfcdffffffffdfffffdfffff",
  "ffeg14/cdffdfffffffefffffdffdg10/eg11/effffffbfffdfcfffffdg22/eg16/df8fffffffffdfffffd",
  "g24/eg33/effeg11/dg32/eg20/cg212/dffffffffag11/bbffdffbg14/dg10/dfdg12/dffffffffdfffbg",
  "10/bg17/bbg20/dddbfffffffdfeg16/dd9g47/eg28/cag11/bffddcg16/ddg153/eg13/efffffffffefff",
  "eg85/eg15/eg15/dg29/dfdffffffffdg29/dffdg20/dg17/ddfdg14/dg160/efffffffffbfbbfffffbffb",
  "fffffbg35/eg20/bg22/efefffffffffefffeg307/eg12/dffffe9g43/deg22/ddffbg34/bbg10/dg18/df",
  "dfffdfdffffffdffffffffdg24/ddffffffffdfdfffffdg11/dfdg67/eg29/ag17/bg17/bg35/eg35/bdfd",
  "ffeg18/dg10/bg17/9dfdg15/dg20/bfeg17/9ffdg296/dfefefefffffeffffffdfffffdffefffffdg19/e",
  "feg12/defdfffffdg35/cdefdfffffffefffefdg45/dg17/eg16/8eg28/ag331/"]

/-- Packed bitset 45 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask45 : Nat := sunMask% [
  "f01f4af0845affaefff55f57fffffff88c8bf00443f02502f44446fffffff20402f1f50ff2262ffffffff8",
  "f602f22c02f4c4f6f2262ffffffff1840ff115fff2f58ff99713fc0403ff8f62ff8446ffaefaff9517ffff",
  "ffff8f8affa6f3ffa503ffc44fffffffff84f2fff446ffa622ffffffffd757fffd13ffc5f6ffe622ffaf22",
  "ff854aff959fffc78fff9513fff40g146/31f53f00456fffffff11513fffffff8ac9af20653f02d32g13/3",
  "f513f1f512fbaebafd9dfbf85612fffffffdd5f7faaebef2ff32f18412ff1f9ff2859ff11513fe0413f3ff",
  "73f2f662fbfefff3f7b3fffffffaffaafef66ff2f7f2f6f667fffffff2f62af7f662f2f662ffffbbfaf62a",
  "f3fe22f6fff6f2f623ffff22f3f6a2f3f7bff6f7eg10/623f84f42f04442fbeffaf3f733fffffff8cccaf1",
  "4447fffffff6e446fffffff24412f1f402f2766ffdddfbf87682f66c02f5dff7fffffffaef22f1cf02f155",
  "9ffffffff15513ffd553f62feff064cffbaeg15/ceccfff64cff0358ffceccffffffff22f8ff1f4fffffea",
  "fffbdfffcff8ff22c8ff4edfffaaeaffffffff3a49fff37bff23f8ff1359ffd24cff88fcaf8aeeafbaefff",
  "ddddfffffffff8c8afa8ccbfffd8afccccg14/9fc8afffffffd9dbbffdfdbfaac8afffffffaaeaafaafaaf",
  "98e8afffffffecfdff99dfbfc8c8bff0f6aff0452ffaefaff3733ffffffff8c8afffffffff502ff4446fff",
  "fffff0402ffffffff36faff9dbfff5e83ff2e02ffc4f6ff7626ffaf22ffc502ff159fff15bfff5513ff044",
  "3f23f62f8244afffffff11553fffffffccdcff2266ff267e2f55557fffffff644f6f1f553fa2e72fdfffbf",
  "8564af22cc2fffffff266e2f2af62f5c446f555dfff45cff15553fc044bf24f4ff24c6ffffffff377bffff",
  "ffffaccafff444g20/24c0ff3f40g14/e562ff2fc0ff6e6fff2f66ffeefeff3c40ff37ffff2458ff7551ff",
  "ffffffc0f46ffffffffaffaff1713fffffffc8e8af40643f42f02fc4757fffffff62e02f5f682fe3622fd9",
  "ffbfc5606f63f02f6fff6f73733feafaff5a612f7179ff6078fff1713fc0e03g145/62fe2feafeaffaffaf",
  "7f733fffffffeafaaf66763f627fff66777fffffff62ff3f7f722fe672affffbbfe77a2f6fffaf6e7fff72",
  "722f7bf33f7b733fffffff627aff77773ff3737f00f62ff55f2fbaffaf11533fffffff88caefc0463f8252",
  "2g13/60f22f1f533fffffffdfdfff85622faafaaf7d5fff6666ff2ef23f38426f135bff345aff19f33fc24",
  "23f00fcaf005cafbeffaf115fbfffffff88daaf005cff02d8af445cefffffff2058af1ff8af267affd9dbb",
  "f857caf23d8af4f5fef227aaf2afafff858aff55fff2058ff99dfbfc2d8bf00f72f04442ffeefef99d9fff",
  "fffffa8ccafffffff13d13f44446fffffff20402f1f402f22622ff9dbbf95713ff7c02f6c6f6f6f676f2ff",
  "2ff9bd9bffffffff159ff11713fffffff11f5bf2044affaefafb9ddbfffffffefeeef5c44ff0f54af444g1",
  "0/145bf3fd5bf2266affbfffff564afffffff6c4fef2266afffffff5844af155dff60fcff1155bfe044bf0",
  "1f72f01472fbaffaf5f577fffffff88cbafffffff13532f6f676fffffff20472f1ff32f22732fffffff856",
  "36f23c32fffffffaf632ffbf33f1a432f135bff205bfff9dbffcf433f2ff63f1f553fffffff1f513ffffff",
  "fafeaaf1f5f3f0f502f6f446fffffff2f602f1f40ff2f622fdffbbfff602f2fdfff4f4fef2f622f2ff22fd",
  "f502f9f59ff2ffaff7f7b3fff403fcff46fcf44fffeefefddddffffffffddddffc44f7fc6546ff4447ffff",
  "ffff5557fdf446fffffffddffffeffeefe7c46fcc4f6ff6666feef77fdc446fd55fffffffffd7557fe4547",
  "f00f42f0054ffbaefaf51513fffffff88cfaf10f47f02582ff4446fffffff2a6faf1f402f22ef2fd9dfbff",
  "fffff23c02f4c4f6f22f22faafaaf1a402f9f59ff227affffffffc0443f33ff3f33ffafffffff737f3ffff",
  "fffaecfbf224f3f225f3f6f4f6ffffffff24f2fffffff2bff2ffbdfbfe76fbfaacfafeecfefa6ff2ffffff",
  "f3adf2f775fff22dfff335fffe25f3fffffffccccg20/ceccff4c46ff4e54g15/c4fff5f46ffeeeeffffff",
  "ffef76ff6fc5ff4f4fff6e66ff6ef6ff5c4fff5d5dfffc5cff7ff7ffce44ff00f5ef01446fbeefef11597f",
  "ffffff88cfef2a6f7ff2506f4c446g13/1f42ff2af27fdfdbff85f06f22d07f6ccf6f226f6f3af26ffc44f",
  "f11f9ff2f58ff11557fc0427f2ff66f2f76ffbfffef7f777fffffffaffaaf3f763f2f722f6f766ffffffff",
  "f722fbffabf2f73efffffffbffa2f2ff22f6f7f6f2f722f2ff22f3f7fff7fffffff7aff3ff33fff733f15f",
  "53f88dcbfbaffbf93513fffffff9dd9bf13553f06583f44547fffffff35553fff503f227f3fd9fbbf8f703",
  "faad8bf6e7f7g13/18503fffffff20fcff1171bffffffff4f6fff144fffag17/8cafff0f4fff350fff445f",
  "ffffffff362fffffffff272fff9dbfff562fff2c4fffc4ffffaeafffffffff840fff159fff0f8fffffffff",
  "040g158/bbffbf337f3fffffff8df8af237f3ffffffff5746fffffff21502f1fd02f23722fd9dbbff5702f",
  "23d02f6f7fff63fa2f2bf22f19502f115bffff58fff9513fc15f3"]

/-- Packed bitset 46 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask46 : Nat := sunMask% [
  "f00f42f00442fbaefff55f57fffffff88c8af00443f02502f44446fffffff20402f1f40ff2262ffffffff8",
  "f602f22c02f4c4f6f2262ffffffff1840ff115fff2f58ff11513fc0403ff8f42ff8442ffaefaff9513ffff",
  "ffff8f8affa6f3ffa502ffc44fffffffff84f2fff446ffa622ffffffffd757ffbd13ffc4f6ffa622ffaf22",
  "ff8402ff959fff858fff9513fff403g145/11f53f00452fffffff11513fffffff88c9af00453f02512g13/",
  "3f513f1f412faaebafd9dfbf85612fffffff5d5f7faaebaf2ff32f18412ff1f9ff2059ff11513fc0413f3f",
  "f73f2f662fbfefff3f733fffffffafeaaf6f667f2f7f2f6f666fffffff2f622f3f622f2f622ffffbbfaf62",
  "2f2fe22f6fff6f2f622ffff22f3f622f3f7bff6f7effffffffef623f04f42f04442fbeefaf37733fffffff",
  "8cc8af04443fffffff44446fffffff24402f1f402f2662ffdddfbf85602f26c02f5dff7fffffff2ef22f1c",
  "f02f1559ffffffff15513fd5513f22feff024cffbaeg15/ceccfff64cff0258ffceccffffffff22f8ff1f4",
  "fffffeaffdbdfff8fe8ff22c8ff4e4fffaaeaffffffff1a48fff37bff22f8ff1359ffc248ff88fcaf88cca",
  "fbaefffddddfffffffff8c8af88ccbfffd8afccccg14/9fc8afffffffd9dbbffdf9bfaac8afffffffaaeaa",
  "faafaaf98c8afffffffecdcff99dfbfc8c8bff0f42ff0442ffaefaff3733ffffffff8c8afffffffff502ff",
  "4446ffffffff0402ffffffff26f2ff9dbbff5602ff2c02ffc4f6ff2622ffaf22ff8402ff159fff159fff15",
  "13ff0403f22f62f00442fffffff11553fffffffccccff2266ff22762f55557fffffff644f6f1f553f22662",
  "fdfdfbf85642f22c42fffffff22662f2af62f5c446f115dfff45cff11553fc0443f24f4ff2444ffffffff3",
  "773ffffffffacc8fff444g20/2440ff3f40g14/a560ff2fc0ff6e6fff2f62ff6ef6ff3c40ff377fff2458f",
  "f3551ffffffff40f42ffffffffaefaff1713fffffffc8e8af40643f42702f44646fffffff60602f5f602f6",
  "2622fd9ffbfc5602f62e02f6eff6f73733feafaff58602f5179ff6078fff1713fc0603g145/62f62feafea",
  "ffaffaf7f733fffffffeafaaf62763f627fff66766fffffff627f2f7f722f62722ffbfbbfe7722f6fff2f6",
  "e7fff62722f7bf33f7b733fffffff627aff73733ff3733f00f62ff04f2fbaefaf11533fffffff88caaf004",
  "63f02522g13/20f22f1f533fffffffdddfff85622faaeaaf5d5fff6666ff2af22f18422f115bff205aff11",
  "f33fc0423f00fcaf005cafbaffaf115fbfffffff88d8af005cbf0258af445cefffffff2058af1ff8af227a",
  "ffd9dbbf8578af22d8af4f5fef227aaf2afafff858aff55fff2058ff99dfbfc058bf00f42f00442ffeefef",
  "99d9ffffffff88c8afffffff13513f44446fffffff20402f1f402f22622fd9dbbf95713ff2c02f4c4f6f6f",
  "666f2ff2ff99d9bffffffff058ff11513fffffff11f5bf0044afbaefaf99ddbfffffffeeeeef4444ff0f54",
  "af444feffffffff044af1f55bf2266affbffbff564afffffff4c4fef2266afffffff1844af115dff20fcff",
  "1155bfc044bf00f72f00472fbaefaf5f577fffffff88cbafffffff02532f6f676fffffff20432f1ff32f22",
  "632fffffff85632f22c32fffffff2f632ffbf33f18432f115bff205bfff9dbffcf433f2ff62f1f553fffff",
  "ff1f513fffffffafeaaf1f5f3f0f502f4f446fffffff2f402f1f40ff2f622fdfdbbfff602f2fcfff4f4f6f",
  "2f622f2ff22f1f402f1f59ff2ffaff3f733fff403fcff46fcf44fffeefefddddffffffffddddffc44f7fc6",
  "546ff4446ffffffff5557fdf446fffffffdddfffefeeefe6c46fcc4f6fe6666feef66fdc446fd55fffffff",
  "ffd5557fc4447f00f42f0044ffbaefaf11513fffffff88cfaf00f43f02502ff4446fffffff226f2f1f402f",
  "226f2fd9dfbfffffff22c02f4c4f6f22f22faafaaf18402f1f59ff227affffffffc0403f33ff3f22ff2fff",
  "ffff337f3fffffffaacfaf224f3f225f2f6f4f6ffffffff24f2fffffff22ff2ffbdfbfa76f2faacfafeecf",
  "ef22ff2fffffff3a4f2f775fff225fff335fffe24f3fffffffccccfffeeg15/ccccff4c44ff4e54g15/c4f",
  "ff5f44ffeeeeffffffffef66ff6ec4ff4f4fff6e66ff6ef6ff5c4fff5d5dfffc5cff7ff7ffcc44ff00f46f",
  "00446fbaefef11517fffffff88cfef226f7ff2506f44446g13/1f40ff22f26fdfdbff85f06f22c06f4c4f6",
  "f226f6f2af26ffc44ff11f9ff2f58ff11517fc0407f2ff62f2f76ffbfffaf7f777fffffffaffaaf2f763f2",
  "f722f6f766fffffffff722fbffaaf2f722fffffffaf722f2ff22f6f7f6f2f722f2ff22f3f7fff7f7fffff7",
  "aff3f733fff733f11f53f88dcbfbaffbf11513fffffff99d9bf11553f02503f44547fffffff31513fff503",
  "f227f3fd9dbbf8f703faad8bf6e7f7g13/18503fffffff20f8ff11513ffffffff4f4fff044fffaeg16/8c8",
  "fff0f4fff250fff444fffffffff262fffffffff262fff9dbfff560fff2c0fffc4ffffaeafffffffff840ff",
  "f159fff0f8fffffffff040g158/bbffaf337f3fffffff89d8af237f3ffffffff5546fffffff21502f1f502",
  "f23722fd9dbbff5702f23d02f6f7fff23722f2bf22f19502f1159ffff58fff1513fc15f3"]

/-- Packed bitset 47 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask47 : Nat := sunMask% [
  "g146/8fffffc45ffffffag14/8fdeffffffffeg17/8cffffffdeffaf32fffffffff777ffff33fffdffffef",
  "32ffbfbbg21/513fff5g153/2f4g27/6f6fffffdg17/dfff3f5g15/afeg11/5g35/dg13/bfff66ffbfeg18",
  "/eafefffffffffeg13/bffbff7f7eaf6f6ffffffbbfaf62ff3ff7bf7g14/aafbffbff3f7g17/6fbg146/2f",
  "fff47cfffffeg15/cedcfffe5fffdfddg14/eef8ff5f4g10/bdffffffaff7fd9ffdfdffffafag11/dfffb7",
  "bffffffff7f59ffd27ffffcfcaf8afeffbg18/8dfafeaffbg28/aafffffffdfdfbfffffbfbbd9bfffffffa",
  "bfafffefeefbafbg14/dfdfbfd8dffff5fffff045g21/cddefffffffff5f7g14/ccdg10/6fefffdbfffffb",
  "fffae9fffddf7ff7f76ffbfbeffcffffff7g11/5b7ffe6f7ffbfeag25/ccfdff6a6fff767eeg13/eeefff1",
  "ffdbfeaefbfffffffe766ff3ffdbffffffff6feaffefeefdffcff5f7dffffffff5f77g14/eg53/efefff7f",
  "eg15/efefff6fffffff7fff6g29/7g12/6fe6ffffffffaffag14/bffbfea7fbf7ffe6g14/afaff7f7b2g14",
  "/773ffebffbfffffff73f37ffffafffafbbg15/733ff2ff3g151/effefffeffeg13/eefeeffe7g22/effff",
  "7f7eg15/77e6f7fffffff7ffff6fe6g25/7f777ff77f7ffffe6ff55fffffffeg26/6f67g13/ecfeff7f5f7",
  "g19/eefeef7f5fff6ff6fffefefffcfeff7f5fffffffff7ff7fff74f7ffdfdffedfcg20/ag14/eg14/ecfc",
  "ffbff8ffeffafffdffffafffffaff8g17/afffef8g20/eefffff0ff2ffffffffeefeg13/eafeafffffff7f",
  "dd7g13/e8cfff7f6b2f6bef2ff9dbbff77b3fffc82fff7f7fefffefffffffdbf9bg26/dfdff676effffffe",
  "g13/effeeffd4g22/dffff7fddff7ffeefffffffff66effffffffdffff6ffeefffffffddfcffdddg11/55f",
  "ffffffff1ff7f99dfffbbg16/9bdfffffffffdfdg15/b9ffffbfffffff7f7fffffffb77f7g13/bfff7ffbf",
  "fffbbffffdbdg15/df5f7ffffe7f1ff7g20/efffef7ffffffff46g16/9ff5ff8ff7ff77fdffbfffffaef2f",
  "ffff7fffffaff66fffffffdffffffff9ffffffff7ffb7fffff7fffffffcf65g20/ddddfffffffffe5dg15/",
  "dddg14/ddg12/dfffdddf7ffffffffeffffdcfdffddg10/dff5ffe45f7g295/ecccg20/eefcff6eg30/4ff",
  "feeeeffffffffeff6g27/cffffff5dg11/7ffeeeffffcfdeff9ccfffeefeg14/8dfeffffffff6546g22/ef",
  "ffaf6g11/e6ffed47fffff7g20/bg17/dg34/bfffafff7g24/affbffabfef7g12/aafeff62fffffffaff22",
  "ffffaag22/73fff7f7ff7fd7ffadcfffbffbg17/bfff7fbfffddg16/ddffff7e3ffeff7fffffffff7e7ffb",
  "d9bfffff7g14/af8bg15/7g10/7ffffff44g21/ddg11/56g16/eg12/6fffddg11/cffffd5ffffffeg11/ef",
  "fff7g16/d4g183/6f7g21/effaffbffeaffff22fdffbffff73ff2fffafffffff6ffe6ffffbbfbffaff1f7b",
  "g10/733fcffff"]

/-- Packed bitset 48 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask48 : Nat := sunMask% [
  "g146/8fffffc45ffffffag14/8fdeffffffffeg17/8cffffffd6ffaf32fffffffff777ffff33fffdffffef",
  "32ffbfbbg21/513fff5g153/2f4g27/6f6fff7fdg17/dfff3f5g15/afeg11/5g35/dg13/bfff66ffbfeg18",
  "/eafefffff7fffeg13/bffbff7f7eaf6f6ffffffbbfaf62ff3ff7bf7g14/aafbffbff3f7g17/6fbg146/2f",
  "fff474fffffeg15/cedcfffe5fffdfddg14/eef8ff5f4g10/bdffffffaff7fd9ffdfdffffafag11/dfffb7",
  "bffffffff7f59ffd27ffffcfcaf8afeffbg18/8dfafeaffbg25/bffaafffffffdfdfbfffffbfbbd9bfffff",
  "ffabfafffefeefbafbg14/dfdfbfd8dffff5fffff045g21/cddefffffffff5f7g14/ccdg10/6fefffdbfff",
  "ffbfffae1fffd5f7ff7f76ffbfbeffcffffff7g11/537ff66f7ff3feag25/ccfdff6a6fff767eeg13/eeef",
  "ff1ffdbfeaefbfffffffe766ff3ffdbffffffff6feaffefeefdffcff5f7dffffffff5f77g14/eg53/efeff",
  "f7f6g15/ef6fff6fffff7f7fff6g29/7g12/6fe6ffffffffaffag14/bffbf6a7fbf7ff66g14/afaff7f7b2",
  "g14/773ffebffbfffffff73f37ffffafffafbbg15/733ff2ff3g151/effefffeffeg13/eefeeffe7g22/ef",
  "fff7f7eg15/77e6f7fffff7f7ffff6f66g25/7f777ff77f7ffffe6ff55fffffffeg26/6f67g13/ecfeff7f",
  "5f7g19/eefeef7f5fff6ff6fffefefffcfeff7f5fffffffff7ff7fff74f7ffdfdffadfcg20/ag14/eg14/e",
  "cfcffbff8ffeffafffdffffafffffaff8g17/afffef8g20/eefffff0ff2ffffffffeefeg13/eafeaffffff",
  "f7fdd7g13/e8cfff7f6b2f6b6f2ff9dbbff77b3fffc82fff7f7fefffefffffffdbf9bg26/dfdff6766ffff",
  "ffeg13/effeeffd4g22/dffff7fddff7ff6effffffff766effffffffdffff6ff6efffffffddfcff5d5g11/",
  "55fffffffff1ff7f99dfffbbg16/9bdfffffffffdfdg15/b9ffffbfff7fff7f7fffffffb77f7g13/bfff7f",
  "fbffffbbffffdb5g15/df5f7ffffe7f1ff7g20/efffef7ffffffff46g16/9ff5ff8ff7ff77fdffbfffffae",
  "f2fffff7fffff2ff66fffffffdffffffff9ffffffff7ffb7fffff7fffffffcf65g20/ddddfffffffff655g",
  "15/dddg14/ddg12/dfffdd5f7ffff7fffeffffdcfdffddg10/dff5ffe45f7g295/ecccg20/eefcff6eg28/",
  "7f4fffeeeeffffffffef76g27/cffffff5dg11/7ffeeeffffcfdeff9ccfffeefeg14/8dfeffffffff6546g",
  "22/efffaf6g11/66ffed47fffff7g20/bg17/dg34/bfffafff7g24/affbffabfef77g11/aafeff62fffff7",
  "faff22ffffaag22/73fff7f7ff7fd7ffadcfffbffbg17/bfff7fbfffddg16/ddffff7e3ffe7f7fffffffff",
  "7e7ffbd9bfffff7g14/af8bg15/7g10/7ffffff44g21/ddg11/56g16/eg12/6fffddg11/cffffd5ffffffe",
  "g11/effff7g16/54g183/6f7g21/affaffbffeaffff22fdffbffff73ff2fff2fffffff6ffe6ffffbbfbffa",
  "ff1f7bg10/733fcffff"]

/-- Packed bitset 49 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask49 : Nat := sunMask% [
  "g146/bfffffc4g22/8g11/eg17/ccg23/7g22/bg24/7fffff5g153/bf4g29/6g23/dfffff5g65/dg17/eff",
  "fffeg105/bg19/eg148/6ffffdfcg21/dedfffff5g22/effffdf4g10/bdg41/7g11/5ffff7g155/c4g22/c",
  "dg28/ccg59/7g11/5fffff6ffffbg28/dffffffb7ffff7g18/efffdg18/77g27/dfffffdf7fffffffffdf7",
  "g71/eg82/6g11/bg17/bfffffb7g29/7g34/bg11/ag18/7g184/effffff7g22/eg24/7g16/eg30/7ffff77",
  "g10/d5g34/6g17/cg47/efffffcffffff5g16/75g33/bg30/dg83/2g59/cdfffff7g10/9fffff77g27/dbg",
  "173/3ffff9fdfffbbg16/9bdfffffffffdg18/dffffbg18/77g15/bffffffbg10/dfdg123/bg71/dddg10/",
  "eg17/dg16/dg30/eg10/dg11/dffffff65g298/cg23/eg83/eg23/eg18/eg16/8dg141/bfffffff7g63/bg",
  "37/7ffff7fffffadffffbg24/7g23/dfffff7g17/7g28/ag36/cg22/ddg29/eg17/dg59/cg213/bg11/dg3",
  "5/bfffff9g22/"]

/-- Packed bitset 50 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask50 : Nat := sunMask% [
  "g146/ag31/deffffffffeg17/9fffffffdeffff33fffffffff77fffff37g14/bfbg28/7g295/bfffffffff",
  "eg19/afeg23/bffbffffffag10/bbfbfe3ff3ff7bf7g15/efffffff3g19/eg148/2ffff6feg21/cfdcfffe",
  "g22/eefcffff4g10/bdffffffaff7ffbffdfdffffffbg11/dfffb7bg15/2fffffeffafeeffffbg21/bfeeg",
  "31/aag17/bffffbbfffffffbffbfffffeeg19/dfffbffcg11/eg26/eg11/7g27/7ffffffbfffffbfffbfbf",
  "ffffffff7ff7fffffefffffffff7g13/7fff7f7ffbffag28/dfffeg23/efffffffdbffbg11/7ffffffffbf",
  "fffffff7ffbffeffeffffdfffffdg80/efeg21/efefff7fffffff7fff7g29/7g12/eg11/affbg17/bffeff",
  "fffffeg15/afafffffbg20/ebffbffffffffbfffffffag23/bbfffffbg151/effefffeffeg13/effefffe7",
  "g22/efffffffeg15/77e6f7fffffff7ffff7ff7g29/7ff77f7fffffeff77fffffffeg26/efeg15/cffffff",
  "dg22/efeefff7g10/efeg10/7g12/7fff76fffffffffeffeg20/ag14/eg29/bffffffffag26/efffffcg20",
  "/eefffff2ffaffffffffeeg15/effeafffffff7fff7g14/8cfffff6b2f7bff3ff9dfbff77f3fffea3g19/d",
  "ffdg33/76effffffeg21/6g33/7g13/7feg13/7g14/eg17/7fffffffff3fffffbffffbbg16/9fdg27/b9g1",
  "2/7f7ffffffff77g15/bfff7ffbg10/dg53/efffef7ffffffff6eg16/bfffffaff7ff7ffdffbfffffaffff",
  "ffff7g17/dg37/67g22/ddg29/dg34/df7g16/dg22/7f7g295/eeeg21/effeff6g31/4g15/effeg34/7dg1",
  "4/eeefffffffefffeffffeefeg15/dfeg59/7fffff7g20/bg52/bfffafff7g35/7g13/afefffafffffffbf",
  "ffbg33/7g10/afeg24/bfff7ffffffdg16/ddffff7effffff7fffffffff7e7ffbfbbfffff7g16/cg27/7ff",
  "fffff6g35/6g29/7fffdg17/dg19/eg208/7g24/bfffffeaffff33fdffbffffffffafffag11/7ffffbbfff",
  "feff9ffbg11/33feffff"]

/-- Packed bitset 51 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask51 : Nat := sunMask% [
  "g146/afffffc4g52/8cg23/7g22/bg30/5g153/bf4g29/6g23/dfffff5g65/dg23/eg45/bg23/bfeg27/bf",
  "ffffbg19/eg148/6ffffdfcg21/dfdg28/effffff4g10/bdg22/ag18/7g11/dffff3g10/9fffffbg89/bg2",
  "9/dg18/84g23/dg28/ccg59/7g11/7g10/bg36/7g22/eeg22/76g16/efffffeg12/7g83/eg23/eg58/eg11",
  "/ag47/ag41/bg197/eg24/7g22/eg41/eg30/7ffff77g10/d5g34/eg17/cg47/eg12/5g16/75g33/bg53/b",
  "g54/efffff2g59/8dfffff7g10/9dffff77g27/dg37/6g28/dg23/dffffffdg17/7g27/dg19/5g10/3ffff",
  "9fdfffbbg16/9fdfffffffffdg18/dg22/b77g15/bffffffbffffbfffffdfdg17/5g153/df7g21/dfdg29/",
  "dg15/dg35/dfffffdg11/dfffffff7g298/ceg59/4g53/5g16/eeg11/cfffffeg17/dg10/eg130/bffffff",
  "f7g63/bg37/7g10/adg29/7g23/dfffff7g17/7g47/7g41/dg29/eg16/ddg58/dcg225/dg41/dg22/"]

/-- Packed bitset 52 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask52 : Nat := sunMask% [
  "g146/9g31/deg34/deffff32fffffffff7f7ffff33fffdffffff33ffbffbg21/d13fff5g299/66ffbfeg18",
  "/eg34/7effeffffffffbffff7ffffff7g26/bg19/6g148/3ffffefeg21/cg35/df4g10/bdg15/dfdg23/7g",
  "16/37g148/7ffffff6g25/efffffffff7f7g27/7feffffbfffffffffbfbffffff7ff7f77ffbffeffffffff",
  "f7g13/7fff6ffffbffbg25/cffdfffb7ffff77feg19/dffdbffbefbffffffff77ffffffdfffffffff7ffbf",
  "ffffffdffcffdf7fffffffffdg109/7g46/7fe6ffffffffbffag17/bfeb7fbg27/7b2g15/7fffebg11/3g1",
  "1/bfbg17/b3ff3g154/eg23/efffefff7g29/7g17/7f7g17/7g28/77ff77fffffff6fff7fffffffeg51/5f",
  "7g19/effeefff5ffffff7fffffffffdfeffff7g12/7fff74ffffdfdg26/bg35/bff9fffffffffdg13/dg23",
  "/9g56/effeg38/efffffffdbg11/ag20/dff9g27/dffffff6fffffffeg17/effdg30/dfffffffeffffffff",
  "f7g10/dg16/ddffffdg13/dg10/1ff7ffbffffbbg16/9fdfffffffffdfdg21/bfffffff7f7ffffffff77f7",
  "g13/bfff7ffbg10/dg17/df5ffffffeg26/efffeg31/dff8fffff7ffdffbg23/7g17/dg50/dfddg44/dg17",
  "/dddf7g19/dg11/dfffffe75g297/effeg20/effcffeg35/effeg62/effffffdfdeffbfeffffefeg15/dfe",
  "g34/efffffeg17/4g84/efff7g33/ef7g15/efff2g17/eg27/7ffff7fd7ffbfefffbffbg17/bfff7fbfffd",
  "g23/7e7fffff7fffffffff7g13/7g14/bfcbg26/7fffffff6g22/dg11/5g30/6ffffdg16/d5g23/7g17/4g",
  "183/ef7g27/bffebffff22fdffbffffffffefffag11/7fffffbffffbff9f7g12/33fcffff"]

/-- Packed bitset 53 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask53 : Nat := sunMask% [
  "g178/deg10/dfffff5g22/e32g10/5fffff37g10/b3ffffbfffff7fffffdg11/53fffe5g290/7g11/bfeg1",
  "5/affeafefefffffffff7fff7fffffff2fe2ffffe66faffffffffbbfbfe2af3fe2ffffffff3ffb3ffffaaf",
  "ffee7f3ffbff6g13/e67fc6ffef6ff7effeg18/dfef5fdf7g10/46fffffff6feffffff46f67e6ffffffffc",
  "7ef6f66e46fddff7fffffffeefeff5ff77g13/55d77ffdf57f66ffff7fffffbeg23/eg22/6ffeffffcffff",
  "feafffbdfffeff8ff72c8ffcedfffbffbg15/3fbff6bffffbbddfff2fcfffaffafeaffafbag22/ecffffff",
  "fdffdffcg17/aag14/dfdbffbf9ffffffffbffbbfaafeag13/ecffff99ffbfcafcfffeffeffef76fffffeg",
  "15/dcefffffffffd5fffff57g27/dbfffdff7ff6f86ffffffff7ff7ffffeefffdefff7fbfffddffffff77f",
  "fff57ff3ffafe2f7ag19/effffffeg31/53faaffafffffbfe7ffaf2ffd6fffffff37ffbfaaffaffffffffd",
  "fdfff5g17/effff77g29/ecg21/6feg22/7efffffffffefefff7ffffffeffff7fcg16/ddfffffffffcg12/",
  "effbg19/6eff7f7ffdg14/7feaffffe83ffffffffdffbfd5f97f77fb7fffffff77ff3ffefaff5fef7ff5ff",
  "ff64fffff7fd3fdfef3g145/66ffefeeffeffeg16/effeff6eff7fffffff7ff77fffffff7ffffffff66fe6",
  "f6efffffffeffeffeg12/7ff7g19/eeg11/7f77f6fffeff7ff6ffeffeg13/effeefeeg25/7fffff77g13/e",
  "7f66feefeefffffff77ffffeffeff7ff77f7fffff7fffff7ff77fe7e67ffbfffffafeag23/affcdffffffd",
  "fffffcg23/afff9dbfffdffaffbf9ffffffeffffffffafeffffdefffffffff9dffff9ffbffafcbf76ffeff",
  "6ff6ffeeg17/dcafffffff7ff7ffdff66fffffffffefffffc8ef76f72ffddfffd5ff3fffc27ffdefef7fff",
  "7ffffbffdfdg10/7ffff77g10/77fffffff6efffffeg13/effeef7feffffff7ff6g14/7ffffffff77f6eg1",
  "9/efefef7g11/7fe6ff77ffffeffffff7f7ffffffff33ffff7ff73g19/bfffbfffffff7ffffffff7ffffff",
  "ffbffffffff33g14/7ff7g13/bffb3ffbfbff7ff77f77g11/bffffffffbf6g29/effeef7fff7f7ff7ffeff",
  "76fffffffbg11/2ff66fdffbfffffaeg19/bffbffdff6ffdfffff2g14/67fffffefffffffffefeg15/ddff",
  "ffcfffffdg18/7g27/7fd7fffdf7ff7g12/d77ff7dg10/7fffff7f6ff93ffffeafeffbaeg15/8fffbfdfff",
  "7fffddfffffd7fffffffafefffffe33fa2effffbdfffffffffefc0ffdccfffffffffaafebfffe67f9fddff",
  "a2g10/c4f67g289/aaffef6fff6ffeefeg13/afdfef6eef7fffffff6ff4g17/6ff2ff27ffffbffffffff33",
  "d17fffcf6f33ff7ffffeefffffff3bf9ff3fdfff75d57feaefffag29/bffeff7fffff7ff7ff7ff7g23/3g1",
  "1/aff7ff3ffefffff3ffbffbffbff7g26/7ff57ffffeg23/dfdfff5fdf7fffddff5ff77fffffff7ff7ffff",
  "ddffffffffddg10/efddffefff7g13/5fd77fffffff67ffff5ff5fffffffff7g11/eg19/eg17/dg11/6fff",
  "ffffff6f6g15/6fcg23/6fffffdfffeg11/ef4g162/bg23/7g11/efffffffbfffffffdfafafff2fdg11/ef",
  "ffefefffffffff3fafffbfdfdfff9fdfffffdfffffdf3feffff"]

/-- Packed bitset 54 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask54 : Nat := sunMask% [
  "g178/deg10/dfffff5g22/e32g10/5fffff37g10/b3ffffbfffff7fffff9g11/53fffe5g290/7g11/bfeg1",
  "5/affeafefefff7fffff7fff7fffffff2fe2ffffe66f2ffffffffbbfbfe2af3fe2ffffff7f3ffb3ffffaaf",
  "ffee7f3ffbff6g13/e67fc6ffef6ff76ffeg18/dfef5fdf7g10/46fffffff6feffffff46f67e6ffffffffc",
  "7ef6f66e46fddff7fffffffeefeff5ff77g13/55d77ffdf57f66ffff7fffffbag23/eg22/6ffeffffcffff",
  "feafffbdfffeff8ff32c8ffcedfffbffbg15/3fbff23ffffbbddfff2fcfffaffafeaffafbag22/ecffffff",
  "fdffdffcg17/aag14/dfdbfbbf9ffffffffbffbbfaafaag13/ecffff99ffbfcafcfff6ffeff6f76fffffeg",
  "15/dcefffffffffd5fffff57g27/dbfff5ff7ff6f06ffffffff7fb7ffffeefffdefff7fbfff5dffff7f77f",
  "fff57ff3ffafe2f7ag19/effffffeg31/53faaffafffffbfa7ffaf2ffd6fffffff37ff3faaffaffffffffd",
  "fdfff5g17/effff77g29/ecg21/6feg22/7efffffffffefefff7ffffffeffff7fcg16/ddfffffffffcg12/",
  "effbg19/6eff7f7ffdg14/7feaffffe83ffffffffdffbfd5f97f77fb7fffffff77ff3ffefaff5fef7ff5ff",
  "ff64fffff7fd3fdfef3g145/66ffefeeffeffeg16/effeff6eff7fffffff7ff77fffffff7ffffffff66fe6",
  "f6efffffffeffeffeg12/7ff7g19/eeffffffff7ff7f77f6fffeff7ff6ffeffeg13/effeefeeg25/7fffff",
  "77g13/e7f66feefeefffffff77ffffeffeff7ff77f77ffff7fffff7ff77fe7e67ffbfffffafeag23/affcd",
  "ffffffdfffffcg23/afff9dbfffdffaffbf9ffffffeffffffffafaffffdefffffffff9dffff9ffbffafcbf",
  "76ffaff6ff6ffeeg17/dcafffffff7ff7ff5ff66fffffffffefffffc8ef76f32ffddfffd5ff3fffc27ffde",
  "fef7fff7ffffbffdfdg10/7ffff77g10/77fffff7f6efffffeg13/effeef7feffffff7ff6g14/7fffff7ff",
  "77f6eg19/efefef7g11/7fe6ff77ffffeffffff7f7ffffffff33ffff7ff73g19/bfffbfffffff7fffff7ff",
  "7ffffffffbffffffff33g14/7ff7g13/bffb3ffbfbff7ff77f77g11/bffffffffbf2g29/effeef7fff7f7f",
  "f7ff6ff76fffffff3g11/2ff26fdffbfffffaeg19/bffbffdff67fdfffff2g14/67fffffefffffffffefeg",
  "15/ddffffcfffffdg18/7g27/7f57fffdf7ff7g12/d77ff7dg10/7fffff7f6ff93ffffeafeffbaeg15/8ff",
  "fbfdfff7fffddfffff57fffffffafefffffe33fa2effffbdfffffffffafc0ffdccfffffffffaafabfffe67",
  "f9fd9ffa2g10/c4f67g289/aaffef6fff6fbeefeg13/afdfef6eef7fffffff6ff47g16/6ff2ff27ffffbff",
  "ffffff33d17fffcf6f33ff7ffffeefffffff33f9ff3fdfff75d57feaefffag29/bffeff7fffff7ff7ff7ff",
  "7g23/3ffffffffbffaff3ff3ffefffff3ffbffbffbff7g26/7ff57ffffeg23/dfdfff5fdf7fffddff5ff77",
  "fffffff7ff7ffffd5ffffffffddg10/efddffefff7g13/5fd77fffffff67ffff5ff5fffffffff7g11/eg19",
  "/eg17/5g11/6fffffffff6f6fffffffff7fffff6f4g23/6fffffdfffeg11/6f4g162/bg23/7g11/6ffffff",
  "fbfffffffdfafafff2fdg11/efff6fefffffffff3fafffbfdfdfff9fdfffffdfffffdf3feffff"]

/-- Packed bitset 55 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask55 : Nat := sunMask% [
  "g179/eg39/ef2g17/7g11/3g29/7fffeg291/7g11/bfeg18/eafefeg13/7fffffffbffafffff66feffffff",
  "ffbbfbfe2ff3ff3ffffffff3ffb3ffffaaffffeff3fffffeg13/e67ff7ffff6ffffffeg20/ef7fdf7g10/d",
  "6fffffffefefffffffff6feeffffffffefef6f6eee6ffdg11/efeg20/7fff7ffdfdff66ffff7fffffbg24/",
  "eg22/effeffffcfffffeafffbdfffeff8ff7fd9ffcedfffbffbg15/bfbfffbffffbfddfff2fcfffaffafea",
  "ffffbg23/ecg13/cg17/aag14/dfdbffbf9ffffffffbffbfffffeeg14/dffff9fffffcafcffffffeffefff",
  "fffffeg16/eeg10/7fffff77g28/bffffff7ffefaeffffffff7ff7ffffeeffffeg18/7fffff7ff3ffeg32/",
  "eg31/57ffag11/7ffffffff6ffffffff7fffffaffeg10/dg21/effff77g52/efeg22/7efffffffffefefff",
  "7g41/cg44/dg17/afffff8g23/bg17/affdg11/eg11/dg149/6fffffeffffffeg16/effeffeeff7g10/77g",
  "16/66feff6efffffffeffeffeg12/7ff7g20/eg11/7f77g152/efeg24/affefffffffdg29/afffffffffdf",
  "ffffff9g15/efefffffefffffffffdg11/efebf76ffeff6fffffeeg18/eafffffff7ff7fffff6g10/effff",
  "febef7eff2fffdfffd5ff3fffc27fffefef7fff7fffffffdg17/7g20/6ffffffeg21/eg33/7ffeeg23/ef7",
  "g14/effffffffeg17/73ffff7ff7g20/bfffbfffffff7ffffffff7ffffffffbffffffff3bg14/7ff7g13/b",
  "ffb3ffbfbffffffff7g21/bf6g29/efffef7fff7ffff7fffff76g19/7ff66fdffbfffffag26/dffeffffff",
  "ffag14/67g15/efeg15/ddg64/df7g40/7g434/baffff6ffffffeefeg15/dfef6eef7g31/6g17/3bdf7fff",
  "cf6g11/efffffff3bffffbfdfffffffffeaefffbg29/bg65/efffffbfffffbg35/7fffffeg23/dfffff5fd",
  "ffffffdg22/ddffffffffdg11/efddffeg17/dg17/5ffdfffffffff7g31/eg29/eg11/6g17/eg23/efffff",
  "dg204/7g11/efffffffbfffffffdfafefff2fdg11/efffeg11/3fbfffbfffffff9g13/df7feffff"]

/-- Packed bitset 56 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask56 : Nat := sunMask% [
  "g196/7g24/7g16/77g40/77g445/7ff7g22/dfff7fff7g10/57g16/57ff7f7g14/7ff77ffdff7g17/7g13/",
  "55d77g13/7fffffbg55/dg10/bdfffffffff7bffffffdfffbg18/3ffff7bfffffbdg21/bg24/dg47/dfdbf",
  "fbg35/dffffb9g42/ddg11/7fffffdg28/dffffdffffffff7ffffffff7g12/dffff7fffffdfffffff77g76",
  "/57g56/dg22/77g30/dg75/7fdg16/ddg78/dg14/dffdg26/dg209/7fff7g10/77g16/77ff7f7g27/7g360",
  "/ddg14/dg19/ddffffffbfffdfffddffbffffffffdg16/dfdg36/7g63/7f7g44/77g11/7f7g14/7fffbg23",
  "/bfffffff7g27/3g31/bg11/7fff7ff7g58/7g14/77g19/bff77g40/7ffffffffbg50/dg66/7g16/7g56/d",
  "fffffdfff7ffffdfffffd7g17/7fffffffffdg12/7fffddg28/7g310/7fff7g25/7fff7g31/7g17/7fff7f",
  "ffdf7ff7g22/7fffff75df7g109/bg71/dfffff5fdffffffdffdff7g16/ddg44/5fd7ffffffff77ffff5ff",
  "5g59/dg21/7g230/bg55/bfffbfdg35/dfdfffbg22/"]

/-- Packed bitset 57 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask57 : Nat := sunMask% [
  "g221/7g355/7g11/bg21/bg13/7fff7fffffff3ff7fffff77g11/bfffffff3ff7ffffffffbfffffffffbff",
  "fffff3g20/7ffffffff7g25/dfff7fff7g11/7g17/7f7g17/7fff7ffdg34/7fff7fffffff77ffff7fffffb",
  "g55/dg10/bdfffffffff7fffffdfdfffbg18/3fffffbffffffddfff3g11/bffffbbg23/dg47/dfdbffbg17",
  "/bffbg14/dffffbffffffbg36/ddg11/7fffffdg28/dffffdff7fffff7ffffffff7g17/7fffffddfffffff",
  "7ffff77ff3g67/53ffbg11/7g23/bffbffffffffdfdfffdg22/77g52/7g24/7g58/dg35/7ffffffffdg14/",
  "7ffffffffdg14/dffdg26/dg173/7g39/7fffffff7ff77fffffff7ffffffff77ffff7g27/7g35/7f77g289",
  "/77fffff7g24/ddbg10/7fffff7g21/7ff7fffdfffddff3ffff77g19/dg17/7g56/7ff7g23/7g71/73ffff",
  "7ff7g24/bg16/7g17/73g14/7ff7g13/bffffffbg11/7g20/bf7g35/7fff7g10/77fffffffbg14/77fdg35",
  "/dfffffdfffffbg15/7g33/ddg29/7g34/df7g44/bfffffbfffffbg26/7ffffdg24/7ffbffffffdg12/7ff",
  "fdg11/bg12/ddfffbg11/7f77g295/7g29/7fff7g31/7g17/7fff7fffdf7g27/dg15/bg47/7g26/7g14/7f",
  "f7ffffffffbg41/7g29/dfffff5fdffffffdff5g11/7fffffffddffffffffdg35/dg17/5ffdfffffffff7g",
  "49/dg11/7fffffffff7g49/dg242/dg41/dg15/7ffffff"]

/-- Packed bitset 58 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask58 : Nat := sunMask% [
  "g179/eg16/7g24/7g16/77g11/7g28/77ffff7g434/d7ffff6g25/dfef5fdf7g10/d6g16/c6f6feeg14/66",
  "fe6ffdff7ffffffffeffffffff7g13/55ff7ffdfd7fffffff7fffffbg24/eg30/dfffffeffffbdfffeffff",
  "f72effffedfffbg18/3ffff7bg17/affafffffffbg23/ecfffffffdg39/dfdbffbg13/bffaeffeg14/cfff",
  "f99ffffdffdfffeffeg11/eg16/eeg10/7ffffff7g28/bfffffffff6fa7ffffffff7ff7fffffeffffefff7",
  "fbg11/77fffff7ff7g35/eg31/57ffeffeg11/efffff7ffffffff7fffffeffeg14/dg17/effff77g29/ecg",
  "59/eg10/effff7fcg16/ddfffffffffdg35/effffffffdg22/e8g23/bg20/dfefffffffffeffffffffdffd",
  "g149/6eg11/eg16/effeffeeff7g10/77g16/66fe6f6efffffffeffeg15/7ff7g20/eg11/7f77g146/bfff",
  "ffag26/ag44/bffffffffaffbffffffffeffffffffeffffffdg10/bdffffbg11/effeffefffffeeg18/eag",
  "16/eg16/c9effeffaffddfffddffbffffag20/dfdg27/77fffffffeffffffeg13/effeefffeg33/77feeg3",
  "7/7fe6fff7ffffeffffff7f7ffffffff73ffff7g35/7g59/bfff7fffffff7fff7f77g22/6g29/effeef7ff",
  "f7g10/76g19/6ff6efdffbfffffaeg19/bfffffdff7ffffffffag14/77g34/dg66/7g40/7ffdfffffeefff",
  "ffeeg15/cfffffffff7ffffdfffffd7g19/efefffffdg16/ddfffffffffeeffffffefffdffdffe6g10/d5f",
  "f7g290/effef6ffffffeefeg13/efffef6eef7g10/4g20/6ff6g14/77f77fffcf6g11/eg10/dff7fdg159/",
  "57ffffeg23/dfdfff5fdf7fffddfffff77g15/ddffffffffddg10/efffffffff7g13/5fd77fffffff77fff",
  "f5ff5fffffffff7g31/eg17/dg21/7feg15/7feg29/dg17/5g162/bg23/7g11/eg15/dfafefffafdg11/ef",
  "ffeg11/3fbfffbfdfdfff9g15/7ffffff"]

/-- Packed bitset 59 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask59 : Nat := sunMask% [
  "fffffafbaeffffaeg15/bfffbffaffbffeffefffffefffffffbaefaffffffffeeg16/aefafffefefbbg16/",
  "bg11/bffffffaefbffafffff8cg52/84f3fff4ffffaff7fffffffff7fffffff7ffedg10/bg30/7g148/7ff",
  "ff755g29/effffeg16/7f5f7fff5f7ffefffffddffff76f7ffffffffd5f7fffffff7g12/7g12/dffff47f7",
  "fffffbfffffffbfeg19/afffefffffff7f7fff7fffffff3fefefffff2fffefffffffbfbfefff3fff3f7fff",
  "6f3fff7fffff2fffffff3g19/ef7ff6ffef7f4ffffeg20/ef7ccf7g11/effffffffe6f7fffffff7f6g10/7",
  "ff6f7fff7f7dg11/effefffffff757fffffffff7f7f7ffd7ffff2ffffdfcg28/eg10/dg12/effffff4ffff",
  "feffffbdfffffffff7fffffdedffffbg17/77g11/dffff2g10/9affffbag20/affag10/dg21/ag17/bffbf",
  "fbfffffffbfffffffffefdg17/9ffffff9ffffffffeff8cg23/dg13/7g14/84g11/6fffffdfffffff7ffbg",
  "11/7ff7fffff6ffffffff77g11/7f7fff7f7ffbffag32/eeg22/e6fffffff3ffeeg10/76fffffefaffffff",
  "ff77ffffaff2fffffffff7g22/6ffff75dg28/eg22/7ccg22/76g11/6fffff7g27/7g12/eg11/affbg19/d",
  "eg23/affbg14/9ffbffffffffbffbffffffffbffbffaffffdg27/bg149/effefffffeffeg20/eff7ffffff",
  "f7fff7fffffff7eff7fffff6fffffeg13/7fffffff7ffff77f7f7fff7g21/7f7ff77f7fffffeff55ffffff",
  "feg17/eff8cffffeff7g14/aff6fffdg16/76f6ffaffefff7fffff7ffffeff7ffffffffb5g16/36fffffff",
  "ff9eg26/affffffffeffefffffeg25/dfffffbfffffbfffbfdg12/eg11/dg10/9ffffffeffbff2ffeff4ff",
  "fffeeg17/dfafffffff7fff7g14/8cfafff6f2f7aff6ffbdfbff77f3fffef3fffefef7f7f7fffffffdg30/",
  "bffbf336fffffffeg21/efffffffef7g12/b7fffffffbf7f6feffffffff77fafffffff7f6fef777g15/bg1",
  "3/7g10/3ffffbfffffbbg16/bg29/bbg12/7fffffffffb77g15/bf7ffffbg11/7g28/9g27/ef7fffffffff",
  "ef7fffefffffff3g11/7fffefdg17/7fffefffffff7fffffdfffffdg27/efff4fffffefeg15/dg29/5f7g3",
  "3/5f7fff7fffffff7g21/5fffff7g441/bfcffffeefeg15/dfef7aef7ffeff6g25/7aff7g13/7aff7f7eef",
  "6f3b7f7f7eff6fffffff3bg17/aeg33/bfffff7fff3fffffff7fff7g11/2fffffffff7feg11/af7fff2f7f",
  "ffff3fff3f7fff3g27/7f7fffffbfdbdg25/bf5fdfbfffffff5fff7fffffff7d5f7fff5fffff7f7fdfffff",
  "ff7f7ffbffbf7fff7g13/dg17/5f7g10/7fffff1fffffbg23/9g23/bg11/bfffff9g17/dg23/1g17/9g188",
  "/7g11/efffffffff7f7g11/6fdfffffff7f7fffffeg11/7fffff6fffffffdg13/7f7ffffff"]

/-- Packed bitset 60 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask60 : Nat := sunMask% [
  "g146/afffffccg52/8cg23/7g22/bg30/7g153/7f5g29/eg23/dfffff5g17/eg47/dg13/bg29/ag25/bfff",
  "ffffffag11/bfbfefff3fffbg17/efffffff3g19/effff6ffef7f4g25/ef7ccf7g11/effffffffeeg22/7f",
  "f6f7fff7g14/effefffffff757g22/6ffffdfcg28/eg23/effffff4g10/bdfffffffff7g12/bg17/77g11/",
  "dffff3g10/beffffbg21/affeg32/ag17/bfffffbfffffffbg36/dg11/8cg23/dg13/7g14/ccg28/bg14/7",
  "fffffeffffffff77g11/7f7fffff7ffbffag32/eg23/effffffff3g14/7ffffffffbg14/affag93/eg23/e",
  "g45/7g312/effeg20/eg23/eg44/7g27/7f7ff77f7fffffeff55fffffffeg20/ccffffeff7g14/eg29/eff",
  "eg14/eg12/5g16/76g10/eg26/ag49/bfffffbfffbg26/dg20/bff2ffeg29/efffffff7fff7g14/8cfffff",
  "6f2ffffffffbdfbff77f3fffef3fffffff7fff7g43/776fffffffeg21/efffffffeg39/7feg45/7g10/3ff",
  "ffbfffffbg17/bg29/bbg22/b77g15/bffffffbg11/7g56/ef7fffffffffefffffefffffffbg87/efff7g2",
  "3/dg29/dg77/7g441/bfdffffeg18/dfef7aff7ffeff6g43/7aff7g25/3bg17/bg34/bg57/bfffff3fffff",
  "ffbfff3fffffbg27/7f7fffffbfdbdg25/bf5fffbg21/dfffff7fffffffffdfffffff7f7ffbffbg37/5f7g",
  "10/7g77/dg41/7g17/dg226/dfffffff7fffffffeg11/7g13/dg13/7f7ffffff"]

/-- Packed bitset 61 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask61 : Nat := sunMask% [
  "g221/7g389/bg13/7g11/3g21/bfbfffff3g11/3fffffffffbfffffff3g29/7fdg27/7fff7g31/7g15/7f7",
  "fff7ffdg47/7ffffdfdg39/dg19/dg10/bdfffffffff7fffffdfdg22/7g12/dffff3g10/bfffffbg57/bg1",
  "7/bg43/bg43/dg47/dfffffff7g14/7g17/7g14/7fffff7ffbffbg65/3g14/7g17/7fffffbffbg37/77g52",
  "/7g24/7g46/7g347/7fff7fffffff7fffffffff7g32/7g35/7ff7ffffffff7dg28/ddg29/dg16/7ff7ffbg",
  "29/bdg166/3fffff7g24/dfbfffffff7g27/3f7bff7fffdffff7ff3fffff7fffffff7g89/7g23/7g29/7g4",
  "2/3ffffbfffffbg17/bg54/7g16/bffffffbg11/7g58/7g35/7fffffdg97/dg65/df7g481/bfdg23/dfff7",
  "fff7g31/7bff7g13/7bff7fffff7f3g18/bg17/bg34/bfffffffff7fffffff7fff7g35/bf7fff7fffffff3",
  "g39/7g37/5fdfffffffff5g11/7fffffffdfffffffffdg53/5g12/7fffff7g358/dg41/dg15/7ffffff"]

/-- Packed bitset 62 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask62 : Nat := sunMask% [
  "fffffafbaeffffeg16/bfffbffeffffffffefffffefffffffbg30/aefafffffffbg29/bg12/efffffccg52",
  "/ccg226/7ffff75dg29/effffeg24/dg10/dfffff7g53/7g38/ag13/7g11/bg21/bfffffff3fffbfffffff",
  "3fffffffffag27/effffeffef7fcg25/ef7eef7g11/effffffffeefffffffff7g12/7ff6f7fff7g14/effe",
  "g32/6ffffdfcg28/eg10/dg12/effffffcg10/bdfffffffff7g43/dffff3g10/beffffbeg20/affeg32/ag",
  "17/bfffffbfffffffbg29/bg18/ccg23/dg13/7g14/ccg25/7g23/6g23/7fffff7ffbffag32/eg23/eg23/",
  "7ffffffffag14/aff2g32/6fffffdg53/eeg22/7eg45/7g312/eg23/eg10/7fff7ffffffffeg50/7g26/7f",
  "f7fffffeff5ffffffffeg17/effcfffffeg17/eg23/7ff6ffaffeg194/2fffffcg24/dfbfffffff7fff7g1",
  "4/ccfffffef2f7bff7fffdffff7ff3fffef3fffffff7g47/7fefffffffeg21/efffffffef7g23/7g12/7ff",
  "eg56/3ffffbfffffbg17/bg53/b7g16/bffffffbg68/ef7fffffffffefffffefffffffbg17/dg69/eg11/e",
  "g15/dg101/dg447/bfdffffeg18/dfef7eff7ffeff6g26/bg16/7bff7fffffff3ffffffeff7g26/bg34/bg",
  "21/7g35/bfffff3fffffffbg39/7g37/5g11/dg12/ddg13/7fdfffffffff7g43/5g12/7fffff3g71/bg59/",
  "bg224/7fdg15/eg17/6g23/7ffffff"]

/-- Packed bitset 63 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask63 : Nat := sunMask% [
  "g146/eg60/eg403/ag25/bfffffffffeg11/bfbfefff3fffbfffffff3fffffffffafffffff3g19/effff6f",
  "fef7fdg25/ef7fcf7g11/efffffffffefffffffff7g12/7ff6f7fff7ffdg11/effefffffff7dg23/2ffffd",
  "fdg28/eg30/cg10/bdfffffffff7fffffdedg35/dffff2g10/deffffbg24/eg32/ag17/bfffffbfffffffb",
  "fffffffffeg19/9ffffffdg11/cg24/dg47/dfffffff7g14/7ff7fffffeg23/7fffff7ffbffag32/eg32/3",
  "g14/7ffffffffbffffffff7fffffaffag93/eg23/eg11/eg33/7g312/eg23/eff7g11/7g17/6g19/7g12/7",
  "ff7g32/7ff7fffffeff5dfffffffeg20/ccffffeg24/dg22/effeg27/dg16/7eg10/eg26/ag49/bfffffbf",
  "ffbg14/eg11/dg10/bffffffeffbff2ffeff4fffffeg20/afffffff7g19/efffffef2f7bff7fffdffff7ff",
  "3fffef3fffefef7fff7g53/eg21/eg33/7g27/ef77g41/3g28/bg29/bg24/7g16/bffffffbg68/ef7g15/e",
  "g19/7fffffdg69/eg11/eg15/dg65/df7g483/dffffeffeg15/dfef7eef7g31/7bg16/7bff7fffef6g19/3",
  "bg17/aeg33/bg57/afffffafffffffbfffbg45/dg29/dg37/7g11/7g11/7g44/7g326/7g11/eg23/7fdg15",
  "/eg11/7fffffefffffffdg15/7ffffff"]

/-- Packed bitset 64 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask64 : Nat := sunMask% [
  "g146/9ffag15/75g11/dafffffffff77fffd65g16/656fff632g10/5fffff33g10/33ffffbaff9fdafffff",
  "fffdfffff9f13fff65g290/3fff3f6f76ffbfefff3f7g12/aefff6fff7f7fffff667g15/662f6f7ffffffb",
  "bfaf62af3ff33fefff6f3ff33ffffaafff6a2f3ffbffeg13/e67g145/63ffff6f7fffbg17/cfcg35/4g10/",
  "bdfffcfffff23cfffcfdfffbg11/7b4ffff37fffbbg11/b4ffff9fcafebfeffbfffffdffdg12/bfedfffff",
  "ffefffdfcg17/aafffffffd9ffbffdfdbfebf8ffffffffbbfbffeffeeg13/edffff99ffbfcbfcbff3ffaff",
  "b77fffbefafffffbfffffffffeeefffffffff77fff7666g21/6feffffbfffffbfff3e22fffefeff7f77fff",
  "faefff7a2ff77ffffbfffff7fb3ffb673ff3fe6fe3f6ffffffff17f5ffffffffcffdff6fffff77fefffdfd",
  "g17/57febffefffffffc5ffff2bfc6ffffffff7ff7feffeef5dfc6f55fdfffdffff15g10/3fffff6g11/3f",
  "7g17/4g45/efefffffffffef6fff7g11/7f4g15/7fdfffffffffc1fceffffffffbffaff771bfffffffdfff",
  "ffcdffff57f6g22/682fffffffdfffbfffffff77f33fffffff73ff3ffffaff5b692f737bffebfffff1f93f",
  "c1ef3g145/6ffeffeffeffffffag13/effeafef7g10/7f77g15/762g11/bfe77e2feg11/77ff3fffffbf7f",
  "7f3g16/73ff7777f6dff6ff77fffffffef7757ffffffffefefefedffffffdg23/577g13/e5f76fefffeffd",
  "5fff77f7ffefffff7dcfff777ffffddfff7df77fe7477f3dfcfff77effbfffff3f5fffffffffbfdaffffdf",
  "ff77fefffd5cg17/8ff7f7afffddfffb57cff77ddffff5fffffffffbffeffff58ffffffffbddfffbdfffff",
  "7fcff2fff2fffffffffefef9fd9ffffffffafeeafffffff7ff7ffffc4g16/c9ef6fef2fffdbbf9fff3ffff",
  "23fefef6f7ff77fffffffdfd9bg13/1ff1bfffffffd7fffff77fffffffefffdfffffffffefffefff4g10/7",
  "4g17/dfff6fffefffffffff6fefffffffff5fef7g11/5f4ffff77fffeffffff7fffff74fff41ff2f677fff",
  "bbffaf5g11/8fcfafffffffdfdfffff6feg17/bg13/c56f6g13/bfff3fffffff7bcf3f137fffbdfffffddf",
  "ffff4fbf6ffe7g13/1f53ffffffffeffeef5fffffff57ffff776g15/72ff6ff66fdffbfffffaef2fdfffdf",
  "5fef7ff77fffffffdf5aefff7bffag13/567g15/efffffddg10/ddg16/45g39/7f77ffd5f7ff7f7fffffff",
  "ffd5d7ff57g16/5557f11fd3f7f77ffbbffffdfd9bfffffff9fffbf5fffff57fffff57d7g15/517ffbffbf",
  "d9dfffffffff37d13fdd5f7fffffffbffbbffb593f9f79ffbbg10/d5557ff7ff7ff7g24/efffff6g11/6f6",
  "g32/76fffffefeffffffff7ff7g14/77g10/7fffff7ff7fffffffeffeg20/effcff6dffff7ffeg23/effef",
  "feffffffffeffeg20/efffff7ffffffffdfffdg10/effeff99fdef637effbfefef5759ffffffffafcfef6f",
  "6g10/d44eg15/46ff6ff27fdfdbff87f06fffffffffcf6g19/11f9ffbfdfffffffffd55fffbg11/bffffff",
  "f7g13/ag15/7feg17/bfef7fffffffffbfffafafffafef7fefbfffbfafffefff7g23/7fbf57fd7febfffff",
  "bffbfffdfbfffffffdfdfbf5f5fff57dffff7f57g15/5d7f6b7f3fdbffbfcf757fffffffef7f7g13/5b593",
  "fffffffebffff5g12/5g31/efffffffff7f6fffffdg23/6fffffffffdf7fff7f6fffdg17/dfdfffdfdfffd",
  "g11/7f4g158/bfffbfbf7g15/ef7g12/46g15/d8afeff22fdffbbfffffffefdfefef7fffffff3faffabfdf",
  "d9af9f7bffffdfffffd13fefdff"]

/-- Packed bitset 65 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask65 : Nat := sunMask% [
  "g146/9ffeg28/dag34/defff632g10/7fffff33g10/b3fffffag20/9f13fff6dg290/bfff3fef76ffbfeg1",
  "8/aeg33/7eefef7ffffffbbfff77ffbff73fefff6fbffb3ffffeaffffbffbffbg164/e3ffffeg23/cg37/4",
  "g10/bdg11/dfffcfdg23/7g16/bdg148/7g11/befeg15/efefffffffff7g29/6feffffbfffffffffbe3fff",
  "ffffff7f77fffffefffffffff7g10/7ff7fff6f7ffbg34/effffff7g25/dfffbg11/7ffffbbfdfffffffff",
  "7g11/dfcffdffdffffffffd7g16/eg31/6g57/ef6g45/e7ffeffffffffbffag19/eg31/7bag32/3fffffff",
  "efffbfbg15/bfb3ff3ff3g145/efffffefffffffffbg13/efffafff7g29/7fag14/77f7g14/7ff7g11/bg1",
  "6/73ff77f7fefff6ff77fffffffeg51/5g21/efffeffd5ffffff7fffffffffdffffff7g10/df7ffe74f7fb",
  "dg28/bffbg35/bfffffbfffdg28/bffffffffbg15/dg40/affeg38/efffffffdbg11/2g23/9g14/dff1fff",
  "fffffdffffff77fffffffeg13/efffefff6g29/dfffffffefffffffff7g35/7g10/7ffffffcfffd1ff7ff7",
  "7fffbbg16/9fdfffffffffdg42/77f7g13/bfff7g13/9f7g17/5fffefff7g64/afffff77fdffbffffffffa",
  "fffffffffeffff77g34/e7g33/ddg59/77ffddf7g38/55d7g295/effeg20/effcffeg35/effeg62/effeff",
  "f9ffeff37fffffefeg15/cfeg33/4g19/7fffffffffef6g38/5dfffbg11/bg21/eg35/bfef7g15/efffafe",
  "fffeg11/eg27/7ffff7ff7ffbfffffbffbg17/bfff5ffff7dg23/7ffffb7f3fffffbfff7g13/7g14/bf9bg",
  "26/7g73/6g17/7fffdg17/dg25/dg182/ef7g29/debffff22ffffbffffffffefffefefffffffff7fbfffbf",
  "fffbbfbf7bg11/33fefdff"]

/-- Packed bitset 66 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask66 : Nat := sunMask% [
  "g178/dag10/7fffff5g16/e5efffe32g10/dfffff3g11/b3ffffbg23/13ffff5g578/63ffff7fffffbg55/",
  "cg10/bdfffffffff73cfffffdfffbg13/dffff3ffffbbg11/bg152/eg11/eg16/eeg10/7ffffff7g23/eff",
  "ffbfffffffff7fafffffffff7ff7ffffeeffffefff7g11/7fb7fffff7ff7ffffe7feg59/5ffeg11/efffff",
  "6ffefffffffff7ffffeffefffffffffdfdfffdg22/7g31/cg45/efeg11/efff7g11/7fcg17/dfffffffffd",
  "g15/bg19/eg31/e8bg11/bg10/bg12/bffffaffdfefffffffffeffffffff9bfddffbg145/6g29/eg20/77g",
  "16/7eg13/efffeg14/7ff7g28/7fff7f77f6ffffff7ffffffffeg17/efeg32/7g18/efefffefffffff77ff",
  "ffefffff7fffff77g10/7ff77ff7f77ffdfffff7g30/dffff7g35/ddffffdfffff7g24/dg10/ddffffdfff",
  "ff7ffff3fffafffffffffefeg13/bfeeag10/7fffff5g16/c9ef7fff2fffffff9fffbffff2ffffefff7fff",
  "7fffffffdfdg15/1ff1fffffffff7g14/eg13/efffefffeg33/7fffeg25/7g11/7feffff7ffffeffffff7g",
  "10/63ffff6g23/bfeg51/efeg15/bfff7fffffff7fef7f33g22/6g35/5fffffffd7fffff77g19/6ff6efdf",
  "fbfffffaefffffffffdfefffff7fffffffdg11/ag14/77g33/ddg17/7g46/df7g40/7g147/7fffff7g24/e",
  "fffffeg13/7g39/efeg11/7g14/7g17/7g10/effeg20/effeff6dg31/efffffeg11/eg39/dg17/dffeg11/",
  "eg17/eg16/5g23/3fffffbg18/6g22/9g15/dg94/eg54/7g49/77g16/dg30/7g17/7g26/7g31/eg17/dg23",
  "/6fffffffffdfffff7fefffdg23/dfdfffdg13/5g197/5g16/d8affff22ffffbg12/eg11/3ffffeffffdff",
  "ffffbg11/33ffffff"]

/-- Packed bitset 67 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask67 : Nat := sunMask% [
  "g146/9g31/deg16/5g16/656fff632g10/7fffff37g10/b3ffffbg21/9f13fff6dg290/3fffbfffffffbfe",
  "g18/aefffffffff7fffffff7g15/762fef7ffffffbbfbf62ff3ff77fefff6f3ffb3ffffaaffffeff3g19/e",
  "e7g145/63ffff6fffffbg55/4g10/bdfffffffff7fdfffcfdfffbg18/b7g16/bfffff9ffafebfeffbg23/e",
  "dg13/cg17/aag17/bffbf9ffffffffbffbfffffeeg19/99ffbffbfcffffffeffff7ffffefeg16/eeffffff",
  "fff7ffffff66g21/6ffffffbg10/eafffffffff7ff7ffffeeffffe7fff7g10/7ff7fff7f7ffbffeg64/5ff",
  "fbg11/7fffffffdfffffffff7ffffffffeg10/dg26/7g77/efefffffffffef6fff7g11/7g42/bffbg52/ab",
  "g11/bg10/bfffffffffbfffffffag21/bfbbfffffbg145/6fffffeffeg20/effeffff7g12/7g17/66g13/e",
  "77e6feg12/7ff7g28/77ff77f7f6fffeff77fffffffeg19/edg30/577g19/efffefff7fff7g11/7fffff7g",
  "11/7df7ffe76f7ffdg73/afffdg13/dg17/efffffcg15/dfffffffeff7fffafffffffffefeg13/effeafff",
  "ffff7ffffffff4g16/ebef6fff2g11/3ffff27fefefef7fff7fffffffdffdg14/5ff1g16/7fffffffeg13/",
  "efffefff6g33/7fffeg21/7fef7g11/7g18/7g10/d3g28/9fdg11/dg40/77f7g13/bfff7g11/7f9bg52/ef",
  "ffef7g14/76g16/2ff7ff77fdffbfffffag12/efffff7fffffffdg26/e7g33/ddg17/7g46/5f7g16/d7g20",
  "/77g297/effeg20/effcff6g35/effeffffffffeffeg35/dg14/effeffb9ffef6f7fffffefeg15/dfef6f6",
  "g12/4g17/6ff6ff6g22/ef6g19/3bfdg20/bg73/7g13/afefffefefffefbfffbfbg31/7ffff7g36/5fffff",
  "dg23/7fffff7f7fffffffff7f7g11/7g16/dg27/7g31/eg41/6g17/efffdg23/dfdg200/ef7g12/7eg15/d",
  "aafeff22fdffbffffffffefffeg11/7fbffabfdfffff9ffbg10/d33feffff"]

/-- Packed bitset 68 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask68 : Nat := sunMask% [
  "g146/9ffag15/75g11/dag34/5efff632g16/3g12/3g11/ag14/9f13fff75g578/63ffff7f7g59/cg10/bd",
  "fffffffffabcfffffdfffbg11/7f4fffff7g166/7ffafffffffffefafffffbfffffffffefeg39/6feffffb",
  "fffffffff7e3ffffefeff7f77fffffefff7f6fff7g10/7ff7fff7f7fffffffeffeg11/5g14/6g32/5g15/d",
  "ffff6ffefffffffff7ffffeffeg11/dffffffff75g10/bfffff6g11/3f7g17/7g59/6fff7g11/7f6g28/bg",
  "11/bffbg19/eg32/bbg11/bg20/bfffffffeg11/bfffffffffbfbbg151/6g15/bg17/efff7g30/7ag11/bg",
  "19/77ff7fffffbf7f7f3g16/7bfff777f6fff6fff7fffffffef7777g10/efeg34/7g20/efffeffd5fff77f",
  "7ffefffff7fcfff7f7fffffffff7df7ffef777f3dg10/bfffffbfdg12/bg35/bff7f7bfffddffffdffff77",
  "dfffff7fffffffffbfffffffdg16/dg24/efffbfddffffffffbfeeg38/7g11/dffffffff2ffffeg15/dfdg",
  "15/1ff1ffffffffd7ffffff7fffffffefffdg13/eg33/dfff6fffeg25/7g11/7f4g16/7ffffff7fff43ff7",
  "f7f7fffffffff7g11/bfcg51/ddg16/bfff7g13/1f7g17/7fff6fff7g31/7fffffffdg27/7ff7g14/2ffff",
  "fff5fef7ff77fffffffdf5g23/767g21/ddg10/ddg57/7f7fffd5f7ff7f7g16/7g17/77ff5dff7f7f7g11/",
  "ddg14/7g31/dfffffffffdddg10/7d5fffd5f7g15/5f7g19/df7d7ff7ff7g27/efffff6g53/efeffffffff",
  "7ff7g15/7g10/7ffffffff7g34/eff6g32/effeffeg62/effeff9dffff7f7fffbfffff7f5dg10/dfff7f7g",
  "29/d7ff7ff7ffdfdfffdg13/df7g19/1ffdg14/dfffffbg11/bfffffff7g69/afffffff7fffffffffbg31/",
  "7ffff7ff7g15/dg17/5fffffdg23/ddg28/7f7g15/dg28/5g31/eg41/6fffffffffdfffff7f6fffdg25/dg",
  "17/5g166/7g17/7g29/daaffff32ffffbg12/efff7fffffff7ffffeffffdfag16/33ffffff"]

/-- Packed bitset 69 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask69 : Nat := sunMask% [
  "f1fff1f5fffff3fff7f1fff1f9fff9f3fff5fdfffdf1fff9f5fff5f3fffffbfffff1fff3fffff1f1fff3f1",
  "fff1f9fff1f5fff1fffffff3fff1fffffff1fff1f7fff7f1fff1f7fff7f9fff8f5f3f0f322fafb8a8ff103",
  "11f31351f98a88f113f9f5575ff1f20ffb8b9ff54e4ef10200f11313f13af1fffffff77666fffffff30f1f",
  "fffffff16200f32232f11b11f54644f988f8fcf9e8fefefefa88c8fa88c9fb99d9g13/dccccfaf8cffa88c",
  "ffffffffaafc8fbbbfbf988fdf888c8f999d9fffffffecfdcfffffff8acc8faaaebf999d9fdcffcf646fff",
  "4f5cff667fffffffff4674ff75f5ffddfdff5d7fff4444ff4fccffecccffccfcff5f64ff5555fffccffffc",
  "f4ff5555ffffffff74f5fffffffff644ff6666ff5755ff44ccff151f1fffbbbf37bf3fffffff15111f3515",
  "1fddfddf3fbfbf55555f1f11fffdddff57d57f9db9bf1f31ff151fbfffffff15193fffffff35f11fffffff",
  "17511f373f3f9d999ff5555ff01fffff5ffff23ffff01ffff23ffff19ffff8fffff13ffff4g11/99ffff19",
  "ffff23ffff31ffffa3ffff21fffff3g10/0g11/65ffff67ffff13ffff55fff041f8f4f1f8ff77fff0c0f8f",
  "ffffff351f9f8c8f8f153fffcfcfcfffffffac8ffff6cfefffffff155fbf9c8f9f8c8fff040f8fffffff24",
  "g10/060f8f262fefddffdf4c4fcf454f5f7f7f7f676f6fffffff455c5fffffffcdcfcf5d7fdfcdcccf5f44",
  "ffefccff65c46f65744f777f7f554f5fc554ff55444fffffff65f55g13/6f666f555d5f454ccff02fafff3",
  "c3ff22f2ff8602ff028ffffb53ff8a8aff13fbff4646fff2ffff8affff2a22ff1202ff1393ff02f3ff0f03",
  "ff8a8affffffff0f12ffffffff6202ff2222ff1393ffceefff55f5fefdccff67f6fe4d44g13/ecdccf777f",
  "ffecdccf6f74fffcdcfff5d57f64746fffffff745f5fe4dcff6454ffffffff64fd5fffffffe6f44f67766f",
  "75555fecddcf0f0f0f4f180f6f6f6f2f222f0f045fffffffffbd9f7f3f9f6f666f4f44ffaf88ff0f802fff",
  "ffff1ff13f3f2f3fff200f2ffa2fffffff2ff11g15/333fdfd55fffffff151f9fffffff262f2f04000f8c8",
  "f9f35151f8c988f55ffff66e66f8f00ffac88ff04812f26222f15113fffffffa63f2g13/24f12fffffff06",
  "200f26222f15f11f44444f080f0fff9c8f2a2f2f09400f0a201f3b151f88f88fffffff4cf44f2ff0ffaaaa",
  "ff08882fffffff19517f180f1f88000f08804fffffff2af32fffffff0a009f3b333f591d1f4f4cff6a2f2f",
  "cfb89f666fef0060af022f5f31351ff8a88f153f9f446c4f0f20ffb9fbff10a02f8ca88f35313f1f2f1fff",
  "ffff00200fffffff22f10fffffff02308f222f6f11311f44646f62ffaf6f3a2f6a2f2fffffff62327ff33f",
  "3feafeaf7bffff77777f7f33fffaafff73b33f6222ff73333f7f2ffff2222f63322fffffffe2f32fffffff",
  "622f6f66766f7ff77feeefef999fff5f19ff333fff9119ff1111fff115ff9999ff113fffddfdff9f99ffb9",
  "99ff1191ff1133ffffffff919fffd555ff1111ffffffff31f1fffffffff311ffbfbbfff131ffd555ff000f",
  "0f4f180f666f6f00000f00081ff3373f888a8f557fdf44446f1f0fffe988ffffffff11311f33333f100f1f",
  "81820f00000fffffff20f10g13/2222af1f119f44c4cf000f0fff188f323f2f88888f11111f73373ffffff",
  "f513f9f44545f4f00ffe8f9ff208f2f2f200f15113f544f5f80848g14/0f10fffffff2222af63222ff3111",
  "f4444fff0ff4f5f186f666f6f01f04f0f205f31155f88a8cf11ffdfeeefefff22ffa889ff0084ef0030cf3",
  "1117fffffff8888ff00004fffffff20f94fffffff02024f22326f35115ff6445f010f1f5f1f1f232f2ff9b",
  "88f0f003fb99d9f89888f513fff65444f0f00ffa988fff3a26f03f08fffffff33ff7f81000f11111ffffff",
  "fa1f1g14/23362fffffff45444f1f1f1f4f394f262f2f44454f00011f31951g13/45454f4ff5ffb99fff00",
  "c16fffffff19113f120f1ff001cf00210fffffffb1f11ffffffff6010f33333f11315f4455ff184f1f7f1c",
  "0ff22f2ff8440f1024ff31151fb88c8f11ff9f54454f3f26ffb88cff919d3f102f8f1115ff1f0f1f90040f",
  "31840fffffff3ff50g13/32262f33b73f5c4c4f002f0f4f1f0f667f6f222faf00001f3115ffaf888ffffff",
  "f6ef67f0f08ffaafaff00c02fffffff1111bf11ff1f88000f11f11fffffff20f30fffffff22222f22232f1",
  "1113f44c44fffffff5f5c5f277f3f0449ff8cc8df3d5dffcccf9f5f7f9fffffff8fc8ffacc8ff04ca3f847",
  "c3f15f93fffffff84481f04fc1fffffffa4f91fffffff06481ff66a3f9fd9df444cg146/100f1f4f1a1f2a",
  "2fff8f021f2222bff557ff98aa9f313f9f44465f0ff2ffa98aff0f82bfffffff11133f10ff1f80029f4566",
  "ffffffff21f31fffffff82ff1f66223f11131f4f4e5f151f1fcf9d8f222fff11f31ff0005f31351ff9999f",
  "f13fbf44464f2f00ffa889ff00882f40202f11113f100f9faf88ff119g10/0g10/8200af22262f15151f44",
  "44cff04g10/66f6ff0fc2ffffffff11f1ffffffff13f9ffceccfff00fff8aafff8f02ff02f8ff3333ff11f",
  "1ffffffff888g11/10ffffffff2000ff2afaff1ff1ff6444g146/00fffff180ff33f3ff0020ff0001ff135",
  "5ff88f8ff9bf9ff7666fff48fffc88fff1d13ff2f10ff5f1bffffffff1200ff2000g10/10ffffffffbff9f",
  "f333fffffffff4c4f"]

/-- Packed bitset 70 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask70 : Nat := sunMask% [
  "f1fff1f5fffff3fff3f1fff1f9fff9f3fff1fdfffdf1fff9f5fff5f1fffffbfffff1fff3fffff1f1fff3f1",
  "fff1f9fff1f1fff1fffffff3fff1fffffff1fff1f7fff7f1fff1f5fff5f9fff8f5f3f0f322f2f98a8ff102",
  "01f31351f98a88f113f9f5575ff1f20ffb8a8ff54e46f10200f11313f102f1fffffff76666fffffff30f1f",
  "fffffff12200f32222f11311f54644f888f8fcf9c8feeefef888c8f888c9fb99d9g13/cccccf8f8cffa88c",
  "ffffffff88fc8fbbbfbf988f9f888c8f999d9fffffffecfdcfffffff8a8c8faaaeaf999d9fccffcf444fff",
  "4f5cff666fffffffff4444ff75f5ffddddff557fff4444ff4f44ffecccffccfcff4f64ff5555ffdccffff4",
  "f4ff5555ffffffff64f5fffffffff644ff6666ff5555ff4444ff151f1fffbbbf373f3fffffff15111f3515",
  "1fdddddf373fbf55555f1f11fffdddff55d57f9db99f1f11ff151f1fffffff15111fffffff35f11fffffff",
  "17111f373f3f9d999ff5555ff01fffff1ffff23ffff01ffff23ffff11ffff8fffff13ffff4g11/89ffff09",
  "ffff03ffff11ffff23ffff01fffff1g10/0g11/65ffff67ffff11ffff45fff040f8f4f1f8f777fff040f8f",
  "ffffff351f9f8c8f8f153fffcfcfcfffffffac8ffff4cfefffffff151fbf9c8f9f8c8fff040f8fffffff24",
  "g10/060f8f262fafdddfdf444fcf454f4f7f7f7f676f6fffffff45445fffffffcdcfcf557fdfcdcccf4f44",
  "ffedccff45c46f45644f77777f554f5fc544ff45444fffffff65f54g13/67666f55555f45444ff02f2fff3",
  "82ff22f2ff0202ff020ffff353ff8a8aff13fbff4646fff2ffff8affff2a22ff0202ff1313ff02f3ff0f02",
  "ff8a8affffffff0f12ffffffff2202ff2222ff1313ffcecef755f5fefdccf667f6f64544g13/ecdccf777f",
  "ffecdccf6f54ffecdcff75d57f64744fffffff745f5fe454ff6454ffffffff64f54fffffff66f44f66766f",
  "75555fecdccf0f0f0f4f180f6f6f6f2f222f0f001fffffffff999f1f3f9f6f666f4f44ffaf88ff0f802fff",
  "ffff1ff13f3f2f3fff000f2ff22fffffff2ff10g15/333f5f555fffffff151f1fffffff262f2f04000f8c8",
  "f9f35151f8c888f557fdf66666f0f00ffac88ff04802f26222f15113fffffffa62f2g13/24f10fffffff06",
  "000f26222f15f11f44444f080f0fcf988f2a2f2f08000f08001f39151f88f88fffffff4cf44f0ff0ffaaaa",
  "ff08802fffffff19113f180f1f88000f08000fffffff2af32fffffff0a000f3b333f19111f4f44ff222f2f",
  "cfb88f666f6f00200f002f1f31351ff8a88f113f9f44644f0f20ffb9b9ff00a02f88a88f11313f1f2f1fff",
  "ffff00200fffffff20f10fffffff02200f222f2f11311f44644f62ff2f6f3a2f622f2fffffff62223f7337",
  "3feafaaf73ffbf77777f7f33ffeaafff73b33f6222ff73333f7f2fffe2222f62222fffffff62f32fffffff",
  "622f2f66666f77777feeeeef999fff5f19ff333fff1111ff1111ff3115ff9999ff113fffddddff9f99ffb9",
  "99ff1191ff1131ffffffff111fffd555ff1111ffffffff31f1fffffffff311ffbbbbfff111ff5555ff000f",
  "0f4f180f666f6f00000f00001ff3373f88888f557fdf44444f0f0fffa888ffffffff11311f33333f100f1f",
  "80000f00000fffffff20f10g13/22222f1f111f44444f000f0fff180f222f2f88888f11111f33373ffffff",
  "f113f9f44444f0f00ffa8f8ff008f2f0f200f11113f544f5f80000g14/0f10fffffff22222f22222ff1111",
  "f4444fff0ff4f4f184f666f6f00f04f0f005f31155f8888cf11ffdfeeeeefff22ffa888ff00806f00204f1",
  "1117fffffff8888ff00004fffffff20f14fffffff02004f22226f11115ff4444f010f0f4f1f0f232f2ff98",
  "88f0f001fb99d9f89888f113fff45444f0f00ffa988fff3a22f01f00fffffff33ff3f81000f11111ffffff",
  "f21f1g14/23222fffffff45444f1f1f1f4f190f222f2f44454f00011f31151g13/44454f4ff5ffb99fff00",
  "812fffffff11113f100f1ff0010f00010fffffff31f11ffffffff2010f33333f11111f4445ff100f0f5f1c",
  "0f322f2ff0040f1004ff31151f988c8f11ff9f54444f3f26ffb88cff11953f102f0f1115ff1f0f1f90040f",
  "10040fffffff3ff50g13/32262f33373f54444f000f0f4f1f0f666f6f222f2f00001f3115ff8f888ffffff",
  "f66f66f0f00ffaafaff00802fffffff11113f10ff1f80000f11f11fffffff20f10fffffff22222f22222f1",
  "1111f44444fffffff4f5c5f266f3f0448ff8cc89f355dff8ccf9f1f7f9fffffff8fc8ffacc8ff04c83f046",
  "81f15f93fffffff84481f04f81fffffff24f91fffffff06481ff66a3f9dd99f444c5g145/000f1f4f1a1f2",
  "22fff0f021f22223f7557ff888a9f113f9f44465f0ff2ffa88aff0f823fffffff11133f10ff1f80021f444",
  "6ffffffff20f31fffffff02ff1f22223f11131f4f465f111f1fcf988f222fff11f11ff0001f31151ff9999",
  "ff13f9f44444f0f00ffa888ff00802f00200f11113f100f1f8f88ff111g10/0g10/02000f22222f11111f4",
  "4444ff00g10/66f6ff0f00ffffffff11f1ffffffff13f9ffccccfff00fff888fff0f02ff02f0ff3333ff11",
  "f1ffffffff888g11/10ffffffff2000ff22f2ff1ff1ff4444g146/00fffff180ff33f3ff0000ff0001ff11",
  "51ff88f8ff9bf9ff6666fff00fff888fff1913ff0f00ff1f13ffffffff0000ff0000g10/10ffffffffbff9",
  "ff333fffffffff444f"]

/-- Packed bitset 71 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask71 : Nat := sunMask% [
  "g165/eefffd775ffdf75ffffefffd7fdg20/df7efff677g11/7fffffffff6f6ffffffffdg14/7g14/df7df",
  "bfafffff9g15/afcfffbf9g21/bfbg15/ag23/dg11/eg29/dg150/5bf9fffbfbg14/777ffbd9f9g19/9ffb",
  "fffddfff57d7ffbfbfffffffff57g10/5f7fffffffffbdfbg184/5g11/cfcg11/9fffefbg21/dfffffcg19",
  "/dfffcffff76fcg20/7g18/efeg146/7afag15/efeffbefffffbf3ffbfffff33fbg26/bafbg14/bffbg26/",
  "7bf3g15/effffddfffefdeg10/dg15/effffff77fffffffff6f7ffffddefffffffff777ffffffff757g34/",
  "7g16/edffff8fef2f5fffeg13/8f677g25/4ff7fffffbffafe7ag13/7f7f7fffebaf6fffefffffff6g36/5",
  "ff9g13/7ffe5fffffff3d1f9fbfbag14/bf2ffffdffff77c7ef37277g31/3fff7ffffffff7g16/777fdfc9",
  "ff8fffff8fffffffdffecfcbfa9fbbffdg22/afffffeffadffag19/cfffefcdffeg10/bfffffffffbg16/c",
  "ffeff6bff2fcg11/4fffef03ffff39ff1ffbffff5fffdfffffff7ffffff9ffff7fffffafffbg11/5g35/bg",
  "13/cdffef6fffef6f3eeg14/7f2ffff3f7g19/7f33ffffbfff77f7ff67a6g16/ebef677f6fffffffeffbef",
  "fffffff7ff7g19/999fff7f3fffffffffdfdg10/b37ffbbbfff3b3fffffffff9ffbfffbdbff5597ff7777f",
  "fffffffd5g10/557fffffffffbg12/3g17/d77g146/2bef2fff7fffffffffefefefffffff7g11/7f7fffff",
  "ffffeffffffbffff2bafafbfbfbg11/7g20/bffefffffffffbg15/6f6ffff1ff4fff3efffffffff7f64fff",
  "f25ffffffffbaffff1ffdfffffffffbafff9bffff1b7ffff36g21/d6f4ffffffff9fb4ffffffff7ff7g14/",
  "7e6dg147/bf5fff7f7ffffffff7d7g39/9fffff5f7g15/77f5ffddfdffdffdffffffff9fb5ffffffff7ff7",
  "g14/5f7ff9dff1fff7f3fffffffffd75ff9ffffb9bf9fffbfff11ff9fffffff3f37fff99fff999fbf733fb",
  "g14/9df9g43/ddffdfa7ffffffff4fffffff67ffef1df33ffdf7ffaffag14/4ffffffffaff55f7g14/5fff",
  "dfffff8f55g10/6dg11/7ff3g13/77g10/7f5f5g15/eeff7d5fffffefffffffdfffffffffeeffffffff65c",
  "fffe77eg14/edffdf65ff5fffffffedff5g25/6feeg152/5fdf5fffffffdfff5f77g17/dffdfffffff7fff",
  "fffdffffdfdg15/55ff5fdddfff55g10/7fff5ffffffff7ff7g13/5fffdfdddfdfdf9f9g11/dff9cadfb9b",
  "f9ffbbbbff9bfffffffffbffafff9dfff998fbffbafbfffffffddffdffffffffdg23/bbfbg13/ddffdfffc",
  "g28/d5g10/bffbfffffffffaafff9bbfff9ffbffbffbffffffffdffdffffffffdeg13/4g27/77dg146/19f",
  "ffff5f5g14/15f1fff3f5fffeffffbbfbfffffffff6ffffddffff1dfbff3ffbg14/bffbfff6f5g11/5g26/",
  "deff"]

/-- Packed bitset 72 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask72 : Nat := sunMask% [
  "g165/eefffd775ffdf75ffffefffd7fdg20/df7efff677g11/7fffffffff6f6ffffffffdg14/7g14/df7df",
  "bfafffff9g15/afcfffbf9g21/bfbg15/ag23/dg11/eg29/dg150/5bf9fffbfbg14/777ffbd9f9g19/9ffb",
  "fffddfff57d7ffbfbfffffffff57g10/5f7fffffffffbdfbg184/5g11/cfcg11/9fffefbg21/dfffffcg19",
  "/dfffcffff76fcg20/7g18/efeg146/7afag15/efeffbefffffbf3ffbfffff33fbg26/bafbg14/bffbg26/",
  "7bf3g15/effffddfffefdeg10/dg15/effffff77fffffffff6f7ffffddefffffffff777ffffffff757g34/",
  "7g16/edffff0fef2f5fffeg13/8f677g25/4ff7fffffbffafe7ag13/7f7f7fffebaf6fffefffffff6g36/5",
  "ff9g13/7ffe5fffffff3d1f9fbfbag14/bf2ffffdffff77c7ef37277g31/3fff7ffffffff7g16/777fdfc9",
  "ff8fffff8fffffffdffecfcbfa9fbbffdg22/afffffeffadffag19/cfffefcdffeg10/bfffffffffbg16/c",
  "ffeff6bff2fcg11/4fffef03ffff39ff1ffbffff5fffdfffffff7ffffff9ffff7fffffafffbg11/5g35/bg",
  "13/cdffef6fffef6f3eeg14/7f2ffff3f7g19/7f33ffffbfff77f7ff67a6g16/ebef677f6fffffffeffbef",
  "fffffff7ff7g19/999fff7f3fffffffffdfdg10/b37ffbbbfff3b3fffffffff9ffbfffbdbff5597ff7777f",
  "fffffffd5g10/557fffffffffbg12/3g17/d77g146/2bef2fff7fffffffffefefefffffff7g11/7f7fffff",
  "ffffeffffffbffff2bafafbfbfbg11/7g20/bffefffffffffbg15/6f6ffff1ff4fff3efffffffff7f64fff",
  "f25ffffffffbaffff1ffdfffffffffbafff9bffff1b7ffff36g21/d6f4ffffffff9fb4ffffffff7ff7g14/",
  "7e6dg147/bf5fff7f7ffffffff7d7g39/9fffff5f7g15/77f5ffddfdffdffdffffffff9fb5ffffffff7ff7",
  "g14/5f7ff9dff1fff7f3fffffffffd75ff9ffffb9bf9fffbfff11ff9fffffff3f37fff99fff999fbf733fb",
  "g14/9df9g43/ddffdfa7ffffffff4fffffff67ffef1df33ffdf7ffaffag14/4ffffffffaff55f7g14/5fff",
  "dfffff8f55g10/6dg11/7ff3g13/77g10/7f5f5g15/eeff7d5fffffefffffffdfffffffffeeffffffff65c",
  "fffe77eg14/edffdf65ff5fffffffedff5g25/6feeg152/5fdf5fffffffdfff5f77g17/dffdfffffff7fff",
  "fffdffffdfdg15/55ff5fdddfff55g10/7fff5ffffffff7ff7g13/5fffdfdddfdfdf9f9g11/dff9cadfb9b",
  "f9ffbbbbff9bfffffffffbffafff9dfff998fbffbafbfffffffddffdffffffffdg23/bbfbg13/ddffdfffc",
  "g28/d5g10/bffbfffffffffaafff9bbfff9ffbffbffbffffffffdffdffffffffdeg13/4g27/77dg146/19f",
  "ffff5f5g14/15f1fff3f5fffeffffbbfbfffffffff6ffffddffff1dfbff3ffbg14/bffbfff6f5g11/5g26/",
  "deff"]

/-- Packed bitset 73 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask73 : Nat := sunMask% [
  "g170/dffdfffffdffffffffdffdg20/dg41/dg106/bg23/dg222/dg40/bg237/dg11/dg65/dg221/bg11/b",
  "g29/bg68/dg83/dg124/bg29/eg11/eg56/effffffffbfffbfbg35/bg71/e9ffdg13/dfffffffffdfbbffd",
  "g31/adg22/efffffeg48/bg22/dfffffb9ff9ffbg106/eg26/eg80/eg35/b9g29/bffffbbffffbbg23/dg1",
  "7/dg10/ddg10/bg755/bdffdg17/dffdfffffdffdfffffff99ff9g26/bffbg14/9ffbg49/ag17/eg17/bff",
  "ag84/bg65/dg19/efffffeffeg14/efffdfffffdg205/dg24/dg22/dg29/ddg68/dffffedffbff9ffffbbf",
  "fbg23/bfffffbffbg98/dg11/bg23/9fffffbffbffffffffdg11/dg14/dg318/"]

/-- Packed bitset 74 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask74 : Nat := sunMask% [
  "g176/dff5ffffffffdffdg27/6g13/7fffffffff6feffffffffdg14/7g615/dg13/9fffffbg47/dfffdg49",
  "/eg146/7eg31/3ffbffffffffbg26/beg16/bg29/7g23/dffffeffeg10/dg15/eg17/eg19/7g10/d7g51/e",
  "fffffcfff6fffffeg13/efff7g25/dg31/7f7ffffbefffffeg44/5g20/5ffffffffd1f9ffffbg14/bg18/7",
  "2f7g44/7g20/dfcdg20/dfeffa9g28/bfffffffffdg22/dffffffdg13/bg26/effeffebff6feg18/7g11/b",
  "ffffffffdg25/eg15/5g53/efefffefff3feg14/7fbffff3f7g22/bfffffffff7ffffe7ag18/beff7ffeg2",
  "0/7ff7g19/9d9g28/b3fffffffffbfbfffffffff9g12/5g16/d5g11/57g189/abefefff7g45/eg12/bg20/",
  "7g20/bffeg32/3fffffffefffffffff7fffffffafffffffffbfffff9g13/afffffffff1fffffffeg33/9fb",
  "fffffffff7g19/eg150/7g14/7dg46/5g17/77f5ffddfdffdffdffffffffbfbfffffffff7ff7g19/9dff7f",
  "ff7f3fffffffffdf5ffdffffbfff9fffffffd9ff9fffffffbg12/9g23/9dfdg43/dfffdfa7ffffffffefff",
  "fffff7ffffbfff7fffffffbg17/eg39/eff7g23/7g68/dg10/efffffffff5ffffe7feg14/edffdff7ffdff",
  "ffffffdffdg28/eg156/7g11/5ff7g17/dffdg37/d5ff5fddfffff5g14/dffffffff7ff7g13/dfffdg23/d",
  "ffdfadff9ff9fffbbbff9bg12/afffffffffbfffffbg10/ddffdg32/bffbg13/dfffdfffcg29/5g13/bg41",
  "/dfffffffffeg13/cg29/dg288/"]

/-- Packed bitset 75 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask75 : Nat := sunMask% [
  "g170/dffdfffffdffffffffdffdg20/dg41/dg323/dg28/bdg278/dg11/dg65/dg221/bffbffffffffbg26",
  "/bffbg14/bg53/dffffeffeg26/eg48/dg82/dg41/ag29/eg68/effffffffbfffbfbffbg104/cdg16/dffe",
  "fffffedfffffdg31/edffbg19/cfffffeg47/ebffffeg17/dg12/bg50/dg35/bg19/efffffeg86/bg50/9d",
  "g16/dg12/bg10/bg23/ddg16/ddg10/ddg10/bg324/bg41/bg23/bg41/bg322/9dg20/dffdffffb9ff9fff",
  "ffff99ff9g19/99ffbffbffbg14/9ffbg49/ag17/eg17/bffbg68/eg66/dg14/dg19/efffffeffeg14/eff",
  "fdfedffdfffffffedffdg193/dfffdg20/dffdg19/dg23/ddffffddg14/dg53/dffdfedff9ff9ffffbbff9",
  "g23/9ffbffbffbffffffffdffdg35/bg65/bg23/bfffffbg11/dg23/dg176/9g23/dffdfffffdffffffffb",
  "ffbg20/9ffbfffffbg14/bffbg48/"]

/-- Packed bitset 76 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask76 : Nat := sunMask% [
  "g165/eefffdffffffffdffffffffdffdg27/eg23/eg10/dg352/bdg40/bg11/dg11/dg211/cg13/dg57/dg",
  "197/eg17/eg13/bg11/bg27/eg70/dffffeffeg10/dg15/eg48/dg64/dg47/dffffffffbg29/bffeg68/ef",
  "ffffffffd9f9ffffag14/bg17/bfag69/edg16/dfffffeg41/bdg22/eg59/dg11/cfffffeg12/bg34/bg71",
  "/eg31/bg23/bbg16/bg70/ddg28/bbfffffffffbbbfffffffff9ffffffffbfffdg17/dg10/ddg190/efeg6",
  "3/bbffffbg36/bg42/beg11/edffffeg10/affff9ffdfffffffffbbffffbffff9fffffffeg22/eg10/9fbd",
  "g320/dffdg15/dfdffdg16/d9ff9g15/dg28/9dg51/efffffffffdfffffffeffffffdfffffdffffeg17/dg",
  "11/ddg26/dfddg11/dg14/bg51/dg13/dg25/effeg14/efffdfffffdg193/dfffdg11/dg20/dffdg19/dg2",
  "9/ddg14/dg37/dfffdg11/dfffeeffbg26/bfffffffffbfffffbg14/dg87/dg13/bg16/bg34/eg13/dg318",
  "/"]

/-- Packed bitset 77 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask77 : Nat := sunMask% [
  "g149/eg22/bfffdbdfffffffff9bfdfffffffffecfffff9ffffeeeffffeefffffffffag11/eefffffffffd",
  "fbg21/9bddffffdg146/efefffefdfffeg11/eg29/efdg29/eg39/eg162/bg17/bbffffbg17/bg18/bg28/",
  "bg41/bbfffffffff9g18/d9f9g19/9fffffffffeg15/cg15/9dafffdd9g16/dg16/afffeg11/cfcdg10/eg",
  "12/dg16/ddffdfffffffdffcg12/effdfcdfffffffddfffffdfffffffeeffffffffdfddg13/efffffdffdd",
  "ffffffffdeffffffcffffffbffff9bffdf8fffffdbffffffffdffbfffffffffeg12/bbffdfceffffffffdf",
  "ffffdfffffdebeg44/dffffeffeg10/ddg32/eg13/dffffffcfffffffffdg11/ddg12/dg14/eg14/dg10/d",
  "g18/ddg15/bfbfffefefffddffff88ffffa8g16/afffffb9fffffag34/dfdfffffffddbfffffffffbfffff",
  "bffb9fbdff9fbd9fffffffffddffffffefff9fddfffffdffffcdg22/bg18/bbg13/bffffffdfd9ffffedfd",
  "defffffffffbbffbfb9d99fbbfbbg25/bff9ffffeeffffcg15/9dffffdf9dfffdcadg10/bg14/bbfbffd99",
  "f9ffffcg146/ebffefffbg15/effbfffbbg23/bbffffeg28/bfbfffffbeg29/efffffffefffff9d9ffffff",
  "fffbfffffbfbg11/9fffffffff9dbfffffffff9f9g15/9dg10/9dg11/ddg10/dg16/bffffffdbfffdg157/",
  "b9fffbffffb9999fb9f99ffbffbg19/dffffffff9ffff8fag20/bbg33/efffeffb9d9feffdfffbfffffff8",
  "fffffffff9f9ffbff8g15/dg13/ag11/eg29/bg11/bg29/cg152/cff9fffffffffdffdg10/ddg34/9eg20/",
  "dfddfffebeffffffffdfbdg14/bfbff99fddfcffdffddg17/dfddffdfdfffdfddfffffffddffdg15/ddfff",
  "fddffffffdfffffffdg13/dfdg37/dffddf89ffefcfffffeg11/affddfb9fdg20/cg29/9dffffd9fddg14/",
  "dffdg13/ebffeff9fdffeg21/bffdf9ffeg17/dfffdfffffffbffag11/bbf9dfcg15/df9dg14/dff9g16/b",
  "ff9ffddffffcg152/dfdg11/dg33/dfffffffdg21/ddffffdddffffdg46/ddffffcffdffeffffffdffdffd",
  "fddffdffdg15/efffefeffffffdffffedefddfdeg49/efffefdfffdfefffefffdg31/dg17/eg16/8eg15/b",
  "g12/ag11/dg24/dffffccg147/9fffffdffffbfffffb9ffffbfffffbbg10/bbg11/dfffffdfffffdg22/bb",
  "g50/"]

/-- Packed bitset 78 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask78 : Nat := sunMask% [
  "g176/dfdfffffffffdffdg21/efeg15/eg11/eg10/dg31/dg435/bg41/bg47/bg52/9g18/ddf9g29/eg15/",
  "cg15/dfeffffddg49/eg147/eg19/bg11/bg11/bg98/dffffeffeg10/ddg32/eg13/dg16/dg11/dg13/dg2",
  "9/dg29/dg16/bfbfffeg17/abg16/effffffbfffffbg45/dg16/bffb9fbdff9ffd9g17/efffbg13/cdg42/",
  "bg13/bg15/dfddg17/df99ffffbbg61/dffdfffdfag11/bg17/bg11/cg146/eg99/eg29/efffffffefffff",
  "9d9g29/9fffffffff9dbg39/ddg11/dg28/bg169/bfffffffffbf9f9g31/dg13/8fag55/efffeg14/bffff",
  "fff8fffffffffdf9ffbff8g15/dg67/bg29/cg155/9fffffffffdffdg10/ddg34/deg20/dffdfffebeg10/",
  "bg15/bfbg11/dffddg17/dfddffdfdfffdfddfffffffddffdg21/ddg68/dffddfabffeg19/bg29/eg29/bf",
  "fffffbg34/ebffeg37/eg21/dg28/eg15/dfddg14/dffdg28/eg152/dfdg11/dg63/ddffffdddffffdg52/",
  "dffdfffffffffdfffffdfddffdffdg19/efeg11/edg56/eg11/efffffffdg49/eg16/9g29/eg11/dg29/dg",
  "148/9fffffdg22/bg11/bbg23/dg22/bg51/"]

/-- Packed bitset 79 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask79 : Nat := sunMask% [
  "g149/eg26/dbdfffffffff9bg23/efeg15/ag11/eefffffffffdfbg22/bfdg151/eg125/eg324/ddg47/cg",
  "17/efffddg34/efffeg13/edg10/eg12/dg17/dg10/dg18/dfcdffffffffdfffffdfffffffefffffffffdf",
  "ddg13/efffffdffddfffffffffeg18/9fffdfcfffffdg35/bfffdfcfffffffffdfffffdfffffffbg50/eff",
  "eg10/ddg32/eg13/dffffffcg22/dg12/dg40/dg35/bfffffefefffdg11/bg23/bg41/dfdg19/bfffffbff",
  "bbffdffbg14/dffffffefffffdg11/cdg22/bg18/bbg13/bffffffdfd9fffffffddefffffffffbbfffff9d",
  "dbg45/cg16/dffffdfddfffdceg33/9df9g151/eg23/eg105/eg13/dddfffffffffbg19/9fffffffffbdg1",
  "0/9g17/9dg23/dg28/bffffffdbg161/bffffbffffbb9fffffffbffbffbg19/dg13/8fag20/bbg33/efffe",
  "ffbbfbg301/cg12/dg49/deg20/dfddfffffeffffffffdg17/bffff99fddfffffffddg17/dfdfffdfdfffd",
  "g11/dg24/ddg28/dfdg49/efffffeg11/eg29/eg71/eg36/df9ffeg29/bg14/bbf9dfdg15/df9g15/dff9g",
  "16/bff9ffdg442/dg49/eg16/9eg15/bg12/ag11/dg319/"]

/-- Packed bitset 80 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask80 : Nat := sunMask% [
  "g149/eg22/bfffdfdfffffffff9bg23/efeg15/ag11/eefffffffffdg23/9bfdg151/efeg21/eg29/eg71/",
  "eg305/9g18/d9fdg45/cg15/9dafffddg34/bg163/effffffeg11/bfffffag47/eg22/ebg45/dffffeffeg",
  "10/ddg32/eg13/dffffffefffffffffdg11/ddg12/dg14/eg45/dg15/bfffffefffffdg11/bg65/dfdffff",
  "fffddbg15/bffb9fbdff9fbf9g10/dg10/dfdg11/cdg41/bbg13/bffffffdfd9fffffffddeg16/dd99ffff",
  "bbg55/ddffffdfddfffdcag11/bg17/bfffd9f9g151/eg129/eg13/dd9g17/bg22/dbfffffffffdg29/ddg",
  "11/dg35/dbg161/bffffbffffbf9fdfffff9g25/dg13/8fag20/bg34/efffeffbbfbg26/dffffbg18/dg26",
  "3/dffdg46/deg20/dffdfffffeffffffffdg23/9fddfffffffddg17/dfddffdfdfffdffdffffffffdg24/d",
  "dg14/dg13/dg45/bfffefffffffeg11/ag29/eg29/bg41/efffeg32/dfdffeg29/bg15/bffffeg15/dfdg1",
  "5/dff9g19/9ffdg296/ddffffefffffeg12/dfddffdffdg19/efeg11/edeg55/efffefdfffdfffffffffdg",
  "31/dg17/eg16/9eg15/bg12/bg11/dg24/dg153/9g10/bffffff9g10/bbg23/dg11/dg22/bg51/"]

/-- Packed bitset 81 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask81 : Nat := sunMask% [
  "g178/dg34/efeg15/eg11/eg189/efefffeg79/eg39/eg324/ddfbg19/bg25/dg21/dddg196/deg22/dg17",
  "/dg47/dffffffeg51/effeg10/ddg46/dffffffeg35/dg40/dg18/dg16/bfffffefeffffdg10/abg16/eff",
  "ffff9fffffeg45/dg16/bffbbfbdffbg14/dffffffeffffffdg10/cdg42/bg13/bg17/ddg16/b9fdbg31/b",
  "ffdg32/dffdfffdfeg26/bbg160/efffffffbg18/bfffbg24/bbg33/bfbfffffbeg29/eg13/dddg29/9fff",
  "ffffff9dg53/dg11/dg16/bg169/bg45/dg13/8fag20/bg34/efffeg32/bffffbg18/dg250/cffdfffffff",
  "ffdg13/dg35/deg20/dfddfffefeg26/bg16/ddg17/dfdfffdfdfffdfdffffffffddg24/ddg98/bffdg65/",
  "ddg17/dg13/eg38/dffeg17/dg14/eg17/eg17/ddg17/dg325/dffdfffffffffdfffffffdfffdg24/eg11/",
  "edg56/eg19/dg49/eg16/9g41/dg195/bg11/bg11/bbg23/dg22/bg51/"]

/-- Packed bitset 82 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask82 : Nat := sunMask% [
  "fffffff7fffff7fff7f7fff5fffffff7fff5g11/dfffffff7g27/7f7fff5g19/7fff5fffffff7fff7f7fff",
  "7f7fffdf7fff7f9fffafffffffbbefaffde8ff37f37f3df51f99ffff99ff9fffffffdfeg11/e4ef77662f1",
  "1793f5fff5ffffffff76fffffffff35g10/1ff93f33636f11f91f5ff5g435/1g11/7fffff7g11/9fffff9f",
  "ffff9g29/3fffff3g11/3g17/5g11/7fffff7fffff1g10/05ffaf6f7ffff77fff8ddf8fffffff7fff9f8ff",
  "f8g27/cfffffffff155fbf9dff9fcdcffffdcfcg20/77fff3g15/eg146/36fafff7fffff6f2fff632ffffb",
  "fffff73g11/bfffffffff6g16/367afffffbfffffbff3f3ffffefeg20/77bfff367fff3fb7ffffffffddff",
  "feffeg10/d5g14/edfeg14/6f7g11/d5ff7777fffffffff57fffe7feg14/edfdfffffffff7fdff6777ff75",
  "dfffeffdff2f6f3fefffff6f6f7f2f633faff55g10/d9fffffbfffffff6f6g11/e3bfffffff3fffff7f7f7",
  "g11/7g28/77fffffdfffffff155fbfffffff276fff4ff00fadff9f3d5fff8dd88fddg10/8f6g11/c9af676",
  "62f1f7fbfffffffb77g15/2ff12fffffff1779bf27ef7ffdf99f4fff4fcdffeffffeffefffefcdf88feff8",
  "9ffffd9g35/afffffffdff9ffddffffdffdfffdffefffffffeffbafffffffdffdbffffbffddfd9fcffcff6",
  "f6fffeffeff7f7fff05ffaff7ffdf3d751ffde8af9fff9fffffff5f7g11/e2afeffeaf35f33f1f7f1g19/2",
  "7f32fffffff1ffbbfff6f6f1ff19f4ff46f6fffef6f7fff6f6f6ffffffff7f7ffff7f7feg17/7f7g12/7ff",
  "67f7ff77f77f7ffffff767eff77f7fffffffe7f76fffffff777f7f7f7f6f7ff77fefffef99dfffff7fff33",
  "7fff9f5bfffffffff9d7ffffffff9dg10/9g14/3ff7377ffffffff95ffffd557fff55fffffffff37fbg14/",
  "bffbfff9fbffdff7ffffffffefffffffef6fafeaff2ff81ffff73fffcf8fdfffdfffffff5feg15/7ff77f3",
  "ff3bf9fff1f8ff2cfffcf4g25/6fffef1fd19f4ff4ff9bdfbfff7fff337f6f8fcf8f77ff1f7fff7g19/cfe",
  "g11/cfaf6fff2ff75fbf5fff5g31/bfffbf6f6f6ff3ff3ffffffff1ff6f7f7eff777fff05f04faff05ffff",
  "fff8fe8ffb9ffdg21/c6eff37feg13/89e8ffff4f4fffffff25f94fffffff137g18/45f07cf3fffffff236",
  "fffffffffaff23fffffff8fc8cffbg10/2f6g11/eaef63f6afffffff3fff7f8f50cff75f5fffffffa7f1g1",
  "4/a3f76g10/64g15/7ffff5c5fffdf55ff9dd5g34/5fffffffffb737ff77f5ff547cff56f4ffffffff5f15",
  "ffffffff77f7ff3737ff1f15ffff5ffdd5f7f7f7ffff77ffffd555ffdfdfffdfddfffdddfddffdfffffff7",
  "f7g11/ddffffffff555fffffffffd555dff5dg12/dg14/77777fffffff5ffd5fa76f6fff7fffef7fffa76f",
  "efaff37fbfffffbfebg14/eg23/b773ffb7ffffafebeg13/a7f3ffffffffb77bffafebeff7f77feff76g14",
  "/7ff3fffffffbfffffbffdffefff9fffff9fffffffbg15/bfe7fe3ff7ffbfffffffaffcdff5ff5fffffffa",
  "5ff1fffffff3fffbff7ffffbffdfffffeg146/157f3f6fffffff6fff8f6f1f27ffbffd7fffd9ef9ff9ff9f",
  "ffffff0g15/bfffffff117f3f15ff1f816fdff56fffffffff2fff1g14/76f7f11ff1f4fff5f555f7feffff",
  "f676ffffdff5ff5f55f7d7f5fffddfffdg10/6f6g11/cdefefefef555fff557fdg31/d77dff67f76f55ff5",
  "f5ff5dfff4g11/6f6g15/5f1g11/9g22/0afffffafff733fff7f1fffffffffcg12/10g23/5ffff44g146/1",
  "4fffff7ffff37ffff54ffff5fffffd7ffffdcffffbg12/6g11/dffff3fffff5g11/16ffff76g22/bg21/"]

/-- Packed bitset 83 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask83 : Nat := sunMask% [
  "f7fffff7fffff7fff7f7fff5fffffff7fff5g11/dfffffff7g27/7f7fff5g19/7fff5fffffff7fff7f7fff",
  "7f7fffdf7fff7f9fffafffffffbbefaffde8ff37f37f3df51f99ffff99ff9fffffffdfeg11/e4ef77662f1",
  "1793f5fff5ffffffff76fffffffff35g10/1ff93f33636f11f91f5ff5g435/1g11/7fffff7g11/9fffff9f",
  "ffff9g29/3fffff3g11/3g17/5g11/7fffff7fffff1g10/05ffaf6f7ffff77fff8ddf8fffffff7fff9f8ff",
  "f8g27/cfffffffff155fbf9dff9fcdcffffdcfcg20/77fff3g15/eg146/36fafff7fffff6f2fff632ffffb",
  "fffff73g11/bfffffffff6g16/367afffffbfffffbff3f3ffffefeg20/77bfff367fff3fb7ffffffffddff",
  "feffeg10/d5g14/edfeg14/6f7g11/d5ff7777fffffffff57fffe7feg14/edfdfffffffff7fdff6777ff75",
  "dfffeffdff2f6f3fefffff6f6f7f2f633faff55g10/d9fffffbfffffff6f6g11/e3bfffffff3fffff7f7f7",
  "g11/7g28/77fffffdfffffff155fbfffffff276fff4ff00fadff9f3d5fff8dd88fddg10/8f6g11/c9af676",
  "62f1f7fbfffffffb77g15/2ff12fffffff1779bf27ef7ffdf99f4fff4fcdffeffffeffefffefcdf88feff8",
  "9ffffd9g35/afffffffdff9ffddffffdffdfffdffefffffffeffbafffffffdffdbffffbffddfd9fcffcff6",
  "f6fffeffeff7f7fff05ffaff7ffdf3d751ffde8af9fff9fffffff5f7g11/e2afeffeaf35f33f1f7f1g19/2",
  "7f32fffffff1ffbbfff6f6f1ff19f4ff46f6fffef6f7fff6f6f6ffffffff7f7ffff7f7feg17/7f7g12/7ff",
  "67f7ff77f77f7ffffff767eff77f7fffffffe7f76fffffff777f7f7f7f6f7ff77fefffef99dfffff7fff33",
  "7fff9f5bfffffffff9d7ffffffff9dg10/9g14/3ff7377ffffffff95ffffd557fff55fffffffff37fbg14/",
  "bffbfff9fbffdff7ffffffffefffffffef6fafeaff2ff81ffff73fffcf8fdfffdfffffff5feg15/7ff77f3",
  "ff3bf9fff1f8ff2cfffcf4g25/6fffef1fd19f4ff4ff9bdfbfff7fff337f6f8fcf8f77ff1f7fff7g19/cfe",
  "g11/cfaf6fff2ff75fbf5fff5g31/bfffbf6f6f6ff3ff3ffffffff1ff6f7f7eff777fff05f04faff05ffff",
  "fff8fe8ffb9ffdg21/c6eff37feg13/89e8ffff4f4fffffff25f94fffffff137g18/45f07cf3fffffff236",
  "fffffffffaff23fffffff8fc8cffbg10/2f6g11/eaef63f6afffffff3fff7f8f50cff75f5fffffffa7f1g1",
  "4/a3f76g10/64g15/7ffff5c5fffdf55ff9dd5g34/5fffffffffb737ff77f5ff547cff56f4ffffffff5f15",
  "ffffffff77f7ff3737ff1f15ffff5ff5d5f7f7f7ffff77ffffd555ffdfdfffdfddfffdddfddffdfffffff7",
  "f7g11/ddffffffff555fffffffffd555dff5dg12/dg14/77777fffffff5ffd5fa76f6fff7fffef7fffa76f",
  "efaff37fbfffffbfebg14/eg23/b773ffb7ffffafebeg13/a7f3ffffffffb77bffafebeff7f77feff76g14",
  "/7ff3fffffffbfffffbffdffefff9fffff9fffffffbg15/bfe7fe3ff7ffbfffffffaffcdff5ff5fffffffa",
  "5ff1fffffff3fffbff7ffffbffdfffffeg146/157f3f6fffffff6fff8f6f1f27ffbffd7fffd9ef9ff9ff9f",
  "ffffff0g15/bfffffff117f3f15ff1f816fdff56fffffffff2fff1g14/76f7f11ff1f4fff5f555f7feffff",
  "f676ffffdff5ff5f55f7d7f5fffddfffdg10/6f6g11/cdefefefef555fff557fdg31/d77dff67f76f55ff5",
  "f5ff5dfff4g11/6f6g15/5f1g11/9g22/0afffffafff733fff7f1fffffffffcg12/10g23/5ffff44g146/1",
  "4fffff7ffff37ffff54ffff5fffffd7ffffdcffffbg12/6g11/dffff3fffff5g11/16ffff76g22/bg21/"]

/-- Packed bitset 84 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask84 : Nat := sunMask% [
  "g173/7f7df57ffffffffdg25/5effff76fffffff7fff7g20/dg13/d7g16/5g435/9g29/9g77/dg323/7ffa",
  "g17/eg10/77g11/bg28/7eg14/bg53/dffffeffeg11/dg14/eg38/7fffffffffdg37/dg14/effdffffff3g",
  "13/7fffffffff7g41/bg13/7fff7g56/7ffbg13/6ffeefffffff3fffffeg33/ef6ff66g31/bfffag29/7fc",
  "dffeg13/cfffeffffcfffffdg36/ag13/ddfffffffdfffdffefffffffefffag25/effcff6fffffeg18/7g1",
  "6/9fffbg22/7g18/7g19/afffag11/bg13/cffdef6fffefeg18/7f7ffffff7g34/7ff7ff7g18/efffff7g1",
  "1/eg11/7g19/bdg29/9f7ffffffffbdg25/7ff7ff7fffffffff5g11/dg10/bg32/7g26/7g47/7ff7g62/df",
  "f5g20/cfffefffffff7g39/efefffeg11/7g56/3ff6f7g11/67ffefffff7fffffffefffffbbg32/eg23/7f",
  "ffffffbg33/7g164/7f5g47/5g18/7ffdfffffdffeffffffffdg14/7g16/5ffddff7f7g14/5fffdfdfffdg",
  "10/ddg25/dg21/dfdg44/dffdffa7ff6g13/e7ffeffff77fbg62/beg13/eg32/77g73/effeg14/effffffd",
  "ff7fffffffedg31/eg152/6g11/cfffff77fffffdg11/dg40/57ff7fedfffffdg40/dfff7ff5ff7g20/5f5",
  "7ffdg11/dg25/defffffeffffffff5g37/dg17/5g78/eg64/57g146/dg23/5g65/bg51/"]

/-- Packed bitset 85 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask85 : Nat := sunMask% [
  "g149/eg22/bfffdfdbffdfffff9g12/eg11/efefffefeg21/eg24/bbffffffff9f9bffffdg435/bg89/bg4",
  "1/bg10/8dg17/ddg15/cg31/cg11/dfffddffffedcffffdcg27/bg163/efeg11/bffffbbffffbg28/eg17/",
  "efeg21/efeg22/bffffeg16/dffffeffeg10/ddg15/dfeg14/eg13/dg16/dg40/eg14/dg58/eg87/ddg19/",
  "bbfadffbfbddfffeffeffddg10/dg13/cdffefefff9fffbg28/bg11/9ffafeffffdf9bfefffffddg10/eff",
  "ffffdffbfeffbbfffffbg35/bfffffffdffdffddfffffffdfffdg13/bg11/dfffffbfffdffbffffcffeg17",
  "/bfffbg17/eg28/bffefffefbfffbfbg26/bbg22/bbfffffefeg11/eg23/eg55/efeg35/efffffffefffff",
  "fddg17/dg10/dg11/dg41/dfffffddffffdg35/dg16/eg17/eg13/dfefdg47/effeffffcfeg29/efdffdg2",
  "1/bffffbfdfbfffffbg25/dg13/cfafffffffffdfffdg41/efefeffbffbffffffffbffeg13/bdffffbg11/",
  "dffffffdg26/eg20/9ffffffdfeg20/bg185/dg11/bfdg35/dg21/dffefffffeg32/9fffffffdffddg17/d",
  "fdfffdfdfffdfdffffddffddg24/ddffffffffdfdg17/dg39/dffdffafffefffffffeg11/afffffbg23/eg",
  "29/bfffffefffeg31/afffefffffffeg21/bg37/bg15/bfeffeg14/eg21/bg11/bfffffffbffdfffffeg15",
  "2/eg31/eg15/eg35/efefffffeg34/bffffefffffddffffefffffeg12/dfdfffdfffffffdg14/efeg11/ed",
  "efefefffdg44/dffefffefdg13/dg73/eg21/dg42/ceg147/cg17/dg17/dg17/eg11/dg29/eg44/"]

/-- Packed bitset 86 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask86 : Nat := sunMask% [
  "g13/7g69/7g65/ag16/dffffff7ffffdbffffffffdg25/5efff676g21/6g25/3ffffffffdf9fffff5g435/",
  "9g77/bg11/bg41/9g10/25ffff7f7ffff77fffffdg15/eg31/cfffffffff755ffffdffffedcffffdcg190/",
  "3ffafffffffff6f2ffff7g52/67eg14/3f3ffffefeg32/7ff7ffffffffdffffeffeg11/5g14/edfeg28/dg",
  "16/dffffe7feg14/eg14/dffffffff75dfffeffdffbfffffeg11/7g125/1dffbfffffff776fff7ff5fffdf",
  "fffffdfffcddcg28/cdbf6f677f5f7fbfffffffb7g16/bffbffffffff1ffdbffffffffdf9bfcfff7g145/6",
  "g11/7f7g19/bg34/7afffffff77f73g28/bbg22/3bfffffff6fffffff7fffffffeg10/7g41/7ffeffffff7",
  "f77g11/efff7fffffffffefffefffffff7fff7fffffff7ff77fefffefb9g10/337fffffdg11/dfffffffff",
  "bdg25/7ff7f77fffffffffdfffff5d7ffff7fffffffffbffbg21/dfffffff7g16/efffffffff7g13/cfffd",
  "g29/7ff7ff7ff7ffffffffaff2ffffeg33/1ff1g16/7fff777f6fffdfff77ff7g39/cfef6fff6fff5g52/7",
  "ff7ffffffff3ff6f7f7fffffffff77ffffffff7fffffffcfeffffdg54/4f6g19/1g23/6g13/eg12/efffff",
  "fffeg31/eeff7ff7g14/eff6ffff7g42/6g16/7ffff7d5g57/b77fffffffff5d7fffdefeg10/bg12/7ffff",
  "ffff1fffffff5ffddff7f7f7fffff7fffffd5fffdfdfffffdffffddffddg24/ddffffffff555g10/5d5fff",
  "ddg39/dffd7fb7ff7fff7g19/7fbfffffffeg40/7g10/afefeg13/eg24/7ffffefff6g37/eg35/effeg14/",
  "ag17/ag11/3g11/bffdfffffeg146/55ffffefffffff6g21/ddeffff9g34/777fffffffffe7effffd6ffff",
  "fffffeg23/51ffffdffffff5ff7ffffffff76g10/5f57fffffffffddfffdg24/cdefffefeff55g79/6g59/",
  "effff77g58/57g159/7fffffdg17/dg29/dg29/6g44/"]

/-- Packed bitset 87 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask87 : Nat := sunMask% [
  "g164/dfffffff77ffdf55ffffffffdffdg22/7eff7667g20/76g10/dg14/7g16/dg435/3g35/bfffffbg29",
  "/7g17/bg71/ddf9g11/dfffffbg27/cg16/dfffffddg28/7g20/eg146/7eg18/bbffffbffffff3g11/bg26",
  "/76g16/bg29/7g23/dffffeffeg10/ddg14/eg17/eg13/dfff7f7g10/d7g24/dg26/effdg29/55g11/bg27",
  "/e3bg15/7g58/5g16/7ff39fadff9f3d5fffaffabg13/bg13/cdff67677g35/bffffffff7g16/7fffdfcdg",
  "17/df99feff89g41/bg13/ddffffdffdfffdg13/bbg25/effcff6g17/35ffbff7g14/efffff9fffffff7g1",
  "7/eg39/ag29/ef6fffef7f7g16/7f7ffff7f7g19/7g14/7ffeg21/eff7g23/7ff7g19/9ddfffff7fffffff",
  "ffbfdg10/ddfffffffff9dg10/9g17/7f7fffffffffd5g11/57g197/7fffffffffbfdf9fffffff7g23/cg1",
  "3/cfaf7fff7g68/3ffffff7effffffff35f1ffbff0ffffffffbffffffdg25/7ffff7g23/7g12/bffffffff",
  "f7g19/4g165/5g49/5g15/77ffffdffdffdefcffffffffdf1dffffffff7ff7g16/5ffddff7f7f7g10/dfdd",
  "ffdfdfffdffdfffffffddffdfffffff7g13/ddg20/dddddg43/dffddfa7ff6g19/aff77fbfffffbg17/eg3",
  "9/eg16/7fffffffff7g68/dg25/e7fe7g13/effddg14/dffdg28/eg152/7g17/7g18/dffdfffffff7g29/5",
  "5ffffddfffff57g13/dg25/7fffff55df7g14/dfffff5f55f7dffdg19/7g13/cdeg14/77g54/7ffff4g29/",
  "5g13/bg23/bg27/eg12/dcg28/5dg146/1cfffff7g10/dfffff5ffffff7fffffeffffbg12/eg11/dffff7g",
  "17/bffffffeg44/"]

/-- Packed bitset 88 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask88 : Nat := sunMask% [
  "g164/dfffffdfdfff5fd5ffeeffffd7fdg20/6efeff66eg10/ef7ffffffff76feffffffff4g12/efeff6ff",
  "eg10/cg332/bg23/d7fdffbg11/97g13/bg27/7g179/ddg10/55fdfffffbff77g17/dffff7dg17/dfdffdd",
  "g16/5g11/7g167/4eg16/9ff3ff06fffffff3ffbffbff1ffbfffffffff7g16/36g10/26f3ff8g29/7effff",
  "26g16/dffdfeffccffffffffddd5g13/efffefff7fffeeffefeg12/ddd7fee7e7ffffffffc5f5ffffffffc",
  "7eg12/5g13/ef7f6fffffffeffdcfcfff6fdf5feg13/ef4c7fffffffffbfbfff3fbfefefefcf6dffff88ff",
  "ffag17/6f3ffffbfffffabg11/7g32/5ffdg13/bffb1fbccfbff51f9ffefafffffffffeefffbffffffffdf",
  "fffcdffb62f7g35/3ffffffff6aaffb62f7g10/ddfccg17/dfddfeaf8bg19/eeffffbff9fffffefffcg22/",
  "c8fdfffcfag11/bbffffffffaffbfbbfbffffffffeffcffffff7fdfff9fffffffb3ffbff3g11/bffffffff",
  "9fffffffbg11/dfffffbg11/9fff5g20/3ff1g13/bbff7g13/e7ffefff3b7g14/77bfff73f7g21/3bffffe",
  "ffff7ff7fe72g18/beff7fbeg20/7af6ff77f7fffffffefffffdddfffdfdbg14/bffffff33fffbbbbff953",
  "g18/bffd5dg15/91g11/53bfffffffff1g11/3fbffbffbg158/cccfffff398g21/7f7fffffffff3fdfefff",
  "ffdffffffff9fff88f2fbf7f7g32/8fb0ffffffffeefffeb2f2fffffffeffdfff6fffffff8fffffffff1f9",
  "ffbff8ffffffffbfffffb1fffffefffffffaffffffffd0fdfffffeg21/eg11/2fbfffffffff6fffffbfbg1",
  "1/cg146/df5f7fcf396fffffffffdf5g10/d5g15/efefffffffff9fffdffd6g13/9f4f5fffdfcfff2bcg10",
  "/b7fffffffffeb6fbf3b7fffffffcffdffddff5fff7f3ffffffff9dd5ff9fdffffffdfffffffd1ff9fffff",
  "ffff7fffffddffd9ddbfbg17/d9dddg31/b37fbfffffffdffddfe6ffffffffcfffffffb3ffbfb1fd3ff1fd",
  "ffeg12/effffcg29/91ff1ff8fdcff5g11/0ff1ffffffff3ff3feaffag32/5fdffeeg20/dg10/effffffff",
  "fdffffe6fe7g13/edfddg14/4ff5g17/7g10/cg152/df5f5fffffffffdf5ff77g19/dg19/dfdg15/d7ff5f",
  "dfdffff77g13/5ffffffff7ff7ff7g10/dfffdfffffffdffddffffffff9fb9ff9e8ffb9fffffbbbfffffff",
  "fefefffffe8ffffefffdaa9bffbg10/98ef9ffff9g27/beabfaaaebg10/effff4g29/5f5g11/bfffffeg10",
  "/bfffff9bfff3g23/aeg12/4g15/bfbg10/ccg288/"]

/-- Packed bitset 89 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask89 : Nat := sunMask% [
  "g164/dfffffdfdfff5fd5ffeeffff57fdg20/6efeff66e7fffffffffef7ffffffff76feffffffff4g12/ef",
  "6ff6ffeg10/cg332/bg23/d7fdffbg11/97g13/bg27/7g179/ddg10/55fdfffffbff77g17/dffff7dg17/d",
  "fdffddg16/5g11/7g167/46g16/9ff3ff06fffffff3ffbffbff1ffbfffffffff7g16/36f7ffffffff26f3f",
  "f8g29/7effff26g16/dffdfeffccffffffffddd5g13/efffefff7fffeeffefeg12/ddd7fee7e7ffffffffc",
  "5f5ffffffffc7eg12/5g13/ef7f6fffffffeffdcfcfff6fdf5f6g13/ef4c7fffffffffbfbfff3fbfefefef",
  "cf6dffff88ffffag17/6f3ffffbfffffabg11/7g32/5ffdg13/bffb1fbccfbff51f1ffefafffffffffeeff",
  "fbf7ffffffdffffcdffb62f7g35/3ffffffff6aaffb62f7g10/ddfccg17/dfddfeaf8bg19/eeffffbff9ff",
  "fffefffcg22/c8fdfffcfag11/bbffffffffaffbfbbfbffffffffeffcffffff7fdfff9fffffffb3ffbff3g",
  "11/bffffffff9fffffffbg11/dfffffbg11/9fff5g20/3ff1g13/b3ff7g13/e7ffefff3b7g14/77bfff73f",
  "7g21/3bffffeffff7ff7fe72g18/beff7fbeg20/7af6ff77f7fffffffefffffdddfffdf5bg14/bffffff33",
  "fffbbbbff953g18/bffd5dg15/91g11/53bfffffffff1g11/3fbffbffbg158/cccfffff398g21/7f7fffff",
  "ffff3fdfefffffdffffffff9fff88f2fbf7f7g32/8fb0ffffffffeefffeb2f2fffffffeffdfff6fffffff8",
  "fffffffff1f9ffbff8ffffffffbfffffb1fffffefffffffaffffffffd0fdfffffeg21/6g11/2fbffffffff",
  "f6fffff3fbg11/cg146/df5f7fcf396fffffffffdf5g10/d5g15/efefffffffff9fffdffd6g13/9f4f5fff",
  "dfcfff2bcg10/b7fffffffffeb6fbf3b7fffffffcffdffddff5fff7f3ffffffff9dd5ff9fdffffffdfffff",
  "ffd1ff9fffffffff7fffffddffd9ddbfbf7g15/d9dddg31/b37fbfffffffdffddfe6ffffffffcfffffffb3",
  "ffbfb1fd3ff1fdffeg12/effffcg29/91ff1ff8fdcff5g11/0ff1ffffffff3ff3feaffag32/5fdffeeg20/",
  "dg10/efffffffffdffffe6fe7g13/edfddg14/4ff5g11/7fffff7g10/cg152/df5f5fffffffffdf5ff77g1",
  "9/dg19/dfdg15/d7ff5fdfdffff77g13/5ffffffff7ff7ff7g10/dfffdfffffffdffddffffffff9fb9ff9e",
  "8ffb9fffffbbbffffffffefefffffe8ffffefffdaa9bffbg10/98ef9ffff9g27/beabfaaaebg10/effff4g",
  "29/5f5g11/bfffffeg10/bfffff9bfff3g23/aeg12/4g15/bfbg10/ccg288/"]

/-- Packed bitset 90 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask90 : Nat := sunMask% [
  "g164/dfffffdffffffff5ffeeffffd7fdg20/eg20/7fffffffff6g10/dg388/d7ffffbg11/d7g41/7g180/",
  "dg11/dfdfffffbg51/dg196/6eg19/3ff6efffffff3ffffffff7ffbfffffffff7g17/eg16/eg35/67g16/d",
  "ffffeffeg10/dg23/7fffffffffeg19/7g10/dg102/3fffffffffdfffffffbag22/7ffffffbfffffeg65/b",
  "bffffffffdff9ffefag14/bg17/b6af7g49/b6af7g11/dfecg17/dffffeaffbg25/bg12/cg22/cg35/bg35",
  "/bbffbg14/bg16/bg29/dfff7g41/7g13/efffeg20/7fbffff7f7g21/3fffffeffff7fffff7bg19/efffff",
  "eg20/7ff7ff77f7g14/ddfffdfdbg21/b7fffffffffbf3g18/bfff5g17/5g11/57g10/5g11/7g168/eg41/",
  "7g81/ef6f2g22/efffffffffdfbfffffag15/dg13/afffffffffdfffffffeg21/eg13/bg29/eg148/df7ff",
  "f7f7fffffffffdf5g39/9fffdg17/df7f5fffdfdfffffdg23/7fbfff7g14/dff5fff7f7fffffffffdfdff9",
  "g17/1ff9fffffffff7fffffdfffd9ffffbg17/d9dg33/b77fbfffffffdfffdfe6ffffffffcfffffffb7ffb",
  "fb5ffbffdffffeg17/cg33/7fffffcff5g11/5ffdffffffff7ff7ffeffeg37/eeg20/dg10/eg14/e6feg14",
  "/efffdg14/7g20/7g10/eg152/dfdf5g11/5g23/dg19/dg18/7ff7fdfdffff7g14/dffffffff7ff7ff7g10",
  "/dfffdfffffffdfffdg10/bdfffeaffbg26/affffeg21/dfffdg37/bfaebg45/5g13/bg16/bg34/eeg12/d",
  "g29/dg288/"]

/-- Packed bitset 91 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask91 : Nat := sunMask% [
  "g1172/bffbffbffffffffbffffffffbffbg38/bffbffbg61/eg44/eg20/eg23/eg54/eg33/bfbfffffeg10",
  "/ag24/bffffbfffffag62/bffbbfbfffbg25/bg57/bg13/bg71/bffffffffeg27/bg34/bbg160/efffeg22",
  "/bg28/bbg35/bfffffbeg85/bfbg53/bg27/bg169/bfeg56/bg58/efffeg22/efffffffffbfbffbffag29/",
  "afffffffffbfffffffeg33/bfbg15/bfbg164/efbg43/eg45/bfeg53/bffffffffbg23/bg47/bg34/bbffb",
  "g37/bbffbg25/eg30/bffbffbg17/bffbg14/bffbg37/eg32/eg17/eg482/eg69/eg16/bg28/bg332/"]

/-- Packed bitset 92 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask92 : Nat := sunMask% [
  "g164/dg11/dfd5ffffffffdffdg20/7fffff7feg10/ef7ffffffff76g10/5g31/dg597/ddg13/dfffffbg2",
  "1/dffff7g20/dffddg28/7g167/5eg16/dff3ff1ffffffff3ffbffbff9ffbg39/6f7ff9g29/7fffff76g16",
  "/dffffeffcg10/ddg14/eg17/eg30/d7g41/7g12/dffffff6fffffeg16/d7fffffffffbfbfffbfbg10/dff",
  "ffa9g22/6f7ffffbfffffbbg44/5g19/b1fbdffbffdfffffffag14/bffffffffdfffffdfff7ff7g44/7fff",
  "fb7af7g11/dfddg17/dfddffff9bg28/9fffffefffdg22/dffdfffdfag11/bg17/bg11/cg12/9fffffffb7",
  "ffbff3g11/bffffffff9g37/dfff5g20/3g17/bff7g13/efffefffbg16/7fbffff3f7g21/bbffffeffff7g",
  "25/beff7ffeg23/7fff7f7fffffffefffffdddg29/3fffffffff9dbg22/5g17/5g11/53g10/5g11/7g200/",
  "7g19/dg12/9g58/ef2f2fffffffeffffff7fffffffcfffffffff5f9fffff8g15/9g13/afffffffff1fffff",
  "ffeg33/3fbfffffffff7fffffffbg11/cg152/df7dg12/5g46/dg16/7f5fffffdfffbbdg10/bg12/7fbf3b",
  "7g10/dffddff7fff7f3ffffffffdfd5ff9fdg14/d9ff9g15/ddfff9fdg20/d9dddg31/b37fbfffffffdffd",
  "dfe7ffffffffcfffffffb7ffffb7fd7ffdfdffeg17/cg29/d5ffdffdfdcg14/5ffdffffffff7ff7fefffeg",
  "59/dg10/eg15/7fe7g14/dfddg14/5ffdg28/cg152/dfdf5fffffffffdf5g23/dg37/d7ffdfdfdffff7g14",
  "/dffffffff7ff7ff7g22/dffddffffffffdffdffdfcfffdg25/cg11/dg14/ddefdg39/eeg11/effffcg29/",
  "5g30/bg34/aeg28/bg12/dg289/"]

/-- Packed bitset 93 in the quad geo8r07neg x certificate. -/
noncomputable def certificateQuadGeo8R07NegXMask93 : Nat := sunMask% [
  "g176/7ff7g32/7g20/7ffffffff77g10/7g899/7g17/bff3ff3ffffffff3ffffffffbffbfffffffff7g28/",
  "37f3ffbg35/7g22/effeeg41/efeg43/7eg88/bg18/ag22/7ffffffbfffffeg45/7g16/bffb3fbfffbff7f",
  "fbg19/bg17/b7ff7g49/b7ff7g38/bffbg25/bg71/bg35/bbffbg31/bg29/bfff7g20/7g16/bfff7g14/7f",
  "feg20/7fbfff77f7g21/bg10/7g25/bfff7ffeg23/6ff7ff7g37/bffffff77fffffffffbfbg22/7g17/7g1",
  "1/77g10/7g187/bg22/7f7fffffffffbg18/bfffbg41/bg16/efff6g22/eg11/bfffffag29/ag17/eg35/b",
  "g17/bg164/efff7g11/7g29/efffffffffbg23/7f7g11/eg23/6fbfff7g17/7fffff7ffffffffbg23/bffb",
  "fffffffff7g10/bg23/bg35/7ffbg31/b3ffbfb3ffbg25/eg30/3ff3g20/3g14/7g38/7ffffeg32/eg14/e",
  "7fe7g32/7g20/7g167/7g74/7g11/7g26/7ff7g37/bfffffaffbg26/ag11/bg14/bfffbg37/affebg45/7g",
  "30/bfffffbg361/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R07NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R07NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R07NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R07NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R07NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R07NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R07NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R07NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R07NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R07NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R07NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R07NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R07NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R07NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R07NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R07NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R07NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R07NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R07NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R07NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R07NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R07NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R07NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R07NegXMask23
private noncomputable def m22c450 : Nat := certificateQuadGeo8R07NegXMask24
private noncomputable def m23 : Nat := certificateQuadGeo8R07NegXMask25
private noncomputable def m24 : Nat := certificateQuadGeo8R07NegXMask26
private noncomputable def m25 : Nat := certificateQuadGeo8R07NegXMask27
private noncomputable def m26 : Nat := certificateQuadGeo8R07NegXMask28
private noncomputable def m27 : Nat := certificateQuadGeo8R07NegXMask29
private noncomputable def m28 : Nat := certificateQuadGeo8R07NegXMask30
private noncomputable def m29 : Nat := certificateQuadGeo8R07NegXMask31
private noncomputable def m30 : Nat := certificateQuadGeo8R07NegXMask32
private noncomputable def m31 : Nat := certificateQuadGeo8R07NegXMask33
private noncomputable def m32 : Nat := certificateQuadGeo8R07NegXMask34
private noncomputable def m33 : Nat := certificateQuadGeo8R07NegXMask35
private noncomputable def m34 : Nat := certificateQuadGeo8R07NegXMask36
private noncomputable def m35 : Nat := certificateQuadGeo8R07NegXMask37
private noncomputable def m36 : Nat := certificateQuadGeo8R07NegXMask38
private noncomputable def m37 : Nat := certificateQuadGeo8R07NegXMask39
private noncomputable def m38 : Nat := certificateQuadGeo8R07NegXMask40
private noncomputable def m39 : Nat := certificateQuadGeo8R07NegXMask41
private noncomputable def m40 : Nat := certificateQuadGeo8R07NegXMask42
private noncomputable def m41 : Nat := certificateQuadGeo8R07NegXMask43
private noncomputable def m42 : Nat := certificateQuadGeo8R07NegXMask44
private noncomputable def m43 : Nat := certificateQuadGeo8R07NegXMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo8R07NegXMask46
private noncomputable def m44 : Nat := certificateQuadGeo8R07NegXMask47
private noncomputable def m44c0 : Nat := certificateQuadGeo8R07NegXMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R07NegXMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R07NegXMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R07NegXMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R07NegXMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R07NegXMask53
private noncomputable def m49c0 : Nat := certificateQuadGeo8R07NegXMask54
private noncomputable def m50 : Nat := certificateQuadGeo8R07NegXMask55
private noncomputable def m51 : Nat := certificateQuadGeo8R07NegXMask56
private noncomputable def m52 : Nat := certificateQuadGeo8R07NegXMask57
private noncomputable def m53 : Nat := certificateQuadGeo8R07NegXMask58
private noncomputable def m54 : Nat := certificateQuadGeo8R07NegXMask59
private noncomputable def m55 : Nat := certificateQuadGeo8R07NegXMask60
private noncomputable def m56 : Nat := certificateQuadGeo8R07NegXMask61
private noncomputable def m57 : Nat := certificateQuadGeo8R07NegXMask62
private noncomputable def m58 : Nat := certificateQuadGeo8R07NegXMask63
private noncomputable def m59 : Nat := certificateQuadGeo8R07NegXMask64
private noncomputable def m60 : Nat := certificateQuadGeo8R07NegXMask65
private noncomputable def m61 : Nat := certificateQuadGeo8R07NegXMask66
private noncomputable def m62 : Nat := certificateQuadGeo8R07NegXMask67
private noncomputable def m63 : Nat := certificateQuadGeo8R07NegXMask68
private noncomputable def m64 : Nat := certificateQuadGeo8R07NegXMask69
private noncomputable def m64c0 : Nat := certificateQuadGeo8R07NegXMask70
private noncomputable def m65 : Nat := certificateQuadGeo8R07NegXMask71
private noncomputable def m65c0 : Nat := certificateQuadGeo8R07NegXMask72
private noncomputable def m66 : Nat := certificateQuadGeo8R07NegXMask73
private noncomputable def m67 : Nat := certificateQuadGeo8R07NegXMask74
private noncomputable def m68 : Nat := certificateQuadGeo8R07NegXMask75
private noncomputable def m69 : Nat := certificateQuadGeo8R07NegXMask76
private noncomputable def m70 : Nat := certificateQuadGeo8R07NegXMask77
private noncomputable def m71 : Nat := certificateQuadGeo8R07NegXMask78
private noncomputable def m72 : Nat := certificateQuadGeo8R07NegXMask79
private noncomputable def m73 : Nat := certificateQuadGeo8R07NegXMask80
private noncomputable def m74 : Nat := certificateQuadGeo8R07NegXMask81
private noncomputable def m75 : Nat := certificateQuadGeo8R07NegXMask82
private noncomputable def m75c0 : Nat := certificateQuadGeo8R07NegXMask83
private noncomputable def m76 : Nat := certificateQuadGeo8R07NegXMask84
private noncomputable def m77 : Nat := certificateQuadGeo8R07NegXMask85
private noncomputable def m78 : Nat := certificateQuadGeo8R07NegXMask86
private noncomputable def m79 : Nat := certificateQuadGeo8R07NegXMask87
private noncomputable def m80 : Nat := certificateQuadGeo8R07NegXMask88
private noncomputable def m80c0 : Nat := certificateQuadGeo8R07NegXMask89
private noncomputable def m81 : Nat := certificateQuadGeo8R07NegXMask90
private noncomputable def m82 : Nat := certificateQuadGeo8R07NegXMask91
private noncomputable def m83 : Nat := certificateQuadGeo8R07NegXMask92
private noncomputable def m84 : Nat := certificateQuadGeo8R07NegXMask93

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [56, 48124, 37534, 34320, 93908, 43536, 37538, 26696, 69650, 260650, 199405, 285431, 180161,
    109173, 266328, 26773, 69364, 10165, 100795, 45214, 103073, 10407, 104176, 94047, 27254,
    129137, 196414, 10359, 79154, 94097, 42544, 94291, 129743, 69958, 298996, 69896, 243497,
    66320, 112126, 208, 163046, 52681, 53662, 310145, 281606, 34801, 249569, 123154, 129159,
    293188, 95099, 281592, 186665, 10920, 95447, 236135, 139865, 333713, 293942, 95130, 1415,
    125196, 115507, 260150, 70160, 104526, 42719, 277847, 11000, 1455, 124524, 142807, 266546,
    36033, 1807, 199740, 294005, 70797, 95329, 1407, 80246, 188156, 150689, 70371, 39457, 44683,
    150850, 266519, 27830, 27854, 37888, 27456, 198321, 49473, 163730, 64081, 139937, 70887,
    282184, 35994, 809, 68329, 189217, 255575, 35402, 158389, 299117, 180324, 293878, 52900,
    70331, 53731, 310163, 79864, 293888, 299019, 39562, 80168, 210903, 290011, 158205, 195359,
    140326, 280365, 11550, 310701, 368546, 61698, 66991, 111858, 39156, 129862, 115927, 269894,
    70718, 193466, 11101, 49873, 40540, 48916, 80454, 49655, 128748, 994, 28502, 294021, 34891,
    320580, 12088, 294047, 223162, 50455, 344056, 3944, 294079, 14233, 14298, 149927, 1867, 46720,
    29407, 14723, 294138, 130151, 284806, 209471, 178830, 127428, 69462, 72923, 103646, 127774,
    294437, 71804, 101185, 294256, 187424, 54433, 209526, 250157, 329627, 40686, 272660, 208267,
    206537, 294096, 239833, 164475, 81563, 73145, 138747, 268494, 188281, 85596, 143018, 3794,
    180522, 355291, 2504, 81767, 286941, 139377, 205737, 81117, 261506, 243707, 346529, 43038,
    226570, 52975, 71613, 35522, 169910, 54859, 169171, 294201, 97535, 201016, 81321, 211090,
    261576, 104883, 55635, 201049, 13058, 104911, 46190, 199903, 13090, 287807, 240995, 65030,
    400635, 292477, 322725, 130051, 116427, 200358, 130260, 164503, 247168, 294326, 15140, 31232,
    16607, 105441, 294342, 83532, 46591, 30316, 273694, 309236, 209691, 206134, 16076, 210785,
    102332, 294384, 302580, 5162, 31960, 68804, 97220, 116600, 255543, 30794, 392639, 127717,
    46776, 211638, 96264, 49741, 294416, 179383, 12900, 243643, 28922, 107340, 169677, 294319,
    350434, 14088, 71905, 13215, 304100, 310747, 164512, 111885, 15034, 340974, 247189, 16508,
    130667, 316132, 115046, 116884, 129189, 46920, 218007, 15163, 180938, 83301, 301896, 40849,
    96866, 55815, 130788, 117689, 294579, 3195, 105547, 105558, 43223, 179527, 282193, 16943,
    65554, 211119, 105651, 181057, 198377, 240724, 294637, 152616, 17215, 170498, 131154, 344065,
    98199, 222676, 361633, 85814, 83893, 147838, 83964, 278238, 161620, 104732, 85498, 29242,
    17679, 46228, 44336, 295075, 65784, 152087, 96195, 116144, 116735, 243802, 130498, 14345,
    131643, 72287, 218281, 117551, 153159, 341111, 187781, 351068, 355316, 170308, 102085, 226639,
    364427, 131844, 317683, 242382, 84675, 123770, 50921, 40959, 140421, 116977, 144006, 144026,
    270210, 137405, 50190, 250369, 30119, 84844, 339895, 72577, 295028, 241377, 108058, 167178,
    55168, 36584, 311637, 144126, 41152, 131067, 151891, 270583, 143533, 4851, 152686, 291695,
    190230, 166060, 98125, 47011, 17229, 294883, 322354, 131177, 56068, 113424, 46592, 41215,
    132632, 208551, 209701, 294963, 132719, 109063, 194334, 346811, 295002, 181187, 118163,
    348747, 17756, 199990, 130123, 13816, 50081, 117496, 212274, 153227, 73408, 222927, 140387,
    96891, 164610, 117697, 109871, 294803, 294828, 16951, 304496, 56404, 194226, 304351, 295043,
    55931, 309030, 294863]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [259771, 164659, 56043, 30275, 294896, 152811, 294934, 35763, 190274, 262387, 206095, 294710,
    326368, 153522, 74047, 295098, 295113, 144627, 295190, 295203, 295231, 295249, 284949, 171385,
    421304, 295290, 144728, 118232, 268797, 250937, 86161, 362446, 171514, 190886, 284984, 295366,
    341323, 295411, 148000, 262690, 256189, 320257, 98694, 86485, 251061, 331817, 295514, 391201,
    423998, 398733, 56866, 247296, 422251, 113932, 230452, 315203, 56925, 19144, 262866, 295619,
    323078, 295649, 254738, 251216, 253837, 244815, 402267, 237550, 309460, 133656, 57243, 124029,
    295894, 369179, 303358, 400178, 259822, 432382, 87285, 358075, 148256, 240014, 295989, 20072,
    219011, 319741, 209990, 305832, 354827, 358089, 388363, 20314, 296042, 146135, 251501, 396881,
    6742, 296086, 296101, 354976, 296122, 313528, 323348, 332244, 296147, 313542, 172083, 296170,
    6833, 369796, 102557, 309706, 20503, 362734, 421679, 98932, 432388, 197964, 296345, 303389,
    74865, 214281, 390893, 235820, 230988, 296378, 296396, 296406, 75001, 7022, 309794, 7067,
    344909, 288980, 341773, 57993, 301000, 255362, 119233, 296511, 183098, 106298, 253260, 398859,
    311527, 419485, 110721, 296531, 21100, 323838, 165003, 254165, 88530, 253329, 108584, 345076,
    296582, 75578, 296604, 154389, 367712, 301086, 75642, 271831, 364631, 254405, 326739, 346375,
    283460, 196928, 7607, 432412, 252052, 315363, 68918, 21664, 291863, 313804, 214529, 281176,
    385140, 420073, 385620, 21874, 387838, 380113, 7935, 186117, 99069, 296688, 119792, 407216,
    325111, 183647, 22103, 291438, 296752, 328193, 296771, 203201, 22267, 75708, 296860, 89367,
    120038, 296869, 296906, 8001, 352909, 296918, 173228, 278450, 173279, 75839, 296944, 389634,
    313916, 228690, 328306, 296972, 296991, 245758, 173384, 428951, 356786, 242587, 219384,
    173484, 215145, 347287, 297018, 225168, 380731, 401462, 428468, 377972, 215268, 428598,
    155370, 120571, 311902, 242243, 8391, 8427, 280584, 329812, 155498, 276018, 297196, 297219,
    184216, 23207, 23217, 99568, 412219, 90541, 99635, 108203, 380891, 90793, 297332, 297353,
    193021, 381457, 368994, 320381, 9425, 297395, 297420, 160103, 381140, 174315, 393988, 23874,
    297468, 384103, 297494, 318744, 297510, 184722, 409224, 166694, 400283, 334133, 291985,
    106641, 193181, 349758, 297610, 424129, 165463, 297647, 297653, 229213, 91442, 297706, 232459,
    24309, 156580, 232491, 234569, 265087, 365246, 77263, 297786, 42055, 410548, 177852, 186348,
    156609, 77419, 148399, 265163, 375095, 103985, 297848, 252255, 391399, 285218, 126758, 134251,
    185080, 403037, 276878, 281970, 121880, 342599, 276983, 241974, 342673, 77972, 92205, 134540,
    353480, 25040, 298086, 298106, 406322, 298127, 257935, 246703, 298156, 134753, 216782, 60756,
    60777, 141590, 298213, 157057, 157073, 25566, 409746, 322151, 360186, 249422, 243450, 157116,
    246841, 432427, 66151, 298298, 298309, 185422, 298330, 234816, 25736, 234837, 168285, 165759,
    416254, 414657, 298448, 222368, 135520, 25915, 93135, 252608, 298495, 298513, 327033, 52409,
    100341, 149799, 277575, 298591, 26074, 298601, 242798, 242807, 333598, 52490, 226306, 205137,
    139276, 359919, 93620, 298732, 127203, 281361, 233443, 235618, 234963, 106926, 359758, 329544,
    277771, 279166, 124352, 157529, 398285, 176803, 78699, 78713, 258371, 429698, 416267]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7, 93897, 63941, 103005, 195201, 9964, 127250, 43565, 217460, 27081, 10013, 44727, 260659,
    10153, 48831, 129, 10062, 205402, 208649, 301758, 69994, 169439, 52582, 243480, 49238, 45186,
    239546, 10443, 277819, 288, 101051, 79102, 34945, 37593, 27783, 100747, 293635, 70136, 193367,
    35809, 168387, 150309, 672, 298975, 69876, 125548, 103179, 376018, 34987, 34587, 298953, 962,
    211478, 45259, 249960, 210878, 103193, 70963, 319300, 300269, 53690, 52830, 48895, 175755,
    168449, 39867, 11523, 168425, 44587, 1089, 158233, 125787, 44792, 124506, 165977, 320048,
    217587, 236159, 79151, 63287, 311091, 161361, 267641, 169513, 150492, 35337, 97494, 71720,
    70661, 12115, 150798, 35890, 53833, 1290, 95217, 79654, 63308, 105257, 1470, 266602, 28423,
    243539, 327149, 12816, 197596, 320072, 71657, 320650, 163866, 36262, 2108, 236595, 388290,
    61754, 35948, 12237, 101592, 28179, 112298, 44111, 49998, 27953, 288095, 333730, 299328,
    267707, 299185, 127514, 13665, 13698, 272117, 354740, 54124, 180607, 2727, 84375, 46166,
    16387, 272461, 54376, 46818, 101793, 200200, 29707, 81397, 158572, 95885, 220553, 188342,
    55053, 3343, 309048, 66859, 299583, 15984, 206780, 31742, 62436, 267731, 104421, 71509, 72778,
    240979, 299324, 80549, 158044, 35234, 1437, 101568, 70817, 150876, 1779, 53748, 115834, 39617,
    1724, 28141, 64389, 163714, 382686, 299167, 269980, 217748, 199805, 112404, 292460, 189660,
    142832, 198291, 169872, 2532, 253880, 140237, 72848, 250055, 28614, 2601, 187068, 117400,
    197630, 2095, 14864, 46847, 14906, 116339, 151175, 169975, 300441, 131677, 96734, 113135,
    186712, 278116, 181370, 256064, 273065, 233753, 262021, 304322, 229931, 96791, 16674, 83400,
    15215, 136840, 195431, 299537, 299567, 84700, 131935, 198729, 44298, 159288, 83555, 132101,
    382931, 218079, 67539, 218394, 153329, 15612, 3481, 50240, 255954, 256105, 241412, 149311,
    109946, 290099, 181566, 290833, 85267, 350386, 65238, 171086, 294955, 62416, 206808, 30436,
    267181, 236996, 299302, 127893, 143679, 97178, 132740, 17719, 5151, 30683, 74144, 153593,
    166478, 112875, 86253, 301670, 300828, 301695, 237371, 213624, 57255, 145804, 263147, 305708,
    206998, 408823, 355701, 57633, 6722, 148335, 382750, 323380, 242548, 383309, 353999, 405876,
    197307, 7004, 374836, 352669, 429408, 224673, 224714, 299653, 224765, 418814, 224783, 227317,
    372855, 129552, 414177, 207319, 330051, 406001, 21717, 337530, 172801, 119860, 203151, 176431,
    89227, 198005, 33282, 418205, 259670, 306743, 379160, 214948, 332809, 199059, 332835, 76216,
    299740, 430911, 416935, 173701, 328580, 102751, 364861, 411117, 184145, 51684, 276357, 350601,
    156067, 90831, 9395, 394006, 219545, 319843, 33718]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 3, 3) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 9974, 48139, 38757, 106983, 175719, 69728, 10335, 10481, 208480, 169474, 199368, 64526,
    94067, 139342, 574, 71013, 287, 61612, 1229, 104401, 36134, 161317, 37736, 287238, 115885,
    5300, 94640, 35433, 793, 130133, 52696, 161490, 196013, 70815, 163792, 53886, 140016, 236431,
    13523, 354384, 193663, 81904, 290121, 107316, 83390, 65044, 229084, 292328, 109879, 152001,
    164713, 83926, 273597, 226703, 293547, 117924, 249604, 194356, 74208, 68827, 421467, 427791,
    210068, 20441, 59194, 231811, 328969]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 7, 7) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [267828, 9974, 9997, 34409, 329, 63084, 69728, 63100, 38879, 34446, 330896, 10960, 27196, 61612,
    303107, 1229, 322318, 128503, 298991, 150403, 300368, 167034, 125491, 140016, 28367, 95244,
    38167, 2896, 162154, 83390, 65044, 65077, 244074, 45566, 109879, 266805, 273597, 244174,
    230642, 376421, 20820, 230962, 74954, 302816, 334096]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 5, 5) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26, 9974, 52559, 38757, 34409, 63084, 260269, 208480, 78819, 69728, 333, 42580, 94156, 94191,
    64482, 34927, 70083, 71013, 64156, 125491, 27196, 61612, 95109, 793, 201066, 357844, 79922,
    95244, 95538, 104401, 13523, 271518, 322318, 45566, 315038, 152001, 164713, 293547, 200639,
    244174, 249604, 74208, 427791, 330444, 126602, 20441, 406222, 76464, 334096]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 7, 5) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [267824, 9974, 48139, 38757, 63084, 166779, 205414, 10335, 208480, 169474, 27013, 199368,
    242103, 94067, 38879, 79456, 303107, 48815, 287, 10960, 125491, 139844, 161317, 321878, 71013,
    272163, 36134, 196013, 287238, 163792, 140016, 28367, 5300, 236431, 130133, 377566, 235529,
    107316, 112701, 167415, 83390, 262051, 244074, 109879, 164713, 273597, 226703, 200639, 244174,
    20820, 74954, 379085, 248438, 363117, 411018, 421140, 349344, 243014, 59613]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 5, 7) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [267828, 100609, 111293, 63084, 9997, 93972, 94212, 44727, 63100, 66905, 329, 43594, 79169,
    100700, 267994, 125491, 293728, 112108, 26879, 239546, 107768, 66375, 161796, 150258, 27783,
    45186, 487, 284593, 37619, 34446, 78819, 34927, 293635, 478, 272235, 34587, 104080, 49268,
    233552, 94979, 70073, 103018, 101049, 27483, 147203, 300224, 115543, 70136, 94602, 45818,
    10692, 1513, 53690, 95071, 79673, 70410, 187503, 150403, 39349, 150309, 95665, 11523, 124933,
    45298, 289953, 27989, 150876, 95538, 217567, 79741, 129847, 37755, 103193, 64562, 136322,
    68486, 37885, 1693, 161493, 49602, 94790, 63627, 351559, 70663, 1473, 188384, 123224, 303843,
    12237, 10937, 28108, 28179, 300569, 95393, 1653, 28285, 300400, 101948, 73159, 80549, 70505,
    80414, 163897, 70722, 63214, 49998, 109388, 180256, 117364, 199805, 149150, 163922, 2095,
    196528, 66490, 235731, 12467, 116000, 116018, 299482, 236452, 17778, 152164, 16527, 233753,
    212042, 159323, 16919, 309098, 167516, 218092, 84049, 187549, 12115, 71509, 107065, 64794,
    71068, 95244, 63308, 39617, 243539, 147252, 105301, 243149, 266692, 54084, 29408, 333730,
    292460, 38167, 2438, 1927, 270072, 253880, 321433, 357356, 300368, 300394, 12816, 54259,
    189287, 304672, 28857, 71720, 101793, 2896, 166332, 270763, 170182, 162071, 235537, 129333,
    200319, 254930, 304293, 81594, 269685, 167408, 140374, 168595, 72360, 317108, 356840, 212326,
    83390, 16674, 65424, 299553, 46954, 300501, 40961, 73627, 241310, 377896, 46465, 241360, 4517,
    127128, 137427, 194255, 5529, 206671, 109879, 300661, 158807, 229781, 40387, 132343, 319519,
    212649, 294955, 294692, 212109, 304989, 1249, 199243, 1490, 1585, 115834, 193530, 54225,
    180577, 379819, 72817, 103429, 228088, 197592, 2616, 293654, 13665, 177266, 71782, 178122,
    54376, 14864, 71838, 2880, 244211, 29008, 227819, 223655, 96643, 161567, 304692, 152232,
    300627, 270114, 261595, 131677, 188453, 117625, 74373, 82557, 83199, 83245, 83330, 131822,
    300127, 195431, 97889, 44298, 56379, 363931, 300650, 262109, 367352, 344125, 317807, 68719,
    29025, 4452, 317701, 190411, 147498, 4489, 196217, 143425, 51010, 321301, 170932, 273457,
    69046, 147802, 195332, 45566, 286848, 3349, 153329, 4837, 3420, 255853, 83709, 218125, 85029,
    36673, 15708, 255954, 209342, 113412, 56096, 31689, 51135, 84020, 330352, 239931, 404897,
    244174, 317729, 365520, 317864, 273703, 126457, 181915, 300751, 273906, 41421, 383069, 315746,
    212983, 182053, 227027, 145059, 380366, 305345, 392967, 316245, 244662, 206943, 244721,
    188668, 309564, 360306, 145845, 425799, 327695, 213809, 368472, 317146, 172373, 302205,
    119352, 254799, 418806, 271178, 345000, 346927, 390337, 417531, 306375, 32879, 318309, 364617,
    346940, 220646, 402302, 289076, 313769, 21530, 210102, 345196, 245557, 386766, 384950, 366008,
    414822, 414309, 88955, 418343, 207516, 430312, 275536, 293020, 353006, 398055, 168760, 318519,
    155429, 302816, 411117, 388594, 243277, 367181, 336679, 301193, 349645, 396225, 378004,
    219545, 207807, 301241, 232570, 141431, 307930, 257775, 318906, 375118, 301267, 257785,
    225819, 24984, 141489, 302876, 240224, 301365, 373687, 299916, 249379, 235912, 277154, 146526,
    358964, 376980, 404740, 301439, 419360, 47999, 66757, 314603, 66125, 285949, 298238, 298243,
    366740, 111168, 319048, 403960, 62867, 432441, 161185, 422489, 157370, 363693, 395924, 135440,
    319129]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 1, 1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [7, 93897, 103005, 9964, 43565, 48815, 106983, 217460, 48831, 127250, 208649, 27196, 129, 49238,
    205414, 48895, 10153, 298975, 298991, 34987, 150492, 169439, 210878, 228026, 308862, 69994,
    139844, 44587, 277819, 175755, 301758, 79151, 321878, 236159, 360444, 61612, 35948, 168449,
    39867, 311099, 27953, 80306, 163714, 221145, 74304, 46818, 2185, 81397, 188342, 15612, 196006,
    140016, 1437, 101592, 1229, 64389, 165977, 68416, 81749, 140075, 282481, 28614, 117400, 16387,
    272461, 2108, 200200, 95885, 113135, 73299, 143256, 96791, 212514, 73601, 244074, 38416,
    167261, 199922, 109946, 181566, 65238, 230025, 301670, 311723, 263147, 303375, 408823, 344980,
    330051, 203149, 293003, 332831, 332835, 424379, 347352, 173701, 47552, 102751, 424447, 184145,
    334096, 203675, 328830]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 3, 3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [48815, 43580, 80, 52568, 160723, 10219, 64508, 27196, 43608, 48501, 10048, 69707, 27293, 10153,
    34941, 27934, 42580, 161221, 123075, 139844, 142037, 100748, 293466, 66785, 34987, 52703, 838,
    69720, 107008, 128503, 94360, 853, 27316, 61612, 139971, 199516, 1704, 301758, 68995, 151071,
    885, 308867, 49369, 229271, 301772, 280311, 260844, 40557, 35155, 282356, 66449, 272808,
    109477, 115565, 1389, 140016, 147423, 115919, 79811, 198469, 169532, 147359, 79604, 39306,
    199456, 400349, 28080, 42651, 28688, 127393, 1229, 112578, 197568, 81860, 117402, 242173,
    211867, 125735, 242336, 143271, 102066, 381019, 301948, 170923, 200551, 309224, 343458,
    288338, 208227, 199717, 29260, 196006, 35890, 72778, 97313, 270036, 70817, 109445, 222037,
    116609, 29448, 310180, 353863, 151103, 108006, 71748, 247991, 237078, 360444, 164166, 304044,
    72031, 301802, 243778, 81472, 73062, 235492, 262306, 109807, 229876, 83200, 131825, 304793,
    255750, 18009, 241356, 205968, 4359, 253930, 30069, 181460, 152568, 131016, 233777, 301952,
    344087, 301846, 304953, 230025, 14642, 305103, 197737, 132953, 378876, 381727, 375486, 410091,
    305673, 318255, 119621, 323843, 231312, 313776, 390052, 203149, 296800, 347352, 47552, 334096,
    9208, 53259, 134066, 421230, 342695, 299898, 314479, 284328, 25056, 238942, 260011, 351476]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 1, 1) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [93897, 9964, 34349, 34409, 80, 52568, 160723, 127250, 27196, 48501, 43608, 43852, 10048, 42580,
    10443, 44587, 27293, 198423, 34941, 147182, 193332, 69728, 49238, 115488, 34987, 128503,
    66940, 64482, 27316, 61612, 79151, 63990, 199201, 150492, 169532, 301758, 94360, 109477,
    49369, 291518, 44752, 35155, 236159, 208511, 331055, 229271, 175755, 42651, 1429, 198469,
    163714, 299082, 158271, 44780, 1229, 2516, 74304, 2185, 73006, 95885, 82285, 96519, 96558,
    229876, 15047, 102066, 65058, 83446, 97996, 200547, 15602, 29260, 196006, 1089, 290028, 70835,
    147423, 1470, 382686, 112578, 46152, 189966, 68416, 127729, 117400, 3958, 71748, 2023, 151331,
    211867, 301796, 139052, 125735, 242336, 73060, 81549, 164255, 262316, 46888, 72332, 235015,
    127286, 188342, 73569, 73601, 127651, 161996, 411342, 140465, 152640, 190452, 109946, 36774,
    343458, 267731, 118193, 311723, 293337, 313776, 88680, 172958, 332835, 424383, 238070, 424704,
    173701, 302239, 334096, 192968, 33547, 9208, 343802, 396408, 319895, 314479, 299942]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [93897, 9964, 166779, 157734, 48815, 10219, 127250, 42614, 42580, 106983, 48831, 38822, 205414,
    242103, 293466, 198423, 139844, 44587, 293839, 10153, 52703, 34987, 48895, 79151, 308862,
    303120, 235466, 229271, 321878, 1704, 48841, 301758, 400349, 35948, 112539, 198469, 35155,
    169532, 236159, 143132, 279573, 28337, 140016, 70817, 101592, 147423, 158141, 27953, 375261,
    197568, 81860, 151099, 74304, 16387, 242173, 179458, 218229, 113135, 72322, 143256, 229913,
    319476, 85234, 150798, 46124, 199778, 208245, 1470, 64389, 351025, 222037, 116609, 46152,
    311442, 36123, 117402, 71748, 322227, 247991, 300429, 166273, 81397, 360444, 242336, 286211,
    404895, 164255, 82495, 201247, 248263, 109807, 220516, 160961, 15120, 284774, 304735, 137175,
    229931, 72426, 212514, 299286, 73601, 378434, 140482, 190452, 18038, 230025, 208227, 197737,
    305162, 114165, 237784, 352354, 303375, 312369, 344980, 318255, 356106, 203149, 271889,
    120460, 347352, 426203, 184145, 360101, 68073, 388067, 297482, 193067, 300192, 42110, 330648,
    187990, 134272, 232663, 302432, 421364, 403838, 25056, 299940, 52316, 351476, 165795]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [267828, 93897, 100609, 111293, 63084, 9997, 127250, 43565, 34409, 226449, 239546, 94212, 52568,
    45186, 63100, 333, 169402, 100700, 27196, 10443, 48831, 10062, 169439, 37635, 27783, 44587,
    78819, 260659, 64482, 161796, 293635, 42580, 34446, 34927, 69728, 49238, 61612, 34587, 52799,
    101049, 10676, 147182, 128503, 70136, 79356, 150309, 148663, 300224, 320048, 53525, 107232,
    94602, 1229, 199201, 53690, 95071, 150403, 103018, 63990, 376018, 34987, 236159, 45818,
    298991, 188223, 79922, 291518, 1470, 317550, 27989, 79673, 301758, 79151, 186580, 103193,
    1437, 242133, 351559, 37755, 175755, 95217, 101568, 208822, 95538, 150492, 331055, 70661,
    70835, 49602, 94790, 165977, 1089, 290028, 63287, 150876, 28285, 27955, 28423, 123126, 28657,
    11523, 311091, 163714, 189966, 199805, 149150, 221145, 73006, 196528, 72332, 302337, 193725,
    233753, 83330, 188342, 195431, 212524, 159323, 241310, 127651, 15602, 260844, 12115, 240979,
    12237, 158044, 28179, 79654, 115834, 140075, 322541, 300368, 163922, 346731, 71720, 272461,
    198558, 101793, 14906, 109525, 322318, 16406, 95885, 301796, 96519, 12467, 161553, 164255,
    168610, 273022, 393645, 235015, 85642, 97820, 65044, 300501, 287226, 300661, 158807, 40387,
    149311, 186052, 100976, 272047, 196006, 71509, 72778, 299324, 80549, 199243, 35234, 95244,
    163896, 63308, 39867, 1724, 382686, 112578, 13523, 243149, 2438, 68416, 81749, 267707, 253880,
    54225, 379819, 127729, 36221, 250055, 28614, 197592, 117400, 180607, 300400, 84375, 158331,
    54376, 2095, 46847, 29707, 302598, 81397, 211867, 66490, 272841, 125735, 200319, 96558,
    116000, 355361, 254930, 17796, 280791, 73060, 81549, 31047, 161944, 302613, 82495, 272982,
    304293, 262316, 300627, 140645, 110097, 127286, 74373, 278107, 236812, 181370, 189772, 284774,
    262021, 131822, 300127, 96791, 299539, 412961, 299567, 56379, 159302, 73569, 73601, 83555,
    45566, 411342, 218079, 5598, 218392, 170480, 152640, 3420, 327216, 190452, 229781, 255954,
    237169, 162345, 17255, 167261, 36728, 109946, 325187, 153446, 36774, 350386, 65238, 30367,
    330352, 200639, 299596, 404897, 118193, 313178, 144665, 288423, 425010, 273924, 420478, 41421,
    390775, 315746, 182065, 300828, 414078, 227027, 400418, 315161, 263147, 305708, 330444,
    202577, 317146, 172373, 197992, 429442, 405965, 88680, 330051, 245557, 88955, 319775, 119860,
    214762, 89227, 76145, 215123, 332835, 424383, 299740, 238070, 90071, 173701, 302816, 76464,
    411117, 424447, 372048, 155550, 394370, 334096, 192968, 156067, 189086, 394006, 207785,
    378016, 134162, 307930, 257785, 141489, 92213, 302876, 284328, 299920, 232811, 299942, 66137,
    413402, 111176, 111784, 319048, 403960, 289810, 319129]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26, 7, 9974, 195201, 65, 199197, 52559, 34349, 208480, 129, 217456, 44727, 94156, 205402,
    312787, 48222, 208511, 27155, 208649, 9964, 210878, 95109, 260269, 743, 161361, 48895, 37593,
    243480, 34945, 277819, 35948, 1290, 1779, 150916, 54034, 49998, 243539, 189660, 46818, 236595,
    314995, 17160, 331676, 315038, 164713, 241412, 30436, 301695, 427791]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 7, 3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 34349, 80, 93972, 48222, 478, 487, 66940, 112108, 115488, 220080, 147203, 9964, 43852,
    160723, 94156, 66375, 217567, 107768, 49369, 27914, 330896, 180256, 109477, 743, 161361,
    65058, 212040, 208511, 125484, 48230, 95109, 35155, 243539, 112173, 129847, 284624, 2023,
    235731, 244020, 46952, 1473, 10937, 299082, 80414, 44780, 150916, 38167, 29448, 143032,
    160830, 115026, 117970, 166993, 314995, 83390, 16674, 241286, 301963, 161996, 83709, 218125,
    209342, 31605, 241412, 84049, 267731, 244174, 18870, 99050, 313776, 207422, 293020, 388594,
    422445, 204127, 388754, 314479, 150223]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 5, 1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 9974, 195201, 69638, 65, 100630, 199197, 34349, 52559, 80, 48222, 129, 217456, 160723,
    115488, 93972, 205402, 272134, 312787, 94156, 208685, 27155, 78899, 487, 266491, 123, 208511,
    66940, 48230, 743, 235397, 12177, 95109, 54034, 260269, 37593, 115368, 69850, 34945, 52877,
    80400, 1779, 44780, 150916, 101644, 161361, 180256, 314995, 331676, 315038, 31605, 422445,
    347704, 368139]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 7, 1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 103005, 195201, 217460, 93972, 44727, 129, 205402, 125491, 298975, 10153, 112108, 37593,
    69994, 288, 208649, 487, 330896, 28367, 161361, 180256, 236595, 100747, 34945, 277819, 210878,
    35948, 1290, 38167, 46818, 115026, 200200, 9964, 48895, 1473, 168449, 1779, 49998, 187503,
    243539, 189660, 12816, 2047, 14864, 2108, 2896, 83390, 16674, 15215, 153329, 83709, 241412,
    85267, 294955, 267731, 244174, 304989, 301670, 227317, 129552, 21567, 219545]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 5, 3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 267824, 93897, 103005, 9974, 9964, 63084, 166779, 127250, 9997, 48815, 43565, 44727, 48831,
    208649, 69994, 242103, 26879, 10153, 277819, 10013, 42614, 129, 205414, 301758, 100747,
    139844, 94067, 49268, 44587, 308862, 169439, 70136, 112108, 48895, 38879, 10960, 79456,
    150309, 235466, 293635, 303107, 64572, 34987, 34587, 103179, 962, 236159, 161317, 168449,
    188384, 125787, 80306, 125491, 66375, 79151, 321878, 1513, 140016, 12237, 279573, 95244,
    101592, 95665, 49998, 35337, 261344, 360444, 187549, 150798, 35948, 1290, 128726, 70817,
    28110, 150876, 70722, 79654, 208822, 1470, 95538, 64389, 243539, 333730, 377566, 12816, 37948,
    16387, 36262, 2095, 46818, 2108, 304236, 300419, 208910, 117432, 81397, 158572, 83199, 220553,
    185965, 388290, 188342, 44298, 109879, 15612, 309048, 149311, 273597, 84049, 230025, 97062,
    304989, 158044, 35234, 70815, 1437, 63287, 123224, 115834, 199778, 39617, 68398, 27953,
    351025, 236431, 311442, 288095, 292460, 38167, 299187, 127514, 378050, 28610, 13698, 54124,
    206444, 2727, 74304, 209472, 322227, 312181, 82056, 101372, 151175, 2896, 166332, 113081,
    29707, 302598, 140651, 237111, 74358, 220516, 113135, 117644, 312739, 143256, 83284, 16624,
    229913, 83390, 16674, 299553, 244074, 38416, 17130, 140866, 67539, 169291, 153329, 140482,
    82692, 50240, 290833, 294955, 226703, 239931, 267731, 244174, 48673, 301670, 145804, 263147,
    358060, 303375, 408823, 119016, 172205, 376421, 20820, 249795, 355887, 248438, 419318, 386766,
    384950, 7837, 306489, 366008, 374343, 356106, 203149, 318435, 154831, 313988, 299740, 430911,
    243014, 347352, 184145, 59613, 349530, 60073, 350599, 264630, 410454, 9395, 388067, 91028,
    60233, 297482, 203968, 219545, 319843]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [48139, 195201, 205402, 260659, 45186, 239546, 10335, 61563, 49238, 288, 243480, 287, 376018,
    168425, 199368, 26881, 125121, 27783, 27013, 125548, 157822, 27315, 11506, 37593, 95308,
    210878, 79505, 105257, 1704, 319300, 320048, 53690, 36134, 127752, 154, 260728, 196013, 71509,
    1089, 5300, 272163, 39867, 266602, 61654, 269980, 130133, 140237, 229643, 235529, 2601,
    353856, 54376, 14906, 181370, 198729, 382931, 170476, 66859, 164713, 290099, 111691, 206818,
    16084, 206998, 354848, 330051, 363117, 225254, 302395, 302816, 51684]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 3, 7) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [157734, 45186, 329, 239546, 93972, 27783, 157822, 107768, 125121, 52703, 34927, 53612, 53690,
    27315, 176845, 154, 42580, 95308, 79505, 139359, 150403, 199366, 286011, 478, 37885, 112539,
    1704, 130133, 197568, 196528, 294692, 169474, 103193, 1265, 80549, 64794, 71005, 11523,
    266602, 45298, 300368, 2616, 223223, 177266, 2958, 218229, 160963, 127281, 74373, 233753,
    190125, 162226, 73627, 3420, 255853, 111691, 14650, 258543, 330051, 333970, 120460, 391870,
    388594, 76663, 367181, 68073]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 1, 5) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [195201, 205402, 10062, 106983, 45186, 329, 239546, 49238, 288, 78819, 27783, 107768, 53690,
    320048, 150403, 210878, 103193, 1704, 130133, 71720, 14906, 101049, 125548, 71509, 1089,
    71005, 39867, 11523, 311091, 266602, 269980, 140237, 300368, 2601, 2616, 54376, 200200, 95885,
    222882, 74373, 181370, 233753, 15215, 73627, 3420, 66859, 241412, 109946, 181566, 85267,
    111691, 145845, 230642, 206998, 207315, 330051, 391870, 302816, 76663, 51684, 156067, 349645]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 3, 5) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [48139, 93933, 34927, 49238, 288, 243480, 26881, 107768, 45773, 10268, 199366, 376018, 287,
    125121, 27013, 27315, 53612, 125548, 169474, 157822, 79505, 139359, 112539, 150970, 176845,
    94448, 260728, 95308, 210878, 147223, 1704, 130133, 223223, 261928, 206818, 154, 196013,
    95355, 1089, 49906, 28179, 62110, 11438, 272163, 12050, 151055, 311091, 266606, 266663,
    109619, 269980, 36134, 140237, 2601, 353856, 2616, 294303, 14906, 311128, 233653, 218229,
    50650, 116866, 127281, 181371, 180914, 136840, 190125, 382931, 170476, 164713, 212442, 97095,
    16084, 327347, 258543, 354848, 405901, 330051, 333970, 363117, 231618, 165165, 120460, 391870,
    178901]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 1, 7) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [63084, 285607, 266317, 43580, 260654, 301758, 34521, 107768, 43594, 123, 284593, 69707, 94212,
    107008, 10219, 196414, 52703, 78913, 252734, 69728, 329, 78947, 10153, 94047, 44573, 78891,
    136224, 34446, 142037, 27316, 129742, 69958, 293639, 100700, 27010, 128488, 157864, 27110,
    68307, 43675, 66375, 94439, 303759, 112126, 124451, 100748, 79154, 49287, 310129, 68342,
    300224, 217495, 217477, 111296, 311410, 68995, 45837, 280311, 94979, 236135, 136274, 138725,
    193437, 64572, 35912, 96110, 161330, 266571, 157923, 189501, 247836, 39412, 27404, 49438,
    150381, 303827, 229271, 10898, 249569, 221355, 123174, 177928, 115543, 115565, 39306, 66956,
    260836, 205850, 100933, 49473, 28148, 626, 100917, 310718, 112185, 109419, 150441, 885, 35155,
    266663, 10987, 361584, 79766, 308862, 303811, 115437, 107110, 28371, 48845, 169542, 28298,
    79811, 39025, 79839, 303843, 235466, 107139, 236159, 272302, 157902, 205479, 115748, 220132,
    211491, 1563, 11523, 128748, 107908, 1172, 70704, 12005, 284667, 1314, 39867, 303868, 40557,
    300254, 97313, 158232, 34883, 299086, 158271, 39886, 29298, 42723, 254485, 1490, 28214,
    124922, 150609, 49873, 10937, 268477, 129917, 294017, 299069, 28080, 269892, 28688, 70835,
    115809, 1214, 104604, 63214, 193501, 299117, 61789, 11438, 261506, 29504, 280991, 270010,
    2726, 151448, 2358, 299335, 247106, 236478, 357341, 179358, 197592, 81228, 13665, 81860,
    228346, 304223, 186382, 28869, 221145, 223234, 197278, 211540, 167047, 54378, 39993, 104887,
    241220, 101795, 13058, 166268, 14914, 287807, 208938, 266747, 223268, 13160, 269612, 130009,
    29770, 38328, 272841, 130260, 80603, 303952, 270063, 301862, 13487, 222037, 282407, 188279,
    143018, 36104, 109632, 111397, 29403, 29448, 304380, 147451, 222739, 196589, 116144, 2553,
    36195, 226570, 310180, 320471, 177316, 303984, 72906, 223576, 72930, 103632, 158535, 54867,
    378812, 116710, 35590, 291538, 304010, 222048, 272786, 66490, 209527, 170182, 304044, 167316,
    304278, 49779, 136493, 29805, 373566, 127000, 129333, 17796, 236626, 103731, 160938, 259186,
    304293, 269684, 272510, 233725, 235492, 29915, 243809, 341001, 40237, 131861, 105478, 84675,
    364433, 153329, 55282, 30312, 96022, 171014, 185882, 29168, 31759, 85372, 304639, 139536,
    217921, 39891, 268503, 304128, 29388, 142196, 193956, 304166, 286926, 29503, 28614, 52975,
    223184, 35555, 185830, 108846, 40034, 116333, 359710, 381623, 239809, 304243, 143060, 105340,
    110039, 29818, 152164, 181291, 244020, 140358, 81615, 131615, 304310, 236772, 127447, 117551,
    131748, 83175, 405410, 196617, 113137, 31221, 181668, 273065, 233753, 304448, 111639, 127621,
    43175, 105463, 44260, 194183, 127343, 281687, 294577, 243907, 83545, 367352, 253930, 282193,
    31361, 200495, 309115, 301952, 294629, 177940, 200551, 105133, 267095, 83709, 96963, 131139,
    132275, 304591, 261719, 18038, 309213, 162366, 319505, 98199, 113445, 132359, 374459, 304922,
    31681, 303290, 190522, 153502, 98299, 288338, 30400, 84094, 41270, 62001, 30516, 285469,
    364114, 200759, 5120, 30620, 5655, 3666, 150143, 13499, 236431, 220788, 39691, 280887, 327188,
    54303, 282503, 261345, 2131, 268169, 158545, 136469, 223308, 304694, 170737, 217817, 170779,
    109807, 229876, 72287, 223351, 217987, 170250, 304396, 261909, 162137, 109824, 160961, 212249,
    83199, 83200, 137175, 72414, 164555, 163457, 131825, 241340, 388290, 131872, 127644, 55798,
    4148, 338146, 131952, 304793, 39798, 46952, 56373, 127651, 29998, 144026, 66802, 115105,
    31266]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [149960, 137375, 30041, 125912, 30069, 105579, 16943, 304496, 241360, 304825, 159360, 229566,
    15441, 244090, 250392, 53121, 115127, 206026, 159382, 267063, 113291, 200506, 66585, 137427,
    105650, 170923, 45549, 304847, 149269, 67521, 195332, 304351, 38446, 140465, 3412, 82741,
    229783, 62356, 294883, 139128, 256098, 162338, 14595, 177425, 229828, 309224, 305052, 395576,
    343873, 164375, 153404, 322638, 299976, 241021, 304953, 416302, 123868, 190556, 288247, 97052,
    14650, 206103, 237218, 31791, 31800, 304973, 48673, 304981, 132719, 62536, 3606, 223059,
    30557, 131460, 228068, 302582, 101517, 304665, 179134, 50398, 152087, 16363, 153072, 143737,
    282625, 166245, 181316, 14380, 389550, 304735, 143271, 229913, 364427, 102180, 212040, 40291,
    367361, 98014, 3195, 222276, 16885, 305032, 343425, 239883, 117800, 181460, 55155, 98076,
    168657, 267898, 140934, 123788, 175979, 304938, 65238, 303200, 55433, 153522, 210785, 116563,
    51198, 304362, 109612, 284918, 305013, 168685, 17756, 56258, 117354, 394238, 273722, 147905,
    102385, 98440, 387581, 305103, 177505, 288386, 194385, 171339, 305149, 190701, 392695, 362395,
    390395, 132953, 171506, 190888, 295312, 391629, 367448, 196784, 248703, 295362, 258543,
    258558, 305205, 341365, 5761, 244552, 251033, 305290, 230318, 248992, 98694, 404129, 320812,
    145160, 113875, 398702, 305318, 105953, 86518, 244633, 305340, 274181, 305386, 404155, 315186,
    372635, 56925, 243226, 305401, 425778, 251204, 379896, 251230, 305426, 201958, 365755, 237622,
    6378, 295695, 145414, 202036, 218872, 267332, 177612, 283108, 213554, 305514, 202162, 191210,
    305541, 182440, 389826, 393789, 428157, 195579, 305606, 295868, 305622, 182516, 305673,
    118613, 251316, 145831, 331010, 305683, 415261, 98778, 334965, 305775, 263211, 211261, 146012,
    389213, 381841, 292967, 118728, 224132, 382727, 182618, 395160, 323246, 242052, 380428,
    187705, 305983, 87763, 306006, 306025, 179969, 341597, 176193, 98957, 172263, 235041, 87905,
    306064, 354002, 400703, 228515, 191605, 219170, 6922, 374808, 372821, 341671, 318133, 129254,
    256652, 390897, 306202, 306218, 374859, 316321, 7052, 154033, 164910, 164921, 306243, 191752,
    318217, 166872, 58025, 296489, 7149, 102650, 427300, 385176, 119408, 214435, 154232, 404370,
    354082, 271176, 20996, 326007, 256796, 391496, 399803, 88438, 88457, 7467, 254606, 306352,
    407188, 119621, 172619, 306373, 231320, 306399, 283460, 346499, 251944, 361930, 398503, 88724,
    390024, 380636, 380651, 414802, 220250, 290472, 21821, 21858, 306489, 390052, 380113, 119682,
    88953, 21993, 281713, 22024, 177704, 187445, 172960, 126683, 386440, 229186, 306627, 165119,
    306659, 367018, 351233, 354709, 154976, 210235, 259913, 234392, 120133, 278450, 159945,
    114445, 59223, 376664, 59265, 33389, 420721, 173310, 306822, 379178, 108129, 347272, 219367,
    76120, 316467, 306844, 197084, 306886, 314032, 89839, 99329, 306911, 238001, 398346, 257311,
    167967, 238038, 306979, 99411, 128228, 155423, 155429, 106579, 245889, 307036, 120749, 301156,
    184143, 307059, 155550, 120783, 8593, 314118, 99565, 358634, 90541, 279964, 307113, 8816,
    386543, 418251, 23370, 8868, 359850, 356291, 192730, 307178, 412580, 293369, 307200, 184343,
    269291, 69569, 232068, 174078, 60015, 174115, 179987, 307248, 68031, 307264, 414471, 370160,
    428135, 9219, 430033, 384827, 195123, 90915, 203845, 339310, 257545, 186565, 247527, 38679,
    91129, 208400, 63894, 204062, 307477, 225384, 321567, 278677, 246337, 322295, 47737, 184779,
    91257, 401592, 280210, 307530, 307583, 307584, 307609, 91322, 307654, 395441]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [174507, 307669, 394032, 99924, 388691, 307683, 195182, 121588, 265062, 197453, 286520, 307734,
    307749, 297727, 307785, 314412, 373283, 24510, 366482, 9850, 100041, 307852, 234615, 225731,
    421230, 300192, 297840, 423551, 424493, 307898, 420312, 375104, 301277, 124848, 91841, 301283,
    297901, 121840, 156743, 232682, 377462, 246565, 342590, 431393, 185151, 377479, 216521,
    342695, 129628, 216553, 92205, 92212, 92252, 301734, 308019, 308037, 25054, 394065, 308064,
    324653, 371048, 350018, 375160, 52072, 317240, 308108, 399426, 308122, 66136, 413403, 25614,
    66171, 279001, 277402, 308377, 384382, 258223, 308499, 346031, 108680, 298447, 298448, 108242,
    308534, 308554, 314726, 388013, 62969, 249446, 122512, 111227, 303560, 37403, 308629, 204760,
    266014, 146901, 308652, 357465, 279104, 248174, 308678, 427004, 242798, 334185, 228969,
    253764, 308719, 226329, 148594, 93620, 66287, 233405, 226338, 63051, 302881, 234958, 388935,
    239397, 387106, 242828, 421898, 302986, 124402, 424760, 359670, 168309, 378705, 428503,
    308828, 157649, 330174]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0,
  1, 1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [12, 93908, 66867, 43536, 111293, 80, 93972, 9997, 35169, 161796, 43608, 10165, 63100, 69650,
    66905, 199395, 61585, 69688, 123075, 112108, 10437, 107836, 34927, 26879, 150258, 125491,
    312787, 115402, 243497, 45214, 104325, 78819, 27785, 239546, 66320, 26936, 69896, 160759,
    42580, 267994, 161221, 26739, 330151, 49545, 79890, 272129, 42683, 63627, 49268, 311573,
    150597, 49675, 478, 45812, 136381, 125553, 79741, 169532, 27989, 26811, 42694, 373538, 317041,
    94677, 504, 108740, 128503, 199516, 52777, 877, 103193, 179226, 187503, 150403, 300300, 79535,
    35050, 35890, 40530, 45298, 308867, 79604, 42719, 150850, 151071, 335504, 10692, 147423,
    39617, 147424, 340892, 125533, 199456, 199717, 161493, 29260, 95333, 279598, 1417, 71068,
    136615, 1779, 44752, 80454, 49970, 12080, 29529, 11678, 49899, 64794, 1389, 1585, 28108,
    158253, 300569, 95141, 169586, 80414, 53747, 63308, 127393, 260208, 243149, 301874, 258437,
    30816, 247991, 198233, 55635, 84385, 116528, 190529, 199967, 208227, 368546, 107065, 158397,
    44683, 1455, 28179, 112311, 163897, 161529, 188384, 71005, 68398, 107267, 30762, 2327, 189629,
    211620, 29416, 2506, 269646, 253880, 136648, 379819, 36221, 14748, 52930, 177266, 82900,
    233688, 13110, 196528, 248263, 294533, 212284, 83245, 294575, 220553, 83301, 102066, 304433,
    153227, 300127, 3098, 127478, 18009, 40961, 4481, 72612, 167506, 167207, 300661, 309030,
    309193, 56096, 190486, 63773, 65268, 71509, 37885, 70797, 70505, 288045, 66991, 123224,
    111858, 147252, 136523, 369336, 116609, 255543, 81731, 193530, 1927, 81767, 197568, 300368,
    126980, 223162, 285694, 29604, 294201, 197407, 237078, 209490, 81391, 67422, 4076, 46870,
    111387, 116846, 167408, 177064, 322603, 185940, 127103, 170308, 107433, 244253, 301896,
    211965, 16674, 237128, 319476, 65456, 230046, 140840, 125931, 46465, 16951, 15462, 309098,
    130999, 321301, 341150, 311470, 83652, 304873, 311198, 369582, 55925, 218092, 313015, 85062,
    166414, 237168, 209342, 206713, 309049, 344087, 240496, 36755, 98219, 181528, 175984, 294692,
    309236, 206796, 212689, 317729, 39822, 260108, 149368, 235507, 181187, 282608, 103883, 113574,
    317864, 410006, 32010, 367241, 364132, 354644, 273817, 352093, 32073, 86053, 378876, 212983,
    218650, 56608, 285557, 86437, 335817, 408699, 171688, 426539, 18832, 379489, 18916, 309370,
    56817, 234035, 209747, 341510, 6052, 300870, 133414, 404180, 309468, 309583, 320282, 293128,
    318000, 244963, 405845, 416870, 425799, 390832, 148256, 224169, 332137, 274624, 87428, 6934,
    309804, 172373, 154018, 301002, 231072, 344952, 119352, 318255, 345000, 311525, 393106,
    309830, 355041, 45663, 338615, 195947, 258809, 115294, 321536, 210084, 315894, 210102, 345196,
    367771, 408989, 386101, 7935, 400478, 260243, 58754, 413231, 203018, 430312, 397063, 225159,
    302058, 302824, 177214, 432459, 417495, 349645, 178662, 423793, 312602, 307625, 176591, 33763,
    204218, 307711, 281433, 45046, 339618, 333283, 204379, 310074, 174711, 9922]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -1, -1) (0, 1, 1)
  c23 = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [267828, 37538, 37534, 78802, 310115, 43854, 10225, 285431, 266320, 37619, 49250, 180161,
    157734, 94346, 94097, 34941, 10359, 293749, 34987, 282356, 104080, 103125, 10874, 293728,
    268012, 37755, 34974, 224, 94360, 27196, 258428, 1407, 70331, 53690, 104176, 48501, 103073,
    34587, 112155, 310691, 838, 103245, 293980, 27854, 290011, 109173, 216, 38928, 196124, 188156,
    248844, 48830, 158205, 1249, 42651, 45286, 95130, 294047, 150876, 151006, 1653, 10959, 11101,
    94790, 105301, 292460, 80669, 43017, 310214, 163922, 201049, 206638, 5603, 343458, 30420,
    94291, 109477, 196006, 104535, 28337, 12321, 158143, 36033, 52900, 95695, 112578, 68572,
    180792, 85596, 124952, 101721, 286941, 139377, 158985, 96293, 229306, 189287, 67135, 180607,
    201006, 50455, 14864, 46190, 300429, 405704, 44877, 179458, 235011, 317683, 190125, 143380,
    128933, 181448, 241356, 130891, 229518, 381019, 4452, 317701, 65554, 267081, 132160, 206702,
    15708, 309056, 310284, 97033, 35763, 294723, 230025, 31822, 278238, 305183, 315746, 239945,
    182053, 341323, 309356, 258568, 256261, 247356, 182486, 319741, 267422, 88706, 310396, 306972,
    155370, 9082, 9103, 377767, 429791]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -1, -1) (0, 1, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [267828, 26694, 48450, 9963, 63970, 205415, 193331, 63117, 34944, 43854, 78899, 10017, 154,
    142052, 111507, 27147, 79058, 198428, 157843, 42519, 34941, 10361, 94346, 157734, 48501,
    94204, 94360, 139343, 64014, 45805, 536, 115505, 95372, 838, 150470, 150491, 224, 111544,
    27186, 43861, 187049, 129873, 109477, 248844, 80669, 208, 34661, 187423, 79440, 402510, 49442,
    52807, 45286, 95130, 161509, 12321, 151006, 1653, 48953, 310214, 294233, 49692, 52987, 56342,
    96891, 166035, 181448, 188503, 325069, 48830, 38928, 112155, 260923, 72781, 150707, 35934,
    38111, 28337, 196101, 11490, 28267, 10959, 158143, 158291, 267670, 39657, 54022, 28729, 64386,
    81637, 29352, 68572, 124952, 69023, 180577, 116699, 177008, 222606, 193566, 300429, 29900,
    105380, 178129, 218261, 190125, 312703, 128933, 5413, 74484, 164593, 241356, 109860, 310464,
    48648, 4452, 112818, 267081, 362168, 67539, 233935, 229802, 270610, 97033, 239910, 320723,
    117235, 278238, 319550, 368926, 305183, 410830, 206903, 310636, 383688, 141296, 385499,
    263953, 208393, 411547, 162667, 47545, 309991]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -3, -3) (0, 1, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [267828, 26694, 37534, 78802, 310115, 94132, 285429, 266320, 37627, 111507, 78899, 224, 142052,
    79058, 180161, 198428, 157734, 293749, 34941, 157843, 38928, 103125, 268012, 34987, 79217,
    34974, 536, 94360, 27196, 95372, 199201, 64014, 259568, 38923, 61612, 34587, 260150, 1407,
    196124, 838, 293980, 280975, 290011, 48501, 111544, 109477, 150707, 310691, 317545, 80669,
    193691, 161882, 187423, 52807, 1249, 80549, 136936, 95130, 158143, 64386, 180607, 163922,
    294233, 161897, 199903, 97747, 316172, 96891, 143380, 367301, 48830, 260923, 128631, 196006,
    299324, 42651, 46123, 151006, 95538, 54022, 28729, 94790, 382681, 80966, 68572, 229327, 80773,
    139379, 310457, 116699, 201006, 50455, 235011, 261992, 128933, 166035, 241356, 4452, 362168,
    102203, 67539, 132160, 304607, 229802, 270610, 309056, 110297, 343466, 15941, 325069, 211153,
    281702, 267729, 278238, 305183, 315746, 182065, 182177, 253013, 359361, 256261, 202462,
    119472, 267422, 58363, 401352, 336240, 89023, 231687, 306652, 351278, 162667, 309991, 410538,
    429791]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -1, -3) (0, 1, 1)
  c26 = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [267824, 26694, 48450, 37538, 9963, 48815, 193331, 34944, 310115, 205415, 78899, 43854, 142052,
    285431, 10017, 100776, 10361, 79058, 157843, 42519, 154, 94346, 157734, 94204, 139343, 293466,
    103125, 39066, 104176, 104081, 282318, 95372, 248844, 150491, 103073, 224, 43861, 308886,
    196126, 34587, 37755, 52807, 80511, 129873, 310214, 152453, 216, 94291, 79440, 97305, 45286,
    161509, 128726, 150876, 11490, 28390, 10959, 48620, 48953, 310691, 12339, 228322, 286901,
    2648, 188320, 163922, 56342, 181448, 15564, 30420, 38928, 35017, 260923, 38111, 46123, 28337,
    12321, 205838, 1653, 28267, 158143, 158291, 267670, 39657, 28729, 94790, 80942, 40610, 199837,
    211638, 96279, 67380, 2114, 179458, 218261, 302342, 317683, 126175, 190125, 128933, 255750,
    166035, 40959, 206638, 317701, 267081, 113356, 118116, 126292, 73935, 200531, 110208, 67539,
    151916, 15708, 270610, 309056, 97033, 239906, 209701, 117235, 56204, 415894, 305086, 341323,
    258568, 118537, 253013, 254533, 247356, 19123, 19181, 416282, 133721, 312399, 51387, 162667,
    247772, 9082, 432475, 384145]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -3, -1) (0, 1, 1)
  c27 = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 267828, 93908, 43536, 111283, 38769, 9963, 26694, 43564, 9997, 26635, 43600, 63100, 205415,
    161796, 241176, 78899, 266360, 69650, 111507, 34546, 69809, 154, 239546, 242096, 38928, 34944,
    208, 10437, 148643, 34661, 115402, 224, 69688, 63964, 10361, 61577, 128538, 10206, 104325,
    43788, 115488, 157843, 100675, 161221, 107883, 38884, 139343, 48830, 111544, 160759, 369106,
    26907, 104081, 536, 27785, 139934, 253589, 45988, 504, 128505, 49268, 94346, 259178, 125567,
    217619, 129819, 357213, 112021, 361400, 312787, 443, 70116, 199456, 63627, 79890, 150470, 478,
    79058, 109362, 79604, 147423, 311573, 45812, 260824, 10687, 402510, 49442, 220364, 104312,
    70320, 43861, 335476, 288035, 95141, 158143, 308867, 79440, 72781, 196101, 158253, 267670,
    64692, 316117, 268226, 35050, 49899, 52807, 12302, 1389, 45286, 63271, 112539, 95617, 169586,
    158291, 311099, 127393, 286175, 260208, 222775, 378301, 211769, 201016, 82959, 161882, 70942,
    158371, 107065, 158397, 44738, 1473, 95333, 161509, 1417, 95372, 49606, 1822, 70569, 193466,
    163897, 49723, 44752, 208766, 48953, 95665, 208185, 54022, 382681, 29352, 223123, 415803,
    375261, 211620, 38167, 62154, 170701, 54227, 180577, 177008, 258437, 308944, 71720, 294233,
    243643, 3974, 272780, 176949, 340892, 327366, 304433, 300127, 96891, 143380, 3098, 166035,
    181448, 188503, 161593, 102212, 55352, 63773, 405723, 211153, 175984, 346303, 30367, 239910,
    320723, 61757, 12306, 35934, 1265, 139352, 37885, 46123, 320586, 210951, 61741, 188384,
    281641, 28267, 63308, 1470, 199740, 111858, 222179, 321272, 325694, 68408, 124952, 294161,
    199837, 81731, 311078, 38179, 12734, 270865, 13537, 2543, 148770, 136657, 142876, 158432,
    311114, 300368, 126980, 158478, 29612, 188320, 72871, 116256, 294208, 13928, 48970, 115008,
    64993, 311129, 67422, 292895, 200272, 4076, 262316, 116813, 218261, 406664, 14417, 292513,
    316146, 236817, 16674, 16701, 152400, 280141, 40858, 65443, 312703, 128933, 198708, 273408,
    5413, 374605, 74484, 164597, 73621, 98045, 300517, 4341, 109860, 310464, 48648, 43214, 229526,
    310489, 273154, 230046, 30089, 112818, 46465, 16951, 15462, 105640, 362168, 408430, 311184,
    286848, 261687, 67539, 132161, 301980, 370685, 167554, 300696, 132249, 321420, 235555, 166400,
    229800, 159532, 56119, 40408, 131228, 137533, 178209, 293529, 171042, 294656, 15968, 279415,
    294693, 331410, 273613, 117235, 212689, 319550, 194381, 367241, 312710, 408654, 118232,
    291389, 144844, 56608, 239973, 223716, 418717, 408699, 341418, 248299, 427074, 400999, 18832,
    234039, 311273, 56866, 417736, 6052, 410830, 408725, 19181, 404180, 293128, 383688, 141296,
    405845, 224033, 219007, 311317, 422638, 176880, 402230, 154177, 75218, 385499, 318255, 245396,
    420712, 119515, 428719, 258809, 365983, 220935, 401352, 426024, 306448, 58632, 263953, 426645,
    119887, 397063, 398055, 90039, 363314, 432485, 246024, 9082, 176514, 321239, 328836, 215894,
    246187, 156222, 333100, 246276, 411131, 348044]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -3, -3) (0, 1, 1)
  c28 = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [26591, 93933, 48450, 157734, 10165, 10017, 63117, 150258, 93972, 285429, 27147, 61585, 38923,
    34941, 243497, 66320, 79535, 287964, 199516, 293806, 43854, 94204, 29260, 150706, 49970,
    123075, 34927, 115786, 150403, 281702, 48501, 123102, 69896, 27186, 44001, 12321, 11490,
    80306, 43832, 136523, 255543, 109660, 188316, 29529, 30816, 310214, 14748, 195663, 222606,
    285694, 13110, 310751, 83080, 73733, 140840, 55925, 237168, 97033, 355041, 338615, 210102,
    345196]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -5, -5) (0, 1, 1)
  c29 = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [49215, 26591, 48450, 150258, 93933, 10268, 291500, 69928, 94204, 44001, 27147, 123075, 38923,
    104343, 94311, 26881, 69897, 205523, 115790, 281702, 48501, 112155, 28059, 150706, 3698,
    168454, 129951, 166231, 310214, 195663, 71209, 96309, 285694, 97524, 96332, 400379, 196461,
    210984, 201683, 83080, 359346, 262140, 31546, 166439, 62451, 171246, 17484, 183464, 183477,
    259882, 225159]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -7, -7) (0, 1, 1)
  c30 = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [49215, 26591, 150258, 66334, 93933, 34624, 79535, 34987, 27147, 243497, 69928, 34941, 266411,
    259568, 45194, 123075, 27186, 44001, 189, 38923, 69897, 104343, 29260, 49970, 113010, 281702,
    48501, 161493, 129951, 158275, 14748, 222606, 285692, 97524, 310751, 140840, 268200, 262140,
    137459, 55925, 237168, 62451, 346345, 355041, 210102, 291847, 183464]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -5, -7) (0, 1, 1)
  c31 = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [9981, 48450, 93933, 10017, 157734, 93972, 48815, 26936, 53442, 45298, 157750, 293806, 107798,
    168454, 104176, 123075, 282318, 287964, 199516, 150706, 211478, 150597, 45156, 43854, 94204,
    178763, 29260, 80306, 150403, 39066, 205523, 44001, 115790, 12321, 11490, 61793, 129791,
    31592, 171246, 69897, 95099, 28059, 3698, 10959, 123224, 158062, 136523, 80942, 46736, 378829,
    29529, 310214, 195663, 220776, 97524, 294434, 81391, 83080, 151657, 211965, 56342, 152453,
    4303, 4426, 140840, 105585, 31546, 97033, 199967, 221232, 338615, 225159, 69194, 121337]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -7, -5) (0, 1, 1)
  c32 = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 267828, 43536, 111293, 9963, 26694, 9997, 63970, 43608, 285429, 63100, 161796, 63117,
    78899, 69650, 45194, 111507, 123075, 38923, 38928, 69688, 154, 312787, 242096, 239546, 10437,
    150258, 224, 45214, 111544, 66334, 27147, 536, 161221, 198428, 125490, 142052, 104325, 243497,
    157843, 267994, 27785, 10206, 27186, 160759, 34941, 148643, 221957, 45805, 79058, 136381,
    259178, 169466, 258405, 280975, 150597, 293806, 94360, 45812, 260150, 150470, 311573, 34987,
    48501, 64014, 37627, 109477, 125553, 70116, 63627, 109469, 317545, 259568, 189, 128505,
    128538, 187423, 129951, 196124, 34974, 288045, 151006, 188384, 48830, 42719, 402510, 147423,
    95141, 27914, 29260, 70942, 49899, 52807, 161509, 169586, 49723, 44752, 158143, 158291,
    260208, 188316, 177008, 193691, 150707, 44746, 95130, 1417, 320586, 70505, 95372, 158253,
    163897, 1470, 199740, 286175, 415803, 62154, 311078, 38179, 116699, 13780, 180607, 316117,
    161882, 30908, 96891, 325069, 281702, 161493, 61698, 107057, 158397, 139352, 37885, 46123,
    61741, 64910, 1193, 39617, 39657, 311091, 222179, 187049, 382681, 255543, 109660, 211620,
    80669, 81731, 69023, 67084, 12734, 130402, 62193, 136657, 258437, 71647, 29590, 285694, 29612,
    308944, 50455, 71720, 294233, 96332, 197407, 161897, 311511, 176949, 255742, 97747, 16674,
    419467, 143380, 222941, 18009, 300517, 73733, 140840, 161593, 367301, 140855, 170932, 17028,
    167533, 304513, 55925, 144179, 237168, 271643, 46590, 55352, 63773, 48658, 271582, 15922,
    211153, 261826, 293944, 260923, 12306, 35934, 42651, 70797, 1304, 123211, 70569, 63308, 54022,
    111858, 80966, 116609, 223123, 68572, 124952, 193976, 193530, 12762, 180577, 80773, 158985,
    14748, 72852, 228088, 222606, 125793, 71680, 72871, 201006, 116256, 201624, 402519, 322228,
    189232, 55635, 196528, 340892, 3000, 81411, 262316, 310751, 43123, 116813, 29900, 111387,
    97684, 167408, 177064, 147667, 167429, 193725, 97770, 85642, 170308, 317666, 102066, 300127,
    236817, 180962, 131844, 16701, 96849, 237128, 65443, 320670, 198708, 5413, 164593, 73621,
    241356, 243900, 109860, 195897, 115097, 4452, 50190, 230046, 16947, 5501, 4519, 4534, 108058,
    309098, 143417, 130999, 171174, 325042, 221227, 64225, 341150, 311470, 83652, 362168, 96953,
    3327, 131067, 137459, 67539, 189887, 312981, 259771, 132249, 166414, 229802, 309168, 309193,
    3526, 344087, 15799, 270610, 36755, 116528, 364961, 131228, 218462, 273568, 293529, 47104,
    62450, 273605, 123872, 278238, 30436, 319550, 364132, 181856, 310547, 368926, 390774, 378876,
    305183, 326543, 394449, 171555, 144844, 56608, 237310, 256152, 142461, 300828, 343778, 285557,
    408699, 341418, 248291, 396780, 344324, 182177, 234039, 253013, 359369, 19004, 247298, 341510,
    6052, 113932, 404180, 295701, 380369, 426055, 254553, 145695, 295844, 293128, 138092, 390832,
    202462, 214293, 88150, 301002, 346310, 358358, 166889, 75218, 371691, 394685, 316378, 390233,
    311525, 313657, 245396, 355041, 195947, 258809, 88590, 365936, 192037, 176389, 210102, 220935,
    401352, 291847, 183464, 363049, 263953, 255253, 21874, 88930, 336240, 413231, 328147, 188912,
    215326, 76428, 90186, 76464, 418973, 176514, 328836, 207611, 417495, 311948, 425490, 422445,
    51775, 423793, 66040, 399926, 410538]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -1, -3) (0, 1, 1)
  c33 = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [93908, 78799, 93972, 80, 37534, 100630, 10165, 78802, 112108, 10048, 199395, 34624, 42580,
    78819, 100796, 27293, 79217, 103125, 61585, 79890, 34927, 208675, 79535, 71068, 504, 478,
    373538, 103193, 199201, 61633, 150403, 79741, 646, 79604, 112311, 1229, 838, 293980, 300300,
    61612, 10692, 11000, 1585, 206227, 1779, 45298, 317041, 39665, 253902, 243149, 127056, 29529,
    282186, 136936, 95333, 150850, 28108, 53747, 150916, 28738, 3768, 12650, 29416, 294136, 68416,
    142920, 300368, 4031, 314999, 235011, 166846, 110133, 304433, 338135, 3098, 128933, 4180,
    188503, 105640, 321301, 218092, 153467, 175984, 65268, 261454, 267729, 32073, 147954, 247358,
    254143, 432502, 119352, 119472, 338615, 313784, 283536, 58754, 430312, 231687, 351278, 159993,
    178662, 207807]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -1, -5) (0, 1, 1)
  c34 = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [49215, 26591, 38769, 26635, 241176, 100630, 34624, 34661, 266411, 104343, 107883, 38884, 79535,
    69809, 114843, 478, 79604, 300300, 26907, 94346, 34546, 69897, 199456, 63271, 210951, 158275,
    361400, 211769, 69928, 11000, 268226, 150821, 66991, 222775, 178782, 113010, 250240, 97524,
    82959, 52987, 84385, 14417, 15270, 188503, 316568, 235555, 365482, 179394, 31660, 153467,
    117190, 58632, 183531, 224854, 228679, 366389, 343914]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -3, -7) (0, 1, 1)
  c35 = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49215, 34349, 37534, 38769, 93972, 78799, 199395, 100630, 10048, 80, 26635, 34624, 69809,
    48222, 79043, 114843, 478, 266411, 186665, 293980, 42580, 44611, 38884, 646, 94695, 150821,
    112108, 61612, 27359, 298968, 11000, 1523, 1779, 317043, 317529, 115678, 300300, 163714,
    211769, 12863, 286012, 34927, 268226, 300569, 72804, 178782, 233618, 360427, 4031, 180873,
    338135, 16750, 188503, 125940, 316568, 233935, 218092, 235555, 31660, 153467, 334357, 261454,
    254143, 432502, 313784, 283536, 183531, 58754, 228679, 159993, 366389]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -1, -7) (0, 1, 1)
  c36 = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [93908, 38769, 205415, 10165, 208, 26635, 42580, 115402, 112108, 26879, 94346, 61585, 107883,
    43788, 199516, 45298, 69896, 38884, 357213, 34927, 139343, 373538, 79535, 150403, 45988,
    69809, 504, 34661, 49268, 443, 478, 208185, 104312, 361400, 335504, 79604, 103193, 150850,
    95617, 1822, 79890, 34546, 1389, 45286, 95333, 63271, 112539, 112311, 29529, 211769, 166035,
    181448, 308867, 199456, 268226, 158371, 12302, 1473, 1585, 28337, 196101, 206237, 71005,
    48953, 123224, 267670, 95665, 49970, 127393, 80306, 136523, 28738, 375261, 29416, 270865,
    13537, 222775, 71156, 300368, 126980, 250240, 294208, 177266, 247991, 4031, 52987, 13110,
    84385, 105380, 110139, 301896, 131822, 304433, 152400, 3098, 128933, 188503, 112818, 46465,
    105640, 261687, 233935, 218092, 56007, 31660, 190486, 175849, 85810, 175984, 30367, 294693,
    431124, 367241, 335817, 393744, 310636, 383688, 176880, 231072, 385499, 318255, 338615, 58754,
    302058, 156222, 246276]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -3, -5) (0, 1, 1)
  c37 = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 267828, 93908, 43536, 157750, 26694, 48815, 157734, 9963, 45156, 93972, 48450, 9997, 10017,
    63100, 35169, 69688, 123075, 43854, 61585, 154, 69809, 157843, 125491, 10361, 66320, 94346,
    34927, 34944, 26879, 193331, 115402, 142052, 34661, 26936, 208, 94204, 42519, 443, 104176,
    42580, 161221, 49268, 69896, 160759, 139343, 109188, 504, 94930, 375985, 115656, 293806,
    357213, 94677, 150597, 955, 150491, 27208, 308886, 221078, 80306, 311573, 478, 79456, 253589,
    187422, 125567, 52777, 28179, 158143, 208769, 39066, 43832, 104081, 308867, 80511, 196126,
    95372, 129873, 210765, 361400, 150403, 287964, 28337, 147424, 211478, 248844, 335504, 43861,
    199516, 49442, 29260, 112539, 80400, 48620, 28729, 45298, 282318, 79440, 199456, 44001, 97305,
    72781, 1389, 46123, 45286, 95333, 70505, 150876, 61793, 222775, 310214, 49233, 79604, 52807,
    1585, 161509, 196101, 12321, 95141, 205838, 10959, 267670, 49970, 12088, 13578, 29529, 115959,
    12813, 52930, 185811, 2648, 188320, 104867, 56342, 152453, 312144, 35050, 150706, 38111,
    128726, 320586, 11490, 208766, 158291, 95665, 127393, 222179, 321274, 81637, 40582, 375261,
    250174, 348734, 136648, 126980, 193566, 29604, 220776, 201016, 71720, 177266, 3974, 52987,
    311129, 30908, 84385, 3032, 105380, 178129, 16558, 131823, 304433, 40858, 190125, 166035,
    18009, 4303, 310489, 161593, 200438, 15708, 116528, 312230, 112155, 12306, 70942, 107065,
    1304, 266635, 43693, 1455, 210951, 70569, 193466, 123224, 1693, 136523, 101259, 29352, 38167,
    81051, 199837, 13537, 253880, 97413, 54227, 180577, 96279, 300368, 72871, 247991, 2114,
    161882, 272780, 178846, 292895, 300429, 200272, 4076, 140660, 247189, 261928, 218261, 151657,
    190085, 218003, 149180, 301896, 53067, 65373, 211965, 126175, 319476, 128933, 273408, 374605,
    181448, 82668, 310464, 48648, 4426, 112818, 46465, 4481, 15462, 267081, 31433, 105640, 167506,
    113356, 118116, 126292, 73935, 83652, 201351, 67539, 151916, 301980, 235555, 159519, 270610,
    281063, 98219, 190486, 97033, 190529, 239906, 320723, 199967, 56204, 123936, 368926, 56608,
    258568, 310597, 341418, 56886, 63813, 335902, 86609, 376199, 19181, 404180, 320282, 383688,
    405847, 312399, 249981, 182876, 408587, 427287, 422193, 196894, 312470, 320924, 422638,
    301000, 231072, 154179, 321706, 385499, 301026, 318255, 312495, 311525, 119515, 411397, 58193,
    58212, 338615, 195951, 32796, 312499, 115294, 51387, 381219, 275285, 220935, 426645, 7935,
    22058, 323950, 306652, 366121, 215326, 90039, 411547, 162667, 257346, 363314, 41908, 8584,
    165295, 9082, 307393, 246187, 69194, 156222, 318714, 349758]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -3, -1) (0, 1, 1)
  c38 = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [111507, 69650, 100776, 112227, 10165, 285431, 69675, 42614, 53419, 103073, 63964, 286011,
    128538, 169439, 125533, 34587, 79741, 112108, 243497, 293466, 10692, 158253, 312113, 26924,
    220096, 70116, 79535, 94291, 27914, 63991, 103193, 63271, 94790, 369336, 54770, 379819, 96293,
    222604, 82959, 217795, 73621, 15564, 5603, 157880, 151071, 28390, 136615, 80454, 228322,
    286901, 80718, 211638, 206371, 163922, 400887, 359981, 303165, 53035, 167408, 179458, 299553,
    255750, 206638, 130999, 311470, 200531, 237168, 309193, 4891, 309049, 299596, 317729, 295249,
    32073, 259101, 341323, 118537, 234035, 408725, 145962, 245396, 258809, 332527, 245492, 179741,
    398929, 192507, 339198, 247772]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -5, -1) (0, 1, 1)
  c39 = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9981, 38769, 43564, 93933, 112227, 242096, 69650, 111507, 53442, 128538, 42614, 100679, 34546,
    63964, 38884, 69675, 287326, 169439, 53419, 26735, 259178, 208185, 224, 109362, 158253,
    147423, 129791, 42663, 48830, 220096, 38928, 70116, 107798, 129819, 104312, 82959, 217795,
    96891, 55352, 157880, 148643, 10687, 268208, 115790, 268226, 49899, 124580, 63271, 95617,
    28390, 28545, 54022, 378829, 124952, 228322, 286901, 270865, 148770, 62193, 177008, 341061,
    166332, 131622, 179458, 327366, 273115, 130999, 110208, 362168, 300667, 31546, 167554, 229802,
    405723, 293529, 319550, 312710, 221232, 253790, 234035, 6052, 255149, 88299, 245396, 258809,
    245492, 263953, 192507]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -7, -3) (0, 1, 1)
  c40 = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [111293, 38769, 43564, 93933, 69650, 10165, 242096, 111507, 150258, 34546, 63964, 38884, 128538,
    64014, 128503, 27785, 259178, 158253, 48830, 79058, 243497, 10687, 288045, 129819, 104312,
    64692, 150470, 224, 70116, 79535, 63271, 169586, 177008, 14748, 243643, 96891, 55352, 239546,
    38928, 148643, 268226, 368546, 49899, 28390, 61741, 163897, 80454, 54022, 124952, 80669,
    170701, 270865, 62193, 30816, 222606, 285694, 308944, 167408, 179458, 300127, 280141, 65443,
    73621, 140840, 130999, 341150, 110208, 362168, 408430, 300661, 31546, 233935, 259771, 229802,
    237168, 405723, 293529, 319550, 194381, 312710, 259101, 234039, 56866, 6052, 224033, 145962,
    6934, 88299, 245396, 355041, 428719, 258809, 315894, 245492, 263953, 411898]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -5, -3) (0, 1, 1)
  c41 = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [43564, 93933, 63135, 100776, 112227, 285431, 68239, 69675, 103073, 42614, 38884, 94311, 63964,
    128538, 287326, 317583, 169439, 53419, 125533, 26735, 34587, 259178, 10849, 312113, 157822,
    220096, 70116, 107798, 129791, 39943, 39855, 63271, 123251, 115712, 94790, 158062, 193513,
    54770, 62191, 96293, 222604, 217795, 233935, 10077, 157880, 115790, 12216, 49906, 124580,
    35972, 28390, 80454, 208245, 378829, 228322, 286901, 211638, 400887, 179458, 254951, 322603,
    341129, 255750, 164597, 200407, 273115, 54624, 200512, 200531, 31546, 4891, 240774, 405723,
    312710, 341323, 145962, 255149, 32368, 402230, 258809, 332527, 398929, 192507, 339198, 247772,
    215944]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -7, -1) (0, 1, 1)
  c42 = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [267828, 111293, 43536, 37534, 34349, 9987, 80, 93972, 63100, 285429, 123, 43852, 160723, 94212,
    52568, 301758, 78819, 199395, 34521, 48830, 189, 34446, 104078, 293751, 45214, 37619, 27254,
    129137, 34927, 66334, 293635, 94360, 27196, 61612, 487, 161796, 27293, 27316, 27783, 267994,
    69728, 101049, 42580, 48501, 128503, 136381, 114955, 233552, 239562, 249577, 169466, 103125,
    115488, 260150, 10692, 302492, 42719, 277847, 139971, 45818, 109477, 49369, 281606, 109313,
    52681, 147203, 217495, 139865, 10898, 188223, 11000, 187423, 37755, 27724, 187503, 300300,
    49673, 27989, 49473, 28285, 39349, 104506, 359958, 80235, 299082, 115919, 1779, 11101, 115804,
    217567, 177928, 180256, 299030, 242133, 199717, 260844, 161529, 199201, 42971, 252758, 293980,
    196031, 34987, 27451, 35155, 64081, 351559, 1118, 294039, 70835, 1229, 66785, 208729, 63627,
    68486, 1473, 96110, 95130, 112311, 268477, 61633, 221980, 158111, 71005, 838, 70887, 195829,
    45240, 136615, 64910, 140326, 196006, 11678, 61698, 42651, 70797, 28108, 300569, 107065,
    70505, 288045, 39657, 293942, 128631, 282186, 49602, 1693, 12088, 12115, 150707, 158397,
    136936, 158253, 39617, 150850, 158908, 39867, 199740, 28597, 71509, 1249, 151071, 188279,
    266705, 282392, 2506, 71955, 254497, 149167, 161553, 200358, 304293, 11523, 303952, 28738,
    112578, 255543, 180792, 304128, 243149, 45417, 12650, 12688, 116684, 12382, 321433, 116699,
    180607, 201006, 50455, 72906, 161441, 163115, 4031, 63362, 167285, 255742, 168521, 72047,
    267037, 12467, 322003, 13284, 244020, 96643, 180938, 65058, 83464, 72475, 131016, 84988,
    311653, 84020, 334357, 278238, 70704, 299117, 52900, 105301, 69407, 116609, 109660, 80669,
    29448, 294136, 299168, 193530, 68416, 142920, 379819, 139379, 81113, 375454, 35315, 158985,
    312947, 36221, 300368, 228088, 197592, 320471, 189287, 71657, 67135, 294201, 69462, 300400,
    177266, 158526, 2023, 360427, 243995, 285507, 2793, 186695, 236546, 35605, 303165, 2970,
    302598, 16406, 287793, 162071, 136693, 303637, 40678, 272841, 139052, 200319, 17796, 143092,
    12536, 272982, 95960, 212203, 308998, 273367, 15047, 294529, 159219, 235011, 36478, 102005,
    16607, 270145, 55759, 55761, 131844, 16730, 242382, 97889, 96891, 222941, 261629, 179496,
    229083, 4180, 65456, 236841, 131952, 46952, 50921, 117760, 4489, 50987, 197671, 187187,
    367301, 69046, 233777, 84972, 369582, 200547, 176189, 375463, 273511, 229783, 229828, 312926,
    46590, 85173, 98219, 96022, 110297, 175973, 310911, 361432, 343458, 85260, 294934, 35763,
    294656, 153507, 55408, 144371, 261826, 144406, 331703, 288247, 132654, 290028, 147252, 301870,
    39929, 179321, 28614, 267967, 160830, 158331, 63347, 13928, 54376, 82060, 233688, 199903,
    54433, 29008, 262306, 84435, 97684, 167408, 261595, 229876, 280811, 167429, 393645, 127103,
    236812, 31221, 31246, 131807, 226904, 83330, 127310, 311619, 123770, 74495, 304793, 255418,
    40961, 302645, 127651, 344125, 301931, 272913, 130891, 195897, 68719, 310240, 31266, 294828,
    43241, 149960, 209617, 190411, 125983, 72547, 181460, 321301, 250494, 164323, 168657, 105135,
    102212, 218079, 300661, 188531, 170480, 193816, 218092, 312981, 161008, 151978, 313015,
    304607, 309193, 3526, 309224, 36755, 186607, 116528, 15867, 181528, 362003, 31681, 325069,
    166432, 47087, 132618, 404897, 243588, 294303, 313161, 229479, 71905, 43123, 72287, 166842,
    85642, 362125, 300127, 82592, 190387, 55798, 4148, 65443, 236683, 65131, 4343, 66802]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [84786, 222276, 36503, 270210, 313091, 346769, 313109, 170439, 51010, 15526, 341150, 3360,
    55925, 309030, 162004, 35754, 206713, 369551, 262387, 416302, 30400, 236962, 118193, 317060,
    137743, 313178, 290946, 295166, 113650, 295231, 18308, 421304, 352093, 32073, 86053, 18366,
    132941, 268740, 190762, 273924, 282829, 147954, 315746, 18536, 431339, 248703, 177545, 86310,
    362503, 56608, 409641, 182065, 5717, 295404, 383574, 86437, 310575, 379489, 362622, 98682,
    98694, 313286, 251061, 18916, 213305, 56817, 234035, 381727, 359361, 365681, 305345, 56866,
    313296, 240460, 6052, 310951, 244660, 206914, 426622, 376199, 234086, 295649, 430099, 404180,
    213434, 417072, 402267, 19277, 194542, 295695, 404213, 313386, 32199, 67675, 316280, 230524,
    380045, 283108, 213564, 313411, 62567, 6492, 251291, 19530, 413161, 313430, 430562, 309548,
    431745, 267920, 248330, 241526, 6651, 431588, 148205, 320282, 124029, 326734, 331008, 133703,
    98778, 295980, 207041, 425799, 332095, 240014, 344774, 255146, 251583, 214293, 234315, 154018,
    402217, 302205, 301002, 365369, 371691, 119352, 99050, 313646, 404363, 289048, 404370, 197992,
    354082, 405965, 271178, 345000, 45637, 373843, 260207, 355041, 58212, 340689, 186098, 313712,
    267422, 390639, 119623, 114393, 385537, 289076, 313769, 313776, 210080, 407751, 88706, 395255,
    183396, 346983, 316417, 423252, 210134, 408989, 210169, 245557, 21858, 259882, 7900, 207404,
    172881, 306525, 321718, 336256, 89023, 415427, 58754, 356077, 126658, 296710, 58768, 418339,
    318387, 365264, 231687, 430275, 220956, 296800, 356150, 59056, 76120, 354232, 328443, 249918,
    432523, 404487, 173524, 314032, 89839, 301106, 391870, 225277, 349380, 411096, 397658, 90071,
    319808, 413276, 314083, 351278, 394816, 102724, 8414, 128228, 301125, 173701, 430732, 314101,
    59446, 47585, 90298, 159993, 102765, 297219, 299770, 264386, 342059, 314159, 192623, 314179,
    314207, 334096, 33519, 314208, 314224, 314246, 314261, 384704, 177214, 192968, 380891, 432459,
    156067, 90808, 430033, 314279, 328830, 336679, 320381, 184564, 90908, 195123, 160103, 388068,
    367187, 384050, 203873, 91052, 333100, 178662, 38679, 343802, 345615, 425205, 422445, 257615,
    225384, 291275, 423793, 204127, 91241, 193141, 207785, 204169, 429791, 234615, 216348, 148399,
    125075, 121804, 314432, 126758, 24765, 318906, 100121, 225761, 257785, 354366, 425362, 314457,
    92088, 77856, 77898, 342647, 141489, 77926, 363480, 315938, 290642, 253714, 299898, 314479,
    325434, 176616, 255489, 278822, 299916, 375160, 146472, 52072, 388806, 326581, 242678, 240267,
    246757, 60777, 69206, 314570, 78325, 404740, 149742, 336963, 336980, 337003, 314601, 335354,
    25510, 78407, 240313, 431650, 52205, 33928, 378626, 135155, 135195, 25614, 319048, 277355,
    135262, 356568, 314677, 409435, 316989, 265897, 289859, 363678, 165790, 308586, 93194, 122509,
    34132, 37402, 303588, 233262, 405250, 429073, 308648, 135723, 402537, 227676, 380988, 248174,
    93440, 298659, 374537, 406442, 226329]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44c0 : List Nat :=
  [260650, 34409, 34320, 26696, 56, 100630, 48222, 124447, 266343, 226449, 10048, 94156, 220080,
    52612, 208511, 103018, 196414, 10443, 64482, 79169, 100700, 27208, 34679, 78899, 193332,
    69958, 109188, 94097, 150258, 66940, 124451, 107169, 312787, 69364, 94120, 49238, 239546,
    298998, 129743, 34587, 52799, 125196, 147182, 280365, 314921, 266491, 115408, 43858, 196124,
    259568, 150492, 308860, 95447, 34735, 100976, 79731, 115678, 103193, 148663, 12177, 11550,
    310701, 42742, 27854, 53690, 53920, 94602, 300224, 95109, 320580, 147423, 95393, 95071, 10987,
    163714, 163738, 79922, 103503, 68530, 66991, 44752, 94790, 331610, 188156, 879, 79864, 46017,
    240979, 1089, 35994, 293888, 293935, 109469, 109388, 80168, 64106, 175755, 70661, 254344,
    199243, 115925, 97312, 95661, 63308, 54034, 266519, 70331, 112173, 284624, 199805, 64753,
    72778, 35904, 299324, 1407, 63680, 293878, 95417, 142807, 101644, 288049, 13523, 149150,
    81767, 80549, 1172, 28179, 53748, 36019, 128748, 85596, 46728, 14723, 54225, 72821, 178090,
    14748, 314976, 299392, 163922, 125248, 294243, 199859, 211721, 96558, 159140, 139422, 292477,
    270098, 322725, 128677, 73277, 137210, 301896, 128903, 40849, 65044, 72448, 252798, 65554,
    14518, 36728, 153446, 148706, 40540, 209420, 269892, 1304, 195359, 1455, 79654, 44780, 54022,
    150916, 107277, 382686, 1873, 147264, 223146, 142846, 268522, 286941, 127729, 151399, 250055,
    209471, 117400, 14839, 331657, 362084, 169677, 68440, 116295, 13025, 14906, 343390, 55656,
    66490, 14137, 109565, 125735, 175907, 14233, 239654, 270114, 123704, 16508, 110097, 96734,
    136787, 316132, 302337, 116884, 233753, 279371, 262363, 317683, 83446, 335602, 223014, 101463,
    287226, 105558, 117739, 179527, 304496, 125994, 295030, 127126, 83665, 45566, 161996, 411342,
    255853, 136876, 190452, 51073, 14595, 132343, 167261, 18068, 241408, 30316, 361633, 144323,
    118146, 294692, 65268, 309236, 330352, 294005, 49873, 294021, 1572, 1437, 123126, 205897,
    62124, 111397, 1914, 143032, 117383, 261506, 250622, 81832, 235528, 179383, 320650, 206444,
    36244, 127428, 268293, 211090, 261576, 166244, 101793, 151331, 46190, 65010, 29707, 73006,
    196528, 3032, 116735, 82285, 314995, 65030, 272660, 116000, 66511, 73060, 130230, 167390,
    130268, 126093, 304692, 310747, 300627, 111387, 291016, 229678, 290818, 180873, 130667,
    168610, 278107, 117657, 226639, 364427, 127621, 110153, 195431, 412961, 131931, 212040, 83532,
    16766, 107222, 170421, 180677, 137405, 180727, 250678, 46464, 30119, 118088, 181688, 370708,
    368311, 211119, 194271, 311637, 351651, 4792, 295053, 286848, 132140, 220416, 189893, 152640,
    267118, 259771, 304577, 327216, 17229, 62358, 31605, 144248, 46592, 294646, 325191, 273694,
    212649, 181566, 29164, 261795, 171037, 320687, 137558, 97062, 190663, 423099, 295190, 288423,
    190742, 171555, 343519, 258558, 341323, 295411, 213185, 256189, 18870, 315145, 341432, 315161,
    145114, 287514, 315203, 305405, 315253, 251216, 420626, 171733, 316258, 369709, 295718, 19542,
    110555, 351706, 315302, 382708, 138059, 309588, 369179, 288782, 133736, 421079, 332066,
    423038, 332109, 317146, 397601, 409895, 358358, 372851, 385097, 419762, 414216, 21349, 345076,
    369841, 425867, 263876, 58363, 333966, 315892, 21821, 207422, 334004, 119860, 383939, 296752,
    235611, 76145, 316789, 347287, 257295, 221781, 106549, 247698, 302816, 369952, 155498, 411117,
    418963, 109138, 155550, 238229, 276040, 108203, 316650, 316656, 419832, 310036, 387917,
    406529, 193066, 121227, 400283]
private theorem eq44c0 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 3, -1) (0, 1, 1)
  c44c0 = m44c0 := by decide +kernel
private noncomputable def c44c450 : List Nat :=
  [361879, 431889, 406270, 302839, 307930, 121856, 281970, 413335, 388754, 51973, 302876, 308029,
    330254, 92296, 228867, 78184, 336934, 392542, 175061, 375927, 391547, 122275, 258075, 47999,
    78340, 375208, 424551, 359079, 421876, 413402, 161185, 333478, 100330, 52409, 26010, 370563,
    126872, 298591, 141827, 227680, 333583]
private theorem eq44c450 : m44c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 3, -1) (0, 1,
  1) c44c450 = m44 := by decide +kernel
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 3, -1) (0, 1, 1)
  (c44c0 ++ c44c450) = m44 := (fastChain eq44c0 eq44c450)
private noncomputable def c45 : List Nat :=
  [26591, 26, 34306, 100609, 37538, 69638, 127250, 52559, 65, 64471, 69896, 27081, 208685, 148693,
    70478, 180161, 109173, 115368, 125484, 42544, 79326, 311439, 235397, 1724, 320048, 94047,
    53525, 258481, 109232, 1567, 111858, 853, 187214, 377860, 79697, 52877, 29848, 83572, 3349,
    162328, 131169, 309215, 186580, 101568, 94621, 123211, 163896, 44111, 49655, 104218, 1867,
    116068, 189660, 81749, 254909, 241220, 223257, 82257, 82316, 65495, 170394, 108042, 72577,
    137442, 270583, 143533, 331676, 315038, 47011, 152780, 69087, 281063, 96044, 17450, 305623,
    168980, 334141, 347704, 66127]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [43608, 107768, 100827, 161221, 69650, 44575, 69688, 123075, 157843, 111507, 157864, 49298,
    66375, 10165, 111544, 64471, 42844, 68252, 125490, 243497, 70073, 43594, 49287, 272001,
    208685, 129958, 39457, 70478, 310144, 53803, 1052, 258481, 161481, 115601, 29260, 158271,
    1193, 68398, 28290, 198469, 150511, 317091, 211491, 27110, 115543, 64562, 136445, 158232,
    34891, 123211, 39149, 315695, 73073, 125553, 161493, 35103, 1523, 46695, 64935, 29298, 129917,
    205878, 303843, 129847, 188412, 189970, 136956, 322519, 392639, 241220, 2800, 201049, 217956,
    286876, 36339, 130681, 102066, 123411, 309098, 151865, 187214, 317729, 61757, 260923, 46123,
    71070, 94621, 61789, 80414, 163897, 39665, 80966, 415803, 205907, 130375, 80773, 1940, 13780,
    270010, 199854, 316117, 321163, 2095, 55635, 116333, 13090, 304267, 109799, 130642, 222885,
    112726, 31188, 97770, 110133, 102085, 16674, 44260, 96849, 194181, 117697, 73693, 65495,
    365509, 72577, 159426, 3349, 315038, 83709, 177425, 152842, 62380, 69087, 281063, 15816,
    177505, 110374, 86107, 41455, 353920, 335225, 331916, 202162, 295941, 431313, 138084, 393491,
    187567, 346940, 332835, 337741, 384827, 23851, 204062, 347704, 385842, 285275, 412481, 374635]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [26591, 26, 34306, 100609, 69638, 161221, 52559, 65, 111544, 64471, 34700, 123075, 44575, 68252,
    208685, 79326, 70478, 115368, 42544, 27110, 49298, 258481, 109232, 235397, 53618, 853, 320048,
    27567, 139499, 241176, 129958, 35071, 35983, 52877, 53803, 188412, 199910, 279894, 309098,
    151846, 187214, 177425, 309215, 260923, 136445, 101568, 1523, 163896, 64913, 64935, 44111,
    205878, 104218, 1867, 189660, 114934, 81749, 266902, 1940, 310457, 280983, 158535, 241220,
    55635, 194069, 223257, 82316, 13160, 65495, 365509, 315038, 15744, 164713, 62380, 69087,
    281063, 335225, 393004, 326549, 328120, 291144, 347704, 204426]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [93908, 100609, 63084, 37538, 107768, 180161, 43608, 10359, 103073, 69650, 208, 100795, 10165,
    44587, 94047, 161221, 169402, 79081, 104080, 112108, 70073, 69896, 478, 66375, 42544, 63990,
    158271, 39457, 109173, 109232, 95333, 111858, 115543, 53525, 79778, 1567, 150876, 68398, 994,
    316025, 139499, 150309, 64562, 61757, 94621, 80414, 163897, 29298, 853, 70410, 81749, 205737,
    73073, 15034, 117625, 102066, 16674, 41076, 309098, 151846, 161493, 29260, 377860, 12237,
    10937, 34891, 61789, 44111, 28141, 129847, 46776, 81797, 13780, 2095, 55635, 46847, 201049,
    104911, 2880, 43115, 17778, 40191, 14345, 129189, 102085, 153227, 96791, 117697, 29025,
    143425, 273457, 270583, 294863, 143533, 331676, 83709, 131188, 249779, 36774, 83964, 132632,
    84049, 56160, 317729, 295203, 326539, 248670, 86485, 182200, 172373, 168980, 401462, 428468,
    421998, 316057, 315904, 384827, 384103, 334141, 257775, 134540, 319895, 319920, 298330]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [266317, 260654, 69650, 100630, 48222, 78799, 43608, 69688, 107768, 64527, 284593, 10048,
    142052, 268002, 161221, 94118, 125490, 123075, 536, 286012, 107008, 64482, 196414, 103018,
    157843, 193332, 293763, 111544, 78899, 100748, 139062, 69958, 10153, 150258, 312787, 79058,
    198428, 43594, 239546, 49287, 243497, 157864, 27110, 107169, 272298, 10792, 43858, 128488,
    161481, 115601, 53618, 300224, 208675, 39306, 64562, 35103, 235466, 314921, 68995, 100976,
    259568, 107139, 28009, 66932, 327118, 310144, 267950, 302467, 308860, 260923, 196124, 169542,
    115678, 70116, 28371, 310691, 317545, 70299, 42723, 1407, 147423, 205878, 28298, 64014,
    109469, 303843, 317043, 53676, 112173, 211491, 125553, 12139, 1490, 193501, 315695, 111528,
    198469, 266663, 163714, 103503, 46123, 266635, 1523, 123211, 206227, 44752, 158291, 284671,
    79811, 112185, 259362, 107908, 115748, 35912, 10937, 129951, 70569, 151006, 169586, 161330,
    150609, 288057, 61757, 35934, 254485, 158232, 34883, 199746, 46695, 158271, 163897, 39886,
    150916, 29298, 63214, 129917, 68398, 260208, 415803, 85596, 109632, 136657, 280991, 178090,
    13718, 321163, 104887, 281499, 211721, 73060, 316134, 44260, 237128, 143380, 65139, 72448,
    187214, 137442, 189893, 303200, 304981, 139536, 161493, 49873, 294021, 37885, 269892, 1304,
    94621, 61789, 53803, 63308, 1214, 111858, 64386, 104578, 39665, 80966, 68572, 229327, 5315,
    253902, 189970, 143018, 69009, 127056, 269986, 80773, 147370, 160883, 12863, 13780, 193691,
    2758, 167047, 316117, 55635, 116333, 161897, 13090, 217677, 217956, 143060, 13160, 243653,
    236414, 104939, 376124, 101858, 175907, 279894, 181291, 123638, 140358, 209201, 130260, 81615,
    304694, 294503, 109807, 217987, 46898, 299528, 164555, 83301, 102066, 258523, 316172, 419467,
    110153, 96849, 50175, 335606, 166295, 243907, 83545, 188503, 252798, 181473, 309098, 304847,
    149269, 152632, 83709, 294883, 85062, 177425, 309213, 162366, 36728, 270610, 41246, 123818,
    84006, 97052, 97074, 317729, 368546, 80603, 1193, 188384, 54022, 188412, 180498, 221096, 3768,
    322519, 142846, 30794, 81731, 193976, 62154, 2553, 1940, 310457, 258437, 14748, 235528,
    299392, 127428, 223576, 197278, 199854, 241220, 237078, 151155, 2896, 73006, 163628, 82316,
    269612, 304044, 304278, 158615, 142233, 286876, 331062, 14233, 280093, 322589, 139422, 149950,
    322724, 316692, 180647, 233717, 310751, 270114, 167124, 31178, 222885, 180873, 117557, 130681,
    152288, 97732, 97770, 304735, 110133, 102057, 317666, 107433, 406974, 16674, 123756, 236694,
    113177, 50844, 212040, 109012, 326641, 73692, 105558, 105008, 253928, 137376, 30069, 288215,
    110184, 4534, 143417, 130999, 159426, 294629, 304351, 96953, 286848, 316568, 3349, 212753,
    385187, 255853, 259771, 167552, 152842, 395576, 30312, 15816, 325744, 310285, 96044, 48658,
    325187, 278216, 273568, 293529, 153467, 179119, 98299, 261454, 267729, 31822, 305103, 273817,
    177505, 244444, 407653, 18337, 305183, 171555, 295362, 395058, 41455, 285557, 145078, 230318,
    201755, 145114, 319639, 331830, 230452, 243226, 247358, 425778, 251230, 420626, 365755,
    316258, 396827, 202036, 295701, 295844, 315302, 138059, 230581, 305673, 240543, 415261,
    295941, 133736, 421079, 332066, 32314, 138092, 332099, 87428, 428827, 364524, 172373, 316321,
    7052, 318217, 432502, 358358, 166889, 75331, 256796, 58193, 286736, 408142, 361930, 245487,
    176359, 58363, 210102, 283534, 283536, 401352, 255253, 119682, 332698, 334004, 413231, 235611,
    173486, 186202, 235066, 99329, 221781, 215331]
private theorem eq49c0 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 1, -3) (0, 1, 1)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [76430, 309980, 309991, 177762, 337741, 307036, 90256, 155550, 387900, 316964, 49049, 193066,
    411270, 204062, 307477, 336744, 121227, 197239, 410538, 421230, 307898, 232605, 77657, 307930,
    279979, 225793, 77883, 420207, 258969, 308029, 25040, 308064, 403117, 371048, 421876, 413718,
    317279, 279001, 316895, 316899, 165692, 370483, 217091, 412481, 377176, 374635, 277589,
    204978, 252656, 350219, 141827]
private theorem eq49c450 : m49c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 1, -3) (0, 1,
  1) c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 1, -3) (0, 1, 1)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [34409, 157772, 266343, 44573, 100700, 42844, 78993, 52612, 10165, 61585, 66375, 49298, 124447,
    34679, 78869, 79043, 217607, 150492, 136421, 44611, 148663, 150591, 34735, 94602, 199243,
    42742, 298968, 103193, 158114, 266491, 53920, 115408, 335497, 240708, 70663, 71068, 79654,
    39149, 266519, 236171, 13523, 301874, 294243, 147696, 64471, 68252, 115543, 80549, 46728,
    314990, 163922, 126093, 181355, 136787, 261956, 408616, 14595, 241408, 288264, 330352, 28059,
    40530, 64794, 209420, 61723, 95401, 95417, 44780, 128748, 94790, 123126, 369336, 286941,
    211670, 266923, 176856, 250622, 179383, 310180, 280435, 95735, 255525, 169677, 379863, 200373,
    123704, 96734, 112726, 159255, 233753, 195431, 83446, 16766, 107222, 368311, 351651, 4851,
    315030, 152693, 132343, 144248, 62380, 281063, 309056, 364961, 361633, 273694, 320687, 294692,
    65268, 389189, 110374, 258558, 145005, 223805, 425060, 315203, 310649, 331916, 390206, 188764,
    423038, 393491, 402559, 348581, 309804, 161081, 393106, 345076, 172747, 328252, 247698,
    316660, 207807, 134089, 138228, 257759, 121840, 121856, 216553, 228867, 373324, 52409, 282091]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [49215, 114812, 9963, 38769, 43580, 26635, 44573, 103047, 157772, 10219, 111507, 52703, 154,
    63084, 114841, 10206, 34624, 69707, 42844, 148663, 53922, 160759, 150470, 44611, 66375,
    129742, 243130, 53554, 236171, 64471, 142037, 68252, 79043, 27359, 298968, 78955, 112108,
    402510, 52807, 150821, 158275, 266495, 222179, 286175, 317529, 211769, 343926, 82399, 12520,
    171014, 242096, 49298, 294005, 28059, 70942, 136405, 95141, 95401, 95417, 158432, 71680,
    221368, 304060, 379863, 152164, 29865, 187778, 97747, 111639, 226674, 16750, 66585, 236280,
    14595, 259413, 31660, 75218, 172619, 172747, 393307, 51775, 270349, 279679, 290583, 232668,
    121840, 121980, 321908, 150212, 62969, 122636, 374515, 405640, 243116]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [49215, 114812, 26635, 266343, 157772, 114841, 111507, 49318, 52612, 78993, 10206, 78869, 44611,
    111819, 241176, 42844, 79043, 243130, 100700, 136421, 34679, 148663, 150591, 49298, 64471,
    331610, 68252, 112156, 178762, 402510, 240708, 70663, 266495, 168425, 236171, 298968, 103193,
    136405, 95661, 158275, 1330, 317529, 123126, 314990, 160838, 12520, 126093, 66476, 28059,
    129958, 53997, 95141, 64894, 95417, 222179, 250622, 179383, 186359, 220777, 71680, 39958,
    343926, 96544, 152164, 250415, 261115, 292467, 29865, 277883, 237097, 340982, 96734, 72315,
    262343, 261956, 152352, 147696, 82582, 343685, 74431, 137256, 83446, 226674, 222952, 73511,
    82631, 379432, 107222, 408616, 284892, 236280, 4851, 131121, 190421, 152693, 294876, 62380,
    259413, 31660, 179616, 65268, 75218, 393106, 412862, 183229, 345076, 172619, 172747, 328252,
    316660, 393307, 51775, 324424, 207807, 134089, 138228, 290583, 232668, 121840, 321908, 228867,
    185422, 373887, 319129, 431736, 52409, 122636, 388155, 331574, 279118, 290797, 282091]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [43580, 157772, 63084, 103047, 94132, 44573, 10219, 111507, 10206, 52703, 100700, 100796, 10165,
    61585, 66375, 112108, 303757, 142037, 69707, 160759, 79043, 49298, 136421, 70663, 150470,
    66905, 242096, 129742, 44611, 258405, 111835, 53920, 28214, 136405, 95141, 187049, 42742,
    100933, 298968, 229271, 400349, 243130, 29260, 71068, 286175, 79741, 301874, 115543, 103193,
    299069, 70942, 1563, 199243, 1585, 12005, 266491, 79839, 13499, 149062, 286926, 163922,
    201188, 50582, 130176, 5413, 14595, 171014, 402510, 123174, 35890, 1417, 95401, 222179,
    128748, 369336, 2358, 382681, 220788, 2492, 189723, 286941, 179383, 95735, 221370, 304060,
    379863, 152164, 277883, 177064, 261956, 137175, 233753, 152352, 105478, 367352, 282193,
    201258, 105579, 4517, 294876, 309056, 364961, 259419, 65268, 181856, 194385, 258558, 223805,
    300850, 341510, 206903, 429009, 195579, 390206, 318000, 402559, 274624, 393106, 172619,
    430312, 197084, 22711, 174128, 51775, 207807, 232668, 121840, 156743, 121856, 342695, 216553,
    321908, 228867, 150212, 227602, 383384, 319129, 62969, 52409, 282091]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [26591, 34306, 34409, 100630, 58, 48222, 78799, 34679, 111544, 139062, 123075, 161221, 43608,
    52612, 94156, 38815, 10048, 44575, 100700, 536, 241176, 64471, 78913, 66940, 208511, 311015,
    49298, 107169, 69688, 266343, 157843, 293773, 157864, 193332, 78899, 272001, 68252, 198428,
    45870, 27110, 43858, 208685, 298968, 161481, 48192, 111507, 312787, 314921, 310144, 112156,
    103193, 53618, 28290, 39457, 39599, 243497, 94602, 300224, 259568, 79731, 311060, 150492,
    115408, 148663, 357213, 150591, 115678, 334906, 70478, 211491, 125553, 100976, 46123, 42742,
    53666, 64106, 178762, 79922, 103503, 266491, 285696, 266519, 111528, 10987, 163714, 163738,
    258481, 70663, 12177, 147423, 158114, 53803, 63308, 109469, 331610, 109378, 240979, 35103,
    150773, 1523, 150916, 101644, 29298, 1330, 112173, 137442, 61757, 129958, 136445, 53997,
    95661, 1193, 53748, 54034, 205878, 136956, 130337, 187424, 211721, 14137, 286876, 279894,
    280093, 128677, 206609, 252798, 73790, 15541, 187214, 162366, 69087, 36728, 281063, 260923,
    72778, 294021, 97312, 158232, 123211, 293878, 64913, 44752, 64935, 54022, 68572, 288057,
    13523, 46728, 80773, 39691, 178090, 250055, 13718, 126063, 39958, 159031, 321163, 294243,
    199859, 194069, 35629, 66490, 13160, 125733, 36339, 261115, 139422, 67446, 46850, 239654,
    200373, 109807, 140381, 181355, 96734, 136787, 112726, 316134, 130681, 153167, 190042, 261956,
    82550, 164555, 65495, 107222, 126246, 288215, 125994, 408616, 309098, 351651, 189893, 255853,
    137516, 31605, 132343, 177425, 241408, 30312, 14650, 31822, 161493, 368546, 64788, 44746,
    209420, 1613, 1304, 1437, 1455, 196124, 94621, 70569, 151006, 169586, 95417, 39149, 1214,
    36019, 188412, 284672, 80966, 260208, 1873, 189970, 205907, 111397, 322519, 142846, 30794,
    69009, 127056, 209051, 1940, 280991, 250622, 235528, 179383, 314990, 320650, 220777, 280439,
    127428, 331657, 362084, 261161, 255525, 268293, 199854, 316117, 169677, 104887, 241220, 55635,
    40034, 14906, 151331, 46190, 53003, 62225, 73006, 82285, 217956, 304267, 373566, 101858,
    272660, 248913, 116000, 14233, 123638, 250415, 12520, 149950, 316692, 151585, 396478, 126093,
    233717, 310751, 300627, 270114, 123704, 31178, 131686, 222885, 117557, 31188, 140696, 97732,
    405410, 97770, 110133, 102057, 117657, 159255, 137210, 164282, 170421, 180677, 180727, 46464,
    31344, 118088, 365509, 181688, 415019, 46981, 159426, 284892, 411342, 316572, 132140, 280151,
    212753, 144159, 143515, 4851, 30210, 315038, 190421, 259771, 152693, 190452, 62356, 309215,
    152842, 62380, 178158, 15816, 325191, 271582, 102273, 181566, 153467, 149323, 303200, 84006,
    294692, 179115, 140990, 65268, 309236, 288264, 330352, 389189, 177505, 316749, 110374, 295203,
    190731, 407653, 250888, 288423, 190742, 86107, 262765, 287514, 335225, 315203, 251216, 420626,
    316258, 331916, 295701, 315302, 393106, 412862, 187247, 187567, 345076, 58363, 167880, 360252,
    172747, 364678, 430424, 58715, 328120, 334004, 264087, 235611, 231907, 328459, 332835, 173515,
    235066, 155299, 426203, 221781, 76430, 370990, 90715, 316660, 328767, 419832, 291144, 193066,
    102855, 204062, 197239, 385842, 134089, 149669, 232605, 138228, 307924, 290583, 257759,
    281970, 279973, 307962, 299834, 156949, 175061, 375927, 271938, 366643, 421876, 316895,
    316899, 185422, 370483, 100330, 52409, 337033, 329394, 370563, 126872, 374635, 331574, 350219,
    141827]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [52559, 65, 260650, 124447, 48165, 103018, 27208, 79169, 61585, 150258, 34587, 239546, 94120,
    49287, 46017, 196414, 320580, 150511, 69357, 11235, 235397, 199243, 109188, 104202, 49862,
    206227, 280365, 199585, 320048, 53690, 53920, 175755, 299324, 95109, 124930, 188156, 317529,
    142210, 302337, 278107, 105558, 18068, 10376, 64753, 52856, 1415, 101568, 52877, 115939,
    271391, 80168, 382686, 199805, 149150, 54225, 266902, 127729, 72821, 117400, 163922, 2800,
    55656, 166993, 3032, 82316, 400635, 66511, 103715, 29867, 167390, 73273, 29964, 143893,
    233753, 250678, 368311, 209266, 295053, 17229, 15744, 14595, 144248, 175825, 244165, 322248,
    18337, 133010, 315253, 21349, 425867, 365182, 347704, 259135, 204426, 370404, 47999, 161185]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [49215, 266317, 69650, 260654, 103018, 64527, 26635, 94118, 114841, 239546, 150258, 39306,
    10792, 79043, 267950, 39191, 46017, 43594, 11235, 317043, 107008, 128488, 79058, 150511,
    236171, 44611, 12139, 303843, 317529, 111819, 317001, 49864, 205862, 129917, 107139, 343928,
    161897, 280512, 259413, 320687, 34883, 266635, 62101, 150609, 111858, 282490, 193691, 116333,
    82316, 217677, 304044, 331062, 29865, 340982, 311637, 151865, 286848, 14579, 317729, 428696,
    316827, 51775, 324424, 347704, 421230, 232668, 259135, 373324, 217091, 188107, 431736, 204978,
    290797]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [266317, 52559, 63058, 48165, 100831, 94120, 26635, 43594, 114841, 317039, 124447, 150258,
    27306, 46017, 107022, 49238, 69357, 111819, 49287, 104202, 11235, 235397, 150511, 310168,
    53920, 317001, 95004, 199585, 317043, 317529, 42806, 10376, 49864, 12294, 70876, 150886,
    62101, 206227, 205862, 111858, 129917, 124930, 107139, 254672, 101320, 343928, 161897, 17778,
    103725, 167390, 302337, 280512, 69445, 52856, 1415, 34883, 80373, 115939, 79654, 271391,
    415803, 250174, 282426, 127729, 71626, 117400, 104859, 303147, 128834, 82316, 217677, 400900,
    73073, 29867, 14978, 397527, 278107, 233753, 67492, 250678, 368311, 362176, 15744, 144248,
    175825, 367240, 133010, 305183, 415818, 315253, 21349, 256900, 316827, 68059, 365182, 324424,
    347704, 134146, 259135, 217091, 431736, 204978]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [266317, 260654, 69650, 64527, 100831, 94118, 103018, 94097, 79043, 128488, 239546, 150258,
    61585, 68995, 107022, 34587, 267950, 10792, 317043, 46017, 44611, 64562, 34735, 150511,
    317091, 124447, 196414, 49287, 69357, 11235, 199243, 320580, 68398, 53690, 310168, 53920,
    43594, 10376, 49862, 299324, 266635, 206227, 150609, 39886, 107139, 161897, 85062, 34883,
    46695, 158271, 271391, 111858, 129917, 188156, 303843, 229327, 415803, 199805, 142210, 149150,
    127729, 282490, 117400, 193691, 163922, 116333, 2896, 217677, 103715, 167390, 168610, 233753,
    105558, 368311, 151865, 209266, 96953, 3349, 14595, 18068, 144248, 320687, 317729, 149467,
    18337, 305183, 425060, 315253, 202036, 218879, 316827, 347704, 421230, 217091]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [63084, 93908, 260654, 69650, 26696, 43608, 107768, 10048, 268012, 78871, 123075, 196414,
    104176, 103018, 61585, 64482, 100700, 43594, 10165, 49287, 150258, 128488, 66375, 69958,
    69896, 312787, 34941, 104080, 157864, 161221, 112108, 129743, 478, 298998, 27110, 243497,
    239546, 10794, 79169, 236135, 70073, 34587, 64562, 169489, 52799, 329, 125196, 373538, 95447,
    71068, 103193, 300224, 279598, 196124, 104493, 885, 259568, 217607, 150492, 53920, 68995,
    79778, 70663, 1407, 310701, 303843, 53690, 95071, 150403, 282356, 290011, 34801, 229271,
    94602, 94790, 115543, 100976, 1490, 95333, 34883, 44752, 45298, 317091, 302467, 27914, 28371,
    147423, 61630, 198469, 27854, 169532, 334904, 129847, 211491, 29260, 35912, 35994, 151006,
    79811, 80168, 70410, 240979, 80549, 199243, 10937, 158271, 163897, 299324, 40530, 80414,
    95393, 66991, 1214, 36033, 29298, 81767, 105359, 40849, 161493, 42723, 49873, 269894, 1089,
    61789, 293878, 63214, 129917, 68398, 128748, 107277, 143018, 46728, 14748, 261576, 158535,
    294243, 175907, 152199, 292477, 73073, 259184, 316132, 233753, 83301, 44260, 96849, 83446,
    101463, 149247, 309098, 304989, 139536, 37885, 95244, 161330, 115809, 63308, 40557, 111858,
    104578, 46152, 68572, 85596, 111397, 286941, 357356, 43017, 13780, 163922, 2758, 96398,
    169677, 55635, 281499, 237078, 201049, 13025, 46190, 2880, 73006, 196528, 66490, 304278,
    13263, 129333, 125735, 152164, 73062, 14233, 181295, 13319, 130051, 223655, 130268, 405704,
    44877, 31178, 322603, 290818, 261956, 301896, 102066, 16674, 335602, 212042, 56379, 73569,
    241356, 83545, 282193, 125931, 304496, 115127, 4517, 241377, 167506, 132160, 140934, 110256,
    319519, 361633, 310284, 153446, 294692, 65268, 84049, 330352, 317729, 31822, 64794, 1172,
    1296, 28179, 188384, 312864, 369336, 189970, 223146, 355291, 101698, 130375, 261506, 29529,
    280887, 223162, 52930, 209471, 13665, 81860, 299392, 362084, 197278, 199854, 350434, 101793,
    116333, 151155, 38312, 116735, 304044, 13234, 331062, 304692, 310751, 170737, 29915, 111387,
    270114, 217987, 96734, 130667, 180887, 83245, 365444, 317116, 304735, 137175, 107433, 127621,
    319476, 195431, 162265, 205968, 262109, 105558, 313086, 229518, 29025, 30069, 16919, 46465,
    132057, 4534, 304847, 294629, 286848, 3349, 66600, 3420, 255853, 83709, 132275, 294883,
    152811, 14595, 132343, 152842, 98199, 395576, 15816, 309056, 96044, 294920, 278216, 273694,
    132632, 206103, 267729, 18249, 305103, 177505, 250954, 326539, 248670, 171555, 258558, 285557,
    56735, 256181, 18870, 405808, 425060, 230452, 247358, 209829, 251230, 305426, 230581, 305673,
    145845, 402559, 87428, 317146, 309804, 172373, 311525, 390515, 346927, 321206, 370881, 306375,
    346940, 361930, 333966, 168980, 315892, 210102, 360252, 345196, 88884, 119682, 341838, 124195,
    296771, 316827, 173484, 215145, 22711, 186202, 353006, 99329, 426203, 168760, 337741, 302816,
    418973, 155550, 243277, 108203, 174128, 358771, 203675, 9208, 384827, 307422, 247789, 215971,
    204062, 121227, 307609, 410538, 207807, 232570, 134066, 77520, 307898, 307930, 342518, 121856,
    225793, 91927, 24984, 342673, 134540, 319895, 413335, 302876, 25040, 371048, 146526, 60793,
    160295, 374102, 204456, 47999, 66757, 78361, 317253, 285949, 409746, 92714, 246845, 432427,
    413403, 383384, 111176, 388127, 165692, 370483, 25781, 363693, 412481, 25915, 93127, 319129,
    337350, 246895, 327033, 52409, 282091, 228969, 226306]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [34409, 100609, 34320, 100630, 37538, 34679, 180161, 56, 10359, 42544, 48222, 208511, 69364,
    10443, 109173, 103073, 49268, 94097, 66940, 107169, 193332, 94047, 373915, 266351, 125491,
    147182, 79741, 43858, 94979, 115678, 199387, 115408, 335497, 94493, 148663, 266491, 853,
    254344, 11550, 289953, 175755, 136322, 320580, 150876, 123224, 39156, 994, 70331, 879, 163730,
    14723, 2516, 149150, 294005, 72778, 1567, 142807, 293888, 44780, 49998, 266519, 188156,
    330896, 116641, 199805, 13523, 117400, 209526, 96558, 17778, 14345, 16508, 128903, 179527,
    65554, 143425, 377860, 12237, 44683, 1417, 291518, 195359, 70722, 150916, 163714, 123126,
    149927, 1867, 205897, 382686, 130123, 143032, 54225, 46776, 127729, 72821, 250055, 12816,
    36244, 127428, 71782, 268293, 211090, 316117, 13023, 68440, 2095, 2896, 82285, 314995, 170182,
    322725, 130230, 126093, 304100, 300627, 291016, 15034, 180873, 102085, 226639, 153227, 317683,
    412961, 117697, 367352, 117739, 229716, 170421, 180677, 180727, 196217, 127128, 151865,
    161996, 411342, 152640, 4851, 304577, 190452, 131188, 212649, 83964, 309236, 295203, 311723,
    341323, 315203, 315253, 138059, 87285, 133736, 389473, 253329, 345076, 88680, 207422, 172958,
    195760, 317324, 347287, 297018, 401462, 421998, 424704, 411117, 238229, 316656, 384103,
    193066, 257775, 388754, 240224, 353480, 405369, 330254, 60756, 391547, 359079, 421876, 298309]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [266317, 34409, 43580, 37538, 100630, 303757, 44573, 10437, 310115, 69688, 94097, 69707, 94132,
    198428, 10153, 104325, 100748, 26879, 142052, 49268, 107008, 157843, 78899, 536, 272302,
    125491, 235466, 52703, 142037, 79058, 161481, 115601, 79741, 107139, 100933, 43858, 64014,
    311573, 266663, 115678, 284593, 310144, 280311, 94979, 158232, 35103, 284667, 34974, 994,
    259362, 111835, 139062, 39306, 260923, 254485, 28688, 28298, 317545, 220132, 143380, 400349,
    1567, 35934, 266635, 12005, 1193, 123224, 39886, 64386, 193691, 247991, 161897, 104939,
    322589, 109807, 177064, 97052, 111544, 125553, 123174, 35890, 49899, 1585, 46123, 1417,
    193501, 129951, 169586, 158291, 163714, 2358, 39665, 80966, 29388, 211620, 54225, 286926,
    80773, 310457, 310180, 304223, 270010, 82919, 322228, 241220, 211721, 209527, 16444, 143060,
    376124, 158615, 139422, 81615, 233725, 294505, 180873, 97770, 163457, 153227, 237128, 243907,
    367352, 206009, 253928, 288215, 130999, 105640, 137459, 177425, 309213, 270610, 63773, 325187,
    15941, 153467, 303200, 281702, 177476, 309236, 55433, 194385, 305183, 182177, 415261, 244963,
    133721, 133736, 224132, 323246, 274624, 6922, 318217, 256796, 58193, 338615, 176359, 58363,
    283536, 207422, 413231, 155370, 307477, 289706, 421230, 121840, 156743, 279979, 216553,
    420207, 258969, 308029, 227602, 421876, 316895, 217091, 377176, 26010, 279104]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [34409, 100630, 34679, 56, 139062, 69688, 44573, 48222, 49298, 94097, 208511, 69364, 66932,
    193332, 103073, 125490, 536, 107169, 107008, 78899, 373915, 34735, 35103, 43858, 310144,
    161481, 115601, 142052, 39306, 79731, 157843, 111544, 115408, 314921, 335497, 320580, 205878,
    107139, 148663, 1523, 266491, 70331, 53666, 115678, 112173, 79864, 64106, 53618, 103503,
    158232, 266635, 123211, 79654, 284667, 28290, 315695, 259362, 879, 14723, 252798, 294005,
    260923, 72778, 35934, 209420, 46123, 11438, 44780, 39886, 266519, 123126, 288057, 13523,
    149150, 117400, 314990, 161897, 211721, 239654, 109799, 16508, 136787, 137210, 147696, 113177,
    109012, 177425, 288264, 16084, 125553, 49899, 254485, 254344, 94621, 61723, 169586, 80603,
    150609, 54022, 49655, 188156, 163714, 80966, 199805, 69023, 54225, 80773, 1940, 310457,
    211670, 151399, 250055, 235528, 304223, 280439, 36244, 127428, 223576, 268293, 316117, 241220,
    82285, 217956, 143060, 304267, 254520, 158615, 286876, 103715, 322725, 130230, 126093, 81615,
    304100, 233725, 294505, 300627, 291016, 229678, 180873, 168610, 117557, 143893, 97770, 102085,
    128903, 262363, 419467, 110153, 237128, 412961, 16766, 117739, 170421, 180677, 253928, 180727,
    288215, 365509, 151865, 187214, 351651, 161996, 316568, 132140, 189893, 36728, 325191, 181566,
    171037, 303200, 177476, 309236, 110374, 295190, 407653, 305183, 343778, 145005, 431904,
    251086, 145114, 315203, 315253, 138059, 309588, 295941, 133736, 393491, 415364, 274624,
    318217, 187567, 338615, 345076, 58363, 207422, 390052, 426134, 235611, 347287, 257295, 221781,
    247698, 411117, 316656, 193066, 307477, 197239, 317434, 279979, 420207, 308029, 360256,
    175061, 375927, 165606, 359079, 421876, 239073, 217091, 377176, 26010, 374635, 141827]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [43580, 34320, 37538, 56, 44573, 180161, 69707, 10219, 504, 64508, 10359, 42544, 293728, 272129,
    94097, 69364, 26879, 107008, 94291, 100748, 49268, 125491, 111544, 199516, 310145, 109173,
    27934, 94047, 142037, 311410, 95538, 79741, 52703, 266663, 94979, 284593, 216, 52769, 94493,
    280311, 377860, 150876, 28290, 877, 79604, 39306, 400349, 158205, 1567, 1585, 1653, 39886,
    49998, 994, 11550, 289957, 188156, 243539, 107139, 14723, 66905, 125553, 10676, 294005, 35050,
    44683, 70817, 293888, 28688, 284667, 127393, 34974, 266519, 70331, 29416, 254520, 244211,
    208267, 81563, 109807, 226674, 143380, 35890, 104535, 49899, 254485, 1417, 320580, 1513,
    80603, 53747, 123224, 49655, 37888, 220132, 149927, 2366, 80966, 292460, 1927, 54225, 286926,
    211638, 310457, 12816, 163095, 310180, 127428, 270010, 81991, 71782, 13023, 247991, 211721,
    170182, 143060, 104939, 81615, 304100, 233725, 300627, 14345, 16508, 180873, 261992, 244253,
    102085, 153227, 317683, 194183, 367352, 65554, 196217, 130999, 151865, 206702, 209342, 56096,
    63773, 147838, 309236, 14642, 30420, 305183, 182053, 341323, 138059, 319741, 323246, 256796,
    338615, 390337, 345076, 390052, 260243, 430312, 257257, 195760, 347287, 297018, 306972,
    155370, 47552, 384103, 193181, 421230, 121840, 156743, 342695, 353480, 375927, 60847, 157370,
    301580, 333598]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [267824, 48124, 157734, 9997, 48815, 63090, 123, 284593, 42614, 100776, 34521, 66905, 189,
    124447, 69720, 125533, 208, 125491, 267994, 26936, 94291, 10153, 52703, 35169, 78913, 78891,
    94047, 38822, 34741, 103073, 26879, 34927, 66320, 10450, 94118, 42580, 111312, 34587, 112108,
    107836, 111560, 298996, 157832, 109188, 48512, 293792, 308867, 27934, 68995, 258428, 79456,
    49438, 293839, 400349, 330334, 293466, 129758, 281592, 27724, 79604, 281557, 308862, 205611,
    64572, 1585, 269892, 158205, 35890, 11674, 1417, 28337, 70817, 95244, 70505, 112539, 266571,
    45272, 150876, 79741, 335504, 236159, 268088, 317564, 317583, 266663, 235466, 139990, 294017,
    45282, 109445, 253613, 109419, 79890, 369016, 158026, 80122, 80268, 303843, 161493, 28110,
    136615, 66991, 1653, 299023, 267670, 286075, 1513, 180324, 1704, 49970, 1807, 12088, 176845,
    129847, 150706, 279573, 270036, 71068, 28179, 208245, 11101, 124933, 45988, 70887, 35017,
    128726, 140016, 188384, 95665, 37981, 48841, 94790, 34883, 115809, 80400, 1214, 63214, 193458,
    123224, 150609, 1455, 28390, 49721, 46259, 127022, 46152, 236431, 29416, 29448, 54770, 193530,
    299187, 29504, 52930, 28839, 67135, 188320, 294303, 2114, 400887, 199903, 222048, 66453,
    250157, 54904, 317615, 286211, 169793, 152199, 160849, 49706, 101948, 108989, 96643, 82495,
    127503, 193513, 380096, 242844, 229327, 304128, 38167, 220788, 294136, 64137, 54798, 1927,
    222739, 236478, 180577, 379819, 143050, 211638, 377566, 280887, 28610, 226570, 2616, 71613,
    193566, 158478, 29582, 37948, 71674, 223184, 72906, 163922, 151099, 177266, 116275, 28922,
    95753, 107340, 82017, 201049, 317594, 2896, 300429, 54433, 166273, 5350, 287793, 360444,
    201682, 272808, 163165, 142949, 304267, 243778, 129333, 267039, 130476, 13319, 222264, 159155,
    272510, 16452, 16466, 109799, 220553, 229913, 190125, 84665, 293277, 244324, 40959, 222272,
    230046, 117800, 15449, 294617, 200438, 261655, 167516, 167207, 38416, 168640, 17134, 140888,
    151916, 270583, 190418, 190230, 15708, 18040, 56119, 15968, 190529, 239906, 208227, 222037,
    266705, 304166, 253880, 136648, 205737, 116202, 52975, 13665, 179337, 346717, 2648, 13816,
    187099, 178122, 189232, 329645, 13110, 166332, 304243, 242173, 4076, 240995, 13160, 29008,
    66511, 66528, 163412, 12536, 200358, 304293, 72184, 81594, 50610, 317657, 304694, 233717,
    217721, 268587, 179087, 179458, 218229, 223351, 170250, 162121, 322603, 261928, 188453,
    117644, 83199, 53048, 16558, 312739, 143256, 95986, 149180, 53067, 73388, 226920, 73408, 3071,
    55788, 317683, 97889, 55827, 123770, 127478, 18009, 162226, 363931, 241310, 116977, 41033,
    109871, 14478, 377896, 381019, 317701, 30045, 218038, 30069, 61957, 46465, 16951, 301948,
    295028, 200449, 31431, 140855, 194215, 126292, 206671, 82679, 189879, 36619, 85022, 301989,
    139128, 30275, 312918, 5603, 319505, 30316, 56096, 116528, 15867, 175979, 17295, 303290,
    312226, 187528, 36787, 294955, 137551, 309236, 239931, 206808, 317731, 223146, 81228, 116230,
    67380, 294203, 151450, 163390, 12977, 159093, 198572, 293253, 128801, 164114, 244211, 290169,
    404895, 258508, 127835, 140374, 304396, 176092, 160963, 16527, 127103, 129189, 84538, 82557,
    212284, 317108, 137224, 152382, 50736, 131944, 124737, 112806, 255750, 144006, 41068, 4359,
    151750, 197649, 229552, 339895, 206026, 200495, 4519, 196217, 127128, 149247, 316930, 14535,
    200531, 147802, 17207, 304897, 50227, 369549, 271660, 164397, 62472, 288247, 230025]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [14650, 212109, 304963, 48673, 303952, 80674, 239757, 229306, 241238, 117625, 241274, 344125,
    317807, 170439, 267073, 55871, 301952, 102203, 31564, 338276, 18062, 241021, 123818, 84049,
    30420, 304981, 317855, 317864, 137722, 85941, 396701, 144627, 354644, 194385, 368926, 32073,
    282841, 144781, 190863, 430605, 315746, 381239, 56519, 212983, 139618, 432535, 182053, 341323,
    139201, 317903, 5717, 327553, 133196, 426539, 320257, 145059, 251061, 145180, 221603, 310924,
    369418, 421044, 313296, 213343, 247875, 244660, 115205, 416825, 320830, 247356, 244721,
    254030, 376225, 410091, 295619, 430099, 188668, 251216, 311280, 309460, 394465, 365747,
    397854, 145412, 317952, 209876, 218872, 335950, 67675, 19366, 234158, 213564, 87040, 32213,
    287826, 317994, 270674, 312346, 313430, 133656, 318026, 254562, 295980, 352354, 318047,
    416870, 145962, 146012, 425799, 146033, 312369, 202577, 319741, 251403, 251415, 245148,
    187705, 426072, 51266, 119016, 110636, 32633, 98932, 98957, 427287, 407122, 318112, 162479,
    20820, 296355, 390893, 300981, 391476, 412094, 341710, 396961, 172375, 344919, 301000, 119235,
    253206, 318217, 432544, 301034, 318255, 227343, 428697, 311527, 393106, 178456, 231228,
    296531, 348406, 388513, 165003, 119603, 7480, 197321, 410862, 88530, 47442, 88552, 119621,
    345076, 322116, 231312, 306391, 318335, 301086, 425867, 188830, 318336, 346930, 402298, 37119,
    259452, 88747, 248434, 345168, 346995, 338741, 367771, 359401, 428371, 345209, 418100, 313804,
    21697, 384950, 306489, 333970, 378090, 114401, 404407, 318383, 172960, 231641, 323936, 325101,
    224928, 345305, 224949, 418343, 386440, 398929, 22134, 173091, 419646, 318387, 203149, 336310,
    192253, 430312, 203201, 343890, 192342, 99214, 59056, 192507, 225159, 328420, 377700, 405352,
    318474, 399051, 128167, 360820, 430488, 283812, 398055, 347352, 318499, 238048, 339198,
    397143, 306979, 248107, 178600, 332946, 241621, 281222, 430728, 353028, 340245, 173787,
    432485, 359827, 388645, 410336, 427170, 340733, 242619, 246024, 382231, 59678, 353185, 203476,
    414007, 289431, 370061, 333001, 238479, 399189, 155980, 155987, 424772, 286484, 419687,
    198082, 430759, 174132, 307248, 426685, 9082, 169040, 9103, 360101, 9234, 367181, 430033,
    23716, 264740, 257533, 91052, 312559, 384984, 38675, 51777, 260475, 106641, 165438, 318793,
    401594, 178901, 297560, 337313, 24065, 349758, 121498, 301241, 380077, 318841, 225686, 77520,
    174734, 236269, 77584, 356436, 51826, 216398, 330648, 187990, 350698, 257775, 318906, 375118,
    134251, 185080, 302421, 156743, 156756, 276878, 121856, 281968, 302432, 160232, 252280,
    421366, 252293, 426241, 53300, 24984, 141489, 77946, 342695, 129620, 384314, 413938, 374091,
    413335, 124875, 382402, 221886, 432571, 216661, 314479, 134677, 141544, 25054, 25056, 414647,
    241851, 225962, 241864, 134726, 319918, 399426, 259023, 257939, 318965, 388817, 252395,
    358972, 69312, 292087, 141590, 395662, 281330, 301395, 253869, 301439, 326297, 42381, 248535,
    269470, 318976, 66757, 254449, 249396, 33928, 385978, 315516, 78465, 378668, 302122, 42421,
    298286, 383384, 319046, 308412, 319059, 373326, 234816, 298352, 406381, 329326, 135412,
    360281, 321661, 301550, 363693, 169370, 395924, 298469, 301580, 319129, 418632, 406402,
    319157, 356811, 111200, 303560, 417374, 217163, 319180, 176797, 277575, 319225, 135764,
    406617, 319258, 303631, 426356, 333598]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65c0 : List Nat :=
  [9974, 56, 93908, 63135, 34366, 166779, 34320, 160684, 48450, 37538, 69650, 260650, 44727,
    48831, 26696, 285431, 109173, 205414, 157822, 208464, 34705, 242103, 79010, 157848, 79151,
    272235, 154, 243497, 157880, 107840, 169439, 104176, 26773, 199405, 79154, 286011, 94448,
    27254, 161317, 104080, 293639, 49268, 45214, 37677, 112126, 199366, 34801, 52681, 272158,
    310145, 79505, 615, 94979, 37862, 163054, 124482, 53662, 27890, 136245, 293984, 45818, 270733,
    160773, 104623, 80454, 10165, 142109, 95308, 10692, 320151, 150309, 70136, 103374, 249569,
    80306, 34987, 27854, 180161, 53612, 37885, 158141, 48620, 290011, 351559, 63991, 35948, 80439,
    199778, 12050, 127414, 319321, 255575, 38879, 169474, 42719, 300569, 112335, 211515, 222572,
    49407, 311060, 189501, 46017, 107257, 52922, 66383, 136322, 70797, 1407, 95130, 294047, 39617,
    303124, 188156, 150798, 1265, 28657, 150902, 70722, 222178, 68398, 94668, 243712, 294096,
    239833, 180914, 12237, 95333, 49906, 321878, 147223, 63682, 12019, 140326, 199210, 125679,
    149927, 130279, 107295, 285716, 340040, 201016, 304236, 104911, 223598, 217799, 381623, 29707,
    117432, 303165, 29748, 116735, 235537, 400635, 206537, 124664, 303189, 136600, 116832, 16624,
    185965, 97937, 30119, 200422, 206134, 327347, 35042, 49580, 61696, 46124, 320580, 46695,
    112544, 163897, 293888, 11438, 64389, 248844, 138747, 130098, 248871, 292460, 97391, 355295,
    48324, 40669, 36134, 197568, 12816, 13768, 223563, 54859, 54124, 206436, 223223, 206457,
    209095, 36262, 317641, 321162, 322227, 198235, 82056, 82959, 151175, 81369, 189165, 290139,
    2943, 14088, 109544, 240965, 159140, 261294, 50153, 81549, 130498, 164475, 159191, 50650,
    220516, 294326, 181371, 170308, 319461, 217864, 83284, 111932, 50888, 65192, 137374, 72577,
    16983, 260278, 117031, 108058, 143425, 151805, 41123, 194226, 198377, 53147, 170461, 108439,
    295043, 67539, 170476, 151891, 190220, 152727, 190452, 131155, 164713, 85234, 29164, 31755,
    212442, 97095, 209701, 30436, 137595, 70815, 124922, 79654, 130306, 217748, 143018, 189679,
    247106, 310879, 71231, 1992, 319433, 312181, 261344, 277938, 294474, 101828, 50081, 170182,
    247694, 136705, 13284, 50582, 149023, 14254, 81563, 164255, 304100, 153115, 127849, 164512,
    218281, 316134, 302342, 127281, 46920, 303257, 72360, 389550, 302626, 83301, 348684, 211971,
    242382, 294342, 128939, 55815, 83481, 108425, 378434, 130847, 259401, 117739, 55116, 65554,
    14506, 244088, 197493, 55155, 137427, 321301, 118116, 311184, 195332, 144126, 140866, 38061,
    267088, 153329, 282583, 98125, 294883, 4891, 209342, 319532, 147838, 35763, 83964, 294710,
    41259, 226703, 206818, 164770, 273703, 149996, 295249, 41421, 218650, 258543, 392853, 392622,
    18617, 133159, 86598, 381736, 405845, 20093, 354848, 254762, 362734, 53206, 176193, 374778,
    20710, 303379, 412894, 385518, 7445, 306373, 326477, 183333, 32927, 196928, 231366, 419318,
    7757, 260568, 385140, 347107, 356106, 336278, 22127, 214789, 401460, 120460, 391870, 299740,
    430911, 243014, 428598, 90137, 416957, 184216, 120971, 423333, 354271, 23526, 360996, 210344,
    334537, 314224, 417473, 369239, 381140, 302080, 60233, 166694, 219545, 47737, 384174, 216103,
    300192, 42110, 379684, 381272, 126758, 232663, 301323, 156835, 156891, 402198, 388789, 246703,
    299940, 240560, 204407, 162840, 64305, 252467, 298243, 135155, 385336, 366776, 319968, 395506,
    165759, 301528, 320031, 93135, 165795, 303573, 234872, 401891, 383328, 239311, 242798, 100431,
    233369, 205092]
private theorem eq65c0 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -1, 3) (0, 1, 1)
  c65c0 = m65c0 := by decide +kernel
private noncomputable def c65c450 : List Nat := [149867]
private theorem eq65c450 : m65c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -1, 3) (0, 1,
  1) c65c450 = m65 := by decide +kernel
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -1, 3) (0, 1, 1)
  (c65c0 ++ c65c450) = m65 := (fastChain eq65c0 eq65c450)
private noncomputable def c66 : List Nat :=
  [7, 93897, 103005, 9964, 63084, 37534, 43565, 93933, 266328, 127250, 329, 10013, 107768, 312158,
    80168, 129, 69364, 27013, 69998, 94097, 258395, 44587, 125538, 150970, 228049, 107140, 100795,
    42544, 100747, 103179, 79919, 189217, 321373, 53442, 150946, 95355, 293878, 310701, 333730,
    35337, 353856, 255632, 44298, 326368, 101499, 187549, 196414, 27315, 69958, 196013, 282184,
    168449, 125787, 208822, 115834, 49962, 36033, 266606, 351025, 269980, 255543, 45326, 169631,
    169677, 302598, 189351, 16509, 116866, 180900, 284774, 210785, 303375, 148256, 172205, 7837,
    89091, 231618, 374343, 9395, 303445, 297610]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [100618, 93933, 63084, 53382, 43580, 93972, 43854, 115390, 94326, 107768, 123075, 329, 69998,
    272129, 126938, 64508, 108740, 115402, 142037, 443, 312158, 49233, 69896, 112155, 48945,
    150381, 79535, 45837, 39855, 166792, 52777, 39306, 10522, 210951, 221078, 291473, 235665,
    308886, 103193, 39108, 53747, 160802, 266606, 45298, 108291, 49873, 12302, 101087, 111858,
    150403, 39066, 43832, 163721, 2561, 103632, 169933, 248261, 105585, 159478, 83798, 105761,
    85372, 48231, 1389, 49606, 10959, 49962, 127393, 115712, 71044, 39025, 80246, 375261, 294161,
    286901, 80718, 282625, 280458, 81416, 140616, 217708, 151383, 126086, 235492, 189351, 170786,
    167441, 255422, 181448, 4424, 309098, 66589, 3282, 15564, 73912, 229781, 62356, 240496, 98199,
    83987, 98310, 378940, 148256, 312399, 345160, 172728, 192107, 382074, 22190, 328626, 320362,
    23394, 356308, 241784, 384040, 189009, 417495, 99756, 91269, 232346, 321825, 297840, 225791,
    337003, 141654]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 93897, 103005, 9964, 63084, 37534, 266328, 127250, 329, 10013, 198423, 107768, 93972, 443,
    312158, 69364, 129743, 94097, 48945, 44587, 100795, 42544, 115507, 150381, 103179, 103193,
    45298, 189217, 353856, 187549, 27315, 35994, 293878, 53747, 36033, 310701, 150403, 43832,
    115656, 35337, 69958, 12302, 64794, 1389, 35234, 115834, 266606, 39025, 255543, 333730,
    300368, 302598, 248263, 16508, 180900, 284774, 41152, 55931, 152686, 229781, 62356, 85029,
    326368, 378940, 148256, 32607, 172205, 21664, 7837, 417495, 99756, 303445, 297482]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 103005, 9964, 93933, 10067, 115390, 64527, 93972, 266328, 10013, 63117, 49233, 447, 80168,
    69998, 112155, 900, 53442, 293782, 125538, 48945, 258395, 291473, 44587, 115488, 94930,
    308886, 39306, 150970, 311573, 166792, 107140, 42544, 235665, 103179, 95355, 198159, 53747,
    160802, 45298, 353856, 109525, 321373, 150946, 39855, 210951, 272173, 303702, 49962, 127393,
    49585, 28729, 27953, 28423, 39025, 260983, 39066, 333730, 239616, 35337, 82539, 294658,
    129718, 196013, 12302, 1610, 35234, 62110, 39539, 48916, 115712, 71044, 266606, 163721,
    200043, 147329, 208860, 320457, 286926, 45326, 282625, 320650, 2717, 2748, 169631, 2250,
    151206, 82193, 226802, 302598, 81416, 44221, 189351, 248261, 220532, 180900, 284774, 170786,
    255418, 15389, 164298, 309098, 325045, 73912, 159480, 15678, 83798, 15893, 209358, 290847,
    83987, 98310, 200655, 261887, 242540, 223955, 172205, 219151, 269115, 379085, 88497, 321788,
    172728, 7837, 89091, 231628, 374343, 429829, 328626, 23404, 356308, 384040, 189009, 207640,
    91269, 321825]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 93908, 45156, 63135, 157750, 93972, 48450, 34366, 43580, 107008, 94311, 157822, 10219,
    69675, 285431, 43854, 112227, 260654, 154, 100700, 108740, 115402, 123075, 286011, 34446,
    64527, 142037, 34661, 169439, 303759, 104176, 126938, 293639, 42519, 124451, 27010, 241,
    37677, 49233, 94326, 443, 220096, 272129, 157880, 27112, 139343, 348, 150381, 282318, 107139,
    61585, 69896, 308886, 150491, 53419, 253589, 10692, 52777, 100917, 312144, 166792, 138725,
    147424, 39066, 49268, 287964, 39306, 115437, 229271, 104623, 311573, 10017, 27208, 115565,
    70116, 63991, 28371, 12321, 160812, 303868, 157923, 100748, 301772, 100900, 210951, 95393,
    284667, 189521, 208769, 10987, 312113, 199431, 10898, 107065, 39855, 28214, 1407, 196126,
    1314, 79811, 39025, 210765, 80306, 150403, 280903, 199456, 115748, 64794, 79713, 11057, 48620,
    115712, 71044, 221078, 28298, 45298, 169474, 260923, 12306, 29260, 97305, 1172, 49906, 321878,
    1304, 266635, 63682, 124922, 10959, 12050, 127393, 127414, 235134, 53710, 248844, 81051,
    211659, 340040, 250191, 320608, 201016, 103632, 294474, 217795, 208938, 299567, 147749,
    322022, 197671, 200422, 15564, 112155, 12302, 28080, 320586, 49606, 123211, 158111, 70569,
    11438, 80454, 40557, 128748, 115842, 286901, 80718, 127067, 13578, 357341, 103591, 304206,
    310879, 126980, 222604, 68587, 320650, 29604, 71720, 104867, 206457, 209095, 325031, 82959,
    81369, 304010, 84385, 117441, 180828, 235492, 250421, 83200, 127621, 56342, 189842, 83481,
    97923, 111932, 181448, 4303, 161593, 4504, 248046, 73935, 153329, 143580, 50240, 240496,
    395576, 374459, 186607, 153522, 123174, 42723, 1389, 95333, 123533, 268477, 70599, 80603,
    1693, 69221, 136523, 111397, 46736, 193956, 54189, 228322, 294161, 54227, 320457, 180436,
    36195, 300368, 282625, 54124, 280458, 261345, 209490, 166268, 290139, 178846, 117432, 272786,
    128830, 50081, 3032, 127821, 310885, 170761, 105380, 170779, 217987, 247189, 153131, 143271,
    304751, 167441, 244253, 301896, 131823, 97853, 42817, 211965, 131872, 105478, 128933, 229083,
    198619, 212040, 56373, 367361, 127651, 239883, 65546, 159360, 56404, 110184, 200470, 113291,
    200507, 137427, 118116, 73912, 85728, 304847, 177940, 67521, 3327, 67539, 159478, 291698,
    159519, 4891, 209342, 66860, 113445, 240774, 17418, 186434, 320723, 299596, 30400, 31792,
    38501, 381551, 305149, 295249, 123936, 218650, 357898, 320757, 341418, 313238, 253030, 244687,
    254060, 320282, 405847, 250067, 274890, 419412, 196894, 352593, 228595, 57899, 348393, 231028,
    362920, 312495, 231204, 345031, 345050, 189212, 306373, 312499, 115294, 380603, 346499, 51387,
    332527, 154442, 172728, 393164, 21828, 426645, 179741, 306521, 400478, 22058, 207506, 167923,
    173612, 411096, 242251, 247772, 184141, 257385, 364868, 307141, 192730, 373064, 219467,
    423333, 59746, 384040, 347590, 168107, 342320, 321116, 269325, 307393, 430868, 318714, 215944,
    364920, 384145, 165462, 312602, 264930]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [166779, 37538, 63084, 329, 160684, 199405, 136224, 161317, 69650, 196414, 27254, 272235,
    104080, 10165, 242103, 27890, 27914, 80439, 115656, 243497, 53612, 320151, 199210, 270733,
    46083, 79535, 49407, 142109, 46124, 147223, 163897, 208766, 39617, 49962, 266606, 45973,
    149927, 369336, 2561, 303165, 41123, 200615, 49250, 103193, 95130, 294039, 95372, 300569,
    150902, 64389, 94668, 222572, 188156, 885, 27854, 319321, 43832, 285716, 292460, 40669,
    261506, 49741, 163974, 187068, 1992, 177341, 266990, 82140, 277938, 220516, 143905, 163457,
    116508, 125891, 244088, 115127, 159403, 53147, 98199, 319532, 65682, 209701, 206134, 149996,
    106071, 218943, 182481, 254120, 362734, 176193, 219170, 309804, 358479, 348207, 336278, 59424,
    297132, 321825]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [26642, 9963, 63084, 43564, 329, 93933, 136224, 69728, 196414, 63964, 26694, 69958, 69809,
    94346, 104081, 10849, 125567, 10077, 128488, 158062, 39569, 26735, 49442, 158291, 49359,
    94930, 361400, 53612, 107798, 79535, 115790, 95372, 109994, 49962, 222179, 129791, 885, 49407,
    269964, 357356, 244090, 218366, 160759, 12216, 124580, 196101, 95141, 150902, 208766, 158143,
    158416, 187049, 116641, 38146, 250174, 378829, 189659, 62191, 39691, 158545, 359710, 152232,
    83080, 72287, 254951, 190085, 113137, 163461, 50919, 82668, 310489, 4534, 200512, 38446,
    140465, 229781, 270610, 31759, 56185, 181951, 106071, 422283, 32368, 249981, 176193, 408587,
    312470, 256796, 321802, 21546, 358479, 306498, 88953, 409034, 90039]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [9963, 37538, 63084, 329, 129742, 199405, 107768, 196414, 10165, 69958, 26694, 69728, 205670,
    136224, 94346, 104081, 27890, 115656, 26735, 125567, 43832, 128488, 150597, 243497, 27914,
    53612, 79535, 95372, 299086, 158143, 885, 369336, 357356, 108846, 303165, 31361, 244090,
    130999, 160759, 103193, 300569, 161330, 163897, 208766, 111858, 28729, 11278, 364359, 250174,
    189659, 199837, 62191, 39691, 49741, 158545, 277938, 359710, 14914, 152232, 83080, 220516,
    218261, 113137, 163457, 127469, 17948, 310489, 53121, 115127, 72612, 321301, 38446, 47032,
    237168, 209701, 206134, 321461, 259101, 341510, 106071, 32368, 176193, 408587, 219170, 312470,
    309804, 427300, 256796, 88953, 90039, 120749, 321571, 204178]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [166779, 9963, 37538, 63084, 129742, 160684, 199405, 161323, 10077, 69728, 27254, 63954, 303702,
    272235, 26735, 80439, 242103, 94346, 10849, 39569, 26694, 27243, 320151, 291502, 27890,
    158062, 128488, 45878, 49359, 94930, 27443, 53612, 270733, 46083, 150902, 199210, 258389,
    281578, 49407, 104081, 79535, 69442, 95372, 208766, 49962, 266606, 129791, 361400, 261161,
    303165, 348524, 41123, 200615, 101087, 187049, 64389, 319321, 40669, 258458, 12900, 72957,
    359710, 220516, 190085, 163457, 125891, 244088, 115127, 4534, 159403, 105640, 139512, 159447,
    85720, 209643, 38446, 15685, 65682, 209701, 206134, 149996, 106071, 182481, 422283, 254120,
    32368, 176193, 275010, 291127, 59424, 321825, 384174]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75c0 : List Nat :=
  [43536, 93908, 34320, 63084, 37538, 43580, 93972, 69650, 136224, 107768, 45214, 142037, 123075,
    108740, 285431, 34446, 64508, 107008, 26773, 115402, 199405, 329, 10219, 100700, 42519, 478,
    243497, 104080, 286011, 272129, 196414, 443, 66375, 104176, 280289, 49268, 69896, 10165,
    49250, 272235, 272158, 150381, 94979, 43832, 11448, 308886, 100917, 115656, 150403, 290011,
    70410, 27404, 249569, 294005, 115748, 95130, 150850, 180161, 229271, 280311, 40530, 48620,
    289957, 10692, 320151, 79535, 27914, 103193, 70073, 64794, 37885, 10937, 112335, 49998, 11550,
    27854, 37718, 248844, 150597, 169474, 179061, 138725, 39306, 10898, 80246, 885, 115543,
    115565, 42719, 301772, 368546, 79713, 53747, 28688, 80454, 39617, 95538, 169532, 150798,
    107065, 158397, 95333, 294039, 49606, 300569, 71005, 1693, 11278, 45298, 208267, 68486, 49873,
    70797, 95393, 79811, 39025, 94668, 35155, 321397, 164166, 130009, 294096, 126086, 164638,
    29260, 123174, 1389, 163897, 128748, 188156, 369336, 375261, 46776, 321433, 310176, 81860,
    201016, 103632, 72031, 136693, 400635, 236452, 152164, 239833, 161567, 14298, 235492, 96779,
    83200, 170308, 303276, 143271, 233753, 83301, 17948, 4156, 65106, 299553, 255422, 194226,
    309216, 98199, 395576, 309056, 181528, 304953, 288338, 85372, 237218, 153522, 28080, 199740,
    127393, 129917, 68398, 138747, 136523, 143018, 292460, 189679, 197568, 357356, 13621, 300321,
    280113, 82959, 158545, 233688, 303165, 162071, 143060, 136493, 272660, 200319, 14254, 367313,
    277963, 73145, 304100, 72218, 170761, 248263, 116832, 220516, 217987, 256091, 127072, 83161,
    362125, 15140, 137175, 356840, 301896, 131825, 211965, 300127, 319476, 55798, 351917, 117689,
    212042, 56373, 272913, 282193, 30119, 304496, 84844, 159360, 30141, 15462, 309098, 143425,
    85707, 73935, 294637, 177940, 67521, 195332, 45566, 364433, 55925, 169290, 132160, 85029,
    152811, 4891, 209342, 301846, 240496, 186607, 98219, 144353, 227968, 209701, 206103, 31791,
    95525, 111858, 255543, 193956, 286933, 261506, 49741, 300368, 13768, 1992, 54859, 163115,
    321285, 312181, 304236, 13042, 277938, 290139, 243601, 304010, 255667, 50153, 116427, 164475,
    14978, 152232, 247189, 159217, 46920, 131770, 131785, 72360, 304735, 360490, 97853, 304433,
    153227, 5370, 127621, 127343, 83545, 66812, 229518, 195889, 294803, 125912, 125931, 16919,
    16943, 241360, 55155, 137427, 321301, 311637, 149269, 311198, 108439, 167217, 153329, 66600,
    3420, 255853, 152727, 229781, 62356, 206702, 294883, 96983, 310262, 36673, 50240, 113412,
    374459, 31759, 294692, 212088, 206134, 144601, 181888, 295249, 218650, 247291, 305345, 372635,
    86596, 379896, 254738, 393399, 320282, 405845, 148256, 20093, 62590, 362734, 87832, 176193,
    153736, 376421, 419412, 338378, 405876, 368472, 88025, 309804, 288980, 231028, 344952, 119428,
    271176, 45663, 195947, 417435, 21361, 306375, 210124, 245557, 319789, 207516, 257255, 302058,
    321219, 99411, 242243, 90098, 114510, 155429, 367863, 247772, 257346, 314224, 384827, 417495,
    381457, 184564, 321116, 301193, 430868, 349645, 186565, 307477, 204129, 60412, 319843, 321337,
    321571, 297626, 421230, 286540, 232577, 300192, 297840, 423551, 42106, 126758, 301267, 302409,
    91841, 301283, 406674, 257785, 276983, 368128, 42164, 428873, 373687, 394065, 299916, 382477,
    235912, 169117, 160275, 376980, 249422, 260011, 432427, 324813, 287418, 279001, 432441,
    351476, 320138, 414657, 308554, 314726, 93135, 62969, 319192, 377206, 61239, 411780, 426994,
    242798, 228969, 253764]
private theorem eq75c0 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -1, 1) (0, 1, 1)
  c75c0 = m75c0 := by decide +kernel
private noncomputable def c75c450 : List Nat := [205092,34211]
private theorem eq75c450 : m75c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -1, 1) (0, 1,
  1) c75c450 = m75 := by decide +kernel
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -1, 1) (0, 1, 1)
  (c75c0 ++ c75c450) = m75 := (fastChain eq75c0 eq75c450)
private noncomputable def c76 : List Nat :=
  [93897, 166779, 34366, 111293, 56, 48450, 160684, 103018, 37534, 44727, 129743, 199366, 43594,
    266328, 205414, 34705, 79151, 48895, 69364, 42544, 109173, 242103, 100795, 260650, 94602,
    157822, 94097, 34801, 27254, 147203, 27783, 236135, 48945, 198423, 239546, 150258, 10359,
    115507, 217495, 53690, 69958, 199456, 36033, 127414, 1002, 37755, 150309, 63991, 158141,
    104623, 34987, 27456, 112155, 70136, 310691, 338001, 294342, 187549, 45818, 95308, 28502,
    12237, 1407, 35994, 161529, 79752, 149927, 130279, 107295, 285716, 116609, 240965, 206537,
    302342, 128939, 73627, 35763, 29164, 137595, 26924, 46124, 49906, 321878, 299082, 140326,
    293888, 64389, 108291, 351559, 147252, 268494, 117364, 85596, 333730, 355295, 12816, 293654,
    322227, 198235, 217799, 196528, 270763, 109544, 235537, 159140, 272855, 17796, 164255, 269685,
    340974, 294326, 303257, 65424, 108425, 300485, 50921, 159323, 164610, 130847, 67539, 429401,
    151891, 158807, 131154, 85234, 83964, 41259, 217912, 149996, 378940, 389593, 263122, 305673,
    219011, 254762, 293330, 252052, 382074, 296752, 326961, 428598, 107673, 99756, 302080, 342599,
    406322, 246703, 299940, 301528, 165795, 125409, 122765]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 111293, 48450, 43854, 293639, 43594, 69728, 26924, 49233, 129742, 161796, 312787, 301758,
    239546, 199366, 241, 100748, 27783, 139343, 94204, 100933, 282318, 53690, 205670, 10017,
    112155, 39066, 348, 128488, 303759, 160759, 37755, 52777, 312144, 1002, 150491, 107139, 69958,
    157880, 107840, 79440, 63991, 260836, 97305, 147424, 28298, 301781, 311573, 193690, 28214,
    158253, 1314, 221078, 115842, 27010, 27316, 199456, 260923, 71509, 321878, 193501, 151071,
    12321, 11490, 10959, 48945, 104623, 29298, 310691, 53710, 228322, 286901, 211659, 108846,
    217795, 84385, 302342, 102066, 73621, 113445, 416302, 299069, 1172, 70704, 28371, 70835,
    61789, 161529, 104604, 40557, 286926, 126980, 304672, 282625, 221145, 2726, 71720, 280458,
    82900, 115008, 64993, 360462, 359710, 196528, 117441, 127821, 310885, 153115, 127849, 217982,
    170779, 167408, 218261, 163457, 131823, 128933, 367361, 130847, 278002, 253930, 130999,
    118116, 53147, 15564, 73912, 304847, 67539, 235555, 237168, 105761, 15816, 164401, 98299,
    41259, 30400, 305086, 177505, 56608, 258543, 118537, 341418, 56925, 397909, 254060, 427593,
    382975, 309625, 312399, 323246, 380428, 390897, 374859, 312495, 345000, 256796, 189212,
    312499, 58682, 400478, 88953, 245889, 107673, 428135, 432475, 423793, 384145, 312602, 204178,
    264930]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [111293, 56, 37534, 80, 103018, 69707, 43854, 94212, 37619, 293639, 44727, 312787, 43594,
    266320, 129743, 161796, 94097, 109173, 301758, 10225, 150258, 42544, 161221, 100748, 10359,
    128503, 94602, 239546, 139844, 78947, 27316, 37862, 233552, 147203, 151071, 27783, 115507,
    11000, 160773, 69958, 157864, 34801, 37755, 52777, 236135, 217495, 79752, 260150, 150309,
    260836, 1407, 28298, 994, 27989, 112155, 79440, 199456, 158253, 104623, 29298, 53690, 37888,
    100933, 79673, 128488, 70136, 39886, 52900, 73062, 73159, 102066, 61612, 199717, 71509,
    161416, 28371, 35994, 147423, 161529, 10959, 158141, 104604, 36033, 310691, 63627, 39066,
    310163, 64081, 351559, 149927, 105301, 116609, 112578, 85596, 14723, 355291, 139377, 353863,
    54259, 177341, 280404, 82900, 84385, 240965, 235537, 12467, 81472, 128933, 304847, 45818,
    293942, 196006, 1249, 80549, 193501, 61789, 293888, 63308, 40557, 28581, 28285, 49655, 147424,
    147252, 179383, 293654, 304672, 2726, 54378, 198233, 196528, 140358, 229500, 81615, 131585,
    262306, 310747, 167408, 72287, 131807, 163457, 304793, 164610, 253930, 4452, 65554, 241377,
    151865, 300661, 30210, 85062, 40387, 255954, 15816, 31689, 35763, 31822, 252951, 56608,
    258543, 118537, 56925, 253837, 305673, 312399, 323246, 87428, 390897, 374859, 345000, 256796,
    380583, 345160, 431830, 390052, 364076, 89839, 428135, 297353, 321830, 204178, 134066, 148399,
    77573, 124848, 257935, 157043, 345918, 78502, 308534, 52381, 308586, 353610, 240929, 298687,
    122765]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [34366, 166779, 48450, 56, 160684, 63135, 43854, 205414, 49233, 34705, 27010, 199366, 94326,
    157822, 260654, 242103, 94448, 79151, 139343, 27254, 293639, 10522, 52681, 1407, 169439,
    37862, 303759, 142109, 52777, 45837, 160773, 48945, 103374, 236135, 158141, 127414, 154,
    157880, 107840, 270733, 112155, 312158, 199456, 104623, 80439, 39066, 348, 235665, 39104,
    39855, 147424, 221078, 28298, 49407, 294342, 109173, 1172, 49906, 12050, 301781, 211515,
    52606, 259241, 108291, 211659, 81472, 294326, 105761, 95308, 53612, 150309, 63991, 12302,
    46124, 11438, 40557, 115842, 189521, 150491, 149927, 130279, 107295, 286901, 180436, 304202,
    68587, 221145, 261345, 217799, 84385, 235537, 81615, 302342, 50888, 367361, 118116, 53147,
    67539, 35763, 29164, 98299, 137595, 35050, 12137, 1265, 321878, 320580, 150902, 70599, 140326,
    293888, 10959, 227854, 222178, 71044, 64389, 125679, 285716, 85596, 147329, 248871, 80718,
    310879, 12816, 282625, 54124, 177341, 280458, 321162, 302600, 117441, 109544, 13215, 159140,
    371556, 236626, 153115, 189351, 127849, 217982, 303257, 181371, 167441, 302626, 128933,
    108425, 50921, 130847, 4424, 65554, 16983, 200422, 66589, 15564, 73912, 3327, 38061, 190220,
    320111, 319532, 85234, 41259, 38501, 252951, 149996, 352103, 171495, 258543, 106071, 312399,
    374778, 219170, 179649, 312495, 293330, 154389, 312499, 252140, 179741, 382074, 336278, 22127,
    299740, 428598, 59424, 107673, 302080, 342599, 354155, 232744, 280058, 342804, 291183, 146695,
    324799, 126857, 319082, 428388, 301528, 165795, 321964, 391125]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80c0 : List Nat :=
  [100618, 53382, 63135, 166779, 34366, 48458, 160684, 93933, 93972, 37538, 69650, 26696, 43854,
    260654, 205414, 94311, 242103, 157822, 129676, 10067, 108740, 154, 64527, 169439, 272129,
    27243, 104176, 123052, 126938, 199405, 272235, 157880, 447, 68247, 142037, 27254, 208464,
    94326, 161317, 34705, 293782, 44586, 69896, 107840, 49233, 37677, 199366, 94448, 79151, 95130,
    308886, 49606, 166792, 293168, 80439, 291473, 104623, 319321, 253589, 52777, 293869, 293984,
    108291, 26773, 37862, 1407, 266635, 303702, 49962, 28298, 80306, 311573, 39066, 94925, 94930,
    301772, 39108, 112335, 266531, 289953, 293639, 95308, 53612, 115488, 39306, 112155, 169474,
    103374, 160773, 150798, 79713, 294047, 147223, 300569, 210951, 48945, 127414, 199210, 221078,
    52922, 46083, 39855, 39025, 235134, 45298, 11207, 27854, 248844, 311060, 142109, 27890, 615,
    63991, 42723, 1172, 46124, 321878, 1610, 101087, 48620, 160812, 39563, 12050, 187049, 115842,
    222572, 49407, 235665, 270733, 320151, 299069, 12302, 37885, 198159, 150902, 70599, 63313,
    127393, 115712, 71044, 68398, 147329, 200270, 61696, 1265, 150946, 49906, 124922, 11438, 1693,
    222178, 266606, 28433, 280342, 127067, 194008, 211659, 340040, 1992, 206457, 36262, 180030,
    217799, 101409, 321363, 303165, 50081, 294096, 217708, 170761, 248261, 250421, 35718, 97937,
    322022, 200422, 15564, 45566, 190220, 288114, 315049, 49580, 1389, 320580, 63682, 293888,
    10959, 64389, 163721, 136523, 312868, 294273, 44117, 200774, 248871, 2461, 294161, 40669,
    320457, 282625, 320650, 223223, 201016, 321162, 82060, 294474, 223598, 226802, 117432, 167090,
    169933, 130009, 71982, 50126, 50582, 81549, 239833, 304100, 235492, 153115, 217982, 50650,
    220516, 82537, 170786, 180914, 211965, 116508, 299553, 55815, 83481, 111932, 50888, 147749,
    85682, 4424, 117031, 4667, 194226, 118116, 53147, 15581, 108439, 167217, 144126, 3327, 67539,
    170476, 159478, 273511, 190452, 4891, 85234, 83987, 200615, 206134, 199749, 46695, 285716,
    147266, 46736, 193956, 54189, 208860, 228322, 286901, 13537, 96264, 2561, 304202, 71231,
    29604, 54124, 12900, 280458, 63346, 312181, 82959, 82140, 277938, 2250, 81369, 290139, 151206,
    35590, 302600, 292371, 142248, 140616, 151383, 126086, 127821, 310885, 262333, 189351, 247189,
    153131, 302342, 102035, 72360, 181371, 167441, 40213, 42817, 258466, 5368, 348684, 211971,
    125891, 50793, 72475, 300131, 108425, 255422, 50921, 181448, 116944, 367361, 15250, 278002,
    383533, 55116, 147498, 105585, 164298, 244088, 143392, 229577, 66589, 117833, 321301, 73912,
    311184, 195328, 3412, 282583, 236924, 152727, 206702, 98145, 83798, 110287, 240496, 319532,
    105761, 227968, 132593, 132621, 179115, 41259, 98310, 212442, 97095, 209701, 85372, 319360,
    38501, 221513, 381551, 149996, 414058, 250925, 118348, 221232, 258543, 235748, 352296, 106071,
    251149, 19296, 258638, 242524, 230524, 145659, 202185, 191238, 218943, 405845, 254120, 254762,
    362734, 176193, 374778, 153850, 327865, 379085, 309804, 349215, 338451, 191804, 432580,
    417154, 312495, 293330, 385518, 88497, 306373, 380603, 321788, 172728, 380259, 358479, 419318,
    192107, 306521, 382074, 356106, 336278, 22127, 207516, 22190, 400733, 348495, 406186, 167923,
    76313, 76327, 299740, 311397, 128253, 257346, 22974, 297132, 184141, 257385, 328626, 320362,
    336498, 23394, 356308, 354263, 23526, 243281, 384040, 189009, 342320, 314224, 369239, 417495,
    207640, 215944, 326182, 91269, 174444, 321825, 384174, 382369, 24593, 421491, 246482]
private theorem eq80c0 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -3, 3) (0, 1, 1)
  c80c0 = m80c0 := by decide +kernel
private noncomputable def c80c450 : List Nat :=
  [300192, 91729, 257785, 225791, 301323, 402198, 337003, 308235, 141654, 126857, 239029, 287418,
    319968, 383322]
private theorem eq80c450 : m80c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -3, 3) (0, 1,
  1) c80c450 = m80 := by decide +kernel
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-4, -3, 3) (0, 1, 1)
  (c80c0 ++ c80c450) = m80 := (fastChain eq80c0 eq80c450)
private noncomputable def c81 : List Nat :=
  [9974, 34320, 285431, 49268, 106964, 115390, 109173, 69675, 48831, 69998, 157848, 48231, 45837,
    53442, 10017, 180161, 27315, 266368, 124482, 199778, 107140, 63712, 351559, 10165, 125538,
    79505, 272173, 290011, 94468, 79010, 79356, 272158, 70797, 95374, 53747, 260983, 258395,
    348596, 391, 104080, 10692, 103179, 115458, 157917, 12321, 49585, 27953, 160706, 292460,
    400635, 153329, 70136, 12216, 97305, 158141, 71037, 142777, 188156, 107257, 149927, 353856,
    206436, 12957, 54366, 109525, 44221, 124664, 294326, 67208, 30119, 168626, 267088, 151891,
    320121, 163054, 95329, 35234, 39539, 163897, 70722, 79654, 80454, 39617, 260889, 28729, 12258,
    28423, 357210, 211515, 138747, 200043, 355295, 45326, 35337, 13768, 223563, 2748, 319433,
    38256, 61898, 381623, 2943, 322313, 101828, 261390, 235537, 116747, 151583, 302613, 218281,
    303257, 284774, 217864, 16983, 260278, 137427, 139512, 322217, 209342, 309056, 290847, 236948,
    294658, 97052, 16076, 62490, 218650, 320492, 201800, 320502, 114180, 260321, 172205, 219151,
    269115, 326477, 7837, 172881, 231628, 374343, 336289, 392311, 161684, 429829, 351308, 393211,
    342187, 215717, 297626, 100175, 302460, 156891, 252467, 204688, 135155, 258153, 25707, 395506,
    334164, 320017, 93135]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [48103, 12, 93908, 26593, 107008, 45156, 9963, 157750, 69675, 69998, 285431, 112227, 61585,
    42877, 43580, 34661, 391, 303759, 107065, 39569, 220096, 63954, 49268, 139343, 287964, 115458,
    40557, 79811, 150491, 115390, 104081, 129791, 303868, 107044, 84385, 44221, 10017, 199456,
    97305, 196101, 12321, 196126, 95372, 11057, 95393, 208766, 80454, 147424, 210765, 200043,
    170779, 340965, 217987, 83200, 226904, 304751, 348524, 177940, 103824, 313238, 320502, 182481,
    32368, 89992, 393211, 379742, 155785, 90660, 203738, 221809, 364920]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [93908, 107008, 49268, 220096, 115390, 34320, 285431, 109173, 64508, 69675, 115402, 43580,
    69998, 45837, 124482, 123075, 104080, 139343, 272158, 290011, 303759, 79505, 147424, 189521,
    27914, 103193, 10522, 107065, 210765, 79010, 287964, 70797, 53747, 158141, 39617, 128748,
    94668, 45973, 150403, 43832, 217864, 139512, 150381, 10692, 97305, 28080, 95393, 188156,
    303860, 150491, 115656, 107257, 149927, 180436, 223563, 103632, 209095, 101828, 83200, 294342,
    143425, 168626, 10017, 199456, 163054, 95333, 12321, 70835, 80454, 12258, 211515, 292460,
    80718, 13621, 163974, 54366, 235537, 124664, 217987, 294326, 226904, 301907, 127651, 16983,
    55155, 137427, 198748, 177940, 149269, 255826, 153329, 166397, 36673, 320111, 209342, 309056,
    240774, 132443, 252951, 218650, 341418, 253030, 254060, 182481, 20093, 269115, 228595, 231028,
    312499, 280562, 172881, 231628, 393211, 379742, 90660, 47737, 297626, 232577, 407350, 126758,
    156891, 169119, 204688, 135155, 33976, 370483, 93135]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [48103, 93908, 26593, 45156, 94132, 69675, 34661, 64508, 69998, 48831, 220096, 45837, 125510,
    27315, 266368, 34728, 53442, 43580, 106964, 112227, 61585, 79505, 93953, 115402, 348596,
    63712, 115390, 391, 303759, 139343, 103179, 115458, 12216, 357210, 150491, 10017, 79010,
    272006, 163054, 12321, 95374, 71037, 129791, 210765, 303860, 292460, 116747, 199456, 97305,
    28080, 95333, 70835, 61724, 158141, 272173, 147424, 12258, 107044, 107257, 160706, 272686,
    38256, 54366, 61898, 268169, 266990, 2943, 151220, 44221, 235537, 124664, 125242, 277963,
    161959, 112727, 217864, 402658, 348524, 260278, 267088, 153329, 320111, 206732, 30334, 290847,
    17418, 236948, 413748, 311253, 320502, 32368, 392311, 351308, 393211, 155785, 221809, 407350,
    423450, 100175, 392487, 302456, 354276, 156891, 320017]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,7,3) (0,1,1) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,5,1) (0,1,1) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,7,1) (0,1,1) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,5,3) (0,1,1) R07.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,3,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,3,7) (0,1,1) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,1,5) (0,1,1) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,3,5) (0,1,1) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,1,7) (0,1,1) R07.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,3,5) (-2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-1,-1) (0,1,1) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-3,-3) (0,1,1) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-1,-3) (0,1,1) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-3,-1) (0,1,1) R07.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,-1,-1) (0,1,1) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-5,-5) (0,1,1) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-7,-7) (0,1,1) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-5,-7) (0,1,1) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-7,-5) (0,1,1) R07.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,-3,-3) (0,1,1) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-1,-5) (0,1,1) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-3,-7) (0,1,1) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-1,-7) (0,1,1) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-3,-5) (0,1,1) R07.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,-1,-3) (0,1,1) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-5,-1) (0,1,1) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-7,-3) (0,1,1) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-5,-3) (0,1,1) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-7,-1) (0,1,1) R07.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,-3,-1) (0,1,1) R07.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,3,5) (-2,-1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,7,-1) (0,1,1) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,5,-3) (0,1,1) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,7,-3) (0,1,1) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,5,-1) (0,1,1) R07.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,3,-1) (0,1,1) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,3,-5) (0,1,1) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,1,-7) (0,1,1) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,3,-7) (0,1,1) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,1,-5) (0,1,1) R07.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,1,-3) (0,1,1) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,7,-5) (0,1,1) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,5,-7) (0,1,1) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,7,-7) (0,1,1) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,5,-5) (0,1,1) R07.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,3,-3) (0,1,1) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,3,-1) (0,1,1) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,1,-3) (0,1,1) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,3,-3) (0,1,1) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,1,-1) (0,1,1) R07.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,1,-1) (0,1,1) R07.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,3,5) (-2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-1,7) (0,1,1) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-3,5) (0,1,1) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-1,5) (0,1,1) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-3,7) (0,1,1) R07.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,-1,3) (0,1,1) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-5,3) (0,1,1) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-7,1) (0,1,1) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-5,1) (0,1,1) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-7,3) (0,1,1) R07.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,-3,1) (0,1,1) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-1,3) (0,1,1) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-3,1) (0,1,1) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-1,1) (0,1,1) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-3,3) (0,1,1) R07.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,-1,1) (0,1,1) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-5,7) (0,1,1) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-7,5) (0,1,1) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-5,5) (0,1,1) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (3,3,5) (-8,-7,7) (0,1,1) R07.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (3,3,5) (-4,-3,3) (0,1,1) R07.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (3,3,5) (-2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo8.R07.NegX
