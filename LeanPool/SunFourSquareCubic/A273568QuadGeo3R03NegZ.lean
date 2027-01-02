/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R03Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R03.NegZ
/-- Packed bitset 0 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask0 : Nat := sunMask% [
  "89fcfabbfbff88f8fa8afffa88f9fe99f8fag12/88fbfag24/eafafaaefaffeefefeaafafeffffff8100fb",
  "9f31fbc0fffac24ffa80f1fe95f0fag12/8018fac4f6fef400fag12/c200ffa32affa2a2faa226fe8010fa",
  "91111f913ffb91ff1f935f1f91111f91f13bg12/91111bd55f5f9db9fbg12/db9d9bb3333fb3333bb3333f",
  "91111bg108/df44ce91313bd4f44ea66f2affffff99f8aag18/c456de9c18fag12/c20f0aa2262fa2af2aa",
  "2262eg115/3f26f9ff99fa0f02ea2fffe81f10f91f06eg13/cfccec4f65e9ff1g14/e6f67ea2f22ff2f22e",
  "b3f73f80f00ea1080a913b1bc4fa8a82cf1affffff9ff8aag12/91191fc47e5e940ffag12/c2082aaa2a2f",
  "a22a2aaf2a3ec2181ac1800ad1311bc0f01affffffc2410ed1f03ag13/8f80ad557ffdc8cfag19/3333fe2",
  "23fae3f62fc8780af5029aff371bfffffff64f4afc9bceg19/cfa8af65edef406fag14/2a2bg13/6262ef5",
  "331bdd44fedd75dfccf4cececfdecc45feddf4eeg12/cc54cefcd6fedf4cfeg12/ee66eeee66efee76fefe",
  "66fedd5ddfffffffd1311ff0f88fc35f0fc4454fd5f02g19/cf565fdfcg15/c2022ff2a22feaaaafe222ff",
  "c0700fcfcceef7777fe6f6eec64f6effffffd5f46g14/4546effffffd46ffeg12/e6446ee666efe66f6ef6",
  "666ec5546efffffff1731ff0f16ff24f0ff445fffff3g15/019ffff575ff401g15/201fff2332ff2233ff3",
  "733ff0f10f8f00faff315b8ff04acf4f4a8f8g21/8ff04aef56fe9f80fag18/af226faf626baf226fcf544",
  "ee3322ed9b99fffffffc24f0ed1511fd1f02eg12/c0100ec4775eg18/e2662ef3333fffffffe2222ec0101",
  "e810f0a913f1f81ff0a82ff0b810f0e91ff2ag12/8cff8ad45f5e960ffag12/d77f5faaafafa22f2af33f3",
  "fa23ffaf99b9bf9331bf1ff3bf37f3bf3131ff9fbbbg13/55f5ff75f5ff513fbg13/3f31bf3733ffb333ff",
  "ffffff1131bb1ff0effffffa0f0faa35ffae8010efbf02ag12/a2188ff4567eb400fag12/e2000aa2f23fa",
  "2622aa2262ea0100affffff91315b80f04bb37ffb800d4f91f0ebg12/90504fd5575g25/a2226ff6326ba2",
  "2f6fd5545fb33f3fb3ff3fb3ff3fb37f3fb33f7fbbffbg14/37f3ff77f7fb73g17/3f3fb33ffff33f3fbf3",
  "f3fbbbfbfcf644edb331bc6f20affffffe2210ed3f02ag18/c6775eg18/d2200ae3232ff2223afa2f2ee23",
  "00aff888ffbb99ffff88ffacf8fff999ffbf8ag14/a989ffefedffef8g15/e88fffbbbbffaaaeffaaaaffe",
  "98ag109/91911bb3b37b91f11b93df3b91911g25/d5d7ff9d99fbg13/3911bb3f3bfb3b3bbb3f3ff9f919b",
  "fffffff7777fd5f5fff75f5fd5555g19/d5555fd5575fddddg15/755fff7777ff77f7fffffffdddddf8540",
  "faffffff95f0fa864ffa854ffefff0fag12/9410fac456fef544feg12/ce04faf632fffffffff636fe8414",
  "g110/a7662a95711b8ff20a865f0a9551ff95f02ag12/b7733be77e7e9fc8fag14/622aae622fa6622afff",
  "fff9e500a81c90f91b91ba2fb2b82df8b80a90f99f92bg12/c4df5fe6ffff9489fbg12/c6cd4fa2eb6fa2a",
  "b2bb2ab2fc4fd6f"]

/-- Packed bitset 1 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask1 : Nat := sunMask% [
  "89f8fabbfbff88f8fa8afffa88f9fe99f8fag12/88fbfag24/eafafaaafaffeefefeaafafeffffff8100fb",
  "9f31fb80fffa824ffa80f1fe91f0fag12/8010fac4f6fef400fag12/c200ffa322ffa222faa222fe8010fa",
  "91111f913ffb91ff1b935f1b91111f91f13bg12/91111bd5575f9db9fbg12/db999bb3333fb3333bb3333f",
  "91111bg108/df444e91313bd4f44ea26f2affffff99f8aag18/c4565e9410fag12/c20f0aa2222fa22f2aa",
  "2222eg115/3f22f9ff99f80f02ea2fffe81f10f91f02eg13/cfccec4f65e9ff1g14/e6f67ea2f22ff2f22e",
  "b3f33f80f00e81080a913b1b80fa0a824f1affffff9ff8aag12/91191fc47e5e940ffag12/c2082aa22a2f",
  "a22a2aaf2a3e82181ac1000ad1311bc0f01affffffc2010ed1f03ag13/0f00ad557ffdc88fag19/3333fe2",
  "23fae3f22fc0300af5021aff331bfffffff64f0afc9b8eg19/cfa8af6565ef402fag14/222bg13/6222ef5",
  "331bdd44fedd75dfccf4cece4fdecc45feddf4eeg12/cc54cefc56fedf44feg12/ee66eeee66efee76fefe",
  "66fedd55dfffffffd1311ff0f00fc35f0fc4454fd1f02g19/cf565fdfcg15/c2022ff2222feaaaafe222ff",
  "c0300fcfcceef7777fe6f66ec64f6effffffd5f46g14/4546effffffd46ffeg12/e6446ee6666fe66f6ef6",
  "666ec5546efffffff1331ff0f12ff24f0ff445fffff3g15/011ffff575ff401g15/201fff2332ff2233ff3",
  "333ff0f10f8f00faff315b8ff04a8f4f4a8f8g21/8ff04aef56fe9f00fag18/af226faf226baf226fcf544",
  "ee3322ed9b99fffffffc24f0ed1111fd1f02eg12/c0100ec4775eg18/e2222ef3333fffffffe2222ec0101",
  "e810f0a913f1f81ff0a82ff0b810f0e91ff2ag12/88ff8ad45f5e960ffag12/d77f5faaafafa22f2af33f3",
  "fa23ffaf99b9bf1331bf1ff3bf37f3bf3131ff9fbbbg13/55f5ff75f5ff513fbg13/3f31bf3333ff3333ff",
  "ffffff1131bb1ff0affffffa0f0faa35ffaa0010ef3f02ag12/a2100ff4567eb400fag12/e2000aa2f23fa",
  "2222aa2222ea0100affffff91315b80f04bb37ffb80014f91f06bg12/90104fd5575g25/a2226ff2326ba2",
  "2f6fd5545fb33f3fb3ff3fb3ff3fb37f3fb33f3fbbffbg13/b33f3ff77f7fb73g17/3f3fb33fffb33f3fbf",
  "3f3fbbbfbfcf644ed3331bc2f20affffffc2210ed3f02ag18/c6775eg18/d2200ae3232ff2223af22f2ee2",
  "300afb888ffbb99ffff88ffacf8fff999ffbf8ag14/a989ffefedffef8g15/a88fffbbbbffaaaaffaaaaff",
  "a98ag109/91911bb3b33b91f11b93df3b91911g25/d5d7ff9d99fbg13/3911bb3f33fb3b33bb3f3ff9f911",
  "bfffffff7777fd5f5fff75f5fd5555g19/d5555fd5575fddddg15/755fff7777ff77f7fffffffdddddf850",
  "0faffffff95f0fa864ffa850ffefff0fag12/9410fac456fef544feg12/c600faf632fffffffff632fe841",
  "0fbg108/a7622a95711b8ff20a865f0a9551ff95f02ag12/b7733be7767e9fc8fag14/622aa6622fa6622a",
  "ffffff96500a81890b91b91ba2fb2b82df0b80a90f91f92bg12/c4df5fe6ff7f9489fbg12/c6cd4fa2ab2f",
  "a2ab2bb2ab2fc4fd6f"]

/-- Packed bitset 2 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask2 : Nat := sunMask% [
  "g117/7fbfffffafffffffff7fefffffag50/6g11/effeff7ffefffffffbg18/7fbff3f7bg17/bg29/bg20/",
  "37g113/7ffffff7fffff6feg16/eg50/66fefffffffff6ffeg131/eg13/dffeg14/cg35/effeg129/dfbff",
  "ffffffdg20/beg13/9ffaffddg28/bffbg14/afffefffebafff7bg17/eeg25/efefffffffbg16/bg20/7ff",
  "fbff5ffefdfdfffcfcfeffffffff7ffefdffeeg13/e7feffcfefefffdg16/7fffff6fefffffffff7g16/df",
  "5bffffceg40/eg23/7fffefeafffffffff6ffff5ffffffdefffffffffeg35/cdg34/eeeg130/7eg12/eg34",
  "/6eg10/dg22/eeefffffffffeg36/7fffdg23/eg29/7f7g130/dffffff7fff5g17/dg17/d5fffffdffffdg",
  "23/7g17/dfffffffffefffffffcfdg10/77effffffag13/e5feffd5ffefffdg16/dffbf7f7g15/45g12/5f",
  "ffaf4ebg10/eg20/9f7fffdg47/dffffff7fbffffffff7g17/bffbg15/7fffff7g25/bff37g11/7ffffbg1",
  "7/6f6efffffffff77aff3ffag21/77g27/bffbfffffffff7fffff7g336/7fffffdg33/d5ffffddg47/dg16",
  "/7fffbg31/efffbfffffffdg23/7g17/6g138/7g29/7g29/7g129/"]

/-- Packed bitset 3 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask3 : Nat := sunMask% [
  "g135/7feg56/6g11/effeff7ffeg26/7ffff7g71/77g113/7g12/7g18/eg50/e7fefffffffff6g148/dffe",
  "g14/cg35/effeg131/bg29/beg13/9ffaffdg47/afffefffefeg22/eeg73/7fffffffffefffffffeg15/eg",
  "25/dg24/7fffffeg11/7g18/dbg70/7fffefeg10/6ffff7fffffffefffffffffeg35/cg36/eeg130/7eg47",
  "/7eg33/eeefffffffffeg94/7g180/7g83/7ffffffffbg19/d5g23/dffff7f7g15/ddg12/dfffef7g12/eg",
  "20/9f7g51/dg54/7fffff7g29/7g11/7g24/7g12/aff7ffag21/7g41/7fffff7g376/dg54/dg16/7g35/ef",
  "ffbg49/6g168/7g159/"]

/-- Packed bitset 4 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask4 : Nat := sunMask% [
  "g125/eg11/eg56/6g11/effeff7ffefffffffbg18/7fbff3ffbg17/bg29/bg20/77g113/7g12/6feg16/eg",
  "51/7g11/7g148/dffeg14/dg168/dfbg44/9ffbffdg32/bg14/afffefffebaffffbg17/eeg27/efffffffb",
  "g16/bg20/7fffbfffffffdfdfffefefeg11/effffeeg14/7ffffcfefefffdg16/7fffff6fefffffffff7g1",
  "9/bffffeg41/eg23/7fffffeg33/eg35/dg37/eg130/7g13/eg34/7g11/dg22/eeefffffffffeg96/7g130",
  "/dg47/5g92/bg27/dg23/7g15/dg13/dfffef6g33/9f7g51/dffffff7g10/7g17/bg18/7fffff7g29/7g11",
  "/7g24/eeg11/affbffag53/bg464/7fffbg43/dg41/6g168/7g29/7g129/"]

/-- Packed bitset 5 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask5 : Nat := sunMask% [
  "g119/bg17/efffffag50/eg11/effeff7ffeg26/7ffff7f7g69/37g113/7g12/7g18/eg50/e6feffffffff",
  "f6g148/dffeg14/cg35/eg134/bg44/9ffeg50/afffefffefeg22/eeg73/7g35/dg23/dg24/7fffffeg11/",
  "7g18/dg71/7fffefeg15/7fffffffeg45/cg168/7eg47/7eg45/eg40/dg53/7g143/7g35/dffffffdg28/7",
  "g27/eg20/7ffffffffag19/d5g46/cdg12/dfffbf7g33/bf7fffdg47/dffffffffbg29/bg21/7g25/bfff7",
  "g11/7ffffbg19/7g11/7aff7ffag21/77g30/bfffffffff7fffff7g376/dg54/dg52/efffbg49/eg138/7g",
  "29/7g159/"]

/-- Packed bitset 6 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask6 : Nat := sunMask% [
  "g117/7fffffffefffffffff7feg56/eg11/effeff7ffeg26/7fbff3ffbg17/bg29/bg20/37g358/dffeg14",
  "/cg168/dfbffffffffdg35/9ffeg50/afffefffebafff7bg17/eeg25/efefffffffbg16/bg20/7fffbffff",
  "fffffdfffcfdfeg11/efffffeg19/cfefeg28/eg28/7g47/eg23/7fffffeg23/efffffffffeg35/cg168/7",
  "eg47/7eg33/eeefffffffffeg227/dffffff7g40/7g70/dfdg19/bg67/dg13/5fffef5g33/9f7g51/dffff",
  "ffffbffffffff7g17/bffbg15/7fffff7g25/bfff7g11/7ffffbg19/7g10/77aff3ffag21/77g30/bfffff",
  "ffff7fffff7g452/bg31/eg53/eg328/"]

/-- Packed bitset 7 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask7 : Nat := sunMask% [
  "g117/7fffffffeg11/efffffeg21/7fffffffeg15/7ffffeg11/e7fefffffefff7fff3g20/bff7ffbg17/b",
  "g29/bg20/3g114/d7fff5f5fff4fcfeg13/dffeeg19/4d6feg28/effffffff6f7feg127/cg11/9ffaffdff",
  "eg14/dg38/bg21/dffaf1fffffffffeg17/ag13/9dffff5fffef5fffag20/eg11/effef7dffaffdbbffdff",
  "fff9fdfffffffffafbaeg19/9f9bffddffffffeg23/bbg14/afffeffd3bbfff7bg14/edbeeg21/bfff6fef",
  "ff7f6feg15/bbbg13/7f7fff7fffbfffffffdfffffcf4fefffffffecffeffffeeg13/dddfffcf6feg21/7f",
  "fffe6effffffffee7fefddg12/7fffffcefffffffffddefffffbg21/deg23/7fffff6ag22/efffffffffef",
  "efeg31/dg11/dfffeg21/eg15/dg115/afffff5ffffffefffffffffcg24/3g11/cg22/eaefffffffffe7g1",
  "1/6g21/7g29/6f7g23/7fffff7fffffffff7f7fffefffffffffef5fffff7fffefffffff5dffeg19/dfffff",
  "7dffef7g24/eg10/7fffffffffeffdg60/7g57/dfdfbfffffffdffbfffffbbg15/9fffff7fffff1g18/bbf",
  "ff3bg14/dg11/1f5fff4f4fffffffff4fdg21/9f3fff7g41/2fffff5ffffffffbff3fffff7g17/bffbg20/",
  "7g26/bg20/bfffffffefffffffffeffefffffffffe9affbffag46/9fffffbbffffffffaeffffeg223/3bbf",
  "3f7fff1f5fbg37/7f7g23/3bbfff3bffffffff3f3g118/dffefffffff7f7fbfffffffdcffffffffbg15/3f",
  "ff6fffff7g19/5fffffbg11/7fef6g328/"]

/-- Packed bitset 8 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask8 : Nat := sunMask% [
  "g117/7fffffffeg39/7g49/efffffffbg20/bfffffbg17/bg29/bg20/7g121/7fffffefeg16/eg66/eg145",
  "/dffeg14/dg75/eg47/bg32/effeffffffffdffffdg41/9fffffddg46/afffeffffbbfff7bg50/7f7g18/b",
  "g20/7fffbfffffffdfffffff7g39/df7g23/7g42/eg17/bg122/dg175/5ffffffeg34/7g11/dg34/eg66/7",
  "g23/7g82/dg53/dg60/7g72/bffffffbg27/dg19/bg19/dg19/6g33/9f7g51/5ffffffffbg77/bg41/eg14",
  "/bffag46/dg16/eg229/bffbf7fffffffbg39/7g23/7bbg149/bg17/bg25/7g41/6g328/"]

/-- Packed bitset 9 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask9 : Nat := sunMask% [
  "g125/eg17/eg21/7g41/7fffffffefffffff3g20/bfffffbg47/bg20/7g119/5f5fffffcfeg13/dffeg62/",
  "7f7feg142/bffdffeg75/dffeg11/eg41/eg38/efffffdg10/dfffffffdg39/dg47/afffeffdfbbfff7bg5",
  "0/7f7g19/bg13/7f7fff7fffbg124/eg39/dg276/dg53/dg34/eg34/7g55/7g15/7f7g64/dffff7g35/7g7",
  "3/7g78/bbg21/7g24/bbg121/3fffff5ffffffffbffbg74/bg28/eg12/eg14/bffag46/dg15/beffffeg22",
  "4/bbf3f7fffffffbg39/7g23/7bbg13/3f7g131/7g19/bg25/7g19/7g17/7fef6g328/"]

/-- Packed bitset 10 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask10 : Nat := sunMask% [
  "g117/7fffffffeg17/eg21/7g40/effefffffeg28/bff7ffbg17/bg29/bg20/3g359/dffeg14/dg65/dfff",
  "ffffffeg43/5fffbg32/effef7fffaffdfbffdfffffdg35/9ffbg50/afffeffffbbfff7bg44/efefff7f7g",
  "33/7fffff7fffbg13/cfcfeg16/eeg13/ddffffcfefeg57/7fffffeeg17/bg22/eg23/7g29/efffffffffe",
  "g35/dg169/efffff5ffffffeg34/7g11/dg34/eg64/ef7g23/7g15/7g66/dg53/dg118/dfdg12/bffffffb",
  "g21/7fffffdg18/bbg19/dg11/9f5fff4f4g33/9f7g45/2fffff5ffffffffbg26/bffbg47/bg20/bg17/ef",
  "feg11/bffbffag46/dg15/aeg458/bg17/bg67/eg328/"]

/-- Packed bitset 11 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask11 : Nat := sunMask% [
  "g125/eg17/eg21/7fffffffeg15/7g16/effefffffefff7g24/bfffffbg47/bg20/3g356/bffdffeg14/dg",
  "60/dg14/eg17/ag23/eg38/effeffdg10/dfffffffdfffffffffbfbbg20/9f9bffdfffffffeg39/afffeff",
  "d7bbfff7bg44/6fefff7f6feg17/bg13/7fffff7g128/eg39/dg66/efeg31/dg15/eg153/bfffffdg41/7g",
  "11/cg34/eg12/eg21/7g29/6g41/7g15/eg19/7g29/7dffef7g35/7fffffffffeg63/7g78/bbg21/7fffff",
  "3g18/bbg73/bf3g45/afffff7ffffffffbg50/7g26/bg20/bfffffffeg12/eg10/bbffbffag62/aeffffeg",
  "223/3bbfff7fffff7fbg37/7f7g23/3bbg13/3fbg131/7fbg17/bg15/3fff7fffff7g41/6g328/"]

/-- Packed bitset 12 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask12 : Nat := sunMask% [
  "g15/dg13/efffefeg13/cfffeg37/efefeg25/6fffeg11/efffefeg50/effff6e6ffff6ffefe7ffeff57df",
  "fffffffdffdfffffffff77fff7f7g18/dfff5fdg22/ddffffffff7f7fffffffff55g336/ddffffffeg13/5",
  "fceg14/cfffeg27/7fff6fefffefefeg19/dfffff5g41/dfffef7effeg14/7fffff6g11/6ffef7fffeffdf",
  "fffdfffffdg17/dfffeg13/cffeeffffffffeffeg37/cfffeg10/dg17/eeg25/efeg40/effffdg17/df5df",
  "ffffffff7dfffdfcg21/cf6fffffeg16/77ffff6feffe76ffff7ffffd7g10/df5g47/eg23/7fffffffffeg",
  "11/4g17/efffeg13/dfcg15/cg31/dfffffffffeg15/eg10/dffff5g11/5fffff7g15/eg13/7g17/7fff6f",
  "feg14/5ffffff77g47/7efffffffffeeg28/66ffffeg19/dg20/5ffeg14/effcffcg29/7g17/4g119/df7d",
  "ff5g17/dg17/dffdfffdfdff77g18/7dff7g17/5dg16/cfdg11/deffffdfeg13/effeffcfffefff7g21/7f",
  "ffffffffefffffef6g11/df5fffcf5g11/dfffffeg15/df7dffdf7dg32/efeeffffffffdg17/7g12/7g29/",
  "7g23/7ffff77ffff7ffffff7g18/7dffff7dfffffffff75eg27/77dg29/efff76ffff7fffff7g336/7ffff",
  "fdg33/dffdffddfdg26/77ffff7g11/ddg221/7g23/7ffff5g24/7g23/7fffff7ffff77g11/5g111/"]

/-- Packed bitset 13 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask13 : Nat := sunMask% [
  "g15/dg13/efffffeg13/cfffeg83/efffffeg50/eg11/effeff7g16/dg12/7ffff7f7g18/dfff5g24/ddg2",
  "0/55g336/dg21/5fdeg14/cg31/7fff6feg81/7g18/7fffff6g11/6ffff7g17/dg35/dffeeg53/eg28/eeg",
  "109/dg23/dg24/7g17/7g16/dfdg71/7g21/4g53/cg168/7g48/7eg45/eg40/dffeg14/efffffdg29/7g17",
  "/5g121/7fff5g35/dffdfffdfdff77g18/7dff7g17/dg17/dfdg19/eg19/dg47/eg13/5fffff5g35/7dffd",
  "ffdg44/dg60/7g29/7g11/7g24/7g11/7eg27/77dg29/efffffffff7fffff7g336/7fffffdg33/dffdffdd",
  "fdg26/77g16/ddg245/7ffff7g24/7g23/7g23/7g111/"]

/-- Packed bitset 14 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask14 : Nat := sunMask% [
  "g15/dg13/efffefeg13/cg71/7fffeg11/efffffeg65/efefffeffdg23/7ffff7g24/5g46/75g344/eg13/",
  "dffeg14/cg35/eg29/dfffff5g47/7effeg14/7fffff6g11/6ffef7fffeffdg10/dg35/dffefffffffffef",
  "feg37/efffeg28/eeg25/efeg63/df5g11/dfffdg23/cf6g23/7ffffffeg28/7g71/7g21/eg17/efffeg31",
  "/cg168/7g48/7eg10/eg34/eg64/eg29/7g17/eg121/7fff5g17/dg17/dffffffdffff77g18/7fff7g17/d",
  "g17/cfdg12/effffdfeg13/efffffffffefff7g21/7g17/eg13/5fffef5g11/dg21/df7fffdg47/dg60/7g",
  "23/7ffff77g11/7g24/7g10/75eg27/77g40/7fffff7g867/"]

/-- Packed bitset 15 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask15 : Nat := sunMask% [
  "g29/efffefeg101/efffffeg65/eg33/7fff7f7g18/dg29/dg20/7g516/7fffff7g16/7g17/dg17/dfffeg",
  "16/eeffffffffeffeg41/eg123/7g11/dfffdg23/df7fffffeg39/dg11/dfdg93/6g35/dg91/7g17/7g29/",
  "7g39/7ffffff7g136/dffeg17/cg32/7g17/5g119/df7fff5g38/dfffdffff77g18/7dg20/5dg16/dg21/e",
  "g19/dg47/eg13/5fffff5g11/dfffffeg17/7fffdg47/dg60/7g23/7fffff7g11/7g24/7g11/5g28/77g40",
  "/7fffff7g336/7fffffdg36/dffddg28/77g16/ddg435/"]

/-- Packed bitset 16 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask16 : Nat := sunMask% [
  "g29/efffefeg13/cfffeg39/efeg25/efffeg11/efffffeg65/effffffff57dg21/77fff7f7g22/5fdg23/",
  "dg20/75g448/5g41/dfffefffffeg14/7fffff7g14/ef7fffeffdffffdfffffdg35/cffeeffffffffeffeg",
  "37/efffeg57/eg63/dffdg10/dfffdfdg21/df6fffffeg24/eg14/dg107/eg21/eg13/dg17/cg91/7g15/e",
  "g13/7g21/6ffeg14/7ffffff7g59/eg29/6fffffeg40/5g17/effeg32/7g17/dg119/df7fff5g17/dg17/d",
  "ffffffdfdff77g18/7dg20/5g17/cg14/effffffeg13/effeffffffeg25/7fffffffffefffffef6g31/dff",
  "fffeg17/7ffffffdg34/eeg69/7g23/7fffff7g11/7g35/77eg27/77dg29/effffeffff7fffff7g867/"]

/-- Packed bitset 17 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask17 : Nat := sunMask% [
  "dffffbfbfbffcg12/efbfefbfefag12/d9fbfbg24/eafafaeeg11/bfbffffffffbff7fbbff9fbe0fffafff",
  "ffff2f3feb5fffag12/b3fffbe5f6fffcfffag13/2f2ffabfaffb3f3fbeffefebcf0fadfd77fffffffd7g1",
  "2/b33f93ff3g13/9f9f3fd7df7fbfbg15/dbffbfb3bf3fb7fb3fb3bbff97933g331/bfffbfaaffefffffff",
  "fbffbfb9ffeg14/dffffccfffeg18/eefffeaaffbffbffbfbfffbfffffffbfbbff9dfbffccfffeg12/bffc",
  "fag12/b7bbffc4fefe94effag12/c7f8fafeaaffbfbbfbafaefed6b8faff9bbfd9f9fbd8fffafffffffbfb",
  "bg20/9f9bbfffffffeaefag30/ebfeaffefaaaff93bbfff73g14/ebbeeg25/6fefef4b6feg15/ag15/7bff",
  "ff5f33bdg11/ccg13/7ffddf5g14/ddf5fffcf6g20/eef6efeffeeffff7fffefeffddfdfffffffffbf33ff",
  "bffeffffffffef76ffff62g19/cffeffdg17/daf62ffafaaffbfbbfeefafffef62fdffffffff77fe6ffeeg",
  "12/d5ff6g14/5f57ffffffff6g16/e6f46ef7fffff7ff7ff6fe7edff4effffffff9fbfff9ffeffffffffee",
  "g22/d9fffffdffffeabg15/afffffabbeffffffffbfffffff9ff9ffbfffff57f8fff6g34/17ffff7ff9fea",
  "g23/b7fbff37fefee6ffff46ffff3ffdfffbg14/7f77fd3f63g14/3f33fc6f77g19/e2f62ff3fb3fffffff",
  "f3fb3fdefbbfffff7fddffffeffffefffffff7fffeddfffeg18/d4df7ef7g16/d7ff7feeeffff7ff7fffff",
  "fff6fffeffdffffdf77ffdff7g14/dg17/5ff7fffdf7ff7f7g15/7f77ff7ff7ffff77ffffffff5ff7g13/a",
  "4fffafffffffff3aefffcfag12/bff9fff6f67ebff2g14/e6ff2aa6fa3fbff73bafff2efefaefffffff9bf",
  "1fb86fffbfffffffeffff9ff4fbg12/93f1ffd7g28/a3fbfff7f7ffaaffffd7f4ffbfbf3fffff7g14/3bf7",
  "fbbffbg14/3ff3fffff7fbg21/3fbbbffff3ff3fbfbf3fbfbfffdff77fdff77fe6ff6fffffffffa32g25/c",
  "6f77g19/d2f42ffbafaff7f77ffaaf2ff6f67fff9bfffffdffffffefffffffffbfbffbfebg14/bfbfffefe",
  "fffeg17/efcg10/bbfffababfffbaag325/bfdffbffffff9dfffbffffffffeffffffdfbg18/ccdffffdeg3",
  "4/ebffffeg220/9ffbff99f9ffa2g11/2fbff99fdg14/d5ffffe6fffff6g16/c6fdffe6ffffb3ffffb2fbf",
  "ff6ffff"]

/-- Packed bitset 18 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask18 : Nat := sunMask% [
  "g113/bfffffbf3fffag11/efffffag21/7fffffffbg15/3g19/efefffefff7g24/bff3ffbg17/bg29/bg20",
  "/7g341/eg17/dffeg14/dg38/bg26/dg53/7effeg20/eg11/effef7fffeffdfbffdfffffdfffbg10/bg20/",
  "9fffbffffffffeg40/efffafff7bbfff7bg17/eeg25/efefff7f6feg31/7fffff7g17/cg35/df5fffcf6g2",
  "3/7ffffffeg14/dg13/7g71/7fffffeag36/eg31/dg169/bg47/3g11/ag23/bg10/eg64/eg41/7fffffeg1",
  "14/dffffff7g46/dg64/cg14/affffdfag15/9fffff7fefff3g18/bbfffbbg14/eg11/bf5fffeg35/bf1g4",
  "5/ag14/bg26/bffbg47/bg34/7fff6g13/bag28/7g23/dffffffbffffffffag12/dffffffdg18/bffbffbg",
  "14/bfffffefeg39/eg339/bg11/bg17/bg19/dg47/eg328/"]

/-- Packed bitset 19 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask19 : Nat := sunMask% [
  "g125/efffffffefffeg35/eg35/efefffeg28/bfffffbg44/bffbg14/bfbg348/effffffffbffbffdffeg1",
  "4/dg65/dfffffffffeg17/bg19/dfffefdfffbg32/effefffffafffffffdfbfbfffffbfffffffbfbbg20/9",
  "f9bbfffffffffeg39/efffag10/bg14/efbg27/efefffffefeg15/bg150/eg16/eg90/eeg31/dg169/bfff",
  "ffdg41/dg11/bg34/eg12/bffffffbg20/bg17/bfbfffeg23/bffbg14/bfbfffeg11/dg47/efffeg47/eg1",
  "43/bg27/bg18/bbg31/bf9g15/eg23/bf9g45/ag14/bg77/bg41/efffffffffebbg50/bg17/aeg458/bfff",
  "fffffeffffffdfbg19/cg47/eg223/bfff9fdg15/bfbfff9fdg47/dg15/bfbffffffff"]

/-- Packed bitset 20 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask20 : Nat := sunMask% [
  "g48/ddg166/dfdfffffffffdg35/dfffffdfdg21/dg23/dfdg447/ddg40/ddg22/dg31/dfffddffffddg35",
  "/dg166/dg11/ddg16/ddfdg14/ddfdfffdg46/ddfdg56/dfffffdg47/dg48/dfdg29/dg146/dg101/dg47/",
  "dg47/dg120/dfffffdg17/dg17/dffffffdg46/dg118/dfffffdg20/dg14/dffdffdg47/dffdg116/dg47/",
  "dg23/dffdg28/dffffffdg746/dfffffdffdg20/dffdg14/dg29/dffdg26/"]

/-- Packed bitset 21 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask21 : Nat := sunMask% [
  "dffffbfbfbg38/ddfbfbg25/bfbfbg13/bfbg13/bfff9fbfffffbg13/dg21/bfdfffffdfffbg27/bfbffff",
  "fffff9fbg540/bffbg50/ddg34/bffbffbg17/ddffffdffffbg31/9fffbffffffffbg34/bffffffffbbg10",
  "/bg70/bg188/dg27/bg11/bg62/dfdg53/dfffffffffbfbg39/dg13/bg15/bg25/9ff9ffbfffffdff9g50/",
  "bg50/dfffbg19/dg18/bffffdg42/bffffdfffbg234/bg45/bg18/bbg11/bg18/9fffff9g20/dg14/9ff9f",
  "fdg47/dffdffbfffbg47/bg29/bg13/bfffffbfbfffdfffffdg47/dg24/bg37/dg71/dg674/9ffbff9df9f",
  "fbg18/dfdg14/ddg28/dffdffffffffbbffffbbfbffffffff"]

/-- Packed bitset 22 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask22 : Nat := sunMask% [
  "g108/1581409df9cc77b36257cd441589407dc544ffffffff9fc815b145fffffff58140ffffff15814077a",
  "36ffffffff7c1615fe7441d8958519100ffffff5590fcffffff5fa80055ef44ffffffff9f15d192f1fffff",
  "f73af22ffffff51913151800fffffff53f40f53af0051800c55f444dff4f555f44477fef655fd55f5ff44g",
  "24/5ff444ffffff55f7555df44effffff57fc4577ff66ffffff158001d5f04015b80877fe6615f90fddccc",
  "cffffffff8f8837b223g18/1d804055a40fffffff57812117b480158008998888fbff88999888dfccccd98",
  "888g14/8f889d9889ffffffd98888ffffff99f889fd888ag14/eeee998988118f8f9bff8f33bfa657cff41",
  "18f84f5cff4ffffffff8f84119f8dg18/b3ffa677efeeffffffdf8f8d1fef8433afae1180f091f08075d4f",
  "457cff4158880ddccccffffffff8f8011909ffffffff18f80ffffff1180885dc4ffffffffdfcccd9ba480f",
  "18088d5cc44d1fa40d19800f7eff6d1f800g14/8f80d19801ffffffd9888fffffffd9888adf8f4affffffd",
  "79801ffffffd9c88811908c91f40effffff57cc4e9988cc5de44cffffffff8f0ff190fdffffff51800cg12",
  "/51a8feffffff13f00d13a03cf1820cg108/1f844fbff6f3bfbeeb5fcc455fcc455fc455ffffffff8f41g1",
  "2/df8441ffffff3f95d1ffc44bffffff1f8461ffa44f7fa66bfffcccb3f22211f00057fc4411f82055fc44",
  "g10/0051f801ffffffd1f000ffffff11f10551f02affffff57f44513f11111f80cg108/11c81ff5fc5f13d",
  "41f57fc5f11c81f5de4g10/cffff5d45fffffffddc8ffffffff11c09f73f23g13/57e47f11c03f33ba22bf",
  "f800ffffffd7dc4413b80257fd44ffffffff9f00139821g19/39800539a0bffffff1fff0113b9f91b9f083",
  "1810091f000b3b222ffffff33c8g16/8f0011f401fffffff19511ffffff1f800055800afffffffb8a89f3a",
  "f00518808bfa888ffff881f900f5fcc441f88f0g14/8f001ff001ffffff7f8000ffffff1f91f15f800afff",
  "fff1f80011fa0401f8f0c1590ff9ff08f15911b57ddfffffffff5d44eg12/55908bffffff55900affffff3",
  "fb22a55b00affffff1f901b17bf4a1d900fffffff91f0f5959ff557ccf59d88fd55c4f5ffffffff8fff119",
  "1fffffffff180f5ffffff11f0f5f980ffffffff57c4f7bbe9fd1180fd33bf3799f80411bf0457cc441f890",
  "4g14/9f1f1f9805ffffff518806ffffff11f844519c0eg12/17e804318c0cd98888ddfcccd99f88ffeffef",
  "9888addccccffffffff9f99g12/d98888ffffffff8888g13/b889bfba888ddccecg109/5ff1ff1ff1ff19f",
  "1ff7df7ff39f1ffdff5g11/1ff19f1ffffffff99f1fffffffff9f1ff5df5ffffffffb9f1ff3bf1ff19f1ff",
  "18000f3f008f3b222f7cc44f3aa26fdc44g11/44f3d0fffffffff988acfffffff18008f1800afffffff3a0",
  "01f3a080ff81085fcf4fdff4465fd44e5fcc4f5fcd465fc4f6ffffffffdf465fd447ffffffdff456ffffff",
  "5fc4465fc66effffff5fcf475fefd6dfcffe55cf4499f9ca119111ffffff11898055c545ffffffff8f40f1",
  "b10fffffff51810fffffff198102f985faffffff13810113a10055c54c11c200d1f200f1920857ce44ffff",
  "ff55c644ffffffff9f11999a89ffffff538200g12/51822ag12/13a24033f22ag108/11880091f8f0319b1",
  "157ccf415880075fc44ffffffffaf0055dc45ffffff73aa22ffffff31a80055880affffff13f80f13a8843",
  "3ae6a"]

/-- Packed bitset 23 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask23 : Nat := sunMask% [
  "g108/1581409df9c837b36257cd4415894055c544ffffffff9fc815b141fffffff58140ffffff15814077a",
  "36ffffffff781615fe744158158519100ffffff5190f0ffffff5fa80055ef44ffffffff9f115192f1fffff",
  "f73af22ffffff51913151800fffffff53f00f53af0051800855f444dff4f555f44477fef655fd55f5ff44g",
  "24/5ff444ffffff55f75555f44effffff57f44577ff66ffffff15800195f00015b00077fe6615f90fddccc",
  "cffffffff8f8837b223g18/15800055a00fffffff17812117b000158008998888fbff88999888dfcccc998",
  "888g14/8f88999889ffffffd98888ffffff99f889d9888ag14/eeee998988118f8f9bff8f33bfa657cff41",
  "18f84f5cff4ffffffff8f84119f85g18/33ffa677efeeffffff9b8f8d1faf8433afae1180f091f08055d4f",
  "457cff4118880ddccccffffffff8f8011909ffffffff18f80ffffff11808055c4ffffffffdfcccd13a080f",
  "18088d5cc44d1fa00d19800f7eff6d1f800g14/8f00d19801ffffffd9888fffffffd9888adf8f0affffffd",
  "39801ffffffd9888811900c91f00effffff57cc4e99888c55e44cffffffff8f0ff190fdffffff51800cg12",
  "/51a0feffffff13f00d13a03cf1820cg108/1f844fbff6f3bfbeeb5fcc455fcc455fc455ffffffff8f41g1",
  "2/5f8441ffffff1f9551ff844bffffff1f8461ffa44f3fa66bdffcccb3f22211f00057fc4411f82055f444",
  "g10/0011f001ffffff51f000ffffff11f10151f02affffff57f44513f11111f008g108/11c01fd5f45f13d",
  "01f57fc5f11c81f55e4g10/cffff5d45fffffffd9c8ffffffff11c01f73f23g13/57e47f11c03f33ba229f",
  "f800ffffff57dc4413b80257fd44ffffffff9f00139821g19/39800539a0bffffff1fff0113b9f1139f081",
  "1810091f00033b222ffffff1388g16/8f0011f001fffffff19111ffffff1f800051800afffffffb8a89f3a",
  "f001180089fa888ffff881f900f5fcc441f88f0g14/8f001ff001ffffff5f8000ffffff1f91f15f800afff",
  "fff1f80011fa0001f8f081590fb9ff00f15911b57ddfffffffff5d44eg12/15900bffffff55900affffff3",
  "fb22a55b00affffff17901b17bf0a15900fffffff91f0f5119ff557ccf59988fd55c4f5ffffffff8fff119",
  "1fffffffff180f5ffffff11f0f5f180ffffffff57c4f7bba9fd1180fd33bf3791f80411bf0457cc441f890",
  "4g14/9f1f1f9805ffffff518806ffffff11f80451980eg12/13a80431880cd98888ddfcccd99f88ffeffef",
  "9888addccccffffffff9f99g12/d98888ffffffdb8888g13/b889bfba888ddccecg109/1ff1ff1ff1ff19f",
  "1ff7df7ff39f1ff5ff5g11/1ff19f1ffffffff19f1fffffffff9f1ff5df5ffffffff39f1ff3bf1ff19f1ff",
  "18000f3f000f3b222f7cc44f3aa22f5c44g11/44f390fffffffff988a8fffffff18000f1800afffffff3a0",
  "01f3a000ff81085fcf4fdff4465fd4465fcc4f5fcd465fc4f6ffffffffdf465fd447ffffff5ff456ffffff",
  "5fc4465fc66effffff5fcf475fef56dfcffe55cf4499f98a119111ffffff11890055c545ffffffff8f00f1",
  "b10fffffff51810fffffff118102f181faffffff13810113a10055c54c11820091f200f1920057ce44ffff",
  "ff55c644ffffffff9f11999a89ffffff538200g12/51822ag12/13a20033f22ag108/11880091f8f0119b1",
  "157ccf411880055fc44ffffffffaf0055dc45ffffff73aa22ffffff11a80051880affffff13f80f13a8003",
  "3aa2a"]

/-- Packed bitset 24 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask24 : Nat := sunMask% [
  "g117/dedfff766fffffffffdffffcf75g15/d7g10/df6g15/77fffffffffe767fff7f7ffcf7cg108/5ff5f",
  "5dff6f55ff4e4ffffff55fd75g33/474g25/7fef7f7fff6ffffff7fdf75d5f4655ffc6cg12/ddfcfdg42/7",
  "7f77g11/eff7f6f6f7ff7g111/9fffbbffef3ffff7ffffff7fdff7ffcg17/dffdg24/7g13/afeg13/1f9ff",
  "191fff17ffff6g14/effdg12/199g10/1bg29/effffbaff6f7cffffffdfdfdfee9fffcf8fffffff9fbfdg1",
  "9/9f9fdfffffffffeeg28/bebfffffffbffeaff95bdfff62g15/9dfdg21/1fffffffff7b06eg15/9ffffff",
  "fff7fa2ff7b7fff7ff2cg108/1f9ffffffff3ffffefffffff5fdfff5fdf75g24/dfff65g16/7fffffffbfb",
  "febg15/dfdfff627dff6e4ffffff59f93dg18/59ff35ffffffd1f824g12/71f13g10/e67f3f3f7dbffag10",
  "9/3ffbfff5fc7f1ff67g13/7fe6g15/ddf7fffffffddf8g15/3ff3g14/7efffd7ff7f3fbb3fbffe3g13/13",
  "b93f77fdg15/b9d3g25/73ff3g14/3bffffb9faf3ff93b9ffd3fbfff7affffff7bdg21/19fd3ffffffff3b",
  "d39g12/5ffd7ffffffffbebbff3effedf8f38g12/5fff7fffffff7ffff7g18/7ff777ffffff7ff7f7g12/d",
  "g15/7fffffffdfffff3ff3ffbff7bg22/77g13/7g14/3fbg12/77fb3bffffffbff73fffffffbfffbffffff",
  "f91f5ff9g11/ddddffd5c4g14/99d3g27/9f1fffffffff7f6fffbebfff7cfff3fbf3ffbg16/3fbf3g19/7f",
  "ff7fffffff73bg15/73ff3g15/effff3afffdfffffdffcefffffeg10/9ffdfecg57/beafffbeaffdg224/5",
  "75f3f77ffff773g13/dfdg45/bf33bfffffffff3f3f3f3f7ffffbdg108/7ffff7ffffff7ff5f1ffffffddd",
  "9ff55c5f5g14/b3ffffffff77bbg15/df5fbg15/7f6f7eg219/1ff9f5f1fcf33ffff3fffffffff9fd7dfcf",
  "5g12/5ffdfdffffff73faf2g25/3fafffbfafef7fffe"]

/-- Packed bitset 25 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask25 : Nat := sunMask% [
  "g117/dffffffeefffffffffdg35/dfeg33/7fffffffeg223/5f5fffffcg15/dg65/7f6fef7g335/dffffff",
  "fdg47/eeg38/bfffffff7bffff7bg16/dg35/0g17/bg17/7fffffffeg124/eg47/eg68/9fbg33/dfbfeg15",
  "/bg15/bfbfffbg115/bfffffdfffff6g47/cg34/eg12/bbfffffbg14/7fbbg53/bg14/7g19/dbffffffaff",
  "fffffbg35/7fdbbg15/dg15/3effefffffag63/7g47/3g59/3fbg15/bbbg49/dfdg69/bg14/bffbg74/bg2",
  "0/3g20/eg10/9g69/beg228/7fff3f7fffff7fbg63/bbbg13/3f3g131/7fffffffffdf9g33/7fbg17/dg17",
  "/7fef7g328/"]

/-- Packed bitset 26 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask26 : Nat := sunMask% [
  "g119/dg23/dg27/dg152/dffdfddg17/ddfffdg33/cfcg35/eg229/bg100/dffffb9ffff9g23/dg183/dfd",
  "ffffag16/dfdg33/8eg16/bg25/cg108/bg15/eg18/dg28/edg47/dffffbfdffffdffffffd9fbbdg31/dff",
  "fcg16/bg14/bfbffdbg112/bffbfffdg53/df9g44/bfffbfbg17/9bf9bg85/bfffbfbffffafffffffbg35/",
  "bffbbg31/bfffffffffag12/dg65/dg23/dffffffffbg59/bfbg15/bbbg48/ddfdffddfcg47/9g15/bfbg1",
  "2/bffbg16/bg36/bg20/bg20/bffffdfffffdfffefffffeg10/9fffffcg65/effdg224/dfdfbg23/dfdg47",
  "/bg15/bfbfffffffdg125/dfffffffff9g35/bg17/dfbg17/eg330/"]

/-- Packed bitset 27 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask27 : Nat := sunMask% [
  "g117/dffffffeeg45/dfeg41/eg434/bg107/bg14/eg44/bg35/affeg13/dg17/bfbg35/eg39/bfffeg10/",
  "bg15/bg35/b8feg15/bg16/bg119/bg13/eg101/bfffffeeg45/bfeg16/bg14/bfbfffbg115/bfffffdg53",
  "/dg34/eg12/bbfffffbg86/bfffffbffffffffbbffffbffffffafffffffbg35/bbffbg31/bffffffbffag1",
  "11/bg59/bfbg15/bbbg121/bg12/bfbffbg18/bg34/bbg19/bg20/bbg19/eg10/bg69/beg242/bg63/bfbg",
  "13/bfbg133/bg83/eg330/"]

/-- Packed bitset 28 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask28 : Nat := sunMask% [
  "g171/dg152/dffdffdg56/cfeg35/eg228/bfffffbg19/eg75/bfbffffdfffffffffeg14/eg28/9g36/aff",
  "effeg20/bg85/bfffbg216/9fbffffffffbg18/dg80/dffffffbg50/9f8beg13/9ffbg20/bffbg109/bffb",
  "g28/eg30/9g34/efffffffffbfffbfbg90/bbffffbbfffffffff9fffbfbffffeg43/bffbg13/dg18/bffff",
  "dfafbeg78/dg23/dfffffbffbffbfffbg52/bfbg15/bbbg18/bfffbffffffffbg22/ddecg63/befffffeff",
  "fffbfbffbg53/bg17/bffbg20/bbfffdfffffdg23/dffdg63/beag227/dg27/dfdg47/bg15/bfbffffffbg",
  "141/eg30/bg37/effeg219/bff9fffbfffbbffffbg13/dfcg27/bfafag31/bfafefffffe"]

/-- Packed bitset 29 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask29 : Nat := sunMask% [
  "g119/dg23/dg11/dg15/dfdg27/dg13/dg108/dffdfddffffdg12/ddfffdfdfffdg27/cfcfffffffdffffd",
  "g14/dfdffffeeg228/9bffeg15/effeffeffdffffffffefecbbbg21/bbffeg21/effeffffffbfbbfbb9fff",
  "9fffffeffffffbdadfcffedfdffffffffeffcbbbbg21/9adg21/bafffffag327/9fffffbfffffffffeffff",
  "fffdfffffdg41/bg17/bg15/effffdfdg11/dffffffdffcfefffeg12/ecg16/ecffffffdffdeg16/dfdfff",
  "fffdfffecg111/dfffdg24/eg11/eg16/df9g15/bg18/efffbbefffbfffbfbg42/bbfbg20/bbfaffffeg15",
  "/bbfff9bbfafffffff9fffb9ffbfbaffffffffeg20/dbbffbbfffffff9ffb9g12/dffffeg11/dfbbfbfdfa",
  "fb8bffbfbg20/bbg23/bfbg18/9fbfffdffbfbffffffbfbbffffffffdfffbf9ff9ff9fffag22/eg27/df8e",
  "ag10/effffbbaffffffbff9bfffffeeffffaffffffffbffffffbfffffffffddecffddecg15/bfbffffffff",
  "fbfaffffffffd9fffffbf8g11/dfffbebfffbafffffffbfbbg18/efbeg31/bffbfffffffbbfffffbffbg15",
  "/effffbefbfdffdfddfffffffffb8ffffffffecfefffdfdg11/dg26/edbg14/bf9bbffffffdffffcg221/d",
  "ffffffffbfbg14/dfdg27/9f9bdfffffff9bdbffbfbg11/9bdfbbbbfffbfbdg125/dffffffffa9ffffeg17",
  "/bg12/bg17/dfag17/effeffcg216/bffdfdg11/bfffffffffcfcfdfcfdg27/efaffffffbdfdg23/efefff",
  "ffe"]

/-- Packed bitset 30 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask30 : Nat := sunMask% [
  "g119/dg23/dg27/dg43/dg108/dffdfddffffdg12/ddfffdfdfffdg27/cfcg27/dfdfffffeg229/bffeg62",
  "/bg27/eg438/9g15/efffffffdfffffdg41/bg52/dffffffdffdg37/cg27/dfdffffffdg120/dg53/df9g3",
  "8/bbffffbfffbfbg69/bg25/9bffefffffffbfffbffffffag43/bffbg32/bfffffffffag78/dg23/dfffff",
  "bffbg59/bfbg15/bbbfffffffffbbg37/ddfdffddfcg27/bfafffffffffbfffffff9g11/dfffbfbg12/bfb",
  "bg20/bg32/bg11/bffffffffbg20/bffffdfffffdfffffffffbg10/dfffffdg42/bg16/9ffffffffdg226/",
  "dg10/bg14/dfdg39/bffbffffbg15/bfbfffffffdg125/dfffffffffbg35/bg19/bg17/eg330/"]

/-- Packed bitset 31 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask31 : Nat := sunMask% [
  "g119/dg23/dg27/dg29/dg122/dffdfddffffdg19/dfffdg27/cfcg12/dg14/dfdfffffeg228/bg25/effd",
  "g36/bg25/effeffffffbfbbffb9fff9fffffeg15/dfdg12/bbbg22/bag22/bafffffag327/9g29/dg41/bg",
  "38/dfdg59/cg27/dfdg152/eg30/9g34/efffffffffbfffbfbg42/bbfbg20/bffbffffeg15/bbffffbg10/",
  "9fffbdfffffag43/bffb9g12/dffffeg11/dffffffffafbg79/dg29/bffbffbfffbg52/bfag15/bbag10/b",
  "ffffffeffffbffffffffbg22/ddecg15/bfbfffffffffbfefffffffffbfffffbf8g11/dfffbeffffbaffff",
  "fffbfbbg53/bg11/bfffffbffbg15/effffbefffdfffffdfffffffffbg16/dg40/efbg14/bf9bg234/dg10",
  "/bg14/dfdg27/9f9bdfffffffbffbffffbg11/bbffbfbffffffbg126/dg45/bg37/effeg219/bffdfdg11/",
  "bg15/eg29/efag33/efeffffff"]

/-- Packed bitset 32 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask32 : Nat := sunMask% [
  "g119/dg35/dg15/dfdg150/dffdfddffffdg23/dg27/dfdfffffffdg19/dfdg234/9g28/dg11/dg24/bg46",
  "7/9fffffbg23/dg41/bg258/dg53/dfdg158/dffffdg35/dg47/dg12/bffbfbg20/bg56/bg27/bffbfffbg",
  "70/bbbfffffffffbbg11/bg25/ddffffdffdg38/d9fffffbf9g11/dfffbfffffbbfffffffffbg65/bfffff",
  "ffffbg30/dg10/bdfffffffffdfffffdfdg40/bg16/9bbg233/dffffffffbg18/dg27/dfdfdfffffff9bff",
  "ffffbg11/bfffbfbg143/bg296/bffdfdg21/dfdg78/"]

/-- Packed bitset 33 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask33 : Nat := sunMask% [
  "g109/dfbfbfdfffffffffag43/dfffafffffffffbg17/bfbfffffefff9fag108/ddffffdfffffdg50/eg14",
  "/ddfcg248/bfffbfbfffbg15/eg11/effeg24/bffffefffffeg10/bfdfefbebfaffe99bbfffdfffffffffe",
  "g14/ecg10/effebbbfbg21/eag20/dfacbeffafbadfffffdbfffbdfffbag26/effefbbbbbffffffdfaag10",
  "/eafag14/bbbbfffffffbeabafdfffff9ffbg21/ecg10/eg16/9aafeg13/9f8fffffffffbfbbffbbfffffe",
  "efeg108/dg32/eg26/dffeg17/eg10/bfffffbeffffbeg12/bfbfffbeg12/dg18/bfbbfffffffdffag15/9",
  "ffbg14/bfbbfbbf8bg109/9ffbffffffff9g19/eg11/eg15/dfebg32/dfedffdfedffbbbbbfbfffbg19/dg",
  "18/bbbbg22/afffffeg14/dbbfff9bbfbfb9bfbf99ffbfbfffbeg26/effeg13/bbfffffffffbfeffeddfff",
  "efffffffbbfbfffffffdbbfbg13/dg31/effeg30/dffffeg18/dg11/bfffbfbffffbg15/eg29/afaffffff",
  "fffefefffabaffffffbfffbbfffffebffabfffffff99ffff9g17/dfecg14/bbbbg45/befff9ba8ffbbbfbf",
  "99ffbg40/bbfffffffd9bbffffffffbffbfff9fdbg13/dff9fffbbdffdfffffdfffffffffbg57/eag15/bb",
  "bffffa8bfffeg112/dfffff9ffbfffffbg32/bg29/dg14/bffbffbffffffff9bfbbfffffbfffffeg14/ecg",
  "27/9aafeffffffffeafff9f8faffffffffbbbbfbaafeffa9bag120/9ffffbg12/dfedg26/ddabffffffffb",
  "feffag20/adbeffeg219/9bfbff99fffbbffffbg15/cg13/eg13/bfafafffffffffbfag12/bbffffdbf8fe",
  "fbfefa"]

/-- Packed bitset 34 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask34 : Nat := sunMask% [
  "g125/eg47/eg35/efffffeg438/bfffffbg81/bg13/bfbffffdfffffffffeg30/bbbg47/affeffbffbg11/",
  "bfffffag31/bfbbg10/eg39/bfffag10/bg51/bafeg15/bg11/bffffbg117/dg32/eg26/dg37/beg18/bff",
  "ffffeg31/bffbfffffffdffag15/bffbg14/bfbffffffbg109/bffbffffffff9g50/bg34/eg12/bbfffffb",
  "g38/bg47/bffffdbffbfbfbfbf99ffbfbffffeg43/bbg15/dg12/bffbffffffffbbg15/dg65/dg23/dg15/",
  "bg52/bfbg15/bbbg10/bg19/9bffff9g35/bbfbg45/bg10/bfbfbffbg53/bg20/bg20/bbfffdfffffdg84/",
  "bfbffffeg227/bfbbg55/9bbg15/bf9fbffffffffbbfffbfbffffbfbbg125/bg15/dg67/eg222/9ffbfff9",
  "fffbbffffbg15/dg27/bfbfbg25/bfffffbfbffffffff"]

/-- Packed bitset 35 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask35 : Nat := sunMask% [
  "g324/dfffffdg56/eg14/dg251/bg25/eg11/effeg24/bg10/eg17/effffffbfbbfffdfffffffffeg14/ed",
  "g10/effebbbg23/ebg25/effag20/ag29/efbffbg24/ag17/bfffffffbffbg11/bg21/ecg10/eg16/dfag1",
  "7/8g11/bbfffffffffeg111/dg32/eg47/eg36/bg19/dg21/bg10/ag15/9ffbg20/bffbg109/bffbffffff",
  "ffbg19/eg11/eg18/bg40/efffbfbfbfbg42/bbfbg28/eg15/bfffffbffffbfbfbf9fffbfbffffeg26/eff",
  "eg13/bg16/dffffefffffffbffbffffffffbbfbg13/dg65/dg35/bfffbg54/eg11/efffbbaffffffbfffbf",
  "fffffeffffbffffffffbffffdg17/dfecg15/bfbg45/bffffffefffffbfbfbbg53/bg17/bffbg20/bbfffd",
  "fffffdg67/eag15/bfbfffffag257/dg27/9fbg11/bfffff9fbfffffffffbbbg137/bg59/bg246/bffbffb",
  "bfffbbffffbg15/dg13/eg13/bfafafffffffffbfag12/bbfffffbfafefbffff"]

/-- Packed bitset 36 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask36 : Nat := sunMask% [
  "g111/bfbfdfffffffffbg43/dfffbg29/bfffffffff9g110/dfffffdfffffdg65/dffdg350/bffbg104/df",
  "ffffdfffffdffffbg31/bfbbbffffffdffbg41/bbg11/bg70/bg11/bbg121/dg167/dg155/9ffbffffffff",
  "9g50/bg46/bbffffffbg19/dg18/bbbbg44/bg10/bfbfbfbbffbg50/bbg28/bbfbfffffffffbg15/dg65/d",
  "g35/bfffbfbffffbg45/bfbg15/bbbffffffbfffbbg18/9fffff9g35/bffbg53/dffffbfbfdg45/bffffff",
  "fdbg20/bg21/bfffdfffffdg93/bg451/dg20/dg290/9ffbff9dffffbg20/dg27/bfbg26/bbfffffbfbfff",
  "fffff"]

/-- Packed bitset 37 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask37 : Nat := sunMask% [
  "g109/dfffffdg53/dg154/ddffffdg323/bg25/eg11/effeg35/eg17/effffffb9g15/eg29/ebfffbg46/d",
  "beg22/bag29/efbfbbbfffffffffbg30/bg10/ebffdfffffdffbg22/cg27/9ebfeg13/9f8fffffffffbfbb",
  "fffffffffeeg110/dg32/eg47/eg36/bg19/dg18/bfbg11/bg15/dg26/bg109/9ffbffffffff9g19/eg11/",
  "eg17/ebg35/dffffeffffbbfbg25/dg18/bbfbg28/eg15/bg10/bbbfbfbbffbfffffbeg29/eg13/bg29/bb",
  "fbfffffffffbfbg79/dffffeg30/bfffbg54/eg24/bfffbffffffeg18/dg17/dfecg17/bg52/aeffffbfbf",
  "9bg43/bbffffffffbg17/bfdbg16/dffffbfffdfffffdfffffffffbg57/eeg15/bfbfffff8ffffeg112/df",
  "fffffffbfffffbg32/bg44/bg14/dg15/eg14/ecg27/9ebfeffffffffeefffff8faffffffffbbbbfffffff",
  "feg123/dg50/bg35/dg224/bffbffffffffbg20/dg13/eg15/bg26/bffffffff8fefffeff"]

/-- Packed bitset 38 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask38 : Nat := sunMask% [
  "g109/dfffffdffdg10/dg12/dg11/dg14/dfdfffffffffdffdg16/dffffffdfffffdg109/ddfdffdg10/eg",
  "16/dg28/ddefffffffdffdfffffdg10/ddffffffeg115/9b9bbfbffbbg39/bbbg11/affffffddfcdffdf8f",
  "ag17/effad9fffffff9g10/edfeffeffffffffeg11/affebfbg21/bg10/eg17/effafffb9bffff9ffbbfff",
  "ffeffeffefffffffffdg10/affebbbg21/bde9bg20/bffbaffag13/dfffff9afffffeg22/defbffbbg10/d",
  "g11/dffffffeg10/bbfffffffbff9ffdfdfff9ff9fffffffffeffeffffffffecdfffffffffafdg14/9f9de",
  "g13/9fffefffffffbfbbfffffffffeeg110/9ffdffbfffffffbg15/dffeg10/eg18/dg11/dfffffcg11/dg",
  "10/eefffffdffffffbbfffffffffcg29/bbbfffffff9f9feg10/bfddfffeg19/bfcbg109/9ff9ffffffff9",
  "fffffdffdg10/eg11/eg18/9g40/edffbbffbfbg11/dffeg12/dg14/bffbg23/9fdffeg15/bfffffbffdff",
  "dffffdg10/eg26/effeg13/dg21/eg24/bff9fbffffffffbfdfffeefeg20/bfdbg24/9ff9ffdff8fafffff",
  "fbff9dbfffadaffffdfffffffbfffbg40/bfbg22/bffffbbaffffffbfffbffffffaffffbffffffffbffffd",
  "ffffffffeffffffffdfecg15/bfbfffffffffbfdffffffffddfffffbf8g11/dfffbfffffbacffffbfbf9bg",
  "10/dg42/bfffeffffff9fffdffbffbg17/defbafffdfffffdfffdfdfff9afffffeffffffdffddg12/bg13/",
  "bf9daffffffffe89g14/bb99bfffafaffecg219/dffffffff9g21/eddg11/dffbfbfffffffff9f9fffffff",
  "ffde99ffff9dbffffffffbbbbfbfbbbffefdg116/dffdbffbf9bg43/df9dg11/bg16/99bffffdffffddg21",
  "7/bfb9fbfffffbbfbfdbdfecfefffffffffddg11/dag15/bg10/ebg18/dffffafeffaeff"]

/-- Packed bitset 39 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask39 : Nat := sunMask% [
  "g171/dg29/dg122/dffdffdg56/dg29/dg236/bg25/eg11/effeg24/bg10/eg17/effffffbfbg14/eg15/d",
  "g10/effebbbg23/ebg25/effag19/bag29/efbffbg30/eg11/bfffffffbffbg217/9ffdffbg26/eg47/cg1",
  "1/dg10/effffffdg61/eg12/dg137/bff9g28/eg11/eg18/9g40/efffbfffbfbg42/bffbg28/eg15/bffff",
  "fbg10/dg10/eg26/effeg13/dg21/eg102/dffffeg30/bfffbg70/bbaffffffbfffbffffffeffffbffffff",
  "ffbg22/dfecg15/bfbg41/dfffbfffffbafffffffbfbbg53/bfffeffffffbffffffbffbg18/efbefffdfff",
  "ffdfffffffffbg13/dffdg40/eabg14/bf9bffffbg256/edg27/9f9g10/ebfffff9g10/bbg10/eg174/bg2",
  "60/bffdffffffffbffffbg15/dg13/eg51/efeffffff"]

/-- Packed bitset 40 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask40 : Nat := sunMask% [
  "g118/dg23/dg11/dg16/dg12/dg16/dffffffdg115/dffdffdg27/dg28/ddffffffffdffdfffffdg10/ddg",
  "235/9g37/bg27/bg467/9ffdffbfffffffbg15/dg32/dg17/dg11/dg230/bff9g59/dg158/dg54/dg46/bf",
  "fbfbffffffffbg29/bffbg24/9ffbffdffbfbffffffbffbdffffbg14/bfffbg70/bbbffffffbfffbg11/bf",
  "fffffffbg22/dffdg15/bfbg11/dffffffffddfffffbf9g11/dfffbfffffbbfffffffff9g65/9fffdfffff",
  "bg17/dg17/dfffff9bg15/ddg12/bg27/99g16/99bg261/dg15/bfbfffffffffdfdfffffffffdf9fffff9g",
  "10/bbfffbfbg126/dbffbfdg78/bffffdg223/bffdg13/bg90/"]

/-- Packed bitset 41 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask41 : Nat := sunMask% [
  "g109/dg59/dg31/dg122/dfffffdg66/dg19/dg123/9bbbbfbffbbg39/bbbg11/affffffddfcfffdf8fbg1",
  "7/effafbfffffffbg25/eg11/ag27/bg31/afffb9bg14/eg26/bffebfbg24/bbg23/beffbg19/bag29/efb",
  "ffbbg29/eg10/bbfffffffbffbffdffffffffbg22/cg27/9fbfeg13/9g11/bfbbfffffffffeeg110/bffff",
  "fbg26/eg10/eg36/eg11/dg10/eg13/bbg41/bg22/bfddg23/bffbg109/9ffbg28/eg11/eg18/bg40/efff",
  "fbffbg44/bffbg25/dffeg15/bg27/eg26/effeg35/eg96/dfffffdffffeg17/eg12/bfffbg65/bg13/bff",
  "fbffffffeffffbg31/dfecg17/bg29/eg11/dg10/aeffffbfbf9bg53/bg10/9ffffffbffbg20/bafffdfff",
  "ffdfffffffffbg44/bfbg10/ecbg14/bf9bffffaffffeg220/dg30/edg15/bg11/9fbfffffffffde9fffff",
  "9fbffffffffbbfbffffffffeg174/bg29/9bg229/bfbg30/dg13/eg15/bg10/ebg23/efeffaeff"]

/-- Packed bitset 42 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask42 : Nat := sunMask% [
  "g129/dg194/dffdffdg66/dffdfffffdg134/9f9fbfbffbbg39/bbbg18/dffddg37/bg37/bfffbfbg21/bg",
  "35/bbg42/bfffbfbg21/bffbbg23/bbg330/bffdffbfffffffbg66/dg242/dff9g17/dg120/dg43/dg30/d",
  "ffffdg101/bffdg10/bfdg27/bg27/9ffdfffffdffffffffbg23/bfffbg65/bffffbbbg10/bffffffbg36/",
  "dffdg17/bg29/dg32/9bg64/9fffdffbffbg17/dfffffffdfffffdfffdfffff9bg12/dffddg12/bg27/d9g",
  "16/bbbfffbfbg255/dg15/bg25/9fffff9fbffffffffbbfbfbfbfbg124/dfffbf9g59/bg17/bfffffdg226",
  "/dg17/dg53/bg32/"]

/-- Packed bitset 43 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask43 : Nat := sunMask% [
  "88af889bf999ffffffa8f8c8ffffff89b888fffaa898a8889db9999bb9b998aaa8ffffffceedcd8ff9888f",
  "aca888fc8c99f9f9ffffffaffa88bff999affaaafff8daffffffafff88fff8afaff888aff988bff999afff",
  "a8ffffffeffcccfff988aff8e8fff888affff8fff8889889c8ffffff98cac8b8ffc8ffffffb89ec8fcf8f8",
  "9898f8fa89c89999d9988fe8ffffffdccccc9f89c89a88f898a8d899c8f8fcf8dc98f88f99f99f98c88ff8",
  "f8cg14/8f8afbaaaafd889cfdddddfb88aafffffffdccccfdfcdcf9d99bfd8e88f98cffffcf88g109/8f88",
  "8fbffbbfafd88feffcefffffff8f988ffffaaf8f888fffc98fdfdddf9ffaafffffffcfcdcf8f89af8f88af",
  "cfeccfafeafffff88g109/99b9fdffffffc8f8f8acf8f8ffffff88fff8ffffff88f8f8ffffff99b9f9aafa",
  "faffffffeffefe8fb9f888b8f888b9f888f8f8fcf9f8888fa8ddffdd9ccf88fbfffbffffff889f88f8ffa8",
  "8f8f88888fc8ffffff8a8ff8g12/efcfeccddfedabafaa88eff8fcff889c8a889ffb998cca8fbcfaf8ffff",
  "ff8c9e88fcfaea8efa98ffffff9fbb99aeaeaaffffffdddfdd8f8bfc8c8aa8ffffff8ccff9fffa98c8f9af",
  "ffffff89f88faafaefffffff99f99ffafaff88f8cf88f98ff9fd9f88faaffffffffdfddfafffaf88f8efff",
  "ffffc8f8fffdfaffffffff99ffb9aaffaaa8ffe8ffffffaaffaaf8ffa9ccffec98ffa899ffb9ccfffdffff",
  "ffdcffeeffffa899ffb9f8ffa8ccfffffeffaaccecdcdffdfdffecccfcfcccffffffccfcccffffffddeccc",
  "cceddfdfffddg12/ddfdddcffdccffffffccecccceecfcfdfcccaffafabbfbbbaafaaafafaebffffffeafa",
  "fafbfbbbaafaeaaefbbabfffbbaaffaafffffffffeefaffbaafafaaaffffffaafafafffaba89e98affffff",
  "88e98ea8f9fafffffffcfb8af8f9aa88e9fa8ae9dab9f9dbf8ebaaffffffccedce8ffbaaf8ebab8fe9fa88",
  "effafcff8a88a8ff99ff998fc8f8a8f8c8ffffff889888f8f8f8889888888988dfdfdd8f8aa8ffffffcccc",
  "cccfcdcca88fa8ffffff8cc8fffcf888aafabeffffffabeabaaafafaffffffaabbbafafabaaaaebaffffff",
  "bbbbbbfbbbbbffffffeeeefebfabbaaaaababaafbafffffffefebbfc8f88fdf999fcc8c8fcf8c8fffffffc",
  "9c88fff8affc88f8fc89c8fdd999fe8fa8ffffffffdddfff8b88fe88acfeaaaafcc8f8fcf888g12/e8c8f8",
  "e8fcd8fffffffcd8faffffffeac888eac989f9d99be8caa8ffffffeccdccefcf88e8cca8eff888e8c8f8fe",
  "ffaaaffc889ff9998ff8a8fff9d9ffffff9ff999fffabacff8889ff9989fff998ffff8g12/8ff9888ff8a8",
  "aff8889ff8f8fff9999bf999dffddd8be888eaf8c8ffffff8a988ffaf8a88b9988fa8b889b999d8acaa8ff",
  "ffffcecccc8f8d898ac8a88ae8888ec8f8fffa888b98ffdbfbffabfaffbg20/8ff8b99ff8b99ff9b99ff9b",
  "bbffffffffefdcff8f9dffcb99fffffcffffdffffff8ff8f8888ddfdfd88ef88a8ffd8ffffff88988ff8f9",
  "f8888f88889fcc999999baeaaaffffffecccfc9fc9f8f888a8f8a88f88caf8feffaac88f88fbffbbccef88",
  "g12/c89f88f8fff8c88f88c8cf88d9bf99c8cfa8ffffffeccfcccf8f88db9fb9c8af8feaeffafcff8cg110",
  "/8c88fff999ffeaaafffbd9ffffffff988cfff8a8ff88a8ffcdceff9999ff8ab8ffffffffcdccff8989ff8",
  "ab8ffa8f8ffc8f8fff888g108/cac8889bf999ceccccaafcc8ffffff8bb8a8faf8a8eaaaaa8a89889b99f9",
  "8a8aa8ffffffcecccf8fcd88aa98a88aff888acaf8fef888fcf8f8f9f9f9f8f8faf8f8f8ffffffffd8f8f8",
  "f8f8f8c8f8fcd9f8f9d9fff8eaf8fffffffcccfcffc9f8fac8f8f8e8f8ffc8f8fcf8f8a889889df99fa8d9",
  "88acf9ccffffff8899f8f8f9af88a99cccffdcbbbbbbcccfedffffffcccdfc8f8d88ccdfec88b99898c9fc",
  "fcf9a8"]

/-- Packed bitset 44 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask44 : Nat := sunMask% [
  "88af8899f999ffffffa8f8c8ffffff89b888fffaa898a88899b99999b9b998aaa8ffffffccedcd8ff9888f",
  "a8a888f88899f9f9ffffffaffa88bff999affaaafff8daffffffafff88fff8afaff888aff988bff999afff",
  "a8ffffffeffcccfff988aff8a8fff888affff8fff8889889c8ffffff98cac8b8ffc8ffffff989ac8f8f8f8",
  "9898f8f889c89999d9988fe8ffffffdccccc9f89c89888f898a8d899c8f8fcf8d898f88f99f99f98c88ff8",
  "f8cg14/8f8afbaaaaf98898fdddddf988aafffffffdccccfdfcdcf9999bf98a88f98cffffcf88g109/8f88",
  "8fbffbbf8fd88feffcefffffff8f988ffffaaf8f888fff898fdfdddf9ffaafffffffcfcdcf8f89af8f88af",
  "cfeccfafeafffff88g109/99b9f9ffffff88f8f8a8f8f8ffffff88fff8ffffff88b8f8ffffff99b9f9aaba",
  "faffffffeffefe8fb9f888b8f888b9f888f8f8fcf9f8888fa8ddffdd98cf88fbfffbffffff889f88f8ffa8",
  "8f8f88888f88ffffff888ff8g12/cfcfeccddfedabafaa88eff8fcff889c8a889ffb998cca8fbcfaf8ffff",
  "ff8c9a88fcfaaa8cfa98ffffff9dbb99aeaaaaffffffdddfdd8f8bf88c8aa8ffffff8ccff9fffa9888f9af",
  "ffffff89f88faafaefffffff99f99ffafaff88f88f88f98ff9f99f88faafffffffddfddfaffbaf88f8afff",
  "ffff88f8fffdfaffffffff99ffb9aaffaaa8ffe8ffffffaaffaaf8ffa9ccffec98ffa899ffb9ccfffdffff",
  "ffdcffeeffffa899ffb9f8ffa888fffffeffaaccecdcddfdfdffecccfcfcccffffffccfcccffffffddeccc",
  "cceddfdfffddg12/ddfdddcffdccffffffccecccccecfcfdfcccaffafabbfbbbaafaaafafaebffffffaafa",
  "fafbfbbbaafaaaaafbbabbffbbaaffaafffffffffeefaffbaafafaaaffffffaafafafffaba89e98affffff",
  "88e98aa8f9fafffffff8fb8af8f9aa88e9fa88e99a99f99bf8ebaaffffffccedce8ffbaaf8ebab8fe9fa88",
  "effafcfb8a8888ff99ff998fc8f8a8f8c8ffffff889888f8f8f8889888888988dddfdd8f8aa8ffffffcccc",
  "cccfcdcc888fa8ffffff88c8fffcf888aafabaffffffabeabaaafafaffffffaabbbafafabaaaaabaffffff",
  "bbbbbbfbbbbbffffffeeeefebfabbaaaaababaafbafffffffefabbfc8f88fdf999fcc888fcf8c8fffffffc",
  "9888fff8affc88f8fc8988fd9999fc8fa8fffffffddddfff8b88fc88a8feaaaafcc8f8fcf888g12/e8c8f8",
  "e8f8d8fffffff8d8faffffffe8c888e8c989f9d99be8caa8ffffffeccdccefcf88e8c8a8eff888e8c8f8fe",
  "ffaa8ff8889ff9998ff8a8fff9d9ffffff9ff999fffaba8ff8889ff9989fff998ffff8g12/8ff9888ff8a8",
  "8ff8889ff8f8fff9999bf999dffddd8bc888aaf8c8ffffff8a988ffaf8a88b9988fa8b889b99998a8aa8ff",
  "ffffcecccc8f89898a88a88aa8888ac8f8fffa888b98ff9bfbffabfaffbg18/bf8ff8b99ff8b99ff9b99ff",
  "9bbbffffffffcfdcff8f99ff8b99fffffcfffbdffffff8ff8f8888ddfdfd88cf88a8ffd8ffffff88988ff8",
  "f9f8888f88889f88999999baaaaaffffffccccfc9f89f8f888a8f8a88f88caf8feffaac88f88fbffbbc8cf",
  "88g12/c89f88f8fff8c88f88c88f88d9bf99c88fa8ffffffcccfcccf8f88d99fb9c8af8feaeffafcff88g1",
  "10/8888fff999ffeaaafffbd9ffffffff9888fff8a8ff88a8ffcdceff9999ff8ab8ffffffffcdccff8989f",
  "f8ab8ffa8f8ffc8f8fff888g108/8a88889bf999ceccccaaf8c8ffffff8b98a8faf8a8aaaaaa8a89889b99",
  "f98a8aa8ffffffcecccf8f89888a98a88aff888acaf8fef888f8f8f8f9f9f9f8f8faf8f8f8ffffffffd8f8",
  "f8f8f8f8c8f8f8d9f8f9d9fff8eaf8fffffffcccfcffc9f8f8c8f8f8e8f8ffc8f8fcf8f888898899f99f88",
  "d988a8f9c8ffffff8899f8f8f9af88a998ccffdcbbbbbbcccfedffffffcccdfc8f8988ccdfec88b99898c9",
  "f8fcf9a8"]

/-- Packed bitset 45 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask45 : Nat := sunMask% [
  "fffffffffdg20/cdfcfeg25/eeefeg12/cffdceefeeefeffeeeg47/eg12/effffeg29/eeffffefffffeeg4",
  "2/dffeg17/efdfddfffeeg15/dffdfffeefffffeg10/dfdg447/dfdg14/effffeg19/dfdfffffffeg12/ef",
  "fdfefffefeffffffeffefefffffefffffffdffffddffdg13/edfffeg13/cffeefffffffeeffeg16/eeg12/",
  "efeffefcffeeg12/ddffdg13/ddg29/eeefeg12/efeffeg12/eg23/ddfddg13/ddfdg21/dfffffefeg14/e",
  "fffeg20/dg11/dg22/eg23/ddfffffeg29/eg11/eg13/dg20/cdfdeeg13/cfdg26/cffdeefffffffeffeff",
  "ffffefffdeeg33/eg15/eg35/efeeg67/effffeffffffffeg19/eeffffffefeffeg10/eeg30/cdffeg13/c",
  "effefdg23/efefeg13/efeg124/dfffffdg17/dfeeg14/cffeffddffffeg18/cfcffffffffeeeeffffefff",
  "cffeg36/eg12/eeffeffffffffeeffeg18/eefffeffffffefeffefeffeefffffffffdffdffdg17/dg14/df",
  "fdffdg23/cfffcg10/eeg10/dg18/dg32/effffffdffffeeg17/cfffffeg11/eg63/dffdg20/cffdffefff",
  "fffffeg11/cfffffffffdfdg23/ceg14/cfffefdfdfffefefeg27/eeffffefefefffeg225/dg23/eeg16/d",
  "ffffddg29/eg17/ceg118/dfffffddg31/eeffeffffffffeeefeg14/cdfeffffffeeffeeefeefefefeeeff",
  "fffffdfdfffdg19/cfeg13/efffffdddfffffefeg14/cdfefffefefeeefefffffffefcfefffffffffdg20/",
  "cffdg14/ccg11/eeg15/cfcdffeeffffeg12/effff"]

/-- Packed bitset 46 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask46 : Nat := sunMask% [
  "g143/eg17/eg110/dg538/dg59/dfffffdffdg14/dfffeg16/eeffffffffeffeg32/effefcfffeg139/dfd",
  "g21/dfffffffeg39/dg11/dg95/eg13/dg21/dfdg17/dg39/eg13/dfeg33/eg53/eg82/eg29/eg46/dffeg",
  "17/eg45/eg124/dg23/dg23/ddg46/dg39/eg16/eg50/efffefffffffffdfffffdg35/dg53/dg18/dg39/d",
  "g156/cg359/eg17/dffffdg30/eg17/cg227/dg23/cfeg27/efeg21/eg17/cfeg108/"]

/-- Packed bitset 47 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask47 : Nat := sunMask% [
  "g143/eg47/eeg10/eeg65/dfdg496/dg16/effffeg19/dfdfffffffeg15/dfffffeffffffffeffefefffff",
  "efffffffdffffddffdg13/edfffeg13/dffeeffffffffeffeg30/effffffcfffeg120/ddffdg13/dffdg21",
  "/dfffffffeg18/eg20/dg58/dg48/eg13/dg20/cdg17/dfdg31/eg21/dfeg85/effeg81/eg75/cdg20/efd",
  "g41/efeg124/dg23/dg17/dffffffdg23/dfdg20/dg39/eg16/eg48/efefffeg12/dg20/dg17/dffdg38/e",
  "eg10/dg58/dg23/dg81/dffdg26/effffffffeg11/cg11/dg23/eg23/dfffffeg29/efffffeg275/dffffd",
  "g48/dg225/dfdg23/cfeg27/efeg17/efffefffeeefefffffffefcfeg108/"]

/-- Packed bitset 48 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask48 : Nat := sunMask% [
  "g204/eg45/eg21/dfffffeg22/eeg18/dg447/dfdg39/dg40/eg131/ddffdg45/eefeg14/effeg54/ddfdg",
  "21/dfffffffeg18/eg79/dg83/ddfdg17/dg31/eg21/dfeg170/eg75/ddg22/dg41/efeg124/dg23/dg24/",
  "dg46/dg39/eg16/eg31/eefffeg13/efffeg12/dg38/dffdg27/eg22/dg58/dg23/efffffeg75/dg29/eg2",
  "0/cg377/dg35/eg17/dg125/ddg98/dfffffdg19/dfeg19/dfffffffefeg14/effefffefeg13/efcfeg108",
  "/"]

/-- Packed bitset 49 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask49 : Nat := sunMask% [
  "g192/eg11/eg45/eg19/dfdffffeeg22/eeg466/dg21/eg19/dfdfffffffeg30/effefefffffeg121/dffd",
  "g44/eeefeg17/eg36/ddffdg13/dffdg21/dfffffffeg18/eg86/eg41/eg34/ddfdeeg13/dfdg30/eeg10/",
  "eg10/deeg161/eg28/eeg22/eg32/dg64/efeg124/dg23/dg24/dffffeg41/cg39/eg16/effffffffefffe",
  "g18/eefffeg13/effeeg12/dg38/dffdg27/eg11/eg10/dg58/dg105/dffdg26/eg20/cg35/deg14/dfffe",
  "fdfffffffefeg27/eeffffffefefffeg267/dfffffdg29/eg17/dg171/eeefeg17/effffffeeffeeefeefe",
  "feffeefffffffdg25/dfeg27/efeg17/efffefeg15/dg32/dg18/dg11/eg46/"]

/-- Packed bitset 50 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask50 : Nat := sunMask% [
  "d9bf9bfbfbbbg18/d9f99bg13/dbbbbfbbfbbddbbfbffffffdffdffdff99bffbfbbffffffd9f9fbg12/bff",
  "99bffffbbg12/bfff9bfffdffffffffbfffbbbfff9bbffffbfffffffffdfffff99bbffffbfffbfbbffffbf",
  "ff99b9f9bdfffffffdfffdg13/bbfffbg14/bfff9b9fdb9fbffbffffffdfdfffdffbfbbfbbfbbfbbfb9bdb",
  "fbfffbdff9fb9ffffd9ff9g25/dfffffffff9b9fffdfddffdbbfffffffffddfffffddfffffbbffbfbbff9d",
  "g333/99bbffffffffddg16/9g23/99bdffbg17/dfb9ffffbbffbbbbff9ff9fffff9fff99fbffdffdfddff9",
  "bg12/d9fffbfdg11/9bffbffffffdffffbg30/d9fffbfdff9bbfbbbbbffbdbbdff9g13/bfff9bfdg18/bbb",
  "bbffffbfffffffddfffffbbg15/ddffbfffb9bddg10/ddffdg13/ddfddg14/dfdfffdfdg15/dfdg20/ddfd",
  "fffdg11/bffbffbffbg17/bg14/bffbfdbffffdg11/dfffffffffbffffffffbffbfdg11/dfffffdffdg20/",
  "ddfdg15/dfdffdg18/dg31/dfffffffffbfbfbffffbbg13/bfbfbg15/bfbffffbbfffffbg15/bfbffffbbf",
  "ffffffbfbfbfffbbf9ffbfbffffff9g26/dffffffffbff9fbbff9fbfffbfbg21/bfbffffff9ffffbffffdf",
  "f9bg28/9g17/9bfffffdfffffbg10/dg12/bg10/ddfffffffffbbffbffffffffbffbbg12/bbffbbg18/bbb",
  "fbbffbffbg16/bbbfbfbbffbfbbg10/bbffdfdffffffffdffdg14/dffdg14/dffffffdddg15/ddffffffdg",
  "14/dfdfffdg17/bfffbg15/bfbg13/bfbbffbfbbbfffbfbg22/bbfffbbbfffbfbfffffbffffff9fff9f9ff",
  "ffbg30/bff9bfdfffdf9ffffbg16/bbbffbfbg11/bfff99b9bffdfdfffdg19/9bff9g14/bbfbf9f9f9f9g1",
  "1/dfdfffdf9f9fbg11/9fdfffffffff9bbbffdbfbffbbg25/dg14/dffdff9fbbg14/dfbdffffbg18/9ffff",
  "dfdffffdffffffdg20/dfdfffffffffdfffffddddg15/ddffffddg16/dg442/bfbbbbbfbfbg18/bbfbbbg1",
  "2/bbbbbbbbbbffbfbbfbg18/bfbbbbfbffbbfffffffffbbbfffffffdfdg23/dfffffdg11/dg23/dfffffdg",
  "23/dffbd9bff9df9g20/99f9fffdg11/dffffbbbbffddg10/ddddffdfddffffffffbbbfff9bd9ffffffff"]

/-- Packed bitset 51 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask51 : Nat := sunMask% [
  "g30/ddfdg15/dg166/dfdfdfffffffdfffdg37/dfdfdg19/dg461/dg11/ddg16/dg23/ddg22/dffdg28/df",
  "fffdffffddffdg14/dg17/dg68/dg97/dg11/ddffdg13/ddfdg15/dfdfffdg47/dg58/dg53/dg29/ddg17/",
  "dfdg53/dg122/dg126/dg17/dg179/dg17/dg17/dffffffdfdg23/dg20/dg118/dfffdfdg38/dffdfffdg4",
  "6/dffdfffffdg23/dg23/dfdg21/dg29/dfffffdg47/dg23/dffdg23/dffffffdffffdffffffdg41/dg22/",
  "dg676/dfffdffdg20/dffdg15/dg31/dg26/"]

/-- Packed bitset 52 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask52 : Nat := sunMask% [
  "d9fffbfbfbg21/dfdg17/bfbffffffddfbfbg15/bfbfffffbffffffdbf9g17/dfbfffffbg35/bg11/bg23/",
  "bfffbfbg11/bg109/9ffdffffffff9g47/dfbg17/dg15/bg334/99fbffffffffddg73/bffbffbff9ffdg18",
  "/dfdfff9bg31/bfffbg11/bg31/bg12/bbbffffbdg70/bg23/bg120/bg71/bg11/bfdg41/ddg17/dfdg164",
  "/9ffbffffffff9g38/dg11/bg23/bffffffffdg12/bbg28/dg17/9bg11/bg23/bg131/dfdffffffffdg17/",
  "dffdg14/dg32/dg38/bfffbg31/bfbg11/bfbg22/bffffffbg18/9fffff9ffffbg33/9g56/9bffdfdfffdg",
  "19/dfffdg14/bffbfffffff9g21/9fbg11/9g11/dfffffdfffffbbg46/9fbbg22/bg25/dffffdffffffdg6",
  "4/dg674/bffbff9df9g21/dfdg15/dg10/ddg16/dffdffffffffbbffff9bf9ffffffff"]

/-- Packed bitset 53 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask53 : Nat := sunMask% [
  "g119/bg18/bffffbg17/bg27/bfbbffffbffffffbffffbfffffbffbbg52/9fffffbg23/bg10/bfffffffbf",
  "ffbffffffffdff9g41/dffffffbg17/dg16/9g347/dg41/dfdg23/dg17/dg116/bfbfbbffffdbfdff9g39/",
  "bffbbffffbg14/bg26/bg12/ddffdg13/dffdg15/dfdfffdg40/ddfdg15/bffffffffbg17/bg14/bffbg29",
  "/bg34/dg20/ddfdg15/dfdg63/bffffffffbg16/bg17/bg29/bffffffbg10/bfffffbg41/dg11/9fffffdg",
  "38/9g12/bbg28/dg24/dg29/bg163/dg14/dffffffdg25/dg16/dg126/9fdg38/9bfdg27/bg22/dg32/dg2",
  "3/dfdg23/dg15/dg11/bbbbfffbfffffbg25/dg14/dffdffbfbbg16/bdffffbg18/9g11/dg39/dfffffdg2",
  "5/dg459/bffbbfbfffbg18/bffbbbg24/bfbbfbg39/bfbfffffffdfdg23/dfffffdg41/dg23/dfffffbfff",
  "ffdg20/dffdg15/dfffffffbg22/ddg17/9ffffffff"]

/-- Packed bitset 54 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask54 : Nat := sunMask% [
  "fdffdg26/dfddg15/bbfbfffffffffbfbg15/bdbg12/dff9fbg17/bg36/bffffbffffffbffffbg17/bbfff",
  "fbfffbfffffffbfffffbg62/bffbg17/bffbffbffbffbfbfffbfffbfffdffffffffdff9g77/bfffffbg347",
  "/dg67/9fffffbffbffbffdff9g126/dfffffbg43/bg20/bg23/bg117/bffbg38/bffbg38/bffbg13/dg29/",
  "ddg17/dfdg164/dg11/dg38/dg44/dg42/dg17/dg12/bg23/bg10/dg23/bffbg45/bg19/bfffffffffbfbg",
  "11/bg50/dg47/dfdg126/9fdg38/9bg29/bffffbg116/dg11/dffffffbfffffbg46/bfbbg17/dffffbg18/",
  "bffffffdg76/dg465/bg40/bbffbg31/bfffbg17/bg34/dg17/dg57/dg31/dg15/dg31/dg15/bf9fffffff",
  "f"]

/-- Packed bitset 55 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask55 : Nat := sunMask% [
  "g138/bffffbg36/effffffffbfbfffffbffffffaffffbffffffffabeg17/dg11/ebg15/9fbdd9dfbfeefeb",
  "ffffffddddfffffdfbfeeg10/dd9fbfffffffbffeffffffffdfffffeg29/dffeffdfffffeefeffffffffcc",
  "fffffefeffffffffefffff9g347/dfdfdfdfffcfffffffdfffcg19/dfdfdfffffeg15/dg14/edfcfcg114/",
  "bfbfbbfffffdddff9ffffffdg36/bfbffbffffffddfffdffbffdg36/ddffdg13/dffdg21/dfdfffeffeg17",
  "/eg13/ddfdg15/bfff9fffffbfffffdg10/ebg13/bffe9fbfff9feg11/effffffffeffffffffeffefeg30/",
  "dffdfffffffddfdeg14/dfdg30/cfffffffdfffcg13/effbfffbfbfbfffbbbg15/bfag28/eag15/bfafbff",
  "fafffffffffbfbg24/ecfdfefffffffffbaag13/bfbfag19/dfdfefffbfeg31/9g11/dfffdfffffffdfffd",
  "g17/dffdg15/efffffffeffdaaaffbffffffafcg124/dfffdfffffdfdfeccg10/ecg16/edffdffffefffef",
  "fffffffdfffffffccfffffffeefeefdeefcg24/effffeg11/eg16/effffffffeffeeg18/eefffeg30/dfff",
  "f9g33/dbffffff9g22/89g39/dfdfffdfcfffffffffdg19/cffdffdfeeffeffffffffcdfeffedfdffeffef",
  "ffffdffddfdffffffabbafffbfbg46/ddffbfbg12/effffbdffebbg11/dfffffffffbfffaefffffdffffff",
  "fdg10/9dffag14/9fffc99fffdbfffeefffffffffefcfffffcfbfffffffeef99fffeffffffebafffffffff",
  "dfff9g17/ag14/bffaff9bfffffefeg15/af8ffbbfffcfefcg123/efeffffbfffffbbfffffdg10/9aeg15/",
  "dfefff9fffffbfeffffffffcdfeffffffffeafeffffffffc8feg114/eeefeffffffddfffddeefeeeffffff",
  "fffdecg25/eefeeffffffcfccffffeddeeffefeffffffcfcefcfffffffffbfff9fbfffdf9g17/9g17/bfff",
  "9f9fffffbg11/cfffff9fffffbg11/cg10/bbfffffbfffffffffcg29/dfffffbfbfffeg11/dcfffffeffff",
  "eg11/dfbffffffff"]

/-- Packed bitset 56 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask56 : Nat := sunMask% [
  "g204/eg45/eg16/dg10/eg22/eeg12/dg453/dfdg39/dg40/effeg128/ddffdg103/ddffdg13/dffdg21/d",
  "g26/eg13/dffdg146/ddfdeg16/dg30/eg11/eg96/efffffeg71/eg29/eg31/dg23/dg24/dg39/efcg124/",
  "dg27/eg20/dffffffffeg16/eefffffffeffeefffefeg41/eg16/eg12/eg19/efffeg30/dg151/dfffffeg",
  "17/efffffeg11/dg148/dffeg18/eg11/eg17/efffffffffeeffffffeg255/deg16/dg35/eg10/dg150/df",
  "eg26/effeg14/effeg14/cffeg13/dfffffdfdg39/dg160/"]

/-- Packed bitset 57 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask57 : Nat := sunMask% [
  "g272/dg24/dg15/dfdg21/dg41/dg41/dg347/dfffdg13/dfffdg19/dfdg23/dg15/dfdfdg126/ddffdg66",
  "/dg36/ddffdg13/dffdg21/dg40/ddfdg67/dg379/dg23/dfffdg20/dg166/dg48/dg25/dg145/dffffdg4",
  "1/dg22/ddg80/dffdg41/dg63/dg23/dg37/dg19/dg23/dg27/dg297/dg273/dfffffdg19/dg47/dg134/"]

/-- Packed bitset 58 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask58 : Nat := sunMask% [
  "g138/bfffbbfffbffffffffbffffbbfffbbbffffbg15/bbbbffffbfffbbbfffffbfffffffbbbfbfffffffb",
  "dfd9ffffddfffffffb9fd9fdfdf9fffffffbfbfbf99dd9ffbffbfffffffdddfdff9df9ff9ff9ffbffbf9f9",
  "f9fffffffbffffffffdff9dfffffffdg14/dg17/ddfdffbbg10/ddfffffdg10/bfffff9g128/bfffff9g22",
  "/bg14/dfdddfbg11/dfdfffffddffbf9bffffffffbg132/dfffdfdfffdffffffdffffdg19/dfdfdg21/dff",
  "fffffdffffffddfdfdg124/dddddf9ffdfffdg13/dfffbg12/bfbfbbbffffbffffffdddffdff9ffdbfdff9",
  "g30/ddffdg13/dffdg21/dfddg14/dfdg20/ddfdg15/bfffbffffbbg16/bbfffff9fffffffbffbffbffbbg",
  "23/dfffffffbffbg22/dfffffffffdg10/dffdfdg18/dffffdg23/dg27/bfbfbfffbffffbbg13/bfffbfff",
  "bfbg16/bbfbfffbg15/bbbfffffbfffffffffbfbg18/d9fffffdg13/bbff9f9ffffffffbbfbffbffbdg22/",
  "bbg13/99g11/bbffff9ffffffdffbg12/bbbffbf9fffbg23/bg20/9ffbffffffbdg10/bbfbbffffffffbff",
  "bbg12/bfbbbbfbfbfbg12/bbbbbbfbbbfbg14/bbbbbfbbfbbfbfbg20/dfdfdffdffdfdfffdg11/dg20/dff",
  "dg14/ddfffffffdffdffdfffffffdfdfdg114/bfffbfffff9fdffffdffffdg29/bfdfffddg22/bfbffffdg",
  "27/dg13/dffffffdfddg20/dfdffdg12/dfddffffddfdg12/dffdfdffffffbbbffffbfffffbg25/9g14/df",
  "ddffbbbbg16/9dffff9g30/dfdg18/dffddg19/ddffdg16/dfffffdfdfffffdffffffddfffdg231/d99fff",
  "fbbg21/9f9g15/9d9fffffbfffffffffdfdfffffffffbf9fffbfbfffff9g115/bffbbfbfdbbdfffdg13/9b",
  "b9bbfbfffbffffffbbbfff9b9bfbbbbbfbffffffdfddffffddffbfdbfbffffff9bfbfbg13/dfffdfdfffff",
  "ffffdfffffffffdfffdfdfdg13/dfdg19/dfffdfdfffffdfffffffffdfdffffffffbbbffffdbg12/dfffff",
  "fff99fdfbg17/bfbg15/dddfdff9dbdffdffdffbbbff9f9ffffffff"]

/-- Packed bitset 59 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask59 : Nat := sunMask% [
  "g138/bffffbg18/bffffbg21/bfbbffffbg11/bg28/ddg11/9fffffdg14/9ff9ffbffbffffffffdffdffff",
  "f9g15/bfbg19/9ffffffffdg32/dg17/ddg22/9g347/dfffdfdfffdg11/dg19/dfdfdg21/dg15/dfdfdg12",
  "4/dffdff9ffffffdg32/bffbbffffbfffffffdfffdffbffdg36/ddffdg13/dffdg21/dfdg38/ddfdg15/bf",
  "fffffffbg17/bg20/bg61/dfffffffffdg10/dffdg20/dg60/bfffbffffbbg17/bg23/bfffffbg15/bfbff",
  "fffbfffffffffbfbg25/dg19/dg42/bg32/9g27/bg50/bffbfffffffdg125/dfdfffffffffdg36/dg17/dd",
  "g23/dg126/9fdffffdg36/dffffdg22/bg55/dg23/dfdg15/dfdg21/dg18/bfffffbg43/dffbfbg17/bdff",
  "ffbg32/dg43/dg27/dg467/bg21/bbbg24/bfbbfbg30/bbfbfbg13/dfffdg11/dfffffffffdfffffdfdg35",
  "/dfffdfdg79/bfbg15/ddg22/dfbffffffff"]

/-- Packed bitset 60 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask60 : Nat := sunMask% [
  "g138/bfffbbg12/bffffbffffbbbffffbg16/bbbffffbg11/bg20/dg17/9ffbg15/bffff9ffbffbffbffff",
  "ffffdffffffffbff9ffbffbffbfffffbg19/9dg40/ddfdg14/ddg16/bfffff9g128/bfffff9g37/dfdfdfb",
  "g13/dffffffdffbf9bg354/dfddff9g41/bfbg11/ddg149/bffffffffbg17/bg14/bffbffbg35/bffbg43/",
  "dffdg20/dg173/ddg19/bfffdfdg17/bg23/bbg13/ddg17/9ffffffdg15/bbg54/9g10/dg23/bffbg13/bf",
  "bfbg20/bbfbfffbg19/bfffffffffbfbg27/dg41/dg17/ddg21/dfdg126/bfdg39/bfdfffdg23/bg57/dg3",
  "9/dg23/dg18/bfffffbg40/dfdfffffbbg17/dffff9g75/ddffdg16/dfffffdg14/ddg449/bffbfdfffdg1",
  "3/9bbfbg13/bbffffdb9g15/dfdfffffffffbfdg10/bg43/dfffffdg100/b9g63/dfdffffffff"]

/-- Packed bitset 61 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask61 : Nat := sunMask% [
  "g138/bfffbffffbffffffffbfffffffffbfbg21/bfbg40/bg14/9ffbfffffbfffffffffbffff9ffbffbffb",
  "g17/bff9ffbffbffbfffffbg19/9g41/ddfdg14/ddg16/bfffff9g128/bfffff9g22/bg14/dfdfdfbg13/d",
  "ffffffdffbf9bg354/dg47/bfbg12/dg149/bffffffffbg17/bg14/bffbffbg35/bffbg43/dffdg20/dg17",
  "3/ddg19/bg23/bdg22/bbg32/9g22/bffffbfffffbg44/9g10/dg65/bbfbg33/bg71/dg17/dg22/dfdg126",
  "/bfdfffffffffdg29/bfdfffdg23/bg57/ddg62/dffdg64/dg24/dffffdg51/dg23/ddffdg37/ddg557/df",
  "ffffdg19/dfffffdg59/dg94/dg12/dffffffff"]

/-- Packed bitset 62 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask62 : Nat := sunMask% [
  "d9911fd99f1bffffffdfdd5ffffffffb911bfdd5fbffb33bffb1fbffffffd9b1fbffffffddd55fd9ff1bfd",
  "dd5ffbb73fd9f11bffff1ff5991b9d9f1bbfb73bf7fd5fffffff97911bf5d1fff7b33bb5bffbffffff95fd",
  "5bffffffd7d55fb7ff3bb59b1bbfbf7fd5f11bb7ff1f91f1fb999ffb9995fbdfddffffffff9391fbf9ddfb",
  "b3b3fbfff1ffffffff99b9fbffffffd5d5ff99f9fbf19ffbbbb7fbd1fffbb7d1ff99917f9f9f5f999f5fd7",
  "ddg15/1d1ffb7f37g13/91b15fffffffd5d75f91f55fb1995ffbbbffd1ff5fffd1fff5d5ffffdfffffd5ff",
  "ffddfffffffff7d5fff5d5fff7f7fff5f5fffffffff5f5fffffffffddffff5f5fff5dffffff7fff5f5ffff",
  "ddff99999bbbbfbb999d9bdfdddg14/bfbfbbbbffbb9b9bbffffff99bddbffffffdddddf99f9fbb9999bff",
  "bbbbfdff9bbff99g110/1f1fbffffffddf5dfd7fdffffffff93f19bf9f5fbb3f7bbb3ffbg19/dff5df91f1",
  "9bbff99bbff3fbdff19bb7ffffd7f55fdfdf5f9b951bd7df5fffffff93911bf3d5ffb3b3ffb3b33bffffff",
  "9bf15bffffffd7d55fbbf15bb3991bbbb33bf3f11bffffff99999f999f9f999d9fdfdddfffffffdff99ff9",
  "d9ffbbfbbg13/bbfbffffffffdddddfddf99fb9dd9fbbbbbfffffffffdbbg109/b3ff7fbbbf7ffbbf7g13/",
  "b3bg10/3bf7fb3ff7fffffffb3bf7ffffffff7ff7fbfffffb7bf7ffbbf7ff7ff7fb7ff7f95913b999f3bff",
  "ffffd7dd7fffffffd3917bf5d5ffffffffb1b93bffffff91b1fbfffffff5dfff91f33bf9993bbbb33bdff1",
  "fbb7df3g109/9f911f9f9f1f9fb5ffdffddfffffff9fb1ffffd1ffbfb33fffb13fffffff9fb9dg13/bff33",
  "fbf991fbff3ffdff1ffbfd1bff3bbbfb99f1f999dffd7dd7fffffff93f91ff7fbffb3bb3ff1b93ffffffff",
  "3bf7fffffffd5fd5fd5ff5ff1991fffffffd1f91fbfd99fb3b73fbbbf3fbbb73g13/bfb73ff3f7ffb3b73g",
  "13/b3b77g13/b3f73ff7ff7fbbbf3fffffffbff73fd5d55ffffffffdd55fd7fd7g14/5d7fff7ff7g13/d5f",
  "55fffffffd5d55fd5f55ff5dd5ffff77fd5f55ffff55g13/bbfffbg13/3f33bf3f3fbb3f73bb3f3fbfffff",
  "fbbfbfbfffffff7f77fb3f33bb3fb3bbff33bfff33bbff33fff991f9f9f1f9f9f5fdfdd5fffffff9f991ff",
  "fd9ffbffb3fbff93fffffff9fb95g17/bfbf999fffff7fdff99fbfd95f93991f9bff1fffffffd7df5fffff",
  "ffb3911ff3dfffb3b33fb3b13fffffff93b1ffffffffdfdd5fb3f11fbb999ffff77fdff55fbfd99f95959b",
  "dddfdf99b79bg19/1f1fbb3b3bbf5f5ffffffff91b1dbffffffd5d5dff1f5fbb19f9bbbb3bbd5f19bbfd19",
  "fd7f55fdfff5fdff55g14/7f77ff7f5fff7f77ff7ff7fffffffd7f77g10/d5fd7fdfff7fffffff77fd7f5f",
  "ff7f55g110/19f9bff9f9bf99f7bf7dd5ffffffff3991bf3d9fbf7ff7ff3bf7bfffffff9b9dbfffffff5dd",
  "5ff9fb5bf1991bfffb3bf3fb3bffd91g109/b1911fdddf5fd9951ff7ff7fffffff9391fff1d1ffb3b33fb1",
  "b13fffffff91b15ffffffff5ff5ff1f15fb1999fbbb33fd1f11fb7d51f919f3f999f1f999f1g13/939f1ff",
  "1ffffb3bf3fb1ff3g19/d5df5fd5ffffb19f1fffffffd1ff5fb7df1ffdfddfffff5ffff55ffffddfffffff",
  "f7f55ff5f5fffffffff5f5fffffffff5f55ffffffff5f55ff5ffdff5ff5ffffffff5f55ff7f5ff95b1ff9d",
  "bf9fb9b51fd7fd5fffffffbbb15fffffffb3b33ff5b13fffffff91b15fffffffd5fd5f95f11fb1b91fffff",
  "ffd1f11fb7f11f"]

/-- Packed bitset 63 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask63 : Nat := sunMask% [
  "d99f9g13/dg13/dfdg15/bbfbffffffd9bbfbfffffffdddffd9ffdbffdddg17/bfffffff9dfffbbg17/dff",
  "fdg13/bdfffbffffff9dfffbfffffffffdfffffffbbffffbffffffdffbdbffffdg109/d9ffffdfffff999f",
  "dfdg41/b9fbffffffffdddfffd9fdffbfdddffbbbfffbffffffddg110/9f9b9fffffbg37/bff9bfffffffb",
  "fbfffffffffdfdfffdff9ffbf999g16/99g110/9g10/ddffffdg11/dg41/dg14/9bbbffbfbdffdbbffffff",
  "dfffffdfffdf9b9f9bg12/dfdfdg13/bbbbfbffffff9bfbfbffffffdg11/bf9bdfbfbbbffbff9bfffffffd",
  "dfdffdff9g22/ddg26/bfbg15/df9ffffdddffbfbbfffffffffdbg218/bf9bbf9bffbbg18/dg17/b9b9fff",
  "fffff9fbbfffffffffddffff9ffbbffd9bbbfbfbbffffffffdfbg109/9ffbdfdfffdf9fffffdg32/dfffff",
  "fff9ffbg23/bdfffffffdffdffffdffffbbbbfffffffbbbfffdg11/dffddg14/9b9bfffffffffbffffffff",
  "fddg12/bb9fffffffd9f9ffffd9dfbbbfbfbbffbffbffbg43/bbbg19/bffffffffbbfbg11/bffddfdfffff",
  "fffddfdfdg41/dg11/dfddffddffdfffddffffffffddfddffffddg13/bbfffbg31/bfbfbfffffffbfbfbg1",
  "8/bffbbfbfffbbfffbbbffffffff9fff9fff9f9f9fffdg29/bff9bfffffff9fbg19/bfbf99dfffffffdfff",
  "9fffffff9b9bff9bg24/ddg15/bbbffffffff9bfbffffffffdffdfffbfdffbfdbffffffffdffdffffdbffd",
  "ddfdfddffdfbbbfbg43/99bbg17/dffff9f9fbbbbbffdf99fffd99fdfffdfdfffffdfffdg43/dg14/dffdf",
  "fdg14/dg120/99fdbffff9bfddg17/dddg14/bfffbfffffff9bbfbfffffffffdfff9fbdbffb99bfffbbbff",
  "ffffffd9dg110/ddfdfddffdfdd9g15/dfddg27/dbbfffffffffdg12/999fbfbbbffdff9fffdd9g217/9fb",
  "bff9dg10/dg14/dg15/db9ffffffff99fbffffffffddfdffffffffbff9ffffffffd9f9fffff9ff"]

/-- Packed bitset 64 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask64 : Nat := sunMask% [
  "d9bf9g45/bbfbffffffd9bffbg12/d9ffdbg30/bg27/dg13/bg16/bg40/dg109/d9ffffdfffff99ffdg46/",
  "bg14/d9fdfffffffffbfbfffbg335/9g10/ddg76/bffbfbdffdffffffffdg11/dbff9bg31/bbffbffffffd",
  "bg47/dffdfffff9g50/bg19/bfffffffffbfbbg259/dg18/dfdffffffffdg18/dg136/9ffbffffffdf9g38",
  "/dg11/bg32/dg12/bbbg26/dfffdg14/9b9bfffffffffbg33/dbf9fffff9dfbbbfbffbffbffbffbg44/bbg",
  "19/bffffffffbbfbg17/dg77/dg38/bfffbg31/bfbfbfffffffbfbfbg28/bbffffbg13/9fffff9g35/bff9",
  "g57/bffffdg42/bfbffffffffdbfbg17/dg14/dffdffffffffdfffffdfffffbbg46/dbbbg44/dfffdfdfff",
  "ffdfffdg61/dffdg14/dg336/dg10/ddg47/dg262/bfbbff9dg25/dg15/dfbffffffffd9fbg32/dffdffff",
  "ffff"]

/-- Packed bitset 65 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask65 : Nat := sunMask% [
  "d9g16/dg54/dfdffd9ffdbg31/dg26/dg65/dfffffdg109/dfffffdfffffdfffdg55/dffffffffdg11/bg1",
  "1/dg110/dffbffffffbg37/bffbbg19/dffffffff9g135/9g11/dg87/bffffffdfffffdfffdffbffbbg31/",
  "bbbfbg18/dg19/bbbg14/dfffffdff9g22/dg45/df9fffffffffbfbbg239/bbg18/dg17/bbfbg27/dg10/b",
  "fffbbg120/9ffbffffffdfdfffffdg90/bg16/dg11/dfffdg14/bfbbg19/ddg22/dbffffffffdg125/dfdg",
  "53/dfffffdg17/dfffffffffdg14/bg35/bfbfbg40/bffffffbg12/dfffffdfffffdg32/bg62/9bg25/dg1",
  "5/bbbg20/dffdfffbg16/dg11/dfffffdfffdffbg77/bbbfffffbfffffdffdfffffdfffffdfffdg58/dffd",
  "ffdg144/bg38/bg31/bfbfffffffffbbbg126/ddffdfddg16/dffdg39/dg16/bffbbfffff9g256/dg74/"]

/-- Packed bitset 66 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask66 : Nat := sunMask% [
  "fddfdg27/dfdg15/bbfbfffffffffbfbffffffffddffdfffdbffdddg67/bffffbffffffbffffbg17/bbfff",
  "fbg11/bg114/dg11/dbdg45/bbfbffffffffdfdffffffdffbfdddffbfbfffbg118/dfffdfffffbg49/bg11",
  "/dfdffffffdffbf999g139/ddg73/9fbbffbfbdffdfbg124/dg70/bffffdfdg265/dg18/dfdg164/dfffff",
  "ffffdfdg74/bdfffffffdg44/dg15/9b9g10/bg10/dg12/bg10/df9g15/bffbffbffbg44/bbg19/bffffff",
  "ffbbfbg15/dg10/ddg59/ddg10/ddfffffffffdfdg21/bfffbg31/bfbfbfffffffbfbfbg21/bbfffffbbff",
  "fbfbg16/9fdg38/9bfffffffbg21/bffff9dg51/ddg16/bbffffffffbffbffffffffdffdffffffffbfdfff",
  "ffffffdffdffffffffdg12/bg46/bbbbg17/dffffbg25/dg11/dg58/dfffffdg144/bbg37/bfffbfffffff",
  "bfbfbg15/bfbfffbbbfffbbg478/dg53/dg11/dffffffff"]

/-- Packed bitset 67 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask67 : Nat := sunMask% [
  "fdg16/dg56/dffddffdbfffddg25/dg23/dfffdg40/dg20/dfffdg115/dfffffdfffffffffdfdg53/dffff",
  "ffffdffffffdffffbg122/dfffffffffbg37/bffbbg25/dff9fffffddg228/bg19/bbffbg31/bbffbg38/b",
  "bbg20/dff9g68/dfbffffffdffbfbbg235/bbffbbg18/dg17/bbfbg27/dfffffffdffbfffbbg120/dfffff",
  "dfffdfdfffffdg69/dg32/bg20/dg14/bfbbg20/dg14/dg10/bg191/dg11/dg33/bg35/bfbfbg40/bffffb",
  "fbg12/dfffffdfffffdg32/bg35/dffffffffdg11/dfffffdg26/dg15/bbbg20/dffdfffbg16/dg11/dfff",
  "ffddffdffbg74/dffbbbfffffbg24/dg58/dfffffdg144/bg38/bg31/bfbfffffffffbbbg126/ddffdg19/",
  "dffdg53/ddfbffbbfffff9g256/dg53/dg20/"]

/-- Packed bitset 68 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask68 : Nat := sunMask% [
  "d9g16/dffdg24/bg26/dfddfd9ffdbfffddffbbg16/dffffdg14/dffffffffdfffdg40/dg20/ddffdg115/",
  "dfffffdg69/dffffddfffffdffffbg122/d9fbfbfbffbbg36/bbfbbbg18/ddfdffddf9fbfffddg128/9g11",
  "/dg32/bfbfffbg47/bbffffffdfffffdfffdffbbfbbdg11/dffddg14/bbbbbg18/dffddg10/ddfffbbbbg1",
  "3/dffffffff9g22/ddg11/bg32/dfffffffddffbfbbg121/bfffffbfffffffbg29/bg63/bdfbffbbffbbff",
  "fffffffdg26/bbfbfbg24/ddg10/bbfbbbg120/9ffbffdfffdfdfffffdffdg65/ddg20/bg10/d9ffffdg15",
  "/dg14/bfbbg25/dfffffffffdfffffffddfbg116/dg15/dfdffdg50/dffddfdffdfffffdffffffffdg24/b",
  "g35/bfbfbg25/bfbbbg10/bffffbfbfffffffffbffffffffdfffffdffdffffffffdffdg17/bg35/dffffff",
  "ffdg11/dffbff9bg10/dg14/dg15/bbbg20/dffdfffbf9fffffdffffffffdg11/ddffffdfffdfd9ff9bg27",
  "/bbbg24/ddfddg11/dffbbbbbdffbfbffffffdfffffdfffdfdfffdg58/ddfdffdg135/dffffffff9g10/dg",
  "11/ddg14/bg25/ddffffbdbfffffffffbbbfbfbbbg120/dfffdfd9bf9g13/dffdg11/bg27/dffdg11/dfbb",
  "fbbff9fb9g244/dg11/dg10/bbg41/dg20/"]

/-- Packed bitset 69 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask69 : Nat := sunMask% [
  "fbg44/bg32/bfffbg25/dffffdg27/dg61/dfffdg115/dfffffdg69/dffffdg11/bg122/d9fbfffbffbbg3",
  "6/bffbbbg18/ddfffffdf9fbg133/9g11/dg32/bg53/bbg16/dffbbfbbg16/dg14/bbfbbg22/dg15/bfbg1",
  "4/dffffffff9g22/ddg11/bg32/dg11/bfbbg239/bbg36/bbg28/ddg10/bfffbbg120/9ffbffffffffdfff",
  "ffdg90/bg16/dg15/dg14/bfbbg25/dg17/dg135/dg55/dg23/dg24/bg35/bfbfbg40/bffffffbg18/dfff",
  "ffdg11/dffdg17/bg44/dg17/9bg25/dg16/bbg20/dffdfffbg16/dg11/ddffffdfffdfd9ffdg56/dfddg1",
  "4/bbbfffffbg234/9g22/ddg14/bg25/ddffffbdbfffffffffbbbg126/dfffdfddbfdg56/dffdg13/bffbb",
  "fffff9g256/dg74/"]

/-- Packed bitset 70 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask70 : Nat := sunMask% [
  "g114/dg14/dg194/dfffffdg69/dffffddg10/bg123/9fffbfbfffbg39/bbbg18/dffdfffffbfbg133/dg1",
  "1/dg94/dfffffdfffdffbfffbdg11/dffddg14/bbfbbg18/dffddg15/bffbg13/dg31/dg12/bg32/dg11/b",
  "ffbg121/bfffffbfffffffbg29/bg70/bfffbg37/bfffbg24/ddg11/bffbbg120/dg17/dffdg87/bg11/bf",
  "fffdg15/dg14/bffbg25/dg137/dg15/dg55/dffdfffffdg77/bfbg27/bbbg10/bffffffbg27/dffffffff",
  "dffdg17/bg62/9bg10/dg32/bg20/dffdg32/ddffffdfffdff9ff9bg27/bbbg24/ddfddg14/bfbfbfffbfb",
  "ffffffdfffffdfffdfffffdg58/ddffffdg155/dg11/dg15/bg25/dfffffffbfffffffffbfbfbfbfbg124/",
  "dffdbf9g74/bfffffbff9g244/dg11/dg11/bg62/"]

/-- Packed bitset 71 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask71 : Nat := sunMask% [
  "dg17/dg27/bg31/dbffdbfffddg49/dg44/dg20/dg119/dfffffdg69/dffffdffffffdffffbg122/dfffff",
  "ffffbg37/bffbbg25/dff9fffffddg173/bg53/bbg19/bfffbg31/bbffbg38/bbbg23/dg35/bg32/dfffff",
  "ffddffbfbbg229/bffffffbffbbg36/bbfbg26/ddg10/bfffbbg120/dfffffdfffdfdfffffdg68/ddg32/9",
  "ffffdg15/dg14/bfbbg25/dfffffffffdfffffffddfbg116/dg17/dg53/dffffffffdfffffdffffffffdg2",
  "4/bg35/bfbfbg40/bffffbfbg57/bg56/dfffffdg26/dg15/bbbg20/dffdfffbfffffffdffffffffdg11/d",
  "fffffdfffdfd9ffdg28/bg42/dffbbbffdffbg18/dfffffdg58/dfffffdg144/9g22/ddg14/bg25/ddffff",
  "fdbfffffffffbbbg126/dfffdfffbfbg13/dg57/dfbffbfffdff9g256/dg10/bbg41/dg20/"]

/-- Packed bitset 72 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask72 : Nat := sunMask% [
  "g46/bg32/bg49/dffffffffdg65/ddg118/dfffffdg69/dffffdffffffdffffbg129/bg40/bbfbbg28/bff",
  "ffffdg248/bfffbg77/bg58/bg32/dfffffffdfffbffbg236/bfffbg37/bg28/ddg11/bffbbg120/dfffff",
  "dfffffdfffffdffdg65/ddg32/bg35/bfbbg163/dg71/dffffffffdfffffdg33/bg35/bfbfbg40/bffffbf",
  "bg120/dg11/dg14/dg15/bbbg20/dg14/dffffffffdg17/dfffdfd9ff9bg27/bbg25/ddfddg11/dffbfbfb",
  "fffbfbg16/dfffffdg58/dfffffdg155/dg11/dg15/bg25/dg17/bfbg126/dfffdfddbf9g71/dfbbfffff9",
  "ffbg256/dg10/bbg41/dg20/"]

/-- Packed bitset 73 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask73 : Nat := sunMask% [
  "g18/dfffdfffffffffdfdfffddfbfffbbfffbbfbfffffffffbfbffffffdfddffffffdbffdddfffffffdffd",
  "dg126/bff9ffbg14/dfffffddfbfffffffffbg10/bffbg15/9fbff9ffbffbffbfffffbg14/bfffdb9fdfdg",
  "19/dg24/bffffffffdfdffffbfdffff9dfffbbbfffbffdg123/bfbfffffbg22/bg20/bg13/dffffffdffbf",
  "999g11/9g152/bfffbbbffbbg31/bfbbbbffbbbbffbfbfffbbbg121/dffdfd99g22/bdbffbbfbbg13/bbg1",
  "0/dddffffdfbffbfdfdfbbfbbg134/bg29/bfffffbg41/bg23/bffbbffffffdg11/dffdg14/bbg29/9ffbb",
  "ffffbbbfffbbg130/dfdfbfffdfffdfffffffdfffffffd9ffbfbbg35/bbfff999ffffbg21/9fffffbdg18/",
  "dfffffbffbbfbfffbfbg21/dfdg21/df9g130/dg59/ddfffdffffffddfffffffffdfdg25/bg19/bfbffbbf",
  "fbbfbfbfffffffffbfbfbg18/bffbbbffffbbfffbbbg14/bf9fdfffdfffffdg23/bffffbbfffffffffbg19",
  "/bfff999fffffffdff99g39/ddg16/bbffffffffbffbffffffffdg11/bfdfffffffffdffdg15/dg73/dfff",
  "fdfffffffffddfdg24/dg58/dfffffdg17/dg126/9bfdffffffffdg10/ddffffffbfffffffbfffbfffffff",
  "bfbfbfffffffffdfff9fbdbfff99bfffbbbg127/dg22/dfddfffdd9fffbbbg16/bbg15/bfbffff99ffbbfb",
  "fff9g17/9ffbfd9df9g13/dfffdff9fffffbbfbfbbffbg19/dddffffdffffbfdf9ffffffff9g126/bg24/d",
  "g10/bbg17/bg23/9g11/dffffffff"]

/-- Packed bitset 74 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask74 : Nat := sunMask% [
  "g32/dfdg15/bbfbfffffffffbfbffffffffddffffffdbffdfdg141/dffbg14/dg29/bffbg17/bff9ffbffb",
  "ffbfffffbg18/dbdfdg46/bffffffffdfdffffffdfffffffffbfbfffbg128/bg28/bg20/bg13/dffffffdf",
  "fbf9b9g164/bg43/bfbfffbfbbffbfbfffbfbg124/dfddg25/bg20/bg11/ddfffffffbffbfffdg265/dg19",
  "7/dg102/9ffffffdg18/dfffffbg33/dg23/df9g130/dg59/dg11/dg10/dfdg126/9fdg39/bg29/bfffff9",
  "fffffffdg43/ddg38/dg23/dffdg89/dffffdg96/dfffffdg144/9bfdg20/dg14/bfffbfffffffbg13/dff",
  "fffbdbfffb9bfffbbg236/9ffbfddffdg13/dfffdff9g10/bbffbg31/bfdf9ffffffff9g151/dg65/dffff",
  "ffff"]

/-- Packed bitset 75 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask75 : Nat := sunMask% [
  "g34/dffffdg10/bbfbg21/dffffffdffffddg141/bg74/bffbg29/bfdfdg53/dffffffffdg10/bbg132/bg",
  "70/dffbff99g211/bffffbbffbfbfffffbg121/dffdg28/bg39/dfbffbfffdfbbfbbg259/dg48/dg148/df",
  "ffffdg20/bg47/9dg32/bg35/bfbg47/bg195/dfffffffdg37/bg31/bfbg32/bffbbg10/bbbg16/bg40/bb",
  "g29/bffffbg12/bg40/dg38/dg11/bg11/dg18/dg88/dg86/dfffffdg144/9bg21/ddg14/bfffbg21/dfff",
  "9fffffff99bfffbbbg127/dg22/dffffffdg49/9fffffbfffdg17/9ffbff9ff9g13/dfffdffdg10/bbffbg",
  "26/dffffbfff9g160/dg53/9g20/"]

/-- Packed bitset 76 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask76 : Nat := sunMask% [
  "g32/dffffffdfffffbbfffbbg11/bg10/ddg10/dfffffffffdffdg133/bg21/dfbfffffffffbg13/bg23/b",
  "fffffbfffffbg20/dfdg57/dffffffdg11/bg132/bg49/bg13/dffffffdffbf9bg174/bbg33/bbffffbfbf",
  "ffbfbfffbfbg124/dg31/bfffbg13/bg12/dg10/bg144/bg35/bg88/dffdg194/dfffffffffdg22/bg35/b",
  "bg39/dg18/dfffffbffbbfbg27/dfdg21/df9g130/dg59/dg11/dg139/9fdfffdfffffdg23/bg35/bfffdg",
  "53/ddg62/dffdg89/dffffdfffffffffdg86/dfffffdg144/dbfdffffffffdg11/dffffffbg11/bfffffff",
  "bg13/dg13/bffffbg236/9ffbfddffdg13/dfffdffffffffbbfbfbbg34/bfdg173/bbg41/bg11/dfffffff",
  "f"]

/-- Packed bitset 77 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask77 : Nat := sunMask% [
  "g39/dffffffbfffbbg35/dg142/bffbg71/bffbffbg20/bfffffbfdfdg53/dffffffffdg10/bbg130/bfbg",
  "70/dfffffdg174/bbg39/bfbfffbfbfffbfbg124/dfddg25/bffbffbbg25/ddfffffdfbffbfffffbffbbg2",
  "36/bffbbg67/dg14/bbg132/dfbfffdg25/bbg35/bbg124/bg195/dfffffffdg136/bf9fdfffdg29/bg35/",
  "bffff9ffffffffdg83/dg23/dg92/dg14/dffdg83/dfffffdg144/9bfdg39/bg21/dfffdfffffff9fbfffb",
  "bg128/dg29/dffffffbg42/dfffbfffff9g17/9ffbffdffdg20/dfffffbbfbg26/dfffffdffffbg139/bg3",
  "5/bbg41/9g11/dffffffff"]

/-- Packed bitset 78 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask78 : Nat := sunMask% [
  "g34/7ffff5ffffbfbg32/bff5ffffddffff7g30/7ff7ff7g14/7g11/7g23/7ff7ff7g14/7fffff7g22/7g2",
  "9/bfbg41/bfff7g22/bfffffbf5fdg56/7dffffd7fffffffffbbffffff7g122/bbfbg37/bffbbg23/dfdbf",
  "9ffbff99g142/7g15/7fffffff7ffb3ffbg28/7ffffffffbfffbbg10/bbg16/7ffbf7fbg13/7f77ff3f7ff",
  "fffffff3bffbg19/7f77fffff7ffffbffffb33ffbffbbg13/dg31/dffbbfbbg31/ddfdbffffdffbbfbbg13",
  "1/7fffff7g59/7g17/7g20/9ff3bg10/7g11/7ffdf7ffffffffbbg28/ddff7ffff9ffbbf33bdg127/bf3fd",
  "fbdffdg23/bfbbbfffbfbg28/bbffff99g32/bffffffff7ffffffff7ff7g14/bfbbg20/7ff7ff7ff7ffffb",
  "bffffffff7fb3g44/7fffff7g79/dffd7ff7g49/dfff7ff7fd7ffffdg37/bg13/7f77ffff3ffb3ffbbb3f3",
  "fbg21/77fffffffbffbbffff77ffffb3bg14/bf3fffff7g17/7g11/bffffbbg29/bffffbg12/bg26/7g11/",
  "7f5g15/7f7g20/dffffffbffffbff9ffffffffdg18/dffdfddffdg71/dfffffffdg21/5ffff55g16/77g40",
  "/dfffffdg12/7g129/bf9bfbbg18/ddffffffff7fffff3bffbg21/ddg10/9bbfffbbbf7g125/dffdffbbfb",
  "g13/dffffffdffffbbffbg40/99ffbfbfff9ffbg14/9ff3ff9bf1g13/dfff5ff9ffffbbbfbfbbffbg20/df",
  "fdffdffffbfff9g135/bg13/7g10/dg10/bbg30/7g10/9g20/"]

/-- Packed bitset 79 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask79 : Nat := sunMask% [
  "g39/dffffffbg35/dffffddg249/bfdfdg62/dg10/bbg129/bg70/dbf9fffffddg173/bg53/bbg19/bfffb",
  "g19/bg11/bbffbg38/bbbg20/dg31/dffffffbg31/ddfdbffffdffbbfbbg236/bfffbg36/bbg29/dffffff",
  "fdffbffbbbg132/dfffffdg25/bg42/ddg32/bg35/bfbbg46/bg197/dfffffdg59/bfffffffbfbfbg47/bf",
  "bg57/bg128/dffffffbg16/dg18/dffdfddffdg71/dfffffffdg21/dfffffdg58/dfffffdg144/dg38/bg2",
  "5/dg17/bbbg127/dffdg26/dg49/ddffffbfffdffbg14/9fffff9bf9g20/dffffffbfbfbbffbg26/dfffff",
  "fffdg171/bbg41/dg20/"]

/-- Packed bitset 80 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask80 : Nat := sunMask% [
  "g44/bfbg32/bg320/dffffdg11/bg129/bg43/bbg28/bffffffdg248/bg80/bg56/bffbg32/dffbffffdff",
  "fbffbg236/bfffbg66/ddfffffff9fffbfbbbg132/dfffffdg25/bfffffbg36/9dg32/bg35/bfbg35/bg11",
  "/bg188/dffffffffdfffffdg68/bbfbfbg33/bbg10/bfbg186/dg14/9g30/dfddffdg71/dg29/dfffffdg5",
  "8/dfffffdg183/bbg24/dg150/dfffbfbg25/bbg44/9ffbfffffbffbg267/bbg41/9g20/"]

/-- Packed bitset 81 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask81 : Nat := sunMask% [
  "g39/5g42/dffffddg35/7fffff7g71/7g102/bg26/bfffffbf5fdg62/dg10/bbg129/bg70/dbfdfffffddg",
  "142/7g23/7fff7g56/bbg121/dg34/bffbg32/ddffbfffffffbbfbbg131/7g83/7g20/bff7bg27/7g39/dg",
  "14/3bg130/7fdfbdffdg25/bbffffbfbg28/bbffff99g32/bg37/bg21/7g23/7fbg135/7ff7g64/dg59/7f",
  "ff7fffff7f7g42/7g21/bf7fffff7g65/bffffbg12/bg26/7g29/7f7g20/dg23/dg21/dfddffdg71/dffff",
  "fffdg21/dffffddg58/dfffffdg12/7g132/bg31/7fffff3fffbg21/dg11/9fbfffbg159/dffffbg44/d9f",
  "fffffffdg17/9fffff9bf9g20/dffffbbbfffbbffbg20/dfffffdffffbfff9g135/bg13/7g21/bbg41/9g2",
  "0/"]

/-- Packed bitset 82 in the quad geo3r03neg z certificate. -/
noncomputable def certificateQuadGeo3R03NegZMask82 : Nat := sunMask% [
  "g44/bg79/7fffff7g53/7g17/7g129/bfffffbf7g59/dffffdg10/bbg198/dffbffffffffdg248/bg23/bg",
  "49/bfffffbbg52/dffbbfbg32/ddfdbffffdffbbffbg131/7fffff7g59/7g17/7g23/7bg10/7g14/dg40/d",
  "dfffffff9fffffb3bg128/bfffdffdffdg25/bbffffbfbg28/bbffff99g32/bg35/bfbg21/7g23/7fbg134",
  "/dfff7g49/dfff7ffffdfffffdg59/bffbbfffbbff3g24/7g10/bbfffff7ffffbfbg133/7g29/7f7g20/dg",
  "45/dfddffdg71/dg29/5ffffddg58/dfffffdg12/7g134/bbg34/3bg24/dg21/7g155/dffffbbg44/9ffff",
  "ffffbg20/7ff9bf1g20/dffffbbbffffbffbg20/dffdffdffffffff9g135/bg13/7g21/bbg30/7g10/9g20",
  "/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R03NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R03NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R03NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R03NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R03NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R03NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R03NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R03NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R03NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R03NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R03NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R03NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R03NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R03NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R03NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R03NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R03NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R03NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R03NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R03NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R03NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R03NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R03NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R03NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R03NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R03NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R03NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R03NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R03NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R03NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R03NegZMask30
private noncomputable def m30 : Nat := (sunMask% ["g3240/"])
private noncomputable def m31 : Nat := certificateQuadGeo3R03NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo3R03NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo3R03NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo3R03NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo3R03NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo3R03NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo3R03NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo3R03NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo3R03NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo3R03NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo3R03NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo3R03NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo3R03NegZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo3R03NegZMask44
private noncomputable def m44 : Nat := certificateQuadGeo3R03NegZMask45
private noncomputable def m45 : Nat := certificateQuadGeo3R03NegZMask46
private noncomputable def m46 : Nat := certificateQuadGeo3R03NegZMask47
private noncomputable def m47 : Nat := certificateQuadGeo3R03NegZMask48
private noncomputable def m48 : Nat := certificateQuadGeo3R03NegZMask49
private noncomputable def m49 : Nat := certificateQuadGeo3R03NegZMask50
private noncomputable def m50 : Nat := certificateQuadGeo3R03NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo3R03NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo3R03NegZMask53
private noncomputable def m53 : Nat := certificateQuadGeo3R03NegZMask54
private noncomputable def m54 : Nat := certificateQuadGeo3R03NegZMask55
private noncomputable def m55 : Nat := certificateQuadGeo3R03NegZMask56
private noncomputable def m56 : Nat := certificateQuadGeo3R03NegZMask57
private noncomputable def m57 : Nat := (sunMask% ["g3240/"])
private noncomputable def m58 : Nat := (sunMask% ["g3240/"])
private noncomputable def m59 : Nat := certificateQuadGeo3R03NegZMask58
private noncomputable def m60 : Nat := certificateQuadGeo3R03NegZMask59
private noncomputable def m61 : Nat := certificateQuadGeo3R03NegZMask60
private noncomputable def m62 : Nat := (sunMask% ["g3240/"])
private noncomputable def m63 : Nat := certificateQuadGeo3R03NegZMask61
private noncomputable def m64 : Nat := certificateQuadGeo3R03NegZMask62
private noncomputable def m65 : Nat := certificateQuadGeo3R03NegZMask63
private noncomputable def m66 : Nat := certificateQuadGeo3R03NegZMask64
private noncomputable def m67 : Nat := certificateQuadGeo3R03NegZMask65
private noncomputable def m68 : Nat := certificateQuadGeo3R03NegZMask66
private noncomputable def m69 : Nat := certificateQuadGeo3R03NegZMask67
private noncomputable def m70 : Nat := certificateQuadGeo3R03NegZMask68
private noncomputable def m71 : Nat := certificateQuadGeo3R03NegZMask69
private noncomputable def m72 : Nat := certificateQuadGeo3R03NegZMask70
private noncomputable def m73 : Nat := certificateQuadGeo3R03NegZMask71
private noncomputable def m74 : Nat := certificateQuadGeo3R03NegZMask72
private noncomputable def m75 : Nat := certificateQuadGeo3R03NegZMask73
private noncomputable def m76 : Nat := certificateQuadGeo3R03NegZMask74
private noncomputable def m77 : Nat := certificateQuadGeo3R03NegZMask75
private noncomputable def m78 : Nat := certificateQuadGeo3R03NegZMask76
private noncomputable def m79 : Nat := certificateQuadGeo3R03NegZMask77
private noncomputable def m80 : Nat := certificateQuadGeo3R03NegZMask78
private noncomputable def m81 : Nat := certificateQuadGeo3R03NegZMask79
private noncomputable def m82 : Nat := certificateQuadGeo3R03NegZMask80
private noncomputable def m83 : Nat := certificateQuadGeo3R03NegZMask81
private noncomputable def m84 : Nat := certificateQuadGeo3R03NegZMask82

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [31660, 79159, 28303, 25234, 81895, 20118, 240042, 58950, 58961, 20205, 51565, 28319, 124,
    58985, 154532, 58993, 32312, 47955, 204289, 207890, 123740, 224055, 92329, 92306, 217034,
    115835, 33216, 118512, 28845, 28343, 70193, 207703, 79308, 59223, 31790, 230860, 35200, 744,
    376, 51851, 35651, 115891, 118185, 28452, 25661, 32709, 45771, 94148, 121705, 277748, 76828,
    51981, 120304, 240104, 110355, 217975, 71691, 85447, 52507, 1367, 168655, 95698, 79331, 71058,
    181800, 163126, 110375, 59297, 82220, 142160, 59318, 231905, 218173, 145689, 109864, 168072,
    20773, 203331, 21244, 48723, 1283, 52719, 75055, 70795, 128315, 75079, 70966, 70867, 85367,
    85588, 100608, 109358, 47315, 28931, 9902, 184470, 165707, 59730, 231435, 52227, 118618,
    151054, 59748, 92486, 82851, 45779, 60285, 166054, 178966, 217492, 48067, 154632, 279481,
    185632, 9839, 256868, 74869, 116340, 52825, 163301, 60057, 21055, 80449, 231941, 82672, 33295,
    276697, 52440, 80806, 75957, 70492, 59698, 76000, 189203, 246230, 11209, 116120, 214183,
    143610, 108900, 258748, 269262, 83096, 141461, 60834, 311373, 145974, 79873, 54378, 173931,
    191071, 11138, 71428, 27810, 62008, 47215, 60699, 208000, 272213, 179057, 2018, 53221, 146778,
    77064, 85659, 191310, 95647, 131247, 155206, 22364, 72609, 122087, 118693, 229088, 1850,
    53029, 223381, 248100, 121459, 100530, 229319, 173876, 175313, 182036, 85962, 41333, 83178,
    30399, 55059, 13265, 118359, 3970, 96552, 112366, 33924, 175713, 218253, 142255, 72490,
    221707, 265509, 152019, 230978, 257439, 122492, 206758, 80638, 46309, 104232, 60629, 123152,
    38827, 37319, 192808, 72673, 116302, 120107, 55836, 189250, 54890, 303770, 158039, 249413,
    100925, 194257, 172566, 163921, 166231, 26785, 55146, 217961, 80950, 46371, 219483, 107910,
    105255, 122141, 12430, 117296, 37627, 193490, 191409, 224898, 128459, 37679, 11519, 62798,
    62806, 124532, 124549, 172639, 11563, 77213, 252215, 82443, 11854, 120290, 213567, 163594,
    86038, 197217, 111494, 3745, 54962, 163678, 93694, 117158, 172111, 72127, 217177, 55375,
    194328, 165874, 79470, 63918, 223093, 221788, 128392, 86629, 111861, 175734, 224950, 41487,
    249910, 211953, 105395, 307573, 97644, 179184, 167264, 218567, 104946, 147387, 257703, 56054,
    112678, 179334, 180314, 4643, 155064, 135501, 26288, 137306, 243990, 36875, 146242, 219604,
    142264, 269054, 289038, 217527, 169318, 219051, 124292, 129985, 29353, 138639, 72796, 122475,
    166588, 30509, 124447, 13939, 96837, 132015, 232308, 116709, 62853, 77747, 4518, 146608,
    175828, 169196, 239462, 261678, 306609, 236808, 105580, 221830, 304519, 105698, 137380,
    139335, 274275, 94286, 278241, 125152, 142932, 184653, 232660, 316524, 239565, 257836, 172713,
    64554, 316535, 159270, 81305, 46529, 155396, 64801, 152778, 191670, 207498, 316549, 311712,
    254309, 5580, 23825, 102229, 139580, 301104, 283597, 125341, 290388, 276410, 242542, 228463,
    34544, 98616, 300641, 65596, 309508, 303584, 46563, 209184, 172797, 264205, 233107, 316575,
    200683, 142406, 316589, 200697, 98829, 170052, 109289, 308683, 268355, 88041, 233274, 274671,
    316605, 273581, 248427, 186791, 265218, 209433, 120866, 92915, 85071, 133386, 94906, 193017,
    160486, 144838, 204395, 194174, 276875, 249598, 298177, 311436, 192148, 306703, 187009,
    291112, 189422, 316610, 78541, 142495, 295943, 217744, 264362, 207804, 220427, 203875, 24453,
    67000, 195163, 296685, 292151, 316627, 88755, 277814, 276459, 126247, 292770, 238554, 160839,
    197168]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [67383, 170710, 89029, 296303, 276993, 126700, 313384, 255127, 212209, 278618, 219125, 209973,
    307706, 283059, 7380, 307613, 316642, 289567, 184880, 118420, 89536, 233941, 182934, 201625,
    49703, 114314, 201673, 213031, 126816, 164893, 311890, 177518, 316665, 57733, 190234, 177546,
    73969, 277182, 316687, 7621, 187652, 187664, 220887, 234076, 190940, 243203, 260228, 230037,
    259023, 38305, 17369, 187772, 243304, 305709, 17455, 127089, 149780, 316700, 245744, 114824,
    38328, 90116, 76555, 81684, 114924, 286985, 316715, 68588, 278808, 270570, 316732, 297817,
    310526, 38489, 259204, 271666, 294828, 18505, 196025, 38497, 173401, 297446, 309748, 95460,
    264951, 270768, 156106, 167128, 239078, 293828, 213972, 183310, 262981, 134928, 230649,
    234451, 80179, 255864, 45091, 58643, 213314, 313205, 265074, 212293, 108472, 118020, 316743,
    244545, 156154, 286358, 245391, 99818, 150239, 310653, 150314, 99888, 190477, 316760, 231869,
    150436, 101616, 203009]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [204275, 25304, 92293, 32209, 39165, 35114, 8143, 27269, 47100, 69934, 115799, 85091, 35870,
    35154, 25475, 76741, 198453, 74690, 35842, 8264, 173473, 39193, 223952, 109786, 240407, 20402,
    48329, 47139, 32447, 28333, 51649, 8340, 79243, 142199, 47594, 75039, 39374, 234, 36342,
    70057, 45744, 185595, 28418, 482, 50801, 59162, 166482, 156677, 196912, 223597, 253518, 51716,
    33454, 28657, 33517, 100263, 163174, 20570, 154564, 248226, 76141, 85432, 59261, 52913,
    204622, 144997, 9819, 49513, 145373, 154358, 95988, 21181, 79954, 39225, 59347, 116212,
    155081, 116777, 145544, 91356, 52338, 230414, 49572, 36712, 36575, 94507, 33191, 217204,
    204135, 52878, 103088, 151058, 27488, 96209, 22231, 230997, 128268, 37598, 81143, 87344,
    224137, 91308, 48457, 48474, 76120, 52610, 59620, 8947, 76962, 71697, 39506, 218652, 77005,
    203266, 203246, 219310, 151328, 71730, 242011, 100653, 196393, 2358, 119127, 190600, 10557,
    41232, 224240, 186029, 116182, 217281, 261596, 230269, 128993, 206144, 224755, 175521, 218009,
    129386, 4199, 139054, 254100, 208364, 96791, 21344, 102899, 52595, 39776, 38873, 8964, 84837,
    9198, 85601, 191155, 91527, 84925, 271214, 141266, 77918, 281592, 213485, 193682, 72588,
    198081, 261087, 2458, 53583, 36785, 122520, 53083, 224343, 181928, 40580, 86865, 163535,
    11344, 100684, 54773, 29759, 117008, 83601, 222646, 63144, 87221, 248355, 165862, 208532,
    104775, 166769, 102111, 37497, 129444, 124412, 103349, 48675, 151615, 33882, 81021, 83192,
    35352, 138715, 124484, 21973, 236190, 152413, 208316, 224868, 75565, 152509, 122189, 97590,
    204196, 268775, 132193, 280540, 23786, 316778, 84114, 314696, 84143, 98352, 291460, 273420,
    302627, 155511, 169971, 176917, 140263, 266544, 155723, 297140, 133733, 254978, 282071,
    121865, 226398, 262359, 251266, 307298, 34839, 307772, 78920, 230624, 134956, 241175, 241302,
    307377, 218452, 285980, 316791, 307451]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [51574, 39182, 76652, 107442, 141176, 154025, 38852, 102642, 612, 80364, 183636, 20726, 8915,
    33989, 219212, 129304, 26069, 116045, 184932, 85134, 71077, 276357, 146906, 41064, 35121, 182,
    28477, 39481, 52639, 940, 39701, 231806, 272345, 236563, 63059, 30193, 231828, 118713, 71150,
    54799, 239482, 236072, 152253, 118770, 2826, 131966, 131978, 199332, 222462, 62662, 12582,
    141810, 125246, 47825, 153229, 44699, 39113, 101993, 162783]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [184053, 224026, 51574, 51746, 25811, 25345, 76652, 141176, 102642, 184932, 203228, 25565,
    150823, 145662, 116045, 29080, 59131, 70952, 143027, 239482, 35121, 182, 102573, 52639, 77162,
    39701, 272345, 193440, 236563, 29546, 63059, 46050, 146906, 54799, 83656, 223450, 194337,
    131966, 199332, 62662, 41064, 103560, 97925, 316811, 281738, 159507, 297855, 44699]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [20332, 51574, 25525, 39182, 76652, 38852, 80364, 8915, 33989, 107442, 219212, 154331, 33271,
    25665, 129304, 9322, 9364, 185745, 95821, 85134, 59131, 45925, 71083, 59680, 26069, 70952,
    276357, 48104, 28477, 39481, 231806, 199040, 146906, 30193, 22467, 118713, 97167, 100931,
    48957, 118770, 2826, 199332, 222462, 172590, 81163, 41064, 141810, 125246, 316831, 153229,
    277800, 222038, 19077, 39113, 101993]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [32254, 184053, 25345, 141176, 25811, 25416, 102642, 80364, 33271, 612, 8149, 219212, 184932,
    203228, 183636, 154331, 85134, 59131, 59680, 70952, 35302, 41064, 35121, 182, 102573, 29080,
    39481, 20726, 211158, 77162, 39701, 36742, 219282, 185745, 272345, 193440, 236563, 156929,
    29546, 199040, 46050, 146906, 54799, 118770, 194337, 222462, 97925, 73192, 316811, 125246,
    222038, 44699, 19077]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [204275, 25304, 92293, 39165, 27233, 35114, 8143, 8149, 69934, 115799, 35154, 182, 85091, 76741,
    224026, 184053, 198453, 8264, 25345, 223952, 141176, 109786, 32447, 36342, 25565, 20527, 8340,
    28333, 51649, 47594, 20653, 184932, 28416, 20402, 33454, 223597, 51746, 70057, 102642, 33517,
    185595, 59162, 156677, 189798, 163174, 59347, 49513, 207937, 150823, 221, 45744, 253518,
    52427, 85432, 59261, 175137, 142822, 39701, 296845, 21181, 27488, 203228, 76141, 95988, 1215,
    25811, 50801, 116208, 21344, 31907, 230676, 70432, 70952, 145662, 49572, 203246, 29080, 39225,
    107471, 145363, 31797, 145544, 217204, 145072, 825, 28769, 207809, 77001, 9848, 71730, 242011,
    72588, 129444, 224755, 37598, 102573, 143027, 85601, 219310, 271214, 166207, 100653, 141266,
    61279, 213485, 146047, 198081, 2358, 129359, 53583, 36785, 261596, 206144, 143845, 118770,
    222383, 13983, 40959, 122189, 41025, 211930, 158722, 245986, 206337, 118231, 52610, 8947,
    39506, 131353, 129328, 102768, 77918, 21796, 254032, 272347, 193440, 193680, 236563, 110625,
    171994, 29546, 54389, 74941, 30052, 138345, 2458, 300999, 185359, 146906, 194246, 190600,
    53083, 85930, 186029, 181928, 40580, 27841, 116182, 208093, 30242, 23314, 230259, 83567,
    11344, 11387, 100684, 103145, 191443, 185159, 94231, 54773, 54800, 30303, 83601, 193838,
    63144, 40618, 87221, 30364, 37013, 104775, 166777, 102111, 37497, 224646, 77567, 29861,
    224743, 12255, 124412, 80975, 48675, 147101, 83192, 103432, 143636, 138703, 4199, 147599,
    194337, 236190, 158657, 117410, 22784, 235580, 137294, 97592, 151746, 132193, 281389, 97925,
    105669, 316811, 105859, 274465, 65307, 148239, 229877, 215149, 43407, 194979, 193304, 156600,
    316843, 307685, 195389, 278717, 277109, 280131, 210262, 247414, 153622, 44699, 245587, 316851,
    249503, 127661, 270840, 162611, 306565, 298346, 107308, 307451]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [74516, 198015, 32209, 141153, 173473, 35842, 59185, 75897, 100263, 39374, 74690, 51574, 75039,
    248226, 25475, 154564, 8406, 240407, 49905, 154356, 28879, 26019, 20570, 156699, 9620, 33191,
    203362, 144997, 77162, 96258, 283529, 196393, 119140, 80902, 79235, 94507, 52859, 21541,
    71697, 9198, 203266, 77195, 281592, 63059, 130773, 119127, 166670, 171893, 54799, 29759,
    289047, 208532, 138945, 151615, 35352, 81143, 62662, 280530, 281738, 159507, 225760, 266544,
    262355, 114047, 229968, 119688, 162580]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [49822, 74516, 47075, 198015, 141153, 173475, 32209, 39374, 74690, 59185, 154356, 49905, 154564,
    28879, 8406, 144386, 193233, 55412, 33539, 203362, 52338, 77162, 96258, 283529, 119140, 80902,
    169652, 79235, 94507, 48457, 92708, 21541, 9194, 33214, 9599, 9620, 77951, 281592, 26537,
    163492, 63059, 166670, 40558, 171893, 169304, 111327, 86334, 11398, 29759, 229361, 119206,
    86957, 35352, 26934, 62662, 104916, 223628, 280530, 281732, 159507, 182851, 229968, 90696,
    119688, 162580, 306742, 285020]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [74516, 32254, 35870, 141153, 32209, 173473, 154331, 26019, 74690, 100263, 39374, 25475, 8406,
    248226, 20570, 154564, 156699, 166482, 151328, 33191, 59680, 52859, 144997, 129098, 80902,
    254100, 79235, 59131, 36575, 94507, 39752, 52338, 8964, 50138, 116800, 156841, 71697, 9194,
    241824, 77195, 281592, 261574, 156929, 119127, 41232, 128993, 29759, 119206, 208532, 93748,
    35352, 81143, 225760, 266544, 262355, 16630, 34839, 119688]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [49822, 32254, 74516, 198007, 141153, 173475, 59185, 100263, 49905, 248226, 144386, 28879,
    118962, 287152, 55412, 33539, 9039, 39752, 116782, 203362, 144997, 137802, 119140, 11398,
    36575, 145404, 92708, 21541, 1592, 156841, 33214, 244417, 9599, 77195, 281592, 261574, 26537,
    71277, 144977, 234928, 61977, 119127, 257617, 171893, 169304, 111327, 119206, 261544, 223628,
    104936, 169652, 281732, 159507, 225760, 66917, 16630, 306742, 188217]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [81883, 204275, 39165, 92293, 20161, 32254, 47100, 69934, 85091, 76741, 138012, 35870, 35154,
    25475, 80364, 51649, 20402, 25525, 33454, 48329, 35842, 8264, 85134, 25811, 185595, 206323,
    8463, 59131, 45744, 482, 39374, 47139, 39262, 211158, 253518, 47594, 20653, 50801, 234,
    198530, 612, 20570, 28333, 33271, 156677, 39481, 120002, 100263, 248226, 9364, 203228, 183636,
    175137, 123779, 59347, 52595, 217206, 100721, 145544, 26069, 52913, 207712, 204622, 95988,
    230414, 151068, 39225, 116212, 9322, 155081, 116777, 48474, 116800, 21003, 103088, 207809,
    95726, 47401, 52380, 59620, 8964, 76962, 71697, 192772, 31832, 156699, 96209, 108817, 311379,
    12732, 87344, 254100, 224137, 9519, 145373, 59680, 76120, 8947, 91356, 168829, 82979, 185745,
    269247, 22231, 242011, 130414, 171977, 152012, 197070, 83048, 122446, 128268, 41232, 224240,
    217281, 261596, 165862, 224755, 111672, 81143, 72251, 151687, 41064, 185975, 21344, 22958,
    142672, 52937, 38877, 156841, 52902, 191155, 197011, 219310, 151328, 141298, 175263, 29168,
    10941, 110564, 203431, 265550, 40479, 156929, 154685, 10557, 224343, 186029, 231828, 45909,
    22467, 111327, 230269, 93627, 100684, 142715, 54775, 128993, 316878, 71562, 53798, 242050,
    72089, 208532, 100931, 63246, 53944, 155033, 167243, 97272, 93748, 151615, 280486, 143845,
    37598, 78181, 4144, 63345, 61632, 137269, 208586, 124484, 13962, 138732, 235005, 222462,
    139018, 12513, 152509, 124801, 137294, 156525, 151746, 245045, 204196, 169473, 257014, 289893,
    132193, 64288, 23786, 300567, 316803, 125246, 291460, 273420, 257980, 15062, 220316, 267199,
    286736, 133571, 297140, 223041, 254982, 121865, 90668, 99397, 69129, 178257, 128891, 281315,
    178282, 316893, 45107, 165324, 299593, 241302, 252381, 19077, 107070, 101993, 311334, 150288,
    171600, 127891, 307451]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [25304, 115799, 39182, 28477, 20332, 74690, 51693, 196912, 173473, 203143, 95821, 154564, 33191,
    52610, 70952, 96002, 276357, 48104, 246203, 151344, 91550, 248355, 112420, 22056, 94507,
    52859, 204135, 52878, 84837, 85601, 203246, 71730, 174854, 30193, 122520, 116182, 54613,
    168856, 163535, 237729, 48675, 218009, 83192, 4199, 2826, 224868, 81163, 96791, 96804, 268775,
    253571, 152955, 316831, 169971, 262144, 157121, 277800, 133733, 282071, 226394, 119688,
    307381, 39113, 316791, 196892]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25304, 8143, 115799, 8149, 25345, 25416, 32447, 59148, 28657, 52610, 39701, 48379, 154564,
    52859, 70952, 277666, 29544, 94507, 33191, 76141, 50138, 204135, 52878, 49572, 85601, 123863,
    203246, 219282, 71730, 271214, 1727, 204964, 21744, 77918, 193440, 116860, 146906, 194246,
    116182, 163535, 30360, 248355, 48675, 175543, 83192, 4199, 199124, 224868, 96791, 268775,
    307724, 186413, 302627, 155511, 169971, 250199, 176917, 282071, 226394, 316791]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25304, 69940, 92699, 8149, 39182, 82776, 20332, 25416, 70134, 51693, 94171, 59148, 118950,
    222336, 96002, 80469, 91550, 203143, 154564, 96054, 85601, 118313, 48104, 246201, 112420,
    22056, 95821, 94507, 32780, 9218, 25943, 52859, 9117, 204135, 52878, 77129, 797, 203305,
    229243, 123863, 277666, 52206, 311444, 204964, 173738, 21744, 169014, 77264, 116182, 180782,
    119152, 54762, 87020, 48675, 81021, 4054, 199124, 224868, 147632, 81163, 169670, 164202,
    296515, 152959, 220101, 309994, 176917, 155712, 282071, 130153, 221232, 115353, 39113, 45385,
    270937]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [69940, 25345, 8149, 20454, 25416, 59239, 51693, 59148, 153984, 549, 94171, 80256, 80469, 52206,
    118950, 70952, 77151, 85601, 277666, 118313, 311444, 246201, 173738, 29544, 152139, 248826,
    152260, 50138, 204135, 77129, 203305, 123863, 219282, 71730, 143105, 204964, 21744, 77918,
    193440, 85808, 174854, 237528, 83567, 237729, 63273, 214448, 48675, 81021, 4054, 147632,
    97476, 199669, 155322, 188383, 307724, 186413, 152955, 169866, 253863, 312932, 155712, 221232,
    115353, 180102, 297500, 298841, 45385, 270937]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [92293, 27233, 8149, 32254, 8143, 35870, 47158, 173475, 138012, 224026, 20454, 20527, 109786,
    25345, 221, 8264, 48379, 51773, 33454, 217460, 198530, 362, 32447, 154331, 59148, 29080,
    175153, 70057, 32340, 237452, 25815, 59347, 45744, 59655, 59162, 59131, 82870, 211158, 50801,
    25416, 100263, 207726, 223597, 248226, 70952, 168385, 21181, 234, 20872, 59261, 49513, 116212,
    39752, 277666, 10041, 219282, 203228, 144997, 1215, 244417, 31752, 228197, 39701, 214167,
    224203, 129098, 71730, 52380, 38778, 52913, 50138, 116800, 145072, 77005, 123863, 36742,
    131353, 141298, 219313, 185745, 311379, 141266, 72588, 261574, 121453, 199040, 46050, 36785,
    224755, 47401, 59680, 8947, 156841, 1562, 191155, 129328, 95284, 77918, 152004, 74931, 122309,
    80610, 129421, 129359, 119127, 146906, 194246, 119206, 208532, 212176, 124758, 81021, 265595,
    122189, 41024, 185975, 9308, 31797, 142672, 145404, 156699, 280377, 204964, 294525, 29168,
    21744, 22309, 281592, 213485, 122078, 123941, 110625, 29544, 2165, 30052, 61954, 30104,
    185359, 128268, 186029, 154986, 289874, 230259, 100684, 316878, 13230, 271294, 253541, 97272,
    214448, 86600, 203608, 143845, 278100, 92772, 158096, 22784, 151746, 152583, 158722, 286273,
    232337, 38877, 129319, 84927, 29458, 96098, 180259, 83499, 218219, 53264, 193440, 193680,
    147479, 174854, 154685, 11128, 131417, 300999, 61984, 257617, 94653, 10557, 26227, 169304,
    217157, 111327, 83567, 11992, 83601, 193830, 117049, 30360, 32078, 237729, 4912, 63821,
    224743, 78083, 131884, 143829, 48675, 175543, 54051, 12336, 138703, 4144, 141611, 208586,
    111092, 158657, 235580, 137294, 172617, 204196, 111969, 2933, 246180, 224682, 135388, 108084,
    159021, 97925, 271327, 316900, 235130, 14269, 316811, 172666, 307724, 219887, 14532, 293111,
    137513, 65307, 169842, 314506, 316916, 106281, 190743, 308611, 192966, 200639, 159947, 15311,
    84341, 200995, 312932, 295332, 262275, 133795, 275167, 174393, 56943, 292965, 262355, 307685,
    16617, 16630, 89200, 38245, 278717, 57491, 114222, 121574, 114253, 114285, 260883, 306382,
    313334, 261219, 275991, 7650, 44361, 17120, 121132, 89945, 149577, 44604, 153618, 316936,
    44699, 46783, 79789, 293727, 211775, 257273, 69129, 128891, 306565, 311332, 293865, 45385,
    150288, 102002, 69525, 234764, 107308]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [204275, 39165, 25304, 76741, 35114, 85091, 69934, 184053, 198453, 115799, 47100, 36342, 51649,
    47594, 25475, 20653, 28333, 20402, 47139, 102642, 39374, 85134, 185595, 183636, 156677,
    175137, 150823, 253518, 8340, 79235, 25565, 76141, 204622, 230414, 70602, 142822, 21344,
    52859, 217204, 103088, 118962, 102573, 76120, 52610, 76962, 49572, 207809, 85601, 203246,
    9848, 151058, 219310, 242011, 236563, 85849, 2358, 261099, 103145, 128993, 81143, 145544,
    91356, 8964, 71697, 151328, 271214, 51337, 72477, 175263, 61279, 265550, 154899, 198081,
    171994, 83048, 144977, 261087, 224730, 144206, 100519, 53083, 116182, 261596, 111470, 184592,
    87221, 77567, 129444, 155033, 167247, 63825, 93748, 87305, 118770, 83192, 63345, 199124,
    40959, 63477, 97592, 245045, 188383, 268775, 132193, 64288, 186413, 302627, 250199, 302445,
    222038, 277109, 259368, 316953, 210262, 34839, 245587, 281315, 307451]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [0, 204275, 74516, 85091, 35114, 76741, 198007, 35154, 198453, 25304, 115799, 141176, 184932,
    69914, 49822, 51649, 28333, 20653, 175137, 185595, 25565, 156677, 145160, 102642, 189798,
    102573, 222163, 222347, 217204, 9599, 85917, 144386, 203362, 76141, 52610, 92708, 207809,
    85601, 203246, 9848, 219310, 2358, 137802, 103145, 245986, 206351, 70432, 21541, 1592, 33214,
    77151, 49572, 242011, 60964, 61279, 144977, 234928, 61977, 53583, 248355, 104775, 83192,
    81145, 13983, 40959, 97592, 174948, 211930, 64231, 132193, 237904, 237934, 105859, 186413,
    282871, 193304, 156600, 315504, 260074, 277109, 309175, 210262, 247414, 316851]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [81883, 36315, 0, 20161, 47100, 185595, 118950, 69940, 144386, 20653, 47139, 102663, 52610,
    77129, 10941, 20727, 224137, 9117, 76962, 71697, 168825, 60607, 265550, 54389, 83048, 63825,
    152260, 147632, 174948, 193748, 142573, 94717, 23670, 3054, 81191, 316970, 67347, 272931]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [36315, 0, 69962, 74516, 115813, 27248, 198007, 31743, 20161, 49822, 69940, 69914, 75865, 47139,
    28333, 25447, 20440, 118202, 85134, 102642, 206351, 102663, 77129, 85917, 59239, 25565,
    130477, 9848, 35966, 144977, 144386, 9039, 20964, 50892, 96252, 52937, 52610, 197460, 70602,
    123838, 60964, 304941, 261099, 137802, 37549, 152260, 109876, 9117, 60607, 265550, 171994,
    11739, 120463, 234928, 61977, 103145, 71562, 248355, 77567, 37532, 204315, 138954, 248837,
    222462, 111896, 142573, 4422, 94717, 84355, 155775, 316988, 304006, 113590, 128612, 201538,
    89243, 222038, 205692, 316999, 31308, 317019]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [74516, 79157, 8105, 25234, 25293, 217009, 27233, 8149, 35154, 115799, 49822, 198453, 115813,
    32298, 272308, 232, 33436, 51817, 115835, 59080, 51746, 70259, 20378, 59162, 29080, 32447,
    95131, 51867, 203228, 102642, 25565, 31699, 95146, 20489, 8478, 108780, 28657, 94453, 121999,
    20773, 219226, 25699, 145223, 277748, 109864, 20964, 92465, 198420, 150823, 28558, 288397,
    26061, 1137, 75053, 230676, 52648, 92708, 168064, 85588, 245986, 45816, 50884, 156841, 1367,
    96252, 142672, 110375, 203362, 70432, 70952, 52387, 116782, 217975, 38943, 52495, 52520,
    118164, 1690, 33214, 49578, 272328, 184947, 21222, 26344, 20886, 1215, 110134, 207982, 163301,
    189863, 197460, 279481, 9599, 35966, 28807, 9902, 76026, 218652, 84792, 204571, 163291, 9848,
    224203, 21181, 219252, 60313, 48424, 59942, 287152, 39649, 9006, 39701, 231941, 166054,
    145506, 984, 95284, 22309, 53264, 123455, 110625, 92581, 3401, 2165, 222384, 71861, 246230,
    300999, 53583, 192785, 21744, 110457, 77955, 180259, 10324, 61908, 180641, 53430, 223972,
    152019, 26537, 156929, 154677, 257439, 173931, 74941, 41230, 172281, 155246, 137802, 123617,
    40561, 116302, 85962, 214256, 218694, 129328, 82491, 53153, 222196, 221707, 232101, 29544,
    30052, 265520, 61954, 61977, 129351, 61984, 257617, 94653, 11854, 85930, 146242, 156972,
    151280, 111327, 182036, 11387, 103145, 53743, 71537, 212621, 240144, 12091, 119206, 30337,
    37013, 261544, 237649, 32078, 237729, 30421, 29861, 63821, 224743, 235062, 199255, 80952,
    55412, 143636, 219310, 75191, 1952, 96298, 39982, 221613, 154851, 145984, 207831, 91246,
    198826, 2240, 206758, 77240, 223381, 248100, 122442, 48838, 169304, 173876, 268551, 86337,
    104960, 231490, 163373, 217527, 208489, 214345, 141543, 29353, 82625, 55019, 218487, 206114,
    37047, 224495, 276379, 21959, 122473, 3913, 86996, 143829, 107882, 175543, 103432, 199287,
    141423, 77638, 131701, 107950, 111092, 79453, 146391, 269058, 222383, 179160, 128457, 213601,
    23647, 97518, 111896, 211930, 158722, 13589, 142569, 232310, 265577, 93814, 94397, 144718,
    12869, 30652, 131353, 102768, 94208, 123152, 224358, 34074, 54675, 230259, 141522, 122579,
    213553, 289024, 169062, 33813, 97035, 124650, 117039, 158554, 86914, 237727, 163915, 107819,
    30391, 76292, 241734, 55059, 122620, 3863, 77567, 141576, 299013, 80765, 138703, 151621,
    111657, 146413, 205924, 158657, 79470, 62592, 289060, 232262, 4363, 295603, 235580, 62721,
    237002, 103507, 204196, 37091, 259642, 77351, 72306, 94717, 29963, 50322, 96900, 257703,
    232345, 169186, 63695, 185203, 83962, 118399, 55836, 78030, 76278, 62413, 214507, 34334, 2880,
    240452, 265595, 46433, 132007, 62853, 124843, 287470, 186169, 273502, 281389, 268831, 253599,
    97993, 5178, 166824, 98005, 252154, 278241, 184216, 317037, 310885, 105859, 132373, 64664,
    306718, 317040, 291841, 317064, 282871, 292719, 310770, 240847, 317086, 14710, 51095, 317089,
    290911, 209041, 317108, 317121, 84238, 159654, 88192, 88223, 198204, 194779, 279615, 66318,
    209361, 94839, 286680, 15607, 300734, 128507, 196603, 226143, 88408, 267104, 141937, 94312,
    302045, 6115, 281914, 42807, 317144, 240730, 233424, 94894, 280292, 317167, 317182, 133444,
    200912, 245833, 286726, 271993, 193304, 160500, 126079, 274891, 317184, 6776, 275974, 50485,
    277521, 148702, 241089, 279184, 6843, 140361, 317214, 265755, 317224, 66917, 148893, 304270,
    195237, 164672, 113473, 264524, 160688, 126306, 195256, 6892, 6936, 126374]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [302101, 261128, 16308, 177372, 170687, 113590, 7144, 149149, 149177, 284457, 187286, 201524,
    113733, 292965, 201538, 265886, 286832, 266513, 291500, 287122, 161138, 251070, 268920,
    284702, 126700, 140663, 255127, 226725, 277048, 233831, 283403, 57142, 89329, 289504, 16815,
    307706, 308306, 278717, 307213, 188729, 137720, 121574, 201625, 44109, 201673, 50533, 134290,
    233962, 302476, 44258, 316665, 73969, 220869, 294545, 238880, 267460, 140939, 268934, 149484,
    221031, 134525, 149559, 227038, 170992, 171011, 121148, 317235, 306481, 315091, 228721,
    153622, 295973, 44697, 307772, 317253, 188824, 255675, 227227, 281448, 165000, 157363, 271864,
    270570, 121264, 8050, 307564, 294794, 195961, 317270, 106745, 58326, 221170, 317284, 306534,
    259450, 202465, 251478, 300157, 34896, 31511, 18503, 227439, 18583, 185300, 95460, 317303,
    258632, 314171, 157413, 239078, 150056, 99545, 162611, 306742, 306565, 90844, 297500, 311334,
    192496, 45348, 293857, 150314, 127874, 156655, 128915, 317318, 244388, 19576, 282488, 128949,
    286037, 288201, 293876, 285020, 192550, 19855, 251830, 293973, 189704, 19912, 276344, 19969,
    306678]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [31660, 8143, 92293, 28303, 58950, 69962, 20205, 25345, 58965, 138012, 154532, 85091, 141153,
    76741, 58985, 8264, 109786, 28333, 198007, 28416, 184932, 224026, 70193, 144386, 20232,
    224055, 20655, 228193, 221, 207890, 217456, 70057, 49905, 92306, 33454, 79308, 51851, 253518,
    248208, 217492, 223597, 141176, 102573, 237452, 20440, 9039, 52610, 38873, 85447, 107471,
    189798, 142824, 47275, 198531, 223952, 261474, 49513, 47315, 1287, 59730, 102351, 116208,
    52719, 276697, 118185, 33539, 207937, 157554, 151312, 189018, 25811, 27559, 31907, 52427,
    52507, 82851, 39506, 204649, 60057, 76904, 52177, 222163, 95698, 59997, 21541, 203246, 9620,
    119778, 256868, 173661, 203331, 70795, 71691, 50138, 145072, 116120, 84910, 30022, 217270,
    11398, 218173, 206337, 70833, 1072, 28769, 143027, 75965, 27479, 27488, 71730, 141266, 257677,
    110582, 61279, 71277, 54389, 189203, 191071, 72609, 118693, 2358, 234928, 1850, 94549, 169538,
    53083, 208093, 119140, 141609, 169652, 224686, 112045, 26288, 33295, 279989, 39763, 75141,
    108900, 96258, 21796, 213485, 72588, 168952, 266413, 243990, 258771, 62008, 248146, 30174,
    121459, 116277, 83567, 111422, 269138, 54773, 83586, 30303, 124292, 117049, 92870, 93479,
    112297, 224646, 163921, 86957, 3942, 12296, 33880, 81021, 199098, 147599, 63918, 117410,
    13983, 72239, 12635, 179176, 203463, 141662, 190771, 180314, 122661, 71058, 156867, 77918,
    146778, 53312, 95647, 174854, 171994, 11128, 146906, 194246, 121519, 269054, 94589, 94231,
    54800, 158276, 104775, 13262, 107827, 102111, 102978, 37517, 121753, 194328, 4199, 40823,
    131950, 33924, 40959, 221788, 22784, 111861, 122189, 174948, 93248, 124549, 41025, 223628,
    307573, 74980, 158469, 71615, 261678, 97925, 271327, 14324, 159270, 78321, 46529, 176220,
    207498, 303086, 66175, 66334, 305405, 160358, 75669, 229877, 279681, 6611, 43407, 192137,
    32168, 294604, 280883, 238381, 280900, 280912, 293008, 307027, 296685, 6901, 160839, 160903,
    226554, 275167, 180329, 126462, 24562, 236385, 305520, 262410, 313388, 67768, 216965, 121067,
    7322, 229968, 307603, 134212, 89536, 114285, 213031, 311890, 244238, 201714, 281172, 57787,
    220860, 314124, 126940, 190940, 243203, 201907, 280131, 270396, 316851, 121244, 149950,
    253085, 279442, 278835, 294801, 313123, 305823, 317342, 316732, 298280, 297817, 127464,
    173401, 173408, 215994, 202622, 292824, 127661, 317355, 270840, 230648, 255864, 294454,
    156178, 316760, 231869, 313286, 292982, 91045, 271054]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [204275, 39165, 25304, 47075, 20118, 81895, 69926, 69914, 35114, 51565, 47594, 28319, 182,
    51649, 59185, 204289, 25760, 39225, 142160, 20402, 207703, 59347, 28879, 145178, 36457,
    120304, 52338, 85601, 85432, 84975, 79331, 76141, 9389, 166231, 92329, 45744, 36575, 21244,
    59748, 77001, 242011, 77213, 198081, 10431, 138345, 116471, 166670, 154071, 116182, 11344,
    63758, 29759, 211253, 228960, 193838, 37424, 197946, 26785, 35352, 13520, 97644, 317370,
    284822, 306703, 204505, 182851, 68340, 210747, 181464, 82173]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [0, 51544, 47075, 69926, 25304, 69, 32250, 203, 51649, 47594, 75870, 20454, 20576, 59185, 28879,
    85601, 36611, 154904, 84975, 32680, 287523, 60252, 145813, 145178, 51947, 77151, 136588,
    165730, 168105, 229504, 4701, 74591, 32331, 75840, 36575, 143608, 86172, 204145, 77213, 10431,
    304941, 228335, 116471, 85917, 63758, 228962, 179091, 197946, 158781, 204315, 217960, 194317,
    232560, 146368, 46476, 41818, 305373, 262077, 182851, 282114, 260633, 187965, 74122]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [0, 204275, 81895, 25304, 69914, 69926, 48301, 28319, 173475, 32250, 25373, 51649, 51565, 47594,
    182, 204289, 32312, 142160, 20454, 31790, 59185, 50801, 59347, 85367, 28879, 85432, 80610,
    207703, 39752, 79331, 85601, 143608, 229088, 85917, 166231, 104193, 92329, 32709, 45744,
    59278, 21244, 59748, 76141, 77151, 60699, 242011, 77213, 304941, 138345, 116471, 219539,
    197946, 26785, 204315, 46371, 249910, 104936, 284822, 306703, 16630, 282114]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [0, 27248, 25304, 81895, 25373, 228144, 48301, 20211, 32250, 69914, 203, 20454, 20576, 626,
    81907, 31791, 79331, 228258, 74591, 207703, 39752, 154904, 219539, 92329, 47144, 198654, 9389,
    77151, 82671, 136588, 80247, 143608, 4798, 240424, 304941, 84975, 204315, 59278, 21244,
    145333, 60252, 86172, 165730, 146843, 228335, 261093, 158781, 26785, 194317, 107705, 37679,
    151701, 104940, 292770, 155775, 177397, 182851, 16630, 239709, 282114, 68249, 264728, 187965]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [0, 8143, 69914, 20205, 32250, 20211, 69, 58950, 69962, 92293, 25345, 138012, 25373, 33227,
    224055, 58985, 207, 58965, 70018, 184932, 47158, 154044, 76741, 92306, 20576, 8264, 70193,
    20454, 81907, 168017, 228193, 217456, 221, 198007, 79308, 198531, 224026, 31791, 75840, 49905,
    32709, 237452, 59132, 184436, 1287, 8800, 9039, 151203, 38877, 119778, 20232, 118185, 198573,
    70660, 256868, 25811, 222163, 261474, 95698, 157554, 60035, 70833, 204649, 102572, 602,
    116208, 208109, 36493, 60057, 82671, 136588, 84910, 74591, 223952, 20440, 218173, 47315,
    102663, 145072, 154621, 180753, 239362, 10001, 80247, 173661, 52427, 77151, 224164, 9839,
    110682, 84975, 222347, 33239, 141233, 52904, 75965, 60252, 154382, 2050, 154904, 221674,
    229504, 304941, 234928, 80595, 130773, 169536, 62008, 119140, 33295, 52359, 203335, 206337,
    70795, 50138, 21541, 116357, 27479, 143608, 142867, 151405, 4798, 86172, 165730, 21796,
    198447, 61279, 94483, 128288, 197003, 138315, 240424, 120679, 189203, 266413, 118693, 168965,
    2358, 94549, 28998, 53050, 217515, 30128, 182272, 54800, 158781, 204315, 217960, 103453,
    169660, 111978, 112045, 1070, 1490, 1996, 168903, 157745, 146778, 50053, 168952, 95647,
    171994, 168105, 11114, 50966, 2212, 169284, 121519, 269054, 217304, 208444, 234954, 120723,
    97123, 97179, 251920, 3797, 102097, 224646, 230507, 3942, 107853, 101743, 194317, 81021,
    232560, 13429, 107705, 244595, 4199, 40810, 22689, 26934, 72239, 12635, 152516, 124549,
    179176, 46476, 74980, 41535, 169144, 224686, 41818, 143672, 296916, 236628, 306763, 256657,
    97925, 218581, 14324, 147767, 218879, 160179, 267096, 66334, 15595, 137585, 262077, 84394,
    287820, 317383, 291146, 252881, 308816, 6901, 136427, 160903, 180329, 177397, 182851, 313388,
    7191, 282114, 121067, 226935, 313024, 244224, 243164, 190940, 17322, 38292, 68249, 161721,
    280139, 253048, 234255, 255724, 268658, 187965]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [51544, 27269, 69926, 47075, 141176, 109786, 70057, 136959, 75870, 28303, 141153, 144386, 31907,
    217042, 85091, 47594, 198693, 28333, 51947, 184401, 69982, 52784, 287523, 236546, 22341,
    116471, 83567, 59997, 27559, 28879, 54389, 10431, 54773, 248827, 124758, 13520, 72251, 169128,
    66175, 280912, 282730, 281052, 216965, 231224, 226902, 197410, 279442]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [8094]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [27248, 228144, 136959, 109786, 28303, 192669, 277981, 144386, 70057, 107471, 207703, 174902,
    59278, 39752, 116395, 28333, 207890, 656, 36600, 230415, 110555, 52888, 230978, 11128, 54389,
    117049, 93479, 26785, 131898, 124758, 147599, 79286, 109477, 151701, 98490, 66175, 280912,
    296685, 281052, 16630, 239709, 226902, 114285, 217813, 293560, 314124, 130240, 277962, 197410,
    279442]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [36315, 27269, 20520, 36349, 74570, 47075, 192669, 277981, 144386, 31885, 79175, 185600, 109893,
    207904, 656, 27664, 80879, 59278, 52128, 288304, 39752, 110555, 83500, 116395, 8246, 20509,
    36553, 85343, 21244, 22959, 145420, 39799, 74736, 236546, 129692, 277432, 172211, 29522,
    54389, 22341, 136662, 72609, 236582, 54799, 194292, 117049, 26785, 248827, 225001, 63342,
    191499, 165755, 151701, 96791, 51056, 176941, 280912, 160824, 293408, 143583, 134231, 135720,
    277962, 255742]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [0, 27248, 8143, 228144, 81895, 69914, 20205, 32254, 58950, 69962, 92293, 203, 25373, 109786,
    138012, 136959, 154044, 25345, 154532, 20454, 47158, 221, 198007, 144386, 92329, 82870, 82194,
    207890, 70057, 228197, 59347, 109893, 9039, 198599, 692, 224026, 245800, 31790, 51851, 261474,
    228258, 237452, 59148, 20440, 33479, 222163, 157554, 32709, 1287, 25815, 207703, 47315, 52719,
    102663, 52902, 77151, 189018, 33295, 9298, 39752, 79331, 82851, 28769, 257649, 74869, 80410,
    217456, 95698, 206351, 52888, 207726, 9839, 144977, 1850, 219539, 62008, 85917, 71058, 116228,
    70660, 50138, 145333, 71730, 60796, 304941, 168965, 234928, 174902, 206633, 37549, 204315,
    59278, 70795, 1490, 1562, 75965, 256870, 32479, 60680, 141266, 77918, 172182, 197003, 123941,
    188288, 72609, 152045, 266642, 205066, 294560, 278081, 112330, 26785, 230507, 158377, 124758,
    40994, 104193, 21244, 1070, 145412, 76980, 60057, 146778, 174854, 230982, 11128, 118693,
    243990, 83567, 11992, 108624, 12065, 117049, 86038, 13230, 29799, 237820, 167341, 93720,
    131898, 40707, 194317, 81021, 13429, 121537, 147159, 121782, 37679, 72239, 244039, 104940,
    203463, 74976, 167264, 94730, 169144, 190629, 224682, 261678, 306763, 236808, 261752, 167383,
    97925, 315805, 240506, 194959, 204395, 296685, 295160, 292780, 155775, 267286, 160839, 92179,
    275167, 56925, 16630, 161294, 134104, 216965, 282114, 226882, 95090, 307603, 184880, 114285,
    49721, 89599, 243125, 234076, 280131, 316999, 270396, 177848, 277962, 195907]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [31660, 76741, 28303, 8264, 224055, 58985, 58965, 85091, 142160, 51565, 184932, 204289, 145160,
    70193, 28333, 49513, 276697, 141176, 20653, 50801, 33539, 32680, 102351, 121705, 118185,
    45744, 189798, 116208, 52380, 76141, 82672, 198531, 223952, 59730, 203246, 84910, 30022,
    108900, 61279, 189203, 191071, 229088, 166231, 122661, 59748, 52610, 21541, 244417, 279989,
    60699, 2018, 77213, 54389, 157777, 266413, 136089, 2358, 121519, 30303, 248355, 224646, 3970,
    33880, 124447, 158096, 86629, 158469, 4643, 75586, 207498, 6901, 133795, 316988, 160903,
    126462, 89029, 89044, 262410, 89200, 126721, 136172, 67768, 217645, 277109, 311890, 244238,
    126940, 44361, 316851, 253085]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [76741, 224055, 8246, 8264, 58985, 192669, 81907, 277981, 58965, 184932, 74591, 47144, 39204,
    70193, 33539, 49513, 276697, 118185, 75840, 230415, 92306, 20576, 198531, 82798, 107471,
    102351, 198654, 208109, 224164, 80247, 223952, 116208, 120284, 21541, 39801, 60252, 146843,
    240424, 191071, 131557, 261093, 169536, 107853, 111568, 151701, 169652, 82671, 84910, 40461,
    61279, 154904, 168105, 157777, 266413, 136089, 2358, 228391, 121519, 63758, 86466, 224646,
    158781, 3970, 33880, 107705, 23598, 12635, 152516, 156801, 307573, 164060, 282578, 176220,
    317398, 160903, 177397, 262410, 290024, 187441, 239709, 195475, 317421, 244238, 293560,
    126940, 197410, 187965]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [36315, 35870, 33216, 31660, 58985, 8264, 58961, 277981, 69940, 8246, 59655, 118185, 121705,
    276697, 192669, 59239, 52380, 52937, 75865, 49513, 9572, 121453, 119127, 198530, 45744, 59131,
    25447, 76143, 80806, 121733, 82672, 61279, 229088, 261099, 79308, 52610, 77129, 82671, 163242,
    60607, 191071, 189250, 253541, 37532, 155021, 166231, 248837, 191409, 86629, 307573, 84355,
    316988, 304006, 273625, 89200, 239709, 211595, 164893, 293560, 44361, 205692, 317435, 317019,
    171179, 31401, 187965]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8217, 8246, 192669, 277981, 39457, 184932, 33539, 25447, 20509, 70018, 20232, 74591, 51962,
    59655, 39204, 75865, 123767, 49952, 45925, 82798, 59239, 120284, 169536, 20576, 102351,
    198654, 39801, 230415, 224164, 121733, 9572, 80247, 59131, 116208, 21541, 3189, 154904,
    110716, 131557, 251898, 261093, 107853, 151701, 248767, 122667, 1011, 208109, 77129, 82671,
    163242, 84910, 83096, 49984, 40461, 207191, 61279, 168105, 240424, 266413, 50966, 228391,
    121519, 23362, 230489, 184561, 86466, 55945, 224646, 155021, 12248, 142721, 229415, 107705,
    23598, 141641, 132076, 152516, 171931, 253841, 87107, 5288, 84179, 66710, 239690, 177397,
    197515, 290024, 187441, 89200, 239709, 135708, 244238, 89889, 235864, 293560, 223883, 114868,
    171179, 31401, 187965, 227271]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [0, 27248, 228144, 81895, 69914, 32250, 58950, 69962, 25373, 25353, 20520, 58965, 138012, 207,
    144386, 81907, 20454, 184932, 8246, 221, 47158, 70018, 192669, 20232, 277981, 198007, 118185,
    51997, 47144, 261474, 82798, 20509, 39457, 32359, 9039, 8800, 198599, 39481, 109893, 245800,
    74591, 20576, 228197, 84805, 39345, 692, 75840, 70660, 31791, 33539, 51851, 222163, 123767,
    157554, 60191, 52440, 80443, 39204, 240185, 129692, 32709, 207703, 50138, 32809, 82615, 82671,
    256870, 59278, 102351, 1011, 33239, 59590, 3117, 39801, 145485, 77151, 224164, 213077, 266593,
    169536, 62008, 20440, 198654, 102663, 151083, 230415, 121733, 145333, 9839, 110041, 80247,
    110716, 85917, 203335, 39752, 163279, 52888, 50922, 52915, 141233, 21541, 52902, 75957,
    198447, 199457, 144977, 266413, 304941, 263734, 2358, 266642, 55194, 82315, 111568, 206337,
    208109, 1070, 145412, 21272, 36651, 116357, 1562, 3189, 4798, 84937, 110555, 21835, 154904,
    197003, 221674, 82443, 168105, 240424, 136089, 228391, 261093, 23362, 117049, 86466, 142293,
    224646, 158781, 167341, 204315, 107853, 242164, 263681, 4199, 4292, 151701, 94724, 5161,
    122667, 75022, 9298, 21244, 39539, 1490, 60680, 40461, 235717, 10950, 11685, 60954, 172211,
    61311, 36770, 157777, 50966, 2212, 165504, 156740, 119088, 223067, 121519, 208444, 142546,
    97179, 93479, 112297, 30360, 278133, 30445, 111547, 37549, 285316, 26785, 230507, 12248,
    240432, 93720, 101743, 131898, 194317, 124758, 81021, 13429, 107705, 23598, 299858, 199319,
    40880, 109477, 23606, 128380, 165755, 26934, 121782, 124797, 263710, 12635, 152516, 62778,
    156801, 104940, 169660, 203463, 253841, 87107, 118654, 13714, 199411, 155064, 116759, 232592,
    315805, 125323, 312255, 260811, 294897, 88441, 56386, 280829, 84394, 215185, 226302, 276645,
    280912, 291146, 261439, 308816, 317446, 262261, 267286, 160824, 136427, 160903, 177397,
    161165, 209903, 283030, 290024, 16630, 187441, 239709, 314258, 282114, 299441, 161352, 114285,
    57567, 217813, 281074, 244238, 89889, 235864, 241139, 135720, 280139, 164934, 270396, 122935,
    277962, 57930, 276224, 195907, 187965]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [8143, 20205, 92293, 20211, 109786, 136959, 76741, 33227, 70057, 8264, 237452, 31885, 47315,
    79331, 77129, 180753, 154044, 80410, 626, 95698, 1287, 60057, 207890, 198531, 223952, 116208,
    120284, 33295, 52719, 70795, 82851, 154621, 136588, 239362, 61279, 234928, 1850, 70193, 36493,
    76980, 60252, 163242, 84910, 154382, 168903, 146778, 123941, 11128, 168965, 228335, 12065,
    217960, 3970, 244595, 37679, 169144, 306763, 97925, 262410, 195475, 75698, 79763, 226882]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [36315, 27269, 20211, 224040, 69, 166045, 74570, 92293, 36349, 31885, 33227, 8264, 168017,
    217456, 95698, 60057, 93587, 237452, 185600, 223952, 52128, 249762, 180753, 61279, 207904,
    1287, 36600, 74736, 154621, 136588, 95309, 79700, 234928, 36553, 145241, 116208, 100408,
    36493, 60252, 1223, 84910, 239362, 146778, 234916, 116395, 168965, 269054, 182272, 194292,
    41294, 104775, 29876, 41535, 252170, 94906, 311053, 313388]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [8143, 92293, 109786, 82870, 70057, 59347, 59239, 51962, 31885, 145241, 45925, 9700, 9572,
    207890, 75865, 80410, 207904, 626, 95698, 77129, 80477, 60057, 163242, 217492, 283508, 120284,
    207726, 76980, 36612, 234928, 1850, 141641, 104193, 84910, 27615, 25895, 61279, 207345, 11128,
    246055, 50946, 251898, 11992, 55945, 112330, 29876, 23491, 132076, 37679, 12657, 171931,
    169144, 306763, 236808, 138043, 5288, 204395, 81527, 309321, 244482, 75698, 79763, 226882,
    306427, 243098, 36056, 114868, 227271]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [36315, 25276, 25255, 20211, 154532, 69, 31885, 36349, 33227, 168017, 76709, 74599, 59239, 8820,
    110224, 135313, 28433, 27742, 77129, 21059, 163242, 36331, 35533, 207904, 36612, 79700,
    116395, 3462, 234928, 36553, 27369, 145241, 36493, 154621, 1223, 84910, 25895, 234916, 110895,
    11128, 33345, 50946, 182272, 41294, 29876, 23491, 37679, 203641, 105351, 171931, 147364,
    51058, 41535, 244482, 313388, 306427, 243098, 36056, 275530]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [0, 79157, 27248, 20161, 35870, 69940, 32254, 39182, 28319, 8219, 75865, 118950, 33216, 28333,
    206553, 109800, 25551, 47594, 277977, 203185, 232, 70057, 20872, 81947, 80410, 51867, 49910,
    47139, 141215, 109876, 198530, 8478, 59239, 8571, 223963, 145143, 79831, 45771, 45744, 59131,
    25416, 59148, 50791, 39481, 8463, 48401, 138142, 130983, 115942, 157530, 82870, 8821, 59655,
    51435, 130477, 20829, 1562, 203331, 70867, 52915, 9117, 131013, 9784, 75957, 121733, 52937,
    151312, 145086, 59860, 80808, 168385, 33989, 75120, 10020, 80256, 145689, 45779, 77151, 82960,
    154632, 118202, 151054, 27577, 93331, 82615, 191155, 20923, 276697, 47401, 9960, 59680,
    145396, 103088, 156699, 9766, 9308, 22958, 144177, 207712, 26362, 76962, 156841, 80469, 80453,
    224203, 116228, 100608, 116800, 77129, 266593, 21153, 185745, 168383, 151809, 82491, 85659,
    122309, 30104, 206781, 246226, 109971, 141298, 33761, 214256, 129328, 40421, 135396, 11071,
    199040, 304941, 189217, 182081, 129421, 119127, 269247, 49599, 60496, 131166, 232085, 204964,
    179057, 190575, 77195, 294525, 29168, 54267, 51199, 92835, 252757, 156724, 199455, 60607,
    263744, 143796, 121453, 280429, 165508, 216386, 243990, 157806, 169269, 223067, 261099,
    224257, 74916, 53153, 77066, 219335, 123941, 21895, 223972, 174854, 156929, 92581, 36774,
    120717, 268551, 111354, 231450, 100817, 137841, 191343, 163452, 172470, 108939, 124313,
    124323, 199572, 53798, 158039, 119206, 169396, 55019, 263789, 208532, 13265, 237806, 253541,
    166231, 299013, 53918, 2722, 111039, 22621, 248837, 81017, 63886, 224785, 83200, 13915, 22646,
    4183, 81082, 141641, 13517, 253749, 151687, 266758, 124801, 86668, 158135, 130017, 40365,
    213630, 101004, 121654, 122221, 208369, 54125, 4508, 94717, 23670, 190629, 118645, 41598,
    101710, 21744, 85778, 54316, 53565, 55854, 138425, 142713, 29774, 163647, 131649, 232384,
    103216, 166753, 37447, 124678, 158326, 131825, 182174, 249413, 199663, 119226, 97253, 317465,
    37532, 86950, 158377, 3903, 224755, 152224, 93748, 2758, 143829, 212176, 48675, 27877, 12336,
    120762, 13446, 77686, 193358, 107985, 40936, 222462, 117408, 147632, 136140, 188383, 207732,
    62849, 93814, 12829, 246180, 56054, 224694, 208426, 13752, 12950, 151409, 212607, 86943,
    117173, 80989, 280486, 214481, 109474, 82322, 12657, 237009, 241992, 307573, 199774, 50322,
    169196, 13717, 199411, 13731, 164029, 261691, 257014, 305142, 218289, 296946, 64136, 257024,
    30745, 269390, 317481, 175883, 252799, 316908, 237140, 225235, 175944, 139351, 64427, 159097,
    317027, 316524, 303832, 164202, 87749, 168236, 5243, 200174, 310677, 269499, 172730, 206233,
    250043, 190014, 311624, 317498, 155402, 214793, 248138, 256066, 280587, 235180, 132555,
    176172, 98284, 84143, 51095, 209005, 193870, 42163, 35777, 182479, 232889, 232908, 218842,
    244882, 65207, 317504, 317531, 188593, 242515, 237215, 176416, 228463, 193880, 249635, 292596,
    179528, 317551, 159807, 194676, 191854, 309898, 316561, 15062, 225793, 316589, 293001, 164440,
    176519, 198171, 65876, 125444, 133033, 269609, 88041, 15232, 209251, 317562, 66037, 15311,
    286114, 262007, 288400, 66205, 73542, 244129, 186685, 160348, 112887, 186791, 133277, 56386,
    285482, 283743, 160427, 276830, 278425, 267199, 125840, 6324, 286249, 298402, 84355, 317577,
    240347, 239964, 295700, 43215, 43254, 120904, 56589, 194170, 265707, 241756, 215180, 279681,
    238354, 317593, 276897, 306689, 261432, 317606, 275814, 280986, 215311, 133571, 277521]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [187094, 164640, 264431, 265759, 289377, 311076, 317627, 311831, 197152, 265340, 226326, 235625,
    262275, 135804, 155712, 316627, 246883, 88765, 43740, 260820, 317640, 235644, 128565, 160710,
    43869, 277826, 231105, 126426, 250923, 56808, 16308, 267300, 92179, 197168, 67347, 149181,
    201490, 177397, 89013, 271615, 266521, 291500, 308861, 317658, 262355, 161183, 89108, 134024,
    226711, 271125, 235904, 189511, 16630, 220753, 57106, 134184, 38245, 307746, 275250, 222038,
    311147, 258282, 317678, 215497, 210002, 89491, 317691, 126804, 317703, 308932, 317720, 317736,
    306382, 50535, 184778, 164893, 50547, 114392, 215584, 317747, 297286, 270276, 140894, 134373,
    89883, 304060, 241291, 44332, 308948, 205652, 153471, 287985, 44361, 17120, 81621, 17151,
    149427, 317774, 221031, 316999, 134525, 127028, 121132, 312030, 262635, 127082, 44604, 31309,
    255597, 296830, 275503, 304103, 227168, 293652, 17627, 34839, 317019, 305119, 57819, 301431,
    215680, 258488, 90251, 137918, 44819, 130301, 68541, 278808, 130317, 317779, 135766]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [81883, 81895, 28303, 31660, 92293, 20332, 138012, 25234, 203143, 51565, 58961, 58985, 58993,
    20205, 154532, 80364, 25525, 549, 47100, 193233, 32312, 168655, 51981, 70134, 59318, 28371,
    144386, 168687, 51693, 118185, 204289, 85134, 50760, 59261, 207703, 744, 142211, 207890,
    31752, 25661, 59221, 20362, 92730, 184468, 26069, 107503, 93002, 163301, 95988, 70835, 60057,
    185595, 32709, 217460, 33271, 94171, 21670, 155081, 84816, 376, 52380, 38778, 9218, 25951,
    45925, 203305, 76874, 207809, 110161, 82660, 258738, 172169, 48723, 32780, 92400, 27655,
    217975, 110375, 218204, 154801, 96054, 146778, 203228, 100721, 9322, 93402, 59698, 92486,
    27738, 85617, 52440, 116120, 60699, 246201, 151328, 269262, 95284, 77213, 79873, 265550,
    34162, 3621, 96591, 13962, 62677, 71615, 112678, 179334, 45798, 47215, 224156, 75055, 52595,
    145544, 165707, 168072, 197011, 214183, 218253, 198866, 192785, 275955, 230978, 41333, 92601,
    232406, 63821, 122475, 248826, 167243, 63825, 103335, 80950, 194087, 51173, 208586, 2826,
    12430, 129395, 158096, 86608, 199669, 120586, 175734, 156525, 151746, 193748, 124549, 204196,
    265582, 218567, 286273, 197235, 235090, 3054, 300458, 289893, 286574, 225128, 282563, 64248,
    254124, 14236, 137380, 184653, 91819, 239565, 196428, 132469, 296513, 290164, 306384, 223188,
    191803, 297762, 307809, 292625, 98829, 311773, 47543, 92653, 294896, 254682, 233483, 286726,
    298177, 220427, 67000, 195163, 297148, 250826, 316970, 126442]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [204275, 58950, 35154, 198450, 92306, 25316, 92699, 175137, 35121, 69934, 217034, 198572, 51649,
    94148, 96002, 92329, 173726, 230860, 20653, 82832, 21003, 108817, 91550, 39225, 120367, 85588,
    218654, 277666, 191310, 28492, 59730, 60159, 123863, 219310, 130414, 131233, 119152, 93627,
    100684, 169318, 218487, 62806, 172639, 245495, 22056, 109111, 169866, 273420, 220109, 121865]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [58950, 198450, 69934, 92306, 25405, 175137, 59428, 20254, 217034, 51649, 230860, 92329, 28452,
    21003, 20454, 51851, 82834, 287523, 123863, 21055, 108817, 191310, 25815, 96252, 79331, 71058,
    76000, 85588, 28626, 48067, 35244, 36742, 277666, 53221, 406, 198650, 116777, 39581, 21244,
    204622, 59730, 145947, 137167, 155089, 203423, 147479, 131233, 142264, 100684, 169318, 204313,
    124758, 152260, 122141, 97476, 112569, 172639, 245495, 236808, 141775, 307724, 169866, 273420,
    50405, 292151]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [198450, 78, 197987, 69934, 35154, 25316, 92306, 92699, 25407, 20254, 175139, 96002, 94148,
    8787, 168363, 51649, 25558, 231914, 39595, 21003, 91550, 231895, 196923, 142845, 287523,
    45726, 120367, 59731, 28492, 406, 198650, 96252, 39581, 76143, 48067, 207992, 145947, 207362,
    60720, 216310, 171977, 100684, 169318, 53844, 261551, 218487, 37562, 103316, 55412, 138732,
    263211, 97476, 245493, 158459, 11597, 269320, 200405, 220109, 309587, 292151]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [198450, 78, 25316, 59428, 20254, 25407, 82834, 8787, 196923, 231914, 168363, 180353, 20454,
    92329, 39595, 231895, 9519, 96252, 80828, 72413, 191310, 59731, 25882, 123863, 36742, 277666,
    77827, 145947, 60720, 28492, 118656, 406, 25815, 198650, 1011, 52403, 70683, 76000, 76143,
    76980, 48067, 253932, 36612, 168765, 91203, 203423, 216310, 111513, 261551, 96501, 97476,
    311614, 224950, 112569, 172639, 245493, 30689, 14491, 109111, 254214, 106092, 169866, 297974,
    220109, 317797, 309587, 292151, 78583, 259933]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [36315, 81895, 28303, 92293, 58961, 25345, 20205, 27305, 58993, 31743, 154532, 109786, 118656,
    142207, 118512, 20454, 144386, 204289, 118185, 207703, 85134, 104155, 549, 231895, 109866,
    217460, 59347, 59465, 120304, 82194, 32312, 25670, 217492, 32709, 20727, 277666, 77827, 70602,
    10041, 168765, 82672, 207890, 31752, 228197, 744, 376, 223597, 76143, 123863, 36742, 166054,
    31790, 52440, 9839, 74869, 21222, 184470, 217975, 50138, 39513, 116120, 70179, 52380, 1367,
    39935, 61954, 61092, 50892, 96252, 21244, 27738, 116357, 27615, 147479, 122492, 83048, 75374,
    185359, 198650, 45925, 70660, 31797, 70966, 95284, 191310, 146056, 122087, 120062, 40137,
    117049, 92601, 248313, 26785, 63320, 40707, 152260, 13962, 37679, 124549, 204196, 37091, 4422,
    70888, 71058, 198806, 1359, 146778, 77213, 221719, 193680, 197003, 29544, 189203, 72609,
    11138, 300999, 289038, 163594, 117009, 138639, 2539, 41333, 54962, 63194, 83178, 163921,
    63821, 131884, 167243, 204313, 80950, 46336, 30509, 143845, 290741, 191369, 123677, 117296,
    79293, 62683, 158096, 22784, 169430, 175734, 172617, 151746, 242233, 172639, 105395, 12732,
    40383, 48691, 132015, 158453, 120814, 259642, 286273, 94730, 4718, 135388, 281884, 307481,
    179606, 85071, 125795, 6271, 186918, 24299, 245835, 276875, 190856, 254805, 67000, 195163,
    264464, 172996, 253305, 292151, 311111, 148965, 133724, 259933, 160839, 315482, 317809,
    226680, 126670, 16617, 89200, 89243, 307167, 278628, 57405, 117757, 16942, 184988, 317831,
    114253, 190180, 306427, 281112, 138087, 284010, 68035, 205692, 317435, 149543, 149577, 149788,
    134645, 187879, 195902, 31401]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [81883, 58985, 31660, 51565, 80364, 25234, 185595, 8149, 94148, 136641, 406, 168687, 51981, 221,
    252215, 20362, 168825, 21055, 224446, 257439, 35651, 165707, 77918, 265550, 54389, 232402,
    37549, 124758, 77697, 193748, 317852, 284922, 316970, 16274, 126442]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8107, 115813, 69962, 58950, 31660, 47100, 115799, 49822, 25234, 59223, 221, 35651, 95698,
    145333, 8149, 8244, 29080, 25699, 26348, 168438, 59162, 115891, 25565, 51851, 163291, 219237,
    62008, 25447, 52680, 9948, 27655, 206351, 52719, 137802, 60964, 252215, 224446, 257439, 2237,
    61977, 129359, 86024, 112330, 37549, 285316, 138954, 20362, 9039, 33295, 79331, 102663,
    110375, 70952, 154645, 21055, 213485, 173931, 30052, 230259, 118722, 213567, 129985, 71562,
    30360, 222660, 155021, 224743, 124758, 131701, 165547, 191409, 72280, 55481, 196603, 94906,
    186872, 280900, 66940, 295160, 267286, 304006, 113590, 275167, 272910, 201538, 44029, 231245,
    121574, 114285, 305634, 270341, 317862, 234076, 38305, 195823, 270491]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [198450, 78, 47100, 8198, 31660, 203143, 304, 95487, 26304, 59221, 392, 28371, 25661, 109831,
    70134, 80364, 8244, 59162, 59261, 142824, 197460, 129304, 21670, 82660, 25525, 185595, 168687,
    217042, 185658, 31808, 283510, 59731, 118960, 25407, 406, 136219, 93402, 219237, 20362, 9039,
    1011, 27655, 52595, 26348, 21433, 36612, 61470, 47442, 231270, 151743, 232188, 9322, 52719,
    75055, 70683, 165707, 85617, 154801, 96054, 46217, 79873, 191071, 304473, 111513, 138665,
    232406, 155021, 37549, 285316, 166588, 194087, 131512, 147574, 32549, 105329, 266745, 193754,
    112569, 245493, 87344, 56032, 261253, 317805, 233483, 191082, 316970, 258306, 306628, 260882,
    126816, 201788, 38305, 312646, 255534]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [8107, 228161, 115813, 78, 31660, 115799, 49822, 304, 166045, 203, 80364, 28371, 25234, 221,
    59221, 392, 8244, 95487, 20540, 109831, 197460, 228258, 25407, 59162, 406, 115920, 27369,
    283510, 110193, 163291, 33475, 26348, 9017, 219237, 71321, 48761, 28496, 25447, 52680, 52359,
    45816, 28731, 224446, 203581, 61977, 138954, 20362, 1011, 9322, 70683, 102663, 59731, 85617,
    168825, 154645, 21055, 36612, 75884, 222196, 173931, 156955, 93616, 86024, 87230, 34225,
    37549, 285316, 199255, 63273, 40283, 146326, 124758, 165547, 22746, 72280, 193754, 245493,
    87344, 169157, 55681, 55741, 317852, 281961, 84403, 242927, 191082, 316970, 121858, 292188,
    113622, 275167, 272910, 272916, 308909, 44029, 126816, 304800, 308961, 177592, 50612, 195823,
    308377, 215747]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [28303, 25263, 25234, 198450, 20332, 78, 20205, 203143, 47100, 58993, 8198, 32302, 183650,
    80364, 95487, 25407, 144386, 20254, 26304, 8279, 109786, 25525, 51879, 118512, 82194, 304,
    70134, 95131, 28492, 31752, 185595, 51693, 28371, 85134, 109831, 204289, 59428, 95174, 193233,
    20362, 549, 50760, 168655, 59221, 51981, 109936, 283510, 217460, 59318, 93292, 406, 231895,
    196923, 231914, 32887, 168363, 70179, 104159, 8787, 145223, 213523, 155081, 21433, 308134,
    39457, 120304, 224156, 32780, 207890, 198599, 129304, 45816, 76143, 1367, 95988, 272328,
    60057, 9433, 110405, 204633, 1011, 120367, 27655, 70683, 145544, 96205, 59731, 154801, 9194,
    20886, 253932, 36742, 145506, 198650, 100721, 52403, 9322, 1120, 85617, 96054, 39513, 104475,
    48067, 25882, 77827, 118960, 228219, 94171, 96252, 9218, 75055, 93402, 25959, 52720, 168825,
    71016, 110212, 137985, 82660, 9588, 1241, 122293, 9873, 60720, 169202, 29488, 104184, 61092,
    142845, 92400, 70888, 25951, 184468, 45925, 52719, 217971, 26069, 84816, 271056, 277692,
    36612, 46004, 39905, 208000, 77418, 86145, 83456, 189047, 277432, 53406, 265509, 212125,
    47442, 289038, 39595, 205877, 52595, 27738, 168072, 46217, 207809, 222637, 219237, 207362,
    218253, 151328, 218678, 61183, 218689, 60576, 131406, 204718, 131288, 221715, 79873, 120084,
    230978, 203581, 165853, 130563, 246360, 94588, 304473, 117009, 36968, 229384, 53844, 41333,
    3621, 237820, 138683, 80762, 199108, 49001, 13962, 79293, 40976, 169430, 169128, 138827,
    37095, 184540, 83879, 232586, 203228, 60383, 173768, 165707, 212514, 28588, 163301, 203305,
    198866, 167159, 203423, 197003, 171977, 229495, 11138, 10457, 245905, 138246, 86459, 158554,
    92870, 111513, 261551, 102945, 232406, 96501, 121758, 248826, 131884, 167243, 103335, 204313,
    101732, 107868, 194087, 254068, 62447, 55412, 107894, 147574, 77638, 137261, 257750, 117300,
    83232, 249823, 205935, 105329, 266745, 97476, 120590, 219508, 14014, 104870, 175734, 151743,
    112569, 37732, 13568, 156555, 152596, 245493, 41519, 232188, 184634, 138456, 11597, 75007,
    73051, 93836, 3068, 261253, 129645, 105746, 242355, 91819, 239565, 186311, 33032, 109111,
    317873, 5564, 106092, 200405, 290164, 159646, 223188, 174085, 220109, 14964, 23971, 65613,
    292625, 79490, 65712, 225818, 311773, 207259, 317892, 300693, 250302, 317915, 317932, 170229,
    160256, 175012, 181604, 309268, 215148, 15866, 190860, 309587, 254805, 292151, 317951, 78583,
    191082, 308205, 81571, 316970, 259933, 7085, 113822, 260485, 291181, 190180, 126816, 281069,
    138087, 24655, 201788, 312646, 223881, 134739, 156034]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [81883, 81897, 31660, 92293, 58961, 138012, 51565, 25316, 175139, 32312, 35842, 94148, 74707,
    33271, 247947, 92699, 118185, 744, 93002, 96002, 154532, 145160, 51911, 48723, 21670, 92486,
    76874, 116120, 154667, 110161, 258738, 21961, 45726, 25558, 39581, 107525, 146744, 110875,
    207345, 80893, 97074, 251927, 212540, 22586, 30481, 51173, 86685, 156525, 265582, 269320,
    225279]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [36315, 81883, 31660, 92293, 47080, 118656, 58961, 82739, 8244, 74599, 118185, 744, 20454,
    191310, 154532, 45798, 48723, 76000, 50138, 116120, 146778, 208445, 136785, 205077, 228960,
    21959, 182302, 32549, 156525, 269320, 15607, 233483, 172996]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [8085]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [8085]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [36315, 28303, 25263, 198450, 25373, 203143, 58961, 78, 32302, 154532, 95487, 31743, 80364,
    26304, 109786, 144386, 142207, 118512, 304, 20454, 25407, 28371, 185595, 184053, 109831, 392,
    82194, 8244, 85134, 283510, 197460, 28492, 51673, 240059, 32312, 47955, 59162, 109893, 121670,
    142824, 33574, 79690, 231895, 27369, 104155, 155081, 59731, 76026, 76000, 76143, 27738, 406,
    110193, 36742, 1241, 70179, 20362, 1011, 52440, 77827, 9572, 118960, 122293, 9873, 224156,
    45816, 47339, 217971, 85617, 21433, 1663, 39513, 219237, 74869, 61092, 203581, 85916, 198650,
    70660, 240804, 52536, 9409, 36612, 27615, 193680, 155185, 282839, 96252, 70888, 70683, 59715,
    26348, 50138, 253521, 197085, 221719, 135937, 211219, 61954, 120048, 75374, 156955, 138246,
    51487, 278133, 21959, 290741, 249185, 123677, 48185, 37091, 9322, 52719, 198806, 21400,
    151081, 39801, 146778, 158199, 110902, 265552, 136785, 304473, 199517, 117009, 36968, 87230,
    142293, 3621, 158073, 111513, 12151, 138665, 248313, 240432, 63277, 204313, 93703, 105192,
    232443, 96521, 107858, 166578, 63320, 194087, 40707, 191369, 81006, 152260, 147574, 117300,
    79293, 205113, 100979, 266745, 86608, 199669, 40976, 169430, 169128, 138784, 80795, 147289,
    193754, 138827, 146552, 156555, 245493, 12732, 87344, 37134, 87138, 169157, 55681, 317915,
    223235, 317932, 282966, 273597, 56315, 309268, 308731, 194839, 302045, 307481, 220342, 267228,
    140168, 317805, 56667, 142000, 220425, 233582, 193414, 204259, 67195, 81571, 170607, 316970,
    259933, 317965, 305527, 197331, 268569, 233887, 57405, 16942, 258306, 263339, 190180, 260882,
    255175, 89577, 126816, 138087, 185482, 215643, 304800, 300944, 201764, 235518, 205692, 201788,
    50612, 149543, 191147, 161839, 149788, 134645, 46772, 227271]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [47100, 25345, 207118, 20205, 58993, 47080, 27297, 118656, 8198, 70134, 204289, 74599, 32709,
    109936, 136219, 207890, 118185, 93402, 253932, 123863, 31752, 217492, 120304, 129304, 32780,
    96054, 137985, 95174, 744, 21670, 154801, 277666, 217460, 59221, 51981, 184468, 205877, 52595,
    145544, 168765, 82660, 228219, 82672, 191310, 212125, 40137, 27655, 75055, 52720, 168072,
    116120, 135870, 265509, 11138, 10457, 41333, 3942, 13962, 249823, 32549, 172639, 73051,
    235090, 93836, 125574, 317892, 231064, 15607, 186874, 186918, 254805, 172996, 308205, 117757,
    281069, 312646, 121196]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [81895, 207118, 25353, 115799, 27297, 49822, 221, 76709, 115920, 20540, 228258, 203, 31790,
    52047, 123863, 228219, 228197, 32709, 28496, 118185, 8558, 277748, 120304, 33475, 277670,
    94154, 52359, 154645, 163291, 147479, 61977, 157558, 28731, 46183, 21835, 80856, 50946, 71321,
    9218, 116357, 135870, 230441, 265509, 240431, 30052, 185359, 93616, 54962, 63186, 163915,
    122620, 30421, 199255, 146326, 138954, 165547, 2888, 97558, 172639, 41089, 259642, 252524,
    232332, 186874, 186918, 317983, 148965, 258239, 133724, 121858, 287883, 113622, 126670,
    299696, 211595, 177592, 48251, 308377]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [8085]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [81895, 58945, 207118, 25353, 115799, 49822, 221, 91120, 76709, 8371, 236931, 228258, 31790,
    203, 207890, 123863, 163259, 228217, 36370, 28496, 20509, 277748, 52047, 32780, 52720, 8558,
    94154, 59452, 52359, 70443, 137985, 277670, 224437, 61977, 33475, 157558, 35901, 21835, 80856,
    71321, 53528, 10457, 9218, 198625, 168280, 75053, 46183, 116357, 213077, 33322, 135870,
    240431, 50946, 144481, 128427, 62176, 63186, 163915, 122620, 213586, 199255, 146326, 206430,
    138954, 105175, 30465, 2888, 97558, 12703, 259642, 73051, 309380, 186874, 317983, 113622,
    126670, 166031, 299696, 231242, 211595, 44620, 308377]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [36315, 79159, 8107, 27248, 81895, 20118, 27233, 240042, 25345, 58961, 115799, 49822, 69940,
    8217, 32302, 154532, 36331, 142199, 31743, 109786, 28416, 51673, 203, 144386, 75865, 8244,
    221, 203185, 206323, 70259, 59239, 207703, 28496, 115920, 49910, 70276, 31699, 223597, 20727,
    74638, 121670, 59465, 192669, 555, 9039, 109893, 277748, 157539, 145199, 211156, 28558,
    184918, 150847, 248226, 198599, 33475, 207941, 59655, 25447, 104164, 38943, 151312, 20540,
    214121, 217492, 228197, 59162, 207726, 39801, 9117, 9572, 197460, 228258, 163259, 163291,
    35966, 52174, 76810, 287166, 189853, 80410, 50138, 82615, 9599, 36142, 102663, 26348, 76026,
    52440, 21055, 36742, 145333, 10041, 70179, 20362, 25815, 32764, 9948, 145412, 154645, 203269,
    121733, 196897, 36612, 219237, 28731, 1562, 1011, 52359, 145396, 52915, 52495, 77129, 203335,
    70660, 1331, 296861, 137802, 9308, 45816, 116228, 50922, 21400, 240804, 128315, 100608,
    116357, 92581, 173931, 3414, 48761, 77240, 129351, 261099, 180259, 110503, 60607, 257727,
    36770, 61954, 71321, 304941, 300999, 169284, 208109, 1297, 11685, 27615, 77963, 230441, 54346,
    147479, 50966, 120048, 213666, 80638, 53655, 74960, 199242, 295000, 163915, 237802, 278133,
    111520, 155021, 37549, 285316, 23457, 299013, 199255, 302792, 131898, 40707, 175489, 12548,
    37679, 128468, 151746, 39595, 118164, 194246, 10538, 271530, 189931, 100530, 11846, 85930,
    38827, 152166, 128348, 224550, 230472, 261597, 169357, 230489, 192837, 103204, 54876, 53806,
    136117, 34162, 158037, 40609, 142293, 93479, 297989, 30360, 12151, 34225, 208647, 122620,
    224495, 240432, 131884, 40283, 146326, 138954, 93720, 242164, 276764, 23491, 27877, 158633,
    13429, 2888, 132076, 223093, 22746, 22784, 297715, 12657, 72280, 147289, 169466, 104940,
    37091, 77351, 49117, 12984, 55741, 269076, 205022, 60668, 154396, 93616, 217523, 191335,
    242040, 87230, 188340, 158092, 241732, 13265, 53955, 53972, 206144, 225022, 120741, 55317,
    77604, 55412, 22678, 22694, 40839, 79293, 236964, 23598, 136837, 208324, 141641, 33910,
    266683, 121782, 128457, 81145, 246276, 13981, 175388, 221790, 151687, 104870, 242233, 151310,
    156555, 172639, 208364, 96828, 117438, 55481, 208377, 4490, 37134, 118377, 63580, 72306,
    41540, 94724, 87138, 259655, 224682, 232345, 224694, 13754, 155056, 196603, 261158, 317993,
    248449, 318010, 236323, 6294, 281961, 280298, 43274, 56555, 200912, 318020, 245833, 286713,
    215159, 304662, 216643, 311436, 312928, 78545, 238392, 254748, 50504, 241089, 318036, 250612,
    16012, 195124, 66940, 309321, 195239, 223771, 136007, 121858, 201474, 267286, 126426, 56808,
    113590, 113622, 272910, 149177, 239690, 187286, 56943, 308861, 126670, 209903, 113905, 136689,
    277048, 57098, 299696, 270124, 282114, 57142, 201589, 161451, 279176, 228685, 57405, 289567,
    44109, 211595, 126804, 258348, 306382, 306427, 153375, 281074, 243125, 287371, 140857, 185471,
    155871, 185482, 190211, 215643, 300944, 205692, 317435, 177592, 50612, 295446, 316999, 121132,
    285683, 164934, 195823, 260719, 301081, 170996, 89982, 157300, 134594, 17601, 114758, 24775,
    317019, 134645, 202066, 174553, 252343, 318055, 202133, 171156, 141076, 251348, 251361,
    119613, 171179, 227271, 299260, 101934, 195985, 127386, 127394, 241528, 31497, 309742, 296619,
    18624, 90612, 162476, 217658, 243686, 162537, 294950, 302499, 282379, 270840, 150056, 244718,
    318076, 316791, 150257, 156188, 296464, 247749, 244388, 174664, 99932, 316762, 301595]
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [0, 69962, 28303, 115813, 25234, 58950, 8149, 232, 184053, 32254, 59347, 82194, 277981, 404,
    82870, 47955, 8571, 51851, 109864, 32312, 20454, 25551, 81947, 59148, 84805, 217671, 206351,
    70057, 52888, 52536, 213077, 207982, 25565, 85588, 240185, 9017, 9839, 256870, 71058, 224203,
    74869, 59131, 52680, 120284, 198650, 157558, 39752, 45925, 76143, 27742, 39513, 80443, 241824,
    221719, 53583, 85917, 52387, 1137, 52937, 222196, 146778, 174854, 3362, 122087, 266642,
    251898, 62008, 96252, 217975, 294525, 197003, 240144, 119206, 86561, 63260, 124393, 26785,
    13517, 296870, 104193, 146622, 21244, 75079, 53153, 199457, 53007, 72609, 30052, 144483,
    61977, 61984, 118722, 11992, 142713, 167202, 222641, 86024, 313495, 55945, 117173, 158771,
    37047, 103298, 37532, 96500, 167247, 204315, 111568, 105192, 152224, 124758, 248837, 81017,
    213158, 4181, 107950, 294580, 79443, 32543, 165547, 265595, 97476, 124964, 12634, 86668,
    204196, 132015, 167264, 121654, 259642, 93814, 147387, 4508, 286275, 46480, 190629, 199411,
    118399, 314807, 56378, 307481, 267199, 286249, 298402, 84355, 317167, 113120, 261280, 43254,
    120904, 81527, 265705, 276875, 220377, 293353, 318094, 195078, 274108, 296269, 94058, 226324,
    262275, 128573, 295160, 160839, 136440, 92187, 160954, 113733, 201538, 197515, 122838, 16630,
    187441, 89200, 239709, 89268, 278628, 134147, 308909, 222038, 289523, 297263, 233941, 121574,
    114285, 277137, 305634, 50535, 89883, 89889, 317862, 187652, 44332, 293601, 313625, 44361,
    268934, 149427, 167696, 114868, 258488, 129277, 165000, 31401, 301749, 129674]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [74516, 69914, 35870, 33216, 20205, 31660, 20964, 92293, 109876, 79308, 207890, 29080, 25699,
    95698, 52380, 168385, 121453, 102642, 223963, 45771, 39239, 47315, 75965, 47139, 45744,
    245986, 39776, 70952, 168072, 82851, 60057, 80808, 118202, 166054, 138320, 50946, 229088,
    119127, 112330, 166231, 237002, 198530, 20489, 21222, 151054, 116782, 203362, 39609, 95284,
    141266, 77213, 199455, 257439, 3401, 189203, 144977, 265520, 213553, 103145, 189250, 222660,
    253541, 163921, 224743, 86950, 194317, 214507, 193358, 222462, 86629, 307573, 4422, 29963,
    23670, 4718, 37844, 135501, 281884, 94906, 194174, 275167, 177397, 251070, 140663, 137720,
    164893, 257420, 234076, 187965]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [74516, 25276, 69914, 35533, 8188, 20520, 25373, 59101, 28433, 184932, 27369, 32359, 283508,
    207890, 29080, 25699, 82671, 154342, 245986, 9805, 20509, 102642, 218203, 168385, 128985,
    71861, 110716, 203228, 70952, 60057, 75965, 80247, 166054, 141266, 304502, 198053, 246226,
    169536, 155246, 198530, 20489, 116782, 47339, 39609, 168064, 1490, 110041, 95284, 93095,
    21835, 232101, 257439, 3401, 50946, 121519, 163373, 128998, 86466, 41294, 97179, 222660,
    276379, 224743, 230507, 206430, 101743, 194317, 214507, 107705, 151701, 203463, 253841, 12778,
    62849, 147364, 87107, 128507, 126374, 302101, 201524, 290024, 233831, 36056, 241139, 195907,
    187965, 318105]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [78, 25263, 228161, 20161, 33216, 80364, 28371, 59101, 47594, 28333, 8821, 283508, 185595,
    109876, 45744, 20509, 27369, 231895, 59715, 207952, 121453, 45771, 20829, 70867, 76851,
    110193, 80808, 20923, 75957, 9805, 77827, 70850, 107464, 70683, 116120, 118202, 246226,
    166231, 198530, 47339, 59731, 276697, 75884, 252757, 21835, 156724, 50946, 122309, 30104,
    180946, 248313, 163921, 86950, 53918, 117203, 111039, 206430, 12303, 81082, 222462, 77330,
    213630, 307573, 48691, 4422, 87107, 50322, 169157, 317852, 194170, 235617, 292188, 302101,
    275167, 272916, 89044, 184988, 89577, 164893, 241291, 308961, 127028, 308377]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [25276, 69914, 154018, 228161, 25263, 59101, 25373, 8333, 76709, 20520, 35533, 184932, 25602,
    29080, 283508, 27369, 32359, 25699, 207952, 92440, 77827, 20509, 102642, 245986, 218203,
    91481, 110193, 80808, 128985, 71861, 110716, 203228, 20489, 110041, 80247, 166050, 246226,
    119127, 198530, 223963, 32780, 116782, 9243, 47339, 59731, 39609, 1490, 76851, 75884, 21835,
    257439, 50946, 163365, 128998, 86466, 143163, 206430, 111071, 194317, 128380, 165755, 151701,
    96834, 62849, 147364, 87117, 317852, 235617, 287883, 212010, 161051, 290024, 233831, 228697,
    241143, 127028]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [0, 25276, 69914, 154018, 115813, 25255, 25234, 69962, 58950, 35533, 184932, 20520, 8149, 25373,
    59347, 32359, 28433, 184053, 115967, 20454, 234, 33436, 404, 29080, 51851, 25602, 27369,
    109864, 20509, 84805, 283508, 206337, 32250, 145241, 217669, 240185, 52536, 213077, 102642,
    25565, 245986, 39752, 52888, 85588, 9017, 80443, 82671, 52387, 116782, 1490, 9839, 234916,
    110716, 198654, 1137, 218203, 39539, 224203, 71861, 165504, 266642, 251898, 203228, 20489,
    32780, 96252, 1387, 157558, 71217, 9006, 145456, 59590, 39609, 3117, 36651, 110041, 80247,
    166050, 53153, 222196, 197003, 221674, 198053, 168105, 222384, 246226, 169536, 62008, 85917,
    152096, 86466, 240144, 119206, 55194, 151701, 21244, 47339, 110375, 141228, 27742, 21835,
    207345, 26537, 240424, 257439, 50946, 136089, 61977, 151269, 61984, 121519, 163365, 34120,
    128998, 222641, 41294, 169363, 313495, 97179, 55945, 158771, 37045, 103298, 26785, 78082,
    119911, 128434, 143163, 86996, 48968, 185798, 33903, 194317, 81021, 4954, 107705, 4181,
    107950, 147155, 199319, 128380, 165755, 263710, 124964, 203641, 171931, 253841, 12778, 62849,
    147364, 87107, 46480, 190625, 199415, 118399, 88441, 56386, 300760, 192030, 261284, 81527,
    143974, 113425, 142018, 136427, 136440, 160903, 201538, 283030, 290024, 16630, 233831, 209945,
    308909, 16815, 121574, 114285, 114407, 36056, 89889, 241139, 268934, 149431, 288019, 127028,
    121148, 114868, 165000, 301749, 187965, 318105]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [74516, 236044, 35154, 47955, 102351, 70057, 120284, 45925, 272308, 207904, 25699, 168064,
    128985, 256870, 59131, 52937, 60057, 241824, 122046, 74869, 154904, 122087, 206430, 1367,
    82443, 33345, 3401, 204751, 155246, 142713, 119879, 82625, 30445, 124393, 224743, 230507,
    105192, 101743, 4292, 111896, 203463, 132015, 51058, 307481, 6936, 302101, 16308, 7144,
    160954, 201524, 113733, 197515, 226882, 276216, 315091, 195907]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [74516, 198453, 31885, 20232, 168017, 26311, 586, 30029, 207904, 75840, 25699, 59477, 79203,
    1223, 21171, 79700, 168788, 110224, 122046, 198447, 82443, 74736, 39701, 21059, 239362,
    154904, 3320, 33345, 100861, 82625, 30445, 224743, 230507, 276528, 101743, 4292, 111773,
    105351, 111896, 132007, 208389, 51058, 118654, 13714, 75022, 7146, 201524, 195466, 195475,
    228697, 138073, 244224, 313052, 315091, 255656, 275530]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8271, 8333, 47955, 59109, 586, 70057, 8571, 120284, 45925, 207952, 9447, 221719, 173676,
    244787, 128985, 256870, 198086, 59131, 9243, 52937, 59731, 110193, 110224, 122087, 206430,
    76709, 253521, 145689, 27418, 138254, 142713, 131649, 13862, 124393, 208554, 30479, 105192,
    111071, 62346, 111773, 265595, 97476, 246172, 51058, 55556, 77793, 307481, 313538, 92953,
    197515, 195466, 228697, 277137, 275530]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8271, 8333, 236044, 35558, 49934, 31885, 26311, 82944, 35120, 207904, 739, 30029, 59477, 586,
    79203, 45925, 168788, 137781, 9447, 1223, 71291, 59131, 39238, 173676, 38891, 110207, 110270,
    198447, 154904, 122087, 76709, 33288, 59731, 253521, 71706, 74736, 145689, 110224, 122046,
    10963, 142713, 100861, 131649, 30445, 230507, 276528, 208554, 105175, 30479, 101743, 123661,
    111773, 246172, 51058, 78253, 55556, 75022, 307481, 176982, 85081, 195466, 195475, 228697,
    313052, 255656, 275530]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [0, 207118, 25263, 78, 115813, 80364, 8371, 184932, 184053, 28371, 25373, 25407, 76709, 185595,
    20520, 8149, 75037, 29100, 82194, 47955, 107464, 79308, 404, 203224, 8571, 81947, 231895,
    35219, 76818, 283508, 20454, 20509, 25551, 392, 52536, 213077, 59131, 27369, 205901, 110041,
    70850, 91481, 80808, 9805, 77827, 109876, 120284, 45925, 52888, 59715, 76143, 9017, 110193,
    221719, 32780, 198650, 52387, 70683, 22958, 52937, 71217, 92440, 74869, 33342, 110646, 26561,
    61977, 301207, 138254, 157558, 168280, 59590, 198806, 59731, 141228, 207952, 77951, 135870,
    53007, 174854, 122087, 246226, 110902, 266642, 61988, 119206, 191484, 124393, 117203, 111039,
    206430, 22624, 50225, 165755, 9243, 47339, 75053, 198686, 91339, 27742, 252757, 146778, 21835,
    50946, 243990, 151269, 163594, 142713, 34120, 112174, 109597, 96461, 55945, 55019, 117173,
    37045, 225000, 105175, 105192, 152224, 143829, 48968, 175542, 213158, 107950, 32543, 81082,
    165547, 232496, 100979, 12503, 97476, 296870, 203641, 169453, 237002, 147664, 87073, 245493,
    147683, 41089, 167264, 174006, 147364, 147387, 4508, 146608, 29963, 190629, 169157, 77793,
    13717, 307481, 267228, 236376, 265445, 279681, 293353, 317983, 187094, 226326, 88812, 258239,
    153348, 128573, 287883, 119406, 308909, 114285, 305634, 89577, 164893, 241143, 187652, 304800,
    44332, 44361, 308961, 288019, 227002, 68236, 127028, 177751, 227184, 308377, 129277, 165000,
    137918, 168628, 44819]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [28303, 20161, 304, 33216, 47594, 240059, 28333, 109800, 95487, 9322, 232, 8558, 84805, 8821,
    129811, 70867, 45744, 25565, 20829, 26061, 1241, 276697, 198530, 217671, 21244, 35901, 123863,
    75957, 203581, 182081, 123677, 96252, 121694, 85617, 240185, 76962, 156841, 122309, 30104,
    96501, 166231, 26785, 30479, 111568, 2741, 143845, 124758, 213630, 307573, 121654, 286275,
    41598, 267199, 215180, 56698, 193414, 136440, 89044, 161148, 126816, 241291]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [69914, 28303, 25276, 33216, 59109, 32359, 184426, 49934, 35120, 232, 25602, 129811, 85588,
    198530, 25565, 39238, 84805, 60454, 256870, 8348, 29419, 21244, 206337, 26061, 1137, 27577,
    122501, 2365, 261654, 33288, 96252, 39752, 116782, 22158, 1359, 123885, 85617, 240185, 9839,
    224203, 197003, 26537, 3385, 222384, 151504, 251898, 104960, 118732, 13193, 172515, 26785,
    128434, 143163, 208554, 30479, 143845, 124758, 263710, 203663, 208238, 199415, 30652, 279668,
    313538, 212014, 308835, 290044, 278628, 121574, 127116]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [20161, 304, 28494, 33216, 47594, 82776, 240059, 28333, 95487, 8558, 59452, 276697, 35120, 232,
    8821, 116085, 118960, 109800, 118596, 25602, 224156, 9322, 71031, 119837, 20829, 29419, 33288,
    70867, 22158, 26061, 70803, 35901, 75957, 39833, 129101, 224437, 203581, 182081, 123677,
    86083, 204195, 96252, 121694, 123885, 85617, 240177, 76962, 156841, 1241, 224203, 136089,
    30104, 10457, 223067, 151504, 172515, 111513, 96501, 166231, 30465, 175508, 123237, 213630,
    307573, 37795, 41598, 56698, 193414, 212014, 89044, 161148, 307613, 309204]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [69914, 304, 25276, 28494, 8114, 28333, 184426, 35120, 49934, 150883, 1223, 25565, 84805,
    129811, 276697, 95487, 25602, 8943, 39539, 60454, 119837, 8348, 29419, 33288, 9322, 206337,
    70803, 35901, 129101, 138269, 203581, 23058, 182081, 26785, 118596, 8558, 217671, 96252,
    22158, 244787, 1359, 123885, 85617, 240185, 71031, 3385, 110716, 251898, 172515, 96501,
    193479, 143163, 208554, 30465, 143845, 33903, 261654, 263706, 163749, 213630, 307573, 208238,
    136281, 37795, 199415, 30652, 113505, 212014, 308845, 89044, 260455, 290044, 309204, 127116,
    217439]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [207118, 25276, 25263, 69914, 115813, 184053, 8149, 28371, 8371, 184932, 32250, 49934, 76709,
    404, 8333, 8348, 20520, 185595, 59109, 25602, 20509, 35569, 184426, 51746, 222325, 25373,
    213056, 100259, 29100, 109864, 283508, 240474, 79256, 25565, 32359, 79645, 9447, 39238, 80554,
    35120, 217671, 85588, 240185, 9017, 52536, 213077, 91197, 91516, 9919, 27369, 244787, 52888,
    39539, 168788, 9470, 29137, 129811, 39752, 45925, 71217, 145456, 110254, 216267, 59131, 84805,
    29419, 206337, 52937, 218203, 27742, 110193, 50838, 104506, 212305, 221719, 198086, 71291,
    122501, 2365, 203224, 739, 33288, 96248, 52387, 157558, 1137, 59590, 110270, 110041, 80247,
    166050, 71861, 122087, 110716, 138254, 259079, 392, 32780, 9512, 116782, 9243, 198686, 91339,
    198806, 1359, 123885, 59731, 75079, 27418, 60454, 135870, 197003, 221674, 152004, 61340,
    144483, 30065, 165508, 246226, 151269, 251898, 253979, 254009, 123976, 131649, 37045, 206430,
    30479, 12303, 111071, 143845, 261654, 22624, 151701, 203641, 147664, 199715, 203663, 50892,
    120367, 70888, 198625, 22158, 47339, 168280, 110375, 234911, 70432, 141228, 3117, 1593,
    253521, 222196, 21835, 26537, 3385, 50946, 222384, 174920, 151504, 110902, 122527, 110857,
    22445, 40591, 33756, 248699, 212132, 104960, 118732, 123171, 142713, 34120, 13193, 54890,
    144517, 271074, 96461, 55945, 13862, 263789, 83691, 158771, 124393, 26785, 40637, 128434,
    143163, 208554, 105175, 105192, 62346, 48968, 33903, 124933, 124758, 248837, 175542, 213158,
    259618, 107950, 147155, 165755, 111773, 12503, 263710, 197671, 146552, 12684, 87073, 246172,
    208238, 147387, 4508, 108654, 51058, 87117, 136281, 55556, 77793, 199415, 30652, 284393,
    240710, 307481, 267228, 236376, 265445, 313538, 142018, 136427, 212014, 308845, 197515,
    260455, 283030, 228625, 290044, 278628, 134147, 308909, 228697, 233941, 121574, 283081,
    283439, 134341, 149431, 127028, 149559, 177751, 259450, 68840, 101330, 309371, 279000, 304414,
    234434, 99508, 247671, 249124, 19538, 304918, 99914, 282488, 91004]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [0, 154018, 8114, 234, 59477, 115967, 33436, 82194, 29080, 20454, 245986, 59715, 91481, 9839,
    69962, 107464, 92440, 256870, 35219, 198654, 1387, 21244, 26061, 21153, 61977, 266642, 163365,
    163594, 128998, 240144, 3784, 117203, 185798, 97476, 128573, 160839, 290024, 233831, 16815,
    114407, 288019, 290485, 127116, 165000]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [0, 58950, 35558, 26311, 25234, 31885, 234, 9839, 8114, 58984, 145241, 9006, 69962, 20454,
    277650, 236044, 70148, 231895, 51851, 1387, 20489, 524, 59477, 245986, 198702, 82944, 137781,
    1223, 122046, 30029, 138269, 266642, 79203, 21244, 38891, 36651, 31954, 168105, 217515,
    163365, 128998, 276528, 78082, 55194, 185798, 123661, 156801, 300760, 233831, 16815, 114407,
    290485, 121148, 255656]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [78, 8114, 304, 82194, 25771, 39350, 59477, 231895, 223963, 8606, 256870, 31875, 107464, 240090,
    121694, 59715, 80808, 246090, 138269, 70803, 91481, 82856, 92440, 1223, 205901, 95914, 9934,
    23058, 301207, 230900, 70539, 35219, 120284, 198650, 70850, 129101, 31954, 119837, 266642,
    61984, 53675, 240252, 111039, 119916, 225000, 219483, 97476, 151743, 257503, 88812, 113505,
    128573, 160839, 89044, 16695, 89577, 288019, 309335, 127116, 217439, 58377, 92212, 90557,
    297446]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [8114, 33449, 35558, 25771, 219207, 26311, 231895, 39350, 69962, 31885, 58984, 277650, 236044,
    223963, 59477, 154506, 25736, 70148, 8606, 240090, 1387, 59715, 91481, 33544, 8615, 245986,
    47320, 198702, 137781, 30029, 138269, 217515, 78082, 117203, 175818, 70539, 102640, 35219,
    524, 79203, 82944, 36651, 82856, 31954, 9934, 168105, 230900, 163365, 163594, 128998, 30445,
    276528, 111039, 97476, 156801, 112014, 257503, 16695, 233831, 89577, 290485, 127116, 58377,
    92212, 90557]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,2,4) (7,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,2,4) (5,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,2,4) (3,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,2,4) (1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (1,2,4) (-5,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (1,2,4) (-7,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (1,2,4) (-3,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo3.R03.NegZ
