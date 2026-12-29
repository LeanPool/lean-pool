/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R11Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R11.PosZ
/-- Packed bitset 0 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask0 : Nat := sunMask% [
  "c40fffc4ff8dc80f4dfffffff11f9dffffffd51f3dffffffcfff0dc05f0defffafc88fadffffffc44f6dc0",
  "ff4fffffffd00f0fdf1f5dc81f4fc20ffdc4645fcf44edc4444dfffffff555ddg18/c5f44dc5dd5deeeeef",
  "cfccefffffffc444cdf4f44fffffffc6cf4fcf444dcc45cdc464fdg120/82014fc4f1ef888fcffffffff11",
  "1dfffffff91515fffffff80f94f90114fef236f888defffffffcccdcff3f36fffffff800f5faf214fc889c",
  "fc001g122/8c988ffeaaab8888cdg19/99999ffffff99fdf98ad88dbaaaab9f99f9g12/88f88ffffffff88",
  "f899ff8c9cfcdcde988f9802c2bc44ced80085fffffffff9999ffffff911919ffffffc0f809f0fc09fffff",
  "f89c8adffffffc44cfd80f80fffffffa23f2b8f0f09cf498fcf08fd84588b85188b809fdbg18/91519ffff",
  "fff92f08b88109ba232ab9898fbffffffc454ef80ff8ffffffff01f8f8f988bffd5ffc012ffffffff8f008",
  "98f0f59ffffffff55dfffffff9f3f19ffffff8ff0098f104fbf262bcffcedffffffcf444d9ff00g13/8f10",
  "09ffffffcf00f9aaaaab8c888d8888c9g18/99b999ffffffcff889999999aaaaabaaaaefffffffcccccd89",
  "f89fffffff888f998f88a9e88d8dc998f9804ffbc4f08d804049fffffff15199ffffffb3733bffffffa2f2",
  "2f825009a2622b88d9a9ffffffc45f4f80f00fffffff804ff9ef644df8410dc040f9c22f4bde2fc9e22f49",
  "fffffff33ff9ffffffd33f59ffffffc2ff49c23f49f33f7beaafe9ffffffceefcde2ff6ffffffff2ff49cf",
  "2f49cb3fffd33ff9af223f8fca8f8f0f4fffffffff119fffffffff1f1fffffff9ff00fff100faf223f8f8c",
  "afffffffcf444faff23fffffff8f0f0ffff89fff010fcf00ff80018fb409f9f851c9fffffffff5fdffffff",
  "b3f3bbffffff81f199801989a227af9999b9ffffffc4c5cda0f38fffffffa22fab8f0189ffffffc101f980",
  "020f84008f8008cffffffff111fffffffff1151fffffff94f00f95911faa222fa888afffffffc4444f8ff1",
  "0fffffff8f0f0fffffffc80f4fc0f2fff00f0ff5008ff2226g20/1ff1ffffffff0f4fff0101ff2222ff8af",
  "affffffff4444ff0f04ffffffff00f0fff000ff801aff88fffaf2fffaf22abaf226bffffffff33bbffffff",
  "ff777fffffffaff22bbffafbaf222bbfbbfbffffffff777g13/afff2bafa2ebef232fefaafbc445ffcf4ff",
  "dd555fdfffffff5f5fdfffffff555fdg12/e6f6ffe666ffccccfdffffffec4ffdc4g10/c44ffdcf54fdcc4",
  "5fdd555fd84010fffffff800159ffffffff1ff9ffffffdf55ddffffff80f10988ff8fa223fbeaababfffff",
  "fc4fd4d80fd0fffffff901f898f050fef232fd5f3f9a1492bc55ccdd119d9fffffff9199fffffffff1999f",
  "fffff81f809911809efeeefbbfaebg12/81ff0ffffffff98ff9ffffffebeb2fc108f982940b979f9982df4",
  "9fffffff39ffbfffffff39f19ffffff82f489829009b3b3bb8f98f9ffffffc6f4fd8ff01fffffff829f89f",
  "f9019caf3cdfafcf9d5555f9519dff1115g19/91111fffffff91f11fb333bfbbbbbf9d99fffffffff5555f",
  "91f1ffffffff999f9f9f1f1fdd353fd111g122/cf454fcf4fffcf44cg19/df555fffffffcff44fcf544fef",
  "eeefcffcefffffffcfffcg13/cf4f4fef444fcfcdcfcf4cfffb999bfd99f9g13/9999bfffffffb99f9ffff",
  "fffdfdddf9999bfbbbbbg13/dddddg13/99f99ff9999f9d99df999fbb3333bfffffffa626bfffffff333fb",
  "ffffffb3b3bbffffffa2f22baafaabbf333baafaabffffffe6666ff2f22fffffffe22f2bafaafbffffffea",
  "3afb820fffa626af88004ffffffff5f5dg19/91f4ffc0100ff2262f8c8fafffffffcf444f80f0ffffffff8",
  "f0f0f8f0f9fc8010ff220ff919f1fa4af8fb3bf7ffffffff59f9fffffff959f1fffffff80ff0f839f0ff2a",
  "f2f889fafffffffc4cf4f80ff0fffffff80af1f8f8f0fd99f1fc48fff8ffa8b8ff089aff0c9fffffffff19",
  "9ffffff9ff11fffffff8ff8898ff029eff22b8ff8a9ffffffcffc4dfff00fffffffcfff0f9ff119cff10dc",
  "ff1f9c0204b8421cb902f4bfffffff133dbffffff91f15bffffff88f8cb80304fe222eb88a8ebffffffc56",
  "54f80f0ffffffff802fcbaf704bd821ffc020ff"]

/-- Packed bitset 1 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask1 : Nat := sunMask% [
  "c00fffc4ff8dc00f4dfffffff11f9dffffffd11f1dffffffcfff0dc01f0defffafc88fadffffffc44f4dc0",
  "ff0fffffffd00f0fdf1f1dc81f0fc00ffdc4445fcf44cdc4444dfffffff555ddg18/c5f44dc5555deeeeef",
  "cfccefffffffc4444df4f44fffffffc44f4fcf444dcc454dc444fdg120/80014f84f1cf888fcffffffff11",
  "1dfffffff91115fffffff80f14f90114faf236f8889efffffffcccdcff3f36fffffff800f5f8f014fc889c",
  "fc001g122/88988ffeaaab8888c9g19/99999ffffff99f9f9889889baaaab9f99b9g12/88f88ffffffff88",
  "f899ff889cfcdcdc988f980080bc44ccd80085fffffffff9999ffffff911919ffffff80f809f0f809fffff",
  "f8988a9ffffffc44cfd80f80fffffffa23f2b8f0f09cf090fcf08f980108b85108b801fdbg18/91119bfff",
  "fff90f08b80109ba232ab9898fbffffffc454cf80ff8ffffffff01f8f8f988bff55ffc010ffffffff8f008",
  "98f0f59ffffffff55dfffffff9f1f19ffffff8ff0098f100fbf222bcffcedffffffcf444d9ff00g13/8f10",
  "09ffffffcf00f9aaaaab8c88898888c9g18/999999ffffff8ff889999999aaaaabaaaaafffffffcccccd89",
  "f89fffffff888f998f8889c8898dc998f9804ffb84f089804049fffffff15199ffffffb3733bffffffa2f2",
  "2b805009a2622b88d9a9ffffffc45f4f80f00fffffff804ff9cf444df8410dc040f9c22f4bd62fc9c22f49",
  "fffffff33fd9ffffffd33f59ffffffc2ff49c23f49f33f7bcaafe9ffffffceefcde2ff6ffffffff2ff49cf",
  "2f49cb3fffd33ff9af223f8f888f8f0f4fffffffff119fffffffff1f1fffffff9ff00fff100faf223f8f88",
  "afffffffcf444faff23fffffff8f0f0ffff89fff010fcf00ff80018f9401f9f011c9fffffffff5fdffffff",
  "b3f3bbffffff81f199801189a223af9999b9ffffffc445cd80f18fffffffa22fab8f0189ffffffc101f980",
  "000f84008f80004ffffffff111fffffffff1111fffffff90f00f91111fa2222f8888afffffffc4444f8ff1",
  "0fffffff8f0f0fffffffc80f0fc0f0fff00f0ff5008ff2226g20/1ff1ffffffff0f0fff0101ff2222ff88f",
  "affffffff4444ff0f00ffffffff00f0fff000ff8010ff88fffaf2fffaf22abaf226bffffffff33bbffffff",
  "ff777fffffffaff22bbff2fbaf222bbfbbfbffffffff777g13/afff2baf222bef232fefaafbc445ffcf4ff",
  "dd555fdfffffff5f5fdffffffd555fdg12/e6f6ffe666ffccccfdffffffc44ffdc4g10/c44ffdcf54fdcc4",
  "5fdd555fd80010fffffff800159ffffffff1ff9ffffffdf555dffffff80f10988ff8fa223fbaaababfffff",
  "fc4f54d80f10fffffff901f098f010bef232fd1f1f981090bc55ccd911959fffffff1199fffffffff1919f",
  "fffff81f809911809efeeefbbfaabg12/81ff0ffffffff98ff9ffffffeb2b2fc108f982900b979f99829f4",
  "9fffffff39ff9fffffff39f19ffffff82f009829009b3b33b8f98f9ffffffc6f4fd8ff01fffffff829f09f",
  "f9019caf10df2f0f9d5555f95119ff1115g19/91111fffffff91f11fb3333fbbbbbf9999bffffffff5555f",
  "91f1ffffffff999f9f9f1f1fd9111fd111g122/cf454fcf4fffcf444g19/df555fffffffcff44fcf544fef",
  "eeefcffcefffffffcfffcg13/cf4f4fcf444fcfcdcfcf44fff9999bfd99f9g13/99999fffffff999f9ffff",
  "fffdfdddf9999bfbbbbbg13/dddddg13/99f99ff9999f9999df999fbb3333bfffffff2226bfffffff333fb",
  "ffffffb3333bffffffa2f22baabaabbf333baafaabffffffe6666ff2f22fffffffa22f2bafaafbffffffe2",
  "32fb800fffa622af80004ffffffff5f5dg19/91f0ff80100ff2222f888fafffffffcf444f80f0ffffffff8",
  "f0f0f8f0f1fc8010fd000ff919f1f848f8fb3bf7ffffffff19f9fffffff919f1fffffff80ff0f819f0ff2a",
  "f2f889fafffffffc4cf4f80ff0fffffff808f1f8f8f0fd99f1fc08fff8ff88b8ff0898ff049fffffffff19",
  "9ffffff9ff11fffffff8ff0098ff009aff22b8ff8a9ffffffcff44dfff00fffffff8fff0f9ff119cff10dc",
  "ff1f980204b8421cb902f4bfffffff131dbffffff91f15bffffff88f8cb80304fa2226b88a8ebffffffc56",
  "54f80f0ffffffff802f4b8f304bd821ffc020fb"]

/-- Packed bitset 2 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask2 : Nat := sunMask% [
  "g10/bdg13/bg26/bffbffbg21/7g17/7g27/dffffdg13/dfffdg19/dg31/7fffdfdg29/5g134/dg35/dg17",
  "/bfbg18/7g20/ddbffffff5g133/bg37/bffffffffbfffffff9fbff9g12/edfdg20/efefffffedfdg12/ef",
  "fcg10/bff9g18/eafffffafffbffffffa9fcffffffffee7efffcfcg20/efffffff7cg51/affffbabebbfff",
  "ffffffeffffffffeefeg46/7f9ffffffdfffffffff7dg19/dfffbffff6fffff7ffdffcg17/5g28/74fdg12",
  "/cffdfdg30/cg11/efffffffefffffffffefffffddg10/ecefffffffffecfffffffdfdg126/df7fdg14/bb",
  "g21/eaffffeag10/eaag10/effffeg23/dfffffff7g131/7ffdfff7g39/e7g10/dg11/efffffdg40/9ffd9",
  "g37/deffffbff7ffeeffffaafcbg37/ceg19/d9ffffeg39/b7fbffefffffeefbffffffffefffffcfcfffff",
  "ffffcg34/eff6g10/b7bg25/bffefbefffffbfbffbg24/eg11/efafbg19/dff7fdg11/dg24/eef6ffeef7f",
  "fccfefdffffffeeffffceg10/ecfffdffffffcfeffffffffdg48/c8ffbfeaffbffeffffeaafbbffffffeef",
  "fffccfdg13/dffffffefafbffffffdffffffff7g17/bfbg19/afffbfffffbbefffffbffefbg26/eg11/eff",
  "fff6eg14/dffffdg30/8affffabb6bfffffff8fbcf9g15/6ffffffffeefffdffffffdffffffefcfdffffff",
  "dffdfffffdg40/77g26/dff5g29/dg267/bbfbg26/bfffbg49/bg136/bfffffcffcg33/9ffffebfefffeff",
  "ff8eg10/efffffcdg22/eafffffefcg27/dg22/9fffffbbbffffeffffc8g11/effffccg11/cg10/ddbg249",
  "/"]

/-- Packed bitset 3 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask3 : Nat := sunMask% [
  "g10/bg138/dg222/dg35/dg17/bfbg182/bg37/bg18/bffbg97/bg17/dg12/7g88/ag28/effeg66/dg19/d",
  "g20/eg98/cg19/efffffffffefffffdg11/eceg147/dg18/bbg21/ebg18/ag10/effffeg170/7g63/eg46/",
  "9ffdg38/deg16/bffcg59/d9g59/bg26/cg37/6g55/bg60/dff7g13/dg36/dffefdffffffefffffcg83/cc",
  "g17/bafbfffffffeeffffceg166/dg35/aag16/dffcfdg15/7ffffffffeeg28/dg77/dg300/bbg219/bfff",
  "ffeffeg50/9g17/cg60/dg41/9g17/eg274/"]

/-- Packed bitset 4 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask4 : Nat := sunMask% [
  "g10/bdg114/dg110/5g134/dg35/dg17/bfbg39/dfbffffffdg133/bg54/9fbff9g12/eg23/efefffffedf",
  "dg29/9g36/b9fdg10/7g35/7dg51/eg28/eeg50/9g17/dg103/dffdg32/cg19/efffffffffefffffdg11/e",
  "cg148/dfffdg37/eg18/bag10/effffeg170/7g63/eg46/9ffd9g37/deg16/bffcbg37/eeg19/d9g57/efb",
  "g26/cg37/6g55/bg60/dff7g13/dg36/ddfefdffffffeeffffceg22/cfeffffffffdg48/ceg18/efffffff",
  "ffeeffffceg22/efeg37/bg19/ag17/bffeg28/eg11/efffff7g15/dg35/eeg16/dffcfdg15/7ffffffffe",
  "eg10/dffffffefcfdffffffdg77/dg521/bfffffeffcg50/9g17/eg23/effffffefcg27/dg40/d9g16/ceg",
  "22/dfbg249/"]

/-- Packed bitset 5 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask5 : Nat := sunMask% [
  "g10/bg14/bg29/bg70/dg22/dg258/dg17/bg184/bg37/bffffffffbfffffffffbg99/eafffffag11/dg10",
  "/eeg89/affffbabebg10/effffffffeffeg66/dg19/dg20/dg98/cg11/efffffffeg177/dg18/bg22/ebff",
  "fffag11/ebg10/eg171/dg43/eg11/dg11/eg46/9ffdg38/deffffbfffffefffffbefdg60/9g44/bfffffe",
  "fffffeffbffffffffeg68/bg25/bffeffefffffbg82/dg24/eg11/dffffdffffffeg89/cag11/efffffaaf",
  "bfffffffeeg208/8affffeffeffffffffdffcfdg54/dffdg375/bbg28/bg238/effeffffffffdeg10/eg40",
  "1/"]

/-- Packed bitset 6 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask6 : Nat := sunMask% [
  "g10/bdg46/bg67/dffffdg73/dg166/dg35/dg17/bfbg39/ddbg261/eg42/ag10/b9g11/efffffcg22/eg6",
  "5/babebg19/effeg48/bffffffdg10/dg28/eg11/eg62/cffdfdg30/cg19/eg15/ddg11/ceg10/dg136/df",
  "ffdg14/bg22/effffffag11/ag11/effffeg166/dg55/dg11/eg46/9ffdg38/dfffffbg11/bafcg38/eeg1",
  "9/d9g44/bffbffffffffeffbg14/cg11/cg37/eg41/eg10/bffbg38/bfbg19/dffffdg11/dg24/eeg10/dc",
  "fffdffffffeeffffceg10/ecfffdffffffcfeg57/cg18/aafbfffffffeeg28/efafbg35/bg19/affffffff",
  "fbfffffffbg31/eg11/eg21/dffffdg30/efffffabfebfffffff9fbcf9g24/eeg10/dg17/dffdfffffdg68",
  "/dg527/cffcg38/effeffffffffdeg16/cdg22/eg36/dg28/bbbfffffffffd8g11/effffccg22/ddbg249/"]

/-- Packed bitset 7 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask7 : Nat := sunMask% [
  "g10/bdg14/dffdg10/bfffffffdfffbg43/dfffbfffdffdffffffdfdffdffffffdfdcfdcffcg35/eefffdf",
  "ffffffffdfccefffffffeeffeffcfeeffffffffeefefffceefccffedfffdfdg126/dffdff9g23/bbg10/9g",
  "17/bbg30/dfdfbfffffd9dfffdfddg133/bg28/bbg14/ddcdffffff9fddf9g12/ccffcfffffffffef899ff",
  "fefefcdcdefcdfdffffffefdefdaffcg10/dff9ffffffbbg19/dfdffffffb9fcfdfffffffefffffcfeg14/",
  "afcff9efffffefccffffffffaffebbg37/efefffffeg20/eeffeg14/affafbfffbbffffffeefeffffffff9",
  "fdf9dfffff9ffffffffdfdfffffffbffffbg16/cg11/edg10/efffffdg13/9fdfb9ffffffdffffdffffffc",
  "fdcffcffcfdg30/cffecg14/eeeefffffffeeffefcdffdfffffffcccfdddfdffdecfdcddfddfdfffffffff",
  "cddg13/dffdg22/efffffdfdg37/ceffdfffeedg18/dfffdffffff9fffffffbfff9fffffffbfffbffffffc",
  "effdfffffddfffffffaefe9fffffffeffffeeffeg17/e9ffffffdffffdg131/dfffffdg34/dfffffddffff",
  "fffdfffdfffffffefffffeg33/dffffff8ffd9ffffdg21/bffbfffffff9eff8ffffddfffffffbafdag25/8",
  "fff9fffffffecffcfdeg12/dd9g26/bffbg15/dddffffffffeefag14/efefffffffff8ff8ffffffffcfdef",
  "ffdg18/efbg39/eg13/bg28/bbffefefffffag13/eg18/dfffdg27/effffffffdccefdffffffeeffffceg1",
  "0/eeffffdfdfffcdcffddfdffdg12/ag35/8eff8fffffcffffffffaefbfffffffeeffefccffcfffffff9fd",
  "f8f8fefafefefafdg11/effeg18/bg11/bfffffffaffeag13/bffeeg13/efffefffffffffefffffffffefe",
  "fefffeeg14/dffffdg31/efefffffeefffffffdfdcfdg12/dffefffffffffedfefffffffdffffdfefcffff",
  "ffffdfddfffffdg50/dfddg14/dg23/ddg496/affeffcffcfffffffffdg25/effffdcffffffff9ccg15/ec",
  "feffffffff9fffffbfffffcfcdfffefcffffffffbfffffbg13/dg21/9effffffdfffffffffd8dfffffffff",
  "eeffffccg16/efefffd9ffffcecg243/"]

/-- Packed bitset 8 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask8 : Nat := sunMask% [
  "g10/bdg17/dg96/dg78/dg22/dffffffffdg128/dffdg38/dg59/dfffffdffdg133/bg72/cdg22/efefffe",
  "fedfdg11/dfffcg13/9g49/efffffcfeg29/cffffffffbfffbbg66/eg27/bfffffffeffeg12/9g17/dg77/",
  "bfffffffdffffdg12/dffdg32/cg29/efffffddg10/ecfffdffffffeeg178/eeg34/eg29/dg204/eg46/9f",
  "fd9g37/deg58/eeffffdeg13/d9g86/cg37/eg88/eg40/dfffdg48/eeffffceg22/cfffffdffffdg48/ceg",
  "28/eeffffccg16/efefffefefffdg33/bg19/ag49/efffffffffefeg21/dg36/eg37/efffffffffeg10/df",
  "fffffefcffffffffdg77/dg521/bfffffcffcg68/edg22/efeffffefcg81/effffccg16/efefffffffffdg",
  "245/"]

/-- Packed bitset 9 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask9 : Nat := sunMask% [
  "g10/bdg17/dg10/bfffffffdfffbg47/bg13/dfdffdffffffdffcffcg38/eeg25/eeffeffcfeeffffffffe",
  "ffefffffefceffeg133/dffdg26/bg11/9g49/dfffffffffdbdfffdg136/bg86/efedffffffefcfcfefcff",
  "dffffffffdffdfffcg13/9fffffffbg47/cfeg16/effbffffffffdeffffffffaffebbg39/eg26/efffeg17",
  "/afffffbfffffffeffeg10/df9ffffff9g23/bg40/efffffdg17/bbffffffdffffdffffffeffffffffdfdg",
  "30/cfffcg25/eeffefcdffdfffffffcefffdffffffeeffcg16/eg15/dg25/eg45/ceffdg337/eg46/8ffd9",
  "g29/bfffffffdeffcg43/8fffbfffffffeeffcfdeg12/df9g26/bffbg46/efffffffff8ffaffffffffeffe",
  "fffdg18/efbg82/bfffefeg38/dg52/eeffffceg11/eg10/cfdfffdffffdg12/eg35/ceg28/eeffefccffd",
  "g15/efefefefefdg33/bg11/bfffffffbg83/dffffdg31/efeg32/dffeg20/dffffffefeffffffffdg77/d",
  "g521/affeffcffcfffffffffdg25/eg32/ecfeffffffffbg11/efeffffefeg80/efffffcdg18/effffbfff",
  "fdfdg243/"]

/-- Packed bitset 10 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask10 : Nat := sunMask% [
  "g10/bdg17/dg22/bg47/bg25/dffffdg73/dg31/dg170/dg59/ddffffdffdg253/dag53/b9g11/efffffcg",
  "22/eg17/affebbg45/eg20/eeg17/bffbg13/eefeg12/9ffffff9g10/dg42/dg42/dffffdffffffcfffffc",
  "ffdfdg30/cg19/efffffffffefffffddg10/ceeffdffffffecffffdffdfdfffffffffdddg16/dg68/cfffd",
  "g24/dfffdg37/eg18/aeg10/effffeg29/dg204/eg46/9ffdg38/dg17/bafdg26/9g11/eeffffdeg13/d9g",
  "56/effbg14/eg11/8ffbg34/efbg39/eg13/bg28/bbg10/bg13/eg22/dg36/dcfefdffffffeeffffceg10/",
  "eeg10/cfefffdffffdg48/cfffbg14/aefbfffffffeeffffccg10/dfffbfffffffefefbfdg11/eg21/bg19",
  "/efffbg13/bg65/dffffdg39/effffffffdffcfdg25/eg10/dffffffefcffffffffdffdfffffdg50/dffdg",
  "14/dg23/dg497/efffffcffcg41/efffffffffcg16/edg10/dg11/efeffffefcg14/bg35/dg17/dg17/cg2",
  "3/dfffffdg245/"]

/-- Packed bitset 11 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask11 : Nat := sunMask% [
  "g11/dg17/dg10/bg11/bg47/bfffdffdffffffdfdfffffffffdffcffcffcg35/eg26/eefffffefefffffff",
  "ffeg10/ceg166/bg61/dfdfffffffdbdfffdg254/efdfffcg41/dfdg25/efeg16/cff9ffffffffceffffff",
  "ffaffefbg39/efffffeg20/eeg17/bffbfffffbfffffffeefeg10/dfdffffff9g10/dfffffffbffffbg16/",
  "dg29/dg15/dffdffffffdg11/cfdcfffffcfdg33/edg25/eeffffcfffdfffffffceffdfdfdffdeefdfddfd",
  "g12/cfdg39/efffffdg39/eeffffffffdg331/efffffeg40/8ffddg26/bffbg11/9ffffddg37/9fff9ffff",
  "fffeeffffdeg12/dfdg26/bffbg15/dfdg28/efffffffffaff9ffffffffeffffffdg18/efbg39/eg42/bg1",
  "1/bg13/eg50/eg20/eeffffceg11/effffdfdfffcfdfffdfdg82/effffdfffdg13/dg11/dg33/bg11/bg11",
  "/bg79/dffffdg33/efffffeg26/dffefffffffffedfffffffffdffffdfefeffffffffdfdg75/dg521/affe",
  "ffcffcg35/effffdcg26/effeffffffffdg11/cfcdfffffeg58/dg21/efffffcg29/cfcg243/"]

/-- Packed bitset 12 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask12 : Nat := sunMask% [
  "fdffffddff9dg13/9ff9dffffffffbfbfffffffdfffbdd9g65/dffdfdffffddg12/dfffdg18/dffffdfdfd",
  "g27/dfdg153/eg10/dg23/bdfdffffffffdffffffdfdffffffffdcg11/eg28/dcg251/8bfffffffffeg23/",
  "bdbff9g11/df8g10/b9g10/eefffffdg22/eg15/dg31/b9fdg14/a8bf9bfffffffcfefbffffffeffeg44/9",
  "ffd99cffffdg18/9fbfd9g10/bdcfbddfffaffbdffcg17/dg33/eefffdffddfcffdfdg30/cfffffddfddfe",
  "eeg15/efefffddfdg21/ceg10/8fffbddffdddffffdg10/d9g18/efffff8aff9bafffffbfffbbffffffeef",
  "ffffdg23/cg11/bbfffdfffdg14/bg10/dbbfdfffffffcffffffaffdffbbffffabg10/eg29/bg20/9fcg15",
  "/bg11/9fffffffdfffbffffddfeffffffffdg42/bffffffffeeffffdfdfdg41/dfcffffffeffffdfdfdfff",
  "ffffeeffffdg35/affff9ffdffdg12/bg11/bfdffffffffdfffff9ffdffafffffbafdffffffffeg29/ceg1",
  "1/8ffdffdfd9ffffeg21/9ff9g14/8fdfffaeg16/efefffdfdg44/eg13/bfbbg22/bfbfffffaffffbbfbff",
  "bg36/efafbffffffffdg10/dffffdg11/dfffffffdfffdg12/eeffffeeefffddfffdg12/ddg22/cfeg10/c",
  "afdg24/bffffffdffdffffffffcfffbffffffffaaffbfaafbbfffffffeg28/efafbffffffffbefffddfdff",
  "dffdfffffffff9bg21/cfffffb9bdffffefffbg43/eg10/abffbdfff9feffffdg30/cffffdaabfbfffffff",
  "9fbcffffffffeffeffdg23/cag16/9ffdfffffdg20/9fbdbfffffffdfffffbfbfbfffbfffdffdg14/dg23/",
  "dfbg250/bfffbg19/9bf9ffffffffbfdg13/df9bfbg50/bffbg607/"]

/-- Packed bitset 13 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask13 : Nat := sunMask% [
  "g10/bg14/bffbg23/bffbg70/dffffdg13/dfffdg23/dg234/dg18/eg347/bg10/b9g106/aabfbbfffffff",
  "ffeg102/bddfffdffffffbfffdg98/cg11/eeeg183/dg18/bg22/effffffafffffbfffffebg180/dfdg41/",
  "dfcg11/dfdg56/9ffdg38/dfffff9fffffafffffbefdg60/9g44/8fffffeeg83/bfbg23/bfbfffffafffff",
  "bfbg105/efffffefeg86/bg18/cfffbffffffffaeffbfaag181/9g37/effffdeg13/bcg56/9ffdg44/bfbf",
  "bg326/9bf9g24/df9g664/"]

/-- Packed bitset 14 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask14 : Nat := sunMask% [
  "ffffffdfffbdg16/bg19/dfffbfdbg70/dffffdg45/dg27/dfdg164/dg35/dg18/eg11/eg28/dcg262/eg4",
  "2/ag10/b9g10/eefffffdg22/eg65/eeg13/effffffffeffeg44/bfffbbfffffdg34/bfdfffdfffeffbg66",
  "/cffdfdg30/cfffffddfddfefeg15/efffffddg23/ceg135/dfffdg14/bg22/effffffaffdffbfffffag11",
  "/eg169/dfdg43/cg11/dfdfdfffffffefffffdg40/9ffdg38/dfffff9ffdffafffffbafdg38/ceg20/9g44",
  "/9fdfffaeg16/efffffdfdg44/eg13/bfbg23/bfbfffffaffffbbfbffbg38/afbg19/dffffdg11/dg24/ef",
  "ffffefefffdffffdg12/dg23/cfeg38/bg18/cfffbffffffffaeffbfaafbbfffffffeg28/efafbg55/eg17",
  "/bg63/9ffffffdg30/efffffeg11/bfbcg56/9ffdfffffdg32/dfffffbfbg27/dg23/dfbg969/"]

/-- Packed bitset 15 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask15 : Nat := sunMask% [
  "g126/dffffdg17/dg23/dg187/eg35/dfdg26/ddg293/bg35/dg28/bbg181/ddg25/dffffdg11/dffffdff",
  "fbffbdffdg52/eg58/eg59/efffffffffdg17/9g29/bffffffbg59/dfffdg14/bg10/dg21/dffbg68/9g17",
  "/bg92/efffffffdfdg41/dg13/dfdg51/affffdg18/bg13/dg14/9g11/bffdg51/bg59/eg84/bfbg25/bg1",
  "1/bfbg105/eg66/eg27/bfffffffffdg21/eg59/befffdg18/bbg94/affffffff9g42/deg11/bfbdg56/df",
  "fdg26/dffdg14/bfffbg302/bg23/bbf9g10/dg18/bg661/"]

/-- Packed bitset 16 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask16 : Nat := sunMask% [
  "g10/bg14/bffbfffffffffbg16/bg70/dffffdg17/dg23/dfdg185/eg34/bdfdffffffffdffffffdg11/eg",
  "40/deg251/8bg35/bff9g13/8g10/bbg40/eg141/99g26/bff9g11/dffffdfffbffbg56/eg45/cfffffddf",
  "fdffeeg46/eeg10/cffffdfffddg17/9g18/efffffcefffbg10/bbg49/bffffdfffdg14/bg10/dbg10/cff",
  "ffffbffdffbfffffag62/9g17/bg19/dfffffffffdg53/bffffffffefffffffdfdg41/dfcg11/dfdfdg49/",
  "affff9ffdg27/bfdffffffffdfffff9g11/bafdg38/ceg11/8ffdg32/9g17/8g90/bfbbg24/bg11/bfbffb",
  "g36/efbfbg61/efffffffeg45/cfeg10/cffdg24/bfffffffffdg21/efffbfffffbg40/bg13/dffdg15/bg",
  "28/b9g10/bg54/abfffffff9g37/effffdeg11/bfbcg39/ag16/9ffdg38/dfffffbg53/dg971/"]

/-- Packed bitset 17 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask17 : Nat := sunMask% [
  "dddfffffff9deg13/dffdg10/bfffffffdfff9dcddfbdefffbg13/efffffebg10/d9df9ffffffdffffffcb",
  "dfffcefcdfcffefdcffcg35/dddfdfdffeeffffdffcffffffffeefefffcfddfffffffeeffffcffcfdcffff",
  "ddg125/9acddfffffff9fdfdg19/99f9dfffffffdff9df9cd9dfffebffbaeg10/efffffbfbg10/cfdfbff9",
  "ffd8cfffdac9g243/8fffbcffffd8fdg21/dfdff9ffffffdffffdfcfffdffffff99dfffffffffeeffff98g",
  "16/8ffff9cfffffffdfffcfdcffeffeg26/dddfffffffffdffdffccdcffffffffdcdcffffffffeefeg15/d",
  "dfffcffcffffffffcefeffffffff8fca99afffd9ffffffffdfdfffffff9fffb9fffffffffb9dcfdedfbfef",
  "fbdffefdg12/9ffb9g13/cffefdffffffcfcaffeeeeffcfccddcfdcddg30/cffdddddddddefeffffeeffff",
  "fffffeffeffcdfddfffffffcecfdfdfffffeccdfddfddffccfffbcff99ddffbdg10/9d9g21/bbfcff9f9ee",
  "ffbfdff9b9ffffffefffffecfddfffffffccfffffffdfdffffffcef9ffeaffffdfffdfffffdffffffffbg1",
  "0/dbffdfffffffcfffdfcfffdffbfffffag11/effffebg11/affdfdg11/dbffffeffeffcfcedfcfdfdffff",
  "fffffdddg19/dffddffffcdfefefffffecffffffffeffeffeg11/cfcfdffffcffffcdffdfddffcccfffffc",
  "dfdffddddg30/cfffddccfdfdefeg15/eeffffecffdfffffffeeefffcffdfdffffffcfddff88ffff8ff9ff",
  "8fffdg10/9fffffffff9fddfffffffdff9ff9df9dfaaffffb8f9ffffffffefffffaff9dfffffff9fffdfff",
  "ffffe8ffffcafffff8cf9fffd99g26/9ff9g10/dfffcd89ffaebbg14/efefffaf9dffffffff8cf9ffff8bf",
  "fffffffacfffbg11/affefbfffffffffbbbg18/effbbfbffafbafffbbbffbfbg24/afffbfeffaffefebbfe",
  "feaffcdcfffcfcffdg17/dg24/eefeffeeefffdccefdg12/ceg10/ccdffffffffdcccfffdfdfff9ccfffff",
  "ffffbfdfdbffffffffdffbffffffdfdfdfffffffdfff9f9cffbfbaeffbfaefbbfffffffeffff99ff9fffff",
  "ff9fdfff9fffbfffefbfdfffffaffdbfcffddddff9fdfffffffbfd9g10/b9dffffffeffbbf9dfbdfefffff",
  "bffbg14/89ff9ffffffffbg10/ebffbfcbfffffadcfb9fdf99bfffd9fffffffbdffbfffffffbff9fffffff",
  "cffdfdaffabfbbfbbb9fd8ffffffffeeffff8ff99fffffffaadf9ffff8bbcafbfdfafcffffffff9fd9ffff",
  "f9dg34/bbfbffbbffbfbbf9fd9g14/9ff9g14/dfffffddfdffdbd9g126/dfffefffffffdg23/dg17/dfffe",
  "g53/eg245/dfffefefffcfdcg32/dffdffcfdcdffeeffffceg15/cdg10/dfdfffffffffdccdfffeecg242/",
  "c8efdf8fefdfbg12/bffdfffffff99ffdfffffffcfffdfaeffffeaefff99eg15/8cg10/c9ffdfafffffd8e",
  "fffcbffff"]

/-- Packed bitset 18 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask18 : Nat := sunMask% [
  "g10/bdg17/dg18/dfffbg43/dg29/dffffddffdg69/dfdg164/9g35/dg59/ddg256/effffdag42/eg10/b9",
  "g10/eefffffcg22/eg17/effeg45/eg22/eefeg44/9fee9dfffff9g10/dg23/bfffffdffffffbdffefdg54",
  "/cfedffcffdfdg30/cg19/efffffffffefffffddg11/eeg10/ceg19/ddg16/dg28/dg68/dfffdg14/bg22/",
  "cfffffffffdffbfffffag11/effffeg234/eg46/9ffdg38/dffffffffdffafffffbafdg38/eag19/d9g46/",
  "ddffag17/efefffefdfffffffff9g37/efbg10/bbg35/bfffffbg40/bg13/efeg20/dg25/effffeeffffdd",
  "fffdg12/ceg10/eeg10/cfeg57/dfffbffffffffafffffaefbffffffffeg16/dg13/efbg13/cffdfddffdf",
  "dg10/bg19/efffbg13/bg59/9fff99bffff9g30/dg17/9ffcg14/dffdffffffffbag10/dag16/9ffdfffff",
  "dg45/bffffdffdg14/dffdg20/dg139/eg357/efffffcffcg41/ddffefffffcg16/cdg10/dg12/ceg369/"]

/-- Packed bitset 19 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask19 : Nat := sunMask% [
  "g10/bg15/dffdg10/bg55/dfdfbffffffdffffffdfdfffffffffdffeffcffcg35/dffffffffeeffffdffcf",
  "fffffffeefffffefdffffffffeeffffcffcffcffffddg161/bbg13/dg14/bbg30/dfdfffffffdbdfffdfdg",
  "249/efffffag53/bbg10/eeffffbag16/effff9ffffffffdfffffffffeffeg41/dg14/dedeffffffffeeg1",
  "8/dfffcffcffffffffcefeffffffff9fcfffffffd9g10/dfffffffbffffbg23/bfffffdg16/9g18/dfffff",
  "fdg11/cfceffeffeddg34/dg14/eefffffffffefffffcfffdfffffffcecfdfdfffffeecffddfdg12/ddg17",
  "/dg32/eg35/efffffffdfdg337/eg40/8ffdffbfffdg20/bg13/dffffffffabffffbafdg14/bg11/9fffdf",
  "ffffffeeffffdeg12/df9g26/bffbg20/ag17/efffffaffdffffffffaff9g14/ecg68/bfffffbg28/bg15/",
  "eeffffffffcfcg51/eeffffdecefdg12/ceg10/eeg10/cecfffdfdg19/dg44/affffffffbffffffffeffff",
  "dbff9fffffffdfffffdfffbfffffffdg71/bg17/bfffbg47/ddg48/dfddg14/dffddfffffffffdfdffffdf",
  "fdffffdfffdffffffff9fddfffffddg49/9ffdg14/9ffdg14/dfffffdg497/efffffcffcg35/dfffffffff",
  "efffffeeg15/cg11/dg11/dfcdfffffcg250/eg52/ag35/bg11/ag10/"]

/-- Packed bitset 20 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask20 : Nat := sunMask% [
  "g40/bg320/eg10/bg23/bg30/eg11/eg29/eg251/ag10/ag28/bg24/bbg11/eg28/eg148/bg23/bg23/bff",
  "feg51/eefffffffffeffeg32/eg11/eg20/eg27/eeg10/eg58/efffffffffbbg49/bg23/bg11/bg10/eg12",
  "/bfffffag11/eg52/eg47/eg60/eg119/ag10/bg24/bg22/efffffbag40/eag11/ag35/bffbg20/bg17/ef",
  "eg50/affffbg10/bg19/eg11/affffbbffffbg36/efeg69/eeeg45/efeg10/eg59/afffbfffffbfffffffe",
  "g32/bg32/bg40/bg54/bg10/bffffbg19/bffbg25/bg42/bg971/eeg22/bg11/bg23/aeffffbeg40/aefff",
  "ffffff"]

/-- Packed bitset 21 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask21 : Nat := sunMask% [
  "g40/bg23/bg116/eg17/eg197/bfbg11/bg11/bg45/bfffffbg245/eg10/ag53/bbg10/eeg27/beg143/ef",
  "fffbg47/bg48/efffffeeeeffffffffeffeg51/eg10/eg30/eg11/eg49/bfffffffffeffbffffbbbg43/ef",
  "bg122/effeffffffffeg47/eg44/eg14/eeeg57/eg53/efffffeeg10/ag14/bfffffffffbg22/afffffbaf",
  "bffffffffeg29/eeffffeafffffeeg34/bffbg20/bfbbg14/eg17/bg17/aeg54/bg12/bbfffbg35/efffff",
  "bffffeaffefeg57/eeg46/eeg11/eg59/afffbffffbbfffffffeg26/bg28/bfffffffffbg40/bffbg27/bg",
  "17/bg139/bg35/bg14/bffbg286/eg615/bg12/bg34/eafffffbeg28/bg11/affffebffff"]

/-- Packed bitset 22 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask22 : Nat := sunMask% [
  "bbf999eaea88aae888ffffffafe9f9aeeeaabaea88ffff9ffbff99eeeccceafaa8faebeaaae888effeccaa",
  "eafaffffffaae88fefecccffffffeafa8feefcdeeefcceeefceg13/eeffeefefefeffffdffefccefffddfe",
  "efeceeffcceeefceeeefecffefcceeefeffeeffcfeffcceeeffceeefecfbbc8c8bac8fcbbd9d9ffffffbac",
  "9cdbacfc8bbcacffffffffbf9ffffcddcbefac8fedccebac8d8fedecebac8c8bafaffbad8cfffccfcbaf9c",
  "cfaeacffac88ffecccg13/bbc98fbac88fbaea8ffeffdffacffffeeeefbafa8fbacaaffefdcfffdecfbac8",
  "8fbaffffffc88fffcf8fbaff8ffaca8ffac88caaeaaaaaeaaag12/aac988bada88fecf8cfac888fefcccaa",
  "fa88ffffffaad988eedeccbbc8b8aafaffafc88fafd888eefdcceaea8fafc888aecc88feccccffffffafc9",
  "89aecc88fecaf9fecf89ffd99defcdccaeff8abfd999aec88feedeccffffffaefeffaec88fafc88feefdcc",
  "eececffafaaaaac888aac888fffffffff999aeeaaabacafffecf88fbf999eeccccaffa98aac888aad888ff",
  "ffffaacad8aafffffaf88fafccc8faf99ceaca8faad8a9aaf8a8aaffaafffffffaf9f9bad8acfedfecfedf",
  "acfad8afeedcfcaafaffaaf8f8abdaa8eedeeceedcecfffffffbdaafaff8afaaf9fceadaafaacf88afcf8c",
  "aacf89ffffffaacf89aacf88facff8fecf88facf8feedfccbaff88aaff88aacfa8eedfccaacf88aaffffaa",
  "efafbfdf99aaff8deaefafaecac8aecacaaeeef8g12/aecac8becec8fffffffefac8ffdfddbffbdfaecac8",
  "aeeaeaeedfccaecac8aefaffaeeacfbfdbf9aefbcceecaefffc888fac88cg13/ac98bfac888faeaaafecf8",
  "8ffc88cffccecfaff88fbd999fac888fedecffffffffafafffac88fffcc88fbf98cfadaag241/aafaaabaf",
  "aaafefeeeg12/bbfbbbfffffffeffaafafebaeefffeaffaaaaafaaaaaffbaeefeeeaafaaaffffffaafaafa",
  "fffabffffffebfabfaae9faaaf98eaaed8affffffbff99bbae98abaef9affff9bffffffeeedceaafb8aaae",
  "98aaaef8affffdfaae9aaaaffffaaef9fffffffaeff8efaeb8faada88baca88abefaeffffffaacb99aaca8",
  "cbaca8afecf88fbfb99ffdfddeafa88aaca88bbdbd9eefeccafce88aafaffaafa8fffffffaaff8ceacf8ff",
  "eefaafbeaaafaeaeafffffffaebfbfaeaaffeeaaefeefaafaeafafffeeefafbaafafaaafaeafbfefeeefae",
  "aaafafafffaeaafffeeeffbfbaefeeaafafcf8aaec988g12/aec98baec8f8fececcfecff8ffffffeefeeea",
  "efa88aec888aef8f8eedecfaecf88bfffffaefaafafd888aefd9cffdb9feacff9eacf88eacf88ffffffeac",
  "ff9facf88fbcf88fecf89facff8fffffffaff98faff88efcfa8eedfcfeacf98ebffffeacfafefcf88faff8",
  "cfacf8faafaaeaaf88cbbfbffffffffaaf98daaf88cbafafcfeff8cfbf99deefcccaafa8cabf88cabf88ce",
  "efeffaaf88cabfaffaaf8ffbffd9daff98efaff8ffecfcdeeeeeeeecfccffffffeecdcdeecfccfefeccffd",
  "fddfecefcefeeeeeefeefeeccfceedcccffffffeedcdceefeffefcccfefecceeefdcdeececfaaf88faad88",
  "faad88ffffffffad98faad98fbadf8ffeffaffafaafeedccfaafa9fafd88faafbffeefecfbad8affafafff",
  "fffffbfd98feefdcfffffffaad9ffaac8ffaac8ffffffffaeebffbac8ffbaeaffffcffffac8ffffffffaaf",
  "fffaac9ffaac8ffeedeffabc8ffbbfaffaac8ffafeaffaaf9ffeaeag123/aeeabfaeeaffaeeabfffffffac",
  "f8bfeccdfface89fecfc9ffedcdfecccdfffe89fafcf9facc89fedecdfacc89fafefffbcc8fffccc9fbfd9",
  "dface8fbfd9b9aae898aac8fcffffffbec989aac888baca89feff88ffc888eecccceafa88eacaf8aec988e",
  "fdedcfffffffafbffeafaafffc888aff9fcffce8faacff9aaf8f9aac8f9ffffffaaf9f9bac8f9bacef9fec",
  "ff9fac8f9feccfdabfafbfac8fbafcff9ffffffaac8f9aafaffabc8ffbfdff9aaf9ffebcaffefcf88affaa",
  "bafc8a8ffffffafc989affeefbfdbbfffffceffc88affddddeffac8efcf88afc888effefcffffffeffeffa",
  "feaag10/dccefcf8faacaf8aaeafabbd9f9ffffffaac9f9bac9f8bacafffecff8fff8f8fecdfcaafff8bbd",
  "9f9aac8f8eedefcafc8f8fefeffaaeaffafc8f8affffdeacfffffffffaac9c8aacbe8ffffffaac9c9bac9d",
  "cffffddfecfccffffffeeddcceafbeaffffffaac9e8efdfecffffffbafbffaac9efffdddfaafbcceadfcf"]

/-- Packed bitset 23 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask23 : Nat := sunMask% [
  "bbf999aae888aae888ffffffafe9f9aaeaaabaea88ffff9ffbff99eeecccaafa88faebaaaae888effeccaa",
  "eafaffffffaae88fefecccffffffeaea8feefcdeeefcceeefccg13/eeffeefefefeffffdffefccefffddfe",
  "efeceeefcceeefcceeefecfeefcceeefeffeeffcfeffcceeefdceeefecfbac8c8bac8f8bbd9d9ffffffbac",
  "9c9bacfc8bacacffffffffbf9fffeccdcbafac8feccccbac8d8fedeccbac8c8bafaffbac8cfffccfcbaf9c",
  "cfacacfbac88ffecccg13/bac98fbac88fbaca8ffeffdffacffffeeeefbafa8fbac88ffefdcffedecfbac8",
  "8fbaffffffc88fffcf8fbaff8ffaca8ffac888aaeaaaaaeaaag12/aac888baca88fecf88fac888eefcccaa",
  "fa88ffffffaac988eedeccaac898aafaffaac88fafc888eefdcceaca8fafc888aec888feccccffffffafc9",
  "89aec888fecaf9fecf89ffd999efcdccaeff88bfd999aec88feedeccffffffaefaffaec88fafc88feefdcc",
  "eeca8ffaeaaaaac888aac888fffffffff999aaeaaabacafffecf88fbd999eeccccaffa98aac888aac888ff",
  "ffffaac898aafffffaf88fafc888faf99ceaca8faad8a9aad8a8aaffaafffffffad9f9aad8a8fedfecfedf",
  "a8fad8afeedcfcaafaffaaf8f8aad8a8eedeeceedcecfffffffad8afafd8afaaf9fceadaafaacf88afcf88",
  "aacf89ffffffaacf89aacf88bacff8fecf88facf8feecfccaaff88aaff88aacf88eedfccaacf88aaffffaa",
  "efafbfdf99aaff8deaefafaecac8aecac8aecaf8g12/aecac8becac8fffffffefac8ffdfddbffbdfaecac8",
  "aeeaeaeedfccaecac8aefaffaecacfbfdbd9aefbcceecacfffc888fac888g13/ac989fac888faeaaafecf8",
  "8ffc888ffccccfaff88fbd999fac888fedecffffffffafafffac88fffc888faf98cfaca8g241/aafaaaaaf",
  "aaafefeeeg12/bbfbbbfffffffeffaafafabaeefffeaffaaaaafaaaaaffbaeefeeeaafaaaffffffaafaafa",
  "fffabffffffeafabfaae9faaaf98aaae98affffffbff99baae98abaef9affff9bffffffeeedceaafb8aaae",
  "98aaae98affffdfaae98aaaffffaaef9fffffffaaff8efaeb8faaca88aaca88aaefaaffffffaacb99aaca8",
  "8baca88fecf88fbdb99ffdfddaafa88aaca88bbdb99eefeccafca88aafaffaafa8fffffffaafb8ceacf8ff",
  "aefaafaeaaafaeaaafffffffaebfbfaeaaffaeaaafeefaafaeafafefeeefafbaafaeaaafaeafbfefeeefae",
  "aaafafafffaeaafffeeeffafbaefaeaafaecf88aec888g12/aec989aec8f8fececcfecff8ffffffeefeeea",
  "efa88aec888aef8f8eedecfaecf88bffbffaeeaafafc888aef99cffdb9feacff9eacf88eacf88ffffffeac",
  "ff9eacf88facf88fecf89facff8fffffffaff98faff88efcf88eedfcfeacf98eaffffeacf8fefcf88faff8",
  "ceacf8faafaaeaaf88cbbfbffffffffaaf98daaf88cbafafcfeff8cfbf99deefcccaafa8caaf88caaf88ce",
  "efeffaaf88caafaffaaf8ffbff99daff98cfaff8ffecfcdeeeeeeeecfccffffffeecdcdeecfccfefeccffd",
  "fddfeccfceeeeeeeefeefeeccfceeccccffffffeeccdceefeffeecccfefcccceefdcdeececfaaf88faad88",
  "faad88ffffffffad98faad88fbadf8ffeffaffafaafeedccfaafa9fafd88faafbffeefecfaad88ffafafff",
  "fffffafd98feefdcfffffffaac8ffaac8ffaac8ffffffffaaebffaac8ffbaeaffffcffffac8ffffffffaaf",
  "fffaac9ffaac8ffeedeffaac8ffaafaffaac8ffafeaffaaf9ffeacag123/aeeabfaeeaffaeeabfffffffac",
  "f89feccdfface89fecf89ffcc89fecccdfffe89fafcf9facc89fedecdfacc89fafefffacc8fffcc89fbfd9",
  "dface8fbbd999aac898aac8f8ffffffaac989aac888baca89feff88ffc888eeccccaafa88aac8f8aac988e",
  "fdedcfffffffafbffaaeaafffc888aff9fcffca8faacff9aaf8f9aac8f9ffffffaaf9f9aac8f9bacaf9fec",
  "ff9fac8f9eeccfdaafaf9fac8f9afcff9ffffffaac8f9aafaffaac8ffbfdff9aaf9ffeacaffafcf88affaa",
  "bafc888ffffffafc989afeaafbfdb9fffffccffc888ffddddaffa88afcf88afc888efdefcffffffeffeffa",
  "feaag10/dccefcf8faac8f8aaeafabbd9f9ffffffaac9f9aac8f8bacafffecff8fff8f8eecdfcaafff8bbd",
  "9f9aac8f8eedefcafc8f8fefeffaaeaffafc8f8aff9fdeacfffffffffaac9c8aac9c8ffffffaac9c9aac9d",
  "8ffffddfecfc8ffffffeecdccaafbeaffffffaac9c8eedfccffffffaafbffaac9cfffdddfaaf9cceacbcf"]

/-- Packed bitset 24 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask24 : Nat := sunMask% [
  "fffffffffae8efeaaafffffffff9f9fffffffffbbbg10/bffffceg19/efffecefeafafffffffff9ag28/cf",
  "eeefceg34/ceg20/efeffeeffeffefceeg10/efffffefeeffeefeg12/c9fcfffdddfffffffbf9fffffffff",
  "bfbg16/dddcg13/eeefefeffcebac8c8ffffffbafbfffffffffafdccfbfbg10/ddg26/bbfbg10/dg31/dg1",
  "5/dfdffffffffbfffffbdbg130/efeafeedccg21/bfbfffffffffdffffddccg37/eefefbffbefeffdccefc",
  "fffffffffefccecaee8bg10/9f9fffffffbfbg11/9bffffcecg13/efeefffffffbacafcg12/bfcfe9fff9b",
  "feedag11/cecg37/edcfffffefeg19/effeeffdg11/dfefffffeffffffffedeg10/cfccffff89g10/bg12/",
  "bg14/dfcdg14/efeeffffddffcf88g14/dfb9g18/efcfffffeefcg31/efecfffdfddg18/eeffceeececcff",
  "fffffeffdfffdffdeeffccefeeg11/efeg38/eefffffdg15/efefeg19/eedfffffffcg261/bfafeffeeg31",
  "/effbg19/efffffeeffeeaafbaag24/ebg10/aff9cg16/9bffffffffbffbg16/ddg13/efefefffffffbffb",
  "ffffffffbaef9fffffffeeffcffafbffffffffbfdbdg14/bfbbfffffffbbfbbg15/dfdg23/dfafcefeffff",
  "fffaff8ffffffffeffcefacg11/eaeaffeafag55/efefffeffeeg13/bffbfffffeffbfbaffeeaffffffffe",
  "fdfecg15/dg29/eeeg24/eedfcffffffffeffefffdfffeefddcffdg15/eeffdg32/eeg23/efffeeffcfeec",
  "fdg11/efffcfeffeffeffecg28/bffbffffffffbg14/bg31/bbffbffffffffbg14/bffbg21/dg31/efefff",
  "ffefeg13/efefefffffffefcfcg17/efefffdfedeg10/dffffffbdg10/bg23/bffffdfdg23/dfbbdbg14/b",
  "fdbg380/efeffffefafefffffffffbfbffffffbbfbbbfffffffffaaffffeeeg12/eeeffeeg18/afbafffeb",
  "faeffffefffeffffffffaffaffaee8fffffffffbfdg22/ccffffdcg14/efefffffffffafc8ffffffffbff9",
  "ffbfffffeff9fffbfag11/eg17/bg22/c9ffffddg14/effeffeg17/bfebg14/efcg12/efeg15/dfdg21/cf",
  "ffffffeg48/efffffeg13/cffcffeff8fffffffbfff9g26/ddccg13/eeffeffffecg13/acbefffdffffafb",
  "fcffdfff"]

/-- Packed bitset 25 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask25 : Nat := sunMask% [
  "g11/dg17/dg10/bg11/bg25/efffeg17/eg28/cffeefeeg34/eg26/eeffeffeffeg11/efffffefeeffeg13",
  "6/dg40/dg47/dfdffffffffbffffffdg134/bfffdcdg80/efefffffffeffdcdefcg11/dffdfefcg13/9g55",
  "/ecg17/cffdffffffffdeg11/eg41/eg30/eg17/efffffeg10/eg10/dfdfffffc9g10/bg12/bg44/cfcg37",
  "/effffffffeg35/edg25/eeffefeecfcffffffffeffdfffdfffeeffcfeffeg11/eg40/eeg45/eedfffffff",
  "dg265/eg65/eg46/affddg29/bg56/eg10/eeffcffeg12/dfdg26/bffbg56/aff8ffffffffeffeffecg12/",
  "efffffefbg61/effeg14/bffbfffffeffbffbffeeeg86/eedfcffffffffeffefffdfffefffddg18/efffdg",
  "33/eg27/eeffefeecfdg11/efffefefffffeffeeg31/bg23/bg84/dg67/eg27/dfeg12/dfffffffdg69/dg",
  "519/affeffeffcg34/ceg32/efcg15/bfffffeffdfffffeg52/cg27/eg35/efcg12/eg41/eg56/efffffeg",
  "22/bg11/bg67/aefeg19/"]

/-- Packed bitset 26 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask26 : Nat := sunMask% [
  "g10/edeffeeg12/dg10/bg11/bffffceg19/efffefeffeg12/bg28/cffeefceg34/eg26/eeffeffefeeg17",
  "/efffffeg177/dg47/dfdffffffffbffffffdg131/efebfefdcdg38/ddcdg51/dcdefcg11/effdfefdg41/",
  "dfdg25/eg18/cff9fffdffffdg12/eeg40/efffffeg21/effeg17/efffffeffffffffefeg10/cffdffff89",
  "g40/cg29/cg15/dfb9g18/efcffffffefdg33/edg25/eeffefeeffcffffffffeffdfffdffdfeffcdfffeg1",
  "1/eg40/eefffffdg39/eeffffffffdg265/eg71/eg40/affdcg26/bffbg16/ddg37/baff9ffffffffeffcf",
  "feg12/dfdg26/bffbg15/dfdg28/efffffffffaff8ffffffffeffeffecg11/eeebfffeg81/bffbfffffeff",
  "bfffffeeeffffffffeg50/eg26/eeg11/effffffdffffffdffffdg19/dg62/effefffffdg11/efffefefff",
  "ffffffdg55/bg84/dg95/dg14/dfffffffdg87/dg501/affeffeefcg34/ceffffdcg26/effeg14/bffffff",
  "ffdfffffeg52/cfffffdg21/eg17/bfeg15/efcg12/eg41/eg62/eg13/effffffffbg79/aefeffffffffbg",
  "10/"]

/-- Packed bitset 27 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask27 : Nat := sunMask% [
  "fffffffffaeffffaebfffffffffdfdfffffffffbbg11/bffffceg19/efffedefeg12/bbg28/cfffefeg35/",
  "cg26/eefffffefdg40/c9g17/dfffffffffbfbg16/ddfdg19/effeffecdcdfffffffeg11/affcffbfbg11/",
  "dg29/bg10/dg31/dg15/dfdg147/efeffefdcdg33/dffffffeg38/eefeg13/eg11/effdeffef9g23/bg12/",
  "bffffdeg26/eg16/bffffffff9bfeefbg11/cg40/dcfffffeg21/effeg15/dfeg27/cfffffff89g38/dfcg",
  "27/cfcdg16/bdg20/cg47/dg21/eefffffecg22/efffffffeg52/effffffdg39/eeg274/effeg35/bg31/e",
  "effeg25/ebg10/aff9cg16/dg12/bg56/eg11/effcffefbg10/dbdg26/bfbbg15/dfdg23/dg14/eff8ffff",
  "ffffeffcffag151/dg29/eeg25/eedfeffffffffeffefffdffffeffdg20/effdg33/eg27/eeffcfeeefdg1",
  "1/efffdffffeffeffeg41/bg74/bffbg93/dg23/dg14/dffffffbdg34/bffffdfdg23/dfffdg15/bg383/e",
  "feffffefag20/bbffbbg15/eeg19/eg18/efbeffffbg11/effffffffaffafffff8g11/dg22/ccfffffcg26",
  "/efeg12/bg11/9fffffag11/eg40/ebg26/eg19/ebg14/eg14/eg17/dfdg21/eg62/eg13/cffffffffbg11",
  "/dg53/dg13/ecbffffdffffafffdffffff"]

/-- Packed bitset 28 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask28 : Nat := sunMask% [
  "bffdbfffeae9ffe8a8fffffffffdfdffffffbffbg16/ecefeffba8g12/efffecbffbfbfffffffffbbg20/e",
  "fffefffcfffefeg35/cg26/eefffffffdg21/efffeeeffffbbddfbfec9fffffddg10/dfffffffffbfbg16/",
  "cdffbffbcbg13/effeebbd9dbfffffffefdfffffffffaffcffbfbffffddffffddg29/bg10/dg31/dg15/df",
  "dfffffdfffffdg129/efaffeefebfeedccg26/effffff9ffffefefffffcag31/ecdcg13/eefffffaffbfef",
  "cdeffee9g27/ecfffffffbffffdefaffbg20/bbdbg21/af9bfeefbfffedcedfefcfdg15/dg16/dfffffdcf",
  "fffdcfdg19/effecffdffdffffffffdfeg21/efceffcfffffff8bg38/dfcfffff9bg22/9bffffffffefeff",
  "fff9g19/becffbffeffeg18/bffffbg14/dg21/eefffeffdffbg19/efffeefffffffddfcg37/eeg11/edff",
  "fffffeg31/ecdfffffffdfffffffeg244/baffafbffbebfeffeeg25/effffffffbfffffffbffbfbg18/bbf",
  "bbbg25/bffffaaefffaef9cg16/dffffffffbbffbg15/efefafff8g19/bbfbfffffffffeg11/eff8ffffbf",
  "fbbfffbbfdbd9g24/bbfbbbffdffffffb9fffdfddffff88g16/ddffff9dfffffffeff8ffffffffeffcceag",
  "124/efcfceg54/efffecg12/eeffcfffdfdffffffffeffffffffdfffffdefffffffecffdfffffffeffdg26",
  "/ecfffffcg13/dcg12/eeffcfffffddffffffffefefffffddfeffcffeffffaafeag22/dfdfffffffbfffff",
  "eg14/ddafff8g13/effffffbfd9dfffffffffdg11/d8ffag11/eeeg46/eg30/dfdffffffffddfffffffffe",
  "fdfdffffffbbffdfffdffffffbg42/dffffbdg17/dffbdbg14/bffbdfffffdfffffffbffdffaefcfffafeg",
  "20/bbg22/ag23/bbfdg14/bffffffaffffeag244/bfffffaefafffafafeg18/bbffbffeg13/eeffffbg14/",
  "eg18/efbeffffbbg13/afcfffaff8f9ffe8g11/dfdg14/dfffffc8fffffcffaffffbg33/bffbffffdfff9f",
  "feffbffffdffbfffeg40/c9ffffddfffffbfag12/effffdg14/ebg14/efffffaefffaaefbfbg24/bbfbg11",
  "/bffffffffaffffag48/eag11/ecbfdfaefeag11/dg34/eag17/dg13/ecbffffffdffaffccffffff"]

/-- Packed bitset 29 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask29 : Nat := sunMask% [
  "fffdbffffaeffffaeag21/bg16/eceg19/effffcfffbfbfffffffffbbg20/efffefffcfffefeg62/eeffff",
  "fffdg25/efefffffbdffbffc9g17/dfffffffffbfbg16/cdg21/effeebbd9dbfffffffeg11/affcffbfbff",
  "fffdfffffdg29/bg42/dg17/dg11/dg129/efafffefeffefdccg38/efeg38/eefeg13/effffffaffbfeffd",
  "effff9g36/bffffdeg25/bbfbg21/ef9bfeefbfffedfedg44/dg28/effeeg14/dfeg23/dfffcfffffff8bg",
  "38/dfcg29/9bg36/bfcffffffffeg18/bffffbg36/eefffeffdffbg23/effffffffddfcg51/dg39/ecdfff",
  "ffffdfffffffeg245/affafbffbeffeffeg35/bg31/bbfbbbg25/bffffeaefffaff9cg16/dffffffffbbff",
  "bg43/bffbfffffffffeg11/eff8ffffbg10/dbdg28/bg16/dfddg22/ddffff9dfffffffeffcffffffffeff",
  "ccfeg124/efcfceg76/dfffdg10/eg14/defffffffecffdfffffffeffdg33/eg27/eeffcfffffddg10/eff",
  "ffffdfeffcg34/dfdfffffffbg20/ddg25/bfd9dfffffffffdg12/9ffbg93/dg23/dfffffffbffdfffdfff",
  "fffbg42/dg23/dfffdg15/bffbg20/effcg77/dg21/effffeeg250/affafffafafeg18/bbffbg16/eeg19/",
  "eg20/beffffbbg19/affafffff8g11/dg22/effffffdg41/bg11/9ffeffbfffffffbfffeg40/eg27/eg19/",
  "ebg20/effffaag29/bg77/eg13/cffffaffeag11/dg53/dg13/ecbfffffffffafffcffffff"]

/-- Packed bitset 30 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask30 : Nat := sunMask% [
  "ffffbffffaeffffaaag18/bffbg17/effeffbaag12/effffebffbfbg31/efffefffefffefeg62/eeg33/ee",
  "efffffbfffbffebg27/bfbg16/effffffbeg19/bbfbfbg25/bfbg41/bg208/effffefffeg26/eg11/effff",
  "ffffag48/eefffffaffbg10/bg42/efaffbg20/bbfbg21/afbffeefbfffeffeg74/efffeg40/efffefffff",
  "ffabg40/eg29/bbg47/eg18/bffffbg36/eefffeg29/eg11/eg37/eg12/effffffffeg49/eg250/bffbeff",
  "effeeg25/effffffffbg31/bbfbbbg25/bffffeaffffeffbeg25/bbffbg15/efefefffeg19/bbfbg21/eff",
  "affffbg66/eeg43/effeeeg125/efffeeg54/efffeeg47/efffffffeeg10/eg29/eeg20/eg12/eeffeg74/",
  "bg26/bg20/bffbg23/bffbg12/eg47/eg52/eg11/bg13/bg47/bg38/bffbg123/effffeeg250/affffffag",
  "22/bbg20/eg19/eg41/efffffaffafffffag49/bg45/bffeffbfffffffbg59/eg54/eefffaaffbg26/bbfb",
  "g20/affffeg48/eg13/effffaffeag46/eag43/afffeffffff"]

/-- Packed bitset 31 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask31 : Nat := sunMask% [
  "fff9bbffffffeffaebg21/bbg11/bbefecedeffbabffebfbffffffeffefdefeafbg10/bffffdfdg13/effd",
  "fffffffeefceg34/ccfffffdffeffeffffcefffffffeefecffefccfffffffeeg10/efffcfffffdfbbcffbg",
  "19/ecdddffffffbbdbg16/cdfdfefbebg13/edfcfbaebebg18/baf9cffbfbffffd99g21/dddg10/b9fffff",
  "ffffdg15/bffbbfffffffffdfdffffbbfffffffffdf9fffff9fbfffffffdbg243/afbabffffffabf9fdg20",
  "/dbffffcffffffd9beecdcdffffffbfc9a9g12/bacbfffffffffeff8fbfdfd9fff99deacbaffadcag20/ef",
  "dfdffffffffdffffedffdffdcaffefefffffffffafcfdfffffffefeeg15/dfaffffdbffffffffadeafffdf",
  "9bffffffefffabffffffefefdfffffffffdfffffcfffffcf8fefdfcdffffbbffffedffffffefffefefcf89",
  "ffffffefefafffdf99ffffffefffag13/effffdg20/dfdg11/cfffdfddfffffffeefefffffffeedfefeece",
  "cfffffffefefefffdfffeeffcdfffeefffefdg20/eedg15/effffffefeffffdeffeffeffffdg12/cg14/ee",
  "ffffffddffffffffeg245/afbaffffffffeffeg26/effffffffbbffffffafffabg18/aafbabffffffaeffa",
  "fbfffbbffffffebfbbfaaebfbg21/ddffffffffbffdbg15/ddfaafbebbafbebg12/afe9ebffffffaeefdff",
  "fffffaeffcffafbcffadf8g20/ecfdffffffffbfb9fffdg11/dfdffaffag14/efecfffce8ffffffffeff8f",
  "fffffffaff8ffacf8g14/affeg23/bffeefffffeefbfffefffaffabfafabg14/aefbffffffffeefaffffff",
  "ffbfbffffeabfefcg21/eeg29/efeffeefffffeccfdg12/eedffdfffffffeffffffddfdeefdffffdfffeag",
  "10/eaff8bffffffeeg11/bffbbg19/affbbffffbbffffffeeffcfeaff9bffffffeeffafffff9bfffffffaf",
  "f8fbffbbfffffffbbfbg11/dddffffffbbfbg21/bffbfbffbfdg12/bbf99g19/bffbbffbff9fffdg13/ddf",
  "fffffffdfddg14/dffdffdg17/dg19/ddffffffffdfdfffffdfffffddffdfdfaaf88g10/88ffffffffeg25",
  "/eafeedfcfaafbbfbff8afffffffeefedfbad8ag13/bfffdfeefdcfffffffffddg11/dffffffffeeeg17/c",
  "fffffccffffffffeefffffecdffffffffeefeffefcg21/eefdg248/bfd9bbffffffaafafffffffffefdddf",
  "fffffbbdb9bfffffdffcc8beececdeffbbbfacaf9ffffffefdedg13/eeffafffd999ffffffffce8ffbdffb",
  "ffffffaaf8f9ffffffeffdfdfffffffbdffbfecffdffddfbffddfdfbfffbfaebfbg12/aac8f9g12/bffff9",
  "ebf9fffbfaffffffbbffffffaffabbg18/bffbbfffffffffeeabg10/efffefabffffffeffeg14/afefbg15",
  "/efafeefeg11/dffffffffeefdfdg17/dfffcfffefdfdeefffffffdfdg15/cfdg24/eeg16/baffebffffff",
  "efcffdg10/dffecffdffffffeeffffeaffebg17/dg12/eecfffffdddfbafffdeadfef"]

/-- Packed bitset 32 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask32 : Nat := sunMask% [
  "fffdg11/aeg23/bg19/effbag13/effffdeffag12/bffffffdg13/eg13/cg35/cfffffffffeg16/eefffff",
  "efcfffffffffeg10/eg133/dddg34/bg10/dg31/dg15/dfdg15/dbg243/eg82/bag21/9g15/ceg45/dcg27",
  "/effeg15/dfeg14/edeg18/abg10/dg35/bbg16/efffff8bg17/dg29/dg34/cg25/eeffefeefecg19/eeff",
  "cdfffeffffeg47/efeffffffffeffeg17/cg14/eeg262/effeg11/eg47/eg20/effeg31/eeg25/dfffffff",
  "ffbg22/abffeg19/affbffffffffbfffdfffffffeeffcffafbffffdfdg23/dffffffffbffbg20/affag17/",
  "cffffe8ffffffffeff8ffffffffeffeffacg53/eeg48/affffffffbfbffffeaffefcg57/eeg22/eeg11/eg",
  "10/eefdffffdffffeg59/eg17/effcfffffdg115/bfffbg22/bbfffffffffdg14/dg32/dg47/dg14/dffdf",
  "fffffddg10/9dg44/bfbg18/dfbbf9g24/dg489/dg12/8g11/dg22/ddg32/affcg23/9fffffag52/eg27/e",
  "g17/bfeg17/efffeffeg23/dfdg21/cffffffffeg53/eg21/eg44/affebg43/ag10/"]

/-- Packed bitset 33 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask33 : Nat := sunMask% [
  "fffdbg10/aebg21/bbg11/bffffcefeffbabg12/effffdeffafbg17/dg13/eg11/efcg35/cg26/eefffffe",
  "fcg33/bcffbg19/efdfffffffffbfbg16/cdfdfffbebg13/effcfbaebebg19/affcffbfbfffffdg35/bg42",
  "/dg17/dg260/affag10/9g35/dbffffdeg25/bafbg14/bffffffff9bfeefbffffdfeg45/dg28/effeg15/d",
  "feg21/dfdg11/abg38/dfcdffffbbg18/efcf8bg16/b9ffffffeg22/dg38/dffdg18/eefffffeceg25/dff",
  "feffffeg47/effffffdffffffeg17/cg14/eeg16/eg245/affaffffffffeffeg35/bfffffffafffabg18/a",
  "afbabg24/ebffffeaeg24/dfffffffffbg22/abffeg19/afebffffffffbeefdffffffffeffcffafbfffbdf",
  "9g20/eg11/bfbbg15/dfdffbffag17/dfffff9ffffffffeff8ffffffffeffcffag124/efcg54/effeg23/e",
  "edg10/effffffdffffeg11/eg11/effdg61/eeffcfeeffdg11/eg23/bg22/dfdfffffffbfbg21/bffbg20/",
  "bfd9g22/bbffbg21/dg11/dg68/dg14/dfffffffbffdg10/bdg44/bfbg18/dfffdg15/bg382/bfffffffaf",
  "afffffffffeg10/bbfffbg15/eeffffbfbg12/eg18/effeffffbfbfffffffffeg15/afag45/bg22/aaeag1",
  "4/bffffffffbfffbfafffffffbg44/eeg26/eg17/bfeg21/eg59/eg53/eg18/bffebg11/dg31/bffebg17/",
  "dg13/ecfffffdffffafffdffffff"]

/-- Packed bitset 34 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask34 : Nat := sunMask% [
  "fffbffffffffeffbfbg21/bg13/bffffffeffffbg12/effeg89/eeffffffffeffeffffeeffffffffefeeg2",
  "9/eg166/bg26/bffbg291/affafffffffeg53/bfffag29/bg11/bffag136/effffbffffffffeg25/eg11/b",
  "bffffeg29/bg13/eg17/eg39/eg14/effefffffffeeffeg34/eg54/effffffffeffeg17/eg32/eg245/afb",
  "ag48/bffffffafffag31/bfffbg13/ebfbffeaebg33/bg22/aafbefbafbg38/eeffeffafbfffaffag20/ee",
  "g10/bffbg20/affag14/effeg17/bffffffffaffaffaeg123/efeg22/eg34/eefffffefeg38/eeg11/ag14",
  "/bbg22/bbg19/bfffbffffbbfffffffeffeg23/bg16/bg11/bg20/bg29/bffbg41/bfffbg124/eafbeg10/",
  "bg35/effffffffeeffffbffbeffffffffefeg26/eeffeg499/effbg51/eg43/bfffffag268/eg33/eaffeb",
  "g43/affffebffff"]

/-- Packed bitset 35 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask35 : Nat := sunMask% [
  "fff9g11/bfbg21/bg20/effbg14/effefdeffafbg15/dfdg73/efffffffcffffffffeefffffefcg33/bg35",
  "/bfbg23/bg18/dfbbfbfbg25/bfbg28/dfdg10/b9fffffffffdg31/dffffbg18/9g254/affaffffffffbff",
  "fdg52/eg13/bag21/dffffbdfafffffeffeg20/eg17/edffdffdfeg14/efffdg34/bfffffffffdfbfffff9",
  "g11/abffffffefefdg15/cfffffcfeg11/bfffffedffffffefffefefcf8bg17/dffffffefffeg18/dg22/d",
  "g11/eg14/effefffffffeeffeffececg19/efffcdfffeefffffdg38/effffffffeffffffffeffeffffdg12",
  "/cg22/ddffffffffeg245/afbaffffffffeffeg26/efffffffffbffffffefffeg19/aafbabg24/ebfbbfea",
  "eg25/dffffffffbffdbg18/aafbeffeffeg13/aff9fbg18/aeffcffafbcffaff8g20/ecfdffffffffbffbf",
  "ffdg16/affag17/dfffee8g20/aff8ffacf8g121/efeg57/eeg22/eedg20/deeffffffdffffag11/eg11/e",
  "g11/bffbbg19/bffbg14/effcffaffbbg16/9bfffffffbffbffffbg33/bg23/bfffffffffdg12/bbf9dg19",
  "/bffbfffbffdg18/dffffffffdg23/dg62/dffdfffeafb8g10/b8ffffffffeg35/afbbfffffefffffffeef",
  "edffedeeg91/eefffffffdffffffffeffeffeg23/eeg253/9fffffffffbfbg12/dfffffffbbfffbfffffdf",
  "fdffbfffffffffbffffdffdg10/dg33/dg16/efbffffffffeg16/bg11/bg30/afeafbg17/bfffbfffffag2",
  "55/effefffffffffeg13/dffecffdg13/affeg18/dg21/ddffafffdfadfef"]

/-- Packed bitset 36 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask36 : Nat := sunMask% [
  "fffd9g10/8c9g18/bffbbg11/9feffccfeffaabg12/effefdbffbfbg15/dddg13/eg11/eg43/dg11/cffff",
  "ffffeefefffffdffeeg22/eefefffbcffbg31/bfbfffffffffbffffffcdfffffbcbfeddeffffffffeffcfb",
  "bd9dbg25/bfbfffffdbg34/b9g41/dffff9g18/9fffff9g140/efdcdffffffefeffdg13/eefffffdf9defe",
  "fefafff8g17/ddffffffaeg22/eeffcffaffag10/9fdg25/efffdfbfffdeefdedaffbbdfffdedg12/bbfbf",
  "fbbg15/dfaf9bdeafbfffeffaffffffffeffaffffffffefffdg13/edffdffdffffeg23/effedg22/bfffff",
  "fdffffbfffdf99g10/abffffffefeg29/dfcdffff99eg19/df9bg16/9dffff9defffeg14/efff9g18/bfff",
  "fbg11/9ffdffdfffffffedffdffffffeeffffffdbffaefbg14/bffbfdfefaffffcddg21/cg16/eg12/edef",
  "ffffcfffddfffffffffeffcffffffffeg12/dddffffdfffeg245/affabfffffffeffeg26/efffffbffbbee",
  "ffffefffeg19/bbfbbbg24/ebfbffeag34/bbffdbg12/eeefefabfbcbeeffeg11/dfbbfbfbaag16/beffcf",
  "fafbcffeffeg11/effffffffecg16/ecffdffffddffdfddffffedg15/eddffffdg20/effcdfeffcg121/ef",
  "dfcbg18/eeeg28/efeefaffae9g18/bfdfffbg11/bfdbdfbeffdffffbdffecffdfffffffeffcfffffffeed",
  "ffdg14/cfffffcffdg16/efffffffeeffcg21/dfddffffdg44/bfbg18/ddfbfb9ffffffdg13/bf9dg13/bf",
  "fd9dbfff9ffbff9g17/dffffffffecg23/cffdefefffffffffeg39/dffeffddefffffeafe8g10/a8ffffff",
  "ffedg16/efffffbffbffedfcffbfa9feffeefffffffeefecfffdffffafbffffffffbffbg14/eeg67/dffff",
  "ffffeefefffffdg21/effffeffeg126/bbg10/efffffffffcg13/dfffffffffefffffccfdfffffffffcfdf",
  "ffffffffecdffdd9g15/ddddfffdfdffffafffdffdfffffffafafffffffffefffdffffffbbfffffffffdff",
  "ffffeedeedebfaffeedefdffffffeffefffffffffag25/eefeg12/afaffffffffeg12/bfffbfeg17/bfefb",
  "g24/aafbg14/bbfbffeffaffefcf9bg10/bbg18/bffbbfffffffffcfdbfffffffffeffffdfffffffffeffe",
  "ffffffffeg27/cffafffbg20/efffffffffbbfbg20/bbfffbg42/bffffffag17/afbebfffffffecffdg10/",
  "dffeeg16/bffebg17/dfffffffafbg10/dddffafffdfaffdf"]

/-- Packed bitset 37 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask37 : Nat := sunMask% [
  "fffdg11/aebg21/bg17/cefeffbebg12/effefdfffbfbg17/dg13/eg11/eg64/eefffffffdg33/bdffbg31",
  "/bfbg16/cdfffffbebg13/effcfbbfbfbg25/bfbfffffdbg34/bbg41/dg23/9fffff9g248/affag10/9g27",
  "/eg13/defbffbg20/bbfbg21/efbffeefbfffeffeg24/dg14/dfffffdg28/effeg41/99g10/abg38/dfcdf",
  "fffbbg20/df9bg16/9dffffffeg22/dg18/bffffbg14/dffdg18/eeffffffdbg25/dfffaffffcdg39/eg13",
  "/dffffffeg17/cg21/dg10/eg245/affaffffffffeffeg26/effffffffbg31/bbfbbbg25/bffffeag34/bb",
  "g18/efefabfbeg19/bbfbg21/effcffafbg46/dg11/dfddffffeg16/eddffffdg20/effcdfeg124/efdfcg",
  "53/efefffeg21/dg17/dfdffeffdffffffffecg10/effdg27/cg33/eeffcg21/dfddg49/bg20/ddfbffbg2",
  "0/bfddg23/9ffbg117/dfffffffbffdg10/bdg41/dffbfbg18/dfffdg15/bffbg92/eefefffffdg21/eg25",
  "2/dffdfffffffag15/dffffffbbg20/edfbg16/eg54/afag45/bfffbg45/bffeffafffffffbg44/eg27/ef",
  "feg39/efffbg30/bbfbg20/bbfffbg49/ag17/affebg11/dg13/eeg16/bffebg17/dg20/dfdffafffdffff",
  "ff"]

/-- Packed bitset 38 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask38 : Nat := sunMask% [
  "g15/aeg22/bg17/eefeffbeg13/effeffbffbg33/eg11/eg64/eg35/eefffffbg35/bfbg16/effffffbeg1",
  "9/bbfbfbg25/bfbg41/bg66/bfffffbg140/effeg27/eg11/efeg55/eefffffaffag10/bg42/efaffbbg19",
  "/bbfbg23/bffeefbfffeffeg77/eg41/bg11/abg40/eg29/bbg16/bfffffffeg18/efffbg60/effffffffb",
  "g20/bg54/eg12/efffffffeg17/eg32/eg245/affaffffffffeffeg26/effffffffbbg30/bbfbbbg30/eag",
  "34/bbg18/efefefffeg19/bbfbg21/effeffafbg66/eg16/eg27/effeg127/efffebg54/affbeg37/bffff",
  "fbefffffffbfffeeg10/eg30/efffffeg27/efffeg74/bg26/bg20/bg16/bfffffbfffbffbg60/eg52/eg1",
  "0/ebfeag10/aag35/bfffffeffffbbg13/effeeg19/bffbg128/eg258/ag22/bbg20/eg19/eg41/eg12/ef",
  "ag92/bffbffeffbfffffffbg115/afffbg30/bbfbg20/bg47/bg24/affebg25/eeg19/eg44/ag10/"]

/-- Packed bitset 39 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask39 : Nat := sunMask% [
  "g15/bg23/bg20/effbg14/effefffffbg17/dg27/eg55/cffffffffeffffffffdg33/bdg34/bg25/bdg19/",
  "bbfbfbg27/bg41/bdg41/dffff9g18/9fffff9g142/dcfffffffffeg17/efffffdfffffffffefff8g17/dg",
  "31/efffcffaffag10/bg27/eg16/bffbbffffdeg13/bbfbg21/effffeefbg27/eg17/edfffffdg31/eg23/",
  "bg11/bfffdf9g11/ebffffffefeg37/9feg19/df9bg16/9fffff9feg18/eg39/bg13/edfffffffffefffff",
  "ffdbg20/bffffffefeffffcfdg59/efffddg34/dddg254/affaffffffffeffeg26/efffffffffbffffffef",
  "ffeg19/bbfbbbg24/effbffeag34/bbffdbg18/abfbcfeeffeg13/bffbfbg18/beffcffeffcffeffeg20/e",
  "cg16/ecg19/eg17/dfffffdg20/effcffeffcg121/efdfcg55/affbeg19/bfdg15/bfdbdfbeffdffffbdff",
  "eg11/effeffffffffeg56/cg23/dg50/bg23/bffdg20/bf9dg13/bfffffbfffdfffffdg27/dg23/dg69/ea",
  "ff8g10/bcffffffffedg34/bfb9fefffefffffffeffecg19/bg86/dffffffffeffeg27/eg252/dg10/ag11",
  "/eg10/bbg22/ebffffeedfffffffffeg54/efbffffffffeg16/bg69/bffeffag123/eg24/efffffffffbbf",
  "bg21/bg53/eg17/afbebg25/eeg16/bffeg39/dfdffafffffeffff"]

/-- Packed bitset 40 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask40 : Nat := sunMask% [
  "g15/bg23/bg23/ag17/efffffbg45/eg67/eg39/bg35/bg25/bg21/bfbfbg27/bg108/bfffffbg143/efff",
  "ffffffeg17/efffffffbg65/effaffag10/bg27/efffffbg13/bbg22/bg21/bfffffefbg15/effefffffff",
  "feg17/eg38/eg41/bg21/eg61/bbg16/bfffffbg20/efffbg69/bg23/bfffeg68/eg296/affaffffffffef",
  "feg26/efffffbfffbg31/bfbbbg27/bfffag35/bg23/bfbeg20/bfbg21/effeffeffeffeg14/eg26/eeg19",
  "/eg16/eg27/effefffffeg125/eg58/aeg40/bfffefffffffbfffeeg10/effeffffffffeg18/eg37/eg74/",
  "bfbg21/bfbg21/bfbg153/afeag10/bfffffffffeg23/bg11/bfabg17/eg22/bg95/eg27/eg146/eg52/eg",
  "11/eefffffbg29/ag26/eg11/bg23/bg71/efbg25/bfeg73/bg123/bg24/eg10/bfbg21/bg71/afbebg25/",
  "eeg16/bffeg44/afffffeffff"]

/-- Packed bitset 41 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask41 : Nat := sunMask% [
  "g126/76f76edf4754dcefcedecdfc54454fffffff5445465ff764fffffffcefcffccdccfffffff445f4g19",
  "/4f7465f4574ffffff300c05100f098f0ff10020f78a8c89a222370880051111f15ff2f1ffffff302309b8",
  "8fc9ffffff900051g19/6f44744003fffffff50f84410f06a9ff05010f04676f66610ff4418f04010f0405",
  "ff2f0ffffff74f745dcfcfcfffffffcfcdcg19/4f44650f4f0fffffff0092ff0000fff085ff0212ff2000f",
  "f8888ff8080ff0200ffff37ffffffff8230ff9999ffffffff0804g20/4f44ff400g128/101fa4015fecaf7",
  "ff6807f86021f84047fa4fc1f84899f8c5ffff5g12/98df8fffffff101fc4g19/4ffc6421fbg133/600018",
  "efa272f9f99f4220314000f4482011444c554ff270ffffff6f2718d9989ag31/5fd57500031ffffff766e6",
  "e46cc4cdf555d44744f4f444e44444e6e666e54444c4ff66cg15/eeeffffff7f666eg19/4ff5ff4c4fcfff",
  "fff90fd8540f3988ff1d046f5c68ef9f800f185ffffff00f1804ff3e4ffffff20f78f98f988ffffff1ff1c",
  "0g24/4ff1b4ffffff32fa6f02f05fbff95f02f24f8af8cf02f84f8afcdf22f04fcffaefffffff22f34f9af",
  "8cfffffff12f04g22/44ff3f17fffffff11f91f08f0888ff150f2f22f02f00888f88cffffff08f1144ffa6",
  "0ffffff62f322bafaaaffffff10f040g19/4ff464ff0b0ffffff101884201f88af10d00830870230808898",
  "8c08108022f6a24ff2f0ffffff6833a0989888ffffff101fc0g24/c054f0ffffff100a0f00f02f8f00df0c",
  "2cfff200ff4c000ff9111f0204ff4ffaffffffff612b0fb8889fffffff10884g20/4f46f400f3fffffff12",
  "88440288488f88f817b9578e88c8ffffff0a98c00f8c446ffe60g12/9acfc8ffffff528850g19/6fc46g18",
  "/4f444c8f0f500f200f0f00000f000fcf44650f0041cff268ffffff2f23229f8a88ffffff9f98c9g21/cce",
  "4f023fffffff510a0440021ccf425040f206cf9f8851133d6a3223c2f281cff260ffffff682f12d8ca88ff",
  "ffff700f40g24/444674fffffff0d816f8d88aff7252f27046f25482f05806f850f2f05003fffa62ffffff",
  "f07302fff88afffffff05042g19/4f446f05032ffffff33ea6f0180498f88d145e4470b90cf05884d4dc44",
  "5018041cffae9ffffff21a341bfaaebffffff1180d1g19/7ff67f38071ffffff300ff4210f08af0f50242f",
  "0e220f10200f05ffffff200f006ffff0ffffff64ffc4b88f8fffffff32ff62g19/4ff4660ff70ffffff500",
  "f044f48f8ff0050f02006ca8f88400804cc4444f180004ff2f0fffffff46744d8c988ffffff504040g19/c",
  "f5464444f4ffffff1808f40800fd9f11f5ff20feaa22f60820f40800f4880ff4cffafdffffff6cf7f4f888",
  "fcffffff5cf0f6g19/cf4fe4802fffffffff31f15f13f19ff1fd1f33f37fffffff99ffffd1f11f11f11fff",
  "f79fffffff13f15fbffbfffffffff1ff1g19/7ff57f11f31ffffffff2a66ff001fff88d8ff2826ff0004ff",
  "0804ff6080ff8001fff260ffffffff6744ffc888ffffffff0040g21/446ff00b0g246/3f19150f0f6d8f00",
  "720f200f8f00200f04f48f00200f00104ff260ffffff6fe7449f8888ffffff1f804g22/4464f0831g126/5",
  "46e46000018bf22765464463222220000042a2f2660f0105ff3f9ffffff202300988ac8ffffff51f159g19",
  "/cfcfe400430ffffff"]

/-- Packed bitset 42 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask42 : Nat := sunMask% [
  "g126/76f76edf4754dcefcedecdfc54454fffffff5445465ff764fffffffcefcfdccdccfffffff445f4g19",
  "/4f7465f4574ffffff100805100f098f0ff10020f78a88892222370800011111f15ff2f1ffffff30230198",
  "8f89ffffff100051g19/6f44740003fffffff10f84410f06a9ff05010f04676f66610ff4418f04010f0405",
  "ff2f0ffffff74f745dcfcfcfffffffcfcdcg19/4f44650f0f0fffffff0092ff0000fff005ff0212ff2000f",
  "f8888ff8000ff0200ffff37ffffffff0230ff9999ffffffff0004g20/4f44ff0003g127/101fa4011facaf",
  "3ff6003f86021f84003fa4f81f84899f8c5ffff5g12/989f8fffffff101fc4g19/4ffc6421fbg133/40001",
  "8ef2272d9f99f4220314000f44820114444554ff270ffffff6f2310d9989ag31/5f557500031ffffff766e",
  "6e44444cdf555d44744f4f444e44444e6e666e54444c4ff66cg15/eeeffffff7f666eg19/4ff5ff444fcff",
  "ffff10f98500f3988ff1d046f5c68af9f800f185ffffff00f1804ff3e0ffffff20f38f98f988ffffff1ff1",
  "c0g24/4ff1b0ffffff32fa6f02f05f9ff15f02f24f8af8cf02f04f8af8df02f04fcffaefffffff22f34f9a",
  "f8cfffffff12f04g22/44ff3f17fffffff11f91f00f0088ff150f2f22f02f00088f88cffffff00f1104ff2",
  "60ffffff22f322bafaaaffffff10f040g19/4ff464ff030ffffff101884001f888f10d0003087023080889",
  "88c08108022f2a24ff2f0ffffff2033a0989888ffffff101fc0g24/4010b0ffffff100a0f00f02f8f005f0",
  "020fff200ff00000ff9111f0200ff4ff2ffffffff21230f98889fffffff10004g20/4f46f400f3fffffff1",
  "288440288488f88f813b9578a88c8ffffff0a98400f88404ffa60g12/9a8fc8ffffff128850g19/6fc46g1",
  "8/4f444c8f0f500f200f0f00000f000f4f44650f00014ff260ffffff2f23229f8a88ffffff9f98c9g21/cc",
  "e4f023fffffff510a04400218cf025040f206cf9f885113356a322342f2014ff260ffffff602f12d88a88f",
  "fffff500f40g24/444674fffffff05816f8d88aff7252f27006f25002f05006f850f2f05003fff262fffff",
  "ff07302fff88afffffff05042g19/4f446f05032ffffff33aa6f0180498f805145e44703904f0180454dc4",
  "45018041cffae9ffffff21a341bfaaebffffff118051g19/7ff67f38071ffffff300ff4210f08af0f50202",
  "f06220f10200f05ffffff200f006ffff0ffffff64ff44b88f8fffffff32ff62g19/4ff4660ff30ffffff50",
  "0f044f00f8ff0050f02006ca8f884000044c4444f100004ff2f0fffffff46744d88988ffffff500040g19/",
  "4f5464444f4ffffff1808f40800fd9f11f5ff20f62a22f60820f40800f4080ff4cffafdffffff6cf7f4f88",
  "8fcffffff18f0f6g19/cf4f64802fffffffff11f15f13f19ff1f51f33f37fffffff99ffff91f11f11f11ff",
  "ff71fffffff13f11fbffbfffffffff1ff1g19/7ff57f11f31ffffffff2a26ff001fff88d8ff2026ff0000f",
  "f0004ff2000ff0001fff260ffffffff6744ff8888ffffffff0040g21/446ff0030g246/1f19150f0f298f0",
  "0720f200f0f00200f00f40f00200f00104ff260ffffff6f67449f8888ffffff1f004g22/4464f0031g126/",
  "546e46000018bf22725464463222220000042a2f2200f0105ff371ffffff202300988a88ffffff11f151g1",
  "9/cfcfe400030ffffff"]

/-- Packed bitset 43 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask43 : Nat := sunMask% [
  "g138/dfffdfdffffdfffddg18/dfffffffdffdg43/dffdfdg127/efffffeg10/bcfddfffffffdfffffbcfd",
  "ffffffffdg12/cffffddfdg38/defdg248/b9bg15/adg10/effffffdbffdg24/bbg40/efbg138/cd9fffff",
  "ffbfd9g10/cfffafff9g11/dg10/d9fbfcfbg37/bffbbfffffffeeeg14/ccfcdg10/efffeeeffffffffcg7",
  "1/9cffdfdcffddg12/9ffff9dfff9g13/effffdg10/dfbfffbbg41/dfffffffefeffdafcffffffff8fffdf",
  "9bffffeffeffbbfcffffffffcg15/df9bfcg39/bfdffffffff9ffddfdffc9g13/bfffbfcffc9g13/dg20/e",
  "g50/dcfffffcfffdfffffffdffdg14/eg10/dffffdg12/ddfdfdg37/eg10/98afffd8fdffffffff8cadfff",
  "bbfffeffffff9bdffffffffdg13/afffb9adg38/caag10/bffdg16/ddg14/bg100/cfefbf9fbfb9cfffbfd",
  "ffffdffffffcg13/efff9faff9g36/cfafbfffffffdg17/dffeffdffffbdfffffffbefbffffffcg13/ag45",
  "/dg12/cfddg24/bffff9ffcfdg21/efffbfffdfbg40/bfffffffbbffffddfdffffffffddffff9bbfffdg17",
  "/dg17/bfbg40/bfdffffffffbabffffbff9fffffffaebfffffffffeg17/effffdg12/bfbg39/eafff9g12/",
  "dffcf9ffffffffaf9fffffffdfffdfdfecfdffffffdffffdffffffffefdddfedfdg36/dfecg251/eg16/ae",
  "bfffbf9g10/cg22/efddffeebbg39/ebbg486/ddefdfddffdfffffffdfefdfbfbfffefffdfbg11/dg12/da",
  "fdf9fag39/efafffffffff"]

/-- Packed bitset 44 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask44 : Nat := sunMask% [
  "g361/eg16/bdfdffffffffdfffffbcg28/ddg40/defdg249/9g16/adg10/effffffdbg27/bbg42/bg370/c",
  "fffffdfffdg17/9g36/bffffbg41/dfffffffeffffdffdffffffffcfffdffbffffeffffffbfeg24/dffffc",
  "g39/bfdg18/9g17/bfcfffbg86/efffffdfffdg25/eg29/dfdg51/8afffddg10/cdadfffbbg10/9g28/b9a",
  "dg38/ceg11/bg19/ddg14/bg100/efffffffffbfefffbg31/bfbffbg36/efbfbg25/dg11/dfffffffbffbg",
  "66/dg12/cg27/bffffbffcg23/efffffffffbg40/bffffffffbffffddfdffffffffddfffffbbfffdg37/bg",
  "42/dg18/dfffffffafbfffffffffeg35/bfbg44/9g12/dffdf9ffffffffaf9fffffffdfffffdfeefdg22/d",
  "ddfeffdg38/eg269/aebfffbf9g10/eg25/dg46/bbg606/"]

/-- Packed bitset 45 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask45 : Nat := sunMask% [
  "g361/efffffeg11/dfdg14/bcfdffffffffdg60/eg251/9bg15/adg18/bffdg24/bbg181/cf9fffffffffd",
  "bg10/efffffff9g11/dg11/bfffcg52/eg15/cdfcg11/eg14/cg72/cffffdcfffdg17/dg18/eg21/bbg49/",
  "effffdefcffffffffcg20/dffffffffcg20/cg60/bg23/bg13/dg72/efffffcfffdfffffffdg17/eg10/df",
  "fffdg55/eg11/8afffdcfdffffffff8dadg15/9bdffffffffdg13/afffb9adg38/eabg10/bg19/dg15/bg1",
  "00/efeg45/bfbffbg36/efafbg25/dffeg99/cg32/bffcfdg21/efffbfffffbg40/bffffffffbffffddg10",
  "/dg29/dg72/abfffffffbfffffffafbg27/effffdg12/bfbg40/afffbg12/dffcg10/afbg13/dfedffffff",
  "ffdg13/efffdfedg40/eg269/afbg16/dg22/eg657/"]

/-- Packed bitset 46 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask46 : Nat := sunMask% [
  "g361/eg34/bcg28/ddg293/9g16/adg17/dg28/bbg42/bg370/cfffffcffddg12/9ffff9g36/bfffbbg49/",
  "efffffffcffffffffdfffdf9g11/bffeg26/9ffcg60/9g13/bfffbfffffbg86/efffffcfffdg25/eg83/cf",
  "ffffcg10/edefffffbg10/bg28/b9ag40/bbg10/bg19/ddg14/bg100/efefffbfffbfffffbg31/bfbffbg3",
  "8/bfbg25/dg19/bffbg79/cg27/bffffbffcg31/dfbg40/bffffffffbfffffdg10/ddffffdfbg41/bg53/b",
  "fffffffdg55/bfbg44/bg15/cf9ffffffffef9g15/eefdg26/effdg308/efbfffbf9g10/eg29/ebg649/"]

/-- Packed bitset 47 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask47 : Nat := sunMask% [
  "g367/eg29/cg23/effffdffdg290/b9bg15/ag22/dg24/bbg40/efbg138/cf9fffffffbffbg10/efffbfff",
  "dg25/bfcfbg37/bffbbg126/9dfffffdg16/dfffffffffbg31/bffffbg49/efffffefcffffffffefffffdg",
  "11/bg29/9ffcg50/9ffdfffffebg22/dbg86/cfffffcfffdg25/eg83/ceffff8g10/efeg16/bg28/bbag39",
  "/eaag10/bg35/bg100/efefffdfffffffffbfdffffdg24/9fag39/efafbg128/cfdg30/bffcg23/effffff",
  "fffbg40/bfffffffbbfffffdg16/dg84/bg10/bfbfffffffbg55/bfbg44/bg15/cg10/efbg13/dfeg27/df",
  "eg42/eg268/efbg45/eebg536/dg28/bg71/eg11/"]

/-- Packed bitset 48 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask48 : Nat := sunMask% [
  "g127/eg23/eg29/efffffeg11/eg23/eg137/afafffefeffbffbg15/afffffafbg11/afffffffffefffffe",
  "fefffffffffefeg21/efefffafeg249/affbfbbffffafffffag12/eg34/bbffbffffffffeg23/effffefff",
  "bg136/afbeffbfbffffbffffffffbfaffebefbg10/afbg11/bfbfabbg37/beabbfffffffeeefffefefffff",
  "fffeg12/efeffeeg42/eeg21/efffffeeeffffffffbeffbffefbfffffbffeg12/efbbg13/effbffffffffa",
  "effbfbefbbbg36/eg12/efefffefefffffbffeg12/efaffeeg10/effaffffffffeffbfffefafffffffffef",
  "eg23/efffffbffffffffbffbbfbffaffaffbg17/abg13/effaffffffffeffbbfbfffbg40/abfffffffbafb",
  "ffbafffbaffbfbffffbffffffffbfbbfeeg10/effffbffffffefffbg14/eg29/eg10/baefffbaffffaffff",
  "fafeg10/efffffbg10/eg13/efffbaeg11/eg22/effffeaeg10/beffffbfbg27/ag13/eg27/eg25/eg23/e",
  "ffafffffefefbg10/abfefefffffffffeffafbffffffafefbbbfeag35/effefeabfffffffffeefffffeffe",
  "fffffeg29/eg11/eeg47/eeg10/afabffafafbfffbfbg13/affbffafffbfffffffffafffffffffafbbbfff",
  "afbfffffffefeg21/efeg14/bbfbffbbffffbffbg35/bg14/bffbg39/bfbffffffffbbffffbfffffbg18/b",
  "g34/bg42/bg11/aefbffffafffffbffffefbffffffffafabfeeefffffffffeffafffffffffeeffffeebfff",
  "ffffffeeeg21/efffffefeg150/bg17/bg23/bfffffbg650/effffbaffffbg18/affffaag22/aaffffbbg3",
  "5/effffeag10/"]

/-- Packed bitset 49 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask49 : Nat := sunMask% [
  "g427/eg11/eg29/eg251/ag16/ag47/bbg11/eg28/eg140/efbg10/bg10/eg31/bfffeg51/eeffffffefff",
  "fffffeg14/eg47/eg27/eeg10/eg16/eg15/bg13/eg21/bbg49/efffffffeffffffffeg14/eg14/eg18/ef",
  "efffffffffefeg47/eg23/ebg77/bffffffffeg77/eg29/eg11/aeg15/afeg16/bg24/efffbaeg39/eag11",
  "/bg35/bg41/eg58/efeg12/eg14/eg16/bbfeeg38/efefbg16/eg51/eg48/eg10/eg32/bg26/efffbfffff",
  "bfffffffeg106/bg42/bg11/bg64/bg42/bg11/afffffffeg10/efbg39/efffffeg10/efeg27/eg152/bg7",
  "33/bg29/bg41/eg11/"]

/-- Packed bitset 50 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask50 : Nat := sunMask% [
  "g181/efffffeg11/eg163/bg35/bg11/ag17/eg11/eg279/ag10/afffffag47/bg12/eg28/eg143/effbfb",
  "ffffbg17/bg10/afbg15/eg41/bbbg24/eg102/eg13/bg35/bfffffffffeffbffffbbbg288/bafbfffffff",
  "fefffffffffbg25/effffbffffffefffbg55/baefffffffffafffffafeg16/bg24/efffbaeg39/eag11/be",
  "g34/bg13/eg27/eg52/afffffefefbg25/effafbffffffafefbfbfeag38/effbg10/eg57/eeg47/eg11/ag",
  "15/bg43/bfffffffffbfffffffeg40/bffbffffffffbffbg50/bffbg39/bfbg74/bg42/bg11/ag13/bffff",
  "efbg28/afffffffffeeffffffbfffffffffefeg27/eg152/bg41/bg656/eg10/bg47/aaffffbg42/ag10/"]

/-- Packed bitset 51 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask51 : Nat := sunMask% [
  "g363/bfffffeg351/bfffffbffffbfffffag47/bg41/eg140/efbfffffbffffbffffffffbfefffbg71/bfa",
  "bbg126/bg17/eg14/bbg13/eg15/bfbffffbg49/efffffefeffffffffeg18/eg10/eg62/bg17/ag24/bg13",
  "/eg15/bg55/bafbfffafffbfffffbffffbg14/eg26/bg44/eg11/efffffaffffbfffffefeg16/bg24/efff",
  "baeg39/eaeg10/bg35/bg94/bfffffefeg13/bg13/eg13/efbfbfeg39/efefbg16/eg99/eeg10/efbg13/b",
  "g16/bffeg33/bg48/bbg107/bfbffffffffbg11/bg18/bg34/bg42/bg19/ag10/efbg10/efffeeg23/efff",
  "feeg40/efeg860/bg23/bg29/bg41/eg11/"]

/-- Packed bitset 52 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask52 : Nat := sunMask% [
  "g363/bg47/ag29/eg279/affbfffffffeg18/eg34/bfffbg37/efffbg144/bffffbffffffffbfefffbg13/",
  "afbg13/bffbbg39/bbbg126/bfffbg13/eg15/bg13/effbg12/bg43/eg252/afbg13/bffffbffffffffbff",
  "bg13/effffbg10/bg14/eg40/bag10/efffffafeg10/efffffbg24/eg45/eag11/bg35/ag94/efffffefeg",
  "15/efefffffffffeffbfbffffffffefbfbg41/effbbg19/efffffeg90/eg11/efbbg12/bg13/effbffeg13",
  "/ag12/bffffffbfffffffeg40/bffbg105/bfbg39/bg34/bg42/bg14/bg15/efbffffffffaffbffeeg12/a",
  "g10/eg16/eeeg27/efeg884/bg29/bg41/eg11/"]

/-- Packed bitset 53 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask53 : Nat := sunMask% [
  "g364/effffeeefffdfbfffeeeffffff9dfffefcffebg11/eg12/deg292/b9ffeffbffeebfffffabffbffff",
  "fffedffeefdffecg24/bbg41/bbfbg367/99fdeffdfffefffdfbffffff8ff9fe99ffbg17/eeg12/9bg53/e",
  "ffeffff8ffbffdffeffbef8ff9efafffffaeg73/bffffffff99fbfff8f8af9ffdf9ffffff9ff9af99ffbeg",
  "16/eeg12/bbffbbg49/8f9fff8ffb8fffdf9fbfaag14/8ffeag11/eg13/affbg50/cfffff8ffffbfbfffef",
  "ffffffafffeffffffbg71/bbg10/bfdffffffff9fbff9ffffff8ff9e8ffffffabbffcg10/eeg78/9ffff9e",
  "fffff8fffb98fbfbfcfeffdg24/9fafb9g38/bfbg14/8fabefffffbfffaafffffffdfbfbffbbffbg10/eeg",
  "67/cf9fffcf8abfffffbfffffffffdfbfdffaffcg14/eg18/bg39/bbfffffffbbfffff9ffffdffdfffffff",
  "f9fb9ff9dbg35/bg40/bbbffffffffbg11/bfbff9ffffffafaff8a9bfeg18/eg12/baag40/bfffbg15/8f8",
  "ffbdfbffffbecfaff8cfffffcfeffcg11/eg12/dfeffdg49/dfdfff9f9ff9fbfffffffffbffbffddg77/bb",
  "bg131/bfffff8bfffbdffffffafffa9adffbfafffffedg10/eg15/efbg40/bg495/dffffbg11/bg11/ag83",
  "/"]

/-- Packed bitset 54 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask54 : Nat := sunMask% [
  "g390/9dfffffcg28/dg293/b9fffffffffeffffffag11/effffefdfffeg24/bbg42/bg369/99fffffdfffe",
  "g12/cffffe99g21/eg12/bbg53/efffffffcg14/cfffffafffffaeg82/99fffff8g22/99fffeg17/eg67/8",
  "fffff8fffcfffffffbffbg14/afffeg11/eg13/bffbg50/cfffff8g10/efffffffefffeffffffbg71/bbg1",
  "0/bfdg25/efffffffbfffeg11/eg84/efffffcfffff8fbfffdffffdg24/9ffff9g59/eg18/dfbfffffbffb",
  "g11/eg67/eg29/dg39/bg40/bfffffffbbfffffdg16/dfffffbfbg76/bbfffffffffbg23/effffeeg22/eg",
  "59/bg15/cf8g10/beffeffdffffffffeffcg11/eg17/dg297/cbg11/bfffeg14/dg28/bg565/ag83/"]

/-- Packed bitset 55 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask55 : Nat := sunMask% [
  "g369/efefffffbg17/efffffbg11/eg306/bbfffffffffebg22/efffffeg24/bbg412/bg10/eg12/effffe",
  "ffffbg18/eg12/bg54/efffffffeg14/eg11/ag92/ebg23/beg17/eg67/afffffafffafffffbg23/ag11/e",
  "g67/efffffaffffbg13/eg82/bbg10/bg130/bg11/efffffffffbfeg29/bfag41/bfbg14/efffeg41/eg67",
  "/efffffeffbbfffffbg16/bg36/bg40/bfffffffbbfffffbg60/bg40/bbfffffffffbg11/bffffbffffffe",
  "g28/eg12/bfbg44/bg15/eg16/eg41/eg300/ebg59/bg541/bg23/ag83/"]

/-- Packed bitset 56 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask56 : Nat := sunMask% [
  "g364/eg10/dfbg12/9dfffefffffbg11/eg12/dg293/b9ffefffffffbg22/effffeeg25/bg41/bbg369/99",
  "ffeffdfffffffffbffffffcfffff99g20/eg13/dbg53/effeffffcfffffdffffffffcfffefafffffbg83/9",
  "9fffffffcff9ffdf9g12/99fffeg17/eg13/bg53/8fdfff8fff9fffdg25/bg25/bg53/cfffff8g18/efffe",
  "g78/bbg10/bfdg20/cfffeeffffffbffffeg10/eeg78/dg11/cfffff8fbfffdg29/dg60/8fffefffffbg12",
  "/dfbfffffbffbg10/eeg67/efffffcfcfbfffffbg13/dg20/eg18/bg40/bfffffffbbfffff9g16/dfffffb",
  "fbg87/bg16/9ffffffefffffeg22/eg59/bg15/df8g14/effdg11/cg11/eg17/dg49/dfdfffffdff9g17/d",
  "dg77/bbg138/ebffffdg12/eg11/edg10/eg17/bg541/bg23/bg83/"]

/-- Packed bitset 57 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask57 : Nat := sunMask% [
  "g377/bg12/bffffefffffbg11/eg306/bbffefffffffbg28/eg67/bffbg367/bbffeg19/effffebbg20/eg",
  "14/bg53/effeffffbg14/efffefafffffbg74/bfffffffffbfffffffbg21/bfffeg17/eg13/bg53/afbfff",
  "fffbbg29/ag11/eg67/eg10/bg13/efffeg78/bbg10/bg15/bffffffefffeeg11/eg90/bg11/efffffafbg",
  "139/eeg67/efbfffffbfbfffffbg34/eg18/bg39/bbfffffffbbg28/bfbg99/bffffbffffffefefffeg22/",
  "eg13/ag41/bfffbg15/bg14/efefffeg332/bfffffbbg17/eg23/eg17/bg40/bg608/"]

/-- Packed bitset 58 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask58 : Nat := sunMask% [
  "g363/b6ffff37bfff77bg16/e6ffff73fff3fffff2f2g11/7fffffefffffffffefeg27/7g12/eg11/7ffff",
  "ffffe7e6ffeffefffff7ff777fffff7g12/eg14/ef66g26/eg131/affaffbffffbg12/efffffeffe6ffffb",
  "6fbffff7ffff7g12/bg11/7fffeeg24/6affbg134/7f3fbfff7fbfffffff7f77ffafff6ffff37f7fff7fff",
  "273g10/bffbffbag37/2f237g126/bfffaff7fffbfff7g15/7ffag10/bf3effbeefffffff7ffafbg11/bff",
  "3ebg24/eff3b6fffffffeff6ffff3ffbfff7fffffffeefeeff6ff7faffffff7f3ffeffaeg13/bg11/3efa6",
  "g37/7bff3ffffbfffff77ffffffffeffeffaffaefffffffbf3f7fffaeefffffffbff2ffaffbeffffff7afa",
  "6g38/afbbff3fffbfff7fbg13/effeeefffb2f3f7f37ffbf2g10/ag13/7affebg24/e6g10/7efffff3ffff",
  "bg12/66ffffeg11/37g16/beg15/3aeg27/62g11/bffeg12/bffffffeffeefffffff6ffff6ffffff6ffef2",
  "g24/7bff7g46/77fbfff7bffffff6f677fffff3fefff77ff73ffeffbfaffffffff6f3fbfeg12/bfbg24/ef",
  "f3bg11/effff77ffff7g20/7fff77fffffffff766g10/7g15/7g27/76ff76fffffffefb3ffffbfbfffffbf",
  "ffffffff7fffeffaefffffffff3fbfffa6afffffff7ffaffffffafffffffef26ag25/7fb3bffffffbbfbff",
  "f3fffbg15/7fff7g11/bfbfbfffffbg11/7g43/3fffbg16/7fbfff7bffffffe66f7ffeffeg13/6ffff2fff",
  "ffff7ffe7baefbfffffff3aff6bg24/e2fff3g10/2ffffbfffff77fffffffeeefeff2ff2feffffff3f3ffe",
  "ff2fffffffff76f7ffeeg10/aeaeg26/6f6g251/b7ffffb7ffffffbfffffffff76fffffafffffbffffbf3f",
  "ff26g11/67ffffbafffffffff2ebg27/2b2g486/7g10/bbff7ffffffff7ff7fffffffe2ffffff7f3fb7ff3",
  "fbg12/bg11/7ff3fbg24/67f7fbffffff"]

/-- Packed bitset 59 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask59 : Nat := sunMask% [
  "g363/bg13/bg17/efffffbfffffffffafeg307/bfffffbffffbg22/efffffeg24/bg41/ebffbg136/bfbff",
  "fffbg13/bg19/ag15/bffbbg37/bfabg127/bg33/bg16/bfeg10/bfbg41/effffefffffffefffffffbffbg",
  "11/eefeffffffffag14/ag77/bg24/beg15/afeg10/bfffffbg50/afbfffbfffbfffffbg23/ag11/eg10/b",
  "g44/eg11/efffffbffffbg12/eeg81/eag11/bg22/effeffffffffeg14/eg80/bg11/efffffffffbfeg27/",
  "bfbfeg39/efffbg128/efbfffffbfbfffffbg16/bg16/ag19/bg39/bbfffffffbbfffffbfffbg97/bfffbg",
  "72/bfffbg38/bg19/bg14/eeefffffffffeg14/ag15/eeg40/efeg860/bg23/ag71/eg11/"]

/-- Packed bitset 60 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask60 : Nat := sunMask% [
  "g363/bg13/bg23/bfffbfffffafbg27/eg279/affag26/effefffffbffbg65/affbg144/bg13/ag19/afbg",
  "13/bffbbg37/bfbbg161/eg17/eg11/eg17/eg278/afbg13/bg13/effeg18/bg10/ag14/ag29/eg11/eg23",
  "/eeffffeg11/bg17/beg16/ag29/ag11/bg25/eeg50/bg57/bg16/bg10/bfffffbfbffffffffefbg16/bfb",
  "g27/bbg116/eg11/efbg13/bg13/effeg10/bfffffbeg11/effffffbfffffffefaebg37/bfbg49/bg55/bf",
  "ffbg73/bg11/bg29/bg14/ag20/eefeffaffaffffffffbfbfffffbg10/effffeg11/aebeg26/eg970/"]

/-- Packed bitset 61 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask61 : Nat := sunMask% [
  "g363/bg13/bg17/efffffbfffffffffafag307/bffeg29/eg74/bffbg401/bg12/bfffbeg13/bg54/effef",
  "fffbg14/efffefffffffag14/aeg76/bg21/bffbefffffffbfbfffffafeg13/bg53/afbfffffffbg29/aff",
  "fffbfffbfag67/eg24/eg16/bg65/bg11/bg15/bffffffefffefffffffeffffeg11/bg90/efffffffffbfe",
  "g29/bfeg43/bg59/eg68/efbbffffbfbfffffbg16/aefffffffffbfbfffaeg18/bg40/bfffffffbbffffff",
  "fffbg31/bfbfbfffffbg83/bffffffffeg26/bg13/aefbg38/bfffbg10/affffbg14/efeffffbffafeffff",
  "ffffbfffffbg15/eeg294/bfffffbg18/efffffag16/aeg17/bg40/bg608/"]

/-- Packed bitset 62 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask62 : Nat := sunMask% [
  "g363/bg11/7g29/3fffff2g59/7g12/eg11/7ffffffffe7f6ffeffeffffffff777fffff7g29/77g158/bff",
  "eg29/efffffbffbg65/bffbg142/7g15/ag11/7fffffffag15/bg41/bf33g158/7g49/7g29/7g249/afbg1",
  "1/7g24/bffff7fffffbg27/bg29/7g11/eg23/66ffffeg11/37g64/3g11/bg77/bff7g71/bfffffffff73f",
  "ffffbg16/eg12/bg29/7g117/7g11/efb7g22/7fffeffeg10/3fffffa6g28/b7g38/bg25/7fff7g11/bfbg",
  "90/7ffffffff77f7g38/bffbffffffffbff7g26/bg14/ag20/eefeff2ff2ffffffff3g23/eeg10/bg29/7g",
  "970/"]

/-- Packed bitset 63 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask63 : Nat := sunMask% [
  "e2f3fbffffffe2f3fbf7f3fbe2f6ffa6f2fba6f3ffa2f3ffa2fffba2fffbaff2ffa2f2fbeafafbfef6ffaa",
  "fafbb2f3fbfffffff7f7ffa2f2ffe2f3fbg12/eeffebffeaabe6622fe6ff2be6e6bbeeeaffeeefabf66f2b",
  "ff622ff6762be7f62bfeeaabeeeeabefeffbfffffff773fbeff66fe66f2bf3f33g14/7777ffbfbbfb3f33b",
  "b3f7fbb373ffffffffb37ffbb3733ff7777ff3733bb3733bbbfbbbf373fbg12/b3fb3ff3733be2f32bffff",
  "ffe2f36be3f66bffffffa2ff2bf2e23ba2e2ffb26f2ba26ffbe362ffa2f22fea762fbaeeabaaeaabaf6ffb",
  "ffffffb3733fa6f22feaebabf3f3abffffffe2f36bf7e76ff26f2fa2f22baafefbf262ffaf6f2ba26f2fab",
  "eaafb3722bff622bb2622bfbfbbbf262fbfffffff3733be6f66feaebabefff2bffffffefff6fef6f6bef6f",
  "6fafff2bffffffaf6fffaf6f2baf6f2fefff2faf7f2bef6f2bbfefbbafffabafeffbg10/7fafff2fef6f6f",
  "f2f32fffffffe2f3fff3f22ffffaafa2f22fa2f23fa2f2ffa2ff2fa2ff2faffabfaff22ff3f33ff6f6ffaa",
  "faffa2g10/b3f33fb2ff2feaf32g121/e2f32bffffffe2f36bebeeabe2622fe2f22be2e3ffe262ffe66f2b",
  "e26f2be3662fe2f22be2622bf2662beaeaabe262fbfffffff3773bf3f33feaebabe6f32bffffffe6f3fbe7",
  "62abff77ffb7f3bba6f63ba67fffb6ff2ba7ef2bffffffa6722bf6666fb66f2baeeaafa662fbffffffbf73",
  "3baffaaff6fb2beff7effffffff7f7efe767efffffffe7f7efe7e7ffe777ffe76fefe76fefe767efef77ef",
  "e77feff767efefefefe767fffffffff777ffe7f7efff6feg242/af32bfffffff2f36bff63abffffffaafba",
  "bffffffee67ffa26ffbe36f3ba3672fffffffe26f2bb2633baaebabaaebfbffffffb37b7bf7f76fe2732fe",
  "2f3fbffffffe2f36befeaebf663efe2f26ba2f67ba266ffffffffe66f6fabeaefa2726be6626bbafaefaae",
  "aeba66afbffffffb3737ba2f26ff6676ff2ff2ffffffff2f36ff3622ff2622ff2fa2ff2e2bff262fff26f3",
  "ff37f2g14/3733ffb733fffeeaff372fffffffff37f3ff3f33ff2632g13/e3ff6fe3622fe6666fa2f22fe6",
  "ef7fa262ffaaffaba26f2baf6f2faa7afff26a2bb3733baaefaba26afbfffffff777ffa2f22fe26b2be2f3",
  "abffffffe2fffbe363abffffffa6ffaba2e2bbb3f3ffa26febb66faba372afeff6efea62abffffffaeeaaf",
  "b27afbffffffb373fba2ffafeaebaff2f32ffffffff2f36bf3622bf2662ff2f22bf2f23bff62fff6ff2ff2",
  "6f2bf3622fff722bfa622bf2722bfaeaabg13/3733bfffffff3733bf3f37bfffffffbf3fbf7f37bfbfbffb",
  "7ff7bb3f37bbbfbffffffffb3ff7bf3f37fb3f37ff3f37bffffffbbfbfbf3f3ffffffffb3f37fb3f37ff3f",
  "37g17/7ff37f3ff37f3fbbffbg14/77f7fb37f3fb37f3fb37f3ffbffbfb37f3fbbffbfb37fffffffffb37f",
  "ffb3ff3ff37f3ff2f32fffffffe3f36fe3622fe26fafe2ff2feaeabfe262ffe26fffe2ef2fe3623fe2f32f",
  "e263aff2622feaeaafe2e2fffffffff373bffffffff3733g121/e6f32bffffffe6f3fbf3622bea722fffff",
  "ffeeeeffbbffffa26f2babff2bb36f2ffffffffbfbbbffffffaaeaaba266fbffffffb3733ba2ff2fe2632b",
  "g121/3f37bfffffffbf37bf7777ff3f37ff3f37bb3fbfbb3f7ffb37f7bb37ffbb3737fbb737bf77b7bb377",
  "7bffffffb373fbfffffffbfbfbbffbfff3737bf6f3ffffffffe6f3fbe766fbff62ffb6f2fba6f2fba662ff",
  "b77ffbbffffba76fffa672fbe662fbffffffaeeafba662fbffffffb773fbb6f2ffe66bfbg120/eafbabfff",
  "ffff2f36bf7722be666ffa2f22bbaeabbbbfbffa26f2ba26f2be36f2fa2722bf26f2bb2662baeeaaba266f",
  "bffffffb3733bffffffe267abe2f32bffffffe2f36be7e36be2e32fa2fb2ba2e33fa2f3ffb2ef2ba2ef2ba",
  "3e32fa2ff2be2e3abbbfbabaaebabb2e3fbffffffb7f37fa2f3ffe2e32b"]

/-- Packed bitset 64 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask64 : Nat := sunMask% [
  "e2f3fbffffffe2f3fbf3f3fbe2f6ffa2f2fba2f3ffa2f3ffa2fffba2fffbaff2ffa2f2fbeafafbf6f6ffaa",
  "fafbb2f3fbfffffff7f7ffa2f2ffe2f3fbg12/eeffebffeaabe6622fe6ff2be6e63beeeaffeeefabf66f2b",
  "f7622ff6762be7f62bfeeaabeeeeabefeffbfffffff773fbeff66fe66f2bf3f33g14/7777ffbfbbfb3f33b",
  "b3f7fbb373ffffffffb37ffbb3733ff7777ff3733bb3733bbbfbbbf373fbg12/b3f33ff3733be2f32bffff",
  "ffe2f36be3f66bffffffa2ff2bf2e23ba262ffb26f2ba26ffba362ffa2f22fe2762fbaeeabaaeaabaf6ffb",
  "ffffffb3733fa6f22feaebabf3f32bffffffe2f36bf7676ff26f2fa2f22baafefbb262ffaf6f2ba26f2fab",
  "eaafb3722bff622bb2622bfbfbbbf262fbfffffff3733be6f66feaebabefff2bffffffefff6fef6f6bef6f",
  "6fafff2bffffffaf6fffaf6f2baf6f2fafff2faf7f2bef6f2bbfefbbafffabafeffbg10/7fafff2fef6f6f",
  "f2f32fffffffe2f3fff3f22ffffaafa2f22fa2f23fa2f2ffa2ff2fa2ff2faffabfaff22ff3f33ff6f6ffaa",
  "faffa2g10/b3f33fb2ff2fe2f32g121/e2f32bffffffe2f36bebeeabe2622fe2f22be2e3ffe262ffe26f2b",
  "e26f2be3662fe2f22be2622bf2662beaeaabe262fbfffffff3773bf3f33feaebabe6f32bffffffe6f3fbe7",
  "622bff77ffb7f33ba6f63ba67fffb6ff2ba76f2bffffffa6722bf6666fb66f2baeeaafa662fbffffffbf73",
  "3baffaaff6f32beff7effffffff7f7efe767efffffffe7f7efe7e7ffe777ffe76fefe76fefe767efef77ef",
  "e777eff767efefefefe767fffffffff777ffe7f7eff767eg242/2f32bfffffff2f36bff632bffffffaafba",
  "bffffffe667ffa26ffba36f3ba3672fffffffe26f2bb2633baaebabaaebfbffffffb3737bf7f76fe2732fe",
  "2f3fbffffffe2f36bebeaebf2636fa2f26ba2f67ba266ffffffffe66f6fabeaefa2726be2626bbafaefaae",
  "aeba662fbffffffb3737ba2f26ff6676ff2ff2ffffffff2f36ff3622ff2622ff2f22ff2e23ff262fff26f3",
  "ff37f2g14/3733ff3733fffeeaff372fffffffff37f3ff3f33ff2632g13/e3ff6fe3622fe6666fa2f22fe6",
  "ef7fa262ffaaffaba26f2baf6f2fa272fff2622bb3733baaefaba262fbfffffff777ffa2f22fe2632be2f3",
  "abffffffe2fffbe363abffffffa2ffaba2e2bbb3f3ffa26febb26faba372afeff6efe262abffffffaaeaaf",
  "b272fbffffffb373fba2ffafeaebaff2f32ffffffff2f36bf3622bf2662ff2f22bf2f23bff62fff2ff2ff2",
  "6f2bf3622fff722bf2622bf2722bfaeaabg13/3733bfffffff3733bf3f37bfffffff3f3fbf3f37bfbfbffb",
  "3ff7bb3f37bbbfbffffffffb3ff7bb3f37fb3f37ff3f37bffffffbbfbfbb3f3ffffffffb3f37fb3f37ff3f",
  "37g17/7ff37f3ff37f3fbbffbg14/77f7fb37f3fb37f3fb37f3ffbffbfb37f3fbbffbfb37fffffffffb37f",
  "ffb3ff3ff37f3ff2f32fffffffe3f36fe3622fe26f2fe2ff2feaeabfe262ffe26fffe26f2fe3623fe2f32f",
  "e2632ff2622feaeaafe262fffffffff3733ffffffff3733g121/e2f32bffffffe2f3fbf3622be2722fffff",
  "ffeeeeffbbffffa26f2ba3ff2bb36f2ffffffffbfbbbffffffaaeaaba266fbffffffb3733ba2ff2fe2632b",
  "g121/3f37bfffffff3f37bf7777ff3f37ff3f37bb3f37bb3f7ffb37f7bb37f7bb3737fb3737bf3737bb377",
  "7bffffffb373fbfffffffbfbfbbffbfff3737bf6f3ffffffffe6f3fbe766fbff62ffb6f2fba6f2fba662ff",
  "b77ffbbffffba76fffa672fbe662fbffffffaeeafba662fbffffffb773fbb6f2ffe663fbg120/eafbabfff",
  "ffff2f36bf3722be666ffa2f22bbaeabbbbfbffa26f2ba26f2ba36f2fa2722bf26f2bb2662baeeaaba266f",
  "bffffffb3733bffffffe2672be2f32bffffffe2f36be3e36be2e32fa2f32ba2e33fa2f3ffb2ef2ba2ef2ba",
  "3e32fa2ff2be2e32bbbfbabaaebabb2e3fbffffffb7f37fa2f3ffe2e32b"]

/-- Packed bitset 65 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask65 : Nat := sunMask% [
  "fbfbffffffffe6fbfbfffffbg13/7fbfff7fffffafffbffffffeffefffafafbfbfbfbfefeffeafafbg19/6",
  "fafff7fbg24/abe6f67g14/efafffeffebfffffffff2affefeabf7f73bfefaefeefeg17/3fbeff66ffffff",
  "ff3f7g18/7g13/b3f7g20/bffbbffffffffbfbbbb7737ffbfbfbg18/b7fbbff3733ffff33g34/33fbff2g2",
  "0/bffabffff73fbffefffffabg16/73fbff23g248/2ffafffffffe3ffffffffeg19/aag22/afffaff3ffbf",
  "f6ffffeag22/b2ffaffag127/3ffffffffeff3fbefefabg18/efeeffffefebfffffffff73feffaabfffbbb",
  "fff66fefeeeg16/77ffff33fefebag13/e6f7ffef6feffff7fffffffff7f77fe6ffffffff6g14/effeff77",
  "77ff67f6ffeeeeg16/77ffffeeg22/7ffffffeg14/7f7fff7ffffffffeffffffff7ffeffffffff7fffff7f",
  "7ffffffeg16/7fffff7eg248/af3affffffff2f3fbff6fabg18/eef7fffafffbffffffef67affffffff37f",
  "bbb773ffebebabg15/bfbf7f7efe273afe2f3ffffffffeag12/77fffffffff3f77fa266g15/beaefaafaef",
  "f7737fbefaefeefaeg19/a6fa6ffeffeff2ff2g15/efaff7f77ffffffffbf3bff2e2fffaeg22/3fb3ffff3",
  "7fffeeag20/bff3ff2eb2g13/e7ff7fef6f7fef667ffffffff7ff7fe667fffeg10/ef6f7feefefff77ffff",
  "7777fffeg21/e6f6ffef6f7fe7f7g14/ef7g29/7fffffffffe77fffeffefffff7ffffffffeefeg17/7ffe6",
  "ffffeeeffff2f3fffffffff2f37fffff2bf6f6fffffffff3f33bfff2fffeff6ffffffff3f22ffffaebfff3",
  "3bf6ff6ffafabbg15/33ffffffff3ff3ffff37ffffffffbfbfffffffbg12/b3f7fbg21/37fbffbfff7f77f",
  "fffffffbfbg17/37fb3f37ff3ff7g23/3ff77f7g21/7fffffffffbf7fbfbbg10/bffffffbffbg19/b3ff7f",
  "ff7f3ff2ff2fffffffebff7fffef2ff66g16/26ffffa6fffffffffe36f3feeffaff37fbffeff6ffaefag26",
  "/37f3g122/7g10/eeffffffefafeeg16/bbfffffaefebffffffb7efaffffffffbfffbffffffeaefabg17/b",
  "ffffffe2efag122/7f37ffffffffbf3fbfffffff7f77fffffffb3fbfbbff7ffffff7bfffffffbfbfffbfbf",
  "bf77b7bbf7f7g22/bfbfffffff3777ff7f3ffffffffeef3fbef6ffbff67g14/e66fffff7ffbfffffff7eff",
  "ffefbfbff73fbffffffeeebfbg15/bfbbff3fff7ebg242/e2f3fffffffff6f3ffeffffff6f7ffffffffb3f",
  "3ffaafbfffafffbffffffabffffabfffbf7f3fbbffbffeefffbg15/3ffa2f7ffe2f3ff"]

/-- Packed bitset 66 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask66 : Nat := sunMask% [
  "fbfbg11/bfbg21/bg13/bg13/bfafbfffffffffeg91/bfffffffffbeffeffabfffffffeg25/bffffffeg16",
  "6/bg26/bffbg38/bg252/affafffffffeg53/bfffag37/bfffaffag136/effffbg35/bg10/bfffffbbg40/",
  "bfefefbg13/eg39/eg14/effeg11/eg89/eg11/eg296/afbag48/bffffffefffag42/bffffefeaffafeafb",
  "ffffffffeg24/bg23/bfbefbafbg12/eg25/aefffffeffeffaffag32/bffbg74/aefag27/eg42/eg46/eff",
  "feg59/effffffffeg38/eefffffeeffffag23/eg11/bffbbg19/bffaffffffbfffffffeffeg23/bg11/bff",
  "ffbg11/bg20/bbg28/bffbg38/bbfbfffbg125/affag20/eeg33/efffffffffeffffffffeg35/bffbg173/",
  "eg11/ag53/bg253/effbfbffffffffeg26/bg13/efbfbg35/bfffbffffeg244/eg58/ebg46/aaffffeafff",
  "f"]

/-- Packed bitset 67 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask67 : Nat := sunMask% [
  "g12/eg26/bg20/eg20/eg35/bg54/ebfffffffffbaffeg11/efeeg29/effffffffbg35/bg25/bbg43/bffb",
  "bffffbbg40/bg66/bfbfffbg248/affafffffffeg57/eg44/eg136/effffbg26/efffffefeg11/bfffffeg",
  "11/eg29/bfefeg15/eg39/eg14/effeffffffffeffeg29/eg59/eg11/eg296/afbaffffffffeg39/bfffff",
  "fefffeg42/bffffefeffbafeafbg33/bg23/bfbeffeffeg37/aefbfffeffeffeffeg38/eeg70/effeg121/",
  "eg59/eg47/eeffffeeeffffag11/ag11/eg11/bfffbg19/bffefffffeffffffffeffeg40/bfffffffffbfb",
  "g20/bbg25/bg44/bg132/affag20/eg35/bffbfffffeg11/eg400/bg11/bfbg18/bbfffbg11/bg78/effbg",
  "10/eg16/eg23/eg39/bfffbffffebg255/efbg27/eg17/bg47/afffffefbff"]

/-- Packed bitset 68 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask68 : Nat := sunMask% [
  "g142/ag30/bfffffffffbeffeffabg49/bg35/bg26/bg46/bffffffbffffbg41/ag35/eg279/affag17/eg",
  "47/ag38/affbg142/bfbffffbg22/efffffffbg10/bfffffbbg39/bbfffefbg143/eg29/eg11/eg296/afb",
  "ag10/bfbffffag30/bg10/eg53/affag35/bfffffaeg16/befeffeg11/effeg26/effffffffeffbffeg32/",
  "bffffffeeg72/eg21/efffffeg35/eg53/eg112/eg11/afbg11/bfffffffffefefffffffffbfffffffafff",
  "fffeffffffffbfbefffffebfffffffeffeg40/bg11/bg47/bg45/bg74/bffbg41/bffffffffbfffffag15/",
  "efaffeeg16/bg18/effffeffaffffffffeffeg412/bfbg23/bg11/bg17/bg409/eg13/bg21/bfffffaffff",
  "fffffbfffffffbg47/ag10/"]

/-- Packed bitset 69 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask69 : Nat := sunMask% [
  "g142/abfeg27/bfffffffff2effeffeg34/3fbfff67ffffffff3f7g33/3g25/bbg10/bfbff737g26/7fbff",
  "ff7f3g41/7ffff7g60/7ffff3g249/2ffag17/eg20/eg26/eg38/2ffbg149/bbg20/effffffffbg10/bg12",
  "/bffff7g23/7fffff3fffefbg21/7g31/7g27/7f7g23/7g35/eg14/7g14/effffffff7ffeg16/7g29/7g24",
  "9/af3affffffff3f3fbffffabg21/7fffafffbfffffffff7eg12/bfff3g25/bf7f7ffffffaff2f3fffffff",
  "ffbg12/77fffffffff3ff7ff267g15/bfaeffeg13/bg27/6faffffffeff6ffeg15/efeg20/6effffeg32/7",
  "g35/6g230/eg11/eg11/bff7fffff7ffeg14/7bfffffffeg11/bff6fffffeffffffbffff6g35/7ffff3g11",
  "/bfffffffbg13/3g25/37g40/37ff3f77fffff7g26/77g82/7ffffff7f7fffffaffffffffbff7fffff6ff6",
  "g17/2fffffag11/7ff7fffffeg11/6g400/3g11/3fbfffffffff77g16/7ffffff7bg26/7f7g33/7f7ffff7",
  "g11/3fbfffffffff7g15/eg17/7fffffefffffffbfbg27/bfbg372/"]

/-- Packed bitset 70 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask70 : Nat := sunMask% [
  "fbg11/efbg23/bfffbfffffbg13/afffefeg11/efffafag21/efbfffffbg15/effffffffbbfeff7fffffff",
  "f7f7fffffffffefffbfffffffff23ff6767g10/abffefeg16/73fbfff77ffffffff3f3g18/7g14/3f7g21/",
  "bfbbff7ff7g10/3fffbfbbbg25/7f33bg23/bg15/37bfff7ffff7ffbg16/7g11/bffffbfbg14/7f3ffff33",
  "ffffffff3ffaffffffff6f76fffef6g14/bfffbfeefffff6f6ffffffffbfaafff77g12/3ffbfbg21/effef",
  "fefbabg16/efff6f6bff6f7g15/6fffff7f7bg28/bg35/eff2f7ag10/3ffffffeg17/bff6f7fffbg13/bbf",
  "fff7eg14/efbg17/3fff2fffffef3g126/bg15/efabffeg17/efffffefeg11/3fffff6g11/2fffffebg16/",
  "3bffff3fffffbbfeffaffffffffefffbffefeg20/efffffffffbg13/effeg11/effefaag22/baffeffabff",
  "f7g16/6feg14/7f7fff77ffff76feffffffff7ffeg16/7ffffffeg15/77fff7f7g249/af32ffffffff2f36",
  "fffffabg21/7fff2fffbfffffffff76g16/3fffafbabg17/bf7f76ffff32ff2f3fffffffffbfffbfffffff",
  "f7g10/3ff7bf267g15/bfaeff676eg10/bfffefeg21/efbeff6f76ff6ff6ffffffff7ff6fffefeg14/7f7f",
  "ffeeg36/77ffffeeg22/77ff6ff6g122/effeg15/effbg21/bg17/aeg20/efaeg18/bfeffeffefbeffeff6",
  "ffffffffaff6fffff7ffeg14/7bfffffffeg11/bff6fffff6g11/6ffafffbg17/bg10/7bfff37g12/bffff",
  "fbg13/bf7fffbg17/bf37ffff7g15/bfbfbg15/3fffbff7fffff7g17/7fffff7fff7g23/7g13/7ff7ff7g3",
  "3/7ffff7ff7ffffffff2ff2ffffffff3ff7fff7f6ffeg17/27ffff27g10/3ff3ff7ff6g11/2g21/7g136/e",
  "ffeg15/efeffeg23/affebg10/ag20/afafbg15/bbbfaffaffefffbg121/7f77g10/7fbg10/7ffffffff3f",
  "ffbf3f7ffff7f7bfffffffbg20/7g34/77bfff3fffffffffef3fbg19/7fffbfefbg15/7fffff6f6g15/efa",
  "fbg15/3fbf7fffff7fbfbg121/bfbbffffffff3f37bff7ffbff7g10/bfbbbfbfbg15/3ff3ff7777g17/bbg",
  "25/7fffbg120/"]

/-- Packed bitset 71 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask71 : Nat := sunMask% [
  "g13/efbg23/bg23/ag17/efffefag23/bfffffbg71/7g11/efffefeg23/7fffffffff3f3g33/3f7g23/bbf",
  "ffff7g14/bfbbbg25/7f3bg40/7g42/bffffbg18/3ffffb3g143/efffffffff6f7g15/6fffff7g31/bg35/",
  "eff2f7ag10/3g27/eg19/bbffff7eg14/efbg17/3fff2fffffef3g148/eg17/efffffeg13/3fffff6g17/e",
  "bg22/3fffffbg14/eg29/efffffffffbg16/eg11/effefaag22/bag44/7f7fff7g17/7ffeg23/eg16/7fff",
  "ff7g249/af7affffffff6f76g32/3fffbfffffffff76g16/3fffafbabg17/bf7f76ffff32ff2f3g22/7g10",
  "/3ff7bf77g16/bfbefff77eg10/bfffeg23/efbeffeffeff6ffeg32/7f7fffeeg36/77ffffeeg22/77ff6f",
  "f6g125/eg59/eg20/efeeg20/effeffeffeffeg11/aff6ffffffffeg14/7bg19/bff6fffff6g11/6ffeg21",
  "/bg10/7ffff3g13/bg19/bf7g21/bf37g20/bfbg17/3ffffff7fffff7g27/7g23/7g13/7fffff7g38/7ff7",
  "ffffffff2ffag11/7ffffffffeg17/67ffff3g11/3ff3fffff6g11/2g21/7g376/7f7g11/7g21/3fffbf7f",
  "ffffffffbfffffffbg55/77g16/3g25/bfeg17/7g43/bfbfffffff7fbg362/"]

/-- Packed bitset 72 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask72 : Nat := sunMask% [
  "g15/bg23/bg23/ag17/efffffbg23/bfffffbg39/7f7g29/6g11/eg29/7fffffffffbfbg33/3f7g21/bfbg",
  "21/bfbfbg25/7f3g41/7g42/bffffbg16/7f3ffffb3ffffffffbffag32/bfffbfeefffffeg31/7ffbfbg21",
  "/effeffefbag27/6f7g15/6g37/bg38/affag10/bg27/efffffbg13/bbg22/bg21/bfffffefbg126/bg21/",
  "eg23/eg38/bg16/bg11/bfffffbg12/bg64/effffbg23/baffeffag38/7f7ffff7g19/eg39/77fffff7g24",
  "9/affag44/bfffbfffffffff76g16/3fffffbfbg21/76ffff3fffafbg22/7g10/3ff7bf77g16/bfaeffff6",
  "g11/bg27/effeff6f76ffeffeg32/7f7fffeeg67/7ff6ff6g122/effeg58/aeg22/bg21/effeffffffffef",
  "feg20/eg14/7g23/7g17/6g35/7g38/bf7g21/bf37g20/bfbg17/3ffffff7fffff7g27/7g37/7g56/affag",
  "20/eg23/3g11/3ff3g17/2g182/eg23/bg14/bg20/bfbfbg15/bbffaffaffeg161/3fffff7g17/bg56/7g1",
  "6/bg21/7fffbfeg17/7g43/7fff7fffffffbg362/"]

/-- Packed bitset 73 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask73 : Nat := sunMask% [
  "g43/bfffffbg13/eg17/efffafag21/efbfffffbg24/bbfeff7g20/efffbfffffffff2fff6f7g15/efeg23",
  "/77ffffffff3f3g59/bfff7g13/bfffbfbfbg25/7f33g46/7g36/bffffbg18/7ffff3g148/6f6bff6f7g15",
  "/6ffffffffbg64/eff2ffag17/eg20/6g20/bfffffeg14/eg23/2fffffeg144/efabg20/efffffffeg11/b",
  "fffffeg11/2g23/7g11/bg54/bg33/bg23/bbg29/eg29/effffffff7ffeg16/7g23/7fffff7g249/aff2ff",
  "ffffff3f37fffffabg21/7fff2fffbfffffffff76g16/3fffffbfbg17/bf7f76ffff32ff2f3fffffffffbg",
  "12/7g16/267g15/bfaeff677g11/bfffefeg21/efbfffeffeff6g11/7ff7fffefeg20/eeg36/77ffffeg23",
  "/77ff6ff6g125/eg15/eg43/eg20/efeg21/effeffffffffeff7ffffffffbffffffff7ffeg23/eg11/bff6",
  "fffffeg11/6ffeg32/7ffff37g18/bg39/37ffff7g35/3fffbff7fffff7g17/7fffffffff7g37/7g59/2ff",
  "ffffff3ff7fff7f6ffeg17/27ffff2g11/3ff3ff7ffeg11/2g21/7g378/77g10/7fbg25/bf7fffffffbfff",
  "ffffbg20/7g34/77ffff7g11/3fbg25/efbg15/7fffff6f7g15/efbg17/3fffffffff7fbg362/"]

/-- Packed bitset 74 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask74 : Nat := sunMask% [
  "g63/eg17/efffffbg23/bfffffbg24/bbffff7g20/efffbfffffffffa3ff677g41/77ffffffff3f3g57/bf",
  "bfff7g17/bfbfbg25/7f3fbg23/bg21/7fffffffbg28/bffffbfbg14/7f7ffffbfffffffff3ffaffffffff",
  "7f77fffffeg20/eg17/bfaeffff7g12/3ffbfbg21/effeffffbabg20/efebff6f7g15/6ffffffffbg67/af",
  "fag38/efffffbg14/bfffffeg16/bg17/bfffafffffefbg126/bg15/efabffeg43/eg18/bg16/7g11/bbg1",
  "7/bg69/bg23/bbg29/eg26/7g14/eg40/7fffff7g249/aff2ffffffffbf37fffffabg25/afffbfffffffff",
  "76g16/3fffffbfbg17/bfff76fffff2ff3f3g22/7g16/777g15/bfbfff777g11/bg29/bfffffffff6g11/7",
  "ff7fffefeg20/eg37/77g29/7ffeff6g122/effeg15/eg42/eeg44/effeffffffffeff6ffffffffbg11/eg",
  "23/eg11/bff6fffffeg11/6g24/bg10/7bg17/bfffffbg39/3g41/3ffffff7fffff7g17/7fffffffff7g37",
  "/7g47/7g11/2ffffffff3ff7fffffeffeg17/67ffff2g11/3ff3fffffeg11/2g21/7g155/efeffeg23/ag1",
  "4/ag20/bfbfbg15/bfbfffffffefffbg124/7g77/7g35/7ffff7g11/7fbg25/eg17/7fffff6f7g35/7ffff",
  "fffff7fffbg133/3f3fbfffffbff7g34/3ffbg24/bg150/"]

/-- Packed bitset 75 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask75 : Nat := sunMask% [
  "g146/eeefffff2g27/67efff7f2g40/67ffffffffbf73g26/bfbfffbfffffb73g15/bfbbfffff7ffffffff",
  "f733g28/bffff7f3ffff3g11/7g29/2g17/6g17/eg29/2g11/7effffffff7ff7ffffffffe7f6ffeffeffff",
  "ffff676ffffffeg10/eeff77f7ffffffffef66g26/effffffffeg122/affag26/effeffbffbffag26/ag38",
  "/affbg128/bf3g27/2f37ff3fffff6fefffeg11/3f7bff3g11/ae63g26/bf33fffefbg152/7ffeff7g14/e",
  "ffffffff7f7eg16/7g29/7g249/af3affffffffbf7g15/effeg10/7fffag13/7eg14/af3g27/7f7ffffffa",
  "ffag11/bff7ffffffff66feff6ff6ff3ff7ff26g16/befeff67f7ffffffffeffeg26/2ffffffffeffeg13/",
  "77g14/efffff7ffffff7ffffeg30/7f7g35/6g14/7g12/67fffff7fff7fffff767g16/6fffff7g11/77g27",
  "/7f7ffff6fffffffeg29/eg35/eg38/eg11/af37ffffffff3f77ffffffffef66ffafbeff3ff7ffff2fffef",
  "f6ffffffff3f26fffff6ffffffffafa6g35/7ffbf37g10/7g15/7ff7ff7ff7ffbfbg17/3g45/3ff7fffff7",
  "g17/7ffffffff77f7ffbffbg26/77f3ffbff3ffffffffbff3g26/bffffff7f3fffff2ffffffffbff7fffff",
  "fffeefeff2ff2ffffffff2effffag11/76f7ff6ff2ffffffffaefag412/7g11/77ffff37g10/7ffffff7g1",
  "0/77g16/77g28/bffffff7ffff7g11/7g10/67fff6f3fffffffff663g15/7effff67g47/eg363/"]

/-- Packed bitset 76 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask76 : Nat := sunMask% [
  "g154/2g27/efefffffeg40/77ffffffffbg29/bg29/bg18/737g28/bffff7f7ffffbg11/7g29/2g35/eg29",
  "/7g249/affag26/effefffffbffbg26/eg38/affbg158/2g11/6feg18/bffbg43/33fffffbg152/7ffeg17",
  "/eg11/eg16/7g29/7g249/afbag10/7g15/effeg10/7g18/eg44/7f7ffffffaffag23/67ffff6ff6fffff7",
  "ff26g16/befeg14/effeg26/2ffffffffeg83/7g35/6g27/67g16/77g16/eg48/7ffff6g112/eg11/efb7g",
  "20/ef6fffeffefffff7ffff2ffffff6g10/aefffffeffffffffefa6g35/7ffbfbg27/7g31/bg45/3g26/7f",
  "fffffff77f7ffbffbg29/bffbg14/7g26/bffffff7f3fffff2g11/7ffffffffeeffffaffaffffffff3g18/",
  "effffeffeffffffffeefeg412/7g11/77fffff7g10/7ffffff7g28/77g35/7g481/"]

/-- Packed bitset 77 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask77 : Nat := sunMask% [
  "g182/67efff7f6g40/77ffffffffbf7g33/bg23/bfbbfffff7fffffffff737g28/bffff7f3g16/7g29/2g3",
  "5/eg29/2g249/affag35/bffag26/eg38/affbg128/bf3g33/3fffff6fefffeg11/3ffbff7g14/7g35/bg1",
  "58/7g14/effffffff7ffeg16/7g29/7g249/af3affffffffbf7g29/7fffag13/7eg16/3g27/7f7ffffffaf",
  "fbg11/bg12/7g10/3ff7ff37g16/bfffff77f7g38/7g11/eg35/7g11/eg32/7g35/6g27/67g34/6fffff7g",
  "42/7ffff6fffffffeg65/eg38/eg11/ef77ffffffffbf7fffffffffef6g12/7ffffefffeff6ffffffffbf2",
  "6fffff6g11/6g35/7ffff37g10/7g21/7fffffbfbg17/3g45/3ff7fffff7g17/7ffffffff77g35/7ffffff",
  "f7g11/7g33/7f7fffff2ffffffffbff7ffffffffeeg16/2effffag11/76f7ff6ff6fffffffffefeg412/7g",
  "11/77g16/7ffffff7g29/7g35/7ffff7g11/7g11/7g15/eg17/7fffff6g412/"]

/-- Packed bitset 78 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask78 : Nat := sunMask% [
  "g154/ag27/efefffff7g50/bg41/b73g15/bffffffff7g10/bg29/bg11/bg11/7g29/2g35/eg29/7g12/eg",
  "11/7ffffffffe7f6ffeffeffffffff676g18/eff7ff7ffffffffef66g26/effffffffeg122/affag26/eff",
  "efffffbffbg65/affbg158/ag11/6feg18/bff3g50/bg152/7g49/7g29/7g249/afbag10/7g15/effeg10/",
  "7g35/3g27/7f7ffffffaffeg23/66feff6ff6ffffffff27g16/befeg14/effeg26/affffffffeg83/7g35/",
  "6g27/6g17/77g16/eg48/7g117/eg11/eff7g20/ef6effeffefffff7ffffeffffff6g11/efffff7fffffff",
  "fefa6g35/7ffbfbg27/7g11/bfbg90/7ffffffff77f7g35/bffbff3ffffffffbff7g26/bffffff7f7fffff",
  "2g11/7ffffffffeefeff2ff2ffffffff2g18/effff6ff7ffffffffaefeg412/7g11/77fffff7g10/7fffff",
  "f7g58/bffffff7g481/"]

/-- Packed bitset 79 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask79 : Nat := sunMask% [
  "g154/6g27/efefff7g42/77ffffffffbg41/b73g15/bg18/737g28/bg23/7g29/2g35/eg29/2g12/efffff",
  "fff7ff7ffffffffe7f7ffeffeffffffffefeg17/eefff7g13/7g26/effffffffeg122/affag26/effeffff",
  "ffffag65/eg131/bfbg27/6ff7ffffffff6fefffeg11/bffbff7g14/3g35/bg152/7g49/7g29/7g249/aff",
  "affffffffbf7g15/effeg14/ag31/3g27/7f7ffffffag14/bg12/7g16/37g16/bg47/bg25/77g63/7f7g35",
  "/6g27/6g35/efffff7g42/7g117/eg11/eff7g20/ef67ffeffeg10/efffeff6g28/a6g35/7ffbfb7g10/7g",
  "15/7ff7fffff7ffbfbg17/bg54/7g17/7ffffffff77f7g35/bffbffbg11/3g26/bg14/2ffffffffbff7fff",
  "fffffeeffff6ff6ffffffff2effffag12/effff6ffbfffffffffefag412/7g12/7fffff7g10/7ffffff7g5",
  "8/bffffff7g16/7g11/7fff6g11/efbg21/6g412/"]

/-- Packed bitset 80 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask80 : Nat := sunMask% [
  "g137/bfffbbbffff7fffff7g23/3bff76ffff7g18/eg23/67ffffffff3f3g16/7g10/7g11/373g13/bf373",
  "fff7g12/7bfffbfbfbg45/3fbfffffbg21/2ffffffaffffffbg10/efffffffffeebffffefbg21/2ffffeba",
  "bf3ffaffffffff3f37bffff7ffe6f7ff7ff7ffffffffeeeffffffafffff6ffbeaefff7g13/3g26/effefff",
  "efeg17/7fffff7bff6f7g15/6fffffff6fffff6g11/eg45/6feffaffag38/afffffbffffffffag11/eg14/",
  "eg23/affaffeg125/3g20/bffffffff7g11/26ffffeffaffffffff36faff7g14/2ffeg29/eefbbg15/3fbf",
  "f7bg11/7g18/7fffff3bg22/7ffffbg23/bbg38/7f7g15/7ffeffffffff7ffeg16/7g29/7g249/affaffff",
  "ffff3f3fbfffbbbg25/2g13/76g16/7fffefbfbg19/7f76ff6ff2ff3f3fffffffffbfbg10/7ffff7f77fff",
  "fffff377g15/bfbfff77g12/bg27/3f3fffffffff6g11/7f77fff7f7ffffffff7ff7ffffffffe7ffffefff",
  "fffff7g21/777g28/77ff6776g122/effeg58/eefffffeg14/efeg21/effeffffffffef76ffffffffbf3ff",
  "ff7b7ffe7g18/efffefffffffffbfb726fff7fefffffffff7a6ffefeg28/7f7bfff37g16/bfbg10/7fffff",
  "fffbfbg12/7ff7f3g45/3ff7ff7f37g17/7ffffffff77g35/7f7g17/7g41/2ffffffff3ff7ffffffff6g17",
  "/2fffff2ffffffff6ff37f3ff6ffefffffffff7f2g182/eg23/affafffffabfbffag20/afafbg26/effbg1",
  "21/bg13/3fbg10/7ffff77ffffffffbf7ffffff7ffffffffbg18/7f7g34/b7ffff7g11/7fbg13/7g11/eg1",
  "5/bf7fffff6g17/eg29/efffbg121/bfbbffffffff3f37bff7fffff7g16/bfbg15/37f3g15/777ffffbfbg",
  "26/7fbbg120/"]

/-- Packed bitset 81 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask81 : Nat := sunMask% [
  "g142/bg39/76ffff7g42/67ffffffffbf7g39/bfbg15/bfbfff7g13/bfffbfbg77/7g65/3fffffffffbffa",
  "ffffffff3f37fffff7g20/eefffffffeffffffffbfaefff7g13/3g26/effffffefeg122/affag38/eg26/e",
  "g14/eg23/affbg128/bg20/bg20/2fffffeffeffffffff3ffbff7g14/2ffeg30/efbg21/7g31/7g29/7fff",
  "fbg23/bbg59/effffffff7ffeg16/7g29/7g249/affaffffffff3f3ffffffbg26/2g13/76g16/7fffffbg2",
  "1/7f77fffffaffbf3fffffffffbfbg10/7g16/377g15/bfbfff77g12/bg29/3g24/7fff7g23/7g37/7g35/",
  "6g125/eg59/eg22/eg21/eg11/eff7ffffffffbg11/eg23/eg11/bff6fffffeg11/6ffeg32/7ffff37g38/",
  "bfbg17/3g45/bff7ffffb7g17/7ffffffff77g35/7f7g17/7g41/2ffffffff3ff7ffffffff6g17/2fffff2",
  "g11/37f3ff7ffeg11/2g412/3g12/7g16/7ffffff7g29/7g35/7ffff7g11/7g27/eg17/7fffff6g17/eg39",
  "4/"]

/-- Packed bitset 82 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask82 : Nat := sunMask% [
  "g143/bg39/6ffff7g42/6fffffffff3f3g39/bfbg15/bfbfff7g17/bfbfbg75/7g36/bffffffbg21/3ffff",
  "fffff3ffaffffffff7f77g26/effffffffaffffffffbfaeg17/3g26/effefffffeg24/bff6g94/affag38/",
  "efffffbg59/afffffeg146/bg29/eg11/bg53/bbg87/bg23/bbg56/7ffeffffffff7ffeg16/7g29/7g249/",
  "affaffffffffbffffffffbbg25/ag14/7g24/bg22/6fffff2ff3g11/bg12/7g16/3g17/bfffff77g67/7g6",
  "5/7g35/6g122/effeg58/eeg44/effeffffffffeff7ffffffffbg11/e7g22/eg32/6g35/7bfff37g18/bg1",
  "9/bg19/3g45/bff7ffffb7g17/7g47/7g59/2ffffffff3ff7ffffffffeg17/2fffff2g11/3ff3g17/2g182",
  "/eg23/affag11/bg20/bfffbg29/bg137/bg10/7g53/7g35/7ffff7g11/7fbg25/eg17/7fffff6g185/3f3",
  "fbffffffff7g16/bfbg15/3ffbg16/7fffffffbg150/"]

/-- Packed bitset 83 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask83 : Nat := sunMask% [
  "g154/7g27/77ffff7g42/67ffffffffbf7g39/bf3g15/bfbg16/7ffffbfbg47/7g29/2g35/efffffeg23/2",
  "fffffffffbffag20/eff7g14/efeffffffag10/aeg17/3g26/effffffffeg122/affag38/ag41/eg23/eg1",
  "31/bg29/7g11/2fffffeffbffffffff3ffbg17/3ffeg32/bg152/7g20/effffffff7ffeg16/7g29/7g249/",
  "affaffffffff7g35/ag59/7ffffffffaffbg11/bg12/7g16/3g17/bg47/bg25/77g63/7f7g35/6g230/eg1",
  "1/ef77g20/eg19/efffeg31/a6ffefeg30/7ffff37g29/7ffffffffbfbg17/3g45/7ff7fffff7g17/7ffff",
  "ffff7g36/7f7g59/2ffffffff3ff7ffffffffeg17/2fffffag11/37f3ff6g14/ag412/7g12/7fffff7g10/",
  "7ffffff7g29/7g35/7ffff7g11/7g15/7g11/eg17/7fffff6g17/eg167/3f7g10/7g16/bfbg15/37g17/77",
  "7ffffbg30/bg121/"]

/-- Packed bitset 84 in the quad geo6r11pos z certificate. -/
noncomputable def certificateQuadGeo6R11PosZMask84 : Nat := sunMask% [
  "g182/76ffff7g42/6fffffffffbf3g39/bfbg15/b7bg21/bfbg77/3g65/3fffffffffbffag38/effffffff",
  "affffffffbfaeg17/3g26/effffffffeg27/7g94/affag38/efffffbffffffffeg26/eg23/eg131/bg41/2",
  "fffffeffeffffffff3ffag20/eg32/bg16/7g66/7ffffbg81/7ffeffffffff7ffeg16/7g29/7g249/affag",
  "44/ag35/eg32/3ffbg11/bg12/7g16/3g17/bfffff77g40/bg26/7g65/7g28/7ffffff6g122/effeg58/eg",
  "45/eg11/eff7ffffffffbg11/e7g22/eg32/6ffeg32/7ffff37g38/bfbg17/3g53/b7g17/7g45/7f7g59/2",
  "ffffffff3ff7ffffffffeg17/2fffff2ffffffffeff37f3ff7g14/6g425/7g53/7g35/7ffff7g11/7g27/e",
  "g17/7fffffeg17/eg167/3f7g10/7g16/bfbg15/37f3g16/77ffffbg30/bg121/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R11PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R11PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R11PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R11PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R11PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R11PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R11PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R11PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R11PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R11PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R11PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R11PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R11PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R11PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R11PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R11PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R11PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R11PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R11PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R11PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R11PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R11PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R11PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R11PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R11PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R11PosZMask25
private noncomputable def m25 : Nat := (sunMask% ["g3600/"])
private noncomputable def m26 : Nat := certificateQuadGeo6R11PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo6R11PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo6R11PosZMask28
private noncomputable def m29 : Nat := (sunMask% ["g3600/"])
private noncomputable def m30 : Nat := (sunMask% ["g3600/"])
private noncomputable def m31 : Nat := certificateQuadGeo6R11PosZMask29
private noncomputable def m32 : Nat := certificateQuadGeo6R11PosZMask30
private noncomputable def m33 : Nat := certificateQuadGeo6R11PosZMask31
private noncomputable def m34 : Nat := certificateQuadGeo6R11PosZMask32
private noncomputable def m35 : Nat := certificateQuadGeo6R11PosZMask33
private noncomputable def m36 : Nat := certificateQuadGeo6R11PosZMask34
private noncomputable def m37 : Nat := certificateQuadGeo6R11PosZMask35
private noncomputable def m38 : Nat := certificateQuadGeo6R11PosZMask36
private noncomputable def m39 : Nat := certificateQuadGeo6R11PosZMask37
private noncomputable def m40 : Nat := certificateQuadGeo6R11PosZMask38
private noncomputable def m41 : Nat := certificateQuadGeo6R11PosZMask39
private noncomputable def m42 : Nat := certificateQuadGeo6R11PosZMask40
private noncomputable def m43 : Nat := certificateQuadGeo6R11PosZMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo6R11PosZMask42
private noncomputable def m44 : Nat := certificateQuadGeo6R11PosZMask43
private noncomputable def m45 : Nat := certificateQuadGeo6R11PosZMask44
private noncomputable def m46 : Nat := certificateQuadGeo6R11PosZMask45
private noncomputable def m47 : Nat := certificateQuadGeo6R11PosZMask46
private noncomputable def m48 : Nat := certificateQuadGeo6R11PosZMask47
private noncomputable def m49 : Nat := certificateQuadGeo6R11PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo6R11PosZMask49
private noncomputable def m51 : Nat := certificateQuadGeo6R11PosZMask50
private noncomputable def m52 : Nat := certificateQuadGeo6R11PosZMask51
private noncomputable def m53 : Nat := certificateQuadGeo6R11PosZMask52
private noncomputable def m54 : Nat := certificateQuadGeo6R11PosZMask53
private noncomputable def m55 : Nat := certificateQuadGeo6R11PosZMask54
private noncomputable def m56 : Nat := certificateQuadGeo6R11PosZMask55
private noncomputable def m57 : Nat := certificateQuadGeo6R11PosZMask56
private noncomputable def m58 : Nat := certificateQuadGeo6R11PosZMask57
private noncomputable def m59 : Nat := certificateQuadGeo6R11PosZMask58
private noncomputable def m60 : Nat := certificateQuadGeo6R11PosZMask59
private noncomputable def m61 : Nat := certificateQuadGeo6R11PosZMask60
private noncomputable def m62 : Nat := certificateQuadGeo6R11PosZMask61
private noncomputable def m63 : Nat := certificateQuadGeo6R11PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R11PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo6R11PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo6R11PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo6R11PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo6R11PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo6R11PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo6R11PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo6R11PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo6R11PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo6R11PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo6R11PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo6R11PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo6R11PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo6R11PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo6R11PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo6R11PosZMask78
private noncomputable def m79 : Nat := certificateQuadGeo6R11PosZMask79
private noncomputable def m80 : Nat := certificateQuadGeo6R11PosZMask80
private noncomputable def m81 : Nat := certificateQuadGeo6R11PosZMask81
private noncomputable def m82 : Nat := certificateQuadGeo6R11PosZMask82
private noncomputable def m83 : Nat := certificateQuadGeo6R11PosZMask83
private noncomputable def m84 : Nat := certificateQuadGeo6R11PosZMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [80192, 50685, 75404, 54794, 27443, 82019, 22299, 261383, 37273, 34181, 75477, 40806, 75544,
    40785, 123, 83078, 249175, 22537, 27525, 119899, 50213, 54931, 82148, 22645, 119831, 202227,
    242779, 83529, 30015, 224046, 75774, 127293, 52923, 88723, 52554, 118880, 52543, 27561, 50779,
    76094, 86275, 83162, 206048, 28031, 23089, 232500, 75644, 246952, 63319, 103429, 86775, 33854,
    89277, 196712, 34442, 109623, 9554, 119701, 41006, 82127, 214963, 63753, 76628, 214420, 84054,
    260712, 236173, 88684, 2134, 51113, 171012, 82309, 82348, 77172, 64496, 83549, 134200, 38523,
    103388, 249263, 173144, 219608, 64591, 231722, 10738, 237880, 249275, 31691, 211753, 223582,
    86326, 80774, 219928, 64192, 49872, 206013, 48336, 235943, 80506, 10788, 137282, 83623, 86832,
    56044, 250418, 89424, 86888, 31517, 91768, 23380, 23600, 252670, 104958, 234833, 236568,
    98671, 256279, 144888, 83503, 304930, 77393, 51172, 93532, 261616, 65224, 249451, 257576,
    12255, 192084, 211795, 144930, 87033, 98843, 85411, 83660, 207122, 37908, 65953, 196628,
    316209, 83704, 137797, 78195, 81087, 11126, 35891, 89485, 65119, 92595, 104801, 85590, 80646,
    184151, 215287, 78014, 81147, 241659, 165288, 28917, 131750, 1921, 24004, 131937, 287106,
    81260, 65920, 80694, 163544, 87240, 104702, 49951, 56616, 236011, 87252, 186237, 223652,
    14435, 261501, 14557, 2855, 78370, 138206, 83872, 43847, 87543, 200288, 68646, 148110, 48791,
    132484, 48601, 68051, 14757, 49992, 48620, 39557, 52112, 36422, 156596, 278001, 78619, 78643,
    67298, 232648, 226302, 1709, 28906, 57044, 236225, 109827, 104669, 57111, 185323, 131971,
    260831, 129629, 340157, 33954, 43297, 94172, 84218, 153804, 51945, 4513, 143345, 34581,
    118274, 119171, 223684, 211343, 222466, 84237, 101779, 84246, 216034, 67905, 68021, 86102,
    211861, 106291, 102267, 260935, 25724, 110219, 58548, 211877, 198288, 78416, 313068, 66975,
    211371, 133789, 77610, 36440, 84306, 114812, 24856, 315181, 132537, 172743, 285217, 99018,
    98762, 110325, 136761, 81577, 207315, 185806, 303858, 66430, 145599, 28688, 197795, 83766,
    42248, 87061, 104857, 98716, 11237, 104006, 92840, 77495, 101259, 114442, 77519, 90173,
    236257, 237325, 66774, 134251, 122229, 128320, 147962, 98953, 78348, 226445, 191925, 15417,
    215835, 52044, 106335, 223448, 211894, 266846, 91122, 38078, 84301, 83953, 49741, 78542,
    253324, 111342, 86443, 211926, 200415, 68169, 38095, 211948, 68227, 156650, 153020, 156437,
    170889, 34406, 336170, 12833, 89164, 132592, 87664, 162553, 68873, 135336, 67432, 15131,
    34416, 202629, 211964, 78793, 210901, 165957, 211852, 66457, 40561, 88582, 197878, 77458,
    39350, 136244, 267455, 249303, 206437, 147831, 130069, 66708, 13355, 185991, 238292, 105282,
    37696, 81445, 90189, 211913, 67001, 39683, 285393, 69360, 349355, 265466, 87752, 309594,
    159902, 250382, 296957, 311992, 94501, 99125, 275937, 201756, 99157, 139477, 212054, 111385,
    139567, 328775, 84435, 358118, 330425, 314898, 87827, 69954, 116381, 236130, 148778, 212169,
    139594, 212185, 334392, 227400, 306451, 306475, 119375, 16363, 212202, 35087, 162014, 224232,
    195640, 167371, 208090, 149062, 91214, 16592, 253921, 247694, 208112, 263921, 227746, 332479,
    212278, 355720, 82789, 119018, 209574, 201068, 216924, 90717, 100164, 160017, 216950, 162900,
    84608, 329410, 149440, 160849, 44701, 5854, 212334, 79129, 167746, 5865, 202860, 99260, 99277,
    240573, 17191, 190616, 94999, 258432, 32877, 212393]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [149620, 212422, 212470, 82865, 6181, 268219, 327421, 6324, 140240, 84735, 322327, 210413,
    187066, 291908, 140257, 71498, 224590, 87967, 280285, 271663, 225300, 30612, 210434, 87968,
    350612, 350631, 225391, 71717, 210473, 228370, 212623, 209918, 140491, 350642, 182433, 54733,
    212678, 81835, 228508, 153407, 86133, 212726, 150111, 152415, 212736, 315657, 72373, 86164,
    84847, 88808, 357435, 204743, 196461, 161508, 212783, 289783, 204758, 84864, 152807, 212809,
    46258, 212837, 262849, 336586, 202868, 344852, 124646, 200534, 135672, 33027, 212860, 349611,
    18759, 18773, 179431, 356371, 60658, 269028, 335320, 273975, 212934, 60774, 349921, 344632,
    130679, 234101, 154875, 73037, 223096, 277189, 200583, 337317, 323877, 168637, 282183, 49172,
    310807, 168655, 295963, 46541, 213024, 204961, 163264, 254891, 223133, 283843, 158560, 73063,
    155014, 351209, 318352, 34687, 88060, 84985, 303538, 314604, 125492, 86620, 81955, 213100,
    351537, 79725, 260164, 179874, 96908, 213145, 340091, 134493, 73445, 296017, 351255, 281581,
    213183, 141703, 303105, 88111, 20110, 221140, 134539, 20178, 206666, 205845, 97303, 350702,
    310685, 256837, 8967, 205275, 313590, 27087, 213306, 213321, 37811, 202409, 312928, 230508,
    208757, 246303, 260380, 210976, 260428, 349207, 188269, 142121, 213368, 213388, 142175,
    142179, 188301, 349752, 350728, 99890, 47410, 213408, 250149, 281281, 279612, 37064, 175118,
    239944, 333662, 47557, 202084, 85126, 324649, 85167, 213461, 208922, 319246, 21378, 250224,
    349025, 86246, 213537, 260578, 255649, 361691, 74787, 286644, 246673, 208995, 321940, 196169,
    52691, 88303, 319938, 321422, 313207]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [27437, 35272, 56, 246893, 52737, 34149, 75431, 80213, 75450, 40777, 67, 9128, 144226, 157,
    75514, 155136, 27492, 85300, 80345, 63128, 50730, 221447, 201, 22829, 9240, 232091, 22484,
    31006, 63224, 222135, 134116, 27708, 27935, 83096, 63212, 63252, 40330, 85375, 33583, 80329,
    9278, 80300, 203561, 173, 153108, 9877, 34888, 146719, 226066, 34213, 83148, 242850, 63673,
    55062, 353, 83221, 9836, 146693, 111591, 89221, 55186, 80393, 49649, 64038, 31465, 109537,
    85427, 38304, 63408, 86870, 87103, 31588, 86858, 64074, 64427, 314637, 136676, 28398, 63766,
    32164, 80812, 76831, 209809, 64399, 76072, 29975, 40419, 3496, 63297, 185204, 89315, 37894,
    76618, 64161, 55649, 23284, 89311, 82168, 34522, 172827, 192105, 144274, 171197, 56984, 93297,
    82321, 85861, 56232, 81034, 51130, 76787, 28417, 85895, 23127, 76492, 120372, 129494, 223552,
    154080, 64773, 85570, 83644, 2161, 64870, 80892, 152766, 165016, 336457, 66576, 65482, 85608,
    82632, 66739, 266817, 284418, 14704, 12701, 78515, 130097, 303633, 93254, 84389, 173677,
    12918, 77075, 67555, 67599, 80758, 28140, 100922, 81065, 64527, 120493, 203855, 80821, 207046,
    159074, 52817, 65273, 64912, 12268, 241259, 100398, 66518, 90990, 252690, 65797, 65822, 24417,
    145815, 137788, 318226, 48688, 247470, 121966, 190238, 243353, 56635, 137579, 90104, 121609,
    191890, 13178, 67708, 153791, 81414, 114542, 134268, 136747, 144798, 66884, 224366, 198286,
    83942, 205680, 119203, 154334, 146009, 68614, 202536, 148112, 220234, 66169, 144757, 38906,
    275131, 67023, 67024, 51594, 265789, 173591, 89855, 81001, 86463, 29337, 14006, 83996, 145738,
    84012, 77834, 57594, 100013, 14141, 77916, 128669, 219917, 306347, 69749, 44105, 329241,
    306417, 148847, 207945, 148855, 118995, 212266, 214154, 247703, 267987, 149135, 216828,
    287652, 70410, 211590, 5828, 32788, 213882, 216974, 94756, 333418, 81785, 295481, 345010,
    204411, 145071, 328044, 71681, 276905, 72089, 39832, 157914, 84831, 145175, 86147, 145763,
    313501, 84915, 187481, 350907, 61049, 349697, 86231, 134477, 141458, 292414, 347603, 61736,
    360765, 344706, 339044]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [9089, 90898, 9082, 63091, 22782, 37563, 27797, 154016, 219515, 83281, 111949, 214930, 52708,
    54892, 34282, 75654, 433, 183137, 64181, 85939, 35500, 31020, 34230, 111277, 131672, 76844,
    83593, 23414, 166129, 83793, 224414, 145833, 211406, 15089, 153973, 257553, 75701, 33838,
    35349, 37326, 22556, 87360, 48394, 28413, 248706, 34326, 263197, 86017, 83605, 65066, 113853,
    34542, 12061, 103983, 67881, 122388, 13670, 14927, 104043, 225259, 70780, 236375, 301151,
    150281, 132976, 258354, 336596, 282706]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [9089, 63091, 22782, 27797, 285, 49598, 154016, 219515, 83281, 63871, 37833, 52708, 103766,
    75654, 214930, 54892, 10130, 164360, 1345, 64181, 83593, 31020, 75701, 111277, 131664, 82367,
    65015, 86983, 65066, 80662, 81193, 271147, 200418, 153973, 34764, 37312, 111636, 87360, 48394,
    28413, 76352, 38599, 248706, 214371, 86017, 197380, 83605, 113853, 34542, 12061, 25208, 56531,
    197704, 128200, 67881, 276408, 42810, 106754, 225259, 70780, 132630, 236375, 301151, 277053,
    79385, 84880, 132976, 316807, 258354]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [30943, 90898, 9082, 257019, 13, 27471, 63115, 37563, 219515, 111949, 85327, 86650, 75957,
    249240, 226555, 54892, 34282, 34230, 164360, 433, 76844, 86017, 85939, 224414, 145833, 257553,
    33838, 35349, 22724, 83442, 31808, 34326, 23414, 266942, 155617, 103983, 122956, 138149,
    93885, 101796, 105501, 13670, 12729, 14927, 32538, 104043, 181853, 148713, 208152, 225259,
    79105, 236375, 258354, 336596]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 9082, 9226, 22378, 63091, 219515, 34230, 37833, 75654, 83281, 54892, 85327, 75957, 130300,
    249240, 34282, 63280, 104556, 75701, 37312, 111277, 131664, 64181, 82367, 86983, 153973,
    85525, 48394, 28413, 38599, 263197, 214371, 12061, 224075, 118924, 207173, 147286, 120850,
    93885, 101796, 13670, 42810, 200418, 14927, 106754, 166641, 68460, 104043, 181853, 130136,
    16270, 79105, 309454, 277053, 132976, 214768]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [13, 27437, 34149, 37193, 63091, 75450, 75514, 9128, 67, 82070, 27492, 63126, 91391, 37833,
    9240, 221447, 63216, 83096, 27708, 27935, 22484, 33583, 127134, 103766, 63252, 129885, 40330,
    55062, 40875, 89221, 34213, 222135, 50730, 85425, 49598, 50229, 9278, 75654, 63535, 185063,
    22764, 153108, 63462, 83221, 219515, 83281, 164360, 353, 89259, 63871, 80329, 37312, 75701,
    9442, 111636, 9836, 80318, 31465, 131664, 76492, 224317, 80758, 76352, 209809, 88453, 247016,
    120493, 1537, 89315, 63910, 28413, 857, 83442, 64074, 64399, 63408, 57644, 28398, 49649,
    120402, 87103, 34522, 33689, 214371, 88959, 181486, 81193, 192105, 50995, 32164, 86870, 55987,
    82367, 134610, 64038, 80812, 28786, 89628, 118914, 65328, 102622, 144274, 209185, 302591,
    200418, 93254, 85488, 67555, 85861, 76618, 64181, 88931, 64773, 85570, 80608, 2161, 176434,
    64816, 80821, 12061, 159400, 65150, 51380, 25122, 41555, 136642, 87014, 207173, 241258, 28494,
    171207, 183900, 32319, 66844, 136747, 121735, 78394, 68700, 210006, 253235, 12700, 128534,
    192027, 86463, 106754, 77786, 68377, 207338, 12918, 77075, 100013, 77916, 219917, 109568,
    80742, 185204, 48394, 63766, 119728, 64161, 55649, 85895, 38599, 82247, 52817, 64870, 2312,
    82585, 12268, 65797, 31883, 90104, 340901, 128200, 99758, 115103, 66694, 86351, 77538, 241340,
    33978, 134268, 43410, 32029, 235799, 102477, 144798, 68528, 66884, 2880, 207471, 90223,
    106183, 198286, 177579, 159256, 68725, 78459, 67023, 67024, 123117, 309393, 89863, 51642,
    43716, 43730, 191794, 83996, 68460, 57594, 14141, 272974, 189186, 195560, 251899, 32668,
    285444, 267016, 235207, 358832, 329241, 214483, 16270, 216623, 356312, 148855, 49111, 91227,
    90699, 211590, 81733, 94757, 256558, 160098, 264007, 70864, 79189, 182290, 79296, 45218,
    284674, 86531, 309135, 123863, 208614, 157674, 86553, 39832, 191325, 313220, 277053, 145763,
    295706, 245099, 79385, 84880, 132976, 60196, 351622, 96940, 292414, 347603, 135809, 61736,
    214767]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [82035, 246893, 75431, 9089, 56, 80345, 157, 22829, 52737, 248673, 54892, 10130, 85300, 63647,
    80300, 109537, 201, 34888, 9877, 173, 134116, 63375, 55097, 214930, 34204, 285, 226066,
    154080, 80662, 136676, 76831, 89311, 230640, 83593, 64427, 65015, 65066, 113853, 171197,
    137681, 153973, 67599, 1345, 28032, 31588, 23908, 248706, 86858, 82168, 172827, 88975, 207046,
    159034, 82534, 65273, 248936, 64912, 145863, 90990, 66576, 24417, 271147, 137790, 121609,
    66739, 284418, 14704, 276408, 173591, 89855, 93305, 84389, 145738, 107317, 212266, 84602,
    70780, 276905, 72404, 134477]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [82035, 9089, 37306, 248673, 27686, 285, 55097, 10130, 134850, 80300, 101409, 109537, 63375,
    63647, 134116, 113751, 130267, 50297, 55081, 63297, 56108, 56116, 86858, 80662, 65376, 50982,
    103823, 55248, 1345, 23908, 230640, 83593, 183515, 154080, 83679, 66576, 138163, 42624,
    276408, 153973, 55138, 28032, 104967, 91786, 221476, 23127, 83402, 35319, 248936, 64912,
    236840, 77347, 137790, 181547, 66739, 186212, 105384, 261303, 51594, 165819, 87347, 81593,
    67599, 271345, 211546, 107317, 70780, 333972, 316468, 157641, 217361, 99303, 72404, 187207,
    270805, 60470, 72912]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [35272, 246893, 75431, 22378, 144226, 80230, 22829, 27939, 34230, 34888, 201, 130267, 9226,
    80300, 34250, 109537, 203561, 10722, 173, 134116, 85327, 48275, 111277, 48476, 86858, 64427,
    226066, 80393, 82321, 104556, 31588, 23908, 172827, 154080, 2416, 171197, 152766, 67599,
    27647, 89311, 76072, 207046, 159034, 119101, 145863, 90990, 31903, 271147, 121609, 13178,
    66739, 101796, 14704, 319959, 38906, 13670, 342092, 303633, 173591, 89855, 81013, 272933,
    29337, 84389, 145738, 174029, 123312, 70015, 253840, 118995, 212266, 214154, 247703, 84602,
    189345, 295481, 204526, 265559, 276905, 99303, 86147, 72404, 20118]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [82035, 246893, 22378, 37306, 102201, 114058, 27686, 55097, 285, 98417, 134850, 9226, 130267,
    63297, 50847, 37289, 113751, 27939, 63647, 22812, 27614, 83402, 55081, 50982, 226066, 28729,
    104556, 23908, 230640, 83593, 215640, 152766, 81276, 276408, 67599, 24260, 104967, 249240,
    91786, 207046, 111162, 64912, 290403, 137790, 181547, 76995, 66739, 138163, 14704, 165819,
    106640, 87347, 81593, 107317, 167211, 252493, 118995, 212266, 70782, 264016, 333972, 157641,
    323714, 95827, 187207, 270805]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [13, 27471, 9082, 35272, 246893, 34149, 75431, 75450, 22378, 22345, 9128, 63115, 75514, 27492,
    85300, 80345, 258494, 63128, 40330, 27909, 63252, 9226, 201, 9240, 173, 22829, 119886, 33583,
    27935, 203561, 34888, 80329, 219473, 34282, 34230, 22724, 89221, 219515, 34250, 134116,
    111873, 31325, 38304, 146719, 9836, 145361, 9951, 176296, 38385, 22484, 226066, 242850,
    249240, 353, 86822, 23275, 76072, 31465, 109537, 31107, 262251, 63616, 80393, 155275, 49649,
    28417, 81046, 89090, 172827, 76447, 100798, 85861, 100922, 56164, 31588, 64527, 89311, 27647,
    130300, 27733, 37894, 64175, 104556, 80812, 83442, 86858, 31808, 120283, 34522, 120372, 81110,
    65328, 102622, 144906, 152766, 146990, 82321, 28140, 27840, 84079, 81065, 23127, 65248, 84115,
    82584, 2416, 144487, 252690, 173400, 38624, 144187, 173431, 109991, 159121, 186190, 122956,
    138149, 133759, 154377, 303633, 152265, 32538, 29317, 81013, 211414, 106754, 181853, 243847,
    130136, 159659, 56232, 85895, 48476, 219524, 129494, 41516, 118924, 11539, 2316, 84108,
    155714, 188760, 12113, 144175, 144351, 267410, 144254, 137478, 145918, 65797, 65822, 31903,
    51853, 24455, 87436, 13178, 13210, 293626, 58076, 67660, 67708, 77538, 241336, 112642, 14383,
    110064, 209308, 176909, 39501, 134258, 43410, 136747, 128352, 135240, 185736, 144798, 271191,
    122330, 203357, 177537, 121710, 14704, 66169, 122451, 130097, 114722, 12729, 314754, 67174,
    89047, 89855, 14927, 32522, 38134, 110305, 118404, 29337, 202732, 83996, 84012, 14062, 24970,
    216114, 100081, 225241, 363939, 149110, 247703, 5761, 279086, 32784, 333418, 326649, 204409,
    44971, 283275, 45116, 309261, 328044, 90794, 95510, 95543, 276905, 88014, 190839, 323759,
    145225, 7819, 305825, 140938, 60967, 214335, 72985, 349697, 260143, 86231, 282292, 19870,
    125781, 305995, 349719, 79872, 214357]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [56, 27437, 90898, 52737, 257019, 40269, 37563, 30943, 257553, 67, 131658, 35553, 147286,
    226555, 219467, 83096, 111949, 86650, 120403, 76831, 64572, 132273, 34213, 35349, 51130,
    27881, 192105, 9440, 86870, 243052, 222260, 34326, 86038, 241259, 137705, 191890, 135026,
    153791, 14489, 114542, 105501, 275131, 86463, 104043, 100009, 267987, 70410, 124197, 290253,
    84915, 258354, 336596, 262625]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [56, 27437, 52737, 37833, 67, 63224, 222135, 28111, 64572, 48275, 111949, 35553, 263197, 226555,
    34213, 83096, 76831, 147286, 9440, 63408, 63766, 51130, 86870, 82367, 64074, 76492, 29975,
    2161, 192105, 63280, 83221, 32164, 38599, 144004, 86038, 266942, 64870, 171197, 153791,
    198286, 105501, 106597, 86463, 171673, 32085, 104043, 77834, 100013, 67555, 77916, 69749,
    267987, 70410, 81785, 145071, 124197, 290253, 84915, 141458, 292414]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [90898, 40864, 257019, 80230, 40269, 114049, 30943, 214792, 29852, 127055, 153147, 83106,
    197258, 50752, 55079, 27606, 34213, 154016, 134132, 76004, 63280, 111949, 170104, 86650,
    145497, 31258, 10048, 76823, 222260, 219467, 51130, 120403, 34326, 64572, 83485, 23550, 86704,
    226555, 132273, 85525, 225997, 9440, 27881, 114095, 243052, 41288, 131687, 51380, 226308,
    258424, 130447, 128104, 137705, 2120, 191890, 135026, 32294, 153791, 14489, 93736, 165691,
    67162, 122550, 149306, 345099, 46160, 79430, 96007, 258354, 336596, 314263]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [257019, 29852, 40269, 37833, 30943, 257553, 153147, 83106, 27606, 111538, 48275, 111949, 76004,
    56687, 34213, 63280, 34739, 134132, 64572, 226555, 10137, 137212, 10048, 76823, 222260,
    219467, 9440, 170104, 145497, 241970, 51130, 54006, 263197, 131687, 49622, 41498, 192105,
    81436, 24806, 225997, 80318, 27881, 112306, 144004, 76894, 258424, 24391, 66518, 65402,
    130447, 137705, 135026, 14489, 14620, 106640, 86463, 114928, 100013, 127952, 70414, 149183,
    149306, 149356, 292414, 337342]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 246893, 37193, 22378, 9128, 63115, 75514, 27492, 37833, 40330, 63252, 28111, 9238, 9226,
    35301, 33740, 34230, 31054, 85327, 34213, 34888, 103399, 89223, 98417, 80329, 55054, 63297,
    185063, 219515, 27647, 22812, 109568, 48275, 83247, 153108, 146715, 114079, 83221, 134066,
    226066, 34250, 100798, 33632, 170096, 56687, 37289, 10722, 131687, 111277, 80393, 49649,
    86896, 34522, 263197, 213683, 49622, 57646, 80812, 203609, 262251, 80318, 83442, 85861,
    155275, 37615, 76447, 87103, 114099, 89311, 214371, 102622, 267410, 89315, 56232, 48476,
    120283, 192105, 24391, 144906, 28480, 81276, 63280, 55165, 88924, 56160, 104556, 82367,
    134610, 137333, 213721, 88959, 65712, 82585, 100369, 241258, 101536, 209262, 93254, 192027,
    106850, 113061, 80411, 91655, 27733, 37894, 28417, 173195, 38599, 80616, 64816, 181486, 80821,
    90965, 87141, 155714, 87014, 90990, 143280, 1899, 152766, 137478, 65840, 57776, 165016,
    109987, 241298, 86351, 211033, 81436, 134268, 102473, 271191, 98736, 276396, 14704, 111347,
    123117, 152265, 317303, 106640, 114928, 211414, 272933, 106754, 207338, 100080, 130136,
    100013, 272974, 10005, 176434, 207046, 111162, 34346, 118924, 207036, 11539, 2316, 237286,
    323025, 92236, 13178, 13210, 293626, 222393, 77538, 186019, 110064, 176909, 201678, 67757,
    103630, 266817, 87083, 203161, 284418, 156232, 205680, 119203, 206454, 66950, 319959, 177618,
    210006, 154377, 66242, 136317, 263098, 89043, 89855, 309393, 32522, 38132, 106597, 89084,
    86463, 171673, 115549, 84012, 174029, 14062, 24970, 49006, 309434, 349393, 244327, 349960,
    148855, 139779, 275390, 275398, 118995, 212266, 227606, 91227, 201833, 70414, 149183, 94728,
    301976, 204342, 211590, 70645, 81785, 26254, 264016, 70878, 344070, 182290, 273524, 45022,
    123574, 140237, 102026, 291893, 204526, 312319, 212518, 328621, 284674, 193508, 287883, 86531,
    276905, 26394, 45591, 157756, 213925, 71828, 280550, 214549, 323714, 99303, 39832, 191325,
    72390, 277053, 322480, 248039, 295700, 245099, 213941, 190839, 7819, 60196, 334085, 268803,
    182554, 349646, 282002, 338869, 72985, 96580, 39951, 363311, 278263, 61501, 292414, 172344,
    323987, 151016, 305964]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [27437, 9082, 35272, 75431, 34149, 75450, 67, 127134, 82070, 80230, 173, 22829, 130267, 33583,
    170084, 31006, 75654, 50229, 201, 91391, 27708, 176296, 80300, 203561, 38385, 9951, 222135,
    83096, 129885, 31465, 353, 145361, 88453, 27935, 75701, 63408, 86822, 9743, 109537, 134116,
    9836, 63910, 100922, 86858, 163438, 129494, 81110, 67555, 9442, 37312, 10428, 80758, 127554,
    28140, 130300, 28398, 28413, 120402, 86870, 64161, 64074, 76072, 172827, 165185, 81193, 65328,
    2416, 209185, 303633, 32538, 166641, 34282, 82321, 185204, 63766, 32164, 51061, 249240, 76492,
    144004, 64870, 224075, 119101, 65797, 144187, 31903, 66694, 241340, 39037, 198286, 177579,
    12687, 12775, 342088, 29337, 202732, 83996, 216114, 12918, 77916, 16270, 253840, 214154,
    247703, 44467, 84602, 279086, 149435, 341551, 72404, 351622]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [9098, 27437, 34149, 67, 102201, 82070, 103766, 37306, 29860, 130267, 114058, 63216, 99556,
    50229, 31006, 75654, 75552, 27708, 50730, 40842, 76004, 222135, 353, 86971, 31465, 22485,
    27686, 27935, 145361, 129495, 33536, 49598, 27614, 111636, 64074, 83402, 63126, 129885, 75701,
    63408, 50995, 63910, 23908, 64038, 76492, 9442, 37312, 9836, 63645, 224317, 1537, 23234,
    120493, 81193, 84115, 65328, 112694, 121735, 12700, 24806, 83996, 40413, 185204, 56211, 87360,
    32164, 64161, 76136, 11165, 77249, 83782, 65797, 130447, 65938, 340901, 115103, 66694, 290867,
    114527, 138163, 32029, 122273, 235799, 276504, 2880, 106183, 101775, 3951, 159256, 68725,
    128534, 12775, 200418, 13954, 216114, 77916, 330945, 16270, 252493, 204317, 90699, 149435,
    326649, 160098, 79189, 333972, 341551, 90794, 262434, 17859, 178994, 95827, 84880, 350774,
    270805, 96940]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [37183, 34149, 9098, 30943, 230804, 9082, 27471, 35272, 258494, 22829, 31241, 22345, 99556,
    76004, 145361, 29852, 29860, 91412, 27614, 22724, 203629, 172827, 22682, 27686, 219473,
    100922, 219524, 183515, 81110, 27935, 9440, 34739, 353, 41498, 24806, 32538, 119886, 22631,
    63616, 31588, 77249, 287341, 65248, 188760, 65797, 144187, 31903, 130447, 163237, 272338,
    114527, 3951, 67174, 303633, 202732, 77916, 363939, 263779, 247703, 44467, 326649, 72854,
    214335, 205222]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [37183, 9098, 30943, 230804, 103766, 22521, 169963, 29852, 22345, 37306, 99556, 31006, 27662,
    27708, 75654, 76004, 235649, 27686, 49598, 52567, 117835, 27927, 50229, 91412, 114058, 34739,
    9743, 1537, 56069, 203629, 183515, 81110, 130447, 27614, 37312, 50995, 27840, 77249, 31903,
    65938, 235685, 24806, 32538, 219473, 40413, 10428, 109723, 41237, 41192, 143112, 76136, 23908,
    54006, 41498, 31883, 56475, 144715, 290867, 114527, 235799, 276504, 101775, 166321, 94202,
    67928, 3951, 121735, 93996, 202732, 66412, 105852, 363939, 135707, 179364, 287080, 96940]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [13, 102201, 52901, 37193, 27443, 63126, 67, 37306, 75544, 91391, 54823, 103766, 202227, 98417,
    22812, 100726, 82148, 130267, 158914, 85425, 75919, 214834, 235649, 31006, 50213, 114058,
    100678, 109568, 49598, 75594, 31135, 75636, 86775, 27939, 48285, 63297, 33850, 75654, 50229,
    75803, 119709, 164436, 83221, 240161, 83194, 170119, 134850, 63561, 31141, 131641, 236173,
    41006, 86896, 48334, 83442, 100798, 89293, 146824, 230640, 207008, 10923, 231722, 146841,
    35704, 127592, 9442, 136962, 101423, 89550, 88931, 164008, 34464, 112125, 86888, 302532,
    80589, 82247, 129495, 28729, 1537, 56211, 50942, 63910, 23234, 55760, 76136, 56069, 86971,
    214371, 23380, 83402, 85861, 57646, 1229, 23908, 2132, 41192, 56044, 50995, 98543, 84054,
    63766, 104967, 249240, 38738, 1467, 85895, 64147, 63939, 91901, 98773, 93532, 64878, 80646,
    65224, 76904, 48394, 82367, 81087, 181486, 154097, 159400, 137960, 43093, 99968, 114367,
    118914, 184151, 119107, 207036, 28840, 105008, 78014, 67608, 2587, 302591, 3560, 51334, 24306,
    190065, 82525, 76895, 92093, 101462, 226286, 65638, 164882, 165988, 102622, 87035, 188916,
    260852, 31724, 2514, 101567, 215675, 207235, 162542, 144351, 262215, 65402, 65827, 30378,
    197827, 29016, 65938, 181654, 166189, 92236, 176434, 51372, 77973, 100977, 101501, 295080,
    81193, 82585, 93623, 130420, 84131, 98566, 241258, 144888, 226365, 131855, 1921, 176481,
    272897, 144240, 91980, 287106, 261726, 31883, 155881, 51760, 257585, 279744, 181547, 183900,
    296446, 234923, 93690, 147848, 77519, 115103, 111676, 43280, 186237, 2775, 3634, 215778,
    138163, 32031, 51510, 122273, 235799, 183303, 105384, 36024, 78348, 102477, 88515, 98736,
    87516, 101775, 84237, 191954, 106248, 166365, 271201, 115321, 48601, 101818, 92515, 207084,
    35933, 271115, 207381, 181417, 184189, 127758, 25182, 147098, 271296, 34963, 144522, 263272,
    132365, 267467, 106005, 205711, 207274, 93046, 147549, 145002, 237325, 207440, 13388, 52587,
    153331, 15362, 31776, 134251, 122235, 235095, 134258, 39037, 43473, 243602, 101306, 110156,
    105449, 88719, 154181, 276396, 83880, 119171, 207471, 43847, 54112, 224086, 266958, 52615,
    197894, 49699, 112736, 53162, 115279, 3869, 198000, 66940, 313357, 68644, 122388, 132484,
    59018, 211877, 12700, 68773, 206470, 4051, 289154, 207290, 83953, 238224, 67042, 138972,
    201722, 166429, 13727, 66242, 211926, 90314, 12775, 81477, 132133, 87632, 93996, 192027,
    311102, 165819, 203450, 29310, 309393, 171608, 38132, 28668, 122642, 77709, 84365, 89863,
    285217, 171673, 181835, 100074, 13954, 300250, 207315, 119289, 15044, 39661, 174029, 30546,
    93443, 207350, 207370, 113063, 14177, 258713, 200826, 200322, 25455, 77486, 226813, 302601,
    77548, 29122, 110064, 122255, 103630, 106202, 94202, 121710, 93221, 66950, 93966, 207482,
    66158, 66173, 122450, 67001, 253324, 222327, 111342, 144562, 33786, 122519, 89030, 81516,
    89084, 81001, 14974, 86449, 216097, 115528, 85515, 43716, 132568, 52142, 25911, 32103, 207338,
    67388, 297553, 237332, 211852, 28692, 219917, 106850, 101862, 262742, 349300, 94243, 203921,
    325909, 263513, 311134, 110418, 340462, 222685, 227180, 207664, 207692, 207699, 52162, 300660,
    110439, 251899, 159902, 271345, 267744, 364036, 4987, 241789, 202752, 198385, 223821, 111217,
    99125, 240495, 201756, 350046, 361939, 116036, 15872, 99141, 237381, 207823, 328775, 312073,
    233263, 280004, 116143, 216499, 314833, 259087, 16145, 204182, 343073, 87817]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [355668, 209441, 227353, 178158, 116273, 335553, 211137, 349393, 306409, 207929, 306459, 29431,
    315304, 148855, 119386, 53587, 44288, 207980, 116486, 182048, 206736, 208042, 182070, 116562,
    208051, 333827, 16583, 208079, 252493, 208090, 227515, 216738, 113215, 87888, 208099, 118995,
    333018, 353977, 44391, 330967, 70359, 360342, 208112, 94591, 44444, 348676, 227679, 257472,
    208159, 70410, 116778, 350120, 119439, 110694, 167610, 212299, 353385, 94728, 272388, 99212,
    280236, 193198, 353984, 200463, 118659, 208236, 329410, 155393, 208262, 328420, 350135,
    107723, 117001, 302222, 278184, 339351, 197096, 309866, 227992, 99260, 157323, 70878, 190668,
    336520, 59315, 342429, 128701, 212406, 149588, 241391, 149620, 333972, 354858, 309917, 350155,
    208297, 208309, 6181, 350171, 319454, 71234, 289063, 247971, 6240, 208358, 44907, 343774,
    267117, 95322, 208389, 79296, 208441, 249816, 204503, 102026, 208479, 297437, 314014, 284674,
    220630, 321859, 249873, 95490, 295581, 208518, 262434, 311453, 6974, 210434, 273584, 329508,
    302399, 208614, 160206, 305419, 225404, 7166, 71885, 7195, 161481, 183720, 259698, 228429,
    358017, 155155, 33031, 72703, 350222, 245435, 196343, 233978, 96165, 327453, 335310, 306740,
    83005, 214396, 35160, 18759, 351622, 234037, 124900, 124917, 262071, 18817, 343362, 350235,
    72865, 335037, 256767, 249979, 204906, 8062, 330697, 96544, 213020, 353519, 264367, 298648,
    295925, 306758, 315063, 279459, 61222, 232454, 298703, 46550, 352616, 125240, 204979, 161533,
    150671, 201973, 96817, 160386, 182628, 96940, 290392, 305686, 305707, 264699, 229170, 150974,
    248856, 245921, 88080, 79825, 134539, 61736, 361050, 206666, 350852, 50065, 350324, 305887,
    47334, 61949, 61960, 187917]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [54794, 27437, 82035, 63091, 75404, 34181, 37833, 37273, 80192, 103800, 40785, 9184, 123,
    249175, 82070, 34213, 222135, 27686, 83529, 27708, 54931, 160450, 28109, 129885, 285, 119831,
    63216, 40330, 52543, 55062, 9670, 270205, 55081, 76094, 395, 111636, 113751, 50779, 232500,
    75701, 37312, 50982, 89259, 127134, 50847, 221476, 29860, 103823, 185063, 55138, 261790,
    127249, 40875, 89277, 63871, 80383, 104956, 91786, 63321, 82127, 948, 89315, 87360, 64074,
    76147, 120493, 185204, 80770, 38599, 89424, 88453, 85911, 188652, 76492, 83593, 33689, 144004,
    188859, 51708, 76352, 55671, 76630, 49886, 237880, 183515, 93510, 98803, 52554, 82309, 80415,
    80742, 51695, 75875, 55987, 35675, 76288, 10788, 11165, 89628, 12061, 93498, 87141, 83503,
    80318, 77172, 77193, 203216, 64181, 87103, 134610, 91706, 209809, 275319, 35882, 98789,
    105001, 185223, 65763, 120925, 77347, 11744, 137790, 65986, 137797, 236257, 66844, 100811,
    260712, 56108, 23261, 119728, 82348, 56687, 64161, 64496, 63829, 64038, 80639, 64820, 261810,
    53076, 56783, 28494, 83679, 171207, 65953, 119136, 76995, 99758, 66708, 33954, 66774, 14557,
    128320, 93782, 68528, 253393, 93977, 14728, 159256, 198288, 68725, 198061, 200418, 36440,
    67243, 66457, 88582, 24260, 32164, 31450, 85590, 224075, 80662, 166020, 64912, 98671, 41555,
    215640, 84115, 12228, 98843, 145383, 83660, 76588, 340901, 185634, 190155, 92937, 114490,
    138096, 241340, 33978, 68511, 42451, 36315, 223672, 237188, 35812, 58801, 311080, 57360,
    144798, 34581, 98981, 14670, 57415, 87523, 93200, 85649, 87545, 177579, 101331, 200288, 87305,
    14738, 58548, 48620, 121735, 78416, 276408, 78459, 134313, 225045, 32459, 211371, 232916,
    77610, 36422, 192210, 82659, 278001, 93254, 78643, 101375, 211406, 68302, 43730, 39635, 33820,
    201408, 210903, 40561, 82291, 14173, 272974, 241062, 106908, 285272, 161884, 148388, 69182,
    195560, 87752, 94476, 69492, 99157, 111385, 211493, 87807, 250545, 307732, 70022, 212169,
    211546, 167211, 356312, 119375, 276641, 91195, 5630, 222859, 211558, 116654, 91214, 297986,
    315368, 16763, 91227, 334813, 82789, 149256, 348000, 196309, 201068, 347713, 211590, 341167,
    70782, 311154, 256558, 160098, 190616, 79189, 233493, 244790, 319458, 280285, 340206, 210473,
    134718, 301103, 211276, 245387, 72780, 356371, 335320, 153082, 354521, 8203, 46541, 204961,
    163264, 202992, 168968, 90854, 194430, 73692, 305964, 141814, 8967, 282722]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [82019, 34149, 9089, 75477, 50685, 27492, 221447, 75514, 33536, 63462, 22484, 83096, 111274,
    50730, 63535, 22764, 9836, 55097, 256852, 89221, 120145, 36120, 64591, 127026, 63408, 86275,
    353, 83281, 23127, 857, 103413, 86999, 63254, 75718, 63375, 137240, 22881, 64192, 82168,
    35319, 231774, 261303, 106390, 9278, 127293, 80329, 113810, 188593, 131664, 28032, 64244,
    34522, 88959, 92026, 2161, 164772, 251133, 136642, 236840, 65376, 65797, 66735, 66739, 186212,
    226445, 93196, 261926, 87338, 223448, 52112, 156596, 38095, 303633, 87347, 156503, 253377,
    186376, 139594, 82865, 45218, 95536, 45527, 316468, 157674, 60470, 96380, 311287, 61117,
    168980, 125790, 248401, 214767]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9064]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [82019, 34149, 75477, 50685, 27492, 221447, 27525, 33536, 40842, 75514, 99556, 22485, 37212,
    22764, 50730, 83162, 89221, 9836, 83096, 55097, 109695, 9226, 120145, 22537, 86275, 353,
    83281, 136676, 120402, 857, 37289, 64591, 63252, 127293, 63408, 137240, 40413, 55706, 197795,
    35891, 144930, 209185, 152766, 114527, 112694, 80329, 113810, 104556, 64244, 88959, 92026,
    307462, 111162, 34346, 77249, 65797, 114442, 290867, 198286, 87338, 223448, 67023, 43628,
    156596, 111347, 106640, 87347, 156503, 166628, 68860, 58561, 107046, 148546, 139598, 49111,
    264016, 82865, 309135, 157674, 323714, 135707, 60470, 61117, 214767]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [82019, 50685, 221447, 49457, 40842, 75840, 75552, 98432, 49497, 99556, 37212, 82096, 111274,
    22485, 63336, 275239, 23000, 37261, 103413, 127026, 129869, 256852, 104386, 98607, 109695,
    100373, 82274, 27952, 86275, 23928, 23127, 77249, 75718, 188593, 55706, 37901, 114174, 114099,
    35319, 83643, 236087, 82595, 231774, 112694, 58970, 106390, 129412, 113810, 136201, 80491,
    56232, 41237, 104556, 185156, 88959, 307462, 34346, 236840, 171108, 1899, 82438, 137490, 2728,
    92307, 101667, 101704, 114545, 118295, 57436, 42525, 223684, 165588, 114642, 209350, 253255,
    52112, 111347, 106640, 166628, 148546, 209800, 209463, 118608, 84593, 331061, 264016, 59211,
    340520, 304271, 211205, 283220, 123800, 95536, 45546, 157714, 315613, 135707, 96351, 61117,
    264431]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [54794, 50684, 82035, 34181, 37833, 49457, 27918, 80196, 40785, 40842, 49497, 123, 249175,
    151905, 82070, 113773, 127026, 54931, 82096, 222135, 28109, 75840, 83529, 27708, 285, 129885,
    209084, 119831, 23000, 55062, 52543, 35535, 55081, 63336, 75718, 9670, 37244, 98432, 37212,
    395, 37312, 242701, 111636, 55167, 22599, 50876, 146715, 31049, 113751, 127134, 89259, 82127,
    55138, 214963, 261790, 127249, 50847, 275239, 127371, 40875, 63321, 170034, 31450, 56186,
    338667, 188652, 222196, 63871, 23127, 76492, 130397, 256852, 87360, 91786, 221476, 76630,
    83593, 144004, 948, 188593, 104386, 55917, 80770, 37960, 103413, 237880, 76094, 89315, 99619,
    98607, 76352, 38599, 76147, 183515, 226319, 27952, 80411, 260712, 55706, 185204, 37901, 49886,
    109695, 27895, 99605, 10340, 12061, 87141, 147451, 82274, 83502, 101039, 24260, 80318, 82309,
    51708, 50287, 41237, 175470, 131127, 63835, 134610, 181368, 109674, 114099, 209809, 88453,
    64074, 276305, 171038, 77249, 261630, 53076, 165288, 120800, 11744, 137790, 86326, 100809,
    80742, 265796, 100826, 23261, 35825, 119728, 82348, 56683, 114174, 55679, 34516, 307462,
    34346, 251108, 287341, 65150, 51738, 251133, 64881, 65246, 100583, 236840, 82595, 98847,
    145383, 2456, 100319, 171207, 77347, 137797, 57024, 25438, 13325, 106062, 58152, 238292,
    105283, 115146, 231774, 68511, 13416, 128320, 114544, 93782, 112694, 42525, 253393, 209146,
    58970, 41865, 211371, 198061, 265789, 128631, 88582, 82493, 113810, 137240, 136201, 80491,
    75875, 109723, 63934, 100975, 55649, 104556, 87103, 91069, 83643, 275319, 80625, 65040,
    325885, 65173, 101164, 39163, 215640, 171108, 84115, 56735, 170634, 144307, 1899, 101532,
    65873, 137490, 237297, 119136, 190155, 279300, 222382, 92966, 77005, 99758, 92307, 147871,
    147570, 101667, 101704, 3607, 42451, 101734, 2798, 279836, 144798, 98981, 112709, 211075,
    87523, 118295, 85649, 87545, 119213, 209333, 177579, 101331, 200288, 114642, 14738, 230098,
    68725, 253255, 276408, 243671, 106390, 122471, 232916, 3016, 110281, 308865, 82659, 303633,
    93254, 207304, 123175, 287346, 106640, 122769, 105775, 98762, 92471, 183560, 128603, 213774,
    34416, 24964, 12907, 82291, 272974, 43081, 318730, 203942, 111701, 99157, 209800, 275183,
    250545, 209463, 307732, 211177, 261022, 5630, 222859, 211558, 149028, 182171, 118608, 91227,
    193115, 196309, 94719, 193172, 256558, 331061, 160098, 94900, 264016, 79189, 336979, 71295,
    211205, 6295, 283220, 95430, 87949, 193508, 95536, 220795, 157714, 132813, 315613, 254399,
    233791, 211276, 259580, 157822, 362267, 135707, 245463, 72780, 96351, 354499, 274044, 314192,
    354521, 8283, 49172, 355151, 264431, 264451, 168968, 49238, 141683, 321157, 180065, 73692,
    305964, 141814, 352365, 282722]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [9064]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9064]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63091, 75404, 206, 75552, 41011, 34213, 33626, 27686, 22746, 22485, 185063, 129869, 99556,
    52554, 41340, 129412, 37261, 86275, 170128, 35882, 210059, 185223, 232500, 77172, 56232,
    202463, 109743, 23929, 54578, 64116, 76289, 146762, 10788, 85590, 65712, 120925, 28494, 51428,
    33952, 14557, 234878, 36120, 56108, 309380, 197795, 104981, 65763, 12228, 83650, 82438,
    209280, 243597, 36380, 14728, 309521, 128545, 343888, 36422, 111347, 115397, 78643, 48924,
    166628, 119375, 91214, 210659, 266185, 338034, 304271, 259496, 301103, 79613, 61117, 254974]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [37183, 27471, 38283, 33626, 34213, 27686, 41011, 206, 104149, 75552, 22485, 83555, 82377,
    30958, 22746, 51285, 64690, 35882, 109929, 30406, 127196, 35612, 109743, 76831, 54578, 112101,
    117816, 51050, 98638, 24345, 51428, 2642, 230025, 77627, 202629, 80254, 129412, 85374, 37261,
    36120, 23840, 41276, 197795, 104981, 51212, 82436, 337511, 33952, 257607, 232839, 209280,
    32012, 14728, 66220, 42841, 111347, 115477, 166628, 311956, 69477, 116682, 300817, 87876,
    210659, 111413, 293330, 140913, 237829, 333166, 213244]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [230804, 54794, 50685, 82019, 34181, 22378, 37833, 80192, 40842, 40785, 49497, 22537, 151905,
    99556, 27708, 27686, 160450, 129869, 33626, 129885, 83162, 40806, 22485, 40330, 9226, 52543,
    119831, 76094, 27614, 86275, 246952, 37312, 9434, 146715, 275239, 219515, 321820, 214420,
    196712, 9981, 183153, 33689, 221476, 76492, 152848, 155275, 37601, 183515, 27952, 63450,
    23928, 56186, 120283, 10730, 56232, 49886, 109693, 10377, 129412, 86326, 40413, 82309, 260712,
    155294, 171012, 56687, 134610, 170385, 114099, 185156, 10788, 80411, 77193, 27733, 131127,
    202463, 91069, 64763, 88959, 85590, 53306, 100369, 80318, 51687, 50287, 41237, 104556, 38599,
    275319, 80625, 65040, 307462, 35891, 77249, 104981, 28858, 165288, 65712, 210063, 28917,
    209155, 131381, 120925, 2443, 114545, 51654, 100811, 55727, 265796, 28417, 64181, 76167,
    34346, 224075, 197724, 64881, 92646, 65232, 236568, 65763, 12228, 210076, 211795, 98847, 1918,
    41651, 28494, 37908, 2642, 207415, 105304, 33952, 114527, 33978, 223652, 14557, 211075,
    223684, 110173, 170781, 115302, 3943, 68055, 41865, 159256, 210881, 68725, 52073, 200415,
    36440, 78643, 24806, 24821, 170889, 122769, 58561, 202629, 40561, 77921, 24262, 23257, 51015,
    64639, 81048, 88924, 287341, 325885, 51212, 207093, 211050, 87014, 1899, 137490, 250482,
    78260, 181707, 190155, 109987, 144715, 14320, 92307, 66710, 290867, 13355, 238292, 85475,
    163103, 101704, 68511, 39454, 209280, 198247, 143345, 43812, 14622, 271191, 118295, 211343,
    156232, 205680, 43530, 177579, 43541, 93977, 263377, 200288, 114642, 14757, 121735, 68748,
    210237, 78506, 128517, 24088, 43613, 128545, 133789, 111347, 13813, 32522, 24866, 243828,
    106640, 195406, 114928, 48924, 166628, 81593, 303858, 67432, 34416, 50039, 81626, 210903,
    105842, 49006, 43081, 212015, 265464, 107046, 15778, 186395, 267016, 36543, 5016, 148546,
    110495, 116096, 84493, 209463, 202787, 276641, 297966, 349143, 149062, 337806, 118608, 91227,
    100501, 196309, 266185, 201068, 216924, 211590, 162094, 202852, 264016, 59211, 344070, 233493,
    32904, 178754, 339981, 6078, 71295, 59570, 283220, 178903, 6396, 230160, 306567, 6748, 87982,
    259496, 210453, 45546, 210473, 134718, 178994, 18661, 135707, 293423, 235363, 344634, 61117,
    61168, 8283, 49172, 96668, 310807, 283862, 141740, 151008, 90854, 237829, 333166, 305964]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [82035, 27492, 9098, 75477, 169963, 75404, 249175, 37273, 83529, 63252, 123, 285, 27525, 82096,
    9238, 63336, 82070, 232500, 33536, 89221, 34230, 270205, 55062, 395, 63216, 127293, 185063,
    111960, 76352, 279051, 222135, 31054, 28111, 63408, 111636, 120145, 89259, 82127, 144004,
    237880, 113751, 63321, 52554, 353, 63645, 77172, 104956, 37289, 64074, 64591, 80329, 37261,
    29860, 261790, 185204, 51708, 64496, 87103, 88684, 226319, 171207, 81276, 198061, 156596,
    23089, 76004, 89315, 87360, 119728, 143112, 63835, 197795, 111162, 84115, 12329, 304930,
    65953, 236257, 211033, 42451, 226445, 78370, 2880, 222466, 119213, 86102, 210858, 78416,
    276408, 78593, 192210, 93254, 78619, 211414, 272935, 24964, 87752, 69492, 99157, 161369,
    349960, 275398, 315368, 212266, 100471, 204317, 301976, 190616, 79189, 212422, 82865, 150492,
    46456, 287080, 278296, 73692]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [82035, 49457, 249175, 75404, 83529, 37273, 54931, 285, 209100, 82096, 63336, 75840, 82070,
    113751, 98432, 22746, 37244, 270205, 209084, 185063, 55167, 232500, 23000, 55062, 55138,
    40875, 50779, 28109, 51050, 127134, 37261, 111636, 37212, 82127, 41011, 76352, 144004, 237880,
    222135, 63321, 395, 89259, 185204, 89315, 83593, 41340, 52554, 137240, 120145, 80742, 77172,
    91786, 109674, 188652, 113855, 51428, 127196, 261790, 98607, 119728, 64496, 27895, 261810,
    226319, 144930, 82595, 171207, 57024, 42525, 198061, 136201, 234878, 80491, 10188, 87360,
    82348, 55649, 102539, 87103, 52965, 197795, 83643, 261630, 84115, 99758, 137848, 115146,
    42451, 78370, 57436, 119213, 101331, 176983, 209350, 276408, 232916, 200418, 93254, 207304,
    105775, 171709, 211414, 128595, 24964, 204007, 198411, 99157, 107353, 210659, 100471, 227805,
    149256, 84593, 94900, 79189, 87949, 124012, 354521, 61245, 264431, 264451, 168968, 49234,
    73692, 141814]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [37183, 30943, 27498, 22521, 63115, 49457, 29852, 75479, 9098, 37273, 249175, 9128, 9238, 75404,
    232500, 37662, 34230, 525, 279051, 50779, 50243, 144004, 237880, 22682, 27662, 63437, 82127,
    257835, 63319, 27647, 34739, 76004, 41011, 117835, 305252, 203629, 130447, 37894, 49649,
    32232, 81276, 37261, 9683, 214916, 10428, 219928, 143112, 88684, 10095, 54006, 197795, 39212,
    304930, 147831, 210688, 4513, 276504, 166321, 216034, 86102, 132537, 336170, 172743, 272935,
    202732, 39683, 36544, 15867, 197073, 275390, 210659, 266450, 301976, 124646, 150492, 311287,
    96679, 287080, 96908]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [27471, 9098, 91372, 49457, 63115, 9128, 137137, 209100, 63336, 82096, 235639, 22746, 34226,
    22599, 37261, 200161, 54353, 22682, 76004, 160920, 279051, 91412, 206, 143032, 395, 27874,
    37662, 86295, 41011, 234878, 51285, 203629, 31054, 27662, 29861, 34739, 63437, 203561, 261790,
    10095, 83593, 51050, 51428, 27647, 50243, 120145, 12054, 56469, 136201, 80742, 39141, 100971,
    100867, 102539, 89579, 188652, 34516, 305252, 144135, 197795, 83643, 65173, 81276, 30406,
    122203, 24964, 127196, 113810, 9683, 55776, 143112, 109743, 54006, 209225, 209244, 171177,
    247119, 1876, 12329, 24455, 13176, 39387, 13325, 119162, 42451, 232717, 39491, 122340, 86102,
    176983, 42635, 309521, 230098, 4045, 106428, 339820, 105775, 48633, 272935, 66399, 213774,
    99157, 204134, 197073, 210659, 212266, 266450, 301976, 132690, 95191, 312262, 132731, 124012,
    150492, 212919, 264431, 287080, 290103, 73692, 141814]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [230804, 54794, 50684, 27471, 82019, 34183, 91372, 27918, 40842, 40785, 49457, 49497, 151905,
    206, 75840, 82096, 38283, 22485, 27686, 27708, 209084, 33626, 285, 209100, 129885, 52543,
    22746, 63336, 9539, 37244, 55138, 98432, 37212, 143032, 41011, 41044, 261790, 86295, 321820,
    196712, 55167, 37312, 63450, 50243, 120145, 246909, 112101, 9434, 256852, 188593, 129412,
    22599, 27952, 51285, 35679, 185156, 188652, 37261, 29861, 86275, 137240, 27874, 221476, 56186,
    64085, 83593, 55706, 99619, 23928, 52965, 49872, 109695, 41340, 51050, 144737, 144135, 113810,
    104386, 27733, 155275, 76414, 91069, 109746, 338667, 64537, 305252, 10730, 183515, 85374,
    80491, 55917, 37901, 98607, 41237, 76352, 131127, 56683, 114099, 173330, 82274, 51428, 30406,
    136201, 24260, 86326, 234878, 160920, 77947, 37601, 219697, 50287, 230894, 35825, 89579,
    202463, 63835, 109743, 10340, 80625, 77249, 276280, 210059, 128033, 120800, 78138, 101279,
    57500, 100809, 80742, 51695, 77197, 55776, 28413, 109723, 100826, 100971, 114174, 100867,
    54578, 209809, 83367, 34516, 76167, 197795, 83643, 98638, 159383, 251051, 34361, 209225,
    156050, 104981, 325885, 92646, 209244, 31865, 82595, 120925, 98847, 28208, 144317, 41651,
    82413, 2642, 284570, 103552, 134990, 25558, 39387, 115146, 122203, 163103, 33952, 81414,
    51912, 119162, 232717, 209280, 114543, 114545, 211075, 36380, 42635, 41865, 29274, 122769,
    115483, 171709, 202629, 24964, 127196, 55727, 10555, 56232, 23840, 134148, 81048, 104556,
    109674, 35867, 249282, 34346, 53046, 92595, 287341, 311037, 51212, 41545, 207093, 84115,
    144150, 77299, 170646, 171177, 145383, 1876, 3415, 1899, 1918, 82436, 83685, 25438, 25515,
    119136, 190155, 109987, 279300, 200920, 99758, 25598, 101642, 92307, 66710, 13325, 101667,
    106062, 300141, 132408, 85475, 250322, 198247, 118226, 32012, 43812, 118295, 122340, 211329,
    200284, 183330, 156232, 43530, 115302, 249508, 176983, 114642, 309521, 68055, 230098, 209350,
    243671, 128517, 106428, 52073, 171551, 308865, 211940, 111347, 173295, 114790, 24804, 24821,
    24866, 106640, 92462, 195406, 81022, 192375, 105775, 48924, 166628, 186098, 128603, 213774,
    155984, 24169, 49954, 99799, 81626, 192224, 77921, 43081, 94403, 156922, 204007, 209408,
    110451, 5016, 110495, 186471, 116096, 339199, 297966, 139768, 178268, 116682, 300817, 238659,
    203485, 337806, 210659, 100471, 209535, 139910, 200467, 162094, 94900, 264016, 79189, 250603,
    284250, 305757, 337732, 212423, 289366, 290502, 95191, 304271, 189481, 6295, 267129, 283220,
    178903, 297204, 140240, 87949, 230160, 306567, 193508, 259496, 45546, 124012, 233791, 178994,
    261109, 293330, 135707, 212868, 304471, 212919, 198905, 245592, 61117, 61168, 8283, 49172,
    264431, 264451, 321157, 237829, 333166, 73692, 305964, 141814]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [82035, 80196, 37833, 22378, 123, 83529, 249175, 40806, 119831, 222135, 104149, 113751, 40875,
    127134, 23000, 82127, 260712, 76492, 9226, 99556, 129869, 146715, 144004, 31353, 82070,
    113773, 28109, 395, 89259, 82309, 119728, 257551, 948, 88959, 53306, 87360, 82348, 91786,
    134610, 99605, 10788, 64763, 64881, 165288, 65232, 226319, 28494, 43628, 198061, 40413, 80318,
    80411, 55649, 38599, 309622, 261630, 164855, 65173, 65712, 147451, 12228, 13355, 238292,
    257607, 32349, 13416, 2798, 14557, 78370, 67881, 101802, 177579, 200288, 122471, 128545,
    232916, 82659, 200418, 198411, 99157, 91227, 193115, 196309, 71295, 45225, 254399, 157822,
    245463, 354521, 200583, 168968, 254974, 141683]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [37183, 80196, 123, 82035, 37833, 249175, 100695, 200163, 40875, 127134, 104149, 170034, 214702,
    50876, 146715, 63871, 10835, 31353, 28109, 119728, 948, 279051, 31410, 76440, 91786, 134610,
    99605, 257551, 64584, 251108, 51738, 64881, 226319, 230025, 198061, 77627, 55598, 82309,
    64690, 35612, 120430, 82348, 38599, 10095, 309622, 261630, 65173, 65246, 147451, 293827, 3511,
    238292, 207437, 257607, 13416, 128320, 295108, 67881, 232916, 42841, 51610, 82659, 115424,
    287346, 202266, 106819, 59142, 198411, 99157, 149028, 337877, 193115, 111413, 263997, 234085,
    60672, 346996, 354521, 158411, 200583, 349241, 168968, 254974]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9098, 88372, 80196, 37833, 63115, 37662, 100695, 27614, 200161, 104149, 151941, 99556, 22682,
    235639, 9226, 146715, 203629, 279051, 395, 9532, 63437, 76004, 34442, 1014, 102539, 104407,
    53306, 34739, 203561, 76440, 143112, 134610, 10095, 23948, 64584, 10788, 64763, 232596, 65232,
    2757, 48730, 9683, 51654, 40413, 80318, 104942, 64690, 51015, 38599, 54006, 38458, 12054,
    164855, 65173, 65712, 247119, 12329, 28494, 2008, 257607, 235121, 223684, 32047, 110173,
    24609, 14757, 2966, 14817, 4857, 69342, 267016, 204134, 197073, 212354, 339981, 291717, 71295,
    303312, 233592, 258057, 245463, 346996, 158411, 200583, 96668, 287080, 46628, 254974, 19802,
    141683, 141740, 205845]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37183, 221774, 9098, 80196, 63115, 100695, 200163, 104149, 151941, 22682, 37662, 31033, 63189,
    99556, 28109, 50876, 203629, 279051, 235639, 9532, 63437, 104573, 10835, 102539, 64199,
    104407, 10681, 64290, 23948, 257551, 64584, 232596, 166757, 106712, 34442, 1014, 35612,
    120430, 23257, 76440, 143112, 64746, 10095, 54006, 102797, 3317, 2008, 293827, 257607, 2757,
    13416, 39491, 3662, 112709, 138212, 48730, 106229, 50467, 43628, 42841, 115424, 92471, 4857,
    69342, 197073, 149028, 337877, 158411, 46628, 332193]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [9082, 27471, 80192, 30943, 50685, 9098, 9128, 22345, 27498, 29852, 22378, 214792, 135, 83076,
    119899, 9226, 9238, 22631, 40330, 202227, 31054, 27662, 63319, 34880, 34847, 75919, 129420,
    34230, 33854, 34739, 34799, 219473, 63280, 27647, 22724, 27939, 9539, 28031, 55054, 103399,
    80393, 37894, 170300, 170318, 88684, 203561, 525, 226066, 31184, 33609, 127335, 22763, 170104,
    76004, 34442, 31228, 76028, 146715, 219515, 31141, 153550, 31439, 271067, 37884, 171012,
    31241, 226023, 103782, 81046, 173187, 56164, 22960, 40318, 34810, 145497, 34250, 82127, 86832,
    170385, 54006, 109715, 181368, 34896, 31509, 114099, 237265, 203583, 48336, 120283, 34522,
    290774, 31520, 202254, 51174, 52567, 89311, 38523, 64572, 252616, 31482, 64452, 86057, 10149,
    80743, 10656, 100798, 120220, 203629, 10738, 237880, 10652, 1399, 117835, 305252, 183515,
    314637, 41288, 196383, 41226, 12067, 203658, 144150, 12255, 211795, 250292, 171161, 288943,
    42109, 103521, 144240, 207122, 49951, 137553, 243352, 171303, 51272, 51900, 35977, 34346,
    112354, 88988, 42059, 220029, 131829, 247119, 1899, 41651, 65402, 76718, 2642, 130447, 226542,
    153760, 42202, 42222, 65953, 260807, 34544, 272338, 206392, 87240, 38019, 12447, 37345, 28826,
    28858, 242248, 165288, 146896, 56283, 134171, 147096, 144487, 203637, 25215, 144351, 29002,
    31903, 146976, 144951, 25274, 145843, 152912, 36196, 240817, 38857, 24532, 121564, 36213,
    11385, 258629, 42388, 136952, 130052, 144499, 14246, 13210, 201334, 128352, 215809, 226445,
    15402, 287323, 144794, 271191, 119171, 67862, 58987, 261508, 3951, 15483, 202693, 3960,
    119249, 211894, 78498, 243697, 13697, 33786, 203708, 48892, 305918, 173962, 200434, 127952,
    210144, 57607, 203855, 190065, 118924, 24367, 236210, 137478, 64945, 136603, 38674, 121203,
    12525, 90120, 237297, 109991, 145002, 105260, 90163, 29122, 13404, 144026, 148288, 14620,
    13467, 203161, 101779, 67905, 24609, 210213, 15456, 265318, 210237, 211911, 340116, 111347,
    42892, 24806, 42926, 78711, 29337, 202732, 39754, 210903, 153641, 25968, 23955, 11539, 36163,
    85623, 13178, 105159, 36250, 77522, 13305, 185652, 290605, 43353, 203418, 39501, 134268,
    201678, 32031, 122255, 14588, 185736, 226594, 32047, 29167, 263377, 243682, 42727, 121821,
    24729, 123079, 89855, 110305, 78690, 106754, 12892, 89873, 24970, 40575, 258747, 12585,
    200237, 144917, 14383, 210688, 33978, 3662, 38078, 171527, 32522, 25935, 203893, 349300,
    278868, 156793, 207592, 303935, 69201, 263511, 110398, 203967, 94378, 349323, 253543, 352998,
    139129, 203973, 207633, 203989, 227181, 253560, 350931, 235553, 263525, 204012, 330927,
    186429, 36544, 36563, 313848, 139338, 222744, 116025, 312699, 356622, 15960, 204089, 349361,
    107192, 237639, 216423, 312071, 197073, 302100, 279364, 184766, 259232, 291256, 363939,
    204266, 349415, 319387, 87857, 44348, 355532, 247703, 36604, 204316, 333031, 111410, 315400,
    193172, 94728, 198737, 29455, 357019, 171956, 17097, 331327, 202860, 32841, 204394, 204409,
    162616, 268091, 183395, 346301, 155413, 204441, 271537, 299754, 82890, 6311, 186968, 208441,
    254304, 45059, 6354, 45075, 45116, 149686, 344407, 204505, 88614, 193374, 204518, 322327,
    210413, 140265, 130634, 140303, 337090, 45244, 71569, 204592, 268418, 289562, 45455, 95543,
    311756, 349502, 87968, 30651, 172044, 167976, 140491, 359624, 7227, 346026, 178994, 240915,
    300337, 45706, 349518, 280596, 204700, 337572, 72222, 217671, 36767, 145424]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [351087, 275511, 289783, 204758, 349570, 18296, 39858, 262461, 46196, 168482, 204794, 46266,
    262849, 96007, 158150, 217860, 124598, 359538, 33027, 204819, 283635, 198892, 141020, 268937,
    150492, 204838, 204853, 179431, 314189, 204876, 249108, 204886, 179553, 310188, 204934, 73043,
    282103, 19008, 19040, 39951, 363311, 168655, 204975, 125221, 199158, 35189, 46599, 204977,
    199198, 203014, 205007, 315055, 283862, 298801, 144202, 46860, 130741, 303053, 322572, 34687,
    214339, 19578, 344920, 144662, 330343, 144218, 205103, 79725, 205104, 141485, 205125, 331716,
    125781, 134520, 125822, 229170, 292500, 19961, 275604, 150989, 36889, 20155, 155049, 97244,
    205222, 206680, 349719, 26995, 29632, 205269, 187917, 269475, 349742, 205338, 239654, 229387,
    182763, 205349, 36932, 335991, 117224, 239773, 74049, 325453, 20530, 180401, 97645, 349207,
    33386, 40086, 336616, 274712, 97752, 255386, 349752, 350728, 99890, 205484, 296827, 135874,
    208841, 21219, 199647, 234650, 205911, 345392, 264857, 205516, 361850, 108679, 200700, 205523,
    263069, 151451, 213440, 97918, 201221, 324649, 74649, 224772, 52429, 339605, 224166, 250728,
    129205, 304855, 299236, 266686, 342180, 353255, 21772, 246690, 286732, 265149, 49344, 29743,
    196169, 296379, 52484, 205584, 27356, 188514, 80138, 205621, 310874, 22083, 117736, 297537,
    142982, 205654, 22121, 344994, 173069, 275062]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [13, 75404, 40269, 257019, 246893, 82019, 34149, 75431, 75477, 37273, 63115, 34181, 35272, 123,
    91472, 63128, 63252, 27686, 145404, 111949, 127083, 38304, 153147, 86275, 196712, 201, 83162,
    88849, 9836, 33632, 118880, 111873, 246952, 103429, 86773, 34282, 89223, 33740, 33586, 154016,
    111538, 587, 35518, 181310, 134132, 10137, 31258, 76628, 31465, 22829, 83194, 262251, 214420,
    145361, 219928, 76823, 250418, 49872, 206013, 35842, 10774, 23550, 31325, 31107, 31802, 11046,
    27881, 10048, 83442, 134200, 231720, 172827, 163237, 63616, 31334, 104556, 63796, 64527,
    243052, 222260, 64322, 164632, 120372, 131687, 256279, 145918, 76787, 100922, 84079, 85895,
    76369, 89424, 64063, 99602, 11418, 226308, 65328, 12314, 120949, 152766, 163544, 137212,
    155275, 56044, 30063, 23127, 80812, 35867, 65248, 12112, 81155, 28204, 31865, 41626, 144175,
    173400, 267410, 144187, 173431, 304930, 51853, 2120, 159121, 186190, 148265, 78348, 86102,
    106291, 156245, 152160, 335488, 145037, 111342, 314754, 122519, 32538, 38134, 171621, 29317,
    138793, 181835, 87664, 64192, 65663, 170555, 185885, 12098, 98657, 258424, 65347, 38624,
    77393, 279744, 232797, 83704, 137797, 166203, 25439, 12542, 163582, 135026, 147831, 32294,
    122121, 67672, 67708, 66708, 134251, 14489, 37696, 190283, 110112, 98955, 34581, 58370,
    122328, 67820, 156232, 138653, 114596, 53181, 68051, 114722, 200415, 38095, 36440, 200949,
    156650, 24837, 100009, 4792, 48960, 259225, 107569, 110661, 79129, 167746, 278627, 254084,
    336261, 212422, 289125, 84721, 348130, 325756, 26394, 245043, 72296, 18222, 275716, 46219,
    145225, 217780, 228677, 18414, 212985, 342770, 363247, 155014, 315845, 73251, 49227, 73718]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [75450, 88, 22398, 114049, 27590, 258494, 50779, 80345, 82150, 30997, 55079, 131640, 225997,
    9978, 91768, 119886, 197617, 120139, 131069, 214963, 112306, 80506, 119701, 83485, 64912,
    103827, 65822, 93233, 24856, 263460, 353, 102539, 34326, 120470, 127573, 86704, 287256, 93599,
    192084, 65797, 128104, 147189, 191890, 153783, 203357, 206639, 25711, 165691, 145564, 137898,
    67162, 122550, 13961, 159659, 225953, 149356, 337047, 17570, 88014, 84864, 292316, 336596,
    262113]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [9106, 75450, 40840, 22467, 224836, 258494, 82148, 27590, 75644, 225997, 52543, 282391, 119886,
    50779, 197617, 91768, 37615, 38547, 40806, 119831, 28112, 80506, 192105, 214963, 82309, 23380,
    76447, 48275, 119701, 49622, 89485, 192084, 98843, 65797, 37908, 131526, 147189, 37920, 32358,
    206639, 122366, 41845, 210006, 154377, 24856, 106640, 13961, 159288, 159659, 211162, 329378,
    149306, 149356, 333418, 320913, 285975, 88014, 84864]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [75450, 88, 63096, 22398, 22467, 114049, 75495, 224836, 258494, 27590, 82150, 29911, 225997,
    131640, 203549, 38547, 9978, 120139, 131069, 206915, 13013, 119886, 22787, 143017, 55341,
    197617, 102539, 41210, 153553, 86704, 103827, 54440, 214963, 109979, 34326, 120470, 64257,
    127573, 89485, 287256, 77294, 65797, 147189, 37920, 153783, 81409, 32358, 206639, 122366,
    41845, 137898, 173901, 122550, 114894, 12878, 350064, 139619, 17570, 208513, 270698, 327222,
    88014, 292316, 293460, 262113, 187869]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [9106, 40840, 170068, 114049, 22467, 224836, 136882, 22398, 30997, 29911, 40806, 258497, 9978,
    75644, 206915, 37615, 38547, 27590, 197616, 28112, 54440, 91456, 119831, 22787, 9683, 10096,
    200161, 41210, 23948, 185156, 11616, 144715, 93233, 263460, 66413, 48275, 353, 102539, 10073,
    50421, 64257, 153553, 170408, 192084, 37920, 153783, 161691, 67928, 206639, 41845, 106640,
    294889, 159288, 105852, 278765, 167184, 225953, 300895, 149356, 17570, 320913, 30612, 327222,
    135707, 282075, 292316, 293460, 262113, 187869]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [37183, 13, 246893, 82019, 37193, 75404, 75479, 40840, 123, 37273, 63115, 34181, 75544, 37833,
    27686, 119831, 91440, 224836, 91456, 99556, 22787, 33740, 88849, 118880, 282391, 258497,
    86275, 50833, 22485, 63437, 37615, 38547, 80504, 145400, 127083, 34282, 206048, 40413, 214371,
    206087, 33632, 103388, 246952, 86775, 63297, 131687, 92197, 75644, 235933, 49872, 50421,
    206304, 27881, 155275, 304930, 92236, 27733, 88924, 41210, 287341, 87141, 190126, 38638,
    67928, 114596, 68055, 36440, 38132, 48968, 84043, 10005, 38599, 35891, 137663, 28840, 146996,
    37920, 2120, 144715, 147831, 290867, 86347, 134251, 37696, 183303, 148265, 122330, 57436,
    166321, 156232, 205680, 132050, 206454, 86102, 106291, 138653, 41845, 66173, 278610, 118938,
    89043, 156650, 32538, 171621, 106640, 294889, 99018, 181835, 93404, 14092, 130136, 105852,
    113063, 209459, 167184, 329378, 201833, 263921, 70491, 139795, 70524, 272627, 291462, 18661,
    135707, 18759, 349921, 72854, 282002, 18927, 201365, 351134, 310807, 349291, 277349, 134493,
    73718]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [34149, 257019, 40785, 91472, 34213, 35272, 153147, 201, 63252, 119701, 31258, 119886, 258494,
    145361, 63616, 82309, 10774, 22829, 83221, 250418, 206013, 35842, 23550, 172827, 37908, 89223,
    262251, 137212, 173431, 52543, 243057, 23380, 76628, 80812, 64063, 99602, 49622, 65248, 77393,
    232797, 131526, 147189, 152160, 154377, 122519, 67174, 303633, 309393, 152265, 24856, 114928,
    265308, 87664, 211162, 193076, 44467, 79129, 167746, 278627]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [230804, 54786, 37306, 67, 40785, 49497, 109568, 27952, 50229, 235649, 119701, 63616, 37908,
    9683, 83221, 200161, 3560, 89223, 52543, 23908, 56187, 65938, 243057, 41237, 23380, 41192,
    64063, 77249, 159400, 81147, 159118, 53367, 305280, 114527, 4513, 94202, 128517, 200949,
    309393, 24821, 114928, 106854, 263844, 225958, 210659, 266450, 216924, 278627, 287036, 269406]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [201, 40269, 22394, 35272, 185, 27952, 153147, 23113, 23013, 102343, 29911, 37244, 83194, 10774,
    33586, 63616, 76628, 63128, 219454, 9683, 35842, 23550, 219410, 200161, 262251, 31802, 31334,
    23948, 31499, 37908, 232797, 27590, 89223, 35518, 10048, 54440, 215902, 206639, 25898, 136882,
    137212, 1422, 243052, 64063, 99602, 170408, 65663, 173431, 83704, 51853, 305280, 161691, 4513,
    323613, 24821, 263460, 87664, 159288, 32118, 28688, 14154, 107569, 79129, 278627, 282075,
    96811, 265586, 141281, 262113, 8967]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [230804, 37306, 67, 22394, 27952, 49497, 185, 153147, 257835, 23113, 37244, 162339, 10774,
    63128, 235649, 219454, 120590, 76321, 35842, 23550, 242685, 9683, 200161, 809, 111538, 50243,
    98543, 52965, 23948, 64063, 25898, 30310, 219410, 136882, 35518, 41237, 41192, 10505, 35867,
    170408, 12054, 65638, 131526, 305280, 235799, 152160, 68223, 14940, 309393, 24821, 114928,
    159288, 32118, 28688, 347683, 212096, 263719, 225958, 282075]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13, 75404, 40269, 63096, 9106, 75431, 75479, 63115, 88, 34181, 35272, 22398, 75495, 22467,
    102343, 29911, 9212, 185, 170068, 63128, 27590, 136882, 244, 201, 114049, 143017, 27686,
    22682, 219454, 353, 127083, 33632, 9296, 23113, 38304, 158983, 9978, 197616, 181310, 262251,
    235933, 22787, 258497, 9804, 23013, 34282, 164435, 10096, 10048, 9683, 102539, 85891, 104556,
    111873, 33586, 63616, 27881, 155275, 38547, 89554, 31334, 164205, 23550, 172827, 33740,
    260689, 120590, 41210, 30063, 10073, 34464, 64382, 10774, 137212, 76369, 35842, 185156,
    153553, 127573, 51853, 31133, 9440, 31802, 1420, 63796, 23948, 243052, 34499, 64257, 31465,
    287256, 145918, 121042, 232164, 181723, 186190, 159442, 263460, 23235, 84079, 87102, 80808,
    10572, 222260, 170555, 147225, 226308, 173400, 152766, 11616, 190126, 38624, 144187, 232797,
    28528, 76967, 37920, 92236, 54440, 2120, 305280, 122366, 335488, 41845, 137898, 148305,
    225170, 294893, 105852, 84043, 14154, 12960, 153576, 241659, 276280, 28204, 13013, 41626,
    12312, 267410, 261633, 230036, 25439, 12560, 58043, 40501, 122121, 128261, 35407, 81409,
    14489, 161691, 110112, 4544, 78348, 122328, 122387, 145037, 114722, 191739, 81465, 186067,
    32556, 12874, 159288, 24208, 243991, 335511, 144586, 115837, 244044, 32640, 358832, 307654,
    160989, 32682, 204041, 32729, 259225, 174270, 107569, 227821, 300895, 350135, 278627, 299676,
    152354, 17732, 217342, 327222, 324870, 46219, 217780, 124519, 338298, 311576, 334536, 324704,
    282075, 141281, 264527, 141296, 230350, 292316, 293460, 19632, 206132, 73718, 262113, 187869,
    8967]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [257019, 246893, 40840, 34149, 37273, 143033, 249186, 55341, 127240, 76628, 86773, 203549,
    111949, 86275, 173431, 89223, 225997, 154016, 136913, 206013, 85911, 197632, 144745, 65663,
    54086, 1996, 82420, 151982, 33536, 31107, 49872, 89424, 34326, 31370, 120372, 77294, 65328,
    144175, 279744, 83704, 137797, 67708, 153783, 37696, 34581, 58547, 36440, 53005, 111714,
    350064, 212422, 26394, 124257, 124298, 49227]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37183, 246893, 40840, 27448, 34149, 224836, 40921, 119831, 22485, 75636, 118880, 37273, 145400,
    246952, 86275, 154016, 131687, 31499, 9395, 117778, 281747, 37615, 89424, 64063, 206087,
    89223, 37251, 250418, 173431, 279744, 151982, 137797, 263371, 86347, 37696, 34581, 58547,
    133789, 93233, 36440, 156650, 158837]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [40840, 27448, 34149, 40921, 127240, 143033, 249186, 55341, 22485, 9395, 203549, 49538, 83195,
    38604, 75777, 23285, 109979, 309379, 11056, 315102, 35029, 31107, 117778, 281747, 154016,
    38561, 85911, 31370, 54086, 1996, 82420, 151982, 263371, 15433, 156526, 33536, 10995, 89424,
    34326, 144745, 131149, 120372, 33705, 144175, 152050, 131115, 137743, 39017, 67704, 135240,
    176988, 58547, 201406, 121918, 77111, 111714, 276721, 39775, 217280, 317672, 18741, 158837]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [37183, 40840, 27448, 80338, 127240, 40921, 37273, 249186, 119831, 22485, 75636, 83195, 214968,
    49538, 317406, 38561, 37615, 31499, 151982, 75451, 9395, 117778, 281747, 104532, 315102,
    206087, 31370, 89141, 114356, 82420, 99645, 37251, 27952, 164347, 52965, 89687, 263371, 86347,
    37696, 15433, 323613, 24821, 18741, 158837]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [37183, 27448, 37193, 75479, 63115, 37273, 35272, 22394, 80338, 9157, 40840, 27590, 63128,
    102343, 224836, 9212, 136882, 153147, 119831, 185, 29911, 75636, 151905, 100680, 219410,
    27686, 91412, 30973, 27952, 235933, 22682, 235649, 145400, 34282, 219454, 40921, 206998,
    22787, 35536, 158983, 23113, 9638, 88396, 22485, 127083, 37244, 9625, 9813, 317406, 31802,
    117778, 9683, 85891, 38547, 111538, 200161, 50833, 10774, 23550, 31327, 258497, 35518, 51113,
    37615, 131687, 31388, 100971, 87102, 10048, 164205, 35842, 206087, 111084, 27614, 28714,
    120590, 52965, 813, 161566, 23948, 89141, 10505, 31499, 29997, 23078, 35882, 12054, 11398,
    27881, 23055, 131127, 120555, 41150, 55387, 98638, 282536, 147225, 82632, 270301, 30262,
    109821, 12528, 12560, 32292, 159121, 9440, 37251, 281747, 41192, 102539, 48320, 49872, 10572,
    247291, 11200, 144187, 151982, 191677, 191841, 54440, 2120, 11792, 250814, 121543, 205677,
    29075, 13091, 200859, 232692, 12511, 104899, 105993, 144715, 58043, 66064, 13251, 305280,
    190283, 14556, 36380, 57436, 41845, 12687, 24821, 24837, 25898, 105852, 207370, 113063, 84079,
    31401, 170408, 287256, 51751, 276280, 190126, 28528, 109794, 176423, 25535, 15286, 112561,
    163582, 147831, 112446, 302593, 198202, 86347, 243538, 36307, 14489, 37696, 161691, 66140,
    185778, 58370, 112694, 258798, 166321, 68055, 323613, 148305, 14940, 256952, 38132, 24876,
    106609, 32556, 225170, 152285, 294893, 35029, 12874, 68840, 36487, 159288, 32118, 54674,
    77111, 84043, 14154, 12960, 77921, 236112, 26009, 262742, 348557, 303919, 69015, 69026,
    311935, 285341, 243991, 198385, 32682, 237381, 139550, 178107, 44186, 212136, 329378, 70491,
    113249, 70524, 17061, 203388, 293676, 311576, 135707, 362835, 324704, 231570, 358576, 347603,
    20063, 20175, 62054, 352911, 354194, 321224, 218852, 36979, 235601, 74321, 348957, 34105,
    21068, 288641, 62552, 237582, 37077, 261224, 88199, 126377, 301492, 357450, 21301, 151533,
    318447, 336061, 344767, 47898, 181208, 188465, 206719, 29756, 203190, 314942, 355980, 336653]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [13, 40269, 246893, 75404, 37833, 99556, 23013, 262251, 118880, 63616, 114049, 9804, 34181,
    30997, 33632, 246952, 137212, 243052, 9395, 33586, 160526, 99602, 206304, 38624, 232797,
    92236, 33740, 23235, 1420, 31334, 50421, 11418, 53367, 51853, 25439, 40501, 128261, 4513,
    206454, 137898, 156650, 32538, 159834, 282002, 141281]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13, 221774, 82019, 67, 37833, 230804, 37306, 34183, 99556, 129885, 75451, 206304, 10928,
    152848, 10995, 246952, 83162, 99645, 50243, 40413, 64639, 98543, 35867, 104556, 170525, 1742,
    49930, 153483, 40503, 235799, 112709, 122330, 206454, 137898, 209404, 353016, 212096, 263719,
    160292, 282002]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13, 40269, 75495, 63096, 88, 75451, 23013, 143017, 114049, 257835, 34183, 9804, 214968, 153553,
    9395, 33586, 137212, 170525, 315102, 99645, 164435, 38561, 31334, 41397, 11084, 114356, 38624,
    92236, 40503, 353, 1420, 10073, 100247, 76414, 10995, 243052, 275115, 170555, 226308, 200829,
    51853, 25439, 76747, 89687, 81409, 14505, 4544, 122328, 3893, 106280, 137898, 115425, 35016,
    243828, 52995, 192224, 174270, 18741, 130708, 179664, 361156, 141281]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [221774, 22304, 67, 37833, 22299, 82019, 63096, 230804, 22562, 37306, 75451, 75495, 22924,
    129885, 99556, 83162, 99645, 40413, 234857, 82084, 243052, 43264, 38561, 64199, 10928, 28841,
    82420, 215373, 235799, 137898, 35016, 27733, 23381, 76136, 114356, 41701, 112191, 77441,
    112209, 186056, 112709, 122328, 51562, 57513, 130708, 141281, 310318, 37065, 21274, 47802]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [37183, 82019, 37193, 22299, 261383, 27471, 230804, 63115, 37833, 37273, 67, 37306, 29852,
    49497, 48154, 129885, 137137, 99556, 27686, 235639, 75594, 151905, 83106, 206, 9532, 85425,
    37662, 38300, 235649, 145400, 22485, 219454, 34739, 86275, 129412, 37261, 127198, 91412,
    236173, 200161, 152848, 88396, 34442, 41006, 37580, 215024, 48298, 257835, 41011, 50876,
    63437, 9683, 37244, 197616, 317406, 50243, 31241, 279051, 302532, 37977, 23948, 51050, 203629,
    10730, 104298, 31534, 75644, 206304, 76289, 305252, 28159, 243057, 37601, 48275, 27733, 98543,
    28737, 85891, 87102, 48334, 114099, 252616, 183515, 184853, 129959, 51654, 109715, 102539,
    234878, 155275, 170300, 41192, 170385, 40413, 51695, 10555, 48394, 54006, 49872, 51113, 23257,
    114174, 143112, 23928, 41237, 81046, 48505, 35717, 117954, 31877, 48640, 29020, 159118, 65957,
    136962, 100971, 52965, 197776, 35867, 35891, 12054, 98773, 238274, 325885, 104830, 92609,
    118030, 190126, 65827, 30378, 11200, 103541, 30244, 197865, 56532, 48672, 197705, 109827,
    86410, 87240, 105051, 28248, 250814, 121543, 171303, 166276, 51900, 35979, 197795, 88975,
    104981, 197724, 2008, 197941, 197814, 322980, 120850, 49930, 197957, 235685, 56420, 318226,
    185293, 200194, 197765, 135003, 57896, 131515, 114240, 205667, 53382, 42341, 48565, 314815,
    303848, 197747, 176423, 112191, 38019, 111183, 197878, 56635, 92840, 33952, 37696, 190283,
    209309, 39491, 3662, 144531, 57436, 48730, 52613, 197894, 94202, 57443, 112736, 50467, 223630,
    205680, 215556, 152160, 147636, 261508, 93966, 15456, 51562, 14898, 215934, 24804, 24821,
    134685, 24876, 114236, 197910, 67624, 105039, 28280, 184193, 30262, 109821, 43323, 261906,
    39446, 51945, 222452, 235799, 43812, 99778, 87498, 106144, 110156, 114545, 87516, 87083,
    238119, 106214, 170781, 49699, 235812, 43541, 138653, 57513, 3943, 68055, 210881, 290689,
    4092, 198019, 43628, 138972, 198329, 111347, 165819, 39096, 30275, 34406, 195406, 285217,
    257405, 192375, 198104, 105842, 166189, 173803, 156570, 25455, 32275, 105963, 67633, 119136,
    181701, 209267, 15286, 144715, 145000, 77532, 13349, 267482, 37692, 103630, 66140, 48782,
    42635, 198288, 132117, 210237, 128517, 38909, 83953, 43613, 243697, 166429, 13697, 110258,
    278610, 297649, 52073, 87632, 82682, 198079, 152265, 28668, 78690, 100074, 132568, 166628,
    93406, 300250, 118950, 186098, 15111, 99039, 14042, 39713, 162574, 49954, 50039, 100080, 4779,
    315151, 210144, 207370, 115610, 52633, 48960, 30310, 165128, 93470, 28692, 84043, 48992,
    77921, 113063, 14185, 209404, 253604, 198399, 111221, 69462, 346725, 184317, 116143, 197073,
    69841, 85756, 154600, 198515, 350075, 279364, 244327, 116410, 364350, 262397, 263719, 294943,
    244408, 329378, 183988, 178235, 297966, 210323, 294059, 263810, 319399, 334736, 225958,
    210659, 348663, 208112, 198682, 251947, 110641, 273313, 198716, 332013, 315380, 348000,
    113249, 49135, 301976, 162871, 193198, 363706, 184417, 247779, 197326, 162094, 251259, 291462,
    198774, 259357, 297570, 117001, 5912, 190591, 217000, 292084, 198821, 206041, 18601, 135672,
    198869, 18661, 198892, 135707, 124837, 337244, 212868, 234091, 124957, 18805, 198917, 348807,
    343397, 248312, 200571, 199007, 61160, 19130, 199050, 228882, 232454, 199061, 348846, 52307,
    200606, 168578, 205961, 172204, 199113, 310807, 168655, 19240, 199158, 254891, 125240, 264475,
    46628, 330717, 199184, 158516, 8379, 267146, 36852, 8429, 19756, 189677, 30741, 252414]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [52364, 305686, 47034, 305865, 282707, 145311, 281581, 134520, 286384, 150974, 331746, 205181,
    334326, 333466, 36889, 205193, 239603, 229200, 303356, 205845, 237829, 284134, 97303, 338400,
    315932, 29632, 201124, 74176, 40076, 199452, 210559, 213388, 274712, 199499, 108314, 250121,
    251471, 199516, 199525, 288641, 199562, 287055, 199574, 199593, 237588, 21100, 35236, 169495,
    315985, 50101, 301467, 30808, 317259, 199664, 110940, 327042, 47629, 136004, 108888, 199820,
    199882, 199913, 199929, 316971, 75015, 143981, 348989, 102146, 199989, 252256, 331200, 200028,
    29707, 200037, 88303, 200048, 342702]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [54786, 9098, 80192, 9128, 34183, 22378, 158850, 83076, 40785, 91456, 119831, 22498, 40330,
    52543, 40840, 27952, 235933, 50213, 34226, 22924, 91440, 114058, 31054, 143045, 55054, 27647,
    27614, 63297, 9937, 98417, 525, 202442, 22682, 27662, 22724, 63450, 31439, 63890, 100798,
    83162, 226087, 10005, 91683, 31517, 202254, 63319, 50229, 76004, 104283, 196383, 258497, 1014,
    1467, 38599, 56187, 164205, 225698, 86775, 82348, 786, 10788, 50304, 83221, 1006, 86832,
    202463, 287341, 51465, 28271, 50390, 28301, 2132, 171012, 50287, 64639, 30196, 88931, 23908,
    238040, 247291, 237286, 128093, 92188, 153756, 53396, 98736, 177343, 48761, 86326, 1537,
    91678, 131127, 88924, 76112, 80625, 42022, 118924, 226286, 76904, 81276, 219796, 29039, 42202,
    206376, 109794, 202501, 122203, 58222, 211075, 276396, 262589, 114568, 29167, 106291, 87571,
    121821, 308865, 200419, 284872, 24837, 38132, 170942, 106640, 93346, 86449, 114928, 174029,
    202629, 14092, 76321, 77249, 65712, 210059, 153760, 260807, 64945, 24532, 275345, 266398,
    250482, 111676, 13292, 138085, 106062, 77548, 85475, 105304, 114527, 119162, 2757, 31776,
    134268, 32031, 122273, 183303, 78348, 88515, 185778, 276504, 202672, 156232, 115279, 14757,
    4045, 206470, 147421, 105628, 48892, 89030, 29310, 32522, 77709, 143413, 48633, 272935,
    202732, 78755, 24922, 213774, 155988, 30546, 39754, 271236, 210901, 93443, 153641, 271345,
    116096, 224120, 202787, 276641, 201817, 118603, 252493, 349143, 193019, 214154, 201833,
    330507, 266185, 94728, 201068, 200463, 17097, 202860, 17143, 124646, 96060, 150492, 362835,
    179431, 310161, 18817, 353316, 354487, 160292, 72856, 201365, 351134, 96544, 19022, 19146,
    8283, 96679, 287080, 201973, 283862, 125610, 96940, 141485, 125629, 172344, 19802, 205137,
    134489, 162307, 305707, 290103, 172424, 88080, 361050, 50073, 206680, 305964, 231090, 349207,
    37036, 142148, 206560, 108326, 304801, 288593, 108385, 250174, 202053, 169469, 242578, 282372,
    50533, 301492, 345406, 308481, 213440, 201242, 213522, 201263, 310719, 345433, 313559, 288886,
    88234, 299269, 80055, 278657, 333535, 52691, 265215, 75105, 175262]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [13, 30943, 75404, 27443, 50685, 27498, 9226, 75479, 9238, 75544, 109568, 103766, 49598, 219515,
    31006, 119709, 48172, 75654, 237880, 119899, 103399, 10656, 52567, 23234, 83442, 203609,
    146879, 65938, 27708, 103388, 28031, 27631, 80393, 82367, 130447, 3560, 272338, 36440, 146715,
    164436, 85861, 104967, 1229, 51174, 10095, 117835, 214371, 120227, 159357, 261726, 304930,
    14399, 210688, 13404, 189137, 119171, 207471, 43847, 32047, 54112, 86102, 200288, 48601,
    89043, 89855, 309393, 4213, 40561, 186395, 267016, 36544, 295244, 100501, 5992, 200501,
    349921, 7912, 96908, 141740, 206666]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [13, 30943, 27443, 50684, 91368, 63128, 49457, 38283, 75544, 100678, 9226, 100726, 109568,
    29861, 151941, 49598, 103766, 119709, 170006, 219515, 31006, 170119, 203609, 10928, 146715,
    82367, 221476, 56069, 112125, 82525, 3560, 160920, 55727, 10095, 101462, 65938, 257607, 36440,
    27708, 50995, 85861, 104967, 1229, 76229, 51015, 38738, 214371, 82191, 159357, 114367, 100977,
    232596, 261726, 30406, 93690, 39387, 13325, 14385, 138163, 43847, 32047, 54112, 48601, 2966,
    93996, 309393, 170889, 35016, 243828, 112487, 106714, 122769, 115483, 13954, 66399, 40561,
    69342, 339831, 294913, 325986, 208090, 227617, 196309, 107687, 302954, 212919, 346996, 96591,
    39951, 277268, 264431, 19350, 141740, 333166, 141814]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13, 221774, 30943, 50685, 214792, 63128, 22345, 48189, 185, 9238, 135, 9226, 22394, 22787,
    75544, 48172, 136882, 31188, 103782, 10656, 52567, 41226, 10928, 237880, 119899, 9481, 28031,
    30150, 30160, 809, 203583, 226260, 203658, 130447, 42222, 272338, 42926, 243828, 25898,
    146715, 50995, 131714, 80393, 37894, 103518, 82367, 41210, 88684, 170408, 1742, 232658, 92659,
    42059, 50433, 30406, 105993, 305280, 43807, 189137, 138722, 200949, 35016, 36544, 294913,
    70491, 7912, 96591, 39951, 277268, 33061, 96726, 125221, 46677]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [221774, 30943, 75451, 49457, 164271, 214792, 63128, 48189, 91368, 109568, 38283, 49598, 100695,
    9317, 136882, 85374, 98395, 29888, 48172, 31006, 9481, 119899, 31184, 91619, 10656, 10928,
    50323, 102343, 185, 48211, 103766, 237880, 27708, 50995, 30150, 30160, 64199, 112125, 76513,
    10534, 51272, 25898, 160920, 10095, 314637, 82525, 130447, 138163, 138212, 115483, 131714,
    80393, 1399, 76229, 76440, 56044, 41210, 76136, 104573, 203583, 92659, 42059, 30394, 30406,
    33726, 200826, 65449, 92807, 121080, 57064, 258561, 100043, 114462, 243538, 14385, 33978,
    43807, 189137, 287323, 54112, 203161, 101775, 122999, 14687, 202537, 114642, 35016, 106609,
    105775, 171709, 36544, 285630, 294913, 202190, 82789, 183449, 196685, 7912, 96591, 46504,
    277268, 284375, 287035, 235601, 208793, 304855, 52446]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [221774, 50684, 54786, 9098, 80196, 75451, 49457, 91368, 91456, 40785, 100695, 50213, 40840,
    27708, 224046, 50740, 49505, 52543, 109568, 75840, 31006, 91440, 49598, 38283, 22924, 31020,
    29888, 27952, 22682, 151941, 143032, 83181, 226087, 133630, 63450, 76004, 103766, 85374,
    111857, 257202, 27614, 9442, 10928, 202254, 83221, 144737, 201542, 80589, 119709, 104227,
    100809, 1655, 170209, 50323, 1014, 51285, 2132, 134148, 1467, 64584, 196383, 104942, 23381,
    55760, 23908, 10095, 109695, 112125, 35619, 225698, 50995, 136201, 104396, 80491, 101409,
    77193, 76321, 219697, 10835, 64199, 30196, 10283, 76136, 104573, 112101, 202572, 201621,
    24478, 11794, 43215, 50390, 28293, 231214, 53397, 262692, 115483, 55598, 27874, 50287, 76229,
    30160, 56683, 88920, 76440, 76112, 88939, 82525, 37349, 114367, 2268, 118924, 184151, 266039,
    68495, 30406, 33726, 42182, 11764, 11934, 258561, 177310, 122203, 257607, 39425, 110052,
    232724, 138163, 106138, 211075, 276396, 138212, 36380, 101775, 265394, 176983, 220220, 51610,
    77709, 106640, 171709, 160920, 1537, 55706, 63766, 104967, 10437, 202463, 80625, 287341,
    207036, 226286, 92659, 3317, 210059, 76904, 200826, 65449, 92805, 51254, 121080, 166203,
    57064, 215373, 43264, 109878, 93690, 102716, 111676, 13292, 257858, 200229, 106062, 77548,
    85475, 51912, 119162, 203145, 42451, 66860, 232717, 2757, 128308, 134258, 32031, 122273,
    43473, 78348, 88515, 83880, 295107, 54112, 220179, 156232, 203350, 24609, 115279, 14687,
    52836, 93221, 122388, 114642, 2966, 106428, 14817, 119276, 202704, 232958, 105628, 81477,
    165048, 284872, 38134, 67291, 35016, 86449, 106714, 105775, 114928, 69342, 271345, 107100,
    43990, 116096, 201817, 252493, 337806, 202190, 212299, 135655, 201872, 60491, 18738, 96236,
    18817, 310631, 200550, 346996, 350523, 234155, 298603, 158411, 201952, 287080, 264451, 201973,
    306818, 158562, 96940, 125629, 332193, 162307, 287035, 172424, 88080, 62365, 205400, 202006,
    311860, 208793, 202047, 304801, 288593, 351679, 85817, 242578, 301492, 62718, 52438, 299269,
    255962, 219263, 52691]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [27443, 34183, 9128, 63126, 63189, 246909, 202227, 98417, 91619, 100726, 119831, 63336, 27647,
    170006, 256852, 55917, 86775, 1006, 37901, 38599, 56187, 82191, 51465, 63297, 137240, 188617,
    64690, 100826, 221476, 83442, 64727, 101462, 81276, 249335, 3560, 121999, 48601, 122769,
    55727, 55776, 87126, 336800, 166757, 336785, 11901, 42333, 24532, 42358, 316760, 250482,
    13325, 183303, 98736, 177343, 110181, 29167, 14757, 211994, 200419, 93996, 48893, 89863,
    143413, 112487, 48633, 94728, 72703, 83005, 245463, 308269, 305707, 270852, 99882, 99450,
    142195, 108385, 142265, 169469, 296273]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [27443, 9128, 27918, 63153, 27783, 31033, 102343, 63189, 98417, 246909, 202227, 63724, 285,
    50803, 256852, 188593, 10203, 100726, 137240, 173, 80254, 86775, 63336, 188617, 131714, 37901,
    82191, 132408, 63297, 82306, 55917, 64690, 55776, 89550, 35612, 100826, 221476, 91741, 214371,
    35704, 112038, 104309, 101462, 314640, 3560, 41710, 114323, 115424, 104149, 103499, 55727,
    49658, 120430, 38738, 54578, 87126, 49615, 311037, 164871, 336800, 82436, 241270, 166757,
    336785, 101601, 316760, 115081, 13325, 183303, 119171, 211329, 84241, 110181, 48601, 68658,
    24088, 171551, 93996, 48893, 89863, 106609, 122769, 223821, 337877, 72703, 309507, 270852,
    99882, 99450, 142195, 296240, 142265]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [34183, 63, 9128, 63128, 9317, 34226, 102343, 173, 119899, 104201, 98417, 119831, 27647, 170006,
    55727, 86775, 30150, 51223, 51465, 25898, 31274, 188617, 131714, 82306, 41173, 249335, 33978,
    112709, 68658, 63319, 22724, 63297, 1006, 49658, 64639, 56187, 786, 159006, 247291, 81276,
    128093, 316760, 284204, 243538, 14385, 105331, 287323, 177343, 29167, 14757, 200419, 48892,
    143413, 106609, 36544, 216423, 214154, 94728, 124646, 158176, 362835, 245463, 7912, 96679,
    19350, 284375, 309507, 145478, 305707, 20111, 235601, 37036, 108355, 102319, 194734, 108787,
    355860, 188360, 293028]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [63, 27918, 102343, 266, 9317, 98400, 119899, 246909, 50803, 104201, 119831, 933, 173, 104149,
    137240, 10013, 55727, 80254, 27647, 351, 170006, 31274, 188617, 37901, 30150, 89329, 1309,
    54578, 104309, 51223, 51465, 25896, 131714, 1006, 82306, 35612, 221476, 91741, 35704, 91833,
    41173, 302232, 249335, 33978, 112709, 231799, 68658, 103499, 55917, 49658, 120430, 99697,
    1450, 111142, 170525, 56187, 159006, 82503, 87126, 164871, 336800, 81276, 101601, 316760,
    284204, 115081, 58327, 84241, 110181, 28310, 200419, 93996, 48893, 309393, 106609, 107394,
    198668, 315689, 46364, 242538, 96679, 19350, 309507, 258341, 145478, 20111, 270852, 20757,
    102319, 296240, 142265, 194734, 278338, 108787, 52462, 322742]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [221774, 22304, 27448, 9098, 80196, 30943, 35272, 75451, 9128, 22394, 214792, 63128, 22370,
    98395, 48189, 222126, 185, 48211, 136882, 40840, 27952, 48172, 48250, 99645, 30973, 102343,
    119899, 38283, 22498, 22787, 9481, 119831, 34226, 22924, 29888, 242685, 276150, 35536, 206998,
    27614, 27647, 143045, 31188, 64199, 10656, 10928, 234857, 232517, 9440, 23113, 202254, 117797,
    263216, 31517, 22986, 22724, 1014, 48361, 30150, 164205, 161566, 29997, 22656, 104573, 225698,
    76004, 50995, 80393, 23351, 30160, 809, 247291, 191677, 11794, 28293, 200859, 36213, 43264,
    51272, 131714, 23381, 76136, 170525, 786, 287341, 118924, 130447, 30406, 25291, 153760, 42202,
    28528, 51465, 41701, 82632, 242289, 137553, 42426, 122203, 43807, 186056, 138548, 112709,
    177343, 36380, 14687, 24837, 42926, 25898, 76321, 82348, 160596, 1742, 37349, 65712, 210059,
    50437, 30111, 25274, 42222, 78169, 230036, 43215, 11934, 215373, 243538, 14385, 110052, 2757,
    134268, 189137, 258798, 166321, 29167, 48620, 211911, 200398, 14817, 138722, 48892, 38132,
    143413, 35016, 106609, 225170, 93346, 112487, 105775, 115483, 36544, 36563, 15903, 237381,
    216423, 181999, 294913, 107394, 36604, 94728, 344325, 277268, 284375, 46677, 283862, 141485,
    310318, 229153, 134489, 125700, 20757, 235601, 37036, 74321, 20970, 37065, 301492, 345392,
    241506, 219028, 201221, 201242, 364051, 342660, 201263, 304855, 47802, 188360, 113622, 47898,
    181208, 265215, 336072, 47942, 319948]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [34183, 164286, 22345, 83076, 40921, 9212, 9226, 37894, 9238, 271067, 31327, 63450, 63890, 1467,
    35702, 83162, 23550, 28031, 31439, 64639, 38599, 88684, 52567, 196383, 226260, 206392, 185368,
    232692, 67862, 35518, 86326, 120590, 50287, 170318, 170408, 232658, 144179, 13055, 148288,
    211075, 202704, 68223, 190312, 173962, 201817, 111410, 70491, 160292, 324704, 39951, 33061,
    255386, 99890, 213440]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [54786, 34183, 266, 100695, 85374, 91368, 82306, 103766, 28030, 1467, 63450, 31439, 219585,
    50323, 35514, 50287, 38599, 10095, 52567, 196383, 121080, 206392, 50390, 258561, 211075,
    48761, 85687, 86326, 219796, 101218, 53397, 122273, 78348, 201382, 202704, 284872, 106640,
    86449, 114928, 351702, 96940, 287035, 349207, 208793, 102319, 242578, 201452]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [164286, 22345, 40921, 9212, 9226, 9238, 271067, 37894, 219410, 31327, 158983, 82306, 37865,
    35702, 23550, 82084, 137183, 120590, 336811, 35776, 83162, 28031, 31439, 48437, 134914, 38561,
    38599, 88684, 83383, 196383, 151982, 30454, 48544, 206392, 232692, 190312, 35518, 52567,
    170408, 23955, 42138, 144179, 13055, 121080, 101218, 112295, 13423, 43459, 148288, 3726,
    173962, 110295, 111410, 324704, 39951, 351702, 20076, 20825, 255386, 21274, 213440, 47785,
    336061]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [164286, 266, 29885, 40921, 100695, 271067, 85374, 104201, 158983, 82306, 9212, 63450, 22841,
    219585, 35702, 82084, 55598, 38561, 83383, 231214, 232692, 35514, 28030, 48437, 134914,
    120590, 48378, 52567, 23550, 164931, 48544, 206392, 258561, 85687, 262692, 50287, 1450, 10095,
    23955, 12067, 336811, 37907, 13055, 121080, 101218, 130037, 53397, 112295, 13423, 43459,
    216182, 68658, 165048, 86449, 107100, 324704, 338899, 33061, 351702, 20076, 47599, 21274,
    40163, 47785]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [221774, 50684, 80196, 63, 35272, 75451, 49457, 214792, 29885, 9170, 91368, 40864, 50719,
    100695, 40840, 173, 50752, 185, 102343, 119899, 91440, 266, 119831, 49505, 27952, 50740,
    38283, 22924, 49598, 34226, 9317, 104201, 143032, 29888, 151941, 200179, 85374, 226087,
    262252, 145497, 27647, 242685, 103766, 9440, 63450, 83181, 134914, 257202, 10928, 202254,
    41173, 50323, 10534, 159006, 933, 29997, 1014, 51285, 50287, 64199, 10095, 50995, 1006, 10013,
    82306, 30150, 134148, 104573, 56187, 112125, 51465, 63319, 55598, 131714, 75895, 30160,
    111129, 1511, 786, 237265, 120817, 51223, 249335, 28979, 50372, 11794, 50390, 231214, 43264,
    53397, 33978, 177343, 262692, 25896, 104396, 104942, 89329, 10835, 23381, 1450, 76112, 10283,
    76136, 170525, 112101, 35619, 118924, 247291, 237286, 202572, 128093, 51238, 30406, 25291,
    130452, 42182, 11764, 121080, 41701, 11934, 215373, 258561, 101218, 185368, 200859, 42426,
    177310, 122203, 232724, 105331, 43401, 138163, 106138, 112709, 211075, 262589, 231799, 36380,
    14687, 176983, 68658, 220220, 66206, 200398, 200419, 171709, 114928, 86326, 101409, 23351,
    76321, 75825, 91041, 76229, 10437, 56040, 30196, 173330, 37349, 51738, 64878, 210059, 68495,
    221809, 238055, 30111, 41679, 284850, 65449, 42224, 43215, 109847, 118069, 104715, 222393,
    114442, 257858, 200229, 156129, 106062, 85475, 14385, 51904, 110052, 2757, 186056, 250474,
    110068, 32012, 189137, 78348, 58327, 4598, 287323, 88515, 36063, 88715, 138212, 258798,
    258806, 271201, 211911, 106418, 147421, 13723, 143262, 202704, 232958, 48892, 165048, 284872,
    38132, 77709, 67291, 106609, 226953, 92462, 86449, 112487, 106714, 105775, 115483, 69342,
    107100, 330927, 198410, 330932, 294913, 233321, 107394, 267917, 198668, 36604, 308839, 158176,
    346321, 362835, 46364, 319633, 154875, 234155, 298607, 362514, 277268, 351702, 46640, 46677,
    309507, 332193, 145478, 62365, 20757, 235601, 37036, 213368, 74321, 191197, 241565, 34105,
    359773, 208793, 108355, 202047, 102319, 210830, 108461, 47417, 242578, 37065, 194734, 201452,
    301492, 108671, 111238, 126408, 334701, 108873, 130920, 304855, 200732, 52462, 299269, 188360,
    219263, 181208]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [22304, 9128, 54786, 9098, 63128, 22370, 109568, 27708, 48189, 27614, 206998, 91456, 31188,
    133630, 55760, 99645, 9481, 83383, 28293, 112285, 76004, 80393, 23908, 225698, 170209, 287341,
    114642, 104227, 136201, 1142, 27874, 33726, 200826, 51272, 12003, 83880, 166321, 29167,
    122388, 118339, 138722, 105628, 28648, 143413, 216423, 214154, 202190, 94728, 96544, 283862,
    96940, 97596, 304801, 214570, 364051, 47785, 293028, 336072]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [9098, 54786, 27918, 109568, 52543, 98400, 75840, 31006, 40854, 22787, 104121, 85874, 27708,
    85828, 104149, 158983, 55760, 83383, 104309, 91456, 63336, 136201, 37901, 22841, 23908, 1309,
    82503, 91833, 170209, 164534, 201621, 188617, 111857, 184576, 147325, 28293, 112285, 257607,
    114642, 309393, 38332, 351, 104227, 40490, 49615, 287341, 33726, 200826, 203335, 156146,
    77548, 153799, 32031, 83880, 220179, 93841, 166321, 203432, 122388, 51610, 206121, 216423,
    315689, 18738, 96236, 198939, 201952, 96940, 162307, 214570, 250750, 47785]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [22304, 27448, 9098, 63128, 22370, 22787, 22394, 48189, 22841, 40854, 99645, 85874, 48172, 351,
    23113, 206998, 27614, 31188, 158983, 76267, 22986, 35514, 9481, 143045, 1309, 10656, 83383,
    31509, 9212, 22724, 80393, 55943, 120590, 48378, 164534, 164931, 82632, 28293, 36213, 352706,
    22656, 1142, 23550, 65806, 3567, 242289, 137553, 51272, 232692, 153799, 13423, 210193, 216182,
    166321, 203432, 29167, 272868, 24837, 172838, 143413, 36563, 216423, 181999, 214154, 94728,
    283862, 235452, 250750, 47785, 52474]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [22304, 54786, 27448, 63128, 109568, 27708, 40854, 48189, 85828, 22787, 75840, 131337, 104121,
    85874, 23113, 206998, 351, 31188, 158983, 109609, 22841, 76267, 99645, 104149, 37901, 1309,
    83383, 82503, 104309, 22986, 63336, 35514, 188617, 111857, 11046, 55943, 55760, 170209,
    164931, 13423, 9333, 104227, 136201, 1142, 1434, 23908, 164534, 65806, 51451, 147303, 2084,
    33726, 3567, 112285, 153799, 163610, 210193, 83880, 166321, 203432, 122388, 52165, 216423,
    202190, 198939, 214570, 334206, 324144, 250750, 47785, 265106, 52474]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo6.R11.PosZ
