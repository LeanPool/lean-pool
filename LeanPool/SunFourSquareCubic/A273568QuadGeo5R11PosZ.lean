/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R11Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R11.PosZ
/-- Packed bitset 0 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask0 : Nat := sunMask% [
  "80084fffffff82004dfffffff115fdffffff91111dg12/a0102de6f76ffa88afffffffcf444f91f15fffff",
  "ff800f0d8f04fdcc4d4dc000fde464ffa4afffa020fffffffff575ffffffffb331ffffffffa0f0ffa030ff",
  "a222ffececfffffffff57fffb1f1ffffffffa02fffaf2fffe821fff464ffc8f02f9df19d88f549fffffffd",
  "f1f9fffffff9f119ffffff99f119ffffffabf2fb8ff8ag10/66f88f01fffffff99ff298ff009cff10deaf2",
  "fb92210b9601a992f549fffffff71199ffffffff77ffffffff93f11f9211f9b22b2b9a99f9ffffffd645fd",
  "9af10fffffff9e8f099f4909da0f8dd209ffffffff8ecc8bg13/3539bfffffff3511bffffff86f10b82f08",
  "baaeaabfac8ebfffffff6545f82f00fffffff864f2bff444fea410fc2f0fbff0f8fff0fadff4f4dfffffff",
  "f1f9dffffffff1f1dg10/8dffff1dffaf2fff8fadg16/8fffffffff0f0dff0f0dff0ffdff6fffe2a23ba62",
  "2bba2a27bfffffff333bbffffffb3733bg12/a27bbffaaabbabaabbffffffe6ff7fb2f23fffffffe6ffffe",
  "f667fea233fe222fbg240/84c28f84408f8040cg19/9f519fffffffa2f2af81508fa262af98c9afffffffc",
  "444cf80f08fffffff905f8fffffffd9f39fdf42fff00cfb848489c4444dfffffff115d9g18/eff66f8f14f",
  "9a2262b8a8ca9ffffffcc5c4db2f62fffffff888f898f0c09cc455dc1f4f989040bcd2489d9155g19/9915",
  "19ffffff88f419881f2daa262b8a8ca9ffffffed4c4d88f60fffffff880f09eff66ff8055dea26fbffffff",
  "940189g13/333bbfffffff555ddffffff90f109901909b2233b9889a9ffffffd44d4db0f1ffffffff900f0",
  "9ff0109d8090df021f9a222ff8400fbe000fffffffff111fbfffffff13ffdffffff80f0fb8030f9a232fbf",
  "888f9ffffffdf55fdg12/900fff8f08fdc901fdg12/d5f4cdfdf64dfffffff5f5ddffffffd5f55dffffffd",
  "5f44dd5f4cdfff77g19/d5f46fffffffddffeddff54dffffffd5f5fdaf0f0fff5f998f8f5bffffffff1f9f",
  "ffffff9f9f99ffffff8fff998f5f09afff2bafafabffffffdf5f5d8fff0fffffff8f0f4faf2f2bcf0f8dcf",
  "4ff9bff1fb951999g13/111f9ffffffb11519ffffffd5f55dd5d55db3333bg12/d75f5d91f11fffffff911",
  "f199f1119fb191df3f3fb90000bcf44fd800049g18/91f11bffffffa2f009f43009e66e6fc88fb9ffffffc",
  "4444d81f40fffffff919f1d9f1119c88d8dg12/a632afe677effffffff1119dffffff91119dffffffc4f5c",
  "d80108df3b2afc898adffffffc454dd80f0cfffffffaa3faf9f119dffffffe232ff81400b842fc9b1117bf",
  "fffffff199dffffff915119ffffffc0f2098014f9f6222b8888a9ffffffc4c44db2fa2fffffff80ff098f0",
  "40bffffffc408f986000b8450898888c9fffffff11199ffffff999999g12/889889ffffff8f88afffffffe",
  "4e4cf91f11fffffff900f19cf1849c8f12de000f98f004b84f0f998f0e9fffffff311d9g18/80f0f9ef766",
  "fa2226fcdccedffffffc4464d91f15fffffff814f49ffffffc8494dc800f9c888bbf400a981106bfffffff",
  "319b9ffffff931539g12/801029a222fbecccedffffffc5446d88f02fffffffc40f39af103fff212dc000f",
  "9800f0b8400ff80044dfffffff11199ffffff91911dffffff81f009801009a222fbg12/d5d55da6f22ffff",
  "fff802f49af222bg12/"]

/-- Packed bitset 1 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask1 : Nat := sunMask% [
  "80004fffffff82004dfffffff111fdffffff91111dg12/a0102de6f76ffa88afffffffcf444f91f15fffff",
  "ff800f0d8f04fdcc454dc000fde464ffa42fffa020fffffffff575ffffffffb331ffffffffa0f0ffa030ff",
  "a222ffececfffffffff57fffb1f1ffffffffa02fffaf2fffe821fff464ff88f02f9df19d88f149fffffff9",
  "f1f9fffffff9f119ffffff99f119ffffffabf2fb8ff8ag10/66f88f01fffffff99ff298ff009cff10deaf2",
  "fb92210b9601a992f149fffffff31199ffffffff77ffffffff93f11f9211f9b2232b9a99f9ffffffd645fd",
  "92f10fffffff920f099f0109da0f0dd201ffffffff8ec88bg13/3539bfffffff3511bffffff82f10b82f00",
  "baaeaabfac8ebfffffff6545f82f00fffffff824f2bff444fea410fc2f0fbff0f0fff0fadff4f4dfffffff",
  "f1f9dffffffff1f1dg10/8dffff1dff2f2fff8fadg16/8fffffffff0f0dff0f0dff0ffdff2fffa2223ba62",
  "2bba2227bfffffff333bbffffffb3333bg12/a2333ffaaabbabaabbffffffe6ff7fb2f23fffffffe6ff7fe",
  "f667fea233fe222fbg240/80428f84408f8040cg19/9f519fffffffa2f2af81508fa262af98c9afffffffc",
  "444cf80f08fffffff905f8fffffffd9f39fdf42fff004fb840489c4444dfffffff115d9g18/eff66f8f14f",
  "9a2262b8a8ca9ffffffc4544db2f62fffffff888f898f0409cc455dc1f4f989040b8d248999155g19/9915",
  "19ffffff88f419881f2daa262b8a8ca9ffffffed444d88f60fffffff880f09eff66ff8055dea26fbffffff",
  "940189g13/333bbfffffff5555dffffff90f109901109b2233b9889a9ffffffd4454db0f1ffffffff900f0",
  "9ff0109d8010df021f9a222ff8400fba000fffffffff111fbfffffff13ffdffffff80f0fb8030f9a232fbf",
  "888f9ffffffdf55fdg12/900fff8f00fdc901fdg12/d5f4cdf5f64dfffffff5f5ddffffffd5f55dffffffd",
  "5f44dd5f44df7f77g19/d5f46fffffffddffeddff54dffffffd5f5fdaf0f0fff1f998f0f5bffffffff1f9f",
  "ffffff9f9f99ffffff8fff998f1f09afff2bafafabffffffdf5f5d8fff0fffffff8f0f4faf2f2bcf0f0dcf",
  "0ff9bff1fb951199g13/111f9ffffffb11519ffffffd5f55dd5555db3333bg12/d75f5d91f11fffffff911",
  "f199f1119fb111df3f3fb90000bcf44fd800049g18/91f11bffffffa2f009f03009e6666f888fb9ffffffc",
  "4444d81f40fffffff911f1d9f1119c88d8dg12/a632afe677effffffff1119dffffff91119dffffffc4f5c",
  "d80108df332af8898adffffffc454dd80f0cfffffffa23faf9f119dffffffe232ff81000b842fc9b1117bf",
  "fffffff119dffffff911119ffffff80f2098014f9f2222b8888a9ffffffc4444db2f22fffffff80ff098f0",
  "40bffffffc000f982000b8410898888c9fffffff11199ffffff999999g12/889889ffffff8f88afffffffe",
  "4644f91f11fffffff900f198f1049c8f12de000f98f004b84f0f990f069fffffff311d9g18/80f0f9ef766",
  "fa2226fcdccedffffffc4464d91f15fffffff810f49ffffffc8014dc000f98888bbf400a981106bfffffff",
  "311b9ffffff931539g12/801029a222fbecccedffffffc5446d80f02fffffff800f39af103fff212dc000f",
  "9800f0b8400ff80004dfffffff11199ffffff91111dffffff81f009801009a222fbg12/d5555da2f22ffff",
  "fff802f49af222bg12/"]

/-- Packed bitset 2 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask2 : Nat := sunMask% [
  "g15/4fffffffff9bg27/af3g10/baebfffffffff76ffddf5fffffffffd7g10/deg21/eff6g11/7g21/cfff",
  "fafbffffff7ffecg12/7ffffdg10/ee6fffffffffe8affffe66ffffffff9ffd9ddff5fdfffffffff7g35/7",
  "g17/6g19/dffffffdfffbg22/5fdffffffffb7g20/9g17/9fbdf9fffffffff7ffdg25/bffffffdffffffff",
  "dffddg17/dg40/cg26/efeg18/dg128/bf7ffbfff7g40/7g10/bbffbg15/7g21/bbfbg253/bffffffff7g3",
  "2/afffffff77ffeef7ffbaffbfffffffef76ffeef6g21/bffbfff66g128/dffddddff5g32/8fffbfef3fff",
  "ffffff8fbfb9ffffffef7fffeff7g13/dffffffffbg34/bbfbbg19/affbffa3fbbfef7fff8fdb9ffffffff",
  "7ffffcg11/eg18/7g15/eg12/dg23/cffffeeg11/cfffdffffffff7g16/e6fffffffffddg378/7dg39/bff",
  "ffff3g10/dbfbbffffffff7ffffdfdfffffffffdg11/9bfbg133/bf7ffffff7g38/be76fffeffffbeg11/e",
  "f6fffefeg27/eg16/dffdfdfffffffdf7dg37/dffdg14/ddfdg20/ddffffff77ffffffff9ffdfddffcg11/",
  "7fdg30/eef7ffcfecfdffffffff77ffddf7fffffffffd6ffdffffffffeffffe66g11/dfbfffeg10/bffbg2",
  "5/abefbfffffffceg16/cfcg22/affffeecg10/7dfffff4fffffffff9b7bbg26/36fbg21/7fffffeffffff",
  "fffd6g21/"]

/-- Packed bitset 3 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask3 : Nat := sunMask% [
  "g15/4g10/bg41/aebfffffffff76ffdff7g10/7g33/eff6g64/7g17/7g27/9ffdddfff7g65/7g53/5g10/b",
  "g21/dg17/bffdf9g54/dffdg59/dg181/bfff7g51/bbffbg15/7g278/bffffffff7g32/ag17/bbffbfffff",
  "ffff76ffeef7g158/dffddfdg35/cg17/9fbfb9ffffffef7fffeff7g57/bbffbg19/bg17/9fdb9ffffffff",
  "7ffffeg11/eg47/dg23/cg17/dfffdg25/e6g430/bg17/dbfbg26/dg157/7g50/bg12/ef6fffeg100/dffd",
  "g14/dg44/dfdg56/ecfdffffffff77fffff7fffffffffd6g47/bg118/9bfbbg67/d7g21/"]

/-- Packed bitset 4 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask4 : Nat := sunMask% [
  "g15/4g10/bg41/aeg10/77ffdff7g10/7g11/eg21/eff6g33/eg17/dg12/7g17/7fffffffffeaaffffe66f",
  "fffffff9ffdddfff7g65/7g19/dg33/5g32/dg17/9ffdf9fffffffff7g44/dffdg59/dg47/dg133/bfff7g",
  "51/bbffbg15/7g21/bbfbg253/bffffffff7g32/ag17/bbffbfffffffef77g27/bffbfff66g128/dffddfd",
  "ff5g32/ag17/dffffdffffffef7fffeff7g13/dffffffffbg34/bbffbg37/bfffbg73/dg23/eg17/dfffdf",
  "fffffff7g16/e6fffffffffdg438/dbfbg26/dg12/bfbg133/bg59/bg12/efffffeg118/dg23/dfffffff7",
  "7g11/dfdfffcg13/dg38/ecfdg25/deffdffffffffeffffeeeg28/bg40/dg42/bg34/9bfbbg67/dg22/"]

/-- Packed bitset 5 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask5 : Nat := sunMask% [
  "g25/9bg27/afbg10/baebg10/eg92/afbg69/9ffdddg69/eg64/bg21/dg17/bffdfdg54/dffddg17/dg40/",
  "eg176/bffffbg55/bg298/bg41/ag11/eeffffbfffbg10/eg164/dffdddg36/efffffeg11/dffffdffffff",
  "eg66/bbfbbg19/ag11/efffff8fdfdg73/dg23/effffeeg11/dfffdg417/dg39/bffffffbg10/dbfbg230/",
  "efffffeg11/efeg63/dffdg37/dg59/9ffdfdg48/eeffffdfecfdg59/bg14/bffbg25/abefffffffffeeg7",
  "6/9bfbg27/bg63/"]

/-- Packed bitset 6 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask6 : Nat := sunMask% [
  "g15/cg10/bg27/afbg11/aeg11/effdg25/eg21/effeg38/afbg51/eg20/d9dfffdfdg63/eg19/dg10/bg2",
  "2/dfdffffffffbg21/dg17/bffdf9g38/bg15/dffddg17/dg40/dg176/bffffbg55/bbffbg37/bbfbg253/",
  "bg41/ag17/bfffbg10/effeeg23/bg139/ddddffdg32/efffffeg11/dffffdffffffefffffeg16/dg43/bb",
  "fbbg25/eg11/8fdf9g13/cg11/eg47/dg28/eeg11/cfffdg26/efffffffffddg426/bg10/dbfbbg13/dg11",
  "/dg11/9bfbg182/eg11/eg11/efefffeg118/ddg22/ddg16/9ffdfddg53/dfecfdg13/dg11/deffdffffff",
  "ffeg18/dfffffeg10/bffbg25/bbg10/eeg16/cg24/ag18/dfffffcfffffffff9bfbg27/beg39/deg21/"]

/-- Packed bitset 7 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask7 : Nat := sunMask% [
  "g15/cfffffffffbdg10/bg18/dg11/ccg27/bdfffffceffffcdg14/afffffaffeg21/bg10/eefefffffdff",
  "fffffffdg17/dg11/bg10/e9fdfffefcg11/d9dfffdfdg11/dg10/bbg10/9g47/adfffea9fffd9dg18/9ff",
  "df9g10/99g18/9fffdg13/9fddf9g32/dfedffdf8dg12/9fdc9g15/df9g11/bbffffff9fffcffffccfffff",
  "ffffccebg24/bfefabffceeg10/dg128/bfffbbbg23/bbffbbg24/bbffbg38/bffbg253/bffddfbffdg24/",
  "bfffffffaefeafffdddfffffffbafdafffffffefffeg13/bbdg10/bff9fffceg128/dffdddg24/bfffbbff",
  "ffffafff9fffdfedffffff9fcfb9ffffffefffefefffcg11/89ffffefffcdfdg14/ddddg13/bffbbg22/9f",
  "fffdddffffff99ddf9g13/dg10/bbffbbffdfbfdddf9dg12/cfdfffeg12/ddg21/defffffffffdfffffffc",
  "fffdg25/eefffcfcffddddffdg12/dffffdfffffdg11/dg29/dg36/dffffddffffdg11/dffffffffdf99bf",
  "fffbg10/9fffffffbg11/bfffbfffffcdffffffbfefabg16/cfffffffbfefcfbfefbbffefcdffcg135/cff",
  "cf9g19/bffbbffffffefffaffffccfffffffdbcfb9ffffffefffeffdfecfffffffd9ff9ddfdfbdf9cd8dg1",
  "5/eg15/9fffdfffffffbg19/efffffffff8dcfdg12/dcfefffffffffbffffdfdffdfffffffefeffffffff8",
  "ffff9bffffbg18/bbg10/eefffffffffdffffffbag11/efffffeg10/9ffff99ffffbffffffcffffdg129/c",
  "f9fffcfbffffffffdfd9g21/eg16/ccedfffffffeffeffdffdffffffff9cff9ffffffffcdcdfeeeg10/dcb",
  "ffffcfffffffffbdg10/bg29/ccfeg14/cfefffffffffddfbfffdebfffedfffeecg10/dcfffffcffffffff",
  "f9dfbg27/dcg27/efefffffffffcefdfffeebg13/"]

/-- Packed bitset 8 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask8 : Nat := sunMask% [
  "g104/eeffffeg21/effeg33/eg35/dg22/ebfffffefcg103/dg33/dg12/99g18/9g63/bg13/dffdg107/dg",
  "133/bg97/bg256/bg41/ag29/eg30/bffbfffeg129/dffddg37/ag29/efffffeg16/dffffffffeg18/ddg1",
  "4/bfffbg55/dg20/bg19/dfffffeg12/dg23/eg47/eefffefefffdg141/bbg16/9g19/bg49/efffffefbff",
  "fefffffeg208/dg11/dg11/bg35/dfffdg85/efeffffffffbg72/efffffeg28/dg134/df9fffcg13/9g49/",
  "efffffdg11/deffdffffffffeffffeeeg12/bg86/dffffffffbg10/dg17/efffffffff9ffbg58/efffffff",
  "ffdeg21/"]

/-- Packed bitset 9 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask9 : Nat := sunMask% [
  "g25/bg11/bg59/bdfffffefffffcg15/afffffeffeg21/bg10/eeg35/dg11/bg10/ebg147/9g10/b9g18/9",
  "fffdg53/efffff8g13/dffdg86/bg149/bffffbbg27/bbg324/bfffdfbg27/bfffffffaeffeg29/eg26/bf",
  "fbfffcg129/dffdddg24/bfffbbffffffafff9g25/efffffefffdg12/dffffffffcg17/ddddg17/bg22/9g",
  "43/bfffbfffffbfdfff9g13/cfdfffeg12/dg22/deg47/eefffffefffdfdg15/dffffdfffffdg11/dg89/d",
  "g10/bbbffffbg10/bfffffffbg11/bfffbg35/efffffffbfefefffefbbffefcfffcg135/effeg32/efffag",
  "34/eeg17/bfffffeg16/eg15/dfffdg54/dcfeg27/efeffffffffcffff9fffffbg30/eeg29/efffffeg10/",
  "dffffdfffffbffffffcg134/df9fffdfbg11/9g55/dg11/bdffdg26/ddbg14/bg11/bg59/ddfbfffffbg22",
  "/cfffffeg12/bg58/eg32/"]

/-- Packed bitset 10 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask10 : Nat := sunMask% [
  "g25/bg42/eeg27/bg12/eg21/affeg51/dg29/bg10/e9fffffefeg11/d9dfffdfdg11/dg70/bdg10/bg19/",
  "9ffff9g10/99g18/dg17/9ffdf9g54/9ffddg17/dg40/dg47/dg128/bffffbbg53/bbffbg38/bffbg253/b",
  "fffffbg35/eg17/baffbg26/bg11/bffbfffeeg128/dffdddg36/efffbg13/9fefb9ffffffefffffeg15/b",
  "9ffffffffeg18/dddg55/dfdfdg13/dg40/efffffeg12/dg41/cfffdg26/efffffffffddg142/bg15/9g23",
  "/bg13/bfefbg27/eg11/efffffeg140/bg34/bg17/bbg28/bg11/bg16/eg15/9g31/efffffffffafeg14/d",
  "g12/bg28/bfffffbg53/beg11/efffffeg10/9g17/dg134/cfdfffcfbg10/d9g38/ecfdfffffffefffffdg",
  "11/9eff9ffffffffeffffeeeg11/cfffffeg51/ceg16/cg11/dffbfffffffffeffffeecg11/dfffffcffff",
  "fffff9ffbg28/eg39/deg21/"]

/-- Packed bitset 11 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask11 : Nat := sunMask% [
  "g25/bg30/dg40/bdfffffdfffffcdg14/afffffaffeg21/bg13/efffffdg39/bg10/ebfffffefeg134/9ff",
  "ff9g10/99g22/dg51/dffdffffbdg12/9fdcdg17/dg12/bg10/dffffcdg39/efffffcg141/bffffbbg24/b",
  "fffbg67/bg256/bfffdfbg27/bg11/bfffdfdg37/bbg11/bffbfffcg129/dffdddg24/bfffbbg10/9fffdf",
  "fdg18/efffffefffdg11/dfffffffffcffdg14/ddddg45/dddg44/dfffdffffdg12/dfdfffeg46/dg38/ef",
  "ffffdffddfdffdg138/bg15/9fffffffbg15/bg43/bfefdfffefbfffefffffcg135/dffdfbg23/bg10/bff",
  "ffddg29/dfffffffdfff9fdfffbg22/eg15/bg11/bg19/eg26/dffefffffffffbffffdg23/8fffffbg23/b",
  "bg41/efffffeg10/9g17/cg134/df9fffdfbg10/d9g58/dffffffffbdg29/dcfffffcg21/bg49/eg10/dfb",
  "fffdfbfffedfffeeeg10/dcfffffdg12/bg27/dcg27/efeg16/efbg13/"]

/-- Packed bitset 12 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask12 : Nat := sunMask% [
  "ffffdg10/cfffffffff9bfffffffff9fbd9g13/acbdffeefffffaaeffffffffefeeffddfdg21/ceg21/eff",
  "eg20/bg17/bfffffbg47/eg17/9ffd9dcffdfdg21/dd9g23/bg15/eg26/cfffbg11/dfffffffdffdfdg30/",
  "dg20/dfdg36/dg17/9ffddg17/dg10/ddg13/eg13/eeg14/dffdg34/bfdfffffbffffffdffffffffbfbfff",
  "ffffffbg23/bfffffbfbdg50/bffbbfffbbg24/bffffbg19/bbffbfbfffbg37/bbfbg248/eefffbfffffff",
  "feg20/bfffbfffffffefffffbbffbfaeefffbfefbffffffffefeg27/bffbg129/effffffddddg23/dfffdf",
  "ffffffeffffdcfffffffefffdffffdffffffefefffdg25/eg46/dfdddg13/cfddffefffffcfdfdg13/dfdg",
  "44/effefffffffffdg11/dfffdg12/ecffffeefffffdfefdg36/ddg259/dddg13/9fff9fffffff9fddg12/",
  "dfdfffffffffbg19/dfdg21/bg47/bffbbg14/bg11/bfbbg37/bffbg17/bg14/bg10/99fd9g12/dg12/d8f",
  "cbdfffffffefeffdffdg33/dfffffdg29/9fdg15/9fdfffeeffff8g11/eeeg50/dffdfdfffffffdff99fff",
  "fff9dff99g12/9ffd9bffffff9g41/ddffbfffffffffaffb9dfdfddffffdg36/efffffaaafffddecfdffff",
  "fffeeefffdfdg33/8affbfdfdfbfffeg10/bffbfffffffbbdg15/8bdfbfffffffeeg11/eefffdg24/ag10/",
  "ceffffdfdffeffcfffffffff9bfbg26/8bdffefag57/"]

/-- Packed bitset 13 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask13 : Nat := sunMask% [
  "g25/9bg27/adbg10/baeg104/bfffffbg68/d9dg53/bg102/dg20/dfdg57/ddg17/dg39/eeg121/dg54/bf",
  "fffbg49/bfffbfbg298/bg53/aeffffbfefbg178/dddg36/effffdcg11/dffffdg109/efffffeg77/dg28/",
  "ecg11/dfffdg353/bg110/bg11/bfbg224/dfffffefffffeg80/dg37/dg59/9ffdfdg42/efffffaaefffdf",
  "ecfdg57/dfbg14/bffbg25/8bffbfffffffeeg76/9bfbg27/bg63/"]

/-- Packed bitset 14 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask14 : Nat := sunMask% [
  "g15/cfffffffff9bg27/edbg10/baeg11/effddfdg21/deg21/effeg38/bfffffbg47/eg20/d9dfffdfdg4",
  "7/bg15/eg30/bg19/dffdfdg30/dg20/dfdg54/9ffddg17/dg25/eg13/eeg14/dffdg103/dg54/bffffbg4",
  "9/bfffbfbfffbg37/bbfbg253/bg41/eg11/aeffffbfffbffffffffefeg27/bg139/ddddg35/efffffeg11",
  "/dffffdffffffeg31/eg64/dfddffffffffdfdfdg13/dg46/eg12/dg28/ecffffeefffffdfffdg36/ddg42",
  "6/bg11/bfbbg40/bg32/bg41/afeg14/dffdg87/dfdfffefffffeg11/efeg164/9ffdfddg47/aaffffdfec",
  "fdfffffffefefffdg43/dfffffeg10/bffbg25/9bffbfffffffeeg12/efffdg24/ag18/dfffffcffffffff",
  "f9bfbg27/bdg62/"]

/-- Packed bitset 15 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask15 : Nat := sunMask% [
  "g25/bbg12/dg14/effffffefffffbaeg104/bg71/dffd9dg29/dg23/bg123/dfdg57/ddg17/dg10/dg28/e",
  "eg52/bfffffffbg15/bfbg39/bfbg51/bfffffffbbg49/bbffbfbg293/eeg51/bfffbfffffffbfffbg178/",
  "dddg42/cg11/dg114/eg112/effffffefffffdfefdg297/dfdg17/dfffffffffdg148/bfbg59/bg14/bg10",
  "/ddfdg27/bfebg86/dg29/9g174/afffdffdfdg42/effffffabfffdfecg52/affffffdfbg14/bffbffffff",
  "fffdg28/eg60/dg15/bbfbg91/"]

/-- Packed bitset 16 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask16 : Nat := sunMask% [
  "ffffdg20/bbg11/bdg15/dg11/baeg40/eg45/bg17/bg53/eg20/d9dg27/df9g23/bg46/bg11/dg43/dg20",
  "/dfdg36/dg17/9ffddg17/dg10/dg14/eg13/eeg54/dg66/dg50/bfffffffbbg24/bffffbg19/bbffbfbff",
  "fbg290/efffbg59/bfffbg38/bg139/dddg36/efffffefffffffefffdffffdg222/ecfffffefffffdfefdg",
  "297/dddg13/bfff9fffffff9fdg15/dg105/bg26/bfbbg40/bg17/bg14/bg10/d9fdg27/afebg50/dg35/9",
  "g17/9g11/8g174/afff9ffdfdg42/effffffaafffddecfdg57/dg16/bffbfffffffbbg16/dfffbffffffff",
  "eg41/bg10/dfffffffdg15/bbfbg26/8ffffffag57/"]

/-- Packed bitset 17 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask17 : Nat := sunMask% [
  "f9fcg10/d8fdfffffffbddg10/d9g15/ddg10/bc8g11/efff9f9fffffffff9dffffffcfdfdcdffffffffef",
  "feffffffffeffeg20/bffbffffffffefffffaffaffbffbfffffeg14/bffbffffffffbg11/effbfffffefff",
  "ffebffff99dfffdd9fffffffff9fdfffffffff999g21/bfbfff8bg10/eg23/9b9fff9bfffffffdeeddfdfd",
  "dfddffffdffffffffdfddg18/dffddffefffffeefffdeddfdfffffffefffffeg10/decfdfdffdfddfcffdg",
  "12/8fccdg15/dbdffffffffbd9dbffffffcffddf8ef8dffffffffac8fbg12/8af9dffffffffecffffffcff",
  "fac9ffdbf9g122/effebbaffabbaffafffffffffbfbbfffffffbffbfbg13/efbbffafbbbbbfabg13/befbb",
  "fffffffeeffffeffeffeafbbfeafag242/cfce9f9ff99f8fdcdg21/d9bfffffffeffbbf8fdc9fbbfbbf9ff",
  "9bffffffffefeg14/dadfdfffffffdbfbbfdfcafffcdfffffffffcfdfddfffffffbfffbg24/8fdcf9affff",
  "f9accb9ffffffeefeffbaffbfffffff88cf9f8fffb9cccdfdcffdffffffffcfec99g24/9fdd99ffffffeff",
  "d9dafdffdffefbb9fccb9ffffffeffeffcfff9g11/9feffefffffdfdg12/dfcdddg42/ddddddffefffddcd",
  "fdg13/dg19/dfdddfffdffedffbbefffffeffbefdg10/bdffbfffffffdfffdg12/ccfff9aefffbf8cff9g2",
  "4/dfeffffffffdd9dffdg126/afdf9fffffff8fdfdfffffffffdf9fffffff9fdfffffffffefffbfffffdfe",
  "fffffbfefbg13/8fffbfffffffffefdfafffbfdfcfbfffcfffffffffdffd99g14/ddf9ffffffb9dd99g10/",
  "dddddfddfffffbg18/99fd9g21/ddbdfbffff9fecdbffffff8fffdbg18/dff99bffffffeff99ffff8dfefe",
  "fffdfefbbffffffeffeff8ffd9fffffff9fff9f9fffbbdfefbg13/effag15/bdbffffffffd9d9fdffffffc",
  "ffdfdccdcfdfffffff8d8fdffffffeefeffcff9ffffffffeaffffdffdg15/9fe9fffffdg17/9ffffffff9f",
  "b9g10/bbffcfcfffefbbff8g11/efffffafbfffffffff9ff9g14/eg127/dfb9ff9fd9ffdfbfffffffbfbd9",
  "g18/dffffdffffffbbfbffdffffdg13/9fbdfffffff99ffdg10/9fdfbfbfff9fdbbffc8bfffdafbfffffff",
  "fd9fbfffffffbdfbg14/ddfbbfffffffccg12/efff8fbbffffffffddfbffffabfffe9bffef8fffccfffffc",
  "8ffffdcfffffffffbdbbffffffff9dbbg14/cd8fffbebg21/effbffffffff8effffffabg13/"]

/-- Packed bitset 18 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask18 : Nat := sunMask% [
  "g25/bg42/eeg11/efffdfdfffffffffbg11/deg21/effeg44/bg35/bg11/eg20/d9dfffdfdg11/dg35/bff",
  "fcg11/eg30/bg19/dffffdg30/dg20/dfdg24/dg29/8fecdg17/dg39/ecg14/dffdg10/eg147/bfffbbbg4",
  "8/bfffbbbffbg38/bffbg253/bfffffaffeg32/efffbfffffffbbffffbfffbffffffffefeg15/bg11/bffb",
  "g136/dddg36/eg17/dfeffdffffffefffffeg44/dddg45/ddffffffffdfdfdg13/dg46/eg42/effffeffff",
  "ffcfffdg26/efffffffffddg387/bg39/ddg11/bbg15/dg24/bg16/eg15/bg41/8fcfdg12/dffdffffffff",
  "fbg77/efdfffefffff8g11/efffffeg11/9g148/9ffdfd9ffffbg30/dg11/bbffffdffffdg13/dg10/b9g3",
  "0/ecfffffefbg11/bg37/ceg12/efffcg24/eg17/ecfffffcfffffffffbffbg28/dg27/eg11/ceg21/"]

/-- Packed bitset 19 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask19 : Nat := sunMask% [
  "g26/dg41/ccg15/bfdfffffffffbdffffffdffffcdg20/effeg20/bg23/bffffffffeg14/bg23/efffffff",
  "feg11/d9ffffdddg11/dg10/bbg27/cg35/db9fffdbg19/dffffdg10/ddg21/ddg15/ddfdg24/dfdfdffff",
  "ffdffdffdg32/dfdg12/bg10/dg15/ccg14/dffddfffffffffcffffffcffffcdfffffdg132/bfbg28/bg24",
  "/bbffbg17/bg20/bffbg253/bfffdfbfffdg23/bg19/bbffffbfffbffffffffeg17/bg11/bffbfffcg129/",
  "dfffdg25/bfffbbfffffffffddg13/9fcfb9ffffffefffffefff9g11/9g12/dg14/dddg55/dfddfdg33/df",
  "fdffffdg18/eg13/dg33/effffffedffdg26/effffffffdg144/afffdg11/dfffffffbg23/efffffbfefbg",
  "13/eg13/efdfefffbfffcfffffcg135/9fffdbg23/bg24/dfffbbg15/d9fffffff9fff9fdfffbbg21/eg27",
  "/bg29/adcfdg12/dffdfffffffffbffffdffdg51/bg23/efffffag11/efffffag160/9ffdff9ffdfbg10/d",
  "dg30/bg24/bffdfffffff9bg13/dfdg14/ccfffffeg10/dg10/bg30/dg16/ag12/dfbffffebfffedbffefc",
  "g10/ccg16/dg10/bffbg20/bg23/effbffffffffeeffffffebg13/"]

/-- Packed bitset 20 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask20 : Nat := sunMask% [
  "fbg13/efffffffffbg41/beeg11/eg28/eg21/effeg20/bg23/bffffffffeg38/eg52/bg23/bfffebg10/e",
  "g30/bg164/bg29/aeefbg37/beg141/bg23/bffffbg19/bfffbbbffbg38/bffbg249/efffffffffeffeg24",
  "/bg19/bbffffbfffbffffffffefeg27/bffbg175/eg13/efffffeg183/eg47/eefffffeg328/bg28/bg124",
  "/bbg40/bg32/bg11/bg10/eg18/afefffffffffefeg78/bg211/bffffbg42/bg74/efbg19/bg43/eg28/eg",
  "10/eeg12/efffffffffbffbg33/eg57/"]

/-- Packed bitset 21 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask21 : Nat := sunMask% [
  "fffeg21/bg13/bg28/eag11/eg15/bfffffffeg14/eg11/effeg20/bffbg20/bffffffffeg38/effbfffff",
  "efffffeg13/bfffffffffbg11/bfbg23/bfffabg10/eg23/bfbfffbg165/bfffbg25/aeffbg37/afffffbg",
  "136/affafffffffffbfbg11/bfbg24/bbfag35/effebfbffeffag242/eg11/ag27/bg19/bbffbfbfffbfff",
  "fffffeg17/bg11/bffbfffeg15/eg12/bg34/afffffbbeebfffffffeffeg14/bbffffffffbbeg79/eeg11/",
  "eg23/eg136/efffffffffeg12/bg34/affffbfaeffbg168/eg11/ag15/bfffffffbg23/eg45/bfffffbg13",
  "0/effffffffeg38/bffffffffefffffffefbbffffffeffeg14/bfffffffffbbg37/bfbg11/bg27/afbffff",
  "ffffeeg17/bg25/eg35/bg11/bg11/bg188/bffffbfffffffbfbg32/bffbg32/bg14/bg23/afbfffffffff",
  "bfffffffffbg43/eg23/bfffffbfffefafffeeg24/bbffffffffbfbbg20/bfbg33/bfffffffeg14/"]

/-- Packed bitset 22 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask22 : Nat := sunMask% [
  "faf8f8fac8f9facff8fffffffac9f9ffc8f8fbdbfbfedff8fac8f8fecffcfafaf8fac8f8fffffffedefefa",
  "c8f9fafafffacfffffc8f8fefdfcfaeaffeeccffafc98faaf88fffffffaac98fbac88fbaca8ffffffffac8",
  "8feeccffeeffcfabc88faac88fffdfdfaac88faffbffebcc9ffff88fabf98feececg127/aad9f8aad9a8ff",
  "ffffaaf989afdbfabfdbf8ffdf99fad98bfefdcceeffccaad9a8aad988efdfccaadb88aafbffaedf8fafdb",
  "c8abf98cffffffafcf88ffffffafc9f8ffffffafc98fbfc8d8bfdbf9ffcf88ffc8c8efccccaffa88efc888",
  "afcf88ffffffefccccaffaffafc8afafc889fff98cefca8g121/abc888abfaaaabc88fffffffafc98dabcf",
  "8fffca88ffcfa8fbc88aeffcccabff98abc898efccfcfffeccabcf88affaffabc88ffff888abf98cefcaff",
  "ebc8f8ebcf88abc889ffffffabc989abc888bbda88ffcfccfbd88cffffffebfa8aebcc88abc889ffdeccef",
  "ccccabfaffabc8ffafc888bbf98cebca8fabc8a8fbd8a8afc8acffffffabfbababcaa8ffeeecffdffffbea",
  "eaffcdeceffeecffffffabc8a8efdeefebc8a8abfaffabd8afaff8a8abfdacebeabfafcf89abff89aacf89",
  "g12/bacf89baefabfffffffacf89efdfcdbaffabaacf89aacf89fedfcfffffffaaffffeeefefbfdfbdaaff",
  "adebcf8g13/eecccdffffffaacd8bafcdc9bffe89fecf99facc8deecccdabfeafbecc89aafe89eedecdaac",
  "e99aafeffaacc8fefcc99aafd8defcecfafeababfd999afebbaffffffffc9f9afeabebfeabaffcf98ffdf9",
  "8efcddcaffa98afc899bfd99fefdedcefc998effaffaff89ffff898afff9cffffffbfd999ffddddg12/bfd",
  "999bfffb9ffdb99ffff99fffb99ffddddbffb99bfd999bfd9b9ffdfddbfd999bffbffbffb9fbfd999bff99",
  "dffdf9fbbc988aadb88aac9f8ffffffaacf99aae988facb88fecf88fad988fecdccaffb88aac9f9abc988e",
  "fdfcdbafd88aafbffeacd8fbfdf9daafd8cfacb8feecddceedddceecdfdffffffeecdfdeeeffeffffddffd",
  "fddfecddceecddceeffdcffddddefcddcfedfdcefeffeeefffffecddfefcdfceffddcefcfdfaecb88afca8",
  "8aeca88ffffffaeef8fafca88beca8cfecf88ffeabaeececceefeccaeeaaaaeca88eedeecaecba8affaffa",
  "feacfafca88eeffccfeca8fffffffffddddg14/dfddffddddffdfddffdfddffddddffddddffffddffddddf",
  "fddddffffddffddddffffffffdddg10/dddffffffafc8c8ffffffaff888ffffffafcf89efc888bfcaf8ffd",
  "f88ffeaaaefccccaffaa8efcf88afca88efdecfffcc88affaffbff88fafcf88aff9ccffcf8faad8c8aadac",
  "8aaf8c8fffffffadbc9fad8c8badaf8fedfccffffffeedcccaafbcfaad8c8aafbefeefeccabd8c8aafaffa",
  "ad8cfafdccfffffffeadadfaaf8f8aaf9c9aaffc8ffffffeaf9c9afffc8bbfacffffff8fafaeaeefcccaaf",
  "ac8aafcc8aaf8c8eeffccaaf8daaafeffbbf9dfbff9f9ffffffeafacg122/bd9b9fbd999fbfd9bfffffffb",
  "f999ffddg12/bbg13/bff99fffffffbd99dffdfddfbf999fffbfffbdb9fffd999fbf99dfbdbffbbf999afc",
  "88fafc88affffffaac9e9aac8ccbace9afecfcag12/aafff8eec888aac888ffffddaad888aafaffaec88fa",
  "fca8faef98cfaca8feefcccaac88bbbd999ffffffafc989bacdc8baca98fecfccffffffeeccfcaafa8aaaf",
  "cfcffffffeedeccaaf888aafaffaaeaafafc888aaf98cefca8f"]

/-- Packed bitset 23 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask23 : Nat := sunMask% [
  "faf8f8fac8f9facff8fffffffac9f9ffc8f8fbdbfbfedff8fac8f8fecffcfafaf8fac8f8fffffffedefefa",
  "c8f9fafafffacfffffc8f8fefdfcfaeaffeeccffafc98faaf88fffffffaac98fbac88fbaca8ffffffffac8",
  "8feeccffeeffcfabc88faac88fffdfdfaac88fabfbffabc89ffff88fabf98feececg127/aad9f8aad9a8ff",
  "ffffaaf989afdbfabfdbf8ffdf99fad98bfefdcceeffccaad9a8aad988efdfccaadb88aafbffaadf8fafdb",
  "c8abf98cffffffafcf88ffffffafc9f8ffffffafc98fbfc898bfdbf9ffcf88ffc8c8efccccaffa88afc888",
  "afcf88ffffffefccccaffaffafc8afafc889fff98cefca8g121/abc888abfaaaabc88fffffffabc98dabcf",
  "8fbfca88ffcfa8fbc88aeffcccabff98abc898efccfcfffeccabcf88abfaffabc88ffff888abf98cebcaff",
  "abc8f8abcf88abc889ffffffabc989abc888bbda88ffcfccfbd88cffffffabfa8aabc888abc889ffdeccef",
  "ccccabfaffabc8ffafc888bbf98cebca8fabc8a8fbd8a8abc8acffffffabfbababcaa8ffeeecffdffffbea",
  "eaffcdeceffeecffffffabc8a8efdeefabc8a8abfaffabd8afaff8a8abf9acebeabfafcf89abff89aacf89",
  "g12/bacf89baefabfffffffacf89efdfcdbaffabaacf89aacf89fedfcfffffffaaffffeeefefbfdfbdaaff",
  "adebcf8g13/eecccdffffffaacd8bafcd89bffe89fecf99facc8deecccdabfeafbacc89aafe89eedecdaac",
  "e99aafeffaacc8fafcc99aafd8defcecfafeababfd999afebbaffffffffc9f9afeabebfeabaffcf98ffdf9",
  "8efcddcaffa98afc899bfd99fefdedcafc998affaffaff89ffff898afff9cffffffbfd999ffddddg12/bfd",
  "999bfffb9ffdb99ffff99fffb99ffddddbffb99bfd999bfd9b9ffdfddbfd999bffbffbffb9fbfd999bff99",
  "dffdb9fbbc988aadb88aac9f8ffffffaacf99aae988facb88fecf88fad988fecdccaffb88aac9f9abc988e",
  "fdfcdbaf988aafbffaac98fbfdf9daaf98cfacb8feecddceedddceecdfdffffffeecdfdeeeffeffffddffd",
  "fddfecddceecddceeffdcffddddefcddcfedfdcefeffeeefffffecddfefcdfceffddcefcfdfaecb88afca8",
  "8aeca88ffffffaeeb8fafca88beca8cfecf88ffeabaeececceefeccaeeaaaaeca88eedeecaecba8affaffa",
  "feacfafca88eeffccfeca8fffffffffddddg14/dfddffddddffdfddffdfddffddddffddddffffddffddddf",
  "fddddffffddffddddffffffffdddg10/dddffffffafc888ffffffaff888ffffffafcf89afc888bfcaf8ffd",
  "f88ffeaaaefccccaffaa8afcf88afca88efdecfffc888affaffbff88fafcf88aff9ccffcf8faad8c8aadac",
  "8aaf8c8fffffffadbc9fad8c8badaf8fedfccffffffeedcccaafbcfaad8c8aafbefeefeccabd8c8aafaffa",
  "ad8cfafd8cfffffffeadadfaaf8f8aaf9c9aaffc8ffffffaaf9c9afffc8bbfacffffff8fafaeaeefcccaaf",
  "ac8aaf8c8aaf8c8eeffccaaf8daaafaffbbf9dfbff9f9ffffffeafacg122/bd9b9fbd999fbf99bfffffffb",
  "f999ffddg12/bbg13/bfb99fffffffbd99dffdfddfbf999fffbfffbdb9fffd999fbf99dfbdbffbbf999afc",
  "88fafc88affffffaac9a9aac88cbaca9afecf8ag12/aafff8aac888aac888ffffddaad888aafaffaac88fa",
  "fca8faaf98cfaca8feefcccaac88bbbd999ffffffafc989bac988baca98fecfccffffffeeccfcaafa8aaaf",
  "8fcffffffeedeccaaf888aafaffaaeaafafc888aaf98cefca8f"]

/-- Packed bitset 24 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask24 : Nat := sunMask% [
  "g14/eg10/bf9fffffffffbfbg10/cdffffdg28/bfdfffffffffbdg12/dg14/afe9ffaefeg21/bfbfffffff",
  "ffecaffffdcg14/eeefffffffffbfdg10/bddffffffffebfffffedeg128/bfd9f8beffa8fffffffff9b9g1",
  "9/effcg30/eg20/dfedfbff8cg42/bffbfbffffffffcfcfffdcceg14/eg12/cceffffffbfc9afffefeffff",
  "bfffffag128/bffbfbbffbg11/bbg10/bbbg42/bbffbbg19/bfbg254/bfffddg28/bbfffffffeffafffdfc",
  "dg12/eeffeffeffeg19/bfdfbdfbffbdfbcg15/effecffffffffbfdbbffffffbfffbfffffffffcccffffcg",
  "14/eeffefeeffcdg20/efb9eefdcdg16/ddg24/bfffbbffffffffdf9fffdfdcg18/efffdcffff98ffffffb",
  "fffdfffffbaffffdcg14/ddddg15/db9g21/b9ffffdddg22/ddffdff9ffffffbffbbfbfdbbfffff9dffdg1",
  "1/dfeafffff8g11/9g11/bffffffffdfafffffecg14/efeg11/bfffffffffcfafffdfbdffffbdg12/effff",
  "eeg46/eg12/effffefffffeg23/eefffffeg13/cbc8aeea99g10/bfffffffbffbg10/eabfffffcg13/eeee",
  "eeeefffcefcfecffffffbfebcfbfebbaeeffccfeceg31/dg21/ddfffddddg26/ddddffffffffddg11/dfdg",
  "18/affaeag18/bffbfbfffffffffaafffffeg13/effeeeefffeffffeaaffffffbffbafbfffbffffbeeg14/",
  "dffdeefdfcfffffffbfbfdfffffffbg18/dg15/effffffefffeefd8fcfffffffbfbg14/eadaffffffffaff",
  "ff9bffffbfffffffbf9ffffffffbbfbg11/afffffcdcg12/effffeffffdcebfaffffffffbff9dfbffbfbff",
  "ffffeffeg130/ddf9fffdbbfffffffbfbbg53/ddfbfbfdfffffffbdbg15/bfbg10/cccfeff88g10/dfffff",
  "fffbg45/dg15/d99fbfcbbffff9ffffeag11/ddfffffbg11/bffffffffbffbg16/dg24/dffbffbg17/bffb",
  "ffbfffffff"]

/-- Packed bitset 25 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask25 : Nat := sunMask% [
  "g25/bg11/bg59/bdg12/dg14/afffffeefeg21/bg48/dg10/bg10/ebffffffdg132/df9bfffa9g10/b9g22",
  "/dg53/edffff8dg47/bffffffffcg47/efffffeg12/eg128/bffffbbg27/bbg324/bfffddg29/bg40/eg19",
  "/bfdfbdfbffbdffcg15/effecg33/dfdg25/eeffeg21/efbg23/ddg24/bfffbbffffffffdf9g25/effffff",
  "fffdg24/dg14/ddddg17/bg22/9g33/dg13/bfffdfffffff9dg14/dg41/dg47/cfffffdg146/bbfffdbg18",
  "/bg49/cfefffffffffefcfbfefffffffcdffcg135/effeeg35/bg35/eg17/bfffffeg20/eg15/dg56/dg28",
  "/efeffffffffaffff9bffffbfffffffbg10/bbg46/eg15/dfbg11/eg134/df9fffdfbg79/bdg33/efffeg8",
  "1/ddbfffdfbffffdffffeeg11/dg18/bg77/bg13/"]

/-- Packed bitset 26 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask26 : Nat := sunMask% [
  "g37/bg18/dg40/bdg12/dg14/afffffaefeg21/bg13/efffffdg39/bg11/bfffffefeg128/bfddfbbfffab",
  "g34/dg51/dfefffff8g48/bffffffffcfdffffeeg28/ecfffffffffcfafffefeg10/eg128/bffffbbg28/b",
  "g324/bfffddg28/bbg10/bfffdfddg19/effeg19/bfdfbdfbffbdffcg15/efffcg33/dfdffffcg20/eeffe",
  "g21/efb9feffeg43/bfffbbffffffffdf9fffdffdg28/dg11/dfffffbbffffddg14/ddddg40/9ffffdddg3",
  "6/bfffbfffdfbfffff9dg14/dg20/dg20/dffffffffdg38/efffffdffdfffffdg138/afff9bg18/bg13/ef",
  "bfffffeg19/efffffefffefffffffbfefcfbfefbbffffcdffcg135/affeebg23/bg10/bfffffeg19/efffe",
  "ffffeffffffffbfffbfbfffbfffffeg19/eeg42/dg27/eg12/bg28/affff9bffffbg18/bbg21/dg24/eg11",
  "/bfffdfbffffbffffffeg134/df9fffdfbg79/bg30/cceffffcag81/dfbfffdfbffffdffffeeg11/dfffff",
  "fbg20/bffbg16/dg48/bg13/"]

/-- Packed bitset 27 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask27 : Nat := sunMask% [
  "g37/bfbg10/cdffffdg30/dg10/dg12/dg14/affffffeg23/bg71/bg138/d9ffffffabfffffffffdg24/dg",
  "51/dffffbff8g59/dffffeg29/ddfffffffffd9bg10/bfffffag131/bfffffbg23/bfbg69/bg254/bfffdg",
  "30/bg10/bfffdfcdg19/effeg19/bfdfbdfbffbdg21/ecg10/dffffffffbfffbfffffffffccdffffcg20/e",
  "effcdg22/bdg48/bfffbbffffffffdfffffdfddg22/ddffffddg16/bfffffddg14/dddg16/dfdg21/b9fff",
  "fdfdg26/dffdg10/bfbfdbffffff9dg23/bg11/dg11/bffffffffdfffffffedg38/efafffdfbdffffbdg13",
  "4/cbfffefafbg18/bffbg10/eag26/eefffdefcg11/ebffbffbfffefffffefeg31/dg21/dffffddddg26/d",
  "dddg21/dfdg47/bg10/bfffffeg19/efffeg17/afbfffbg21/dffffefdfdg38/dg22/effffefddfdg36/ag",
  "20/dffffffffbbfbg17/cddg22/dfeg14/9dfbg11/effeg131/dfffffdg66/ddg15/bg36/ag19/bg61/d9b",
  "fbfdbbffffbfffffag11/ddg29/bg16/dg48/bffbffbfffffff"]

/-- Packed bitset 28 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask28 : Nat := sunMask% [
  "fbfeg10/eg22/bfbfffedfffffceffffcffffffbg15/efffffbdg11/dg16/effffeeg11/ag23/bg46/bg24",
  "/bg137/ef9fbfff9aafffffffffdg23/b9g11/ceg12/effffeg22/dffbf98g22/df9fffffffffdg16/efff",
  "ffffdfffeeg29/dddffffffffd9bffffbbffffbbffffbg123/beff8ffffffffeacg12/dfffffffffbbbfff",
  "fffffcffffffecfffffddg19/bffbbg10/8g10/beefffffffbddf9ffdfdbfbe989fffffffffdfdg14/cfff",
  "fff9bg11/cag16/dcg18/bffb9dfbf9afeffbg11/dfdfffffdg47/dg33/dfffffffdfffdfdffffffafcfcf",
  "bfffdg41/dfffdfdg20/effeg14/eefefbffffffag24/eecg19/bfffbbffffffffec9fffecfdbg17/eeg18",
  "/cdcfffff9dg12/bfeefabffbfbg15/dfdffffffbffbbbffcfffffdfffffddddefffddg16/deffff99ffff",
  "fffff9fffffb9fffff9cfffffffffd99ffdddg16/dfdg21/b9g10/b99g20/d9f9g10/bffffbdffff99dg10",
  "/eeg11/8g11/dg11/bffcfffffdfffffffedffffag23/b9ffffffffcfafffffbdffffbdg127/ecffdefcaf",
  "9feeafbg18/bffbfffeefffffeaffffcfffeffffdg12/eefffdbffff9fffffffffbffbffbfdfefffffeg14",
  "/ddg17/dg21/ddfffddddffffddg20/ddddg21/dfdffffffbfffeg31/bffffbg10/bfffffffeffffag12/e",
  "fffeffffffbg10/afffffbg13/eefffcffdffdfefdg28/dg11/ddffeg18/efffcffdffdfffffffeg25/dfd",
  "bff9ddg24/bbfbg17/dddfffbd9g16/ddfbf9g11/9dfbffbfdfffffffffbg135/bfdg11/dg36/d9g16/ddf",
  "ffbfbfffffffffbg15/bfbffbffdbfffffffffefag10/dffffffffbfffffffcg15/ag37/c9afbffbbffffb",
  "fffffbfffffffdbffddbg15/dfdffffffbfffbbg17/dbfff9bg18/bffd99g16/bffbffbfffffff"]

/-- Packed bitset 29 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask29 : Nat := sunMask% [
  "fbfeg33/bfbg10/cfffffdg29/dg11/dg21/eeg11/ag23/bg46/bg24/bg139/9fffff9aafffffffffdg24/",
  "dg25/effffeg27/dcg63/eg31/ddffffffffdfbg11/bg128/bfff8fffffffffbg13/dfffffffffbfbfffff",
  "fffdg34/bg25/bfeffffffffdffbffdffffbfffbg65/eg18/bffffffbffffeg125/efcfcfbfffdg41/dfff",
  "dfdg20/effeg19/bffffffbg25/ecg19/bfffbfffffffffef9fffecg20/eeg18/cdcg21/effag30/bfffbb",
  "ffffffffdfffffdfddg22/deffff99g16/bfffff9cfffffffffd9dffdddg16/dfdg59/dg10/bffffbfffff",
  "f9dg10/eg12/8g11/dg11/bffffffffdfffffffedg28/bbg10/afffffbdffffbg128/ecfffffcbfffefag2",
  "0/bffbg10/efffffeg21/eeg19/bfffffffffefffffeg128/eg47/bg25/efffeffffffbg10/afffffbg13/",
  "eefffeffdffffefdg40/dg22/efffeffdffdg33/dfdbff9dg25/bbfbg17/dddg22/dffbf9g11/9dg152/bf",
  "dg66/ddg15/bg23/dbg11/ag19/bg61/d9bfbffbbffffbg14/bffdg26/bfffbg43/bfffbg17/bffbffbfff",
  "ffff"]

/-- Packed bitset 30 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask30 : Nat := sunMask% [
  "fbfeg33/bfbfffeg12/effffffbg15/eg35/efffffeg11/ag23/bg71/bg139/bfffffbg48/eg13/eg33/eg",
  "249/effefffffffffaeg22/bbbg15/eeg26/bg25/beefffffffbfffbg38/eg20/eg17/eg18/bffffffbfff",
  "feg125/efefffbg72/eg22/bffffffag25/eeg23/bbg10/bfffffffbg17/eeg45/eg30/bfffbg19/eg22/e",
  "ffffbg17/bfffffbg11/bg58/bg23/bg23/bbg11/eeg11/ag23/bffeg13/efffffag23/bbg16/bfffffbg1",
  "28/eefffefebfffefag20/bffbfffeeg11/eg21/eeffffbg24/efffffeg128/eg47/bfffffffeffffag12/",
  "efffeffffffbg16/bg13/eeg11/eg65/efffeg42/bffbg26/bbfbg45/bfbg165/bg51/bg23/bg25/bfffff",
  "fffbg11/eg19/bfffffffeg15/ag41/bffbbffffbg44/bffffbg18/bffffbg18/bffffbg19/bg10/"]

/-- Packed bitset 31 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask31 : Nat := sunMask% [
  "fbf8fbg11/9ffffffffcdfdfffffffbdbfbffdfffffeffbffdffdfbfbfbfbc8fbffffffffdeffffc8f9fff",
  "fffffdfffffd9f9fffdfdfbeaffeefcffffffffaaf8bffffffffefdffffffffbffbbg10/cbffefcfffffff",
  "fbbf8bg13/afffbg11/bffffbffebfbbfeefeg134/baffabfffffffeffdg15/dffffffddffefdfffeffefb",
  "ad9abffffffffdg15/bedf8fbfdfdbbbff8g33/cfdfffffffffdffbffcffdffcfcfefefefffffffffcfa9g",
  "16/cdffffffefcfafffdffdffff8defcf9g121/abfffbffffffabfag23/bfbg11/beffeffefffffbbfag15",
  "/bg19/bffaffbffeffag242/afcf8bg31/bffbbffffffffefabefdfcdbbffbbbbffb9fffffffedfcg13/ee",
  "efefbfdfbdbbffbfefcf8g16/ecdffffffeecddg14/ecfffffcccfefccddabffafbecca9ffffffeedecdba",
  "ced9ffffffaecf8fffdf99eefdcdffffffafeebbffffffbfffbfffffffffddfdffffffbfffbbffcffdffdf",
  "9befcdddafffbbbfccb9ffffffffdedfefcf99ffffffafff9ffffd99ffff9dfffffffffddg21/ddddg17/d",
  "g20/ddfdffffffffdfddfffffdg14/ddddffffddffffffbbffafffffffabfffdffffffefcffdffffffffdf",
  "fbffcfffffdfefffcfedafffabbbcff9ffffffefdfedbbffbfffffffffefefffdfbdg132/aecf8fffffffa",
  "ffe8fffffffeeefdfffffffbfdffffecfffffeebfeeefcfeeffefbeeeafffffffeedeffafffafffffffafe",
  "fcfbfffbfefffcffeceeg27/dfdfffffffffdfdfffdffdffdddfffddddg22/ddffddddg21/dddffffffbff",
  "8cbg32/dbfbffdffdffeeabffeccfefffffffcfa9ffffffefdeffffccf9ffffffbfff8fbfdf99bfffefffc",
  "f8faafbffffffffaaf9fdfffffffedfffffffffbfdg15/eeddfdfffffffaf9fdffffffeefffdafd9fdffff",
  "ffbfffffbfddffffffffeadbffaafafbffffffbbfffbffffffeeffddffffffbbfbdffffffdfffeebeefcdd",
  "aefbebbaffe9fffffffeffdfeafaffffffffbfffdfbffff9ffffffeafeg125/9fbfffffffbfdfbg10/ddg3",
  "5/bg16/ddfffdddg10/dffffffffbf9fdfffffffbf9bbffffffaff8abffffffefcdfdffffffbbdfbbffcg1",
  "5/aafffbffdffdg11/dg12/bfdfbfbfdbbfaffbadfefaafeeffeg19/efeg10/bffbffeeg10/efeffebfbef",
  "fafeg14/eefaafffffffeeefeffffbbfeaffffffffbf"]

/-- Packed bitset 32 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask32 : Nat := sunMask% [
  "g27/dfffffffffbfbg47/dg10/dg12/dffffffffeefcg11/eg20/bffbg11/cg32/bg23/ebfbfffefeg138/",
  "abg10/dg22/ddffffffffeffeg31/bedf8ffffffffbff8g35/dg12/bffffffffcfcg35/cfffffffffcfeg1",
  "54/bg23/bfbg43/bg25/bg248/efffcg35/bfffffffffefefffffffbbffbg14/effcg23/bffbffbfffcg19",
  "/cdfffffffffddg21/cccfffffffbbg16/eeffcdbafefbfffffffecfcfffffb9eefdcdg42/bfffbbffffff",
  "ffdfdg29/dfefff9fffffffbfff9fffffbbffffddg88/ddg28/ddg56/dg32/dg14/effffffffdg132/efcf",
  "cg11/9g11/dfffffffbg23/efffeg19/efffefffffffbfefcfffffbfefffcfffcg53/dddg34/ddg22/dfdf",
  "ffffffffccg34/bfbfffffffffeefffffffeg17/effffffffcfbffffffbfff9fffffbg91/eefffdeff9g32",
  "/effeg24/dfffffffbbfbg11/eeg10/bg15/effdffafaffffffffbfffdg13/effeg125/dg11/dfbg10/dg3",
  "6/bg16/ddffffdg34/dg11/8ag10/dg70/dfbffffbbffffbaffffag39/bffbg20/bg26/bg17/bg13/"]

/-- Packed bitset 33 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask33 : Nat := sunMask% [
  "fbfdg23/dfffffffffbfbg10/efffffdffffbfbg22/ddg10/dg12/dfffffeffeffdfffffffffbfag20/bg1",
  "4/efffffcg26/ag24/bfffffffeg135/bffabfffffffeg26/dg11/eg32/eff8ffffffffbff8g48/bg10/df",
  "ffefeg29/cfffffffffcfag11/bg128/bfffbfffffffbfbg23/bfbg43/bg25/bg248/efcf9g35/bbg10/bf",
  "ffdfddg19/eg22/bfdfbdfbffbg22/ecdfffffffffdg22/ccdfffecffbbg16/eeffcdbffeg10/cfcg19/ef",
  "effbg21/dfdg10/bbffffffffdf9fffdfddg22/dfffcf9bg16/b9ffffddfffffffffddg22/dfdg74/dffff",
  "fffddg10/eg12/dg11/dg11/bffffffffdfffffdfedffffag18/dffffbg11/efffdfbdg132/eecg12/eg20",
  "/bg13/eeffffefffeg17/eeffffeg17/bg12/efeg53/ddfffddddg23/dffdddg22/dfdg10/ebg46/bfffff",
  "efeg17/eg10/bffffffbfffbfbfffbg13/eeg11/efdfdfffffffeg30/dg22/efffdefdg34/afffbg19/eg1",
  "0/bbfbg17/effbffbfbg13/effdfeafaffffffffbfffdg13/effeg125/dfbfffffffbfdg49/bg16/ddg39/",
  "dbg10/cg11/dffffffffbg61/dfbfbfdbbffffbfffffag42/bg47/bg17/bffbg10/"]

/-- Packed bitset 34 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask34 : Nat := sunMask% [
  "fbfbg13/bffffffffeg12/bfbg25/bfag11/eg25/bfffffffbeaffeg11/eg23/bffbg11/eg17/eg35/bffe",
  "fffffeffeg268/eg14/bg10/eg17/ebg40/eg128/bg10/effbg23/bfbg18/efffffbbfag38/effffffffag",
  "242/efefbg35/bg19/bbffbfbfffbffffffffeg26/bfffffbg33/eg24/eefffffffafffeffefeefffffffe",
  "efeeg13/bfffbfffffffeeg79/eg11/eg170/eg13/eg33/ag10/bg168/efffafffffffeg13/efffffffffb",
  "g23/efffffbfffag35/bfefffeg130/beg46/eebffffffefffffffffabffffffeffeg14/bfffbfffffbbff",
  "ffeg43/bg30/afbffffffffeeg16/bg23/eafbg32/bbfbg11/eeffffffffefbefbaffeffffffffeg16/bg1",
  "7/eafeg125/bg13/bg47/bg43/bfbg11/bbfffffffeffbfbffffffffefffffffffbbffbg59/bffffbbfeff",
  "baffefafffeffeg21/eg10/bffbg20/bfbg56/"]

/-- Packed bitset 35 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask35 : Nat := sunMask% [
  "fbf9g13/9ffffffffdg10/bfbg10/effbg14/dcg11/efffffdfbg23/dfbeaffeffdg32/bfffbg28/eg14/a",
  "fffbg16/bffefffbfeffeg283/bfffffdffffeg17/edg16/eg18/dfffffdg127/bg11/bfbg23/bfbg11/bf",
  "fffffeffffffffeg35/bffag251/efef9g32/bffbbg37/eg26/bdbfffbg23/cdffffffefcfdg15/cfffffc",
  "fefffffffbbffbffeddedffffffeeffcdbfcfdg19/eeg36/dg13/bbffefffffdffbffffffefffbfffdcfdf",
  "ffffffffedfefcf9g17/99ffffddfffffffffddg21/dfdg18/dg57/dddg16/eg12/dffffffffcg14/bffcf",
  "ffffdfeg11/afffdg13/edffffbg17/bdg132/eeef9g11/dfffffffeeefdfffffffbffffffecfffffeg16/",
  "eg10/effeffafffbg17/bfefffdfffdg29/dg17/dffdffdg32/dg27/dfdfffffffffddg42/dffeffffffff",
  "fefffffffdffdffffffeffeffffcdfbg16/9dbfffffffdf9feeg11/af9fdffffffffdfffffffffbg30/eg1",
  "1/efffdefdg28/bffffeafbfffffffffbg10/eeffdfffffffbbfbfffffffdg12/aefbefffffedfffffffef",
  "fdfeafag26/eafeg125/9fffffffffbfdg12/dg54/dg25/bf9fdfffffffff9bg10/9fbffffffefcfffffff",
  "ffbg23/ag10/dg11/dg21/bbfaffbaffffaafefffeg19/eg12/bffbg19/effbeffffeg18/bg19/ebg10/"]

/-- Packed bitset 36 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask36 : Nat := sunMask% [
  "fbfef9fffffffafff9g19/bfbfffedffffbeffbfecffdfbfaf9fedefffffffffefeffffdffbg25/efeffef",
  "fcfffffffffbf89g19/bfff9g11/dfeffcffffffffeg17/bffd9fbffbg11/bffbbffbfeffeg137/9abffff",
  "ffeeg15/bfffffffbffdbffffffefffefffffefffffffefffcfbbfbfbbffbg12/dffffdcg43/bffffbffff",
  "fdfffffdffffefffffffefffedg18/bg11/bfffbdffffbdefffbg121/ebedf9fffffffbf8ffffffffefcff",
  "dfffffffffbfbffcffffbcffbeffcffeffffdefdcg15/bfffffffbg11/9ffbffbfffffffffbfffbg30/bbf",
  "ffbg24/eg23/ebg10/bffffffbffffefffffeffca9fffffffffdefffffffeg28/bfffdfdeffefdg12/effe",
  "efffffffag14/dfdfffdfdfffeffefcf9dg31/bffbbfffffffbdf9defffddg19/eg10/aag10/bfdfbdbaff",
  "bg22/ccdffffffefcfffffffffbfff9bfffffdfbef9deecdcdbbffbffeddedffffffeefecdbfdfdfaeg28/",
  "efeg23/cffdfffffffffbbfffefffffdf9dffddddefffbfffdcfdg10/dfffd99feffbg12/9dffff9dfffff",
  "ffffd9dg20/dffdfffffffffbbffffffdfffffdffddfdfffbfdg21/99g16/9dffff99dg10/eg10/9f9ffff",
  "ffffcffdfffffffffbfbffcfffffdf99ffcfcdfffb8fffddg12/cdfffd9bg14/df9dg132/eecg12/afffff",
  "fffeeefffffffffbffbfffeefffffefffefeffffffeffeeg10/eefeffbfdbfffffbffffffffbffbfffefff",
  "ffefeg28/dffdg14/dffdffffddffddddffffddg17/dfffddg22/dfdffffffeffccg19/eg22/dffefbfefe",
  "dcdeffef9efdfedffffffeffeffffddfbbg11/bfdf9dbfffffffff8feeg11/efdfdfffffffedffdg13/edf",
  "fdffffffeedddffffffffeg11/effddffdfdffeg29/bfdf9g30/bbfbfffffffdfffffffffdddbffbd9fffd",
  "fdg10/dffbf9ffbbg23/bg137/bfddg44/bfff9g17/dfffffbg33/db9fffffffff8fbffffffefcffdfffff",
  "fbfffffffcg15/affff9fffdfdg11/dffffffaffbffffffffbfdbbfbffbaffffaafefffeg19/efefffffff",
  "ffbbfbbbfeeg10/efeffaffaabfefeg14/bffbbbeg14/bbfbafbafffffff"]

/-- Packed bitset 37 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask37 : Nat := sunMask% [
  "fbfeg33/bfbffffdfffffefffffdffffbfbg17/effffdg30/effeg12/bffbg19/bfffbg43/bfffbg20/bff",
  "bg143/abg34/dg11/eg13/eg27/dffffdcg65/eg47/bfffffbdg127/bfff9fffffffff8g13/dfffffffffb",
  "fbffffffffdffffffcg27/bg25/bg248/efcfdg32/bg14/dfffffdg20/eg22/bfdffffbg26/cdg18/bfffb",
  "bffffffffef9fffedfdbbffbg13/eeffcdg36/efeg26/dfffffffffbbfffefffffdfffffdddfeg21/dfffd",
  "f9g17/9dffff9dfffffffffd9dg23/dg26/ddfdfffbg41/bdfffff9dg10/eg12/9g11/dg11/bffcfffffdf",
  "bfffdfedffffag17/edffffbg15/dfbdg132/eecg12/ag20/bffbfffeefffffefffffeg21/eefeffbg24/e",
  "fffffefeg54/dg30/dfffddg22/dfdg10/eg47/bfffefffeg17/eg10/bg16/bg13/eeg11/efdfdg38/ddg2",
  "1/efffdffdg36/dfdg30/bbfbg20/bffbfbg16/dffbf9g165/bfdg45/bfffbg17/dg39/dbg10/cg20/bfff",
  "ffffcg15/ag41/bfdbbffffbfffffag42/bg23/bg23/bg17/bffbg10/"]

/-- Packed bitset 38 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask38 : Nat := sunMask% [
  "fbfeg33/bfbfffeffffffefffffeffffffbg17/eg33/eg17/bffbg23/bg47/bg20/bg490/ebeffbfffffff",
  "ffag23/bfbffffffffeffbfffeffeg47/bffbfffffffffbfffbg96/bffffffbffffeg125/efeg99/bfffff",
  "bag26/eg23/bbg10/bfffffefbfffbg13/eg80/bbg19/efffbg23/bg17/bfffffbg11/bg82/bbg16/bffff",
  "fbbg11/eg12/bg23/bffefffffffbbffefefffffag23/bbg16/bg133/eeeg12/ag20/bffbfffeefffffeff",
  "fffeg21/effeffbg24/efffffeg124/eg51/bfffffffeg17/eg10/bg16/bfbg167/bbfbg45/bfbg165/bg7",
  "5/bg34/bbg30/bfffffffeg15/ag41/bffbffbffbfffffbg38/bffffbg18/bg23/bffffbg19/bg10/"]

/-- Packed bitset 39 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask39 : Nat := sunMask% [
  "fbg15/bg19/bfbffffdfffffeffbfffffffbfbffffdeg11/efffffffbg27/efffffdg36/9g46/d9g16/bff",
  "fbffbffffeg278/bffffbg24/eg47/eg126/bg13/9ffffffffefdg12/bfbffdfffffdffbffffffefffffef",
  "dcg38/bg251/efef9g32/bffbbg60/bfffbfbfffbg23/efffffffefcg23/efffffffffbbffbffeddefffff",
  "ffefffcfbfdfdg31/efeg23/cg12/bbfffefffffdfffffffffefffbfffdcg12/dfffd99g17/9fffffdg10/",
  "ddg21/dg61/dg16/ddg17/eg10/9g10/eg12/bfbffcg18/b8fffddg12/cffffd9bg14/df9g133/eecg21/e",
  "eefffffffffbffffffeefffffeg15/eeg10/effeffbg24/eg36/dg17/dg42/dg23/dg12/dg55/efffffefd",
  "fffffffffefffffffdffbg12/bfdf9fbfffffffff9g122/bg34/bbfbg42/dffbf9g165/bfddg72/bg33/db",
  "g10/9ffffffffefcfffffffffbfffffffcg15/affffffffdg32/bfdbffbffbaffffaafefffeg19/eg14/bg",
  "20/effbaffffeg17/bbg20/bg10/"]

/-- Packed bitset 40 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask40 : Nat := sunMask% [
  "fbfefffffffffbfffbg19/bfbg10/effbfffffffbfafffffeg11/efffffffbg43/bg26/bg47/bg20/bg291",
  "/bg199/beg12/bg10/eg12/bfbffeffffbeffbg15/eg51/bg107/bg13/ebg117/eg34/bg11/bg86/eg32/b",
  "ffbffffffffbffbg57/eg23/eg12/bbfffeg19/bg23/bg17/bg137/eg10/bg10/eg12/bffffefffffffbg1",
  "0/bag17/efffffbg17/bg134/eeg22/eeg16/eefffffeg12/eg17/eg27/eg182/bg36/bg16/bg11/bg160/",
  "bg47/bg165/bg75/bg34/bg21/eg17/eg66/baffffbag40/bg23/ag23/bg21/bfbffffffff"]

/-- Packed bitset 41 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask41 : Nat := sunMask% [
  "f80805f33b3fff0850f22a26f2084ff04804ff0880f00800g13/0fb48faaafaffffffff2840g19/4fc46f0",
  "0c38ffffff10ff0cf2faa9cffe5d00fa0e02fe0a02fa0c08fa0800fa184ffe6cffffff20ff1998fa88ffff",
  "ff11fb59g19/4fe4e41fa3ag12/1135198f00584464460300f48000140900012622224ff260ffffff20234",
  "09a8888ffffff10f040g19/4f547511571ffffff5f7d555f575ddf5555dffddfffffff7f57575f55555f55",
  "555fff75ffffff7f7755ffddfdffffff5f5755g21/5575f5575ffffff91ff158488888f08f0802816f28a1",
  "8800804f93911888f88cffe64ffffffa0fb00faaaaag31/4fc4fc10930ffffff99888f8b8888cf08501328",
  "0623222201000cf904400310006ff272ffffff2123f0998f88fffffff72f72g19/5f446f10130ffffff142",
  "806f021088fe8d8afb88e0223808fa88f0f20f0002000g12/303300baeaaag31/4f446446474ffffff988f",
  "8d999fd99fffd998afce9a8ff8f88fff988f899f8f8fdfffe8ffffffbfbf9f988fa8ffffffb88fc8g19/ef",
  "feed88fb8fffffff2fe26f6f72afff77ff2f6fffff622f2f626faf662f2f622fff662fffffff2f722ffffb",
  "ffffffff2f662g19/7f777f2f6b2ffffffd8889f89899f8facdfffffff8a889fdcfcdf88889f88989g13/b",
  "9bf9f9f999fffffff9888g21/cfcdfc888bg13/070a88ffffff456f562b22320f4004ffffff232f22fff6e",
  "6ffffff2ff32099c88cffffff9998c8g19/5f446414030g14/645cef66764fe456cfccdc4f44554f44546f",
  "66766fff76ffffffef6754dfccddffffff5f4455g21/4f65ff474ffffff1f88844fcdccaf2bfa0fa886ff0",
  "8a1ffffff2f88818ff880fffae0ffffff2f2f809f9999ffffffdf5cc4g21/cc6g12/110f04f222faff02f0",
  "002226c20202000204aa22260f0610g12/203300f88a89ffffff500f60g19/4f646f00230ffffff71ff045",
  "1ff19cfff5040ff0642ff0040ff0cffffff40ff004fff60ffffffe8ff88daff88ffffff50ffe1g19/4ff47",
  "e2ff32ffffff545c4f55555dcfc457446447cecfcdcf45f5cc46454444454ff665ffffff646745g12/5f44",
  "45g19/efecf4646f5ffffff111d55151159ffffff5f31f71351511911dd19115fb999d9ffff71ffffff7f7",
  "777g12/119151g19/5f55f511171ffffffbffa2eaf222aef6f76ff62f6af6223ffffffefaaaaafafaaeff2",
  "f2ffffffef2366bfafaaffffffbf22e2g22/77ef263fffffff10280422222a8f005000201613111f202014",
  "19911144f5f44ff260g13/8888cffffff1010f0g19/4f5474001fffffffff8f88cfa226aff0fd0f02006f2",
  "0000f11195f8f204f100f0fff268fffffff02300f888c8fffffff48040g26/1131g126/10082c01f02c8f0",
  "f79f1313f62222afa88fc0ff02f4080284fff68ffffff202328d888e8fffffff00f68g19/4fc6e622a3aff",
  "ffff9f88fc8888f88f8af888acfe8f88f88888fc8888ffefccfccffag14/df8ffaffffff9888f8g19/dfdf",
  "fcfa8f8ffffff5c6d64842038cf64740f2026022020002024082222002020fff260ffffffa9abfa98a8a8f",
  "fffff113060g21/666g12/"]

/-- Packed bitset 42 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask42 : Nat := sunMask% [
  "f00805f33b3fff0850f22a26f2080ff00804ff0800f00800g13/0fb00faaafaffffffff2840g19/4fc46f0",
  "0830ffffff10ff0cf2fa29cffe5d00fa0e02fa0a02fa0c08fa0800fa184ffe6cffffff20ff1998fa88ffff",
  "ff11fb59g19/4fe4e41fa3ag12/1131198f00504464460300f00000140900012222224ff260ffffff20230",
  "09a8888ffffff10f040g19/4f547511131ffffff5f7d555f575ddf5555dffddfffffff5f57575f55555f55",
  "555fff75ffffff7f7755ffddfdffffff5f5755g21/5575f5575ffffff91ff158008088f08f0802816f20a1",
  "0800804f93911888f88cffe64ffffffa0fb00faaaaag31/4fc4fc10930ffffff99888f8b88888f00501320",
  "06232222010004f900000310006ff272ffffff2123f0998f88fffffff32f72g19/5f446f10130ffffff102",
  "806f021088fa8d88fb88e0223008fa88f0f20f0002000g12/303300baaaaag31/4f446446474ffffff988f",
  "8d999f999fffd998af8e9a8ff8f88fff988f899f8f8fdfffe8ffffffbfbf9f988fa8ffffffb88fc8g19/ef",
  "feed88fb8fffffff2fe26f2f72afff77ff2f6fffff622f2f626faf622f2f622fff662fffffff2f722ffffb",
  "ffffffff2f662g19/7f777f2f632ffffff98889f89899f8fa8dfffffff8a889fdcfcdf88889f88989g13/b",
  "9bb9f9f999fffffff9888g21/cfcdfc888bg13/030208ffffff456f562322320f0004ffffff232f22fff66",
  "6ffffff2ff320998888ffffff9998c8g19/5f446410030g14/645cef66764f6456cfccdc4f44554f44546f",
  "66766fff76ffffff6f6754dfccddffffff5f4455g21/4f65ff474ffffff1f08844f4dccaf2bf20f2886ff0",
  "8a1ffffff0f08810ff880fffae0ffffff2f2b809f9999ffffff5f5cc4g21/cc6g12/110f04f222faff02f0",
  "0022260202020002042a22220f0210g12/203300f88a89ffffff100f60g19/4f646f00230ffffff51ff045",
  "1ff19cfff5040ff0642ff0040ff04ffffff40ff004fff60ffffffe8ff88daff88ffffff50ff61g19/4ff47",
  "62ff32ffffff545c4f55555dcf4457446447cecfcd4f45f54c46454444454ff665ffffff646745g12/5f44",
  "45g19/efecf464675ffffff111955111159ffffff1f31f713115111115519115f9999d9ffff71ffffff7f7",
  "777g12/111151g19/5f557511171ffffffbffa26af222aef6f76ff22f6af2223ffffffafaaaaafafaaeff2",
  "f2ffffffaf2322bfafaaffffffbf2262g22/77ef223fffffff10280422222a8f005000201613111f002014",
  "19111144f5f44ff260g13/88888ffffff1010f0g19/4f5474001fffffffff8f88cf2222aff0f50f02006f2",
  "0000f11115f8f200f100f0fff260fffffff02300f88888fffffff00040g26/1131g126/10082c01f0288f0",
  "f79f1313f22222afa88fc0ff02f0000284fff68ffffff2023289888a8fffffff00f68g19/4f46e62223aff",
  "ffff9f88fc8888f88f8af888a8fe8f88f88888fc8888ffcfccfccffag14/9f8ffaffffff9888f8g19/dfdf",
  "fcfa8f8ffffff546d64002038cf64740f2026022020002024082222002020fff260ffffffa9abfa98a8a8f",
  "fffff113060g21/666g12/"]

/-- Packed bitset 43 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask43 : Nat := sunMask% [
  "fcfcdg20/bbffffffc9fffacg21/cffddfbaeg39/eafbdg15/effffffff8ffeffffffffdfffff9ffffdfff",
  "fffdffffdg11/99ffefbg36/cffefbg12/dffd99ffffffcfeddfbfbffdcffc9f9fbdf9g20/aff9g44/bdfb",
  "ffffffdffddfffffddffffffdffddg25/dg20/dfdg36/dffdffffffff99ffdfdcfcdfffffffddfdffffbfd",
  "ffffddff9bdffffffffcg18/bbg40/bbdffffffff9faedfdffed9ffffff9faeffbfbfbbdfffbfffaeg22/a",
  "g59/befffaffbbffffffbfbfbfbbbfbbffffbfbfbffbg19/bbffbbbfebbg36/eefeffffffff99afffd9g10",
  "/99bfffdbfff9ffffff99aff9g24/9faffdg36/dfeffdg126/d8acdfd9fd9g26/9adg21/bbfff9fbdbg37/",
  "cafdbg17/bbffffffffefffbbbffbg35/bfbefbg42/bg24/efefffffffffdfffdg13/eg13/efffdffffdg3",
  "9/dfdg133/afefbfffffff8beffdbbfdbcffedffaaeg21/8bfd9f9bef9g37/baffbg246/9ffdffddfdddff",
  "ffffdffdffdbffd9dffdffd9fdg69/bfffbg34/bbffffffffbffbg26/bfbbg40/bg14/afebfffffff88fc9",
  "f9bffffeffc9f99fdffffffffeg18/9fcbg50/8ffdffag29/8g24/effff9g44/bg129/aeffdffcfdffffff",
  "ffbdg11/cg28/afffdfecg52/acfff8fcfbfffffff8acffffbffbfffdfff8bcg28/eg52/ceffffcfcfdfff",
  "ffffffdbffbffb9fffffffaaefbg20/ag57/"]

/-- Packed bitset 44 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask44 : Nat := sunMask% [
  "g25/bbffffffcbfffaeg21/cffdffbaeg40/eg27/8g11/dg35/9g59/dffd9dffffffefefffffbfffeffebf",
  "ffbff9g23/bg45/dfbg17/dfffffffffdg47/dfdg36/dffdg17/ddfffffffdffdffffbfdffffdffffbg72/",
  "dg10/bfffdg11/9fbfffffbfbfffffbfffbg203/afffddg10/99bffffbfff9ffffff99aff9g24/dfeffdg3",
  "6/dfeffdg127/aeg35/eg27/bfffbg37/eag150/eg238/dfeffffffffcffeg27/cfffdfdfffdg295/dfddd",
  "fffffffffdfffbfffbfffdfff9g110/bfffffffffbffbg26/bfbg41/bg17/bfffffff99fc9ffbfffffffcb",
  "f99g29/9fcbg50/9g35/8g29/9g44/bg129/afffdffdfdffffffffbdg11/eg32/dfecg52/bffffdfdfbfff",
  "ffffbbdffffbffbfffffffabeg81/ceffffdfdg11/dbffbffb9fffffffeeeg80/"]

/-- Packed bitset 45 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask45 : Nat := sunMask% [
  "g33/cbfffadg27/baeg40/eg27/affeg14/bg32/eg38/eg17/dfffbdffffffeg14/ebffffff9g23/bg47/b",
  "g17/dffffffdffdg26/dg20/dfdg54/dffcffffffffdffdg11/dfffbfdg27/bg41/bg12/afffdg11/9fag1",
  "3/bfffag23/ag59/bfffffffbbffffffbfbfbg13/bffffbg19/bbffbfbffbbg289/befffffffbg27/eg22/",
  "bffffbfffbg37/efffbg145/efeg27/eg13/effffffffdg175/efefffffffffdfeg11/efffeeg22/efffff",
  "dfefdg295/dfdfdg17/dfffdfff9fdg73/bg44/bffbg26/bfbbg40/bg14/efebfffffff89fcbg10/cbf99f",
  "dffffffffeg18/9fcbg161/bg129/affffffeg10/bg41/efffffeeg52/affffcfcfffffffffbbdg11/dfff",
  "abg82/ceffffcfcg11/dbg14/eeg23/ag57/"]

/-- Packed bitset 46 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask46 : Nat := sunMask% [
  "g33/eg95/effffffff8g47/dffffbg41/bg136/ddfffffffffddg46/dfdg49/9fffffffddffffffffdfdff",
  "ffbfdffffffff9g71/bbg11/bfffffffdbffffff9fffffbfbfbbffffbg92/eg61/eg51/baffffdg10/99g1",
  "6/99aff9g26/affdg169/8effffdfddg26/9eg27/9ffdbg428/dfeffdfbffbfffeg33/dbff9g295/dfdddg",
  "16/dbfffdfff9g110/bbffffffffbffbg26/bfbg41/bg25/89fc9f9ffffffffcff99g29/9fcbg161/bg129",
  "/eg119/effffffcfbfffffffffdffffbffbffffffffbeg200/"]

/-- Packed bitset 47 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask47 : Nat := sunMask% [
  "fffdg29/cbfffag22/efffffbaeg40/afbg16/effffffffag17/bffffdg24/dffefbg36/effffbg126/dff",
  "dfffffffdg57/dfdg48/bdfffffffdg27/9g30/bg40/bbfffffffff9faffffffefbffffffbfeg13/bfffag",
  "83/bffffaffbbffffffbfffbg11/bfbfbffbg19/bffffbbfebg37/eeg250/d9edfff9fdg27/9eg22/bffff",
  "9ffdbg37/efffbg17/bg102/bg77/dg175/efefbg12/dffffffffefffeg23/effffffbff9g288/9ffdfffd",
  "fdfdg12/dffffffffdffddg75/bg44/bffbg26/bfbg41/bg25/bbffbfdffffffffcbf9bg29/bfcbg161/bg",
  "129/eg119/edg15/bg13/dfff8bg82/ceffffcfcg12/bffffffdfffffffaaffbg78/"]

/-- Packed bitset 48 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask48 : Nat := sunMask% [
  "fbfag11/bfbffeg10/bfaffffebfbg25/beafbffffffffeeg23/efffbeefbg15/affefffffafffbg10/abf",
  "affbbbffffffeffeffffffffbfffbbfffabbg33/effeffabbg246/bfffffbffefbg25/bfffbffffffeffeg",
  "19/bg31/efefffbeffbffffffbfeabfbffafbefffffbfefbg10/bbfffeg21/afebffbfefbg34/effffebbb",
  "fffffffefbbffafffbaffbffafffbg10/abfaffbfbg18/bafbbbbafabg32/efeffeefeg129/bfefffffffb",
  "g19/bffbffffffbfffffffffeg18/bg10/eg27/bfebbffffffffeabfbbfbffag18/efefffbebbg19/bbffb",
  "fbffbbffffffffeeeg26/effabg58/effffffffaffbbbbbeabg10/eg26/efeafbg24/eg29/eg13/efffffe",
  "eg10/eeg29/eg10/eeg47/effffffffefeg42/eg14/bfefbffefafbfffbffffefbg10/abfaeebbg19/aefb",
  "bbfeeafbg31/efeg135/efeffffffffefffffefeg16/eefffffffffeffeffffffffeeeg42/effefeffffff",
  "fffbg10/bg24/bg16/bg59/bffffffbffaffbffafbffffffffeg27/effafbffffffefebffffefbbfffffff",
  "feeg30/bg13/bafafbffffffafeg10/afabfbbfbfbffffffeffeg15/aeabffffffffefeg21/eg19/abg17/",
  "bg16/bbg10/ag11/bbg46/bbg130/bffbffbffbffffbg18/bffbg13/bffffffbffbfbfbfffbg37/bfbfbff",
  "ffffbffbffbafaffaffbfbafeg10/afaffbaefffffffffeffag27/eeeg26/efeafffffffffeeffffefaffe",
  "fffffffffbffffffffaffbffaebbg10/bffffffffebebg17/eg23/eg14/"]

/-- Packed bitset 49 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask49 : Nat := sunMask% [
  "fbg31/eg33/beeg11/eg28/eg27/ag17/bg11/eg20/eg38/eg260/eg27/bg10/eg60/beg11/eg17/eg13/b",
  "g27/efffffefbg39/eg20/bffffffag17/bffffbg19/bfffbbbfeg38/eeg252/eg58/bffffbfffbfffffff",
  "fefeg30/bg73/bbeebg10/eg56/eg29/eg13/eg188/bffffffffeg40/efffbfefffbg299/bg24/bg76/bg7",
  "6/bbg40/bg16/effffffffag14/ebfbbg10/eg18/afebffffffffefeg150/bg256/eg10/eg12/efffbg43/",
  "eg39/eeffffffeg12/bg39/eg57/"]

/-- Packed bitset 50 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask50 : Nat := sunMask% [
  "fbfbg16/eg18/bg27/beag11/eg50/efffffag17/bffbffffffffeffeffffffffbffffffffag38/eg288/b",
  "fffbffffffeg22/bg37/bfffbg127/efbffffffffaffbffag20/bfbg18/baffffbbfag38/eg253/ebfffff",
  "fffag26/bbg19/bbffbfbfffbffffffffefeg30/bg58/effffffffbfffffffeeg11/eg26/eg29/eg29/eg1",
  "3/efffffeeg11/eg158/bfeg12/bg23/bbg19/affbbffeebfbg180/efffffefeg27/eg11/eg95/bg76/bff",
  "ffffbffbg44/effafbffffffefffffffefbbfffffffffeg30/bg25/bg17/bbfbffffffffeg18/afabfffff",
  "fffefeg41/bg35/bbg10/ag11/bbg47/bg130/bg13/bg35/bfffffffffbg45/bfbfbfffffffffbffffffff",
  "affbfbafeg15/bbg13/bg29/eg26/effbfffffffffeeg19/bg14/bfbbg19/ebebg56/"]

/-- Packed bitset 51 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask51 : Nat := sunMask% [
  "fffbg27/bfag33/beg41/eg18/affffffffafffbg11/bfbg33/bbg36/efffbbg246/bg36/bg10/eg60/beg",
  "18/efbffffffbfeg13/bfffeg84/bfffafffbffffffafffbg13/bffffbg19/bffbfbaffbg37/eeg257/bfb",
  "ffbg24/beg22/bffffbfffbg41/bg75/eg42/efbg24/eg29/eg13/eg184/efbfbg25/eeg28/eeffbg288/b",
  "g112/bg15/eg60/bbg40/bg25/bg12/bfabfbbg10/eg18/affbg113/bg47/bg136/bg61/bg48/bffbfffff",
  "fffbffffbafeg15/baefffffffffeg80/bg12/bg14/bg82/"]

/-- Packed bitset 52 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask52 : Nat := sunMask% [
  "fbfbg13/bg13/bfffffffffbg25/bfffbffffffffeeg29/efbg24/afffbg11/bfafffbbg22/bfffffbbg36",
  "/efffbbg283/bfffbffffffeg22/bg37/bfffbg127/efbffffffffefffffag17/affffbg19/bffffbag40/",
  "eeg161/bfffffffffbfffffffffeg59/eg20/eg20/effffffbg20/bffffbfffbffffffffeeeg30/bg58/eg",
  "12/bg16/eg29/afbg24/eg29/eg13/eg17/eg196/eefbg26/efffbg288/bg35/bg76/bffffffbg19/eg27/",
  "effeg18/bbffffffffeg31/bg25/bfeg12/ebfbbfffbffffffeffeg15/affbg10/eg41/bg18/bg17/bg10/",
  "ag12/bg47/bg144/bg53/bg48/bffbg13/bafeg10/afeffbaefffffffffeffag27/efeg60/bg14/bffbg10",
  "/bfffffffffbg58/"]

/-- Packed bitset 53 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask53 : Nat := sunMask% [
  "f8f9efffffffffbdg10/afeffbffaeffafedg25/bag41/bfbg14/bfabffffffdabffbecffffecffffeafff",
  "fcg11/eg12/dg45/bbg137/ddffdg55/dg48/b9fffffff9bfffbg11/abbfffbfaff9g14/eg15/bg40/bbbb",
  "fffffff99fbfffbf8e8dfbdf9bbfafebfbffb99bfbffbefeg68/bbbbbfffffffcf9eff8ffabfffdfdaffab",
  "fbfbbb9afbfbfafbff9g24/baffbbg289/afbfff9f9ffbffdffffffffaffbbfffffffe9eg27/bfffbg41/b",
  "g17/ag13/bffffag22/eeg59/bg17/eg12/cfedfcdg22/eg17/dg51/bffffffecg16/edffffffffbffdg10",
  "/eg15/bfbdg55/efbfbffbffffffaefcfbfefcfffeffeffeg27/bff9g49/dffeffdffffdffffdffffeefff",
  "fecddffeeg16/eeg186/99fdfffdfdfdfffffffffbffdff9fb99ffffd9bg70/bfbfbg10/eg16/efeffffab",
  "ffffffffbffbg26/bfbg41/bfffffff9ff9ffffffffbfbdffbbfabf9ffdffffffff9bbg13/eg14/bafbg39",
  "/bbg12/efffffebffbffdffffaffffffdg10/edg10/eg15/affbg40/bbg130/effffbaefffffffffbbfffb",
  "bffffbffeg84/9ff9fffff8f99ffff9bbffff8fb9f9ffffffffbg82/effeffefabfffffffeffafeffffbbf",
  "ffffffaafeag10/eg17/bbg48/"]

/-- Packed bitset 54 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask54 : Nat := sunMask% [
  "fffdg31/eg102/affffecffffecffffefffffeg11/eg12/dg46/bg137/dg59/dg48/b9fffffffdg16/efff",
  "ffbffff9g71/bbfffffffff99fffffbg10/bbg10/99bffffbg85/dfffcg22/efffffeffffdg319/afffff9",
  "fdg26/e9eg27/bfffbg41/bg17/bg42/eg59/bg17/eg41/eg17/dg175/efffbfffffffffeffdfffffcg40/",
  "9g55/dg15/efffffcg23/eg186/9ffdfffdfdfdg12/dfffff99ffffd9g71/bfffbg44/bffbg28/bg41/bg2",
  "39/bg138/eg10/bfffffffffbffeg87/dfffffcfbffffffbg19/bg201/"]

/-- Packed bitset 55 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask55 : Nat := sunMask% [
  "feg32/beffbg28/bbg41/bfbg16/ebg18/efffffeaffffeg11/eg58/bbg246/bg25/eg82/bbfffffffffbb",
  "fffffbfffbg19/bffbg92/eg28/eg330/bffffbg53/bfffbg41/bg17/bg18/eg23/eg59/bg17/eg41/eg77",
  "/eg115/efffbg12/eg43/bffbg288/bg37/bg74/bg44/bffbg26/bfbg41/bg43/bg30/bffbg117/bg43/bg",
  "138/eg23/eg84/bg11/bffffbffffffeg13/bg91/bg27/bffbg78/"]

/-- Packed bitset 56 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask56 : Nat := sunMask% [
  "fffdeg10/dg12/effffffefffffdg88/bg101/bg138/dfffdg55/dg57/dbg15/efffffbg19/eg56/bbffff",
  "fffff99fffffbfdffdffdg14/99bg91/effcffeg19/eg330/efffffffdfffffdg54/bg41/bg17/ag41/eeg",
  "59/bg17/eg12/efeffedg22/eg17/dg58/eg17/efffffffffbg13/eg17/bg60/bg18/cg40/9g55/dg21/cg",
  "22/eeg186/99fdfffdfdg14/dfffff99ffffffbg70/bfffbg44/bffbg28/bg41/bg138/bfffffdg11/dg11",
  "/dg29/bg41/bg130/effffffeg20/bffeg87/dfffffcff9ffff9g11/dffffffffbg201/"]

/-- Packed bitset 57 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask57 : Nat := sunMask% [
  "feffeg23/eg101/bg13/efffffefffffbg75/bg256/bg16/efffffbg76/bbbg17/bg20/bbbg76/bbbfffff",
  "ffffeffeg364/bffbg57/bg41/bg17/bg41/eeg59/bg30/efeffeg23/eg94/eg23/eg97/eg118/efffffeg",
  "17/eg186/bg29/bg80/bfbg34/eg12/bg28/bg41/bg138/bg59/bg41/bg130/effffbbg24/eg245/bg28/b",
  "g49/"]

/-- Packed bitset 58 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask58 : Nat := sunMask% [
  "fbfbaff3fb7g14/77f6ff3ff37ffffb3g19/7fffffbeffaffffffff6afag27/e3affffff3fff6ffffbfbff",
  "ff7fffffff6ffeefffffaeafffbafffbff7ffe6eg10/3ffffffeg36/efff3ag126/7fff7ffff77fffff7g1",
  "7/777fff77ff77f7g14/7f77g14/777g25/7ff77fffffffbffffffffbg15/eeeg15/bffffeffeg57/bfbg1",
  "5/bfbfbg13/777fff3ffbffffff6fbfffbfffafafffffff37ff7g43/bfbf2fffffffeff6fffff7g13/7f77",
  "ffffffffeffff7g20/7f77feg40/6ef7f7g135/7fbfff7g11/67ffffff7ffff7afff7fffff67g11/37g16/",
  "7eg27/6g15/bfbffbg11/eefeg12/bffffbg15/bffffbfffbffffffffaeeg30/bg31/7f7e7g15/7ff3ffff",
  "f6g10/37ffefffffffffbbfafag27/a32g15/77ffff77fffffffefefffffff77fffffffff7f76fff76ffff",
  "ffff6f77g12/7f6f7g25/7fff76ffffff7fffeg21/6eefffffff7ffff7fffff7fffef6g26/7g54/7ffffff",
  "ffe6677ff7ff66afff36ff77f3g14/7ff7feefbbffffff7e6feag25/6ff3fffffff7fff7ff7ff7fffff7g1",
  "1/7ffefffeg12/6fff76g13/efffefffffffeg28/e6ff77g126/3ffffff7f77g13/77f77fffffff3ffffff",
  "ffbfbg30/3ff77bg27/bfbg10/effff77bg35/bg14/7f6fffffbaffffffff7feeg24/effebfffffff3bfbb",
  "fffffffbffffbfffffffff7fff3ff3fbg11/7ff37bg16/bfffffff7ff7g42/afffff7g16/effffffb7ffff",
  "b6ff7ff7fffe6effffffff6f37fffffeffffffffef7g29/37g126/7fff7ffff37fbffffbg27/3g16/7f3ff",
  "ffffbffffffff7f7bg36/bffbffffffffbffffbffffffeffeffffffffbg11/effag16/effbffffffbafag4",
  "2/7ff7f37ffff77fffffff77777ff7ffff3fffbbfffffffffbfbfffffffbffffbfffbfffffff3b737g37/"]

/-- Packed bitset 59 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask59 : Nat := sunMask% [
  "fbfbfffbfbg21/bfffffffffbg25/beffbg41/ag15/bg17/efffffffeaffffag11/eg54/efffbag246/bff",
  "ffffffbg15/eeeg23/eg57/bfbg15/bfbfbg19/bffbg26/bg59/eg34/eg30/eg40/eeg257/bfbffbg48/bf",
  "fffbfffbg41/bg34/eg25/eg57/efag59/eg59/eg33/eg23/efeg90/eeeg43/bbg37/effbg247/bg112/bg",
  "17/bg58/bbg36/efffbg43/bg33/bg298/bg61/bg48/bffbffffffffbffffbffffffeffeffffffffbg14/a",
  "g77/bg31/bfffffffffbg68/"]

/-- Packed bitset 60 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask60 : Nat := sunMask% [
  "fffbag23/efffffbffffffbg29/bg39/ebbg10/eg23/efffffafffffbbfffbfffffeeg11/bg47/bbg397/b",
  "ffbffffffffbg17/bg47/bfbfbfffffffeg65/eg41/eg157/eg23/eg12/bg46/eg33/eg14/bg20/bffffff",
  "ffbffffffffaeeg30/bg34/eg51/bfafbg27/afbg68/eg17/eg65/efeg116/eefffffffefffffbg26/effb",
  "ffffffffeefeg360/bg29/bg10/eg65/bbg40/bg41/bg16/bfbg16/bg89/bg10/eefffffffffefbg15/eg3",
  "1/bg144/bg27/bg25/bg11/bg87/eg27/efeg78/bg10/bfffffffffbffffffffbffffffffbfbg38/"]

/-- Packed bitset 61 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask61 : Nat := sunMask% [
  "fffbaffffbg18/efffffbffffffbg29/bg40/bbffffffbffffffffbg14/eg11/affffffffbfffffeg334/e",
  "g16/bg65/bg51/eg79/effeg31/eg332/bg56/bfffbg41/bg54/bfffffeg14/eg44/bg30/eg28/eg94/eg1",
  "38/bg22/bg41/bg42/eg17/eg231/bfbg63/bfbg17/bg35/bg22/bbg40/bg168/eg11/eg195/bg35/bg230",
  "/bg14/bg14/bfffbg49/"]

/-- Packed bitset 62 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask62 : Nat := sunMask% [
  "fffbag20/77f6fffff3g77/3g52/bfffffeg479/eg69/eg265/67g11/7ffff7g36/7g28/7g48/bg29/bg41",
  "/bg51/7g23/eg10/bfbg29/bg88/7g174/7fffffffff7f7fff7ff7fffff3ffff7g24/bg77/7g23/7g56/7f",
  "f7g172/bg36/7g28/bg78/bfffffffff7g31/bffffffffbfbbg22/7ffffff3g16/37g17/bg293/7g40/3g3",
  "6/7g161/7g20/77f7g11/bg10/bg18/bfffffffff7bg38/"]

/-- Packed bitset 63 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask63 : Nat := sunMask% [
  "fbfb2bfffffff7ff6bf37b3bf36b2ff3fa2bf3fa3bff6afff3ef2bf36fabf36a6ff37a2bf36a2bf36a3bff",
  "eaabff6afbfffffff37bbbfffe2ff36b2befff2fffffffeff37fef762bff622faff22bafef3baf62ffaf6f",
  "2bff6f6baf722faffaafffffffbf62fbafeaabbf73fbffffffbf73fbaff22fef632bg121/3f3fbg10/7ff3",
  "733bfbffbfb3f33bf7f77fb373ffffffffbfff3bb3733fb3733bf3fb3bb3733bbbfbfbbf7ffbfffffffff7",
  "7ff7fffff3737beaffabg18/eaefbfffff3ba3effbaa6fffe66f6fa26f2fa36fffaf7f2be26f2bf2ff2baa",
  "efefa2fffbffffffb77f3baaffafe26f3bfafbbbffffffeaffebebeafbfbfbffaaffabefeeffaaeefffbef",
  "abfbffababeaffaafeafeafeabbaeaababeeabaafafbffffffbbfbbbaafafffffffff2fbfbffffffe2fbfb",
  "e36afbe26affffffffefeafbaaeaffaaeffbaaeffba36affa27affe26ffbg13/26afbfffffff37bfba6fff",
  "fe26bfbf2ffaffffffff2ffebf77fabffffffb2ffabb2ffbbb26ffff26fabf76fefb36fafbaffabf26fabb",
  "26fabfeefeffaeffbffffffb37ffbb3ffbff2efabeg11/effbefffffffefeaafaffaabafeafbffffffafff",
  "abbfffbbefeaafaffaabffffffffeeefafeaabafeafbffffffbffbbbaffaafffffffeg19/6efbea6fbfaaf",
  "ebbbbffbbffffffbb7fbbbaffbbbbfebfabffbbea6ebbba6efbffffffaaeffbffffffbb7fbbbfffbfee6g1",
  "8/36fffffffe3622faaf36bffffffa26ffff26f2ba26f2bb3622fe6766fe6723bb2622baaefefa672fbg12",
  "/aafabfffffffeff32bffffffeff36feff22befe22feff22fefeabbef6fffef6f2bff7f3bef622fff722bf",
  "f7f3bff622befeaafef62fbffffffff73bbeffa6fff63fbe6f76ffffffff6f76fe7666ff666efe6ff6fe6e",
  "77fe6f6ffe66fffe67ffff76eefff777fe6f66fff7e6fefeeefe666fffffffff7777ffffffffef76ff6fb6",
  "ffffffff6f37ffffffff6632fb6f32bb7e33bbf63ffb66f2bb66ffbbf632fb6732bf66fabf6632bbffbbbb",
  "eebfbffffffb7733bg12/e7f76fffffffe6f76fe7666ff6666fffffffeeeeffe666ffe67f6fee6f6fe7ef6",
  "ff7777fe6666ff6766fefeeefef66g11/77fe6f66fffffefeaffafffffffefffefffffffe2662fa2f72ff2",
  "f63faa67ffa26f2fe26f2faf663fa2762fe666ffbf662faafeaff2e6ffffffffbbffbfa2f62ff3773fe7f3",
  "abffffffe7f36fef62fbe7632fffffffa7ef3ba762ffa76f3be7ef6be7666fff722bf762fbb7fa2bafeabb",
  "a76ffbffffffb7733baffaafe7632be3f32bg13/3622bffffffe3ff2bffffffa362ffa36f2fb36f2beffef",
  "fe3722be7e2abf766ffabeaabab62fbffffffb37b3fa3f22fe3e32be2fb2bffffffeafbebe36bfff37b3ff",
  "2fb2ba2eb3bffffffa26f2ba26fabe76f6fa27b2be2fb2bf26f2beeefeg13/b37f3bffffffe2efffeefbff",
  "ffffffe6f3efe7622fe66fafffffffa7e23fe662ffa66f2fa66fffaf622fa67f2fe6e22ff6662fbeeabfe6",
  "72g14/aef33fe663aff2fbfbffffffeafbfbe36afbe36affe2fafba2eaffaf6fffa26ffba26fffa37affbf",
  "fbfbf3fffbb26afbafeffba26afbfffffff77fffa3faffe26bfff3f37bfffffff3f37bfb737bf3737g15/7",
  "3ffffffffbbfffbb7737fb37f7bff737bbb73fbbbfffbf777fffffffff3737bb3f37ff777ffeff32bfffff",
  "fe2f3fbe362fbe2622fa2f22faaef3faf66ffaf6f2ba2effba3622fe2f2fbe2722bb2622babeaabb26ffff",
  "fffffbb733ba2fa2ff7632be2f36g13/e3622fe26a2fe2f22ff2e2bfe666ffe27f2ff67f2fe3f22fe2722f",
  "e2622ff373bfeaefafef66fffffffff377ffe2f22fffffff"]

/-- Packed bitset 64 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask64 : Nat := sunMask% [
  "f3fb2bfffffff3ff6bf37b3bf36b2ff3fa2bf3fa3bff6afff36f2bf36f2bf36a6ff37a2bf36a2bf36a3bff",
  "eaabff6afbfffffff37b3bfffe2ff36b2befff2fffffffeff37fef762bff622faff22bafef3baf62ffaf6f",
  "2bff6f6baf722faffaafffffffbf62fbafeaabbf73fbffffffbf73fbaff22fef632bg121/3f3fbg10/7ff3",
  "733bfbffbfb3f33bf7f77fb373ffffffffbf7f3bb3733fb3733bf3f33bb3733bbbfbfbbf7ffbffffffff77",
  "7ff7ff7ff3737beaffabg18/eaefbfbfff3ba3effba26fffe66f6fa26f2fa36fffaf7f2be26f2bf2ff2baa",
  "efefa2fffbffffffb37f3baaffafe26f3bfafbbbffffffeafbebebeafbfbfbffaaffabefeeffaaeefffbef",
  "abfbffababeaffaafeafeafeabbaeaababeeabaafafbffffffbbfbbbaafafffffffff2fbfbffffffe2fbfb",
  "e36afbe26affffffffafeafbaaeaffaaeffbaaeffba36affa27affe26ffbg13/26afbffffffb37bfba2fff",
  "fe26bfbf2ffaffffffff2ffebf37fabffffffb2ffabb2ffbbb26fffb26fabf76fefb36fafb27fabf26fabb",
  "26fabfeefefbaeffbffffffb37ffbb3ffbff26fabeg11/effbefffffffefeaafaffaabafeafbffffffafff",
  "abbfffbbafeaafaffaabffffffffeeefafeaabafeafbffffffbffbbbaffaafffffffeg18/b6efbea6fbfaa",
  "febbbbffbbffffffbb7fbbbaffbbbbfebfabffbbea6ebbba6efbffffffaa6ffbffffffbb7fbbbfffbfee6g",
  "18/36fffffffe3622fa2f36bffffffa26ffff26f2ba26f2bb3622fe6766fe2723bb2622baaefefa272fbg1",
  "2/aafabfffffffeff32bffffffeff36feff22bef622feff22fefeabbef6fffef6f2bff7f3bef622fff722b",
  "ff7f3bff622befeaafef62fbffffffff733beff26fff63fbe6f76ffffffff6f76fe7666ff6666fe6ff6fe6",
  "e77fe6f6ffe66fffe67ffff7666ff7777fe6f66fff766fefeeefe666fffffffff7777ffffffff6f76ff6f3",
  "6ffffffff6f37ffffffff6632fb6f32bb7e33bbf63ffb66f2bb66ffbbf632fb6732bf66f2bb6632bbffbbb",
  "beebfbffffffb7733bg12/e7f76fffffffe6f76fe7666ff6666fffffffeeeeffe666ffe67f6fe66f6fe76f",
  "6ff7777fe6666ff6766fefeeefef66fffffffff7f77fe6f66fffffefeaffafffffffefffefffffffe2662f",
  "a2f72ff2f63fa267ffa26f2fa26f2faf663fa2762fe666ffbf662faafeaff266ffffffffbbffbfa2f62ff3",
  "773fe7f32bffffffe7f36fe762fbe7632fffffffa7ef3ba762ffa76f3ba76f6be7666fff722bf762fbb7f2",
  "2bafeabba76ffbffffffb7733baffaafe7632be3f32bg13/3622bffffffa3ff2bffffffa362ffa36f2fb36",
  "f2beffeffa3722be3622bf766ffabeaaba362fbffffffb3733fa3f22fe3632be2fb2bffffffeafbebe36bf",
  "ff37b3ff2fb2ba2eb3bffffffa26f2ba26f2be76f6fa27b2be2fb2bb26f2beeefeg13/b37f3bffffffe26f",
  "ffeefbffffffffe6f36fe7622fe66f2fffffffa7e23fa662ffa66f2fa66fffa7622fa67f2fe6622ff6662f",
  "beeabfa672g14/a6f33fe6632ff2fbfbffffffeafbfbe36afbe36affa2fafba2eaffaf6fffa26ffba26fff",
  "a37affbffbfbf37ffbb26afbafeffba26afbfffffff77fffa3faffe26bfff3f37bfffffff3f37bf3737bf3",
  "737g13/bf73ffffffffbbfffbb3737fb37f7bff737bb373fbbbfffbf777ffffffffb3737bb3f37ff777ffe",
  "ff32bffffffe2f3fbe362fbe2622fa2f22fa2ef3faf66ffaf6f2ba26ffba3622fa2f2fbe2722bb2622babe",
  "aabb26fffffffffb3733ba2f22ff3632be2f36g13/e3622fe2622fe2f22ff2e23fe666ffe27f2ff27f2fe3",
  "f22fe2722fe2622ff3733feaefafef66fffffffff3777fe2f22fffffff"]

/-- Packed bitset 65 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask65 : Nat := sunMask% [
  "fbfbfffffffff7fffbff7ffbff6g10/3fbfbfffafffbeffbfffffff36bfffbfafbf37bfbf77affffeafbg1",
  "5/bfbfffefff36bffefff6fffffffefff7fefff3ffffe7fffffffbfff3fbffaffffff6g13/effaafffffff",
  "bffaffeffaag16/bffaffe2feffb2g122/bf3g12/7fff7f3bg13/7f77fb373g15/7777fbbfbfbfffffff77",
  "37ffbfbfbg15/77ff7g35/eeg10/3fffbeaeffffe6f6ffffffffbefffafffebfb7f7bf7ff7feaffeg17/7b",
  "faffeff3ff7g122/6fbffffffffeafbffef6ffbe6eg12/bfbabeag14/a37fffaafag35/bfba6ffffe66bg1",
  "22/eg11/eg11/effeg24/efffffffeffeafffffag10/eefeffeabg18/affeafffffffeg36/bffbffffffff",
  "bg10/bbffffbfffbffbffbffeg26/bfbfffbfeeeg18/bffffffffefeeg14/abefffffefefffffffbffaaff",
  "ffeeffffbbbbffaefefeg21/abfabg19/eff77fefff7feff67g13/ef6fffff7f7fffffffef6f7ffffeffff",
  "7f7fff7e7fefeg18/7fffffe7fff67fffff77g11/7fffffffff77g17/7ffff7g11/7g12/77fff7f7g23/7g",
  "10/7fff7fb6ffffffff6f3fffffffff66g10/7f33bbf67g14/bf632ffefbfbf77fbfff736fffffbbg15/73",
  "g133/eaffafffffffeg11/e6f6fffffffffbffffaa67fffa6fefffffffef663fbbffbff777ffbf767feafe",
  "ag17/bfaff62ff3773fe7f7ag13/efeffbf7ff7fffffffb7ffbba7e7ffffef7g25/b7ff6fffffbbg18/aff",
  "fafefe72feff36g15/6ffbg18/afffffff6f6fffffffeffeffeffaabfff3fbff76ffefeaebg16/3fbff22f",
  "efef2ff3fb3fffffffeafbfbefeffff7ff7fffffffb3fbfbfffffffaef6bg13/afbbffffffff6ff6fefefe",
  "g17/3fffffffe3ffffeefbffffffffe6ffffef6f3fe66fffffffffb7f3bfe762fffe6f6fffffffafe22fae",
  "ffaff7f33ff6777ffeeag20/bfff3fe667g125/37ffffffff3f77bff7f7bg20/73g15/773fffbg12/7ffff",
  "ffffbg15/37bf3fb7ff777fffff3bfffffffeff3fbefeffbefeeffffffffbfff3fffffffffef6fffffffaf",
  "ef3g10/33fffffffefeaabg15/33faffa2ffff32feaff6g15/ef2fe66efffffffff3f3bfe666g14/ebfaef",
  "eafaaff3733ff777ffeeefag16/7ffe2g10/"]

/-- Packed bitset 66 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask66 : Nat := sunMask% [
  "fbfbg13/bffffffffeg12/bfbg25/bfafbfffffffffeg23/bfbfffffffbefffefffefffffffeg23/bfffbg",
  "11/eg16/aag34/bffefffafefffeg266/eeg10/bfffbg29/bg37/bfffffbg125/efbffffffffeffbffffff",
  "fffeg13/bfbg18/abffffbafag38/afffffeeg244/eg39/bg25/bfffbffffffffeg26/bfbfffbfefeg29/e",
  "g25/efffffffbfffaffffeeg10/eeg25/ag80/eg11/eg161/bg11/bfffffffffeeg12/bbg19/bffbfffefb",
  "fbg10/eg23/bg133/eeffefffffffeg47/eg20/eg26/efffeg115/bg11/effbeg47/efffffffeffffffffb",
  "abfffffffffeg24/bfbfffefefefag37/bffbg27/afbfffffffffeg40/effbg32/bffbbg11/eg10/bafbff",
  "fag41/bfeg128/bg13/bg45/bg47/bg11/bbfffffffeffbfbffffffffefffffffffbfffbg64/bbfaffbaff",
  "fffafefffeg21/eg10/bfbbg19/ebfbg56/"]

/-- Packed bitset 67 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask67 : Nat := sunMask% [
  "fbfbg13/bg19/bfbfbffffffffeffbg27/eg23/bfbfffffffffbg38/bfffbg11/eg17/eg10/eg23/bffaff",
  "fafefffeg282/bg201/bffffffffeffbffffffffeg14/bfbg18/eg44/bfbag239/bfffbfffffffeg36/bff",
  "bg38/eg26/bfbfffbg31/efeg23/efffffffffbg47/abg22/eg31/eg15/eg183/eg10/bg10/eg12/bbfffe",
  "g18/bag17/eg23/bg133/eeg10/eg12/eg17/eg20/bg16/eg24/bfefffffffffbg83/eg25/efffefefffef",
  "eg49/efffffffffeg20/eg24/bfbfffffffffbffbfbg32/bffbg80/eefbffffffffeeg10/eeg13/bg12/ef",
  "ffffffaffbefffffeffffffffeg28/bfffffeeg247/bbfffffffeg11/efefffffffffbfffbg19/ag47/aff",
  "baffffbafefffeg19/eg12/bfbbg19/effbefffffeg37/ebg10/"]

/-- Packed bitset 68 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask68 : Nat := sunMask% [
  "fbfbg13/bg23/bfffeg16/effffbfffbfffffffffeg29/eg30/bg17/bffffeffffffeg17/ag41/bg272/ee",
  "g10/bfffbfbg27/bg37/bg131/efbg11/bg25/bg19/bfffffag41/eg157/eg24/eg11/eg17/eg28/eg45/b",
  "ffbg20/bffffffffbffffffffeg32/bfffeg30/eg16/eg18/bg17/eg29/ag52/eg17/eg48/eg143/bfffff",
  "ffffeeg13/bfffeg18/bfffeg14/eg161/eg20/eg26/eg28/eg29/eg132/eg15/eg49/abfffffffffeg34/",
  "efaffbfbbg10/bfbg19/bfffbg11/bg16/bg52/bg16/efbfffeg13/bfffeag16/efafffffag41/bfffeg14",
  "0/bg27/bg17/bg59/bbg12/bffeg19/bg11/eg65/ag23/bg14/bffbg22/bfffbffbg38/bg10/"]

/-- Packed bitset 69 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask69 : Nat := sunMask% [
  "fbg11/7fffbfffffbg13/3fffbfffefffbfffbfffffff3fbg17/ag23/bfbfffeg24/7fffffbfffff7g11/3",
  "g11/6g17/eg10/ag30/3g272/eg11/3fffbfffffffeg11/bg15/bg31/bg131/efbg11/bffff6ffbffeg14/",
  "bfbfag15/3fffffeg37/bfbffffffff6g150/eg36/bg17/eg28/eg45/bffbg71/bfffeg29/eg36/bg11/bf",
  "bfffbg27/bfbg23/7g11/6g16/7g35/7g160/7ffeffffffff7f3g10/6g13/bfffe7g17/3fffeg12/7feg22",
  "/7g159/6feg15/ef7g17/ebg16/67g28/7bfffff3g53/7g29/6g35/6ffff7g16/6g31/7g24/bfff6g29/67",
  "fffef3ff3fbbffffffffbfbfbg19/bfffbg10/7g29/7g23/7g16/bg16/ef7fffeg13/bffffag17/a2fffff",
  "effffbffffff7g29/3fffeg126/7g12/7bff7ffbg39/3g41/bfbffff7fff7ffffff3bg15/eg19/3g11/6g2",
  "2/bg30/7g11/2ffbg20/3ff77g10/3ffbg22/bg41/7fff3g10/"]

/-- Packed bitset 70 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask70 : Nat := sunMask% [
  "fbff6ffffffff7ffebffff7bg13/3fb7bfffbfff3efebfffffff3fafff7fe6g10/a7ffffafbg15/bfbffff",
  "fff7fb7bg15/b7fffffbfffff7g11/3g11/6g16/eeg10/afffffeag16/bffffff3ffffb2g266/eg11/bfff",
  "bfffffffeg11/bg45/bfafffffefffbfffbbg58/ag21/bfffbg19/afbfffffffffafbfffffffffefbffff6",
  "ffbffeg12/bfbfbebfffaeffbfffffff3fffffefeg51/2g11/7ffffff7ffbg13/3fffbf26ffff26ffbffff",
  "fff7fffffeg17/eg18/7ffbf3fffffefffbg64/bg23/bbg22/ag44/bffbbfffffffbg62/bffeg19/bg10/e",
  "g16/bfffffaeffbfffffffbfbfffeg13/bg27/afbg23/3fffffffbffeg12/bfbff6fffff7ffbg14/76g11/",
  "3fffffag16/7g139/eg10/3g10/6g12/3bfffe3ffff7feg10/bafff77g11/3afffffbg15/77bg134/eg23/",
  "eg17/ef7g17/efff6g13/6g27/6f7fff7f7g15/7f76fff7fffff7f7g14/777fff77f7ffffffff7f77fff77",
  "6g11/eg29/effff76ffff73g15/ef7g22/7ffffef7g10/effff7f7g10/6fffffffbg14/7f3ffff77fffff3",
  "bf3fb3ffffffffbfbfbg19/7fbfbg25/77g13/3g23/3g16/bfffffffff7ffffffff7g14/7fb3ff7fbfff7f",
  "f7g10/b3ff7ff7g11/3ffffbg24/3ff7g125/7f77ffffffff3f37fff7ffbff7f7g15/7g22/7ff7g10/bfff",
  "ffffbg15/bfbf3ff7ff7f7fffff3bg21/ef7g11/3fffe7g23/7g36/7ffffb3ffff32bf3f36g17/2fff7g10",
  "/3f3fff777g15/7f22ff7f66g17/bg15/77fff3f3afffffff"]

/-- Packed bitset 71 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask71 : Nat := sunMask% [
  "fbg11/7fffbg19/3fbfffffffff3effbfffffff3fbg17/afffffffbg25/7fbg17/b7g11/7g11/3g29/eg10",
  "/afffffeag23/3fffff6g282/bg65/bg133/bfbg11/bg10/eg12/bfbffeffffbeffbfffffff7g290/bg44/",
  "bffbbfffffffbg62/bg33/eg22/beg58/bg25/3g10/eg12/bffff6fffff7g17/77g11/3fffffbg16/7g139",
  "/eg10/3g10/6g12/3ffffeg18/bafff77g11/3afffffbg15/7fbg134/eg23/eg17/eg19/eg17/6g29/7fff",
  "7f7g30/7g14/7fffff7g11/7f77fffffeg11/eg29/effff76ffff7g46/eg12/effff7f7g10/6fffffffbg1",
  "4/7f3ffff77fffff3ff3fbbffffffffbfbfbg19/7fbfbg40/3g23/3g16/bfffffffff7g23/7fbg23/b7fff",
  "ff7g16/bg24/7ff7g137/3f77g27/7g44/bg17/bf3ff7ff7f7fffffbbg21/ef7g11/7fffeg61/7ffffb3ff",
  "ff32fffffeg21/7g10/3f3fff77g18/aeffff76g17/bg15/77fff3g10/"]

/-- Packed bitset 72 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask72 : Nat := sunMask% [
  "fbg15/bg19/3fbg10/effbfffffff3fafffffeg11/ag33/7fbg30/7g11/3g71/3fffff6g282/bg199/bfbg",
  "11/bg10/eg12/bfbffeffffbeffbfffffff7fffffffeg51/bg35/3fffbfffffff3g11/7g42/7ffffbg74/b",
  "g92/bg11/bg119/bg11/bg47/ag36/eg12/bffff6g23/76g11/3fffffbg16/7g139/eg10/bg10/6g12/bff",
  "ffeg18/bafff7g12/bag21/7g136/eg23/eg17/eg19/eg17/6g29/7fffff7g28/7f7g14/77ffff7g11/7f7",
  "7fff77g12/eg35/eg51/eg12/effff7g12/6fffffffbg14/7f3ffff77fffff3ffbfbbffffffffbfbfbg21/",
  "bfbg26/7g13/3g40/bg35/b7g46/bg27/7g137/bg12/7g17/7g44/bg19/3ff7g10/bg24/7g11/7g28/7g36",
  "/7ffffb3ffffb3g27/7g10/3f3fff77g16/7fag40/77fff3f3ffffffff"]

/-- Packed bitset 73 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask73 : Nat := sunMask% [
  "fbffeffffffff7fffbffff7bg25/3ffebfffffff7fbfff7ffeg10/a7ffffefbg15/bfbfffffff7fb7g16/b",
  "7fffffbfffff7g23/eg17/eg10/ag30/3ffffbg267/eg23/eg11/bg45/bfag131/efbg11/bffff6fffffeg",
  "16/bfbfffafffbfffffff3fffffeg236/bg24/bg22/eg56/bg62/bffeg30/eg22/bfffbfffffffffbg17/b",
  "g27/bfbg23/7g10/eg17/7g23/77g11/7g22/7g139/eg10/3g10/6g17/e3g17/bafff77g12/ag21/77g135",
  "/eg23/eg17/ef7g17/efff7g13/6g29/7fff7f7g45/7f7fff7g11/7f77ffff7eg11/eg34/76ffff77g17/7",
  "g45/7g12/6fffffffbg14/7ffffff77fffff3ff3fb3ffffffffbfbfbg49/7g14/3g23/7g16/bg18/7g22/b",
  "g18/3g17/3ffffbg24/3g130/77ffffffff3f77fff7ffbg43/7g13/bfffffffbg15/bfbf7ff7ff7f7fffff",
  "3bg23/7g77/7g10/32fffff7g17/3fff7g36/bfff7g36/77fff3g10/"]

/-- Packed bitset 74 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask74 : Nat := sunMask% [
  "fbg11/7fffbfffffbg29/bfffffff7fbfff7g13/ag23/bfbfffffff7fbfbg15/bg65/ag35/bg267/eg23/e",
  "g57/bfefffffeg67/bg25/bg19/efbg11/bg22/eg22/bg11/3g59/ag11/7fffffffffbg19/66ffff2fffbg",
  "50/7ffbfbfffffffffbg64/bg24/bg79/bg85/bg10/eg22/afffbfffffffffbfffeg13/bg27/bg25/3g10/",
  "eg17/6g23/77g11/3fffffbg16/7g139/eg10/3g10/6g17/e7g17/bafff77g12/ag21/77g135/eg23/eg17",
  "/ef7g17/efff7g13/6g33/7f7g45/7f7fff7g11/7f77ffff7g53/73g58/effff7g12/6fffffffbg14/7fff",
  "fff77fffff3ff3fbbffffffffbfbfbg49/77g13/3g40/bg78/7ffffbg24/7g140/3ff7ffffffbg20/7g44/",
  "bg17/bf7ff7g10/bg24/7g16/7g60/7g10/33bf7f7g22/7g36/bfff7g36/77fff3f3ffffffff"]

/-- Packed bitset 75 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask75 : Nat := sunMask% [
  "fbfbaffffffff7g11/77f7ffffb3fffffffff6ffffbff6ffffffff37bfff37f2ffffffffb6ag29/e3fffff",
  "2g27/6g17/eag16/7g17/6ag34/6g394/affaffffffffafeg15/bfbfffeffeg38/afbfffffffffeg24/eeg",
  "21/eg11/77ffff6g41/6ffffff6g150/eeg34/aag17/eg28/eg33/e7g10/bffbg20/bffffffffbffffffff",
  "a6g31/bfff6g29/66fffff7g10/6g18/2fff77g10/b72g29/ag23/7g10/e6g16/7g17/6fffff7g11/7g30/",
  "effff6g136/7f7fffffffff667fff7f76fffff3fff67g17/3fff67f2ffffffffe6fag63/667g14/676fffe",
  "ff7ffffffff7ef7ff77f7ffffffffe767g26/6f67g11/eg20/efeeff2f7fffbff3ffbfffffaff6g10/63ff",
  "3ffbg10/62g28/6bfffff3ffff7g36/7g29/7g11/7g40/76g47/6g17/afffffffff66g29/63fffef2ffbfb",
  "3ffffffffbg14/7ffffbfffbg14/7ffffffff7ff7fffff3g11/7g40/bg22/6feg11/bffffaffffff6fffff",
  "ffff6f2fff7f2fffffffff6f3g28/b3fff6fag124/77g57/73ffff7f7fffffffff7g31/7fff7ffffff7g23",
  "/7fffef7eg17/efffffffffe6eg53/efffff7g20/77f7ff3fb3ff3ffbg22/bfffbffbffffffffb73bg26/3",
  "g10/"]

/-- Packed bitset 76 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask76 : Nat := sunMask% [
  "fbfbag20/77f7fffff3g17/eg14/bg12/6ag29/e7fffff2g46/ag465/bffbffffffffbg17/bfbg45/bfbff",
  "fffffffeg24/eg40/eg41/6ffffffeg150/eg36/bg17/eg28/eg33/eg14/bg20/bffffffffbffffffffeeg",
  "31/bfffeg29/76g16/6g18/ag17/ag29/ag23/7g46/eg17/7g30/effffeg138/7fffffffff66fffffffeff",
  "fff3fff67g17/bfffeffaffffffffe6feg161/eg20/efffff6g20/6g10/eg17/66g28/6ffffff7g83/7g41",
  "/6g65/afffffffffeg31/3fffef2ffbfbbg23/7g23/7g17/bg52/bg36/bffffag16/efafffffefffffffff",
  "6f7g29/3fff6g127/7g58/bg16/7g35/7g55/eg65/efffff7g20/77f7ff3ff3fffffbg22/bffffffbfffff",
  "ffff77g27/3g10/"]

/-- Packed bitset 77 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask77 : Nat := sunMask% [
  "fbffeffffffff7g11/7ff7g20/bffeffffffff7fbfff7ff7fffffffffeag29/e7fffff6g526/eg17/bfffe",
  "g41/efbfffffffffeg24/eg34/77ffffeg41/6ffffff6g150/eg36/bg17/eg28/eg33/eg11/bffbg20/bg1",
  "8/eg31/bfffeg66/bg17/bg29/bg23/7g10/e6g16/7g17/7fffff7g11/7g30/effff6g136/7f7g10/67g12",
  "/bfffe7g17/3fff67fefffffffff6feg182/efeg21/eff6g10/ebff7g13/67g28/7bfffff3ffff7g78/7g4",
  "0/77g47/7g27/e6g29/63fffef3ffbfb3ffffffffbg23/bg14/7g17/7g11/7g40/bg22/7g13/bffffbg16/",
  "7fffff7f7fffffffff7f7g29/3fff7g126/77g65/7g41/7fff7ffffff7g23/7g24/efffffffffeg55/efff",
  "ff7g21/7g10/3ffbg22/bg16/77g27/3g10/"]

/-- Packed bitset 78 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask78 : Nat := sunMask% [
  "fffbag20/77f7fffff3g17/eg14/7g43/e3fffff2g602/eg65/eg41/effffffeg150/eeg53/eg28/eg33/e",
  "g14/bg20/bffffffffbffffffffaeg31/bfffeg47/7g22/7g11/bfbg118/7g35/eg138/7fffffffff7f7ff",
  "f7ff7fffff3ffff7g21/7ff3g77/7g23/7g14/7ff7ffffffffeg29/7ff7g209/7g107/bfffffffff6g30/e",
  "bfffef3ffbfbbg47/7g17/3g77/eg11/bg23/bfffff7g41/3fff7g127/7g65/7g173/7g21/7f7ff3ff3g35",
  "/bfffffffff73g27/3g10/"]

/-- Packed bitset 79 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask79 : Nat := sunMask% [
  "ffffag20/7g26/6g10/bfff7ffbg10/ag29/e3fffffag27/eg17/eg35/6g35/6g394/eg35/eg41/eg11/eg",
  "24/eeg39/eg41/effffffeg150/eg35/bg18/eg28/eg33/eg14/bg39/eg31/bfffeg66/bfff77g11/7bg53",
  "/7g11/6g40/7g11/7g30/effff7g136/7f7fffffffff667ffffffefffff3fff67g17/bfff67fbfffffffff",
  "7fag64/67g14/efefffeg12/effff77g11/777g26/7f67g32/efefff6g17/eff6g10/ebff7g13/62g28/7b",
  "fffff3g41/7g41/7g107/bfffffffffeg30/63fffef3ffbfbbffffffffbg38/7g17/bg11/7g40/bg36/bff",
  "ffbg22/7g11/7f3g28/b3fff7fbg125/7g107/7g131/7g21/7f7ff7ff7g28/bffffffbfffffffff77g27/3",
  "g10/"]

/-- Packed bitset 80 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask80 : Nat := sunMask% [
  "fbff2ffffffff7fffbfffb3bf7g23/3ff2fffffabf7ebfff7g13/a3ffffefbg21/e2ff7fb2bg15/3ffffff",
  "fbffeffffff7g10/eg14/bff72g16/6afffffffbg26/63fbg241/bg23/eg23/7g11/3g47/afffff6g21/bf",
  "ffbfbg21/eg12/bbfffbfffeg19/efbg19/efbg28/7fffffeg18/eg15/76g46/7fffff76g181/bbffffbg2",
  "4/bg21/eeg30/bfe6g22/bffffffffbbg20/6g31/bffe6g29/6ffffff7g15/ag12/63fff67g11/73g27/bg",
  "25/7g10/effffff7g10/6g17/7fffff7g11/77fffffeg23/effff67g123/6ffeffffffff7f3g10/6g17/e3",
  "g17/3aff67fefffffffff6fag57/7f7fffff7g14/eeefffeg11/7effff77g11/767ffffeg21/7f67ffffff",
  "ffeg23/6ff7ff7f7fffffffffef7fff7ff2fffff6ffff63ff7g13/62g29/3ff7f73ffff7g39/7f7fff7ff7",
  "ffffffff7f77fffffeg11/eg34/76ffff73g17/7g11/7g10/effffff3fffff3bfffeffff7g11/e6fffffff",
  "bg21/63ffff73ff3fb3ffffffffbfbfbg31/7ff7fffffbbfffffff77g13/3g40/bg11/bg10/7g18/bg16/7",
  "fffff7g11/7f3ffffbg23/b3fff7fbg122/7f77ffffffff3f37bff7f7g36/bfffffff7g13/bfffffffbg19",
  "/7ff7ff777fffffbbg16/bffffff7ffff77fffffffffe6g16/ef2g22/afbg26/e32bf7f7g17/bffff7ffff",
  "7g31/bfff7g12/77fffbg23/3f3ffffffff"]

/-- Packed bitset 81 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask81 : Nat := sunMask% [
  "fbffeffffffff7ffffffff7ff7g23/3ffeffffffff7ebfff7g13/afffffeg23/e7ffffb7g16/3g65/ag35/",
  "3g267/eg23/7g11/3g47/ag73/bfffeg19/eg21/efbg28/7fffffeg34/76g46/7ffffff6g187/bg46/eg33",
  "/eg86/bfffeg29/eg22/bg13/bg17/bg27/bg25/7g10/eg17/7g17/7fffff7g18/eg28/67g137/3g10/6g1",
  "7/e3g17/3afff7g13/ag182/6g37/efff7g13/6g35/7fffff7g39/7f7fff7ff7g17/eg11/eg34/7fffff77",
  "g17/7g29/7g15/7g12/6g29/73fffff3ffbfb3ffffffffbfbg51/7g14/3g40/bg11/bg10/7g18/bg16/7ff",
  "fff7g13/3ffffbg23/b3fff7g126/77g11/7fff7g91/7fff77g30/7g88/77g27/7g36/bfff7g41/3g10/"]

/-- Packed bitset 82 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask82 : Nat := sunMask% [
  "ffff6ffffffff7fffbfffffbg28/effffffff7fffff7g47/7ff7bg15/3g65/ag35/3g267/eg83/efffffeg",
  "67/bg25/bg19/efbg34/eg34/7g53/7g188/bg24/bg55/eeg22/bg65/eg30/eg22/ag17/eg13/bg27/bg25",
  "/7g10/eg41/7g12/7g162/eg10/3g10/6g18/3g17/3afff7g13/ag158/eg23/eg17/ef7g17/efff7g13/6g",
  "33/7f7fffff7g39/7f7fff7g11/7f77g58/73g47/bg10/effff7g20/bg22/7fffff3ff3fbbffffffffbfbf",
  "bg49/77g13/3g40/bg41/bg36/3ffffbg23/b3g128/7g11/3fffbg49/7g21/bg19/7g13/bg24/7g16/7g71",
  "/33bf7f7g22/7g36/bfff7g41/3f3ffffffff"]

/-- Packed bitset 83 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask83 : Nat := sunMask% [
  "fbffag20/7g23/bff2ffffffff7fffff7g44/3fffffbg16/7g10/eg35/72g16/6g35/6g430/eg19/eg21/e",
  "g36/eg34/76g46/7ffffff6g187/bg46/eg33/eg54/eg31/bfffeg65/63ffff7g11/73g53/7g10/eg35/7f",
  "ffff7g11/7ffffffeg23/effff7g124/eg11/7f7g10/6g18/3g17/3fff67g11/7fag65/7g14/efefffeg12",
  "/effff77g11/767ffffeg21/7f67g32/efffff7g20/2g10/ebff7g13/62g29/bfffff3ffff7g39/7f7g36/",
  "eg40/7g41/effffff3g15/7g43/3fffff3ffbfbbffffffffbg38/7g29/7g40/bg22/7g18/bg16/7fffff7g",
  "11/7f3g28/b3fff7fbg124/77g107/7g130/7g22/7ffff7g31/bg16/77fffbg23/3g10/"]

/-- Packed bitset 84 in the quad geo5r11pos z certificate. -/
noncomputable def certificateQuadGeo5R11PosZMask84 : Nat := sunMask% [
  "fbffeg47/efffffeff7fffff7g67/7g10/eg35/76g17/ag35/3g449/eg21/eg36/eg34/77g46/7g194/bg4",
  "6/eg33/eeg142/ag17/e7g12/3g27/bg25/7g10/eg35/7fffff7g12/7fffffeg23/efffff7g137/7g10/6g",
  "18/7g17/3afff7g13/ag65/7g14/efffffeg17/77g12/77g26/7f7g33/eg37/efff7g13/6g35/7fffff7g3",
  "9/7f7fff7g11/7f77g17/eg34/7fffff7g48/bg10/effff7g43/bffff73ffbfbbffffffffbg44/bfffffff",
  "f77g13/3g40/bg41/bg16/7fffff7g13/3g28/bbg130/7g233/7fffff7g22/7g36/bfff7g17/bg23/3f3ff",
  "ffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R11PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R11PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R11PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R11PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R11PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R11PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R11PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R11PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R11PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R11PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R11PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R11PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R11PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R11PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R11PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R11PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R11PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R11PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R11PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R11PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R11PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R11PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R11PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R11PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R11PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R11PosZMask25
private noncomputable def m25 : Nat := (sunMask% ["g2880/"])
private noncomputable def m26 : Nat := certificateQuadGeo5R11PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo5R11PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo5R11PosZMask28
private noncomputable def m29 : Nat := (sunMask% ["g2880/"])
private noncomputable def m30 : Nat := (sunMask% ["g2880/"])
private noncomputable def m31 : Nat := certificateQuadGeo5R11PosZMask29
private noncomputable def m32 : Nat := certificateQuadGeo5R11PosZMask30
private noncomputable def m33 : Nat := certificateQuadGeo5R11PosZMask31
private noncomputable def m34 : Nat := certificateQuadGeo5R11PosZMask32
private noncomputable def m35 : Nat := certificateQuadGeo5R11PosZMask33
private noncomputable def m36 : Nat := certificateQuadGeo5R11PosZMask34
private noncomputable def m37 : Nat := certificateQuadGeo5R11PosZMask35
private noncomputable def m38 : Nat := certificateQuadGeo5R11PosZMask36
private noncomputable def m39 : Nat := certificateQuadGeo5R11PosZMask37
private noncomputable def m40 : Nat := certificateQuadGeo5R11PosZMask38
private noncomputable def m41 : Nat := certificateQuadGeo5R11PosZMask39
private noncomputable def m42 : Nat := certificateQuadGeo5R11PosZMask40
private noncomputable def m43 : Nat := certificateQuadGeo5R11PosZMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo5R11PosZMask42
private noncomputable def m44 : Nat := certificateQuadGeo5R11PosZMask43
private noncomputable def m45 : Nat := certificateQuadGeo5R11PosZMask44
private noncomputable def m46 : Nat := certificateQuadGeo5R11PosZMask45
private noncomputable def m47 : Nat := certificateQuadGeo5R11PosZMask46
private noncomputable def m48 : Nat := certificateQuadGeo5R11PosZMask47
private noncomputable def m49 : Nat := certificateQuadGeo5R11PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo5R11PosZMask49
private noncomputable def m51 : Nat := certificateQuadGeo5R11PosZMask50
private noncomputable def m52 : Nat := certificateQuadGeo5R11PosZMask51
private noncomputable def m53 : Nat := certificateQuadGeo5R11PosZMask52
private noncomputable def m54 : Nat := certificateQuadGeo5R11PosZMask53
private noncomputable def m55 : Nat := certificateQuadGeo5R11PosZMask54
private noncomputable def m56 : Nat := certificateQuadGeo5R11PosZMask55
private noncomputable def m57 : Nat := certificateQuadGeo5R11PosZMask56
private noncomputable def m58 : Nat := certificateQuadGeo5R11PosZMask57
private noncomputable def m59 : Nat := certificateQuadGeo5R11PosZMask58
private noncomputable def m60 : Nat := certificateQuadGeo5R11PosZMask59
private noncomputable def m61 : Nat := certificateQuadGeo5R11PosZMask60
private noncomputable def m62 : Nat := certificateQuadGeo5R11PosZMask61
private noncomputable def m63 : Nat := certificateQuadGeo5R11PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo5R11PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo5R11PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo5R11PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo5R11PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo5R11PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo5R11PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo5R11PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo5R11PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo5R11PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo5R11PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo5R11PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo5R11PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo5R11PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo5R11PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo5R11PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo5R11PosZMask78
private noncomputable def m79 : Nat := certificateQuadGeo5R11PosZMask79
private noncomputable def m80 : Nat := certificateQuadGeo5R11PosZMask80
private noncomputable def m81 : Nat := certificateQuadGeo5R11PosZMask81
private noncomputable def m82 : Nat := certificateQuadGeo5R11PosZMask82
private noncomputable def m83 : Nat := certificateQuadGeo5R11PosZMask83
private noncomputable def m84 : Nat := certificateQuadGeo5R11PosZMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [68784, 43517, 63820, 47242, 23891, 23910, 24019, 70611, 18379, 214871, 35894, 63864, 35873,
    123, 71494, 204519, 18489, 23989, 100475, 43077, 139742, 74835, 150225, 45443, 397, 53963,
    73569, 142347, 18728, 305, 24505, 43611, 43132, 29686, 85601, 68853, 68933, 71133, 71649,
    24412, 71722, 35579, 94717, 76586, 64959, 36190, 92455, 73645, 160600, 8466, 176467, 78905,
    47925, 106142, 24642, 34142, 30378, 70703, 54185, 43841, 69184, 70725, 54352, 71904, 54302,
    100293, 175876, 193629, 24533, 24629, 24582, 69072, 64918, 27513, 168225, 77018, 24347, 30528,
    139933, 27664, 71788, 183950, 128533, 106306, 24233, 47955, 54848, 252820, 99749, 64789,
    54668, 209793, 54969, 8712, 144263, 48190, 211873, 64840, 28089, 54788, 79239, 189165, 71836,
    92630, 48098, 198978, 33562, 64782, 48433, 1756, 132798, 119731, 168378, 119980, 56157,
    173385, 169521, 220468, 65158, 55155, 172088, 46606, 199280, 36636, 74185, 9463, 126709,
    106237, 151896, 30906, 142830, 24762, 128851, 36703, 114196, 1890, 21236, 2002, 69241, 71861,
    140440, 171478, 55365, 31220, 45927, 56553, 3041, 136770, 69705, 66331, 135741, 133133, 71052,
    127509, 101016, 235255, 9595, 21414, 49106, 260708, 2455, 173392, 9297, 164822, 65274, 108180,
    101988, 37090, 44408, 57865, 50210, 66667, 50280, 66690, 2632, 4043, 58706, 58090, 46973,
    110866, 58126, 10395, 107003, 28788, 25411, 77705, 76880, 71090, 216161, 55114, 28325, 30886,
    57704, 135499, 109623, 223147, 243214, 9238, 72053, 171987, 45562, 86080, 12197, 209921,
    66767, 155544, 102242, 90056, 58026, 72214, 109537, 126042, 2833, 109789, 170054, 120675,
    75376, 25475, 200882, 249892, 126075, 169927, 204474, 94964, 107024, 28287, 77781, 57529,
    98876, 41871, 199007, 165274, 34219, 69821, 259873, 28461, 225599, 109212, 209895, 69480,
    28495, 173478, 69516, 25311, 77390, 31894, 209853, 122268, 206887, 127786, 120033, 31929,
    72537, 173434, 229809, 12445, 72234, 20917, 99859, 109555, 85013, 207028, 85282, 85033, 57514,
    58782, 12694, 120122, 223553, 120456, 100276, 127948, 200909, 72803, 75062, 254212, 9667,
    75045, 56741, 167956, 127106, 198328, 173164, 233645, 169824, 154696, 72282, 140881, 122607,
    84207, 223744, 276971, 87776, 235322, 173545, 59167, 284055, 13379, 292961, 99342, 170326,
    28974, 173599, 173615, 229673, 72904, 13636, 290395, 283426, 220711, 173238, 173679, 4760,
    240274, 281044, 31013, 115445, 13832, 137250, 75568, 173711, 38556, 173716, 270208, 207504,
    170624, 220753, 123356, 173750, 81021, 276907, 288375, 38605, 218556, 254479, 78008, 278311,
    244884, 123457, 42037, 254099, 91244, 81226, 73017, 22567, 5028, 239905, 271530, 73028, 91373,
    172804, 146651, 22664, 173782, 279963, 128645, 225873, 134295, 176129, 60326, 30712, 227415,
    51106, 284961, 234191, 118676, 75723, 266909, 263877, 115904, 278804, 240413, 267421, 60579,
    118736, 176077, 173284, 14800, 215305, 187775, 243564, 5598, 252135, 173909, 112478, 119793,
    264289, 33811, 39277, 141221, 60992, 196554, 15167, 39346, 153154, 276370, 258734, 283713,
    81879, 173974, 78629, 61263, 61279, 147079, 103724, 174010, 51639, 174021, 174032, 265735,
    51726, 174053, 287037, 215859, 87934, 82070, 174111, 208418, 61462, 283160, 174150, 178820,
    61478, 70307, 186158, 238422, 283835, 237626, 116677, 70365, 73270, 174195, 265799, 241726,
    178878, 252416, 165006, 45114, 280017, 68041, 263937, 179006, 130971, 260893, 32313, 227841,
    208700, 174249, 245234, 249667]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [193086, 138372, 259297, 288206, 162935, 126597, 174314, 61893, 232304, 259845, 6881, 40083,
    62036, 75941, 16577, 16592, 251671, 272260, 204120, 68185, 202768, 73365, 25989, 104881,
    104909, 257911, 174336, 148139, 264797, 138814, 240159, 131323, 16938, 229137, 127440, 286074,
    189621, 179300, 62532, 75993, 245435, 285603, 205125, 159273, 86927, 225173, 86929, 171267,
    168179, 275442, 174586, 283927, 17332, 98141, 174598, 63082, 29521, 17353, 268820, 168854,
    174624, 171834, 17442, 283218, 26039, 192418, 216514, 174652, 45373, 139195, 91890, 53492,
    23516, 250969, 218901, 292983, 68497, 108940, 277564, 194676, 163387, 68540, 174783, 236894,
    23620, 17724, 174787, 174805, 166261, 17766, 280749, 276244, 63445, 63467, 197348, 172515,
    141693]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [23869, 31128, 56, 42363, 68757, 30245, 203629, 63831, 35865, 47249, 47268, 35449, 157, 119106,
    128592, 63914, 69545, 73524, 181047, 68825, 132555, 281, 43562, 64038, 30313, 193268, 64016,
    27230, 111252, 139714, 7512, 47356, 83730, 27262, 181399, 47471, 18516, 189707, 27326, 113474,
    30347, 7861, 28317, 121893, 92401, 68832, 73738, 27607, 121871, 68972, 7772, 7452, 253, 30405,
    73551, 905, 166297, 47650, 29711, 64108, 71605, 183794, 54265, 24039, 93810, 43969, 24572,
    127012, 200226, 407, 63980, 54004, 48089, 43985, 64630, 226728, 54459, 194781, 183844, 54956,
    54412, 72092, 54723, 47768, 182984, 47739, 215967, 27337, 65401, 100925, 68954, 48248, 175445,
    211335, 45806, 132561, 182507, 100726, 69150, 8998, 31206, 54985, 65084, 66364, 48639, 56124,
    69750, 235282, 132955, 94852, 19288, 74163, 220001, 55833, 55846, 77291, 128117, 32989,
    133218, 180555, 222872, 71962, 69356, 65200, 9607, 56186, 55748, 92749, 177080, 140259,
    172115, 120531, 247421, 122348, 58325, 66022, 126058, 77723, 206958, 209969, 77804, 45687,
    1019, 64803, 142450, 238619, 195553, 55501, 10749, 11874, 71993, 176889, 233602, 65017, 79475,
    112240, 89260, 102702, 240093, 12120, 209909, 3342, 65914, 127604, 11194, 72511, 156977,
    20792, 250187, 57008, 35677, 80145, 218404, 58172, 170026, 30491, 57132, 3694, 30500, 72076,
    58742, 30984, 140754, 11489, 66013, 223531, 209966, 57403, 74230, 127303, 80685, 102561,
    102601, 163967, 207071, 45723, 25657, 122987, 157390, 175557, 157428, 72930, 59468, 176096,
    269586, 84930, 226824, 60303, 115781, 81677, 192972, 120191, 116006, 249933, 78143, 226255,
    242590, 234443, 39756, 126969, 116896, 272248, 110550, 155254, 257892, 143766, 68365, 213960,
    53426]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [7297, 78306, 7290, 53763, 74705, 24181, 232900, 128016, 53782, 45668, 42407, 30367, 64138,
    71617, 53813, 1396, 150385, 72191, 47420, 53935, 47501, 94141, 180507, 75290, 49824, 44621,
    26825, 54703, 77036, 64940, 176418, 71848, 71000, 30581, 72331, 66252, 73651, 101217, 176907,
    122691, 38076, 12861, 155480, 277377, 271550, 224510, 246164, 52320, 280564, 62515, 237026]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [7297, 53763, 42407, 53916, 74705, 24181, 232900, 64138, 128016, 53782, 45668, 24946, 43952,
    71617, 7730, 35644, 69050, 53813, 64176, 1396, 94308, 75290, 101303, 72191, 47420, 53935,
    47501, 30808, 180507, 135112, 54095, 71848, 30581, 64693, 49824, 1058, 183287, 54703, 64940,
    176418, 71000, 187526, 72331, 140654, 270257, 66906, 102552, 12861, 271550, 229470, 230295,
    52320, 280564, 62515]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [13, 78306, 27167, 210827, 23951, 7290, 18853, 64614, 30367, 74762, 64001, 180507, 113470,
    74705, 65098, 43273, 47420, 77036, 135112, 64245, 71850, 30581, 20420, 122691, 141043, 277385,
    230104, 224510, 246164, 229470, 230295, 175782, 280564]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 7290, 30367, 18853, 53763, 64138, 7498, 18579, 94141, 71617, 108548, 53813, 64001, 1396,
    180507, 113470, 30808, 75290, 98730, 49824, 44621, 46124, 43273, 47420, 85593, 183287, 77036,
    64940, 64245, 200763, 122174, 122691, 106466, 12861, 59659, 277377, 224510, 246164, 229470,
    143457, 186254, 230295, 280564]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [13, 23869, 53763, 42341, 42363, 30245, 32793, 63914, 70630, 35449, 78703, 132555, 181047, 7512,
    64038, 69050, 105918, 35963, 30405, 181399, 18579, 43562, 29711, 232900, 407, 69173, 18516,
    113474, 7629, 83740, 47471, 68832, 139714, 24946, 53935, 27414, 85593, 27326, 71617, 76495,
    71821, 18988, 64109, 27607, 94308, 27337, 54239, 77003, 7772, 135112, 54629, 54465, 113470,
    64175, 43952, 71605, 127012, 54095, 64940, 151607, 29820, 175445, 78979, 175493, 19251, 905,
    71935, 64568, 188722, 1058, 54956, 93810, 71141, 54134, 180507, 9009, 85806, 85734, 8802,
    43044, 183287, 43969, 68954, 43985, 226728, 74899, 75290, 180555, 55919, 66364, 55199, 141891,
    127594, 205419, 235282, 58325, 102561, 183844, 54004, 54412, 76820, 142152, 29957, 55835,
    55846, 133218, 76315, 168561, 71962, 156615, 56128, 56186, 101655, 66530, 75327, 80361,
    120531, 57008, 247421, 170026, 3694, 77741, 67088, 136734, 132955, 26450, 200286, 1383, 85961,
    19782, 78466, 84733, 142450, 77291, 238619, 66252, 56532, 55501, 169574, 69356, 127468,
    132648, 48544, 55664, 9607, 163812, 211076, 87461, 240093, 79940, 107868, 69500, 211915,
    129181, 28017, 34546, 66592, 71229, 92997, 69891, 99045, 250187, 46124, 57066, 58734, 106952,
    58217, 3719, 30984, 270257, 223531, 209966, 90258, 175914, 70122, 58448, 127303, 84137, 58469,
    155582, 132717, 140910, 203899, 13288, 266715, 122987, 175557, 267838, 173248, 244152, 72930,
    59468, 172980, 170659, 240331, 178145, 220875, 115781, 81677, 283771, 15037, 171013, 243597,
    60838, 230171, 175978, 249933, 119567, 75846, 39482, 231984, 226255, 229470, 263905, 279085,
    250623, 73292, 230295, 196750, 61791, 279128, 116896, 34979, 248586, 246021]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [70595, 63831, 203629, 157, 56, 7297, 204257, 73524, 47420, 42407, 92401, 68825, 69545, 111252,
    183794, 30313, 73551, 253, 47501, 36141, 7704, 68972, 7730, 53813, 64016, 281, 69593, 176418,
    30284, 24039, 73738, 72092, 54111, 54723, 54459, 30581, 128808, 86445, 24353, 64138, 7861,
    47768, 31568, 72191, 92749, 56348, 168986, 87201, 89972, 119400, 197672, 149325, 209969,
    45723, 176096, 59763, 84930, 271550, 60729, 116006, 263425, 242590, 252413, 124552, 52320,
    272248, 257892, 62515, 68365, 73418]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [70595, 7297, 107634, 204257, 53824, 26216, 47501, 42407, 92401, 95975, 111252, 47680, 73749,
    53813, 210845, 142308, 70896, 36290, 24353, 18715, 69593, 21190, 47570, 111890, 128808, 70890,
    48323, 54703, 68972, 7730, 71000, 55027, 65059, 86445, 37512, 65371, 45723, 64176, 43798,
    88351, 54111, 92513, 54723, 36420, 69150, 54985, 9691, 75132, 86244, 119400, 28744, 118604,
    76407, 149325, 78519, 59388, 75690, 238020, 60733, 158471, 252413, 124552, 52237, 237686,
    280523, 292752, 52320, 272248, 82910, 68365]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [63831, 31128, 203629, 68806, 119106, 33169, 30313, 92401, 68825, 111252, 183794, 73551, 18715,
    53813, 166297, 30394, 64016, 253, 7498, 53942, 68972, 281, 24039, 94141, 54459, 47768, 74163,
    65192, 63980, 36122, 33637, 54723, 69150, 86445, 12575, 25657, 73738, 72092, 48248, 182984,
    54985, 10749, 69736, 134569, 77555, 11194, 80441, 28744, 44721, 12646, 72768, 134605, 78519,
    209969, 288510, 59659, 84930, 120191, 116006, 242590, 234443, 272248, 237931]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [70595, 203629, 107634, 87177, 96074, 68825, 33169, 26220, 18956, 30313, 95975, 73551, 53942,
    183794, 210845, 7498, 43798, 43775, 18715, 70890, 70896, 111890, 47768, 74163, 36122, 64745,
    33637, 180360, 79353, 86445, 54111, 98694, 135374, 169507, 36613, 160390, 199025, 11874,
    92819, 134569, 122649, 42571, 92768, 28744, 118604, 172908, 149325, 12575, 211946, 37512,
    12646, 95342, 78519, 238020, 60646, 236214, 252413, 124552, 237686, 292752, 263966, 82910]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [13, 23951, 31128, 7290, 30245, 203629, 63831, 42363, 47268, 63914, 69545, 73524, 18853, 53831,
    68825, 30821, 33169, 212318, 24101, 7498, 64016, 30313, 139714, 253, 100462, 7512, 64038, 281,
    193268, 30367, 64001, 73551, 68832, 27326, 99738, 7772, 8111, 92401, 111252, 407, 121871,
    33873, 30347, 113470, 64231, 83730, 64109, 144888, 74934, 166297, 64630, 183794, 54032, 29711,
    118310, 200226, 30394, 69150, 74163, 70881, 93810, 18516, 7637, 63980, 1019, 77036, 120417,
    182984, 151662, 134490, 176210, 120563, 24572, 48248, 43985, 180507, 211335, 19184, 194781,
    36223, 26387, 31206, 30438, 168518, 10782, 19532, 85820, 200199, 27607, 54629, 100726, 188258,
    3082, 56136, 101510, 21101, 73738, 65401, 54004, 107706, 68954, 100109, 72092, 100981, 113678,
    175445, 55833, 235166, 118524, 74053, 172686, 65200, 69736, 37640, 200738, 12218, 120531,
    10322, 44621, 41779, 43273, 99188, 211946, 206958, 80252, 209969, 77794, 24039, 77426, 27301,
    8199, 215723, 64803, 32989, 65098, 133218, 55140, 20426, 10749, 11878, 27980, 120612, 240093,
    99820, 122474, 102064, 122527, 209909, 65914, 127604, 11194, 11248, 175539, 250187, 57008,
    80500, 136049, 166393, 114441, 30491, 46670, 12575, 66013, 11558, 72755, 140839, 12646,
    160094, 99201, 106466, 110900, 102601, 233235, 78552, 25657, 228644, 72938, 123167, 141043,
    277385, 274847, 84930, 113005, 249231, 119687, 244951, 175177, 230104, 118809, 120191, 5627,
    224510, 277019, 246164, 78648, 25966, 229470, 143457, 250623, 234443, 158690, 210410, 214686,
    39756, 126969, 175775, 273470, 284156, 116896, 175782, 110550, 208986, 155254, 175845, 213762]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [56, 210827, 78306, 23869, 35373, 27167, 47249, 87382, 134951, 47356, 18564, 109498, 30405,
    45687, 226728, 48639, 57403, 18579, 70961, 74762, 31441, 54985, 128117, 74705, 47471, 96002,
    94852, 64614, 48089, 25061, 66364, 157006, 209966, 70137, 207071, 238807, 60303, 116550,
    116703, 272248, 68365]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [56, 23869, 42337, 35449, 18564, 18579, 71605, 30405, 226728, 65192, 45687, 195470, 48639,
    57403, 181399, 69173, 47471, 26450, 31441, 54985, 76495, 18715, 113474, 94852, 54412, 42502,
    231447, 98730, 66364, 11101, 200763, 140259, 3694, 42678, 157006, 209966, 127303, 207071,
    157428, 269586, 115781, 192972, 5554, 103394, 226255, 226279, 272248]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [42337, 210827, 78306, 68806, 35373, 35952, 27167, 134951, 127067, 105887, 111236, 24314,
    128016, 27562, 71522, 43584, 30405, 139992, 65192, 96065, 120553, 96002, 70808, 74762, 76540,
    216796, 181479, 24949, 45687, 27432, 48089, 8127, 109884, 83786, 34012, 171870, 231447,
    134530, 19887, 98894, 21322, 56107, 209966, 93194, 25792, 243465, 233051, 116550, 116703,
    238494]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [42337, 210827, 35373, 27167, 134951, 18564, 127067, 111236, 71522, 30405, 18579, 7621, 139992,
    113580, 199266, 226728, 65192, 142308, 120553, 163872, 48639, 216796, 18715, 1125, 98894,
    76540, 192801, 57276, 181479, 76495, 27424, 8127, 25061, 109884, 83786, 7737, 100842, 8802,
    145591, 134530, 21322, 11101, 200763, 72205, 2738, 273639, 31768, 28856, 180662, 126103,
    240807, 175132, 226279, 127862]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 42337, 32793, 203629, 63914, 132555, 30821, 68825, 33169, 7510, 26220, 7498, 64001, 47471,
    113474, 18579, 30405, 7629, 68832, 27294, 83730, 18956, 30367, 18715, 83713, 73551, 69173,
    64109, 53942, 76495, 121867, 183794, 113470, 43952, 33577, 83786, 94141, 182984, 85593, 71759,
    47629, 111218, 74163, 907, 48063, 30394, 195470, 64231, 34412, 85820, 64940, 96095, 71605,
    180507, 151607, 36223, 48248, 139984, 54876, 226728, 194781, 47768, 8902, 79002, 8802, 36122,
    1058, 1019, 85207, 127012, 215723, 180360, 74899, 54004, 188722, 118524, 11874, 48977, 194241,
    183844, 64745, 68954, 33637, 19086, 223121, 98894, 168561, 76860, 235166, 177080, 10326,
    90065, 247421, 37862, 12575, 95342, 72768, 102563, 134605, 72293, 114748, 27703, 27301, 8199,
    55835, 55846, 134530, 180555, 132648, 108491, 9121, 9692, 37640, 187578, 92997, 49581, 21635,
    77573, 120531, 77629, 4135, 166393, 41494, 243191, 118604, 2738, 170026, 41779, 235282, 11580,
    211946, 99201, 66140, 77741, 106466, 233235, 3873, 209969, 126103, 25657, 76627, 43910, 78466,
    75284, 77291, 32989, 69736, 173140, 48562, 197496, 223447, 161564, 9607, 222519, 92819, 87461,
    79894, 240093, 112083, 99820, 134569, 211915, 77365, 129181, 11101, 28017, 50195, 174960,
    49531, 3342, 122649, 69891, 42571, 99045, 140259, 112978, 165305, 72205, 161830, 28744, 58162,
    3694, 26877, 30984, 57276, 273639, 209966, 43273, 11554, 140839, 12646, 180670, 77723, 166152,
    78519, 132713, 114732, 20210, 251217, 195085, 220635, 250365, 45588, 289246, 38533, 170617,
    59659, 201665, 175132, 269571, 240331, 169141, 71344, 196315, 280241, 81496, 115781, 238020,
    130292, 224255, 170796, 76921, 14756, 215292, 192972, 118809, 175215, 222702, 271320, 171715,
    283624, 120191, 116021, 39168, 171013, 243597, 175231, 25926, 249933, 226279, 229470, 153651,
    250623, 234443, 265826, 108815, 249569, 39756, 126969, 130929, 164095, 249627, 162865, 252726,
    6727, 234634, 206199, 110589, 68245, 276922, 62354, 237931, 265938, 40399, 193926, 225735,
    168794, 265963]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [30245, 63831, 42363, 23869, 35449, 31128, 47268, 70630, 68806, 7290, 105918, 64016, 24039,
    64038, 18853, 30347, 139714, 253, 27326, 407, 144888, 140020, 111252, 92401, 281, 54629,
    78703, 30313, 77036, 74934, 68972, 166297, 33873, 69050, 181399, 7637, 63980, 27607, 7772,
    8111, 175445, 29711, 27230, 26450, 99736, 72092, 43985, 36432, 120417, 56532, 3082, 86445,
    73738, 8367, 100726, 69150, 84733, 142450, 10749, 55664, 31828, 163812, 127604, 250187, 57008,
    44621, 11489, 90258, 141970, 57401, 127303, 58469, 244152, 72930, 219671, 141144, 84930,
    246863, 118926, 226255, 246164, 25966, 143457, 116896, 45243]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [7306, 30245, 23869, 42363, 70630, 35449, 87177, 64038, 35930, 96074, 27326, 30313, 63952,
    87189, 407, 18517, 210845, 19251, 139714, 27337, 94308, 69050, 64260, 181399, 27230, 1131,
    27607, 7772, 120417, 175445, 175493, 43562, 64175, 26450, 33619, 36409, 54109, 29957, 84733,
    20306, 56532, 160390, 127468, 156647, 145095, 86445, 67088, 53935, 94852, 76822, 78979,
    135374, 142450, 76315, 55664, 164841, 31828, 111678, 163812, 56186, 101655, 79887, 80361,
    66592, 80441, 72511, 92768, 134006, 250187, 75345, 44636, 3719, 77681, 270257, 58325, 90258,
    141970, 58448, 127303, 84137, 58469, 34740, 203899, 72930, 219671, 129932, 191416, 230171,
    39482, 231984, 226255, 246164, 252413, 73292, 279128, 292752, 116896, 45251, 248586, 82910,
    62516]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [32767, 30245, 42363, 27167, 188516, 7306, 23951, 47268, 31128, 7290, 30313, 139714, 18853,
    64038, 30347, 134897, 100462, 54032, 18650, 78724, 212318, 120417, 64260, 7637, 54992, 27401,
    175445, 211335, 188258, 20306, 56136, 135835, 24039, 25061, 72092, 77036, 113678, 167939,
    163812, 200738, 72444, 120970, 99188, 216796, 72930, 165955, 84930, 186232, 284156, 45251,
    52855]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [32767, 27167, 7306, 188516, 139755, 18505, 18853, 210845, 33509, 30347, 24158, 96074, 78830,
    134897, 193377, 36386, 78724, 27230, 7637, 43637, 165259, 106333, 54992, 64260, 144244,
    145095, 69050, 8367, 161356, 20306, 101188, 10842, 86445, 71645, 1131, 36409, 44022, 32963,
    167989, 232961, 13049, 99118, 3592, 57306, 209948, 90258, 141970, 99887, 10592, 191338,
    249809, 252413, 116789, 191879, 284156, 273886, 144744, 45251, 62281, 82762, 248586, 82910]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [13, 87177, 45749, 32793, 23891, 42341, 132555, 107634, 26216, 150225, 69050, 63864, 78703,
    33509, 74835, 47287, 83713, 18956, 85782, 85593, 210845, 68853, 193377, 27230, 43077, 96074,
    85542, 176226, 63930, 18715, 83740, 27326, 76495, 7629, 111890, 54425, 27461, 109481, 193629,
    36190, 29820, 36290, 54434, 211377, 252820, 54743, 85139, 144244, 206465, 64299, 197441,
    71605, 71674, 142308, 36386, 64674, 128533, 43093, 83942, 54707, 76211, 198978, 29957, 232900,
    100301, 134980, 139815, 8445, 68954, 106142, 64940, 33577, 87189, 76268, 8343, 121931, 43952,
    76822, 47955, 71133, 71663, 106103, 71141, 109134, 1058, 33619, 24574, 79148, 24412, 183844,
    27301, 71908, 1439, 169507, 76860, 238619, 128833, 168277, 168531, 49912, 36949, 37640, 48063,
    54412, 19086, 19782, 79353, 78466, 31220, 80285, 42458, 169551, 235442, 56532, 169574, 101133,
    127468, 169625, 79726, 205272, 194241, 55619, 88115, 164841, 9121, 9138, 30838, 2455, 127594,
    173392, 9049, 135431, 55425, 161442, 79628, 142467, 57706, 69356, 132648, 3092, 181598,
    240747, 48953, 169952, 135499, 65226, 9540, 28461, 92819, 109048, 79940, 133256, 129181,
    11101, 74512, 3319, 166098, 66653, 86088, 169663, 169824, 169690, 96424, 28656, 72485, 80057,
    21635, 89433, 56969, 267950, 90054, 161686, 136068, 164883, 166393, 86445, 58065, 136521,
    172088, 160390, 133753, 48570, 127509, 239821, 3262, 79869, 49387, 114265, 122253, 79894,
    98941, 173474, 211915, 74508, 87500, 71225, 80387, 57937, 102793, 106865, 134254, 76570,
    50385, 169699, 92768, 204638, 58630, 20817, 37792, 247421, 95238, 93963, 72578, 12445, 66809,
    112308, 57066, 58734, 170026, 37341, 76394, 142875, 183053, 93073, 122365, 57234, 183659,
    30984, 99176, 41789, 233662, 141970, 226056, 154688, 157032, 110174, 169907, 25599, 37512,
    181367, 20189, 11618, 180670, 166152, 84137, 220440, 77741, 67088, 4297, 37584, 95392, 66168,
    112871, 79282, 56358, 206993, 30630, 96400, 58162, 170038, 162082, 20913, 2859, 166441,
    150448, 77681, 107003, 57276, 206917, 200973, 85013, 169875, 57411, 70069, 140839, 142228,
    42922, 66115, 69528, 204280, 78519, 34397, 84867, 127948, 140881, 80731, 170117, 226068,
    244363, 201124, 225674, 233901, 80800, 58967, 59007, 30076, 13234, 87772, 170224, 212812,
    210711, 72842, 94198, 170313, 172951, 99342, 269350, 170339, 99929, 170367, 38245, 181852,
    268695, 229358, 220635, 173223, 201403, 227228, 90879, 170437, 170454, 170474, 94220, 259771,
    13725, 42985, 170492, 150278, 97456, 259117, 72966, 254939, 146279, 137271, 170547, 78565,
    170572, 219671, 13945, 41988, 231323, 38548, 170601, 144196, 170617, 172980, 91064, 14089,
    291131, 143109, 146356, 91145, 274088, 170659, 123377, 166924, 241220, 137455, 141134, 269579,
    42016, 262215, 84282, 59930, 254983, 268280, 213019, 25764, 84304, 170688, 170714, 115601,
    170735, 164678, 71344, 282540, 60200, 173794, 207795, 283579, 272137, 132278, 126746, 128319,
    81500, 123725, 107950, 60314, 176143, 115781, 278023, 75690, 84351, 51181, 234191, 238020,
    5254, 224209, 281733, 281758, 167082, 170767, 232556, 170783, 75764, 170796, 76921, 14756,
    170844, 188863, 14781, 265106, 170851, 170874, 121223, 291956, 170929, 236146, 283624, 280753,
    126516, 214834, 39224, 171013, 146958, 256659, 247629, 171082, 277848, 236313, 236325, 181999,
    230169, 236338, 61478, 15585, 248514, 52044, 165316, 104109, 234364, 279847, 272965, 153651,
    61616, 252413, 223041, 252416, 178951, 196750]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [240419, 191963, 6306, 237697, 283016, 276385, 130929, 141338, 82515, 264715, 164095, 127144,
    195297, 287794, 208700, 42056, 165037, 287609, 280645, 45742, 245234, 160823, 174282, 252726,
    144744, 236473, 204120, 202768, 283214, 236482, 167445, 226602, 271418, 62412, 291568, 16884,
    248586, 6974, 265938, 228151, 167536, 16936, 254060, 241836, 40409, 82910, 117382, 229152,
    270521, 52871]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [70595, 47242, 23869, 53763, 24019, 23910, 63820, 68784, 88328, 7376, 64038, 64053, 123, 70630,
    35873, 142104, 204519, 139742, 181399, 53824, 397, 64175, 69173, 78812, 30405, 19058, 113470,
    18685, 183287, 95975, 47471, 64766, 69203, 76800, 215102, 105918, 43611, 151607, 47570, 70703,
    35963, 53935, 71722, 73645, 77003, 69007, 165226, 88351, 222141, 43775, 54095, 29686, 43830,
    43798, 106065, 226728, 75034, 113474, 70890, 71821, 142152, 7958, 70985, 70748, 98694, 8641,
    8802, 78905, 43969, 35579, 94308, 92513, 168225, 54969, 43044, 71645, 905, 24558, 79196,
    64789, 36420, 55114, 235255, 142830, 156647, 77147, 106196, 85207, 64451, 1383, 78979, 21236,
    142450, 154596, 141891, 50612, 66530, 75327, 75345, 70725, 70896, 1094, 1204, 69072, 64918,
    55833, 2002, 55846, 171478, 220468, 168561, 125851, 136770, 74185, 69709, 66331, 133133,
    71993, 109623, 49120, 79776, 56186, 101655, 10950, 84828, 197541, 145339, 69500, 80361, 86244,
    50210, 171987, 50284, 99045, 102242, 49592, 140259, 156977, 58682, 28744, 58706, 176948,
    109537, 65946, 212488, 75062, 1265, 84733, 75284, 77291, 180555, 66310, 188722, 24737, 118503,
    48544, 165496, 49106, 66400, 75139, 57782, 83864, 240093, 145629, 122492, 3294, 11203, 92997,
    49550, 173178, 206887, 37774, 74132, 4043, 49626, 30973, 96834, 10358, 74219, 46145, 72076,
    58217, 96901, 57251, 58742, 270257, 58325, 58357, 44721, 20996, 85282, 126075, 67077, 72282,
    57514, 93162, 155582, 98876, 238703, 80783, 216926, 145964, 276971, 13288, 173212, 166637,
    256436, 28974, 4635, 244100, 241191, 162316, 173238, 137113, 173248, 97535, 75568, 214945,
    240106, 46259, 240331, 265687, 191416, 22664, 292406, 120156, 60237, 272153, 227415, 155046,
    173053, 146904, 278804, 219938, 192972, 81749, 178419, 271320, 171715, 243564, 60733, 116021,
    283771, 60809, 247925, 175231, 175963, 60941, 260461, 263905, 234307, 260500, 265799, 124552,
    237686, 61791, 279128, 253201, 71421, 6449, 164100, 179059, 165852, 165991, 179101, 196846,
    68208, 257911, 240159, 105052, 143730, 246021, 117362, 52819]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [30245, 7297, 70611, 43517, 181047, 63914, 35449, 139714, 47501, 105890, 47086, 69659, 7772,
    113512, 100577, 24353, 24946, 142347, 154545, 54465, 27513, 54537, 176517, 53967, 27337,
    34142, 94138, 71617, 54629, 64568, 128808, 1873, 43562, 18516, 64176, 68933, 54703, 54302,
    54134, 54239, 210532, 54668, 71000, 64844, 120803, 65059, 269119, 156615, 55501, 1756, 132798,
    56136, 119400, 45896, 26450, 43985, 18988, 199549, 55027, 69241, 55165, 71962, 10698, 151896,
    101016, 56172, 9691, 34546, 79989, 3346, 66767, 58090, 223531, 70123, 58782, 200909, 49744,
    267838, 59388, 4760, 239859, 30712, 124108, 249526, 52237, 280523, 261614, 52320]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [7272]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [30245, 70611, 43517, 181047, 35930, 35449, 63914, 45443, 24946, 64231, 33637, 36122, 113512,
    100577, 7772, 8639, 68825, 23989, 142347, 139714, 18489, 7498, 53967, 68832, 34142, 32956,
    71617, 54664, 55180, 3085, 43562, 18517, 27337, 68933, 54302, 8902, 269119, 1756, 132798,
    25161, 26450, 18988, 64840, 69241, 133218, 199025, 151896, 134569, 176190, 66661, 122649,
    66767, 58090, 80547, 58782, 102561, 99873, 200909, 173349, 175557, 267838, 250365, 4760,
    30712, 146703, 266909, 173909, 243597, 62281, 263966, 225735]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [70611, 43517, 35930, 181047, 63952, 70640, 160571, 85580, 64368, 53986, 42393, 105890, 64231,
    47086, 69659, 113512, 24353, 154545, 8639, 68825, 36116, 48294, 94138, 210532, 225943, 131822,
    54664, 3085, 119400, 18517, 74389, 25080, 19283, 32956, 8902, 86041, 19927, 101188, 154687,
    189300, 43637, 74033, 220046, 65413, 36409, 64844, 65059, 83801, 113873, 106605, 49854, 25161,
    56678, 10216, 12005, 134569, 120647, 79989, 176190, 154811, 96807, 72521, 58693, 80547, 41833,
    99873, 49744, 278324, 14534, 30714, 146703, 271604, 243593, 249526, 261614, 32313, 82726,
    225735]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [70595, 43516, 47242, 68788, 68825, 24110, 35930, 64053, 210520, 123, 42393, 35873, 95965,
    70630, 46506, 53824, 204519, 125761, 24353, 181399, 70640, 105890, 64368, 160571, 397, 85580,
    64175, 69173, 85129, 53935, 53986, 47471, 27289, 95975, 215102, 154545, 70703, 77003, 106065,
    85610, 64231, 47570, 43830, 74033, 85820, 69659, 64959, 47631, 75034, 18685, 225943, 54095,
    176467, 8639, 165226, 105918, 47086, 199981, 113512, 43692, 7958, 43775, 139906, 69203, 64896,
    183287, 19302, 94308, 32956, 54664, 692, 64844, 204393, 35963, 36409, 27388, 35579, 31359,
    32940, 108263, 70890, 71821, 19058, 142152, 76800, 41625, 121867, 210532, 19408, 85829,
    133006, 381, 77147, 66192, 27703, 64614, 25080, 19283, 48390, 161356, 168946, 37969, 9977,
    3085, 25161, 34475, 64177, 78905, 43969, 48294, 64451, 131822, 92513, 36420, 114013, 125851,
    86041, 106605, 160920, 56157, 120612, 92704, 134590, 75345, 119400, 36116, 220046, 65413,
    1204, 88892, 94338, 48351, 65059, 83801, 55833, 77291, 144402, 94796, 168420, 168561, 64994,
    66310, 267256, 74185, 19927, 155513, 71052, 79397, 163789, 190568, 141891, 145095, 10216,
    20566, 69840, 57782, 28517, 96713, 66530, 79997, 50210, 96751, 171987, 96772, 50284, 154687,
    11203, 206811, 10358, 72234, 72076, 57154, 189300, 41833, 86556, 49744, 25662, 58569, 71645,
    64731, 106196, 70896, 176401, 74389, 1025, 78979, 98782, 132590, 113873, 85989, 133218,
    188722, 118503, 233772, 165496, 79421, 66400, 69770, 215654, 49341, 101655, 106788, 10950,
    220399, 84828, 197541, 145339, 134567, 120647, 74490, 56347, 3294, 174960, 176190, 50250,
    65893, 154657, 49550, 11259, 72521, 162067, 96844, 89506, 42602, 99118, 65946, 212488, 96901,
    57251, 195747, 89665, 270257, 80547, 10509, 44725, 126075, 83909, 94177, 12694, 99873, 223553,
    114868, 93277, 97116, 277243, 13317, 38384, 172965, 137394, 86735, 240106, 99507, 265687,
    214525, 172995, 191416, 172804, 224084, 278324, 120156, 239002, 231645, 60326, 30714, 260401,
    81561, 173008, 146759, 173053, 207927, 278804, 240413, 248383, 271604, 219938, 158146, 280287,
    267239, 116021, 75807, 75813, 227477, 175963, 171775, 171785, 232775, 208152, 120226, 158457,
    173059, 15912, 174195, 124552, 249526, 274860, 126338, 279128, 71421, 138209, 232585, 164100,
    254005, 16346, 196934, 124858, 73365, 82726, 42096, 192067, 105052, 167573, 246021, 117362,
    287190]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [7272]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [7272]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [53763, 35448, 63820, 70677, 43637, 43648, 63952, 78830, 78812, 286, 23910, 18517, 113470,
    53942, 47783, 151607, 36163, 64745, 142450, 2304, 92800, 33287, 71722, 54876, 226728, 36221,
    77127, 55846, 101188, 36943, 190786, 99045, 140259, 11386, 30405, 64918, 89012, 21236, 84733,
    173135, 83828, 69709, 24737, 235255, 156647, 10973, 12005, 145629, 122492, 173164, 58693,
    58425, 75062, 290395, 137113, 204861, 191458, 175691, 185466, 81749, 271320, 171715, 245875,
    175231, 234307, 61791, 82467, 6449, 39837, 189064]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [32767, 23951, 23932, 27214, 70677, 18517, 63952, 154510, 43648, 47448, 36163, 286, 77127,
    274478, 183951, 2304, 53942, 92554, 24513, 30302, 64745, 92800, 54992, 45807, 2327, 36966,
    49141, 50364, 30405, 33287, 8199, 89012, 128689, 184287, 56172, 182347, 10973, 108626, 50739,
    89957, 190786, 190836, 215153, 11335, 188395, 201102, 137111, 137616, 61791, 82467, 6449,
    237964]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43517, 47242, 188516, 70611, 24019, 23910, 68784, 68825, 35930, 139742, 76764, 33169, 42393,
    35873, 18489, 125761, 35894, 78830, 69173, 43637, 64231, 18517, 53942, 7498, 47471, 19058,
    180507, 226728, 183287, 126672, 75034, 75002, 25072, 175876, 76802, 54122, 160600, 225943,
    98694, 8639, 64959, 7757, 54876, 54664, 19638, 168518, 78907, 121867, 262524, 75086, 161356,
    183950, 71645, 1131, 150337, 168225, 64844, 113470, 70725, 8199, 85820, 69072, 54969, 65413,
    54294, 64451, 71722, 8902, 47042, 55846, 20306, 55214, 168378, 24233, 33937, 36409, 21236,
    134530, 220468, 10680, 3085, 109623, 235255, 119731, 145095, 176190, 156977, 176401, 85207,
    84733, 98894, 136770, 86041, 66331, 133133, 11892, 71993, 188337, 101188, 56680, 50612,
    174953, 125962, 50232, 171987, 66690, 92997, 102242, 106891, 10326, 28744, 99118, 243191,
    129044, 212488, 102473, 89679, 44721, 11663, 34740, 27711, 75284, 77291, 36490, 165274, 65158,
    85861, 197585, 11874, 165496, 108491, 49106, 84757, 10950, 10973, 12005, 87461, 240093, 28495,
    134569, 25311, 173164, 112100, 11180, 50210, 96772, 49550, 76499, 145402, 42571, 99045, 77573,
    140259, 120531, 96834, 10358, 74219, 4135, 161830, 46973, 161840, 3694, 57294, 120675, 20962,
    80547, 10509, 76880, 126720, 12646, 86556, 71090, 95342, 257185, 155582, 99887, 132717, 44312,
    57529, 93859, 200909, 57595, 177384, 93226, 11818, 162154, 115200, 166637, 115224, 289017,
    162316, 94522, 204861, 123274, 91088, 201665, 42000, 240106, 240331, 14231, 91244, 5028,
    172804, 239002, 279962, 14594, 115707, 255047, 119500, 73111, 172227, 172249, 60404, 278804,
    271604, 290405, 14800, 171715, 116021, 39168, 244655, 243593, 245875, 172380, 39277, 175231,
    60941, 234307, 29215, 162685, 178878, 73316, 128384, 61791, 6449, 264193, 39837, 52487,
    234634, 228036, 73365, 68208, 189064, 45251, 25989, 62281, 68245, 224953, 245340, 209058,
    263966, 105052, 225735, 246029, 179300]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [70595, 7306, 139755, 63820, 123, 64053, 70640, 204519, 64175, 70630, 27294, 23989, 7510, 95975,
    215102, 45443, 100577, 68832, 64038, 53935, 73551, 397, 54109, 36122, 94308, 222141, 151607,
    181399, 43830, 142347, 18685, 907, 70890, 94852, 77003, 64260, 70703, 85601, 53967, 83786,
    165226, 8802, 142450, 19880, 151896, 75327, 69184, 64918, 94717, 76586, 64789, 144402, 1756,
    79417, 156647, 128851, 50853, 109537, 57306, 270257, 68933, 77147, 34142, 1383, 142152, 92513,
    78979, 47768, 74163, 8641, 83801, 69241, 55114, 171478, 28325, 135741, 48544, 141891, 260708,
    9692, 101655, 21538, 92704, 145339, 3294, 80361, 209853, 74128, 4043, 47056, 126075, 67077,
    72282, 223553, 28974, 250365, 244884, 22567, 292406, 120156, 134295, 146703, 173053, 192972,
    263905, 237626, 265799, 249569, 279128, 227841, 164100]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [70595, 63820, 64053, 160571, 53824, 95975, 70640, 64175, 24353, 204519, 70630, 64368, 105918,
    215102, 53935, 53986, 100577, 47570, 36163, 397, 47086, 113512, 181399, 35963, 43611, 43830,
    74033, 33287, 222141, 18685, 70890, 88892, 94308, 7811, 77003, 47631, 70703, 28074, 31465,
    85129, 64745, 32940, 32956, 151607, 92513, 165226, 8659, 128795, 64177, 36116, 64723, 106196,
    1160, 1019, 142450, 171478, 19880, 144402, 66310, 135733, 19927, 79397, 141891, 79417, 34475,
    10216, 66530, 79989, 66731, 189300, 270257, 72732, 220046, 1265, 77147, 43969, 74389, 1383,
    142152, 78979, 83801, 69241, 85989, 161472, 173135, 267256, 118503, 48544, 156647, 36943,
    20566, 57782, 101655, 50624, 92704, 84828, 145629, 145339, 69500, 120647, 3294, 86244, 37707,
    50284, 11259, 49592, 162067, 58026, 37853, 11386, 72644, 96901, 126075, 72282, 58805, 93162,
    233235, 22257, 235307, 290395, 157526, 137394, 94535, 180766, 185142, 265687, 173008, 173053,
    192972, 81749, 280287, 178419, 175963, 263905, 278461, 265799, 249569, 279128, 112669, 164100,
    112683, 45232, 82726, 240159]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [32767, 27167, 7306, 18505, 18853, 30821, 63820, 204519, 7510, 30347, 18650, 45443, 43139,
    211563, 36163, 24158, 43611, 397, 142347, 176308, 73551, 53963, 30367, 1019, 7811, 85601,
    36122, 94717, 54605, 70703, 113474, 54352, 525, 64260, 28074, 74163, 109522, 128851, 220046,
    68933, 33287, 54992, 43910, 83786, 8640, 223121, 9595, 223553, 69184, 1160, 30528, 34142,
    44022, 28325, 65508, 30906, 31853, 9692, 92704, 99820, 45562, 66731, 195773, 43273, 11580,
    126075, 211946, 169927, 216796, 231582, 107024, 233235, 10592, 223744, 195387, 289246, 180766,
    292666, 164025, 237626, 191879, 249569, 16118, 227831, 273886, 227841, 240159]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7306, 23951, 78684, 68775, 70640, 303, 100577, 18650, 286, 27294, 215102, 36163, 78724, 74375,
    163697, 64420, 118296, 24158, 30367, 220046, 43139, 171865, 43828, 18685, 54605, 7811, 64260,
    799, 54728, 54684, 33287, 106196, 85129, 64723, 171443, 88892, 83786, 28074, 36458, 168511,
    44022, 94777, 55181, 73738, 24985, 24399, 54992, 166297, 46769, 128045, 74163, 8659, 171478,
    144402, 106605, 19925, 65199, 9472, 215636, 128851, 9692, 65654, 66731, 72732, 43845, 64745,
    1265, 204407, 74389, 142152, 8491, 223121, 161472, 65508, 36506, 118503, 48544, 31853, 20566,
    109983, 21538, 50624, 49396, 248040, 99820, 120647, 37683, 2642, 49592, 90012, 73697, 162067,
    212651, 37853, 112295, 250203, 101821, 34703, 195773, 226024, 247719, 10592, 223744, 235307,
    272050, 256509, 59574, 207575, 180750, 180766, 178084, 265687, 137616, 254114, 51321, 283974,
    178388, 247925, 263905, 239208, 226331, 265799, 191879, 279128, 16118, 273886, 164100, 45232]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43516, 47242, 188516, 23951, 70611, 68825, 35930, 78684, 24110, 53844, 42393, 35873, 76764,
    46506, 125761, 286, 70640, 43637, 64368, 160571, 24353, 18517, 78830, 85129, 53942, 70677,
    43648, 303, 100577, 64231, 43830, 154545, 203645, 18685, 32956, 160600, 47570, 215102, 47631,
    118296, 36068, 43139, 262524, 74375, 36163, 54122, 28074, 8639, 47086, 25080, 54664, 54684,
    113512, 32940, 41335, 70890, 78907, 19058, 85820, 76800, 41625, 88832, 161356, 31465, 274478,
    64177, 43845, 1131, 33287, 64896, 64959, 75086, 85829, 77127, 168946, 70727, 71645, 220046,
    64745, 65413, 88892, 43969, 36409, 210532, 8491, 108263, 188337, 71052, 2304, 36116, 64723,
    1265, 106196, 21203, 171443, 19840, 64844, 180375, 8659, 20306, 144402, 10680, 65199, 159915,
    145095, 27703, 8199, 176401, 74389, 142152, 71722, 134530, 85989, 94796, 136328, 36506, 37969,
    64994, 197585, 106605, 19925, 11888, 9472, 171514, 49854, 71993, 79397, 163789, 190568,
    141891, 184287, 36943, 10216, 36966, 20566, 92704, 96713, 11180, 176190, 66630, 50232, 96772,
    89957, 190786, 49550, 66731, 90012, 57008, 25354, 102473, 57336, 177468, 41833, 3852, 184478,
    1371, 48147, 19707, 48257, 119921, 83801, 85939, 98782, 180434, 45546, 161472, 87540, 111964,
    71956, 85861, 136770, 160920, 118503, 211961, 3085, 233772, 155511, 101188, 161529, 69770,
    109983, 222519, 101655, 84757, 50624, 10973, 12005, 49396, 87461, 84828, 248040, 86221, 99792,
    99820, 145339, 120647, 12897, 3294, 174960, 37683, 92979, 256072, 154811, 69873, 11259, 49592,
    162067, 212651, 96844, 37853, 11335, 2758, 250203, 3694, 37373, 106273, 96901, 101821, 194952,
    89665, 80547, 10509, 72732, 44725, 188395, 97001, 172772, 56470, 38035, 94177, 34740, 99873,
    26534, 20193, 44312, 131757, 177384, 162154, 235307, 235710, 93397, 171589, 241191, 260214,
    42720, 177778, 90990, 94522, 33119, 157723, 180766, 42000, 91188, 99507, 195117, 97801,
    288538, 265687, 262234, 191364, 137616, 214525, 239002, 254114, 279962, 25820, 231645, 255047,
    293197, 173053, 217273, 51321, 196464, 217323, 271604, 290405, 217385, 81772, 236231, 245875,
    39277, 175231, 171775, 232775, 158459, 39340, 173059, 208484, 239208, 29215, 226331, 278461,
    116772, 249526, 73316, 61791, 165354, 279128, 6449, 227810, 141389, 130993, 164100, 233096,
    124858, 264767, 73365, 45232, 25989, 153684, 82828, 261702, 209087, 105052, 167573, 246029,
    284897]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [70595, 68788, 23910, 123, 53824, 64053, 181399, 35894, 85580, 24019, 95975, 105918, 64175,
    95965, 53935, 70703, 204519, 7498, 47471, 226728, 75034, 204393, 165226, 85610, 183287, 87353,
    75002, 113470, 69173, 53986, 69203, 54876, 168518, 128795, 35963, 74033, 92800, 77147, 33937,
    85207, 48294, 121867, 36458, 120612, 66530, 50210, 171987, 50284, 154687, 99045, 140259,
    206811, 28744, 70630, 1025, 64451, 77003, 78979, 65059, 21236, 66310, 168378, 34475, 50612,
    134569, 125962, 65893, 99118, 114840, 57154, 2894, 270257, 86556, 12694, 157526, 204861,
    172995, 172804, 274295, 119500, 278804, 116021, 227477, 175963, 234307, 232585, 112683, 82726,
    42096, 192067]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [32767, 68788, 70595, 68775, 123, 64053, 23932, 7535, 105918, 85580, 163699, 154510, 92554,
    30302, 19302, 165226, 204519, 85559, 64175, 43692, 121867, 54095, 47471, 19737, 139906,
    113902, 133006, 35963, 53986, 92800, 26554, 799, 36458, 45807, 128689, 56157, 120612, 66530,
    86556, 85610, 77147, 69203, 204407, 1204, 31407, 8751, 96159, 711, 75337, 96751, 154687,
    206811, 182593, 114840, 2894, 270257, 126075, 224084, 164981, 232585, 82726, 42096, 258944,
    192067, 237964]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [76164, 7306, 68788, 68775, 23910, 24019, 33169, 7535, 205336, 30302, 166297, 163697, 53986,
    54605, 64260, 226728, 18650, 7498, 47498, 54302, 54876, 19638, 168518, 85559, 26554, 121867,
    799, 54728, 118372, 9692, 113470, 73738, 77147, 7811, 128045, 171865, 44022, 48544, 125962,
    195773, 92800, 204407, 69072, 125781, 36458, 204430, 10102, 56680, 214474, 89319, 145402,
    140259, 10326, 99118, 129044, 114840, 86556, 12694, 10592, 172804, 171893, 116021, 247925,
    268636, 162685, 265799, 191879, 164981, 16118, 273886, 45251, 82726, 42096]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [32767, 181198, 7306, 68775, 68788, 33169, 154510, 7535, 18650, 163699, 92554, 85580, 226728,
    47498, 43692, 54605, 219009, 19638, 54990, 85559, 53893, 53986, 799, 113470, 54302, 19737,
    128045, 128689, 54728, 113902, 133006, 195773, 27273, 85610, 77147, 204407, 96018, 26554,
    8751, 96159, 30378, 36458, 44022, 247985, 75337, 96751, 154687, 168397, 206811, 90042, 250187,
    184356, 13499, 99478, 265799, 164981, 16118, 273886, 82726, 42096]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7290, 23951, 68784, 27167, 43517, 7306, 42337, 135, 71492, 100475, 7498, 7510, 150225, 30347,
    53831, 64204, 142126, 18853, 30821, 27262, 18797, 43568, 27294, 24158, 27414, 64001, 7629,
    29686, 64231, 142308, 85601, 7637, 43648, 42805, 377, 83740, 18715, 68933, 27711, 27301, 8199,
    54302, 76268, 1410, 27337, 73738, 199809, 27849, 29769, 105959, 166297, 27644, 525, 18987,
    127502, 88310, 64260, 27360, 121867, 180507, 183794, 27461, 18896, 139992, 35550, 30794,
    30378, 120553, 27631, 30394, 222379, 135307, 27401, 183783, 33660, 70703, 111325, 32915,
    64364, 19408, 24582, 83786, 108263, 24233, 19559, 30532, 135080, 36223, 64803, 26387, 182984,
    219451, 8827, 8857, 109012, 64745, 1019, 36290, 28074, 151044, 106047, 106333, 36432, 165259,
    19587, 212328, 19151, 42826, 166310, 36431, 26406, 188258, 34142, 76291, 169537, 65508,
    128945, 56545, 1681, 20426, 120840, 27922, 132798, 79282, 66433, 45475, 118556, 20653, 159857,
    26671, 85961, 134765, 30886, 20383, 9428, 36514, 55550, 10749, 9486, 192801, 48977, 172686,
    127910, 194241, 55584, 69736, 79757, 163872, 24796, 164857, 108566, 55702, 10823, 127594,
    37644, 33016, 9818, 55815, 9847, 46952, 25061, 26601, 36858, 31220, 10630, 166364, 44345,
    140482, 114006, 36553, 28112, 114217, 10842, 28400, 20613, 55773, 235575, 113788, 10867,
    223154, 69838, 77365, 44476, 57937, 122649, 122268, 21685, 44621, 166393, 11418, 166441,
    75371, 37418, 25411, 25475, 44278, 98845, 190874, 89808, 240807, 25657, 32963, 2002, 134530,
    98894, 119374, 216555, 223499, 9692, 30912, 145160, 206798, 99820, 199566, 200738, 134569,
    12897, 12170, 2578, 11239, 133019, 12238, 57978, 56956, 89381, 114619, 212461, 120531, 57002,
    77629, 176920, 12377, 21811, 2738, 26877, 128161, 99859, 151102, 127268, 46670, 102477,
    120661, 120683, 28805, 71252, 28832, 31768, 11580, 195543, 70083, 140839, 211944, 166416,
    110174, 166049, 11608, 31798, 26963, 216796, 181121, 10547, 110900, 71109, 136734, 20210,
    101907, 177384, 31974, 12860, 114748, 20224, 20399, 21322, 75303, 49106, 161564, 9609, 10922,
    12064, 133256, 84044, 11130, 127253, 66556, 50676, 12976, 45562, 127604, 30632, 88482, 96424,
    28656, 90056, 165305, 161686, 25366, 282262, 37862, 3569, 136521, 3592, 114659, 43273, 11595,
    126720, 12646, 110917, 132713, 107038, 114732, 200909, 93205, 122582, 126709, 65289, 120019,
    37719, 31894, 21635, 13049, 58685, 122412, 11554, 28287, 281970, 67189, 260733, 166490,
    190933, 201124, 225674, 132834, 250246, 134637, 251005, 282470, 166554, 93308, 195920, 269015,
    58965, 191015, 233927, 115167, 272701, 283051, 166679, 38196, 44874, 231233, 290665, 13429,
    201255, 235736, 115331, 166716, 80939, 38266, 168941, 38330, 277254, 229543, 195085, 123033,
    162346, 13652, 90957, 42720, 137126, 166783, 41952, 164766, 177778, 166794, 119462, 223883,
    31015, 137250, 133045, 166816, 4925, 250436, 289246, 165955, 172980, 290171, 201665, 166924,
    289880, 137495, 285822, 141134, 81167, 269579, 14239, 130014, 115601, 166972, 284700, 25791,
    207805, 194810, 240382, 107950, 134295, 115749, 30712, 14732, 38860, 196411, 167045, 167082,
    173829, 283519, 260423, 119529, 60666, 178328, 273549, 175215, 222702, 213174, 236146, 123951,
    243564, 120191, 126177, 51615, 119793, 123973, 111492, 32217, 103608, 15167, 171950, 120224,
    39356, 61149, 29151, 137947, 255101, 167183, 15324, 224539, 251512, 81936, 138045, 84357,
    119225, 246164]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [256738, 119626, 124297, 112527, 167244, 23128, 255177, 168311, 249809, 52081, 155210, 237626,
    250623, 234443, 116789, 61733, 108815, 52297, 45151, 230350, 162838, 273470, 263937, 167290,
    179006, 167308, 260893, 263444, 124625, 31071, 219198, 32399, 252687, 162904, 167343, 6727,
    45220, 247150, 16383, 109425, 175782, 183111, 219224, 121665, 117166, 104718, 73328, 272546,
    269711, 236525, 40304, 167475, 110654, 82791, 218791, 251752, 32475, 167536, 32501, 167573,
    256875, 225735, 131341, 134320, 148161, 118965, 265963, 234675, 160311, 93503, 73427, 32517,
    153997, 167638, 182762, 125241, 76725, 174521, 245435, 91568, 221771, 266587, 29495, 199912,
    234910, 32581, 83168, 84530, 148577, 167754, 165878, 17332, 105280, 32640, 83396, 167829,
    108940, 245631, 32701, 107572, 73487, 182831, 192508, 197324, 174783, 197337, 76982, 252013,
    92187, 258573, 29567, 235069, 144840, 43493, 167914, 42325, 165913, 73518, 139610, 286112,
    248918, 159758, 187448]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [13, 63820, 35373, 70611, 210827, 203629, 30245, 63831, 31128, 68825, 123, 47268, 78784, 23910,
    105867, 139742, 120492, 134951, 127067, 33169, 68832, 24165, 30367, 397, 24131, 30313, 73551,
    18839, 64109, 18728, 24949, 54352, 94717, 149246, 111236, 113580, 27562, 93810, 54032, 427,
    281, 71674, 175876, 176210, 1291, 76833, 7772, 215723, 120417, 113678, 128016, 7737, 70677,
    8596, 70881, 77426, 47955, 20283, 175445, 151662, 74163, 181479, 71663, 160600, 19456, 54921,
    31206, 88740, 85820, 71904, 109884, 113705, 8021, 211335, 54872, 85139, 211873, 205390,
    231012, 24039, 24572, 48248, 64455, 77036, 64918, 24447, 168518, 168544, 220376, 87595, 25161,
    118435, 140630, 28856, 57456, 102628, 106530, 47975, 35579, 100997, 194781, 64840, 9024,
    131650, 89042, 135678, 3020, 211579, 26612, 10765, 119729, 24762, 223147, 1890, 198328,
    102064, 50168, 110024, 120970, 12218, 33312, 195636, 229809, 41779, 206834, 99188, 94964,
    126103, 76627, 34056, 68954, 8127, 100109, 29754, 9331, 211344, 113907, 9360, 254225, 94763,
    49822, 74053, 189524, 168382, 128851, 10176, 27980, 11962, 96264, 28495, 114378, 12197,
    164391, 155544, 12287, 250187, 215036, 164883, 46973, 114441, 169927, 99201, 57514, 166152,
    127948, 140930, 93226, 49745, 10596, 288693, 286963, 207351, 90888, 274703, 292497, 170497,
    283255, 72938, 123167, 244860, 228675, 283444, 173716, 67499, 84930, 155838, 164678, 226199,
    196315, 25792, 218609, 287566, 81496, 170750, 86758, 153040, 115904, 123808, 285381, 215327,
    198577, 61370, 25966, 147255, 208526, 15740, 225579, 147540, 73956, 68041, 178976, 234567,
    280080, 283994, 127692, 73345, 62180, 62354, 117270, 117321, 117359, 117423, 82966]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31139, 139714, 69545, 64016, 42363, 27221, 100462, 212318, 27326, 43611, 47011, 96065, 68853,
    109480, 29667, 100635, 109005, 176467, 118310, 70808, 161297, 28093, 55290, 56136, 45443,
    54629, 100726, 71788, 113939, 127214, 127509, 57759, 58425, 21101, 77411, 72803, 140910,
    35434, 1125, 100293, 34012, 20304, 114160, 76855, 28196, 95031, 77390, 200763, 209853, 57008,
    161719, 106920, 96861, 30500, 273639, 21937, 126075, 28922, 106508, 11832, 244884, 22715,
    119500, 119687, 146894, 267421, 60579, 281918, 78629, 224544, 120291, 73270, 116896, 16413,
    208986]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [24019, 35928, 7330, 139714, 64016, 100462, 134897, 183188, 42363, 18403, 69070, 212318, 35894,
    64038, 68853, 305, 231207, 176467, 187518, 209793, 169209, 24347, 28089, 113470, 161297,
    226728, 54788, 43611, 73569, 72092, 113939, 127509, 56136, 122527, 195773, 72803, 1125, 31173,
    131426, 64959, 100293, 20304, 19887, 55290, 11101, 72205, 58090, 273639, 126075, 84116, 21101,
    26534, 102601, 218569, 119687, 246830, 78629, 224544, 73270, 40046, 75941, 138927]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [107634, 53768, 7312, 30256, 42363, 63879, 18403, 100462, 212318, 134897, 7436, 69070, 183188,
    29667, 96065, 109005, 109480, 8640, 26199, 100635, 169395, 70808, 1320, 8239, 118310, 19288,
    161297, 176467, 92495, 28093, 121736, 47011, 118281, 1125, 176573, 113939, 79650, 218866,
    22051, 20182, 84116, 21101, 11724, 45443, 24117, 7754, 34012, 176541, 20304, 114160, 235443,
    106389, 9507, 2385, 9191, 28196, 200763, 161719, 106920, 30500, 195773, 140354, 140910,
    251253, 184870, 285778, 184980, 119500, 221098, 246830, 120291, 116896, 232352, 104677,
    239437, 34963, 138927]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [24019, 107634, 35928, 7330, 139876, 113314, 27221, 134897, 18403, 183188, 69070, 96065, 69659,
    7811, 8640, 35894, 78768, 169395, 26199, 8239, 163697, 161296, 92495, 28093, 43668, 7776,
    167939, 79650, 109522, 12419, 114469, 195773, 84116, 21101, 7754, 34012, 176541, 20304,
    114160, 113939, 9191, 177421, 77386, 25315, 3373, 49592, 21937, 140354, 26534, 282814, 285778,
    184980, 218569, 230868, 119500, 221098, 210773, 39621, 67943, 70326, 104677, 239437, 124998,
    138927]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32767, 13, 70611, 203629, 32793, 63820, 35928, 107634, 123, 63864, 24019, 68825, 78768, 26220,
    33169, 183188, 78752, 18517, 30367, 231207, 105867, 134897, 54605, 43761, 120488, 76833,
    54352, 18728, 1131, 85820, 94717, 54739, 226728, 168511, 74163, 833, 8640, 85593, 71649,
    54992, 64840, 113470, 76495, 100109, 43910, 33577, 54872, 79002, 167939, 168518, 29754, 54496,
    71722, 131650, 168531, 128851, 24535, 85207, 109884, 31173, 106530, 47975, 31500, 35579,
    28325, 55365, 3020, 168544, 76860, 21414, 9667, 173392, 10326, 3518, 58706, 195773, 180670,
    126103, 102628, 33566, 25080, 24412, 135421, 32989, 205349, 42520, 135678, 65158, 119729,
    101048, 109982, 88169, 69516, 11101, 110024, 66653, 102791, 96391, 232644, 42571, 77573,
    112978, 72205, 215036, 44636, 10377, 114441, 229809, 250203, 99167, 41789, 20962, 142222,
    140375, 84116, 71090, 166152, 233235, 37962, 76627, 10592, 235806, 293589, 220635, 90976,
    282824, 67499, 38638, 240331, 162536, 207716, 70326, 282856, 15740, 251540, 73956, 130929,
    73345, 110573, 45251, 82771, 124998, 16938, 138927, 168794]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [30245, 47268, 210827, 23910, 127067, 31128, 35873, 30313, 30405, 78784, 281, 68832, 100293,
    397, 27562, 100462, 212318, 45443, 43637, 18839, 68853, 71605, 215723, 120417, 113580, 54032,
    211377, 211873, 181479, 176210, 70881, 175445, 211335, 71788, 24762, 164301, 73569, 8596,
    71904, 113705, 8021, 131426, 20283, 113678, 24447, 21236, 169521, 9331, 109623, 127509, 56136,
    10176, 1890, 198328, 44408, 58090, 99188, 126075, 99201, 21149, 127948, 274703, 170497, 72930,
    123163, 220753, 276907, 186096]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [188516, 47234, 132555, 35873, 42393, 23910, 100293, 7811, 193377, 397, 71605, 163697, 69050,
    43637, 211873, 109522, 68853, 232900, 54032, 142347, 211374, 198978, 128533, 9901, 24762,
    53963, 78830, 65413, 68954, 71908, 88368, 36409, 19086, 64959, 211377, 54969, 21236, 109623,
    127509, 168378, 114196, 10176, 222475, 165177, 37792, 86435, 126042, 80547, 141970, 126075,
    127948, 283426, 137236, 220753, 276907, 169141, 22595, 230868, 249569, 16109, 227831, 82910,
    179300]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [35373, 47268, 265, 281, 127067, 31128, 23910, 64062, 113314, 180226, 26199, 7811, 87335, 8239,
    163697, 113580, 54032, 180286, 18839, 8596, 77426, 8963, 69659, 19321, 211873, 70881, 1291,
    131426, 71674, 92518, 79038, 109522, 24949, 8729, 113705, 8021, 211374, 8213, 32940, 211377,
    198978, 8491, 21236, 10166, 49592, 114812, 181479, 24139, 24572, 8127, 71908, 20283, 113678,
    100897, 18965, 175445, 211335, 24447, 128533, 64568, 190468, 142386, 10176, 195614, 1890,
    27980, 9191, 45999, 13007, 33316, 195636, 21937, 99188, 99201, 127948, 282814, 285778, 170497,
    77940, 84930, 230868, 225579, 249569, 32261, 169046, 16109, 117270, 117359]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [188516, 132555, 47268, 265, 42393, 127067, 113314, 64062, 180226, 7811, 43139, 133667, 43637,
    163697, 193377, 19321, 211563, 69050, 8596, 70881, 113678, 163782, 109522, 211374, 32940,
    175445, 8491, 227054, 21236, 125814, 49592, 25576, 127948, 180286, 78830, 24139, 232900, 8447,
    24572, 8127, 131426, 64959, 211377, 24447, 161488, 24735, 161754, 10162, 9189, 45999, 46008,
    248040, 13007, 152088, 76570, 21705, 77607, 114812, 74557, 21951, 126075, 242418, 282814,
    59388, 137236, 77940, 201653, 262869, 84930, 230868, 5201, 32261, 124613]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13, 63820, 35373, 53768, 7330, 107634, 24019, 63831, 31128, 63879, 87335, 47268, 18403, 113314,
    7484, 23910, 139876, 265, 26199, 105867, 18650, 7584, 118281, 76764, 180286, 74839, 18839,
    281, 96065, 134897, 69070, 181479, 134979, 131367, 54032, 8060, 214257, 113580, 24949, 18965,
    149246, 63970, 1291, 7811, 24139, 19321, 113705, 8963, 20287, 215723, 75086, 8640, 29754,
    8239, 64935, 161296, 7754, 19250, 24039, 109884, 47975, 100997, 30416, 54612, 596, 54921,
    28093, 24165, 88740, 70881, 113678, 31512, 77127, 211873, 168518, 114579, 210605, 161519,
    9584, 2385, 140630, 43668, 8596, 71908, 8213, 7776, 92518, 54872, 31465, 27513, 200296,
    176541, 8491, 135678, 113939, 79650, 109522, 195588, 235634, 223147, 101979, 102064, 121736,
    20182, 85195, 145569, 24572, 64455, 106530, 31500, 8342, 211335, 114160, 131650, 248002,
    184016, 10725, 25161, 9492, 119729, 24762, 10166, 195614, 27980, 9191, 69516, 77386, 25315,
    110024, 120970, 4004, 33312, 80145, 106920, 10377, 183053, 114469, 119423, 235565, 172772,
    140375, 84116, 127948, 140930, 102628, 8729, 100109, 8021, 24412, 92495, 175445, 229713,
    139933, 24447, 20304, 190468, 211344, 9360, 94763, 66363, 106389, 79739, 177421, 98926,
    145339, 11039, 33060, 189255, 87201, 12218, 3373, 156974, 12287, 49592, 11346, 114441, 2710,
    12419, 183419, 225992, 195773, 26900, 21937, 140354, 11705, 26534, 4297, 12838, 2974, 242418,
    10596, 273597, 283244, 119440, 115126, 4514, 146086, 261207, 290437, 227291, 207384, 285778,
    184980, 244860, 119472, 45021, 73882, 272726, 67499, 162536, 230868, 218609, 119500, 194119,
    14713, 39140, 15023, 210773, 111818, 158551, 282624, 39621, 76933, 29174, 67943, 225579,
    116677, 208535, 73956, 280017, 68041, 275313, 234567, 16109, 116972, 16297, 287817, 116996,
    232352, 104677, 216056, 280080, 268771, 62163, 117359, 246029, 117423]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [203629, 30245, 210827, 35928, 47249, 7312, 30256, 7436, 204498, 64918, 29667, 73551, 134951,
    77426, 397, 26363, 74163, 30313, 33169, 118297, 30367, 176573, 194781, 211579, 94964, 99201,
    21101, 140910, 90410, 101929, 106008, 35434, 70808, 47955, 189165, 128016, 113612, 34012,
    19456, 71787, 205390, 118367, 9056, 218866, 172664, 10176, 206887, 58093, 115641, 81496]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [32767, 23896, 203629, 35928, 30245, 30256, 36009, 18517, 64062, 183188, 176210, 77426, 68825,
    29667, 33169, 120488, 73551, 64918, 176573, 74163, 167939, 54352, 69659, 180670, 30367, 47955,
    43910, 94717, 230963, 128016, 9667, 206887, 30500, 25597, 99201, 126103, 93226, 283255,
    124998, 117270]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [23896, 35928, 47249, 30245, 7312, 30256, 7436, 36009, 204498, 68850, 30303, 106008, 29667, 400,
    134951, 18517, 77426, 118297, 18885, 26363, 64948, 30313, 45443, 18752, 189165, 230963, 71675,
    34012, 71787, 169752, 11103, 206887, 10540, 99201, 21101, 90410, 84706, 101929, 30367, 24117,
    128016, 42418, 113612, 176573, 235443, 9056, 211415, 36613, 45999, 125985, 58093, 142755,
    78552, 14684, 119519, 51867, 291178]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [32767, 23896, 35928, 69538, 47249, 30258, 7436, 64062, 7397, 204498, 106008, 36009, 68850,
    42379, 18517, 400, 135051, 100897, 258974, 176472, 29820, 71787, 167939, 33177, 19283, 64948,
    230963, 71675, 74163, 45999, 131426, 42418, 176573, 2067, 165236, 24735, 9379, 9056, 30838,
    44409, 3388, 58093, 84706, 38245, 52034, 15699, 178977, 6739]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32767, 23896, 107634, 32793, 31128, 7349, 47268, 35928, 69538, 24019, 87335, 26220, 113314,
    7484, 64062, 183188, 30258, 127067, 125761, 7452, 7535, 30367, 74839, 78724, 85544, 180226,
    193377, 41335, 33177, 18650, 265, 120488, 134897, 26199, 180286, 24139, 7993, 18839, 18517,
    105867, 36009, 7941, 43761, 8006, 131367, 7811, 230963, 163697, 258974, 76188, 8729, 932,
    69072, 113678, 168511, 88525, 1291, 48286, 8239, 19321, 31360, 29820, 64646, 226728, 74163,
    139794, 8640, 26508, 74946, 8596, 70881, 71649, 47997, 109884, 29754, 100897, 167939, 161394,
    33566, 31399, 71908, 54992, 19283, 32940, 31541, 184016, 161519, 79271, 108473, 182878, 27432,
    24572, 8127, 48344, 8963, 69659, 33577, 169478, 31512, 54834, 175445, 92518, 8491, 64568,
    70780, 72120, 21236, 135421, 109522, 9584, 9189, 45999, 167952, 107748, 177421, 66488, 88169,
    13007, 12287, 85820, 33937, 24447, 35621, 131650, 135678, 24735, 27980, 243214, 206011, 69387,
    206756, 112231, 42550, 120525, 98937, 44457, 2565, 93935, 152088, 120970, 49592, 21705, 77607,
    119423, 225992, 21937, 30058, 140375, 86109, 126103, 8447, 8021, 131426, 25080, 71722, 211377,
    98705, 112900, 9024, 190468, 9331, 142386, 211344, 42520, 163782, 44392, 42870, 128851,
    101048, 10166, 9667, 46008, 10260, 37110, 274634, 11962, 12005, 10991, 50100, 190494, 190638,
    77386, 44409, 190786, 102791, 12218, 12262, 101781, 80145, 10377, 74557, 21932, 195773,
    235565, 167975, 140354, 141970, 86532, 96626, 180670, 78519, 165571, 24917, 231602, 10592,
    28943, 216872, 283244, 115200, 195241, 269995, 170367, 38253, 282814, 220635, 146200, 283255,
    196169, 119472, 268890, 73882, 212964, 38638, 84930, 207716, 268136, 124420, 52034, 162685,
    251565, 32261, 130929, 247071, 16109, 189332, 126374, 198044, 124998, 29417, 33475, 171160,
    241928, 263635, 172446, 154160, 163105, 186932, 117704, 168179, 94072, 93557, 186987, 95711,
    266697, 45289, 53252, 17442, 292519, 167853, 18010, 262036, 118134, 163669, 118233, 93770]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [13, 35373, 203629, 63820, 68825, 23910, 113580, 400, 77426, 100109, 94717, 8060, 96065, 85593,
    47955, 27221, 73551, 24949, 54352, 64918, 8213, 43910, 215723, 54612, 114160, 2385, 127948,
    43668, 211335, 64840, 79002, 128533, 168518, 119729, 9145, 21414, 195588, 173392, 102064,
    110024, 42571, 195636, 250203, 99188, 93226, 59388, 73956, 249569, 117359]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13, 181198, 70611, 188516, 23932, 7397, 126672, 68825, 54493, 43139, 100109, 94717, 43791,
    113470, 188532, 150248, 1131, 219009, 79002, 76570, 43637, 79148, 106530, 64918, 43910, 64840,
    9379, 36949, 50232, 96772, 37731, 42571, 4135, 72592, 93976, 25576, 255832]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13, 35373, 63879, 18575, 47249, 53768, 201, 134979, 7397, 68850, 390, 400, 23910, 96065, 8060,
    113580, 43791, 78830, 42379, 113470, 100109, 8213, 139933, 118281, 7548, 24949, 150248, 7577,
    70715, 19081, 64948, 211563, 128533, 20304, 2067, 9881, 9894, 9379, 94763, 2373, 88594, 3388,
    123268, 15699, 73956, 6739, 117359, 243128]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [181198, 53768, 188516, 70611, 18352, 18379, 18546, 7462, 390, 400, 86, 23932, 63879, 18575,
    201, 88732, 7397, 64126, 188532, 1131, 8751, 47950, 43791, 226632, 43637, 70715, 54493, 36361,
    36409, 169115, 139933, 19472, 31621, 25576, 64535, 35492, 2067, 9881, 9894, 9383, 65175, 2373,
    10851, 37664, 37731, 173178, 72592, 93976, 250203, 195734, 260103, 98819, 25599, 123268,
    95675, 117740, 17411, 94243, 45349, 293175]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [32767, 70611, 32793, 18379, 214871, 23951, 188516, 107634, 42393, 41306, 74839, 33169, 26220,
    30347, 83698, 64126, 63930, 125761, 71522, 286, 83730, 30367, 69567, 43637, 43648, 78830,
    193377, 120488, 18517, 180286, 41335, 7629, 78724, 43139, 193629, 163697, 126672, 76188,
    27401, 36190, 33228, 176432, 41354, 211563, 36163, 258974, 43692, 54605, 7811, 30378, 32940,
    161296, 54990, 167939, 8640, 161326, 131387, 19587, 19638, 227054, 9009, 149175, 226728,
    64840, 79239, 161334, 26588, 100248, 8838, 31621, 109012, 113470, 53942, 28074, 168511, 71645,
    54302, 31500, 161356, 211377, 168518, 8659, 43845, 54992, 69072, 70727, 19548, 106530, 34065,
    33303, 76268, 71649, 33287, 8415, 27703, 211374, 54496, 42858, 1131, 43952, 204407, 33937,
    131426, 36409, 25080, 73738, 64745, 206397, 180427, 79148, 71908, 31173, 26352, 1320, 41395,
    71722, 41609, 24574, 19707, 161519, 141895, 215636, 44392, 109522, 101048, 173383, 76802,
    44022, 169525, 31641, 80285, 42458, 10630, 161488, 65508, 2306, 21356, 30610, 128833, 42870,
    1816, 168378, 161968, 161564, 176875, 28400, 94801, 161471, 21236, 45546, 36490, 25107, 85997,
    44367, 161472, 3020, 161754, 101188, 135474, 24788, 3264, 45999, 46008, 161404, 32997, 197463,
    106690, 37033, 199582, 161589, 56752, 223154, 246529, 111360, 110039, 92979, 33204, 28582,
    111382, 161638, 96351, 66667, 44483, 161676, 96391, 88486, 20730, 46628, 10326, 44585, 176920,
    72205, 100316, 37849, 267287, 4135, 57336, 28832, 140354, 58372, 126720, 161914, 140839,
    56470, 216796, 211224, 239821, 163828, 34312, 76342, 65697, 46065, 84741, 42550, 169977,
    44409, 11180, 50232, 44476, 154811, 190786, 106865, 33316, 66731, 76570, 192728, 28688, 73697,
    10319, 20759, 31673, 218381, 41705, 112978, 86392, 121006, 95238, 161743, 3592, 161840,
    109771, 162086, 58191, 211469, 132695, 44653, 157006, 37373, 166443, 99167, 21951, 102884,
    177464, 41536, 11551, 66013, 96611, 200882, 247719, 162112, 86514, 44278, 41802, 140375, 3852,
    184478, 26694, 37553, 93859, 20218, 24917, 37962, 4297, 27943, 31853, 101988, 161788, 21546,
    87461, 161801, 248040, 99820, 107890, 96282, 34537, 25311, 74493, 12897, 74504, 66630, 37683,
    96772, 31909, 2642, 102242, 235592, 168622, 72592, 161830, 28744, 86435, 41519, 4173, 33075,
    129044, 2789, 250203, 36771, 3694, 2833, 161861, 66894, 195773, 162106, 200973, 83897, 188395,
    26950, 141970, 66961, 41833, 180670, 42922, 144519, 155582, 120122, 29928, 26534, 28293,
    44314, 89808, 93226, 31808, 31587, 11818, 10592, 118487, 162154, 75459, 223744, 72842, 170274,
    195027, 13337, 195387, 162223, 235738, 71326, 157277, 13499, 290437, 146146, 282814, 72904,
    143003, 128250, 162346, 170472, 44954, 90908, 270115, 283409, 32026, 223883, 235950, 97492,
    273696, 123169, 137236, 32053, 94522, 218517, 47140, 13883, 123236, 78565, 77940, 201500,
    166890, 226100, 32069, 185049, 91121, 162441, 178014, 93430, 146411, 241220, 137435, 260345,
    165662, 180766, 42014, 81167, 272775, 81181, 162496, 22567, 22595, 25764, 123522, 38780,
    162538, 268136, 5191, 175142, 132407, 263905, 162550, 162588, 147375, 282856, 186130, 162634,
    280307, 272973, 162677, 246986, 280009, 213474, 248534, 162735, 265799, 191879, 178855, 73316,
    162767, 162783, 230350, 197907, 290527, 162838, 237697, 275313, 249591, 147741, 16118, 124625,
    273886, 164081, 141389, 39837, 164343, 6549, 165828, 164776, 282865, 252706, 217630, 43001]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [162921, 234634, 16611, 282888, 264767, 226523, 138638, 45251, 250005, 16811, 40282, 225005,
    33443, 269741, 40338, 209087, 159057, 32473, 167536, 16936, 229124, 243830, 40444, 253938,
    256875, 193942, 82910, 232523, 117382, 242987, 83059, 285603, 163046, 236599, 17129, 95675,
    163056, 167684, 163075, 98005, 234877, 172446, 256943, 156280, 84540, 266697, 45276, 45289,
    163189, 94243, 171832, 165901, 254638, 45349, 23492, 198408, 63260, 117812, 218856, 245604,
    259566, 282935, 282030, 163316, 163354, 163375, 99660, 163391, 125554, 163418, 45406, 163440,
    117982, 163487, 167863, 267115, 17899, 282964, 40822, 179969, 273576, 93737, 63512, 172509,
    23732, 198424, 98499, 144840]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7306, 47234, 68784, 42337, 24019, 68825, 132555, 131346, 71492, 35928, 35873, 78768, 85593,
    69050, 18853, 84608, 96074, 43828, 43077, 18715, 27294, 78752, 64231, 64260, 8097, 71605,
    183815, 24158, 54122, 27631, 79002, 18650, 118341, 36290, 83713, 27432, 176401, 54050, 64849,
    142308, 108263, 8857, 18797, 85601, 1058, 151730, 894, 25037, 8199, 19559, 525, 165259, 74163,
    98705, 68954, 24399, 270962, 70847, 232900, 48063, 84975, 30528, 24580, 64959, 35621, 20330,
    49912, 182878, 377, 19836, 24233, 47955, 83786, 223121, 2143, 20596, 45475, 69821, 125962,
    57978, 145402, 20817, 25366, 20962, 210845, 85207, 47975, 26601, 165397, 195555, 20306, 89068,
    76860, 190568, 9094, 119731, 49106, 36949, 164822, 149559, 174953, 66653, 102791, 169703,
    222475, 21685, 25354, 37792, 166393, 46973, 101821, 34703, 10437, 85013, 71090, 166152,
    132713, 4251, 163967, 134530, 145083, 229783, 114196, 9692, 173392, 10867, 28461, 92819,
    165510, 83864, 88601, 65289, 145160, 88169, 129181, 112100, 174960, 30874, 31894, 256072,
    92997, 173178, 96424, 21635, 140290, 100328, 72578, 243191, 112295, 212488, 172150, 10509,
    12575, 43273, 11580, 78519, 165571, 107038, 127948, 126103, 200909, 177384, 50571, 94198,
    115200, 166637, 261156, 164714, 267520, 168659, 229358, 220635, 13636, 13652, 99976, 133045,
    254939, 123274, 223919, 59574, 166924, 38620, 269579, 240331, 14231, 213019, 270715, 61478,
    168311, 61697, 128384, 32269, 130929, 6449, 227831, 32322, 42056, 32399, 252726, 144744,
    73365, 251752, 138927, 167594, 270496, 243050, 154160, 163105, 83153, 186951, 280168, 17332,
    83209, 17442, 83381, 239570, 161161, 264890, 293175, 164162, 274350, 100400, 235069, 187349]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [13, 27167, 63820, 23891, 43517, 23910, 142126, 150225, 63864, 100475, 27230, 7498, 7510, 43611,
    54352, 100301, 30821, 134980, 69173, 134897, 121867, 180507, 41260, 188258, 47498, 68933,
    1019, 43910, 128533, 76495, 24139, 36122, 78907, 88892, 94717, 54876, 54728, 54969, 30906,
    128851, 136798, 13007, 223553, 183844, 85820, 34142, 31220, 9901, 220468, 65158, 135499,
    235255, 37644, 45562, 102840, 42571, 77705, 80547, 126075, 211944, 28287, 233235, 99342,
    13614, 165955, 94535, 237626, 252413, 73956, 73345, 62281, 265924, 209058]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [13, 27167, 78680, 23891, 43516, 85542, 210520, 85782, 63864, 7535, 27326, 33509, 27230, 100301,
    139942, 118296, 7498, 188532, 180507, 144244, 121867, 799, 54728, 76495, 139815, 47498, 303,
    85129, 220046, 64723, 125781, 64420, 26291, 54969, 36386, 128533, 68775, 69173, 24012, 24139,
    78907, 88892, 106142, 19086, 128045, 54876, 8491, 43093, 71009, 135499, 65226, 145095, 128851,
    260708, 18677, 183844, 36458, 219009, 94796, 36506, 235255, 168531, 37640, 9189, 20566,
    214474, 120647, 86088, 57989, 168397, 119395, 180611, 66115, 89801, 95392, 242418, 93397,
    256509, 220798, 137616, 252413, 164981, 252457, 45742, 45232, 62281, 42096, 133097]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13, 181198, 27167, 43517, 64062, 135, 265, 142126, 30821, 100475, 7535, 150225, 134897, 33509,
    113314, 188532, 27364, 41229, 7498, 7510, 121867, 88310, 63864, 41260, 48344, 8596, 54872,
    47498, 24012, 24139, 8445, 1019, 85820, 219009, 8491, 163749, 9379, 128851, 84070, 13007,
    74391, 34142, 64918, 27849, 32832, 31220, 36506, 71009, 69364, 163782, 168531, 164608, 200929,
    37644, 9189, 127604, 102840, 42571, 77607, 282262, 93976, 119395, 3569, 180611, 33094, 225992,
    167975, 30058, 211944, 197486, 152130, 93397, 4749, 268890, 165955, 226178, 252413, 32373,
    45232]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [181198, 27167, 68775, 78680, 134927, 64062, 100475, 27230, 41229, 41260, 134897, 86, 113314,
    7535, 88732, 188532, 47498, 33509, 265, 85559, 27360, 27482, 78867, 83691, 24139, 74432,
    41267, 24012, 8596, 799, 36458, 43093, 8285, 43882, 932, 19086, 26291, 8491, 26508, 84070,
    87335, 303, 183844, 65413, 74391, 944, 194017, 47950, 64420, 247985, 9383, 109656, 28386,
    92688, 118556, 86088, 13007, 168397, 114619, 38012, 44605, 119395, 80547, 97032, 44752,
    197486, 64391, 8445, 88892, 25057, 8751, 27849, 219009, 1498, 32832, 184141, 36506, 71009,
    69364, 163782, 235255, 200929, 10176, 121997, 9189, 66418, 20566, 188609, 69387, 98787, 71191,
    214474, 156795, 92768, 90012, 4044, 77607, 166040, 89442, 93976, 44621, 180611, 195734, 2889,
    70069, 94953, 210041, 152130, 157567, 165955, 215394, 252413, 279156, 45232, 253378, 42096,
    245435, 117781, 279340, 32701, 93720, 23753]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [181198, 43516, 7306, 47234, 68788, 42341, 68825, 86, 68775, 78680, 35928, 46500, 85559, 78768,
    27230, 88732, 160571, 33509, 35873, 64368, 84608, 43077, 7535, 70677, 43828, 47498, 118296,
    78752, 110846, 18719, 71597, 71605, 183815, 64260, 85129, 100301, 188532, 18650, 8285, 64231,
    88787, 94625, 187534, 24012, 303, 54122, 799, 54728, 43093, 26508, 8857, 68853, 151730, 8491,
    108263, 64723, 19058, 176401, 68954, 106142, 76820, 45529, 74432, 43882, 18797, 96018, 125781,
    270962, 26291, 219009, 64849, 141847, 183844, 48063, 77147, 65413, 33562, 88892, 100111,
    42503, 19086, 36458, 128045, 28386, 86088, 50385, 20817, 25354, 8445, 8199, 8751, 119921,
    194017, 47955, 32915, 64959, 44035, 244734, 113902, 66259, 247985, 94796, 190568, 121997,
    36966, 9189, 69821, 2561, 102791, 57989, 168397, 90012, 90054, 212651, 37792, 38012, 119395,
    11335, 101821, 80547, 72734, 70069, 149335, 97032, 235618, 210845, 1439, 43936, 19840, 145591,
    32832, 98782, 184141, 20306, 36506, 46591, 164841, 184287, 36949, 10176, 20566, 206263,
    122230, 188609, 92688, 258231, 98787, 28461, 92819, 107853, 214474, 120647, 129181, 174953,
    3299, 65858, 174960, 176190, 44447, 34596, 89315, 156795, 86305, 169703, 222475, 92768, 49592,
    166393, 183053, 26860, 90161, 89605, 246359, 90220, 172150, 10509, 190328, 197486, 263742,
    90662, 215070, 243064, 80901, 168659, 173599, 272050, 288177, 72966, 254939, 170557, 22491,
    38620, 274756, 269026, 15585, 239208, 215394, 15899, 252413, 164981, 6449, 32326, 263132,
    42056, 130993, 279156, 73365, 45232, 62281, 42096, 100054, 221753, 91621, 148526, 83153,
    188489, 62991, 280168, 243968, 197265, 93720, 293175, 198149, 228488, 218269, 23753]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [24019, 23891, 85782, 132555, 53893, 85593, 27326, 139942, 83713, 24580, 154569, 78867, 36386,
    128533, 98705, 144244, 180375, 45475, 203645, 106196, 64896, 19559, 41625, 165259, 274478,
    135499, 37640, 182470, 182878, 125962, 145402, 20962, 220046, 33619, 74389, 113512, 35621,
    85939, 171478, 168531, 145095, 141958, 37090, 49550, 204638, 4044, 46973, 11580, 229358,
    13636, 165316, 226331, 128384, 279128, 130929, 164100, 62850, 154160, 105324, 235065]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [23891, 53793, 24935, 27273, 85782, 53893, 132555, 154510, 85580, 27326, 85593, 83713, 48257,
    24110, 24513, 154545, 154569, 54348, 36386, 128533, 33605, 42406, 253, 210532, 87335, 203645,
    92554, 1265, 1190, 26554, 113512, 128689, 85139, 274478, 189835, 37640, 87616, 102132, 90042,
    184356, 220046, 106196, 64896, 74389, 142152, 144244, 64489, 1498, 135499, 145095, 37007,
    141958, 69387, 65830, 3294, 98966, 49550, 66042, 146279, 165316, 104109, 226331, 279128,
    287774, 130929, 62850, 117684, 186997, 46445, 209550]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63, 24019, 132555, 64062, 100475, 88825, 18853, 253, 134897, 83713, 24582, 139942, 154569,
    98705, 8596, 932, 27482, 165259, 45475, 84070, 87335, 24399, 37644, 182878, 145402, 114619,
    20962, 20252, 19559, 944, 47950, 27849, 35621, 223121, 55105, 20330, 9383, 69364, 163782,
    55773, 274634, 95064, 125962, 4044, 90042, 120530, 20128, 89442, 46973, 2889, 89635, 11580,
    71090, 229358, 13636, 157567, 128384, 130929, 164100, 286082, 252726, 221560, 251752, 186891,
    32701, 235065]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [63, 154510, 390, 100475, 85593, 203645, 83664, 24513, 134897, 139942, 803, 24110, 88825,
    144244, 42406, 8596, 932, 24582, 27482, 154569, 36386, 98705, 253, 1190, 127195, 41625,
    100897, 274478, 274492, 33916, 37644, 87616, 45475, 182878, 102132, 114619, 20962, 184356,
    64062, 92554, 220046, 77160, 34058, 19559, 47950, 20330, 142386, 211250, 69364, 37007, 212412,
    169769, 205982, 80493, 4044, 90042, 120530, 20128, 42576, 2889, 89635, 69997, 11580, 13636,
    222235, 124360, 15775, 287774, 221560, 251752, 186891, 268973, 186987, 91699, 40618, 290198,
    209550]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [181198, 18352, 23896, 7306, 68788, 31128, 27167, 24019, 42337, 86, 23932, 35928, 265, 41267,
    83691, 181470, 7462, 100475, 64062, 88732, 390, 7397, 41322, 113314, 7535, 41229, 188532,
    150225, 30821, 41260, 134897, 18719, 33509, 87335, 24139, 30258, 24012, 64260, 190405, 164362,
    19321, 31360, 118341, 33566, 29820, 8857, 151730, 98661, 169478, 165259, 33956, 18853, 27364,
    26508, 98705, 24399, 100897, 35621, 9379, 377, 27432, 19559, 932, 48344, 111325, 8021, 47950,
    24582, 226950, 8491, 64849, 20357, 44085, 45475, 182878, 159857, 26796, 13007, 11239, 20962,
    8596, 8445, 41364, 184141, 20330, 142386, 36506, 163782, 79271, 101031, 10166, 2426, 37644,
    66418, 56212, 55773, 118556, 69387, 37664, 125962, 44457, 37731, 95105, 152088, 173178,
    102840, 145402, 49592, 21685, 114619, 20130, 25354, 13049, 38012, 58056, 180611, 33094,
    195734, 167975, 11580, 30058, 211944, 25576, 25599, 86109, 197486, 41597, 8127, 25061, 27849,
    24735, 76860, 69364, 49106, 9667, 9189, 20566, 206011, 9761, 10867, 274634, 45562, 256072,
    2561, 102144, 102791, 200641, 96424, 12262, 77607, 89442, 37792, 25366, 95262, 114812, 93976,
    119395, 44621, 46973, 11335, 243191, 90161, 101821, 225992, 43273, 71285, 247735, 94953,
    210041, 89738, 152130, 115200, 4406, 38330, 220635, 31013, 99968, 133045, 146301, 157567,
    4925, 73882, 270301, 226178, 38634, 269579, 32261, 130929, 32399, 45232, 253378, 245435,
    263635, 261818, 154160, 17328, 17442, 164560, 117746, 259742, 32701, 274270, 293175, 242658,
    18010]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [68825, 71492, 134942, 142126, 7484, 64231, 36009, 54050, 222379, 135080, 18797, 7498, 7510,
    1019, 64918, 54122, 27631, 47997, 74391, 8729, 48286, 45529, 247985, 128851, 66433, 37071,
    174953, 12976, 42571, 21705, 119423, 27262, 43828, 70881, 108263, 229783, 41680, 12170, 92997,
    101783, 282262, 72578, 21932, 235565, 133349, 13652, 268890, 68015, 108815, 124613, 148526,
    163105, 186987, 43487, 279340]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [68825, 47234, 78680, 46500, 84608, 64231, 85559, 43882, 27631, 785, 36458, 18797, 96018,
    187526, 43093, 274492, 8199, 54122, 8285, 247985, 92688, 168642, 92997, 72535, 20816, 44605,
    44752, 24233, 74391, 30532, 944, 194017, 45529, 108263, 1498, 9885, 229783, 188609, 174953,
    89398, 34701, 149335, 37512, 166637, 164714, 13652, 4859, 268890, 124613, 279156, 221560,
    148526, 163105, 83153, 279340, 244314, 93720, 228488]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [47268, 134942, 180226, 201, 27414, 64231, 33593, 18575, 7484, 29686, 54493, 36009, 7637, 36361,
    131367, 222379, 206459, 135080, 43791, 18797, 7510, 27631, 785, 139794, 226632, 7498, 47997,
    74391, 48286, 175445, 36458, 19472, 35492, 74946, 184016, 243214, 188596, 66433, 174953,
    12976, 21705, 44605, 86532, 27262, 70881, 24233, 8729, 36476, 8963, 113535, 169115, 106160,
    247985, 135678, 120504, 41680, 10260, 12170, 12218, 3388, 101783, 21932, 119423, 260103,
    235565, 37512, 195241, 13850, 4859, 123268, 144196, 6484, 148526, 163105, 186987, 43487]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [134942, 46500, 26189, 85559, 88825, 18575, 36009, 7484, 7637, 36361, 131367, 222379, 43791,
    43882, 18793, 204535, 785, 36458, 43093, 34233, 944, 54122, 74946, 247985, 36598, 229783,
    37071, 92997, 21705, 72535, 44605, 44662, 27262, 43828, 96018, 74391, 8729, 30532, 48286,
    36476, 194017, 45529, 106160, 72120, 1498, 120504, 106722, 220290, 122094, 152315, 168642,
    3388, 89398, 20816, 25401, 21932, 119423, 33715, 37512, 273170, 4742, 123147, 13850, 4859,
    123268, 144196, 194593, 6484, 279156, 242958, 236573, 188491, 186987, 43487, 279340, 148818]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [181198, 43516, 68788, 63, 31128, 24019, 42341, 68775, 86, 78680, 26189, 35928, 46500, 35952,
    64062, 88732, 85559, 390, 100475, 43584, 43551, 33509, 188532, 265, 7362, 30258, 7535, 47498,
    118296, 43828, 253, 154510, 18719, 18853, 78752, 71597, 87335, 24012, 183815, 215724, 88825,
    163715, 303, 151730, 29820, 120553, 144244, 274492, 8285, 43882, 134897, 54122, 785, 8491,
    43093, 26508, 98705, 8596, 33566, 96018, 944, 270962, 64849, 19559, 26291, 108263, 8199,
    88892, 932, 194017, 24582, 100897, 125781, 45529, 36458, 19840, 1498, 34233, 182878, 26796,
    37664, 96789, 49592, 20816, 44605, 87357, 74391, 8751, 47950, 43936, 27849, 219009, 44035,
    184141, 113902, 20330, 247985, 142386, 69364, 21416, 10176, 121997, 37644, 9189, 188609,
    45475, 106722, 55773, 37071, 220290, 10303, 168642, 2561, 89398, 114619, 25354, 38012, 58056,
    119395, 33094, 44662, 72734, 11580, 97032, 86109, 44752, 210845, 36116, 20252, 8445, 100111,
    55105, 9885, 165236, 9383, 36506, 76860, 122018, 9427, 211250, 163782, 164841, 229783, 56107,
    20566, 106711, 206011, 135934, 205402, 163843, 214474, 120945, 11186, 95105, 11239, 12262,
    4114, 20128, 37806, 3519, 11335, 180611, 25401, 183053, 26860, 90161, 195734, 101821, 2889,
    34701, 89635, 163936, 172150, 20962, 10509, 149335, 25576, 37512, 89738, 197486, 94963, 80901,
    38330, 272050, 13636, 256509, 31013, 4859, 4924, 144196, 222235, 22495, 288864, 237608,
    215394, 274895, 6449, 6484, 42056, 130993, 164106, 16318, 279156, 45232, 221560, 40240, 91621,
    188491, 280168, 17328, 91699, 91753, 290198, 218093, 279340, 32703, 93720, 274270, 293175,
    148818, 164166, 228488, 171338, 218269, 23753]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [18352, 68825, 160571, 47234, 7306, 42406, 7397, 84608, 41229, 64231, 187526, 24139, 85129,
    110846, 78768, 27432, 176401, 88787, 71605, 18797, 76820, 27364, 169478, 165259, 172766,
    145402, 44623, 65413, 25057, 24399, 64959, 64260, 35621, 83801, 92688, 9761, 174953, 44457,
    86088, 156795, 169703, 92768, 21685, 89442, 46973, 70069, 263742, 243064, 242767, 99968,
    157567, 73882, 226178, 276629, 130929, 73365, 148526, 98112, 17442]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [68825, 7306, 160571, 64368, 88713, 47234, 27230, 26229, 187534, 83664, 42406, 84608, 24513,
    85129, 35942, 154569, 78768, 176401, 88787, 803, 70847, 33916, 163729, 141847, 24110, 94625,
    74432, 85939, 49880, 87616, 86080, 42560, 21703, 184356, 18797, 92558, 64231, 183844, 1190,
    65413, 1280, 181099, 76820, 32915, 42503, 131367, 98782, 10218, 37007, 92688, 174953, 169703,
    92768, 80547, 70069, 21094, 263742, 15899, 252413, 287774, 73365, 221753, 53140, 186987]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [18352, 23896, 7306, 41260, 23932, 7637, 35942, 24139, 7484, 26229, 19321, 42406, 41229, 118341,
    18793, 27432, 169478, 7397, 18575, 36361, 27364, 131367, 165259, 87435, 92688, 159857, 172766,
    44457, 13007, 3388, 145402, 42560, 72535, 204535, 8127, 25057, 24399, 48344, 35621, 75101,
    20357, 36598, 49106, 44085, 20613, 9761, 122094, 28214, 200641, 21685, 21703, 89442, 44621,
    225992, 167975, 152130, 263742, 242767, 4742, 123147, 73882, 226178, 121308, 180934, 236573,
    245435, 186987, 98112, 17442]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [18352, 160571, 23896, 88713, 64368, 47234, 23932, 7637, 35942, 26229, 24139, 187526, 85129,
    88787, 24315, 19321, 92441, 41229, 154569, 7397, 18575, 181099, 54434, 92558, 48027, 36361,
    27364, 131367, 94625, 169478, 163729, 172766, 3388, 42560, 21703, 184356, 42406, 18797, 65413,
    1280, 76820, 25057, 24399, 75101, 9138, 71070, 145118, 37007, 92688, 20613, 9761, 122094,
    174953, 44457, 21685, 44623, 119423, 70069, 263742, 242767, 226178, 276629, 180934, 236573,
    186987, 98112]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo5.R11.PosZ
