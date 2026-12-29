/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R11Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R11.PosX
/-- Packed bitset 0 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask0 : Nat := sunMask% [
  "ffffffccfc9d09740600640489afddffffff482f0402f5440f6684g12/1124046226260c2704ffffffc0af",
  "8420f4f6622f268aa4fc466444ffffff98fcbb403f2282f420aaafb9ffffff002620902760f06628g12/11",
  "2420ffffff042f6f466464c82cafa074206226220afc2846f464ffffff8cfd9955b517ffffff8caff9ffff",
  "ff042450042450ccee98g12/152610g12/467554c42c90affcfa777f338facf8466454ffffff89fe9901af",
  "1201af008fff99ffffff01e6004de66445e6f4g12/11a6016ba62205af21f7e644f1bf802ff604fba6f28b",
  "a648cfeeccffffffa8fc9f202403202403a8bf99g12/333d71aaee89g12/316401623723fcafcffffffff8",
  "ac8fffffff6226232aa40977f755ffffff89fcf981b402a1a4028faff9ffffffc1a480b1a44091f715g12/",
  "93a400f3b733f7af22c7e444f1af80e5f400e3a6a2afa4f8c7e444fffffff8ff99b26e26106e0098ef99ff",
  "ffff10fc0010fc41326e2g13/116c107f6e22f46f20d66c44d86c8230fc14faeeaa1ffd08df6c4fffffffa",
  "ffebb2f26a22f27bag12/2f2faf2f26e22f66f2g12/3f26a2eff6a22f3fa27f66e7ef2fa22f76a6ff26a22",
  "fa6aaef66e6fffffff8fc9f1d2c021a2c0898af9fffffff1c2c40182d40197f31g12/592c007a2e223e2f0",
  "05f7d55fc2c8f7ffc447a2e221ffc085e6c4cg13/4644ef4f4fcfcefddfffffff474cdf4644cf4664g14/5",
  "644cf7667ef4676cfe6f4cf46cccf4f54cfe666efef44cff644cffffffc8fc9d99f51380240888bfdfffff",
  "ffa0248280f462b266fag12/b33fb3ffffff84270fffffffc46cc4f07400e226a28fa4f8g12/88fc99f8ed",
  "8a10240099bf99ffffff00f4400f2460626622g12/112400ffffff242700466445c42d92f6fc446226f78e",
  "a418466444ffffff88fdfb082f460c24488aafb9ffffff082480993f514d66cg13/5df55dffffff0f2700f",
  "ffffff82c8f2874f0ffffff2aa62a4e644cg12/6466665577f5cfeffdffffff466e44c46644g18/5f664de",
  "eeeef646f454f6f44ffffffe47644ffffff6eff6eeefeeeffffff99fd99f02406002f0288af99ffffff012",
  "4008fbec8466644g12/1124006226326faf22ffffffe82c812474006226222ab44946647fffffffa8fc99c",
  "06c0a806e80g12/446c45117d53f06e00g12/336e266aee2215ff11dffdfdf86e8020fc0f637e224eec4e5",
  "77d5dfffffffafebf2a662262e622g12/33773f266666g19/366b2f2f6222e6722eeeefee6ffe626f632ee",
  "efeeg24/11b75322a6328caf99ffffff08e6080aa6c00fe600g12/55e664fbbfbf04aff0c6ee44e2aee231",
  "ff1173b7b38fe60856e744g12/0ff606006404g12/5465c620f454046684g12/11249462262604f7844664",
  "4cf17d95ffffff6227268ba61c466645ffffffeffeff6f667fefeeefefefffffffff6f6e66ffffff6f6666",
  "g14/66666fe6677f77776f66e6ef6eef6f76ee7ff77f6fee6e7f777g13/042f2323366ag12/002620f06f6",
  "0206628g12/1124296226a2ffffff466464d86ca1207f286266321fb739467464ffffffdefdffd4645e546",
  "4d4g12/5f6f54546454766676g12/556f5ff666f654f7545f6475d46ed4747454f666767fff7fdeecfcfff",
  "ffffefefffffffff6e666feeg10/eeefef666f7f66666g14/6666f6666ef667eef66e76f6eee6f77777f77",
  "7f7fee6fef77ff7g132/232623f3f623ebbfffffffff23262b2b26e3676667g12/33f6f3f326372727236f",
  "666ff7fff7237f23ebaeaf2be62b6f6667g126/8cfcbd446456ffffff88bf9dffffff0826941135559f661",
  "4g12/132496622636ffffff47e455c46cd424f41473f7372fa41c466454ffffff88fdb9113533806429a8a",
  "fbdg12/222663f96621g12/512469722e33242f21466465f42ca1ffffff6226232aa62b577f75ffffffb9f",
  "cdbffffff11f51f89affbffffff012482892443016702g12/3f26a26326228daf8afffffff12c832174066",
  "326220ba42b47f446ffffff98fcdf9824521024489dafdbffffff113ff1ffffff107640g13/5644cffffff",
  "142760566444d02cd4b8fcc8722f621fa458566444"]

/-- Packed bitset 1 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask1 : Nat := sunMask% [
  "ffffff88fc9d00240600240488af9dffffff002f0400f4440f6604g12/112404622626042704ffffffc02f",
  "8420f4f4622f260aa4fc466444ffffff88fcb9002f2200f42088afb9ffffff002420002460f06620g12/11",
  "2420ffffff042f2f466464c02caf2074206226220af42846f464ffffff8cfc99153513ffffff8caf99ffff",
  "ff0424100424508cee98g12/152410g12/466454c42c90acfcf8773f338fac98466454ffffff89fe9901af",
  "0201af008fff99ffffff01a60045e64445e6f4g12/11a60063a62205af01f7e644f1ae802ff600f3a6f20b",
  "a608cfeeccffffffa8fc99202403202401a8af99g12/313551a8ee89g12/312401622623acaf8ffffffff8",
  "ac89ffffff6226232aa40977f555ffffff89fcf981a40281a4008faff9ffffff81a40081a44091f711g12/",
  "91a400f3b733f7af22c7e444f1af80a1f400e3a6228fa4f8c7e444fffffff8ff99326e22106c0098ef99ff",
  "ffff10fc0010fc40326e2g13/116c007f6e22f46f00566c44d06c8030fc00faeeaa1fec085f6c4fffffffa",
  "ffebb2f26a22f26a2g12/2f2faf2f26e22f66f2g12/3f26a26ff6a22f2fa26f66e7ef2fa22f76a2ff26a22",
  "fa6aa6f66e6fffffff8fc9f182c02182c0098af9fffffff182c00182c40197f11g12/192c007a2e221c2f0",
  "05f7d55f82c8f7ffc447a2e221ffc085e6c44g13/4644ef4f4fcfcefddfffffff4644cf4644cf4664g14/5",
  "644cf6666ef4674cf66f4cf46cccf4f44cf6666efef44cff644cffffff88fc9991f51380240088af9fffff",
  "ff80240080f440a266f2g12/b33f33ffffff84270fffffffc46cc4f07400e226228fa4f8g12/88fc99f8ac",
  "8a00240099bf99ffffff00f4000f2440226622g12/112400ffffff042700466445c02c80f4f4446226f30a",
  "a408466444ffffff88fcf9082f0208240088af99ffffff082400193f514c664g13/5df555ffffff0f2700f",
  "ffffff82c8f2874f0ffffff2aa62a4e6444g12/4466465577f5cfeffdffffff446644446644g18/556644e",
  "eeeee446f454f6f44ffffff647644ffffff6eef6eeeeeeeffffff99fd99f02402002f0088af99ffffff002",
  "4008facc8446644g12/1124006226222f2f22ffffffc02c812074006226220aa40946644fffffff88fc990",
  "06c02006c00g12/446c44117d51f06e00g12/336e22626e2215ff11dffdfdf06c80207c0f626e224eec4c5",
  "77d55fffffffafebf226622226622g12/33773f226662g18/336622f2f622266722eeeeeee6fee622f622e",
  "eeeeeg24/11b71322a62288af99ffffff00a60000a6400fe600g12/55e644fbbfbf04a7f046e644e2aea23",
  "1ff1173b7330fa60846e644g12/0ff406002404g12/44644400f444006604g12/11240462262604f704466",
  "444f13d95ffffff6226260aa40c466445ffffffeffeff6f666fefeeefefefffffffff6f6666ffffff6f666",
  "6g12/7f66666f66677f77776f6666ef6eef6f76667ff77f6fe66e7f777g13/002f22222622g12/002420f0",
  "2f60006620g12/112420622622ffffff466464c02ca1207f206226221fb539466464ffffffdcfcfd546456",
  "546454g12/5f6f54546454766676g12/556f5f76667654f7545f6455d46cd4747454f666767fff7fdeecdc",
  "fffffffefefffffffff66666feeg10/eeefef666f6f66666g13/76666f66666f66766f66666f66ee6f7777",
  "7f777f7fee6fef77ff7g132/232623f3f623abafbfffffff232623232663676667g12/33f6f3f326232727",
  "23676667f7fff7237f23ebaeab2ba62b6f6667g126/88fc9d446456ffffff88af9dffffff0024141135550",
  "f6614g12/112414622636ffffff466455c46cd420741473f7370fa41c466454ffffff88fcb911353300242",
  "188afb9g12/222663f06621g12/112421622623042721466465f02ca1ffffff6226232aa62b577f75fffff",
  "f89fc9bffffff11f51f89af9bffffff012402012442016602g12/3f26226326228daf8afffffff12c83217",
  "4026326220ba40b47f446ffffff98fcd910244210244098afd9ffffff113ff1ffffff106640g13/56444ff",
  "ffff142740566444d02cc0b8fcc8722f621fa448566444"]

/-- Packed bitset 2 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask2 : Nat := sunMask% [
  "g10/bdg36/bg31/77g13/dffffffff3fffffbfffff77fdg28/bdg19/dg43/dffff77ffff77bfffffbffff5",
  "g132/9g37/dg17/bfbfbffff7g11/7dg10/7ffffb7ffdfbg135/bffffbg37/bg16/9fafd9fffffbffffffe",
  "ffedffffffffdffffffaeffefafffffedfdg29/9g19/bg17/dfdfdff7ffbff7fffff7ffffbfdg22/7dffff",
  "ffffbg70/bafbg23/bfbg38/dffdg19/dg18/9fc9bfeeffbbfffffffffdffefcg10/bebfffffffffecg27/",
  "dg62/dffffffffcfdg17/dfdg126/dfffdg14/dfffdg18/ebg17/9afd9fffffffe3fffef7fffeeg12/3fff",
  "dg201/dfffffffff7fffff7fdg28/effffffffbfffbg14/bfffbg18/deg16/9ffc9bfef7g15/bffffeff5f",
  "fffffffeefffffff5ffffffffbffd9g55/bbeebfeaffffbg12/afeffecfdffff7fbg84/bfff7fbg21/7fff",
  "feg40/dbff9g36/ddeefdffffffaebfffceg11/dg10/cfeffffff7fdg48/8cg16/dbac9fff6fffaeffffce",
  "fedffbg10/efafbfefafbffefeg170/a8g16/dbacf9eaeffbfffffffff6fffefcfdecffffefefffdffffff",
  "efcfdffffffdg67/7fffffffffdf7fffdg13/7g12/dg267/bg47/bf7g11/7g16/bffffbfffffff7g128/bf",
  "ffbg14/dffdg37/9faddfeaefffffffffcffffffefcfffffdffffffbfefaffffefcffffffffbffffbg13/d",
  "fffdg37/9bcfbfaffffffbfffcefefffefcffffffffefafffefaffffffffdg240/"]

/-- Packed bitset 3 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask3 : Nat := sunMask% [
  "g10/bg93/bg44/dg87/dg170/dg17/bfbg19/dg10/7ffffb7g145/bg37/bg18/affbfffffbg10/dg27/eff",
  "dg49/bg17/dfdfffffffbff7g35/7dg79/bafbg23/bfbg41/dg19/dg20/cdffffffbg10/dg16/ebg101/df",
  "fffffffcfdg17/dfdg145/dfffdg18/ebg18/affdfffffffebfffeg225/dg17/dg37/bfffbg37/deg19/cb",
  "ffeg22/effdg29/d9g56/befbffag23/cfdffffffbg84/bfffffbg68/bff9g36/dffefdffffffafbfffcg3",
  "4/dg48/ccg18/efffff6fffeeffffceffdg13/efeg183/aag19/effeafffbfffffffff6ffffffffeeg17/e",
  "feffffffffdg77/dg19/7g280/bg47/bg43/7g128/bg59/9fffffeg11/eg14/dg15/efcg27/dg41/9fffff",
  "effffffbffffeg16/efag255/"]

/-- Packed bitset 4 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask4 : Nat := sunMask% [
  "g10/bg70/7g34/77fdg29/dg68/7fffff77bg208/7g23/7ffffb7g145/bg92/ag11/effdg80/7fffff7g29",
  "/7dg80/afbg23/bfbg41/dg76/ebg10/cg99/cfdg17/dfdg145/dfffdg18/ebg29/e3fffef7g233/7g36/e",
  "ffffffffbfffbg37/deg23/ef7g20/eff5g26/bfff9g61/eag22/ecfdffffffbg112/7ffffeg40/dfff9g4",
  "8/aebfffceg33/dg48/ccg24/6fffeeg22/efeg183/aag37/6ffffffffeeg17/efeffffffffdg77/dg19/7",
  "g280/bg47/bg43/7g128/bg18/dg46/eag10/eg30/efcffffffffbg18/dg47/eg10/ceg16/efag255/"]

/-- Packed bitset 5 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask5 : Nat := sunMask% [
  "g10/bg93/3g11/77g30/bdg63/dg12/bg10/dg132/9g88/7ffffb7g145/bg65/bg41/dg49/bg30/7g10/bg",
  "24/7dg79/bafbg64/dffdg44/efffbg13/efeg10/bebg110/cfdg17/dfdg145/dfffdg18/ebg29/e3fffff",
  "ffffeeg228/7g36/effffffffbfffbg14/bfffbg19/eg23/eg17/bffffeffdg26/bfffbg61/eag17/afeff",
  "eeffffffffbg159/bff9g48/afbg36/7fdg48/eeg24/6fffeeg22/efeg12/eg170/aag22/eafffbg13/efe",
  "ffeeg17/efeffffffffdg83/dg13/7g12/dg267/bg47/bg43/7g128/bg65/eag19/dfffffdg15/efcg27/d",
  "g47/eg17/eg10/efag255/"]

/-- Packed bitset 6 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask6 : Nat := sunMask% [
  "g10/bdg92/bfffffbffffffffdg29/dg74/77g11/5g170/dg50/7ffffb7ffdg137/bffffbg72/efffdg19/",
  "efefffffedfdg29/9g50/7g35/7dg80/afbg23/bfbg41/dg59/dg17/bg101/dffffffffcfdg146/dfffdg1",
  "4/dfffdg18/eg30/ebfffeg23/dg257/bfffbg37/deg46/eff5ffffffffeeg19/d9g86/cfdffff7fbg112/",
  "7ffffeg40/dfffdg48/eeffffceg22/cfeffffffffdg48/ccg28/eeffffceffdg13/efefffefeg177/eeg3",
  "7/6ffffffffeeffffffeg10/efeffffffffdg77/dg19/7g280/bg78/bffffbfffffff7g128/bg77/eg23/e",
  "ffffffefcg27/dg54/bfffceg16/efafffffbg249/"]

/-- Packed bitset 7 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask7 : Nat := sunMask% [
  "ffffffefffbdffffff2fffecag15/acffffff6fffeeg18/6fffaeg12/effffc6g16/dg13/cg14/acfeffbd",
  "fffffff4ffaefffffff6ffeeg25/6fffff6ffecffffbg14/effag13/8fff9g13/deg10/c4ffdcffffffccf",
  "fdag16/dag12/47fffccdffd9eg11/affffag12/9g15/889fffb9ffffffbfff88ffffffeffffeg16/ef7ff",
  "fbf2fffbbffffefffff9f6fffcdfffffb8fffc8cffffcffffffebg10/2affabf8fff9g18/aaffcbg16/cb7",
  "2ffaffeg11/cffcg13/baff9bg12/8dfffdffffffefffeg13/c9ffacg28/ceffffbfffffffcfffecf9ff88",
  "edffcdffffffaffff8cfffccfffffff9ff9dfffffffdff88f9g14/88fffffffeffeg18/efffffef6ffbaf7",
  "fffdf8ff8af4ffddfaffaffffff9ffffdg41/afffffff7g27/ae3fffbb7g10/b7fffefffffaabfffbbffff",
  "eg19/9affacb8ffbffffffffefffeg28/eafaffaebeffbafffffdfcff8ffffffffaffaa9fff88g29/cg25/",
  "7g23/7fffff7fffeffffecfdffddf5ffddfffffeffffdfffffccg126/eaffbfffffff7bffbg13/e2ffeaff",
  "ffff63ffeag16/eafffffff6ffbaffffffeeffbaf6ffeff6ffffffffbbg150/cg11/dffffcg28/dfefffff",
  "6g17/efffdg12/eeffffeg18/4effcecefffdffffffd7fffdffffff56ffceg16/ceffffff6ffffeg10/dd6",
  "fffcdffffffeeffcd6g11/b9ff9dffffff99ff9g13/d5ffddfffffff9ffdg19/7bffff37ffbffffffffdff",
  "df75ffdf73ffbfdfffdf57ffddfffffffag11/bffag48/bfffffffefffbfeffffffffeff6fffffeffeg31/",
  "3bffbb9dffb9ffffff99fff9ffffff9ffffbg24/37fffbd7fffffbfffb75fffd73ffbbbffffb57fffdg36/",
  "d4ffcfffffff44ffcg17/dfefffef66g11/dffdfffffff66ffefcfffdf56ffcg19/efffefeg15/eeffffff",
  "6ffffeg16/eeefffef7fffffefffefefffef7fffefffffffefffee7g23/2bfffag24/22fffag17/bg13/ef",
  "ffefafffb66ffff63fffabffffb66fffeffffffdeg10/5dffdg50/effff7eg10/dcffdffffffff6g10/deg",
  "11/eg14/eeg13/efffefffffff6ffeg17/eefefffef7fffefefffefeffeef7fffff7fffffefffeg150/ebg",
  "10/b3fffbg42/eg11/e7ffffebffffabfffb6g131/bg17/cffffdffffff8fff9eg10/deg17/eefffbeffff",
  "ffeffffdcffffcefffffffffbfafffbecfffdefffffffaffbffffffff8ffe9fdg26/ebg16/effeffbffeff",
  "fffeffedfcffedfffffffaffebfaffaffffffdg240/"]

/-- Packed bitset 8 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask8 : Nat := sunMask% [
  "g10/bdg64/eeg18/eg51/bdg49/effffffffeeg156/dg21/bg217/9g63/ceg12/efffeefffffffdg16/eff",
  "ffcg11/dg13/bg170/eebg21/eg44/9g44/eafeffeebg24/effag96/effffeefffffffdg190/eg21/eefff",
  "ffffefffeg19/eg206/dg48/eg49/eg20/eeg24/efffeg13/eg11/bfff9dg61/bg23/dffffffffbg12/dg7",
  "1/bg34/eg38/dffb9g48/bfffffdg21/bg12/dg48/ccg20/dfffffeg25/efffeffffffffeg172/aag21/bg",
  "17/eg12/eg12/efffeffffffdg378/bg220/bg65/eg11/eg21/bg38/dg47/eg11/eg33/dg240/"]

/-- Packed bitset 9 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask9 : Nat := sunMask% [
  "g10/bg15/ag20/cffeefcg18/efeeeeeffffcffffffeffffceffdfeefffafffffffffecfcg10/bg14/affb",
  "dg13/9bffdf8eefcg25/cafffffeeeefffdfffcfdeefbffbg139/bfff9g17/bg15/efefefeeg20/efeeeff",
  "fffffffefefffffffefffffffag12/edg127/9ffff9g17/9g16/cag29/bffffffeffeeefffffcedfffeebf",
  "fag10/ecdg25/bg17/9fffbbbg29/dfffbfffffffbfdfbfffffffbg13/dffffffffbg37/bfeabffefag21/",
  "eeabfbfbbg11/affffeeg43/8bfdg44/affeabfffbafffffffefcfffffffffabeag10/ccg26/eeg16/cefc",
  "cffeg28/ceffcg13/cfdfefeeg11/edccg145/9bff9g14/aff8ebeffag24/ecaff8ffffffeefffaffffffe",
  "aag21/bg18/eeg16/bbfffefeeg26/afafbg13/eeg17/eefeg27/effdg14/efddg34/ddffeffeg11/eg15/",
  "efeffffffbfffbbg13/bbff9g14/bfc8eeeffdg19/eeefeg13/afdfffffdfffbbfbfffffffffedffffffff",
  "bfffbbg31/bfffbfafefag18/eaffeag13/afefbeefffffbffbg57/efeg37/eeeeffffffffeefffffeefeg",
  "38/dbfb9g17/8g30/8efff8eeeffeeefefeg10/bg12/dg43/bffffaeeeg21/aeeeg14/bg10/eaafeg10/ee",
  "g164/efffbaafefag18/eafefafffffffffefefefeffeefffeeafefffffffffefefeffffffdg83/dffffff",
  "ffdg17/dfdg49/eeefeg19/efffeffeffffeeefefefefeg169/bg21/bg25/bg29/bg142/bg18/dffdg22/e",
  "g20/eag10/efefffcefcffeefffffbffbffffffffeecdfffffffbffffbg13/ceffdg13/aafffffeef9g19/",
  "eeefffdfffdfeeefffefcf9ffffffebag14/dg240/"]

/-- Packed bitset 10 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask10 : Nat := sunMask% [
  "g148/bdg76/bg143/9g17/bg19/efeg21/efeg21/efffffffag13/dg132/bg17/9g47/bg25/bg14/ddg25/",
  "bg22/bbg41/bfdfbfffffffbg13/dg79/bbfbfbg12/bg52/dg44/afffaffffbffffffffefcfffffffffebe",
  "bg63/eg32/eg13/efffffeeg12/dddg145/9bff9g18/ebeg28/ebffeffffffeefffafffffffag253/efeg1",
  "0/bg14/bfffbg19/eg23/eg17/bg25/dffffffffbfffbg61/eag17/affffeefffffbffbg109/eg49/bff9g",
  "48/aefffeg35/dg48/efeg23/eg16/bg10/efag12/eg170/aag22/eafffag13/efeffeefffffbg11/efefe",
  "g169/eeg40/efefeg169/bg47/bg172/bg65/eag17/efcffeffffffbg11/efcffffffffbffffbg13/dfffd",
  "g20/eg22/eg17/efff9ffffffebag14/dg240/"]

/-- Packed bitset 11 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask11 : Nat := sunMask% [
  "ffffffcfffbd9ffdbg12/dg18/8feeag21/eeeeafbfeeg12/affcg10/bfffdffffdfffffffffcffffffag1",
  "2/dg20/eeag26/ebfeffeeeeefffffffeffafffaeaffeffaffefffcg126/dfffff9fffdg31/ddg46/bfffd",
  "fffbfffdfbfdfdg131/8ffdfbg72/cfffcefffffffdffcdffaffaefafffcfedfcg11/dfffefefffffffdff",
  "f9g19/eeeg23/efefefffffeeefeg14/effbfffffffffcffffffffeffeffaffeaag33/eg26/afbfeg13/af",
  "feafffbeaaffffffeffeg12/9fffffcafffffff9ff9g44/eefeebeffefffffdg15/efbaffffafdefffcg15",
  "/dcefffffffdg23/defcg29/eeffefcefffffffdfdddg10/cg13/effeffdffdfffffffffdg23/eeeg26/ee",
  "g17/cfcfdeffefeg18/dffd9ffffd8afffffffdffddg18/eefebg27/bfffefeeeg15/beffcfbfffdffdfdg",
  "135/efeg54/eeeeffeeg34/effefeffffff9ffd9ffffc8g31/defecg43/aefc8fffffffeeffcfcefcfffff",
  "fffbffd9dffff8g55/eefeeg19/e8ff8fffffbfeeefeffffffdfffffffffebffffebbg57/eefffffeg17/b",
  "bffefeg25/dfffdffffffffdffddg18/cfefcg25/eeffffceffceg18/cfefdfdffffdg12/efffdg31/ccef",
  "cg21/efefeeffefceefcg13/efefefefefffceeg51/efeeeg19/efeeefffffffefffeg10/effffffffefef",
  "eg19/dg35/eceeg32/cfeefeg14/effedfffffcefcfeffffffdfffffffffdg67/dg29/dg270/bg54/bg23/",
  "bfbffbg136/affebfcffcfffffffffdffdg21/ee9g19/efeeffffffffefeeffffffffbfffbfffffbfefaf9",
  "fdefcffffffffbffffbg13/dg24/eg22/efeffeeffffceg16/efaefbeaafffdffffdg240/"]

/-- Packed bitset 12 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask12 : Nat := sunMask% [
  "g10/bdg107/dg246/dg41/ddg54/bfffdfbfdfdg136/bg72/cfffcg12/dffffffefafffefedfdg11/dg17/",
  "9g19/efeg27/efffffefeg19/bfffffffffcg53/eg26/eg21/efffbfbbffffffeffeg12/9g17/dg59/dg17",
  "/bbffffffdg93/dffffffffdfdfdg10/dg133/dfffdg18/dg18/eg35/eg19/bfffdg210/eg46/9ffd9g37/",
  "defeg44/effdefffffffeeffcfcg14/d9g85/ecffefffffbg117/efeg38/dfffdg48/eeffffceg22/cffff",
  "fdffffdg48/ccg28/eeffffceffcg13/efefefefefffdg53/effeg56/efefeg56/efeg35/eg16/efffdfff",
  "fffefcffffffffdg77/dg521/bfffbg14/dffdg22/eg32/eg21/bfefff9fdefcg27/dg53/effffceg16/ef",
  "afffefafffdg245/"]

/-- Packed bitset 13 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask13 : Nat := sunMask% [
  "ffffff5ffff59fffd91ffff11fff3f1ffff3ffff519fffb9bfffff1fff31ffff11dfffff5fff75g12/3fff",
  "339fff9d9fff9b5fff551fff11f1ff5ff1fff5f9ff9dffff13f3ff3ffffffff1ff1ff9ff9bfdffffffff11",
  "f1ff15fbg11/9ffb9f3ff37f3ff33fffffff1ff11f5ff55f9ffd933ff131fff179fff9bfdff1311ff3315f",
  "f1ff1ff1399ff9b91ffff13ff13ffff1399g10/99ffbb33ff373fff3399ff9f11ff137fff7775ff577ffff",
  "55ffff5dffffd5ffff7ffffffdg16/d5fffff5ffff5dfffff5fffff5ffff5dffffdffffff7ffff7dffffdd",
  "ffffd5ffff5fffffd31fff111ff5599ffd91fff51f1ff7155ff51bfff51f9ffd919ffffffff5151ff5199f",
  "fff55ff7599fff9fffffff7ff7799ffdd37ff73f5ff5511ff5133ff1115ff1599ff99g12/37ff37bfff31b",
  "9ffd951ffff9bff11d1ff1155ffff5dfff5f9ffb933ff3733fff3d9ff9df9fff955ff5511ff11fbg14/bff",
  "ffffff3ff3ff7ff3ff3ff7ffbffbff3fffffbfffff3ff3ff3g11/bffbff3ff3ff3ff3ffbffbfffffbff7ff",
  "7ffbffbfb9ff9955ff5799ff995dff5511ff31g12/bbffbb11ffff57ff55ffffff11ffff75ff7599ffb933",
  "fff733ff33fffffff1ff1355ff5595ff1175ff75ffffff9dff9bfdff1531ff3155ff11ffffff99ff9913ff",
  "ff1bff11d9ff1133ffff55ff759bffb9b3ff3f33ff339fff9d11ff1155ff5f9fff9fffffff11ff15ddffdd",
  "ffffff33ff739dff99b3ff3399ff9911g10/73ff3311ffff55ff7fffffff37ff3733ff3399ff9d39ff1155",
  "ff551fff5131fff531fffd99fffd1dfff531fff5fffff7b1ffff99fffd91ffff13fffd59fff591fffff7ff",
  "f799fffd73fff777fff799fffd19fff555fff513fff53fff11bffffdbfff993fff11ffff753fff11bfff51",
  "bfff997fffff3fff117fff117fffff7fff75g10/37ffff33bfff9d3fff117fff553fff51ffff7f15ff3f99",
  "ffbf1dffff15ffbf15ff3fb1ff3f99ffbf19ffff93ff3f51ffbf19ffff57ff7f99ffbf7fff7f33ff3f99ff",
  "bf51ff3f77ff7f91ff3f75ff5511ff1599ff99ffffff11ff3155ff75ffff5599ff9933g10/51ff5153ffff",
  "55ff75f9ffb9ffffff33ff37ddffdd11ff9155ff5515ff11f5ff11ffff37fdff99fdff13fdffbff5ff11f5",
  "ff11fdff99f7fffff7ff11f5ff11f7ffffffff75fdffb9f7ff37f7ff33fffffff5ff13ffff55f5ff11g120",
  "/33ff3711ff1599ff99ffff3311ff3137ff33ffffff99ff9955ffff13ff13ffffff53g10/bbffbb33ff373",
  "3ff339fff9d31ff1155ff7511ff19g126/13ff1d9bff991fff111bff3117ff31fbff339bff9913ffff97ff",
  "1353ff5113ffff57ff75ffffb937ffff33ff339bff9dffffff57ff55f3ff513fff11ffff15bfffbb1fff19",
  "bffff9ffffffbfff139fff993fffff1fff515fff511fffffdffffddfffb93fff373fff339fff9fffff515f",
  "ff551fff1171ff15d1ff15d9ff99dfff5551ffb1fffffff1ff11d9ff9951ffff53ff1379ff5151ffff75ff",
  "ffd9ffb973ff3773ff33ffff9d5fff1355ff55fffffff5ff5ff7ff77fffffdfdff5fffff75f7ff7fffffff",
  "fdffddf5fffff7ffd5f5ff55f5fffff5ff75fdfffdf7ff77f7fff7fffffff7ff55f5ff55f5ff55fffffffd",
  "ff9ff9ff99fdff51ffff31f5ff11f1ff91fdffddf5fffff3ff13f1ff13f1fffff5ff75f9fff9fbffbff3ff",
  "33fbff9df1ff11f5ff55ffff137dff55fdff75ffffddffffff75ff7577ff55f5ff55fdffdf75ffff77ff75",
  "ffffdd75ffff75ff77fdfffd77ff7f7fff77fdffdf75ff55fdffdd75ff557ffff7ffff37bfffbbffffff7f",
  "ff773ffff3bffff3ffffbf3fffff3fff337fff3b3fffff7fff77ffffff3fff373fff33bfffbf3fff337fff",
  "7f7fff3377ff3337ff37bffffb3fff33bfff37b7ff33g10/bb37ffffffffbb77ff3737ffff77fff7bffffb",
  "37ff77bfffbbbfffbf37ff33f7ff7737ff3339ff1f19ff1dddffddfdff1119ff3fdfff55b9ff99b9ff9919",
  "ffff5fff7559ff5ffffffffdff7599ffb9ffffff3bffb3f9ff9f5dffd75dff5519ff11fbff3391fff59dff",
  "999dff9991ffb195fff1bfff11bbffbb91ffff93fff3f3ff37g12/9ffff9bfff37b3ff3399ff9d91ff11d5",
  "ff5db3ff7b39ff1919ff1d99ff9f1dff1fffffff1dff19b9ff19fbffbb5dffff3fff3f59ff9919ffff5dff",
  "7d99ffbb3bff3f7fff7f99ffbf19ff595fff5d5fff5db1ff91ffffffdfffdd9dff9191ffb195ff91b1fff1",
  "99fff9b3ffff93ff99f5fff591ffffd5fff599fffdb3ffb7f3ffb399ffddf3ffb3f7fff791ff93"]

/-- Packed bitset 14 in the quad geo6r11pos x certificate. -/
noncomputable def certificateQuadGeo6R11PosXMask14 : Nat := sunMask% [
  "ffffff1ffff59fffd91ffff11fff3f1ffff3ffff519fffb9bfffff1fff31ffff119fffff5fff75g12/3fff",
  "339fff9d9fff9b5fff551fff11f1ff5ff1fff5f9ff9dffff13f3ff3ffffffff1ff1ff9ff9bfdffffffff11",
  "f1ff15fbg11/9ffb9f3ff37f3ff33fffffff1ff11f5ff55f9ffd933ff131fff179fff9bfdff1311ff3315f",
  "f1ff1ff1399ff9b11ffff13ff13ffff1399g10/99ffbb33ff373fff3399ff9f11ff1377ff7775ff577ffff",
  "55ffff5dffffd5ffff7ffffffdg16/d5fffff5ffff55fffff5fffff5ffff5dffffdffffff7ffff7dffffdd",
  "ffffd5ffff57ffff531fff111ff5599ffd91fff51f1ff7115ff51bfff51f9ffd911ffffffff5151ff5199f",
  "fff55ff7599fff9ffffff77ff7799ffdd37ff73f5ff5511ff5133ff1111ff1599ff99g12/37ff37bfff31b",
  "9ffd911ffff13ff1151ff1155ffff55fff5f9ffb933ff3733fff399ff9df9fff955ff5511ff11fbg11/bff",
  "bffffffff3ff3ff7ff3ff3ff7ffbffbff3fffff3fffff3ff3ff3g11/bffbff3ff3ff3ff3ffbffbff7ff3ff",
  "7ff7ffbffbfb9ff9955ff5799ff995dff5511ff31g12/bbffbb11ffff57ff55ffffff11ffff75ff7599ffb",
  "933fff733ff33fffffff1ff1355ff5515ff1175ff75ffffff99ff9bfdff1531ff3115ff11ffffff99ff991",
  "3ffff13ff1151ff1133ffff55ff759bffb933ff3f33ff339fff9d11ff1155ff5f9fff9fffffff11ff15ddf",
  "fddffffff33ff739dff99b3ff3399ff9911g10/73ff3311ffff55ff7fffffff33ff3733ff3399ff9d31ff1",
  "155ff551fff5131fff531fff599fffd1dfff531fff5f7fff7b1ffff99fffd11ffff13fff551fff511fffff",
  "7fff799fffd33fff777fff799fffd11fff555fff513fff53fff11bffffdbfff993fff11ffff753fff11bff",
  "f51bfff997fffff3fff117fff113fffff7fff75g10/37ffff33bfff9d3fff117fff553fff517fff7f11ff3",
  "f99ffbf1dffff11ff3f15ff3fb1ff3f99ffbf11ffff13ff3f51ff3f11ffff57ff7f99ffbf3fff7f33ff3f9",
  "9ffbf11ff3f77ff7f11ff3f75ff5511ff1599ff99ffffff11ff3155ff75ffff5599ff9933g10/51ff5113f",
  "fff55ff75f9ffb9ffffff33ff37ddffdd11ff1155ff5515ff11f5ff11ffff37fdff99fdff13fdffbff5ff1",
  "1f5ff11fdff99f7fffff7ff11f5ff11f7ffffffff75fdffb9f7ff37f7ff33fffffff5ff13ffff55f5ff11g",
  "120/33ff3711ff1599ff99ffff3311ff3137ff33ffffff99ff9955ffff13ff13ffffff13g10/bbffbb33ff",
  "3733ff339fff9d31ff1155ff7511ff11g126/13ff159bff991fff1113ff3117ff31f3ff339bff9913ffff1",
  "3ff1353ff5113ffff57ff75ffffb933ffff33ff339bff9dffffff57ff55f3ff513fff11ffff15bfffbb1ff",
  "f11bffff9ffffffbfff139fff993fffff1fff515fff511fffffdffffd9fffb93fff373fff339fff9fffff5",
  "15fff551fff1171ff1551ff15d9ff995fff5551ff31fffffff1ff11d9ff9951ffff53ff1371ff5151ffff7",
  "5ffffd9ffb973ff3773ff33ffff9d5fff1355ff55fffffff5ff5ff7ff77fffffdfdff5fffff75f7ff77fff",
  "ffffdffddf5fffff7ff55f5ff55f5fffff5ff75fdfffdf7ff77f7ff77fffffff7ff55f5ff55f5ff55fffff",
  "ff9ff9ff9ff99fdff51ffff31f5ff11f1ff11fdffddf5fffff3ff13f1ff13f1fffff5ff75f9fff9fbffbff",
  "3ff33fbff9df1ff11f5ff55ffff1375ff55f5ff75ffffddffffff75ff7577ff55f5ff55fdffdf75ffff77f",
  "f75ffffdd75ffff75ff77fdfffd77ff7f77ff77fdffdf75ff55fdffdd75ff557fff77ffff37bfffbbfffff",
  "f7fff773ffff3bffff3ffffbf3fffff3fff337fff333fffff7fff77ffffff3fff373fff33bfffbf3fff337",
  "fff773fff3337ff3337ff37bffffb3fff333fff3737ff33g10/bb37ffffbfffbb77ff3737ffff77fff7bff",
  "ffb37ff77bfffbbbfffbf37ff3377ff7737ff3339ff1f19ff15ddffddfdff1119ff3f5fff55b9ff99b9ff9",
  "919ffff5fff7559ff5ffffffffdff7599ffb9ffffff3bff33f9ff9f5dff575dff5519ff11b3ff3391fff59",
  "9ff999dff9991ff3195fff1bfff11bbffbb91ffff93fff3f3ff37g12/9ffff9bfff37b3ff3399ff9d91ff1",
  "1d5ff55b3ff7339ff1919ff1d99ff9f1dff1fffffff1dff19b9ff19bbffbb5dffff3fff3f59ff1919ffff5",
  "dff7d99ffbb3bff3f7fff7f99ffbf19ff595fff5d5fff5db1ff91ffffffdfffdd9dff9191ffb195ff91b1f",
  "ff199fff9b3ffff93ff91f5fff591ffffd5fff599fffdb3ffb7b3ffb399ffddf3ffb3f7fff791ff93"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R11PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R11PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R11PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R11PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R11PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R11PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R11PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R11PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R11PosXMask8
private noncomputable def m9 : Nat := (sunMask% ["g3600/"])
private noncomputable def m10 : Nat := (sunMask% ["g3600/"])
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R11PosXMask9
private noncomputable def m13 : Nat := certificateQuadGeo6R11PosXMask10
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := (sunMask% ["g3600/"])
private noncomputable def m16 : Nat := (sunMask% ["g3600/"])
private noncomputable def m17 : Nat := certificateQuadGeo6R11PosXMask11
private noncomputable def m18 : Nat := certificateQuadGeo6R11PosXMask12
private noncomputable def m19 : Nat := (sunMask% ["g3600/"])
private noncomputable def m20 : Nat := (sunMask% ["g3600/"])
private noncomputable def m21 : Nat := (sunMask% ["g3600/"])
private noncomputable def m22 : Nat := certificateQuadGeo6R11PosXMask13
private noncomputable def m22c0 : Nat := certificateQuadGeo6R11PosXMask14
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := (sunMask% ["g3600/"])
private noncomputable def m25 : Nat := (sunMask% ["g3600/"])
private noncomputable def m26 : Nat := (sunMask% ["g3600/"])
private noncomputable def m27 : Nat := (sunMask% ["g3600/"])
private noncomputable def m28 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63091, 9089, 54794, 27437, 75431, 34149, 27492, 63126, 63142, 52708, 248673, 9184, 50730,
    221447, 63212, 220, 63216, 82148, 83096, 33618, 9278, 9294, 63254, 40330, 63375, 55025, 63408,
    718, 240161, 35524, 63450, 63462, 111636, 164436, 63510, 63535, 31207, 63589, 252551, 63673,
    154016, 219515, 63753, 281739, 214930, 63561, 22764, 9836, 153108, 10130, 27797, 9756, 136167,
    27970, 242850, 63647, 9925, 37582, 9877, 63890, 119728, 55839, 1499, 1624, 175470, 63829,
    131664, 56116, 76599, 48386, 63766, 64693, 224317, 63875, 51700, 28398, 56159, 63910, 160929,
    22881, 197350, 49892, 98588, 120573, 55603, 55619, 55987, 131761, 164497, 82168, 287240,
    64063, 64074, 10586, 1345, 64147, 34468, 64378, 120493, 64591, 64297, 27895, 247016, 64442,
    64448, 137282, 314637, 41127, 31691, 40419, 64713, 64729, 285134, 10316, 64192, 23127, 91704,
    64358, 64246, 131365, 181351, 231720, 64175, 55649, 64038, 76628, 345736, 918, 64554, 163302,
    197380, 246980, 64639, 109732, 34522, 64399, 86017, 120372, 31394, 55376, 64181, 248706,
    219928, 64496, 64527, 76823, 64773, 85570, 2161, 64816, 219719, 65075, 113853, 93498, 64889,
    64906, 65663, 185885, 81147, 2312, 65482, 42248, 85608, 127501, 64947, 64963, 316993, 24491,
    64985, 64993, 65529, 206107, 243154, 173248, 252728, 57930, 154080, 64752, 65015, 65039,
    176434, 64805, 24306, 28813, 65066, 52817, 12061, 93510, 65157, 184151, 65173, 65194, 65638,
    173348, 215287, 67608, 12268, 65328, 48651, 173431, 197704, 188707, 65493, 136999, 65578,
    275345, 215607, 65040, 64853, 335227, 65130, 159400, 64912, 56691, 65312, 173383, 185240,
    57660, 241259, 145863, 98843, 66518, 207218, 65347, 65372, 25208, 171207, 65856, 65875,
    317426, 28929, 173211, 65920, 66576, 11740, 24417, 200826, 77393, 267438, 56457, 66608, 34982,
    66630, 66058, 267467, 226813, 51912, 252900, 252920, 66800, 66826, 36315, 211406, 143394,
    67302, 42941, 156503, 153973, 67497, 100013, 68473, 67555, 66495, 119101, 65273, 248936,
    65280, 31883, 65898, 90082, 274876, 296731, 132325, 90104, 66656, 66677, 67670, 183287,
    188830, 66787, 215778, 43410, 32029, 67733, 260888, 198286, 67897, 67993, 66940, 210852,
    154359, 68644, 148096, 42624, 66975, 219861, 289154, 67076, 66220, 3042, 145717, 153294, 3080,
    147707, 192027, 24797, 66351, 67337, 67430, 68460, 15579, 14141, 67635, 190248, 67660, 67690,
    66694, 66708, 98904, 317389, 66739, 115153, 68511, 136747, 68527, 235126, 258657, 256328,
    147988, 66884, 154181, 67820, 32384, 54476, 132045, 165604, 13512, 224366, 220193, 210222,
    66950, 175796, 106335, 261303, 171403, 42647, 68111, 253235, 156311, 173563, 66154, 225045,
    249437, 68150, 68181, 66256, 67124, 66275, 82669, 156592, 105634, 200418, 303633, 48893,
    68223, 36440, 68271, 123117, 68287, 89047, 51620, 42903, 12833, 216097, 68313, 68362, 32103,
    68873, 68410, 67388, 114956, 68895, 58579, 110337, 67398, 67452, 94067, 14033, 66412, 67571,
    67599, 247239, 132310, 32274, 57211, 67708, 307537, 66735, 345589, 279809, 66844, 145955,
    90189, 144798, 68556, 2880, 221796, 131426, 249499, 165630, 67862, 68602, 231512, 145991,
    67881, 67945, 68079, 68700, 78414, 78420, 313068, 276408, 68762, 68773, 78459, 53447, 66169,
    230126, 81495, 93233, 68227, 39064, 68860, 68431, 198093, 198102, 207547, 101864, 34603,
    276520, 238350, 68979, 242668, 216215, 160772, 222628, 257227, 69014, 69068, 297772]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [161884, 69087, 251852, 69123, 69184, 101905, 69229, 338101, 320603, 69279, 69318, 69353,
    266996, 177879, 69360, 195560, 244050, 69398, 161941, 69420, 15778, 34057, 205754, 103034,
    103045, 267016, 36535, 236916, 94516, 43991, 341721, 250391, 69526, 69546, 69568, 69626,
    222781, 206653, 69669, 220412, 263656, 69711, 174052, 216499, 69795, 69820, 69834, 69843,
    69881, 285656, 285666, 167182, 216539, 69999, 70022, 70102, 244326, 211162, 220430, 16273,
    304087, 174113, 216637, 157047, 116486, 318280, 70160, 70195, 70220, 70233, 249725, 249732,
    281826, 334459, 334792, 253905, 189978, 270407, 227544, 212266, 339304, 355708, 339319,
    339339, 100501, 70421, 70458, 44567, 70473, 70508, 244561, 70586, 227882, 254008, 212334,
    70645, 70677, 315467, 94861, 70729, 311154, 160098, 339368, 271456, 70927, 339389, 244673,
    244692, 336520, 70965, 247917, 70981, 276014, 71061, 59408, 71100, 233579, 237144, 90744,
    71125, 32929, 236375, 270494, 6050, 6091, 289422, 71235, 6240, 59573, 59596, 71311, 71315,
    270557, 71372, 71388, 346893, 270581, 241611, 146188, 289182, 71450, 329901, 71498, 59804,
    280285, 71509, 149725, 254339, 221992, 222946, 339422, 233707, 312725, 71632, 71653, 71674,
    45448, 140578, 273717, 72119, 157914, 301151, 193824, 72191, 72195, 72218, 176024, 72224,
    124257, 72265, 193931, 283514, 72298, 265867, 72404, 277043, 145763, 46012, 268617, 60079,
    7550, 46078, 132976, 60174, 268686, 310594, 301168, 302159, 72496, 204788, 72515, 72531,
    72581, 72601, 264306, 135639, 259853, 235310, 72608, 72629, 158225, 305809, 72703, 233949,
    363535, 145294, 330030, 293415, 202335, 72780, 18759, 72809, 356371, 245519, 60650, 60739,
    294366, 290337, 158374, 61015, 214331, 198976, 72934, 61030, 72985, 73007, 61049, 342770,
    73013, 346747, 248323, 61134, 73059, 84957, 282225, 323915, 155035, 73123, 222102, 73183,
    260123, 125492, 239580, 176078, 294523, 214748, 35468, 292414, 85051, 79789, 73388, 73404,
    150904, 79793, 19761, 282706, 73462, 97079, 248401, 297441, 73472, 73516, 284012, 172987,
    189736, 61621, 73584, 61703, 61736, 33197, 361170, 79901, 338429, 83057, 141825, 73705, 73718,
    53832, 73754, 294770, 205275, 61945, 296097, 269433, 218629, 329649, 276038, 73852, 73862,
    187981, 352630, 73932, 355905, 62158, 223230, 73945, 255252, 79959, 318411, 74019, 74047,
    234429, 194502, 74053, 74069, 108003, 240963, 108029, 74086, 74122, 74195, 188139, 218775,
    282319, 339581, 297137, 74234, 199447, 250657, 223995, 74266, 74281, 74297, 194610, 33398,
    74309, 74345, 118733, 40093, 239871, 326996, 142183, 324417, 117303, 327503, 188273, 200673,
    304801, 74384, 180664, 131311, 74463, 175102, 319789, 311394, 126301, 74550, 74566, 74579,
    312586, 197209, 197534, 301510, 74707, 339601, 180808, 135977, 334216, 332557, 194856, 74838,
    183767, 74853, 74879, 296338, 331189, 74886, 74908, 74933, 74979, 75011, 281402, 102150,
    195031, 255842, 240046, 75039, 172632, 255988, 33438, 286785, 281437, 286804, 316144, 252287,
    75109, 321422, 62772, 361381, 318183, 274461, 75168, 203191, 30900, 339704, 126760, 281640,
    40212, 301995, 117666, 75209, 75216, 75257, 325371, 251496, 195214, 75321, 195235, 299411,
    75334, 358964, 75359, 256163, 229909]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [56, 27443, 75404, 257019, 82019, 246893, 22299, 40777, 80213, 261383, 75450, 9128, 34183,
    75477, 67, 52737, 134116, 75795, 75514, 157, 83076, 201, 119899, 123, 80345, 50213, 232091,
    37273, 37563, 109537, 75594, 22829, 27935, 34213, 50779, 222135, 54892, 22782, 27708, 242779,
    83529, 27561, 98395, 52923, 80329, 275261, 82127, 86775, 89221, 183137, 31439, 49528, 83178,
    80300, 226087, 34204, 249175, 224046, 83148, 83281, 256239, 226066, 155097, 76787, 49649,
    9671, 83221, 100643, 172801, 28031, 353, 229976, 27959, 37326, 75654, 55097, 22556, 76223,
    28413, 35492, 75766, 246952, 83162, 83605, 223552, 195259, 223582, 232500, 55062, 76756,
    80415, 2134, 38925, 146828, 64427, 10742, 37977, 75701, 395, 57644, 89406, 91768, 51130,
    23380, 76618, 55671, 76844, 83353, 76072, 256871, 80504, 88975, 203855, 51373, 77965, 101565,
    57760, 83503, 80696, 271147, 163544, 75644, 33838, 82309, 185204, 89315, 38487, 81034, 30129,
    87103, 23284, 86858, 86888, 76492, 83471, 258190, 80589, 81087, 271277, 80821, 34542, 89485,
    65119, 87014, 83766, 192105, 83660, 103540, 11700, 224414, 145813, 121966, 28284, 32319,
    226445, 90223, 83942, 49992, 83957, 29310, 93297, 315181, 166548, 285217, 84389, 12918, 57594,
    77075, 25071, 80758, 77172, 32164, 80774, 85895, 80812, 80608, 83644, 86983, 181486, 28786,
    77973, 159074, 98789, 98657, 306105, 65822, 241677, 87061, 181518, 78210, 131504, 57971,
    144976, 189028, 191890, 81402, 57292, 57314, 186212, 14435, 37696, 257896, 14670, 83872,
    324450, 183325, 284418, 84237, 170781, 87545, 211894, 129650, 66201, 134313, 53194, 121786,
    138956, 265789, 83978, 38095, 278001, 78619, 84306, 173591, 89855, 36464, 123191, 77786,
    253377, 207313, 185806, 248801, 83996, 145738, 84012, 33820, 148233, 216440, 84460, 272293,
    84493, 294798, 216623, 306475, 35087, 149081, 225259, 220606, 79129, 295481, 59302, 204411,
    84721, 84741, 45279, 217312, 276905, 132848, 95651, 84831, 140767, 313501, 150281, 84864,
    84880, 35160, 351438, 273975, 345224, 234101, 349697, 195902, 86231, 134477, 36874, 340091,
    258354, 325090, 262625, 20178, 360765, 250149, 314858, 21403, 321876]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [90898, 80192, 75679, 285, 111949, 86275, 222126, 27525, 23089, 85427, 52543, 433, 127293,
    85375, 250418, 89424, 192084, 85939, 257553, 202227, 63319, 35349, 88723, 63297, 209809,
    85539, 34326, 237880, 103983, 37908, 266817, 195458, 25731, 198288, 203450, 15089, 136676,
    234833, 37894, 24291, 56044, 23275, 49872, 112306, 83593, 155064, 23414, 38773, 182999, 86038,
    35319, 10788, 197795, 160557, 90990, 137788, 318226, 131963, 48688, 121093, 109787, 57084,
    131193, 185323, 266958, 163618, 216034, 67905, 29225, 28617, 144757, 38906, 95299, 210413,
    295661, 79385, 204758, 340577, 150479, 325678, 336596, 54751, 133256, 86246]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [82033, 90898, 80192, 76304, 137186, 75679, 285, 130295, 91669, 23089, 85427, 52543, 433, 1009,
    75875, 209809, 85539, 197795, 160557, 58115, 98977, 266817, 25731, 27573, 113751, 63319,
    35349, 127293, 85375, 28032, 23810, 76352, 248898, 83593, 155064, 23414, 38773, 182999, 86038,
    35319, 10788, 236840, 88892, 90996, 175690, 54615, 56982, 318226, 121093, 77414, 11300,
    266958, 163619, 29225, 28616, 85488, 82699, 17477, 95646, 79385, 357079, 325678, 97244,
    324317, 332531]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [82033, 30943, 90898, 75679, 285, 75822, 222126, 52933, 99581, 257553, 23089, 85427, 75996,
    111949, 127293, 54034, 89424, 85539, 332916, 170692, 58115, 266817, 195458, 25731, 163376,
    35349, 85375, 433, 24291, 23810, 248898, 23275, 209809, 112306, 155064, 23414, 38773, 182999,
    10788, 160557, 144873, 90990, 90996, 175690, 2619, 137788, 121093, 131193, 52613, 29225,
    122622, 85488, 82699, 325678, 133256, 361462]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [82035, 50685, 80192, 285, 75679, 31020, 27525, 119831, 63871, 202227, 23089, 85427, 49598,
    86275, 85375, 87360, 250418, 209809, 11126, 80662, 98977, 266817, 25731, 198288, 103762,
    63321, 127293, 52543, 234833, 28032, 76352, 56044, 49872, 85539, 83593, 23414, 86038, 35319,
    10788, 197795, 236840, 81193, 90990, 287106, 137788, 56984, 318226, 185323, 266958, 156302,
    85488, 110325, 82699, 79385, 349025, 86246]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [75388, 54782, 75404, 257019, 22299, 40777, 75450, 9128, 67, 52737, 63189, 104162, 75514, 157,
    54575, 161549, 99544, 75626, 37326, 22556, 75718, 172728, 27959, 55097, 75679, 285, 9762,
    75868, 75939, 55233, 75701, 395, 75644, 33838, 80456, 470, 9981, 76003, 75613, 75572, 229976,
    75654, 76304, 137186, 75969, 76147, 55148, 155207, 35492, 75766, 134917, 1655, 64427, 37977,
    81048, 76371, 76575, 857, 76492, 258190, 76758, 76553, 2132, 55707, 130295, 91669, 76074,
    80504, 100643, 172801, 1009, 252685, 55727, 75875, 57644, 56143, 28032, 89406, 34269, 23810,
    76352, 248898, 76447, 55671, 23688, 76844, 120450, 76288, 76773, 51687, 77327, 236685, 106651,
    201733, 77168, 80770, 76223, 28413, 76348, 63934, 243012, 55887, 203855, 77965, 89714, 1753,
    88989, 77295, 57760, 271147, 15230, 257612, 76787, 49649, 56687, 103944, 86983, 11433, 77237,
    77973, 80882, 76691, 263309, 236840, 90996, 78115, 77340, 101567, 83650, 162542, 271296,
    316193, 28959, 175690, 137713, 155774, 145813, 80696, 155593, 56982, 177234, 161663, 201652,
    147848, 58115, 105304, 236309, 58262, 77583, 98977, 265789, 78618, 198072, 173591, 29310,
    101375, 93305, 192076, 78755, 77786, 84389, 276356, 84013, 148233, 12926, 115602, 77162,
    260712, 91768, 51130, 100865, 31450, 89628, 188859, 272472, 92646, 176388, 309552, 102826,
    111108, 109934, 161734, 78069, 77299, 88892, 247383, 13032, 54615, 77414, 101188, 11300,
    56598, 77462, 152997, 191703, 13156, 267660, 161304, 114490, 57292, 77532, 192147, 181728,
    237121, 260782, 145888, 78326, 291022, 195455, 138542, 58801, 248978, 202612, 14670, 176667,
    78707, 186088, 253144, 93404, 78797, 77094, 59142, 106908, 68928, 297746, 340992, 216235,
    253510, 307577, 331307, 279884, 115883, 87752, 331394, 308686, 107079, 216325, 210940, 78998,
    167400, 16784, 119662, 225259, 79056, 320832, 116867, 99213, 341151, 79084, 5810, 79129,
    273467, 356907, 149492, 70820, 81800, 363016, 353070, 79216, 79247, 86722, 254196, 59398,
    244790, 79289, 95316, 334031, 59718, 149709, 79328, 193883, 193910, 312369, 79385, 79397,
    46059, 145225, 60191, 200534, 60470, 153069, 273924, 88032, 96310, 249007, 346991, 357192,
    350235, 315790, 201429, 79667, 335041, 245697, 79750, 325678, 30770, 325856, 49227, 187768,
    290130, 79913, 260228, 196125, 80048, 327370, 98005, 191217, 255953, 109319, 85224, 195175,
    343818, 80138, 88330]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [56, 27443, 90898, 80192, 80213, 261383, 34183, 75477, 34213, 50779, 222135, 54892, 37273,
    37563, 22782, 27708, 120145, 80300, 88664, 226087, 120010, 9999, 183137, 75930, 188593, 31439,
    242779, 83529, 232500, 55062, 28031, 353, 197583, 318449, 123, 80345, 86775, 89221, 56108,
    80758, 34862, 32164, 23380, 76618, 89315, 30129, 146828, 10742, 80608, 28786, 80821, 34542,
    80662, 81193, 170692, 2619, 84306, 36464, 185806, 33820, 101878, 340248, 339257, 339265,
    211696, 82789, 201068, 313430, 186690, 94807, 308704, 95299, 323140, 313501, 7674, 340577,
    86222, 36874, 319704, 313590]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [9064]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [9066]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9064]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 56, 27443, 82033, 90898, 257019, 9128, 75450, 75479, 52737, 34183, 54842, 75594, 157,
    100678, 22782, 54892, 50779, 34213, 83529, 232091, 75795, 242779, 34204, 27573, 100726, 37563,
    86775, 52933, 89215, 37326, 163376, 75868, 120010, 9671, 75679, 232500, 35349, 75996, 275261,
    22556, 183137, 80300, 256239, 35825, 80345, 89223, 229976, 23380, 103435, 55062, 52923, 81034,
    30129, 395, 99581, 1009, 130295, 32164, 23810, 27959, 38925, 34862, 849, 89424, 85539, 86888,
    76147, 76492, 89594, 76756, 89404, 248898, 54061, 76567, 86858, 99602, 34326, 258190, 80588,
    81087, 156029, 207053, 159074, 100981, 143172, 77168, 89532, 80774, 51015, 120450, 64427,
    182999, 83644, 271277, 34542, 90996, 57760, 175690, 2619, 103540, 80696, 181496, 80758, 89315,
    28372, 31308, 100865, 76844, 155064, 76072, 38773, 80506, 28786, 190084, 89628, 188859,
    147038, 312998, 265351, 165988, 236840, 209160, 101565, 170692, 241677, 231441, 11700, 145813,
    57971, 147795, 93691, 32319, 226445, 42686, 314582, 13702, 202712, 93297, 315181, 166548,
    287346, 33838, 38304, 54034, 80812, 23284, 31465, 144487, 83660, 15188, 90154, 40503, 145935,
    58119, 57292, 137864, 163102, 237121, 89786, 235059, 51505, 339102, 202612, 257896, 161711,
    90236, 284418, 84237, 163619, 191954, 132078, 49992, 220232, 129650, 52849, 24684, 122439,
    66201, 29225, 192006, 148153, 53194, 89808, 122622, 265789, 83978, 198072, 84306, 173591,
    339819, 36464, 123191, 93313, 28682, 94046, 15089, 84389, 276356, 33820, 148233, 12926,
    184277, 90467, 253518, 156816, 156855, 184958, 211106, 304006, 87744, 340248, 279901, 216325,
    216440, 154547, 317505, 340315, 338198, 300723, 148649, 16442, 339257, 211696, 225259, 85769,
    167720, 327719, 94807, 140105, 17477, 95646, 36748, 323140, 254588, 35110, 314155, 259913,
    86222, 325678, 152678, 360765, 79913]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [75404, 30943, 27935, 246893, 67, 222135, 75514, 201, 90938, 123, 222126, 22829, 80329, 9762,
    226087, 27483, 246952, 433, 51373, 257553, 85427, 83221, 91719, 37977, 160557, 83162, 28031,
    2134, 38487, 76618, 31358, 80608, 11473, 163544, 195458, 37416, 25731, 85375, 63297, 31281,
    1591, 85895, 23275, 206013, 112316, 146828, 120343, 23414, 129494, 33705, 77965, 77973, 90988,
    83503, 186199, 186212, 14670, 134313, 201486, 278001, 89853, 29310, 105704, 77786, 84012,
    82699, 57594, 25071, 101878, 307577, 148371, 84460, 167047, 220606, 79129, 45279, 140767,
    35160, 86231, 232308]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9066]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat := [9066]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9066]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 56, 27443, 82035, 80192, 75404, 75450, 9128, 34181, 67, 75477, 103800, 109537, 75514, 9240,
    27708, 222135, 34213, 50779, 242779, 50213, 134116, 83529, 249175, 113751, 22484, 37273,
    89221, 119831, 129885, 22556, 103762, 9762, 120145, 83221, 285, 63321, 55062, 49598, 82127,
    37326, 83281, 226087, 31439, 76246, 123, 86773, 75654, 76618, 232500, 55081, 80329, 185204,
    89315, 75701, 63871, 75875, 80758, 28032, 91669, 55097, 80415, 56108, 76575, 250418, 86858,
    209809, 75969, 258190, 232648, 2132, 57644, 76352, 91786, 857, 86888, 263216, 76492, 83470,
    237880, 80639, 271277, 82534, 98789, 86999, 80479, 80318, 77172, 80770, 23600, 83593, 76288,
    37977, 81087, 181486, 80821, 236840, 81193, 87014, 101565, 83679, 271147, 56982, 84054,
    104958, 32164, 30129, 55679, 31450, 76072, 86038, 35319, 80504, 80608, 87126, 89628, 188859,
    53076, 78012, 87141, 87158, 80662, 98671, 81155, 83766, 83660, 77347, 175690, 80694, 32319,
    43297, 186212, 128320, 226445, 87084, 85649, 122388, 87338, 12918, 57594, 77075, 77916, 75644,
    33854, 87360, 85895, 87103, 172827, 145815, 137797, 77462, 340901, 132365, 240372, 114490,
    81402, 85635, 77548, 81414, 186237, 134268, 87498, 67757, 98981, 14670, 83872, 87523, 90223,
    211329, 93200, 324450, 266958, 48749, 222466, 84237, 122999, 132050, 159256, 121735, 48825,
    134313, 53194, 28616, 153948, 84306, 173591, 203450, 29310, 101375, 93305, 78755, 110325,
    77786, 253377, 81577, 185806, 83996, 33820, 148233, 40575, 135380, 28688, 285272, 216235,
    101878, 253518, 297779, 300660, 189186, 87752, 159902, 358832, 99157, 161369, 250545, 211546,
    212185, 216623, 356312, 346548, 276641, 273131, 208090, 16592, 82789, 201068, 186690, 79129,
    256558, 264007, 308704, 82865, 71225, 84831, 193883, 79385, 60196, 357079, 311287, 255102,
    194430, 97244, 313590]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [257019, 50685, 22829, 82019, 52737, 54892, 157, 119899, 75544, 80345, 27525, 27935, 52923,
    75868, 80300, 37833, 83162, 52543, 88975, 202227, 23089, 9671, 88453, 64427, 197795, 246952,
    353, 76756, 82309, 23380, 230640, 28786, 159034, 83503, 266817, 111283, 198288, 127293, 88723,
    50995, 85861, 56044, 80812, 49872, 89311, 134200, 38523, 10738, 89141, 10788, 203855, 86983,
    163544, 137790, 57971, 183900, 57292, 284418, 265789, 78619, 85488, 315181, 285217, 89164,
    207313, 84389, 145738, 88582, 340248, 107079, 296957, 107317, 306475, 149081, 225259, 84735,
    276905, 84847, 349697, 134477]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9064]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [9064]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [9064]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [38261, 75378, 54768, 102359, 22357, 54825, 54842, 22446, 103800, 54858, 22408, 54869, 27783,
    129387, 222135, 31033, 54892, 54931, 63208, 214872, 22641, 9274, 63274, 63408, 27771, 37312,
    718, 55013, 22546, 103435, 55081, 9540, 27959, 55338, 55097, 23000, 99642, 338642, 285106,
    55148, 55248, 55264, 155207, 75947, 55241, 170084, 55211, 98471, 164448, 153257, 23222, 30330,
    161256, 338667, 129474, 38773, 55317, 82496, 35319, 100267, 87113, 55369, 119067, 85563,
    55401, 55460, 55302, 55590, 127544, 111960, 28416, 55802, 120402, 1265, 55679, 76836, 56186,
    243012, 55680, 242209, 112067, 55887, 56058, 164747, 23140, 91851, 55849, 188702, 56092,
    35574, 236593, 56192, 28032, 101090, 23810, 55917, 160929, 55743, 55603, 56003, 56687, 103944,
    23896, 56143, 22881, 34269, 55619, 120434, 55776, 10429, 55967, 87103, 23284, 53270, 12101,
    53280, 56713, 56735, 56758, 143133, 207218, 251709, 225093, 226338, 56351, 252423, 120690,
    82436, 51767, 195309, 306084, 92205, 31738, 56457, 56970, 224423, 57024, 56531, 57052, 38980,
    147339, 131970, 56617, 278018, 57952, 57644, 89406, 263309, 2369, 56783, 288932, 289143,
    195408, 90996, 131853, 57759, 57760, 101581, 2552, 56858, 28959, 147121, 56927, 188959,
    191674, 323048, 271147, 56950, 56982, 56997, 57020, 131963, 57084, 101188, 56598, 111182,
    92258, 57948, 58688, 58060, 98875, 215764, 295134, 57292, 58152, 57308, 118222, 215818,
    203262, 57349, 93158, 14670, 57388, 266738, 82659, 161830, 230138, 92442, 211625, 191785,
    106665, 192076, 235720, 32585, 68360, 43757, 115602, 289300, 261751, 170967, 25047, 87360,
    54034, 56691, 77299, 57695, 100398, 232776, 28929, 13032, 41480, 336457, 56442, 43192, 102435,
    263259, 57129, 42366, 241207, 307433, 57189, 57971, 14232, 58022, 57221, 13229, 114467,
    112606, 276209, 143335, 98904, 58774, 153626, 112635, 186212, 58195, 222573, 78316, 58303,
    40536, 235126, 147956, 190297, 14641, 58332, 58373, 58387, 83978, 173909, 253107, 348538,
    68271, 29265, 183654, 113890, 161719, 101375, 316388, 66335, 275364, 68298, 112938, 105787,
    57526, 253377, 58569, 183691, 276356, 39700, 209837, 67444, 294744, 58604, 58623, 3176,
    198136, 347637, 58666, 24244, 24391, 224861, 236861, 57808, 57830, 56886, 57142, 197732,
    53389, 57167, 77494, 58716, 102973, 58742, 177277, 58762, 114426, 110030, 132388, 147585,
    104023, 4454, 237188, 58239, 189128, 232849, 58310, 58844, 77627, 36452, 114822, 77737,
    156669, 200964, 253144, 300148, 122769, 123272, 59056, 290186, 3153, 59082, 59103, 59107,
    59130, 59142, 58646, 129723, 59158, 315502, 160113, 70878, 59225, 95030, 59247, 84658, 240593,
    178706, 304196, 186863, 59334, 178750, 338692, 95118, 59344, 223924, 183394, 291614, 95155,
    59408, 341525, 59433, 59445, 71148, 59491, 59504, 59670, 44984, 45022, 59708, 59718, 238913,
    228137, 95428, 328081, 59782, 82908, 95609, 79312, 18033, 72119, 220860, 333091, 331614,
    313220, 301151, 272734, 295673, 271816, 191451, 168200, 193931, 190003, 99357, 222094, 364352,
    174587, 7417, 259737, 7554, 150257, 60117, 46186, 268686, 193984, 245287, 79463, 60191, 60256,
    363976, 245403, 152465, 60417, 60453, 72719, 158253, 60499, 273924, 158270, 60579, 141051,
    304479, 60592, 179415, 282440, 273937, 305528, 60672, 60719, 60764, 286154, 354476, 179489,
    60857, 60873, 60895, 347403, 338868, 338887, 61013, 338898, 274034, 8018, 61061, 61098, 61116,
    283805, 125579, 264603, 338935, 218224]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [290064, 308307, 245870, 288418, 151000, 284012, 49234, 172784, 239616, 187772, 218370, 26951,
    61621, 183122, 174993, 221182, 61683, 33197, 61772, 61782, 61804, 88126, 61850, 296072,
    153471, 47372, 61945, 61964, 61971, 61993, 62010, 213259, 180180, 231307, 250066, 62224,
    357639, 229397, 126218, 62301, 62316, 20470, 312939, 338984, 62393, 62406, 231113, 272114,
    62453, 188268, 194632, 213396, 208791, 310385, 229582, 189894, 205924, 74836, 240016, 199963,
    195019, 343881, 111494, 301580, 297347, 219247, 182916, 142737, 286741, 281421, 188459,
    181176, 47901, 169784, 312619, 21916, 62758, 62774, 234782, 62825, 282788, 62889, 364297,
    62915, 136093, 109366, 237092, 277982, 136113, 169874, 62934, 357372, 48087, 62950, 62969,
    63014, 63066]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat := [9064]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9064]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (4, -3, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9064]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (4, -1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [9064]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (4, -3, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9066]
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [9064]
private theorem eq28 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (2, -1, 1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,3,3) (4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,3,3) (4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,3,3) (4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,3,3) (8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,3,3) (4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,3,3) (2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,3,3) (4,-1,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,3,3) (4,-3,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,3,3) (4,-1,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,3,3) (4,-3,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,3,3) (2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,3,3) (2,1,-1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,3,3) (2,-1,1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done27 done28

theorem complete : Certified 19 29 dirs19 dirs29 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo6.R11.PosX
