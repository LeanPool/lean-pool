/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R07Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R07.NegX
/-- Packed bitset 0 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask0 : Nat := sunMask% [
  "fffffff55f55fd9dd9fddfdff85c40f91f51f11df1f15c60f4fc46f55c44f11d59f6fc46g10/4g14/01c41",
  "f8bfc8ffffff40f44011f551cffcccfbfe6f55ff5f59f5f1f3ff6200fc4255f755fffd590ff44222f6f6cf",
  "f444ffffff99f55100fe68d9ffd9ffffff01f510ffffff455554fb5451511f113115ff21141011f4504554",
  "54ffffff07f41b6336368f7412ffffff01941f011410ebbffaffffff20741811bf194c744cf8745919bf1d",
  "ff35f905f60cffffffccfccc713d1956f4ce23362ecf7428ffffff00f409003609c8bf8affffff4554c4f5",
  "55556776effd54cf555ff5ffffffcddcccffffff67f666557dfd47f446677e66cf7444ffffff45d4455554",
  "44cddfdcffffff227622ff1511445445f85442f15fff5115f1211c00ffffff4c544f511d1906fc02f67e66",
  "8f7409ffffff22b623205680g12/007588111599g12/11ffb91115f9031688g12/511d9d0ff48a3337bg13",
  "/0294890016f8efbfaaffffff1974f019b5f1fd74f4f97ff0ffffff5bf5f109f4f0193ff14d74f4f9bff92",
  "ff5f22b36f68f7ff4ffffff0db4f109f4f0g228/0155a25755d7g12/111fb35115f3411582c8bdca5555f7",
  "511f9bffffffaebfaeg12/1095836555c6c89f9affffff8876f0915ff1f45444f85c44337fb313d5f10154",
  "00025460667666515d5f26f622ffffff8f740fffffff89dc89105401f8df88ffffff337733333733eefeee",
  "fa7762333f3333f7f323ff236a7662667666f37f3fa6f622ffffffef7622g18/eabfafffffff445f549f9d",
  "f94454f4fd5551351f111f55f1151511ffffff445454553d1906f412263f36ff7410ffffff849411043410",
  "ccff9fffffff5f55f55f55f55d55f5fdf5f5ffffffdfddfd5ff5f55ff5f57f7ff77f7fff5ff5f77ff7ffdf",
  "7ff5ffffff5dfff55dfdf5dddffdffffff11d511f115514f7444f85f40555f55ffffff01f41f4014606454",
  "f4511d19f6f4422236268f7c10ffffff22b6a3021402c99f88ffffff105ff0111df14454fff9def8ffffff",
  "111df11f15f10054f06676f6531df906fffa2236ffff74f0ffffff1094f30814f0d99ff9ffffff02f48613",
  "3513c67446fedcfff31f133315f3035502021c4a465447531ffb8efcafa236269f7402ffffff829f031395",
  "1bca9f8effffff0ad4f297d5f1c6d4f4fad4f0139ff11395f10394f002f5f046d4f47fbffb26f6f266f6f6",
  "9ff5f1ffffff4ffcf502b5f0fe9ff8g120/13f59155f5f5fbf7f3ffffff75f7f511f59191ffd155f5dd53f",
  "d9917f59b3ff7bf9ff591fffffffff59573f7b3ddffddg120/999d9d44d444f8dcc8333f3f1115f1051400",
  "647446f45444f11d1996f4022637268f740ffffffff2b62b00140fe8ff8affffff1157911f1711445644f8",
  "5660111f511157f1f1170000366f545665511f1917f7136237268f76f0ffffff009681009604c8ff8c"]

/-- Packed bitset 1 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask1 : Nat := sunMask% [
  "fffffff55f55f99dd9fddfdff85c40f11f51f11df1f15c60f4fc46f55c44f11d59f6fc46ffffffff7f4g14",
  "/01c41f8bfc8ffffff00f44011f551cffcccfbf66f55ff5f11f5f1f3ff6200f44255f755fffd590ff44222",
  "f6f6cff444ffffff11f55100f660d9ffd9ffffff01f510ffffff455554fb5451111f113115ff21141011f4",
  "50455454ffffff07f4132336368f7412ffffff01941f011410ebbffaffffff207418113f1944744cf87459",
  "113f1dff35f901f60cffffffccfccc713d1956f44e23362e8f7428ffffff00f409003609c8bf8affffff45",
  "5444f5555567766ffd544f555ff5ffffffcddcccffffff677666557dfd47f446677666cf7444ffffff45d4",
  "45555444cddfdcffffff227622ff1511445445f85442f11fff1115f1211400ffffff44544f511d1906f402",
  "f676668f7401ffffff22b623205600g12/007588111599g12/11ffb91115f9031688g12/511d9d0ff48a33",
  "37bg13/0294890016f8efbfaaffffff1974f01935f1fd74f4f97ff0ffffff1bf5f109f4f0193ff14d74f4f",
  "93ff92ff5f22b36f68f7ff4ffffff09b4f109f4f0g228/0155a25755d7g12/111fb31115f301158288bdca",
  "5555f7511f9bffffffaabfaeg12/1095836555c6c89f9affffff0076f0115ff1f45444f85444337f331355",
  "f1015400025460667666515d5f26f622ffffff8f740fffffff89dc89105401f8df88ffffff337733333733",
  "eefeeefa7762333f3333f7f323ff23227662667666737f3f26f622ffffffaf7622g18/eabfafffffff445f",
  "549f9df94454f4fd5551351f111f15f1151511ffffff445454553d1906f412263f36ff7410ffffff049411",
  "043410ccff9fffffff5f55f55f55f55d55f5fdf5f5ffffffdfddfd5ff5f55ff5f57f7ff77f7fff5ff5f77f",
  "77ffdf7ff5ffffff5dfff55df5f5dddffdffffff115511f115514f7444f85f40555f55ffffff01f41f0014",
  "606454f4511d19f6f4422236268f7410ffffff22b623021402c99f88ffffff105ff01115f14454fff9def8",
  "ffffff1115f11f15f10054f06676f6531df906fff22236ffff74f0ffffff1094f30014f0d99ff9ffffff02",
  "f406133513467446fadcfff31f133315f3035502021442465447531ffb8efcaf2236269f7402ffffff029f",
  "03131513ca9f8effffff02d4f21395f146d4f4fad4f0139ff11395f10394f002f5f046d4f47fbffb26f6f2",
  "66f6f69ff5f1ffffff4ff4f502b5f0fa9ff8g120/13f59155f5f5fbf7f3ffffff75f7f511f59111ffd155f",
  "5d553fd9917f5933ff7bf9ff591fffffffff59533f7b3ddffddg120/999d9d445444f8dcc8333f3f1115f1",
  "011400647446f45444f11d1916f4022237268f740ffffffff2b62300140fe8ff8affffff1157111f171144",
  "5644f85660111f511117f1f1170000366f545665511f1917f7132237268f76f0ffffff009601001604c8ff",
  "8c"]

/-- Packed bitset 2 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask2 : Nat := sunMask% [
  "g22/dffedfeffbbfdg23/ddfbbffdfeg35/abfddg30/ddffdg20/dffdg43/d9ffdfffffffeg11/cfdfddff",
  "dffdf9ffb9g17/bg43/ddffdg60/eg35/eeg10/eg11/eg23/dddffdg54/efffffdddfddefdfddg139/9fff",
  "9g25/99fbdefffeg23/efffffffefbfbg26/dg29/dfffdfdfffdg31/dg256/dg24/dffffdfdg35/dfdfdg3",
  "0/effeffbg29/bfffffeffeg23/efffdffffadfdg19/efffefffffeg19/effffbg13/effeg31/eebffffff",
  "fffeg47/eddfdfdffffdg24/eeffffffffdg25/dfdffffdfffdg66/ddfffddddffdg22/cdffffcddfdfddg",
  "12/efbffbefdffdg10/eg55/cfdg27/eg11/dfdffdg25/effffffdffddddg21/dfffcffeffffffff9bg20/",
  "dfdg32/effefffdfdffa9fbfffffffeg11/eg16/bg18/efffffffbffbeg37/bg166/dffdddfffd9g36/ddf",
  "ffdg133/effefffbfbg13/eg13/bfbg32/effffeeffbg109/"]

/-- Packed bitset 3 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask3 : Nat := sunMask% [
  "g26/dffffbg29/bg41/ag106/d9g38/bg163/eeg10/eg35/dddg57/eg11/efdg142/9g29/9ffffffffeg23",
  "/efffffffefffbg26/dg71/dg256/dg24/dg46/dg183/eg31/eg60/ddg33/eeg36/dffffdg70/ddffffddg",
  "34/dfdg15/efffffefdg71/dg41/dg35/dffffddg37/bg56/effffffdfffffdfbg55/eg263/dg138/eg71/",
  "eg118/"]

/-- Packed bitset 4 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask4 : Nat := sunMask% [
  "g25/edffffbbg26/dfbfffdg37/abffdg31/dg23/dg47/9g24/dfffffdffffdffbg18/bg43/dg101/eg47/",
  "ddffdg68/dffdg139/9fff9g25/9ffbdffffeg23/efffffffffbfbg26/dg39/dg31/dg359/effeffbg29/b",
  "ffffffffeg32/bg32/eg134/ddffffffffdg25/eg41/dfffdg67/dfffdffdffdg23/dfffffdffdffdg14/b",
  "ffbffdffdg68/dg41/dffdg32/dffdfddg37/bg21/dg34/effefffdffffa9fbg36/bg26/bffbg38/bg166/",
  "dfffdfffffdg37/dfffdg142/bg27/bfbg151/"]

/-- Packed bitset 5 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask5 : Nat := sunMask% [
  "g26/dfffffbg29/bg41/bg33/ddg70/d9g22/efdfffffdffff9g65/ddg99/eeg10/eg35/dddg57/eg11/ef",
  "dg172/dg40/efbg28/dg71/dg460/efffeg47/eg92/ddfffdg29/eeg36/dffffdg71/dffffffdg25/effff",
  "fffdfdg15/efffffefdg181/eg11/bg56/effefffffffffbfbg55/efffffffbfffeg37/bg171/dg41/ddg1",
  "37/effffffbfbg13/eg13/bfbg32/effffeeg112/"]

/-- Packed bitset 6 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask6 : Nat := sunMask% [
  "g26/dffffbg27/dfbg41/eg107/9g38/bbg17/bg193/ddffdg61/ddffdffdg142/bfffbg34/eg35/bg26/d",
  "g29/dfffdfdg35/dg545/eg59/ddg34/eg36/dffffdg71/dffffffdg26/dfffffdffdffdg20/dffdg10/eg",
  "57/dg41/dg35/dffdfddg28/effffffffbbg55/effefffdfffffdfbg36/bg239/dg372/"]

/-- Packed bitset 7 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask7 : Nat := sunMask% [
  "ffffffff5ffffd9ffbfddffff8fffff99g16/dfff7fd7ff7f91ffbfffff6g31/8bffeg10/7ffff7g18/7g2",
  "2/7g11/7fffef6fffffeg11/77ffefe7g17/dfffffffff5556fb55f3f91f3g14/9fff6fdf4f6fffffffff4",
  "9ffbf67fff7432fffffffff65ff99cbafffffeffffffff747effff5ffffffffc7f5ffdff7g20/cfcfefdfd",
  "dffff4cefffeefff746efffffffcf64ffcf6fffcffcg10/cdefd555fff76effd55cffd5ff7g21/6f6fffff",
  "ffff4c6ff7e7fff766eg14/7676fdffdg10/ebaff9dbbfffffff9fddbfddg22/ddcfff9dd9bffff8efefee",
  "ffffc8bfffffffefeeffafefag15/5dffdd5dg14/dg29/dfddffff4cg20/ef6cffdd6ffffffefffffffff7",
  "5fbf9bff3ff75fff97ff3g19/93ff7ff75fff9bffbfffff7fbf7ffff7ff7fffffffdf7f7f9f7f3g341/afd",
  "fffffcf44ef8fd4efbg17/bfffffef6fefffd5g16/54g10/ecffff55ffbffdg10/73ffff733fefeeefff76",
  "2ffbf3g22/7f7ffff7ffff7f6g44/5fdefffffffc54f6fd5553ff3f37g19/c54f6ff7dfbg25/eff57fcf4f",
  "2fcff9fffffffff5fffffdg10/df7f7g23/7fffff7ff7ffffff7f7fff7ffff7ff7g13/dfff7ffdg11/dd1b",
  "fbdd5fff7c46fbff42g19/b7ff6ff5dg15/afe7fff7ef2g11/7fa1f12fbdffeffffffffdffaf99ffffed4f",
  "ff9dffag19/bfff6fffffffb9dfffffffefab6fffff6f2fffffffdf7fff89cfaf9dg16/b3f3bfe7f67feff",
  "fffb3f7g14/bg12/7fffffffaffa3fffff7f23fffffffeffeffbbf3bfabfag12/affdffbfedffefafffffb",
  "9g20/efedffeffbffbfffffffeg23/abffaff9g127/d3fdfffffbf7f3g19/9fff7fdg13/7dffff7fffff7d",
  "3fffffffff7f7fbf7f3fdffdg122/9fd9ffddd77f9dddbfbbf3g14/d7ff7fdddfff95d1bffffffff3f7fff",
  "7d1g14/93d1ffbg12/57dffffffffdf646fe7776fd5f77g14/7ffffc56f7fd5f5ffff7d7ffffffff76f6ff",
  "fffffcfff7fef676fdffdf"]

/-- Packed bitset 8 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask8 : Nat := sunMask% [
  "g13/d9g10/8fffff9bg22/dfffff9fffbg37/abg131/dffffbdffbf9ffbg20/dg14/bg26/dg26/dg11/dff",
  "dg23/dfffffdffdg26/eg11/cffdg14/ddfdg14/ddg73/dg15/9g40/ddffff9dfdbffffefffffeg14/effe",
  "g83/eg23/eg26/9bg10/9g35/9bg34/dg347/dg11/effeffbg71/bffdg17/bbg10/ebg110/bfbg20/ddfff",
  "fffffbg31/dg24/dg10/dg71/dffffffdg31/cg27/dg65/dfffffdffffddg35/dg77/bg37/ag20/effefff",
  "fffffabfbg18/bg14/bg29/bffbg38/bg127/dffffffffbg29/dg47/dg128/bg15/bfbg29/bfffffffffbg",
  "141/"]

/-- Packed bitset 9 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask9 : Nat := sunMask% [
  "ffffffff7ffffd9g17/bg16/dfffffdfffff9fffbfffff7g31/ebg60/7g35/7g40/ddfbf99g16/9fffffdg",
  "17/bfefffffcg16/ddfffffffeffffffff747fffff5ffffffffcffdffdff7g20/dfcfffffddfffffcffffe",
  "efff74fffffffffdfefffffffffcffcg10/cdffdf55g40/6g16/7eg22/7777fdffdg11/bffffdbffffffff",
  "bffdbg27/eg17/eeg16/efffffffbg19/ddddg14/dg29/dfddfffffcg22/eg12/eg14/dg11/dg23/dg11/d",
  "g29/dg351/ag15/dcg28/efffffddg41/dg10/73ffff73g11/eeffffbg22/7g13/7g47/eg13/dddfbg26/d",
  "ffffffdfbg33/dfbfcffbfffffffffdfffffdg89/dg12/d1g14/bffceg19/b7fffff7dg17/effff7eg21/b",
  "fffeg26/dffeg32/ddg11/eg17/7ffffddg24/7g14/bbg16/bg20/bffb3fffff7g16/bbffbg17/ag19/bg3",
  "3/bfffffffeg167/bg29/dg14/dffff7fffff7g11/7fffbfffffdffdg122/9fdfffffffffbfffbfbbf3g20",
  "/dddg22/7dg15/b3d1g16/7g21/ddf77g19/d5fffffdfdfffffd7ffffffff76fffffffffdfff7fff777fdf",
  "fff"]

/-- Packed bitset 10 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask10 : Nat := sunMask% [
  "ffffffff5ffffd9g10/9fffffd9g22/dfff7f99ffbfffff6g31/bbffeg34/7g38/eg23/eff7g27/dffefbd",
  "ffbf99g16/9g23/bg23/9dffbfffffeffffffff7g16/dffdffdg23/dfffffdffdg26/dffdffffffffdffdg",
  "123/9g10/9ffdbg25/ddffffbffbbffffaefeffeg17/effafffag19/ddg16/dg29/dg35/ddg22/dfff7ff7",
  "ffffdg23/d7g10/dfffffffff7g19/dfffffdfff7g341/ag10/efffffeffbg17/bfffffffffeg43/bg32/e",
  "ag41/6g47/eg11/efddffbg25/edffffffffbg31/cfffag14/7g50/7g11/7g29/7g17/bffffffff7f47fff",
  "fceg20/7fffff7g16/eff7g21/3f9ffffffeg11/bfbdfffffdffff9dffag19/bg11/b9ffffffffefag17/d",
  "g11/bg24/7f77fffffffbbg37/bffb7g22/bbf3bg17/ag47/efffffbg175/bg29/dg41/bfffffdffdg122/",
  "dffffffdff7fddfdbffbf3g39/3f7g21/3f3g115/"]

/-- Packed bitset 11 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask11 : Nat := sunMask% [
  "ffffffff5ffffd9g16/bbg20/7fdfffff9fffbfffff6g31/cbg137/5ff7f9bg16/bfff7fdg41/bbffbg14/",
  "7ffeffff5ffffffffdffdffdff7g20/dffffffffdffffffeg19/dff4ffffffffcffcg17/5ffffffffd5fdf",
  "fddff7g62/7ff7ffffdg18/bg14/dg28/ddfdg32/bfffbg112/efffffffff7ffbf9fffbfffffffdg23/b3g",
  "10/9bffbg31/bg345/afdg11/cffcefbg32/5g29/cffffffffbffdg17/33g11/6g34/7g51/dg46/ddfffff",
  "7ffbg28/57fffff3fcg12/5fffffdg10/dfff7g23/7ffffffff7ffffffff7g32/dg11/dffbg16/4eg19/b7",
  "ff6ffdg46/bdg16/dg11/ddffeg23/effffffffdffffffffeg19/dffffffdffffddg122/afffffbfffffff",
  "efffffbg21/eg11/bg31/bfffbg131/3g31/bfffffdg39/7fbfff3fdffdg325/"]

/-- Packed bitset 12 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask12 : Nat := sunMask% [
  "ffffffff5fd7fd9fffffffdffddfeefd9g16/dffdefd7ff7f91ffbfffff6g31/bbffeg10/cff9g14/effff",
  "f7g14/9fffffdff5fffff7ffffffffag20/7ff8ff6ff9ffdg12/affffffffdffeffdffff9g17/9fffag19/",
  "bfffeg19/ddffaffbffeffffffff7f7afbbg16/bbg22/efffefbbffbfffffffb3f7g14/eff7ffffffffaff",
  "efffffffffdfcefd5fffff7feffffffffd5g25/7eff7g11/7f7g21/5f4efdffdg11/aeff9g10/cdfdg27/d",
  "fdff99f9bffffaefeffeeg13/effeff8ff9ag19/d9ffbg13/dg29/dg12/bg16/efffffc9fffffbg11/7ffe",
  "fffff7ff7ffffdfffeg26/7ffffdfffffffffeff7ff6g19/dg345/3g10/d7feffeefbg17/afff2fefffeff",
  "fffffeffe7g28/c7fbg14/37ffbfffffffeeffffeeg22/7g11/7fffffe6g44/5fd6g11/6fddfdfff1f3g20",
  "/c5f5fff3f1bfefff6feg17/efffffc3ffag14/5ff7ffdff7fffffffdg27/7fffff7ff7ffffffff7g25/df",
  "ff7ffdg11/df33ff9ff3ffff46ffdfceffdf7g14/e9ffaffdff6ffbf9bfffffffeff6eg19/e9f0fffff8ef",
  "fffffff5ff7ffdfffff5ffffddffeg19/cfff6fe7ff6ff5ffffffffefe7g43/efffffffff7f66fffffffb3",
  "f3g18/effffffff7ffffeffaffa7f7g14/effeffbbf3bfabfaeg11/afffffbg14/bg26/effbffbfffffeff",
  "fffeg23/effbg128/7fffff7g29/7fdffdg38/bfffffdffdg122/d9fffffdff7fddfdfff3f3g15/7f77fff",
  "ffffd1f1bffffffff3f7g17/7fff3f3ffdg36/7g17/7ffffd7ffffd7g40/dffff"]

/-- Packed bitset 13 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask13 : Nat := sunMask% [
  "g26/dfefffbg29/bg41/bg106/9g24/dfffffdffff9g65/ddg64/eg35/eg293/dg35/dffffffbg28/dg71/",
  "dg359/effeg26/eg11/effeg29/eg170/eg35/efffffcg140/efffffefffdg17/dg25/eg21/dg208/eg12/",
  "bg65/bg41/bg214/dg146/bg29/bg151/"]

/-- Packed bitset 14 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask14 : Nat := sunMask% [
  "ffffffff5fffff9fffffffdfffffefff9g23/7fffff1g41/bg37/7g38/ag23/aff6g27/dfffffdffff9g41",
  "/bg24/dg17/7g22/bg29/bg11/bg156/9g10/dffdg27/dffffbffbfffffaffeffeg14/effeffeg71/dg12/",
  "bg16/efffffe9fffffbg23/7ffffdg35/dg398/effbg68/dffbg26/efffffeg35/7g51/dg16/ddfffffbfb",
  "g20/edfffffffbg26/efffffebg17/7g121/4fffffcg21/bg22/eff6g21/bf0g15/dfffffdfffffdffffdd",
  "g35/dg65/7f6ffffffffb3g29/7ffffeffaffa7g16/effeffbbf3ffabfag33/bg29/bg41/bg166/dg41/bf",
  "ffffdffdg122/ddfffffdffffddfdfff7f3g15/7g23/7f7g17/7fff7f3g115/"]

/-- Packed bitset 15 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask15 : Nat := sunMask% [
  "ffffffff7g19/efffbg29/bg41/bg37/7g38/bg26/7g27/dfffffdffff9g17/bg23/bg24/dfffffbg388/d",
  "g29/eg12/bg23/7g53/7g385/eg212/ddfffffdg83/7g346/bbg58/eg12/bg35/bg29/bg41/bg214/dg144",
  "/7f3g15/7f7g11/bfffffffff7f7g21/7f7g62/dg47/dffff"]

/-- Packed bitset 16 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask16 : Nat := sunMask% [
  "g13/d9g10/ddffffdbg22/dfffff9bffbg37/bbg58/dg47/9ffdg21/dfffffdffff9g21/bg43/ddg64/eg3",
  "5/eg29/ddg16/ddg73/dg140/dg29/dg42/bg28/dg35/dg35/dg356/dffeffeffbg23/eg14/eg29/dffbg2",
  "6/efffffeg134/cdg34/efffffcg24/dg10/dg71/dffffffdg17/dffbffffcfffffcg21/9ffbffdg19/eg2",
  "3/dg21/dfffffdffffddg35/dg67/efffffffffbg58/effeffffffffabfbg18/bg44/bffbg38/bg166/dg4",
  "7/dg126/bg17/bfbg27/bfbfffffffffbg141/"]

/-- Packed bitset 17 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask17 : Nat := sunMask% [
  "g13/ddffdfddffffcdffff9bffdff9ff9g13/dfffdf9fff9g37/cbff9g31/dg27/dg31/dg11/dfffdg20/d",
  "fffffdfffffffbfff9g14/bg16/bg21/9g32/dfffffffdfffdfdfffdfffffdg13/dffedfffffdffffeg20/",
  "dffeffdfffffdg17/ddg10/ddffffddffdg22/eg38/ddffdffdffdg17/9fdfffdfffffff9dffff9bff9g13",
  "/ddffff9dff9g25/bbg26/bfbbfbbg13/bffbffbbffbg20/bfbfffffeg20/abfefffffffffbfbbg11/bf9f",
  "ff9fdfffffdfffdfffffffbfff9ffffffffbffbfdfffdf9bff9g26/bffffdfffdg343/9dffffcdffffcffe",
  "ffbfffffbdg19/eff9dfffffffeg20/9dfeffddffffadg14/bfbffbbfefffffeg11/bg65/abfbg15/bffbg",
  "14/bfbfffdffbg13/ddffffffffbg25/c9g10/cg21/dfffffffdfffdffffffffdffdg49/dfffffdfffdffd",
  "ffdg11/bg11/dffffedg26/dffdg10/eg33/9ff9g13/ddffdfcdffffddffdfffffffddffdg20/dffdg31/d",
  "dffdfddffdg14/bfbbfefffffedfffff9ffffbg15/bffdfeffffffbffffag20/a9fefffdffffa9fbg18/bf",
  "efffffefffffbbffffbbffbg11/bffffffffbffbg37/ebg128/9fdg17/dg15/bfdfffdfbfff9g37/dfffdg",
  "324/"]

/-- Packed bitset 18 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask18 : Nat := sunMask% [
  "g26/dffffbg29/bfffdg101/dg82/bg18/bg16/bg95/eg75/dffffddg25/eg38/ddffdg145/bg74/bg26/d",
  "g29/dfffdf9fff9g31/dg365/bg59/bffffffdg115/bg57/dg76/dg71/dg33/dfffffdg26/dffdg110/dff",
  "dg32/dffdg38/dg20/bffffeg35/efffdfffffffbg282/bg366/"]

/-- Packed bitset 19 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask19 : Nat := sunMask% [
  "g13/ddffdfddfffffdffffbbg28/9fff9g38/bg137/dg98/dfffffffdfffdfdg23/dfffdfffffdg25/dffe",
  "ffdg23/dg11/ddffffddg92/9g14/dg28/9dg28/bg29/bbfbbg13/bffbg69/bfbg14/9fffbfffffffdfffd",
  "g20/bffffdfffdf9bff9g31/dg347/9dffffcdffffcfffffbg93/bfeg84/bg37/bg21/dffffffffbg59/df",
  "ffffffdg65/dfffffdg33/dfffffdg26/dffdg61/dfffffeg42/dffdg31/ddg136/efffffefffffbbg29/b",
  "g41/bg128/bg414/"]

/-- Packed bitset 20 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask20 : Nat := sunMask% [
  "g26/dffffbbg26/dfbfff9g37/ebffdg128/dfffffdfffffffbg35/bg66/dfdfffdg19/dfffdfffffdffff",
  "eg32/dg35/ddffdg68/dffdg139/bg32/bfffffeg33/bfbg26/dg33/dfdfffdg31/dg354/dffffeffeffbg",
  "38/eg23/efffdffffbdg106/ebfbg56/ddg46/cg29/dfffdg67/dfffdffdffdg23/dffffedg26/dffdg10/",
  "eg57/dg41/dg35/dffdfddg28/effffffbg58/effeffffffffabfbg63/bffbg38/bg166/dfffdfffff9g37",
  "/dfffdg324/"]

/-- Packed bitset 21 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask21 : Nat := sunMask% [
  "g26/dffffbffffffdff9g23/9g184/bg18/bg16/bg62/dfffdfdfffffffffdg16/effffffdg28/effdg35/",
  "ddffffddg25/eg38/ddg28/dfffdfffffff9dffffffff9g19/ddg28/bg47/bffbffffffbg64/bbg25/dg15",
  "/9g19/dfff9g31/dg353/cdffffdfffffbg29/ddg28/bfffffddg28/efffffeg116/bfffdg94/dg71/dg33",
  "/dfffffdg77/bg19/eg42/dffdg31/ddg62/bffffeg47/bg282/bg366/"]

/-- Packed bitset 22 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask22 : Nat := sunMask% [
  "ffffff34182a1f082f1f0902144803b8889a3fab22900a06111f0f104a0f9208121f5d1398aa8g13/3048f",
  "2120e0399cf8affffffbeabafffffff3e2f2fbfabaf3faf2g13/373fff366b2fb62f3f3f7f3g19/37ffff3",
  "62faf372f6fffffffbeaaea322a6f3a2b22febaab3faaa27aab22323b26ffffff327aafb26a72bfffbbbbf",
  "aag13/3ffaf2723e2377ff66ffffff1c0839940f1fffffff140a1f188a19308919322a3effffff98c89f9f",
  "08b91f5d19bfa89g13/1148f8120c39110f18ffffff14082850081f78090f151d1138ac083089101208f41",
  "10f0f1f480fffffff3f5d13b9a8cg13/d0f8f0322e23f10f00ffffff9db9fdbbbbffdccfcc9c8ac9ffffff",
  "faabeab888cf9dffefb8c8cfbaaafaffffff98a8g14/dcccfcbeaeeb9f8fccffffff76ff6ed4cd4f5ccd44",
  "54cc655ddd7555dd5df5ccf4ffffff54cc4ff4cc547fdd55dcfdcg13/d4dcf456ec4575ff44ffffff777f7",
  "ffbbbbf19191f95199f1f9f1ff1991f55fd5f111f9f11f99f911d1fff5f1f99b99g13/115dff775ddf9f1f",
  "1fffffff14486d10484f1849f47e7b6f18c84410cd441f4a44115f4f12484f9848541f7f57bce8cg13/544",
  "ef5134d55114ff4ffffff544cfd1908ffdc4df51f88f19888f990f9f1142cf5118g10/008f51f5df198a8g",
  "14/9ac8f9122cf1556ff5g114/befaaaffffff3aff2ebef89b3afa2afaf90b70f80effffff32f90ff0f81e",
  "3ffd5g19/baf8faffffff31ff0bffffff1408a899888fdecfcc745cc51988801889a01199d5ffffff10488",
  "f9908911f5f91f8a88g13/1048f0124e81531f91ffffff5d5d7f391d1f1939119d9999ffffff39d911ffff",
  "ff1fff1f19591f9919111f5d1fddfddg19/9f1d31991f11ffffff9cc8aff8c88f9cc98f9ecc8ff8cfafbae",
  "faf98c88f99ff8f98c88f98c9bfbfdd9f98e89g20/bdd9fdbcf8ffffffff40cfed44c4f9f199d940a0dg12",
  "/d44fcc910f0f9048ffffffff9f5d1d9fac8g13/9048fcb20c8d914f0cffffff1f1d3dbffeaf3f2fa69f8e",
  "9d1f8c861fcd041f8c043f3fffff4c0f9f0c9fff5d15fffc8g15/4cf41f1d151f1f95ffffff140a28901a0",
  "f380b00140a811c8a00308b00911b1ff10f0f105a0f900f109fff99b8afag13/104af0320e01f75f55ffff",
  "fffe6a2af2fa2fffffff3e6a2b3aee2bffffff33fa2e337f2fb2fe2fb26a3a3f7f3fbaebag19/b26e2f337",
  "f3bffffff540e38504c2fd8afa8540caf588c64508f20504c34532f2ff14c2fd00c305f5fb1dfaeag13/50",
  "4ff4520cf1d10f20ffffff150ebaffffff192f8a372ee3198e8231cf82ffffff110f8f11ceaf930ef33fff",
  "b399ae8g14/94ff21f0e83151fcfffffff34593c31081f1c09f4f40c1518891450f91410081c754f5f9048",
  "1f98889cffffff99bd9g13/10f8f4928c15118f14ffffff94f82f5418ff3a7b22345841189812ffffff109",
  "804111f0f14582f9218101f5d9f9cb88g13/1058f0321f01g12/1c0928ffffff1989003eab2f3abb221889",
  "0f7c4f441d0fff1a490ffa2b325ffd91d8e98g13/1849ff7eef67191f00"]

/-- Packed bitset 23 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask23 : Nat := sunMask% [
  "ffffff14182a1f082f1f090214080398889a3fab22100a06111f0f104a0f9208121f5d1398aa8g13/1048f",
  "2120e03998f8affffffbeabafffffff3e2f2fbfabaf3fab2g13/373fff366b2fb62f3f3f7f3g19/377bff3",
  "62f2f372f2fffffffbeaaaa322a2f3a2b22bebaab3faa2232ab22323b26ffffff327a2fb22a32bfffbbbbf",
  "aag13/3ffaf2323e2377ff66ffffff140839100f1fffffff140a1f188a19108919322a3effffff98c89f9f",
  "08391f5d199fa89g13/1148f8120c39110f18ffffff14082810081f18090f15191118a8001089101008f41",
  "10f0f1f480fffffff1f5d1399a88g13/10f8f0322e23f10f00ffffff9db9f9bbbbffdccfcc9c8ac9ffffff",
  "baabea9888cf99ffef98c8cfbaaafaffffff98a8g14/dcccfcbaaeeb9f8fc8ffffff76ff6e54cd4f5ccd44",
  "54cc655ddd7555dd55f5ccf4ffffff54cc4ff4cc545fdd55dcfdcg13/54dcf456ec4555ff44ffffff777f7",
  "ffbbbbf19191f15191f1f9f1ff1991f55fd5f111f1f11f91f91191fff5f1f99b99g13/1159ff575d5f1f1f",
  "1fffffff14486d10484f1849f4367b6f18c84410c9441f4a44115f4f12484f9048541f7f5798e8cg13/544",
  "ef5134d55114ff4ffffff544cfd1108ff5c4df51f08f19888f910f9f11028f5110g10/008f11f5df198a8g",
  "14/9ac8f9122cf1556ff5g114/befaaaffffff3afb2abcf89b3afa2af0f90b30f80effffff32f90fb0f81a",
  "3ffd1bg18/baf8faffffff31ff0bffffff1408a899888fdccfcc545cc51988801089a0111995ffffff1048",
  "8f9108911f5f91f8a88g13/1048f0120e81131f91ffffff5d5d7f19191f1939119d9999ffffff199911fff",
  "fff1fff1f19591f9919111f5d1fddfddg19/1f1d31191f11ffffff9cc8aff8c88f98c98f9cc88ff8cfafba",
  "efaf98c88f99ff8f98c88f98c9bf9fdd9f98e89g20/bdd9f9bcf8ffffffff408fed44c4f9f191d940a0dg1",
  "2/d44f4c910f0f9048ffffffff9f5d1d9fa88g13/9048fc920c0d910f0cffffff1f1d3dbffeaf3f2f269f8",
  "e9d1f8c061f8d041f0c043f3fffff4c0f9f0c1fff5d15fffc8g15/4cf41f1d151f1f15ffffff140a28101a",
  "0f180b00140a01188a00108b00111b1ff10f0f105a0f900f109fff9998afag13/104af0120e01f75f55fff",
  "ffff66a2af2fa2fffffff366a2b3aea2bffffff33fa2e337f2f32fa2fb26a3a3f7f3fbaebag19/326e2f33",
  "7f3bffffff540e38500c2fd8afa8540c2f588c20508f20500c34532f2ff14c2fd00c305f5f31dfaeag13/5",
  "04ff0520cf1510f20ffffff150ebaffffff192f82372ea3198e82118f82ffffff110f8f114eaf930ef33ff",
  "fb399ae8g14/14ff21f0e83111f8fffffff14193c11081f1809f4f4081518891410f914100814554f5f104",
  "81f98889cffffff99b99g13/10f8f4120c15110f14ffffff14f82f1018ff3a3b22141801189812ffffff10",
  "1804111f0f10582f9218101f5d1f98b88g13/1058f0121f01g12/1c0928ffffff1909003e2b2f3abb22188",
  "90f5c4f44190fff1a490fba2b321ffd1198a98g13/1849ff7e6f67191f00"]

/-- Packed bitset 24 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask24 : Nat := sunMask% [
  "ffffffbefefabf9dffbf9ffbbcfffffc9cfeg13/99fffbfdffffabcfbbfddfbb8beg14/bbfefafb9ffbbbf",
  "ffeffffffbeg10/bfbfefffffffffbfeg15/bfffbffffffebg34/effffbfbfefffffffbeffffbbbffffabf",
  "faffbffbbfbeg20/bafffffffefbbffffbfbfeg17/efefefefffffffeffffffbfdcbbbfdfbfffffffbedf9",
  "fbbdfbg28/cbbbffddbbffcbg14/bfefafefcbbbfdf9effffffbcdfbafbffbffaffafbddf9bbaffaeg12/b",
  "9ffffbfdfffffffffbfdf9bbbg23/affbbf9df9fffffffbffdg18/dbg18/bfffefbbfffffffeffffffffbb",
  "fcg17/efefffffbbfffcefffffffeffffffddfffeffeffcffeffdddg27/cfcdfffdddffdfdg15/dfefffff",
  "cg21/bbfbfffdfffbf9fbfffdg15/bb9fbfbbfffffb9fbfffdfffbbg16/bbg22/bfdcffbfffffffdffefff",
  "fefffdcfeg12/bfdfcg11/dfbfffdfbffcg22/dddg14/cfcfffffffffdg11/dfcg27/cfcffbffdfff8g16/",
  "bbfefffafefffdg118/bffefaffffffbfffeebfff9fbffebeg18/bffffffffcdfffffdg19/bffeffffffff",
  "bfffdffffffffefefebg12/effefbffeaeg18/beffffffffbfbffffbffffbg16/efafffebbg13/dddffffd",
  "dfff9bfbbbd9fdg23/9fb9dffff9bd9bbfdd9ffdfdg22/9dbbb99f9fffffffbcdebg14/edfdg19/b9ff9fb",
  "8fffff8dfbfbfff9ff9ffbg20/bff9fffdf9ffffffffcdcfeffddffffbfbffdff8g20/bffaff9dg17/bcbg",
  "14/9fefffffffff9dffeg12/bfffffbffffebf9fffbf9cg14/bg13/9cffffddfffffcg22/9dffbfdg15/bb",
  "bfbfbbfffbffffffbg18/bbfbg11/bbbfffbbbbbg15/bbfffbfbbg16/effbafbffbfffffffbfffefbbg16/",
  "bbffaffefffffaffbbbfffbfffffag20/affbffbffbffffffffcdeffffddfffdfffefcfffffcfcfeg19/dd",
  "ffffcdcffffdffffffeg19/efffefffddg10/dffbaffffffb9ffbabfbfebbdbeag13/bf9fffbdfffffb9ef",
  "fbfffbbf9beag14/9fffaff9e9ffdffcffffffffdddffbb9dbfbc9ffefcdf9fbdfdbeg13/ddfdfb9dffff8",
  "9d9ffffffff9bdbg13/b9ffffff9d9fff9ffeg15/dfffbffbffffffbfb9fbg20/ddg11/dd9ffdbdbg14/df",
  "ffffbbf9bg13/cfffeg13/effefffffeg20/efffffeffffffffdffcg23/efffffdffdf"]

/-- Packed bitset 25 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask25 : Nat := sunMask% [
  "g14/9g16/c9ffeg13/99fffffdg11/dffff8bg22/b9ffffbfffeg34/eg102/bffbg22/eg17/bfeg19/eg11",
  "/effffffffdfbbffdfbfffffffffdf9fffdfbg29/bbffffdfffffbg18/bffffbbffdf9g57/dg46/ddfdg29",
  "/dbg45/cg17/efefffffbg20/ddfffffffffcffeffddg28/dfddfffdddffdfdg17/eg27/bbg11/dfffffdg",
  "16/b9g10/b9fffffdffffbg17/bg48/dg17/dg13/dfffffdffffdg257/efag16/9fffffbeg27/ddfffffdg",
  "22/eg12/dg29/efffffaeg86/ddfffffffffddg29/dffff9bdbbffddbg28/dfbf9ffbfffffffffdg17/dg3",
  "4/dg11/dg30/dg11/dcfeffddg12/8g20/bffffffdg17/bcbg14/bg11/bdffeg26/dfffffdg30/dffffdff",
  "ffffcg22/ddffffdg121/bafbffbg14/bg23/effffffffbg11/eg20/affbffbffbfffffffffdeffffddfff",
  "ffffffdfffffffffeg19/ddffffdddffffdffffffeg27/ddg13/bg44/dffffffbg10/dbfbg14/bffffffff",
  "bffdffdg10/dfffbbdfffffffffcfffffdg17/dg11/dbdfffffffff9bdg15/9ffffffbdg23/dg13/bfb9fb",
  "g20/ddg16/dbdbg20/bbf9g32/effffffffeg20/eg14/dg26/efffffdffdf"]

/-- Packed bitset 26 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask26 : Nat := sunMask% [
  "g14/9g16/dbg16/9bfffffdg11/ddfffbbg16/bfffbfbfffffbg38/eg15/bg70/bbg11/bfffffbeg21/eg1",
  "7/bfeg21/efefffffffeg10/bbffdg13/bfffdfbg29/bbffffdg29/bfffdf9g11/bg14/ddfdfffffag14/d",
  "ffffffdg46/ddf9g29/dg46/eg17/efeg10/ceg25/effeg64/eg27/bbg13/bfffdg16/bffbfffffffff9fb",
  "fffdffffbg17/bg49/eg18/cg11/dfffffdffffeg24/dg38/dg29/dfdg39/dg121/efag16/9fffffbg28/d",
  "ffffffdg22/eg23/eg15/effefffffaeg19/effffffffbg11/bg16/efefffebg32/dg35/9fdfbg33/dfff9",
  "g29/edg22/dfffffcfffffddg10/bg30/dg12/efeg16/ag20/bffag21/bebg16/efffffffffbg30/dfffff",
  "dg30/dffffddg29/dffffdg121/bbg52/bg35/bg16/eg15/cfffffcfeg21/dfffffffdg11/eg23/efffdg1",
  "4/bg21/bebg15/bg11/bg10/bbeg15/bfffffffebfffffeg14/b9g11/df9fffffbg17/dffffffffb9f9fff",
  "fffffbbfbg27/9ffeg31/b9fbg20/ddg11/dddfffbfbg20/bffbg115/"]

/-- Packed bitset 27 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask27 : Nat := sunMask% [
  "fffffffeffffff9fffff9ffbfcfffffc9g17/9fffffdg11/dffffabg16/bfffefbfffffbfffefffffffeg2",
  "6/eg15/bg46/eg23/bbfffffbffbffffffffbeg29/efffffffffbfeg19/eg11/eg10/bbffdg13/bfffdfbg",
  "29/bbffffdfffffbg18/effffbfffdf9g57/dg11/dfdg33/dfdg53/eg10/efffffffffbfeg17/efeg11/ef",
  "ffffffeffffffddfffffffffcfffffdddg27/dfddfffdfdg20/dfffffffdg21/bbfbfffffffffdfbfffdg1",
  "6/bffbffffffffbdfbfffdffffbg17/bg49/dg18/dg11/dfffffdg28/ddg232/efeg10/efffff9fffffbg2",
  "8/cffffffdg22/eg21/efefeg13/effefffffag20/eg20/bg16/efeffffbg21/ddffffbffbfddg25/bg10/",
  "dbbffddg29/dfff99fbg29/dg20/dff9ffdfffffdffffffffdffbffbg20/bff9fffdfdffffffffefefefff",
  "fffffbfbfffffag20/bffag21/bebg16/efffffffffbfffeg26/dfffffdcg29/cffffdg30/dffffdg118/e",
  "ffbafbg14/eg23/effefffffaffbg32/efffffbffbg10/efffffdfffffffffdfffffffcg21/dfffffdfcg3",
  "1/efffefffdg14/bg44/dffffffdg10/bbfbg14/bffffffff9ffdffdg14/b9fffff9fffffdffffffdg16/d",
  "g10/eddfffffffffbbg16/bfffffffdffff9g18/dffffffbffffffffb9fbg62/bffbg77/dg37/"]

/-- Packed bitset 28 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask28 : Nat := sunMask% [
  "fffffffffefaff9g16/c9ffeg13/9bfffffdffffffdffffddfff8beg15/bfefafbfffffbg38/eg71/eg33/",
  "bg22/bg17/bfeg17/eg22/dfbbffdg17/dfbg29/bbffffdg29/bfffdf9g11/bbfbg12/dfdffaffag14/bff",
  "ffffdg16/bg23/bfffffbdf9g29/dg26/bg17/bfeg17/efeg10/dg26/effeg64/eg46/dg16/bfffffbffff",
  "ff9fffffdffffbg17/bg80/dfffffdffffdg24/dg16/eg21/dg29/dfdfffffdfffeg17/bg11/dg121/efag",
  "16/9fffffbg28/ddfffffdg22/eg12/dg26/effefffffaeg28/bg28/efeg21/dg15/dffdg26/9fffff9fdd",
  "bfffddffdfdg23/dfff9ffdfffffffffdg16/edg22/9fffffdffffffdg10/9g23/bffffffdg17/dg13/ag2",
  "0/bffffffdg17/bcbg26/bdg29/dfffff9g29/9dffffdg30/dffffdg121/bbg52/bbg34/bg15/deffffdg1",
  "0/dg29/dfffffdddffffdffffffeg42/bbg38/bg10/bbg10/bbg16/bfffbffffbg20/bbg10/effffffffbe",
  "g26/bfbffffffffbbfbg62/b9fbg20/ddg16/dbdbg20/bff9g115/"]

/-- Packed bitset 29 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask29 : Nat := sunMask% [
  "g134/bfag21/bfffffffeg41/efffbfeg14/ebeeffffffffebfafffbefbfffffffebfeffffffffeffeffff",
  "efefffffffbfeag20/efeeg21/dg17/9ffbffdfdfffbg17/dffbffffdg21/dg11/bfdeg11/efeg11/ddfdf",
  "fcbfbaffdfdffffffffdbf8fffdg17/bg16/dfffffefffffdbf9g26/effeg17/dffffffffeffeffeg11/eg",
  "17/efefeg10/ceg16/eg41/eg63/bg13/9fffdfbg23/dfffdf9ffffffffbffbg23/dg20/efdeffffffffef",
  "feg17/dfffffcffefffffbffdfffffdg29/dg16/effff9dg10/9ffffedefffffffffefcg15/edeffffffff",
  "feg19/dg150/9ffbffbffffdfffdfd8g11/dff9fdffffffdg22/dg23/effffdg10/cdfcff9febaffddg15/",
  "edfcffbfebffffffffafeag14/8dcfefbfe8ffbdg17/ddfffffffffd9fdfffffffffddg12/dffffffffddd",
  "dg34/dfff99fdg16/eg10/dg35/dg12/eg28/dg16/efeefffffffffbfag20/bbfbffeg18/bebg16/efeg27",
  "/eefffffffffdfffffdfffffddffffdfefffffffffdfeffffdg35/dffffdg17/bg11/9f9fffffbbffffdff",
  "dbf9fffbfbg11/dfffffdfffbfbg14/ddg11/dfdg10/efefefeeg11/effaffbg10/eaffbffag11/bg34/ea",
  "g16/efffeg17/cfeg11/cg17/dg11/eg23/efffdg35/bbebag13/bbfffffffeffffefbfffffffbbeg15/bf",
  "ffefffebfffffeg15/9g11/df9fff9ffeffffdg11/dfffffffffdf9effffffffbfbg18/eg10/9eg14/9dg1",
  "5/b9g23/dfffffddfbffffdfffbg17/ddg122/"]

/-- Packed bitset 30 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask30 : Nat := sunMask% [
  "g134/bg23/bg70/ebg11/bfffffbefffffffffeg11/efffffffefffffffffbfeg21/efeg22/dg17/dg32/b",
  "g26/dg41/dg29/dg144/efeg11/eg122/bg17/dg29/dg179/9fffffdg29/dg30/dg215/dg23/effffdg10/",
  "ddg29/dg42/eg33/dg35/dfdg35/dfff9g66/dg12/eg28/dg16/eg12/bg22/bg24/beg17/efeg38/dfffff",
  "dg23/dffffffdg35/dffffdg142/bg85/efffeg49/dg11/eg23/efffdg36/bg17/bg23/bg47/dg11/dg35/",
  "dg11/bg32/eg31/b9g23/dg17/bg17/ddg122/"]

/-- Packed bitset 31 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask31 : Nat := sunMask% [
  "g158/bg71/bg29/bg28/bg48/dg29/bg20/bg74/bg17/bg23/bg263/bg17/dg136/bg78/dg60/dg167/dg1",
  "7/dg29/dg45/9g29/bg11/bg133/dfffbg161/bg24/bg65/dg11/dg18/dg35/dg147/bg17/bg103/dg17/d",
  "g76/bg17/bg23/bg107/bg64/b9g30/dfbffffffffbg17/ddg122/"]

/-- Packed bitset 32 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask32 : Nat := sunMask% [
  "g158/bg71/bg17/bg11/bg28/bg48/dg17/9g11/bg17/dffbg26/dg71/dg281/bg17/dg29/dg60/dg107/d",
  "g16/dg29/dg30/dg215/dg39/dg35/bg11/bg48/ddfffffffffddg34/dfdg35/dfffbbg65/dg41/dg52/bg",
  "84/dfffffdg23/dffffffdg35/dg52/bfffffbg40/dg187/dg39/dg36/bg17/bg71/dg11/dg96/dg15/b9g",
  "23/dg35/ddg122/"]

/-- Packed bitset 33 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask33 : Nat := sunMask% [
  "g136/ag21/bg53/bfeg14/ebg10/effffffbeg21/eg17/bfeg21/efeg22/dg17/9ffbffdg65/bg16/eg36/",
  "bfeg44/eg38/eg64/efeg10/eeg136/bfffdfbg38/bffbg47/effffffffeg113/efefffffffffeg29/eg19",
  "/dg168/eg46/dg39/dffeff9febeg22/eg40/eaffbdg102/dfffbg108/dg16/effeg11/ag20/bbfbg21/be",
  "bg16/efeg28/eg15/dfffffdg60/dg150/bg17/bg47/bg20/eg61/eg23/eg40/bebag14/bfffffffeg15/b",
  "eg19/efffebfffffeg29/bfff9ffeg38/bfbg18/eg10/beg31/b9g41/bg17/ddg122/"]

/-- Packed bitset 34 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask34 : Nat := sunMask% [
  "g14/9fffff9ffbfddffffdbg11/9g11/dg11/dffffbbg16/9dffffbfffffbg12/eg17/bfffffefeg15/bff",
  "ffeeffffeeg34/eg18/eefffbbfffffafbbffbfafffaeefffffffffbfag15/eefffffffffbfeag29/eefff",
  "fffffefbbffdg11/efbfffdfbfffffffffeg17/cfbbffdfdfffeg17/cffeffffbfffdf9efffffffffebfff",
  "dfffff9f8fffdfdfffbeag10/effffbf9fffdfdfffffffffdfdfffbg18/cfffffebfffbf9g50/dffeffdff",
  "dffefefbfffffffefeg17/efeg10/eeg14/ddfffffffffccfeffdddg27/ccedfffdfdg20/dfcfffffddffd",
  "ffcg14/bbfbg11/9fff9fbg10/dfffbffbfffffdffbdf9fffdfdg28/ddfffff9g10/eg15/effeffdfcg15/",
  "dffcffefffffdffdfffffdffefeg17/effffffdg21/9dg10/bffffdddg11/dg15/dddg28/ddfffbfffffdg",
  "122/bag10/efffff9fffffag10/dag11/dg11/dg22/dg23/efafb9g10/cdfcfff9fafffffffffdg10/ccfd",
  "ffddfdfffffffffaeag15/cefefafeg21/bddbfffbfbbfd9fbg23/bffffffff9fdbbg33/dfff99fbg10/eg",
  "12/cffeffcg20/dff8ffdfffffcddffffffdffbfeg28/dfcfffffffffeffeffffffffbfbffeffag14/effe",
  "ffbffbg21/aebg16/efeffffffffefeeg26/cfffffdg11/cg11/cffffffcffffdg30/dffffdg13/bffffff",
  "fff9fdbfd9fffffdg11/9fbff9bf9g11/9fffffdffbbg16/9fffffbffffffdfdg12/afbg12/efeffaefeg1",
  "1/afffffeffefffffbefbg32/affbffbffbg10/efeg13/efffffcfceffffffffefcfffffffffdfffffffdg",
  "35/efffdffeg11/bg21/bfbg38/bbg16/bffffffffbfffbg13/bffb9dbfff8fffffcf9g15/cdbfffffdfff",
  "cffffbcd9ffffffffbbfbg14/bfdfffbfdfffb8f9eg15/dfffffffbfffffff99g16/bbffffddg11/dfdfff",
  "bg16/bddg122/"]

/-- Packed bitset 35 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask35 : Nat := sunMask% [
  "g14/bfffffbffbfdfffffdbg11/bg28/bg17/9fffffbfffffbg38/eg15/bg10/eg35/eg23/bbfffffbffbf",
  "fbfffffbeg29/efffffffffbfeg31/eg118/bg11/bfffdfdfffffbg21/dg11/dfdg29/bfffff9g53/effff",
  "ffffefefffffffffefeg17/efeg10/eeg14/ddfffffffffcdg34/cdedfffdfdg20/dfffffffdg53/dg16/d",
  "g36/dg17/eg18/effffeg18/cg11/dfffffdffffeg259/eg10/efffff9fffffag10/dg24/dg46/eg15/eff",
  "efffbfag20/eg20/bg16/efffffeg22/ddbfffbffbfd9g25/bg10/dbbg33/dg17/eg12/effeffcg20/dff8",
  "ffffffffcg42/dfcg12/effffffffbfbfffffag20/bffbg22/ebg16/efeg11/eg26/dfffffdg11/dg18/cf",
  "fffdg30/dffffdg23/bffbg25/bbfbg11/bffffffffbg17/bfffffbg21/eg43/eg41/eg19/eg23/cg11/cf",
  "ffffffffdfffffffdg35/efffdg14/bg21/bfbg38/bg17/bffffffffbg17/bffb9fbfffbfffffdfdg15/dd",
  "ffffffdfffffffffdddffffffffbffbg14/bfffffffdffff9ffeg15/dg15/99g16/bbg40/bg124/"]

/-- Packed bitset 36 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask36 : Nat := sunMask% [
  "g158/bg71/bfffffbffbffffffffbg40/bg162/dg35/dg11/dg24/dg136/dg47/dfffffdg53/bg17/dg12/",
  "dg16/dg78/dg15/dg11/dg60/bdg15/dddg11/dg15/ddg29/ddfffffffffdg245/dg29/dg41/bg24/ddfff",
  "fbffbfddg36/dg35/dffffbg52/dg11/dddfffffffffbg30/dg23/bg28/bg84/dfffffdg11/dg11/dfffff",
  "fdffffdg30/dffffdg23/bg28/9bg22/bg17/9fffffbg149/dg13/dfffffffffdfffffffdg39/dg36/bg40",
  "/bg48/9fffffbfffffdg17/dg78/dg15/b9g35/dg22/bddg122/"]

/-- Packed bitset 37 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask37 : Nat := sunMask% [
  "g229/bbfffffbffbffffffffbg11/bg28/bg305/dffdffffffbg57/dg45/ddfdfffdfdg20/dfffffffddff",
  "dffdg46/dg16/dfdfffffdg86/dffdffffffffdffffffffdg281/bg16/dg24/dg50/bg62/bg20/bg24/ddb",
  "fffbffbg28/bg10/dg35/dg57/dff9ffffffffdfdg42/dg21/bfffffffbg20/bffbg23/bg75/dg18/dffff",
  "dg30/dffffdg13/bfffffffffbg28/bbf9g11/9fffffdffbg17/bfffffbg151/dg11/dfffffffffdffffff",
  "fdg39/dg14/bg21/bg40/bg26/bfffbg16/b9fffffbg23/dfffffffdg20/bg17/bfffffbfffffbg19/dg15",
  "/99g16/bbg40/bddg122/"]

/-- Packed bitset 38 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask38 : Nat := sunMask% [
  "g142/eg15/bg70/bbg11/bfffffbeg10/bg18/efffffffffbfeg43/bffdg17/dg32/bffffdg21/dg11/dfd",
  "eg10/bg15/dfdfffffag21/dg43/bfffff9g64/eg29/efeg10/eeg28/eg34/eg29/eg27/bbg13/bfffdfbg",
  "27/dfbfffdg48/eg18/effffeg18/cg11/dfffffdffffeg24/dg21/9g11/bffffddg28/ddg29/ddfffffff",
  "ffdg123/ag16/9fffffbg35/dg22/dg23/effffdg10/cdfcfffdfag20/cdg19/bg15/defefffeg21/bdg10",
  "/d9g25/bffffffffdfdg35/dfff99fbg26/eg23/dfffffdfffffcddfffffffffbfeg28/dg14/eg16/ag20/",
  "bffbg21/bebg16/efeg38/dfffffdg30/cffffdg30/dffffdg47/bffffbbfbg11/9fffffdfffbg16/9ffff",
  "fbffffffdg14/afbg17/bffeg17/effffffffbffbg32/affbg16/eg15/efffffcfefffffffffefefffffff",
  "ffdfffffffdg35/efffdg14/bg21/bfbg38/bbg16/bffffffffbg21/9g11/df9g23/dfffffffffdf9fffff",
  "ffffbfbg27/9f9eg31/b9g22/ddg11/dfdfffbg17/ddg122/"]

/-- Packed bitset 39 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask39 : Nat := sunMask% [
  "fffffffffefeff9g16/89ffefffffffefffef9bffffffeg11/dfffabeg15/bfefefbfffff9dffeffffffff",
  "bfbg15/bfafffffeg15/bfffffffbg45/bfefffffffffbffbfebg10/ebfffffbg22/afeg15/bfeg17/efff",
  "afeg16/9db9ff9g23/dfddg16/dg10/dddg19/bddfffffdbffbbf99ffffffff9fbafeg12/9fdffebf8afff",
  "fdefffffeffbfffffff8g15/bfeg20/effffff9f9bfffffffffdfdg16/cg11/eefffeeffffffffbfcg15/b",
  "g19/efcg10/ccg136/9fff9f9g14/bffbffbff9g14/bbfbg14/bdfffffffdg16/dfdffffeg23/effffeeff",
  "fffcg17/dffffcg19/dffffdg16/efdg19/dfffffffffdfefffffdg19/dfffefdg15/bfdf9fefcfffdfffd",
  "g117/efag16/9fffffbg10/eeefffffffffd8g10/ddg22/cfbg28/effffffffddfcff9ff8cffdfecg15/e8",
  "g32/9defcfbfe8ffbdf9g10/dg15/dffdg11/dg11/dffbffdg16/dg23/dfff9ffdfffffffffdffffeg11/e",
  "dg16/efffff9fffffeg13/dfffafeg21/bfdffffdg16/edfeffffffffd9fag20/9ff9ffbfcg11/dddffbca",
  "g14/dddfdfffffff9dfddffffffffbfbdffffefffffffffdfffff9fafffdfeg16/eg11/dfdg27/dbfff9fb",
  "dg118/bbg16/bffffffbg16/bfffffbg41/bg15/defffeg11/cfffffcdffdffdffdfefeg11/eg13/dfffeg",
  "15/dfffffefeg18/bbg14/bfefffbfbaffffefffffffffbffffffeeg15/beg19/afffebfffffeg12/dffdg",
  "10/e9f9ffb9fbcg16/dg20/bbfbg18/cfeg19/dbg20/b9f9bg33/ddfffbdbg15/ddfdfbff9g115/"]

/-- Packed bitset 40 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask40 : Nat := sunMask% [
  "fffffffffefeff9g16/c9ffeg13/9bg18/dfffabeg15/bfefefbfffff9dg13/bg23/eg71/efffffffffbff",
  "ffebg17/bg22/bg19/eg17/efffbg18/ddb9ffdg23/dfddg49/bdffffffdfffbff99ffffffffdfbbfeg20/",
  "bfffffdg63/df9bg11/dg43/bg17/bg21/dg10/ddg140/9g16/bfffffbg17/bg17/bdg90/cg19/dg21/eg2",
  "1/dg37/dfffeg17/bg11/dg121/efag58/dg22/efbg43/dff9cffdfedg49/ddffcffffdg16/dg30/dg14/b",
  "g19/dg23/dfff9ffdfffffffffdg66/eg28/dg77/bfbg39/bfbdffffeg15/9fafffdfeg28/dfdg27/dbfff",
  "dfbdg118/bbg88/bg15/defffeg17/cfffdffdffdg29/dfffeg174/beg37/bbfbg18/eg43/b9fdg34/ddff",
  "fbdg19/dfbffdg115/"]

/-- Packed bitset 41 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask41 : Nat := sunMask% [
  "g158/bfffffffbg47/eg14/ebg17/bg42/eg21/afeg19/dffdg23/dffdg29/dg32/bff9ffffffffdffffeg",
  "36/bg46/eg21/dg43/bg17/bg174/dfbg20/bffbg14/bbfbg15/dg90/eg75/eg29/eg19/dfdfefefffffff",
  "dg154/eg11/ag10/dg23/dfbg28/eg14/9ffbcffdffdg16/ag33/dffcfbffaffbdg12/dg45/bg19/dg23/d",
  "fff9g73/dfffffeg28/dg52/bffbffbg18/bfbg42/dffffeg15/dfffffdg30/dfdg27/dg168/bg47/bg15/",
  "dffffeg24/dffdg29/dfffeg23/eg43/eg22/eg16/eg19/efffeffffffeg12/dg20/9ffeg38/bfbg18/cg4",
  "3/b9g36/dffffbdg16/ddg122/"]

/-- Packed bitset 42 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask42 : Nat := sunMask% [
  "g116/bg41/bg53/bfefffffffffbffffebg11/bfffffbg22/ag17/bfeg21/efeg16/dffbffdg55/dg21/dg",
  "13/dfffffffffdfbafeg12/dfdffeffbag61/effffffdf9g10/dg18/cg64/efeg10/ceg136/bfffdfbg14/",
  "bffbffbg17/bffbg15/dfffffffdg23/eg35/cg17/dffffcg24/dg16/eg21/dg41/eg19/dfffefefffdg12",
  "3/bg16/9fffffbg35/dg22/dg39/ddfcff9ffbeg56/defefbfe9g16/dg15/dffdg23/dffbg19/dg23/dfff",
  "9ffdg27/dg42/dfffffeg28/dg16/effefffffffffbfag20/bffbffbg18/bebg47/efffffffffdfffffdg3",
  "6/dg29/dffffdg122/bg40/bg47/bg15/defffeg11/cfffffcg43/eg23/eg18/bbg20/bfbag14/bg23/beg",
  "19/afffebfffffeg15/dg11/df9fffffbeg16/dg21/bfbg62/b9g36/ddfffbdg16/ddfffbffdg115/"]

/-- Packed bitset 43 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask43 : Nat := sunMask% [
  "g11/eg19/cfffeg13/dg19/dfffefeg17/efefffffffdg110/eg14/ebg17/bg42/eg21/bg19/dffffdg23/",
  "dfdg17/dg40/dfffbbf9bffffffffdffffeg26/dfffffffffbg25/eg42/dg43/bg17/bg174/bg22/bg17/b",
  "g18/dg90/eg63/dg17/dg23/efdg17/dfffffffffdg123/eg45/d9g11/dg22/dfbg43/9fffcffdffdg16/8",
  "g33/dffcffffdffbff9g10/dg30/dg14/bffdg16/dg23/dfffbg12/dg60/dfffffeg28/dg17/dg34/9ffff",
  "fffdg11/dddffbfbg15/ddfdfffffff9dfddg11/dffffeg15/bfffffdfeg16/eg11/dfdg27/dbfffdfbdg1",
  "43/bg22/bg57/dffffeg17/cdffdffdffdg15/eg13/dfffeg175/eg38/bfbg18/eg21/dg21/b9ffbg33/dd",
  "fffbdg17/dfffbg118/"]

/-- Packed bitset 44 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask44 : Nat := sunMask% [
  "f8ffcff80f42f11f73ff1f53fcff42f80f7fff1f57f00ff3f80f42f55ff7f88ffbf00ffff2af62ffffffff",
  "1f5ff19f42f10f4ffa2fe2f8ffcff88fcaf91773ff1ff3fffffff4446fff1553fffffffb8ccaf44ff6f88c",
  "cbf1155ff22662f00452ff1ddff98eeff00446g13/bfefaffbffbffaffaffaffafbaeffffbffbfbaffafbf",
  "efaffffffffeefffbaefffbeefafbaefaffbffffbaffafbbffbffaffaf9ff9ff91513f11537ff1513f5151",
  "3f1153fff1513f1f5f7fd9513fddfffff9dbbf1155ff33f33f11513ff155ff9ff9bf33733f55f93g109/8f",
  "f8ffaaeaafd9dbbff8d8ffd9d9bffffffff9f9bfffffff88f8afdcffefaaeabff8f8ffaaeaaffffffff9d9",
  "ff98eaaf88ffaffcf8af8ffcffc4547f11573ff05fbf51f5ff0246fff155bf004f3f804f3fffffffd9fdff",
  "2144ff2376fffffffff375ff1f663f014c7f00fc3faff8ffc654ef13533ff3513f42f02ffffffff3f13f02",
  "5f2f82502f46ffef8af9bf0250ff227f2f12582ffb51ff9b702f06506f0ff8ffcfffffccccef777f7ff554",
  "6f4454ff444ffff7777f4c4f6fccccffc4ff6fdcfcff4744ff666f6f54456ff55dff5c64efeeefefccfceg",
  "109/affaffe4446f71533ff1513f60502fa2c2fff3593f20cf2fa0d03f64ff6fa8e9bf2140ff62622f2040",
  "2ff171ff38602faac8bf20f82fbff8ff9f4c2f9f533fff522fff502f1f42ffff533f5f4f3f9f402f5fff6f",
  "ffcfbf1ff0ff3ff2ff3f5c2fff51g10/513f1ff82faffaffa2622f3373fff272af62722ff2f2fff373ff32",
  "6f3fa2622f66ff6feeeefff262ff22622f32622ffbfbfffa6a3f22622fffffffdffbfffffffff9dbbff9df",
  "bfd9dbbfd9dbfff9dfbfd9dfbff9dbbffdfffffbdbbfd9dbg15/9dbffdffbbff9dfbfffffff8ff8ff85f02",
  "ffd733fff702fc7f02fffffffff7b3fffffffc5602fcfffef8ff8bff573ffa7722f8560efff71ffffffff8",
  "5703ff5f82fefffffe6c46f37d3bff2d06f7ff02f22c2fff3ff3fffffffa2ea2f77ff7fffcfbfffffff23e",
  "2af22c0aff3d3ff3ee02ff3d13f2ef82fcfffffcc4f6fdddffffe7fffccdfef4c4ffffd5f7f6c4f7fef4f6",
  "f4cff6feccfff4cffff6e6fef6e6f6fff5fff5d7f7f5d5f7f5dff6faffaffa2622f3f73bff6766fffffff2",
  "26ffffb733f337f3faaebafffffffaeeabf2fe2ff22632fa262fff373ffbaeaaf23e22f22fa2faffaffaaf",
  "2af3ff33ffbf73feaf23f3af6fffbf33f2aff2feef66f6fff6faafaff2af2ff2afa2f2bf22ffff3ff3af22",
  "f6ef6ff3bfb3f9ff8ff9840af1d533ff8d8af585faf3fc2fff9713f5f4f6fba622f5cff6f98c8bf1840ff3",
  "ef22f1ac0aff951ff3cf42ff8402f18f92ffff9fff1f9ff99dbfff159ff515bfff9dbfff5f9ff915ffff77",
  "fff55ffffd9d9ffffffff337bff515ffff159ffbb7bfff159ff11f9ffaff9ffe058ff317bfff8d9ff645cf",
  "f3f5bfff159ff205fffa159ff76ffffecdcff667effa27aff645dfff75dffb8f8ff2858ff20faffbffbffb",
  "f73ffd9dbbff1733f51553f1153ffff713ff15f3fb3737g19/3373bf33733ff151ff19713f33733f33ff3f",
  "cff8ffdf5f3fd1f33fff503fc2507fd042fff1593fc04f3fc0503fe4ff7fe8c8bfc048fffffffff8c9bff1",
  "55ffd8683fe8403fc0f83"]

/-- Packed bitset 45 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask45 : Nat := sunMask% [
  "f8ffcff80f42f11f73ff1f53f4ff42f00f7fff1f57f00ff3f80f42f55ff7f88ffbf00ffff22f62ffffffff",
  "1f5ff19f42f10f4ff22fe2f8ffcff88fcaf11773ff1ff3fffffff4446fff1553fffffffb8ccaf44ff6f88c",
  "cbf1155ff22662f00452ff155ff98eeff00446fffffffbfffffbfefaffbffbffaffaffaffafbaeffffbffb",
  "fbaffafbfefaffffffffeefffbaefffbeefafbaefaffbffffbaffafbbffbffaffaf9ff9ff91513f11537ff",
  "1513f51513f1153fff1513f1f5f7f91513fddfffff9dbbf1155ff33733f11513ff155ff9ff9bf33733f15f",
  "93g109/8ff8ffaaeaaf99dbbff8d8ffd9d9bffffffff9f9bfffffff88f8afdcffefaaeabff8f8ffaaeaaff",
  "ffffff9d9ff98eaaf88ffaffcf8af8ffcffc4547f11573ff05f3f51f5ff0246fff1553f004f3f804f3ffff",
  "fff99fdff2144ff2376fffffffff375ff1f663f01447f00fc3faff8ffc6546f13533ff3513f42f02ffffff",
  "ff3f13f025f2f82502f46ff6f8af9bf0250ff227f2f12502ff351ff1b702f06506f0ff8ffcfffffccccef7",
  "7777ff5546f4454ff444ffff7777f444f6fccccff44ff6fdcfcff4744ff666f6f54456ff555ff5c646feee",
  "fefccfceg109/affaffe4446f31533ff1513f60502f2242fff3513f204f2fa0503f64ff6fa8e9bf2140ff2",
  "2622f20402ff171ff38602faac8bf20f82fbff8ff9f442f1f533fff522f7f502f1f42ffff533f1f4f3f9f4",
  "02f5fff6fffcfbf1ff0ff3ff2ff3f542fff51g10/513f1ff82faffaffa2622f3373fff2722f62722ff2f2f",
  "ff373ff326f3fa2622f66ff6feeeefff262ff22622f32622ffbfbfffa623f22622fffffffdffbfffffffff",
  "9dbbff9dfbfd9dbbfd9dbfff9dfbfd9dfbff9dbbffdfffffbdbbfd9dbg15/9dbffdffbbff9dfbfffffff8f",
  "f8ff85f02fb5733fff702fc7f02ffffffff7733fffffff85602fcfffef8ff8bff573ffa7722f85606fff71",
  "ffffffff85703ff5f82fafffffe6c46f33d33ff2d06f7ff02f22c2fff3ff3fffffffa2e22f77ff7fffcfbf",
  "ffffff23e22f22c02ff3d3ff3ee02ff3d13f26f82fcfffffcc4f6fdddffffe7fffccdfef4c4ffffd5f7f6c",
  "4f7fef4f6f4cff6feccfff4cffff6e6f6f6e6f6fff5fff5d7f7f5d5f7f5dff6faffaffa2622f3f733ff676",
  "6fffffff226ffff3733f337f3faaebafffffffaeeabf2f62ff22632f2262fff373ffbaeaaf23622f22fa2f",
  "affaffaaf22f3ff33ffbf73f6af23f3af6fffbf33f2aff2feef66f6fff6faafaff2af2ff2af22f2bf22fff",
  "f3ff3af22f6ef6ff3bfb3f9ff8ff98402f19533ff8d8af585f2f3f42fff9713f5f4f6fba622f5cff6f98c8",
  "bf1840ff3ef22f1a402ff951ff3cf42ff8402f18f92ffff9fff1f9ff99dbfff159ff515bfff9dbfff5f9ff",
  "115ffff77fff55ffff99d9ffffffff337bff115ffff159ff3b7bfff159ff11f9ffaff9ffa058ff317bfff0",
  "59ff645cff3f5bfff159ff205fffa159ff76ffffecdcff667eff227aff645dfff75dff3878ff2058ff20fa",
  "ffbffbffbf73ff99dbbff1733f51553f1153ffff713ff15f3fb3737g19/33733f33733ff151ff19713f337",
  "33f33ff3fcff8ffdf5f3fd1f33fff503fc2507fd042fff1513fc04f3fc0503fe4ff7fe8c8bfc040fffffff",
  "ff8c9bff155ffd8603fe0403fc0f83"]

/-- Packed bitset 46 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask46 : Nat := sunMask% [
  "ffffffff0fd6ff1ff3ff9fdfffffeaff9g19/ceff5ff7g14/afeeg26/bfeg33/557g14/b9dfff55fffffbd",
  "dff7fffff2266g10/ddffdfffff2266g16/efafffffbffeffffffffafbbg16/bfefag19/bfefeg23/bffbg",
  "227/afeaff9ffbfffffffd9ddbg19/aafcfffcffffbbffbffffeffeefeefffffffffddfffffeffa9ffaffd",
  "g11/e7g21/7b7g27/dfffff6fffff7b7g11/7fff7fffff797ffffbg18/dffff77dfffffceg19/d6d46f76f",
  "fffdffdff7ffeff767fefffffffff55ffdf7fff7ed46g236/ddbfffdddfffffffffbfbg14/bbddffffffff",
  "b9f9ffeffeffeaeag11/dffffecffeeccffb9f9g10/6f2g10/bffffddbf3f5bg14/bf6e2fffff6fffffff7",
  "g19/5bg10/5d7fbffafffffffffa6f6ffb73fffa72fffafeag19/ee66ffeeffeg10/eg17/bffffffffeaee",
  "ag27/dfffd9dfbff9dbg15/bffbffdfffffbdbbg21/dbffdffffff9ffbg14/7f2bfff7b3fffffffeffeag1",
  "9/ef66ffffffefbffbg10/72g10/77ffffffffaf723ffffag10/e66fbff7bffadafffffcefbfdbg14/abee",
  "af7fff7fffdfffffffff2fe2efffffffffdbffffecfffbd17fbff8fffffffffdff7fdddfffff7fffdddg23",
  "/5f7f5dff7ffddfff7fffff7f7g11/dfffdf7g24/afffffffff7f7ffffffff33g17/effeg13/6ffeff66f7",
  "6g16/effb3f3bfabfafffffffffafaaffffbbffbfffffafefffbg17/efefffffffffbfbfffffffffafaeg1",
  "0/bfffffefffefffffbfbfffffffffcfeff9dfbfffcffffd8ffbg25/ddffff99fbfffffffffefag11/9fff",
  "ffcfff8f8g20/dfdffffb7g29/7fffffffffdfd9g22/59fffffffffb7bff99f9g118/73ffdfdbffff7fffd",
  "fddff5f73g16/777g33/75ffff75ff7f73g16/7f3ff9ffbfffdfffffffffd95g15/df5f3fe4fffff9dfbg2",
  "1/5fffdfeffff8cfffdbfff"]

/-- Packed bitset 47 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask47 : Nat := sunMask% [
  "ffffffff3g11/bg11/bg71/bg35/d7g16/9dfffdffffffbdfffffffffbf6g21/bg19/eg39/bfeg21/bfeg2",
  "8/bg227/afffff9g10/dddg21/bag10/bbg24/dg10/bg42/7g27/dg13/7g11/7g10/b7ffffbg23/7g317/d",
  "dg35/dg10/dg30/effffeg18/eg21/bg17/bf6g35/5g11/7fffbg137/dddffff9g29/bdg23/dg10/bg17/7",
  "ffffff7g59/7g11/7g267/bbg17/eg46/bbffffbbg11/ag23/bg17/eg11/bg35/efffffbg11/cffff9dfff",
  "ffdg34/dfffffd9g35/ag24/dfffff7g41/dg23/5g11/7fffdg133/7fffdfdfffff7g17/7g35/7fffff7g3",
  "5/dg11/7g17/5g11/dg23/5g10/efffffffff"]

/-- Packed bitset 48 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask48 : Nat := sunMask% [
  "ffffffff7fffff3g14/bffbg44/eg26/bg53/bg11/bg10/6feeg20/e6f7g16/efffffffbffeffffffffbff",
  "bg42/eg28/bg236/bg31/affcffffffffbfffbfffffffefffeg10/dg27/e7g51/dg11/7g13/7fffffffff7",
  "f7g36/cg21/ef4g11/dff7ffeff7g24/ef76g237/dbfffdddfffffffffbfbg14/bbfdffffffffb9f9ffeff",
  "effefeag11/dffffffffefffffb9fbg10/6f6g15/ddfffffbg17/effffff6g27/7bg10/7f7ffffbg10/7f7",
  "fff73ffff73fffbffbg22/7g80/d9dffffffbg15/bg11/bdbbg25/dffffffbffbg14/7f2bfff7b3fffffff",
  "effeg20/eff6ffffffefbffbg11/ag11/7ffffffffbff33ffffag10/e66fbff7fffafffffffeg20/affeff",
  "7g17/2febeg10/bffffeffffbf77g17/7fddffffff7fffdddg34/ddfff7fffff7g17/dg26/bg20/bg35/7f",
  "ffff7g23/b3fbbg16/aaffffbfffbfffffafefffbg17/efefffffffffbfbg11/ag11/bfffffffffefffffb",
  "fbg14/dg11/dg29/dfffffdg26/dg32/dg47/dg25/79fffffffffb7bff99fdg122/dg11/dfddffdffbg53/",
  "5g28/7f3ff9ffbg14/9g29/dg24/7fffffeffffefffffffff"]

/-- Packed bitset 49 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask49 : Nat := sunMask% [
  "g32/bg71/bg35/d5g16/9ffffddfffffbdg27/dfffffbeg18/eg94/bg268/bg11/bg55/7g22/bg28/dg36/",
  "b7ffffbg52/deg40/dffffffeg240/dffffddg10/bg16/bbg10/b9g30/eg23/eg17/dg59/7g11/7g141/d9",
  "dfffffdg16/bg11/bdg27/dffffffbg17/7ffffff7g71/7fffffffffbf7g255/bbg17/eg46/bbffffbg12/",
  "eg23/bg17/eg11/bg35/efffffbg16/9g11/dg29/dfffff9g59/dfdfffff7g39/dfdg23/7g11/7fff9g121",
  "/7g11/7fffdfdfffff7g53/7fffff7g23/7g11/dg10/95g53/7g20/"]

/-- Packed bitset 50 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask50 : Nat := sunMask% [
  "ffffffff5fd7ff9ffbffbfdfffffeaff9g19/dfff5g17/bfeg27/bg53/bg11/bg10/ebeg21/efe7g24/bg1",
  "1/bfbbg40/bfeg25/bg232/eafffffbfffffffdfddbg19/affdffffffffbfffbffffeffeg13/ddffffffff",
  "afffag67/dg12/bg12/7g10/97ffffbg18/dffff7ffffffffeg19/dg11/dg25/5fffdg349/ef2g10/bffff",
  "ffffbffbg14/bg37/5g11/5d7fbffbg10/ef6ffb7g12/eag19/eg79/dfffdddfbffbfbg21/dfffffbdbbg2",
  "5/dffffffbffbg14/7ffffff7f7g69/7g13/7g16/77fffffbffbfafffffceg19/ebg22/effeg21/bf1g15/",
  "dff7ffdffffff7fffddg35/ddg27/dg26/bg20/bbg41/7g22/b3f3bg17/afffffbffbg11/bg29/bg41/bg1",
  "1/dfeffddfffffdffffffffbg25/ddffffd9fbg11/eg21/9fdg28/7g65/7dg10/7fffdffdg122/dfdfffff",
  "ffffdfddfffffbg53/5g11/3g21/bffffffdfffffffffdbg16/dfffffe7ffffffdg23/5fffdffffffbefff",
  "fffff"]

/-- Packed bitset 51 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask51 : Nat := sunMask% [
  "ffffffff7ffffb3ffffffffbfcfffbfcbg10/3ffffff6ffff5g11/57ffffafffeg13/9fffef3affffaaffe",
  "ffffffffefeeg22/eg15/bffffeeffefefffbf7ff7ffefffeg14/bffffe6f7g16/effffbfffffaffbfffff",
  "bffbeg10/bffbg15/efffffffffbfefag14/effeg11/eg265/9ffcffdfffffafffbfffffffafffag17/eg1",
  "0/eeffffffffeff7fffffffffdfffddg17/ccf7g13/ddfffffdg22/dfffff7fdfffffff7g10/7ffffdffff",
  "fd5fffffdg14/7fdffffff5g11/dff7ff5g28/ddfffffdg23/47feffeffdg11/6fff7fcffdffcfffefdffd",
  "ff5ff5ffefffeg17/efefffffcfffeg117/e6fffff3fffff3ffeffaffafebffffffff2fefffbff3ffeffff",
  "fafebff7ff7ffefeag20/affbffaffag10/efeg15/d9ffffcag10/cffffff4ffffff6g10/5g29/1fffffaf",
  "ffffffff6ef2fb7f3fffff2bfeefefffbfbffffffff3aef3faafaffeeffeffffffff7f7ffffeag15/aefff",
  "aag24/dbffffffbfd9fbg15/dfffffbfbg10/dbbg32/bdg16/7f2bffdf7ffffffffcffcg20/c5f0ffffffe",
  "fcffdfffdf7fffffaag19/b7f1fff5fc6ffffffff6e66fb7f3fffbdffffff8g20/b7fbff7g17/bfebeg14/",
  "eefeffffffffeffeffffffffeef7ffddfffffffffccffffcfcfffffffffefffffefffffdcff6fffcfffddg",
  "22/ddffffffdffffdff7g10/bg20/bg17/bbfbg11/bbfffffffbfffbg19/bffffff7ff7g10/aafbffbffff",
  "fffffefebffbfeffffffffafffbffefeffefffffaffbg32/eeffffbbfbg10/efffffd7ffffdeffdfdfffff",
  "ceffffffff7fcf7fffffffdfffffdfcg35/dfffdfff7ffffffff7fbg15/dfffffbdg16/7ffffddffffdddg",
  "12/bg14/bbfffff7d9ff91fdfffffffffeffffb1fffffafffffcdfffffdfffffffff20dfffe5ffff7effff",
  "eddfff77ffffag17/b8ffff2fdfffa8g17/9dg15/99g14/3fbbg40/99ffffbbg23/7f7fffff43fffffffd9",
  "eeffffffffefefffd9ffffecg10/dffdg20/dcefffeef7fffffff"]

/-- Packed bitset 52 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask52 : Nat := sunMask% [
  "ffffffff7ffffb3g10/efffbfdbg10/3g11/5g11/57ffffeg17/dfffff3bffffabffeffffffffeg41/bfff",
  "feeg16/eg23/e6f7g16/effffbfffffeffffffffbffbg42/eg31/eg265/bffcffdfffffbfffbfffffffeg3",
  "3/effffffffeff7g32/ddf7g13/dffffffdg28/7fdg51/7ffffffff5g11/dff7ffdg35/dg23/57ffffeg18",
  "/7ffffdg17/dg36/eg118/efffffbfffffbffeffaffbffbffffffffbfffffbg11/bffbffffffffefeag20/",
  "efffffbffbg10/efeg16/bfffffbg10/dffffff6g47/5fffffag10/ef6ffff3fffff2bfeefefffbfbg12/b",
  "feefeffeeg36/efffeag35/bg23/bg12/dbbg32/bdg16/7f3bg13/effeg20/cff4ffffffffdffdg11/ag20",
  "/bff1fff5fc6fffffffffe66fbff3fffbfffffffag20/bfffff7g19/ebg16/eg10/effeffffffffeef7ffd",
  "g10/eeffffdfdg29/dfffddg22/dg15/7g10/bg20/bg17/bbg13/bbg31/bffffff7ff7g10/aafbffbfffff",
  "ffffefefffbg10/bfffbffefeffffffffbffbg33/efffffbfbg56/dfffffdg41/dg14/bg44/dfffffddg13",
  "/bg23/9ff99fdg14/b9fffffafffffeffffffdfffffffffbbfffffdfffffefffffddfffffffffeg29/b8g3",
  "4/9g15/7fbg47/bg24/7fffffff43fffffffd9g16/dfffffecg10/dffdg20/dfefffeef7fffffff"]

/-- Packed bitset 53 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask53 : Nat := sunMask% [
  "g175/7ff7g21/bfffffff7g21/bfffffbffbffffffffbg11/bg331/dffdfffffffffbg53/7g49/ddfffffd",
  "g22/dfffffffdfffffff7g10/7g32/7g20/dff7ff5g35/dg23/57fffffffdg17/dffdffffffffdfffffdff",
  "5g298/dg24/5g29/5g15/7ffbfbg29/7bffffbbg46/bg25/dg47/dg35/dg57/dffdffffffffdg35/bfffff",
  "fffdg11/77ffff7fffbg28/bg69/7g51/dffffdg30/dfffffff7g31/bg17/bbg46/bg134/7g16/dfffffff",
  "ff7fdfffffffffdfffffffdg39/dg12/7g23/bg17/7g40/bbg10/bbg16/b9fffffbg22/7ffffff5g11/dg2",
  "8/bfffff3fffffb9g17/9dg15/99g16/bbg40/b9g123/"]

/-- Packed bitset 54 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask54 : Nat := sunMask% [
  "ffffffff7ffffb3g16/dbg10/3g11/5g11/57g22/dfffff3fffffbbg70/7ff7g29/7g21/bg14/bg346/dff",
  "dfffffffffbg103/ddfffffdg30/dg51/7g20/dff7ff5g35/dg23/5ffffffffdg11/7fff7fffffffdfffff",
  "dfffff5ff5g32/dg122/7fffff7fffff7ffffffffbg11/3fffffbff7ffffffffbfffff7ff7g26/bfffffbg",
  "49/dffffff5ffffff7g10/5g29/5g15/7fffff7f7fffff7g20/7fff7ffbg17/7f7g52/dg28/dfffffbg12/",
  "dfbg33/dg18/7bg37/ddfdffffffffdffffffdffffffffbg19/bff7fffffdg11/7fffff7fffbg28/bg69/7",
  "ffddg15/dg24/dff7fffdfffddg22/ddg46/bg17/bbg46/bg21/bg20/bg14/bg56/bg58/dfffffdg41/dg1",
  "2/7g23/bg17/7ffffddffffdddg35/ddff99fdg14/b9g28/bg18/ddg28/dg10/bdg34/9g17/bg47/bg32/7",
  "fffffffffbg67/7fffffff"]

/-- Packed bitset 55 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask55 : Nat := sunMask% [
  "ffffffff7ffffb3ffffffffbfcfffffcbg10/3ffffff7g17/7ffffag17/dfffff3fffffbaffeffffffffeg",
  "25/eg20/eeffffeg35/eg19/effffbfffffaffbffffffffbeg29/efffffffffbfeg31/eg265/dffcffdfff",
  "ffeg11/eg33/eg11/7g13/ddg17/cdf7g13/dffffffdg22/dfffff7fdfffffff7g10/7g17/dg14/7fdffff",
  "ff5g11/dfffff5g28/ddfffffdg24/7ffffeg23/dg11/dfffff5g36/eg225/efeg15/d9fffffag10/dg24/",
  "5g45/7efag13/effefffbfbfffffffffbffbfffffffeeg11/7f7fffffbg16/eg37/bfd9g25/bg10/dbbg33",
  "/dg33/effcg20/dff8ffffffffcg14/ag20/bffbfffdfceffffffff7e76ff7f7fffbfffffffag20/b7fbff",
  "7g19/ebg16/eg10/effeffffffffeef7g14/cg36/cffffdg35/dff7g10/bg20/bg17/bbfbg11/bffffffff",
  "bg23/bffffff7ff7g11/afbg12/eg16/afffbfffffffefffffbg35/efffffbg19/d7ffffffffdfdfffffcg",
  "11/cf7fffffffdfffffdg41/dg12/7fbg21/bg17/7ffffdffffffdg13/bg23/9ff91fdg14/b1fffffaffff",
  "fcdg15/20dffff5fffffeffffeddfffffffffbg25/dfffb8g18/dg15/99g16/bbg46/bg32/57g25/ddffff",
  "fdg13/dg20/dffffffff7fffffff"]

/-- Packed bitset 56 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask56 : Nat := sunMask% [
  "ffffffff6fffff3g17/bg17/eg17/6ffffffffag20/afffffbg34/dddg15/b9ffffdcffff9bdfff5fffff7",
  "fefff766fffffffffdeeffff6g18/effffbffbg11/bffffffffbffbg26/effffffeffffeefeffffffffeg1",
  "1/bg236/bg23/bfffffffbfffffdfffefbfffbg11/eg38/eff7ffffffffcdg10/bfffffbffbf79df3ffag1",
  "0/dfffff7dffff7g24/bff7ffbg46/7ffffffeg16/7g30/eff6g23/7g13/dfffffffff7f7fffffdfffffdf",
  "ffefdfffff5g11/7fff7g17/efdg120/e7f6fffff3ffd5fffffffbfbbfffffbff7f3fdf7fbbg10/b9ffff7",
  "fffff7fef6f7e6g15/bfffbfb9g12/6f6g21/dfffffff7fff5g13/6g23/6fff7g11/7f7g14/e6fefff7fff",
  "ff7g16/bffff7f7f7ffefffffeffeffffffffeg11/e6f6ffffffffeeffffaffeg21/dfbg11/bfdfdg10/dd",
  "ffffbg11/bdfbg25/dffffffbg17/7ff3fff7f3g23/3ffffffff7ffffffffefbg15/2ff7ffeg13/bf7f3g1",
  "4/eefefbffffffag10/bffffffbff3fffffffbbg22/7fefag14/eeffffbff7g14/eef6fdddffffe7ffffff",
  "fffdfdfffffffff7f5fffffffff5cff6ffddfff5cffff7fffff7e7f6fff7fffddg23/77g21/bfffffffffb",
  "fffffffbbg14/bf7fffff7fff7ff77fffff7fffffffffb3ff3ff7g11/effafffff7ffbg11/bfffffbffbf7",
  "bff3ffeffff7ffffffbfffffeffff7fff7f7g17/7efffffbg58/dfffffdg41/dg12/7ffffdddg29/dffff7",
  "fffffdffffd9dfffffffff7ffffff77fffff7g10/37fff91g120/7fffdfffffff7fffffffff9g17/bg37/7",
  "fffffffffbg42/9fffffbffffffffbg32/eefffff7fffffeffffeff7ffffff"]

/-- Packed bitset 57 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask57 : Nat := sunMask% [
  "g32/bg44/ag26/bg34/dg18/9ffffdcfffffbdg27/dg33/bg11/bg74/bg236/bg31/bfffffffffefbfffbg",
  "11/eg38/eg23/bg28/dfffff7fffff7g27/7ffbg53/eg16/7g57/7g41/eg41/eg134/ddg10/bg16/bbg11/",
  "9g34/bfffffb9g12/efeg21/dg53/7g11/7f7g143/bfffdg16/bg11/bdfbg25/dg27/bfff7f3g41/efbg15",
  "/2g19/bf7fbg14/eefefbffffffag10/bg17/bbg22/7fffag15/efffffff7g145/bg33/bf7fffff7g23/bf",
  "ffbg14/effag20/bg17/eg11/bg41/bg124/dfdg34/7g10/dbdfffffffff7g25/7fff99g132/7fffffffff",
  "dg55/7g52/9g54/7fffffeg14/"]

/-- Packed bitset 58 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask58 : Nat := sunMask% [
  "g14/7g17/bg35/7ffffffffbg26/bg34/dfdg15/bfffffdfffff9fdfff5g23/dg45/bg343/bfffffdfffff",
  "bfffbg63/dg39/dffffffdg82/7g23/7g71/dg11/7fffffdfffffdfffffdfffff5g179/bg11/3fffffbg17",
  "/7g29/bfffffbg15/7g21/dg11/dg13/7g91/7g79/dg28/dfffffbg12/dfbg53/bg65/bg19/bg30/bg28/b",
  "g69/7fdddg15/dfdg22/dff7fffdfffddg22/ddg46/bg65/bg21/bg20/bg14/bg56/bg119/7ffffdddg29/",
  "dffff7fffffdffffdddg39/99g124/dg17/9g17/bg47/bg42/bg14/bg60/"]

/-- Packed bitset 59 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask59 : Nat := sunMask% [
  "g32/bg17/eg17/6ffffffffag26/bg34/dg17/b9ffffdcffff9bdg11/eg15/deeg43/bg343/bfffffdfffe",
  "fbfffbg11/eg38/eg12/dg23/df7ffeg10/dffffffdffff7g77/7g23/7g71/dg11/7fffffdfffffdfffefd",
  "fffff5g168/ddg21/bfdfffbg12/dg12/eg21/bfffffbdg12/efeg21/dg11/dg105/7g93/bfdfdg11/dfff",
  "fbg11/bdfbg53/bg47/eg17/2g19/bg18/eefefbffffffeg10/bg17/bg25/efag14/eeg153/bg35/7fffff",
  "7g23/bg21/ag20/bg14/3ffeg11/bg14/7g26/bg358/9g17/bg47/bg42/bg14/bg45/eg14/"]

/-- Packed bitset 60 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask60 : Nat := sunMask% [
  "ffffffff7fffff3g17/bg17/eg26/ag26/bg35/ddg16/9ffffdcfffffbdfff7fffff7g17/dffffff6g38/b",
  "g74/bg268/bfffffdfffffbfffbg11/eg38/eg12/dg39/dg11/7g27/7g56/eg16/7g30/eg68/eg41/eg163",
  "/bg11/bg13/eg21/bfffffbg13/ef6g21/dg25/6g41/7g104/bg59/bg11/bdfbg32/bg17/7ffbg47/eg17/",
  "6g19/bfff3g14/eefefbffffffbg28/bg23/7fefag15/effffbff7g15/ef7fdddffffeg10/dfdg21/dcff6",
  "ffddg27/dg47/bg33/bf7fffff7g23/b3g20/ag20/bg17/eg11/bg35/efffffbg124/dddg45/dbdfffffff",
  "ff7g24/bffff99g124/dg17/9g65/bg42/9g60/eg14/"]

/-- Packed bitset 61 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask61 : Nat := sunMask% [
  "feffefff5fcff11ff3ff9fdffcffcafc9g17/9ffff55g10/05ffffabfeg14/5ffc6f31fdffabfeefefffff",
  "fffefffffffff3g12/76g15/bffff77fffffbfffff7f7ff63g22/e7f7g16/effffbffbfffffefffffbfbbe",
  "g35/efffbfefffbfffbg11/eg11/effffbfff753bfff53ffffffffdfd9bf1f73g20/dfffffffdbbf9f55ff",
  "37fbff5751bfffffffdffdff3f73bf57f9g110/effafffffbbfffdbbfffffffdfd9bg19/8ffcffdfffffaf",
  "ebbffff8ffafeg17/eeefafffafffffefefffffff7fff5d5ffffd5fffdfffff5f5g27/dffffffd4fff7g17",
  "/5fefff7d4g12/efff756ff5fd7fff757ffdffeg20/d7ffff7fffffdfffff7ff6ff7fffff575fffffffffd",
  "fffff7f7ffffffefffffffffdccfff77f7ff5576ffdfefffd4g18/cfffdfffffffdfff745fff7effff755g",
  "10/e4efffeffffdffeg225/4f2fffffffff726fffd8ffff62g17/eg10/cffffff1fffffbfffffdg23/9ffe",
  "ffbffff6f6ffb73g11/eeffbf2g20/eg37/eeff7f733g10/bg16/dfbfdddg22/bfffffdfffffbdbbffddbg",
  "20/dffffff9dfbg10/afff5f0affd733fffffffcffceg19/effcffefffff8ff9bfff73ffbffafff7f1g14/",
  "bf713ff5f86feffffff7c66f37d3fff3d17ffff8ag19/b7feff77ffffffefbfffffff2febff77f5fffffff",
  "f7fec7ff3d93f3fff6ffffffffd4f7fddffffff7fffdddfefdd4g15/eg11/edcfffcdg14/7fffffffdfff7",
  "ffd5f7fffff7ffffbfffff3ff3ff3bff7f77fffffff3bg16/bbg16/3ff7ff37ffffb7f3g14/33ff3f77ff7",
  "g10/aafbffbbfffffbffffeffbffeg14/effeffefffffaffbffaffaffeffaffbffbg11/eefefffffbffbff",
  "fffefffd6cefdd5b3ff9d8afddffff7fcg16/bfeff5dffffd9fbbffd49fffffaff5ff9bfffffff7ffc6ff9",
  "cf2f59fb7ffffbfff5f9fffffffff1f9fffdg23/7ffff5fffffddg10/77fbff577g16/179ff11fdffeg11/",
  "b9fffff9dffffddfffbfdg15/adg11/ddfffefffffabg23/9dfffa9g16/dfdfbff1f37fddddbf19f3g14/b",
  "bg28/37f33g10/57f33f3ff33ff7feffeffff5f3ff3ff3fff543fffffffd9f6g14/c3ffffe5ffffe9cdbfc",
  "54cg10/dfbfffffffdfef7fef677fd1ff7"]

/-- Packed bitset 62 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask62 : Nat := sunMask% [
  "ffffffff5ffffd9g10/cfffffd9g22/d5g16/abg28/abffeg34/7g15/bfffff7fffffbg10/e3g22/e7f7g3",
  "0/efffffbfbbg36/efffbfeg31/eg226/bbfffdbffffffffdfddbg19/afffffdfffffbffbbffffeffefeg1",
  "7/eeffafffag15/7g21/dg29/dfffffff6g28/d6g21/dffffff75g27/d7g10/dg29/dfffffff7g341/6fag",
  "10/affffddfffffbg71/bg10/6feffb73g11/eeg25/eg73/dfffdddg28/dfffffbdbbg32/bffbg14/7g91/",
  "77g15/c7efbfd7fffbd9fffffceg19/bg15/bfffffffafebg16/ecfffbf93fbfffeffffffffdffffddffff",
  "ff7fffddffeg19/eg12/ddg27/dg26/bfffffffff7f77fffffffbbg16/bbg22/b7g22/b3ffbg17/ag16/eg",
  "47/eg17/eg21/dfffffdfbfff9fffffdg29/dfffff9fbg11/ag17/cfff9ffbg61/dg43/7bffdffdg122/df",
  "dffff9ff7fddddbffbf3g63/3f3g16/5fbffbffffffdc7fffffffd9g16/cfffffe5fffff9ddbfff7g21/df",
  "ffffef6f7ffffff"]

/-- Packed bitset 63 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask63 : Nat := sunMask% [
  "ffffffff7ffffb1fffffdffffcfffbfc9g17/dffff55g11/5ffffabg16/dfffef3bffffbbffeg10/eg23/e",
  "g15/bg17/7g28/e7g38/bffbeg39/bfeg19/eg11/eg265/9ffcffdfffffefefffffffffafeg17/efeg11/e",
  "g25/dg35/dffffffdg22/dfffff7fdg18/7g44/7g14/7g26/7g62/dg11/dfffff5g262/efeg10/effffd9f",
  "fffeag35/5g35/dg10/efeffbf3g11/efffbfbg20/eg37/efffffffbg29/bfddg36/dbbffdg29/bdfbg16/",
  "abg13/effcg23/cffffffffcg14/ag20/bff9bffdf8effffffff7e6eff7d7fffbfffffff8g20/b7ffff77g",
  "18/ebg16/eg13/eg26/dfffffdcg29/cffffdg38/7g10/bg20/bg17/bbg22/bg23/bfff7ff7ff7g10/aafb",
  "g14/eg23/effefffffaffbg32/efffffbffbg10/efffffdffffffeffdfffffffcg21/dfffffdg37/cf7fdf",
  "ff7ffffffff7fbg15/dg23/7ffff5ffffffdg13/bg21/7f9ff9ffdg14/b9fffff9fffffddfffffdg16/dg1",
  "1/ddfffffffffbbg24/dfffb9g18/dffffffbffffffff99fbg14/bbg46/33f3g30/bfffffffd9g16/d3fff",
  "ffdg11/dfdg20/dffffffff77ffffff"]

/-- Packed bitset 64 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask64 : Nat := sunMask% [
  "ffffffff7ffff91fffffdffffcfffbfd9g22/55g10/5fffffag17/dg11/abffeg50/bg11/bg10/eg23/e7f",
  "7g16/eg19/bffbg40/bfeg31/eg232/bg32/affcffdfffffbfffbfffffffeg33/efffffffff7g51/dg35/7",
  "f5g23/dfffff5g45/7g31/7g31/7ffffeg23/dg11/dfffffdg36/eg225/efeg15/ddfffffbg17/eg23/bg2",
  "9/bg10/6f6fff73g11/eg26/eg77/ddg23/bg11/bdbbg32/9ffbg14/7f2bfff73ffffffffeffeg20/effef",
  "fffffffbffbbg10/ag20/bff33ffffaefffffffffe66fbff3fffbdffffffcg20/bfffff7g17/bfebg16/ef",
  "fffbdd7fffffefffffffffef7fddffffff7fffddffffdfdg15/eg13/dfffcg23/dg26/bg20/bg17/bbg22/",
  "bg23/bg20/aafbffbg11/eg23/effffffffbffbg11/ag29/bg26/dg29/dfffffdg41/dg59/dfffffddg35/",
  "b7bff99fdg122/dfdfffffff7fffffff99fbg62/bbfbg21/3fffffffc7fffffffd9g16/cfffffedg10/cff",
  "cg20/dfefffef6f7ffffff"]

/-- Packed bitset 65 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask65 : Nat := sunMask% [
  "ffffffff7fffff9fffff9ffffcfffffd9g22/55g16/abg22/31ffffabffeg97/eg33/efffffbfbbg36/eff",
  "fbfefffbg15/eg11/effffffff757bffff7g11/dffbff7g28/dfbfff5dfff7g31/dg119/bfffffbg11/dbg",
  "19/bg25/eg17/efefffffafffffefffffffff7fff5d5g15/dg29/dfffffff4g21/7fefff7f6g17/dg11/dg",
  "419/efag10/eefffdcfffffbg28/dffffffbg11/dg23/9g10/6fefff73g11/eeffff3g20/eg73/dfffdddg",
  "28/dfffffbdbbfffdbg28/dfbg14/dfffffdg89/dg12/c7ef77d7fffbdbfffffceg19/b7ffff77g18/ebff",
  "fffdffffffff7fefffffffffbfffeg26/dffeffdg30/dg31/7ffddg21/3ff3g14/bbg16/bbg22/b7ffffbf",
  "fbg14/3fffbg17/afbg17/bg23/eg14/efffffeffbg17/efffffbg13/6fffdf5fffffffffdg29/5fffffdf",
  "ffbfffcg21/7fff6fffdf2fdg14/9g44/5g20/bffdg19/7bffdffdg122/dfdg13/bf99f3g44/bffbg14/33",
  "f3g16/7g12/effffffffdff7g14/dfffffeffffffffdffff7cg20/dfff7fef777fdffff"]

/-- Packed bitset 66 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask66 : Nat := sunMask% [
  "f180f0ff40f8f881f0ffffffff00f8f22ff6g13/113f3f100fef1f1f1ff10f0f004f4f200f6f111f1f882f",
  "0f113fff00ffff5f184ffffbafff1f1g13/4ff84f4f1f1fffffff5f3f2fff19cfffffffff1a0f4f5b4fef1",
  "84f5fdf5f4f3c1f5f5fffcffc0f22ff2ff22fff223f2fffffff222f2f22ffff222f2fffffff33bf3f776fe",
  "ffffffff22f2f2f6f6f226f6f333f3f222f2f333fff66ff2f8f000ff0038f10100fffffff00200f11f35f4",
  "00c0ffffffff46f6f1004cff1511ff0000f11535f64644f11111f10240f1f11ff00f80f000f1ffa899f1f1",
  "1ffffffff11191f00f07f000c1fffffff122f3f1000dff33f3ff2223f00425fffffff3f333fffffff911ff",
  "f88f89ffffffff315df31151g13/31f7ff33171g13/b3bfff31159ff11f1f31575f31175fffffffb1371f7",
  "33fff31f51f888f8ffaabaf98988fffffffcfcccf88f8cf888c8ffffffff9afafdccdcfdf999ff8888f89c",
  "acffffffffbbbbff8af8ffffffffaffaf113f9ff53f9f1f3fbfffffff99ff9fffffff113f9fffffff113fb",
  "f113fdf117f9ff9ffbf9f7fff31ffff557fdf113f9f153fffffffff4c546ff4f5ff5f544fffffffc57f4fc",
  "cfccf444cffffffff746f6fffffffd5755ff444cf444f4fffffffdddddf44f44f5555ff44f44f4f08ffff8",
  "9ff8f98ffffffff8f00ff4ff4ff0f14ffffffff1f2fff1f00ff5fd5ffff10ff0f52ff2f00ff1f11ff0f74f",
  "f5f11ff4ff4fffa9ffffccdffa898ffffffffa888ffaff8ffaa8cffffffffbaaffff889ffb999fffcccffa",
  "8faffa8afffb999ffa8fcffbdddffa8f8ff00802ff88faf00d06fffffff00802f0ff06f8084ffffffff10a",
  "f2f1080ef19913ff0802f4cc66f20f06f13953ff8a43f119fff24f0af40200fffffff1f311fffffff40200",
  "f8cf8cf08241g13/9131df11311g14/0604f9fb9df4c644f1131ff88f8ff15133ff915bf55557fffffff11",
  "313f33f37f19f53g13/11f1ff11113ff1113f11537fffffff11113ff1f53f3f51ff13f17f104f9ff03f9f5",
  "0ff1fffffff100f3ff2ff5f180f1fffffff182f3f108fdff19f1ff00f1fff6fff30ff5f111f1f102f1f999",
  "fff10ff1fc0042ff8018g13/80008fffffffaf2f2fffffffb62f2ff000cffffffff0040fa2434fa0004fd1",
  "111f91351fffffff80f10ffffffff2818f2f322fffffff08208ff1f17f00144fffffff3f6fff3222ef1111",
  "1ff0010fffffff20004f11511f08242fd999ff15f04g109/20f10ffff18f60f10fffffff24ff4f28ff4f20",
  "f50fffffff30ff2f3ff1cf31f11ff0f58f6cf74f22f15f3fff1ff0f58f33f1ff20f15g109/02000ff2018f",
  "f2ff0fffffff22222f53f15f0204ffffffff122f2f1f00cf3319fff2400f02434f22044ff39f1ff3240f13",
  "19ff46f44f22222ff337bf2f322ffffffff6666f27f26g13/322f2fbaaaef73333ff2622f22626f22226f3",
  "3333f22262ffbbbffffffff11111ff1119g19/39f15f55557fffffff5d7f7f5511df11111ff111ff515b5f",
  "3111df31511f13351f1951ff11f11f44f44ff445cg13/6447cf44f44f44444g13/54f6cf55755fff644f44",
  "5fff64444f55555f66666f5555ff45f44"]

/-- Packed bitset 67 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask67 : Nat := sunMask% [
  "f100f0ff40f8f001f0ffffffff00f0f22ff6g13/113f3f100fef1f1f1ff10f0f004f4f200f6f111f1f002f",
  "0f113fff00ffff5f184ffffbafff1f1g13/4ff84f4f1f1fffffff5f3f2fff19cfffffffff1a0f4f5b4f6f1",
  "84f5f5f5f4f3c1f5f5fff4ffc0f22ff2ff22fff223f2fffffff222f2f22ffff222f2fffffff333f3f776fe",
  "ffffffff22f2f2f6f6f226f6f333f3f222f2f333fff66ff2f0f000ff0038f10100fffffff00200f11f35f4",
  "0040ffffffff46f6f1004cff1511ff0000f11535f64644f11111f10240f1f11ff00f00f000f1ffa899f1f1",
  "1ffffffff11111f00f07f00041fffffff122f3f1000dff33f3ff2223f00425fffffff3f333fffffff111ff",
  "f88f89ffffffff315df31151g13/31f7ff33171g13/333fff31151ff11f1f31575f31175fffffff31371f7",
  "33fff31f51f888f8ffaabaf98988fffffffcfcccf88f8cf888c8ffffffff9afafdccdcfdf999ff8888f89c",
  "acffffffffbbbbff8af8ffffffffaffaf113f9ff53f9f1f3fbfffffff99ff9fffffff113f9fffffff113fb",
  "f113fdf117f9ff1ffbf1f7fff31ffff557fdf113f9f153fffffffff44546ff4f5ff5f544fffffff457f4fc",
  "cfccf4444ffffffff746f6fffffff55755ff444cf444f4fffffffdddddf44f44f5555ff44f44f4f00ffff8",
  "9ff8f98ffffffff0f00ff4ff4ff0f14ffffffff1f2fff1f00ff5f55ffff10ff0f52ff2f00ff1f11ff0f74f",
  "f5f11ff4ff4fffa9ffffccdffa898ffffffffa888ffaff8ffaa8cffffffffbaaffff889ffb999fffcccffa",
  "8faffa8afffb999ffa8fcffbdddffa8f8ff00802ff88faf00d06fffffff00802f0ff06f0084ffffffff10a",
  "f2f1080ef11913ff0802f44c66f20f06f13953ff0a43f119fff24f0af40200fffffff1f311fffffff40200",
  "f8cf8cf00241g13/1131df11311g14/0604f9fb9df44644f1131ff88f8ff15133ff115bf55557fffffff11",
  "313f33f37f11f53g13/11f1ff11113ff1113f11537fffffff11113ff1f53f3f51ff13f17f104f1ff03f9f5",
  "0ff1fffffff100f3ff2ff5f100f1fffffff102f3f100fdff11f1ff00f1fff6fff30ff5f111f1f102f1f999",
  "fff10ff1fc0042ff0018g13/80000fffffffaf2f2fffffffb62f2ff000cffffffff0040fa2434fa0004fd1",
  "111f91351fffffff80f10ffffffff2018f2f322fffffff00200ff1f17f00144fffffff3f6fff3222ef1111",
  "1ff0010fffffff20004f11511f00242fd999ff15f04g109/20f10ffff18f60f10fffffff24ff4f20ff4f20",
  "f50fffffff30ff2f3ff1cf31f11ff0f58f64f74f22f15f3fff1ff0f58f33f1ff20f15g109/02000ff2018f",
  "f2ff0fffffff22222f53f15f0204ffffffff122f2f1f00cf3311fff2400f02434f22044ff31f1ff3240f13",
  "11ff46f44f22222ff337bf2f322ffffffff6666f27f26g13/322f2fbaaaef73333ff2622f22626f22226f3",
  "3333f22262ffbbbffffffff11111ff1119g19/31f15f55557fffffff557f7f5511df11111ff111ff51535f",
  "3111df31511f13351f1151ff11f11f44f44ff445cg13/64474f44f44f44444g13/54f6cf55755fff644f44",
  "5fff64444f55555f66666f5555ff45f44"]

/-- Packed bitset 68 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask68 : Nat := sunMask% [
  "ffffffffdffdfdddfdffffffff5cfffa3g16/33ff3fffffff5f9f1ff3ffeffffffff98fffffffffabaffff",
  "1bfffcbg14/efff9g15/cfffffffff1fffffff7fbg19/2fffffffffdecfffffffff3g13/bg117/cfcfffff",
  "dfffffffdfffdfdff7fff7ff5g15/eeffffdf5ff7ff6ffffffff7ff5fffffffd7e6ffdff7ffdffecffffff",
  "fffcbdfbfdbffffffff555f5f91f3fffffe1g15/eeg38/d15ffff9fb9g10/7ffff9f9g13/3bf7fffbff1g1",
  "9/7d17g16/1fdfffffffbb37ffff3g17/abffbbbbbfffffffefeeffbffbfffbfebfffffffffeg11/bfbffb",
  "fbbg20/bbg10/bffbffffffff77fff9fbfbfffffffddffdffffffff1g10/33ffbfffffff51ff9fffffbfff",
  "fffff5g11/93fffdf3g125/ag15/ef66ff4ff6fffffeffffffff3f3fffffeeg11/3g10/abg10/76ffdf33f",
  "fcffefffffffffddffff99bg21/bg11/bbg10/dg17/9bg10/dfffffdfffffbfag12/ef99dfffffffff47c7",
  "ef2ffffff1g10/33bfbfffefff59f7fff3f7affffffff3ffeffffffff9a7ffd1ffffadg28/676f7feg29/7",
  "73f3g14/37f7g19/abfeg117/57fdfdfffdfffffff55fffff7fffffdg10/7f7f7ffffffff5ff7fffff7fff",
  "fffff5ff5fffffffdfffffdfffffddg11/ddbeg13/cfcfcg11/bg15/eg10/bffbfffffffffcfcfffffffdd",
  "g10/d9ff9ffffffff7ffcg13/5d6fcffffffff5ff5fffffff7f6fffffffff557f5fffffeffffffff57f5g1",
  "3/ddffffddffdg118/bcff9fbdfffffff6dff4f39fffff9ffdg11/6g10/b7ffbg13/b5ffffffff9fffffbf",
  "bffabfbg117/7bffffbffbffffffff7fffff3fffff7g11/3g12/bg16/3bf7ffffffff3g239/df7g14/edef",
  "cfcdfefff5fedg16/effddffdfffffeffffffff56fdfffffffef6fffd57fffdfffd"]

/-- Packed bitset 69 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask69 : Nat := sunMask% [
  "g14/dg11/dffffbbg58/eg12/bg250/dg26/eg32/dffeffdg35/ddffffddg25/eg66/bg13/bg30/dg28/bg",
  "29/bbfbbfffffffeffeffbffbg30/bg38/bffbg13/9g11/ddg11/9g11/bffbfffffffd9ffbg26/9ffffdg3",
  "47/99g10/dfffffbffffffdg11/bg10/d9g29/9ffffddg34/eg203/dg11/ddg64/dfffffdg35/cg45/bg32",
  "/bffbg62/dg34/ddg142/edffdfb9g71/bg128/bg414/"]

/-- Packed bitset 70 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask70 : Nat := sunMask% [
  "ffffffffdg22/a3g16/b3ff7g14/3g12/8fffffffffbbaffff3bfffdbg18/bg15/eg19/bg19/3g21/7g13/",
  "bg146/7g24/dfffffff7ffffffff7g11/7g14/dg10/bffbffbg15/5fbg63/7fffffdffdg17/bg13/bbg29/",
  "d5g17/1fffffffffbb3fffff3g21/bbbbbg13/bffbg16/eg11/bfbffbfbbg32/bffbg38/9g10/bbffbffff",
  "fffd9ffbg14/dg11/9bfffffbg147/dffefffffeffffffffbfbfffffeg12/bg10/ag12/effffbfffdffeg1",
  "47/5g23/dfffffbg11/bg11/9g11/dg65/73g160/dffffdg18/7g18/7f7ffffffff5ffffffff7ffffffff5",
  "g22/ddg94/ddg10/d9ffdg38/5g12/7g10/5ffffffffeffffffff57g16/dfffffdffdg118/bfffffbg15/9",
  "g20/eg10/bfffbg23/dfffffbg125/7g23/3g17/3g12/bg16/3bg273/cffefffffeg30/eg31/dfffd"]

/-- Packed bitset 71 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask71 : Nat := sunMask% [
  "ffffffffdffffddg11/dffffbbg28/dg29/effffffbffffcbg230/dfffffdg11/dfdfffffffffdg23/dg25",
  "/dffeffffffffdg15/dg14/dffffddg71/dffdg17/9g13/bffffffbff9g20/dg20/dfffffffbg29/bbfbbg",
  "13/bffbg30/bg38/bffbg13/9fffbffffffffdffdffffffffbg11/bffbfffffffd9ff9g379/99g16/bffff",
  "ffbg11/bffbfffffffddffffffffbg31/bdg106/ebg119/dffdfdfffdffffffffdg56/dfffffffdg12/dg1",
  "1/dg20/dg53/dg19/d9ff9g11/dg14/dffdg11/dg20/dffdg17/dg14/dffffddffdg122/dffdg11/dfb9g5",
  "0/dg14/bffffebg128/bg414/"]

/-- Packed bitset 72 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask72 : Nat := sunMask% [
  "ffffffffdfffffddg75/eg11/eg19/9g15/dg241/efffffdg30/eg28/dg10/ddffffdg24/eg67/bg14/bg2",
  "9/ddg27/bg29/bbbbbfffffffffeefffffbg16/eg11/bfbg38/bffbg13/bfbg10/dffdffffffff9g10/bbf",
  "fbfffffffd9g17/dg11/9g154/dg17/bfbg18/bg11/bg40/9bg104/99g23/dg22/dg18/bg11/9fffffdfff",
  "fbg31/eg35/bg16/bg22/ag120/dffffdg12/dg35/dg17/dffdg51/dg55/dfffffffddg11/bg29/dffdg31",
  "/ddg17/dg17/dg131/bfbfffffffffdffdff9g31/bg17/bdffffffffbg11/bg174/bg368/"]

/-- Packed bitset 73 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask73 : Nat := sunMask% [
  "ffffffffd8feffbg16/abffeg13/9bg22/bbdfffbf8fffffffffbfafefbbbfff9dg13/bg20/cff9g16/bff",
  "fffbg15/effbffefbfffffffffdg14/efffffffffbffffabg16/abg47/bg16/bbffffffffbffffffffb9b9",
  "ff9f9g21/dfddg13/bg17/bbdbdffdfffffbb99fbdffbfffddffbbf99ffffffffbf99fbff9g14/bbf9ffff",
  "fcdfffffffbbffffbg17/bbfadg19/bbffffb9f99ffffffffbfddfbdfdg38/bfbg15/bbfffff99g10/dffd",
  "fffbffffbffbg157/9bbfffbg17/bfffffb9ffffffffdf9dbfdfbfbg43/eg15/eg23/efeg39/cdff9ffdg1",
  "4/dffcfffffcffffffff9fafffbfaag14/afdaffaf8fffffddff9fffffffbbffdffcg10/cffffff9g17/9f",
  "ffffeg16/ag18/affffafffff99g10/ddfffffeg10/afag22/bfffffeg16/bbg28/9dbfffafbg10/9g14/9",
  "g17/9dfdcffdfddg38/dg10/ddffcffdfdffbffdg117/dbfffdg35/9fbg23/efffbdffffffbfffffffffbd",
  "bfff9dg60/bbg15/bfbffff9ffffff9dfddffdfffffffddf9dg10/bdffffag21/dfecfffffffffefffffeg",
  "22/dcffffffbdffdefeffddbfffdfadg118/99ffff9g15/dffdg22/bg18/dg11/dffdffdffff9fffffddg2",
  "29/affbg14/bffbeg19/bffbg14/bbfbffabfffffffbffbfffeffbg17/bbfbg19/b9fddffffdffffffffdf",
  "ffffffbg17/dfdfbf9ffffbdddfdfffdfb9fdffffffbg10/dcg19/effeeffffddg16/eg14/efffffefffff",
  "fffdg14/dfffd"]

/-- Packed bitset 74 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask74 : Nat := sunMask% [
  "ffffffffd8feffbg34/bbg28/bf8g11/afeffbbfffddg13/bg46/bg21/efbg24/eg118/9b9ffdf9g21/dfd",
  "g32/bffffffdg14/bfffddffbffd9g10/99fbff9g23/dg14/bg17/bffag26/bdff9ffffffffbfdffbdfdg3",
  "8/bfbg15/bbffffff9g17/bg165/bbffffbg17/bffffffdg12/bfdfffbg125/eg39/bfffffbfag15/affff",
  "fafag17/bfffdg121/afag45/bg35/afbg10/dg225/dffffdg35/bg30/dg22/bdg77/bg20/dfffffffddff",
  "dg11/dg26/dg41/deg11/efeffdfbfffdfedg118/99ffff9g83/dfffffddg232/bg38/bg18/bfbffebg14/",
  "effbg127/dcg28/dg32/efffffeg23/dfffd"]

/-- Packed bitset 75 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask75 : Nat := sunMask% [
  "ffffffffddfeg37/dg43/efefffffffddg13/bg46/bg48/efffffffffbffffebg82/bbg17/b9bbff9g23/d",
  "fdg14/bg43/ddffbbfdbg40/dg35/eg39/bg46/bfbg15/bbg29/bg160/bbffffbg17/bg18/dffffbg85/eg",
  "107/dg27/dg121/bfag45/bbg34/afbg50/dfddg50/dffcffdffffbffdg117/dg66/eg28/dg60/bg16/bfb",
  "g15/dffdfffffffddfddg10/bdffffeg21/dfecg50/dffeffddbfffdfedg118/b9g46/bg41/dfffffddg29",
  "0/bfbg18/effbg18/bg30/dg16/bg17/dg19/dfbfffffffffbg108/"]

/-- Packed bitset 76 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask76 : Nat := sunMask% [
  "ffffffffd8feffbg16/abffeg13/9bg22/bbg18/afefbbffff9dg13/bg20/effbg22/bg48/efffffffffbg",
  "22/abg64/bbg18/9b9ffdg23/dfddg57/dfffbff99g10/b9g19/bffbfffffddg31/bffag20/bfffffbdf99",
  "ffffffffbffdg43/bfbg15/bbg29/bg160/bbffffbg17/bg109/eg41/eg21/dg41/efdg27/dg121/afag45",
  "/bg35/afbg10/9g36/eg59/eg128/dg40/9g47/bffffffdg77/bfbg18/dfffffffddffdg10/bdffffeg21/",
  "dfecg51/efeffddbfffdfbdg118/b9g20/dffdg64/9fffffddg247/bffbeg38/bfbg18/effbg40/b9fdg22",
  "/bg17/dg21/bffdffffffbg108/"]

/-- Packed bitset 77 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask77 : Nat := sunMask% [
  "ffffffffdffeg81/efefffffffddg13/bg40/bfffffbg15/efffffeg26/eg117/bfbbff9g23/dfdg14/bg2",
  "4/dfffffbb9bg10/dffbbfdbg10/dg29/cg14/bg17/bffag26/bdffbffffffffbfffffdg40/bfbg15/bbg2",
  "4/bg165/bbffffbg17/bffffffdg18/bg85/eg40/dffdg26/cg14/bfaag14/bffbg22/bbffdffcg120/ag4",
  "5/bbg28/9dffffafbg10/dg383/bg15/bg13/9dffdffdfffffffddfddg11/dffffeg21/dg41/dfffffffbd",
  "ffdffeffdfbfffdfedg118/99g46/bg18/dg11/dffdfffffffdfffffddg271/bffbg15/bfbffebfffffffb",
  "ffffffeffbg225/"]

/-- Packed bitset 78 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask78 : Nat := sunMask% [
  "ffffffff54fef99dg10/75fffabff6g13/11ffff554fff9fdfbff5ff2fffffffbf4fffffffffbfefaf317f",
  "ffcbg34/effeg14/7fffffff7g33/7f7fffffffffeffeg26/677f3fabfffff3ff2fffffff3bffff776g13/",
  "2f3f6fffafeg11/6f6f3b7fffffffeffffffffd438ff5f1dfffffff457f3f9df35ff7fc1g13/ddcfffffd9",
  "9ffff12f175fff777fffffffff1f640f3f53ff8df88g10/99f3ff1ffffffff75f91faff2fffffd1g13/75g",
  "11/7f33f27f2g20/b7ffffbdf99g10/5ff39d5dg20/bff9g20/dddffffffff3b57ffff5fffffffffbf773f",
  "7b7g17/ebafdddddfffffffcfdccf9dfbdffbfd9ffffffffdfffffdcfffdfd99ffdf9af9bdbg16/ef8ffff",
  "ffffbffag11/bf9g11/ddff9ffffffffbg10/99ffffdfffff99ff9ffdffbf9g17/9fff9fbg127/eg17/7ff",
  "fdg17/1fffffff6g15/8f7fff2f6fffffffff3f7fff7f7fffcg121/efag15/d8fffff3effffeg16/efffff",
  "ddfffff1eg21/ecbg10/9g26/67766ffffeeffffeg15/77g58/df5bf75d5ffffffff55753g10/d3g13/d5f",
  "fff9dd9bfffffff5757g17/dbf3fd1ff9bf9fffffffff57f9fddffdfffffff757f3fffff5fffff1fffffff",
  "3fffff55fffffdff9fffff3fff7ffff7g22/bdff9ffffffffd55eg13/df54cg19/b7fffff55g10/5f5eff3",
  "43fff76fffffffff9f75dfffffff89ffcffffffff7ffdg14/d7fcffdfffff7ff4g20/ddffff5ff6fffffff",
  "f74g11/6f6ffddffffdffdg118/18f7ff1dffffffff7ffffbdff4ff7fdcfffffff3fffff7ffffffdf99ff5",
  "f5ff6ff7ff37g13/7cf37f1ffaff9dg116/779bg13/777f3fdbf97ff7fdffffffff13ffff5f7fffbffffff",
  "7f93ff37fff377g11/7f3f337bffdffdg14/3ffbfffffffff7776fbff36g13/33ffffffeffffbfbfff7f76",
  "fb373ff276fffffffff3f676ffbfbg38/b9f17g13/5dffff55dfff9fd99fffffffdbdbff37dg15/3bd1fff",
  "ffbbg10/5cg13/6ff7ffcff44ffffc4g13/5fffffdffdfffffd6fffffff6g11/7fff6f7ff7ffdffdd"]

/-- Packed bitset 79 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask79 : Nat := sunMask% [
  "ffffffff5ffffddg16/bbff7g13/bg11/9fffbg25/bfffaff1ffffcbg230/effff5ffffffffcfffffdff7g",
  "29/dffffffeffffffff7g10/5ff4effff7ffdffcg11/dff7ff5ffffffff75fdg69/7fffffdfdg11/5fffff",
  "5g45/dfdg26/bff7g132/bg13/ddg22/bbg10/99ffbfffffbg23/bg347/ag16/dg35/dfffff7eg23/bg10/",
  "dg30/6g194/5ffffdg11/75g44/7ffffffff7g23/dg11/dfdeg16/deg74/dg29/dffeg32/dffffffffeg26",
  "/dfffffdg122/ag19/bdg32/bg29/efffffffeg207/7g10/dg242/eff7fffff77g25/dffdffffff6g23/6f",
  "fff7ffdffff"]

/-- Packed bitset 80 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask80 : Nat := sunMask% [
  "ffffffffddffff9g16/abffeg13/9bfffffdefffbfdffffdg10/bfcfffffffffbfefefbbffffdg110/eg32",
  "/abg46/ag17/bbg17/ddbbffdf9g23/dg15/ddffffff9bfffffffbfdg23/dfffbdf9g11/9bfbff9g14/aff",
  "afffffdg15/dg16/bffag20/bfffffbdf9bg10/dfffdfdg56/bbffffffdg16/bg18/efeffdfdg14/ddffff",
  "fffdg20/dfddfffdffffffdg31/eg49/9bffffdfffff99fffffdffffbg17/9g133/eg21/dg41/afffffafe",
  "fffffffffbg11/dg121/efag22/beffffeg22/ddfffffdg22/efbg10/9g35/eeffffeg77/dfffffdg23/dg",
  "14/dfffff9fddbfffffffffdg21/bfdfff9g12/dfffffdg34/bfffffddfffffdg41/dg59/ddg10/dfdfffb",
  "ebffffeg22/dg44/eg20/ddffffdg12/cg11/efeffddffffdg121/bbffffbg47/bbg34/bg147/bf9fffffd",
  "fffffffffbg23/bg20/bffbfbfffffdg14/bffbg14/bffbeg21/effffbfbffffffffbbfbffefefffffffff",
  "bfefeffbfbg38/b9f9g20/ddffff9fd9bfffffffffdbffbfdg15/bbf9fffffbbg10/deg22/eeffffceg13/",
  "dg23/eg23/dffdf"]

/-- Packed bitset 81 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask81 : Nat := sunMask% [
  "ffffffff7fffff9g16/abffeg13/9fffff5fffff9fffbff5ff3g25/31ffffdg38/eg22/7g33/7f7g40/7ff",
  "bfbbg16/bfffff7f6g13/bf3f6fffffeg11/6f6g11/efffffffffd7fffff5fffffffff7fffffff7g22/dff",
  "fffddfffff5ff77fffff7g16/7fd7fffffdg11/dfffff5ffffffff75fdg26/75g11/7f77g26/7fffffdfdg",
  "11/dffffddg64/dg35/efffddddg14/dg29/dfddfffdg24/eg27/bg11/ddg22/99g10/99g10/bg17/9g351",
  "/ag16/cffffffeg27/ddfffff5g22/efbg10/dg29/6effffeeg21/7g58/dfdfffddfffffffff55f5bg26/5",
  "ffffdfdfbg31/7fd7ffdffdfffffffffdffffddg11/dg77/dg11/dd5eg16/4eg19/b7fffff5dg17/e3fff7",
  "efffffffffbg11/bdffeg26/dffeffdg29/ddffffdg12/eg11/7ffffddffffdg121/baffffbg14/bfffeg1",
  "3/bg14/bbfffffffeg23/bffbffbffbg119/dbg17/bg19/9fffff5g14/dbg23/7fbfffffdffdg140/b9f3g",
  "20/55ffff9fd9bffffffffbfbfff7dg15/3bd1fffffbg11/dg14/eff7fffff66g19/dfffffdffdfffffd7g",
  "23/6ffff7ffdffdf"]

/-- Packed bitset 82 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask82 : Nat := sunMask% [
  "ffffffffddg21/abg16/33g17/7g12/4fffffffffbfefeff37fffdbg34/eg17/7g43/7g12/eg118/d39ffd",
  "f9g21/7fddg22/bbffff3bffffffff7g18/d7ffbffd9g10/99fbff9g14/bff3fffffddg56/7ffffbdff9g1",
  "0/5ffbdfdg64/5fffffffffbf7f3fff7g17/ebag19/bffbg29/bbffffbag35/ag49/bbg11/bffbfffffbg1",
  "9/9fffdg129/eg21/dg17/3fffffffeg23/eg21/dg123/ag22/3g58/efbg10/dg225/57fffdg35/7g30/7g",
  "23/dg94/dfffdfffffffddffdffffffff7ffdg26/7ffdg29/effffffff76g11/6ffffdfffffdffdg118/18",
  "ffff9g15/dg31/bbffff7g29/1fffffdg117/7g23/bfffff7g11/bg17/7g11/7g14/3ff3g235/5cg19/eff",
  "6fffffcdg29/eg31/dfffd"]

/-- Packed bitset 83 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask83 : Nat := sunMask% [
  "ffffffffdffffeg36/7ff7g11/7ff7g10/efff6ffffffffeffeff77fffddffffdf5ddffffbffffbg23/7g1",
  "1/3g18/b3feffb6fef9acfdfff5ffffd3g10/eag112/ddffffffff9f9bg20/5fdfffffffff7ff7fbffffff",
  "3fb3ffffb3fb5ff5ff5fd5ff39f1fb1fd3ffffdffbbfd9ff57f7fffffffbff9g22/6cg14/bfeg15/bcfag2",
  "1/37fffb9febffffffff7fdffbdfdbg20/77g15/bffffff77ffff7ff7fbbff7fff1f5fffffffb1ff3fff3g",
  "16/affffbbbbbg33/afaffeffffffbbbffafbafaffbeffffffffbffbg14/bffafd57ffff7g29/57fffffff",
  "ffb3ffbfbbfffff3g10/bffffffdg10/99ffffdd3g47/eg11/efeg20/effeg17/eg13/dffdffffffff9fb9",
  "g22/7cffffffffbfbfffbfeag11/bffbffbffafa9ff9fb9ff9ffcffdf39ffdffcg11/dffffb8g22/eg17/e",
  "g23/bfffff9g12/dfffffcffd5ddfffag29/4edg15/bfbffffff7ffafbaffcff6ff8f96fdbfdfff8ffbfd1",
  "fffffffdg40/6g16/bfffff33f7g14/aeg16/3ffffbg113/d55fdff8ffffdfffbg21/7fffffffffba7f3ff",
  "afffff3ff3fffff3fffffffb1ff5f9f5f1fb6ff3fdfdfffd1ff3ffdddg51/afbfffffffffbffffeaffffff",
  "dfcffff9dfddfdffffffffddfddg15/bfbg20/5g12/7g10/7bbfffefbaffffffff4eaeffffbbffffffffdf",
  "bfff5fedg110/dff5ffffbfff8fbbg35/2ffffbfffffbbff2ffeffeff4fffff5fffff5ff0ffeg11/5g110/",
  "7ff7ff2g29/eeefffffffff3bfffffefffffbbfff2g11/7ff7fffff7ffbfe2g10/eeff7ff7fffffffffbab",
  "g31/b26f2fbaeafffbfbfff2ffffb3fb7feabaffff3bffb2fe3ffbbbg116/dffddffffdg29/cg17/eg12/e",
  "fefffffefffdfdffdffffffffdffdffdfffd"]

/-- Packed bitset 84 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask84 : Nat := sunMask% [
  "ffffffffdffffeg39/7g11/7ff7g23/efffff7g19/bffffbg35/3g19/7g17/5g140/9fbbg20/5g16/bffff",
  "ffffb3fffff3ffffffff5fffff7ff7ff7g31/bg23/eg14/bfeg40/3g22/bfffbg37/bfffffff7g27/bffff",
  "fff7g21/bbbbbg33/afbffeffffffbfbffaffbg32/bffbffffffff7g29/5g10/b3ffbfbffffff3g17/dg10",
  "/d9ffffdf3g129/dg26/effffffffbfbfffbfeag22/afffffffff9ffeffdf3bg22/bag64/bfffffdg18/ef",
  "ffffffffag29/4g17/bg11/ag23/8ffffd5g71/73f7g14/ag143/dffffdg37/7f7ffffffff7ff7fffff7g1",
  "7/5ff7ffffdffffff7ff7g56/afbfffffffffbg12/dfffffffdfddg53/7g12/7g10/7fffffeffeffffffff",
  "5g17/dfffff7g121/bfffbfbg41/bfffffbfff3g23/1g173/7g29/7ffffffff7g33/bfbg31/b7ff3fbeeaf",
  "ffffffffeg11/ebfffff7ffff6feffffbbg173/eg12/eg36/"]

/-- Packed bitset 85 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask85 : Nat := sunMask% [
  "g13/eg104/bg40/bg21/effbefeg26/eag125/bg37/bg17/bg12/bbfbg13/bbffbg40/eg14/bg17/bffag2",
  "1/bffffbbffbg13/bfffbg37/bg17/bbg190/bbffffbbg16/bg25/bg85/eg43/bg26/effffffffbfbfffbf",
  "fag14/bffbffafffffbfbbg10/bbfffffeg17/eg70/bg18/efffffffffbg47/bfbg27/bfffffbg239/bfff",
  "fffffbg38/bg32/bg14/bffbg56/bfbg15/bg13/bg36/bg70/bbg10/bfffffeg119/bffffffbg74/bg247/",
  "eg32/bbfffffffeg15/bfbffebfffffffbfffbfffffbg225/"]

/-- Packed bitset 86 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask86 : Nat := sunMask% [
  "ffffffffdffffeg36/7g17/7g29/7ffffddg13/bg40/3g19/7fefffffff9g12/dg11/eag122/df9bg20/5f",
  "dg30/7fb5fffff5g11/dfdfffffdffbffd9g13/bff9g23/cg14/bg18/dfeg21/3ffffb9ffbg10/dffbdfdb",
  "g37/bg17/bbffffff1fffffffffbbffffff3g22/bffbg33/ag19/efag30/bffag38/dg10/bbffffbg17/bf",
  "fffffdg10/99ffffffbg156/cffffffffbfbfffbfeg15/bfffffffafffffffff9ffcffffbbffdffcg11/df",
  "ffff8g40/eg23/bg18/dfffffcfffffffffbg29/dfdg15/bg23/bg11/9fffff1fffffffdg225/dffffdg37",
  "/7g19/7ffffffff5g11/7g10/d5ff7g56/bg16/ebg16/ddfdffffffffddffdg17/bg20/5g12/7g19/effff",
  "ffff5g17/dfbfff5ffdg118/bfffffbg51/7g23/1g131/7g71/7g43/ag32/bbffffbbeg10/7fffff3fffff",
  "bbg10/bfefffbbbg125/dg29/dg30/efeg26/dffdfffd"]

/-- Packed bitset 87 in the quad geo2r07neg x certificate. -/
noncomputable def certificateQuadGeo2R07NegXMask87 : Nat := sunMask% [
  "g13/eg36/7ff7g14/7g29/7g19/bg60/7fefff6g11/7g16/eeg124/bbg20/7g11/7ff7fbg15/7fb7ff7ff7",
  "fffff3bf3g34/bg23/eg35/eg21/bfffffffefffffffff7ffffbg41/bg17/bbff7g21/7g165/bbffbfbg17",
  "/bg25/bg61/eg23/eg43/bffbg23/effffffffbfbfffbffag26/bfbbfffffeffffbbg23/ag70/bg28/bg47",
  "/bfbg27/bfffffbfffff7g233/bffffffffbg31/bb7f3ffbg14/7g17/3ff7g11/7ff7g56/bfbg15/bg71/7",
  "g12/7g19/effffffff7g23/7g121/bfffffbg51/7g23/3g163/eg48/7g16/eeg16/ebg31/bfffbffffeg29",
  "/bfffffeg229/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R07NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R07NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R07NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R07NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R07NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R07NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R07NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R07NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R07NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R07NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R07NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R07NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R07NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R07NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R07NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R07NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R07NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R07NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R07NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R07NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R07NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R07NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R07NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R07NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R07NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R07NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R07NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R07NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R07NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R07NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R07NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R07NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R07NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R07NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R07NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R07NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R07NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R07NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R07NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R07NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R07NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R07NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R07NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R07NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R07NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R07NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R07NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R07NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R07NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R07NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R07NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R07NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R07NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R07NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R07NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R07NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R07NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R07NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R07NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R07NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R07NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R07NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R07NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R07NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R07NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R07NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R07NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R07NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R07NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R07NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R07NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R07NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R07NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R07NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R07NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R07NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R07NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R07NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R07NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R07NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R07NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R07NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R07NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R07NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R07NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R07NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R07NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R07NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63739, 169378, 56, 30860, 24014, 22320, 59108, 28368, 114174, 28892, 63911, 23997, 70575,
    16982, 125, 28417, 120541, 40249, 406, 68981, 167176, 179031, 108753, 44309, 16974, 64059,
    29150, 64977, 7111, 27952, 59411, 259, 65836, 320, 18333, 24147, 25551, 18366, 91675, 31983,
    184611, 141079, 25390, 7446, 72758, 126856, 44520, 184436, 68997, 44826, 173978, 65853, 27973,
    1356, 59693, 25447, 125166, 120808, 90891, 59510, 102112, 17795, 68351, 134431, 172804, 46397,
    91534, 31930, 65940, 45038, 84622, 7259, 183007, 59533, 44784, 66267, 197576, 193041, 175830,
    175816, 113049, 207239, 156561, 40473, 86217, 208769, 71046, 73151, 59867, 23217, 28207, 1319,
    184228, 66654, 8296, 98758, 175853, 184645, 28481, 78348, 70726, 76930, 72947, 168407, 8200,
    60247, 81047, 51484, 115170, 34510, 71418, 52437, 168459, 42455, 115189, 184985, 169567,
    184777, 73545, 163766, 128947, 79616, 184853, 86353, 51962, 164322, 255984, 66163, 60850,
    212343, 73771, 92135, 158533, 155484, 169888, 98238, 184969, 1708, 106669, 73213, 138368,
    155410, 155242, 184757, 121944, 32479, 8451, 222529, 229704, 108912, 84558, 1610, 79764,
    247739, 79929, 137552, 155835, 208804, 170378, 92341, 40680, 170401, 107225, 29794, 93171,
    19939, 172942, 9435, 46198, 10148, 64595, 66633, 73252, 184915, 78406, 182232, 151971, 64367,
    159018, 217374, 185004, 38771, 60977, 2295, 34976, 66182, 187778, 114369, 185011, 136785,
    185108, 109234, 98308, 65483, 194593, 190187, 79830, 147771, 35795, 2398, 20227, 99604, 3325,
    90028, 92863, 109008, 154783, 53058, 2510, 2521, 112540, 84763, 23564, 18791, 54549, 102593,
    74097, 38863, 99747, 11736, 192648, 169091, 86805, 18864, 175358, 102651, 127198, 99766,
    43882, 20476, 129840, 192505, 185094, 187432, 170747, 9378, 52591, 192559, 82235, 185369,
    192585, 84970, 3187, 175878, 185317, 70405, 137430, 73926, 2442, 99627, 121964, 23119, 121495,
    74284, 29856, 158935, 184079, 66216, 155892, 152152, 109143, 92903, 190121, 137647, 217400,
    248983, 98825, 173141, 119380, 103070, 185199, 11970, 122054, 151245, 11506, 250916, 217458,
    24757, 24770, 251645, 112424, 31094, 69238, 81273, 209303, 80809, 32733, 26334, 185417,
    176402, 70381, 32504, 11181, 127621, 147408, 195056, 118558, 42707, 101245, 180919, 109496,
    26304, 62125, 185446, 12133, 198132, 204107, 231323, 181043, 256989, 241990, 115994, 225758,
    178527, 204206, 140537, 236629, 142559, 103472, 213395, 185610, 12653, 185621, 130720, 195746,
    185638, 207600, 155183, 122501, 261924, 251653, 129031, 13080, 207716, 83225, 171253, 65658,
    167501, 83377, 152726, 185881, 130982, 143122, 165570, 185893, 233308, 232425, 237730, 185939,
    98379, 246578, 143234, 13646, 262149, 173258, 75035, 261620, 185978, 114013, 106131, 186058,
    213665, 135258, 131289, 224520, 55890, 160851, 181506, 236052, 183095, 229336, 259659, 241837,
    195979, 27378, 93743, 186154, 116715, 56081, 240548, 116731, 186213, 186239, 177486, 239245,
    157196, 204546, 211448, 197880, 158123, 5457, 257528, 5484, 242738, 143906, 245961, 14222,
    197157, 143979, 231969, 65690, 79382, 100898, 116918, 226692, 223947, 186266, 246631, 210824,
    79406, 201446, 249089, 78539, 123309, 14406, 208073, 56551, 62743, 100351, 186336, 224814,
    144168, 5717, 161357, 62756, 241298, 111197, 186357, 216580, 186396, 113119, 193406, 230071,
    139471, 186421, 258205, 186437, 151656, 163337, 132111, 56904, 14910, 153576, 5953, 256458,
    94754, 15303, 63235, 218461, 186549]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [186575, 233661, 123846, 161636, 208308, 104874, 186613, 243815, 135573, 132781, 238846, 153936,
    104944, 118646, 191599, 111641, 57490, 6586, 15529, 139847, 186767, 139865, 6674, 172148,
    128461, 154159, 141589, 169293, 33907, 249261, 177920, 95164, 227853, 141721, 186825, 147258,
    111752, 133303, 186857, 105215, 186895, 189492, 239643, 214081, 186950, 186972, 196647,
    149802, 100141, 166699, 202837, 160310, 70195, 89090, 31165, 128499, 87236, 203662, 49939,
    76436, 135762, 37992, 146283, 105561, 83942, 33479, 187039, 16462, 258059, 218914, 187062,
    237357, 161994, 259470, 234336, 201725, 158350, 76627, 58759, 89475, 250043, 84068, 126678,
    241214, 187222, 76736, 187248, 90601, 158386, 89557, 135827, 187264, 124779, 173659, 22204,
    136531]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7, 59097, 25016, 6844, 50279, 64941, 40405, 22222, 25002, 118209, 101932, 27931, 127365,
    120488, 6884, 22482, 163987, 134052, 135, 78207, 180715, 50327, 17225, 40278, 188286, 31303,
    193, 127417, 163283, 519, 44327, 7752, 25226, 124858, 126811, 50654, 78275, 33606, 29217,
    164040, 50610, 50683, 234472, 117591, 31423, 33594, 78780, 7038, 31910, 59783, 28941, 101683,
    50478, 18024, 97546, 7675, 60006, 155382, 198850, 51775, 167312, 28618, 29486, 60301, 22977,
    44712, 105835, 1581, 9137, 2024, 34732, 26498, 77004, 120834, 28624, 80741, 45017, 32067,
    164264, 68015, 65045, 784, 91749, 65145, 221340, 31563, 28738, 1929, 187709, 187833, 170234,
    164732, 82026, 82426, 20386, 226619, 100531, 32683, 146453, 24298, 50553, 72443, 25460,
    128798, 187337, 187391, 65035, 164297, 164430, 182372, 26513, 79981, 92587, 114402, 106744,
    53662, 221361, 3040, 136878, 197816, 41452, 46218, 92674, 52758, 68647, 66518, 69337, 61882,
    164993, 175899, 9549, 126926, 159604, 88189, 35162, 234484, 60628, 70467, 93405, 99717, 53348,
    77112, 190158, 3575, 118340, 74130, 138288, 62086, 93114, 134851, 122242, 248696, 118612,
    110270, 171308, 106895, 140642, 165672, 245326, 158652, 204422, 118071, 239020, 143464, 93655,
    98833, 135354, 110942, 126216, 199365, 202510, 75350, 177534, 187532, 228969, 216974, 265082,
    187573]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 6854, 30875, 25029, 105815, 217302, 245553, 422, 63926, 7153, 367, 59235, 188779, 7423,
    9116, 25077, 40878, 120504, 8647, 35264, 11985, 40532, 141745, 64272, 7475, 718, 24136, 40026,
    164377, 34717, 156728, 47472, 126968, 113963, 136368, 221593, 103648, 209160, 21175, 14310]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [167716, 6854, 39900, 189187, 39820, 422, 25077, 9116, 22462, 118294, 196985, 78659, 40532,
    44905, 7475, 60287, 187359, 120391, 176654, 40026, 232897, 101116, 192560, 82219, 18686,
    69660, 116168, 143743, 14310, 111008, 229646, 108507, 208424]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26, 6854, 33551, 25029, 39820, 59468, 50387, 217302, 41106, 245553, 59279, 118294, 9116, 51202,
    196985, 11985, 127104, 28036, 141745, 7475, 44659, 40026, 164377, 120376, 156728, 69660,
    87454, 40794, 113963, 136368, 209160, 14310, 224734, 229646]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [167712, 6854, 30875, 25029, 44257, 100715, 124870, 95861, 189187, 39820, 217302, 422, 367,
    59235, 25077, 17157, 120504, 11985, 127104, 40532, 44905, 34717, 35264, 101116, 117760, 69660,
    93355, 148246, 221593, 128180, 233559, 194988]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [167716, 25016, 63745, 70301, 22222, 39820, 6884, 59316, 39900, 180715, 31303, 44440, 78659,
    42329, 50387, 68328, 167786, 28506, 59220, 63820, 59178, 22462, 78275, 50513, 178289, 187715,
    163283, 65002, 25077, 24067, 44937, 29217, 68011, 18208, 68843, 50746, 187747, 44606, 89715,
    18024, 70653, 78596, 60147, 145456, 80741, 1295, 50610, 50654, 44653, 44761, 60170, 192256,
    189729, 60287, 137833, 96076, 73127, 65145, 41170, 38496, 68403, 120799, 189090, 17819, 8020,
    24283, 91749, 44712, 187760, 118294, 31491, 167312, 45175, 44535, 29626, 9118, 127581, 18037,
    141811, 178364, 120391, 137959, 86395, 250050, 2769, 73747, 43625, 26498, 184742, 42655,
    164739, 87849, 35356, 193255, 46218, 32683, 60204, 18913, 248590, 79862, 9073, 52014, 128909,
    198858, 174606, 187833, 134331, 45459, 19821, 45506, 60543, 91441, 45520, 151748, 51619,
    101116, 54358, 159821, 92621, 52674, 102538, 3160, 120070, 52758, 160436, 42270, 11916,
    175300, 145598, 66985, 26777, 53941, 101834, 82013, 96359, 113453, 20334, 85046, 142199, 9549,
    32655, 64535, 28583, 175956, 77004, 164256, 91685, 1805, 197566, 117736, 18985, 187813, 81178,
    32193, 60457, 106039, 119228, 80935, 86616, 19977, 69493, 9400, 232897, 192560, 82219, 221361,
    118480, 33821, 46966, 47564, 35513, 3875, 211213, 43979, 196985, 90064, 93318, 197584, 69660,
    127181, 234484, 99717, 250772, 26913, 10621, 187993, 165120, 170937, 165166, 260470, 74684,
    54927, 256364, 125940, 12693, 12731, 155991, 241878, 151626, 20776, 183134, 159257, 118071,
    218811, 262440, 215219, 188111, 106594, 264222, 171476, 14025, 191057, 48358, 131470, 233459,
    110902, 261325, 263121, 199365, 68723, 249087, 111008, 239657, 199449, 139569, 229646, 191334,
    161516, 260948, 107539, 166382, 208281, 123818, 259063, 192965, 147203, 250628, 234526,
    188176, 241733, 245011, 49574, 188202, 146756, 203395, 58040, 16155, 16239, 198490, 215713,
    133697, 237333]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [7, 59097, 64941, 120488, 6844, 25002, 134052, 124870, 31423, 65791, 78207, 40278, 101932, 422,
    31254, 127365, 50327, 188286, 25226, 105835, 31910, 59783, 97546, 98138, 7675, 192238, 1771,
    127417, 164040, 126811, 141274, 44327, 22829, 90710, 91649, 7232, 187391, 187359, 134458,
    1573, 34732, 18686, 82426, 7752, 24298, 1100, 45017, 7647, 7475, 128798, 176654, 31563,
    164297, 157423, 9137, 9768, 86548, 3040, 70416, 126926, 119045, 70467, 248696, 204422, 143743,
    110942, 126216, 94084, 28875, 243688, 245412, 153736]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [77892, 64970, 31254, 30888, 41988, 31230, 7024, 40860, 7145, 189686, 87397, 28908, 33980,
    97619, 25434, 33624, 76899, 42381, 22524, 28456, 31269, 81347, 44235, 28036, 97829, 7232,
    50635, 234023, 188286, 44248, 119184, 126811, 51380, 141831, 188316, 45340, 92004, 96004,
    68423, 17976, 25898, 45015, 59617, 69077, 99001, 72893, 247469, 214785, 188329, 120979, 1771,
    82507, 1076, 1343, 44862, 87616, 188291, 25338, 17774, 8525, 179793, 159777, 102221, 151843,
    182242, 61688, 150066, 9469, 127643, 114334, 71533, 18686, 142224, 107359, 90768, 23136,
    164670, 28941, 24298, 108812, 42400, 128635, 25215, 184426, 43811, 120668, 120688, 174407,
    190009, 134458, 157423, 155370, 2037, 212475, 97984, 176468, 227427, 81525, 147588, 140373,
    142298, 53749, 102442, 3258, 184315, 164993, 187893, 20365, 129722, 130120, 85758, 243250,
    188342, 157581, 142585, 5080, 93830, 14200, 104105, 114056, 37265, 201457, 194988, 231549,
    166462, 57735, 16403]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [59097, 25002, 6844, 22381, 64970, 7024, 172733, 28444, 97619, 28908, 44327, 40278, 28036,
    28456, 42381, 31910, 22829, 31269, 41106, 41078, 33980, 188286, 127135, 234023, 99001, 105835,
    33624, 59783, 141831, 50327, 90710, 50635, 179793, 214785, 134526, 50376, 119184, 108812,
    129335, 38885, 1343, 91649, 175268, 72928, 207087, 69077, 134458, 179424, 34732, 1771, 9865,
    24298, 100155, 137812, 141205, 59617, 89742, 77144, 120376, 8525, 193469, 157423, 2037,
    188784, 212475, 105934, 170234, 9768, 227427, 45999, 109218, 125336, 114402, 142298, 53749,
    68647, 187865, 54013, 164993, 70416, 187893, 54128, 243250, 192662, 197007, 188342, 131395,
    126216, 14200, 114056, 32903, 28875, 243688, 201457, 182726, 153736, 191506, 166462, 57821,
    16403]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [59097, 77892, 25002, 100715, 6844, 95798, 135, 27931, 31254, 189694, 44327, 124870, 31423,
    25434, 28036, 97546, 22524, 184719, 28166, 1343, 50327, 22482, 59198, 188286, 7232, 126811,
    141831, 45017, 90710, 50635, 192238, 247469, 18686, 119184, 44905, 98138, 179150, 59617,
    155370, 102221, 120979, 134343, 3740, 146971, 20377, 142224, 82507, 120834, 188648, 184426,
    135960, 102479, 190009, 164297, 89816, 109552, 225633, 179442, 19917, 140373, 2345, 117764,
    136660, 20365, 91470, 126926, 82465, 130120, 220893, 143743, 247917, 14200, 210420, 165979,
    188698, 245412, 201457, 194988, 188704, 160176, 15762, 199792, 16505]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [167716, 59097, 25016, 63745, 70301, 25002, 22222, 39820, 6884, 180715, 140241, 64970, 127365,
    135, 39900, 172733, 59316, 28036, 40278, 63820, 98127, 31423, 102074, 163987, 7038, 22462,
    50387, 41106, 33624, 18024, 31910, 163283, 65002, 50327, 50376, 24298, 50654, 44606, 34309,
    90727, 188286, 50683, 51356, 24283, 22829, 129335, 29190, 96076, 112932, 114303, 41078, 68032,
    60170, 118294, 120712, 105835, 51202, 89742, 33727, 187760, 59783, 192256, 141811, 50553,
    90710, 7675, 68011, 137812, 44535, 29626, 207087, 187359, 44712, 8276, 100155, 38885, 7647,
    91649, 60287, 1295, 45175, 91749, 65145, 120391, 31563, 179424, 26498, 170234, 182261, 134526,
    101117, 35356, 32683, 120834, 167312, 45017, 65045, 207360, 18466, 219182, 134458, 193469,
    157423, 2037, 188784, 34732, 182246, 60543, 172833, 92587, 10940, 114402, 232897, 106744,
    221361, 142298, 188855, 87837, 197816, 26704, 68647, 102878, 196985, 26852, 82426, 70416,
    114216, 68403, 44862, 7475, 137831, 120827, 248590, 1805, 79862, 176654, 169411, 117805,
    164297, 120376, 89816, 73157, 81170, 60457, 26513, 105934, 121897, 52122, 180957, 19821,
    176665, 125336, 45520, 151748, 119228, 179457, 54358, 86548, 61717, 64488, 41452, 33821,
    92674, 194246, 164624, 96359, 11381, 20334, 142199, 64535, 69660, 11530, 78867, 87454, 136357,
    234484, 10515, 12029, 102945, 217195, 99717, 187993, 12322, 188922, 103320, 229717, 248696,
    27078, 54927, 260203, 194904, 207257, 20776, 93657, 98439, 131470, 210369, 110902, 126216,
    123079, 241919, 111008, 111041, 28875, 229425, 14592, 226758, 245412, 139569, 201457, 265082,
    119140, 182726, 153736, 225375, 250628, 166462, 105109, 254199, 196448, 154251, 202732,
    133094, 28324, 180462, 83743, 189023, 245699, 58040, 140127, 215713, 259096]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26, 7, 6854, 118209, 50279, 120488, 78207, 65791, 22381, 120333, 33551, 134048, 31303, 59468,
    127104, 65, 101932, 193, 124858, 6844, 127135, 855, 17411, 86133, 97546, 164040, 128798,
    34622, 11985, 86185, 28618, 141745, 1929, 198850, 187833, 175899, 82026, 9549, 159604, 40794,
    70467, 36372, 147114, 98833, 110942, 14310, 114056, 224734]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 22381, 44327, 78207, 97619, 6844, 59468, 42381, 22524, 99001, 68328, 89715, 28444, 127135,
    59220, 855, 18170, 78275, 129260, 72928, 179793, 87849, 135856, 69077, 184742, 118480, 26185,
    53749, 101969, 31491, 80741, 164256, 189729, 18913, 25215, 141205, 197566, 2769, 9073, 198850,
    187833, 227427, 45999, 89761, 3160, 120070, 113453, 125730, 54013, 90064, 32655, 93318, 54128,
    10621, 74684, 131393, 114056, 224734, 123818, 259063, 147203, 208320, 231542]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 44134, 118209, 22381, 63830, 6854, 33551, 120333, 33980, 120488, 134048, 59468, 65, 97619,
    22524, 187, 193, 127453, 127135, 124858, 86133, 72928, 855, 17411, 167251, 129260, 169958,
    101969, 141745, 146789, 11985, 90158, 101932, 77004, 86185, 28618, 141205, 197566, 1813,
    91936, 194483, 163107, 45999, 35593, 40794, 11630, 74684, 104105, 114056, 116938, 144032,
    33900]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 64941, 118209, 120488, 31303, 101932, 134052, 78207, 65791, 124858, 44327, 29217, 129260,
    50610, 25226, 6844, 59220, 25077, 78659, 7752, 28941, 97546, 193, 28618, 25215, 164040, 9116,
    33594, 127417, 86185, 120799, 189729, 128798, 187391, 28738, 1929, 198858, 187833, 3040,
    120070, 46218, 118728, 175899, 9549, 93318, 126926, 70467, 195099, 98833, 110942, 161516,
    147203]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 167712, 59097, 6854, 64941, 25008, 6844, 100715, 39820, 120488, 25002, 27931, 180715, 31303,
    135, 22482, 101932, 31423, 50376, 31254, 127417, 188286, 124870, 33594, 28166, 59235, 44327,
    163283, 25077, 34261, 51280, 422, 164040, 126811, 50746, 44653, 227112, 78275, 65035, 29217,
    189187, 7232, 41180, 78659, 18024, 40532, 60287, 60006, 68015, 91749, 44712, 192238, 43625,
    51775, 193, 120834, 44905, 18037, 173988, 189729, 97546, 98138, 1929, 118708, 198858, 187837,
    26513, 163107, 69337, 18686, 173177, 82426, 20377, 24473, 80741, 45017, 164264, 65045, 18420,
    117699, 250050, 190009, 164297, 1581, 2904, 182372, 164454, 26077, 26089, 101116, 129952,
    73609, 46158, 164739, 137628, 221361, 175131, 11022, 81828, 87849, 3740, 46218, 146971, 85046,
    164993, 142199, 9549, 62001, 106004, 93318, 91470, 69660, 126926, 82465, 234484, 93355,
    130120, 10549, 70467, 26913, 106021, 10621, 148246, 143743, 158132, 110942, 204643, 199365,
    199379, 128180, 165994, 206917, 201457, 161516, 123818, 259063, 194988, 15421]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [50279, 22222, 30875, 136246, 118209, 40278, 127365, 158467, 163987, 38539, 179150, 25230,
    78780, 154, 17185, 29486, 50654, 124858, 17157, 367, 31910, 78321, 137687, 51457, 9137,
    125821, 120504, 28618, 72919, 72443, 7647, 60301, 59708, 34717, 35264, 164430, 34732, 189934,
    26498, 117764, 226619, 32683, 175962, 99717, 134634, 248696, 221597, 222520, 165672, 126216,
    228969, 233559, 187573]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22222, 95798, 136246, 38496, 158467, 154, 76850, 179150, 187747, 25230, 68328, 98116, 59220,
    78321, 29486, 50654, 28036, 119184, 72919, 1295, 34476, 51457, 102162, 9118, 155370, 189934,
    163758, 52194, 127181, 125821, 175956, 82507, 120502, 59708, 65145, 102221, 106039, 69493,
    78071, 117764, 196985, 20365, 142224, 99717, 165701, 173285, 223726, 207971, 210420, 199449,
    233559, 166382, 37646]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [50279, 22222, 118209, 40278, 127365, 6884, 7038, 50387, 78780, 68328, 7752, 50683, 187747,
    124858, 31910, 29486, 25230, 9118, 28618, 7675, 50654, 9137, 24298, 128798, 65145, 120391,
    34732, 26498, 9400, 164732, 117764, 196985, 175899, 226619, 32683, 119045, 175956, 99717,
    248696, 221593, 140642, 222520, 165672, 126216, 111008, 94084, 187573, 250628]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [50279, 30875, 136246, 135850, 76872, 127365, 158467, 179150, 99315, 76850, 17185, 25230, 78780,
    98116, 7084, 367, 31910, 29486, 34476, 51457, 154, 17157, 29469, 184959, 189934, 52202,
    125821, 68328, 78321, 28618, 7647, 59708, 102162, 26498, 140373, 33795, 35747, 117764, 30146,
    159099, 20798, 221597, 165672, 126216, 199449, 233559]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [63733, 25003, 169382, 39820, 179079, 167117, 85, 44170, 189686, 28908, 89677, 7145, 188286,
    22409, 68328, 28506, 187, 178289, 44235, 59316, 59178, 65836, 44440, 25077, 22462, 87397,
    84400, 80696, 17154, 63820, 29217, 18037, 1127, 81470, 84622, 189743, 68011, 179847, 115115,
    34137, 125047, 34146, 7871, 137740, 72392, 247330, 50746, 28525, 78297, 162923, 97855, 157037,
    22524, 187725, 59617, 151105, 7512, 238664, 78220, 137833, 128635, 27988, 119674, 200638,
    91649, 86470, 119184, 1343, 68134, 120774, 18366, 102179, 129316, 137812, 95854, 200698,
    40310, 17619, 25215, 170110, 738, 189795, 192238, 42236, 7169, 85669, 43574, 8178, 42364,
    136747, 187760, 24541, 91741, 73127, 125031, 72989, 156561, 84386, 60204, 46393, 25561,
    117549, 193057, 17404, 31950, 72893, 193438, 141831, 134071, 17976, 188648, 24147, 194018,
    64309, 189763, 60147, 207239, 134117, 70336, 41180, 25898, 43811, 25338, 29517, 174407,
    121199, 179793, 125500, 8834, 121861, 174606, 145494, 169064, 71259, 164384, 9662, 180792,
    8525, 73747, 43625, 9118, 19087, 2121, 189935, 125547, 162944, 151843, 214785, 187833, 225143,
    151942, 142366, 32123, 60997, 176468, 8898, 96156, 189952, 66182, 164478, 121413, 136327,
    189910, 190009, 194466, 1908, 89817, 79764, 125526, 164696, 53522, 45377, 2255, 8535, 107759,
    120416, 64453, 155242, 51855, 164577, 184757, 187778, 96446, 69484, 45544, 174265, 51619,
    92210, 80918, 190175, 192589, 147771, 80979, 190204, 66925, 150066, 130120, 53239, 86595,
    175995, 248590, 189882, 73252, 71082, 34605, 87688, 26436, 184969, 2149, 64416, 45520, 225633,
    73545, 172833, 89853, 86537, 66403, 32258, 81217, 9400, 52664, 138456, 79003, 61674, 26705,
    114534, 211197, 73878, 248446, 54465, 184079, 52967, 66559, 11470, 35564, 31054, 163382,
    169025, 217480, 185242, 60590, 90768, 60598, 24473, 190208, 127144, 3542, 99747, 127950,
    79475, 86107, 138288, 145735, 145531, 175367, 222529, 128909, 159105, 138372, 137916, 190297,
    101128, 65251, 10991, 52235, 33821, 74265, 47072, 151052, 81967, 136931, 190099, 127913,
    96862, 99654, 187865, 20330, 190319, 142182, 54013, 137647, 61918, 173141, 90087, 20365,
    54127, 147978, 100887, 65265, 122122, 54551, 53348, 4027, 35673, 23611, 77438, 42534, 109535,
    176902, 39284, 11798, 92533, 71348, 9611, 1877, 9865, 19977, 61111, 146678, 125706, 190265,
    145590, 69599, 68144, 73975, 20264, 3869, 227266, 32613, 66196, 39944, 190329, 145505, 127691,
    100536, 217195, 99513, 122399, 164686, 117946, 264367, 12243, 190373, 221463, 260692, 190387,
    200990, 154805, 12350, 157581, 136677, 35924, 118369, 109745, 262614, 257497, 27102, 140570,
    262541, 262101, 135057, 229246, 136397, 227523, 195706, 248718, 177128, 55155, 190576, 223902,
    83009, 71845, 122501, 4579, 253053, 55255, 235563, 229751, 114690, 215008, 237118, 177266,
    190614, 190630, 83110, 233268, 55389, 85903, 163630, 130850, 198380, 135157, 148246, 20740,
    248802, 190672, 203725, 236780, 219511, 192814, 183134, 202267, 190796, 148291, 139088,
    147350, 103772, 165661, 201385, 5142, 159257, 222882, 241612, 5213, 263619, 259540, 62610,
    190981, 55932, 183095, 190997, 183627, 157956, 48115, 239371, 153104, 246222, 175389, 191008,
    231095, 21099, 203803, 186225, 196051, 93830, 191024, 48330, 196072, 159667, 147105, 43060,
    56319, 244653, 56343, 147387, 67425, 37076, 97047, 229988, 245350, 181585, 200407, 208026,
    94079, 65690, 75280, 191139, 139318, 232221, 191155]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [224706, 223947, 37265, 262573, 217208, 48388, 139383, 223096, 128202, 223111, 37305, 144100,
    131782, 238777, 237907, 48491, 224779, 21487, 5657, 166050, 230685, 186336, 144168, 5719,
    194417, 191222, 5730, 197922, 191258, 56598, 262587, 114928, 230040, 230056, 94211, 99113,
    230702, 216574, 196251, 147164, 80430, 216625, 139530, 191311, 201459, 75548, 177773, 67582,
    253233, 264184, 177793, 166167, 188483, 191360, 5987, 260948, 244903, 227776, 132394, 153648,
    37501, 220777, 21546, 132462, 174167, 258008, 191411, 137232, 221800, 136483, 208254, 94625,
    260143, 166382, 119330, 100935, 72203, 231985, 37627, 15320, 104800, 233661, 209038, 57255,
    57275, 191484, 106485, 117407, 231549, 186613, 128359, 72250, 262363, 57398, 126475, 172088,
    234276, 29094, 191561, 124052, 259421, 57467, 49169, 248016, 57490, 124115, 111651, 191616,
    191648, 49251, 128461, 191679, 191692, 166504, 191708, 243085, 27707, 33267, 176125, 57735,
    49570, 191797, 57821, 77816, 57824, 196589, 57941, 168276, 87160, 191824, 251559, 162848,
    233021, 205320, 178082, 57984, 230973, 251572, 191868, 49767, 105299, 191944, 37992, 218200,
    133614, 191971, 248037, 41873, 192003, 262254, 174332, 192025, 243988, 58603, 133789, 105637,
    76601, 200070, 214251, 105684, 192159, 33501, 84068, 58827, 140201, 126695, 205720, 150881,
    30810, 84087, 235289, 254162, 50155, 202971, 231696, 95716, 162207, 50216, 149780, 87339,
    162887, 192198, 210711]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 25016, 22222, 42307, 59108, 28368, 70301, 59220, 16982, 120531, 42329, 44216, 192211,
    50387, 16996, 78659, 28456, 38545, 39900, 29150, 17320, 29417, 17795, 76899, 28036, 78596,
    38496, 91537, 72666, 97829, 44653, 59576, 50635, 68313, 156709, 31930, 25434, 189090, 72448,
    108858, 17099, 50610, 163676, 51055, 65145, 42381, 44535, 50654, 78641, 51380, 28207, 18170,
    472, 115170, 120668, 231714, 8020, 71065, 169953, 120688, 78557, 167786, 51484, 18208, 192256,
    38628, 7475, 29620, 28102, 147714, 163758, 68788, 95952, 65853, 22953, 18913, 1251, 175268,
    178336, 91675, 91685, 84829, 188291, 9623, 2037, 32193, 45340, 97984, 188329, 155835, 45891,
    71209, 87849, 47508, 96331, 54181, 141811, 120752, 1295, 178364, 1805, 108900, 79862, 184853,
    3679, 136806, 157423, 66105, 184985, 192320, 69449, 80855, 120979, 38806, 121012, 197792,
    45920, 29997, 26552, 77251, 52674, 114511, 109111, 130041, 79033, 96772, 127900, 87956, 9549,
    28583, 185218, 229106, 192627, 92992, 23136, 119065, 118294, 120799, 42400, 120391, 207360,
    61370, 86395, 2769, 121798, 108912, 107097, 129825, 1585, 18525, 159777, 77056, 194067,
    201879, 25809, 69493, 109592, 47372, 82219, 54358, 164739, 228027, 61688, 190187, 46901, 3160,
    194224, 120070, 53749, 240363, 10156, 217015, 3774, 175300, 35832, 92486, 109008, 92899,
    43979, 113453, 197779, 42744, 101853, 196985, 3948, 26852, 82017, 32655, 19433, 192458, 54066,
    142224, 226422, 69660, 11516, 93342, 53250, 164670, 85758, 31094, 74097, 71676, 28263, 69238,
    176683, 226448, 128643, 2580, 18832, 96922, 134405, 71705, 69377, 20476, 82142, 115819, 12155,
    217504, 220664, 165166, 77593, 238918, 39374, 261924, 20679, 241878, 69836, 192784, 229939,
    194921, 190721, 55546, 20776, 152619, 153092, 233459, 165768, 5380, 197880, 107439, 98833,
    110870, 221696, 122983, 233489, 56354, 93977, 143906, 14200, 208010, 192927, 27475, 230071,
    232792, 186437, 235627, 75576, 254029, 242534, 254584, 173367, 228632, 75648, 204962, 132282,
    107539, 100057, 235121, 192965, 70037, 192988, 208320, 216228, 15421, 40353, 75947, 199696,
    166462, 231581, 263707, 57505, 244761, 139782, 6586, 212078, 193018, 255426, 193198, 95007,
    198466, 43331, 97295, 118658]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [167716, 77892, 24014, 180719, 63911, 167168, 95798, 259, 78275, 68981, 167836, 368, 179031,
    8362, 125, 24067, 50338, 30913, 59533, 193027, 28446, 328, 59411, 167312, 69077, 24283,
    108753, 31422, 31269, 64977, 134431, 65940, 72758, 1319, 162268, 99378, 92004, 45830, 184565,
    25360, 28941, 68403, 31491, 65077, 1405, 77144, 66171, 1996, 212475, 2956, 163730, 152152,
    82013, 82507, 113620, 77004, 172804, 1304, 45034, 27973, 8459, 137959, 250050, 164322, 84558,
    73771, 45640, 157268, 155484, 185004, 137552, 1720, 185094, 107225, 192389, 178427, 198237,
    11073, 35356, 146953, 3325, 125821, 99717, 256364, 192712, 142585, 222735, 262048, 29320,
    196128, 263121, 114056, 100898, 192928, 168600, 191334, 217969, 153760, 211965, 210556,
    250628, 186635]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [167716, 77892, 101931, 63911, 114174, 95798, 124871, 107144, 40770, 6988, 6843, 320, 180719,
    70579, 28446, 154, 59356, 31905, 125, 76850, 40509, 34016, 113599, 32002, 22696, 17008, 70632,
    42016, 69077, 6913, 31269, 17375, 51184, 31422, 17275, 368, 45830, 22805, 25360, 101969, 7957,
    69061, 28677, 72945, 1996, 193663, 193238, 69542, 61979, 488, 183029, 50530, 7770, 1095,
    80750, 164264, 66134, 25551, 1361, 29677, 100971, 248510, 135960, 1813, 192479, 184471,
    179424, 26454, 69438, 72480, 38954, 194220, 100186, 189863, 1720, 34976, 11812, 198237,
    174023, 151181, 115525, 197612, 115383, 2345, 96595, 96625, 40083, 193276, 208859, 211212,
    52946, 183358, 71598, 140516, 184321, 82457, 35586, 142532, 99885, 110943, 237864, 56459,
    94465, 189670, 250628, 30608]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [167716, 101931, 24014, 167168, 95798, 114174, 6988, 40279, 179029, 107144, 167836, 59300,
    70579, 24075, 368, 125, 193027, 50338, 42342, 76850, 113599, 108753, 98127, 70632, 7520,
    59533, 69077, 22696, 25360, 119014, 65077, 488, 25259, 167312, 84592, 1319, 70726, 31269,
    45084, 101969, 68423, 50530, 129335, 65051, 51249, 1448, 69438, 92004, 193663, 182242, 100186,
    1720, 197612, 71598, 234484, 234109, 31422, 184565, 77004, 7770, 98141, 59830, 86497, 1813,
    77144, 179424, 45640, 188784, 45749, 51738, 26513, 189865, 105934, 34976, 91915, 216889,
    46598, 198237, 115383, 35356, 96595, 182424, 3325, 90962, 193276, 208859, 183358, 184321,
    65569, 154799, 254839, 12610, 142585, 244141, 264351, 79256, 163845, 196128, 131515, 255099,
    110958, 192928, 148626, 166209, 250628, 30612]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [167712, 77892, 63976, 180719, 63911, 95798, 124871, 31254, 259, 107144, 78275, 6988, 6843, 154,
    328, 59356, 368, 179031, 76850, 31905, 22696, 17008, 42016, 193027, 59411, 96061, 59533,
    24283, 6913, 28446, 167312, 126811, 17375, 192246, 51184, 45830, 64977, 25360, 113620, 7770,
    1319, 1361, 34348, 120808, 96234, 28677, 184426, 176638, 65077, 1405, 195465, 1996, 193663,
    2956, 65554, 77004, 50530, 172804, 1095, 45034, 66134, 100971, 135960, 137959, 8663, 28917,
    122265, 72480, 9749, 38954, 194220, 194502, 140373, 11812, 174023, 193234, 2345, 69542, 28239,
    40083, 211212, 151196, 66586, 71598, 61979, 35586, 195072, 201050, 253447, 48346, 263121,
    193529, 192928, 94467, 189670, 263802, 210556, 184008]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 167716, 59108, 77892, 28368, 25041, 70291, 6843, 24026, 114174, 101931, 124871, 97492,
    23997, 125, 39900, 192221, 28448, 70579, 44216, 320, 22530, 6988, 16996, 40524, 107144, 25360,
    154, 31422, 72666, 22805, 368, 44451, 180719, 97829, 76850, 22696, 70632, 141241, 42350,
    175796, 488, 44535, 29445, 119014, 189090, 113296, 156709, 42016, 22550, 158917, 70715,
    163668, 194695, 86254, 8287, 472, 45610, 64279, 7636, 50723, 119830, 34016, 72928, 32002,
    25434, 87423, 50654, 28677, 162778, 188291, 69170, 164120, 51184, 210084, 17179, 51484, 40543,
    50530, 50862, 17375, 29620, 78655, 51380, 44692, 120688, 194061, 63859, 31468, 51096, 91864,
    137976, 45336, 121012, 180764, 18183, 60038, 7957, 7770, 66134, 141811, 38628, 17592, 114284,
    69061, 96061, 248510, 135960, 1805, 8663, 117699, 121764, 52401, 184471, 125222, 51683, 69438,
    35251, 2848, 193663, 77056, 72480, 107279, 188329, 194220, 26499, 99019, 189863, 195478,
    34976, 140443, 198237, 52202, 174023, 183287, 193238, 61688, 2345, 69542, 96595, 151039,
    165039, 47508, 215969, 85857, 107802, 82017, 61983, 155216, 157364, 157477, 184321, 18759,
    35189, 73694, 95952, 183029, 1095, 80750, 44905, 164256, 25551, 45270, 1813, 184853, 207360,
    136575, 200880, 34947, 38668, 136806, 102699, 42434, 168459, 1996, 155479, 125476, 2103,
    179743, 174289, 175923, 28137, 2239, 69449, 201879, 45866, 163758, 19748, 91915, 77251, 11812,
    117813, 52591, 192559, 115525, 52674, 109111, 102425, 3183, 11858, 129669, 40083, 96772,
    179542, 10208, 127890, 183358, 121530, 173175, 92942, 173197, 93342, 128996, 127181, 82457,
    211233, 108566, 35586, 92992, 70472, 164670, 142020, 231341, 193782, 165166, 251886, 4297,
    199085, 252571, 55072, 171032, 193846, 130775, 156015, 261924, 20679, 263556, 209365, 110182,
    181489, 265100, 192867, 101286, 247361, 193903, 143705, 131470, 211428, 253466, 118123,
    146025, 237864, 56459, 176583, 192927, 146045, 132031, 117209, 132251, 173367, 243364, 97220,
    211921, 70037, 250628, 186627]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [16815, 95798, 22222, 98127, 17008, 40509, 25259, 65939, 6913, 59356, 31767, 179029, 120668,
    38545, 51055, 28721, 76899, 42381, 98156, 180748, 18170, 118294, 91802, 129361, 59576, 26865,
    107612, 126885, 28446, 31269, 17275, 101969, 1027, 9623, 61370, 9137, 26513, 1720, 170452,
    201788, 85758, 12155, 55135, 88534, 194904, 107439, 255099, 192965, 153882]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [31759, 16815, 23970, 22222, 70317, 98127, 7084, 16938, 17008, 86142, 76899, 59356, 25259,
    65895, 28721, 91802, 164221, 129361, 124931, 163425, 26865, 31269, 17185, 78740, 118294,
    65153, 101969, 65939, 170059, 1027, 98156, 183212, 195465, 192438, 201788, 234147, 119140,
    192965, 163263]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [31759, 16815, 22222, 31767, 98127, 42010, 59530, 25259, 65895, 28721, 76899, 65939, 42381,
    167275, 51055, 22640, 91802, 71394, 28583, 26865, 107612, 221, 31269, 78740, 118294, 101969,
    1027, 98156, 120714, 78842, 9137, 92005, 170452, 201788, 197878, 255099, 93963, 119140,
    192965]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [6861, 22274, 95798, 6913, 444, 17008, 65939, 91849, 59867, 31767, 172804, 126885, 44344, 86142,
    59356, 120668, 28721, 273, 17320, 65153, 98156, 29124, 1224, 129361, 180748, 124931, 107595,
    163425, 28446, 16938, 78740, 43451, 170059, 18345, 170072, 96117, 34348, 100971, 68454, 89802,
    69417, 195465, 100801, 183061, 82219, 26676, 89968, 150379, 73621, 96625, 23498, 192438,
    93318, 201788, 134625, 93016, 197015, 193125, 55135, 194902, 256199, 177832]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 167716, 22222, 28368, 70301, 6843, 16982, 40770, 6988, 114174, 101931, 28456, 44216, 40279,
    125, 39900, 70579, 179029, 192221, 40509, 16996, 29150, 107144, 78658, 97829, 70632, 98127,
    25259, 488, 25360, 154, 76899, 42342, 76850, 44451, 22696, 368, 50683, 51017, 180719, 156709,
    119014, 31930, 31225, 91864, 91802, 7520, 189090, 163676, 68313, 59576, 50610, 140289, 22550,
    102138, 209173, 44692, 50635, 44535, 17375, 50654, 69077, 31422, 221, 115170, 113599, 28207,
    18170, 167786, 118294, 40543, 50530, 42381, 65853, 162778, 29677, 70726, 184670, 78641, 17275,
    24075, 25434, 183029, 60761, 24331, 98141, 175276, 1271, 125167, 120714, 84829, 31269, 101969,
    60038, 1027, 84592, 141811, 38628, 22953, 50723, 65051, 29620, 248510, 45336, 26513, 105934,
    115383, 95952, 18183, 51096, 7957, 44905, 59830, 1813, 184853, 207360, 121764, 61370, 136575,
    34947, 184471, 115368, 157423, 168459, 9137, 69438, 2037, 125476, 193663, 77056, 107279,
    45749, 188329, 194220, 100186, 189863, 1720, 60977, 121012, 140443, 29997, 19748, 52674,
    193238, 61688, 185317, 52265, 85871, 107318, 183358, 9549, 61979, 28583, 11538, 12012, 118804,
    107612, 7770, 80750, 69061, 33685, 77144, 42434, 77190, 107089, 18497, 26454, 159777, 174289,
    192320, 194067, 46554, 34976, 197792, 45920, 91915, 216889, 77251, 198237, 197612, 35356,
    65509, 138465, 194224, 200113, 174572, 151039, 11848, 53749, 240363, 69220, 147668, 96772,
    127621, 72530, 35832, 121986, 193276, 107819, 195552, 197783, 71598, 2510, 121530, 192458,
    54066, 187878, 197584, 93342, 157477, 184321, 82457, 54181, 234109, 70472, 164670, 28593,
    115819, 12155, 130345, 82777, 204206, 165166, 54943, 28797, 4297, 146470, 234930, 90260,
    119440, 236737, 90342, 110037, 90360, 142823, 210001, 69836, 209365, 194904, 55535, 151626,
    181356, 79256, 116659, 193369, 21044, 201409, 153176, 131470, 118123, 197878, 110870, 110943,
    255099, 93963, 237864, 56459, 256047, 94261, 163337, 112983, 194432, 67557, 104517, 132251,
    173367, 75648, 204962, 166209, 132282, 15021, 192965, 191452, 97216, 6369, 70037, 6421,
    250628, 195156, 30612, 199696, 166462]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [59108, 63830, 24014, 50387, 120531, 7024, 22640, 28036, 42010, 50338, 127443, 59214, 38545,
    231714, 59783, 78596, 51055, 59220, 64060, 65077, 194483, 472, 167312, 129335, 27973, 72448,
    51249, 51380, 8296, 65145, 9623, 51738, 46598, 115525, 114511, 38496, 120799, 168807, 17592,
    112336, 184645, 7475, 18913, 18368, 8020, 758, 45347, 184985, 120979, 194502, 52122, 228027,
    87849, 109111, 11088, 190187, 3774, 127890, 35087, 142224, 185218, 11506, 229106, 130096,
    234484, 203733, 53250, 65569, 204084, 12610, 39374, 261924, 20679, 20776, 264450, 163845,
    196128, 131515, 192928, 228632, 148626, 194581]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [31759, 16815, 25041, 63830, 42010, 65895, 22640, 22530, 22805, 70715, 59530, 167275, 17179,
    175796, 51055, 97492, 129335, 64279, 51380, 120688, 8296, 71394, 107802, 72411, 41330, 66134,
    7636, 168807, 900, 38902, 18368, 102358, 78842, 194061, 155479, 92005, 45347, 28137, 79789,
    99019, 52202, 92783, 109399, 127890, 35087, 234484, 35586, 35189, 193903, 93982, 158827,
    192927, 146045, 166392, 211921]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31759, 22381, 25041, 63830, 24014, 141093, 7024, 120531, 22640, 59719, 42010, 59783, 18127,
    28036, 59530, 167275, 234, 38902, 99019, 59214, 167312, 129335, 113049, 78842, 46598, 107802,
    72411, 120799, 51113, 45040, 25551, 168807, 90710, 184645, 18368, 60287, 758, 8296, 102358,
    157269, 45347, 79789, 51738, 115525, 11048, 11088, 216070, 26744, 92783, 42493, 26245, 35087,
    3983, 170609, 130096, 234484, 203733, 35189, 186000, 152971, 264454, 145963, 203391, 196128,
    163568, 192928, 228632, 148626, 194587]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [59108, 77892, 124871, 25041, 31767, 59214, 320, 28036, 72666, 22530, 38545, 231714, 8287,
    59220, 17008, 51055, 22805, 31468, 7475, 34016, 42016, 120688, 194061, 99019, 472, 70715,
    64279, 7636, 25551, 120668, 65145, 135960, 9623, 1996, 35251, 72480, 115525, 96331, 51484,
    180764, 66134, 120799, 17592, 18913, 45270, 188291, 51380, 52401, 69449, 120979, 52122, 11812,
    228027, 109111, 146958, 10156, 3774, 127890, 42744, 82017, 142224, 35586, 77593, 252571,
    261924, 20679, 190721, 20776, 158654, 193903, 107439, 192927, 228632, 106233, 211921, 189670,
    63288]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 167716, 22274, 77892, 59108, 28368, 95798, 6843, 29124, 31767, 24026, 126885, 180719,
    78659, 6988, 320, 39900, 44216, 16996, 6913, 17008, 76872, 76850, 259, 107144, 154, 22696,
    38545, 28446, 28036, 239189, 72666, 17320, 29445, 194697, 22805, 76899, 91537, 17430, 156709,
    175796, 96234, 44344, 472, 59356, 97829, 113620, 164211, 50629, 42016, 25434, 172804, 163668,
    17375, 158917, 31905, 28677, 176638, 233201, 32002, 40543, 96061, 120668, 60082, 192246,
    51184, 28721, 51484, 7770, 66134, 120752, 44927, 189090, 188291, 113598, 194720, 1095, 17592,
    41245, 188671, 1361, 180748, 78655, 51380, 71065, 100971, 120688, 182224, 195465, 1585,
    155835, 115383, 96331, 93382, 95952, 18208, 44905, 50862, 114284, 129361, 51280, 184670,
    135960, 1805, 89874, 51917, 108900, 137959, 51683, 134468, 2037, 2848, 193663, 97984, 72480,
    69449, 68126, 121012, 34976, 138086, 11812, 140465, 174023, 193238, 2345, 69542, 89968,
    150379, 47508, 52843, 147408, 211212, 61979, 142232, 54181, 50530, 25551, 164129, 34348, 8663,
    34947, 69417, 136806, 1996, 158533, 179743, 174289, 45749, 2239, 38954, 80855, 194220, 193484,
    170452, 187432, 73383, 178427, 25843, 149377, 129952, 112494, 82219, 228027, 194224, 102425,
    66892, 130041, 96625, 28239, 10120, 10156, 40083, 3774, 114334, 192438, 82385, 109008, 127900,
    26852, 71598, 92942, 93318, 87974, 226420, 53250, 134906, 194831, 193782, 193125, 264923,
    142532, 77593, 199085, 4540, 151612, 261924, 194902, 110182, 194921, 55546, 20776, 249054,
    193369, 192867, 36828, 201050, 153092, 226676, 48182, 193908, 42909, 48301, 48346, 211428,
    183633, 256199, 56354, 239978, 14200, 237864, 192927, 104259, 243161, 94465, 192965, 261730,
    169252, 219924, 189670, 216228, 263802, 184008, 172056, 226896]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [23970, 70579, 59220, 25016, 31254, 192221, 44203, 78275, 40524, 28166, 179031, 63976, 78557,
    51055, 70995, 33995, 64977, 118294, 78596, 44692, 59411, 44653, 184426, 18170, 41079, 65145,
    200726, 8020, 220854, 135888, 22953, 1224, 91675, 126811, 207360, 125222, 107097, 159777,
    9749, 101643, 140373, 147913, 52674, 175300, 52956, 151196, 113453, 87956, 127703, 130435,
    200262, 194207, 67405, 233489, 208010, 107539, 75947, 166462]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [6861, 23970, 25041, 97492, 70579, 28166, 192221, 40524, 44203, 23997, 16938, 91849, 31422,
    70995, 368, 65153, 98156, 33995, 22530, 141241, 90907, 69170, 44692, 63863, 135888, 78740,
    38894, 81373, 162778, 8287, 79943, 165039, 25360, 18183, 183029, 64271, 170059, 7957, 1224,
    91675, 45270, 180174, 207360, 102699, 2103, 107279, 179862, 183061, 38806, 91915, 192559,
    32277, 183287, 129669, 221398, 52956, 151196, 163425, 93342, 127703, 18759, 197015, 55135,
    193280, 80125, 107415, 193878, 194207, 240516, 113564, 132031, 195190, 211921]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [25041, 70301, 59220, 22222, 70579, 25016, 192221, 40524, 31422, 51055, 368, 22530, 118294,
    141241, 44535, 44692, 18913, 8287, 18170, 25360, 69061, 50654, 162778, 248510, 87956, 11538,
    78557, 183029, 7957, 22953, 91675, 45270, 50610, 207360, 125222, 102699, 107097, 125258,
    107279, 188329, 212304, 77251, 192559, 52674, 175300, 221398, 52956, 113453, 93342, 157477,
    82457, 85758, 12155, 165166, 194207, 233489, 132031, 173367, 15021, 106980, 211921, 70037]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23970, 97492, 234, 25016, 31254, 7053, 78275, 179031, 28166, 16938, 40524, 59495, 44203, 70995,
    63976, 78557, 65153, 64977, 91849, 90907, 7873, 43439, 38894, 165039, 33995, 135888, 59411,
    170059, 44692, 71401, 176695, 200726, 9749, 183029, 64271, 7957, 72919, 162778, 180174,
    200880, 125222, 107097, 157249, 155370, 101643, 183061, 79943, 91915, 140373, 46142, 61653,
    81865, 175300, 221398, 151196, 224161, 113453, 200243, 127703, 195072, 130435, 197015, 67405,
    225567, 153226, 113564, 149629, 265118, 107539, 144486, 75947]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [167716, 70301, 28368, 24014, 22381, 28410, 23997, 16982, 33980, 91497, 114174, 125, 59214,
    40278, 97619, 59316, 33624, 39900, 179029, 187, 28444, 188286, 50387, 120531, 22409, 31422,
    221, 22462, 30913, 98127, 149843, 76872, 59220, 65836, 192211, 25173, 184567, 29150, 24067,
    188723, 22589, 25129, 28036, 31269, 167786, 7871, 207057, 203140, 60204, 173978, 25290, 18913,
    59576, 50635, 44535, 163676, 68351, 72392, 78596, 99001, 175830, 168407, 70653, 188748, 28207,
    8178, 68625, 40473, 89715, 86053, 68403, 192256, 17619, 113599, 17916, 101969, 1076, 17592,
    91864, 115170, 184645, 65077, 72928, 70726, 69077, 8296, 149242, 156569, 108812, 7475, 24283,
    114303, 145456, 118294, 167312, 102138, 8020, 1304, 24331, 91649, 86227, 29626, 84829, 134071,
    72475, 42381, 86217, 65853, 44939, 141811, 59783, 129335, 34622, 9239, 195344, 163766, 248590,
    34605, 64341, 1448, 164384, 2769, 164322, 179424, 99378, 43647, 66714, 179797, 2037, 188784,
    60444, 9172, 169567, 182242, 26513, 1720, 71445, 195401, 120416, 19821, 227427, 45999, 169495,
    221022, 219197, 158544, 92355, 92210, 69220, 87956, 32655, 64535, 31491, 197566, 77144, 79862,
    169048, 86395, 169411, 38667, 120376, 149292, 180464, 149300, 108912, 9073, 157423, 45640,
    187813, 164520, 2848, 192320, 212475, 45416, 60959, 51738, 189863, 105934, 42474, 45919,
    66182, 180957, 101004, 146702, 184765, 201992, 187778, 45548, 241179, 172833, 19295, 192389,
    92600, 84714, 118482, 41409, 41442, 26185, 96595, 25856, 174040, 53749, 187844, 102442,
    195411, 3325, 175300, 107318, 195552, 145505, 119380, 173156, 142210, 9549, 107359, 69660,
    54127, 147978, 93342, 32683, 87454, 136357, 230853, 107612, 38885, 192479, 32193, 19087,
    189935, 73518, 18545, 34976, 194502, 151991, 9865, 196936, 73609, 61111, 218622, 194593, 9986,
    142298, 138456, 11125, 194224, 92674, 240363, 46966, 46999, 217015, 47072, 182424, 92791,
    66985, 96774, 128967, 109365, 109384, 193276, 92863, 145678, 66196, 86756, 92488, 211213,
    101834, 66120, 101245, 105969, 125730, 26852, 53058, 10381, 54066, 187893, 169025, 151245,
    54128, 11538, 112553, 23542, 60622, 175956, 130120, 151249, 112564, 151766, 198237, 87837,
    35356, 11088, 127621, 118541, 47163, 53020, 121506, 142182, 90087, 11522, 100536, 234484,
    107087, 182493, 217490, 204084, 242251, 228249, 74487, 170846, 256989, 115974, 54717, 74537,
    116011, 138612, 256775, 190424, 170937, 27078, 116124, 116132, 71769, 190475, 257501, 248167,
    28812, 195693, 142585, 125940, 39374, 195706, 248718, 4495, 167420, 122501, 122526, 165354,
    36198, 222560, 4659, 118864, 232356, 130810, 254306, 195792, 83052, 110037, 118399, 159634,
    74750, 91161, 90401, 127229, 248827, 192784, 151626, 246167, 206568, 229939, 190721, 20776,
    186000, 55833, 62600, 47962, 224497, 264450, 5213, 192867, 171442, 215223, 131395, 135316,
    195994, 196005, 116713, 201409, 153134, 160945, 196032, 143635, 196051, 75246, 163845, 200830,
    159524, 143774, 143788, 196099, 43060, 196128, 197880, 131515, 110870, 159302, 135354, 196144,
    196179, 255099, 123079, 208008, 139299, 21418, 104105, 79382, 191139, 114056, 14331, 68742,
    144032, 244350, 192928, 262573, 79406, 201446, 260038, 107457, 188699, 14592, 14620, 137173,
    179602, 139471, 249160, 186423, 161442, 179791, 198148, 226758, 196266, 48852, 181668, 194547,
    254584, 148599, 104517, 188483, 104550, 148626, 196309, 166382, 188165, 119140, 222302, 6278,
    6306, 229217, 188537, 235121, 15318]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [191484, 147203, 208320, 15385, 243815, 250628, 189392, 30608, 194999, 257399, 191561, 106522,
    206944, 229611, 113763, 108002, 154010, 49442, 67724, 261564, 76090, 196448, 76097, 154251,
    176107, 176125, 253119, 196490, 196506, 188202, 133218, 97314, 144816, 180462, 196539, 186857,
    196556, 49695, 33346, 254226, 196572, 218155, 196579, 245699, 196623, 178071, 251480, 196634,
    159698, 21759, 148914, 49842, 126569, 235416, 23861, 105431, 124350, 262727, 196677, 201697,
    196709, 37992, 218200, 33463, 63536, 178187, 249364, 218253, 260350, 196745, 259096, 79437,
    187084, 58603, 38228, 263713, 201647, 154474, 133866, 244017, 89475, 105684, 192138, 22039,
    145288, 240235]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [25002, 25016, 63830, 22222, 22320, 56, 169382, 6884, 78319, 63911, 64970, 16974, 70575, 158460,
    150449, 180715, 64002, 140241, 167207, 59468, 7024, 65002, 50327, 41106, 33636, 135856,
    127135, 107144, 50376, 38496, 28892, 63820, 172804, 31225, 24147, 22727, 50513, 31910, 59448,
    129260, 28481, 118228, 68997, 197576, 33727, 137812, 141205, 90727, 1356, 1295, 25215, 78348,
    89742, 60170, 60741, 22829, 18024, 59636, 17785, 125166, 81440, 192236, 68423, 73151, 44862,
    120712, 45175, 7259, 65963, 7297, 44606, 28674, 174265, 46397, 1319, 60287, 22524, 105835,
    51202, 23023, 187760, 121345, 175704, 217400, 51484, 65940, 84592, 164201, 90710, 59693,
    65045, 196905, 65145, 79616, 1478, 117805, 73771, 1929, 188805, 79764, 187709, 1708, 155822,
    26498, 170234, 121897, 169004, 30995, 101117, 188855, 82280, 64242, 147668, 122054, 72758,
    100155, 124963, 60247, 102449, 1813, 222529, 51962, 60816, 64372, 134458, 193469, 60850, 2050,
    194483, 60457, 137552, 194757, 2306, 42623, 84833, 109228, 137898, 89828, 107225, 70381,
    251004, 11073, 46887, 68647, 10148, 42493, 42698, 196985, 117905, 70416, 114246, 130096,
    84763, 40794, 115663, 217195, 8436, 178364, 184853, 86353, 129512, 219182, 168459, 35293,
    92066, 29982, 60977, 168958, 40033, 167948, 32036, 203768, 176665, 45520, 52548, 40680,
    179875, 173064, 61607, 154709, 232897, 106744, 175612, 54358, 47422, 102415, 106691, 106704,
    26704, 11181, 96697, 157329, 86588, 109151, 96359, 20334, 3940, 137647, 146935, 11506, 60590,
    203733, 114216, 102945, 93405, 99717, 11630, 102593, 11659, 74097, 86830, 54793, 74684,
    261441, 88608, 209951, 177250, 252467, 103572, 251653, 210220, 207257, 188985, 257867, 93657,
    217858, 195956, 98439, 241837, 36871, 103917, 197114, 239520, 173798, 5446, 5484, 234223,
    21328, 197157, 231969, 111008, 216539, 200435, 216580, 227048, 104346, 239990, 243688, 151656,
    139569, 209733, 112983, 106213, 5953, 182726, 63189, 63235, 206686, 234581, 128347, 225375,
    33907, 184150, 28324, 158179, 33373, 133448, 186972, 216034, 58076, 255778, 249992, 68550,
    89143, 256579, 83942, 196730, 146354, 202881]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [16815, 26, 63745, 65, 44134, 33551, 22242, 42010, 86133, 50289, 17225, 41047, 112932, 127365,
    135, 27952, 34016, 169332, 127453, 7647, 128743, 34309, 162273, 146789, 68981, 25447, 1151,
    69120, 222649, 108753, 28568, 66267, 68084, 18333, 60006, 50990, 194047, 73278, 119201, 84558,
    98238, 34732, 217374, 77074, 42270, 200919, 23119, 208848, 26798, 2521, 82426, 82436, 72547,
    35162, 35593, 169594, 168861, 208060, 210824, 100056, 231542, 250642, 33900, 208419, 149802,
    100141, 97379]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63883, 28908, 44440, 42010, 50289, 38491, 70632, 97829, 7147, 68328, 28456, 44216, 197509,
    78658, 70579, 41047, 78297, 50610, 127453, 44761, 76899, 51096, 34541, 120799, 98141, 87616,
    197536, 162273, 28506, 81491, 128745, 31930, 50764, 193040, 78641, 41170, 97929, 214785,
    70622, 134431, 189743, 59830, 23194, 91675, 73127, 34450, 198850, 77074, 52674, 87849, 3089,
    33821, 26744, 24757, 101931, 45084, 96042, 26376, 25898, 86204, 25561, 60006, 60301, 73057,
    120391, 136327, 179980, 69438, 184969, 225143, 188329, 96260, 197792, 46598, 81626, 149859,
    28961, 47333, 53601, 115680, 92621, 11024, 197612, 52235, 242772, 96342, 20247, 47588, 26798,
    179999, 54013, 122025, 113931, 243867, 197584, 102923, 185405, 122122, 263930, 165166, 198380,
    197868, 14025, 255134, 232792, 186437, 144292, 75540, 189625, 94415, 197660, 100057, 37594,
    192965, 6369, 169853, 194587, 154225, 197667, 149802, 192079]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [16815, 26, 63745, 65, 44134, 33551, 22242, 42010, 70632, 97829, 44432, 50289, 197509, 41047,
    127453, 27952, 50764, 162273, 76899, 28568, 184582, 128745, 609, 197536, 146789, 34541, 98141,
    137831, 1151, 31930, 201860, 34450, 69120, 208848, 122025, 82436, 45084, 51096, 118276, 25561,
    60006, 50990, 244158, 69438, 98238, 225143, 77074, 92305, 42270, 26798, 179999, 54015, 82426,
    72547, 237266, 243867, 65554, 35593, 122122, 198380, 208060, 218974, 100056, 169853, 33900,
    100141, 159378, 169881]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [39820, 59108, 63745, 320, 28908, 44440, 64977, 64059, 97829, 68328, 38491, 28456, 50489, 59178,
    189686, 7147, 126865, 68981, 134431, 172733, 175268, 29190, 197536, 169332, 34309, 41078,
    108753, 102074, 27952, 59533, 44761, 31930, 87616, 73127, 91749, 41170, 69120, 214785, 87849,
    70622, 45084, 120799, 23194, 91675, 50610, 96076, 33580, 51314, 255984, 198850, 222649, 34732,
    170401, 92587, 52674, 96042, 50553, 18333, 25561, 189729, 120391, 84558, 73747, 98238, 184969,
    217374, 187833, 185004, 9768, 102313, 134526, 52235, 84970, 120070, 33821, 42270, 185337,
    230392, 113453, 54013, 2521, 24757, 115994, 103320, 261924, 47979, 264222, 186239, 14025,
    204546, 126216, 65690, 210824, 28875, 246037, 100057, 37594, 149802, 100141, 33446]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [25003, 167117, 63830, 22222, 63733, 169382, 44170, 7147, 40879, 101931, 64970, 28908, 85,
    44216, 28456, 7024, 38491, 178289, 76850, 97829, 107144, 68328, 89677, 488, 28506, 180715,
    70622, 44440, 59446, 167826, 70632, 65002, 42010, 76899, 78658, 41106, 85830, 45084, 184590,
    119014, 203414, 124963, 127443, 78641, 115132, 50654, 44862, 78297, 156709, 50764, 192236,
    187760, 189743, 18368, 60287, 60301, 50610, 27988, 155721, 100755, 51017, 31930, 28674,
    203966, 167758, 34450, 25434, 50530, 168807, 59830, 128745, 44692, 41170, 31225, 84592, 1343,
    128635, 22524, 170106, 188755, 97929, 73057, 78220, 42236, 24147, 98141, 65051, 81491, 7520,
    42342, 43811, 193040, 8344, 45336, 26744, 193712, 29217, 100155, 137812, 25215, 81373, 196905,
    73282, 129512, 34947, 214785, 100186, 176468, 77074, 121345, 87849, 147668, 10360, 71606,
    113931, 234109, 80696, 51096, 68423, 46393, 80750, 17785, 129316, 23194, 120712, 120816,
    25338, 61370, 1478, 117805, 180792, 24368, 194483, 145494, 45347, 92026, 188329, 174003,
    80855, 8535, 47301, 197792, 174479, 109218, 149859, 175567, 52548, 73383, 46793, 192400,
    188851, 52674, 197612, 79003, 33821, 80977, 52265, 85871, 127913, 96862, 92865, 81999, 190319,
    61918, 24433, 117905, 70416, 43753, 179553, 11506, 130096, 12012, 221418, 203733, 118829,
    200690, 25898, 45040, 25561, 91675, 73252, 136327, 1813, 222529, 184853, 197772, 81580, 60816,
    194466, 73747, 18497, 168459, 69438, 35293, 162944, 45751, 225143, 2239, 60935, 2255, 46482,
    1735, 60977, 142366, 65437, 29997, 46598, 164478, 155242, 40680, 174265, 8973, 86537, 115680,
    82161, 61674, 61688, 65509, 3160, 52235, 106691, 35465, 10156, 11227, 20247, 42493, 29722,
    30105, 35832, 197626, 32613, 114592, 178465, 183358, 170609, 192458, 197584, 122054, 24757,
    118804, 107107, 35181, 65569, 122122, 217195, 60698, 164670, 233003, 86830, 188342, 54795,
    12350, 165166, 199008, 135030, 36018, 135057, 190630, 198380, 251653, 152566, 185819, 151380,
    243780, 181356, 264351, 158658, 79256, 227304, 186225, 193945, 227705, 209241, 122983, 162828,
    157052, 224888, 148517, 135462, 232792, 186437, 178853, 75548, 112983, 191360, 173367, 217969,
    192965, 227811, 6369, 209038, 234581, 191465, 169853, 126378, 194587, 195266, 263803, 139601,
    211961, 124021, 166462, 263044, 175078, 149720, 88950, 158179, 77816, 197667, 191944, 218494,
    85514, 191998, 16403, 41873, 262254, 239610, 146354, 250023, 192065, 200047, 158317]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [141093, 24051, 70575, 38496, 38545, 59178, 63911, 50357, 189686, 78319, 22727, 33636, 28481,
    201860, 44606, 50376, 6884, 167207, 41047, 65145, 23023, 172804, 120799, 73127, 90727, 60170,
    63820, 112336, 45175, 68313, 210073, 102449, 197968, 1708, 40033, 198220, 242772, 175704,
    137647, 229106, 22829, 86470, 1319, 60006, 141205, 187384, 108900, 229704, 29238, 1877, 18985,
    136806, 119990, 134458, 42561, 159018, 184969, 77056, 60457, 92253, 176665, 54358, 11073,
    64242, 46982, 105918, 52799, 26798, 109143, 197779, 196985, 3948, 114246, 148064, 109955,
    204255, 103572, 210001, 142954, 188440, 145963, 160851, 14025, 231969, 216539, 193419, 139569,
    228632, 63235, 99154, 208310, 63665]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [31759, 72364, 25041, 6843, 141093, 39820, 154, 44235, 22640, 44451, 6988, 201860, 59178, 41047,
    87397, 18127, 90727, 11961, 189686, 72409, 7169, 44905, 188648, 7636, 60761, 175276, 1271,
    22550, 63954, 248510, 34386, 125526, 89853, 52967, 70579, 22696, 95952, 18183, 40543, 65939,
    120799, 34582, 86470, 90710, 33685, 60006, 125167, 45270, 59530, 42434, 96246, 174289, 77056,
    99019, 189952, 9804, 46915, 121986, 208859, 26245, 197783, 137647, 11470, 3983, 125787, 53216,
    188444, 145963, 227752, 237864, 56457, 232221, 216539, 14695, 191716, 111788]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [31759, 72364, 141093, 70699, 6884, 50357, 64002, 6988, 22727, 33636, 201860, 158460, 41047,
    107594, 65145, 167207, 60761, 63954, 90727, 72409, 18345, 7636, 50723, 112336, 1271, 137833,
    68313, 100972, 248510, 197968, 160082, 444, 63820, 22829, 34582, 136735, 91802, 90710, 141205,
    134458, 42561, 96246, 9094, 77056, 38934, 96260, 134308, 40033, 189952, 54358, 138485, 46915,
    105918, 121986, 208859, 26798, 26245, 175704, 3983, 11961, 82426, 135937, 125787, 114246,
    145963, 198089, 231969, 37175, 216539, 206998, 111511, 99154, 72211, 205935, 111788, 197329,
    16430]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [39820, 38545, 38496, 6988, 59178, 59300, 44235, 87397, 189686, 64060, 25077, 120774, 50376,
    6884, 175276, 68313, 42329, 22696, 119184, 188648, 189090, 73127, 65145, 248510, 73878,
    229106, 63820, 120799, 50723, 112336, 1271, 137833, 45175, 247330, 50746, 141831, 247469,
    9623, 9662, 121863, 125526, 189952, 216889, 198220, 89853, 115383, 53871, 121986, 208859,
    28583, 54181, 70579, 17976, 7169, 86470, 91802, 69061, 33685, 86497, 87688, 18985, 179980,
    42434, 19002, 96246, 77056, 125547, 52202, 149377, 11073, 46915, 102845, 197783, 196985, 3948,
    137647, 11470, 3983, 127691, 114246, 90768, 53216, 198596, 181154, 215008, 233268, 130850,
    103572, 210001, 209365, 65690, 37265, 94261, 228632, 132282, 191716, 111788, 76567]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16815, 22242, 63830, 58, 28908, 6884, 444, 158460, 29351, 150449, 42010, 64002, 44440, 59468,
    70622, 38491, 70632, 64970, 50289, 101931, 31225, 488, 97829, 24051, 70575, 7024, 63911,
    141093, 76899, 22298, 169382, 167207, 44344, 33636, 107144, 63820, 28456, 85830, 44216, 41047,
    201860, 129260, 78297, 197509, 127453, 60170, 30944, 34450, 50376, 197536, 203414, 180715,
    22727, 78641, 90727, 187760, 127135, 168807, 124963, 162273, 25215, 118228, 681, 31930,
    187384, 97929, 172804, 164205, 59830, 137831, 128745, 51017, 28674, 107594, 51202, 29598,
    70579, 24509, 84501, 184590, 34541, 137812, 200638, 100972, 65145, 175704, 45084, 22829,
    51096, 30940, 45040, 50723, 112336, 1319, 60006, 65045, 120712, 120816, 81491, 50764, 193040,
    188329, 77074, 121345, 42222, 190319, 10360, 100155, 84592, 34582, 23194, 60301, 141205,
    196905, 73282, 134458, 60850, 134468, 174587, 194483, 162944, 214785, 225143, 2239, 47301,
    179494, 121897, 8597, 109228, 86608, 233927, 46814, 53601, 192400, 190175, 188855, 52674,
    197612, 2442, 106075, 179999, 225283, 19407, 178465, 196985, 193712, 61934, 71606, 122025,
    113931, 237266, 179553, 243867, 40794, 78220, 68423, 25561, 24541, 90710, 98141, 60287, 1295,
    65963, 194663, 218664, 1478, 119988, 18497, 69438, 60457, 155822, 60977, 219156, 197792,
    134308, 46598, 164478, 81550, 149859, 176665, 99260, 40560, 8950, 40680, 174265, 79981, 47333,
    173064, 9417, 82161, 149391, 140465, 54358, 92621, 11024, 96342, 20247, 42493, 47588, 185381,
    184315, 157329, 26798, 109143, 114580, 35087, 24433, 173175, 170609, 82426, 185405, 125787,
    114246, 109469, 18694, 221418, 118804, 35181, 122122, 233003, 12350, 190526, 109955, 177250,
    177266, 103916, 56247, 161018, 5442, 209241, 5484, 231969, 227132, 216539, 78258, 227048,
    244394, 156059, 206998, 239990, 117088, 148517, 119644, 154890, 243688, 186437, 144292, 63235,
    99154, 6369, 206686, 232833, 37657, 169853, 194587, 195266, 133073, 149720, 198619, 222389,
    234746, 205935, 111788, 37864, 68550, 89143, 215695, 218494, 85514, 146354, 192065, 206844]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [25003, 33551, 25016, 22222, 6988, 65, 65808, 59448, 38545, 65002, 16974, 609, 78319, 38496,
    125166, 8163, 105835, 28892, 86204, 51113, 24147, 45175, 1151, 170232, 92587, 84763, 50513,
    17985, 81440, 17547, 43949, 222529, 42623, 99595, 92479, 3940, 217400, 72547, 65550, 60628,
    114216, 102945, 93405, 198380, 173798, 128147, 21328, 208060, 33900, 33907, 148790, 154225]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [31759, 167117, 22222, 25003, 44170, 76850, 6988, 89677, 40879, 60761, 65002, 42342, 28506,
    59446, 25735, 8163, 8344, 1343, 17547, 63954, 167758, 170232, 70699, 72409, 200690, 189743,
    129316, 59603, 25338, 100186, 189952, 155242, 160082, 52208, 30105, 96862, 183358, 3983,
    43753, 122054, 135937, 24757, 60628, 143625, 206613, 37175, 232792, 192965, 158179, 197329,
    169881]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25003, 33551, 39778, 22222, 167117, 6988, 76850, 63887, 89677, 65808, 28506, 78319, 31910,
    198287, 22438, 59448, 8163, 72409, 86204, 51113, 1151, 43949, 170232, 43753, 28892, 70699,
    200690, 17985, 7636, 129316, 81440, 17547, 2904, 100186, 23349, 52208, 92479, 96862, 169015,
    197584, 90768, 65550, 24757, 60628, 118829, 93405, 171079, 188067, 198380, 128147, 206613,
    208060, 192965]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25003, 25016, 167117, 22222, 63887, 89677, 40879, 16974, 38545, 59446, 28506, 65002, 38496,
    23023, 8163, 8344, 50327, 78319, 80696, 1343, 43949, 43811, 41170, 170232, 34871, 43753,
    28892, 200690, 24147, 189743, 129316, 45175, 167758, 244158, 194466, 100186, 155835, 42623,
    160082, 3948, 146935, 197584, 122054, 24757, 84763, 93405, 217195, 86830, 188342, 245618,
    198380, 173798, 27475, 178846, 232792, 192965, 33907, 154225, 158179, 197329]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [39820, 59108, 25016, 22222, 63733, 6884, 64970, 28908, 72628, 59178, 180715, 68328, 7024,
    44440, 28456, 167836, 38545, 65002, 50359, 28506, 41106, 76899, 189686, 167133, 97829, 50654,
    63820, 28481, 183007, 100730, 23217, 172804, 189743, 231714, 188755, 18170, 80696, 87616,
    33580, 197536, 59617, 78348, 68843, 60287, 175268, 68011, 50610, 27988, 125047, 59533, 31930,
    7370, 51314, 187760, 8346, 38496, 119184, 73127, 41170, 102145, 84592, 137812, 22524, 33727,
    60170, 50513, 68423, 1343, 44862, 128635, 45175, 91534, 43811, 141831, 60247, 207239, 44761,
    1295, 25215, 45506, 120799, 24147, 1319, 65145, 86497, 8525, 73747, 214785, 188329, 175063,
    26498, 197612, 87849, 11073, 120070, 147668, 230392, 11506, 234109, 10621, 18366, 91675,
    178364, 120391, 73282, 61370, 9632, 180792, 194466, 134458, 108603, 151843, 225143, 197792,
    176468, 40033, 169004, 164478, 40680, 107225, 93171, 52664, 188855, 52674, 79003, 61674,
    61688, 102538, 82280, 52235, 33821, 80979, 102845, 10156, 183018, 11253, 184315, 125706,
    145590, 53871, 109143, 96359, 197779, 3948, 137647, 70416, 28583, 229106, 114246, 254770,
    221418, 24757, 217195, 45034, 25561, 60329, 73252, 136327, 222529, 85850, 184853, 51962,
    78406, 117805, 18985, 60850, 168459, 9122, 155484, 2050, 184969, 2149, 187833, 194067, 45983,
    73238, 203770, 109218, 198357, 73383, 9887, 86616, 53591, 54358, 92621, 3160, 84970, 46982,
    150066, 96342, 72517, 44029, 35832, 92899, 43979, 43989, 113453, 42744, 196985, 54013, 122054,
    60590, 136349, 170699, 60698, 164670, 99717, 102593, 74097, 115819, 217504, 243250, 115994,
    188342, 12350, 165166, 54848, 74684, 91080, 148064, 152353, 103504, 251653, 241878, 69836,
    262904, 244141, 250805, 203247, 264351, 171253, 185839, 36555, 152688, 5080, 116618, 141548,
    257867, 160851, 260022, 55961, 145986, 98439, 106594, 264222, 36920, 171476, 203803, 215750,
    56149, 14025, 48330, 146004, 5457, 171565, 93977, 162828, 104066, 214516, 111008, 100898,
    232792, 186437, 235627, 191311, 193419, 139569, 75540, 5855, 191360, 173367, 228632, 226813,
    100935, 100057, 198448, 153736, 63189, 205037, 192965, 63235, 128712, 211961, 75871, 166462,
    158179, 57821, 77816, 105215, 76336, 128483, 224245, 16239, 198490, 224275, 16403, 16430,
    187062, 237357, 192079, 63652, 63665, 105712, 176226]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [63830, 25002, 22320, 63745, 56, 169378, 50327, 27952, 68981, 108753, 28892, 127135, 50376, 259,
    78659, 63911, 22727, 107144, 64977, 234023, 70575, 78275, 90727, 120523, 134431, 187715,
    210073, 60125, 22829, 18024, 129260, 189090, 25481, 44606, 105835, 16974, 25077, 45084, 60741,
    90710, 125166, 120712, 141205, 197576, 28674, 231867, 42655, 64242, 109008, 167215, 65940,
    73151, 65045, 7259, 89742, 86353, 98238, 52548, 89828, 170401, 164739, 68647, 11181, 175704,
    217400, 70622, 66267, 72758, 59636, 46397, 100155, 17785, 18333, 59693, 60147, 60816, 193469,
    73771, 71418, 45660, 159105, 217374, 137552, 155835, 106704, 163405, 160436, 96697, 42270,
    42493, 42698, 155892, 146935, 251645, 65569, 11630, 197007, 261924, 195956, 241837, 186239,
    191057, 204546, 126216, 231969, 65690, 216539, 104346, 243688, 5953, 169853, 208308, 153936,
    104944, 33907, 186972, 149802, 124256, 68550, 218914]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [63830, 25003, 167117, 169382, 163975, 101931, 44216, 85, 7145, 89677, 193027, 70622, 44170,
    38491, 59300, 25077, 44235, 70632, 68313, 78659, 488, 25434, 87397, 100755, 107144, 31225,
    45084, 78220, 184590, 98141, 78297, 156709, 187715, 124963, 51096, 59830, 50746, 203414,
    28674, 78641, 45340, 178289, 50530, 120712, 72448, 192236, 100186, 121345, 127900, 17976,
    29217, 100155, 137833, 7520, 247330, 42342, 73057, 247469, 194483, 92026, 120979, 189952,
    149859, 81999, 90768, 85830, 42236, 200690, 46393, 25898, 17785, 188648, 129316, 120816,
    170110, 25338, 174407, 1813, 87688, 34947, 81580, 60816, 19002, 69438, 169064, 66105, 125526,
    77056, 162944, 8535, 60977, 65437, 29997, 163730, 46598, 45459, 52521, 174479, 174265, 130041,
    26744, 42493, 109008, 92865, 183358, 11470, 71598, 179266, 130096, 203733, 65569, 122122,
    54795, 263930, 135057, 261924, 241612, 186225, 193945, 191057, 65690, 37265, 27475, 135462,
    201459, 75576, 112983, 204962, 166209, 217969, 6369, 57275, 128327, 169853, 195266, 218494,
    198713, 146354]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [63830, 25003, 56, 169382, 101931, 28892, 44216, 31225, 38491, 7147, 89677, 50376, 70575, 63911,
    16974, 127135, 107144, 64977, 22727, 85830, 488, 78658, 70632, 134431, 60301, 40439, 90727,
    42010, 18024, 184590, 98141, 59830, 129260, 78297, 44606, 210073, 78641, 70622, 22829, 51096,
    120712, 45336, 45084, 23194, 125166, 120816, 7524, 25481, 124963, 25338, 23023, 34450, 77074,
    26744, 78220, 25898, 90710, 65051, 81491, 197576, 28674, 196905, 231867, 73771, 194483,
    155835, 73811, 149859, 86537, 64242, 81999, 175704, 217400, 200690, 65940, 59636, 100155,
    17785, 59693, 7259, 141205, 193040, 73057, 1813, 34947, 60816, 159018, 69438, 79764, 169064,
    35293, 162944, 137552, 46598, 155242, 174479, 81626, 52548, 179875, 106691, 106704, 11136,
    68647, 73886, 11227, 52799, 96697, 42493, 170609, 146935, 185405, 130096, 203733, 65569,
    122122, 54793, 263930, 135030, 135057, 152566, 86881, 158658, 186225, 193945, 227705, 147105,
    29320, 231969, 216539, 78258, 27475, 135462, 94415, 6369, 169853, 194587, 208310, 195266,
    33907, 149802, 68550, 89143, 265135, 218914, 146354, 200047]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [22320, 56, 328, 22565, 163975, 28892, 169382, 472, 25077, 169953, 70632, 89677, 27952, 259,
    40860, 63911, 7145, 8276, 78659, 59411, 25434, 60125, 70575, 108753, 68981, 134431, 40439,
    78641, 71057, 44235, 30888, 78275, 16974, 87397, 24298, 187715, 151105, 193041, 178289, 72758,
    25481, 44606, 45340, 25898, 189090, 50746, 72448, 197576, 194018, 51380, 120979, 109008,
    175995, 42329, 78220, 125166, 91685, 120668, 25338, 120688, 247469, 155835, 189952, 45459,
    164739, 184079, 81999, 82013, 217400, 90768, 77004, 42236, 200690, 65940, 46393, 17976, 18333,
    59693, 174407, 17774, 73771, 163701, 159018, 92135, 169064, 162944, 159105, 97984, 217374,
    137552, 163730, 10991, 80946, 228027, 146953, 68647, 11181, 99604, 3869, 20365, 192627,
    251645, 53250, 192712, 261924, 186058, 241837, 99850, 186225, 93830, 191024, 191057, 147105,
    29320, 14200, 231969, 65690, 37265, 201457, 204962, 57275, 231549, 244229, 33907, 189492,
    124255, 248091, 161994]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [167712, 25016, 77892, 30860, 95798, 31254, 28414, 63911, 78275, 65826, 259, 25077, 180719,
    63976, 22409, 42329, 221, 78319, 44248, 78557, 17320, 59411, 39890, 187, 178289, 28166, 76850,
    320, 78659, 167786, 64977, 59446, 28036, 18208, 96004, 7770, 172804, 7232, 22757, 17357,
    100368, 198725, 187725, 126811, 50746, 179092, 78596, 44631, 44653, 201681, 150477, 44905,
    164129, 18913, 636, 68997, 72672, 162268, 174485, 29217, 189729, 188671, 98138, 129361, 96234,
    34333, 91537, 34261, 95989, 41245, 137833, 189090, 51280, 31950, 247469, 17774, 173976,
    120752, 120774, 206414, 175816, 17916, 41180, 184719, 113620, 25434, 44937, 188291, 184426,
    81422, 164264, 18333, 25551, 192238, 175861, 42400, 43811, 125003, 184656, 51380, 51484,
    28941, 45034, 184645, 137959, 18466, 198771, 198789, 2022, 158533, 8817, 125526, 194502,
    189594, 163758, 146702, 98025, 250050, 207095, 184476, 3679, 190009, 125222, 60850, 129825,
    1996, 155370, 79764, 151843, 217374, 45403, 147883, 45806, 125578, 155835, 164541, 129901,
    52148, 198746, 19778, 45459, 198803, 147588, 155850, 140373, 129952, 136660, 105954, 2442,
    43989, 142182, 26852, 108124, 142224, 197584, 39194, 112540, 127181, 82507, 26913, 102479,
    18985, 136806, 43625, 198858, 102221, 198879, 19146, 185004, 213100, 120959, 201879, 154626,
    195403, 109552, 179442, 241010, 151748, 187432, 69285, 32262, 69493, 23487, 84882, 112494,
    175131, 47446, 2345, 61133, 216919, 198896, 130041, 146953, 96625, 47564, 10156, 185162,
    71278, 184315, 127643, 114334, 141958, 3875, 74310, 52946, 152065, 66505, 82013, 43979, 53020,
    113453, 20334, 190317, 18686, 3940, 120124, 34903, 163425, 20365, 93318, 129704, 91470,
    250916, 119045, 125821, 11555, 18696, 130103, 65554, 130120, 108057, 93382, 90153, 164315,
    32193, 53530, 2239, 121012, 125668, 70381, 109234, 82219, 147913, 52674, 109111, 117764,
    46901, 194224, 102807, 3187, 174040, 190090, 11916, 20247, 3774, 99606, 200919, 145590,
    101834, 109410, 98222, 196985, 69363, 11516, 10523, 195072, 53250, 70460, 121080, 18823,
    241522, 128909, 86537, 118480, 79823, 150379, 92855, 229106, 35603, 259345, 134906, 242251,
    142421, 130435, 198960, 242817, 176999, 138655, 165166, 199008, 74659, 155515, 262004, 193125,
    256364, 160521, 185610, 199084, 12718, 199104, 190564, 223902, 12796, 252489, 213598, 4579,
    122526, 224069, 130810, 201618, 114694, 160667, 218343, 55389, 159634, 148246, 194929, 250954,
    265150, 200366, 85331, 13642, 229537, 199238, 20908, 200376, 140706, 47831, 165661, 189657,
    108264, 173281, 199274, 219655, 62600, 199311, 119482, 222900, 135250, 242273, 110671, 183175,
    229336, 106594, 186108, 48115, 199343, 99850, 48182, 188463, 236225, 175633, 186225, 193945,
    56149, 191024, 255400, 103985, 157196, 67405, 42993, 264830, 43024, 5484, 221696, 159302,
    158132, 56327, 14200, 97047, 263121, 161027, 199365, 199379, 94038, 199417, 65690, 37210,
    192927, 236861, 131830, 107697, 104269, 208100, 250964, 252125, 80464, 201457, 199488, 177773,
    197943, 264970, 257197, 168600, 56902, 161478, 106238, 248556, 98519, 112724, 15052, 150326,
    112781, 150790, 49022, 15074, 42151, 75680, 104611, 37501, 49093, 129135, 257909, 166344,
    107539, 263888, 254734, 221822, 222300, 186514, 192965, 144486, 117372, 191465, 243050,
    169252, 132670, 144587, 199653, 189670, 231549, 199685, 21600, 186613, 210556, 189392, 72250,
    127076, 199696, 212002, 153950, 106522, 108002, 153998, 126528, 57649, 261569, 205974, 199775,
    242593]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [105132, 136700, 189480, 199792, 220572, 258510, 140053, 199829, 148865, 172316, 233031, 199884,
    199897, 239643, 253293, 95299, 49842, 234291, 49918, 182058, 90533, 199920, 89139, 223416,
    105521, 58268, 89247, 16328, 183111, 58382, 224275, 89261, 16403, 199993, 260350, 40195,
    112221, 133697, 231650, 239780, 248091, 161994, 16497, 21963, 38214, 63593, 151776, 128546,
    124444, 76516, 87295, 105637, 89402, 201725, 200070, 222044, 192159, 214267, 105755]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [169378, 27931, 63733, 6854, 59108, 100715, 56, 97484, 22350, 22320, 135, 76872, 44344, 125,
    31230, 135850, 59198, 50376, 22786, 28892, 40249, 31423, 31303, 68981, 98116, 179031, 50327,
    120541, 22465, 16982, 124870, 22482, 29150, 154, 24109, 7379, 189694, 27973, 179150, 25230,
    23217, 72733, 150991, 40473, 169982, 120502, 134431, 156359, 34476, 24182, 97509, 98766,
    45015, 18037, 17507, 31930, 99315, 200679, 44712, 66267, 40532, 65940, 173988, 137723, 29626,
    34510, 51457, 91749, 102162, 60147, 156561, 84421, 46659, 108753, 18366, 178336, 193041,
    168925, 28207, 164297, 163107, 173766, 134343, 96197, 25898, 890, 1356, 33768, 59708, 8020,
    18146, 951, 65374, 178364, 8451, 118768, 170443, 26528, 34825, 10961, 53941, 151196, 118558,
    119934, 126926, 82457, 73151, 87437, 41079, 135960, 222533, 2716, 117736, 180792, 220856,
    46400, 1929, 1585, 164696, 45506, 79588, 73383, 19939, 200105, 52202, 33795, 73609, 77283,
    164739, 11022, 114996, 102538, 182283, 146971, 98338, 90945, 121495, 130335, 92903, 42707,
    96866, 24707, 190334, 174095, 109037, 20377, 82465, 120799, 72919, 73252, 221340, 38924,
    40027, 60364, 157234, 84558, 168459, 61456, 159105, 38960, 92152, 192505, 2295, 77239, 66394,
    208804, 8984, 19981, 52591, 78071, 87849, 46198, 193263, 185033, 30074, 81887, 92759, 10161,
    73926, 127621, 3822, 23119, 233246, 184079, 109008, 66216, 109143, 164624, 195575, 197779,
    35086, 44004, 190125, 103070, 2521, 9549, 106004, 88202, 125365, 251645, 10621, 187972,
    204206, 254760, 88471, 200262, 178545, 88505, 90259, 195093, 190721, 171253, 67301, 29304,
    108233, 13748, 75051, 201385, 55785, 27378, 116715, 163547, 116750, 239245, 171550, 204643,
    200443, 252669, 165979, 193406, 233559, 199558, 264486, 245446, 94754, 259063, 194988, 234518,
    106273, 229611, 95164, 15696, 222385, 15762, 220112, 196579, 186895, 247572, 191824, 189492,
    128499, 223734, 89211, 58284, 105561, 258059, 168702, 179010, 105678, 156302, 58759, 126665,
    89475]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [7, 59097, 25002, 6844, 64941, 24014, 136246, 39820, 167176, 176243, 101932, 158467, 16960,
    64059, 72794, 70575, 27952, 164095, 120488, 29486, 227112, 23997, 44327, 33598, 120834,
    164040, 78770, 65035, 194734, 9118, 193663, 52052, 182372, 85742, 68328, 80718, 31985, 65325,
    119682, 217090, 92135, 184959, 77049, 79929, 60977, 73797, 119728, 98308, 185306, 224161,
    30146, 20798, 165672, 211448, 79382, 228008, 120303, 123846, 161636]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [23970, 39820, 63754, 30888, 176243, 33942, 44276, 273, 169953, 76899, 28446, 40860, 22524,
    31983, 68788, 72654, 164095, 72794, 72666, 34348, 247330, 68328, 41988, 59220, 33598, 119184,
    68843, 71065, 51055, 8218, 140362, 31905, 87397, 59972, 80718, 188652, 102179, 43498, 137812,
    96061, 50635, 179111, 146913, 25338, 194734, 121896, 82383, 86589, 20306, 90087, 60682,
    120868, 100971, 65145, 29517, 71082, 64341, 1883, 9118, 19674, 121191, 112848, 79929, 24613,
    172907, 194067, 120979, 121383, 46704, 107301, 26823, 224161, 42744, 30146, 109745, 192814,
    55546, 171476, 100601, 75280, 149629, 33034, 156994, 227780, 120303, 197257, 124290, 112099,
    223782]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 59097, 6844, 64941, 24014, 39820, 22502, 167176, 38496, 64059, 22524, 16960, 681, 70575,
    27952, 91534, 68328, 183007, 227112, 91741, 65035, 59220, 44309, 44327, 119184, 164040,
    194734, 182372, 73797, 192256, 31985, 84622, 175853, 59693, 65145, 120391, 9118, 217090,
    52437, 92135, 24603, 52052, 194067, 60977, 188677, 207114, 98308, 69660, 170937, 246578,
    114013, 261325, 79382, 230071, 123846, 161636, 208308]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 6844, 64941, 7043, 136246, 40509, 22502, 167176, 40879, 176243, 16916, 273, 65793, 120488,
    22524, 44276, 72654, 27952, 72794, 70575, 16960, 164095, 106615, 44327, 188652, 1361, 164040,
    59220, 31905, 22930, 102179, 43498, 179111, 146913, 78770, 25338, 65035, 9118, 182372, 86589,
    33598, 80718, 1077, 31985, 24520, 119682, 175853, 164221, 96061, 72928, 60082, 192246, 100971,
    1883, 19674, 216110, 184959, 193663, 77049, 125547, 194067, 120979, 207114, 61585, 119728,
    185306, 82383, 168004, 26237, 224161, 20306, 30146, 74994, 100601, 211448, 223721, 94367,
    228008, 120303]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 169382, 23970, 59108, 22274, 29124, 22350, 135850, 107144, 24026, 50327, 85, 59495, 44203,
    41988, 89677, 76872, 154, 149843, 44344, 30888, 7145, 17008, 179031, 28446, 22462, 76899,
    28908, 40879, 70995, 63820, 24109, 22805, 72666, 87397, 6913, 34137, 17154, 385, 22524, 34146,
    68788, 169953, 96061, 247330, 50635, 17430, 8178, 7340, 44692, 189694, 31905, 164211, 157037,
    17375, 158917, 102162, 141831, 135888, 60204, 8436, 72989, 188316, 41079, 33995, 46393,
    176638, 85669, 192246, 9172, 72919, 102179, 91649, 137812, 91741, 71065, 64309, 72893, 25338,
    120688, 1856, 176695, 121861, 101643, 69449, 2255, 175995, 38545, 119184, 26376, 8266, 25877,
    188652, 24520, 25561, 114284, 73151, 34348, 8020, 194720, 178364, 120391, 87688, 200880,
    81513, 220854, 193637, 89817, 46400, 107097, 1585, 157249, 28917, 164696, 80855, 112362, 8535,
    107759, 120416, 89968, 165039, 200965, 147408, 151196, 155892, 105987, 96866, 20306, 129722,
    10459, 127703, 43451, 173990, 180748, 71082, 1805, 108024, 73747, 9118, 125508, 8834, 184973,
    140362, 159105, 72480, 53504, 9749, 73383, 80918, 174019, 193234, 68866, 74265, 185329, 92446,
    3310, 136130, 67007, 233246, 109008, 26823, 92899, 66565, 173156, 90087, 87974, 54127, 100866,
    103097, 79092, 264367, 88471, 200262, 77593, 36018, 178545, 251418, 4499, 245805, 20740,
    194921, 55546, 98379, 262496, 113531, 5078, 98421, 192867, 186083, 259659, 106173, 246247,
    217255, 211430, 100601, 217161, 256199, 56343, 239978, 113564, 181585, 144032, 112639, 111238,
    148461, 201061, 265118, 27547, 215350, 132345, 227780, 166382, 119330, 256456, 236343, 211886,
    107017, 184008, 172056, 124053]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [6830, 63733, 100715, 39820, 120541, 84400, 16938, 97484, 44440, 38496, 176243, 59220, 67972,
    179111, 51055, 22482, 59178, 137723, 18170, 66267, 17976, 71046, 178336, 168925, 200679,
    18146, 29539, 65145, 92152, 134594, 24707, 183593, 42236, 65940, 120799, 27973, 34476, 73300,
    168459, 3031, 87849, 200122, 109143, 254770, 200243, 109745, 55785, 102017, 171476, 245350,
    149629, 150756, 194988, 41759, 186687]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [6830, 25003, 63733, 39820, 7053, 84400, 16942, 6843, 65153, 40524, 175796, 59178, 42016, 1095,
    22951, 163668, 179111, 179847, 51055, 32002, 40310, 90907, 97855, 33698, 7873, 42236, 64271,
    170059, 17976, 66134, 156709, 60082, 68454, 82401, 80696, 45610, 120799, 18345, 34476, 31887,
    78655, 1843, 1877, 2037, 162944, 187837, 212304, 194220, 108100, 138456, 61653, 53705, 147771,
    73909, 211212, 169025, 200243, 183593, 109745, 246222, 48346, 5380, 216574, 149629]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [25003, 63733, 39820, 120541, 84400, 6843, 16938, 44440, 38496, 175796, 51055, 59178, 42016,
    179847, 59220, 1095, 163668, 40310, 91675, 97855, 18170, 68328, 17976, 22953, 120808, 156709,
    65145, 87849, 82401, 80696, 77004, 42236, 64271, 66134, 120799, 27973, 81470, 1224, 44927,
    34476, 78655, 18146, 73252, 2037, 159777, 162944, 45749, 187833, 45377, 194220, 11812, 53778,
    211212, 109143, 200243, 53239, 109745, 39374, 202267, 103772, 159257, 246222, 48346, 245350,
    216574, 186687]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [6830, 100715, 39820, 7053, 16917, 6843, 120541, 273, 97484, 16942, 40514, 67972, 163668,
    179111, 42024, 175796, 7873, 51055, 22951, 60082, 183214, 60038, 1095, 29539, 22482, 176243,
    66267, 64271, 170059, 137723, 29686, 10869, 92152, 108100, 24707, 80696, 120799, 18345, 27973,
    87437, 34476, 31887, 168925, 18146, 1843, 73300, 32457, 46482, 3031, 115489, 9352, 73909,
    121495, 200243, 183593, 248721, 102025, 67340, 27378, 149629, 150756, 107633, 41759]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [169378, 63733, 28368, 59108, 22320, 39820, 33980, 76872, 28892, 59220, 41988, 31230, 38496,
    30888, 44344, 59178, 28908, 120541, 84400, 76899, 22462, 29150, 125, 179031, 63820, 87397,
    44440, 189686, 40860, 169953, 16982, 68788, 125047, 68328, 72666, 151105, 234023, 183007,
    31930, 156580, 70653, 59533, 71046, 44520, 7871, 59617, 77004, 91675, 681, 22524, 7437, 60204,
    65940, 179150, 91534, 156359, 200679, 169982, 134431, 80741, 157037, 192246, 141831, 8178,
    51055, 66267, 50635, 73127, 25338, 18170, 156561, 118294, 167312, 1343, 17404, 91741, 72893,
    46393, 17976, 91649, 137812, 120808, 86343, 85669, 8020, 102162, 188316, 60147, 44761, 9073,
    28239, 68843, 68403, 25898, 120799, 27973, 81470, 64309, 28207, 65145, 174407, 178364, 184853,
    180792, 151942, 120979, 121314, 81601, 184765, 54358, 217458, 10621, 108753, 18358, 178336,
    120391, 1805, 118768, 87688, 189910, 89817, 159777, 164696, 80855, 194067, 77239, 127485,
    34758, 24666, 42655, 89853, 51619, 19977, 73609, 77283, 65251, 164739, 87849, 102538, 200122,
    33821, 154783, 151196, 197779, 42744, 115616, 190121, 9549, 90087, 190131, 254770, 100866,
    90768, 160461, 164670, 190212, 119184, 18037, 84622, 73252, 222529, 184915, 86395, 73747,
    73771, 9118, 168459, 1585, 184969, 159105, 187833, 79929, 92152, 26528, 2295, 188677, 176470,
    121896, 71451, 185094, 138372, 45506, 8630, 225633, 73383, 9400, 52194, 47372, 69542, 184079,
    109008, 155892, 109143, 92903, 20306, 174095, 54013, 137639, 103070, 119934, 129722, 11522,
    115769, 251645, 185253, 86775, 190387, 243250, 241990, 115994, 109745, 77593, 90259, 261924,
    245805, 248802, 194921, 190721, 192814, 55546, 20776, 64724, 103772, 119614, 201385, 55785,
    159257, 218811, 152983, 192867, 183095, 171476, 201430, 163547, 239245, 233459, 107439,
    261325, 216458, 245350, 208026, 100898, 37265, 201446, 147164, 230071, 186437, 260281, 191360,
    206315, 228632, 123818, 94754, 233661, 57242, 194988, 29083, 222385, 57735, 196579, 205967,
    83854, 259079, 178167, 227940, 192035, 179010, 233902, 89365, 201639, 76556, 133808]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [59097, 27931, 70301, 22350, 22222, 56, 100715, 97484, 31303, 64059, 167176, 70575, 124870,
    120502, 24014, 28506, 16960, 135850, 59198, 65002, 27952, 68981, 22465, 50327, 40249, 29626,
    23217, 22482, 7379, 91749, 44712, 207239, 120827, 137723, 207057, 24283, 41079, 107301, 135,
    45015, 1319, 59693, 34348, 7259, 34476, 89715, 134071, 135960, 8451, 121861, 163107, 134343,
    80935, 101029, 200105, 146971, 217400, 20377, 82465, 99717, 74097, 192256, 115170, 59708,
    60170, 84558, 52437, 1610, 92135, 79588, 119228, 78071, 98308, 175878, 92759, 164624, 170609,
    32655, 106004, 125365, 195093, 5080, 222869, 186396, 166382, 208308, 234526, 15762, 186895,
    189492, 237357]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 23970, 70301, 28506, 107144, 28446, 188286, 24026, 85, 120502, 31905, 17430, 7145, 59356,
    6913, 17008, 385, 164211, 96061, 247330, 17375, 156709, 17154, 80696, 65853, 176638, 71065,
    51184, 41079, 179793, 80718, 22953, 25561, 24283, 194720, 84558, 121199, 121861, 101643, 2255,
    52042, 8535, 214825, 200698, 40310, 34348, 135960, 157249, 28917, 26436, 200726, 2037, 72480,
    45749, 45377, 45416, 119228, 80918, 146678, 3740, 35377, 74265, 109358, 39053, 127703, 54181,
    217195, 74097, 175995, 178545, 177128, 20740, 229939, 5142, 120222, 191008, 100601, 225567,
    75280, 211721, 166382, 119330, 211886, 107017]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [70301, 56, 22222, 24014, 31303, 65002, 167168, 24067, 28506, 44235, 59316, 114174, 28446,
    40249, 27952, 16996, 188286, 68981, 7145, 81347, 50827, 23217, 24182, 80696, 97829, 59693,
    207057, 71065, 145456, 97509, 31491, 192256, 1319, 247330, 44712, 134071, 72758, 65853, 29626,
    24283, 91749, 51184, 8296, 207239, 89715, 70769, 128947, 217400, 44535, 72947, 70726, 60170,
    79862, 179793, 155484, 2037, 188329, 2255, 127581, 175878, 96359, 164993, 99717, 175995,
    42236, 200698, 24147, 50654, 8459, 164322, 84558, 187813, 121861, 125547, 97984, 45377,
    137552, 66182, 227427, 45520, 80935, 192559, 46218, 137430, 39053, 152152, 35086, 85046,
    53058, 2521, 32655, 217195, 85758, 74097, 260470, 177128, 12810, 229939, 5142, 120222, 196128,
    197880, 114056, 111008, 186396, 166382, 119330, 250628, 227853, 141721, 186825, 189492,
    186950, 58040, 128483, 237357, 201548, 189535, 105708, 202926]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [23970, 27931, 22350, 100715, 56, 97484, 68969, 59198, 135850, 98116, 50327, 28446, 124870,
    40249, 17154, 22465, 22786, 120502, 24026, 7145, 31905, 22482, 45015, 164211, 7379, 154,
    102179, 96061, 247330, 179111, 137723, 91580, 150991, 91749, 24182, 97509, 89677, 80718,
    194734, 41079, 8218, 40473, 140362, 68981, 42236, 34348, 17507, 99315, 168925, 71065, 65374,
    25616, 207239, 220856, 84558, 121861, 52042, 163107, 8984, 200105, 107301, 17008, 72919,
    73151, 34476, 146913, 135960, 40027, 8834, 101643, 120416, 79588, 121383, 80918, 80935, 3822,
    127913, 164638, 106004, 82457, 187985, 88471, 200262, 178545, 177128, 12810, 67301, 262496,
    5080, 102017, 211430, 100601, 113564, 111238, 211721, 253233, 166382, 107017, 220112, 161957]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [23970, 63754, 6830, 33942, 100715, 22350, 97484, 115027, 135850, 187323, 68969, 31230, 24026,
    273, 59495, 7043, 65793, 44276, 67972, 50327, 28446, 22786, 120541, 40879, 154, 176243,
    169953, 22465, 76870, 76892, 59198, 124870, 87397, 24109, 155322, 22482, 68788, 31905, 137812,
    179150, 189694, 118227, 247330, 188652, 27973, 24554, 120502, 66267, 40532, 71046, 112945,
    179111, 184240, 8436, 7500, 50635, 72870, 17430, 188316, 65374, 97509, 8266, 59636, 45015,
    18037, 173988, 60069, 72794, 137723, 34476, 158917, 71065, 102162, 24182, 200879, 96061,
    184637, 25620, 96197, 65940, 80718, 120799, 34348, 91702, 100413, 7340, 59821, 200679, 192246,
    25338, 29539, 41079, 121739, 87688, 194067, 120979, 43451, 102179, 43498, 128635, 33768,
    120868, 146913, 60082, 168925, 1466, 46400, 19837, 174452, 51881, 129934, 200105, 10961,
    193263, 99626, 26823, 195575, 96866, 24707, 20306, 197783, 190125, 119934, 106004, 26376,
    72919, 24520, 86343, 99315, 72928, 18146, 951, 178364, 1843, 40027, 19626, 200880, 73300,
    193637, 150921, 9118, 19674, 1585, 28917, 140362, 101643, 73187, 92152, 172907, 8863, 170443,
    97563, 167948, 45506, 70769, 121383, 73383, 66828, 9352, 107301, 176850, 33795, 54415, 117861,
    46198, 217442, 136124, 165039, 30074, 134594, 81887, 97676, 98338, 41475, 214745, 121495,
    158565, 42277, 109143, 164638, 66565, 160477, 105969, 42744, 174095, 109037, 30146, 183593,
    84801, 87437, 59708, 100971, 135960, 71082, 221340, 222533, 120901, 64341, 1883, 60364,
    157249, 200163, 159105, 164696, 52030, 38960, 164478, 138372, 34758, 109067, 66394, 79588,
    46704, 8984, 220555, 159796, 80918, 11022, 93196, 78966, 102538, 213172, 185033, 200122,
    120032, 200204, 68866, 214825, 10161, 99594, 145570, 92446, 127623, 82383, 147412, 3822,
    233246, 86589, 168464, 127890, 224161, 61762, 39944, 194126, 231784, 103070, 88202, 125365,
    121040, 190131, 211237, 99531, 103097, 79092, 12155, 187972, 240971, 236686, 254762, 82791,
    88471, 82930, 4499, 82961, 255490, 263422, 237118, 145851, 194895, 198380, 20740, 29304,
    113531, 230487, 74994, 5080, 102017, 222869, 253061, 182597, 27378, 212550, 32877, 48382,
    211430, 100601, 263594, 100612, 112639, 111234, 62801, 201061, 255106, 254411, 56726, 149629,
    68501, 150756, 265118, 156994, 247592, 43185, 215397, 258400, 166382, 100254, 236343, 97210,
    137516, 197217, 132618, 107017, 206704, 202625, 225246, 41759, 206747, 184008, 172056, 124053,
    63435, 65730, 250672, 57794, 128483, 124290, 221206, 203662, 256577, 209528, 58284, 41859,
    112099, 224271, 208607, 133691, 223782, 145212]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [27931, 169378, 6854, 30888, 126869, 50376, 136246, 68981, 44344, 179031, 31423, 44203, 41988,
    167296, 40249, 6913, 7291, 40902, 169982, 108753, 33598, 51335, 1077, 29626, 51457, 29517,
    29238, 112848, 45430, 180906, 22320, 134431, 22930, 18366, 25462, 8020, 65035, 8451, 2716,
    91895, 52042, 84747, 44004, 18887, 41223, 25898, 7462, 50588, 44712, 72994, 96109, 98766,
    73252, 229704, 168459, 216110, 184959, 77049, 219100, 179246, 113632, 47599, 92903, 190334,
    217398, 20377, 149470, 204206, 239873, 232318, 88505, 233559, 41655, 6263, 228008, 94754,
    137248, 221827, 104866, 15471, 97773]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [30839, 12, 59108, 29124, 22274, 16849, 107144, 50376, 41988, 28908, 16942, 42024, 6843, 30888,
    16917, 17008, 179031, 44203, 85, 40514, 120688, 38788, 7145, 22805, 6913, 70995, 33598, 60038,
    64271, 170059, 86052, 72994, 1805, 38801, 19748, 130000, 193234, 180906, 90087, 180984,
    200243, 6263, 100095, 255608, 107633]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [63733, 169378, 59108, 22274, 30888, 107144, 50376, 28908, 59178, 44344, 41988, 68981, 59220,
    17008, 40249, 179031, 22524, 96066, 44203, 40860, 178336, 169982, 120688, 18170, 72666, 97950,
    90087, 22320, 6913, 33598, 135888, 134431, 46393, 25898, 18358, 8020, 51457, 65145, 29517,
    8218, 98766, 73252, 1805, 2716, 29238, 81513, 107097, 168459, 52042, 227425, 130000, 87849,
    92899, 190334, 127691, 200243, 10607, 67301, 171476, 171550, 14995, 221827, 212775, 63310,
    186687, 246292, 161957, 16462]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [30839, 59108, 22274, 29124, 50376, 16849, 107144, 169378, 30888, 6877, 41988, 40249, 127350,
    16942, 22805, 167296, 31423, 59300, 44203, 40860, 78726, 23168, 29517, 23016, 6913, 33598,
    96066, 118310, 120688, 17008, 170059, 25898, 51457, 38788, 97950, 20284, 84747, 70995, 72666,
    18887, 134431, 59972, 60038, 95892, 1077, 119682, 72994, 98766, 73258, 29238, 38801, 217322,
    219100, 86548, 193234, 47599, 180906, 90089, 180984, 219231, 53239, 178527, 41655, 6263,
    221827, 229597, 63310, 15471, 249348, 246292, 16462]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,7,3) (0,1,1) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,5,1) (0,1,1) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,7,1) (0,1,1) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,5,3) (0,1,1) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,3,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,3,7) (0,1,1) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,1,5) (0,1,1) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,3,5) (0,1,1) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,1,7) (0,1,1) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,3,5) (-2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-1,-1) (0,1,1) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-3,-3) (0,1,1) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-1,-3) (0,1,1) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-3,-1) (0,1,1) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,-1,-1) (0,1,1) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-5,-5) (0,1,1) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-7,-7) (0,1,1) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-5,-7) (0,1,1) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-7,-5) (0,1,1) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,-3,-3) (0,1,1) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-1,-5) (0,1,1) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-3,-7) (0,1,1) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-1,-7) (0,1,1) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-3,-5) (0,1,1) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,-1,-3) (0,1,1) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-5,-1) (0,1,1) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-7,-3) (0,1,1) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-5,-3) (0,1,1) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-7,-1) (0,1,1) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,-3,-1) (0,1,1) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,3,5) (-2,-1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,7,-1) (0,1,1) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,5,-3) (0,1,1) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,7,-3) (0,1,1) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,5,-1) (0,1,1) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,3,-1) (0,1,1) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,3,-5) (0,1,1) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,1,-7) (0,1,1) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,3,-7) (0,1,1) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,1,-5) (0,1,1) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,1,-3) (0,1,1) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,7,-5) (0,1,1) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,5,-7) (0,1,1) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,7,-7) (0,1,1) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,5,-5) (0,1,1) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,3,-3) (0,1,1) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,3,-1) (0,1,1) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,1,-3) (0,1,1) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,3,-3) (0,1,1) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,1,-1) (0,1,1) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,1,-1) (0,1,1) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,3,5) (-2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-1,7) (0,1,1) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-3,5) (0,1,1) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-1,5) (0,1,1) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-3,7) (0,1,1) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,-1,3) (0,1,1) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-5,3) (0,1,1) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-7,1) (0,1,1) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-5,1) (0,1,1) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-7,3) (0,1,1) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,-3,1) (0,1,1) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-1,3) (0,1,1) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-3,1) (0,1,1) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-1,1) (0,1,1) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-3,3) (0,1,1) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,-1,1) (0,1,1) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-5,7) (0,1,1) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-7,5) (0,1,1) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-5,5) (0,1,1) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (3,3,5) (-8,-7,7) (0,1,1) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (3,3,5) (-4,-3,3) (0,1,1) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (3,3,5) (-2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo2.R07.NegX
