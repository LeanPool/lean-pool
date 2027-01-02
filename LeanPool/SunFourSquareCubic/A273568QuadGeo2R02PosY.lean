/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R02Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R02.PosY
/-- Packed bitset 0 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask0 : Nat := sunMask% [
  "40f1ff0fffef10f2ef10f0cfffffff0ff0cf4ff0dffff4cf22feef04f2ff44f6df00ffcff8f0dfffffff2a",
  "f6ef55f5df59f1ff02ffcf622f6f0f8f6f002f4f4cdf4f404f4f000f4fffffffa8cfcff22f6f0f0fff622f",
  "6g13/445fff2a2f7f11df5ff91f5f8a8fcf66226f028f6f00624f40904f62226f44444f4f005f20484f444",
  "44f888fff60124f009f4f0af05f88cccf2c046f91d3ff1911ff4f4f4f4020ff809f6f11335f00904f44444",
  "f11006ffff0ff20605f00154f0084ff02f26f118f4f28f05f40484f08046fffffff1911df220f4ffffffff",
  "88fef88aacff89acfc888cf8888dfcf88dfa8efcfccccffcfccff8c8aef888fcf88f8dfffffff8a8cef9fd",
  "9dff9f9ff8a8fcf57315fffffff133f5f57d75f57555f53115f5f755f3b515fdb9dff33ffff13135f139f5",
  "f1ff95f13515f1bf57f33d15f3b115g115/6f226fffffff2f226fffffff62f26f66666f6f22ff6f666f66f",
  "66f6e22ff32226f22bf6faef37f22626fff266f73f37fbf377ffaafef6ee76f44df6f44e74f57d55f44c5c",
  "f55d75f4ff55fffffff46c54f45cfff44cf4ff6ef6fccfddf44c54f4fc56f55f55fdddddf46df4fcae8cf8",
  "8cfefcfeacfc8dfcfcccccf88c8cfcfc8dfa8c8cfffffff88ccff88cacf89cfcf8cf8df88c8cf88cceffff",
  "fff99d9dfbbg16/20224f409f4fcf064f11024f4f825f31535f000fcf000aff22226f0f8fff08f25f0f624",
  "f0806ff19d3ff7b3f7fffffff4920cff08f6fffffff09904f4040ff0f02cfffffff22504f44444f222fff1",
  "00a4f128f4f89f8df00404fffffff51d1ff1951df428f4f403f4fffffff11335f00916f44154f00714f4f1",
  "15f31715f00f54f8011ff4f134f009fff08f95f06514fffffff93d15f19115f021f4fffe4dfffffffffee5",
  "f5fdfff6fcf7f6ff67fffcfdfffefffffc55f4fccff6fcedfffcfff4ff45fffc45f6fe67f5ff55f5fd55f4",
  "fcf5f6632ef048f7f8caacfffffff55195f04084f5f105f25404f04044f0402ff04024f0cff4f0cf05f266",
  "26f0cf6ef15d95f1d135f068f4fcf30ffffffffa022ff9191ffd131ffffffffef6fffa040fff004ff9111f",
  "f91fbffc4efff8af0fff040ffeabeff91d9ff9911ff8a8fffef22ef32afff2222ff22b2ef6226efaaafef6",
  "f22ff22f2ef3337ff2222fff262ef2aafeffaf2ffe263ef2f26ef33f3ff3b33ffa22fef4f304f10bf6f003",
  "26f0090cf40104f64546f4f105f20504f00144f5010ff00124f009f6fffffff00504f889cef13d1df19115",
  "f575fdf51315f048fff2f2f4f44d44f40004ff0406f4f005f20404f08144f0001ff40124fffffff08f25f4",
  "4444ffffffff1d5ff19115f03ff4ff4204ff58f6ffe226ff4d04ff4004ff4044fff005ff6484ff4044ff62",
  "2fff5135ff4ff5ffef27ff4405ffc246ffdd9dffd115ff61f4fcfa8cf99bfffffffff89f8cfc8abcf99b9f",
  "fffffffb9f9dg13/88aacfceefcf88f8df88e8cf88acefddfddfddffdffaafcf4260ff088fff4f66cf1190",
  "cf4000cf0f00cf4f08df2040cf2af6ef31f1ff0f0fcf408fcf09f4ff1159df28f4ef1fd1df1911ff020fef",
  "40734f55df7f44f76f22b3ef4011ff02114f5f115f20516f0015cf4457ff62336f009f4f08fd5f0873cf08",
  "156f13d1df3b337f063f4f48f04f39ff7f08b24f0890cf48184f08f84f7f115f6e76ff1814cf2a32ffffff",
  "ff08bf4f28ff5f2a726g19/0a1f4f"]

/-- Packed bitset 1 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask1 : Nat := sunMask% [
  "40f1ff0fffef10f2ef10f0cfffffff0ff0cf4ff0dffff4cf22f6ef00f2ff44f6df00ffcff8f0dfffffff2a",
  "f6ef55f5df19f1ff02ffcf622f6f0f8f6f002f4f44df4f400f4f000f4fffffffa8cfcff22f6f0f0fff222f",
  "6g13/445fff2a2f7f11df5ff91f5f8a8fcf62226f008f6f00224f00904f62226f44444f4f005f20404f444",
  "44f888fff00124f009f4f08f05f88c8cf08046f11d3ff1911ff4f4f4f4020ff009f6f11335f00904f44444",
  "f11006ffff0ff20605f00154f0000ff00f26f118f4f08f05f00404f08046fffffff19115f020f4ffffffff",
  "88fef88aacff89acfc888cf8888dfcf88dfa8efcfccccffcfccff888aef888fcf88f8dfffffff888cef9fd",
  "9dff9f9ff8a8fcf53315fffffff133f5f57d75f57555f13115f5f755f33515f9b9dff33ffff13135f139f5",
  "f1ff15f13515f1bf57f13d15f1b115g115/6f226fffffff2f226fffffff62f26f66666f6f22ff6f666f66f",
  "66f2222ff32226f22bf6f2af37f22626fff266f33f37f3f337ffaafef66e76f44df6f44e74f55d55f44c54",
  "f55d75f4ff55fffffff44c54f45c7ff44cf4ff6ef6fccfddf44c54f4fc56f55f55fdddddf46df4fc8e8cf8",
  "8cfef8feacf88dfcfcccccf88c8cfcfc8dfa8c8cfffffff88c8ff88cacf89cfcf88f8df88c8cf88cceffff",
  "fff99d9dfbbg16/00224f009f4f4f024f11024f4f025f31535f000f4f0002ff22226f0f8fff08f25f0f624",
  "f0806ff11d3ff3b3f7fffffff41204ff08f6fffffff01904f4000ff0f024fffffff20504f44444f222fff1",
  "0024f108f4f89f8df00404fffffff11d1ff19115f020f4f403f4fffffff11335f00916f40114f00314f4f1",
  "15f31715f00f54f0011ff0f134f009fff08f15f00514fffffff11d15f19115f021f4fffe45fffffffffe65",
  "f5fdfff4fcf7f6ff67fffcf5fffefffffc55f4fc4ff4fc65fffcfff4ff45fffc45f6fe67f5ff55f5fd55f4",
  "fcf5f66326f048f7f8caacfffffff55115f04004f5f105f25404f04044f0402ff04024f04ff4f0cf05f266",
  "26f0cf66f15d15f1d135f060f4fcf30ffffffff8022ff9191ffd131ffffffffef6fffa040fff004ff9111f",
  "f91f3ffc4efff88f0fff040ffaabeff91d1ff9911ff8a8fff6f22ef32afff2222ff22b2ef6222efaaafef6",
  "f22ff22f2ef3337ff2222fff222ef22afeffaf2ff2263ef2f26ef33f3ff3b33ff222fef4f304f10bf6f003",
  "26f00904f40104f44546f4f105f20504f00144f1010ff00124f009f6fffffff00504f889cef11d15f19115",
  "f575f5f51315f008fff0f2f4f44d44f40004ff0006f4f005f20404f00144f0001ff00124fffffff08f25f4",
  "4444ffffffff1d1ff19115f03ff4ff4204ff58f6ff6226ff4904ff4004ff4004fff005ff4404ff4044ff62",
  "2fff5135ff4ff5ffef27ff4405ffc246ffdd9dffd115ff61f4fcfa8cf99bfffffffff89f8cfc8abcf99b9f",
  "fffffffb9f9dg13/88aacfccefcf88f8df88e8cf88acefddfddfddffdffaafcf4020ff008fff4f66cf1190",
  "cf4000cf0f00cf4f00df2040cf22f6ef11f1ff0f0fcf008fcf09f0ff1151df08f4ef1fd1df1911ff020fef",
  "40334f55df7f44f76f22b36f4011ff00114f5f115f20516f00154f4457ff22336f009f4f08f15f00734f08",
  "156f13d15f3b337f023f4f48f04f19ff7f08324f08904f48104f08f04f5f115f6e76ff18144f2a32ffffff",
  "ff08bf4f08ff5f2a726g19/0a1f4f"]

/-- Packed bitset 2 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask2 : Nat := sunMask% [
  "g21/dg11/dfffffbg17/bg150/dfffffdg112/9g10/bffffffbg11/dg11/9ffffbdfffffdfffffbg40/bg1",
  "9/dffffbfffff9dg17/dffffdg11/bg12/dg16/9g16/bbg28/bdg11/bffffbg11/bg30/9fffffdg118/bg1",
  "1/bg12/bg11/bg16/bbffffbbffffbg78/dg11/dg41/dg17/bg24/dg11/dg22/bdg11/dg22/ddg21/bg41/",
  "bg53/bg17/bg41/bg47/bfdg11/dfffbg25/dfffffdg58/dg12/dg34/dg12/dg11/dg22/dg119/bg17/bff",
  "fffbg17/bg47/bg125/9dg16/9dffff9dg10/9dffff9dg10/dfffffbg35/dffffffdg47/dfffffdg23/dff",
  "fffdg23/dfffbg29/bdfffffdg16/bbg23/dg11/bfffffdg10/bbg17/9ffffbg18/9g17/bg60/dfffffdff",
  "fffdg11/dfffffdg17/dg17/dg28/bdg27/bg12/9ffffffdg29/dg10/9g10/bffffffddg17/dffffdg11/d",
  "dg10/ddg53/df"]

/-- Packed bitset 3 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask3 : Nat := sunMask% [
  "g33/dfffffbg17/bg150/dfffffdg159/bg78/bfffffdg23/dg11/bg12/dg63/bg12/bffffbg11/bg36/dg",
  "130/bg24/bg16/bbffffbbffffbg78/dg96/dg11/dg22/bg12/dg45/bg113/bg41/bg61/dg155/dg11/dg2",
  "2/dg137/bfffffbg17/bg173/ddg16/bffffffdg10/ddffff9g11/dfffffbg35/dffffffdg141/bdg65/dg",
  "228/dg40/9g65/ddg22/dg11/ddg65/df"]

/-- Packed bitset 4 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask4 : Nat := sunMask% [
  "g33/dg23/bg150/dfffffdg112/9g29/dg16/bg12/bg40/bg19/dg10/ddg22/dg11/bg12/dg33/bbg28/bd",
  "g11/bffffbg11/bg36/dg118/bg11/bg12/bg28/bbg10/bg78/dg11/dg59/bg24/dg11/dg35/dg141/bg17",
  "/bg41/bg61/dg142/dg12/dg11/dg22/dg119/bg23/bg17/bg388/bg29/bg66/dg228/dg27/bg12/dg36/d",
  "g21/bffffffddg22/dg11/ddg10/dg56/"]

/-- Packed bitset 5 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask5 : Nat := sunMask% [
  "g33/dg23/bg150/dfffffdg123/bg35/bg53/bg19/dffffbfffffdg18/dffffdg11/bg12/dg63/bg17/bg1",
  "79/bg48/bffffbg90/dg84/dg47/dg45/bg41/bg71/bg41/bg61/dg94/dg12/dg47/dg11/dg22/dg137/bf",
  "ffffbg378/dg57/bg23/bbg41/dg228/dg27/bg12/dg58/bffffffddg17/dffffdg78/df"]

/-- Packed bitset 6 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask6 : Nat := sunMask% [
  "g208/dg129/bg35/bg53/bg19/dg29/dg29/dg63/bg17/bg227/bfffffbg175/dg11/dg35/dg45/bg155/b",
  "g49/dg41/dg125/dg11/dg377/dfffffdg11/dg65/dg47/dg29/dfffffdg353/dg107/dg17/dg17/dg65/d",
  "f"]

/-- Packed bitset 7 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask7 : Nat := sunMask% [
  "f9g11/df7fffff7g11/5fffff7g15/df3ffffffdffffffffbf7g11/7g18/dfff7f7fffffffff7f7g11/dg5",
  "9/7g11/5fffffdg15/777ffbf7g11/7ffff737ffbfbffff7g11/7f7g14/bg26/7ff9b9g15/9bdfffffffff",
  "dfdfffff3fff9f9fff9bffffbbg16/9fdg11/5g15/bbg16/dffdff9bffff9fddg14/dffdffdfdg10/bg10/",
  "dfddg10/dg22/b95fffffffff7f7ffff7dfffffdffffdfffffffffbfb5ffbbffffbffffff3f5g10/d7ffbf",
  "55g16/55g117/3f7fffffffff777g10/bfffff7ffff73g16/bbg10/bg34/bg17/dfffffffdfffffffffdf7",
  "g17/dfffdg17/dfdfffdfffffff5g21/bfbg12/dg11/dg10/bfff9f9dg17/dffffffffdfddg23/dffbg114",
  "/3bg15/9b7fff9fbg15/b7bfffffffffbffffffbg18/7g17/7g21/d777fffb5fffffffffdf5ffff777g15/",
  "b3g15/dfd5ffffdg24/7ffffdg12/dg34/dg12/dg10/75ffff55g16/55fffffffff7g10/dg24/7g10/d3ff",
  "ffdbg16/dg30/bffffffbg15/9fffff9fbg15/9fbfffdfffffffbg15/bfffff9g245/b3f7g11/5ffdfffff",
  "9fffffdg17/9ffffffbg16/9ff7ffdffdg17/dffbff5ffd395fffffffff7f7ffdffdffdfbdffdg18/7ffff",
  "fb3ffff7f5g10/77g10/57g10/55fffff7g26/bfbg75/bbg19/dffdg23/9ffdffffffff9g23/9ffdg26/9f",
  "bdffffffffdfffffbbffff9f9g15/9fbfff9bdfffdg12/bffff9fdfff9ffdg21/bfdffffddg16/5dffffdg",
  "11/77g10/dfffff7g18/dg31/"]

/-- Packed bitset 8 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask8 : Nat := sunMask% [
  "g57/bg78/dg77/dg112/bg46/bfffffbg47/bg19/dg10/ddg22/dg24/dg33/bbg46/bg11/bg36/dg143/bg",
  "29/bg161/bg35/bg196/bg41/bg169/dg34/dg12/dg11/dg22/dg119/bg23/bg17/bg384/dg329/dg46/dg",
  "16/bg35/bfdfffffdg17/dg85/"]

/-- Packed bitset 9 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask9 : Nat := sunMask% [
  "fbg31/dg21/dg50/dg29/dg188/dbg28/dfdg15/dbg22/dfdg11/dg16/bg19/dg10/ddg22/dg23/ddg10/d",
  "g22/bbdg23/dffffdg15/bbg11/bfdg178/bg93/dg17/dg23/dg31/dg21/bfbg41/bg27/dfdg27/bg115/b",
  "g23/bg17/bg16/bg58/dg17/dfdg39/dfddg152/dg35/dbffffdg17/dg30/bffffffbg41/bfffdg23/bg25",
  "1/bbg22/9fffffdg41/9g29/bffdg134/bg77/bbg58/dg53/dfbdffffffffdg11/dfbg21/dfffffdg17/dg",
  "32/dfffffdg71/dg31/"]

/-- Packed bitset 10 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask10 : Nat := sunMask% [
  "g106/dg219/bg17/bg29/bg36/dg16/bg19/dfffbffffffddg22/dg24/dg10/dg22/bbg46/bg11/bg180/b",
  "g167/dg23/bg215/bg16/bffffffbg34/bg65/bg55/dg189/bg53/bffffffbg23/bg298/bg13/dg89/dg32",
  "9/dg15/bffffffdg22/bdg54/dfffffdg16/ddffffdg48/dg31/"]

/-- Packed bitset 11 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask11 : Nat := sunMask% [
  "g64/dg41/dg29/dg71/dfffffdg112/9g41/dffffbfffffbg47/bg19/dg10/ddg17/dffffdg24/dg33/b9g",
  "46/bg11/bg155/bg24/bg11/bg16/bbg10/bg90/dg59/bg12/dg11/dg47/dg23/dg117/bg17/bffffffbg3",
  "4/bg65/bg35/bg19/dg34/dg12/dg34/dg12/dg11/dffffddg16/ddg57/bg53/bffffffbg23/bg298/bg53",
  "/bg25/dg23/dfffbg53/bbg41/dg162/dg35/dg29/dg22/dg23/dg16/bg35/bfdffffddg17/dffffdg23/d",
  "g24/dg31/"]

/-- Packed bitset 12 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask12 : Nat := sunMask% [
  "fdg11/dfffffff9dg32/dfffffdg11/9fbdg14/dfddg11/dfffff7f1fff7f5f7f5f7fff7fffffdf3f3g13/",
  "dfffbf7f9g29/7f3f7f9fffffff3f5fdfffdfffff7f5fffff5f7f5f5b99dffbfbfffd5fff7f3f7ffbfddf7",
  "fdd5f9d9fff7dff7fffbfff9bff5ffbffff3f1fff99dbffdf9dff5f5f5ffffdffbdfffffd7fffbff9fffff",
  "fffbf1g10/dfdffbf9fffbd9ffffffbffbfbffffdfffffdddffbf1g17/5g10/9fffffdffdffb9bfffffbdf",
  "fd9g10/9ffdfffdg10/dfbffffbffffdffdfffffffffbffffffbg17/d5fffffff5fff7f5fdf5fdfffdfff9",
  "fff7fff7f7bff7fdb9dffffffffdffbffbbbfff3ffb7ffbdddfffffffbbd9dg125/7fffffffff7f7ffffff",
  "ffbfbffff7fff7f3fff7fff7f7fff7fffffff3ffbfffbbfffbffb7g11/7fffffffbfbg15/5dffffddg16/7",
  "dffff7g11/dfddffdddffffdg10/ddfffffddfff5fddffddfdg17/dff99ffffdfffdfd9dfffdfffdfbg12/",
  "9fddfffffff99ffffbffbffffffff9dfbdffddfdfbbg10/9fffdg19/7f7f7f599f5fffffff3dg11/9ffff5",
  "fdfdf999fff7fff7fbfbfff19ffffffffdf1b5fff99dfff7f3f7g14/bff7fffffff3bbb7fd9fbff3f9ffff",
  "fffff7bff5f7fdf5fbbffff1dfb7fffffff99fbdg13/d9dbff1fdfff5fdf5ffdff5fffffffdd7f5f9d9f7f",
  "ffffffbd7fffff7fffffffffbbff7f999fffffffffbbbfffd9ff5fffdf5fffffff9fdfdfffffffdf5f7fff",
  "fddg11/dfdfdg33/dg17/dfff5fffdd5g10/ddfffdd5g13/1dff7fddg10/ddfbdf3d1fff7f3f7f7dff5f1f",
  "9f5fbffbff1dfb7fbfffff1dff5g13/9dffdf1f1f5f5fdf5g14/dffff99f9ffd9f9g15/9fffffffdffbfdb",
  "fffdg10/9bfffff9fdfffbffff9fd9ff9fddffffdg10/bg17/bg29/bfbfffffffffbfffffbfbfffbg11/bf",
  "bg123/dff5ffdffffffff5ffddd7ff9fddffdffffffff7ff9ff5ffb9d5fff9ffffdff7ffffffff9fffffdd",
  "d5fffffffffddffff1ddfffff5ffdfd5ffdff7fff7f7ffdd95ffdffdffd5fffff7f7ffffd5fffdddffffbf",
  "ffdfb7g10/b7ffdddffff7dfffffbffff5d5fffff5ffffddg13/99f9dfd9fbdffdbg12/dg14/bdfbffffff",
  "fff9fbdffdfddfbbfdg12/dfffffdfffffff19ffffffffdf19g22/7fffdf3bffffb9g11/bffff19fffff9f",
  "fdf3bffffdfffdg14/dffdf7dff7f7dff7ffffffffdfdff3fffff7f3f7f79fd7f3b9ddffddfffffffffbbb",
  "fff39ffdffbffff3b5f7fffddffffffff7f7f7ffdfddf39ff7f5dff5fdfdddff9f9ff3dffff7f3f7f7ffff",
  "ffb9fdfbbbbfffffffffbbffff9ff5g25/7f5f5f"]

/-- Packed bitset 13 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask13 : Nat := sunMask% [
  "g112/7f5fff7f5f7f7g11/df7f7g55/7fffffffff7f5fdfffdfffffff7g25/7fff7f7f7fffffff7g11/7ff",
  "f7g19/7g17/7fff7g125/dg29/dg29/dg35/7g11/7g23/7fffff7fffbg25/7g143/7fffffffff7f7g15/7f",
  "ff7f7fff7fff7g13/3fffffffbg27/bfbg15/5fffffdg17/7fffff7g47/5g29/bfffffdfffdfffffffdfff",
  "dg31/bg11/bfffdg19/dfffdg19/7f7f7fffbfffffffff7g17/7g11/7g11/3g11/3g13/3f7g31/dg35/9g3",
  "5/9fffffffff7g13/df7f5fffbg17/7g37/5g25/dfff7g17/dg59/5fffff5g17/5g19/dg11/dfffffff7ff",
  "fff7g27/bfffffbg23/9fffffdg77/bg23/9g231/5g11/5g11/dg21/bg31/5g15/3fffffff5fffff5fffff",
  "7fff7f7fffffdfffffdfff7fffff7f7g23/7g11/7g21/7f5g67/bg23/bg29/3g35/7g29/7g11/bg27/dfff",
  "ff7fffff7g21/7f7fffff7fffbg61/df3fff7f7fff7fffffdfffffff7fffff7fffff7g25/bfffffffdg25/",
  "7fff5f"]

/-- Packed bitset 14 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask14 : Nat := sunMask% [
  "fdg53/dfffffdg11/9fbdg29/dg121/7f7f7f7bg23/bffff7g11/7g23/7g17/7fff7g14/d7fffbffdg21/d",
  "ffffffbg22/dfffffffdg39/dffffffbfffffffdg14/dffdg14/dg11/dffdg34/d5g17/dfffffdg20/bbg2",
  "4/b7ffffddg137/7fffffffff7f7ffffffffbfbg14/7fff7g13/3g35/bfbg21/ddg16/7dg16/dffffffdg1",
  "7/dg154/7f7f7f5fbfffffffff7g17/7g11/7g11/7g25/3f7g25/7bbfffd9fbg15/bg16/1dg34/9fffff5f",
  "ff7g14/d7f5fffbg10/dg41/dff5g29/7g230/dffffd9fdffd9f9g15/bfffffffdfffffffffdg10/bbg22/",
  "9ffdg225/dff5g11/5ffdfffff9ffdffdg17/bbg10/dg11/9g24/3g135/bbfffffbg34/bg63/df7g23/7ff",
  "fdf7bfffffdg16/3fffffffffdf7g134/ddfffffffdfffffdffddffffdff7g45/dg25/7fffff"]

/-- Packed bitset 15 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask15 : Nat := sunMask% [
  "fdg11/dg41/dfffffdg14/dg29/dg128/bfffffbg197/dfffffdg29/dffdg14/dg14/dg35/5fffffffdfff",
  "ffffffdg20/bff7ffbg26/7fffffdg147/7f7ffffffffbg16/7fff7g13/7g15/7g11/7g25/7fffffdg17/7",
  "g197/7f7f7g13/7g17/7fffffffdfff7g11/7g23/7f3f7g14/bg17/bg17/bg52/7fdfff5fdg15/ddffdffd",
  "g35/ddg15/dfffdg25/dg234/dg11/bg17/bg12/dffffdg10/dg12/bg10/dfdfffffdg10/bg17/bg191/df",
  "f5ffdffffffff5ffdfffffbg23/bffffffdffffdg36/9g10/dfffffdffffff7ffffdg66/7g11/dg28/bfff",
  "ffbg59/bg28/7dffffffffdffbg26/df7bfffffdg16/5fffffffffdf7g137/79ff7g11/dffbg16/7ffffff",
  "bg26/5g25/7fdf5f"]

/-- Packed bitset 16 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask16 : Nat := sunMask% [
  "fdg11/dg41/dfffffdg11/dg38/7f5fff7f5f7f5g13/7f7g19/7fdg31/bg13/5fdfffdg20/bfffffbfffff",
  "f7g19/7fffbg16/bff7ffbffffff3ffffbffffffbg124/dfffffdg29/dffdg14/dg11/dffdg35/7g27/dg1",
  "0/bff7fffdg25/7g14/bdg137/7f7ffffffffbffffff7fffffffff7fff7g29/7g37/5fffffdg17/7g215/7",
  "g17/7fdg21/7g13/5fffffdfff7fff7g14/bg22/7g17/7fff7g19/ddg16/d9ffff5g23/dd7f5ffdg12/7g2",
  "1/dd9g15/dfff5g13/dfffdfffffffdf5f7g17/dg37/dg17/dfff5fffff5g11/dfffff5g39/7g65/3g22/d",
  "g11/bg17/bg12/dffffdg10/dbfffff9fffffbffffdfdfffdfffffffdg220/dff5ffdg17/bg17/bfffffff",
  "f5fffbffffdg11/9fffffdffdg15/bg16/dffffff7ffffdg12/7g46/dffffff7g11/7g28/9fffffbg35/dg",
  "17/dfffffbg28/79g11/dg22/7fffff7ffffffdg16/79fffff9g29/dffdffdff7ffdff7g26/bff7fffdfdf",
  "fddg16/9ffdffbfffffb5fffffdg11/7f7fffffdf7fff7f7fff7fffffdg19/7fffffffdfdg23/5g25/7f5f",
  "5f"]

/-- Packed bitset 17 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask17 : Nat := sunMask% [
  "ffffff9g15/efffffffbg17/afffff8fffffc7ffffa7g17/bffeff7g10/8bffefffffffdfbf7fd73f5ffff",
  "ffff76f7fff3g17/6f7f8fffffefag15/c7ffffffafffb7ff5fffff5f9fbfdfffffffbfbg10/bbfffeb3f7",
  "fffffffeg11/ef7f7ffffffffbbf7fafbffffbff7fbbffffffbfffbfffffbf3fffef7f7fff6fffbfbf7fb7",
  "3f7fffffefe76f7fbf3fffffffffe7ff7fafbg10/7ff7fb7afffafffffe7ff7fffbfffffffffbf7fffb73f",
  "6g13/cfffdffbffffcfffefbfffffcfffffefffcfcfffffcfffff8fffefefffffabffdg11/efbg11/afffe",
  "fff7f7ffffffff73g10/77f7fff3fffffff7ffbff7fffbg16/bbfffffff7ff7ff7ffffffff7ff7g123/ef6",
  "fffffffffaf7ffffffff3g10/efffffefff6fffffffffefffbbaffff3bfffafff7fbbffeg13/bfbf7ffbff",
  "efffffffdfffffdfffdfffffffdfffdfdfffffdfffdfffffffdfffdfdfffffdfffdg11/dfffffdg11/dg15",
  "/efffbbffffcfefdffbffefcfefcf9fffffcfffdg19/abefefffffff8fffdf8bffcffbefefffffff9fffdf",
  "bbg17/b2f7ffbbfefff6g13/7ff3ffffff2fefffbfffffefeffffffffbg11/baffffbffffff3f7ffffffff",
  "f6ffff3bg15/cfefffbf3g15/ef6f4fafbfff9bafcfffffffcfffdfc7g10/d3ffff9fffdffbbf4ff7ff4ff",
  "fffff93ff5ffbbfefe7g10/cfff7fffffdfafff6f8fbfffcfbfcfa3bfffcfff5f8fffcfffffff97ff5g29/",
  "dg11/7g11/dg13/cfefffefefdfffefffcfff5fffff7fffff7fffff5fffff5g11/efffbfff8g11/dfbfdf9",
  "fffffdfffdfffffffcfefcfefafffcfefcfafffff8fffdfbfffefffffef9fffdf9fffffdfffcfff7ffffff",
  "fffa36ffffbfffff37fffffffffefffffe3g17/7ffffe7efff9bfffff3fffffbffff9fffffdg125/9fbfff",
  "bffffffbbfdfdfbfdfffffffdfffdg13/dfffffbbg23/bbfffffffffbfffffdfffdfff7f5ff7g17/7ff4ff",
  "f7g17/7f4fffeffff7ff7g14/7ff4ffffffff7ffffff7f7ff7ffffff6f6ff7ff7fff6f7fffffeff76f6fff",
  "7fffffff7fffff6fffffffffeffff7ff7ff7ffffffff7fffffffffeg11/7ffff7ffefffffff9bg11/bffef",
  "fbefeg32/bffefefefffcfffff8fffeffbafefdfffffdffffffbffeff76ffffbffffff6g17/7g29/efffff",
  "effffbfffff3fffffbg17/77ffff77f5ff7ff7ff7ff7g15/3fffffff5ff3ff6fffbfcfffffffffbfeffbff",
  "fffbff5ffffffffbbffffbffdffffffff73f6fffff5fbfff7fbfbf7fffffdfff3fffbfffffffffdg11/dfb",
  "fbfffffffffbfbfffbfff5g25/bf3f5f"]

/-- Packed bitset 18 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask18 : Nat := sunMask% [
  "g22/eg65/eg17/efffffffdfffffdg41/efffffefeg15/dfffffffeg13/dg13/bg41/eg19/bg27/bfbg11/",
  "efffbfffffbfbfffffffefeg17/efffffafbg17/afffffffffeg17/bfffffbfbfeg31/bg15/dfdg27/dg24",
  "9/efeg31/efffffefffefffffffffefffbfbfffffbfffffffffbfffeg15/bfffffffefffffffdfffffdg17",
  "/dg17/dg11/dg49/eg19/efcfffcfffffffcfffdg19/efeg13/dg81/efefffffffffefeg21/eg45/cg23/e",
  "fffffefffffdg35/dg15/dg19/eg11/dfffffffffdfafffffag11/efbfffffffff8g83/efefffefefdfffe",
  "fffffffdg151/afeg21/efffffeg23/efeg153/9g15/dfffffdfffffffdfffdg55/bfffffdfffdg111/eg5",
  "3/eg29/eg49/eg35/efeg11/afffefffefefffffffdg123/dg27/bg13/eg57/bfffffffdfffffffbfbffff",
  "fffdfffffffbfffffffffdg11/dfbfbg11/bg33/bfbfdf"]

/-- Packed bitset 19 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask19 : Nat := sunMask% [
  "g114/dfffffdfffdg37/dg23/dg21/dfdfffdg233/dfffffffdfffffbg15/dfdg27/dg63/bg17/bg179/bg",
  "45/bfffffffbg29/bg15/dfffffdg35/dfffffdg65/dg11/dfffdfbfffffffffdg19/bg15/dg19/bfffffb",
  "g19/bg41/bg41/bg33/dfffffbfbg21/bfffff9fbg33/9g15/dfffffff9fffdg19/dg11/bfffff9g13/bff",
  "fffffdf9g45/dg37/dg21/dg43/9g11/dfbfffbfffffdg11/dfffffffbg21/bg17/9g339/dg23/dg23/dg2",
  "9/dg211/bg17/dg123/dg27/bg19/dfffffffffbg23/bg17/bfffffffdfbfffffbfbfffffffdfffbfffbff",
  "fffffffdg11/dfbfbg11/bfffffffdg25/bfbfdf"]

/-- Packed bitset 20 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask20 : Nat := sunMask% [
  "ffffffdg47/dfffffdg41/dg11/dfff7fdf3f5g33/7f7fdfffffffbg23/bfffffffdfffff5fffffdg20/bf",
  "ffffbbg23/7f7g15/bffffbff7ffbffffffbg11/3g133/dg29/dg75/bg25/7ffbff7g29/7g17/7g146/bg2",
  "0/7g21/bfffffff7g21/bg15/dfffffffffdg19/dfffdg11/dg23/dg17/dg164/bffffff7g22/bg17/bfff",
  "fffff7g14/bg16/dg27/dfffffffdg29/dbffffdg23/dbff5g37/dg21/5g13/dfff5g29/dg37/dg21/5fff",
  "ff7g11/dfffff5g19/dg39/dfffbfffdg29/dfffdg11/dg14/b7ffffbfffffbg17/bg29/bfffffbfffffbf",
  "fffdfffffdg349/7g83/7g15/dg12/bfffffbg59/bg10/dg84/bfffffbg32/dfffff7fffff7g23/5ffbfff",
  "fffffdfffffffffbg10/bff5ffffffffbfffffbffdfffffffff7f7fffffdfffff7fffbf7fffffdfffbg13/",
  "dg11/dg15/bfffffff5g27/7f5f"]

/-- Packed bitset 21 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask21 : Nat := sunMask% [
  "ffffffdg15/eg31/9fffffdg27/eg13/9fffefffffffdfff7fdf3g39/8fffffffbg15/cfffffffeg13/5g3",
  "3/7g23/7f7fffffffffbfffefbfffffff7g19/bf3g147/bfffffdfffffffffdg13/9g41/bg45/7fffff7g2",
  "9/7g141/efeg31/efffffefff6fffffffffefffbfffffffbfffffff7fffffeg13/bfbfffffffefffffffdf",
  "ffffdg11/dfffdfdfffffdfffdg11/dg23/dfffffdg49/dfffffdfffffdfffdg35/dg71/7fffffffff6fef",
  "ffffffffeg37/7g31/cg27/cfeg41/dfffdfffff4fffffeg17/efeg11/cfffffffffdfffffff8fffffdfbf",
  "ffefbfffffff5fcg57/7g11/dg13/cfefffefefffffefffffff5fffff7fffff7g23/efffffff9g17/bg19/",
  "efefffafffcfefffeg11/bfffefffffefffffffbg13/7fffffffffaf6g11/7fffffffffeg59/dg339/efff",
  "ff7g17/6g11/7g35/7g37/dg21/eg37/efeg13/efffffeg17/efffeg11/eg47/efffffeg41/7fdfffff7g2",
  "9/5fffffeg15/bg13/5g27/3f6fffffdfffffffbfbfffffffdfff7fffbfffffffffdg11/dg15/bfffffff5",
  "g25/bf3f5f"]

/-- Packed bitset 22 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask22 : Nat := sunMask% [
  "99b91b3959135f7f573b3737g24/7f7777fd5f57591f13ffffff195153g18/3f33331f9f13g114/3939f35",
  "d7f571915131ff3b35df557ffffff1ff9b3f91517fd5f575d5f5fffffff195f135fd5f71f1513g12/1b9f1",
  "39fb1fbffffff5d7ff7b99dfb3bfff35dfdf7ffffff1ffbf31911ffff5ff7f91ff3ffffff39d1f3dfddff1",
  "f11f7ffffff1f31f73bbff399bf9f3939935d7ff719b53b1ff1935df55fffffff1fff331d7117ffffff9db",
  "fbbffffff5d75575f75f71f3117ffffff1f33331fbf139db11b3f1d1f5dff575d755739f1935df55ffffff",
  "f3ffb331b1157ff77f7999f9bffffff3b73335f55571f5113ffffff5f757f1bfff79bff3bbb9ffbffffff1",
  "bff331bffb3ffff77ffffffbfff3b1bff37ffdffffb1f37ffffff3b5f335f5f773f1f33ffffff1f1f339b9",
  "f73bbb11f39b91f7dff5f39351f39f39ffdf55fffffff3ff93ff9353ffdfddfb9ff9fffffff39711f7f755",
  "f7f311fffffff3f353ffbbf1ffff7ff7d5df75d7ff7fff5f75df5ff5df5f7g12/dfdffffd57f7g12/5d55f",
  "75f57f7g14/77f75fdffff9f9fbfbfbbbfd7fd7ff7fb3f9f993fffff7fffffffff9b3fb5f97fd5ddff95f9",
  "3ffffffff5dd3ff5dd7ff7bb3ffffffff5bb3fbffb39fb11b3ff9ff7f7f779f35131ff1975ff5f7fffffff",
  "ff9331f1117ff55571f1f33ffffff1f513f5f555f9f1113ffffff5f1f335f9f13f9b1bb7999337dff77199",
  "53319f1b3ddg10/9ff9bbfffffffdd577199f33ffffffbbf3b3ffd5771f9133ffffff1fd1335fdf77g12/d",
  "d7f579d1d73ffffffddfd57g20/5d57bf3f33ffffff995913df5d57g12/bf3b339b9f13g108/99b31b3d5f",
  "13ddffdf19173319f393g12/1ffb3b191317fd5777991ff3ffffff1953135f77579ffb9bffffff1f13b31b",
  "9f1399f1fbfb59f7fd7ff79955f399f1fbfdfff7fffffffff9f39951f7ff55f7f9fff3ffffff995ff3dff5",
  "f79f51f3ffffff9f59f3fbdffbfffffff91f17ff7f57f91f13fdffd7fdfff7g10/3ff91f17fdff57fddfdg",
  "15/dfdfff7fb3ffffffff3f33fb9f13fffffff939177d7f57999d9bf9f1b75df557ffffff1ff9b319111ff",
  "fffff191f17ffffff1951f3dffddf1f9913ffffff1f11f35b9f17d9b31b7d1b1f5f7f575d577f59f3935df",
  "757g12/d9db9ffd5fd7g12/595f33ffffff5f1313ffffff5f13b35b9f13g108/bbbb3bffffff7f7f773b3f",
  "773bffbf7fff77ffffff3ffbf33b3f37ff7f773bff3bffffff7f7f777f7ff7bf3b33ffffff3f3b333bbf3b",
  "dffd5f7dfdf7dfff5719ff135df5ff5df557ffffff1fff331bf537fdf55719ff13ffffff19f5135ffd571f",
  "f513ffffff1ff5f71fff13g108/99b99bfb3f33ddffdf5d5d5739f1935df55fffffff1ff93f991397fd555",
  "7g12/9951935f5577g12/1ff1373bbf33"]

/-- Packed bitset 23 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask23 : Nat := sunMask% [
  "f9g12/7ffffff7g33/dfffffdbg12/5dg21/37ffff9fdg125/7ffbg86/7fffbg10/dfffff9fdfffffffffd",
  "fdg11/bfff99bffffdfffffbg10/9f9ffdfddfffff7g10/3ffffbbg16/d7fff9dff7ffffddffdf55ffffff",
  "fbfff7ffd73ffffffffddg10/ddf5dfffffffdff57g13/dfff5fffbb5g11/5fdff55fffffdffffddg14/b3",
  "fffff7fffdfbfffffffffbff37fdfdddfdff57fffffffff777fdbffffffff7g13/dfff7fdfffffffff7fff",
  "ffffbfff7fffffffffdfffffbg17/5f7fffdf7fffffffbfffffff9g21/bffffffffbg14/bg53/bg24/dfff",
  "ffffdfffffffffdf7g16/dffffddg21/dfdg21/dfdffffbfbfffffffffdg11/9fbg17/bfffffffffdfffff",
  "dg13/dg27/bg115/bfffffffffdffff99f57fd9f9fffdg10/bff9g11/7ff9dbfffffffffbbfbffffd57g13",
  "/bff7ffdfdf7g14/d7f7ffdfd7ffffffffdfd5g21/5g16/df95fff5d5g21/df7g110/bbg10/dg11/bg23/9",
  "1ffffd5fffddbfffffffffd9ffffff7g17/bfffdbbffffffbg14/dffdffdff9g44/9fffffdg17/bg228/bb",
  "b7g11/5ffdf7ffd9fbdffdf75g20/d5g15/d9ff7fffffffdfdg11/3fffdbff5g134/bg34/bg42/bbg21/bf",
  "fffffdfdfffdfdffffffffbffffffff7fffdf7g17/5ffffffffdg14/7g117/dffdffffffffdffdfdfffdff",
  "dfffffdff7g15/dfffffdg15/ddffdfffff7g17/7fffffff"]

/-- Packed bitset 24 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask24 : Nat := sunMask% [
  "fbg12/7g40/dg19/7g23/7ffffffdg215/7fffbg28/dfdg15/dbg22/dfdg11/7g16/bg17/7g12/ddg17/7f",
  "ff77g35/57g17/7fffbb5g11/7g11/dffffdg16/bg11/bg37/7g69/bg41/bg30/bg93/dg17/df7g21/dg53",
  "/bfbg21/9fbg17/bg29/dg27/bg233/d7f7g14/dfdg39/dfd7g29/7g110/bbg10/dg11/bg23/9bffffdg17",
  "/dg29/bbffffffbg321/bbf7g11/7ffffffffbg47/bff7g26/bff7g134/bg77/bbg28/dfdfffffdg21/dg1",
  "9/5g23/7g120/dg95/7fffffff"]

/-- Packed bitset 25 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask25 : Nat := sunMask% [
  "f9g60/bg41/bg217/7fffbg28/dfdg15/dbg11/bg10/df9fffffdg22/bg30/ddg17/7fff73g35/dg22/bb7",
  "g11/dg11/dffffdg16/bg11/bg107/bg41/bg30/bg111/dg431/dfdg39/df9g141/bbg46/9bffffdg17/dg",
  "29/bbffffffbg393/bff7g29/7g212/bbg30/dfffdfdg17/7fffdg19/7g23/7g117/dffdg11/dg56/dg34/"]

/-- Packed bitset 26 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask26 : Nat := sunMask% [
  "f9g60/bg12/5dg21/37ffffbg217/7fffbg16/dg11/dg17/9g12/bg17/dg17/3ffffbbg25/7ffffddg17/7",
  "ffff3g23/5dg10/dg18/5fffbb7g11/dfdfff7fffffdg31/dfbg12/bffffffffdffdg14/dg23/dfffffdg1",
  "7/bg19/bg17/dfffffdfffffffffbfffffffdg30/bg14/bg53/bg42/dg23/dg24/dg21/dfdg222/bg14/dd",
  "ffffdff9fffdg10/bff9g29/bg26/dfdg22/dg55/bffffdfdg134/bbg46/9fffffd7fffdfbg39/dbbfffff",
  "fbg14/dfffffdg71/bg231/7g51/7g19/7g21/3g220/bbg34/dg19/7fffdg19/5g23/7g117/dffdg11/dff",
  "fffdffffffffdg44/dg31/"]

/-- Packed bitset 27 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask27 : Nat := sunMask% [
  "f9g12/7ffffff7g33/dg19/5dg21/77ffffffdg125/7g89/7fffbg16/9g11/dg17/9bg22/9fdg22/3ffffb",
  "bg17/7g12/ddfffff7g11/7ffff7g23/5dg10/57g17/7fffbb5g11/5ffff55fffffdfffffdg15/bg11/bg1",
  "2/b7g22/77g11/7g17/7g11/7g11/7g15/bg17/7f7fffff7g46/bg93/dg17/dg23/dg271/bg15/bf77ffdf",
  "9g17/9g11/7ffffbg10/bfbg23/7ffffff7g14/d7f7fffff7ffffffffdff5g21/7g16/dff5fff7g25/7g12",
  "2/dg35/dbffffd7g16/dffffff7g23/bffffffbg23/bg297/bbf7g11/5ffdfffffdfffffdff7g21/7g16/9",
  "ff7g21/3fffffff5g212/bbg54/7fffdf7g17/5g23/7g117/dffdffffffffdffffffffdffdg47/dffdg23/",
  "7fffffff"]

/-- Packed bitset 28 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask28 : Nat := sunMask% [
  "g247/dffdfffffffdg17/ddffdffffffffdff5fffffffbg18/bff7fffbg28/dg17/bf3g10/9g10/df3ffdf",
  "dffffffbg15/bbg30/ddffdfdg12/7ffff3fffffffffdg11/df5dfffffffffb9g22/bb7g11/dfffffffbff",
  "9dffffd5g25/df9fdg10/bffffffff9fd9g14/dfffff9g23/9g17/bg37/dfffbf9fffffffff9f3fffffdff",
  "fbfbbg20/bffbfffdg10/bff9g29/9fffffdffffb9ffffffffbfbdffffbffffff7g52/77g22/dg17/7ffff",
  "fdg115/7g22/ddg16/dg10/7fffffdg35/7fffffffdff9fbg20/9ff9fffdg10/9ff9g14/999g12/bffffdd",
  "ff9fbbg14/dfdg61/dfffbg10/df9dfffdfdg15/bffffbg113/bb35g11/dg10/bg21/bfffffd777fd99g10",
  "/df35fdff75g13/dfbfffdbbf5fbffbg20/bg26/3fffff7g26/bff9g11/dg258/7g21/7g19/7g21/77ffff",
  "ff7g109/bbbbg80/bfbbg15/bbfffffffdg22/dfffdfdg17/7fffdg19/5dg22/5g116/ddffdg11/dg14/df",
  "f7g23/7g17/dfffdg27/"]

/-- Packed bitset 29 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask29 : Nat := sunMask% [
  "g247/dg32/dg41/7g32/dg41/dffffdg56/ddffffdg12/7ffff3g35/dg22/bb7g22/9dffffdg26/dfbfdg1",
  "9/dffdg14/dg140/bfffdg49/dfffffdffffffffbg338/bg20/dff9fffdg10/bff9g14/9fbg12/bfffffdf",
  "fdg17/dg78/dfdffffffdg134/bbg46/bfffffdffffdfbg10/dg28/dbbffffffbg396/7g29/7g212/bbg30",
  "/dfffdfdg17/7fffdg19/7g23/7g117/dg56/7g49/"]

/-- Packed bitset 30 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask30 : Nat := sunMask% [
  "g289/dg65/dg30/dg10/dffffdfdg54/dfffffdg17/3g35/9g208/dfffffdfffffffffbfbfffffdg30/bff",
  "fdg43/9g11/9g100/dg23/dg220/9fbg20/dff9g14/bffbg29/bffffddffdg17/dfdg65/bg10/dfdffffdg",
  "17/bg118/bfbg23/bg32/df9g10/df7ffdg19/bfffdbbg87/bg539/bg54/dfdg21/dg19/7g141/dg78/dg2",
  "7/"]

/-- Packed bitset 31 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask31 : Nat := sunMask% [
  "g300/bg18/bg35/dg48/dg54/dfffdg19/3g35/9g128/bg79/dfffffdfffffffff9fbfffffdfffbfbg28/d",
  "g10/bg53/bfbg89/dg23/dg220/9fbg20/dff9g14/bffbg29/bffffddffdg17/dfdg83/dg17/bffffbg220",
  "/bffbg80/bg14/dg280/7g41/7g256/dg23/dg19/7g23/dg196/dg27/"]

/-- Packed bitset 32 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask32 : Nat := sunMask% [
  "g292/5g33/bg28/dg17/bg12/bg17/dg22/bbg30/ddffdfdg12/7ffff3g23/5dg10/9g22/bbg12/dg10/9d",
  "ffffdg26/dfbg12/bffffffff9fd9g14/dg85/dfffffdfffffffff9fbfffffdfffffbg28/dg10/bg53/bfb",
  "g65/7g23/dg17/7fffffdg138/ddg16/dg10/7g41/7g12/bg20/dff9fffdg10/bff9g29/bffffddffdg17/",
  "dfdg65/bg12/bffffdfdg244/bg83/9g11/dg258/7g21/7g19/7g21/7g201/bffbg15/bbfffffffdg22/df",
  "ffdfdg17/7fffdg19/5dg22/5g132/dg14/dff7g41/dfffdg27/"]

/-- Packed bitset 33 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask33 : Nat := sunMask% [
  "99fbg47/7ffffffffd9g12/57g158/dfffffbfffffdg53/9g17/bbffffdfbg10/dfffffdg10/dg17/d9fff",
  "fffdffff9g12/dfffffdg15/dffffffbbg16/dfffffdfffffff7fffdg19/3fffffffffdg12/77g10/b9g16",
  "/bg112/bg16/dfffffbg17/bfffffdfffffffdg17/dfffffdfffff9fffffffff9ffffffbdfffbfbg16/dg1",
  "1/dg10/bffffffdfffffdg30/bfffffffffbg24/dg13/7fffdg24/57g22/dg18/7ffffdg113/bbg23/7g17",
  "/9fffff3ffff57g17/bfffff7g22/dffff9fbfffffffffdffffddffffbffffffdg10/bffbg10/dg18/bfff",
  "fffffdfdg15/dfdg16/dg42/dg18/bffffdg15/bffbff9bg220/bdfbfffffffffdg10/bffffffdg13/9g10",
  "/dffffdg22/bff9g11/9ffffdg268/bfbffff7g17/7g11/bbg11/7g116/bbbbg44/bg35/bfbbffffffffbf",
  "fbffbbbg34/dg17/bf7fffdf7g17/7g23/5g129/dfffffdfffffff7ffdg18/9fffffff7g17/3g20/9ffbff",
  "bfbfff"]

/-- Packed bitset 34 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask34 : Nat := sunMask% [
  "g300/dg25/bg10/dg35/bffffffdffffdg18/dg40/dfffffdg11/dg19/3fffffffffdg13/7g10/b9g184/d",
  "g23/dfffffdfffffffff9fffffffdfffbfbg39/bg43/bfffffffffbg24/dg17/dg24/57g22/dg18/7ffffd",
  "g156/dg10/5g54/bfffffffffdffffddg11/dg10/bffbg29/bffffffffdfdg15/dfdg16/dg42/dg18/bfff",
  "fdg21/dg221/bdfbfffffffffdg31/9g15/dg22/bff9g11/dg280/7g159/bbbbg80/bfbbffffffffbg42/d",
  "g19/7fffdf7g17/7g23/5g129/dg43/7g38/dg11/"]

/-- Packed bitset 35 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask35 : Nat := sunMask% [
  "g300/9g18/bffffffbg10/dfffffdg29/bffffffdffff9g18/dg22/bbg16/dfffffdg31/3g23/7g11/9g15",
  "2/bg31/dg23/dfffffdfffffffffdffffffbdfffbfbg39/bg78/dg42/dg23/dg23/dg220/9fbfffffffffd",
  "ffffddffffbg17/bffbg29/bffffffffdfdg15/dfdg16/dg42/dg18/bffffdg21/dbg220/bg23/bg20/bg3",
  "8/bffbg292/7g322/dg19/7g23/dg224/"]

/-- Packed bitset 36 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask36 : Nat := sunMask% [
  "g240/bg77/bbffffffbg10/dg35/bg11/9g18/dg15/dffffffbbg16/dg37/3fffffffffdg24/b9g16/bg21",
  "9/bg41/bg78/dg42/dg23/dg23/dg220/9fbg20/bg17/bffbg10/dg29/dg15/dfdg59/dg23/dg21/9bg220",
  "/bg12/dg10/bg20/bg10/dffffdg22/bffbg11/bffffdg268/bffffff7g29/bg286/bf7g47/dg165/bg52/",
  "bfbfff"]

/-- Packed bitset 37 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask37 : Nat := sunMask% [
  "99g58/ddg12/57g158/dg91/bg10/dg34/dbg11/dg12/dfffffdg15/dg24/dg13/7g23/3fffffffffdg12/",
  "77g10/b9g236/bg41/bg78/dg13/7g28/57g22/dg23/dg113/bbg23/7g17/9g10/57g46/dffff9fbg14/dd",
  "g22/bffbg10/dg29/dg15/dfdg59/dg23/dg21/dg221/bg12/dg31/bg10/dffffdg22/bffbg16/dg268/bf",
  "fffff7g29/bg286/bf7fffdf7g17/7g23/dg165/bg46/dg11/"]

/-- Packed bitset 38 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask38 : Nat := sunMask% [
  "99ffff39ff9f5f7fff3ff7bg32/dffff5dg13/3dg25/dg120/dffffdfffdfdbfd9fdffbbffdffdg10/9bff",
  "9fd9ffdffffddg14/9ffffdffdfff9g13/dfffdf9fbfffffffff5d7fffbbg10/7dg10/3fffff99ffffffdf",
  "fffdg13/7ffffdfff1f1fffffffff9fbfff7g12/dff9ffd7ffffff53ffff99ffdff5g11/3ffdf55fffffff",
  "fdg13/7dfffffffff311g17/5f9fb95fffffff5fff5f5ff55fffffdfffffdfffffff3ffb7fbff3ffffffff",
  "9g14/37fffffff1ff15fffffff5ff5ff5fffffffff3g13/3fff3fffffbfffff7fffffffbfff7f7fff7g23/",
  "3fffff7f3f7f7fffffff3f7fffffff7fbbbb7f3bff7f7fff7f3bf77ffbfbffffff7fffffff3ffb7ffbf77f",
  "ffffffbg14/37ffff7ffff337fffffffbfbg15/7dffff5d7g15/7dg16/dffffffd57g17/7ffffdg17/77ff",
  "5fdg113/bb3fffffffff7f7fffff1ffff99g16/9g10/5g18/b3ffff7fffff5g10/3fffffdfffffbbff7bff",
  "3fffffff19ff3fd9fbfffdg10/bffbbg28/bbg19/9fffff5fdf7g13/dd7f5f9dfd7ffffffffdff5g21/5g1",
  "8/b1fffdd5g19/dfff7g217/9ffbfffffffffdffff9dfdffddf9g17/9ffddfdffffdffffdg22/bffbfffff",
  "fff9fddffffdg10/bff1ffffffff9ff1ffdffdffdg14/3ff9ff1ffdfffffdg20/dfffffbg17/5g110/9bb1",
  "g11/5ffdff7ff9fb9ffdff7g14/9fb9fff5g19/3fffffff7f1b1fffffff7f1g117/bbbb7fffffff7f7fff3",
  "bff7ffbffffffff7g13/7fff7fffffff3g23/bffb7fffffff3f3fff7fffffdffddf7dffffdfffdf3bg10/7",
  "fffdfffffff3fffbf5bf5bffdf7g17/7dffffddf1ff59fffffff9ff5g116/99f99ffbff3fddffdffffddff",
  "9f99f7dff5g13/9bf39ffdd7g17/39g19/5fffff7fffff"]

/-- Packed bitset 39 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask39 : Nat := sunMask% [
  "f9g19/7g33/dfffffdg13/7dg158/bg90/bg10/dffffbbg11/dg17/9ffffffdg23/dg15/bfbg22/d7fffff",
  "ff7ffffffffdg14/7ffdf7fffffffffdg13/7dfffffffff757g17/5fffbb5fffffffdfff5fdff55g28/bff",
  "ffffffdg14/b7g22/5g12/7g17/7g19/bg39/7fffff7g21/bg24/bg14/bg53/bfbg21/ddg17/dg16/dffff",
  "ffddg23/dg149/7f7g39/dg19/7g21/3g11/bbg14/bbff7ffffbg14/bg32/bg20/9fffffdfdf7g14/d7f7f",
  "fdff7ffffffffdg24/dg19/5fffdg25/7g220/bfffffffffdg13/bg20/dfffffffdffffdg34/9fddffffdg",
  "220/9bb5g11/5ffdg11/dg17/9fbg46/1g135/bbg40/bg59/dfffdfbbg22/bffffffbf7fffdg19/7g11/5f",
  "fffffffdff5g128/ddfffffffddffffffffdg19/7ffffdg19/dg19/dg11/"]

/-- Packed bitset 40 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask40 : Nat := sunMask% [
  "f9g20/bg37/ddg13/7dg25/dg159/bg63/bg10/dfffffbg11/dg16/d9ffffffdg23/dg40/dffffffff3fff",
  "fffffdg14/3ffdf7fffffffffdg13/7dg10/dg18/dfffbbg12/dfdfff7g25/bff3ffffffffdg14/37fffff",
  "ffdffdg11/5ffdg47/bg53/bg13/bg15/bg23/bg53/bg24/dg17/dg16/dffffffd57g22/dg17/7fffdfdg1",
  "13/bbbg22/bbg16/9g10/5g18/b3g21/7fffffdffffffbg14/9dff7ffffbfffdg10/bffbbg28/bbg19/9ff",
  "fffdfdf7g14/dfffffdg36/dg18/bbfffdfdg244/bfffffffffdg47/dg37/dg280/7g41/7g135/bg93/dg1",
  "1/dffbg29/bf7fffdf7g17/7dg22/5g129/dffdfffffdffffffffdff7g21/d7g18/dg19/dg11/"]

/-- Packed bitset 41 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask41 : Nat := sunMask% [
  "99ffffbbg10/bg41/ddg13/7dg25/dg120/dffffffffdffbff9fffffbg20/9ff9ffffffffdg14/dg11/9g1",
  "9/9fbg10/dffffbbg22/bfffff9bg11/dg18/dfffbg11/9g18/dffdffdffffffff7g23/7ffff77ffffffff",
  "dg13/7dfffffffff7d5g17/df9fbbg14/dfff7g19/bffb7fbff3ffffffff9g14/77g19/dff5g116/bbffff",
  "bbg10/bg15/7fffffffbfffffffff7fffffffbg15/7fffffffff7f7g26/dfffffdg34/dffffffd57g22/dg",
  "18/7ffdfdg113/bfbg17/1g33/5g19/3g27/dffffffbffffffbfffffffddg22/bffbbg28/bbg19/bfffffd",
  "fdg16/dffdg39/dg18/bbfffdfdg19/dg221/bffbfffffffffdg31/9g10/dffffdg25/bg11/dffffdg13/9",
  "ffffffffdg29/dff5ffdfffffdg20/dfffffbg128/dg17/dg29/bfbffff5g29/1bg128/bbbbg14/bg65/bf",
  "fbffffffffbg15/dg11/dffbg29/bf7bffdf7g17/7dg22/5g126/bg11/dfffffbfffff7g14/bff9fffd7g1",
  "7/39g19/dg11/"]

/-- Packed bitset 42 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask42 : Nat := sunMask% [
  "fdg59/dg13/3dg155/dffbg14/dg10/dfffbfdg24/dg29/dg13/ddffffbg11/7g11/bfffff9g31/dfff3f3",
  "g15/7g12/dffdffdffffffff7ffffffffdffdg11/7ffdf5fffffffffdg13/7dfffffffff777g23/dffffff",
  "fdfffff5fff7g11/dfffffff3fff7fbffbffffffff9g14/77g145/3bff7g14/bffffffff7fffffff3fff7f",
  "fbf7ffffffffbg14/77fffffffff777g25/7fffffdg17/7g25/dg23/dg21/5fdg133/5g33/5g19/7g21/7g",
  "15/7bff7fffffff3fff7ffbg16/bg32/bg20/bfffff5fdf7g13/ddffdfddg62/dg19/dg234/dg31/dffddf",
  "dffffdffffdg34/9fddffffdg220/dg17/dfffffbfffffdg17/bfbffffdg29/bg11/dg135/bbfffffbg58/",
  "bg27/dffdffffffffdffbg14/dg14/bf7fffdf7g17/7fffffddffff5g135/bff7fddffdfffffdffbffff7d",
  "ff5g13/9bf3ffffd7g17/bdg19/5fffff7fffff"]

/-- Packed bitset 43 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask43 : Nat := sunMask% [
  "99b99f33333fffdddf99df9fb3373fffffff15111f3f333f91f1ffffffff11f1ffbfbbbfffd75ff7f55f11",
  "191f99999fffffff53151f99f99f31f11ffdfddf19ff5fbff73f77ff7f1ff19f3ff11f91f19f11f11f11f1",
  "ff15ff1ffff75f57f55f11f11fffffff1ff11f53f7ff99f99fb9fd9ffdfddf9bff9fbfffbfffffff99fddf",
  "bff99ff9f99f99f99f99f9fffdf99fffffdfdfffdff9ff9f99f99fffffffdbfd9fdddfdf775fdfffdfdf57",
  "ffdff77fff7g13/5fdfd5ffdf557fdf55ffffd57fdfffdfdf57dfdf555fdfdddfdf5fffdf5f5fdffd9fbff",
  "7111ffdfdfff51f1ff7373ff77g11/5f5ff5f11ff7193ff5fffff5113fffd7dffffffffd111fff9f9ffff1",
  "1fff159f999d9ffffffffdddff999f9fb3373f777f7ff1111f3f333f91f13f1131ff19f1ff15111ffff75f",
  "ffffff11111f99f99f1ff11f57555g109/bbfbbf33733fffffff337f7ff3f73f777f7f33733f3ff33ff3f3",
  "3f7ff77f33fbff37f33ffff77fffffff33733fbffbbffff33f7f773fbd999f31153ffddddfffffffbf373f",
  "777f7f33f33f3f11ff93f11f99111f11f1ff15111fffd75f5fdf5f1159ff99bb9fbff51f571f1ffbd99ff9",
  "d9dffddddffbffbffbffbfffffffffd99ffff99ffbf99ff9d99ff9f9fffffbbfffdfdfffdddffbffbff9df",
  "9ffff99ffbdf9fbbbbbfbd11dffddddf991f1fbb373fffff7f99111fbf119fffffff9f119fb9f1ffdd111f",
  "ffdf5fdff55ffb119f99999f9ff91fdb151ff9999fbd999fffffffdddfdfbbffbfffffffb9999fbfb99f99",
  "f99f99999fffffff9d999fffdfffdfffdff99dff9999ffbfffbfdb9d9f9f999fb99b9ffddddfffffffbfbf",
  "bfffffff99999ffffddf99f99f99999fffffff9dd99fffffffdfdfdf99999f99999f9ff9bfdb9dff99999f",
  "b9999ffdddff999f9fbbg10/99999fbfbbbfddfddf9b999f99f9ff9f999fffdfdfdfdddf99999f99999f9f",
  "f99fdb9dbg109/9f99fff7f3fffdfdffffffffb7f7ffffffff1519ffff11ff95f5ff1511ff15g12/dfff57",
  "d5ff9d99ff9d99ff5ff1fff715ffbf999ff1111ffdddff111fffb33f3fffffff13111fffffff99f31f1131",
  "1ff1f1ff15f11fffd75f57d55f51159f9999df1ff11fff151fff999fff191ffddddff19f9ffbbfbff77f7f",
  "f1191fffdd5ff7fd7ffffffff1f9fff5191fffdf5ff7dddff11b1ff99f9ffff91ff31d3ff999ff7151fffd",
  "ddfff55ffff337fff7ffff3f51ffbfffffbbf9ff3f11ffffffff3d11ffffd7ffffffff3311ffb999ff3ff1",
  "fff7f5ffdfddff7f75ffffffff5f5fffff77ff7f7fff5f55ffffddffdffdff5f55ff7ff7ff5ff5fffff7ff",
  "5ffdff5f55ffffffff5ff5ffdfddffbbbbbf39311ffdfdff193f1fbbf73fff7fffff311fbfb99fb9f11f19",
  "351fffffff1f351ffff7dfdffddf19313f9bb99f9ff11f5b359f99999f39159ffddddf111fffffffff777f",
  "ff9f91ff3f119ffbf3bff1119fffffff15119fffd7df57d5df3333bf9f9d9f1ff19f53379ff9999ff1111f",
  "fffffffddfdff3373ff77f7ff1f11fffb33ffff11ff5511ff1f3fff531fffffffff7d55ff1111ffb999fff",
  "f11ff3151fffffff35911fffffff11df1ff3b73f77ff7f11911f3f991f91f11f55d55f15f1fff5913fffd7",
  "5f5fd55f11911f99999f5ffd7f5395ff"]

/-- Packed bitset 44 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask44 : Nat := sunMask% [
  "99f9ff3b37bfffdfdf9fff9fff3fbg32/df1g10/d7dg14/9999fffffffdffdff9bf99f3ff51fffffdf5bff",
  "7fffffff7fff7g10/11f9fff9f1bf3ffbffbg18/5f1fff1g13/dfffffbbffdffffdffffffdfbbff9fffffb",
  "g13/bff99fffffbfbffbffbff9g12/dg11/9ffbff9g10/ddfdfdfff7f5fffffdfff5fffffff7fff7g17/df",
  "ffffdf7fff7g13/dfffffdfffdf5fffdddfffffffff7f7g11/555ffdffffffff7fff777g17/5fffffffff5",
  "ffffdg12/d7dfffffffff555fffdfdffff7ffffdddf999d9ffffffffddfffddg10/7fff7fffffff3ff33fb",
  "ff3ff3fbfff9df9g11/77fffffff1f911fd9f9df5ff5g116/bbffbf3b7f3fffffffbbfffffbf73g13/bfff",
  "bffff33fffffff3ffbg11/77fffffff7f733ffffbbg13/bfbdbf7f1f3fffdg11/377f7g11/3ff7ffffffbf",
  "9f17fffff5g11/77fffdg15/bff5ff5f5f7g109/bfbbbfbf15ffffffff9f3f1fff373g16/1ffffffff9f13",
  "ffbff9g10/df7ffff7ffff139fdf99dfffffffdf55fff999ffbffdbfffffffddfffffbg16/bffbbfffffff",
  "9b9bg16/dg16/999ffbfffffdfddg12/dffdffdg37/99bbg24/dffffffffdb99fffffffdffdg218/9f9bff",
  "fffffffdg31/9ffdffdff9fdbfffdg18/ddff9f99ffdf99ffdff9ffffddfffffffff93f1ffffffff93g34/",
  "93ffffdg14/5fffff5fff7f9ff9ffdfffffffff7f5g110/dddff79ddfffddg10/bbg24/9ff7f9bg16/dfff",
  "ffffff7fd9ffffffff7ff9g10/dfff7f7fffffffff7fffffff7fff7g17/dfffff5f5g27/5f5fffffffff5f",
  "ffffdfdfffbbbbg14/5d7f5ffbg28/193g19/dffffddf1ff97fdbb9df9ffbff5f7fdfff999ff99f9fffdfd",
  "ffb3g25/9ffff3bff993g16/d7dfffd5dfff37bfffbfbffff1ffff7g117/3d9g13/5ffbb73f7fff7ffffff",
  "f3ff91f9ff39fdddfffddg12/d75g13/d9999f5ffffffff7ff"]

/-- Packed bitset 45 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask45 : Nat := sunMask% [
  "ddffff7bffbfffffffdfff9g38/df5g28/dddfffffffdfffffdffdff7fff1fffffdfffff7fffffff7fff7g",
  "11/1fffffff5ff7g24/5f5fff1g13/dg21/dfffffdfffffbg23/bg10/dg24/9ffbg14/dg119/dffdffffff",
  "ff7ffff7g18/5g14/dg24/5d5g10/7ffffffdfddfddffffffffdfffffdg22/7fff3ffff3ff7fffffddfdg2",
  "7/9f9dg127/7bff7g14/bf7g23/77g33/7f7g25/7g20/7ff7g32/dg35/7ff5g131/dfff1fffffbg25/dfdg",
  "29/1fffdf9fdg23/bg14/bg20/bg44/99bffffffffdfdg13/dfffffdg37/ddg26/dffffffffdbf9fffffff",
  "dg221/dg12/dg34/dffdffffdffffdg19/dffdfd9ffdfd9ffdffdffffdg10/bff9g71/dfffffbffbffdg11",
  "/dg110/dfdff7dfffffdg11/bg25/9ff7fdg27/7fd9ffffffff7ffdg141/bg61/bg23/ddffdffdfffffdff",
  "bg26/9ffff7bffdf7g23/ddfffffbfffffbffff5g122/7g15/dffbf7bfffff7fffffff7ffffffff39ffddg",
  "34/9999f7g11/"]

/-- Packed bitset 46 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask46 : Nat := sunMask% [
  "99f9ff3bg10/9fffdg38/dg12/d7dg14/9b9dg130/dffffffdfbbff9fffffbg47/dg11/9g17/dfdg17/7g1",
  "1/7g17/dfffffdg19/dfffffdfffffffffdddfffffffff7g14/ddffdffffffff7ffff7g18/7g14/dg13/7d",
  "g10/d5g17/dg217/bbffff3bg10/bbfffffbg16/bfffffffff7g23/7fffffff7fff7g25/7g20/7ff7g25/5",
  "7g17/7ffffdg21/5fdg113/bbbffffdg12/1ffff7g17/bg10/57g16/df7fffffffff9bffffb9g10/dffff9",
  "f9ffbffdg15/bg16/bffbbfffffffdfdg34/999ffffffffdfdg19/dg37/dg27/dfffffffffbbbfffffffdg",
  "221/bffbfffffffffdg31/bg10/dffffdg22/bfdbffffdbg10/dg10/bff9ffffffffbg56/dg11/bffbffdg",
  "11/dg112/dff7ffdfffdg11/bg25/9ff7fdg17/dfffffffff7fd9g11/dg227/ddfffffdfffffdffbg31/7b",
  "ffdf7g17/7dg11/bg10/dg138/5ffbffbf7fff7fffffff3fff3f9ff39fffffffddg12/d7dg13/d9f99f5g1",
  "1/"]

/-- Packed bitset 47 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask47 : Nat := sunMask% [
  "f9f9fffbf7g16/bg34/df1g27/9b9g15/bf9fffff5g47/7fffffbg135/bg132/55fffdg12/77g33/dg24/d",
  "fffffdg11/dg220/bfffffb7g10/bfffffbg85/dffff3g17/3g29/7ffffffdg40/7g113/bbffff15g46/df",
  "fffff9g22/9fffff9g11/5ffff9f9fffffdg46/dg34/999g10/dg58/dg270/bbfffffffffdg42/dffffdg1",
  "8/dfffffdbffff9ffffffbffffdg10/b7g82/bg12/7g114/dffffddfffdg11/bbg24/9ffffdg29/dg240/d",
  "g15/bg31/3fffdf7g28/bg12/9ffff7g119/bg16/bb7g23/7fffffffffdg29/9fdg14/"]

/-- Packed bitset 48 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask48 : Nat := sunMask% [
  "fdfdg12/dfffffffff3g34/df5g27/b99dg10/dfffffddg14/bff7g23/7g10/3fffffbg18/5fffff5g76/b",
  "fffffbg27/bg137/dffffffff7fff77g18/7fffffffff5ffffdg24/df7g10/7ffffdffffddddffffffffdg",
  "20/7g11/7fffffffffbffffdf9g27/dfddg146/bg62/7g22/dg22/37g28/bffffff5g35/5ffff7g133/7g3",
  "3/dg29/dfdfffdg16/dddg51/bg35/999g10/dg19/dg65/dfffffffffb9g11/dg220/dg10/dg42/dffffdg",
  "24/9bffff9g11/dg58/bg32/dffbffdg122/ddg22/bg30/9bg28/ddg22/dg53/7g70/dff7g32/9bg24/ddf",
  "fffd7ffbb9dg15/ddg15/bg35/9d3g23/dg17/5ffff7g133/7ffbb77fffff7g17/dffddg34/99ddg13/"]

/-- Packed bitset 49 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask49 : Nat := sunMask% [
  "99f9ff3bf7ffffffff99dfffbf37g14/3f33ff99f1fffffffff9f1g10/dg16/9b9g128/b9fdffffffff9bf",
  "fffbg24/9fdfffdg46/dbffffdg29/7g17/dg11/5dg12/dfffffdfff7fffffdddfff5fffff7g13/35fffdg",
  "12/37g16/7g16/dg13/7g10/b9ffffbffffffbffffbg219/bbffff3b7g10/b7ffffbg16/bffffffbg34/7g",
  "23/bdfdff3d5dfffdg10/bf7fff7g17/9ffffffd5ffffffdg16/dg15/bfffff5fdg113/bbffff15g10/7ff",
  "fff37g16/33g10/57fffff9g10/dg11/9fffff9g11/9ffff9f9g14/dddfffbbg16/bfbbfffffffffddg29/",
  "dffff999ffbfffffdfdg87/9fb9fffbbbffffffffdbg220/bfbbfffffffffdg10/bg19/bbg10/dfffbdg18",
  "/dfffbffbfffd9ffffffbffff9fffffbffffd1ffffdfffffb5fffff7g22/9fffffd7ffff9g22/df9fffd9f",
  "fff5fffffff9ffffff9fffffdfffdfffff9fffffbg35/9f9g17/dfffffffffdfffffff9fffbffffffb9ff7",
  "d5dfffdfffffd7ffffb3g21/bbf9ffff5g17/dfffffffff3f99g11/dg227/dffffdg10/b7g28/bf7ffff57",
  "g16/d7g10/bg12/dfffbbg119/bg10/ddffffbbfff7g11/3fbfff99g10/1dg12/dg15/d9ffff5fffff7bbf",
  "ff"]

/-- Packed bitset 50 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask50 : Nat := sunMask% [
  "99f9ffbbg16/bg23/99f1fffffffff9g12/dg16/9b9g129/dfdffffffffdfffffbg24/9fdfffdg52/dg47/",
  "dg12/dg12/dfffffdfffffffffdddfffdg20/dfffdg13/7g33/dg13/7g11/dg236/bbffffbbg34/bffffff",
  "bg59/dfdfffddffffdg42/5g23/dg23/dg113/bbffff9dg17/7g17/bg10/57g16/dg11/bfffffbg11/dfff",
  "f9f9g14/ddffffbg17/bffbg10/dg29/dffff999ffffffffdfdg95/bbffffffffdg221/bfbg10/dg10/bg2",
  "0/bg10/dffffdg22/bffbfffd9ffffffbffffdfffffbffffdbg40/9fffffdfffffdg29/9g126/b9fffffdf",
  "ffdfffffdg29/bf9ffff5g17/dg11/d9g11/dg227/dg45/bf7fffff7g17/7g23/dg124/bg33/bffffffbg4",
  "1/bg16/"]

/-- Packed bitset 51 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask51 : Nat := sunMask% [
  "99f9ffbbg16/bfbg21/bbf3g39/9b9g128/b9fdg14/bg24/bg53/bg120/bdfffdg47/dg24/b9ffffbg11/b",
  "g225/bg35/bg66/dfdfffdddfffdg42/dg47/dg220/9f9g20/bg17/bffbfffffffffddg29/dffff9f9ffff",
  "ffffdfdg94/bbbffffffffdbg220/bfbg10/dg10/bg20/bg15/dg22/bffbfffd9ffffffbffff9g10/dbg40",
  "/bg11/dg24/bffffdg12/bg137/bg22/bfbg34/bg240/dg45/bf7g47/dg124/bg17/bg22/bg41/bg12/bff",
  "f"]

/-- Packed bitset 52 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask52 : Nat := sunMask% [
  "99f9ffbbf7g14/bf3g15/bf33ffbff7g39/9b9g128/bbg16/bg78/bg120/75fffdg12/77g16/7g16/dg268",
  "/bb7g33/bg66/dfdffbf5ffffdg10/bf7g21/bg47/bfffffffdg220/9f9g20/bg17/bfbbfffffffffddg29",
  "/dffff9f9ffffffffdfdg87/9fb9g14/dbg222/bg10/dg31/bg15/dg25/bfffd9ffffffbffff9fffffbfff",
  "ff1g17/7g34/bg22/df9fffdbffffdfffffff9ffffffbfffffdg51/9g19/dfffffffffdg18/bdfffffdfff",
  "dg12/bg21/bfffffffdg29/dg12/dg227/dffffdg42/7g47/dfffbbg171/bg30/bg11/bffff"]

/-- Packed bitset 53 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask53 : Nat := sunMask% [
  "f9f9fffbf7g16/37g23/1fffffffffdf1g27/9b9g346/75fffdg12/77g33/dg269/b7g16/bg85/dffff5g1",
  "7/7g29/7ffffffdg40/dg113/bbffff15g35/3g10/57fffff9g22/9fffff9g11/dffff9f9g41/bg10/dg34",
  "/9f9g10/dg329/bbfffffffffdg31/bg15/dg18/dffffffbfffd9ffffffbffffdg11/3g77/bffffbg25/dg",
  "15/bg35/9f9g17/dfffffffffdfffffffbg11/dfffffdfffdg11/bbg24/9ffffdg29/dg12/dg227/dg47/7",
  "ffff77g28/bg12/dg141/bg23/dg11/dg29/9g16/"]

/-- Packed bitset 54 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask54 : Nat := sunMask% [
  "f9f9ffffb7fffffdg10/37g16/3ffffff5g29/dfffdfffff9b9g177/bfbg27/bg131/dfffffff5fffdg12/",
  "77g16/7g16/dg30/dg11/dg227/7g16/bg59/bg18/7g11/1g17/3g17/3g41/dg17/1g12/dfffffdfffffff",
  "ffbg29/9g25/dfffffffffdfffffffdfffbfffffbfbfffff1fffdfdg41/3fffdf9g17/dfffbfffffbg11/b",
  "f5fff9f9g40/bffffdfdfff9dg30/dfff9f9fffffffffb9dg10/bg42/dg34/b9g11/bfffbg222/bbffffff",
  "fffdg30/3g16/dg18/dffffddbfffd9ffffffbffffd7ffffbfffff1bg15/b3g36/bg22/9ffffbfbg10/1ff",
  "fffbbfffff9fffffdfffffffffbbg34/df9g17/dfff9fffffddffffffbg10/bdffffddfffdg11/bbg24/df",
  "fffdbg28/dffffbd9fffffdg225/9bdffff15fffffdg35/7g34/bg12/dfffb3g136/bg29/dfffffdg29/dg",
  "11/bffff"]

/-- Packed bitset 55 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask55 : Nat := sunMask% [
  "f9f9ffffb7g16/37g16/7g46/9b9g179/bg27/bg139/5fffdg12/77g16/7g16/dg30/dg11/dg227/7g16/b",
  "g59/bg18/7g11/3g17/3g17/7g59/7g114/bfffff1g47/bfffff9g41/5fff9f9g51/9dg34/9f9g10/ddg10",
  "/bg77/b9g238/bbfffffffffdg47/dg24/dbfffd9ffffffbffffdg11/1g77/9ffffbg12/5ffffffbfffff9",
  "g15/bg35/df9g17/dfffbfffffdfffffffbg11/dffffddfffdg11/bbg29/dbg28/dg12/dg227/dffffdg77",
  "/bg12/dffff7g219/"]

/-- Packed bitset 56 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask56 : Nat := sunMask% [
  "f9f9ffffb7g16/37g16/7ffffff7g39/9b9g177/bfbg167/5fffdg12/77g16/7g16/dg270/7g16/bg90/1g",
  "17/3g77/9g114/bg53/3fffff9g45/9f9g51/9dg34/9f9g10/dg90/dg11/bfffbg222/bg10/dg47/dg24/d",
  "ffffd9ffffffbffffdfffffbfffff1g77/dffffbg12/9ffffffbfffffdg15/bg35/df9g17/dfffffffffdg",
  "18/bdffffddfffdg11/bbg29/dbg28/dg238/dfdffffd5g41/7g51/bbg136/bg77/bffff"]

/-- Packed bitset 57 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask57 : Nat := sunMask% [
  "f9f9ffffb7g16/37g16/7g46/9b9g207/bg139/5fffdg12/77g33/dg30/dg239/7g16/bg59/bg18/7g11/b",
  "g17/bg90/dg15/bg29/dg25/dfffffffffdg19/bg59/9g41/5fff9f9g51/9dg30/dfff9f9g11/dg10/bg77",
  "/b9g11/bg226/bg10/dg47/dg24/dffffd9ffffffbg16/1g16/bg37/bg22/9ffffbfbg10/7g12/dg51/df9",
  "g17/dfffffffffdg19/dffffddfffdg11/bbg29/dg29/dfffffddg233/dffffd5g76/bg17/7g219/"]

/-- Packed bitset 58 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask58 : Nat := sunMask% [
  "f9f9fffff7fffffdg10/37g16/7g36/dfffffffff9b9g339/dfffffff5fffdg12/77g16/7g16/dg30/dg11",
  "/dg227/7g16/bg108/bg90/dfffffdfffffffffbg29/dg25/dg27/bfbfffffffffdfdg45/df9g17/dfffff",
  "ffffbg13/dfff9f9g45/dfffff9dg34/9f9g10/ddg328/bbfffffffffdg47/dg29/d9ffffffbffffdg11/7",
  "g16/bg65/bg18/bffffff9g51/df9g17/dfffffffffddg18/dffffddfffdg11/bg300/bdffffd5g314/"]

/-- Packed bitset 59 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask59 : Nat := sunMask% [
  "f9b9ffff37ffffffdfffffffff377g34/7g17/d5ff99b5ff999dg10/5fff9fddffff7dffffdfff9ff7g23/",
  "7fffffdffff3fffdf9fff5ff5ffffffff7ff5ffdff5g11/5ffff7fffbfbg53/bfffffbg21/bfffffbg125/",
  "ddffffff5dffdfffff7ff7fff77ffff7g11/7f7ffffffff75ffffdfffff57d7g14/dd77fffdffffff5dfff",
  "dg220/bffffff7g10/bfffff3ff7g17/7g20/7ff7g14/3ff7g15/7ffffffddfff3ffffffddfffffffff377",
  "fff7f7fffffffff7fffffffdg10/5ffff755g28/55fff7g112/bfbffff55dffdfddff9ff7g11/7ffffffff",
  "f7g11/dbfffffbg17/dfffbfffffbdfdfffffdffffffff999fffffdg42/dff99g34/999g10/ddg10/bfdff",
  "ffddg38/bbbfffffffffdffdg11/dffdfdg21/9bfdfffbffffdfffff9g35/bfffffdffffffffdg11/dffbf",
  "ffff9bfdfffffdg117/9bfffffffffdg13/7g16/7g11/dffffdg18/dffffddbfffd9ffffff7ffff5g11/5f",
  "dg14/37g34/7fffff7ffdg14/bdfdffbffdfffff5fff5g112/dddffffddfffdfdfffffffffbbg29/9bg10/",
  "ddg15/3dg23/dg53/7g29/dg17/dffffbbbfffffffffdfdffffff7ffff7g27/9b7g11/55g10/ddffdf57ff",
  "bb9dffff55fffffffff99ffff1ffffdfdfff1g35/913fffffffff777fffffffff7ddffffbg12/5fff77g11",
  "9/bg13/7fffbg19/7fffff5fffdffffff5g22/95dfffbddg13/"]

/-- Packed bitset 60 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask60 : Nat := sunMask% [
  "f9g14/dfffffffff3f7g62/99fdg14/9ffdg17/7g23/7g14/dfffffdffdffffffff7ff5ffdff5g11/5ffff",
  "ffffbg83/bfffffbg125/ddg10/dfffff7ff7fff7g19/7ffffffff75ffffdffffff7f7g14/ddf7fffdg256",
  "/3g41/7ff7g14/3ff7g47/7fffff7g33/7f7g29/7g116/bg17/9ff7g33/dg28/bfffffbdfdg14/99g49/df",
  "fbbg34/99g31/dg38/bbg13/dg11/dffdg240/9g10/dg42/dffffdg23/ddffffd9g40/7g35/7fffff7g149",
  "/dg23/bg59/3g24/dg53/7g52/bbg19/7g32/9bg13/5g11/dffdff7ffbbfdfffff5g245/7g29/7fffdg29/",
  "dfffffffdg13/"]

/-- Packed bitset 61 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask61 : Nat := sunMask% [
  "f9f9g22/37g35/7g27/9b9g11/5fffbfdg53/3g107/bg27/bg143/dg12/77g33/dg23/ddfffffdg11/dg22",
  "0/bg23/bg59/bg18/7g29/3g77/7g114/bg52/dbfffffbg28/dg16/9f9g51/9dg34/9f9g10/ddg89/dg238",
  "/bbfffffffffdg47/dg18/dffffddbfffd9g11/dg89/dffffbg12/5g114/dfffffffffdg11/bbg29/dbg27",
  "/bdg239/b9g51/9d3g28/bg12/dffff7g219/"]

/-- Packed bitset 62 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask62 : Nat := sunMask% [
  "f9f9fffff7g16/37g35/7g17/dfffffffff9b9g15/9fdfffff7g47/3fffffffffdg43/bg53/bg27/bg131/",
  "dfffffff5fffdg12/77g16/7g16/dfffffd7g18/7ffffdg239/7g16/bg59/bg48/bg190/bfffffff7fffdf",
  "dfffbg61/dfffbfffffbg17/9f9g51/9dg34/9f9g11/dg17/dg71/dg112/bg125/bbfffffffffdg30/7g16",
  "/dg23/ddbfffd9g23/7g16/bg65/bg127/dfffffdg15/bg168/dg131/bbffff5g59/77g16/bg192/dg29/d",
  "g14/"]

/-- Packed bitset 63 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask63 : Nat := sunMask% [
  "g26/3g64/d9g76/dfffff5g269/dg12/7fffff7g22/7fffffdg30/dg256/3g41/7g17/3g257/bg65/bg113",
  "/dg71/bbg28/dg114/bg136/dg42/dffffdg23/ddffffd9g40/3g35/7fffff7g17/bg155/bg203/dg41/9b",
  "g28/dfffffbbg339/"]

/-- Packed bitset 64 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask64 : Nat := sunMask% [
  "f10f41f31f13fd1f00ffff00ff2f26fffffff1ff01g13/10f41f54f64fdcfccff5f55fffffffbafaaf10f0",
  "0ff0f10fb9f88f13f11ff3f31f53f00f1ff00ffffffff7f48fffff1f9ff88ff7f0ff1ff40f53f28f57f44f",
  "f7f15f13f00f13f10f13f84ffff11fbbf44f30f0ff31f3ff75f5ffbff8ff32fafffcf4ff7ff4fffff0fff4",
  "f0ff38f4ff71f3ff75f4fff1f1ffbaffff30f0ff30f2fff0f1ff31f0g110/34f08f1df51f5ff01f3ff00f7",
  "6f66ff4f40f1fff1f1ff48ffcf89f14f60fdcf20ff4f4fff5f15fffffff14f00f14f08ff4ff0ff5f00f11f",
  "00ffff1ff51f60f5ff00fbbfaeff5f40ffff11f1ff28ff5f20fffffff51f20f55f44ff7f77f51f80ffffff",
  "f11f0ffffffff7fff4g109/98f8ff99f9ff50f0ffffffff32fffff4f4ff1ff0ff1ff0ffffffff10f4ff50f",
  "2ff54f4fffff3ff98f8ff10f0ff32f2fff8fdff31f0fff1f93ff1fb1ff1fd1ffff91ff3fbfffffd3ffff9f",
  "ffff99ff7f91ffbfffff1ff1ff7fffff1f95ff1f91g10/95ff1fb3ff1f91g109/16f1ff55f5df54f08f1ff",
  "0g11/e8f1ff09f1fff8ff4f4cffcfc8ff6faaf54f4cff5ffdf16f8ff15f0cf14f08ff6f3efffffff11ff3f",
  "11f93g13/37f27ff5f43fffffff3ff2bff5f83f33f67f51f27f77f6fff1f17fffffff31f03f99ffbff9f13",
  "f31ff3f10ff0ff1f11f51f11f9ff88f76ff6ff6f62f9fff1f5ff4ffffffff10f40fd8fa8f54f4cff1f15f5",
  "4f44f10f00ff0f00ffff30f31f08ff9f99g10/81fffff8ff2f26ff4f40ffff65g14/0f40ff8fa8ff4f44ff",
  "1f15ff2f00ff0f22ff0f88ff0f10ff3f20f50f00f11f15f52f00f1ff32ffffffff4f40f1ff09f1ff08ff4f",
  "64f18f40f50f22f56f44ff1f15f10f80f10f00f10f00ff0ff0ff5f45f90f20fffffffd2f60f9ff20fb2f26",
  "ff4f68f9ff25fbff28ff4f64f91f61fd0f25ffffffff1f3ff9ff20f90f68ff0f20ff2f3ffb1f20fdcf88f1",
  "5f91f5cff0fffffff37ff7ffcff8f1ffc1ffffffff5f91f14fc4f54fe4f54fcfff5f95f14f80f14f80f54f",
  "c4ffff94ff5f80ffffffff1f91f72ff2f9ff88fbafaeff4ff0f1ff05g11/0f16f40f7ff20f54f64fffffff",
  "f0f00fb2f23f54f44ff2f33f31f10f1af20f1bf31g10/28f3ff36ffef46f1ff01fffff8ffffcaf5af40f5b",
  "f31fdef44ffbff5f3efa6f1ef00f7bf10ffaf32fffffff54f66f55f77f76f6ff5ffe4f7ef67ff4f64f5ff6",
  "5fdffeeffcf64f54f6cf76f67f54f6cff5f7ff54f6cf56ff4fd4f6fff4f74f7ffeff38f00f19ff1f58f00f",
  "1ff00f3ffa6ffcf60fffffff1ff08ffff11f19f40f58f24f5cf44ffdf15f98f88f18f00f38f00ff8f14f39",
  "f00f14f00f15f11fd4f40f1fff9f36f26ffff4g17/00f14f40f54f28f5cf44ff5f15f15f11ff6f00f14f00",
  "ff5f19f75f00f10f0ff55f5ff50f4ffffffff76fffffff6ff1ff1ff1ff0fff4f0ff54f4fff8faffd4f4fff",
  "1f1ff32f3ff14f9ff90f0ffffffff33f2ff10f40f1ff11f72f22f5ff4ff32f66ff4f40ffff11f1fffaff4f",
  "00f14f42fffffff77f44ff1f15f50f02f10f00f31f15fffffff31f00"]

/-- Packed bitset 65 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask65 : Nat := sunMask% [
  "f10f41f31f13f51f00ffff00ff2f26fffffff1ff01g13/10f41f54f64fdcfccff5f55fffffffbafaaf10f0",
  "0ff0f10fb9f88f13f11ff3f31f53f00f1ff00ffffffff7f48fffff1f9ff88ff7f0ff1ff40f53f28f57f44f",
  "f7f15f13f00f13f10f13f84ffff11f33f44f30f0ff31f3ff75f5ffbff8ff32f2fff4f4ff7ff4fffff0fff4",
  "f0ff30f4ff71f3ff75f4fff1f1ffbaffff30f0ff30f2fff0f1ff31f0g110/34f08f15f51f5ff01f3ff00f7",
  "6f66ff4f40f1fff1f1ff48ffcf89f14f60f54f20ff4f4fff5f15fffffff14f00f14f08ff4ff0ff5f00f11f",
  "00ffff1ff51f60f5ff00fbbfaeff5f40ffff11f1ff28ff5f20fffffff51f20f55f44ff7f77f51f80ffffff",
  "f11f0ffffffff7fff4g109/98f8ff99f9ff50f0ffffffff32fffff4f4ff1ff0ff1ff0ffffffff10f4ff50f",
  "2ff54f4fffff3ff98f8ff10f0ff32f2fff8fdff31f0fff1f93ff1fb1ff1fd1ffff91ff3fbfffffd3ffff9f",
  "ffff99ff7f91ffbfffff1ff1ff7fffff1f95ff1f91g10/95ff1fb3ff1f91g109/16f1ff55f5df54f08f1ff",
  "0g11/68f1ff09f1fff8ff4f4cffcfc8ff6faaf54f4cff5ffdf16f8ff15f0cf14f08ff6f3efffffff11ff3f",
  "11f13g13/37f27ff5f43fffffff3ff2bff5f03f33f67f51f27f77f6fff1f17fffffff31f03f99ffbff1f13",
  "f31ff3f10ff0ff1f11f51f11f9ff88f76ff6ff6f62f1fff1f5ff4ffffffff10f40fd8fa8f54f4cff1f15f5",
  "4f44f10f00ff0f00ffff30f31f08ff9f99g10/01fffff8ff2f26ff4f40ffff65g14/0f40ff8fa8ff4f44ff",
  "1f15ff2f00ff0f22ff0f88ff0f10ff3f20f50f00f11f15f52f00f1ff32ffffffff4f40f1ff09f1ff08ff4f",
  "64f10f40f50f22f56f44ff1f15f10f80f10f00f10f00ff0ff0f75f45f90f20fffffffd2f60f9ff20fb2f26",
  "ff4f68f9ff25fbff28ff4f64f91f61fd0f25ffffffff1f3ff9ff20f90f68ff0f20ff2f3ffb1f20fdcf88f1",
  "5f91f54ff0fffffff37ff7ffcff8f1ffc1ffffffff5f91f14fc4f54fe4f54fcfff5f95f14f80f14f80f54f",
  "c4ffff94ff5f80ffffffff1f11f72ff2f9ff88fbafaeff4ff0f1ff05g11/0f16f40f7ff20f54f64fffffff",
  "f0f00f32f23f54f44ff2f33f31f10f1af20f1bf31g10/28f3ff36ffef46f1ff01fffff8ffffcaf5af40f5b",
  "f31f5ef44ffbff5f3efa6f1ef00f7bf10ffaf32fffffff54f66f55f77f76f6ff5ff64f76f67ff4f64f5ff6",
  "5fdffeeff4f64f54f6cf76f67f54f6cff5f7ff54f6cf56ff4f54f6fff4f74f7ffeff38f00f19ff1f58f00f",
  "1ff00f3ff26ffcf60fffffff1ff08ffff11f19f40f58f24f5cf44ffdf15f98f88f18f00f38f00ff8f14f39",
  "f00f14f00f15f11f54f40f1fff9f36f26ffff4g17/00f14f40f54f28f54f44ff5f15f15f11ff6f00f14f00",
  "ff5f19f75f00f10f0ff55f5ff50f4ffffffff76fffffff6ff1ff1ff1ff0fff4f0ff54f4fff8faff54f4fff",
  "1f1ff32f3ff14f9ff10f0ffffffff33f2ff10f40f1ff11f72f22f5ff4ff32f66ff4f40ffff11f1fffaff4f",
  "00f14f42fffffff77f44ff1f15f50f02f10f00f31f15fffffff31f00"]

/-- Packed bitset 66 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask66 : Nat := sunMask% [
  "fdffeffffffffdffafffffafffffbg26/dffeff5fffffdg20/eff7ffeg11/eg14/d3f7ff5ff7g11/7fffff",
  "fffdffbfff7f7ffffffffdbg13/3ff5fffffdbffff5ffbfffff7fffffffffef6ffffffff77f7ffbffbff32",
  "fbfffff7g11/afffffffff8feff79ffff7ff7fff9f7ffbffffff0f6ff3ff2fff2g121/effffffffdffag11",
  "/effffffff9fffff9ffeffffffffdffeffdg14/bffffffffbffeg17/eff7g11/7ffeff5ff6fffffefffff7",
  "fffff3ff1ff2fffdg16/dffffffff7ff5ffaffffffff5ff6g123/efeg20/3afffffff6ffbffffffff6ffff",
  "fffffcfeffdaffff7ff7fffff7ff9ffeffffffff3ff6fffaffff3bfeg15/bg11/3fbg11/bfffffffff7fff",
  "ffbfffffdg11/9fbg17/bfffbfbg116/7g20/3g14/1ff3ff1ffffff4f7fffefffffeg11/dg10/95ffff9ff",
  "ffffefbffffffff5g26/efffffeg17/efffffeff7fffff7ff7fffff7g14/9g11/bffffffeg10/57f3ffbff",
  "aff76g10/dffffffff7fffffffffbfffff8ffff5ff7fffff3ff5ff6ffb2f6g14/75f6g17/efffffffff7f7",
  "g11/7g15/cfefffdg11/df7fffffffff4f6g17/eff5ffeffffffffdafaff5ff3g11/6ffffffff7ff3fff4f",
  "6fffafeff7affffdff7ffffffff7ffeffd8feff5ff6fff2fffffdf6g14/d6g10/b7g10/bfffffbg11/ddff",
  "ffdg17/9fffff95g17/5g329/ef6fffffffff6f6ff5fffff7ef6fffff6ff5g17/deffff7fffff5ff7fffff",
  "7ff5g14/efff6ffff7ffffffefeg14/dffeffbffefffffeg21/bffffdfffffdg11/dffeff9afeffbg11/bf",
  "feg122/5ff6g17/6ff9ff3ff3ffafff5feffddfefffbfffffff7fff9f3ff7fffff95ffffbffaffffffff33",
  "f6fffff6fffffffffbf2fffffefff3fffffff6g15/5fffffdg13/7fff9f3fffffffff7f6fffff3ffffffff",
  "f1f6f"]

/-- Packed bitset 67 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask67 : Nat := sunMask% [
  "ffffeg17/eg99/7g61/7g23/7g26/bfffffbg65/bffffff7g121/eg23/eg17/eg59/eg44/bg174/efeg20/",
  "bg20/6fffffffffefffffeg13/7ffbffeg20/bffeg257/7g21/eg28/bg44/eg62/bg11/bg23/bg56/7g59/",
  "7g27/eg19/7g29/efffffeg45/efffffefffffeg19/eg11/efff7g23/6g10/bg53/bg380/6g47/7g17/eg1",
  "5/efeg17/effbffeg53/eg20/bffeg152/bffeg29/7g14/bffefffffffff7f6fffff6g17/eg53/7g17/7ff",
  "fffffff7f6f"]

/-- Packed bitset 68 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask68 : Nat := sunMask% [
  "g22/eg65/efffffeg11/eg15/3f7g33/7f7g23/7fffffffffbg13/7fffffffffeg16/bfffffb2g19/effff",
  "fffff8g22/bffffff0ffffbffffff3g133/eg11/eg17/eg41/eg17/eg41/7ffbff7g29/7g17/7g123/efeg",
  "20/bg20/6fffffffffeg19/7g14/bff6g11/eg15/bg35/7g205/7ffbffffff6g34/b5ffffbg107/bg18/eg",
  "11/7f7ffbffefff6g29/bg19/7g57/7g29/eg19/7fffffffff6g25/eg45/6f6fffag25/efffffefffff6ff",
  "f7fffffff6g26/b7g29/dg22/bfffffbg18/dg329/ef6fffffffff6f6fffffffffef6g27/eg19/7g17/eff",
  "f7g11/efeg17/effbffeg53/effbffeg17/eg125/6g23/7ffbffefff5fefffdg19/7ffffffffb5ffffbffe",
  "fffffffff7f6fffff6fffffffffbf6fffffefff3g23/dg25/7g27/7f6f"]

/-- Packed bitset 69 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask69 : Nat := sunMask% [
  "fdg14/bfffffbfffffbg26/dg35/7g30/bffff7ff7g11/7ffffffffdffbg14/dg23/dbfffffffbfffff7g1",
  "1/7ffffffff77f7ffffffff3ffbfffff7g26/7fffff7ff7ffffffffbffffff3f7ff3ff3g158/dfffffdg11",
  "/dg53/7g11/7ffffffff7g11/7ffffffffbff3g20/dg11/5ffbffffffff5ff7g146/3ffffffff7ffbfffff",
  "fff7g14/dfffff7ff7g20/3ff7g41/bg11/bfffffffff7g166/7g35/3ff3g44/bfffffbffffffffbffffff",
  "ff5g68/7g20/9g29/77f7ffffffff7g20/7g23/7ffffffff7ff7g23/7g41/7g45/7f7g33/bg35/7fffffbg",
  "29/bg77/dg29/dg361/7ff7fffff7ffffffff7ff5g17/dg11/5ff7ffffffffdg53/bg35/dg17/dfffff9ff",
  "fffbg137/7g23/dfffff3ffffff5ffffddg22/7fffffddffffbg20/7fffffffffbf3g33/dfffffdg29/7f7",
  "fffff3g11/7f"]

/-- Packed bitset 70 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask70 : Nat := sunMask% [
  "fdg20/bfffffbg26/dfffff5g29/7g50/7ffffffffdffbg14/dg29/dffbfffff7g32/3g35/7fffff7ff7g2",
  "0/3ff3g137/bg20/9fffffdg11/dg92/bffbffbg35/bg158/3ffffffff7ffbffffffff7fffffffffdffffd",
  "fffff7ff7ffffffffdg11/3ff7g41/bg11/bg176/7g35/3ff3g50/bffffffffbffffffff7g68/7g62/7g11",
  "/dg24/dfffffff7g65/7g11/7g21/dg11/dg83/dg113/dg400/7g11/dg17/dg11/5ff7ffffffffdg53/bg3",
  "5/dfffffdg185/dfffff3ffffffdffffddg17/dffff7g11/bg20/7g11/7g33/dg23/dg19/3g11/7f"]

/-- Packed bitset 71 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask71 : Nat := sunMask% [
  "fdffffff1f9ffdff9fffffbfff3fbg26/d5ffffdg24/bfbfffffdfffffffffdfdffd7f5fff3f3fffbf9ff9",
  "ff3g11/5ffffffff9ff9fffff1ff9fffffdg20/5ffd3f1g11/1fffff5fffffdfffdfffffdfdffffffffbbf",
  "bfffdfdg11/9fffffffff9g13/dg14/b9f9ffb9g11/dfdg113/5ffdff5ffdffffffff7fff7f7fff5fdffff",
  "ffffdff5ffffffffd5ffffdffffffffdg14/d5f5g15/dfdffdff5ffffffffd9ffffdff7fffffffffdf5fff",
  "fffffbff3fffffbg14/dffdg11/dffffffff99f9g128/bffffff7f7ffffffffb7fffff7f7g11/7g38/b7f7",
  "ffbg18/7fffff1fbfff9fdfffffffff3fbfffffdg17/9fffbg41/9fbfff5fdg110/d7f7g14/9ff3g20/9g1",
  "2/dg10/dg17/95fbff9dfbfff7f3ffffffffd7ffff99f9g14/bffffff5f5ffffffffbffbfffffdffb3ffff",
  "dg29/99fffffdf3fffdg11/9fdffddf9ffdffbg32/bbg10/dffdg11/dfffffffff9f9fffffffffdfdfffff",
  "dg21/7g29/7g25/5fff7fffffdfdfff5f5g117/7g10/dg11/b7g16/bg12/5ffffdg23/9dfffffdfffff7ff",
  "fffdg10/bff9g14/bg29/bg14/dg11/dfffff9fffffdfffffdfffffdg110/dfffff9g17/bg30/bffffdg23",
  "/bg12/bg10/d7ffffddfffff7ffffdg12/5g10/dg12/5g10/dg17/d7g11/5g13/dffdbfffffbfdffdfffff",
  "bg20/dffffffffdfffffdffffffffdg11/dff9ffdffbbfdfffbfdfffffdg224/9ff3fffbf3ffffffffb3f7",
  "fffff5ffffffff9ffffffff9ffd5g13/dg14/93f1ffb9f9fffffffff7f5f"]

/-- Packed bitset 72 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask72 : Nat := sunMask% [
  "fdg11/dg41/dfffffdg62/dfffff7g11/5g17/5g47/5g11/dg11/dffffffffbffffffdfdg11/dfffffffff",
  "9g13/dg15/9ffffbg137/dg29/dffdffffffffdfffffdg50/7g14/dff7fffffffffdfdffffffffbff7g20/",
  "dffdg11/dffffffff9g138/7f7ffffffffbffffff7f7g11/7g44/bg30/bfdg17/dg17/dfffbg41/bffffff",
  "fdg128/9ff7g20/9g41/95ffffbffffffff7g41/dg17/dg38/9g29/dffdffdg36/bg10/dg14/dg21/dg85/",
  "5fff7g11/7f5g128/dg11/bg17/bg12/dffffdg23/bg18/dg220/dg23/bg35/dg36/bg23/7ffffdg12/7g3",
  "4/dg30/7g13/dg14/dfffffbg20/dg14/dffffffffdg11/dff9g14/dfffffdg231/bf7g17/5g17/dg17/dg",
  "33/7f5f"]

/-- Packed bitset 73 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask73 : Nat := sunMask% [
  "fdg11/dg47/dg50/dfffff7fffffdfffff7g11/5g11/dfffffdg29/7fffff7g11/5g23/dg17/dg11/dg38/",
  "bffdffbg14/dg116/dffdffdg20/dffffffffdffdg14/dg44/dffdffdffffffffdfffffdff7fffffffffdf",
  "dffffffffbff7g35/dffffffff99fdg128/bg17/bg20/7g39/7f7ffbg254/7g33/dg29/5fffffdfffff7f7",
  "g32/bg17/bg11/bg35/9ffffffff7g20/dffdffdg35/bbg25/dfffffffff9fdg242/dg11/bg17/bg12/dff",
  "ffdg23/bffffffdg11/dg10/bffdg14/bg29/bg26/dg11/dfffffdfffffdg110/dfffffdg17/bg30/bg28/",
  "bg12/bg10/dfffffdg11/dg12/5g10/dg12/7g29/7g11/5g13/dg14/dfffffbg35/dg20/dffbffdg11/dff",
  "fffdg224/dg17/bffffffff5g17/dg55/"]

/-- Packed bitset 74 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask74 : Nat := sunMask% [
  "fdg11/dg47/dg42/dg22/9ff7g11/7ffffffffbg17/dg20/7ffdff7g11/7g92/bfffffbg137/dffffffff7",
  "fffff7fff7g10/dff7ffffffffd5ffffdg24/7f7g15/dffffdg11/ddg19/7ffffffffbff7g20/dg23/9g14",
  "9/bg20/7g44/bg72/bg47/7g133/7g33/dg29/5fffffdg58/bg12/bg34/99g11/dg22/dg36/bg10/dg269/",
  "dg42/dffffdg23/ddfffffdg11/dg28/bg191/dg23/bg35/dg23/bg23/dg17/dg12/7g10/dg12/7g10/dg5",
  "9/dg35/dg29/dg266/7fffff7g21/dg29/bf7fff9g15/"]

/-- Packed bitset 75 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask75 : Nat := sunMask% [
  "fdg11/dg41/dfffffdg65/dff7g11/7ffffffffdffbg14/dg23/dg14/7fffff7g29/bg17/bg39/bffffbg1",
  "37/dg29/dg11/dfffffdg59/ddfffffff7g11/7ffffffffbff3g20/dg23/9ffbg146/bg20/7g38/bfffffb",
  "g30/bg13/bg27/bg160/dg83/95ffffbffffffffbffffffffdg89/9ffffffff7g20/ddfbg39/bg10/dg269",
  "/dg42/5ffffdg23/ddg46/bg312/7ffffdg12/7g23/7g10/dg30/7g23/bffffdfffffbg35/dg23/9fffffb",
  "g266/7g21/5g29/7f7g17/7f"]

/-- Packed bitset 76 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask76 : Nat := sunMask% [
  "ff9g10/dg12/3f7g32/5g30/9g34/dff7g20/bffbg14/dfffff5ff7g14/53g13/3fffff7ffbbfbg21/bfbg",
  "27/bg28/bbffffbbfbg123/dg10/5ffffffff7ff77f7fff7g10/7ff7fffdffff55ffffdffffffff7g14/5f",
  "ffffddg16/ddg10/5g18/7f7ffffffff7ff7fff7f7g14/5g24/dg124/9ffbg20/3g17/3ff3ffffffffdfff",
  "ff5fffff5ff7g14/37ffffbffbg11/7fffbfbg17/bfffffbg17/bfff7fffffbg160/9ffbg14/bg36/dg10/",
  "7ff7g14/b5ffffbdfbfffffbffffffffddg23/7f7g14/7ff7fff5ffff77g10/7ff7g20/ddfffffff7g20/d",
  "ffbffbffbg33/bg28/9bfffffdfffffffbfffffffffbfbg21/7fffff7f7g21/7g25/7g23/7g111/9g10/dg",
  "18/7g17/7fffff5ffffdg23/d9fffff9g28/7g11/3g35/7g17/7fffff3g131/dg23/bg35/dg23/9g23/ddg",
  "10/7ff7ffdfffff7ffffff7f7g15/df7ff77ffff7fffff5ff7g14/7g23/bbg10/dff7ffdff7ffbg17/bff7",
  "ffffffffdbffffdffffffff7g14/dfffffbbfffffff7fffff7g239/7fff3f7fff7f7g15/5f7fff5g25/7ff",
  "f1fffff9fbg13/"]

/-- Packed bitset 77 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask77 : Nat := sunMask% [
  "g13/dg113/dff7g20/bffbg14/dg23/5g14/7fffff7g29/bg57/bffffbffbg134/5g18/7g10/7g11/55fff",
  "fdg23/7g35/5g20/7g11/7g20/dg173/3g17/7ff7ffffffffdfffffdfffffdg17/bfffffbg44/bg27/bg24",
  "4/bdffffbffbfffffbg98/dffffffff7g20/dffbffbffbg33/bg280/dg42/5ffffdg23/ddg34/7g11/3g53",
  "/7fffff3g155/bg35/dg23/9g35/7fffffdfffff7ffffff7g22/77g10/dg17/7g41/dfffffbg30/bffffdg",
  "23/dfffffbg264/7f7g17/7fff5g29/1fffffffbg13/"]

/-- Packed bitset 78 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask78 : Nat := sunMask% [
  "g13/dg12/3f7g32/dg30/9g34/dff7g38/dfffffdg17/5g14/7g92/bfffffbg137/dffffffff7fff7f7fff",
  "7g13/7ffffffff55ffffdg23/dffffffdg28/dg20/7g11/7g20/dg173/3g20/7g14/7g23/37ffffbg14/7g",
  "218/dg17/bg36/dg28/b5ffffbdg16/ddg88/ddg71/bg269/dg10/dg42/dffffdg23/d9fffff9g40/3g35/",
  "7g17/7fffff3g131/dg23/bg35/dg23/bg24/dg22/7g29/77ffff7g23/7g41/dfffffbg29/dbg28/dfffff",
  "bbg253/7fffbfffff7f7g17/7fff5g29/9fffffbg15/"]

/-- Packed bitset 79 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask79 : Nat := sunMask% [
  "g26/3g65/bg76/dfffff5g17/5g251/dg12/7fffff7g22/5dffffdg23/dffffffdg28/dg18/7g34/5g173/",
  "3g35/7fffff7g17/37g256/bg36/dg28/bg89/7g23/dg35/bg36/bg28/9bg250/dg18/7g23/dffffdg23/d",
  "9fffff9g40/3g35/7g23/3g155/bg35/dg71/7g35/7fffff7g17/7g35/dg11/bg29/dbffffdg23/dffffff",
  "bg263/7g23/dg29/dg21/"]

/-- Packed bitset 80 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask80 : Nat := sunMask% [
  "g26/3g124/bffbg14/dg23/53g13/7g236/5g11/77fffff7g10/7g11/5dffffdg23/5fffffdg29/5g20/7f",
  "fffffff7ff7g20/5g173/3g17/7ff7ffffffffdfffffdfffff5ff7g14/37g43/bfffffbg21/7g232/7ff7g",
  "14/bg14/bg50/7ff7g20/7ff7g20/dffffffff7g147/7f7g47/7g146/dg18/7g28/dg23/d9g34/7g11/3g5",
  "9/3g155/bg35/dg23/bg47/7ffffff7f7g15/dffff7g11/7ff7g14/7g35/dg11/bg29/dbffffdg23/dg264",
  "/bfffff7f7g15/5fffffdg25/7fff1fffffffbg13/"]

/-- Packed bitset 81 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask81 : Nat := sunMask% [
  "g13/dffbfffffb7ffffbg26/55ff9g31/7ffbg35/77g10/7ffffffff9ffbg14/5g14/bffffffffdfffff9f",
  "fbfffff77g19/77f7g44/7fffff7ff7ffffffffbffffff7ffffbff3g134/5ffb7fffff7f7g11/7fff3f5ff",
  "ffffdffff55ffffdfff3g10/bffffffff7fffff5ffffff7ff3g19/5ff75g16/77fffffff7ff7ffffffdg13",
  "/dg11/5fff7fffffff5ff7g146/3ffffffff7ff3ff7fffff7ffffffffdfffffdfffff5ff7ffffffffdg11/",
  "3ff7g35/b7ffffbffffff7ffffbfffffffff7ff9g11/9g11/dfffff7g169/3ff3g18/bfffffff7ff7fffff",
  "fff3fffffbfffffbffffffffbg42/7g23/7fffff7f7ff7g20/dffffffff77g19/55ffdfffffff7ffffffff",
  "77fdfffff5ff7fffffffff7ff7fffffdffff7fffdffdf7ff77f77g13/77ffff7g18/5g10/3fffff77ffff7",
  "7g23/bfffff5ffffbdffffffff7g35/7g35/5fffffdg64/dfff7g19/dfff7g13/d5ff3fdg17/dfff3fddg3",
  "4/7fff7fffffff3g11/7fff7g23/7g17/7f3fffff7fffffffff7g43/dffbdg17/dfffff9fffffdg19/dfff",
  "fffffbbg31/bg11/9fff9g11/bfffffffdfffffdfffdfffffffbfffff9g15/bg19/7ff7ffffff7f7ffffff",
  "ff77f5fff5g13/5fffdfffffff5ff7dfffffff5fffff7ffffffff7g27/dg10/bg17/dg12/dffffdg12/dff",
  "ff9fffff9dffffbg137/d7g10/7g11/5fffff3ffffff7ffff55g22/7fffffddffff9g30/7f3g17/7g15/5f",
  "ffff5g17/dfbfffff3fff5fffffff3g11/7f"]

/-- Packed bitset 82 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask82 : Nat := sunMask% [
  "g28/bg26/dg35/7g38/7g11/7ffffffffdffbg14/dg29/dffbfffff7g68/7fffff7ff7ffffffffbg11/bff",
  "3g470/bffffffff7ffbffffffff7g14/dfffff7ff7ffffffffdg11/3ff7g41/bg11/bg212/3ff3g50/bfff",
  "fffffbg74/7ff7g62/7g11/dg32/7ffffffff7ff7g23/7g29/7g11/7g81/7g35/dg190/bg119/dffbg59/b",
  "g131/7ffffffff7ffffffff7ff5g17/dg11/5ff7ffffffff5g14/7g38/bg17/dg17/dg29/bg161/5fffff3",
  "g11/ddg22/7g11/9g66/dg23/dg19/3g11/7f"]

/-- Packed bitset 83 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask83 : Nat := sunMask% [
  "g55/5g35/7g38/7g11/7ffffffffdffbg14/dg23/dg14/7g21/7f7g44/7fffff7ff7ffffffffbffffff7ff",
  "ffbff3g263/7ffffffff7ff7g20/dg11/7g11/5ff7g146/3g11/3ff7fffff7ffffffffdfffffdfffff7ff7",
  "g20/3ff7g41/bg11/bfffffffff7g202/3ff3g38/3fffffbfffffbffffffffbg74/7ff7g20/dg59/dg104/",
  "7g45/7g35/7g35/5g113/5g29/dg46/bg59/bg254/7ffffffff7ffffffff7ff5g17/7g11/5ff7g62/bg35/",
  "dg23/9fffffbg282/5fffff5g29/5fffffff3g11/7f"]

/-- Packed bitset 84 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask84 : Nat := sunMask% [
  "g56/7g94/bffbg14/7g38/7g68/7fffff7ff7g15/7ffffbff3g177/5g85/7ffffffff7ff7g20/dg23/5ff7",
  "g146/3g20/7ffffffffdg11/5ff7g20/3ff7g35/bfffffbg254/7ff7g14/bfffffbffffffffbg74/7ff7g2",
  "0/dffffffff7g149/7g51/7g262/3g59/3fffff7g107/dffffffffbg140/7ffffffff7g20/7g11/5ff7g14",
  "/7ffffffff7g38/bg65/bg282/dfffff5g25/7fff7g21/"]

/-- Packed bitset 85 in the quad geo2r02pos y certificate. -/
noncomputable def certificateQuadGeo2R02PosYMask85 : Nat := sunMask% [
  "g56/7g85/7ffffffffbffbg14/7g38/77g67/7ffffffff7ffffffffbg11/bff3g138/7g23/3g14/5ffffff",
  "ff3g32/7ff3g23/7g17/7g17/dg13/dg11/dfff7fffffffdg149/bg11/bff7fffff7ffffffffdg14/7ffff",
  "ffffdg11/3ff7g41/bg11/bg12/9g11/bg187/3ff3g29/7ffffffff3g11/bffffffffbg42/7g23/7fffff7",
  "ffff7g62/7g17/7g15/7g10/7ffffffff7ff77g16/77g23/5g10/7fffff7fffff7g30/5g86/dg74/7g23/7",
  "g41/bg49/bg119/dffbdg29/dg28/bbg137/7f7ffffffff77f5fff5g13/5fffdfffffffdff7dfffffffdg1",
  "4/7g38/bg30/dg22/bg11/bg161/dfffffbg11/ddg34/9g66/dfffff5g25/7g25/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R02PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R02PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R02PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R02PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R02PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R02PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R02PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R02PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R02PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R02PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R02PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R02PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R02PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R02PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R02PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R02PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R02PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R02PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R02PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R02PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R02PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R02PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R02PosYMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R02PosYMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R02PosYMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R02PosYMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R02PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R02PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R02PosYMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R02PosYMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R02PosYMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R02PosYMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R02PosYMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R02PosYMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R02PosYMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R02PosYMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R02PosYMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R02PosYMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R02PosYMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R02PosYMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R02PosYMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R02PosYMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R02PosYMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R02PosYMask43
private noncomputable def m44 : Nat := certificateQuadGeo2R02PosYMask44
private noncomputable def m45 : Nat := certificateQuadGeo2R02PosYMask45
private noncomputable def m46 : Nat := certificateQuadGeo2R02PosYMask46
private noncomputable def m47 : Nat := certificateQuadGeo2R02PosYMask47
private noncomputable def m48 : Nat := certificateQuadGeo2R02PosYMask48
private noncomputable def m49 : Nat := certificateQuadGeo2R02PosYMask49
private noncomputable def m50 : Nat := certificateQuadGeo2R02PosYMask50
private noncomputable def m51 : Nat := certificateQuadGeo2R02PosYMask51
private noncomputable def m52 : Nat := certificateQuadGeo2R02PosYMask52
private noncomputable def m53 : Nat := certificateQuadGeo2R02PosYMask53
private noncomputable def m54 : Nat := certificateQuadGeo2R02PosYMask54
private noncomputable def m55 : Nat := certificateQuadGeo2R02PosYMask55
private noncomputable def m56 : Nat := certificateQuadGeo2R02PosYMask56
private noncomputable def m57 : Nat := certificateQuadGeo2R02PosYMask57
private noncomputable def m58 : Nat := certificateQuadGeo2R02PosYMask58
private noncomputable def m59 : Nat := certificateQuadGeo2R02PosYMask59
private noncomputable def m60 : Nat := certificateQuadGeo2R02PosYMask60
private noncomputable def m61 : Nat := certificateQuadGeo2R02PosYMask61
private noncomputable def m62 : Nat := certificateQuadGeo2R02PosYMask62
private noncomputable def m63 : Nat := certificateQuadGeo2R02PosYMask63
private noncomputable def m64 : Nat := certificateQuadGeo2R02PosYMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo2R02PosYMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R02PosYMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R02PosYMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R02PosYMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R02PosYMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R02PosYMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R02PosYMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R02PosYMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R02PosYMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R02PosYMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R02PosYMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R02PosYMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R02PosYMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R02PosYMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R02PosYMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R02PosYMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R02PosYMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R02PosYMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R02PosYMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R02PosYMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R02PosYMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 72352, 29131, 31261, 39829, 65827, 31221, 282, 42006, 76873, 79684, 50415, 80676, 17308,
    6936, 28173, 59375, 124856, 220, 43434, 59228, 78725, 146652, 78320, 150480, 34221, 7688,
    108793, 97852, 70949, 72873, 696, 7357, 7268, 17391, 120562, 33707, 34134, 182995, 59615,
    72697, 59480, 31454, 68349, 50707, 42185, 214732, 7387, 237578, 40440, 184580, 84385, 60276,
    137820, 17749, 51323, 149236, 175030, 33723, 41122, 107673, 26371, 118268, 51387, 120655,
    189734, 162271, 28570, 86059, 38588, 86194, 96409, 43575, 84512, 26391, 41219, 96003, 167261,
    979, 1364, 96229, 81448, 184227, 34490, 207017, 134066, 170052, 72441, 22944, 1276, 128628,
    18414, 65876, 86241, 66060, 193557, 167757, 59731, 64074, 193590, 66269, 96054, 141201, 17983,
    24538, 19573, 112368, 81489, 1386, 89750, 1872, 218596, 34702, 207102, 87702, 136775, 237591,
    179432, 173715, 99353, 24581, 51558, 169057, 81614, 137473, 42644, 120358, 121771, 193600,
    129491, 86389, 164400, 180113, 51686, 198074, 141879, 212129, 172854, 71429, 73155, 68363,
    42457, 2094, 157290, 121210, 198857, 43654, 121882, 122300, 43537, 174625, 200911, 51753,
    45893, 51777, 65446, 96155, 73350, 170459, 45978, 102501, 51836, 46054, 76960, 87717, 169512,
    11325, 26816, 66562, 105982, 44002, 156801, 164894, 30221, 214761, 170557, 53251, 18775,
    164641, 74084, 182346, 228150, 10588, 26940, 53339, 145710, 99530, 85769, 93086, 96393,
    189885, 9663, 194465, 213155, 125231, 164331, 180244, 1559, 1965, 28762, 213205, 192488,
    138306, 155365, 179486, 45713, 214784, 187826, 79788, 52050, 41254, 173035, 24618, 45829,
    1740, 79950, 214376, 24634, 142365, 60994, 138353, 121308, 193686, 102233, 195345, 52181,
    34790, 41272, 89910, 120073, 41428, 64511, 33825, 189261, 214748, 41489, 71535, 68173, 141961,
    130308, 74009, 74030, 52892, 175312, 176750, 61800, 195173, 197778, 125733, 40138, 11445,
    209886, 125771, 61982, 149468, 183590, 28605, 11657, 151761, 82531, 82071, 47182, 82568, 3569,
    10697, 163121, 192643, 35670, 46318, 46335, 54566, 96923, 47650, 118355, 77469, 18874, 46376,
    190243, 125417, 82146, 81510, 8820, 174302, 192506, 142286, 125598, 53567, 32038, 84944,
    115396, 78097, 214415, 212412, 54404, 64486, 96328, 66456, 130017, 70401, 150952, 142307,
    32582, 10170, 121483, 92809, 30110, 121985, 86590, 54496, 54032, 71599, 24447, 183375, 107350,
    88161, 11534, 182455, 221378, 11580, 71637, 53234, 88217, 88019, 11689, 53421, 82603, 108878,
    125126, 8591, 193233, 193706, 10068, 3222, 92694, 134605, 10125, 3254, 96781, 66115, 61771,
    122028, 19426, 28590, 185403, 190274, 214874, 214883, 54863, 237602, 177010, 159185, 188378,
    130603, 190521, 36092, 208867, 229512, 214924, 126012, 39399, 214934, 159901, 214972, 190593,
    215004, 91106, 209987, 116257, 215013, 215049, 116302, 20616, 237624, 218759, 110093, 215084,
    77646, 215135, 223687, 160156, 165448, 130899, 237647, 237662, 158956, 110202, 110223, 129056,
    215183, 110234, 223912, 185891, 190807, 136438, 62498, 237679, 195877, 152819, 150413, 237683,
    237701, 237716, 83568, 202350, 237734, 186011, 131220, 237758, 213669, 100215, 5210, 215184,
    225921, 215203, 237762, 183183, 193859, 215235, 93669, 103855, 183620, 237777, 237801, 237812,
    234802, 236555, 193919, 160930, 143585, 191011, 143652, 192902, 27432, 215283, 191041, 168535,
    197131, 215311, 116761, 211499, 237830, 222983, 237851, 116824, 175190, 158141, 215312,
    122997, 236079, 237869]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [161103, 64777, 204695, 139288, 199413, 144012, 163197, 135381, 56478, 37211, 193546, 208032,
    192912, 123217, 214559, 231816, 123262, 155566, 14401, 5572, 237887, 237902, 111124, 237912,
    123405, 224791, 237921, 224827, 162598, 81022, 81122, 219731, 223198, 56629, 199543, 132320,
    42155, 211774, 132397, 215385, 176358, 237951, 104702, 15180, 229669, 6264, 104752, 237952,
    117373, 193994, 217998, 167624, 237972, 221841, 33881, 107892, 202644, 172037, 229592, 195305,
    208353, 215449, 237992, 212009, 212922, 200528, 154003, 238003, 238029, 238035, 175718,
    238060, 39537, 238066, 111632, 216708, 49239, 154097, 136044, 106310, 70166, 238085, 217004,
    218538, 154162, 117519, 197287, 97287, 139928, 215487, 148863, 203405, 173490, 105195, 238101,
    188223, 215523, 238125, 197676, 238135, 215564, 189496, 180529, 238145, 215615, 215626,
    238161, 202772, 215651, 172396, 41826, 186987, 214170, 16080, 111901, 160304, 83886, 95402,
    172443, 40842, 41848, 58124, 21777, 16207, 234820, 238184, 215679, 97403, 238203, 223741,
    133576, 215690, 218177, 238219, 238228, 215740, 124418, 238248, 238267, 154448, 89421, 22023,
    105673, 58710, 238285, 154501, 105719, 238301, 76696, 105735, 221061, 158376, 84123, 124603,
    196768, 149180, 90854, 64920, 238319, 238333]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 31744, 167723, 35, 59133, 63795, 33547, 22800, 135899, 22406, 167787, 72644, 42326, 237,
    6979, 7148, 126877, 27945, 150478, 16821, 17011, 467, 33998, 78586, 179848, 118307, 120586,
    34526, 81325, 197514, 129399, 44884, 108847, 22683, 7087, 141760, 126797, 392, 22743, 344,
    22647, 187740, 136074, 70979, 81340, 45211, 175855, 45056, 118289, 79719, 1014, 42378, 7807,
    65314, 17790, 60264, 29527, 91723, 1316, 18379, 99398, 8804, 78921, 138070, 20226, 182440,
    3868, 68189, 130217, 184691, 134429, 189715, 59981, 200697, 60033, 72757, 50961, 44902, 25378,
    25893, 40313, 45100, 17620, 118425, 102182, 91831, 44982, 1225, 1239, 160021, 129315, 168816,
    47277, 99376, 217096, 66085, 2011, 142088, 151915, 159778, 71172, 145491, 2173, 216053,
    136616, 92047, 64404, 53499, 164920, 127202, 176440, 170433, 189939, 45840, 51807, 2304,
    185024, 46898, 65497, 96615, 82331, 11207, 2408, 115722, 179533, 42685, 179541, 114325,
    233218, 128968, 11310, 162357, 35837, 3391, 197617, 71583, 3433, 107325, 42751, 174089, 39121,
    194124, 53054, 134614, 98422, 194182, 110513, 5137, 190959, 193353, 190976, 131361, 204520,
    146892, 216122, 215256, 165741, 56055, 196026, 216128, 108382, 93829, 229565, 224562, 166296,
    227804, 174181, 144439, 137252, 132646, 94802, 123898, 194589, 107008, 166414]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [187320, 22266, 371, 167832, 44125, 22309, 78272, 59209, 189766, 33637, 107090, 155342, 149,
    445, 51341, 18321, 45246, 45172, 76912, 1170, 86168, 163710, 107210, 92048, 125563, 65240,
    140432, 87859, 46282, 92861, 113934, 145974, 212572, 207868, 228414, 191398]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [95801, 22266, 60235, 44125, 44582, 22309, 78272, 189766, 39815, 59209, 86078, 120860, 50876,
    86168, 939, 107090, 149, 445, 45246, 45172, 1170, 51006, 79458, 60406, 163710, 107210, 92048,
    219164, 109383, 109400, 113934, 175652, 111481, 136488]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [95801, 187320, 22266, 371, 167832, 102055, 78272, 39883, 149, 44342, 189766, 107090, 125286,
    445, 51097, 25400, 18321, 31359, 87414, 86168, 163710, 107214, 42586, 140432, 78859, 87859,
    82299, 109400, 46282, 92861, 61864, 113934, 145974, 212572, 111481]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [59099, 167832, 187320, 78272, 33637, 32018, 101972, 25400, 60293, 45172, 33770, 34350, 18397,
    59525, 107090, 107214, 125563, 125286, 78859, 87859, 113934, 36785, 145974]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [31744, 167723, 59135, 63757, 95801, 22266, 39815, 33547, 16821, 64964, 25148, 95838, 137398,
    22406, 22800, 167787, 31428, 149, 237, 25184, 6979, 102055, 25074, 42326, 78272, 16958,
    126877, 6971, 33998, 22466, 329, 81325, 187740, 150478, 179848, 126797, 298, 167743, 118307,
    44582, 127390, 50322, 445, 164058, 108847, 170176, 87414, 120586, 50763, 44884, 118443, 86145,
    86168, 7288, 72737, 175263, 8041, 33557, 22743, 29527, 31359, 79458, 63966, 227385, 70979,
    65148, 134429, 1014, 65314, 45246, 174480, 66279, 86078, 30960, 1170, 72899, 129422, 163710,
    192304, 71172, 42586, 200867, 60217, 46390, 1026, 1054, 40313, 120769, 188649, 1120, 91869,
    45218, 102182, 160021, 65174, 51006, 66085, 60447, 129874, 151915, 159778, 145491, 2173,
    92047, 78921, 53497, 112863, 81591, 137866, 189977, 86259, 85700, 46694, 89834, 185024,
    179533, 81893, 120088, 109392, 3868, 130209, 190124, 200250, 175973, 195077, 100555, 189715,
    50961, 44910, 22833, 25893, 42378, 7471, 136724, 125105, 45189, 17620, 175855, 44982, 61290,
    1334, 60406, 195456, 47277, 99376, 10876, 162953, 92085, 45793, 151870, 183066, 19154, 102394,
    219164, 34676, 18583, 108623, 92199, 66375, 127580, 78784, 184741, 175764, 81630, 68491,
    183777, 79952, 34833, 46085, 187932, 3113, 88083, 65497, 82331, 11198, 53792, 53820, 66998,
    128968, 162357, 146848, 150008, 71583, 3433, 107325, 42751, 174089, 109030, 39121, 3511,
    119391, 185217, 108680, 35630, 93377, 73448, 190211, 11621, 127149, 194182, 217236, 36759,
    80153, 193353, 131361, 69919, 146892, 216122, 80219, 186090, 215256, 186111, 193882, 5297,
    175652, 238344, 196030, 215749, 108378, 93831, 139296, 111007, 56499, 217203, 191187, 232593,
    136488, 217267, 183489, 123806, 228663, 195269, 194989, 117425, 195030, 159337, 238362,
    238370, 215571, 214105, 188544, 238397, 105460, 145041, 238400, 238423, 231826, 38198]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35, 3, 30859, 78586, 34526, 84401, 41997, 258, 68791, 63795, 135899, 72644, 17141, 197514,
    50905, 939, 22647, 59209, 392, 344, 45211, 50876, 179180, 136074, 184691, 18336, 168816,
    216053, 79812, 46898, 164772, 11207, 109383, 3391, 197617, 53054, 194780, 113934, 19441, 5137,
    190959, 166296, 211848, 238439, 144439, 137252, 123898, 166414]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 77895, 30859, 29368, 114, 40248, 22349, 84401, 22216, 50299, 41997, 192245, 105838, 172795,
    59209, 68791, 65986, 67953, 38609, 17738, 50876, 179180, 50905, 192383, 89951, 392, 17141,
    344, 18336, 24328, 41160, 28922, 113205, 8789, 2886, 140361, 60915, 134546, 164772, 11207,
    164974, 197617, 113873, 53054, 19441, 53189, 134626, 107886]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [35, 3, 30859, 22349, 114, 78586, 39883, 34526, 84401, 22216, 258, 68772, 41997, 50905, 67953,
    50299, 135899, 140288, 939, 28393, 17141, 168816, 179180, 8789, 60915, 164772, 52850, 197616,
    113873, 19441, 212572, 116728, 68717, 144439, 98600]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [35, 3, 78586, 39883, 34526, 467, 258, 197514, 135899, 344, 45211, 939, 68189, 392, 184691,
    51097, 45056, 18379, 168816, 107214, 216053, 107724, 87859, 164772, 11207, 54454, 197617,
    53054, 234414, 229565, 166296, 238439, 49148, 144439, 210050, 123898, 166400]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31744, 167108, 63757, 95801, 102055, 50322, 137398, 445, 6868, 187320, 70312, 22603, 7115,
    31428, 237, 212795, 258, 64964, 22444, 59185, 310, 33557, 24032, 33998, 34006, 105812, 22800,
    135899, 187740, 63948, 70610, 107661, 34096, 44350, 78586, 179848, 118307, 39883, 99324,
    95918, 17559, 96138, 119003, 106620, 31804, 50839, 7890, 34421, 7288, 18139, 97869, 172794,
    51097, 118435, 134429, 25742, 8041, 29434, 174494, 79468, 32016, 18178, 24300, 999, 18379,
    28691, 125013, 41179, 81340, 59981, 18321, 87414, 30960, 168816, 7253, 8028, 18296, 80798,
    127551, 2150, 129447, 22466, 95957, 79600, 17716, 22833, 7471, 108768, 939, 169980, 99376,
    10876, 155480, 71172, 145491, 45840, 53083, 34908, 109505, 60033, 60217, 84503, 65314, 136257,
    118429, 160021, 7228, 179965, 118707, 66719, 28922, 107214, 9698, 151915, 2927, 69442, 183066,
    45808, 120964, 176440, 125286, 164450, 81591, 127580, 134673, 9293, 85700, 46694, 109276,
    82299, 217450, 175210, 3433, 125358, 85728, 175903, 53122, 184328, 175973, 195077, 185048,
    35178, 134626, 127149, 28264, 42049, 128646, 4066, 54324, 88038, 18026, 8433, 45100, 45135,
    45189, 41240, 175855, 9077, 198790, 183674, 170433, 189856, 19154, 102394, 138070, 66373,
    32142, 219191, 34833, 46073, 183244, 187932, 19266, 89959, 97639, 183167, 93206, 47524, 81864,
    82323, 172948, 211189, 105904, 147680, 11259, 213049, 73928, 66950, 53820, 120088, 96722,
    23503, 109308, 54454, 32592, 183327, 130204, 130209, 152156, 217107, 42714, 160478, 96873,
    39121, 159142, 91010, 151581, 18746, 62026, 190211, 147831, 100555, 121644, 138285, 47619,
    86096, 130129, 43861, 112438, 81291, 93088, 164900, 102979, 194180, 217236, 102030, 204424,
    47952, 183390, 213691, 238462, 146892, 216122, 188106, 193882, 36869, 48141, 212572, 175652,
    168169, 196030, 215749, 93831, 168559, 131461, 191077, 43129, 143913, 223042, 238468, 64800,
    176071, 14378, 37294, 116963, 212604, 97069, 162551, 75348, 48419, 56543, 62738, 80269,
    208088, 70535, 72100, 233604, 107005, 210042, 210050, 172024, 184374, 132683, 15381, 238482,
    40714, 37700, 70087, 238503, 27618, 49171, 137274, 6537, 212691, 124116, 225025, 197465,
    238354, 57856, 223339, 105233, 176150, 148874, 49803, 214105, 238423, 133967, 162227, 238525]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 59099, 59135, 22266, 59157, 135883, 95838, 78272, 63852, 63838, 329, 22406, 42038, 50793,
    97533, 149, 72737, 70987, 227385, 114, 126797, 120586, 63966, 34526, 167832, 344, 897, 120806,
    50912, 28082, 136074, 46390, 1026, 66279, 44902, 1054, 29527, 31359, 45277, 86168, 203943,
    203965, 136616, 175764, 185024, 81279, 31333, 200867, 1014, 25893, 188649, 7639, 45211, 17620,
    102182, 90707, 60293, 72899, 117571, 51451, 174277, 230370, 129422, 195456, 92111, 78784,
    86259, 97951, 79952, 65497, 115722, 53995, 125846, 238536, 145974, 215256, 14524, 206152,
    108722, 196343, 238548, 154020, 57510, 49227, 238564, 230929, 238588, 220827, 196612, 159696,
    238597, 149153]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [59135, 63800, 100714, 22266, 30859, 24002, 68772, 16821, 114, 149, 22406, 67953, 22216, 22349,
    126877, 95838, 40248, 42038, 78272, 86153, 24108, 59280, 44582, 6971, 167787, 50793, 72737,
    28393, 167743, 31359, 63966, 33547, 1782, 1026, 66279, 86168, 227385, 117571, 213092, 42326,
    135883, 29174, 18314, 24328, 65170, 28082, 203943, 70987, 65148, 32005, 45357, 42586, 151870,
    34676, 200179, 89834, 185024, 200250, 82088, 200867, 7980, 188649, 69018, 72899, 34229, 8423,
    60406, 184495, 140340, 2076, 159778, 140361, 140432, 78784, 79952, 35476, 32566, 26755, 81938,
    52850, 197616, 113873, 216348, 80219, 116728, 111007, 56499, 213728, 217203, 178792, 238608,
    97272, 159337]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [59099, 40415, 63800, 100714, 22266, 68772, 24000, 22406, 65789, 63838, 33626, 465, 22216,
    22349, 141097, 67953, 22656, 114, 149, 22717, 167743, 59157, 31903, 78272, 38522, 24108,
    29349, 302, 38555, 167182, 100153, 31359, 100383, 72737, 135883, 1782, 50912, 117571, 101621,
    136616, 28393, 360, 29174, 18314, 125064, 41017, 86168, 127429, 203965, 200179, 89834, 53977,
    82088, 25400, 120769, 188649, 7639, 60293, 63966, 98925, 40475, 140340, 34639, 134239, 45357,
    42586, 26547, 19233, 79952, 32172, 115380, 185024, 32566, 26755, 198916, 19499, 4060, 238536,
    217256, 213728, 238639, 123361, 159696, 238648, 172710]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [59099, 40415, 127127, 22216, 24000, 22406, 63838, 141099, 107140, 465, 59157, 22656, 24108,
    86153, 225225, 38555, 97533, 63852, 174426, 33547, 302, 22463, 42038, 193220, 72737, 129399,
    167182, 78193, 38522, 28393, 167832, 897, 100762, 135917, 238656, 34526, 136074, 174277,
    180761, 25914, 120806, 151801, 117571, 203965, 23213, 51451, 344, 29174, 7639, 125064, 25706,
    198286, 9151, 134239, 136616, 61509, 185024, 238679, 183803, 217383, 12003, 81279, 100172,
    1782, 200867, 17786, 120769, 60293, 72899, 50912, 98925, 41027, 40475, 200710, 34639, 151870,
    213092, 121000, 34676, 32172, 115380, 134747, 32566, 115722, 134795, 198916, 100872, 19499,
    89951, 74337, 151956, 93029, 4060, 217054, 238536, 195129, 67408, 171555, 233501, 37109,
    232056, 238701, 227140, 213728, 238588, 238368, 159696, 38030, 172710, 238713]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [59099, 197477, 22246, 79441, 59133, 33547, 237, 212456, 63852, 27945, 77944, 59157, 91506,
    225225, 44224, 212795, 193035, 68831, 298, 22440, 70573, 25115, 78193, 187320, 24032, 59185,
    38522, 22406, 163995, 42038, 28451, 344, 167832, 59297, 22647, 31430, 7517, 149226, 151801,
    95918, 59553, 170111, 34526, 154614, 118289, 118230, 119813, 129399, 32018, 172794, 72737,
    59856, 86153, 38555, 203965, 167308, 125013, 128763, 227385, 69112, 136074, 41179, 134429,
    897, 120806, 22833, 194037, 137744, 60177, 200867, 79719, 18231, 25400, 40313, 38635, 17790,
    60264, 31357, 45211, 30960, 60293, 25706, 1144, 25720, 60171, 34449, 18178, 51097, 60033,
    18321, 7639, 91869, 1316, 18379, 222660, 78859, 120020, 146975, 138285, 61252, 95957, 174480,
    60217, 25378, 173984, 102182, 164135, 90707, 129315, 72899, 180774, 64362, 8510, 162295, 1533,
    29957, 99376, 118707, 2011, 107214, 9698, 45748, 92093, 151870, 213092, 176440, 100177,
    170433, 170327, 92111, 138070, 174461, 86322, 134673, 175764, 77093, 85700, 68491, 198212,
    170382, 225638, 97639, 87859, 82299, 82331, 172948, 187451, 11258, 213051, 217383, 174089,
    3966, 34908, 82444, 184328, 173215, 185048, 81279, 53405, 86096, 43861, 148000, 62088, 169115,
    108204, 102979, 164673, 92555, 79600, 18026, 118425, 98991, 168816, 91706, 18397, 120899,
    61349, 102331, 71240, 61386, 9077, 26422, 99398, 155480, 159778, 71172, 2173, 136616, 175928,
    147861, 2254, 189939, 125286, 25669, 1744, 46555, 176479, 51807, 140432, 34676, 66373, 164465,
    42631, 42253, 61509, 69460, 51578, 128937, 23423, 46694, 39039, 121439, 54368, 3113, 109276,
    217450, 200116, 211267, 175210, 134747, 114560, 86729, 105904, 147694, 115722, 3433, 107325,
    81988, 118732, 53995, 69339, 85041, 53122, 179561, 126914, 185247, 151581, 12003, 53186,
    18746, 60636, 35178, 18758, 19499, 89951, 127149, 203178, 102611, 71664, 151956, 79519,
    121644, 47619, 54264, 4060, 130129, 86809, 211010, 130535, 116129, 138733, 135051, 142555,
    55286, 162401, 4707, 130837, 238733, 238741, 126144, 218420, 13369, 4879, 86922, 148372,
    232413, 55655, 194180, 102030, 193353, 36787, 190976, 145974, 204520, 216122, 97069, 202496,
    75348, 48408, 238756, 37298, 238776, 80269, 216787, 191252, 14524, 206152, 144439, 108722,
    217287, 238789, 234589, 238801, 191503, 123917, 194589, 144524, 238831, 195269, 132683,
    195289, 15381, 206737, 40714, 37700, 104891, 117425, 238834, 216006, 229602, 144680, 212691,
    238863, 111679, 27708, 15568, 169282, 230929, 135641, 238588, 210877, 105233, 220827, 196612,
    214105, 189044, 159696, 238879, 16543, 166968, 238894, 238905]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 63795, 167142, 7115, 50339, 126797, 22463, 44125, 59136, 81325, 33998, 126877, 195319,
    234473, 193452, 172735, 467, 65314, 198286, 7148, 187740, 97838, 1014, 7593, 134171, 8333,
    22656, 310, 64278, 59525, 101972, 41329, 31333, 42378, 33770, 34350, 7253, 193632, 121282,
    19557, 79077, 180761, 25439, 70320, 125105, 91831, 175855, 113180, 25445, 25908, 65386, 18946,
    209255, 206418, 8804, 151915, 145491, 121260, 112863, 173737, 189856, 1772, 185024, 46898,
    187938, 190328, 134614, 82545, 203198, 74182, 53474, 138523, 185422, 84780, 103292, 238915,
    4703, 227640, 5137, 228939, 190959, 137252]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 31744, 35, 95801, 63838, 167142, 59136, 7115, 126797, 33998, 329, 70979, 81325, 7148, 7593,
    1014, 65314, 34098, 230370, 22656, 310, 7253, 107090, 79077, 25439, 84503, 25893, 1054, 7980,
    45100, 87414, 91831, 175855, 96138, 108541, 206418, 8804, 145491, 53499, 112863, 45840,
    107756, 185024, 65497, 2408, 160478, 61864, 39121, 53054, 82545, 19557, 74182, 43885, 185422,
    5137, 123483, 210046, 137252, 107008]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [31744, 40415, 63757, 63838, 24000, 95801, 44125, 64964, 6868, 28385, 22463, 167142, 465, 63938,
    198286, 59630, 31804, 22603, 59514, 99324, 310, 81482, 25914, 135917, 167182, 22656, 187740,
    180761, 65314, 45251, 170067, 34350, 50912, 34096, 193220, 145491, 115380, 183803, 59981,
    8433, 84503, 46390, 25893, 120769, 87414, 91831, 108768, 169980, 134239, 189856, 81591,
    187932, 19266, 32172, 183167, 185024, 84729, 138466, 26197, 160478, 198916, 77418, 9572,
    26949, 4066, 237057, 204424, 238937, 62735, 131746, 107005, 67636, 181754, 169929, 137252,
    205074, 27618, 214645, 178005, 238955, 176150, 162669, 175475, 38030]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 63838, 167142, 44125, 95801, 40503, 50339, 28385, 172735, 22463, 59136, 16902, 70637,
    97489, 97838, 198049, 77932, 198286, 167732, 7593, 193452, 126877, 101972, 141685, 238970,
    8333, 95878, 180761, 64278, 125105, 81482, 18917, 33678, 108162, 22656, 18196, 41329, 999,
    120769, 29529, 45251, 1346, 33770, 25914, 34350, 59525, 40024, 117779, 190044, 121002, 185024,
    46390, 17599, 113180, 98160, 25445, 209255, 9672, 146438, 73769, 9149, 134239, 179738, 121260,
    52090, 173737, 30005, 86453, 101181, 216071, 138466, 81868, 160478, 238990, 73718, 4066,
    170668, 62071, 138523, 185418, 238915, 29291, 4703, 28827, 238937, 110573, 48064, 184519,
    131744, 181754, 137252, 176150, 162669, 175475, 133438, 38030]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [31744, 22266, 67953, 22216, 70289, 63757, 100714, 30859, 22349, 68772, 29349, 114, 95838,
    137398, 149, 220, 65827, 6971, 22444, 445, 146642, 34006, 105812, 29201, 17011, 167743, 31428,
    149855, 29368, 135883, 124842, 17172, 187740, 33998, 80691, 24108, 69038, 63966, 31804, 40248,
    696, 7357, 7268, 187756, 597, 175263, 169333, 31861, 127429, 44582, 25502, 34229, 140288,
    120769, 188649, 41122, 26371, 8433, 96229, 73086, 23155, 184580, 33745, 187328, 216245, 84385,
    1364, 18397, 86168, 72899, 117571, 17694, 8028, 100410, 7253, 175836, 216256, 78754, 8400,
    24183, 8223, 7900, 86059, 7765, 118429, 179965, 18314, 141819, 87414, 98160, 167292, 125013,
    26391, 1782, 45100, 31359, 115182, 22752, 17696, 7980, 129258, 28922, 157290, 42586, 53497,
    100773, 151870, 183066, 189856, 60990, 176479, 129447, 96155, 125314, 45490, 105855, 98285,
    96409, 140340, 194052, 155365, 71172, 2169, 46435, 176718, 183674, 65446, 26547, 108623,
    96429, 9293, 101724, 219191, 79952, 46085, 89834, 42644, 84589, 60406, 77196, 99376, 217096,
    10876, 151915, 193658, 121882, 138095, 138107, 78706, 77092, 81630, 155795, 200179, 11079,
    3155, 46918, 204078, 147680, 10168, 96722, 109308, 169528, 43703, 231789, 43754, 71305,
    122391, 43861, 217054, 112438, 53474, 1559, 91885, 203696, 1677, 2913, 187932, 164710, 182404,
    82175, 20099, 52640, 81834, 222411, 147934, 193233, 61683, 101184, 174554, 47524, 46946,
    182284, 26735, 26755, 10125, 213049, 96706, 66996, 71535, 54454, 73958, 68163, 87905, 26778,
    47600, 3447, 105982, 96873, 174088, 125733, 193631, 41507, 26909, 134626, 85745, 100816,
    121644, 138275, 88019, 19557, 130129, 216348, 2654, 162371, 39306, 84779, 142337, 88307,
    19004, 53567, 184824, 238999, 118468, 117834, 74222, 109235, 77352, 150380, 173086, 52850,
    136925, 197616, 130330, 211205, 61864, 91461, 90121, 185217, 170557, 195079, 183590, 10580,
    42106, 93088, 43885, 9600, 141550, 36759, 201814, 239018, 100215, 116671, 99290, 193360,
    216409, 216421, 213691, 213701, 215235, 146892, 193882, 207831, 56055, 143585, 212572, 116728,
    143652, 5343, 118101, 239026, 5401, 234511, 21206, 136160, 228449, 236079, 183924, 111007,
    56499, 183418, 216512, 37211, 216543, 123217, 28867, 212580, 27448, 107470, 23732, 212854,
    237912, 118936, 203281, 70535, 97095, 173320, 216547, 224850, 186358, 216575, 216591, 216607,
    131867, 211690, 144229, 94260, 139465, 239054, 236567, 14808, 193416, 163328, 216641, 216671,
    153511, 236141, 197191, 166134, 230109, 214663, 156999, 199541, 41709, 200473, 199583, 104627,
    43233, 239064, 6264, 216147, 100070, 157067, 195263, 57294, 169259, 108524, 194991, 208353,
    57422, 225405, 27618, 195030, 212922, 239074, 200528, 216691, 6482, 238029, 111621, 124130,
    27675, 239099, 63438, 208468, 100294, 85944, 85407, 111747, 15741, 57725, 57740, 199797,
    189583, 95217, 105144, 214016, 218117, 238354, 137323, 162637, 215514, 135670, 239116, 137346,
    238125, 239131, 175113, 196646, 215651, 16076, 111839, 186987, 105460, 68548, 16254, 50009,
    112086, 208568, 199976, 239145, 205422, 146351, 182172, 22067, 50019, 205538, 22100, 89523,
    239152, 27919, 154514, 31168, 154548, 239178]
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [30, 197474, 72352, 16821, 39815, 95801, 22406, 33547, 50415, 126877, 22657, 40855, 42006,
    50299, 42326, 24032, 16897, 80676, 329, 68791, 25184, 22466, 59228, 78272, 59280, 99324,
    28393, 59480, 528, 179848, 102115, 149236, 392, 34098, 24286, 17308, 360, 50905, 184171,
    64964, 70708, 7115, 17391, 51387, 41074, 41160, 33723, 189715, 118268, 79458, 17358, 127390,
    227385, 59552, 195331, 84401, 22743, 17141, 96013, 38609, 17738, 18414, 108793, 184678, 59731,
    134429, 22922, 66279, 7471, 24328, 60276, 51006, 194707, 129422, 91900, 145491, 45357, 102244,
    113627, 1014, 1026, 22944, 45189, 1120, 65148, 230370, 141879, 173715, 3682, 92047, 43537,
    150541, 105932, 138353, 18583, 218382, 18594, 68491, 34833, 41295, 128968, 136932, 173101,
    26816, 164998, 100555, 11746, 17716, 65314, 86078, 69018, 160021, 32005, 99353, 8789, 140361,
    112863, 187826, 38928, 19154, 109555, 34790, 23406, 184741, 86438, 156616, 109112, 47443,
    193706, 82331, 11198, 134576, 164772, 142307, 32582, 43673, 179533, 81938, 120088, 10201,
    71583, 113873, 130209, 61802, 39121, 159142, 19441, 41546, 200250, 190274, 53189, 150588,
    228192, 127149, 125833, 10747, 175364, 24818, 217236, 135265, 36831, 186090, 192910, 108378,
    93831, 21177, 234218, 56478, 139327, 161172, 64800, 216836, 123262, 30502, 48646, 136488,
    217267, 57062, 98600, 197465, 221280, 238608, 212124, 159337, 57856, 202750, 57991, 238145,
    39558, 58124, 90532, 230297, 145041, 238219, 238423]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [167723, 25035, 59135, 77895, 227, 6979, 188287, 41997, 86145, 192245, 91544, 50763, 298, 16958,
    41114, 167787, 174480, 179180, 150478, 172795, 17039, 45119, 33707, 876, 17936, 1054, 50876,
    1170, 108847, 47277, 192304, 159778, 162953, 134241, 192383, 97951, 137473, 173783, 53881,
    44002, 164641, 28605, 80219, 204749, 107886, 186868, 196688, 199990]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [167723, 25035, 59135, 77895, 24002, 227, 6979, 22789, 188287, 149837, 163653, 31889, 22497,
    41997, 45119, 18006, 86130, 16958, 91544, 72836, 172795, 196874, 25091, 41114, 17039, 65165,
    17559, 192245, 17936, 174480, 1086, 1054, 72920, 50876, 44982, 108847, 18297, 169980, 157417,
    192304, 159778, 72489, 134241, 66482, 53881, 134803, 77726, 177445, 211789, 136216, 217228,
    186868, 199990]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [188287, 24002, 40429, 22717, 31889, 65789, 258, 28424, 227, 22497, 163653, 167137, 149837,
    173678, 239188, 22789, 372, 63948, 22603, 41114, 100153, 192245, 1086, 52480, 25091, 17039,
    212463, 29174, 999, 140284, 17559, 17936, 169980, 157417, 65401, 183030, 1111, 72920, 30960,
    18297, 51526, 60458, 169489, 66482, 53881, 224162, 80202, 77726, 196056, 67516, 217228,
    181732, 186868]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [167723, 59135, 24002, 258, 192245, 120655, 135899, 16958, 167787, 174480, 999, 7870, 50839,
    8398, 876, 17039, 1086, 44982, 30960, 108847, 169980, 2150, 185024, 183030, 1054, 168816,
    137820, 1170, 47277, 66085, 190054, 159778, 72489, 214376, 92199, 169489, 149891, 66950,
    44002, 164641, 74084, 215203, 131361, 80219, 68717, 217203, 181732, 212036, 160304]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 77895, 197474, 72352, 16821, 95801, 25045, 22481, 24002, 149837, 33547, 188287, 42006,
    42326, 167137, 40855, 63948, 22789, 17224, 22497, 212463, 22717, 68791, 33971, 163653, 201858,
    64964, 80676, 239188, 231719, 31889, 173678, 392, 41114, 68824, 179848, 195331, 149236, 360,
    59280, 1086, 50905, 184678, 17039, 108793, 79468, 34098, 528, 72836, 17559, 78272, 22743,
    24299, 18006, 162938, 65911, 17936, 25091, 16897, 70708, 119193, 18414, 102115, 28714, 24286,
    41074, 41160, 65165, 189715, 38609, 7471, 91862, 24328, 90708, 100753, 51405, 18297, 184495,
    40451, 22922, 96003, 1111, 86078, 64120, 69018, 1120, 50876, 65170, 169980, 212340, 91900,
    68352, 3682, 72489, 43537, 109555, 68867, 89931, 175884, 81938, 136932, 113873, 224162, 4143,
    113627, 45042, 17738, 69059, 194707, 129422, 201846, 102380, 145491, 52023, 38983, 105932,
    140439, 169489, 145660, 217441, 129665, 82331, 164772, 41295, 47584, 66482, 120088, 53881,
    128968, 66513, 2476, 208823, 19441, 41325, 200250, 53178, 134803, 35630, 228192, 125833,
    122153, 54240, 2564, 62040, 217237, 36778, 135265, 186090, 183600, 77726, 195968, 160905,
    163149, 192910, 175400, 196056, 21177, 42996, 56478, 139327, 201830, 216836, 14401, 237902,
    30502, 106477, 21505, 123717, 217228, 181732, 37541, 187587, 37770, 197465, 120316, 159339,
    220937, 105237, 186868, 202750, 220519, 57991, 39558, 97387]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [126877, 59135, 329, 6979, 31308, 25184, 39815, 24032, 50299, 227, 91544, 59480, 140284, 86130,
    45119, 45218, 51006, 22466, 17141, 1026, 66279, 163671, 17391, 99324, 100555, 65314, 44982,
    127390, 192245, 44656, 65148, 141879, 99353, 101050, 187836, 66357, 19154, 184741, 68491,
    192431, 142307, 43673, 71583, 109529, 231806, 177445, 211789, 232119, 58124]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [16801, 118208, 31308, 77907, 24032, 100157, 50299, 97913, 39815, 59480, 192217, 86130, 17141,
    45119, 51006, 140284, 18145, 91503, 50469, 97510, 225213, 217373, 150514, 10201, 22466, 84503,
    45033, 30960, 99324, 192245, 65148, 230370, 129574, 121847, 101050, 187836, 134241, 66357,
    97951, 99599, 200964, 2438, 71583, 167888, 54542, 74077, 74083, 122114, 32344, 109529, 223062]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [16801, 63800, 118208, 41055, 39780, 31308, 100157, 39815, 76893, 65789, 97913, 59480, 78586,
    22466, 258, 70312, 372, 45033, 41017, 17391, 150518, 200964, 22603, 45119, 30960, 187764,
    225213, 101050, 66357, 97951, 26221, 10522, 74077, 74083, 122114, 32344, 109529, 226384,
    183472, 41821, 27779]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63800, 41055, 24032, 100153, 372, 97913, 59480, 65789, 91503, 45033, 51006, 184171, 192217,
    41017, 17391, 65401, 150518, 26221, 100555, 28393, 22603, 29174, 134429, 140284, 65148,
    230370, 101050, 187826, 218382, 34833, 136864, 192431, 122114, 32344, 109529, 110656, 143470,
    183472, 39537, 159350, 158223, 27779]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [16801, 16, 197474, 16821, 63800, 95801, 118208, 24002, 28424, 6984, 22717, 141097, 41055,
    65789, 167137, 70312, 372, 63948, 188287, 149837, 22657, 212463, 40429, 258, 68824, 33547,
    22795, 392, 360, 22497, 17559, 22466, 22603, 41017, 78586, 184678, 137410, 79468, 124959,
    17769, 50905, 162938, 183219, 119193, 40451, 100153, 17358, 17391, 41074, 41160, 91503, 18020,
    60217, 38609, 72920, 18414, 51405, 150514, 52480, 80676, 31889, 29174, 189715, 999, 96003,
    7463, 1111, 86078, 45033, 1120, 90708, 175274, 193048, 129422, 91900, 184495, 68352, 26540,
    142357, 159125, 224162, 228192, 125833, 109513, 29768, 40855, 68809, 64120, 30960, 69059,
    125066, 187764, 201846, 212340, 65401, 225213, 45357, 150541, 92462, 81938, 120088, 26221,
    71538, 2476, 41544, 217415, 134803, 35630, 122083, 157381, 74077, 62026, 122114, 32344, 65612,
    101859, 140390, 160905, 108352, 110816, 56279, 43025, 153207, 139327, 14378, 229437, 37294,
    216787, 112750, 239202, 183472, 181732, 223249, 104902, 37770, 136044, 15533, 120316, 37856,
    223977, 133667]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [6868, 25045, 22481, 17224, 64964, 42326, 42006, 59480, 50415, 34098, 179848, 65911, 22743,
    17738, 38983, 100555, 70708, 134429, 189734, 66024, 99324, 118759, 194707, 230370, 91417,
    43636, 105932, 78784, 66513, 39121, 109529, 4120, 64800, 14359, 21505]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [39780, 39815, 25045, 64950, 42326, 22481, 76893, 42006, 97913, 70691, 68791, 127420, 29419,
    108836, 50415, 22745, 17738, 179848, 102115, 84349, 64964, 192217, 65170, 66024, 18297,
    194707, 43636, 112855, 97951, 39121, 10522, 109529, 4120, 31586, 166329, 124077]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [27934, 39780, 29131, 39815, 25045, 64950, 77895, 22481, 76893, 68791, 29419, 108836, 70691,
    84349, 18297, 98925, 93427, 64964, 50415, 192217, 134429, 137810, 176300, 99534, 211302,
    31586, 158973, 153324, 166329]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [29131, 39776, 64950, 6868, 68791, 6909, 50415, 59480, 84349, 108836, 134429, 99324, 18297,
    98925, 93427, 45189, 137827, 137820, 179848, 68020, 225147, 45840, 130209, 176300, 99534,
    211302, 158973, 161172, 239228, 64800, 176071, 14359, 21505, 166329, 76005, 105425, 183104]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 63800, 95801, 24002, 6868, 33626, 63948, 50415, 167137, 22657, 22717, 68824, 310, 25091,
    28393, 42006, 65789, 70312, 64964, 258, 282, 59228, 22603, 124872, 22466, 118268, 149236,
    17039, 34096, 179848, 59480, 17559, 78586, 99324, 189143, 41363, 69018, 127390, 118435, 33723,
    107661, 28714, 192237, 360, 70708, 18026, 1086, 86494, 18414, 79468, 8398, 41074, 17769,
    29174, 60217, 7471, 100153, 81489, 17391, 91745, 230370, 134429, 1120, 30960, 137820, 91417,
    169980, 141879, 184495, 2076, 145491, 45357, 81591, 97583, 54404, 10059, 92809, 53977, 999,
    96013, 45189, 168816, 118759, 32005, 77178, 52023, 105932, 19154, 26540, 214376, 98256, 68491,
    34833, 136864, 175210, 134605, 32582, 216901, 74030, 130209, 160478, 164998, 100555, 140390,
    65314, 193590, 189734, 129422, 198074, 138353, 180947, 164450, 45978, 164465, 164955, 96544,
    88083, 10068, 33825, 211189, 136667, 11259, 66950, 53820, 81938, 120088, 121483, 141987,
    54496, 61802, 39121, 88161, 41544, 175973, 164641, 99734, 127149, 99534, 28264, 10697, 81291,
    93086, 24818, 29768, 217236, 215203, 183620, 93831, 168559, 217256, 239242, 139327, 161172,
    64800, 176071, 14359, 14378, 37294, 215852, 116963, 68502, 111320, 75638, 37459, 218872,
    97242, 133285, 105233, 57883, 202750, 238145, 223977, 41848, 238219, 238423, 150886, 95693,
    124727, 173663]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [197474, 72352, 22406, 33547, 126877, 16821, 141097, 40855, 24032, 237, 42326, 81340, 59185,
    80676, 78272, 174494, 39883, 59280, 7115, 107673, 125064, 7870, 97869, 135899, 41017, 51006,
    17358, 95957, 22922, 24328, 1276, 17749, 108793, 50905, 28082, 59731, 2150, 43537, 185024,
    35476, 173101, 2476, 28570, 66269, 38609, 1026, 86078, 65170, 180812, 190054, 24581, 38928,
    150541, 195345, 218382, 78784, 184741, 137473, 92295, 156616, 170409, 109112, 193706, 82299,
    11198, 142307, 136932, 71538, 71583, 145692, 150588, 122083, 228192, 74084, 82071, 109513,
    80219, 186090, 14401, 237887, 136488, 172076, 232127, 197465, 6654, 212124, 57926, 160304]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [197474, 33547, 22406, 126877, 16821, 149837, 141097, 42326, 64057, 24032, 41114, 22795, 40855,
    40429, 188287, 137410, 31889, 78272, 212463, 107931, 80676, 22497, 146805, 184678, 22743,
    59280, 24328, 125066, 41017, 51006, 108793, 17358, 18297, 41160, 35476, 91503, 392, 22922,
    90708, 66024, 50905, 162938, 91900, 140439, 52480, 175884, 136932, 372, 40451, 38609, 1111,
    86078, 72920, 17738, 50855, 65170, 211152, 65911, 43636, 65401, 43537, 150541, 218382, 78784,
    41295, 159125, 19441, 150588, 122083, 228192, 113943, 109513, 135265, 36831, 110656, 80202,
    186090, 77726, 108352, 56470, 14401, 194672, 204964, 217228, 33156, 37770, 197465, 212124,
    239251, 39558]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [197474, 29131, 141097, 64950, 64057, 22795, 6984, 40429, 41055, 212463, 167182, 81340, 41017,
    137410, 174494, 31889, 80676, 22497, 124959, 65814, 68809, 17358, 162938, 44667, 91503,
    112342, 175274, 154594, 51813, 52480, 151226, 2476, 173678, 22922, 917, 125064, 137827, 50905,
    168401, 98925, 100800, 97988, 26651, 159125, 109513, 372, 66269, 38609, 1111, 72920, 50855,
    172750, 212340, 91890, 65401, 150541, 198745, 35023, 61061, 175884, 172954, 32566, 35630,
    122083, 113943, 80196, 77726, 108352, 171493, 158973, 191151, 236244, 239228, 211599, 238639,
    194672, 239275, 211782, 223249, 172076, 72284, 212057, 104971, 37770, 76005, 39551]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [72352, 187320, 29131, 141097, 22795, 212463, 80676, 79684, 40429, 64057, 7115, 174494, 124959,
    31889, 78272, 81340, 120562, 39883, 107931, 236654, 44667, 24032, 38555, 51097, 1276, 175030,
    91503, 125064, 41017, 108793, 154594, 40475, 135899, 66269, 79600, 24300, 50905, 65894,
    172794, 59731, 91890, 51526, 2150, 97988, 167182, 372, 28570, 84503, 1111, 72912, 146805,
    98925, 23039, 198790, 127551, 65401, 180812, 24581, 43537, 71256, 198745, 195345, 18594,
    41272, 198359, 137473, 193706, 32566, 121078, 74084, 62026, 53339, 41559, 125405, 102030,
    80196, 162486, 158973, 191151, 236244, 238639, 211782, 33156, 76005, 39537, 173526, 37918,
    218934]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [31744, 30, 63800, 29131, 64950, 141097, 29349, 6909, 95838, 137398, 70618, 22795, 91503, 50415,
    97623, 31889, 173678, 17304, 33626, 44214, 31309, 28393, 40431, 6984, 70312, 22717, 31430,
    29370, 63844, 22419, 63948, 64057, 146652, 65789, 59410, 167137, 465, 372, 29201, 120522, 360,
    78586, 7268, 100383, 102110, 124959, 59514, 137410, 17391, 127429, 258, 102114, 17559, 86011,
    72912, 81489, 168943, 25596, 149238, 170176, 162267, 198203, 175855, 168816, 189143, 24206,
    69210, 24353, 192270, 141819, 917, 26391, 98925, 41074, 24513, 41017, 32005, 129422, 18020,
    7471, 38565, 1086, 1111, 33745, 125064, 175274, 91717, 30960, 23155, 96013, 65314, 100153,
    18312, 33740, 107233, 2858, 52023, 121000, 84694, 84503, 68429, 98160, 137827, 137820, 10876,
    26450, 24581, 170312, 97988, 176800, 125286, 8868, 46555, 51813, 32038, 99258, 87717, 109091,
    40682, 80798, 24378, 179486, 1677, 129872, 2169, 32101, 115221, 225147, 170236, 1744, 174643,
    73823, 65446, 52135, 122304, 32156, 18629, 137896, 92339, 9303, 164955, 134556, 96571, 147648,
    150380, 211267, 101215, 151226, 44024, 164613, 196952, 26816, 29873, 173164, 175973, 24462,
    24786, 185070, 10545, 102621, 74117, 46335, 54314, 102967, 112454, 65401, 34639, 174302,
    105855, 183289, 78097, 184287, 10094, 211189, 201752, 98349, 20233, 11930, 3275, 53810,
    120088, 32592, 68173, 169528, 20279, 195173, 61916, 183375, 238990, 9543, 53122, 92953,
    137925, 217476, 149469, 35608, 176267, 115784, 10574, 99511, 145710, 82531, 93029, 73700,
    138275, 211302, 82088, 93427, 71684, 203198, 217054, 2654, 82136, 9600, 88307, 192488, 72489,
    32142, 35471, 175884, 93224, 134605, 137438, 32566, 26755, 184309, 96730, 30137, 180909,
    173111, 35073, 98828, 121524, 173137, 175903, 2536, 61968, 121546, 142231, 126924, 82470,
    112555, 62026, 10609, 175991, 99534, 69240, 65589, 216348, 93086, 24818, 158650, 194180, 5125,
    213642, 204424, 239294, 239307, 139219, 157881, 236024, 239326, 62619, 239339, 239355, 93723,
    156839, 56028, 28857, 239367, 239380, 108352, 171493, 239397, 186189, 207890, 183401, 225085,
    211493, 14126, 211513, 239418, 224615, 37032, 158973, 223004, 216469, 99950, 237869, 211552,
    211568, 239432, 169760, 163187, 239453, 114062, 139337, 236244, 116905, 216512, 37203, 75308,
    14359, 14378, 167570, 207149, 123263, 238639, 194609, 171706, 81002, 173821, 131820, 48672,
    239467, 104511, 98487, 80558, 6022, 33059, 219849, 236583, 49018, 212292, 179616, 104613,
    117262, 211796, 104659, 168785, 148755, 27584, 215904, 94679, 67636, 186512, 113577, 98620,
    193994, 238801, 169845, 239485, 191531, 211999, 72249, 107571, 212009, 132828, 212057, 104971,
    186706, 236493, 37770, 76005, 216987, 49216, 124165, 70178, 141607, 105089, 239489, 133285,
    239251, 162637, 162653, 223316, 57883, 202736, 150419, 154368, 220515, 144948, 215626, 105330,
    37856, 227906, 111843, 233792, 126571, 223977, 124314, 67800, 67820, 182866, 220189, 89268,
    41883, 239517, 183530, 206216, 95654, 128531, 176393, 58659, 214236, 192091, 154472, 89421,
    22023, 200806, 154501, 238301, 147318, 50019, 158376, 58916, 84248, 218934, 76787, 95754]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [22216, 67953, 100714, 22349, 63757, 95801, 24000, 6868, 25091, 59228, 149855, 124842, 22444,
    78193, 22603, 167182, 212463, 105812, 22733, 22466, 79468, 17011, 7253, 503, 34006, 41130,
    8433, 24108, 38555, 167855, 59480, 118675, 66269, 26371, 107186, 167743, 1782, 72445, 117571,
    189853, 65894, 91417, 43450, 42235, 120769, 118429, 99324, 236654, 8045, 44667, 91745, 97974,
    24183, 60217, 188651, 45189, 8400, 33723, 40475, 134429, 27971, 1120, 96155, 71206, 64443,
    45978, 100172, 118268, 17983, 45135, 18917, 22752, 169980, 200081, 138095, 138353, 129447,
    18576, 164450, 52482, 164465, 35023, 61061, 102444, 92439, 47123, 168007, 136925, 4066, 35230,
    24300, 87414, 184647, 18414, 91885, 198074, 184495, 100445, 180812, 73155, 2076, 98192, 2913,
    100773, 176479, 198745, 102501, 9293, 85700, 81630, 30005, 136864, 10068, 175210, 32582,
    99580, 3789, 121483, 52850, 130330, 159031, 52944, 66496, 160478, 157457, 114210, 127149,
    42106, 125405, 140390, 29174, 77178, 127551, 28922, 225213, 52451, 45357, 167934, 176440,
    81591, 96544, 198897, 84729, 182284, 28220, 33825, 204078, 147680, 183803, 11259, 212515,
    97660, 216901, 10168, 99631, 127640, 46299, 176750, 19376, 200211, 10417, 41544, 195077,
    74337, 26918, 10638, 26940, 121644, 176681, 47639, 112438, 201814, 80196, 146892, 216122,
    178725, 177431, 207831, 195992, 212572, 168559, 239524, 43025, 137120, 228464, 115015, 139327,
    56499, 64800, 176069, 30437, 28867, 116963, 212604, 37298, 171682, 5654, 162618, 212645,
    56644, 174785, 239539, 104535, 212659, 199541, 168769, 43233, 117284, 239556, 6297, 119152,
    216157, 236301, 132675, 70087, 233718, 238029, 111621, 15533, 117474, 43356, 226403, 238125,
    174223, 239575, 15933, 236318, 97777, 239593, 239144, 239612, 158874, 141177, 85613, 70243,
    50140, 50172, 85661]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [40415, 27934, 187320, 63838, 114, 30859, 310, 221325, 149, 81340, 187740, 174494, 80676, 445,
    282, 65827, 41363, 33998, 107661, 124884, 105875, 137744, 51097, 696, 7357, 179848, 25502,
    52050, 28570, 59981, 125105, 172750, 233214, 146805, 175030, 66456, 22656, 135899, 45100,
    112342, 60293, 118435, 125013, 59731, 118707, 42457, 40041, 26547, 34833, 212412, 54404,
    184580, 96409, 1364, 1278, 238656, 91605, 167292, 41179, 99376, 203696, 134239, 46435, 121882,
    122300, 152163, 174665, 198359, 46073, 130209, 66534, 96873, 176300, 100555, 10697, 129781,
    212803, 183620, 143495, 37109, 5574, 62738, 72100, 153921, 212922, 196646, 186987]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [118208, 68772, 39776, 114, 310, 30859, 187740, 6971, 445, 65831, 31773, 68824, 220, 41055,
    41363, 162938, 107661, 25502, 108836, 216256, 105875, 170026, 7357, 84353, 227378, 168401,
    7965, 22916, 34543, 112342, 72899, 179848, 84349, 172750, 169333, 63966, 125013, 157437,
    22657, 33998, 164017, 86078, 96409, 60293, 167292, 91890, 26547, 54404, 225293, 52378, 84779,
    119193, 164190, 45035, 45100, 50855, 96229, 100410, 68020, 175263, 201846, 99376, 118707,
    203696, 140340, 46435, 121882, 108623, 81530, 214404, 71489, 172954, 10144, 68153, 96873,
    176300, 79493, 41559, 43861, 39972, 183620, 175176, 168870, 111007, 211599, 104158, 173320,
    223249, 191793, 135670, 238203]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [167724, 16801, 118208, 114, 39776, 27934, 221325, 63838, 65827, 30859, 41055, 22656, 227378,
    108836, 8367, 233214, 105875, 65942, 73088, 1346, 7357, 120624, 172750, 22413, 170026, 22916,
    34543, 84349, 151017, 26547, 108623, 174665, 20241, 106051, 225293, 67025, 164190, 45035,
    7220, 60293, 66019, 72899, 68020, 188312, 26422, 99376, 46435, 182250, 193688, 106626, 84488,
    215963, 11281, 185383, 115744, 89951, 176300, 79493, 186142, 168870, 236340, 169259, 223263,
    169885]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [167724, 16818, 72354, 27934, 187320, 221325, 44442, 63838, 22413, 22656, 174494, 227378,
    170026, 41055, 108836, 31773, 28570, 1346, 72452, 179846, 105875, 114915, 302, 167830, 107661,
    137671, 172750, 167308, 198286, 73778, 51097, 164017, 68020, 233214, 154614, 23017, 118707,
    2245, 174665, 198359, 184580, 7639, 125107, 38726, 7228, 60293, 1278, 1285, 66019, 25706,
    151017, 175030, 26422, 71429, 170274, 42457, 176821, 45829, 19733, 214404, 66456, 86729,
    157312, 11281, 20241, 41489, 130204, 3433, 82444, 11548, 53251, 89951, 176300, 212755, 239630,
    215256, 5281, 199314, 186142, 215303, 116787, 37109, 166252, 166303, 224358, 239647, 16466]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [16801, 22216, 67953, 63757, 118208, 39776, 22349, 68772, 100714, 30859, 24002, 114, 68791,
    124842, 149855, 7087, 212463, 41055, 31773, 22466, 65827, 135883, 22603, 68824, 24108, 17011,
    503, 79468, 7357, 227378, 170026, 118674, 63966, 73088, 8433, 216256, 42235, 1782, 45033,
    120769, 188651, 72899, 108836, 65894, 162938, 42359, 91417, 183219, 7965, 41122, 84459, 86168,
    167292, 97974, 120676, 167743, 134429, 27971, 96229, 197502, 91605, 64159, 201846, 164190,
    22916, 86078, 50855, 96409, 172750, 157437, 4066, 35230, 100172, 34543, 112342, 100414, 18414,
    84349, 68020, 60406, 91885, 91890, 45357, 46435, 53497, 138095, 176479, 129447, 26547, 108623,
    10170, 20241, 185383, 159031, 225293, 125724, 79493, 41559, 84779, 60217, 164017, 45100,
    31359, 99376, 184495, 174013, 150514, 106626, 167936, 35023, 11281, 99631, 108981, 28983,
    52850, 224162, 187857, 101249, 41544, 61190, 195079, 152095, 122083, 82496, 183590, 176300,
    42106, 121644, 88019, 47639, 125385, 93088, 140390, 207833, 160905, 168870, 110816, 43025,
    21244, 137120, 182660, 136160, 153324, 56499, 239228, 239659, 176071, 37294, 211599, 37298,
    123534, 173320, 112750, 111449, 43233, 236340, 169259, 223249, 239670, 111621, 15533, 230235,
    236318, 239612, 169885]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [197474, 95793, 445, 6868, 70691, 65814, 22444, 22657, 28424, 6971, 220, 167182, 26371, 22497,
    105812, 118429, 8367, 107186, 51405, 8400, 42586, 164450, 119193, 68809, 175263, 212340,
    10854, 167934, 183674, 176440, 84488, 215963, 52944, 96873, 134813, 52378, 43861, 109505,
    175176, 239689, 139327, 28867, 166329, 119152, 216157, 132683, 239593]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [39815, 77895, 197474, 95793, 22481, 188287, 63838, 64964, 65814, 70691, 22444, 220, 26371,
    84600, 27934, 22497, 105812, 66130, 118429, 107186, 41160, 113627, 120791, 18006, 8400, 52979,
    65000, 76893, 6971, 119193, 189715, 68809, 184580, 18073, 8367, 51405, 212340, 183674, 140439,
    106724, 106051, 96873, 10317, 217415, 134813, 35626, 130129, 109505, 66637, 234987, 28867,
    166329, 139596]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [39815, 77895, 197474, 22481, 63838, 167182, 227117, 27934, 6971, 70691, 22497, 105875, 22413,
    169959, 43532, 65000, 65942, 66130, 84600, 18077, 120624, 33708, 106051, 52979, 119193, 68809,
    120791, 51405, 29959, 198797, 66727, 214795, 32418, 73993, 52944, 10317, 134813, 106026,
    109505, 66637, 110773, 234987, 43116, 239689, 75805, 166329, 119152, 167614, 113702, 63399,
    239705]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [167724, 77895, 6868, 27934, 22444, 227117, 167182, 105875, 22413, 63838, 38559, 65000, 65942,
    26371, 1346, 107186, 169959, 118429, 18389, 8367, 52482, 106051, 52979, 120791, 22752, 18077,
    120624, 29959, 183674, 164450, 52944, 10317, 200211, 234103, 89951, 106026, 186142, 42997,
    234987, 43116, 239689, 139327, 119152, 140865]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16801, 167724, 63757, 22216, 67953, 100714, 118212, 39776, 22349, 68772, 77895, 221325, 30859,
    68791, 40869, 63838, 85832, 180707, 27934, 22413, 41055, 169959, 167182, 38559, 65000, 7357,
    227117, 168927, 108836, 170026, 66130, 33708, 25637, 99324, 227378, 183219, 65942, 50556,
    105875, 31773, 167743, 17322, 25524, 79458, 34150, 207355, 84600, 84451, 68020, 65894, 164190,
    120791, 27971, 86168, 84349, 172750, 167292, 198797, 99470, 122062, 7965, 41122, 22916, 50855,
    1346, 96054, 72899, 107214, 174013, 150514, 198745, 121930, 10168, 20241, 106051, 185383,
    125724, 52979, 61899, 67025, 26301, 109452, 79493, 29174, 180761, 164017, 45035, 18077, 29959,
    77196, 81182, 78920, 182250, 142099, 106626, 212515, 101225, 11285, 41489, 28983, 26221,
    175313, 234862, 224162, 61771, 61171, 10317, 52326, 115744, 41544, 198916, 164872, 221378,
    195079, 122083, 12025, 234103, 89951, 82496, 183590, 106018, 176300, 28607, 239712, 21019,
    207833, 93764, 239730, 143707, 153178, 110773, 168870, 207921, 42997, 234511, 234987, 223042,
    169994, 171576, 111449, 166303, 148780, 75805, 236475, 166372, 68522, 119152, 111529, 236340,
    223249, 239745, 75849, 21586, 236318, 239766, 196713, 169885]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [6868, 24002, 44442, 24108, 17011, 86153, 42235, 59615, 124842, 7087, 7280, 233214, 22466,
    138095, 108623, 159031, 134429, 188651, 22752, 18414, 66727, 184495, 26547, 52482, 174665,
    99631, 200209, 42106, 160905, 70087, 239612]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [24002, 126874, 22481, 24108, 65827, 17010, 42235, 59613, 63966, 70691, 124842, 7087, 7288,
    87923, 28473, 216256, 53497, 138095, 108623, 22466, 1782, 96409, 96229, 18414, 118674, 66727,
    184495, 32418, 26547, 99631, 160905, 166321, 239790, 239612]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [6868, 44442, 17010, 24108, 183703, 76893, 192215, 86153, 59613, 7087, 28473, 7280, 118674,
    22466, 233214, 79934, 108623, 87923, 200209, 22483, 40331, 7485, 22752, 18414, 66727, 184495,
    32422, 26547, 52482, 184773, 200964, 99631, 3898, 42106, 166321, 239795, 70087, 239612]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [63741, 6868, 28886, 44442, 31922, 192215, 86153, 42235, 59613, 76893, 124842, 28473, 87923,
    79685, 7485, 233214, 188312, 42106, 22466, 134429, 19573, 41005, 78635, 66727, 32422, 52482,
    26800, 3898, 82444, 200209, 239795, 70087, 239612]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [167724, 72354, 22216, 100714, 118208, 95801, 24000, 63838, 27934, 44442, 180707, 221325, 78193,
    22413, 124842, 22656, 6868, 107140, 44364, 86153, 59228, 38559, 31773, 22733, 44292, 41055,
    79468, 167182, 227378, 118675, 59615, 91812, 65894, 72452, 84353, 233214, 167830, 179846,
    99324, 108836, 105875, 91417, 42235, 65942, 68020, 188312, 198286, 170026, 38522, 118268,
    7253, 97974, 175856, 40544, 28562, 60217, 164017, 41142, 1346, 86168, 23017, 40475, 159016,
    175280, 164190, 120791, 151017, 10854, 164512, 176821, 136825, 52482, 46031, 92439, 53251,
    29174, 100172, 72445, 45135, 27971, 118429, 184647, 18917, 7220, 22752, 60407, 1965, 71429,
    113202, 198745, 85700, 121930, 174665, 198359, 173768, 61061, 198897, 84729, 97660, 96350,
    20241, 41293, 106051, 185383, 159031, 52944, 19376, 157461, 26301, 198916, 74337, 127149,
    42106, 134429, 1782, 86078, 18321, 120769, 50855, 91807, 38726, 60293, 66019, 96054, 26422,
    138306, 170274, 19733, 108038, 176479, 18576, 81591, 167936, 101724, 219189, 86453, 8975,
    35337, 185133, 120020, 176284, 28220, 102444, 211280, 10144, 11259, 32582, 212515, 216901,
    10168, 11281, 99580, 3789, 127640, 41489, 141969, 125724, 142220, 115744, 70447, 182479,
    195077, 89951, 134630, 82496, 176300, 159271, 239630, 215256, 21019, 199314, 186142, 93764,
    158740, 32861, 234200, 157140, 175166, 224593, 211524, 169994, 236871, 176069, 165988, 173855,
    166303, 214706, 119152, 236340, 68934, 236301, 233636, 168225, 139632, 70087, 154357, 166590,
    105228, 166614, 182012, 15933, 239647, 239811, 239837, 234458, 236318, 16466, 166913, 231666,
    105682]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [59099, 16818, 50, 22349, 168895, 8433, 79685, 189853, 22444, 23209, 112936, 167743, 86059,
    25914, 42457, 164504, 172994, 18746, 31088, 302, 125107, 25706, 175032, 198074, 81182, 35327,
    138095, 35023, 2338, 66456, 86729, 142188, 82444, 200209, 41544, 221378, 87452, 234125, 26918,
    231938, 215303, 107917, 172348]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16801, 16818, 39776, 67953, 22349, 63757, 77895, 85832, 7357, 17011, 68791, 169959, 8433,
    22466, 24108, 34150, 30859, 22444, 164262, 167743, 22916, 72899, 84349, 8045, 73782, 52979,
    67025, 45035, 18414, 172750, 184495, 138095, 102501, 99631, 200209, 41544, 185246, 221378,
    109452, 183590, 79493, 207833, 168870, 234987, 223263, 239593]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [16801, 39776, 63757, 76893, 78322, 168895, 66130, 50501, 169959, 7357, 40869, 8432, 31922,
    85832, 23209, 22306, 164262, 50556, 114915, 28886, 79685, 41122, 22916, 41005, 78635, 25706,
    50752, 198797, 52979, 167743, 45035, 81651, 65041, 18077, 34150, 44747, 157417, 121270,
    159108, 113603, 80865, 174711, 182326, 96873, 67025, 82444, 200209, 41544, 185246, 164872,
    221378, 109452, 54164, 87452, 234125, 79493, 42116, 169704, 168870, 234987, 223263, 234274,
    169885]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [59099, 16801, 169386, 50, 16818, 168895, 78320, 169959, 17415, 76893, 8432, 22444, 107678,
    16966, 40869, 41005, 50752, 198797, 42457, 18746, 31088, 79685, 302, 22935, 25706, 25914,
    7510, 41027, 35327, 113349, 80853, 52979, 26271, 67025, 82444, 200209, 172994, 11587, 54164,
    87452, 234125, 224744]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [59099, 167724, 22246, 24000, 29131, 63838, 141099, 107140, 22444, 91506, 22656, 50432, 80691,
    95949, 44214, 31428, 65785, 78193, 38522, 72382, 25115, 193035, 78320, 38555, 96138, 50622,
    118230, 34282, 65352, 193220, 135917, 7270, 99324, 175797, 176592, 175030, 154614, 17509,
    69001, 179944, 31938, 33654, 170097, 34445, 174494, 96003, 86059, 18397, 17638, 23017, 40475,
    136257, 23209, 25742, 175856, 999, 184580, 28570, 25706, 137810, 18261, 236654, 167308,
    188312, 29174, 41219, 51097, 18321, 120769, 45189, 198286, 51041, 50855, 168803, 118425,
    41240, 112368, 98160, 81482, 7228, 96054, 42426, 192270, 917, 979, 18917, 60293, 1386, 17854,
    1782, 167261, 1346, 18178, 7639, 86477, 18379, 1278, 19022, 213205, 136616, 175928, 45748,
    115227, 174013, 52090, 164465, 138378, 121364, 84694, 51578, 92339, 30005, 134520, 101031,
    10965, 81813, 66873, 115380, 174554, 53735, 66456, 238679, 175210, 81868, 114560, 190089,
    211189, 70415, 183803, 11259, 100523, 96873, 69339, 179561, 1409, 89748, 61349, 1458, 1872,
    79575, 125217, 61386, 29957, 198074, 101704, 66719, 8760, 28922, 159016, 212129, 34639, 71429,
    42457, 134239, 51526, 174288, 35327, 45829, 138072, 176479, 102233, 195393, 122304, 86322,
    134673, 183536, 174665, 109078, 98277, 73551, 84567, 45583, 152002, 32172, 152139, 178418,
    233921, 201152, 146529, 52222, 112484, 138446, 147934, 164762, 11087, 54368, 2338, 78111,
    82299, 217450, 53755, 86729, 77392, 134605, 214826, 43720, 61771, 113449, 11445, 142203,
    53083, 87952, 34908, 142231, 107358, 10434, 11548, 198916, 113242, 60647, 112413, 122102,
    10553, 74337, 127149, 102611, 10638, 100816, 26940, 187907, 102331, 78423, 8739, 9077, 26422,
    225213, 137566, 150541, 183674, 174639, 19154, 92109, 45844, 179491, 19724, 140432, 129447,
    163734, 81591, 81614, 198359, 105855, 32156, 76960, 87717, 70881, 170725, 19956, 47408, 97639,
    46946, 64511, 146975, 3433, 3447, 217383, 3966, 91010, 238990, 82444, 137925, 126914, 184328,
    18746, 35608, 19499, 82496, 114256, 127551, 98230, 52569, 20008, 86671, 28220, 43738, 108561,
    60636, 88320, 218689, 213305, 239848, 147336, 115919, 165114, 165134, 228263, 103254, 213350,
    239864, 130491, 74594, 79147, 211010, 214874, 114656, 239886, 199053, 170960, 103419, 69726,
    202148, 225786, 29291, 36242, 91106, 177218, 90351, 215013, 194894, 235690, 239902, 110373,
    13744, 171334, 32799, 139145, 237128, 107847, 96979, 213612, 131189, 235986, 213621, 219649,
    194180, 213642, 213654, 158684, 239910, 137092, 213669, 236024, 110573, 62619, 183390, 226670,
    225921, 236056, 213689, 213701, 188106, 188596, 239355, 239921, 216444, 5241, 103987, 169733,
    143770, 215303, 14105, 211499, 237830, 239945, 159685, 171555, 239957, 239979, 161036, 181609,
    211552, 223042, 171576, 131646, 176580, 213728, 176069, 131723, 236893, 79410, 131840, 201195,
    194141, 233942, 75451, 150668, 137169, 177622, 111276, 177679, 239986, 80417, 155184, 150702,
    206919, 213781, 132022, 112645, 177769, 188269, 63021, 234568, 132206, 177805, 171868, 213823,
    132261, 197661, 41656, 5967, 183979, 27563, 106971, 223963, 240005, 107005, 119152, 108480,
    198456, 57146, 169929, 240027, 193992, 238817, 184374, 41732, 206737, 70070, 240040, 94941,
    144699, 104977, 213893, 226089, 148802, 240052, 27724, 67714, 29116, 240079, 99192, 213964,
    155649, 133159, 174202, 240091, 95221, 213996, 105144, 214015, 214062, 230929, 178011, 238955,
    238588, 238368, 223339, 105233, 176150, 220827]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [162669, 172348, 15923, 133438, 58002, 214109, 186962, 159696, 95491, 233875, 38088, 98739,
    215727, 175000, 112168, 89325, 16466, 240097, 149051, 140139, 63594, 214211, 240115, 166903,
    166960, 214236, 141059, 76593, 240139, 214271]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 6860, 16818, 50, 95801, 33547, 44125, 38500, 146642, 187320, 302, 59185, 28393, 16966,
    167732, 6936, 43434, 80676, 86153, 22463, 124856, 344, 179148, 7357, 670, 86015, 31806,
    151801, 91745, 200867, 34350, 59553, 51238, 69112, 180761, 28485, 237578, 125013, 33723,
    25914, 100762, 179113, 43575, 45251, 696, 66060, 41179, 25555, 897, 164135, 162267, 41373,
    120655, 25400, 17786, 34221, 18196, 65942, 60217, 25378, 86194, 173984, 25720, 44714, 41027,
    138353, 42644, 52285, 164894, 88217, 77418, 101972, 134421, 44929, 29529, 113180, 1334, 90707,
    34449, 169980, 64362, 180547, 113373, 92143, 155480, 170274, 129524, 2254, 80835, 45790,
    99370, 66373, 125318, 61509, 69460, 170382, 225638, 19266, 84944, 214415, 184287, 109276,
    89910, 138466, 10068, 138504, 82331, 26197, 118732, 26271, 61809, 174089, 125733, 28590,
    35178, 129732, 54553, 151956, 93029, 66269, 18026, 200697, 965, 96409, 168816, 169471, 8998,
    206486, 121771, 170260, 218596, 119976, 9663, 77158, 51502, 180113, 9672, 147446, 71240,
    80798, 1948, 198790, 99353, 192488, 172854, 9149, 112399, 8820, 121240, 162953, 52022, 64404,
    43537, 42600, 150518, 34744, 125286, 102398, 96155, 193686, 121895, 42631, 195345, 42253,
    52181, 85700, 46694, 46073, 183244, 121439, 87859, 64486, 3207, 47503, 192431, 96328, 107784,
    175884, 187451, 224387, 182455, 211006, 170557, 40796, 194801, 53251, 89951, 26918, 134829,
    99530, 82071, 116015, 240151, 235319, 85777, 237204, 214972, 36262, 135108, 110093, 215074,
    209441, 165815, 209229, 116787, 67408, 237869, 37109, 94051, 214512, 238701, 217202, 14868,
    240173, 240191, 174803, 194672, 80578, 144439, 126321, 232806, 240206, 194589, 195269, 202644,
    15381, 172111, 140914, 135641, 154357, 162652, 238125, 197676, 175475, 76240, 189496, 189044,
    238161, 30716, 215690, 38030, 215740, 238879, 124422, 154448, 240211, 231687, 187156, 105719,
    240239, 91333]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [79441, 63757, 63741, 72352, 30879, 59133, 237, 172735, 447, 59228, 44596, 78279, 70637, 50844,
    28173, 76873, 81167, 31261, 163982, 118289, 60033, 72899, 95878, 7847, 134172, 193557, 212412,
    183220, 17599, 91869, 33770, 120806, 194037, 79788, 173737, 53567, 160373, 174461, 34790,
    198212, 114419, 26677, 84989, 170636, 4707, 12895, 130837, 107892, 117425, 226154, 215564]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [79441, 63757, 72352, 237, 70312, 42006, 59228, 44596, 6868, 28173, 26371, 31261, 76873, 118289,
    72737, 127127, 41122, 184227, 167182, 84503, 120806, 34477, 98925, 212412, 3113, 47010,
    160478, 105982, 173004, 121538, 50415, 97838, 95972, 64074, 59981, 193590, 17599, 91869, 1144,
    18414, 81665, 8510, 141879, 1965, 68363, 136092, 53567, 32046, 174461, 34790, 128937, 198212,
    183167, 26677, 93224, 105904, 32582, 4707, 130837, 239524, 191077, 5478, 108722, 123917,
    238135, 215564]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [31744, 27934, 40523, 168895, 70312, 447, 322, 127415, 158479, 7159, 22683, 31215, 156716,
    22306, 167182, 127127, 22413, 70637, 183030, 95972, 23155, 26371, 84503, 22935, 84600, 125107,
    66019, 30956, 9819, 35487, 87452, 170636, 97838, 100172, 41142, 7806, 170067, 7995, 7847,
    175836, 98925, 200710, 1965, 107233, 1677, 193481, 154636, 142286, 45993, 170342, 32046,
    189976, 128937, 8638, 34827, 10063, 84989, 69222, 93224, 160478, 61900, 121546, 216281,
    175958, 10513, 229469, 191077, 139288, 163187, 233966, 113682, 58710]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [31744, 30879, 63741, 70597, 163662, 322, 40523, 168895, 158479, 7159, 127415, 163982, 447,
    50844, 22683, 51379, 81167, 31474, 22306, 22413, 31215, 78279, 70637, 22935, 66019, 33770,
    120806, 174461, 9819, 127180, 87452, 170636, 97838, 118289, 183030, 95972, 23155, 100172,
    41142, 44959, 7806, 98989, 1144, 7847, 206416, 68363, 108934, 79788, 174643, 45993, 198212,
    34827, 189987, 84989, 102841, 69222, 52764, 35487, 47010, 101855, 121546, 10448, 216281,
    175958, 10513, 137120, 191077, 139288, 5951, 37692, 113682, 16543, 182182]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [16, 31744, 63757, 63800, 27934, 100714, 50, 95801, 22216, 187320, 70312, 6868, 50415, 29349,
    33557, 70610, 28393, 59228, 22717, 64057, 31903, 33626, 146652, 107661, 302, 7357, 167182,
    124856, 72452, 80676, 16966, 100383, 465, 203965, 162267, 105875, 91745, 118268, 98925, 18026,
    26371, 125013, 25914, 41373, 33723, 23155, 1334, 81448, 41017, 41027, 81489, 169980, 118707,
    99419, 138353, 164450, 240242, 100172, 60217, 86194, 45135, 25555, 96409, 189734, 125064,
    80798, 200710, 107233, 170274, 172876, 52050, 193481, 40041, 66373, 45978, 198745, 225638,
    9819, 26755, 54496, 125771, 195077, 35178, 134429, 42235, 65314, 25400, 72445, 168816, 22752,
    23039, 1965, 1669, 121882, 142099, 121000, 125286, 1740, 60994, 18576, 96155, 53567, 195345,
    32046, 81630, 137477, 200179, 46073, 183244, 8975, 121439, 212412, 183167, 84729, 64486,
    10063, 93224, 33825, 137438, 32566, 32582, 114594, 160478, 121546, 26301, 221378, 182479,
    175973, 26918, 93029, 204424, 228379, 55980, 239524, 113746, 191077, 37109, 163187, 62685,
    64800, 165988, 161221, 163236, 6264, 182761, 194589, 239485, 139632, 70087, 27618, 214645,
    162653, 238125, 173526, 218177, 58444, 215740, 58452, 58511]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [16818, 72352, 38500, 445, 33547, 6936, 22463, 86153, 198049, 8041, 59185, 108793, 31804, 344,
    696, 59410, 43434, 41130, 200867, 100762, 151801, 180761, 17749, 25720, 136074, 41179, 141879,
    64404, 134556, 89910, 52285, 64964, 22466, 59981, 107673, 193590, 29529, 897, 18414, 169471,
    198790, 175280, 9151, 68363, 138306, 162953, 43537, 121895, 61509, 34833, 120073, 175884,
    136667, 115722, 26271, 142188, 156627, 89951, 151956, 100555, 217236, 102030, 157881, 212530,
    67408, 233501, 169994, 202644, 148863, 189496, 38030]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [72352, 310, 22349, 67953, 91503, 445, 360, 24108, 6936, 22463, 41130, 8041, 137398, 22795,
    33998, 344, 43434, 64074, 7288, 136074, 59981, 696, 117571, 41179, 220, 22466, 59410, 184647,
    233214, 129422, 68363, 164955, 134556, 64964, 100153, 193590, 45100, 72912, 1120, 7253, 96229,
    18414, 59731, 141879, 198790, 28762, 138306, 121210, 122300, 43537, 79952, 34833, 183289,
    136667, 102444, 71637, 100555, 240262, 182601, 217256, 79363, 116963, 240274, 132820, 212057,
    212922, 104971, 154382]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [6860, 72352, 16818, 6984, 445, 91503, 24108, 360, 86145, 22349, 137398, 64950, 22795, 173678,
    151801, 72912, 65894, 41074, 129422, 59410, 59981, 184647, 1285, 233214, 198790, 125136,
    20279, 22466, 8433, 1111, 100153, 125107, 25722, 45401, 176821, 19733, 164955, 134556, 26271,
    142188, 71637, 53251, 89951, 176300, 100555, 116787, 94051, 135404, 132828, 154357]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [6860, 16818, 38500, 445, 91503, 168895, 6936, 86153, 44125, 670, 64950, 22463, 28485, 151801,
    22413, 59410, 43434, 18196, 95972, 137837, 168415, 41074, 344, 897, 184647, 34350, 41179,
    125136, 35487, 170636, 77418, 64074, 44929, 125107, 29529, 7847, 25720, 100762, 233214, 44714,
    169471, 198790, 175280, 60897, 64404, 43537, 45401, 154636, 71256, 193686, 137866, 136305,
    79952, 214415, 89910, 82331, 118732, 26271, 175958, 40796, 53251, 89951, 229469, 116787,
    67408, 169994, 94051, 14868, 80578, 126321, 202644, 132828, 154357, 33348, 38030]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30, 31744, 6860, 16818, 63800, 100714, 50, 27934, 95801, 22216, 70618, 91503, 70312, 168895,
    170026, 29349, 6984, 25152, 16966, 28393, 86153, 31903, 6868, 33626, 302, 146652, 79685,
    17415, 17285, 167182, 65000, 64950, 59228, 24206, 31773, 100383, 151801, 91745, 22413, 64057,
    72912, 7510, 168415, 98925, 41074, 158479, 38565, 25914, 34350, 86168, 25722, 162267, 91812,
    89727, 118268, 125107, 175836, 41027, 18196, 200697, 22935, 25402, 41005, 184647, 81651, 1285,
    66019, 137837, 41017, 80798, 170284, 45401, 176821, 108038, 193686, 52482, 189976, 81630,
    121946, 79952, 170362, 9819, 35487, 98212, 172994, 175958, 53251, 170636, 95972, 23155, 18026,
    42235, 100172, 8432, 41142, 120789, 72445, 45135, 25555, 125064, 22752, 233214, 184881,
    175280, 107233, 194052, 60897, 142099, 170327, 18576, 198745, 32046, 137866, 85700, 40682,
    170409, 164955, 61679, 64486, 102811, 84989, 35471, 175884, 69222, 93224, 137436, 32566,
    26755, 26271, 61968, 100876, 182479, 78875, 87452, 195077, 89951, 99534, 87474, 207943,
    116787, 43129, 5478, 234219, 169994, 227128, 37109, 94051, 169760, 163187, 62685, 224748,
    165988, 63066, 80578, 68934, 236301, 233636, 139632, 132828, 154357, 124475, 234057]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [169386, 33557, 38500, 22717, 447, 80676, 465, 233159, 59410, 84600, 897, 1334, 41373, 136825,
    125136, 22463, 134421, 60217, 44929, 86194, 7806, 96409, 189734, 168816, 125013, 33723, 30956,
    169980, 118707, 113363, 198790, 154636, 60994, 66373, 136305, 137477, 225638, 46073, 82331,
    11587, 40796, 115662, 35178, 134626, 77418, 26918, 67408, 14868, 140914, 146409, 240211,
    58710]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [72354, 33557, 187320, 22717, 173678, 22795, 97623, 29370, 50415, 80676, 360, 8169, 22466, 465,
    59410, 64404, 136825, 173768, 60217, 1111, 65894, 169980, 40544, 113363, 71256, 137477,
    134556, 20279, 142220, 134630, 26918, 176300, 175166, 236412, 99950, 211572, 239432, 168225,
    112069, 176393]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [33944, 169386, 72354, 22717, 29370, 50752, 22795, 360, 34176, 50415, 50420, 112936, 97623,
    59410, 107678, 8169, 65942, 38603, 164017, 84600, 65055, 30956, 10854, 46031, 173768, 52979,
    20279, 61899, 142220, 159827, 11587, 134630, 176300, 175166, 211568, 236871, 112069, 176393,
    156262, 176193]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [169386, 38500, 31215, 80676, 50752, 44414, 34176, 22306, 44292, 78279, 22463, 360, 86194,
    22683, 50420, 174443, 41373, 173768, 7806, 84600, 173984, 27971, 96409, 65055, 8169, 33723,
    30956, 113363, 26468, 80853, 60994, 137477, 46073, 52764, 130230, 10388, 11597, 115662, 77418,
    239432, 14868, 174794, 168225, 233971, 174236, 200606, 223448, 146409, 240211]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [31744, 6860, 169386, 16818, 30879, 50, 44169, 77944, 31270, 17152, 6868, 79685, 38500, 25152,
    188727, 50368, 28393, 16966, 40523, 70312, 168895, 65000, 167732, 102068, 22683, 80676, 302,
    146642, 86153, 22306, 17285, 158452, 78279, 31215, 322, 7159, 17415, 44448, 447, 59224,
    100762, 234025, 151801, 101687, 95838, 22699, 164135, 25475, 60081, 91745, 233159, 158479,
    70637, 22935, 79706, 64057, 22463, 18196, 18026, 34350, 50939, 137772, 41074, 22413, 7510,
    41373, 32005, 64950, 97838, 95972, 44929, 86194, 25400, 84600, 25914, 7995, 65029, 33723,
    9819, 23155, 41005, 120789, 91812, 173692, 30956, 170284, 69460, 88217, 71044, 7806, 60264,
    173984, 897, 113180, 7485, 1285, 66019, 72773, 175836, 41027, 89727, 113373, 198790, 107233,
    192349, 138019, 127833, 45905, 193686, 206507, 170342, 125136, 61509, 136305, 81630, 8638,
    225638, 170409, 198236, 198894, 214415, 84989, 138504, 35487, 11597, 87452, 175958, 53251,
    170636, 180761, 101972, 25439, 183030, 200697, 65942, 100172, 40320, 118268, 68429, 965,
    66278, 41142, 167320, 17786, 25555, 125107, 29529, 96409, 24538, 125066, 80798, 184881, 19043,
    2039, 24379, 1677, 121240, 80835, 147875, 189939, 38828, 129437, 99370, 66373, 45993, 32046,
    125318, 97587, 46054, 240288, 46073, 119889, 61574, 114487, 9933, 20088, 147890, 11035,
    109276, 194238, 64486, 107784, 154766, 82331, 69222, 52764, 137436, 98212, 26272, 121546,
    240242, 78875, 170559, 40796, 115662, 77418, 26918, 118897, 139106, 233388, 209411, 156819,
    97711, 165815, 137120, 153239, 37109, 94051, 139288, 163187, 165929, 171605, 233521, 165988,
    220443, 228535, 14868, 174803, 202603, 80578, 233966, 139632, 195293, 37692, 233971, 113682,
    173443, 132820, 172111, 99213, 240319, 49500, 87130, 140914, 154357, 189496, 240331, 124418,
    233890, 223448, 146409, 240211, 89403, 234009, 22052]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30, 63741, 163662, 59185, 25260, 44125, 70597, 127415, 50844, 81167, 17134, 344, 137837,
    162267, 51379, 31474, 60217, 25378, 120806, 41179, 164894, 129732, 124856, 44412, 43434,
    134421, 60177, 34577, 1334, 90707, 168816, 1144, 60171, 206416, 155480, 26468, 42631, 85700,
    34827, 179440, 114417, 86704, 136652, 61809, 149451, 28590, 127180, 194801, 214512, 15381,
    76240, 187156, 240349]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [30, 100714, 31903, 25260, 44125, 163662, 27934, 127415, 95801, 17134, 344, 100383, 168415,
    38565, 137837, 162267, 43434, 60217, 25378, 93224, 167182, 170067, 1334, 184647, 168816,
    237578, 41179, 155480, 26468, 42631, 52181, 189976, 85700, 34827, 32566, 35178, 214512, 62685,
    15381]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [30, 22216, 100714, 31903, 25260, 163662, 27934, 50318, 44125, 170026, 100383, 29349, 140279,
    168415, 63800, 31773, 38565, 34577, 50420, 137837, 50844, 40544, 102530, 93224, 22233, 167182,
    6984, 184647, 65055, 174443, 120802, 162267, 176821, 189976, 34827, 170362, 32566, 157074,
    100876, 62685, 234057]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [63741, 163662, 44125, 27934, 25260, 25148, 17134, 170026, 34577, 31831, 140279, 168415, 81167,
    50420, 164087, 51011, 50844, 31482, 22233, 124856, 127415, 90707, 168816, 65055, 137837,
    40558, 99419, 42631, 102530, 68326, 44412, 60177, 70320, 184647, 174443, 120802, 31816,
    140322, 60171, 206416, 155480, 162953, 125563, 125311, 189976, 19844, 34827, 155848, 179440,
    40682, 68397, 77272, 86708, 157074, 127180, 214512, 181663, 206969, 63501, 214018, 187156]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo2.R02.PosY
