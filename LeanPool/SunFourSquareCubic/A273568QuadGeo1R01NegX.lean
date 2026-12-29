/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R01Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R01.NegX
/-- Packed bitset 0 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask0 : Nat := sunMask% [
  "g108/0866000ff40f1f751908f41ff9f533197f1d086ff908e41019f511f8ec88ffffff0c642f2a6424ff6",
  "622086c00ffffffaafc8affffff8efec806f4f05ff51706f41ff7f5f317ff1f4ef4f5g19/6fc8846f4f02f",
  "f404fff60807fc0026f6228ffe88ceff88002620ffffff1fb535f0243ff1353111ff3122f6f3802420ffff",
  "ff0226204fafaf0d2f242024f4ff7731646c6400a4208afeaac8afa8f02ff08066009f3f5580f69ff13791",
  "913f11802ff18fae8891f7b1802e01ffffffc42624a026f4ff6644ffffff80a600ffffffccafc8g114/006",
  "4041f3515446f5ff13d35ffffff0f24f540640411ff15082404f2fcfc04242fb0f424ff7715002c0426a62",
  "68afc8cc8efcc602f0fe8ef8a7f3f5fe22f3ff33f71ffffff602ff1ffffff71fff1ffffff6faf88f42f206",
  "22f0fff6f80646f4470af00eaff88f8ef884026510264131f35f1fffffff1351f91ff51ffffff003ff119f",
  "f1300f51fffac9904243f2024f5ff6611092c1790a4718afc99c8af99ffffff00741f1f351ff8acffff373",
  "f9dbf9f88acff0024ff91fd1f99bd9f42fc8ff4242f202f0fff660f00ac8f00a40fffffffd9bf9f0027f1f",
  "fffffff75f588acfff135f119bff18facff99bdf9b9fdf90024ff42aff804f4f02f24f4ff66f0002cf000a",
  "cf89bfdf9ffffff2e26a8e4648c3f359924249ff53599753f992424f9246fff37f59924f6ffeeac882624a",
  "f6424fcffee99f4ac8a2facc8g12/0f2e100f7f101f35118faf9fff3f911f7f91efecfd0f24109ffdb92f2",
  "6324fefdc0f24323f3515ff6610ffffff0fbc148ffcbffffffff0fff3cfefff7fbff3fffffff1bff77fbff",
  "360fff3f8aff2d1fff740aff2c2bfff44afff64fffeffeff240aff244eff3cffffee8affef0f701f0e401f",
  "ff519feaebff13511f9bf9df8fcf9f46445f1f719f02401f2feabf53531f02445ff6601f0ad21g13/8affd",
  "cfeecc8fec8f9ffff9cffc9ffffd99dffffdaffcf99ffdd99ffd998fec88efeeab8fecafbffeaefffe888f",
  "ec88cfef88affc98cfef88fafeff0fff5f1ffd7f06ff5ff7fd5f1bff7fffffff02fc4ff7fd5f8ffc4f4afd",
  "ff26ffef22fcfffffe4f22fe5f02fc4f8efceffaffef4f66f64f64f45f75576f645fff7d557f7f7f4f64f5",
  "4f6c545ff55d4f64544fecdc4f64746fff55ff6656ff6e7e4fec54dffddcffefdcf8aef8faeeaaffbf99fc",
  "af9ff9ff9ff9bf99faaff9f8ae88fbffbff9bf9bfeeedcfdefecf8aefcffef88fafe88f8ae88fafe88fcaf",
  "89f2262ff2666fffb733f2263ff33773f33fb3f626f3f22623f7f7f7f2a623f2aeabf6ff33f22627ff6663",
  "f2ae23ffe6e7fffeabfbbfab"]

/-- Packed bitset 1 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask1 : Nat := sunMask% [
  "g108/0866000ff40f1f751108f41ff97533197f15086ff108641019f511f8ec88ffffff0c642f2a6424ff6",
  "622086c00ffffffaafc8affffff8efec806f4f01ff51706f41ff7f5f317ff1f46f4f5g19/6fc8806f4f02f",
  "f404fff60007fc0026f6228ffe88ceff88002620ffffff1f3535f0243ff1353111ff3122f6f3002420ffff",
  "ff0226204fafaf052f242024f4ff7731646c6400a4208afeaac8afa8f02ff08066009f375580f61ff13711",
  "913f11802ff18fae8891f731802601ffffff842624a026f4ff6644ffffff80a600ffffffc8afc8g114/006",
  "4041f3515446f5ff13535ffffff0f24f500240411ff15002404f2fcfc04242f30f424ff7715002c0422a62",
  "68afc8cc8efcc602f0fe8ef8a7f3f5f622f3ff33f71ffffff602ff1ffffff71fff1ffffff6faf88f42f206",
  "22f0fff6f00646f4470af00eaff88f8ef880026510264131f35f1fffffff1351f11ff51ffffff003ff111f",
  "f1300f51fffac9904243f2024f5ff6611012c1710a4718afc99c8af99ffffff00741f1f351ff8acffff373",
  "f99bf9f88acff0024ff11f51f99bd9f42fc8ff4242f202f0fff660f002c0f00a40fffffffd9bf9f0027f1f",
  "fffffff75f588acfff135f1113ff18facff99bdf9b9fdf90024ff42aff804f4f02f24f4ff66f0002cf000a",
  "4f09bfdf9ffffff2626a824648c3f359924249ff53599353f992424f9242fff37f59924f6ff66ac882624a",
  "f2424fcff6699f42c8a2fa4c8g12/0f26100f7f101f35118faf9fff37111f3f11efecfd0f24109ffdb92f2",
  "6324fefdc0f24323f3515ff6610ffffff0fb4148ffcbffffffff0fff3cfefff7fbff3fffffff1bff77fbff",
  "360fff3f0aff251fff740aff242bfff44afff64fff6ffeff240aff240eff3cbfffee8affef0f701f06401f",
  "f3511faaebff13511f9bf9df8fcf9f46445f1f711f02401f2feabf53531f02445ff6601f02d21g13/8affd",
  "cfeecc8fec8f9ffff98ffc9ffffd99dffffdaffcf99ffdd99ffd998fec88efeeab8fecafbffeaefffe888f",
  "ec888fef88affc98cfef88fafeff0fff5f1ffd7f02ff5ff3fd5f13ff7fffffff02fc4ff3fd5f0ffc4f42fd",
  "ff26ff6f22fcfffffe4f22fe5f02fc4f8afceffaffef4f66f64f64f45f75576f645fff75557f7f774f64f5",
  "4f64545ff5554f64544fecdc4f64746fff55ff6656ff6e764fe454dffddcffefdcf8aef8faeeaaffbf99f8",
  "af9ff9bf9ff9bf99faaff9f8ae88fbffbff9bf9bfeeedcfdefecf8aefcffef88fafe88f8ae88fafe88f8af",
  "89f2262ff2666fff3733f2263ff33773f33f33f226f3f22623f7f777f22623f2aeabf6ff33f22627ff6663",
  "f22e23ffe667fffeabfbbfab"]

/-- Packed bitset 2 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask2 : Nat := sunMask% [
  "g109/eg15/bdg10/bfbfffffbg15/bg13/effffeg41/effff7ffffbf7fff7ffffffbffffbffffff7g22/bb",
  "fffff76fff7g29/bfeg27/bfffffbg37/eg23/cefffffaffbfffffffefffffffffdfdfffffffffdfffffdf",
  "fbg10/dg18/effffeg150/efffffffffdg35/dg13/eg28/cffffdeafffffeff7g11/dfffff7ffffffdffff",
  "fff7fff7g11/dg10/ddf6fff7ffff7g24/dg11/5ffff3g23/dg18/bg10/99g30/dfffddfbffbbffffff7g5",
  "3/6g11/6g36/7g59/6fffff6g41/effffeg11/7fffdffffffff7ffbff7fffbffffff7ffffdffffffeeff99",
  "g53/7fffffddg34/bffffff4g11/7g23/cg28/bfffffffbg11/7fff7g18/dg51/7g23/bfffffdffbg23/2f",
  "ffff7g35/affffdffffdffffbffffffbdfffdfffffbg24/bg46/dg19/dfffff7fff7fffffdg32/bg51/7ef",
  "fff7g10/5fffffddg18/dffffdg17/7g28/ddg11/dfbffbffffffdg10/dfffffdffbfffbg65/bfeff7ffff",
  "f7fffffbbg13/bffbffffff3g34/7g29/bb"]

/-- Packed bitset 3 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask3 : Nat := sunMask% [
  "g222/eg101/eg95/dffffffag227/eg88/cffffffbfffffeg431/effffeg11/7g18/7g166/cg222/ag544/"]

/-- Packed bitset 4 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask4 : Nat := sunMask% [
  "g250/bg36/7ffff7g59/bfffffbg306/dg35/dg107/dg17/7ffff7g36/7ffff7g53/bdg35/dffffbg281/b",
  "dg53/7fffffdg202/7g23/bg84/dffffbg17/bg198/7g59/7g41/dffffbffffffdg94/7g71/7g31/"]

/-- Packed bitset 5 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask5 : Nat := sunMask% [
  "g126/dg95/eg27/bg71/bfeg33/bg61/dg59/dg279/7g17/7g53/7g41/3g53/bg41/bfffffff7g215/eg11",
  "/7g15/bg91/dg41/4g35/cg123/7g113/bg115/7g95/eg15/7g197/7g29/bg41/7g29/bf"]

/-- Packed bitset 6 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask6 : Nat := sunMask% [
  "g139/bg87/7g29/7g29/7g181/bg185/eg45/dg49/bfffffeg51/dg47/dg11/5g59/dg35/dg115/7g107/e",
  "g35/7g15/dg65/7g133/7g107/bg23/2g41/ag231/7g41/dg17/7g29/dg11/dg103/eg39/7g66/"]

/-- Packed bitset 7 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask7 : Nat := sunMask% [
  "g113/0ffffffff7ff9fff5fffff5f3ff7ffffffff9fffffffff5f5g14/77ffff7dffff67f2g15/dfbg10/c",
  "afffff8fff7f7fff7fffff7f3ffff3ffff7f5g22/c8fff6f7fff66ffff719g15/e88g26/bfbfffbfbfffff",
  "bg39/bfffffffbg17/bg17/0fff3f5fffff9ffff79fff3f3fff3g12/7g16/b7ffff77ffff764g21/bfdg12",
  "4/dfdg21/dfdg11/dg15/dg13/dg23/dffff8fffffcaff7f5fff7f3fff7f7fffffffff7g14/5g10/8aff6f",
  "f6ff6f7fff7f91g20/ef88ffffd7ffff7bff77g10/77ffffff7g18/7g10/99ff66ffff66g24/99ffff99g1",
  "0/3ffff53ffffdg12/bffffdg11/dg12/bfff64ffffff6fff662g23/bffffff5g14/bfffff3ff5ffbfffff",
  "bg14/dg11/dfffff6ff26ffff66f4g17/dg10/adffffbcffff9bffff9fffffd9ffffbffffff9g11/dg10/8",
  "8g46/dfffff1cfff517ffff9fffff95fffffffffdfdg27/cfeffff7fffff9dg16/bg12/3g47/7g29/3g28/",
  "a1fffffbffff39ffbfbfff3f71g11/9g29/7ffafefffffb9g23/dffffcfffffbg10/dbfffffbg10/dg11/d",
  "g16/ecfffffeeffffe8g16/c9fffef8g11/5g23/7g47/5g39/757fff75fffffddfff7f7ffff5g11/5g11/d",
  "dffff5g10/775g16/ddfffffdffffffdfffffafffffdffbg11/bfffffbffdg26/effeffaeffffeff8g15/e",
  "f8ffaff9g14/bffbff3fffff37f7ff3fffff37g11/7f7ffffffffbffbffffffff3fffff77f3g17/bffbffb"]

/-- Packed bitset 8 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask8 : Nat := sunMask% [
  "g113/7g11/bg11/bg23/7g47/bg10/eefffffeg17/bffffbg36/7ffff6g23/b9g34/bfffffbg65/bg17/7f",
  "ffffdg11/dfffff7g71/dg126/dg35/dg53/dffffefffffeeffffdg36/dg17/6ffff7g29/9dfffff7ffff7",
  "g23/7g18/7g10/99g34/b9ffff9dg220/effffffeg52/99g53/eg101/7g47/7g58/eg113/bg17/bg71/bff",
  "fff9g11/7g23/7g101/dg77/dffffffdg11/dg83/9fffffdg17/bg83/bffffff"]

/-- Packed bitset 9 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask9 : Nat := sunMask% [
  "g113/cg11/dfff5fffffffbg21/7g22/7dfffff7f2g17/bg10/cefffff8g17/bg39/6fffff6ffffff99g16",
  "/99g80/bg43/afffffdg11/bfff7fffff3g29/b7g10/7f4g23/dg178/dg42/8fffffeaffffdg51/6fffff6",
  "fffffff99g22/99ffffdffffffbg52/dbfff6ffff6g25/9bffffd9g10/bffffdbffffdg17/dg41/62g23/b",
  "ffffffdg14/bfffffbffdffffffffbg41/6ff4g17/dg10/effffffeg52/99g46/dffffffcfffdg12/9g10/",
  "dg42/9dg107/3g28/affffffbfffff9ffbfffffbg55/b9g28/cfffffbg17/bg39/ecfffffefffffe8g16/d",
  "bfffff9g83/5g40/dfffff5fffffddfff7ffffffdg11/7g11/ddffff5g10/77dg16/ddg12/dfffffafffff",
  "dg50/efffffaeffffeff8g17/9ffbffdg14/bffbffbfffffbfffff7fffff3g12/7g10/bffbffffffff3fff",
  "ff77fbg20/bffb"]

/-- Packed bitset 10 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask10 : Nat := sunMask% [
  "g113/ag11/bg11/bg71/bg10/cefffffeg22/bg36/7ffff6g23/8eg40/bg83/5fffff5fffffdg11/7g71/d",
  "g221/afffffcaffff5g47/8ag40/9bg10/7bg53/bg34/9bffffdbg220/eg11/dfffff9g41/8g53/1efffff",
  "7ffff9fffff9g84/bg106/ag17/bg53/eg35/cfffffbg11/bfffffbg71/9g41/7g101/dfffff7g29/dg35/",
  "dfffffdg12/ag59/eg29/afffffbg17/bg89/b"]

/-- Packed bitset 11 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask11 : Nat := sunMask% [
  "g113/3g23/3g11/bg11/7g47/bg10/cafffffcg17/3g34/c8g34/d9g124/cfffffdg11/dg77/dg162/dg58",
  "/efffffeag41/dg17/6ffff7g29/e8ffffd7g58/dg35/dbffffd9g227/eg17/bg11/9g23/8g53/cg29/dg2",
  "9/eg89/7g58/e1g11/9g10/7g12/9g70/cg71/eg23/dfffffcg11/dg125/dg71/dg12/dfffffafffffdg23",
  "/dg65/9g17/bg35/7g11/bg35/bfffffb"]

/-- Packed bitset 12 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask12 : Nat := sunMask% [
  "g108/cffffeg12/dg17/7g16/7g30/6g11/effffeffffffcfffcd4ffff47fffff5fff5g11/bf7g34/4ffff",
  "e4ffffff6fff0fffffffdfff9fdfff9d6fff6fffffff5fff7g11/bf5fff3f7g51/6fffffffdfffbfdg21/5",
  "7dfffdfffffdfffff5g13/dffff7g17/6fffff6g24/dfffdg121/dffffdg35/dg11/dg11/dffffffdg22/d",
  "6fffefefffce7fff5fffff7ffffffdg23/5ffffffefffceg10/6fffffff6fff4g17/ddfffff7efff37dfff",
  "f7g12/dfffdg17/57g10/bdg11/dffffffefff3g11/9ddfff9dg113/5g23/dg23/dg11/eg11/6g23/dffff",
  "ff6fffeg13/7fffdfffff9d7fffbf7g23/efff8dg11/cg10/dg25/4fff14ffff17dfffdfffffbg19/dfffb",
  "fffffff4ffffeg10/75g18/cfffbg19/7ffff7g12/7g17/dffff7ffffffdg23/5g11/cffffeg10/6g47/3g",
  "11/eg11/6g31/dfffccdfffbg17/bfdg17/dfffddg10/bg19/dg11/efff9eg24/5fff7fffffff7fff7g17/",
  "dfffffff5g23/7g23/cfffffcfffffffffdfffff5fffffdg19/dfff5fffffffdg15/7g11/7g11/dfffffdg",
  "113/7g11/bfffff7g11/bg18/7g22/7g11/3g11/bfffffbf"]

/-- Packed bitset 13 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask13 : Nat := sunMask% [
  "g126/dg95/efffff7fffff5fff7g11/bg67/dfffbfffffeg29/bg89/7g31/dg53/dg237/7fffff7g41/eg5",
  "3/3g53/bg37/dfffbg221/eg13/7g15/bg83/7fffff7fdg41/cg15/7g43/7g35/dg63/6g59/eg43/dfffef",
  "ffffbg37/dg77/7g89/efffffeg15/7g197/7g29/bg41/7g29/bf"]

/-- Packed bitset 14 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask14 : Nat := sunMask% [
  "g220/eg17/dg11/bg41/eg23/dg35/bfffff3g89/5fffffdg11/7g71/dg221/efffffdfffff5g47/cg41/d",
  "g11/7g89/dfffff9g221/eg17/dfffff9fffffbg29/8g53/1g11/dg197/eg71/eg35/efffffbg17/bg71/d",
  "g41/7g95/5fffffdg71/dfffffdg125/bg59/7g29/bf"]

/-- Packed bitset 15 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask15 : Nat := sunMask% [
  "g126/dg17/7g47/eg29/6fffff7fffffdg15/bg49/eg35/7g23/7g65/dg21/7fdg15/7g67/dg227/efffff",
  "7fff7g43/efffeg19/efff6g29/3fdg75/7g13/dfffbg235/7g15/bf7g77/eg11/dg29/dfffbg67/7g35/d",
  "g35/dg87/eg53/bg115/5g15/7g79/eg15/7g29/7g23/7g11/7g203/7g11/7g17/bf"]

/-- Packed bitset 16 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask16 : Nat := sunMask% [
  "g238/5g11/bg36/7g64/bfffffbg89/dg11/dg77/dg126/dg35/dg53/dffffefffffefffffdfffff7g30/d",
  "g10/cg11/6g29/ddfffff7ffff7g53/bdg34/ddffff9dg220/eg17/dg41/9dg52/37ffffdfffffdfffffbg",
  "47/7g143/6g59/eg48/dffffbg17/bg71/dg29/7g113/dg71/dfffffdg113/7g11/bg17/bg41/7g29/bf"]

/-- Packed bitset 17 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask17 : Nat := sunMask% [
  "g125/bg10/73fbff7ffbfffbg11/3g16/6fffff6g20/bfffbfffffffeffeaf6fffeffffbffffffff7fff3f",
  "fff3ffffff7g19/effeafffff6g19/6fff2ffffbbg31/bffbfffffbg29/bfffffbg20/bffffffffbg14/af",
  "feffffffff7g14/7ffbg53/6g11/effeg116/6fff6fffffdf7fffff3fff7g19/3fff5g41/6fbfffffbfffd",
  "f2ff2ffaffbafffffff7fffff7g11/3fff3g11/dg16/2effff2g14/6fff0fbffb9fbfff9feff75ffff7g14",
  "/bff7fffff73g13/bfffbg10/bdffffbg20/efff5fbffb9ffffb9g10/3fffffbg17/bg29/efffff6g35/bg",
  "116/6fffeffffb9f7g17/7fffbfffffff7fffdfffffffeffb8ffffag24/bg23/6g23/5g29/efffff6g71/b",
  "f3fff7fffffff7fff7fffffff3g29/7g17/2ff21g11/dg10/71fbfffdfbfffbg19/2ffefffff37g31/afff",
  "dg133/7ff7ffbff7g14/7g11/bg29/3g11/affeg12/7g17/dffff7ffffff7g11/dg17/7g23/5fffffdffff",
  "fdfbfffdfbffaafffffdg13/bffbbg13/bg15/dg25/bg11/effe9fafffffafffffffffbg11/bfbfff3ffff",
  "f3g19/bfffffffff7g23/7fffffbfffffb"]

/-- Packed bitset 18 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask18 : Nat := sunMask% [
  "g137/7fbg65/bg39/7g11/7g23/eg187/bg189/eg41/dg55/eg23/7g11/3fff7g11/dg43/bfffdg11/5g59",
  "/dg31/bfffdg233/eg25/7g15/dg65/6g53/eg79/7g75/7g23/7fffffffbg23/afffffffff7g169/7fffff",
  "bg87/7g41/dg17/7g29/dg11/dfbfffeg19/bg77/efffffeg33/7g66/"]

/-- Packed bitset 19 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask19 : Nat := sunMask% [
  "g137/3g11/bg11/7g47/bg11/bfffffeg17/3g35/ag35/bg347/dg35/5g65/eg29/bg11/dg17/eg35/bfff",
  "ff7g95/9fffffbg227/efffff9g23/bg11/dg11/8g53/eg59/eg89/7g59/1g35/bg311/dg41/7g29/dg11/",
  "dfffffefffffdg89/bg17/bg23/3g59/bfffffb"]

/-- Packed bitset 20 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask20 : Nat := sunMask% [
  "g125/bg11/bg71/bg11/efffffeg17/bffffbffffff7g23/afffff6g28/bbg34/bfffffbg65/bg240/dg35",
  "/dg95/3g11/dg22/7g36/7ffff7g53/bdg34/b9ffffbbg227/eg29/bg22/b9g53/6g53/eg83/7g70/75g11",
  "/dg11/bg11/bg29/7g263/7g17/dg23/dg17/7g29/dg11/dffffbffffffdg89/bg17/bg83/bfffffb"]

/-- Packed bitset 21 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask21 : Nat := sunMask% [
  "g137/7fffffffbg15/7g43/bg11/eg23/7fff7g31/efffeg25/efff6g139/7g17/bg53/eg143/7fffff7g7",
  "1/bg11/6g23/7g11/bg15/dg37/eg21/5g19/bg69/7fbfffdg241/7g17/7g15/dg119/eg79/3g15/7g55/e",
  "g29/bfffdfbg203/7fffffbg59/bg87/7g23/7fffffdg11/dg103/eg33/7fffff7g29/7g23/7g12/"]

/-- Packed bitset 22 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask22 : Nat := sunMask% [
  "g120/e54f5c81c000854001ddccfc8158008140f48f424f8fc02f9140109fd9f9fdfddf814200g12/8bf00",
  "0c14f04g12/242091208005f40001fc40f1ccccdf0000f50f020ff1002f002003ff99f9f9999f88ca89g12",
  "/02f201ef8f89g12/a000f091c020ac88af90f8f08008208200fca1023f99113fd111b1fffffff99fbff04",
  "fa0g12/82f020c44fe4g12/3802101883003ef2a3f842f2180a00f80af4bbaaaf18022f190201bfbffbf99",
  "b9f184200g12/1af220d80f00g120/ac88fc0880040c000f1c40f5190a049911f5098f0f4800af1b111d9f",
  "f9fdffffff0ff20cg12/2af22e480f04g12/2f0010aaaafb240419f040f00408301f00f4af021f00003f00",
  "04509f99f9ff999f88ca98g13/ef898404f10g12/20ff1000fff004ff0110fff100ff0f11fff501ff1f11f",
  "f3f00ffff9ffff9f9ff9f00ff00g13/2ff0f4ffff0g12/33553f13d1ff155f3f1551fff159ffffffff337f",
  "bf91d13fffffffbfd9fff9dbbf31533g14/3f13f5f5fbg13/31f3f51f93ff5533f555f7fd511bff191bf53",
  "113g14/9fdbfdfd9bff1553f5g13/3f3fd5f1ff5g12/2000f010800204000f5040f0010840000ff403020f",
  "00f02f880000g12/004200g12/82f000480f00g12/2f0f581f81f82f23fb1f43f81f19390f81fc0f0b8f0f",
  "012fffffff9f9bfdff999f9fd399g12/4ff54fff0f28g13/2ee322fe622ffffff32f6f633ff3322e6f623e",
  "f2f6fe66f22e662fffffbffffff22e623g13/2ff2262eff2g13/454dff19195f4f083f0d0f8f1188ff010f",
  "4f1528ff018afffffffff99f9f9d9bff95b99g15/084f23ff2g12/300c94108f80942f81104cf0988cf811",
  "1dfdf98f8fd00daf106c809f9df9fbbfbf104e80g12/1ffc80f00f94g18/55ff554fee4554fef4f46e44f6",
  "6ef6456f6f446e6f446e46g10/df446e54g12/46fe4f4fff44g12/75f55fdff75ff5fd5ff555ff555d5f55",
  "f5ff55575f5d5fffff55ffdfddfffddddff5d75g13/57f55f77ff7g13/29f41889a88f05a0299ff8f801f8",
  "080bb0fc01a20f11b1bf01a608dffdfdf9b99f01e208g12/0ff029f1af08g12/3fbff333b3f3373ff33373",
  "f3fb7ff3b3f3ff3f33ff333fffff33ffbfbbfbfbbbff3f7bf3g12/77fff7733ff3"]

/-- Packed bitset 23 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask23 : Nat := sunMask% [
  "g125/dffeefffdfdfdffffffeffcfcfffdfdafefffafeffffffdf8fffff9fdfdffeffffag15/df9g21/dfd",
  "ffefefffbd9dfffcf9efecdfeffffdafef8fffefefefbfcbffbdfffffdffafee89g12/effe8bg20/bdffff",
  "ffbfffffffbdfdg11/dffbfbfbfffbfbg14/dbfbg22/dg20/bfbfbffeafafffffbffcfeffffeefffcfeg10",
  "/bfbfffbf8fbfbfffffff9ffeffcg21/bf9g135/bdfffdfdfdfffffdfffdfdbdbfffffbfffffffffbffdfd",
  "g32/bg17/bdb9feaefbffbfbffcfef8fffefefffefeffaf9ffeffbffefddaffbfffffbdfffcee98g19/eef",
  "d8g12/bfffbffefffefdfffdbcfffbefffeffdfffdadffdfbfffbfffffffbffffffdffffacff88g13/eff8",
  "feffff8g12/bffdbffffffffdffffbffdfffffdffffffffbfffbfbfffbfffffffbffdfffdg25/dbfffffbg",
  "13/bfffffffbffffdbffdfdfffdfffffffdfffdfdbg15/bffffffdbg26/dffbffdg12/bffffbfeffaffdff",
  "dffcfff8effffceffffdafff8ffeffbfeeff99g12/bdg16/efff89feff98g12/bffffbffeffag11/efffdf",
  "deffdfdafefafafefag17/dfbfffd9g12/effdefffffb8g23/bffffffbefffefffffffefffebfffffefeff",
  "feefffag12/aeeeg15/efffbeeeffbg20/bfbffdffdffcfefcfffecffcfefcffffeffebfbg12/bfffffffd",
  "ff9bg16/8dfebffeg12/bfbfffffafaaffbfbfbffcf8ffecfefffdfdffaf8fffafaffffd88ffbdffffbfbf",
  "fffe88g15/ca9ffaf9cg31/dffffffffdffefeffedffefefffefeeffcg13/eceeg14/eefedfefffdg16/df",
  "ffffffffdfddg10/ddffdfdffffffdg10/dfffffdfffffffffdffdg16/ddg22/dfdffaeeffdfdfffffcf8f",
  "ffcccfffcfcfdaf8fffbfbfffbf88fffdfdffbdffffef88g15/ca9ffaf9cg12/bfbffbffbffbffbfffffff",
  "fbg18/bfbfffffbg11/bfffbffffbg20/bffb"]

/-- Packed bitset 24 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask24 : Nat := sunMask% [
  "g156/afffffffeffffffffafffffbg11/ag17/bg32/bfdg13/eg17/efbfcbffbg11/eecbg12/effecbg20/",
  "bdg29/dffbfffffffbg16/dbg64/cg13/eg18/cg11/dfffffcg23/dg135/bdfffdg13/dg10/bfffffffffb",
  "ffdg53/dfbg37/efffffefddafffffffffdffffeedag19/eefdag12/bg12/dffffbdg11/dffffbdffffbg1",
  "1/bffffffdffffffffeeg16/cffffffag12/bffdg14/bffffffffdffffffffbfffffbg14/dg29/dg28/bff",
  "ffdbffffdg11/dfffffdg24/bg29/bg15/bffffbfffffffdffdffcg16/ag11/eeffdbg54/bg29/efffffaf",
  "ffffag21/dfffffdg13/eg54/efffeg32/eeg15/efffbfeeffbg25/dfffffcg11/cg11/eg15/bg11/bg19/",
  "eg18/bfffffbfffffbg18/dg10/afeffffdcfffbdffffbffffffecg16/cffffafdg55/efffeg21/eeg14/e",
  "ffedfefffdg16/dfffffffffdfddg10/dfffdfdg17/dfffffdg12/dg16/ddg22/dg11/dg11/dfffffcfeff",
  "ffffffbfffffbffafffdffffbdffffeffag15/cfbffag15/bfbffbffbfffffbg27/bfbfffffbg11/bfffff",
  "fffbg20/bffb"]

/-- Packed bitset 25 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask25 : Nat := sunMask% [
  "g147/eg10/efffffeffffffffag17/ag17/bg242/eg12/eg11/eg18/cg17/cg23/dg472/dg29/dg29/dg28",
  "/bg53/bg29/bg38/eg16/eg47/effffffeg39/dfffffdffffffefffefeg17/dfffffdbg16/effffffbg35/",
  "eg11/eg17/ag35/bg26/bg14/efffffffffefeffffffffbg14/bg10/dbg16/dffffffeg20/eg12/effffef",
  "fffffdffffefefffffeffffdcffffdg12/cg16/cefffffdg53/efffffefffffcg41/dg46/dffffffdg29/d",
  "g16/ddg28/eg11/efefffefffffffeffefffffbfffffbffaffffffffbffffffffag17/bffaffeg35/bg20/",
  "bg26/bg20/bffb"]

/-- Packed bitset 26 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask26 : Nat := sunMask% [
  "g164/eg14/bg11/ag39/dg12/9g11/dfefffffafff8fffefefffffffffbdfffffdffefee8g13/effe8g22/",
  "dg17/dg11/dg53/dg53/eg18/cg11/dfffffcg23/dg157/bg17/bg272/dbg16/dfffffdg12/bfffffbg10/",
  "dg29/dffffffbg21/bg45/bfffffffbg29/bg25/bfffffdg19/ag11/efff9g35/8g46/dffeffdffafffbff",
  "fffbg17/dfffffdg13/effdffffffbg48/eg17/bg12/effeg19/bg28/bg10/eg11/efeffffefffffbg12/b",
  "g10/bbg16/bg27/bfbg10/cg11/dffffff8fffffaffffd8bffbdffffbfbffffe8ag15/cabffbf9g41/dfff",
  "feffefffefefffefffffcg16/eg24/dg16/dg12/dg16/dffffffdg29/dg16/ddg22/dffffbffffffdfffff",
  "cfffffdfffffefeffffffffbffffffffafffdffffbdffffeffag15/cfbffbg15/bffffbg36/bfbg17/bfff",
  "fffffbg20/bffb"]

/-- Packed bitset 27 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask27 : Nat := sunMask% [
  "g164/effffffffafffffbg11/ag17/bg145/dg41/dg79/eg30/dfffffcg159/bg23/bfffffbg47/bg20/9f",
  "ffffbffbffffcfff8fffffffffefefffffffeg12/bfffffbdfffeeef8g19/eeff8g147/dg29/dfffdg25/d",
  "g28/bfffffbffdfffffdg11/dffbg23/bg26/dffbg20/bg13/cfffffffffdg19/efff9g41/8g35/efffffd",
  "fffffdffefffffefeg17/dfffffddg23/dg23/bfffffffefffefffffffefffeffffffffeffffffffag14/e",
  "g20/bg26/bg10/cfffdg11/dfffffffebg14/bg11/bg17/dfebg17/bfffffbfffffbg12/dfffffdffffaff",
  "fffefefffffcfffbdffffbffffffecg16/dffffafdg59/efffffdg14/eeg25/dg26/dffdg14/dfdg23/dg1",
  "2/dg16/ddg42/8fffdfdfffffcffafffffbfffffbfd8fffdfdffbdffffefc8g15/df9ffafdcg17/bffffff",
  "ffbffffffffbg20/bg26/bg20/bffb"]

/-- Packed bitset 28 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask28 : Nat := sunMask% [
  "g134/efebffeefefffeg10/eeefffeefffffefag16/eeg15/eebffeg125/efffffeg14/eg14/eg49/eg22/",
  "edeffeg11/eefeffffffffeeffffeeefffffffffefcg17/eeg15/effffefdeg135/efffffefffffeg12/eg",
  "54/eg447/efeffeefbffefefffeefeffeedfffefffffeeeffffeffffffcag16/dbg15/ecbffefdag20/eff",
  "bffeffbffeffbfffdffffedffffffdfffedg24/dbg16/efffeffbg15/efffffefbfffffffffefeg27/efag",
  "35/bg21/edfffbg14/bfffedfffbefffffedfffbeg24/dbg15/edffffffeg15/dfffffffbfffffbg27/dff",
  "fffdfbg17/bg15/dfbg32/eg11/efdfffffffffefefffffffffefcg41/dg16/dg29/dffffffdg29/dg16/d",
  "dg23/dfffffffffbg13/dfffbg17/bfdg17/dg21/bfdg27/bffffffffbg20/bg26/bg20/bffb"]

/-- Packed bitset 29 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask29 : Nat := sunMask% [
  "g147/eg11/efffffefffffeg35/eg244/eg11/eg11/eg17/eg41/eg779/eg11/effffffdffffedg10/eg47",
  "/eg36/eg29/eg64/bg18/efffffefffffeffffbeg41/eg107/dg58/eg11/eg90/dg53/dg112/bg59/bg47/",
  "bfff"]

/-- Packed bitset 30 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask30 : Nat := sunMask% [
  "g1335/dfffffdg11/dg178/bg23/bg11/bg108/dg41/dg161/dg53/dg52/bg59/bg59/bg47/bfff"]

/-- Packed bitset 31 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask31 : Nat := sunMask% [
  "g137/bg35/bg1145/bfffffbfffffffffdfffffdg37/bg23/bg101/bg89/bg47/bfffffbg33/dfbg17/bg1",
  "5/dfbg159/dg53/dg52/bg59/bg59/bg26/bg20/bfff"]

/-- Packed bitset 32 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask32 : Nat := sunMask% [
  "g448/dg47/dg881/dg149/dfffbg19/dg15/bg25/dg17/dg64/dg41/dg114/dg46/dg36/dg16/dg24/dg23",
  "/dg21/bfdg17/dg21/bfdg57/bg47/bfff"]

/-- Packed bitset 33 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask33 : Nat := sunMask% [
  "g128/eeafffff9bffeefffffeaffffefffffecfffefffffee9ag10/dfffffaag15/ecfffef9eg14/bdg20/",
  "dffdffdffdffdfffffffbg11/bffffffdffdg17/dg26/dffffeeg11/cffcffffffffdffeffeg44/cffcfeg",
  "26/efeffffefffffeg10/eeg10/efffffefcg11/dfdfffcg19/dfefdg145/bg11/bg290/dbg16/dfffffdg",
  "12/bfffffbg17/bfffffbg16/dffffffbg31/dg11/dg23/dg35/dg25/efafcfffdfffefffefefcfefefff8",
  "fff8fffffffcfffcg35/8edfeffeg23/bfffffb9fffff9ffdffeffdff8fff8fffffafffffffdfffffffff9",
  "fdfffdbg12/cffdcfffffbbg16/bg13/bfffffbfffbfefffffbg11/effeeag12/efffag17/aag21/dfffff",
  "fbg10/cfffffcfffffcfffffeefffffbg17/bfffff9bg15/c8efffffeg16/bfffefbbfffffbffecffffeff",
  "ffffdffffff8fffffafffec8ag16/8ag15/c8affef9eg24/cfffdfdfffffffffcfffefffdfffefefffffff",
  "efcg37/efffdg121/bffdbg10/dbfbffdff9fffffdfbfffbfffffbfffbfdfffdfffffffffbd9fffff9g16/",
  "dbfffbf9g31/bg17/bfffffbfbg17/bffffffffbg20/bffb"]

/-- Packed bitset 34 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask34 : Nat := sunMask% [
  "g128/eeefffffbbfffefffffeeg11/efffeffffffeg18/bag22/bg16/dg20/dffdffdfffffdg19/bffffff",
  "fffdg17/dg26/dg17/dffdffffffffdg50/dffdg28/efeffffefffffeg10/eeg10/efffffffcg11/dfdfff",
  "cg19/dfffdg157/bg290/dbg16/dfffffdg12/bg23/bfffffbg16/dffffffbg31/dg11/dg23/dg63/bfcff",
  "fdfffffffefffffefffff8g11/cfffdg35/8eg29/bfffffbdfffffdffdffeffdff8fff9fffffbfffffffdf",
  "ffffffff9fdfffdbg12/cffddfffffbbg42/eg35/eg22/ag51/eg37/bg46/bbfffffbfffeffffeg13/8fff",
  "ffaffffcceg16/8ag15/c8affff9g25/cg15/dfffffffdfffefefffffffffcg41/dg124/dg11/dfffffdg4",
  "1/dg23/dg38/bg23/bg28/bg23/b"]

/-- Packed bitset 35 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask35 : Nat := sunMask% [
  "g137/bg849/dg17/dfffffdg59/dg247/bfffffbfffffffffdfffffdg37/bg23/bg101/bg21/dg23/dg43/",
  "bg15/dg31/bfffffbg15/dg17/dg19/bg15/dfbg386/bg26/bg20/bfff"]

/-- Packed bitset 36 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask36 : Nat := sunMask% [
  "g130/bfffffbbg10/bg41/bg23/bg37/dffdffdfffffdfffffffbg11/bfffffffffdg65/dg59/dg75/dg13",
  "/dfffdg19/dfffdg145/bg11/bg290/dg17/dfffffdg12/bg23/bfffffbg16/dffffffbg31/dg11/dg23/d",
  "g63/bg17/dg23/dg35/9g30/bfffffbfffffffffdfffffdffffff9fffffbg17/bfffffdbg22/bbg82/bg17",
  "/bbg21/dg67/bg15/dg30/bbfffffbg22/9fffffbffffdg18/9bg16/9bffff9g41/dfffffffdg15/dg289/",
  "bg17/bfffffbfbg26/bg20/bfff"]

/-- Packed bitset 37 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask37 : Nat := sunMask% [
  "g136/bbfffffffffeg11/eefffefffffeebag16/beg15/eefffefbg237/eg12/eg10/eeg16/efcg17/cg21",
  "/efdg472/dg12/bfffffbg40/dffffffbg131/bfffffdg23/8g11/dg35/8ffffffeg23/bfffffbffffffff",
  "fdfffffdffffffafffffag17/dfffffdbg16/efffffbbg63/efag35/bg45/cfffffcfffffeg31/bg15/cff",
  "fffffeg23/bfffffbffeeffffeffffffdg16/ecfag17/ag15/cfbfffffeg40/dfffefffffffefffffffffe",
  "fcg41/dg153/bg29/bg29/bg59/bg26/bg20/bffb"]

/-- Packed bitset 38 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask38 : Nat := sunMask% [
  "g122/eg24/efefffeffffefffffeefffffefafffffbfffffffbfffag13/bfefbg133/dg11/dg92/d9ffeff",
  "cffffffffeffaffeefcfffeffffeeffffefffffeec9fffffbg10/ccg15/ee9ffeffag127/affffffbffffe",
  "efffffeeg10/afffffbg46/aafeg20/bbfffffbdfffbg13/dfffffffffbbg11/bffffffdfffbg23/bg161/",
  "bfffffbg17/bg23/bg30/bfffffbffdfffffdg11/dffbg20/dg11/dg17/dffbg16/afffbfefefafffffff8",
  "fff8fffefcfffffffffefffefefffafffag31/bfeefffffe8g20/afffffbfffffeffefffffdfffffdffaff",
  "fffag14/dg10/d9g16/efffafe8g13/afffbfffffafffffffbfffefffffffefffffbfffffffefffffefag3",
  "1/efffbg22/dff9bg10/8fff8ffffdffffffcf9fffffebg14/9fbfffffbffdbg16/ddfabffag14/bffdf9f",
  "ffffdbffdfdg11/dfffdfdbffffbfdfffbfffbffbdf9g11/9g15/df9ffbffdg19/dfffdfffffdfdg17/dff",
  "fffefffffeefceg13/efffcg22/ccg31/dg11/dfdfffdg19/dg12/dg16/ddg23/dffffefffffffdfffff8f",
  "ffeddfffffcffaeffffbfffffaec8g16/c8g15/ee9ffafc8g108/"]

/-- Packed bitset 39 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask39 : Nat := sunMask% [
  "g122/eg24/efefffeffffefffffeefffffffafffffbfffffffbfffag13/bfffbg145/dg92/ddffeffeg11/",
  "effeefefffeffffeg11/eg19/cdg17/dg133/bffffffbg23/bfffffbg46/bbg22/bbfffffbffffbg23/bg1",
  "9/dfffbg23/bg161/bfffffbg17/bg54/bfffffbffdfffffdg14/bg20/dg11/dg17/dffbg16/afffbfeg11",
  "/8fffffffffdg13/efffffafffbg40/e8g56/eg25/dg38/afffffffffbfffffffbfffefffffffeg21/ag35",
  "/bg22/dffbbg10/8fff9ffffdffffffdfbfffffebg14/9fbfffffbffdbg16/ddfabffbg14/bg11/bg23/bg",
  "17/bg35/bg58/eg23/eg26/cg44/dfffffdg32/dg17/dg23/dffffeg13/8ffffddfffffcffeg11/afeag16",
  "/c8g17/9ffafc8g108/"]

/-- Packed bitset 40 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask40 : Nat := sunMask% [
  "g448/dg651/bfffffbg23/bg53/bg131/bfffffbg55/dg21/bg127/dfffbg19/dg15/bg25/dg17/dg221/d",
  "g46/dg36/dg16/dg24/dg23/dg15/bfffffbg19/dg21/bfdg109/"]

/-- Packed bitset 41 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask41 : Nat := sunMask% [
  "g147/eg10/efffffeefffffefag17/ag15/efbg238/ddffeg11/effefffffffffeg16/eecdg16/edg15/ef",
  "dffeffeg560/bg14/dg11/dg53/dffbg20/bg17/8fffffdg23/bg34/effffff8g20/ag11/eg23/ag25/dg1",
  "7/efffag26/bg11/eg21/efffffefag35/bg22/dfffbg14/cffffdffffffcffffffffbg14/bg10/dbg16/d",
  "dfffffeg57/dg11/dg29/dg70/efcg41/dg46/dg36/dg16/ddg23/dffffeg18/dfffffffffeeffffbfffff",
  "aecg17/cg17/efffafdg109/"]

/-- Packed bitset 42 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask42 : Nat := sunMask% [
  "g173/bg13/bfffbg13/bfffbg133/dg11/dg92/ddfffffdg17/dg41/dg17/dg133/bg83/bg23/bbg10/bg1",
  "3/dfffffffffbg19/dfffbg185/bfffffbg17/bg54/bfffffbffffffffdg14/bg20/dg11/dg17/dffbg26/",
  "bg17/dg23/bg41/9g26/bg55/dg21/bg26/bfffffffbg33/bg58/dfffbg14/9ffffdffffffdffffffffbg1",
  "4/dg10/dbg16/ddg197/dg22/ddg31/dg11/dfdfffdg32/dg16/dg24/dg18/9ffffddfffffdg14/bg19/d9",
  "g17/9ffffd9g108/"]

/-- Packed bitset 43 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask43 : Nat := sunMask% [
  "fffffaff15f3fff5f3ff24f2fffffffff4ffff26ffff04f2fffcf2ff2ffaffaefaff04f2ffaeffff8cfaff",
  "15ffffb5f3ff04f2ff1ff3ffffaaffffff1f5f334f44266ff6221f442f1f442f1ff5b38ff422ff6ffb8fce",
  "ea0ff422ff4df24f45321f553f1fffbf1f55331f5fb3ffffea0f040a7f55f78ffd8aff16023f448f0f040f",
  "0f0f830ff4032f2f2fffffff4f0462ff040a4f240a1f951fffffff0f04021f1f93ffffaa2f04f21f1533ff",
  "f4220f14221f442f0f043f1f55b32ff622ff2f22ffffffff04a2ff0426ffffff3f953f5f95334f24625fff",
  "f3ffffffbf060f9f1f3fdf4f4fbff62fff460fbf3f3fff0e9fffffffff6f2f9f8e8f9f062fff171fdf2f0f",
  "ffffff9f9f3fffffff9f1f9fffff8f8f9c8fff9fbf8f8c8f8ffc8f9fcc8fdfcccf8fccaf8ffc8fefefef8f",
  "8c8fff8cafffecffcfac8f9f9ddf9f9f9f8f8c8f9fff9ffffffb3f37f31f15f39f9ffb9f9dfb5f5fff1f15",
  "ff1f1df31ff5f33f3ff39fbdfb9fbdfbff15f35f15f31ff5ff1f95f3bf3ff31f3ff3ffff8a2f44421f5533",
  "8fccaacf5f463f662f0ff40fffffff0ff4f22f6f2f8fcc8a0f642fff44f2dffd9b1f551f1fd5f3ffffff5f",
  "5fd3ffff9b1ff5131f1533ffffffdf55ff1f551f1f151f1f15b31fff133f3f339f9dfb1ff533ff5df35fd5",
  "573f159f1f9513ff95131f1fd3ffffaa5f97331f95330f04620f14221fc43f0f043f0f05affff62fbf2ff3",
  "ffffff0ff422ff4422cf042a3f953f3fb733ff44665f1fb7ffffdb6f0602ffffffcf86024f16025f460f4f",
  "070f4f0e824ffe82ffffffff8e8a4ff62fff06f26f0f035f575fdf9f9bcf8e8a7f3fb3ffff8effffff9f15",
  "b71f359f4f54d61f4c8f4f64cfffffff0ff487ffffff8fcc8fffffffff0f86ef8cff1f159f1f97df0f04b6",
  "g10/df8ffc129ff5f39fff13aff4129ff41f8ff45f8ffc928ff41fafff32fffcba9ff43fffff12dffc9bbf",
  "ffffbff7bf8ffc1fffffb3ffff8affffffff9db3g12/5fcf8fef8c8fcf9486cfff82efbfaadf9ddfff84a2",
  "ffc4cf6fe6a25f959fdf95f34fff82ffbfb3ffffaa1f44229ffdbb1f64321f5462dfccffffffff5f44ee9f",
  "f6623f6f329fdcaa3f7733ff44225f55331f553f1fd573ffffff1f5fb7ffffceff042ffff73bff0f0aff1f",
  "2aff440fff8fcfff048afff48aff2f6aff8c8aff042fff040afff40aff153fff95fffff40aff1f9bffff8a",
  "4ff41afffdbb4ff5924ff4127ff62f5ff40f6ff6aacffcce6fff22effc8acffcaaffffff4ff446dffdff5f",
  "ff13cff4467fff97ffffaf0f142f1f15ff0f040f8f9c9f3f444f8ff40f0f0c8f0ff61faf6faf8f8c8f0f24",
  "efff0f0f4f040f1f155f1f9d1f1f040f3f1f9ffffffaff1ff2ff55f7ff8dfaffd4ffffcdffff04ffff14f2",
  "fff5f2ff2ff2ff8efaff44f6ff04f2ff04f2ff17ffff9dfbff8cfbff1ff3ffffafafaeaa3f3733ff67662f",
  "36223f662f2f276f2f2fa22ff7a22f2f2fefeeee2ff622ff2622efbeea3f373f7fb7737faf22ff3fb3"]

/-- Packed bitset 44 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask44 : Nat := sunMask% [
  "fffffaff15f3fff5f3ff24f2fffffffff4ffff26ffff04f2fff4f2ff2ff2ffaefaff04f2ffaeffff8cfaff",
  "15ffffb5f3ff04f2ff1ff3ffffaaffffff1f5f330f44262ff6221f442f1f442f1ff5b30ff422ff6ff38fce",
  "ea0ff422ff45f24f45321f553f1fff3f1f55331f5fb3ffffea0f04027f55f78ffd8aff16023f440f0f040f",
  "0f0f830ff4032f2f2fffffff0f0462ff04024f24021f151fffffff0f04021f1f93ffffaa2f04f21f1533ff",
  "f4220f14221f442f0f043f1f15b32ff622ff2f22ffffffff0422ff0426ffffff3f153f1f95330f24621fff",
  "f3ffffffbf060f9f1f3fdf4f4fbff62fff460fbf3f3fff069fffffffff6f2f9f8e8f9f062fff171fdf2f0f",
  "ffffff9f9f3fffffff9f1f9fffff8f8f9c8fff9fbf8f8c8f8ffc8f9fcc8fdfcccf8f8caf8ffc8fefefef8f",
  "8c8fff8cafffecffcfac8f9f9ddf9f9f9f8f8c8f9fff9ffffffb3f37f31f15f39f9ffb9f9dfb1f5fff1f15",
  "ff1f15f31ff5f33f3ff39fbdfb9fbdfbff15f35f15f31ff5ff1f95f33f3ff31f3ff3ffff8a2f44421f5533",
  "8fccaa4f5f463f662f0ff40fffffff0ff4f22f6f2f8fcc8a0f642fff44f2dffd9b1f551f1fd5f3ffffff1f",
  "5fd3ffff9b1ff5131f1533ffffff5f55ff1f551f1f151f1f15b31fff133f3f339f9dfb1ff533ff55f35f55",
  "573f151f1f9513ff15131f1fd3ffffaa1f17331f15330f04620f14221f443f0f043f0f05affff62f3f2ff3",
  "ffffff0ff422ff44224f04223f153f3fb733ff44661f1fb7ffffdb6f0602ffffff4f06024f16025f460f4f",
  "070f4f06824ff602ffffffff8e8a4ff62fff06f26f0f035f575fdf9f9bcf8e8a7f3fb3ffff8effffff1f15",
  "b71f359f4f54d61f448f4f64cfffffff0ff487ffffff8fcc8fffffffff0f86ef8cff1f159f1f97df0f04b6",
  "g10/df8ff4129ff5f39fff13aff4129ff41f8ff45f8ff4928ff41fafff32fffcba9ff43fffff12dffc9bbf",
  "ffffbff73f8ff41fffffb3ffff8affffffff95b3g12/5fcf8fef8c8f4f94864fff82efbfaadf9ddfff84a2",
  "ffc4cf6fe6a25f959f5f95f34fff82ffbfb3ffffaa1f44229ffdbb1f64321f5462dfccffffffff5f44e61f",
  "f6623f6f329fdcaa3f7733ff44225f55331f553f1fd573ffffff1f5fb7ffffceff042ffff73bff0f0aff1f",
  "2aff440fff8fcfff048afff40aff2f6aff8c8aff042fff040afff40aff153fff95fffff40aff1f9bffff8a",
  "4ff412fffdbb4ff5124ff4127ff62f5ff40f6ff6a2cffcce6fff22effc8acffcaaffffff4ff446dffdff5f",
  "ff134ff4467fff97ffffaf0f142f1f15ff0f040f8f9c9f3f444f0ff40f0f048f0ff61f2f6f2f8f8c8f0f24",
  "6fff0f0f4f040f1f155f1f951f1f040f3f1f9ffffffaff1ff2ff55f7ff8dfaff54ffffcdffff04ffff14f2",
  "fff5f2ff2ff2ff8efaff44f6ff04f2ff04f2ff17ffff9dfbff8cfbff1ff3ffffafafaeaa3f3733ff67662f",
  "36223f662f2f276f2f2fa22ff7222f2f2fefeeee2ff622ff2622efbeea3f373f3fb7733f2f22ff3fb3"]

/-- Packed bitset 45 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask45 : Nat := sunMask% [
  "g120/5ffff7dff5f6g12/7ff7ffffffffeff5f6g12/cffffffffdffffffffdff5g26/2f2efe7ffdf7dffd9",
  "effffffff7dbf7f7fffffffff0fff87ffafafffffffff2ff6ff6fceffffffbfbfbfffffffbfff9g19/5ff5",
  "7fffffffffbdbf1ff53f7g19/2f2fffffffff4fffff35g10/b53fffffffdfbdffdg17/bf1f7fdfffdfffff",
  "ffff5f7fbf3g17/7f7fbfbfffff9fffff77dg25/9f9fdfffffff9f9ebfffffffdfdefffffdffdfdg15/cff",
  "cefffffefaf9fafff9g15/9fbdffffffffcfffeg21/ddffffdg11/dg18/dg11/dg11/dg38/efcfdeffffff",
  "ffcffeffdfdg19/effffeffffffefdfceffeg19/dg15/dfdfffffff3ff7371f3fb7g30/1fff57ffffffffb",
  "fffdfffffff7fffffffffbf379fffffffffbf9f9g13/b77ffff77fff267fffbfbffff53fffbg12/62fffbg",
  "17/642fffffffffb5bfffffffffedefffbfbfffffff7ff7f7ffffffdg11/dg20/efeg11/e4ffffffff6f6g",
  "18/cffffeg18/bfffbf3fff9fffffdf3fff9f7g23/afff8g12/eg18/effffeg12/cffef6ffffff9fff9fff",
  "ffffdff5ffbff7ffffffff8ffcbg10/dfedfffffffff97ffffffbg11/8ffdffffffbg15/9df7g14/dg15/c",
  "ffff6ffbffeff9dffff8ff6ffe6ffffffffdfb5ffffffffcffffeffbg11/77g10/eg12/dg17/67fff6f3ff",
  "fffefff7fffffff2g10/5g18/bg17/bfffffbfffffbg23/8fffefeeffdd9fffdfffffff9g10/dbg11/9eg2",
  "4/5ff7bfffffff7ff73g17/dg43/dg17/0ff6ff1ff5ff1ff41ffffd9f3ff5ffbff7ffffffff2ff63fffffb",
  "fbfffbf6fffffffff1g10/5dg10/ddfffffdg125/bffff77g10/7fffff7g11/7f7ffff3g17/37fffffffff",
  "73g11/bfffffbf"]

/-- Packed bitset 46 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask46 : Nat := sunMask% [
  "g120/5fffffdffdg29/5g32/dffdg26/affeff7ffdffdffdg62/bg35/5ffdg11/dff1ff7ff7g50/dg38/dg",
  "17/bg65/dg176/dg50/eg53/eg53/bff7ffbg35/bg35/bg17/dg14/7g11/eg212/3g11/7fffff7g77/cg11",
  "/9g14/7g14/9ffdg47/dg56/dg35/dffdg107/dg107/dg38/5g11/7g83/ag14/effffffffbfffffbg11/bf",
  "f7ffffffffbg206/7g56/"]

/-- Packed bitset 47 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask47 : Nat := sunMask% [
  "g129/7g92/af6ffffffdfffffdg10/7dbfff7fffffffffafff9fffafbfffffffff2fffffffdfffffffbfbf",
  "bfffffffbfff9g22/57g13/9ffd3g21/af3fffffffff4ffffffdg10/b73fffffffdfbdffdg19/1f7g15/5f",
  "7fbf3g19/7fffbfffff9fffffffdg25/df9fdfffffffbfdg12/efffffdffffdg29/bfffff9g15/bfbg35/d",
  "dffffdg42/dg11/dg52/eg41/dfceffeg35/dfdfffffffbfff7fff3g33/9fff5fffffffffbfffdg19/77df",
  "ffffffffbfffdg20/7fffff7g11/5g41/dg23/dg38/dg35/dffffffffeg20/cffffeg36/bfffbg25/efffe",
  "g36/eg12/effffeg18/dff5ffbg11/8fffbg10/dffdfffffffff9fffffffbg11/cffdffffffbg15/9dg16/",
  "dg15/cg13/bfffff8ffffffeffffffffdff7ffffffffcfffffffbg11/7g24/dg24/3fffffffff7fffffffb",
  "g10/7g72/cfffefeeffdddfffdfffffff9g11/bg11/9eg27/7g11/73g61/dg17/9g21/dfbfffffbg11/bff",
  "f3fffffbg17/9g23/dg136/7g11/7fffff7g47/7g20/"]

/-- Packed bitset 48 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask48 : Nat := sunMask% [
  "g147/7g74/af7efffffdfffffdg10/7dg22/bg11/3g15/bfbg36/5g14/9ff5g22/ag11/4g18/7ffffffffd",
  "g25/1g17/5fffbf3g23/bfffff9g45/bfdeg17/dffffdg27/ef9fffff9g15/bfbg35/ddg16/dg30/dg64/c",
  "fffffdg35/dfffffeg35/dfffffffffbff7ffff3g33/bg13/bg23/77g14/dg14/7g23/7g170/cg125/effe",
  "g23/5ffbff7ffffffff9g14/dg32/cffdg22/bg17/dg15/dg13/bfffff9g15/dff7ffffffffcfffffffbg1",
  "1/77g58/7g95/efffffddg77/7g62/dg17/ag23/bfffffbg11/bg254/7g20/"]

/-- Packed bitset 49 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask49 : Nat := sunMask% [
  "g129/7g92/2ffffefffdfffffd9g10/dbf7g34/7ffffcfffffffbfffbfffffffbfff9g22/d7g13/1ff53f7",
  "g51/7fffffffdfffffdg21/7fffffdg11/7fbg65/dfffdg172/dg54/deg48/efffceg22/dg17/dfffffff3",
  "fff77g36/3fffdg47/9fdg38/dg139/eg64/9fffffdf7fff9f7g23/efff8g49/cffff6g10/9g10/5ffbg11",
  "/9fffbg23/dg19/8ffdg56/dg14/dg20/dg11/cffffeg39/dg42/eg53/bfffffbg23/dg23/dg11/bg11/9e",
  "g36/7fff7g17/dg61/8g14/41fffff9fbfffffbff7ffffffffbfffbg23/dg22/ddfffffdg130/7g11/7g74",
  "/"]

/-- Packed bitset 50 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask50 : Nat := sunMask% [
  "g15/dfffffffbfffffffffeffffefffffccfeffffffffeffeffffffffdg11/defag14/edfaffdg17/dffff",
  "fefafffffbbffdeffffeeag11/efffefffffdfeffffffbffffffffcffag10/bfffffbbffdfbbg14/ddg16/",
  "dfff8facffdfffff8fffffffag11/9fffffffffcfeeg14/efadg22/9dfbfffefbffffff9ffcff8fafbfdff",
  "dffafffbfffbfbfffffffffdfbbfffdbg15/ddffcfbdfag20/dfffffefefffffffffdeg10/ceg10/efffff",
  "ffcfdfdfffffffdfdfefcfffffffffdfffffffffdfdfdg123/bfffffbfffbg11/bg11/bfffffffbg35/bff",
  "fffbfffffbg18/dffffeeffefffdffffeg14/cfffffefefffffdddedffffffffdffdfffdfffffffffddfff",
  "fffffdfdfdg123/9dbfffbfffdfffffdffdfffffdg12/bfffbfffffffffdfffbffffdbfdfdfbg16/dffffb",
  "fbg23/bbfffffbdg11/dfffffdfffbg13/dfffbffffffbg14/dfffdfffbbffffbbg22/bfcfffdf9fffffcf",
  "ffcfffffff9g15/cg11/9g17/dfffffbeg29/bfffffb9ffdff9ffdffeffdff8fff9fffffbfffffffdfffff",
  "ffff9fdfffdbg10/bfcffdffffffbbg14/bdbg13/dfffffffbdbfcffdfecfff8g15/bfbbffffdfefeebaff",
  "ffffffbdffffff8affbffbg15/dfffffebbfffcfbffdcg10/defeg10/beg10/bbffffbbffdfbbffffffffd",
  "dg31/bffbfbbfffffbfffeffffefcg11/8fffafefffddceff9fbffffd9bffff8affffffff9dffffff8aff9",
  "f9g25/cffedffffefffffecfeffeffdfffefefffefffffcg13/cffedg11/dfcfffcfffffdg21/afafbg11/",
  "bg11/bfffbfffefefffffffffbg11/efafffffffffbfbfffafafffbg128/bffffffbfffffbg17/bfffffbg",
  "22/bfffffbg23/b"]

/-- Packed bitset 51 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask51 : Nat := sunMask% [
  "g137/bg53/ag17/bfffffbg14/ddg16/dfff9fbfffffffff8fffffffag11/9fffffffffefeeg16/bdg22/9",
  "dfbg12/9ffdffffffffdfffffafffbfffbfbg16/dbg19/dfbdfbg20/dg17/dg11/dg19/dg11/dg25/dfdfd",
  "g123/bg41/bg47/bg18/dffffeg27/eg13/dddefffffffffdg28/dfdg125/bg16/dfffffdg12/bg22/dbff",
  "fffbg16/dffffffbg30/bdg11/dfffffffffbg13/dg29/dfffbbffffbbg30/bg33/eg11/bg54/bfffffbdf",
  "fdffbffdffffffff9fff9g13/dfffffffffbffffffbg12/dffdffffffbbg14/bdbg13/dg14/dffcfff8g23",
  "/dfffeebeg16/8effbg30/efbffddg10/dg13/bg12/bffffbfffffbbg41/bffbffbfffffbg10/dg11/8fff",
  "afefffdddfff9g14/eg16/8aff9g30/eg12/dg11/efffffeg19/effeg14/cfffcg27/eg15/bg11/bfffbff",
  "fffeg21/efeg17/eg132/bg12/bg23/bg28/bg23/b"]

/-- Packed bitset 52 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask52 : Nat := sunMask% [
  "g44/dg23/dg14/bg17/bffdg32/bg110/dfff9fbdffdfffff9fffffffbg11/9fffffffffdg20/dg22/9dg1",
  "4/9ffdffdfffffdffdffbg47/dffdg22/dg17/dg11/dg19/dg11/dfdfffdg19/dfdfdg145/bg11/bg314/d",
  "g59/dg31/bfffffbdg11/dg58/bfffffbg30/bfffffffffdg23/dg11/dg54/bfffffb9ffdff9ffdfffffdf",
  "f9fffdg13/dg11/dfffdbg12/dffdfffffffbg15/dg14/dffffffffdffdffdg30/dg23/dg22/dg16/ddg10",
  "/dg38/bg47/bfffffbg10/dg11/dg10/ddfff9g13/dbg16/dbff9g43/dfffffffdg47/dfffdg253/bg17/b",
  "fffffbg28/bg24/"]

/-- Packed bitset 53 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask53 : Nat := sunMask% [
  "g15/dg83/dffffdg32/bg53/bg56/dfff9fbdffdfffff9fffffffbg11/9g30/dg22/9dg14/9ffdffdfffff",
  "dfffffbfffffffbg11/dffffffdg16/ddffdffdg22/dg17/dg31/dg11/dg15/dfffffffffdfdg125/bg41/",
  "bg35/bg11/bg51/dg13/dfdfdg25/dfffffffffdfdfdg142/dfffffdg35/dg23/dg31/bfffffbdg11/dfff",
  "ffdg28/bg18/dffffbg36/bg100/bfffffb9ffdff9g11/9fffdg30/bg12/dffdg22/bdg14/dfffffffbdff",
  "fffdffdg27/dg15/bdffffffdg36/bffddg10/dg38/bfffffffffdg31/bffbffbfffffbg10/dg11/dfffbf",
  "ffffdddfff9g23/9dffffffdbff9g43/dg55/dfffdg27/bg15/bg11/bg19/bg23/bg11/bg141/bg17/bfff",
  "ffbg22/bfffffbg24/"]

/-- Packed bitset 54 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask54 : Nat := sunMask% [
  "g137/bg41/bg11/ag39/dg16/dfffdfffffdfffff8fffffffag11/9fffffffffcffeg14/effdg22/9dfbff",
  "fefbffffff9ffcg11/dffafffbg23/bg19/cffdfag20/dfffffefefffffffffdeg10/ceg10/efffffffcg1",
  "1/dfdfffcg19/dfdfdg123/bfffffbg15/bg11/bfffffffbg47/bg233/ddbg13/dffdfffffdg12/bg13/df",
  "ffffffffbfffffbg16/dffffffbg23/bfffffffdg11/dfffffffffbg13/dg29/dfffbfffffbg23/bfcfffd",
  "f9g17/9g15/cg11/9g23/beg29/bfffffbdffdffbffdffeffdff8fff9fffffbfffffffdfffffffff9fdfff",
  "dbg12/cffdffffffbbg15/dbg13/dffffffffdbfcffdfeg23/bffffdfeffebbg16/8afffffbg21/efbfffc",
  "fbffddg10/defeg35/bg44/bfbbfffffbfffeg18/8fffffeffffdcfff9g13/8ag16/8aff9f9g25/cffefff",
  "ffeffffffdfeffeffdfffefefffefffffcg13/cffeg14/cfffcfffffdg234/bg12/bg23/bg28/bg23/b"]

/-- Packed bitset 55 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask55 : Nat := sunMask% [
  "ffffffff57fffff5fffff7g16/7ffffffdg16/effefffffffffefffffeffff5g11/65feff5g20/bg11/bff",
  "fffffff7fffff7g31/bfff7fag15/7fbg12/bf77ffff55g16/d7ff9f37ffdf7fff8fffffffafffffffffdf",
  "0fffffffffefaeffbfbfffffffffbf35ff9f1g11/5fffff95g14/9fd5ffdf7fffdfffffafffffffag11/0f",
  "fffffdg10/b7ffffdfffdf35g22/5g17/5fffff7g23/dfffffdg23/dfffffffffdf5fffffffffbfdfffff9",
  "g12/effffdffffffdfffffdffeg19/9ffffffcg10/9fffff9fffffffffbg13/77ffff15g16/5ffffffdg16",
  "/bffffffdg11/dffff37g10/97ffff7fffff3g23/eg27/cg13/cffedfeffffffffeg14/dfffffffffdfdff",
  "fffffff9ff7ffff3g21/9f35ffff75ff9g14/dg11/dg10/77ffffb7ffffb5ff9f3g12/7fbfff7fbfff7fbf",
  "ffffbfff5fffffdg31/bfffdfefffffbg11/bfff5feg15/7fbg11/bfffffbdfffffdff7ffdfffffcg26/ef",
  "bfffffbdg10/bcffffag26/7fffffffffbf7fffff7g23/eg14/effffffffbfffffbg26/bg11/bfffffb9ff",
  "5ff9ff7ffffffff9g14/dffdg16/bbffffffff7ffdffdg22/9dg16/dg12/5ffcg19/9ffffffeffffe6ffdf",
  "dfffff9fffcfffffffbg11/77fffffffbfffffffffefbffddg10/7g14/efffffeff7ffbfffffaff77fbff5",
  "7ffffd7g31/bfffffbfffffbg26/affeffddffff9ffffffffbfffffeffdfffff9ffffffffaff9fffffffff",
  "dg14/7fffffefffff7ffdff5fffff7g20/dffffbffffffeff6feg11/bcffdg14/bg29/bg11/bg35/bg17/b",
  "g124/bfff7fbfff7fffffffbfff7fffff7g37/bfffffbfff7g13/bffffff"]

/-- Packed bitset 56 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask56 : Nat := sunMask% [
  "ffffffffdg29/7g23/effeg35/effdg42/7fffff7g53/7g14/bg41/8fffffffag11/2g15/bfbg12/dff9fb",
  "g33/dff5ffffffffdg13/ag11/4g17/b7g11/dg22/5g17/5fffff7g29/dg33/dfdfffffffffbfdfffffdg1",
  "2/effffdg12/dffeg19/bg17/bg35/ddg16/dg30/dg64/eg27/eg13/cffeffeg35/dfffffffffbfffffff3",
  "g33/bg37/77g11/7ff9g26/7g11/5g65/5feg36/dg11/dg53/effffeg26/7fffffffffbf7fffff7g23/eg1",
  "4/eg60/dff5ffbff7ffffffff9g14/dg20/bffffffff7fffffdg22/bg17/dg12/5ffcg19/9ffffffefffff",
  "fffdg11/efffffffbg30/efffffdg34/7g18/7fffff7g70/effeffddg37/eg27/7g11/7g80/bg29/bg11/b",
  "g188/7g17/7g47/7g20/"]

/-- Packed bitset 57 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask57 : Nat := sunMask% [
  "ffffffffdffffffdg29/dg53/dffffdg104/bg12/bg29/9fbfffdfffff9fffffffbfffffffffdfbg30/dg2",
  "2/ddg14/dffdffffffffdfffffbfffffffbg11/9ffffffdg16/dfffdffdg22/dg17/dg59/dfffffffffdfd",
  "g17/9g17/dffffffdfffffdg22/bffffffdg16/9fffffffffbg19/bg41/bg35/bg11/bg51/dg13/dfffdg2",
  "5/dfffffffffdfdg144/dfffffdg35/dg23/dg19/bg11/bfffffbdg11/dfffffdg28/bg18/dffffbg36/bg",
  "61/bg38/bfffffb9ffdff9g11/9g14/dg19/bg12/dffdg22/bg30/dffdg43/bg11/bg20/bg11/bffddg37/",
  "bfffffbfffffbg41/bfffffbfffffbg26/bfffffddffff9g23/9ffffffffbff9fffffffffdg89/dg17/bg2",
  "9/bg11/bg53/bg124/bg17/bg47/bfffffbg24/"]

/-- Packed bitset 58 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask58 : Nat := sunMask% [
  "ffffffffdffffff7fffff7g16/7ffffffdg16/eg12/eg23/5feffdg42/7fffff7g53/7fbg12/bg29/bf3ff",
  "fffffff8fffffffag11/2g27/bffdg38/dfddffffffffdg13/ag11/4ffffffdg16/dffffffdg22/5g17/5f",
  "ffff7g23/dg29/dfffffffffdfdfffffffffbfdfffffdg12/effffdg12/dffeg19/bg23/9fffffffffbg13",
  "3/eg27/cg13/cffeffeffffffffeg14/dg11/dfffffffffbfffffffbg21/bfb7fffffdffbg14/dg11/dg23",
  "/5ffbg28/bfffffbfffdg37/bfffdfeg21/dfeg17/bg11/bfffffbdffffffff7ffdfffffcg28/bg18/efff",
  "fag36/bf7g29/eg14/eg14/bg26/bg11/bfffffb9ff5ffbff7ffffffffbg14/dg29/7fffffdg22/9g17/dg",
  "12/5ffcg19/9ffffffeg16/9fffefffffffbg30/effffddg34/7g24/7g31/bfffffbfffffbg26/affeffdd",
  "ffff9g23/9ffffffffaff9g24/7g11/7g11/7g49/bg18/bg29/bg11/bg178/bfff7fbfff7fffffffbfff7f",
  "ffff7g37/bg23/bffffff"]

/-- Packed bitset 59 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask59 : Nat := sunMask% [
  "ffffffff57fffff7fffff7g16/7ffffffdg29/eg22/75feffdg32/bg15/7g53/7fbg12/bf77fffff5g17/7",
  "ff9f3fffffffff8fffffffag11/2g27/bf7dg23/5g14/9ffdffffffffdg13/ag11/4ffffffdg20/df35g22",
  "/5g17/5fffff7g29/dg33/dfdg17/dg12/effffdffffffdfffffdg22/bg167/eg27/cg13/dffeffeffffff",
  "ffeg26/dg120/7fffff7fffff7g11/5fffffdg35/dg23/5g17/7fbg17/bdg11/dg32/efbg18/cffffag36/",
  "bg100/bfffffbdff5ff9g11/9g14/dg32/dffdg22/9g17/dg12/5ffcg19/9ffffffeg20/cfffffffbg11/7",
  "7g17/effffddg34/7g56/bfffffbfffffbg26/affeffddffff9ffffffffbg23/aff9g24/7g11/7g62/dg17",
  "/bg29/bg11/bg178/bfffffbfff7fffffffbfff7g43/bg30/"]

/-- Packed bitset 60 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask60 : Nat := sunMask% [
  "g113/effffff3f7ffbffe6fffffffbffffff9fffff1ff7f38ff7ffffeffffffffa9ff6f3ff7fff6f67f2g1",
  "2/bffffb7f7ff3ffffef0f6ffb7f75f7fffd8bffbf9bff74ff9fbfff0f2ff3afff8fff2f2fffffffff24f3",
  "ff6ccfcfee8bg12/8fbe8bg10/bfffffff3f353bfff53bffffff1f7dffbfffffff75fb3fffbfff3f3fffff",
  "ffff75fbff3fbg19/dfbdfb5g13/6f3fbf3f7fffefcfbfffbfff7fffbf3fffffaeg10/7f2fdfbf8f9fa6ff",
  "ff7f9fdf7f4g19/df3f9g115/3f7ff73f35f7ffffff9fbdff5fffff9f3dff1f3df71fffff7f3fffdffdff9",
  "ffdffff3fff5f7ff7g12/bfbfff5fffffffff8eff6f727f7533ffefabffffff7f77ff7g11/eff7ff6fffff",
  "effd8aff67ffff6dffffff9bg18/7fffd3ffffdf3fff733f773bffffffdfffff1ff7ffffffff1f77f31fff",
  "df3f7f3ffffffb1ff7ffff7fff5ff757g16/9f5f7fd3ffffbf5fff3f3fb53fffa5ff9ffdbf1ff5ff9ffdff",
  "8fadffffffbfbfafffffffff1ffdffff7fbfcf673g16/dff5f3fbfffffff6ffff2ffffffffa6ffdfbffb5f",
  "f6ffdfbfff5f3ff3g17/b5ff7ffffaeff7f6ff3g12/dfbffb7f3ff3ffffafffffffbfffbfffff9fdfffdf1",
  "fffff5g11/0fff8fffffffcfff8g31/8fffbeg10/dfcfff76bff5f3fffff3bfff9bdff5ffbffdffaffdf28",
  "fff9fbfffbfffffff9fffffffff9fdfffdbg12/cffddfffffb3ffff9effffffffbdbg13/5fffffffbdffcf",
  "b4f6cfff8fefffefdfbddfffa4f3ffeccf6fe6a2g16/8affbfb3ffffae5f7f32ffffbbfffebadffdfbdffc",
  "ffffffff5f74fefff7ef7f7f3fffffff7f77f3ff7cafdfffbbg18/7f7fb7ffffceg11/bffafaaffbfbbfff",
  "cffffbg13/8fffafefffbd8bffacffffae8ffffe8ag15/c8affbf9bffffff4fff3g11/9fdfffff7ff6ffff",
  "ffffeffeffffffcf6fff2fefffaffffeffffffff4ff65g13/cffecf7fff9fffffff0f7f3f3ff5ffffe41f9",
  "ffd9fff76ff9ffdff0f6cff0ff79fffffffdffd9f1f64ffffef9f6f665g16/cdfffffdg12/2fff5f7ffaff",
  "ffffdfffffdffffbdffffb4f2fff7ffffafffffbffaffe4f7ffacffffe7f2g14/bcfbffbff7ffffffbffff",
  "fbfbffbfff7f7bfbffbbf77ffbf3fffbf3ff3fff7ffbfbfffffffffbffffbff3ffffffffbg20/3ff3"]

/-- Packed bitset 61 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask61 : Nat := sunMask% [
  "g113/eg11/bfff7fffffffbg21/7g49/bg10/ef0fffff7ff5fffffd9g13/dg32/6f7ffffcg19/bfff9g11/",
  "bfffffff7ff57g13/1g27/3g37/dffdffdg15/7fbfff7fffffdg13/bg21/6fdfffcg37/dfffdg139/dffff",
  "fdffdg23/dg38/dfffffffffaffffffa7fff7g19/7g23/efff8ag40/dbffffff3fff7b3ff7g32/1fffff3f",
  "ff3ffffffbfff7g30/9fdfffdbg10/7ffff57g22/dg59/dg14/7g23/dfffffdg32/7g26/dg15/ag17/9fff",
  "ffdf7fffff7g23/efff8g47/dfcfff7eg16/dfdffffffffdffffffffbg27/9g19/cffdffffffbffffffeff",
  "fffffffdg14/5g29/dffdfffff6g31/ag10/afffff3g11/bg35/3g17/eg35/ceg16/bfffffbg29/effffd9",
  "ffffeffffff9g23/9eg36/7g27/7g37/dg17/0fffff7ff5fffff49ffffd9fffffff9ffdffffffff1ff7fff",
  "fffffdffd9ffffeffffffdg22/ddfffffdg126/bg11/bg21/7g19/bg35/b"]

/-- Packed bitset 62 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask62 : Nat := sunMask% [
  "g128/eefffffffbg17/bffffffffeg14/bffffffffeffag17/bg21/dg17/dffdfffffafafffafffffffeg1",
  "1/bfffffffffcfeeg14/eg23/bfbdfbfffffbffffff9ffdg11/dffbfffbfffbfbg15/bfbg19/dffdffdg25",
  "/efeg21/eeg14/dfffcg11/dfdfffcg19/dfffdg151/bfbfffbfffffffbg66/dffffeg27/efffffefffffe",
  "ffddefffffffffdffffffdg23/dg124/dbfffffffdfffffdffdfffffdg12/bg23/bfffffbg16/dffffffbg",
  "31/dg11/dg23/dg29/dg33/bfdfffdfdfffffdg11/9g11/cfff8g35/beg36/dffdfffffdffaffdffafffbf",
  "ffffbfffffffdfffffffff9fdfffdg13/cffddfffffbg16/dg14/dffffffffdffcffcfeg23/bfffdffefee",
  "fbg17/afffffbg22/bbfffffbfffeg11/efeg10/bg12/bffffbfffffbbg44/bfbg10/eg18/8fffffeffffd",
  "8fffbfffffbfbffffe8eg15/d8effbf9g25/dffffffffeffffffffeffeffffffefefffefffffeg13/cffeg",
  "14/cfffcfffffdg29/dfffffffdfffffdfffffffffdg13/dg15/dg17/dg127/bffffbg24/bffffbffffffb",
  "g28/bg23/b"]

/-- Packed bitset 63 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask63 : Nat := sunMask% [
  "g125/bg11/bg15/7f7g35/ag17/bg20/75ffffffbfffffffff75ffdfffff7f7fffafff9fff2f3fffffffff",
  "2fffffffdfffeebg17/9g22/57g13/9ffdg11/5g10/3f3g37/dfbdfbdg19/7f7g15/7fffff7g17/7f7ffff",
  "fdg11/dg25/dfffdg124/dg14/dfffffdfffffdffdg17/dffdg35/dg20/dffffeg27/eg11/efffdeffeg37",
  "/dg123/b73fffa7g11/5fffffdg12/bfffag19/bfffffbg16/dffffbfbg30/bdg11/5ffff7g18/5fffffff",
  "feg20/dffffbfffffbg16/bfffffbfffffdf1fffff5g23/efffcg35/beg35/bdff5ffbffdffffffff8fff9",
  "g13/dfffffffff9ffffffbg12/cffdffffffbbg14/bdg14/5g14/5f7cg19/affffffeffffeefag17/affbf",
  "fbg21/efffffffbfffdg10/77g10/7f3fffffffff7ffbffffafffffbbg44/bfbg29/8fffafeffffddfffbf",
  "ffffff9ffffefeg16/9eg28/bfffffff7ff7g20/7fff7g37/dfffdfffffbg21/efbg13/9fffff5fffff3ff",
  "f9g13/7f6g11/eg19/dg132/bfff7f7fffffffff7g13/7g35/bg23/b"]

/-- Packed bitset 64 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask64 : Nat := sunMask% [
  "g120/7f7g14/bffffffdg11/8ff7ffffeffffffffaffffffff7fffffeffag17/bg18/7f77f7ffffffffbf9",
  "bff7g35/26ffff6edfffee8bg12/effe8bg27/73fffffff9g25/3f3g15/bg21/dffdffdg17/bf3f7ffffff",
  "fbfffbfff7g23/7f2fdfbf8fffb7ffffff9fffffcg19/dfbfdg139/dfffffdg11/bfffffffbfffffffff9f",
  "fdffffbg27/dg17/7f7573g30/eff7ffffffffeffddaff67ffff6dffffff9bg22/dbg120/3ff53g13/1fff",
  "fffffdg14/bg14/dffff7fbfffefbg16/dffffffbg21/bfffdfbfff5fffffdg29/5ff7ffffaeg20/dfffff",
  "ffbg25/bfdfffdf5fffff5g11/0g11/cfff8g55/bg17/dffffffffdffffffffag17/dfffffffff9fffffdg",
  "13/cffdffffffbg31/7g38/7g13/bg17/bfffffbg16/bfffffbg33/7f3fffffffff7ff3g10/bbg46/bffff",
  "fbg27/efeffffd9fffecfffffebffffe8g16/c9fffff9g25/dfffff7g27/7g37/dfffdfffffdg13/7ff5ff",
  "fff7fffffddfff7fffdffdffffffff5ff7g11/dff5ff5g12/dg16/ddg63/bffffffffeffefffffaeffffef",
  "fag15/efbffbg17/bffbffffffffbfffff7fffff7g12/7ffffbg14/bff3ffffffffbg20/bffb"]

/-- Packed bitset 65 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask65 : Nat := sunMask% [
  "f8a9f8fffff8f8aff8fbaafafff9fdf8aff8f8a8f8fefefef9aaf8f8aafcf8a8f8ffaeffffa8fcfaacf8f9",
  "f9f9f9b9fbf9fff9f8a8f8fd60f0fffffffd6ff4fdf5f5f9f1f5fffffffbf2f2fff6f4ff62f0ffe0f9f9e8",
  "f8ff71f1f960f4fbf4f0f9f9f5fffffff9f1f9fffffff42242ffffc8faf362f02ff0f13355f02f4ff8aacc",
  "f4f6f4f566f4fffffff8aac8ff224ff026f4fbbfd9f13b5ff133f1f3f35bfffffff5755fffffdff9b9dff1",
  "31fff1315ff13f5ff9f9dff5f55ff3f3fff1b15ff9bddfff315ff9bddff3315ff1395ff13ffff1f55ffdf5",
  "5g11/ccf66f44f122f4f1f355f82f44f22264fff6dff122f4f13f5df8eaceffb24ff02f44f23245f1fffdf",
  "133f5f1f35df13355ff315fffffcfffffffff64ffff3f5fffaf4fff244ffff4cfff2fffff204fffeccfffe",
  "cffff204fffa8cfff3d5fff31fffff15fff204ff4204fffffccf02144f020f5f13155f46f44ff2f44fff44",
  "4f122f4f1335dffffffff2064ff204cfffffff33955f539f5f3ff5ff22446f020c0ffffceff6140f020f0f",
  "7337ff02f50f8bfc8f4f4f4f522f8f0f058ffffffff20c0f22046f224c0fffffff139f1f1f159f02040f13",
  "f51ffffd9fb33fff131f1f13155f1ff51fffffff5f555f133f1f1315df9b9dfffb35ff13f55f33b73f1395",
  "1f531f9f1f15bff3951f66040ffffdbf26140f270f0fffffff2ef48fa6840fffffff362f0f2e048ffe8c8f",
  "f604ff26ff4f6f050fbf9d9f373f3f7f55dfae8c8f37955ffffccf02144f020f5f13955ff6ff4f02046fdf",
  "45ff12af5f030fcffffffff2244f02f44fa20c4f57d55f539f5f3f17dff2266g10/e8f2236bf226faf9317",
  "df02f78f135f9fffffff1a2f8fffffff8aaf8fff068fffffffea8fff179fbf131f9fffffff0206df12244f",
  "fffccf12346fffffff9bfddf96f46f12645f5f645fbaafff322eef9abccff2244f57755f33355f13b57f13",
  "3f5f1f37dfffffff22fc1ffffc8f22f41f32ff0ffbfddfaafeaf23f49f6ff44f76ff4f66fccfeafc8fffff",
  "ffaafccf22f62f3ff51fbbffff7ff79fa2f62f8af41fffffbfc2f41f82ff3f93f5ff82ff1f9ff51fcff45f",
  "92ff1f8af49ffafcdffff41f92ff5fbafd9fd7ffdfdffffffff5df8aff1fff14fffffcfff2bffff20ffff3",
  "37fff3f4fffb8cffff44fffbaffff214fffe8cfff204fff226fff204fffb9dfff71fffff15fffa8dg11/quadGeo1R01NegX_c8",
  "fffffffea8f8ffb95dfaff48fffffffefdccf3faf8fa2968fbb9fbff2afaff284cf66e4cfb395ff339f9ff",
  "fd5df2ff48fcecccfffffcf46544f474f6f57555f47f4cff7666f4f4f4f566f4f4f44cfeeeeeff6444f46f",
  "44feedcef77d57f575f5fff55df7fc44ff20f4ffffeafff1c4fff8faff7fd5ff2fc8fff0c0fff4c6ff22f0",
  "ff20c8ffa8c8ff20c0ff20f4ff2fc0ff39ffff31f5fff1d9ff2fc0f021f4fffffcf8a9f9f82ff0f131fff0",
  "6ff1f020f0fcf6fcf522f2f0a0f8f8a8f8fff0f0f024fef220f0f1b9f1f131f3f5f1f9f120f0"]

/-- Packed bitset 66 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask66 : Nat := sunMask% [
  "f8a9f8fffff8f8aff8fbaafafff9fdf8aff8f8a8f8fefefef9aaf8f8aafcf8a8f8ffaeffffa8fcfaacf8f9",
  "f9f9f9b9fbf9fff9f8a8f8f960f0fffffffd6ff4fdf5f5f9f1f5fffffffbf2f2fff6f4ff62f0ff60f9f9e8",
  "f8ff71f1f960f4fbf4f0f9f9f5fffffff9f1f9fffffff02242ffffc8f2f362f02ff0f13355f02f4ff8aacc",
  "f4f6f4f566f4fffffff8aac8ff224ff026f4fbbfd9f13b5ff133f1f3f35bfffffff5755fffffdff9b9dff1",
  "31fff1315ff13f5ff9f9dff5f55ff3f3fff1315ff9bddfff315ff9bddff3315ff1395ff13ffff1f55ff5f5",
  "5g11/ccf66f44f122f4f1f355f02f44f22264fff65ff122f4f13f5df8eaceff324ff02f44f23245f1fff5f",
  "133f5f1f35df13355ff315fffffcfffffffff64ffff3f5fff2f4fff244ffff44fff2fffff204fffeccfffe",
  "cffff204fffa8cfff3d5fff31fffff15fff204ff0204fffffccf02144f020f5f13155f46f44ff2f44fff44",
  "4f122f4f1335dffffffff2064ff2044fffffff33955f531f5f3ff5ff22446f02040ffffceff6140f020f0f",
  "3337ff02f50f8bfc8f4f4f4f122f0f0f058ffffffff2040f22046f22440fffffff131f1f1f159f02040f13",
  "f51ffffd9f333fff131f1f13155f1ff51fffffff5f555f133f1f1315df9b9dfff335ff13f55f33373f1395",
  "1f531f1f1f15bff3151f26040ffffdbf26140f270f0fffffff26f40f26040fffffff362f0f26048ffe8c8f",
  "f604ff26ff4f2f050fbf9d9f373f3f7f55dfae8c8f37155ffffccf02144f020f5f13155ff6ff4f02046f5f",
  "45ff122f5f030fcffffffff2244f02f44f22044f17d55f531f5f3f17dff2266g10/e8f2236bf226faf1317",
  "df02f78f135f9fffffff122f8fffffff8aaf8fff068fffffffaa8fff179fbf131f9fffffff0206df12244f",
  "fffccf12346fffffff9bfddf16f46f12645f5f645fbaafff3226ef9abccff2244f57755f33355f13b57f13",
  "3f5f1f37dfffffff22f41ffffc8f22f41f32ff0fbbfddfaafeaf23f41f6ff44f76ff4f66f4cfaafc8fffff",
  "ffaafccf22f62f3ff51fbbffff7ff79f22f62f82f41fffffbf82f41f82ff3f93f5ff82ff1f9ff51fcff45f",
  "92ff1f82f49ffafcdffff41f92ff5fbafd9fd7ff5fdffffffff5df82ff1fff14fffffcfff23ffff20ffff3",
  "37fff3f4fffb8cffff44fffbaffff214fffe8cfff204fff226fff204fffb9dfff71fffff15fffa8dg11/quadGeo1R01NegX_c8",
  "fffffffaa8f8ff395df2ff48fffffffefdccf3faf8f22968fbb9fbff2afaff284cf66e4cf3395ff339f9ff",
  "fd5df2ff48fcecccfffffcf46544f474f6f57555f47f44ff7666f4f4f4f566f4f4f44cfeeeeeff6444f46f",
  "44feedcef77d57f575f5fff55df7f444ff20f4ffffeafff1c4fff8faff7fd5ff2fc0fff0c0fff4c6ff22f0",
  "ff20c8ffa8c8ff20c0ff20f4ff2fc0ff39ffff31f5fff1d9ff2fc0f021f4fffffcf8a9f9f02ff0f131fff0",
  "6ff1f020f0f4f6f4f122f2f020f8f8a8f8fff0f0f024f6f220f0f139f1f131f3f5f1f9f120f0"]

/-- Packed bitset 67 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask67 : Nat := sunMask% [
  "f9e9fdffffffffbg16/aaffefbebfffffffefbfbfffffffffcf9fcfffffffff9g15/9bdfffffffffafffeg",
  "19/df5fffdf1f7fffffffbfffbfff7f7fff3f7fffffffdfdffff77fbfff9g21/9f9fbfffffffefaebfffff",
  "ffffbfbg13/effeffffaeg20/efbeafffffffffeg19/bfffbfbg32/bbffffbffffffbg11/bg10/bfffffbg",
  "58/77ffff3ff7ffe3f6ffb3f6g27/bffffag17/b3g137/bdfdf7fffff33ff7g15/4f4f13ff5g14/35fffff",
  "2g16/3df5fbfffffbbdfff4e4eg14/7f7fff7bf7ff0ff78fbbfe9fffcfcffb7fdg15/6eafff46g14/dfdfd",
  "fffffffdfff9f57f75g19/1f57df1ff73g27/dfffff7fffbg17/d75f9f9fffffffdf9f77f7g27/efeffbg1",
  "1/bg14/efff6f6ff2g29/affefff7df7fffffffffdfdfffdffff7ff7ff6ff4ff64f7fffdffff3ff5g14/26",
  "f4g20/3dfdfffdfdffbefeg17/bf7fffffdfffdfffffff5fff9fffffff5fff9fffffffcfff8ffffeg32/ef",
  "fefff77g28/6ff7fffefffff6f5ffbg14/efffff4fff7g16/3ffffffffdg41/bf37ffdfffffff77ff5g49/",
  "bfffffaef6g14/d7g10/8affdf9fff9fffffffb3g11/bfefffff79fbg17/dfffffffffdf8bg137/b97ffaf",
  "f6g10/deffffbg10/b9ffff6efffff86g14/b3dfffffdfffaffeg21/7ffffffffdff7f7fff7ff7fffff5ff",
  "7g19/75g20/7ff5fffffdfffffdg17/dg11/dfffff8fffffdfffeeeg14/bbf9fffff9fffbg16/bffdg10/e",
  "9f06g11/bff9fd7ffff13ffff46ff5f12ff1fffffdf53g10/dfffdfffff1f6g18/3ffbfffffbffbffb"]

/-- Packed bitset 68 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask68 : Nat := sunMask% [
  "g127/dg17/bg59/bg11/eg59/eg108/bg70/3ffffff3ffffbbg52/bbg137/bffff7fffff3bg22/17g41/bg",
  "16/ceg22/7bg10/bbg52/dg17/d7g22/dfffffdg59/dfffffbg120/7g35/eg88/7g17/5g11/7g150/bg52/",
  "3g11/7g59/ag29/9bffff9g12/7g53/bg142/bg59/bbg47/7g167/bg16/cg17/dg11/d7fffffeg10/dg11/",
  "dg46/"]

/-- Packed bitset 69 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask69 : Nat := sunMask% [
  "fdfbg10/bg23/eg12/bg11/dg11/9g15/dfdg33/df5fffff1f7g17/7fff3f7fffffffffdfffffffbfff9g2",
  "1/bf9fbg45/eg23/beafffffffffeg23/bfbg32/bbg11/bg22/bfffffbg77/7g203/3ff7g15/cf5f9bff5g",
  "14/bffffff2g16/7df5fbfffffbbdfffcf6g17/7ffffbffffcfff9ffbffffffcfdffb7fdg17/bfff4g15/d",
  "fdfdfffffffdfff9fdfff7g21/5fff9fff3g27/dfffffffffbg18/77fbfbfffffffdg51/bg18/effffbg29",
  "/affeg27/7g11/7g11/3g17/bg35/bg52/dfffdfffffffefffeg40/effff7g43/5ffbg20/dfff7g16/7g53",
  "/7g11/7ff5g49/bfffffeffeg14/dg11/8fffdg13/b3g11/bffffffff9fbg17/dfffffffffdfabg137/b9f",
  "ffag19/bg11/dffffeffffff8g15/b7ffffffdfffag24/7g17/7g11/7g41/7g50/afffffffffeeeg14/bbf",
  "bfffff9fffbg19/dg10/e9f9g15/bfdg11/dfff5g11/dfdg21/9g35/b"]

/-- Packed bitset 70 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask70 : Nat := sunMask% [
  "g127/dfffffffff7g11/bg11/7g43/bfffbg10/ebg55/effeag29/bfffffbg68/bg83/7g196/7ffffffbff",
  "7g19/13ff5g41/7fbfffffbfffff4ffeg14/7ffffffbg11/bff9ffffffffbffdg17/affff7g14/dfffdfff",
  "ffffdfff9f5ff77g25/5fffbg61/bfffffffff9g64/eg93/bg74/bf7g21/9fffffff7fff9fffffffefff8g",
  "92/bg20/eg71/bg13/7fff7g55/aff6g14/dg11/9fffdfffff9ffffffff3g20/bg31/8bg142/bg30/bg28/",
  "bg11/affeg39/7g11/7g74/dg17/bfffffdg29/bg23/dg10/e9f8g15/9fd7g10/dfffdff2ff1fffffffdg2",
  "1/bg29/bffbffb"]

/-- Packed bitset 71 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask71 : Nat := sunMask% [
  "fdebg10/bg36/bfffffffffef9g11/9g15/dfdg33/df5fffff1g23/3g11/dg11/9g47/bg23/ag23/bg11/e",
  "g23/bg34/bbg23/bg10/bg65/7g221/3g18/cfff93g24/2g16/7g10/bfffffce7g22/bg11/bffffffdffff",
  "b7g23/5g15/dfdg15/d7g24/5fffdg31/dg28/77fffbg113/affffff7g47/7g167/77g71/7g82/7g52/bff",
  "fffeeg16/d7g10/9g18/3g11/bg40/abg138/dfffbg19/bg11/dg11/9g15/b7ffffffdfffag96/7g60/eg1",
  "6/bbg45/cg17/dg11/dg17/dg58/"]

/-- Packed bitset 72 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask72 : Nat := sunMask% [
  "g135/bg11/efefffeffffebffffeafffffffafffffbfbfbfffbfefafffbfffffffffbfbfbg19/efffbffff",
  "ffffbffffaffffffeefffefeffffeg11/bbebffbffffbfffffbfffbffbbfffffffffbfbfbg19/dfffffdff",
  "fffffdfffdfffffffdfffffdg41/dg11/dfffffdg18/ddffeefcfffbfffffffefffefcfffeffffebg11/bf",
  "eg10/dffffacffffffdfffffffffbddffffddg21/effffbg13/dffffeefffefffffaaeg16/bffffebcg16/",
  "bffffbecg20/8fcfdffb9dffcfffdffefdffffdfdf9affffbbg11/bffdfffbddffffffffbbg15/abdcg20/",
  "8acffffbbfff8g13/cfffffbfffbg19/9fffaeeg21/ebcg126/dg14/bfffdffffddfffffffbfffffbg14/d",
  "ffbfffdfffffffffbg12/ddfbffddg13/bffffffbfffffb9fdfffffdfffdfffffdfffbbg17/bffdfbfffdf",
  "bfbfdg15/dfdffbg16/afffbfafffafffffff9fffffffffdfffffff9g15/afffff9g17/bg16/edg14/afdf",
  "ffffffffbg11/efddffffedffabffffebeg11/ddffffddfffbddffbbg33/aeffbffeffafffffffbfffefff",
  "ffffefffeffeffffeeffffffffag13/aeffbfffffbg11/bfafffag16/dff9bg10/8fff9ffffdffffffdf9b",
  "ffffebg14/9fbfffffbffdbfffffdg10/ddfabg131/bdfdffbdfdfafff8g13/bfffffabfeg12/bfffdddfe",
  "eecdffbdg11/ddfffffc8g13/dg14/dffdg11/dfffffdg20/dg11/dg17/dg23/dffffefaffffdffffff8ff",
  "fdddfffcfeffeg11/bbeaffbfd9fff9fdffffc8ffb9g11/9f9ffffc8g13/dfffffdg11/dfffdfffcfcfffe",
  "feg27/dfffffefcfffdfdfffffffffdfffffcfc"]

/-- Packed bitset 73 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask73 : Nat := sunMask% [
  "g135/bg23/bfffffbfffffffbfffffbg25/bfbfbg32/bffffefffffffeg22/bbebffbg30/bfbg33/dg17/d",
  "g53/dg24/dg65/cg17/dfffffdg135/b9dffcfffdfffffffffdfdf9bffffbg12/bffdg31/bbddg20/9fdff",
  "ffbbfff8g13/cfffffbg23/9fffeeeg22/bdg126/dg18/dg13/bfffffbg17/bg26/ddfbffddg20/bffffff",
  "ffdfffffdg14/bg17/bffdg11/dg17/dffbg52/dg15/efffffdg50/efdg30/dffbbfffffbg13/dffffdfff",
  "ffddg38/effffffffbg11/eg11/eg31/eeg22/afffag16/dffdbg10/9fff9ffffdffffffffbbg20/dfbfff",
  "fffffdg17/ddfbbg137/bdfdfafff8g13/bffffffbg14/bffffffffeeedg15/dffffffe8g28/dg14/dffff",
  "fdg32/dg17/dg23/dffffffbffffdffffff8fffddffffcfeg14/bbfbfffffffff9ffffffeg16/9ffffffc8",
  "g19/dg11/dfffdfffefffffffeg33/efeg23/e"]

/-- Packed bitset 74 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask74 : Nat := sunMask% [
  "g135/bg23/bfffffbfffffffbfffffbfffffffbfffbg13/bfbfbg133/dg11/dg92/dg148/bg17/bffffffd",
  "g16/bffffffdg20/bffffffb9fffdg17/9bffffbbg46/bbg22/9bdfffffffff9g13/dfffffbfffbg19/9ff",
  "fbg24/bg127/dg23/dffffffffbfffffbg44/dfffffdg21/bg83/bg26/bg25/dg15/bfffffbg62/bg23/bb",
  "fffffbg24/dg48/bfffffffbg71/bfffbg16/dff9bg10/9fffbffffdffffffff9bfffffbg16/bfffffbffd",
  "bg16/dffbbg131/bfffffbg22/bfffffbbg14/bg35/bg31/dg11/dfffffdg32/dg41/dffffffbg11/bffff",
  "dg21/bffbfffffffff9ffffffdbg15/9ffffffdbg108/"]

/-- Packed bitset 75 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask75 : Nat := sunMask% [
  "g135/bg11/efefffeffffebffffeafffffffafffffbfffffffbfffag13/bfbfbg133/dfffffffdfffdffff",
  "fffdfffffdg53/dg24/dg59/dfffffcg159/b9dffcfffdffefdffffffff9afffffbg14/dg31/abfcg20/bf",
  "fffffbffff8g13/cfffffbfffbg19/9fffaeg22/ebg146/dfffffdfffffffbfffffbg17/bg27/dfbfffdg2",
  "0/bfffffbbfdfffffdg13/bbg20/dfbfffffffffdg17/dffbg16/afffbg13/9fffffffffdfffffff9g15/a",
  "fffff9g34/edg14/afdg21/efdfffffffffbbffffebeg23/dg38/aeffffffffbfffffffbfffefffffffeff",
  "feffeffffeeffffffffag13/aeg20/bfafffag16/dffdbg10/8fff9ffffdffffffdfbbffffebg14/9fbfff",
  "ffbffdbg16/ddfabg131/bffdffbffdg19/bfffffabfeg12/bffffdffeefddg16/dfffffc8g28/dg14/dff",
  "fffdg32/dg17/dg23/dg18/8fffdddfffffeffeg11/bffafffffffff9ffffffc8g15/9f9ffffc8g108/"]

/-- Packed bitset 76 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask76 : Nat := sunMask% [
  "g135/bg23/bg13/bfffffbg15/bfffffffffbfbg39/bg31/bfbfffffffbg13/bfffffffffbfbfbg33/dg17",
  "/dg41/dg11/dg24/dg65/dg51/bg72/bffffbg22/bffffffb9fffdg13/dfff9bffffbg12/bffffffbg10/b",
  "bg15/bbg22/9bdfffffffff9g13/dfffffbfffbg19/9g28/bg127/dg14/bffffffffdffffffffbfffffbg1",
  "4/dg32/bffdg21/bg29/bg17/bg35/bg52/dg74/dg33/bbfffffbg24/dfffbg44/bg79/bfffbg16/dff9g1",
  "1/9fffbffffdffffffff9bg31/dg20/bbg131/bdffffbdfffbg17/bffffffbg14/bg14/bdg19/bg31/dg11",
  "/dfffffdg20/dg11/dg41/dffffffbffffdffffffbfffddffffdg16/bbfbfffffffff9g10/b9g11/9fffff",
  "fdbg19/dg11/dfffffffdg35/dg11/dg11/dffffffff"]

/-- Packed bitset 77 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask77 : Nat := sunMask% [
  "g111/6f5fffffffdfffdfdf5fffdf5f7fffffffffefafff7f4fff7ffffecfffbfdf8fff7f9f96cfffbf7f2",
  "g13/bf5f9fffffffff647ffffe8fffffff7fffff73755fe7ffffffedcf6fffff777fffffffffebfc8ffb6f",
  "fff76ffffffd9g13/7ff5bfffffff5f77ffffffff9bdfff9b5fff5357ff1g11/7f5fff3fffff1b57ffbbff",
  "ffff5fff9bffff3f77g14/3fffffdfdg12/efffffdff9fffff5f7dff87fffff6efffffefffffffff17f5ff",
  "fffcffff7fff96f5ff6764g14/7f75ffdffdg120/dfffffffdfffff535d5f5fffdff3fd5fff5f5f1b7ffff",
  "37dg10/5fdff37dg20/3fffffbbddff0f6dffffffefffdd9f9fdfff7377ffcfff8ffbfd8fff4f4ff27fff0",
  "f45fffffffffa6faff245ffaeed8g19/8edd8f5ff57fffffbfbg11/577d5f1fffbfffffff5f7f5f17ffff1",
  "775fffffdffff7fff17ffff37f73g13/3f75bfffff9f6ff4ffffffffbfddffbfdg16/6cfffffffff36ffff",
  "3f55fffffdfffecfff37ffff7f65g14/7f55ffbfddff3fff5fffffdf9bffdf9bffff53df5fffffdff3cfff",
  "dfcfff13ffff8bcg11/7fdf1bffffa76f5g13/3f5fdffbg14/cfbfffbf3fffffdfffdf0fff8fffff9fffff",
  "ff1g11/afff8g37/8ffedf3f745ffffecfbbfdg11/ddff7ffeffefcdf7f7f5fbaffff327efffffffffa7fc",
  "f7775ffbffddg13/7f77dfffffff2fff5fffffffbg21/afffff9f6fff4f76ffffeeffffefffcffffffffef",
  "fff26ff3g13/7fff9faeffafaff67fffffbfdffd9fdbffffd3f5ff8fff9ffff5ffdfffdfb3ffffcbf4g12/",
  "9f9fffffbffdbg16/5dfabffbffff4fffffffffbfffffbdffff3f7fff7ffffffcfffffcffffbfffff2d4ff",
  "ffdcfffacffff2e7fff7e4g16/d7fffaddg11/e9ffffffffbdffffbdfdfafff8fffffffefffef3fffffa2d",
  "6ffbbdfbffaefaff2c5ff66e4cg15/d5dffffc8fdg11/dfddffdf5fffdfddfff7fffff7f7ffdfdfffd77ff",
  "fdf55g10/5fffdffdfffffdg16/55g17/eafffdddfffdffffffdffffff8fffcccfffcfeffag11/bdd8ffec",
  "f8ffacffffefc8g15/dd9ffafc8f0f7f5fffffff9bff9f9bffff53ffff07ff9ff2ef1ffffffff67fff0a6f",
  "ffbbff9fffef9f126fff666f3g17/bffaffb"]

/-- Packed bitset 78 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask78 : Nat := sunMask% [
  "g113/7g13/dfffffdfff7g11/bfffff6g13/bfffag31/bfffbg10/cffffffcfffffff7fffff7fff7g31/ef",
  "fc8g34/dbg25/bbg28/bg12/bg34/bg20/efffffdg11/dfff7fffff7g67/dg120/dg13/73ff7g17/5f1g47",
  "/bfffffbbffff0fffffffffefffffffbfffff73g11/bff9g29/aff6f7g26/dfff9f5ffd7g19/57ffff1g11",
  "/5fff5g16/dfffffffff7g22/bffdbfffff9f7g17/bg29/bg24/7g28/bfffffffff7g14/bfffff3ff7g74/",
  "bg14/cfffffbf7g21/9fffffff7g11/efff8g47/5fffffcg29/dfffff5g23/eg83/7f7g53/bfffffaffe7f",
  "ffffbfffffbffbg10/dg17/bg21/9g29/dfabg121/eg15/bg22/3g11/bbg11/6g31/cg17/dg11/dfff7g43",
  "/dg23/dg17/eafffffdg23/dfffffeg14/bff9fffff9ffeg31/e9f0g12/bff9f9bffff73ffff17fffff2ff",
  "9g19/bbff9fffffbffeg26/bffbffb"]

/-- Packed bitset 79 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask79 : Nat := sunMask% [
  "g147/efeg14/eefffbfffafffffbfffffffbfffag13/bfffbg32/bffffefffffffefffeg17/ebfebffbg14",
  "/bg17/bg37/dg13/dfffffffffdfdg66/dg21/eefffffeg12/dg17/dffffecg23/dg134/dbddffdfffdfff",
  "fdffffdfdf9bfffffbg12/dfdg25/bfffffbbg22/bffffffbffffcg13/effffbffffcfcg17/dfffaeeg21/",
  "eg161/bfffffbg17/bg29/bg17/bffffffbfffffbffdfffffdg13/bbg20/dg11/dg17/dffbg16/bfffbfbg",
  "11/9fffffffffdfffffffbg11/afff8g40/edg16/dg23/ddfffffdffefffffefeg12/dffffdfffffddg37/",
  "bg21/efffffffefffeffeffffeeffffffffeg13/aeg20/bfafffag20/bg10/cfffdg11/dfbbffffcbg14/9",
  "fbfffffbfffbg17/dfabffbg128/bfffffbg22/bfffffaafefffffffffbfffffffdffeeedg17/dfffffcg2",
  "6/dffdg14/dg11/dffdg23/dg17/dg42/8fffdfdfffffeffeg11/bff8fffdfdfffdffffefe8g15/df9ffbf",
  "e8g17/bfbg15/bg19/bg17/bfffffffffbg23/b"]

/-- Packed bitset 80 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask80 : Nat := sunMask% [
  "g121/dfffdfffffffdf5f7g15/7f4fff7fffffffffbfdf8fffff9ff7dfffffffag13/bfdfbg31/73757fe7",
  "g28/ebfcbffb6ffff76ffffffd9g16/dbg25/bg11/dg13/dfffbg19/dfff9bg22/bg26/dffbfffff7f7fff",
  "87g12/eg18/cffff7g11/ecg23/dg147/7ff5fff5f5f9g19/dg27/bfffffbbg18/dd9fffffff7777g22/7g",
  "16/e6fbff64ffffeed8g19/eefd8g121/bfdfffbg19/dfffffffff3g18/ecfff37g24/dfffbg24/bffff53",
  "ff5g13/dfffff1g19/7fdffbffffffefdg17/dffbg16/bfffbf3g11/0fffffffffdfffffff3g11/afff8g7",
  "1/dg11/dfff7f5g27/75fffffddg37/bg33/7f7g51/bfbfffbg20/bffffdfffffcg17/bg21/9fbffffffff",
  "fbg17/dfabg48/dg18/efffecfffffefffffecg16/dffffefdg50/7g24/7fffffffdg17/dfffffdg16/dff",
  "fff7fffffddfff7g12/dfffff7g17/5ffffffdfffffdg16/ddg24/dg23/dfffefeg14/bff9ffeffdffaeff",
  "ffeff8g17/9ffaff9g14/bffbfbbffff73ffff37fffff7g12/7g10/bg10/33ffffffffbg20/bffb"]

/-- Packed bitset 81 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask81 : Nat := sunMask% [
  "g129/7fffff7f7g15/7f7fff7g13/bfffffbg25/bfffbg32/bffffefffffffeg21/effebfffffffffeg25/",
  "bg25/bffffffbg22/bfffffbbfffffbg10/bg23/bg26/dg11/dg27/7f7g23/cg23/dg135/3ff7g15/5f5f9",
  "bfffff3g40/bfffffbbddg20/bffffff37fffcfff9fffffdfff4f5ff37fff7f7g13/bfff4ffffeefdg23/9",
  "g124/dg32/bfffff3ff7fffffffffeffff3g26/dffbffdg21/bfffff7df5fffffdff7cfffffcffff3g20/d",
  "g11/dg15/dfdffbg20/bf3fffffffffdg11/dfffffff1g11/efffag40/edg16/dg21/effffff7f5ffbffff",
  "f77g13/cfff7dfffffddg65/df7fff7f77g50/dfbfffbg16/dffdbg10/8fff9g13/b3g20/9fbffffffffdg",
  "17/ddfabg137/bdfffag17/3ffffff3f7fffffffffeffffffcffffeecg16/ddfffffcg29/dfffffffff7f7",
  "fffffffff7fffffff7g23/dg17/dg42/8fffdfdfffcfeg14/bffbfffff9fffdffffefeg23/e9g19/9g11/5",
  "fff9fffefdg13/3g17/7f6fffffeg25/b"]

/-- Packed bitset 82 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask82 : Nat := sunMask% [
  "fdfbg10/efffffbffffff9fffeg19/bffffbg11/affffff9g11/9fffff9fffdg31/7fffff3g23/3g11/bg1",
  "1/bg11/bfffffffffbf3g39/afffffffeg23/aefffffeffbfeg11/bfffffffffbfbg10/77g16/bfffff31g",
  "17/dfffff3g10/bfffffbg11/75ffff79g11/5fffff7g18/dfff7fffffffdg27/7g13/dfffffffff7fcg21",
  "/7fdfff73g17/7ffff3g11/7g17/bffffffeefffeg11/eg12/3fffff3ffff36effff3g15/bf7ffff39fffc",
  "g13/cfff93bfffbg12/bffffff0g11/bffff7dfffffffffb35fffd77g15/975ffff33fff8g13/cffff7bff",
  "fbf7g15/bf0fffeecfffffffffdfdfff9f1fffd35fff97g16/935fffff5fff9g24/37ffffbfffffbg17/7d",
  "ffff77fff9f5ffff3dffff7fdg11/dffb7g10/affffffffdffffffffbfffffbg12/efdg11/dfffffdffbg1",
  "1/affcfff7fdg11/dfffbfffff7fdfffffffff7fdfffffffff3g17/bfefffffdfffffdfffffdg15/3feg22",
  "/7g17/7fffffffffdf7g11/effffffeg16/dfffffdg16/77g10/efdg11/dg17/efffbbfffff7ffffffefff",
  "ffcffff7dfff77dfff7bffff73g15/bg12/effffb3g17/7g11/7fffff7g16/bffdffe6fefffffdg14/abff",
  "fffffdg11/dff97g10/9ffffffffdffffffff93g11/bg10/bffffffffdfff7ffffdg11/bbg137/b9fffag1",
  "9/bffff3g11/effffff9ffff6efffff9fffbfbfffffdfffaffffffffdg11/dfff7fffff7fdfffffffff7g1",
  "1/7g19/dg11/dfffffffff7g13/dg17/dg11/dg11/dffffceg15/bbffffffdffff9ffffffeffff9fffffbf",
  "ffff9ffffffcffdg17/dg11/dg59/dfffffdg10/"]

/-- Packed bitset 83 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask83 : Nat := sunMask% [
  "fdfbg10/eg12/bfffeg19/bffffbg18/dg17/dg35/7fffff3g23/3g23/bg21/bfbg39/efffffffeg23/aeg",
  "10/eg23/bg34/bbg23/bg10/bg65/7g35/7g47/7ffffffbg17/7g41/eeg34/bffffffeg46/cfffb3ffffbg",
  "19/2g16/7dg10/bffffdg29/8g13/cg29/4g15/dfdfff9fdffffbffffdg25/5fffdg60/77fff9ffffff7g5",
  "2/bfffffbg47/effeg39/7g11/3g53/3feg22/7g17/7fffffffffdf7g11/effffffeg51/eg35/bg24/7g10",
  "/7fffff7g53/7g11/7g76/d7g10/9g17/b3g11/bg23/7ffffdg12/bg138/dfffag19/bffff3g11/effffff",
  "9g15/bfffffffdfffeg24/7g17/7g53/7g60/eeg15/bbg42/effdg17/dg11/dg76/"]

/-- Packed bitset 84 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask84 : Nat := sunMask% [
  "g20/bffffff9g23/bffffbg11/bffffffdg11/9fffffffffdg37/bg23/bg35/bfffffffffbfbg39/bg31/b",
  "fffffffffbg13/bfffffffffbfbg35/dg17/dg41/dg11/dg114/dffffbg22/bg29/bg42/bffffbg29/bbff",
  "fdg13/dfffbbffffbg12/bffffff9g11/bg15/bbffffdg17/9fdfffffffff9g13/dfffffffffbg17/bfdg2",
  "8/bg115/dg11/dg14/bffffffffdffffffffbfffffbg14/dg32/bffdg21/bg29/bg17/bg35/bg52/dg37/d",
  "g36/dg11/dg21/bbg18/dfffffdfffffdg26/bg101/bg20/dff9g11/9ffffffffdffffffff9bg11/bg19/d",
  "g20/bbg138/dfffbg24/bg30/dg11/dg12/dg11/dg53/dg11/dg41/dg11/dg11/dffffdg16/bbg11/9g11/",
  "9g11/9ffffffdffdg17/dg11/dg65/dg10/"]

/-- Packed bitset 85 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask85 : Nat := sunMask% [
  "g14/efffffbffffffbg23/bffffbg18/dg53/7fffff3g23/3g23/bg21/bfbg39/afffffffeg23/befffffe",
  "ffffeg23/bg132/dg39/7g47/7fdfff73g17/7ffff7g11/7g17/bg11/eg30/bffff37eg27/3g18/cfff9bf",
  "fffbg12/bffffff2g27/b35fffd77g15/9f5ffff3ffff8g13/cffff7g24/4g27/db7g112/7fdg11/dg32/b",
  "fffffbg12/efdg32/affcfff7g17/bfffff7g11/7g11/3g17/bg35/3g52/dg60/77g10/eg35/bbg23/7g70",
  "/7g11/7g52/bg20/dff9g11/9ffffffffdffffffffb3g11/bg40/bbg138/9fffag19/bffff3g11/effffff",
  "9g23/dfffaffffffffdg11/dg11/dfffffffff7g11/7g19/dg53/dg11/dg11/dffffceg15/bbffffffdfff",
  "f9g23/9ffffffcffdg17/dg11/dg76/"]

/-- Packed bitset 86 in the quad geo1r01neg x certificate. -/
noncomputable def certificateQuadGeo1R01NegXMask86 : Nat := sunMask% [
  "fdfbg10/eg12/bfffeg19/bffffbg18/dg11/9fffffffffdg31/7fffff3g23/3g11/bg23/bfffffffffbfb",
  "g39/afffffffeg23/aefffffeffffeg11/bg11/bg136/7g35/7g47/7fdffffbg17/7ffff7g11/7g17/bfff",
  "fffeffffeg30/bffff3feg46/cfffbbbfffbg12/bffffff2g11/bg16/bffffdg17/df5fffffffff8g13/cg",
  "29/4g27/dbffffdg17/d7dfffffdfffdg24/bfffffbfffffbg28/dffffff3fffffffdg11/dfff7g10/afff",
  "fffffdffffffffbfffffbg14/dg32/effcg17/dg23/dfffffffffbg17/bfefffffdg27/bfeg50/df7g11/e",
  "ffffffeg16/dg34/eg35/bbg23/7g10/7g59/7g11/7fffff7g31/dg23/dg11/dffd7g10/dffffffffdffff",
  "ffff93g11/bg23/7g17/bg138/9fffag19/bffff3g11/effffff9g11/9g11/dfffeffffffffdg11/dfff7f",
  "ffff7fdfffffffff7g11/7g19/dg35/dg17/dg11/dg11/dffffceg15/bbg11/9g11/9g11/9ffffffcffdg1",
  "7/dg11/dg76/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R01NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R01NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R01NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R01NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R01NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R01NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R01NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R01NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R01NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R01NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R01NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R01NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R01NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R01NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R01NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R01NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R01NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R01NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R01NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R01NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R01NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R01NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R01NegXMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R01NegXMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R01NegXMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R01NegXMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R01NegXMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R01NegXMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R01NegXMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R01NegXMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R01NegXMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R01NegXMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R01NegXMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R01NegXMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R01NegXMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R01NegXMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R01NegXMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R01NegXMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R01NegXMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R01NegXMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R01NegXMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R01NegXMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R01NegXMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R01NegXMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo1R01NegXMask44
private noncomputable def m44 : Nat := certificateQuadGeo1R01NegXMask45
private noncomputable def m45 : Nat := certificateQuadGeo1R01NegXMask46
private noncomputable def m46 : Nat := certificateQuadGeo1R01NegXMask47
private noncomputable def m47 : Nat := certificateQuadGeo1R01NegXMask48
private noncomputable def m48 : Nat := certificateQuadGeo1R01NegXMask49
private noncomputable def m49 : Nat := certificateQuadGeo1R01NegXMask50
private noncomputable def m50 : Nat := certificateQuadGeo1R01NegXMask51
private noncomputable def m51 : Nat := certificateQuadGeo1R01NegXMask52
private noncomputable def m52 : Nat := certificateQuadGeo1R01NegXMask53
private noncomputable def m53 : Nat := certificateQuadGeo1R01NegXMask54
private noncomputable def m54 : Nat := certificateQuadGeo1R01NegXMask55
private noncomputable def m55 : Nat := certificateQuadGeo1R01NegXMask56
private noncomputable def m56 : Nat := certificateQuadGeo1R01NegXMask57
private noncomputable def m57 : Nat := certificateQuadGeo1R01NegXMask58
private noncomputable def m58 : Nat := certificateQuadGeo1R01NegXMask59
private noncomputable def m59 : Nat := certificateQuadGeo1R01NegXMask60
private noncomputable def m60 : Nat := certificateQuadGeo1R01NegXMask61
private noncomputable def m61 : Nat := certificateQuadGeo1R01NegXMask62
private noncomputable def m62 : Nat := certificateQuadGeo1R01NegXMask63
private noncomputable def m63 : Nat := certificateQuadGeo1R01NegXMask64
private noncomputable def m64 : Nat := certificateQuadGeo1R01NegXMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo1R01NegXMask66
private noncomputable def m65 : Nat := certificateQuadGeo1R01NegXMask67
private noncomputable def m66 : Nat := certificateQuadGeo1R01NegXMask68
private noncomputable def m67 : Nat := certificateQuadGeo1R01NegXMask69
private noncomputable def m68 : Nat := certificateQuadGeo1R01NegXMask70
private noncomputable def m69 : Nat := certificateQuadGeo1R01NegXMask71
private noncomputable def m70 : Nat := certificateQuadGeo1R01NegXMask72
private noncomputable def m71 : Nat := certificateQuadGeo1R01NegXMask73
private noncomputable def m72 : Nat := certificateQuadGeo1R01NegXMask74
private noncomputable def m73 : Nat := certificateQuadGeo1R01NegXMask75
private noncomputable def m74 : Nat := certificateQuadGeo1R01NegXMask76
private noncomputable def m75 : Nat := certificateQuadGeo1R01NegXMask77
private noncomputable def m76 : Nat := certificateQuadGeo1R01NegXMask78
private noncomputable def m77 : Nat := certificateQuadGeo1R01NegXMask79
private noncomputable def m78 : Nat := certificateQuadGeo1R01NegXMask80
private noncomputable def m79 : Nat := certificateQuadGeo1R01NegXMask81
private noncomputable def m80 : Nat := certificateQuadGeo1R01NegXMask82
private noncomputable def m81 : Nat := certificateQuadGeo1R01NegXMask83
private noncomputable def m82 : Nat := certificateQuadGeo1R01NegXMask84
private noncomputable def m83 : Nat := certificateQuadGeo1R01NegXMask85
private noncomputable def m84 : Nat := certificateQuadGeo1R01NegXMask86

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [33677, 17126, 46018, 21952, 150001, 54191, 94612, 13878, 22300, 60446, 46248, 46095, 33405,
    175, 49255, 33845, 31321, 17431, 13924, 50893, 72191, 19498, 29775, 49460, 71968, 61157,
    135026, 13703, 130520, 358, 150019, 61108, 31279, 141137, 50908, 5710, 227, 17329, 150038,
    46733, 34524, 150059, 150075, 79168, 31051, 38926, 13964, 17545, 150094, 113852, 1116, 6007,
    19618, 49708, 150111, 6689, 628, 51148, 101360, 52927, 150127, 101474, 101437, 150140, 14291,
    150157, 150164, 62895, 77898, 79988, 150180, 34358, 23589, 62983, 126855, 144177, 39188,
    53205, 148479, 46422, 72107, 71705, 150206, 39381, 54641, 78147, 39156, 24282, 150211, 17756,
    150232, 81863, 150248, 49738, 31750, 150260, 95220, 6033, 31910, 78115, 24271, 6145, 139297,
    150275, 52911, 46781, 6521, 150295, 113745, 14019, 150308, 150330, 91327, 1293, 17554, 81776,
    1357, 128403, 39951, 7540, 143646, 114092, 70866, 150343, 63024, 68805, 26472, 78006, 67237,
    52862, 54124, 149511, 51562, 105816, 68796, 115550, 140270, 24541, 54734, 103831, 57036,
    150367, 140373, 50588, 145657, 119790, 150371, 30000, 128419, 23937, 67040, 34964, 98194,
    17866, 24589, 21767, 112202, 150386, 109247, 35940, 36472, 51376, 150406, 54781, 27257,
    102462, 90698, 105591, 15968, 49629, 150423, 150443, 150459, 125834, 34833, 129554, 35741,
    7708, 150464, 150481, 14736, 150508, 102159, 150527, 95540, 15734, 150543, 150556, 150573,
    9038, 129595, 82190, 41103, 144972, 63903, 82397, 77342, 24618, 150586, 150602, 127011, 49613,
    35979, 23002, 114188, 23833, 22792, 150620, 143789, 20767, 2621, 27470, 95793, 8549, 47480,
    49880, 18197, 41864, 105701, 122961, 53550, 19151, 150626, 35552, 109319, 53579, 127942,
    135094, 126156, 98784, 119981, 14834, 92950, 47117, 150645, 64254, 150661, 102432, 87732,
    60101, 150686, 150702, 20040, 47139, 150704, 20446, 52590, 73086, 24786, 3283, 55100, 41628,
    103381, 7629, 1759, 7026, 56246, 90957, 150723, 90153, 82069, 91743, 63432, 150737, 60059,
    150752, 150771, 124269, 15823, 53396, 95553, 63565, 101817, 93088, 51218, 150798, 73773, 8636,
    150811, 51813, 72948, 150822, 101846, 72995, 150839, 150862, 120986, 82423, 150864, 32201,
    91383, 2217, 126123, 95839, 150884, 47135, 20405, 20420, 124296, 8200, 63347, 98244, 150907,
    92876, 8030, 36215, 97029, 150917, 102326, 9400, 53653, 150938, 150956, 150970, 110891,
    150991, 82775, 150999, 151017, 151037, 116130, 151044, 151068, 57640, 151081, 126281, 99173,
    151102, 66693, 9969, 151108, 69792, 151121, 151141, 33550, 53774, 151164, 30466, 151171,
    151187, 151202, 151222, 151239, 110933, 42892, 42923, 138073, 30518, 151261, 151268, 151289,
    123234, 53835, 151300, 151322, 151343, 151354, 151375, 80406, 151386, 151394, 140153, 151419,
    151433, 151447, 96003, 119003, 151459, 151486, 151499, 93576, 151515, 60954, 62287, 151526,
    151550, 126500, 151555, 151570, 151594, 151608, 126547, 151629, 36954, 119098, 151635, 151662,
    151672, 151695, 151709, 116788, 151719, 151733, 23184, 151757, 151766, 151783, 151792, 48541,
    58229, 151818, 28655, 130352, 88915, 151825, 151847, 83653, 123554, 151860, 77633, 151878,
    11427, 151891, 100092, 85707, 97254, 151919, 151933, 151944, 151964, 151977, 21284, 83768,
    151994, 58433, 152000, 152024, 152040, 83816, 152054, 152072, 44353, 152084, 152097, 152125,
    122180, 152133, 50178, 152144, 152167, 152181, 152205, 4976, 37633, 152214, 85584, 152229,
    152255, 152261, 89268]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [16607, 81071, 152272, 149502, 152295, 130679, 152304, 24969, 152326, 100435, 100451, 152345,
    152356, 152372, 107880, 100545, 48872, 50750, 152394, 37998, 38021, 152405, 152431, 45111,
    38056, 152445, 55361, 152450, 38148, 121456, 38216, 152475, 12536, 12555, 65128, 114534,
    152489, 38294, 84400, 152498, 152515, 152538, 84508, 152548, 152571, 152586, 84540, 152596,
    152619, 108243, 152635, 152643, 59290, 66849, 152657, 127379, 152674, 78708, 152702, 152705,
    38468, 147644, 152723, 45500, 152749, 45505, 84703, 152767, 152776, 152797, 152812, 16882,
    152816, 152842, 152851, 118957, 152866, 152885, 152899, 152913, 152931, 152948, 152960,
    152991, 153006, 153020, 122027, 13381, 153031, 153048, 153064, 118763, 52453, 153086, 153089,
    153110, 13485, 153129]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [45993, 33659, 17175, 49157, 5506, 19376, 19400, 61767, 31237, 50281, 153143, 50863, 134737,
    50346, 17272, 81628, 153166, 31070, 134200, 110452, 97286, 78257, 60851, 46186, 21540, 60703,
    134177, 46172, 153182, 17965, 55724, 59567, 21582, 60999, 144085, 61033, 59538, 18773, 87,
    19421, 25528, 90771, 13679, 13896, 5746, 61052, 81773, 22095, 153190, 38852, 101442, 141696,
    46115, 129, 67761, 76767, 39697, 124163, 153202, 5984, 147816, 5939, 34104, 19834, 85023,
    153224, 34650, 6829, 95485, 24527, 34034, 72141, 130131, 120924, 34238, 649, 87104, 101387,
    136843, 42073, 34702, 14940, 14156, 96862, 19938, 19721, 97672, 47180, 149002, 1207, 35032,
    19645, 18015, 46742, 50472, 101674, 54839, 141729, 26561, 1741, 81930, 86213, 145830, 62015,
    118238, 126044, 153239, 90235, 8895, 80578, 53625, 78464, 24073, 36324, 39686, 19821, 39117,
    39135, 96554, 1127, 153249, 46332, 49519, 61405, 92666, 66166, 29960, 7268, 126981, 26309,
    20128, 96986, 77223, 101762, 135303, 153277, 105348, 40257, 98116, 63190, 7078, 15075, 7813,
    35223, 66149, 40327, 114854, 7981, 92837, 20700, 52564, 153295, 122930, 2011, 47558, 55589,
    41446, 153306, 153317, 92978, 24748, 153328, 41561, 153357, 42013, 153374, 2904, 22203, 79589,
    153378, 8955, 3022, 153399, 153409, 10320, 67514, 85690, 153426, 153444, 126480, 104230,
    80115, 74852, 153469, 58356, 124871, 130100, 37573, 153482, 114772, 85409, 44918, 44966,
    153498, 153509, 153521, 153542, 49143, 124506, 153565]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 13528, 19509, 134155, 13656, 49302, 6863, 90765, 22099, 31581, 50458, 144977, 18705, 38707,
    153568, 31515, 33790, 17948, 39063, 5899, 34588, 153593, 50931, 18029, 441, 111435, 77940,
    1782, 153606, 35677]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [46, 134816, 5574, 13572, 141524, 374, 153568, 31515, 918, 861, 14243, 145329, 39063, 34588,
    76797, 91631, 68908, 36046, 153620, 125359, 153647, 65190, 153661, 153677]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26, 46, 5574, 134155, 18705, 38707, 17948, 25480, 46466, 34508, 55376, 153568, 145329, 39063,
    39148, 441, 144977, 77940, 76797, 54736, 113912, 103919, 82362, 153687, 153661]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13528, 134816, 13572, 19509, 18705, 38707, 33790, 5658, 46464, 830, 49170, 31515, 14243, 34588,
    148434, 111435, 50458, 1782, 91631, 86171, 147923, 41489, 98420, 153708, 65190]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [46, 134816, 17175, 49157, 5506, 19376, 55724, 21582, 247, 19605, 46186, 21540, 61033, 59538,
    307, 153716, 78257, 60851, 21927, 153728, 18773, 87, 130740, 79094, 19465, 283, 153190, 38852,
    71916, 29835, 25480, 5658, 14129, 19860, 149267, 97301, 30775, 34081, 153747, 61334, 78093,
    13679, 13896, 918, 861, 72141, 130131, 34253, 14217, 90118, 17655, 25707, 124985, 34034,
    120924, 46671, 72320, 81837, 120855, 66020, 34774, 153763, 60497, 6653, 97571, 33531, 19737,
    111905, 7155, 72774, 77009, 73261, 68908, 131408, 118160, 128475, 54415, 36046, 121874, 19938,
    19721, 47180, 1207, 50472, 101674, 29944, 22767, 40042, 60604, 96878, 15021, 76797, 153785,
    141729, 26561, 91631, 47794, 145830, 62015, 40257, 15075, 68852, 145427, 153793, 73667, 36438,
    2550, 153812, 22340, 9220, 153824, 36115, 109112, 153855, 72980, 51854, 68090, 26073, 67643,
    94820, 149523, 144999, 7253, 126952, 1741, 125959, 134417, 79184, 81930, 153866, 87020, 51322,
    153874, 105348, 63190, 153902, 153915, 153920, 153941, 36096, 79399, 32710, 9326, 8096,
    153953, 109434, 123072, 153972, 42523, 9925, 153984, 82919, 154014, 77547, 154023, 116650,
    153620, 62256, 154038, 28219, 154051, 123401, 88638, 4241, 154068, 107401, 11729, 11774, 4917,
    154092, 75233, 125359, 154110, 154127, 154137, 154156, 154172, 154178, 84722]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
/-- Ordered certificate data `quadGeo1R01NegX_c8` for the quad geo1r01neg x case. -/
noncomputable def quadGeo1R01NegX_c8 : List Nat :=
  [45993, 33659, 19400, 17965, 59567, 141524, 374, 60999, 144085, 81628, 153166, 50346, 17272,
    14243, 145329, 25640, 34104, 39306, 19834, 126836, 23798, 147816, 5939, 34238, 87104, 46115,
    129, 153202, 5984, 39063, 34588, 63295, 22056, 62118, 20128, 19101, 135303, 154207, 67085,
    42314, 146221, 84370, 154216, 154229, 154243]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 3, 3) (0, 1, 1) quadGeo1R01NegX_c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [50346, 17272, 141524, 374, 22316, 206, 126836, 23798, 50875, 71881, 14243, 145329, 62787,
    121773, 78161, 14325, 39315, 110203, 108898, 68608, 103734, 32644, 105970, 30309, 34388,
    34675, 25287, 103852, 40248, 154271, 7068, 49822, 71607, 137493, 154287, 96569, 154289,
    148503, 63656, 47915, 64138, 41913, 53092, 97590, 830, 34508, 46486, 61213, 30905, 50987,
    39597, 62879, 145859, 1704, 154305, 154335, 7328, 154350, 20534, 51615, 20128, 47322, 141825,
    78355, 7740, 105323, 124516, 154365, 135303, 2500, 32502, 154369, 49592, 3050, 119962, 154396,
    66510, 154408, 42314, 146221, 154418, 110398, 115355, 154433, 127592, 16344, 128979, 86377,
    24864, 154457, 154475, 5302]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [45993, 33659, 54019, 19400, 144085, 50346, 17965, 22316, 154486, 71881, 53126, 87104, 126836,
    145329, 137493, 141524, 34702, 35032, 79129, 92690, 41707, 20743, 34588, 34388, 23554, 76767,
    39897, 63295, 25287, 154335, 98646, 141825, 78355, 26594, 19101, 103852, 2500, 113872, 24466,
    15180, 154207, 63925, 3050, 23017, 60068, 2011, 42314, 86377, 154500, 154524, 154243]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [45993, 33659, 55405, 19400, 60999, 17272, 59567, 206, 111524, 50875, 34238, 119076, 23798,
    14243, 71607, 374, 14940, 18015, 154535, 20272, 2569, 66332, 39063, 62896, 34675, 67761,
    111643, 22056, 145859, 1704, 154544, 62118, 25287, 20534, 103852, 124516, 86004, 15659,
    121548, 56332, 49592, 68891, 47427, 20700, 67085, 154567, 146221, 154418, 90271, 154590,
    154216]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [46, 45993, 33659, 13572, 31237, 17175, 5506, 19376, 19400, 55376, 134737, 21582, 21540, 154595,
    38852, 144085, 134155, 126836, 21927, 50346, 153190, 81773, 90771, 76537, 78257, 17965, 18773,
    61033, 154609, 22095, 39148, 76767, 141696, 25480, 85006, 46671, 97301, 153182, 79129, 13679,
    141524, 861, 6829, 145329, 153224, 153166, 34702, 39063, 5939, 35032, 72141, 120924, 34238,
    24320, 67761, 19645, 87104, 63314, 92690, 41707, 109265, 36032, 61212, 95485, 34774, 39033,
    46738, 144977, 39897, 91632, 144999, 76797, 9473, 26561, 62118, 86059, 134417, 79184, 145427,
    63076, 40327, 154207, 63480, 114195, 2011, 42028, 154626, 53625, 62451, 2285, 153378, 137233,
    3022, 153202, 5899, 967, 47180, 46332, 23554, 18015, 154643, 154664, 60604, 21706, 77210,
    154683, 126981, 20128, 98646, 96986, 145830, 19101, 26427, 63190, 98158, 113872, 15180, 20642,
    61469, 63925, 73706, 105681, 154698, 153812, 42013, 153374, 73099, 79589, 154716, 118137,
    60538, 8955, 42314, 123073, 154725, 83058, 3833, 106689, 85690, 154744, 16254, 153426, 77547,
    154023, 119011, 153620, 154759, 154775, 43593, 154038, 154051, 74715, 154794, 21252, 80115,
    154806, 154826, 153687, 123676, 37573, 154840, 79012, 154092, 154856, 154868, 154887, 154904,
    154243, 25034, 153661, 153677, 154925, 124506]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26, 5574, 49157, 13645, 59538, 97284, 134177, 60851, 61052, 18705, 81628, 153568, 134200,
    46466, 25468, 124163, 609, 72280, 67085, 23017, 78464, 36324, 9464, 42073, 19421, 154932,
    19721, 1046, 24527, 1207, 154958, 56370, 141729, 1741, 105348, 52564, 113912, 153357, 103919,
    82362, 24129, 104230, 153565]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [134816, 26, 49157, 60851, 97284, 71881, 14371, 918, 34081, 34104, 23017, 5658, 19721, 33531,
    1207, 154958, 154335, 105348, 40257, 24466, 154369, 20743, 52564, 113912, 60068, 144894,
    147023, 125359, 154524]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 5574, 136486, 13645, 134177, 76643, 97284, 52829, 81628, 90465, 18705, 103303, 46466,
    25468, 19421, 81172, 154932, 918, 14371, 609, 119046, 67085, 23017, 154968, 153568, 19737,
    46486, 31805, 1046, 154958, 81516, 47330, 15659, 24466, 154369, 20743, 52564, 113912, 154988,
    62308, 144894, 154524, 155000]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [134816, 50281, 49157, 46186, 60851, 17272, 97286, 39697, 60999, 81628, 918, 147816, 124163,
    34081, 34104, 609, 67085, 22340, 129, 5658, 59538, 55724, 19721, 34588, 34034, 153785, 101762,
    105348, 68908, 20700, 52564, 153295, 146221, 155011, 62256, 36809, 28219, 125359, 153647]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [134816, 45993, 33659, 5574, 61767, 49157, 19376, 5506, 19400, 49170, 50863, 55724, 46186, 5793,
    153190, 60999, 19509, 23798, 153728, 17272, 38852, 22095, 55742, 25528, 60861, 59567, 87,
    59538, 127395, 81773, 67761, 148434, 101442, 5658, 81837, 31977, 30775, 46172, 154535, 13896,
    374, 918, 14243, 34650, 85023, 81628, 14940, 34588, 147816, 18015, 34034, 130131, 87104,
    25591, 76767, 46742, 34238, 61248, 59923, 68908, 2569, 66332, 46487, 66020, 24527, 19641,
    155039, 50458, 111643, 97890, 7253, 91631, 53146, 155040, 62015, 19101, 51322, 153874, 68852,
    34982, 66149, 35315, 15256, 20700, 67085, 60762, 41468, 103352, 155059, 153239, 24748, 55039,
    41561, 5984, 62896, 1127, 153593, 15532, 1207, 35032, 49745, 55530, 96878, 91608, 141729,
    62118, 40165, 76957, 97769, 77223, 135303, 153277, 86004, 105348, 15659, 47020, 56334, 80001,
    41075, 41720, 36438, 51737, 126010, 154567, 47558, 55589, 8146, 92978, 101957, 112087, 155085,
    153328, 146221, 42522, 64562, 114905, 155095, 155107, 153708, 10514, 153426, 155126, 109587,
    154023, 155141, 155157, 154068, 91995, 11729, 130100, 155171, 48720, 37573, 4917, 154092,
    155197, 125359, 23868, 155208, 58831, 155220, 85409, 155240, 155258, 154216, 155272, 153647,
    65190, 12682, 124006, 155285, 45727, 153521]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [13528, 13572, 17175, 126899, 61033, 110452, 60703, 78257, 5746, 38707, 153166, 31515, 31070,
    46464, 25470, 39697, 81850, 72239, 154207, 68891, 8895, 134330, 136843, 80578, 19423, 55754,
    19938, 34545, 95485, 47180, 54560, 67845, 81930, 145830, 63190, 114854, 147923, 153306, 41489,
    98420, 67347, 114772, 153542]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [46, 13528, 17175, 78257, 110454, 50875, 67665, 861, 153745, 19834, 68891, 25480, 19938, 19737,
    47180, 54560, 124516, 63190, 15075, 32502, 121548, 20272, 114854, 147923, 47427, 95013,
    142468, 153620, 154590]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [46, 153143, 17175, 78257, 21540, 50346, 110452, 124163, 144085, 153166, 861, 5939, 39697,
    153747, 19834, 81850, 154207, 73667, 46115, 25480, 61033, 21582, 19938, 39063, 120924, 26309,
    47794, 63190, 114854, 7981, 36046, 2011, 42314, 153620, 155307, 107401, 155325, 154110,
    153677]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [13528, 13572, 13560, 126899, 60703, 86113, 110452, 122159, 153166, 79155, 38707, 103669, 46464,
    25470, 19423, 31594, 55754, 861, 67665, 81850, 147860, 154207, 68891, 110858, 31515, 33531,
    61213, 34545, 14166, 54560, 155335, 35088, 32502, 121548, 113872, 20272, 114854, 147923,
    95013, 138282, 100542, 154590, 84394]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [17175, 49157, 13560, 136486, 33677, 17126, 55431, 69, 33706, 25192, 33405, 46209, 175, 186,
    97301, 30775, 96623, 97316, 155350, 22316, 46132, 206, 50908, 5710, 29775, 49460, 332, 71966,
    50893, 19498, 46186, 21540, 19509, 134155, 21935, 153736, 33531, 19737, 26073, 67643, 103734,
    32644, 830, 34508, 155368, 144177, 14325, 17564, 120826, 148479, 110203, 81790, 429, 6255,
    60873, 120839, 39402, 155384, 144725, 17762, 26084, 155395, 85769, 149282, 46555, 67805,
    155417, 78134, 53236, 103755, 25987, 61884, 6521, 150295, 30905, 50987, 628, 34253, 150113,
    90118, 19694, 39484, 155424, 39518, 62961, 155446, 72320, 19860, 120855, 149267, 81494, 61373,
    77898, 79988, 14156, 61312, 96862, 96939, 145846, 141796, 91648, 40071, 1759, 90957, 40240,
    154263, 92636, 155470, 62120, 154335, 19103, 124516, 102176, 72572, 121548, 155479, 24466,
    81989, 29944, 22767, 1353, 39947, 155503, 97208, 145859, 1704, 76797, 150423, 155518, 91631,
    141825, 78355, 7708, 111948, 127315, 7499, 77064, 139317, 41041, 20272, 155528, 155551, 69139,
    20743, 56826, 114221, 122961, 135094, 60754, 24735, 30390, 42028, 136113, 73633, 1675, 54633,
    26184, 155563, 155575, 155594, 121628, 26393, 7473, 85050, 41668, 112007, 8437, 15786, 90175,
    9575, 20321, 155605, 82558, 51218, 126094, 124752, 109112, 71772, 150864, 64151, 68090,
    155625, 56519, 155644, 87700, 50501, 20970, 155659, 155666, 69065, 155063, 113927, 8154,
    155680, 27280, 15930, 155709, 77136, 8169, 155722, 47655, 68123, 2229, 115845, 57436, 155732,
    155753, 154716, 2281, 103822, 7629, 56246, 95542, 80006, 90153, 77357, 155762, 110814, 127021,
    73697, 66364, 60059, 155776, 69231, 31102, 155803, 135733, 119930, 15831, 115874, 54798,
    20361, 154396, 110679, 155820, 67312, 109336, 66487, 66510, 78933, 126176, 118117, 20882,
    3221, 122290, 64163, 155825, 95850, 97807, 155849, 73538, 93121, 101634, 110498, 73596, 35624,
    49983, 48068, 104724, 55055, 51975, 33317, 155868, 111900, 99044, 2743, 155878, 155893, 15887,
    18344, 155918, 155924, 66623, 155944, 155966, 155980, 155984, 156010, 21073, 156019, 48201,
    156034, 156055, 42613, 156079, 156080, 156100, 30487, 67115, 88279, 156120, 156137, 156147,
    156163, 156181, 99685, 156196, 88419, 93547, 156216, 156238, 156255, 90271, 156265, 43400,
    116609, 156280, 156291, 156312, 156330, 48463, 156348, 156357, 83320, 151672, 28311, 127592,
    43650, 156383, 116859, 33086, 156394, 77601, 85958, 156400, 156429, 104172, 156444, 83565,
    58229, 146926, 156450, 118442, 112844, 156477, 90348, 156493, 151878, 156503, 156525, 156529,
    11485, 156545, 156568, 156579, 156598, 94164, 44296, 156619, 156638, 156650, 156656, 156680,
    124530, 156692, 154500, 4970, 156713, 156726, 75341, 156750, 12030, 156763, 120538, 152255,
    154475, 156780, 156796, 147173, 136928, 118561, 75507, 75543, 156806, 58874, 152372, 156826,
    156832, 156863, 129194, 45071, 104377, 29177, 75800, 45111, 80142, 156868, 156894, 156896,
    65021, 156913, 156938, 156954, 23889, 147495, 38257, 156964, 84400, 111078, 12636, 108130,
    156991, 156998, 157016, 122536, 157027, 143317, 45302, 152619, 157043, 157063, 157083, 52748,
    157097, 157111, 157131, 157149, 152702, 157163, 157168, 157189, 70508, 157213, 108403, 157218,
    157239, 157248, 152816, 134031, 157272, 157292, 152927, 157302, 157315, 103221, 157338,
    122583, 65762, 113668, 157354, 23453, 157362, 153064, 31479, 157377, 157397, 157412, 157432,
    71366, 121525]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [12, 46018, 21952, 32675, 32465, 94612, 13878, 17208, 18810, 25480, 5658, 110155, 103365, 55724,
    21582, 59574, 46056, 153190, 38852, 307, 153716, 150019, 61108, 5747, 61053, 13924, 72191,
    125461, 46567, 130556, 144926, 918, 861, 25707, 124985, 113745, 14019, 51082, 157444, 157459,
    17297, 6571, 22617, 46486, 61213, 22133, 131067, 25726, 92316, 150180, 34358, 34388, 34675,
    22701, 7312, 24014, 988, 34334, 72289, 25610, 34650, 6829, 1404, 47294, 53092, 97590, 50472,
    101674, 137157, 40059, 103381, 126952, 1450, 125838, 26561, 7026, 120929, 150485, 153860,
    62015, 153793, 150529, 9024, 41707, 68891, 8469, 115920, 131408, 2550, 49603, 114178, 23017,
    66332, 115799, 91362, 128475, 64078, 157477, 39117, 39135, 51291, 141729, 157502, 57036,
    56281, 145830, 72476, 119790, 49592, 154207, 92690, 82069, 36438, 3050, 67085, 2569, 153812,
    150766, 157508, 96569, 55575, 68984, 79466, 157526, 47915, 157541, 77123, 87608, 9360, 140445,
    26922, 47117, 150661, 111585, 157563, 97816, 73890, 41539, 98935, 66579, 2945, 47139, 67475,
    26965, 36601, 24786, 98522, 27533, 69401, 42314, 157572, 157584, 42356, 157607, 146221,
    157631, 123102, 157642, 157651, 153984, 157676, 95924, 154014, 157694, 71310, 27914, 157704,
    99701, 154739, 114392, 157714, 77547, 157738, 157746, 138282, 109591, 153444, 154023, 116650,
    157762, 154433, 62287, 58030, 157788, 157801, 157820, 4241, 157832, 116837, 157846, 23184,
    157868, 43983, 148414, 128979, 151933, 157881, 157902, 155172, 157907, 122469, 4917, 62308,
    79012, 153482, 154092, 75233, 157932, 44580, 157948, 154127, 157954, 5223, 86047, 157976,
    149502, 157998, 5406, 158013, 104396]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [54019, 55405, 18773, 87, 78257, 60851, 227, 17329, 31323, 17429, 21552, 25499, 130740, 79094,
    61334, 78093, 49255, 33845, 54641, 78147, 46671, 158029, 81837, 52531, 91608, 21706, 31592,
    81174, 38926, 13964, 150308, 150330, 158043, 94713, 101374, 150140, 102432, 122313, 52590,
    79054, 71916, 29835, 54805, 76871, 66020, 34774, 60578, 14976, 98559, 96692, 2056, 47498,
    73490, 27257, 47088, 98415, 158050, 60101, 47637, 158075, 105591, 51957, 73086, 158081, 53653,
    151019, 3495, 158101, 85266, 16344, 158123, 117209, 5302, 129264]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [46, 134816, 54019, 55405, 46007, 158140, 18696, 130740, 79094, 51143, 101481, 21552, 25499,
    119076, 53126, 50325, 76469, 55785, 141675, 141524, 374, 13749, 263, 158157, 158163, 13904,
    338, 13832, 62783, 5881, 34554, 30123, 1041, 25728, 158190, 96798, 21740, 158197, 92935,
    20056, 80282, 153209, 5995, 91327, 1293, 103529, 92555, 26318, 101765, 112205, 9054, 36479,
    69196, 158210, 31120, 69741, 158238, 158255, 158268, 158284, 142540, 18456, 158302, 147106,
    133407]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [46, 54019, 46007, 18696, 18773, 79094, 25499, 87, 78257, 126836, 76469, 17329, 61348, 338,
    18745, 145329, 72050, 55510, 50325, 49255, 46671, 53126, 80282, 150330, 81837, 52531, 27449,
    71951, 62783, 141675, 81174, 54641, 5881, 32694, 150140, 21706, 78384, 63633, 31120, 29833,
    20056, 5995, 71559, 54805, 76871, 30123, 34774, 39469, 14976, 76914, 131236, 101765, 103854,
    20771, 158197, 71400, 30267, 71737, 158313, 71033, 77460, 57248, 63811, 110891, 158326, 18456,
    158344, 58143, 29154]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [134816, 55405, 158140, 18698, 87, 130740, 21552, 18773, 60861, 23798, 50327, 227, 158362,
    13904, 84983, 14243, 80176, 72257, 76469, 33845, 119076, 81837, 20056, 150308, 46671, 158029,
    63915, 90061, 13832, 55785, 31592, 78147, 30123, 54664, 101374, 91608, 158370, 158210, 158397,
    71916, 80282, 153209, 54805, 53221, 76871, 5881, 66020, 67439, 60578, 87376, 131187, 26318,
    25289, 158404, 158421, 30267, 127834, 92933, 158313, 158443, 73802, 15870, 139421, 151068,
    158452, 158473, 133407, 44735, 158488]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 46, 134816, 46018, 21952, 54019, 55405, 46007, 158140, 46123, 137, 18696, 21552, 25499,
    55785, 141675, 50325, 76469, 17208, 18810, 51143, 51080, 101481, 157446, 33923, 46257, 13832,
    62783, 65902, 46201, 22133, 6880, 131067, 25630, 14044, 39346, 50842, 19549, 14296, 150150,
    13749, 263, 13924, 72191, 67665, 14371, 20056, 46290, 80282, 62032, 53092, 97590, 72289,
    25610, 5881, 34554, 34388, 30123, 1041, 34675, 127926, 25728, 488, 158190, 158157, 158163,
    22701, 67721, 158507, 96798, 66104, 21740, 57018, 26294, 32029, 36438, 153812, 51039, 51176,
    39117, 39135, 153209, 5995, 112132, 112154, 101683, 47741, 150460, 25289, 150503, 103854,
    20262, 150543, 112205, 47427, 115920, 127732, 49613, 36479, 91362, 60068, 9219, 66450, 55575,
    158197, 153844, 78988, 157541, 92935, 116020, 69521, 21830, 158527, 88061, 158238, 158542,
    27775, 158559, 158570, 158268, 158589, 158604, 158612, 62287, 93656, 158625, 158645, 151933,
    91107, 158659, 107675]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [29, 13535, 110155, 103365, 25480, 5658, 13904, 338, 307, 84972, 153716, 76510, 19945, 19726,
    46486, 91327, 61213, 1293]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [24157,29,13535,13904,348,19945,19726]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [24159, 13535, 110155, 78271, 13918, 338, 19945, 1293, 53126, 52531, 131236, 158677, 117214]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [24157, 29, 103365, 60861, 13904, 348, 19726, 91327, 119076, 158029, 131187, 60642, 85273]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 46, 46007, 21952, 46018, 54019, 18696, 25499, 46115, 61862, 25480, 76469, 18745, 17208,
    13878, 50325, 153568, 21608, 81174, 29833, 110155, 78271, 307, 17329, 141524, 338, 76537,
    46056, 38852, 33923, 13832, 72050, 76587, 61348, 101481, 263, 71951, 141675, 6880, 148450,
    65902, 131067, 130556, 53126, 52531, 39346, 23753, 62783, 67665, 14019, 46567, 22802, 13749,
    157459, 46290, 80282, 34358, 51039, 54805, 1293, 22617, 6132, 20056, 145329, 34388, 1041,
    22703, 47741, 96798, 69196, 13924, 55724, 97590, 25610, 6829, 46486, 30123, 32694, 15551,
    158693, 112132, 137157, 150460, 158710, 131236, 101765, 78438, 2550, 67267, 63506, 20771,
    158197, 101837, 77460, 63811, 916, 988, 39117, 76839, 158157, 103381, 51291, 126950, 126142,
    76914, 98077, 32029, 158726, 50588, 82012, 7740, 103854, 150543, 112205, 47427, 115920, 36438,
    3050, 140792, 59799, 2593, 1935, 158745, 66450, 68984, 63633, 71737, 140825, 157541, 31120,
    97243, 158762, 141269, 3213, 158772, 60118, 73906, 85200, 98541, 27348, 42270, 42314, 157617,
    157642, 145189, 158798, 9994, 27775, 158570, 158589, 158805, 118828, 158326, 126453, 158823,
    157801, 158344, 158844, 151825, 130074, 158855, 158877, 158880, 158898, 158927, 100105,
    158936, 158958, 80451, 151933, 157881, 157907, 158968, 62308, 157932, 44580, 107675, 5300,
    29154, 84276]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [79094, 126836, 5658, 292, 61114, 72191, 46609, 49227, 51082, 18810, 153716, 124985, 144162,
    150330, 26022, 21706, 27449, 33952, 92316, 150140, 14976, 101674, 115799, 54641, 17467, 35018,
    39469, 1404, 63141, 111693, 47745, 87377, 154683, 114843, 120929, 150485, 153866, 20205,
    24014, 78384, 153812, 150766, 77414, 64078, 158978, 146221, 157676, 149200]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [24159, 13535, 134816, 158140, 49227, 32522, 55785, 144162, 38952, 51143, 9219, 144561, 159002,
    158677, 91107]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [24159, 55376, 130779, 292, 46609, 49227, 114677, 39063, 6646, 119505, 150140, 32522, 54641,
    17467, 35018, 38952, 90465, 59878, 87377, 26294, 154683, 114843, 24014, 36479, 3101, 159011,
    159029, 9219, 77414, 64078, 71750, 62285, 19241, 144561, 77621, 158677, 91107]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [134816, 46201, 79094, 292, 55785, 158140, 72191, 21552, 153716, 22133, 51143, 25630, 150150,
    25728, 13904, 61213, 21740, 18810, 5658, 34334, 119504, 67721, 158507, 66104, 141729, 20205,
    20262, 2569, 36479, 115799, 153812, 9219, 150916, 158978, 146221, 158238, 158255, 62287,
    91107, 122469, 133407]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 134816, 158140, 46018, 21952, 55405, 18698, 21552, 129, 5636, 5658, 50327, 84983, 18810,
    94612, 76469, 31515, 68506, 31592, 71916, 103365, 60861, 153716, 227, 374, 13904, 55742,
    59574, 153190, 46257, 62783, 80176, 159049, 51143, 158362, 13749, 90061, 55785, 6908, 25630,
    46201, 22133, 144926, 119076, 158029, 14044, 32523, 13832, 14371, 113745, 125461, 79109, 263,
    17297, 20056, 150180, 62032, 51176, 76871, 91327, 6571, 14086, 80282, 14243, 34554, 34675,
    22701, 112152, 21740, 9054, 72191, 21582, 53092, 72289, 34650, 5881, 61213, 54664, 101421,
    72375, 101683, 40059, 131187, 26318, 150503, 20205, 47396, 153793, 141601, 94853, 158404,
    92933, 99151, 73802, 139421, 851, 34334, 34437, 39135, 158163, 87376, 159069, 26294, 105622,
    54734, 25289, 129998, 154350, 7026, 56281, 153860, 26409, 49592, 141235, 59982, 77315, 140757,
    41117, 49613, 36479, 91362, 153812, 60068, 149916, 54920, 158210, 55575, 66479, 30039, 78988,
    77123, 158397, 141282, 158443, 115715, 64264, 98841, 64314, 126203, 104689, 157572, 42356,
    159077, 149675, 159088, 146221, 88061, 53719, 158559, 159105, 158612, 99502, 158452, 159127,
    114392, 159142, 157738, 138282, 157762, 62287, 58030, 158645, 16346, 159155, 158473, 159173,
    5223, 44735, 16615, 152326, 159185, 75525, 159203, 103058, 159221, 159243, 16627, 84169,
    159261, 22273]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [130740, 23798, 25480, 14063, 150017, 13924, 159267, 53193, 157444, 17208, 307, 25707, 71993,
    150308, 54520, 91608, 63915, 134834, 25726, 101374, 60578, 50472, 8469, 78147, 52832, 15505,
    67439, 148363, 14607, 101558, 47294, 126952, 1450, 158710, 125838, 7312, 76915, 101577, 97769,
    82069, 36438, 158370, 23101, 157477, 159292, 42314, 157694, 145566]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [24157, 29, 46, 46007, 53193, 23752, 71993, 141675, 59866, 101481, 153844, 60642, 93656, 107693,
    159300]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [46, 65902, 130740, 14063, 141675, 46007, 13924, 25499, 307, 131067, 101481, 14296, 6880,
    158190, 338, 46486, 96798, 17208, 25480, 988, 14178, 67721, 158507, 57018, 158710, 145830,
    92690, 112205, 8469, 36438, 127732, 8031, 153844, 159292, 42314, 69741, 158268, 157714, 93656,
    18456, 151933]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [24157, 49170, 29845, 14063, 159265, 53193, 111227, 34588, 97576, 14179, 101374, 23752, 78147,
    52832, 59866, 15505, 79155, 7312, 26196, 76915, 32029, 101577, 97769, 112205, 122927, 81304,
    36430, 153844, 23101, 157477, 141204, 60642, 93656, 151935, 159327, 107693, 159342]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [46, 54019, 21952, 126836, 30728, 21914, 13878, 25468, 71881, 110155, 55698, 17329, 134155,
    19421, 25480, 33405, 79094, 25577, 135026, 29833, 61114, 81174, 159353, 141524, 78257, 19605,
    38852, 18733, 21927, 55724, 50908, 157459, 19465, 154595, 140043, 31910, 861, 97590, 96862,
    76871, 13964, 26073, 1293, 39033, 79129, 19645, 110203, 52911, 72320, 72050, 19754, 46671,
    628, 46609, 34358, 159374, 155384, 19860, 78866, 15551, 81516, 35018, 23767, 150330, 6521,
    150293, 150260, 145329, 6007, 52531, 78093, 6541, 70923, 34508, 6829, 54805, 130556, 150140,
    26084, 126855, 53126, 67008, 62895, 79988, 39117, 34774, 61884, 54641, 46733, 60491, 134259,
    46486, 101674, 111905, 21706, 47731, 158506, 47745, 92666, 35193, 159389, 40240, 24466,
    154369, 15180, 122231, 29944, 115550, 19062, 122846, 76914, 26594, 159406, 134379, 24014,
    26434, 35214, 7078, 115232, 98158, 34964, 68852, 103411, 77280, 63076, 115944, 23017, 20767,
    30278, 157526, 127942, 64138, 153953, 154408, 159418, 54439, 73633, 15972, 46738, 40042,
    96798, 67752, 7580, 87377, 76797, 135771, 80255, 7632, 155575, 158710, 154683, 154335, 7328,
    79184, 96692, 56246, 159438, 145657, 82012, 96819, 7740, 20550, 105297, 159449, 72751, 77009,
    137118, 56673, 7499, 139317, 95540, 154207, 92690, 41707, 159464, 159472, 91357, 61469,
    159488, 109033, 82071, 3056, 27114, 2550, 114188, 159517, 9564, 159011, 67267, 119683, 31102,
    18197, 153824, 159534, 15831, 64078, 68984, 20361, 159543, 154396, 8636, 54942, 159567, 30298,
    72966, 53579, 41913, 22878, 87608, 47959, 3213, 71031, 71047, 119984, 47655, 42020, 18344,
    69087, 159574, 26965, 52590, 29958, 111712, 129923, 59900, 157502, 125946, 95530, 96627,
    24388, 7708, 24403, 145830, 62015, 150527, 87020, 66261, 66130, 153902, 85050, 35343, 63863,
    20642, 159597, 150543, 150586, 63432, 1899, 63480, 159615, 20743, 128475, 60068, 137493,
    99040, 79377, 32665, 154287, 96569, 93088, 51431, 158199, 63630, 51801, 109112, 159630,
    158762, 159637, 68094, 159663, 22072, 115845, 154716, 51539, 103822, 22385, 86059, 8330,
    155040, 63841, 56698, 150723, 77342, 8465, 118160, 126010, 36046, 126056, 96282, 125418,
    150798, 150626, 2779, 120974, 41413, 98306, 47637, 77136, 67485, 155918, 95881, 150956,
    159671, 42314, 159689, 159706, 57472, 42325, 48152, 159721, 159742, 158978, 157617, 159754,
    159764, 91800, 145189, 159778, 145215, 159803, 159815, 159825, 159850, 151081, 153984, 159857,
    88082, 88099, 159886, 88138, 159890, 159908, 137875, 53752, 142253, 123139, 42754, 106325,
    158101, 156080, 93373, 120303, 159926, 159938, 95597, 123234, 114949, 18431, 159957, 115266,
    57874, 159969, 88419, 93610, 159995, 160008, 160018, 160046, 160060, 160078, 160089, 55304,
    154051, 50061, 88610, 160107, 160117, 90318, 43650, 160139, 10828, 151719, 160149, 160166,
    160178, 104154, 4414, 4458, 52134, 160203, 160215, 160237, 52157, 160246, 160259, 160272,
    160292, 127169, 160318, 126670, 52181, 160325, 104882, 160348, 151825, 160354, 160383, 160399,
    77633, 158855, 160402, 104230, 151891, 104264, 160419, 160444, 115071, 154826, 37154, 89018,
    160452, 94137, 160477, 151933, 160480, 160504, 160518, 160543, 86377, 155172, 153687, 122101,
    140188, 160544, 152125, 160574, 11780, 152133, 160590, 160605, 156664, 107458, 160613, 62308,
    107505, 92096, 11859, 160639, 154092, 160644, 154110, 160661, 152229, 160686, 160701, 160713,
    105064, 75424, 136862, 160735]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [148869, 160740, 91307, 124391, 90457, 37941, 12333, 160752, 125590, 152405, 84276, 160776,
    144318, 5442, 75944, 38216, 160795, 65096, 160809, 160819, 160840, 160862, 153647, 160864,
    160893, 45250, 12682, 62342, 122536, 152548, 143307, 160911, 154243, 12751, 160913, 152627,
    160937, 154156, 126774, 160956, 78710, 160966, 157111, 29298, 157123, 160991, 157163, 89731,
    31445, 160992, 84701, 161018, 161031, 12970, 161052, 18652, 161064, 84730, 71688, 110142,
    127725, 79957, 45832, 104553, 157377, 108754, 52453, 25118, 89985, 122041, 101156, 161082,
    23917, 161090]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [19376, 19402, 13572, 17175, 55376, 17126, 50346, 94612, 81773, 136486, 60446, 18773, 54191,
    23753, 21540, 22300, 19564, 33785, 97301, 154932, 19498, 19549, 49456, 76537, 13679, 153716,
    46095, 33845, 76508, 61033, 72191, 153182, 21582, 307, 46393, 141137, 153192, 110169, 358,
    17965, 61157, 152, 97571, 50893, 38976, 150069, 125641, 101474, 6220, 72353, 19916, 39063,
    72107, 39148, 110177, 6843, 90465, 52829, 150157, 25707, 34253, 126887, 76690, 87104, 6735,
    35032, 154958, 154609, 161113, 14217, 150248, 918, 38902, 1116, 23554, 14371, 22489, 52927,
    119046, 34535, 61212, 1586, 6132, 150232, 63314, 39897, 34702, 906, 39007, 62953, 144979,
    59681, 91632, 7247, 125648, 114843, 131165, 149891, 26427, 17866, 145427, 23002, 114195,
    154968, 63999, 49981, 36601, 13924, 39686, 97638, 150059, 31051, 91327, 47180, 110295, 150164,
    111693, 154305, 154551, 150443, 50403, 72516, 26309, 62118, 54736, 134417, 126996, 161124,
    121784, 98077, 147917, 114127, 90957, 78325, 1550, 115640, 49822, 150371, 26472, 67040,
    161142, 24589, 21767, 153941, 69154, 73293, 112047, 23833, 150737, 140799, 154698, 153812,
    150775, 121875, 68565, 77414, 101593, 2090, 161161, 105731, 150864, 73023, 20420, 86261, 2285,
    150180, 1247, 5899, 124985, 68796, 60604, 92596, 128403, 26282, 26561, 34859, 150485, 150508,
    153866, 79349, 19101, 17672, 63190, 70866, 30000, 15734, 112202, 47026, 161168, 110800, 69139,
    105681, 60623, 150406, 26725, 57341, 36096, 161185, 101827, 71400, 126095, 57170, 161205,
    131467, 153855, 161230, 33605, 64100, 98784, 104003, 119981, 3234, 42013, 154626, 124296,
    161232, 47139, 73086, 151019, 161263, 52023, 161270, 93426, 3833, 71318, 60958, 151570,
    127547, 154775, 43593, 151672, 16317, 10768, 161284, 161305, 161316, 161333, 127618, 43881,
    77621, 161352, 4754, 95061, 161364, 161379, 37573, 79012, 144894, 152181, 147023, 161406,
    152214, 161419, 161430, 154127, 154137, 107905, 161447, 81088, 113337, 154868, 45236, 152515,
    154524, 161469, 152586, 161472, 154178, 161493, 124506]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [13535, 33659, 26, 33677, 52494, 150001, 13645, 153568, 134737, 139297, 25728, 20487, 141696,
    90771, 23589, 6587, 153224, 46466, 79118, 153915, 125042, 134228, 113852, 19737, 34524, 31805,
    5939, 67761, 77898, 54734, 161515, 17784, 47322, 14736, 72427, 52644, 66052, 23937, 98194,
    53026, 51218, 102275, 35529, 64090, 67294, 35552, 62451, 9443, 8955, 151662, 83644, 80115,
    105023, 48888, 45111, 153565]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [161528, 13588, 33893, 144085, 369, 33952, 31521, 46056, 153736, 111240, 247, 32522, 161541,
    76550, 6093, 161552, 104632, 22316, 71949, 18745, 14019, 46373, 76491, 141059, 34388, 130961,
    39804, 609, 62544, 6880, 161572, 24282, 81790, 68608, 158162, 105195, 50987, 61348, 161515,
    7312, 90496, 68771, 72082, 71559, 33219, 94820, 14584, 1759, 72393, 40549, 72624, 17836,
    153915, 9011, 60719, 21782, 127021, 2541, 53588, 77460, 104736, 73099, 161589, 123027, 57615,
    110745, 48463, 161611, 161616, 142744, 154840, 161636, 161656, 161672, 155001, 124079, 157149]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13535, 26, 161528, 33893, 33952, 52494, 31521, 46056, 111240, 150001, 32522, 134737, 161541,
    104632, 97284, 92323, 14019, 20487, 6093, 39804, 51065, 23589, 34388, 17984, 24282, 50987,
    79118, 161515, 17784, 90496, 153568, 134228, 18745, 78146, 68771, 113852, 46466, 71559, 31805,
    46332, 81790, 105195, 61348, 8980, 2430, 72393, 40549, 114092, 14767, 72624, 17836, 102275,
    35529, 71419, 104736, 62451, 161683, 151662, 161699, 161717, 80115, 45111]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [33659, 33677, 150001, 210, 5506, 144085, 46056, 111240, 52494, 134737, 33952, 247, 153736,
    46186, 23589, 22316, 49255, 90771, 120924, 14019, 25260, 6587, 141696, 18745, 78147, 19737,
    34388, 62787, 81790, 68608, 6689, 77898, 54734, 90496, 64090, 78115, 113852, 33531, 5939,
    19628, 105195, 61348, 149511, 24541, 9473, 161728, 17784, 114092, 47330, 23937, 153915, 98194,
    78006, 150556, 36438, 63925, 127011, 124249, 36472, 154567, 150752, 8549, 102275, 30256,
    67294, 153374, 62451, 82124, 151662, 80115, 161756, 154840, 125359, 45111, 108076, 84400]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [14, 13560, 33677, 18696, 55376, 49157, 136486, 69, 153568, 55431, 103364, 96621, 97301, 17208,
    49227, 206, 97316, 50325, 21608, 18745, 25499, 153182, 32522, 33952, 22316, 153716, 49456,
    338, 186, 111240, 307, 46077, 71949, 46132, 23753, 46056, 150113, 34388, 25707, 92316, 144176,
    50893, 153736, 72167, 13924, 33893, 393, 33983, 62544, 161772, 26022, 967, 60873, 6880,
    110185, 124985, 96054, 161781, 22802, 71559, 17467, 148450, 80499, 22617, 6132, 30905, 34253,
    61348, 916, 33531, 90465, 148479, 55510, 91648, 988, 155395, 158157, 155446, 50987, 92636,
    27449, 46290, 14371, 81790, 59659, 111693, 161806, 78947, 161513, 114843, 62120, 161808,
    19103, 69154, 119878, 158745, 101837, 63633, 8169, 77460, 136113, 85200, 72289, 96838, 5995,
    830, 158162, 22703, 161837, 39922, 155503, 1704, 51291, 97951, 126142, 86205, 141825, 155592,
    56283, 108999, 35817, 103854, 161842, 78384, 161867, 47427, 36438, 109224, 67976, 21782,
    127021, 90171, 3050, 57323, 97023, 1935, 1950, 66364, 20771, 20321, 56826, 36506, 77414,
    15295, 126095, 71737, 8057, 161884, 67312, 98289, 97243, 92763, 126176, 86831, 3221, 49983,
    63811, 104736, 62187, 33317, 57436, 2281, 98541, 64381, 156010, 161896, 157642, 48201, 161909,
    9994, 161920, 27775, 161948, 161960, 16187, 158326, 126453, 48463, 112710, 19233, 10770,
    144561, 83433, 83480, 161969, 116975, 127618, 77621, 158880, 91280, 156529, 156568, 161999,
    121101, 162005, 157907, 162021, 124530, 141122, 162036, 157932, 161636, 58616, 107563, 154137,
    12119, 162062, 29154, 29179]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [17126, 17175, 18773, 17226, 18787, 369, 358, 54191, 76491, 76508, 21540, 21582, 152, 31521,
    46186, 137004, 80700, 114677, 76837, 5899, 150248, 114127, 94631, 76537, 154932, 78146, 96939,
    111509, 23554, 71389, 97455, 144979, 91632, 26184, 162069, 92853, 155350, 34535, 39063,
    101537, 63002, 63314, 59878, 26294, 1462, 57036, 161124, 32035, 150485, 153866, 79349, 110800,
    96289, 161205, 47936, 157477, 82110, 73086, 36601, 24786, 162086, 58143, 161316, 100092,
    95105, 162109, 84126, 100338, 162120]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [24159, 55404, 17175, 46007, 175, 114677, 31521, 141675, 76508, 46186, 153192, 62783, 137004,
    76537, 5708, 263, 51039, 76837, 1066, 39063, 46567, 114127, 96939, 111509, 29902, 67665,
    59878, 26294, 129578, 131236, 32029, 32035, 79349, 114823, 20262, 162069, 2593, 8581, 155803,
    162130, 71419, 71750, 31120, 150916, 155722, 158074, 28311, 129703, 77601, 156444, 162155,
    151878, 158927, 158936, 158677, 91107, 37416, 156650]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [24159, 55404, 17226, 76491, 114677, 126876, 31521, 5708, 153192, 61157, 76508, 358, 141059,
    76837, 86605, 76537, 154932, 1066, 114127, 19549, 97552, 111509, 39063, 101537, 162170, 59878,
    26294, 131236, 32029, 32035, 79349, 114823, 162069, 90188, 2593, 96289, 162130, 161205, 71419,
    71750, 2819, 162185, 158074, 73086, 24786, 136479, 162202, 99802, 156444, 162214, 95105, 5183,
    100338, 162120]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46007, 17126, 17175, 18773, 175, 30775, 21582, 76508, 21540, 263, 120855, 5708, 292, 62783,
    76837, 149267, 114127, 2593, 46186, 96939, 29902, 46567, 26184, 90957, 31120, 155350, 61212,
    137157, 63141, 57036, 131236, 32029, 150485, 153866, 9575, 115799, 153812, 155803, 161205,
    36601, 73906, 155924, 110891, 58030, 28311, 58143, 77601, 156444, 90348, 162155, 100092,
    158927, 53932, 156579, 156650]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13535, 161528, 13588, 55376, 32522, 23753, 19554, 19521, 31521, 33952, 19549, 18787, 17226,
    18773, 358, 17208, 103364, 54191, 49227, 18745, 136486, 33893, 46393, 76491, 22316, 46076,
    111240, 76508, 50346, 46095, 110169, 61157, 46056, 114677, 97301, 153192, 154932, 71949,
    153182, 49456, 76537, 161541, 25499, 141059, 150113, 94631, 307, 139256, 72167, 6843, 161552,
    104632, 86605, 153568, 60873, 6880, 110185, 25707, 39804, 22489, 162229, 61082, 152, 33785,
    141137, 78146, 68771, 393, 33983, 126876, 38976, 33219, 24282, 161113, 61348, 348, 62787,
    90465, 162244, 105195, 111509, 14371, 39148, 6132, 62544, 162185, 72082, 39063, 101537,
    155395, 5899, 23554, 67637, 80499, 110295, 50987, 144979, 63314, 22703, 87319, 39897, 91632,
    161806, 125648, 161515, 114843, 126996, 90496, 114127, 154271, 98189, 63999, 77414, 96289,
    101837, 161161, 57170, 131467, 153855, 92763, 131525, 73086, 46290, 1247, 34412, 830, 150059,
    1090, 71559, 38902, 17467, 967, 61212, 34388, 39007, 17984, 1586, 6093, 95679, 55546, 59681,
    60604, 92596, 14584, 7219, 111693, 149105, 72393, 161124, 79325, 161808, 40549, 32035, 35817,
    78325, 79349, 7752, 134754, 23653, 72624, 17836, 77278, 68805, 67040, 161142, 153941, 135341,
    81295, 105652, 161842, 92718, 26725, 63959, 162271, 73362, 162281, 27196, 161185, 15295, 8057,
    161205, 35569, 17914, 78021, 67312, 101846, 157473, 30334, 54977, 98289, 41435, 20040, 162291,
    154626, 82110, 158074, 162307, 161232, 104736, 24786, 41586, 86261, 2285, 77160, 162331,
    123027, 161909, 161960, 161683, 16187, 16317, 10770, 144561, 136479, 58143, 161280, 37044,
    83433, 161316, 86743, 161611, 127618, 43881, 77621, 95105, 161985, 162341, 162364, 162369,
    81583, 115414, 84126, 28900, 12119, 161672, 125210, 113337, 162398, 162406, 29267, 162428,
    143452, 59336, 162443, 141055, 45505, 162448, 154178, 89864, 76224, 162477, 152850]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [13572, 19402, 29808, 50864, 81773, 5708, 71922, 22300, 61100, 6220, 34062, 61033, 1116, 31805,
    1212, 86579, 76690, 17302, 17965, 14217, 101474, 97571, 6735, 13679, 134228, 72107, 150248,
    17784, 36601, 97284, 34702, 906, 97638, 17545, 91327, 1046, 35032, 34253, 7660, 50403, 51582,
    134417, 162485, 20150, 153866, 119771, 7434, 72587, 162498, 115302, 15120, 15145, 120956,
    15734, 68565, 35529, 71419, 71750, 161230, 64100, 98784, 104007, 150864, 3234, 20420, 161717,
    162524, 154137]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [14, 24159, 18696, 49157, 50325, 50893, 916, 161781, 76690, 5708, 263, 13924, 72212, 34253, 988,
    134852, 76837, 96838, 1066, 150069, 96054, 22617, 7660, 126142, 57036, 141825, 155592, 119771,
    114823, 26427, 154365, 78218, 109224, 20869, 71750, 2819, 57436, 83480, 116975, 162540,
    162214, 100338]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [19402, 49157, 50864, 81773, 5708, 17965, 50325, 22300, 34062, 61033, 916, 1212, 97571, 76598,
    6735, 17302, 76519, 76690, 72107, 68565, 13679, 76837, 96838, 1066, 91327, 32644, 34253,
    20119, 7660, 141738, 51582, 1462, 129578, 134417, 162485, 155592, 119771, 1550, 7434, 77000,
    72587, 162498, 15145, 130568, 78218, 109224, 154288, 20869, 71750, 161230, 2817, 15316,
    121367, 98784, 3234, 9400, 124298, 49983, 64381, 162524, 162214, 162558, 74943, 154137,
    157149, 162566]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [18696, 19402, 17175, 49157, 61033, 17965, 50893, 50325, 103734, 916, 153716, 76690, 97571,
    22300, 13679, 17302, 72107, 91327, 72212, 150069, 124985, 81790, 68565, 73023, 36601, 13924,
    35032, 34253, 7660, 50403, 1462, 126142, 57036, 129578, 141825, 155592, 153866, 7434, 154365,
    15120, 145427, 9011, 110800, 109224, 20869, 98784, 3234, 9400, 124298, 49983, 161589, 64381,
    27808, 116975, 4754, 162214, 161430, 154137, 29238, 157149]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46018, 49157, 17175, 33677, 17126, 50346, 97301, 206, 60446, 33845, 94612, 46186, 21540, 22316,
    46056, 5658, 247, 46132, 18773, 155350, 19498, 46095, 13924, 307, 50893, 21582, 153716,
    153736, 103734, 144177, 92316, 429, 161552, 150113, 80700, 25707, 25726, 918, 39315, 24282,
    14217, 39518, 14325, 14019, 150232, 61212, 124985, 33219, 148479, 68608, 25260, 34253, 150248,
    17655, 6807, 39381, 25966, 33531, 17467, 34388, 78161, 32644, 62961, 599, 105195, 61348,
    34309, 154958, 71389, 81790, 30905, 50987, 72774, 19737, 1116, 150069, 63002, 7540, 154271,
    155031, 62787, 149511, 154365, 40277, 17866, 145427, 110800, 23002, 121332, 56826, 136113,
    36601, 73906, 1586, 57036, 141825, 161124, 78355, 98077, 121628, 63190, 52666, 15120, 26472,
    67040, 121548, 153915, 9024, 8437, 115920, 36438, 153812, 150406, 71400, 47498, 47936, 157477,
    98784, 162582, 8169, 49983, 42232, 62187, 73086, 57436, 155868, 2281, 82124, 67643, 150164,
    22703, 60604, 94820, 135109, 1704, 162606, 154305, 103381, 126952, 125838, 7312, 129554, 1759,
    134417, 91631, 7026, 150485, 153866, 119790, 51322, 105348, 15075, 105469, 70866, 150343,
    150371, 68805, 153920, 153941, 49592, 41041, 91743, 60059, 150766, 124269, 162619, 155803,
    115884, 51218, 41267, 36215, 161205, 155878, 67312, 8096, 126176, 53588, 42013, 124296, 47139,
    110891, 155980, 123059, 123072, 156004, 57714, 66701, 27741, 154014, 3615, 157694, 106597,
    3833, 85266, 154038, 151635, 151672, 16317, 28311, 88638, 127592, 157820, 116837, 58143,
    151733, 112866, 4754, 142744, 158880, 100092, 128979, 161379, 162109, 157907, 162021, 79012,
    37633, 125357, 154127, 154137, 162630, 162062, 141556, 29177, 84332, 108076, 84400, 162640,
    157149, 162664, 29454, 154178, 152778, 162676, 117807, 162699, 122616, 157397, 29645, 162705]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [33659, 19402, 19376, 55376, 60851, 227, 134737, 22300, 358, 72191, 76537, 49255, 13679, 52494,
    61033, 17965, 18745, 127926, 150001, 31854, 87104, 61157, 141137, 78147, 14371, 92067, 120855,
    6689, 97522, 71916, 49460, 23554, 150157, 153763, 52927, 154486, 153190, 38926, 38976, 35032,
    110177, 34702, 150059, 34535, 31051, 39063, 72107, 39007, 110295, 81837, 62879, 63314, 7233,
    103852, 26427, 49822, 150556, 24618, 8549, 53520, 57170, 150180, 23589, 5899, 62983, 47180,
    34675, 39897, 91632, 141729, 34833, 34859, 14736, 114127, 90957, 19101, 161142, 78006, 67237,
    112202, 131408, 63925, 35940, 127011, 36472, 23833, 150775, 2011, 26725, 105701, 32710,
    150704, 79589, 151019, 93530, 151515, 60958, 62287, 43593, 162732, 77621, 162155, 151944,
    162741, 50178, 147023, 154500, 4976, 45111, 23877, 162761, 118763]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [14, 13560, 55376, 18696, 136486, 21608, 18810, 50325, 55431, 33893, 25499, 72191, 69, 18745,
    175, 153182, 17208, 92067, 30775, 97316, 71951, 81837, 120855, 26022, 22802, 55510, 23753,
    90118, 149267, 96623, 186, 49460, 51082, 5710, 338, 110177, 161572, 22617, 6132, 46567,
    111693, 27449, 5995, 155395, 34675, 155446, 97208, 161513, 141729, 19103, 103854, 78384,
    31120, 77460, 72289, 61312, 96939, 71559, 32694, 158157, 162770, 137157, 161837, 145859,
    78947, 150423, 26184, 1462, 126142, 114843, 120929, 72402, 101765, 124516, 162787, 161842,
    47427, 127021, 20321, 158745, 69231, 77414, 126095, 124752, 63811, 155732, 98522, 111900,
    98543, 155924, 157642, 27758, 58030, 48463, 77621, 90348, 156493, 94070, 162155, 156579,
    29154, 45111]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13560, 18696, 55376, 17413, 23753, 22300, 136486, 103364, 32522, 18787, 76537, 33893, 25499,
    72191, 111240, 49227, 13679, 33785, 61033, 18745, 358, 17431, 17208, 71949, 46393, 19549,
    153182, 39063, 113741, 152, 609, 92067, 49456, 90465, 161572, 97571, 54191, 76508, 141137,
    23554, 14371, 97522, 33952, 34702, 72107, 111693, 26427, 77460, 338, 72289, 96939, 34535,
    101537, 5899, 110177, 97455, 19961, 6132, 155446, 39897, 90957, 19101, 161142, 150556, 112202,
    92853, 63999, 77414, 57170, 150180, 988, 5995, 150059, 155395, 47180, 39007, 6880, 22617,
    55950, 110295, 62544, 76718, 81494, 155417, 63314, 55546, 92596, 91632, 162770, 161513, 7666,
    1462, 126142, 114843, 131225, 26309, 62120, 114127, 79349, 161842, 47427, 21782, 127021,
    69154, 23833, 26725, 126095, 98289, 150864, 161232, 24786, 151019, 151515, 48463, 10770,
    162807, 116773, 156383, 161316, 77621, 161352, 94070, 74742, 53936, 161430, 12119, 29362,
    108429, 162825, 152851]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [19376, 13560, 18696, 17413, 22300, 60851, 227, 136486, 87, 18810, 13896, 17431, 46209, 61033,
    17208, 13679, 130740, 1207, 175, 30775, 49255, 101474, 38926, 51148, 46248, 5710, 71916,
    141137, 78147, 120855, 186, 72191, 49460, 96939, 66020, 47180, 81837, 90118, 149267, 34675,
    121773, 22617, 61334, 105591, 34650, 34535, 72107, 23589, 62983, 51162, 96878, 50588, 103852,
    124516, 49822, 150556, 68891, 20321, 124752, 2945, 153190, 150180, 988, 72289, 155446, 81494,
    62879, 155417, 15021, 91632, 1357, 128403, 145859, 78947, 150423, 26184, 141729, 56281, 40257,
    7068, 77047, 32502, 21767, 78006, 112202, 47427, 71607, 15786, 127021, 67085, 23833, 73697,
    54415, 32710, 9326, 150864, 104724, 155732, 111900, 85200, 151019, 9969, 151171, 116523,
    62287, 58030, 156383, 74742, 152097, 156680, 154500, 4976, 5302, 38021, 45111, 29362, 162837,
    118763, 162851]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [134816, 46018, 55405, 23798, 30728, 21914, 94612, 25470, 50875, 103365, 38800, 227, 19509,
    19423, 5658, 175, 130740, 140043, 71916, 71968, 31592, 150017, 55767, 60861, 374, 247, 153190,
    145743, 153728, 21582, 5710, 17297, 283, 5793, 25577, 95220, 916, 53092, 14156, 54805, 38926,
    91327, 67643, 155039, 154535, 46742, 14325, 139297, 120855, 80176, 108888, 81837, 150127,
    159267, 150180, 556, 39402, 162864, 101421, 149267, 155335, 15505, 162885, 150308, 6523,
    150293, 31750, 14243, 1116, 158029, 61334, 65983, 72089, 830, 34650, 76871, 144926, 101374,
    155395, 53205, 119076, 72343, 150164, 77898, 39135, 66020, 103755, 78147, 150038, 62953,
    113793, 61213, 50472, 7155, 91608, 112152, 67720, 101558, 29960, 162907, 62447, 154263, 32502,
    121548, 56332, 20229, 22767, 68796, 87376, 154544, 134352, 7312, 162924, 24388, 76985, 72624,
    35212, 98116, 77047, 150371, 73166, 47020, 34982, 145427, 162929, 59955, 68891, 82397, 9201,
    157508, 154289, 41864, 119962, 32710, 47572, 102462, 73881, 30390, 19641, 15021, 21740,
    162952, 98559, 7629, 103831, 162972, 87411, 129998, 1768, 154350, 2461, 91631, 95534, 76915,
    79325, 135817, 101730, 121628, 97769, 20205, 105323, 124516, 153874, 102171, 67864, 72774,
    137100, 98131, 7499, 139317, 72866, 15245, 153793, 9024, 162990, 163002, 81304, 141601, 54897,
    127011, 67085, 2569, 66332, 66347, 57107, 2628, 73714, 126010, 61490, 150752, 109288, 126056,
    2676, 18197, 148503, 61509, 163013, 66479, 158421, 163029, 79466, 54955, 155820, 53579, 51854,
    2841, 157477, 77123, 66510, 150862, 78933, 20882, 3237, 15365, 155644, 60762, 15887, 8821,
    80568, 157563, 102432, 92660, 7576, 51201, 19062, 150423, 141729, 86564, 26561, 35741, 125959,
    163047, 163057, 1838, 72476, 149896, 31383, 7473, 15120, 153920, 36360, 35315, 73212, 20272,
    47427, 71607, 131408, 73293, 42117, 49613, 51737, 68915, 150771, 47480, 8581, 54920, 109116,
    163079, 155874, 20394, 51451, 63656, 47915, 47936, 115897, 86235, 82423, 68090, 92933, 9345,
    56927, 69067, 8146, 163101, 155680, 163119, 86059, 155040, 86792, 61469, 68908, 163123,
    112040, 150737, 115795, 8549, 121874, 163141, 120974, 159567, 2817, 2200, 98784, 41413,
    163164, 32201, 73490, 155659, 97818, 123013, 159292, 159706, 82697, 157572, 93247, 9748,
    163176, 163197, 149675, 149704, 163205, 163228, 82775, 155984, 163239, 116130, 163248, 146221,
    132038, 163271, 159764, 64535, 57666, 163287, 9948, 163303, 55126, 156055, 3495, 163313,
    106285, 130608, 154014, 163331, 163356, 163366, 138001, 163379, 93407, 64753, 163392, 163409,
    42833, 163429, 42892, 99430, 16071, 129677, 163447, 156120, 163465, 112451, 163472, 80395,
    154418, 153708, 154739, 163488, 73994, 140130, 123323, 80406, 151394, 62229, 163510, 156230,
    50025, 163521, 163547, 163562, 138282, 62251, 138303, 163576, 154023, 163595, 151499, 62256,
    93599, 62287, 36786, 163603, 163620, 163645, 163653, 4230, 10807, 163679, 163694, 163699,
    28354, 136457, 163713, 163735, 163750, 163772, 163787, 163797, 163815, 163828, 151762, 159155,
    148572, 163855, 146949, 163864, 163882, 86345, 75013, 58409, 163899, 163915, 37436, 163935,
    163946, 11729, 163957, 163981, 32333, 121932, 163992, 32353, 100208, 37759, 164015, 89207,
    164029, 164038, 164061, 164076, 117246, 122482, 164080, 164108, 44656, 164124, 164128, 164158,
    156796, 164160, 164178, 152272, 102994, 24957, 96524, 89339, 152326, 164205, 164221, 100451]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [164229, 75525, 164240, 114772, 164266, 85729, 138804, 155240, 48872, 117486, 147397, 103502,
    129208, 96127, 38172, 38183, 164282, 154856, 164289, 154216, 156938, 60365, 75993, 114534,
    164312, 164330, 152538, 122137, 164344, 164367, 164379, 164387, 164409, 153677, 164427, 16775,
    66851, 164444, 164461, 135661, 126775, 164474, 154164, 164482, 70422, 164502, 45492, 164519,
    154178, 152776, 164536, 70508, 70517, 157213, 30644, 161053, 77810, 157248, 164557, 126796,
    13103, 164571, 164582, 164595, 29547, 157338, 59375, 153006, 164613, 70597, 164624, 164654,
    129494, 164657]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [5506, 19400, 5574, 49157, 49170, 33677, 17272, 13878, 22095, 13560, 22300, 150001, 87, 32523,
    46186, 60446, 29790, 17947, 30775, 55754, 50893, 50842, 29771, 55742, 13896, 307, 46248,
    49255, 84974, 59538, 13924, 46172, 55724, 33902, 153716, 31279, 38852, 22567, 130520, 59567,
    13703, 49642, 6653, 19498, 164674, 79168, 92343, 51148, 55854, 101326, 86595, 34588, 71705,
    148434, 95235, 22597, 79155, 122159, 14291, 124985, 34238, 80512, 1145, 90118, 164696, 18015,
    54560, 127395, 6507, 17655, 49738, 861, 134301, 62896, 67665, 6007, 110347, 101437, 147860,
    46487, 1024, 49689, 14086, 150211, 61248, 111643, 14940, 59848, 60491, 19597, 50452, 40419,
    97890, 26260, 102031, 125937, 40165, 164706, 101577, 23937, 68852, 150573, 15256, 110858,
    164721, 155825, 73890, 72191, 19821, 46529, 34524, 17545, 1293, 1207, 136901, 62895, 14607,
    125903, 79226, 105622, 98606, 102079, 24544, 1759, 143709, 47322, 26597, 150464, 164737,
    86171, 57046, 19101, 101762, 51322, 164758, 118879, 7068, 52644, 128419, 67040, 153915, 34964,
    21767, 78006, 54889, 35341, 56701, 129595, 150723, 41720, 141240, 36438, 63436, 118161,
    164769, 51216, 53421, 23101, 162185, 164798, 134962, 164813, 95839, 49938, 155059, 34358,
    47165, 153593, 25707, 164819, 115550, 96878, 7540, 150459, 126952, 26999, 125838, 62118,
    161809, 164844, 62015, 105348, 67651, 63024, 98194, 41041, 41075, 164856, 35940, 36472, 22792,
    119879, 66354, 68949, 128151, 9220, 122172, 164870, 21665, 19151, 159536, 150626, 164887,
    164911, 9324, 102310, 127834, 92736, 22887, 69305, 99137, 155624, 47558, 41468, 150884,
    101902, 47117, 60101, 53653, 164925, 119300, 10053, 27884, 155095, 164932, 95725, 153426,
    95013, 109587, 119003, 142468, 164944, 93576, 83244, 164973, 88638, 4241, 117046, 58153,
    148226, 164987, 151948, 155157, 165004, 91995, 152000, 100288, 165015, 165035, 152255, 123779,
    48812, 165055, 165058, 165087, 159342, 165092, 165116, 148279, 107903, 65002, 38148, 154590,
    165126, 12536, 12594, 124006, 154156, 70363, 153521]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [29, 45993, 13528, 17126, 13808, 54191, 126899, 31515, 50863, 52911, 158190, 165141, 101442,
    25528, 62983, 68645, 85023, 46464, 22805, 153941, 109120, 31526, 150094, 33531, 150059,
    147816, 14166, 76767, 79988, 154305, 165157, 129554, 50588, 46896, 40234, 30000, 161142,
    141546, 17866, 41944, 8731, 93113, 150864, 40812, 47544, 14834, 103352, 91773, 153328, 165178,
    58229, 152261, 165195, 85409, 139757, 153542]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [49210, 25398, 46398, 60999, 141523, 134834, 134227, 59574, 21935, 17366, 23752, 19605, 25931,
    13860, 134947, 39790, 111491, 206, 90063, 84983, 113745, 6315, 55632, 72008, 34675, 130959,
    140690, 81850, 127762, 25630, 55994, 39156, 17564, 108898, 158156, 30905, 17641, 158362,
    126914, 46896, 24014, 34632, 70912, 53221, 18881, 149523, 82019, 165207, 90957, 77246, 26434,
    32078, 153941, 122260, 95542, 81295, 135693, 73300, 41267, 73802, 59835, 101957, 50523,
    165224, 165245, 155126, 43366, 36746, 99866, 165262, 44296, 165273, 165282, 147386, 84395,
    108403, 162477]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [45993, 17126, 54191, 29808, 19376, 60999, 59574, 17366, 13808, 50863, 134834, 19605, 21935,
    21540, 62983, 33845, 206, 25528, 34034, 113745, 56014, 68645, 101442, 84983, 54641, 33531,
    34675, 121773, 17564, 108898, 150111, 79988, 126914, 50588, 41944, 6033, 150094, 19737,
    147816, 49708, 17641, 158362, 54124, 143646, 35088, 150367, 53146, 110651, 40234, 30000,
    26472, 17866, 153941, 15723, 95540, 112202, 82069, 77342, 63925, 35979, 153812, 154567, 40812,
    47544, 158306, 55589, 103352, 56951, 165298, 155126, 153620, 58229, 152261, 85409, 45342,
    152619]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [29, 13528, 49210, 46398, 134834, 13808, 134227, 59572, 17366, 54191, 23752, 50863, 25931,
    111491, 110454, 67905, 113745, 165141, 134947, 140690, 62994, 33586, 62983, 34675, 39156,
    30905, 22805, 126914, 46896, 40234, 31515, 31526, 84983, 54640, 34632, 150094, 46464, 53221,
    1127, 14166, 17564, 17641, 158362, 165207, 143646, 40966, 101756, 77246, 7789, 26434, 32078,
    8731, 101625, 47544, 59835, 103352, 165313, 58229, 129079, 152261, 165336, 85409]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 136486, 17126, 18698, 49170, 17175, 13560, 55431, 31515, 69, 110154, 97322, 30775, 18810,
    53193, 22316, 96623, 76471, 68506, 84983, 21552, 46172, 23752, 134834, 206, 307, 29771, 13904,
    46209, 17366, 153716, 121235, 90061, 155350, 32523, 59572, 630, 34675, 25726, 124985, 148478,
    21935, 19498, 87260, 72191, 46398, 113789, 34027, 127762, 54520, 46686, 15532, 25630, 120839,
    25707, 95243, 87268, 79109, 72151, 52832, 53221, 6908, 6571, 14086, 81905, 50987, 90118,
    158362, 851, 19737, 144177, 79155, 72257, 40071, 34334, 26084, 62961, 158163, 30905, 155470,
    63915, 62032, 67665, 17564, 105276, 14607, 165349, 26283, 62120, 20001, 46910, 101577, 19103,
    54889, 59982, 161169, 158387, 99151, 56519, 73802, 24735, 126203, 948, 25610, 153209, 34508,
    158156, 22701, 115593, 105411, 97208, 145859, 81686, 51289, 165372, 26186, 35115, 25289,
    78355, 56281, 104781, 26409, 49592, 122260, 41664, 95542, 113893, 53460, 155528, 41117,
    110800, 56757, 158404, 15786, 20304, 158370, 165388, 153812, 165402, 165411, 60068, 109310,
    155801, 149916, 26790, 30253, 115874, 54798, 165436, 17896, 23101, 165442, 121384, 155624,
    158443, 155825, 139421, 59835, 155063, 47596, 101634, 27282, 104689, 165462, 155924, 42356,
    155966, 114307, 165474, 120221, 165499, 159105, 158612, 64818, 10213, 158452, 159127, 165516,
    165523, 114392, 165538, 156265, 43366, 142435, 55289, 111340, 157766, 116659, 156291, 126525,
    88638, 4332, 165552, 158473, 156460, 44296, 162369, 165578, 165597, 100244, 100288, 159327,
    48812, 107695, 165607, 159342, 103058, 12258, 129194]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [33677, 49157, 87, 22552, 25409, 141523, 130520, 150001, 55632, 84974, 46186, 55724, 49642,
    134227, 21540, 49499, 80647, 111227, 34439, 153593, 49738, 143709, 17312, 55742, 55754, 54640,
    61312, 38894, 62896, 165619, 165645, 50452, 97890, 155594, 72855, 165659, 46132, 134339, 1024,
    34588, 51057, 61248, 125903, 165665, 126952, 26999, 125838, 26196, 32029, 121636, 119790,
    66354, 51431, 64078, 41923, 22887, 82560, 150661, 60101, 73890, 165684, 165699, 165722,
    165728, 10764, 165750, 165087, 158488, 50750]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [24157, 54018, 49157, 158140, 33405, 111227, 134227, 84974, 55785, 21540, 38858, 13832, 49499,
    55742, 50910, 13749, 51176, 29857, 34437, 34588, 125461, 143709, 61312, 38894, 67589, 14371,
    131187, 26294, 165665, 26999, 131225, 26196, 32029, 145009, 72855, 77315, 127732, 158210,
    8031, 159630, 67312, 63680, 101625, 141204, 87700, 47089, 60642, 93656, 165770, 83320, 156726,
    12030, 156780, 165785, 16627, 109945, 152372, 159261]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [158140, 33677, 49157, 87, 33405, 97301, 55724, 84974, 46186, 13749, 72320, 50910, 14063, 13832,
    34437, 19860, 143709, 77315, 21540, 61312, 67589, 125461, 1759, 155594, 158210, 46132, 46487,
    148363, 40059, 131187, 26294, 126952, 125838, 119790, 8437, 8469, 36438, 67312, 22887, 98841,
    73890, 156010, 151068, 156312, 83320, 157881, 156726, 12030, 156780, 158488, 75543, 109945,
    50750, 159261, 18587]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [24157, 54018, 22552, 55632, 111227, 19454, 134227, 50910, 38858, 84974, 13703, 130520, 72008,
    34439, 72367, 55742, 55754, 29857, 143709, 50842, 34459, 38894, 134339, 34588, 165800, 131187,
    26294, 165665, 26999, 131225, 26196, 32029, 72855, 7915, 77315, 125412, 68567, 41923, 63680,
    22887, 101625, 141204, 47089, 150661, 60101, 165720, 80852, 10764, 165750, 121944, 165816,
    12030, 81076, 113101]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [21952, 17175, 49157, 17126, 33677, 17272, 30775, 22316, 22300, 49255, 13878, 46186, 21540, 206,
    59574, 25480, 19605, 155350, 87, 46132, 50893, 46248, 72191, 153716, 19498, 55724, 307, 21935,
    32644, 148479, 25726, 6255, 39790, 630, 80647, 124985, 92316, 861, 78161, 39156, 17655,
    155424, 113745, 110203, 150211, 46487, 25707, 18881, 144177, 108898, 56014, 14217, 79205,
    150206, 90118, 49738, 67628, 19737, 52832, 34675, 39315, 103734, 6681, 155446, 17641, 158362,
    67607, 54560, 165619, 17564, 30905, 50987, 77009, 33531, 6007, 79168, 51057, 128403, 40248,
    39033, 121773, 54124, 51615, 87511, 23937, 68852, 150573, 8403, 155528, 66354, 98841, 24735,
    73890, 49689, 125903, 145859, 1704, 105622, 155575, 119790, 105348, 66130, 76824, 21767,
    78006, 24466, 153941, 36438, 35940, 114178, 9577, 91362, 153812, 2056, 51431, 64078, 150626,
    2813, 127834, 56519, 155825, 118198, 73538, 155063, 47596, 60101, 27282, 56951, 26073, 62895,
    22701, 96878, 149523, 63262, 76797, 103381, 126952, 57036, 125838, 134417, 47322, 78355,
    46873, 7026, 150485, 14736, 90957, 153860, 24014, 51322, 40257, 63190, 150343, 35855, 63024,
    68805, 153902, 153915, 34964, 90153, 82069, 91743, 69139, 3050, 124269, 99044, 155803, 79399,
    115874, 41267, 77424, 67312, 97029, 126176, 53588, 150864, 22887, 47558, 150886, 47117,
    155924, 165836, 151068, 156034, 165848, 42523, 153984, 27741, 157676, 30474, 3615, 165870,
    155095, 95725, 165699, 114392, 165538, 109591, 96003, 153620, 154433, 88638, 4241, 37005,
    165552, 141082, 156450, 123550, 117209, 154068, 44353, 152255, 154467, 157954, 123779, 156780,
    154137, 158488, 157998, 152295, 109872, 165116, 103068, 147386, 50750, 45342, 152619, 29238,
    154156, 162640, 127306, 78708, 38449, 29454, 108411, 122553, 165887, 65762, 101059, 113663]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [45993, 19400, 5506, 49170, 78257, 17329, 50863, 60446, 130520, 13924, 55742, 33845, 13896,
    13808, 59538, 59567, 84983, 488, 54191, 135045, 34238, 13703, 31279, 54641, 67665, 150111,
    137044, 72320, 97493, 29835, 29775, 62896, 14291, 60497, 111524, 101437, 38852, 164674, 13964,
    18015, 95235, 14940, 34524, 1024, 17545, 34588, 71705, 19597, 136901, 46671, 39597, 61248,
    26262, 25287, 40165, 7068, 77342, 35979, 95793, 63666, 92736, 34358, 23589, 62983, 34388,
    153593, 1207, 111643, 97890, 62118, 129554, 1759, 143709, 164844, 145830, 102159, 52644,
    26472, 52862, 95540, 129595, 112202, 20700, 63436, 36472, 128475, 154567, 150406, 164887,
    109319, 153953, 64254, 92978, 53653, 165896, 165915, 140153, 90271, 151447, 142468, 60954,
    58229, 165922, 151933, 151948, 151964, 91995, 165943, 159342, 109945, 165959, 152960]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 136486, 49170, 18698, 13560, 68506, 17208, 76471, 69, 46398, 21552, 13924, 55431, 84983,
    33405, 46172, 18810, 137044, 97301, 96623, 90061, 46671, 72320, 54520, 79109, 72257, 32523,
    34253, 19860, 97316, 46209, 29775, 157444, 50908, 13904, 95235, 55994, 6571, 14086, 125461,
    14607, 63915, 153209, 26084, 34388, 62961, 155503, 62120, 25289, 46910, 145830, 158370,
    158210, 73802, 61312, 25610, 96939, 53221, 54664, 158163, 40059, 62073, 105411, 40140, 1450,
    26318, 154335, 141825, 20001, 155594, 7708, 121636, 101577, 26409, 95542, 59982, 77357, 15786,
    80017, 20304, 60068, 23101, 64151, 155624, 139421, 111585, 15930, 110498, 104689, 42356,
    156010, 165977, 156312, 58229, 158473, 157881, 44296, 159342, 75543, 156806, 165985, 109945]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [5506, 136486, 18698, 17415, 60446, 78257, 17329, 13560, 18773, 17208, 13679, 31321, 186, 59538,
    18810, 13896, 79094, 47180, 33405, 97301, 33845, 51148, 13964, 101474, 46095, 50908, 29835,
    31279, 54641, 72320, 46209, 13924, 29775, 61312, 34774, 1207, 46671, 34253, 19860, 34388,
    62787, 6571, 78093, 27257, 6829, 23589, 1024, 62983, 71705, 101240, 60604, 54734, 25289,
    154335, 7068, 15786, 35979, 23017, 64151, 26922, 38852, 34358, 34334, 25610, 62961, 39597,
    61373, 46555, 40042, 97890, 39951, 7540, 51291, 141825, 20001, 155594, 7708, 145830, 15075,
    115232, 49822, 26472, 67040, 154369, 95540, 154207, 129595, 80006, 73261, 36472, 20321, 60068,
    137493, 36096, 51218, 153953, 95850, 15930, 110498, 126203, 53653, 9969, 151171, 166009,
    151375, 156255, 90271, 151447, 16344, 151783, 58229, 151933, 157881, 118561, 29076, 29362,
    162837, 152960, 65745]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [136486, 18698, 49170, 17415, 32523, 60446, 13560, 110154, 23752, 25409, 55742, 46398, 21552,
    13924, 17366, 53193, 13896, 59538, 17947, 84983, 130520, 31321, 18810, 90061, 33902, 50842,
    46172, 34588, 166031, 49642, 81850, 137044, 29771, 55994, 79155, 6653, 150001, 84974, 31279,
    62896, 67665, 97493, 134834, 14940, 71705, 14607, 40165, 73802, 13904, 61312, 25610, 134339,
    1024, 153593, 95235, 165645, 105227, 14086, 62961, 111643, 62120, 1759, 52644, 165659, 35979,
    36472, 164721, 23101, 92736, 34358, 34334, 153209, 34524, 26084, 19597, 1207, 25630, 6571,
    72076, 136901, 127762, 61373, 61225, 46555, 61248, 95672, 164819, 97890, 62073, 26999, 143709,
    46910, 30176, 121636, 101577, 26409, 114823, 19103, 101762, 54889, 122260, 95542, 129595,
    20304, 60068, 26790, 51218, 164887, 155624, 101902, 150661, 53653, 132606, 164973, 4332,
    151964, 44296, 48812, 166041, 166059, 165087, 118561, 159342, 165094, 165985, 29076, 65446,
    166078, 38468, 162837]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [29, 49210, 25398, 49170, 23752, 32523, 29776, 92211, 134227, 134834, 50842, 25409, 22552, 87,
    130520, 18810, 110154, 150001, 53193, 84983, 13560, 33902, 46398, 55632, 206, 121234, 17366,
    84974, 17272, 46248, 22567, 13703, 59572, 111227, 30775, 38858, 55754, 90061, 46172, 29771,
    55742, 25931, 21552, 72008, 630, 17312, 153716, 124698, 87260, 22597, 39790, 72367, 111491,
    31515, 25630, 120839, 95243, 124985, 140690, 122775, 110347, 81220, 49642, 17947, 31279,
    54640, 34632, 113789, 34027, 19454, 164674, 18881, 39156, 6507, 158362, 13918, 121773, 18906,
    79155, 17641, 38894, 67665, 148434, 14086, 127762, 68567, 70912, 134339, 26084, 62896, 34588,
    26073, 153593, 81905, 30905, 136901, 61248, 50452, 22701, 63109, 111643, 97890, 165349,
    126914, 143709, 164706, 46896, 101577, 164758, 40248, 121823, 9220, 57367, 165436, 164721,
    23101, 41923, 164798, 92736, 69305, 99137, 60101, 62032, 47165, 30110, 34508, 34524, 52832,
    46487, 53221, 832, 134301, 33586, 15532, 19597, 34675, 49689, 134947, 95672, 55549, 164819,
    40419, 96878, 82019, 14607, 82129, 125903, 165207, 80255, 26283, 165665, 35115, 98606, 26999,
    125066, 77246, 7455, 26434, 131262, 32078, 18997, 135317, 150343, 52644, 153915, 21767, 7887,
    2541, 8490, 20304, 22860, 51761, 8599, 155801, 95553, 26790, 166083, 166108, 64074, 166121,
    164887, 90969, 24700, 95581, 105906, 15339, 102310, 165442, 22887, 121384, 69043, 92950,
    41468, 166141, 82560, 47089, 114244, 101902, 59835, 150661, 166156, 49938, 155059, 61818,
    166165, 165245, 120221, 165313, 165499, 10213, 165722, 126525, 166190, 112710, 127854, 166196,
    166212, 165728, 166234, 4332, 99866, 44040, 164987, 166245, 165273, 100288, 165035, 123779,
    48812, 107695, 166266, 165607, 165051, 165087, 81076, 158488, 159342, 59290, 79863, 154156,
    166286, 79878, 124079, 38469, 108381, 166290, 166304, 45528, 147671, 141457, 166332, 166346]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [5574, 19400, 210, 71874, 22095, 50910, 86528, 60446, 55854, 101346, 39420, 59538, 47179, 6007,
    14166, 166365, 1145, 157460, 59553, 51148, 6653, 17655, 164696, 13896, 31526, 71705, 49738,
    40234, 73890, 110454, 14940, 59848, 46529, 31051, 34545, 1293, 18015, 90118, 35047, 40465,
    126952, 143657, 92388, 166375, 164737, 166393, 51322, 104681, 26641, 17808, 66130, 122907,
    9154, 22792, 122172, 164870, 21669, 51216, 159536, 150626, 162185, 8731, 101625, 141204,
    95839, 88638, 129079, 58775]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [12, 24157, 18698, 17175, 76471, 19498, 851, 72151, 1145, 50910, 13749, 72191, 60554, 90118,
    34334, 31782, 948, 29857, 34439, 79170, 87268, 6571, 145859, 26186, 143657, 131225, 40165,
    51615, 166375, 26409, 119790, 165411, 141261, 125412, 85079, 141204, 27282, 10764, 165578,
    100244, 84158, 113101]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [18698, 19400, 17175, 49157, 59538, 59567, 19498, 76471, 32644, 851, 307, 6653, 1145, 60446,
    13896, 157460, 71705, 1293, 79168, 60554, 25707, 17564, 53421, 162185, 73890, 72191, 18015,
    90118, 145859, 26186, 126952, 92388, 51615, 166375, 164737, 121636, 145009, 26409, 119790,
    66130, 68852, 135693, 66354, 165411, 159536, 150626, 85079, 102326, 155825, 150884, 50523,
    114307, 166414, 164973, 88638, 100244, 113101, 165116, 162664, 108411]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [19400, 17175, 71874, 22095, 50910, 59553, 76471, 60446, 39420, 59538, 851, 47179, 6653, 166424,
    164696, 157460, 61065, 1145, 71705, 162187, 13896, 948, 29857, 34439, 1293, 103734, 90118,
    35047, 26186, 143657, 24544, 92388, 166442, 7680, 166375, 121636, 145825, 166393, 145009,
    51322, 104681, 17808, 122907, 166463, 165411, 141261, 122172, 125412, 96358, 159536, 41285,
    150626, 64139, 85079, 141204, 102326, 155825, 150884, 114307, 166477, 36828, 88638, 58775,
    113101, 45457, 108403]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (0,4,4) (-2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (0,4,4) (-2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (0,4,4) (-2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (0,4,4) (-8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (0,4,4) (-4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (0,4,4) (-2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo1.R01.NegX
