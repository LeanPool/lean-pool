/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R07Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R07.NegX
/-- Packed bitset 0 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask0 : Nat := sunMask% [
  "g116/744ffd755dfdff44fc7466fd7f5dff7ff5ff7445fff444fe7444fd7dfdfef44ffe7666fff666g13/c",
  "74c6feffeeffffff145ff0171f13667f76fdff51ffffff1d1ff1g12/ccdfcd773f3bffffff3f3f378f7f00",
  "ffffff04df110f5f08cc9f88ffffff6f766f11951ff4546ff8544f11ff1f33f7ff01340f00144f44544f51",
  "1f1f0eff0f33f7ff8f740fffffff0094ff80140fe8bf8fffffffa55620331f116d5ec4f95f40ffffff3317",
  "f1af9f88311670655e45ffffffeffefaa37626bf76f0ffffff21b601ffffffef9f88ffffff04d50fffffff",
  "76f76fffd56fdddfdf5195ff05950f889dcf44f54f519d5f9ffd9f22bfaf8ff58fffffff20b5ff00950g13",
  "/8f7404ff15154f5444ff7444ffffff1f55f54f54140f14644f5644ff1dfd0ff4a63f36f69f7515ffffff0",
  "f94158f1ff4cfdf8cffffffeaffaf511f5f667f6ffb5f6f5f1f1f511fffffffff5f1fff44df4f5f5f1ffff",
  "f0f623f2fcf7fcfffffff409f0f401f0fc8df8fffffff0254811115ff565f45f85445911f11ffffff899ca",
  "9001f4344f4cff11d1b06f4073337f78ffc89ffffffafb623009401eabfabfffffff15f31911ff1fcdfecf",
  "f5f60911f31999ff9851ff0801f6ff7ff77d1ff39ffffffa23f268fffag19/d99ff9ffffff01f4f055f5f5",
  "44f4f5f9fdf919fff115f5ffcdfcfca8fcf844f4fc59fdf906fcf22ff6f68ff4f0ffffff00f4f198fcffc8",
  "fff8fffffff05ff8f115f1f55fd7fc54d4f15f91f135f9f1548ffa14c0f4f4cff91d9df6f48af236f6fff4",
  "81ffffffff9c81fffffff89f88ffffff0fdf113fb73b5fdf54ffd6501fdf917fd5f50f94108f9cd84fd454",
  "ffffff0ff4123fb7378ff411ffffff0f9c152ff63fefbfbaffffffcfdfff7f1ff3fedff7fa5ff27f1ff373",
  "fff34b3ff2c65ff6465ff6531fff46ffff777ff7ff7ff3ffffff469ff346fff6ca9ffafffffff05f00f197",
  "1bfcdcccf95444f99f9ff99ff9f55444f01440fcdccff1fd59f6f402f23626fffc88fffffff09f01ffffff",
  "f89ff8ffffffaffebfbfbfffeffefefffefaffffffbffffbbfbffbefbffaeffefeffbfbbeffeffbffebfaf",
  "febaffffffefbfbbffbfbaefbffaffffff0afc1f531d31465c44fb5d51131f31ffffff8b9c8806fc444f5d",
  "445b5d1946fc83223f268f7c00ffffff029c11065c20fa9f88ffffff4f54f45f75756f5c4cff54447f7fff",
  "dfddfd4f5c464f5c546f77665f5d5d4ff4466fff67cf7444ffffff4fdc454f5f44ffdfccffffff04560411",
  "17534cd644f8deff111f111317f1011600f09760445e4fdddfdd66fe462236268f7700ffffff009601889e",
  "aac89fcdfffffff0744f19bf31547445f87c41113f911175f1f574453034f1f4f445513d19f6f403323627",
  "9f7443ffffff5ff445903405fbbfab"]

/-- Packed bitset 1 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask1 : Nat := sunMask% [
  "g116/744ffd7555fdff44fc7466fd7f55ff7ff5ff7445ff7444fe7444fd7dfdfef44ffe7666fff666g13/c",
  "7446feffeeffffff145ff0171f13667f76fdff51ffffff151ff1g12/ccdfcd773f3bffffff3f3f378f7f00",
  "ffffff04df110f5f00cc9f88ffffff6f766f11151ff4546ff8544f11ff1f33f7ff01340f00144f44544f51",
  "1f1f06ff0f33f7ff8f740fffffff0094ff00140fe8bf8fffffff215620331711655644f95f40ffffff3317",
  "f1af9f88311670655645ffffffaffefa237626bf76f0ffffff21b601ffffffef9f88ffffff00d50fffffff",
  "76f76fffd56fdddfdf1195ff01950f889dcf44f54f519d5f9ffd9f22bf2f8ff50fffffff20b5ff00950g13",
  "/0f7404ff15154f5444ff7444ffffff1f55f50f54140f14644f5644ff1dfd0ff4263f36f69f7515ffffff0",
  "f94150f1ff4cfdf8cffffffeaffaf511f5f667f6ffb5f6f5f1f1f511fffffffff5f1fff445f4f5f5f1ffff",
  "f0f623f2fcf7f4fffffff409f0f401f0fc8df8fffffff0254011115ff565f45f85445111f11ffffff899ca",
  "9001f4344f44ff11d1b06f4073337f78ffc89ffffff2fb623001401eabfabfffffff15f31911ff1fcdfecf",
  "f5f60911f31999ff9811ff0801f6ff77f77d1ff39ffffffa23f268fffag19/d99ff9ffffff01f4f055f5f5",
  "44f4f5f9fdf911fff111f5ffcdfcfca8fcf844f4f451fdf906f4f22ff6f68ff4f0ffffff00f4f198fcffc8",
  "fff8fffffff05ff0f115f1f55fd7f854d4f15f91f135f1f1548ff214c0f4f4cff11d9df6f482f236f6ff74",
  "81ffffffff9481fffffff89f88ffffff0fdf113fb7335fdf54ffd6501fdf117fd5f50f94108f9cd84fd454",
  "ffffff0ff4123fb7378ff411ffffff0f94152ff63fefbfbaffffffcfdfff7f1ff3f65ff7fa5ff27f1ff373",
  "fff3433ff2465ff6465ff6531fff46ffff777ff7ff7ff3ffffff469ff346fff6ca9ffafffffff05f00f117",
  "13fcdcccf95444f99f9ff99ff9f55444f01440fcdccff1fd59f6f402f23626fffc88fffffff09f01ffffff",
  "f89ff8ffffffaffebfbfbfffeffefefffefaffffffbffffbbfbffbafbffaeffefeffbfbbeffeffbffebfaf",
  "febaffffffafbfbbffbfbaefbffaffffff02fc1f131d31465c44fb5d51131f31ffffff8b9c8806fc444f5d",
  "44535d1906fc03223f268f7c00ffffff029c11065c20fa9f88ffffff4f54f45f75756f5444ff54447f7f77",
  "dfddfd4f54464f54546f77665f5d5d4ff4466fff67cf7444ffffff4fd4454f5f44ffdfccffffff00560411",
  "1753445644f8deff111f111317f1011600f0176044564fdddfdd66f6462236268f7700ffffff009601889e",
  "aac89fcdfffffff0744f113f31547445f87441113f111175f1f574453034f1f47445513d19f6f403323627",
  "9f7443ffffff5ff445103405fbbfab"]

/-- Packed bitset 2 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask2 : Nat := sunMask% [
  "g270/eg35/eeg36/dfeffcfffffbffbg13/efbfffefdfdfd99f9fefffag19/eefffffcdfdfeabfbfffffff",
  "eg11/effffffdffcg21/bffffddfdfffffffeg37/dg58/dg14/bg20/efffffeg64/eg11/efffbg19/eg15/",
  "bg23/efffffeg21/bfffffdfdfffdg34/ddfffffdfdg19/dfdfddfffffff99fd9g14/bffbfffffffbbfbg3",
  "1/dfdfddfbffbg24/dfffffff9fffbg12/eg54/9fffdg25/dfffffdfffbg17/bg11/bfeg23/eg11/8g26/d",
  "ffcdfdffbffbg15/bffffdffdff99f9ffeffeg32/cdg26/dffffffffdffdg20/dffdg44/bg23/dffffedff",
  "fff9ffbg25/b9g28/effffdeffffffbg164/bg50/bg117/eg11/efdffdffdfddg24/eg43/dfffffdfddg12",
  "6/dfffcfffffcdg28/dfffff99ffffag23/efdfffddffffbf"]

/-- Packed bitset 3 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask3 : Nat := sunMask% [
  "g270/eg35/eg37/dffffcfffffbffbg13/efffffefdffffbffbfefffag19/eefffffcfffffaffbg56/ddg1",
  "06/dg14/bg26/eg64/eg11/efffbg19/eg15/bg57/dg40/ddfffffdg23/dg10/9dg28/bffbg33/dg40/9g1",
  "6/eg54/9g35/dg59/eg11/8g29/eg77/eg60/dg71/dg11/dg28/bdg28/eg620/bfffffag23/eg11/bf"]

/-- Packed bitset 4 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask4 : Nat := sunMask% [
  "g344/dg10/bffbg26/bdfbfffffbg27/dg37/eg26/dg296/eg21/bg46/dffffffdg23/dg10/99ffbg14/bf",
  "fbfffffffbbfbg66/dfffffff9g71/9fffdg31/dg21/bg11/bg25/eg11/8g29/eg24/bg10/bbfbg38/eg36",
  "/dffdg20/dffdg68/dg11/dffbg25/bdg28/efffffeg222/bg435/"]

/-- Packed bitset 5 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask5 : Nat := sunMask% [
  "g270/eg35/eg37/dfeffffffffbffbg13/efbfffffffffdbdfbfffffag19/eefffffedfffeaffbg51/bfff",
  "fddg47/dg58/dg14/bg26/eg64/eg11/eg23/eg67/bfffffdg40/dffffffdg21/dfdg10/99g17/bg10/bbf",
  "bg38/bg35/9g16/eg54/9g35/dg35/eg35/8g29/cdffffbffbg15/bg10/99fbffeffeg32/cdg59/dg71/dg",
  "11/9g28/b9g41/bg215/bg129/eg305/"]

/-- Packed bitset 6 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask6 : Nat := sunMask% [
  "g307/eg36/dg10/bffbg26/9dfbfffffbg26/ddg64/dg324/dg40/ddfffffdg23/dffdfffffff9dffbg17/",
  "bfffffffbffbg33/dffdg29/dfffffff9g71/9g35/dfffbg17/bg37/eg11/8g29/eg77/eg27/dffffffffd",
  "ffdg20/dffdg68/dffffeffffffdffbg25/bdg28/eg360/dffdffdffdg68/dfffffdg175/bfffffag23/eg",
  "11/bf"]

/-- Packed bitset 7 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask7 : Nat := sunMask% [
  "g224/5ffaff1f13ff7ffffdff53g25/ddfffff3f7bffffffff3f7fff7f13fffffffdffffff5f1ag19/9ddf",
  "ffdddfffffffff9ff3g14/b5fffff77fff95f9fffff9g11/1ffffffffdfffff9fd9g16/63ffbff1ffdffcf",
  "fbff6g20/dfffffdfeg11/efffbff7g14/df64g11/9fffffffffdfbg10/76fffdf6fffdg17/dg13/7ffffd",
  "ffffffeffffdg11/7ffffb73g18/effddffffdcfeg26/dg18/efefffffffffdg11/effffdffefffffeg10/",
  "bff91f5ffeff6ffbff6fff1f7g20/cffffff5f1fffffefffffffff7fcffffffffcff4ff8ff1ff8df8fffff",
  "ffff56dbfffffffe5f47ff5767fd5f77g14/1ffffcf6fff91f1bfff68ffb77g17/667fffffffabfaffffff",
  "fff5f3ff95ff7fedfeeff7f66f95f77g14/5ffffffff7g13/e7f6fffffag20/9dg12/4fafffffffcf4ffff",
  "fffff9fff7g19/ef4fef9fdfbfffff6fff6fffff4f2fffffffcf6fff8fcfff9g120/df1bffb73bffdf56ff",
  "df56ffdff7g20/d5f7fffffffffddeffbf7ffff513fffffffffe5fffffffffbfbeg14/5ffffedff7ffffff",
  "ff5g17/5ff6ffdffffb7g11/7fffff7ff3fffffffefffffefffeffdffeg10/3af9ff3bfeffeef9ffe6fdg1",
  "7/9fff7fcfffff9ff7fffffaefaff6fffffaafffffffdff67fffffff8fffefffffffffeffffbffffffefeg",
  "26/bffefffefefffffffffefffffeffffffbg17/beffbg12/d9ffb1db3ffdddfff5d53ff9fbg18/7ff5df7",
  "ffdd5ffffdbfff3f7fff7d13g10/57ffddbbfb9f9fffffffff5cffff7777ff5c7ffff777g20/5ffffff7f7",
  "ff5d5ffff4dfffff7g21/5f57ffdfdfffffffff57fefddffffcdffffcdffff99g16/99ff6fc5ffffddffff",
  "ffff6fa37ffff77f3fffffffef7f7fabffafa9g11/7ffffbbffbff7ff7fb7ff7g20/7ff7fffffffb3ffbff",
  "ffffff3fffff77f3fffffffff7f7fb3ff7ffbfff"]

/-- Packed bitset 8 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask8 : Nat := sunMask% [
  "g230/df9ffffffffdfffbg25/ddffffffffbg32/dfdg20/bdfffffdg10/bffbg26/bdf9fffffbg29/dg23/",
  "dg11/eg26/dg128/eg45/dg106/ddfdffffffffbffeg41/eg26/dffffffdfdg21/dg10/ddg17/9g10/99f9",
  "fffffag23/eg11/bg14/9g17/9g71/9g69/bg25/efffffdfffffbg144/dg23/dg71/dg11/dg28/bg29/eg1",
  "38/bg35/bg53/bg16/b9ffbffffffffdffbffdg23/dfffffdg40/b9fbg21/dg29/dg53/dfdg14/ddfffffd",
  "ffffddffffddg17/9ffffddffffddg11/bg28/b9g111/"]

/-- Packed bitset 9 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask9 : Nat := sunMask% [
  "g224/5ffaff5f97fffffffdffdbg25/ddffffffffbffffffff7g16/dffffff5f1bg19/bddg15/bg17/bdff",
  "ffff7fffbdfbfffffbg46/67ffbff1g38/dfeg35/6g12/dfffffffffdg23/dg17/dg68/eg81/effffdffff",
  "ffffeg10/bfff1f5ffffffffbffefff9f7g20/dg35/dfffffbffdff8df8fffffffff5fdbg14/dffffddf77",
  "g14/1ffffdfefff99fdbffff8g33/bfefffffffff5f3ff95ff7g10/eef9fff7g14/dg22/e7g28/bg13/cfa",
  "g19/bfff7g27/dfbfffffffff6g15/df6fffbfdfffbg120/dfdbffbg11/dfdeffdg23/dg17/bffffffdg22",
  "/bffeg32/dg28/bg42/dg13/3ef9ff7ffffffff9ffeefdg17/bfffffdfffff9ffffffffaffaffeg18/7fff",
  "ffff8fffefffffffffeffffbg35/bffffffeg17/eg24/bfffbg12/d9ffbfdb7ffffffffdddbffffbg21/5d",
  "ffffdddfffffffff3g20/7ffddfffb9f9fffffffff5cffff77g34/5ffffff7ffffddffffffdg45/57fefdd",
  "g10/cdffff99g16/99ffffd5ffffddffffffff7fa3fffff77g11/7f7fbbffffa9g111/"]

/-- Packed bitset 10 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask10 : Nat := sunMask% [
  "g224/5ffeff5g40/ddg17/7f7g14/dffffff5f1eg19/bdfffffdg10/bg18/5g10/bdf9fffffbg50/bfffff",
  "fffefffffeg26/dg17/bg32/dg123/dg106/91fffffff6fffffffff9g22/cffffffdf9fffffeg26/8ff7ff",
  "fdf8fffffffff5ffbffffffff5f47ffdffffddg17/1g19/ag23/6ffffffffaffefffffffff5ffff9dff7ff",
  "dffefffffef9dg17/5ffffffff7g14/7g28/9dg34/9g27/efffffbfffff6g19/dfffff8fffffbg123/bg10",
  "/76fffffeg29/7g47/eg14/5fffffdff7ffffffffdg23/dffffbg12/7g22/efffeg17/ef9fffffffffefff",
  "feefdg17/bfffffcfffff9ffffffffaefaff6g17/6ffffffff8fffeg14/bg35/bffffffffeg40/bfffbg16",
  "/b1ff7ffdfffffdffbg26/5ff7ffdg11/7g28/b9g11/5fffff7ff7ff5f7g27/5ffffffff7ffdg43/dfffff",
  "ffff7g16/eg23/bbfffff7g16/a3g22/abffffabg111/"]

/-- Packed bitset 11 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask11 : Nat := sunMask% [
  "g224/5ffaff5f1ffffffffdff57g25/ddfffff7f7bg25/dffffff5f1bg19/9dg16/9ff3g14/bg11/95f9ff",
  "fffbg20/dg32/5g11/6g26/dg35/dff4g41/6g35/7g35/3g18/eg110/5f5g11/6fffbf7g56/dff4ffbff9f",
  "ffdfcfffffffff5g22/ddf77g14/7ffffdfffff95f1fffffbg23/7g11/afffffffff5ffff95ff7ffffffff",
  "7f66f9g71/bg15/bg23/7g25/9fffbg31/bg129/bffbffbg11/effdg23/dg83/dg20/efffffffbg42/dffe",
  "g122/bg35/bffeg46/bfffbg16/bffb3ffffffffdf57ff9fbg18/7ffdfffffdf5g33/dfbbfb9f9ffffffff",
  "f5fffff7f7g11/7g21/7g11/7g35/df5g15/7ffffddg10/cdffffddg16/bbffffddffffddg40/a9g17/bff",
  "bg32/7ff7ffffffff3ffbg32/3fffffbfff"]

/-- Packed bitset 12 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask12 : Nat := sunMask% [
  "g224/dfffff5g10/dg29/ddfdfff7f7fffffffff7f77g20/5f4ffddfdg14/b9fffffdfeffffffffbff3g15",
  "/1f5fffdfdffb5f9fffffag20/efffffe1f0ffaffag14/bffffffffc6g28/77fdff57g13/bff66g29/eg10",
  "/0g20/dg17/8ffdg17/bffeffeg20/cff4g21/dg47/dg55/aff91fffffff6fffffefff1g17/9ffffdff5ff",
  "fff1fffffaffb3f6g20/9ff3fffdfcfffffffff5f83f91fffff5f47ffffdff99fbg14/91f53fffffffb3f3",
  "fffffa7fb7ff7g16/6fff9f0ffaffafffffffff5ff3f93ff7ffdffefffffef91g16/91ffffffff7g13/e3f",
  "f7g25/99g34/9g17/8fffafcfffefbfffbfefff6fffff6g13/efffff8fffff8g26/d7fcdfdefb7fbg14/a1",
  "ff7fffffff95f9ffeffeffabg28/89ffeffffffffdf33fffffbffdf76fffffeffdg23/df77g10/bfffff77",
  "g29/eg14/1ff7ffdg11/1g22/edff6fb1g11/7ff7g19/efffeffbffeffffffff7f7efddfffffdfffffffee",
  "fdg17/c5f76fcfffffdff7ffeffeefe7f66g16/7ffffffffcg14/bfffbffffffffeg26/bffafffffeffbfb",
  "bg34/bfffbffeg10/3ffb1ff3ffdff7ffdfffff5f7g18/7ff5ff7fbdf3bffffffff7ff7g41/6fffff7ffff",
  "7fffffdeg23/6ffff76g17/7g16/7g11/deg216/"]

/-- Packed bitset 13 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask13 : Nat := sunMask% [
  "g271/dg42/dffffddg23/dfeffffffffbffbg15/9g10/bdfbfffffag20/efffffedfeffaffbg56/dg20/eg",
  "101/bg26/cg168/9ffffdg14/efffbg29/dg34/bbg17/bg19/eg23/efffffeffaffbg21/dg10/99g17/dg2",
  "3/bg28/99g34/dg23/eg11/eg29/dfffff8g29/cdffffbffbg15/9g10/9dfbffeffeg32/cdg131/dg11/9g",
  "22/efffffb9g257/bg64/bg370/"]

/-- Packed bitset 14 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask14 : Nat := sunMask% [
  "g224/dfffff5g40/ddfffff7f7fffffffff7f7g21/5f5g20/bffffffdg10/bff3g15/5g10/b5fbfffffbg2",
  "7/7f5g20/bffffffffeg32/dg17/bff7g101/bfffffeg23/6g21/dg106/91fffffff6fffffffff1g22/dff",
  "ffffff1fffffaffb3g29/dfcg21/7f6g27/3g19/ag23/6ffffffffeffafffffffff5ffff9bfffffdg10/91",
  "g17/1g23/3g28/99g34/9g35/eg29/bfffff8g29/cdfdg21/1g10/95fdffeffeffabg28/89g25/7g47/bg5",
  "1/3fffffdg11/1g23/dffffbg12/7g22/eg23/dg14/effdg23/cfffffdff7ffeffeg32/cg18/bg35/bg49/",
  "bfffbg16/b1fffffdfffffdg35/dg11/7g55/7g71/7g11/dg217/"]

/-- Packed bitset 15 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask15 : Nat := sunMask% [
  "g230/5g40/dg18/7g23/5g22/bffffffdg10/bg18/1g10/bdg28/effffff7ffffag26/eg32/dg17/bff6g4",
  "1/ag38/ag23/effeg20/effeg21/dg47/dg58/91fffffff7fffffffff7g22/dg14/effb3g29/dfeg11/aff",
  "fffffff7f7g27/3f7g17/eg23/6fffff6ffeffafffffffff7g11/dg28/d5g23/3g28/d9g34/9g17/9g17/e",
  "g35/8g29/cdg22/a1g10/9dffffeffeffag29/89g13/3g11/7g99/3fffffdg11/1g28/bg12/7g22/eg18/7",
  "ffffddg13/effdg23/dfffffdffffffffeg32/dg14/bfffbg35/bg11/bfbg39/bg17/5g11/dg34/bg68/7g",
  "71/7g229/"]

/-- Packed bitset 16 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask16 : Nat := sunMask% [
  "g230/dg40/ddg41/dg22/bdfffffdg10/bffbg15/dg10/bdf9fffffbg29/dg62/dg20/eg101/bg51/dg106",
  "/ddfffffffefffffeg21/9ffffdg14/eg26/dffffffdfdg21/dfdffffffff99g17/9ffbfffffffbbfbffff",
  "fag23/effffffffaffbg14/dffffffdg10/9dg17/dg52/9dg34/dg21/bfefffffffffbg25/efffffcfffff",
  "8g29/eg24/bg10/bffbfffffeg32/eg36/dg23/dg71/dg11/dg28/bdg34/eg132/bg89/bg16/bbffbg118/",
  "dg77/dg217/"]

/-- Packed bitset 17 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask17 : Nat := sunMask% [
  "g121/dfffffdffffffffeffdg29/dffffffffeg26/dg21/bffffbg24/bg16/effffffbg25/eg29/9dffffd",
  "dg10/9ffbffbg23/9dfbfffffbg20/9dffffddffffdg32/effffffffbg17/dffeg32/dffeg135/9ffdffdf",
  "fdg26/bg41/9g11/dg16/ddg13/effffffff99g17/dg13/eg26/ddffffddg23/dffdfffffffddg20/bffff",
  "eff9dfbfffffag23/efffdffdffffbbg11/bf9fff9fefffdffffedf9fffffffff9g23/9g37/9fff9g31/bf",
  "ffffdg17/dfffffbfffbg25/efffffdfffffag17/bbg10/eg11/bbg11/bg10/bbfbfffffbg21/bg10/abfb",
  "g12/bffbffffffffdffffffffdffdffdffdg14/dffdg32/dg34/edffffeffffffdffffbfffbg19/bdg28/e",
  "dg137/bg89/bg16/bbffbg13/bbfbg56/abg10/abfbbg17/dffdffdffdffdg62/dfffffdfffffdffdg14/d",
  "ffffedffffedfffffdffffbdg17/dfffffdg28/b9feffffffffa9g17/bff9fdfffdfcfffdfffffffdfff9f",
  "fffffffbffffdfffdfffff9g38/bffb"]

/-- Packed bitset 18 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask18 : Nat := sunMask% [
  "g274/effffffbg25/eg36/dg13/bg27/dfbfffffbg27/dg37/eg26/dffeg293/eg27/dg40/ddg29/dffdff",
  "fffffddg20/bfffffff9dfbfffffbg30/dg29/dffffeff9g141/bg25/eg41/eg105/dffffffffdg23/dffd",
  "g68/dffffeffffffdg28/bdg28/eg360/dffdffdffdg68/dg29/dfffffdfffffdg100/eg39/9g42/"]

/-- Packed bitset 19 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask19 : Nat := sunMask% [
  "g121/dfffffdg11/dg29/dg35/dg26/bg48/bg25/eg29/9dffffddg10/9ffbg26/9dfbfffffbg20/9g44/e",
  "g26/dg35/dffeg138/dfffffdg98/dg13/eg68/dg30/dg10/ddg28/9dfbfffffbg35/bg14/9fff9fefffdf",
  "fffedf9g33/9g103/bfffbg25/eg138/bffffffffdffffffffdg23/dffdg67/edffffeffffffdg28/bdg28",
  "/eg138/bg89/bg131/dg77/dg28/efffffedfffffdg23/dfffffdg28/bffeg27/bffbg47/bg38/bfff"]

/-- Packed bitset 20 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask20 : Nat := sunMask% [
  "g281/bg62/dg10/9ffbg26/9dfbfffffbg26/ddg37/eg26/dg296/eg41/eg26/dffffffdg23/dg10/ddg28",
  "/9dfbfffffbg35/bg24/dfffffff9g33/bg37/9fffdg65/bg25/eg11/bg135/dffffffffdg23/dffdg68/d",
  "g11/dg28/bdg28/eg264/bfbg68/bbg23/dfffffdffdg68/dfffffdffdg20/dfffffdfffffdg29/dg41/bg",
  "111/"]

/-- Packed bitset 21 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask21 : Nat := sunMask% [
  "g127/dg11/dg29/dg35/dg51/bg16/effffffbg25/eg50/bg27/dfbfffffbg65/eg65/eg144/dg112/efff",
  "ffffffdg58/ddg29/dffdfffffffddg20/bfffffffddfbfffffbg36/bg19/efffdffffeff9fffffffff9g6",
  "5/bg65/bg25/eg147/dffffffffdfffffdffdg86/dffffeffffffdg29/dg28/eg360/dfffffdffdg68/dg3",
  "5/dfffffdfffffdg55/eg32/dfffffeg15/9g23/dg41/b"]

/-- Packed bitset 22 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask22 : Nat := sunMask% [
  "g222/540828ffffff580900540805fc8880dccd8ad80804511f0f50480fd26832ff5d11d8a89g13/5848f8",
  "525c01df8f89fffffff54cfcd54cffdd4d64d54cffddfcf4d5cd6cdd4f64fdcfffff7f7ff7eef6dfddfddd",
  "eceg13/d55cf6ffffffd54fe4ffffff159b3bf00a0f181b41fffffff88f03128b21f00a05998f8f184a8f9",
  "80a111f5f1399ab8g13/104af1120e81998f89ffffff744ffc744cff3809f23409f1b888f83089f8744cfc",
  "f98fffb8c8fffcccfc3fddf1b8e8g14/304ff1320cf1310ff0fffffff408fe9c88ff1889f41408f51c88f6",
  "119bf5322bf6118fff5048ff9119f51ffff5g18/104cf4120ef5110ff4ffffff1f0a381f181f3a2b331408",
  "11f98910148f301f0ff4910f9f98c99ff008109f5d11f8f89g14/048f09ffc99114f14ffffff1ccf28184f",
  "0f594f021d4f0118cf0098cf4ff95f35194f1fffffff98ef5f1f7f11bfef8g13/195ff9ffffff194ff0fff",
  "fff144e2f124c2f1a5920545c653aea2a12c9f0ffffff114faf10c82fffffffffddb999f9bg13/1148f012",
  "4c21g12/1539f9f3fbff5f1ff1151ff17ffff71199ff1919f5755fff1f59fff1f9f1bffffbbdbbg14/555d",
  "fff31df11f1ff1ffffff1519391008ff180902140a011f880011c948180804130f0f10f80f9818143fff3b",
  "g18/1f48f0122c011b0f00ffffff1f09281f0f4f5fcdfc1f09091f89081f99391f0d0c1f0f8fff591g13/b",
  "fa98g15/59ff5f4d4fff0f08ffffff555dfd744c4f5f4d44ffffff5cfc4455dd75ffffff554f4fdfcccfff",
  "ffff5f5d55dcecg14/545cfff64e45554ff4ffffff140828744c4f1809121418f118880210c902322af613",
  "ff0f18480f900c501f5d11bae9ag13/1858f012fc05110f00ffffff1f0ca81f088f1f8f819f6f811f88ff1",
  "f89801f188cff0f8fdff88f9f48f01f5d919fa88g15/48f01f0c83ff1f90ffffff546cec5cfc4f5e6d4c5f",
  "ec4ddcfcecf6ed6c546c4c556f6f546e4fd46c5cdf7f7fdffcdg13/557cfe566c6d55ff4cffffff545c6f5",
  "4fd4fdd6d4ff6fc4ffccc4f54cd4f544cff554f5f7e6f6fdf4c5fffdddfdffccg19/564c4g13/1438f8106",
  "80f98ad8f142f0998a88810a9001c38f4f12f0f1f791f902c18ff7d5599b99g13/1868f41a6c21132f00ff",
  "ffff1d1f3919993f191931f51931199931f1d93111393d151f3ff15f7fdf99bf1f5d3199b9bg13/555df75",
  "31d33111f31"]

/-- Packed bitset 23 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask23 : Nat := sunMask% [
  "g222/540828ffffff580900540805fc8800dccd8a500804511f0f50480fd26832ff5d11d8a89g13/5048f8",
  "525c01df8f89fffffff54cfcd54cffdd4d64d54cffddfcf4d5cd6cd54f64fdcffff77f7ff76ef6dfddfddd",
  "eceg13/d55cf6ffffffd54fe4ffffff151b3bf00a0f181b41fffffff88f03128b21f00a05998f8f104a8f9",
  "00a111f5f1399ab8g13/104af1120e81998f89ffffff744ffc744cff3809f23409f13888f83089f8744cfc",
  "f98fffb8c8fffcccfc3f5df1b8e8g14/304ff1320cf1310ff0fffffff408fe9c88ff1809f41408f51c88f6",
  "119bf5322bf6110fff5048ff9119f51ffff5g18/104cf4120ef5110ff4ffffff1f0a381f181f3a2b331408",
  "11f98910148f301f0ff4110f1f98c99ff008101f5d11f8f89g14/048f09ffc99114f14ffffff1c4f28184f",
  "0f594f021d4f0118cf0018cf4ff95f35194f1fffffff986f5f1f7f11bfef8g13/195ff9ffffff194ff0fff",
  "fff144e2f124c2f1a5920545c653aea2a12c9f0ffffff114faf10482fffffffffddb999f9bg13/1148f012",
  "4c21g12/1539f9f3fbff5f1ff1151ff17ffff71199ff1119f5755fff1f59fff1f9f1bffffbbdbbg14/555d",
  "fff31df11f1ff1ffffff1519391008ff180902140a011f880011c948100804130f0f10f80f9018143fff3b",
  "g18/1f48f0122c01130f00ffffff1f09281f0f4f5f4dfc1f09091f89081f99391f0d0c1f0f8fff591g13/b",
  "fa98g15/59ff5f4d4fff0f08ffffff555dfd744c4f5f4d44ffffff5cfc4455dd75ffffff554f4fdfcccfff",
  "ffff5f5d55dcecg14/545cfff64e45554ff4ffffff140828744c4f1809121418f118880210c902322af613",
  "ff0f10480f900c501f5d11bae9ag13/1058f012fc05110f00ffffff1f0ca81f088f1f0f811f6f811f88ff1",
  "f89801f188cff0f8fdff88f9f48f01f5d919fa88g15/48f01f0c83ff1f90ffffff546c6c54fc4f5e6d4c5f",
  "6c4d5cfc6cf6ed6c546c4c556f6f546e4fd46c5c5f7f7fdffcdg13/557cfe566c6d55ff4cffffff545c6f5",
  "4fd4f5d6d4ff6fc4ffccc4f54cd4f544cff554f5f766f6fdf4c5fffdddfdffccg19/564c4g13/1438f8106",
  "80f98ad8f142f0998a88810a9001438f4f12f0f1f791f902c18ff7d5599b99g13/1068f4126c21132f00ff",
  "ffff151f3911193f191931f51931199931f1d93111393d151f3ff15f7fdf99bf1f5d3199b9bg13/555df75",
  "31d33111f31"]

/-- Packed bitset 24 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask24 : Nat := sunMask% [
  "g224/ddg10/9fefff9f9g21/9f8fffdffffffdfbffffffffbdg19/bffdd9bg20/ddg15/dfdg16/dg17/ddg",
  "21/dg23/ddfbffb9fbfb89feffffffff99g22/8dffff8feffbfdfffbfffbg13/bffeffffffffb99f8fffff",
  "ffffdfffffffffbf9ffbbffffbbf9cg16/9g11/dcffbfddfbfffeg14/bfffffffbefbbfbg10/edcfefffff",
  "fbffffebf9ffffcdcfeg12/b99g15/bg23/bffefefafeffbb9ffeffffffffdebbff9dbffaffbbfefffff99",
  "fbg20/8fffff8dc9bfffffbg19/9fefbfffd9bf9df9fffffffbfdffafffffffbdfaabdffabfcffeeg12/b9",
  "dfdffffffff8ffdfbfff9g19/b9fffbffffffb9dffeffffffbddfbfbbdfbffadfaafddfefbafefeg18/b8g",
  "34/b9fefffadcfbg12/bdfdfbfbffffff9fffbd9ffbg24/bfdffffffdfbffffffbdbg16/dfffffb9dffbfb",
  "g117/bfdfbabf9fffffdffeff9f8bffddfeg14/9f8fffdg17/bg29/9f8g116/edffeffdfffbabfbabc9fff",
  "fcdefeg12/bbffbffcdffff8bedbbfff9bbaffbg14/bfffafaff9ff99f9effffffbfdcbebf9fbfbf9fabff",
  "ffcfbf9cg16/9f8fffffffffdcfbbfddbbbfbcag16/efafffc9bff9f9efffffffdfcfffffdffffffeeffff",
  "cffffceg14/dffeffffffffdfcdg10/cg15/dfefefffcfffdffcefffffffcdcfffffffffdfffffefffffdd",
  "dg15/ddfdffeffffffdcffffdddffffeg39/cfdfafffdfff8ffaffcffcff8fdbg14/9ff8ffffffffcfd9bf",
  "ffdfffbg17/9fffffaffbbfbff8eg13/bbfffbbbg11/bg29/bfffffffffbfbg22/bbffbffffff"]

/-- Packed bitset 25 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask25 : Nat := sunMask% [
  "g224/dg19/bg27/dffffffffbffffffffbg20/bffdf9bg20/ddg15/dg18/dg17/ddg21/dg26/bffbffbg38",
  "/cg20/bg26/9ff8fffffffffdg23/9g29/ddffffddg47/efeg14/dffffcdffeg14/9g42/efefafffffffff",
  "efffffffffebfff9g17/9fbg26/9df9g26/9ffffffffdff9df9fffffffffdffag13/dffabg20/dg10/9ffd",
  "fffff9g24/bffffffffdffeffffffffdfbffbdg11/dfeffafffeg19/cg41/adffbg15/dfbg51/dfbg25/df",
  "ffffbfdg124/dfbaffbg11/df9fffdg17/9fffffdg17/bg29/9f9g120/eg19/cfffeg19/cfffffdfffffff",
  "fbffeffbg18/affffbffdfffefffffffffebfffbg17/bg17/bg24/eeg18/effffbfffbffefffffffffcfff",
  "ffdg12/dg20/dg11/dfddg10/dg15/dfffffffcfffdffdeffffffffdcg15/eg24/dffffeffffffddffffdd",
  "g47/dfafffdfffffffffcfffff8g17/9g11/dfdfbfffdfffbg17/9fffffafffbfbg17/bbg47/bg11/bg22/",
  "bbffbffffff"]

/-- Packed bitset 26 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask26 : Nat := sunMask% [
  "g338/dg16/dg36/dg22/dg26/bffbg17/9dg22/cfffff9ffffffdg34/9df9g64/dfffffdfffffeg41/efeg",
  "14/bffffefefeg14/bg48/effffbffefffffffffefbff9g16/99fbg26/9dd9bg25/9fefbfffffff9df9g12",
  "3/dg10/ddg64/9fffffbfdg33/ddg47/bg16/dfffffbffffffbg121/bfffdg11/9f9fffdffeg14/bf8fffd",
  "g47/9f8g120/effdg17/defeg16/bg23/bg18/affffdfff9ffefffffffffebeffdg17/deg18/afffffffff",
  "ddfbffddfffffeeg16/efefffc9fffdf9efffffffffeg23/eg15/dg41/dg11/dfffefffffffffeg39/dffd",
  "ffeg12/ddfffffeg63/8g17/bg11/dfdfbg25/9fffffafffffbfffeg13/bg18/bg64/bg10/"]

/-- Packed bitset 27 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask27 : Nat := sunMask% [
  "g236/9fefffdf9g21/9f9fffdffffffdg10/bg24/d9g21/ddg17/dg16/dg17/ddg21/dg26/bffbffbfffff",
  "eg32/cfffffffeg39/9ff9g21/9g11/bg17/9g11/ddffffddfffffeg39/efefeg19/efeg65/effffbffeff",
  "fffffffebbff9dbfffffbg38/8de9bg25/9g11/ddf9g23/affdffbg20/9ffdffffffffcffdg38/9g14/bff",
  "bdfbfffdfabfddfeg62/9fffffag21/bffffffffdg35/dffffffffbffffffffbg16/dfffffbffffffbg121",
  "/bbg16/9ffffdg18/9g53/9g120/effdfffffffbbffffffffdeg18/bfffdffffffffbg10/bg18/eg10/bef",
  "ffffffffebeffffbfffbfabffffffffbeg16/bfag10/efbfffffffffeeg16/efefffeffffbffefffffffff",
  "efffffdg17/cg15/dg41/dg11/dfffefffffffefeg15/efffffdddg15/ddffffeffffffdcfffffdg53/dg1",
  "5/8fdg15/9g11/cfdfbg25/9fffffafffffbfffeg13/bffffffbg11/bg41/bg22/bg10/"]

/-- Packed bitset 28 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask28 : Nat := sunMask% [
  "g338/dg16/dg36/dg22/dg26/bffbg17/dg23/9g20/bg16/eg77/dfffffdfffffeg41/cfeg14/dg22/9bg4",
  "2/efefffffffb9g12/effff9g10/efffff99fbg56/9g11/9df9g117/dfffffdg11/dg28/9g35/9fffffbfd",
  "g19/bg13/ddg38/bffffffffbg16/dfffffbffffffbg119/dfbaffbg11/df8fffdg17/bfffffdg17/bg29/",
  "9f8g117/dffeg13/cfffffcdffeg13/bfffffddffff9g11/affbg14/bfffafbffbffbdffefffffffffcbff",
  "fbg17/bg17/bg12/dfffffdg25/effff9fffbf9g10/cg18/cfffffeg14/dg11/dfddg10/cg15/dg11/dffc",
  "fffffffffdcg39/dg18/ddg47/dfag13/cffcff8ffbg14/9g11/dfd9bg25/9fffffbffbffbff8g14/bg18/",
  "bg64/bg10/"]

/-- Packed bitset 29 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask29 : Nat := sunMask% [
  "g338/dg11/dffffffffeffdfffffdfeffdg26/eg15/dffeg26/beeg14/89fbbffdffffebeafffbfafffffd",
  "ff9fffbffffffffbg22/efe9ff9bf9g12/eg13/cfffff8fffafffdfffcfefff9g11/cfcfefffffffafeg21",
  "/afffffdg13/eg16/bffffeg18/bg53/bg14/eg19/99fbg17/9ffffffffbdd9g26/edffeffffffffdf9eg1",
  "22/dg10/ddg22/9ffbg38/9fffffbg35/d9g12/dfffd9g29/bg16/ddffffbfdffffbg28/ebfafffbfbffff",
  "fdffdbf8fffbf8ffeffcff8fe9g28/efffbff9ffbbfaeg227/effdcg16/9ebfffdddfffbeffffff9fffffd",
  "ffffefaffffdfffffbg18/efffcdfff9ffeg14/ddg16/dfffffdg23/ddfbg26/ddfffffdffffdg16/efceg",
  "11/cffcfefffffdfffdfddffdffefffffeg32/dfdfffffffffdffceg16/eg26/cdffffdffdffeffeg38/ef",
  "fcg16/efffffdg15/8febffffffffcfcfffbffbffffffff9fc9g26/9fdfffafcbffbff9eg15/dg15/bfffb",
  "fffdg53/dfffbg10/"]

/-- Packed bitset 30 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask30 : Nat := sunMask% [
  "g338/dg34/dg42/dg46/8dg10/eg59/9g29/cfffff8g11/efffff9g11/cfcfffffffffafeg41/eg16/bfff",
  "feg18/bg53/bg34/bbg28/bg168/dg10/ddg64/9fffffbg35/d9g47/bg22/bffffffbg28/eg29/efffffeg",
  "45/eg227/effdg17/deg11/eg17/efbg29/efffeffff9ffeg32/dg29/ddfbg26/ddfffffdffffdg16/eg17",
  "/cfeg15/dg41/dfdfffffffffdfffeg49/dfffffeg83/bg17/bg41/bfdfffbfdfffbg101/bg10/"]

/-- Packed bitset 31 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask31 : Nat := sunMask% [
  "g338/dg29/dffffdg42/dg154/9g11/dfffff9g11/dfdfffffffffbg23/bg60/bg53/bg34/bbg28/bg168/",
  "dg82/bg54/9g29/bg17/dffffbffffffbg46/dg294/dg17/9g11/bg20/bg74/dg30/dg29/dfffffdg53/df",
  "ffdg43/dfffffffffdg47/ddffffdg89/bg17/bg47/bfdfffbg35/bg61/dfffbg10/"]

/-- Packed bitset 32 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask32 : Nat := sunMask% [
  "g338/dg34/dg42/dg46/ddg70/dg29/dfffff9g17/9g11/dfdfffffffffbg84/bg53/bg34/bbg28/bg168/",
  "dg10/ddg22/9g41/9g41/ddg17/bg47/dffffbfdg346/dg17/dg32/bg38/dg35/dg29/dffbg91/dg41/dg1",
  "1/dg53/dg73/dg15/dg59/dfdfffffdg23/dg15/bg61/dfffbg10/"]

/-- Packed bitset 33 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask33 : Nat := sunMask% [
  "g338/dg34/dg42/dg31/eg14/8dfbfffdffffeffefffffag44/efffffbffbg12/eg19/afffafffffffefef",
  "ff9g23/afeg27/dg54/bg53/bg34/99fbg17/bg39/dg13/bg123/dg10/dg71/bg35/dg48/bg22/bffffffb",
  "g31/efffbfbg11/efffbfbffeffeg34/effffffbfffbfaeg230/dg17/9fbfffdg13/bg23/bg22/dffff9g1",
  "7/dg17/dfffffdg53/dffffffdg21/effeg11/effcfeg15/dffefffffeg34/dfffffffffdfffeg16/eg32/",
  "dffffffffeg38/effeg38/afebffffffffefefffbffbg44/afcbffbffbeg31/bg65/bg10/"]

/-- Packed bitset 34 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask34 : Nat := sunMask% [
  "g236/9f9fff9f9fffffbg10/dbfffbf9fffdfdffffdbg27/ddfffffd9fffdf9g15/ddffffefffffeffffff",
  "cg10/dffffdeg11/eeffffdg22/ddcfeg22/bffbffbfffdfcffffffff8dfeffffffffeeeaffffffffcffdg",
  "44/9cf9fffffffffefffffdfffff8ffbfcfffff8ag10/ecffff9affffddffffccdffffdffffafeg15/9cg1",
  "0/bag11/eeffffbfffffafffffaffffeaeg16/affffeeg42/effffag13/baff9fbfffffbffffffffbbfbg1",
  "7/9ffffffff8de9bffdffffafeg28/df9g17/bfffffaffdffbg17/bff9ffbffffffffcg29/9g11/9g14/bf",
  "ffdfbfffdfabfcdfeg20/9ffbfffcg34/9fffefag21/bffffffffdffffddg17/bffffdffffffdg17/bg16/",
  "dddfffbffffff9g23/efcffcefdfffefeffffffffeefefffefcffffffffdffdg39/effeg10/bbg16/9ffff",
  "dg12/afffff8fffffdg17/ag16/dfffffddfffff8eg15/dffffffeffffffffefceg17/dfffffdg14/efeg1",
  "7/cfffeffdg15/efffffdfffffef9bffffffffceefffffffffeeffffffafffcfdfffeefbffffffffefag16",
  "/efefffedfffcf8effffffffeebfffffbfffcf8bffefffffccg11/cafffef8fffffdfffccfbffdfdfffeea",
  "g15/ccfefffcffffdf9effffffffeefefffdffffefffffeffffcfcfffffffffeecfffdeg40/dfdffffffff",
  "fdfffeg20/eg22/eeg10/eefffffeg58/bfdbfffffbfffff9ff9fdbg10/dfffbffbfffffdffdfddg26/9fd",
  "fffbfdbffbff9g12/bfbfdffffdg10/9dg12/dfffffffffddg34/dddfffbfffff9ffff"]

/-- Packed bitset 35 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask35 : Nat := sunMask% [
  "g242/9f9fffffbg10/dffffbf9fffdffffffdg35/d9fffdfdg15/ddg17/dg10/dg23/dg22/dg38/eg20/eg",
  "11/cg47/ddfdg33/bg11/dg17/ddffffdffffffeg28/bg12/effffbfffffbfffffbffffefeg65/effffbg1",
  "3/bbff9fbfffffbg38/8de9bfffffffafeg28/df9g17/bfffffaffdffbg20/9ffbffffffffcg29/9g11/9g",
  "18/dfbfffdfabfcdfeg20/9ffbg38/9fffffag21/bffffffffdg23/bg11/dg34/dfffffbffffff9g28/cff",
  "dg14/eg17/dffdg53/bbg16/9ffffdg18/9g53/9g16/dg15/efeg39/efeg17/efffeg24/dfffffffbbffff",
  "ffffdg12/effffffafffdffffffffbg10/ag18/eg10/beg10/bfffffbfffffabg28/ag12/bg10/ag18/eg1",
  "1/efffffffffefffffdg15/cfcfffffffffefcfffdg41/dg11/dfffeg55/eg67/dg15/dfdg11/dg15/dfdg",
  "27/dg29/bg83/bg10/"]

/-- Packed bitset 36 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask36 : Nat := sunMask% [
  "g338/dg29/dffffdg18/dg23/dg35/dg10/ddg22/dg47/dg29/dfffff9bg11/dffff9g11/dddfffffffffb",
  "g18/dg10/bbg17/bfffffbg83/bg17/bg16/bbg28/bg168/dffffffffbfddg22/9g41/9g36/dfffffdg17/",
  "bg47/ddfffbg35/dg205/dg77/dg28/dffffffffbffffffffdg32/bg38/dg23/dffbffffffffdg29/dffbf",
  "fdg35/dg52/dg41/dg11/dg127/dg15/dfdg11/dg45/dfdfffffdg23/dg29/dg47/dfffbg10/"]

/-- Packed bitset 37 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask37 : Nat := sunMask% [
  "g268/dfffdg35/dffffffddfffdfdg15/dg29/dg47/dg70/dffdg44/dg18/dg16/bbg11/dffffbg12/ddff",
  "fffffffbg18/dg10/bbg17/bfffffbg11/bg71/bg17/bfbfffffbg38/bffbffffffffbg32/bg17/bfffffb",
  "fffffbg20/9ffbffffffffdg41/dg18/dfbfffdfbbg25/9ffbfffdg34/9g27/bffffffffdg23/bg11/dg35",
  "/ddfffbffffff9g121/bbg16/bffffdg18/9g23/bg29/9g16/dg36/dfffffdg34/dffffffdg21/dfffffff",
  "bbffffffffdg19/bg12/bg38/dfbg11/bg11/bbg28/9fffffdfffdffbffdfdg21/dg11/dg34/dg17/dg41/",
  "dg243/bfbfdffffdg10/bg13/dg46/ddfffbfffffbffff"]

/-- Packed bitset 38 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask38 : Nat := sunMask% [
  "g338/dg53/dg23/dg25/bffbg17/8dfeffffffffefefffffffffdg47/9ff9g26/cfffff8bg16/9bg10/cdd",
  "fffffffffafeg16/dg11/bg29/bffffefeg16/bg48/effffbg17/bg16/bbfbg26/bffbg41/bg26/dffbg20",
  "/9ffbffffffffcg29/9g11/9g18/dg10/ddg64/9fffffbg35/ddg17/bg29/bg16/dddfffbffffffbg28/cf",
  "fdfffffeg17/cg54/eg230/dg17/deg11/effffffbg10/efbg10/bg18/efffedfffdffefffffffffeg22/d",
  "eg11/eg16/dcfbffdg23/dcfefffcffffdffefffffffffeg21/cfefffffffffefefffdg41/dg11/dfffeg5",
  "5/eg83/9g17/bg41/9fdfffbfffffbg17/bg83/bg10/"]

/-- Packed bitset 39 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask39 : Nat := sunMask% [
  "g332/dfffffdg11/dffffdg59/ddg23/dfbbfeffeg14/8df9fffdfedfefeefffffaffafedg11/dffbg19/e",
  "fbfeff8ffbffbbg11/cg13/cfffffafff8fffffdfefefef9g23/afeg27/dfff8fffffffffcfeg13/d9ffff",
  "cfffeffdffdfffffffdbg40/9dcfcfffffff99ffdffffffffbeg15/cdfdff99f9fffdg10/9ff9g38/bdg10",
  "/9df9g117/dfffffdg10/ddg28/bffbg32/9fffffbg18/bff9g13/d9g47/bg22/bffffffbffbffffffffbf",
  "bbfeg11/effefffbfabg10/eeffbfbffefeag34/efafafeafffbfaaffffffff9dbg15/9f8fff9f8affdffd",
  "ffffefffbf8fffff9g33/ddfffffdefff9f89g116/dffcg13/dfffffd9fbffffffefffffffbff9ffbff9g1",
  "1/ddfbffbg14/bfff8fbff9ffb9ff8ffffffff9cf8ffbg17/9fffffdffefffefeffbffffffcg11/dfffffd",
  "g16/dffcfffcffff9g12/dfffeffeg11/cffcffeg14/dffeffeffeg16/cg15/dfdfffffffffdffccffffff",
  "fffefffeffeg32/dffdffeffeg10/dfffffcg21/efccg16/cg15/effcffaff8ffffffffefefefbff8fffff",
  "bg34/cfcfafcaffbff8affffffffbfbg20/bbfbbg37/bg23/bffbfffffff"]

/-- Packed bitset 40 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask40 : Nat := sunMask% [
  "g338/dg16/dg59/ddg23/dfbffeffeg14/cdf9g20/bg37/effffffdg38/efffcg13/dg23/efeg31/efffff",
  "ffffcfeg26/dffdfffffffdbg41/defcfffffffb9ffdffffffffbeg21/99fbfffdg52/bdg10/9df9g117/d",
  "fffffdg40/bg35/bg24/bff9g62/bg22/bffffffbffbg116/9fbg21/dfdfffdg11/bg53/9f8g117/dffcg1",
  "9/d9ffffffffefffffffbfffffbg14/ddfbffbg14/bfff8fbff9ffb9ff8ffffffffbfffffbg17/bfffffff",
  "feffffffffbg44/cffffffffbg12/dffffffeg17/eg14/dg25/cg15/dg11/dffcg10/efffeg35/dg19/dg2",
  "9/ddg16/dg24/9g71/8affffffffbg23/bg40/bg23/bg10/"]

/-- Packed bitset 41 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask41 : Nat := sunMask% [
  "g338/dg77/dg23/dfffffffeg14/8dfbfffdffdfeffefffffag44/effaffbffbbg11/eg19/afffafffffff",
  "efefff9g23/afeg27/dg13/dfeg19/dfffeffdffdfffffffdbg41/dcfcfffffff99ffdg31/9ffbg17/bg39",
  "/dg10/9dfbg117/dfffffdg40/bffbg38/bg84/bg22/bffffffbg49/efffffbffeffag34/efafffeafffff",
  "aag224/dffdg20/9fbg17/bfffffbg12/dffffbg18/9ffffbfffbg35/dfffffdg53/dg11/dg12/dfffeffe",
  "g14/cg17/dffeffeffeg34/dfffffffffdg20/eg32/dffffffffeg38/effeg41/bg10/effffffbfffffbg4",
  "0/dbfffffbg32/bbg64/bg10/"]

/-- Packed bitset 42 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask42 : Nat := sunMask% [
  "g338/dg76/ddg23/dfbbffffeg14/8dfbg20/bg41/eff9ffbffbg12/eg13/cfffffafffag13/9g23/afeg2",
  "7/dg13/cfeg13/d9ffffcfffeg14/bg41/dcfefffffffd9g11/beg21/99fbg17/9g38/bdg10/9df9g117/d",
  "fffffdg10/ddg28/bg35/9fffffbg18/bg16/d9g47/bg22/bffffffbg335/dffeg20/dg19/bg17/dfffffb",
  "g18/affffdfff9ffeffffffffdcfeg20/dg36/dfffffdg16/dffefffcffffdg12/dfffeffeg11/cffcg17/",
  "dffeffeg35/dfdfffffffffdffcg50/dffdffeg41/effdg32/effcffaffbg14/bffag44/affbffbff8efff",
  "fffffbg23/bffbg61/bg10/"]

/-- Packed bitset 43 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask43 : Nat := sunMask% [
  "g332/dfffffdg16/dg60/dg23/dffffeffeg14/8dfffffdffdg58/9ffbffbg32/efffag13/dg23/efeg31/",
  "afffffffffdfeg26/dffdfffffffdbg41/dcfcfffffff99ffdg31/9g17/9g42/dg10/9dg119/dfffffdg40",
  "/bffbg60/dg62/bg22/bffffffbg119/ddg22/dfffffdg19/9g34/dg10/9f8g117/dffdg20/9g25/bg11/d",
  "dffffbg18/bffff9fffbg98/dg21/dffffffeg32/dffffffffeg44/dg17/eg35/dg50/dg16/dg83/efeg10",
  "/8g33/bffbg72/"]

/-- Packed bitset 44 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask44 : Nat := sunMask% [
  "f8fffff91dfff115f3ff1df2f405f2f004ffff37f3f004faf80cf2f44ffefaaefbf004fff666f6f80cf2ff",
  "15fff197f3f804f2f11ff3g109/bffeff9040af115f3fffffff50712f1f4efff151bf124f2f90403f54fff",
  "f98c8bffffffff3733f12402ff151ff1860ff10402f10f92f8ff8ffb26f2f31533ff0d02fffffff2043fff",
  "1513f115f3f80412f66ff6f8cc8bf0048ff2f762ffffffff951ff98efafffffff2ffa2f8ff8ff8c62ff35f",
  "3fff6f6ff6772fffffffff773ff04g10/ccffff8de8ff0461ff3773fffffffff571fffff8ffffffff24f8f",
  "ffff8ffa8c8bf31573ff050ff6f5f3fa8cafff5557fa45fbfa040ff64ff7fecccffa8c8ff2f6a3f2448bff",
  "fffff38603ff8c8bf20f83f8ffcffa2662f11573ffad8aff8dfaf0062ffff513f005f2f8f402fe6ff6f88d",
  "cbfbfeaff22626f01d06fff5fff18602ff1402ff2f82f9ff9ff80432f11533fff732ffffffff043fff3513",
  "g13/44ffff8ce9bff041ff226f2fcccdeff551ff5cff6fffffff40f92fcff8ff9f602f11533ff0f02f4050",
  "6f1153fff151ffc8cfaf80f02f44ff6f88ccbf0f40ffffffff88402ff151ff1864af48f0ff00fc2faffaff",
  "91f3ff19f33ff0f23f40f66f2afffff1f33f00ffff80f2fff4ff7fffffff0ff2fff2f22f40f22ff3f3ff1a",
  "f22f00f22f00faff9ffdff804f2ffffffff4546fffffff0062fff1713f004f2f80c82ff4ff6ff8c8bf8f40",
  "fffa622f80f02ff555ff18602f88f8af00f82f8ffcffffffff115f7fffffffc47d6f4fcefff5dd7f04cfff",
  "804c7fffffff8dccff8cfcff226e6f014f7ffffdff197dff004e6f00ff6ffffdff8fc13f1f5fbffff57f4f",
  "512f0f43ffff557f0fcf2f8f416fcfff7f8ff9bf8f41ff2ff32f0f413fffffff1f69ff0f413f2ffb2faff8",
  "ffffffff315b3ff0582fffffff604afff15f3fa04f6ffffffff5ff6fbfd9ff2048ff666e6f337b3ff159ff",
  "7f682f2fc82f22fa3ffffaff84f26f9dfbbff6532f45566f44cfffffffff664f6f8f422fccffef8dcabf26",
  "62ff26622f854a2ff553ff1c662fffffff04fa2ffffeffa262ff3b733ffafabf66f6ef6f62ffff777f226f",
  "2fe2622feeffefaaeabf22e2ff22622f3f733ff373ff3b6faf2f62ff22ff2fffffff804f2f155f3ff85f2f",
  "405f2f4f4fffff5f3f804fafcf4f6fffff6f88cfbf98cfff737f3f044f3ff9dfff5d7fff444f6f44ff6fef",
  "fdffe5456f777f7ff455ff64556f6447fff5557f64cf6ff4656f64ff6feccfff664dff66ff6f64fd7ff555",
  "ff7ce56fffffff6cfd6fafffff814f2f555f7ff8dfaf4c5f6f88cffff15f3f414f2f885f2f44ff6fc8cfbf",
  "4f4ffff26f6f004f2ff15fff9bffbfaaefaf20ff2f9ff9fff8402f115f3ff0702f50502f88cafff151fff4",
  "4f6f80602fffffff98c8ff1151ff22622f00442ff151ff3a662f08ff2f02f82"]

/-- Packed bitset 45 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask45 : Nat := sunMask% [
  "f8fffff915fff115f3ff15f2f405f2f004ffff37f3f004faf804f2f44ffefaaefbf004fff666f6f004f2ff",
  "15fff197f3f004f2f11ff3g109/bffeff9040af11573fffffff50712f1f4efff151bf124f2f90403f54fff",
  "f98c8bffffffff3733f12402ff151ff1860ff10402f10f92f8ff8ffb26f2f31533ff0502fffffff2043fff",
  "1513f115f3f80412f66ff6f8cc8bf0048ff2f762ffffffff151ff98efafffffff2ffa2f8ff8ff8462ff357",
  "3fff6f6ff6772fffffffff773ff047fffffffffccffff8de8ff0461ff3773fffffffff571fffff8fffffff",
  "f24f8fffff8ffa8c8bf31573ff050ff6f5f3fa8cafff5557f245fbfa040ff64ff7fecccffa8c8ff2f6a3f2",
  "448bfffffff38603ff8c8bf20f83f8ffcffa2662f11573ffad8aff8dfaf0062ffff513f005f2f8f402f66f",
  "f6f88dcbfbfeaff22626f01506fff5fff18602ff1402ff2f82f9ff9ff80432f11533fff732ffffffff043f",
  "ff3513g13/44ffff8ce9bff041ff226f2fcccdeff551ff5cff6fffffff40f92fcff8ff9f602f11533ff0f0",
  "2f40506f1153fff151ffc8cfaf80f02f44ff6f88ccbf0f40ffffffff00402ff151ff1864af40f0ff00fc2f",
  "affaff91f3ff11f33ff0f23f40f66f22fffff1f33f00ffff80f2fff4ff7fffffff0ff2fff2f22f40f22ff3",
  "f3ff1af22f00f22f00faff9ffdff804f2ffffffff4546fffffff0062fff1713f004f2f80482ff4ff6ff8c8",
  "bf0f40fff2622f00f02ff555ff18602f88f8af00f82f8ffcffffffff115f7fffffff447d6f4f4efff55d7f",
  "044fff804c7fffffff8dccff8cfcff226e6f014f7ffffdff197dff004e6f00ff6ffffdff8f413f1f5fbfff",
  "f57f4f512f0f43ffff557f0f4f2f8f416f4fff7f8ff9bf0f41ff2ff32f0f413fffffff1f69ff0f413f2ffb",
  "2faff8ffffffff315b3ff0582fffffff604afff15f3f204f6ffffffff5ff6fbfd9ff2048ff666e6f337b3f",
  "f159ff7f682f2f482f22fa3ffffaff84f26f9dfbbff6532f45566f444fffffffff664f6f8f422fccffef8d",
  "cabf2662ff26622f054a2ff553ff1c662fffffff04fa2ffffeffa262ff33733ffafabf66f6ef6f62fff777",
  "7f226f2fe2622feeffefaaeabf2262ff22622f3f733ff373ff3b6faf2f62ff22ff2fffffff804f2f155f3f",
  "f05f2f405f2f4f4fffff5f3f004fafcf4f6fffff6f88cfbf98cfff737f3f044f3ff9dfff5d7fff444f6f44",
  "ff6feffdffe5456f777f7ff455ff64556f6447fff5557f644f6ff4656f64ff6feccfff664dff66ff6f64fd",
  "7ff555ff7c656fffffff64fd6fafffff814f2f555f7ff8dfaf445f6f88cffff15f3f414f2f805f2f44ff6f",
  "c8cfbf4f4ffff26f6f004f2ff15fff9bffbfaaefaf20ff2f9ff9fff0402f115f3ff0702f50502f88cafff1",
  "51fff44f6f80602fffffff98c8ff1151ff22622f00442ff151ff3a662f00ff2f02f82"]

/-- Packed bitset 46 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask46 : Nat := sunMask% [
  "g224/ceffff5dg15/dfdg21/5cg17/7ff7g13/dfecff74cd7g19/bfd3fff0d2ffffffff3f53g15/0f7fff6",
  "ffffbdfbff6ffeg16/73ffffefffffffffaffag14/bffffffffeg32/dfffffbg11/3ff7g10/75g17/cffff",
  "fffff9f8fffffffff5g11/dg16/bffcff7ffffffdfdffeffeff2ffag14/7ffffffff8g15/efebf9ddfbg13",
  "/9dfbg14/affebffeffff9ddfbffffeffbg20/eg11/afffffffffcffff99fbfffffbfffffffffbg22/cfff",
  "ff9ff9ffffffffabg13/dg15/df9g10/623ff37b3ff2f2fffffeg21/3f77g16/eg16/73ffff66ff6af2ffe",
  "g12/1f3fff9f37ff0f2ffcefeeg19/80f6fff7ff7g14/3f2g11/bfffffffff0ff2fd9fbg10/7f3ffffffff",
  "f5fffffffff9g19/cfag13/efffffff6f6g13/dfffffbfffff8g17/9fff7fffffffccfdef5g17/a0ff7fff",
  "ffff9dfdffeffeff22g16/7ffdffb0fe6f89g13/33g10/7ffffffafff5g17/cfefffff7g16/b7g15/7g12/",
  "bg15/3fffff85g10/15g22/dffffffdfff6ffffff67g15/7f7fffefeffffbg11/6ff6f9dffbffefffffffe",
  "efdfdg15/bf4f6fdcffffdfffbg25/5f6fffffffff9ffafffffffffafafffbfbbffffafffefeeg20/afeaf",
  "feffeffbfbbffffefffbfbg11/bg11/afffbg12/7fffb55fbfff5ffff9dfbfff5g17/5fffffffffb9dfbff",
  "ffffff3g42/6f6fff7f7fff57ffefddefff5g17/6f6f6fff6fffdfffffffff6fff6fffffffff5dff7g11/e",
  "ffdg217/"]

/-- Packed bitset 47 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask47 : Nat := sunMask% [
  "g224/dfffff5g40/dg42/7g22/bfdffff0dfffffffffbf7g16/0g10/bdg30/eg27/bg41/dg17/bg42/bg64",
  "/bg42/effff9ddg15/9dg16/bg11/9ddfffffffffbg42/effff99g58/bg30/dg12/effff37ffff3g29/3g3",
  "6/7fffff6ffffbg17/1fffffbfffff0fffffeg22/d0g52/d9g24/7fffffffffbg19/eg23/7g21/bfffffbg",
  "29/dcg22/b0g10/9dg10/bg29/99g36/7g17/cg41/7g28/3fffff8g11/17g29/dg11/7g40/6ffffbdfffff",
  "eg30/4g51/bg12/efffffbg35/ag11/bg41/bg17/5g46/bdg54/efffff7g35/eg35/7g236/"]

/-- Packed bitset 48 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask48 : Nat := sunMask% [
  "g224/eeffff5dg39/5dg20/7g13/dfeffff6g22/bfd3fff0dfffffffffbfdbg15/0f7fffeffffbdfbg23/b",
  "ffffefffffffffaffag23/eg32/dg32/dg17/cg21/7g11/dg16/bg12/dffffefffffag42/efeff9ddg15/b",
  "dfbg14/affeffffffff9ddffffffeffbg32/efffffffffeffff99fbfffffbg32/efffff9ff9ffffffffag1",
  "4/dg15/df9g10/667ff77ffff7f6g27/7f7g17/eg16/77ffffefffeg18/7fffff9ff7ff0ffffceg22/c0ff",
  "ffffff7g38/2ff2g15/7f7fffffffff7fffffffffbg35/efffffffef7g19/bg128/3bg17/bfffdg42/bg29",
  "/bg15/3fffff8dg10/9g23/dffffffdfff7g29/eg18/eff6ffdffbffefffffffeg27/cffffffffbg27/eg1",
  "2/afffffffffefbfffffbbffffbfffeg23/afffffeffeffbfbg11/bg11/bg11/bfffbg12/7g11/5ffffbff",
  "ffffdg85/6fffff7ffff7ffeg29/6fff6g17/6g10/dg14/eg220/"]

/-- Packed bitset 49 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask49 : Nat := sunMask% [
  "g224/deffff5dg15/dfdg21/ddg34/dfeffff7g22/bfdffff0dg11/7g16/0g10/bdg24/7fffffeffffffff",
  "fbg59/dg60/dg23/dg29/dg53/efffffddg16/dg29/ddg52/effff9dg46/9g55/6ffff77ffff7g29/7g36/",
  "7fffff6g22/5g11/0fffffeg22/d0g47/3fffff9g24/7fffffffffbg65/bg35/dcffffdg17/b0g10/9dg34",
  "/baffff9dg36/5g59/7g28/7fffff8g11/9g23/dffffffdg52/6fffffdfffffeg35/eg36/eg22/eg41/aff",
  "fffefffffbg41/bg12/7g11/7g11/7g398/"]

/-- Packed bitset 50 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask50 : Nat := sunMask% [
  "g224/dfffff5g40/ddg17/7g16/dffffff5fdg20/bfdffff5d2ffffffffbfdbg15/5fffff7ffffbdfbffef",
  "feg22/efffffffffaffag14/bffffffffeg32/dg17/bg13/75g17/cfffffffffdg11/5g11/dg29/dg58/9d",
  "dfbg13/9dg16/ag11/9ddfbfffffffbg47/99fffffffbfffffffffbg22/cffffffff9ffffffffabg13/dg1",
  "5/df9g10/ee3ffffffff3f2fffffeg21/3g19/eg16/77ffffefffffffffeg12/5fffffbff7ff9ffffffffe",
  "g19/91fffff7g17/3g28/d9g24/5fffffffff9g35/efffffffeg15/dfffffbfffff9g122/33g17/bfffdg8",
  "8/3fffff9dg10/9dg22/dffffffdg10/7g22/efeffffbg14/6f9fffbg10/eefdg17/bfffffdfffffdfffbg",
  "37/9g14/bfffbfffffffbg27/bg11/bfbbffffffffbg25/bfffbg16/b5dfbfffdffffddfbfffdg28/ddg10",
  "/7g42/ef6fffff7fffd7ffffffeg33/dg23/ddg17/dg217/"]

/-- Packed bitset 51 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask51 : Nat := sunMask% [
  "ffffffff7fffff5dffff7ff7fdcdfffcdefffffffffe4cfffd5ffffddffffefefffd5ffffefefeg19/e6df",
  "fff7ff7g122/3dg10/afbffffcefffffffff2effff1f1fffdffffffdbg11/bg15/deffff3d1fff0f9g14/b",
  "1d3fff0df3fffffffefcg10/1df3ff0f3ff7fff7fafebbfffffffeffeeg14/defefffffffeffe6g10/6fff",
  "5f7fffefeg20/ecg10/ccg10/57g34/e4fcfffffffffeeffff5g10/efdfbfabefffffffffe4dfffbfffff7",
  "fff7feddfffffffffbg17/bcg10/a2ff7ffffffff6e6fff3fffffafafffafffffbeaffffffff62fffffff3",
  "ffeeg19/bg15/bfffff3f3fff2fafffffffff6ff2fb1d3fffff37g31/6effff8de9bff7ffffafefag26/5f",
  "97g10/22ffff3fffff23ffffbg18/bffff3g14/7g35/efff6g10/bfffdfbfffcfabfccfeg20/8cfbfffcg1",
  "9/bbg13/9fffefeefbg15/6ff2ffffffffcd67fffffffeffeffffffff2adf3ff0fbfffcg19/bbg14/cffff",
  "aafbfff0fe7g14/5g10/ccfdffcg11/e6ffffe4g10/ddfdffffffffeffeeg13/dfffff76ffffc4g13/3bg1",
  "5/ddbfffdg13/bffff9g11/bfffff5fffffbeg22/7fffffbeg14/7dffff7de7fffffffefeeffffffffe7dg",
  "21/77ffffefeeeg15/efff6ffdg15/eff6ffdfffffef33ffffffffdeg10/eef7ffffafffcffefffffbffff",
  "7fffffaag14/cefeffffffffcfa6ffffffffefafffffbfffafabfeeg16/afffbfeafaffefffefbffbbffff",
  "fffbffbbg13/bbffefbfffffaaffeffffffff7efefffdffffedffffeffffcfcg10/6cfffcfffffffffeg31",
  "/dfffff66dfffcfffeffffffff7g11/6ffffeeg16/76fffff7ffff6eg46/eeg122/3fbddffffdg10/9g12/",
  "7df7ff5g10/bfffff55ffffffffbg13/bfffff3fffff97ff7"]

/-- Packed bitset 52 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask52 : Nat := sunMask% [
  "g230/3dg17/dg10/3g11/dg19/bg16/effff3d9fff8fdg14/b1d3fff0ffbfffffffffdg10/1dfbff0f7ff7",
  "fffffbffbbg27/efffffffffeffeeg10/6g11/eg32/dg11/5g38/cg15/5g10/efffbg14/5ffffbg12/dg53",
  "/6f6fff3fffffafafffbfffffbfbffffffff7bfffffff7fffeg19/bg21/bfbfff2fafffffffffeffffb9fb",
  "fffffbg32/efffff9df9ffffffffeg30/df9g11/63ffff3fffff27ffffbg18/bffff7g14/7g50/bfffdfbf",
  "ffcfabfeefeg20/8cfffffcg19/bg14/dffffffefbg15/7ff7ffffffffdf7g20/3bdf3ff9fffffdg19/bg2",
  "0/abfffff1feg27/eg17/7ffffe4g10/ddfdffffffffeffeg21/effffc4g13/3bg17/bfffdg18/dg23/bg2",
  "9/beg14/7fffff7fe7g20/7dg21/77ffffffeeg20/effdg15/eff6ffdfffffeg11/dg14/7ffffefffcffff",
  "ffffbg27/eg12/a6ffffffffefafffffbfffafabffeg20/bffafeg12/bg38/affeffffffff7eg16/efffff",
  "fdg10/7dfffcg41/dg11/efffeffffffff7g11/effffeeg16/77fffff7ffffeg47/eg220/"]

/-- Packed bitset 53 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask53 : Nat := sunMask% [
  "g44/dffffddffffddg10/ddg161/3g18/dg18/5fffdg35/dffffffddfff9fdg15/5d7fff5ff7fffffffffd",
  "g10/7dffffdf7g39/dg25/7g33/dg10/dg50/dg15/5g16/bbg11/5ffffbg12/dg28/bdg10/bbg17/3fffff",
  "bg11/bg10/73fffffff7g39/bfffffff7fffbg16/bbg46/bfffbg52/7fffff7fffff7g29/7g69/dfffffdf",
  "fbg25/9dfffffdg34/9g24/7ff7ffffffffdf77g20/bfffff5fffffdg35/dffffbffffff9ff7g14/5g29/7",
  "fffff5g10/ddfdg39/dg13/7bg21/dg36/5g29/7g22/dg29/dg21/7g29/7ffdg21/dfffffff77ffffffffd",
  "g23/dffffffffbffff7g33/dff7g20/bffbg26/bg14/bg26/bg10/bg12/7g22/dg12/7ffffdg41/dfffff7",
  "g18/7g34/77fffff7g176/bfbfdffffdg10/9g13/dffffdg16/7dg28/3fffff9fff7"]

/-- Packed bitset 54 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask54 : Nat := sunMask% [
  "ffffffff7fffffdfffff7g10/ddg11/7g10/dg11/dg162/3g18/dg16/1fdfffdg35/dffffffddfff9fdg14",
  "/b1d7fff1g12/dg10/3df3ff9f7ffffff7fbfffbg26/dg25/7g44/ddg47/dg17/5g29/5g14/7ffdg29/dg2",
  "3/7f7fff3fffffbg11/bg10/7bfffffff7g47/7fffbg16/b9g46/9dfdg39/dfdg11/73ffff7fffff7g24/b",
  "ffff7g14/7g54/dfffffdg28/9dfffffdg34/dg24/7ff7ffffffffdf7g21/bff3ff9fffffdg20/bg14/dff",
  "ffbffffff9g34/dg12/7fffff5g10/ddfdg26/dg12/dg13/7bg17/bfffdg66/7g21/7g29/7dg21/77g31/d",
  "g18/7ffdfffffff7fffffffffdg14/7ffffffffdffffffffbffff7g57/bg22/bfffbffbg52/bg12/7g35/7",
  "ffffdg41/dfffff7g18/7g34/77fffff7g273/"]

/-- Packed bitset 55 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask55 : Nat := sunMask% [
  "g230/3dg10/afbffffceg10/effff1f1fffdffffffdbg11/bg16/efffffd1fff8fdg15/5d7fff4ff7fffff",
  "ffffcg10/5df7ffcf7g40/eg24/7fffff7fffffeg20/eg11/cg50/dfffffffffefffff5g10/efffffabeff",
  "fffffffe4dfffbg11/eddfffffffffbg29/b2g11/6effff3fffffafffffbfffffbefffffffff73g11/eg47",
  "/2g11/effffb9fbfffffbg38/8df9ffffffffag30/df9g11/7fffff3fffff2fffffbg23/3g69/dfbfffdfa",
  "bfddfeg20/9dfbfffcg34/dfffffeffbg15/7ff3ffffffffdf7g20/bbff3ffffffffdg19/bg20/bffbfff1",
  "ff7g14/5g10/ccfdg14/e6fffff4g10/ddfdffffffffeffeg27/4g13/3bg15/ddffffdg13/bffff9g17/5g",
  "35/beg15/dffffffeffffffffefeeffffffffefdg27/efeg17/efffeffdg15/eff6ffdfffffef33fffffff",
  "fdg11/eef7ffffafffcffffffffbffff7fffffag16/eg12/a6ffffffffefbfffffbfffafabffeg20/bffaf",
  "ag12/bg38/bffeffffffff7eg10/efffffeffffefcg10/6cfffdg41/dfffff7fdfffdfffeffffffff7g11/",
  "6g29/7ffffeg268/"]

/-- Packed bitset 56 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask56 : Nat := sunMask% [
  "ffffffff7ffff99dffff3ffffffffbf9bfffffbff3fb35fbfffffffdfffefbbffbfdfffffffef6ff7ef6g1",
  "4/27f2fb3g119/eefffd55g15/dfdfffffffff777fffffffff5cg23/eefffffffffddefff767fffddg16/b",
  "15f3ff0dg10/9dfffffff7ff15f3ff0ffff7eff6fbfffbg21/7ffffdefffffffffbg18/dg40/dcg10/57g3",
  "5/5g14/bfb1ff3g11/bffdg11/5ffffbfffffffff7ffdg10/7fff7g14/dg10/b3g11/67fffd15ffffadg10",
  "/9g10/7b5g15/d9dfffffffff7fffff77g17/37ffff7g11/effff99g23/bg17/effff9dg17/eg23/bg12/6",
  "f7ff77ffff7g29/7g16/7g19/7fffffeg22/7fffffbff7ff0g20/bfffffffd0fffffcff7g17/6ff7ff7fff",
  "ffffdffffff2g17/77f7ffffffff77fffffffffbbffffffff3ffb7f3ffbg24/ef3ff7ff7g13/bbffaffbg1",
  "6/dfff7g13/dfffffffff7f77ffffd4g10/ddg10/7fff6fffff7g13/7eff6fd5g14/bg17/bf9fdffffffff",
  "fbfffffbfffffdfffffdfffffdfffff7fffff7f6fffffffffdfffff3f7fffbg18/3fffff1dg10/9fffffbf",
  "ffff15g10/dg10/75ffffffefff777g34/6ff6ffdffbff6g11/dg14/7ffffffffeffefffffbffeg11/76f6",
  "ffffffffceg22/effffffffbffag22/bbffbffafffffeffefbbg14/bg19/bfffffbbg11/77g11/5g11/dg1",
  "0/15fbfdfffffffffeffffffffeffffffffbf777fffffffffddg23/7ff6fffff7g23/7f77ff7ff7ffff7ff",
  "f6g17/6g246/"]

/-- Packed bitset 57 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask57 : Nat := sunMask% [
  "g13/bffffffbg10/9g29/bbg36/7fefbbg119/eefffd5g16/dfdg21/5cg34/dfefff7fffffddg23/0dg11/",
  "dg16/0g10/bg25/7fffffefffffffffbg18/dg40/dcg47/dg14/bff5ff7g11/bffdg26/7ffdg10/7fff7g3",
  "8/efffffddg46/ddg52/effff9dg46/9g42/bg12/effff77ffff7g29/7g36/7fffffeg34/0g28/d0ffffff",
  "ff7g31/dg37/7fffffffffbg45/3g19/bg60/4g11/dg14/7g23/effdg14/bg21/dg88/7fffff9g11/9g23/",
  "dg59/efffffdfffffeg35/eg36/eg22/effffffffbg32/afffffeffeffbg14/bg26/bg24/7g410/"]

/-- Packed bitset 58 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask58 : Nat := sunMask% [
  "ffffffff7ffffdddg15/dg12/7dg21/dg162/7g18/dg10/7g11/dg35/dg11/dg16/b5dffff1dg10/bdg10/",
  "7df3ff1ffff7fff7fbfffbg26/dg10/bg18/dg40/ddg47/dg17/5g29/5g14/7ffdg29/dg23/7g11/bg11/b",
  "g10/7g77/9dg46/9dg56/7g55/7g60/9g28/d9fffffdg34/dg24/7ff7g35/3ffbg26/bg19/bffffffbg47/",
  "7fffff5g11/dg41/dg14/bg17/bfffdg88/7ffffffdg22/7dg21/77g50/7ffdg17/dg14/7g17/bg62/bg22",
  "/bfffbffbg10/bg35/bfffffbg12/7g12/dg11/dg10/7dfbfdg27/bg13/dg24/7ff7g31/77ff7ff7ffff7f",
  "ff7g264/"]

/-- Packed bitset 59 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask59 : Nat := sunMask% [
  "g20/bg10/dg13/dfffffffffdfffeffbg41/bg119/eefffd7g16/dfdfffffffff7g11/5cg34/ddefff7fff",
  "ffddg23/0dg10/9dg16/0g10/bg30/defffffffffbg18/dg40/dcg47/dg17/5g44/7ffdg29/dg23/eg107/",
  "effff9dg41/eg47/bg12/effff7fffff7g29/7g16/7g25/eg34/0g28/d0fffffcff7g17/7g13/dg47/bg15",
  "/3g29/3g19/bg53/7ffffff4g11/dg34/7ffffffdg14/bg19/9fdfffffffffbfffffbfffffdg11/dg23/df",
  "ffff3fffffbg18/7fffffdg11/dg23/dg10/75g47/efffffdfffffeg11/dg23/eg11/eg82/bfffbffaffff",
  "feffefbbg34/bfffffbg51/bfdg41/dg340/"]

/-- Packed bitset 60 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask60 : Nat := sunMask% [
  "ffffffff7g22/dg43/eg22/7ffeg122/eeffff7dg15/dfdg21/5dg34/dfeffff6ffffddg16/bfdffff0dg1",
  "1/dg16/0ffff7fffffbfffbg27/efffffffffbg59/dg63/bff5g14/bffdg16/bfffffffff7ffdg53/eg11/",
  "eg95/effff99g46/9dg54/ef7g55/7g25/eg22/7fffffbfffff0g28/d0fffffcff7g17/7g13/dffffff2g1",
  "7/7ff7g38/bg26/3g19/bbfffffbg16/dg17/dg18/4g10/ddg10/7g24/eff6fddg14/bg17/bfffdg88/7ff",
  "fffddg10/dg23/dg10/7g48/eff6ffdfffffeg11/dg23/effefffffbg27/eg22/eg11/ag29/afffffeffef",
  "fbg14/bg26/bg24/dg11/dg15/dg27/bg13/dg27/6g43/7fff6g17/6g246/"]

/-- Packed bitset 61 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask61 : Nat := sunMask% [
  "g224/54faf715fffffffffddf9ag25/55fffffbfbbffffffff3fbffdfd9bfffffffdfeffff1c1ag10/bfff",
  "fffff3553fff5d1ffffffff3fdg15/b5fdff77ffffbdf9ffbdd9g32/7fffffeffaffff62ff3ff3fffffeg3",
  "2/cfffffffefff8feffffffbg17/cffffffff6ff8fffffffffdg11/1ffffefffffa9g16/abg10/edffffaf",
  "ffffag17/7g24/76f2f115f3ffbdfaffdffaf096g15/8ffffff7ffff8ddfbfbfefff33ffff57df7fffffff",
  "7fef6ff16f2fffff6ffffbfffd73ff1173ffff73fffffffff973g20/4fffff8df9fff771ff33ffffdfddff",
  "ffffff5g11/45f9ffeffeffff642f1573bff5f02fddf8eg20/5fdff45g10/0f60ffffffffdffdffffffff7",
  "ff7ffffffff05fc6feffbfff5f3ff39f37ff1f23fcdfeef2g17/81fefff5g17/3faff57f33fffffff5ff66",
  "fa1ff2g15/4f2fffffffff5fffffffff0f6g15/8g13/cfbf8f4fffffefffdfff3fffffff5fefffafffffff",
  "ff6g118/13fff7fbfffff7ffff9afff5g18/dg16/d9fffffbffff553g10/dg11/b6feffafffffffff15bff",
  "f15a3ffffffff95bg21/dffffbfd9fff548ff67ffff377b3fffffff7ffd7fefe9af23fa7ffffafffff36f9",
  "dfbbffffbafcdfeef4deg15/affeffcdffff8febbfaffaff2feaff9ffbbfffffff7fe66fffffff8ffa6fff",
  "feffffeafffbfbbffbfabffffeefffeg16/bfefffffffffbefbfffeefffbeafffffbg10/efefffebfffbff",
  "efffffffff4fff955f3ff9dfaffddfaf7f4g15/dg11/ddcfff9dcfff73ffff175f3fffffff5fffff754f6f",
  "55ff6ffffffff5c5ff7f7ffff557ffefffff6d47g15/5ffffeffffffdcfffefcdfff7ffff77fdg11/dffff",
  "ffff7ffdg14/dfdffffbdfffcfdfff8bdg15/8bffff57ffffcbdfbf6f5ffff3ffff177f3g13/abffaf23ff",
  "6g108/"]

/-- Packed bitset 62 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask62 : Nat := sunMask% [
  "g224/5ffeff1g40/ddfffffbfbfffffffff3fbg14/dffffff5f1eg19/bdd3fff5dfffffffffbg18/5fffff",
  "7ffffbdfbg52/67ffbffffffffeg32/dg50/cfffffffffdg11/1g11/dg17/bg11/dg56/bfffffffffdffff",
  "fffff9dg16/ag11/9ddfbfffffffbg24/dffbg19/91f7fffff3fffffffff9g22/cffffffdf9ffffffffb3g",
  "29/df9g10/6fbffffffff7f27ffffeg21/7g19/eg32/effefffffffff5f3ffbdf37ffdfafffffeefbg17/8",
  "5g23/7fag21/dffag15/cfafffffffff5fffffffff9g31/dfbfff6fffffeg15/dfefffag128/3bg11/7fff",
  "ffbg46/bg29/beg14/77ffffddf7ffffffffdg23/dffffbfdfffff6ffff7g22/efefafbg14/3ef9fffffff",
  "fbfffffeefdg17/afffffcfffff9fffbfffffffaffag26/8fffeg10/bfffbfffffffbffffffeg20/bg11/b",
  "g13/bg23/bfffbffefffffffffdfffb5df7ff9dffffddfbg32/ddg10/3g29/dg11/5cfffff7ffff55g10/d",
  "g17/5g11/ddfffffeg36/dg217/"]

/-- Packed bitset 63 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask63 : Nat := sunMask% [
  "g230/3dg10/df9g27/5g17/bfbg16/effff7c1g21/5dffffdg12/dg16/dffff77g11/dg49/3ffbff3fffff",
  "eg32/cfffffffeg12/bg29/8g21/9g11/9g29/dg53/7efaffffffffbffbfffffbfebeg22/7g41/3ff3ffff",
  "f6g13/b1f3fffffbg32/efffff8df9fff7ffffbg29/d5f9g11/6ag10/abfdffbg23/dg50/dfff6g10/bfff",
  "dfbfffdfabfddfeffag17/9dfeg38/dfffefafffbg17/bg53/bg25/dfffffbfffffffff7g118/3bg16/dbf",
  "ffdg18/dg53/bg15/5dffffdg11/ddg22/dg11/5ffffeg23/efeg19/effdfffffffbbffffffffdeg18/eff",
  "fdffffffffbg10/ag18/eg10/b6g10/afffffbfffbfag27/bfeg21/bfbg18/effffffffbffefffffffffef",
  "ffffdg17/cg15/dg41/dfffff77cfffdfffeffffffff7g16/effffffdg17/5ffffeffffffdfffffffdg253",
  "/"]

/-- Packed bitset 64 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask64 : Nat := sunMask% [
  "g225/effff15g40/5g19/bg16/effff5c1g20/bdd3fff5dfffffffffbfdg16/5ffff77ffffbdfbg52/76g1",
  "1/eg32/dg11/dg38/cg21/7ffffeffffffdg16/bg12/dffffefffffag47/dddfffffdfffffffff9dg28/9d",
  "dfbfffffffbg24/dffbg19/b9fbfffffbg32/efffff9df9ffffffffbg30/df9g11/63ffffbfffff27g31/7",
  "g11/7g35/efffeffffffff7f3fffdf3fff5f27fcffeg20/85fefff5g19/ag14/dffffff5ff2g15/6f2ffff",
  "fffff5g45/efffffffeg21/ag128/3bg16/dbfffdg18/dg17/dfffffbg29/beg14/77ffffddf7ffffffffd",
  "g23/dg40/efefeg17/6ffdg17/dg19/efffdffffffffbg27/eg12/aeg10/afffffbfffbfafffffeg21/bfe",
  "fffffffffbfffffffefffffbg27/bffefffffffff7g11/dg11/dg82/7g11/5ffffeffffffdg17/5ffffeff",
  "ffffdffffeffdg253/"]

/-- Packed bitset 65 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask65 : Nat := sunMask% [
  "g224/5ffaf71g10/dffdag25/5dfffffbffbffffffff3fbffdff9ffffffffdffffff5f1ag19/3ddffffddb",
  "ffffffffbg17/bdffff77ffffbdfbffffdbg46/73ff3ff3fffffeg32/cg13/effffffbg26/eff8ffffffff",
  "fdg11/bg11/dg17/bg11/dg54/efaffffffffbdfefffffffddg36/efffbbffffdfdg11/efeff9ffafffffe",
  "g10/bfff1f7fffffbfffffffff9f3g20/cfffff9df9g14/dffdffffffff5g11/cdf9g11/5bffffffffdfae",
  "ffdfeeg20/dffff4g14/8ffffffffdffdg20/bffeeffffffff5f3ff3df7fffdfafffffeefbg17/9dg23/7f",
  "affdffbg14/adffag15/cfafffffffffdg41/dfbfffffffffeg15/5fefffag128/9bg16/deg46/bffffddg",
  "23/bg15/ddffffddg10/dg23/dg12/cfffefffffbg17/efefafag14/3ef9ffbfffffbefffffffdg17/bfff",
  "ffcfffff9ffffffffaffaffaff9ffbg12/6fffffff8fffefffffffffebfffbfffffbfafffffeeg20/bg18/",
  "eeffffeafffffbg12/effffbfffbffefffffffffdfffffdfffffdfffffdg35/dg10/7ffffffdfffffffff7",
  "fffff77df7g14/5cdffff7ffffddg10/dg17/5g11/ddfffffcdfff7fffffffdg50/efffffbbg16/bbfffff",
  "7g17/3g22/abffafabg111/"]

/-- Packed bitset 66 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask66 : Nat := sunMask% [
  "f889f8ff88f8f889f8fffffffff9f8f88ffcf888f8ffffffff8afaf988fcfbbbffff9bffff8cfcfa8cfcf9",
  "b9fff89afaf99ffff88ff8fcea89fffffff84ff0fffffff9f001f84f04fa6a62fffffff942f2f9511df9df",
  "11ff4000f86424fa4424f9df9dfffffff9511ff84f00f00f02ff0f1af0ff02fffffff32f22f51f17f88fea",
  "fffffff54ff6f11f0ef33f33ff0ff3f02ff7f31f37f15f13f88fcaf31f1ffffffffddddfff575ff5555g14",
  "/55f5ff5f55ffffffff7f7fff5d55ff5555fff5d5ff5557fff555fff555ff557fffffffffdff5fffffffff",
  "0f1cf20504fffffff0f404fc0f05f20464fffffff10ef6f144fdf15537ff1f04f00f24f20485f115fdf006",
  "44f1ff1ff00f04f53131ff645cg13/c3f00f42f04f53553fffffffd2ff2fda88cf53151ffb9f9fcacacfea",
  "88cf53511f4334fff333ff42f08f00024fff43cf00124fffffff0f024ffffffff0f64fffffff18ff6f10f2",
  "cfffffffff024f40424f20224ff1135f402e4f1517ff20f24f8f88fff2a3fff090ffffffff22a2ff00f0ff",
  "88fcg14/1f81fffffffff5ccffffffffe4ecffffffff00b4ff1191ff00f0ff55555ff5f99g13/37337f55f",
  "55g14/53fbf1711df1515fff511ff55535f373f7f37333f15359f1511fff5f11fcc000ff5418f04300ffff",
  "ffff4000f04f44ff5951g13/1c00cff5111ffc00ff044f4f64014f9f999f042fff555fff04f00f2c8f8ff8",
  "818f08122fffffff88000ff8f04f0a042ffffffff82ffff911df19111ff8200f0a424fb9995f5d111f4fe4",
  "4f391ffffaffag116/1018ff0100fffffff88f8cf95f17f00840fffffff98afaf1028df33333fffffff115",
  "35f31515f11ff1f00240f1113ff00f00g109/04f11ff4f18f04f50fffffff04fd0f0cff4f26f7afffffff1",
  "cffaf14f3cf17f55ff4f10f26f36facf9cf55f55f04f50f17f1ff0dff0f9f004ff205ff921fffffffff930",
  "04f92f05f9304effffffff32f6f9f00cf9711dff200ffffffffb202ff9311df9f2c4f9311ff92f14ffffff",
  "ff1898f12f00ffffffff8800fbff8dg13/1faf2f9090cf15d13ff08f0ff2c24fbca8cf11d1ff10ad0f1191",
  "ff1ff00fcccccff4cfcf66766fffffff76667fcdfccf66666fffffff546f6f7f66ef77777ff4444fc4f64f",
  "ecdcdf55555f556fff7d55ffffffff00084ff009cf00186fffffffccfccf00f8cf240c4fffffff182f6f10",
  "08ff11195ff0084f00fa4f60384f511f5f002c4fb33bff08f8ff022fcff20fcf8a9fafffffff028fff82ff",
  "4f060f0fffffff522f2fffffff131f1ff21f0f135f7f220f6f9b9f9f022f2f131fff12ff0"]

/-- Packed bitset 67 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask67 : Nat := sunMask% [
  "f889f8ff88f8f889f8fffffffff9f8f88ffcf888f8ffffffff8afaf988fcfbbbffff9bffff8cfcfa8cfcf9",
  "b9fff89afaf99ffff88ff8fcea89fffffff84ff0fffffff9f001f84f04fa6a62fffffff942f2f9511df9df",
  "11ff4000f86424fa4424f9df9dfffffff9511ff84f00f00f02ff0f1af0ff02fffffff32f22f51f17f88fea",
  "fffffff54ff6f11f0ef33f33ff0ff3f02ff7f31f37f15f13f88fcaf31f1ffffffffddddfff575ff5555g14",
  "/55f5ff5f55ffffffff7f7fff5555ff5555fff5d5ff5557ff7555fff555ff557fffffffff5ff5fffffffff",
  "0f1cf20504fffffff0f404f40f05f20464fffffff10ef6f144fdf15537ff1f04f00f24f20485f115fdf006",
  "44f1ff1ff00f04f53131ff645cg13/43f00f42f04f53553fffffff52ff2fda88cf53151ffb9f9fcacacfea",
  "88cf53511f4334fff333ff42f08f00024fff43cf00124fffffff0f024ffffffff0f64fffffff10ff6f10f2",
  "cfffffffff024f40424f20224ff1135f402e4f1517ff20f24f8f88fff2a3fff090ffffffff22a2ff00f0ff",
  "88fcg14/1f81fffffffff5ccffffffff64ecffffffff00b4ff1191ff00f0ff55555ff5f99g13/37337f55f",
  "55g14/53fbf1711df1515fff511ff55535f373f7f37333f15359f1511fff5f11f44000ff5418f04300ffff",
  "ffff4000f04f44ff5951g13/1c00cff5111ffc00ff044f4f64014f9f999f042fff555fff04f00f2c8f8ff8",
  "818f08122fffffff08000ff8f04f0a042ffffffff82ffff911df19111ff8200f0a424f39995f5d111f4fe4",
  "4f391ffffaffag116/1018ff0100fffffff88f8cf15f17f00840fffffff98afaf1028df33333fffffff115",
  "35f31515f11ff1f00240f1113ff00f00g109/04f11ff4f18f04f50fffffff04fd0f04ff4f26f7afffffff1",
  "4ffaf14f3cf17f55ff4f10f26f36facf9cf55f55f04f50f17f1ff0dff0f9f004ff205ff921fffffffff930",
  "04f92f05f9304effffffff32f6f9f00cf9711dff200ffffffffb202ff9311df9f2c4f9311ff92f14ffffff",
  "ff1898f12f00ffffffff0800fbff8dg13/1faf2f1090cf15d13ff08f0ff2c24fbca8cf11d1ff10ad0f1191",
  "ff1ff00fcccccff4cfcf66766fffffff76667fcdfccf66666fffffff546f6f7f66ef77777ff4444f44f64f",
  "ecdcdf55555f556fff7d55ffffffff00084ff009cf00186fffffffccfccf00f8cf240c4fffffff102f6f10",
  "08ff11195ff0084f00fa4f60384f511f5f002c4f333bff08f8ff022fcff20fcf8a9fafffffff028fff02ff",
  "4f060f0fffffff522f2fffffff131f1ff21f0f135f7f220f6f9b9f9f022f2f131fff12ff0"]

/-- Packed bitset 68 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask68 : Nat := sunMask% [
  "g121/9dg10/df57fff5f7fff7g12/3fffffffffddfffffff7g10/5g16/51fff9dg11/7fffffffbbfffffff",
  "7ff77f7ff7fffffeg21/bffbff7ff3ffffffff3fb7fffffffeffffff3f3g21/ddg16/5f7g16/7g10/557ff",
  "f7f7fffffffff75g10/57g24/7ffffdfffffffff4ff6g11/effffffff3fefffffeg12/bg10/4fffffffff8",
  "f76g71/efffff7g16/bg17/3bfffffag10/cfcf9b9fdfffffff7f6f6g19/3bff7g17/7ffffffff32f4ffff",
  "ffffbafffd7ffffbbg12/effffdg10/67f6ff03f6fff9feg27/7g11/5eeffffffff81f6ffd9fbff9g29/7f",
  "f77f55f7g15/7bfbfffffff5597fff7fbfffffffff7ff7fffffffffb7ffdff3fffdfb9ffffffff5f3cf9df",
  "f9ffffffff5f6cf15f6ffffff9g23/9ffff7fffffffff5fbg20/8dfe8ffffffffdcfdfd9dfffffffffefef",
  "fffdffffffff7ffffffffb6fffffffffdb5f3g14/9df5fffffffefeffff95g125/efeffbbg13/ef9dfffff",
  "dffdfffffffbfafffffeg22/9dfdfffffff9dffffdf9g233/bffffbbg18/bg16/bg28/bbg18/bfffbfbg11",
  "7/5ffcg16/67ffffeg15/7ef6ffffffff7f77ffff76ffffffffddg10/5fffffd57g15/dabcg14/dffcff1f",
  "ffff5g12/7f6ffffffff9bbdff7ff6ffffffff9baeffffffff56efffffffffdfag10/0ffffbffbfffffff4",
  "7cg10/7ff1ffffffffb2f7fffffff775f5ff7ff3ffffffff30f7ffffffffbeffff31ffffbffb"]

/-- Packed bitset 69 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask69 : Nat := sunMask% [
  "g121/dg18/dg28/ddg35/dg25/bg45/bffbg25/eg30/dg47/dg29/dg40/dg65/9g138/bg35/bg41/bg29/d",
  "g10/eg12/9g52/8dffffddg40/ddg28/ddfffffffbg50/9fffbg10/eff9g75/bg13/ddg10/eg39/bg25/ef",
  "fffffdg131/bg23/dg53/dg245/bg89/bg139/eg63/dfffffdg35/dfffffdfffffdg53/dfeg30/bfffffff",
  "eg24/bg20/bg32/bffb"]

/-- Packed bitset 70 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask70 : Nat := sunMask% [
  "g224/7g31/eg24/bff7g11/7g17/7fbg21/dg47/55g17/5g10/d7g29/dg24/eg10/efffffeg12/bg10/4ff",
  "fffffffbf7eg112/3bfffffeg50/bbff7g17/7ffffffff76g10/befffffffffbbg17/dg16/d3fffff9g29/",
  "7g11/defffffffff9ffffff9ffff9g35/d7g17/7bfffffffffdd9ffffffbg22/bg10/dg13/bff9dffbg13/",
  "97g47/5g22/bg17/d9g46/dfffbg14/9g17/9g131/bbg22/dg10/bfbg28/ddfffffffffbdg245/bg19/bg6",
  "5/bfffbg119/5g25/eg15/7g11/7g17/ddg10/5fffffd5g18/bg42/7fffffffffbbffffff6g21/6eg11/eg",
  "18/bg20/7g12/6f7g17/bffffffff32g10/bg15/"]

/-- Packed bitset 71 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask71 : Nat := sunMask% [
  "g121/dg47/dg108/bffbg16/bffffffffeffffffffbg21/dg47/dg73/eg62/effeg113/bfffffbg12/dg38",
  "/bg32/dg38/dg13/efffffffffbg43/effffffff8ffefffffbff9g35/ddg20/bfffffffddfffffffbg35/b",
  "bg11/df9fffbg13/9fffffffff9g23/9g16/bg20/bfffbg65/bg25/eg138/bg26/dg41/dg254/bg85/bfff",
  "bg119/dg89/dg20/dg70/ag11/eg11/bg15/bffbg53/bg26/bfffffbffb"]

/-- Packed bitset 72 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask72 : Nat := sunMask% [
  "g121/9dg12/dffffdg18/bfffffffffdg36/ddfffbg66/bffbg14/bfbg39/dg17/dg29/ddg28/dg30/dg54",
  "/bg20/bg151/eg21/bbg29/bffdffffffffbg10/bg18/dg16/dffffff9g52/8ffffffdffffbg35/ddg18/b",
  "fffffffffdd9ffffffbg50/9fffbg13/dg50/bg20/bg12/dffffddg17/dg32/bg14/dg17/dg131/bg16/df",
  "fffffdg10/bg30/dffdfffffff9dffffffdg238/bg19/bg69/bg119/dg19/eg22/eg28/dg11/dfffffddg3",
  "7/dg33/bbg17/ag11/eg30/bg53/bffffffffbg11/bg11/bffb"]

/-- Packed bitset 73 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask73 : Nat := sunMask% [
  "g224/bfbbg28/eeg31/abffffbffffffffbbfffffffbffbg15/dffffddg16/dg49/dfffffdfffddg10/dg1",
  "2/df9ffeffcg14/cdf8fffdffdfffffffdfefffffeg18/adffdcg11/efffbff9g38/cbf8cg13/dbg22/eff",
  "aeffbbffffbfbdfdfbffffbfbfffbf8cfffffffffcfeg26/dg10/9bg24/dedfbfaffffb9fdffdefcffffff",
  "fb9fedffffffffbaffff9g16/9bfffffdg40/edefffffffff9dg10/99g119/dff9ffdg16/bfffdg19/bffb",
  "g18/dffdbfffffb9bfbdbffffdg17/bff9f9dg58/bbfffff9g10/dfffffb9fffffbffbg116/bbffff9f8g1",
  "7/dfffdfcdfffffffbbbfffbfbag20/bddffffbffbfbdbfffffffffb9f8dg116/dfdcfdffdg14/cdffefff",
  "ffeg31/efffefedfffffffddfffffdffffdfffdg11/bfffffbg17/bffdffffdfffffffffbfffffffbg29/d",
  "dfffffdffbf9fffbf9g10/9dff9ffcg14/bffeg14/9fefffbfbeg16/ceffbfafffffdfff9fafffff9dff9g",
  "12/dcfffeffeg23/effffffffdffffffffeg14/efffffedffffffddfffffffffdddg16/89cffff9g23/ddf",
  "ffffffffeg35/9fdfffefcg10/8g10/efefeg18/bffeg15/eg28/beffffbffbffffffffbfffffffff"]

/-- Packed bitset 74 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask74 : Nat := sunMask% [
  "g224/bfbg29/eg32/ebg25/bg21/dg66/dg36/dffeffcg40/eg18/affffcg11/effffffdg57/bg25/ag16/",
  "bffffffbfffbfeg10/cfeg37/bbg30/eg11/efcfffffffbbg11/beffffdg23/dg40/edeg21/99g122/9ffd",
  "g40/bg24/dg17/dg17/bff9f9dg65/9g17/9fffffbg119/bbffffbfag21/dg10/bfffffbfbg21/bddg11/b",
  "fffffffffb9fcdg224/bfffffbg35/bg44/dffbfdfffbfdg117/dffffeffeg56/effffffdg17/dddg16/99",
  "dffff9g23/dg54/cg10/cg10/efffeg66/beg26/"]

/-- Packed bitset 75 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask75 : Nat := sunMask% [
  "g332/dfffffdg77/dg23/dffffeffeg21/dffdfffffffffefffffeg18/eg16/effffff9g80/effbg16/bff",
  "ffffbfffffdefffffffffdfeg26/dg10/9bg41/defcfffffffb9ffdffffffffbbffff9g23/dg64/99g119/",
  "dff9ffdg40/bffbg39/dg17/bff9g85/b9fffffbg119/bbg28/dfcfffffffffbffffffbbg34/bg10/9fcg1",
  "17/dffdg88/dfffdg11/bfffffbg35/bg44/dffbfffffbg12/9ffffffeg32/9fefffbfbeg34/afffffdfff",
  "9g12/dffffeffeg32/dg23/eg24/dfdg16/9bcg28/ddfffffffffeg41/efcg10/cg12/efeg37/eg56/"]

/-- Packed bitset 76 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask76 : Nat := sunMask% [
  "g338/dg16/dg71/dg17/effeg40/eg18/ag16/effffffdg42/cg40/bg16/bffffffbfffffbcfffffffffcf",
  "eg26/dg10/9bg42/efcfffffffb9g11/baffff9g16/9bfffffdg64/99g119/dfffffdg40/bg42/dg17/bff",
  "9g61/bbg22/b9fffffbffbg116/bbffffbfeg21/dfcfffffffffbffffffbg35/bg10/9f8g117/dffcg29/e",
  "g31/eg21/dffffdfffdg11/bfffffbg17/bfffffffdfffffffffbg44/dffbfdfffbf9g10/9ffffffeg17/e",
  "g14/9fffffbfbg17/cg17/afffffdfff9g12/dcfffeg35/dg48/dddg16/9fcg28/ddg53/cg10/8g33/bg65",
  "/bfffffffff"]

/-- Packed bitset 77 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask77 : Nat := sunMask% [
  "g224/bfbg29/eg32/efffffbffffffffbg11/bg15/dfffffdg72/dffffdg25/dffeffeg34/efffffeg18/e",
  "g16/effffff9g57/bg25/afffffffffbfbdfffbffffffbfffbfeg12/eg37/bbg26/dfbffffffb9fdfffefc",
  "fffffffbbg11/bfffffdg23/dg40/edg22/99g122/9ffdg40/bffbg18/dffdfffffff9bffffffffdg17/bf",
  "f9g68/9g17/bfffffbg119/bfffffbfeg21/dg10/bbbfffbfbeg20/bdfffffbffffffbfffffffffb9fcg22",
  "5/bfffffbg35/bg44/dffbfffffbg119/dffffeffeg56/effffffdffffffddfffffffffdddg17/9dg28/dg",
  "10/eg35/9fdfffefcg10/cg12/efeg37/eg28/bg27/"]

/-- Packed bitset 78 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask78 : Nat := sunMask% [
  "g224/5f1ag13/77f22g10/eefffffff55ffff55ffffffffbff5ff3ff3ffff77g10/dfffaf75f1g20/5ddg1",
  "5/dff7g20/7f7fffdddffffdg12/5fffffffff5f7fffffffffdg14/5ff3fd1ffffffff4ff0g11/efffffff",
  "f9fffff5f6fffffdbffffffff8ff2ff2f4fffffffff7f66ff7ffdg33/7f2fffbf2fff3g11/3g12/dg12/af",
  "fffdg11/76fff373fffbfag10/4fcg13/5f5f4ffffffff3ff6fffffff19fffff7g14/6f535fff6feg11/ef",
  "cf3f7fffa9g12/ebfff1d5ffffffff6ff3ffd9f5fffbfdg16/dg10/7g10/e7efffffffff1ff5ff3ff1ff8d",
  "f9fffffffffdfd9g13/77737fddf57g14/5ffff577fff9dfdfff5f1ff5773ff377g11/779ffffffffdff9f",
  "fffffff5519f15f5fffffffff5544f8fff4ff7fd1g13/5f5fffffdf9ffdf9ff474fff674g15/755fffbfff",
  "bfffffffffcf9f3bg10/cddf9fffff7ffbg17/d5fff9fdf9fffffff0b6fffffdfffffffff5fefff395ffff",
  "bffbg118/baffbfbffffffffedf8cffdfffffffccfffffffb9fffffdg16/bbdfffbfdfffffffffbffcffff",
  "ffffa9f89g118/18f1ff5dfffffff4ffd4f8fff6fffffafffffff9fffffdfffff9ffdfffff9bfaffbffag1",
  "1/3ff50f3ff1ff8fff8ffffffff7e7fffbg17/bff7fffffeffffffff3ffffffeg10/7f7fffffffff7g14/e",
  "ff7f3fffbfbefffffffffc9ff1ff9dfffffffffd40fbffadg13/1fffffd7dfffdfddfff7ff2ff3c2ffbfef",
  "ffffffff1fed0f77d1ff9ff88ffffffff5cffff7f7g10/76ffeffefff7g10/d5ffffff7g10/dfdffc7f6ff",
  "eg11/dffffffd55g16/59cf5fddffffffffcffcff8ffdfffffc4fffffff1g11/9fd9dffff96f0fffff6f7f",
  "ffffffff1f7c4fbffbffaff8fffffffff7ffffbbg17/bff7ff7ff7fffffff77g11/bffffffffbf337fff67",
  "6fffffffff7f7fffb3fffffffff"]

/-- Packed bitset 79 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask79 : Nat := sunMask% [
  "g224/5ffbg13/7ff66g35/bg14/7g10/dfffaff5f1g20/7dg19/7g27/dg28/7g26/7ff7ff5ffffffff4ff4",
  "g20/bg44/6g41/6g69/bf3g18/eg17/6g20/bg44/effffffffbg17/5f7ffffffff6ff7fffbf7g45/7g10/1",
  "ff7fffffbff9dg34/ddf57g14/7g10/9dfdfffffbg23/7bg11/bffffffff5f3ff15g16/9g71/bfffbg11/b",
  "g23/7g25/9fffbg25/7g138/bg14/effdg305/bg35/bg49/bfffbg13/dff7g14/57g34/dffffff6g19/7ff",
  "d6ff7f7fffffcfffffffff5fffff7g35/7g47/dfdg17/9efdg11/cfffff9g17/bg11/9ff9ffffff6g19/5f",
  "fc6fffffffaff8g14/bbg47/bffffffffbffffffff7g17/3fffffffff"]

/-- Packed bitset 80 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask80 : Nat := sunMask% [
  "g226/bg29/eeg23/bffffffffbg20/bffffbg21/dg16/dg36/dg12/dfffffffffdg26/dfffffdg32/dffff",
  "fdfefffffdbg11/affafcg11/effffffdg39/bg17/bg47/bfffffbg12/cfeg37/9bg28/efeg11/efefbfff",
  "ffb9g12/effff9fdg14/d9fdfffffdg16/dg21/efefffffffff9g11/9df9g117/dffffbdg16/8fffeg19/d",
  "g12/dg10/efeg16/dg20/bfbbg46/bfffbffffffffbg22/b9fffffbffbg118/beffbg25/dfffffffffbfff",
  "ffdg17/bdfffffdg22/9fcbg118/bafbg17/cfffefffffefffffffbfffffdfffff9g11/affbffag11/bfff",
  "afbffbffbfffag14/bg17/bffffffffeffffffffbg44/effffbfffbfbg10/c9ffbff9g17/ag14/9g11/dfd",
  "dg10/cfffbfefffffffff9fefffffdbff9ff8fffffffffdcg39/dg18/dg10/eg18/dddg16/dfeffffdg14/",
  "8ffdfffffdffffffffdg11/dfd9g14/eg11/dg11/bff8g14/bbg17/bg40/bg23/bbfffffffff"]

/-- Packed bitset 81 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask81 : Nat := sunMask% [
  "g224/5ffag13/7ff7ag25/ddffffffffbffffffff3fffff7g10/dfffaff5f1g20/7ddg39/7f7ffffdfffff",
  "dg12/5g36/7ff3ff1g38/dfeffffffbg11/bffff6g11/6g46/bg48/dg16/37g17/6feg37/99fffff7g36/e",
  "fef3fffffb9g12/ebfff1f5ffffffff6ff7fff9f7g22/dg10/7g12/efffffffff1ffffffff9ff9df9g117/",
  "573ff15f7fffffffff5f6ef8fff6g21/7fffffdfffffffff676fffffcg16/ddg17/cfbg23/7g21/5fffffd",
  "fbfffffffff6fffffdfffffffff5fefffbf5g126/baffbg11/dfdeffdg17/dfffffdg17/bffffffdg22/9f",
  "9g119/3af1ff7ffffffff4fffefcfff6g13/bfffffdfffff9ffffffffbbfaffbg14/bfff2f3ff3ff9fffef",
  "ffffffffeffffbg17/bg17/bffffffeg37/effffbfffbg12/ddfffffdg11/5g27/7ffffffddfff7fffff7f",
  "7g14/7fffff77d5fffffdfffffffff5cg40/5g17/dfdfff7g42/7fefdg11/cfffff8g17/9g11/dg11/3fff",
  "ffff7fffffffff1f7f7fbfffffbg12/7ffffbbg35/7g11/bg10/33fffff77fffffffff7f7fffb3ffffffff",
  "f"]

/-- Packed bitset 82 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask82 : Nat := sunMask% [
  "g224/7ffbg28/eg24/bff7ff3ffffffff7g14/aff7f3g21/dg19/7g46/5g11/7g24/7fffffdg40/eg23/4g",
  "11/6g52/7g11/7g42/7ffff373fffbfeg10/cfcg37/3bg20/7fffffffffeg11/efcfffffffbbg12/effffd",
  "g16/dbg35/7g12/efffffffff9g11/9dg121/19f9dg16/9ffffffffddg28/bfffffffff7g17/5g20/9fbbg",
  "50/bg32/9fffffbg122/effbg26/dfffffffbg31/dfffffffffbg11/b9fddg230/bg17/bg17/bg49/bfffb",
  "g12/ddg23/eg14/7g31/eg11/efffffd5fffffcfffffffff5g29/7g11/7g47/d55g16/d9cg28/ddg22/bff",
  "ffff6g21/7f4g10/cfffffffff7ffffbg66/76g16/3fffffffff"]

/-- Packed bitset 83 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask83 : Nat := sunMask% [
  "fddffdff8ffffc8ffbg32/affaffag11/bfffff8ffcff9g10/dfffaffbffffdfff8g13/bg24/7g10/bf3f7",
  "fbfffffffff7g11/7fb77g16/73fffbg12/3fbg27/efefffffffff6ff6g10/bbff2ffffe2ff7fb7fbffb7f",
  "bfffffffff3fbfffffffffddffff5fffffdg24/7g22/77g23/dffffdg25/dffeffcg22/eg11/efffffeg12",
  "/bffeffafffff8ffffffffbffe7fdffdfffffffff77g34/7g11/2ff3ffffffff7ff7ffbfffffafafffefff",
  "ffbfbfff3fffff3fbfff3feg50/baff7fbg15/7ffeff5fb62f4fff9fdff3ff6fffffffb3ffffdfdffffbff",
  "fffdg23/dg29/7g10/edefffffffff9fffffd99fff91g53/7bffffffbffffbffffffbfff5fbffb7bffffff",
  "fffbfffffdfd9fff5fdffddfdfffff9ff8cffbg22/dg14/bffbfffffffffefbffe4ff6ff4f9ff9ff9bffff",
  "fffd5ffff95fd7ffffffff9f9ff89fag23/cg15/bfbfffbff3fffffffafff5ff9f9dfdffd7fdffc7ff9fff",
  "ffbg119/bfffffabeg21/cg10/bebfffbefffffbbfbg13/bddddffbffbf9cfcbfdf9g225/dfff5ff3ffff9",
  "bg35/3ff7fbffbfffffffff7fbfffffffff7ffff9ffddf9ffdfff3f9fff3fdg117/4fffffefeg21/6g11/6",
  "6g10/7fffff6fffff4fffffdfdffff7dfffffffffd5dg17/9ffffb9g22/7dg12/7fffffffff3b7fffff6g1",
  "0/aefff9f5ffffe6g10/cfffffffff6ffffeeffbg20/7g11/effeg17/2ff7fffff2fffffbffbffbg11/7ff",
  "2"]

/-- Packed bitset 84 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask84 : Nat := sunMask% [
  "g121/bg24/7g12/3fffbg24/77g16/7bg16/7fbg29/eg24/bff7g11/7fffff7g11/3g23/dg47/77g23/dff",
  "ffdg106/bg116/bg56/baff7fbg15/7ffffffff62fffffdfdffbg11/bg11/bfffffdg23/dg29/7g22/9fff",
  "ffd9fffff3g53/7bffffffbffffbg16/7g10/bfffffdffbfff7g13/bff8fffbg37/bffbg38/dg18/9fbffd",
  "9g25/eg15/bfbfffbff3g14/9g13/efffbfffffbg119/bfffffag23/cg10/befffffefffffbbfbg14/dg10",
  "/9cffffdg234/bfffffbg74/dg10/bg123/4fffffefeg33/66g10/7g17/dffffff7g10/d5g18/bffffbg37",
  "/7fffffffff3b7fffff6g17/5ffffeg11/eg15/effbg20/7g32/2ffffffff2g11/bg11/7ff2"]

/-- Packed bitset 85 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask85 : Nat := sunMask% [
  "g13/eg93/eg116/bfbg29/eg32/ebffffbfffffbffbfffffffffbfbg128/effeg56/effeg81/bg25/affff",
  "fffffbfbfffbfffffffbfffbfeg50/bbg28/bfffffffbffffbg10/bbg11/bg94/bbg128/bg37/bffbg26/b",
  "ffbbg26/bffffbg66/bg17/bfffffbg119/bfffffbfeg32/bfbfffbg23/bffffffbg245/bfffffbg35/bff",
  "fffffbg39/bg133/eg101/bg76/bg18/eg14/efffbg62/bfffffbffbffbg15/"]

/-- Packed bitset 86 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask86 : Nat := sunMask% [
  "g224/7fbg29/efffffffff7g17/7ffffe3fffff7g17/3fbg21/dg77/dg28/effcg34/efffffeg15/effeg1",
  "4/bffeg51/7g11/3g25/eg15/3fffff7fbfff3feg50/bbg30/ag10/bg10/bbg11/bfffffdg23/dg29/7g11",
  "/defffffffff9g11/93g124/8dffbg22/dg14/bg17/e5fffff5g17/5g17/9ffff8dg41/bg16/affffff9g1",
  "7/9fffffbg119/bfffffbg23/dg10/bfbg28/ddfffffffffbdg239/bfffffbg35/bg43/dfffbfbfffbfdg1",
  "17/5fffffffeg21/7g11/7g23/5fffffdg17/d5dg17/9fffffdg23/dg30/6g22/eg11/cfffffffff7fffff",
  "fffbg53/6ff7fffff3g11/bg15/"]

/-- Packed bitset 87 in the quad geo1r07neg x certificate. -/
noncomputable def certificateQuadGeo1R07NegXMask87 : Nat := sunMask% [
  "ffffffffbfffffbffbg32/bffaffbg17/bfffffbg17/bffffffffeg116/7fbg29/efffffffff7ffeg14/7f",
  "fffe3ff7ff7ffffb7fbfffffffff3fbg15/7g245/7g11/3g23/bg11/bfbfff3fffff7fbg56/bbg36/bffff",
  "bg23/bg59/7g35/7g53/7bg28/7g23/7g16/efffbg37/bffbg14/e7ff6ff7ffffbffbbffffffff7fffff7g",
  "11/bfbffbffag23/eg17/bg21/bg13/efffbg125/bfffffbg34/bfbg34/bg12/bg232/bfffffbg35/bg47/",
  "bg125/7fffffffeg21/7g11/7g23/7g12/7g11/7g18/bg42/7g17/6g15/bf7ffffeg11/eg18/bg53/6ffff",
  "ffff3fffffbfffffbg11/7ff6"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R07NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R07NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R07NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R07NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R07NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R07NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R07NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R07NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R07NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R07NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R07NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R07NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R07NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R07NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R07NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R07NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R07NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R07NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R07NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R07NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R07NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R07NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R07NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R07NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R07NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R07NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R07NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R07NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R07NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R07NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R07NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R07NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R07NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R07NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R07NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R07NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R07NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R07NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R07NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R07NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R07NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R07NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R07NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R07NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R07NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo1R07NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo1R07NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo1R07NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo1R07NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo1R07NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo1R07NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo1R07NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo1R07NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo1R07NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo1R07NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo1R07NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo1R07NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo1R07NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo1R07NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo1R07NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo1R07NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo1R07NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo1R07NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo1R07NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo1R07NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo1R07NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo1R07NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo1R07NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo1R07NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo1R07NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo1R07NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo1R07NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo1R07NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo1R07NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo1R07NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo1R07NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo1R07NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo1R07NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo1R07NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo1R07NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo1R07NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo1R07NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo1R07NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo1R07NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo1R07NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo1R07NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo1R07NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo1R07NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49163, 136482, 17126, 46036, 21952, 118846, 22300, 49287, 18781, 54191, 13878, 109, 22081,
    33730, 46095, 31321, 358, 175, 13780, 68500, 140033, 153198, 72191, 19498, 13822, 29775,
    25559, 49456, 62849, 33845, 71968, 50836, 61157, 33256, 19543, 31279, 18749, 50908, 227,
    150027, 34358, 78115, 46539, 23589, 17545, 31910, 78147, 34524, 72126, 62418, 31681, 148479,
    46765, 24282, 52911, 13964, 34465, 54363, 71531, 161576, 81776, 148967, 6294, 150111, 19735,
    91327, 1116, 62953, 53205, 22001, 162878, 165640, 14019, 24271, 51148, 87197, 135963, 101360,
    150127, 62895, 77898, 31750, 34040, 46422, 94658, 150330, 131041, 6383, 71705, 149844, 150275,
    150211, 17756, 70749, 95258, 72328, 6521, 6363, 150140, 906, 150038, 39381, 61892, 167826,
    49738, 126926, 159449, 15143, 68805, 20123, 131211, 8267, 1719, 26324, 8289, 168514, 8311,
    150367, 32894, 67655, 178478, 27044, 15128, 17866, 54124, 51562, 70942, 59691, 18078, 128403,
    177243, 47755, 92664, 125903, 111726, 114066, 57036, 125834, 1759, 110324, 50588, 145657,
    150508, 78325, 35193, 72782, 51342, 98131, 73147, 150371, 30000, 27058, 63024, 66049, 128419,
    34962, 105485, 78006, 63347, 67237, 40706, 159488, 63903, 192402, 119831, 119842, 41131,
    181732, 150406, 92950, 155057, 8920, 97867, 68796, 108983, 39951, 7219, 56566, 162598, 103381,
    7708, 141227, 97771, 1528, 14736, 102159, 124224, 67040, 193186, 95538, 144484, 150556, 53159,
    41103, 90153, 82069, 131422, 91743, 109247, 127011, 27412, 68555, 150620, 41166, 20767, 51376,
    8549, 150771, 73342, 18190, 126050, 119898, 105701, 93088, 8636, 57385, 8061, 131777, 35552,
    41304, 30298, 101846, 72995, 77123, 120986, 150872, 102326, 95839, 41982, 27257, 150645,
    122313, 47135, 139425, 181016, 124298, 41612, 15968, 27352, 90824, 92769, 56246, 77266, 73170,
    112202, 36379, 144972, 150586, 150602, 23002, 114188, 23833, 26718, 25341, 155604, 171707,
    18197, 19151, 36206, 41294, 110683, 145966, 135102, 126156, 98784, 178507, 131564, 56910,
    150661, 8148, 102432, 60101, 19157, 90698, 98914, 150694, 20405, 166692, 180295, 47137,
    150704, 134552, 91718, 3293, 68184, 135217, 18923, 70957, 150543, 150723, 139377, 162075,
    150752, 15823, 68052, 68573, 101817, 47917, 150822, 64120, 63682, 97029, 32201, 150886, 98417,
    53653, 95885, 150956, 150970, 60779, 150977, 202976, 42353, 171246, 163187, 218296, 215469,
    217467, 48162, 159754, 96471, 200980, 159811, 82867, 151081, 191419, 66693, 174664, 55124,
    88099, 42613, 220599, 42892, 206230, 212433, 216914, 192498, 61659, 136286, 151322, 151343,
    43207, 88429, 198274, 83154, 174509, 83170, 151375, 165709, 110386, 151433, 106813, 208728,
    96003, 116611, 106925, 142472, 151459, 156295, 60954, 163603, 129695, 106980, 151594, 160038,
    151606, 126547, 178385, 36954, 48510, 212631, 28221, 119098, 217656, 163707, 142605, 151733,
    144593, 43724, 198304, 186530, 210691, 175061, 126656, 205645, 104177, 99846, 167160, 123506,
    58229, 202872, 151818, 148562, 28655, 48553, 163855, 115038, 130352, 83646, 187835, 203568,
    158879, 119107, 151878, 151891, 100092, 85709, 97254, 151919, 128983, 209553, 151964, 151977,
    86358, 207521, 172713, 152000, 75076, 208580, 197801, 44347, 130098, 90392, 152141, 37569,
    21890, 152144, 83922, 4976, 152214, 152255, 152261, 184592, 147124, 161430, 133375, 154113,
    117320, 86033, 16607, 81071, 136932, 205649, 152272, 78642, 152304, 24969, 152326, 100435,
    152345]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [48855, 205904, 125734, 171645, 52270, 12305, 171819, 152394, 182599, 38021, 110276, 152431,
    104416, 12369, 221083, 50200, 38251, 184335, 114534, 152489, 108040, 38294, 202690, 84400,
    210769, 199920, 152538, 70319, 121143, 84508, 84519, 108173, 152586, 154235, 84540, 108243,
    213707, 152627, 152643, 59290, 45421, 209620, 218211, 127379, 143406, 78710, 38455, 144066,
    89713, 147644, 160992, 152767, 152778, 70508, 210198, 174328, 166332, 89886, 32410, 152816,
    152842, 152851, 152885, 152899, 152927, 149262, 193165, 152960, 152991, 153020, 124947,
    115218, 122600, 220937, 104508, 198813, 127715, 167672, 13381, 209501, 52453, 153110, 68494,
    181003]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7, 45993, 55384, 19384, 19402, 38711, 19367, 50285, 31237, 17086, 21531, 17250, 103669, 81628,
    5604, 140018, 97288, 55410, 19423, 13679, 29729, 46172, 38775, 119, 33863, 60703, 90771,
    31062, 61052, 39310, 145739, 130776, 39563, 77860, 131064, 55724, 59567, 31526, 81169, 103323,
    19665, 52498, 86528, 34510, 207112, 46332, 39170, 135045, 60851, 471, 195416, 5984, 95479,
    130131, 19834, 150238, 684, 90647, 78311, 144085, 46393, 39686, 62033, 19721, 34650, 62935,
    47180, 67687, 81684, 125912, 80748, 40140, 126981, 210961, 42110, 46898, 14224, 38902, 119154,
    649, 49519, 92516, 7580, 8984, 62118, 191873, 47322, 32130, 131725, 144808, 153295, 164805,
    55589, 878, 39135, 15534, 150077, 195794, 6657, 97575, 97513, 122885, 55530, 77210, 34815,
    34847, 131389, 150485, 153866, 35895, 20273, 159462, 61463, 78438, 90183, 67263, 161226,
    140418, 143799, 141207, 68090, 40812, 9337, 41446, 41480, 102391, 90846, 36583, 48079, 103905,
    67475, 79589, 77501, 181656, 88354, 181026, 173639, 106862, 148633, 60641, 126480, 216583,
    213755, 160325, 136732, 165178, 222290, 176371, 28775, 156675, 152161, 21419, 214233, 173090]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 5574, 23515, 76488, 153568, 180214, 374, 46825, 19509, 19815, 46464, 34588, 26073, 154619,
    206481, 6863, 1782, 92324, 14243, 1268, 46308, 61176, 24544, 134479, 153355, 181716, 161236,
    62188, 142151, 4415, 104947]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [134820, 5574, 5550, 153568, 76488, 5658, 68514, 55775, 97499, 90118, 125627, 19509, 38862,
    56020, 34588, 26073, 91631, 374, 95230, 14243, 137015, 61176, 92067, 34824, 154327, 72886,
    166745, 68915, 121269, 157477, 60762, 142151, 109587, 106891, 106910, 86382]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26, 5574, 5550, 153568, 97499, 180214, 38862, 19815, 56020, 26073, 206481, 54805, 1268, 137015,
    46308, 34386, 61176, 157446, 141785, 1312, 34824, 159567, 121269, 101613, 134479, 161236,
    159418, 62188, 26973, 82363, 120998, 86382, 44718]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [134816, 5574, 23515, 76488, 5658, 33793, 180214, 55775, 374, 19509, 38862, 68514, 46464, 34588,
    76565, 1782, 91631, 23798, 25181, 14243, 46683, 34824, 165157, 24544, 201377, 122264, 68915,
    186454, 55039, 142151, 109587]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [134820, 19384, 50290, 54029, 49201, 140018, 17086, 5604, 61033, 153728, 79094, 13679, 46260,
    5658, 55724, 145739, 33960, 60851, 17233, 68514, 33403, 38862, 97301, 46186, 71916, 55775,
    56020, 39310, 29808, 62637, 120924, 46671, 918, 34386, 33997, 153763, 119484, 71812, 26073,
    24513, 61076, 153747, 150238, 14131, 17394, 39402, 34126, 72367, 19509, 154946, 54221, 130131,
    14217, 149267, 97571, 125627, 17972, 207112, 137015, 34774, 34087, 92067, 90118, 5835, 34738,
    150077, 39170, 61176, 34824, 131229, 46898, 166391, 62015, 7758, 72590, 109058, 153920, 98996,
    69231, 121269, 105773, 31783, 34573, 19721, 31083, 1197, 47180, 40397, 7155, 40042, 135105,
    8984, 79245, 81684, 153785, 80748, 154327, 91631, 150485, 145830, 98660, 63190, 15075, 85050,
    139317, 171996, 51672, 122696, 36438, 47074, 8482, 135725, 82552, 36115, 163029, 143799,
    141207, 55589, 56927, 48046, 87831, 22648, 39033, 50466, 22767, 111625, 162768, 105622,
    176733, 40140, 129556, 161730, 79184, 56273, 149010, 1828, 35157, 153866, 155040, 67035,
    72622, 137100, 129944, 114737, 145427, 166687, 111960, 35315, 35343, 82050, 115754, 69128,
    9024, 41075, 119822, 61463, 8437, 110800, 27405, 68923, 158743, 54415, 131739, 99040, 68032,
    36096, 153824, 61505, 26798, 163137, 32710, 51801, 105995, 47498, 30278, 77424, 47936, 157477,
    40829, 47558, 15887, 155680, 96386, 216701, 127479, 175626, 99455, 10149, 99554, 3992, 81748,
    213755, 4404, 4526, 74368, 102839, 132958, 169784, 159155, 118442, 75033, 107401, 58485,
    144625, 109790, 118507, 4917, 176420, 204646, 125359, 160713, 105058, 165611, 165094, 175265,
    109945, 81108, 12534, 216594, 196298, 156994, 200616, 138977, 25070, 200285, 38500, 206189,
    175711, 221994, 32587, 25084, 166346]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [7, 45993, 19367, 50285, 19402, 97288, 81628, 31062, 5550, 103669, 374, 46115, 33863, 31526,
    38775, 50863, 60703, 19834, 67687, 97499, 59567, 86528, 14243, 49496, 157446, 797, 23798,
    144085, 92324, 130836, 5984, 38902, 95479, 131064, 191873, 86219, 78311, 175466, 105325,
    164805, 60762, 80273, 62033, 878, 34381, 39111, 134402, 153593, 46332, 103323, 7580, 87376,
    77210, 143662, 157499, 62118, 131389, 20273, 63925, 165405, 95803, 60623, 161226, 9337, 41446,
    126480, 4540, 16373, 222290, 168123, 109763, 214233, 173090, 44966]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [60420, 5550, 50346, 32484, 65880, 5801, 25468, 23758, 23798, 97339, 22316, 68608, 13713,
    155350, 76550, 130836, 62408, 62787, 103323, 39243, 195207, 97499, 5764, 76862, 14243, 46593,
    72285, 797, 154287, 173567, 144513, 22024, 46308, 34675, 17564, 630, 78955, 95530, 47469,
    41828, 92904, 78933, 60762, 98347, 30390, 21935, 68771, 34455, 25213, 134402, 46486, 30905,
    144423, 62879, 87376, 126950, 47322, 119060, 72572, 85026, 40240, 154271, 52642, 144462, 2569,
    51741, 32131, 73707, 36017, 2702, 79475, 86831, 159637, 90683, 26922, 69401, 194379, 163661,
    52690, 207244, 4540, 16373, 128894, 168123, 115422, 86377, 200543, 24864, 154457, 38172,
    157043, 122006, 120701, 70517]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [45993, 19402, 5550, 50346, 13767, 72001, 139293, 25468, 33863, 31062, 65895, 29833, 21970,
    76550, 22316, 144085, 130836, 878, 39333, 97499, 154486, 38775, 78271, 34381, 46593, 130871,
    38824, 62408, 39243, 195207, 177213, 797, 41446, 80273, 76862, 38902, 134402, 55981, 39007,
    19628, 86219, 47469, 78933, 98347, 62033, 68771, 46486, 46328, 15534, 87104, 7580, 87376,
    126950, 143662, 26309, 46852, 195816, 15630, 7068, 32923, 113872, 202141, 154205, 63925,
    124249, 20311, 73707, 131725, 155878, 161226, 47088, 101931, 101946, 69401, 174145, 194379,
    159850, 168829, 126480, 128894, 115422, 86377, 200543, 44966, 160864, 154524, 84730]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [45993, 60420, 19402, 19367, 21531, 33863, 17250, 23798, 59567, 46238, 65895, 119, 13713, 14243,
    95479, 86528, 39243, 103323, 38775, 21935, 34714, 17564, 46593, 6673, 17649, 90045, 144513,
    41446, 97339, 22024, 95230, 92324, 14940, 97675, 144158, 797, 78955, 154544, 86219, 175466,
    105325, 63925, 3050, 155644, 60762, 73881, 155358, 62033, 34455, 25213, 55464, 34675, 7519,
    40419, 62118, 35733, 72398, 131389, 49586, 122264, 81295, 20272, 20700, 73707, 36017, 115897,
    87630, 30390, 4540, 93907, 215350, 16373, 198638, 222290, 155175, 23868, 38172, 164304, 84430,
    76188, 157248]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [134820, 45993, 55384, 5550, 54029, 19384, 49201, 19402, 140018, 17086, 5604, 50346, 103669,
    134772, 61033, 13679, 139293, 145739, 68514, 119, 31062, 38862, 19564, 78271, 144085, 52498,
    38824, 86528, 38775, 39563, 39310, 39333, 97499, 5939, 34087, 150238, 49496, 80273, 39148,
    120924, 34126, 46671, 134402, 22454, 130131, 67687, 177213, 97571, 39686, 130836, 1197, 46308,
    34386, 15534, 79129, 157446, 34508, 54805, 38902, 26073, 19628, 150069, 62964, 61176, 125912,
    78311, 78438, 90183, 121269, 17972, 878, 34381, 17984, 34774, 159267, 1615, 80738, 126981,
    26309, 191873, 195816, 32923, 113872, 98697, 111767, 202141, 41051, 115752, 154207, 61463,
    73706, 143723, 131725, 101613, 55589, 87721, 101946, 105773, 62033, 34714, 34573, 137015,
    46332, 39033, 53126, 49519, 141785, 135109, 54132, 54708, 7580, 8984, 77210, 40140, 143662,
    62118, 34847, 131389, 1828, 153866, 67035, 98660, 7078, 129944, 40000, 103982, 111960, 150561,
    20273, 92837, 8462, 110800, 63925, 124249, 20311, 35969, 145451, 140799, 135876, 165405,
    95803, 153855, 161226, 47498, 159567, 30278, 157477, 143799, 104003, 69305, 141207, 40829,
    41446, 134479, 41992, 102391, 109351, 146113, 42303, 69464, 57472, 180344, 71636, 203904,
    194379, 159850, 168583, 191015, 213866, 151278, 221467, 126480, 158634, 213755, 110965,
    160325, 197783, 43881, 165178, 182337, 109790, 205095, 176371, 160713, 75424, 44718, 29005,
    217911, 23868, 175264, 125192, 202624, 143262, 160864, 156994, 12737, 65575, 221994, 32587,
    77790, 204760, 76264]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 26, 38711, 5574, 19367, 60703, 33863, 97288, 50863, 25442, 55410, 67573, 81628, 21970,
    131064, 29833, 19721, 119154, 42110, 164805, 72001, 19815, 851, 14156, 34642, 62935, 55981,
    39007, 1312, 49800, 34815, 56273, 149010, 26216, 101756, 23017, 87122, 127245, 120998, 149716,
    215172, 28775, 156675, 152161, 21419, 173090]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 33863, 60703, 25442, 46260, 5658, 60851, 17233, 21970, 29833, 55775, 56020, 851, 39732,
    72001, 918, 97566, 125627, 148977, 19721, 34738, 38976, 24513, 753, 91631, 23017, 157547,
    78933, 101931, 76862, 820, 55981, 39007, 147784, 17564, 72367, 1312, 40042, 153785, 34824,
    131229, 46852, 17790, 46898, 49859, 87122, 137227, 73023, 119984, 47088, 155849, 127245,
    215172, 146719, 4404, 122101, 75591, 154524, 84730]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 5574, 76643, 25468, 25442, 97288, 67573, 39732, 38971, 70766, 110616, 46260, 72001, 81628,
    97566, 17564, 80235, 29833, 918, 21970, 34738, 38976, 24513, 171050, 753, 119046, 166730,
    23017, 41198, 148977, 41334, 78933, 73023, 101931, 851, 39111, 76862, 820, 46486, 55981,
    39007, 60686, 144979, 1312, 49800, 122840, 17790, 101756, 1536, 72732, 171996, 49859, 24625,
    121885, 87122, 41896, 2861, 137227, 119984, 47088, 155849, 103348, 104691, 127245, 120998,
    215172, 222627, 4404, 102820, 52181, 156675, 44750, 75591, 154524, 84730]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 50285, 19367, 60703, 33863, 76488, 97288, 5658, 50863, 55410, 149267, 81628, 46260, 24513,
    90118, 60851, 55775, 918, 56020, 19721, 19834, 46898, 19509, 17394, 34588, 131064, 39170,
    125627, 42110, 91631, 175466, 153295, 164805, 14156, 34642, 95479, 39007, 60686, 119154,
    72367, 92067, 49800, 34815, 34824, 56273, 149010, 1536, 140418, 9337, 99554, 36809, 216583,
    4404, 16373, 109763, 156675, 152161, 21419, 214233, 173090]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 134816, 45993, 5574, 50285, 19367, 19376, 21531, 19402, 17250, 97288, 81628, 76488, 23798,
    33863, 119, 55410, 46172, 38824, 145739, 55775, 5658, 55724, 374, 31526, 68514, 131064, 25781,
    65895, 153728, 86528, 103323, 6917, 60851, 19509, 39402, 33997, 188760, 135045, 77860, 46097,
    38862, 878, 17649, 95479, 90118, 125627, 90045, 59567, 918, 130131, 150230, 92067, 34650,
    207112, 24527, 797, 46898, 86219, 95230, 62033, 5984, 19721, 14243, 5874, 62896, 34588, 34386,
    25217, 119154, 67687, 87104, 40140, 34824, 62118, 191873, 91631, 166391, 62015, 175466, 51741,
    164805, 55589, 60762, 56927, 73556, 153328, 14940, 54805, 34738, 153593, 15532, 19628, 55530,
    105276, 122804, 49800, 7580, 87376, 77210, 24544, 40165, 46858, 57310, 72718, 149010, 105325,
    51624, 111960, 49586, 122264, 35895, 20273, 61463, 174653, 36438, 63925, 53473, 68923, 135725,
    51747, 140799, 69231, 9278, 80344, 186454, 9337, 166157, 55039, 110509, 142151, 210628,
    114905, 130462, 106862, 109587, 4540, 204987, 16373, 117046, 165178, 198638, 221000, 222290,
    168123, 118442, 151948, 202394, 109763, 4917, 176420, 204644, 58593, 81406, 159311, 21419,
    165342, 209713, 58831]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [38711, 17086, 23515, 126899, 103669, 55754, 17143, 140018, 110454, 31062, 19423, 39310, 19838,
    31340, 46464, 34510, 46332, 98579, 165157, 14224, 144158, 111479, 53245, 92516, 35088, 34815,
    34847, 42110, 1782, 26828, 3182, 73881, 148633, 176371, 214233]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [17086, 50290, 180, 110454, 33403, 29808, 126899, 19423, 39310, 19838, 49642, 46260, 56020,
    62408, 53023, 97571, 131229, 78260, 144158, 153747, 50535, 178177, 161730, 150485, 8462,
    121269, 157477, 92933, 73881, 30390, 106910, 74384, 163772, 169784, 159327]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [38711, 17086, 5550, 50290, 103669, 140018, 5604, 46115, 19423, 31062, 39310, 19838, 13679,
    56020, 46332, 39563, 25181, 144085, 14224, 34381, 26073, 153747, 61176, 97571, 7567, 90647,
    8984, 34815, 34847, 8454, 56781, 121269, 3182, 157477, 87695, 41446, 153317, 99455, 169491,
    138282, 106910, 214233, 173090]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [38711, 23515, 126899, 59576, 103669, 110154, 55754, 17143, 110454, 50290, 19423, 31594, 19838,
    79155, 49642, 34510, 165157, 59586, 78260, 14224, 62408, 23565, 144158, 53023, 35088, 34847,
    26597, 26393, 147923, 8462, 3108, 26828, 92933, 163465, 148633, 86382]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [49157, 19403, 136486, 140018, 17134, 144119, 134141, 69, 33706, 175, 186, 46151, 76465, 97301,
    96623, 155350, 22316, 70717, 5801, 150027, 29775, 38862, 76550, 46186, 50908, 33960, 19509,
    19498, 332, 21935, 34508, 155395, 46308, 97684, 56020, 19737, 61138, 125645, 165150, 46593,
    153773, 62408, 38882, 836, 26073, 122209, 6440, 38903, 129915, 55480, 78175, 200008, 104626,
    34455, 39402, 17564, 25929, 144725, 85769, 158689, 14156, 22141, 60873, 207634, 120826,
    144839, 101351, 25874, 155444, 46655, 39484, 92347, 111436, 630, 6521, 155417, 6255, 119570,
    17649, 22024, 61304, 61312, 21652, 72320, 150127, 72337, 30905, 149277, 85012, 147800, 81494,
    7678, 1759, 178444, 102000, 19073, 46824, 1719, 149111, 2417, 147992, 1828, 26393, 1867,
    19103, 115521, 102176, 72572, 164827, 194316, 145846, 1353, 54633, 91648, 63293, 18974, 34824,
    57310, 78355, 150367, 72718, 7393, 72487, 7432, 85650, 105846, 53329, 66136, 27031, 127315,
    121548, 139317, 20272, 155551, 140753, 69139, 165388, 66408, 155605, 41313, 41332, 92948,
    24735, 30390, 7505, 92636, 155503, 206244, 7708, 1505, 46989, 191759, 29979, 20592, 121815,
    27058, 144462, 85050, 81989, 35325, 35329, 90153, 8437, 145396, 90175, 57107, 60034, 2634,
    66364, 92876, 56826, 85122, 121903, 148724, 158429, 20361, 121269, 8096, 31124, 135094,
    118117, 3221, 155644, 114241, 97807, 50619, 101931, 85191, 155680, 134321, 73596, 77136,
    155722, 134520, 184864, 9606, 134552, 69101, 8920, 55055, 41592, 115845, 33317, 155753,
    154716, 166705, 8952, 181656, 135105, 82050, 80006, 155764, 22987, 3089, 47469, 144808, 69231,
    119683, 135733, 96302, 66465, 71406, 20376, 154396, 124752, 136504, 105995, 155820, 145940,
    67320, 155893, 150864, 144513, 155625, 50501, 64196, 15887, 95850, 155849, 27280, 15930, 8169,
    143812, 48050, 105597, 49983, 22066, 104737, 57436, 155868, 2281, 111900, 8206, 181697, 95542,
    24664, 119930, 2841, 78933, 189576, 161591, 82609, 197071, 174145, 155980, 155984, 9792, 9832,
    159754, 156019, 48201, 159850, 9956, 127337, 99268, 42628, 184968, 216908, 222709, 158241,
    203550, 82953, 201001, 172152, 151164, 42685, 136056, 211877, 158564, 116353, 156080, 197077,
    172218, 198917, 163429, 135646, 204356, 120303, 159926, 185054, 173904, 169350, 102702,
    156137, 134577, 190004, 118300, 209207, 95724, 85693, 163488, 201027, 176151, 184068, 213317,
    156255, 213311, 90271, 208728, 192619, 156265, 163582, 116611, 106910, 216719, 74049, 10694,
    156291, 60955, 156330, 3992, 4017, 48463, 160040, 166984, 112710, 156348, 156357, 163643,
    151606, 174672, 216649, 16324, 193727, 192023, 144226, 156383, 10872, 165552, 160184, 90327,
    179695, 222604, 43820, 85958, 28447, 156400, 104172, 109651, 102839, 202564, 212641, 200868,
    177181, 58229, 117133, 169796, 148562, 192711, 141373, 118442, 112844, 109704, 174557, 91080,
    179765, 151878, 156517, 129770, 151919, 94137, 155298, 156598, 163882, 207521, 177748, 37569,
    24864, 202400, 156698, 75191, 62321, 4970, 166245, 156726, 58700, 23854, 218812, 214045,
    172878, 120538, 218061, 78629, 152255, 178981, 161430, 154467, 105058, 156796, 166055, 136928,
    117367, 118545, 123816, 44759, 174286, 75507, 156806, 164266, 113121, 58874, 195485, 156826,
    156832, 156863, 37941, 89518, 104377, 29177, 113319, 174317, 38164, 70199, 50198, 45206,
    156938, 156954, 173263, 184327, 177964, 23282, 164304, 108001, 76011, 12636, 108110, 156998,
    178036, 143317, 45302]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [138971, 210808, 154243, 25070, 181189, 133976, 189502, 70508, 108403, 157248, 76253, 222284,
    171651, 152816, 200670, 118746, 134031, 195123, 13105, 201865, 29534, 152927, 84797, 157302,
    129796, 175476, 157315, 103221, 209038, 157338, 19339, 65755, 220937, 202275, 222005, 134104,
    199640, 157397, 175431, 59464, 78824, 139236, 71366, 121525]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 32675, 17086, 46036, 19384, 50290, 54029, 21952, 25138, 33403, 55775, 13878, 5747, 46260,
    157459, 13732, 5658, 29808, 153728, 61076, 50435, 34358, 52809, 39310, 33997, 24282, 72129,
    130556, 39389, 46486, 54363, 39170, 154946, 55488, 125461, 144167, 46408, 34087, 51076, 17394,
    34650, 55464, 34738, 50535, 55724, 918, 130836, 55451, 31681, 39243, 22617, 71812, 39643,
    62418, 24513, 34675, 14019, 81854, 23608, 150238, 158167, 145830, 101528, 17972, 76862,
    150077, 62965, 7312, 153866, 166391, 137265, 20558, 178516, 98841, 102494, 46296, 34573,
    25610, 25213, 1197, 5835, 97675, 23565, 62955, 122859, 61778, 92664, 81686, 201377, 129556,
    150485, 72476, 62015, 35345, 22846, 32131, 68555, 158375, 36017, 30278, 180287, 98279, 159637,
    41468, 90683, 26922, 98347, 41539, 41565, 31083, 71837, 40042, 168502, 79245, 165372, 40140,
    126950, 131229, 161730, 183807, 9024, 82069, 110800, 122696, 192402, 114865, 49603, 66332,
    73707, 114203, 119890, 2702, 131777, 35552, 92255, 157477, 40829, 31890, 150661, 98891,
    183500, 120149, 109051, 67479, 98526, 3293, 90824, 9634, 60187, 189604, 60939, 21095, 157651,
    184936, 138096, 185128, 4003, 81748, 43638, 157801, 157820, 157846, 23184, 161319, 93795,
    4470, 160300, 74355, 196531, 179709, 190097, 163750, 128894, 43983, 159155, 206094, 48553,
    74604, 44075, 37208, 75076, 196983, 163935, 115157, 165938, 4917, 79008, 107521, 153482,
    157948, 125359, 175900, 154127, 86047, 162126, 199399, 103068, 189559, 117529, 110008, 173171,
    216052, 84332]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [60420, 134820, 33730, 60851, 227, 49287, 145743, 79094, 17233, 68514, 19543, 24214, 68500,
    33256, 38990, 46671, 92067, 109, 140033, 50836, 46765, 137070, 68771, 46539, 23591, 1576,
    34465, 67675, 137015, 150330, 49759, 56615, 79184, 40589, 47498, 60756, 41982, 118198, 103438,
    87831, 98415, 122313, 23521, 906, 207112, 22648, 55981, 34774, 70749, 14976, 188915, 62077,
    168514, 110324, 141227, 51346, 41075, 150586, 162075, 127011, 69183, 150752, 36094, 126050,
    15823, 120900, 96282, 18197, 171155, 27257, 111599, 47135, 191419, 116775, 168642, 187239,
    58485, 200543, 83949, 4976, 165611]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [60420, 134820, 18698, 81627, 158140, 29853, 79094, 49287, 97322, 86539, 25728, 72001, 110616,
    50325, 59586, 101481, 13904, 5708, 14079, 119504, 118846, 109, 17512, 145743, 851, 158362,
    171091, 61000, 134237, 80282, 111511, 31048, 1576, 67675, 49759, 92591, 154558, 51695, 82236,
    127011, 20771, 171123, 55785, 68771, 34381, 6049, 17533, 34437, 153209, 38971, 34554, 55981,
    34774, 188915, 202059, 7632, 150446, 150460, 163044, 40589, 81261, 101765, 41085, 36479,
    69183, 187138, 41193, 179381, 110485, 54974, 158313, 153307, 171214, 104691, 159088, 158284,
    110964, 28516, 169933, 133407, 133416]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [134820, 81627, 29853, 33730, 79094, 31063, 29833, 68514, 134996, 72001, 110616, 50325, 59586,
    5708, 62987, 6880, 78271, 50836, 137015, 96054, 46671, 52531, 118846, 109, 71952, 851, 111511,
    38990, 5969, 150330, 171091, 118198, 17512, 80282, 31048, 38971, 34465, 46765, 49759, 92591,
    40589, 179381, 41982, 171214, 171123, 71951, 906, 68771, 67675, 55981, 34774, 32694, 188915,
    7214, 49766, 26174, 77211, 163044, 137293, 95770, 162075, 95729, 69183, 141870, 143723, 20771,
    2043, 120900, 96282, 18197, 27196, 153847, 79475, 158313, 71033, 218296, 159088, 172090,
    207192, 116775, 160272, 198609, 158121, 167348, 139612, 159337, 44852, 175295]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [60420, 134816, 18698, 158140, 227, 60851, 49287, 145743, 23798, 86539, 68514, 14243, 729,
    110616, 59586, 97322, 76834, 13904, 5708, 71703, 103323, 14079, 119504, 46765, 46671, 17512,
    134237, 851, 13928, 68500, 31048, 1576, 22648, 92067, 52530, 131187, 154558, 47322, 118198,
    55785, 80282, 153209, 38971, 49759, 62077, 73127, 26174, 168514, 110324, 51346, 166686, 49586,
    41085, 150586, 127011, 69183, 187138, 41193, 26722, 15823, 120901, 18197, 110485, 64157,
    158313, 115918, 153307, 47135, 174080, 104691, 159088, 205142, 74400, 99866, 133407, 44852,
    148273]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 134820, 46036, 60420, 54019, 158140, 21952, 31502, 18698, 25138, 81627, 18810, 46201,
    29853, 50325, 97322, 118846, 77908, 18781, 86539, 110616, 157469, 13732, 109, 137, 33899,
    5708, 55785, 87197, 59586, 153728, 144933, 90787, 33923, 17512, 25728, 39310, 158167, 26030,
    144167, 127926, 22629, 14079, 90880, 125461, 96054, 111511, 55981, 19591, 34087, 159047,
    141188, 19847, 14044, 101481, 171091, 145743, 34381, 130548, 32702, 86114, 50842, 46296,
    80282, 851, 17394, 820, 1576, 17606, 31048, 38971, 34554, 5938, 34675, 62955, 114809, 119504,
    145282, 71837, 187414, 101683, 67738, 150446, 51592, 134478, 62032, 6049, 55451, 13964, 67589,
    18930, 5881, 90533, 49759, 92591, 7198, 67721, 70840, 154558, 150460, 155512, 25289, 122927,
    120068, 135345, 127011, 36479, 158375, 25334, 57332, 119890, 120901, 64157, 41446, 155057,
    171123, 101528, 34437, 153209, 5835, 150077, 154946, 188915, 112154, 87340, 39966, 79230,
    26186, 102059, 53117, 56443, 163044, 72476, 92683, 56698, 115860, 82188, 77315, 51695, 114864,
    69183, 32131, 99040, 103999, 186735, 158197, 179381, 131777, 186674, 2819, 98279, 110485,
    92255, 54974, 158387, 105744, 172007, 87612, 31890, 26922, 92987, 145368, 159088, 146186,
    42438, 10007, 42648, 69844, 43045, 210654, 27914, 194515, 125124, 10269, 136457, 158645,
    189077, 93795, 107040, 4458, 110964, 28516, 212257, 214523, 202173, 156460, 219129, 158659,
    147268, 197726, 155209, 16627, 192827]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [13535, 24167, 17086, 46115, 55643, 13904, 55690, 158362, 78271, 68506, 19945, 34525, 103365,
    307, 84972, 68771, 55464, 46408, 6917, 5658, 33403, 76488, 134237, 130836, 34358, 878, 23608,
    51076, 39927, 168502, 201377, 145830, 94800, 71033, 92963, 98891, 209115]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [24159, 13535, 13540, 18706, 17086, 55643, 55690, 13802, 13904, 19945, 78271, 46445, 55464,
    6917, 62765, 134237, 46475, 79026, 23571, 51076, 14450, 168502, 56197, 47771, 47329, 9269,
    14903, 11253]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [24159, 13535, 24167, 25489, 17086, 55643, 55690, 13848, 71986, 52531, 78271, 19945, 46762,
    34249, 51076, 32522, 68771, 46475, 34525, 79026, 23571, 14450, 168502, 201377, 76920, 219761,
    9269, 92963]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [17106, 5581, 24167, 13904, 13802, 103365, 17312, 348, 33880, 158362, 5658, 68500, 55464, 241,
    84972, 8776, 139425, 33403, 134237, 1128, 171858, 6917, 161826, 39927, 14450, 131187, 56197,
    46872, 7742, 147959, 82194, 94800, 73802, 9360, 120138, 181800, 222195, 192636, 10965, 178927]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 134820, 17086, 54029, 21952, 13878, 61862, 81627, 55643, 46115, 118846, 31063, 5708,
    153568, 29833, 29853, 50325, 78271, 157469, 110616, 13732, 72001, 71952, 109, 307, 62783,
    5747, 153728, 23753, 34525, 6880, 52809, 14079, 39310, 26030, 59586, 33923, 17512, 878, 34087,
    39273, 125461, 130859, 39170, 130556, 144933, 101481, 158363, 50836, 34381, 55981, 46408,
    39563, 52531, 145743, 33893, 46486, 154946, 96054, 171091, 46296, 34358, 111511, 31048, 38971,
    38990, 113777, 122776, 51076, 134996, 851, 68771, 820, 24282, 17606, 150238, 162864, 92591,
    71951, 80282, 54805, 13964, 67589, 150077, 59691, 122832, 50588, 20771, 159637, 86114, 55724,
    78152, 6049, 55451, 76862, 1022, 31681, 153211, 97675, 39243, 32694, 23608, 49759, 55530,
    40042, 87340, 52593, 47731, 122859, 168502, 7632, 26186, 150446, 150460, 201377, 137293,
    178516, 78438, 95729, 114203, 179381, 161884, 54974, 158387, 97245, 40797, 40829, 41446,
    150661, 171214, 155057, 130836, 25610, 62418, 34554, 67675, 34774, 50955, 188915, 20110,
    49540, 137157, 39966, 202059, 49766, 92664, 26174, 126950, 118849, 51592, 102093, 163044,
    145830, 81261, 51695, 73270, 114864, 23017, 35998, 32131, 158745, 99040, 31100, 2043, 186735,
    63647, 140825, 36570, 2771, 131777, 186674, 2819, 124625, 157541, 105744, 158313, 71033,
    153307, 31890, 26922, 73546, 171123, 41539, 104691, 69401, 109375, 191358, 218296, 159088,
    159811, 172090, 209115, 146366, 189945, 158805, 219991, 179326, 116775, 189077, 43673, 208073,
    161983, 198609, 52181, 217731, 28516, 158121, 196983, 167348, 115157, 139612, 107521, 125359,
    176474, 175295, 75653]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [46036, 33730, 55775, 13848, 33403, 46142, 71986, 61076, 25489, 46260, 5658, 29808, 72191,
    34465, 15534, 79094, 62987, 17984, 55488, 150330, 17972, 34738, 137015, 46671, 63141, 27449,
    32522, 1197, 5835, 70769, 147784, 62955, 81854, 14976, 79245, 46852, 72476, 49841, 35345,
    192402, 162075, 22846, 187136, 119890, 27196, 92255, 79475, 173846, 47558, 98841, 98891, 9634,
    219429, 57669, 220599, 86513, 74300, 160300, 159155, 163935, 58515, 4917]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [24159, 13535, 158140, 18698, 13848, 55690, 71986, 31502, 34249, 87197, 90787, 77908, 25489,
    55785, 17984, 72256, 19945, 219761, 134478, 32522, 101528, 46475, 79026, 62955, 46762, 141188,
    90533, 7660, 34850, 76920, 72476, 9269, 110485, 92255, 63680, 79475, 173846, 98891, 86513,
    107040, 110964, 214523, 138533, 212526]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [24159, 55376, 114677, 55690, 31957, 25489, 71986, 171050, 46671, 34249, 90787, 46142, 62987,
    17984, 15534, 6646, 81187, 46475, 34465, 46762, 72256, 90533, 131211, 54736, 46852, 162075,
    32522, 76837, 97552, 96935, 31083, 34738, 147784, 23571, 59878, 7660, 8261, 1470, 1789, 76920,
    86798, 118893, 110818, 27449, 187136, 63680, 79475, 173846, 106019, 26864, 92917, 134478,
    200824, 101944, 88475, 188398, 10733, 86513, 107040, 110964]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [46036, 60420, 158140, 31502, 25138, 46201, 33403, 79094, 55690, 55785, 24167, 97322, 46142,
    119504, 158167, 17394, 55464, 25728, 46260, 13904, 19945, 46475, 1197, 90533, 187414, 127011,
    134478, 5658, 61000, 101528, 5835, 34738, 34675, 62955, 77877, 81854, 34249, 112154, 67721,
    39927, 114691, 79245, 72476, 62015, 192402, 187138, 41193, 119890, 124768, 110485, 92255,
    98891, 88020, 27914, 93795, 107040, 110964, 214523, 159155, 163935, 147268]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 134820, 46036, 60420, 158140, 17106, 21952, 18698, 25138, 24167, 33403, 18810, 76488,
    46201, 97322, 103365, 13904, 68500, 227, 17512, 59586, 13732, 145743, 86539, 59576, 110616,
    5658, 5708, 71916, 33880, 14079, 158167, 125461, 70766, 17394, 31048, 130548, 22629, 144167,
    200357, 14086, 159049, 141188, 158362, 153190, 17533, 1576, 39237, 119504, 79109, 134237,
    55785, 101528, 80282, 851, 6049, 1197, 18930, 6917, 101683, 131187, 62032, 34437, 55464, 5881,
    91327, 38971, 34554, 14371, 34675, 154946, 72129, 178457, 178516, 166686, 120068, 51695,
    82236, 46296, 67589, 97675, 19591, 49759, 112154, 39927, 101556, 70840, 67738, 87376, 105622,
    7660, 102059, 155512, 2407, 56443, 176827, 50494, 150485, 7742, 20558, 35345, 183807, 77315,
    135345, 127011, 36479, 57332, 15823, 120901, 53592, 64157, 115918, 8776, 134478, 31083, 5835,
    62955, 39890, 161826, 165349, 165372, 53117, 110324, 40589, 56635, 103851, 150539, 59955,
    129596, 109015, 82194, 192402, 20304, 69183, 187138, 41193, 57134, 26798, 2819, 94800, 161884,
    158387, 172007, 98784, 158313, 73802, 90683, 64314, 9634, 203851, 157574, 145368, 159088,
    157642, 221024, 55126, 10007, 27914, 194515, 123300, 157732, 138282, 62287, 93669, 207244,
    210724, 74400, 28516, 99866, 128894, 198636, 212257, 159155, 178927, 169933, 163935, 190197,
    122450, 168716, 153482, 133407, 147268, 197726, 58806, 159221, 16637, 84169, 192827, 103102]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [50290, 18706, 60851, 19384, 23798, 46260, 71993, 14063, 31594, 729, 61076, 153728, 71703,
    103323, 159267, 97513, 150586, 13928, 14936, 34738, 72213, 33997, 71812, 50535, 158710, 47322,
    153866, 18197, 41468, 157469, 17972, 150077, 150238, 22322, 71837, 62077, 56197, 26186, 76915,
    46873, 91360, 126010, 35552, 127413, 20945, 26922, 98891, 60939, 211108, 57992, 43562, 163750,
    58171, 206094, 148273]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [31502, 18706, 5581, 77908, 71993, 13802, 31594, 33899, 29853, 137, 17312, 34588, 19847, 108969,
    101481, 84972, 62813, 71547, 13928, 61000, 76628, 139912, 39354, 71837, 1710, 56197, 51346,
    92683, 68063, 164805, 9360, 60093, 155057, 18781, 157469, 34381, 5938, 114809, 171858, 70855,
    35730, 54766, 8311, 147959, 87612, 31890, 26922, 120138, 92987, 181800, 125124, 10269, 151935]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [31502, 50290, 54029, 19384, 29853, 17086, 46260, 33899, 39310, 101481, 55981, 157469, 153728,
    39170, 34087, 71812, 34381, 46486, 114809, 171091, 145830, 68063, 155057, 13928, 61000,
    150077, 150238, 71837, 67721, 79245, 56197, 150460, 126950, 201377, 35730, 163044, 92683,
    68555, 41468, 31890, 26922, 98415, 98891, 92987, 125124, 10269, 115157]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [50290, 18706, 60851, 202, 19384, 77908, 23798, 13802, 71993, 29845, 14063, 33899, 31594, 729,
    17312, 108969, 101481, 137, 71703, 71547, 103323, 90045, 97513, 13928, 90063, 84972, 14936,
    150238, 50535, 159267, 1710, 56197, 51346, 56781, 68063, 164805, 52832, 59866, 72213, 139912,
    26186, 54766, 76915, 153866, 111961, 3108, 91360, 127413, 87612, 20945, 26922, 60093, 16198,
    215979, 142540, 4178, 206094, 151935]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [134820, 140018, 54029, 21952, 21914, 18781, 13878, 25468, 71881, 118846, 109, 46142, 31062,
    33730, 161, 29833, 79094, 72001, 25577, 23521, 78271, 50908, 157459, 121235, 59576, 19605,
    46260, 55724, 50836, 154595, 17709, 19465, 39243, 171665, 167908, 31910, 851, 62408, 97590,
    26073, 137015, 55981, 34386, 46408, 55480, 52911, 134402, 34738, 39033, 79129, 61076, 19754,
    158363, 31681, 34087, 130556, 753, 52531, 130836, 34358, 31783, 76862, 13964, 54221, 6255,
    171050, 46486, 34465, 15534, 150330, 72328, 54550, 147784, 34774, 150238, 61176, 46671, 23608,
    162864, 53126, 62895, 155444, 67008, 34508, 6521, 87165, 31083, 54805, 35018, 113842, 40397,
    92769, 35193, 72732, 40240, 103411, 15180, 55530, 188915, 40042, 18078, 105828, 21706, 47731,
    26141, 92664, 67754, 176733, 79184, 8311, 164717, 18923, 56246, 1828, 159449, 72622, 115232,
    98131, 15143, 137195, 193186, 7870, 77280, 171996, 148052, 165405, 63527, 159567, 30298,
    51835, 127942, 64138, 41913, 77123, 79475, 78933, 137227, 40797, 159637, 40829, 119984,
    171155, 153306, 56910, 47596, 122313, 61193, 71837, 49759, 87306, 79245, 96315, 19062, 7632,
    59900, 154335, 207592, 95530, 72689, 166379, 136141, 96819, 137265, 137293, 62015, 66261,
    32071, 7078, 66284, 181697, 178478, 85050, 139317, 77307, 202141, 41051, 35329, 35370, 159488,
    109033, 150586, 3056, 41131, 79427, 126010, 36017, 149562, 119683, 99040, 122171, 72942,
    154287, 93088, 131777, 30278, 92733, 2189, 72966, 124625, 145966, 157547, 41334, 141269,
    92765, 92919, 121398, 27257, 47088, 98347, 150661, 101931, 171214, 90233, 61544, 80588,
    134804, 171943, 29958, 7580, 111712, 8984, 40140, 158710, 125950, 147992, 1745, 46852, 161730,
    8330, 96627, 24403, 32894, 145657, 14750, 155040, 15630, 1867, 150527, 72751, 26667, 159472,
    91359, 112219, 63903, 73667, 155551, 8462, 95770, 145396, 87528, 162075, 78438, 27114, 2550,
    23017, 159025, 166583, 137493, 2043, 120900, 63981, 18197, 153824, 102244, 95565, 8636, 57385,
    86775, 157526, 67320, 148977, 8776, 90683, 150886, 155849, 41539, 32548, 192187, 80761, 7708,
    82012, 145830, 7740, 87020, 59944, 56698, 150721, 20311, 73707, 96282, 20361, 51801, 161201,
    111599, 69401, 190713, 197177, 165457, 95881, 150956, 131906, 159689, 57472, 42325, 174145,
    159721, 174445, 218296, 189790, 93272, 48205, 218817, 159811, 21095, 159850, 204277, 166776,
    64685, 88099, 42628, 209115, 220599, 94973, 195965, 118276, 222731, 197312, 106325, 158564,
    219688, 158101, 156080, 172218, 199164, 186612, 120303, 159926, 43038, 191460, 155091, 55187,
    218660, 116460, 169399, 186581, 93610, 4098, 217656, 116775, 208062, 10828, 179634, 174522,
    37033, 10872, 160166, 4305, 213048, 208073, 104154, 132814, 4458, 160246, 160272, 187799,
    219188, 213972, 220829, 52181, 190097, 102839, 167160, 48539, 158477, 158121, 163855, 74576,
    202613, 144283, 171374, 37330, 75007, 214223, 160518, 144625, 197801, 115422, 86377, 140188,
    160544, 122178, 152133, 146989, 24864, 220133, 201671, 157924, 62321, 168741, 147051, 11885,
    220498, 160661, 178299, 152229, 178999, 215783, 16564, 188506, 75424, 86047, 44718, 16607,
    148869, 211447, 159337, 29005, 100435, 164254, 180112, 199399, 159245, 113121, 173084, 109945,
    107871, 133594, 75591, 84209, 198412, 38164, 75958, 160809, 160819, 173263, 222737, 60381,
    183088, 202690, 153647, 160864, 114596, 12644, 70319, 121143, 12682, 62342, 160911, 154243,
    25034]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [157043, 200484, 152627, 103121, 38420, 45438, 126774, 160956, 78710, 160966, 204083, 157123,
    117691, 174771, 160991, 200285, 16823, 147644, 89731, 222753, 217960, 31445, 160992, 161018,
    12970, 29444, 174328, 188256, 161052, 18652, 204762, 210876, 84730, 209440, 118738, 174364,
    157288, 164584, 45677, 13203, 176021, 174376, 117894, 152931, 13318, 152960, 221361, 164624]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [19402, 19384, 5550, 17126, 55384, 17086, 136486, 50346, 49287, 22300, 54191, 25442, 5604,
    52498, 61033, 29775, 19543, 38775, 110616, 46095, 33785, 145739, 19564, 19498, 49250, 126876,
    23753, 121745, 13679, 72191, 5764, 38824, 29808, 153198, 68514, 307, 97566, 150027, 23591,
    13822, 95236, 101283, 141057, 62033, 140033, 17972, 22001, 101360, 97571, 906, 38976, 87104,
    6735, 68500, 61157, 80273, 34573, 38902, 177213, 71986, 47180, 39007, 46328, 62953, 150069,
    6833, 53205, 34126, 161113, 70766, 72337, 119046, 111625, 46539, 145335, 39148, 17564, 167826,
    80209, 630, 39857, 39732, 54132, 20018, 918, 62418, 38971, 14371, 39333, 191956, 97499, 39897,
    26309, 78325, 150371, 17866, 114865, 119842, 121875, 41267, 173846, 150872, 131525, 73023,
    131564, 73509, 73824, 34381, 97638, 19735, 820, 21970, 161576, 62964, 54124, 7247, 125648,
    50403, 143662, 17790, 86798, 202475, 26440, 34962, 161142, 144484, 120956, 150398, 47072,
    49859, 73295, 143723, 27449, 114195, 150769, 150406, 52685, 41848, 33605, 157477, 63680,
    69305, 14819, 150917, 41446, 171191, 18297, 41992, 102391, 101946, 104691, 39686, 878, 1247,
    46308, 56343, 141785, 87425, 1312, 68796, 128403, 87341, 143636, 26282, 114066, 122840, 62118,
    140373, 150508, 72487, 79349, 149891, 67035, 98660, 129944, 67655, 66136, 30000, 27058,
    153941, 103982, 111767, 36379, 77336, 192402, 69139, 112047, 23002, 154702, 131725, 68032,
    68052, 61505, 27196, 101817, 161161, 153855, 161226, 101846, 101613, 104003, 98841, 153317,
    60101, 105773, 139425, 146113, 192288, 127245, 64514, 161263, 126289, 134878, 3611, 161270,
    99489, 215172, 99587, 213755, 174672, 168062, 74368, 43881, 58153, 177181, 58229, 115038,
    115150, 142910, 109790, 201643, 37573, 154456, 152255, 188593, 152304, 29053, 202624, 207572,
    45234, 152515, 154524, 155005, 161472, 157159, 38500, 161493, 32410, 198986, 113592, 108498,
    139154, 65763]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [13535, 26, 17186, 49201, 32522, 67573, 25728, 18841, 25431, 33256, 78147, 34249, 77898, 153568,
    78115, 130871, 136436, 5939, 130926, 51065, 150645, 38737, 103669, 119, 20052, 34524, 54363,
    17984, 110183, 80235, 1615, 97886, 126981, 211916, 34847, 104760, 110324, 166730, 80791,
    67857, 31870, 31767, 64090, 103551, 103348, 102422, 142317, 116865, 222297, 117320, 44750,
    44784, 143406, 144066, 200267]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [50290, 144085, 33893, 76550, 22316, 29853, 33960, 32522, 54254, 29723, 67637, 94658, 111509,
    60873, 46373, 38737, 81627, 25431, 5803, 17649, 25489, 86114, 97684, 96935, 24282, 81494,
    158745, 54363, 110185, 161552, 39804, 130926, 162229, 211918, 25310, 31870, 31767, 155644,
    64196, 20052, 49266, 1197, 62987, 39170, 68608, 51076, 80235, 111252, 130542, 49766, 108925,
    131229, 113949, 36343, 7805, 24583, 78375, 21782, 71037, 102326, 26922, 123027, 189953, 88178,
    86513, 161616, 205580, 162364, 221083, 108076, 200267]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13535, 26, 17186, 49201, 33893, 32522, 33952, 29853, 25559, 67637, 14011, 38737, 25431, 111509,
    166356, 24282, 51065, 34249, 17649, 25489, 17984, 5939, 110185, 161552, 39804, 130926, 47015,
    85072, 20052, 62987, 19628, 529, 80235, 85860, 108925, 210961, 34847, 104760, 110324, 40645,
    80791, 67857, 31870, 71019, 155644, 87702, 102422, 3595, 189953, 142317, 161699, 86513,
    116865, 110965, 133352, 29079, 200267]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [50290, 46036, 49201, 144085, 76550, 22316, 33960, 29723, 38862, 46186, 33256, 78115, 24513,
    94658, 54254, 155350, 56020, 139293, 31279, 55775, 136436, 103297, 5803, 17233, 24282, 46898,
    19628, 120924, 25260, 161552, 125627, 77898, 131229, 31767, 127011, 150645, 47135, 34524,
    54363, 46765, 68608, 51076, 110324, 195816, 22353, 24583, 78006, 92837, 139377, 124249, 64090,
    9253, 128172, 9760, 174449, 99455, 221467, 197783, 128894, 44379, 125359, 221083, 213707,
    144066, 200267]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [19403, 134141, 55376, 17086, 49157, 136486, 33706, 69, 50346, 97309, 25442, 29775, 110616,
    5803, 81627, 22316, 29723, 101204, 29853, 70717, 50325, 59586, 5747, 76550, 71952, 54254,
    33960, 153568, 78908, 46151, 32522, 86114, 145739, 153728, 46095, 186, 55643, 71951, 168422,
    101283, 25489, 21935, 307, 124985, 92316, 26030, 149277, 23753, 21652, 39310, 39804, 85761,
    62813, 60873, 6880, 39170, 110185, 96054, 97684, 820, 150077, 50955, 80499, 39273, 171091,
    71986, 17564, 125461, 161781, 39732, 33893, 20052, 96935, 34525, 62987, 17984, 24282, 87172,
    161772, 51076, 72256, 81494, 111252, 332, 56020, 878, 111511, 38903, 155395, 97675, 30905,
    72337, 158745, 173846, 68771, 32694, 62879, 125778, 39897, 111625, 92636, 145799, 19073,
    49559, 26393, 121875, 101944, 38882, 21970, 38971, 67675, 46308, 630, 92591, 97881, 194316,
    104574, 87341, 54132, 7214, 111927, 49766, 102030, 131211, 1415, 108925, 211918, 56620, 1764,
    91631, 72718, 161812, 7393, 7432, 46989, 68805, 141549, 153941, 49841, 51672, 150394, 32131,
    68555, 27449, 92876, 56826, 41198, 155812, 105744, 150872, 155644, 41446, 73546, 73824, 61304,
    96838, 62418, 38990, 14371, 7505, 20110, 54633, 168502, 7660, 150446, 97951, 118849, 141757,
    1470, 2417, 78355, 135799, 19103, 85650, 191759, 63072, 35325, 82050, 60719, 141243, 69139,
    95729, 141870, 114203, 47469, 20771, 155776, 31096, 121903, 63985, 27196, 2771, 186674,
    161884, 104821, 31124, 63680, 26864, 3221, 71033, 85667, 200824, 64196, 97807, 98415, 158058,
    93145, 47631, 155680, 104691, 87847, 109375, 222775, 62642, 190551, 57669, 172090, 195942,
    9994, 207175, 146366, 203550, 42685, 197842, 88178, 204204, 93375, 197770, 222788, 171258,
    99488, 27898, 221753, 99587, 102739, 182004, 50660, 123389, 4017, 179326, 37003, 43673, 86513,
    161280, 83433, 4430, 160300, 213015, 85958, 28447, 161983, 198609, 156434, 117090, 58229,
    161999, 121906, 160502, 196983, 167348, 92011, 37573, 147023, 152255, 134980, 195404, 165101,
    182495, 182534, 29079, 22278, 155005, 143317, 70535, 161056, 152816, 209038, 19339]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [17126, 5550, 18787, 54191, 46186, 33785, 29808, 68514, 150027, 22001, 114677, 906, 17640,
    49287, 155350, 80273, 23591, 38824, 52809, 68500, 5764, 49266, 39007, 34309, 5604, 97566,
    34573, 145335, 166356, 34126, 167826, 78325, 79349, 46958, 17866, 153855, 131525, 17972,
    76837, 1197, 67637, 63002, 191956, 161113, 141785, 7247, 59878, 17790, 150468, 36343, 67035,
    30014, 103982, 111960, 110800, 2579, 3089, 155878, 47936, 157477, 14819, 9360, 73509, 171191,
    98841, 153317, 85191, 165828, 192288, 132082, 169340, 222195, 168642, 58153, 58459, 157888,
    58515, 142925, 125359, 111106, 222802, 29435, 216812, 111384, 157302]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [24159, 55404, 114677, 33785, 38800, 76465, 33923, 55690, 5708, 49410, 46186, 134996, 34249,
    62783, 71933, 1066, 52809, 166356, 140076, 106019, 155350, 17512, 77877, 46762, 17606, 87255,
    102079, 103982, 97245, 46296, 78152, 153211, 49474, 85012, 59878, 141742, 129578, 150367,
    1505, 79349, 36343, 86798, 121815, 40001, 92683, 73270, 27482, 186735, 71750, 2819, 54974,
    158313, 20970, 87818, 102396, 85191, 107042, 175060, 28516, 202564, 58155, 112772, 181543,
    100427, 133783, 111106, 200120, 111384, 157338]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [24159, 55404, 5550, 49250, 114677, 33785, 18758, 5708, 49410, 126876, 34249, 5604, 68500,
    71933, 1066, 54039, 52809, 348, 76837, 87255, 119046, 103982, 2579, 162185, 97245, 131525,
    14903, 61157, 78152, 97552, 55451, 49474, 166356, 59878, 141742, 17790, 36343, 30014, 40001,
    72830, 78375, 90188, 27482, 186735, 71750, 153855, 2819, 20970, 18271, 87818, 64277, 102396,
    153317, 132880, 162202, 175060, 99802, 28516, 202564, 58459, 181543, 200120, 216812, 111388]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [17134, 5550, 96623, 38862, 76465, 46186, 68514, 150027, 33785, 5708, 29808, 134996, 207634,
    155350, 38824, 19509, 62783, 5835, 52809, 68500, 46296, 70769, 154946, 39402, 119570, 97245,
    5604, 17512, 31048, 34554, 63002, 155462, 153847, 85191, 22024, 17972, 76837, 55451, 34573,
    19737, 1197, 67637, 52593, 63141, 102176, 67035, 40001, 92683, 110800, 22987, 22846, 3089,
    187136, 101819, 186735, 163029, 105995, 47936, 9360, 98841, 102396, 165828, 159088, 158241,
    198917, 169340, 163429, 99473, 138096, 168642, 202564, 58155, 206094, 58515, 125359, 200120,
    157302, 157338]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13535, 17186, 5550, 55384, 50346, 126876, 25442, 18787, 54254, 29723, 52498, 23753, 33960,
    5604, 17226, 22316, 49250, 32522, 22551, 121745, 81627, 46095, 49287, 54191, 38737, 33880,
    114677, 86114, 110616, 25431, 33785, 29853, 136486, 5764, 153568, 348, 141059, 95236, 168422,
    101283, 145739, 55643, 307, 165150, 60873, 39804, 68500, 39273, 24282, 161552, 17649, 71951,
    67637, 161541, 161113, 38824, 80273, 150077, 166356, 17640, 81494, 33893, 111509, 54039,
    110185, 393, 96767, 130926, 80235, 61157, 96935, 14371, 39857, 39732, 171091, 72337, 25489,
    97684, 97566, 34573, 23591, 155395, 51076, 162229, 125778, 71986, 878, 145335, 38902, 17984,
    39148, 191956, 97499, 54100, 62446, 154271, 72830, 77956, 162185, 173846, 14819, 20052, 68771,
    820, 34525, 62987, 6481, 55544, 7247, 59878, 85860, 102030, 143636, 1415, 7623, 108925, 1764,
    17790, 104760, 150468, 7393, 114127, 78325, 51342, 46989, 68805, 111767, 150398, 153855, 2841,
    23102, 119973, 131525, 14903, 146027, 49266, 14274, 34412, 62418, 38971, 141785, 87425, 1312,
    1618, 92591, 47198, 95679, 39897, 68796, 130542, 96873, 168502, 92378, 141742, 143662, 118849,
    141757, 1470, 113949, 36343, 25310, 23653, 31870, 129944, 30000, 179369, 67040, 7851, 103982,
    95542, 82380, 78375, 73240, 52685, 162281, 66240, 101819, 161161, 35556, 17914, 78021, 197137,
    124775, 101846, 104821, 41928, 63680, 96369, 172000, 92747, 71037, 155644, 18271, 14877,
    101877, 15887, 171191, 26922, 64277, 73824, 101944, 158058, 153317, 123027, 165828, 192288,
    42685, 197842, 161962, 221949, 197770, 222788, 86513, 83433, 4430, 213015, 132894, 88785,
    162202, 99802, 4609, 58153, 151792, 205580, 161999, 162341, 121906, 58459, 162364, 109790,
    188189, 81583, 215742, 29079, 22278, 108076, 52335, 162428, 143452, 200267, 157159, 78254,
    171451, 222802, 29435, 70535, 216812, 111388, 117807, 207035]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [19384, 19403, 50864, 5708, 17086, 29775, 1212, 29808, 14011, 22300, 13688, 13822, 6791, 61033,
    17955, 19543, 153190, 150019, 46328, 529, 119483, 86595, 129578, 38775, 25559, 906, 34663,
    34249, 101364, 97571, 125767, 6735, 7434, 40645, 144484, 120956, 150864, 150917, 13679, 17972,
    39111, 25906, 5939, 85023, 128403, 114066, 148013, 67655, 17866, 71750, 101613, 157477, 71019,
    104003, 47965, 102391, 102422, 146113, 172019, 116865, 102804, 147524, 32410, 173783, 205488]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [24159, 134141, 101204, 19403, 29775, 17086, 33706, 50325, 70717, 5747, 18760, 5708, 46499,
    14011, 49410, 161781, 6793, 78908, 59586, 71952, 1066, 46151, 32694, 85761, 111252, 26393,
    78152, 76837, 34663, 40001, 81986, 71750, 2819, 175060, 198609, 116975, 156434, 181543,
    152255, 161056, 173783, 209038]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [19403, 134141, 17302, 5708, 17086, 50864, 50325, 70717, 18760, 59586, 13688, 14011, 22300,
    153190, 6793, 111491, 17955, 19543, 1212, 61033, 150081, 1066, 14242, 119483, 34249, 86595,
    97571, 129578, 13679, 46151, 7805, 150917, 39111, 76837, 19735, 30804, 25906, 46328, 87172,
    6500, 85761, 125767, 111252, 194308, 125819, 32923, 40001, 55582, 71750, 71019, 47965, 146113,
    172019, 126289, 142351, 116865, 198609, 156434, 181543, 202625, 173783, 134711, 205488]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [19384, 19403, 134141, 101204, 29775, 17086, 70717, 50325, 29808, 68514, 61033, 97571, 13822,
    22300, 46151, 71952, 150019, 129578, 73023, 38775, 19564, 906, 34663, 125767, 111252, 26393,
    7434, 7805, 144484, 9011, 150872, 13679, 189693, 87172, 34309, 194308, 67655, 157477, 71019,
    131564, 102326, 172019, 126289, 27808, 88178, 156434, 58229, 115038, 152255, 32410, 161056,
    173783, 198986]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [5550, 19384, 46036, 17126, 50290, 17086, 49157, 50346, 29775, 5604, 38862, 76550, 46186, 46095,
    19498, 145739, 55668, 22316, 33960, 19543, 5658, 5764, 155350, 150027, 68500, 134173, 68514,
    918, 21970, 38990, 39310, 161552, 144725, 29808, 21935, 97684, 56020, 23591, 24282, 80554,
    140033, 153198, 17972, 72126, 6170, 62418, 54363, 5969, 111252, 906, 22001, 148479, 101351,
    68608, 25260, 50535, 62953, 46765, 46593, 71812, 63002, 51076, 154271, 1197, 39170, 21652,
    17564, 30905, 14217, 97499, 17649, 125627, 49738, 8267, 98996, 150406, 155644, 19737, 46308,
    141785, 7505, 2363, 131229, 96688, 46898, 51342, 46989, 129944, 67655, 29979, 17866, 192402,
    27405, 128172, 118198, 87831, 68771, 34573, 150077, 111625, 126926, 91631, 67035, 47346,
    72774, 137100, 15075, 153920, 144484, 82050, 8437, 110800, 36438, 63924, 114865, 68555,
    158375, 92876, 114203, 47469, 56826, 47498, 47936, 157477, 131564, 64196, 26922, 19157, 49693,
    134948, 63245, 63177, 143636, 126950, 168514, 94760, 141227, 51322, 98660, 7805, 66136, 27058,
    153941, 35908, 82069, 22987, 3089, 143723, 68032, 101819, 35552, 155878, 153847, 124775,
    101846, 86831, 150872, 102326, 101877, 98841, 60101, 155680, 96100, 171246, 156018, 168581,
    64600, 126289, 175810, 195942, 99430, 138092, 168829, 190004, 213755, 179326, 174672, 216649,
    138370, 157820, 157846, 151733, 222824, 168642, 90327, 160300, 187241, 43881, 132958, 128894,
    148200, 206094, 112844, 115038, 109790, 157907, 125359, 152255, 162630, 152304, 152326, 75541,
    221083, 108076, 29238, 157141, 175703, 117807, 215106, 191703, 208394, 157302, 202275]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [19402, 49201, 55376, 38775, 227, 136482, 25442, 110616, 61033, 72191, 49287, 22300, 33256,
    55775, 13679, 38824, 19961, 39007, 24513, 34675, 94658, 54191, 19509, 71986, 80273, 39341,
    101360, 149267, 60851, 61157, 17233, 195207, 153763, 17756, 191956, 87104, 90118, 97571,
    54254, 5835, 177213, 154486, 62879, 78006, 158745, 13822, 71916, 31279, 46539, 34381, 47180,
    154946, 161576, 34126, 167826, 77898, 17790, 34921, 127011, 131725, 53518, 92255, 41446,
    73509, 150645, 47135, 878, 14371, 630, 92067, 39732, 56343, 1669, 143662, 26309, 110324,
    78325, 86798, 27044, 103982, 67237, 111960, 47072, 49859, 150752, 150771, 53520, 150822,
    64120, 126156, 150917, 171191, 101946, 9760, 180344, 64514, 206230, 74368, 37573, 154456,
    4976, 161430, 213707, 200267, 38500, 120701, 32410, 152851]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [19403, 55376, 134141, 29853, 69, 78908, 46151, 136486, 81627, 110616, 54254, 130727, 50325,
    33706, 96623, 71952, 70717, 55775, 60873, 29723, 76465, 5801, 33893, 168422, 101283, 85769,
    71951, 71986, 186, 23753, 19509, 72191, 153763, 149277, 171091, 5747, 24513, 22141, 6880,
    207634, 52809, 630, 111511, 38903, 62987, 20052, 55451, 34650, 5835, 67675, 34675, 50955,
    39402, 80499, 125461, 32694, 92067, 72337, 92591, 63293, 69139, 141870, 32131, 121875, 41198,
    332, 22024, 878, 61312, 34455, 38882, 55488, 39732, 81494, 62879, 39897, 49766, 77211, 46824,
    108925, 2417, 211918, 26393, 19103, 27031, 144462, 95729, 22846, 20771, 69231, 126050, 119890,
    27196, 155812, 145940, 92255, 173846, 144513, 71033, 93145, 104691, 9634, 219429, 9956,
    138096, 81748, 104172, 156444, 37573, 4917, 147023, 161430]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [19403, 55384, 29853, 33785, 61033, 25442, 23753, 46151, 22300, 136486, 110616, 54254, 54191,
    81627, 29723, 32522, 49287, 70717, 80273, 60873, 5803, 71951, 72191, 33893, 67637, 19961,
    101283, 25489, 39341, 85761, 101360, 71986, 71952, 5747, 630, 72256, 149277, 97571, 13679,
    38824, 13822, 332, 97566, 62987, 39007, 191956, 167826, 98415, 820, 145335, 67675, 47180,
    6884, 161576, 31351, 39732, 81494, 62879, 17790, 78325, 111767, 141870, 158745, 121875, 41446,
    73509, 73824, 20052, 878, 111509, 38882, 38971, 14371, 92067, 1312, 39897, 1669, 49766,
    145867, 108925, 211918, 26393, 79349, 149891, 19103, 86798, 103982, 111960, 69139, 95729,
    32131, 173846, 14819, 71033, 171191, 101946, 104691, 192288, 64514, 207175, 222139, 99587,
    86513, 74368, 161616, 183625, 162364, 44379, 37573, 161430, 156863, 161472, 200267, 38500,
    32410, 152851]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [17413, 22300, 19509, 130727, 227, 72191, 61033, 136486, 13767, 49287, 5801, 33256, 24513, 186,
    13713, 55775, 13679, 65880, 85769, 54191, 70717, 60851, 19961, 122209, 101360, 34650, 67675,
    34675, 39402, 149277, 332, 46539, 17394, 153763, 90118, 13822, 17233, 31279, 34455, 25213,
    47180, 154946, 161576, 630, 77898, 6993, 20123, 30390, 97339, 71916, 38882, 5835, 34126,
    31351, 62879, 39530, 50588, 72476, 34921, 127011, 69231, 92255, 98415, 47135, 22024, 988,
    55488, 92067, 63293, 105622, 2417, 26324, 110324, 149010, 26393, 78325, 27031, 52642, 144462,
    67237, 51346, 111960, 41075, 150752, 126050, 15823, 64120, 126156, 178507, 144513, 41982,
    50619, 105773, 9634, 192288, 191419, 210255, 81748, 10737, 193727, 74368, 58485, 37569, 4917,
    83949, 4976, 161430, 156796, 5302, 90437, 45421, 38500, 120701, 161493, 152851, 201865]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [134816, 19384, 60420, 25138, 50290, 23798, 21918, 49287, 161, 76465, 38800, 60851, 50898, 227,
    19509, 145743, 68500, 19423, 5658, 153728, 71916, 33256, 59586, 25577, 153190, 150038, 76834,
    91327, 62953, 155039, 76763, 46742, 80176, 918, 17394, 34455, 31083, 55464, 71703, 19641,
    52530, 17649, 166418, 34650, 103323, 39402, 144948, 61076, 14333, 166017, 87197, 729, 130871,
    149277, 65983, 1116, 24513, 72129, 53205, 33975, 33997, 162885, 153773, 150293, 154946, 556,
    25781, 131089, 97627, 97513, 6993, 19053, 31750, 22024, 55888, 80209, 77898, 72089, 14243,
    121725, 158167, 144423, 92067, 150127, 159267, 34738, 62408, 34386, 31830, 50535, 22767,
    95678, 68796, 143668, 165351, 162954, 9485, 154544, 97947, 1719, 134352, 87411, 131229, 80258,
    161730, 72624, 62447, 137100, 7805, 56332, 20229, 7155, 47201, 108983, 119723, 122804, 62077,
    135249, 87376, 79245, 98559, 59902, 2407, 7312, 72718, 18923, 155040, 85650, 51314, 98660,
    30914, 17831, 85026, 72782, 98131, 121815, 150371, 121548, 114737, 109058, 105485, 145427,
    7889, 40322, 35345, 183807, 59955, 47427, 51737, 22798, 3108, 150752, 176861, 36077, 26798,
    119962, 163029, 155820, 67320, 157477, 77123, 41393, 68090, 3237, 115918, 179518, 102458,
    73881, 47135, 57227, 30390, 96881, 81684, 51287, 8267, 56615, 110324, 76915, 135817, 149010,
    76985, 61448, 32502, 51346, 8347, 73212, 35908, 150539, 9024, 20272, 174653, 139377, 127011,
    145037, 47074, 35393, 159601, 42117, 2569, 66332, 126010, 125416, 2702, 18197, 61509, 53527,
    42145, 51220, 163013, 66465, 163141, 109116, 92904, 8646, 82332, 9278, 31124, 78933, 41413,
    163164, 15365, 60756, 51937, 15887, 8821, 56927, 101931, 73825, 87831, 73556, 155680, 163119,
    166391, 27079, 141853, 163002, 53159, 150586, 168849, 114865, 41131, 163123, 27128, 68923,
    150771, 57134, 8581, 73751, 158429, 159567, 94814, 47936, 115897, 98784, 155644, 30066,
    102405, 173892, 78402, 8776, 197175, 159292, 183140, 109434, 131906, 150977, 189604, 207908,
    127985, 204098, 184749, 69545, 169213, 155984, 215469, 163248, 132038, 116164, 184947, 66693,
    9948, 135970, 55126, 198884, 130612, 128216, 16026, 137944, 116315, 189931, 163331, 88178,
    163366, 163379, 163392, 142317, 221957, 222789, 151245, 110935, 42892, 222079, 205142, 199244,
    70081, 163488, 73994, 165709, 62229, 156230, 50025, 157738, 163562, 57992, 138282, 111336,
    106925, 157768, 62287, 3972, 148788, 28113, 61707, 215979, 163641, 176887, 148813, 28232,
    138370, 163661, 10737, 52690, 4230, 163679, 207244, 142621, 161319, 213057, 4340, 132779,
    178841, 199825, 184552, 188225, 220876, 194617, 156394, 74355, 219612, 187810, 11096, 128874,
    163750, 102877, 163772, 163797, 159155, 151816, 148572, 206094, 163855, 146949, 86345, 75013,
    58485, 197801, 163935, 163946, 142935, 37569, 24864, 21890, 176420, 154092, 154457, 95165,
    107630, 121932, 11937, 37759, 164015, 37796, 164080, 185609, 78629, 184232, 84117, 164128,
    218888, 215783, 117320, 156796, 164160, 160734, 136932, 209713, 152272, 96524, 100461, 220278,
    164229, 90437, 164240, 133540, 58835, 164266, 148273, 156846, 147397, 96127, 12442, 38172,
    45187, 164282, 195461, 12545, 216594, 222443, 147460, 75993, 59115, 67527, 209381, 113474,
    38341, 164330, 152538, 84481, 122137, 164367, 200616, 25070, 213707, 66851, 81421, 12833,
    128052, 124065, 164468, 76068, 38455, 175703, 120701, 70422, 220706, 164502, 76188, 129435,
    16872, 70508]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [70517, 174328, 173368, 108413, 157245, 157248, 134001, 13103, 195123, 164582, 66971, 167645,
    207035, 164595, 23432, 129485, 164613, 70597, 13329, 16955, 168296]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [136482, 21531, 49157, 17143, 19367, 5574, 46036, 17134, 17266, 119, 110154, 46238, 23758, 109,
    22300, 59576, 33880, 13878, 46095, 97339, 68514, 46097, 31321, 38824, 140033, 31594, 55724,
    50836, 137, 19498, 38862, 33730, 86528, 17250, 78260, 38775, 59567, 55775, 49642, 111419,
    46172, 55754, 6275, 95230, 79155, 122159, 14291, 24282, 31279, 34524, 125303, 53023, 31977,
    80512, 80664, 92324, 14940, 46539, 207112, 34465, 72207, 144158, 150211, 155358, 150019,
    25213, 23589, 62896, 72213, 150077, 19838, 55933, 1145, 24544, 68533, 78115, 34358, 5874,
    62935, 6673, 171858, 51148, 62118, 40165, 168514, 72398, 26597, 150464, 62015, 52628, 73147,
    81277, 40704, 126050, 36206, 95839, 19721, 52832, 70749, 113799, 87260, 49738, 61248, 56566,
    125903, 126926, 80312, 7704, 141227, 101577, 14736, 164844, 90951, 175466, 105327, 26638,
    72603, 67040, 73170, 177221, 67237, 49586, 61463, 137601, 119842, 8482, 181732, 68949, 165402,
    150406, 122172, 68032, 164870, 121896, 30256, 110683, 125051, 26828, 47917, 40797, 26931,
    110509, 96554, 14996, 40419, 128401, 105276, 14607, 67845, 125834, 92817, 26393, 119060,
    67655, 111960, 91743, 27405, 135725, 26718, 143765, 110818, 25341, 171707, 26722, 36094,
    15823, 61527, 159536, 15323, 40762, 9324, 72995, 127834, 92736, 69305, 178507, 47558, 41982,
    41468, 216701, 88011, 174664, 88099, 171629, 130023, 151398, 79064, 168642, 10965, 74323,
    43756, 194629, 215350, 74384, 117046, 190145, 198638, 221000, 202394, 109763, 210080, 90392,
    155175, 183033, 4917, 204644, 201671, 154106, 33111, 190871, 84025, 85365, 159327, 148833,
    152255, 199381, 147124, 81406, 190668, 166041, 21419, 165342, 207074, 205902, 18584, 180834,
    84430, 180879, 199924, 124006, 66884, 143406, 196623, 210182, 186606, 143549, 25084, 209440,
    149262, 200696]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [7, 45993, 19402, 50285, 110454, 81628, 97288, 29775, 159, 141523, 126899, 54191, 25559, 144135,
    90063, 31526, 131064, 130959, 22805, 33863, 134996, 55994, 50588, 122313, 18781, 13780, 31681,
    34510, 188760, 119154, 53368, 87104, 35088, 77210, 165157, 150367, 86219, 150508, 82069,
    63925, 93113, 126184, 164805, 150864, 153328, 83489, 165178, 152261, 184826, 219534]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [18706, 140018, 25398, 144167, 241, 65880, 33812, 134237, 49210, 141523, 34675, 32484, 21935,
    55806, 153209, 90063, 39243, 17564, 144135, 134996, 71993, 53368, 54125, 90969, 101528, 17972,
    61138, 30905, 79205, 78955, 94760, 150485, 63190, 68883, 150864, 90978, 33403, 46260, 56020,
    34510, 5835, 130959, 24271, 178457, 2417, 114103, 135122, 153866, 51342, 40240, 115641, 29979,
    144462, 36019, 20341, 180287, 77424, 8096, 93113, 162582, 61602, 188982, 134577, 192351,
    93907, 196531, 160480, 166245, 121117, 161430, 148616, 189237, 166055, 219534, 192827, 147386,
    183673, 188243, 133976]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 45993, 50285, 144167, 19543, 29808, 17366, 31526, 29775, 25559, 148479, 135963, 54191,
    33845, 131064, 72126, 33403, 13780, 33863, 56020, 66030, 34675, 61138, 393, 135045, 78955,
    20123, 121269, 122313, 46260, 21935, 31681, 17564, 188760, 150230, 54124, 162598, 178457,
    35088, 77210, 57310, 50588, 150485, 150508, 82069, 162075, 68555, 93113, 164805, 150872,
    116659, 210433, 152261, 161430, 58831]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 50285, 13748, 97288, 241, 144167, 110454, 159, 29776, 17366, 134227, 34675, 141523, 33812,
    90063, 31526, 50817, 17564, 144135, 22805, 54191, 131064, 130959, 85831, 33863, 134996, 71993,
    66030, 61138, 30905, 90969, 46260, 70912, 997, 34510, 55994, 23618, 135045, 54125, 96270,
    178457, 77210, 114103, 150485, 68883, 21669, 124759, 78988, 93113, 164805, 192351, 160480,
    152261, 148616, 219534, 192827]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 18706, 136486, 46036, 17134, 140018, 17106, 18698, 110154, 38775, 18810, 32484, 110616, 69,
    70717, 31594, 97322, 33403, 46172, 144167, 96623, 71993, 134772, 5801, 13928, 121235, 90063,
    65880, 13904, 22316, 59576, 33880, 135037, 150027, 134237, 19498, 92324, 21935, 39243, 14086,
    6688, 158362, 137, 97684, 17972, 34675, 6220, 90045, 851, 17533, 1197, 14079, 25929, 630,
    178425, 62032, 1576, 72213, 207634, 125645, 79109, 81897, 6049, 52832, 61138, 17564, 25874,
    158156, 147800, 30905, 79205, 72398, 155358, 101528, 61304, 70912, 87260, 178457, 56443,
    68949, 14936, 54363, 70749, 22322, 14607, 206244, 203495, 2417, 120935, 153866, 105327, 54889,
    81295, 35329, 120068, 56781, 92876, 171707, 187138, 149916, 71772, 131580, 104691, 5835,
    112154, 91683, 49540, 63275, 39966, 128260, 67738, 80255, 73127, 165372, 105601, 54766, 80312,
    96627, 50494, 56635, 150485, 101577, 26393, 166686, 82050, 82194, 20304, 91360, 36019, 57332,
    120901, 119930, 2819, 77424, 124625, 93113, 150864, 98307, 20945, 41458, 64161, 47578, 103438,
    60093, 98891, 203851, 93175, 184735, 196929, 60796, 188982, 42548, 99509, 70054, 102702,
    165516, 165521, 191522, 208728, 74049, 10694, 179609, 146638, 165768, 151606, 4203, 93907,
    215350, 28516, 109651, 99866, 128894, 58171, 177181, 130176, 112970, 94250, 197493, 222847,
    166245, 121117, 165587, 135502, 161430, 28911, 138765, 148616, 189237, 133407, 111351, 219534,
    104315, 189287, 24969, 58831, 75547, 170145, 192827]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [5534, 17143, 49157, 19367, 13802, 46260, 29808, 17250, 46186, 141523, 33960, 144135, 68514,
    111419, 38862, 50842, 55754, 33282, 71812, 53023, 49738, 94760, 135122, 92672, 1933, 125051,
    52484, 55775, 55806, 96554, 150077, 72367, 14996, 46873, 175466, 119060, 49586, 91743, 119873,
    90978, 126254, 168401, 175076, 220495, 165939, 37465, 220656, 79729, 165342]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [5534, 19403, 49157, 158140, 13806, 46203, 46186, 14371, 71547, 130548, 78175, 125461, 17312,
    86539, 29775, 144135, 14063, 38862, 33899, 33282, 141188, 119161, 68063, 50842, 46296, 55806,
    61312, 5881, 119504, 144839, 25234, 108969, 135105, 155512, 57310, 98059, 111961, 143761,
    127413, 161884, 90969, 102429, 9792, 16198, 60955, 86970, 197726]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [19403, 49157, 158140, 13802, 46260, 34465, 97301, 46186, 29808, 130548, 33960, 86539, 55775,
    38946, 78175, 125461, 29775, 119161, 14063, 38862, 68514, 38971, 119504, 141188, 150238,
    71812, 72367, 46873, 145396, 55724, 46539, 61312, 150077, 144839, 155512, 57310, 119060,
    49586, 140757, 114195, 85122, 64196, 9792, 60955, 175076, 37465, 138642, 109945]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [5534, 17143, 19367, 241, 13749, 13806, 46203, 17250, 141523, 68514, 130548, 144135, 111419,
    53009, 14063, 38862, 50842, 55754, 81646, 33282, 119512, 23603, 57310, 1933, 52484, 55775,
    55806, 46539, 6750, 141188, 72367, 72285, 14996, 21745, 135122, 98059, 175466, 119060, 111961,
    49586, 92672, 15235, 53468, 85937, 143761, 119873, 127413, 90969, 99132, 90978, 126254,
    175076, 79729, 205396]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [136482, 49157, 140018, 46036, 21952, 17134, 25468, 46260, 97339, 32484, 144167, 22300, 59576,
    33730, 68514, 13878, 46186, 19498, 29808, 22316, 23758, 65880, 33403, 33880, 55724, 140033,
    38862, 109, 17233, 55775, 33960, 155350, 21935, 56020, 22648, 34675, 39243, 54363, 72126,
    6255, 61138, 54221, 79205, 150019, 34573, 148479, 46765, 24282, 125303, 6589, 46593, 6681,
    72367, 630, 92324, 34465, 144158, 17564, 195207, 101351, 122209, 150211, 85769, 67628, 17972,
    46539, 52832, 72213, 34040, 125645, 393, 125396, 155446, 49738, 155424, 19737, 150077, 78955,
    168514, 72398, 101528, 25213, 97675, 30905, 70749, 14217, 54124, 34824, 125834, 57310, 46898,
    72603, 35343, 192402, 68555, 92876, 36019, 121269, 41982, 150886, 5835, 71812, 111625, 92666,
    178457, 105622, 2417, 46873, 150367, 14736, 90951, 153866, 72487, 62015, 63190, 46989, 129944,
    29979, 73170, 67237, 49586, 82050, 90153, 120068, 82069, 69139, 27405, 49603, 135725, 68032,
    36206, 136504, 180287, 8096, 97029, 144513, 118198, 103438, 98841, 98891, 1197, 40397, 128403,
    165372, 94760, 141227, 150485, 119060, 178478, 127315, 144462, 98224, 81295, 80004, 41075,
    3056, 22846, 3089, 119873, 9577, 114195, 69231, 99040, 36094, 15823, 71772, 77424, 124625,
    72995, 92255, 126184, 150864, 141207, 131564, 41468, 95848, 9634, 9686, 60939, 188982, 174664,
    99268, 134577, 194515, 191522, 208728, 109587, 116659, 151526, 151606, 216651, 4203, 16324,
    4286, 109638, 93907, 109651, 102839, 128894, 210433, 75076, 90392, 4917, 155313, 204646,
    140529, 83949, 4976, 125359, 152255, 184592, 199381, 161430, 12043, 166055, 24969, 58831,
    109872, 75547, 175265, 147386, 198412, 108110, 199867, 213356, 138977, 217030, 103121, 25084,
    210876, 152851, 122553, 181328, 165887, 110102]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [45993, 19367, 21531, 17086, 54029, 31321, 180, 17250, 13808, 59567, 46238, 110154, 46095,
    25559, 54191, 119, 66030, 6275, 19543, 29775, 111520, 97493, 38775, 95479, 111419, 171665,
    101360, 95230, 906, 62935, 72199, 62879, 6383, 150406, 137, 78115, 31681, 207112, 137015,
    72328, 177243, 105327, 119842, 25341, 31279, 14940, 34358, 62418, 34524, 23589, 150230, 53023,
    61248, 40419, 20123, 62118, 80312, 150508, 102159, 175466, 26638, 77266, 51342, 115232, 98996,
    122869, 111960, 145396, 162075, 53473, 68949, 171707, 178507, 122313, 203714, 218296, 196929,
    60954, 176741, 119098, 217656, 215350, 198638, 75033, 94242, 155175, 154106, 165342, 165611,
    164304, 84430, 124006, 143549, 209440, 182856]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 18706, 54029, 18698, 46172, 5801, 134237, 110616, 76550, 18810, 29775, 14086, 79109, 13928,
    125461, 46671, 13904, 207634, 72328, 851, 14079, 46824, 69, 97301, 71993, 97684, 14936, 6049,
    61312, 1576, 87260, 194316, 14607, 155503, 53117, 105327, 85937, 85122, 26922, 96623, 135037,
    61304, 153209, 34508, 150238, 71837, 7523, 206244, 8984, 80312, 101577, 145830, 166686,
    145396, 69183, 91360, 187138, 41193, 110485, 93113, 64196, 9792, 60955, 185128, 99866, 198636,
    146900, 177181, 94250, 219926, 182373, 4970, 133407, 156806, 199399, 192827, 109945]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [18698, 17086, 54029, 31321, 186, 79094, 76550, 13679, 118846, 46095, 5801, 13732, 19543, 46308,
    29775, 46671, 101360, 130836, 39723, 171665, 97499, 31279, 61312, 31681, 207634, 39310, 72328,
    23589, 137015, 47180, 161576, 150238, 51148, 6521, 62879, 34921, 150406, 27257, 34358, 62418,
    46486, 207112, 34774, 62787, 150330, 72337, 40042, 114066, 72572, 72622, 77266, 26667, 27044,
    98347, 97301, 97684, 906, 25610, 34087, 71837, 164827, 80748, 126950, 79184, 145830, 40240,
    7068, 115232, 27058, 98996, 166687, 145396, 162075, 47469, 137493, 126050, 121903, 36096,
    101817, 119930, 159637, 178507, 3221, 102326, 90683, 26922, 122313, 21095, 204277, 217656,
    144226, 168642, 160184, 75033, 165342, 165611, 75507, 199399, 133739, 173430, 201865, 108529,
    202275]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [18706, 21531, 19367, 18698, 31594, 53193, 180, 31321, 90063, 46238, 110154, 17266, 17250,
    46095, 5801, 13928, 38775, 50836, 6275, 134237, 122159, 18810, 137, 46172, 78260, 13904,
    62935, 14291, 144135, 111419, 72076, 97493, 207634, 101360, 135037, 31279, 97684, 23589,
    150330, 72285, 105327, 72642, 150406, 125051, 90978, 14940, 34358, 25610, 153209, 34508,
    34524, 62896, 207112, 1576, 79155, 87260, 53023, 40419, 14607, 98023, 7704, 175466, 26638,
    52628, 40240, 67040, 177221, 111960, 1933, 91360, 68949, 171707, 126050, 30341, 93113, 196929,
    219447, 171629, 176741, 217656, 215350, 198638, 112970, 94250, 165342, 165611, 219534, 192827,
    196623]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [18706, 5534, 17143, 19367, 25398, 49210, 110154, 144167, 92211, 68514, 71993, 38775, 53193,
    153163, 141523, 134237, 29776, 50836, 59574, 33812, 49642, 21552, 97339, 71933, 17266, 46172,
    31594, 50817, 241, 90063, 38858, 137, 23758, 21935, 134996, 17250, 95230, 18810, 52484,
    111419, 46238, 33403, 34675, 39243, 92324, 14086, 79155, 21578, 6908, 53009, 55775, 25213,
    1197, 95235, 630, 72285, 31279, 70912, 136014, 79172, 90513, 53368, 72367, 90045, 111491,
    62032, 46539, 24343, 46735, 6049, 61138, 49689, 18906, 55830, 144135, 124698, 17641, 81886,
    92194, 155358, 55754, 97591, 17533, 153209, 34508, 72207, 144158, 207634, 6220, 23603, 147801,
    80664, 14936, 34524, 52832, 81719, 55994, 6681, 30905, 87260, 63109, 126926, 114103, 135122,
    1828, 120935, 18997, 49586, 81295, 171707, 96568, 90969, 53573, 55806, 61304, 19721, 96554,
    62896, 72213, 134947, 158156, 171858, 54125, 14996, 128401, 14607, 144436, 178457, 80255,
    72398, 96637, 150485, 175466, 105327, 167724, 31767, 52628, 68533, 72642, 92672, 15226, 15235,
    47418, 40704, 113893, 53468, 68883, 115937, 1933, 57332, 119944, 164911, 95337, 26828, 145641,
    72973, 145967, 41923, 92736, 14469, 90978, 115723, 131580, 34420, 70749, 40419, 105276, 63275,
    67845, 7610, 165372, 54766, 102103, 46873, 50494, 7704, 46941, 101577, 1505, 119060, 72573,
    26638, 31381, 135317, 40240, 115641, 67655, 29979, 127315, 144462, 67237, 59762, 96641,
    147840, 61463, 72924, 119842, 8490, 20304, 143765, 118893, 110818, 119873, 91360, 61527,
    166121, 15323, 24700, 30308, 63668, 102310, 109120, 105947, 41468, 114759, 64161, 98331,
    166156, 103438, 184735, 61602, 216701, 60796, 174664, 88099, 183864, 128588, 213508, 165516,
    130023, 10552, 83244, 43459, 165722, 168401, 183362, 182203, 4203, 175076, 118368, 220495,
    160480, 112995, 109763, 197493, 179818, 75267, 121117, 129101, 81406, 28911, 164150, 148616,
    28931, 189237, 133407, 111351, 5201, 166055, 107695, 165342, 219534, 189287, 214082, 75547,
    170145, 205396, 198359, 192827, 217271, 198412, 114515, 113380, 165126, 201786, 149834, 52319,
    66884, 183673, 147607, 188243, 171461, 186592, 133976, 166332]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [21531, 5574, 17134, 86528, 103301, 31526, 136482, 159, 46095, 38824, 65880, 32484, 31321,
    150019, 110454, 23589, 31638, 39420, 140033, 33880, 46097, 59567, 997, 47680, 5874, 150077,
    6427, 51065, 158021, 56836, 36094, 9324, 34358, 119154, 23618, 51148, 78355, 30176, 104681,
    72603, 23650, 77308, 105521, 122172, 21669, 124759, 110509, 181685, 93819, 198638, 185523,
    4917, 83922, 190871, 181548, 199381, 166041, 21419, 12174, 205898, 18584, 16785, 209440]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [23495, 12, 46036, 101204, 17106, 18698, 140018, 32484, 13601, 110616, 19498, 38824, 22316,
    13806, 97322, 5801, 150027, 69, 96623, 65880, 13904, 101528, 851, 13749, 14063, 97684, 17972,
    997, 33282, 119512, 59698, 98059, 56635, 187138, 124625, 110485, 37465, 181548, 79729, 104315,
    173105]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [17134, 49157, 46036, 17106, 18698, 140018, 136482, 32484, 61026, 19498, 46095, 110616, 38824,
    46186, 22316, 97684, 65880, 150027, 851, 31321, 101528, 33880, 59567, 17972, 46260, 13904,
    34358, 150077, 120914, 187138, 20341, 17564, 79205, 30176, 56635, 46989, 124625, 30341,
    110509, 154445, 217656, 10965, 198638, 83922, 79729, 104315, 12174]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [23495, 46036, 17106, 140018, 5597, 159, 61026, 110616, 46095, 38824, 32484, 13806, 31321,
    13601, 150027, 33282, 120914, 136482, 65880, 13904, 140033, 59567, 851, 95286, 103734, 119154,
    14063, 938, 47680, 23618, 14196, 59698, 7680, 30176, 135828, 56635, 23650, 118879, 46989,
    77308, 105521, 187138, 20341, 110485, 30341, 110509, 112986, 37465, 83922, 79729, 104315,
    12174, 173105, 126695, 189634, 209440]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (3, 3, 5) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,7,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,5,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,7,5) (0,1,1) R07.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,5,7) (0,1,1) R07.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,3,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,3,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,1,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,3,1) (0,1,1) R07.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,1,3) (0,1,1) R07.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,1,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,7,3) (0,1,1) R07.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,5,1) (0,1,1) R07.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,7,1) (0,1,1) R07.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,5,3) (0,1,1) R07.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,3,1) (0,1,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,3,7) (0,1,1) R07.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,1,5) (0,1,1) R07.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,3,5) (0,1,1) R07.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,1,7) (0,1,1) R07.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,1,3) (0,1,1) R07.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (3,3,5) (-2,1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-1,-1) (0,1,1) R07.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-3,-3) (0,1,1) R07.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-1,-3) (0,1,1) R07.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-3,-1) (0,1,1) R07.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,-1,-1) (0,1,1) R07.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-5,-5) (0,1,1) R07.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-7,-7) (0,1,1) R07.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-5,-7) (0,1,1) R07.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-7,-5) (0,1,1) R07.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,-3,-3) (0,1,1) R07.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-1,-5) (0,1,1) R07.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-3,-7) (0,1,1) R07.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-1,-7) (0,1,1) R07.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-3,-5) (0,1,1) R07.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,-1,-3) (0,1,1) R07.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-5,-1) (0,1,1) R07.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-7,-3) (0,1,1) R07.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-5,-3) (0,1,1) R07.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-7,-1) (0,1,1) R07.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,-3,-1) (0,1,1) R07.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (3,3,5) (-2,-1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,7,-1) (0,1,1) R07.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,5,-3) (0,1,1) R07.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,7,-3) (0,1,1) R07.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,5,-1) (0,1,1) R07.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,3,-1) (0,1,1) R07.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,3,-5) (0,1,1) R07.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,1,-7) (0,1,1) R07.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,3,-7) (0,1,1) R07.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,1,-5) (0,1,1) R07.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,1,-3) (0,1,1) R07.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,7,-5) (0,1,1) R07.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,5,-7) (0,1,1) R07.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,7,-7) (0,1,1) R07.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,5,-5) (0,1,1) R07.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,3,-3) (0,1,1) R07.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,3,-1) (0,1,1) R07.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,1,-3) (0,1,1) R07.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,3,-3) (0,1,1) R07.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,1,-1) (0,1,1) R07.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,1,-1) (0,1,1) R07.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (3,3,5) (-2,1,-1) (0,1,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-1,7) (0,1,1) R07.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-3,5) (0,1,1) R07.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-1,5) (0,1,1) R07.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-3,7) (0,1,1) R07.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,-1,3) (0,1,1) R07.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-5,3) (0,1,1) R07.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-7,1) (0,1,1) R07.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-5,1) (0,1,1) R07.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-7,3) (0,1,1) R07.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,-3,1) (0,1,1) R07.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-1,3) (0,1,1) R07.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-3,1) (0,1,1) R07.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-1,1) (0,1,1) R07.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-3,3) (0,1,1) R07.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,-1,1) (0,1,1) R07.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-5,7) (0,1,1) R07.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-7,5) (0,1,1) R07.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-5,5) (0,1,1) R07.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (3,3,5) (-8,-7,7) (0,1,1) R07.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (3,3,5) (-4,-3,3) (0,1,1) R07.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (3,3,5) (-2,-1,1) (0,1,1) R07.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,0,0) (0,1,1) R07.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (3,3,5) (-1,0,0) (0,1,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo1.R07.NegX
