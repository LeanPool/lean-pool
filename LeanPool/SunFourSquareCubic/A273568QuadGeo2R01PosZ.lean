/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R01Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R01.PosZ
/-- Packed bitset 0 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask0 : Nat := sunMask% [
  "82ff3ceeef548aaf9aafff91922ff0feefff866f18822f1082ff18g12/effff6ffffffb22f32cfffd69a3f",
  "10933f11a2fff2462ff0666ffccaaff85f3ff1faeff8feeffe462ff0466ff4d22ff0g12/6f6ff67f2ffff2",
  "2ff04f6ff65a3ff043fff0622ff2g108/232fb2eeeffeaaafba2f2fb6222ff2ffeffe262f32222f72aaafb",
  "ag12/2f6ff6f62fffafafba6f6f763a3f32232f32ffffff622f3e666f7eeaafbeffffff622ffefeeffe672",
  "f7eeaafbg31/62affe7f7fffffffff632f3e622ffe036fff67efff8fafff1f2fff032fffffefff072fff03",
  "2fff832g15/4f6ffff73fff03ffffdf7fff1b3fff03afff232fff222fb2ffffffaaafba2f2fb2222ffafee",
  "ffe666ff6f62f3aafafbag12/2f6ff6ffffff222f326f6ff63b3f3b232f72222ff277ffff7fff559fff99f",
  "fff9117fff1fffffd17ff911ffff19fff11g12/9ffffd1fff5fdfff995fff571fff1117ff113ffff3faafb",
  "8f77f55fbbf99ff6fd4fffffffeefdcff2f10f22f14f22f12g14/6ff4f66f5fffaf10ff6f56fa3f10f33f1",
  "5f26ff2032f30e66f5c8aaf992f3f90422ff0feefdc562f10f22f10822f18g12/4f6ff416ff5f133f114fe",
  "fd61bff128baf9ff22ff246ff7667ff56ceffdecfffdef7fff6ffffff46ff5f67ff7fc6ff76g12/4ffff77",
  "6ffff46ff564fff5f5eff566ffff766fffff66f74f6fff4ffefdcff6fd4f66ff4feefdcf77f55f66f54f66",
  "ff4g14/6ffcf66f5ffeeffcff6f5ffe7f54f76f54f6eff6g108/6eff7467ffd4feffdfffffd466fff4ffff",
  "dcf6ff5477ff75f7ff55g19/6ff7f66ff5f6fff567eff5467ff5666fff6ffffffe76f558bef980f6ff10bf",
  "ff0ffefdc076f50fffffff37f33g12/0f6ffc1f7f5fffffff4f6f561f7f10036f102b6ff3466f746e6f54f",
  "fffff4f6fff577ff5feefdf6e6f76466f54ceefdcg12/4f6ff6566f5f4e6f564f6f567e7f7f476f54666ff",
  "6g108/962f3ef6ff548faf9c9f2f9f8e2ff4feefdc86af14f63f1c8e3f14g24/862f14cfff56fe3f14cf2f",
  "14a62ff6fffffff66f54faaf9aff2f90ff2ff2fffffff62f10f66f54f22fd0g14/6ff6f62fdff22f18ff6f",
  "56fa7f10f36f12ff2ff2022f30f66f54caaff80f6ff08aaffafeefdf062f90222f10bf2f10g12/0f7ff4ff",
  "ffff022ff04f6f57ffffff132f14222ff2f22f70f66fd4fafffaff2fd0f22ff0feefdcff3f51f22f50f22f",
  "50g14/6fffff2f7ff22f70ff6f76ff3f5ff36f50f7fff78f6f306f6f548fef988f6f930f6ff8ffefdcffff",
  "ff0f6f10af6f54g12/0f6ff41f6f5f2f6f104f6f563f7fb22fef32affffa222f33667f77afefbf2f2fb3a6",
  "3ff3ffffffaf2f33222f33af6f33g12/6f6fffffffff223f3f6f7f773abf73272f33222ff3122f3f766f5f",
  "9aaf9f3fff9f56effffeefdf1f2f5f122f1fd76f5g13/df6fff166f5f9baf9fdfefdf7e7f5f172f3fbf3ff",
  "f"]

/-- Packed bitset 1 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask1 : Nat := sunMask% [
  "f7g101/7ffffefbfffefeg29/ag35/eg21/efffffffeg111/7f7fffeg11/ag19/bfffffffffeg37/7fffbf",
  "3g21/667g87/efefff7f6g436/7g16/bg12/efffffeg28/7ffffff6g10/7fffff3g12/6ffff76g35/eg35/",
  "6g16/7fffff7fffff76g11/eg65/eg148/7g77/7fffff7fffff6g17/e7efffffffffag19/eg27/2feg15/7",
  "g11/67efffbg222/efffff7g23/efffffeg64/ef6g112/ebffffeefffffffffbg13/eg53/eg11/efffbeeg",
  "113/6fff6f6fffffffffag13/eg15/eg17/3f6g15/7f7fffffffff6fefffefffff666g87/bg11/aeg112/"]

/-- Packed bitset 2 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask2 : Nat := sunMask% [
  "g108/efffffeg89/eg119/7fffffeg11/bg29/eg41/bg23/77g88/efffff7g438/7g64/7g17/7g18/6ffff",
  "7eg35/eg35/7g16/7g11/76g226/7g77/7fffff7fffff6g17/e7g10/eg47/6g17/7g11/67g233/7g23/eff",
  "fffeg179/efffffeg10/bg83/beg220/66g88/bg11/eeg112/"]

/-- Packed bitset 3 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask3 : Nat := sunMask% [
  "g108/eg73/eg29/eg111/7g47/eg43/bg21/66g94/7feg519/7g23/76g35/eg64/77g226/7g77/7g29/efe",
  "fffffffffeg47/efeg262/7g23/eg70/efeg112/ebffffeg10/bg13/eg69/beeg177/bg41/6eeg99/aeg11",
  "2/"]

/-- Packed bitset 4 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask4 : Nat := sunMask% [
  "g103/7ffffeg95/eg119/7fffffeg11/ag29/eg41/bg23/77g88/eg444/7g101/effff7eg35/eg35/6g16/",
  "7g12/6g226/7g83/7g23/e7g10/eg65/7g11/6g228/efffff7g23/efffffeg179/efffffeg10/bg83/beg1",
  "30/bg65/7g11/7g11/77g88/bg11/ag113/"]

/-- Packed bitset 5 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask5 : Nat := sunMask% [
  "g108/efbg35/ag35/eg29/eg111/7f7fffeg11/bg29/eg37/7fffbf3g21/77g88/efefff7f6g453/bg65/7",
  "g23/76g35/eg35/7g16/7g11/76g226/7g77/7g29/efefffffffffeg19/eg57/67g233/7g23/efffffeg66",
  "/6g112/efffffeefffffffffbg13/eg53/eg15/beeg113/6g15/ag29/eg19/6g15/7f7fffffffff6fefffe",
  "fffff666g87/bg11/ag113/"]

/-- Packed bitset 6 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask6 : Nat := sunMask% [
  "f3fffffffff5g11/bffbff9g11/bfb3ffbfbfffbg17/7fffffff33ff3ffffffffbffff7fffdffffffefeg2",
  "3/efffffffffefeg27/efefffffeffffffffdg17/dffeg111/bb3ff3g12/bfbfff3f3ffbffefffafaffbff",
  "2ffbg20/eg15/7f7ffffbbfff6feff7fffffff67ffff6g18/2ffffeeg11/ag34/bg18/effffeefffaf7fff",
  "7g11/bfafff2f2g11/afffffafffbg17/ef6g17/7fffffbfff6fffff2fffffaa2g15/efefffff2ffffffff",
  "fefefffff2g21/ef6g17/7g15/a22g112/bfffbf7fff7g31/2fffffefffbg17/7f6fffffffff3g13/7fff7",
  "f6fff3ff6ff3g12/bffffbff6ffbffefffffefffff6fffbffffbg14/6ff73fffff3f7ff37g13/efffff7ff",
  "3f7ffff67fff7ffffffeg17/eefffff7ffffeeg16/efffff7g11/7g11/7ffff766g226/6ffff7g66/7ffff",
  "f7g11/6g17/efefffffffffafeffbaffff9fffffdefeffdfffffffbfffbg12/bffffdg24/67fff53bfff3f",
  "76ff7eeeffdffffffeg12/effffeeeffff67ffdg20/7ff7766fff7ffff77f7fffffffffefeffd777g111/b",
  "7bffff6fffdffffffffafffbf3ffffeeffdbeffffff7ffdg31/73ff5g18/a62ff7g108/baaffffeeffffff",
  "fffbfefffbfaffffeeg15/bg17/bg11/bfbg17/efffbaag113/6ffbef6ff5ffffffafefffafeff9ffeffdg",
  "11/9ag17/af6ff5ffffffff7ff9ff7fffffffffefeff7effffbee6ff7g14/effbfffffbffffffffeffff6f",
  "ffbg30/377g15/6ffff72efff3ffffff76g10/bg12/eg11/2g28/7fffffbbg17/7g10/"]

/-- Packed bitset 7 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask7 : Nat := sunMask% [
  "g80/3g11/bg53/eg35/eg29/eg149/bfffffbg47/bg22/6g36/eg53/efffffefffff7g17/bg17/ag47/7ff",
  "fffbg448/7g35/eg65/7g336/eg29/eg58/7g12/7fffffeg29/eg65/7g112/7fffff7g23/eg47/7g24/6g1",
  "12/eaffffeg23/eeg65/effffeag113/6fffff6g23/eg47/7fffff7g11/eg10/eeg100/eg35/eg65/7g10/"]

/-- Packed bitset 8 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask8 : Nat := sunMask% [
  "fbg41/bfffffbg29/bg353/7g29/eg47/bg23/eg329/bg41/efffffeg47/7fffff6g113/7g41/7g59/7g43",
  "1/bg35/efffffefffff6g173/7g29/eg47/7g23/6g587/ag35/bg17/7g10/"]

/-- Packed bitset 9 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask9 : Nat := sunMask% [
  "g26/bg65/bffff7g10/eg37/eg35/eg29/eg113/7g15/bfbfffbfbg11/bg47/7fffffbg16/67g23/eg71/e",
  "fffffefffef7g15/bfbfffafag11/ag29/6g17/7fffffbfffefffffbg347/bg29/bg35/7g24/7g16/eg18/",
  "eg10/eg53/66g304/7g41/eg19/eg57/e7g227/7g29/efffffeg64/ef6g112/ebg23/efffffeg15/bg53/b",
  "eeg113/6g15/afffffafffffffeg15/ag19/6g17/7fffffffffefefffefffffee6g35/eg177/"]

/-- Packed bitset 10 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask10 : Nat := sunMask% [
  "f3g21/bfffffbg13/bfffbfbfffbg25/3g17/7g93/dg137/3g23/bg17/bg61/7g29/eg47/bg465/bg17/bf",
  "ffffbg23/bg29/bg23/bf7g35/efffff7fffffeg479/7g227/7g29/efffdfefffffffffdg31/7fff5g163/",
  "eg231/9g35/9g23/bg139/eg11/bg35/bg17/7g10/"]

/-- Packed bitset 11 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask11 : Nat := sunMask% [
  "g25/efffffeg11/eg59/6ffff6fffff77g10/7g18/7ffff67g46/7fffff6ffffff7g112/7fffffeg11/2ff",
  "fffbeg16/2effffeg41/bg17/eeffff77g16/eeg17/eg52/eg119/6g17/afffffaeg11/7fffff7ffffeg35",
  "/7fffff7fffff7g35/bg12/7ffffbg41/7fffffbg11/bg113/67g16/7fffffeefffffefffff7g35/6g10/7",
  "g11/effffffeffff76g35/7ffff77g46/7g12/6g226/7g66/eg16/7g23/e7g10/6g65/7g11/6g228/effff",
  "f7g23/eg11/7g172/76fffff6g10/3fffffbeg11/7fffffeg40/7g11/7fffffb6g130/afffffag17/2ffff",
  "feg35/7fffff3fffff6fffffafffff77g23/eg17/eg46/3g11/bg113/"]

/-- Packed bitset 12 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask12 : Nat := sunMask% [
  "g103/7ffffeg95/eg119/7fffffeg11/eg29/eg65/77g533/7g22/effffffeg64/eg11/7eg88/7g12/6g22",
  "6/7g83/7g23/e7g10/eg77/6g228/efffff7g23/eg185/efffffeg95/eg130/eg29/eg41/7fffff6g11/77",
  "g214/"]

/-- Packed bitset 13 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask13 : Nat := sunMask% [
  "g103/7ffffeg95/eg119/7fffffeg11/3fffffbg65/bg23/77g88/eg539/eg11/76g88/7g12/6g226/7g66",
  "/eg16/7g23/e7g88/eg234/7g23/eg185/efffffeg95/eg130/bfffffag23/eg35/7g11/efffffefffff77",
  "g88/bg125/"]

/-- Packed bitset 14 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask14 : Nat := sunMask% [
  "g31/eg71/effff6fffff77g29/7g58/eg119/7fffffeg101/efffff7g533/e7g29/eg64/eg11/7eg35/7g5",
  "2/7g12/eg226/7g83/7g23/e7g10/7g77/6g228/efffff7g23/eg185/7fffff6g95/eg221/7g214/"]

/-- Packed bitset 15 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask15 : Nat := sunMask% [
  "g108/6fffff77g10/7g23/77g52/eg119/7fffffeg18/eg16/7g65/eeffff7g17/eeg190/6g23/eeg22/eg",
  "275/e7g22/eg71/eg11/7eg40/77g46/7g239/7g83/7g23/e7g88/eg228/efffff7g23/eg11/7g173/6fff",
  "ff6g17/eg299/7g23/eg190/"]

/-- Packed bitset 16 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask16 : Nat := sunMask% [
  "g18/bffff99f3ff9ffffff9ffff9bf7ffbf7fffbg30/dfffffdf3ffb9fbff9bfffffefaff6g12/dfbff5ff",
  "fff8ffffffcfafffeefff4ffaffbg20/afffffffffdfeffedfbff1cffff8ffaff2g108/276ff7eefffefff",
  "fff3f6fb63f3fffffefff26af362f2f76g20/6ff7feag11/6f7e7f7f77g12/663f3f66ff7eg12/6f2ffefe",
  "efffefff7eeeafbg37/7f7fffffffffefafbeffeffeff7fff7g11/1f3fff1g11/1fbfff1f3fffff7g33/df",
  "7fff5f3fff9fffff3f3fffaf2fb2g12/bf3ff3af2ffffeffffeffff6f73fbbafafbag14/6ffeg14/6ffeff",
  "ffffafaffaaf2ff2ffffff7ffff7g10/957g11/3fff91bffff9bfff3bg22/5fffffff7fff5ffffff9bfff9",
  "93g113/2fff3aef6ffeffffff3f7f99fffff8ffefdd5fef1fff6f1fafff7ag22/5fffffff7fffde5fff3b8",
  "fef9ffffffa6eff7f6ffff6ffffffdfffdg13/6eff5f6fff7feefffeg34/7f5fff57efffff6g225/7f7fff",
  "f6g11/6g13/efff6g10/77g19/eg10/7fff7e7ffff7fffffeg12/efeg11/efff7fffffffefdf6fef5fffff",
  "fff77f7g15/7g23/7f5fefffdf6f6g219/b73f7ff6ff7fffffff9f2fdf9f3ffdfeefdd8eafdcff3f5caf3f",
  "7eg38/3ff5ffefddaf2ffeffffffff6f76ffffffff2fb2ff2ffaffffffffbf33ff6f76fffff2g17/6ff3g1",
  "1/6f7eff7f77ffeffefffffff6aff2f66ff6ffffffffeffaffeffafeefdff6af90f7ffb0ff2fb2g14/7ff4",
  "g14/6g13/9cff6ff6f62ff3f66ff6ffffffff2fd0ff2fffffffddffff51f77f53f72f72g14/7fffff2f7ff",
  "fffffff6f7eff3fffffeffafffff7ef6f7e6f6f7effffffdf6fdf4f6ffcffefddffffff4f6f7cef6f7eg14",
  "/6ffcff6f5fffffff5f7f5f7f7fffefeffeeffffe766f77g12/3f2fb3ff3ffbffffffbfaf3fbeafbbffff7",
  "7g14/6g21/7fbf73ffbfbbffffff36ff3f76g10/3fff9f5ffffffeffdf1fff5f17fffff7g23/6ff5ffffff",
  "fdfffdf7fff5fdfffbfffffff"]

/-- Packed bitset 17 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask17 : Nat := sunMask% [
  "g26/bg65/bg15/efbg35/bfffeg31/eg11/efffffbg11/eg111/7f7fffeg11/7f7fff3f3g15/ag25/7g17/",
  "7g21/eeffff77g16/6f6g15/eeg40/7f7fffffffffefefffffefffff7g15/bfbg17/bfffbg43/7fffffbff",
  "fffffffbf7fffef2g15/bf3g47/6g17/6g243/eg11/3f7g11/eg15/ag35/7g11/efefffffffff7fffff6g3",
  "5/7fffffeg53/eg227/7g66/eg40/efeg11/eg75/eg234/7g18/7ffffeg70/ef7g112/efffffeeg11/efff",
  "ffefffffeg53/eg17/eg113/6g17/6fff6g17/6fffffeg19/6g15/7f7fffffffffefefffefffff7e6g17/e",
  "g22/eg172/"]

/-- Packed bitset 18 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask18 : Nat := sunMask% [
  "g23/9ffbff9g11/bff7ffbfffffbg38/bffbfffffdg42/efeg47/eg129/bf7ff7g12/bfefff3f3ffffffff",
  "fafafffaf2g23/6g17/6g22/73g28/eg72/eg21/bfbfffbg11/bfbfffbfbg57/3fffffbf3ff3g12/bfbffb",
  "af2fffffffffefffffff3ffbg38/6g15/af2g224/bg12/bffffbfffffbg14/6fffaffffbg30/7g10/befef",
  "fffffffbg36/eeffffefffffeeg46/efffff6g294/eg10/7g43/efff7g11/efeg57/efffffefeg219/b73g",
  "15/bfafffbf3ffffeffffeeafffff7ffdag46/dffffffaf6g112/7bffbg17/bfffffbfefffffefffdg11/b",
  "g14/7g17/6g14/dffeff7g128/efff7g22/deg19/6g15/7f7fffffffffefefffefffffff7ff7g14/affbff",
  "fffbffffffffafffbeaffbg44/bffbg43/eg76/"]

/-- Packed bitset 19 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask19 : Nat := sunMask% [
  "g24/bf3g15/bg59/bfffffeffff6g17/5g18/eefff5ffeg23/eg32/6g108/777ff7eeg10/7f7fff7g17/6f",
  "fff7g38/7ffffffff7g12/eeffff77g16/efeg15/eeg52/efeffffffffeg110/6ffeg12/bfbff7bf2g16/7",
  "ffffbfaffeg17/eg14/6ffeg41/dg18/bfffffbg53/bg113/6fffffef7fffffffff3f7g63/7g11/efeffff",
  "fffff6effff6ffffeg30/6fffffeffffeg36/7ffff7ffffffeg227/7ffffeg11/eg49/eg15/e7g23/eg13/",
  "eg75/eg234/7g16/bf3ffffefffdffbffffffffdaffffeg41/7ffffffff7ffeg109/6fff7f67ffefffffff",
  "feffeffefffffeg14/5ffaffeg17/6g14/eg17/7ff6feeffffe7ffeffffffff6ff4ff2ffffffffdg11/7ff",
  "effeg20/6g11/6ffeg17/7g109/77ff7g14/2ff7ffbg11/bg56/7g120/"]

/-- Packed bitset 20 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask20 : Nat := sunMask% [
  "g26/3g65/3g33/dffffdg19/efff6g38/effeg17/6g114/eefffeg20/efffffffff7ffff7g38/7fff7f7g4",
  "1/effffeeg68/efffffeg108/bg17/bfbfffbf2g16/7ffffbffffeg17/eg14/6ffeg12/bf7ffeg216/bfff",
  "ffef6fffffffff3f7g11/eg15/bg35/7fffff7fffffefeg15/6ffff6ffffffdg29/effffeg36/5fffffeff",
  "fff6g227/7ffff6g11/eg29/7g19/eg10/7ffffeg11/eg12/efeg11/eg11/eg35/7g23/7fffefffff6f7g2",
  "26/6g10/bf2fff9f3ffffeeffdffbffffffffcag43/3ffdffeffdaf7ffeg115/66ff6g11/effefffffeg10",
  "/7fff6fffff7g14/7ff4g14/6g14/eff7ff6ffffffff7ff7ffffffffbffdff3g20/7g26/3g11/7fffff3g1",
  "4/7ffffffff6ffeffffffff6g26/cfffffeg17/dg20/7fffffeffefffffeg18/3fffffff3fffffffffbfbf",
  "ffbg10/7g38/bg123/"]

/-- Packed bitset 21 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask21 : Nat := sunMask% [
  "8af51022f67342f0f0faf9980ff61013f2f046f55cfaf05882f01802ff1126f23202f01003ff1013ff1166",
  "f4544ff01833f011ffffffcdff54ffffffddfff4cdffccffffdcefff6fcdff4fffff6ecfffcccdffddefff",
  "66efff76cdff4fdfff75fffff4cdfffcffffffdfff46g108/8ff300ffffff00f0f089f9880ff41002f0600",
  "0f300bff88880ff0082ff1133f73300f100ffffff13f1516ff44c44f44c65f5440ff20280f1146fff7600f",
  "0f09ffdf8ffffff08f05000f110g12/00f01122f23affffff44f5d413f111eefcdc00f01821f230cfffdg1",
  "09/80f12022fff288f8f888f9aa8ff43800f061ffffff11f02880f42802f0313ff73322f23a11f42013f13",
  "166ff6419f1ffffffff2ff222g109/1f91233fbf300f8f0ffffff9ffd1500f8508ff93254ff5c8af89800f",
  "859f2fa3200f89400ff941bf91166fc54ffffff31fd318ffaf2affb222ff22a2ffff3afffaaaff6322ff26",
  "f6fff663ff22aaff2226ff2fb6ff226fff223fff2a2bfffbb6ffff62ff22a2ff2222ff62293f95f22fef60",
  "0f8f488fbdc8ffcf4ffffff20f94411f84c88f8cc01f855f3fb7788f9ecffffffbbfbff66fe6e02f84f29f",
  "c4f0fff4680f101ffffff0ff0f1ddfddd0ff41f08f04336f32310f009a1f00100f2112ff223ffffff08f00",
  "1ffffffe6f45500f00921f0092ff223f9f988eafaaac8fcf8fdf99fdffd99c8f8c8c8f98af8f88ed8f88ff",
  "ff899fafaaaccf888d8f88cdbf999eefcecddf999e9f888cffa8ea0f50f2ff22224f0f0a8f988ffffff22f",
  "26220f100f0f008e5ffc531f11f22f322f0f00020f00233f1f167f444b1f51921f0002ff2f282f11faffab",
  "e00f8fcc8f99c1ff51d00f05c04f15c10fffcf0f01c00f01d2aff3ef5f19c1ff05dffffff6ff45c30f01c2",
  "1f01d2fff1ec4f54422f22220f0fa88f988ffffff00f04522f33210f008ffffff00f41122ff2200f08000f",
  "00013f11166f44500ff2921f8000ff20288f1002af2fa0ff0f0c8f9f82ffef219f1713bf13118f008f8f00",
  "008f0592af23208f0004cf4441bf1116ef444f8f10829f0400ff3f281f14022f26a0ff0f088f9ca0ff4511",
  "0ff408af9c81ff4488ff04f0ff853a2f26f00f0c288f8c853f1596ef44600ff4921f0400ff242fff1f0f2f",
  "222f2f0f2fbf999fff410f2f0c1f3f100fffffff2f0f0fff0f1f2ff22fff444f2f000fffffff6f644f2f08",
  "8f7ff56ffffff83ff3066f67642fff4eafbba0ff41093f15f02f110ffffff82f41312f01f22f23202f010f",
  "fffff13f11f66f454ffffff23f0300ff3f2b1f13133f3f39ff1ff99f9991ff59199f9f951f11155f55d91f",
  "11f11f111f3f333ffffff11f1111bf13177f7771ff139f1f1111fff93ffffff67f66600f5f488fd881ff5f",
  "f88fcca8aff9810f40880f40446f45fffffff8af4f180f41013f51977f55500f40aadff888ffe8ac4f5442",
  "2f222ffffff88f9880ff41004f04110f10010f028ffffff81f01122f32a00f408a2f22213f15166f44463f",
  "26a2ff001fff202aff3fa26f32b66f7feeeffee2fff7ae6f7eeffffff3af32ea2fbfb22f33babfbaa22f32",
  "a22f73a33f33beeffee22ff2ef3f3af2ff32a"]

/-- Packed bitset 22 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask22 : Nat := sunMask% [
  "82f11022f23302f0f0faf9980ff61013f2f046f554f2f01882f01002ff1122f23202f01003ff1013ff1166",
  "f4540ff01833f011ffffffcdff54ffffffddfff4cdffccffffdcefff6fcdff4fffff6ecfffcccdffddefff",
  "66efff76cdff4fdfff75fffff4cdfffcffffffdfff46g108/8ff300ffffff00f0f089f9880ff41002f0600",
  "0f3009ff88880ff0002ff1133f33300f100ffffff13f1116ff44444f44c65f5440ff20280f1106fff7600f",
  "0f09ff9f8ffffff00f05000f110g12/00f01122f232ffffff44f55413f111eefcdc00f01821f230cfffdg1",
  "09/80f12022fff288f8f888f9aa0ff43000f061ffffff11f02880f02002f0313ff33322f23211f02013f13",
  "166ff6411f1ffffffff2ff222g109/1f91233fbf300f8f0ffffff1ffd1100f8500ff93254ff5c8af89800f",
  "811f2fa3200f81000ff1013f91166fc54ffffff31f9310ffaf2aff3222ff2222ffff3affbaa2ff6322ff26",
  "f6ff7663ff22aaff2222ff2f32ff222fff223fff222bfffbb6ff7f62ff22a2ff2222ff22293f95f22faf60",
  "0f8f488fbdc0ffcf4ffffff00f94411f84c88f8cc01f855f3fb7788f9ecffffffbbfbff66fe6602f84f21f",
  "84f0fff4680f101ffffff0ff0f1ddfddd0ff41f00f04332f32310f00981f00100f2112ff223ffffff00f00",
  "1ffffff66f45500f00921f0012ff223f9f988eafaaac8f8f8f9f99fdffd99c8f8c8c8f98af8f88ad8f88ff",
  "ff899fafaaac8f888d8f888dbf999eefcecd9f999e9f888cffa8aa0f10f2ff22220f0f0a8f988ffffff22f",
  "26220f10030f008e5ff4531f11f22f322f0f00020f00233f1f167f44431f11921f0002ff2f282f11faffab",
  "e00f0fc88f99c1ff51d00f05c00f11c10fffcf0f01c00f01d22ff3ef1f11c1ff01dffffff6ff45c30f01c2",
  "1f01d2fff1ec4f54422f22200f0f288f988ffffff00f04122f33210f008ffffff00f01122ff2200f00000f",
  "00013f11166f44500ff2921f0000ff20288f1002af2f20ff0f088f9f82ff6f219f1711bf13118f008f8f00",
  "008f0112af23208f0004cf4441bf1116ef444f8f10829f0000ff3f281f14022f2620ff0f088f9ca0ff4511",
  "0ff408af9c81ff0488ff04f0ff05322f26f00f04288f8c813f15166f44600ff4921f0400ff242fff1f0f2f",
  "222f2f0f2fbf999fff410f2f041f3f100fffffff2f0f0fff0f1f2ff22fff444f2f000fffffff6f644f2f00",
  "8f7ff56ffffff83ff3066f67602fff0aafbba0ff41013f15f02f110ffffff82f01312f01f22f23202f010f",
  "fffff13f11f66f454ffffff23f0300ff3f291f13133f3f31ff1ff99f9991ff51199f9f911f11155f55d91f",
  "11f11f111f3f333ffffff11f11113f13177f7771ff139f1f1111fff13ffffff67f66600f5f088fd881ff5f",
  "f88fcca8aff9810f40880f40046f45fffffff02f4f100f41013f51177f55500f40aa9ff888ffe8ac4f5442",
  "2f222ffffff88f9880ff41000f04110f10010f028ffffff01f01122f32200f00022f22213f11166f44423f",
  "22a2ff001fff202aff3fa22f32b66f7feeeffee2fff3a66f76effffff32f32aa2f3fb22f33babfbaa22f32",
  "a22f33a33f33beeffee22ff2af3f32f2ff32a"]

/-- Packed bitset 23 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask23 : Nat := sunMask% [
  "fbff53g13/bffdbffff53f7fff3fffffffbff7bfbfffbffff5g20/3ff5bffffdfffffdbf3fffbg10/deg16",
  "/cdffffdcffffefffffcfffffefffffefffffddg23/dfffffcfffffdg11/eg112/43g22/11f2ff63f7ff62",
  "ffff98g10/11g28/7ffffffdf7ff4ffffffff2ff3g18/bg13/6ff7eg37/3ff3g11/bbfbffbag115/afff3g",
  "13/affebffffbbffff73g10/6bg10/33fffffff6g20/6g18/bg109/3ff12g22/15f3ff77fffff2f6ff5cfa",
  "ffbaffff59fffffff6g11/bff19ffff5cfffffff7ff35fffff2ffffa3g17/bffffb3g10/efffffabffffeb",
  "fffffbg22/bbg10/bbffffbbfffffff7ff5g17/ddfffff7fffffff7ff5ff7ff7g11/77g28/7fffffdfffff",
  "dg242/affeg11/63feffeafaffbag19/eg11/3ffffffff6efbffbbf3ffbffffff2g19/bffdcffff1df7fff",
  "df7ff5cfffffffbffbfffff1dfffffff7g26/9dfffffdfffffeffffceg25/6ffcffefff6f6ffccg10/d7g2",
  "2/ddffffcdg10/ddfffffffeffc7g29/dfffff5feffeffeffeg29/ddffffcdffffddfffffdfffffff7ff5g",
  "14/effcfffffddf6ff45g16/eg14/7g11/7ff5dg16/44fffff6g19/bffdfffffbff2ffffffffdffffffffa",
  "g38/cffbffbfffff5g11/7eg17/effff54ffff5fffffd4g46/dcg10/7cfffff6g139/efffffffffdf7fffd",
  "fefffeg13/eg11/7fffdfffffdg11/cfffffeg127/effeefffffafeffeffffffffaff2ffbfffbffff7g20/",
  "bffbbffffeefffffff3ffafffffff"]

/-- Packed bitset 24 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask24 : Nat := sunMask% [
  "fbg41/bg35/bg17/bg257/eg77/3g35/eg41/3g17/bg119/bg215/3fff7g37/efffffag29/bg17/7fff7ff",
  "fff7fffff7g103/7g41/7g323/eg35/7g17/7fffffffff7g35/dfffffdfffffffbg51/dg37/efffffeffff",
  "f6fffdg35/dg17/dg115/7g29/efffdg43/7g27/7g371/dfeg51/dg157/ag35/bg17/3g10/"]

/-- Packed bitset 25 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask25 : Nat := sunMask% [
  "fbff5g14/bffdg35/5g20/bg17/bg99/eg17/eg112/dg41/bg11/9g41/cffffffff3g77/3ff3g11/bffbff",
  "bg116/bg44/eg170/bfffbg43/bffbafffffbg19/bffbffffffeg10/bffffffbg46/afffffeg29/bg11/bf",
  "ffffbffffffff7ff5g89/dg248/bffeg11/eg11/bag31/3fffffffffefbffbff3fffffffff2g19/bffdg26",
  "/bffbg41/bg60/eg10/dg23/dg17/dg116/7ff5g17/dg11/77g43/7ff5g24/eg19/bffffffffbg20/bg41/",
  "bffbfffff7g276/eg25/7g21/efffffeg130/eeg22/eg32/bffbbfffffefffffff3ffafffffff"]

/-- Packed bitset 26 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask26 : Nat := sunMask% [
  "fbff5g17/dbfffff3g13/bff7bfbfffbg25/3fffbg10/dbf3fffbg227/3g23/3feg14/bbg61/3ff3g74/3f",
  "fbg14/bffbg116/bfffbg40/7bg169/3ffb3g37/6ff7ffaffbbg25/bff3g14/7ff37fffff3ffffbbg17/bf",
  "ffffbg16/bffffffbg28/bbg10/bbffffbbfffffff7ff5g17/dffffff7g10/dff7g50/dg270/bfbffbbg31",
  "/3g11/bffbbf3ffbg47/dg53/dg56/7g38/dg17/dg116/7ff5g17/dffffffffeg47/7ff7g173/dg206/eg1",
  "7/eg197/eg11/aff3g32/bffbg14/3ffbfffffff"]

/-- Packed bitset 27 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask27 : Nat := sunMask% [
  "fbff57g16/dg12/7g10/7ffbffffffff5g20/3ff5g14/3g14/dg17/cffffffeg10/efffffefffffeg36/eg",
  "17/eg112/57g25/2fff7ffffeeffffbeg10/57g37/7ff4ffffffff3g35/eg41/3ff3g14/bffbg116/bg44/",
  "eg11/bg158/3fffbg25/7ff7ffffffafffffffaffbaffff7bg19/bff3ffffffefffffff7ff3ffffffbg29/",
  "3g10/efffffabfffffbfffffbg22/bbg10/bbffffbbfffffff7ff5g17/dffffff7g28/77g34/dg248/effe",
  "g11/7bfffffaffffbag31/3fffffffffefbffbbf3ffbffffff2g31/7ffffffffdffffffffbffbg41/9g17/",
  "dg26/7g50/dg17/dg56/effeg56/7ff5g17/cg11/67g43/7ff5g17/46fffffeg31/6g17/bg41/bffbfffff",
  "7g11/7g18/efffff7ffff7fffffdg48/eg10/7ffffff6g139/eg17/efffeg47/efffffeg127/effeffffff",
  "ffeg14/2ffbg29/bffbg14/3ffafffffff"]

/-- Packed bitset 28 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask28 : Nat := sunMask% [
  "fbff55g11/4fbffdcffff5ffffbf6f7fffffffbfff3fffefffffff7fbf7fffbfff3fff5f3ff5df7g11/3ff",
  "f7fffffffdffddg16/ceffffdg23/eg20/dg15/cg16/ceg111/355g13/dffceg11/6fff3fffffbbcf7ff37",
  "fffff5g37/5ff4ffffffff7f3f7g53/3fffbfbfffffff7f7f7f7f73bg10/bfffffbbg115/bfbg23/7fff3g",
  "13/bg17/7fffffffff7f7fffffffff7fffffbg13/3g111/9ffdbfffffffdfffdg10/9ffffffeg13/bffbbg",
  "10/bffffffff9fffcfbff9dfffffcfffffffdffbbfffffffffbg23/73g16/baffff76ffffbffffffaffff7",
  "fffff3ffffffbg17/bffffffff3fb5ffffffff5fff5f9fffdg15/bfffffbfdfffffffffbf5f7fb77fdfbff",
  "fffffffbfffff7fffffbffdg11/57f7f777g27/777f7f3fffffbbffbf733fffbf3g13/bfbg11/7fffbffbb",
  "fbffbbfff337fffbdg23/9ffffbeg10/bafffffag11/ag10/bffffffdg11/9fffffaffffbcff5ff7ffffff",
  "ff5fff4f9ffeg11/7eg10/b8f7ffe7fffffff7ff32f5fffffbfffff3fff9f7fffcf9ffb9f9ffaffffff6ff",
  "f75ffffffff5fffffbfffffff71ff7fbfff5fbfffffffff3ff3ffffbffffff3ff7g23/dff9g11/1fffffdd",
  "fffffffff7feg13/3f3fff7fffffffbfag11/bf7fff2fffbfffffffff3f7d9f7g11/9ffdbfffffffff77g1",
  "0/7f7g15/777fff7g11/767fffffffff777fff7fffff7f7fff77g17/6ffff7fff5ff5dfffffffff7f4fdff",
  "ceffffdfffff66g23/7f7f77ff5fffffdfffcf7f75g11/dff5ff46fff76efff7fffffffff7f7g12/bff7ff",
  "fffbg11/bfffffffbg15/3g11/7fffffbffbfffff7g11/7dg11/4fffffefffffffff77ffff7g11/777ffff",
  "fffff777g15/7dffffffcg10/7ffff7f6g123/7g19/eg13/7f7f6g15/7fffffff5f7f7fdf7f7fffdffffff",
  "fffefffffeg131/efffffff7f7g11/bfff3g13/bfffffffff3fffefbfffbfffffefffffff3g10/"]

/-- Packed bitset 29 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask29 : Nat := sunMask% [
  "fbff5g14/bffdg56/bg17/bg14/dg17/cfffffdg23/eg36/eg17/eg112/dg41/bg62/7g77/7ff3g11/bfff",
  "ffbbg115/bg83/7g131/bfffbg22/bg20/bffbbg25/bffbg17/bbg34/bg17/afffffeg29/bg17/bfffffff",
  "f7ff5g14/dg65/7ffffffffdg12/7g235/bffeg23/baffffeg26/3fffbf7fffefbffbbfbffaffffff6g52/",
  "bg41/bg17/dg42/eg34/dff7g11/dffdg42/7g41/7g22/eg164/bg35/7fffffbg20/7g18/eg10/7g54/eg1",
  "7/6g161/eg25/7fffff7g15/efffffeg157/bg29/bfffbfffffefffffffbg10/"]

/-- Packed bitset 30 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask30 : Nat := sunMask% [
  "fbffdg14/bg49/bfffbffffffff5g26/dffdg17/ceg28/eg20/dg15/cg16/ceg111/bdg40/bbdffffbg128",
  "/7fff7g139/bfbg23/7g17/bg27/7f7fffffffff7fffffbg128/dbg22/bffffffeg16/bg58/bg23/7bg16/",
  "bafffffeg22/3g33/bffdffffffff5fffdf9fffdg15/bfffffbfdfffffffffbg11/bg15/7fffffbffdg11/",
  "57g37/7f3fffffbfffbff3ffffbf3g13/bg13/7g17/337fffbdg23/bffffbg18/ag22/bffffffdg22/bg15",
  "/7fff7fbffeg12/eg11/af7ffeg20/bfffff7fffff7fffefbfffbg11/6g33/bg23/bg36/bg11/1g34/7fff",
  "7g41/7f7fdg63/7g35/7f7fff77g22/7g123/7f7g21/bg11/bg23/3g11/7g39/4fffffeg10/7g17/77g53/",
  "6g123/7g33/7fff6g25/7f7fffffffffdg15/eg197/eg18/"]

/-- Packed bitset 31 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask31 : Nat := sunMask% [
  "fbg15/7fbg17/7g11/3g23/3fff7f3g17/3fff7g10/dg17/cfffffdg23/eg36/eg16/eeg112/dg30/7g10/",
  "beg11/7g37/5ff6g86/7ff7bg17/bg115/bg71/7g11/7g131/bfffbg22/bg20/bffbg20/bg26/bbg34/bg1",
  "7/ag35/bg17/bg11/dg12/7g41/7g34/dg11/7g137/9g23/ag29/dg17/ag20/7fff7fbffeg23/baf7ffe7g",
  "19/bfffff3fffbf7fffefbffbbfbffaffffff6g52/3g41/9g11/3fffffdg32/7g44/dff7g57/7g41/7g151",
  "/7g14/bg20/bg23/3g11/7fffffbffbfffff7g24/6fffffeg10/7g17/77g35/eg10/7ffffff6g157/7fffe",
  "g25/7g11/dg15/eg131/eg25/3g23/7fffffbfffbfffffefffffff3g10/"]

/-- Packed bitset 32 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask32 : Nat := sunMask% [
  "fbg17/bg89/dffdg17/cg29/eg53/dg113/dg17/cg23/bg134/7g215/7g11/7g131/9ffdffffffffdg14/b",
  "g20/bffbg11/bg71/3g17/afffff7g11/eg47/dg89/dg11/5g38/7g11/bff3g20/bg62/bg23/ag11/ag17/",
  "dg26/dg11/5fffff9g32/effffffff7g11/bfffff7fffff7fffff9g80/3g29/bg11/1g38/7g23/7g17/7g2",
  "57/7g35/bg23/3g11/7fffffbg50/7g17/7g11/7g17/dg182/7g29/7g11/dg173/3g23/3g34/"]

/-- Packed bitset 33 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask33 : Nat := sunMask% [
  "fffffbf7fff7g11/bfffffbf7fff3f7fffffffffbf7g17/7g11/7fff3g11/bfffffbffffffdfffdg13/dff",
  "fcffffffeffffffcfff4fffff6eefffefdfffdg19/dffff7fffffeg16/66g108/9fffdg13/9fffaeffffff",
  "a6fff7afff06bfffaeffffff97ff5g19/9fffdfffffff57ff7fefffeeg10/bfffff77g22/73f6ff77g16/b",
  "g20/7ffb3g16/bbg114/bfffbbg12/bffffbeffffeaeff63ffffff37ffbbb7ff3fb7ff3g18/237ff336fff",
  "6eg12/2fffa2g112/bbg18/bfffffe6ff7fafff3a77ff7eaeffbe37ff7ffffffffefffff7ffff3fff3f6ff",
  "f7eg10/bfbffffabfffbbefff6effffffbfffaafffff2ffffef6fff6fffff2abfff77g23/3bfffbb6ffffe",
  "7fff3bafffaa6fff66dfffdf66fff6ffffffdeffdffffff6ffffff66ff5677ffeeeeffee5fff5ffffffffe",
  "g16/6fff6f57ff5fefffff6ffffeg220/bf6fffe7fffffffeffeeg10/73feffbaffffbaf7fff77fff3g14/",
  "efffa77ffff6ffffef7ff3bffffbaffffffbfff9feg12/effff3fffffa6ff7fe6ff5ffffffff7ff3f37ff1",
  "ffffffff7g23/7ff1fefffff2fff3fffffdf77ff77ffffff9fffbfffffffb7ff7f37ff3317ff3bffffff17",
  "ff1ffffffff7fffff7fff3ffff577fff5g11/bbbfff3fdfffdf6eg11/eg15/77ffff77fffeffeffef5fffd",
  "g14/efff77fffd76fffcfffffdfefffff7ffff7dfffdbf6ff7fffffff9fffcf8ffff3b6ff63ceffca9fff6",
  "aafff6g14/6fffffefffad7fffbffffffd7fffbffffeaafff6afffffff6ff66g10/bbfffff2f6fff3f7ff3",
  "3fffffff7fff6g19/7fff3g10/6effffbbfffffeffffffdffffbe6fff6fffffffefffa8ffffab7ffff96ff",
  "f2ffffffb7fff797g11/6g11/7ffffeg11/affffeaffff2fffffbf7fff7g10/bbg11/bf7ff13f7ff7ff7ff",
  "7g20/7fff3fffff3g10/bbffffbbfffff7ffffff77ff6effffffdeffcefffffffeffefdefffe57ff6ef6ff",
  "6e57ff5ffffffffeg11/7ff5fffffff77ffffffffeefffffeg108/bfffff67ff6g11/ef6fffffe7g10/3ff",
  "f2fe7g17/7fffff7ffffb7ff3fffffef7fff7fffffafffffff"]

/-- Packed bitset 34 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask34 : Nat := sunMask% [
  "g23/bfffffbg17/bf7g29/7fffbg11/bfffffbffffffdg28/effffffcg10/eg30/dg10/eg17/eg108/dg17",
  "/dffffefffffffefffffffffeffffbeg42/dg21/bg74/7ffbg17/bg120/bg17/beg22/bg36/eg17/effffb",
  "g220/bbg17/bfffffaffffffefffffffffbg35/bb6ffffeffffbbffffbaffffffdfffdg13/defffffffff6",
  "ffffffeeffdff7ffffeefffeg30/6fff7fdfffdfffffff6ffffeg253/efffaffffbbf7fff7g19/effff77f",
  "fff6ffffeffffbbffffbag30/7g11/efffdffffffff7ff7g41/dfffffff6g221/dfffdg13/dg12/effffce",
  "ffdfffff7eeg29/d7g10/dg10/eeffffeg23/bfffffag11/bfffffff7fff6g19/7g15/effffbbfffffeg25",
  "/efffecffffefffffffefffeg11/7g30/eg16/eeffff6g126/deg11/eg10/dfff7ffefffeg28/5g18/efff",
  "ffeg157/7g50/bfffffff"]

/-- Packed bitset 35 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask35 : Nat := sunMask% [
  "g108/dfffdg13/dg17/dfffcfffffefefffefdfffdg19/dg27/eg109/dfffdg13/dg12/effffffff2g13/d",
  "fff5g31/57ff7fffffeg11/bg32/6g41/7ffbg17/bg139/eg59/eg135/bg31/efff3ffffffffeffbfffff7",
  "ffffffffefffff7ffffffff3feg15/bg11/bg29/ef6fffefffffag35/bf6fffff7fffffffffbfffffffdff",
  "fdg13/dg17/6fff7g13/5fff5g25/6fffff5fff5fffffff7g225/bg14/eg20/bfffffbff7ffff7fff3g19/",
  "77ffff6ffffff7ff3fffffbg44/7ff5ffffffff7ff3g14/7g23/7ff1fffffff6fff3fffffdg31/77ff7ff7",
  "ff7fffffff7fff7g23/5f7g23/dfffdg31/7g12/effefdfffdg14/effff7fffdg11/dfffffff7g144/efff",
  "ff7ff3g32/7g20/bg37/dg29/dg29/eg17/eg131/deg11/effefdeffffd7fffff6ffffdg12/eg11/7g11/7",
  "ffffffffeg139/eg21/2fe7g23/7ffffffffbg11/7fffffafffffff"]

/-- Packed bitset 36 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask36 : Nat := sunMask% [
  "g108/dg17/dg17/cg179/dg30/effffeg53/5g54/6g178/bg42/7ffffb7g52/bg221/bfffffeg41/bg35/6",
  "fffff7fffffag11/dfffff6g11/dg17/6fffff7g41/6fffff5fffffefffff6g227/7g12/eg17/eg11/7g23",
  "/eg10/6g29/eg12/effff7ffffffeffffeg12/7g17/7g28/efffff6g113/dfffff6eg11/eg16/7fffff7g3",
  "0/eg22/eg18/6g16/9ffffffeffffceg10/bg18/7g22/dg11/ag42/7g11/7g65/6g11/eg17/7g11/7g65/7",
  "g41/7g274/bfffff67g16/6g24/7g17/7g22/7g17/"]

/-- Packed bitset 37 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask37 : Nat := sunMask% [
  "g108/dfffdg13/dg17/cfff5fffff7g31/dg27/7g109/9fffdg26/6ffffffff5g37/bfffdfffffff57ff7g",
  "50/6g41/7ffbg133/bg47/b7g29/7ffff7g239/bfffbg41/3fbfff7g25/bfffbf6fffff7fffffafffbf6ff",
  "f7fdfffdg13/dg17/6fff7g43/6fffff5fff5fefffff6g225/bg14/eg17/effffffffbff7g23/effff77ff",
  "ff6ffffff7ff3fffffbg37/e6ffffe6ff5ffffffff7g17/7g23/7ff5fffffff6fff7fffffdg25/b7ffff77",
  "ff7fbfffbg20/7fffff7ffffffff5f7g15/bfbfffbfdfffdg14/eg16/7g36/effff7fffdg11/dfefffff7g",
  "42/effdg26/6fffffefffff7g59/7fffff7ff7g32/7g281/efffffeg29/eg11/7g11/7g124/bg29/eg11/b",
  "fff3ff7g17/7fffff7ffffbfffbg11/7fffffbfffffff"]

/-- Packed bitset 38 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask38 : Nat := sunMask% [
  "dffdffffffff57fdffffffffdg12/7fdffffffffd7fdffffffff77fffffffdff5fffffd7ffff7ffdff5fff",
  "ff7ffdffffffffddffdfffffffddffffddffcfffffdffffffffdff4fffff6fefffffefffffefff6fefff7f",
  "ffffffdg23/dfffdg109/9ffbdg13/9fff8fffffff6fffffffffcg13/83g10/23f36fffffff3bf75feffff",
  "f47ff6f67g10/bfffdffffffffdffffbg41/2fff7fffffff65ffffffff5fefffff77ffff27ffffffffdg10",
  "9/bbf9ffffffffeffdffffffffeff7fff3g10/3ff5ffa3f5ffabffff3ff7ffffffff77f7fff7f5ff77g19/",
  "bg111/9fddfffffff45g10/9ffd1fa7ffffefff7fffffff8bffff03g10/33ffffdg11/67g10/35fdff9fff",
  "ffbffbffffffff6g14/73f6fffef6fff6f3fff2fbffbg23/3ffbfffbf6fffff6fffff2ff3ff6fff6fdffdd",
  "g13/dfffdfdffdffffffff7ffd7ffffdffffffff7g14/dg14/7fffff5fff5f7fffff5fffdffbfbffffffff",
  "6g17/6ff7ef77f76f3ff3affbfbff33g16/eg11/e7ffff63ff2fffffff6ff76ffffbffffffffcdfdffffff",
  "ffdffd9fefffffcdfdcffffffffbfbfffffffffbfbafedfdcffbffffdbfd9ffffdfffdff9ffbfbffcffbff",
  "b9fdffffffff75ffffb9ffbfffffff33f3ffeffdeffff32fefffff3bffff23f3fffff56ff9fbff73ffff67",
  "f5fff1ff3ff9f9fffff3ff9bfbffffffffcdg10/9ff75f27f3fff5ff5f3ffffff1fbff8bffff2bff3ff7f3",
  "fffff3g15/1ff1fffffff2fff1ffffddg10/5g14/33f3ff77ff7f3ff33fffffff33ffff33ff3fbff1fffff",
  "ffff3f51f77ffff75fffffbf9ffffffffdfffdg14/dg10/7fffff7g17/5fffff7fffff7dfdcf4dfffffffd",
  "dfeffdfffdffdf6dffff5g126/7f7g11/73ff3fffff7f77ffffffffbf3fffffffffbffaffffffff3g17/3f",
  "fag244/5fffdffcg11/eg10/5fff7f7fff7g23/7f5dffffffff5ffeffdg140/efffff7fe7f7ffffffff3ff",
  "f2fe3fbffffffffbbfbbf23f36ff3f7ffbbffbfeffffff3ff7ff3fbff2ff32f"]

/-- Packed bitset 39 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask39 : Nat := sunMask% [
  "g108/dfffdg13/dfffcg17/efffffefefffffeg11/eg11/dg137/dfffdg13/dfffeg17/cg13/cg42/7g92/",
  "7g134/bg22/effffff3g41/7g143/bg26/bfffffffeg12/bg70/7g15/3fffffff6fff6fffffag35/bf6fff",
  "ff7g17/dfffdg13/dfffdfdg11/7fff7g13/7g29/7fffff5fff5fffffff7g137/dfff9g37/eg15/dg11/9f",
  "ffffffeffffffbg10/77fffffbg20/efffffbfffffff7g18/bffff73ffff6ffffff3ff3ffbg10/dg27/5g1",
  "1/5g13/cg39/1fffffff6fff3fffffdg26/3ffff77ff7g38/3ffdf7g12/bg10/dfffdg31/7g29/7g15/dg1",
  "1/dfffffff7g126/7g14/3ff3fffff7ff7ffffffffbg23/3g17/bffbg278/7g29/7g11/7g155/7g16/e3g2",
  "3/7fffffbg17/3g10/"]

/-- Packed bitset 40 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask40 : Nat := sunMask% [
  "g37/7g11/7g11/7g17/7g28/ddffdg13/ddffeg23/efeg17/eg11/dg23/dg113/9fffdg13/9fffcg31/eg1",
  "1/27ffeg41/dffffffffdg59/5g32/dg157/eg24/7g10/7g132/dffdffffffffdg14/bg19/afffffeg11/b",
  "g35/9fffffbg11/eg15/3fffffffefffffffffefbg35/eg23/dfffdg13/dg17/7g17/7g29/7fffffdfffdf",
  "ffffff5fffdg50/bffff7g65/eg51/afefffcfffffffdfffdg11/9fffffffcfffffbdg10/75ffffb9g16/e",
  "g11/efffff7fffff23ffffffff6fffffff77ffffeg23/dg11/eg15/7g31/2fff7g29/9fffffff3fff1g37/",
  "77g22/73g17/7ffff7g23/dfffdg14/dg16/7g29/7dfffffdffffffffdffffffffdffdfffffff5g126/7g2",
  "3/7g11/bg23/3g17/bg281/7g29/7g11/dg172/e3g10/bbg11/3g34/"]

/-- Packed bitset 41 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask41 : Nat := sunMask% [
  "g108/dfffdg13/dfffeg17/4fffff6g31/dg137/dfffdg49/cg23/7fff5fffffff5fff7feg11/bfffdg55/",
  "eg21/5feg11/ag167/bfffffbfffff3g23/7g239/bg27/3g13/bfff3fbg35/eg11/ag11/dfffdg13/dfffd",
  "fdg15/7g43/7fffff5fff5fffffff7g125/dg11/dfff9fefffffcfffcg23/ag29/9fffffffefffffbg21/b",
  "fffffff3fffffefffffffffafffffffbfffff6g17/7fffff6g23/dg11/dg15/5f6fffffffff5g13/cfffff",
  "6g33/1fffffff6fff3g31/3fffff7fff7fbfffbfffffffbfffff7fff3g19/7g23/dfffdg25/7fffff7g23/",
  "7g21/dg11/dfefffff7g141/3g11/7g23/ag281/cg11/eg203/efffffffeg11/bfff3g13/bfffbg19/efff",
  "ffffff7g13/"]

/-- Packed bitset 42 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask42 : Nat := sunMask% [
  "g108/dfffdfffffffdfffffffffeg17/cfffffeg19/eg11/dg137/dffbdg49/eg11/6fffefffffff7fffdf",
  "eg23/bfffdg13/bg41/eg11/6g146/bg20/eff7g23/7ffafffff3ff7ffffffff7ff7ffffffff7g134/ddff",
  "fffffcg41/eg17/dg35/bffbffffffffeg15/bfffffeg11/efbffbg32/efffffeg17/dfffdg13/dfffdg13",
  "/7ffffffffdffffffff7g29/7fffffdfffdfffffff7ffffffffbffffffff7g23/7g17/3g65/cg23/cfffcg",
  "25/efffcfffffffdg15/9fffffffefffffbffdffffffff7g20/bffeg17/3fffffefffffffffefffffff7ff",
  "fffeffdg20/dg11/cg27/dg13/efffffeg33/9fffffff7fffbg34/3ff7g17/3fffff3g23/7g23/dg35/7g3",
  "3/ef5fffffffffdfefffffffffdfffffff7g140/7g11/7g11/bg306/eg214/7g26/bffbg11/7ffffffffeg",
  "23/"]

/-- Packed bitset 43 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask43 : Nat := sunMask% [
  "eeffffefaaffffffff9f88ff8f8fff8e89ffffbfff8e8fffff89ff9f99ffbf99ff8ffaff9fbfffffffffcf",
  "cfff8e88ff8f88ffafeaff444df4g12/5f5df5f65cf4666ff6f77ff7445ff44f4df4555df5444cf4ffffff",
  "4f6ff6ffffff444ff44c4ef4cddcfc6f6ff60cfff66efff7ffffff1cfff40cfff40efff4fffff70cfff48f",
  "fff41ffff50cfffffefffc2ffff6ffffff4cfff40cfff58dfffcbffffe647cf4667ef6g12/75fdf56e7ef4",
  "f77ff7647ff4ffffff757df5647ff5g18/647ff46c7cf4ffffffeffffe4c4df4777ff7ffffff555df5444e",
  "f4464cf4ff7ff7444ff44f6df4555df55f5df5f6fff44f6ff6g12/4c4cf4c54cfc6f6ef6g108/260ff4663",
  "ff6ffffffb40ff4262ff6260ff4f77ff7f51ff7af8ffc351ff5f40ff4effff46f6ff6ffffff644ff42c0ff",
  "fa50ffc2f6ff6143cff772af7ffffff1418ff1408f41618f6f7fff7940ff45f89ff1559f5d44cf4ffffff7",
  "f6fffffffff544fff9c88fc9508fc3f6bfff62ef6f62g10/62ff6f62af6feaafef73bf7f62ff6ff2bf6ff3",
  "bf7f73ff7f6faf6ff3ff6fffffff66ff7fe2af6f72afefffaf6266eff6e6affffffff366eff6efeff26faf",
  "ffffffffe6fff3f7bff377bff266affe6ffff2fefffffffff66ffff6fefffa76aff2ffaff0c0cf4763af6f",
  "fffff1418f4f408f4a608f4f73bf7240ff44f09fc1599f58c88fc86faff2f2ff6fffffff44ff41df9f58d4",
  "8ff2f6bf7f51df5feaafefffffff448f4f428f4ff08f4f73bf7ffffffff2bf6fd99fdff08f5f6faf6ff2ff",
  "6fffffff44ff6fca8fcf508fcff6af6262ef6672af6ffffff373bf7262af6676ef6f7fbf7aeaffe2ffff6f",
  "fffff276af6a6faf62f6ff6ffffff666ff62e2af6e7fefe2f6af6ffffff7eaaf6fffffffcccfeffffff0e0",
  "af6ff3bf70d0fff0f8ff61d19f7ffffff8ffafe0f3ff6ffffff4dcff60c08f68f08fe2f6af6672eff6e2bf",
  "ffffffffeaaffeeaefff62affff3bff662fffff2bfff7fbff66fafff6feg14/666fff6e6affe72aff6f6ag",
  "110/84fcf4e6faf6ffffffbefaf684f8f48ffaf4f7fbf7a6fff7cff9ff95f9f59df9f586faf6bffff6ffff",
  "ffdffffc8efcf4e7fafebffbf744ccf466eefeffffff5fccf644ccf45fccf4ffffff56cffc4fcdf45ffdf7",
  "44fcfcffffff6ffff6ffffff44cff44eccf4c5cefd6feefe1f0cf66f2af6ffffff5f2af60f08f6ffffffff",
  "3bf70f1ff61fc9f61f19f74f08f68ffaf60f2ff6ffffff5f5fff4f4cf7cf4dfe2f6af6f40ef4f62bf6ffff",
  "fff40af4f40af4ff8afcf73bf7f40ff4ff0bf4f55ffff40ef4fffef4fffff6fffffffeeffffc0af6fffafc",
  "ff6ef6040cf4f62af6ffffffdf08f44408f40609f4f7fbf7155ff50f0ff6351ff5040ff4ffffff0f2ffeff",
  "ffff444ff48c28f4ffffff2feaf6fffffff62af6fffffff40bf4f62af6f608f4ffffffff4ff4ff09f4f559",
  "f5f418f4f6fbf4ff6ff6ffffffff4ff4fc48f6f508feff6af6967cf4f62affffffff1728fcf638fc1628f5",
  "f73bf7172ff49ff9f41f39f51628f4g18/566ff43f28f4f728fc3f6ag110/"]

/-- Packed bitset 44 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask44 : Nat := sunMask% [
  "g24/dffffffeg10/dg41/dg11/dfffffefffff6g17/7ffffffefffffeg10/57ffff5g41/efffffefffffeg",
  "113/77ffffeeg17/7g16/77g46/7g17/efffff7g11/7fffff47g16/d7ffff4g47/dg119/6fffffeeg16/6e",
  "fffffeg16/eg36/effff6fffffeg36/7g11/7fffff7g41/6g130/e6g22/eefffffeg53/6g10/eg11/6eg29",
  "/efffff7ffff77ffffeg18/6g17/7ffff7g11/eg227/7eg40/6g41/6g11/eg11/eg60/7g28/eg227/eeg23",
  "/7g17/7g40/dg11/cg29/7fffff4g17/5fffff5g35/5fffff6fffffcfffffeg113/e6fffff6g17/7fffffe",
  "g10/d7ffffcg35/d6ffffeg11/eg114/7fffffeg17/eg11/7g178/"]

/-- Packed bitset 45 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask45 : Nat := sunMask% [
  "g324/7fffffeg101/efffff7g209/6fffffeeg23/eg58/7g54/7g47/7g130/e7g29/eg53/7g10/eg11/7eg",
  "35/7g52/7g239/7eg40/eg41/6g23/eg89/eg228/eg323/efffff6g77/7g131/7fffffeg29/7g178/"]

/-- Packed bitset 46 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask46 : Nat := sunMask% [
  "g108/6g17/7g23/77g172/77ffffeg35/77g64/efffff7g17/eg18/7g172/6fffffeeg16/eeg22/eg41/7g",
  "233/e7g22/eeg70/eg11/7eg40/7g47/7g239/7eg82/7g23/eg89/eg228/eg41/7g281/6fffff6g35/7g17",
  "3/7fffffeg17/eg11/7g178/"]

/-- Packed bitset 47 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask47 : Nat := sunMask% [
  "g330/eeg100/efffff7g11/7g29/7g167/7g89/7g102/eg130/e7g83/6g10/eg12/eg35/7ffff7g47/7g23",
  "9/7eg40/7g41/6g23/eg89/eg227/eeg124/7g29/7g41/6fffffeg120/7fffff7g77/7g131/7fffffeg29/",
  "7g178/"]

/-- Packed bitset 48 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask48 : Nat := sunMask% [
  "g330/eeg82/7g17/efffff7g35/dfffffcg47/dg119/7g89/7g102/eg130/e6g83/6g10/eg101/7g239/7e",
  "g82/7g23/eg60/7g28/eg227/eeg94/dg29/7g23/5fffffdg35/7fffff7g11/eg114/7fffff7g77/7g137/",
  "eg29/7g178/"]

/-- Packed bitset 49 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask49 : Nat := sunMask% [
  "ffffffefefffffffffdfdcffdf9fffcf89ffffffffefffffffa9g17/ag14/cfffffdf99ffff9fffeffaff5",
  "f4df4g12/5f5df5feddfc7f6ffff7ffff5ffff4dfcffcg20/7ff6ffffff5f4ff45f5ff5ffffffff7ff6fff",
  "ffeeg16/e8ffffc8ffffdffffff8fffff8ffffcg30/cffffc9fffffaffffcbffffe66fcfc667eg14/77fdf",
  "57f7efff7fff76f7ff4g38/7ff77f7df5ffffffeffffe4eeff6777g15/4f6ef4466cf5fffff7cffffccf6d",
  "f6g13/7fff5ffeff6g18/efeefeff7ef6g108/7f6ff5g14/dff5772fff3ffff5ffffffff1fffbfaffdg17/",
  "5g14/4ff53f1fffbf8ffdbf7ff7g19/edfffdfdffe9f9fffffffff9f9ffcdf9g33/dfffff9f9ffdbfdffcb",
  "g113/67feff6f6fffffffff777fff6ffeff67fag14/bffbg32/6fffff7fffffafeafffffeff4f5cff7f7ff",
  "6ffffff5f5efffff8f6aff8f7ffbbf7ff1fffcf99feg15/ag16/5fff1ff9f7afdcffef7bg224/7ffff7fff",
  "ffffefefeffffff6ffaf7fffbf7eg10/7g23/effffff6ffff67ffbfffffafefffffffffeffef6g11/eefff",
  "ffffff76g17/6g16/7g24/7fffefefffef7eg110/c6fcffe6g11/effff8effff8ffafff7fbffafffffcff9",
  "g15/6fag20/bffdffeffaffbffbffe6eef6g14/eeffd7ddf5dffcf5ffffffffdffccfcdf4g23/6g14/ddfd",
  "efcefdffffff7f7ef66f7ef6ffffff7f7ef62f3ef6ffffffffbbf72f3ff6bffbf6g15/af6ff3ff6ffffff7",
  "f7fff7f7ff7effffeaffafef6cff4f66ff6fffffffe4ef4fecafeff8affffbbfffffff4ff0bf4g15/ef4ff",
  "fffeffffffffefffff5ff7fffffcff7ef6f64ff5f66ff6ffffffff4df4fe0dfff609f5f7fbf7ff5ff7ff5f",
  "f7g20/2ffeffffffff6ff6ff39g13/6ffffffff6ef6ffffffff4fffff6ef6ffccfdffffffff5ff4ff4df4g",
  "17/cff6g17/7ff7ffeefeff7ef6defefcf6feffffffff5f7efcff3afc173bf5f7bbf79fbffc9ffbf4g30/5",
  "f7ff4ffbbf7ffaffcg114/"]

/-- Packed bitset 50 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask50 : Nat := sunMask% [
  "g18/dfffffdg25/bg33/dg25/7ff6g12/df7ff5feg16/dffff4dfeffdg20/7g29/7ff6g108/77ffffeeg16",
  "/77g16/7ffff7g38/7fff7ffff7g12/eeeffe77g16/6feg15/efffffeffffeg44/effffffffeg108/7f6g2",
  "0/777ag23/ag20/7g14/6g45/dg17/dffffcg36/dg131/67ffff6f7fffffffff7f7fff6g59/7g11/efefff",
  "ffffff6fffff7ffffeg36/cffffeg36/7ffff7ffffffeg227/7g46/7g36/7g23/ef7g41/7g16/7g28/efff",
  "ffff7g220/eeffeg29/dg11/dffeff4g44/eg118/7fff7f77ffeffffffff7ff7ffeg11/bffffffff4ff2ff",
  "6g17/6g14/eg17/7ff6f6effff67ffeffffffff7ff5ffag14/7fffff7ff7ff7g20/6g11/6ffeg17/7g115/",
  "eg10/5f7fffffbffffffffdf7bfffdffffcg38/7ffeffffffffeg117/"]

/-- Packed bitset 51 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask51 : Nat := sunMask% [
  "g108/dg17/df7ffffeg16/dffff4dffffdg20/7fffffffffdf7ffeg14/7ff6g145/7fff7fffff7g38/7fff",
  "ff7g21/777g15/efeg14/7g54/effffefffffeg133/76g21/bfbg35/6g17/7ff7g47/cg53/cg120/6f6fff",
  "ffffff7f7g27/bg35/6fffff7fffffag11/dfffff7ffff6ffffffdg22/7ffffffcffffeg36/7ffff7effff",
  "feg227/7ffff7g29/7g11/7g23/effffff6ffffe7g10/eg12/ef6g11/eg29/7g16/7g24/7fffffffffef7g",
  "239/efffdfffffdffffdg11/ccg52/dg14/7ff6ffffffff7fffff3g26/6g20/bg11/7fffff7ff7fffffeg1",
  "4/effeg14/eg20/cffbffdg17/cg14/eg14/cfffffefffffff66ff6ffffffffeffffe6g14/7fffff7ff7g2",
  "3/2ffeffffffff6ffeff7g14/6g115/6g10/5fffffff3ffffffffdf7bff79ffffcdffff4g30/5f7ffeffbf",
  "f7ffbffcg114/"]

/-- Packed bitset 52 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask52 : Nat := sunMask% [
  "g108/7ffff4g42/dffffcg23/6g29/6fffffeg18/dg10/dg12/dffffdg30/dffffeg11/dfffffe77ffffee",
  "g16/77g16/6ffff6g41/77ffff7ffffffeffffeeffffe7g17/5g17/cffffceffffeg23/eg29/eg108/7fff",
  "fdg18/7g10/dg35/7g17/7g11/dfffff7g47/dg53/dg114/efffff6g11/7fffffeg59/7g29/7g11/5g22/7",
  "ffffffcffffeg36/7ffff7ffffffeg227/7ffff7g41/7g36/7g23/eg60/7g256/e7fff6g19/7g27/7g59/6",
  "g12/7fffff6g17/6g10/6g23/6ffffff7fffff7ffff7ffffffeffffeg109/7fffff7fff7g29/7fffff7fff",
  "ff7g35/7g17/7g115/eg29/7fffffffffeg36/7ffffeg126/"]

/-- Packed bitset 53 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask53 : Nat := sunMask% [
  "g108/dfcffcg20/dffc7g11/5ffff4dfdffdg30/5ffff4g17/6g24/dffffddffffdffffffdfffffdffffdg",
  "30/cg24/efffcg31/7g51/7g18/dfeffeg18/5ffff45ffff5ffffffcffffcdffff7g23/6g29/6g138/7fff",
  "f7g71/7g20/dfffffdffeffdg11/9ffdff9g41/bfffffdffdg132/77ffff7fffff77g52/6fffff7g19/dg1",
  "5/5fdffffffff6g14/dfffdfdg35/dfff7ffff7ffdfffeg251/7ffff7ffffffeg10/7g30/7ffff77g84/7g",
  "34/eg150/7g72/effeg18/d7dff5fffff5ffffffffdfffffdff5g44/dffdg24/7fffffffbg15/eg10/7g23",
  "/6ffffff7fffff7ffff7ffffffeffffeg109/edffdg14/dg10/7bffff7ffffffdfffffdg26/effffffffef",
  "f7ffbg14/6g108/defffcg12/5fffffffbffe77fff5f7ffffdffffcdffff5g30/5ffff6ffffffffbg117/"]

/-- Packed bitset 54 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask54 : Nat := sunMask% [
  "g330/66fffeg72/effff67ffff7g12/effffe7g11/7g16/dg12/5g47/dffffcfffffeg108/7ffffd7ffff7",
  "g23/5g35/7g17/77g18/eg83/eg29/7g59/7g40/e6g29/7g35/6g16/e6ffffefffffeg12/eg29/7fffff7g",
  "10/dg18/6ffffeg12/6g10/cfffffeg227/7efff7g23/7g12/5g23/4ffff7ffffffdfffff6efff7ffffffe",
  "g11/eg83/6fffffefffffeg221/66fff6g78/57g10/dg16/66ffff6ffffff7g22/7ffffff5g23/cffff6ff",
  "ffff7fffff6ffff7ffffffeffffeg109/7fffdf7fff7g29/7ffffffdg35/d7fff7fffff7g11/7g109/7fff",
  "ffeg23/7fffff7g46/7ffff6g126/"]

/-- Packed bitset 55 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask55 : Nat := sunMask% [
  "g330/eeg82/7g17/efffff7g11/7g29/5g47/dg119/7g89/7g102/eg130/e7g29/7g35/6g17/6g10/eg12/",
  "eg83/7g244/7eg40/7g41/6g11/eg11/eg89/eg227/eeg82/5g11/dg59/dg41/eg11/eg114/7fffff7g40/",
  "dg35/d7g131/7fffffeg23/7fffff7g178/"]

/-- Packed bitset 56 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask56 : Nat := sunMask% [
  "g330/eeg76/effff67ffff7g12/effffe7g11/7g29/dg47/dffffcfffffeg108/7ffffdg29/5g35/7g17/7",
  "g234/e6g29/7g35/eg16/e6g10/eg59/dg53/eg227/7ffff7g23/7g12/7g41/6eg22/eg95/eg221/66fff6",
  "g78/5g11/dg16/6g12/7g29/5g28/6ffffff7fffff6ffff7ffffffeffffeg109/7fffff7fff7g29/7fffff",
  "fdg35/d7fff7g17/7g115/eg23/7fffff7g51/6g126/"]

/-- Packed bitset 57 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask57 : Nat := sunMask% [
  "g330/eeg76/efffff7g17/efffff7g11/7g29/dg47/dg119/7fffff7g83/7g233/e7g29/7g35/eg16/e6g1",
  "0/eg12/eg70/eg12/6g16/eg227/7eg40/7g23/6g17/6eg10/eg11/eg83/6fffffefffffeg221/66g82/77",
  "g10/dg228/7fffff7g40/dg35/d7g137/eg23/7fffff7g178/"]

/-- Packed bitset 58 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask58 : Nat := sunMask% [
  "g330/66g76/effff7g18/eg17/7g82/dg114/7g70/7g17/7g234/e6g29/7g52/eeg124/eg227/7ffff7g36",
  "/7g23/7ffff7g36/eg95/eg221/67fff7g78/57g94/dg144/7fffdf7g33/7ffffffdg35/d7fff7g133/eg2",
  "9/7g46/7ffff7g126/"]

/-- Packed bitset 59 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask59 : Nat := sunMask% [
  "g108/55fff4g23/47ffff7g11/47ffff7g18/7ffff6ffffff54fff4g17/e5ffffeeg11/dg10/5fffff5fff",
  "fff4ffff4dffff5g18/7ffff6ffffff4fffff6g10/dfffffef6fffef6g21/5fffffff7fff7fffff4g13/dg",
  "23/7fff7fffff7g12/ddcffcg20/dff45fdff5fffff7cfdffcdffffdg23/7g12/6feff7fdfffdeffffeg10",
  "8/7ffff7g24/7ffff7g11/7g14/bffffffff77ffff7g11/7ffbg16/cffffffag10/ddffffddffcffdg11/9",
  "ffdffdg10/ccffcffffffffeg16/ebffffffffdg115/effff6eefffffffff77fffffeffff77g16/7g17/ef",
  "ffff7g11/66ffffefefffffffffefffffffcff6g12/dfdffffffff6fffff7fffff7ffdff6dfdfffffffffc",
  "fcffecfffffffeff6ffffffffcffefffff7ffffffeffffffddffffeeg10/7dffff4g36/cffff6ffffffeg1",
  "0/6cffffeeg16/eeff677bff7g13/6bffe77fff7f7g10/7g11/efefffe6fff6ffeffeffffffeefffe7fbff",
  "7ffffffeffffeffffff7ffff7fffffffddfffffffff7fbff7ffbfff5f9fff5fdff7g18/dfbfffffffffcdc",
  "fff6eag21/6feg51/eg29/6g11/eg119/e6g17/4g11/7g10/dg11/ddffffeg24/eg16/77eff6g19/6dffff",
  "ffff7ffffffffdfffffdff7ffffffcefffeg18/47cfff6feg17/dff67faff6ffffff5fffffff9g11/bff75",
  "f9ff75ffff7ffffffff9ffeffffff5faff6ffffff7fdfff7feff7g11/eg108/d5fff5f7fff7ffffffdg18/",
  "7fff7dffff5dffff7ffffffdffffdffffffdg11/d5fff5fffff7g120/defffdf6bg17/bffed7fffff7bff7",
  "dffffcfffff5fffffffeaffcg18/56eff4g126/"]

/-- Packed bitset 60 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask60 : Nat := sunMask% [
  "g216/7ffffeg29/5ffffff5ffff5dffffdg23/6ffffffdfffff7g10/dfffffef6fffeg41/7g41/7fffff7g",
  "17/eg29/dffffffdffffddffffdg47/dfffffeg108/7g34/7g35/7g17/7g65/dg43/efffffffffdg115/eg",
  "16/7g12/7g16/7g35/66g40/dg29/dg53/eg256/7g12/7g41/7eg118/eg221/77fff6g29/7g77/6g12/5g2",
  "2/75fffff5g28/6ffffff7fffff7ffff7g11/eg109/7fffdg12/dg22/7fffff7g36/d7fff7g127/eg29/7f",
  "ffff7g46/7ffff6g126/"]

/-- Packed bitset 61 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask61 : Nat := sunMask% [
  "g325/eg35/7g23/dg48/cg23/dg17/dg233/bg46/cg17/ddffffddg17/dfffffdg10/cg29/eg125/eg17/7",
  "fffffefffff7g78/dg17/dg23/dfffffdg11/dg23/dg328/eg257/dg11/7g23/dg29/eg150/9g35/9g23/d",
  "g166/7g179/eg24/bffff7fffff7bg22/eag153/"]

/-- Packed bitset 62 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask62 : Nat := sunMask% [
  "g221/eg29/5g17/dg47/dfffffefffffff6g21/7g59/7fffff7g41/dfffffdg65/dg149/7g35/7g17/7g83",
  "/cg35/dg115/eg29/7g53/eg243/efffff7g23/7g53/eg29/7g23/7g55/eg269/7g53/eg17/7fff7g79/7g",
  "27/6fffff6g29/7g23/eg29/7g11/eg109/7fff5f7g29/7fff7g43/7fff5fffff7g121/efffffeg29/7g23",
  "/eg27/6g126/"]

/-- Packed bitset 63 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask63 : Nat := sunMask% [
  "g325/eg35/7g23/dg23/7g347/dg17/dfffffdg35/dg155/eg23/eg59/eg131/dg17/7fffff7g59/6fffff",
  "eg41/6fffff7fffff7g155/dg263/5g35/dg29/eg557/eg35/7g23/eg23/6g130/"]

/-- Packed bitset 64 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask64 : Nat := sunMask% [
  "g108/10048f444fff048c0f10142f88140fffffff00860f1f1c2f11559f111f1f8c8c8f88042f445c4fcfc",
  "cef4f444fffffff89ff8f6626g110/10288f6f6eff00880g13/00088f010a0fffffff9f1fbf000f0f8c888",
  "f222bafffffff445c4f3ffbff480c4f00180f773b3f1f00cfffffff1488ff1000ffdf111f0000cf04060f0",
  "f082f19119f000f0f8c8a8fffffff00008fccccef0f404f6a22af22322f6f322g109/3b2affffffff3bbbf",
  "f3f33ffff76ff3bf2ff7ff6ffff3bff3b33ffbb2fffbfaeff3bf2ff7f6eff7f66ffbf62ffffffff3b3ffff",
  "f2fff1508af44ce6f0488ff14180ff51a0f263aaf8c0f4f0f086ff5199f240f0f8c88ff0c08ff04080f464",
  "c4fffffffcc880f2f180f662a2f10808fffffff00884f58800f80900fc6c4cf01c20f0ff82fbbbbbf0f8f0",
  "fffffff01800fffffff4fc44f4fc44f48900f00900f76aa2f9cfa9f446f7f08aa1f11331f88321f40229ff",
  "fffff1f2f3f113bdf002f1fddffdfffffff11379ffceedf0f62ff49f23f04f21f66767f5f44df4f544f6fd",
  "f4f5f444fcf544f6f66ff4ff64f5f4c6f5f55ff4fcfffdfddffff454fffc44f6f644f4f446f4f444f4f544",
  "f6f6ffff8489fcccfdf009a1f15191fa23aff1f4c9f000a1f9fa8bfffffff000f1f8d889f0029ff00291ff",
  "44c5f1f4f5fc88cbfffffff662a3f3222af44444f00882fffffff80100f444ccf00a20fffffff11119f405",
  "f0f8c888f00000f00010f4444ff0f404f48001f0094ff66a22f14f88f5f7d5f00b80ff0380f803fff023a8",
  "f003a0f8fb8af31399f003f1fffffff8fba0ffa398f457cff4f78ff48b80fc0380f6f3a2f50f0af4f444fc",
  "8f88f7aa3fff0100f40008f44464fffffff51119f420f0fcc8f8f40400ff0000f4444cf4f4f4f48000fd89",
  "8af6e222ff9119f75555fff991fb1f11ff1711f31519f31131fbf99bffbf99f311f3fbd999fb1311f33111",
  "ff5555f3f715f79111fbb999f77373f5f5fcf46d4cf44dccf54dfdfc574cfffffff7677ef4f5eff7777ff6",
  "67fefccdccf445cef4454cf5d55df4f54cffcf5cf4474ff7777ff3222af44444f18880fffffff80140f800",
  "08f02820f0f082f11119fffffff8c8a8f54444f00102f4454cfff404f4f800f6c564f66222fffffff6e666",
  "f26fa2f10202f80102f1519ff11533f8fffaf1111bf002faf8c98af10082f158f2fffffff1f517f5b11ff0",
  "0502feeaaafd88c8fcccfcf88888f98f88faabaafa8888f999f9f8f89af99999f9fff8f8d8c8f88888ffff",
  "ffffccccf8fc9fff8888f8f9c8feeeeef1c0cff666e6f84f80f14c82fffffff04088f9cfa8f0f082f755dd",
  "f242fff8cf88fffffff04080f444c4f0f4fcf4c0c0fffffff662a2fff0f8ff4444fff8f0ff40f0ffffffff",
  "c008ff4830fff082ffd999ff44f0ffffffff4000fff222ff444fffffffffe6afff4110ff6226f18028f445",
  "64f0fca1f1ff20f8f122f15139f8002ff0f8a2f11539f0f0f0fac9a8f11131f00430f54f64f0f424f48020",
  "f0092ff67622f11008f455f4f019a0ff1000f81100fcd8c8f898e8f4f4f7f311f9f0f0f0f8d888f23222f0",
  "1000f454c4f0f4fcf49020ff1108f67222f"]

/-- Packed bitset 65 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask65 : Nat := sunMask% [
  "g108/10048f444fff008c0f10142f80140fffffff00060f1f1c2f11159f111f1f8c8c8f00042f44544fcfc",
  "cef0f444fffffff89ff8f6626g110/10288f6f6eff00880g13/00088f010a0fffffff1f1fbf000f0f8c888",
  "f222b2fffffff445c4f3f7bff48080f00180f773b3f1f008fffffff1088ff1000ff9f111f00008f00020f0",
  "f082f11119f000f0f8c8a8fffffff00000fccccef0f404f6a222f22322f6f322g109/3b22ffffffff3bbbf",
  "f3f33ffff76ff3bf2ff7ff6ffff3bff3b33ff3b2fffbfaaff3bf2ff7f66ff7f66ff3f62ffffffff3b3fff7",
  "f2fff1508af444e6f0488ff14180ff51a0f263aaf040f0f0f082ff5199f240f0f8c88ff0408ff04080f464",
  "c4fffffff4c080f2f180f662a2f10808fffffff00880f10800f80900f46c4cf01820f0ff82fbbbbbf0f8f0",
  "fffffff01800fffffff4fc44f4fc44f48900f00900f76a22f98fa9f446f7f00aa1f11331f80321f00229ff",
  "fffff1f2f3f11339f002f1fddffdfffffff11331ffceedf0f62ff49f23f00f21f66767f5f44df4f544f4fd",
  "f4f5f444fcf544f6f66ff4ff64f5f4c6f5f55ff4f4fffdfddffff454fff444f6f644f4f446f4f444f4f544",
  "f6f6f7ff0089fcccfdf009a1f11191fa23aff1f089f000a1f9fa8bfffffff000f1f8d889f0029ff00291ff",
  "44c5f1f4f5fc888bfffffff662a3f3222af44444f00882fffffff80100f4444cf00220fffffff11119f001",
  "f0f8c888f00000f00010f4444ff0f404f48001f0010ff66222f10f88f5f7d5f00b80ff0380f803fff023a8",
  "f003a0f8fb8af11399f003f1fffffff0f3a0ff2390f457cff0f78ff48380f00380f6f3a2f50f0af4f444fc",
  "8f88f7223ffd0100f40008f44464fffffff51119f420f0fcc8f8f40000ff0000f44444f4f4f4f48000fd89",
  "8af66222ff1119f75555fff991f31f11ff1311f31119f31131fbf99bffbf99f311f3fbd999f31311f33111",
  "ff5555f3f715f79111fbb999f77333f5f5fcf4654cf44dccf545fdfc574cfffffff7677ef4f5eff7777ff6",
  "67fefccdccf4454ef4454cf5555df4f54cffcf5cf4474ff7777ff3222af44444f10880fffffff80100f000",
  "08f02020f0f082f11119fffffff8c8a8f54444f00102f44544fff404f4f000f64564f66222fffffff66666",
  "f22fa2f10202f80102f1111ff11133f8fffaf1111bf002f2f8c98af10002f110f2fffffff1f517f5b113f0",
  "0102feeaaaf98888fcccfcf88888f98f88faabaaf88888f999f9f8f89af99999f9fff8f8d888f88888ffff",
  "ffffccccf8fc9fff8888f8f988feeeeef1408ff666e6f04f80f14082fffffff04088f9cfa8f0f082f755dd",
  "f242fff8cf88fffffff04080f444c4f0f4f4f4c080fffffff662a2fff0f8ff4444fff8f0ff40f0ffffffff",
  "4008ff4030fff082ffd999ff40f0ffffffff4000fff222ff444fffffffffe22fff4110ff6222f10028f445",
  "64f0f8a1f1ff20f8f122f11139f0002ff0f0a2f11139f0f0f0fac9a8f11131f00030f54f64f0f424f48020",
  "f0012ff67222f11008f455f4f019a0ff1000f81100f89888f898a8f4f4f7f311f9f0f0f0f8d888f23222f0",
  "1000f45444f0f4f4f49020ff1100f67222f"]

/-- Packed bitset 66 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask66 : Nat := sunMask% [
  "g108/dfddffffffffdefcffdefcffceddffffffff57c6ff7f7fffdfdfffffffffceccffff4g15/4f45g14/",
  "6f76g113/dffffeefffffdg15/6eeffffceg21/ecdg28/ddg14/9ffbffffffff9efaffffffffdf75ff5f60",
  "ff56efffffffff9f75ffffffff9ffbg26/7f77ffaefeg116/bffbffffffffbffbff7ff7ffff76ff3ff2g10",
  "/7fffbff3ffffffffbfeg23/66g16/7fffffdffffeeg10/effffffdffffefffffecfffffdfffffdg10/ecg",
  "10/eg18/dfffffdg117/bffbff666fffaffaff7777ffee77ff666ag10/6fffb7fbg21/7g10/6f7fff7ffff",
  "faefaff6ff6ffdfddff7f76ffffffffdfeeffff54ff6ff6fffff7ffff4fffdf55ffffffffdfddffffcg15/",
  "6f66ff5f55ffefdcff6f7fffffddffffffffcefeff577dffee7eff5f5cff76feffdg17/cffcfffefffff7g",
  "10/df5ffffffdffffffff6f7efffffbffeeeeff8ef8ffffffff8edcffceccffdefeffffffff9ffdg10/eaf",
  "ffecffffeg10/dffcffffddffffffffeffaffdff9ff7fffffcef8fffefcffffffff76faff56feffcffffff",
  "7g23/eg10/4ffcff7ffffffef8g11/dff6fe7ffeffcfffeefffff5dfff75dffffcefffffffff777fffffff",
  "feefffff75g23/5dfffedcff6f7g111/dfffff6ef6ffffffff7effffcff4ffffffff7effff6ffffffff7ff",
  "ffffffdefcfffefffffeg19/5ffeffefffff7g116/ee76ffaefafff676ffae76ffb77ffff7f7ffffffffb7",
  "73fffffffffefafffffffff7g12/7fffff77ffeeg12/dffffeeg10/efefffefefffec8ffffdg11/ddg10/c",
  "ffffecg17/efffffddffffddffffffffbfdfff766fff9effffdeefffffffff964fffdeffff1f5ffff75g10",
  "/eg11/6g10/5f4fff5f7fffffffff7g12/666fffffffffe6g10/eccfff6cfffff4fffffddg15/ecg23/7ff",
  "fffddffff76ffbfdbfff6feffffffff5ff6ff9f56ff3753ffd6c6ff1fcfff9ff3ffffffffbedffff75ffff",
  "6g10/5f56ffff57ffbedfffffffffbffbff67ffffaffbfff7f7ffeff7ffefefffffeg10/7g10/efebfff7e",
  "g15/efefff7ffffffffbff6ff3ff"]

/-- Packed bitset 67 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask67 : Nat := sunMask% [
  "g108/dg17/defffffeg58/dg162/6g76/bg29/7ffffff7g58/ag119/bg29/3g17/bg275/bfffff6g17/eff",
  "fff6g17/bg35/6fffff7fffffafffff6fffffdfffff7g11/dg71/5fffffefffff6g227/7g12/eg10/7ffff",
  "ff7ffffeffffff7g23/eg10/6fffff7g23/eg12/eg11/7g17/7g17/7g34/6g113/dfffff6eg11/eg22/6g3",
  "0/eg22/eg234/eg11/eg95/6g11/eg11/eg17/7g77/eg11/eg83/6g10/dg11/37fffff7ffff9g30/eg10/5",
  "g11/bg11/bfffff67g16/efffffeg18/7g17/7g22/7g17/"]

/-- Packed bitset 68 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask68 : Nat := sunMask% [
  "g108/dg17/deg41/eg40/eg144/6g29/efdg44/9ffbg29/afff6g22/dffbg32/aefeg116/bffbg23/eff3f",
  "fag14/bg11/bg26/eg236/bffbg26/6ffeg14/bg35/6fffff7fffffaffaff6fffffdffdg14/dffefffffcg",
  "32/dffdg20/6ffeff5ffdffefffff6g116/bg20/dffdffeefeffdeg25/afffefffffeg10/dffdfffffdfff",
  "fffffeg24/eg10/76faff76g35/eg10/6ffefffffffffefag11/dg15/efffffffdfff7g17/7g10/eefffff",
  "7g25/dfffefcff6g113/dg18/effffdffcffffffff7g23/dffdfffefffffeg19/dfffffeg147/7fffff7g2",
  "3/eg11/7g23/eg257/efefffeg29/eg71/7fbg27/efffff7fffff6g34/bffbg26/eg18/7g10/effbfff7g1",
  "6/efffff7ffffffffbffffffff"]

/-- Packed bitset 69 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask69 : Nat := sunMask% [
  "g110/dg23/dg15/7fffffffdg33/7fdg15/7g116/dg57/efdg29/dg14/bg25/7dffff7ffff7g10/bf7g45/",
  "bg119/bg25/7fff3g13/7g15/bg25/7g17/7g22/effffffdg17/dfffffdg10/edg29/dfffffdg117/bffbg",
  "14/777ffffeffff77fbg10/6fffb7g34/6f7fffffffffbffbff6ffeffffddg23/dff7g13/5fffffdg11/dd",
  "g28/5dffffddff6f7g238/efeffffffff7ffbffffffffeg41/6g14/bg27/eefffffddfff75g27/eefffff7",
  "g24/5dffffddff6f7g130/eg73/dg141/77fffbffefffffffff7g10/b7g13/ag22/7fffff7g143/eg10/77",
  "fffffffff3f7ffff77g33/7f6fffff7fffffffff7g24/e6g11/dg11/5fffffdg16/eg24/7fffffddffff7f",
  "ffbffbg14/7fffffff7eff37fbfff7g10/bg11/beg22/7f7fffff7fffbg119/"]

/-- Packed bitset 70 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask70 : Nat := sunMask% [
  "g150/7g59/7g116/dg27/6g29/efdg29/dg14/bffbffffffffbffag17/4fff7g10/bg44/7ffaefeg116/bf",
  "fbffffffffbffbff7ff7fffff7ffbff3g14/bg11/bg26/7g236/bffbffffffffaffag14/6ffeg14/bg35/e",
  "g11/affaff6ffffffffdg23/5ff6ff7fffff7g23/dg29/dffefffff6ffffffffdg11/efff7fdffffffff7f",
  "fcg29/cfffefffff7g19/dffffffff7ffffffffbffffffffeffefffffffffefeffeefeg29/ag38/eg24/ef",
  "cfffffffffefag39/eg10/6ffcfffffffffef8g11/dffffffffeffcfffefffffffdfffffdg15/7g10/eeg3",
  "1/dfffefcff6g131/7efffffff4g14/7g20/dfffeg25/5fffffeg128/bffffff6ffffbeffffb7fffff7f7f",
  "fffffffb7g11/eg11/7g19/7fffeg130/bg29/bg41/7g17/7g36/efcfff7g29/eg31/dg116/bffbfffffff",
  "fbffbfff7f7ffffffffeg29/effbfff7g16/eg14/bffffffff"]

/-- Packed bitset 71 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask71 : Nat := sunMask% [
  "g108/ddff9fffffff5dffff5cffafcfffaffffffffcffff7fffefffffff7fffbffeffafeeffefffffffcff",
  "fefffffdg13/eeg112/dffbg44/dffffffbfffffffaff6ag10/4ffefffffbff4effffeeffff7fffff9ffbd",
  "fffffff1cg19/3ff6g11/9ff1ffffffffcdfaefffffff4cf6cg13/6effff2ef6ff7g113/bbfbffffffff7f",
  "ffff7ffffffff6fffbf2g11/bffbbf3ffbbffffbg11/7ffeff7ff6ffbffbg20/bfffbg13/beffbffffffff",
  "effbfffffffbg11/aeffbfbeffffafffffffffbfeeg10/efffbfafffffefffbffdffdfffffffccfffffdff",
  "dfcff5cfeef6ef6ff7eg13/6g11/7g17/6ff6efffffff6cf4ff7effffbffbbfffffffeg15/bfeffebfffff",
  "ffbfffbfbffbg24/bfffffffaffbffefffffaffaffefffffdfffdg13/dfffdfcff4ff6ff6ff6ff7fffffce",
  "fffffff6fffffdffdffffffcg13/6ff6ff4fffcf6fffff6ffffff9fbbfffffff0cffff1dg10/7ffeff5eff",
  "ff9ff8bfffffff2ag10/bfffffccg10/9fffffcaffbfffffff6efffffffbbfffffffccg10/cffccfeefeff",
  "ccffcg17/affcf8afffffffdfff8fccfcfffffffffdff9feaffffeeffff9dffdfffffff1dfffff8ffdfcff",
  "ffffafaff4effcf9ffaefffffff3bg14/cffeffcf4dfcff4ff8fffffffff8f8ffffffffd9ffbfffffffcdf",
  "fff7ffffffff4cf7ff7bfccffcfffffffd9fdffeaffffecfffff9ffdffff6af4cffcfffffcff9ff9ff8fcf",
  "f6effafffffdg14/dffdfffffff3bf3bf7fffffbff9bfffffff3bffbfbdf9bffdffff7bf3bffdf5df3fffd",
  "ffdffdffbf9ffffffbg19/7cffdfcff4ffffffff7effeffffefffff7ffffffffddfdfffcffef4cf6cfddfd",
  "df4ff4cffcffdffcfeff7g126/efffffeffefffffag10/7fffffffffbf3ffffffaffefbag26/bfffffaf7g",
  "243/dffcffffffffefeeffcfffffffceffffffffeffeffffffffcg11/df5g15/cf5g116/bffbffffffffag",
  "17/efffffeg12/bg13/bbf2bffffebf3bfefffffafffff6bfffffbfbff7fffbf"]

/-- Packed bitset 72 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask72 : Nat := sunMask% [
  "g120/dfffffdg59/cg23/eg113/dffbg59/ag14/7g11/5g11/7fffffbffbffffffff3g47/effag26/7ffff",
  "faffeg116/bffbg23/6fffff2g14/bff7ffffffffbg263/bffbg29/effffffffbfffffbffbg32/eg11/aff",
  "affefffffdg17/dfffffdffcg17/cg44/5g11/7g125/dg11/dffdffeffeffcg41/effcg20/efffffbg11/3",
  "g20/aff6ffffffffaffffffffbg23/6fffff6ffcg11/8ffffffffdg11/dg14/5ff7fffffcg14/dffffffff",
  "eg17/6g23/6g35/3ff3ff7fffffbff9ffffffffbg26/5ff7g14/9g32/dffcffffffff7g14/7g26/dffdg17",
  "/eff7g152/7g11/3g305/eg11/cg35/5g134/bffbg26/efffffeg26/bg14/efffffefffff7ffffffffbfff",
  "fffff"]

/-- Packed bitset 73 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask73 : Nat := sunMask% [
  "g112/dfffffff5fffffffffeg19/7fffeg19/efffefffffffcfffeg19/eg113/dffbg44/dg17/6g11/7g29",
  "/bffbdfffffff7g47/effbffffffff6ff7g26/7g113/bffbg23/7fffff3g17/7ffbfffffbg11/7g147/dff",
  "fffffcg17/eg23/eg53/bffbffffffffeg15/bfeg17/bffbg32/eg11/bffbffefffffdfffdg13/dfffdfff",
  "f7g11/7fffffdffffffff7g41/7fffff7ffffffffbbfffffff7g41/3g11/bg53/cg17/efffffffffcg37/c",
  "g23/efffffbg11/7g20/bg20/3g23/7fffffeffdg11/9ffffffffdfffbfffffffcg17/7fffffffffdg13/e",
  "fffffeg14/7ff7g23/7fffbg31/3ff3g20/3fffffbg11/7ff3ffffffff7g14/9g48/eg29/efffffffdfffd",
  "g19/7g152/7g306/dg11/eg11/eg169/bg29/eg32/bffaffffffff7ffffffffeg14/bff7fffff"]

/-- Packed bitset 74 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask74 : Nat := sunMask% [
  "g109/dg35/cffff7g24/eg211/eg44/bffbffffffff3g20/3g14/bff7g39/eg124/bffbffffffff7fffff7",
  "ffffffff7fffff7g14/bff3ffffffffbg11/7g251/bffbffffffffeg17/effeffffffffbfffffbffbg32/e",
  "g11/affaffeg32/5ff6ff6g11/cffffffffeffffffffdg32/efffff6ffffffdg17/dg10/7g14/dg65/bg26",
  "/eefefffcg23/cfbg27/dg10/efffffbg11/3g20/ag11/ag38/6ffcg11/8fffffffffdg10/eg14/dfffff7",
  "g15/dffffeeffffecfffffdg23/dfffffcfcff6g47/bff9g17/bffffffff7g11/7g14/9g26/7cg17/eg23/",
  "dfffffeg23/cg143/eg41/eg35/eg245/dg11/efefffcfffffffcfffffffffeg11/cg29/dfdg116/bffbg2",
  "6/eg32/bffffffffeg11/eg14/bffffffff"]

/-- Packed bitset 75 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask75 : Nat := sunMask% [
  "g126/7g48/eg34/eg116/bg51/bg11/ag19/bg20/9ffbffffffff7g35/9ff3g20/4ef7g140/bbfbg14/7ff",
  "ffffff7g20/bbf7ffffffffbg11/7g11/bg42/eg11/eg29/eg17/eg40/effffffdg88/bffbffffffffeg17",
  "/eg17/bg35/affbffffffffbffbffefffffdg17/dffffffff7ff7g14/cffffffff7g47/7ffffffbfbfffff",
  "fff7fffff5g26/dfffffffffbg16/dg11/9g53/eeg29/eg16/ecg22/efffffbg44/effffffff7g23/4ffef",
  "fcff8g11/9ffffffffdbg10/efffff7g11/7g17/d9ffffeaffffeeg13/6ff4cg22/7g59/7fffffbffbffff",
  "ffff7ff3fffff5ff3g14/9g26/7cg47/cg10/ddg155/eg41/eg35/bg245/dg11/eg23/eg11/cg29/dg118/",
  "bffbg26/eg18/bg13/bfffbffffebg10/ag12/bfbffffffff"]

/-- Packed bitset 76 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask76 : Nat := sunMask% [
  "g109/5cg11/ccg10/d6g10/ceffffddfff5d7g21/6g12/dg18/6g111/4fcg27/67eg16/dg10/cfcg27/d5d",
  "ffffddg10/c2g10/88g10/19fffe46fff4c6ffff88g45/ef2ffffbffffffeg112/7bg10/bbfffff7fffff7",
  "fffff3fffff7ffff3bffffb3g10/bg23/7g11/bfffff3ffffdcag11/afffddffffddefffffffffecfffffc",
  "afffddbfffffffffcdag27/cdfffffdbfffffbg111/efag10/eefffffffffefefffefag10/efffffbbg41/",
  "bfffffbfffffeffffc5g10/dfffffd7ffffd5fffff7g10/cdffffdg11/ddg28/ddffffddfffffffffc48g1",
  "0/9afff55dfff63affff4ffffceeffffa8g15/d98fffffffff6g12/4ffffeacg10/3affff73g10/ebfffff",
  "ffff633fff76ffff6f3g22/bbg28/bbg10/b3g16/b8fffdfdfffffffffe3afffebfffffb8fffd3bg21/eg1",
  "2/7fffffbfffffb9g33/55dfff757ffffc6fffffffff5f7fffffffffcg11/7g12/4ffffcfdfffdddffff76",
  "g125/efffddffff5f4fffffffff7f7ffff5ffff777fffffffffdddg27/cf5g10/77g129/77ffffebfffffb",
  "ffff7g23/ebg10/7g12/7fffff3g11/bg113/7eg28/2bfffffaffff2affff7g35/6fffff3eg10/3bg21/5g",
  "13/bfff4fffffffdfffdfbg41/afffdfdfffff3fffefag17/7g15/6a2ffffbbfff7f3fffffffffebafffff",
  "ffffeg12/6fffff22g15/7e3g15/7f7fff7f7ffffafffffbg23/bbg28/bfffffbbffffb3ff"]

/-- Packed bitset 77 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask77 : Nat := sunMask% [
  "g109/ddg23/deg189/cfcg57/cfdg27/dfdg16/cg23/ddfffffffff7ffffffcg280/dfag15/ddffffddeg1",
  "6/cfffffdbfffffffffcdg28/cdfffffdbg117/efag21/efffffffbg10/effffffbg47/bg10/ddg16/dfff",
  "fffdg16/dfffffdg11/ddg28/ddffffddfffffffffccdg15/5ddfff6feg33/dfcg22/cffffeecg39/eg37/",
  "bg29/bg47/bg65/bg33/dddffffdg28/cg29/cfdfffdddg141/5fcfffffffff7g23/dfdg27/cfdg141/7g1",
  "7/7g211/bg183/efag33/7g13/bfffffffffefeg152/"]

/-- Packed bitset 78 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask78 : Nat := sunMask% [
  "g109/dg13/dg11/7g189/cg29/7g29/cfcg27/dfdg16/eag10/eag10/7dffff77fff4eg52/ef2g125/bg17",
  "/7fffff7fffff7g10/7ffffff3g34/7g17/7ffffdeag11/afffdfffffffeg10/eg12/bfffffffffcfag27/",
  "cg125/efag10/eeg28/effffffbg47/bg22/dfffffdfffffd5fffff7g10/cg17/ddg28/ddffffddfffffff",
  "ffcdg11/defff55dg10/5ffffefeg21/dfcg22/dffffefcg10/7ffffffbg33/eg25/bg29/bg33/dfdg11/b",
  "fffeg61/9g34/5dffff5fffffdefffffffff7f7fffffffffcg24/4ffffcfdfffdddffff7g130/dfffffff4",
  "fffffffff7g11/7f7fffffffffdfdg27/cf5g141/77g16/7g48/7fffff7g126/eg29/bfffffeffffefffff",
  "7g35/6ffffffeg10/7g22/dg17/6g55/efffdfdfffffffffefag34/e6g11/3fffffffffefag22/7fffff62",
  "g33/7f7g86/"]

/-- Packed bitset 79 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask79 : Nat := sunMask% [
  "g109/dg215/cg29/7g29/cg29/dg53/7g287/dg23/dg35/dg29/dg125/eg23/eg84/eg106/ceg16/5fffff",
  "7g35/dg24/effffeeg40/6bffff7fffff7g24/bg29/bg34/dg12/bfffffbg53/bg40/7g35/eg24/effffeg",
  "149/5g35/dg29/cg143/7ffffffbg65/bg340/eg35/7bg22/eg24/eg129/"]

/-- Packed bitset 80 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask80 : Nat := sunMask% [
  "g109/dg25/7g189/cg59/cfcg27/dfdfffffdg11/bg11/9g11/dg65/3g208/7g17/7ffffdfag11/ag33/df",
  "bfffffffffdg29/dg125/efag95/bg29/7fffff5g35/dg29/dfffffdfffffffffddg11/dffffd5dg39/dfd",
  "g22/dffffffdg10/7g18/bg10/7g36/bg29/bg33/dfdg27/dfbg47/dg34/5dg11/7fffffffffdf7fffffff",
  "ffcg24/4ffffcfffffdfdffff7g138/7g22/77fffffffffdddg27/cf5g10/7g131/7g40/eg24/7fffff7g2",
  "50/dg25/dfffdg43/efffdfdfffffffffefag34/eeg11/bfffffffffefag22/7g129/"]

/-- Packed bitset 81 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask81 : Nat := sunMask% [
  "g109/dffdg23/dffffffffcffffffffeg20/effeg11/efffffcffffffffdfffffeg113/eefcfffffffffcg",
  "46/edceffeefefffffffffdfdfffffffffddfffffdg10/aacfffffffffaffffeecffff3ddfffffcfff6g10",
  "/b73g39/af2g123/bbbg17/7g23/bffff73g15/bg18/73g16/3ffffdaag15/c7fffffffdffeffffff6fdff",
  "ffafffd3bffff2ffffcbafffcafffffffdffeefdffffffffceg10/efffffeeeefffffffffcfdffdcceffff",
  "ddffeffcfffeeeg26/dffdg15/eccffdddfffdddffffffeffcfadfffffffffafdfffffffffbfdfffffdg14",
  "/9bffffaaffffdg11/bffdffeeedfffeafffffffffdfbfffeffffffffdg11/dffff6effff5dg16/ceg16/d",
  "ffffffcfffffeffff5g11/dg15/9dbg15/dddg16/7ffffff9fffffffffbbffffdb9fff93g12/dfffffffff",
  "bddg10/3fffffbbg10/dg11/5fdffefffffcffcg15/7feffc9beg11/dffe4g10/9dbfffffffffefffffffa",
  "eg11/dffcfcfffffffffaffdffeffdffff8effdfffffag17/efffffffcfffff8fffffffffbf9fffffffffa",
  "feg15/ee7ffff1dg10/7efffffffff9f7fffa2ffffc9ffffdfffffafffffe4cffff6ffff9f5fff99dfffe3",
  "ffffffbdg16/5fffff5dg10/7dffff9g17/bffffffdg10/5fffff3dffff5fffff9g27/cffffffffdffffff",
  "ffeffefffffffff7g10/ddffffc7g13/dffffffffcg12/7g130/e6feg15/7g19/effebfefffafffffffeff",
  "fffffff7fffff7ffffbfffffeffeg111/beg16/eeeg11/effffeefffffffff7fffff2ffffffbeg15/eeeff",
  "f6feffffeg10/3fffffffeg11/dffdg11/dfffffefffffffdfffffffffeffeffffffffcg25/efffdfdfffe",
  "fffffabag10/eg23/66fffffbfffb73ffff2feffefaeffb3ffffafffffefeefff76effa62fffffbg11/eeg",
  "15/e6eg11/efffeeeg15/efeffffeefffefefffffefffeeefffffeffff6g14/"]

/-- Packed bitset 82 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask82 : Nat := sunMask% [
  "g109/dg65/eg35/eg173/edeg28/dg18/bg10/eg11/7dg10/eg52/af6g125/bg17/7g23/bfffff3g34/77g",
  "16/7ffffdg17/cg11/eg17/dffffffeffffcfffffceg22/ceg126/bg10/eg41/eg30/eg11/bg35/5g17/dg",
  "17/dg29/dg15/ddg16/dfdg23/dg21/dg24/ddg17/bg27/eg31/bg39/eg25/cg65/cg11/9g27/ee7ffff5d",
  "g21/df7fffeeffffcdffffdg18/6ffffdf5fffdddfffe7g24/5g23/9g17/bg29/5g33/cg30/7g10/ddffff",
  "eg23/cg12/7g130/e7g40/eg24/7g10/bg138/eeg17/eg10/7fffff6g29/6ffffffeg10/7g22/dg25/dfff",
  "ffffffeg11/cg25/efffdfdfffeg150/eg29/eg39/"]

/-- Packed bitset 83 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask83 : Nat := sunMask% [
  "g175/eg35/eg179/eg43/bg23/dg23/3g165/bfbg17/7g29/3g35/bg21/dg47/dg77/dfcfffffffffeg35/",
  "dg43/bg83/ag11/bg29/efffff5g17/cg35/7g27/9fbg15/dfdg23/dfffffffffbg25/dg57/eg29/eg17/e",
  "g109/cfffff8g11/dfffffffffbg19/7g27/9fffffafffffefffffdg11/eg17/9fffffeg25/5g23/dg17/b",
  "g17/5g45/cg47/cg167/eg41/eg35/bg139/eg17/eg23/bg17/eg45/dg35/eg11/cg29/dfffffeg220/"]

/-- Packed bitset 84 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask84 : Nat := sunMask% [
  "g109/dg101/eg113/eg59/efcg28/ddfffffdg11/bg23/dg191/bg17/7g23/bfffff3g34/7g17/7ffffdfa",
  "g45/dfbfffffffffdg29/dg125/efag45/bg36/eg12/bfffeg25/7fffff5g17/dg17/dg29/dg15/ddg16/d",
  "ddg23/dg15/dfdg28/ddg17/bg22/7g36/bg27/bfbfffffffffeg25/dg77/dg29/7ffff5dg21/df7ffffff",
  "fffcdg23/6ffffdf5fffdddfffe7g130/dg41/ddg28/dg12/7g131/7g40/eg24/7fffff7g10/eg115/eg35",
  "/eg10/7g35/6g17/7g22/dg77/dfffffeg150/eg29/eg24/7g14/"]

/-- Packed bitset 85 in the quad geo2r01pos z certificate. -/
noncomputable def certificateQuadGeo2R01PosZMask85 : Nat := sunMask% [
  "g109/dffdg23/dg17/eg20/effeg26/dfffffeg179/eeg42/bdg16/dffffbddg188/bfbg17/7g28/73g15/",
  "bg18/73g16/3ffffdfbg45/dg13/afffdffffffffdg45/cfdffdfcffffffdffeffcg32/dg18/eccg17/eff",
  "dfbg12/dfffffffffbfdfffffdg14/9bffffabg19/dfffffffffeafffffffffdfbfffeffffffffdg16/7ff",
  "fff5dg16/deg23/cg39/dbg17/dg16/7ffffffdg93/effffffffeg20/ebfeg59/dg23/dg46/8g11/dg27/e",
  "f7ffff5g11/7g10/df7fffeeffffefffffdg18/6g10/ddffffe7ffffffbdg16/5g18/dffffdg17/bffffff",
  "dg17/dg123/7g130/e6g37/effeffeg21/7g10/bg138/eeg17/eg10/7fffff2g29/6g40/dg11/dg23/effe",
  "ffffffffcg35/eg146/eg28/eefffefeg17/eg19/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R01PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R01PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R01PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R01PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R01PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R01PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R01PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R01PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R01PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R01PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R01PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R01PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R01PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R01PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R01PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R01PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R01PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R01PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R01PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R01PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R01PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R01PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R01PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R01PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R01PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R01PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R01PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R01PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R01PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R01PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R01PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R01PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R01PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R01PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R01PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R01PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R01PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R01PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R01PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R01PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R01PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R01PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R01PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R01PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo2R01PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo2R01PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo2R01PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo2R01PosZMask47
private noncomputable def m48 : Nat := certificateQuadGeo2R01PosZMask48
private noncomputable def m49 : Nat := certificateQuadGeo2R01PosZMask49
private noncomputable def m50 : Nat := certificateQuadGeo2R01PosZMask50
private noncomputable def m51 : Nat := certificateQuadGeo2R01PosZMask51
private noncomputable def m52 : Nat := certificateQuadGeo2R01PosZMask52
private noncomputable def m53 : Nat := certificateQuadGeo2R01PosZMask53
private noncomputable def m54 : Nat := certificateQuadGeo2R01PosZMask54
private noncomputable def m55 : Nat := certificateQuadGeo2R01PosZMask55
private noncomputable def m56 : Nat := certificateQuadGeo2R01PosZMask56
private noncomputable def m57 : Nat := certificateQuadGeo2R01PosZMask57
private noncomputable def m58 : Nat := certificateQuadGeo2R01PosZMask58
private noncomputable def m59 : Nat := certificateQuadGeo2R01PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo2R01PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo2R01PosZMask61
private noncomputable def m62 : Nat := certificateQuadGeo2R01PosZMask62
private noncomputable def m63 : Nat := certificateQuadGeo2R01PosZMask63
private noncomputable def m64 : Nat := certificateQuadGeo2R01PosZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo2R01PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R01PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R01PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R01PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R01PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R01PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R01PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R01PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R01PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R01PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R01PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R01PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R01PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R01PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R01PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R01PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R01PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R01PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R01PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R01PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R01PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [59097, 22283, 6802, 187303, 59125, 79447, 33549, 71, 97484, 126869, 95836, 97501, 38484, 22792,
    59169, 127104, 124858, 17411, 17229, 136246, 178294, 27951, 217302, 25086, 40286, 17202,
    212787, 40231, 102074, 17262, 33606, 134048, 124870, 70656, 163987, 149842, 44291, 22535,
    44389, 451, 59348, 40872, 167161, 17151, 150991, 158910, 72751, 136281, 86041, 91867, 69406,
    168928, 210789, 64047, 125042, 201869, 113165, 141795, 163283, 96076, 136052, 101940, 41244,
    44552, 176619, 27982, 43509, 66650, 44721, 40288, 59770, 51343, 18011, 127430, 120660, 117608,
    68032, 65120, 167296, 24126, 44842, 64324, 167251, 71046, 25462, 124997, 91749, 8177, 210091,
    41165, 18219, 68427, 86185, 28618, 45104, 60311, 7240, 80741, 45021, 78813, 217325, 96426,
    151743, 66686, 180127, 60928, 170325, 217340, 73793, 169496, 129605, 86324, 18617, 154646,
    68485, 184776, 217345, 69485, 35024, 115484, 185271, 1237, 65388, 108903, 117682, 125170,
    64192, 151971, 121779, 162331, 149303, 127789, 81720, 42568, 200086, 52436, 100441, 178405,
    8830, 217362, 99238, 142121, 168980, 96276, 34777, 61084, 86632, 200097, 9975, 205555, 78962,
    109270, 35445, 19389, 217381, 24707, 64515, 217398, 64542, 97684, 41539, 217409, 180995,
    194795, 24463, 106799, 164661, 88013, 138597, 209309, 67097, 109524, 164904, 99766, 121713,
    38924, 9052, 51648, 107052, 107239, 140401, 156787, 46033, 9346, 217434, 29800, 52628, 20082,
    184502, 106761, 164734, 189611, 54385, 101190, 217446, 52735, 64254, 178368, 73896, 10157,
    134770, 107331, 168731, 61180, 3935, 122340, 122055, 157464, 112536, 53142, 217456, 65548,
    70455, 112408, 31074, 35663, 203929, 145727, 20419, 77467, 102981, 69380, 126941, 178365,
    40014, 203866, 70852, 200167, 129844, 35264, 51547, 106642, 150939, 140430, 164912, 120968,
    8861, 74233, 61728, 200114, 130280, 102848, 217475, 106455, 102562, 130107, 128856, 102957,
    62028, 106021, 121103, 74102, 157495, 29893, 88332, 27021, 217491, 217506, 12176, 115901,
    217532, 217550, 182953, 204190, 217554, 54792, 27127, 4672, 20589, 165360, 217576, 177243,
    217588, 217613, 217631, 217633, 156378, 210924, 135186, 169633, 217661, 13230, 217675, 217682,
    167500, 152710, 202296, 217696, 217714, 217729, 27249, 13476, 217746, 149493, 217762, 83547,
    202346, 143210, 160793, 93483, 217785, 116495, 116518, 93531, 118062, 152921, 21002, 217794,
    217812, 5128, 103813, 217838, 48025, 119499, 217840, 217863, 123305, 217876, 161317, 123373,
    166057, 217903, 117028, 67509, 166094, 128268, 191274, 62794, 200450, 205858, 217905, 217931,
    118132, 217949, 98858, 132192, 178880, 104482, 117217, 210883, 217961, 217972, 37544, 68519,
    72192, 153745, 210527, 217988, 167626, 200525, 218011, 111556, 153796, 208397, 100096, 37753,
    6509, 105023, 218029, 161715, 198474, 6734, 218032, 218051, 199731, 189451, 199749, 205230,
    218072, 80614, 158851, 101543, 218092, 57723, 87565, 33305, 218108, 33326, 218124, 133250,
    63514, 33932, 215490, 189178, 163045, 218129, 218158, 166632, 218160, 76246, 155059, 155083,
    58045, 30731, 166665, 58209, 218183, 218195, 149773, 218220, 67868, 145115, 218237, 218242,
    174331, 218269, 168349, 169886, 140141, 203069, 172538, 87291, 189511, 218280, 187650, 173625,
    192127, 135796, 162116, 124566, 202933, 162143, 158871, 98111, 124643, 218298, 218318, 114158,
    154551, 167701, 50253, 202999]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [26, 16808, 25008, 23969, 25002, 42308, 50275, 118223, 29135, 44134, 6844, 41974, 22324, 39789,
    44123, 31198, 17062, 17315, 40777, 167204, 22393, 22710, 167184, 120484, 173666, 78207,
    203008, 163968, 145441, 28001, 42428, 167136, 18410, 50626, 22983, 7939, 28094, 31448, 65194,
    91668, 7680, 29645, 849, 1096, 167314, 1187, 89704, 51167, 134116, 7113, 38717, 164191, 45232,
    129354, 70760, 98266, 66009, 86204, 91842, 84625, 29919, 34402, 120887, 105942, 60483, 46735,
    32253, 82406, 11368, 11995, 126912, 11677, 134846, 10661, 11706, 134851, 167170, 68086, 64272,
    60262, 81461, 65042, 595, 120392, 184454, 164341, 73473, 164359, 31701, 42241, 46018, 107816,
    42723, 105978, 173182, 82026, 53134, 99683, 74094, 71335, 82092, 32753, 90739, 69778, 169628,
    4799, 167454, 12933, 55420, 142934, 88680, 162455, 167475, 202280, 127028, 85802, 167508,
    218321, 166406, 166473, 161923, 16329, 202945, 162183, 141173]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [44107, 24091, 8255, 68981, 25025, 63990, 31511, 147582, 183230, 7172, 7206, 60069, 81750,
    167374, 102491, 60837, 60921, 64452, 115786, 53356, 156343, 38363]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63766, 23960, 24091, 65008, 91504, 70615, 68981, 504, 22782, 25025, 68004, 65959, 40557, 8255,
    28413, 63990, 19590, 7206, 95930, 81750, 151591, 60837, 32056, 54253, 126040, 13017, 150272,
    149139]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [44107, 167681, 24091, 25029, 68981, 31511, 203121, 64166, 147582, 71244, 54235, 86347, 60069,
    7379, 167374, 81741, 137862, 115786, 53356, 185754, 139736, 197285, 140150, 156343, 38367]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [65008, 167681, 86347, 25029, 68981, 65959, 147582, 54235, 183230, 17719, 91715, 60069, 81750,
    169043, 102491, 60837, 64452, 32056, 92893, 26300, 42390, 53356, 82572, 157666, 218340,
    185754, 139736, 38363, 187223]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [16808, 64937, 42308, 50275, 39789, 44123, 25029, 22393, 31198, 120484, 17062, 167204, 72639,
    70615, 22502, 163968, 22710, 44423, 28413, 169958, 40777, 491, 65008, 126791, 67985, 44182,
    50383, 17234, 17026, 63937, 59388, 101954, 39839, 50820, 22782, 31864, 51311, 29380, 7113,
    176607, 849, 504, 29645, 65194, 26395, 173969, 91668, 51167, 7939, 134116, 8255, 22494, 38717,
    1096, 18358, 105832, 167135, 59782, 183230, 29535, 45232, 41012, 137796, 169478, 44827, 7620,
    64272, 60262, 81662, 65959, 29919, 173967, 34402, 135955, 151591, 25794, 3449, 80710, 66009,
    43476, 24148, 97546, 89704, 120887, 1822, 40029, 169043, 34952, 180787, 84647, 164296, 102491,
    8522, 60837, 218356, 164359, 112848, 180939, 45942, 66801, 121913, 198740, 218372, 98266,
    203989, 32056, 155902, 82406, 11368, 173110, 53997, 165048, 173182, 218393, 26300, 41314,
    60662, 118824, 128874, 122177, 24485, 194275, 112459, 26968, 82612, 134851, 32753, 45079,
    100165, 17719, 34574, 23253, 81750, 115338, 164406, 129885, 2114, 164426, 25783, 2259, 136849,
    182370, 31719, 107712, 164552, 19177, 60483, 125623, 46018, 173761, 160402, 102722, 79974,
    29826, 87823, 9948, 46152, 65482, 170504, 164764, 164624, 107816, 32629, 218414, 35096,
    164833, 170760, 101741, 99683, 165065, 122148, 82572, 10710, 43560, 3617, 108090, 216853,
    90739, 12824, 157666, 169859, 169628, 4799, 167454, 55445, 103599, 110189, 128120, 162455,
    143102, 36568, 218428, 218437, 36663, 218460, 191535, 24939, 156107, 117433, 166477, 119182,
    218473, 205992, 156543, 15814, 161923, 218485, 172490, 38108, 95611, 178221, 23894, 166871,
    218498, 150272, 187136, 149139, 182919]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [167713, 26, 29135, 23969, 41974, 24013, 22324, 127417, 95813, 16971, 7680, 145441, 28001,
    18410, 40557, 968, 24330, 91842, 201851, 167333, 11995, 86017, 167170, 78207, 81461, 19590,
    68004, 34615, 167883, 164341, 8712, 46735, 167405, 30131, 53024, 82026, 126912, 126040, 88680,
    13017, 171205, 186557, 166406, 58495]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [44108, 167713, 26, 16825, 100709, 29135, 120519, 65780, 59424, 40557, 7759, 17991, 19590,
    44988, 34179, 73341, 100852, 121637, 110248, 192100, 16611, 218527]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 29135, 44134, 25008, 25002, 16825, 17315, 41974, 145441, 167681, 22324, 64962, 7680,
    203939, 167192, 6844, 78221, 28001, 68981, 167136, 31448, 91842, 11995, 167170, 78207, 24298,
    86204, 60069, 129354, 101631, 92893, 82026, 85104, 126912, 134846, 54235, 82092, 12922, 55420,
    88680, 167475, 208943, 39462, 197713, 166406, 218534, 166495, 43798, 202945, 141173]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [44108, 167713, 22324, 16825, 44134, 100709, 158467, 17165, 30922, 91782, 91738, 20096, 127934,
    44219, 68981, 24298, 43447, 164132, 60026, 201293, 97928, 167883, 52042, 107282, 121633,
    143084, 110246, 107413, 207266, 14797, 49377, 192100]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 44107, 16808, 42308, 41974, 25002, 118223, 44134, 50275, 6844, 167192, 167681, 78207,
    64962, 25029, 7113, 7379, 203008, 22324, 23989, 167136, 39789, 203121, 44123, 120484, 28094,
    40609, 50626, 31448, 22983, 29645, 51167, 134116, 68981, 28071, 34402, 145441, 91668, 84625,
    29919, 59782, 24298, 7776, 45213, 97546, 86347, 81440, 18068, 60069, 84647, 147582, 84870,
    184822, 11995, 126912, 127934, 54235, 112583, 134851, 38717, 66009, 8270, 68086, 1096, 91842,
    141205, 120887, 1822, 164395, 29948, 121799, 164341, 81741, 71244, 164359, 45768, 70760,
    81589, 98266, 64452, 102294, 137862, 8945, 32253, 109500, 20413, 53284, 53331, 128895, 53356,
    71335, 134846, 11706, 82092, 145730, 157395, 26968, 32753, 185754, 167475, 202280, 127028,
    122796, 39462, 39479, 167508, 139736, 218552, 197285, 140150, 76572, 187136, 187180, 38363,
    162181, 141173, 39751, 218563, 67936]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [40405, 25008, 29135, 167204, 17062, 64086, 68445, 31198, 163968, 65791, 40777, 18410, 90747,
    60341, 187397, 175362, 138519, 152724, 156343, 175694]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25008, 29135, 167204, 17062, 65008, 22393, 64086, 59363, 188769, 64166, 77918, 40777, 164191,
    18410, 31198, 78221, 17719, 18358, 60837, 42241, 108090, 138519, 90747, 166477, 218585]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [40405, 25008, 23969, 29135, 58, 59363, 203414, 65791, 68445, 103, 64166, 22393, 77004, 18358,
    45232, 45140, 65042, 72947, 198559, 77245, 45999, 46095, 187397, 152724, 203833, 156343,
    134027]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [40405, 58, 158467, 24051, 31198, 77918, 65791, 59363, 188769, 64166, 40777, 29686, 50472,
    80710, 17719, 18358, 69148, 45999, 23073, 46095, 38863, 32342, 152724, 203833, 156343, 134027]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [25002, 50275, 44134, 22324, 25029, 77918, 41974, 167681, 40777, 17157, 22494, 59363, 169958,
    22502, 101932, 168387, 158467, 28162, 78663, 39839, 167136, 167135, 101954, 29380, 65008,
    200629, 188274, 31910, 203008, 50820, 69131, 68981, 182932, 40609, 18358, 26395, 59756, 78221,
    24298, 80710, 25504, 201293, 91782, 17026, 29173, 17719, 91668, 188771, 504, 216252, 97928,
    69207, 137796, 65959, 17924, 211180, 102149, 134116, 84870, 59782, 40332, 18225, 128777,
    66801, 46152, 43476, 86200, 97546, 218592, 29948, 84647, 164296, 60837, 61388, 155834, 102294,
    170346, 81556, 8945, 32056, 176725, 73415, 52653, 66458, 190121, 10380, 108090, 18068, 60069,
    184454, 109210, 207088, 149882, 73775, 129885, 182247, 79929, 52042, 142140, 198740, 184742,
    121942, 35010, 45547, 23073, 19293, 87819, 218623, 188849, 164764, 35747, 82274, 218635,
    92893, 173110, 218643, 53046, 122011, 10405, 90064, 26300, 185213, 60662, 128874, 212425,
    127934, 77118, 82092, 4130, 45079, 7776, 31991, 1356, 218669, 64185, 169043, 167883, 218675,
    114352, 112848, 19177, 182258, 46018, 158555, 140373, 138442, 187804, 77355, 61717, 80978,
    11857, 204074, 81886, 96663, 28250, 81259, 189251, 164624, 218414, 201911, 85084, 2525, 32188,
    138224, 109500, 20413, 217192, 128881, 134846, 54235, 11706, 97959, 26968, 218701, 188008,
    218705, 205836, 218734, 12388, 4614, 157666, 218738, 169628, 167454, 12922, 218757, 103599,
    218773, 169662, 165472, 127028, 218430, 39462, 167508, 218790, 179392, 202366, 165676, 218808,
    160278, 103798, 218823, 218835, 48439, 67489, 48565, 140837, 218852, 137193, 199492, 161499,
    75678, 155697, 37555, 210509, 101487, 186557, 197713, 123894, 166406, 218875, 218534, 49377,
    67757, 111759, 205238, 173519, 30698, 186950, 218890, 218911, 187136, 187154, 187180, 141173,
    159418, 59071]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26, 16808, 42308, 39789, 167192, 22438, 6844, 44123, 70615, 22710, 23989, 145441, 120484,
    167204, 22393, 28001, 28071, 59682, 101631, 7113, 86347, 849, 78207, 31448, 184822, 167170,
    1096, 167314, 24148, 91715, 91842, 23185, 129354, 203121, 7939, 120887, 1822, 147582, 218356,
    32253, 11368, 85104, 218393, 42390, 134851, 90739, 38717, 60262, 98138, 65042, 595, 29645,
    34402, 23253, 34688, 180787, 164341, 164359, 73523, 100796, 137862, 170378, 160402, 82026,
    118824, 82572, 32753, 4601, 218340, 4799, 88680, 167475, 202280, 218552, 23894, 218925,
    209096, 149139, 218939]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [16808, 64937, 39789, 16825, 42308, 44123, 22393, 70615, 115027, 163968, 22710, 120484, 31198,
    126791, 167730, 63937, 44182, 7113, 218948, 31864, 30922, 29535, 169969, 64955, 17062, 1100,
    24148, 149929, 7664, 59388, 38717, 28937, 43447, 69015, 41012, 7939, 115338, 60379, 73523,
    46739, 11368, 53997, 200136, 170760, 41314, 38568, 34574, 65042, 60026, 176607, 29645, 192293,
    169899, 2114, 164426, 2248, 129454, 60483, 9948, 20096, 65482, 3449, 69621, 107816, 103043,
    35114, 10418, 118824, 53284, 121633, 194275, 134851, 90739, 116233, 27164, 83096, 162455,
    152768, 218969, 218460, 218983, 57782, 95480, 38108, 178221, 23894, 149139, 202945, 219001,
    16746]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [16808, 16868, 58, 44123, 118221, 6844, 23989, 42308, 22438, 31198, 44182, 76849, 187326, 38496,
    16960, 78553, 120484, 31297, 28071, 40856, 22695, 102061, 126791, 118227, 28001, 167192,
    23185, 81364, 167797, 187716, 17677, 112948, 17830, 59959, 24196, 147582, 68086, 91842,
    203121, 71244, 32253, 184822, 53356, 157395, 134851, 167170, 78207, 59342, 96197, 38717,
    43447, 38568, 8270, 1185, 129354, 595, 7939, 120887, 23253, 1822, 164341, 164359, 156779,
    105921, 73523, 64452, 24653, 137862, 170378, 160402, 125635, 125651, 71482, 79735, 82030,
    61939, 42390, 53284, 38863, 219017, 4799, 88680, 207720, 171214, 167475, 6348, 101808, 218552,
    37851, 148803, 219038, 83705, 219053, 219056, 219080, 76572, 162181, 134027]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [16808, 16868, 44123, 118221, 91490, 23989, 115027, 6844, 22393, 22438, 22710, 212450, 179038,
    31198, 7113, 22695, 31297, 102061, 63937, 120484, 126791, 78553, 118227, 84328, 59549, 29605,
    78207, 43447, 68015, 7567, 17677, 194769, 59388, 59342, 28937, 38568, 1100, 1185, 30973,
    160024, 129346, 24196, 180773, 125186, 147582, 11368, 112443, 167170, 68804, 8270, 167314,
    1311, 149929, 1318, 100399, 128792, 60364, 61449, 169899, 151835, 73523, 34996, 219100,
    160402, 125635, 33795, 175936, 200136, 10418, 32717, 38863, 200744, 182506, 116233, 27164,
    218340, 171214, 167475, 152768, 152843, 107413, 218983, 57676, 200619, 219056, 187223]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [44108, 22393, 118221, 97484, 72639, 68969, 101932, 126871, 163968, 179038, 126791, 31890,
    172725, 158467, 22502, 70702, 59388, 212787, 78726, 65008, 28937, 101940, 100165, 24126, 7776,
    1100, 22835, 45021, 64272, 173990, 27982, 29535, 149929, 43498, 1237, 60026, 50783, 50682,
    184259, 124946, 72387, 95861, 7293, 100370, 65355, 162914, 39863, 158910, 44571, 100399,
    84328, 176605, 31864, 31360, 44489, 115166, 156438, 129363, 168930, 73101, 1311, 7462, 31356,
    84462, 100407, 113195, 25504, 65370, 219110, 65913, 8349, 128777, 59756, 183230, 992, 81662,
    97546, 7664, 168821, 17643, 28104, 194029, 29645, 182978, 167281, 34574, 164230, 187337,
    176619, 86041, 59813, 78780, 18311, 65071, 117556, 175823, 29173, 8164, 43447, 65959, 103009,
    189215, 38924, 184454, 25979, 1449, 125446, 184472, 71412, 219135, 8830, 24208, 101647, 52042,
    128925, 183061, 8875, 219144, 73341, 219153, 129454, 51816, 169005, 108096, 66801, 53541,
    19785, 60483, 60499, 151528, 8945, 102715, 201987, 73304, 2737, 60392, 81722, 218356, 184482,
    2824, 107052, 169899, 198858, 35264, 130265, 114352, 112848, 182247, 141930, 38792, 107712,
    164574, 149348, 26558, 96272, 198740, 34779, 92259, 66394, 46018, 46669, 170488, 9339, 32056,
    175936, 20096, 187804, 26644, 3740, 120032, 3756, 183009, 20228, 11288, 108984, 67007, 54459,
    167384, 115736, 99050, 146861, 130107, 210808, 32188, 60662, 35663, 106023, 121103, 121633,
    155879, 127941, 147990, 121713, 79902, 87701, 183750, 182367, 120371, 219177, 203866, 10859,
    121942, 219192, 107282, 174526, 182313, 114396, 138581, 114407, 33795, 101118, 46152, 184502,
    69531, 81064, 26155, 101179, 78994, 157454, 115710, 86690, 150060, 80978, 142381, 26732,
    151225, 142398, 93237, 152055, 184291, 43667, 145568, 99626, 183302, 115564, 164616, 90003,
    196889, 29279, 10265, 68187, 99683, 112536, 165065, 175963, 175976, 152082, 128874, 137949,
    26922, 158592, 66601, 88251, 79496, 122148, 78383, 46311, 10761, 4073, 125386, 29893, 118367,
    211328, 82639, 60379, 193462, 149864, 158555, 69485, 129616, 212335, 219200, 86652, 82237,
    102760, 53688, 164764, 117760, 3084, 114517, 102848, 28213, 172951, 187453, 214825, 204066,
    11220, 97653, 47037, 42268, 72537, 115612, 219231, 121041, 182470, 93353, 26312, 32717,
    188874, 61254, 212939, 81115, 102981, 213012, 35458, 101220, 88099, 130296, 35060, 138224,
    155428, 20449, 12081, 181018, 134865, 182490, 12141, 219235, 217506, 103111, 91048, 200744,
    142463, 219250, 182506, 157542, 219267, 200982, 103236, 90188, 79109, 217554, 109634, 198992,
    157610, 219294, 42129, 64642, 35938, 54920, 219311, 74688, 219325, 219343, 103505, 128010,
    109808, 219357, 203643, 219361, 219381, 165230, 219397, 219418, 207548, 219426, 219441,
    147056, 135178, 122604, 20730, 165432, 219458, 219483, 203872, 71960, 114707, 219493, 217661,
    219510, 219532, 165507, 181365, 88729, 143084, 151698, 219546, 36568, 218430, 198244, 88773,
    62491, 74911, 131055, 42817, 219565, 219576, 219588, 157816, 219611, 219625, 27280, 79241,
    160793, 74985, 207792, 178660, 216361, 182578, 101761, 219637, 209422, 116568, 107413, 199262,
    160800, 65666, 21002, 137073, 219651, 181431, 213660, 131224, 218808, 114754, 181485, 103813,
    182597, 182613, 215197, 110613, 114792, 219675, 183177, 75179, 56007, 48111, 207828, 103881,
    201438, 192885, 219681, 13984, 153162, 48368, 169991, 37166, 153313, 219704, 56510, 37214,
    176345, 176063, 75297, 116951, 216842, 126273, 123265, 48385, 131761]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [80258, 219727, 212905, 48565, 219737, 104247, 104284, 75450, 219756, 131898, 62848, 216633,
    200460, 219765, 131986, 219782, 219806, 149611, 94377, 14849, 219816, 217949, 166127, 219830,
    132132, 148568, 148591, 48931, 117217, 132271, 100000, 111431, 150327, 219844, 37444, 212261,
    219867, 219887, 173828, 49102, 166290, 97185, 214342, 219891, 98568, 98586, 210480, 219906,
    148769, 212679, 166361, 219932, 132684, 155135, 181864, 140866, 219949, 184394, 195020, 27625,
    219962, 212052, 219971, 219989, 220012, 220016, 220036, 220051, 155631, 43798, 220064, 212715,
    6732, 220087, 98095, 57689, 220097, 205992, 67735, 205230, 67757, 76125, 101507, 88938, 85394,
    149715, 158169, 101543, 87555, 218108, 133225, 156543, 166571, 218124, 133288, 220112, 220140,
    220155, 182844, 202749, 57954, 220167, 182852, 85455, 186924, 182003, 83796, 15934, 16069,
    166750, 214204, 126607, 76415, 220190, 135787, 210646, 203059, 220206, 166905, 220213, 58670,
    220227, 220255, 220256, 192100, 187136, 182204, 156290, 133909, 65774, 187223, 133927, 58875,
    112273, 220287, 63726, 58948, 50175, 39751, 128578, 172714, 220298, 64918, 220316, 220321,
    162241, 220348]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [167713, 59097, 79447, 100709, 22281, 50275, 25029, 16825, 67, 39789, 30922, 59169, 27951,
    70601, 155305, 44291, 167808, 167835, 31419, 39839, 65780, 44182, 44219, 127106, 70615, 22494,
    149842, 145443, 59424, 70656, 168387, 29380, 40777, 101954, 91738, 120519, 17229, 163928,
    70337, 182932, 134134, 168402, 175036, 25359, 124870, 17062, 68004, 29617, 7620, 69406, 29919,
    17492, 59511, 73081, 173969, 24148, 168814, 91867, 19590, 91849, 125063, 72673, 40948, 40332,
    17719, 45088, 113165, 124997, 51339, 141810, 164132, 7206, 68032, 160015, 164536, 182393,
    79974, 26094, 54381, 71271, 102957, 53284, 45079, 7759, 18895, 41147, 120792, 7217, 41012,
    34615, 180779, 115338, 119546, 60837, 91889, 1639, 140401, 141366, 60928, 120999, 169478,
    98266, 169496, 81556, 173054, 92350, 145649, 85721, 20082, 106761, 129984, 79657, 11119,
    109270, 47490, 35767, 130039, 129685, 100852, 23133, 121582, 118826, 120846, 80710, 29478,
    117682, 41196, 125170, 64192, 109210, 180787, 164296, 28740, 77212, 129885, 60888, 51547,
    19177, 217325, 24646, 31583, 84699, 34825, 173761, 92320, 88060, 86632, 10966, 182415, 29826,
    73415, 77355, 35747, 202017, 99029, 106455, 182451, 99529, 54754, 220356, 12388, 79127,
    214860, 220375, 177014, 180048, 62394, 169633, 162455, 181351, 175620, 110479, 96990, 108283,
    114772, 143420, 110655, 62794, 104302, 220393, 161499, 75647, 72184, 182768, 181826, 37730,
    166459, 144794, 218051, 57676, 220404, 220425, 218473, 83676, 57782, 63514, 78480, 154360,
    182818, 218129, 218160, 215596, 105611, 172538, 173625, 182919]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16808, 16867, 64937, 38484, 23969, 33549, 40286, 6802, 31198, 25086, 44123, 141795, 124858,
    50383, 67985, 173967, 51311, 115027, 95836, 6959, 38717, 201960, 40557, 163985, 17234, 41244,
    44988, 170325, 98778, 92593, 178440, 46187, 112423, 164649, 181880, 16611]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [70290, 22251, 76892, 25167, 6959, 176243, 22688, 44306, 59337, 78558, 17234, 115027, 451,
    95813, 33549, 141092, 167204, 38717, 151106, 59488, 67985, 211180, 64955, 31198, 25086, 29367,
    7701, 712, 64324, 136881, 17165, 81477, 140301, 59708, 184240, 81042, 40557, 170325, 174668,
    80911, 136628, 50383, 61273, 34530, 96404, 44988, 44842, 184426, 172793, 125189, 149882,
    189594, 45942, 121927, 152037, 52773, 35482, 105957, 79090, 55821, 181449, 182647, 220440,
    212236, 220456, 183189, 166158, 27531, 166179, 181880, 181903, 220473, 49377]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [70290, 64937, 187303, 6802, 38484, 217302, 31198, 44123, 25165, 25086, 40286, 33549, 95836,
    167204, 64955, 70995, 59490, 163985, 68981, 102074, 451, 38717, 64324, 115027, 59782, 24298,
    91782, 201960, 46187, 18219, 44842, 140301, 151971, 100441, 170325, 164552, 189594, 45942,
    51903, 46739, 176725, 54385, 178368, 112423, 13230, 220494, 182647, 220440, 14797, 49377,
    220501, 203322, 220526, 220541, 166665]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [70290, 217302, 25167, 31198, 29367, 115027, 17234, 194720, 25086, 70995, 102074, 211180,
    100744, 79750, 59490, 64955, 188274, 79690, 17165, 7701, 64324, 81042, 136881, 96404, 140301,
    184426, 149882, 152037, 70467, 61273, 18219, 34530, 60262, 920, 38731, 160024, 25486, 201960,
    60364, 202002, 119206, 138005, 2867, 9722, 121927, 220549, 179880, 82263, 112423, 182343,
    65294, 79090, 119426, 210939, 69702, 152594, 181449, 202401, 211386, 220440, 153458, 161478,
    181903, 220473, 49377, 63490, 220572, 220526, 220541, 220581]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [167713, 33532, 16855, 22251, 100709, 39789, 16825, 30922, 31423, 176243, 70601, 44306, 27951,
    59231, 22688, 25167, 137403, 70615, 17234, 155305, 22494, 167808, 95813, 44219, 145443, 64955,
    78558, 168387, 7061, 76892, 44353, 79690, 43920, 41113, 70656, 39839, 115027, 50496, 127328,
    17165, 29367, 140246, 167835, 17062, 159750, 194720, 59424, 120519, 65807, 7759, 51339, 7620,
    968, 125063, 7701, 33697, 99313, 134134, 98758, 72778, 140301, 59511, 101962, 97983, 40428,
    100148, 91849, 40948, 211180, 183035, 1168, 118318, 184426, 168402, 38541, 120846, 91647,
    163928, 78765, 32008, 25359, 45079, 18895, 61273, 1187, 33750, 98972, 160024, 59708, 184248,
    69074, 164161, 172791, 170063, 173969, 41145, 59987, 60262, 24148, 168814, 175842, 96117,
    7206, 137838, 41020, 50653, 68996, 46566, 125606, 220598, 98266, 101717, 170387, 145649,
    129984, 130007, 112423, 93365, 40332, 43476, 164267, 34530, 72925, 96404, 137809, 160015,
    200715, 9726, 121275, 8586, 92204, 169478, 42633, 169496, 182258, 34795, 137876, 105852,
    173054, 92320, 92350, 51903, 179880, 79974, 26094, 102519, 81785, 198827, 86658, 88068, 20076,
    11119, 152037, 69227, 96705, 10176, 52871, 170539, 96828, 200243, 23133, 18795, 102957,
    182343, 183595, 152099, 17719, 38577, 50545, 24522, 920, 38731, 30973, 175271, 25486, 34615,
    180779, 87686, 121772, 168437, 159449, 127789, 162303, 77185, 33729, 91889, 61418, 160357,
    212141, 138005, 170295, 2867, 60928, 52087, 113325, 147646, 65451, 217325, 24646, 167949,
    84699, 121927, 220549, 88060, 220616, 92593, 179458, 172939, 10966, 182415, 29826, 106761,
    82263, 52694, 3188, 92679, 129685, 35482, 99029, 106062, 66954, 113418, 24693, 174078, 180961,
    128810, 70467, 62023, 121601, 31101, 99529, 107385, 79090, 220626, 220654, 74488, 220671,
    214860, 220676, 220375, 177014, 170946, 69702, 218797, 211364, 175620, 176531, 183718, 158647,
    181449, 184346, 161093, 48725, 220440, 220697, 212236, 220393, 216967, 161499, 184362, 213826,
    75741, 220707, 75798, 182768, 181826, 181903, 37730, 220473, 212284, 49377, 144794, 220427,
    63490, 57782, 63514, 144869, 181987, 220581, 214152, 37906, 124254, 158262, 97384, 182869,
    30759, 97394, 220729, 182883, 105611, 220739, 126641, 214266]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [59097, 95798, 70290, 22281, 25029, 50275, 44182, 67, 65780, 77913, 127106, 44291, 40524, 59337,
    29380, 59488, 38517, 17229, 6959, 68004, 182932, 24289, 81477, 175036, 40557, 45088, 69406,
    29919, 7407, 60126, 136628, 52773, 164191, 80710, 45104, 184444, 113165, 31824, 201293, 73081,
    60772, 1885, 125189, 164536, 174668, 80911, 77355, 109270, 128881, 183087, 220356, 55821,
    104302, 181880, 172538, 173625]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [95798, 63766, 22281, 91490, 29352, 59337, 29380, 40524, 127106, 6959, 38546, 141092, 44439,
    38517, 40557, 86148, 68004, 17492, 24341, 72666, 45122, 87419, 81477, 147516, 101996, 87720,
    79965, 135850, 70995, 64052, 146641, 65947, 68804, 23168, 45088, 73107, 7407, 187745, 51184,
    73081, 175042, 134717, 183284, 35413, 45258, 44988, 91794, 164211, 98173, 69406, 129283,
    184444, 31824, 68454, 151012, 60772, 125189, 149993, 10885, 46531, 32043, 174668, 80911,
    98778, 10959, 78959, 109270, 101197, 52773, 164976, 172963, 211221, 142248, 183087, 200260,
    220762, 55821, 110687, 14912, 181726, 6154, 220782, 148741, 184379, 181880, 220787, 214116]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [59097, 95798, 70290, 22281, 25029, 91490, 40524, 24097, 59490, 127106, 29380, 78659, 38517,
    182932, 136244, 18358, 68004, 175036, 40781, 81477, 68454, 70995, 65947, 95989, 45104, 45088,
    87419, 7407, 34232, 201293, 73081, 80710, 68804, 17970, 73107, 69406, 28517, 187745, 113165,
    60772, 1885, 60364, 149993, 2259, 31583, 80911, 45527, 183284, 79657, 109270, 220812, 128881,
    220356, 200260, 184517, 143981, 218051, 160190, 172538]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [29, 59097, 63766, 95798, 91490, 40524, 24097, 29352, 38517, 78659, 40557, 141092, 175036,
    18358, 51184, 64052, 146641, 45610, 65947, 87419, 81477, 51205, 101996, 183284, 35413, 211237,
    136346, 24026, 68804, 95989, 17970, 71065, 68454, 1885, 60364, 201875, 134287, 32043, 80911,
    79965, 101197, 46219, 142248, 100883, 106834, 200260, 118601, 55821, 211398, 184517, 211980,
    181880, 220817]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [59097, 70290, 41974, 100709, 50275, 22281, 25029, 79447, 67, 77918, 70995, 70601, 167136,
    167681, 27951, 91490, 39839, 115027, 30922, 7113, 31423, 17202, 63937, 217302, 168387, 97501,
    78663, 33953, 189688, 149842, 470, 136244, 22494, 64955, 40777, 102074, 101954, 188771, 17229,
    59490, 18358, 34232, 51339, 220842, 134134, 59925, 17165, 140301, 175036, 40288, 124870,
    120846, 160024, 184426, 51356, 79750, 68060, 29380, 70656, 45079, 25462, 187745, 64301, 17924,
    211180, 59782, 40332, 34530, 182932, 126861, 504, 188274, 18219, 17719, 23168, 141810, 71390,
    96426, 182393, 68804, 45104, 71046, 91859, 38731, 29478, 180773, 60364, 149882, 53530, 175067,
    136124, 80741, 59987, 1185, 30973, 84815, 201293, 218669, 121752, 64192, 29948, 109210,
    200086, 217362, 2217, 19177, 65105, 189594, 196916, 182258, 137572, 81556, 102722, 86632,
    73415, 52653, 9975, 35747, 183154, 117861, 11134, 3132, 152037, 178376, 18795, 102957, 77118,
    10710, 19543, 163125, 185273, 115670, 164904, 108090, 80710, 38568, 60311, 18011, 73256,
    41196, 125170, 220854, 129864, 140401, 60928, 105921, 180939, 142121, 168040, 217345, 217434,
    106761, 205555, 138442, 188849, 114503, 79661, 80962, 10086, 130041, 28250, 65535, 127721,
    35603, 65294, 54235, 4047, 11706, 211323, 77467, 216853, 12176, 220864, 218705, 220356,
    220883, 178527, 79127, 197634, 220375, 119426, 12487, 210939, 69702, 179386, 220896, 152594,
    122742, 220913, 217729, 116374, 78164, 202346, 114772, 120224, 217863, 114803, 104162, 5735,
    123527, 191274, 62794, 220440, 161478, 161499, 75678, 72186, 37765, 139830, 218983, 98678,
    6763, 49377, 218051, 160190, 220572, 220932, 220949, 173519, 135659, 220501, 199854, 220526,
    30698, 220968, 58045, 58588, 172538, 220980, 200036, 201560, 187185, 221007, 141173, 50071,
    41944, 40213, 163101, 50253]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [40402, 16825, 187303, 6802, 44134, 22324, 31198, 39789, 38484, 33549, 70615, 59169, 25086,
    65120, 422, 44291, 173969, 95836, 44219, 16892, 167161, 18895, 218948, 68981, 17062, 24148,
    41244, 72673, 29617, 124997, 201960, 451, 7620, 69015, 43509, 64324, 91782, 73081, 137796,
    169496, 176725, 24298, 167249, 78813, 65042, 69406, 29919, 60069, 68032, 97928, 115338,
    151971, 84647, 141366, 164426, 221017, 92320, 92350, 52628, 9948, 20082, 170496, 129984,
    61728, 46198, 96316, 71271, 189251, 73632, 41314, 106799, 118826, 53284, 67097, 44067, 18871,
    205836, 13230, 202246, 27249, 212648, 75647, 57676, 182818, 219001]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [29, 40402, 16825, 95798, 38484, 422, 41111, 39789, 25167, 120519, 24097, 218948, 155305, 16892,
    127106, 167161, 73081, 25048, 149243, 17062, 18895, 124997, 162935, 137796, 136881, 7620,
    24522, 96404, 50865, 69406, 25585, 60229, 8255, 169496, 7759, 173969, 968, 41145, 45088,
    24148, 920, 7217, 51235, 115338, 119206, 141366, 167949, 84487, 151992, 52694, 96316, 114573,
    23133, 118826, 112423, 125834, 170560, 39978, 44067, 119577, 18871, 214860, 160690, 181351,
    36482, 221026, 149912, 55626, 152805, 202401, 211386, 212648, 105668, 221054, 172671]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [16808, 29, 6802, 25002, 44134, 22324, 59363, 22535, 24097, 167153, 38484, 212450, 184545,
    25048, 28431, 150991, 68981, 31297, 40444, 17677, 137796, 1158, 69015, 45140, 29405, 109500,
    52375, 88013, 67097, 24298, 167249, 1133, 78813, 68015, 128792, 202002, 84647, 71097, 151835,
    26480, 46704, 109524, 16590, 221056]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [29, 6802, 187303, 16825, 22324, 30860, 22416, 39789, 41111, 28431, 68981, 24097, 24026, 25048,
    184545, 25167, 212450, 154579, 422, 17677, 29367, 45140, 149243, 73062, 1158, 50865, 25585,
    162935, 169496, 201303, 52694, 70467, 125834, 41579, 109524, 24298, 68015, 128792, 159449,
    26480, 79929, 97938, 34825, 2345, 114573, 107826, 119058, 24800, 112441, 18871, 162382, 65601,
    110199, 165542, 150411, 203362, 211386, 211398, 221084, 6049, 172167, 221092, 135708, 105668,
    38374, 126743]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [29, 95798, 100709, 16855, 22251, 39789, 30860, 16825, 31423, 25102, 212450, 70601, 7043, 64955,
    78275, 17229, 59231, 24026, 91490, 43920, 192212, 25167, 65807, 137403, 29367, 70995, 41111,
    72666, 115027, 40418, 78659, 24097, 188274, 168387, 25640, 22982, 40781, 51339, 154579, 784,
    98758, 183035, 95989, 970, 160024, 164154, 7759, 100148, 188771, 140301, 40902, 7701, 504,
    8017, 119188, 59987, 891, 91647, 1168, 194697, 119816, 32008, 18358, 175842, 96117, 125063,
    118318, 96025, 78765, 97983, 175036, 34530, 50865, 78583, 17378, 51235, 69074, 71065, 7969,
    45089, 87419, 137838, 73107, 25585, 28711, 162935, 169496, 182393, 38568, 68804, 17719, 23168,
    17970, 38577, 72925, 920, 91849, 175271, 65339, 68454, 149243, 212141, 9699, 9726, 10900,
    53492, 46566, 220598, 182258, 183284, 52694, 46218, 211237, 23133, 136346, 11676, 125834,
    119577, 18871, 162382, 80710, 24522, 96404, 38731, 98173, 30973, 77185, 118718, 65396, 160359,
    24584, 128911, 2855, 53530, 38960, 34671, 213100, 51775, 121011, 65449, 45959, 169486, 34795,
    84855, 84699, 86270, 151992, 155806, 213151, 42655, 170387, 114503, 200965, 3290, 96705,
    68148, 192438, 52871, 170539, 96828, 146992, 100883, 62023, 183595, 152099, 54235, 170560,
    163125, 81097, 42050, 2598, 211323, 32354, 155919, 92524, 65601, 108088, 213082, 18011, 73256,
    10835, 109049, 121752, 19626, 86374, 60364, 115338, 109202, 149993, 9115, 164525, 200724,
    138005, 170291, 129885, 184959, 113325, 147646, 189594, 102504, 167949, 45512, 219100, 118509,
    120056, 82306, 10086, 130041, 152037, 178376, 11902, 10167, 179527, 106062, 41475, 66954,
    96745, 164976, 69615, 158942, 106068, 150003, 220812, 142248, 53196, 18795, 119058, 121601,
    147833, 82542, 99529, 93032, 138240, 11706, 41579, 157495, 112441, 43882, 106834, 180036,
    74636, 221109, 141426, 210939, 69702, 200260, 118601, 122742, 127028, 83371, 221133, 83471,
    177340, 4902, 221147, 78164, 140630, 5038, 108308, 114772, 211386, 211398, 13899, 36899,
    207866, 72601, 163526, 221161, 143981, 75315, 75366, 104162, 221084, 123430, 212880, 123527,
    56842, 33864, 221172, 184362, 208235, 182768, 37730, 220473, 37767, 72318, 139830, 172167,
    212113, 6772, 220932, 210986, 221197, 220526, 199897, 214116, 37869, 97384, 221214, 182869,
    30759, 105611, 58560, 133738, 129227, 141070, 133808, 105668, 141173, 196781, 146522, 221222,
    145398, 149193]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [59097, 40402, 22281, 79447, 25029, 25048, 76892, 167161, 140246, 136244, 95813, 27951, 155305,
    16892, 40524, 59490, 167136, 170063, 167835, 78180, 127328, 18895, 7620, 41145, 1185, 149842,
    24148, 538, 39839, 70656, 63937, 45079, 120846, 40948, 164161, 81857, 102957, 138299, 18849,
    17062, 18219, 173969, 45104, 65854, 98972, 59511, 137796, 60772, 64192, 2867, 60928, 52087,
    2259, 98266, 168040, 121923, 29751, 77467, 220375, 220921, 149912, 62525, 55626, 204522,
    114803, 30481, 221234, 221252, 58588]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [59097, 63766, 70615, 44306, 167161, 40524, 29352, 126885, 95813, 155305, 7113, 38517, 38541,
    140246, 141092, 76892, 63937, 127328, 44508, 64052, 167136, 167835, 146641, 41145, 135850,
    149842, 18895, 538, 39839, 45079, 200698, 7620, 164267, 64146, 64167, 45610, 990, 40948,
    59475, 51205, 43521, 101996, 101197, 122388, 18849, 22494, 17062, 170063, 1787, 173969, 65854,
    141750, 98972, 7206, 137809, 129255, 59511, 170189, 120886, 41196, 42556, 38668, 127789,
    61418, 2867, 121275, 60928, 151942, 9193, 26529, 176466, 92204, 125606, 137863, 101713,
    121927, 154646, 170404, 134545, 35482, 184326, 29751, 46322, 138299, 170671, 29761, 220375,
    220921, 149912, 213108, 216119, 97117, 212284]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [59097, 63754, 41974, 22324, 79447, 25029, 25048, 27951, 167681, 136246, 64167, 29352, 195338,
    167136, 45079, 39839, 68015, 77918, 107033, 78180, 40261, 25304, 164267, 18895, 200698, 45140,
    91720, 164211, 17677, 34446, 184675, 101717, 201303, 109524, 18219, 1158, 141750, 91867,
    44857, 60311, 180773, 158533, 121275, 99010, 81556, 128947, 92669, 185033, 11857, 93063,
    115670, 69380, 29761, 221279, 204522, 216119, 30481, 221234, 5790, 97117, 70144, 221293,
    221252, 221302, 84106, 126743]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63754, 41974, 33942, 79447, 63766, 25048, 167161, 126885, 31224, 141092, 95813, 38541, 136246,
    16917, 28388, 29352, 65838, 17022, 70615, 209, 140246, 68015, 107033, 195338, 135850, 76892,
    29539, 64167, 124870, 45079, 170063, 41145, 24554, 73039, 184675, 170207, 31529, 18895, 45140,
    91720, 60229, 34446, 51184, 17764, 8210, 66736, 99010, 124839, 45610, 26382, 1787, 8266,
    18245, 120799, 141750, 188652, 129255, 120886, 61336, 42556, 114259, 8777, 101996, 151942,
    24613, 26529, 176466, 137863, 183549, 101713, 97938, 105852, 80962, 185033, 101197, 146953,
    159128, 136920, 79475, 26330, 69380, 29761, 220375, 119427, 126176, 213108, 198385, 168546,
    161002, 5790, 200468, 221293, 27906]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [16808, 25002, 50275, 16868, 41974, 167110, 6844, 44134, 118221, 33961, 23989, 136244, 102061,
    101932, 16960, 127131, 120529, 59388, 59490, 126871, 196871, 67982, 221319, 65791, 78207,
    212450, 59363, 33606, 107659, 367, 40231, 145441, 167170, 31297, 126791, 158467, 242, 31910,
    17170, 388, 17157, 78553, 167192, 59342, 158910, 34062, 150991, 134152, 81432, 97546, 29919,
    188769, 129283, 184444, 91564, 203940, 22782, 119837, 157026, 129346, 146789, 96197, 78813,
    585, 195338, 68015, 40609, 17659, 784, 26395, 80772, 8270, 60026, 141255, 28001, 97865,
    128757, 187361, 24257, 1311, 907, 23221, 167314, 31991, 65959, 51280, 91620, 201978, 78780,
    134116, 24298, 68427, 28618, 86200, 1185, 50553, 18358, 43476, 1100, 41244, 221340, 119963,
    147582, 189225, 136564, 81701, 218592, 29948, 164297, 60392, 28740, 149303, 73473, 18993,
    35264, 221357, 189924, 26591, 198222, 92893, 164902, 45140, 73256, 118453, 218675, 188805,
    129864, 101047, 182247, 9749, 79929, 92168, 51775, 196916, 97555, 102294, 24653, 141388,
    154646, 138386, 155850, 160402, 23073, 125651, 86537, 219204, 19308, 23458, 65458, 23487,
    102741, 221367, 78962, 96759, 73988, 19405, 182288, 90057, 53046, 209874, 41539, 198914,
    221376, 175962, 185044, 113950, 65294, 82092, 203196, 122388, 97959, 185273, 26968, 102981,
    1856, 113382, 113325, 155330, 125584, 52173, 77245, 138368, 8945, 188570, 19293, 107282,
    47342, 138581, 138454, 147913, 11920, 221399, 109351, 35513, 23119, 196881, 10254, 52956,
    130211, 218635, 52275, 69337, 169914, 201911, 103064, 185199, 61939, 10405, 93337, 221409,
    24765, 10519, 210808, 70467, 108057, 74094, 31094, 134846, 62050, 29893, 109524, 39290,
    141116, 185281, 125471, 134297, 25772, 159018, 210731, 136853, 31701, 182374, 8554, 73793,
    107763, 167948, 31583, 20161, 182323, 109377, 127881, 35864, 100531, 114246, 220802, 136346,
    114436, 134814, 35623, 109500, 20413, 127145, 147990, 69380, 27021, 218701, 221426, 159852,
    12176, 221446, 130378, 221468, 170842, 221484, 219267, 189567, 188028, 169435, 221488, 154820,
    213395, 221519, 221521, 163442, 36151, 185657, 163482, 12796, 185672, 69770, 181218, 169594,
    218738, 204271, 221545, 42807, 181252, 71919, 36312, 221565, 90812, 217613, 12922, 150610,
    118022, 221581, 142899, 20651, 72589, 210924, 122604, 86890, 190683, 171214, 145861, 167475,
    192808, 221593, 169670, 152661, 210260, 138903, 152702, 118622, 149910, 126178, 106895,
    160758, 221615, 219611, 167508, 5052, 210310, 28838, 74985, 221621, 221640, 32769, 182588,
    187483, 221653, 202366, 160800, 221674, 221692, 101301, 107987, 93808, 203794, 197089, 143665,
    119787, 171531, 21195, 221696, 204643, 182659, 221722, 161093, 104085, 111025, 202492, 75336,
    5564, 221740, 108462, 48559, 180411, 153378, 221745, 48969, 6168, 111460, 221775, 221782,
    221793, 98570, 221816, 153720, 100250, 94727, 94766, 63211, 221827, 157064, 101487, 100954,
    221845, 221861, 139736, 139804, 154100, 27652, 186767, 128445, 95013, 221886, 186792, 49377,
    67686, 221897, 186817, 63468, 221904, 218092, 221934, 221941, 196474, 156539, 58209, 221955,
    221970, 83933, 67868, 95580, 221987, 222015, 200648, 208639, 219053, 16505, 203069, 146403,
    222026, 58767, 222044, 189536, 222051, 187677, 156343, 209145, 222065, 222083, 89610, 159972,
    222099, 218563, 58965, 222112, 67936, 210715, 134027]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [44107, 26, 59097, 40405, 79447, 22283, 97486, 71, 6802, 33549, 167161, 167136, 40286, 24051,
    22324, 50472, 50626, 203121, 25029, 38484, 167681, 30860, 203008, 58, 127365, 7423, 40288,
    553, 7379, 64166, 69148, 124997, 8126, 29380, 68086, 72947, 134048, 91685, 81440, 69406,
    18219, 17719, 18225, 91867, 1356, 86490, 84625, 18068, 60069, 84647, 164359, 84870, 151743,
    54522, 121041, 128895, 11706, 145730, 108198, 25528, 28071, 51343, 77004, 45017, 91715,
    127156, 120887, 23253, 108903, 119355, 87732, 31545, 51648, 71244, 1929, 45999, 137862,
    121942, 170378, 69485, 184788, 84588, 32253, 184822, 10549, 102957, 62028, 10642, 127934,
    88013, 54235, 145727, 10685, 32342, 67097, 134851, 147842, 71712, 122615, 165501, 36525,
    165521, 127028, 152724, 74890, 27249, 39462, 217746, 123305, 178788, 222137, 166907, 187650,
    203833, 141173, 39751, 77878, 140237, 167701]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [42308, 23969, 25008, 68782, 44123, 17202, 201943, 25086, 28652, 44182, 22983, 25048, 38717,
    24147, 1313, 1237, 60311, 34402, 1822, 38924, 1902, 180494, 167348, 202280, 152710, 143210,
    162181]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [42308, 44123, 149842, 64962, 70575, 39839, 25086, 17202, 168928, 22983, 40856, 69207, 7113,
    59782, 43447, 60311, 29645, 1822, 64192, 1902, 71335, 77118, 202280, 152710, 143210, 162181]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [42308, 23969, 68782, 179029, 59255, 22887, 28652, 184545, 70575, 25086, 40856, 42075, 84794,
    18596, 167348, 194259, 122230, 152710, 194527, 162181]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [23969, 68782, 179029, 59255, 24097, 25048, 22887, 17202, 168928, 22983, 39839, 40856, 184702,
    42075, 70575, 59782, 40332, 60311, 79616, 19268, 112443, 122230, 84794, 222152, 186316]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [22283, 6802, 71, 25029, 22324, 39839, 79447, 167136, 40856, 59348, 28431, 17202, 189639, 29367,
    97501, 188274, 149842, 33619, 41046, 77918, 167681, 187326, 118227, 68981, 24097, 182932,
    168387, 22535, 7573, 203121, 29626, 29380, 200629, 40288, 60311, 17677, 66650, 43447, 18219,
    40332, 183740, 115143, 65985, 59235, 59782, 68804, 91685, 44489, 168930, 120345, 29686,
    120741, 211165, 25462, 108820, 124997, 216269, 59925, 84647, 78221, 17719, 7776, 128792,
    26480, 2521, 86185, 80741, 91867, 189883, 108903, 51648, 87701, 71097, 151835, 84870, 184777,
    217345, 69485, 19268, 19885, 52653, 170504, 26235, 10380, 34902, 195428, 112443, 18068, 60069,
    180773, 164279, 1466, 64192, 23267, 121799, 42568, 9115, 200086, 129885, 35310, 142140,
    201895, 158555, 208785, 102715, 115484, 217434, 222162, 192519, 52628, 86673, 9975, 138442,
    66445, 164764, 74258, 81891, 61180, 218414, 82026, 169024, 185213, 217192, 18807, 134635,
    128895, 88013, 38863, 47699, 1158, 71046, 18225, 45213, 1843, 169043, 149882, 91889, 60888,
    217362, 105921, 23064, 182258, 219100, 187786, 185009, 46156, 184502, 82237, 218623, 20180,
    54464, 43683, 87935, 207435, 118550, 44042, 68187, 169522, 125348, 122011, 167901, 39194,
    212425, 102957, 62028, 71229, 121601, 127920, 54235, 145727, 11706, 67097, 99766, 222187,
    218734, 192718, 69739, 165319, 4672, 27164, 103566, 207671, 165501, 165507, 165521, 127028,
    150411, 13566, 74962, 152864, 139127, 179392, 118062, 165676, 202396, 185991, 36975, 153162,
    126196, 122920, 222197, 181573, 222218, 222231, 111431, 222249, 150327, 222258, 222278,
    222295, 186557, 210527, 197713, 6486, 6708, 27680, 218051, 49431, 148803, 57723, 176127,
    189469, 222308, 111806, 218220, 168313, 206205, 219056, 218911, 58501, 187185, 189535, 222324,
    222351, 141173, 39751, 167701]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [59097, 59125, 44123, 58, 97484, 33549, 38484, 40405, 22695, 70575, 103, 38496, 167135, 76849,
    59169, 40872, 127365, 70656, 68086, 40777, 22438, 95836, 124870, 101954, 68032, 167161, 64272,
    167797, 187716, 87605, 59756, 107925, 17830, 65077, 59959, 151743, 28071, 91715, 203008,
    71244, 164359, 32253, 10685, 145730, 147842, 163987, 40286, 17151, 51343, 28937, 77004,
    101940, 80710, 45104, 141803, 44514, 51058, 65388, 120887, 23253, 125170, 164395, 151971,
    125186, 34962, 114352, 151866, 64452, 45999, 137862, 184788, 184822, 87823, 20082, 79735,
    32651, 42390, 10549, 77118, 218705, 217532, 219017, 157666, 222367, 88680, 36525, 152724,
    143210, 101761, 47901, 75434, 222137, 49550, 83705, 219080, 205465, 187650, 192127]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [59097, 59125, 58, 97484, 115027, 38484, 91490, 33549, 25048, 22695, 64007, 212787, 167215,
    70575, 50472, 22438, 70656, 95836, 22608, 127365, 124870, 40872, 90681, 17468, 101954, 17492,
    40286, 80710, 27982, 50814, 59756, 175936, 17229, 17151, 28937, 38568, 45104, 45021, 31356,
    149929, 141795, 65077, 198740, 125635, 151743, 19977, 108090, 163987, 29173, 51343, 24126,
    167251, 45239, 160024, 102126, 128777, 218669, 151971, 125186, 34962, 73509, 155834, 19736,
    189594, 18653, 182313, 33795, 194769, 10418, 71676, 77118, 182506, 218705, 12861, 165542,
    222374, 161610, 113572, 95096, 67757, 222389, 183113, 200619, 187650, 192127, 162241]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [44107, 59097, 40405, 30860, 167161, 22695, 33549, 58, 31254, 64007, 38484, 134048, 127365,
    179029, 25048, 68032, 68086, 17619, 118254, 50472, 86490, 44784, 40286, 553, 164359, 163987,
    167251, 45017, 64272, 91715, 91842, 65045, 203008, 141803, 51058, 71244, 45999, 137862,
    151743, 220549, 19977, 90753, 222408, 79735, 145730, 84786, 77004, 24147, 112347, 18375,
    44514, 72947, 69148, 120887, 164395, 151971, 100813, 34962, 64452, 179506, 73361, 184788,
    184822, 87819, 99513, 88269, 71712, 222428, 205817, 64615, 151698, 222442, 222137, 33240,
    222389, 49550, 83705, 187650, 203833]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [59097, 23960, 30860, 16824, 40405, 58, 25048, 31254, 91490, 184545, 64007, 70575, 127365,
    124870, 176243, 22608, 103, 50472, 222453, 70969, 42011, 69070, 176624, 24026, 59255, 45021,
    50865, 160024, 65045, 17229, 77004, 80710, 38568, 29478, 22757, 51058, 34962, 18634, 92331,
    10940, 182313, 19977, 190297, 3458, 78867, 28937, 24147, 73151, 18011, 195326, 69148, 18418,
    45625, 128911, 184907, 45891, 189594, 172820, 107225, 30020, 46776, 33795, 73595, 109586,
    61905, 24731, 53085, 10549, 99513, 138240, 145730, 175346, 84786, 115849, 195660, 64615,
    74541, 12951, 151698, 202304, 222472, 55659, 222488, 222509, 222374, 95096, 67757, 89001,
    156294, 162241]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [44107, 59097, 23969, 25008, 22283, 40405, 6802, 97486, 68782, 71, 33549, 79447, 25029, 58,
    30860, 70575, 59255, 59442, 179029, 40856, 25048, 64007, 167153, 127365, 193027, 40286,
    203121, 184545, 134048, 68032, 79757, 167681, 42075, 7379, 51058, 64166, 7423, 553, 24363,
    91685, 50929, 44784, 69148, 167251, 45106, 45017, 124997, 86217, 8126, 50472, 184702, 77004,
    1313, 141803, 119355, 31545, 25528, 86189, 91715, 81440, 69406, 72947, 18418, 114343, 2798,
    71244, 137862, 88055, 19977, 54522, 121041, 54235, 145727, 53380, 54252, 145730, 163987,
    28071, 24147, 87668, 18375, 23185, 44514, 79616, 1843, 70852, 201895, 98025, 184788, 35024,
    184822, 114379, 107225, 79986, 9935, 87819, 192559, 107826, 35663, 88013, 32342, 71712, 84786,
    54600, 152178, 127028, 152726, 202304, 222512, 185991, 186312, 30643, 49550, 176127, 189469,
    57764, 133271, 15837, 83705, 187650, 156294, 203833, 141173, 91483, 167701]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 167136, 65002, 22324, 29380, 25382, 203008, 22983, 151743, 32253, 11706, 86490, 18068,
    50626, 120887, 187423, 84588, 93403, 10685, 122615, 152710, 74894, 123305, 178788, 166907]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [24097, 167136, 86490, 22324, 29380, 25462, 151743, 11706, 59782, 200879, 91842, 18068, 23253,
    71097, 182258, 84855, 109082, 19268, 115484, 66445, 79735, 88269, 10685, 165542, 74890,
    123305, 148803, 222389, 166907]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 65002, 51278, 29380, 22320, 22679, 25382, 151743, 200879, 50533, 17735, 18068, 23253,
    19016, 84855, 109082, 187423, 19268, 93403, 10685, 152710, 74890]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [22263, 64937, 65002, 24097, 98113, 31254, 29380, 64047, 44489, 22320, 27973, 25462, 78348,
    51278, 28892, 22679, 17735, 61287, 119803, 71097, 84855, 151750, 19268, 11676, 160145, 151698,
    140905, 58632]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [59097, 23960, 40405, 6802, 30860, 58, 22324, 25048, 70575, 127365, 59255, 179029, 33982, 31254,
    29367, 184545, 64007, 406, 28892, 189639, 40856, 33594, 24097, 124870, 27952, 103, 6990,
    59411, 59235, 22608, 17229, 118227, 77918, 7573, 64047, 70969, 8206, 68981, 50472, 195326,
    44784, 44489, 66650, 69148, 24363, 164256, 91685, 51058, 124997, 51278, 8126, 28431, 77004,
    45017, 60311, 113049, 187326, 17719, 200879, 1313, 69070, 22757, 120741, 189207, 890, 18037,
    87423, 18375, 23185, 25462, 69406, 193230, 72947, 66163, 146690, 151750, 46776, 25528, 43447,
    80741, 91867, 65045, 86217, 119355, 222533, 180773, 207364, 71097, 91889, 2087, 198858, 26480,
    138328, 45999, 137862, 182258, 78044, 109082, 84870, 184777, 179506, 73545, 51627, 19268,
    220549, 184822, 88055, 151167, 10940, 19977, 192519, 192559, 185369, 222408, 66445, 78867,
    18807, 134635, 99513, 65300, 128816, 145730, 67097, 86805, 175346, 93114, 71712, 59782,
    119188, 1158, 73151, 18418, 1843, 125446, 182224, 151971, 200163, 129840, 18530, 184969,
    102369, 60888, 70870, 184907, 45891, 142140, 66182, 64452, 84855, 174679, 92331, 107225,
    185009, 71460, 101116, 190297, 73609, 185104, 218623, 42711, 109411, 190121, 24731, 53085,
    82030, 2521, 69363, 185213, 185400, 107826, 127941, 88269, 39952, 80809, 53447, 112443,
    213012, 84786, 222548, 152178, 190379, 195660, 64615, 74541, 115994, 185478, 222568, 209993,
    156382, 55431, 222579, 160145, 165521, 151698, 200358, 222509, 171582, 65690, 94088, 162538,
    186316, 100351, 148803, 57689, 49550, 176127, 189469, 189570, 111806, 15844, 156294, 126665,
    105708, 133903, 76697, 222349, 76806, 222596]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [44107, 68782, 71, 23969, 22283, 16824, 59442, 79447, 134048, 167136, 25029, 24051, 210786,
    50929, 167161, 33549, 40332, 68032, 29380, 167681, 553, 91715, 54522, 163987, 40286, 18219,
    86189, 18068, 141803, 118254, 115484, 90753, 87819, 121041, 88013, 145727, 11706, 127028,
    202304, 179392, 185991, 80999, 186334, 222231, 57723, 15837, 83705, 187650, 206990, 39751]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [29, 167712, 25029, 16824, 71, 95796, 149842, 59356, 42011, 115143, 98923, 61905, 128895, 154,
    29380, 80710, 18219, 184645, 18011, 183740, 120345, 9115, 187786, 107331, 138240, 4672,
    171253, 209219, 56348, 113572, 133885, 105751]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [167712, 44107, 68782, 25008, 79447, 39820, 25029, 127336, 117524, 59178, 50929, 134048, 68032,
    42075, 78348, 44905, 91715, 65179, 184426, 168436, 54522, 91312, 163987, 40286, 27973, 61287,
    87668, 2798, 73238, 187786, 184788, 51881, 187436, 9889, 69490, 87819, 121041, 12382, 165676,
    185991, 140905, 83705, 58632, 192116]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [29, 167712, 44107, 16824, 95796, 68782, 120502, 25077, 17297, 78348, 26382, 1069, 61287, 60006,
    22514, 34732, 119045, 138244, 171253, 20786, 219550, 105753]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [29, 118221, 97484, 25048, 184545, 136246, 29352, 97501, 33982, 70995, 124870, 167215, 192212,
    149842, 29367, 31423, 17229, 212450, 41111, 24097, 96197, 119188, 38568, 38610, 1100, 1311,
    18225, 45021, 45140, 38731, 69070, 160024, 23185, 175271, 68015, 18011, 140291, 175250, 7435,
    7614, 24554, 97908, 50588, 99315, 33570, 90681, 195324, 70969, 666, 102126, 154579, 77926,
    150991, 504, 25585, 91823, 162935, 141810, 188771, 34476, 18311, 24126, 30973, 84815, 91702,
    25304, 24571, 222615, 51356, 128792, 17677, 65985, 105866, 200879, 7969, 188644, 91867, 87423,
    50865, 184240, 200675, 175036, 31529, 59738, 69148, 73151, 167240, 195338, 184727, 81432,
    41165, 17764, 7462, 194718, 24190, 97509, 68804, 28725, 80710, 25462, 18418, 61336, 18482,
    202002, 109210, 51648, 159449, 9115, 118718, 136604, 200724, 128911, 8777, 222624, 222649,
    34732, 9722, 178332, 108545, 26480, 10900, 32421, 222670, 51775, 65105, 201895, 169486,
    109552, 77245, 66394, 125623, 45512, 180825, 73258, 118449, 180773, 2716, 1843, 25979, 114306,
    51962, 190009, 71097, 200086, 91889, 129579, 158533, 184959, 102369, 77049, 2943, 113325,
    46489, 201875, 105921, 142360, 180939, 73793, 189594, 18617, 46704, 34825, 86539, 220549,
    61653, 53705, 102425, 136124, 109291, 93225, 187449, 11882, 26766, 66933, 47597, 96705, 47613,
    168464, 61905, 194769, 167901, 136346, 114438, 134814, 74094, 18807, 71229, 203929, 138240,
    122148, 151286, 157495, 219177, 121799, 210731, 53530, 138368, 97938, 219192, 201303, 81556,
    200190, 42655, 134545, 80962, 183154, 92669, 86690, 185033, 200951, 93211, 68878, 178376,
    52792, 28250, 93263, 147951, 99594, 41475, 90003, 159128, 32605, 130316, 43683, 160109,
    130335, 101828, 147702, 107331, 105997, 200136, 174095, 66586, 43833, 201911, 30170, 2521,
    10418, 101743, 122340, 106006, 93337, 185400, 107826, 194794, 150577, 67051, 121084, 134635,
    183593, 152099, 26312, 42105, 82538, 127941, 19560, 2598, 2616, 40606, 216337, 101870, 140395,
    69380, 88318, 29948, 149882, 150921, 174311, 18634, 79661, 97636, 3084, 33832, 92765, 47037,
    96337, 167388, 68148, 192438, 109377, 106068, 213288, 53941, 207427, 217118, 217377, 125713,
    109433, 85084, 90093, 11497, 185213, 222686, 126912, 115768, 200247, 66601, 71676, 169083,
    19543, 213066, 109524, 43882, 216853, 117861, 82306, 73621, 130041, 73971, 121601, 163125,
    54560, 62096, 178527, 54820, 145770, 221279, 36030, 140590, 214493, 202151, 219357, 219361,
    122425, 12643, 200309, 222694, 85262, 200333, 219418, 207548, 55135, 88517, 199106, 165293,
    12824, 222704, 120462, 36220, 118002, 204271, 27164, 27174, 209993, 135112, 221565, 90802,
    118022, 148184, 83163, 148194, 91139, 185738, 156382, 221581, 185752, 222735, 210914, 222737,
    222766, 222770, 222788, 13183, 199197, 162451, 171253, 165521, 143108, 122742, 165542, 24879,
    20815, 222814, 103648, 13418, 219565, 222816, 222845, 23687, 152768, 222859, 190827, 141475,
    39462, 13509, 5038, 75125, 222869, 160278, 103798, 5183, 182597, 222894, 213108, 222906,
    202401, 119497, 110587, 222914, 120224, 216119, 186083, 222931, 157936, 211398, 186120,
    221692, 222953, 143541, 186158, 222967, 143630, 93808, 5330, 156889, 158062, 99905, 37003,
    110829, 211496, 21233, 222989, 143803, 110856, 159962, 223007, 223015, 223028, 122995, 182669,
    56416, 143981, 223053, 126227, 199417, 163646, 223067, 67448, 176061, 223084, 201835, 215845,
    223090, 223108, 223121, 223149, 48557, 223158, 223169, 80999]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [212618, 163870, 221234, 223189, 111304, 5790, 204917, 161499, 56993, 223200, 173348, 183983,
    6049, 199532, 222249, 98531, 199558, 215373, 132345, 200468, 111460, 173828, 223226, 200840,
    104676, 106249, 213884, 15238, 37530, 204993, 37544, 153720, 211880, 197205, 63211, 137248,
    153745, 24915, 113572, 181775, 206687, 94793, 223236, 101808, 200515, 223250, 189670, 75871,
    94886, 37712, 195022, 181896, 33167, 153936, 15471, 223273, 212283, 126528, 144704, 139744,
    6528, 223288, 212104, 6708, 223310, 43331, 98678, 220932, 220112, 220140, 210986, 105217,
    135659, 223315, 223328, 223348, 220155, 202749, 186895, 137345, 223375, 148923, 223390, 16153,
    76355, 23843, 79552, 221214, 37969, 223404, 112016, 112038, 223410, 221955, 146304, 166811,
    58284, 199963, 183113, 133678, 85529, 221987, 41876, 183527, 218242, 112213, 87277, 200619,
    223427, 149015, 105571, 182161, 140141, 146363, 223450, 223459, 187129, 63675, 200052, 187154,
    223485, 222044, 223495, 106354, 223508, 210769, 33497, 84072, 149139, 133885, 218523, 76697,
    22074, 84084, 180149, 222351, 145406, 38430, 80656, 41944, 67921, 218298, 223528, 223541,
    149193, 223561, 220348]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16808, 30867, 79447, 95796, 6802, 25000, 22324, 41974, 44130, 39839, 31890, 31224, 167136,
    167681, 67982, 115027, 77918, 91490, 42011, 50472, 70702, 59363, 22608, 221319, 188274,
    101932, 41046, 22784, 170025, 158467, 44471, 126869, 28431, 24026, 40856, 107659, 118227,
    168930, 59388, 17411, 60311, 72825, 8266, 223579, 17924, 129415, 59356, 124956, 194029, 40609,
    126791, 134431, 149929, 42423, 28029, 201851, 8349, 68981, 31297, 1158, 65959, 167840, 216269,
    59925, 23244, 78221, 17719, 73107, 44489, 200629, 141084, 168387, 59782, 24298, 38577, 129363,
    119963, 200152, 32479, 29173, 31991, 1185, 69015, 43498, 97538, 10859, 194058, 198740, 158555,
    18653, 146861, 43476, 45104, 17970, 31356, 84462, 183740, 169043, 87701, 136773, 45656,
    218675, 178405, 169899, 24208, 60888, 182247, 219100, 121385, 102715, 69485, 23073, 184291,
    101220, 74258, 47149, 53871, 196889, 149428, 109411, 90057, 53046, 10380, 34902, 109500,
    60682, 38863, 61254, 53447, 155428, 112443, 185273, 93063, 164904, 28937, 43447, 18358, 60026,
    187913, 218592, 18993, 129864, 198858, 114352, 142121, 125584, 34777, 78797, 223591, 125651,
    43667, 42268, 106054, 130296, 52871, 68187, 218635, 209874, 122011, 103064, 169024, 24782,
    24463, 121624, 28594, 54235, 11706, 47646, 39290, 213082, 213012, 128010, 192718, 219381,
    223604, 181151, 223620, 223641, 223663, 69739, 12796, 4672, 218738, 223677, 150127, 13053,
    223685, 190683, 165472, 181381, 183897, 127028, 223710, 4902, 78164, 155276, 79241, 5052,
    36975, 153162, 153175, 32875, 171531, 21195, 223721, 75364, 222374, 123527, 48666, 104247,
    101429, 97185, 221782, 97730, 111651, 139830, 49302, 41830, 179347, 166750, 203658, 30759,
    97395, 58134, 223734, 197739, 58209, 223745, 223765, 219056, 223778, 162099, 223793, 221056,
    133927, 40213, 95751, 222112, 210715]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [59097, 44108, 50275, 22283, 71, 25029, 17202, 31910, 65008, 167184, 23989, 212787, 163968,
    22393, 22494, 158910, 29380, 70656, 29405, 120741, 59756, 45079, 1237, 29478, 40444, 102957,
    9574, 82092, 26968, 18219, 167312, 27982, 41244, 45068, 128777, 2737, 155834, 66801, 84870,
    201987, 32056, 102981, 13167, 220913]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [44108, 50275, 167110, 16824, 25029, 39789, 63841, 30860, 78726, 22494, 29380, 65008, 64955,
    22393, 163968, 65838, 212787, 162914, 44439, 59756, 22502, 1237, 34487, 147562, 45079, 7664,
    31360, 156438, 189225, 183750, 10167, 31074, 125851, 26330, 102981, 18219, 27982, 128777,
    73304, 120371, 42568, 66801, 151528, 46232, 96828, 99683, 100883, 24800, 155919, 60726, 65601,
    108088, 223813, 145821, 110197, 74871, 140630, 48368, 191222, 211139, 215803, 212679, 221293,
    105670, 187223, 159418]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [42307, 16824, 167110, 50275, 71, 25029, 70575, 30860, 23989, 6844, 31254, 16960, 65791, 24257,
    44439, 242, 164256, 102061, 154, 59149, 167192, 40462, 222453, 59255, 29380, 78813, 65045,
    34016, 210073, 69120, 134116, 17170, 18037, 29478, 34504, 115143, 120741, 23221, 80772,
    189225, 195428, 18219, 167312, 24147, 41244, 69406, 29919, 18068, 120345, 28001, 115327,
    115329, 223832, 184907, 127847, 84870, 92331, 160402, 20161, 2455, 119917, 169522, 32310,
    190113, 137633, 53085, 61939, 10405, 78867, 35153, 10549, 99515, 113950, 81282, 60726, 26968,
    200291, 12861, 222472, 36990, 212729, 206205, 210679, 58767, 67936]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [44108, 42307, 16824, 100711, 23989, 44439, 78726, 30860, 65838, 120502, 65008, 222453, 163656,
    59149, 120531, 167192, 34504, 22393, 147562, 59255, 40462, 120741, 156438, 134116, 146992,
    18037, 96117, 7664, 65339, 29919, 31360, 51278, 18292, 189225, 26382, 7768, 44905, 164256,
    42400, 44857, 65045, 1169, 8210, 178364, 84534, 149993, 127847, 99255, 92331, 10167, 96828,
    119917, 12012, 93382, 99515, 190145, 125851, 81282, 96936, 60726, 77995, 110197, 223855,
    190814, 215803, 210480, 212729, 214141, 154451, 200070, 76627, 158873, 223859, 162212, 16763]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [44108, 100711, 95796, 33942, 63754, 30860, 39789, 16824, 70702, 65807, 212787, 31224, 50402,
    24026, 40418, 59388, 17022, 115027, 64955, 209, 172725, 65838, 25102, 135850, 22502, 31890,
    78726, 34011, 91490, 78275, 41042, 65008, 188274, 168387, 66041, 64167, 40860, 8266, 162914,
    115047, 44721, 200698, 44907, 100148, 149929, 184683, 26382, 95989, 78583, 50900, 44489,
    124956, 168930, 51184, 100165, 44826, 96014, 17970, 45089, 175800, 96025, 71065, 120774,
    96404, 164211, 60311, 96143, 119816, 194029, 117582, 41180, 7664, 73107, 40902, 59475, 29539,
    32008, 8210, 992, 34530, 120799, 81658, 1168, 31360, 68454, 156438, 189225, 200152, 29173,
    59782, 28937, 23168, 38577, 59987, 173990, 24522, 91720, 44857, 34348, 147562, 28711, 223879,
    169043, 10885, 2855, 213100, 8879, 23346, 53541, 10167, 200965, 2443, 130107, 12012, 216276,
    54253, 125851, 155919, 96936, 60726, 43447, 31356, 114284, 43498, 96117, 65339, 189215, 89759,
    81750, 81690, 19626, 79902, 164370, 213166, 149993, 162303, 77185, 10859, 212141, 73166,
    24584, 8830, 125506, 2182, 101647, 38960, 151942, 24613, 46566, 129454, 65449, 183284, 120032,
    46923, 136881, 10086, 114573, 190090, 28213, 172951, 106054, 175978, 152082, 20406, 119058,
    190145, 11706, 79475, 46311, 155428, 43864, 211323, 24800, 112441, 93101, 162382, 39299,
    213082, 60026, 178364, 109049, 218669, 1449, 157263, 107052, 169899, 52042, 185004, 183061,
    164574, 176466, 142140, 121316, 53554, 102504, 34777, 34795, 121385, 151992, 102707, 92331,
    18653, 89831, 114511, 78994, 26667, 52694, 197814, 54415, 120056, 159586, 114517, 151039,
    30078, 175873, 97676, 88099, 96745, 196889, 130296, 149428, 52871, 217485, 10493, 130121,
    100883, 157384, 138224, 60682, 88255, 99529, 93032, 121633, 54235, 147990, 26330, 81115,
    108088, 74636, 214869, 69702, 200260, 118601, 219343, 203643, 219381, 181192, 223663, 223900,
    142955, 110106, 13089, 126127, 129050, 110197, 143057, 127028, 131047, 223911, 177340, 136443,
    157816, 223925, 201819, 204522, 13899, 72601, 200401, 75315, 223944, 75366, 32991, 212880,
    191222, 123527, 48677, 75570, 56842, 154903, 33864, 204971, 223960, 112741, 101429, 215803,
    212679, 132684, 37730, 37767, 111651, 221293, 139830, 212113, 139927, 37869, 198165, 114099,
    128483, 223972, 97384, 203658, 182869, 30759, 223996, 84106, 133927, 141173, 50071, 196781,
    89534, 50175, 126743, 40213, 224010]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [16808, 22251, 79447, 25029, 41974, 22324, 22393, 67982, 167136, 126871, 22982, 68969, 176619,
    167681, 1158, 77918, 27982, 39839, 78180, 40261, 91608, 65913, 173978, 183035, 40462, 175842,
    1237, 91849, 164146, 73039, 59756, 118772, 183750, 102981, 45079, 24298, 18358, 920, 97546,
    129255, 121138, 87701, 99347, 125578, 149348, 198740, 115564, 164616, 54464, 29893, 93063,
    115670, 69248, 224023, 224037, 83371, 140630, 48111, 119628, 30481, 221084, 214342, 208235,
    70144, 220051, 220190]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [22251, 79447, 16855, 41974, 22263, 22393, 167192, 141092, 70601, 117524, 126885, 76892, 126871,
    28388, 16917, 68969, 25167, 59231, 31254, 43920, 124839, 27982, 91608, 176619, 137403, 38541,
    22982, 69074, 126791, 189726, 1158, 7768, 65355, 28104, 184238, 34446, 164146, 40462, 1237,
    91849, 51235, 59813, 8017, 18292, 73039, 99347, 26529, 140246, 7759, 45610, 51339, 1787,
    60212, 141750, 168829, 137838, 129255, 120886, 201132, 118768, 114269, 120371, 99389, 65396,
    160359, 170291, 66736, 51816, 19785, 137863, 105842, 79965, 146953, 151225, 43667, 164616,
    109356, 136920, 41579, 42050, 29893, 69248, 67283, 182613, 48111, 221084, 188515, 153627,
    212261, 180416, 97394, 223734, 124641]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [16808, 42307, 25000, 41974, 22324, 22393, 38541, 167192, 124839, 117524, 126869, 67982, 163656,
    59149, 78333, 17411, 167681, 189726, 167786, 40261, 127409, 40462, 7768, 45104, 18037, 158467,
    65045, 44507, 77918, 31297, 22608, 134431, 1158, 17349, 184656, 87904, 109500, 60704, 121706,
    59255, 24298, 1185, 164256, 108781, 25215, 17430, 120741, 187913, 119355, 125218, 18993,
    18530, 9126, 46578, 19205, 23073, 3542, 39290, 224037, 13053, 97730, 208235, 70144, 220051,
    223734, 158873, 221064, 16763, 22204]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [16808, 22263, 31254, 259, 167192, 78333, 68969, 117524, 141092, 163656, 50472, 76868, 76892,
    124839, 126885, 38541, 22608, 127409, 541, 22805, 167681, 167786, 135888, 7768, 137403,
    158467, 40462, 44507, 77918, 183035, 1158, 173978, 18037, 22982, 22995, 1787, 44927, 17349,
    17378, 8036, 80752, 99389, 109356, 138597, 60704, 28431, 59255, 45610, 189726, 164256, 120752,
    141750, 17735, 108781, 129255, 25215, 17430, 189820, 120886, 118768, 189893, 149303, 125222,
    18993, 51992, 160359, 170291, 66736, 92061, 121879, 19691, 125578, 46578, 137863, 78797,
    141388, 76973, 79965, 145568, 73963, 201783, 3542, 2563, 121706, 190254, 69248, 119628,
    216845, 212261, 214342, 223734, 158873, 221064]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [167712, 16808, 41974, 95796, 25000, 6802, 22324, 16824, 44130, 30860, 42011, 16960, 67982,
    31224, 163656, 242, 187729, 167786, 70698, 77918, 25077, 103, 154, 120531, 31254, 28431,
    158467, 134050, 188274, 31297, 17297, 68981, 40856, 118227, 98923, 120502, 59388, 155721,
    30944, 200629, 194029, 65886, 188291, 129415, 59255, 126791, 27973, 69120, 18037, 69406,
    29919, 17430, 29605, 34504, 164256, 120774, 91720, 61287, 188671, 97546, 65045, 17349, 34016,
    78221, 59782, 1169, 91564, 134116, 8266, 17735, 184645, 129363, 28001, 200152, 184985, 149902,
    11916, 32310, 42711, 66559, 109500, 10549, 1158, 26382, 40462, 7770, 42400, 137833, 22757,
    189207, 119355, 189225, 115327, 192479, 87701, 134640, 18993, 125526, 112848, 127847, 125584,
    45430, 198746, 73238, 96171, 92331, 19268, 42264, 53790, 96759, 130294, 141956, 3875, 74310,
    137633, 103064, 61939, 91464, 119045, 12012, 121071, 99515, 134431, 43447, 69015, 65383,
    221340, 40014, 81690, 115329, 182224, 73304, 60888, 38941, 8554, 19177, 142140, 97555, 78797,
    68485, 184777, 179506, 102715, 23073, 125651, 74258, 92804, 208848, 82413, 90057, 34902,
    200222, 69363, 43751, 39194, 200226, 114246, 93032, 200291, 221488, 40689, 160521, 213533,
    221521, 224056, 224069, 222568, 130795, 218738, 12861, 88637, 20651, 12951, 110106, 190683,
    192808, 200358, 36990, 153162, 32873, 21195, 107439, 224088, 199379, 200401, 75315, 186266,
    101429, 94606, 132509, 112810, 120303, 104846, 194581, 41830, 214141, 198177, 223734, 166759,
    16403, 223765, 58501, 21995, 200070, 156294, 189536]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [30867, 23960, 167110, 50275, 23989, 221319, 70575, 58, 65836, 65791, 78207, 6844, 102061,
    179029, 24026, 29380, 17411, 167168, 31890, 17170, 107659, 77004, 23221, 91490, 18219, 17719,
    115143, 210073, 2554, 24298, 907, 124956, 8750, 2087, 169899, 184969, 189924, 92168, 160402,
    11920, 196881, 3458, 195428, 93382, 207563, 223620, 223663, 224108, 185672, 4672, 223721,
    56348, 224127, 200502, 58767]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [30867, 221319, 65838, 70575, 22502, 91490, 59411, 175825, 65791, 31890, 107659, 216269, 119001,
    42423, 17411, 24026, 42331, 168387, 59356, 50900, 43811, 23221, 146992, 96117, 124956, 201851,
    158555, 149428, 31074, 24298, 19576, 149929, 43498, 44857, 18375, 73107, 17375, 210073,
    125222, 218356, 8875, 46578, 121316, 99255, 201987, 18653, 179769, 88166, 24463, 176486,
    93382, 223663, 224108, 224132, 4672, 223677, 20611, 153175, 223721, 161027, 176350, 223944,
    199544, 215803, 210480, 203658, 30759, 97395, 41859, 162099]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [59097, 59122, 23960, 23989, 25008, 6844, 78207, 50275, 70575, 65791, 58, 129346, 127131, 6990,
    27952, 193230, 8206, 102061, 91490, 50350, 77004, 210073, 78348, 167168, 59411, 1069, 78813,
    189924, 115616, 109035, 196985, 2554, 185064, 93382, 20786, 199449]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [30867, 63754, 38541, 65838, 50350, 167730, 259, 22433, 17144, 40879, 59411, 91490, 17170,
    117524, 6844, 126885, 179029, 77004, 159075, 17409, 27952, 216269, 70575, 24026, 65791, 22502,
    50900, 23221, 44761, 146992, 59356, 86468, 124956, 43811, 78348, 167281, 17709, 43614, 193645,
    189924, 127621, 6990, 19576, 907, 1069, 96117, 73107, 192248, 201851, 125222, 2087, 169899,
    158555, 125636, 73963, 10196, 149428, 113876, 4672, 224153, 67386, 186194, 186239, 200820,
    223721, 217165, 176350, 223944, 199449, 15052, 199544, 200502, 41859]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [167712, 72365, 33942, 63754, 95796, 30860, 16824, 42011, 70702, 167730, 31224, 259, 67982,
    17022, 22433, 65838, 135850, 31254, 59411, 163656, 28431, 187729, 117524, 134050, 154, 24026,
    40879, 188274, 22740, 38541, 320, 42331, 209, 78728, 31297, 77918, 91490, 7137, 127409, 59356,
    22502, 124839, 167786, 59255, 149223, 175825, 17297, 120502, 25102, 26382, 8266, 44905, 18037,
    120774, 72448, 50900, 100368, 115047, 129415, 118235, 17430, 124956, 34139, 117582, 78285,
    95989, 91720, 17349, 216269, 200698, 45089, 96143, 188291, 201851, 76892, 134431, 96014,
    155721, 65886, 71065, 41180, 19576, 1158, 40462, 22919, 45106, 149929, 108781, 184656, 192246,
    167289, 29539, 17709, 189726, 7768, 17970, 164256, 120799, 17735, 96404, 164211, 188671,
    18375, 65045, 22765, 7340, 29445, 223879, 119355, 118772, 164370, 134640, 2855, 121879,
    142182, 137633, 93382, 93412, 78221, 173978, 80741, 120752, 96117, 73107, 34348, 189207,
    79880, 120901, 169043, 19626, 189225, 115327, 115329, 192479, 114269, 8750, 51531, 92061,
    183050, 125578, 8879, 149902, 52705, 120032, 10086, 114573, 190090, 53790, 29722, 149428,
    107318, 179769, 42711, 66559, 85016, 180906, 82437, 61981, 90099, 12012, 182466, 175978,
    152082, 109500, 176486, 60682, 59782, 23168, 173990, 31356, 43498, 44857, 65339, 7232, 17375,
    178364, 65383, 221340, 81690, 125222, 218356, 18993, 157263, 107052, 9126, 24586, 72480,
    112848, 38960, 151940, 213100, 19691, 46578, 176470, 121316, 198746, 73238, 167332, 122317,
    81543, 141388, 155806, 151528, 114511, 26667, 193263, 198896, 65492, 106715, 134763, 10167,
    99606, 41301, 92804, 73963, 141956, 224169, 82413, 197779, 115616, 103064, 200222, 69363,
    192458, 43751, 88166, 70460, 138224, 31074, 20406, 113064, 93032, 214841, 138655, 148039,
    74659, 224184, 119427, 69702, 200260, 118601, 200274, 130676, 199122, 224132, 224058, 130795,
    4672, 20611, 20651, 12951, 224194, 110106, 215147, 126128, 201819, 36828, 224210, 215251,
    36839, 212550, 153162, 5396, 223721, 217165, 224088, 224232, 199379, 200401, 176350, 75315,
    223944, 216845, 199544, 150790, 222300, 211893, 201271, 195250, 194581, 153796, 184379,
    214141, 224245, 30759, 223734, 191923, 166759, 41859, 224271, 224275, 224302, 38153]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [16808, 100711, 30867, 25000, 22324, 115027, 78333, 65008, 120531, 17411, 68981, 41042, 76868,
    200629, 126869, 27973, 60311, 194029, 40860, 86468, 28711, 31890, 25434, 1185, 100148, 81658,
    1169, 72825, 50718, 34504, 183740, 29173, 43447, 59987, 34530, 29919, 167840, 91564, 68340,
    40014, 43614, 1494, 18530, 19205, 151992, 46076, 18653, 42264, 200965, 96759, 217485, 127920,
    218738, 150127, 190683, 166324, 132684, 182869, 223765]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [44108, 16808, 22263, 100711, 115027, 78333, 65008, 68969, 76868, 41042, 78348, 126885, 194029,
    60311, 8017, 22805, 135888, 25434, 1787, 86468, 81658, 8036, 99389, 200965, 74004, 130107,
    216276, 64955, 29173, 59987, 100148, 28711, 32008, 71082, 43614, 42556, 184482, 145502, 46076,
    18653, 2443, 109356, 130121, 119058, 224304, 214525, 199449, 15052, 166324, 212679, 114099,
    97384, 182869]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [16808, 100711, 30867, 25000, 22324, 6802, 103, 44130, 25077, 39832, 120531, 242, 78333, 17144,
    68981, 17409, 76868, 50350, 59388, 27973, 200629, 18208, 86468, 194029, 78348, 1169, 69406,
    29919, 50718, 18127, 127621, 10196, 184702, 43447, 1185, 24225, 91564, 201869, 34504, 183740,
    43614, 193645, 184985, 19205, 125636, 46076, 96759, 39194, 127920, 190683, 192808, 107439,
    199449, 15052, 200782, 223765]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [100711, 22263, 25000, 115027, 68969, 17144, 68981, 78333, 50350, 120531, 76899, 126885, 422,
    76868, 78348, 87397, 27973, 29605, 8132, 34011, 86468, 81658, 1251, 150493, 81513, 42556,
    99389, 137403, 31890, 22805, 135888, 29173, 25434, 38577, 34530, 1169, 167840, 50718, 34504,
    8017, 194067, 200965, 74004, 127900, 102179, 1069, 114284, 175842, 1339, 29919, 24225, 125042,
    201869, 158917, 28711, 71082, 43614, 193645, 2914, 53492, 19205, 151992, 125636, 192418,
    175873, 213044, 96759, 109356, 10196, 109035, 54078, 41518, 130121, 214869, 224322, 199311,
    48043, 157892, 224351, 56145, 184346, 199449, 15052, 104638, 224363, 182869, 200782]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,7,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,5,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,7,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,5,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,3,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,3,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,1,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,3,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,1,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,1,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,7,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,5,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,7,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,5,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,3,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,3,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,1,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,3,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,1,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,1,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-1,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-3,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-1,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-3,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-1,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-5,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,-7,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-5,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,-7,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-3,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-1,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-3,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-1,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-3,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-1,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-5,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,-7,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-5,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-7,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-3,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,-1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,7,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,5,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,7,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,5,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,3,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,3,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,1,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,3,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,1,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,1,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,7,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,5,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,7,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,5,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,3,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,3,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,1,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,3,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,1,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,1,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-1,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-3,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-1,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-3,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-1,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-5,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-7,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-5,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-7,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-3,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-1,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-3,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-1,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-3,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-1,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-5,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,-7,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-5,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,-7,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,-3,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,-1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,4,4) (0,0,1) (1,1,0) R01.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (0,4,4) (0,0,1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo2.R01.PosZ
