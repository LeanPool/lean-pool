/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R05Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R05.NegX
/-- Packed bitset 0 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask0 : Nat := sunMask% [
  "aff333eefe77fef67fbbf3f3abf6f3baf2bbabff3faaff33abfabbaafa33ffffffabf2f7bbf33ffffe77aa",
  "fa37fffffffbf23baff6b3f8a113a89811a8a01fb880f9b99559baa09bab901fa8af91a9809g13/a988d5b",
  "f80f3bf8c13b88855a88439b99019f88091g216/8c89118f1c519d3993dc09f18c0cf19c08f98d089fffff",
  "ffcd0cd98cfc19fffffffd085f9c883bfda8518c28958d88338f08199d0991eeef77fc5f55dc6f5fdcfff5",
  "ef6ff7dccfdddd5f5fcccf55cd4fddccff55ffffffdd5ff5dc4f7fffef77ffffffcccf75fc6f5ddf4fd5g2",
  "16/999151991913982013f800f189045198109b8f001f880f518901d988f013ffffffab227fdc44f799ac9",
  "98c0815a88031g12/888f538898518f20d3ba22f38804519800d9cd445f880ff1a920f9fcf455ffffffff0",
  "155dc4477f988d1880f55ffffffaaf27baa22f388891388f853882013ba22f3f8045b9c049fcd445faf2f3",
  "389009b88f01fffffffab2277ff10339f881bffffff88f033cc445fcc4fd79b8173d91857ffffff9900f3f",
  "fffff9d02db99005f990f53b940db99f053ffffff9f0057f90073998853g12/9d98fbb989df888911f919f",
  "ff820f39800f1aa267398009989001ff88f99890099aaf011ffffff9f1155ff00b3b99911880815ffffffa",
  "80019g13/81f15ff2013f80ff1fb15f9f8089df9001ff81ff1f900b9f8f053fffffff9f8ddf80033f9f811",
  "fc0a15f880b1f9089dff00919f91ff889811cc64579800f18f045f98009989001fcc0f118900998ff899ff",
  "ffffff005df911339d9911ffffff888031ffffff8c0091ccfd55ce5d55ffffffdc74f5dd5d55dc54dddd57",
  "5fcc5f55cd54ddeef67fffffffcd5455dcf477ffffffcc5c5fecd475cc54ddcc5fd58ff131ffffffdf319f",
  "9f00f1ff04519f009d8ff01f8f0f538f80b98ff11fffffff8f00559f8fbb9f8f118f081dafc031ff00199f",
  "80b9888111ffffff892017dc00ffcfcfdddc44dfc9401f880f1189409988f019g12/da0033998a11880815",
  "88a03f8c0219aa2fb3eab333aabf33bbb333bb73f3ffffffba23bbab273fee6ff7ab23bbaaf333ffffffab",
  "2f77ba2333ffffffae2b37aaa3f3aaf33baa23bbffffff881811fafabb9a02f1980471980299ab00ff880f",
  "91ab22fb88f011ffffffcb0055ffffff99c811880cf5888031ccf45da84091"]

/-- Packed bitset 1 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask1 : Nat := sunMask% [
  "aff333eefe77fef67fbbf3f3abf6f3baf2bbabff3faaff33abfabbaafa33ffffffabf2f7bbf33ffffe77aa",
  "fa37fffffffbf23baff6b3f8a113a89811a8a01fb880f9b99559baa09bab901fa8af91a9809g13/a988d5b",
  "f80f3bf8c13b88855a88439b99019f88091g216/8c89118f1c519d3993dc09f18c0cf19c08f98d089fffff",
  "ffcd0cd98cfc19fffffffd085f9c883bfda8518c28958d88338f08199d0991eeef77fc5f55dc6f5fdcfff5",
  "ef6ff7dccfdddd5f5fcccf55cd4fddccff55ffffffdd5ff5dc4f7fffef77ffffffcccf75fc6f5ddf4fd5g2",
  "16/999151991913982013f800f189045198109b8f001f880f518901d988f013ffffffab227fdc44f799ac9",
  "98c0815a88031g12/888f538818518f20d3ba22f38804519800d9cd445f880ff1a920f9fcf455ffffffff0",
  "155dc4477f988d1880f55ffffffaaf27baa22f388891388f853882013ba22f3f8045b9c049fcd445faf2f3",
  "389009b88f01fffffffab2277ff10339f881bffffff88f033cc445fcc4fd79b8173d91857ffffff9900f3f",
  "fffff9d02db99005f990f53b940db99f053ffffff9f0057f90073998853g12/9d98fbb989df888911f919f",
  "ff820f39800f1aa267398009989001ff88f99890099aaf011ffffff9f1155ff00b3b99911880815ffffffa",
  "80019g13/81f15ff2013f80ff1fb15f9f8089df9001ff81ff1f900b9f8f053fffffff9f8ddf80033f9f811",
  "fc0a15f880b1f9089dff00919f91ff889811cc64579800f18f045f98009989001fcc0f118900998ff899ff",
  "ffffff005df911339d9911ffffff888031ffffff8c0091ccfd55ce5d55ffffffdc74f5dd5d55dc54dddd57",
  "5fcc5f55cd54ddeef67fffffffcd5455dcf477ffffffcc5c5fecd475cc54ddcc5fd58ff131ffffffdf319f",
  "9f00f1ff04519f009d8ff01f8f0f538f80b98ff11fffffff8f00559f8fbb9f8f118f081dafc031ff00199f",
  "80b9888111ffffff892017dc00ffcfcfdddc44dfc9401f880f1189409988f019g12/da0033998a11880815",
  "88a03f8c0219aa2fb3eab333aabf33bbb333bb73f3ffffffba23bbab273fee6ff7ab23bbaaf333ffffffab",
  "2f77ba2333ffffffae2b37aaa3f3aaf33baa23bbffffff881811fafabb9a02f1980471980299ab00ff880f",
  "91ab22fb88f011ffffffcb0055ffffff99c811880cf5888031ccf45da84091"]

/-- Packed bitset 2 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask2 : Nat := sunMask% [
  "g23/bg16/bffffffbg10/bg41/bbfffffbfffffffffeg10/b9f9g14/9dg40/8cfbfffffdfff4fbff9ffdff",
  "f8f9g218/eg17/b9g16/9d9g39/a8dfff2fdfffffbfff8f9ffff9bg24/dg16/dffffffdg10/dg41/dfffff",
  "ddg219/7ffff7fffff3bfbff39f9ffd5dfffffffff959g41/dbffffddffffbbg21/efffffag12/dg10/ddf",
  "fffffbg21/5fdg16/ddg15/bfbffeg14/bffbffbffcg31/dg15/3fbg17/bbffdfdg30/bg16/dg41/dbg17/",
  "bffffdg15/bag11/6g10/9fdg17/dfffffffffd7ffffbag22/9fdg15/7fffff6eg10/dg13/bg34/efffffb",
  "ffff2fbfffffbfff8fbffffabg15/6ffffff9fbffcdg19/bg20/cdffff7bg29/9fbg111/7g11/bfffffffd",
  "ffe6g40/eg11/dffffffffdfff4fdffcffdfff8fdg324/"]

/-- Packed bitset 3 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask3 : Nat := sunMask% [
  "g23/bg16/bg59/bbg29/9g56/dg12/6fbg11/bg256/9g40/bffff6fdg11/dg30/dg16/dg65/ddg219/7fff",
  "f7g168/7fdg17/dg15/bfbg74/7fbg17/bfffdfdg30/bg16/dg60/bffffdg16/bg24/dg34/ag22/dfdg21/",
  "7g11/dg13/bg34/eg10/6fbfffffbfffdfbffffbbg24/bffdg41/cg36/bfbg123/bfffffffdfff7g40/eg2",
  "0/dfff6fdffdffdfffbfdg324/"]

/-- Packed bitset 4 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask4 : Nat := sunMask% [
  "g40/bg17/bg41/bbfffffbfffffffffeg13/9g56/dffbfffffffffefbffdffdg224/eg37/9g40/bdfffefd",
  "g16/bbg24/dg23/dg52/dfffffddg219/7ffff7fffff7g12/7g89/eg37/bg41/dg17/bffeg55/dg35/bfff",
  "ffdg89/dbg17/bffffdg28/6g12/dg17/dfffffffffdffffffeg22/dg17/7fffff7g11/dg13/bg34/effff",
  "fbffffefbfffffbfffdfbffffbbg15/6ffffffffbg23/bg20/effffffbg29/bg113/7g11/bfffffffdfff7",
  "g40/eg11/dffffffffdfffefdffdffdfffbfdg324/"]

/-- Packed bitset 5 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask5 : Nat := sunMask% [
  "g23/bg16/bffffffbg52/bbg15/eg13/9g69/6fbg268/9g47/dfffffbfffff9fffffbg24/dg76/dfffffdd",
  "g219/7ffff7fffff7ffffffffdffdfdfffffffffd7dg156/dg17/bg58/dg15/3fbg18/bffffdg47/dg60/b",
  "ffffdg41/dg34/eg22/dg23/7g11/dg13/bg34/eg10/efbfffffbfff8fbfffffbg24/bffcg20/bg20/cfff",
  "ff7g32/bg131/dffe6g40/eg20/dfff6fdffeffdfffffdg324/"]

/-- Packed bitset 6 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask6 : Nat := sunMask% [
  "g40/bg59/bbfffffbg23/9g65/dfffffbfffffdfffff9g218/eg37/9g45/6fdg42/dg16/dg17/dg47/ddg2",
  "19/7ffff7ffffffbfbff7bfbfff7g12/bg114/bg21/5fdg16/dg18/bg94/bfffffdg30/bg77/bffffdg16/",
  "ag24/dg17/dg10/7fffffag24/dg21/6eg24/bg34/eg10/6fbfffffbfffffbffffebg24/bg44/eg36/bg12",
  "5/bfffffffdfff7g40/eg20/dfffefdfffffdfff8fdg324/"]

/-- Packed bitset 7 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask7 : Nat := sunMask% [
  "bff3fbg12/bbfffbg12/bbffbfeg11/abfbbg13/bff3bg20/bf2fbaff6bbfffffffcff9fffffffbdeef9g1",
  "8/acfff9g19/dcffdffffffbfce9bbeebddeddebbfddfd9ffca9g217/affff9g30/bdee9g13/acff9g13/b",
  "ffabffdead9beebddeddebbffcaf9bffb9bfffffffd5fdfffffffddfffdg12/ddffdfdcdffdfffffffeg11",
  "/d5ffdg25/c6fdddf4fdg325/98ffdb98ffdbg30/987ffbfffffffcf7dg21/ead99affddffffffbaf2fbba",
  "fffb89ffdb89ffdbg30/af7ffbffffff89f7dg21/ce9bffffffc9ffbbcdffdfcd4fdffbf3ffdf5ffffffff",
  "fdd76g14/bb67g38/99cadbg12/9ddafbb9cbdfdcffddfddfffffffffddeefdg14/e6dg13/eeg12/d7fdff",
  "feffffffddg13/dd7fdg13/a5f9ffffffffb6g17/ee9ffa5g10/effdffffffffbffffff76bffffb9ffeea9",
  "fffcffffbcadfff569fbffbffabffbbffffffff6efbg12/bbeebfeeg24/efffff7bbfffffbbg18/bf7bbg1",
  "09/cff3f9g14/eef9g12/dff6ffeffffbffffffcff3g10/67fddfffffffdff9fffaffefcef9ff63f9dfcaf",
  "b99fbd9g12/ddg16/dd7fdfd97ff9ffffff9bfbg14/dffbg15/9g10/bf7ffbg114/99df9bffffffbbf7fbg",
  "12/bbffffd9dfffffffff9bf79ffffffffbdg15/9g12/df7dfffffff"]

/-- Packed bitset 8 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask8 : Nat := sunMask% [
  "fff3g36/bg17/bg16/3bg24/bffffbbg23/9g44/cffdffffffffcefbfffffdfffefbffdff9fffbg258/9g3",
  "4/abfffeadfffefdfffffbfffdffffffb9fffffffff5g14/dg23/dg20/5ffdg28/ddffffdg330/bg41/bg4",
  "1/dg11/bfffffbg10/dg47/dg35/bfffffdfffffdg83/dbg17/bffffdg41/dg27/dffdfffeg22/dffdg14/",
  "5g31/bg34/6fffffbbfffefbfffffffffdfffffffbg24/bg44/effffffbbg28/bbg112/3g19/dg44/6g11/",
  "dffdfffffffffefdfffffdfffbfffffbfbg32/7fdg183/dfdg10/7fbg84/"]

/-- Packed bitset 9 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask9 : Nat := sunMask% [
  "fff3g36/bg16/bg17/7bg99/cffdffffffffcffbffefffffdg306/abffffadffffbfffffeg22/5g14/dg20",
  "/dg23/7ffdg370/dg46/7g23/adg30/bg38/7g35/cffbg27/3ffff5g71/dbdbg29/dg62/dffdfffeffffff",
  "ddg32/7fbfffffffff6g17/eebfff7g30/6fffffbbg35/bg57/effffffbbfffffbbg135/7fdg14/eefdg15",
  "/6g17/7g10/6g11/dffdg27/bg34/7g18/bg17/bg148/dg12/7g22/dg23/dg39/"]

/-- Packed bitset 10 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask10 : Nat := sunMask% [
  "bff3fbg12/bffffbg12/bfffbg13/bg17/bfffbg22/6fbbfffbbg42/eg25/cffdffffffffceffbffffffff",
  "effffdff9fffbg218/bffffbg33/e9g13/ag17/bffabffffadffffffdefffbffffff9fffb9bffffffff5ff",
  "fffffffdffffdg18/dg25/5ffdg26/7fdfffffdg405/ebg17/6ffffffffbfffff9g35/ag47/dfffbfcffff",
  "fdg83/dfffdg13/dffffbg14/dfffffffffdffffdg15/eg14/eg13/dffdfffeg22/d7fdg14/7fbg28/ebg3",
  "3/7efffffbbg15/eeg14/afffbg12/bg18/eg25/efffff7bbg25/bffbbg132/dg12/dff6g14/cg25/dffdf",
  "ffffffffeffff67ffdffbffbffbfbg32/7g15/dg20/bg26/bffffbg116/df9g10/7g86/"]

/-- Packed bitset 11 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask11 : Nat := sunMask% [
  "fff3g33/bffbg14/bg19/3bg24/bfff7fbfffffffdffdfffffffffeff9g19/cg23/dcffdffffffffcffbfe",
  "fffdffffbfffdfd9ffff9g272/eg19/abfffeaffffeffffdffffffdffffffb9ffffffffd5fdffffffffdff",
  "fdg13/dffdffdg23/dfffdg25/dffddff6fdg326/9fffffdg47/cg29/bfffdfffffffbfffffag84/deg22/",
  "6g82/bfffbg19/bffdffcfffdg34/dg14/eg12/d7fdfffeg21/ddffdg25/b6g19/bffag37/bbfffeg10/bd",
  "fffff76fffffbg16/eg16/bffbffeg24/effffffbbg27/7bbg112/7fdg14/effdg44/e7g10/dffdg20/eef",
  "ffffbf9g32/7g184/ddfdg10/7g21/bg24/dg28/dffdfffffff"]

/-- Packed bitset 12 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask12 : Nat := sunMask% [
  "ffffbbg10/7ffffffbg11/bffff3ffffffbg10/3g17/3g23/3bffffbbffe3g19/9fffffffff6fbg32/cffd",
  "ffe6g17/6ffffdff9g245/9fffffffffaf9fffb9g47/ddffff3fffff19fffb9bffffffff5f7fff7fffffff",
  "fdffffffffdffdffdffffffffdg10/7fffffffff5ffdg26/7f5fffffddg219/7ffff5fdfff6f5ffffffdff",
  "c7dfffdfffffd7dg17/7fffffffffefffff77g17/77g15/bfffffbfffffabg16/aag52/bg18/bffffab7ff",
  "fff5fffab1bffffffffc65fff6eg13/bg10/5fffffffff6f7fff323g16/73fffff5fffffdfffff7bg34/5g",
  "17/7g11/7g30/bffffdg24/dffe67fffeefdffdfdg17/7fffffffffdffdffeeg22/dffdg14/1f1fff7f5ff",
  "fbfffffdg12/31g17/dg15/76g12/3ffff6bfff8f9ffffb9fffffffffdfffff6f7ffffffbffcffffff7fbg",
  "32/efffff737g16/77g10/bfbffff7fffff5g10/7fdffdf5fff77fdff575ffffffdg10/7g11/7dfff6g10/",
  "df5ffff67fffffddfffffdfff3g10/bbdfffb7fdffc65fff6afffff37g17/5fffffffffeg19/5dfff67fff",
  "2ffdfffbfdffbbbbffffffff2b3g11/dfff5efffffb1g17/9g15/aa3fffffffff8f1dfffe3g11/bbg116/3",
  "f1ffffbbbfff7fbffd77fff13ffff13g46/dffffff73g12/b"]

/-- Packed bitset 13 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask13 : Nat := sunMask% [
  "g23/bg16/3g17/7g41/3bffffbg24/9g11/bg32/cffdfff6g17/6ffffdffdg255/effffff9g47/dfffff3f",
  "ffff1fffffbfffffffff7fffff7ffffffffdg14/dg19/7fffffffff7g29/7f5fffffddg219/7g10/6fffff",
  "fffdffefffffdfffffd7dg27/efffff77g142/ef7fffffffffeg11/efffffeg25/5g15/3f3g23/5g11/7g3",
  "5/5g17/7g11/7g30/bffffdg34/efdffffdg17/7fffffffffdffdfffeg22/dffdg14/7fffff7g25/bg33/7",
  "eg12/3fffffbfffafbfffffbg15/effffffffbffeg41/efffff7g32/bg21/7ffffff7g10/75g17/7g16/6g",
  "12/5ffff67g36/dffe6fffffefffff7g49/dfff6g13/dg324/"]

/-- Packed bitset 14 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask14 : Nat := sunMask% [
  "fffffbg17/bg16/bg17/bg17/bg24/bffffbbfffbg31/bg32/cffdffeg18/effffdff9g261/b9g47/ddfff",
  "fbfffffd9ffff9bffffffff5g14/dg44/5g29/7fdfffffdg333/bg23/bbg52/bg31/dg21/7g41/3abg17/b",
  "fffffdfffffdg102/bffffdg24/dg11/dg32/dffdffeeg22/dffdg14/3fbg28/bbg33/7eg12/bfffffffff",
  "affffffbbg24/bg11/bg32/efffff7bg29/bg23/7g18/dg34/eg24/dg28/7fdffffffff7ffffff7g18/dg3",
  "4/eg17/bfbg26/5ffffffbdg34/bg31/bg116/3f9g10/7g10/13ffffbbg46/dg21/"]

/-- Packed bitset 15 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask15 : Nat := sunMask% [
  "ffffbbg10/7ffffffbg16/3g17/3g41/3bffffbfffe7g29/7fbg32/cffdffeg18/6ffffdff9g245/bg15/b",
  "9g53/3fffff1bffff9bffffffff7g14/dffffffffdffdg62/7f5fffffddg326/bfffffbg23/aag71/bg17/",
  "b1g15/eeg34/efffff3a3g17/3fffff5fffffdfffff7bg34/7g29/7g30/bffffdg24/dffffffffeffdffdg",
  "29/dffdfffeg22/dffdg14/3fbfffff5g22/31g17/dg15/7eg12/3fffffffffafbffffb9g24/bg44/effff",
  "f7bg31/bffff7g16/7g11/7fffff75g29/7ffffeg12/7g11/dg23/dffffffdffffffff7fffffff7g17/dg4",
  "8/dffbbg28/defffffbdg17/dg15/aag10/effffffeg13/bg116/3fbffffbbffff7g10/13ffff9bg46/dff",
  "ffff73g12/b"]

/-- Packed bitset 16 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask16 : Nat := sunMask% [
  "fffffbg17/bg16/bg17/bg41/bbffffbbg23/9g44/cffdg21/effffdffdg262/9g47/dfffffbfffffbffff",
  "bbfffffffff5g14/dg14/dffffffffdg20/5ffdg26/7fdfffffddg442/dffffffbg40/dg15/7fbg17/bfff",
  "ffdg108/bffffdg39/dfdg27/dffdfffeg22/dffdg14/5g31/bg33/76g12/bfffffffffcfbffffbbg24/bg",
  "44/efffff7bg29/bg113/3g19/dg44/eg24/effff6ffdfffbfdg324/"]

/-- Packed bitset 17 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask17 : Nat := sunMask% [
  "fff3f7g15/bfffff7g12/bffffff7fffbbfffffbg16/3bg23/bbfff7f3g20/dff9g16/9fffffffffcf9g36",
  "/5ffffbbffdfd9ffff91g224/5eg30/9fffffffff6fdg15/6efffffabfffffffff6g18/b9g11/ddg11/5ff",
  "fff7g10/dffffff5ffffdfffffdg12/5g28/ddffffd5g219/3fbff7fffff7afbff7bfbfff6f3g10/bfffff",
  "f7fffbg16/77fffffeg10/7ff7g23/3ffdcf7ff6af3ffffffffdcd1g17/3ffe6ffffffdfffffffff45f5ff",
  "f6f7ffffffff7ff5g11/bfffff3fffdfffffdg16/dcg22/ccg41/dffffdg19/d7g11/3g23/7g29/7g23/bf",
  "fffdffffbg11/ag11/6f7g10/dfffffffff7fdg15/57f7fffeg10/7ff7ffffffffdfdg15/5fffff6af3ff5",
  "ff7ffddfbffffffff7dbffffff3ffc6g23/eg10/6ff7ffffb3ffdfbffff4bg15/6ef7fffbfbg16/bffffff",
  "7ffeebg15/eefffffbbg28/bbg112/1f1fffffffffbffff5ff1fff7f3fffffffffdfffffffbg20/67g16/6",
  "ffdfffff5ffdff9fff8f9fff5f1ffffffff7bf7ff51ffffdfddffffffff7fdfffffffff51g34/7ff5fffbf",
  "fffffdg12/3fffff7fffbf3ff73f3g14/7fbffffff7ff77bfffffbfffffffff6fffffffb7ffffffff6ff7f",
  "ffbf3ffffbfffffbbffffffffddddfffffbffdff1ffd4f5g17/9ffe3g16/ccf5g14/eff5fff8b1ffffddff",
  "ffff"]

/-- Packed bitset 18 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask18 : Nat := sunMask% [
  "fff7g17/bfffff7g12/bffffff7g27/7g24/bbfff7f3g23/9g26/eg38/5fffffbfffffdfffff1g256/9g11",
  "/dg15/6ffffffabfffffffff6g18/bbg24/5g16/dffffff7g53/dffffd5g224/7ffffffeffff7bfbfff6g1",
  "2/bg10/bg16/77fffffeg41/ef7fffeg11/eg19/3fffeg17/5f5g35/3g119/7g11/3g23/7g29/7g23/bfff",
  "fdg16/eg11/eg12/dg28/7fffffeg24/dg21/6effff7g19/bfffffffffeg35/6fffffffbfffffbg30/bg23",
  "/7ffefbg15/effffffbbg28/bbg112/7g19/dfff7g40/e7g19/dfffff5fffffdfffcfdg125/7ff7ff3g14/",
  "7ffffffff7g20/6g17/6ff7fffff3g120/"]

/-- Packed bitset 19 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask19 : Nat := sunMask% [
  "fff3g36/bg34/3g25/bfff7fbg20/dff9g65/dffffbbffffd9ffff9bg224/dg43/dg16/efffffabfffffff",
  "ffeg18/b9g11/dg12/dg16/dffffffdg23/dg28/ddffffdg330/bg45/7g16/c5fdg17/dg11/bfffffbfffd",
  "g46/ddg41/dg115/bffffdg41/dg11/dg15/d7fffffeg22/dg29/7g17/7fbffffffbfff7g34/eg61/bg11/",
  "bg15/eefffffbbg28/bbg112/5fdg14/dffdg44/e7g25/dffdffdfffcfffff5f9g14/ddg16/7g11/51g41/",
  "bg37/bg14/7g29/eg38/bffffffffdfdfffffffffdffbg27/3g16/dg31/dfffffff"]

/-- Packed bitset 20 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask20 : Nat := sunMask% [
  "fff3g17/bg18/bg17/bg16/3bg23/bbfff7fbg23/9g65/dfffffbffdffdfffffdg256/9g34/abfffffffff",
  "eg18/bbg11/dg12/dg16/dffffffdg52/ddffffddg329/bg22/dg18/bg21/7fdg17/dg17/bg209/bffffdg",
  "41/dg27/d7fffffeg22/dg17/5g31/bg34/eg10/eg11/dfbffff6bg22/bfbg44/effffffbbg28/bbg112/3",
  "g19/dg44/67g25/dffdffdfffafdg324/"]

/-- Packed bitset 21 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask21 : Nat := sunMask% [
  "fff7g36/bg10/bbg47/bbfff7f3g20/dff9g16/dg48/5g10/d9ffffd1g224/7eg40/7fdg16/efffffabfff",
  "ffffff6g18/b9g11/ddg11/5fffff7g10/dffffff5g53/dffffd5g350/dff1g20/eeg16/c5f5fffeg13/5g",
  "11/bfffff3fffdfffffdg40/ccg46/dg19/d7g11/7g53/7g23/bffffdg41/dg27/d7fffffeg24/dg30/7ff",
  "fffbg10/bffffffbfff7g48/bg28/bg18/bg10/ebg15/effffffbbg28/bbg112/5fdg14/5ff1fffff3g17/",
  "bg20/e7g25/5ffdff9fffcfdfff5fdg14/d9ffffdffdffffffff7g11/51g34/7ff5fffbffffffdg18/7fff",
  "fffff7ff3g14/7g11/7g17/effffffff7g17/7g11/bffffffffddg10/dffbg23/bffebg16/ccg16/efffff",
  "feffffffdfffffff"]

/-- Packed bitset 22 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask22 : Nat := sunMask% [
  "g13/2f2aaf8fa88fcf4cefcfdccf0f08ffffa8efafeeef8f8e8f0f0acfcfefff6f2aff8f888f0f08ff0f08",
  "8g24/bbbffb111ff94c4ffcceeffcffffff090fffeefffe944ff8544ffcfccffcffffffcccffc000fff001",
  "ff8g25/622aefffffffeeeeeffefeffae2eef322aefabafeff62effaf2aff7f7fff7e2effbafaef337bff2",
  "22aeg30/999f99cccffceeefeeg12/aabfaaf8efe8888faceccffcaeffaff8ff88888f88888f8cg24/a2f2",
  "afffffffddfddfeeffef11f19f29f28feafeaf90f0ff23f2afffffffaffaafaafaaf00f18f00f0g26/af2f",
  "ea0f0ff84f4fcccfefee8fcf888f8f8eafbfaaffcfe80f0fac6f4ffcafefff8f8f880f0f880f0ff8g24/aa",
  "faag13/ccfdcc99f9998ffe8eeefeeeffffff88f8acecfffcaefaaf8fff8888f8a888f888g24/efeeeecf4",
  "eee6f44eccfcdefffffffff46fefffefe5f44eccf4ffc7f4efe7f7fffdffcec4f44ec5f75fdg26/22afff0",
  "2c8ff44fcffcdcfff408afff28effbafaff4fe8ff00acff47fcff72afffac99ff44dcff22abg24/e3b2af0",
  "1228f6f66efcfedcf01608f19f39fabbaaf1360ef113fbfffffff276fbf89a88f01f29f81f28g26/666fe1",
  "006f85e4dfcdccdfc1044f85106fefabefa915ff911f5fd74f6fdffffff988cf8184ff8104ff9g24/b333b",
  "b0002885d55ddcccdcc004088010f8eaabaaa10f0e81111bdeccefcaeeaafffca884444cc2222aag25/222",
  "ee001fcc6e66eecccdcf0040cd0122febbbbff1044fc0042ec6446fcf662ef8888cc2040cf1f20cg26/af3",
  "aaf2a2ebfee6eefeefeef6f2aaf3bfbffabaabf2e2eaf2a2eef6effef6effffbbbbbffa2aaf2f6aag24/e6",
  "66ee0002ba4f44eeddddff00f1aa0122afaabafa1044ef0042ae6f46fe2662af8888aaf104fa0402fag24/",
  "a222aa620a887d55ddffdddd6444ccb98a8faabaaa3040e8a888ac6446fcaefaafa898aaf00089200088g2",
  "4/ef6eee6f4fcccf5fcccfcddc4f4cde4f4eceeffeee5ffdfd4f4cee6ffeff6ffeefdfdddd4f6fccff4ccc",
  "g24/b3f3bb888ab8dc44fccccdfc9151b9f323beeefefeb040f89119bde446fca662bfffffffa22ffaaa22",
  "bag24/b733bb2622aa4c44cccccdcc46c08805028effbbbb9dc8f88c88aceccffc2662af8c89cc0400880f",
  "0098g24/ab22af19139d5d5fddeeefef88c88d0d028faabaaf5f54ed1991bd6c46fd2e62afffffffcc44cd",
  "4cf4cg13/"]

/-- Packed bitset 23 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask23 : Nat := sunMask% [
  "g21/efag15/e9g16/afffff6g11/3bffffb8afff6ffffff9g33/7ffdg20/4g11/4ff8ff4ffeffdffcfffff",
  "fffcffcffefffff5g270/7bffff28g10/2fffff2eg10/baffffaaffff3fffffeg34/eff9g14/efcfffcg17",
  "/6fffff5ffdffffffffdfc8fffff9ff6g377/668g15/66efff7fbfffffffff6fbffffa8ffff3fffffe8g33",
  "/66f8g20/66feg15/7fdfff6fdffffffffcff8ffeff8ff5g35/7efcg14/e7ag21/53bdffdefcffebafffca",
  "88g47/dg20/eefeffffffffeefeffffffffd6fcffe7efffceccffe6ffffeedg33/eefbg15/6afffffbg15/",
  "efeeffffffffeffffffbbbfff6fbffffeg53/bfffeeefffffffffeeefffffffff7efeff6bafffeaaaffeef",
  "bff6eg34/eff8g15/7dfffca8fffffffff63faffcaeeff56fcffffaffffaaafff3f9ff5f9g33/6ffcg14/e",
  "edg18/dfffeeefffeg10/dfddfffffeff6fdg33/eeg16/7fffff63g10/42ffffdbffff56fffff3g16/6eg3",
  "4/7ffbg15/e8fff56cfffffffffcaf8ffcaeefffffcff63afffcfccfff3f9ff5f9g34/7g16/eeffff42g10",
  "/56ffffdbffff5fffff63g10/e6g20/"]

/-- Packed bitset 24 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask24 : Nat := sunMask% [
  "g40/bg16/ag17/7fffffbaefff6g64/4g11/effbffffffffdg11/cfffffefffff5g276/edg10/2g17/bfff",
  "ffafffff3fffffeg37/dg20/cg23/7g11/dfecffffffff6g377/77dg15/66eg22/aeg45/77fbg20/66feg3",
  "2/cffeg44/7efcg14/e7ag23/bdg14/cabdg152/effbg15/eafffffbg17/eeffffffffeffffffbbffffffb",
  "ffffeg144/9g20/df9fffffffff7bg10/5g12/bbffffbf9ff5f9g33/effcg15/edg18/dffffeefffeg10/d",
  "ffdfffffeffffdg51/7fffff77g10/73g17/7g16/7g55/9fffd7g11/bf9g15/3ffffdffdfff3f9ffdf9g34",
  "/7g22/57g10/77g10/7g18/7g20/"]

/-- Packed bitset 25 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask25 : Nat := sunMask% [
  "g57/bg36/bg57/dg11/dffbg20/dg288/bdg10/bg23/bg70/dg44/dg382/9g40/bbg11/bg36/9g56/dffdf",
  "ffffdg41/dg16/bg41/bdg172/bfffffbg34/bbg177/df9g35/bffffffdg41/dg35/dg20/dffdg189/bf9g",
  "23/dg10/bg121/"]

/-- Packed bitset 26 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask26 : Nat := sunMask% [
  "g21/efeg15/eg17/afffff7g30/9g75/6ffeg14/cffeffefffff5g276/6g11/2fffffbg17/afffff3g43/d",
  "g38/6g407/e68g15/efefffffbg16/aaffff3ffffff8g58/6feg15/7g16/cffeffefffff5g35/7efeg14/e",
  "7ag23/bg66/dg32/effeg21/ecdfffffffffedg34/eg17/6afffffbg17/eeg15/bbffffffbffffeg141/ef",
  "fcg21/eafffffffff63fffffbg19/efff3f9ff5f9g33/effeg14/eg25/eeg23/eff6g168/7g11/bf9fffbg",
  "19/dg45/7g34/57fffffbg44/"]

/-- Packed bitset 27 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask27 : Nat := sunMask% [
  "g40/bg22/6g88/4g11/6fffffdg17/cg11/5g294/6eg16/aeffff3fffffeg34/eg17/efefffcg17/7g26/9",
  "g398/6fefff7g18/aeffff3fffffeg34/6ef8g21/efeg17/dg14/cffcfffff8ff5g35/7efcg14/e7eg24/d",
  "g171/eg17/eeg23/eeg21/6ffffffeg53/bffffeeg33/efbaffeffbg62/df9fffffffff7fffffdg19/bg45",
  "/6ffcg14/eg20/dffffeeg14/dffdfffffeffffdg51/7fffff73g16/dg84/eafff56g10/effcffdg19/eff",
  "ff3f9ff5f9g121/"]

/-- Packed bitset 28 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask28 : Nat := sunMask% [
  "g23/dg13/7g23/bf9g27/bfffbg103/7g184/99g17/bffbbfffffffbbfbg97/7g41/7g21/bg19/df9g21/d",
  "fffdg79/99g16/dfffdddffdfdg148/dg18/bg40/99g42/57ffdg14/3ffbg19/11bg21/5dffdfbfffbg31/",
  "5ffffdg12/73fffbg18/11fdg21/dfffdb3fffbg30/7fdfddg13/7fbbbg18/7799g21/dfdddbfbfbbg30/5",
  "fdffdg54/9f99df7fffffbfbg160/3fbbg38/999fbfdfdfff7g52/7g24/dddg21/dffddg253/7g40/bfbbg",
  "26/bfffbbg120/"]

/-- Packed bitset 29 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask29 : Nat := sunMask% [
  "g63/dg352/bfbg183/bg132/dfdg256/dg17/bg21/bg31/bg36/dg17/bg21/dg25/dg40/ddg16/bbg453/d",
  "g322/bg153/"]

/-- Packed bitset 30 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask30 : Nat := sunMask% [
  "g37/7g23/bfdg27/bfffbg288/99g30/bg141/7g41/dfbg21/dfffdg79/99g25/dg254/57ffdg14/3g22/d",
  "9g22/ddffdfbg35/5g17/73fffbg18/9bg23/dffffbbfffbg30/7fffdg14/7fffbg18/77g23/dffdfbffff",
  "bg30/5g59/dfffdf7g168/3g41/bfffbfffffff7g77/dg322/bg155/"]

/-- Packed bitset 31 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask31 : Nat := sunMask% [
  "g37/7g53/bg292/99g30/bfbg139/7g43/bg105/9dg16/dfffdg155/dg59/dg43/57ffdg14/7ffbg19/d9b",
  "g21/5dffffffffbg31/7g17/73fffbg18/11g23/dffffbbg34/7fffdg16/bbbg18/7ffbg26/bfffbg31/5g",
  "59/dfffdg302/dg281/7g42/bbg152/"]

/-- Packed bitset 32 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask32 : Nat := sunMask% [
  "g37/7g25/dg320/b9g17/bfffbg150/7g65/dg83/99g25/dfdg167/bg41/bg42/57ffdg14/7g22/11g22/d",
  "dffffbg35/7ffffdg12/73fffbg18/9bfdg25/db3g36/dfddg13/7fffbg19/7dg22/dfffdg271/3g41/bff",
  "fbg60/7g25/ddg320/bg155/"]

/-- Packed bitset 33 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask33 : Nat := sunMask% [
  "g22/dfffffdg10/3g23/7g11/7ffffff9g11/bg31/dg35/dfdfffdg17/dfdfff9fdg60/bfffff3g29/7g50",
  "/dg41/9g23/dfdfffbfbfbg41/dg97/7ffffdffffddg12/bg17/3fbg21/3ffff9g60/bfffbg13/9g17/dff",
  "f9f9ffbfdg148/ddfffffdfffffffff7dffff7g36/ddfffffdg39/7dg11/dffff39ffff7bg15/bg18/bbff",
  "ffbffffffbg31/7ff7fdfffffddfdffd3ff7f97ff7g14/1ff7g16/9ffd3fdff9bg35/7ff7dfffdfdfffdff",
  "fbffbbbg18/3ff3g18/bfffdfffbfbfbg31/5fffddffffffdfffdg21/d7fdg18/df9bdg46/7g17/3bfffff",
  "bg10/7g23/bbffffffbffffbg147/dfddffdfddg18/7ff7g28/dffdg255/7g17/bf9fff3g13/dffbbg11/7",
  "ffffbbfdffffffffbg33/5ff7dfffffddg10/dd7g11/5fd7fddg47/"]

/-- Packed bitset 34 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask34 : Nat := sunMask% [
  "g39/3g23/7g18/9g43/dg41/dg17/dfdfffdg365/7ffffdg18/bg17/3fbg21/bffff9g100/9ffffbfdg273",
  "/39ffff7bg15/bg18/bbffffbffffffbg52/7fb7ff7g14/1ff7g84/bg22/bg62/5ffffdg54/dfffdg46/7g",
  "17/3bg40/bbffffffbg489/bfdfff3g13/dfffbg19/dg42/5g23/7g11/dfdfffdg47/"]

/-- Packed bitset 35 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask35 : Nat := sunMask% [
  "g22/dg71/bg31/dg59/dfffffdg191/9g23/dfffffbfbfbg139/7g41/bfbg21/7g83/9g17/dfffdfdg153/",
  "dg17/dg41/dg47/dg16/b9g21/bg18/bbg11/bg31/7g22/bg18/1g29/bg35/7g20/bbbg18/7ffbg26/bfbf",
  "bg31/5fffdg55/df9bdg64/bg41/bbg11/bg508/bg17/bg134/"]

/-- Packed bitset 36 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask36 : Nat := sunMask% [
  "g22/dg16/3g23/7g18/9g85/dg17/dfffffdfdg387/bg17/3fbg127/9g280/39ffff7bg15/bg18/bbg11/b",
  "g43/dffffffff7fb7ff7g14/1ff7g26/bg56/bbbg21/bg30/bg31/dfffdfffffffdg47/dfdfdg64/3bg40/",
  "bbg496/bfbfff3g17/bg17/bg44/dfffdg17/dg19/dg47/"]

/-- Packed bitset 37 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask37 : Nat := sunMask% [
  "g39/bg54/bg321/bfbg183/bg26/dg64/bg42/dg273/b9fffffbg15/bg18/bbg11/bg36/dg17/9g38/9ffd",
  "fffffdg57/bbbg21/bg18/bg172/bffffffbg34/bbg11/bg210/dg279/bg17/bg152/"]

/-- Packed bitset 38 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask38 : Nat := sunMask% [
  "g16/bbg19/7ffbg14/dfffff5fdg27/5ff9g30/bg253/dfffdf9g17/bfff9fffffff9dfbg50/bfffffbfbg",
  "15/bg17/bfbfffffffff9fbg31/bff5g20/bg20/7fffff7g14/9fffffdg55/bg23/9g23/dfdfdfbfbg34/d",
  "g35/5g11/7g55/bfff7ffbg16/bbg14/7g25/bbg10/bg29/bff57f9g14/77fbffffffffbfbbff77ffff17g",
  "18/9bffdfffff5fb9g33/5ff9g14/7ffbg11/bff7ffdfffdg16/dffdfffffdffdg30/bfbfddfddg13/77ff",
  "bfffffffffbfffffffff55g20/dfdfdfdfffbg267/3ffbbff7bbffbfffbg25/bd9fbg44/df9g15/7ffffff",
  "fbfffffffff5fffffddffff7g11/ddbffffdg40/5ffdg14/7fffff7g14/dg20/dffdfffffdffffdg29/bbf",
  "fffbbg13/37ffbf37bbffffffff7fffffbg61/bbbg25/77ffffffbbbg39/bbg121/"]

/-- Packed bitset 39 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask39 : Nat := sunMask% [
  "g37/7ffbg14/dfffff5fdg27/dff9g312/9ffffffffdfbg50/bg23/bg17/bfbfffffffffbg36/5g41/7g20",
  "/9g368/7fdg32/77ffff17g65/5ff9g32/7ffdfffdg16/dffdfffffdffdg38/dg38/dg298/3ffbg38/bfff",
  "bg44/dfbg23/bfffffffff5fffffdg19/bg45/5ffdg14/7g41/dffdg10/dg50/3fffffbfbfffffffff7fff",
  "ffbg262/"]

/-- Packed bitset 40 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask40 : Nat := sunMask% [
  "g37/7g23/dfdg27/7g293/9g17/bfffbfffffffbg53/bg41/bg11/bg57/bg47/dg79/9g23/dfdfdfbg147/",
  "bg17/bg41/bg46/dg14/7g23/1g23/dg42/dff9g17/bg21/dg16/dffdfffffdg38/dfddg13/7g23/7dg22/",
  "dfdfdg271/3fffbg37/bd9fbg86/dg17/dg47/dg59/dffdfffffdg342/"]

/-- Packed bitset 41 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask41 : Nat := sunMask% [
  "g63/dg30/bg288/dg34/bg141/dg68/dg105/dfdg256/9g17/bg40/9bg11/bg33/dff9g35/dfffdg16/dff",
  "dfffffdg38/dfddg38/dg20/dg404/dfffffdg65/dg38/dg20/dffdfffffdg220/bg121/"]

/-- Packed bitset 42 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask42 : Nat := sunMask% [
  "g55/dfffff5fdg343/9g85/bg17/bg11/bfbg34/5g20/bg20/7g20/9g368/7fdg26/bfffff77ffff17g22/",
  "dg42/5ff9g32/7ffdfffdg16/dffdfffffdg38/dfddg38/dg26/dg271/bfffbfffffffbg29/bfbfbg44/df",
  "dg33/5fffffdg17/dg47/5ffdg56/dffdg47/bg13/bfffbg19/bg262/"]

/-- Packed bitset 43 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask43 : Nat := sunMask% [
  "3f73b32fff6faff22a2f6262ffffffaf22aa3f2226g12/2fa22a2f2623af2ff22f2632afaaae3f22f2ffff",
  "ff2f6f62bfaaaa9fe2f00fdfff0ff2f80fe2f0ffffff2ff6faffffffcfcefcg12/4fe6f4ffcff02feff2df",
  "cefe1fcbfffff2ff1fd3f1dfceffffb751ff1f4ffffec8g14/667affaeccff8640ffffffff0f4affffffff",
  "8f60ff2662ff8efdff06f0fff64fff0650ff9ffb1f0a81ff1f0f1ffa081f7b51ffffff8f0a081f2f048f5a",
  "80ffffff0ffa080f2a500f0f20afbafacfffccff0af04ffa0fffffff9ffa8e9ff31fcfff5f8ff230g18/9f",
  "f2148ff210ffffff8ff218aff272ffffffaffaba8ffa9efff2f0cff21f8ff2d0dffb9b3f26220f1f2f0ff6",
  "f00fe6f1ffffff8f0609ffffff0f060g13/0f264f0f0f202f66ff8f8eccffffff6ff62f0f06409fff9bffc",
  "f05ff3f6ffff315ff6254ffffffffca8dff2204ff0244ffffffff2ffefff205ff1f35ffefeeff8a8cff02f",
  "4fff64fff424cfffa8eg218/bf8fff3f1ffffa8ffffa6fffffffff2a0fff220fff220fffffffff660fffaa",
  "9fff2f2fff222fffaa8fff3fffffff0fff226fffaa8f1ff2031f1f0f1ff202g12/dfcede1f22061f0202g1",
  "2/1f22023f0f227f2233ff8a8e1f02ff5fff0f5fff429f8a8ebf22224f1fff1ff3178ffacaffffff0f020a",
  "3f2226cfceceg12/9fef8a0f0f2affffff8f8a8e5f0fff4ff20f4f024acfcfce5fd6445fdf4fffffff4fef",
  "44ffffff4fcf4e5fe664ffee76ffffff6fc65c5ff64fefdfec6ffee6cffeccffffff4ff6df4fc644dfdfdf",
  "3f2226bf3f2f7ff2223f62f3ffffff3f3b3b7f22263f33f3ffffff7f666ebfaaea3f2ff33f2222bfaaae3f",
  "fff37ff66fbfaaeabfaaaa7f2222afbfbf6ff6663f7373ffffff3f222a3f33376ff666ffffff6f66eeafa2",
  "22afafaaaf2222efaaaeffffff6ff22f2fff62afaaaa1f02000f1f0f0ff2000f6240ffffff4f464cffffff",
  "0f0200ffffff2f23ee9fbbdb4f0f242f26228f8ffe1f02f14ff20f0f0a408f8afa1f02080f1f0f4ff28fff",
  "6240ffffff0f12081fa2140f0208ffffff0ff20c0ff600ffffff2ff622cf8a8c3f22f26ff28f8fabcf8f8a",
  "aa3f0a02ff1f0f0ffe020f7a43ffffff4f5e4e1f2af70f0b02ffffff0f0a0a1f3b134f4f662f2a228f8aff",
  "1f0afa6ffa0fffffff8faf8ag114/1f1f0f3ff2203f6254ffffff1f0218bfaa8c1f12ffffffff5f464c9fb",
  "aa81f2f20ffffffdfcecc1f02f05ff20f5f02409f8ffa"]

/-- Packed bitset 44 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask44 : Nat := sunMask% [
  "ffffbbefffffffff7f3fff7bffffffefbffb3fbf3g13/2fff3bffffffef6g15/3fafffffffffaf6f6bbfff",
  "bffff2ffafdfff7ffffbg12/eff6fbg32/cffd7fefffffffff3ffffffff6ffffdbf9g237/bbg19/dffb9g1",
  "3/8ffe19g15/eg13/dcfff1f8ff3dbdfffdfffffffff5f3f7ffffb5ff7f9ffffffdfdff9g36/7f7g15/7ff",
  "77f9f1fdbffffdfffffeg15/77ddffffffffeeffffffdg27/7fffffeg14/dfff6ffff6fcg225/bfffffbff",
  "ffffbg16/aafffff7g17/eg28/bg12/2fffffbfffffb7f1f1f0f5ffb1bg14/eeff1fb31g25/7f6f6fff6eg",
  "14/5fff0fdfff4fdfffdg17/7g13/eff2g32/6fff6g19/7ff77ffff2ebfffffffff6efffdf4fffffff5fff",
  "5dffffffcfeffffff77g13/6ffeg10/dffdfffeg14/6ff6ffdfd75dg10/2fbf3f2f7fff7fbg13/3bff7ff3",
  "3g16/e7g13/7f7effffffff3g13/aaeffffbbfffffffafbfffffffffbffffbffffffffbffbg30/efefeg22",
  "/eefffffffbffbfbfff6ff4fff4f5fff5f5ff77fffffff4ffeg20/6g11/cfffff7ffeffffffff5g17/dg17",
  "/5fffdffffffdffffff7f7fff5fff5g13/4fffddg12/7g11/7fffffeffeffffffffdfffffffaaebff3f6f7",
  "fff7f3fff7fffffff6f7eff3f7bg14/affafbffffffef6fef7feeffffffff3faffffffeefffffffbffffbg",
  "116/5f5ffffb3bfff7dfffffffff13ffffbbg46/dg20/b"]

/-- Packed bitset 45 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask45 : Nat := sunMask% [
  "ffffbbg10/7f3fff7bffffffffbffbg18/3fff3bffffffff6g29/6f7bbfffbffff7ffffffff7g20/7fbg32",
  "/cffd7fefffffffff3ffffffff6ffffdff9g276/8fff19g29/dcfff3f8fffdbdfffdfffffffff5g14/dfff",
  "fffffdffdg38/7g23/5fdfffffdg21/77g10/eeg34/7fffffeg18/6ffff6fdg225/bfffffbffffffbg16/a",
  "ag71/bg10/3ffffffb1g15/eeg34/6f7fff6eg14/dfff3fdfff5fffffdg71/7g30/bfffffffff7g14/5fff",
  "fdffffffffeg21/6g13/dffdfffeg20/dfdffdg14/7fff7fff7fbg13/3bg40/7effffffff3g13/affffffb",
  "bfffffffafbfffffffffbffffbffffffffbffbg30/efeg33/bffffbfffeffcfffdfdfff7fdff77g31/eg11",
  "/effffffffeffffffffdg17/dg17/5fffdffffffdffffffff7g21/4fffddg24/7fffffeg19/aaffffffff7",
  "fffff7g13/7eg25/bffffffef6fff7feeffffffff3faffffffeffffffffbffffbg116/7fdffffbbffff7g1",
  "0/13g52/dg20/b"]

/-- Packed bitset 46 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask46 : Nat := sunMask% [
  "g16/7g13/efbffbg18/3fff3bg24/bfbfffffffffafff6bg23/bg17/bg32/dffd7fefffffffff3g13/dff9",
  "g238/bg37/bfff39g15/eg13/defffffaff3fbffffdg18/b7ffffdg66/7fff7fbf1ffbffffdg22/7fdffff",
  "ffffeg35/7fffffeg14/dfffeffff6g257/abg52/bg12/2g24/bbg14/eg33/7f7fffff6eg14/5fffafffff",
  "ffdg35/effbg65/beg25/5ffffdffffffcfeg21/7g13/dffdfffeg20/dfdf7dg38/3bg40/7eg22/aaeg563",
  "/3bfff7g10/1g53/dg21/"]

/-- Packed bitset 47 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask47 : Nat := sunMask% [
  "g16/7f7fff7fffffffefbffbg18/3fff3bffffffff6g15/bfafffffffffafff7bg23/bg17/bg32/cffd7fe",
  "fffffffff3g13/dff9g276/bfff19g15/eg13/defff1faffffbffffdg19/7ffffdg48/7f7g21/bf1ffffff",
  "fdg22/7dfffffffffeg35/7fffffeg18/effff6g240/bg16/ag53/bg36/b9bg14/eg35/6fffff6eg14/dff",
  "f9fffffffdfffdg31/eg95/5fff5dffffffcfeg21/7g13/dffdfffeg20/dfdffdg22/7g15/3g25/7g13/7f",
  "7effffffff3g13/ag237/dfffdg13/7f7g21/5fffddg24/7g254/bfbfff7dfffffffff1g53/dg21/"]

/-- Packed bitset 48 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask48 : Nat := sunMask% [
  "g16/7f3ffffbg11/b3fff3g13/3fff3bg24/bg15/7bg18/7ffffbg17/bg32/cffd7fefffffffff3g13/dff",
  "9g261/b9g13/afff19g15/eg13/defff3fafffdbffffdfffffffff5f7fffffffdffffdffffffdfdffdg62/",
  "5fdfffffdg333/bg23/aag52/bg12/2g14/1fff5f5fff1bg14/eeg34/6f7fff6eg14/dfff3fffffffdfffd",
  "g71/7g30/bg14/dfffffffffdffffdffffffdfeg21/6g13/dffdfffeg22/d77dg14/3fbg21/3bfffffbbg3",
  "3/7eg22/aag122/4fff5f5fff5f5ff7ffffffff5g23/6g11/cfffff7ffeffffffff5g17/dg17/5fffdffff",
  "ffdffffff7f7fff5fff5g13/4fffddg12/7g11/7ffffffffeg26/7fffff7g11/7f7eg20/affffbffffffef",
  "6fff7ffeg17/eg130/5f5fffffbbfff7g10/13ffffbg47/dg21/"]

/-- Packed bitset 49 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask49 : Nat := sunMask% [
  "g20/eeeeg15/22eg12/bffbbfbff72bffffffff6efebfaaaeg12/3ffffag29/effffff3ffffeffffffffeg",
  "15/5feffcffffff7feffedfcffedfcfffffffff1ffff9g41/efffefdfff7g29/efffffffdfff7f9fffffff",
  "ff6f8g156/efff7eg11/defff7effffffeffefefffffffffefcefffffeffefeg24/efeffdffffffff6ffff",
  "fffffafaf2g13/3f2f6g13/af9fcfffffff6fffff3ffffbg29/eg21/7g18/adg11/efffa9efff2fcfffecf",
  "fffffcg254/affffff30fffb73g11/dfffffbg15/eb8g11/8ffff3g38/dfcffefff3ff3f32feg12/1ff3fa",
  "ffffff7f6effffffff9f4fff5g35/effefeffffff6f2ffefffebeefeefeg16/bbg18/7f2fffeffebfeffeg",
  "26/dfffcdffffff4feffeffffffffef7effffff7fdffdg15/efecfffccfffffffffedfdffffdg26/eeg17/",
  "22fff3g11/777g15/6fffffbbbg16/ag570/dfffffffdf3ffdffff9dbf7bffffffffdf575d9fbbb9g12/df",
  "dfddg12/dff3ffffffff"]

/-- Packed bitset 50 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask50 : Nat := sunMask% [
  "g40/2g13/bfffbfffffeg13/bfefaeg12/3ffffag36/3ffffeg29/cffffff7feffeffcg20/9g281/deffff",
  "efffffffffefeg11/eefffffeffefeg29/dffffffffeg31/eg13/af9fcfffffff6fffff3ffffbg70/eg12/",
  "efffefefff6fefffeeffffffcg254/affffff7g40/ebg17/3g40/effefff3g25/effffffff6g11/efff7g4",
  "7/6ffffefffeg44/7g11/eg29/dfffddffffffcfeffeg18/7g20/efecfffccg17/dg45/2ag17/7g23/bg16",
  "/ag570/dfffffffff3fffffff9g15/5f5g21/dfdg16/bffffffff"]

/-- Packed bitset 51 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask51 : Nat := sunMask% [
  "g39/37g22/7g14/bfbfbg55/bg29/dffffdg12/dfdg20/dg51/7g53/7g266/bfffbg13/bfbg110/dg16/9f",
  "fffbg13/dg254/bffffff31ffff73g11/dg22/b9g11/bffff7g47/3fffff3g14/bff3g20/bg63/bg53/bg3",
  "1/dfffddffffffdg15/7fffffffffdg21/dfffddg17/dg45/3bg39/bfbg587/dfffffffdfbffdffff9dbff",
  "bffffffffdfdffd9fbbfdg33/7ffffffff"]

/-- Packed bitset 52 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask52 : Nat := sunMask% [
  "g40/3g17/bg21/bfbg55/bg34/dg14/dg20/dg47/dg59/dg173/dg90/bg146/bbffffbg13/dg254/bfffff",
  "f31ffff77g11/dg22/b9g11/bffff7g47/3g44/bg149/dfffddffffffdg47/dfffddg17/dg45/3bg41/bg5",
  "87/dfffffffffbfffffff9dfffbg13/dg20/dfddg24/"]

/-- Packed bitset 53 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask53 : Nat := sunMask% [
  "g39/bbg13/bffbg20/bffbbg13/7g41/bg29/5ffffdg12/dfdfffdfdg14/dg51/7g53/7g247/dg18/bg17/",
  "3fbg27/7g82/dg23/dg11/dg254/bffffff39ffff7bg17/bg16/b9g11/9ffff7g38/dfdffffff3g20/1ff3",
  "g20/dfdfff5g47/7fbfffffffbg85/dfffddffffffdg47/dfffddg10/dffffffdg45/3bg16/7g23/bbg595",
  "/dfbfffffffffbffbffffffffdfd7ff9fbbg35/7ffffffff"]

/-- Packed bitset 54 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask54 : Nat := sunMask% [
  "ff7fbbg10/3bg12/afafaag18/bfff3bffffffff7ffeffffffafffaebfaffaffffffaffffag11/7ffffffb",
  "ffffbg12/bffffag29/4ffdff4ffeff6ffcfffbg13/dff1g10/7g11/ddg14/6f7eg38/eef7g11/efffecff",
  "f7ff5ffffffffaag16/7g36/bffff7fffff5ffffffeg10/abfffffeg17/77g10/77g41/5deff77efffffff",
  "ffefefffffffff6feffffdfeff6feffffdg16/7f7fff7f5ffffffffeg29/6fcg13/af8ecfffffffeffeafa",
  "f46f6ffffdfffefe7g17/5ffffffffefag21/3ffffff7e7ff5ff5ffeffeffbabeffa2fefffeffff4ffcg22",
  "4/bg12/bg16/ag47/ebffffbg11/e3g11/7f7fffffffffbg16/effeg29/6ff7ff6ff6ff7ffffffbfeag35/",
  "3g14/effffeg60/eg14/e66g12/dfff55ffffffcfeffeg24/dfff7fffdffdfffef6cfffccg12/dfdffdfff",
  "fffffaf2g10/77g13/bf3f3g21/7f7g15/6effffefafbg13/eag565/3ffffdfffffffff1f3g21/7f5g21/d",
  "fdg16/bffffffff"]

/-- Packed bitset 55 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask55 : Nat := sunMask% [
  "g30/efeg35/7g17/efffffffffeg79/dffdg29/dg134/7g65/eg79/ddg15/eg18/dfefffffffffdg22/7fd",
  "g82/dg24/dffffffffeg35/5fffffeg281/eg107/eg35/7fffff6g63/eg95/dfffddffffffcfeg35/dffdg",
  "24/dffffdg38/7g23/7g17/6eg594/dfffffffff5g75/"]

/-- Packed bitset 56 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask56 : Nat := sunMask% [
  "g58/3bg22/aeg17/ag36/bffffbg44/dg20/9g41/eg39/eg17/edffffff5g173/dg15/efefffffffffefef",
  "fffffeffefeffffdg24/dffffffffeg45/af9fcg13/bffff7ffffdg24/dg53/efffffffffbg13/cg254/ag",
  "47/ebg17/3g40/effeg38/6fffffffffbg53/effffeg60/eg29/dfffddffffffdg47/dfffddg12/dffffdg",
  "36/bg25/7g17/7effffffafbg14/ag570/dfffffffff3g23/7g42/bffffffff"]

/-- Packed bitset 57 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask57 : Nat := sunMask% [
  "g68/7g107/dffdg29/dg182/dg24/eg72/ddg15/eg20/effeffffffdg24/dg82/dg24/dg399/7g82/6g48/",
  "7g14/eg95/dfffddffffffdg37/dffdg24/dffffdg21/7g40/7g17/7eg23/eg570/dg85/"]

/-- Packed bitset 58 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask58 : Nat := sunMask% [
  "g30/bfbffbg18/bfff3bg24/bfbffbffffffaffffbg36/bffffbg38/eg26/9g281/dg15/eg11/effffffff",
  "effeffffffdg24/dg72/bfffffffffdg24/dg63/7g268/ag66/3g40/eg41/6g63/eg95/dfffddffffffcfe",
  "g42/eg20/dffffdg36/bf3g23/7f7g15/7effffffffbg14/ag570/dfffffffff3g75/"]

/-- Packed bitset 59 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask59 : Nat := sunMask% [
  "g18/3ff7fbffffffaff7fa3ff2ag13/affafaefffefffffff3ffffbaffaae3ff2faffffffafffeag12/ag1",
  "1/afeff8ffffff2ffffaffffffefcffeg12/effffcffcffcafeffaffcffe3fcfffffffffbfdff9ffcg261/",
  "afff9fffffffaff2f8affffeffffffaffafafffabefff3fceffeffaff2d8ffffdfffffffff3fefffffff2f",
  "fff9ffffffaf4ff9ffffffaf8fcg13/bfffff3f1ffdffffffaf9fcfffffff6fffefbf1fd9ffffdg36/dfff",
  "6cffff7dg17/edg11/efffeeefff6fcfffeeffff6dcfffeceg224/bfbg21/2bffff66efff37bfffffffff7",
  "6ffffffbg15/aaag16/2efffeeefffffff3f3g21/dfcffe1f73ff3f22feg12/9ffffe3ffffeff6afbff8ff",
  "e5fcfff5g11/dfcffeffffff6f7g21/1f03faffe3efcfceceg18/0f0feeg24/cf8acag24/4feffcffffffc",
  "feffefff6eg13/6ff6fedfffefffdffdfffefeeffeccffffff4ffedfdfd7fddfdfdfffffffff3fafffffff",
  "ff6g11/3bfffffaafff33g10/76ffffffefffffffff6afffffbbg11/efffaaefffeeg116/2fffbfffffff8",
  "feef8ffffff4f6ffcffffff0f028effffff2f33ff9fffff4f0ffc2ffefaafbffe1f93f94ffe8faf0acfcfc",
  "efeg20/e7fcffffff7f77ff5fe6dg13/4ff7fccfffeeffffff6ffffedfdfdd7ff6fefffecfffefdfffceee",
  "ffffffffbfffffffff0ffeffffffff4f5fff1f6aff6f2bffffffff8f3aff9fffff4f4fff7ffbg14/6ffeff",
  "ffffffcfeg117/7f7fffffffff3f77ffffffff1f13fbbfffff1f13ffffffff5f77ff9fffbfff3fffffffff",
  "dfdfdf1f93fbffffffdf17dbffffff"]

/-- Packed bitset 60 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask60 : Nat := sunMask% [
  "g18/3ff7fbffffffbff7fb3fffag13/affafbg12/bfffffefffeg17/ebg36/3g37/cffdbfefffffcfff3g1",
  "3/dff9g276/affef9g12/bffafffffabffffbfdeffffffffaf9ffffdfffffffff7g14/dffffffffdffdg32",
  "/5ffdg26/7fdfffffdg358/bffffe6g17/eg22/eag17/2g14/3g23/dg43/6eg14/dg11/dg35/df73fbffe3",
  "eg55/dffafbg24/5ffffdffffffdffffffff6eg13/6ffeg10/dffdfffeffefffcdg14/d7fdg14/7fag21/7",
  "bfffffaag16/eg16/7efffffbbg15/eaeg121/6g11/dg11/5g23/6g11/cfffff7ffeffffffff5g11/effec",
  "fdg28/dffffff7f77ff5ff6dg13/4ffffdg12/7fffffdfdffd7ffefffffeg32/7g11/5f5fff5f6ag14/8ff",
  "ag14/7ffbg17/eg130/7g12/7g10/53g52/dg21/"]

/-- Packed bitset 61 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask61 : Nat := sunMask% [
  "g36/bffaag13/bffaffffffeg13/bffbae7g46/cg20/eg20/cg14/cffe3fcg279/bfffbfffffffbff2ffbg",
  "14/efffffabffff3g38/7ffffdg18/bfeg15/bg17/bfdfcfffffff7g379/e6eg16/6ffffffbg15/eaag85/",
  "9g19/dfff5fcfff5g55/ebeg85/5ffffdg30/7ffefeg15/efffffeccfffffffffedg33/eg18/aag16/7g16",
  "/effffffbbg153/eefeg18/bfeeaeffffff3f73ffbg17/bffffebff3fbfffeag49/7feeg14/7g10/efffff",
  "f7g11/7ffffeg252/7ff7g14/bfffff3f7fffffffff5f77ff9g47/"]

/-- Packed bitset 62 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask62 : Nat := sunMask% [
  "g30/bffffbfffeag13/bffbfbg18/effeee3ffbffffffffaffffag36/3ffffag38/effeffcfff3g13/dff9",
  "g276/bffff9g15/efefffffffff3fcefffffaff2f8g24/7ffffdffffffffeffbg42/af9fcfffffff6fffff",
  "bf1ffbg83/efffefefff6fcfffeeffffffeg254/abfffff6g40/eag17/2g38/dfcffe5ff3g34/6eg14/5g4",
  "7/7f2bfeffffeg55/efbag26/5ffffdffffffcfeffeg18/7g20/efeefffccfffffffffeffdfdffdg38/3bf",
  "ffffaag33/6efffffbbg15/aag146/6g23/7g32/7g376/3g53/d7g20/"]

/-- Packed bitset 63 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask63 : Nat := sunMask% [
  "g18/bffffbg12/bfffag13/affafbefffefffffffbfffffaffbaffff6g26/bg13/effdg18/efdg23/dffdf",
  "fffffffcfffbfeg279/ag11/aff2ffag11/bffafffffabffff3ffeffeg22/7fefffffffbffff9g18/afdg1",
  "5/bfffffff5ffdffffffafdfcfffffffeg379/77g17/6g22/eaeg67/bf7ffeg12/dg19/cffeffffffdg23/",
  "ef7g29/e7eg85/dffffdg30/effffedfffefffdffdfffefeeffeccg32/7fafffffffff6g18/eafff7g19/e",
  "fffffffff7ffffffbbg11/eg144/9g18/bfdfffffffffbffbffbfffffff5ffdbffffbffffffbffbffffff9",
  "g33/e7feg15/6g17/7ffffffeeg23/eg36/dg17/9f7fffff7fffffffffbffbff9g14/bg148/7fffffffffb",
  "f77g14/bfffff9f5g15/9fffffff7g15/9ff3g20/"]

/-- Packed bitset 64 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask64 : Nat := sunMask% [
  "f0f1f4f56444g13/06f0ffffffff06e1ffffffff86090f060f0f064f2f466fff0f004f8e8aaf66ff4fffff",
  "ff9ffd9f06002fafff3f95ff1fffffff94f21f84f05g13/84f81fffffff84f01fc4f47fccfcdfffffff8cf",
  "e9fa4ff1ff4f0ffbdfd9f84f0bg111/5f6fffa30ffffffff4420ff5f31ffffffff4623fff4efffcab8ff40",
  "22ff4f30fffeeefff135ffc8a8ff6ff2ff402fffcfe8ff42a2f0fbfff94e0g14/04f8ffffffff04e0fffff",
  "fff46fcffaeaaff26e2ff4fe4ffffa0ffbeaefff4ffff1dafffbeafff15b1ff4fff6f5575dfffffff54464",
  "fc4fc4fffffff44646f44cc4fc44ccfffffff46454f46445fcf44ffcccecfffffff5444ffdccccf4f646ff",
  "f1f0f1c018fffffff1f420f1cf80fffffff1d713f0cf80f8c080f8c308f0c403fccdcff0f004faffaaf2cf",
  "f0ffc00ff9cfe8fffffffff1f2ff7d13ffffffffecaaffef8ag15/0c2ff66c7ff6802ffffffff6446fff80",
  "6ffe8bfff6ff2ff600ffff9dfff6003g109/1f1f0f14f50fffffff14460f14f40g19/beaebf14040f14440",
  "f74455f5f044ffc8e8f3fff0f140fff9c8e8f3ff42fff5f1fffdf8ffffffff44f0ffcff8ffffffffcff6ff",
  "66f0ffc4f0ff44f0ffccf9ff44f4fff4f4ffccf8fffff0fff5ffffccf8ff44f6f2f1fffd4444fffffff544",
  "64f15f71fffffff8cfcafffffff040c0faeaeaf9fec8fffffff0f0c4f8c8e8f24ff0f3f0fffafaeaf240c2",
  "fcfdfdf74444fffffff55575f66f66fffffff55757f666eef544c4f66f66fc4c44fc4444fcfcccfeccecf6",
  "4ff4fffffffcccccf4ff46f0f1f0f14080fffffff14c21f24ff8ffffffff4602f04fa0f04180f04080f06f",
  "00f46f44fffffffac8a8f64ff8f5444ff8c8ccf8dcfaf3fbf2f36b22fffffff36e26g13/2fe22f66aa3f2f",
  "ae2ffee67f36ff2f6ef6efefbaefaefaaf26ffbfffffffbfbfbf26a22g109/df5f4f54464fffffff74464f",
  "74f44fffffff5465ff766e6f5d5d5f5555ffdcccef54444f5f45ffdccecf76ff6f5ff5ffdccccfdcccef1f",
  "1f0g13/dcca8f54f04fffffff54623f362a2f14081f141fff9cd8cfffffff1f404fbeaaaf34ff0f1400ff9",
  "f8cff34002f0f1f0f14000g13/04f00fffffff04602f454eef262a2f04000f9dddbf46444f2f024f8f8eff",
  "24ff0f1401ff8c8cff0c002fff1f0f5c040fffffff1c47ff0ef40fffffff0c752f0c0c0f2e3e2f0d040f1d",
  "551f4c444f2f266f8c8fff6cff0f1c0cff8fcc8ffffff"]

/-- Packed bitset 65 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask65 : Nat := sunMask% [
  "fff3f5g19/7ffdffffffff37f9ffffffffbfb9g14/7f7g15/77ff7g11/bf9f1dbg19/bdff9ffdffdg13/8e",
  "f91g20/eg16/afff1ffffbffbfffbf85fdbg119/eg11/bg14/77bbffffffffeeg17/efffff7g10/6ffffff",
  "fbg10/6fafcfbffff4g16/7ffdg20/e6fdg14/7fefffffabfffffffff6ffff5g12/db9ffeffffffffddfff",
  "ffff5fdf5fffff7fffffff5ffd7f4ffd5fefddg20/ef6g15/5fcfffdfffdfcf6d6g325/1f1f0ffdff7ffff",
  "fff15df1f3dfd1g20/eeg16/e6fff7f6f6fffffff3fff0fffffffbfffbfbfff2fffdfffffdg10/7fffffdg",
  "17/efffffccg41/dffffdfffff4g32/7g19/e4g22/6fff6fffffff77ff7g14/4fdefcfdg33/dffdg10/ddg",
  "20/efefeffffffffeffefffffffddfdg26/3fff3f3fffbg10/bff2ffbbf7f7g15/7g17/eeffff7fffffbg1",
  "3/bf2ff6ffeffffffff7ff7g13/3ffb3f6effffafeg16/effffffbbffffffff66g16/b7bb3g109/df5f4ff",
  "fff4fffffff75ff5f7fff7fffffffdffffffeff7ffd5g15/7e7g21/5ffffffdffdffccfefff3f3g14/ddff",
  "ffdfd5ffffffff7ffbffffffff51g41/bffffffdffffffff2fff2ff6g16/3fff3fffffff37ff7f6fffff2e",
  "g16/7effffag17/3fffffbg13/5f6ffccdefffffff5d7fff7fff7fffffff5fff7fccfdff6e7g15/7eefffe",
  "f6feffffffffeffef5fcfffdffdfffffff"]

/-- Packed bitset 66 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask66 : Nat := sunMask% [
  "fff3g36/bg10/bbg16/7g31/bfff3fbg43/8ff91g37/afff5ffffbffbfffbf8ffdbg146/77g10/eeg17/ef",
  "ffff7g10/6g18/6fbffffffff7g16/7g24/7fdg14/7fefffffabfffffffff6ffff5g13/b9g11/ddg17/7ff",
  "fffff5ffd7f5ffd5fffddg22/6g21/dfffdfff6d7g327/5g22/dff1g20/eeg16/e6fffff6f7fffffffbfff",
  "5g11/bfbfff3fffdfffffdg16/dg23/ccg46/dg86/7g28/dffcfdg33/dffdg10/ddg20/efeg21/dffdg32/",
  "3fffbg10/bff2ffbbfff7g33/efffff7g24/7g28/3ffbff6fffffffeg16/effffffbbg26/bfbbg112/7g21",
  "/7fff7fffffffdg12/d5g16/e7g21/5ffffffdffdfffcfffff7fbg20/dffdffffffff7g11/51g41/bfffff",
  "fdffffffffafffbffeg16/bfff7fffffffb7ff7feg24/effffeg17/bfffffbg18/ccg15/7g11/7ffffffff",
  "dfffe7g15/7eefffef6g10/effff5fcfffdffdfffffff"]

/-- Packed bitset 67 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask67 : Nat := sunMask% [
  "g28/dffffffff7ffbg44/7fff7g11/bfdf1dg30/dg13/dff95g20/eg16/effffffffbffffffbfc5fdg147/",
  "7fbg10/eg17/efffff7g10/efffffffbg10/6g30/dg23/dg14/7fefffffbbg14/5g13/b9g30/7g13/5ffd5",
  "fefddg38/dfdfffffffffcffd6g352/ddg21/eg16/e6fff7f7fffffffff3fffcfffffffbg60/dcg41/dg10",
  "/4g52/edg53/dffeg253/3ffbff7fffffafeg16/effffffbbg26/bfbb7g158/d5g16/e7g34/ccfeg28/d5f",
  "fffffff7g12/1g41/bg230/"]

/-- Packed bitset 68 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask68 : Nat := sunMask% [
  "fff3f7g31/bffbffffffffbfbbg48/bfff3fbg20/dff9g19/cff91g20/eg16/efff5ffffbffffffbfcffdb",
  "g241/7ffdg23/dg14/7fefffffabg14/5g13/b9g20/5fff5fffff7fffffff5ffdff5ffd5ffffdg38/dg14/",
  "d7g325/1fff3g19/3ffd1g20/eeg16/e6fffff6f7fffffffbfff5fffffffbfffbfffffffffdg46/ccg41/d",
  "g10/4g80/7g28/dg128/3fff3f3fffbg10/bff2ffbbf7f7g15/7g18/effff7g19/bg33/bffbff6fffffbfe",
  "g16/effffffbbg27/7bb7g111/5fdg14/dffdg26/d5g16/e7g34/ccfffff3f3g15/dffffffddffffffff7g",
  "11/51g41/bg15/2fff3g19/3fff3fffffff37ffff6fffff3g17/7effffag17/3fffffbg35/7g11/7fffffc",
  "ffdff7e7g15/7effffef6g10/eg21/"]

/-- Packed bitset 69 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask69 : Nat := sunMask% [
  "g37/7ffbg26/7f7g31/bfdf1g45/dff91g20/eg16/efff1ffffbffffffbfcffdg147/7ffbfffffffffeg17",
  "/efffff7g10/eg18/6g30/dg23/dg14/7fefffffabg14/5g13/b9g30/7fffffff7fff7f5ffd5fefddg22/6",
  "g15/dfcfffffffffcffd7g350/dfd9g21/eg16/e6fffff6fffffffffbfff9fffffffbfffbg32/dg24/cg41",
  "/dg63/eg191/bfffbg13/3ffbbf7f7g39/7g53/3ffb3f7fffffafeg16/effffffbbg26/bfbbg138/7g17/7",
  "fff5g15/7e7g21/5g13/cg28/dfdfffffffff7ffbfffffffff1g41/bg230/"]

/-- Packed bitset 70 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask70 : Nat := sunMask% [
  "g37/efebg10/6fffcfcf4f5f4f6g13/cf9faf6g17/5ffdg47/bffffffffeffe7feffe7feefeg14/effffff",
  "efaffffffffeefeg149/eg15/7fffffffbcffffefffffffffcfe9ffeffaff4fag11/ag41/effffffff5ffe",
  "ffffefff3feaff7feeffffffffbfaeffffffffbfafffffffff1ff9g21/4fe4g14/eeeefddffdg13/d7fd4f",
  "fe6effffffffdccecg19/5ffcg129/efbg29/efff7g11/eg13/bfffffffff7f9fffffffff6f8g129/5g28/",
  "bfaeff545eff15fcff7e6g15/3fffff9f2g34/5ff0g23/bfffcffff7df5fffffdg14/def8fffff8g14/5g2",
  "3/efedg13/eefeffffffff6f4effeeeefffffddg19/eeffdf7f4fffffffffeeg256/bffbaf7fbbff2feeff",
  "ffee7ffffffffefeffffffffaffaaffeffbg13/bffbg129/4ff4g14/eeffff77f7fffffffff5g11/6g10/d",
  "dfdg20/cg25/b9g17/bfb73b3fbf5bffdd7fff9dd9dg13/bfbbbg19/b5g219/"]

/-- Packed bitset 71 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask71 : Nat := sunMask% [
  "g40/bg10/eg13/eg13/cf9faf6g17/5ffdg47/bg14/effefffefeg14/effffffffeffffffffeefeg174/ef",
  "fffefffffffffefefffeffeff6feg11/ag50/5ffeg11/aff7feeg10/ag24/9g24/4g19/dfffdg17/eg13/d",
  "feecg19/5ffcg345/5g30/eeg11/effff6g15/7fffffffeg34/7g30/cg28/deg22/5g23/eg28/6ffeg38/7",
  "g11/eg257/bffbbf7fffffafeeg15/efeffffffffaffaag22/bg129/4ffcg23/7g35/dg20/cg26/9g17/bf",
  "ff3f3fff5g29/bfbg20/dg219/"]

/-- Packed bitset 72 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask72 : Nat := sunMask% [
  "g55/dfffdfdfdg324/bg18/9ffffffffdg13/bg50/dg11/bffbg14/bfbg24/bg21/5ff7g38/7g16/dfdfdg",
  "188/7g47/7g131/5g35/5ffffd5g28/dg36/5ff1g23/bfffdffff7ff5g20/dff9fffffdg14/7g26/dg65/d",
  "g271/bffbbfffbfffbfffffffff7g19/bffbbg22/bg129/5ffdg57/dfdg46/b9g17/bfbfbbffbfdbffddff",
  "ff9ddbg39/7g219/"]

/-- Packed bitset 73 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask73 : Nat := sunMask% [
  "g40/bg14/dfffff5fdg21/7g302/bg29/bg11/bg50/dg11/3ffbg14/bfbfffffffffbfbg12/bg21/dffdg1",
  "9/ddg34/ddffdg19/7g168/7g47/7g131/5g28/bfbfffffffff15g22/3fffffbfbg34/5ff9g27/dffff7ff",
  "dfffffdg14/dff9fffff9g14/7g26/dg25/7fdg309/bffbbfffffffbg29/bffbbfffffbg16/bg129/5ffdg",
  "20/7g35/dffdg67/b7bfffbfdfffddffff9ddg40/7g219/"]

/-- Packed bitset 74 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask74 : Nat := sunMask% [
  "g55/dg98/bg249/dffdffffffffdg13/bg50/dg14/bg16/bg24/bg24/5g23/dg33/dfdg154/bg83/bg129/",
  "5g70/dg36/5ff1g23/bfffdffff7ff7g20/dff9fffffdg14/7g364/bffbbfffffffbg29/bffbbg22/bg129",
  "/5ffdg59/dg46/b9g17/bffffbffffdffffdg24/bbbg240/"]

/-- Packed bitset 75 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask75 : Nat := sunMask% [
  "fff5feg31/4ff9ffffffffcf29ffcf8fafdg11/5f1bffcf9faf6fffeg11/bfdf19bg43/c4f8ffffffffcff",
  "f9fcffeffccfcfffffffffcfedfeefffff5faffffffbfc4f8bg128/6ffag28/bfff7ffbffffbeffffeffff",
  "fffffefeeffeffeff6fafffefeaff6fabfcg35/cfe8ffffffff4ffcffefaeffeffaffcfecffffaaffffaef",
  "fffffff5fafffffafffdfb9g20/54ffcg13/57fdffccfcffc7fcffffffffefffef5ffdffffffffccfecfff",
  "ffff54fcffffffffcffceg325/5f5g15/157g27/bfaeff544eff9ffefffc6dff5ffeffff8eff3fffff3faf",
  "ffbfaeg10/dfdg14/66feg20/67ffffd4ffff75fdfffffdg14/ccfcg14/eefeff4ffef6f7g16/5efeg25/1",
  "50cffaeaeag13/0f0eeg25/ac8cag127/36efbg14/7eaff27faff777fffffffffaffeef6ffeffffffffbfb",
  "bbffeffaf76fefffeaeefffefbg20/6ffeg13/2feaff66feffafeeffffffffbfffeffefeffffbbffeefaaf",
  "2effbfffffffbfbfbfb7bbg112/5fcg14/cffcg15/6ffff67ffffd5ffff55fffffffeffc6g10/dffdfffff",
  "effffffffeeffffccfef7f7g15/dg17/577fff377fff151dff151fff9fffdfffffffff5fffbfbfbfffffff",
  "159dffffffffb71dbf4fffdg31/8ee8ff455fff2f6aff040e8f9fffff4efcff2f0affcfdeff2eff8f1599f",
  "faeaeffcc0fafffdg15/1c6g15/0effff8c5fff2f3fff6d4fff9fffff7dffff2f2fffffffff6eg10/afeff",
  "ffffff"]

/-- Packed bitset 76 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask76 : Nat := sunMask% [
  "fff7g36/bg10/bbg22/3bg24/bfff7fbg43/cef9g20/dcg11/cffdfeffffffdfbffffffbffcf9g266/5g17",
  "/dfefffffabffffafffffffff5g13/b9g20/5fffcg13/57fdffccfdffd7fdg14/dg11/efffeg22/deg325/",
  "5g47/bg18/e6g15/bg11/bg30/6eg22/efffffdg29/ceg22/4g23/5efeg25/b57dg50/bcfdg128/36ffbg1",
  "6/bff2ffbff777g15/7g11/bfbbfffeffff7eg35/6ffeg13/3ffbff6effffbg18/effffffbbffeffbag20/",
  "7bbg112/7fcg14/cffcg20/efffffd7g16/e7g10/dffdg20/cefefff7g34/7g11/53g41/bg15/6g35/bfff",
  "ff6fffff3g17/7effffag17/3fffffbfffffeeffag19/3c6g15/7fffff8cffff3f3g15/7dg17/eg21/"]

/-- Packed bitset 77 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask77 : Nat := sunMask% [
  "g37/7ffbg14/dfefffdg17/dfbfaf7g65/d4g10/dfffdfdffffffeg11/cffdffffffff5g271/ag16/effff",
  "ffag16/aeffffffff5fag33/dcffcg19/dcg20/eg13/ddfecfffffff7g401/9g19/bfff3fffff3fag34/6e",
  "feg20/6g20/dg14/cefcg44/defeg211/7eeg21/7g20/eff7g23/7ffeg50/3ffbff7efeg21/eg11/efaaff",
  "effbg146/cffcg15/effff7g24/eg10/dffdg43/dg17/77ffff377fffffffff5f7fff9g84/eeeff557ffff",
  "fffffdeeecfdg17/dffefffeffcfd5fdg121/"]

/-- Packed bitset 78 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask78 : Nat := sunMask% [
  "fff7feg31/dff9g14/cfbfffdg13/3bffcfbfafeg65/c4g10/cfffffcfffffdcg11/cffdfeefffff5g232/",
  "dg37/ebg14/efbg17/bbffffafffffffffdfeg33/dfffcg13/dffdffccfdg14/efffefdg11/cdffcffffff",
  "ff6g394/df7effbg19/aeffbg42/77g22/6g35/cefeg25/ef7g16/7efeg212/6g17/7eefff7g19/eeg28/e",
  "g50/bffbffeffeg14/bfffeffefeffffbbffeefaag135/7fcg14/effcg15/6g17/7fffffffefff7g10/dff",
  "dfffffeg21/7g15/dg17/d77g15/9f3fff9g13/7g15/95g55/9ffddg10/dfbfffdfffffdffdffff3bg12/9",
  "fddg34/9f7g15/bfffffddg12/7fff9ffffffdg39/"]

/-- Packed bitset 79 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask79 : Nat := sunMask% [
  "g37/7ffbg10/edg26/cf9faf6g17/df1dg44/dff9g21/efeg14/effffff5faffffffffc4f8g179/effffff",
  "fffefefffeffeff6fag11/eg50/5ffcg16/eeg10/afffffffff5g13/b9g21/effcg19/ddfdffdffdg26/ee",
  "feefffffff5dg10/cffcg344/35g28/bfaeg15/e6g15/3g42/6g29/dcg28/ceg22/4g26/eg25/7d4eg50/e",
  "cdg255/3ffbff7fffffafeeg15/efeffffffffeffaaffeg16/bfbbg129/cffcg26/d5g16/e6g10/dffdg20",
  "/ccg53/5g40/7bg57/7fffff6g42/7g123/"]

/-- Packed bitset 80 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask80 : Nat := sunMask% [
  "g26/7f7fffffffff7f3g10/eg11/6fag13/ce8fafeeffcg11/bfc626fffffffff7ff7g14/7ff7g16/b3g13",
  "/e7fe7ffefeg18/bff6feffffffbfe6feg118/e7eg28/3ffff5fffffefcffffffff7f7efffeeffff33fffc",
  "dedffefffff4ceg10/2ag11/7g14/dffdg20/dffcg11/2ffffe6ffffb2ffffafffffffffdg13/b1g10/7dd",
  "g16/d5g13/dffd5fcfcccg21/7effcffecfffffffdfccffffffffcffcfffffffffccg29/7ffffdg18/7fff",
  "feffffff3g10/efffffdcg25/7g16/bbg21/6e7g14/ee7g15/effaffffeg10/73g117/7f7g15/dg24/eeg1",
  "1/6ffff67ffff76g14/dceg23/dg16/dg24/cg28/deg11/dg10/5eg28/5g22/effeg50/eg228/ef66g25/b",
  "ff33fffffffafeeffffffffbfff7ffef6ffffbbffaffaag19/bfbbg118/cf4g14/7ff7g15/7f7fdf5f5g14",
  "/e6g11/efcfffffffdg12/ceg30/5g12/bfff7f3fff1f5g27/bfbg20/dg219/"]

/-- Packed bitset 81 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask81 : Nat := sunMask% [
  "g38/7fbg60/bg52/bbg20/eg20/bg11/bfeg152/bg10/eg17/efffff3g107/bbg29/bg50/efeg23/7g17/e",
  "fffffffffeg43/7g53/eg281/eg17/6fffff7g83/eg105/eg311/bffbbfffffffafeg23/bbg26/bffbg154",
  "/7fffff7g16/e6g79/bfffffffff3g272/"]

/-- Packed bitset 82 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask82 : Nat := sunMask% [
  "g40/bg10/eg27/cf9fag17/bfdff7g47/bg21/efeg21/efeffffffbfeefeg149/bg29/eg21/dg13/ag50/d",
  "ffdg28/bg24/9g47/d5g34/ecg22/cg161/eg15/eg17/effbg16/3g160/eeg16/6g21/dg67/cg28/deg22/",
  "5g52/effeg50/eg257/bffbbfffffffbg29/bffbbg19/bffbg154/7fffdg18/e7g13/cfffffffdg12/cg44",
  "/bfff7fffff5g52/dg219/"]

/-- Packed bitset 83 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask83 : Nat := sunMask% [
  "g40/bg60/bfdg50/bg21/eg23/effffffffbfeeg151/bg51/7g64/dffdg16/eg36/9g44/dffd5fdfddg38/",
  "dfddffffffffcffdg376/eg17/6g89/cg52/5g52/eg311/bffbbfffffffafeg16/eg34/bffbg154/7f7fdf",
  "5g16/e7g21/dg12/cg44/bfffffffff5g272/"]

/-- Packed bitset 84 in the quad geo1r05neg x certificate. -/
noncomputable def certificateQuadGeo1R05NegXMask84 : Nat := sunMask% [
  "g40/bg60/bg52/bbg20/eg32/bfeeg151/bg142/bbg29/bg76/7g107/bg10/eg306/6g142/7g29/7g22/eg",
  "311/bffbbfffffffbg25/bbg26/bffbg135/7g18/7g22/e7g34/eg44/bg282/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R05NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R05NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R05NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R05NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R05NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R05NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R05NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R05NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R05NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R05NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R05NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R05NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R05NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R05NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R05NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R05NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R05NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R05NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R05NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R05NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R05NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R05NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R05NegXMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R05NegXMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R05NegXMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R05NegXMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R05NegXMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R05NegXMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R05NegXMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R05NegXMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R05NegXMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R05NegXMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R05NegXMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R05NegXMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R05NegXMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R05NegXMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R05NegXMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R05NegXMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R05NegXMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R05NegXMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R05NegXMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R05NegXMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R05NegXMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R05NegXMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R05NegXMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R05NegXMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R05NegXMask46
private noncomputable def m47 : Nat := certificateQuadGeo1R05NegXMask47
private noncomputable def m48 : Nat := certificateQuadGeo1R05NegXMask48
private noncomputable def m49 : Nat := certificateQuadGeo1R05NegXMask49
private noncomputable def m50 : Nat := certificateQuadGeo1R05NegXMask50
private noncomputable def m51 : Nat := certificateQuadGeo1R05NegXMask51
private noncomputable def m52 : Nat := certificateQuadGeo1R05NegXMask52
private noncomputable def m53 : Nat := certificateQuadGeo1R05NegXMask53
private noncomputable def m54 : Nat := certificateQuadGeo1R05NegXMask54
private noncomputable def m55 : Nat := certificateQuadGeo1R05NegXMask55
private noncomputable def m56 : Nat := certificateQuadGeo1R05NegXMask56
private noncomputable def m57 : Nat := certificateQuadGeo1R05NegXMask57
private noncomputable def m58 : Nat := certificateQuadGeo1R05NegXMask58
private noncomputable def m59 : Nat := certificateQuadGeo1R05NegXMask59
private noncomputable def m60 : Nat := certificateQuadGeo1R05NegXMask60
private noncomputable def m61 : Nat := certificateQuadGeo1R05NegXMask61
private noncomputable def m62 : Nat := certificateQuadGeo1R05NegXMask62
private noncomputable def m63 : Nat := certificateQuadGeo1R05NegXMask63
private noncomputable def m64 : Nat := certificateQuadGeo1R05NegXMask64
private noncomputable def m65 : Nat := certificateQuadGeo1R05NegXMask65
private noncomputable def m66 : Nat := certificateQuadGeo1R05NegXMask66
private noncomputable def m67 : Nat := certificateQuadGeo1R05NegXMask67
private noncomputable def m68 : Nat := certificateQuadGeo1R05NegXMask68
private noncomputable def m69 : Nat := certificateQuadGeo1R05NegXMask69
private noncomputable def m70 : Nat := certificateQuadGeo1R05NegXMask70
private noncomputable def m71 : Nat := certificateQuadGeo1R05NegXMask71
private noncomputable def m72 : Nat := certificateQuadGeo1R05NegXMask72
private noncomputable def m73 : Nat := certificateQuadGeo1R05NegXMask73
private noncomputable def m74 : Nat := certificateQuadGeo1R05NegXMask74
private noncomputable def m75 : Nat := certificateQuadGeo1R05NegXMask75
private noncomputable def m76 : Nat := certificateQuadGeo1R05NegXMask76
private noncomputable def m77 : Nat := certificateQuadGeo1R05NegXMask77
private noncomputable def m78 : Nat := certificateQuadGeo1R05NegXMask78
private noncomputable def m79 : Nat := certificateQuadGeo1R05NegXMask79
private noncomputable def m80 : Nat := certificateQuadGeo1R05NegXMask80
private noncomputable def m81 : Nat := certificateQuadGeo1R05NegXMask81
private noncomputable def m82 : Nat := certificateQuadGeo1R05NegXMask82
private noncomputable def m83 : Nat := certificateQuadGeo1R05NegXMask83
private noncomputable def m84 : Nat := certificateQuadGeo1R05NegXMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [17109, 46009, 57, 17154, 158142, 50287, 153137, 49209, 161531, 13771, 76445, 25177, 18767,
    183763, 67569, 130759, 31664, 5762, 134240, 141526, 372, 95222, 49271, 31908, 56016, 25587,
    25896, 46531, 24324, 17391, 97640, 939, 105200, 147808, 5947, 70825, 80535, 35034, 18001,
    140717, 90815, 39701, 56006, 25252, 124167, 71814, 91581, 137080, 65987, 31726, 25849, 31702,
    39396, 127405, 196788, 155382, 154623, 135041, 31850, 22587, 49337, 108890, 19752, 52552,
    14102, 34344, 23578, 72143, 130137, 30819, 135073, 105243, 411, 31637, 101401, 136438, 24232,
    33268, 87167, 55998, 162171, 165801, 161568, 139311, 52897, 49437, 755, 5822, 97541, 91592,
    134307, 145863, 78945, 80290, 92570, 35111, 62124, 193397, 141829, 20003, 50573, 35813, 19099,
    7606, 18960, 167941, 125850, 34861, 102109, 14708, 50482, 98082, 164836, 1556, 41023, 18089,
    57003, 87401, 98015, 59904, 27372, 35805, 40626, 72784, 148007, 68854, 145437, 30047, 141277,
    14561, 167866, 47254, 166554, 70836, 180237, 119603, 68876, 51265, 191323, 193270, 40653,
    178470, 179373, 8349, 67939, 71615, 8456, 82227, 110854, 181366, 140401, 82538, 137501,
    154964, 176065, 81551, 68966, 56876, 173581, 36525, 68048, 15281, 90670, 2815, 2109, 2113,
    82318, 94806, 128495, 69015, 121386, 162584, 51484, 55587, 24040, 27261, 101894, 41507, 24746,
    19159, 104693, 153364, 98470, 105587, 161240, 174925, 61593, 98537, 153380, 29942, 22765,
    59703, 108981, 165353, 161794, 137464, 159587, 162984, 150390, 36415, 60728, 109231, 60746,
    9562, 68925, 51380, 63949, 140122, 165416, 53495, 30270, 64124, 158316, 20957, 59822, 98819,
    26901, 30086, 68584, 61290, 102381, 57199, 14905, 91707, 8863, 136845, 80584, 67891, 8900,
    112096, 2922, 52878, 103901, 188164, 183494, 145082, 110785, 40930, 2997, 63825, 78474,
    184644, 42079, 14794, 193192, 49843, 63396, 9034, 161869, 9056, 9112, 114184, 137487, 165382,
    77394, 54932, 15363, 139439, 3297, 9910, 128008, 128249, 55120, 53708, 192308, 156071, 55178,
    3576, 64715, 174987, 93367, 156108, 180411, 122710, 211048, 166785, 42925, 57746, 217811,
    121013, 190002, 50663, 88319, 125128, 151295, 57793, 192213, 180438, 203111, 91892, 203978,
    196016, 186021, 180485, 149467, 171314, 93558, 10603, 106843, 109597, 128756, 151482, 78522,
    188341, 151513, 48459, 203729, 169554, 54306, 62582, 151645, 142526, 125535, 4205, 16336,
    43669, 86729, 4319, 28413, 138430, 136894, 195277, 52159, 88771, 178872, 146789, 169659,
    128876, 50067, 112781, 220265, 208747, 138562, 202601, 99901, 50148, 176295, 88925, 99938,
    16424, 142720, 99964, 208770, 60307, 83682, 215824, 170769, 100075, 74755, 151954, 218595,
    44300, 182313, 119392, 96205, 44367, 83883, 107445, 44501, 168149, 79014, 213091, 183641,
    44548, 142996, 86975, 85588, 107615, 5036, 138688, 190879, 37757, 94378, 143063, 182441,
    123745, 37886, 129097, 84129, 134660, 147154, 117356, 204036, 5310, 147255, 123868, 85603,
    220272, 100475, 208856, 172912, 208907, 75587, 173096, 176929, 217926, 170897, 118618, 208942,
    177110, 104444, 138905, 12383, 55375, 48928, 113348, 208964, 208978, 140221, 68260, 140568,
    193879, 154580, 197599, 190376, 138946, 118655, 211898, 108061, 38307, 66803, 220303, 65231,
    217692, 214390, 84467, 154518, 198437, 192877, 113530, 182820, 12728, 138985, 114637, 113560,
    200486, 12852, 218238, 183702, 194165, 215267, 152721, 70420, 78248, 213802, 171501, 89824,
    196699, 209021, 118959]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat := [71690]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [38, 134824, 13592, 25402, 30712, 5530, 5538, 22416, 55390, 49180, 134230, 31524, 319, 153720,
    81624, 153162, 157462, 17300, 38871, 136069, 134165, 77911, 220, 29822, 141067, 72000, 118836,
    33681, 110614, 115, 55718, 21572, 71932, 86542, 18775, 85, 14048, 295, 155354, 46136, 135065,
    565, 6591, 68641, 208715, 34281, 150086, 113844, 39045, 134279, 986, 34328, 29861, 1070,
    68679, 130924, 39846, 81240, 22290, 60432, 51184, 34482, 35012, 15507, 67227, 6617, 17507,
    139281, 46306, 5952, 6210, 55840, 72238, 72281, 51131, 185984, 5925, 49366, 39013, 60676,
    126849, 53203, 7625, 56242, 126085, 73763, 120984, 155630, 55445, 25207, 38910, 50923, 134293,
    5865, 39142, 148440, 62816, 118098, 61922, 24364, 126912, 211913, 90498, 104807, 105368,
    118869, 129946, 115646, 23951, 17864, 96272, 2194, 6039, 78117, 32806, 13940, 6016, 95275,
    47196, 92775, 56224, 78302, 162510, 17820, 98124, 7086, 67046, 7100, 153917, 21773, 153939,
    40300, 15205, 109202, 81296, 118779, 82263, 115776, 159019, 23065, 175589, 162287, 169058,
    105912, 87990, 126344, 143872, 148108, 88464, 127599, 208403, 136472, 197470, 148247, 143979,
    154472, 81087, 75453, 206901, 89708, 212165, 45471, 23390, 162564, 32400, 117819]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [25167, 23505, 25447, 78096, 94608, 13874, 5516, 19390, 126832, 23794, 60995, 144081, 385,
    34019, 65873, 32495, 92322, 67904, 33239, 54585, 96622, 97317, 25916, 17742, 39037, 19639,
    155027, 46736, 85843, 193256, 162604, 15069, 46871, 1823, 166460, 130567, 82159, 112176,
    87805, 2514, 164774, 195259, 105732, 192425, 172488, 156420, 176778, 120531]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25167, 23505, 25447, 78100, 150176, 34354, 60995, 144081, 548, 159366, 385, 34019, 126832,
    23794, 33757, 62543, 33294, 62428, 33239, 54585, 6174, 188864, 5906, 147776, 97958, 195453,
    115648, 144478, 112176, 2514, 2031, 164774, 2141, 105732, 3512, 200026, 62281, 165774, 156420,
    151931, 37420, 120531]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [25167, 21953, 19406, 68520, 78100, 13874, 62535, 126832, 144081, 67904, 96622, 23759, 150176,
    24342, 23927, 25916, 25220, 97317, 70706, 62428, 147776, 39037, 155027, 188864, 150301,
    103839, 97958, 22923, 178329, 166460, 144478, 82159, 112176, 56806, 68941, 2141, 164795,
    62281, 172465, 172488, 156420, 138633, 129112, 152846]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [23505, 46019, 19404, 17450, 25447, 94608, 33749, 23794, 60995, 92322, 97317, 32525, 34354,
    81188, 59667, 1296, 17742, 96622, 180208, 33294, 5906, 39037, 155027, 6174, 6515, 22923,
    178329, 145649, 195453, 115648, 130567, 200141, 105862, 87805, 2514, 2031, 161164, 126542,
    4182, 151931, 185578, 176778, 120531, 152709]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [18700, 30704, 5522, 18708, 38710, 13592, 25402, 25167, 23505, 55390, 49180, 33757, 62543,
    97303, 30773, 141067, 72000, 50849, 134751, 243, 19601, 155354, 46136, 101534, 130844, 49656,
    150088, 14122, 113844, 51019, 62633, 125635, 385, 92349, 34019, 162874, 6353, 130986, 78872,
    54813, 76879, 5925, 59667, 25220, 39015, 62816, 118098, 135065, 571, 32806, 13940, 39142,
    148440, 62837, 6759, 126849, 53203, 23925, 1296, 23625, 186155, 139270, 19784, 140059, 131026,
    140069, 131045, 33294, 62428, 173533, 185983, 6210, 55840, 34201, 87234, 14144, 55445, 96850,
    25207, 134341, 101543, 76566, 6425, 31624, 507, 53053, 56538, 29869, 1070, 54608, 6110, 6174,
    188864, 14198, 676, 126883, 80516, 97958, 149883, 195453, 20560, 2031, 2141, 18819, 1073,
    39241, 167707, 199075, 155581, 79329, 121626, 2045, 19121, 197951, 8678, 61802, 98327, 8881,
    63786, 42212, 32224, 35704, 36326, 130817, 72310, 47196, 92775, 105434, 15581, 103839, 145649,
    7051, 67033, 105368, 129946, 66132, 15126, 128423, 24585, 53391, 20710, 143773, 73332, 103997,
    93079, 53394, 102279, 98758, 81708, 150816, 47548, 56502, 51933, 15862, 79524, 73859, 112071,
    97833, 181720, 64330, 57256, 115322, 104034, 24829, 171520, 99198, 220313, 207733, 193312,
    137838, 213468, 169244, 116299, 209127, 189915, 137961, 220334, 52074, 28056, 143872, 148108,
    62281, 156306, 28248, 172479, 169622, 93896, 149326, 167152, 55348, 107123, 110404, 151931,
    156581, 11722, 148247, 143979, 185576, 182420, 172787, 145605, 103075, 5346, 143201, 170278,
    207365, 31431, 185824, 16817, 220206, 30663, 139126, 204764]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [38, 134824, 18775, 85, 126832, 23794, 55718, 21572, 319, 153720, 134165, 77911, 22290, 60432,
    157462, 17300, 208715, 34281, 220, 29822, 986, 34328, 149166, 144844, 60995, 144081, 23759,
    32525, 39045, 134279, 31077, 70775, 22030, 55797, 72294, 25601, 35012, 15507, 6016, 95275,
    7625, 168917, 92436, 56250, 26619, 139350, 23951, 17864, 96272, 2194, 174216, 180564, 75110,
    168710, 89708, 32414]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [38, 134824, 17095, 49189, 46213, 190, 50891, 55718, 19496, 21572, 21933, 153734, 17450, 68520,
    196804, 54054, 38828, 33823, 19582, 23741, 35012, 5906, 62921, 15507, 147776, 54075, 23759,
    32525, 14529, 155374, 120828, 25679, 22697, 41846, 197921, 59603, 77924, 31077, 26092, 70775,
    155403, 6016, 95275, 7617, 92436, 56250, 139350, 112176, 2514, 79381, 144743, 92725, 20398,
    191118, 197856, 180564, 4494, 75110, 176460]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [38, 134165, 46213, 126832, 85, 21572, 319, 141151, 76539, 50883, 22290, 157462, 34281, 220,
    17300, 68520, 978, 149158, 144836, 38828, 29822, 144081, 96846, 26092, 35012, 166016, 30788,
    33823, 54069, 79131, 155027, 14529, 120828, 25679, 161762, 118836, 19582, 55797, 134279, 5906,
    67003, 147776, 95275, 54538, 155374, 161554, 137025, 144942, 31566, 23759, 77924, 39045,
    53220, 22697, 79216, 47788, 40983, 56250, 26619, 23951, 17864, 41666, 112176, 90165, 96272,
    20398, 2194, 120984, 164796, 193432, 183819, 36254, 42034, 102521, 64640, 213832, 169437,
    3901, 179564, 91469, 156340, 180564, 144612, 97252, 196981, 58511, 176460, 196257, 124404,
    90878, 32414]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [134824, 77911, 190, 23794, 18775, 55718, 153720, 31265, 55728, 19496, 60432, 17300, 208715,
    157462, 29822, 17450, 34320, 149158, 144836, 19582, 220, 60995, 956, 155403, 15507, 113730,
    6790, 23741, 62919, 39037, 154533, 14529, 155374, 25679, 46672, 110614, 38828, 22030, 39045,
    5906, 147776, 72505, 6016, 171928, 120828, 39788, 14259, 128364, 29753, 32525, 59603, 134279,
    71558, 22699, 56389, 7625, 168917, 121778, 167998, 23951, 17864, 41666, 90165, 2514, 79389,
    96272, 73763, 161159, 2194, 195430, 114236, 82453, 8784, 98898, 16011, 106291, 181999, 192527,
    74135, 187117, 4494, 190147, 88886, 220060, 156611, 75110, 175874, 139590, 120470, 152358,
    89708]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38, 134824, 25167, 13592, 30712, 19406, 55390, 68520, 17300, 62543, 78100, 136069, 23759,
    157462, 38871, 21572, 153720, 46136, 85, 29822, 18775, 134165, 196, 141067, 71932, 50883,
    144081, 319, 220, 123, 38828, 155354, 33823, 243, 118836, 68649, 150301, 97303, 130844, 6591,
    6697, 131045, 35012, 548, 126849, 135065, 34019, 139270, 53203, 55840, 188864, 22290, 31566,
    17507, 50430, 126883, 140059, 39677, 126832, 110614, 113844, 24342, 5927, 72238, 46663, 34281,
    24188, 51184, 25220, 60676, 46736, 68679, 104013, 150176, 55445, 25601, 31077, 50923, 23927,
    95275, 67227, 56242, 104807, 2141, 169058, 20390, 120984, 55797, 13940, 39119, 49366, 39013,
    5952, 79131, 39142, 68740, 7625, 154673, 7797, 7086, 129946, 115646, 23951, 113880, 7131,
    17864, 144478, 66289, 129812, 47865, 68941, 56850, 30276, 2194, 197145, 153965, 118123, 32187,
    47548, 209054, 32806, 14144, 62428, 1070, 101543, 147776, 14375, 6016, 72310, 56538, 31988,
    114054, 66097, 189664, 103839, 103927, 97958, 40498, 161738, 98035, 103939, 145649, 78302,
    26619, 47810, 26391, 178519, 67033, 105368, 15085, 121660, 66132, 67046, 68839, 24585, 40300,
    113833, 20226, 112176, 53391, 147964, 7993, 162067, 3084, 1995, 49872, 2015, 142013, 96272,
    148756, 126085, 150925, 91389, 69032, 194392, 151191, 18388, 163400, 30497, 200026, 71259,
    177547, 179564, 174216, 62281, 202110, 186842, 166978, 180564, 172465, 4478, 188128, 210717,
    190070, 74446, 58511, 148247, 160671, 5064, 94393, 180063, 154473, 139704, 81085, 187992,
    45265, 12708, 45339, 213701, 147555, 188018, 186508, 76080, 183215, 45544, 162564, 139126,
    204764, 32400, 220345, 143561]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22416, 5538, 21953, 114673, 139281, 81624, 55718, 72000, 31524, 29713, 130737, 134230, 153162,
    80287, 25916, 65943, 208715, 19390, 46276, 25207, 51131, 191, 295, 62931, 148440, 118098,
    2494, 56806, 115776, 97317, 70706, 6039, 150086, 96846, 38910, 34596, 15507, 155027, 136567,
    14009, 6617, 128332, 96132, 178329, 153903, 166460, 153921, 82159, 109202, 68009, 23065,
    41834, 164795, 220317, 211975, 88464, 154439, 4494, 197470, 152012, 75453, 182783, 206901,
    152846, 200667]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25402, 18708, 18702, 136944, 54181, 46213, 19788, 191, 6174, 130737, 19601, 14122, 161554,
    139281, 13912, 46276, 19390, 30773, 80287, 34469, 385, 31624, 70706, 47156, 25203, 62931,
    1310, 54069, 76566, 34201, 199075, 32929, 33757, 49656, 81818, 96846, 26092, 34596, 155027,
    6110, 162248, 131026, 149883, 7491, 41657, 20710, 2031, 99024, 53346, 8068, 150816, 106779,
    160002, 177602, 156340, 154057, 151931, 196981, 31431, 186361]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [18708, 18702, 136944, 13831, 19788, 81624, 13686, 130737, 65943, 161554, 46276, 80287, 34469,
    18027, 87269, 19390, 295, 81818, 47156, 31920, 85000, 70706, 26092, 54069, 162248, 131026,
    96132, 24533, 191750, 32929, 115776, 96846, 54813, 1189, 67003, 34596, 128332, 199075, 149883,
    35122, 76934, 41024, 161144, 82159, 47050, 56798, 118887, 15267, 99024, 103997, 85776, 144505,
    159863, 211975, 156340, 152012, 196981, 194855, 120531, 211021, 119453, 220361]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [25402, 5530, 22416, 18708, 5538, 49180, 18702, 23505, 136944, 55718, 134230, 208715, 6174,
    139281, 29861, 148440, 565, 13912, 72000, 25207, 33757, 19601, 6039, 5906, 15507, 118098,
    6110, 131026, 199075, 79329, 195453, 2494, 2502, 153903, 153921, 81296, 115776, 2031, 220317,
    88464, 156306, 151931, 197470, 89708]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [38, 134824, 23505, 25402, 5530, 19404, 49180, 17450, 157462, 33757, 25447, 38871, 32525, 17300,
    136069, 55718, 319, 155354, 18775, 220, 85, 77911, 22310, 72000, 86542, 60995, 19496, 153720,
    29822, 33689, 19582, 46136, 23741, 19601, 110614, 6583, 6515, 30773, 101534, 68641, 150103,
    131026, 15507, 159366, 385, 53203, 565, 19784, 126849, 6210, 6174, 60432, 29753, 139281,
    54684, 80516, 34179, 140069, 23794, 118836, 150088, 81188, 39013, 56114, 208715, 81829, 72281,
    34482, 59667, 49366, 19639, 130924, 21679, 34354, 72294, 25207, 70775, 5865, 1296, 6016, 6617,
    7625, 211913, 2031, 79389, 175589, 73763, 22030, 32806, 39133, 5925, 46306, 60676, 154533,
    148440, 67830, 56250, 97761, 98124, 105368, 118869, 29991, 15651, 23951, 115648, 17864,
    105488, 90094, 35891, 111813, 105862, 129866, 9215, 96272, 2690, 102279, 119936, 32714,
    110681, 8668, 13940, 33294, 29869, 96850, 134341, 5906, 67669, 130817, 95275, 53053, 1327,
    7021, 57011, 122642, 145976, 103839, 56224, 168917, 61989, 155557, 95681, 177264, 135824,
    145649, 55552, 195453, 110653, 7051, 40271, 129946, 18117, 191287, 15126, 128423, 7090, 21773,
    122224, 169051, 72849, 47849, 150594, 20696, 63465, 2514, 143773, 143719, 186716, 8022,
    131779, 51823, 3158, 2194, 144515, 155630, 151104, 209075, 88090, 128102, 3512, 197289,
    191450, 143872, 163585, 187117, 127598, 10838, 136472, 213011, 194651, 175052, 151931, 107308,
    176337, 37392, 75110, 175874, 44389, 168710, 185576, 173705, 178354, 220383, 194101, 96508,
    177951, 133747, 180854, 108073, 143256, 120608, 196999, 206031, 89708, 31431, 117719, 147623,
    45471, 16817, 174722, 170929, 147707]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [5538, 22416, 46019, 111231, 17507, 153162, 21572, 141067, 134230, 33715, 79091, 31524, 81624,
    20061, 17742, 53285, 34281, 5516, 80207, 55445, 185984, 46212, 14048, 54033, 39142, 62816,
    131356, 200141, 109202, 96622, 180208, 78117, 113844, 956, 13971, 134293, 35012, 5977, 39037,
    55819, 67227, 54706, 22923, 207599, 153903, 153921, 130567, 63390, 118779, 87805, 115776,
    161164, 18237, 91813, 189919, 88464, 151582, 208403, 128981, 197470, 176460, 170340, 152709,
    216160, 23390]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [13592, 38710, 18700, 13730, 150011, 190, 139270, 46212, 188864, 79091, 243, 49656, 39788,
    17507, 346, 80207, 5516, 97303, 20061, 47698, 76566, 34019, 180208, 1238, 55441, 54033, 62919,
    23925, 31624, 87234, 79329, 145626, 62543, 18856, 14122, 956, 13971, 155403, 39037, 54608,
    18902, 131045, 20560, 139325, 121870, 73332, 53394, 2141, 2146, 47932, 90982, 62281, 74135,
    163872, 187856, 156611, 11739, 4901, 174322, 204764]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [13592, 30712, 5538, 38710, 55390, 22416, 18700, 25167, 13730, 21572, 31524, 34281, 188864,
    17507, 1070, 39142, 135065, 346, 141067, 55445, 62543, 243, 78117, 35012, 147776, 62816,
    54608, 131045, 199075, 97958, 20532, 131356, 79329, 153903, 153921, 109202, 159019, 2141,
    189919, 88464, 62281, 156581, 197470, 32414]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [38710, 18700, 13728, 62780, 139266, 153162, 80637, 79091, 53285, 39788, 80207, 20061, 47698,
    50933, 96055, 5516, 14048, 18856, 1238, 77179, 31971, 180208, 155403, 62919, 18904, 131045,
    207599, 150359, 51645, 145626, 109202, 956, 13971, 76879, 894, 72505, 54706, 96309, 95508,
    90130, 79329, 20560, 52650, 148028, 109013, 87805, 1960, 51419, 95329, 2146, 98758, 41330,
    91813, 163333, 151582, 74135, 28469, 156420, 156611, 75923, 52299, 50230]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [17095, 49189, 13552, 136494, 13592, 25402, 118832, 17261, 33681, 110610, 76463, 115, 17417,
    33715, 29713, 46213, 46168, 190, 153178, 5760, 55791, 17450, 141677, 68520, 134242, 5734,
    55771, 68669, 159349, 46178, 21548, 130759, 90639, 31664, 50305, 50891, 55718, 19496, 21572,
    61036, 59543, 51019, 62633, 129883, 14313, 165643, 97449, 14529, 76880, 155374, 86582, 90018,
    120828, 25679, 166360, 1122, 23927, 46329, 1296, 127930, 144196, 484, 25882, 148964, 101494,
    973, 15530, 52813, 97411, 49722, 32632, 68695, 30805, 150221, 150234, 126883, 80516, 77902,
    79984, 47168, 1211, 72238, 96720, 72281, 145746, 101445, 141703, 33294, 62428, 46663, 81829,
    29869, 1062, 111554, 111525, 55952, 154487, 20096, 47252, 47275, 70838, 128441, 40464, 46834,
    62124, 20151, 124608, 19097, 87283, 175444, 47196, 92775, 95493, 92610, 7014, 148355, 1390,
    206254, 114049, 63149, 178185, 131173, 46812, 177250, 145977, 24533, 210970, 102087, 150359,
    98034, 56472, 136133, 63243, 19984, 94830, 149525, 47235, 119721, 115601, 92798, 96790, 66106,
    21732, 57016, 126920, 56389, 166527, 34836, 90506, 40983, 26365, 102158, 17845, 22768, 105639,
    66274, 73149, 15098, 122684, 178199, 137320, 98778, 120009, 51495, 50407, 47788, 164741,
    167998, 7056, 49810, 32929, 145626, 112176, 141845, 131684, 119854, 2514, 20022, 103997,
    121349, 109306, 162617, 23087, 41858, 79397, 184888, 122965, 8626, 80046, 161880, 98758,
    77438, 68065, 127948, 8110, 40783, 135090, 150848, 49910, 82453, 14867, 155676, 68584, 98396,
    69354, 183819, 174904, 14925, 2231, 183492, 57268, 73611, 7797, 29991, 32769, 63046, 7854,
    30016, 35333, 125312, 69124, 162994, 128128, 148698, 131410, 67470, 49858, 73287, 22991,
    159509, 8498, 9169, 128469, 144812, 144743, 56882, 17877, 173559, 55569, 54784, 41881, 92725,
    111264, 131495, 157549, 41365, 3223, 22523, 27271, 157565, 24750, 26963, 15488, 153380,
    121821, 98191, 15745, 91349, 109013, 176119, 77363, 118887, 3116, 2626, 64007, 53495, 64124,
    124793, 26914, 166665, 73898, 101965, 2953, 8926, 36593, 73091, 198832, 57447, 94886, 196837,
    198774, 106085, 82674, 137648, 9756, 164924, 196758, 171236, 204856, 215646, 190937, 204238,
    220392, 137755, 161262, 82829, 3419, 183539, 69701, 159842, 207733, 66695, 209085, 127291,
    217500, 135607, 64700, 142251, 137893, 209127, 30476, 18388, 187625, 208350, 93401, 138023,
    88220, 3719, 202323, 209186, 202806, 67113, 168821, 106508, 209217, 27957, 209233, 156183,
    110231, 43246, 163496, 106740, 135437, 156224, 209262, 88462, 138280, 203181, 142448, 202844,
    209265, 3976, 95615, 203821, 116745, 160097, 85299, 55312, 144783, 132673, 199005, 83442,
    138432, 195277, 187807, 219196, 116947, 198617, 146789, 50116, 151822, 202601, 16411, 133011,
    4714, 218085, 44144, 156533, 118920, 62739, 37290, 115133, 201626, 160566, 211386, 37539,
    156670, 62310, 191075, 75227, 122120, 177088, 147047, 138667, 28838, 209708, 190879, 32369,
    190283, 143063, 16482, 177837, 195325, 189223, 164134, 119134, 133414, 149073, 103601, 104322,
    209367, 188634, 129198, 118610, 23263, 92161, 38060, 100752, 201999, 147583, 154162, 218485,
    29350, 196383, 78731, 139843, 52785, 79889, 108445, 197628, 13069, 84732, 133997, 196418,
    209464, 16905, 45712, 104601, 201165, 197674, 152985, 175493, 84858, 32439, 196442, 154914,
    203682, 193016, 101114, 119031, 113704, 13483]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-2, -1, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [38, 134824, 18708, 38710, 18700, 30704, 5522, 25167, 23505, 46009, 158142, 57, 17154, 38828,
    19582, 141526, 372, 21933, 153734, 6174, 188864, 530, 6400, 135065, 571, 33521, 19731, 6210,
    385, 55840, 34019, 71558, 54813, 53220, 76879, 131026, 131045, 1189, 894, 59603, 77924, 25896,
    17391, 196804, 54054, 33757, 62543, 26092, 155403, 5925, 39015, 130231, 78924, 40370, 40025,
    118158, 181356, 66246, 2856, 71831, 87298, 39877, 115280, 80740, 167941, 103839, 175747,
    98082, 145649, 92719, 22861, 49656, 14122, 18819, 1073, 1327, 31988, 124708, 105830, 103533,
    92559, 8246, 199075, 14670, 87401, 149883, 79329, 32868, 144105, 27362, 20560, 53339, 59756,
    178470, 179373, 35879, 7868, 67062, 8397, 77380, 57103, 79381, 154273, 119936, 154392, 20398,
    63658, 66506, 32187, 193444, 209518, 189769, 174131, 64371, 53681, 116065, 215461, 82794,
    9794, 42461, 114317, 209734, 137775, 220313, 137838, 156061, 213468, 189915, 137961, 156088,
    220334, 142424, 197881, 187731, 163637, 43730, 211286, 160535, 190846, 147007, 44493, 125365,
    37780, 206027, 207365, 214963, 31018, 200266, 139054, 45548, 220206, 216840, 188264, 139109,
    220401]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [19360, 31490, 46125, 143, 5688, 62756, 97303, 30773, 23520, 54194, 113730, 166016, 200363,
    30761, 135041, 31850, 155426, 39516, 939, 105200, 67003, 72505, 22739, 39837, 34225, 87119,
    143676, 21726, 33268, 87167, 14144, 55441, 96850, 25203, 41846, 173581, 197921, 94806, 96553,
    62921, 153262, 54075, 51205, 96631, 150337, 68803, 161869, 165382, 162261, 15281, 30047,
    95575, 141277, 121386, 95363, 150950, 42408, 116136, 190654, 144612, 4494, 11685, 120470,
    176460, 31431, 204764]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [24153, 134143, 18673, 38777, 5627, 103668, 103302, 113730, 166016, 149437, 101263, 5545, 22427,
    19360, 31490, 34225, 144735, 87119, 17764, 33802, 21944, 1182, 39753, 18940, 24382, 81821,
    18863, 96553, 67003, 153262, 72505, 137041, 92070, 125936, 149890, 82220, 90599, 51770, 17917,
    216713, 83911]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [52471, 19360, 22427, 46125, 17299, 5627, 18876, 97303, 55417, 144166, 25220, 79092, 1182,
    39753, 31718, 22094, 54194, 18863, 25697, 149437, 161554, 39677, 62779, 113850, 67003, 166016,
    30761, 39837, 135041, 87119, 91646, 24171, 32813, 87167, 13951, 101543, 96553, 49437, 34225,
    7825, 161869, 92851, 41846, 131759, 26776, 81708, 13836, 81634, 939, 14144, 55441, 62921,
    125936, 96631, 98687, 162261, 57156, 127412, 144505, 121386, 32202, 95363, 95887, 88002,
    209093, 93634, 83911, 100845, 204764]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21525, 31490, 5545, 143, 157457, 38777, 18878, 30773, 46155, 71997, 59667, 130742, 1182, 39753,
    25841, 81772, 23520, 81821, 124979, 101263, 39788, 34179, 13836, 150088, 72505, 113730,
    200363, 22739, 34225, 31850, 97900, 105, 32813, 33268, 13951, 134341, 153262, 755, 87119,
    7827, 165661, 165382, 93079, 197921, 131805, 105546, 62779, 61296, 105200, 96850, 25203,
    54075, 51205, 149890, 20621, 52678, 51419, 150785, 15281, 95575, 87674, 42408, 163233, 204453,
    42807, 216713, 80985, 31431, 65635]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [24153, 5515, 19385, 18708, 38710, 134143, 18673, 81772, 22094, 30704, 5522, 103668, 103302,
    21525, 52471, 5545, 22427, 17142, 25140, 13772, 25182, 21566, 25497, 46009, 158142, 29773,
    49466, 33802, 21944, 978, 34320, 1182, 39753, 6210, 55840, 199045, 30843, 187268, 55910, 330,
    71960, 33521, 19731, 18940, 24382, 62907, 23561, 203501, 86623, 81208, 31375, 32813, 13951,
    52916, 101430, 67803, 78140, 14670, 195603, 167925, 26335, 144105, 119748, 94766, 194029,
    196804, 54054, 19055, 50973, 9474, 53141, 41230, 104816, 82437, 8187, 34517, 150050, 108971,
    86154, 39573, 664, 188893, 14783, 20600, 101802, 79420, 155532, 110842, 32107, 207832, 56830,
    26753, 125420, 2163, 2827, 51949, 79547, 15922, 101656, 36234, 96577, 155740, 137430, 220427,
    115370, 11085, 58218, 211337, 114472, 75407, 38040, 173804, 84894]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [38, 134824, 19360, 31490, 38828, 19582, 25443, 78100, 149437, 101263, 25896, 17391, 53094,
    97588, 130742, 79092, 67003, 72505, 135065, 571, 163690, 75428]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [54023, 55401, 13759, 269, 149437, 101263, 25443, 78100, 71907, 29832, 31339, 6748, 53094,
    97588, 25312, 81266, 71994, 144173, 96553, 153262, 135065, 80186, 571, 72056, 19866, 149265,
    31748, 150262, 200816, 26518, 184872, 205550, 86642, 163690, 146898, 135941, 75428, 143184,
    13149, 84874]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [19360, 54023, 25167, 38828, 19582, 78100, 97588, 149437, 269, 61112, 135065, 104636, 23789,
    55508, 175747, 81266, 79092, 6748, 113850, 17391, 96553, 67003, 171101, 150262, 56294, 57136,
    127412, 200816, 64236, 205550, 112936, 135941, 75428, 175939, 13149, 13160]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [31490, 55401, 23505, 38828, 19582, 25443, 53094, 101263, 13759, 150031, 571, 18842, 72271,
    111495, 80740, 25312, 130742, 31339, 150088, 25896, 153262, 72505, 56150, 31748, 23672, 52678,
    32967, 200816, 205550, 191979, 86642, 163690, 112936, 175939, 84874, 105139]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [24155, 38, 18673, 25167, 19360, 38710, 22427, 22094, 30704, 17142, 103668, 52471, 5627, 46009,
    24171, 105, 25182, 76539, 19582, 61112, 25497, 78100, 354, 130953, 31507, 6174, 139300,
    149437, 135065, 38828, 21944, 13730, 17299, 1182, 196804, 30843, 153194, 79092, 62905, 67003,
    55840, 49437, 385, 52916, 18863, 19731, 166016, 34225, 71960, 113850, 96553, 62921, 130231,
    144735, 104636, 78140, 21612, 62779, 13709, 81634, 26092, 76875, 24382, 23789, 137087, 150262,
    76803, 32813, 97588, 939, 145337, 1189, 894, 25745, 6353, 150301, 195603, 167941, 81208,
    53339, 56294, 66246, 36152, 17902, 32228, 69097, 13951, 38922, 34607, 34394, 624, 150123,
    14670, 149883, 125936, 85887, 129537, 31375, 175747, 70872, 35879, 121550, 79412, 147920,
    22861, 41846, 51770, 41230, 41259, 127412, 104816, 41421, 40918, 43303, 93558, 155128, 148626,
    93634, 212967, 127524, 210709, 28471, 156419, 11058, 86081, 112936, 83911, 164005, 75344,
    102972, 77700, 75428, 48917, 182577, 194948, 133918, 160939, 108332, 100845, 45464, 38588,
    216194]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [18708, 5522, 18702, 17154, 46228, 154930, 372, 6210, 135041, 134193, 144166, 25896, 161554,
    62543, 59603, 986, 31718, 25220, 14357, 103839, 96631, 7825, 23679, 33736, 153734, 33268,
    18876, 39015, 507, 30794, 79329, 174404, 144105, 49835, 140401, 81708, 154064, 195301, 175179,
    122489, 52754, 31018, 65834, 84894]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [134143, 54023, 5545, 103302, 19385, 5522, 18708, 6210, 5515, 134193, 144166, 978, 39753, 18940,
    158142, 76489, 18876, 23561, 94766, 20600, 8187, 52169, 220435, 176409, 165280, 38040]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [54023, 5515, 130729, 103302, 18708, 17154, 18702, 154930, 49179, 76489, 134193, 144166, 161554,
    14387, 62543, 17536, 30794, 7825, 29822, 47156, 33268, 18876, 986, 39013, 14357, 25952,
    147986, 96351, 140401, 114193, 8187, 52169, 175179, 84894]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [134824, 134143, 18708, 31490, 5522, 18702, 5545, 103302, 6210, 13772, 372, 144166, 158142,
    25896, 53094, 39753, 18940, 5515, 26335, 144105, 52169, 176409]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [24153, 134824, 134143, 23505, 31490, 18708, 5545, 81772, 5522, 25140, 103302, 21525, 38777,
    158142, 24171, 105, 13772, 55728, 38828, 150031, 21566, 25443, 130524, 130967, 153576, 52906,
    188864, 101263, 571, 33802, 19582, 157457, 136944, 39753, 54054, 199045, 130742, 38856, 23561,
    72505, 6210, 755, 34019, 101430, 81821, 33521, 113730, 87119, 330, 150088, 153262, 54075,
    78924, 17764, 111495, 67803, 68510, 13836, 61167, 61296, 54809, 155403, 18940, 18842, 65992,
    31748, 1848, 13951, 53094, 105200, 14251, 1189, 894, 104643, 6515, 130986, 86623, 119748,
    98082, 59756, 23672, 36508, 2856, 2867, 98323, 41527, 32813, 13972, 13960, 34673, 624, 150123,
    203501, 80740, 144105, 35165, 20560, 149890, 22474, 63034, 7868, 24472, 92719, 32099, 113911,
    52678, 41230, 120966, 197921, 17917, 104816, 80828, 105953, 216713, 211083, 209784, 163690,
    160231, 118338, 209547, 169715, 50134, 80985, 220448, 142911, 28764, 154838, 44548, 144341,
    220375, 194853, 120536, 185625, 147290, 175939, 133952, 164525, 133970, 65635, 162575, 215211,
    129792]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [38710, 30704, 18700, 57, 76422, 55756, 141526, 55840, 31850, 31071, 71997, 17391, 39788, 33757,
    77924, 34328, 25841, 59667, 141513, 51205, 145649, 7827, 56289, 13855, 21933, 87167, 18878,
    5925, 6425, 6792, 178451, 199075, 14670, 27033, 67939, 93079, 184092, 154034, 128807, 160322,
    108448, 188264, 213160, 173804]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [18673, 55401, 22427, 103668, 5515, 30704, 38710, 55840, 19385, 31071, 71997, 34320, 1182,
    24382, 46009, 55646, 18878, 62907, 167925, 101802, 82437, 52087, 161618, 58218, 194059,
    200228]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [38, 18673, 38710, 19360, 30704, 18700, 22427, 103668, 55840, 25182, 141526, 71997, 46009,
    17391, 1182, 97588, 24382, 19385, 14670, 194029, 52087, 194059]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [55401, 19385, 23719, 103668, 38710, 57, 18700, 55756, 55385, 55646, 31071, 71997, 39788,
    144401, 33757, 31042, 6792, 7827, 220, 1238, 87167, 18878, 34328, 5927, 141511, 67618, 1513,
    128388, 67939, 15254, 82437, 184092, 194059, 173804]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [38, 30712, 18708, 55390, 18702, 46009, 25167, 22290, 17419, 62543, 118832, 38828, 33823, 19582,
    29822, 136944, 76539, 154930, 50305, 21572, 33757, 46213, 76445, 50883, 68520, 23759, 243,
    130844, 62406, 54813, 26092, 1189, 96553, 67003, 25220, 80535, 96846, 135073, 56006, 19671,
    87167, 939, 14144, 145337, 31718, 894, 23925, 1310, 15530, 166016, 34469, 95256, 32632, 76566,
    31624, 162248, 507, 39837, 126883, 150123, 24324, 126849, 31649, 162883, 31961, 14357, 131045,
    150262, 14375, 54538, 149437, 86140, 21646, 49437, 96077, 150301, 140059, 120874, 113850,
    135065, 135041, 65987, 1070, 385, 33268, 167707, 185983, 60590, 125801, 92610, 91646, 97200,
    46812, 42097, 167984, 144382, 121626, 145649, 78302, 35813, 150498, 26387, 7744, 67033, 53339,
    15098, 35219, 7825, 18159, 32929, 23679, 49513, 101672, 115601, 103533, 2357, 128441, 7278,
    15581, 167941, 118857, 102105, 97719, 30170, 20171, 19097, 103803, 77053, 129946, 121542,
    161144, 112176, 67062, 53391, 8397, 60728, 178130, 36001, 146077, 119872, 56850, 73332, 2141,
    157549, 71011, 105948, 2953, 24829, 35679, 77162, 50478, 40417, 126939, 199075, 50407, 86767,
    85887, 20142, 124211, 40604, 164741, 26619, 7056, 15085, 81266, 26672, 148667, 125032, 113833,
    59766, 41666, 143733, 200933, 63396, 60709, 129812, 162067, 57087, 92851, 159509, 35986,
    137487, 20024, 14814, 2045, 8583, 103997, 162261, 41846, 63973, 173581, 53346, 26792, 119702,
    47500, 159553, 41319, 20398, 131495, 2860, 150847, 36254, 154628, 8246, 40132, 149883, 79198,
    79329, 81208, 40983, 119064, 125975, 9549, 23839, 140401, 123004, 142013, 81551, 131759,
    57156, 178481, 101829, 85776, 8626, 2801, 159616, 81708, 77438, 96377, 170993, 42034, 32228,
    174925, 31988, 32011, 80300, 34851, 20266, 109078, 73689, 63543, 144505, 94886, 209518, 48132,
    123031, 189769, 211935, 64371, 137665, 155952, 197187, 169172, 171236, 116065, 151005, 220470,
    180367, 127239, 82794, 145494, 42461, 95393, 3352, 69656, 3419, 183539, 128525, 146248, 93304,
    137821, 198877, 168587, 126273, 9910, 99198, 193312, 192441, 156063, 217500, 187625, 136236,
    88170, 3619, 186465, 106366, 163400, 211975, 30497, 42845, 220334, 27879, 71259, 57822,
    104583, 112468, 110557, 33341, 16191, 127113, 106687, 166913, 106740, 91469, 149461, 197881,
    124819, 138280, 151513, 43501, 156340, 212639, 127555, 180564, 211736, 172479, 144612, 88838,
    128876, 182259, 99964, 162222, 4769, 215832, 74763, 110404, 58330, 123645, 220493, 181524,
    189629, 215768, 44196, 196981, 197486, 206618, 58540, 146993, 156670, 21902, 44493, 179830,
    160609, 175179, 220502, 220525, 37769, 37780, 176460, 37800, 165269, 165585, 180059, 194855,
    84116, 179867, 105066, 75428, 139684, 160736, 28948, 170090, 176512, 130124, 220528, 196257,
    37949, 30561, 143152, 161455, 44985, 5373, 138857, 158001, 113283, 12383, 187976, 55375,
    129285, 59030, 156884, 121460, 50196, 160817, 199013, 84414, 38307, 218011, 108104, 209383,
    160878, 154526, 220361, 210385, 199912, 170443, 138985, 124936, 188018, 216353, 204066,
    133918, 160974, 183702, 183215, 191659, 220559, 198491, 65669, 181201, 216840, 220415, 220568,
    53005, 173409, 184718, 59434, 170567, 153097, 139246, 184428, 167682, 216971, 182969, 18666,
    13512]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-2, 1, -1) (0, 1, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [19390, 17109, 17154, 19406, 50287, 158142, 13592, 191, 25177, 196, 126832, 85, 5627, 110614,
    144081, 29699, 18775, 13874, 153720, 141151, 134165, 220, 46276, 31566, 153576, 67569, 71932,
    18725, 76489, 97303, 49242, 54194, 136069, 6591, 55797, 1228, 81818, 35034, 49341, 67601,
    97640, 54069, 95275, 154530, 191268, 127891, 139270, 39677, 141065, 31920, 155027, 72312,
    39553, 55840, 34019, 25797, 161554, 168982, 19788, 130737, 80287, 47156, 188864, 140717,
    141526, 31908, 49656, 35012, 39142, 46736, 55998, 165801, 53022, 77902, 56538, 39133, 24232,
    24188, 755, 55522, 154673, 193397, 56451, 47324, 56294, 15306, 184644, 95222, 55441, 25601,
    31077, 134341, 147776, 79131, 14561, 167866, 40051, 63151, 29966, 135765, 103839, 35805,
    104807, 1556, 92402, 187440, 121660, 171968, 7100, 193192, 56798, 27384, 82538, 113910, 1995,
    126062, 96272, 82318, 2194, 120984, 2219, 64330, 104034, 78474, 17391, 62428, 34673, 30788,
    59703, 90649, 18962, 76803, 26583, 127744, 98035, 41023, 105368, 68839, 72801, 20226, 82159,
    144486, 112166, 129597, 147964, 8456, 7993, 118887, 115959, 68048, 30047, 82404, 109118,
    169058, 32187, 47548, 69049, 51897, 47639, 193434, 77464, 79576, 110785, 137442, 30452,
    175761, 106236, 64640, 55120, 42732, 151191, 53790, 71675, 179564, 181070, 154034, 210717,
    190066, 158671, 119392, 83814, 58511, 194775, 160671, 94382, 122489, 94393, 204036, 217182,
    94445, 129221, 90878, 94585, 59139, 180870, 139786, 12680, 119453, 217619, 113560, 108266,
    147555, 192919, 16798, 186361, 70420, 45544, 190500, 195097, 220585, 204764, 32414, 173789,
    194095, 16990, 89948, 38633, 118034, 208487, 219753, 215449, 125294, 170969, 126824]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [17074, 153137, 38871, 134181, 18767, 65943, 157462, 175543, 319, 25587, 13940, 137025, 19881,
    70706, 55502, 92159, 2485, 86119, 5762, 25896, 60676, 70825, 6016, 18001, 18027, 162171,
    17488, 62184, 8196, 71087, 35704, 13831, 39682, 32806, 39119, 51184, 5947, 86589, 30832,
    134307, 1601, 114054, 128332, 76934, 41024, 66132, 145437, 47050, 15267, 91389, 82493, 112096,
    2922, 15966, 95856, 10059, 10074, 62281, 109610, 74446, 142996, 104444, 187992, 25008, 84586,
    25026, 215266]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [13552, 22427, 17074, 49179, 17142, 136494, 19360, 25422, 5594, 372, 17450, 31664, 25635, 21544,
    13912, 25586, 129883, 6353, 22094, 14231, 25897, 1073, 101494, 161762, 104636, 2514, 5762,
    18819, 6400, 55862, 67016, 108854, 76903, 42206, 33223, 155374, 6174, 54378, 62885, 194043,
    96773, 40649, 30016, 47399, 35521, 69577, 184923, 115079, 207276, 171659, 29606, 59413]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13552, 22427, 17074, 49179, 136494, 19360, 38871, 236, 153137, 25422, 5594, 25635, 6174,
    101494, 22094, 30832, 6353, 108854, 104636, 22333, 86115, 25586, 60676, 33223, 17488, 76903,
    166591, 42206, 21544, 13831, 5762, 17450, 39682, 14231, 25897, 32806, 39119, 153584, 5947,
    54378, 47399, 183819, 8204, 187992, 171659, 29606]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [136494, 153137, 57, 19360, 5925, 5594, 134240, 18767, 319, 31664, 372, 157462, 155382, 17450,
    6353, 13912, 25587, 14122, 5886, 137025, 67016, 19881, 14231, 70825, 162584, 5762, 25896,
    162171, 17488, 23951, 154964, 35704, 77924, 32806, 18819, 5947, 60676, 30832, 134307, 137080,
    114054, 67046, 24585, 145437, 150816, 91389, 112096, 2922, 183819, 62281, 151829, 142720,
    142996, 196237, 156736, 104444, 31431, 29606]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [49179, 17142, 17154, 22427, 19360, 136494, 38710, 52471, 13552, 17095, 13592, 97303, 25497,
    5700, 196, 19455, 25422, 24171, 71896, 5627, 130729, 236, 19496, 22094, 141677, 13709, 76489,
    31664, 5760, 134193, 21612, 17450, 141065, 81634, 13951, 18876, 62905, 54194, 19731, 34607,
    118986, 6174, 105185, 986, 196804, 62921, 31785, 25697, 33993, 161554, 94644, 54378, 137030,
    104636, 137087, 39677, 25952, 14231, 18819, 76880, 6353, 56530, 92775, 155456, 32769, 126062,
    109306, 8110, 102305, 184872, 47156, 120828, 55840, 30788, 67601, 194043, 92487, 175444,
    21704, 20096, 92798, 59657, 101696, 76903, 96351, 121778, 40649, 56294, 122259, 131657, 41728,
    119854, 118887, 3116, 41230, 55569, 73007, 155901, 183492, 30437, 55441, 38922, 39013, 25882,
    147824, 76803, 174404, 27372, 188893, 47399, 20662, 92719, 176119, 2514, 145923, 57136, 56882,
    23085, 66246, 79397, 26776, 36152, 150630, 98756, 9328, 32202, 73054, 180326, 159713, 64504,
    88002, 195912, 220607, 137961, 183918, 21183, 88425, 179564, 43303, 148626, 148775, 99812,
    210709, 75344, 177837, 156736, 122489, 164134, 77700, 124891, 105078, 217182, 113304, 118942,
    100845, 89824, 209478, 65834, 124450, 89948, 200498, 213212]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [19390, 49225, 85, 158142, 144081, 25466, 71932, 38767, 153720, 141151, 139270, 25433, 49242,
    25897, 140717, 141526, 62756, 25586, 127891, 79984, 59703, 103839, 79576, 49341, 34053,
    188864, 50992, 755, 143632, 35080, 153790, 96631, 35805, 82042, 68839, 193192, 115833, 2194,
    110785, 215624, 184923, 207733, 191778, 160680, 220620, 143329, 190500]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [24155, 161532, 18673, 97295, 21944, 38767, 103668, 17299, 1182, 90019, 131304, 105, 25433,
    46168, 34053, 61036, 153720, 127891, 129867, 55718, 139300, 26335, 175747, 63046, 15237,
    141874, 115833, 162617, 209666, 83911, 164005, 23263, 164342, 143329]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [24155, 49225, 161532, 18673, 97295, 38767, 141151, 71932, 103668, 17299, 1182, 25433, 21944,
    67778, 140717, 6721, 153720, 159349, 200362, 25685, 127891, 755, 110766, 129867, 52506,
    130806, 101543, 34053, 35072, 153790, 103839, 26335, 82042, 63046, 147964, 141874, 115833,
    165300, 160680, 164342, 143329, 147594]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [24155, 18673, 25402, 97295, 153734, 67778, 139270, 46168, 49242, 1182, 90018, 17299, 34053,
    61036, 55718, 17391, 51019, 168463, 103839, 175747, 134240, 25896, 33294, 29869, 155374,
    25679, 139300, 154487, 78924, 143632, 35072, 96631, 40661, 68839, 77058, 69097, 158966,
    160680, 195375]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [49179, 17142, 22427, 19360, 19390, 17074, 13552, 161532, 144081, 49225, 97303, 5594, 110614,
    153194, 76641, 19496, 85, 5627, 25422, 76489, 126832, 13874, 236, 25497, 141649, 22094, 19453,
    153720, 71932, 134165, 141065, 17450, 38767, 72312, 52506, 141151, 25433, 31920, 154530,
    25697, 6174, 139270, 54194, 21544, 18876, 34673, 6400, 118986, 188864, 104636, 125763, 6353,
    140717, 25897, 81634, 986, 18819, 103771, 127891, 76702, 39677, 18725, 25586, 31785, 49341,
    34093, 86701, 161554, 87202, 56538, 141541, 150876, 136069, 134740, 14231, 130806, 38922,
    105185, 22333, 67601, 194043, 6721, 63312, 35080, 103839, 82042, 68888, 126024, 126062, 15306,
    47156, 25601, 54069, 55840, 81657, 94644, 54378, 755, 30788, 62885, 92513, 59703, 21704,
    111718, 153790, 76803, 76903, 121778, 104807, 94780, 30016, 122877, 131657, 41728, 27384,
    166591, 115833, 110673, 42206, 8110, 30437, 55441, 39133, 200362, 22804, 167866, 141712,
    20096, 29966, 90649, 147824, 127744, 126971, 26419, 114139, 41024, 40649, 23649, 68839,
    193192, 72801, 122259, 47399, 150565, 147964, 118887, 57136, 30047, 150630, 2194, 73007,
    78989, 30332, 51897, 79576, 82100, 8204, 22393, 3297, 215624, 183138, 169206, 64504, 112374,
    184923, 174477, 27692, 191778, 210560, 197322, 161954, 71244, 21183, 179564, 188664, 160020,
    217638, 132784, 210717, 158671, 210089, 160680, 77700, 220620, 217182, 129221, 180804, 219562,
    207945, 198458, 147594, 66891, 52784, 190500, 32414, 171659, 129451, 191689]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [54011, 50287, 13592, 19406, 25405, 17109, 136494, 158142, 5700, 31566, 38871, 220, 6591, 196,
    31077, 49637, 101336, 97640, 68695, 191952, 59683, 29982, 112166, 129597, 2677, 153836, 77464,
    42732]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [136494, 17109, 38710, 52471, 5700, 196, 94627, 159349, 17154, 141677, 130729, 49637, 13951,
    34607, 39439, 13709, 191952, 92487, 14546, 50992, 137087, 131305, 94766, 129867, 3116, 109306,
    155901, 33239, 30746, 19803, 110766, 197018, 175444, 174404, 67922, 2514, 98756, 188206,
    48173, 137961, 99812, 194775, 164342]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [54011, 50287, 13592, 19406, 25405, 17109, 136494, 158142, 5700, 134833, 31566, 220, 141677,
    30746, 197018, 94627, 159349, 31077, 137087, 130729, 49637, 34607, 191952, 50992, 59683,
    176725, 29982, 112166, 2514, 77464, 128204, 13001]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [19406, 136494, 50287, 38710, 17109, 13592, 5700, 17154, 158142, 196, 141677, 31566, 38777,
    97640, 31077, 130729, 191952, 137087, 92800, 3116, 49242, 5762, 55797, 1073, 50992, 96773,
    174404, 112166, 119854, 2514, 98756, 77464, 99812, 13001]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [136494, 38710, 17154, 19360, 25402, 158142, 13592, 190, 97303, 5594, 141677, 134240, 81619,
    196, 5688, 19488, 77924, 31664, 62756, 141067, 17450, 21933, 5760, 141526, 372, 18876, 53220,
    49242, 54194, 25896, 14122, 62633, 129883, 168982, 139270, 104636, 25466, 54651, 62921,
    147776, 76880, 6174, 140717, 17391, 55441, 130137, 90018, 34019, 97411, 72322, 6353, 49656,
    18819, 62428, 39553, 119528, 161554, 188864, 56538, 47196, 46329, 35034, 130817, 14529,
    155374, 31637, 484, 92489, 108981, 127948, 14231, 1073, 101543, 200363, 120828, 25679, 55840,
    78924, 61195, 92775, 124708, 59703, 167866, 92798, 155456, 161794, 154673, 96631, 92402, 7868,
    202143, 136042, 82318, 69015, 181010, 184644, 101534, 46531, 755, 39877, 20096, 101696, 40051,
    14670, 35072, 47788, 87401, 175747, 35805, 40649, 32769, 63046, 131657, 2514, 82538, 109306,
    154273, 30047, 64124, 120984, 209054, 153364, 183819, 103901, 183492, 191979, 104034, 96576,
    68695, 39015, 39142, 143632, 56389, 103839, 135301, 17670, 68839, 66186, 129597, 161869,
    141611, 90165, 154964, 115959, 56876, 68048, 98758, 128495, 164796, 47548, 121386, 110785,
    78468, 157601, 69577, 175761, 114317, 165846, 220313, 207733, 55120, 213468, 142251, 189915,
    30476, 137961, 151295, 21183, 28020, 156224, 62281, 188128, 210717, 151829, 83657, 83682,
    44181, 110991, 75344, 156736, 177160, 217182, 217926, 170278, 31431, 186361, 45548, 139109,
    204764, 71690, 104559, 124502, 170969]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [19390, 50287, 23505, 17109, 57, 126832, 25177, 141151, 54181, 85, 46276, 18767, 96850, 127891,
    81818, 105200, 5925, 31566, 144081, 55797, 25587, 139311, 136069, 67569, 130737, 97640, 49341,
    53203, 54069, 79131, 30832, 17488, 32868, 14708, 15281, 95222, 80287, 51019, 978, 144942,
    39677, 7606, 98035, 9112, 56798, 2194, 42212, 2922, 35704, 110614, 47156, 97541, 134307,
    80516, 30788, 137080, 19881, 145863, 193192, 147964, 127736, 96272, 57136, 141277, 32187,
    162584, 79576, 64330, 42536, 137838, 3576, 151191, 179564, 58018, 28413, 190066, 142720,
    97252, 152016, 182420, 94378, 177110, 104444, 185824, 120729, 32414, 29606, 89948, 219753]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [49189, 5522, 52471, 144127, 17095, 22427, 13552, 57, 23505, 24171, 5627, 55417, 22094, 33736,
    55718, 67778, 81634, 5925, 46178, 76879, 77902, 79984, 51019, 33294, 155403, 196804, 30761,
    168463, 32868, 178201, 19731, 39677, 96773, 95665, 40079, 92719, 184872, 153734, 47156, 29869,
    21704, 94830, 47235, 112136, 80768, 56294, 30016, 176119, 56798, 119854, 22861, 79381, 144743,
    20849, 23085, 55569, 32187, 32202, 118220, 159713, 212334, 88002, 137838, 88220, 207365,
    100845, 134091, 89948, 218347]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [19390, 17142, 52471, 22427, 17095, 13552, 17109, 25177, 141151, 25422, 85, 33736, 5627, 19455,
    22094, 127891, 46276, 55797, 76489, 71896, 81818, 97640, 986, 31785, 62905, 168463, 67569,
    130737, 144081, 196804, 49341, 98035, 14708, 184872, 1228, 55911, 55862, 96773, 92800, 131305,
    76903, 141541, 47399, 126062, 2194, 30439, 47156, 97541, 54069, 165801, 54378, 30788, 194043,
    39677, 135765, 76803, 56294, 193192, 30016, 147964, 119854, 96272, 57136, 20849, 35521, 79576,
    118220, 215624, 64504, 3576, 153705, 179564, 99812, 158671, 94378, 122489, 165287, 77700,
    32414, 134091, 89948, 218347]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [49189, 5522, 161531, 17095, 23505, 143, 57, 30773, 183763, 55417, 46136, 55718, 96850, 22739,
    96720, 67569, 33294, 76879, 5925, 25587, 29869, 6210, 571, 51019, 105200, 196804, 6759,
    154623, 170710, 31850, 143676, 32868, 110610, 97640, 31077, 49341, 155426, 47235, 92559,
    97228, 137464, 144743, 23085, 174843, 15281, 59603, 153734, 97541, 25203, 155403, 6400, 94830,
    112136, 97913, 66132, 178201, 30016, 213385, 159587, 119854, 79381, 141277, 162584, 71076,
    215461, 137838, 151191, 185088, 156185, 187731, 218085, 160535, 86984, 104444, 38060, 144316]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [134824, 5530, 38710, 49180, 18700, 158142, 23505, 60432, 17417, 33757, 110610, 38828, 19582,
    23741, 220, 13730, 55728, 90639, 55756, 55718, 190, 62543, 18767, 19496, 17450, 32525, 19601,
    101534, 76657, 76879, 155403, 894, 59667, 153262, 72505, 70825, 956, 30819, 25252, 50533,
    33268, 105200, 96850, 14251, 1189, 25841, 973, 23925, 1310, 113730, 47698, 136915, 49722,
    76566, 18902, 6425, 31624, 22739, 624, 80516, 25587, 118975, 53203, 23761, 140327, 141511,
    131026, 31748, 67669, 171928, 55502, 101263, 6515, 33439, 139904, 755, 140069, 54084, 150088,
    571, 31850, 137080, 29869, 34019, 87167, 39241, 173533, 14988, 92498, 95493, 97900, 155495,
    206254, 22506, 103839, 56224, 35113, 150457, 155553, 47778, 155581, 118857, 7051, 7447, 73149,
    59756, 7809, 7827, 119172, 56289, 145626, 50474, 61401, 47235, 40434, 47275, 92559, 66172,
    105434, 97925, 35080, 26153, 62124, 144382, 98082, 41019, 105368, 115238, 29977, 52650, 24472,
    111802, 146058, 111813, 161179, 20710, 2514, 77380, 143773, 57103, 140122, 1968, 2031, 55569,
    148737, 69003, 26914, 73859, 153608, 61816, 101676, 59683, 97705, 147825, 149863, 50407,
    168917, 79329, 164741, 14728, 35165, 135301, 40271, 49810, 25312, 26663, 144460, 201370,
    72836, 169051, 72849, 35891, 47412, 165661, 213385, 63396, 162994, 131690, 90165, 119671,
    35399, 137487, 73298, 183472, 126058, 2062, 79381, 17877, 66246, 101809, 176140, 197951,
    159616, 197921, 8695, 94806, 95575, 98758, 47932, 98291, 82340, 41460, 8784, 199075, 86623,
    56389, 61439, 32868, 72410, 20560, 153884, 73180, 111779, 129597, 67939, 73243, 8583, 93079,
    162617, 174843, 2765, 2109, 3158, 131805, 87674, 41330, 87462, 150848, 99143, 162584, 114236,
    98327, 41507, 1327, 97913, 193397, 164836, 73193, 127736, 79361, 51419, 142025, 109360,
    193444, 57464, 174131, 215007, 211935, 106085, 145119, 142106, 220634, 55110, 137667, 206275,
    171236, 57520, 151007, 204856, 215461, 69613, 9794, 165241, 114317, 3352, 48203, 190721,
    181887, 183539, 137775, 137823, 126275, 87960, 209901, 9966, 127291, 42584, 102584, 174662,
    204156, 88090, 91813, 128102, 88134, 213468, 52016, 197289, 169244, 3576, 116299, 197322,
    208350, 156088, 207196, 88239, 10128, 43007, 106426, 10209, 146462, 194525, 128294, 10546,
    142426, 156224, 48392, 187731, 171296, 184092, 163551, 125518, 209928, 219727, 79619, 52099,
    203407, 112682, 74135, 213548, 201313, 188373, 165738, 163665, 163690, 163703, 33069, 174698,
    139528, 216734, 213067, 179479, 211286, 169634, 4494, 4522, 161607, 175052, 161981, 28469,
    163743, 202566, 146859, 190147, 58145, 209979, 169706, 43971, 138514, 177722, 99901, 141361,
    107175, 88925, 151954, 176639, 210056, 210072, 156611, 75110, 211386, 107451, 139590, 190832,
    62310, 220641, 185576, 110991, 120470, 220660, 37886, 170129, 100475, 113093, 175279, 208907,
    103075, 140465, 176937, 117503, 220682, 38181, 216101, 154588, 52714, 182745, 52299, 75971,
    138946, 143274, 120608, 113444, 12630, 152502, 190419, 164342, 210167, 12728, 152617, 200105,
    76052, 89669, 168239, 140667, 214973, 200264, 108351, 76150, 220694, 220714, 118684, 133952,
    164528, 171501, 170929, 195097, 198968, 176025, 182885, 152939, 175406, 23424, 139141, 16953,
    212888, 70639, 170539]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-2, -1, 1) (0, 1, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [5516, 17111, 57, 19404, 153137, 46009, 25402, 46212, 13771, 22310, 23794, 18775, 38777, 118836,
    60995, 97329, 94608, 85, 319, 31265, 77909, 29822, 80207, 29753, 31507, 183763, 86542, 145735,
    55646, 30773, 101336, 23520, 38871, 68641, 22030, 814, 18856, 18001, 22591, 34307, 46531,
    62919, 6016, 79132, 49398, 31293, 19784, 34179, 72000, 77179, 39037, 130817, 62815, 6210, 385,
    103687, 39788, 168420, 139266, 79091, 20061, 1238, 6174, 90815, 372, 95222, 14122, 15507,
    19639, 148440, 162171, 161568, 96713, 79984, 53053, 39119, 136438, 56114, 49437, 154656,
    80290, 154315, 144440, 97763, 23672, 131560, 67891, 31908, 72294, 25203, 70775, 101543, 5906,
    154533, 14561, 167866, 137165, 148353, 92668, 211913, 125850, 98015, 78345, 135815, 145649,
    124674, 14794, 191287, 98699, 40300, 148028, 148042, 147921, 8456, 63465, 56876, 96272, 73763,
    150809, 159557, 2194, 51933, 97833, 80584, 25896, 33294, 34394, 6792, 108981, 145976, 102109,
    34875, 50480, 1848, 20178, 40997, 129946, 18117, 27062, 122224, 109013, 47056, 109252, 124740,
    87805, 23839, 143719, 82538, 186718, 175589, 102279, 119936, 8642, 35579, 69015, 141277,
    41382, 68092, 73798, 49891, 73500, 195428, 57199, 48044, 15450, 42287, 126242, 173995, 151104,
    208325, 16011, 93367, 204937, 213520, 163585, 158637, 54306, 36948, 187117, 33456, 4319,
    206650, 194651, 178876, 160322, 169669, 58251, 220060, 154064, 90405, 175874, 220383, 194101,
    12417, 167492, 79837, 154858, 50230, 121960, 211898, 123992, 143256, 206031, 201969, 89708,
    31431, 121510, 191659, 220729, 124417, 70473, 210828, 174322, 71690, 103616, 167659, 206039,
    206581, 193163, 13307, 13312, 185932, 124115, 183243]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [60416, 50287, 136069, 60699, 76445, 53285, 17300, 39605, 153720, 32806, 24325, 14259, 125790,
    180208, 86140, 131351, 149981, 76645, 134240, 17391, 49366, 35034, 50933, 80535, 95275,
    165801, 31346, 47587, 47123, 68605, 63786, 62780, 19817, 13940, 39133, 34482, 147808, 166355,
    199054, 91592, 174790, 7021, 54706, 95508, 90130, 15126, 68854, 1960, 51823, 95329, 20957,
    59822, 73507, 15904, 73575, 93424, 83016, 78522, 208747, 151931, 196136, 96508, 177951,
    190386, 147464, 155264, 209020]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [136494, 5545, 60416, 55385, 25140, 13552, 31490, 18796, 38744, 141526, 68520, 130759, 39297,
    46182, 346, 24325, 14313, 130986, 81772, 97692, 17391, 18819, 148964, 46672, 111495, 112176,
    134240, 1073, 530, 39816, 72351, 49444, 169013, 95817, 18885, 120828, 188864, 167837, 150162,
    111253, 14546, 193266, 7854, 78437, 8723, 191767, 172112, 48478, 179061, 117696, 208660,
    205495]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13552, 50287, 17154, 31490, 39013, 38744, 5762, 76445, 153720, 130759, 141526, 17300, 39396,
    68520, 130986, 346, 49656, 24324, 30124, 14259, 72351, 125790, 97692, 80535, 2815, 134240,
    17391, 165801, 31346, 17864, 110854, 63786, 59603, 13940, 1073, 147808, 49366, 199054, 91592,
    65987, 7021, 128423, 68854, 21773, 53394, 51823, 20957, 59822, 82453, 78522, 4399, 104162,
    208747, 151931, 147255, 152322, 204764, 208660]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [136494, 5545, 60416, 55385, 13552, 31490, 136069, 17342, 50287, 18796, 38744, 39297, 188864,
    148964, 81772, 199054, 130986, 49444, 78854, 111495, 76641, 24325, 49366, 18885, 31346,
    169013, 78429, 95817, 46182, 62780, 68520, 134240, 97692, 19817, 17390, 13940, 39133, 5890,
    147808, 167837, 78437, 82453, 47131, 177951, 117696, 208660]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [55385, 25140, 57, 5545, 31490, 13552, 18708, 21525, 136494, 49189, 25402, 30773, 21566, 50902,
    22310, 126877, 18796, 105, 31258, 38777, 23719, 17342, 50891, 81772, 61167, 55791, 55646,
    130759, 134240, 31071, 68510, 68520, 72014, 61296, 32813, 18878, 23561, 23520, 33521, 13972,
    81656, 188864, 17635, 34328, 54054, 54075, 134859, 124979, 459, 39788, 6467, 14260, 167837,
    111495, 34179, 65992, 67618, 97692, 1073, 90018, 130986, 53045, 47196, 92626, 63046, 79405,
    161194, 159557, 161880, 26518, 1238, 155374, 6210, 6792, 34307, 111253, 61189, 87283, 91610,
    20098, 119721, 105266, 59730, 79216, 169013, 128388, 193266, 23672, 135147, 141845, 109013,
    176119, 21777, 113991, 63553, 2751, 104816, 157539, 68586, 173888, 25203, 13960, 5927, 144196,
    178451, 87403, 124210, 1848, 14783, 112176, 15761, 78437, 32141, 3116, 22861, 103997, 136178,
    150785, 32967, 111264, 68067, 2856, 8110, 2867, 105546, 98788, 186736, 215503, 64543, 121000,
    137838, 174972, 42707, 204453, 220744, 171265, 156126, 160097, 209784, 186032, 135908, 33456,
    118338, 187793, 104162, 160322, 19258, 175874, 28764, 144341, 89145, 175187, 220375, 198092,
    218238, 65635, 191697, 213160, 182857, 206039, 100944, 220766]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [5516, 53195, 18775, 46009, 60995, 25464, 86542, 5613, 319, 31265, 19784, 55659, 101336, 17391,
    90815, 372, 5690, 24325, 31293, 77902, 108981, 145649, 49891, 22591, 39415, 6174, 6482, 49437,
    51205, 98015, 114082, 30170, 47801, 35837, 18117, 14794, 96272, 73787, 57199, 213814, 172112,
    209127, 198240, 163663, 198299, 147507, 201983]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [24153, 49214, 134143, 110461, 33802, 5613, 103302, 157457, 39753, 76881, 131363, 24171, 55659,
    153178, 39415, 59543, 319, 31293, 66288, 21572, 52906, 80740, 194029, 32769, 36384, 27106,
    73787, 77438, 216713, 160231, 50116, 94293, 160817, 147507]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [24153, 134143, 13592, 110461, 21933, 1248, 19784, 101336, 153178, 39753, 76880, 157457, 39415,
    59543, 21572, 25896, 62633, 6369, 80740, 145649, 5762, 17391, 62428, 1062, 14529, 120828,
    52906, 130231, 111525, 51205, 114082, 30162, 115527, 18117, 127317, 41527, 159144, 163663,
    220781]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [24153, 53195, 49214, 134143, 110461, 5613, 31265, 86542, 103302, 157457, 39753, 55659, 33802,
    1248, 90815, 164698, 319, 55771, 46343, 30760, 31293, 49437, 174752, 66288, 55693, 993,
    134341, 39415, 30162, 47801, 145649, 194029, 35837, 32769, 36384, 143719, 73787, 163663,
    161754, 160817, 147507, 143521]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [13552, 18708, 57, 31490, 13592, 46009, 25402, 46213, 30773, 38744, 55791, 5762, 153153, 22310,
    62758, 50891, 59603, 130759, 5690, 72000, 68520, 153734, 134240, 141526, 372, 18878, 71558,
    101336, 23520, 49656, 17391, 51019, 14313, 168420, 19784, 111495, 25464, 78153, 5906, 54075,
    90018, 188864, 90815, 25896, 25203, 72143, 76880, 52813, 385, 120857, 130986, 14122, 33294,
    1073, 62815, 51050, 6174, 39788, 53053, 92775, 1122, 18001, 72310, 105243, 127930, 120828,
    25679, 61189, 59703, 41858, 97692, 18819, 134341, 14529, 155374, 6210, 30761, 130231, 92489,
    47196, 14561, 105830, 108981, 119721, 92626, 165353, 51205, 78345, 97763, 35879, 9092, 56876,
    68048, 69272, 64204, 67891, 130844, 97640, 49437, 71831, 20098, 137165, 59730, 80740, 98015,
    144105, 30162, 167998, 27372, 193266, 32769, 63046, 112176, 8456, 113991, 53495, 73763, 8668,
    161880, 63658, 141277, 55587, 82453, 30086, 68584, 64236, 97833, 79547, 30805, 5925, 148440,
    20142, 114082, 40983, 145649, 67649, 18117, 47832, 41666, 110854, 47056, 23839, 67273, 165382,
    103997, 36525, 102279, 15281, 161159, 82318, 69015, 57199, 80584, 69407, 191767, 42287, 64371,
    123057, 220313, 66695, 137838, 209127, 189915, 93367, 93401, 220334, 42925, 171265, 102707,
    200519, 33456, 211736, 118338, 187235, 104162, 112781, 55348, 151931, 156670, 178354, 220383,
    130683, 152322, 172912, 206027, 31431, 139054, 70420, 174322, 204764, 29549, 153533, 183243]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [5516, 153137, 25167, 17111, 17154, 23794, 13771, 31265, 150011, 18775, 80207, 76445, 14144,
    31293, 18856, 939, 39015, 29753, 60995, 22030, 24324, 52897, 38871, 183763, 79091, 46531,
    22591, 126849, 62919, 154533, 199054, 31346, 8246, 7606, 121386, 20061, 31908, 62633, 34320,
    128364, 34179, 145976, 14708, 49843, 148028, 96272, 20957, 61802, 63786, 118836, 1238, 5822,
    91592, 126883, 6792, 65987, 125790, 141829, 14794, 20266, 143719, 119936, 30047, 2815, 2194,
    32967, 49891, 51933, 9910, 151104, 137946, 137961, 151586, 169622, 178872, 208747, 50148,
    157877, 175874, 107615, 194101, 147255, 152358, 67166, 89708, 30665, 208660, 206039, 193163]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [17095, 30704, 21525, 17197, 49189, 5545, 136494, 17154, 25167, 38777, 105, 46155, 81772, 13855,
    21572, 1248, 61296, 39015, 21548, 54813, 77902, 79984, 62633, 62428, 26092, 54054, 200363,
    6369, 8246, 122684, 33521, 34179, 14546, 55539, 91656, 22861, 26518, 21933, 1238, 1062, 91610,
    149525, 101695, 115601, 26459, 7854, 23672, 148028, 141845, 92719, 3116, 119936, 150785,
    92725, 20398, 51834, 68065, 157549, 171115, 64357, 64543, 135607, 204453, 137961, 65635,
    220206, 13113, 206039, 124441]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [17095, 30704, 49209, 49189, 25167, 46125, 17154, 97303, 67569, 46155, 155354, 21572, 14144,
    39837, 145746, 183763, 62428, 54813, 39015, 24324, 1070, 135065, 55840, 62633, 939, 54054,
    62837, 127405, 119160, 135041, 21726, 8246, 118832, 46531, 70775, 22591, 39516, 115601,
    103533, 79278, 60746, 92725, 68065, 96377, 121386, 21933, 77924, 5822, 55441, 26092, 530,
    149525, 101695, 32011, 122684, 15126, 7854, 141845, 35986, 68925, 30047, 2801, 20398, 68598,
    209518, 151104, 137961, 172235, 67113, 163637, 74531, 208747, 151822, 148574, 44493, 209367]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [5516, 25140, 21525, 5545, 49189, 136494, 17111, 13771, 31265, 18796, 18775, 13855, 38777,
    126877, 81772, 31293, 80207, 22030, 55646, 31258, 46531, 18856, 34328, 134859, 23561, 6369,
    183763, 60995, 79091, 54054, 22591, 145976, 7606, 26518, 814, 187269, 39816, 14546, 96958,
    131362, 169013, 66059, 78437, 96272, 159557, 173888, 1238, 5822, 62919, 162171, 167837, 6792,
    34179, 111253, 135815, 1848, 14794, 7854, 23672, 141845, 143719, 2194, 32967, 51834, 8723,
    49891, 171115, 215503, 213814, 9910, 158637, 209784, 178872, 160322, 161621, 153682, 175874,
    175187, 89708, 13113, 206039, 124441]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [55385, 25140, 5545, 31490, 5516, 60416, 136494, 49214, 60995, 53195, 30773, 38744, 118836,
    38856, 86115, 50883, 18775, 38777, 18796, 55646, 23794, 94608, 17342, 21566, 25567, 81772,
    126877, 319, 86542, 77909, 72000, 68520, 5613, 130817, 55693, 31265, 55659, 77179, 79132,
    124979, 188864, 19784, 46182, 23520, 18878, 34394, 530, 81656, 6174, 111495, 209816, 90815,
    130986, 61296, 17390, 34328, 1073, 22441, 31293, 1141, 34179, 145735, 24325, 134859, 22591,
    34067, 153759, 39788, 6704, 53053, 66059, 51230, 38871, 50858, 97692, 993, 13960, 17635,
    78854, 34307, 111253, 164698, 61250, 30170, 145649, 35837, 135866, 23018, 159557, 131560,
    1238, 72294, 62919, 6210, 118987, 6467, 167837, 49437, 6792, 150162, 101987, 108981, 91610,
    79216, 211913, 3035, 163053, 47801, 1848, 169013, 7854, 40678, 135147, 148042, 78429, 113991,
    95817, 79405, 73787, 118115, 173888, 39119, 25203, 30760, 79119, 14561, 33298, 20098, 92668,
    40173, 90130, 8313, 124210, 34875, 34908, 20178, 193266, 131258, 18117, 27062, 14794, 109013,
    21777, 78437, 22994, 143719, 96272, 63553, 66451, 166110, 8652, 32967, 141277, 98788, 49891,
    82570, 47131, 139439, 163111, 215503, 106100, 213814, 170857, 116156, 116162, 120213, 192433,
    64683, 172112, 172174, 128582, 198240, 171265, 158637, 58034, 163663, 209784, 198299, 33456,
    169669, 75021, 37389, 175874, 179923, 133207, 220383, 213629, 167558, 117656, 210315, 201998,
    201983, 89708, 117696, 149216, 196615, 143521, 214400]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [23497, 153137, 25402, 19404, 13599, 17111, 13552, 46009, 50902, 29753, 136069, 29822, 68641,
    22310, 70775, 151, 49242, 46531, 30805, 119563, 40417, 103804, 124740, 23839, 72967, 51842,
    73798, 173995]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [13552, 17111, 18708, 21525, 50902, 22310, 17316, 55771, 57, 55791, 23719, 151, 32813, 13972,
    34125, 61167, 119563, 61189, 96773, 6482, 65992, 167925, 131362, 66288, 176119, 2751, 161880,
    54600, 54585, 66044, 174752, 193041, 87283, 178451, 112176, 67993, 103987, 64342, 69584,
    137838, 213521, 175187, 160817]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [19404, 13552, 153137, 18708, 17111, 25402, 50902, 46009, 57, 22310, 55791, 29753, 5627, 46531,
    70775, 23719, 119563, 65992, 96958, 176119, 101336, 134240, 22030, 18819, 6482, 14546, 178451,
    112176, 141845, 124740, 103987, 73798, 175187, 203431]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [23497, 153137, 25402, 19404, 13599, 17111, 13552, 46009, 50902, 33955, 29753, 29822, 55791,
    54600, 193041, 17316, 55771, 70775, 65992, 23719, 151, 13972, 6482, 119563, 40417, 119623,
    103804, 112176, 124740, 73798, 171739, 203431]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R05.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,7,7) (0,1,1) R05.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,5,5) (0,1,1) R05.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,7,5) (0,1,1) R05.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,5,7) (0,1,1) R05.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,3,3) (0,1,1) R05.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,3,3) (0,1,1) R05.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,1,1) (0,1,1) R05.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,3,1) (0,1,1) R05.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,1,3) (0,1,1) R05.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,1,1) (0,1,1) R05.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,7,3) (0,1,1) R05.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,5,1) (0,1,1) R05.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,7,1) (0,1,1) R05.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,5,3) (0,1,1) R05.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,3,1) (0,1,1) R05.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,3,7) (0,1,1) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,1,5) (0,1,1) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,3,5) (0,1,1) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,1,7) (0,1,1) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,1,3) (0,1,1) R05.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (2,5,5) (-2,1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-1,-1) (0,1,1) R05.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-3,-3) (0,1,1) R05.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-1,-3) (0,1,1) R05.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-3,-1) (0,1,1) R05.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,-1,-1) (0,1,1) R05.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-5,-5) (0,1,1) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-7,-7) (0,1,1) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-5,-7) (0,1,1) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-7,-5) (0,1,1) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,-3,-3) (0,1,1) R05.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-1,-5) (0,1,1) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-3,-7) (0,1,1) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-1,-7) (0,1,1) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-3,-5) (0,1,1) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,-1,-3) (0,1,1) R05.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-5,-1) (0,1,1) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-7,-3) (0,1,1) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-5,-3) (0,1,1) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-7,-1) (0,1,1) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,-3,-1) (0,1,1) R05.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (2,5,5) (-2,-1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,7,-1) (0,1,1) R05.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,5,-3) (0,1,1) R05.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,7,-3) (0,1,1) R05.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,5,-1) (0,1,1) R05.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,3,-1) (0,1,1) R05.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,3,-5) (0,1,1) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,1,-7) (0,1,1) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,3,-7) (0,1,1) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,1,-5) (0,1,1) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,1,-3) (0,1,1) R05.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,7,-5) (0,1,1) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,5,-7) (0,1,1) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,7,-7) (0,1,1) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,5,-5) (0,1,1) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,3,-3) (0,1,1) R05.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,3,-1) (0,1,1) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,1,-3) (0,1,1) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,3,-3) (0,1,1) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,1,-1) (0,1,1) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,1,-1) (0,1,1) R05.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (2,5,5) (-2,1,-1) (0,1,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-1,7) (0,1,1) R05.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-3,5) (0,1,1) R05.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-1,5) (0,1,1) R05.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-3,7) (0,1,1) R05.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,-1,3) (0,1,1) R05.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-5,3) (0,1,1) R05.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-7,1) (0,1,1) R05.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-5,1) (0,1,1) R05.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-7,3) (0,1,1) R05.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,-3,1) (0,1,1) R05.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-1,3) (0,1,1) R05.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-3,1) (0,1,1) R05.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-1,1) (0,1,1) R05.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-3,3) (0,1,1) R05.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,-1,1) (0,1,1) R05.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-5,7) (0,1,1) R05.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-7,5) (0,1,1) R05.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-5,5) (0,1,1) R05.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (2,5,5) (-8,-7,7) (0,1,1) R05.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (2,5,5) (-4,-3,3) (0,1,1) R05.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (2,5,5) (-2,-1,1) (0,1,1) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,0,0) (0,1,1) R05.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,0,0) (0,1,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo1.R05.NegX
