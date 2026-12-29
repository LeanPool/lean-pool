/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R08Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R08.NegX
/-- Packed bitset 0 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask0 : Nat := sunMask% [
  "fffffff9ffd9f8fcdffcdecff85240fffffff151d1f15060f4f446fffffff151d1fff046f77777f0ff40ff",
  "fffff2fb63f8f0f0f47444ffffff4030088a9c8f445444fa7a6fffffff11399301900008104fffffffff11",
  "910ff002667666883000ffffff11191308f84c445544ffffff05f110ffffff4454540e5050ffffff35119f",
  "25101004f050g12/06ff136676768f3410ffffff0df8110cf010667e76ffffffa03f488fbc48ce744c8874",
  "48ffffff9f35d985f6fag12/b135db92f44ae7766e803458fffffff0fc4988f648c474feffffffcddcccfd",
  "ddddccdcccg18/cddcccccdccfffffffddfdddcefccefefeeeccfcccffffffccdccdfefeeeccdcdcffffff",
  "0010000f9c0044544f085040ffffffd999b9455c44f010f0ffffff11119106f812f67666803001ffffff22",
  "3a2b08f280g12/001f888f9c88g18/91119903128844f4ccffffff11119902f08a667eeea2f2ffffffff8a",
  "988919f3f96f76feffffff4c54f45dddf54c54f55fd7f5ffffff5d55f54d54f6g14/d5fd4ff4f66e76f6cc",
  "fff4ffffff4d5cfd4df5f64c56f4ffffff44d447ffffff445ff44f5444ffffff5555dfcd5445555555ffff",
  "ff5555d5fff647677666d5755fffffff445d454cf44f445f44g114/1111b2ceddceffffff8fd9faffffff5",
  "111f3ffffff8899faffffff1113d3g12/8039a2ffffff445dc7edffce4455c6ffffff4073f040dff0f4544",
  "4485062ffffff53d1914150084f5040fffffff1f1d142f002ffffffc17000ffffff41580158f4014d5444f",
  "fffff22f22f27fe2feefeef2af66fffffff33f3bf33f33f6ff26fffffff33f3bfa2f22fffffffa2f62g13/",
  "2af22f67f66fffffff559513159d115f55f5fdf171ffffff1f55f5151111g12/15359117f113777f77f571",
  "11ffffff151f111df51155f55fffffff119371139f515dd75519f351ffffff9f9bd95ff35913b351ffffff",
  "37b3f313ff5377f77f9fb355fffffff19b5319f35155d75dfffffff01400009c40447444a8f440g12/01f4",
  "0f001460ffffff111f9302f442667666913511ffffff001f110af413465544ffffff5814f0189cf0fc54ff",
  "98d8f8g12/1911f13850f0ffffff1911f13afff2fffffff930f1ffffff1858f318f0f05d57f5ffffff0010",
  "02009c20c4f444g14/119189dc8820184affffff11119103f42f66766f903004ffffff84980308f0004654",
  "f4ffffff2a10f2f3ddf14654f41a50f0ffffff1311f10310f04210f0ffffff5f55f513f1f3f676f68234f0",
  "ffffff0f38f10af0ff4654f4ffffffcff8f80f9cf1ffd5f50fd0f0ffffff1f91f10ffaf88f90f0ffffff1f",
  "91ff0ff1f26ff6f6cfb0f0ffffff0f98f1fff0f0cff4f4g12/939d91f755f5bb73fbfffffff755d593f191",
  "9311d1ffffff93119993f19bff77ff9731f1ffffffb31991bbf3b3g126/44dcf444d4f45c54f4ffffff777",
  "ff7f55cf444fcffffffff5555ff56f4f66677f6c4f4ffffffff645cf54cfcff75f5f7ffffff3f33f32fbe2",
  "66676662a7262ffffff3333b323372222326fffffff3333b3ffffff667666a23222fffffff23af3ffffff6",
  "6fe6e"]

/-- Packed bitset 1 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask1 : Nat := sunMask% [
  "fffffff9ffd9f8fcdffcdecff85240fffffff151d1f15060f4f446fffffff151d1fff046f77777f07f40ff",
  "fffff27b63f8f0f0f47444ffffff0030008a9c8f445444fa726fffffff11319301100000104fffffffff11",
  "910ff002667666803000ffffff11191308f044445544ffffff05f110ffffff4454540e5050ffffff35119f",
  "25101004f050g12/06ff136676768f3410ffffff05f8110cf010667676ffffffa03f488fbc48c6744c8874",
  "48ffffff9f35d981f6fag12/b135db92f44ae7766e803458fffffff0fc4988f648c474feffffffcddcccfd",
  "ddddccdcccg18/cddcccccdccfffffffddfdddcefccefefeeeccfcccffffffccdccdfefeeeccdcdcffffff",
  "0010000f9c0044544f085040ffffff9999b9455444f010f0ffffff11119102f012f67666803001ffffff22",
  "3a2308f200g12/001f888f9c88g18/11119903128844f4ccffffff11119902f08a6676eea2f2ffffffff8a",
  "988919f3f96f76feffffff4c54f45dddf54c54f55f57f5ffffff5d55f54d54f6g14/55f54ff4f66e76f6cc",
  "fff4ffffff4d5cf54df5f64c56f4ffffff445447ffffff445ff44f5444ffffff5555df455445555555ffff",
  "ff5555d5fff647677666d5755fffffff445d454cf44f445f44g114/1111b2ceddceffffff8fd9faffffff1",
  "111f3ffffff8899faffffff1113d3g12/8031a2ffffff445dc7edffce4455c6ffffff4073f040dff0f4544",
  "4485062ffffff5351914150004f5040fffffff1f1d142f002ffffffc17000ffffff41580158f401455444f",
  "fffff22f22f23fe2feefeef2af26fffffff33f3bf33f33f2ff26fffffff33f3bf22f22fffffffa2f62g13/",
  "2af22f67f66fffffff151113159d115f55f5fdf171ffffff1f11f5151111g12/15359117f113777777f531",
  "11ffffff151f111df51155f55fffffff119371139f5155d75519f351ffffff9f9bd91ff35113b351ffffff",
  "33b3f313ff5377f77f9fb355fffffff19b5319f35155d755fffffff01400009c4044744428f440g12/01f4",
  "0f001460ffffff111f9302f442667666913511ffffff001f110af413465544ffffff1810f0189cf0fc54ff",
  "98d8f8g12/1911f13810f0ffffff1911f13afff2fffffff930f1ffffff1818f318f0f05d57f5ffffff0010",
  "02009c20447444g14/1191899888201042ffffff11119103f42f66766f903004ffffff00180308f0004654",
  "f4ffffff2210f2f39df14654f41a50f0ffffff1311f10310f00210f0ffffff5f55f513f1f3f676f68234f0",
  "ffffff0f38f10af0ff4654f4ffffff8ff8f80f9cf1ffd5f50fd0f0ffffff1f91f10ff2f00f90f0ffffff1f",
  "91ff0ff1f26ff6f68fb0f0ffffff0f98f1fff0f04ff4f4g12/939d91f755f5bb73f3fffffff755d593f191",
  "9311d1ffffff93119193f193ff77ff9331f1ffffffb31991bbf3b3g126/44dcf44454f45c54f4ffffff777",
  "ff7f554f44474ffffffff5555ff56f4f66677f6c474ffffffff645cf54cf4ff75f5f7ffffff3f33f32fbe2",
  "66676662a7262ffffff3333b323372222326fffffff3333b3ffffff667666a23222fffffff23af3ffffff6",
  "6f666"]

/-- Packed bitset 2 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask2 : Nat := sunMask% [
  "g25/ddg22/efeeg12/dfffefffffffffeffcdfffffffeffeg11/ddfffffffff9fdg54/bffbbfffffffbbg1",
  "7/dfdddfdfdddfffffffffbfdg12/dfdffdg18/bg17/bfffbfffffff9fbfddg17/dg17/dg16/edg34/dg29",
  "/dffffeddfffeffffffffdfddfdg36/eefeg14/eefeefffffffcg11/cedffffefeffffdcddg156/efffeff",
  "fffff9fbf9fefffeg19/dfffcg345/bg39/bebg40/eg25/bf9g14/ddg23/bg13/beffeffffffffcg11/dff",
  "fffdffcffcfdcg11/bffffffffeefeefeeffeg19/effaeg14/afaafffffffaaffeg16/effeffeffffffffd",
  "f9g16/dg34/9fbfddbffbg13/dfffffffddfdg19/9f9bf9g12/ddfffdg30/bfbffbg12/bfbg15/ddfffddd",
  "fffdfffffffffdf9fffffffefefffcfdedg19/efeebg15/eebg11/bg30/dfbdf9fffffffefeg26/befafbf",
  "fffff9f9ff9bbfffbfffffffbbff9ffffffdcdfffffffffdddfffffffff9f9g39/bfffebffffffdfdfdfbf",
  "ffefffffff9fbfcfffffffdfdfcfffffdg25/eefffffeg22/effeg50/eefeg28/dg35/9fffaffffbffffff",
  "cg11/dfdfffffffffdg65/df9f99bbfbbbffffffbfbffbg150/eeg28/eefeg38/eefffffefeg32/eeg22/a",
  "efaffffffffbg17/aeg22/eeffff"]

/-- Packed bitset 3 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask3 : Nat := sunMask% [
  "g49/efeg30/ddfffffffeffeg11/ddg99/dddfffdddg48/bg17/bg69/edg34/dg29/dffffeddfffeg93/eg",
  "12/dcddg156/eg15/dg29/cg472/dg38/eg35/cfddg21/efeefefffeg19/eg18/ag31/effeffeg27/dg57/",
  "dfffffffdg40/ddg34/bg35/ddfffdddfffdg19/efefffcfdfdg19/efeg17/eg57/efeg27/efeg10/dg16/",
  "bfffdg19/ddg65/dfdg17/dg11/dg32/efffffeg22/effeg50/eefeg64/dfffag105/dfbg168/eg28/eeg4",
  "7/eg118/"]

/-- Packed bitset 4 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask4 : Nat := sunMask% [
  "g25/dg23/efeeg12/dfffeg12/dffffffffeffeg11/ddg69/bfffffffffbg17/dfdddfdffddg80/bg56/dg",
  "34/dg29/dffffeddg55/efeg39/eg12/dfddg160/efffffffffbf9g29/cg386/ebg40/eg67/bg47/dg27/e",
  "fefffeffeg22/bg17/ag63/dg36/bffdg17/dfffffffdg41/dg71/dfffdfdfffdg19/efefffffffdg19/ef",
  "eeg16/eg57/efeg27/efag10/bffdfbg11/bbffdg19/ddg55/efffffffffdfdg15/bfdg11/cg32/efffffe",
  "g25/eg51/eg30/dg35/9g107/9ffffffbg10/bg154/eg29/efeg45/efeg33/eg23/efeg51/effff"]

/-- Packed bitset 5 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask5 : Nat := sunMask% [
  "g25/dg23/efeg17/eg12/dffffffffeg14/dg98/dfddffdffdg27/dg21/bg17/bg13/bg91/dg34/edg73/e",
  "efeg21/efffffeffffffdfdg589/bfbg183/eefeeffeffeg19/eg30/bg22/eg30/dg36/bg28/dg41/dg34/",
  "bg35/ddfffffdg23/efefffcffeg20/efeg17/eg57/efeg26/befeffffffffdfffffbbg11/bg11/eg10/dd",
  "dg63/dfdfdg15/bfdg50/eg25/eg51/eg30/dg35/dg39/dg67/bfffbbg12/bg153/eeg28/eefeg39/effff",
  "fefeg116/"]

/-- Packed bitset 6 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask6 : Nat := sunMask% [
  "g49/efeg17/efffffffffeffcdfffffffeffeg11/ddg78/bbg17/dfdddfdffddg136/eg65/dffffeddg54/",
  "effeg26/cg12/eg12/dfddg156/eg41/dfffcg386/eg41/eg42/dg39/eg11/cg11/dg11/cfdg21/eefeeg2",
  "5/effag50/eg30/dg57/dfffffffdffdg38/dfffdg48/bg17/ddfffdddfffdg19/efefffcg23/efefbg15/",
  "eg57/efeg27/efafbg25/bfffdg19/ddg51/bffffbg12/bg11/9fffcfffffffdfffcg31/eefffffeg25/eg",
  "50/eeg30/dg39/affffbg102/bffffbffffffbg270/eg22/aefag26/aeg22/eeffff"]

/-- Packed bitset 7 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask7 : Nat := sunMask% [
  "g13/efffffddffffc5f66g19/cff46fffffffd5dfffffcfeffff77fcff4ffffffffeff67fffffffcff46g1",
  "3/ebfffff77f7g26/3g11/33fffff3fefef7f6febg11/7ff7fefbfefe7ff6g20/ddf7ffdff7g19/dfff7g2",
  "1/7f7ffbff7fffffffdfff7fdfdg24/4ffffffffc7f6g32/d7fdffeffffff7f6ffcff5ffffffffcffcffcf",
  "f5ffc7g16/ddfdffdddg27/cg11/dfddffefcfefffeeefeffeffffffffcdecffefefefdffdg15/dfeefddd",
  "fffdg23/dg11/dddfffefcfefefefeffffeffffffffefeeffcfefeg20/9f8g32/cffcffffffff91f9ffaff",
  "ffffffeffag11/edfcff9g23/ddff7fd75g40/dg12/7f7fdfff7fffffffd5ffffdf7f7ff5ff7g20/5ff7ff",
  "5ff7g20/7f57ffffffff57dffff7ffff7766ffff5fffffffff7f6fffffffffdf4eg124/dg32/afffefffff",
  "fff77dg14/bbff7fffffffe7ff7fffffffe7fc6g13/cfffffdfdf7fdfff7g23/7fffffffffdfffeg11/dff",
  "f7fffffffffefffffdfffdg20/2ffffffffaff6g23/7ffffffffbfbbffffag27/bfb7fffffeg21/55f7fdf",
  "f77g32/359ffff5ffff7f77fdff5ffffffffdff57fffffffdff5g20/dd7fff9g36/b3fffbfffffff7ffffb",
  "g16/dfffffddg16/abf6fff75f7fbffeeg19/e7f66g13/af6fefff77fffbff7ffffffff5f57faff57fe5f5",
  "7g13/8fffffdddffffdffeg19/afffeg13/afffefffffff9bg10/cdffffafafefddg17/9f27fffff7g28/c",
  "fffffffffdfdg15/bf47ffffffffdfcfffff57g19/bdff7ff7ff7fa7ff6g19/e3ff6ffffffff5ffffbffff",
  "fe7ff6ffbg11/7ff7faffffff5ff7g14/9ff7ffd5ffffdff6g32/91fffff3fefff7f7ffbff7ffffffffdff",
  "7fff1f6fffff7g14/bf97fff7f7fb7g22/b3fd7ffffffff13fffff3fffff7ffffbff7g13/bfbf7g127/dff",
  "f7fdd5ffffdg22/dg11/dd5g10/7ff7fdg11/d7ff7fdfdfffffff7g16/26fff7f7fa7f66g19/b7f7ffffff",
  "ffb73fffffffffe7e6efaff67fffffffe7ff7fffffffeff7e"]

/-- Packed bitset 8 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask8 : Nat := sunMask% [
  "g25/ddg22/effeg16/efffffffffeffcffffffffeffeg27/bg54/bg10/bg107/bg43/dg74/cffdffcffdg1",
  "29/dg10/dg41/efefffefeg15/efeeffcfeg22/bfbg35/eg41/cg386/eg41/eg83/eg31/dg24/bffffffff",
  "effeg40/ag63/dg65/dg41/dg71/dg38/eg20/effeg16/eg27/effdg20/bg12/dg22/eg17/ag11/bbg10/c",
  "dg29/dg37/eg27/bfcfffffffffdfcfffffdg32/eg23/eg72/dg11/dg53/bg11/dg29/bfdffffffffbg43/",
  "bg10/bg316/efffffeg28/"]

/-- Packed bitset 9 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask9 : Nat := sunMask% [
  "g52/c6fffffffdfffffffffeffff77g16/67g25/ebg47/bffffffffefffffffebg14/7fefffeg55/dg30/b",
  "g10/dfffffffdg24/dg47/dffeffffffffeffeg11/dffdffdffdg129/dffeg49/efffefefefeg15/eeffef",
  "ffeg20/dfdg32/cffdffffffffd9f9ffeg24/dg29/dg60/7g15/ddffffdf7g60/dfffffffffdfdg10/76eg",
  "154/dg36/eg10/dg15/bg14/7g79/eg25/eg184/bd9g11/7g14/dff57g109/dg23/ebg34/eff6g14/efffe",
  "ffff7fffbg11/df5ffeffdg20/cg35/efffeg17/effffffffbg10/ddg29/df7g45/dfdg15/bg11/dfdffff",
  "ff7g128/dg47/9dfffffffeffffffffbg11/dffffff7f6g59/7ffffffffbg17/bg20/7g127/dfff7g73/df",
  "ff7fffdg24/77g34/7g20/efe6efeg15/7g12/"]

/-- Packed bitset 10 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask10 : Nat := sunMask% [
  "g25/dff77g19/eff46fffffffdfffffffffeffff77ffff5g11/6ffffffffefffeg13/ebg47/b7fffffffef",
  "ef7f6ffbg16/eg36/dg22/dg30/bg10/dfffffdg35/dg38/dg11/eg14/dffdffdffdffcg126/dffffdffff",
  "fdg41/efefefefefeg15/eeffcfffeg55/cg11/dbffffeg29/dg23/dfff7fdg55/7f7fffff7fffffffdfff",
  "ffdf7f7fffff7g23/7ffdg25/dg11/dg10/76effff5g21/dfceg161/eg52/e7g23/7g29/7g13/eg15/7g49",
  "/affeg40/eg29/bffffffeg24/7fdff77g32/bf9g11/7g14/dff5g32/df7fff9g41/bfffffff7g21/dffff",
  "fddg24/7fffbffeeg19/eff6eg13/ef6fefff77ffffff7g19/eff57g13/afffffdffffffdffeg19/efffeg",
  "13/bfffefffffffbbg10/ddg29/dff7fffff7g28/dg27/bf5fffffffffdfdfffff57g29/7fefff6g19/eff",
  "f6g19/efff6g44/dg11/dff7g32/dg14/7fffff7ffffffffdffffffff7fffff7g21/7f7fbg27/7ffffffff",
  "b7fffff7g10/bff7g13/bfff7g127/dfff7fdg57/7g13/dfffffdfdfffffff7g49/bg11/bf7fffffffffef",
  "efefbfff7g23/e"]

/-- Packed bitset 11 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask11 : Nat := sunMask% [
  "g53/7g17/efffffffcffcg11/67g25/ebg56/efffffffebg14/7fefbfeg59/7g26/bg94/eg29/cg132/dff",
  "eg49/efffeg10/eg10/eeffcfefeg22/bg50/ag24/dg460/cg53/eg11/dg13/eg204/dffffffffdff57g92",
  "/bg16/dg59/eff66g17/eg25/bffd7g19/8g35/afffeg13/afffefffffff9bg10/ddffffafefeg20/dg65/",
  "bg11/dfdffffff7g73/bg29/bg24/9g56/effffffffbg11/dffffffbfeg20/bg34/bbff7g26/bg16/bfbg3",
  "03/ag15/7g12/"]

/-- Packed bitset 12 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask12 : Nat := sunMask% [
  "g10/dffcfefffefeeffdff57g19/efe46fffffffd7dfffffef6g10/dffffffffeff6g11/56ffffffff791f",
  "fa9g10/e7f6g20/bf77fffffffff9f9ffff3g10/bg10/d5f5ffcfd4efcdfcefffffffffbg16/dg22/dfbg2",
  "8/bg16/dfbg16/7f7ffffcfffffffffd7g34/d7ddg26/cfedffcf64ffc7g11/dddffdddfffefeeg26/cfef",
  "ffffffffdfddffefefeg19/edefffefefefdffdfffffffffdddfffddfffffffffddfdg32/ddddg32/dffdg",
  "15/7fffffbg34/cg11/d3ffffeg23/efffffdg18/7dfffffdf7fefeg47/6f7g19/d7efffdfdfffc7ff6g22",
  "4/7bbffeg35/afbfffffffffbg29/e7fffffffeffe7g12/bf7g11/7feffe7g21/be7g13/afff7fffffffbg",
  "19/ce7fffff7fffffffffb3ffffefffefeeffeff6g22/37g16/2fffffffffbg17/ef22fffff6fffffffffd",
  "g16/dg36/bg28/dg24/dg13/7ffdff5g33/bg31/7ffdff5ffddfdg10/d37fffffffef6ffffffceg19/af66",
  "effffffffbf9ffff6f6g25/ef71fffff47ffffffff5dfffa9cfffef6ffffdffeg19/cfafeffffffff3ffff",
  "bfffefffffffbbg10/c5g10/d5g11/df1g38/9ff4efffffffddfdg14/bbfdffffffffddfcffdff46g14/7f",
  "f7fffff7fffff7fe7ff6g19/efeg40/7eg10/7ff7g14/dg11/dg35/dg29/dg28/bbff7fff7f7g29/7fffff",
  "fff3ffffff3g10/bg11/7ffffbf3b7g127/cdef6feffffffdffeg19/cfeg10/ddfffef6f6g19/cdefffefc",
  "fffdfff7g108/"]

/-- Packed bitset 13 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask13 : Nat := sunMask% [
  "g19/efeeffdg23/efeg17/eg12/dffffffffeg14/dg70/bg21/dfffffdffdffdffdg27/dg24/bg45/dg103",
  "/efffeffdg755/eg32/eg25/bg15/ag11/bg161/dg36/bg28/dg41/dg36/bg34/dfffffdg23/efeffffffc",
  "g20/efeg75/efeffffdg22/efag15/bg11/bg11/edg10/ddg65/dg16/bg11/ddffffdg35/eg23/efeg82/d",
  "g35/dg29/dg77/bffffffbg165/eg29/efeg39/cfffffefefffdg112/"]

/-- Packed bitset 14 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask14 : Nat := sunMask% [
  "g19/efffffdg23/efec6fffffffd7g19/dffffffffeffeg11/d6g13/abg34/bf7g10/bfbg27/7f7ffeff6g",
  "33/dg22/dfbg45/dfbg33/d7g64/cffdffcff4ffc7g125/dg10/dg71/dg135/7g73/d7ffffdfffffd7ff7g",
  "265/bfbfffffffffbg29/e7fffffffeffe7g26/7fefff7g21/bf7g25/bg47/efffffeffeg22/3g47/3ffff",
  "ffeg26/dg36/bg28/dg41/dff5g65/7ffdff5ffddg22/ef7ffffffceg19/ef6eg11/bg56/efffffeffffff",
  "dffeg19/cfefeg37/cdg64/9ffdg29/dffffffffddfcffdff47g29/7fefff6g19/eg54/7g17/dg11/dg35/",
  "dg29/dg29/bffffff7f7g38/3g29/7ffffff7f7g127/cfff6fefffffffffeg21/eg39/cg15/7g108/"]

/-- Packed bitset 15 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask15 : Nat := sunMask% [
  "g10/dffffffffeffeffdfff7g19/efec6fffffffd7g19/dffffffffeg14/d6g14/bg11/7f7g20/bf7g40/7",
  "ffffdff5g33/dg22/dfbg45/dg18/7f7g14/d7g64/dfffffcffdffe7g344/7feg71/d7ffffdfffffc7ff6g",
  "224/7bbffeg35/bfbfffffffffbg30/7fffffffeg16/bf7g13/efff7g23/7g25/bg144/dg16/dg36/bg28/",
  "dg24/dg16/dg36/bg34/dffffffdg14/7fffffffeffffffffceg19/ef6eg11/9g51/5fffffdffffef7ffff",
  "dffeg19/cfefeg37/e5g11/5g11/dg40/bg41/ddffffffff7g23/7fffffffefff6g19/eg72/dg11/dg35/d",
  "g29/dg28/bbffffff7g40/3g29/7ffffff7f7g127/dfff6g11/eg21/eg39/dg15/7g108/"]

/-- Packed bitset 16 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask16 : Nat := sunMask% [
  "g19/efefffdg23/effeg16/eg12/dffffffffeffeg11/dg14/bbg54/bg21/dffdffdfddffdffdg52/bg28/",
  "bg91/dg28/edffeffdg56/eg17/efeg21/efefffefeffffffdg123/bg47/bg418/eg41/eg67/bg15/ag11/",
  "bg19/cg27/efefffeffeg22/bg17/ag63/dg36/bg28/dg41/dg36/bg34/dfffffdg23/efeffffffeg20/ef",
  "feg16/eg30/dg20/bfffffefeffffdg22/efbg15/bg11/bbg10/cdg10/ddg83/bfdfffffffffdfcfffffdg",
  "32/eg23/eg72/dg11/dg35/dg29/dg29/bg47/bffffffbg10/bg154/eg29/eg41/efffffefeg116/"]

/-- Packed bitset 17 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask17 : Nat := sunMask% [
  "g13/efefffffffffcdfedffffffffdffdfffag33/cffcdfffffffeffeg25/9b9dg20/99b9fffffbffbfbbg",
  "26/bbbg16/dfdfdg44/bbfffffafffefag15/eg12/bg16/efeg20/effccffffffffcffedffffffdffdddff",
  "feg21/effeg22/ecfdcfeddg126/cfdcedfffffffddffdfffffffdfdfdfffefffefeg15/eg10/efffeffff",
  "fffeefeefdcfefdg18/afbebg19/bbbbbfffffffeefeeg13/eeffeg19/9afa8g374/bbbfffffffffebbg39",
  "/eg28/ccdg21/dffdfdg25/eg10/cdfffdffffffdffeffdcg25/eag19/bbfbbffffbffeffaeg13/aaffeg5",
  "1/bfbffffffffdg12/dffdg41/dffffffbdff9g25/dffffdfffffffdfffdffffffdf9bfdfffbffbfbbg26/",
  "9fbffdfffffffffbffddfffdg19/afeeffffffffdffedg15/eg24/effffffff9ffddg13/eg23/8fcfdffff",
  "fffcdffdg19/efag15/ag11/9bffdg13/efeg20/dfdfedg20/9b9dfffeffbffaeg13/bfffefffffff9fbff",
  "dffffff9ffe8ffffeddg42/bbbbg10/bg15/bbg10/bfbg12/bg26/8f9cg10/dg11/bbfffffag20/ag13/bg",
  "39/9f9fdg21/dfdfffffffbfbbg14/bbffbfffffff9fbfffffffffbbfbbg254/eg22/aefag26/aag11/eg1",
  "6/"]

/-- Packed bitset 18 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask18 : Nat := sunMask% [
  "g79/eg11/effeg91/bbg164/eg343/eg41/bg390/eg41/eg172/effeg146/bfffbg61/bg29/bg186/efag2",
  "7/bg76/bg17/bg11/bg11/bfffag79/bbg10/bg95/ag107/bfffbfffffffbg270/eg22/aefag26/bg29/"]

/-- Packed bitset 19 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask19 : Nat := sunMask% [
  "g28/eg50/eg11/effeg25/bg35/bg29/bg162/eg41/eg29/eg167/eg17/eg14/efffffffeefeeffefeg20/",
  "bfffbg49/eeg22/bffag513/eg25/eg216/bg61/bg29/bg14/bg171/eg17/ag11/bg17/efeg56/bfffeg13",
  "/bg23/bfffbg79/bbg10/bg41/bg107/bg57/bfffffffbg11/bbfbbg254/eg23/eg28/bbg11/eg16/"]

/-- Packed bitset 20 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask20 : Nat := sunMask% [
  "g25/ddg52/effcffffffffeffeg92/bbg107/bg55/edg63/edffffeddg274/eg428/eg41/eg99/dfffffff",
  "ffeg147/dg57/dfffffffdffdg38/dfffdg67/dfffdg35/dg127/eg17/ag11/bbffdg76/eg27/bffdg10/c",
  "fffffddg140/dg53/bg107/bg268/eg23/eg29/eg28/"]

/-- Packed bitset 21 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask21 : Nat := sunMask% [
  "g28/eg50/eg11/effeg91/bg68/bg333/efeg15/eg10/efffeg61/bffbg50/bg380/bfffffffffefbg362/",
  "bfffbg61/bg29/bg186/efeg15/eg88/bffaeg13/bg11/bg11/bfffbg52/bg27/bg79/bg119/bg14/bbffb",
  "fffffffbg270/eg23/efag26/bg29/"]

/-- Packed bitset 22 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask22 : Nat := sunMask% [
  "3f88033fff0f3fab6f1f99f7ffcc461f88f21f8f029f8a829f8f021fcc069f889a3ffc029feb8fffffff1f",
  "8f027faa221f8c039fc88a3fbbf3bffffbbfbbff3fbff3fffff7bffbf3ffffff3fbbf33ffff33ffff7bfbb",
  "fb3ffff3g14/bfff7fbbf37ffff7bfbbff3fa9031fff4a3f890f1f99f3ffcd461f89ff1f8df21fab8f1fff",
  "131fdd069fcfdb1fcd021fe922ffffff1f8f4adfc902ff9d033ffb22bf8f999fffb9bf9f9fffffffffcfde",
  "9f8ff8bf8f98df8f98ffffffdfcfdc9f8fb99fcf989fffb8ffffffdfcfdcdf8f989f9f999f8f983ffc211f",
  "ff087ffd1f3ffdfffffc443ffcf81ffd101ffcff5fff001ffe449ffc981ffd511ffd42ffffff1fff00dffe",
  "003fff231ffd19ffffffdfffd9ff99dfdfd9f9ffccccffffffffafeafffaefffafeadfcccfffaafadfccc8",
  "dfe9fcffffffdf8fc8ff8ce8df8cc9fffccc7fcc453fff08ffcd4f3f99f1ffcc443f99f17fcd4c3fc8c0bf",
  "8f103fcc0fbf9b993fee623ff900ffffff3faf227f9800bfac033fa910fff99fffffbfffbb3fffffffffdd",
  "df5f9bffff9d1f5f999f5f9f9f5ffd9fdf9d9fffdd1g13/dfdfff5f9d1f7fdddfdf991fffceed7fff6f7fc",
  "f4fdfdff5ffdf5f7feef47fef665fcec45fdf445fce54ffcedcffffffffef4cg12/5fcfcfffcf455fcef4b",
  "f88a91fff283f896fdfddf5ffcc645fc8f01f8d205fa8b01f8f201fcc24ff88bc1fcc20bff939ffffff1f8",
  "f20ffc8211f8c217fee66bf88f19fff08bff99fdfddf5ffccf4ffffffdf8d0f9f88809faf009fdc0c9fa89",
  "f9fdc00ffe90fffffff9f8f01df8f01dfcc45df88803fffa33fff2bffffff3ffff3fffcefffffff1fff0bg",
  "12/1ffd0f9ffc9f1ffc431ffd03ffffff1fff03dff88b1fff031ff90g109/3fd9111ffff93fff3f1fb9f1f",
  "fdddd3fbbf33ffd111f99f99fff991fdd159f99995fdd5f5ffb1fffffff3fbf33ffffff9f9d99dfdd75bfc",
  "8ff9fff8fbfc98f9fd9ffffcccfffcfff9fcf8f9fc98fbfff8f9fcc8f9fff9fbfccafffe99fffffff9fcf8",
  "fffc89fffdddfdfcc8fffcc4dfffff8bf8b0f9f99f9ffcc6cff8ff8ffffffffcccc9f8f489fccfcffffff9",
  "fcc089fe948ffffff9f8f28df8808bfeeab9fc8083fae371fff1cfffd9f1f9df5ffcedc1f8cf7ffffff1f8",
  "c943faf365fcf549f8c9f1fcc141fed14g14/cc141f9d151f9f353f8f111fff18bf9b1f1f9bf1ffded41fc",
  "af03f8f101f8ad0ff8f10ffde169f8a9a1ffe103febf8ffffff3f8f145f8a107f8e11ffde543fea2bffff2",
  "a3ffb2fffffffffef6e3ffeff7feffa3ffaaa3fef6abfee2ebfeaba3fee2affebafffffff3fef2b7fea6f3",
  "fee2b3ffb3b7fbfffbffffa7fafffbfbffbffeeff3faff23faff23feef23faff23feef6ffaefa3feef27ff",
  "ff3ffffffffafff7faff6ffeef73ffef2bfaaa33fffaaffffff3fbbfbffeee6ffffff7fefe6ffffff3fafa",
  "23ffea6bfaafaffffffbfebaaffffff3fafa27faba23faff33fbba2g108/3fac019fff0f7f8dff3ffff3ff",
  "cf4c1f8cf0ffffff1f8c801f8f001fcc0c9f8cf85fcc0f9fefcaffffff1f9f007f8d003f9c013f8c023f99",
  "111fff083f894fffffffffef663f8bf05fff447fcdc41f8f001fcdf49ff9981fcd8f5fed64ffffff1f8f00",
  "5f89005fcd651f8900"]

/-- Packed bitset 23 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask23 : Nat := sunMask% [
  "3f88033fff0f3fab2f1f99f7ffcc461f88f21f8f021f8a821f8f021fcc069f889a3ffc029feb8fffffff1f",
  "8f027faa221f8c039f888a3fbbf3bffffb3fbbff3fbff3fffff73fbbf3ffffff3fbbf33ffff33ffff7bfbb",
  "fb3ffff3g12/bfbfff7fbbf37ffff73fbbff3fa9031fff0a3f890f1f99f3ffcd461f89ff1f8df21fab8f1f",
  "ff131fdd069f8fdb1fcd021fe922ffffff1f8f425f8902ff9d033ffb22bf8f999fffb9bf9f9fffffffffcf",
  "de9f8ff8bf8f989f8f98ffffffdfcfdc9f8fb99fcf989fffb8ffffffdfcfdcdf8f989f9f999f8f983ffc21",
  "1fff083ffd1f3ffdfffffc443ffcf01ffd101ffcff1fff001ffe449ffc981ffd511ffd42ffffff1fff005f",
  "fe003fff231ffd11ffffffdfffd9ff99dfdf99f9ffccccffffffffafeafffaefffafeadfcccfffaafadfcc",
  "c8dfe9fcffffffdf8fc8ff88e8df8cc9fff8cc7fcc453fff087fcd4f3f99f1ffcc443f99f17fcd443f88c0",
  "3f8f103fcc0fbf9b993fee623ff900ffffff3faf227f98003fac033fa910fff99fffffbfffbb3fffffffff",
  "dd5f5f9bffff9d1f5f999f5f9f1f5ffd1fdf999fffdd1g13/df9fff5f991f7fdd5f5f991fffceed7fff6f7",
  "fcf4f5fdff5ffdf5f7feef47fef665fcec45fdf445fce54ffcedcffffffffef44g12/5fcf4fffcf455fcef",
  "4bf88a91fff283f892f5fddf5ffcc641f88f01f8d201fa8b01f8f201fcc24ff88bc1fcc203ff931ffffff1",
  "f8f20ff88211f8c217fee66bf88f19fff08bff99fdfddf5ffccf4ffffff9f8d0f9f88809faf009fdc049fa",
  "89f9fdc00ffe90fffffff9f8f01df8f01dfcc459f88003fff233fff2bffffff3ffbf3fffcefffffff1fff0",
  "3g12/1ffd0f9ff89f1ffc431ff903ffffff1fff03dff88b1fff031ff90g109/3f99111ffff93fbb3f1fb9f",
  "1ffdddd3fbbf33ffd111f99f19fff991fdd159f99991fdd5f1ffb1fffffff3fbf33ffffff9f9d995fdd75b",
  "fc8ff9fff8fbfc98f9fd9ffffcccfffcfff9fcf8f9fc98fbfff8f9fcc8f9fff9fbfccafffe99fffffff9fc",
  "f8fffc89fffdddf9fc88fffcc4dfffff8bf8b0f9f99f9ffcc6cff8ff8ffffffffcccc9f8f489fccfcfffff",
  "f9fcc089fe948ffffff9f8f28df8808bfae2b9f88083fae371fff1cbffd9f1f9df5ffcedc1f8cf7ffffff1",
  "f8c943faf365fcf549f8c9f1fcc141fed14g14/8c141f9d151f9f353f8f111fff183f9b1f1f9bf1ffde541",
  "f8af03f8f101f8ad0ff8f10ffde169f8a9a1ffe103febf0ffffff3f8f145f8a103f8e11ffde543fea2bfff",
  "f2a3ffb2fffffffffef6e3ffaff3feffa3ffaaa3fef6a3fee2ebfeaba3fee2affeb2fffffff3fef2b7fea6",
  "f3fee2b3ffb3b3fbfffbffffa3fafffbfbffbffeeff3faff23faff23faef23faff23feef6bfaefa3feef23",
  "ffff3ffffffffafff7faff67feef73ffef23faaa33fffaaffffff3fbbf3ffeee6ffffff7fefe6ffffff3fa",
  "fa23ffea6bfaafaffffffbfebaaffffff3fafa27faba23faff33fbba2g108/3fac011fff0f3f8dff3fbff3",
  "ffcf441f8cf0ffffff1f8c801f8f001fcc049f8cf81fcc0f9fefcaffffff1f9f007f8d003f9c013f8c023f",
  "99111fff083f890fffffffffef663f8bf05fff447fcdc41f8f001fcdf49ff9981fcd0f5fed64ffffff1f8f",
  "005f89005fcd651f8900"]

/-- Packed bitset 24 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask24 : Nat := sunMask% [
  "ffff4fffffdf7fff7fdfdg27/dfdf4fffdffedg10/edg11/5fdfff7fff777fdff7dfdffeffbbffffffffbf",
  "bfffffbg27/3ffff73ffff7g30/7fbff77ffff7ffffffffbbff9fffff3f9fff9f99g26/1fffff3ffffeffd",
  "fffdfddfe1ffdfeffffff1fdffedfdfffff9dfffffbffff9f9f9fffbfbf9f9g43/bfffbfdfffdf9g11/dfd",
  "fffdf9f9fffffdfdfdf9fffffffbfffbeffff3fbg29/7ffff63ffef6bfffbfffff7f7fff66ffffff3fff26",
  "ffff3fffff77ffff3fffffffdfffdfff9fdfdfd9g34/deffffbeffdfdcfedffdfeffffffff9fdeffbfffff",
  "9ffffffdceffde4fffff9fffdfdfbf99g28/9f17ffffffbf9b9ffffe6f3ffd67ffffff3fbfa77f9b17ffbd",
  "f7ffb9f7g16/7g31/7fdfff7g13/dd7g13/dfdfff5fdf7fffdfffdfdd7fffdfefffffffffdfdfdfdg35/de",
  "feffffdg11/6eg12/5fdfdfffdf57dfdffefffaff9g41/7fffag19/bffd7fffffffbfff2ffffb3f7ffc7ff",
  "fffffff9bffdfffffbfffbfdfdg27/9fff26ffdffe9fbbffdfdf7fffffefffffff9fdf67df9f37ffff77df",
  "9ba6ffffafbg11/bg35/3fffff9ffc9fffff4f1fff67ffffff1fff07dffbdf7fff5ffff95g111/db9g11/7",
  "fffb9g30/9fffdff7ffb99ffffd5fffff7g21/9ddfffdd77ffdeff9fff9fffdfdf9ffbg32/bfdeff9fff9f",
  "ffdfeg17/cg11/dfdfdf8fffdecffffffeff9f1fffb9g30/6fffdg11/dccefffd7effffffff9f2effdb1ff",
  "fffffffd91fffbefffffffeffffff9f9dg26/bffffeffdffe9f9cfffffffedffdfeg14/dfffbf9dffffbff",
  "fff9f1f9fff9fffbf1fbfbg29/df9ffffff79fdf9fdfff5f7g11/3fbf3fdf9f9f7fdff7ffffdfffffaffff",
  "fbeg40/6eg10/bfffff6fffffefffffff7fff2f7fff7f7fff7fffffbg13/7g35/7ffff6fffff7fffefffff",
  "efe7ffff7g12/7ffff7fffef7fffff7fffeefffffbeffffffbg31/bff63ffef6bfbaffffffffbfffeeffff",
  "ffbfbfffffbbbf3fbffffffbe6g112/bfffffff7fffffbg29/5fffd73g11/dffddfdg11/9fff977ffff77f",
  "fdf7ffffb7ffffff9ffffe3g40/73ffff79fffffdfffff5ffff6g11/e7ffff77ffff7dffffe"]

/-- Packed bitset 25 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask25 : Nat := sunMask% [
  "ffff6fffffdfffff7g35/6ffffffeg34/77ffdff7ffffffffbg11/bg44/7g32/bff7fffff7g20/dg47/dff",
  "ffffdfffffdg16/dfffff9dg10/9fdfffffbfff9f9g47/bfffffdg21/9f9fffffdg129/dg42/eg11/cffff",
  "fdfeg20/dg13/cfffff9fffdg37/9fffffffffbf9ffffeeffffdeg15/9fdg82/dg22/dg17/dfeg52/efeff",
  "ffdg11/6eg22/7g117/bg13/bg35/befffffeffbbffffff7fffffeg15/bf77g232/dg11/7g42/7ffb99fff",
  "fd5fffff7g22/ddfffffffffdg107/dffffffffeffbg37/6g16/eeffffd7eg14/df3g24/eg41/efffffeg1",
  "5/dfeg14/dfffffdg13/7g11/1g35/9ffffff7ffdfdfffff5g21/9f9fffdff7g58/7eg16/7g23/7fffff7g",
  "66/7fffffffffeg31/7g16/bg42/7fffff7ffbbg28/bbbg174/7g41/7fffdg61/7g23/6g17/7g12/"]

/-- Packed bitset 26 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask26 : Nat := sunMask% [
  "g16/7g39/dg29/dg11/dfffffdffffffbg10/bg38/7fffff7g62/dg47/dg23/dg11/dg11/df9fffffffffd",
  "g49/bg21/dg13/dfffff9g123/dg41/dg20/effffffffdg18/dfffffeeg47/b7g35/7ffffffffbfffffbbg",
  "18/7g69/dg17/dd7fffffeg54/effffdg11/6eg22/5g10/bg84/bg21/dbg12/bg35/eefffffeffbg13/eg1",
  "1/77g14/bbbfffffag58/d9g11/6g12/7fffbffffff5g117/dbg12/7g35/9g10/99g11/7g22/ddfffdd7ff",
  "fdeg10/dg49/9g23/dg11/dfffdfcfffdeefffffffffbfbg35/efffdg20/effffffffdg17/d9bffffeg49/",
  "efffffffffdg13/eg21/dg10/dg56/7g26/bg25/bg59/bg23/3g11/7fffffbg60/7g17/7g33/eeg48/6fff",
  "ff6ffbbg12/eeffffffffbffffffbg11/bg163/7g35/7fffffffffdg116/"]

/-- Packed bitset 27 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask27 : Nat := sunMask% [
  "g20/dg38/eg26/dg11/dfffffdg17/bg44/7g32/bg29/dfffffdg41/dg23/dg11/dg11/9f9fffffbfffdg7",
  "1/dfffffbfffffffdfffdf9g11/bg65/7g11/7g17/3g15/9fffffdg56/effffffff9ffeffbg19/dfffffff",
  "ffdfffffdg31/d7ffffffffdfdg24/7g17/7g16/7g69/dg11/dfffffdf7fffffeg54/effffdg11/6eg22/5",
  "g117/bg13/bg35/a6fffffeffbg25/67ffbg11/bfb7ffffag59/bg11/6g12/7fffbffffff7g117/df9g11/",
  "7fffbg31/9fffffffffbf9g11/7g21/dfdfffdf7fffdfffffffbg53/9g23/dg11/dfffffbfffdfcffffffe",
  "ffbfbfffbg31/eg24/effffffffdfeeg14/df9g21/dg32/eg74/bg38/7g26/bfffffbfffffdg13/eg47/ee",
  "g34/6g11/7g60/7fffff7g17/7g29/7g10/beg41/6fffff7ffbg23/bfffffbbg13/7g160/d7g34/d7g17/7",
  "g53/7fffff7g17/7g30/"]

/-- Packed bitset 28 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask28 : Nat := sunMask% [
  "ffffefffffff7fff7g39/dffeg11/eg12/7fdfff7fff777fdg12/bffffffffbfbg33/3fffff3ffff7g30/7",
  "ffff7g74/dg23/dg11/dg11/dfdfffffffbf9fbg43/bfffbfffffdg15/dg13/dg129/dg41/dg11/dcfefff",
  "dfeg20/dg12/eeg45/bfbg16/effffffeg85/7g13/dg17/dfff7g19/dfeg51/dffeffffdg11/6eg12/7fff",
  "ffffdf5g10/ag48/ag22/dg12/bg10/cg10/dbffffffffbfffbg42/ebfbbg12/efffffffffdf77ffff77g6",
  "6/7ffffffffddfffff5g13/7ffff7ffffff7fff5g119/dg11/7g39/dfffffb99fffff5fffff7g22/ddffff",
  "fffffdeg50/bfdg53/deefffffffffbg41/dg18/dfeffffffffdfbg67/bffffeffffffbf9dfffffffefffd",
  "feg18/bg25/bfbg45/dfffffffff7g11/3fbfffffffbg77/bg19/7fffff7fff7f7fff7g19/7g46/7g11/eg",
  "18/7ffffffffeg58/bff73ffff7bfbbg29/bbf3fbg165/7ffff73g29/bffff7ffffff7g119/"]

/-- Packed bitset 29 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask29 : Nat := sunMask% [
  "g111/bfbffffffffbg18/bg10/bffffffff7fffff7g33/bf3fffffffffbg48/bfffffbg53/7fffdfb9g22/",
  "dfff9ff8ffdfd9ffbffbg14/dffdffdfddg14/dffdffffffff9fdfffbf9ffffcfbg27/cfafffdg13/6ffff",
  "f6fffffafffdfffffff6g11/7g15/dg16/dg13/cg23/eeffffeffffffeffddddfffffeffffffffdffdg16/",
  "cfffffeg23/efffbffbg10/e3g41/7ffffffffbg12/9bfffffffffbf3g15/dbffffdfbfffbbbg21/dd7g15",
  "/dg17/9d3fffffedg10/7g11/dg12/7fffff7ffffcfffff5cffffdcg10/7eg22/cg23/7fffffffffdfefff",
  "ddffffffb3fffbbg11/6fffffffffdd7fffff7fffffffff9f35fffbf3ffbg12/afbg10/bg23/bffffee7ff",
  "fffefffffeffffbg11/6g11/77fffff3fffeffffbbbfffffeg23/eg11/9g17/6ffffd9ffffd5fffff77g15",
  "/bfbg122/d9g12/7fffffffffdfdg10/dg12/9fffff7ffffddg33/9ddfffdf7fffd8g10/dg11/dfffffdff",
  "fffdf9g45/df9fffffffffdddfffdcefffdcedffffffff9f3fffffffffdg23/9g25/7effffffffdf7dffff",
  "fbfffeefffdb1g54/6fffffffffddfffdd5dfffffeg21/ddfffff7fffdg11/bg11/dffffffff9fffff9ffb",
  "ffbffdffdg11/bfffffdg14/bg11/9fffffdffffffbbg23/effffefffffffbfffeefffffeeffff7ffffbbf",
  "ffff7g17/3ffffbffffffeffffb3g36/efffffffffef7fffffeg23/7g17/7fffefffffefffffabbg47/6ff",
  "ffe6fffffag10/eeffffffffbff7fffbf3fffffffffbbg123/9g17/bffbffffffffbff3g14/dffbffdg17/",
  "9ff7fffffbffffffff9g111/"]

/-- Packed bitset 30 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask30 : Nat := sunMask% [
  "g122/bg38/7fffff7g35/bg122/dfbbg80/dg13/dfffff9g123/dg37/eeg23/effffffffdg19/eg125/7g6",
  "9/dg17/df7fffffeg11/7g41/deffffdg11/7eg22/dg23/7g59/7g34/bfbg10/bg28/ee7fffffefffffeg1",
  "6/6g12/7fffffbfffeffffbbbfffffeg59/bg11/77g15/bfbg123/bg12/7g35/9g11/dg35/dfffdf7fffdb",
  "g10/dg73/bg15/dfefffdfefffffffffbfbg60/effffffffdg18/bbg54/6g10/dg12/eg22/dfffff7fffdg",
  "62/bg20/bg11/9g12/bbg58/bbg23/3ffffbg11/b3g46/ef7g29/7g21/eg11/bbbg47/6fffff6fffffbg10",
  "/eeffffffffbff7fffbfbfffffffffbbg156/7g41/7fffffbg120/"]

/-- Packed bitset 31 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask31 : Nat := sunMask% [
  "g122/bg78/bfbg64/bg57/dfbbg80/dg19/dg34/eg304/bfbg15/dbg52/dg17/9f3fffffeg11/7g35/eg23",
  "/7g23/eg23/7g15/dg43/7g34/bfbg10/bg30/7g11/effffbg11/6g18/bfffeffffbbffffffeg53/efffff",
  "9g11/77g15/bfbg123/bg12/7g47/dg41/7fffdbg10/dg17/dg55/bg15/deeg17/bg60/eg21/eeffffbbg5",
  "4/7g10/dg12/eg95/bg20/bg24/bbg58/bbg23/bffffbg11/b3g36/eg11/7g51/efffffefffffbbg48/7g3",
  "2/bff7fffbg11/bbg141/bg14/7g17/bg20/9ff7fffffbffffffff9g111/"]

/-- Packed bitset 32 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask32 : Nat := sunMask% [
  "g122/bg18/bg19/7fffff7g33/bfbg58/bfffffbg53/7fffdfbbg26/dffeffffffffbg41/dg13/dfffff9g",
  "34/eg88/dg37/eg24/eg28/efffffeg41/ebg92/dg53/dg17/df7fffffeg11/7g35/cfffff5g17/7g23/dg",
  "23/7g15/dg25/7g17/7g34/bfbg10/bg29/e7g11/eg16/6g12/7fffffbffffffffbbbfffffeg53/7fffffb",
  "g11/77g15/bfbg122/dbg12/7g41/7fffffdg35/dfffff7fffdbg84/9g11/dg21/bfbg60/effffffffdg18",
  "/bbg65/dg12/eg22/dg51/bffbg17/bg20/bg24/bbg28/eg12/eg16/bbg23/3ffffbg11/b3g36/eg11/7g2",
  "9/7g33/bbbg47/7fffff7fffffbg20/bff7g15/bbg156/3g41/7fffffbg120/"]

/-- Packed bitset 33 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask33 : Nat := sunMask% [
  "g111/bg10/bg80/bfffffffffbg112/dfb9g32/dg47/dffdg14/bg125/dg62/eg11/dg16/eg112/9g10/bf",
  "bg23/bg45/dg17/9d3fffffeg11/7g59/7g23/eg118/afbg10/bg23/bffffef7g11/eg16/6g18/3fffefff",
  "fbbbfffffeg35/bg17/eg17/77g15/bfbg123/bg12/7g82/dffffdf7fffd8g10/dg23/dg59/ddffffddeff",
  "ffcedg10/bg60/eg11/dfffffbfffeeffffbbg54/7g23/eg21/dg10/dg11/bg35/dg35/bg11/9g12/bbg88",
  "/bg11/b3g46/ef7g51/efffffefffffabbg47/7fffffeg16/eeffffffffbff7fffbfbfffffffffbbg156/7",
  "g38/9ff7fffffbg120/"]

/-- Packed bitset 34 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask34 : Nat := sunMask% [
  "ffdg17/dg35/dg29/dg17/dg14/bffbg18/bg19/3fffff7g32/bbfbg22/7fffdf3fffdg11/dbg11/bbffff",
  "f9fffff5fffdfdg21/dg13/5fffff7fff8fbfffffbbffdg17/dg11/bg32/affffffffdfdeffafffffffdff",
  "fcf9eg33/eg59/eg25/bff9fffffdffbg32/cfffffag11/effeffffffff9feeffaefag11/effefcfffff3b",
  "ffcfffff9ff3ffffffffdbg11/ae3ffff93ffffffffdfdg27/bbfbffff5fffaf97g16/7g15/dg19/dfffff",
  "dg27/dg17/df5fffffeg11/6g16/eg18/cfffff5effffdg11/6eg22/5fffffffff9fffffff7fff9f7fffff",
  "f7ffffffffdg12/bb3ffffbbffdf7ffffbbg12/bg17/bffff7fffffffffafffffff7fffffbg27/bfa3ffff",
  "aafffffeffag25/e7ffaffbffffffffbfb7ffffaffffffbg11/3g34/5fffffbg11/6g16/afbffff5g117/d",
  "g13/3fffbg24/bffffff9fffff7fff9b9g11/7g23/dfffdf7fffcfffffffbg53/9g23/8fffeaffffffdfff",
  "efefffdfdffffffeffafafffbg11/cffefffffffffeefffffefffeffeg14/effeffffffffdfeefffffefff",
  "fffffdfbfffeg17/dg24/efffffffeg20/effeg14/eefeffffffffdfffff9g17/9ff7ffffffffdg11/bff3",
  "fffffbfffff7fffffbg11/bffffffffbff7g14/dff7ffffbg28/eg11/eag15/ebbg23/2fffebffffff7fff",
  "ff3g12/eg23/efffffffffef7fffffefffff6g17/7g32/afafffffbag40/e6fffff6ffabfbg10/eaffffff",
  "ffbff6ffabfag10/a6g155/7ffffd7g35/7g17/7g108/"]

/-- Packed bitset 35 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask35 : Nat := sunMask% [
  "g20/dg35/dg29/dg17/dg14/bffbg18/bg19/3fffff7g35/bg26/dfffffdg11/dbg28/dg47/9fffffffbbf",
  "fdg17/dg44/bffffffffdg13/dfffdf9g123/9fffffdg41/bg14/effffffff9ffefffffbg11/effffdffff",
  "f7fffdfffffdg11/dg19/d7ffffffffdfdg42/7g16/7g15/dg53/dg17/dfffffffeg11/6g16/eg25/effff",
  "dg11/6eg22/5g117/bfffffff7fffffbg27/bff3ffffaafffffeffbg25/e7g14/bfb7ffffeffffffbg11/b",
  "g52/6g16/bfbffff7g117/dg13/3fffbg24/bffffff9g11/9g11/7g23/dg17/bg53/9g28/bffffffdfffff",
  "ffffdfdffffffeffbfafffbg11/dg19/eg24/effffffffdfeeg14/dfbg21/dg24/efffffffeg74/bg32/bf",
  "ffff7fffffbg11/bffffffffbff7g17/7g88/6g11/7fffff7g36/efffffffffef7fffffefffff6g17/7g41",
  "/eg41/6fffff7ffbffbg11/bffffffffbffffffbfbg11/6g155/7ffffdg36/7g17/7g108/"]

/-- Packed bitset 36 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask36 : Nat := sunMask% [
  "g122/bg18/bg19/7g39/bfbg64/bfffff7g47/7fff8g11/dg17/dg11/bg32/affffffffdfdeg10/dfffcf9",
  "g34/eg88/dg47/eg11/effeffffffffdfeeg22/dfffffffffcg17/dg13/ebffff9fffffffffdfdg35/dg23",
  "/7g15/dg53/dg17/df7fffffeg11/7g35/cfffff5eg16/6eg22/5g23/7ffffff7ffffffffdg12/bg12/7g3",
  "6/bg28/bg29/e7ffffaefffffeg28/e7fffffbffffffffbfbfffffeg18/7g34/7g17/7g16/bfbffff7g117",
  "/dg13/3fffbg37/7fffffdg35/dfffff7fffeg90/bffffffdfffffffffdfdfffffffffafbg35/eg21/effe",
  "ffffffffdfeeg16/bfffeg50/eg50/dfffffbg17/bg65/bg54/eg12/eg41/6ffffbffffff7fffff7g36/eg",
  "11/7fffffefffff7g17/7g32/ag50/6fffff6ffeffbg11/bffffffffbff6g16/ag156/7g41/7g126/"]

/-- Packed bitset 37 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask37 : Nat := sunMask% [
  "g119/bffbg18/bg19/3g38/bbfbg32/dg11/dbg28/dg47/8fffffffbbffdg17/dg44/bffffffffdfdfffaf",
  "ffffffdfffdf9g120/bff9g47/ag11/effeffffffff9fefffaefag11/eg124/7g15/dg25/dg27/dg17/dff",
  "fffffeg47/cfffff5eg16/7g23/5g125/7fffffbg27/bff3ffffaafffffeffbg25/e7fffffbffffffffbfb",
  "7ffffeffffffbg11/7g34/7g17/6g16/afbffff7g117/dg13/3fffbg37/7fffffdg35/dfffffffffefffff",
  "ffbg53/9g27/eaffffffdfffffffffdfdfffffffffafafffbg11/cffeg16/eg24/effffffffdfeefffffeg",
  "10/bfffeg50/eg39/efeg208/6g11/7fffff7g12/eg23/efffffffffef7g11/6g17/7g32/effffffffeg41",
  "/6fffffeffaffbg11/affffffffbfffffeffeg11/6g155/7ffffdg36/7g17/7g108/"]

/-- Packed bitset 38 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask38 : Nat := sunMask% [
  "g122/bg18/bg19/7fffff7g35/bg122/9fbfffffffffdg17/dg11/bg41/dffeg10/dfffdf9g34/eg88/dg4",
  "1/dg20/effffffffdffeg22/eg28/bg11/af3ffffb7g39/bffffff7g23/7g15/dg53/dg17/df7fffffeg54",
  "/effffdg11/6eg22/5g23/7g15/dg12/bf3ffffffffdg38/bffff7fffffffffbg13/bg27/bff3ffffaefff",
  "ffeg28/e7fffffbffffffffbfbfffffag59/bg11/6g16/bfbffff5g117/dg13/3g35/9g11/dg35/dfffdf7",
  "fffdg85/8g11/dfffffefffdfdfffffffffbfbg15/dg44/effffffffdfeeg16/bg54/eg23/eg32/9g41/bf",
  "fbg17/bg20/bg17/dg91/6g11/7fffff7g36/efffffffffef7fffffefffff7g17/7g83/6fffff6fffbfbg1",
  "0/eeffffffffbffffffbfbg10/eg156/7g41/7g126/"]

/-- Packed bitset 39 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask39 : Nat := sunMask% [
  "ffff8bffffffffbf7g29/e6g10/c6g10/4eg14/9ff7fffff3ff9f1fffdffffffbf7ffffffffbbg37/7ffff",
  "f7g35/3fffffffffbfffffff3g35/3g11/7fffff7g17/7g17/7g14/dfb9g10/bg21/9fd9g16/ddg10/ddg1",
  "4/dffdg10/9fffff9g123/dg26/eg10/eefffdg11/cfcfffffcffffffffdffdfffffdffdddffffccg112/9",
  "dfffffffffbb3g21/bf3g11/9g15/df5g15/dg13/dfff991ffffeedg34/7ffffeeg11/d4g16/7eg22/4fff",
  "fefffff8f9fffffffff9g24/b9fffeg11/dadfffffffffceffffdg12/bdfffffffffebffffeefffd9f7fff",
  "ffffff9bg21/9f1ffffff7fffffefffffeg16/6g18/3fffdffffbbbfffffa3g34/1g16/dag10/c4fffffeg",
  "12/7fff9fbffff1ffff9g113/b3g11/7g23/1g11/9fffff9g11/7fffff7g22/d9fffdf7fffdcg10/ddg22/",
  "dfbfffffeg10/deg10/ceg22/dffffddffffdfaffffcedfffffffffbbg36/dfffdfdfffffffffdfdfffdec",
  "g11/dfff9f9ffffaffff9bg16/dg31/6ffffb6g14/dd5efffd74g15/df5fffd1fffbf3fffdf7fffffffff9",
  "b3g23/7ffffff7ff9fbdffffb7g10/7dfffffdffffffff9f3ffffbf7g16/bbg35/bg46/7g11/3fffff7g46",
  "/ef6g11/7g11/efffff7g21/eg11/aa3g35/6ffffffffbff6ffffa6g16/eeffffffffbff7fffbfbffbffff",
  "ffbbg112/d93g41/7ffdfd5ffffbdfffffffffddg15/9ff5fffdf9ffff1ffffd1g109/"]

/-- Packed bitset 40 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask40 : Nat := sunMask% [
  "ffffeg11/7g42/eg10/5eg14/dffffffff7ffdf5fffdffffffbg10/bg38/7fffff7g35/7g53/7g11/7g23/",
  "7g17/7g14/dg35/9ffdg17/dg11/dg14/dffdg140/dg38/eg15/cfcfffffcg20/dddffffddg147/bg29/dg",
  "17/dg17/b9g61/4g17/eg33/ag36/bg34/dg12/bg10/eg10/dbg12/bg21/bf3g18/eg16/6g18/7ffffffff",
  "bbbg41/5g29/5g18/7g10/5ffffdg114/bg11/7g23/3g29/7fffff7g22/ddfffff7fffdeg10/dg25/bg28/",
  "eg36/bffffeeg64/dfdfffdfdg27/dbg54/eg17/efffdfcg22/dfffbfbfffff7fffffffffbf3g23/7g29/7",
  "ffffffdffffffffbf7g23/bg95/7fffff7g60/7g11/eg27/eg61/7fffff7g206/dffffffffdg26/9ffdg15",
  "/dg110/"]

/-- Packed bitset 41 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask41 : Nat := sunMask% [
  "g111/bg10/bbg79/bfffffffffbg112/dff9g32/dg20/dg11/dg14/dffdg140/dg54/dfdfffffcffffffff",
  "dffdg129/9g11/b3g23/bg27/df7g15/dg17/993g46/eg173/bf7fffffffffbbg23/bffffff7g11/eg16/6",
  "g18/3ffffffffbbbffffff7g34/bg17/bg10/d7g18/7fff9fbfffffffff9g113/bg12/7g23/bg17/bg40/d",
  "ffffdf7fffdeg10/ddg22/dg54/dffffdfffffdffffffcedg10/bg42/dg15/decg15/df9ffffeffff9bg16",
  "/dg31/7fffff7g14/dd7ffffdfcg17/dg14/df7fffffffffbf3g33/bfffffffbg11/7dfffffdffffffffbf",
  "3g23/bg36/bg64/7g46/ef7g51/eg11/ef7g47/7fffff6g16/eeg11/7g212/9ffffffffbg10/7g109/"]

/-- Packed bitset 42 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask42 : Nat := sunMask% [
  "g111/bg10/bg38/7fffff7g35/3g122/dfbg65/dg15/dg13/dfffff9g123/dg37/eeg15/dfffffffefffff",
  "fffdg18/dcg123/bf3g35/9g15/df5g15/dg17/9d1fffffeg54/eg16/7eg22/dg82/dg35/bg12/bg36/eff",
  "fffeg16/6g18/3ffffffffbbbfffffag65/5fffffeg12/7fffbfbffffdg118/bg12/7g35/9g23/7g22/ddf",
  "ffdf7fffdeg10/dg84/dffffdfeffffeeg11/bg58/dfeg17/bfffffffff9bg54/eg14/dddffffdfeg22/df",
  "ffffffffdg11/bg35/dg35/bg25/bg162/7g39/eg11/aag48/6fffff6g16/eeffffffffbff7fffbfbfffff",
  "ffffbbg195/9ff7fffffbffffdg115/"]

/-- Packed bitset 43 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask43 : Nat := sunMask% [
  "ffffeg11/7g53/7g15/dff7fffff7ffdfffffdg17/bbg79/bg17/3g35/7g11/7g23/7g17/7g14/dffbg32/",
  "dg47/dg143/dg38/efffdg11/dfdfffffcg17/dffdddg118/bg11/bg52/dg17/dg17/b9fffffeg73/eg141",
  "/bf7fffffffffbbg23/3g35/6g27/bbbffffff7g34/5g29/dg18/7fffdg11/dg113/b3g11/7g23/1g29/7g",
  "28/d9fffffffffdeg10/ddg22/dg30/dg23/dffffdg12/eedfffffffffbg53/dfdg21/df9ffffaffff9bg1",
  "6/dg37/6g14/dd5fffff7eg15/df5ffff9g11/7fffffffff9b3g23/7fffffffffbfffffffbg11/7ffffffd",
  "ffffffffbf7g23/bbg35/bg165/eg13/7g35/7g11/7g166/dbg64/dg15/9ffffffffbffffdfffffdg109/"]

/-- Packed bitset 44 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask44 : Nat := sunMask% [
  "f42f4ffc4f42ff0f42ff9b47fc0f42f40a72ff1b77f40af3fefe46f44ef6fc2efbfffffff6aa62f40b4fff",
  "1b57f50a42fd4b42fc1f42f43f4ffcdbcafc9fcaf51f53fffffff41362ff3b73f4d3f2fff76ff457f6f417",
  "4bfffffff6f362f41343f45fc6ff1343f45746fffffffeaffffdfffefc8ffafc9bfbfc8ffafc8bfbfffbfb",
  "fc8ffafdfffafeeffefdcg11/abfafc8bfbfc8bfffd9ffaffdbfbfffffaffaf8ffcea8bfcaf9bfebb8bfda",
  "ffbfcaaafffbf9bfcfbfffcfe8g10/eabfffffffeaaebfcab8bfceecffdfa9bfceb8bfcef8bg109/cafaff",
  "ecaaafc8faafc9baffd9fbbffffffff9bbbg13/ceefefeaeabfffffffeaafafffffffc8eaefd8eaafccffa",
  "fc8faaf42f0ffc4646f40f02f417f3f51f1ffd1733ff9f9bfc0ef2fcf612fffffff5179bfffffff6266ff4",
  "f723f40602f50602f55793f40f02f6ff0ffc430af40f02f43303fffffff40322ff3f13f403f2fdf7f2fccf",
  "fff6af3bfffffff623f2f5f303fc8302fd0702fc4306f40f06f46ffffc4647f66f6ff45747fc474ff466f6",
  "ff7777fccefefcffcff446fef5fe4ffffffff66666f5f757f757d7fffffff66766fccfceg110/2fffff731",
  "3f62f12f633f3ffffffff3333ff3393ff2ff2fefe02f666f6f6261bg13/62303f62203f72202feebabf62f",
  "82f6ff2ffef2f3feff2ff6f323f6ff23f6f623fff333fffff3fef623f6f6f7fff66bfffffff6ff6ffef3a3",
  "f7f323fff263fff777f6ff23f42f8ffe62a2f40f82f41383f40782f502eaff1393f502f3fcf692f757f7fe",
  "66cfffffffff32e2f40383fd9b9bff4283f44382f40f82fdff9fff7bb3f51f17f51b53fd9f9bf51b33ffff",
  "57fd1bfbfdff13f75ff7ff3f1bffffffff3b73fffffff51bf3f5ff33ff5f13fffffffcef8ffccfafffffff",
  "f4f70ff4ef0g10/3bg14/ccffff4c70ffffffff6f36ff4c31ff4f60ff7e22ff4cf0ff4cf0ff62f0ffe42f2",
  "f60f0af63307f7f702f60222ff13f3fffffffef66ff757f7fff60bfffffff6f26af60307f70222f74f02f7",
  "5313f64f02feeffffccefefccffffcdg10/ccefeffdffffecefffefefefccffeg13/eeefefccffffefefef",
  "dcefefddffffffffefcff0ffcc202f68f02f49303f48f02f68a22ff9313f482f2fcfe9af4d6f6f6fe2bfff",
  "ffff6a262fc830ff6a223fd8a8af4c302f48f02f66feffe6f62fffffff73f73fe2f62f72f62ffbf73f62ff",
  "2feff66fffffff62feffffffff66fe2f62f63f62f62f72f62f66f66f73f73f4af1ffcc60af4cf4ff49707f",
  "487f2f4fe2aff9713f4f6f2fcf602f4c6f6f4868bfffffff6ef73f48703fc8e8ff78603ffc706f4af12f76",
  "f7fffffffffafbaf7f333ffafbafffabfff3333fffffffff676f766f7f736fbffffffffaafaf72333ff333",
  "fff23b2f76332f72f32f42f0ffc438ff50f0ff41b1ff4074ff4f3ffff131ffc23fffdf74ffcf7fff4871ff",
  "ffffff6236ff4475ff4674ff70b0ffccf8ff40f0fffffeffff66ff5ff66f5f76ffff746f5f666fff777f5f",
  "ef6fffeceg19/7f766fff747f7f646f5f746fdf777f7fff7fc2f0ffd5313fe0f42fcf303fd3713fc0233ff",
  "1313fc46f6fff713fc46f6fc060ffffffffe6e66fc8b9bfc064afd0206fec30afc8f8a"]

/-- Packed bitset 45 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask45 : Nat := sunMask% [
  "f42f4ffc4f42ff0f42ff1b47f40f42f40a72ff1b77f40af3fefe46f44ef6f42efbfffffff62a62f40b4fff",
  "1b57f50a42f54b42f41f42f43f4ffcdbcafc9fcaf51f53fffffff41362ff3373f413f2fff76ff457f6f417",
  "4bfffffff6f362f41343f45746ff1343f45746fffffffeaffffdfffefc8ffafc9bfbfc8ffafc8bfbfffbfb",
  "fc8ffafdfffafeeffefdcg11/abfafc8bfbfc8bfffd9bfaffdbfbfffffaffaf8ffcea8bfcaf9bfebb8bfda",
  "ffbfcaaafffbb9bfcfbfffcfe8g10/eabfffffffeaaebfcab8bfceecffdfa9bfceb8bfcaf8bg109/cafaff",
  "ecaaafc8faafc9baffd9fbbffffffff9bbbg13/ceefefeaeabfffffffeaafafffffffc8aaefd8aaafccffa",
  "fc8faaf42f0ffc4646f40f02f417f3f51f1ff51733ff9f9bf406f2fcf612fffffff5171bfffffff6266ff4",
  "f723f40602f50602f55713f40f02f6ff0ffc4302f40f02f43303fffffff40322ff3f13f403f2fdf7f2fccf",
  "fff62f3bfffffff623f2f5f303f40302f50302f44306f40f06f46ffffc4647f66f6ff45747f4474ff466f6",
  "ff7777fccefefcffcff446f6f5f64ffffffff66666f5f757f75757fffffff66766fccfceg110/2fffff731",
  "3f62f12f633f3fffffff73333ff3313ff2ff2fef602f666f6f6261bg13/62303f62203f72202feebabf62f",
  "02f6ff2ffef2f3f6ff2ff6f323f6ff23f6f223fff333fffff3fef623f6f6f7fff66bfffffff6ff6ff6f323",
  "f7f323fff263fff777f6ff23f42f8ffe62a2f40f82f41383f40782f502e2ff1393f502f3fcf692f757f7f6",
  "66cfffffffff32e2f40383fd9b9bff0283f44382f40f82fdbf9fff7b33f51f17f51b13fd9f9bf51b33fffb",
  "57f51bf3fdff13f75ff7ff3f1bfffffff73b73fffffff51bf3f5ff33ff5b13fffffffcef8ffccfafffffff",
  "f4f30ff4ef0g10/33g14/ccffff4c70ffffffff6f36ff4c31ff4f20ff7e22ff4cf0ff4cf0ff62f0ffe42f2",
  "f60f02f63307f7f702f60222ff13f3fffffffef66ff757f7fff60bfffffff6f262f60307f70222f70f02f7",
  "5313f60f02feeffffccefefccffffcdg10/ccefeffdffffecefffefefefccffeg13/eeefefccffffefefef",
  "dcefefddffffffffef4ff0ffcc202f68f02f49303f48702f68222ff9313f482f2fcfe9af4d6f6f6b62bfff",
  "ffff6a262f4830ff6a223fd8a8af4c302f48f02f62f6ffe6f62fffffff73f73f62f62f72f62ff3f73f62ff",
  "2feff66fffffff62f6ffffffff62f62f62f63f62f62f72f62f66f66f73f73f4af1ffcc602f4cf4ff49707f",
  "487f2f4f622ff9713f4f6f2fcf602f4c6f6f4860bfffffff6af73f48703fc8e8ff78603ffc706f4af12f76",
  "f7fffffffffafbaf7f333ffafbafffabfff3333fffffffff676f766f7f736fbffffffffaafaf72333f7333",
  "ff72332f76332f72f32f42f0ffc430ff50f0ff4131ff4070ff4f3ffff131ff423fffdf74ff4f7fff4071ff",
  "ffffff6236ff4475ff4674ff7030ffccb8ff40f0fffffeffff66ff5ff66f5f76ffff746f5f666fff777f5f",
  "6f6fffeceg19/7f766fff747f7f646f5f746f5f777f7fff7fc2f0ffd5313fe0f02fcf303fd3713fc0233ff",
  "1313fc46f6fff713fc46f6fc060ffffffffe6666fc8b9bfc0242fd0206fe4302fc8f8a"]

/-- Packed bitset 46 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask46 : Nat := sunMask% [
  "g10/d7ff7fe6ffdfefffffdfffdg18/ec6ffffffff7g17/7fdfffffffffdeg12/c6g14/9feg15/9g18/7g1",
  "0/17dg15/b757ffffceff57fffff74g27/dg11/9bg28/dg17/bg18/bg16/efeg15/eg61/dg11/cfffffdg1",
  "17/caafff9ffeff9fafff9g35/bfbg22/eefffeefffffffeffdffeg116/c76fff5f77ff7fefffffffffdg4",
  "8/77ffff74fff67ffffff4fff5ff6fffffffffecfffff6fffff6fffff4g23/dg11/dg17/dfffffd7ffffff",
  "fff76g123/73bfff7fffff77g29/eefffffffff37bg15/77fffff6efff66ffffffafff7g12/3f7ffffffff",
  "f7bfffffe7ffffbg16/7f7g27/3bfffffa7fff7fffff7f7g14/62g10/77afff6feffffbg17/6g11/7g17/3",
  "bffffbbg10/befff7fefffffffff7bbfffffffff1f7fffffdffffbbg27/bfdg22/bg12/1g15/cfag10/7af",
  "ffff4g35/bg16/31ffff6ffffe6ffffff4fffdg11/d6f7ffbfffffbfffffff46ffdg18/6eg11/9g22/eeef",
  "fcffffff7g16/deffffdfffffdg30/efeg33/effffcg23/ef2fffffffff9f3fffffffff9fbg17/deg26/bf",
  "1ffffff7ffcfffffff46ffdff6ffffffff6fe7ffffffff7f7fff6f76g22/eg27/7f7fffff6g11/6fff7ff7",
  "ffffffffcfffffdfffffdfffffcg35/dg29/dg29/bfbffff7ffffbg26/7ffffffff3g17/33fffff33fff7f",
  "fffff777ff7ff7g117/67fffff6g11/ceg21/eceg28/57fff646g10/7ffffff7g108/"]

/-- Packed bitset 47 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask47 : Nat := sunMask% [
  "g10/dffffffeffffefffffdg22/ec6ffffffff7g19/dg23/deg14/9g36/7g10/bfdg16/757ffffffff57ff",
  "ffff6g106/bg16/efeg15/eg197/dfffffdg11/dg197/ef7g71/7fffff7fffefffffff7ffffff6ffffffff",
  "fecg17/4g23/dg29/dg16/76g123/7bbg40/eg28/77fffff6efff67ffffffag16/bf7g17/7g21/7f7g27/7",
  "g11/7fffffff7g123/bg52/bg53/dg19/5g53/7ffff7fffff7g10/dg11/deg18/cg22/eeg11/9g22/eeeg6",
  "9/efeg38/eg25/bg41/dg29/dffffff7ffdffffffff7ffdff7ffffffffeff7g17/7g77/7ffffffffcfffff",
  "dg11/dg35/dg29/dg29/bffffff7g31/7ffffffff3g17/77g10/7ffffff777g123/eg41/eg31/7fff6feg1",
  "7/7g108/"]

/-- Packed bitset 48 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask48 : Nat := sunMask% [
  "g11/7fffff7g35/eg53/eg14/bg47/b7g17/777g16/7g27/dg78/bg18/eg214/aafff9fffff9g41/bfbg22",
  "/eefffeeg10/dffeg200/efffffff7fffdff6fffffffffeffffff6g35/dg11/dg23/d7fffffffff77g124/",
  "bbg41/efffffffffb7g23/6efffeg24/bf7g41/7g34/b7fffffffff7g71/7g54/bfffffffffbg41/bfdg35",
  "/7g17/ag53/bg17/5fffffffffeeffffff7fffdg12/effffbfffffbg31/eg11/9g22/eeeffcg24/effffdf",
  "ffffdg32/eg38/cg133/e7g70/7fffff6g11/7ffffff7g122/bfbg36/7ffffffffbg18/7fffff73g18/7g1",
  "24/6g35/ceg28/57fff746g17/7g108/"]

/-- Packed bitset 49 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask49 : Nat := sunMask% [
  "g10/d7fffffeffffeg29/ceffffffff7g17/7fdg23/ceg14/dg17/dg18/7g10/37g17/7d7ffffffff7g47/",
  "dbg65/bg18/eg15/eg61/dg135/dbffffdfffff9g41/bfbg39/dg199/dfffeg14/6fffffffffeg12/effff",
  "feg23/dg35/d7fffffffff7g124/73bfffffffff7g31/efffffffff37bg22/6efff67ffffffbg16/bf7g17",
  "/7g21/7f7g35/7fff7fffffff7g147/bg82/dg13/efffffeg52/7dffff6ffffe6g10/dg11/deg10/bfffff",
  "ffefffdg18/eeg11/9g22/eeeffcg24/eg41/efeg33/effffeg131/6ff7ffffffff7ffffffff7g50/7g23/",
  "7ff7g161/7ffffffff3g17/77g22/7ff7g117/6g18/eg22/ecg29/d7fff6c6g17/7g108/"]

/-- Packed bitset 50 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask50 : Nat := sunMask% [
  "g10/dg17/dg23/ceffffffff7g19/dg23/deg14/bg47/37g16/bfffffffeeg10/7g27/dg59/bg18/bg18/e",
  "g77/dg11/dg129/dfffffdg212/7ff7g66/7g16/7ff6g10/eg17/cg23/dg11/dg17/dfffffdg10/77g124/",
  "bbg51/77g16/77fffff7eg28/bf7g16/eg24/7g27/bffffffeg28/ag18/eg34/7g35/bffffffeg21/1g41/",
  "bg73/5g53/5ffff7g12/5fffdg12/ef7ffffffffbfffffffceg22/eg11/9g22/eeeffdg24/effffdfffffd",
  "g32/eg38/dg25/bfffffffffbg31/dg27/bf5ffffff7ffdfffffff57fffff7g11/7ffffffff7fffff7ff6g",
  "50/7g23/7ff7g14/dg11/dg35/dg29/dg29/bg38/7ffffffff3g17/33fffff77g10/777g143/eg53/7fff6",
  "feg17/7g108/"]

/-- Packed bitset 51 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask51 : Nat := sunMask% [
  "g11/6ffefffffdg11/cffeg11/7ffffffffdff6ffeg11/eg11/dff7g14/dffeg11/bffbg18/bg25/7ffbff",
  "bg23/7ffbbfbg14/bg11/bfffff9g11/dbg10/bg17/dg55/eg22/bag10/bg29/eebg10/cffffefbffffdff",
  "fff8g111/afefffffaaff9fbfff9g41/afbfffffffffeefaffffffff9fafffaefaffffffff9ffeg122/df7",
  "g15/dg53/dg17/dg14/7ffff6fffffdg10/eg18/cffffffeffffdg10/e66g10/d7g10/7g117/bfffffff77",
  "ffffbfffbffbfffffffffbbfffffffffbff3ffffaafffffeffbffbg22/e7ffbg11/bfb7ffffeffffff3g64",
  "/6g11/bbfffafbffff7fffff2fffffdffffff6ffefefffffd7ffffffffceeg12/7ffffd6ffdfffffeg12/e",
  "eg15/efffffffdg17/bfffff3fffbf5g22/bffffff9fffffffffbf9g11/7g23/5fffffffffefffffffag11",
  "/5g33/cfffffff9g11/eg15/eaffffff5g11/dffffffaffafafffbg11/cfaeg16/eg24/affffffffdfeeff",
  "effaffffffffdfbfffeg11/cfffffdg24/efffffffeg38/eefeg23/7g11/7g35/7g29/7g17/7ffefefffff",
  "e2g23/eg11/7fffff7ffffffffag23/bf63fffffaffff7fffbf77ffffdg11/6fffff5g10/eeg10/ef7ffff",
  "c7fffff7g16/77g10/dg11/5ffffff7ffeg20/3g29/6ffeff7ffbffbg11/affffffffbfffffabfafffffff",
  "fbfb6g45/bg47/bg30/7fffff7g24/7ffffdg35/57g17/7ffefcfffff3bffcf6g15/cabg10/ef7fffff3ff",
  "cff6g16/77ffffffffdf6affeefeffff5fffffff"]

/-- Packed bitset 52 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask52 : Nat := sunMask% [
  "g11/6g20/effeg38/eg14/7g17/eg14/bg47/bg59/bfffffdg11/dbg10/bg17/dg133/dg11/dfffff9g123",
  "/9fffff9g41/bfbfffffffffeeg12/bfffeeg13/eg140/dg71/dg14/7ffff6g35/cg23/7g11/d7g10/7g12",
  "5/77g35/7ffffeeffffffffbg25/eg15/bfb7g11/7g76/bg11/7fffff2g24/7ffffffffceg13/7ffffdg39",
  "/efffffffdg17/bfffffffffbg41/bf9g11/7g23/5g17/ag53/9g11/eg15/eeffffff5g18/effbfafffbg1",
  "1/cffeg16/eg35/eeffeg11/dfbg15/dfffffdg24/efffffffeg38/eg133/e6g23/eg11/7fffff7g34/67g",
  "10/7fffbff7g131/7g29/7ffffffffbg41/bff7g45/bg109/7ffffdg35/d7g17/7g10/bfffdfeg15/cag11",
  "/eg47/effffffdfffffff"]

/-- Packed bitset 53 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask53 : Nat := sunMask% [
  "g119/bffbg77/bbg16/bg17/9g11/dbg10/bg17/dg133/dg11/dfffff9g111/bffffffffbff9fffffbg41/",
  "ag11/effaffffffff9fffffbffbg11/eg124/7g15/dg53/dg17/dg14/7g10/dg29/cffffffeg16/7g23/7g",
  "125/77ffffbg27/bff3ffffaafffffeffbg25/efffbg11/bfb7ffffeffffffbg64/6g16/afbffff7g125/b",
  "fffff3fffbf5g41/dg35/5fffffffffefffffffbg11/dg33/dfffffff9g27/eaffffffdg11/dfffffffffa",
  "fafffbg11/cffeg16/eg24/effffffffdfeeffeg11/dfbfffeg11/cg30/efffffffeg38/eefeg122/efeff",
  "ffff2g35/7fffff7ffffffffeg25/67fffffaffff7fffff77g45/ef7g11/7g17/7g32/eg50/6ffffffffbf",
  "fbg11/affffffffbfffffabfag10/b6g130/7g24/7ffffdg36/7g17/7g108/"]

/-- Packed bitset 54 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask54 : Nat := sunMask% [
  "g11/eg47/eg47/eg11/bffbg74/7g32/bfffffdg11/dg11/bg17/dg79/bg10/bg42/dffffeffffffdfffff",
  "9g120/aff9fffff9g41/eg11/effbg10/ag15/9ffeg140/dg71/dg14/7g10/dg29/cffffffeg16/7g11/dg",
  "11/7g125/77ffffbg35/eaffffffffbffbg22/eg15/bfb7g11/bg81/effffff7g29/dg10/eg13/7ffffdff",
  "fdg35/eg25/bfffff3fffbf5g29/dfffffffffbf9g35/5g17/bg11/dg33/dfffffffdg27/eeffffffdg21/",
  "bfafffbg11/dfbg17/eg35/eeffeg11/dfbg15/dg30/efffffffeg38/eeg133/2g23/eg11/7fffff7fffff",
  "fffag25/63g10/7fffbf77g16/efffffdg65/dg72/7ffffffffbffbg11/bg26/bfb7g45/bg109/7ffffdg3",
  "5/d7g17/7g10/7fffff6g15/efbg12/7fffff3g22/77g22/7fffffff"]

/-- Packed bitset 55 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask55 : Nat := sunMask% [
  "g14/efffffdg38/effeg11/eg11/dg17/dffeg14/bg18/bg25/7g62/bfffff9g11/dbg10/bg17/dg133/dg",
  "11/dfffff9g111/bg11/9fffffdg41/eg11/effeffffffff9fffffeeg13/eg124/7g15/dg53/dg17/dg14/",
  "7ffff6g16/eg18/cffffffeffffdg11/6g23/7g117/bfffffff77ffffbg30/7ffffaefffffeffbg25/e7g1",
  "4/bfb7ffffeg71/6g16/effffff7g125/bfffffffffbg24/bffffff9fffffffffbf9g11/7g23/5ffffffff",
  "fefffffffbg45/efffffff9g27/eeffffffdg11/dffffffeffafafffbg11/cffeg16/eg24/effffffffdfe",
  "eg14/dfbfffeg11/cfffffdg24/efffffffeg38/eg38/7g35/7g29/7g17/7ffefeffffff6g35/7fffff7ff",
  "ffffffeg25/67g10/7ffffff7g45/ef7fffff7fffff7g17/7g83/6fffff7ffbg14/effffffffbfffffeg11",
  "/bff6g155/7ffffdg36/7g17/7ffffdfffff7fffdf7g30/7fffff7fffff7g16/77ffffffffdg21/"]

/-- Packed bitset 56 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask56 : Nat := sunMask% [
  "g11/7ff7ff7ffffffff6fffffeffefffff7ff6ffffffffeg20/efffff7ffffffff7g11/6fffffeg14/9g47",
  "/bg12/77fff7757ffffdg10/77g21/bg17/dbg10/bg17/dg24/bffffdffffffbg17/eefffbfbfffffdfffe",
  "ffffffbbfffffbffffbg29/eefffffdffffecffffeffffffbfffffcg117/eaefff9fffff9fbg39/bfbffff",
  "fffffag12/eefffceg10/dffeg140/cffeffffffffeffefffff6g20/eff7fffff7fffff6ffeg11/dff6fff",
  "ffffff6f7ffff6fffffdffff7g12/77g10/dg22/77g11/d7fffffffff776g122/73b7fffff6g23/7g10/quadGeo2R08NegX_c6",
  "ffffffffbfdg22/e47ffeffffffbbfff7fd7fffffffff2f7g16/67g11/7fffff7fffff7g33/3b7ffffffff",
  "f777ffff67g22/9fffcfeffffeefffffb7fff7f7ffffdg11/dg16/7d7ffffffffcefffffffeff5fc6fffff",
  "fff7fbfffff3fff3f5fffdfffffdfffffff7g11/dfffffffffbfdfffffffff3f7g23/3g17/bg11/9fffff6",
  "g11/bg21/dfdg10/76ffff75fffffffffeeg22/eaffffbfffffbfffffffefffdbbg17/eg11/9g11/eg10/e",
  "eeffcffffffbffffdfdfffffffffeeffffdfffffdg14/efffffffffefffffffeg33/effffceg130/6fe7g1",
  "4/6f77ffeffeffff7fff2ff6g26/7ff7ff7f77ffff6eg10/76ff7ff7g16/eg17/eg53/dg33/bfbfffffbg1",
  "7/3g12/7ffffffffbg11/bfffff7777ffff3g15/7ff7ffffffffe3ffff9fffff9ffffff7g16/a3g16/9g11",
  "/affffff7fffff7g16/dg12/6eg17/e7fffeeefffffffffef7ffffceg27/7d7fff7c6g17/7g10/bg21/cfb",
  "fffffbfffeffeg53/effdfff"]

/-- Packed bitset 57 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask57 : Nat := sunMask% [
  "g11/7fffff7g35/eg47/6fffffeg14/dg47/bg36/7g40/dbg53/bg11/bg17/eeg76/ecffffeg130/eaefff",
  "dfffffbg41/bfbg22/eefffeeg10/dffeg140/dg59/eg11/dff6fffffffffeg42/dg35/d7fffffffff7g12",
  "4/73bg41/efffffffffbg24/eefffeffffffbbfff7g12/2f7g17/7g23/7g33/7b7fffffffff7f7g124/bg4",
  "1/dg11/dg35/bg17/bg11/bfffffeg33/dfdg27/eeg22/eag10/bfffffffefffdbg18/eg11/9g22/eeeffc",
  "ffffffbg17/eg43/eg33/effffeg131/6fe7g17/7g59/eg14/7ff7g161/7ffffffffbg25/bg15/7g120/6g",
  "18/eg23/eeg33/7c6g17/7g108/"]

/-- Packed bitset 58 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask58 : Nat := sunMask% [
  "g32/effeg38/eg32/eg62/bg13/7g23/7g39/dg11/bg17/dg54/eeg23/bg10/bg29/eeg10/ecffffeg12/c",
  "g117/eeefffdfffffdg53/eg12/eeg15/dffeg140/cg59/eg11/dg12/ef7g10/dg29/dg23/7g11/dg11/7g",
  "167/eeffffffffbg24/eeg18/7fffffffffef7g88/7fffff6g23/dg24/7ffffdg11/dg53/bfffff3fffff5",
  "g29/dg11/dg35/7g17/bg11/dg39/dfdg11/eg15/eeg22/eeg10/bg11/dfbg17/eg11/9g22/eeeffeg11/d",
  "g17/dfffffdg24/efffffffeg38/eeg130/efe7g23/effffffffbff7g40/6g11/7ffffff7g16/eg17/eg53",
  "/dg35/bg36/7ffffffffbg25/bg64/bg109/7g40/d7g17/7g10/bg21/efbg73/"]

/-- Packed bitset 59 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask59 : Nat := sunMask% [
  "g74/eg32/eg14/dg47/bg13/7g63/dg11/bg42/bg11/bg17/eeg64/eeg10/ecffffeg12/eg118/eefffdg7",
  "2/eeffffeg10/dffeg140/dg14/eg26/eg14/6ffeg11/dff6fffffffffeg42/dg23/7g11/dg179/effffff",
  "fffbg24/eeg10/bbg16/ef7g35/7fffff7g33/bb7g16/eg48/7ffffdg11/dg53/bfffffbg35/dg11/dg35/",
  "bg17/bg11/bg39/dfdg11/6g15/eeg22/eeg10/bg11/dg19/eg11/9g11/eg10/efeffeffffffbg61/eg38/",
  "eeg130/efe7g76/7g18/7g16/eg244/bg107/ef7ffffeeg34/c6g17/7g108/"]

/-- Packed bitset 60 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask60 : Nat := sunMask% [
  "g11/7g62/eg26/6fffffeg14/9g47/bg13/7g11/dg11/7g39/dbg28/dg36/bg17/eeg64/eeg10/ecffffeg",
  "12/cg117/eeefff9fffff9g41/bfbfffffffffeg12/eefffeeg10/dffeg140/dg59/eg11/dg12/effffff6",
  "g35/dg23/7g11/d7g10/7g125/b7g40/eeffffffffbg24/eeg18/7fffffffffef7g41/7g34/b7g16/eg53/",
  "dg11/dg53/bfffffffffbf7g29/dfffffffffbfdg11/7g23/7g17/bg51/dfdg11/eg15/eeg22/eeffffbff",
  "fffbg11/dbbg17/eg11/9g22/eeeffeffffffbffffdg17/dfffffdg32/eg38/eg131/efe7g76/6g11/7fff",
  "fff7g122/bfbg36/7ffffffffbg25/bg18/7g160/dg35/d7g17/7g108/"]

/-- Packed bitset 61 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask61 : Nat := sunMask% [
  "f6ff6fffff46ffff67ffdg31/4efefffefdg11/6ff67f7ff5fffff7ff7ff66fddff7fcffceffbffffffbfe",
  "febfffffbff7g31/6f7f6f7b7fffffffff6f3f6ffbffffffffefffff7fef7f6g19/d9fffffdg28/dg11/dd",
  "g12/bffffbbffffdffffddfffffdbg10/bfefffffafffbf9g47/bg11/efffff9fffffeffdffdffdffdffdf",
  "f8g111/bfeffffbbfff9ffefc9bg33/efffffebfbffffffffefafeffffffff9ebffffeeefcfffefefffef6",
  "bg11/dffffcdg28/cg11/59g10/6fffff7fffff7bffffddffffddfffffbg13/eff5df7ffcg29/dfffffeff",
  "fff7g17/7f77fffdfeffddffffdd7fff6df6g10/e67ffff6fffdff7g28/dffff6feffffdg10/66efff75ff",
  "fd7d7fffffffff776g116/bffffffb37ffff9ffffff7g28/46fff6feffb7dg15/b337fff647fffe47fffff",
  "fffbf86f6ff6ffffbf7fffffffefbf7g28/77f6feg15/6ff6fffffb7f7ff27g10/7fffff3ff6fffffffaff",
  "fdffag44/ef7dg28/ecffdf3dffeff8g11/b7ffffffffbbf7g28/77f7fff7ffbf9g11/7ffffffff7bff7f5",
  "ff77ffdf57fffffffeffffffffaffffffffcg35/efffff4df9ffffffff6f36fffff1ffff65ff7fe7ffdff5",
  "ff4df0ff7fffffffef6f69f8fffbff7g25/effeff7fff7ffffbffffffff6fefef7ffd7f79ea6f7dfc6ffdf",
  "dff6df97fffffffffefefcdffffcdg28/efffefffffeg31/ddffefddg13/7fffff1ff7ff17ffbff7g25/df",
  "fdff7fff7f7g11/7ffffffbffff7bff7fddfdffddff7f5fff7f6ffefffff66g37/eff66fffffff6g11/eff",
  "eff7ff7ff7ff67f7ff66ffff7ff7fff7f6fffffffefef4fffffcbg28/cfff6f6f6f6f4b7g13/7f7b7f7fff",
  "efff7fff7fff7f6f4bff7f7ff7g16/bf7g28/76f7f6f7f7b7g11/bfef7b3f7ffb73ffffffefffff6ffbf76",
  "febfeffffffffd9ffffc9bg30/cffefffffd9f9ffffffffeffefffffdfffffcfffffcfffdfdffc9f8g14/d",
  "fff7fdg32/dg28/7d7f7f7d7f5ffd7fffff7f7fff7ffff6ffffb17ffdf46g34/77fef6f6fcd79ffffffffe",
  "fe66fffb9fffd6fefdde46ffd7fefcdfae"]

/-- Packed bitset 62 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask62 : Nat := sunMask% [
  "g52/eefffffffdg15/7g16/effffffffcfffeg13/ebg47/b7fffffffffef7f6ffbg16/eg30/dg28/dg30/b",
  "g10/dfffffffbg84/eg14/dffdffdffdffdg126/dffefcdg52/efefeg15/eeffcfffeg127/ddffffcg77/d",
  "fffffedg13/7g12/7g28/dg11/dg10/66effff5g16/77g124/bb7g11/7g29/effffffffb7g42/e7fffffff",
  "ffbf7fffffffefff7g93/affffffag46/7g35/3ffffffeg11/b7ffffffffbff7g38/bf9g11/7g14/dfffff",
  "fff57g25/dg55/77fffff5g14/dff5ffddg12/ef7ffffffffbg28/effeg11/bffffffffefefeg14/dfdfff",
  "ffffffdfd7fffffffffefffcfffffcdg28/efffeg37/ddg25/bfffffffffbff7g25/dffdg27/bg10/ddfdf",
  "fdfff7fdfff7g10/77g37/effe6g19/effefffff7g17/7ffffff7g77/7g23/7fffff7g23/7g29/7fffffff",
  "fb7g16/b3f7g17/7g133/dg63/7fffffffdg15/7fffffffffbbfffffeeg46/bg16/bg26/"]

/-- Packed bitset 63 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask63 : Nat := sunMask% [
  "g20/dg38/eg35/efffff7fffffeg14/bg44/7g62/dfffffdg41/dg23/dg31/bfffbfbg83/dfffff9g111/b",
  "fefffffffff9fffffdg56/effffffffdffffffefeg11/eg14/dfffffdg41/dg59/df7g69/dg17/df7g11/6",
  "7ffff6g35/dffffffeffffdg11/6eg10/d7g10/77g116/bfffffff37ffffbg35/eefffffeffbg25/67g14/",
  "bfb7ffffeffffff7g64/6g11/eg11/7fffff7g119/bfffffffffbg41/bf9g11/7g23/5g17/ag53/9g11/eg",
  "16/effffffdfffdg14/eff9fafffbg31/eg24/effffffffdfeefffffeffffffffdf9g21/dg32/eg41/eg32",
  "/bg38/7g29/7g11/7fffff7ffffefffff66g41/7g34/67fffffeffff7ffffff7g53/7fffff7g17/7g23/7f",
  "ffff7g53/6fffff7ffbg32/effffffffbff6ffffeg59/dg23/cg17/dg53/dg35/d7g11/7fffff7g10/7fff",
  "df7g36/7fffff7g16/77ffffffffdg17/dfff"]

/-- Packed bitset 64 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask64 : Nat := sunMask% [
  "g11/7ffffffffdg86/efffffffffbffffbg47/bg12/7g23/7g28/dg41/dg55/eg65/eg11/eg11/dfffffcg",
  "118/bbfff9fffff9g41/bfbg10/efefffffffffefffffeg13/eg122/dg84/7ffffdg12/ef7ffff6g35/dg1",
  "1/dg10/66g10/7d7fffffffff77g124/bb7ffffbffffff7g28/eeffffffffbg24/6e7g17/7fffffffffbf7",
  "g41/7g22/6g11/37g10/7fffff7g10/eg96/eg11/bfffffffffbg41/bf9g11/7g23/5g17/ag53/9g10/76g",
  "16/effffff5fffdg12/ef7ffbfbfffbg31/eg11/bg12/efffffffffeeeg14/dfdg10/effffdfffffdg32/e",
  "g77/7g28/dg36/7g11/7fffff7g10/67g41/7g22/eg11/6g11/7ffffff7g53/7g23/7g23/7fffff7g23/7g",
  "29/7ffffffffbg24/7g19/7g160/dg34/7d7g17/7fffffffffbbfffdfeg70/efeg11/effdfff"]

/-- Packed bitset 65 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask65 : Nat := sunMask% [
  "g10/dfffff6fffdg31/4g23/77ffff5g11/66ffdff7ffffffffbg11/bfffffbg41/b7g31/7fffff7g26/dg",
  "60/bg16/dg23/bfdg65/dg11/dfffffdg119/efffffffffdfffffdg54/efeg15/eeeg26/dg47/9g29/dg29",
  "/dg77/dffffff7g18/7fffffffffdg31/dg11/dg10/66efff75g16/77g117/bffffffff7ffff9g36/effff",
  "ffffb7dg16/bbg11/c7g23/7g214/b7ffffffffbbg40/bf9g11/7g23/dg126/effbfefffbg31/eg11/bg10",
  "/efeffffdfffffffffdfdeg23/effffffffdg32/eg38/dffeffdg13/7fffff9fffff9fffbg31/dg39/dfdf",
  "ffdff7g10/efffff76g40/66g22/efffff7g11/66ffff7g60/7fffffffff7g13/7fff7g13/7fff7f6g27/b",
  "g31/7ffffffffb7g17/3g19/7g195/7g13/7g16/6fffff3fffff6g36/7fffffffff7bg11/6efffbbg11/76",
  "g12/"]

/-- Packed bitset 66 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask66 : Nat := sunMask% [
  "8004ffffff08a214ffffffff4464622327g12/00038613111f99f99d06100c444464c0f18f9111f512c206",
  "20000fffffff2501f4ffffff2c00f5g12/6444f42622f7ffffff2403f63ff1f5ffffff6f40fc6444f4ac8f",
  "ff755df524c2f52400fffffffff322fffffffff200f6fffffff444f6f02afff000f7fffffff043f6ff55f7",
  "f999fff300fef4f4f6f084fff311fff042f6ff00ffffffffa880f4ffffff8100f4ffffffc444f4c000f4a4",
  "00f5ffffffcf47f79111f59f99fd8201fcf555f5c4c4ff9111f5f042fca0f0g128/c64474ffffffdf5575c",
  "6446feeecfdffffffc64766df55f5fffdfdd644fcc66464c6e46fffffffce4664eecceffffffffcccfcfff",
  "fff88f89cffffffccccecc88d8ca8889dfffffff89b8e99999d99999d8a888cccccecffffff99bb9f8fcaf",
  "cg24/11f3ffffffffdddffd5f13f53511f5ffffff1113f71111f7999dfd13f1ff55f5f59591ff5dd5ff195",
  "3f531f3ffffffff55c546g19/455f55444447f44dfffffff544746f555f5dddfdd5f444d54456cd4c44f55",
  "f55f544f4474454fffffff88f88ffffffff9f89fffffffccfcefccfccfa8f99fffffffd8fb8fbbfbbfffff",
  "ff8af98fccfcef8af88fd9f99fffffffa8f88fffffff0f0104ffffff000194g12/40f10f2a011fffffff00",
  "031611111d99999d46454c44cf6480811f911515004f44a0c14fffffff444cd6ffffffc44c5efffffff66e",
  "76f56c5f644c5fffffffc44f56755d57ddfddff65c5edcccfec4cf5f557d574fce56644c5g115/11d117ff",
  "ffff555555ffffff55f575735115f11115g12/111ff5d9999d57f55d555575ffd91f111f1511571531f11f",
  "ffffff010cfdfffffff10015ffffffc54467412005218095ffffff010ff71f1115ffffff43000d4f447f81",
  "800f71111541420525410fffffff4484e4ffffff22a6f6ffffff45c4f4fffffff2a6f7ffffffb3b737g12/",
  "0286ac44cc74ffffff11953511d7357bbf3fffffff01200cffffff20f014ffffff44c66c400006affa9dff",
  "ffffa2f32611111599999d22000cff4464f0800f11151544c64420321fffffff6f6f7fffffff1f911fffff",
  "ff4f44754f00952f0815ffffff2ff37f3ffb37dfdddd0f0f1f4f4475ff901f1f111d8fce9f2f00ffffffff",
  "0a2f1cg19/6657c52a9ff22211dfffffff2231eb3311ddbb99d02215c4ee57c86a11f13b1fd0f631f22291",
  "fffffff50044fffffff10005fffffff5cf464580044b00055g12/1111559999ddf2014cffffff90cf4f999",
  "bdd70424f30004fffffff000004ffffff0f00f4ffffff6766e6511315200015fffffff0030611f1159f999",
  "d02400c44446490824fffffff88ea8c20082fffffff733337ffffff33f337g12/733337g12/7f777733333",
  "7bfbbbf33333f77777fb3b33f333377337337bfbbbfffffff3111f5g18/7555f57191f5f55df7ffffff755",
  "7f73151f5b999fd331fffff75f7f191ff3119f57173f57195ffffffff002f24ffffff11313fffffff46646",
  "4c02824g13/22326ffffff99bbbd8af8ff44646480a02ff9b9fda26226646cffffffff"]

/-- Packed bitset 67 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask67 : Nat := sunMask% [
  "4ffffff002214ffffffff4464622327g12/00030613111799f99d06100c444464c0f10f1111f5124206200",
  "00fffffff2501f4ffffff2400f5g12/6444f42622f7ffffff2403f63ff1f5ffffff6f40fc6444f4a48fff7",
  "555f52442f52400fffffffff322fffffffff200f6fffffff444f6f022fff000f7fffffff043f6ff55f7f99",
  "9fff300fef4f4f6f084fff311f7f042f6ff00ffffffffa000f4ffffff8100f4ffffffc444f4c000f4a400f",
  "5ffffffcf47f79111f59f99fd8201fcf555f5c4c4ff9111f5f042f4a0f0g128/c64474ffffffd75575c644",
  "6feeecfdffffffc64766d755f5fffdfdd644fcc66464c6e46fffffffc64664eecceffffffffcccfcffffff",
  "88f89cffffffccccecc88d8ca8889dfffffff89b8e99999d99999d8a888cccccecffffff99bb9f8fcafcg2",
  "4/11f3f7ffffffdddffd5f13f53511f5ffffff1113f71111f7999dfd13f1ff55f5f59591ff5555ff1153f5",
  "31f3ffffffff554546g19/455f55444447f445fffffff544746f555f5dddfdd5f444d544564d4c44f55f55",
  "f544f4474454fffffff88f88ffffffff9f89fffffffccfcefccfccfa8f99fffffffd8fb8fbbfbbfffffff8",
  "af98fccfcef8af88fd9f99fffffffa8f88fffffff0f0104ffffff000114g12/40f10f22011fffffff00031",
  "611111599999d46454c444f6480811f111515004f4420414fffffff444c56ffffff444c56fffffff66e76f",
  "56c5f644c5fffffff444f56755d57ddfddff65c5edcccfec4cf5f557d574f4e56644c5g115/115117fffff",
  "f555555ffffff55f575735115f11115g12/111ff5d9999d57f55d555575ffd11f111f1511571531f11ffff",
  "fff0104f5fffffff10015ffffff454467412005210015ffffff010ff71f1115ffffff43000d4f447f81800",
  "f71111541420525410fffffff048464ffffff22a6f6ffffff45c4f4fffffff2a6f7ffffff33b737g12/028",
  "62c44c474ffffff11953511d73573bf3fffffff012004ffffff20f014ffffff444664400006affa9dfffff",
  "f22f32611111599999d22000cff4464f0800f11151544464420321fffffff6f6f7fffffff1f111fffffff4",
  "f44754f00152f0015ffffff2ff3773ff337dfdddd0f0f1f4f4475ff901f1f11158fce9f2f00ffffffff022",
  "f1cg19/6657c5221ff22211dfffffff2231e33311ddbb99d02215c46657c86a11f1331fd0f631f22211fff",
  "ffff50044fffffff10005fffffff54f464500044300055g12/1111559999ddf2014cffffff90cf4f999bdd",
  "70424f30004fffffff000004ffffff0f00f4ffffff676666511315200015fffffff0030611f1159f999d02",
  "400c44446490824fffffff88ea8c20002fffffff733337ffffff33f337g12/733337g12/7f7777333337bf",
  "bbbf33333f777777b3b33f333377337337bfbbbfffffff3111f5g18/7555f57111f5f555f7ffffff7557f7",
  "3151f5b999fd331fff7f75f7f191ff3111f57173f57115ffffffff002f24ffffff11313fffffff46646440",
  "2024g13/22326ffffff99bbbd8af8ff44646480a02ff9b9fd2262266464ffffffff"]

/-- Packed bitset 68 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask68 : Nat := sunMask% [
  "g13/efabfffffffff7e66fffbg15/77fb7g13/67ffefffffffeffbffffffff6fb2fff7b7g19/bffag20/3f",
  "7ff7ffffff2f73g14/6f7ffeffffffag17/bffbg35/efefffafffffff7fffffff2f3f6g17/efffffffag45",
  "/effffffeefefeg37/efffeffffffeeg13/eg135/efefeg10/77g19/6ff76g13/6fffeffffffeeffefffff",
  "ffeefeeg25/bafag20/bg29/aag22/bg151/7ff7ffffff7g15/eeg14/7g21/7eff6g26/bfabfffffffeefe",
  "effffeg17/bag25/aaffbg58/bff7f7fbfffffffaffbbg13/6f7f7g11/bg13/bg24/efefefffffff77ef6f",
  "ffeff7f7g10/77g16/67ffeg21/eff777g250/777g20/33fff7g12/737fffffffffbg12/7fbff37g22/bff",
  "efeffffffeffefeg60/bg30/efefeffffff66f6fefffeg14/e6f7f6g12/eefffeg24/7f77g34/7ff7fffaf",
  "f3f7fb7ffffffbffbg14/3f7f3g19/bfffbg38/7777ffffbff3f7fbffffffffbf33g25/bfffbg10/b3f377",
  "b7g19/bffag11/efefffag37/effffffbg17/bffbg20/bffbffffffff7f77fffffbff7f7ff7fffffff373b",
  "7g13/bffbfffffffbg11/bbfbbf377bg236/bbfbbfffffffeefeeeg19/afbeeg24/bbffbfffffffa6fa2g1",
  "3/"]

/-- Packed bitset 69 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask69 : Nat := sunMask% [
  "g13/efabg50/eg11/eg11/effeg25/bffbg62/bg56/eg107/eg50/eg152/eg51/eg10/eeffeg37/bffag20",
  "/bg30/eg239/effeg242/eg53/eg376/bffeg11/eg147/eg80/bg25/bg23/bfffbg148/eg92/bffbg51/bf",
  "fbfffffffbg270/efeg63/eg16/"]

/-- Packed bitset 70 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask70 : Nat := sunMask% [
  "g16/bg51/7ffeg22/3fff7f7g19/bg53/ef7ffeffffffag70/7g29/eg323/eg48/bg23/bg29/bg185/7g31",
  "/7g21/7fff7g159/7g105/7f7g57/7f7g293/7g24/bg26/bg77/bg83/effffeg72/7ffff7g24/bfff3g19/",
  "bfffbg51/7fbg52/b7fff7b7g78/eg376/bg91/"]

/-- Packed bitset 71 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask71 : Nat := sunMask% [
  "g13/effbg62/eg11/effeg25/bg53/eg11/ag17/bffbg57/eg125/eg10/eeg185/eg17/eg14/efffffffee",
  "feeg25/bg23/bg29/eeg22/bg219/eg242/eg53/eg25/eg308/bg14/bg135/eg35/eg17/eg80/bg25/bg23",
  "/bfffbg49/bg41/bg17/bg131/bg57/bfffffffbg11/bbfbbfbffbg273/effeg25/bbg11/efag14/"]

/-- Packed bitset 72 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask72 : Nat := sunMask% [
  "g13/eg53/eg11/eg11/effag25/bffag50/eg120/ag95/eg10/eeg203/eg11/effeg37/bafag20/bg30/eg",
  "239/effeg26/bfbg213/eg53/eg376/bg77/bg83/eeg106/bg23/bfffbg53/bg512/bg77/eg16/"]

/-- Packed bitset 73 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask73 : Nat := sunMask% [
  "ffff47ffffff6fbf1g49/efff7e7fff77g12/7fff377f9f1g10/7f5ffffff3fbag22/bff7ffffffaff3f6b",
  "ff9ffffffffeffffefffffcefbfff7ffff53ffff5g53/7g11/7g23/7g17/7g14/dffdffffffbffbg20/bf9",
  "ffdffffffffdfffffdg29/dffdfffbfdg134/dg33/efdffeffddg13/efffffcfffcg13/defdceg127/3ffb",
  "g22/bff7ffffff3f9bf7bg20/7f7bf99ff7fdfff3ffbf7bff3g13/7g30/7g40/eg12/7g20/ecg10/cdg19/",
  "bfff9g10/bffbffbbfffffffeg14/8ffffff9fffffffbff88fffffffffd7cfffffffafb99g21/bf3g13/bf",
  "f9g18/6eff99ffffdf1fffffffbffd4g12/7g30/7fff5g17/dg18/effffff7fff77ffffdf7fff5g225/deg",
  "10/debg19/bfdfbg15/dfffffffffeg11/afdfffffdg11/d3bg10/eedffffffaffeg32/bg23/eg11/bffff",
  "dbffffdffffbg10/64dffffffeffddg19/bfff9dffffffaffff6g17/effff66fffcff3fbf377fff553fb71",
  "g11/7fffffffbf9b1g19/7fdf5fffffff3ffbffbffbbg11/7f7ff7fdff9bffff9f5fbfff9g17/ddg30/7ff",
  "ffdfffffffff3g20/7ff77dffffff3ffffd3ffb7f3ff91g10/effffffff7ffeg25/7g29/eg24/7ffeg11/7",
  "77g30/7fff77fffffffff7f7g18/7ff777g18/7fff7g10/777ffffff3ffbg32/7ff7f7bffbbg13/7ff77fb",
  "fbbff7fff7fbffbf7bfbbg11/7fdg44/d7ffbffbg22/d9ff3f9ffd7ffbfd7ff7g13/dffffff3g40/eg18/7",
  "ffffcbg11/bfffff7g11/"]

/-- Packed bitset 74 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask74 : Nat := sunMask% [
  "g70/7eg22/37ffff7g19/bffeg25/7ffffffefffffbffbffffffffeffffeffffffefffff7ffff73ffff7g5",
  "3/7g11/7g23/7g17/7g24/bg23/bg232/eg17/efffffefffeg146/bg41/bg35/bfffffbffbg44/7g40/eg1",
  "2/7g32/eg20/bfffbg13/bffbg23/ag38/bfffbg23/bg13/bffbg23/bg18/7g43/7g40/effffff7g11/7g2",
  "42/eg50/eg11/ag20/3g20/bg77/bg65/effffeg27/eff7fff7f7fff7f7ff77g19/bfffbg19/7g17/bffbg",
  "12/7g10/bffffff7fbfffbg89/7g16/b7fbfff7g22/eg55/eg156/bg65/bffbffffff7fbffbffbffbg169/",
  "eg23/eg30/"]

/-- Packed bitset 75 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask75 : Nat := sunMask% [
  "fffff7ffffffeg77/7ffff7ffdg14/5ffffff3fbbg22/bff7g11/7bffdg31/5bffff5g53/7g11/7g23/7g1",
  "7/7g24/bg23/bf9g11/dg213/effffefffdg19/cg17/dffddg131/bg22/bfffffffff7f9g35/dfff7g22/7",
  "g30/7g40/eg12/7g127/dfffffffffbff9bg21/bf3g13/bg21/6g36/7g30/7g40/eg11/7ffffff7g229/de",
  "g10/dg21/bfdg27/eg44/eedffffffeffeg32/bg23/eg22/dffffbg19/effdg24/ddg11/eg41/d7fff5g11",
  "/7fffffffbf9b3g19/7fdg15/bfffbg11/7f7ffffdffffffff9f7fbg21/ddg30/7ffffdg42/bffffd7ffff",
  "f3fff7g19/7ffeg25/7g54/7g277/dfffbg29/3f9ffd7ffffd7g119/"]

/-- Packed bitset 76 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask76 : Nat := sunMask% [
  "g12/6fff7g53/7g19/7fff377fdf1g19/3fbbg22/bff7ffffffbfffffbg35/3ffff7g53/7g11/7g23/7g17",
  "/7g24/bg23/bf9g17/dg32/dg179/effddg19/cg17/dffddg131/bg22/bfffffffff3f9fffbg31/dfff3g5",
  "3/7g40/eg12/7g32/cg20/bfffbg13/bg33/bg10/cg20/bff9bg21/bf3g13/bffdg18/eg67/7fff5g43/7f",
  "fff7ffffdf7fff5g237/deg20/bfdg17/dfffffffffeg53/effeg56/eg11/bffffdbffffdffffbg19/effd",
  "g32/affffeg22/eeg16/ddbfff9g19/bf9b3g19/7g17/bg15/7f7ffffdffffffff9f7fbfffbg49/7ffffdg",
  "42/3ffffd3fff7f3fff1g19/7ffeg25/7g54/7ffeg44/7g16/7g42/7g169/dg33/7fdffd7ffffd7g119/"]

/-- Packed bitset 77 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask77 : Nat := sunMask% [
  "g66/eg10/7g12/7ffff77g23/bffag25/7g12/bffbffffffffeg11/efffff7ffff7bffff7g53/7g35/7g17",
  "/7g24/bffbg20/bg256/efffeg146/bffbg38/bg29/7fffff3fffffbffbg44/7g40/eg12/7g137/bffbg24",
  "/3g13/bffbg86/7g40/effffff7g11/7g242/eg20/bg29/eg11/ag129/bg88/eff7fff7f7fffff7fff7g19",
  "/bffbg20/7g17/bffbbg11/7g10/bffffff7fbg110/bffbfff7g22/eg25/7g54/7g443/"]

/-- Packed bitset 78 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask78 : Nat := sunMask% [
  "g16/3g33/df86ffdg11/df1effff77g16/37ffdf5g19/afbg23/bff7ffffff2fffff7ff7f7ffffff6ffffe",
  "ffffffafbfff7ffff73ffff7afbag46/9ff7ffffffffdff6fff5f7ffddffffdffefff4f6ffbcffffdfffff",
  "dff7ff94g20/bf9ffcg18/af9ffdffffffefdff7ffdffdbf9ffdfffffefffff5efffffffdff5ffdffdag13",
  "1/efdf7cg18/effffdffffffffdf6effddfffffdffffdffefffcf4fffcg14/efdeg20/efffddg18/af9f9d",
  "ffffffff9f8fffddffbfbb9dafdf9feffcfdffffffbfbfdfbfdffdg24/7g28/7ffffff7fdfff7ff5f7ffdf",
  "fd7fffff7ff5f7ffffffffdfff7fdffd7ff7g44/7fdfdg15/d5f5ffdfdd7fff5ffff56cfff5ff7fff5f7fd",
  "f5g29/dg19/afff9g11/8g19/effeeffffaffffffbfffffffeffedg19/bf9f9dg18/efbfbfffffffafff9e",
  "ffd5fdfffddfffdffeffffffafb9ffbfdf55ffdf55afdf5g43/6g17/7ffdf7fffdfffffffefffcfeefffff",
  "7ffff7ffffff7g133/df5dg20/dff5g14/dff5ff9d9dffff5ffffd75fffdffffbf17ffff9dg26/dg21/7fd",
  "fffffffff3fffff7fd7ffffffff7fdffffff7ffbfffff7ffffffffbfffff7g20/afbg37/7g13/efdffefff",
  "d7dffffffbf9f3dbfdffdg29/cg30/bffffeffddfdbf9dffbffffefffcfcffbcffbf9ffdffdffdbfbeg20/",
  "3f9f1g19/3f9f95ffffffbfffff7ffff7ffdfdf3fff1f7ff7f5ffb3ff3f9f1fbfdf9g49/3fff9dg10/1g11",
  "/9d3fff5f7fff7dbfffff3ffffd3fff3f3fff5g19/7fdg23/dff7g14/d7f7ffddffffdffeg18/7fdfff7ff",
  "7g20/7g23/7g13/bfb77ff7f7bfbbffffffbf7ff7f7bfb3ffffffffbffbbf3fbbg20/3g35/7fff777ff7f7",
  "ffbbbfbfffbf7ff77fbfb3ff7fff7f3ffb37bfbbg56/7fdff77ff5fdffddff7fdffffffff7ffffffffdff5",
  "7ffff57fddg20/3fff3g35/26g10/bfafffff6fff64ag11/bfff376g11/"]

/-- Packed bitset 79 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask79 : Nat := sunMask% [
  "g53/7g17/eg22/77ffdg21/afbg33/2g17/6ffffeffffffafbfffffffff7ffff7afbbg61/6g17/efffffff",
  "fbg14/7ffbeg86/eg17/eg131/efdffeg35/eg17/eg24/effeg74/ag25/dg193/7g19/7fdf5g133/bf9f9g",
  "63/bg15/efdf7g78/eg24/7g275/3g17/7g11/bg14/bg170/bffffeg12/bffffeffffffffbg11/dfffbfbe",
  "g22/dg51/3fff3fffffffffbg11/df9g91/bg17/3g25/dg56/eg86/bff7g16/bfffffffbfbg12/bbf3fbbg",
  "276/eg25/ag16/7g12/"]

/-- Packed bitset 80 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask80 : Nat := sunMask% [
  "g16/7g33/dff7ffdg13/5eg22/77ffdf5g19/bfbg23/bff7ffffffafffff7g11/effffeffffffefbffffff",
  "fff7ffff7g50/dff7g11/7ffffffffdfffffdffffffff7ffffffffdffffffff7ffdg21/bf9g21/bf9g17/d",
  "fffbf9g167/dg21/eg19/ddg10/dffefffdfefffdg14/efdg21/eg47/bfbbffefdfffeffdg10/bg69/7fdf",
  "ff7fffffffdg23/dfff7fffff7ff7g44/7fdfdg15/dfffffffdg11/6eg12/7fff5g49/afffbg40/bffffff",
  "bg10/eg20/bfbf9g19/efbfbg16/dfffffddfffdfffffffffbfb9ffbfdf5g55/6g17/7ffdfffffdg14/eff",
  "fff7ffff7ffffff7g135/7g24/7g14/dfffffbd9fffff5fffff7fffffffffbf37g32/dg41/dg11/dffffff",
  "fffbg43/bg71/dfbg67/bffffeffffffbf9dfffffffefffdfeffbg15/bg23/bf9f1g19/7fdfdg21/dfdfff",
  "ff5f7fffffffbfffbfbfffffff9g49/7g27/bg11/7fffffff3fffff7fff7f7fff7g19/7g28/7g29/eg18/7",
  "fffff7g47/7g16/77fffffbfbbg14/bfbbg11/bbf3fbg165/7fdfff7fffffffddffffdg17/dfff7fffff7f",
  "ddg20/3g59/7ffffebg17/7g11/"]

/-- Packed bitset 81 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask81 : Nat := sunMask% [
  "g52/d7g17/effff77g16/77ffdg21/bfbg33/3g22/effffffffbfffffffff7ffff7g65/7g17/efff7f6ffb",
  "g14/7ff9dg238/dg56/efffffeg20/dg25/dg33/dfdfffffffbfbb9fbg25/dg63/7fdg39/7fdffffff7g72",
  "/dg10/76eg12/7fdf5g133/bfff9g31/bffffeg10/dffffffeffffffbfbg13/57bfff7g103/7g135/7g45/",
  "bd9g11/77g108/bg14/bg28/bg37/7g18/effff7g15/dg63/bffffeg12/bffffefffffeffbg11/dfffbfbg",
  "23/9f3g45/dfdfffffff7fffffffbg11/df9g65/7g11/bfbfffffffff7fbg11/7fff7f7fff7g19/7g58/eg",
  "18/7ffffffff7g58/bff7ffffffbfbbg14/bfbg12/bbfbfbg170/7fffffffffdg26/7ffff77ffdg20/3fff",
  "7g35/77g18/7fff66bg16/7g12/"]

/-- Packed bitset 82 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask82 : Nat := sunMask% [
  "g16/bg36/7g16/3eg22/37ffff7g19/bg28/7ffffffeg17/effffeffffffag11/3ffff7g53/7g11/7g17/e",
  "g23/7g24/bg23/bg215/eg15/7eg17/efffffffffeg86/bfffffbg185/7g53/7g53/bfffbg11/eg28/ag38",
  "/bfffbg23/bg40/bg14/bfff7g43/7g59/7g305/bg20/7g20/bg77/bg70/eg17/efffffffffeg38/bfffbg",
  "19/7ffff7g24/bfff3g10/bffffffffbfffbg65/7g37/3fff7f3fff7g78/eg72/7g16/7ffffffbffbg14/b",
  "ffbffffffffbffbbf3ffbg240/bg35/eeg40/3g13/"]

/-- Packed bitset 83 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask83 : Nat := sunMask% [
  "f6fff6fffffffeefbg50/6ff3ef7ff77feffbffffffff7ff37ffff7ffffffff767feffffffbeeag38/bffb",
  "ffffffffef6ffef66ff6eeefff77fff737fff7g53/7g25/3fffffffff6faeffff7fffff7fff7g25/bfbg20",
  "/bg17/bbg28/bbfbg195/eeffef76f66eeeeeg37/bafag20/bbg28/bafffffeg10/bbg34/bbfbg38/bbg34",
  "/bbffffbffbfffffffff7fff6g30/7g31/7ffff67f7efefeffffffff7fff77g15/efffffffffbfabg19/bb",
  "ffbg13/bbfbbfffffffaaffbfffffffaffaaffbfbg11/bg10/67ffffffffbfebbg19/3f77bg13/bffbg10/",
  "eg11/ebbg26/66ef6g30/777g28/efffefeeffeffffff777fffffffff777g227/6eg11/eg23/7f7g25/3ff",
  "ffffeffffbfbfff3f3f7f7fffff7f3g13/effffffbefffeg72/bg19/76g62/eeg11/efeef7f777fffffff7",
  "f777g19/bffbbg19/7ffff7g24/bf7f3fff7ffffffbffff7f7fbfffbg15/7g35/7fbg35/7g10/bffffff7f",
  "ff7b7fffffffff7efffffffffeg23/77ff7g25/67f7efffffffeffeg15/7g118/777f7ffffffbbfbg51/3g",
  "10/bbfbbfff7377b3fff7bffbg129/bffbg56/6ff6efbffbffffffff7ff3g13/"]

/-- Packed bitset 84 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask84 : Nat := sunMask% [
  "g13/eeg52/6ff3ffffffffeg11/7ff3g25/bfeag38/bffbffffffffef7g15/7ffff7g59/7g37/aeg42/bg2",
  "0/bg17/bbg28/bbg197/eg11/eeg39/bafag20/bg29/bag16/bbg166/7g31/7g21/7fff7g26/bfag38/bbf",
  "bbg26/bg34/bfebg20/3g17/bffbg23/bg62/7f7g28/eg16/777fffffffff777g266/7g25/3g11/bfffff3",
  "fff7f7g28/bg77/bg83/eeg16/7f7f7fffffff7f777g19/bffbg50/bf7f3g10/bffff7f7fbfffbg53/bg53",
  "/7fff7b7g236/bfbg51/3g18/7f77bg138/bg77/7ff3g13/"]

/-- Packed bitset 85 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask85 : Nat := sunMask% [
  "g70/7ef7ff77g42/befbg38/bffbffffffffeffffff7ffffeeffff77fff7bg58/7g35/7fffffff7g37/bg2",
  "0/bg47/bg202/efffffeeeg148/bbfbg38/bbg34/bfffffbffbg44/7g40/eg12/7g30/bg22/bfffbg13/bb",
  "fbbfffffffeg18/bg34/bffbg20/3fffbg13/bffbg23/bg62/7g36/eg10/7g11/77g347/efffeg174/7fff",
  "7fffffff7ff77g19/bffbg20/7g33/7g10/bffffff7fbg93/7g22/b7g20/eg27/7g29/efffffffeg214/bb",
  "fbffffff77bfffffbg227/"]

/-- Packed bitset 86 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask86 : Nat := sunMask% [
  "g16/bg53/7effff77g16/3g25/bffag38/bffbffffffffef7ffeff7ffeefffff7ffff7g59/7g35/6g45/bg",
  "20/bg17/bg29/bg202/efffff6fffeg38/bffbg20/bg47/bg35/bffbg38/bg41/bffbg44/7g31/7fffff7f",
  "feg12/7g32/eg20/bfffbg13/bffbg23/ag38/bffbbg21/7g15/bffbg23/bg62/7g47/7f7fffffffff7f7g",
  "240/eg83/7g20/bffffeg72/bg83/eg14/eff7f7f7fffffff7f777g19/bffbbg19/7g33/7fff7ffffffbff",
  "ff7f7fbfffbg51/7g37/7g17/7fff7b7g78/eg156/bffbg70/7f77bg141/bg59/6eg16/3g13/"]

/-- Packed bitset 87 in the quad geo2r08neg x certificate. -/
noncomputable def certificateQuadGeo2R08NegXMask87 : Nat := sunMask% [
  "g70/7fffff77g16/7g25/bffbg38/bffbffffffffef7ffffffff7ffffff7ffff7g95/7fag41/bfbg20/bg1",
  "7/bg29/bbfbg204/7ffeg148/bbg40/bg41/bg47/7g31/7g21/7g30/bg23/bffbg13/bffbbg19/affffffb",
  "fbg11/bg20/bffbg20/3f77g14/bffbg23/bg62/77g35/eg10/777fffffffff777g264/7g39/bfffff3f7f",
  "7g212/777fffffffff777g19/bffbg52/7f7g15/7f7fbfffbg51/7fbg35/7g10/bffffff7fff7b7g20/eg6",
  "5/eg222/7377bg138/bg62/7g17/3g13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R08NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R08NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R08NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R08NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R08NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R08NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R08NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R08NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R08NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R08NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R08NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R08NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R08NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R08NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R08NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R08NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R08NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R08NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R08NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R08NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R08NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R08NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R08NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R08NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R08NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R08NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R08NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R08NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R08NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R08NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R08NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R08NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R08NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R08NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R08NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R08NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R08NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R08NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R08NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R08NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R08NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R08NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R08NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R08NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R08NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R08NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R08NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R08NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R08NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R08NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R08NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R08NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R08NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R08NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R08NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R08NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R08NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R08NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R08NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R08NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R08NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R08NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R08NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R08NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R08NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R08NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R08NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R08NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R08NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R08NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R08NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R08NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R08NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R08NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R08NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R08NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R08NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R08NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R08NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R08NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R08NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R08NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R08NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R08NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R08NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R08NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R08NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R08NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63739, 6800, 6828, 169378, 56, 24014, 59108, 114174, 6870, 6911, 28417, 63911, 23997, 6940,
    70700, 120541, 7013, 211, 7034, 167176, 179031, 108753, 185, 6986, 16974, 464, 64059, 29150,
    120523, 7109, 7157, 64977, 7068, 18366, 7189, 7477, 59693, 120808, 7097, 7360, 25390, 91534,
    7433, 7391, 7440, 44520, 7600, 45038, 18333, 84622, 7257, 90891, 184436, 141079, 66267, 25447,
    125166, 126856, 170082, 41148, 1061, 7993, 59533, 7813, 156359, 41225, 7637, 91675, 28481,
    197576, 8022, 207239, 7733, 8010, 175816, 60247, 34428, 65940, 46397, 7781, 7673, 59867, 8323,
    68625, 7942, 8342, 208769, 8112, 66654, 8150, 8296, 156561, 81047, 23217, 65102, 8278, 168407,
    18146, 8394, 8316, 172804, 34510, 8200, 867, 76930, 7772, 175853, 60850, 212343, 168459,
    247739, 113359, 8575, 2295, 8937, 1823, 8479, 194663, 8486, 164315, 164322, 9114, 1593,
    226478, 92135, 8810, 79764, 1704, 9194, 26536, 73213, 121944, 8624, 40680, 8982, 8643, 222529,
    1866, 77014, 8505, 180857, 9059, 84558, 73771, 208804, 187778, 206469, 73537, 9817, 9859,
    10969, 9439, 11039, 2398, 10148, 99627, 3325, 9487, 10261, 10537, 10602, 74097, 10613, 118843,
    4085, 9610, 73252, 9648, 9674, 60977, 9241, 9253, 9317, 8969, 107217, 9881, 29794, 9378,
    247478, 172942, 9910, 185108, 65483, 194593, 9984, 11008, 11055, 11839, 11116, 102528, 10064,
    11843, 73886, 201746, 99604, 10246, 11942, 99651, 53058, 10362, 2510, 151245, 250916, 254770,
    10453, 24770, 10511, 84763, 12019, 180919, 11606, 18791, 228149, 102593, 170569, 11705, 12064,
    53412, 26334, 10789, 10803, 176925, 102987, 127198, 11804, 182232, 170401, 114369, 53591,
    9369, 10934, 9897, 9925, 112494, 32504, 190187, 11135, 30059, 10053, 11861, 30066, 172956,
    70411, 102438, 11295, 11910, 10179, 164623, 158935, 118558, 155892, 152152, 101245, 68891,
    11433, 231784, 217400, 10381, 248983, 119380, 9545, 10390, 102910, 11514, 10476, 109496,
    112424, 10570, 12037, 86026, 11736, 192648, 2588, 209303, 11775, 32733, 141281, 103002, 9338,
    176402, 70381, 11181, 10160, 11311, 66216, 10330, 11978, 11478, 217458, 10486, 251645, 11628,
    11690, 185419, 12102, 62125, 12204, 198132, 12234, 204107, 184542, 54778, 170897, 12342, 4160,
    204206, 12431, 117978, 130540, 12457, 256606, 12527, 125886, 235734, 4384, 148120, 39358,
    12653, 12687, 195746, 12812, 261924, 12981, 13002, 129031, 126072, 13080, 13098, 157748,
    13126, 110139, 142996, 207716, 62387, 190792, 167501, 13283, 13302, 83377, 143122, 13398,
    165570, 185889, 233336, 180320, 5050, 98379, 246578, 143234, 222524, 13628, 13646, 13663,
    13685, 107616, 106943, 13763, 261620, 13781, 131130, 13792, 13814, 114013, 205624, 13859,
    230785, 103838, 213665, 55890, 181506, 242273, 193871, 5231, 103843, 55988, 259659, 5274,
    103864, 241837, 195979, 27378, 13962, 116715, 171506, 240548, 116731, 5332, 13996, 14012,
    177486, 21153, 239245, 211448, 197880, 158123, 257528, 137147, 14156, 242738, 143906, 14188,
    14222, 14236, 229988, 241669, 143979, 231969, 14316, 100898, 226692, 223947, 246631, 14355,
    79406, 249089, 165996, 78539, 123309, 5556, 153354, 14480, 56551, 14499, 5667, 224814, 144168,
    161357, 14512, 37369, 14547, 241298, 14614, 14666, 179602, 193406, 14777, 226739, 14874,
    56904, 14896, 5910, 5953, 15046, 6121, 261982, 15078, 42151, 236260, 229005, 150214]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [219889, 15142, 15168, 15203, 15222, 6291, 57122, 15301, 218461, 233661, 161636, 153818, 15377,
    132747, 132756, 132781, 15440, 15478, 177910, 139847, 43777, 6674, 128461, 33204, 15590,
    247451, 169293, 132986, 15621, 249261, 15641, 15663, 227853, 100301, 87076, 111752, 253601,
    15743, 15759, 15760, 133257, 133303, 239823, 158254, 16054, 100141, 124200, 16133, 16149,
    89090, 16165, 31165, 16185, 16201, 87236, 124357, 76436, 146306, 16330, 16364, 105563, 33479,
    16405, 16441, 16460, 16495, 218914, 95658, 16511, 169325, 238865, 233900, 76516, 16592, 16608,
    106364, 250043, 84068, 140200, 241214, 158386, 124689, 16716, 39769, 178280, 124779]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [7, 25016, 50279, 22222, 118209, 64941, 22310, 22490, 6884, 22326, 120488, 22387, 135, 50327,
    16916, 27931, 25107, 22677, 6960, 193, 180715, 65797, 16956, 17116, 188286, 134052, 44327,
    22646, 17097, 81324, 25369, 22613, 17199, 22725, 76908, 50513, 50376, 70653, 22748, 31814,
    31303, 227112, 17237, 140241, 22819, 164264, 29486, 100373, 117591, 22977, 7052, 328, 7752,
    18198, 18024, 50610, 96087, 22908, 59448, 17168, 59783, 173976, 72443, 17788, 17984, 120827,
    25460, 34175, 44786, 200852, 28738, 26496, 120834, 7964, 38560, 29217, 164040, 519, 128798,
    172776, 65035, 112932, 108922, 2024, 98183, 19681, 182372, 25679, 25520, 28941, 7623, 68011,
    25920, 24163, 24134, 51193, 114917, 117667, 34620, 169539, 184919, 120909, 18492, 31563,
    117736, 23276, 1581, 45640, 19664, 206420, 99359, 2800, 3004, 26513, 170443, 93183, 197816,
    101194, 47057, 126926, 32668, 23132, 74130, 102639, 195444, 35724, 32396, 64070, 23199, 60301,
    25728, 25754, 19610, 18447, 9137, 73381, 19935, 81211, 81788, 78944, 188855, 214407, 193255,
    41450, 92684, 26746, 157322, 9499, 170598, 11338, 119915, 26252, 52978, 142199, 52337, 20390,
    30179, 190130, 142242, 18803, 77112, 3575, 96385, 109187, 248696, 28797, 20677, 185792,
    152604, 183134, 127030, 4836, 110270, 195904, 140642, 116481, 247137, 245326, 235992, 118071,
    36725, 27365, 191025, 98837, 14202, 211580, 202510, 177534, 94114, 68926, 104310, 147162,
    64822, 245770, 101385, 5840, 144331, 250171, 41740, 27644, 139944]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16826, 22601, 16864, 30875, 6832, 27936, 59142, 28373, 22415, 72636, 38508, 105815, 29186,
    44257, 112836, 441, 31471, 45015, 188779, 162773, 28496, 29571, 97892, 17077, 40532, 225671,
    23280, 28457, 120504, 28559, 28608, 28634, 78770, 91757, 149271, 61695, 125709, 67023, 157378,
    99721, 122129, 29027, 3659, 116168, 130656, 162995, 152549, 36438, 209160, 108262, 173794,
    172033, 144759]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [167716, 16826, 16864, 27936, 65826, 72636, 22415, 38508, 17004, 29571, 28054, 22462, 40532,
    45015, 162773, 225671, 33821, 87454, 416, 68843, 17398, 24283, 86497, 149271, 19711, 61695,
    28234, 32649, 18730, 183843, 116168, 109929, 20778, 199242, 108262, 29312, 248869]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16826, 70301, 22601, 16864, 29123, 6832, 27936, 65826, 28373, 59142, 72636, 7139, 38508, 33610,
    29196, 144, 412, 17077, 17004, 28054, 22462, 162773, 120376, 183668, 87454, 129763, 29571,
    28044, 28559, 28608, 32022, 86497, 61695, 28234, 98345, 125709, 67023, 85009, 32649, 115761,
    157378, 69244, 29009, 145735, 3659, 4404, 162995, 152549, 36438, 29312, 104095, 123266, 28278]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R08.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo2R08NegX_c6` for the quad geo2r08neg x case. -/
noncomputable def quadGeo2R08NegX_c6 : List Nat :=
  [16826, 22275, 100715, 27936, 65826, 22415, 30875, 38508, 68843, 29186, 105815, 412, 17043,
    45015, 201681, 17004, 40532, 28634, 162773, 225671, 23280, 19711, 24412, 125709, 87454, 53382,
    19539, 17413, 120504, 101944, 78770, 86497, 24617, 10982, 61695, 146971, 24675, 32649, 157376,
    99721, 122129, 29017, 29027, 116168, 209160, 103791]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 5, 7) (0, 1, 1) quadGeo2R08NegX_c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [167716, 16826, 25016, 22222, 70301, 63745, 16864, 16918, 44440, 17004, 105, 6884, 27936, 65826,
    17020, 454, 59316, 81324, 17199, 68328, 17132, 328, 17295, 28044, 50513, 39890, 17116, 167778,
    378, 17168, 22462, 134198, 178289, 31977, 17564, 416, 38545, 17455, 78596, 17360, 18024,
    17413, 31303, 17158, 18198, 29217, 45175, 50610, 7052, 18252, 31814, 17839, 24283, 17914,
    17237, 95982, 34175, 17642, 17903, 41170, 68843, 40922, 17819, 34517, 112932, 17760, 146793,
    17615, 18963, 17788, 18060, 43817, 73127, 17711, 98766, 2769, 204043, 170443, 160436, 19510,
    17984, 96214, 18913, 248590, 1805, 86497, 197566, 129514, 31692, 19007, 19664, 18505, 52014,
    35292, 140358, 2214, 26498, 19155, 127581, 19795, 19821, 170376, 19856, 92621, 214407, 193255,
    3160, 33821, 96331, 96625, 19344, 175300, 145598, 127623, 66120, 19429, 20357, 213198, 100866,
    87454, 1350, 68011, 18447, 137959, 19625, 117805, 9073, 156773, 128909, 2137, 19711, 19187,
    52148, 45506, 221022, 73383, 19909, 19935, 77255, 86620, 19941, 129977, 221361, 159821, 20143,
    52233, 92684, 20186, 42270, 3807, 183338, 19382, 18666, 96359, 113453, 3916, 142199, 20345,
    64535, 28583, 32683, 127181, 18730, 234492, 175956, 18803, 250772, 26913, 115819, 117929,
    217490, 180021, 20553, 152287, 176999, 4220, 183843, 192712, 219360, 234930, 36073, 13145,
    20729, 20742, 20776, 20784, 108297, 218811, 264222, 21068, 175633, 131470, 67405, 171527,
    261325, 21302, 110958, 21334, 104066, 249631, 21532, 57320, 250628, 234526, 257629, 49442,
    146750, 133031, 154251, 137310, 49647, 21731, 37911, 21801, 205361, 21827, 21856, 63550,
    21882]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [7, 22275, 64941, 22227, 22310, 22380, 16984, 120488, 22490, 100373, 22387, 134052, 22646,
    22326, 22415, 140241, 227112, 128798, 50327, 193, 22748, 22713, 29571, 22725, 22829, 7623,
    44862, 24134, 22992, 51202, 23276, 98183, 1771, 23132, 188286, 22677, 28941, 64070, 120834,
    1076, 7244, 117667, 176654, 18466, 31563, 92027, 19681, 192374, 23055, 28234, 192628, 248696,
    82791, 185614, 141229, 94084, 28875, 80571, 100085, 41740, 65700, 212010]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22227, 23974, 77892, 23961, 22380, 41983, 31230, 41988, 33974, 30888, 70, 50635, 100373,
    149221, 6927, 124894, 33624, 17976, 128635, 29509, 43923, 6950, 22713, 42381, 51380, 174407,
    184715, 34605, 28456, 144, 188286, 100170, 24118, 8178, 179793, 1771, 121314, 219197, 61688,
    117764, 22646, 44235, 24069, 24109, 28941, 173976, 68423, 188648, 137812, 125031, 72989,
    84540, 42441, 32090, 35253, 2233, 23055, 52178, 92277, 179465, 96515, 47418, 77324, 92721,
    3263, 217015, 18686, 99680, 130120, 24454, 175999, 248696, 82791, 242670, 140604, 245805,
    185792, 254328, 228507, 32899, 229434, 5942, 205212, 57821, 181995, 257651]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23961, 22381, 172733, 22725, 50376, 72636, 22662, 43923, 140241, 41106, 50635, 68316, 22646,
    33624, 100373, 22829, 124894, 6950, 22748, 24099, 42381, 44862, 175838, 51202, 50327, 188286,
    59783, 101969, 115115, 28674, 24134, 32022, 136751, 31522, 23276, 179793, 28456, 144, 22677,
    22713, 24069, 120834, 100170, 44939, 1257, 137831, 128635, 7244, 8178, 134448, 2012, 26513,
    164478, 219197, 32473, 32522, 54130, 33644, 7623, 59636, 2675, 25539, 25702, 137812, 24163,
    172776, 117667, 176654, 31563, 2233, 98183, 105934, 1771, 121314, 100994, 26581, 225633,
    26077, 134527, 176845, 92600, 179465, 61111, 47422, 86548, 28234, 217015, 44029, 90015, 11338,
    216297, 101845, 32649, 130112, 24454, 175999, 27023, 103320, 248696, 165395, 140604, 185792,
    141229, 75112, 98837, 250819, 32903, 171643, 28875, 230544, 106499, 126439, 23839, 208472,
    205212, 28332, 28339, 95422]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22275, 22227, 23974, 77892, 27931, 22380, 31230, 22575, 23961, 22794, 22482, 22387, 34003,
    50635, 100715, 70, 22326, 149221, 120834, 6927, 28456, 22415, 167207, 140241, 24109, 7244,
    18987, 59448, 28941, 173976, 7623, 24159, 25702, 141831, 29509, 92027, 1763, 61688, 117764,
    136660, 23124, 22677, 22748, 7964, 188648, 137831, 72989, 34620, 42441, 98179, 19681, 25814,
    3122, 98338, 35126, 122079, 24736, 175999, 24921, 262363, 57821, 181995]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [167716, 25016, 22222, 70301, 63745, 16864, 27930, 22326, 6832, 16918, 22310, 17004, 25107,
    6884, 27936, 65826, 22575, 172733, 72636, 22713, 180715, 33624, 50513, 28163, 97631, 59316,
    22725, 22677, 17295, 17168, 17116, 50327, 22646, 50376, 100373, 184609, 188286, 144, 29571,
    135, 28044, 22462, 22829, 18024, 7244, 17353, 31920, 31977, 169332, 41106, 65051, 78596,
    124894, 31301, 167207, 17158, 59448, 68011, 120712, 120834, 7530, 31814, 117573, 175838,
    22992, 89742, 22662, 25520, 17984, 28674, 17642, 17839, 25631, 7052, 17237, 23199, 45175,
    43817, 24134, 51202, 91421, 17760, 24509, 18060, 137812, 7907, 24163, 98997, 24283, 32022,
    90727, 23276, 219182, 19664, 26498, 102497, 28234, 100155, 172776, 98766, 146793, 248590,
    1805, 117667, 176654, 31563, 117805, 120376, 2085, 32416, 2214, 2233, 98183, 26513, 105934,
    170376, 19856, 92587, 77982, 106744, 197816, 96331, 26746, 175300, 11338, 32649, 32668, 32683,
    23132, 87454, 108134, 18803, 19510, 59783, 7964, 1076, 7623, 25539, 44712, 120391, 99359,
    2800, 32090, 19821, 81550, 203984, 86257, 26581, 26602, 32057, 134526, 32480, 221361, 159821,
    188855, 136878, 2346, 214407, 101194, 33821, 92684, 20186, 2454, 23113, 120098, 211213, 19382,
    102921, 100537, 115761, 18730, 32323, 108575, 60622, 234492, 117929, 20512, 103320, 248696,
    183843, 177064, 219360, 109929, 264123, 185792, 20776, 141229, 98439, 106604, 21033, 251993,
    32844, 200830, 32857, 131470, 5418, 29312, 98837, 161069, 211580, 32899, 28875, 229425,
    221179, 6193, 100085, 104774, 23792, 106499, 155125, 250628, 23839, 28332, 196470, 28339,
    180462, 265473, 49647, 216034, 197366, 33440, 21827, 218216, 21882, 256296]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 50279, 16826, 22381, 64941, 65, 22387, 118209, 120333, 29123, 33529, 193, 22490, 120488,
    183005, 71066, 164264, 227112, 7139, 328, 33644, 29217, 29196, 7752, 140275, 25728, 18492,
    42227, 114917, 34620, 183668, 32522, 157300, 33839, 98345, 179522, 20200, 33852, 26252, 20386,
    159604, 60628, 103333, 130505, 152549, 148240, 36438, 93655, 104095]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [16826, 67955, 22381, 33529, 68328, 29123, 31422, 178289, 17020, 33568, 17132, 33644, 7754,
    18913, 128751, 72392, 183005, 416, 81324, 101969, 91642, 40922, 34517, 136751, 33721, 2012,
    167778, 378, 17819, 86497, 134448, 179793, 43546, 32522, 24454, 175999, 22748, 68843, 72443,
    25702, 25904, 8178, 61301, 9073, 9122, 19155, 241179, 26077, 73383, 19935, 176845, 96515,
    164751, 73436, 160437, 20202, 114576, 82436, 20357, 54130, 113240, 190475, 36438, 93655,
    21302, 21651]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [67955, 65, 22381, 33529, 120333, 118209, 29123, 193, 328, 31422, 120488, 7139, 65963, 159432,
    378, 33644, 7754, 164264, 72392, 183005, 40469, 64006, 101969, 91642, 634, 33568, 28457,
    167778, 28568, 128751, 25728, 33721, 2012, 32522, 248438, 175999, 18252, 72443, 72475, 34622,
    197566, 9687, 9073, 91875, 19155, 52548, 241179, 73383, 96515, 81828, 33839, 160437, 20200,
    35531, 96842, 125730, 137927, 69661, 113240, 24454, 90158, 130505, 130586, 152549, 148240,
    36438, 93655, 14246, 104095, 181621, 116909, 191739, 98080, 203403, 182168]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [7, 16826, 64941, 118209, 22387, 16984, 134052, 22490, 120488, 193, 34058, 17199, 50610, 71066,
    164264, 416, 6960, 17020, 328, 29217, 140275, 227112, 128798, 25728, 22415, 81324, 7752,
    34175, 86497, 18492, 28738, 2012, 28134, 20357, 167778, 28941, 68843, 18252, 164040, 114917,
    34620, 2024, 140358, 170443, 179522, 20200, 26252, 66548, 20386, 126926, 190475, 195099,
    148240, 20784, 250171, 21651]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 16826, 22275, 22227, 16864, 64941, 31767, 22310, 22490, 105, 120488, 27931, 50327, 16916,
    17004, 100715, 22326, 22380, 22387, 412, 44430, 17295, 193, 38508, 22415, 22677, 17413,
    188286, 59214, 31230, 17199, 17097, 6927, 31303, 81324, 454, 17043, 135, 29369, 40532, 227112,
    50376, 22432, 140241, 78596, 328, 68843, 7623, 73492, 2904, 105815, 18198, 18024, 101944,
    120834, 38560, 17788, 50610, 519, 31814, 96087, 35292, 92027, 173976, 173988, 137831, 34175,
    117591, 22991, 41039, 2274, 28044, 28941, 17398, 34517, 742, 18987, 19007, 2800, 113846,
    140358, 98179, 182372, 1763, 29996, 22748, 7964, 25904, 73127, 176618, 112932, 86497, 120909,
    117736, 2769, 1581, 34720, 19681, 19711, 3122, 98338, 42270, 30124, 127879, 20357, 102572,
    122079, 100866, 23124, 19539, 157511, 1127, 919, 25702, 24163, 42441, 45640, 52052, 24412,
    19935, 66838, 20143, 26633, 214407, 41450, 170523, 146971, 160437, 32603, 30106, 26806,
    142199, 159103, 106004, 213198, 24736, 24479, 99721, 26913, 3575, 18842, 77458, 90209, 192712,
    198596, 20778, 20784, 13263, 4836, 110270, 143173, 247137, 36725, 158132, 200409, 223100,
    166038, 100641, 128239, 153414, 5840, 265084, 80571, 112756, 30582, 239750, 186757, 247207,
    21700, 30634]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [30847, 50279, 22222, 25016, 30873, 118209, 31260, 65797, 179150, 17116, 31209, 29186, 128798,
    79786, 38539, 50513, 25369, 28634, 72443, 41088, 23276, 25679, 117764, 25190, 17168, 120504,
    64070, 29486, 114917, 9499, 125821, 190130, 87454, 74130, 248696, 138628, 116168, 209160,
    41740]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [30847, 22222, 16984, 30873, 44440, 25016, 70, 17116, 179150, 24159, 34003, 50513, 378, 24109,
    41170, 41088, 117764, 125821, 129761, 109506, 167778, 17077, 24502, 29486, 7244, 34620, 38736,
    147621, 163758, 35818, 32683, 18730, 82507, 43559, 122178, 38698, 127461, 138628, 172119]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [167716, 50279, 22222, 44440, 118209, 25016, 6884, 27936, 25369, 17116, 76908, 29486, 68328,
    22646, 100373, 128798, 50513, 28054, 22819, 23276, 117764, 87454, 17168, 64070, 72443, 24283,
    34620, 99359, 25679, 193255, 35818, 20345, 190130, 18730, 248696, 183843, 116481, 199242,
    245326, 41740]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [30847, 50279, 30873, 70, 25016, 31260, 65797, 41109, 76872, 17116, 31413, 34003, 212797, 64256,
    24159, 79786, 25190, 25369, 24534, 179150, 128798, 41088, 25679, 114467, 129761, 109506,
    76908, 31471, 64070, 38602, 24502, 29486, 38736, 147621, 35818, 9499, 125821, 127460, 138628,
    221597, 209160, 41740]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [32, 25003, 179079, 167117, 23961, 57, 70, 137, 105, 89677, 230, 144, 172, 188286, 68328, 211,
    33974, 185, 178289, 198, 416, 17158, 250, 44440, 277, 313, 80696, 22462, 351, 59316, 6950,
    464, 378, 412, 44235, 454, 499, 179847, 115115, 155324, 569, 44631, 604, 125047, 34146, 28525,
    70932, 27988, 614, 162923, 634, 533, 544, 187725, 31295, 157037, 31950, 189189, 91741, 81470,
    1061, 84622, 106391, 812, 821, 24355, 1157, 719, 117549, 742, 762, 799, 192238, 29517, 84386,
    29217, 17642, 174407, 156561, 200690, 1244, 723, 72893, 141831, 8178, 2675, 1125, 906, 1791,
    18366, 91649, 1257, 34333, 194018, 43951, 1296, 188648, 1315, 931, 125031, 72989, 953, 1228,
    137812, 1033, 128635, 1279, 68011, 17976, 24541, 1583, 179793, 1676, 8834, 214785, 1689,
    53522, 142366, 32123, 53540, 2330, 129316, 248590, 1558, 212343, 9118, 1593, 1962, 2831,
    128909, 2067, 2854, 198850, 174606, 169064, 2186, 225143, 1702, 3718, 2268, 2275, 2293, 73796,
    2307, 8898, 121314, 164714, 167955, 32258, 192528, 20089, 3200, 147771, 2368, 150066, 248446,
    185166, 73252, 1797, 136327, 1845, 164284, 1440, 102471, 180792, 198781, 2905, 125547, 140358,
    2944, 2204, 2233, 164478, 220602, 138372, 24658, 203768, 190070, 220555, 35027, 129644,
    134708, 179457, 81217, 9415, 155503, 86682, 82217, 61111, 192589, 138456, 79003, 3097, 3162,
    66925, 210098, 172956, 211295, 11246, 20247, 90015, 87918, 54465, 3401, 3446, 2492, 20365,
    243867, 3558, 3644, 145735, 34605, 2735, 1908, 8525, 1513, 2159, 159105, 164696, 2214, 45377,
    146544, 68124, 61508, 92277, 187778, 96446, 225633, 45544, 172833, 84566, 32160, 73381,
    134698, 115497, 28961, 9400, 136785, 101128, 70384, 52664, 197610, 207417, 3066, 52235, 3173,
    3219, 98338, 121468, 3328, 3388, 3894, 3430, 96862, 145505, 3932, 90058, 137639, 11470, 53058,
    3516, 3990, 4015, 2556, 53348, 4044, 127950, 3594, 3610, 2588, 2592, 2614, 4048, 86107, 77438,
    145531, 60718, 39284, 71348, 9611, 2698, 204043, 136780, 108941, 125141, 9317, 8969, 92210,
    134392, 33821, 3263, 3772, 3807, 3366, 20264, 234659, 109401, 66196, 68178, 39944, 135929,
    3946, 54013, 3977, 61918, 90087, 4027, 11709, 164686, 237450, 74420, 170768, 27046, 220629,
    221463, 12277, 194821, 12350, 157581, 4160, 88400, 35924, 4250, 242670, 262594, 109745, 4319,
    262541, 4346, 4357, 4368, 229246, 4405, 4447, 136397, 181131, 177128, 4538, 4556, 223902,
    253053, 4602, 4611, 55255, 235563, 4681, 254306, 229751, 4704, 114690, 237118, 4767, 252394,
    55389, 163630, 55421, 98383, 190892, 261263, 27315, 20918, 182587, 165661, 119614, 5098,
    194179, 5123, 62600, 224497, 5199, 160842, 135233, 264458, 5213, 201052, 5231, 106594, 5260,
    93719, 5274, 244954, 5302, 246222, 201423, 5317, 21087, 21099, 216137, 215277, 175405, 186225,
    5375, 56200, 147105, 5427, 5482, 244653, 252635, 97039, 37076, 5510, 261882, 78539, 5545,
    139383, 223096, 223111, 5552, 5571, 5593, 144100, 5625, 48491, 5637, 123420, 5692, 230685,
    129109, 5727, 194417, 5728, 263032, 5770, 197922, 230040, 230702, 216574, 196251, 178801,
    14646, 206997, 224888, 80430, 216625, 193423, 5788, 242643, 5808, 150752, 67582, 5868, 253233,
    5872, 5903, 264184, 261967, 132201, 5932, 30553, 75640]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [5942, 27547, 132307, 260948, 258392, 6083, 244903, 101449, 6150, 6182, 37501, 174167, 208254,
    94625, 166382, 119330, 6250, 6291, 6320, 243025, 171985, 231985, 37627, 6364, 6377, 6393,
    6406, 57275, 99176, 6431, 132670, 259421, 6493, 6502, 6538, 57534, 6563, 132889, 6597, 6618,
    192995, 6630, 6645, 6665, 6684, 6716, 243085, 6729, 6751, 27707, 98686, 135590, 67703, 154225,
    245096, 205212, 155094, 149706, 221927, 133171, 176125, 57735, 221942, 49570, 220933, 57821,
    77816, 140943, 218153, 196589, 251567, 233021, 251572, 191864, 215652, 126695, 205720, 244832,
    159475, 43391, 254162, 124604, 80648, 202971, 28356, 208688, 95716, 178262, 149780, 124796,
    87339, 162887, 167075, 210709, 162706]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [25016, 59108, 16864, 70301, 22222, 6828, 23974, 59220, 39824, 7052, 28036, 140250, 24035,
    107136, 70671, 17132, 17077, 163975, 65817, 39890, 17020, 33644, 29150, 17320, 17099, 169953,
    7034, 78557, 28456, 24069, 234472, 44216, 22589, 68788, 22769, 79470, 150477, 102124, 203127,
    50610, 189090, 78596, 40922, 203966, 167778, 50898, 96064, 134206, 18351, 59576, 91537, 44487,
    149221, 200669, 231714, 149978, 29620, 167758, 25239, 18227, 17839, 34506, 8020, 96040, 880,
    65853, 17984, 25702, 91675, 50513, 42381, 86079, 40304, 25539, 18538, 225690, 19769, 19821,
    109111, 98039, 41442, 96331, 105954, 35210, 109506, 18892, 40995, 134447, 237461, 86395, 9073,
    134448, 19664, 19014, 32193, 151837, 2170, 42598, 32447, 155835, 29997, 195403, 19795, 40057,
    221022, 241010, 183242, 46766, 102514, 211263, 96559, 61688, 190187, 11116, 89964, 61133,
    102807, 47508, 213040, 217015, 175300, 43979, 44005, 11690, 128822, 127461, 29017, 82142,
    38628, 120391, 1823, 1866, 192277, 129514, 125232, 149324, 129825, 168459, 10864, 34716,
    73518, 32416, 60463, 19125, 80855, 19136, 125562, 19155, 163758, 248393, 34778, 155418,
    152004, 19909, 25809, 19935, 81199, 151166, 96515, 228027, 52674, 118482, 92684, 10148, 20165,
    160436, 92791, 10179, 96772, 196955, 53953, 127890, 183338, 179991, 105983, 31039, 42748,
    101853, 26852, 20345, 54066, 41551, 82548, 226494, 18842, 39969, 127973, 165097, 9595, 185419,
    115819, 117929, 103173, 176999, 148016, 165166, 136409, 99804, 255567, 264222, 5380, 197880,
    98837, 251302, 143906, 245964, 21459, 241269, 97083, 56551, 94138, 75438, 75540, 75576, 62996,
    14895, 5910, 33061, 227780, 229262, 249691, 166344, 119140, 195184, 6316, 210045, 43251,
    235121, 6339, 101814, 156428, 258632, 43304, 113700, 132867, 230208, 244473, 247196, 154096,
    208460, 43344, 118658, 139963, 169283, 49383, 257629, 149720, 254647, 215472, 258860, 220166,
    205937, 154396, 16008, 33395, 42170, 205547, 223861, 241162]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [167716, 22227, 63739, 77892, 22380, 24014, 81324, 179031, 135855, 25121, 328, 30913, 16972,
    22713, 7706, 81047, 63911, 17295, 17237, 81408, 34442, 31422, 64977, 95948, 7157, 28941,
    100170, 18252, 18333, 7993, 86485, 34517, 17903, 29562, 99378, 26494, 9241, 121944, 92721,
    10140, 82013, 108753, 43923, 17413, 24118, 34534, 18060, 60121, 18150, 8698, 164322, 8707,
    35292, 26498, 163730, 34998, 34799, 107231, 9881, 178427, 10969, 141349, 19344, 92903, 187895,
    11491, 100307, 35973, 192712, 260030, 242478, 13897, 21068, 43103, 181572, 174786, 117159,
    217969, 233765, 133105]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [167716, 67955, 77892, 22380, 7139, 16826, 38508, 120330, 158453, 28414, 124871, 76850, 70622,
    29601, 63911, 114174, 22713, 7157, 488, 163668, 33568, 6843, 6913, 17295, 192221, 25350,
    40509, 40770, 31422, 17305, 399, 86182, 46504, 184280, 91491, 17116, 120787, 34442, 34517,
    136069, 70986, 66349, 91915, 61103, 115383, 115715, 117872, 82013, 29468, 96204, 38716, 51096,
    19568, 1209, 128751, 65381, 102449, 108016, 107093, 9098, 2012, 69438, 1632, 45751, 45773,
    45847, 9239, 121945, 84706, 11081, 61733, 35432, 11295, 109342, 158582, 43721, 145685, 183358,
    42758, 187895, 131472, 239963]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [167716, 67955, 33529, 7139, 28496, 120330, 24014, 76850, 127366, 25121, 17275, 135855, 78658,
    70622, 225606, 163668, 31422, 65826, 192221, 40425, 22713, 488, 34041, 60121, 25350, 43923,
    107929, 17903, 101931, 59300, 17116, 7013, 86182, 124894, 33568, 8134, 70986, 184280, 108753,
    50338, 29468, 51249, 34517, 108540, 66349, 91915, 26753, 82050, 91491, 51096, 50530, 7781,
    18252, 91642, 65051, 18060, 86485, 25713, 128751, 18146, 102457, 73282, 8698, 89823, 2012,
    99434, 25660, 9241, 84706, 10969, 115383, 11081, 43721, 187895, 178495, 136956, 213343,
    239963, 181572, 259063, 166582]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22227, 42309, 77892, 22380, 16826, 38508, 6843, 44248, 124871, 28414, 17043, 179031, 17413,
    76850, 17305, 328, 24520, 29601, 44877, 6913, 22465, 7157, 63911, 127366, 6911, 17295, 399,
    45196, 163668, 7706, 73057, 46504, 192221, 64977, 179150, 176638, 34799, 38716, 19568, 18899,
    174481, 24118, 25385, 120787, 18333, 120808, 34470, 34442, 40031, 45773, 26498, 42254, 61103,
    216919, 184280, 43721, 82013, 29468, 28941, 43449, 1049, 129361, 18060, 7993, 22755, 33568,
    18150, 70986, 34953, 134490, 1632, 35253, 35292, 26494, 29982, 178427, 10961, 54386, 53716,
    61733, 92721, 74269, 19344, 30080, 121974, 10298, 92901, 145685, 71598, 11491, 126991, 216350,
    242478, 13897, 21068, 178745, 222988, 239944, 148544, 174786, 252140, 37398, 236343, 264097,
    21675, 83644, 180694, 133500]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [167716, 59108, 25041, 6843, 16826, 77892, 7147, 158453, 31763, 22676, 124871, 44410, 76850, 95,
    6911, 22415, 22696, 120330, 127366, 39894, 107144, 114174, 39824, 192221, 17004, 28414, 23997,
    91491, 17020, 29468, 31422, 17295, 95948, 44216, 125, 34041, 86138, 81373, 187755, 42350,
    81040, 38508, 59803, 201248, 40922, 134206, 231712, 77909, 38491, 17116, 50513, 17179, 33568,
    60082, 488, 29601, 64961, 97903, 880, 64279, 149221, 163668, 120581, 156352, 80825, 399,
    51096, 120787, 189729, 17819, 180174, 70986, 118263, 80750, 24159, 44551, 38640, 86254, 44692,
    26014, 154685, 115383, 18183, 96040, 86182, 86079, 38628, 17984, 7636, 91864, 2105, 217337,
    232243, 20017, 241221, 18892, 1049, 1209, 17592, 24335, 1335, 29481, 120803, 135960, 102449,
    52401, 237596, 107093, 9098, 19014, 45706, 45336, 66349, 29982, 99019, 46504, 9212, 225690,
    105920, 121012, 91915, 125600, 81195, 198237, 138586, 96515, 176726, 29829, 46142, 151181,
    142174, 87837, 98785, 147663, 66884, 68876, 10062, 35432, 11858, 69556, 11212, 117872, 47041,
    122010, 26873, 96204, 50530, 1095, 25385, 32064, 112377, 69057, 22755, 65381, 197566, 1823,
    121764, 127737, 184471, 134448, 2012, 69438, 42454, 45759, 42598, 29997, 163758, 42254, 9262,
    32139, 121945, 11812, 230405, 84882, 82229, 82250, 164942, 109111, 54386, 61133, 61733,
    100430, 3116, 89930, 47508, 35818, 115715, 43674, 11295, 10179, 109342, 196955, 85857, 29858,
    109384, 127890, 127905, 43721, 145685, 197783, 183358, 42758, 20345, 121522, 173175, 82017,
    61979, 173197, 180988, 165109, 229146, 214863, 165166, 261218, 251886, 262006, 12468, 4295,
    263060, 236376, 175619, 249054, 106125, 204429, 255567, 181489, 55890, 251292, 114817, 211428,
    208947, 21302, 245964, 234243, 149562, 132099, 178887, 178909, 212657, 230112, 177859, 230562,
    195184, 94690, 6339, 94774, 211921, 233791, 76106, 149712, 199777, 230767, 223347, 133347,
    220162]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [67955, 6828, 22222, 23974, 33529, 126883, 70301, 17275, 33644, 7034, 29124, 70622, 6913, 63987,
    39864, 44616, 22465, 50683, 22713, 31330, 59576, 28036, 18351, 25713, 50610, 200669, 78678,
    127524, 82013, 43979, 101969, 42381, 34517, 25332, 9137, 92049, 61103, 149377, 160436, 183342,
    105983, 44005, 187895, 5380, 239963, 5910, 227780, 119140, 162655]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [67955, 22222, 33529, 23974, 126883, 70301, 17275, 118218, 6986, 59198, 22748, 29124, 6913,
    70622, 31330, 39864, 34224, 22465, 63863, 164221, 25267, 59495, 28953, 167275, 187348, 63987,
    70317, 40450, 18326, 129361, 18067, 25713, 65981, 44653, 45300, 78740, 101969, 38735, 89690,
    34442, 25332, 7836, 213249, 170267, 51944, 71394, 92049, 18603, 73841, 175213, 187895, 229651,
    166106, 119140, 181930, 141020]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [67955, 22222, 33529, 23974, 70301, 17275, 7034, 6986, 33644, 63987, 25267, 70622, 39864, 63863,
    50683, 44653, 25350, 22713, 95887, 31330, 50610, 128751, 65981, 28953, 44243, 18326, 89690,
    25713, 135913, 167275, 127524, 79789, 78740, 101969, 42381, 91642, 40995, 115170, 59576,
    200669, 34517, 25332, 25631, 213249, 78391, 71394, 9137, 105983, 61807, 187895, 106015,
    145963, 239963, 186423, 5910, 119140, 43841, 162655, 141020]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [6861, 24005, 6828, 22274, 67955, 22380, 126883, 23974, 22748, 59198, 63863, 25267, 29124,
    78281, 22465, 6913, 40450, 129361, 7836, 92049, 9949, 82192, 155892, 82013, 43979, 44344,
    167820, 78740, 45300, 121244, 19795, 18603, 178427, 73841, 61144, 150379, 175213, 203495,
    183342, 61807, 261660, 242042, 13768, 199498, 166106, 163213, 257995, 227780, 181930, 141020]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [167716, 70301, 33529, 67955, 22222, 23974, 6843, 7147, 40770, 7052, 39890, 40509, 6986, 44410,
    7013, 22713, 76850, 120330, 28456, 31763, 17116, 22589, 29150, 17275, 7034, 25121, 78658, 488,
    22676, 44216, 65826, 95948, 29468, 127366, 150477, 70622, 192221, 96064, 125, 38491, 17020,
    34041, 39990, 40425, 81373, 201250, 40922, 33568, 114174, 50610, 50683, 189090, 7577, 163668,
    25332, 91491, 31422, 17132, 33644, 118282, 128751, 70986, 101931, 70632, 118263, 31330, 86182,
    91642, 59576, 50654, 44653, 97923, 50513, 65853, 38628, 86485, 135913, 29620, 34517, 25350,
    46504, 115383, 96040, 7781, 40995, 120787, 1209, 17984, 25539, 91864, 24331, 65051, 25702,
    135958, 102449, 225690, 18892, 18183, 50530, 86079, 115170, 78387, 184471, 146447, 237596,
    8707, 108540, 69438, 66349, 29982, 105920, 91915, 195403, 107751, 239007, 11808, 84706,
    241221, 29829, 87837, 98785, 61133, 3116, 66884, 141349, 10150, 115715, 11295, 112518, 183358,
    256255, 187895, 101969, 43475, 1335, 98175, 91675, 120869, 18067, 25713, 18447, 38927, 127737,
    125232, 9098, 19014, 2012, 9137, 34716, 32193, 45706, 2170, 73518, 122301, 45751, 80855,
    19136, 1720, 121012, 29997, 9239, 145559, 32139, 221022, 121945, 19258, 96454, 198237, 232243,
    96515, 151181, 96294, 137621, 138433, 11081, 68876, 11848, 11227, 213040, 109342, 72530,
    107819, 105983, 85050, 40153, 121522, 54066, 106015, 115819, 165166, 4295, 130618, 236737,
    68690, 142823, 5111, 98455, 98837, 234979, 143906, 239963, 181572, 234243, 252730, 131983,
    186423, 228572, 163335, 132099, 5910, 212661, 112781, 229262, 235102, 171928, 144444, 119140,
    6306, 235121, 43841, 101814, 191716, 149720, 158856, 196470, 220958, 162655, 133347]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [59108, 24014, 28496, 28036, 39824, 59220, 59214, 38508, 167778, 7706, 8134, 167275, 163975,
    168807, 17839, 60121, 61151, 59783, 18351, 124894, 231714, 145637, 46766, 190187, 42758,
    50338, 43923, 95887, 100155, 17592, 51249, 73282, 86395, 231298, 134448, 19769, 23411, 92303,
    228027, 11061, 109111, 30124, 118541, 54033, 119380, 82050, 41551, 178495, 136956, 148016,
    255567, 211472, 94022, 151637, 204897, 201457, 75540, 227780]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [16826, 39824, 22415, 72411, 17295, 25041, 44243, 38508, 65981, 60121, 86138, 187755, 167275,
    17179, 189729, 125161, 225606, 34295, 7706, 42350, 78009, 231712, 61151, 399, 95887, 1049,
    880, 64279, 18326, 120803, 59803, 149221, 115136, 41060, 213249, 73282, 79789, 154685, 176726,
    109111, 127905, 26873, 41330, 168807, 17592, 125065, 86240, 237461, 127524, 71394, 42454,
    65410, 99019, 51821, 127578, 219203, 225297, 96597, 47508, 35432, 115561, 109037, 42758,
    192452, 224392, 165109, 261218, 263060, 82905, 12972, 204429, 145963, 94022, 177859, 240312,
    223347]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [29123, 24014, 95797, 28036, 25041, 59214, 167778, 7706, 8134, 17839, 115136, 60121, 79789,
    99019, 61151, 22381, 43923, 95887, 59783, 18326, 7998, 91754, 73282, 121747, 86395, 46766,
    11061, 54033, 100155, 17787, 7636, 120803, 118234, 124894, 86240, 41060, 117744, 134448,
    127524, 65410, 51821, 145637, 19769, 127594, 23411, 101148, 85857, 118541, 114580, 125718,
    96367, 109037, 42758, 119380, 224392, 206520, 145963, 211472, 123020, 94022, 204897, 245445,
    240312, 223347]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [59108, 77892, 16826, 28036, 39824, 124871, 59220, 59214, 38508, 187755, 78009, 25041, 6911,
    22415, 17295, 167778, 60121, 225606, 42350, 80825, 399, 1049, 880, 64279, 18351, 59803,
    149221, 231712, 99019, 19769, 46766, 26873, 1095, 17592, 86240, 237461, 231298, 134448,
    127524, 42598, 183242, 219203, 109111, 47508, 35432, 85857, 127905, 42758, 82017, 165109,
    148020, 12468, 263060, 255567, 75540, 227780, 230562, 223347]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [167716, 59108, 29124, 6843, 22380, 22274, 23974, 6828, 16826, 77892, 7147, 126883, 31767,
    158453, 76850, 28036, 6911, 107144, 38508, 39890, 6913, 39824, 28414, 17305, 24069, 22415,
    17320, 187755, 28456, 86138, 29468, 201248, 29601, 22748, 25385, 164129, 91537, 44616, 44877,
    17295, 45196, 81407, 22465, 40450, 18351, 34220, 163668, 134198, 78678, 28446, 44216, 149221,
    33568, 70338, 44344, 167778, 399, 38716, 19568, 120787, 22755, 176638, 34506, 66655, 34442,
    233201, 70986, 115383, 96040, 17592, 129361, 40031, 108016, 134468, 92049, 114472, 142174,
    96559, 54386, 98785, 184280, 98039, 68866, 10062, 25520, 17984, 24335, 25702, 135960, 89874,
    121244, 155835, 29997, 34799, 121432, 11812, 151166, 61103, 149377, 230405, 9949, 112494,
    102807, 35791, 150377, 47508, 35432, 213040, 184289, 155892, 158582, 82401, 43721, 82013,
    43979, 71598, 180988, 43475, 1095, 40995, 65381, 102449, 197566, 108900, 1866, 237461, 86394,
    134448, 107093, 140341, 1632, 42598, 80855, 66341, 46518, 125296, 45847, 28537, 163758, 42254,
    19795, 121945, 183242, 178427, 225297, 29829, 84890, 61133, 61144, 100430, 106713, 175213,
    19327, 19341, 74269, 160436, 53778, 200919, 52843, 30080, 114334, 136130, 85857, 86589,
    127890, 105983, 11413, 42744, 26852, 173175, 41551, 157523, 170854, 214863, 251886, 12468,
    136409, 13618, 232450, 32773, 236376, 231447, 241580, 255567, 263625, 204489, 98455, 264222,
    226676, 178745, 193908, 159524, 254544, 211516, 239944, 234243, 244400, 199498, 163319,
    163213, 178909, 188501, 257995, 227780, 166344, 195184, 94690, 111752, 57937, 83811, 16008]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [16864, 25016, 59220, 64977, 22589, 17020, 7157, 127366, 44203, 34003, 179031, 17132, 40922,
    158437, 33995, 50896, 78281, 192221, 17413, 7052, 179150, 78557, 179092, 18538, 174481, 18227,
    34470, 8020, 18150, 84438, 125508, 175300, 50513, 18899, 95900, 24118, 34591, 24520, 18067,
    17513, 50610, 167758, 19014, 35253, 19077, 26494, 19821, 18603, 46061, 40061, 152004, 102514,
    68398, 92721, 20165, 19344, 10298, 53953, 26252, 91470, 236686, 165166, 216355, 226662,
    242476, 13897, 103985, 209442, 5380, 245964, 252140, 6339, 246894]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [6861, 24005, 25041, 44203, 95, 95948, 40922, 33995, 22676, 78281, 63863, 156352, 158437, 77909,
    192221, 97903, 25267, 180174, 84438, 7836, 34003, 78740, 120581, 34470, 44692, 80825, 23997,
    50513, 51096, 81373, 26014, 35253, 125600, 82192, 115715, 95900, 24118, 80750, 1209, 64279,
    91864, 112377, 168459, 19014, 45759, 18603, 182270, 138586, 96515, 82250, 164942, 203495,
    47041, 20189, 10179, 172975, 53953, 91470, 261660, 263060, 13897, 143507, 42970, 245964,
    215352, 233791, 76106, 230767]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22222, 70301, 25041, 22589, 59220, 25016, 95, 17020, 40922, 17132, 120330, 50898, 127366,
    192221, 77909, 95948, 31422, 51096, 64279, 200669, 87837, 22676, 63987, 97903, 18067, 50610,
    38640, 80825, 115715, 117872, 50513, 18892, 96204, 24118, 80750, 18227, 44692, 9098, 19014,
    26014, 73518, 45759, 105920, 91915, 18603, 147663, 20165, 11295, 10179, 175300, 53953, 165166,
    13897, 5380, 245964, 230112, 6339, 149720, 254647]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [24005, 189694, 25016, 64977, 44203, 34003, 17413, 179031, 7053, 33995, 22676, 78281, 77909,
    158437, 97903, 81353, 25283, 34470, 7873, 136069, 44692, 64279, 81385, 50896, 120581, 7836,
    78736, 38602, 174481, 1209, 179150, 179092, 78581, 180174, 84438, 176695, 35766, 23999, 59495,
    18899, 95900, 24118, 34591, 72919, 24520, 80825, 157253, 35253, 26494, 45759, 19717, 30988,
    18603, 182270, 121383, 82192, 203495, 92721, 20165, 20189, 175300, 41498, 26252, 91470,
    236686, 165166, 188940, 216355, 204429, 13897, 103985, 209442, 207934, 149629, 252140, 112758,
    215352, 76106]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [167716, 67955, 70301, 33529, 41983, 24014, 22381, 23997, 125, 59214, 22713, 17132, 59316, 6950,
    33624, 187, 114174, 7013, 31422, 221, 59220, 22462, 22589, 65826, 17020, 25121, 184567, 17158,
    33644, 144, 188286, 28036, 167778, 76872, 43923, 29150, 50635, 128751, 43411, 70653, 72392,
    17455, 59576, 7530, 7695, 7353, 96064, 124894, 33698, 124947, 107929, 31920, 207057, 203140,
    44535, 31977, 68625, 146793, 7942, 1350, 96214, 18913, 159432, 193057, 24283, 136751, 101969,
    8134, 23225, 17914, 60121, 168407, 31522, 98766, 134071, 7781, 34517, 17903, 8178, 100170,
    17592, 17642, 17839, 18265, 28203, 44939, 115170, 91649, 59783, 65853, 1125, 25702, 7257,
    125031, 29562, 1076, 24331, 18060, 84829, 72475, 43951, 43817, 17984, 91864, 42381, 25539,
    129335, 40995, 18252, 29481, 10842, 60781, 1829, 179043, 180790, 164322, 125232, 9239, 92277,
    201992, 26602, 38624, 248590, 34622, 1823, 1448, 86395, 250058, 129514, 2752, 38667, 2769,
    3718, 100994, 19782, 19821, 24655, 146702, 169495, 81628, 19258, 8614, 96446, 241179, 9817,
    92210, 176282, 69220, 35475, 187844, 248438, 185158, 10330, 68891, 125730, 87956, 9549, 34605,
    77144, 99378, 19664, 19014, 2012, 32090, 192334, 212475, 32403, 60463, 18545, 19136, 45416,
    2260, 26513, 142364, 23055, 248393, 23411, 221022, 219197, 152004, 46766, 196936, 96515,
    10969, 87837, 183155, 92674, 174040, 129673, 28234, 10150, 46999, 11295, 92791, 96789, 112518,
    211213, 96848, 66120, 10309, 96367, 101845, 40137, 10381, 4015, 142210, 64535, 2556, 93342,
    127144, 175999, 61301, 197566, 120376, 149300, 134448, 179793, 155388, 2085, 19077, 2854,
    2874, 9172, 73518, 2233, 189863, 105920, 180957, 19769, 151991, 19276, 19877, 134710, 46782,
    92600, 19941, 84706, 109592, 61111, 218622, 47418, 20143, 77334, 138456, 118482, 41409, 33811,
    240363, 20186, 182424, 109384, 66196, 118558, 101245, 121514, 105969, 3916, 44005, 119380,
    102892, 243628, 19429, 151245, 82050, 11522, 100536, 11538, 125366, 220800, 99491, 12006,
    60622, 234484, 175956, 130120, 53264, 170630, 18803, 241523, 121632, 9073, 32193, 2186,
    122301, 182242, 1720, 19155, 32057, 81788, 198237, 117839, 96294, 129977, 9986, 159821, 52233,
    217015, 11912, 127623, 3328, 118541, 47163, 92844, 145678, 96842, 54076, 32683, 127177, 24454,
    103077, 217490, 130341, 204084, 242251, 239850, 27046, 180021, 136956, 257875, 74487, 170846,
    256989, 54717, 220664, 231331, 12342, 116011, 248696, 138612, 256775, 116053, 190424, 263932,
    136982, 116116, 116132, 190475, 183843, 242670, 210940, 257501, 248167, 251416, 27117, 265312,
    4447, 136397, 251147, 130636, 12649, 39374, 248718, 214902, 114677, 249439, 122526, 204245,
    171075, 171110, 23622, 136149, 27185, 208892, 229751, 159634, 74750, 241561, 130873, 90401,
    127229, 248802, 248827, 181334, 152579, 135209, 245293, 246167, 206568, 190721, 192814, 20776,
    141229, 202267, 13302, 99804, 108297, 261687, 224497, 258109, 5213, 245660, 93616, 215231,
    93673, 55984, 21167, 143774, 197880, 244812, 98837, 37034, 241663, 244334, 97039, 196185,
    255099, 143906, 110958, 123079, 228507, 263306, 208008, 94044, 199396, 250383, 14300, 114056,
    110992, 161183, 14331, 32899, 244350, 106176, 14355, 165952, 32932, 131706, 107457, 230909,
    191279, 188699, 75443, 56697, 206642, 249146, 104358, 186423, 14777, 161442, 139562, 198148,
    193423, 104406, 101385, 62996, 48852, 14896, 98857, 148599, 177818]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [14949, 148626, 5942, 161521, 15046, 244903, 101449, 41683, 48996, 175233, 94530, 15142, 238440,
    106242, 23756, 166382, 119140, 6306, 132544, 229217, 132591, 235121, 43841, 6457, 132662,
    233765, 140012, 154251, 149712, 221927, 97299, 245017, 133218, 97322, 180462, 220933, 196539,
    173516, 49691, 33346, 254226, 218153, 226133, 89026, 262935, 178071, 251480, 133471, 58040,
    16010, 148914, 49842, 37911, 98710, 95422, 105431, 16185, 191897, 124357, 262727, 182067,
    233117, 201697, 37992, 33463, 63550, 133691, 33479, 16441, 21910, 21939, 79437, 245055,
    250031, 58572, 58603, 38228, 63645, 38243, 263713, 249395, 223464, 133789, 124496, 231676,
    41914, 261842, 24988, 244017, 187193, 105684, 192149, 22047, 145288, 232230]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [32, 16864, 6832, 29123, 56, 27930, 22222, 25016, 169378, 6800, 7139, 70571, 38495, 150449,
    6986, 464, 63911, 72636, 50376, 7034, 31301, 6884, 6870, 120541, 50513, 167207, 7068, 180723,
    7052, 64002, 488, 213125, 118228, 59448, 24509, 7477, 72460, 7813, 33721, 179031, 120712,
    44583, 22677, 7754, 45175, 91534, 197576, 33568, 89742, 17116, 22646, 163668, 28481, 120698,
    17004, 22727, 378, 18024, 65940, 65051, 65963, 28674, 18146, 32022, 91765, 76930, 90727,
    61151, 95964, 7637, 1244, 23276, 98183, 32036, 134496, 92357, 11055, 73436, 11061, 32522,
    46887, 26746, 92726, 11478, 8436, 18366, 1319, 137812, 117737, 9059, 92135, 108892, 43546,
    29980, 170376, 9859, 9881, 92581, 176845, 113646, 19296, 106744, 74230, 11135, 68647, 11181,
    92748, 32560, 147668, 41477, 19382, 114580, 122021, 10390, 117905, 32649, 146935, 33759,
    100155, 68011, 102449, 18447, 176654, 8486, 117805, 64372, 219182, 102687, 101702, 168459,
    2050, 35293, 32416, 2214, 66341, 217121, 26498, 2306, 40033, 121345, 61508, 89761, 52548,
    73383, 96506, 101665, 86620, 164751, 11008, 188855, 3046, 115388, 11081, 178461, 141417,
    10160, 92777, 20202, 92425, 53815, 53844, 96755, 164623, 23113, 92469, 11338, 10246, 99651,
    106085, 170609, 11978, 103098, 185460, 156457, 116047, 103417, 109779, 261441, 219360, 12812,
    4667, 245618, 103572, 193173, 157947, 106604, 14188, 112983, 264694, 14976, 123645, 206686,
    128347, 253556, 132992, 147228, 242120, 254647, 260333, 33373, 33391, 16054, 255776, 202829,
    33440, 16330, 95548, 58337, 16394, 187055, 182168]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [65, 22662, 6828, 7157, 28163, 64059, 108753, 28457, 17295, 29571, 22464, 172733, 50289, 126865,
    41047, 108795, 183005, 115040, 65102, 73057, 40469, 34351, 78289, 118317, 169332, 107192,
    7733, 120834, 68084, 60301, 31814, 184609, 7600, 175838, 34454, 32223, 73886, 135, 97631,
    28568, 66267, 45038, 23199, 25447, 7244, 127453, 117719, 119201, 89816, 91875, 99359, 91974,
    26581, 170401, 8982, 9352, 9910, 10053, 33839, 98345, 185329, 2432, 120098, 82436, 103320,
    130505, 265228, 39358, 5442, 5910, 104774, 95078, 33242, 15669, 137321, 100141, 105563,
    256296]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [23974, 23961, 95797, 416, 313, 6828, 29351, 44440, 50610, 68328, 78658, 169338, 70622, 40425,
    50289, 70632, 198, 96204, 34351, 120569, 3097, 63883, 22464, 41047, 91675, 40922, 127453,
    73028, 11227, 47588, 24069, 51096, 26376, 68843, 95990, 45038, 115040, 117727, 78387, 1908,
    91875, 164478, 77074, 92262, 84566, 88087, 20247, 185329, 2432, 184315, 154773, 82763, 213412,
    255567, 37084, 5910, 98080, 101544, 100141]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [33945, 65, 95797, 28163, 29351, 70632, 50610, 29571, 22464, 172733, 59359, 34164, 50289,
    126865, 40425, 41047, 17547, 107192, 175838, 34454, 64059, 68084, 78289, 115040, 127453,
    65102, 137, 24069, 96204, 135913, 119988, 92262, 170401, 11227, 82436, 28568, 95990, 45038,
    1228, 98141, 60301, 34351, 117727, 91875, 91974, 164478, 19795, 9910, 33839, 98345, 99589,
    184315, 92807, 154773, 237266, 243867, 179266, 96886, 265228, 231959, 56247, 5442, 98872,
    6032, 101544, 100141, 246923, 159378]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [59108, 6828, 416, 7157, 44440, 313, 64977, 70622, 28163, 64059, 68328, 17295, 50610, 126865,
    29571, 169332, 172733, 40425, 28456, 108753, 31814, 7097, 7600, 45506, 7733, 68843, 34510,
    175838, 65102, 17760, 19856, 2432, 24069, 28568, 66267, 45038, 25447, 7244, 91675, 40922,
    59533, 145462, 91875, 1593, 114361, 151837, 2944, 164478, 225633, 170401, 8982, 9352, 9910,
    10053, 185329, 99604, 154773, 52946, 183338, 97686, 82763, 103320, 21302, 5910, 104774, 98080,
    33242, 15669, 101544, 180542, 186968, 100141, 105563]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 23961, 167117, 25003, 23974, 22222, 29123, 7147, 28456, 145450, 31209, 7034, 76850, 167826,
    178289, 89677, 6986, 78658, 7052, 38491, 44216, 313, 454, 187731, 39890, 277, 29468, 120330,
    17116, 22464, 250, 70632, 488, 70622, 34041, 127366, 40425, 27988, 105, 31763, 44440, 50654,
    150477, 192221, 50610, 118234, 163668, 135913, 33974, 44653, 40922, 40947, 7706, 33568,
    115136, 101931, 198, 68328, 80696, 45074, 179847, 28674, 91491, 95948, 95887, 118298, 50530,
    184590, 39990, 7577, 604, 167275, 24069, 1257, 129316, 42065, 81373, 203966, 112928, 156561,
    42204, 61151, 95964, 29217, 120787, 18366, 1315, 1228, 60301, 68011, 65051, 128635, 137812,
    73282, 66341, 29982, 34127, 26376, 68423, 91642, 906, 135958, 102457, 78387, 1908, 8707,
    134655, 1735, 99247, 91915, 195403, 138552, 188824, 96454, 46791, 182310, 211263, 101176,
    11061, 11081, 3097, 80977, 242768, 11227, 11246, 20247, 87918, 114580, 130071, 90058, 170609,
    179553, 1157, 100155, 168807, 96415, 91675, 120869, 18067, 25713, 73252, 18447, 117727,
    117737, 9648, 136780, 1583, 194063, 69438, 198850, 35293, 3699, 140358, 60935, 80855, 65437,
    53540, 164478, 77074, 39909, 203768, 109218, 76962, 40680, 9317, 8973, 84566, 73383, 115507,
    134394, 78951, 96538, 151181, 80946, 61133, 130044, 26744, 147668, 115715, 96726, 203466,
    135929, 130229, 54033, 61918, 40153, 113931, 243867, 237450, 170768, 206520, 220629, 86830,
    194821, 243323, 165166, 135061, 12601, 188054, 177148, 181206, 4667, 68690, 194872, 4767,
    142823, 199167, 5111, 231942, 257867, 211472, 228430, 37084, 253084, 151637, 252730, 131983,
    5910, 235055, 132338, 43251, 154225, 149706, 221907, 33323, 235184, 162655, 33391]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [16864, 6800, 169378, 464, 6884, 146639, 230, 416, 50376, 180723, 7341, 95797, 63911, 179031,
    167207, 378, 117549, 7398, 97918, 127453, 22727, 172804, 46397, 45175, 34351, 96227, 28481,
    149972, 121747, 8525, 101117, 3446, 33759, 1244, 41060, 176654, 2050, 154682, 40033, 97584,
    61508, 129909, 46814, 20069, 113919, 92748, 32560, 92469, 225291, 148016, 219360, 181178,
    145963, 75540, 14976, 6032, 232833, 254647]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [6843, 70, 25041, 464, 95797, 230, 378, 189090, 192238, 117549, 25332, 141831, 129561, 121747,
    115383, 57, 44235, 118263, 1791, 18326, 7998, 42082, 99019, 225690, 2307, 137621, 98785, 3446,
    43475, 17787, 129360, 120803, 614, 201250, 86240, 41060, 121145, 8525, 198337, 65410, 125547,
    45876, 97584, 61508, 127594, 11808, 92398, 46814, 130185, 9423, 70384, 101148, 109401, 92469,
    224392, 217505, 177221, 145963, 123020, 144444, 191716, 240312, 247566, 223347]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [169378, 6884, 167207, 43427, 179031, 95797, 70699, 50376, 141769, 117549, 64002, 180723, 97923,
    68787, 34541, 7189, 7398, 141247, 189090, 7341, 97918, 149972, 115383, 22727, 118263, 172804,
    46397, 17787, 7998, 34351, 96227, 28481, 86240, 25332, 129561, 231305, 120981, 225690, 129909,
    101117, 113919, 92942, 134426, 164205, 1244, 98175, 41060, 121747, 121145, 42434, 40033,
    97584, 98026, 127594, 23086, 46814, 130185, 73568, 101148, 138465, 92748, 32560, 40109,
    225291, 106085, 252571, 145963, 123020, 56792, 97114, 210461, 6032, 232833, 247566, 137321,
    223347]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [16864, 70, 59300, 464, 6884, 230, 416, 50376, 378, 189090, 192238, 97923, 135855, 98175,
    117549, 141831, 115383, 1791, 45175, 614, 149978, 198337, 46814, 35331, 3446, 168394, 44235,
    118263, 43475, 1244, 188757, 8525, 121863, 125547, 225690, 154682, 2307, 61508, 70384, 137621,
    188855, 197610, 113919, 98785, 230392, 109401, 100307, 148016, 219360, 236737, 177221, 12949,
    75540, 259063, 99176, 191716, 247566, 254647]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 16864, 95797, 29123, 169378, 6800, 7147, 150449, 38491, 146639, 22464, 167826, 6986, 63911,
    29351, 167207, 91516, 78658, 70622, 7038, 72636, 33974, 6884, 44344, 40425, 6870, 137, 101931,
    44440, 488, 179031, 198, 70632, 17116, 105, 150477, 64002, 7398, 180723, 135913, 34356, 50376,
    96227, 50610, 118228, 91526, 149972, 50289, 31763, 44216, 68787, 24069, 163668, 33674, 29468,
    213125, 102053, 41047, 172804, 34351, 78289, 34164, 28481, 33568, 127453, 22727, 96204, 7189,
    65051, 28674, 867, 34454, 95887, 95990, 137831, 84367, 115040, 41062, 73028, 231305, 92262,
    61151, 95964, 34127, 68423, 184590, 1228, 129312, 129360, 137812, 3677, 101021, 113931,
    179553, 93317, 26376, 46397, 17787, 96415, 24541, 1319, 1244, 60301, 135958, 102457, 42204,
    218664, 73282, 121747, 78387, 9648, 1908, 119988, 66341, 29980, 100789, 138552, 164478, 77074,
    121345, 76962, 183564, 101117, 142290, 11061, 3097, 88087, 192600, 119552, 96634, 26744,
    242772, 92726, 92748, 99589, 47588, 52963, 135929, 40153, 170609, 92942, 85110, 237266,
    243867, 11478, 51096, 44996, 24509, 33759, 91642, 119685, 98141, 65963, 176654, 117727,
    117737, 8486, 129830, 101702, 35293, 3699, 225143, 2214, 217121, 96260, 99247, 65437, 61508,
    203768, 23086, 96454, 138129, 176845, 129909, 96506, 93183, 46814, 182310, 106744, 20069,
    87811, 81801, 96538, 164751, 92621, 164945, 3046, 101176, 11081, 32522, 113919, 30066, 64242,
    32560, 11227, 179522, 20247, 184315, 113411, 96726, 121994, 92469, 3388, 114580, 24433, 11978,
    117905, 179266, 96886, 103098, 185460, 130405, 54734, 82763, 243323, 260191, 103417, 135061,
    213412, 252571, 181178, 224050, 4667, 103834, 257867, 145963, 231959, 56247, 5442, 128149,
    37076, 112983, 97114, 264694, 5910, 235055, 166206, 14976, 6032, 99154, 232833, 67680, 101544,
    198619, 246894, 254647, 137321, 137337, 105285, 263642, 95320, 111845, 95548, 262246, 206235]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [33945, 65, 25016, 27930, 25003, 56, 70571, 22222, 59448, 22310, 59359, 17547, 6832, 172733,
    22677, 31301, 7754, 7637, 107192, 92357, 9859, 9881, 19296, 82436, 32649, 17004, 59400, 68080,
    91875, 168459, 19200, 170376, 66407, 102518, 115388, 97637, 141417, 33839, 11171, 99651,
    156457, 54834, 109779, 219360, 245618, 265496, 97010, 98872, 212290, 248092]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [25003, 23974, 167117, 22222, 23961, 187731, 39890, 76850, 80696, 63883, 17547, 127366, 118684,
    59359, 7577, 40947, 203966, 89677, 118298, 118263, 40922, 179847, 141769, 169469, 70699, 7998,
    120869, 81442, 81373, 97923, 129561, 97584, 1157, 68080, 50530, 1033, 906, 68011, 120569, 604,
    115136, 25735, 156561, 120981, 91919, 98026, 39909, 66407, 73383, 78951, 211263, 170768,
    194821, 165166, 4767, 5111, 265496, 221907, 223347]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25003, 23974, 167117, 22222, 70571, 23961, 187731, 39778, 76850, 22310, 59448, 6832, 31301,
    127366, 118298, 118684, 31780, 22677, 59359, 31353, 17547, 97631, 17840, 169469, 97923, 63883,
    59177, 7754, 7637, 7998, 91675, 120869, 7577, 141769, 19200, 1157, 68080, 919, 81442, 115136,
    107192, 76930, 91875, 120981, 71260, 96147, 98026, 92357, 211263, 97637, 141417, 170768,
    54834, 150091, 265496, 97010]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25003, 25016, 23974, 22222, 167117, 70571, 23961, 187731, 80696, 39890, 6832, 127366, 63883,
    31301, 72460, 118684, 22677, 40947, 89677, 118298, 604, 464, 45175, 120869, 40922, 120569,
    89742, 97584, 9859, 9881, 1157, 1033, 115136, 156561, 39909, 92357, 73383, 102518, 28961,
    211263, 10160, 122021, 146935, 170768, 165166, 219360, 5111, 98080, 221907]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [6828, 16864, 59108, 23961, 23974, 25016, 22222, 416, 6884, 28456, 464, 41106, 180715, 72628,
    68328, 50359, 38545, 135855, 167133, 7034, 44440, 80696, 7068, 454, 24099, 17237, 39890, 7097,
    7052, 50513, 7516, 17116, 313, 17168, 100373, 34041, 201944, 7295, 25574, 50610, 40922, 7706,
    7360, 25350, 378, 27988, 91534, 169338, 45175, 604, 7813, 7391, 28481, 120569, 231714, 149978,
    167231, 112928, 145462, 68843, 18146, 141831, 17760, 95964, 172804, 18366, 1257, 137812,
    18067, 24069, 68423, 1033, 175268, 128635, 73282, 8525, 1593, 45506, 11055, 113919, 3130,
    164771, 10122, 11514, 10602, 26376, 68011, 120391, 176654, 117737, 9059, 8707, 168459, 2050,
    9706, 151837, 140358, 175063, 2307, 40033, 164478, 138372, 125141, 61508, 109218, 40057, 9317,
    9859, 28961, 11081, 35331, 61688, 11116, 82280, 46887, 11135, 32560, 147668, 3263, 2432,
    183338, 3446, 187895, 229106, 60590, 74097, 10621, 128886, 129312, 73252, 136327, 86497,
    108900, 18447, 8486, 194466, 204043, 60850, 198781, 9122, 2944, 225143, 32447, 26498, 45937,
    121314, 26552, 53540, 52148, 19795, 9253, 40680, 84566, 73383, 134527, 96506, 102514, 86620,
    53591, 179465, 134394, 92621, 11008, 188855, 3066, 3160, 11232, 10160, 185329, 184315, 113411,
    121952, 90015, 154773, 19382, 109143, 164629, 52967, 26257, 243867, 42394, 100307, 107366,
    99680, 254770, 35891, 12019, 234109, 12037, 102593, 115819, 117929, 237448, 170768, 185460,
    220629, 86830, 82763, 176999, 88400, 248156, 148016, 165166, 152353, 219360, 188054, 130707,
    12812, 195088, 165420, 126072, 140604, 207716, 262904, 83211, 244141, 190692, 151380, 190792,
    200339, 36555, 85914, 5080, 255567, 240484, 103838, 224520, 186085, 259659, 106604, 42985,
    245343, 37084, 181585, 104066, 210387, 14370, 75540, 14895, 5910, 123645, 210045, 43251,
    249745, 98080, 154229, 205212, 149706, 101544, 137310, 254647, 77816, 16054, 247235, 238865,
    124459, 22015, 22054, 176226]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [63739, 63745, 6800, 56, 169378, 50376, 29123, 70700, 146639, 6870, 120523, 108753, 17295, 6986,
    120541, 81324, 7244, 213125, 33721, 22677, 31301, 64977, 63911, 6911, 70622, 179031, 22727,
    120712, 189090, 33568, 136069, 42204, 40425, 7157, 31814, 32022, 92135, 7733, 66267, 18024,
    65940, 24509, 45038, 17788, 65051, 7993, 65102, 76930, 1417, 1866, 101702, 98183, 9881,
    176845, 73436, 11839, 146935, 488, 41225, 22829, 46397, 18333, 188648, 7637, 65963, 163668,
    28674, 34510, 135958, 73213, 189970, 121944, 52548, 170401, 8982, 138129, 107217, 74230,
    147915, 164945, 32522, 115392, 10053, 92777, 120094, 99604, 53844, 52946, 99651, 20357,
    203926, 107079, 27023, 103320, 117978, 265508, 256606, 165395, 12981, 186062, 106584, 126216,
    147228, 208472, 186966, 100141, 202829, 124200]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [32, 25003, 167117, 7147, 59300, 78658, 70, 6986, 70622, 277, 187731, 163975, 120330, 127366,
    97918, 33568, 198, 89677, 250, 192221, 40425, 29468, 150477, 117549, 203966, 44235, 28525,
    174407, 91491, 178289, 44216, 28496, 184590, 614, 163668, 28674, 192238, 73436, 168394, 17413,
    488, 188757, 156561, 102457, 78387, 188824, 197610, 96309, 101931, 96204, 50530, 17976, 29217,
    91642, 120787, 188648, 120869, 42065, 179847, 34506, 60338, 87688, 1581, 66349, 225690,
    163730, 30983, 203768, 176845, 211263, 61133, 61151, 90058, 20365, 178495, 143374, 259063,
    99176, 128327, 221907, 235184]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [32, 25003, 6800, 56, 7147, 169378, 50376, 78658, 150449, 6870, 146639, 6986, 127366, 213125,
    6911, 33974, 89677, 29468, 64977, 163668, 33568, 29123, 179031, 31301, 40425, 203966, 198,
    120541, 145450, 31209, 22727, 184590, 42204, 73436, 101931, 44216, 65051, 28674, 156561,
    73057, 76930, 102457, 78387, 9881, 61151, 11227, 47588, 146935, 488, 96204, 51096, 18024,
    65940, 60301, 179847, 1417, 117727, 102687, 1583, 35293, 66341, 217121, 77074, 121349, 32036,
    203768, 52548, 96454, 138129, 176845, 113646, 46814, 182310, 211263, 164945, 61133, 92748,
    20247, 96726, 90058, 263044, 221907]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32, 63739, 22227, 6800, 56, 70, 328, 17295, 163975, 277, 81324, 30888, 89677, 293, 189090,
    34367, 6911, 179031, 169953, 8276, 76930, 198, 7157, 64977, 70632, 41225, 200690, 17976,
    18333, 7993, 42065, 194018, 174407, 156561, 1581, 35292, 220602, 8982, 9881, 10053, 32584,
    108753, 17413, 44235, 45038, 188648, 125166, 117549, 34510, 1866, 8698, 84558, 92135, 163730,
    195403, 2330, 121944, 107231, 211263, 228027, 147915, 80977, 99604, 82013, 92903, 99651,
    20365, 12117, 180047, 117978, 147105, 32885, 5953, 21532, 133031, 235184, 183510, 186966,
    100141, 124200]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [22227, 25016, 77892, 16826, 70, 22380, 16864, 28414, 63911, 33957, 33974, 6911, 137, 63976,
    17305, 44248, 39890, 24092, 187, 178289, 17413, 221, 17295, 76850, 30886, 34003, 28036, 454,
    17185, 17043, 7157, 64977, 17320, 17788, 34569, 164129, 189729, 25702, 78557, 78596, 24502,
    17357, 184436, 44487, 134198, 179092, 17564, 24118, 1350, 7993, 34333, 34095, 34131, 7440,
    18899, 34534, 34591, 34058, 34204, 173976, 18333, 18913, 17513, 91537, 34175, 28941, 129361,
    18067, 34220, 149221, 23215, 17774, 174481, 34319, 175816, 41170, 34428, 19568, 29217, 1049,
    41245, 125003, 31950, 189189, 51380, 18133, 22910, 34547, 844, 34367, 34517, 90726, 101630,
    81422, 719, 34470, 147554, 34506, 51160, 29509, 880, 17819, 206412, 34442, 18150, 164264,
    30969, 137959, 207095, 2783, 102221, 19795, 34778, 24655, 151875, 34620, 18466, 34953, 84540,
    34716, 79764, 35292, 26494, 225143, 19711, 120951, 8531, 163758, 2330, 19778, 19821, 34799,
    34806, 8624, 179442, 34645, 128909, 8817, 2874, 34720, 35317, 147883, 45806, 26498, 155835,
    164541, 129901, 34998, 26563, 35414, 11232, 72519, 3785, 24691, 152065, 43979, 142199, 34903,
    20365, 30179, 26913, 241522, 109506, 127461, 29009, 92541, 85685, 1581, 129825, 32193, 122301,
    19136, 154626, 121012, 178427, 154694, 109234, 47418, 207417, 61688, 117764, 216919, 98039,
    35766, 130043, 136660, 34858, 19344, 114334, 130206, 82013, 92901, 20314, 20334, 35082, 3940,
    3957, 26852, 35875, 35104, 91470, 35126, 250916, 127181, 125821, 24736, 35574, 203734, 121080,
    35635, 35657, 65265, 82507, 12064, 43559, 11738, 35667, 129761, 18842, 127973, 42769, 35711,
    35247, 130158, 9595, 35253, 34988, 115497, 150364, 19296, 70381, 167955, 20093, 112494, 70384,
    174031, 82217, 174540, 77324, 107062, 35331, 35379, 102807, 151027, 174040, 35818, 96625,
    92721, 71278, 20247, 3774, 184315, 200919, 31023, 3894, 34885, 113453, 190317, 31039, 18686,
    35868, 10390, 163425, 26889, 130103, 10476, 24780, 35167, 130120, 35621, 53250, 35210, 192648,
    39969, 77458, 35724, 35740, 29762, 81170, 30028, 32258, 84890, 142174, 150377, 160436, 92855,
    11433, 35850, 229106, 35891, 190238, 20425, 20442, 194280, 242251, 12234, 257664, 198985,
    20553, 242817, 12402, 4220, 165166, 35924, 35973, 195693, 229246, 36048, 36073, 12687, 12718,
    207542, 190564, 130766, 36149, 223902, 213598, 69771, 4638, 36214, 207658, 201618, 160667,
    55389, 79182, 36469, 36521, 20778, 148303, 265150, 36553, 36563, 36576, 200366, 148354, 30291,
    36624, 143173, 160756, 36697, 13618, 218794, 261263, 216355, 200376, 236538, 140706, 47831,
    165661, 108264, 173281, 224473, 219655, 93583, 13897, 264222, 36886, 196007, 13914, 21068,
    236225, 175633, 157120, 198080, 175405, 106573, 186225, 191057, 32857, 37001, 67405, 171527,
    42993, 143778, 30377, 21216, 23705, 158132, 56327, 208967, 247909, 14188, 43165, 37110, 37132,
    37146, 37187, 37244, 223080, 236861, 37285, 101800, 241269, 14480, 37331, 265032, 62756,
    262228, 21504, 197943, 174786, 48852, 37382, 257197, 168600, 37398, 98519, 112724, 112758,
    37452, 49022, 37462, 42151, 37501, 37514, 37520, 166344, 108729, 221822, 23763, 57122, 30592,
    191432, 186514, 37605, 37638, 132670, 29077, 37669, 37690, 37706, 210558, 166444, 127076,
    108002, 156428, 37775, 219970, 156128, 37788, 118194, 264097, 132859, 37795, 212078, 154096,
    37824, 208460, 72347, 98686]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [15609, 95100, 30649, 67701, 168243, 205212, 149706, 49498, 111752, 189480, 177987, 176140,
    264664, 258510, 203317, 220166, 181995, 178071, 233031, 161834, 15925, 263642, 33395, 215648,
    37865, 21731, 27786, 37900, 49842, 252210, 257651, 214200, 37952, 233816, 215664, 37971,
    191914, 16262, 223416, 38026, 105521, 89239, 133606, 16328, 38042, 33459, 183111, 133668,
    260350, 133697, 231650, 239780, 38160, 248091, 38181, 21963, 38201, 38220, 205433, 38224,
    128546, 38243, 76516, 22015, 201725, 16628, 38278, 38297, 38332, 240235, 214267, 238906,
    105755, 38355, 38373, 22097, 38400, 58872, 202971, 178232, 260069, 126726, 16735, 172704,
    38435, 22202]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [30847, 169378, 27931, 63739, 59108, 30873, 38495, 59198, 22794, 125, 31260, 22275, 22575,
    31216, 44344, 56, 22350, 22387, 100715, 76872, 38518, 179031, 31413, 50376, 167207, 108753,
    22465, 6950, 230, 16918, 24109, 7111, 31303, 6927, 29150, 328, 120523, 23999, 167165, 38560,
    78188, 98116, 38508, 41109, 7360, 81324, 38591, 18227, 219196, 173760, 31471, 38716, 95982,
    40532, 38602, 7964, 120808, 179150, 40922, 137727, 17615, 128931, 121944, 41148, 24159, 25904,
    156359, 117591, 41079, 41039, 38666, 472, 41225, 156561, 98766, 169982, 41088, 40027, 117736,
    18987, 1763, 77239, 79588, 221022, 121422, 59448, 101944, 173988, 29616, 17951, 34386, 147621,
    194663, 19125, 24617, 2293, 29996, 9241, 208804, 10961, 41450, 20186, 42486, 230392, 176895,
    170699, 39231, 3575, 47640, 39232, 38698, 18366, 91663, 38735, 73099, 38736, 2712, 127581,
    39020, 78944, 78071, 11039, 118511, 3130, 147779, 185315, 10161, 233246, 96802, 96819, 109143,
    190334, 190125, 137639, 122079, 254770, 10570, 53412, 24486, 4085, 85133, 53479, 254760,
    138628, 62307, 39344, 149966, 264258, 20784, 13263, 83313, 110270, 182709, 21532, 224944,
    239750, 181824, 15377, 247207, 21700, 6674, 15760, 85441, 39669, 259470, 58568, 244005,
    105678, 189527, 179709]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [7, 39807, 64941, 24014, 6828, 120488, 65793, 140241, 412, 193, 44216, 64059, 25369, 59972,
    137831, 129554, 72654, 212797, 29486, 31814, 155766, 23275, 9687, 182372, 10453, 10602,
    105815, 59272, 120834, 80718, 25390, 24534, 52052, 19681, 30066, 146851, 74096, 170569,
    209160, 5840, 41740, 218985]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32, 39807, 23974, 17020, 39781, 6828, 39824, 41988, 212797, 44216, 59272, 24534, 28446, 17132,
    22769, 155766, 33598, 24069, 43451, 114472, 102528, 213062, 68788, 80718, 77123, 24355, 9687,
    1704, 121383, 92621, 41439, 30066, 122178, 40602, 209160, 5788, 27547, 230322, 223749, 218246]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7, 23974, 40764, 64941, 17020, 6828, 24014, 44216, 31814, 137831, 64059, 167778, 24069, 17097,
    8010, 182372, 102528, 10453, 10602, 170569, 378, 38545, 25390, 24520, 24534, 8486, 1704,
    52052, 19681, 30066, 100866, 18730, 10511, 74097, 4019, 122178, 10803, 27263, 5840]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7, 39807, 23974, 6828, 64941, 39781, 120488, 65793, 31814, 40509, 44216, 42026, 155766, 129554,
    68979, 24069, 212797, 22930, 77123, 9687, 182372, 114472, 102528, 68788, 72654, 42044, 80718,
    24534, 146913, 146851, 18714, 170569, 213062, 40602, 209160, 5788, 5840, 148620, 41740]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32, 6828, 23974, 23961, 42309, 59108, 22274, 22350, 29124, 31230, 59198, 44344, 187323, 39824,
    41988, 250, 50327, 78281, 107144, 89677, 24035, 172, 24069, 144, 59495, 44203, 385, 22465,
    179031, 68788, 44216, 22575, 28446, 38508, 78581, 22769, 6950, 59316, 33995, 23999, 17158,
    472, 38716, 43449, 24520, 70932, 50896, 157037, 7437, 140250, 120787, 614, 7360, 6913, 22415,
    22748, 22462, 40995, 45196, 38602, 179150, 34146, 78678, 84438, 174417, 97524, 189694, 8436,
    137812, 25735, 141831, 8178, 70986, 28456, 169953, 72919, 18351, 43514, 8020, 28713, 72989,
    65374, 25385, 17984, 188648, 176638, 66655, 211163, 33649, 73099, 24355, 1866, 203701, 46518,
    114472, 138372, 210098, 43475, 91741, 742, 24348, 34605, 197566, 108900, 1845, 40031, 1910,
    125508, 121244, 101643, 42598, 18553, 3718, 41251, 68124, 28537, 172833, 9949, 80972, 68866,
    164771, 2432, 136130, 82403, 85014, 180988, 4027, 151288, 39240, 213062, 122206, 145531,
    155918, 101944, 1791, 1296, 38591, 128635, 28108, 1593, 8756, 66086, 157249, 207381, 8834,
    108941, 32447, 24658, 79588, 121383, 151166, 193234, 118511, 241798, 3160, 52233, 120034,
    98338, 3310, 41498, 86589, 3401, 179990, 39109, 3977, 173156, 41551, 4045, 82093, 122178,
    71691, 2614, 4056, 82583, 79477, 236686, 187985, 4451, 148149, 261124, 193499, 85921, 4880,
    79239, 13676, 113531, 188940, 20898, 152983, 188981, 13882, 193908, 200830, 67419, 228430,
    159464, 5510, 5788, 252140, 27547, 150332, 227780, 255683, 144429, 210045, 63156, 15508, 6665,
    6684, 49442, 133014, 154225, 88916, 16008, 30719, 227917, 124237, 31165, 197366, 249992,
    158377, 112232, 159973, 241763, 87339]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [30847, 169378, 30873, 39781, 100715, 40764, 40848, 31260, 22786, 31413, 170082, 7111, 40922,
    23234, 7772, 59220, 67972, 44440, 81324, 7781, 78188, 80731, 155766, 25620, 167207, 328,
    40460, 156359, 19125, 92152, 38794, 203768, 97950, 10961, 378, 41225, 17976, 18227, 668,
    146913, 18963, 1704, 38844, 221022, 79632, 9352, 43674, 53788, 29734, 40170, 91059, 218443,
    132307, 175412, 113699, 21700]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [25003, 57, 24005, 167117, 78665, 39781, 6843, 31413, 81324, 198, 31260, 7147, 22755, 812,
    80696, 167778, 40450, 7772, 81353, 155324, 7873, 86142, 1157, 50530, 163668, 33698, 7053, 378,
    95900, 179847, 44877, 25620, 203768, 54386, 185166, 145735, 17976, 77123, 931, 204043, 1632,
    2067, 2214, 1702, 25679, 18603, 125141, 164714, 203495, 10161, 53788, 74307, 68178, 105983,
    243867, 39184, 211305, 125855, 86124, 125382, 164686, 241580, 238531, 5380, 153187, 149629,
    205650, 175412, 70129, 105086, 149759, 50046, 259953, 76743, 230649]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [169378, 25003, 57, 167117, 17132, 6843, 198, 7013, 44440, 163668, 68328, 80696, 40450, 1061,
    81353, 179847, 155324, 59220, 328, 1157, 50530, 50610, 44877, 106391, 156561, 203768, 167778,
    378, 867, 89874, 19125, 61508, 92277, 54386, 145735, 164686, 59448, 18227, 173988, 18366,
    77123, 17642, 204043, 2067, 45377, 125141, 155418, 11812, 10961, 82192, 184280, 10161, 53778,
    43721, 109143, 105983, 2473, 173175, 243867, 47210, 86124, 218443, 132307, 105086, 246894,
    149759]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [30847, 39807, 169378, 57, 30873, 24005, 100715, 39781, 78665, 6843, 167117, 31413, 31260,
    22786, 81353, 23234, 7772, 78188, 7147, 80696, 81324, 7781, 42024, 40460, 80731, 25620, 92152,
    170059, 146913, 65200, 1704, 9352, 54386, 82288, 203495, 43674, 20189, 53788, 168056, 68192,
    40170, 35680, 149629, 261697, 175412, 70129, 105086, 149759, 76743]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32, 169378, 6828, 23974, 23961, 42309, 59108, 31230, 17020, 44344, 125, 39824, 41988, 250,
    44440, 29150, 144, 328, 7111, 68328, 17132, 81324, 179031, 472, 24069, 44216, 7034, 378,
    167778, 17158, 68788, 91534, 7013, 44520, 157037, 59220, 17077, 125047, 156580, 7360, 38716,
    6927, 108753, 22462, 95982, 7781, 18351, 40922, 28456, 17976, 179150, 141831, 84386, 24355,
    169953, 18198, 156359, 8010, 8178, 174407, 18227, 50610, 29616, 96087, 91741, 8020, 867,
    156561, 170443, 188648, 120808, 742, 200679, 72989, 17951, 18963, 19155, 2293, 10160, 155918,
    81470, 1061, 137812, 197566, 1866, 204043, 42441, 168459, 1593, 125508, 121244, 2214, 19125,
    18553, 3718, 121896, 121314, 77239, 127485, 138372, 219094, 221022, 121944, 129644, 136785,
    10961, 118511, 52233, 41439, 92684, 11861, 164771, 42502, 2432, 99604, 3807, 20345, 213062,
    38698, 24486, 40995, 84622, 194663, 10864, 213211, 18538, 140358, 113359, 80855, 99485, 28537,
    125141, 81601, 184765, 9817, 151166, 102514, 9897, 9400, 9423, 52194, 155503, 102751, 92621,
    11039, 3160, 33821, 98338, 42486, 127623, 109143, 42719, 26257, 105983, 145505, 42748, 39109,
    54013, 137639, 3977, 4019, 11709, 122178, 2592, 4056, 42528, 4085, 145531, 82791, 192712,
    4884, 42844, 122854, 113531, 239893, 20898, 64724, 20918, 152983, 195979, 201423, 42909, 5418,
    42985, 43062, 5427, 43103, 251302, 14895, 68503, 56904, 27547, 21532, 227780, 229005, 97178,
    6250, 210045, 43251, 231985, 233661, 247437, 111661, 105054, 21700, 6684, 15641, 15663,
    133014, 155094, 101534, 246894, 227865, 57821, 172275, 16054, 124200, 16133, 42170]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [27931, 63739, 6800, 22222, 22275, 56, 16918, 50327, 70301, 22482, 22794, 100715, 64059, 499,
    24014, 22387, 22350, 28481, 38602, 22415, 31303, 7052, 167207, 41109, 17097, 24520, 1763,
    22748, 41225, 41148, 38591, 18366, 137831, 17839, 23217, 18987, 128931, 11116, 102528, 10064,
    39232, 22465, 59448, 101944, 24159, 18060, 43817, 147621, 40027, 1704, 127581, 172942, 41450,
    20186, 164638, 3575, 53412, 145735, 248285, 210739, 108297, 103843]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [70301, 57, 78281, 385, 38508, 107144, 189694, 44235, 140250, 41109, 499, 159752, 28446, 172,
    22769, 43449, 614, 188286, 59448, 17099, 1033, 43494, 43514, 84438, 22575, 6950, 1157, 1791,
    43411, 176638, 106391, 762, 70986, 65374, 114472, 92277, 7052, 22465, 59316, 89677, 50513,
    200690, 38602, 2675, 65853, 24520, 24159, 25539, 17642, 1845, 19014, 158541, 2905, 61508,
    203768, 54386, 47210, 80696, 44939, 38591, 25392, 17984, 18366, 128635, 24348, 73099, 34605,
    40031, 129514, 18987, 1910, 1962, 157249, 19077, 101643, 42598, 41251, 179457, 9949, 210098,
    3263, 9465, 92791, 39053, 136130, 43721, 179991, 2473, 3932, 101853, 43728, 53062, 4015, 2580,
    145735, 164686, 122404, 193499, 138959, 79239, 5302, 222988, 197880, 67419, 159464, 5788,
    252140, 236343, 258632, 21675, 15508, 6665, 154225, 33340, 124635, 232723, 241763, 87343]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [63739, 6800, 22222, 70301, 56, 179079, 16918, 27936, 114174, 16972, 24014, 499, 22769, 28481,
    31303, 614, 172, 18252, 25539, 23217, 188286, 44235, 89677, 1033, 24259, 17903, 8112, 2233,
    7052, 59316, 6950, 200690, 45038, 17642, 129514, 18979, 2905, 92277, 11116, 102528, 28446,
    43923, 50513, 17097, 41225, 41148, 86079, 17984, 18060, 43951, 43817, 34605, 102471, 99338,
    179793, 26536, 127581, 24658, 170401, 10934, 10053, 3263, 217015, 101853, 53058, 217400,
    243867, 82548, 2588, 145735, 164686, 242670, 108297, 103843, 116715, 197880, 5788, 249631,
    5942, 258632, 15508, 246233, 211116, 159475, 159970, 87339]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [30847, 27931, 30873, 63739, 59198, 56, 40764, 31260, 22786, 22769, 100715, 28446, 40848, 22350,
    167207, 41109, 78188, 155766, 22575, 31413, 59448, 89677, 33995, 385, 43449, 38591, 43494,
    43514, 65374, 97524, 40031, 18987, 114472, 39240, 22465, 6950, 41225, 38602, 80718, 1296,
    24520, 147621, 102471, 120942, 101643, 42598, 41251, 9194, 128931, 210098, 43856, 187985,
    62307, 209160, 157812, 13474, 5788, 249631, 173830, 6665, 241763, 41952]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [30847, 6828, 39807, 23974, 39781, 30873, 59198, 22794, 39824, 22350, 31260, 100715, 23999,
    22575, 31216, 22275, 187323, 22465, 67972, 31413, 24035, 65793, 167144, 44216, 6950, 40848,
    31247, 28446, 24109, 328, 212797, 31905, 7111, 385, 59272, 24069, 38508, 569, 59448, 179150,
    6927, 78188, 41109, 169953, 43451, 7772, 24534, 22769, 41077, 41039, 28456, 81324, 38716,
    95982, 40460, 40922, 17615, 8344, 68788, 22748, 1791, 41148, 137812, 77123, 120808, 41008,
    22851, 156359, 18096, 40970, 1860, 38794, 101944, 40532, 38602, 7781, 668, 137727, 29616,
    24563, 155766, 24348, 41088, 147621, 40031, 9687, 189938, 38844, 41225, 8436, 38591, 40995,
    72900, 59821, 146913, 65374, 73099, 18963, 1845, 41208, 1704, 101643, 41251, 92152, 24617,
    172907, 38783, 114472, 29996, 9241, 138372, 39020, 79588, 121383, 69456, 80972, 120034, 81909,
    197783, 18714, 127703, 109496, 30224, 151960, 29734, 151288, 39240, 80718, 1209, 72919, 25620,
    80855, 145538, 195378, 39909, 87802, 9352, 11039, 82261, 118511, 3130, 3160, 41439, 68866,
    145570, 136130, 3822, 66995, 146851, 109143, 105969, 39944, 68659, 106004, 41551, 88204,
    122079, 99531, 107381, 118843, 40174, 41610, 40602, 145531, 91059, 138628, 213443, 119262,
    255490, 217582, 83046, 137026, 55421, 65640, 152716, 209160, 5788, 41657, 239750, 181824,
    225246, 186660, 154017, 15508, 43318, 265384, 154229, 57794, 135647, 85441, 166705, 40181,
    174970, 223749, 218246, 39669, 166876, 58534, 63626, 39702, 112232]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [169378, 27931, 22387, 41988, 250, 167207, 64931, 50376, 18227, 42026, 31471, 76872, 120523,
    22927, 7557, 44344, 38560, 22930, 29537, 2712, 194663, 38943, 109556, 88105, 149470, 170699,
    213062, 108753, 42044, 7964, 40298, 120909, 19125, 9949, 11111, 147779, 42683, 85742, 11589,
    152107, 10621, 85133, 88036, 148620, 41740, 238231]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [169378, 23961, 25085, 59108, 6843, 29124, 41988, 250, 16849, 16942, 107144, 50376, 7147, 40514,
    42024, 59316, 76872, 38545, 44344, 17158, 33598, 29537, 65200, 68124, 10459, 213062, 472,
    33995, 87399, 86052, 176638, 19125, 77973, 9949, 11111, 210098, 20189, 88105, 29271, 121048,
    183587, 10613, 175999, 79477, 88042, 254270, 161520, 41723, 70129, 105086, 88916, 220746,
    76743]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32, 169378, 59108, 41988, 250, 107144, 167207, 50376, 44344, 17158, 33598, 33995, 38560, 22927,
    29537, 38943, 52233, 213062, 59220, 18227, 169982, 24355, 194663, 19125, 212319, 9949, 11111,
    210098, 122178, 83009, 148620, 27547, 144429, 6674, 88916, 230322, 16462]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [169378, 25085, 59108, 64931, 29124, 41988, 16942, 16849, 167207, 107144, 50376, 31471, 42026,
    42005, 40432, 176253, 105815, 22927, 151795, 29537, 59300, 33995, 41040, 38545, 38560, 38943,
    109556, 7053, 87399, 42044, 22930, 86052, 42089, 40298, 212319, 11111, 88105, 29271, 11589,
    183587, 152107, 85133, 88042, 83343, 88837, 148620, 150820, 41723, 41740, 70129, 105086,
    85370, 16462]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (4, 0, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,7,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,5,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,7,1) (0,1,1) R08.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,5,3) (0,1,1) R08.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,3,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,3,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,1,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,3,5) (0,1,1) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,1,7) (0,1,1) R08.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (4,0,4) (-2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-1,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-3,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-1,-3) (0,1,1) R08.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-3,-1) (0,1,1) R08.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,-1,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-5,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-7,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-5,-7) (0,1,1) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-7,-5) (0,1,1) R08.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,-3,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-1,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-3,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-1,-7) (0,1,1) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-3,-5) (0,1,1) R08.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,-1,-3) (0,1,1) R08.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-5,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-7,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-5,-3) (0,1,1) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-7,-1) (0,1,1) R08.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,-3,-1) (0,1,1) R08.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (4,0,4) (-2,-1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,7,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,5,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,7,-3) (0,1,1) R08.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,5,-1) (0,1,1) R08.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,3,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,3,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,1,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,3,-7) (0,1,1) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,1,-5) (0,1,1) R08.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,1,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,7,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,5,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,7,-7) (0,1,1) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,5,-5) (0,1,1) R08.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,3,-3) (0,1,1) R08.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,3,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,1,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,3,-3) (0,1,1) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,1,-1) (0,1,1) R08.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,1,-1) (0,1,1) R08.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (4,0,4) (-2,1,-1) (0,1,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-1,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-3,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-1,5) (0,1,1) R08.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-3,7) (0,1,1) R08.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,-1,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-5,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-7,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-5,1) (0,1,1) R08.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-7,3) (0,1,1) R08.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,-3,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-1,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-3,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-1,1) (0,1,1) R08.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-3,3) (0,1,1) R08.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,-1,1) (0,1,1) R08.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-5,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-7,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-5,5) (0,1,1) R08.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (4,0,4) (-8,-7,7) (0,1,1) R08.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (4,0,4) (-4,-3,3) (0,1,1) R08.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (4,0,4) (-2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (4,0,4) (-1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo2.R08.NegX
