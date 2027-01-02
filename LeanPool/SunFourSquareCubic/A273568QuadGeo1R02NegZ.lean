/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R02Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R02.NegZ
/-- Packed bitset 0 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask0 : Nat := sunMask% [
  "afbbff4f75ffffffff0f31ff8fb9ffff7g11/3dff3ffbff2f3fff9fbfffff3bffffffff4ffffffff9ff4f3",
  "1ff4ff1ffffbfffffffff455cff409eff0011ff9f99ffffffff989fff0f1cff33f3ff951fff98bfffff3bf",
  "f11f1ff465cff8ff8ff4014ffffffff511fff89f8ffccfcfffafeff88f9ff8ff8ff98ffff8ff8fffff8ffb",
  "ffbff8cffff9ffffffffaff8cf8fffffdff9ffbffeafaffcaf8ffdfffff4516ff447effffffff0416ff8f9",
  "eff02bfff0096ffffffff33f7ff2f1fffda9fffff3eff0036ff465eff8fdeffffffff4236ff511ffff33ff",
  "ffefffffadffffa9fffffbffff2fffffe5fffff1ffff3fffff71fffff9fffff3ffff23ffff65fffffdffff",
  "efffff27fffff1fff1111ff4f54ff409cff4454ff8fd8ff021fff0050ff0f18ff33f3ff0f1fffdedfffff7",
  "bff0090ff465cff8fd9ffc898ff4230ff55ffff2332ffffffff509cff0218ffcf9ffff01fff0010ff0f18f",
  "f73f3ff251fffbebfffff3aff0012ff565cffaffbffc898ffceb8ff511fff11b2ff55fdffffffff02f0fff",
  "fffff01bfff44f4ff0fb8ff73f3ff37bfff9fffffffbeff00b0ff46fcffaff8ff44f4ff42b0ffd5bfff91f",
  "fffd4fcffd1fdff90fcff9ffcff90ffffd8fcffffffffb3f7ffb6ffff9ffffffffeffb0g16/d4f4fff6f4f",
  "fdg11/5556fff19dff501fffdf99fff89fffffffff5ff8fffbfbff541fffd89fffff7aff5410ff565effdf",
  "ddffffffff52b0ffd91fff0110ffc454ff66feff0410ffafd8ffc45fff0110ff1f1cff33ffff263fff989f",
  "ffffbaff2010ffd75dff8fd8ff4010ff463fff511fffffffff47ffff62fefffaf8ffffffff53ffff43f0ff",
  "4ff8ff77f7ffceffffdafffffffbff5bf1ff57ffffcff8ff62f3ff42f1ff57ffff4fdaffff56ffcf9effff",
  "12ffcffaff6f1fff4ff2ff4f1eff7ff3ff4f9g15/cf16ff6f5effcfdaffff12ff4f32ff5f1fff2170ffe45",
  "4ff71fdff2272ffeffafff05fffffffff2f58ff33f3ff245fffbfdfffff7affffffff665effafd8g14/71d",
  "g15/44ddff085fffafbaff001fff10f0ff0f18ff3ff3ff8c9fff98bfffff3afffcdcff46dcff8fd8ff4010",
  "ff4230ff511fff1159ff7f5dff51ddff115fff9fd9ff115fff1159ff5f59ffffffff15dfff9bffffff7bff",
  "f559ff575dff9fdbff5159ff737bff55fffff112ff4456ff519fff051aff8ffaff001fff0013ff8f9aff3f",
  "f3ff8c9fff989fffff3fff089bffffffff8fdbff5113ff5ff3fff31fff4d54fff555ffffffff2272ffffff",
  "ff807fff0052ff0f7cff33f3ff845fff9fdfffff7aff0070ffdfdcff9fd8ff6673ffffffff51ffff0f12ff",
  "df56ffcf9eff0f10ffaf98ff1f1fff0f1fff0f5cff3fffff0f3fff9f9fffffbbff1f94ff6f5cffcfdcffff",
  "ffff4f30ff5fffff455fff445fff4fffff767fffcfdffff4dfffccdfffcfdfff77ffff445ffffeffffff7f",
  "ff667fffc75fffcfdfff4f5g15/"]

/-- Packed bitset 1 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask1 : Nat := sunMask% [
  "fffbg20/dg26/bg26/cffffffffdfffffdfffff9g20/eg13/bg15/8ffefffbg10/9bbg15/cffcff8ffcfff",
  "bfefffffffff3bg113/beg20/bfbfffaag29/bbg21/bg12/efefffbbffffbbg28/6g48/dg10/eg16/9f9bf",
  "fffffffeg11/9fd9ffag11/8ff8fffffbffffffffdfdg15/cfddffdff9ffffd8ffdfb9ffdg36/8g10/8ff8",
  "fffbfffffdffffbfbg33/cebfffd99g34/3g13/afff3fffff7ffffbg17/effeffaffafffefeffeabffff7g",
  "35/4g23/effffdg30/4fffffeffffdg31/dffffag10/dff8fffbfbfff6ffffdbbg35/b8ffdbffffdfdffff",
  "fffffeg13/ddg14/dffcg38/dffcffffdeg10/dg34/3g17/7f7fffefffffbg35/af9fff7fffffffeg20/df",
  "ffffeg11/cffefffff3g26/efffffdg11/dfbg12/bg38/bff9fffffbg28/dfffffd9g32/eg17/eg11/9g12",
  "/cffffbbg16/cfffff9ffffff8ffffdfffffddg142/a6g10/affbfffff3ffffffff9f9g21/9fdbffffffff",
  "dffffff79g113/9ag22/bbg17/cg16/9g17/dg17/b8fffffffffdg10/eg18/dg10/cg12/dg22/cfffffcg2",
  "3/"]

/-- Packed bitset 2 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask2 : Nat := sunMask% [
  "fffbg47/bg35/dg32/eg29/cffefffbg10/dbbg21/eg349/bbg41/8fffffbg10/dg24/9g51/8g10/8ff8g1",
  "4/bfbg33/eebfffd99g142/4g70/dg36/ag10/dffcfffffffffeffffdbbg36/effdfffffdg11/eg14/dg14",
  "/dffcg38/dg54/7g17/7fffffefffffbg35/afffff7fffffffeg38/effeg52/bg95/dg33/eg17/eg24/cg2",
  "8/9g17/dg143/ag20/7ffffffff9g23/9ffbg130/bbg41/cg16/9g57/eg29/cg41/cg23/"]

/-- Packed bitset 3 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask3 : Nat := sunMask% [
  "fffbg47/bg47/bg20/eg13/bg15/8ffeg14/dg23/ag134/eg20/bfffffaag29/bbg21/bg12/efffffbbg11",
  "1/9f9bffffffffeg11/dfddffag11/8ff8fffffbg10/dg21/dg13/bbffdg36/8g10/8ff8fffbg46/eebfff",
  "d99g34/3g13/ag14/bg23/ag11/eabffff7g35/4g28/dg41/dg36/ag10/dff8fffbg10/dbbg36/affdffff",
  "fdg11/eg14/dg14/dffdg38/dg54/7g19/7g45/efbfff7fffffffeg38/effeg52/bg95/dg33/eg17/eg11/",
  "9g41/9g18/dg142/eg29/bg23/9g133/9ag41/cg16/9g57/eg29/cg41/cg23/"]

/-- Packed bitset 4 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask4 : Nat := sunMask% [
  "fffbg20/dg26/bg26/cffffffffdg11/dg20/eg29/cffefffbg10/dbbg15/cffeffeg18/7g143/eg65/efe",
  "fffffffffbbg28/7g48/dg27/bfbbffffffffeg11/bffbg14/aff8fffffbg10/dg15/efddfffff9g11/dg3",
  "9/eg10/8ff9g50/eebfffdd9g213/dg36/eg10/dffcfffffffffeffffdbbg35/b8ffdbffffdg11/eg14/dg",
  "14/dffcg38/dffcg119/bg32/dfffffeg11/cffefffff3g26/efffffdg13/bg12/bg38/bff9fffffbg28/d",
  "fffffd9g32/eg17/eg47/cfffff9g11/dfffffdg143/e6g10/affbfffff3g32/9g11/dg121/bbg23/bg17/",
  "cg16/bg17/dg17/b8fffffffffdg40/cg12/dg22/cfffffcg23/"]

/-- Packed bitset 5 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask5 : Nat := sunMask% [
  "fffbg47/bg35/dfffffdfffffbg20/eg13/bg15/cffefffbg10/dbbg21/effffffbfefffffffff3bg113/b",
  "g21/bffffffag65/efefffbbg34/6g59/eg16/9f9bffffffffeg11/dfddffag11/8ff8fffffbg10/dg24/9",
  "ffffd8ffffffffdg36/ag10/8g53/eebfffdd9g34/bg13/ag14/bg23/affefffefeffeeg41/cg23/effffd",
  "g30/4fffffeffffdg31/dffffag10/dffcfffffffffeffffdbbg36/effdbffffdg11/eg14/dg14/dffdg38",
  "/dffcfffffeg65/7g47/bg32/dg17/cffeg38/dg13/bg51/bg43/dg33/eg17/eg53/9g17/dg143/ag11/af",
  "fbg14/9f9g21/9ffbg130/9bg23/bg17/cg16/9g35/bg21/eg18/dg10/cg41/cg23/"]

/-- Packed bitset 6 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask6 : Nat := sunMask% [
  "efbbg22/bfffff7g11/7dg14/dfbg29/39fffffbg20/efdg11/bbfffffffff99fff0f5efffbf3g32/cffff",
  "ffbbeffffffffdf9fffeffeg27/afffffffbfffffag14/bg11/bg18/bfafffbfbffffffffcfbeg20/9ffff",
  "fffbg28/bbg10/eg10/dg12/efffff9bffff33g28/6g12/5g28/6g12/dffffeg12/5fff1f11ffffffffefd",
  "effffffffcfdcffff1fffff50ff0ff8fffff3g10/dfffffffff2g11/dfffffff98ffffbbffdg19/dcg10/b",
  "ffff0dffff0d4ff0fdffffbg41/abafffebfff599fff3fbg28/3fffff6fffffffbg14/bg23/eg11/eabfff",
  "f7g31/dfff4fffff8fdg20/9g11/b7g17/4feffffffffdg19/ddg10/dffffe9fffffffff5ff8fffbfbffff",
  "ffffdbbfffffffff76g23/afeffdb5fff1fb3ffffffffeg11/aff9g10/35ff1f7dg46/39g29/eg15/7ffff",
  "fffcfffffefffff7fffffffffeg35/efbfff7fffffffeg20/dfffffffbffffff6ff4f7eg26/eg11/dfffff",
  "ffbaffefbg10/9g29/bg17/bg36/dg16/bg16/eg11/effffffag10/9g17/b8g11/eg10/dg17/7dg126/dg1",
  "6/75ffff31fffag17/bfbfffffffff2g31/7g113/9ag22/d8ffff9g11/dcg16/9g35/bg10/ddfffffffffe",
  "g11/cfdffffdfffffdffffcfdg39/cg23/"]

/-- Packed bitset 7 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask7 : Nat := sunMask% [
  "fffbg89/9fffffbg20/eg24/ddfff8ffeg38/effffffffeg122/effeg20/bg37/bg34/efffffbbg34/6g41",
  "/7g17/eg12/5fff9f9bffffffffeffeg10/ddg10/dcff8ff8fffff3g10/dfffffffffag11/dfffffff9aff",
  "fffbffdg20/dg15/0ffffffd4ff8ffffffbg47/effffd99g40/6g22/bg23/eg11/eag41/4fffffdfdg51/4",
  "feg29/dg26/dff8fffbfbffffffffdbbg36/effdfffffdg11/eg14/dg14/dffdg46/7g30/eg15/7g19/7ff",
  "fffffffeg35/efbg11/eg35/effeffeg46/baffeg97/dg52/ag10/dg41/dg18/dg150/5g21/bg11/eg31/7",
  "g113/9ag23/bg17/cg16/9g57/eg11/dg12/dffffcg41/cg23/"]

/-- Packed bitset 8 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask8 : Nat := sunMask% [
  "g60/dg59/eg14/bfffffffffbffff0g41/effffffffeg146/9g48/eg10/dg12/efffffbg77/7g49/eg11/c",
  "g11/bff8ffffffffbg20/ag20/afffffbg23/cg15/0fffffffefffffffffbg43/bfffeffff7bg41/6g22/b",
  "g23/eg12/bfffff7g35/4fffffag55/eg29/dg35/bg47/eg47/7ff1g50/9g29/eg35/7g47/bg47/eff6g29",
  "/eg20/effeg150/ag29/8g11/eg202/bg11/ag170/bg92/eg11/cg17/cg41/cg23/"]

/-- Packed bitset 9 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask9 : Nat := sunMask% [
  "g93/dfffffbg20/eg13/bbg14/cf5g39/efffffffbeg146/bfffffffbg64/efffffbg35/6g12/5g41/dfff",
  "feg28/effeffffffffdfdcffff9fffffffff8ffffffffbg10/dg21/dfffffff98ffffbbg23/dg15/2dffff",
  "fffff8fdg46/ebafffebfffd9dg34/3g28/bg23/eg11/eabffff7g35/4g28/dg30/4feffffffffdg20/dg1",
  "0/dffffe9g18/bfffffffffbbg36/efffbg16/eg29/dg80/eg35/7g47/bg32/dg17/cf7g39/dg13/bg95/d",
  "g33/eg29/9g17/bg187/5g29/bg180/affffdg11/dg17/9g35/bg21/eg18/dg10/cg41/cg23/"]

/-- Packed bitset 10 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask10 : Nat := sunMask% [
  "g60/dg32/bfffffbg20/eg14/bfffffffffbffff0ffffffff3g32/effffffffeg45/afffffffbg20/bg11/",
  "bg20/afffbfbg32/bg78/bg77/eg49/eg11/cg14/cffffffffbg20/ag11/dffffffffafffffbg23/cg15/0",
  "fffff7f6g53/bfffffffffbg41/6g46/eg11/ebfffff7g31/dfff4fffffag53/5feg29/dg35/bg47/eg20/",
  "eg11/ag17/9g50/9g29/eg35/7g47/bg32/dg14/6ff4g29/eg11/dg155/eg17/dg204/7fffffbg205/9g92",
  "/eg29/cg41/cg23/"]

/-- Packed bitset 11 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask11 : Nat := sunMask% [
  "fffbg20/dg26/bg26/cffffffff9fffffdffeff9g20/efbg11/bfffffffffddffffef3ffffbfffff57fffd",
  "9bfffff3fffffffffcfdfffefffffebbg10/5dfffdg30/effffdg18/effffdg23/dfffffeffffffeg12/bg",
  "21/bffffff2bfffa7g11/7f7ffff7g11/3g28/67ffff3bffffbbg11/dg16/7fffffeffffff3ffff3ffffff",
  "dg11/7g11/dfffffdffffefffff67g21/cf9fffffffff9fdfffffffff8fffffef7ffffbffffff5fffffdff",
  "fff7fffffffffcfdfffffdfffffffffcf7fffd7g16/d79g16/abfff86f3ffaf7bfffffbg16/7fffffffffd",
  "fdfffaffbffceddffeeb9ffdf9fffbfbg27/abffffeeffffffbbg32/efffffaffbffeeffffeeg10/ddg10/",
  "d5g10/bffffffbfffffdg59/7ffffdg18/59g11/9ffffabg22/d5fffd9bg21/dfdg11/b9ffd9ffffdg11/e",
  "g13/ddg11/7g20/dfdg21/cffdffcfffffcfffffffdg42/bfffffbg53/9ffffffffdg11/dfdfffffffffdf",
  "ffffef7fffeff7ffeffffffff7g26/efffffcfdbg10/3fffff9ffff9fbg27/2g10/affbffb3f3fff65g21/",
  "efdfffafd9g15/1dg15/cfdg15/ef7fff9g11/bff3ffffdfffbfffffff3fffffffffcfdfff9fffffcf9fff",
  "df3bffdfdfff9g11/dfdg15/bf7fff9fffffff7g15/bg25/dfffdfdfffffffffdffffffdbg10/d9fffffff",
  "ffbfffffa63fffd5f3ffafbbffbff3fffddfffff9fffffbg15/8fdfffd59bffdffbffff9g33/bbg10/bfff",
  "ffbbg10/bg23/bg23/9fbbffffffffcf9fffffffffbfbfffffffffafffffef7fffbfffffff7fff9f9fffff",
  "bfffffffffefddg14/cf39ffdfffffddg10/eg18/6g10/eg12/5g22/cfffffcg23/"]

/-- Packed bitset 12 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask12 : Nat := sunMask% [
  "fffbg47/bg82/bg15/eg17/dg23/eg19/dg113/bg21/bffffffeg19/7ffff7g40/efffffbbffffbbg77/dg",
  "51/bg17/effffffbffffff5g23/dg123/effdg140/bg77/dg36/eg29/bg37/bfffbffffdg59/dg43/dg48/",
  "bg53/bg38/eg11/effffffff7g32/cfdg22/9fbg38/bffbffbbfbfffedg23/dfffffd9g15/ddg243/bg17/",
  "affbffbff3ffffdg27/9fdfffffffffdfffffff9g111/dffbg56/dg35/cff9ffdffffffdg40/eg12/dg28/",
  "cg23/"]

/-- Packed bitset 13 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask13 : Nat := sunMask% [
  "fffbg47/bg35/dfffffdfffffbg20/efbg11/bg15/ef7ffffbffffff7fffd9bg21/effffffbbg10/5dg113",
  "/bg21/bffffff2bg16/7f7ffff7g40/efffff3bffffbbg28/7g12/7g11/dg29/dffffeg28/efbg27/ef7ff",
  "ffbffffff5fffffdg33/efffffd7g18/bg16/abfffffffffaffffffffbg44/eebfffdf9fffffbg28/bg13/",
  "bg38/effffffeffffeeg34/bg77/dg19/bg11/9ffffabg23/5ffffbbg35/bffffbffffdg11/eg14/dg32/d",
  "g23/dffdg65/bg53/bg32/dg17/eg41/dg13/bg10/9g29/bg10/bffffffbffffffdg29/ddg15/9dg15/eg1",
  "7/eg17/bg11/bg41/dg127/bg15/ae3fffffffffaffbffbffffffddfffff9g21/dg19/bg111/dfbbffffff",
  "ffefbg11/bg15/eg17/df9g33/efbbffdffffffdg10/eg29/eg12/dg28/cg23/"]

/-- Packed bitset 14 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask14 : Nat := sunMask% [
  "fffbg47/bg98/eg17/dg19/dfffeg23/dg59/dg23/dg47/bg26/7ffff7g46/bbffffbbg46/bg30/dg51/bg",
  "17/effffffbffffff5g23/dg107/dg18/dg140/bg144/bg37/bfffbffffdg59/dg43/dg48/bg53/bg38/eg",
  "11/effffffff7g32/dfdg24/bg38/bffbffbff3ffff5g23/dfffffddg16/dg54/bffffdg47/dg105/dffff",
  "fffbg21/bg17/affbffbff3ffffdg27/cfdfffffffffdffbffff9g45/bfffffbbg58/9ffbg38/efffffbg1",
  "1/dg35/dffdffdfffffdg41/eg41/cg23/"]

/-- Packed bitset 15 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask15 : Nat := sunMask% [
  "fffbg47/bg35/dfffffdg56/eg17/dfffffff7g15/efffffeg17/dg59/dg23/dg54/bffffag14/7g16/bg3",
  "4/bbffffbbg41/bg35/dfffffdg45/bg11/bfffffef7g11/5g11/7g11/dg63/efffffeg47/cfddg10/dfff",
  "ffbg28/bffffefffffffbbg38/efffffeg41/bg114/bg29/bg41/bffffdg59/dg23/efffffcg62/bg53/bg",
  "38/eg11/effffffff7g32/dg19/bg45/bg13/5g23/dfffffddg16/dg59/dg11/3g11/dg23/dg33/bfffffb",
  "fffffff7g15/bg25/dg23/bg21/bg17/afbbffbfffffffdg11/bg15/cg14/bffff9g111/dffbg32/efffff",
  "eg17/dg89/eg41/cg23/"]

/-- Packed bitset 16 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask16 : Nat := sunMask% [
  "ffbbffff75g14/bfb9ffff7g11/7ffffffbffffffffbfbg24/dffef37fffffbg14/d75dffe6feffffffff9",
  "fd9g14/8f5ffff7f3ffffffff9affffff7g15/efffffeafeg14/9bfdg27/bffff9ff8g11/bffffffff9g23",
  "/dfffffeafaffeafag10/bffff7g16/bfffffffbfffbfb6fffffffff7f7fffffffffeffffffbg27/eefeff",
  "f3fffffbbg11/dg16/6fffffeffffff5ffff7g18/3g17/dffffefffffeffffff7fffffffffdf57ffd69eff",
  "ffffffdfdaffff1fff96faffcffffffffbfffffffffedfffff7g15/dfdfffca9affeabafff7fffffbbbfff",
  "fffffd69cg15/a9fff9616ff8f5ffffffbg16/7g15/efffffca98fffebffff37fffffbbffd7fdg21/3ffff",
  "d6f5g28/bg15/effdffcefdffeafbffffffffbbg11/7g10/bg14/efffffffff7f7g39/7f6g27/79dg10/9f",
  "fffa9g18/bfffffffffa9fffff7g17/dg10/afefffbffffdbbbffdfffffeg14/bfffeffffdfbdffdg17/de",
  "g22/effdffcab9ffefbg21/effeg20/dff0ffdffffffff7ffffffffdg23/effeffffffffeffbg11/bg20/d",
  "g11/dff2ffcg41/dg13/bg12/dffff75g34/5g15/bfdg23/ddg32/cfdg21/9fffff8g17/bfffffff3g17/d",
  "fffffffffefbg118/b9g10/79g12/afffa1ffff713ffffdg17/9fffffbg30/bffff7g111/9f9bffdfd7ffc",
  "f9fffffffffbf9cffffdfffdfdfffcfdg15/9f9fffffbg15/cfdfffffffffeg13/dfffd75fffeg18/7g10/",
  "cfdg16/effffff7g15/cg23/"]

/-- Packed bitset 17 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask17 : Nat := sunMask% [
  "fffbg83/dg11/bg20/eg14/bg14/ef7g15/dbg22/effffffbg109/eg16/bg21/bfffffffbffffff6ffffff",
  "fff7g11/eg35/efefff3fffffbbg28/6g12/7g41/dffffeg30/9effffffffdfdeffff1ffffffaffeg19/dg",
  "28/b9affefbafff7g18/9dg15/a9ffff6f6ffag48/abafffebg11/bg28/bfffffeg46/eg11/eag101/7feg",
  "28/9dg10/9ffffe9g28/b9g34/efefffbffffdg11/eg47/dg26/dg35/eg23/6g59/bg32/dg14/6ffeg41/d",
  "g13/bg69/bg25/dg33/eg29/bg17/bg169/9g16/e1ffff7g24/9g155/9bg10/9g11/beffffdg29/9g47/df",
  "ffffffffeg29/eg41/cg23/"]

/-- Packed bitset 18 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask18 : Nat := sunMask% [
  "g24/bfb9ffff7g11/7g15/bfbg29/bffffffbg35/bg14/8g41/effffffbfeg45/bfffffffbg20/bg30/bfa",
  "fffbfbg32/bfffffffbg63/effefffbg48/5g41/dg36/eg11/effff3ffff6faffeg18/eg29/bbaffefbaff",
  "f7g18/dcg15/adfffffffffcfdg46/bbbfffffffffbg41/eg46/eg12/bg101/7feg28/ddg10/9fffff9g29",
  "/dg23/dg10/bfefffbg42/bg21/dg31/bbg29/eg23/6g59/bg32/dg14/6ffcg41/dg13/bg53/5g41/dg63/",
  "bg17/bg169/dg16/a1fffffbfffffdg59/7g125/dg11/9cg34/9g87/cfdg39/cg23/"]

/-- Packed bitset 19 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask19 : Nat := sunMask% [
  "fffbg23/dg59/dg62/eg17/dg23/efffffeg53/dg23/dg23/dfffffeefffffeg34/bfffffffbfffbg12/7g",
  "11/effffffbg28/efffff3fffffbbg28/7fffffeg11/7g18/bg17/dffffefffffeg22/df9g17/3fff97fff",
  "feg25/7g17/dfffcb9fffeffffff7fffffbbbffffffffd7g17/bg10/bg47/dfddg16/bg28/bfffffeg46/e",
  "fffffeefffffbfbffffffffbbg11/7g10/bg96/7bg16/ag29/bg35/efffffbffffdffbg32/dg23/dg23/ef",
  "ffffcfbbg113/bg32/dg17/eg41/dg83/bg25/ddg88/7g149/bg11/9g16/efffff7g30/bg30/bg116/9fbb",
  "ffffffffdf9g21/dfffffeg17/dfffffffbg27/eg53/eg18/effffff7g15/cg23/"]

/-- Packed bitset 20 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask20 : Nat := sunMask% [
  "ffbbg20/bfbdg59/dffefbffffffbg50/effffff7g34/efffffeg18/bg29/bffffbg47/dfffffebffffebg",
  "34/bfffffffbfffbff7fffffffff7g46/effffffbfffffbbg34/eg84/bg17/3ffff6ffffeg47/ebbfffebb",
  "ffff7fffffbbbffffffffdf9g16/bdfffffffffbg60/bffffffbbg33/eg46/effdfffffffffbfbffffffff",
  "bbg22/bg68/7g28/bg88/bg94/dbbbg53/7g44/eg11/effbg11/bg20/dg14/3ffeg41/dg67/7g41/dg57/b",
  "fffffag53/eg133/9g16/adg71/7g111/dfdbfffff7ffdfdg11/ddg14/eg41/cg11/eg13/dg39/eg41/cg2",
  "3/"]

/-- Packed bitset 21 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask21 : Nat := sunMask% [
  "bfffffcffffccfffffdffff4bffff5fffff4fffffe8fffffaffff7affff68ffffc9ffff5fffff6fffffcff",
  "fff4bfffff8ffffdfffff7ffffffc8f8fccdfcff58fff400f0f4f0f2f4f3fff60ffff405f3f680f2f400f8",
  "f495f3f5befffefffafc45fff423f2f6b3f2fefafefff1f1f544f4f4ccfcfff0fff400f0f5f0f2f4f2f2f7",
  "80fff401f3f611f1f500f0f691f3f5b7fff7fffefd55ffff23f2f681f0fcf2f6f755f7ff44f8fecdfcffdc",
  "fffe11f1fff0f2feffffff40fffeffffff80f0ff00f0fe91f3fff6fffffffbfe57fffe11f1ff81f0fefaf2",
  "fff1f5fdfafefefcfefff8fffcfffffffff7fcf2f6fefffffdfffffff0f4fcfffffff1fffff6fffefffefc",
  "fffffef1f4fcf1f4fffff6ff33f3ff62f2fffefeff32fffff2f2fffff2fff2f2ff26ffffaffbff22f6ff32",
  "f2fffff7fff6fffffffafff7ffffabfaffa3f2fff6feff51f3f5ffffffccfcff56fff426fff6f0f3f4f6f6",
  "f6ffffff01fbf600f4f444f4ff91f3f526fffefffefc45fff401f1f4fffffff2f2ff11fbfd51f9f4ccfdff",
  "f8fff400f9f6fffffff2fbf680fffeffffff10f9f400f9fc91fbf5a7fff6fffbfc45fff4ffffff81f9fcf2",
  "fbf713f1f540f0f4ccffff98fffc40f0f4f4f3f4faf2f713fff599fbff10f0f408f0f4d7f7f526fff6fffa",
  "fe45fff401f0f491fffcf2f2f7d1g10/ddfdffb3ffffc1f0fff1f2ffffffffc5ffff89fbffaff2ffe5f4ff",
  "d5ffffa7fffffffeffd5ffff89fcff81f4fff3f2ff17f3ff46ffffcefdff9effff27f3fffffffff6f3ff06",
  "ffff47f7ff06f3ff0eg11/6fffffffbfff7ffff17f1ff9ff1ffffffff55f9f5ffffffeffeff15fff4fffff",
  "ff5f2fff7f6f62ffff64ff7f605fff415f0f495fbf527fff6fffafd67fff4ffffff85f0fef7f7f7f7f9f5f",
  "0f8f4fcfffff0fffcf0fff4f0f3f5faf2f6f4fff4f3fbf6f0f0f4f4f1f6f9f3f5f6fff6fffefef5g11/1f0",
  "fcf3f3f711fff551fff5ddffff11fff533fff7f3fff7f3fff71ffff7f1ffff9dfffd99fffdd3fff5bg10/d",
  "fffffff1fff5fffffff3fff711f9f54ff8f4fcfcff32fff600fcf4f2faf6f2faff00fff445fff650faf420",
  "fef6ffffff26fff6fffffccffff445fcf4f5fcfff2fef75ff5f571f1f5ccfcff12fff500f8f5f0f3fdffff",
  "ff02fffdffffff88f8fd00f0fdf7f3f7f6fff7fffafd45ffff99fcfdfffffff6f2f7g13/cfcff32fff604f",
  "0fff0f2f4fafafe00fff411f7f720fff53ff3f791f3f726fffefffafc45fff401f0f481f0fcf2f2f7fdf7f",
  "544f6f5ffffff54fff744f6f5f5f6f5f6f6f744fff545f7f744fff55ff6f5d5f7f5e6fffffffefd55ffff4",
  "5f6f5cdfefdf6fef7fff9f5f1faf7fdfcfff1fff6f1f8fff1fbf4f3fafff9fff4f3fbf6fff8f4f3f9f4f9f",
  "bf5g13/5fff4fff8f4f1f8fcf3faf71bf1f548f0fdccfcff18fff5fffffff8f2f5fbfaff0ffff54df7ff88",
  "f8fdffffff99fbf5fefff7fffafd4dfff7g13/af2f7"]

/-- Packed bitset 22 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask22 : Nat := sunMask% [
  "ffffffcffffcg23/5ffffff9g17/9g28/5bg16/7g12/eg11/0ff1f7f0fff7fffffe0ffff7fff3f7g30/65f",
  "ff6affafebffffeg13/4f4f4fffcg11/0f5f0f2fff3f3f7fffff4fbfbf7fffffff8g15/7fffffff7ffffff",
  "f2f6fffefef7g11/cfffeg12/9ffffffffeffffffffcg30/eg10/dg11/abfffefbg11/bfefeg21/7fdffff",
  "fefffffdg25/7fffeg15/6fcfffeg15/bfbg17/efffffaffffffffag18/eg11/eg16/effaffeffeg20/eff",
  "cffffffff6ffff6f0fbf5fffefefffffffbfff7g31/7fff6effbfefffffff3g11/3fbfeg25/6fffffffffe",
  "g12/bg11/effffeffffff6ffffeffffffbffffff7g11/4fcfeg15/5fcf4f7fdfaf6fffffffffbg43/6fcg2",
  "7/dg11/3fffffbffffffffdffffffffbg20/bg11/dg11/bffeg32/2ff7g11/7ff1g17/deg11/6g11/7ffff",
  "1ffbg26/effeg15/5f2fffffff7bffff6fff7f7ffffff9dg10/e7fffeffffffe7fff5ffffffaffbg17/af6",
  "g21/3f7fff2f7fffff6g29/6g23/eg12/7ffff7g12/7ffffff3fff7f3fff77ffffffbg53/3g28/cffff4fa",
  "g10/dffff5fffff7fffffff8g11/efffeg11/dg157/6fffffbffffaffffffbg10/bg11/2eg10/7dg17/7g1",
  "21/bg17/9fff1fbfdf7fffffffffeg13/bg31/afefbfffef7g10/6fffffeg29/eg41/eg22/7"]

/-- Packed bitset 23 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask23 : Nat := sunMask% [
  "g60/dg59/eg14/bg14/0ffffffff3g32/edfffffffeffbg26/eg11/efff2fffffff3g11/bfffffffffag31",
  "/afffffeg32/9g48/eg10/dg11/effffffbg77/7g166/effffff0fffffffefffffffffbg43/bfffffffffb",
  "g41/6g22/bg23/eg11/bffffff7g31/dfff4g61/6g29/dg35/bg47/eg32/ag17/1g50/bg29/eg35/7g47/b",
  "g47/eg99/3fffff3g11/bg53/3g65/ag11/eg184/ag17/bg11/2g170/bfff9g29/bg31/bfffbg118/"]

/-- Packed bitset 24 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask24 : Nat := sunMask% [
  "g42/9g17/dg28/5bg29/eg14/1f7f2g10/0ffffffff7g32/67fff6ffffffbg18/6fef6fffcg11/3f7f2f2f",
  "ffff7f7fffffffbfbfffffffffag15/7fffffff7fffffffaf6fffefff7g28/9g48/eg22/abfffffbg13/eg",
  "83/6fffffeg140/7ffff7f2fbg15/bg43/bfffffffffbg11/bfbg27/eg39/effffffeffffeffffffbg18/7",
  "g23/7f7fffff7fffffffffbg45/dg27/dg26/dffffffffbg20/bg23/bffeg32/7ff7g14/1g47/1ffbg26/e",
  "ffeg15/7f2g17/7g20/e7fffefffffff7g13/bg17/af6g21/3fffffeg37/6g54/7ffffff3fffff7g11/bg5",
  "3/3g33/5g31/bg11/eg15/dg157/7g10/ag41/7g18/7g121/bg17/bfffbfbg59/afefbg117/7"]

/-- Packed bitset 25 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask25 : Nat := sunMask% [
  "g60/bg71/dff9g14/0ffffffff3g32/effffffffeg29/eg15/3fffffff3g11/bfffffffffag31/afffffef",
  "ff7g28/9g59/dg11/ebfffffbg77/7g19/efffffeg35/eg14/ag18/eg11/eg19/affeffeg23/cffffffffe",
  "ffffff0fffffffefffffffffbg43/bfffffffffbg41/eg46/eg54/6fffffag11/bg43/6g29/dg35/bg47/e",
  "g32/ag14/7ff1g47/5ffbg29/eg35/7g47/bg47/6g99/3g17/bg53/3g28/eg17/dg204/7fffffbg205/9ff",
  "f1fffff7g23/bg41/7g112/"]

/-- Packed bitset 26 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask26 : Nat := sunMask% [
  "g35/5ffffff9g47/bg16/7g31/2fff7ffffff8ffff7fff7g32/67fff7bffafebffffeg21/eg15/2fffff7f",
  "3f7fffff6fbfbg25/7g15/2f6fffefef7g46/cg30/eg10/dg11/abfffefbg97/7fffffeg147/3fff5fffef",
  "efffffffbg43/bfefffffffbg41/efffffffffeg36/eg11/bg42/7g17/bg73/dg35/bg47/eg50/1g30/7g1",
  "1/7ffff1ffbg29/eg25/7bffff6fff7g20/effffeffffffeg14/bg43/7fffafffffff7g29/6g23/eg37/3g",
  "10/7ffffffbg53/3g51/5g29/eg169/6g17/bg23/eg173/3fffdf7g63/ef7g111/7"]

/-- Packed bitset 27 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask27 : Nat := sunMask% [
  "ffffffeffffeg30/9g28/7g18/bg29/efffff7g12/2f2ffffffff2g30/efffeffffff67fff6ffffffb3fff",
  "eg13/6fef6fffeg15/2f2fff6f6f7fafffffbg17/3f7f7f7fff7fffffff7fffffff2f7f7f6fef7f6g14/cf",
  "ffffdg14/affffffffcg24/bfbfffeg10/dfffffbffbffabfffefafag11/efffffeg21/7g29/3g25/7ffff",
  "f6fffff7g122/eg18/2fbfffffffefffffffbg17/3f3ffe6fffeffffffcffffeeffbfffffffff2f3g11/bf",
  "eg25/efffeaag28/effffeffffffeffffeffffffbffbfffeg11/7fff7g19/7f3fffff7f7fffffffbg39/7f",
  "ffbf7fffffff7f3g14/dffdffbg23/cg29/eg11/dg11/aff6g26/bg23/1g30/7g11/7ffff1fffffbg23/ef",
  "feff9g12/7f2fffffff7ag29/e7fffeffffffe7g13/2feg15/af6g21/3fffffefeg29/7fffff6g21/2feg1",
  "2/7g11/7g12/3g10/7ffffffbg17/3g35/3g19/cg15/afeffffffff9ag29/6fff6ffffffdffff6fffffff7",
  "fffff6fef7g126/3g12/6g11/bfffffbg17/3ffffeeg10/77ffff2ffffff7fffff6g121/bfffffcg15/3fb",
  "fff7fffffbg23/bg29/7fffef7g13/efffffeg15/ef6g37/7g33/6f7"]

/-- Packed bitset 28 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask28 : Nat := sunMask% [
  "g120/eg18/2f2ffffffff2g41/67fff6ffffffbbfffeg13/6fef6fffeg15/2f2fff7f7f7fafffffbg27/7f",
  "ffffff7g13/efef7g37/affffffffcg30/eg10/dg11/abfffefag13/efffffeg83/eg147/2fbfffffffeff",
  "fffffbg23/7g29/ag13/bg27/effffaag28/effffeffffffeffffeffffffbffffffeg11/7g23/7f7fffff7",
  "fffffffffbg53/7g19/dg26/dg41/dg11/bffeg50/1g30/7g11/7g34/eg18/7f2ffffffffag29/e7fffeff",
  "fffff7g13/ag17/af6g21/3g43/6g61/3g17/bg53/3g47/bg29/eg29/6g143/6g11/bfffffbg34/7g18/6g",
  "121/bg21/bfbg67/eg113/7"]

/-- Packed bitset 29 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask29 : Nat := sunMask% [
  "g139/2f2ffffffff2g30/efffeffffff67fff6ffffffbbfffeg15/efefffeg17/2g43/7g27/6g119/effff",
  "feg89/7g122/eg18/3fbg15/bg22/e7fffeg25/bg119/7g23/7f3fffff7fffffffffbg53/7g16/dfffffbg",
  "23/dg29/eg11/dg11/ag53/1g42/7g40/bg12/7f3ffffffffag29/e7fffefffffff7g13/bg17/efeg21/3g",
  "43/6g61/3g17/bg53/3g19/dg27/ag29/6g29/6feg128/3g24/bfffffbg35/7g17/6g121/bg21/bfbg67/e",
  "g113/7"]

/-- Packed bitset 30 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask30 : Nat := sunMask% [
  "g42/9g47/bg48/2g10/ag41/77fff6ffffffbbfffeg13/6fef6fffeg15/2f2fff7f7f7fafffffbg27/7fff",
  "ffff7fffffff2f7fffffffff6g35/affffffffeg30/eg16/bffbffbbfffffafbg11/efffffeg77/7fffffe",
  "fffff7g122/eg18/3fbfffffffefffffffbg22/e7fffeffffffcffffeeffbfffffffffbg15/eg25/effffa",
  "g41/effffeffffffbffbg15/7g23/7f7fffff7fffffffffbg43/bfffffffff7f3g17/dg83/eg26/bg23/3g",
  "30/7g11/7ffff1fffffbg29/bg12/7f3fffffff7ag29/e7fffeffffffe7g13/bg17/ef6g21/3fffffeg37/",
  "6g23/eg37/3g10/7ffffffbg53/3g35/afefffffffffag29/6fff6g25/6feg153/bfffffbg35/7g17/6g14",
  "3/3fbfff7g63/ef7g35/eg75/7"]

/-- Packed bitset 31 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask31 : Nat := sunMask% [
  "ffffffeffffeg30/dg28/7g67/2f6ffffffffbg41/77fff6ffffffbbfffeg13/efefefffeg15/af2fffefe",
  "fffffffffbg17/bf7f7fffff7g21/7fffff6g119/efffffeg21/7g29/3g31/7fffff7g122/eg18/3fbg15/",
  "bg17/3fbffe7fffeffffffdg18/bg46/bg53/bffbg15/7g23/7f3fffff7fffffffffbg53/7f3g101/eg93/",
  "7g40/bg12/7f3ffffffffbg29/e7fffeffffffe7g13/2feg15/efeg21/3fffffeg31/7fffffeg21/2feg12",
  "/7g11/7g12/3g35/3g35/3g19/cg15/afeffffffff9bg53/7fffff6g155/bfffffbg17/3g17/7g11/7ffff",
  "f6g127/cg15/3fbfff7fffffbg23/bg33/ef7g13/efffffeg15/ef6g37/7g33/6f7"]

/-- Packed bitset 32 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask32 : Nat := sunMask% [
  "ffffffeffffedg11/bg10/5ffffff9g10/7g29/cfffffdbfffffbg10/7ffffffeffefefffeffffffff96f9",
  "f4f2fff5ffffffaffff697f3f6g29/dcffffda3f2f6bffffefbfffff7fdf5fffffffffeffffffff96fafff",
  "3fffff7faf7fffff497fbf6g18/bffff7fffffddfffffa3faf6abfafef7fff7d7f7fffffefeg12/97f5g14",
  "/cg40/effffffb3f7ffabfefffbf7fffff5fdfffefefffeg19/dfef6fefffffdg25/efffeg13/bfdfcfffe",
  "fffff7ffffffffe6f7fffffefffffffff6f2g14/eg30/6g16/abfaffabfafff7ffffd7f7f5ffffffdffcg1",
  "5/2fff5f6f6f7ffffff9bfbg20/a6fffffffffdffffffabfbfffffffffbffffdg10/edffdfffffffffef9f",
  "efffffffefffffffffeg24/bg10/ecg11/bbfbfffffffff7ffffe7fefeg13/7f7fef7fffffffeffbffffff",
  "bg22/b7g16/a3f6fefbfffefbf7g17/dfffffffff7f0fff7g17/bfbg21/7g23/bfefffbfbffffffffeefff",
  "fdffdg11/bfffffffffeg10/dg41/dff9g29/eg25/6affff6dff7f6g18/affff6fffffdeg11/affbffffff",
  "f7f7fdf7f6fef6g13/7fff7f3fff7fef3f6fffff7f3fff6g19/6fff6fffffeg13/bfffff3fff7d7fff5fff",
  "ff7g19/3fff7ffffffdffffffbg22/bg10/dg19/3g10/effff6g12/dffcf4fffff7fffaffaffff4dffff6g",
  "23/6fffffefffffdfffffffffeg141/6fffff2g17/3fff7g19/efffffffffcg13/bfffefffff7g117/eg15",
  "/7f8fff3fffff7g63/ef7fffffff5fdfff7g25/5g37/efff7g27/7f7"]

/-- Packed bitset 33 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask33 : Nat := sunMask% [
  "g35/5g71/7g31/3fff7ffffffaffff7fff3f7g30/efffffeffefeg36/9ffafffbfffffffbfffffffcfffbg",
  "20/bg11/dfffffeffafefbfafeg30/bg71/effffffbg39/dfef6fefffffdg25/efffeg17/efffeg35/eg14",
  "/eg30/eg16/effaffeffeg39/2fffffffeg50/effbfffffffffbg41/efffffffffeg36/eg12/bfbg37/eg4",
  "3/7g19/efeg39/9g23/bg47/eg98/dffbg55/6fffff6fff7f7g23/7ffffffeg11/effbfffffff7g39/3f6g",
  "11/7g23/6g61/3fff7g67/3g33/efffff7ffffffaffff4fffff7g35/dg157/eg41/eg169/9fff3fffff7g6",
  "3/ef7g39/5g71/7"]

/-- Packed bitset 34 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask34 : Nat := sunMask% [
  "ffffffeffffeg23/dffffff9g47/bg16/7g24/9ff9fffag10/affff6fff7f6g36/affafebffffeg33/afff",
  "bfffff7fbf7fffff4fffbf6g23/7ffffffdfffffeffaf6fbfafeg17/eg12/bg17/eg53/abfffffbg13/eg8",
  "9/efffff7g95/bg45/bfffdfffefffffffffbg22/e7g16/eg12/bg15/edg14/9fffffffffefffffffffeg2",
  "4/bg11/cg11/bffbg15/7g41/bg23/7g31/7g29/9g23/bg47/eg98/dffbg55/6bffff6fff7f6g18/effff6",
  "ffffffeg11/bffbg17/ef6g27/bfefffff7fffff6g23/6g41/7g19/bg17/bg53/3g28/dg17/bffff4fffff",
  "6g23/6g169/eg17/bg23/eg169/9fffbfffff7g63/ef7g77/eg33/7"]

/-- Packed bitset 35 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask35 : Nat := sunMask% [
  "ffffffeffffeg12/bg89/effefeg19/eg10/effff7f7fff6g30/eg47/9ffffffbg15/cfffffeg30/dfffff",
  "ebfffeebfffeg15/efeg12/bg71/effefffbf7g11/efeg25/ef7feg49/bfffefffefffff7ffffffffeg18/",
  "eg16/eg47/ebffffebfffff7g16/dg18/bg59/bg11/bg16/dg12/efdfffffffffefffffffffeg36/eg12/b",
  "g100/e7fefeg39/dg69/bfefffbg10/eeg29/eg55/dg67/eg30/eg26/dfff7fef7g19/bfffffff7f7fffff",
  "ff7fff7g43/bfffff3g15/7g19/bg71/3g46/affff7fffff6g35/dg151/efffffag65/bg127/eg17/cfffb",
  "fffff7g65/7g39/dg71/7"]

/-- Packed bitset 36 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask36 : Nat := sunMask% [
  "ffffffeffffedg11/bg17/dg40/effffffbfffffbg10/7ffffffeffefeg19/eg10/efffffd7g41/7f7f7g3",
  "6/d6fffffbg15/cf7fff6g29/ddfffffe3fff6fbfffffffff7g11/eg12/bg17/eg47/bbffffeffefffbg13",
  "/eg29/7g65/7g27/7g47/7g16/bbffffbffffff7g35/bg41/7g17/bg11/bg16/dg12/eg11/efffffffffeg",
  "24/bg10/ecg11/bg18/7feg15/7g47/7g17/3fefefffffffbg103/eg14/eeg29/eg10/dg101/afffffdfff",
  "feg18/eg11/eg11/bg18/6fefeg13/7fffffbg17/7fff6g19/7fffffffffeg13/bg41/bg40/bg10/dg19/3",
  "g15/eg12/dg17/bg10/6g29/eg15/eg199/dg163/bfffff7g65/7g77/eg31/7f7"]

/-- Packed bitset 37 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask37 : Nat := sunMask% [
  "ffffffeffffecg10/7bg10/cffffffdg10/7g17/7g11/dffffffbfffff9ffffdfffff7g15/effffffff92f",
  "cfffafefdffffffaffffed7fff6g13/7fff7g11/df7fff6b3f7f7bbf6fefafeg14/eg10/5f2fffffbfffdf",
  "6fff7fffffff3fff6g13/3fff7fffff7fffffdd7g11/3fffdfffff7fffffffefffeg12/bbfffffffefefff",
  "fffeag23/bg22/bbffffbbfffffafeg11/efffffeg21/7g29/3g25/7fffbf6fffff6fffffffff7g10/bfff",
  "fff7g16/bg30/7g17/bffffbffffff7g16/efffff5ffffd77fffffbfffcfffffefffffffbfffeg13/3fff7",
  "67fffefffffc5ffff7ebfffefffffffbg15/edffdfffffffddag11/effff8ffffeg35/ccffffeffffff9ff",
  "ffdg13/7g19/dg11/7f7fffffffbg23/7fff7g11/7f3fffff3fffff3f7g29/efffffeg65/6g14/77g16/7g",
  "12/effffefffff57g35/7g10/dg29/7ffff5g17/6affffe5ffff6g18/67fffeffffff67g13/6fef7fff7ff",
  "fffff6fefefefffffffffdfafffffbfffdfefffefffffff3fff6g13/bf7f7f6fff6fffffef7g11/3f6fcg1",
  "2/77g10/5g12/bg10/9ffffffbg17/3g35/3g10/7ffffefefcff7ffff757fcfffafefefeffff9afffc7fff",
  "f6g23/6fffffefffff657fef6f7fefff2fff7g12/eeg17/eg10/eeg29/eg29/eg17/efcfffffff7f6g17/b",
  "fffdf3fff7g13/3fff7fefffffffffcf7fff7f3fff6f7fefcf6g11/6g17/6fffffffffdfffffffefffdf7f",
  "ff7g19/eg11/7fffff7fff7g11/7fffffff7fffffffdfffffffffbfdfffbfffff7fffffbfffdf7fff7g13/",
  "bg21/6g11/cf3fef7ffffff6ffeffcefcff9ffff5fffffffafeffffffff8g24/bfff7g12/4ffff7g13/af6",
  "f7"]

/-- Packed bitset 38 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask38 : Nat := sunMask% [
  "ffffffeffffeg11/7g11/dffffffdg47/bg16/7g15/eg15/ag10/affffefffffeg31/7fff6ffffffbbfffe",
  "g18/eg10/5fffffffbfffdg13/bfffeg23/7ffffffd7g11/bg21/eg21/effffffffeg47/bfffffbbfffffb",
  "g13/efffffeg77/7fffffefffff7g122/eg10/dfffffffbfffdfffffefffffffbfffeg18/67fffeffffff5",
  "ffff7effffefffffffbg15/edffdfffffffdg13/effff8ffffeg36/cffffeffffffbg18/7g31/7ffffffff",
  "fbg23/7g29/7f7g35/eg65/eg45/eg47/7g45/5g17/6affffefffffeg18/effffeffffffeg16/eg13/7fef",
  "eg19/bfffffffffefffffffbfffeg19/7fff6fffffff7g11/bfefeg12/7g11/7g12/bg17/bg53/3g17/eff",
  "ff7ffff7fffffffafeffffffffbafffcfffffeg23/6g11/eg13/7g125/eg29/bfffffbg23/eg11/7g161/b",
  "fffff7g63/ef7g10/6fffffeg10/7fffffffeg10/eg41/6ffff7g15/7f7"]

/-- Packed bitset 39 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask39 : Nat := sunMask% [
  "ffffffeffffeg59/7g133/bf7g20/eg10/5fffffffbfffffeg33/7g153/efffffeg231/bfffffffffeg31/",
  "7g15/7g13/bg15/efffdfffffffdg13/effffbg41/effffeffffffbg18/7g65/7g15/7g51/eg65/eg45/eg",
  "47/7g64/bg29/eg11/eg14/eg15/7feg63/7g11/7g11/3f6g14/7g11/7g12/bg71/3g17/efcfffffff7fff",
  "ffffafefffeg51/6fffffff7fffff6fff7g339/dg15/bg11/bg59/3fff7ffffff6ffeffeefeffbffff7fff",
  "ffffefeg37/7g12/7ffff7g15/6f7"]

/-- Packed bitset 40 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask40 : Nat := sunMask% [
  "ffffffeffffeg23/eg35/7g35/7g25/bfffffbg57/7f3f7f7g35/5fefffffbfffdfeg33/7g11/dg35/eg13",
  "/bfffffffefeffffffeg48/bg11/bg13/efffffeg77/7g11/7fffffffff7g65/7g29/7g35/bg41/7ffffff",
  "fffdfffffffbg11/bg19/dfffffffffag16/eg40/eeffffeg25/7g65/7g17/3g11/bg37/eg65/eg45/eg11",
  "2/eg29/eg11/eg30/7feg15/bfffffbg41/7g65/bg71/3g15/efefffffffff7fffffffafefefeg45/effff",
  "f6fffffffffefff3g135/7g47/7g11/cfffff7g43/efffffffffdfffffffeg29/eg33/7g15/dg15/bg11/b",
  "g45/eg13/7g27/5fffffffeg39/7g17/7g15/7f7"]

/-- Packed bitset 41 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask41 : Nat := sunMask% [
  "ffffffeffffeeg58/7g107/7g27/7g20/eg10/5fffffffbfffffeg33/7g153/efffffeg99/7g65/7g29/7g",
  "35/bg39/7f7g29/bg19/dfffffffdg13/eg46/effffeg25/7g65/7g15/7g51/eg65/eg45/eg142/eg11/eg",
  "14/eg15/6fefffeg17/bg41/7g11/7g11/7f7g15/7g23/bg71/3g15/efefcfffffff7fffffffafefffeg51",
  "/6fffffff7fefff3fff7g12/eeg17/eg91/efffffff7g65/7g103/7g37/dg15/bg11/bg59/7fff7fffffff",
  "ffefffefcfffffff5fffffffefeg37/7g17/7g15/7f7"]

/-- Packed bitset 42 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask42 : Nat := sunMask% [
  "ff99dbefadeag12/9ffdda9ff9fbffc9faffebeaffbbfbffcfdbbff9feg14/89cbffcdce8f89cedf9fdbff",
  "abfad75f55cecdcccf4f6cffffffdfcdccc6f5f5ffffffefefeee6676fffdddfd6f544e64f44fffffff757",
  "55e6cf44c6c74cg12/d99fd9ffffffafafe8ffffffbaafefccffdc8f8fe8ffffffaaafebf8cff89fffc8g1",
  "3/b9fd9dfdffd888fc8c9afc8fafffef777f7ffffffb33ffbffffffb267e2f2ffe2a223e3af23eaa623e2f",
  "26fe2b2f7e2f333fffffffff223f3ffffffa2a3eae32beff223f2f99ff9f19fe8f0cf6ffffffff0af60f0f",
  "f61fc8fefffbffbf2ff63ffcf60f0fff0f88f68ffffffff9ff1fecfecf89fe8f18f62f4ff7f9f1f518f0fc",
  "0800f6fffffff980fc2fffff2800f40ef6f6ee22f62ff4f50b4ff40c44f44fffffff20f41d7df75808f48c",
  "f0f40f40f50b33bfff2f7ef91ff7fffffffd11ffffafbefd1135faf6f6faeabeff041ffd4ff4f80016ffff",
  "ffffa414fcecd4fc4c54fc509cff8135ffbbbfbbaefeaaaafeaffffffbaffeaaafbfaaaabeaffabeaaabbe",
  "afaebeaffffffaaabeafffffffaabebeeefeeeeefeeebfbeaffffffb3f7f3ffffffe7fffeffffffb3f7fff",
  "bffe2ffffffaff7eaa7f7e2fbffeaf3f7f3e3f7e2fffffff3f7eg10/7eae3fff6fbfffafb73f3a227f2a22",
  "ffafffffff667f7a2f3f2a22ffaaf23fafffffff36ff2b3f3f3a3f3fafffffff667f7e7eff6b2a3faefabf",
  "afaabfa9113518005c0810f68ffffff90054080f144c44544af236ea22362f1f35190f340a04140fffffff",
  "20141e6ef7680a1f8c11942f88bd8g12/8affe8g12/9bf9d88aa9c8afabeaaaabeaffffff9ef9cf9b99ddf",
  "ffffffa8fc9eeefeeffffffcb89cffecffdd1517fffffffef4f69ffffffd20561e0f161f33373efefeff77",
  "777f8c9e9d4f161c28f61fffffff22363c6dd65c0f169c11f79f003719f3151af27e28fff68ffffff9f054",
  "f8ff1408f0f4faf23faaf2362ff51429ff5408f89cfffffffff0941cfcd46ff8f48cf09f0ff0b58bf11598",
  "f05d88f0f68ffffff9f054ceff54c8f1148ffffffef676eff4148bff3ea8f016fffffffff0149cffd5c8ff",
  "1c9cf0948ff035f9111518005c1c44f6fffffff90f541f1f141f0f14faf236fff2363f047619ff14184f34",
  "1fffffff24141c6cf45908149f3abf3f8f3519115538f05c0801f68ffffff90f5f088f9e8c10140af236fa",
  "2f362f0414090f348g18/cfcd54a2f36ae32b62f003509911539115dg19/80f142810342af336aa22f62f4",
  "41f290f1478889eafffffff6f143e6fd4782814adf1f53f40b529111db8005ca808f6bffffffdcddce95f1",
  "5b80014aaf23eabb337ff0414ad6f54ec8814afffffff2016bc6cd6ef0a14ac56d5ff0035ab19fd9800fc0",
  "af2f6affffff900f438fff40888fd8af2f6aa26f72f0efc090ff40f00f40fffffff2ff41c6cf44fffffff1",
  "0f4ff0ff50"]

/-- Packed bitset 43 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask43 : Nat := sunMask% [
  "ff99dbafadeag12/9ffdda9ff9fbff89faffebeabfbbfbffcfdbbff9feg14/89cbffcdce8f89cedf9fdbff",
  "abfad75f55cecdcccf4f6cffffffdfcdccc6f5f5ffffffefefeee6676fffdddfd6f544e64f44fffffff757",
  "55e6cf44c6c74cg12/999fd9ffffffafafe8ffffffbaafefccffdc8f8fe8ffffffaaafebf8cff89fffc8g1",
  "3/b9fd9dfdffd888fc8c9afc8fafffef777f7ffffffb33ffbffffffb227e2f2ffe2a223e3af23eaa223e2f",
  "26fe2b2f7e2f333fffffffff223f3ffffffa2a3eae32beff223f2f99ff9f19fe0f08f6ffffffff0af60f0f",
  "f61f08f6fffbffbf2ff63ffcf60f0fff0f08f60ffffffff9ff1fecfecf09f68f18f62f4ff7f9f1f518f0fc",
  "0800f6fffffff900f42fffff2800f40ef6f6ea22f62ff4f50b0ff40c44f44fffffff20f41d7df75808f48c",
  "f0f40f00f50b3337ff2f7ef91ff7fffffff911ffffafbef91135faf6f6faaabeff041ffd4ff4f80016ffff",
  "ffff2414fc6cd4fc4c54fc1094ff0135ffbbbfbbaafeaaaafeaffffffbaffeaaafbfaaaabeaffabeaaabbe",
  "afaebeaffffffaaabeafffffffaabebeeefeeeeefeeebfbeaffffffb3f7f3ffffffe7fffeffffffb3f7fff",
  "3ffe2ffffffaff7eaa3f7e2fbffeaf3f7f3a3f7e2fffffff3f7eg10/7eae3fff6fbfffab333f3a227f2a22",
  "ffafffffff667f7a2f3f2a22ff2af23fafffffff36ff2b3f3f3a3f3f2fffffff667f7e7eff6b2a3faebabf",
  "afaabfa9113518005c0810f68ffffff90054080f144c44544af236ea22362f1735190f340a04140fffffff",
  "20141e6ef7680a1f8c11942f88bd8g12/8affe8g12/9bf9d88aa9c8afabeaaaabeaffffff9af9cf9b99ddf",
  "ffffffa8fc9eeefeeffffffcb89cffecffdd1117fffffffef0f69ffffffd20561e0f161f33373efefeff77",
  "777f8c9e9d0f161c20f61fffffff22363c6dd65c0f169c11f71f003719f3151af27e28fff68ffffff9f054",
  "f8ff1408f0f4faf23faaf2362ff51429ff5408f89cfffffffff0141cfcd46ff8f48cf09f0ff0350bf11598",
  "f05d88f0f68ffffff9f054ceff54c8f1148ffffffef676eff4148bff36a8f016fffffffff0149cffd5c8ff",
  "149cf0948ff035f9111518005c1c44f6fffffff90f541f1f141f0f14faf236fff2363f047619ff14180f34",
  "1fffffff24141c6cf45908149f32bf3f0f3519115538f05c0801f68ffffff90f5f088f9e8810140af236fa",
  "2f362f0414090f340g18/cfcd54a2f36ae32b62f003509111539115dg19/80f142810342af336aa22f62f0",
  "41f290f1478889eafffffff2f143e6fd4782814adf1f53f0035291115b8005ca800f6bffffffdcddce91f1",
  "5b80014aaf236ab3337ff0414ad6f54e80014afffffff2016bc6cd6ef0a14ac56d5ff0035ab11f51800fc0",
  "af2f6affffff900f438fff40888fd8af2f6aa26f72f06f4090ff40f00f40fffffff2ff41c6cf44fffffff1",
  "0f4ff0ff50"]

/-- Packed bitset 44 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask44 : Nat := sunMask% [
  "ffbbfffffdg17/dg17/bfffffbffffdfffbg19/dfffffddffcf9dg23/dg14/dffdg14/eg17/dg23/efffff",
  "eg17/ddg34/eg18/ddfffdg23/dfdfffffffffddg41/bffffag14/bffff7g11/3bg33/bbffffbbg23/bg17",
  "/bffffbg18/bg39/9fbfffff5g15/bg11/afffffef7fffebffffff5fffbfffffff5g11/5fffffdffffffff",
  "fdg11/bfbbg47/bg16/d5g10/ddffcfddffcfddfffff9ffffbfffffbbg26/abffffefffffffbfffebg34/e",
  "fffffeg17/bbg22/bffffffbg10/efffffaffffffbg60/77g21/bg12/33fffffffffbfffffbg37/bfffbff",
  "ff99fbfffdf5fffdg10/9ffdffabg10/afbfffabfffff9ffff99ffffffd9g14/eg11/ddfffff99g33/bfff",
  "ffafffffaffbg14/dfffffff99g14/eg11/dff9g38/eg11/effffffff7ffffdg23/7fffcg19/1ffffffdff",
  "ff77g32/affbffaff3ffff5fffbfffffffdbg10/5dffffddg11/9ffff5fffffbg23/bg24/7ffffdg11/11g",
  "17/dfffffbfffff9ffff5fff9fbfffffdg33/af3g15/9g19/7g27/bdbfffffdffffdg10/9g17/afbbffbff",
  "bfffddg27/cfdfffeffbfffffbffff9fffbbfbg26/abffffefffffafffffebg43/bg14/9ff9fffff5g26/a",
  "fffffeff7ffbffbffffffffdffffffff9g11/dg14/dffdfffffffffdfffffd5g33/eg12/dg12/5g15/cg23",
  "/"]

/-- Packed bitset 45 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask45 : Nat := sunMask% [
  "fffbg47/bg65/dg32/eg17/dg23/efffffeg17/dg59/dg23/dg11/dg115/bffffbbg41/bffffbg58/9fbff",
  "fffdg15/bg17/ef7fffebffffff5fffbg19/dfffffdg101/dfffffffffeffffffffdg10/bg27/eg13/bfff",
  "ebg34/eg47/bg144/bg37/bfffbffffdg41/efffffeg11/dg43/dg48/bg53/bg38/eg11/effffffff7g32/",
  "cg19/9g45/bffbffbff3ffff5g23/ddffffddg16/dg29/bg29/dg36/bfffff9ffffdfffffbfffffdg33/bf",
  "3g15/bg49/bfffffdg15/bg17/afbbffbffbffffdg27/cfdfffeffbfffffbffff9ffffbg40/bffffffbg58",
  "/9ff9g44/bffbffffffffdg20/dg17/dg50/eg41/eg23/"]

/-- Packed bitset 46 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask46 : Nat := sunMask% [
  "fffbfffffdg41/bg35/dfffffdg23/dg32/eg17/dg23/efffffeg17/dg35/eg23/dg23/dg59/ag31/bg34/",
  "bbffffbbg113/5g15/bg11/afffffef7fffefffffff5fffbfffffff7g11/dfffffdg101/ddffffffffdfdd",
  "g16/bg28/bffffeg11/eg35/efffffeg17/bg23/bg91/77g21/bg29/bg41/bffffdbfbfffffdg32/efffff",
  "eg11/dg23/eg18/bbg102/bg38/eg11/effffffff7g32/dg19/bffffffdffff77g38/afffffff5fffbg19/",
  "ddffffddg46/bg29/dg11/bg18/dfffffbfffffbffffffff9fffffffdg35/7g15/bg49/bfffffdg33/effb",
  "g10/dg27/cfdfffeffbfffffbffffbffffbfbg26/bbg10/bg50/bg14/9ffbg32/afffffefffffbg11/dg89",
  "/eg41/cg23/"]

/-- Packed bitset 47 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask47 : Nat := sunMask% [
  "ffbbfffffdg35/bg10/dg23/dfffffddffff9dg23/dg32/eg17/dg23/efffffeg17/dg54/ddfffdg23/dfd",
  "fffffffffdg115/bffffbbg107/bfffff5g35/7g11/5g11/5g11/dfffffdg90/5g11/dffdffdffdffdffff",
  "fdg140/bg23/bffffffbg60/7g35/77fffffffffbfffffbg37/bfffbfffffdg11/dg28/efffffeffffffdf",
  "fffddffffffdg27/ddg78/bbg29/bg38/eg11/eg41/cg19/bg48/bffbfffffff5g11/dg12/dffffddg11/d",
  "g10/bg23/bg29/dg11/b9g23/bfffff9g10/bfffffdg33/af7g15/9g48/dbfffffdg33/effbfffffffffdd",
  "g27/cfdfffeffbfffffbffffbfffbffbg38/afffffeg44/bg14/9ff9fffffdg26/bg11/bg11/dffffffff9",
  "g11/dg17/dfffffffffdg53/dg28/eg23/"]

/-- Packed bitset 48 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask48 : Nat := sunMask% [
  "fffffffffdg46/dg23/dfffffddffcf9dg23/dg32/eg17/dg23/efffffeg73/dfffdg23/dfdg124/bbffff",
  "bbg23/bg89/5g33/ef7fffefffffff5g11/5g11/5fffffdg89/dg11/ddffffffffdfddg170/eg67/77g34/",
  "77g15/bg41/bffffdbfbfffffdg32/efffffeg11/dbg41/bbg45/eg17/dfffffff9g15/eg14/bg38/eg11/",
  "eg13/dg23/7fffdg19/3g59/5g11/dg11/7fffffdg17/7fffffbg23/bg24/7ffffdg30/dfffffbfffffbff",
  "ff7fffffbfffffdg33/ef7g15/dg19/7g29/bfffffdg33/effbg10/dg27/cfdfffeffbfffffbffffbffffb",
  "fbg38/efffffeg44/bg23/dg50/dg55/7g59/5g15/eg23/"]

/-- Packed bitset 49 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask49 : Nat := sunMask% [
  "ffbffbefedeeg12/bffddffffffbffeffaffefefffffffffdfffbg19/8fcbfffdcfcf8dcffffffbg12/cef",
  "dceffffeg13/e6fff7ffffffefffeg10/dffdfffdfffff57g10/dfefffeec7f74eg13/b9fdbffffffbfffe",
  "fffffffbbefefefffff8fafeaffffffbffffffbdfff9fffdbg14/bffbdfdfffebaffaebag22/bg11/3f7f3",
  "ffffe3afafefffffffaeffe6g14/b7g10/bff3ffffffe3a7eaefefeff3b7f7fb9ffbf7fffffbg11/aafebf",
  "fffebfeffeg15/dffffffffbff8f6ag14/cfeefbffeaffeffff7ff7fffffffcfcfe69affefffffffba2fe2",
  "fffff386ff63ef6f6eeeffeeff5f7fb7ff7bff4f76ffffffff0ff3dfdfffcb8febffbffbf73ff3bbbffff7",
  "ffff9bg17/bg10/bfff7ffffffff3d7g11/77fffffffffdf5fffffffd7dd5fffbffffbbf7fffbffbffffff",
  "bag11/affeaabfffbeeefefffefeaeeffeefbg12/affag12/efffeeefefeefbfffbffffffbffffbg18/b7f",
  "7fffbfffbffffffeff7ffe7ffeffffffff3fffbfff7eag21/7faeffffefffffbfffffff7f7f7fbg11/667f",
  "7fafffbffafffff67fffffffff77ffff3fffbfffffaffffffff7ff7fffffeg13/bbffbdbbfffdeedceffff",
  "effffffffaefeafbffffceefdeefefefeefffefbffffdfffdg19/efeffecbadfaefffeefbbffbg12/9g17/",
  "bfffff9fffdbafefffeffffeffffff9fffdfff9fdfffffffffafdbefeffeffffffefafffffffffdbg22/d2",
  "f7f3e2fff3f7bff3efeffff7fff7fbg24/eff7dg12/bfffbf3b7fbfffddbefe7e6g22/ebffffffff6ffaff",
  "ffeeff55ffbfff5fff8fcfffffffff4d47efcdceffff6aeffffaff3f7bffdddfeff7fe9fffefffffffbf37",
  "feefff7faf3ffaffffffeffffeff5f5fbffffbffdf6fffffffff9d4bfffddecffdcbefbffaff777f9f9ddf",
  "cfc5cfdfffefffffffdff547ffff67ffff4fef676g13/9fff5bfff743ffffffff6fe3cfdfcfdf85cbffaff",
  "ffff77ffb9ddfffc5c6fbg11/af5fefafffff73f57ff676ffeff67f3555fffff5g22/ddef3f76ffbaffeff",
  "3777fbfffbf7f7g20/bbffffe77f62af776aa7ff76f77fffb7ff7fffefeeg10/ebefffefe7e76afffffbf7",
  "7f779fddfbcfc5ee9bffefffffffdfddeeb7fffb8f6feaef67eebffffff3f5ffd7ffffffcfeag12/dfddff",
  "ffffffefeffff7f7fffb9fdbf7dfefffffeffffffff22f63effff3ffffffffefebfffffff3ffdff3ff7bff",
  "1f53g10/43cfeffefffffffbafeff3ff73"]

/-- Packed bitset 50 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask50 : Nat := sunMask% [
  "ffbffffffdg14/bg35/bg26/dffffbg21/dffdg32/eg17/dg23/efffffeff7g50/cg23/dg23/dg59/ag31/",
  "bg34/bbffffbbg34/eg30/bg22/bg22/dfdg15/bg11/8fffffef7g23/5g11/5fffffdg21/bfbg39/bg37/d",
  "fffffffffdfddg10/bfffffbg28/bffffeeg46/efffffeg17/bg23/bg68/7g23/7g21/ag29/bg41/bffffd",
  "bffffdg29/cfffffeg17/dg23/efffffcbbg10/bbg33/bfffff9fffffag17/9fffffff9g15/eg53/eg11/e",
  "g41/dg26/dfffff7g50/bfffffffdg11/ddffffddg88/dg11/ddfffffdg16/7fff9fffffffdg35/7g15/9g",
  "19/7fffffdg23/bfffffdg84/7g10/bg111/9ffffffff7g20/bfffff8fffffefffffbg11/dg55/dg59/5g1",
  "5/cg23/"]

/-- Packed bitset 51 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask51 : Nat := sunMask% [
  "ffffffeg17/bg55/bffffffdffefbg21/eg24/eg10/eg41/eg24/b9fffffffffbg11/bbg10/ag11/bg31/b",
  "fffdfdfffebfffffbbg22/bg11/bg10/ag11/bg31/bg22/3b7fffbbg34/eg30/9g22/bg22/effffffeg11/",
  "ag10/a6ffffff7g23/7g21/ebbfffffbffff7ffffbbbfffffffff9bg17/bg10/bg37/dfffffffffdffdfff",
  "ffffffbbg15/bag11/eg10/eeg30/bg15/efffffeffffffbg10/bg23/bg24/7g43/7g27/bg17/ag71/bbg1",
  "0/eg28/dg47/effffffbbg27/bg23/9fffffag25/9g11/bfffeg65/eg41/dg67/7g23/dg11/5fffffdg17/",
  "7g39/ag53/cfffffffbfffff7g112/bbg10/bg11/bfffffag59/3f7fffbffffff37g119/7ffdg23/dfffff",
  "ef7g23/dg15/dg18/7f7ffffdg65/5g39/"]

/-- Packed bitset 52 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask52 : Nat := sunMask% [
  "g56/dg23/dffffffdffefbg21/eg35/eg14/dffdg23/efffffeg53/eg19/dfffdg25/dg89/bg34/bbffffb",
  "bg23/bg10/eg30/bg22/bg22/cfdffffeg22/deffffef7fffeeg18/5g17/dg23/bg101/bg142/bg10/eff7",
  "ffeg12/bg77/ag12/77g15/bg41/bg10/dffdg21/bg10/efffffeg35/eg18/bbg39/dfffffeg17/dffffff",
  "f9g15/eg65/eg61/bg47/7g11/5g11/dg11/7fffefdg17/7ffffffdg22/bg29/dg23/ddfffffdg16/77ffd",
  "fbdffefddg32/eff7g59/7fffbbg46/eg41/bg12/bffffbg29/bg85/7g26/dg23/dg26/dg17/7g70/5g39/"]

/-- Packed bitset 53 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask53 : Nat := sunMask% [
  "ffffffefeffeg26/effaffeg35/effbfffdffefaffffffffbg12/cefdfeg19/eg10/eg41/efffffeffffeg",
  "13/b9ffbg19/bg10/efbffag41/bffdffffbfffbfbbg38/7fffffbffag64/bbffffbbffbg19/aaffbfffff",
  "bfeg30/affag14/effefbfffag18/efeff6feg11/a2ff6ffffffeeg30/6ff6g18/ebeg11/7fffffbg218/b",
  "g21/7fffbfffbffffffeg64/bg26/67fffafffbffffffffeg26/affffffff7ff7g19/bfffbffffffdg24/b",
  "g10/efeg39/efeg57/dffffbefeg23/9g11/effbefeg22/bg27/7fffffbffbffbefeg35/eff7g17/bfff7f",
  "fffffffefeff6g23/bffffffffeg23/8g11/6ff7efcg14/bff3ffbffddffeff7feg14/3ffeffffffefbg48",
  "/dfeefffffffbfffff77ffdffdffefc5g17/7g14/efeg24/7g10/eff3efdfffffeffbfffffffff7fffbbdf",
  "fffedfeg13/bg12/bg48/dfefbfffffbbfffffbg117/cff5g19/efffffbdfffffffeg23/cffag15/dg17/7",
  "fffb9ffbg29/bffffffffeg23/1ff3g11/3ffeffefffffffbbffffbfff3"]

/-- Packed bitset 54 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask54 : Nat := sunMask% [
  "fffffffffdfbg35/affbffbfffffbfff9g16/dfffffddffff9dfefffffbg15/dfcfffffeg11/efffff7g11",
  "/eg15/dfcfffff5g11/dg11/cg17/dg50/cffcfffffcg20/dffdfdcffdg38/7ff7g20/aff2fbeff2fffffa",
  "g13/beg16/bfffffbaffffbbffffdbg16/bg30/eg11/eg17/effff9bffffdg12/bfffff6ff4fdg11/b2ff6",
  "g14/6ffeffafffff6ff4fdffffff6ff4g17/dg13/d3ffdffbbg22/bg42/5g11/dfffffdfffffdfffffbfff",
  "fb7g115/bg41/efffff2fbfffffffffbg13/bg21/7fffffffff3ffffaffafffffeffffffffe7fffffffeff",
  "ffffffe7fffffffffbfffbfff3fbfff3faffffffffeg12/bfafffbfffbfffff9f3f9fd35f1fdg33/efff7f",
  "ff9fff1fdfbf8g37/9affdg17/dg26/eg23/99fdg11/9ffeg12/bffffeffdg25/bfff3g23/7f9dff9g31/9",
  "fff9f9fffbf93ffdg26/ag17/effaffbfffff5ff6ffffffff8g11/6ffdg11/8fffff1ff3ffdffb9fbff8df",
  "afffffeffffffffaffeg20/e7feff5ffafff3fbg14/6ffffffdfffffbfbfffbfbff77ffffb3ffff8dfdg32",
  "/67ffffa7f7ffeffffff1fdfffbfdffffffff6g18/bf7fff7f5fdbfffffcffcfdg30/effffffffefddffcf",
  "dfffcg20/cffffffbfefffbffffbffdfbfbfbff9dg25/eg11/bffaffbffeffffffdffffcdfefffffffffdf",
  "bfffffffb89feg15/1fffffdfag39/7fffffffefff5fffff1fafffffffffdfffffdfffffdfafffffffff7f",
  "ff9bff9ff3ff2fffffeffffffff2ff3g14/6ffaffeff2f9effffdfff8ff8ff8fffffffbfff9ffeffdg18/"]

/-- Packed bitset 55 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask55 : Nat := sunMask% [
  "fffffffffdg70/dfffffddfffffdg23/dg154/dg29/dg47/7g29/eg46/baffffbbg53/eg29/effffdfffff",
  "dg12/bfffff6g17/6g17/6g11/7ffffdg42/3g72/5g11/dfffffdfffffdg11/7g165/bg60/ag18/7g16/e7",
  "fffffffffbg13/3g23/bfffffbfffbfffff9fffffff5g45/9fffffdg41/9ag71/99g29/bffffeg58/9dg40",
  "/bfffff93g59/5g11/cg11/6g23/7g12/dg77/dfffffbfffffbfffff7ffffbfffff8g35/6g11/eg23/6g28",
  "/dbfffffcg35/eg10/ddffffdg24/cffffffbfffffbffffbffffffbg52/eg11/eg22/bebg17/9fffffdg41",
  "/7g17/1g11/dfffffdfffffdg11/7fffdg53/dg52/"]

/-- Packed bitset 56 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask56 : Nat := sunMask% [
  "fffffffffdg37/affbffffffffbfffdg16/dfffffddffff9dfffffffbg17/efffffeg77/eg68/dg29/dg47",
  "/7ff7g20/affefffff7g43/baffffbbg83/eg29/eff6g14/6ff6g14/6g14/7ffffffffeff6g32/3fffffbg",
  "23/bg42/dg11/dg11/dg11/7g163/6g11/bg35/7g32/e7g16/eg10/bfffbfff7fbfffffag23/afffffffbf",
  "ffff9fffbfffdg45/9fffbg43/bbg71/9dg13/bffeg50/7g23/7f9dffbg37/bfffbfbbg50/affbfffff5ff",
  "7ffffffff8g11/6g14/afffff3ff3fffffbffbffdffeg14/bffeg23/effdffffff7fbg21/dfffffffbffff",
  "ffff77ffffbfffffcdg34/67g17/5g16/6g24/7fffdbfffffeffeg32/eg10/dg48/bffffffffbg41/bg20/",
  "effeg20/effeg21/dfeg51/5fffffdfag15/dfffffdfafffffffff7fff9bffbfffff6fffffeffffffffaff",
  "3g14/effbfffffff9fffffffffbff9ffbg11/bffeg21/"]

/-- Packed bitset 57 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask57 : Nat := sunMask% [
  "fffffffffdg53/9g29/dg178/cg29/dffffdg42/7g23/affffbeg40/bffffffeffffbbfffffbg16/bg30/e",
  "g29/effff9bffffdg18/eg35/6g59/7g72/dg11/dfffffdfffffdg177/bg60/ag18/7g27/bfffffff3ffff",
  "f3g23/bfffffbg17/dg45/9g47/dg72/99g93/9dg34/9fffffbfffffdg30/eg41/cg11/6g23/7g66/7g41/",
  "7ffffbbffff8g35/6g11/effffff3fffffbg10/6g18/bfffffffffdbg41/eg10/dg30/effffffbfffffbg1",
  "1/bg46/afffffeg11/eg22/babg23/dg53/5fffff1g11/dfffffdfffffdg122/"]

/-- Packed bitset 58 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask58 : Nat := sunMask% [
  "g47/afffffbfffffbfffdg37/bg17/efffffeg47/eg98/dffefffffeg20/dg47/7g23/afffffeg23/eg23/",
  "effffbbg22/bg42/eg17/effffbbg23/eff6g13/b2ff6g14/7g14/7ffffffffeff6g32/7fffffbg23/bg42",
  "/dg17/dg175/efffff2g11/bg35/7g14/effefffffefffffffff7g27/bfffbfff7fbfffffeg23/ag21/dg4",
  "5/9g96/eg23/9dg13/bg53/7g23/7fddffbg37/9fffbg32/ag17/effeffbfffff7ff6ffffffff8g11/6g20",
  "/3ff7g14/eg17/eg23/efffffffff7g41/7g10/cdg34/6g11/effffff5g16/6g20/7fffffffdbffffffffe",
  "g32/effffffffefdfffefffffeg43/bfffbg44/affbg14/effeg19/baffeg21/dfeg47/efff5fffffdfeff",
  "fffffffdfffffdfffffffag13/9bffbfffff6fffffeffffffffag17/7ffbffeff2f9effffffffaff9g10/b",
  "fffbffeg21/"]

/-- Packed bitset 59 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask59 : Nat := sunMask% [
  "ffdfffffeffeg26/effaffeffffffffbfffffbfffdg16/edfffffdffffafffff9ffbg13/efffefffffeg15",
  "/7g47/7g27/b9ffbg29/dffbff8ffffffffbfffffdff9g19/bdffbffdffdfbbffbg37/e6ff6fffff3fe6ff",
  "ffffffbff2ff2ff7ff3g19/e6g17/7g10/bbg22/abg10/eg30/eg17/effffbffffffbg17/eff4feg11/a2f",
  "f6fffffffefff4ff6ffefefff6fffffdfffffffeeff4g19/beg11/7fffffbg47/bg18/dg149/7g23/7ffff",
  "fff3fffffffff7fefffff2g11/3g31/bfff7g13/eeffeg14/67fffff7f3ff2ffaff67fffffffffb7ff3fff",
  "7f3fffffaffffffff77ffffeffffffffaffbffbg14/ddg34/efffffbffffbg30/eg10/bbg26/dg17/9ffff",
  "f9ffeffffeeg12/dffff9dfdfffffffafff9ffeg10/bbg10/bg15/dfffffffefff7fffff1ffbff3ffeg10/",
  "bfff9fffffffeg11/beffbfffffdfffffbfbfff9ffffffffbffbffeff6fffffdffffffffaffffffff9ffaf",
  "ffffeffaffbfffff5ff7ffffffff8g11/6ffdffcffeg11/1ff7fffffb7fbfffffeg14/bffefff7ffff7ffe",
  "ffffffff7ffeff7ffffff7fbg14/77fffffffefffffbffbfffff77fffff7ffffc5g15/ef7fbfff7g10/e7g",
  "13/bfff5f1fef7fffffffffee7fbg14/bff3fffffffbbfffffedfcfffffdfffffffbg12/bffcfffffffeff",
  "fefbfffdfffffdg21/dfcfbfffffbbg10/bf7fbg29/bff6ff7fffffaff6ff2ff7ffffffff7ffcdfeffffff",
  "fefdg10/effeff5ff3ff7ff7ffffffffd5feg17/efff7fbfffffbffe7g17/5ffffcdfafffffffff7fbfffd",
  "ffffeffafffffffff7fffb9ffbffeff6fffffefffffffaaff3fffff1feafffff6ffaff7ffffbfff9fffffb",
  "ff9ff9fffffffafffbffeffcfffffffb9fffffffff"]

/-- Packed bitset 60 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask60 : Nat := sunMask% [
  "g41/ag11/bfffffbfffdg23/dffffbffffffffbg17/eg137/eg14/dg29/dg58/eg71/bbg23/bg10/eg30/e",
  "g17/effffbg24/eff6feg12/affefffffffeffffff6ffefeg18/eff6g19/beg11/7fffffbg66/dg181/bff",
  "fffffff7feg17/bg35/7g32/effffffffbg19/bfff3fff7fbfffffaffffffff7g14/ag21/dg34/eg10/bg3",
  "0/eg65/eg23/9dg13/bffeg56/bfffffbg13/bfffbg20/eg20/bg41/bffffffffeffaffffffff5ff7fffff",
  "fff8g11/6fffffcffeg11/3ff7ffffff7fffffffeg17/eg11/eg11/eff7ffffff7g25/eg14/77fffff7fff",
  "fc5g34/e7g17/5g16/eg20/7fffffffbbffffffffeg29/efffffffefffffbg33/efbfffffbg11/bfffbg41",
  "/afffffag14/effeg20/effeg21/dfeg17/efffffbfffffbg21/5fffffdfag15/dfffffffafffffffff7ff",
  "fbbffbfffff6g14/affbg14/effafffffffbfffffffffbff9ffbg11/bffeffeg18/"]

/-- Packed bitset 61 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask61 : Nat := sunMask% [
  "g38/effaffeffffffffbg26/edg10/afffff9ffbg17/eg98/9ffbg32/bffag41/bffdfffffbffbg41/7fff",
  "ffbffeg14/3g56/bg23/bg89/eff6g14/2ff6g14/7ffffffff7g17/6g20/eg11/7fffffbg66/dg173/7fff",
  "ffffbfffffffff7g55/7g32/67fffffffbffffffff67g25/affffffff77g35/dg34/eg104/bffeg24/dg13",
  "/bg14/bg38/7fffffbffbffbffeg35/effbg29/bfffff7g23/bffffffffeg35/6fffffdg17/7fffffb7fbf",
  "ffffeg14/bffeg68/bfffff77g10/c5g17/7fbg14/e7g23/7g11/7fbg14/bff3ffffffffbfffffedfeg26/",
  "bffeg45/dg10/bg12/7fbg47/3g15/dfefffffffffdg10/effeffdffbff7ff7fffffffff5g19/efffffbff",
  "fffbffe7g23/dfag15/dg17/7ffff9ffbg29/bffffffffeg26/bg11/bg14/bfffffffff"]

/-- Packed bitset 62 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask62 : Nat := sunMask% [
  "g53/bfffffbfffdg37/bg17/eg21/7g130/dg29/dg47/7g23/bfffff7g23/7g29/bg83/eg29/eff6g14/2f",
  "f6g14/7ffeg23/6g20/eg11/7fffffbg66/dg149/7g23/7fffffffbg11/efffff2g62/effeg14/e7fffff7",
  "fbg23/bfff7fbfffffeg23/ag21/dg142/eg41/eg50/7fffff3g23/bg35/bg38/affffffffbffffffffeff",
  "affbfffff7ff7g20/6g23/7ffffff7fffffffeg17/efff7g19/eff7ffffff7g16/7ffffffffeg14/77g10/",
  "c5g34/eg18/5g16/eg20/7ffffffffbg110/bg44/effbg15/dfefffffffffdg10/eg24/5feg17/efffffbg",
  "27/5fffffdfeg15/dfffffffafffffffff7ffffbffbfffff6g14/aff3g14/7g41/effeg18/"]

/-- Packed bitset 63 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask63 : Nat := sunMask% [
  "g53/bg27/dg19/bg17/efffffeg63/7g28/9g32/dg14/bg29/dffffffffdffbffbg122/bg116/6g32/7g26",
  "/6g20/eg11/7fffffbg66/dg149/7g31/bg11/efffff3g89/bg35/effffffff77g19/bg15/dg34/eg107/e",
  "g24/dfdg71/bg44/eg14/bg47/9ffffffffeffaffbg29/6g23/7ffffff7fffffffeg38/7g53/77g11/5g34",
  "/eg36/7g19/3ffffffffbg14/dg71/dg21/7fbg29/bg17/3g15/dfefffffffffdg10/efffffdffbg41/bg3",
  "5/eg20/eg17/9ffbfffff6fffffeg26/7fffff7g20/dg17/dg18/"]

/-- Packed bitset 64 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask64 : Nat := sunMask% [
  "4f2fb66f6ff68fcf9fff0f933fffb2ffeffe0f0f9a0f4f9f0fff93g14/4ff60f0fff2f2f921fffdf2f2fb6",
  "4f8f92bf3fb38ffdbfcefefcbafeba0ff4f147fc54faff9947fff4affebf46ffdg13/aff41117ff1f02f49",
  "02ffc5413f51353f630b3f713f20f30f64f548b8f98ff0f51020f10fbbf99268f30ff8fff02ff90g12/8f4",
  "f101e0f1f131f111f0f50022f12f30f10d75fd7aeafbbefeefeaaaebeafaebbaaaebaffaebaaeafbfaaaef",
  "faaafbag12/afeebaffffffaaaebaffffffbbbfbbebaebfbbbfbbfba7baffe676ffeefeffef73ffa6f3ffa",
  "ebbf6a77ff6e6g22/e632feb6g10/aefaf2b632f7ef76ffb733ffffff676f76aaefba2f2ff3f22fb2fffff",
  "faeffba333f7ffa2fbag12/ef6f76f62f3fffffffafbfff222f32632f3af77ff7b33733d75f559bfd99fff",
  "777fffffffbbfbbf737339355fff33f91g12/df5d5597151f9b1f11ffffff933d13ffffff9b1f13ffffffd",
  "fddfd9a8cb88f8fb98accb8faacb88e8db98f8fbfceeffcg12/8fccf88e8dbfcffcfc8f8cf88aacbacbfeb",
  "8ffffff020530464c548a8c984f4c5f131511fabc9806051002141f422f90g12/8f4410060c1f0a04112f2",
  "e720224fa4386149b9fdbg12/aaaebaffffffa2263afaaebaffffffe6267fa22fbg13/af6f32b6f63fe676",
  "76bf7ff3ffffffe3f632bbbfbbffffffcecdffda8dbfefafbffffffffaadbfcefdffef8fbfdbbg15/cffdb",
  "fcfcdffcb8dbfefafffffadbfcb9fffffffff8a8df8efccfdffffffcf8ff98aaff8faacf89fddf98a8cff8",
  "aaff8g12/9fddf9ceccffcaacffafaefa8eacfafbaefadb9ffb02a53046e474eefcdc0fa41102a410faacb",
  "837b73756e45f02ef92g12/8fe49097b51f23a4120fac500fa41a53f75993b793020f304e6f768a8fd90f0",
  "f3b222f72faaf9806cf10f20f1ffaaf98g12/8f4f1f060f1f0f0f100f0f5fffffff4fff10931f13f205304",
  "6c5548a8c9f0f0411430410fafc980605ff2226bf022f94g18/062c1fffffff0f0c508aac9fcb8e98f3175",
  "346f57466c4548a8f981f84f1428c10faac9cffffff02841g19/9fc41f06d41f22a6b21f8e5082a412f7cf",
  "549bd71ff22570fe6454fbbd99ff2411f22414fffffff63510fb351ff22f90g14/6410feacbff2f490fffc",
  "50f2643ff32610f3375f024530464454ffcc980f4d910ff41ffafc9806451f4f441f13ff91g12/8f4411f6",
  "441f124c1f2f4c5f066412cfcefa935f13ffffff47f4d5dfdddd2f66b3cfccdcfbffbb8745900b449ffb6f",
  "91g12/8fcc9817449f834f920f4cd003649f436fd4935797fa8db8f6445cfa8c98ff8415f2ff10faacf8f6",
  "f510f2041ff22f9g15/4610f6051ff2f632ff2e50ff2f12f306f0f39713"]

/-- Packed bitset 65 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask65 : Nat := sunMask% [
  "f2fb66f6ff68f8f9fff0f933fffb2ffeffe0f0f920f4f9f0fff93g14/4ff60f0fff2f2f921fffdf2f2fb64",
  "f0f92bf3fb38ffdbfcefefcbafeba0ff4f147f454faff9947fff4affebf46ffdg13/aff41117ff1f02f410",
  "2ffc5413f51353f630b3f713f20f30f64f548b8f98ff0f51020f10fbbf99260f30ff8fff02ff90g12/8f4f",
  "10160f1f131f111f0f50022f12f30f10d75f57aaafbbefeefeaaaebeafaebbaaaebaffaebaaeafbfaaaeff",
  "aaafbag12/afeebaffffffaaaebaffffffbbbfbbebaebfbbbfbbf3a732ffe676ffeefeffaf73ffa6f3ffae",
  "bbf6a77ff6e6g22/e632f6b6g10/aefaf2b632f7ef76ffb733ffffff676f76aaafba2f2ff3f22f32ffffff",
  "aeffba333f7ff22fb2g12/ef6f76f62f3fffffffafbfff222f32632f32f77ff7b33733d75f559bfd99fff7",
  "77fffffffbbfbbf737339355fff33f91g12/df555597151f931f11ffffff933513ffffff931f13ffffffdf",
  "ddfd9a8cb88f8fb98a8cb8faacb88e8db98f8fbfceeffcg12/8fccf88e8dbfcffcfc8f8cf88aacbacbfeb8",
  "ffffff0205304644548a8c984f4457131511fabc9806051002141f022f90g12/8f441006041f0204112f2e",
  "720224f24306149b9fdbg12/aaaebaffffffa22632faaebaffffffa2267fa22fbg13/af6f32b6f63fe6767",
  "6bf7ff3ffffffe3f632bbbfbbffffffcecdffda8dbfefafbffffffffaadbfcefdffef8fbfdbbg15/cffdbf",
  "cfcdffcb8dbfefafffffadbfcb9fffffffff8a8df8efccfdffffff8f8ff98aaff8faacf89f9df98a8cff8a",
  "aff8g12/9fddf9ceccff8aacffafaefa8aacfafbaefa9b9ffb02a53046e474eefcdc0fa41102a410faacb8",
  "37b73756e45f02ef92g12/8fe41017b51f23a4120fac500fa41253f75193b713020f30466f768a8fd90f0f",
  "33222f72faaf98064f10f20f1ffaaf98g12/8f4f1f060f1f0f0f100f0f5fffffff4fff10931f13f2053046",
  "45548a8c9f0f0411030410fafc980605ff22263f022f94g18/06241fffffff0f0c508aac9fcb8e98f31753",
  "46f57466c4548a8f981f84f1028410faac9cffffff02841g19/9fc41f06d41f22a6321f8e5002a412f7cf5",
  "493d71ff22570f66454fbbd99ff2411f22414fffffff63510f3351ff22f90g14/6410feacbff2f410fffc5",
  "0f2643ff32610f3375f024530464454ffcc980f45110ff41ffafc9806451f0f441f13ff91g12/8f4411f64",
  "41f12441f2f4c5f026412cbcefa935713ffffff47f4d5dfdddd2f66b3cfccdcfbffbb07459003449ff36f9",
  "1g12/8fcc9817449f034f920f4cd003649f436fd4935797fa8db8f64454fa8c98ff0415f2ff10faacf8f6f",
  "510f2041ff22f9g15/4610f6051ff2f632ff2e50ff2f12f306f0f31713"]

/-- Packed bitset 66 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask66 : Nat := sunMask% [
  "dfffffefeff6g11/7bfffbfffffffafefbaffefbfeg25/efffffaf92dfffdfefafbffffffbffbfb3dfffff",
  "eefffeffffffcffdf7fffffffeffdfffffffefffffe6g20/57fffffffffddfefffded7f757fffffeffffff",
  "f39fb3ffffffbbbfbfffffd592cf9ffbbf99ae8fb8ffcfffa6ffbg15/cff0deefdfff9fd1dfcffce3efb2f",
  "feffef7fff7ffffffffeffebbbfbfefffffbbffbbffafbbafafbfeaefffaeg30/affafffffffbbfbbefeff",
  "ffbbfbffbb7bbffeffeg11/7ffaffbffffbbfef77fffeg23/ef32feg17/3f732ffeffffff73fffffffefef",
  "76feffffeffff7f2afbaffffffeeffbbfbfffffeffbg15/effef6ef7g13/ebaffaebfffaf7fff7b3b73g16",
  "/7fffffffffbffbfffffff9bdfffffffbg17/7ff7ff7fffdf5fffffffd3bd1ffffffffbbfbg13/ba9fbfff",
  "fffffaffbaffffffcfcdffffcfbfeg19/cffefffffffffdfecfddfecbadbafbffbbffffffb7b73be7fffeb",
  "bbfffefffffb3bf7bfbffbbafafbbefffffffffbg20/7ff7fffffffefeffee3a7fafbbfbffbbffbg13/bbg",
  "10/6ef7ffafffbfffffffefffff6g18/ef7af6ff7fffff76g13/bfffafbbffbfffffffeefffdbffbg14/bf",
  "dffdefdffefeg27/cfefffffadbfffefffffadfffbbfffffffffdfddg14/dffffdfffffafffdf99fddf9af",
  "efffeg19/dffdcfefffffafffefeffeg14/bffff3b5b3f6e7f7feffffcff5fff2afb9fbbdb9f7b7b7deeff",
  "fe6ffbg19/d7ffffffafb3dffdfffffffffbfffbf7f7f7dfffb7efef76ffffffcfff7fffffffffefbb8fcf",
  "98fbcfffffffbg15/cf1fcfefdfffcf54cfcfdfffffffefffbaf3bffbff9533eff776bfdf9fcff555dfdf5",
  "cfffd99afb5ffafffffeg27/5fffffffffdddccffd9fefbffaffb77fdffdffefefffda9fdfdffffddb8f9d",
  "faad9dffffffeeg24/efbfdeffdfffbfbbdfdfdddbad9bffeffffbffbffbbdfffff777fbbfffffff55faaf",
  "fcfffffffebdfcfbffdff6ffbg15/e716feefffffff97fffdddf3e73ffbaffeffb77ff3f533f6f776g16/1",
  "ffbfd99f7d51fffdf9ff7ffbg15/cfb9f6ef5fffcd1ffffddff7e532fffffaf3ff37ffffffe7ffffdfdfff",
  "efffffdfcffefbfffb87cdff8bcg23/dffbg12/cfedfeffffffefeffff7fffffb9dbbffe77fffbfbffff5f",
  "5ffffffffaff9ffffffffefbg21/d711feff5fffff32ffefdcffaf9ffbaffffbb733"]

/-- Packed bitset 67 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask67 : Nat := sunMask% [
  "ffffffeffffeg12/bg58/6ffffffeg23/eefffeg19/eg10/efffffe6g21/7g12/effffef7f7g15/bg22/9a",
  "fffffffffdag11/bg34/ddfffffebfffefffffeg30/bbg10/bg11/aeg33/efffffffbffffeffffffbfffff",
  "bg35/eg33/eg19/bfffefffffffff7ffffffffeffff6feg11/ag10/eeg11/eg21/eg18/ebffffeffffef7f",
  "ff7fbg29/bg10/bg60/bg17/eg11/ag10/eg11/eg22/eg12/cffdfeg18/bg24/7g64/effffefffffffbg29",
  "/6fffffag17/eg21/eg11/6g19/bg11/effffdg24/eg55/dg56/afffffeg35/effffeg21/dg21/7fffffbf",
  "ffdg13/7g33/7dffdg15/7g15/7g71/5g30/effffeg24/efffffafffffeg38/dfccffdffeg144/ag63/df3",
  "fffffffffeg145/bg71/7g39/dg35/5g11/7fffffdg17/7"]

/-- Packed bitset 68 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask68 : Nat := sunMask% [
  "ffffffeffffeg12/bg58/effffffeg24/efffeg19/eg39/7g17/ef7f7f7g13/7fff7g19/2fffffbfffdfeg",
  "33/5g11/5g23/7g11/eg12/bbg16/eg48/bg11/bfffffff7fffffffeg25/eg35/eg21/efffffffff7g27/3",
  "g47/7g29/7fffff7f7g27/bg41/7g17/bfdfffffffffbg29/ag57/eeffffeg19/7ffffe7g17/3fffffbg41",
  "/7g10/effffee3fffefffffffbg29/6fffffag11/eg29/6fffffffff6g19/bg11/eg29/eg55/dg17/dg38/",
  "ag29/eg11/eg26/dfff6fffffeg11/2fffffbg11/eg29/7g39/7g77/5g19/3fffffffff7fffffeg77/efff",
  "dg191/7f7g11/7fffffdg15/7fffffff7f6g27/dg35/df6g33/7g31/bg11/bg59/7fffffffdfffff7g59/7",
  "f7fefffffffff7g21/7f7"]

/-- Packed bitset 69 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask69 : Nat := sunMask% [
  "ffffffefeffeg12/bg11/afeffaffeg35/affaffffffefag11/bffbg11/eg97/b9ffbg18/bbg10/af9ff8f",
  "fffffbg31/9ff9fffffdebfffbg121/bbffbg20/affbfffffbg32/effbg19/bfffaffeffffff7ffffffffe",
  "feff6g13/baffeffffffeg31/eg21/efefffeffffefffff7b3b7g27/bg10/bg48/bbg10/bg33/affffffff",
  "dfffffeg39/effffeg19/7g29/bfffbffffffeg60/bfffbg25/7effffbfffbg32/effbg11/6g19/bfffbff",
  "ffffffeg22/bfffffffdffefeg41/eg56/bfffdf9afeg23/dffdffffffffafffefeg22/3f5g21/7fffffff",
  "ffbffbfffffeg35/aff3fffdg17/7ffffffffefeff6g23/bffffffffeg23/cg11/cff4efcfffffffffefff",
  "feffbffbffb7fbeff7feg17/effffffeg52/eefffffeffffeffb7g111/bbdfffff7f7g13/bfffeffffffff",
  "bffcg45/dfdfbfffffffffeffb7fffbf5f3f7f7g21/bfffbfffdg28/cffbfffffffffdfffffdffffeffbff",
  "fffffbfff7ffffffeg19/effefbfffbffdfffffeg23/dffbg15/dg10/eg10/b9ffbg29/bffffffffeg23/d",
  "ff9g11/2ffeffcffffffffeffffbfff3"]

/-- Packed bitset 70 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask70 : Nat := sunMask% [
  "ffffffeffffeg12/bg16/eg41/effffffeg28/eg77/eg19/3fff7ffffffbbg10/b7fffffbfffdg12/bg34/",
  "5g23/7g131/7g47/7g19/bfffefffffffff7g25/7fbg47/7g33/7fbg19/7fffffffffbg41/7g17/bg11/bg",
  "87/eeffffeg19/7f7fffffffffbg17/bg10/eg41/effffeg13/bg29/7fffffbg41/7fffffffff6g19/bg17",
  "/bg17/bfdffffffffeg29/eg68/dfdffffffag29/eg11/eg26/dg21/7g47/7g13/dg17/7g85/5g30/effff",
  "ebg76/eeg23/eg35/eg74/7g13/7g17/eg27/7f7g15/dfdg15/7fffbf7f7f7f7feg19/bfdg53/dg51/bg57",
  "/eg41/5g11/dg35/dg11/7fffffdg13/bfff7"]

/-- Packed bitset 71 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask71 : Nat := sunMask% [
  "ffffffeffffeeg22/efffffeg41/eg31/efefefffeg53/7f7fffffffff5f7fffffef3f7f7fff6fff3f7f7f",
  "ffff5f6fffeebfffffffff5fafffffbfffdfeg33/5fefffffffff5g13/7fffffffff7fffffffffefeebg11",
  "/bfffffffffeffffffeag47/bg11/bfffffff7fffffefefffefffffff7fffffffffefffff7g31/7feg17/3",
  "f7f6fffffffff7f7ffffff77g10/7ffff7fbg47/7g22/77fffff7fff7fff7g27/bfffff7f7g33/7g17/bg1",
  "1/bg19/efffffffdfag16/eg38/efceffffeg18/7ff5ff66feffeaffff6g12/afffef6f7ffeaffff7g23/6",
  "6fffffff6f76ffff6ffffff77fffffbg29/afffffafefffffffffeg29/7fffffff6f6g13/7f6fffbg10/ee",
  "fffffaffffeg12/bfffffeffffeg68/dfdg12/eg14/cfcffffffeg29/eg11/eg14/eg11/5fff6f6fffefef",
  "ffffffffafffffbfdg35/7fff7fffffff6g15/7f7ffffffff7ffff57g11/7g12/bg51/5g19/3fffffffff7",
  "7efffefefeff7ffff7fffffffafefef6g10/7g40/6fbfefffffefff3fff7ffffffeefeffebg11/bfffffag",
  "10/eag49/eg25/efffdfffffff7g17/eg39/4f4fffff5fffefffff6fffff7fffffff7f6fffeg19/afffcg3",
  "5/df6g49/dfffffff7fffffffbg11/bg27/dg17/4g13/3fffffffdfdfff7fffafcfffffff5fffffffafeg3",
  "5/7f5fefffffffef7fffff5fffffffff6fffff7f7"]

/-- Packed bitset 72 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask72 : Nat := sunMask% [
  "ffffffeffffeg165/7f7g19/7f7f7g17/5fffffffbfffffffff5fafffffbfffdfeg33/7fefffffffffdg23",
  "/7g11/efbg11/bg16/eg48/bg11/bfffffff7fffffefffffeg77/7g11/7fffffffff7g17/bg47/7g29/7ff",
  "fffff7g27/bg41/7g17/bg11/bg29/ag57/eeffffeg21/7ffe7fefffbg17/bg41/7g10/effffeg13/bg103",
  "/eg15/eg29/eg73/dfdg36/eg29/eg11/eg30/6fefffeg11/afffffbg41/7g65/bg71/3fffffffff7fffff",
  "eg11/7fffffffbfeg55/efbfefffffefff3fff7ffffffeffeg21/eg10/eeg49/eg37/7g17/eg41/effffff",
  "fffefffffefffff7fffffff7f6g27/dg37/eg49/dg15/bg11/bg45/eg13/7fffffffdfdfff7fffafffffff",
  "ff5g45/7f7feg31/7f7"]

/-- Packed bitset 73 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask73 : Nat := sunMask% [
  "ffffffeffffeeg22/eg143/7g19/bfffffff7g13/7f6fffeebfffffffff5fffffffbfffdfeg33/7feg33/7",
  "g11/eebg21/efffffffbg59/bg13/efffffeg99/7g65/7g23/7fffff7fffffff7g27/bg41/7g17/bg11/bg",
  "93/eg25/7fffffbg17/bg41/7g15/7g51/eg65/eg45/eg142/eg11/eg14/eg15/6f6fffefeg53/7fff7g25",
  "/7g39/bg71/bfffffffff7fffffefefefffffff7fffffffafefefeg51/6fbfefffffefff3fff7ffffffeff",
  "fffeg18/eg99/7g17/eg47/7fffefffff6g13/7fffffeg19/efffcg37/eg49/dg15/bg11/bg45/6g13/3g1",
  "7/efcfffffff5fffffffefeg35/7f7g17/7g15/7f7"]

/-- Packed bitset 74 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask74 : Nat := sunMask% [
  "ffffffeffffeg29/eg135/7f7g11/7fffffff7f7f7g17/5fffffffbfffffffff5fffffffbfffdg35/5g11/",
  "5g23/7g111/7g19/7g47/7g19/3f7f6fffffffff7f7g23/7g49/7g29/7fff7fff7g27/bg41/7g17/bg11/b",
  "g88/effffeg21/7ffe7fefffbg17/bg40/e7g10/effffeg49/bg41/7fffffffff6g15/efffbg17/bg97/df",
  "dg27/dfdg36/eg11/eg26/7g69/7g39/dg77/5g19/bfffffffff7fffffeg11/7fffffffbfeg55/efbfefff",
  "ffefff3fff7ffffffeffefffbg17/bg61/eg25/efffdfffffff7g17/eg47/dfffefffffefffff7fffffff7",
  "fffffeg19/bfffdg35/df7g57/7fffffffbg11/bg27/dg17/cg13/7g27/5g47/dg11/7fffffdg17/7"]

/-- Packed bitset 75 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask75 : Nat := sunMask% [
  "ffffffeffffeg165/7g11/5fffffffff7f7fffff7fff7f7fffffff5fffffeg11/5g11/dg35/7g11/5g23/7",
  "g111/7fffffefeg11/7fffffffffeg37/7g21/7f6fffffffff7f7fffffff7g10/7ffff7g49/7g23/7fffff",
  "7fff7fff7g27/bg41/7g17/bg11/bg93/eg24/7ffffffbffff7g12/bg16/7g23/77fffffffff7g12/77g91",
  "/efeg15/eg21/effffeg18/eg75/dg12/eg14/dfdg36/eg11/eg14/eg11/7fff6f6fffeg11/eg43/7fff7f",
  "ffffff6g17/7g14/7g11/7g84/bfffffffff77ffffeffffff7ffff7fffffffbfeg55/efbfefffffefff3ff",
  "f7fffffffefefffbg17/ag61/eg25/eg11/7g17/eg39/6fefffffffffefffff6g13/7fffffeg19/afffdg3",
  "7/6g65/bg11/bg45/eg13/3g17/efffffffff5fffffffffeg35/7g13/7g15/7fffff7f7"]

/-- Packed bitset 76 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask76 : Nat := sunMask% [
  "ffffffeffffeg12/bg11/affffeg41/bffffffeg10/efffffbg11/efffffeg63/7g28/1ffbffffffbf9fff",
  "ff7fffbf1fffffbff9af9ff8ffffffbg29/bf1ffbfffffdeffffbg122/bffbfffff7ffefffffefffffaffb",
  "fffffbg33/7fbfff7g19/affeff6fff7ffffffffefeff6fffffeff6ff7ff2ffeg14/7g21/efeff7g18/efe",
  "ffeffffffff7ff7bfbg42/dffffbg18/dg52/8ff8ffcffdbffff9ffefffbf9ff9ffcg21/bffff9g29/dfff",
  "ffffff7f7g11/eeg16/bg60/effffefffffbg12/bffffbffffffff6ffffffffbffffffff6fffff7g15/af6",
  "ffffff7ffff77f6g12/effffefffffbfffffffffdffff8g17/bdfffffdffffcg29/cg21/efdfffffffffbf",
  "bffbg12/efcffdffaff8fffdf9fffdf9ffcdg23/dfdffcdffffag11/afffffeffefffffbffb5f7g20/efff",
  "fffdfbffbfffffedg22/edfffff5ffffa7f3fffdffffaffbfffffffff7ffff9ffbefeff6fffffdef6fffbf",
  "fffaffaff9afcffaff4fffffbg15/afefffffefffff6ff6g12/effff6ff3ffbff37fbeffffebfbfffef7ff",
  "fff3ffeffffffeg13/7g23/7g15/efffffeffffeff37ffffffffefedffff8ff9fffffdffdff9ffag11/eg2",
  "1/bff7ffffdfffffb7f3ffdffdffbffbffcff5ffffffffbfffffedfeffbffdfffffdffbffdffffffffbffe",
  "fffdg23/dfdffedg11/dfdffeffffffffeffbffffff5f3fffdg10/eg12/dfbbfedfffffdg20/bfedfbff45",
  "ffbffdg16/cffeg12/eg11/ef6fffffcffefffffbbfdfffff4fffff7g15/efeffbffffffbg13/efffef6ff",
  "fff7fffff9ffbffeffefffffeffdff5fffffaffaffbfffffaff6fffff7g17/7ff9g11/2fffffdffffffff4",
  "fffffbff3"]

/-- Packed bitset 77 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask77 : Nat := sunMask% [
  "g11/eg29/eg77/eg69/7g28/9ffbffffffffdg20/dff9ff8g38/9ffffffffdfffffbg134/eg11/affbffff",
  "fbg33/7fbg23/affeff6g14/eff6g14/affeg38/eg23/effeg11/7ffbg119/cg14/bffffffffdfffffeg66",
  "/7g31/bg98/effffffffbg32/eg12/7g19/eg39/dfffffdffffeg53/dg42/df9fffdf9ffeg24/dfdffffff",
  "ffag30/5g22/effffffdfbffbfffffeg35/a7fffffdg17/7g10/eff6g23/bffffffffeg23/eg11/eg20/ef",
  "fffffffb7fbfffffeg14/bffeg71/efff7g10/edffffcg54/7g10/b7ffffdffdffbffbffeff7ffffffffbf",
  "ffffedfeg26/bffeg45/dfdg11/efffffffff5f3g27/dfbffedg28/edg11/dg16/cffeg32/effefffffbff",
  "dfffffeg23/effbg38/dfffffeg26/bffffffffeg26/9g17/dg17/7"]

/-- Packed bitset 78 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask78 : Nat := sunMask% [
  "ffffffeffffeg12/bg16/eg41/bffffffeg16/bg11/eg69/7g28/9ffbffffffbg11/bfffffffbff9ffbffa",
  "ffffffbg31/9ffbfffffdeffffbg134/efffffefffffag48/7g19/effeffffff7g25/7ffbg80/7ffbg129/",
  "bg86/7g14/eg16/bg71/bg35/bg32/eg12/7f6g23/bg32/bdg10/eg29/eg23/dg27/efcg20/bffeg26/dff",
  "edffffag11/ag17/b7g22/eg11/bfffffeg30/5ffffa7fffffdffffag12/7ffff9fffefeffeffffffeg13/",
  "affbffeffag26/efffffefffffeff6g20/bffbffbfffeffffebfffffefffffffbg63/efffffefffffffbff",
  "fffffffefefffffag17/ag47/bffbffffffffbffbg14/bffffffdffffbffffffffdffbg11/bg36/dg11/df",
  "dg14/bffffff5f3fffdg23/dfbg35/bfff5g22/dg27/efefffffeg17/eg26/bg26/eg29/dff5ffffffffaf",
  "fbffffffffeg26/9g11/2fffffdffffffffcfffffbff3"]

/-- Packed bitset 79 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask79 : Nat := sunMask% [
  "g11/eg107/eg69/7g28/9g32/dg44/9ffffffffdfffffbg134/eg54/7g28/eg20/6fffffeg26/7g26/7g20",
  "/effeffffffff7fffffbg47/bg18/dg149/7g31/bg107/bg44/77g35/dffffcg17/bg11/eg107/eg24/dfd",
  "ffffffffbg17/eg53/eg35/bg14/bg14/9fffffeff6fffffdg17/dg14/bg29/7g23/7g14/eg38/7g53/7g1",
  "1/edffffcg29/eg24/7g10/b7g13/bffeff7ffffffffbffffffdfffffffdg69/dfdg21/5g31/bg33/dg28/",
  "cg53/eg26/bg20/eg32/eg14/affbffffffff6g26/9g17/dg18/"]

/-- Packed bitset 80 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask80 : Nat := sunMask% [
  "g11/eg95/bg11/eg69/7g28/9ffbg26/bffdff9ff8g38/9ffffffffdfffffbg134/efffffeg54/7g22/eg3",
  "2/7g83/7ffbg42/dg79/efffffdg17/dg29/dg39/7g139/bg71/bfffffffffdffff8g17/bffffffdffffeg",
  "65/bffbg14/eg18/dfbffedg28/edffffbg11/ag17/b5g34/bfffffeg30/5ffffb7fffffdffffag12/7fff",
  "f9fffffeffeg23/dffcffag62/bffbg11/eg104/efffffeffbg51/7g10/b7g13/bg14/bffffffdffffbfff",
  "fffffdg14/bffffffdg25/dfffdg11/dfdg14/bffffff5f3g29/bg35/bfff5g22/dg29/eg17/dfffffcg47",
  "/eg32/effdffdffffffffaffbfffffaffeg26/9g17/dg18/"]

/-- Packed bitset 81 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask81 : Nat := sunMask% [
  "7ffffeeffffeg11/bg12/eg46/bffffff6ffffe7g10/bfffffffffefeg29/eg27/7g11/5fffffdfefff7ff",
  "fffefffff7ffff1ff9fffffefffffaff1ff9ffffffffbff9ef9ff8ffffff7g23/7fffffff1ff97f7ffcg14",
  "/7g113/e7g10/effeffeg11/ag38/7fff6g16/b7f6ffeffffff7f7ffffffff7g11/3ff3g50/3g15/7f7ff3",
  "ffffffff7ff7ff37g28/bfffffbfffffdfffffbg17/7fffff37ffff5g11/3g29/8ffaef8ffbg14/dffdg24",
  "/effffbffafffffffffeffffaffffffeg11/7f45fc6f6cfffffdff6f4g11/bg15/7g23/7f2effffffff6f7",
  "ffag53/bg14/7g17/6g11/76f6ff7ffbfffffffffefffffffbffffffffefffff8fffeg13/bg33/efffffff",
  "eg23/dg11/affafffcffffffffefeg12/dfbfffdfbffbfffffbg20/bffecffffacffefffffffaefffffeg1",
  "0/a7fffff4fffffdffffbg48/7fffff5ffffa4fffffdffffa7g11/7ffff8ffc6f6ffeff8ffb6ffffbfffff",
  "fffaff9ffcff8ffffffffbg15/ef6fff7f2fffff2ff2g20/7ffbff3ff37ffffeffbfff7f3ff7g11/bg12/7",
  "g23/7f3g11/7ffeffbefffffefffffff3fff7f6efeeffffeffafffffbffffffffeg11/bg23/e7fffff7fff",
  "fb7f3ffffffefb6f2g14/a7f2ffe6feffbdfbffaff5g14/bffaffffffffbg20/9ffecg11/dfdffeeffffee",
  "fffff7ffff77f2fffcfeffddfafffffbfffffffffdf9g35/9ff74ffff7effff5dg10/deg22/dfff6f6ff7g",
  "12/efcg45/6f7ffc6f6fff6feg26/eff9ff5ffffffffaffbfffffag26/7ff9g11/2ff7ffcff2fffff4ffff",
  "fffff"]

/-- Packed bitset 82 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask82 : Nat := sunMask% [
  "ffffffeffffeg95/bg11/eg29/eg27/7g11/7fffffdfffff7g16/9ffbg14/dg14/9ff9ff9g38/9ffbfffff",
  "cg129/7g13/effeg11/ag38/7fff7g17/7f6ffeffffff7f7g23/7g83/7ffbg47/bg41/bg29/bffaffdg17/",
  "dffdg42/effffag21/7ff6fefffffffff6feg63/effffeg86/eg12/7f6g23/bg14/9g59/eg23/dg27/efeg",
  "14/bfffdfbg32/edffffafffefffffffag17/b7g71/5ffffa7fffffdffffa7g11/7ffff9fff6feffefffff",
  "f6g13/effbffcffaffffffffbg17/efffffefffffeff6g23/bffbffb7ffffeffffff7g16/bg53/eg26/eg2",
  "3/eg47/bffbffffffffbffbg14/bff7ffeffeffbffffffff7g14/bffeg32/edg11/dfdffeg12/7fffff7f3",
  "fffffeg21/df9g35/9fff5g11/dg34/dfff6feff7g14/dg45/effffeffffffefeg26/effdff5ffffffffag",
  "38/9g11/2fffffcffafffffcfffffffff"]

/-- Packed bitset 83 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask83 : Nat := sunMask% [
  "ffffffeffffeg11/bg66/7fffff7g10/bg69/7g11/5fffffdfffff7g11/7fffffff9fffffeg11/dg11/9ff",
  "fff9g30/7g16/cg129/7g67/7g21/7g11/7f7g23/7g83/7fff7g127/bg17/dg42/effffag21/5ff6g11/6g",
  "53/7g11/6ffffag99/6f6fffffbfffffffffeg26/eg94/ag12/eg14/dfbfffdg41/cffeffffffffefffffe",
  "g11/7fffff6fffffdg53/7g11/4fffffdfffff7g11/7ffffffff7g11/7g94/37ffffeffffff7ffff7g11/b",
  "g36/7g16/efffefffffefffffff3fffffffffeg13/bg59/bffffffeffefbg15/7g83/dfffffefffffeffff",
  "f7fffffff2fffffeg11/bg11/9g35/9g54/6ffff7g60/6ffffcffffffeg34/5g47/9g11/3fffffdg18/"]

/-- Packed bitset 84 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask84 : Nat := sunMask% [
  "ffffffeffffeg24/eg46/bffffffeffffeg11/bg11/eg29/eg39/7g23/7ffff9ffbg14/dg14/def9ff8g38",
  "/9ffbfffffdg140/efffffeg11/ag42/7g22/eg29/bff7g50/bg32/7ffbg47/bg23/bg50/afffffbg17/dg",
  "29/bg17/bg21/7g14/6g124/bg32/eg12/7f6g38/8g17/bg41/eg23/dg11/bffbg12/efeg18/dg10/bg23/",
  "edffffbg11/ag17/b7g16/bg48/7fffff5ffffb7g10/ag12/7ffff9fff6feffeff8ffb6ffffbffffffffef",
  "fdfffffaffffffffbg15/efefffffaffffffff6g23/bffbfff7ffffeffbfff7fbg14/bg38/bg39/efeffff",
  "feffag62/bffbffffffefbffag14/bg11/bg23/bg36/dg11/dg23/7f3g17/bg11/9g35/9fff5g22/dg23/d",
  "fff7feff7g14/dg57/6feg26/eff9ffdffffffffbffbfffffag29/9g11/2fffffdffffffffcfffffffff"]

/-- Packed bitset 85 in the quad geo1r02neg z certificate. -/
noncomputable def certificateQuadGeo1R02NegZMask85 : Nat := sunMask% [
  "fffffeeffffeg11/bg12/eg53/6ffffe7g10/bg69/7g11/7g11/7g11/7fffffffbg29/9g53/dg129/7g71/",
  "6g17/7g37/3g66/7g16/7g125/aeffffbg17/dg47/bffffffeg14/7g14/6g65/7g104/6f6g42/eg94/ag12",
  "/eg20/dg35/cfffffcg11/efffffeg11/7g65/7fffff5fffff4g11/7g11/7g116/7ffffeffffff7g16/bg5",
  "7/efffffefffffffbfffffffffefffffffafffffbg59/bffffffeffefag87/dg11/dg25/2fffefeg11/bg1",
  "1/9g35/9fffcfffffeg17/eg26/6ffff7g60/7fffff6fffffeg52/bg29/9g11/3fffffdg18/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R02NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R02NegZMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R02NegZMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R02NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R02NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R02NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R02NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R02NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R02NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R02NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R02NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R02NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R02NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R02NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R02NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R02NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R02NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R02NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R02NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R02NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R02NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R02NegZMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R02NegZMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R02NegZMask23
private noncomputable def m25 : Nat := certificateQuadGeo1R02NegZMask24
private noncomputable def m26 : Nat := certificateQuadGeo1R02NegZMask25
private noncomputable def m27 : Nat := certificateQuadGeo1R02NegZMask26
private noncomputable def m28 : Nat := certificateQuadGeo1R02NegZMask27
private noncomputable def m29 : Nat := certificateQuadGeo1R02NegZMask28
private noncomputable def m30 : Nat := certificateQuadGeo1R02NegZMask29
private noncomputable def m31 : Nat := certificateQuadGeo1R02NegZMask30
private noncomputable def m32 : Nat := certificateQuadGeo1R02NegZMask31
private noncomputable def m33 : Nat := certificateQuadGeo1R02NegZMask32
private noncomputable def m34 : Nat := certificateQuadGeo1R02NegZMask33
private noncomputable def m35 : Nat := certificateQuadGeo1R02NegZMask34
private noncomputable def m36 : Nat := certificateQuadGeo1R02NegZMask35
private noncomputable def m37 : Nat := certificateQuadGeo1R02NegZMask36
private noncomputable def m38 : Nat := certificateQuadGeo1R02NegZMask37
private noncomputable def m39 : Nat := certificateQuadGeo1R02NegZMask38
private noncomputable def m40 : Nat := certificateQuadGeo1R02NegZMask39
private noncomputable def m41 : Nat := certificateQuadGeo1R02NegZMask40
private noncomputable def m42 : Nat := certificateQuadGeo1R02NegZMask41
private noncomputable def m43 : Nat := certificateQuadGeo1R02NegZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo1R02NegZMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R02NegZMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R02NegZMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R02NegZMask46
private noncomputable def m47 : Nat := certificateQuadGeo1R02NegZMask47
private noncomputable def m48 : Nat := certificateQuadGeo1R02NegZMask48
private noncomputable def m49 : Nat := certificateQuadGeo1R02NegZMask49
private noncomputable def m50 : Nat := certificateQuadGeo1R02NegZMask50
private noncomputable def m51 : Nat := certificateQuadGeo1R02NegZMask51
private noncomputable def m52 : Nat := certificateQuadGeo1R02NegZMask52
private noncomputable def m53 : Nat := certificateQuadGeo1R02NegZMask53
private noncomputable def m54 : Nat := certificateQuadGeo1R02NegZMask54
private noncomputable def m55 : Nat := certificateQuadGeo1R02NegZMask55
private noncomputable def m56 : Nat := certificateQuadGeo1R02NegZMask56
private noncomputable def m57 : Nat := certificateQuadGeo1R02NegZMask57
private noncomputable def m58 : Nat := certificateQuadGeo1R02NegZMask58
private noncomputable def m59 : Nat := certificateQuadGeo1R02NegZMask59
private noncomputable def m60 : Nat := certificateQuadGeo1R02NegZMask60
private noncomputable def m61 : Nat := certificateQuadGeo1R02NegZMask61
private noncomputable def m62 : Nat := certificateQuadGeo1R02NegZMask62
private noncomputable def m63 : Nat := certificateQuadGeo1R02NegZMask63
private noncomputable def m64 : Nat := certificateQuadGeo1R02NegZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo1R02NegZMask65
private noncomputable def m65 : Nat := certificateQuadGeo1R02NegZMask66
private noncomputable def m66 : Nat := certificateQuadGeo1R02NegZMask67
private noncomputable def m67 : Nat := certificateQuadGeo1R02NegZMask68
private noncomputable def m68 : Nat := certificateQuadGeo1R02NegZMask69
private noncomputable def m69 : Nat := certificateQuadGeo1R02NegZMask70
private noncomputable def m70 : Nat := certificateQuadGeo1R02NegZMask71
private noncomputable def m71 : Nat := certificateQuadGeo1R02NegZMask72
private noncomputable def m72 : Nat := certificateQuadGeo1R02NegZMask73
private noncomputable def m73 : Nat := certificateQuadGeo1R02NegZMask74
private noncomputable def m74 : Nat := certificateQuadGeo1R02NegZMask75
private noncomputable def m75 : Nat := certificateQuadGeo1R02NegZMask76
private noncomputable def m76 : Nat := certificateQuadGeo1R02NegZMask77
private noncomputable def m77 : Nat := certificateQuadGeo1R02NegZMask78
private noncomputable def m78 : Nat := certificateQuadGeo1R02NegZMask79
private noncomputable def m79 : Nat := certificateQuadGeo1R02NegZMask80
private noncomputable def m80 : Nat := certificateQuadGeo1R02NegZMask81
private noncomputable def m81 : Nat := certificateQuadGeo1R02NegZMask82
private noncomputable def m82 : Nat := certificateQuadGeo1R02NegZMask83
private noncomputable def m83 : Nat := certificateQuadGeo1R02NegZMask84
private noncomputable def m84 : Nat := certificateQuadGeo1R02NegZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [16, 13521, 46045, 38770, 17249, 22549, 77904, 121229, 25459, 50340, 50903, 157465, 226, 22570,
    31582, 31589, 29764, 25540, 31508, 5691, 150012, 17942, 134750, 121247, 17361, 19506, 84963,
    153721, 71954, 140, 29779, 126834, 17341, 13706, 39252, 136971, 81779, 22619, 501, 191271,
    80497, 17565, 80187, 52548, 119496, 140703, 6582, 6595, 108866, 81225, 122792, 18951, 59672,
    141512, 33432, 46530, 30099, 951, 5889, 95272, 49707, 148447, 94718, 80691, 101487, 153221,
    47152, 6502, 164693, 67916, 34251, 158016, 130846, 19808, 61200, 1210, 67772, 77881, 154538,
    186148, 101315, 110342, 23791, 31335, 30802, 148993, 19584, 6785, 90127, 30798, 77176, 33599,
    6640, 96718, 55514, 51029, 155425, 34556, 55979, 101521, 55805, 14140, 134791, 147813, 59643,
    24344, 134288, 145975, 2436, 57303, 109192, 105441, 174804, 149893, 46945, 72596, 26652,
    40268, 153910, 2033, 8019, 161167, 166650, 87766, 86276, 168341, 49616, 94743, 49748, 22688,
    95669, 7158, 105397, 60606, 180230, 127793, 101516, 66169, 140269, 26278, 26146, 49565,
    153784, 34814, 26315, 96327, 113861, 2448, 164719, 1827, 26386, 20578, 62438, 171143, 178479,
    52651, 32933, 98207, 23675, 115571, 148506, 19146, 53408, 41309, 54950, 164888, 159617, 86769,
    63679, 41374, 150851, 164787, 85172, 60765, 95838, 97797, 139410, 47108, 150640, 59830, 64273,
    102388, 56943, 110510, 63759, 184876, 134533, 118216, 24812, 98517, 86263, 73935, 78467,
    105271, 105416, 18080, 82140, 162949, 77190, 40476, 108915, 111756, 154349, 135282, 40535,
    77226, 128391, 19088, 102156, 68755, 119179, 191288, 15129, 115659, 153940, 66154, 36535,
    164780, 122947, 30254, 154390, 155887, 77088, 69246, 42200, 164732, 15334, 85082, 22890,
    49896, 73503, 118207, 49951, 103349, 131614, 166700, 188168, 2982, 71429, 35664, 31994, 15009,
    102024, 165676, 32848, 154329, 42103, 56449, 86549, 7691, 76936, 32067, 105645, 191751, 99005,
    51772, 8602, 2197, 87595, 101609, 22513, 85679, 96095, 42030, 176870, 21685, 184921, 197262,
    205213, 104073, 177426, 99235, 27690, 165324, 9980, 51997, 192450, 193099, 177506, 123137,
    190626, 120227, 190758, 185061, 178703, 71299, 146447, 156130, 99638, 134579, 88322, 204374,
    99654, 205227, 205240, 106575, 91882, 172286, 205262, 205266, 120330, 193304, 193620, 159979,
    182054, 64960, 43277, 71495, 182076, 184501, 175662, 86891, 205291, 176230, 88627, 191156,
    10898, 167143, 185210, 160190, 74275, 88696, 107076, 123459, 77612, 74354, 33389, 185226,
    93903, 197912, 116966, 185270, 162518, 43929, 52208, 169666, 43960, 74517, 11221, 117094,
    93988, 178916, 158125, 205297, 184131, 192728, 130067, 83683, 79705, 91081, 179772, 118473,
    185427, 169874, 4840, 185465, 80457, 185500, 205313, 5035, 129082, 173708, 58683, 185585,
    121674, 23850, 28866, 75371, 175215, 180182, 48825, 205329, 205350, 205366, 117393, 165076,
    205377, 81081, 158485, 100414, 25365, 178263, 159331, 28979, 165190, 188693, 164208, 58830,
    159204, 175270, 205403, 192277, 205412, 48869, 12271, 125580, 200411, 45069, 5419, 129267,
    113267, 140931, 79795, 75866, 16757, 168196, 160944, 185827, 45468, 38493, 12918, 108348,
    76151, 70415, 152722, 205431, 205444, 111178, 205470, 117770, 77764, 185862, 147674, 200642,
    45595, 89870, 205483, 185916, 108500, 205502, 153532, 173818, 205508, 121708, 185948, 108669,
    62490, 84912, 180963, 104547, 101118, 205533, 59488, 185955, 101182, 182963, 13489]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [60423, 21534, 17080, 161522, 13557, 49183, 22423, 158141, 52465, 67570, 130517, 110171, 17308,
    134847, 60435, 71887, 31320, 61115, 92132, 71919, 46064, 94617, 55694, 101339, 55731, 55770,
    61064, 13907, 17236, 62852, 14103, 13895, 13617, 34715, 63092, 115495, 408, 416, 49422,
    111224, 333, 46387, 134241, 155032, 79169, 6161, 14507, 54542, 25762, 25827, 59551, 25901,
    53097, 136007, 101408, 46550, 18861, 17383, 39096, 34331, 76874, 47174, 39161, 25926, 52909,
    101363, 193250, 171064, 26048, 101455, 155338, 162595, 14640, 73108, 7330, 126053, 95225,
    92325, 34353, 38883, 819, 34521, 164687, 46490, 127767, 14987, 56540, 92486, 63008, 105813,
    150440, 129549, 34868, 145836, 166392, 36081, 164871, 125421, 157513, 134451, 51217, 126083,
    183838, 197950, 73519, 69062, 155717, 2913, 205543, 73614, 155749, 61590, 20468, 13716, 29933,
    67676, 26074, 46311, 103750, 114022, 115285, 47242, 63251, 7573, 155578, 26557, 165152, 54862,
    95523, 163050, 1853, 67451, 122902, 26664, 27069, 9225, 189755, 24027, 162143, 41886, 163138,
    82299, 95568, 17893, 47918, 82486, 36576, 137410, 186170, 55083, 153391, 55102, 168954,
    186421, 120208, 3498, 33539, 116387, 145504, 192530, 182028, 195517, 163724, 136886, 83462,
    192690, 80915, 100045, 28743, 30547, 89186, 165030, 141561, 148282, 79782, 140922, 45652,
    85505]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [46010, 19397, 17178, 136423, 76474, 38747, 71979, 5659, 349, 135028, 144840, 5668, 130760,
    84986, 150185, 6237, 19910, 33524, 55467, 1031, 91250, 109299, 21676, 51978, 31076, 68701,
    80536, 46751, 14389, 87230, 1670, 62072, 125842, 190609, 131159, 145020, 35476, 158422, 2120,
    82317, 98408, 98894, 47141, 24799, 193316, 146341, 191014, 99869, 48609, 135499, 143083,
    75346, 75589, 108533]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [19397, 17170, 223, 38747, 5519, 135028, 71979, 5668, 13838, 130760, 84986, 150185, 14389,
    101424, 164748, 33524, 34641, 34747, 145020, 35476, 21676, 51978, 66025, 80536, 46751, 150143,
    7545, 62072, 91250, 102040, 92393, 78306, 153887, 2053, 158422, 2120, 82317, 87697, 8159,
    98894, 22189, 191014, 179998, 194110, 149501, 192788, 193154]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [46010, 17178, 76474, 38834, 104637, 349, 135028, 76462, 29843, 50358, 30826, 6237, 158033,
    19910, 55467, 1031, 91250, 124221, 131159, 40614, 63823, 33524, 68701, 62940, 14389, 87230,
    61786, 131201, 22509, 125842, 144750, 56525, 98408, 47141, 63835, 193316, 42624, 205560,
    36973, 139541, 80070, 179846, 75346, 117446, 108533, 139173]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [19397, 38747, 38834, 29843, 71979, 33779, 14389, 130760, 30826, 19910, 148742, 34641, 55467,
    1031, 46751, 91250, 177281, 131159, 47806, 145020, 35476, 2749, 21676, 158091, 1152, 33524,
    31076, 68701, 34747, 80536, 7545, 62072, 82317, 169069, 162293, 22189, 193316, 78039, 205572,
    48609, 190856, 83972, 75346, 92115, 149501, 192788, 117446, 84175, 108533, 139179]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [60423, 5519, 13557, 19397, 22423, 49183, 134197, 52465, 118843, 60435, 130517, 134178, 223,
    52483, 46064, 13617, 55731, 38747, 55770, 61113, 71919, 32518, 17236, 59551, 13838, 13716,
    55694, 62852, 46167, 103306, 71979, 79169, 46509, 14389, 416, 166352, 111224, 17269, 6161,
    171668, 25835, 34715, 150054, 1130, 155032, 87182, 13893, 46245, 61323, 136007, 63007, 91213,
    101424, 95225, 6044, 150083, 38993, 127767, 50530, 6331, 54091, 73854, 25901, 29868, 819,
    34641, 34747, 62926, 101363, 101408, 150143, 26048, 101455, 63316, 143635, 14640, 7330, 32056,
    167719, 148742, 110784, 143819, 73614, 169006, 168954, 34353, 49652, 875, 39096, 34521,
    164687, 103750, 6996, 155338, 14987, 92486, 18075, 202055, 7573, 86569, 34868, 78306, 145020,
    67451, 56296, 35476, 9225, 126053, 21676, 51231, 126083, 183838, 95350, 56525, 61807, 155836,
    92991, 66561, 8183, 183786, 174097, 61590, 20468, 27341, 34637, 18861, 46490, 72100, 29933,
    46311, 61149, 140064, 92509, 114022, 174793, 115281, 63008, 70939, 63251, 96257, 111674,
    29957, 102040, 155576, 141751, 56427, 26557, 54862, 163050, 76982, 78293, 86166, 166392,
    15625, 7776, 122165, 36081, 2053, 163138, 57400, 124754, 131462, 109111, 24504, 82297, 82317,
    173594, 169069, 17893, 73464, 30340, 26868, 164800, 20895, 141943, 41500, 153344, 77477,
    205543, 22189, 187464, 186170, 153391, 190952, 205599, 116255, 191014, 138059, 146427, 43064,
    61648, 83043, 145504, 205610, 192232, 163724, 205619, 91963, 78039, 4513, 83462, 205640,
    83603, 179998, 169856, 48609, 190856, 16493, 117235, 122495, 89255, 191202, 165030, 92115,
    148859, 191047, 201103, 205650, 28956, 149501, 141561, 192788, 152377, 148276, 160781, 78782,
    67179, 103156, 186438, 13417]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [158141, 161522, 134847, 17308, 92132, 18813, 94617, 71887, 5699, 134241, 61064, 63092, 408,
    101339, 68658, 33524, 5668, 150185, 5924, 102451, 46387, 130760, 5917, 62986, 14507, 46751,
    193250, 150298, 129549, 7853, 197950, 73519, 47100, 51978, 17534, 76859, 34562, 76874, 66025,
    47174, 80536, 39161, 25943, 81245, 6810, 40043, 126931, 80257, 153887, 193267, 23948, 24027,
    148728, 162143, 51446, 87697, 64243, 8159, 98894, 73903, 80375, 32990, 54510, 129664, 191148,
    195517, 160112, 21257, 100045, 89475, 178088]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [33652, 136481, 183770, 158141, 81760, 110457, 25525, 13796, 49465, 55711, 38834, 76543, 67597,
    5668, 71931, 130760, 61064, 68658, 102451, 62986, 167825, 61392, 24027, 51978, 98528, 80375,
    87160, 76859, 5917, 34775, 165356, 129549, 24547, 80257, 72791, 23948, 171971, 64243, 8159,
    98894, 153246, 181907, 201410, 186016, 160112, 21257, 173683, 117257]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [136481, 17080, 21534, 183770, 158141, 161522, 134241, 29843, 92132, 408, 38834, 184676, 188765,
    101339, 76523, 76543, 25594, 105167, 49422, 97345, 46387, 61064, 25943, 162595, 129549, 47806,
    24027, 73519, 130760, 92325, 47174, 19910, 56540, 126931, 168496, 91250, 165152, 24547, 80257,
    153865, 27069, 197950, 51497, 195517, 205572, 100045, 30547, 184256, 140922, 77823]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [33652, 136481, 183770, 81760, 110457, 25525, 29843, 76523, 55711, 38834, 76543, 67597, 61064,
    68658, 127219, 39233, 25943, 101339, 97345, 187367, 25594, 66997, 62986, 97669, 188765, 6810,
    153246, 80375, 76859, 34562, 14250, 5917, 56540, 1419, 91250, 24547, 96900, 102198, 64243,
    51497, 32990, 181907, 201410, 156156, 186016, 160112, 187208, 117257, 118630, 165872]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [60423, 21534, 161522, 13602, 13557, 110171, 24173, 50358, 71887, 92132, 29843, 71890, 52504,
    150028, 5766, 55731, 38834, 153582, 101339, 31320, 55694, 13692, 71998, 134241, 62852, 184676,
    14103, 98, 33779, 54542, 23749, 46387, 65917, 49422, 30778, 101407, 141189, 6161, 32812,
    62940, 115495, 90752, 333, 72316, 52909, 51077, 19910, 1031, 55883, 6237, 158033, 61333,
    97477, 171064, 33891, 18861, 34754, 79169, 26048, 166421, 14640, 13907, 25594, 68701, 164687,
    38936, 47174, 18909, 171044, 73108, 7330, 126961, 177281, 81210, 73519, 8768, 162293, 92325,
    49652, 17383, 1152, 34323, 38883, 34521, 55467, 67676, 22044, 39161, 103750, 150195, 87230,
    1405, 91250, 14668, 129549, 124221, 34868, 40614, 47806, 7401, 145836, 51325, 26664, 51660,
    148665, 24019, 136183, 197950, 41976, 2901, 174907, 63823, 47141, 73614, 176085, 158091,
    21007, 22027, 14483, 25891, 34529, 47681, 29933, 46311, 38993, 14271, 14987, 56540, 87310,
    105813, 115590, 47242, 61786, 170727, 131201, 54733, 150440, 56427, 27002, 165152, 80257,
    59916, 54862, 131159, 149009, 148676, 76962, 98089, 148377, 153865, 7074, 148001, 122902,
    27069, 179371, 7853, 63073, 99014, 72687, 9225, 119889, 52673, 73758, 134451, 126083, 183838,
    24504, 64104, 95568, 197151, 64134, 73464, 27239, 56525, 41500, 155066, 66561, 77144, 36576,
    81533, 104744, 23113, 181647, 77490, 186170, 60532, 55098, 138059, 204583, 204841, 145504,
    205674, 22541, 195517, 85302, 52693, 36973, 4444, 93858, 83462, 172510, 132871, 91980, 104934,
    60290, 80915, 80070, 130061, 44086, 185420, 100045, 100134, 30547, 107623, 75346, 117235,
    182474, 165030, 147146, 133418, 81056, 44736, 192788, 24942, 117446, 197713, 84175, 16651,
    148282, 125204, 177104, 75786, 117701, 118663, 141481, 103156, 13156, 108533, 85505, 139179]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [17080, 17178, 49213, 76462, 17435, 111234, 85627, 144164, 52465, 46010, 49236, 49183, 5704,
    17308, 49470, 158141, 114681, 62760, 408, 22423, 22109, 111224, 50440, 134847, 71919, 101303,
    101363, 76441, 13716, 25555, 95225, 79030, 136007, 104637, 90651, 203364, 155717, 137411,
    130517, 34353, 53097, 46490, 66025, 155032, 76753, 127775, 92486, 114022, 22509, 87090, 95523,
    150346, 8591, 125421, 157513, 17893, 92248, 2913, 205543, 26978, 73623, 159124, 182028,
    201462, 136884, 52161, 99777, 28743, 89186]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [17080, 19397, 49183, 52465, 103306, 38747, 46064, 60435, 408, 22423, 158141, 13716, 130517,
    416, 34715, 13895, 46509, 50440, 71919, 76543, 63092, 101303, 14389, 101408, 149284, 95225,
    46490, 155032, 136007, 39507, 101455, 125842, 2749, 69062, 155749, 34353, 150083, 39096,
    127767, 25827, 54091, 92509, 114022, 174793, 62072, 95523, 163050, 166392, 145020, 126053,
    21676, 148742, 169069, 17893, 104004, 51497, 205543, 61590, 168954, 8960, 61648, 182028,
    78039, 48609, 28743, 190856, 85753, 78782, 153000]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [17080, 17178, 49213, 61770, 76462, 136954, 17435, 17190, 111234, 52465, 103306, 5704, 17308,
    62760, 114681, 46010, 85627, 49470, 23805, 49236, 134847, 144164, 13776, 61062, 97636, 25452,
    76441, 95225, 104637, 90651, 17933, 6749, 79030, 34348, 66025, 76753, 174793, 22509, 92417,
    168918, 40515, 163050, 50578, 72434, 153885, 150340, 8591, 157513, 47519, 92240, 137411,
    205543, 73623, 201462, 174531, 136884, 179743, 104356, 12867]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [49213, 17190, 61770, 136954, 17435, 111234, 49236, 49470, 5704, 38747, 103306, 13776, 144164,
    134847, 22423, 23805, 81767, 85627, 33886, 62760, 187367, 50440, 61062, 34715, 71919, 149284,
    13895, 81810, 150083, 79030, 127878, 188765, 25827, 54095, 87238, 174764, 203364, 2749,
    155749, 17933, 25452, 150190, 5815, 53097, 76753, 14389, 174793, 168918, 24547, 125840, 40515,
    166392, 72481, 145872, 153885, 150340, 180250, 26686, 8591, 169069, 92240, 73063, 205543,
    104038, 85210, 77516, 8960, 57887, 174531, 52161, 28743, 190856, 85753]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [60423, 21534, 161522, 5519, 19397, 61770, 22423, 49183, 183770, 19531, 60435, 71887, 134178,
    110457, 38747, 103306, 23749, 92212, 71919, 29843, 38834, 76523, 97345, 25452, 101339, 61062,
    184676, 105167, 185974, 46509, 21618, 188765, 14389, 141189, 34715, 72316, 90752, 25827,
    87253, 150299, 76543, 150083, 25594, 38993, 87182, 15541, 13895, 49652, 23931, 35029, 50930,
    63007, 158033, 39507, 25901, 34641, 34754, 47174, 149284, 174764, 14640, 67451, 104004,
    114262, 92991, 73614, 1152, 1079, 14250, 97669, 50957, 56540, 174793, 1419, 35066, 91250,
    126961, 40513, 34868, 26211, 47806, 86166, 15625, 167719, 63307, 51660, 27069, 148665, 126053,
    85138, 2749, 21676, 134451, 163138, 126083, 96381, 95350, 101871, 165455, 155897, 56525,
    41500, 19036, 51497, 153391, 8960, 14493, 25208, 47681, 46311, 22044, 79127, 72196, 92509,
    115281, 1405, 97696, 24547, 59906, 124221, 46876, 148676, 46918, 98091, 153865, 166392,
    148015, 180250, 179371, 9225, 122165, 73758, 57400, 124754, 71758, 186663, 176143, 197950,
    82313, 121265, 169069, 26868, 164800, 141930, 73473, 155635, 80358, 155060, 63739, 77477,
    22189, 168954, 54510, 69739, 205599, 184486, 116414, 106524, 10259, 110957, 186016, 85302,
    156369, 91963, 99746, 83477, 11133, 86095, 169856, 100045, 48609, 194703, 28743, 190856,
    30547, 89255, 191202, 100286, 182474, 37893, 133418, 184256, 192788, 148282, 75709, 140920,
    75774, 118630, 78680, 94603, 84348, 121509, 89739, 164497, 65603, 78782, 153000, 139179]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [13557, 24173, 134197, 52465, 46064, 61115, 52504, 92132, 33962, 130517, 71890, 134241, 46167,
    13838, 62852, 14271, 55694, 33779, 17236, 55731, 155032, 79169, 416, 49422, 19910, 63316,
    7330, 71979, 136007, 18909, 6161, 110299, 103750, 26048, 143635, 129549, 183838, 875, 18861,
    17383, 39096, 164687, 46490, 62926, 127767, 171064, 54091, 101455, 14987, 63251, 96257,
    126941, 145020, 7853, 36081, 24504, 17893, 73464, 141943, 8769, 98816, 205543, 162293, 20468,
    190952, 138059, 146427, 61648, 83043, 182028, 195517, 4513, 117235, 122495, 165030, 117446,
    195396, 152377, 103156, 85509]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [136481, 13557, 81760, 52465, 17294, 33962, 46064, 61113, 130517, 62897, 127219, 39233, 111224,
    223, 13838, 62852, 134197, 150054, 60665, 33779, 59551, 17236, 76504, 55731, 46167, 1130, 416,
    6161, 49718, 54095, 63316, 143635, 7330, 76948, 102198, 2852, 153246, 55694, 92325, 62040,
    164687, 46490, 62926, 62986, 52909, 127767, 150143, 97531, 101455, 14987, 149514, 61392,
    63251, 96257, 87366, 145020, 104682, 36081, 109111, 148072, 141943, 8769, 8185, 205543, 20468,
    181907, 190952, 43064, 195517, 132816, 4513, 180585, 180595, 117235, 122495, 117257, 201103,
    28956, 152377, 160781, 85509]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [13557, 13602, 24173, 33886, 52504, 33962, 62760, 71890, 25476, 49470, 13776, 134241, 50358,
    5704, 55731, 62852, 14271, 85627, 55694, 60665, 101407, 76504, 18861, 62897, 6237, 49422,
    103750, 81210, 33779, 5774, 6161, 101303, 171064, 26048, 54095, 87238, 61392, 129549, 125840,
    7330, 155052, 26883, 13906, 33254, 164687, 149514, 87310, 149529, 61786, 203364, 27002, 32023,
    149009, 50578, 72481, 153885, 109056, 63073, 99014, 72687, 8591, 24504, 64134, 73464, 86817,
    8768, 41980, 98885, 36576, 2901, 162293, 9461, 195517, 186080, 28524, 165030, 139702, 28956,
    96525, 117446, 195396, 103156, 85505]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [17110, 13602, 24173, 81760, 81623, 52465, 33962, 17294, 25476, 17269, 38806, 71890, 127219,
    39233, 60665, 85627, 5774, 49365, 33779, 13838, 33254, 18016, 178413, 71979, 17236, 875,
    62897, 155032, 130851, 143635, 81210, 13776, 55882, 101407, 50442, 54095, 87238, 101455,
    153246, 9461, 13906, 76504, 62040, 46728, 46490, 29933, 62986, 49718, 149514, 61392, 203364,
    87366, 20012, 72481, 153885, 15654, 102198, 109056, 70889, 95330, 86817, 141943, 41980, 98916,
    8185, 32990, 169428, 195513, 132816, 122495, 139702, 28956, 195396, 152377, 104425, 103157,
    13100]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [13525, 33652, 13577, 65, 92212, 110457, 118843, 81760, 17418, 17269, 223, 183770, 31261,
    134178, 25542, 61113, 130769, 31568, 13893, 52483, 111224, 17294, 31318, 187367, 134197,
    17434, 71931, 61002, 50888, 168, 71979, 103306, 70713, 140034, 25715, 127219, 39233, 166491,
    39407, 166352, 144955, 144188, 127920, 14334, 25735, 108885, 168985, 17491, 187389, 154620,
    114794, 101455, 147813, 87212, 34316, 25891, 875, 153215, 97669, 35029, 79123, 77879, 119479,
    183058, 72260, 101382, 49652, 76776, 97630, 62040, 14436, 131034, 55805, 1222, 34747, 67597,
    50930, 155032, 148445, 87182, 53246, 101424, 186107, 25594, 134789, 72100, 62986, 150210,
    49718, 61893, 34521, 46311, 63007, 91591, 6996, 92360, 54517, 96557, 1130, 19808, 14277,
    25208, 46490, 59672, 149007, 6044, 29933, 91605, 91681, 97696, 154316, 140269, 14640, 102040,
    40174, 80778, 181701, 15654, 70889, 122165, 131774, 41255, 163138, 102433, 97813, 153246,
    103873, 1335, 18075, 54634, 145002, 191950, 114067, 141751, 111748, 1742, 129567, 154339,
    90139, 163050, 79312, 92820, 7713, 163070, 76948, 40622, 150492, 35783, 150520, 153885,
    167719, 26652, 98121, 17669, 35226, 122737, 66143, 27069, 102198, 144470, 168533, 125324,
    15232, 82167, 7952, 63910, 82078, 115771, 63554, 19140, 53410, 186663, 2800, 49896, 49912,
    97797, 50615, 47594, 174056, 114264, 90715, 140835, 8185, 183786, 118216, 110784, 120155,
    174097, 22198, 80375, 32256, 23125, 9463, 60591, 40433, 54136, 111674, 82130, 203499, 32848,
    26557, 86569, 24547, 34854, 135282, 77224, 54876, 96900, 102134, 86001, 35175, 131261, 52649,
    32941, 98702, 66154, 15718, 85909, 135137, 137463, 165656, 63383, 137602, 155522, 157512,
    93078, 119934, 124754, 131462, 26520, 41500, 171211, 124273, 32221, 69390, 134533, 141767,
    60532, 32990, 24070, 20092, 149514, 31994, 115281, 175440, 1419, 56601, 98550, 141740, 42103,
    94752, 31868, 101800, 32948, 153940, 49585, 144861, 162979, 41717, 8007, 105969, 53522, 80358,
    102417, 105963, 2935, 189598, 150957, 48140, 198040, 69480, 149654, 42341, 96441, 180325,
    164926, 131966, 126241, 181907, 192442, 64669, 163306, 159906, 175714, 69829, 127027, 69846,
    205687, 134569, 146482, 70071, 205698, 115262, 205715, 116446, 64920, 205739, 180439, 106549,
    169428, 175023, 106575, 93474, 99672, 3824, 16190, 21171, 192568, 142359, 116520, 186016,
    184019, 184032, 184063, 184066, 188322, 153439, 156245, 132595, 180502, 36762, 62247, 138302,
    205747, 144768, 172434, 88669, 33049, 116884, 185210, 91963, 88698, 28391, 205768, 190973,
    125673, 11215, 205780, 205794, 205819, 117116, 174349, 133019, 184131, 74651, 58278, 74672,
    16456, 169856, 205830, 62722, 184144, 48609, 205317, 205848, 205858, 172722, 92031, 190856,
    31398, 5017, 11944, 205885, 100211, 58696, 37818, 121941, 135499, 77694, 122495, 184195,
    178263, 147266, 182502, 23247, 173754, 173769, 205903, 149355, 205905, 85420, 107877, 100531,
    205931, 205105, 94520, 173137, 205946, 117566, 16734, 184282, 141003, 170978, 144311, 138914,
    77718, 29214, 84348, 205965, 184298, 164300, 195456, 135547, 127870, 156956, 196279, 113410,
    205979, 133789, 65169, 205995, 164422, 206010, 206026, 203291, 193986, 157098, 79887, 194160,
    89739, 76149, 152722, 190470, 13100, 202728, 100939, 176018, 206040, 149261, 105124, 103229,
    181581, 206049, 206075, 101049, 184371, 121708, 101082, 84892, 118001, 203451, 202817, 168332,
    101118, 192092, 175433, 23904]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -1, -2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [5519, 60423, 136481, 52465, 49183, 22423, 17361, 19397, 25459, 38747, 13617, 22570, 50903,
    5691, 13796, 130517, 68658, 60435, 50306, 29764, 13838, 33806, 13929, 55694, 71919, 33392,
    59551, 25525, 55711, 126834, 29779, 19632, 148345, 121729, 39252, 171668, 150012, 17249,
    61077, 416, 19691, 150083, 61323, 55979, 67772, 110342, 5668, 31508, 150054, 19631, 186148,
    96718, 147865, 34715, 18861, 24344, 66997, 34227, 6810, 150143, 155338, 61590, 46540, 76859,
    29868, 34641, 60486, 1210, 127767, 167825, 18951, 33419, 76676, 105429, 26278, 131152, 72596,
    67451, 171971, 36174, 47108, 64243, 92991, 85255, 90691, 54652, 59845, 47152, 30099, 77176,
    34775, 6640, 6331, 97531, 61392, 63251, 96257, 143635, 34844, 95523, 46894, 1827, 86166,
    30913, 191288, 82398, 35476, 9225, 19124, 87582, 150787, 57400, 109111, 60767, 139410, 150640,
    73854, 87737, 98425, 51497, 205543, 187464, 73614, 77157, 95225, 46720, 13968, 134288, 33599,
    19584, 59643, 150100, 94743, 114022, 7545, 1405, 56353, 202055, 173543, 56196, 53428, 54862,
    191876, 86549, 46876, 26211, 128391, 78306, 145020, 51617, 40268, 15129, 34969, 98207, 56323,
    54880, 90087, 35281, 47401, 148045, 61470, 135871, 141237, 146049, 147957, 164853, 2033,
    36081, 2053, 122947, 21676, 30254, 51231, 8019, 35580, 61807, 102344, 18285, 155836, 150889,
    57207, 121419, 188168, 169150, 193451, 48106, 191343, 42360, 9753, 145485, 187493, 184746,
    184921, 201410, 177506, 205599, 27763, 122332, 191998, 156156, 110957, 10416, 163550, 151475,
    128923, 206093, 21257, 89255, 122498, 117257, 84148, 28996, 75515, 58875, 143163, 95187,
    37987, 192249, 38186, 154853, 202635, 65125, 66860, 52382, 84648, 12918, 164566, 108500,
    153532, 124155]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 13557, 226, 33664, 50340, 121229, 62852, 46064, 130760, 46167, 38834, 76543, 61200, 46245,
    84963, 55731, 141148, 49465, 55083, 30802, 26048, 34868, 67283, 91700, 56943, 146034, 921,
    819, 164687, 66025, 150438, 129549, 7330, 7409, 23948, 26469, 115659, 143819, 24799, 87766,
    27351, 206098, 190952, 5035, 117235, 205412, 45393, 103156]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [33664, 61770, 33927, 78264, 19408, 94617, 18813, 81623, 59595, 55717, 141148, 150037, 39708,
    33779, 55731, 39104, 46245, 34413, 95472, 55083, 141058, 49465, 30802, 66025, 150070, 130818,
    39330, 191967, 56617, 23948, 143734, 146034, 77463, 191981, 19951, 819, 14250, 5917, 23931,
    38962, 39036, 175519, 136445, 150313, 50530, 66167, 192178, 129549, 175750, 26363, 26469,
    82158, 71399, 92889, 67283, 49951, 56943, 136838, 20037, 143819, 24799, 51522, 27351, 106418,
    77644, 191604, 80136, 143376, 45393, 103156, 165872]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 13557, 226, 50340, 121229, 62852, 29843, 76523, 46167, 38834, 76543, 61200, 55731, 141148,
    175519, 22619, 501, 25452, 33779, 121247, 31335, 30802, 5889, 38993, 60665, 50530, 56943,
    87766, 34562, 819, 14250, 66025, 18080, 26315, 40513, 104682, 32067, 115659, 56525, 49951,
    143819, 190952, 116414, 100045, 5035, 117235, 205412, 160781, 45393, 89996]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [13557, 18716, 17110, 226, 33664, 61770, 55717, 76523, 19408, 39708, 76543, 60665, 90752, 33779,
    29843, 38834, 31335, 17591, 115478, 25452, 141058, 141148, 175519, 63247, 119598, 23948,
    67283, 77463, 49465, 13937, 23931, 171870, 1373, 2448, 40513, 26363, 104682, 120884, 153892,
    26469, 115659, 143734, 56525, 157569, 88014, 16082, 176167, 143380, 165872, 79072]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [5519, 17110, 18716, 61770, 136481, 22423, 49183, 33664, 19397, 49258, 13617, 31059, 78264,
    33927, 38747, 81623, 134748, 29766, 19408, 13838, 13796, 18813, 33779, 59551, 68658, 50306,
    141148, 33963, 13929, 25525, 34047, 31510, 130517, 150083, 150037, 115478, 76623, 39708,
    171668, 150012, 134233, 141058, 55717, 67772, 19632, 61077, 150070, 111430, 17626, 19691,
    55694, 46540, 34493, 19631, 140718, 76676, 95225, 54652, 97690, 96859, 23931, 38962, 71534,
    90521, 136445, 191967, 167825, 134268, 6331, 18951, 33419, 72596, 119598, 115637, 171971,
    19124, 59845, 18861, 13937, 930, 76859, 77176, 34775, 59643, 150143, 61392, 101681, 7545,
    191876, 40513, 95523, 46894, 149009, 72793, 23948, 143734, 9212, 2053, 35503, 164781, 87582,
    150787, 27227, 109109, 61807, 73521, 98816, 146017, 73854, 87737, 92991, 77463, 144222, 33392,
    134288, 34754, 91320, 33599, 97531, 94743, 14987, 114022, 56576, 143635, 98014, 1765, 2448,
    54862, 86545, 78306, 79346, 30913, 15129, 153892, 34971, 35268, 35281, 148035, 129598, 81334,
    35476, 8019, 136182, 71399, 67283, 47567, 87028, 90222, 57207, 121419, 102451, 90230, 85255,
    145485, 128003, 88014, 191998, 186247, 16082, 10418, 123589, 153456, 190241, 133261, 94386,
    124354, 130682, 84148, 192061, 192146, 167502, 202635, 143380, 84648, 198987, 165872, 136831,
    153034]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [52465, 17178, 50903, 60435, 60423, 17952, 29779, 46245, 71919, 49465, 159346, 34413, 186148,
    121729, 111624, 39104, 29868, 1210, 96257, 9225, 57400, 146034, 5917, 39036, 130818, 127767,
    63251, 66167, 98089, 166392, 104682, 40268, 7101, 95545, 47401, 36081, 8622, 150889, 20037,
    24799, 27351, 9753, 187493, 110719, 180042, 143163, 164566]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [17163, 52465, 17170, 5759, 5634, 60435, 29779, 153171, 141529, 17952, 110188, 46245, 49465,
    159346, 34413, 153769, 171870, 39104, 79030, 5946, 104682, 98715, 57400, 146034, 1280, 54073,
    39036, 130818, 79107, 121729, 63327, 154661, 96257, 98089, 137294, 121546, 95545, 47401, 9225,
    8622, 27249, 98894, 24799, 137244, 158227, 42650, 120227, 3857, 192129, 163961, 85364, 143163,
    153532, 108697]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [52465, 60435, 76543, 76523, 29779, 101339, 121729, 49465, 95650, 171870, 36174, 29868, 79030,
    5946, 130818, 144988, 63327, 63247, 96257, 104682, 9225, 57400, 161209, 24723, 14493, 39104,
    1280, 54073, 1210, 39036, 98089, 166392, 54880, 47401, 50497, 150889, 193451, 9753, 187493,
    191376, 184921, 42650, 203118, 206126, 180595, 192129, 163961, 38186, 153532, 79072]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [17163, 17170, 5634, 76543, 103712, 141529, 17952, 18790, 76523, 76430, 95650, 153769, 171870,
    15541, 79030, 5946, 63327, 54697, 60606, 104682, 49927, 39104, 17544, 54073, 79107, 121729,
    195451, 159445, 34924, 121546, 15270, 27249, 54995, 51497, 137244, 64651, 42650, 203118,
    180593, 192129, 163961, 180061, 170220, 123956, 65417, 157278]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [5519, 17110, 61770, 60423, 52465, 161522, 22423, 49183, 226, 153155, 38747, 81623, 22570,
    60435, 121229, 126834, 13745, 77904, 13838, 29843, 76523, 76543, 25452, 97345, 33779, 141150,
    17591, 90752, 148345, 55882, 6254, 60665, 121729, 85969, 150083, 50957, 184676, 19691, 39331,
    6724, 38834, 31335, 34715, 66997, 158033, 110342, 31510, 47152, 47174, 95272, 154538, 56123,
    96718, 15541, 46540, 29868, 23931, 26074, 31813, 140328, 143635, 72596, 57056, 92991, 73614,
    24814, 14493, 31791, 34562, 5889, 72316, 56540, 61392, 70939, 63247, 1405, 202055, 8995,
    26278, 40148, 2448, 126961, 53428, 40513, 162898, 104682, 32067, 51660, 53389, 77321, 82398,
    140775, 111822, 183475, 19124, 8019, 87582, 57400, 161209, 27227, 56525, 57207, 98916, 51497,
    188168, 105800, 1152, 14140, 47681, 33599, 22044, 18016, 49711, 92509, 54697, 67817, 59710,
    1373, 7545, 62074, 131298, 87366, 59906, 86549, 46876, 174804, 15625, 180250, 115659, 54880,
    47405, 162789, 72871, 143734, 150903, 141237, 146049, 35381, 81318, 35476, 2033, 122947,
    21676, 163014, 54950, 102344, 150889, 85255, 136838, 42030, 112114, 161587, 27520, 71099,
    157569, 187493, 184921, 88014, 132198, 205599, 27763, 52027, 174481, 16092, 206140, 184486,
    116414, 181267, 205240, 10418, 120336, 184512, 114386, 163550, 160164, 74275, 180585, 180595,
    184563, 89255, 205412, 152377, 206152, 107954, 75774, 118630, 181146, 65025, 59104, 202926,
    200437, 12918, 50790, 108500, 165872, 153532, 136831, 183239]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [13557, 136481, 50340, 19397, 17942, 13906, 13796, 29764, 13617, 49365, 22619, 501, 150012,
    50903, 71919, 25525, 17361, 61323, 188765, 55694, 101339, 13929, 86124, 68658, 55711, 55979,
    61077, 171668, 34231, 30798, 105397, 26315, 131152, 67451, 171971, 41680, 87766, 59551, 67916,
    13937, 30802, 60486, 34775, 59643, 90521, 127767, 103750, 18951, 150143, 96257, 91250, 95523,
    7691, 34868, 78306, 145020, 179371, 135871, 59993, 2053, 51231, 60765, 61807, 87737, 2901,
    169150, 42360, 190952, 201410, 177506, 156156, 110957, 153460, 5035, 117257, 192249, 60820,
    154853, 143376, 153000, 139179]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [136481, 29721, 17361, 19397, 13796, 29766, 31557, 19408, 13906, 13617, 17514, 55717, 55711,
    71919, 25525, 158695, 101339, 59551, 13929, 68658, 67772, 19632, 115478, 171668, 171870,
    131152, 171971, 29779, 19631, 61077, 101225, 167825, 80707, 97531, 67451, 23948, 150787,
    95225, 54652, 97690, 30099, 60486, 34775, 59643, 134268, 34227, 18951, 150143, 96257, 56617,
    95523, 26361, 78306, 145020, 35281, 135871, 147957, 2053, 35580, 50497, 61807, 87737, 2901,
    2913, 201410, 177506, 191998, 43165, 203118, 110957, 21257, 153460, 117257, 192061, 28996,
    75515, 95187, 37987, 154853, 143380]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [21534, 21962, 29721, 50340, 71887, 19397, 13906, 17942, 13776, 17249, 134222, 17514, 188765,
    22619, 501, 50803, 33262, 62897, 101339, 71919, 5774, 72196, 13993, 13929, 29779, 30099,
    49365, 67772, 158155, 42091, 67451, 25476, 129919, 21618, 113794, 34231, 130235, 18959, 63745,
    87766, 33962, 86124, 34629, 67916, 134288, 30802, 59643, 30798, 187400, 101564, 66169, 7668,
    26315, 57303, 109192, 7691, 34868, 136160, 179371, 72858, 135871, 63893, 60765, 49951, 15461,
    8960, 55118, 42360, 177506, 199245, 43161, 110957, 192728, 21256, 164208, 60820, 143380]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [136481, 21962, 29721, 13734, 31557, 46188, 17514, 13906, 13776, 130767, 25476, 55717, 76430,
    59596, 25525, 68658, 158695, 50803, 59551, 129919, 188765, 86124, 95225, 49365, 115478,
    153769, 97531, 42091, 101339, 33262, 61077, 167825, 134268, 34231, 130235, 72346, 155489,
    34868, 23948, 171971, 121540, 36411, 33962, 5774, 34775, 47194, 105813, 68794, 101564, 66169,
    126949, 143655, 51307, 7668, 7691, 62150, 72532, 195451, 136160, 105474, 153803, 63893,
    147957, 57122, 35580, 50497, 87028, 8769, 63745, 2900, 15461, 24788, 55118, 42360, 192297,
    191998, 43165, 203118, 21257, 153456, 206173, 143380, 206180]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [5519, 17110, 61770, 21962, 136481, 31059, 29721, 76430, 81623, 19408, 76523, 17514, 31557,
    17725, 33262, 68658, 76543, 46083, 33779, 134748, 59551, 33741, 33891, 55717, 25525, 34047,
    90752, 90, 101339, 111430, 13745, 141058, 115478, 22153, 25170, 129911, 85969, 61077, 70920,
    17544, 184676, 76623, 134233, 50957, 90525, 171870, 77889, 79030, 21619, 153769, 134268,
    15541, 197016, 78132, 71998, 95225, 26074, 19632, 167825, 6305, 72596, 33963, 31335, 101548,
    23931, 54073, 34775, 101225, 23977, 144988, 42091, 115637, 51660, 171971, 50497, 77463, 2900,
    97690, 14493, 47152, 13937, 930, 77176, 96859, 47681, 91320, 5946, 136445, 79107, 97535,
    19874, 61392, 54697, 63247, 60606, 101681, 135261, 7244, 40148, 1765, 126961, 15625, 104682,
    46985, 23948, 143734, 41887, 67291, 56499, 8769, 49927, 27249, 24723, 163095, 92991, 105768,
    15461, 46530, 6746, 1166, 134288, 66997, 33599, 153260, 22044, 158695, 63327, 114022, 105813,
    67817, 1373, 135245, 62072, 70842, 131308, 92426, 126949, 143655, 51307, 87366, 56617, 98014,
    2448, 40513, 95523, 62150, 149009, 195451, 79346, 131403, 159445, 18998, 105353, 72793,
    180248, 153892, 26469, 105474, 56323, 59788, 35268, 109086, 153803, 114863, 147957, 109285,
    81318, 35476, 79388, 87582, 150787, 27227, 35580, 87028, 92969, 25353, 15897, 103349, 14899,
    121419, 69367, 30392, 90226, 51497, 188168, 27522, 77157, 187479, 71099, 61606, 206196,
    187493, 206209, 9903, 88014, 42650, 201410, 191998, 52027, 43108, 206231, 128640, 168357,
    203118, 10418, 193667, 206126, 21215, 165544, 190824, 128953, 21257, 180595, 192129, 153456,
    84148, 173052, 187074, 95187, 12365, 78079, 38168, 202635, 133743, 108038, 130698, 202926,
    143380, 65417, 12849, 198987, 170489, 157278, 182859, 152871, 182874, 165872, 30680, 202263,
    199025]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [18716, 52465, 22423, 19397, 126834, 60435, 13796, 38747, 39708, 49183, 33664, 33392, 13617,
    171668, 150083, 31510, 148345, 113804, 13838, 38834, 150037, 31813, 72346, 121729, 76676,
    18861, 59643, 67772, 19631, 56123, 18951, 121546, 161209, 146017, 144222, 54652, 59845, 34715,
    34227, 150143, 19691, 94743, 14987, 7545, 96257, 53428, 54862, 46876, 98089, 54880, 35281,
    57056, 19124, 36174, 57400, 56525, 61807, 73854, 85255, 98916, 184921, 106509, 163542, 180585,
    192061, 28996, 38186, 153532, 136831]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [18716, 17170, 32681, 18790, 19507, 60698, 50803, 14053, 19397, 17163, 49632, 22423, 59596,
    78264, 130767, 33664, 23725, 46188, 39708, 49183, 154937, 150012, 113804, 33927, 13838, 72346,
    33419, 33392, 38797, 18747, 18861, 1031, 19631, 103712, 136160, 17827, 47567, 73521, 13617,
    59845, 34493, 5917, 59643, 5973, 67772, 150135, 14987, 95306, 143698, 54862, 46894, 34924,
    35281, 8476, 9212, 57122, 164781, 61807, 98816, 85242, 26943, 128003, 192061, 165991, 143200,
    167488, 184613, 202640, 136831]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32681, 31246, 161522, 22306, 19507, 60698, 49632, 130767, 59596, 60435, 126834, 25476, 14053,
    33927, 49183, 97289, 50351, 50803, 13734, 46188, 121247, 113804, 141150, 150083, 13838, 31813,
    31510, 61306, 34715, 1031, 60665, 72078, 140328, 34231, 130235, 19691, 136160, 161209, 146017,
    103868, 97345, 34406, 34454, 34493, 5973, 121729, 56542, 7545, 101564, 68724, 66169, 76815,
    143696, 59906, 53428, 115659, 121540, 30030, 54880, 8468, 57122, 61807, 134470, 30379, 127441,
    171131, 98916, 184921, 106509, 190359, 202770, 184613, 136831]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [18716, 17170, 32681, 161522, 18790, 22306, 19507, 31246, 60698, 19397, 126834, 59596, 78264,
    46188, 23725, 17163, 50803, 130767, 97289, 49632, 33927, 14053, 25476, 141150, 49273, 97345,
    38797, 18861, 103712, 17827, 103868, 22028, 1031, 196808, 5917, 5973, 94743, 56542, 39898,
    68794, 66169, 143696, 53428, 34924, 7077, 30030, 141982, 8468, 57126, 164781, 47566, 61807,
    26943, 109497, 142619, 165991, 202770, 167488, 201854]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [21534, 60423, 13602, 55394, 161522, 17249, 24173, 92212, 103306, 85627, 25452, 55694, 101339,
    50803, 33779, 17942, 38806, 13776, 62760, 134847, 86124, 29843, 61062, 187367, 17435, 110171,
    13906, 22568, 29779, 5774, 84963, 25542, 71954, 31568, 144095, 33254, 96840, 34556, 6018,
    14519, 131057, 39252, 49652, 148993, 184676, 25878, 22619, 51029, 127219, 25901, 23931, 79123,
    19691, 76706, 113822, 39501, 67916, 147813, 130550, 188866, 31691, 150071, 50957, 52905,
    183058, 85098, 130235, 110342, 150190, 55467, 6416, 141680, 139310, 158155, 158033, 34613,
    1079, 54803, 80191, 101407, 65925, 125393, 65937, 65917, 21640, 177211, 87238, 1031, 154532,
    34070, 95650, 23791, 1104, 59643, 72196, 18038, 14493, 1166, 14250, 17544, 6785, 35725, 77186,
    165211, 24348, 115281, 175440, 110627, 26535, 7022, 61975, 101506, 35066, 203364, 27002,
    56610, 127822, 79190, 109192, 164719, 164845, 153885, 61441, 46985, 105457, 150340, 29908,
    94724, 92509, 119724, 122805, 148358, 111925, 155489, 206242, 135245, 126941, 170727, 150440,
    76811, 76911, 59916, 42103, 40515, 81210, 97006, 163070, 50578, 35783, 76962, 155052, 72481,
    22475, 162898, 148001, 51660, 32941, 109056, 105474, 70889, 90099, 122263, 147922, 147945,
    164853, 129835, 77088, 31106, 8719, 197151, 97038, 85082, 27239, 22513, 87820, 64273, 60090,
    98885, 57217, 150673, 63745, 51248, 7158, 67817, 197124, 92808, 66009, 56601, 40614, 148377,
    7401, 145836, 78975, 26226, 136160, 34919, 31868, 122902, 179371, 26682, 148665, 26481, 54880,
    47405, 162789, 131666, 150547, 115864, 87447, 77332, 9071, 139337, 118172, 1874, 56808,
    143762, 36015, 62029, 153822, 175594, 164780, 63593, 8682, 2823, 127422, 64134, 77129, 163160,
    131521, 26883, 115919, 9352, 8768, 59830, 102404, 56943, 114262, 110510, 63739, 32550, 40901,
    140835, 181008, 30428, 139980, 27508, 149529, 1648, 102024, 82372, 206258, 36411, 57056,
    140775, 20684, 95739, 158381, 77381, 110816, 140409, 73312, 126022, 149552, 18180, 9225, 8591,
    51762, 64016, 41222, 26782, 166080, 64035, 20350, 148742, 32162, 92889, 53408, 30860, 99102,
    121265, 197930, 24693, 64104, 126160, 141201, 41980, 105563, 131577, 111871, 181723, 81533,
    134533, 55053, 73614, 87766, 77490, 86284, 30445, 158091, 181654, 54510, 49772, 47318, 72858,
    36393, 150903, 139390, 78434, 95321, 181728, 67992, 141884, 131719, 114008, 8558, 73758,
    105727, 153329, 159410, 47141, 8960, 123014, 93182, 146106, 111293, 131935, 106119, 42323,
    206273, 127997, 206209, 137682, 64398, 61828, 145143, 179400, 27558, 151032, 146197, 120170,
    206292, 3390, 181840, 181878, 57679, 93308, 186213, 168579, 52063, 69894, 126349, 116290,
    27853, 158109, 165981, 206308, 102650, 18408, 64789, 83014, 181996, 128338, 204583, 206322,
    206343, 182006, 206366, 106524, 183357, 48297, 106549, 169454, 28023, 184019, 182085, 181062,
    141629, 171320, 179599, 95027, 119332, 182124, 146633, 165717, 178730, 126512, 163612, 182133,
    176886, 151602, 206381, 182191, 175658, 36973, 185193, 186037, 96145, 28347, 88669, 191156,
    156369, 91961, 126584, 86289, 132800, 4444, 118335, 118349, 126660, 93930, 156438, 86335,
    43921, 123494, 148218, 205804, 206385, 188157, 21256, 4781, 83721, 185420, 100045, 179915,
    185465, 196072, 154824, 194703, 28743, 48639, 124874, 37241, 37259, 11605, 176629, 11648,
    44264, 94238, 182319, 75080, 149062, 164077, 110422, 182474, 138762, 28943, 156768, 107732,
    81056, 12105]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [165071, 192788, 24942, 100414, 44820, 25365, 78656, 123838, 147266, 195396, 165188, 206414,
    182502, 173754, 206421, 200219, 103045, 109935, 84175, 16650, 90749, 182549, 181132, 177049,
    125206, 107954, 75786, 182659, 75858, 75915, 29214, 80480, 181146, 180812, 167533, 144061,
    60342, 66772, 193906, 59104, 182767, 113497, 182789, 45280, 182812, 201357, 182826, 12731,
    45369, 124056, 129337, 164418, 206434, 133888, 129852, 118663, 206455, 23382, 152779, 206473,
    196698, 29512, 180908, 103157, 182848, 182874, 68451, 100939, 153516, 147733, 153532, 139179,
    16956, 121704, 168299]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 13521, 46045, 49213, 17190, 81767, 5704, 111234, 77904, 226, 134750, 5691, 136954, 153582,
    71890, 71998, 71887, 157465, 17341, 31508, 17361, 144164, 33886, 19506, 50340, 50903, 49470,
    50358, 52504, 31589, 150028, 29764, 23805, 25555, 54242, 6237, 76543, 95283, 148467, 52548,
    171064, 76504, 206493, 80679, 111222, 33765, 32812, 127878, 103653, 101315, 13692, 31320,
    30802, 90752, 85848, 90113, 501, 18959, 80691, 54095, 25594, 67762, 34251, 166421, 333, 38834,
    81810, 46530, 18861, 6749, 76753, 171044, 140259, 161820, 159617, 31335, 34454, 47696, 5889,
    79030, 34348, 26074, 47174, 49707, 158016, 120872, 92417, 73108, 49565, 20012, 177281, 34868,
    62157, 148676, 72434, 47806, 77226, 98089, 72547, 105983, 30240, 186727, 129966, 63823, 79586,
    23113, 73623, 86271, 21007, 77516, 101521, 34629, 55805, 34323, 97584, 34521, 68693, 47681,
    34754, 38936, 61200, 55979, 77881, 148447, 161835, 7204, 1405, 90651, 131201, 144443, 7594,
    14640, 14668, 147873, 153784, 167937, 165152, 26315, 135282, 54862, 7691, 20173, 97747, 55557,
    56664, 174804, 145872, 76727, 105645, 191751, 181701, 178479, 191288, 70806, 2041, 8602,
    134451, 64053, 148735, 197950, 9287, 17912, 23088, 92240, 73464, 80829, 22890, 105946, 56525,
    60765, 41500, 47108, 102388, 77477, 64320, 73063, 20424, 137411, 162293, 176085, 98517,
    168341, 85210, 206499, 126459, 64960, 116737, 183584, 52127, 99750, 109660, 118473, 133075,
    112949, 30547, 58683, 165076, 205377, 197713, 188689, 147363, 148282, 75709, 75733, 5419,
    183676, 195026, 111178]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [52465, 61770, 92132, 17080, 76441, 76462, 50870, 49236, 114681, 62852, 34406, 14103, 30778,
    49422, 143634, 98, 33891, 13706, 134241, 19808, 164687, 5845, 136007, 41374, 17933, 140,
    46387, 68779, 97636, 38883, 34529, 134288, 29933, 95272, 18005, 140703, 96718, 90896, 26048,
    87310, 137161, 22509, 54733, 92151, 34903, 52673, 24504, 49616, 151298, 201462, 52693, 185210,
    179720, 179743, 179982, 75346, 175215, 16736, 12867, 70515]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [61770, 23749, 38747, 38770, 62852, 114683, 49236, 134241, 46509, 15541, 149159, 188765, 30778,
    34406, 14103, 78868, 46387, 72316, 122792, 49422, 149284, 13706, 29933, 140703, 94718, 174764,
    24788, 155755, 140, 25476, 97345, 153721, 5815, 34529, 46311, 95272, 96718, 101487, 26048,
    87310, 174793, 54733, 26211, 196647, 54876, 166392, 180250, 122947, 2749, 24504, 41374, 24070,
    185210, 74275, 44086, 190856, 81044, 175215, 147146, 29081, 84223, 206152, 12867, 197971,
    133956]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [92132, 46011, 136423, 62852, 114681, 49236, 76462, 149159, 25244, 46387, 185969, 46509, 14103,
    53016, 78868, 96929, 19624, 188765, 49422, 25476, 5845, 39035, 136007, 94718, 19082, 24788,
    17933, 135020, 141653, 97636, 34529, 29933, 18005, 6564, 90896, 26048, 111248, 87310, 137161,
    22509, 135789, 34903, 180250, 52673, 17887, 155865, 8226, 43230, 4234, 198930, 4466, 163807,
    172633, 80611, 179720, 44086, 179982, 11919, 81044, 75346, 147146, 148297, 124920, 12810,
    12867, 197971, 100904, 70515]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [31247, 61770, 23749, 46011, 38747, 71979, 114683, 185969, 110457, 76462, 49236, 46509, 34406,
    25244, 188765, 92360, 49683, 122792, 96929, 5845, 72308, 77254, 25476, 97345, 135020, 97636,
    25208, 134288, 39035, 174764, 174793, 137161, 122863, 71724, 40093, 135789, 176668, 54876,
    24788, 9461, 43230, 198930, 179982, 190856, 81044, 175215, 147146, 84223, 197971]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21962, 54031, 61770, 97345, 25420, 71887, 77904, 136954, 49289, 126834, 38747, 60435, 17341,
    31320, 153582, 19506, 134748, 121229, 50358, 155349, 25476, 76523, 70713, 150028, 17275,
    110457, 5691, 59564, 76504, 33886, 60665, 153756, 148345, 76543, 31335, 46509, 34754, 26074,
    39233, 24263, 5889, 188765, 90752, 52548, 33962, 121247, 397, 178413, 72360, 226, 5815, 30802,
    501, 34277, 25594, 46540, 980, 25208, 47681, 94654, 137047, 15541, 65971, 54095, 38834, 80691,
    26043, 174764, 34454, 46490, 47696, 62897, 47174, 49365, 72316, 127920, 50977, 34406, 992,
    31791, 34641, 53246, 158016, 25827, 18959, 130851, 131047, 92481, 40019, 97698, 66169, 26315,
    24551, 125960, 19739, 134791, 121729, 61392, 105832, 7204, 1405, 101564, 122863, 71724, 92669,
    140259, 14668, 165152, 135282, 20012, 46876, 47806, 174804, 77243, 181701, 27069, 114750,
    105384, 69190, 92721, 101871, 153246, 92991, 34629, 22044, 49711, 14389, 15009, 180230, 63291,
    147873, 49565, 125840, 53428, 34868, 1820, 17806, 26211, 98091, 55553, 26652, 62438, 32903,
    20623, 180250, 191288, 67047, 47011, 98207, 166680, 77964, 183125, 63893, 109029, 7952,
    120055, 15765, 111822, 91734, 181360, 8481, 27437, 24633, 41181, 66414, 30225, 30303, 82313,
    86769, 169069, 179547, 3178, 165455, 22890, 56525, 41500, 118207, 102388, 19036, 51497, 22198,
    24788, 86271, 90828, 14140, 87212, 56540, 174793, 26139, 82140, 7594, 91250, 176735, 34814,
    126961, 162493, 54862, 86549, 7691, 20173, 32023, 148676, 77224, 14726, 196647, 40204, 102156,
    80787, 105645, 85909, 59946, 168533, 141847, 150731, 78196, 81303, 87547, 202932, 47869,
    70988, 112025, 32137, 67277, 57096, 174867, 27459, 140104, 24650, 141249, 36079, 61961,
    162609, 8602, 105983, 119934, 206520, 164888, 95330, 42200, 85679, 2222, 60765, 166148, 30377,
    85255, 90715, 79586, 168341, 105800, 27520, 24070, 9461, 197067, 93202, 177339, 177358, 42360,
    187493, 97073, 64402, 146190, 127241, 48165, 184905, 159756, 186570, 174943, 206532, 191445,
    42705, 197857, 192467, 138012, 181680, 171749, 132356, 134579, 116414, 199245, 10259, 181267,
    43230, 3895, 91929, 163701, 99746, 136713, 172510, 206557, 48609, 115085, 96175, 181520,
    11505, 197897, 114480, 158663, 109752, 109799, 118559, 165076, 171397, 188689, 94470, 167465,
    139744, 84223, 75709, 206152, 177104, 180762, 188804, 94603, 60820, 206569, 197607, 113477,
    65234, 178042, 178061, 70334, 164450, 12813, 195026, 111178, 133956, 100973, 206576, 147748,
    108608]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [16, 13521, 46045, 49213, 5519, 22423, 17361, 111222, 150012, 52504, 50340, 49470, 71998, 19531,
    31508, 71890, 23805, 114683, 6237, 5704, 50903, 111234, 29764, 32812, 148467, 144164, 30099,
    140703, 171064, 23749, 25555, 81810, 34251, 1419, 140, 18861, 61200, 14271, 85848, 90113,
    159617, 155755, 13895, 13706, 34323, 134288, 79030, 46311, 19598, 67762, 95272, 76753, 33432,
    101487, 87310, 14640, 177281, 1827, 26386, 166392, 15625, 15129, 150801, 186663, 176143,
    197950, 23088, 73464, 41374, 105946, 47108, 73063, 174907, 162293, 23113, 98517, 2299, 99638,
    64960, 116737, 195517, 185210, 74275, 205313, 205377, 78242, 205431, 206606]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 13525, 46045, 5519, 49183, 22423, 17110, 50340, 81623, 150012, 29764, 71890, 134188, 23805,
    17294, 31510, 114683, 71919, 30099, 183770, 71979, 49683, 23749, 46311, 18016, 50442, 1419,
    29721, 13895, 141150, 6044, 1174, 50928, 34251, 90127, 101447, 15625, 7424, 67451, 159617,
    32975, 69367, 15461, 62040, 46728, 34323, 92360, 96929, 134288, 62986, 97669, 35029, 67762,
    77879, 95272, 14506, 33569, 85775, 33432, 42091, 114695, 14592, 14640, 154339, 26386, 166392,
    62014, 19088, 105320, 77254, 72596, 15129, 102198, 66154, 183475, 85138, 176143, 69246, 42189,
    41374, 49896, 80375, 168954, 99638, 10232, 138102, 205240, 193304, 171764, 182076, 195513,
    132816, 52208, 11464, 129764, 133363, 205377, 155239]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 13521, 46045, 49213, 31247, 17361, 103666, 46011, 50340, 71890, 31510, 23805, 114683,
    52504, 33765, 111222, 6237, 13692, 5704, 111234, 71979, 29764, 80172, 134188, 148467, 62552,
    54242, 23749, 144164, 25555, 134269, 34251, 80679, 32812, 30098, 18016, 122792, 23627, 85848,
    6749, 1174, 68693, 5845, 79030, 49683, 183414, 85775, 90127, 39228, 91534, 41247, 159617,
    63694, 176085, 2299, 135020, 55781, 141150, 81810, 34323, 92360, 61200, 67762, 171921, 53016,
    161835, 14592, 178441, 67746, 135789, 130156, 77254, 178479, 70806, 40311, 197950, 92240,
    73503, 101938, 73063, 22068, 168955, 57880, 185210, 198930, 11401, 11464, 205317, 205377]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [13521, 49213, 31247, 46011, 22423, 5519, 23805, 17110, 150014, 103666, 33771, 76430, 114683,
    17294, 61002, 111222, 30098, 97669, 22323, 29721, 148467, 33927, 134188, 80172, 417, 23715,
    71979, 80687, 49683, 54250, 134222, 55781, 25555, 39052, 1174, 46448, 137021, 18016, 51070,
    101487, 14592, 1486, 22306, 6044, 47152, 81191, 59672, 79030, 50928, 23627, 85775, 114695,
    177239, 97780, 145872, 77254, 114154, 150535, 155522, 131544, 176085, 141150, 62040, 68779,
    92360, 96929, 6472, 183414, 53016, 33432, 149273, 19797, 39228, 31994, 101681, 62074, 202055,
    7245, 135789, 130156, 56449, 86166, 27008, 76727, 36363, 148019, 112190, 27215, 163138,
    186663, 47494, 42189, 172005, 15361, 79507, 168954, 82641, 126241, 138102, 30541, 106652,
    132816, 198930, 11464, 205317, 156596, 206609, 134976, 133363, 206625, 12438, 183100, 180832,
    65421]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13521, 134828, 17080, 49213, 17190, 46011, 5704, 136954, 55714, 76462, 114683, 144164, 50358,
    157463, 13692, 52504, 33765, 71979, 111222, 19506, 76504, 135020, 55781, 31589, 150028, 39296,
    25555, 187389, 980, 6237, 80679, 25208, 17591, 46509, 24263, 92069, 149159, 81918, 24236,
    22323, 23805, 121229, 333, 137023, 30763, 148467, 79164, 130709, 53294, 39815, 72224, 34277,
    25476, 81810, 32812, 92360, 25244, 188765, 697, 226, 34454, 39035, 95283, 52548, 85848,
    171064, 54095, 54250, 30098, 1174, 22153, 111430, 53016, 54548, 39669, 101521, 134277, 30802,
    6472, 130867, 49445, 159470, 6749, 46448, 19739, 5845, 18005, 34251, 14668, 135789, 20012,
    20173, 77252, 70806, 150731, 73225, 174651, 92721, 22890, 38834, 22027, 55805, 68779, 81199,
    14276, 96929, 62940, 22649, 22044, 61149, 76753, 97698, 7245, 92417, 147873, 167937, 176668,
    148676, 77224, 145872, 76735, 63184, 181701, 7121, 113835, 67070, 111807, 144968, 112211,
    109029, 147956, 72892, 46713, 60732, 72925, 197950, 161878, 17916, 26857, 92325, 34629,
    130846, 34521, 47696, 79030, 34348, 38993, 24521, 77881, 148447, 60889, 56349, 60580, 125797,
    15009, 97903, 33299, 82027, 135119, 137161, 161835, 7204, 2359, 26139, 135261, 177239, 111674,
    67746, 21758, 91250, 1715, 126961, 147898, 135282, 54862, 136028, 72434, 46899, 97747, 55553,
    24428, 35197, 81967, 20623, 35864, 34944, 47011, 113882, 34990, 77964, 183125, 125314, 165654,
    114154, 105650, 63893, 135352, 35387, 110353, 63471, 121359, 8602, 186727, 9287, 95568, 92240,
    15355, 8767, 119220, 105946, 56525, 60765, 73530, 98388, 112093, 114712, 82641, 159681,
    145115, 9737, 128220, 191445, 159116, 193558, 183912, 199154, 181680, 112551, 184512, 154027,
    116737, 163683, 178817, 99750, 198930, 132890, 109660, 163807, 80615, 176317, 157882, 48665,
    94204, 167341, 75283, 30547, 147146, 194893, 180708, 94439, 197713, 147280, 139748, 147401,
    84223, 60820, 12446, 195000, 84390, 45428, 147596, 197971, 100904, 45472, 70515, 70533]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 5691, 46387, 17235, 17341, 71998, 153582, 49236, 22549, 71887, 17361, 125463, 90113, 31508,
    145731, 25594, 31922, 51068, 80691, 140259, 62157, 129966, 145647, 34323, 97584, 26074,
    166421, 96865, 87337, 149955, 68748, 131201, 49565, 34868, 36339, 149976, 30240, 8066, 73464,
    85679, 20951, 102388, 19186, 205377, 148297, 12867]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [54031, 21962, 25420, 77904, 153582, 49289, 97345, 153756, 13653, 134789, 50977, 110457, 71887,
    31320, 17361, 25594, 47681, 125463, 85775, 101315, 33962, 130745, 26074, 148345, 178413,
    80691, 19797, 105832, 92665, 140259, 62157, 173844, 145731, 34406, 34323, 49365, 49683, 72308,
    51068, 131047, 20092, 92476, 96867, 82140, 131201, 40093, 91534, 34868, 47806, 144380, 97780,
    51324, 105645, 191288, 40279, 59946, 168533, 109086, 66194, 81303, 8391, 15788, 105983, 42151,
    131791, 129966, 47494, 169059, 63694, 8726, 73464, 80829, 166148, 102388, 93202, 177339,
    177358, 42360, 192467, 156596, 187129, 205377, 188689, 148297, 183273, 65421, 111178, 181187,
    164535, 139866]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 46387, 17235, 5588, 153582, 134250, 71887, 134782, 49236, 33962, 13653, 70733, 22549,
    33747, 125463, 85775, 90113, 33399, 31508, 183773, 145731, 31922, 134789, 49683, 39792,
    178413, 39660, 173844, 17383, 13937, 97584, 155405, 70827, 131047, 20092, 92476, 55536, 96865,
    87337, 149955, 68748, 131201, 91534, 97780, 36339, 149974, 98979, 136159, 104682, 72838,
    68962, 98721, 63554, 42151, 8066, 73464, 131558, 20951, 197852, 195191, 4528, 146953, 148297,
    109953, 65421]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [54017, 21962, 77904, 5588, 17235, 103666, 153188, 61002, 153582, 134782, 33962, 13653, 134250,
    110457, 33747, 134789, 125463, 130139, 178413, 85775, 134222, 183773, 47152, 25594, 49683,
    136563, 148345, 144920, 51070, 19797, 105832, 87337, 26096, 56317, 173844, 145731, 13937,
    14140, 70779, 155405, 49365, 49707, 136007, 72308, 131047, 20092, 92476, 47216, 68748, 91534,
    130156, 34868, 30164, 97780, 136159, 104682, 105645, 72838, 166680, 59946, 168533, 109086,
    8391, 15788, 68962, 162609, 105983, 42151, 8066, 169059, 63694, 54964, 131558, 166148, 102388,
    197032, 106087, 42360, 19186, 197857, 178637, 4528, 146953, 160512, 167444, 109953, 65421,
    181187]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [13521, 134828, 49213, 21962, 61770, 46011, 61002, 136954, 126834, 55714, 5588, 25420, 33747,
    77904, 33771, 49289, 103666, 97345, 29794, 23805, 114683, 111222, 76504, 110457, 71979,
    135020, 39233, 33886, 25476, 148345, 397, 148467, 46509, 46426, 90752, 157463, 24236, 22323,
    54250, 121247, 188765, 130709, 34277, 121229, 13653, 55781, 25740, 53294, 178413, 34231,
    54095, 134222, 130867, 39506, 134789, 49683, 53246, 23627, 80691, 103292, 131047, 30098, 1174,
    13993, 6472, 50977, 25827, 53016, 33962, 25555, 68779, 130794, 47152, 980, 46448, 38993,
    22153, 85775, 130851, 81810, 80687, 6749, 92360, 25208, 19739, 137021, 70827, 18016, 49707,
    51070, 145756, 19797, 39228, 105832, 54823, 14668, 97780, 150535, 154199, 150731, 73225,
    73669, 140761, 30303, 173844, 101871, 81199, 14140, 96929, 40019, 15009, 47739, 14592, 101564,
    177239, 180230, 82140, 40093, 167937, 135789, 176668, 34868, 30164, 77224, 119654, 114125,
    145872, 51324, 77254, 76727, 63184, 114750, 7121, 40311, 67070, 111807, 41717, 182986, 109029,
    7952, 63920, 150590, 162609, 61524, 42151, 161876, 179547, 17912, 164732, 34406, 46490, 47696,
    96557, 62897, 79030, 62940, 47174, 49365, 24521, 72308, 61178, 137161, 94834, 101681, 111674,
    7245, 22502, 21758, 49561, 8263, 1715, 91534, 130156, 136028, 1820, 20173, 148676, 47806,
    144380, 55553, 128391, 104682, 128457, 105645, 53341, 63209, 180248, 150381, 35864, 47011,
    113835, 166680, 59946, 168533, 15222, 112190, 141847, 109086, 105650, 144968, 61485, 63893,
    15765, 111996, 15788, 68962, 121359, 105983, 64053, 206520, 2798, 95330, 180275, 86769,
    169069, 131807, 3178, 63694, 66493, 119222, 15361, 120001, 137551, 166148, 102388, 98388,
    101938, 73557, 105768, 131593, 114712, 131614, 197067, 82641, 197032, 174126, 42360, 137669,
    163200, 197857, 99365, 146396, 196717, 138038, 199154, 120289, 10184, 165864, 184460, 171757,
    138102, 198587, 181267, 165697, 23179, 178817, 206641, 99750, 132816, 198930, 206665, 132890,
    156596, 176317, 21318, 48665, 94204, 121086, 167337, 109799, 134976, 147146, 165047, 118559,
    197713, 188689, 147280, 59017, 60820, 12446, 189367, 70214, 206673, 183096, 180832, 196677,
    65421, 108328, 31441, 181187, 197833, 30658, 139866, 23393]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [54031, 71890, 5704, 17341, 50340, 52504, 17361, 153188, 13692, 31320, 134782, 226, 144164,
    52548, 92069, 697, 153582, 19507, 39035, 6237, 24263, 92665, 78196, 23715, 70713, 38834,
    26074, 18005, 34251, 174764, 40279, 112211, 120055, 147956, 55805, 130846, 25594, 5845, 34754,
    171921, 97698, 67746, 147873, 20012, 7691, 17806, 82008, 87010, 191288, 98207, 113882, 77964,
    165654, 159470, 8602, 54950, 92240, 15355, 131558, 79507, 93202, 97073, 191445, 192467,
    109473, 181680, 163683, 109660, 197897, 158663, 84390, 45428, 197971, 111178]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [40, 54031, 17110, 5519, 13814, 17341, 21904, 29721, 33927, 23715, 150014, 59672, 97669, 31335,
    174764, 70713, 46540, 5815, 39052, 34754, 5889, 26074, 50928, 97698, 178441, 67746, 35171,
    35307, 78196, 91734, 25594, 13937, 66997, 136563, 149273, 40393, 114695, 35042, 147873,
    135282, 20012, 46876, 32903, 191288, 77964, 36363, 155522, 54950, 131544, 2222, 126241,
    192467, 138012, 181680, 109660, 177729, 197897, 158663]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [40, 17080, 54031, 5704, 13814, 153188, 13692, 52504, 134250, 134782, 65886, 52548, 13667,
    183773, 92069, 39669, 5660, 144164, 14276, 39035, 130139, 24263, 39815, 70713, 315, 70779,
    18005, 6237, 34251, 49445, 26096, 35307, 112211, 147956, 130846, 13937, 134277, 153215, 5837,
    155405, 76739, 34576, 22649, 136563, 161835, 67746, 147873, 32739, 32890, 25302, 85052,
    113882, 95550, 77964, 8345, 20286, 159470, 8602, 95568, 15359, 68088, 145115, 191445, 183912,
    178637, 181680, 109660, 197897, 194893, 45428]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [40, 17080, 18716, 5519, 17110, 13814, 17162, 21904, 29721, 86699, 65886, 150014, 80205, 134250,
    135087, 56122, 134782, 155405, 51094, 130139, 35307, 17294, 22028, 46540, 39052, 70779, 34576,
    39035, 18005, 140696, 34251, 26096, 114695, 35171, 59926, 147956, 13667, 14276, 13937, 5837,
    22044, 50928, 136563, 54616, 40393, 1370, 67746, 32890, 25302, 95550, 8345, 120096, 51693,
    2099, 8726, 15355, 138463, 123654, 194893, 182748, 45428]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [17110, 5519, 153146, 61770, 21962, 29721, 17269, 126834, 77904, 50803, 97345, 33779, 59551,
    85627, 17294, 134222, 101339, 25476, 46188, 33927, 76504, 141150, 76523, 121247, 19507, 31059,
    33962, 134188, 71979, 33262, 71931, 31582, 61002, 25540, 19479, 5774, 39052, 96557, 49683,
    517, 101359, 166352, 47152, 134789, 6894, 127219, 90752, 92360, 22619, 46540, 47174, 49707,
    161766, 111529, 85775, 25827, 62040, 59672, 76570, 25262, 1174, 14506, 72316, 90525, 87182,
    80691, 131047, 87238, 34406, 5946, 34070, 85636, 167892, 130851, 15541, 56088, 31791, 39019,
    129919, 34101, 22153, 33569, 14069, 17495, 130235, 65971, 39228, 79030, 50928, 30826, 139310,
    53246, 46490, 137021, 18016, 34222, 14483, 1152, 34562, 62940, 61893, 35171, 128457, 80787,
    6040, 1335, 49772, 66169, 9484, 14660, 87353, 102085, 143696, 56449, 86549, 97006, 18927,
    14726, 101775, 150522, 162898, 136160, 7850, 105474, 70889, 47830, 40334, 56542, 42091, 31994,
    7158, 68794, 110635, 49542, 155489, 101564, 70842, 180230, 35066, 131308, 7668, 27002, 111756,
    126961, 109192, 148480, 46876, 26361, 148377, 155052, 20186, 32765, 119777, 62014, 105320,
    18998, 72793, 180248, 49831, 26682, 135137, 148019, 109086, 150535, 150547, 41717, 114863,
    155522, 78422, 30303, 179547, 30340, 118179, 163160, 111880, 8912, 24788, 23125, 53643, 54453,
    9461, 60606, 94842, 101681, 114695, 135245, 135261, 102024, 22502, 203364, 40148, 87366,
    76811, 98014, 130156, 148676, 163070, 108993, 40204, 90068, 27008, 105645, 59926, 59946,
    141847, 153803, 159493, 36411, 147945, 15784, 7998, 148058, 112025, 145913, 69190, 20810,
    35462, 63963, 157512, 54792, 82313, 121265, 169069, 31106, 73786, 72985, 106023, 179492,
    172005, 118127, 131544, 95838, 120001, 15860, 55008, 8856, 55032, 180300, 2900, 120155, 22198,
    161587, 24814, 80375, 118128, 2334, 72532, 124196, 31868, 59788, 166680, 162789, 36363, 15222,
    15765, 67972, 121862, 36465, 115785, 73726, 66388, 41181, 165409, 20020, 35476, 26720, 57122,
    162609, 53358, 105983, 148728, 19140, 36174, 57370, 41286, 118900, 51803, 140819, 206520,
    111274, 127936, 101871, 104004, 26883, 15361, 49896, 18259, 92969, 14899, 24723, 134492,
    97821, 153246, 92991, 8873, 136838, 26951, 24778, 15461, 170840, 79586, 96775, 164845, 202932,
    26698, 32137, 137485, 174867, 141884, 180314, 114008, 81318, 186727, 95330, 8726, 99149,
    141930, 109146, 27249, 98916, 60144, 196833, 195842, 21815, 61606, 149654, 187493, 127997,
    206209, 64402, 163200, 126241, 196877, 180357, 203063, 136633, 136526, 52027, 126349, 116298,
    82983, 197857, 151169, 136644, 151218, 99365, 163404, 180403, 10184, 206701, 70079, 206231,
    70091, 10259, 128654, 99654, 203076, 134602, 43161, 180437, 83071, 91882, 172286, 205266,
    48337, 121290, 180454, 206712, 132505, 196952, 138226, 193666, 206126, 21215, 130027, 114991,
    36706, 141587, 106900, 91017, 206727, 197364, 146612, 206740, 176886, 138361, 48491, 179320,
    93704, 167036, 202372, 206762, 175658, 127581, 168072, 126584, 99746, 136713, 206665, 206775,
    206784, 11133, 117018, 60290, 44093, 188157, 21256, 83683, 11336, 83723, 180595, 11464, 48609,
    196072, 205317, 11494, 128985, 83758, 37241, 37251, 86343, 115137, 113017, 114480, 162354,
    196985, 152060, 75118, 168129, 185509, 86379, 206812, 180639, 142923, 177783, 195592, 139633,
    140299, 62323, 157936, 185565, 44622, 181547, 84134, 206823, 180681, 165333, 81056, 12105,
    136794]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [118559, 180693, 48846, 206843, 180726, 123869, 188689, 148422, 48854, 200411, 143128, 100634,
    206152, 170286, 182627, 180762, 180783, 78079, 5481, 180812, 123936, 81133, 38168, 182750,
    206850, 180832, 120599, 180857, 133781, 66791, 170397, 196308, 206868, 65234, 206893, 202116,
    180895, 12731, 25009, 129353, 164418, 164450, 196685, 206900, 160933, 65417, 194160, 200437,
    144067, 45468, 12916, 206921, 161000, 206939, 30658, 197618, 45625, 118944, 180908, 103157,
    45673, 68461, 165872, 30680, 147733, 23436, 103229, 13315, 104510, 136831, 183239, 206958,
    206962, 180973, 29621]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [13602, 18679, 161522, 25452, 22088, 81623, 92212, 22306, 5629, 103306, 60435, 38747, 70713,
    134748, 46083, 17434, 31320, 110457, 76430, 17345, 13776, 29843, 17341, 17725, 17251, 121229,
    52483, 79096, 86124, 13734, 145768, 188765, 46509, 38834, 25594, 148345, 34754, 26074, 125647,
    501, 97669, 184676, 60665, 127920, 13906, 187367, 13993, 39721, 119052, 183770, 34454, 62986,
    39233, 50977, 31335, 25901, 14140, 46448, 22044, 158033, 34231, 177211, 31843, 61222, 76543,
    183058, 6627, 140328, 5815, 62897, 23931, 49365, 34685, 59643, 50957, 52548, 34277, 150190,
    29868, 96929, 1079, 158155, 85098, 23791, 19691, 14436, 101447, 1486, 46885, 174810, 153885,
    102198, 115663, 98249, 6051, 149007, 14389, 187400, 92509, 63247, 97696, 67734, 7302, 125948,
    2436, 2448, 34868, 1820, 196647, 55553, 15625, 72481, 7424, 2509, 26642, 46985, 153892, 66154,
    81285, 140775, 153822, 73614, 87766, 46728, 47681, 79127, 121729, 61392, 174793, 70939,
    105832, 111638, 62074, 71724, 140269, 145991, 191950, 176735, 98619, 141751, 86569, 25290,
    59906, 94752, 35783, 77254, 98125, 98133, 121540, 54880, 90099, 122263, 47405, 168533, 137602,
    111822, 9042, 90161, 22789, 140409, 90607, 52569, 60612, 73760, 42189, 33601, 24693, 165455,
    137217, 86821, 85172, 41391, 141201, 2222, 56525, 47586, 98885, 110510, 87080, 51497, 188168,
    141767, 105800, 32256, 25208, 33432, 149514, 114022, 39881, 115281, 47194, 40393, 67817,
    54136, 122863, 92808, 82140, 61975, 165211, 56601, 53428, 40513, 77224, 1523, 104682, 26631,
    32903, 51660, 144470, 72858, 85909, 125324, 91734, 8007, 47869, 70988, 56808, 95321, 67992,
    3122, 148704, 60044, 61499, 145929, 153292, 8558, 8562, 115956, 51762, 53522, 64016, 154390,
    30860, 8682, 42200, 2823, 86769, 135587, 82426, 155621, 119990, 155060, 102433, 19036, 111871,
    131614, 63745, 8185, 85208, 24048, 78467, 168954, 96441, 97073, 64398, 206976, 42705, 206308,
    197076, 109487, 138012, 159930, 206322, 64889, 43108, 106524, 181267, 106549, 151323, 171764,
    93549, 3895, 120336, 138240, 184066, 206993, 178730, 181481, 115362, 182191, 28287, 163660,
    43679, 132816, 207012, 175103, 4745, 206557, 129764, 74880, 181513, 163857, 181520, 11605,
    11630, 109752, 206609, 205096, 196207, 194772, 142948, 183634, 155186, 161640, 133363, 165071,
    86406, 103007, 28956, 192788, 171397, 152298, 133590, 84223, 107954, 118630, 16734, 104425,
    78048, 33633, 94603, 181146, 167533, 108038, 164408, 29368, 152953, 153532, 108608, 202663]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [33652, 13525, 13577, 60423, 22423, 49183, 21534, 81760, 71887, 111224, 61113, 17514, 22568,
    97289, 13895, 17942, 23715, 13838, 875, 226, 29779, 6018, 13745, 33599, 72196, 113794, 32067,
    24173, 31510, 61062, 24348, 31691, 154532, 150210, 18959, 131034, 7204, 1405, 143635, 15232,
    69122, 41980, 181647, 34629, 67916, 51029, 992, 96859, 30802, 5889, 29933, 35029, 150071,
    155034, 95272, 148447, 65925, 76706, 87212, 40433, 148358, 111925, 7545, 54634, 63291, 14640,
    26557, 26315, 135282, 81210, 78975, 97780, 72596, 52651, 15718, 77964, 72871, 63910, 183475,
    85138, 56943, 85255, 134533, 197067, 180325, 173935, 85420, 139744, 94520, 100748, 94567,
    141003, 84348, 60820, 65169, 143380, 206576, 16956]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [33652, 13525, 13577, 32681, 60423, 49183, 134197, 150014, 111224, 31557, 81760, 130767, 33891,
    153155, 13893, 17514, 97289, 23715, 153769, 59596, 223, 60698, 61113, 70920, 62795, 14053,
    875, 25735, 134268, 13745, 18747, 61306, 131034, 32067, 168, 95225, 67597, 150220, 158695,
    125769, 15232, 146019, 31510, 140034, 96859, 72102, 1031, 33599, 29933, 5973, 35029, 155034,
    119479, 87212, 144988, 18075, 7545, 54634, 1405, 26557, 62150, 72596, 72871, 143734, 114145,
    147957, 63910, 20699, 129957, 54950, 56499, 50497, 134470, 174056, 30392, 134810, 110784,
    180325, 184063, 16218, 165910, 205905, 141003, 133877, 143380, 89739, 152722, 121708]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13525, 32681, 17191, 17162, 49183, 60423, 97289, 21534, 111222, 54250, 33747, 50358, 23715,
    17942, 71954, 150014, 874, 5889, 51070, 24173, 62795, 134847, 22568, 168424, 171669, 114683,
    29779, 81191, 6018, 103666, 38806, 61153, 18747, 980, 96840, 31691, 1104, 72196, 119479,
    22323, 40019, 97780, 136954, 49652, 80687, 24348, 1031, 147813, 154532, 22163, 76706, 14592,
    68724, 63291, 119654, 78975, 118172, 8719, 23099, 85082, 105768, 61062, 130794, 67916, 51029,
    992, 6472, 21640, 53016, 149273, 101246, 87212, 19797, 175440, 197124, 202055, 15046, 42103,
    98091, 86166, 145836, 51324, 7881, 26481, 77964, 112190, 77332, 20684, 8019, 73406, 54950,
    129835, 47494, 197930, 85255, 158782, 197067, 82641, 198224, 181680, 106652, 36973, 138455,
    132924, 126660, 134976, 25365, 147305, 206625, 94567, 60820, 181155, 16956, 121704]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [33652, 13525, 13577, 32681, 17191, 134197, 54250, 17162, 81760, 17514, 13895, 97289, 23715,
    31557, 33745, 150014, 153769, 33741, 59596, 60698, 29779, 61113, 168424, 22568, 62795, 103292,
    103674, 13745, 14053, 18747, 171065, 131034, 81199, 874, 70920, 72196, 154620, 22163, 125769,
    22028, 31691, 1031, 1265, 54065, 6018, 150210, 21640, 101246, 76706, 145894, 15232, 122694,
    8631, 105768, 134810, 80205, 61153, 61062, 61306, 51029, 96859, 67597, 155034, 23989, 19797,
    63291, 1742, 78347, 20134, 97780, 1539, 178168, 105338, 7881, 26481, 143734, 8468, 134470,
    114249, 85254, 69390, 68175, 180325, 190364, 181155, 152722, 207037, 16956, 121704]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [33652, 13525, 13577, 32681, 31246, 50351, 59596, 60698, 92212, 183770, 31318, 22306, 52483,
    46083, 17514, 33891, 81623, 70713, 31261, 13893, 134197, 14053, 13734, 17434, 81760, 223,
    130767, 76430, 31557, 130769, 61113, 17725, 97289, 18747, 103674, 153769, 38834, 62795, 62827,
    127920, 134268, 86124, 80553, 81199, 150014, 33745, 70920, 72078, 103633, 186107, 33741,
    134748, 62986, 184676, 150220, 125769, 39233, 183058, 34231, 101455, 31335, 155034, 6305,
    131034, 134233, 76543, 22028, 95225, 61306, 25891, 5973, 23977, 87281, 26642, 15232, 25594,
    5815, 1031, 34754, 196808, 23931, 97669, 34685, 79123, 90572, 14436, 187400, 61392, 144988,
    87305, 67817, 39898, 63247, 62072, 82130, 122651, 98121, 7077, 115637, 51762, 105727, 131460,
    150806, 49927, 47594, 163095, 127441, 26943, 30392, 111871, 19808, 14277, 46728, 77176, 96859,
    19924, 101548, 67597, 1130, 26074, 54065, 22044, 77879, 148445, 149514, 114022, 40393, 194306,
    68724, 71720, 47260, 97696, 15046, 56601, 98550, 86569, 2436, 1742, 78347, 15625, 1539, 7424,
    159445, 81942, 26631, 72596, 17827, 17669, 46985, 98133, 102198, 153892, 145628, 66154, 51350,
    143734, 114145, 59961, 137602, 147957, 166748, 8468, 20699, 122173, 53522, 87060, 92894,
    27227, 47566, 115721, 50497, 102344, 90193, 134470, 174056, 102433, 30379, 105768, 51497,
    8185, 188168, 110784, 32256, 96441, 180325, 88014, 192442, 146497, 205715, 168357, 106549,
    10418, 156222, 120336, 184066, 43679, 194605, 155211, 205905, 117483, 181150, 202199, 197000,
    133877, 157057, 202728, 152987, 202788]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [161522, 13745, 60435, 17418, 25525, 23715, 49632, 55717, 148345, 158033, 60665, 81663, 25170,
    150190, 34047, 70752, 141058, 50957, 154620, 115478, 31813, 140034, 134288, 25735, 140328,
    101382, 146019, 98885, 25452, 168, 13776, 50888, 34454, 33599, 153260, 35029, 119479, 63007,
    167825, 70939, 7545, 122863, 105416, 59906, 53428, 62150, 105353, 63910, 161209, 124754,
    35580, 131614, 187479, 184921, 181941, 205687, 106524, 99693, 3895, 138240, 142619, 116907,
    89739, 152722, 182859]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [19397, 161522, 19408, 18716, 38797, 18790, 134174, 49632, 23725, 25525, 150190, 34047, 25170,
    115478, 67450, 90, 140034, 55717, 71998, 55805, 1265, 34775, 19631, 63910, 103868, 168,
    141058, 49273, 130794, 930, 134288, 29933, 153260, 39076, 35029, 25735, 63007, 167825, 130996,
    111654, 62150, 114829, 34924, 105353, 35263, 109285, 35580, 103873, 42650, 205687, 114913,
    202846, 142619, 94458, 165991, 12849, 152722, 126790, 117868, 201854]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [17191, 161522, 13745, 17162, 60435, 29779, 23715, 6245, 18790, 121229, 49632, 148345, 150190,
    552, 60665, 51029, 6018, 154620, 992, 1265, 50949, 63291, 25452, 13776, 80205, 49273, 14140,
    29933, 80531, 140328, 105416, 53428, 196647, 55553, 114829, 15081, 66184, 7881, 98885, 63745,
    187479, 184921, 181941, 205687, 3895, 116907, 133590, 181155, 126790]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [19408, 17162, 5759, 25525, 23725, 49632, 18790, 552, 81663, 141058, 148345, 34047, 6245, 70752,
    19797, 992, 136012, 60665, 115478, 13776, 1265, 19631, 80531, 101382, 77275, 98885, 103868,
    80205, 90625, 49273, 134288, 153260, 39076, 52816, 167825, 130996, 110308, 111654, 59906,
    62150, 114829, 34924, 7881, 109285, 115815, 137389, 41555, 187479, 142222, 42650, 181941,
    167737, 196973, 202846, 163659, 142619, 116907, 91404, 133590, 167519, 181155, 135655, 126790,
    117868, 182859, 195367, 108756, 67554]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [13525, 40, 32681, 13602, 161522, 17162, 71954, 22306, 103306, 134250, 21904, 22088, 33771,
    92212, 33747, 5629, 54250, 25452, 33946, 97289, 23715, 150014, 86124, 121229, 29779, 80205,
    501, 13734, 13776, 62795, 148345, 196786, 184676, 46509, 39721, 31263, 54616, 51070, 103666,
    187367, 60665, 22625, 50977, 110457, 134145, 61153, 13993, 51094, 140696, 34231, 54095, 38806,
    56122, 6194, 148993, 6018, 183058, 62552, 85098, 23791, 22163, 874, 31691, 178413, 34277,
    149273, 19691, 19797, 13906, 18747, 68779, 130794, 49652, 980, 46448, 66997, 65917, 158155,
    76706, 22028, 61306, 81199, 51029, 14140, 6051, 1104, 79123, 72196, 136563, 56072, 21640,
    53016, 22323, 14592, 1820, 104815, 46985, 122263, 140775, 63920, 131807, 8719, 135587, 66493,
    186456, 158317, 80687, 992, 25208, 61392, 39904, 68724, 177239, 63161, 82140, 7245, 63291,
    15046, 19060, 7302, 131312, 20134, 1486, 94752, 35783, 77224, 119654, 140730, 97780, 72481,
    15081, 145628, 66184, 7881, 90099, 56688, 165656, 59961, 20853, 63551, 64016, 99126, 173844,
    93111, 137217, 85172, 150914, 22513, 119222, 150190, 5837, 1031, 17544, 62897, 23931, 34556,
    49365, 34685, 59643, 50949, 658, 40393, 67817, 63247, 105832, 49528, 71724, 111674, 40065,
    35725, 91250, 56601, 40480, 22717, 98619, 46844, 59916, 125472, 131347, 128391, 145836,
    114829, 26234, 51324, 34919, 25302, 98125, 7807, 7858, 145894, 26481, 54880, 72858, 7918,
    168533, 154199, 140761, 9042, 122694, 20684, 150590, 68962, 121359, 51762, 87060, 131791,
    30860, 47494, 8682, 99102, 2823, 86769, 24693, 197151, 47930, 77133, 63704, 86821, 141201,
    141916, 126108, 40901, 188935, 168564, 48092, 176085, 8929, 24048, 32256, 95865, 68175, 24070,
    82641, 187479, 64398, 192202, 198224, 195961, 181422, 196717, 142319, 207048, 88212, 159930,
    168357, 106549, 169409, 171285, 23179, 132620, 180523, 74013, 179599, 36973, 16332, 185185,
    132816, 123453, 138463, 132924, 126660, 104174, 207066, 148176, 11605, 154078, 107379, 75080,
    197805, 167337, 196165, 133350, 176492, 134976, 133363, 107732, 28956, 44753, 109992, 181132,
    176601, 100726, 94567, 33641, 94603, 181150, 60820, 181155, 144061, 149403, 133925, 70384,
    12981, 181187]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [134828, 18679, 21534, 60423, 65886, 70713, 24173, 5588, 134847, 114683, 111222, 5889, 147813,
    25594, 140328, 17341, 25901, 96840, 34454, 34754, 97669, 26074, 154532, 77186, 174810, 178168,
    105338, 2099, 155621, 2222, 92325, 31335, 38993, 70827, 6472, 187400, 92509, 176735, 86569,
    20173, 78975, 67034, 98133, 66154, 91734, 118172, 186663, 42189, 197930, 85082, 82933, 197076,
    109487, 11630, 109752, 206609, 25365, 197000]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [18679, 17514, 59596, 70713, 81760, 31557, 134197, 25504, 33741, 134748, 13667, 183770, 14053,
    127920, 96760, 159277, 46083, 17435, 80531, 125647, 153769, 2509, 155621, 114683, 17341,
    76543, 34754, 39076, 140328, 131034, 126991, 73465, 41391, 3243, 1222, 19808, 31335, 1265,
    26074, 23989, 149514, 187400, 111638, 68748, 63343, 141751, 87399, 86569, 174810, 105338,
    98133, 120070, 8468, 110862, 53522, 186663, 42189, 164734, 131843, 158782, 197076, 109487,
    184066, 4201, 116907, 132910, 163857, 11630, 158661, 206609, 171397, 152298, 197000, 203435]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [134828, 18716, 17080, 60423, 21534, 65886, 46011, 5588, 24173, 22131, 13814, 111222, 55714,
    135020, 39319, 39506, 13667, 34576, 54579, 53294, 2099, 17942, 25901, 6749, 96840, 155405,
    76739, 39076, 80531, 25740, 131034, 77186, 26372, 78975, 127422, 73465, 134782, 101520, 92325,
    47681, 24521, 70827, 154532, 24236, 2359, 21758, 20173, 153858, 105338, 35307, 120070, 139390,
    2127, 9268, 119188, 69024, 143833, 159950, 4201, 156440, 12446]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [134828, 18716, 18679, 59596, 65886, 25504, 33741, 31557, 55714, 13667, 13814, 127920, 134782,
    233, 96760, 49425, 153176, 14053, 101520, 80531, 54579, 55999, 125647, 17341, 50838, 76739,
    39076, 153769, 144929, 131034, 26372, 2099, 73465, 3243, 92325, 1222, 951, 34433, 70779,
    155405, 5885, 34576, 24521, 70827, 2359, 21758, 118861, 87399, 1539, 105338, 98133, 141547,
    35268, 131692, 120070, 53522, 2127, 42189, 9268, 30319, 131843, 143833, 197076, 4201, 163857,
    120412, 44329, 206609, 196579, 197000]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [13525, 40, 18716, 32681, 31246, 17162, 59596, 22306, 134250, 18790, 23715, 14053, 76430, 31263,
    33741, 31557, 33745, 29779, 150014, 17434, 86124, 80205, 61153, 17725, 130769, 30740, 18747,
    81225, 46448, 153769, 81199, 14140, 148345, 125647, 105167, 96764, 31606, 54616, 81663, 51070,
    110457, 97289, 134233, 1106, 62795, 129875, 49336, 55999, 22625, 51094, 50977, 185985, 13776,
    61306, 70920, 51029, 552, 60665, 159277, 183770, 5815, 80531, 62827, 127920, 134268, 34231,
    125769, 103674, 874, 31691, 54542, 65917, 49425, 19797, 175536, 14277, 34433, 62986, 144929,
    149273, 6194, 131843, 22028, 980, 6051, 1265, 39076, 131034, 187400, 40393, 63289, 78347,
    46977, 7881, 81285, 137602, 135587, 158317, 8739, 76543, 101520, 19808, 130794, 80687, 6746,
    992, 47681, 13968, 17544, 5885, 5973, 67817, 68724, 82140, 15054, 19060, 131312, 2436, 131347,
    174810, 51324, 7077, 98133, 145628, 66184, 56702, 143734, 59965, 131412, 99126, 41336, 41353,
    73465, 98776, 87460, 137217, 150914, 141916, 3243, 1222, 46728, 13937, 77176, 5837, 1031,
    196808, 66997, 34685, 77879, 148445, 114022, 39898, 14574, 194306, 49528, 71724, 51272, 77945,
    145991, 105630, 98619, 47780, 87399, 135270, 46844, 98044, 40528, 135821, 145416, 94752,
    195819, 101735, 98058, 32890, 1523, 7401, 119654, 128391, 102114, 114829, 1539, 7424, 105338,
    104682, 25302, 51660, 7858, 66154, 7138, 51350, 35268, 120070, 8468, 150576, 20699, 178135,
    68962, 53522, 105727, 164890, 42189, 33601, 164734, 23099, 47930, 73449, 86821, 73475, 51872,
    118247, 155714, 51497, 8185, 48092, 169081, 95865, 187479, 82736, 143833, 154730, 181899,
    88014, 195961, 128603, 196713, 207048, 88212, 168357, 169409, 171760, 189064, 3895, 109588,
    202846, 4201, 179617, 80893, 116907, 91404, 132816, 138463, 93849, 132910, 163857, 11528,
    107379, 120412, 162375, 156609, 206609, 134976, 207085, 133461, 196579, 181150, 181155,
    149403, 197000, 133877, 203435, 133925, 164497, 133942, 174326, 195367, 67558]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [18679, 13602, 22088, 92212, 46083, 5629, 25452, 145768, 134145, 148993, 34277, 81623, 121229,
    134748, 134197, 31335, 22044, 136095, 76706, 186107, 13906, 19565, 34754, 13993, 46509,
    183058, 53016, 87305, 1820, 2509, 26642, 63920, 18731, 150190, 96859, 62897, 6018, 50949,
    85098, 22321, 61392, 63247, 14592, 40065, 7245, 56601, 86569, 126991, 76936, 90504, 14715,
    77224, 159445, 15081, 145894, 54894, 112190, 147957, 166748, 122694, 139390, 51762, 63551,
    150806, 2798, 2823, 86769, 131507, 197151, 77133, 82426, 40799, 24048, 32256, 180325, 198224,
    207101, 106549, 196973, 23179, 184066, 180523, 52095, 36973, 127629, 11630, 86406, 103007,
    28956, 152298]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [33652, 52483, 141058, 13934, 70713, 33891, 46083, 49632, 65, 81623, 134197, 136095, 150220,
    13893, 18731, 31335, 130815, 183058, 22321, 87305, 26642, 122279, 150806, 96859, 19924, 34754,
    6305, 61392, 102012, 191326, 14709, 82008, 120046, 183757, 159445, 98121, 147957, 8007,
    131460, 92906, 17690, 32256, 180325, 196973, 142619, 160490]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [18677, 13602, 92212, 21904, 13934, 54250, 25504, 71954, 46083, 13667, 13906, 134145, 55714,
    121229, 33771, 148993, 54579, 13993, 136095, 76706, 38806, 233, 49652, 31335, 70827, 6018,
    25868, 46509, 53016, 22323, 90921, 1820, 26372, 183757, 63920, 18731, 92325, 25208, 62897,
    76739, 34576, 79123, 19631, 50949, 85098, 61392, 39904, 14592, 80247, 91250, 56601, 35758,
    76936, 90504, 82008, 194324, 145894, 26481, 54894, 122694, 105861, 110862, 121359, 51762,
    63551, 64016, 92906, 2823, 86769, 24693, 197151, 77133, 40799, 24048, 32256, 187668, 21193,
    132533, 23179, 36973, 160490, 11605, 44329, 176492, 28956, 136559, 140228, 188104]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [33654, 141058, 13934, 21904, 46083, 55714, 81623, 13667, 49632, 13906, 134145, 31792, 65,
    33771, 136095, 150220, 76706, 13893, 13727, 233, 18731, 130815, 148993, 6018, 140084, 13993,
    140056, 63920, 97690, 92325, 19924, 34576, 136563, 85098, 14592, 102014, 67842, 191326, 80247,
    91250, 35758, 76936, 90504, 14709, 97732, 82008, 120046, 183757, 159445, 145894, 147957,
    110862, 26736, 121359, 148506, 63551, 92906, 17690, 196973, 132533, 36969, 196545, 79823,
    140228, 188104]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo1.R02.NegZ
