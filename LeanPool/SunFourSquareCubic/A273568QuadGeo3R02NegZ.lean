/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R02Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R02.NegZ
/-- Packed bitset 0 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask0 : Nat := sunMask% [
  "8d98ff5455ff44dcff5511ff8f98ff8e9fff1515ff0f18ffbffbff041fff9c9ffffffeff0411ffc65cff8f",
  "f8ff4410ff4630ff551fff99d9ffccdcfffafeff88d8ff8fd8ffffffff88d8ff8fd8ffbbfbffacdfff98df",
  "fffffafff8d8ffceddffafd8ffc8d8ffffffffd9dfff47d4ff55d5ff45fcff65dfffffffff5ddfff45d4ff",
  "4ffcffffffffcddfffdddffffffeff65d4ff77ddffcffcff45d4ff47f4ff5ddfff2310ff7555ff609cff75",
  "57ffffddff281fff2210ffaf18ff73f3ffff1ffffabfffffbaff2090ff665cffafd8ff6232ff6230ff7f1f",
  "ff2bffffeeffff62bfff623fffffbffff23fff223fff2f3fff33ffff263fffbabfffff3fff333fff777fff",
  "ffffff733fff62bg12/0ff5f55ffff9cff4f98ffcf99ff4f1fff4ff1ff4f98fffffbff4f1fffdfdfffff3a",
  "ff4f10ff4f5cffffffff4f10ff5f31ffdfdfff211aff4554ff409fff1f11ffcf98ff131fffc010ff1f1cff",
  "3ff3ff041fff999fffff7eff0014ff475cffffffff5010fff230ffffffff0110ff4454ff409cfff032ff8f",
  "98ff821fff0410ff0f1cffb3f3ff041fff9a9fffffbfff0030ff565cff8fdaffc8b8ff4674ff513fff7332",
  "ffffffff72beg11/efffaffff7232ff7f3ag10/bffffbbfffff7aff7332ff767efffffaffffffff7232fff",
  "33fff555fffd55fff40ffff623fffff9fff401fff411fff4f1ffffbffff445fffd89fffff7fffc01fff4f7",
  "fffefffff401fffcag10/6332ff6776ffefbfff63b2ffeffaff63ffff63f6ff6f7eff73f3fffffffffbbff",
  "fff3aff67f6ff67feffeffaff6332ff6ff7fffbbfff0518ff445cffc09cff0f1affffbfff901fff001aff0",
  "f98ff3ffbff0f1fffbabffffffaff0018ff467cff8fdfff501aff4238ffffffff5dfdfffc5fff4cdcff6e7",
  "6ffefdfff4ddfff4d54ff6f7cff7ff7ff4c5ffffcdfffffffff4c54ffce5cffffffff4c54ff4e74ff5d5ff",
  "ff150ffff54ff409eff001aff8f9fff011fff2010ffffffff37fffff73fff989fffff3bff0090ffc65cff8",
  "fd8ff4018g15/332ff4454fff09cff9f98fffffffff01fff4010ff4f18ff33f3ff041fffdcdfffff3aff08",
  "14ff775dffbfd9ffffffffdab8ffffffff47f5ffffffff44fcff4474ffcffcffc47fffddfdff4f7cffffff",
  "ffccffffdcffffff7fff4474ff467effeffeff447ffff6ffff55ffff4f10ff4455ff40fcfff0f0ff8f99ff",
  "001fff1511ff0f98ff33f7ff66bfff989fffffbaff8898ff575fffffffffc898ff6232ffdddfff8bfcffce",
  "fcfffafcfffefaff8ff8ff9bg10/8ff8ffffffffbfffff9afffffffaff9af8ffdffdfffffaffeafaffeaf8",
  "ffdbffff0110ffc454ff429cff0110ff8f98ff041fff0810ff1f18ff77f7ff049fffbfbfffff3bff1311ff",
  "46dcff8ff8ffdf11ff62b0ff511fffffffff44ddff489cff04b8ffafbaff0f9fff009aff0f9cg15/89ffff",
  "fbaff1098ff46dcffffffff4098ff42b8ff719fffa115ffe756ffe19cffe110ffffffffb11g11/19ffb3f3",
  "ffa59ffffbbfffff3affa110ffe75cffafd9ffe9fafffffffff1g10/4454ff4f9cff0092ffffffff001fff",
  "0110ff4f5cffffffff041fff989fffff3aff2332ff477cff8fd8fffffffff230ff51ffff6712ff4e5fff42",
  "beff4292ffff9afffffffff212ff4f1aff73f3ff461fffda9fffff3aff4f1aff665effdfdaff4232ffffff",
  "ff531fffffffff6676ffffffff2636ffefbaff333fffffffff2f3bff33f3ff263fffbfbffffffeffbbbbff",
  "667effaffaffffffff6232ff7f3fff8db8ffccdcffd89dffa898ff8ff8ff88dfff8898ff9f99ffffffff8c",
  "9fff9c9fffffbaff9999ffcefcff8ff8ffe898ffcab8fff99fff1134ff4474ff48bcff0034ff8fbcff203f",
  "ff88b4ffff7cffbbffff247fffffbfffff3eff8034ff577dff8ffcg14/713ffff590ffffffffc49fff9591",
  "ff8f9aff9f9fff84f0ff8f99ffffffffccffffff9fffffbaff8490ffc6dcff8fdcfffffffff6b2ffdddfff",
  "ff91ff4f54ff4f9cff4f1fffefd8ff4f5fff4f90ff4f18ffffffff4f5fffdf9fffff3aff6ff0ff4f5cffff",
  "ffff4f51ff5f30ff5f1fff015ffff45fff40dfffff7fffefffff405fff01dfff4f5ffffbfffff55ffff8df",
  "ffff7fff455fff565fff8fdfff607fff427fff51ffff73ffff7776ff72feff3232ffbfbafff67fffbabaff",
  "ff3bff33f3ff363fffbbffffff3bff323eff767effbffaff7232ff723fffffffff"]

/-- Packed bitset 1 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask1 : Nat := sunMask% [
  "8d98ff5455ff449cff1511ff8f98ff8c9fff1511ff0f18ffbffbff041fff9c9fffff7eff0411ff465cff8f",
  "f8ff4410ff4630ff551fff99d9ffccdcfffafeff88d8ff8fd8ffffffff88d8ff8fd8ffbbfbff8cdfff98df",
  "fffffafff8d8ffceddff8fd8ffc8d8ffffffffd9dfff45d4ff55d5ff45fcff45dfffffffff55dfff45d4ff",
  "4fdcffffffffcddfffdddffffffeff45d4ff57ddffcffcff45d4ff47f4ff55dfff2110ff7555ff609cff75",
  "57ffffddff201fff2010ff2f18ff33f3ffff1fffbabfffffbaff2010ff665cffafd8ff6232ff6230ff7f1f",
  "ff23ffffeeffff62bfff223fffffbffff23fff223fff2f3fff33ffff263fffbabfffff3fff333fff777fff",
  "ffffff733fff623g12/0ff5f55ffff9cff4f10ffcf99ff4f1fff4ff1ff4f18fffffbff4f1fffdfdfffff3a",
  "ff4f10ff4f5cffffffff4f10ff5f31ffdfdfff0112ff4554ff409fff1f11ff8f98ff111fff0010ff1f18ff",
  "3ff3ff041fff999fffff7eff0010ff475cffffffff5010fff230ffffffff0110ff4454ff409cfff012ff8f",
  "98ff001fff0010ff0f18ff33f3ff041fff989fffffbfff0010ff565cff8fdaffc898ff4674ff513fff7332",
  "ffffffff72beg11/efffaffff7232ff7f3ag10/bffffbbfffff3aff7332ff767efffffaffffffff7232ff7",
  "33fff555fff555fff40ffff623fffff9fff401fff411fff4f1ffffbffff445fffd89fffff7fff401fff4f5",
  "fffefffff401fffcabfffffffff6332ff6776ffefbfff6332ffefbaff63ffff63f2ff6f3aff73f3fffffff",
  "ffbbfffff3aff6776ff67feffeffaff6332ff6777fffbbfff0118ff445cff409cff0f1affffbfff101fff0",
  "01aff0f18ff3ffbff0f1fffbabffffffaff0018ff465cff8fdfff501aff4238ffffffff5df5fffc5fff4cd",
  "cff6e76ffcfdfff4d5fff4d54ff4f5cff7ff7ff4c5ffffcdfffffffff4c54ff4e5cffffffff4c54ff4e74f",
  "f5d5ffff110ffff54ff409eff0012ff8f9fff011fff0010ffffffff33fffff73fff989fffff3bff0010ff4",
  "65cff8fd8ff4010g15/332ff4454fff09cff9f98fffffffff01fff0010ff0f18ff33f3ff041fffdcdfffff",
  "3aff0010ff575dff9fd9ffffffffdab8ffffffff4575ffffffff44fcff4474ffcffcff447fffddfdff4f7c",
  "ffffffffccffffdcffffff7fff4474ff467effeffeff447ffff6ffff55ffff0f10ff4455ff40fcfff0f0ff",
  "8f99ff001fff1111ff0f18ff33f3ff263fff989fffff3aff8898ff575fffffffffc898ff6232ffdddfff8b",
  "f8ffcefcfffafcfffafaff8ff8ff9bg10/8ff8ffffffff9fffff9afffffffaff9af8ffdffdfffffaffeafa",
  "ffcaf8ffdbffff0110ff4454ff409cff0110ff8f98ff001fff0010ff1f18ff77f7ff041fffbfbfffff3bff",
  "1111ff465cff8fd8ff5f11ff4230ff511fffffffff44ddff409cff0098ffafbaff0f9fff009aff0f98g15/",
  "89fffffbaff1098ff46dcffffffff4098ff42b8ff519fffa111ffe556ffe19cffa110ffffffffb11g11/19",
  "ffb3f3ffa51ffffbbfffff3affa110ffe75cffafd9ffe9fafffffffff1g10/4454ff4f9cff0012ffffffff",
  "001fff0110ff4f5cffffffff041fff989fffff3aff2332ff475cff8fd8fffffffff230ff51ffff4312ff46",
  "5fff429eff4212ffff9afffffffff212ff4f1aff73f3ff461fffda9fffff3aff4f12ff465effdfdaff4212",
  "ffffffff531fffffffff6676ffffffff2232ffafbaff333fffffffff2f3bff33f3ff263fffbfbffffffeff",
  "bbbbff667effaffaffffffff6232ff7f3fff8998ffccdcffd89dff8898ff8ff8ff889fff8898ff9f99ffff",
  "ffff8c9fff989fffffbaff9999ffcefcff8ff8ffc898ffcab8ffd99fff1134ff4474ff40bcff0034ff8fbc",
  "ff003fff0034ffff3cffbbffff043fffffbfffff3eff0034ff577dff8ffcg14/513ffff590ffffffffc49f",
  "ff9591ff8f9aff9f9fff84f0ff8f99ffffffff8cffffff9fffffbaff8490ffc6dcff8fd8fffffffff6b2ff",
  "d59fffff11ff4f54ff4f9cff4f1fffcf98ff4f5fff4f10ff4f18fffffbff4f1fffdf9fffff3aff4ff0ff4f",
  "5cffffffff4f11ff5f30ff5f1fff015ffff45fff40dfffff7fffefffff005fff015fff4f5ffffbfffff55f",
  "fff8dfffff7fff455fff565fff8fdfff405fff427fff51ffff33ffff7776ff72feff3232ffbfbaff767fff",
  "babaffff3bff33f3ff363fffbbbfffff3bff3232ff767effbffaff7232ff723fffffffff"]

/-- Packed bitset 2 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask2 : Nat := sunMask% [
  "g110/dg21/9ffbg14/9ff9g14/bg17/cfffffafdg15/dfdfffffdeffffffffeg18/dg10/cffcg34/ddffff",
  "fcfff7fefffffefffdffffbg61/bg15/eg19/bfffff9g29/bffff6g10/effffff7g41/7ffffeabg12/eg23",
  "/dg34/dg17/dcg16/bdffffffffb99fffffffffeg13/9fffb3g10/dg12/4ffff99g16/efdg10/2fffffbbf",
  "ffffffff9f9bg20/dfddffag11/cffcfffff3g28/dcffffdbfffff8ffcffcffdfbffffffeg41/bg53/bfff",
  "7ffffdfdg27/eg29/dfdg15/eg13/dg123/9ffaffffffffeg29/9ffcg32/cffcff8ffffffffeffcff8g34/",
  "dg18/efffff7g44/efffffdfdg27/dg56/eg11/cg122/dg41/cffcfffffffffcg22/cffefffffffffeg10/",
  "ddg31/bffebg59/bfaffeffaffffffffbbfeg20/bffbfffbg10/affag15/bg25/afffafafffafaffffffff",
  "bbbfffffffffeg29/bffffff7fffff7g22/efffffbg18/7bg29/bfffeg14/dg15/b9g17/dcfffffffffaff",
  "ffcffffffbbffffdg29/5g46/efdg22/7g34/eeg10/cffcfffffffff7ffffffdg15/effdffdfdcffffffff",
  "fefcffdg47/cffafffffbffffffffdbg16/effefffffafffefag45/7g17/7fffff7g28/eg12/eg229/bg20",
  "/bffbffbg11/8ffdfffffffffeg22/effeff8ffefffffffffefag34/d9g14/eff8g16/9g15/efdcg11/9g1",
  "0/9fffbbg28/ecg29/9dg17/dfffeffffff9ffffebg11/bg22/bfbffff7g17/3f7ffffffffbbg22/bg12/b",
  "bfffffffff"]

/-- Packed bitset 3 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask3 : Nat := sunMask% [
  "g132/9ffbg14/9ff9g14/bg25/dg15/dfdffffffeffffffffeg18/dg10/cffcg41/dg11/effffffffbg61/",
  "bg35/bg40/eg66/bg107/bfffffffffbfbg28/3g10/dg12/cffff9bg46/9ffbg20/dfffffbg11/dffdg41/",
  "bg14/dg113/dg29/eg230/cg38/cg14/eg53/efffff7g50/dg221/dg41/cffcfffffffffcg46/ddg34/eg8",
  "0/eg23/bg14/effag41/eg11/eg57/7fffff7g48/bg33/eg30/bbg40/bbg34/5g118/cffcfffffffff7fff",
  "fffdg24/efffffffffefeffdg47/cg17/dbg77/7g17/7fffff7g438/bg41/9ffffbg28/ecg29/bdg21/eg1",
  "1/ebg118/"]

/-- Packed bitset 4 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask4 : Nat := sunMask% [
  "g110/dg21/9ffbg14/bg17/bg23/ag17/dfdg15/eg18/dg10/effeg53/effffffffbg61/bg35/bg35/bfff",
  "f6g10/effffff7g48/bg12/eg23/dg80/bf9fffffffffeg13/9fffb3g10/dg17/99g46/bfbbg20/dfdfffb",
  "g11/dffdfffffbg34/dg120/bffffffffdfdg27/eg185/dg44/cg38/cg11/effeg34/dg18/efffff7g50/d",
  "fdg219/dg44/eg56/ddg34/ebg77/bg25/bg17/bg51/bfbg142/bfffeg14/dg15/bbg40/bbffffdg29/5g1",
  "18/dg59/dg47/cg17/dbg77/7g17/7g34/eg242/bg23/bg17/dg104/eg19/bg41/bfffbg29/ecg29/9dg21",
  "/eg11/ebg118/"]

/-- Packed bitset 5 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask5 : Nat := sunMask% [
  "g132/9ffbg14/9ff9g14/bg17/cfffffag17/dfdg15/eg29/cffcg34/dffffffdg20/bg61/bg35/bfffff9",
  "g34/eg65/abg71/dg17/dg17/bg10/dg29/7g23/cfffffdg16/eg29/9ffbg20/dfffffeg11/cffcfffff3g",
  "29/cfffffbffffffffcfffffdg104/bffffffffdg29/eg29/dfdg15/eg137/bffbg38/9ffcg32/cffeff8g",
  "14/cg59/7g50/dfdg219/dg41/cffcfffffffffcg22/dg23/ddg34/eg77/bg23/bffbg14/affag41/ag11/",
  "afffffffffbbg46/7g54/bg33/eg30/bbg17/dg15/cffffffbbg34/7g48/dg57/eeg10/cffcfffffffff7f",
  "fffffdg15/effffffffcfffffffffefcffdg47/cffafffffbffffffffdbg16/effefffffag51/7g17/7fff",
  "ff7g41/eg268/8g41/8g14/eg35/9g17/8g16/9g17/dcg22/dffffbg28/eeg29/9dg17/dfffeg24/bg29/7",
  "g17/3g10/bg23/bg12/bbfffffffff"]

/-- Packed bitset 6 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask6 : Nat := sunMask% [
  "g110/dg21/dg17/9ffdg14/bg23/ag17/dfdg15/eg18/dg10/effeg41/dfff7fefffffffffdffffbg61/bg",
  "35/bg35/bffffeg64/eebg36/dg34/dg45/b99fffffffffeg13/9ffffbg10/dg12/cffff99g29/ag16/9fd",
  "bg20/dfdfffag11/cffcfffff3g41/8ffeffeg107/bffffffffdfdg27/eg29/dfdg153/bffbg41/cg38/8f",
  "fffffffeffeffag34/dg18/efffff7g50/dfdg219/dg41/cffcfffffffffcg35/eg10/ddg34/ebg59/bg16",
  "/bbg22/bffbg14/affag15/bg25/afffafafffafag142/bfffeg30/b9g40/bbg34/5g71/7g46/cffcfffff",
  "ffff7ffffffdg24/efffffffffefeffdg47/cffefffffbffffffffdbg25/afffefag45/7g17/7fffff7g28",
  "/eg12/eg229/bg23/bg107/9g34/bg30/dg10/bfffbbg28/ecg29/9dg21/effffffbffffeg12/bg24/bfff",
  "f7g17/7g10/bg23/bg13/bfffffffff"]

/-- Packed bitset 7 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask7 : Nat := sunMask% [
  "g110/ddg20/dfddg10/deffbffeg14/bg31/d8ffffffffdfdg15/effcg15/dfffff5f5ff6ffeg14/dg11/7",
  "7g17/7fefffffeff7dffff6g31/1fffff7fffaf5g17/bfffffffff2g19/3fffffbfffffffff2bg24/bffff",
  "6g10/effffffbg11/eg10/3g18/73fffefbg12/4g22/9dffff1ffffff5ffffdcg16/dg29/3g27/eg13/9ff",
  "ffbbffffbbfff9fdg15/99g10/bg18/cdg15/0fd0g10/deffffffffcfdcffffdfffff50ff4f5cfffff3fff",
  "fffffdg11/2g23/effeffffffff77f7g27/bfffff33bffff7g28/7g24/bbffff7fff5f5fffffffffeg25/1",
  "fff6f5g15/df9fffffffffeg19/9g15/6776g23/efffbfffff3f6ff6f7efffbf3fffffffffbg10/77g17/3",
  "faffeffffffbbfff27baffffffffeg24/b3afffffag14/bbbg21/effffffbbaffebbag20/efdcg10/dffff",
  "fdfffff5fffff7cfffff7g50/7f5g27/afbfffff5fffff10g32/7g11/cfdg24/bg11/dg21/dg11/bfbg47/",
  "bg11/dg20/effefffffffffdfdffff7eg14/dcg40/55ffff6f72ffffffffeffeffffffffeffbfff3fffff7",
  "73g21/bg10/eg18/bfafffbfbfffffffffbfeg11/effffffffcffag14/cffag15/eg11/eg17/afafffafaf",
  "ffbg136/afbbffffbffffa9affffddg15/a9fffffffffbg30/bbfffa51g28/59g11/5g17/bfffffffffa7g",
  "10/eg18/5g16/effcg16/3ffff310ffcfdcg27/7g23/efeffdbffffeg36/affffcg17/dag10/7g11/dffff",
  "ffag40/effffff7g12/7g39/eg11/eeg119/33g21/afbffff33ffffabfffff7g17/bfffffffffag11/eg24",
  "/7d5g10/dg22/6f5ffffddg40/dg17/dg15/eg14/8g10/bcff6f7g15/dfbfffffffff6g19/7dfffffeff5f",
  "ffff2f5g11/dg16/cdffffddfff7f5g16/9dfffffffff6g11/efdffffbffffebg34/bfbg65/bfffffbffff",
  "fffff"]

/-- Packed bitset 8 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask8 : Nat := sunMask% [
  "g231/cg21/5fdffeffeg45/7fefffffefffdffffeg61/bfffffffffag19/3g15/eg30/6g10/effffffbg11",
  "/eg49/eg22/9dg11/dg80/eg13/9ffffbg10/dg17/99g10/bg50/effffffffdfddg10/54ffcffcg26/ag23",
  "/eg110/bffff7fffdfdfffffffffeg25/5g33/eg19/9g123/effeg35/efffffeg38/effffffffeffeffeg2",
  "0/effeg22/dffffffefffff7g52/7g29/bg11/74g213/dfdfffffeg57/dg35/bfffff777g32/eg20/ag15/",
  "bfeg11/eg11/bg65/afffbfag142/bg10/efffffffdg15/bbg40/bbfffadbg28/7g30/bfffffffffag30/5",
  "g41/7dfffdg30/7g28/dg42/effffcg17/dag29/eg47/7g52/eg168/eg34/eg11/eg60/6f7g130/bffffff",
  "fffeg20/dfffffeffffffffag30/cfffffdg23/9dfffffffffeg23/ebg118/"]

/-- Packed bitset 9 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask9 : Nat := sunMask% [
  "g253/7ffff6g29/77g25/eg50/ag29/2g66/6g10/effffffbg11/eg10/7g62/dg11/7g80/eg18/bg10/dg1",
  "7/b9g10/bg50/effffffffcffcg11/6ffcg29/3g23/eg42/bfffff7g61/bg20/eg29/6g17/dg11/eg182/e",
  "g53/effeffeg20/effeg35/7g80/eg47/7g50/dg33/bfbg117/dg41/7g19/effffffffeffffffbfffffffb",
  "g21/bg10/eg20/afffbfbg35/bg65/bfffbfbg140/ag12/eg23/ag10/bg30/bg35/7g40/a7g29/7g41/7ff",
  "ffdg30/7g76/dg17/dag22/dg47/effffff7g52/eg155/bg12/ag34/ag11/eg60/eg163/dfffffeg39/cg1",
  "0/7g18/9g10/6g23/ebg34/bg83/"]

/-- Packed bitset 10 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask10 : Nat := sunMask% [
  "g132/dg17/bg17/bg41/dfdg15/effcg15/dg10/eg48/7fefffffefffdg36/1g11/5g17/bg29/bfffffbg3",
  "5/bffff6g10/eg18/eg29/7bfffffbg35/9dg34/dg57/eg13/9ffffbbfffffffffdfdg15/99g29/eg31/ef",
  "fffffffdfdcg14/cf5ffffff3g44/effeg106/bbg50/eg17/dfdg237/effffffffeffeffag34/dg24/7g52",
  "/dg29/bg57/eg175/7g15/dg41/d5g19/eg15/bg61/eg29/effffffffdffag14/cg48/efafffafag142/bg",
  "17/dg16/a9g40/bg35/59g11/5g39/eg18/5g19/dg16/7fffffffffdfdg57/dg47/cg17/dag29/eg47/7g5",
  "2/eg162/77g11/7g39/eg158/8g16/7g17/bg30/dg45/cdg28/9dg21/efdfffffffffebg34/bfbg71/bfff",
  "ffffff"]

/-- Packed bitset 11 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask11 : Nat := sunMask% [
  "g132/dffdg14/bg17/bg78/dg10/eg56/eg50/ag29/2g66/6g10/eg18/eg10/7g18/7g43/dg11/7g80/eg1",
  "8/bg10/9g17/ddg10/bg18/dg31/effffffffcffcg11/6ff4ffffffff3ffffffffdg11/3g23/eg42/bg67/",
  "bg20/eg29/6g17/dg11/eg62/efffffffff7f6ff6ffffffff3fffffffffbg10/77g17/7faffeg48/bfag20",
  "/bg23/effffffffeffeffag20/effcg35/7g80/eg14/ag32/7g170/eg33/dg41/7g19/eg11/bfffbffffff",
  "fbg21/bg10/eg20/afffbfbg23/effffffffeffag45/eg19/bfffbfafffbg136/ag12/ag23/ag41/bg35/7",
  "g40/a7g10/eg18/7g19/dg21/3fbffdg30/7g29/bg46/cg17/dag70/effffff7g52/eg155/affffff7ffff",
  "fag34/ag11/eg60/eg97/9g11/eg53/dfffffeg39/cg29/9g10/6g23/ebg34/bg83/"]

/-- Packed bitset 12 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask12 : Nat := sunMask% [
  "g12/d5dfffffffff9ffffffebfff9dffffefbbffbg11/9dbg15/cfdfff8ff9ffc499ffd7b9fff7fffffdg2",
  "2/dfddg17/bfffffbfffddfff99dg15/cg23/dddg15/c5g22/edffffeg17/dddg17/ddffdffdffcg11/ddf",
  "fffbffbg10/bg17/7fffaff3ffff3ffffff7ffff5fffffbg15/eg11/efbbffffb9ffffffffbg25/bfffff3",
  "fffffffffbf7fffbg11/bfbfffff3g23/bfffffbg23/dg12/dg11/7g16/5fffffdfffff3g11/ddg16/3fff",
  "ffdffff9bbg10/bg11/9dfffbbffffdfbg11/bfffcfffff9g29/abbfffbb9ffffffff99fbffffffffc5g10",
  "/9ffdffa6ffffc6f7ffeffffff7f3fff4ffffbbg16/dffdff8ffbffccf9ffceg12/bbg10/bg29/bg53/bbf",
  "fffffffdg25/9fffef3fffcfffffef3g11/5fffdg17/cg11/cfffffcg12/bbbg27/3fffff7f7ffff7ffff7",
  "g11/bbg28/bbbfffffffffbffffbffbffffffffcg29/affbg32/cfffffafffffdfffffcff9g34/dfffffff",
  "ffcff7ffef7ffffff7fffc5ffffdg16/cfddg15/e7fffdddffff9fbffffffffdg24/cfbffffffffbg11/bb",
  "g19/dffbffbfff9f9g122/dg11/d7g17/6ffffddffffeg12/cffffdg17/dg11/e6fffff6ffffdg35/ae7ff",
  "fb7ffffag47/eaffffe6g10/bg23/bfffffbbg10/affbg14/bbg25/bffeafbfffafbfffbffffffbg11/bg1",
  "1/dg17/bg17/bfffffbg11/dg11/9g11/9g15/dd9g11/bfffefffffccffffffbg16/b9fffffbg11/dfffff",
  "ffffec9fffcfbffff99g16/7g17/77g11/7g10/5dg23/ddg21/5g16/eg17/eabfffc5f3ffef7g10/5fffff",
  "99fffffbfffffffffefffffffdbfffffffff23bffd1g16/e7g23/7f3ffeffbfffffbfff6ffffdbg16/efff",
  "fffffbffe6fbffffffffd3g30/bffff33fffffffffefffffb3fffff7ffffbfbg15/efffffag12/6g118/dd",
  "g10/ddg13/dffeeffffccg17/eg22/dffdffcffdg23/bffffffffdfdg15/bfffff8fffffag19/dg21/8fdg",
  "12/bg11/bg10/9g11/ddg16/3bg10/5fffff9g17/ddg11/9ffff7fffffdfff9bg28/eeg23/ddffff9dg15/",
  "dfdfffcfdfffe8ffffcfffffdffffffbg24/bffff67fffbefbffff3bfff3fbffffffffbg23/bffbfffbfbf",
  "ff23fffffffff"]

/-- Packed bitset 13 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask13 : Nat := sunMask% [
  "g31/eg10/eg41/eg68/bg10/dfffbg41/dfdg45/eg37/dffffffdg14/dfffffbg133/bg137/dg159/99fbg",
  "26/eg11/effffffff3fffdg25/dfffffbffffffffcg14/bg95/bffffffffdg29/eg25/5fffdg155/bffbg3",
  "8/bg41/ag74/7ffff7g45/dffffffffbg77/dg134/dg41/eg12/effffdg41/dg35/eeg64/eeg10/bg23/bg",
  "17/affbg41/bg11/bg10/bg101/bg33/eg49/dg15/cfffffffbg58/ddg23/dg57/eeg10/eg54/effffdg50",
  "/bg14/dbg25/bg62/eg54/eg268/bg41/8g68/bg10/7g23/dg23/dfffbbg28/eeg24/dffff9g18/dfffcg2",
  "4/bg24/bg22/bg10/bg23/bg12/bg10/"]

/-- Packed bitset 14 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask14 : Nat := sunMask% [
  "g24/dffffffeg28/dg23/dffffff5g40/dg20/bg10/dfffbg41/dfdg15/eg29/eg44/dg15/dffffbg31/7g",
  "11/7g17/bg29/bfffffbfffffffffbg25/bfffff3g15/bg11/bfbg29/bfffffbg36/dg28/dfffffdg46/dg",
  "24/dg28/cfffffdg29/eg16/dg23/dfffffag11/effffffff3g41/9ffeg25/bg83/bbffffffffdg29/efbf",
  "ffffffffef7g11/5fffdg155/bffbffffffffeg29/bffbg38/eg11/effbg52/7ffffff7ffff7g45/dg221/",
  "dg54/dffffdg41/dg35/ee7g58/ag16/bg23/bfffffbbg10/affbg14/bbg29/bfbfffafbg10/bg11/bg77/",
  "bg11/bg17/bg11/bfffeg30/b9g33/effffffbbg34/7g12/7g11/dg46/5g16/eg17/eeg10/eg12/7ffffff",
  "dg23/dg10/effffdg47/eg17/dbg29/eg10/dg47/eg41/eg12/eg256/bg11/ag41/cg37/bg12/dg16/7g11",
  "/7fffffbg30/dg14/bbg28/eeg29/9dg21/cfdffffbffffeg12/bg24/bffff77g16/7g48/bfffffffff"]

/-- Packed bitset 15 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask15 : Nat := sunMask% [
  "g168/bbg40/dg47/eg37/dfffdffdg14/dg61/7g77/bg21/bg11/bg103/5g183/bfffffeg11/effffffff3",
  "g29/dffcg26/bg95/bffffffffdg25/bfffeg11/eg13/7fffdg155/bffbg38/affbg38/eg79/7g45/dffff",
  "ffffbg56/bg20/dg134/dg59/dg41/dg35/eg77/bg23/bg17/affbg14/bg127/dg23/9g33/eg49/dg15/df",
  "ffffffbg59/dg23/ddg56/eg11/eg43/dg15/dg65/dbg412/bg41/cfdg66/bg10/5g23/dg23/dfff9bg28/",
  "eg25/dffffbg22/cfdg15/dg50/bg51/bg10/"]

/-- Packed bitset 16 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask16 : Nat := sunMask% [
  "g24/bg11/bg11/bg83/dg35/9bg82/efffffeg38/dffdffdffcg61/7g89/bg21/bg11/bg31/bg42/dg28/d",
  "g11/3g12/dg134/dg23/dffdffafffffefffffeffffffff3g29/dffffffffcff9g16/bbg95/bffffffffdg",
  "25/bfffeg11/eg13/7fffdg48/bbbg27/bg12/7g16/bg29/bbbfffffffffbffffbffbg38/affbg38/effff",
  "fdg53/eg14/7g59/bg44/bg11/bg20/dg134/dg59/dg77/eg11/eg47/eg17/bg23/bfffffbbg10/affbg14",
  "/bbg29/bfbfffbfffffbffffffbg41/bg23/bg11/dg11/9g11/9g33/efffffefffffffbg35/dfffffffffe",
  "f9g11/9g47/7g11/dg23/dg57/efffffefffffef7g41/dg81/dbg41/bg46/efffffbg11/bg23/eg131/dg2",
  "9/efffffeg44/dffcffdg23/bg32/afffffbg41/cfdg65/3bg10/7g24/dg11/9g14/9bg28/eg30/bg22/cf",
  "dfffebg107/bfbfffbg10/"]

/-- Packed bitset 17 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask17 : Nat := sunMask% [
  "fffffff7f5ffc6dcffffffff9ffffffe9fff9715g11/bffffffff9f9g21/dfffffc610ffffbbffffffffdf",
  "ddffdfddfffefeffffffffdfdcg23/bffffffffbag52/d7d5ffe7feg16/dfffd7d5ffeg17/dfdg21/dffcf",
  "fc7d4ffeffeg15/7g23/b1fffbfbfffaf5ffff7g11/bbfffffbg21/ef3fffebbfffffffffbg25/bfffff3f",
  "ffff7fffeg17/bfbg29/3fffefbg17/55ffff9cg10/99g11/1g11/bg10/dfffff3g30/bfffffffffbbbfff",
  "ffdfffebg11/99fffbbfffff98ffffdffffffbfffffffffbg29/a98fffbfaffffffffdfdfffdf55ffcfdcf",
  "fffffffdffcffff5fffdf54ffcf5ffffff3ffffffff9fdg27/cfffffeffeg21/7bg29/7g23/7g28/bbbfff",
  "37fffdfdfffdf5ffffeg12/9ffffaffffffdfffeg17/dedfffff7g27/ebg11/bbbffff7fffeg14/efff3ff",
  "fff7f6ffef7ffff7f3fffffffffbbfffff3g15/effeffe332ffeffffffbffff9f99ffd75dffc69cg15/29f",
  "fff61aff8fdffffffbfffffffffabg21/cfdfffdefeffeabaffffffffdffdffffffffdg26/4g11/7g47/eg",
  "32/bfbffff31ffff618g21/effffffbg17/dcg128/dffdg20/dffcffffffffdffdffcf7g15/deffffff7g1",
  "5/effeg22/9fffd755fff6fcg10/9dfff21fffd775ffcfdffff7f7ffffffffdedfffffbg21/ca9cffeabef",
  "fffffff9bffffdffdfffefcffffffff9ff8fffbg10/8g17/9g30/bfbffeafafffbg120/dfffcedg21/d6df",
  "ff9fdg16/adg33/effffff3ffffbb9ffff7fffff7bg16/31g16/7g11/bbg21/efffffebg11/7g10/df57ff",
  "cfdeg15/21fffd712ffcfdg15/dedfffff3g17/defffffffffabefff3ffffff9fffdf5fffcebg45/da9fff",
  "ff3g17/dfffeebg10/b7g30/bfffb3fffffffffef7ffffff3g10/bg21/effefffffffffeffffff7g112/bb",
  "dffdfffffcefcffffffff9fbffff23fff9fbfffff7g17/bfffff3g15/cffcg16/7fffffdfffffffffdfdg1",
  "2/effffdffffefcffdfdg39/cfdcfffffffffeg24/bg12/8ffff7fffffb6ffff7g17/bfffff3g24/5ffffb",
  "fffffffff9bdffff75fffcfdg16/25fffffdg22/adg21/cfdfffebffffeffffff3fffffbfffff77g15/bfb",
  "bfff77fffffbbfffffffff7g18/3g22/3f3fffbbfffffffff"]

/-- Packed bitset 18 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask18 : Nat := sunMask% [
  "g12/efdcffffffffdffffffedg27/dfdg21/dffffff7ddg16/ddg20/dfddg32/bg59/effeg21/7f7ffeg44",
  "/dfff7fefffffeg40/1fffffffffaf7g17/bg29/bfffffbfffffffffbg25/bg15/eg17/bg31/bfffefbg23",
  "/9dg10/9dg11/7g22/dg59/bg11/9ffffbbg28/bg29/efffffbg10/dfdg11/dcffffffffdffcg11/6ffef7",
  "g51/effeg106/bbffffffffdfdg39/eg17/dg74/efffbfffff7f6ffff7ffff7g11/bg29/3fbfffffffffbf",
  "fffbffbffffffffeffcg23/ag44/cffffffffeffeffag155/ag179/dg38/eg17/dg78/afffff7ffffeg18/",
  "eg29/ag16/9g14/effffffff9ffag14/ag17/9g30/bfbfffafafffbg149/6g23/adg40/3g35/7dg51/eg18",
  "/7g16/effeg15/a3ffff7f2ffeg43/defffffffffabefffbg18/bg45/dabg28/ebg57/eg41/eg12/eg119/",
  "bbg12/eg15/63g11/7g17/bg21/effeg47/eg11/eg44/cffcg34/bg12/8g16/7g17/bg30/dg14/9fdg28/e",
  "dg28/bdg21/cfdffffbffffeg12/bg22/bfbffff77g16/7g41/3ffffffbfffffffff"]

/-- Packed bitset 19 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask19 : Nat := sunMask% [
  "g15/cffffffffdfffffff9fffffbg21/df9g21/dfffffff9cg29/effffffffdfddg32/bag88/eg17/dg32/",
  "efffffeg40/1fffffffffaf5g53/bg35/bg11/7fffeg17/bg31/bfffeg25/dcg10/99g11/3g94/9ffffbbf",
  "ffffbfffffdg47/dffffbg25/effffffffdffcffff5fffff76ffcf5g15/9fdg89/7g54/bfff77g45/eg17/",
  "dfdg33/eg48/7f7ffef7ffff7g11/bg29/3fbffeg48/7fag21/bbg21/effffffffeffebbbg107/eg40/5ff",
  "fff3ag46/dg156/eg16/7g78/cg10/9dfffag10/cg17/dg30/b9cfffbbg24/effffffff9ffag14/8g50/bf",
  "ffbfefffbg149/6ffffffdg16/ag41/3g35/39g51/effffffbg11/7g35/33ffff776ffcfdg16/eg35/bbff",
  "ffbg64/da9g29/bg11/7g35/7fffffffffef7g39/eg19/7g135/9fbffff23g11/7g17/bg21/cg37/dg22/e",
  "ffffdfdg90/9g10/b6ffff7g17/bg30/dg75/bdg21/efdffffbffffeg35/bfbffff77g16/7g48/bfffffff",
  "ff"]

/-- Packed bitset 20 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask20 : Nat := sunMask% [
  "g12/dfdfffffffff9fffffffbfff9g23/9g23/dfffffde9dfffffbg21/eg10/dg35/bag88/eg41/dffdffd",
  "7dg47/7fffffffffef7g63/bg25/bfffffbg27/bg31/bg29/dg12/dg40/3g30/bfffffffffbbbfffffffff",
  "ebg11/9dfffbbg28/bg29/abbfffbfbffffffffdg11/dfdfffffffffdffdffffffffdfffffef7g45/cg31/",
  "bg84/bffffffffdg25/9g15/eg17/dg48/bbbg27/3g12/7ffff7g11/bg29/3bbfffffffffbffffbffbffff",
  "fffff7g17/bfffff7ffffag18/bg22/efffffdfffffebg10/dffdg135/7fffff6g23/eg154/dffdg32/dg2",
  "3/dg78/ebfffffffffeg17/deg28/ca9fffeeg10/9g23/9ffdfffbg10/ag17/9g30/bfbffeafffffbg124/",
  "dfdg21/dg59/eg42/77g51/eg18/7g35/bbfffd7ffffeg18/effffffbg17/dg10/efffff3g64/daffffff7",
  "g34/bg46/eg41/eg132/bbdffffffffdg11/9fbffffebfff9g47/cffdg32/dfdg69/cfddg34/bg12/dg16/",
  "7g48/dg14/9bg10/dfdg16/eg29/ag22/cfdfffebg11/bg30/bffff7g59/3fbfffbg10/"]

/-- Packed bitset 21 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask21 : Nat := sunMask% [
  "fffffff7ffffdfdfffffffff9g11/b7g46/dfffffdf9dffffbbffffffffdg23/dg167/dffdffcfddffeg18",
  "/7g24/7fffffffffef7ffff7g46/eg11/bg25/bg15/eg53/eg25/9g11/9dg11/3g59/bg34/9ffffbbg59/d",
  "ffffbg12/dg24/dffff5ffffff7g165/bfbfff77fffdfdg23/bffffag10/eg53/ebg11/bbg28/3fffffff7",
  "ffef7ffff7g40/e3b3ffeg11/bffbfff7g23/2fffff6fbg44/eg11/ebg149/31ffffffbg46/ddg131/dg10",
  "6/dg23/9ffffag10/eg47/cb9fffebbfffffffff9g23/9ffdg14/ag50/bffebfffffbg149/6ffffbg60/3f",
  "fffbb9g11/bg34/7g34/eg32/7ffdg18/31ffff7f7ffeg43/dg16/bg16/dfbg71/dfffffbg10/bg35/b3ff",
  "fffffffef7g39/eg132/bbdffffffffdg11/9fbffff23fffbfffffff7g39/cffdg22/dfffffffffdfdg22/",
  "eg46/eg37/bg12/dffff7ffffff7ffff7g48/5ffffbfffffffff9fdffff7ffffffdg69/cfdfffebg11/3g1",
  "1/7g16/bfbffff7fffffffbfffffffff7g48/bfffffffff"]

/-- Packed bitset 22 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask22 : Nat := sunMask% [
  "33f3f766f6f7eefeff3afff722f2f7f2f2f7f2f2f7ffffffaffbff22f2f72ff2f7b3f7f726fff7fffaff67",
  "fff723f2f7fffffffaf2f715f5f572f2f6fefeff10fff454f5f4f0f2f4f2f2f6b2fff611f3f755f4f410f4",
  "f493f3f536fff6fffbff55fff411f0f491f0fcf2f2ffffffffcdf8fcg11/e8df8fcfdfafcfffbffafffff8",
  "dfbfeffffffcdf8fc9dfbfdeffffefffafdcffffcffffff8df8fcfffaff57fff555fff5efffff11fff541f",
  "ff4f1fff4fffff601fff401ffff89fffc03fff4f1fffd27fff6fffffdffffff01fff4a3fffffbffff51f1f",
  "548faf4fcfcff10fff403f0f4f4f3f4f3f2f6c4fff401fff6f4f4f400f1f4d1f3f566fff6fffbfdffffff0",
  "5f0f48ff0fcffffff11f1f540f0f4cefcff10fff410f0f4f0f3f4f2f2f682fff401f3f60ff8fc00f0fc95f",
  "3f5a6fff6fffffe45fffc23f2fe91f1fdf2faf7bbffffe8ffffccffff98fffc88fffcf8fffcfffffe8ffff",
  "c89fffe89fffcccfffcddfffdaefffefffffcffffffcdfffc89fffefffffff5f5f5fff0fffffefff1fff4f",
  "1f4fff1f2f6f3f6f6f1fff4fff3f6f1f2f6f1f0f4f1f3f5f7fff7fffafcf7fff7f1f0f4f5f4fcffffff55f",
  "5f7d1f1f7ffffff73fff751f1f7f1f3ffffffff75fff751f3ff59fff759f1f7ddf7f777fff7fffbff75fff",
  "751f1f7d1f1fff3f3ff5df5f5c8f0f4cdfcfffffff488f0f4faf2f4fff7f728fff409f3f65dfdf508f0f69",
  "9f3f5affffefffafefdfff489f8fc89f0fcfaf2f711f5f5f1f0f4ccfdff99fffe54f4f4f0f2f6f2f6f600f",
  "ff401f3ff0ff0ff22f2f6d5fff526fff6fffafe77fff723f2f689f8fcffffffb3f3ffe2f3fffffffffeg11",
  "/2f2fff2f2ffe6ffffaff3ffbffaffa6f2fff7f7ffa6fffffffaffe7ffffabfaffabf2fffffaff11f1f5cf",
  "f8fcccfcff10fff401f0f4f1f2f4ffffff0ffff40ff3f6f6f2f620f1f4ddf7f537fff7fffafcg12/a7f2fe",
  "fef6f7ffffffd1f5ffffffff33ffff77f7fff1f3fdf3f3ff13fffd11f3ff11f1fd11f1fd91fbfd37ffffff",
  "fffd55ffff11fffd9ffffffbfbff3ffff575f7fffdfdff31fff571f1f5f9f3fdfbfff771fff731f3f7b9f9",
  "fd31f1f5b3f3f53ffff7ffffff75fff531f1f5b1f1fdfffffffff1f54ff0f5dcffffdffffc08f0f4ffffff",
  "f2fff640fff401fbf600faf400f0f693f3f526fff6fffefcffffff01f2f4fffffff2f2f7d9f9fdc9f8fccd",
  "fcffffffffc9f9fff9fbfdfbfaffc9fffffbfffec9f8fed9f9ffd9fbffeffffefffafceffffec9f8fcf9fd",
  "fffbfaff11f3f550f2f4fcfefff0fff400faf4f0f2f6fffffe06fff403f3f6f0faf400f2f491f3fdaefffe",
  "fffaffffffff05faf481f2fcf2fff733f3f772f2feffffff32fff622f2f6f6f6f6f2f2ff22fff727f7f62a",
  "f2f666f6f6b3f3ff36fff6fffafe6ffff62bf2f6a3f2fef2f2ff11f1fd44f1fceeffff18fffd22f1fefff3",
  "fdf2f3fe08fffc21f3fe00f1fc02f1fcd5f7fdfffffefffbfc4dfffcg13/2f3ffb1fff5d9f8f4cdfcff91f",
  "ff48ff8f4f1faf4fffaf6ffffff81fbfe81f8f6f1faf499fbf5a7fff6fffafcc5fff481f8fcfffffff7faf",
  "799f9fdffffffccfcff98fffcfffffff8fefcfbfafeccfffcffffff98f9fceefefe99fbfdfefffefffbfff",
  "dfffcffffff89f8fcfafaffdbf9f54af5f4cefcff5afff6fffffffff6f4ffffff4efff44bf3f64bf0f44af",
  "0f4dbf3f5effffefffafc4fffff6bfafffffffffaf6f711f1f5g12/10fff440f0f4f1f3f5ffffff00fff4f",
  "1f3f600f8f6c8f8fcd1f3fd26fff6fffafc45g10/8ff0fcf2f2f713f1f540f0f4ddfdff10fff620f0f4f4f",
  "2f4f2f2f610fff481f3f640f0f4c4f4f491f3f7fefffefffefc45fff4f7f4f489f0fef2f2ff11f7f7g18/0",
  "0faf6f0f3f6fafafef0fff621f3f610f2fe04f2f691f3f72ffff6fffafe4dfff601f2f681f2feffffffddf",
  "9fdcdffffccfcff9cfffcaefafefffefcfefafe9ffffd8dfbff8cf8fc8cfbfc9dfbfdeefffffffefcfffff",
  "f8df8fc8dfffcfefafff1f1f5fff4f6fffffff1fff5f1f0f6f1f2f4fbf2f7f1fff5f1f3f6f1fff4f9f0fff",
  "1f3f5f7fff6fffafcf5fff4f1f4f5f5f0fcffffff1ffff540fff5efffff5ffff540fff7f1fff5fbffff01f",
  "ff501fff7fffffd51fff595fff52ffff7fffffd45ffff09fffd81fffdf2fff7ffffff5ff0f6ffffff33fff",
  "f12f0fff2f6f6f2faf6f6fff613fff656f4f612f0f693f3f7fffff6fffafe77fff7ffffff9ff8fef2f3f7"]

/-- Packed bitset 23 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask23 : Nat := sunMask% [
  "33f3f766f6f7eefeff32fff722f2f7f2f2f7f2f2f7ffffffaffbff22f2f72ff2f7b3f3f726fff7fffaff67",
  "fff723f2f7fffffff2f2f711f1f572f2f6fefeff10fff454f5f4f0f2f4f2f2f632fff611f3f755f4f410f0",
  "f491f3f536fff6fffbff55fff411f0f491f0fcf2f2ffffffffcdf8fcg11/e8df8fcfdfafcfffbffafffff8",
  "dfbfeffffff8df8fc9dfbfdaffffefffafdcdfffcffffff8df8fcfffaff55fff551fff5efffff11fff501f",
  "ff4f1fff4fffff601fff401ffff89fffc01fff4f1fff527fff6fffffdffffff01fff4a3fffffbffff11f1f",
  "540f2f4fcfcff10fff401f0f4f0f3f4f3f2f644fff401f3f6f4f4f400f1f491f3f526fff6fffbfdffffff0",
  "1f0f48ff0fcffffff11f1f540f0f4ccfcff10fff410f0f4f0f3f4f2f2f600fff401f3f60ff0f400f0f491f",
  "3f526fff6fffffe45fff423f2f691f1fdf2f2f7bbffffc8ffffccffff98fffc88fffcf8fffcfffffe8ffff",
  "c89fffe89fffcccfffc99fffdaefffefffffcffffffcdfffc89fffefffffff5f5f5fff0fffffefff1fff4f",
  "1f0fff1f2f6f3f2f6f1fff4fff3f6f1f2f6f1f0f4f1f3f5f7fff7fffafcf7fff7f1f0f4f5f4fcffffff55f",
  "5f751f1f7ffffff73fff751f1f7f1f3f7ffffff55fff751f3ff51fff751f1f7d5f7f777fff7fffbff55fff",
  "751f1f7d1f1fff3f3ff5df5f548f0f4cdfcfffffff408f0f4f8f2f4fff7f708fff409f3f65df5f508f0f69",
  "9f3f5affffefffafefdfff489f8fc89f0fcfaf2f711f1f5f1f0f4ccfdff99fffe54f4f4f0f2f6f2f2f600f",
  "ff401f3ff0ff0ff22f2f6d5f7f526fff6fffafe77fff723f2f689f8fcffffffb3f3ffe2f3ffffffffb2g11",
  "/2f2fff2f2ffa2ffffaff3ffbff2ffa2f2fff7f7ffa6fffffffaffe7ffffabfaffa3f2fffff2ff11f1f5cf",
  "f8fcccfcff10fff401f0f4f1f2f4ffffff0ffff40ff3f6f2f2f600f1f4d5f7f537fff7fffafcg12/a3f2fe",
  "f6f6f7ffffff51f1ffffffff33ffff77f7fff1f3fdf3f3ff11fffd11f3ff11f1fd11f1fd91f3fd37ffffff",
  "fffd55ffff11fffd9ffffffbfbff3ffff575f7fffdfdff31fff531f1f5f1f3f5f3fff731fff731f3f7b9f9",
  "fd31f1f5b1f3f53ffff7ffffff75fff531f1f5b1f1fdfffffffff1f54ff0f5dcffff9ffffc00f0f4ffffff",
  "f2fff600fff401f3f600f2f400f0f691f3f526fff6fffafcffffff01f2f4fffffff2f2f7d9f9fdc9f8fccd",
  "fcffffffffc9f9fff9fbfdfbfaffc9fffffbfbfec9f8fed9f9ffd9fbffeffffefffafceffffec9f8fcd9f9",
  "fffbfaff11f3f550f2f4fcfefff0fff400f2f4f0f2f6fffffe00fff401f3f6f0f2f400f2f491f3f5aefffe",
  "fffaffffffff01f2f481f2fcf2fff733f3f772f2f6ffffff32fff622f2f6f6f6f6f2f2ff22fff723f3f622",
  "f2f666f6f6b3f3ff36fff6fffafe67fff623f2f6a3f2fef2f2ff11f1fd40f1fceeffff10fffd00f1fefff3",
  "fdf2f3fe00fffc01f3fe00f1fc00f1fcd5f7fdfffffefffbfc45fffcg13/2f3ff91fff5d1f8f4cdfcff91f",
  "ff48ff8f4f1faf4fffaf6ffffff81fbf681f8f6f1faf491fbf5a7fff6fffafcc5fff481f8f4fffffff3faf",
  "799f9fdffffffccfcff98fffcfffffff8fafcfbfafe88fffcffffff98f9fceefefe99fbfdfefffefffbfff",
  "dfffcffffff89f8fcfafaff5bf1f54af1f4cefcff5afff6fffffffff6f4ffffff4efff44bf3f64bf0f44af",
  "0f4dbf3f5effffefffafc4fffff6bf2fffffffffaf2f711f1f5g12/10fff400f0f4f1f3f5ffffff00fff4f",
  "1f3f600f0f688f8fc91f3f526fff6fffafc45g10/8ff0fcf2f2f711f1f540f0f4ddfdff10fff600f0f4f0f",
  "2f4f2f2f610fff401f3f600f0f444f4f491f3f7fefffefffafc45fff4f7f4f481f0fef2f2f711f3f7g18/0",
  "0f2f6f0f3f6fafafef0fff601f3f610f2f600f2f691f3f72ffff6fffafe45fff601f2f681f2feffffff9df",
  "9fdcdffffccfcff9cfffcaefafefffafcfefafe9dfffd8dfbff8cf8fc8cfbfc9dfbfdaefffffffafcfffff",
  "f8df8fc8dfffcfefafff1f1f5fff4f6fffffff1fff5f1f0f6f1f2f4f3f2f7f1fff5f1f3f6f1fff4f1f0fff",
  "1f3f5f7fff6fffafcf5fff4f1f0f5f1f0fcffffff1ffff540fff5efffff5ffff500fff7f1fff5fbffff01f",
  "ff501fff7fffffd11fff591fff52ffff7fffffd45ffff01fff581fffdf2fff7ffffff5ff0f6ffffff33fff",
  "f12f0fff2f2f6f2f2f6f6fff613f3f656f4f612f0f693f3f7fffff6fffafe57fff7ffffff9ff0fef2f3f7"]

/-- Packed bitset 24 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask24 : Nat := sunMask% [
  "fffffffff7f7g15/bf7fefbfff7f7f7g31/eg11/7fff7fff2f7g126/ddfdg14/cffefcfffffdffffffeg17",
  "/dg28/dfffffffffefeg13/5fff5g17/4f9fff5g13/bg11/bg11/7fff6g17/6g36/effffef6fff7fffff6e",
  "ffffefbg11/eg10/66g16/3ffff7g19/0f0f7fffcg11/0f5f1f3f5f3f3f7fffff7fffbf7fffffff8g11/7g",
  "23/bfbg14/e8ffffeg18/bfffffffffe9g18/cg10/bg17/dffffcfbfffeg15/1g17/5fffff3f7fff7f6fff",
  "ff4g29/7g17/cg36/5ff5fff9fbffffffff7ffffffbf3ffffffffddg11/7g10/7dffffdffbfffffbg15/9g",
  "21/dfafff5g11/4g13/8g15/eg17/cfffffeg13/9f8fdg12/dffcfdfffffffbfeffcffffffbfbfffffffff",
  "bg10/eg17/effaffeffeg14/effbg21/3fafff3fag11/bffffffffbg11/bg11/efffffaffaffaffag17/ef",
  "feffeffffffff7g26/7g47/eg17/7g14/7ff7fffffbfdfbfbg32/37g10/55g37/dg13/5fff3fdfffff7fff",
  "ff7fbf3f7g31/dfff5g45/0f4fffffffafffefffff5g13/dg41/3fff7ffffffd9f9fdeffcffffffffcff9f",
  "ff9fbfdfffbffeg17/ddg10/eg11/effffecffafffbg16/d8fafeg12/effafcfffag15/bg22/eefffeg12/",
  "effafeebfafefbg118/cffffcg12/affffefffffdfafffecffffcg13/ag15/eg25/bg11/bg16/affffff3g",
  "29/dg10/a7g16/ag12/7g39/dfbffffdg53/bbfffffbg10/5afff4g23/5ffffff5ffff6g12/dag15/effff",
  "ff5g18/bg28/cff0f4f3f3f7g11/cfbf3ffffffffdg23/e7g10/bffbg140/affaf6fff7f7fafefefffffeg",
  "13/eg10/affff6ffffffeffffeg55/efffeg53/efffffeg33/3fef9fffdfff2fffffffffbg11/9g11/7fff",
  "efffffff5fffffff7fdfffbg15/8fff5g12/7ffff7fdfff5ffffff3ffff7fffff7fffffff9g10/6ffff7g1",
  "2/efffffebfffffbfff7ffffffdff5f7g12/9ff5fffff7f7g17/7g35/7g17/7"]

/-- Packed bitset 25 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask25 : Nat := sunMask% [
  "g240/dg17/eg56/eg39/9g17/bg11/bg11/7g65/7g10/effffffbg11/eg10/6eg61/9fff3fffff3f3g11/b",
  "fffffffffcg35/bg22/eg18/bg10/9g18/dg10/bg62/dg11/7g92/dffffff9g28/ddg37/bg39/ag29/8g73",
  "/efffffffffbffffeffffffffbfffffffffbg10/eg20/affeffeg47/eg53/effeffeg20/effeg35/7g128/",
  "7g11/dg38/dg33/bfbg93/bg23/dg181/bg65/bfffbfbg140/ag12/eg23/ag41/bg35/7g40/a7g29/7g41/",
  "bffffdg60/bg46/dg17/dag22/dg47/dffffff7g28/dg179/bg12/ag23/eg10/ag11/eg60/eg163/7fffff",
  "bg39/dg10/3g18/9g10/6g23/ebg34/bg83/"]

/-- Packed bitset 26 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask26 : Nat := sunMask% [
  "g305/dfffffffffeg15/7fff7g17/5g19/bg11/bg33/6g43/7fffffffff6effffffbg11/eg10/66g61/1f5",
  "f3f3fff7f7f7fffffffffbfffffffffag35/bg17/bffffeg18/bg10/9g29/bg44/bg17/7g11/7f6g90/5ff",
  "7fffbfbg17/3g32/7fffffdffbfffffbg15/bg53/ag15/eg17/cg36/dffdfdg12/eg18/bg31/ag20/effbg",
  "29/eg11/bg41/affeffag140/7ff7fffffbg50/7g38/dg13/7fffbg15/bfbg37/dg45/1fdg11/eg181/bfb",
  "g17/bfffffbg59/bfffbfbfffbg136/bg36/bg41/bg28/bffffff3g40/a7g16/bg59/dg60/bg10/7afffeg",
  "30/dg18/ag15/effffff5g47/dffff7f7g28/dg24/7g154/bffffffff7fffffffeg30/effffeffffffefff",
  "feg187/bg15/eg15/7fffffbg15/ag16/7g17/3g18/bg10/6ffff7g18/ebg34/9ffdg80/"]

/-- Packed bitset 27 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask27 : Nat := sunMask% [
  "g31/efffff7f7g33/eg184/eg56/eg39/9g17/bg11/bg11/7g65/6g10/effffffbg11/eg10/77g16/7g32/",
  "cg11/9fff1fffff3f3g11/bfffffffffcg11/7g23/bg41/bg10/9g18/dg10/bg17/dg44/dg11/7g99/bg10",
  "/7g56/bg39/ag29/8g73/eg11/effeffffffffbfffffffffbg10/eg20/affeffeg45/bfag11/bffffffffb",
  "g23/effffffffeffeffag155/bg32/7g11/dg38/dg33/bf3g83/afffffffffbg23/dg61/cffffffffdff9f",
  "ff9fffffffbg20/ddg10/eg17/dffafffbg34/effag45/eg19/bfffbfafffbg136/ag12/affffdg18/ag41",
  "/bg35/3g40/a7g71/bffffdg60/bg46/dg17/dag22/dg18/bg28/cffefff7g19/7ffffffffdg23/eg155/a",
  "g12/ag34/ag11/eg60/eg97/bg11/6g53/7fffffbg50/3g18/9g10/6g23/ebg34/bg83/"]

/-- Packed bitset 28 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask28 : Nat := sunMask% [
  "g31/efffff7g35/eg11/7fff7g225/efeg37/bg41/7fff7g61/7fff7fffff6effffefbg22/66g16/bg32/c",
  "g15/3fff5f7f3f7fffffffffbg45/bfbg39/bfffffffffe9g29/bg17/dffffefffffeg45/7f6g35/7g61/b",
  "g10/7ffffffbf3g32/7fffffdffbfffffbg43/5g11/4g29/eg17/efffffeg48/effffffffbg41/bg45/3ff",
  "fff7fag11/bg38/bffaffaffag151/dg37/7g10/57g37/dg25/7g47/7g59/eg61/bg205/bfffbfafffbg14",
  "7/dffffffdffffdg55/bg35/3g40/a7g16/bg59/dg60/bg39/5ffffff5ffff6g36/5g18/bg35/7fff7g11/",
  "dfff7g33/7g165/7fffffeg30/affff6ffffffeg60/efffeg59/eg41/dfff2g37/eg15/7g56/3ffff7g24/",
  "6ffff7g18/ebfffffbfff7g108/"]

/-- Packed bitset 29 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask29 : Nat := sunMask% [
  "g11/7g19/6f6fff6feg27/3fffffeg11/7fff7g13/afff7g117/bg23/eg50/dg14/eg15/7fff7g31/bg23/",
  "bfffff7fff7g17/7g18/6efff6ffffff1g12/7fffffffff6cefffffbg17/bfff766g16/8fffffeffffeg13",
  "/6fef6fffcg15/3f3fff7f7f7fag25/3f7g13/7fffefff2fff3f3fffffef7g12/dg18/bfffffffffe9g47/",
  "dfffffabfffeg15/bg29/7g29/3f7fffff7g21/7feg15/bf7g19/3f3ffffffff7ffffffbg19/7f7g12/7ff",
  "fffdffbfffffbfffff3fffffffffeg59/bfffffffffeg11/6g11/eg45/effebg46/effafffbfag14/eefbg",
  "21/afafffefeffeg29/eg17/affaffaffafffffag117/7g10/3g12/3f3g33/3fbg14/77ffffbg32/dg17/b",
  "fffffff7g43/7fff7fffffffbg47/7g31/bg23/3g129/6fag21/6f3g15/bg17/3f3g23/bfff3f2fff2g235",
  "/eg15/3fag33/bfbffe7g16/bffag11/ag14/dfffffdg23/dg53/bffffffbg10/7g35/5g24/bfff7g12/dg",
  "41/dg12/3f3ffffffffbbg23/bf7fffffff7fffffff7g10/bff3fff7f3f7ffffffeefffedfffffdg12/eg1",
  "7/bg17/bg16/dffffeg13/eg37/7fffffffefbg25/3f7effff6ffffffeffffeaffffff3g16/efffffcffdg",
  "21/efffedg29/eeg22/effffefeg35/bf2fffff6f7g25/bf3f7fffff6g11/6fff6g20/eeg34/3bg27/76ff",
  "ff7g12/6fffffebfffffbg13/effffffffbg12/2f7fffefefffeg23/bfbg26/bffafff2fbff"]

/-- Packed bitset 30 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask30 : Nat := sunMask% [
  "g11/7g19/efffff6feg33/eg11/7fff7g13/ag211/eg15/7fff7g31/bg71/efff6g19/7fffffffff6cefff",
  "ffbg22/66g41/efefefffeg15/7f7fff7fff7feg63/7g12/dg18/bfffffffffe9g58/eg15/bg29/7g99/bf",
  "bffffffff7ffffffbg49/bg15/eg69/eg23/eg48/ebg70/eg26/efffffeg56/effeg123/7g25/bg50/77g3",
  "7/dg17/bfffffff7g43/7fff7g241/7g25/3g63/bfbfff3g251/3g40/e7g46/dg29/dg60/bg10/7g35/5g9",
  "6/7g53/7g163/7fffffffefbg28/effffeffffffeffffeg157/bg45/eg11/eg25/eg34/3bg28/6ffff7g18",
  "/ebfffffbg13/eg23/7fffffeg68/"]

/-- Packed bitset 31 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask31 : Nat := sunMask% [
  "g31/6f6fff6feg33/eg11/7fff7g17/7g223/7g35/bg71/efffeffffff3g12/7g10/cg29/e6g41/6feg21/",
  "7f7fff7fffffeg41/7g19/eg44/bg58/eg107/eg15/bg21/3f3ffffffff7ffffffbg49/bfffff7ffffffff",
  "feg69/eg23/eg49/bg73/bg21/bfafffffeg59/bfffffbg117/7g10/3g12/3f3g50/77g37/dg17/bg51/7g",
  "271/3g65/bfff3g251/3g40/e7g46/dfffffdg23/dg107/5g83/dg12/3f3g43/7fffffff7g10/bffbfffff",
  "bg14/dfffffdg70/eg61/bg28/effffeffffffeffffeg203/eg11/6g24/eg35/3bg28/effff7g18/ebffff",
  "fbg112/"]

/-- Packed bitset 32 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask32 : Nat := sunMask% [
  "g11/7g19/6f7fff7g35/eg11/7fff7g13/ag211/eg15/7fff7g31/bg29/7fff7g36/6efff6ffffff3g12/7",
  "fffffffff6effffffbg22/66g16/ag24/6fef7fffcg15/3f3fff7fff7fag49/2fffbfbg49/ebg53/bbfffe",
  "g45/7g37/7g61/bfbffffffff7ffffffbg34/7fffffdffbg11/7fffffffffeg69/eg23/eg48/ebg46/eg23",
  "/eeg23/afafffefeg32/eg17/affaffaffafffffag117/7g10/3g12/3f3g50/77ffffbg32/dg17/bffffff",
  "f7g43/7fff7g241/efeg23/3g59/bfffbfafff2g235/eg15/3fbg38/e7g16/bffag11/ag14/dfffffdg23/",
  "dg53/bffffffbg46/5g41/dg41/dg12/3f3g43/7fffffff7g10/bffbfffffbg151/efbg28/effff6ffffff",
  "effffeg24/efffffdg28/edg30/eg27/efeg43/6g37/eg11/efff7g20/eeg34/3bg28/6ffff7g12/efffff",
  "fbfffffbg13/eg29/eg68/"]

/-- Packed bitset 33 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask33 : Nat := sunMask% [
  "g31/6f6fff6feg27/3fffffeg11/7fff7g13/ag211/eg15/7g35/bg23/bfffff7fff7g36/7g11/3g23/dg2",
  "4/bffff7g42/6fefffffcg15/3f3fff7fffffbg25/3g15/7g11/3fffffffeg44/bg53/affffeg77/7fffff",
  "7g23/eg37/3f3g15/bg21/7g33/7fffffffffeg69/eg11/6g11/eg49/bg71/eg23/afafffefeg59/afffff",
  "ag117/7g10/3g12/3f3g33/7g16/77g37/dg69/7fff7g241/efeg21/6f3g33/3fbg29/3fff2g235/eg15/3",
  "fag33/bfbffe7g31/ag14/dfffffdg23/dg53/bg53/dg28/7g54/dg12/3f3ffffffffbbg23/bfffffffff7",
  "fffffff7g10/bff3fffff3ffffffffeffffedg76/eg61/bg27/7effffeffffffeffffefffffff3g16/efff",
  "ffcg29/dg30/eg22/effffefeg37/2fffff6g29/3f7fffff6g11/7g24/eg35/bbg27/76ffff7g25/bg35/2",
  "g67/bfff2ffff"]

/-- Packed bitset 34 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask34 : Nat := sunMask% [
  "f7f7f7f7f7f7fffeg21/7f3f7ffffffbffbg20/aeg34/dff5g11/effffffffd6f5f4fffffff6ffffbffff6",
  "93f3f7g19/6fff6g12/93f0f4fffefef7g39/dg12/dffffeg29/dcffffdffffffeffefefffffff7fff5f7f",
  "ff7g17/7fbfffffffff6afffffbg23/b7fff7fffffdg12/ebg13/7ffeffefefffeg11/2f6fffff7fff6f6e",
  "ffffebffffeg18/eg17/aff2f6effafffffffff7f5f5f7fff7fffcfffffffff7f1f5f3fff5f7f3fffffff5",
  "f3f3f7g19/6fff7g13/3fffffbfbg15/eg21/dfbfffffffffefffffcg25/efffeg17/cfbfffefffffffff5",
  "f5fffffffffeg11/4g11/6f6fffffffff3f6g23/7fffffcg15/effffffffd7f5f7g18/d7f5f7fbg15/7dbf",
  "bg21/7fff7g12/d3f1f7fbfbfff7f3ffdg11/dg12/efffefafff5ffffffeffff4g24/effffefffffefffff",
  "ffbfffcebfffeffffffd7f5f5fffff6dffdffffffffd7f5fdf3fff7fff7f68ffff49ff3g20/b7fff7fffff",
  "effffffa3f3f6abfbfefffffff7f7ffe6g23/2fffff6f2ffefffffbff3g21/6g10/efffffeffeffabfag12",
  "3/7f7g15/7f7fff3fffdf7f3g32/b7fffffffffdg19/bfbfffffffff7f7fffffdg11/1g21/7g49/bg32/9f",
  "f2f4fffffffefffecffff4g24/bg10/eg21/3f7fffffdeffefedffcffffffffdff9fffbfffdfffbffcffff",
  "ffbg22/effffefffffcefffffcbf8fcfbfffffbfbffd7f7f5f6f6f6fffeffffffff9ffaf4f2fff7ffffff8",
  "ffff693f3f6g18/affffeg12/b7fbffabfafef3fff7g109/7ffffeff7feg13/6fffefffffdf6fffe8ffffc",
  "b3f3g25/efffffcfffffdg13/3f3fff7fff5fffff6g36/b3fffeg18/a7fff6fffffceffffdbbfffeg11/7g",
  "15/cg15/bfffdfffeffeffffcg29/eg11/dffffffbffffffbfbffdfffffeefff6dg29/cffff4dffffeg18/",
  "effffeffffffdfffffebg11/bfffff7fdf5g18/d7f8f4f3fff7ffffff8ffff4f3fbf7g18/b7fff7fffffcc",
  "g11/affbfefffbf7g113/7g18/97fff7f6fff7g12/b3fff7g18/affff7ffffffcg12/bg10/dffffdefffff",
  "dg14/efefffffffefefedffffdg35/cffffffcffcffeffffeg33/9fefffffdfff2fffffffdfffffeg23/ef",
  "ffffcfffffffff5fffffffeffffffdffff5e6fff7g17/7g12/8ffff5f3fff7g18/affff7ffffffcfffffeb",
  "fffffbfffff3fff7g11/7g12/bff3fff7fff7fffbfffffff7f7fff7g42/bffffff3f3f7"]

/-- Packed bitset 35 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask35 : Nat := sunMask% [
  "g37/7f7f7fffffffffbg20/aeg63/efffffff7fffffffff6fff3g21/7fff6g15/3f6fffffff7g39/dg48/d",
  "ffffdfffffffffeg39/bg41/7fff7g19/bg39/efffff7fffff6effffeg47/7eg38/9fdf3fff5f7f3ffffff",
  "f5fffbg21/6fff7g59/dfbfffffffffeg31/eg21/efbg37/cg11/6f6fffffffff3f7g85/bg41/7g19/bfff",
  "ffbg39/afff5g11/4g53/eg37/3fffffff7f6affffffff3g21/7g16/eff3f6effffeg37/2fffff6fag11/b",
  "g32/effffffffeffeffbg151/dfffbg167/bg35/afcg17/5g59/7g12/dg11/dffdfffbfffdg36/eg17/cff",
  "efffbg34/dffag44/effffeg15/bffebfefefbg147/df6fffe8ffffcg29/eg25/3g76/a7fff6g11/dfffff",
  "eg43/bfffdg11/dg41/dg13/bg46/cffff6g36/dfffffeg12/bg28/dff9fdf3fff7ffffffcffffcg24/bg1",
  "1/eg11/effffeg138/9g10/7g36/ag11/cg35/dg24/efffedffffdg53/eg33/9fefffffdfff6g37/eg15/7",
  "g86/effff7g12/effffffbfffffbfff7g24/bffffff7fff7g17/7g54/"]

/-- Packed bitset 36 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask36 : Nat := sunMask% [
  "fffffffff7f7g25/7f7f7g31/eg71/7ffffbffff7fbf3f7g19/7fff7g12/dff7f7fffffff7g103/efeg13/",
  "7fff7g19/bg41/7g75/6effffefffffeg18/eg17/bfffffeg18/7fff7g15/9fffbfffdf7f3g11/3f7g43/b",
  "fbg15/eg23/bfffffffffeg31/eg21/efbfffeg33/dg11/7f6fffffffff7f6g23/7g54/dffdfffbg17/bfb",
  "g38/dffbfffffbfffff7g33/afffdg11/4g29/eg17/efffffeg30/dffffffbg10/ag29/bg17/ag24/6g23/",
  "afffff6fag11/bg21/6g10/efffffeffeffaffag125/7g21/bg41/7g169/ag92/dg11/dff9fffffffdfffb",
  "ffeg29/eg11/efffffcffeg21/efeg17/ag21/bf3g41/bfffbfafff3g118/effffeg23/dffffff9ffffcff",
  "fbg25/eg25/bfbg55/eg18/a7fffeg12/bffffeg43/bg64/bffffffbg46/dffff7g36/dg18/bg28/dff8ff",
  "fbg10/affffcfbfbg32/eg11/affbfefffbf7g132/9g47/affff7ffffffcg29/efffffdg24/efffedffffd",
  "g42/cg10/eg41/dfff2g13/eg23/eg15/7g21/6fff7g30/bffff7g24/effff7g12/effffffbfffff3fff7g",
  "27/bg11/bg63/3f3ff"]

/-- Packed bitset 37 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask37 : Nat := sunMask% [
  "fffffff7g29/7g70/dg23/deg11/6g11/7fff7g37/7f7f6fffefef7g88/dffffdffffffeffeg15/7fff7g1",
  "9/bfffffffffeag53/ebg51/6effffeg47/7eg22/7g15/dg11/7fffffff5g67/eg23/bfffffffffeg55/bg",
  "37/cg11/7f6g11/6g45/eg99/3f7f7fbfffff7f7ffdg11/dg18/bfffdg11/dg49/bg21/7g19/bfffffffff",
  "6ag47/e3fff6ebfffeg13/6g23/afffff6f7g44/effffffffeffebg127/7g233/eg14/cffff4g57/7f7fff",
  "fffeffffedg14/dfffbfffdffffffcg47/cbfcfefbg10/dffffffefeg14/9ffeg14/8g53/ebfffffbg118/",
  "eff7feg13/efffffffffdf6fffe8ffffcf7g53/3f7g51/7fffeg30/eg10/eg11/7g31/bfffdffffffeffff",
  "cg55/bg10/eefff6dg40/eg49/bfffffffdg20/dffdfffbg10/cffff4f7g34/eg22/7g132/9ffffffeg52/",
  "cg23/dg11/dg14/efffffffffefffedg58/eg33/dfffffffdfff7fffffffdfffffeg39/5fffffffeffffff",
  "dffffff6fff7g41/7g30/cfffffebg11/3fff7g11/7g12/bg24/7fff7g49/bffff"]

/-- Packed bitset 38 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask38 : Nat := sunMask% [
  "g37/7g10/bg23/aeg59/6g11/6fffffffffef7fff7g19/6g16/b7f7f6fffefff7g57/eg45/eg15/7g23/bf",
  "ffffffff6g31/7g40/effefeg27/7f6effffebffffeg18/eg17/affefeeffeg15/7g17/7fffffbfffdf7f7",
  "fffffffff7fff7g37/3g23/eg33/efffffeg25/eg21/eg51/7g13/7g29/cg15/eg39/bg58/d7fff7ffffff",
  "f7f7g33/bfffdg11/dg91/bg10/bffffeg24/b7g16/a3fff6bbg17/6g23/afffff6f7ffeg30/6g10/effff",
  "feffeffabg125/7f7g15/7g47/7g41/7f7g122/9g17/dg29/bg41/effefedg22/dffffffcg29/eg11/efff",
  "ffcffefeg19/efeg14/dffffffag10/efffffdg23/eg18/7ffffebfffffbg118/eff7feg13/6g11/6fffeb",
  "ffffef7g53/3f7g74/a7fffffffffdeg54/bg71/bg46/dffffdg36/dg18/bg28/d7fffffbg10/effffeg24",
  "/bg10/ecg11/bg10/7g133/7g23/7fff7g43/bg51/edg47/cffeffeg46/dfff7g13/eg39/7g20/e6g34/bf",
  "fffff7fff7g18/ag11/efffffebg11/3fff7g49/7fff7g49/3f7f7"]

/-- Packed bitset 39 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask39 : Nat := sunMask% [
  "ffffff7ffffffffeff7ffff7fffffffffefff7f7f7g25/3ffff66fff7ffffff77fff7g31/eg10/76fffffb",
  "fefef6ffffbffffe57fff7g13/3fff776fffeffffffdfffff13f6f6d7f6fef2f6g11/efeg23/eg17/eg45/",
  "efeg13/7g15/5f3fffffbfffcfffff6fbfffcg19/3fffff7g17/3fffff3g16/6ffefefffeff3fffff7ffeg",
  "11/7f6effffefffffeg18/6g17/affefeeff6feg12/66feffdffcff1fffff93fdfffbfffff6f7ff9affff5",
  "3g17/7f7ffeeg16/33f6ffb3fffff2fefffffffffefffffeg17/efffdfffffefffffcg25/efffefffffcg1",
  "1/efffffeg29/5fffdg11/7g13/7g15/7f7fffff7fffffcfffff7g11/cg30/7bfffffbg16/53g19/7f777f",
  "ff7ffffff77fffff3g11/7f7fffffffffefefffffdfffffff5fafcfffffffcg11/dfffffeg13/bffffffff",
  "feg13/bfefefff6feg30/defffffag10/bafffdg42/abffff9bg17/eg23/afefffeffffeeg28/eeg10/eff",
  "fffabfeffaffefffffeg117/7g10/3fffff77fffffbg10/9fffffd7g17/7fffff7g11/7ffff9bffff9g26/",
  "dff3ffff5f3fdfffbfffdfffff7g25/3f7f77g11/77fff7ffffffbffffdg12/6ffefffeg10/3ffeg21/7g1",
  "9/7ffeeg16/6ff6fffffffffefeffffffffeffefedg11/dffdfffffffdffffffcg29/effffeffffffeffff",
  "feffefeg19/efeg21/afeg15/3g17/3g23/7fffff3f6fffag118/77g10/bfffff33g13/7ffbbffff77g17/",
  "7f7g33/3f7g17/eff9fffffdffcfffbfeg14/dbg17/bffffe7g10/c7ffff9bfeg11/eg14/ceffffdg12/bf",
  "ffffffffecffffcg19/bfffffefffeg18/9ffffffag22/5ffff7g11/dffffffdffffddg20/7f7g12/5g41/",
  "5fffff53fcfffbfffdffffffabfffefbg17/bffff6ffff6fffffe47g10/8ffefcfffef7g11/eg23/efffff",
  "7g11/eg17/7fffffefffffefffff6fffff6g36/33fffffffffefffffefbffff77fff6g17/7effff6fffffe",
  "6ffff63bfff6f3fffeg12/efffffcffeffffffffbefefffffefcfffffe9ffffdg25/eg16/effeff8ffffcf",
  "efeg11/eg13/5fffffffffefcfff7f7g11/6g15/7f7fffff6g11/7fff6fffffffdg12/e6g10/7ffff7g18/",
  "bbg23/7fff76ffff7fffffff7ffff2bfffff3fffff3fff7fffffffffeg15/2fffffag11/efffff7fff7g23",
  "/7g21/efff2fff7"]

/-- Packed bitset 40 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask40 : Nat := sunMask% [
  "g23/7fffffffffefff7g35/eg11/7fff7g55/7ffffbg30/7g16/5g12/7g57/eg45/efeg13/7g15/5ffffff",
  "fbfffdfffffffbfffeg25/7g40/7g11/3g22/7g30/7g17/bg24/7fffffffcg15/bfffff7fffffag49/6fff",
  "bg17/efffffeg27/efffffcg25/efffeg17/efffffeg29/7g15/7g37/7g61/bg17/bg34/7g20/7ffffffff",
  "feg27/dg11/dg29/eg17/efffffeg48/bbfffdg42/ag24/eg23/afefffeffffeeg28/eeg16/effeffaffeg",
  "123/7g10/7g54/7g11/7g37/dfffffffdg11/dg49/7g245/efeg21/efeg15/bg47/bfefffbg251/bg40/e7",
  "g11/7ffffbg48/bg64/bffffffbg27/7g11/dffffffdg41/5g41/dg12/bg10/bbfffffbg27/7fffffff7g1",
  "0/bg10/7g11/eg41/eg35/efffffeg53/efbfffffffffeg18/effff6ffffffeffffefffffffbg16/efffff",
  "dg28/edffffdg53/eg29/dg11/dfff7g13/eg23/eg15/7g20/eeg34/bbg28/6ffff7g12/effffffbfffff3",
  "fff7g31/ag11/eg59/3ffff"]

/-- Packed bitset 41 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask41 : Nat := sunMask% [
  "g23/7fffffffffeg39/eg11/7fff7g49/bg10/bg60/bg13/eg89/eg15/7g15/5g19/bg29/7g148/66fefff",
  "ffcff7g12/bg11/bg25/7g27/3fffffffeg43/eg89/7g115/bg39/7g13/7g19/7fffffffffeg142/bbg52/",
  "bbg17/eg23/afefffeg61/efffffeg117/7g10/bg12/bg41/7g11/7g37/dfffffffdg61/7g31/eg59/7g15",
  "3/efeg21/eg71/ag253/eg38/e7g31/eg33/bg64/bg29/7ffff7g47/7g67/bg10/bbg41/7g10/bg22/eg77",
  "/eg61/bg27/7g17/efffffff3g16/efffffeg28/eg31/eg22/effffffeg27/dfffffffffeg37/7g17/7g24",
  "/eeg15/7g18/bbg27/76g30/3g35/eg71/2ffff"]

/-- Packed bitset 42 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask42 : Nat := sunMask% [
  "g37/7g34/e6g47/eg11/eg11/eg79/efeg87/eg15/7g15/dfffffffbfffffffffefbg29/7g149/7fffffff",
  "cfffffffffbfffffbfffff7f7fffag25/7g21/3f6g27/eg27/eg31/eg21/eg35/7g15/7g29/7g13/cg49/b",
  "fffffbg37/7g21/3g11/7f7g37/dg103/bg11/bg47/bg23/eg23/afefffeffffeeg28/eeg10/efffffeffe",
  "ffeg126/7g65/7g49/dfffffffffbg91/efffeg55/7fffeg40/effefeg23/dffffffeg29/eg11/efffffef",
  "fefeg19/efeg21/afeg57/7g11/bg119/7g17/bg17/bg25/7g33/3f7g74/e7g10/eg36/eg17/bg41/eg29/",
  "bg27/7g11/dg35/7g61/bfffffbfffdfffffffbg63/7g11/eg23/eg35/7g11/efffff6fffff6g37/bfffff",
  "ffffefffffffbg27/7g17/6fbfff6g102/effeffeg34/dfffffffffefcg33/7g23/6g20/e6g35/bg28/eg1",
  "7/ebg11/3fff7fffffffffeg15/afffffeg71/3fff7"]

/-- Packed bitset 43 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask43 : Nat := sunMask% [
  "g72/eeg11/7g139/eg89/eg15/7g15/dfffffffbfffffffffefbg29/7g157/cg15/bfffffefffffbg25/7g",
  "33/3g17/eg27/eg31/eg57/5g115/bg39/7g13/7g17/7f7g25/dg127/bg71/eg23/afefffeg35/eg149/7g",
  "65/7g11/7g45/dg61/7g31/eg59/7fffeg149/efeg21/afeg69/bg292/e7g165/7g45/7f7g67/bg11/bg41",
  "/7g21/7g71/7g17/6g61/bg27/7g17/efffffff7g43/eg62/eg34/5fffffffffeg37/7g17/7g24/e6g15/7",
  "g19/bg28/eg12/7g17/3fff7g31/eg71/3fff7"]

/-- Packed bitset 44 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask44 : Nat := sunMask% [
  "9999db8cedc8888fe8ffffff988fcf89fdc8889dc9efabeaeaebfafaebef98fbc88889c8fffffffa8dc9ee",
  "ffee8889c9f999ddffffffd5ffd598ffc880ff6affffffdcff448ffff0ffffffefffefaaffebf1ff40b2ff",
  "6290ff40fffffff2ff65c6ff44ffffffc5ff44f0ff50d111518115c088ffe8fffffff00ff080f1418889d8",
  "af23fae66776f0f9c0b0f160b33373fffffff311f1d7ddf5808548c54d44f02352f5ffd5e4cfc4e44f6dff",
  "fffff55f55ecff44f4cf44ef6f6ee6ef7ff44f44f4ff44e46ff4fffffff66fd5e6ff4feecffce56f46fdff",
  "ddbf37f7bfffffaf2f6effffffbf2776bff366ef6366ef676efff377ff6366bff366g14/2367ffff66aff3",
  "eeef2b6ffff376ffffffdf05d1df0ffcffffffdf8540ffffffdf214ffff36affffffff4140dff342ff2376",
  "ffffffff2141dfcd4fdff358ff2b7aff0350b9b9d9f88dc8a88fe8ffffffb99ddbb9f9d9af89f8afabebaa",
  "abeaf8e9fcb8f9c8eccdceg14/dddda889cfe999cff98bd8f777779117d5911f7dffffff9005f480f14482",
  "01f4ef676ea223f6f0514492f15681f144fffffff20545cecddc8ff14ccd89ccf003549113518025c4802f",
  "68ffffffd44544c4f54cc44d44af236ag12/b6f366800140fffffff201c9dfddf5f081f8d11955f003d097",
  "ff51804feff00ff9ffffff900f43a0fff1c44f45afffefa22f63f44f49d4ff45800ff5ffffffff0f41c6cf",
  "45a3af6ff14f41f00f519191718f8fe8840ff8ffffffd5456480ff70c80560af276ff66766f0416090f170",
  "9001fffffffff21165c6cd64808168c10d60f81b70911955c00fc080ff6ag12/80f940f00944af2b6aa22b",
  "62f049f0f2f94188f940fffffff74d45eeefee94c9fcc989cfffffffd17155ffffffd13f7fffffffd13755",
  "c0f14cc12144ef33eee6f366f06164f0f144c0a144fffffff22545ceedccf2f14cf13945f033549dd9d9ff",
  "ffffa66f6affffff95575195f1f1944950ffffffaeebfaffffffb4f340844140fffffff66141f6cd44g13/",
  "443d0ff3f73951fd1g12/911f5f84ff608f0f40af2f6aa22f62f06f40d4ff44c00f40fffffff20f41d6cf5",
  "4f08f4cc10f40f62f729999f9919df193bf79ffffffd5d575f1f5f5b99171fff77fb3bf73fbfbfb91f1719",
  "19171g13/7ff779591f9f1997fffb371ffffff8fffc0888fe8fffffff10f4084ff41804f40af2f6aaaaffb",
  "f0ff60dcff44e6ff66g12/c6ef44c4ff4cc12f42f00fd09fff5182f5c0ffff6cffffff92f54093f15392f1",
  "41aff36fe6f766f3f14492f94082f140fffffff6f141e6fd4493f179e3ff42f3f350ff9fd9ff8fcfffafeb",
  "ffffffffcfe8ffffccff8fc8ffbffbffffffffcfc8ffffeaff8fc8ffffffff8fcbffcfcfff9fdfffffccff",
  "8fdad55f5fe66ff6800f68ffffffd04f4080ff40800f6faf2ffaa22f73f0ff4f98ff42c2ff60fffffff20f",
  "43c6cf448f8f48c10f40f11f559f1151a267eag12/91175191f151c44544af236aa26362f1515190f14080",
  "0140fffffff201f1eeef6680c148f1094ff013509913f18017c18f0f68fffffff0f74080f340c04341ef33",
  "6afffffff04340d0f3409f3f55fffffff20341d6cf44fffffff74f44f0f358ffffff820fc0820f68ffffff",
  "920f44f3ff53c70f40fffffff66f66f64f4592ff55931f59fffffff32f63f6cf44b39f59fffffff28f50ff",
  "7777ae27e2ef2f6affffffbbf773ffffffaa2362af2fefae236ffa63e2baf362ee6766fffffffa3363eeef",
  "66faf36affff77fa2373g108/91f1558f8fcc800f6cffffff900f4480f164810364ef6f6eaaabeef045449",
  "0f14c82f144fffffff20145c6cdfcffffffc989ccf40b54ff99f9ffffffbfaffaffffffdf8de8ffffff8ff",
  "9e8bffbfbafabeaffc9f89fffe89f89efffffffffabebcfcdecefabefcf89e8ff8bf891f179991df9802f6",
  "8ffffffb0056880f1f8820568ff337be2236af04168b8f168848168fffffff23169c6ff6e80f168c30f6af",
  "003799911598805c09f1f79ffffff9f0f4088f1409b99dfafabfaee6f6ff8c14098f140g13/af141cecdcc",
  "aaa36fcf4f44f80352dfd1f191dff1bf9ff9g12/91f5f1d191f1bfb3fbfffffff1f1f1dff5f591f1ffffff",
  "fffbb3f7dffdfd91f1f9d199f9f99bf9"]

/-- Packed bitset 45 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask45 : Nat := sunMask% [
  "9999d9888dc8888fe8ffffff988fcf88f9c88889c8afabeaaaabeafaebef98f9c88889c8fffffffa89c9ee",
  "efee8889c9d999d9ffffffd5ff5588ffc880ff68ffffffd4ff448ffff0ffffffafffefaaffebf0ff40b2ff",
  "6280ff40fffffff2ff41c6ff44ffffffc5ff44f0ff509111518005c088ffe8fffffff00ff080f1408889c8",
  "af23fae66766f0f14090f140b33373fffffff311f1d7ddf5808148c54d44f00350f5ff55e44fc4e44f6cff",
  "fffff55f55e4ff44f44f44ef6f6ee66f6ff44f44f4ff44e44ff4fffffff64f45e6ff4feccffce54f44fdff",
  "ddbf33f7bfffffaf2f6effffffbf2766aff366af2366ef676efff367ff6366bff366g14/2367ffef66aff3",
  "6eef2b6ffff376ffffffdf05c0df0ff8ffffffdf0540ffffffdf014ffff36affffffff4140dff140ff2362",
  "ffffffff0141dfcd4fdff148ff2b62ff0350b999d9f88dc8a88fe8ffffffb99dd9b9f9d9af89f8afabebaa",
  "abeaf8c9f8b8f9c8eccdccg14/dddda889cfe989cff88bd8f777779115d5911f7dffffff9005f480f14480",
  "01f4ef676ea223f6f0414490f14480f144fffffff20145cecdcc8ff14cc989ccf003549111518005c0800f",
  "68ffffffd44544c4f544c44544af236ag12/b2f362800140fffffff20141d7ddf5f081f8d11951f0035091",
  "ff51800fcff00ff9ffffff900f4180fff1c44f45afffefa22f63f04f41d4ff45800ff1ffffffff0f41c6cf",
  "45a2af6ff10f41f00f519111718f8fe8800ff8ffffffd4456480ff60800160af236ff66766f0416090f160",
  "8001fffffffff20161c6cd64808168c10960f00370911951800fc080ff68g12/80f940f00940af2b6aa22b",
  "62f049f090f94180f940fffffff64d45eeefee8089f8c989cfffffffd13155ffffffd13f7dffffffd13555",
  "c0f144c02144ef236ee2f366f06144d0f144c02144fffffff22145ceedccf0f14cf12945f023549dd9d9ff",
  "ffffa66f6affffff95555195f1f1844140ffffffaeebfaffffff94f140844140fffffff64141f6cd44g13/",
  "44350bf3f73911fd1g12/911f5f80ff408f0f40af2f6aa22f62f04f40d4ff44800f40fffffff20f41c6cf4",
  "4f08f48c10f40f22f729999f99195f1919f79ffffffd5d575f1f1f1919171fff77fb3bf73fbfbfb91f1719",
  "19171g13/7ff779191f9f1997fff9371ffffff8fffc0888fe8fffffff00f4080ff40800f40af2f6aaaaffb",
  "f0ff40d4ff44e6ff66g12/c6cf44c4ff4cc10f40f00f509fff5182f5c0ffff6cffffff92f54093f15182f1",
  "40aff36fe6f766f2f14092f14082f140fffffff2f141c6fd4493f159c3ff40f2f350ff9fd9ff8fcfffafea",
  "ffffffff8fc8ffffccff8fc8ffbffbffffffffcfc8ffffc8ff8fc8ffffffff8fc9ffcfcfff9fdfffffccff",
  "8fd8d55f5fe66fe6800f68ffffff900f4080ff40800f4faf2ffaa22f63f0ff4f90ff4080ff40fffffff20f",
  "41c6cf448f8f48c10f40f11f519f1151a227e2g12/91155191f151c44544af236aa22362f1515190f14080",
  "0140fffffff201f1e6ef66808148f1094ff003509113f18007c08f0f68fffffff0f74080f340800341af23",
  "6afffffff0434090f3409f1f51fffffff20341c6cf44fffffff54f44f0f350ffffff820fc0820f68ffffff",
  "920f40f3ff51820f40fffffff66f66f64f4592ff41931f51fffffff22f63c6cf44939f59fffffff20f50ff",
  "7777aa27e2af2f6affffffbbf773ffffffaa2362af2f6faa236ffa6362baf362ee6766fffffffa2363eeef",
  "66faf36aff7f77fa2373g108/91f1558f8fcc800f6cffffff900f4480f144800144ef676eaaabeef041449",
  "0f14480f144fffffff20145c6cdf4ffffffc989ccf00354ff99f9ffffffafafeaffffff9f8de8ffffff8ff",
  "9e8bfbbfbafabeaffc9f89fffe88f89efffffffffabebcfcdecafabefcf89e8ff8bf891f1799115f9800f6",
  "8ffffff90056880f1f8800168bf337ba2236af0416890f168800168fffffff20169c6ff6c80f168c10f68f",
  "003799911518805c09f1f79ffffff9f0f4088f1409999dfafabfaee6767f8414098f140g13/af141cecdcc",
  "aaa36fcf4f44f803509f91f1919ff19f9ff9g12/91f1f19191f1bfb3fbfffffff1f1f1dff5f591f1ffffff",
  "fff3b3f3dffdf591f1f9d199f1f99bf9"]

/-- Packed bitset 46 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask46 : Nat := sunMask% [
  "g108/ddfffffdg16/dg23/ebfffff9ffffbbg34/dffffff9ffffdffdfffdd5g26/eg11/eff7fffffffffdf",
  "ffffff7g10/ddffdffdg15/dfffffdfffffdfffffdg30/7g11/7g11/7g11/7g11/dffffdg36/bg24/7ffff",
  "ffffbg19/7g35/5g47/5g11/3g11/7g23/dg120/7fffdg10/9fffffafffffefffffeff7ffebf3fffdffffb",
  "bg28/cff9fffdg10/bbbbg26/efffffefffffffb3g23/7g38/dfffffff5g17/bfffefffffefffffeg13/7f",
  "ffdfffffff5g21/eg13/5fffffbbg27/bg12/77fffff7fffffffffbfffffff3g21/bbbfffffffffbg112/d",
  "ffdg20/dfbfffffffffefffffff33g10/7ffffbffffffb1g10/7fffcffdfffffffffbfdfffffffffdf9g32",
  "/bg11/bffbg17/9g33/dg112/ddfdfffdddg35/7g14/dfffffffd7g20/dddg45/afffffafffffaf3fffag1",
  "1/ddg22/dfffffcdfffffdffffffbg27/bffffffbffffbfffffaffbffeffffffbffffbbg22/effffffbfbf",
  "ffbfffffbg48/bg23/9g11/dg11/9g11/9g11/7g27/efffffff3g35/5fffefdfffcf9fffdfffffff1fffdf",
  "fdfffff7g14/dg19/77fffff7fffdg12/55g10/7fffffffffdfdffffdfffffd5g10/d57g26/efffffef77g",
  "14/d9ffffff3g11/7fffdfdg16/9g28/dg35/dbg41/bg12/7g46/bg24/7g10/bg124/ddfdfffffffffdg16",
  "/eg11/efffffeg11/dffffffff5g26/ddfdg11/9g20/dg11/afffffbffbg14/9fffffffdg15/cfdg12/bg1",
  "5/d5dg34/33fffbfbfff95ffffbffffff93g10/7dfffffffff9f9fffbffffff5fff9bf9fffdf7g20/abg23",
  "/9dfffb9g19/dffefddffebg11/9ffffdffffffddg35/b3g14/dffffffff3g14/dffdfffbfbfff9g10/"]

/-- Packed bitset 47 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask47 : Nat := sunMask% [
  "g156/ebg53/bfffffffdffffdg39/eff7g28/dfffdffdg64/7g11/7g35/dg41/bg33/bg103/5g47/dg135/",
  "bfffffeg11/efffffebf3ffffffffbbg28/cff9g16/bbg40/bbg62/dfffffffdg17/bfffeg11/eg13/7fff",
  "dg43/dffffffbg40/7g16/bg29/bbbfffffffffbg168/7g27/cg26/9g44/bg167/dffdg56/dg77/eg59/eg",
  "41/bg17/affbg14/bg91/bg35/dg11/9g11/9g47/bg35/dfffffffffef9g11/9ffffffdg40/7g71/dg33/e",
  "g18/bg22/dfdg16/bg64/dbg41/bg331/bg38/bg41/cfdg12/bg16/dg35/bbfffffbffff5g36/bg10/dfff",
  "dg29/eg25/dg24/dffefddg64/bbg47/bfffbg10/"]

/-- Packed bitset 48 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask48 : Nat := sunMask% [
  "g108/dg47/eg11/bbg41/bfffffffdffffd5g26/eg11/eff7g29/dffdffdg64/7g11/7g77/bg33/bg55/5g",
  "47/dg11/3g156/7g14/bfffffbg20/3ffffffffbbg28/dff9g16/bbg104/dfffffff5g17/bfffefffffeff",
  "fffeg13/7fffdfffffff7g41/bbg27/bg12/7g16/bg29/bbbfffffffffbg112/dffdg32/eg50/dg23/9g44",
  "/bg167/dffdg56/dg77/afffffafffffag17/dg71/bffffffbg10/affbg14/bbg29/bfffffbfffffbg72/b",
  "g23/9g11/bg11/7g27/efffffff7g35/dfffffffffefdg11/bg119/57g26/efffffef7g23/bg17/dg16/bg",
  "64/dbg41/bg220/dffdg26/eg17/eg62/9g32/afffffbg41/cfdg66/bfffffbffff7g24/dg11/bg14/9bff",
  "fffff7g20/eg30/bg19/dfffffdffebg11/bg95/bfbfffbg10/"]

/-- Packed bitset 49 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask49 : Nat := sunMask% [
  "g115/dg40/effffffdg47/bg13/7g38/eff7g100/7g11/7g11/7g65/bg24/7g64/5g59/3g192/7fffff7ff",
  "fdfffffbg31/bg14/bfbg105/dfffffff5g17/bfffeg11/eg13/7fffdfffffffdg42/bg40/77fffff7ffff",
  "fffffbg263/df9g32/bg11/bg167/ddfdg41/7g14/dg30/ddg45/efffffbg23/dg23/dg19/bg27/bg11/bf",
  "ffffaffbg14/bg23/eg91/9g23/9g105/eg13/bfffdffdg64/7dg20/dfdg22/dd7g35/7g15/bffffffbg17",
  "/dg16/bg64/dbg41/bg12/7g207/ddg11/dg16/eg11/efffffeg20/5g26/ddfdg11/bg32/bfffffbffbg22",
  "/dg15/eg14/bg15/ddg46/d5g11/dg22/9fffffbg10/dffffffff7g20/eg50/dfffffdg20/dffffffddg36",
  "/3g14/dffffffff3g14/dffdfffbfffff9g10/"]

/-- Packed bitset 50 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask50 : Nat := sunMask% [
  "g108/dg47/eg67/d5g38/eff7g29/dffdffdg64/7g11/7g11/7g11/7g53/bg24/7g64/5g47/5g11/3g192/",
  "7fffff7fffffffffbg31/9g15/bbbg26/eg14/3g62/dfffffff5g17/bfffeg11/eg13/7fffdfffffff5g35",
  "/7ffffffbg40/77fffff7fffffffffbg157/dg57/bg25/dfffffffffbg13/dg212/dffdffffddg35/7g14/",
  "dg29/dfdg45/eg11/ef7fffeg35/dg19/bg45/effbg45/bfffffbg78/9g23/9g99/efffffeg13/bfffdffd",
  "g64/dg11/7fffffffffdfdg23/d7g34/77g22/3g17/dg16/bg64/dbg41/bg12/7g71/7g10/bg124/dffdg2",
  "6/eg11/efffffeg11/dg50/9g41/bg22/dg15/eg67/77g10/7g23/7dg11/dg14/dffffffff7g20/eg50/df",
  "ffffdffeg108/bfffffbg10/"]

/-- Packed bitset 51 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask51 : Nat := sunMask% [
  "ffbffbfffddffeg14/dfffffebffbffbffeffbg16/dfffcfcfffffffff8dcbffffefff8fcbffbfffffffff",
  "dfffdfdfffceg12/dfff46bffff3g10/efbfffefffff5fbfff7fffff62g10/67g16/eeffff7bdfddffd7dd",
  "f7g19/7ff77dffffffff7ffe6ff76f7fffff7fffffff777fffffffffdf7dffdffc7c56eeffffefff7f7fff",
  "fdff6fffffeg16/eeff7fffef76ef7fffe6ff7ff75f5ff7ff7fff6ff6ffffffff6ff7efffdfffffffefeff",
  "effffffbg15/efffffffff2776bfff67efffe6efefeeffff77fff77fbfff7g17/77ffffeeeff7eeefffeff",
  "ff77fffffffffd5f7g14/95f3ffffffff3f7ffff76affffffffddffffff7bff677fffffffffadebfffffff",
  "ff77afffffbfffffffffddfffcdfefaffeffffffffb9ddbfbfffbffaffaffefefffffeefffffffbfffbffc",
  "fcg20/b8dcffbbfeg31/d6f5feb6ffefd66ff6ff77eef6fff6fff7ffd3fffffff7e6fffffffffde7ffffff",
  "dffdefffefefffffffdbbfffffffff9affeffffffff66766eeg10/af67fag12/b7ff7fff676g16/dfff3a5",
  "fafbbfffffffffdfffdfd7dffffag11/a9fcbe2fff7c67f47efffefe6ff6ff7ffffd7ff5fff1ff7g11/3g1",
  "3/bfffbf33f7ffbbffbg19/77766f2ff73ffff66ff77fff6ff66fffffffbff7bg16/eg14/bbffefbfffbg1",
  "08/dbfdffffffffdbg11/3f777f6ff6fcfff66fff7fee6ff66f3f5fff3ff7ffff766fffffffffd67fffdee",
  "fff57ffbffeff7f777ffdffbg25/7fff3966f72ffffffbg12/7ff7bffdffbffffffff6f67ffcdfeg17/bg1",
  "08/dfddffdfddg15/7ddf7f7g13/7g14/dg44/7f7ffffffcfffc6g13/71f53a6ff63a66f5faf6f6baeffff",
  "f7ff7g11/66g12/cfefceffffffefbfeaffbffbbffffbe6f7efffffefffffffbaf762b3ff7fffffffaff7e",
  "fe6ff66f3f77fbffffbfff762g10/6ffffffff3ff7febffeaf3f773ff9fdbffcfefffffefffffffffcfeef",
  "fffefffbfeafffffbg17/bff8fcag10/cbffcfdfff9fdfffffeeffbfffffffdfefeff6bfffefffffffdf4f",
  "f3fffff38f2fefaf6ffaaffff7ffffffbfffdbffffe2ffffffff5fc7ffcfceefcfceefafeaff3ff79f9fdb",
  "e6ffeeg12/931f5bb3ff7fc67f4effffffa6fffef3dfffd3ff5fff8fcaffffffff6fffefffeedfcf4affff",
  "fff3fffbffffffdfd7d79fffeg19/c76fcfef776eg12/d7ff5fff3f77ffffffff0ff3dfcfceffffffffefe",
  "ef3f77bffffffc6cff6dag10/d20f66ffffffc76f66g10/66f75fffd3ff7fff5g11/2f63ffdfeg14/3bf73",
  "ffffffeeeffeg13/bff73g18/aeff6ffb7fffbffffbff6ff6ffffffff7fe7efefeefbfffbfffffffbff73g",
  "108/9bfddfcfffcf9affefffffff931f47a2ff678f2f67ef6f6faefffff37f7fdfff5ffff747ffffffff0f",
  "4fcfcdffffffffebafeff73f77ffdg23/effeffffffcffffeg15/dg10/dg11/efffefefffffffffeffffeg",
  "32/bdeaffffffffaffaff77fbffffeeff77g10/a7faffffffff3dg11/5ffffbfeaffffff9bbddfcef5cf9g",
  "13/6f6faaff6fffbfdfaffffffeff6fffffff9bg19/d5fcfedcfebffefefeffffbf77ffffffbf7fff7g19/",
  "7fff7ffbffbg13/3f7g11/7g13/7fffffff3f7fbfbbffffbbffb"]

/-- Packed bitset 52 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask52 : Nat := sunMask% [
  "g108/dfffffdg41/bg11/bg47/dffdffffddg71/dffdffdffdfd5g56/ef7g35/7g27/bg25/bg33/bg32/7g",
  "22/dg59/7g12/dg164/bfffffdfffffff7g45/dffdg15/bbg10/eg16/eeg76/dfffffdfdg17/bfffeg11/e",
  "g17/dfffffff5g40/bbg28/bg12/7g16/bg41/bg112/dffdg32/cg44/dfffffdfffff5g51/eg10/bg38/dg",
  "128/dffdg56/dg53/dg23/eeg10/eg61/bfffbg23/bffffffbg10/ag17/bg30/bfffffbfffffbg72/dg23/",
  "9g11/bg39/cfffffff7g35/5fffffdg17/7g83/7fffeg31/d7g26/cfffffef7g15/dfffffffbg11/7fffff",
  "dg16/bg30/bfffffffffdg23/dbffffffdg17/dg16/bbg51/bg11/bg19/7fffeg131/dffdffdg23/eeffff",
  "cg43/dfffcfddg56/cg31/dg15/eg67/7g23/bg11/7dg11/dg14/9bg28/eag28/9bg22/efffffebg11/bg9",
  "5/bfffffbg10/"]

/-- Packed bitset 53 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask53 : Nat := sunMask% [
  "ffbg65/dg11/9g17/bfffffffffdg47/bg66/7g28/dg12/7g31/dffdffdffcffdg11/7fffffffff7g34/ef",
  "7g23/7g11/7g27/bg25/bfffffffffefffffeg50/7g40/bg41/7g11/bdg11/7g39/bbffffbg59/bbdfffbg",
  "103/dg26/bbg54/7g22/3b7fffbbfffffffffdg12/bg12/bffffbg17/7g18/5g28/bg11/bbg28/bg12/7ff",
  "ff7g47/bbg261/dg43/7fffffddg128/dffdg101/7ffffffffeg19/bffffeg10/eg55/bfffffbfffbfffff",
  "f6f7g14/bffffffbg10/ag48/7fffffbfffffbg118/efffffbg23/cfffffaf7fffbg31/5fffffdg17/7fff",
  "9f9fffe7g40/b7g18/9g11/7fffeg59/eg31/bg11/bfffffdg16/bg10/e7ffffdag11/bbg53/3fffffdg16",
  "/bbg28/bg22/bg19/7g11/7fffeg132/bg11/ag10/bbfffffag12/7fffbg31/1fffcfdg17/3fffffdg65/d",
  "g15/eg49/bg17/7g23/bg11/3dg11/5ffffbfffffffff9bfffffeffffbg18/ag52/cfffffebg11/bg11/7g",
  "89/bbfffffffff"]

/-- Packed bitset 54 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask54 : Nat := sunMask% [
  "g224/ddg38/eg32/dfffffdg33/eg17/eg10/ef7fffeeffffff7g11/7g11/7g53/bg30/7g58/dg47/dg11/",
  "7g196/eg11/bg47/bbg42/7g45/bbg15/dfffffdfdg17/bfffffffffdg23/dfffffff5g35/7ffffbg29/ag",
  "12/77fffeg53/bg115/dg27/effffcffffffff7g11/5fffbg25/dfffffffffbg46/dg179/dffdffdfddg35",
  "/7g14/dg44/7ffffffffcg24/effffeeffffef7fffeeg34/eg19/bfffffffffeg35/efffffeeg41/bfffff",
  "bg78/9g23/bg11/bfffffffffeg29/cfffffefffffeg41/eg13/bfffdg35/ceg10/eeg18/dg47/d7g34/77",
  "g22/bg11/7fffffdg16/bf7g28/bfffffffffcg19/dfffdbg41/bbg52/effffff7g23/7g10/bg124/dffdf",
  "ffffffffeg17/eg10/efffffeeg10/dg23/effdg88/dg15/eg67/77g10/77g22/7dg26/dg59/dg20/dffff",
  "fdffeg14/7g93/bfffffbfffffbbfff"]

/-- Packed bitset 55 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask55 : Nat := sunMask% [
  "g216/dffdfffffdf7g69/df7fffdg19/7fffffffefffffeg17/eg10/eg25/6ff6ffffffff6ff7eg49/27fe",
  "ffffffeffffeefeg45/effffefffffffff7g10/ddg17/7f3g51/dg19/bg141/7feffffffffeffeg27/7feg",
  "36/dbbg41/eg23/e7g21/baffafbbfffffffffdfffffdfdg17/bffbfbg36/1ff7g11/bg13/bfffbfbfffff",
  "bg24/7ff7fafffbg61/bbffffbfffbg218/dg33/dg49/cdfeg126/dfddffdfddg19/7g75/7f7ffffffcfff",
  "feg19/effffeeefffefeg26/eg26/bfffffbfffffffffeg22/ag12/eg28/3g25/bfffffbfffbg218/bffbg",
  "19/bfffbffffffeefffeg26/affag12/effffeg26/dg27/efeg29/bg11/dffbffcg16/bfffbffffffffcff",
  "eg13/aaffeffffffcfeg41/effbg19/bbffbfffffffeeffeg13/bfff3g38/6ff6ffffffff7fffffeffffbf",
  "ffbg11/3g218/dg23/effeg38/dg11/efffefeg50/affffffffaffeg29/effffffff7g27/dfffffdg19/6g",
  "11/bfffeg43/edffeg14/7g13/7g26/bffbg41/7fffffffbfffbfbbffffbbffb"]

/-- Packed bitset 56 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask56 : Nat := sunMask% [
  "g224/77f7g23/7g15/7f7fffffffff7ffff77f7g35/7fffffffdfff5fffffdg11/7fffff6g19/dfff4fdff",
  "fcfffffcg11/dg19/dfffdfff7g22/3ffffffff7g15/7fffffff7fff3g29/bfffffbfffff7f7ffffffff8f",
  "fffffffeg11/3g26/5ffbffffffff2g11/6g14/bfffffbff2g136/bfffefffff6fffffffff7fefff7fff9f",
  "ff4fff3fefff7f7g15/dfdfffbfcfdfffdfffffffbb3ffff27f6g23/effffffff67g17/3g25/dfbb9f8fbg",
  "15/9ff5g17/bff3g26/7ffbfffffdff5ff5g11/dg17/dff3ff5fbfbfbg20/77f7g14/77fffff7f7fbfffbf",
  "ff3fbg13/bg27/7g111/5g49/7fbfff4fffffffff3f6g11/dfffdfdfff9fcfbfbf5fbf7f7fdfdfdg11/eg4",
  "5/7feg20/eg16/deffdfffffbffdffdg23/eg11/affeffbf9effffdfffcffeff8fffffffbeffbffcffdf9f",
  "ffcffffffffeffffdfdfdfdddf5fffffdg11/7g15/7g19/dg25/dddg11/7f5g11/7g32/6ffeffaffffffff",
  "6fffffefffff6g14/eg14/7ffbg28/bf7fag21/7fefbfffefffbfffff7fag11/bfffffffbfffbfbfffbg11",
  "/bg20/eg32/cfffffaff8ff8ffffffffcffbffffffff9ffffffffdffag114/1f9fff7fbg13/bfffbg15/7f",
  "afffffff97ff9fdf5ffff31f9fffffffb7g11/cffcf9fbfff937fdf9fbfffd97g34/77fffffffffb7g11/b",
  "g17/cg16/9g30/affeg26/dg11/dg10/beffbffeg16/bbg11/2ff2g13/bfff3g20/afffff7ff3ffffffff6",
  "ff6fffffffb7ffbfffffffbfffafffff7g115/df5fdfffffffdfffdg11/7fffff7g23/7fdf5fdfff5f5g11",
  "/dfffdfdfffffffdfffdfffff7ffb9f9g20/effbg17/bffffffffcff8fffffdffdg11/effbffeg12/bfbff",
  "fffdfffffffd9dfffdg11/bg18/77ffffa7fff94ffffff5ffffcg11/7g10/9fdfffbffffff67g28/2g29/e",
  "ffffff3g17/dffffedfffffbg11/7fffff3fbffdff7g23/7fffffffff7fbfffffffbfffbfff5fffff1ffff",
  "fffffbfffffffdfffbfdfbfbfbfffbbfff"]

/-- Packed bitset 57 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask57 : Nat := sunMask% [
  "g224/77g41/7g16/77g141/dg30/bg24/7g41/bfffffbg16/cg47/7g11/2g11/6g23/2g156/7fffff7fffd",
  "g31/dfffffbg58/eg71/5g17/bg29/7g11/5g35/3ffffffbg22/77g16/77fffff7g261/bg13/dg213/dg43",
  "/7g45/ddg12/7g46/eg59/bg179/cg11/eg11/9g126/dg51/dg12/7dg22/cffffdfffffd7g11/97g35/7ff",
  "fffffffbg12/bg17/cg16/9g107/bg12/2g59/eg11/7g10/bg125/dg59/dfffffff5g27/dg13/9g22/eg29",
  "/cg11/dg17/eg12/bg16/9g42/7fffd5g11/cg11/7g10/9fffffbffffff77g28/6g54/dffffedg17/7g10/",
  "dg36/7g23/3g17/dfffffdg14/"]

/-- Packed bitset 58 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask58 : Nat := sunMask% [
  "g225/7g25/7g17/7g14/77f7g35/7g71/eg62/3ffffffff7g23/7g45/7g10/dffffffffeg11/3g26/5ffbf",
  "fffffff3g26/bfffffbffbg140/eg15/7fefffffffbfff7fff7fffff7g17/dfffffffffdg11/bbg41/67g1",
  "7/7g52/dg17/bffbg26/7ffbffffffff5ff7g32/7ffffbfffbg20/77f7g14/77fffffff7fffffffff7g155",
  "/dg49/7fffff7fffffffff7f6g15/dfffffdfffbfff7fbf7f7fdg61/7g40/eg112/dfdffffddg19/7g15/7",
  "g45/dddg11/7f7g11/7g32/6ffeffaffffffff7g11/eg14/eg14/7ffbg32/ag25/bg15/ag19/bfffffbfff",
  "bg11/bg20/eg41/8ffaffffffffcg11/9g11/ag203/effeg13/9ffffffd7g34/77g22/bg17/cg16/bg33/e",
  "g53/bg32/eff6g17/3g20/afffff7ff3ffffffffeff6ffffffff7g10/bfffafffff7g115/dfdg25/7fffff",
  "7g23/7fff5fffff5f7g25/dfffffffff7fffdg22/effbg26/dg11/dg11/effbffeg29/ddg34/77ffffafff",
  "f95ffffff5ffffcg11/7g10/9fdfffbg36/6g36/7g17/dffffedg17/7fffffffbffdff7g23/7fffffffff7",
  "fffffffffbfffbfff5fffff7g17/dfffbfdfbfbfffffbbfff"]

/-- Packed bitset 59 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask59 : Nat := sunMask% [
  "g225/7g58/77g172/bg36/3g29/bfffffbfffff7g10/9g47/dg11/3g11/7g23/7g166/bfffffff3fffff7g",
  "23/bg15/bbg41/6g71/dg17/bg41/5g35/7ffffffbg22/77g16/7g10/bg215/bg41/bg13/dg59/7g40/eg5",
  "9/eg23/eg10/bg12/eg96/dg11/7g46/efffffag35/eg84/bg269/7g59/7g22/eg12/7fff9fbffff97g45/",
  "bg12/bg17/cg16/dg120/ag16/bg24/ag17/eg11/7g10/bg125/dg61/5fffff5g27/dg12/b9g22/eg29/cg",
  "11/dg17/eg29/9g16/bg18/7g10/9dffffff7ffffcg11/7g10/9fffffbffffff6g29/6g36/3g22/edg17/7",
  "fffffbffffdg54/5fffff3g17/dfffffdg14/"]

/-- Packed bitset 60 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask60 : Nat := sunMask% [
  "g251/7g17/7g14/7ff7g35/7g35/7g29/efffffeg39/7g22/bffffffff7g23/7fff7g41/7f7ffffffffdff",
  "ffffffeg38/5ffbffffffff7g26/bfffffbff7g136/bg21/efffffffbfff6fffffefff7g25/eg13/bb7fff",
  "ff7g34/6g46/bbffbg17/bffdg17/bg29/7ffbffffffff5ff7g32/7ff7g29/7g23/7g25/bg27/7g111/dg5",
  "1/bfffeg11/eg15/dfffffffefbg11/dg15/eg45/7feg20/eg17/eg50/effffffffeffffffffefffffefff",
  "ffffbefffffeffffffffeffffffffeffffffdg25/7g75/7f7g11/7g32/6ffeffaffffffff7g11/6g14/eg1",
  "4/7g33/7feg25/bfffeg11/eg25/bfffbg11/bg20/eg32/efffffaff8g35/eg116/bg49/bfffbg32/effef",
  "bg11/9ffffffdg46/b7g11/bg65/affeg26/dg26/bffeg29/eff6g13/bfff7g20/affffffffbffffffffef",
  "f6ffffffff7g10/bfffafffff7g115/dfdg25/7fffff7g23/7fff5fffff5f7g15/dfffffffffdfffffffff",
  "7ffbdg22/eg29/cffeffffffffdg11/effbffeg29/ddg15/bg18/7fffffaffff94ffffff5ffffcg22/bfff",
  "ffbg36/2g29/effffff7g22/edg17/7fffff7fbffdff7g23/7g19/bfffbfff5fffff5fffffffffbfffffff",
  "dfffbfffbfbg10/"]

/-- Packed bitset 61 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask61 : Nat := sunMask% [
  "g217/bf5fffff5f6fffffdg15/7f1g13/e6ff6fffffffff7f3ff37f3fffffffbd5f9fffdfdffffffff5ff5",
  "fffff7fffffffeeg17/7ff7fffffffeeff6fffffffeefffff5g10/e6ff4fffffffe6ffdg14/7ff7fffffff",
  "ff7g13/effffffff27fefff7f7fffff7ff67feg11/7fff7g25/efffffeffbffffff7g10/dffffffffeg11/",
  "2g17/affffffff5ffbfffff7ff7g26/bff3ffbff7ff7g133/bb7fffff7fffeaff5fffffffeaff6fbfff7ff",
  "fffffff7fefffffffae7ffffcdfcffffffff9ffdfff7fffb97fffff7fffffffdg26/67fbg15/7g22/dffff",
  "baffafb1g14/bffdg17/bffbffffffff7ff5ffffffff3ffffffffbfffff5ff1ff5g11/9g13/bdff9ffffff",
  "fbdg10/efffeffffffff6ff6fffff1ff7ff5ff6ffffe6ff6fbdff9fffff5g13/bdfffffdg10/b9ff1ff7ff",
  "7g111/5g29/7fffffff4fff7fefffff7fbfff5fff5fffff7f6fffffffbfffdfffdfcfffffefbfff5fff7f7",
  "ffdg10/efffefffffffff7f7fff7f7ff7ff7g21/7f7g20/cdfeg20/bfffffdg16/b3g11/2g11/6fffff7g1",
  "0/e0g10/a6fffffcfffffag11/7fffffddffffddf5g17/7ffffffffbff5fff7ffffbffbfbfffbfff7f5g29",
  "/bfb9ffffff7f7g11/7g14/7ff3fffff3fe6ff3ff6ffafeaffbfffff3fffffffefff6g14/effeg11/3ff7f",
  "f7g11/eg15/7fafff7g11/7fffefffffbfff7fffffbfefff2fffffffef7fffffffefbfffbfbfff3fff7f7f",
  "fdffbffcg17/effffffffdg11/bffffffffdff9fffffbff8ffag14/cfffffbffffffffdg116/bffbg19/bf",
  "ffbfffffffefffeg13/bfffbfffffffeaffag14/effeffeffefbbg10/bf7fbffdffdfffffcg19/e6g29/bg",
  "10/bdff9ffcffcffffffff5ffdfff7g10/effeg14/affeffffffffeg17/dg23/effbffeffeg26/eff6g13/",
  "bfff3g20/2fffff7ff3fffff7ff6ff6ffffffff7fffffeffffbfffafffff7g117/dfffffffffefffcfffff",
  "ffefff6fffffdff6ff7g17/5fff5fdfff5f4ffffffff6ffdffedfcg11/dff7ff7ffdg23/eg29/dg11/ddg1",
  "0/efffffeffeg27/dfdfefffcfffffffafffafff7f9ff2ff9ff77fffe2ffafb7ff9fff5fffeedfcfffffff",
  "afffbfffffffbfffefbg12/bffbfffffcfffffdffffffff6ffeffffffffbffffffffag11/9fff5f9g15/5f",
  "dffedfcg14/77g10/dff7g21/7f7fffff3g13/bfff3fff5f7fff5fffffffffbf7fffffdfffbfffbfb9ffff",
  "fffff"]

/-- Packed bitset 62 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask62 : Nat := sunMask% [
  "g219/7fffff7g25/7g13/efff6fffffffff7g37/7fffff7g49/eg21/6g39/7g22/affefffff7g23/7fff7g",
  "25/efffffefffffffff7g10/dg20/bg26/dffbffffffff7g26/bfffffbg163/efffffffff7fffffffff7g1",
  "7/dfeg19/bb7g40/67fbg15/7g27/bbffafbg18/dg17/bffbg29/bffffffff5ff7g37/bg11/eg21/3fffff",
  "fff7ffffefff7g53/7g111/5g37/efff7fefffff7fbfff7fffffffff7f6g15/dfefffffefbfff7fff7f7g6",
  "3/7g22/effeg129/dffffddf7g33/7g59/7f7g11/7g17/bfffffffeffffff6ffafefffbfffff3g11/6g14/",
  "effeg11/3g35/ag19/efffffbg15/ag19/bfffffbfffbg11/bg20/eg32/bffffffff8ffag20/bg128/bg23",
  "/bfffffffefffeg13/bfffbffffffffaffag37/bf7ffffdg59/bg17/cg18/7g28/affeg26/dg23/effbffe",
  "g29/eff6g17/bg29/bffffffff6ff6ffffffff7g10/bfffbfffff7g248/eg41/dg11/efffffeg34/eg15/a",
  "g11/bff77fffefffffb7ffffffdffffeffeg19/bfffefbg36/eg36/5g17/dffffedg17/7g13/7g23/7ffff",
  "fbg13/bfffbfff7fffff7g21/bfffbfbg10/"]

/-- Packed bitset 63 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask63 : Nat := sunMask% [
  "g219/dfffffdg77/dg10/5ff7fffff7g71/6g29/7fffffffff7g22/27feg14/eg50/efffffffff7g10/dg2",
  "0/3g65/bfffffbg141/7g10/eg14/7g15/7g35/7ffff97fffff7g34/67g40/dfffffaffaff1g17/dg17/bf",
  "fbg41/7g11/bg14/dffbg35/7fffffbg17/7g44/bg158/eg29/eg23/eg11/7g86/ddg28/dg17/7g53/7fff",
  "ffdg17/7g11/ddg19/7ffffffffbffffff7fffffffbg51/7f7g11/7g14/7ff7fffffbffeffbff6ffffffff",
  "bg17/6g29/3fffff7g29/ag41/3g23/bfffff3g11/bffeg83/bg125/bffbg23/bg11/eg29/ag44/dg29/eg",
  "41/dfffffdg11/dg17/effeg14/affeffffffffeg41/effbg32/effeg17/3g41/6ffffffff7g20/7g224/d",
  "g23/eg42/dg10/eg56/affffffffafffff77fffffffbg15/dfeg38/bg35/bg48/dg16/77g13/7g29/bg39/",
  "7g13/bffbfffffffff"]

/-- Packed bitset 64 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask64 : Nat := sunMask% [
  "g225/7g25/7g17/6fffffffff7g37/7fffff7g71/6g39/7g22/37fffff7f7g23/7fff7g41/7g10/dg20/bg",
  "26/5ffbg35/bfffffbff7g200/eg20/b7fffff7g34/6ffbg44/bffbg17/bffdg17/bffbg29/bg11/7g65/7",
  "fffffbg17/7fffffbg159/dg67/eg15/dfefffffeg75/7g22/cdfeg44/7g23/efffff7g23/6fffffefffff",
  "eg11/7ffffffdffffddf7g17/7g75/7f7g11/7g14/7ff3g14/6ffaffaffbfffff3g11/6g14/effeg11/3g3",
  "3/7fag41/eg17/efffffbfffff3g11/bg20/eg29/dffbfffffbg20/cg134/bg53/bg11/eg39/7ffffdg77/",
  "cg18/7g28/affeg26/dg29/effeg26/eff6g17/3g20/ag20/6g23/afffff7g248/eg29/dg23/efffffeffe",
  "g27/dg23/7g10/7fffffafffff7ffffff5g70/6g36/5g22/edg17/7g10/dff7g21/7f7g23/3fff5fffff5g",
  "17/dfffffffbg12/"]

/-- Packed bitset 65 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask65 : Nat := sunMask% [
  "g225/7g25/bg14/7g128/6g39/7g101/7g19/eg29/eg47/bff7ffbg164/bg50/dffffffffb7fffff7fffff",
  "ffdg26/6ffbg50/7g14/bg65/5g29/dffffffffdg32/bg17/7g26/dfffffdg200/eg17/dfffffeg29/eg68",
  "/ddg112/bg11/7g12/dg40/bffbg51/7f7g11/7g32/6ffaffbffbg17/6g29/3fffff7g11/eg83/bg17/bg4",
  "1/bg170/bffbg65/eg41/bg11/cg62/dfffffdg11/dffdg164/3g20/6g29/7g224/dg66/dg10/eg36/dg34",
  "/7fffff3g59/bffffffffeg75/dfdg14/77g13/7g69/7g13/bg12/"]

/-- Packed bitset 66 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask66 : Nat := sunMask% [
  "262f3f575f7faaefbf4f0f1ffffffffbffbf371f1ff20fff02af9g13/8f5f9f8e8f9f060f1f0f0f5ffffff",
  "f531f1f931f1f32273b66e676abaefbaffebb226736fbaeba26ff3262273f222fb2g12/af6732262e3f222",
  "632ffffff2266326f7676bbbfbf021538464c54g12/131711faac9817151113351f022f98g12/8f64309e9",
  "c9f0204100f0c700f24f2475654f757f702ffb1d64f5f8acf981f6f11135f11faffbf06cf100a4fff0f6ff",
  "0g14/4f10175f1f025ff00f4f50caff9a4f4f11935f132f27326e667eaaaeba2f36fbfa26f2faeeba6ee77",
  "66e667f2a2fb2g18/2e263f3bb7336f2e722af6326bf636ff7777465d74dfdddd8a9cf80f14158214f0fbb",
  "d990615f002141f467fd4g12/8f551086945f42141f0f1c50f2341f733632b33773fefffffeddfcffdcdff",
  "f9c99fb9c99fbbd99fe9dd8fe9c9ffabf98g14/dc98fe9c9fffffffff9cdffabcbffbfe98ff9f9ff74570g",
  "14/0411f7f418ffac9ff70512fffffff73ff0g14/4418f78c1fff9cd8ff0c50f72c5fffaed8f7f71342053",
  "44744549b9dd90f063f222672faacf80f0ff002441f222fbg13/cf44f40e049fceccdc0f8c580225125317",
  "11d757f71b1f335f5f7f9bffdb1f1f111f1f13fbbf995f5f553b1f1f1b7f91g12/9f5f791f1f1f1b1ff97f",
  "7f7fbb3ff35b9f199bff1ff20f3fffffffaaeffa0f0f9f020f11faaf984f0f10124f1f222fb2g18/371f1f",
  "9b9f9f0f0f70133f1f438f18931f1b82053ff64f5f9b9d9fcf141f86441ffafc9f86051fc6c45fff3f9g13",
  "/9f441f86061f82041fcf0c5fc664dfcb8f1f9b171f564f74ffcfdc8a8f980f0f19f20f10faaf9846ff541",
  "20f9g19/8f4f10171f1f030f109f8fd80f3f12430f10971f534647f66666f6cecfdeefeeff6e44d6fffddf",
  "5755d74f55ffc66fdeg18/4644df4644d6ff4cde5664f64ff6d6dfdfdfffffff47545d9b9c9f0f14994314",
  "18fbbcbc475d5c03341f47ffdcg12/8f55180f141f03141a0f1c5c8f341f4f561cb3373bffffff766677ba",
  "aefbffffff160651ffffff564d555644ff9aaf99g12/9f44191e0c1f1204111f0c71g12/9f1713f22fb246",
  "44d69f9d990f0491230590fafd98571591020fdf122ff0g12/8f54940604df06f4f02f0ed4022492430790",
  "931793030f304656548a8e980f06f10f1610faae98ffffff02061f02af9g13/df57118f461f22061ffffff",
  "f1636f363f632bbbfbbg109/23f3246545faabeba0f1511421c90fbbf99061f1002149f023f90g12/8f541",
  "006341f82141f1f1e50ffffff6336329337f3820f30ffffff9f9f999f5f11d30f10ffffff861f10cfcf5f8",
  "22f90g12/cfcf98865f5fc66f548f0f52ce6f56ffffff9f1f13ba8db8ffddddbafc98af8cb9aa8c98faffb",
  "8eecddffffffffbaf98g12/afcc9cae8c9fbb9d99afccd8afac9fffdfdfbb9f9b8aadb9f644548a8c994f4",
  "455131511faac98464d5446445g19/8f44f006041f0204100f0c540224134ff610bb9f9b024d34664cf4ff",
  "ffff0f0c11034c11fbac9c0f0d1f020c1ff22f90g12/8f4c10070c1ff65f5c0f2c5fffffffdf1f11971f13",
  "ffff32ff6f76ffffffff2f33ff2f32ffeffeff2fb3ff3f3fffefbag14/ef32ffafbfff2f32ffaf72ffff76",
  "ff3f3fffff339b9ff957ff558acfd80fff1f02ff90faaff8070f11020f1f022f90g12/8fcf10268f1f830f",
  "9f4f5f54f22f12430f10931f13464ff7f744f7ffffff4f44ff4744f6feecfeffffff4645fffe6ff6g12/ef",
  "dcfef755ff46f4ff6f6ef64664ff4766f6f777ff6667f44664df8bac980f2491822590ffecdc0e25900224",
  "ff022f98g12/8f649c2e249f1224920f6cd002249fc3af9093bf9f220530666454bbff992f0413e6f676fa",
  "aefaf60f1022041ff66fd4g12/af441f26041fffffff2f8c50aafc9af31f11b33733ffffffff66f6faaeba",
  "ff26f3f226bffeeefff727b2fffffffeaffag14/eebaf62fbff6f6b2ff2ef2fbfebaf326b2f337b3"]

/-- Packed bitset 67 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask67 : Nat := sunMask% [
  "222f3f575f5faaafbf0f0f1ffffffffaffbf171f1ff20fff022f9g13/8f4f1f8e8f9f020f1f0f0f5ffffff",
  "f531f1f931f1f222732666676aaaebbaffebb222632faaeba26ff3222263f222fb2g12/af663226263f222",
  "632ffffff222632676676bbbfbb020530464454g12/131511faac9817151113151f022f90g12/8f44108e8",
  "c9f0204100f0c500f24f2474654d757f702ff30464f5f8acf980f4f11135f11faffbf064f10024fff0f6ff",
  "0g14/4f10175f1f024ff00f4f508aff9a4f4f11935f132f27326e6676aaaeba2f26f3fa26f2faaeba6e677",
  "66e667f2a2fb2g18/2e263f3b37332f2e722af6326bf632ff7777465574dfdddd8a9cf80f14110214f0fbb",
  "d990615f002141f467fd4g12/8f541006141f02141f0f1c50f2341f633632b33733fefffffedcfcff9c9ff",
  "f9c99fa9c99fbbd99fe9d98fa9c9ffabf98g14/dc98fe9c9fffffffff9cdffabc9ffbfe98ff9f9bf70530g",
  "14/0411f7f410ffac9ff70510fffffff72ff0g14/4410f7041fff8c98ff0c50f7241fff8e98f7f71302053",
  "04644549b9d990f041f222632faacf80f0ff002041f222fbg13/cf44f406041fceccdc0f0c500224125317",
  "11d757f71b1f315f5f5f9bff991f1f111f1f11fbbf995f5f551b1f1f1b3f91g12/9f5f111f1f1f1b1ff17f",
  "7f7f3b3ff35b1f119bff1ff20f3fffffffaaaffa0f0f1f020f11faaf980f0f10020f1f222fb2g18/171f1f",
  "9b9f9f0f0f50133f1f430f10931f1382053ff64f5f9b9d9f8f041f82041ffafc9f86051fc6445fff3f9g13",
  "/8f441f86041f82041f8f0c5fc6645fc30f1f93171f464f74fecfdc8a8f980f0f11f20f10faaf9846ff540",
  "20f1g19/8f4f10171f1f020f108f8fd80f2f12430f10931f134645f66666f6cecfdeefeeff4644d6fffddf",
  "5755d74f44ff466fd6g18/4644df4644d6ff4cd64664f64ff6d6dfdfdfffffff47545d8b9c9f0f14190314",
  "18fbbc9847555c03141f477fdcg12/8f541807141f0314180f1c580f341f4f1618b3373bffffff766677ba",
  "aefbffffff120411ffffff5645555644ff9aaf99g12/9f441116041f1204111f0c51g12/9f1713f22fb246",
  "44d49f9d990f0491020490fafc98171591020f9f022ff0g12/8f449006049f02f4f00f0cd0022492430690",
  "931793020f304646548a8e980f06f10f0610faae98ffffff02061f022f9g13/9f571106061f02061ffffff",
  "f0226f363f632bbbfbbg109/23f3246545faabeba0f1411021410fbbd99061f1002141f023f90g12/8f541",
  "006141f02141f0f1c50ffffff6336329317f3820f30ffffff9f9f999f1f11820f10ffffff860f10cf4f5f8",
  "22f90g12/8fcf98860f1fc64f548f0f50c66f56ffffff931f13aa8db8ffddddaafc98af8c99aa8c98faff9",
  "8eecddffffffffaaf98g12/afcc98ae8c9fbb9d99af8cd8afac9fffdfddbb9f9b8a8db8f644548a8c994f4",
  "455131511faac9846455446445g19/8f44f006041f0204100f0c500224134ff6109b9f9b020d30464cf4ff",
  "ffff0f0c11020c11faac980f0d1f020c1ff22f90g12/8f4c10060c1ff64f540f0c5fffffff5f1f11931f13",
  "ffff32ff6f76ffffffff2f33ff2f32ffeffeff2f33ff3f3fffafbag14/6f32ff2f3fff2f32ff2f72ffff76",
  "ff3f3fffff339b9fb957ff558a8f980fff1f02ff10faaff8060f11020f1f022f90g12/8f4f10060f1f020f",
  "1f4f4f54f22f12430f10931f13464ff7f644f7ffffff4f44ff4644f6feecfeffffff4644fff66ff6g12/cf",
  "ccfef755ff46f4ff6f6ef64664ff4746f6f757ff4665f44664df8aac980f2491022490feecdc0625900224",
  "ff022f90g12/8f649006249f0224900f2cd002249f432f90933f9f220530664454bb9d992f041166f676fa",
  "aefaf60f1022041ff66fd4g12/af441f26041fffffff2f0c50aafc9af31f11b33733ffffffff66f6faaeba",
  "ff26f3f226bffeeefff627b2fffffffaafbag14/eebaf62fbff2f6b2ff2ef2fafebaf326b2f337b3"]

/-- Packed bitset 68 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask68 : Nat := sunMask% [
  "f7bf3ff7ff7ffeffbfffff5g11/bff79f1ffecg23/df9ffeffdfff8f9fffefdfffffffffbfbg10/77fffef",
  "feg14/effeffeffbffff7fffefbfbg19/e732ffff7fffff33ffffffffef32fffffeffffbfffffffe7fffeg",
  "19/aadf99f9d99bbffffa6ffbg19/deffdffffd99ffffffcfa5faeffffefff7ffd7fff7f7ff7f9bff9fdff",
  "fff93df1dfbffbfafef368bdfffag19/cfffd7ff5fffdff4cfffdcffffffefeg11/b7f3fff77fffbfbffff",
  "fffffaffaffffbbefe776efefffafffbg19/efefffffff33ffffffeff732efffbeg18/9f9ffffffdff979f",
  "f9ffbdbd97b5ff9effbg21/d7bfc7ffffff9dbffffffff7f7bfffffbbg13/effffffdfdffffddffb9fbffb",
  "bfbbff9dd8fedf9fffffbg15/dfdffeffdg10/ddffbbdbffbffbfffbfbfffd5f7g15/7f7ffffdcffad9fff",
  "c5f6g26/e7baffefdffffdd9ffffffffaddfffefffffffffd7d7f7f7f7f79b9fdfdffffff7fffffffdffff",
  "ffffdfdfdg21/d7ffdfffffffdddfffddffd3b593fbbffff7f7ff9fffffffff7f9bffdfdfff55ff9fdbfbf",
  "ffdffffffbbffdfbg19/dff9dfffdfff9ff9g13/bbffbfbff7ff39f3fffffffbaffffdfffdf9aff59faef9",
  "9dfcf549acf9g33/9f9fffeffefffffffbafbef3bf3b9bfdbffeefff9b9f9fcffddffffffffafdbfae8d9f",
  "ceffdfffffbg17/9ffeefffff8d9fcfcddfcfffdfebafbg116/7f7f7f7f7f7g21/dffdfd7f7dg30/7g12/d",
  "dg26/e7f7ff9b9f9fcff5fff39f9fffbdffcfdddf9fff9fe7g18/d79fcfffdfff9d9fdfdddffff5dfefffb",
  "fffb7bfffffffffeff7feg10/968fd9g12/dfcg23/df99dfefdfffeff7ffeg17/b7f3ffffffefeffe9f9f9",
  "fffffffff9f9ffffdfddf9d9d8fcfdg23/bfefefdfffffffefefffffffffefbffeg223/3ff3fe6f77fbaff",
  "ffcfffddf2df98fbff99c6df148adf9fa6ffbg17/10f7ff5fffdd1fdfdfdcffffffebffbaf3f7f3939ff3f",
  "fffffff9f9fdffff5d39f99ffffff879f90ffffffa7g18/cf98c7ffdffffff5cfcfdeg16/b7bbbffbfffff",
  "fbaff9feffffdg12/efcfdg27/dfbdfeefffff9ff9efcfdfefeg10/bbfbb9bbfbff6ef769abfffcffff793",
  "bf1dffffffc6ef54ceffdg24/9c7ff5fffaf32cfeffff7af13fffffffbbfbff7dd77g18/d3ff39fbbd9dg1",
  "3/6ffbg15/cff0d7ff5fffdfdccfeddfffffffffbfbbf7bf33ffffb3ffef76g14/afbeffefffffbfb3ffff",
  "bfffffbg15/ef3fffefffffaf32fffffeffff76ffbfbfffff73fb9ffbffff7ffadg10/2ffb8faaff9f7cff",
  "1ffcffffeffbg15/df35feef7fff8fbfffdffcfbbf33fbafbaffbf33dfdfffffefffffffffcffdffffeffe",
  "g12/dfdg23/dg12/dffefeffecfedffeffffeg20/bfbffffdfdffaffaffedfdffa7beg27/7fcffffffffad",
  "fafffffffff5ffffafbeffffffb3f53fe6f77ebfff9g11/7efaffffffff99aaff9ff6g19/75fe6g10/effd",
  "dfebffbffbfffbf3f73bg11/7fffffffff7fff3bg11/bffbg29/bg11/7g13/bbffffbfffb"]

/-- Packed bitset 69 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask69 : Nat := sunMask% [
  "fffffff7fffffeg105/eg59/6g11/7g17/eg54/eeg33/dffffffcffdfeeffffeg13/7ffffdg28/eefffffe",
  "g34/5g12/eg47/effffeeg47/eff7feeg104/7g21/eg17/bfffffbfffffffffeg51/dg55/eg27/7feg11/d",
  "fffffffffdg14/dg11/dg12/7g43/7g17/dfff3f7fffffffff7f7ffdg30/bfffdg35/dg11/dg25/bg29/bf",
  "ffffffffebg46/eg11/effffff9ffdfffeg23/afffffeffffeg41/efffffdfffffeg126/7f7g77/dg153/7",
  "g45/dg33/7f7ffffffeffffedg22/dffffffeg53/effffeg228/effffffeg21/deeffffafffffag22/4g17",
  "/cg13/3fff7dbg34/effffeffffffa7g21/cg12/effffeg17/7g13/eg22/eg34/dg11/dg19/bffffdbffff",
  "f6fff6deg57/dg11/6g19/bg29/bg45/eg11/eeg22/7g109/bg11/eg11/3fffffafffdg13/eg21/5g17/dg",
  "17/7dg95/effffeg41/dfffffeg27/7fcg11/efffffffff5fffffffeffffffbfffffe6g34/affffffeg34/",
  "efffffebg11/3g15/7g71/7g19/bffff"]

/-- Packed bitset 70 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask70 : Nat := sunMask% [
  "f7fffff7fffffeg59/eg148/effffeg30/bbffffbg60/7fff7f7g23/bfffffffffefbg29/7fffffffff5g1",
  "57/7fffffffffdfffffffeg47/7f7g21/eg33/eg31/eg19/dg19/7g63/7g13/dg27/7f7f7f7g59/7g21/7f",
  "5f7fffffff7f7g33/bfffdg35/dg37/7g29/bg10/bbg45/eg25/eg23/afffffeffffeg30/eg10/efffffef",
  "ffffeg126/7f7g63/7g41/7f7g15/3g43/7g23/5g11/7g15/eg10/bg80/7ffffffffeffffeg23/dffffffe",
  "g29/eg11/eg240/7fffff7f7g15/3g16/bbg27/7g31/3f7f7g25/7g15/eg30/e7fffffffff7effffeg17/7",
  "g13/eg57/dfeg29/bg75/dg31/bfffffffdf7g19/3fffffbfffdg35/df7fffffffffeeg22/7g83/7fffffe",
  "fffff6g37/3fffffffffdg35/5g17/dg17/7g90/efffffeg46/dg33/7fdg11/efffffffff7g20/e6g34/ab",
  "g28/e6g10/efffffebg11/bg29/3g57/7g19/bffff"]

/-- Packed bitset 71 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask71 : Nat := sunMask% [
  "g222/e7fffeg23/bg45/dfbffffffefaffaeffffefffffff7fff7f7g30/effeeg25/eg11/dff4eg11/efeg",
  "143/bffbffffffffbdg40/bdg51/bbffffbfffbffbdf8g45/dfffbbg18/7f7g32/cdg29/7g28/eg11/d7ff",
  "f7f7g58/d7g16/dg18/7ffbg30/bg10/bfffffbg19/dff9ffffffff9ff9g19/bfffff3bg21/bbfffbfbfff",
  "bffffffbg37/bffffffffeg11/efffffffbg29/bffffffag41/cfffefefffffffffeg120/7f7f7f7f7f7g2",
  "6/dg47/ddg139/7g13/7g78/b7f3ffffffeg31/dffdafeg39/efefffffffffeffffeg332/bff3g19/3fffb",
  "ffffffafbffag26/effbg12/efeffeg18/bfbffbg30/efcg32/dffffffff9ff9ffcfffefeg14/bffffffff",
  "effeg12/bbbfffffffffefeg41/affag19/bbffffffff7g19/bfffbg38/eff7g11/eefeg20/3g218/dg23/",
  "effeg38/dg15/efeffeefefffeffffeg32/bffaffffffffag32/dffffffffbg28/7fffff7g21/efbffffff",
  "fff9g45/dfffbg13/7fbg11/7g26/bffbg29/bg11/7g19/bfffb"]

/-- Packed bitset 72 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask72 : Nat := sunMask% [
  "g222/effffeg21/dg56/effffeg13/7fff7f7g17/7g15/eg31/7fffffffff5fffffdg138/bg59/eg56/dg1",
  "9/eg71/7g17/7g59/dg27/7f7fffffffbg55/7g35/7g14/bbfffffffffdfffffffbfffdffffffbfffffbg2",
  "2/dg11/dg25/3g10/bbg10/bbfffffbfffdffffffbg46/eg13/bfffffbg10/bbg17/bg58/efffffeg120/7",
  "f7f7f7f7g23/dg39/7g13/dg29/7g11/5fff3fffffffdffffffffbg29/eg23/effffffff7g27/7g88/efff",
  "ffbg20/dfdffffffag41/eg246/7f7ffbbg17/bg10/bfffffbg24/7g29/bf7g25/7f3g15/eg30/e7g10/ef",
  "fffeg30/bg10/dg47/dg18/eg24/7ffffbbg10/b3g57/7g27/df7g27/dfdg35/dg11/eeffdg19/7g83/6ff",
  "fffefffffeg13/bg11/bg11/3fffffbg57/efbg100/effffeefffffeg32/dfdfffffffffdfdg33/7fdg43/",
  "7g61/7fff7g13/dfffbg13/7g85/7g19/bffff"]

/-- Packed bitset 73 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask73 : Nat := sunMask% [
  "7fffff77ffffebffff6g18/7g34/eeg10/6g12/7g124/eefefeg13/bfffffffcfefffffffbg37/dg31/5f7",
  "g15/dfbfffffbfffffffffefbg29/7fffffffff5fffff5fbg127/dffffffffebfcff7ffffffbfffffbfdff",
  "f6fffffaffff7g23/eeg17/3f6ff7g26/dg25/eg29/dfeg39/5g17/5g47/dg11/cfffff7g18/7ff5f7f7f7",
  "fffbfdfffffffffbg43/7f77ffffffffdff7g18/7f7ff7fffff7g16/dg11/dg12/7g22/dg11/dg11/77g24",
  "/ag11/afffffafffcfffffffag28/77g15/e73ffff7ffffff7g17/bffffeffffffefffffafefffeffffeg2",
  "9/eeg10/efffffeffeffeffffffbg112/7ff7f777f7g23/dg39/7fffffffdf7ffffff77fff7g19/7f7g13/",
  "dfbfffffffcfcf7fffeg29/deffffffff4feg12/eff7fff3f7ffffffff7ff6fffefefffffffffeg55/6ff7",
  "g32/efefffdg17/dfdffffffeg29/effffffffcffefffffeffefeg234/77f7fffbg17/bg11/bffff7g24/7",
  "fffffff5g14/77f7g45/7g34/e7g10/eg28/dg12/eg52/dg18/eg20/dfff7f7fffffdff7g14/dfdf7g33/d",
  "fffffffff5f57ffff5f7fff77g11/7ffdf5g19/bfffffbfdfdg35/d67fffffffffc6g18/7fff7g35/eg35/",
  "7g11/6fffff6fffff6g17/dg19/bfffffffffcg35/5g17/4f3fff6f7fffffbfff77ffff7f7g25/cfeg37/7",
  "fffffffcffffffffeffeff6ffffff7f7ff7ff7f5ffffffeffeff6ffff5fffffffffcfcg33/7fdeffffffff",
  "cf6fffff56ff6ffeg11/7ffdffe6f6ffffffff6ffff7g18/eag25/7ff6eg10/6fffffebg11/bf7f7ffffff",
  "fff6g15/afffffefefff7g35/6fffffffff7g15/efff3fff7"]

/-- Packed bitset 74 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask74 : Nat := sunMask% [
  "fffffff7fffffbg58/eeg10/eg140/efeg101/5f7g15/dfbfffffbfffffffffefbg29/7fffffffffdg135/",
  "dg11/cg21/efffffeg28/eeg17/7f6g55/eg31/eg39/5g17/7g59/cg27/5f7fff7fffbfdfffffffffbg43/",
  "7g33/7f7g25/dg11/dg97/afffffag11/ag29/7g65/afefffeffffeg29/eeg10/efffffefffffeg126/7f7",
  "g63/7g41/7f7g15/bg79/7g11/6fffeg103/efeg23/dffffffeg29/eg11/efffffeffefeg235/7f7fffbg2",
  "9/bg136/e7g10/eg242/df5g19/bfffffbfffdg47/eeg22/7g83/efffffefffff6g17/dg19/bfffffffffd",
  "g35/7g17/efbfff7g102/effeffeg26/efffffffdfffffffffeg35/7g23/eg17/dffe6g35/bg25/7ffeg11",
  "/efffffebg13/7g11/6g15/afffffeg71/3fff7"]

/-- Packed bitset 75 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask75 : Nat := sunMask% [
  "g12/ebg70/eg140/efeg21/efeg77/7f7g15/dfffffffbfffffffffefbg29/7g15/7g138/ebfcg15/bffff",
  "fefffffbg28/eeg17/3f6g55/eg31/eg57/5g65/7g23/7fff7fffbfdg55/7g31/7f7g25/dg11/dg59/7g55",
  "/bg47/bg47/afefffeg35/eg149/7f7g63/7g57/dg79/3g13/6fffeg103/eg25/dg36/eg11/efffffeffef",
  "eg408/e7g10/eg140/7g25/dg77/7g25/bg40/eg11/eg18/7fff7g35/eg35/7g17/6fffff6g47/eg35/7g1",
  "7/6fbfff6g45/efeg57/effeg16/7fffffffffefffffff5fffffffffefeg53/7fffeg21/7g15/7g19/bg25",
  "/7g33/bf7f7fffffffffeg21/eg67/efff3fff7"]

/-- Packed bitset 76 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask76 : Nat := sunMask% [
  "fffffff7fffffbg208/effefeg21/cfffffffffbg69/5f7g15/dfffffffbfffffffffefbg29/7fffffffff",
  "5fffffdg141/dg17/dg38/eg20/6g29/dg25/eg71/5g17/5g59/cg27/5f7fffffffbfdg53/7g33/7f7g25/",
  "dg11/dg35/dg11/dg37/bg17/bfffdfffffffbg45/eg13/7g35/bfeg56/efffffeg122/7f7f7f7g23/dg39",
  "/7g17/7fff7g21/7g62/eg23/effffffff7g11/7g107/efffffdg17/dfdg36/eg258/7f7fffbg17/bg11/b",
  "g29/7g106/e7g10/eg28/dg65/dg18/eg24/7f7g61/dg11/7fffffff7fff7g15/df7g27/dfdg47/ceg22/7",
  "g83/6g11/6g101/efbg11/bg94/efffffeg34/dfffffffffdfdg33/7fdg21/7g17/dfff7g35/bg25/7g21/",
  "bg13/7g11/6g23/eg49/7g19/bffff"]

/-- Packed bitset 77 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask77 : Nat := sunMask% [
  "7g12/bffff7g65/eg138/efffeg101/5f7g15/dfffffffbfffffffffefbg29/7fffffffff7g147/dff7g14",
  "/dg38/eg20/eg29/dg25/eg71/5g77/cg27/dfffffffffbfdg115/dg11/dg47/dg49/eg17/bg29/7g15/eg",
  "13/7g29/efffffafefffeg35/eg29/bg118/77f7g23/dg39/7g16/7ffff7g126/7ff6fffeg11/eg91/efff",
  "ffdg17/dfdg36/eg257/77fffffbg17/bg11/bffff7g32/5g14/77f7g80/e7g10/eg28/dg109/7f7g71/7f",
  "dfffffff7fff7g12/7ffdf7g27/dg38/eg10/eeg22/7g83/6g11/6g101/efbg16/7ffff7f7g25/cg39/7ff",
  "fffffcffffffffefffff6ffffff7f7ff7ffff7g12/7ffff5g59/7ffffff6fffffeg14/dfff7g35/bg25/7g",
  "35/7g11/eg15/efffffefeg49/7g15/efffbffff"]

/-- Packed bitset 78 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask78 : Nat := sunMask% [
  "g219/dffeffdf6g20/edf9g14/7g24/dg14/efaffaeffff4fffff7fffff7ffeffffffffcffefffff5ffdff",
  "ffffffeffeg26/6fffff5fffff5ff4g12/ef6ff7g126/bf9ffaefdfffbf5ffaffffffeffdfefffdg20/aff",
  "dfbffffffffbdfffffdg10/7ff6ff37f3fffffffffdg10/dfffffdfffffbdf9ffbdf8ffddffffbg24/dg11",
  "/dffffbffffffffeffbffffffff7g14/eff5ffffffffafffff8g11/bg23/dffffffffdffdffdffefffffef",
  "fcffffffff95ffeff5ffbf9ff9g26/4dffff7g15/ef65f7ffcdffffcdfcffdg11/5ff5ff77ffbffffbffff",
  "ffbffffbfffff5bf9ffbffffffffdffdg24/bf7ff9ffffffbf1ff9g14/dffdffffffffdfffffffffbfeffa",
  "ffcfffbfcff9ffaff9ffcffdffcg33/bf9fffffdffdffffffffcfffffbffbffbfffffffffbfffffefdg12/",
  "dffffadfffffdg20/bffdffffefffbf8fffffddffefefffefcfffffbffffffff7fffffefffff9fffffdfff",
  "ff8ffffffeffffcg24/affff9ffffffbffff0fffffdfffffag11/3ff57f7fff7f7ffeffeefefffff5ffeff",
  "fdffffdg35/5dg10/ddffffefffeffff6g15/5ffffdfffef5fffff1fffffbdg11/dg20/ef7ffffff5ffff9",
  "dffffddffffbfffef5fffff37g13/7g14/dffdffffffffddffffddffbfbg23/ddg28/b7f3ffffffeffff7b",
  "f9ff9ef6ff7ff5ffdfffff9ff9ff9ff4fffbfbg15/effff7ff5g11/dffdffffffef4ff6fffff7g225/7g10",
  "/5fffffdff9ffffffbf9fffff7fffbf3g17/7ff9ff75ffff15ffffdffdffffffff7fffff37fbffbffbg17/",
  "7fffffbffffffffbffag26/effbg32/bffbff9ffbg11/8ffcffdg12/efcg32/dffdfffff9ff9ffffffefaf",
  "ffffdffffffffbffffffffeffeffffffefefffbfbfffffffffefeg39/bfaffaffffffffbffbeffffeffbff",
  "bff7ff7efedg14/bffff9g20/3g15/ef6ff7g11/efffdg10/7ff5ff3ff3fffff3ffeff7ffffffff6ff7fff",
  "fffffeffffffffbff7g29/efffffaff2g11/eff7ffffffff3g110/dff7g12/efcfffffcg17/ddg20/effdf",
  "fffd5fffff5ffffffffefefffeffff6fff7ffff77ffffffffbfaff8ef6ffdff6ff8fffdfdafafffff6dffb",
  "f3g15/afeffffff5ffbf37fbffffffefbfffeg13/3fffffeffeffffffff6ffffffffeffafffffbff9fffff",
  "fff7g17/75ffff65g11/dfdg14/37fbg11/7g11/7g17/bg29/bfffffffff7f7g20/bffb"]

/-- Packed bitset 79 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask79 : Nat := sunMask% [
  "g219/dfffffdf6g21/df9g56/affafffff4fffff7fffff7g32/effeg26/eg11/dg17/eff7g128/dg14/bff",
  "fffffffdg41/dfffffdg29/dg25/bffbdf8g45/dffffbg20/7g32/cg53/efffffeg12/7fffff7g76/dg11/",
  "dff5fff7g82/9g17/dg11/dg11/eg11/effbfffff9ffdffdffeg35/9fffffdg11/cg47/ag41/cg11/effff",
  "fcg14/7g35/dg29/dg17/dg17/7fff7f7ffffffffeg14/efffdffffdg47/ddg46/bg53/bfffffdfffffbg1",
  "20/7f7g14/dg23/dfffffeg56/eg332/bffbg23/bffffffffbffag26/effbg38/bffbg32/cg32/dfffffff",
  "f9g17/dg17/effeg14/bg11/eg41/ag32/7g23/bg41/7g29/7fffff7fffffbffeg86/eg122/dg23/eg42/d",
  "g22/effffffffeg20/eg14/afffdfdffag41/b7g37/eg17/eg57/dfdg15/7g13/7g29/bg29/bfffffffff7",
  "g26/"]

/-- Packed bitset 80 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask80 : Nat := sunMask% [
  "g222/effdfeg20/edf9g39/dg14/efaffeeg16/7g14/eg17/effeg38/dff5g144/bfffffffdg60/dg22/b7",
  "g11/dg10/dg17/bffaffdg30/dg11/dffffbg11/bffffffff7g14/eff7g14/eg44/dffffffffefffffeg12",
  "/dfffffdffbf9g29/dg30/dg10/dg11/dg21/bg67/9g29/dfffffffffbfefffffcfffbfffffffaff9ffeg4",
  "1/9g17/cfffffbffbg12/bfffffeg19/ag41/afffffffffefffffefeg119/d7f7fff7g23/dg52/ddg29/5f",
  "fffdfffefdfffffbfffffbdg46/9dffffddffffbfffefdfffffb7g77/dg28/bffbffffffefffffbfdg20/d",
  "ffffffffcfffbg37/dg368/7g14/bffag26/effbg35/bff9ffbg14/eg17/eg32/dffffffff9ff9ffffffef",
  "efffffdg17/efffffffffefefffbfbg11/eg41/affag29/7effdg73/efffdg19/3ffffffffeg11/eg20/bg",
  "38/aff2g11/eg122/dg15/efefffffeg17/dg30/dfffffdffffffffefefffeg23/bfffffeffffdffefffff",
  "fdfdffafffffffffbg26/7ffffbffbffffffefbfffeg52/bg27/7fffff5g11/dg17/7fbg41/bg29/bg11/7",
  "g23/b"]

/-- Packed bitset 81 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask81 : Nat := sunMask% [
  "g219/dfffffdfeg20/eff9g14/7g50/dg14/eg71/5g17/7g134/eg80/7g18/dg77/dg52/bg17/bg41/efff",
  "ffeffdfffffffffdg13/dg26/eg143/9g29/dg11/effeg14/aff9g44/9fffffdg11/cg11/bg89/eg104/df",
  "ffffeg15/7g10/effeg68/ddg100/bg11/bg11/7g53/bg54/7f7g11/7ffdg29/eg26/7g35/7g449/cg62/9",
  "g17/dg17/effeg68/bg35/eg41/3g20/7g26/7ff7fffff7ffffffffeg23/eg185/dg66/dg22/eg18/7g13/",
  "cg17/dg74/bffffffffeg75/dfdg14/77g13/7g59/bfffffffff7g26/"]

/-- Packed bitset 82 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask82 : Nat := sunMask% [
  "g219/dfffffdfeg20/eff9g56/effeg17/7ffeg11/eg17/effeg38/dg239/bg12/dg10/dg18/dfcffddg29",
  "/dg11/dg25/7g14/eff5g14/eg50/dffefffffeg12/dg10/9g29/dg30/dg10/dg11/dg89/9g29/dg11/eff",
  "affcg11/aff9ffcffdg38/9g17/cfffffbffbg38/adg40/bg11/efffffcfffffbg20/bfffffdg17/dg29/9",
  "g17/dfffffbg11/bffd7f7fff7g28/dg47/ddg29/7g70/bg11/bg11/b7g77/dg28/b7f3g14/dfffffeg17/",
  "dfffffeg410/7g14/bffag62/bffbff9ffbg11/ag20/cg41/9g11/afffffdg17/eg11/eg59/bg32/7fffdg",
  "77/dg19/3ffffffffeg11/eff7g17/bg32/eg32/3g110/dff7g14/cg23/ddg29/5fffff5g10/eg12/7ffff",
  "f7g13/afffffdg11/dfffffffffdg29/5g73/9g33/5g11/dg17/7fbg23/7g17/bg29/bg32/bffb"]

/-- Packed bitset 83 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask83 : Nat := sunMask% [
  "g218/9df8effcfeg21/df9ffffffffbg30/cg14/ef26feefffffff7ffffffff5ff6g11/effdg14/cffeg26",
  "/7fffff7fffff5ff5ff5ffcffffffff7g132/dff6f1g11/bdffefbfffff9g29/bcffffddg10/3eff7f7fff",
  "ff77g11/dfffffdffffdg20/cffdg30/cg10/ddfffffefffffeg13/2g14/eff5g14/cg11/bg20/9g11/8ff",
  "fff8ffefffffeg11/ddfdffffffffddg28/dg30/dffffddfdffdg21/7f5g15/7f1g17/dfffff9fffff7g17",
  "/7fff7f3fffff3fff7f7g23/dg14/aff9g11/bff9g38/bfffff9ffffffffeffffffffdffffffffbg14/bdf",
  "fefbg15/efadg28/effffffeffffadffffffffefefffefeg11/7ff7ffefffffeffb6ffffbffffffffag11/",
  "bg21/efeffb7f3fffff2ffbfffffb6f3g11/7ff37f57f77f77g23/dffffdg11/7g23/7g11/5dff7ff7f7g2",
  "1/5ffffdfffef1g47/7g11/9cffefddffff36ffef5effff77ffffffff7f77g40/bg23/bdffffffff7f7ffb",
  "g17/bffffffefeeffffddffefeg12/dfdffddfdg24/efffffffecg10/dg243/7f75g10/dg17/dfffffdfff",
  "7f7g17/7fff7f75ffff55ffffdfffffffff7f7fffff77g25/7g14/bffag24/efeffbg11/7effffeg17/bff",
  "8ff8g11/affcffdg12/efcg27/efeffdffffffff9ff9ffffffefafffffdg11/edffff64ffffffff6f6ffdf",
  "fffffffadffefeg27/effffd7ff5ffff64fc6f7dfcff3ff36ffeffffffff7ffdf66ffeffffffffeffffdff",
  "fffffffdfdg47/e6g22/3ffffffffeg11/3g20/bg26/eff3ffafffff2ff2fffffafffff6ff7g119/dff7ff",
  "ecffffffffefeg11/edg10/dg21/effffffff5fffff4ffeffffeefe7ffeffefffff7ff7ff7f6fffffffffd",
  "fa6ffff1fffffffffdfdeg11/7g22/dfff5fffffff3fffdf96ff7ffeg34/bg17/8g27/7fffffcg11/dffff",
  "feg11/7fbffffffff66feffffffff2ff3ffffffffefffffeffbg26/effbff7ffffffff7ff7g11/eeffffff",
  "fb"]

/-- Packed bitset 84 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask84 : Nat := sunMask% [
  "g222/effffeg21/df9g39/dg37/7g14/effdg14/effeg38/dff5fffffdg144/efdg11/bdffffbg36/dffff",
  "fdg14/7ffffffff7g22/dg20/cffdg42/dg25/7g14/eff5g14/cg11/bg32/cfffffeffefffffeg12/dg10/",
  "dg29/dg35/ddfdffdg101/bg29/dg14/affdg11/bff9g44/bffffffffeffffffffdffffffffbg18/eg19/a",
  "g41/afffffffffefffffefeg120/7f77ff7g23/dffffdg47/ddff7ff7f7g21/7ffffdfffffdg59/9dffefd",
  "dfffff7ffefdffffff7ffffffff7g68/dg13/bg24/efefffffdg18/dfdffddfdg33/dg254/7ff7g10/dg17",
  "/dfffffdg30/5ffffd5ffffdfffffffff7g49/bg29/eg41/9ffbg11/affcffdg14/cg32/dffffffff9ffbf",
  "fffffefafffffdg101/bffbg15/df76g26/dfdg47/eeg22/3ffffffffeg32/bg29/3ffffffffaff2fffffa",
  "fffff6g122/dff7ffefffffffffefeg12/dg10/dg30/5fffffdffeffffeefe7ffeffffffff7fffff7f7g11",
  "/a6ffff5fffffffffdfdg35/dfff5fffffff3ffffff6ff7ffeg52/9g27/7fffffdg11/dg17/7fbffffffff",
  "f7g13/7g14/effbg26/effbg11/7g23/b"]

/-- Packed bitset 85 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask85 : Nat := sunMask% [
  "g251/bg77/5g17/dg17/eg41/5fffffcg141/dff7g14/dg59/eg11/7g17/dg25/eg51/efffffeg13/3g17/",
  "dg47/9g11/8fffff8g21/dfdfffffffffdg65/dfdg108/7g58/bg53/eg240/7g26/dg53/dff7ffff7g108/",
  "eg20/7g107/efffffdg17/dfdfffdfdg288/7g65/7ffffffff5g14/7g95/eg28/8g65/dg11/bffffffeg26",
  "/7ffffffff7g62/7fd7ffffdfffff37g14/df6g12/eg14/dg49/e6g22/3g71/bg11/3g11/6g125/7g27/dg",
  "47/cg11/7g11/7fffffff6fffffffffdff7ffff5g47/dg11/3fffdfd6fffffeg52/9g27/7g17/dg17/7fbf",
  "ffffffff6g13/3g17/bg41/7g15/efffffffb"]

/-- Packed bitset 86 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask86 : Nat := sunMask% [
  "g219/dffeffdfeg23/9g54/efeffeg17/7ffeg11/effdg17/eg38/dff5ffdffdg144/ef9g11/bfffeg37/b",
  "ffffffdg10/bg24/dg10/dg20/effdg30/dg10/ddg25/7g14/eff5g26/bg32/dfffffdffefffffeg23/dg2",
  "9/dg35/dffdffdg65/dg29/bfffffbg29/dg14/affdg11/bff9g44/9g17/dffffffffbg18/efbg17/bdg40",
  "/bg15/efeg32/bffffffffbg33/effffbffbfffffbffffffffbffbg14/bfffffffff7g28/dg47/ddg29/7f",
  "fffffffefbg59/bg11/bfffeffffffff7ffffffff7g43/bg23/bdg13/bg17/bg14/dg23/dg27/eg19/dg24",
  "3/7ff7g10/dg17/dfffffdg30/5ffffd5ffffdfffffffff7ffffffff7g25/7g14/bffag26/eg38/bff9ffb",
  "g11/affeg15/efdg32/dffffffff9ffbffffffefafffffdg17/efffffffffefeg71/bffbeg16/76g11/eff",
  "ffdg59/eg32/eg11/bg20/bg32/affffffff2fffffbg128/dff7ffedffffffffefeg23/dg21/effffffff5",
  "fffff5ffffffffefefffeffffffff7fffff7f7g11/a6ffff1g11/deg38/5fffffff3ffffffefffffeg34/b",
  "g17/8g33/dg11/dg17/7fbfffffffff7feffffffffbff3g17/bg26/effbg11/7g23/b"]

/-- Packed bitset 87 in the quad geo3r02neg z certificate. -/
noncomputable def certificateQuadGeo3R02NegZMask87 : Nat := sunMask% [
  "g222/effffeg23/9g77/7g35/eg41/5fffffdg144/eg56/cfffffdg11/eg55/eg33/cg11/dfffffefffffe",
  "g13/6g17/7g47/dg11/cfffffdg21/dg77/dfdg149/ag17/bg71/bg75/eg55/bg47/bg17/beg104/dfffff",
  "7g32/eg77/eg20/7g65/dg13/bg27/effffffffeg16/dfffdfdg288/7g68/5fffff5g14/7g124/ag11/ag1",
  "8/eg34/dg11/bffffffeg20/dg77/dfffffdfffffffbg15/df66ffeffffffffeg64/e7g22/3g221/7fffeg",
  "65/5fffffcg11/7g11/7fffffff6g12/6ffff7g11/deg34/dfffdfffffff3fffff96fffffeg52/9g33/cg1",
  "1/dg17/7fbfffffffff6feg11/3g17/bg41/7g23/b"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R02NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R02NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R02NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R02NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R02NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R02NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R02NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R02NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R02NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R02NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R02NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R02NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R02NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R02NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R02NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R02NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R02NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R02NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R02NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R02NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R02NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R02NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R02NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R02NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R02NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R02NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R02NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R02NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R02NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R02NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R02NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R02NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R02NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R02NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R02NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R02NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R02NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R02NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R02NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R02NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R02NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R02NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R02NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R02NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R02NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R02NegZMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R02NegZMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R02NegZMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R02NegZMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R02NegZMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R02NegZMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R02NegZMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R02NegZMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R02NegZMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R02NegZMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R02NegZMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R02NegZMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R02NegZMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R02NegZMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R02NegZMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R02NegZMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R02NegZMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R02NegZMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R02NegZMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R02NegZMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R02NegZMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R02NegZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R02NegZMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R02NegZMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R02NegZMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R02NegZMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R02NegZMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R02NegZMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R02NegZMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R02NegZMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R02NegZMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R02NegZMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R02NegZMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R02NegZMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R02NegZMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R02NegZMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R02NegZMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R02NegZMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R02NegZMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R02NegZMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R02NegZMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R02NegZMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R02NegZMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 20081, 69901, 59010, 25361, 33413, 118144, 184045, 39187, 75812, 76743, 234889, 178, 33434,
    224028, 8235, 184063, 28386, 25473, 204110, 192610, 25533, 31691, 51160, 109809, 8332, 75029,
    36340, 33230, 115882, 27452, 27459, 70208, 25824, 8563, 492, 36637, 224069, 70463, 59316,
    163122, 123747, 33483, 661, 283511, 8659, 118569, 185656, 121985, 207947, 79252, 181816,
    213071, 8614, 25709, 121707, 60439, 165461, 9422, 196327, 47313, 168835, 96246, 91336, 71705,
    1361, 25878, 59892, 80457, 235540, 123149, 243893, 29136, 74757, 228869, 47211, 145676,
    104595, 207324, 79870, 223839, 52749, 20911, 59876, 137984, 110241, 75882, 188974, 47233,
    237494, 166048, 36721, 93384, 48555, 84866, 122328, 25864, 21041, 256878, 239919, 52370,
    165489, 75077, 82861, 171847, 184493, 224141, 59817, 59995, 151133, 116218, 198804, 102839,
    38875, 118311, 60473, 9550, 154787, 151189, 59635, 45973, 76811, 21678, 118221, 217969, 52866,
    110280, 110363, 82921, 47432, 70802, 82955, 1903, 52894, 221717, 206726, 92583, 54399, 229525,
    51200, 123627, 94643, 163402, 21945, 35982, 157666, 111299, 36808, 188367, 151685, 152585,
    138831, 231508, 188526, 41070, 49657, 79728, 23693, 41584, 138886, 5130, 203669, 22136, 50923,
    74849, 116051, 1920, 4778, 83088, 45839, 249267, 102849, 169214, 21729, 274197, 1756, 197031,
    147448, 75208, 96355, 50193, 130350, 231808, 142882, 248272, 29211, 10391, 60613, 95526,
    61945, 116874, 138349, 259526, 234940, 116457, 231274, 29020, 271504, 86246, 101768, 79382,
    40546, 166706, 231836, 26703, 163351, 53099, 116206, 116641, 230497, 3905, 189835, 4062,
    83206, 175790, 206374, 244604, 224831, 111105, 4323, 224902, 77338, 175378, 169434, 155050,
    62802, 86689, 249918, 248401, 169483, 295245, 121652, 141665, 224960, 274265, 46481, 182345,
    87370, 41829, 23706, 32579, 105477, 83083, 130610, 37161, 228297, 261376, 71659, 75023, 29426,
    166082, 141341, 104610, 46270, 219315, 224527, 102045, 146721, 221605, 109427, 145998, 221655,
    145766, 4835, 100636, 104182, 107631, 128332, 51189, 40044, 13011, 53235, 180637, 203425,
    173749, 216327, 84950, 152061, 48789, 61444, 61496, 85915, 37269, 181934, 191237, 40575,
    229317, 243964, 23287, 129442, 181032, 203610, 55386, 40754, 13393, 129390, 208580, 5013,
    274229, 193516, 175359, 117374, 80768, 168513, 111755, 204934, 131734, 83283, 242095, 111863,
    169442, 41004, 122185, 168865, 29906, 167278, 12811, 104263, 146610, 130893, 29957, 2966,
    272276, 146682, 72371, 46514, 5157, 124197, 154845, 82471, 232205, 107602, 26149, 146803,
    244807, 145801, 214086, 157644, 75386, 119116, 110529, 96152, 10667, 45857, 237677, 239450,
    13949, 26880, 141629, 78217, 77678, 36022, 132087, 182318, 4401, 49070, 33954, 231346, 13664,
    55605, 86798, 4710, 14561, 137430, 254235, 181151, 280583, 302291, 238063, 81339, 64900,
    236660, 5402, 159470, 272481, 98319, 249337, 274419, 159500, 167491, 147865, 274432, 190053,
    176200, 246501, 274563, 244908, 274576, 169902, 276331, 271776, 169951, 137528, 98650, 302317,
    182528, 155523, 274593, 302333, 159836, 244630, 191834, 200590, 284882, 172789, 179542,
    298917, 164419, 286638, 132903, 299124, 27020, 170060, 170064, 176539, 87979, 87992, 65922,
    302350, 148427, 274650, 191958, 190138, 256379, 5954, 249657, 66093, 286124, 240885, 285502,
    281476, 302359, 125964, 302381, 200926, 242896, 191037, 226272, 84430, 302397, 269885, 289335,
    143975, 244159, 201058, 126013, 302408, 193044, 280941, 113294]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [274857, 264345, 133488, 153094, 274879, 294618, 274889, 192253, 66866, 274956, 302431, 155603,
    264419, 275007, 275033, 302439, 133722, 250834, 130462, 73678, 249260, 260832, 155750, 244486,
    173126, 67246, 284668, 6911, 117587, 160761, 275061, 238519, 43886, 160811, 275094, 293405,
    286321, 261401, 187248, 295406, 271590, 275145, 233747, 190880, 272889, 273632, 284687,
    275180, 275184, 133866, 302460, 182944, 117785, 275322, 164871, 287236, 302472, 207289, 17002,
    140856, 114428, 270231, 190223, 187585, 57744, 57773, 73966, 142099, 134417, 68104, 220898,
    140948, 234061, 134478, 302494, 273146, 201889, 223311, 291221, 267528, 301397, 44602, 277278,
    177763, 275501, 261356, 187850, 44665, 134663, 90126, 202080, 134723, 157332, 156029, 90249,
    78842, 17801, 135746, 76623, 121221, 149940, 68539, 58035, 121255, 8068, 33150, 44928, 294958,
    302497, 180041, 275573, 18963, 178348, 241173, 127746, 207881, 285976, 79820, 99628, 243728,
    202846, 252415, 108456, 275635, 227647, 290662, 216133, 99717, 302519, 135064, 302529, 178451,
    118919, 290679, 118030, 256240, 302546, 99806, 286195, 248127, 273338, 275686, 243840, 90968,
    69566, 178691, 302574, 302579, 69607, 101645, 275708, 95624, 69656, 135189, 275712, 228035,
    102031, 118108, 102309, 228108, 156339, 178876, 247915, 302600, 118123, 302616, 100173, 69854]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [31662, 25240, 92295, 20101, 240034, 198461, 35862, 198005, 79153, 115850, 25344, 25388, 204303,
    102546, 92355, 109775, 165419, 49823, 47592, 20451, 69968, 141161, 144392, 75868, 109835,
    59195, 20695, 36460, 20559, 95475, 32433, 39298, 168008, 211194, 624, 79597, 94163, 25564,
    25611, 223960, 82830, 728, 39430, 59353, 8372, 20356, 115915, 108575, 515, 20241, 8455,
    175143, 145164, 59125, 74734, 118187, 8593, 198717, 60081, 196907, 151118, 110169, 180765,
    51871, 10058, 102665, 45947, 110386, 70698, 241877, 85615, 75959, 204587, 79663, 93075, 9471,
    60377, 118229, 145392, 38814, 92422, 60417, 1232, 80252, 887, 9886, 36193, 21778, 50042,
    72624, 137800, 22582, 167235, 286285, 198509, 71187, 1016, 85342, 50029, 154354, 59591,
    151204, 52754, 22186, 151790, 70972, 47732, 145295, 72402, 10272, 172152, 71798, 21591,
    244586, 77937, 21823, 276493, 54370, 246068, 120398, 230457, 131563, 40502, 123902, 85879,
    110839, 26789, 105161, 104819, 244816, 13511, 172621, 138450, 63575, 72310, 112026, 13692,
    185215, 154772, 39525, 184464, 46178, 70925, 39857, 76122, 1309, 107489, 33980, 151227, 94474,
    168070, 85594, 1604, 9095, 28621, 266633, 157709, 259488, 269248, 60735, 165717, 72533,
    175215, 242102, 102776, 180393, 3216, 10312, 230423, 172180, 93581, 11001, 197087, 77203,
    11009, 218221, 266724, 39929, 48117, 136083, 199044, 53522, 152078, 77255, 36851, 61481,
    23121, 11457, 40271, 138959, 23512, 39011, 120754, 124471, 2816, 120573, 232161, 33934,
    222448, 143087, 22777, 86666, 97567, 111898, 179198, 71180, 54099, 184624, 55470, 174001,
    207207, 73027, 112660, 232333, 22925, 87145, 119274, 208244, 37808, 3059, 218981, 55694,
    83388, 269079, 276171, 235151, 261946, 225720, 286103, 225734, 245507, 257972, 302631, 184122,
    179560, 170152, 189357, 125538, 240520, 200894, 137903, 282718, 262267, 295052, 238539, 88909,
    28116, 180325, 258378, 57675, 67972, 262561, 188754, 130241, 188799, 302651, 89939, 276576,
    127084, 244537, 153550, 275487, 161843, 252355, 164983, 302165, 69149, 74299, 99947, 107223]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [28277, 25306, 69932, 75852, 58987, 349, 145170, 27380, 116003, 102643, 8925, 32682, 218104,
    25442, 29453, 53200, 103373, 31784, 70167, 171820, 21220, 71673, 52654, 1561, 1209, 27531,
    1228, 231798, 97650, 11591, 203202, 79323, 49496, 153972, 224157, 9305, 163314, 228225,
    145459, 1653, 137776, 83011, 121634, 31970, 219308, 50157, 91265, 205783, 38961, 145840,
    62341, 191382, 246285, 263215, 72290, 253844, 265568, 37826, 41820, 83934, 164246, 284598,
    66804, 295032, 277707, 195587, 238890, 243274, 302670, 129292, 239805, 171592, 162828]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [28277, 25298, 69932, 32238, 175, 8111, 75852, 58987, 76935, 92318, 145170, 27380, 116003, 9305,
    52654, 29453, 103373, 77369, 21220, 71673, 28746, 241245, 50157, 53200, 151434, 83519, 242019,
    61325, 124389, 97650, 203202, 20807, 49496, 224157, 228225, 145459, 31970, 205783, 191382,
    239489, 240272, 50878, 263215, 40953, 81162, 40371, 63553, 37782, 37826, 83934, 155068,
    280980, 277707, 44213, 201716, 243272, 302670, 17528, 239805, 171592]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [25306, 51712, 349, 25442, 102643, 32682, 47194, 8925, 75798, 115822, 79323, 31784, 137776,
    1228, 70167, 153972, 48727, 27531, 28798, 231798, 61187, 37564, 265568, 25587, 49496, 9305,
    21348, 163314, 70831, 203297, 81930, 121634, 219308, 91265, 124049, 221711, 38961, 137075,
    71853, 180435, 78093, 55982, 54012, 83696, 62341, 182203, 191382, 50878, 246285, 263215,
    271905, 253844, 2935, 77344, 112038, 164246, 108109, 283250, 204399, 272765, 277707, 256407,
    253065, 234446, 171592]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [28277, 32238, 75852, 58987, 31784, 47194, 48383, 241245, 231798, 53200, 103373, 70167, 77369,
    21220, 120361, 47393, 109952, 1209, 83519, 219432, 37826, 79323, 49496, 153972, 224157, 21348,
    70831, 28746, 110099, 143614, 85638, 38961, 246236, 40105, 124389, 62341, 182203, 191382,
    240272, 107946, 50878, 158790, 253757, 72290, 81162, 253844, 63553, 119290, 41820, 112038,
    155068, 164246, 57534, 44213, 238890, 243272, 302670, 256407, 129292, 234446]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [92295, 20101, 28277, 8111, 32238, 198461, 35862, 79171, 198005, 79153, 203189, 203170, 92355,
    49462, 69968, 175, 136955, 75868, 20241, 59195, 58987, 36460, 109835, 211194, 20356, 25611,
    32433, 25573, 51451, 20559, 20504, 168008, 116003, 223960, 79192, 74653, 624, 48383, 70317,
    294, 51737, 154026, 245792, 118187, 108575, 203202, 100208, 75852, 523, 120361, 241245, 28746,
    85105, 151118, 79663, 110099, 198509, 253508, 224157, 47393, 70972, 52906, 60169, 70853,
    93075, 8593, 21209, 45947, 241877, 154658, 180765, 29453, 145164, 71187, 21220, 203333, 85342,
    70698, 204608, 94474, 38810, 1209, 60063, 75959, 9471, 51871, 51831, 77369, 109952, 168070,
    168773, 240178, 28621, 107506, 60419, 244421, 196907, 887, 21505, 242019, 229514, 229109,
    123902, 22399, 137800, 108621, 3933, 103373, 96533, 132068, 13511, 72290, 211980, 208244,
    37782, 37826, 60377, 47340, 145392, 91498, 9095, 35199, 143614, 49988, 131798, 71819, 50042,
    53200, 218221, 276493, 83519, 2131, 3346, 268746, 246068, 39929, 2214, 30112, 40502, 2387,
    207420, 72624, 219432, 110839, 121457, 10169, 224352, 284258, 185802, 232463, 77642, 151617,
    61655, 104819, 40323, 151679, 246132, 49030, 76305, 93252, 40371, 54099, 63575, 75000, 37808,
    4721, 61848, 124563, 154772, 39531, 1016, 50029, 184464, 93349, 151169, 70680, 213634, 76122,
    107489, 39780, 91348, 151227, 25972, 1604, 46215, 151359, 218702, 205950, 101706, 151860,
    172152, 169228, 31995, 96104, 3216, 21591, 85638, 93581, 259542, 151434, 11086, 241252,
    266724, 154681, 30106, 122102, 34026, 77255, 110896, 219166, 224304, 23077, 152110, 157652,
    180286, 206789, 27868, 86875, 54602, 11457, 105161, 23512, 259074, 55356, 13931, 239489,
    240272, 2844, 232161, 111676, 117334, 102126, 111142, 128382, 143087, 40953, 23621, 259321,
    224937, 81162, 199743, 55470, 63553, 174001, 2935, 101023, 232333, 22925, 119274, 97730,
    29994, 55686, 269079, 235158, 42128, 302679, 208976, 225720, 286103, 225734, 204220, 98736,
    42538, 284359, 172846, 285211, 302699, 98885, 268678, 170152, 189357, 294036, 15857, 192158,
    280980, 148710, 43558, 265753, 43703, 121010, 155761, 295052, 272852, 267366, 180325, 57534,
    44213, 187575, 201883, 188799, 243272, 276576, 17528, 127084, 244537, 277617, 161843, 302710,
    260968, 150085, 284567, 115471, 115500, 239245, 127853, 244549, 107168, 74299, 286364, 244384,
    228792, 69770, 302724]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [49823, 240034, 27309, 25388, 204303, 25465, 109775, 27380, 141161, 20807, 192629, 115831,
    102738, 115850, 69932, 472, 39399, 21140, 102388, 76935, 728, 9521, 198717, 71673, 151790,
    8243, 79842, 59353, 9305, 247963, 52938, 35942, 52654, 85615, 110169, 80252, 36193, 31970,
    10258, 55318, 124469, 86666, 13692, 8372, 21653, 121693, 168279, 102665, 228225, 118229,
    21386, 116075, 21411, 212509, 1232, 9886, 217138, 145295, 50157, 21709, 96296, 242102, 54370,
    53522, 36851, 61481, 263760, 33559, 50232, 13357, 120754, 184107, 232499, 138771, 156466,
    203440, 179198, 112026, 218981, 211409, 13764, 269521, 66804, 277707, 38000, 272771, 286018,
    238539, 283820, 201716, 188754, 101417, 302743, 107223]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [51540, 207105, 49823, 272314, 123712, 20340, 25465, 92304, 153972, 27380, 76935, 166041, 8372,
    75905, 79842, 52654, 96051, 179286, 154323, 20807, 198717, 52938, 198683, 1232, 31970, 135338,
    203440, 52410, 247963, 102665, 21140, 35942, 116075, 21411, 77158, 85615, 9886, 36193, 217138,
    50157, 77422, 72518, 36851, 248156, 247995, 86949, 50232, 243918, 156466, 112506, 239943,
    163786, 218981, 269521, 5818, 302760, 286018, 67268, 283820, 155863, 201712, 188754, 227132,
    118055, 228095]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [25240, 207105, 31662, 272314, 49823, 240034, 273876, 76935, 115831, 39399, 115850, 153972, 728,
    79597, 10058, 59125, 76022, 60081, 36130, 8372, 25564, 74734, 70873, 1309, 212509, 31970,
    86169, 244586, 141643, 86666, 13692, 79323, 157551, 280077, 100351, 102665, 145459, 151204,
    85594, 85615, 80252, 9886, 53274, 221677, 136083, 53522, 152078, 36851, 61481, 173866, 22582,
    131703, 124469, 4305, 111124, 109484, 33934, 218981, 155068, 254475, 283644, 282718, 238539,
    293376, 188754, 130241, 164983, 241597, 293844, 107223]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [51540, 207105, 272314, 123712, 277975, 76935, 59048, 153972, 39399, 115850, 166041, 75909,
    59409, 10058, 171943, 96051, 154323, 79842, 193235, 280077, 21140, 198683, 1232, 32521, 33190,
    52410, 247963, 1309, 203491, 21411, 46233, 76788, 31970, 157691, 77422, 72549, 136083, 207393,
    151508, 172012, 53025, 247995, 224394, 4038, 248744, 156466, 72264, 112506, 62914, 163786,
    218981, 269521, 273551, 14990, 283644, 302778, 286018, 238539, 293376, 283820, 173260, 177922]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31662, 92295, 20130, 240034, 20101, 35862, 115850, 36333, 75798, 109794, 165419, 109775, 47592,
    75868, 36460, 95475, 25442, 32676, 20356, 25564, 8492, 94163, 59169, 25611, 115831, 8455,
    59125, 48383, 273876, 85195, 20695, 35541, 51944, 59353, 20451, 49496, 27357, 150943, 153972,
    82830, 100269, 523, 175143, 79597, 114, 70167, 8925, 213525, 115871, 136048, 8593, 115915,
    48032, 10058, 204587, 79663, 31784, 74734, 93075, 79323, 85342, 145452, 92422, 151118, 96016,
    51871, 60377, 47228, 59702, 20854, 77369, 21348, 48569, 81930, 27531, 231939, 80254, 151062,
    46178, 145392, 77046, 47641, 180376, 11677, 244586, 77937, 230984, 110839, 49121, 11602,
    70925, 39857, 1309, 35942, 82425, 76022, 151204, 70831, 151219, 1594, 85594, 28621, 175191,
    141306, 11001, 71819, 197087, 22994, 221711, 11009, 218221, 266724, 174858, 92760, 154681,
    39929, 48738, 53532, 35922, 260734, 151508, 3517, 152164, 47389, 151585, 142912, 107946,
    232474, 152361, 152370, 104823, 138977, 244816, 81125, 154117, 62675, 253757, 22779, 199671,
    219411, 63553, 2935, 72310, 13692, 232364, 21209, 25937, 49562, 52479, 59591, 110311, 107489,
    85356, 25972, 22186, 95515, 258740, 258753, 61187, 165717, 172152, 71798, 145735, 175215,
    151879, 165735, 53167, 205006, 239394, 219341, 156893, 10409, 29238, 38961, 137075, 246068,
    230456, 136087, 199044, 26600, 152078, 40502, 2333, 245919, 36851, 135338, 185109, 85881,
    219432, 198103, 11193, 91559, 23121, 249617, 100555, 241390, 86269, 10258, 86875, 22590,
    11457, 37564, 63275, 78093, 138959, 302786, 193814, 23512, 2777, 37579, 62341, 182203, 235086,
    158641, 143596, 136270, 39011, 131703, 120754, 124469, 120573, 242073, 232175, 41445, 72927,
    111124, 229618, 26913, 13507, 61764, 86666, 232297, 155335, 12724, 253844, 48701, 71180,
    184624, 55470, 174001, 46167, 252522, 73027, 232323, 259650, 37145, 87163, 81195, 3059,
    185215, 112038, 120861, 83388, 269079, 286103, 184658, 257972, 190751, 106348, 159920, 233278,
    302813, 174226, 125538, 302816, 204399, 292933, 289360, 192276, 257389, 233603, 245854,
    262267, 148961, 153284, 153356, 259946, 43861, 238539, 88909, 144013, 255234, 179753, 270223,
    126918, 207775, 262597, 130241, 89939, 243308, 195822, 293636, 275487, 161825, 237365, 252355,
    164983, 295086, 235523, 114934, 141086, 90261, 187912, 253065, 234446, 69149, 192482, 267845,
    127729, 302833, 74245, 295020, 99651, 294882, 241597, 227715, 45430, 107223, 202992]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [25306, 25240, 74541, 69946, 25403, 81912, 25388, 168018, 173481, 115822, 8248, 25344, 236047,
    79153, 204303, 212482, 49823, 168008, 20559, 8372, 108575, 223960, 109835, 59241, 102643, 728,
    36193, 211194, 207813, 20921, 75959, 180765, 286285, 198005, 145164, 144392, 51440, 60105,
    48727, 1016, 198717, 102665, 118229, 1228, 118187, 71187, 154772, 39525, 163314, 110012,
    70692, 52754, 38814, 204568, 85615, 137776, 60081, 887, 72525, 230423, 21591, 276493, 175270,
    196374, 54370, 71853, 30112, 282836, 131441, 83696, 40706, 2816, 263215, 97567, 265568, 63575,
    22925, 37808, 112026, 245507, 302848, 250267, 179560, 272765, 78567, 254811, 57675, 244497,
    161705, 58026, 99707]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25240, 28277, 69968, 51712, 154026, 59195, 49823, 25344, 92355, 212482, 58987, 8372, 198005,
    624, 20559, 70317, 79153, 70105, 211194, 108575, 223960, 728, 109835, 120361, 241245, 144392,
    116003, 20921, 75959, 180765, 151038, 9471, 53274, 145164, 82263, 47393, 109952, 93368, 60081,
    887, 143614, 21591, 276493, 137800, 166667, 151679, 172621, 32433, 115895, 71187, 154772,
    151048, 1016, 203333, 102665, 203344, 116785, 70698, 85625, 9095, 38810, 70972, 157691, 72426,
    175259, 85638, 54370, 120384, 30106, 131563, 30112, 246236, 282836, 72624, 131445, 224352,
    124389, 40706, 191382, 138699, 240272, 33934, 143087, 158790, 272373, 63575, 37808, 119290,
    225734, 245507, 132953, 250267, 179560, 282718, 254811, 295052, 57534, 203963, 188754, 302651,
    99707, 284567, 115471, 115492, 244364, 74299]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25306, 25240, 94138, 74541, 198454, 25286, 81912, 25388, 25403, 69946, 168018, 173481, 154026,
    115822, 8248, 207898, 79153, 204303, 25344, 35597, 49823, 8372, 109833, 95151, 102643, 1106,
    20921, 166667, 116003, 207907, 8520, 59144, 59241, 60105, 102665, 1228, 21463, 246236, 70105,
    59081, 36384, 48727, 118229, 102830, 145415, 39694, 116140, 38814, 204568, 887, 21591, 276493,
    193690, 61322, 30106, 22594, 83696, 152290, 146431, 184532, 158463, 75583, 302848, 250267,
    295097, 78567, 254811, 279372, 244497, 290055, 161705, 255550, 44886]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [94138, 74541, 25286, 69946, 25403, 81912, 154026, 168018, 8248, 51710, 204303, 236047, 207898,
    123719, 58987, 277975, 59081, 35597, 8372, 203226, 120006, 116003, 8520, 47393, 203344,
    181848, 241245, 21444, 887, 166667, 70105, 25587, 59144, 115895, 59241, 280077, 70873, 109952,
    102665, 39694, 21463, 302875, 141643, 118187, 109835, 154772, 1106, 96178, 93368, 102830,
    1337, 39780, 45965, 116140, 38810, 83011, 157691, 83442, 30106, 257570, 246236, 72624, 131441,
    124389, 22594, 204305, 55357, 62534, 13966, 229615, 146431, 184532, 37809, 158484, 302887,
    78567, 133575, 254811, 226466, 17196, 244497, 44886, 99707]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [31662, 92295, 240034, 28277, 8111, 94138, 32238, 35862, 115850, 272314, 203170, 92355, 109775,
    28315, 35541, 138004, 154026, 166041, 58987, 109835, 59195, 8492, 275734, 273876, 70317,
    48369, 213525, 79192, 136048, 116003, 79323, 203226, 51944, 280077, 31810, 47393, 145164,
    157551, 203202, 118187, 153972, 241245, 523, 70873, 10058, 39832, 110099, 145452, 168773,
    120361, 85342, 168070, 20854, 263678, 203333, 116785, 198683, 171943, 36130, 109952, 47228,
    1309, 102830, 9095, 28893, 70972, 77046, 887, 9471, 9473, 105161, 154323, 108575, 70698,
    76022, 145554, 28589, 38810, 28746, 141306, 157691, 48738, 136087, 229109, 30112, 137800,
    152110, 110839, 3933, 232463, 235086, 124469, 132068, 151048, 60377, 52479, 71225, 33980,
    1604, 1653, 151038, 102776, 86169, 218221, 242019, 266726, 268746, 157909, 30106, 53522,
    152078, 40502, 151508, 207420, 72624, 219432, 166667, 180286, 121457, 22582, 97276, 55357,
    111076, 131703, 302875, 104823, 141643, 81125, 223101, 237559, 130522, 75555, 253757, 22779,
    13541, 72264, 172625, 2935, 12825, 49121, 11602, 218981, 269333, 4723, 245974, 77369, 21220,
    9219, 184464, 49562, 151169, 203344, 91348, 151219, 27734, 107506, 231939, 131345, 83442,
    172152, 169228, 96090, 96104, 205006, 83519, 198987, 11086, 241252, 26519, 154681, 246236,
    260734, 61481, 23077, 185125, 146201, 75404, 241422, 224352, 224369, 124389, 259613, 138699,
    22640, 239489, 240280, 120754, 124452, 4309, 111124, 146431, 100971, 225086, 144694, 199346,
    62685, 272373, 112539, 97620, 154199, 96795, 246020, 184624, 63553, 37808, 183786, 87163,
    158484, 30631, 185995, 214247, 55716, 14550, 208976, 275760, 286103, 225734, 207858, 204220,
    132930, 132953, 32162, 6714, 291145, 275776, 24402, 28049, 265753, 6848, 66960, 238539,
    233734, 267366, 275839, 302897, 215534, 57534, 187575, 251246, 195728, 302921, 285080, 262605,
    89939, 273203, 164983, 114934, 260968, 141086, 268974, 202210, 267658, 234446, 192482, 263026,
    284567, 302935, 222155, 119742]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [20101, 109794, 79153, 36333, 198005, 69968, 51786, 203189, 32433, 75868, 25564, 624, 95475,
    59125, 212482, 27357, 51737, 8455, 211194, 8593, 79663, 20559, 31784, 36460, 25611, 48032,
    74734, 79597, 60081, 49496, 102665, 151204, 145310, 180765, 151118, 22395, 70163, 223960,
    71187, 50029, 35942, 94474, 28621, 52906, 60063, 143614, 72426, 50042, 53274, 38961, 2214,
    199173, 47389, 86875, 48647, 96533, 109484, 40323, 151679, 37826, 51871, 224147, 1016, 25937,
    145392, 107489, 70831, 85579, 46215, 22186, 80254, 180376, 205950, 101706, 165828, 244586,
    39929, 54602, 11457, 61655, 111676, 30531, 111142, 124780, 107987, 128382, 222448, 143087,
    158790, 86666, 111898, 81162, 40371, 48701, 55470, 174001, 63575, 232323, 55686, 124563,
    269079, 5338, 164246, 302679, 284359, 170152, 88125, 189357, 280980, 289360, 148710, 130241,
    275487, 68321, 241597, 227715, 115471, 115492, 74299, 99947, 107223]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [20101, 207105, 123712, 79153, 198005, 69968, 51786, 175, 92793, 624, 32433, 168008, 51451,
    75909, 193235, 211194, 79842, 59409, 8593, 82457, 20559, 36460, 25611, 79597, 204608, 203189,
    59048, 52357, 138220, 104490, 154658, 47389, 71187, 217677, 100351, 21155, 203491, 70831,
    91498, 1209, 60161, 60063, 180765, 10047, 143614, 171992, 2214, 146130, 138771, 111142, 40323,
    151679, 22925, 208244, 37826, 21209, 33190, 224147, 249181, 39780, 94474, 21411, 96051,
    196907, 79351, 154378, 151359, 205950, 129330, 4790, 50042, 199461, 3346, 93441, 246068,
    39929, 32521, 120513, 86274, 105268, 61655, 111676, 30531, 165551, 128382, 182328, 143087,
    158790, 111898, 81162, 55470, 174001, 282588, 269521, 273551, 302679, 166927, 14990, 191846,
    159909, 284359, 201132, 272762, 280980, 277696, 274156, 24420, 148710, 257144, 16349, 89528,
    244181, 126812, 201853, 195722, 282202, 201883, 188799, 173231, 115500, 74299]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20101, 20130, 109794, 51710, 81912, 36333, 51786, 75798, 92793, 8248, 8925, 95475, 59081,
    20450, 59241, 150943, 60161, 115871, 75909, 28345, 8455, 59125, 36460, 49496, 48032, 8593,
    70105, 74734, 79597, 96178, 45965, 85356, 85625, 8520, 70167, 102665, 151204, 27531, 118614,
    180376, 93075, 244586, 174858, 38961, 151585, 152361, 244816, 31784, 59144, 25611, 21348,
    249181, 107489, 70831, 50136, 25755, 1594, 22186, 151782, 181848, 145310, 21463, 31973,
    109559, 4790, 151879, 302954, 239394, 230984, 156939, 229505, 61081, 74953, 11193, 100555,
    237607, 188324, 152164, 86875, 288708, 22594, 12250, 63275, 48647, 232474, 242073, 109484,
    184532, 48701, 158463, 174001, 232323, 208244, 112038, 269079, 191844, 275878, 159909, 142427,
    226466, 113580, 144013, 126812, 284019, 260160, 130241, 275487, 68321, 161825, 101492, 241597,
    227715, 162721, 45430, 183445, 90985]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [25270, 20130, 123591, 123712, 79153, 36333, 109794, 51786, 51451, 85194, 92793, 263661, 75909,
    59081, 59048, 32433, 8443, 20450, 193235, 59409, 150943, 82457, 203366, 50, 25573, 59125,
    79597, 52357, 185059, 198044, 70105, 31784, 8520, 59144, 70831, 22186, 79351, 86216, 229505,
    2214, 48808, 111142, 40323, 81119, 37826, 33190, 224147, 249181, 25937, 39780, 145629, 77121,
    52777, 181848, 118614, 180378, 83398, 154861, 131160, 4790, 110887, 246069, 3422, 146130,
    228389, 84968, 248102, 120513, 22594, 12250, 143596, 105268, 40851, 22026, 124780, 128382,
    158790, 34383, 81162, 40371, 48701, 124563, 191846, 275878, 142427, 43386, 273605, 273811,
    228601, 126812, 38276, 173231, 240029, 267820, 227715, 74299, 171587, 302971, 285010]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [20085, 51540, 20153, 81, 138004, 166041, 136955, 123712, 25770, 25573, 175, 272314, 47965,
    203170, 168008, 79171, 47590, 277975, 25402, 203189, 154026, 107449, 154323, 51756, 75909,
    48369, 59048, 294, 95792, 203202, 144392, 51451, 236036, 153972, 8443, 488, 109833, 32433,
    32711, 245792, 173674, 193235, 59409, 245963, 59439, 217099, 277997, 230876, 39475, 217116,
    144400, 20574, 39271, 163141, 249737, 25923, 9471, 9473, 28646, 221599, 52357, 48555, 85342,
    33980, 100597, 28589, 185677, 157600, 256878, 228208, 120361, 116145, 253249, 21041, 60244,
    93384, 224147, 39531, 229208, 272326, 71225, 102839, 48086, 241877, 207813, 263678, 59876,
    107506, 887, 166048, 59940, 95189, 145676, 168835, 70698, 204140, 70972, 171847, 25878,
    228869, 52410, 39857, 1573, 52777, 46233, 239919, 9219, 50029, 82921, 29426, 60377, 223839,
    21155, 91344, 60063, 33190, 110363, 217677, 217969, 116785, 198683, 60211, 245974, 77369,
    45973, 28746, 224141, 138220, 154787, 171943, 118172, 91498, 96051, 27734, 283521, 172180,
    147459, 71819, 120370, 29197, 236123, 266726, 268746, 248796, 29633, 184350, 26703, 55815,
    46327, 97566, 223458, 249937, 112484, 152585, 138829, 146548, 204204, 55505, 49655, 5072,
    4582, 29974, 23693, 168773, 21411, 85579, 143614, 141341, 168377, 129330, 83442, 151256,
    124013, 151896, 198830, 222204, 205006, 151934, 30036, 83519, 242019, 11722, 206746, 86216,
    92583, 22358, 182020, 211239, 124610, 30084, 76038, 229109, 131563, 189311, 157644, 47452,
    53025, 23077, 219432, 85915, 248102, 206789, 10628, 72666, 219441, 10707, 229567, 232132,
    199496, 222423, 11957, 185854, 63131, 193826, 63811, 124389, 2709, 224661, 248382, 185814,
    78174, 105238, 284813, 12528, 266741, 246132, 272373, 62802, 156811, 171921, 131985, 211922,
    147309, 96756, 96781, 203459, 96807, 40371, 124826, 199741, 252522, 62914, 231346, 199381,
    2966, 23706, 199429, 37865, 124563, 116218, 21242, 151359, 1945, 224497, 72432, 205950,
    169228, 96355, 2033, 53343, 223974, 93441, 26519, 171992, 168097, 85835, 61945, 224298, 2214,
    11159, 32521, 151487, 10491, 151494, 129153, 185109, 61998, 122375, 137800, 166667, 152110,
    241928, 271275, 166536, 121457, 247995, 167193, 224369, 123429, 231440, 172038, 112113, 55893,
    165763, 241398, 112164, 169336, 53735, 13137, 102926, 163470, 214347, 141578, 54012, 111610,
    259074, 13362, 214501, 75555, 158790, 266298, 40991, 76305, 259321, 168865, 102448, 136130,
    112506, 112539, 249918, 2935, 62906, 13645, 75000, 102191, 5157, 249722, 60735, 142877, 77422,
    96296, 40437, 76178, 147448, 77203, 79708, 91429, 110689, 271455, 40105, 34026, 217257,
    137089, 219563, 230265, 122532, 95241, 86306, 169561, 83582, 175453, 130438, 231494, 163429,
    172079, 169434, 83828, 72286, 86742, 172625, 4602, 62998, 302987, 272405, 34422, 303004,
    93162, 141761, 303010, 208757, 132231, 244054, 269414, 186192, 64313, 272476, 186340, 108669,
    284818, 256559, 64805, 303037, 98274, 64972, 221896, 272495, 302679, 208976, 159500, 132596,
    186441, 169915, 245507, 303051, 190751, 98695, 274593, 98736, 284882, 303069, 98778, 91904,
    272553, 246589, 204224, 225782, 301985, 182642, 170088, 290413, 272617, 268678, 233243,
    174226, 5990, 172895, 157108, 174241, 112746, 56189, 250310, 88247, 233308, 112824, 250344,
    303076, 160255, 303103, 186662, 222244, 303115, 73569, 252670, 194817, 272687, 88332, 228517,
    197275, 181612, 56327, 15578, 303126, 113108, 6486, 235381, 283773, 203809, 66779, 56744,
    272796]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [265336, 303148, 164657, 16100, 262267, 133687, 78588, 203912, 203932, 16147, 235651, 303153,
    283128, 286443, 261032, 149049, 244486, 279346, 34699, 277447, 155806, 303179, 228582, 267366,
    288859, 88988, 284436, 303193, 272927, 272947, 272981, 57534, 201675, 138071, 213027, 215543,
    243135, 153405, 303211, 302472, 7579, 270229, 155863, 270240, 273008, 303218, 243158, 273052,
    303233, 134381, 38276, 275985, 285080, 285051, 234118, 173231, 276576, 44536, 303251, 282212,
    285107, 173260, 149683, 231658, 153554, 303266, 114750, 303286, 161843, 303306, 177821, 31352,
    179901, 260935, 177922, 273180, 149883, 303316, 7960, 273190, 273203, 303332, 303345, 78830,
    303366, 78842, 171154, 267643, 121221, 267673, 294728, 161924, 273225, 161950, 44881, 118462,
    273933, 303389, 218436, 58198, 216775, 255778, 175101, 99017, 99031, 183979, 303403, 288090,
    190328, 227335, 178223, 285064, 162497, 90646, 270784, 241542, 35433, 178246, 243711, 78921,
    78937, 262983, 227535, 234442, 121321, 303420, 270852, 222900, 284985, 295929, 45168, 298326,
    249747, 156171, 303437, 303441, 293871, 303463, 227830, 127864, 271198, 273353, 258661, 90925,
    174660, 298344, 183428, 46957, 303476, 227943, 286043, 165348, 247830, 74414, 171677, 285010,
    150536, 115695, 58781, 256008, 120266, 150678, 268726, 303490, 228846, 69854, 273486, 302724]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [8111, 207105, 79153, 92295, 35862, 25465, 32238, 8235, 20241, 28277, 25473, 33434, 58987,
    51630, 20340, 76743, 39187, 47112, 198005, 523, 92355, 104152, 36627, 79842, 217488, 51843,
    224069, 25361, 76935, 27459, 75852, 224028, 118187, 26044, 145164, 95177, 253508, 75031,
    222169, 33230, 198509, 192610, 59316, 116003, 51831, 82740, 115882, 20504, 59195, 123149,
    230825, 52866, 192629, 9367, 230699, 224166, 51737, 624, 47209, 203333, 122328, 29106, 71009,
    196907, 29453, 93285, 27661, 203491, 1209, 60169, 47233, 60330, 79192, 96246, 47393, 247963,
    184464, 213634, 21140, 84866, 145554, 60439, 180765, 118311, 35199, 20807, 108575, 154772,
    118221, 74849, 25966, 52938, 76969, 20911, 21301, 75882, 93075, 52267, 81953, 31970, 102849,
    131798, 145751, 100636, 11737, 53099, 219632, 83615, 105161, 129801, 55361, 72264, 203440,
    81162, 124542, 119274, 151133, 70680, 70802, 52927, 25972, 75959, 165821, 46270, 258752,
    49988, 218702, 137204, 1756, 31995, 96104, 104639, 51189, 218221, 241252, 128410, 95526,
    30112, 123902, 157652, 107538, 94643, 10169, 27833, 157666, 224394, 163351, 61595, 86383,
    136773, 13131, 222747, 112183, 124754, 97351, 152258, 112431, 219515, 41004, 93252, 96789,
    169483, 147692, 224960, 29406, 29957, 37808, 83083, 59821, 21220, 104595, 1052, 109952, 93349,
    47340, 151169, 145392, 36592, 218207, 203344, 1317, 198804, 143747, 94474, 9106, 60738, 3166,
    151860, 21729, 243983, 107602, 173732, 10086, 145766, 85638, 50193, 53200, 254051, 223906,
    26504, 216327, 84950, 175426, 40502, 2340, 2387, 207420, 224304, 172012, 61496, 53598, 180286,
    146201, 231007, 10685, 224352, 35968, 173858, 173878, 11864, 86324, 118709, 55864, 230885,
    94686, 35334, 254094, 54806, 86949, 3933, 30499, 50232, 55386, 194332, 242095, 23621, 248742,
    224917, 23641, 224937, 138791, 197678, 86082, 72290, 199370, 182239, 232189, 63553, 239943,
    130893, 22925, 37826, 37159, 158947, 137430, 235185, 273551, 14990, 98764, 283644, 284359,
    299124, 65884, 148427, 98885, 170152, 284765, 170312, 170327, 225961, 112863, 284905, 283700,
    186753, 239969, 286018, 260832, 216659, 257144, 67268, 283820, 287236, 89684, 190223, 215582,
    188799, 171030, 161763, 127059, 127084, 303513, 277617, 277278, 276012, 7903, 171118, 44818,
    149940, 175080, 273840, 18077, 210462, 303534, 285141, 18854, 118480, 162789, 178602, 153784,
    212465, 174704, 69566, 183503]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 20101, 47095, 178, 75812, 69968, 198461, 27380, 25824, 92304, 20559, 184045, 20368, 109813,
    211194, 82955, 35942, 243918, 31691, 51871, 36569, 59635, 240178, 49828, 274034, 229514,
    208244, 71187, 52370, 93053, 50923, 145459, 204608, 52654, 77158, 224213, 241834, 9886, 52199,
    60907, 136296, 53235, 22377, 214086, 281582, 11457, 179286, 55356, 143087, 156466, 37697,
    163786, 46514, 225460, 98319, 5818, 302760, 120959, 201367, 244181, 188754, 227132, 244384,
    228792, 69770]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47095, 94138, 141161, 118936, 51799, 198461, 123591, 92304, 27309, 51871, 25503, 85105, 96074,
    50, 20168, 20956, 258831, 204608, 74864, 20559, 59388, 36569, 21653, 47293, 116806, 91147,
    211194, 206989, 71187, 60013, 35942, 52654, 240178, 48536, 224213, 52199, 9917, 40474, 229514,
    96929, 248846, 242232, 199762, 20368, 60105, 9521, 9953, 1429, 93053, 75999, 50923, 145459,
    52754, 49828, 77158, 241834, 38919, 76921, 60506, 154861, 60907, 199444, 158511, 22377, 76249,
    145838, 119116, 230922, 13050, 173987, 230283, 144219, 2777, 55356, 37697, 73013, 112610,
    246160, 163786, 208244, 122054, 225456, 5818, 139855, 15837, 273439, 244181, 281264, 90339,
    227316, 270635, 171587, 228792, 69770]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 20101, 178, 75812, 184063, 8332, 20559, 25824, 258831, 50, 184045, 109809, 661, 213346,
    82955, 1903, 31691, 211194, 92793, 33483, 204608, 59635, 49828, 102045, 71187, 52370, 9550,
    50923, 45947, 82457, 120432, 184493, 157691, 172152, 274197, 72549, 74896, 53235, 3346,
    229514, 136083, 214086, 207393, 235086, 156466, 155050, 37697, 55468, 211980, 163786, 46514,
    98650, 87992, 244181, 187575, 255394, 243272, 302710, 171587, 297492, 228792, 69770]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [27260, 20101, 25270, 178, 47095, 94138, 136048, 25503, 20559, 258831, 50, 25824, 135849, 59388,
    213346, 74593, 1182, 104490, 35669, 20368, 45768, 175174, 249181, 82457, 76921, 229514, 61981,
    217266, 158515, 242232, 199762, 95827, 25847, 92793, 3095, 93053, 26338, 47344, 116075, 48536,
    77158, 52199, 157691, 60506, 1958, 154861, 60907, 151426, 48834, 257689, 224463, 96929, 97008,
    199560, 34150, 80901, 22590, 11528, 37697, 23967, 139669, 5818, 130057, 56272, 273439, 243272,
    202163, 190406, 171587, 297492]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [25270, 27260, 8111, 207105, 94138, 25465, 32238, 20241, 28277, 50, 35556, 118936, 51799, 74618,
    58987, 123591, 47603, 47095, 204108, 51787, 20340, 27309, 27452, 47112, 36627, 523, 52095,
    104156, 283, 76935, 224069, 25738, 224028, 79842, 135849, 253508, 77115, 45768, 51843, 26044,
    108782, 168710, 59388, 206989, 20368, 217488, 32867, 51831, 59195, 198005, 228207, 115999,
    79192, 74593, 175174, 116003, 93285, 36569, 224166, 35669, 93075, 1209, 9917, 20807, 213346,
    93053, 96042, 84866, 203491, 231427, 9367, 196907, 60439, 47233, 52199, 35199, 151133, 9953,
    25972, 145558, 49828, 48536, 77158, 20911, 224213, 151006, 52261, 137204, 100636, 23146,
    107538, 23467, 22590, 124793, 51737, 59821, 1052, 96246, 247963, 47344, 21386, 131135, 9162,
    76754, 122328, 116806, 38919, 145504, 192822, 198861, 258752, 249267, 131798, 218702, 155135,
    104639, 71290, 23044, 172012, 235038, 217266, 231007, 27833, 10645, 22455, 230922, 13131,
    86004, 83615, 21953, 3933, 112431, 63482, 49054, 152567, 242232, 112610, 14041, 21220, 104593,
    109952, 213634, 25966, 52927, 36592, 26338, 1317, 91336, 143755, 82457, 52522, 95273, 75077,
    9106, 76969, 207152, 165821, 157691, 249777, 60506, 1958, 154861, 243983, 60907, 95301,
    136660, 2185, 244807, 63060, 29565, 246236, 145838, 256541, 2340, 266615, 123921, 72641,
    29276, 276503, 51200, 146201, 110941, 154959, 10169, 241381, 10667, 35968, 219588, 13050,
    96943, 123179, 230885, 22537, 34150, 112212, 86949, 122471, 36231, 194332, 263700, 248742,
    224917, 174936, 219515, 23641, 82333, 224937, 147247, 266459, 80016, 37697, 197678, 11547,
    203440, 72290, 93252, 83320, 182239, 169501, 239943, 199762, 138887, 23714, 122054, 225088,
    223138, 257875, 284843, 23967, 301265, 139669, 284359, 139683, 142427, 299124, 273957, 5818,
    103719, 148427, 170152, 284765, 284598, 241065, 216659, 250931, 273439, 283923, 260119,
    134354, 303538, 127084, 303513, 256330, 243388, 276012, 7903, 171118, 204047, 115024, 68539,
    247606, 188108, 284951, 190406, 171587, 153784, 25065, 178640, 212465, 228035]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [79153, 25306, 20168, 35862, 76743, 92295, 20504, 92355, 20559, 92304, 27382, 224042, 118187,
    60013, 35942, 60169, 129801, 184464, 118221, 47293, 52866, 230825, 22377, 157652, 173858,
    163351, 53099, 228905, 116641, 123498, 115882, 51871, 396, 47209, 1429, 116075, 229514,
    229551, 116950, 86324, 118709, 103422, 23621, 11528, 146502, 81162, 124542, 232189, 118631,
    37826, 83083, 225456, 235185, 98838, 283644, 65884, 229897, 238540, 90339, 273840]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [79153, 25298, 20168, 20504, 92355, 213929, 92304, 224042, 118187, 20395, 229177, 8530, 156684,
    81946, 60169, 157652, 129801, 28476, 27375, 95160, 184464, 47293, 35942, 76957, 45784, 28798,
    180765, 120339, 112447, 123498, 115882, 95827, 25824, 396, 9210, 47209, 60013, 1429, 116075,
    77121, 60154, 145499, 52228, 165828, 229514, 30056, 22377, 71429, 229551, 54677, 103422,
    175505, 32548, 235560, 146502, 81162, 277929, 118631, 119274, 102192, 103554, 5291, 303560,
    98838, 283634, 229897, 238540, 285032, 258334, 153550, 281264, 106652, 90339]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [79153, 35862, 20504, 92355, 28476, 142818, 75031, 28798, 230825, 157652, 129801, 27375, 154772,
    123149, 203333, 184464, 118221, 180765, 1756, 163351, 81162, 95827, 25824, 396, 47209, 245984,
    1351, 52866, 230699, 232205, 102776, 95526, 180286, 54677, 116950, 86324, 123122, 116641,
    103422, 175505, 175539, 23621, 11528, 235560, 183774, 112578, 142585, 167278, 119274, 37826,
    102192, 103554, 137430, 235185, 303560, 98838, 283644, 200719, 201062, 258334]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25298, 28404, 213929, 81946, 8530, 20395, 142818, 229177, 27318, 115790, 95827, 28476, 45784,
    52228, 25824, 27375, 48735, 28798, 120339, 231798, 235019, 240440, 32548, 38859, 396, 9210,
    60013, 245984, 1351, 60154, 131077, 27538, 258729, 3131, 152027, 30056, 71429, 116437, 29623,
    54677, 116950, 105129, 203590, 179124, 181032, 103422, 175505, 175539, 242095, 93764, 183774,
    277929, 118631, 146693, 102192, 299165, 200719, 201062, 238540, 258334, 16969, 283946, 202281,
    90339, 78903]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25270, 8111, 94138, 79153, 92295, 240034, 35862, 32238, 50, 178, 33434, 58987, 123591, 228163,
    20273, 118144, 192610, 184045, 92355, 36627, 523, 51944, 9086, 222169, 136048, 75029, 129585,
    145164, 273876, 118187, 59154, 95827, 8492, 85194, 92793, 203333, 79192, 25847, 115882,
    116003, 25824, 230825, 59195, 249181, 213346, 92732, 230699, 74849, 123112, 123149, 96246,
    25966, 253534, 237494, 47393, 151189, 59635, 1903, 104490, 154772, 151048, 52927, 82457,
    203366, 122328, 9193, 20911, 60439, 165461, 21326, 3933, 31691, 51831, 84866, 1182, 145554,
    52866, 38810, 71705, 154378, 157695, 102849, 49988, 145766, 100636, 104639, 265522, 136083,
    96929, 219632, 105161, 4038, 97351, 151133, 47228, 50903, 36592, 91336, 52749, 77121, 216870,
    60738, 60506, 1958, 218702, 137204, 1756, 96104, 74896, 4835, 85638, 51189, 246236, 61981,
    10169, 166177, 35982, 157666, 53099, 224463, 34099, 13135, 191329, 158515, 157993, 72047,
    62162, 285320, 22590, 50233, 12352, 242095, 62685, 37697, 37073, 246389, 71594, 96795, 142585,
    169491, 111201, 12811, 211980, 55605, 59995, 21220, 21678, 184464, 118221, 76834, 93349,
    52894, 198804, 143755, 39780, 271067, 75882, 22225, 154861, 21729, 4790, 102776, 93581,
    146776, 241252, 173749, 3366, 120453, 146130, 207420, 231274, 172012, 61496, 79382, 40575,
    10685, 224352, 163351, 172323, 173878, 86332, 118709, 13050, 269040, 111414, 97008, 235047,
    96403, 80901, 135454, 112234, 116641, 259603, 54084, 138697, 263700, 23621, 219411, 34383,
    93252, 179170, 111955, 158800, 246020, 100719, 12825, 46481, 72371, 4723, 131551, 12976,
    55716, 303581, 175910, 200036, 14550, 137430, 273551, 276331, 23967, 207858, 98764, 242590,
    191846, 303590, 172762, 142427, 27020, 132953, 245222, 112863, 73603, 66367, 43386, 201062,
    6714, 215534, 287236, 187786, 262605, 7903, 46756, 171118, 267658, 175080, 298788, 273274,
    18077, 115189, 183156, 268420, 196074, 263026, 240029, 171587, 99870, 69566, 19687, 247861]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [207105, 20101, 75812, 28277, 20241, 20340, 20450, 76743, 280077, 253508, 224069, 224028, 27459,
    109809, 33483, 211194, 79842, 93285, 661, 1309, 76935, 51843, 104152, 135849, 21140, 25473,
    8332, 110280, 47313, 36130, 60330, 138313, 60473, 247963, 3095, 70802, 45947, 1351, 38875,
    1209, 283143, 180765, 29445, 118311, 46270, 96090, 95526, 243964, 254094, 222747, 112183,
    144219, 224937, 203440, 81162, 47211, 70873, 27661, 9550, 213634, 50923, 82955, 203344, 32895,
    93075, 165821, 258752, 102045, 259509, 135402, 216327, 48738, 84950, 116874, 260734, 107538,
    82289, 191237, 224394, 131600, 86383, 55864, 95351, 32859, 35342, 269148, 248742, 224917,
    167278, 239943, 37826, 23714, 158947, 14169, 303602, 237922, 282588, 269521, 42120, 284359,
    132903, 170312, 216659, 89528, 244181, 275351, 187575, 190223, 188799, 285681, 302710, 141086,
    202274, 106600, 90340, 273840, 253096, 303534, 174608, 286364, 303625]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [207105, 25786, 28277, 45689, 20241, 20340, 20450, 25473, 224069, 47112, 45768, 253508, 283,
    74593, 20586, 150825, 198509, 228207, 79842, 93285, 9367, 76935, 28476, 26020, 51843, 104156,
    135853, 175174, 35669, 396, 93053, 47344, 1209, 224166, 273750, 145747, 27371, 26044, 59821,
    247963, 213634, 52654, 76969, 29106, 118311, 46270, 137185, 254051, 138313, 95526, 169250,
    107538, 48834, 54677, 222747, 199560, 112183, 276383, 55361, 81162, 20807, 21333, 47211, 1052,
    116051, 218207, 1317, 1351, 25972, 76754, 48534, 198748, 165821, 223906, 84950, 175426,
    145840, 217266, 86383, 55864, 32859, 194283, 35334, 254094, 297704, 112212, 86949, 112431,
    248742, 224917, 23643, 197678, 169483, 182239, 167278, 239943, 199762, 37826, 23714, 83083,
    83977, 139669, 103719, 98853, 170304, 170327, 130057, 186699, 216659, 250931, 273439, 258334,
    303634, 190223, 188799, 127084, 303513, 227081, 273840, 195972, 303534]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31662, 32218, 109775, 75812, 28277, 45689, 25786, 20450, 27459, 20681, 280077, 31810, 109809,
    8285, 8332, 224069, 8563, 51786, 33483, 196975, 661, 1309, 102830, 115850, 25361, 74593,
    135853, 47313, 231963, 38984, 59069, 118604, 28476, 82268, 1351, 76754, 32895, 31973, 46270,
    268316, 231836, 254094, 222747, 80663, 81162, 21333, 47211, 70873, 9550, 59721, 203344, 82861,
    1653, 52302, 198738, 35964, 83398, 258753, 61217, 96090, 3276, 259509, 130350, 3422, 260734,
    61481, 80620, 268335, 131600, 217307, 214408, 35342, 297704, 204786, 22594, 12250, 169483,
    167278, 37826, 30631, 83083, 83977, 42120, 274432, 132903, 303656, 186699, 291145, 216659,
    238539, 273811, 133866, 303678, 89939, 141086, 101905, 192482, 173581, 302971]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [207105, 32218, 25786, 20294, 70028, 45689, 20450, 115790, 280077, 91148, 229177, 283, 8285,
    51786, 79837, 196975, 29445, 59111, 109809, 185597, 74593, 228207, 104152, 26020, 396, 93285,
    59069, 135853, 175174, 50890, 75069, 20985, 1192, 82268, 27375, 93053, 47344, 52302, 198748,
    196907, 120339, 213109, 217266, 38994, 54677, 136333, 86004, 118604, 28476, 51843, 245984,
    70873, 110012, 110371, 26066, 1317, 1351, 76754, 116814, 174735, 35964, 273750, 31973, 61885,
    236109, 60845, 207187, 221695, 205008, 254051, 166160, 198080, 229505, 244447, 94543, 165842,
    260734, 152122, 23187, 29068, 11346, 122589, 199560, 276383, 22594, 12250, 142723, 224917,
    132103, 23643, 183774, 203440, 182239, 141696, 83977, 64139, 298660, 42120, 139669, 103719,
    98853, 170101, 303680, 66261, 130057, 186699, 67309, 149137, 126478, 303678, 285681, 89939,
    141072, 190442, 107272, 273449]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [25270, 8111, 94138, 32218, 207105, 32238, 50, 45689, 115790, 25786, 47603, 123591, 204108,
    47112, 104152, 283, 81946, 8528, 217488, 45768, 51944, 77115, 31701, 51843, 25503, 74593,
    228207, 75031, 136048, 52095, 31811, 20273, 8492, 206989, 51787, 396, 196967, 150825, 25824,
    32361, 168710, 59187, 135853, 115999, 106, 27375, 229177, 129585, 59111, 273876, 93285, 32867,
    26020, 213346, 231427, 9367, 28476, 175174, 196907, 95827, 96246, 123112, 224166, 77828,
    151006, 20807, 151133, 151048, 27726, 253534, 245984, 118221, 70941, 48534, 271067, 110078,
    27538, 120339, 52522, 25972, 85549, 198748, 21326, 104639, 217266, 253993, 10645, 29068,
    246389, 71594, 26066, 26338, 39549, 1182, 1351, 47344, 143755, 82457, 52654, 95273, 75077,
    76969, 211919, 165821, 154378, 60504, 77865, 4790, 74896, 189738, 213109, 166160, 138313,
    265522, 276503, 194250, 110941, 94643, 10169, 241381, 29623, 38994, 146220, 10685, 35968,
    123122, 84980, 136333, 11346, 112138, 13135, 86004, 191329, 142277, 242095, 23621, 49054,
    154184, 242232, 142585, 169491, 155375, 62881, 12827, 185995, 21333, 27661, 76834, 50903,
    145392, 1317, 1192, 131135, 8975, 76754, 207152, 198860, 157695, 3131, 258752, 84860, 1958,
    218702, 86127, 60845, 146721, 155133, 1756, 60907, 274034, 218969, 191175, 53167, 95301,
    22277, 207187, 11014, 254051, 41209, 40474, 129952, 246069, 152035, 235019, 94543, 206639,
    266615, 172012, 235038, 229279, 72641, 152122, 91559, 79382, 131593, 163518, 189949, 248697,
    54677, 13050, 224463, 96929, 166725, 214408, 111366, 123179, 122589, 230887, 22537, 199834,
    97008, 72705, 290727, 135877, 83611, 105129, 22590, 86949, 240440, 142723, 87274, 36231, 4038,
    175505, 175539, 13918, 194332, 13357, 96547, 175378, 263700, 248742, 224917, 62735, 174936,
    23643, 266459, 11547, 27939, 152567, 183774, 96729, 111955, 185530, 245501, 83320, 182239,
    41536, 199762, 224672, 94751, 97757, 102192, 83977, 141726, 159015, 159482, 14637, 152839,
    284843, 23967, 303708, 299165, 242590, 73345, 191846, 176470, 164411, 139669, 258008, 142427,
    259350, 132945, 103719, 170101, 303713, 254576, 125569, 172901, 130325, 298472, 231057,
    130057, 186699, 160331, 170362, 43386, 201062, 241065, 292852, 273439, 126478, 154276, 157302,
    202009, 256330, 44602, 161812, 7903, 261370, 255720, 115024, 121255, 288481, 195972, 262704,
    119675, 127353, 78903, 171587, 196225, 25065, 273449, 228022, 228035, 253816, 203093, 171760,
    100146]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [27260, 79153, 20340, 28404, 192610, 523, 47095, 35556, 58987, 20586, 92355, 20368, 20241,
    253508, 76935, 222169, 28277, 59069, 79842, 51831, 26044, 59388, 36627, 123149, 230825, 27452,
    118187, 1209, 216870, 60439, 194221, 35199, 48834, 79192, 8527, 154772, 203333, 59612, 20911,
    35669, 4835, 100636, 95526, 231007, 27833, 112183, 14041, 8431, 224069, 1052, 47393, 247963,
    109952, 47228, 93053, 75069, 52927, 84866, 39780, 151189, 145554, 122328, 192820, 60738,
    249267, 49988, 137204, 102776, 91248, 241252, 144101, 136083, 169250, 118275, 180286, 230922,
    86324, 34150, 116641, 103422, 4138, 259603, 112431, 93252, 112578, 167278, 239943, 46481,
    137430, 273523, 139683, 5818, 170304, 170327, 205400, 112863, 94835, 216659, 262605, 243388,
    253027, 171118, 68539, 239763, 190406, 153784]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [25298, 27260, 49897, 32242, 28387, 70028, 118936, 92698, 27318, 35517, 91148, 35556, 70215,
    28277, 51799, 20586, 47095, 224028, 20368, 76935, 51831, 26044, 36627, 79837, 20395, 59388,
    224213, 79842, 1209, 36721, 194221, 35199, 124793, 20241, 79192, 27452, 27460, 36569, 48735,
    1052, 121693, 9953, 93053, 45784, 116003, 9210, 104593, 247963, 109952, 84864, 21386, 50136,
    145558, 20911, 35669, 21196, 52199, 52228, 258729, 49988, 91248, 144101, 281577, 231007,
    154959, 27833, 121502, 119038, 230922, 219588, 179124, 4138, 112431, 32548, 224937, 93252,
    112610, 118631, 138887, 205173, 284637, 257875, 284850, 94835, 266484, 243388, 253027, 68539,
    202281, 68671, 239763]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [240034, 49897, 47950, 32242, 28387, 70028, 192610, 92698, 91148, 51799, 20294, 70215, 32690,
    75823, 92355, 184063, 8285, 145129, 20368, 59154, 109918, 118187, 82268, 203333, 39780, 49568,
    20911, 35964, 230825, 4835, 59069, 38859, 8431, 118604, 79837, 92793, 154772, 249181, 93053,
    131110, 174735, 34099, 158515, 116003, 36627, 33290, 50890, 109952, 203344, 20985, 1464,
    203366, 228317, 59612, 145554, 145499, 60738, 1978, 137204, 102776, 144101, 136083, 231274,
    194439, 138414, 55878, 235047, 116641, 12250, 79989, 50233, 93253, 158800, 141696, 205173,
    303736, 298926, 94835, 68671, 239763, 210511, 104015, 190442]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25298, 27260, 49897, 240034, 25470, 47950, 70028, 118936, 28387, 32242, 92698, 192610, 27318,
    35517, 91148, 32690, 28277, 51799, 35556, 145129, 47095, 20368, 36637, 36551, 20395, 33290,
    194221, 4835, 118604, 118187, 20715, 82268, 79837, 121693, 93053, 45784, 174735, 102776, 8285,
    59069, 20644, 48735, 9953, 1464, 203366, 92495, 131110, 145558, 20911, 21196, 60738, 231007,
    27833, 29650, 228898, 179258, 235047, 12250, 179124, 132103, 213623, 141696, 205173, 97967,
    284637, 298926, 266966, 266484, 253027, 298557, 68671, 239763, 192520]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [31662, 92295, 20130, 84738, 240034, 35862, 25361, 36333, 138004, 154026, 81912, 204303, 20450,
    33432, 277975, 25403, 165419, 51160, 75029, 154323, 130963, 48383, 28345, 145164, 70105,
    59081, 8563, 70463, 59144, 8492, 116003, 79323, 31784, 20716, 36637, 8520, 70163, 59169,
    32676, 217458, 109833, 94163, 20599, 198545, 33483, 59316, 273876, 198022, 39446, 100245,
    214128, 190689, 9040, 121711, 100225, 193235, 79593, 280354, 150943, 142818, 49562, 51958,
    104595, 123149, 168835, 47393, 91344, 28893, 116241, 211166, 100269, 173764, 59688, 59995,
    145676, 50136, 154811, 217969, 82955, 70596, 174832, 151038, 145452, 221582, 9425, 189016,
    93075, 10058, 198633, 39573, 76020, 116140, 22186, 151790, 1653, 120044, 165682, 128231,
    230825, 59721, 221536, 110241, 151048, 203260, 25640, 84866, 45965, 82861, 77046, 20921,
    28798, 165461, 118311, 118614, 180378, 21041, 21463, 30020, 102830, 39780, 76147, 123826,
    36721, 85638, 158182, 286390, 61322, 83398, 269248, 83420, 258753, 138466, 253944, 166610,
    40437, 218969, 86169, 175259, 206615, 181916, 131179, 53167, 77450, 197087, 239394, 269295,
    158171, 213658, 213483, 146054, 240427, 54399, 152061, 48791, 246236, 2333, 35922, 10134,
    110525, 135338, 54522, 231836, 241422, 152164, 36940, 31973, 266633, 141306, 157691, 131262,
    96296, 83450, 185762, 232195, 60549, 185085, 109427, 96088, 124022, 92750, 246041, 31995,
    96104, 145998, 268316, 269350, 95298, 40044, 276492, 196374, 11093, 229489, 48738, 229505,
    29565, 110673, 37208, 74953, 30106, 2351, 71438, 77513, 151502, 61481, 80620, 23079, 61496,
    173955, 80311, 166667, 271275, 96315, 157831, 91559, 40546, 37325, 224369, 54653, 30253,
    108621, 172359, 71506, 204775, 208468, 96403, 244604, 62534, 96615, 229615, 5015, 63414,
    72945, 111742, 4401, 204341, 147199, 252743, 131751, 245043, 41070, 169655, 224265, 60713,
    104620, 224527, 71790, 91409, 204453, 77937, 204464, 198080, 53532, 138349, 152078, 142905,
    77257, 10491, 219432, 53049, 110839, 38984, 154974, 10549, 26656, 188324, 241428, 75410,
    289876, 116206, 120719, 268547, 131600, 217307, 78007, 29327, 107773, 81978, 35342, 219043,
    303746, 117033, 83611, 211371, 303768, 92864, 83641, 158265, 303783, 204824, 63192, 143812,
    222656, 55043, 37464, 12217, 87313, 22640, 163937, 62453, 120754, 145030, 124469, 51036,
    138748, 100944, 285966, 63462, 141643, 4309, 193516, 26913, 61759, 111808, 62685, 111863,
    147247, 112506, 246389, 91724, 97620, 246020, 184532, 253844, 62872, 155364, 11612, 269333,
    29238, 265522, 156757, 234940, 71934, 288708, 111319, 118709, 86355, 224463, 121504, 118734,
    191469, 165763, 199523, 224560, 254094, 80663, 91609, 135454, 183712, 184604, 3623, 78057,
    158299, 12124, 101787, 37455, 97243, 169100, 249421, 166773, 191472, 92608, 128358, 22590,
    22594, 124420, 260431, 189957, 189059, 280385, 55357, 83197, 259603, 131703, 152308, 274138,
    143172, 40851, 242180, 123679, 232474, 72907, 146431, 13507, 61764, 172625, 152606, 245501,
    48701, 199743, 121652, 63550, 63553, 158463, 13601, 122648, 12825, 199402, 87406, 81195,
    124845, 30631, 138869, 5157, 122054, 261376, 230456, 185109, 271522, 268335, 34078, 85971,
    97039, 61630, 54936, 29809, 83168, 41367, 104770, 221644, 40241, 147048, 235086, 111076,
    54084, 112349, 142912, 12401, 185951, 185417, 253757, 174940, 141665, 123476, 32566, 73065,
    87177, 158862, 30677, 32127, 299054, 230301, 269386, 132177, 64242, 125049, 166806, 303806,
    141765, 208750, 105537]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [191521, 269398, 269414, 303736, 269440, 269456, 139316, 216485, 303822, 92890, 164169, 225261,
    276102, 221875, 236845, 142376, 144765, 303824, 303847, 167416, 263851, 141836, 216515,
    269503, 125240, 98131, 200222, 132357, 269516, 5471, 266822, 33041, 287615, 241043, 47835,
    303863, 14750, 264059, 176300, 220087, 303885, 65222, 148099, 274532, 191779, 159673, 248024,
    169884, 200508, 303897, 221911, 302317, 190751, 207858, 106348, 302333, 191844, 46575, 106381,
    148358, 132899, 27020, 184122, 286297, 81410, 253725, 272607, 269119, 191914, 200757, 233278,
    167542, 292005, 66109, 303917, 300668, 244121, 112746, 174982, 194766, 197540, 221925, 33078,
    229716, 231754, 128495, 66148, 226009, 73569, 73613, 66329, 27047, 198216, 303928, 262100,
    42710, 220256, 269657, 93994, 303947, 164591, 269718, 269734, 269753, 160460, 220350, 113043,
    140108, 269820, 212331, 56639, 303961, 113178, 257115, 176945, 176966, 291114, 43442, 259875,
    113312, 189434, 191046, 201142, 34666, 276548, 78567, 195047, 254765, 238440, 303972, 257389,
    15974, 193408, 16032, 126172, 299407, 256574, 6848, 248032, 43596, 133663, 197808, 43674,
    201306, 148916, 302435, 148961, 269904, 153284, 153356, 195278, 160761, 278498, 259973,
    238539, 198312, 303985, 43923, 155804, 304012, 226466, 252948, 304027, 273632, 149183, 242962,
    271224, 33104, 113783, 197337, 95774, 113833, 73789, 269987, 270006, 89077, 270016, 187376,
    243004, 270060, 195420, 270074, 89153, 252486, 174486, 304039, 27093, 44099, 165611, 255184,
    210056, 270195, 17002, 187575, 270229, 190209, 270240, 44230, 119488, 57792, 142099, 304056,
    121113, 234064, 264669, 201808, 201862, 251246, 187706, 244497, 245729, 295859, 304069,
    195766, 130229, 38311, 17382, 221078, 263546, 24746, 291623, 304081, 270358, 256862, 270384,
    149706, 255550, 17566, 153588, 161825, 304097, 304126, 260281, 285700, 177837, 153669, 261368,
    44745, 74105, 270463, 164983, 177964, 215802, 137910, 78830, 141086, 90261, 268966, 57992,
    202202, 177973, 270518, 253065, 267658, 270540, 279454, 8068, 275521, 260993, 127292, 202329,
    98930, 68620, 270604, 171252, 90377, 202362, 167095, 230067, 304143, 190328, 304151, 90508,
    262813, 171454, 165181, 270678, 178113, 162305, 210561, 304168, 296441, 267782, 270760,
    162491, 193138, 270780, 150014, 134936, 196803, 304177, 192482, 150081, 270885, 207606,
    267820, 127729, 268444, 304194, 99651, 123027, 222155, 234631, 205861, 101999, 197900, 45387,
    153784, 19497, 150364, 90925, 90933, 304222, 285153, 183445, 69566, 304227, 270972, 207692]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 20081, 74541, 69901, 25286, 198454, 35171, 69946, 123719, 115850, 168006, 204110, 75798,
    118144, 8235, 8248, 234889, 109809, 76743, 95475, 109794, 75812, 168018, 115876, 207898, 8332,
    115831, 51710, 25473, 109775, 178, 36340, 28386, 25533, 153972, 20356, 79252, 120006, 82226,
    59241, 304253, 222355, 154549, 35597, 36384, 25442, 47592, 36460, 142179, 115915, 48032, 8925,
    136048, 20426, 95151, 661, 8455, 71705, 154622, 25587, 51871, 52413, 81930, 80457, 204587,
    80254, 237494, 243893, 523, 110280, 39900, 38814, 83011, 21483, 110292, 9936, 21348, 85342,
    52370, 184084, 109952, 52894, 1309, 39694, 207718, 33590, 261145, 181032, 77369, 47313, 47228,
    100351, 46178, 47432, 1453, 151189, 151204, 70831, 52866, 27531, 239919, 2030, 50186, 13011,
    3308, 137075, 116457, 231274, 155244, 116641, 37564, 158386, 33873, 206382, 129390, 136270,
    72869, 152370, 242073, 130805, 97730, 22136, 48727, 96178, 118221, 70925, 70802, 52927,
    137815, 52749, 82425, 85356, 1594, 1361, 168827, 156500, 172154, 71798, 107602, 291309, 23002,
    131185, 218221, 219341, 180637, 156893, 193688, 52988, 173749, 3334, 29211, 26519, 61028,
    144987, 244807, 95526, 40502, 54437, 79889, 260734, 151508, 110529, 248151, 37269, 10595,
    75404, 230497, 47789, 101822, 3905, 78093, 55181, 214450, 204305, 12282, 46373, 191380,
    158641, 107946, 12416, 26880, 96581, 274229, 41445, 72927, 39039, 244816, 223103, 130598,
    237559, 83283, 112413, 175378, 265599, 155050, 41004, 86666, 96747, 12737, 93512, 252522,
    29957, 55605, 2966, 37809, 49121, 62973, 41829, 72371, 46514, 15219, 272237, 191897, 46595,
    269630, 125920, 285502, 27069, 209516, 229841, 302887, 142004, 274879, 50455, 254811, 272005,
    245854, 304256, 81566, 170614, 259946, 173126, 266115, 279346, 279372, 160772, 126392, 275924,
    114230, 149252, 304284, 291606, 302494, 290055, 262582, 188799, 266188, 237365, 295918,
    295086, 235523, 44886, 285141, 267839, 221370, 294882, 108456, 241597, 227715]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [94138, 79153, 25240, 76646, 142196, 213071, 20695, 25344, 173481, 102643, 31691, 33230, 25824,
    74734, 115822, 207907, 204568, 26136, 114, 27661, 52597, 145392, 122328, 60439, 110095, 11001,
    37647, 146610, 198508, 224069, 49496, 60473, 48555, 50923, 145415, 96074, 28621, 59892,
    166048, 103107, 40393, 71278, 216327, 285918, 83696, 193814, 203610, 2777, 62341, 175678,
    224831, 208580, 2897, 86761, 232323, 83388, 214937, 250267, 193323, 113746, 134236, 302651,
    121969]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [94138, 35541, 213071, 20695, 70317, 59010, 173483, 223015, 58987, 31691, 33230, 25824, 70584,
    185656, 74734, 118187, 145554, 203226, 280077, 39666, 203333, 145392, 122328, 59892, 207986,
    60439, 175678, 118371, 146610, 224069, 49496, 48555, 70873, 249181, 9550, 52479, 50923,
    203344, 71225, 198804, 241245, 166048, 96223, 40393, 216327, 61962, 229117, 100555, 10667,
    131441, 285918, 184459, 124389, 203610, 2777, 62341, 182203, 208580, 108872, 13966, 152361,
    37647, 62886, 2935, 104263, 130893, 232323, 23693, 87163, 83388, 120885, 212677, 43861,
    134236, 275487, 76623]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [8339, 142196, 8443, 20695, 207907, 275729, 70317, 102643, 223015, 173481, 9028, 33230, 47151,
    25611, 74734, 36686, 59940, 49475, 52129, 280077, 39666, 80264, 204568, 130387, 103107,
    259555, 115822, 198508, 203226, 185607, 38764, 9065, 21120, 76109, 52597, 145392, 207986,
    82993, 110095, 198044, 285918, 62580, 118371, 146610, 49496, 192727, 71202, 60473, 70873,
    50923, 145629, 77121, 70502, 96223, 2049, 71278, 130555, 61962, 47454, 172024, 241390, 173974,
    175678, 77642, 123235, 138446, 2897, 112465, 97582, 100708, 86761, 62886, 130893, 41613,
    250267, 84389, 304294, 67116, 295378, 201539, 113746, 114241, 134236, 226974, 153487, 295957,
    260952, 121969, 181427]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [94138, 47951, 35541, 275729, 70317, 166041, 173483, 49475, 58987, 31691, 203226, 25824, 8443,
    198508, 223967, 52129, 38764, 80264, 145554, 130387, 59940, 115822, 185656, 39666, 203344,
    145415, 207986, 241245, 36686, 198044, 40094, 175678, 118371, 59069, 280077, 245974, 192727,
    74804, 70873, 249181, 116773, 102906, 9065, 1529, 50923, 71225, 77121, 40393, 61271, 130555,
    61962, 229117, 123638, 102788, 124389, 224831, 108872, 13966, 2897, 72264, 62886, 43861,
    201539, 114241, 134236, 226974, 162755]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [81903, 94138, 32218, 115850, 35171, 39180, 207898, 74697, 118144, 109775, 92355, 58987, 192610,
    204108, 28386, 47592, 75798, 184045, 107449, 25533, 166041, 115876, 231877, 25579, 51710,
    8235, 36340, 25824, 109809, 59241, 115915, 26039, 79192, 36439, 153972, 717, 51875, 203226,
    184063, 79252, 51944, 178, 31691, 118187, 222169, 92793, 70317, 223967, 263661, 80266, 223825,
    171943, 52866, 59409, 144400, 136048, 102837, 70831, 95912, 166518, 229196, 661, 207720,
    75882, 51786, 79306, 71062, 71225, 92732, 108604, 222639, 52444, 221557, 38929, 523, 9936,
    39666, 109952, 39900, 198804, 1903, 85416, 76894, 273745, 228282, 280077, 77369, 154772,
    96178, 70873, 93368, 151219, 77121, 71705, 145499, 70584, 123842, 21326, 203333, 184464,
    47228, 47432, 8988, 52749, 1594, 157604, 80435, 143735, 145325, 47233, 237494, 245974, 93376,
    249181, 118221, 107506, 207986, 241245, 110099, 83011, 243893, 169228, 241928, 75404, 173878,
    116218, 9219, 154787, 9065, 76109, 1529, 203344, 168773, 145629, 96051, 239919, 10289, 138524,
    154861, 107602, 72549, 74896, 10087, 217234, 145766, 100636, 104639, 198044, 156893, 266726,
    166160, 146863, 231274, 48808, 271504, 86246, 123638, 131441, 224352, 55878, 86409, 40619,
    119212, 108872, 72869, 72192, 61681, 100971, 47313, 21678, 25937, 52894, 74849, 116806, 38810,
    141341, 131137, 10817, 137204, 1748, 232093, 193688, 76231, 173749, 61962, 2252, 122414,
    172257, 222704, 61444, 229117, 110766, 207393, 110529, 72624, 180286, 102788, 35982, 163351,
    172323, 175323, 13050, 112127, 157940, 235047, 11436, 97187, 2606, 54947, 55001, 13242,
    208649, 100935, 122456, 129390, 143596, 224831, 105268, 206443, 77674, 34337, 81125, 144694,
    237559, 62715, 97484, 155050, 72264, 232283, 219411, 112539, 118371, 49121, 4710, 22136,
    165489, 145554, 204435, 224511, 10879, 4835, 110574, 61271, 180637, 175270, 11086, 86216,
    3366, 85835, 110697, 11159, 257570, 116457, 151508, 119116, 85879, 29633, 157666, 184459,
    230265, 252261, 86332, 269040, 96929, 222423, 194439, 172403, 268341, 11957, 94229, 222747,
    219632, 172468, 194460, 158515, 72047, 63146, 13216, 271280, 34166, 112271, 48926, 175657,
    158277, 2615, 102427, 63173, 75508, 221625, 12164, 211387, 92599, 53872, 103279, 212559,
    117169, 55958, 55181, 182299, 138699, 136270, 240280, 26880, 61666, 13966, 274229, 41445,
    63424, 72927, 96651, 175359, 130801, 223101, 304318, 83283, 41004, 86670, 49073, 29906, 72286,
    155335, 34383, 33954, 154199, 97642, 22102, 55605, 83951, 72371, 46514, 155381, 249722,
    203477, 304328, 225169, 303602, 268821, 174962, 274281, 304347, 184651, 184157, 105852, 14336,
    185537, 94798, 242419, 269088, 207488, 304353, 5548, 132667, 225559, 304377, 266862, 274522,
    268854, 106165, 207516, 191728, 176346, 274607, 172762, 142427, 85054, 209253, 269630, 140009,
    194886, 170413, 92917, 271576, 133349, 295310, 186876, 43174, 56686, 195006, 304397, 43861,
    126392, 277447, 284730, 113580, 273811, 89011, 226616, 291492, 188933, 271631, 292239, 217762,
    126682, 296318, 149404, 266188, 237365, 210335, 68488, 7977, 295086, 190969, 130299, 121223,
    266078, 106630, 234273, 252597, 74172, 171390, 171438, 299031, 178094, 251511, 213821, 221205,
    258576, 271670, 215947, 106838, 184262, 270784, 304400, 45086, 118880, 31594, 108456, 107103,
    135064, 248127, 127906, 243840, 253227]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [20081, 16, 74541, 69901, 8111, 224028, 173483, 109794, 69946, 75812, 115831, 28315, 25473,
    198454, 168018, 95475, 213071, 35597, 35541, 76743, 36460, 8248, 8925, 492, 33230, 222355,
    52370, 60439, 887, 8455, 59187, 122328, 27531, 74837, 168006, 8332, 25611, 110280, 151133,
    120361, 9550, 1309, 91336, 143755, 198658, 151018, 131002, 21729, 208244, 97730, 87163, 27459,
    48555, 60377, 52479, 70802, 151189, 85356, 85625, 20911, 80457, 39832, 109559, 151879, 131185,
    219341, 95526, 145801, 40502, 11813, 100555, 10667, 208580, 12416, 36022, 242073, 37647,
    244816, 242095, 2935, 130893, 29957, 23693, 62973, 41829, 185201, 83081, 96926, 112049,
    284882, 191897, 279708, 274879, 148825, 160772, 144013, 149361, 201889, 290055, 188799,
    202210, 76623, 293810, 227715]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [20085, 16, 69901, 8111, 25270, 75812, 123591, 50, 173483, 224028, 109794, 203180, 45689, 35597,
    272314, 32238, 35541, 51756, 8285, 492, 59187, 51425, 203202, 8332, 151133, 91336, 52357,
    198683, 59635, 28746, 263678, 216870, 887, 146629, 59069, 75909, 95827, 8443, 110280, 47211,
    9550, 102734, 1309, 1464, 143755, 28589, 39832, 21729, 137800, 152122, 22409, 71592, 254098,
    158841, 4723, 82268, 33190, 110363, 48555, 120361, 213346, 60377, 21121, 48050, 50923, 20985,
    1168, 203366, 70972, 171847, 20911, 196327, 80457, 231939, 46270, 131160, 302954, 96351,
    93581, 131185, 22358, 145801, 276503, 108857, 239489, 97456, 75555, 242095, 37073, 109501,
    23693, 97730, 83083, 172770, 109253, 157108, 274879, 228601, 285080, 173231, 202210, 240029,
    227715, 171587, 302971]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [20081, 16, 74541, 69901, 47951, 173483, 109794, 69946, 75812, 154530, 25473, 198454, 35597,
    35541, 115831, 8285, 49475, 82226, 95475, 52129, 8248, 8925, 203180, 168018, 36384, 253905,
    168006, 121676, 222355, 185656, 21483, 74837, 28834, 198508, 36460, 95151, 198658, 27531,
    25470, 8332, 8443, 27683, 1168, 1464, 137815, 100603, 9423, 130387, 23002, 40094, 204884,
    83081, 74804, 110363, 52413, 60377, 79206, 21117, 102734, 21120, 100351, 1309, 1453, 9129,
    85356, 85625, 59876, 157709, 131160, 143787, 192744, 131185, 144987, 95526, 1830, 155244,
    248151, 100549, 107597, 204305, 80968, 83716, 175678, 12416, 242073, 39039, 244816, 130598,
    40930, 242094, 41078, 62886, 97730, 112049, 131776, 209137, 235998, 201127, 274879, 50455,
    254811, 226974, 291606, 290055, 206292, 188799, 243383, 207266, 221370, 227715]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [20081, 74541, 25355, 35555, 50, 47951, 69946, 32238, 224030, 198454, 35597, 8111, 25270,
    115790, 35507, 173483, 25470, 154530, 51799, 28834, 45689, 8285, 51756, 82234, 49475, 52349,
    32690, 59069, 203180, 70202, 75909, 506, 121676, 625, 222355, 228262, 168006, 59187, 50890,
    52413, 9550, 21117, 1464, 76754, 131160, 95151, 79206, 25694, 219264, 216870, 179000, 124629,
    228898, 216430, 204884, 141607, 224871, 71592, 102192, 28476, 8443, 29426, 76834, 102906,
    102734, 21121, 20985, 143755, 9129, 203366, 70953, 52777, 168827, 1945, 32492, 171967, 242014,
    131308, 131185, 218557, 152122, 87202, 10645, 172024, 199496, 96398, 11423, 75473, 183736,
    175678, 40787, 39039, 244816, 37654, 40930, 22738, 242095, 109501, 62886, 97730, 112049,
    268787, 199974, 175910, 256903, 109253, 184874, 200805, 201127, 170723, 269956, 161037,
    290550, 56996, 226974, 149486, 206292, 285080, 173231, 243383, 252249, 119660, 68671, 58304,
    270617, 207266, 221404]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [20081, 204284, 25240, 74541, 25286, 35171, 69946, 35555, 198454, 173483, 207898, 8248, 25470,
    75798, 234887, 70061, 115876, 51875, 115822, 109809, 20537, 8339, 36340, 25446, 20426, 28386,
    100208, 168006, 36384, 36439, 115915, 277997, 203226, 20494, 123774, 198421, 79252, 178,
    59536, 222355, 82234, 115831, 28844, 25847, 80382, 49475, 36460, 223015, 142179, 35597,
    184045, 28403, 70317, 92450, 59069, 51871, 8285, 8925, 47179, 120316, 92732, 229208, 32361,
    168710, 9936, 21120, 75069, 9366, 32895, 76894, 38897, 28825, 36412, 71062, 85356, 165798,
    224207, 59527, 168115, 82993, 154622, 38764, 110292, 77367, 9065, 52349, 198658, 38814,
    253249, 145342, 228269, 273745, 280077, 32772, 96178, 80264, 116773, 21117, 76109, 52894,
    77121, 130805, 60006, 47313, 1282, 52927, 1453, 70831, 85371, 36686, 83011, 198044, 23002,
    3308, 3422, 241928, 234953, 138028, 217959, 175678, 129390, 39039, 130598, 74804, 184464,
    118221, 110012, 8988, 145415, 59591, 39694, 102837, 85580, 145629, 116814, 207986, 145325,
    179009, 165717, 83148, 138524, 74896, 192744, 291309, 77959, 131185, 253955, 144478, 218221,
    156893, 151989, 193688, 138334, 110669, 137075, 130555, 222704, 155244, 62017, 30237, 228898,
    142269, 123122, 157940, 111397, 29697, 11986, 217521, 111465, 11436, 63150, 158386, 204884,
    158641, 39011, 206443, 40836, 12416, 72869, 41445, 138446, 224871, 39525, 21348, 39676, 70873,
    52413, 102906, 39859, 1309, 110384, 70692, 82425, 91477, 85625, 25755, 1594, 85594, 100603,
    168827, 28737, 137161, 157709, 155115, 206606, 50186, 131308, 219341, 2150, 61945, 120050,
    172282, 231317, 214084, 29277, 61998, 101768, 10595, 172024, 107597, 77549, 54602, 172327,
    173974, 54674, 158220, 163551, 116975, 208437, 96394, 103148, 104976, 219632, 111443, 169324,
    219660, 230955, 222640, 47789, 192887, 183736, 55181, 204305, 33873, 197650, 191380, 147118,
    136270, 26864, 72927, 152412, 208318, 5032, 244816, 223103, 40930, 175370, 222448, 83283,
    112413, 132103, 62715, 97484, 40969, 112465, 86670, 97582, 211958, 76329, 93797, 147332,
    289072, 64212, 296049, 132160, 125058, 143207, 205137, 14162, 84016, 268820, 176233, 290910,
    209050, 266854, 191759, 291037, 112785, 186774, 84389, 209516, 141969, 274845, 201127, 304294,
    238421, 50455, 291492, 288812, 262357, 230787, 165996, 209888, 123505, 114241, 134236, 283413,
    57603, 226974, 291591, 291606, 243202, 290055, 206292, 296383, 175094, 183979, 202371, 304428,
    171390, 270617, 245885, 207266, 272117, 118880, 286345, 81752, 267839, 239179, 221379, 288830,
    162755]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 8235, 115850, 95479, 207907, 20356, 25533, 47151, 10004, 59940, 25473, 219203, 33413,
    109775, 102643, 52866, 71705, 21483, 142196, 8455, 211194, 190759, 192727, 52370, 122335,
    204568, 103107, 137795, 285918, 110280, 110363, 245995, 71202, 184084, 39747, 79206, 100351,
    47432, 92707, 204587, 70502, 22193, 156500, 154845, 189267, 2049, 180639, 271899, 54437,
    79889, 116641, 3905, 206382, 77642, 107698, 93512, 27069, 193087, 81566, 221009, 262582,
    295957, 38565, 221370, 294882, 108456, 227715, 210799]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [81903, 32218, 115850, 95475, 39180, 70202, 20356, 118144, 109775, 51786, 74697, 52370, 52866,
    59940, 47592, 25473, 219203, 219264, 32922, 205989, 166041, 222169, 263661, 245974, 20261,
    190759, 39900, 47432, 21483, 60098, 184084, 141234, 283223, 80457, 204587, 10817, 76231,
    144987, 266404, 2252, 1830, 51344, 54437, 271455, 86246, 37269, 123638, 26680, 173878, 175323,
    252261, 269040, 112113, 217702, 169066, 96440, 229362, 72047, 119254, 231842, 27069, 195006,
    81566, 123291, 304445, 188799, 106630, 68671, 74172, 213980, 295762, 221370]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 8180, 207907, 25812, 272317, 70202, 95479, 47151, 51786, 20356, 59504, 33413, 8315, 109775,
    219203, 102643, 263661, 219264, 204568, 9795, 10004, 205989, 211194, 190759, 52370, 122335,
    39698, 105202, 163718, 20261, 245995, 71202, 184084, 39747, 100351, 866, 80457, 103107, 70502,
    219315, 137220, 143110, 266404, 83545, 10218, 116641, 63333, 77642, 107698, 111663, 119254,
    48177, 93512, 220056, 98459, 106103, 144856, 27069, 262291, 177587, 295978, 296005, 295762,
    221370, 210799]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [81889, 32218, 8180, 154530, 272317, 20403, 118144, 70202, 51786, 218168, 236058, 59940, 219203,
    8315, 222169, 263661, 219264, 205989, 166041, 45735, 197451, 245974, 122335, 20261, 28476,
    190759, 9518, 9664, 47432, 9386, 118686, 2252, 54581, 138584, 169066, 108874, 245995, 71202,
    92402, 79206, 102734, 1529, 75998, 141234, 59636, 866, 39698, 9795, 27538, 156855, 143110,
    198937, 76231, 266404, 252726, 1830, 51344, 271455, 230379, 123638, 10218, 199220, 173878,
    146277, 112127, 175453, 11362, 217702, 80897, 23428, 214234, 179092, 96440, 229362, 75473,
    40313, 199315, 163718, 266764, 48177, 71592, 147933, 220058, 144856, 195006, 149404, 90137,
    18214, 81742, 221370, 210799]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [20081, 204284, 74541, 94138, 32218, 35555, 35171, 198454, 69946, 207898, 25470, 8180, 192610,
    39180, 173483, 59154, 118144, 74697, 166041, 154530, 35597, 51710, 45698, 168006, 234887,
    70202, 203226, 28834, 717, 222355, 184063, 20681, 198421, 79192, 82234, 8285, 115915, 80382,
    20261, 28476, 70378, 136048, 184045, 70317, 222169, 59409, 263661, 92450, 115831, 36384,
    39276, 21120, 59940, 205989, 71062, 32361, 36412, 1899, 229208, 136740, 273745, 21322, 59069,
    49475, 280077, 9065, 223825, 38897, 165798, 131034, 288955, 51786, 21117, 171939, 9129, 52349,
    219264, 80264, 52413, 76109, 39900, 1453, 102837, 52302, 207986, 9423, 32772, 79206, 39859,
    75069, 20985, 116814, 77121, 52777, 38814, 271066, 198738, 168115, 241245, 9936, 96178,
    102906, 102734, 1282, 213641, 110012, 1168, 198804, 207720, 85371, 100597, 76754, 83011,
    138524, 131160, 198937, 131185, 71888, 241928, 112170, 219660, 214234, 179092, 39039, 245974,
    48735, 70873, 249181, 184464, 52894, 203344, 8988, 70953, 27538, 151358, 1945, 142512, 72551,
    171967, 189738, 242014, 208134, 198044, 131308, 253955, 144478, 53265, 193688, 76231, 3422,
    2252, 110766, 207407, 110529, 101768, 230379, 100526, 199220, 62017, 124086, 173878, 54674,
    142269, 157942, 11957, 11986, 138584, 217702, 94235, 169066, 235047, 80675, 157960, 194460,
    80897, 158515, 55181, 204305, 204884, 175678, 40787, 62479, 206443, 108874, 72869, 152412,
    138763, 5032, 103016, 34337, 97456, 175370, 22738, 71592, 39676, 1529, 71680, 1464, 25755,
    85594, 145629, 168827, 236109, 102776, 217234, 50186, 77959, 219333, 180639, 193464, 11086,
    221673, 3366, 91545, 136616, 138334, 3428, 252726, 231317, 1830, 214084, 61981, 271722,
    218557, 231274, 85879, 155244, 10595, 123638, 172024, 100549, 212589, 40577, 172323, 146277,
    228898, 53705, 119149, 252261, 230747, 136773, 199496, 123179, 112127, 172403, 96394, 103148,
    22573, 172051, 97008, 219632, 11423, 163446, 172468, 230955, 124661, 75473, 63150, 138638,
    194309, 138697, 143596, 141607, 39011, 259623, 111663, 184201, 63424, 72927, 96651, 138446,
    102127, 224871, 62624, 244816, 130805, 163718, 37654, 266764, 97484, 49054, 97582, 48177,
    63526, 86082, 34383, 211958, 109501, 231842, 289072, 205137, 208754, 205173, 132231, 199982,
    175889, 214642, 14162, 23785, 84016, 266862, 106165, 207516, 257212, 148205, 290989, 291012,
    191865, 109253, 184874, 154245, 259705, 130046, 213179, 186753, 207546, 274837, 195006,
    201127, 201157, 155645, 291492, 133908, 290550, 304451, 113842, 268399, 226974, 149404,
    149486, 290055, 206292, 264744, 106631, 68671, 171336, 183979, 58304, 171390, 270617, 207266,
    78903, 99528, 118880, 81742, 81752, 127746, 207881, 239179, 275627, 178420]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [81903, 25355, 8248, 25533, 109794, 75812, 47592, 35507, 178, 51875, 36439, 20494, 107449,
    28387, 25473, 115876, 8925, 8339, 36340, 79252, 31691, 100208, 25446, 39694, 203404, 224207,
    28825, 8315, 109809, 70061, 60006, 25694, 47432, 59591, 198658, 9366, 76894, 39909, 157709,
    179000, 23002, 37269, 54581, 304477, 217521, 111443, 96440, 217959, 12416, 130598, 36460,
    253905, 74804, 93376, 9219, 116773, 145554, 52866, 145325, 221599, 131137, 143787, 74896,
    120050, 119116, 107597, 131441, 77549, 163551, 116975, 269040, 222423, 29697, 104976, 86409,
    11436, 72047, 158386, 129390, 136270, 26864, 274229, 41445, 40930, 222448, 232283, 12724,
    304328, 64212, 290910, 274607, 209516, 288812, 262357, 304445, 226684, 291606, 193651, 284960,
    272117, 267839]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [40, 81903, 8111, 25270, 32256, 20310, 25533, 35507, 25355, 45689, 51799, 107449, 207912, 20494,
    224030, 31691, 109809, 506, 22154, 224207, 144392, 51756, 51875, 25694, 203404, 110099,
    118686, 70061, 39531, 48555, 50890, 76834, 70831, 9193, 76894, 2033, 37269, 224352, 11895,
    175453, 96440, 240280, 151661, 115876, 93384, 198640, 203333, 27683, 151219, 145554, 32492,
    179000, 74896, 120050, 119116, 152122, 87202, 10645, 35711, 184459, 163526, 13050, 34135,
    11436, 36972, 72047, 105268, 72192, 102153, 77320, 64212, 175910, 258126, 113928, 171230,
    18088, 31594, 267837]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [40, 81903, 25240, 20310, 8248, 25355, 20403, 20537, 51875, 36439, 28403, 76698, 20494, 25446,
    8925, 59527, 272317, 8339, 35134, 107449, 36340, 197451, 79252, 109809, 76894, 224207, 118686,
    8315, 115876, 70061, 74804, 60006, 25694, 59591, 70831, 198658, 9366, 39909, 157709, 54581,
    173866, 111443, 96440, 130598, 92402, 116773, 75998, 145415, 39694, 52494, 59636, 151219,
    28737, 9386, 866, 145325, 74896, 53218, 10218, 54602, 163551, 116975, 175453, 29697, 199817,
    217521, 104976, 11436, 158386, 217959, 129390, 26864, 211289, 63905, 208318, 40930, 222448,
    64212, 290910, 147933, 209516, 288812, 260060, 171230, 296383, 18214, 272117, 271412, 267837]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [40, 25240, 27260, 8111, 25270, 32256, 20310, 25355, 45689, 224030, 35134, 8339, 20537, 20403,
    130475, 76822, 213064, 100313, 144392, 20644, 20494, 197451, 60006, 52377, 31691, 51756,
    32728, 204543, 82888, 145325, 118686, 506, 207912, 33290, 48555, 50890, 76834, 1309, 39694,
    9197, 203404, 2033, 37269, 245122, 63905, 8315, 74804, 39525, 198640, 92402, 203333, 22154,
    25694, 21429, 9366, 76894, 32492, 155155, 38947, 136105, 110859, 10645, 10218, 163526, 116971,
    214406, 175453, 217521, 62143, 189240, 36972, 96440, 75457, 97363, 40297, 211289, 72206,
    77320, 64212, 147933, 174999, 252670, 258126, 288812, 235468, 171230, 267837, 251631]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [25270, 8111, 228154, 94138, 32218, 32238, 45689, 25573, 192610, 118144, 70028, 51799, 51786,
    184063, 28387, 47603, 203180, 51756, 48369, 31691, 59099, 75031, 185597, 79192, 59069, 8285,
    8443, 32711, 118604, 51944, 95827, 118187, 207912, 28476, 109833, 82268, 27371, 31701, 8528,
    79306, 36637, 77115, 193235, 533, 150879, 8766, 245792, 136048, 240478, 51425, 20725, 129124,
    51989, 248212, 25927, 115978, 135853, 33483, 196975, 47194, 76834, 211166, 39531, 48555,
    120361, 203333, 198804, 9193, 21429, 51958, 32361, 9136, 1692, 93384, 9219, 110012, 27683,
    45973, 96051, 82900, 219264, 216870, 123112, 217573, 203404, 196907, 142670, 213346, 21121,
    76109, 1168, 1464, 76754, 116814, 77121, 241245, 52570, 95912, 216271, 145629, 29124, 95189,
    47228, 203260, 25640, 20985, 70698, 52777, 52302, 198738, 60063, 194221, 21326, 9473, 231798,
    104512, 174735, 228869, 203344, 203366, 95994, 207813, 129099, 180286, 152158, 228898, 261534,
    1945, 224511, 102873, 274034, 218969, 102776, 189738, 242014, 217234, 166160, 86216, 3366,
    259560, 246069, 53448, 63060, 3422, 2252, 122410, 165514, 2333, 61981, 118275, 110529, 3567,
    155240, 71907, 276503, 152122, 11223, 91559, 271522, 10595, 87202, 10179, 196366, 55815,
    48851, 61861, 31973, 154378, 266633, 124149, 236109, 60738, 32492, 154861, 21743, 131160,
    169228, 185085, 145998, 3223, 91270, 96351, 4835, 268539, 198963, 3295, 53167, 13011, 173749,
    11722, 91545, 11737, 147497, 13033, 229505, 29565, 265522, 136083, 40107, 119098, 77513,
    223057, 10491, 110766, 146140, 243949, 2387, 213670, 151494, 207420, 231274, 119116, 61110,
    48808, 241928, 23130, 154974, 27832, 40577, 119038, 199496, 194439, 72703, 112127, 96398,
    138414, 217702, 163429, 104997, 75473, 304495, 77658, 97456, 100971, 158687, 4439, 199759,
    29974, 4619, 83951, 11647, 168377, 60504, 1958, 40413, 1756, 232093, 109427, 243981, 104639,
    10913, 269350, 304500, 198044, 196384, 110874, 198080, 214272, 22358, 224296, 77229, 144493,
    11159, 40117, 266646, 10645, 46081, 102788, 188324, 119041, 13050, 96929, 216430, 172389,
    80901, 158515, 169336, 124648, 175640, 158244, 266662, 12062, 135877, 117015, 179092, 169613,
    181011, 224612, 175468, 119212, 112271, 175661, 12164, 211387, 103261, 208300, 53872, 53900,
    26805, 54084, 141607, 61647, 51179, 193847, 105268, 40851, 61666, 72857, 186107, 4346, 128374,
    111805, 13507, 97484, 199664, 37073, 71592, 12825, 207207, 102191, 144712, 49121, 46514,
    141696, 102192, 12976, 55712, 141306, 84929, 151896, 110438, 205008, 146863, 163518, 53680,
    75447, 224463, 290512, 185392, 95490, 217307, 11346, 172403, 235047, 83611, 117064, 122596,
    34189, 216367, 29809, 12116, 12132, 278040, 3801, 218483, 92599, 287107, 124739, 92616,
    144670, 22582, 12250, 48656, 55207, 146357, 50233, 13337, 175531, 4113, 138699, 266710,
    239489, 131703, 206443, 22692, 61723, 111142, 40884, 81119, 151661, 266681, 111755, 144694,
    62685, 12528, 22758, 23621, 132103, 72245, 266764, 168865, 168886, 27939, 36041, 34383,
    111921, 254098, 96756, 179198, 41536, 55605, 63990, 37145, 37159, 83977, 198860, 146721,
    77450, 110887, 152006, 62037, 84980, 183703, 29357, 41302, 3818, 246111, 206124, 237796,
    166773, 122456, 30460, 40245, 4038, 12352, 22640, 107689, 123243, 40903, 130000, 266741,
    109501, 105422, 12701, 71176, 142585, 302987, 93852, 132157, 205173, 158981, 223124, 200030,
    175910, 105570, 105620, 219177, 266815, 299822, 92635]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [93921, 222238, 304513, 261857, 46539, 290851, 229652, 108124, 236660, 214862, 304532, 98274,
    273551, 272481, 302677, 225483, 152868, 5548, 250100, 304557, 304575, 65130, 264059, 266833,
    147982, 239588, 109684, 266862, 220045, 266873, 132718, 139538, 106165, 42344, 290392, 84216,
    65423, 159662, 184668, 148205, 290989, 276423, 23967, 152984, 299165, 207858, 194686, 244630,
    73345, 191846, 303598, 304578, 220156, 46561, 209198, 159848, 250194, 204224, 104325, 154245,
    188646, 304594, 304613, 132895, 85054, 156578, 47542, 24100, 108366, 31030, 209253, 170101,
    170112, 204242, 266966, 106534, 268689, 299213, 225872, 266985, 172901, 303656, 250296,
    267002, 15519, 73603, 160331, 304635, 189399, 119297, 221950, 186822, 6089, 267145, 56437,
    174293, 42957, 220350, 248437, 43068, 140108, 250515, 194970, 43240, 304646, 129541, 43386,
    239973, 304668, 298187, 136881, 195006, 304680, 304696, 290429, 258122, 148504, 304397, 28018,
    192256, 148647, 274956, 264415, 201243, 277544, 130831, 247027, 295052, 250888, 67256, 261401,
    259985, 267302, 280253, 267366, 16443, 149137, 31205, 252696, 304712, 160995, 170751, 133879,
    126523, 289463, 304725, 188686, 290550, 269987, 304744, 247129, 237438, 304763, 161247,
    267424, 16619, 266173, 224009, 16710, 57090, 7227, 89337, 270156, 78713, 304782, 57270,
    135660, 16843, 67915, 222551, 95076, 231244, 228691, 231263, 304792, 291169, 128664, 238871,
    267462, 304806, 304817, 267481, 78738, 268932, 195700, 302494, 17196, 68182, 210181, 17253,
    17294, 234101, 129770, 17341, 177694, 38294, 291217, 221040, 243233, 303538, 285080, 262589,
    173227, 171002, 171017, 27127, 157302, 210241, 68338, 304839, 149838, 215688, 180733, 28220,
    17695, 255688, 268205, 141072, 156057, 177975, 255720, 267658, 267673, 273225, 121255, 266078,
    171230, 304850, 101246, 98971, 299780, 252249, 119660, 103778, 104352, 101903, 68671, 290612,
    215876, 18088, 171390, 90480, 127353, 268420, 38471, 267766, 264894, 247469, 264898, 165203,
    278980, 58488, 267782, 217883, 181405, 304878, 18638, 127559, 270760, 304408, 272099, 18791,
    45053, 227555, 18917, 255902, 45090, 31594, 69266, 118902, 300232, 304893, 127746, 304910,
    178385, 69321, 207625, 19102, 45184, 207634, 267856, 239847, 49312, 45217, 213884, 251631,
    19276, 227693, 216133, 19293, 222153, 107152, 171587, 107212, 303437, 249130, 298833, 150325,
    304920, 285003, 275688, 190442, 46935, 150419, 303476, 127936, 19780, 123560, 46999, 299236,
    268498, 211874, 256512, 115691, 253816, 203093, 108532, 171760, 241606]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [27239, 240034, 20130, 50, 94363, 32296, 32690, 8221, 138004, 123591, 58987, 92355, 154026,
    47592, 25402, 204108, 115790, 166041, 107449, 25533, 184045, 203200, 25537, 25363, 20294,
    79171, 95792, 153972, 75909, 79837, 32867, 223967, 145164, 190991, 25824, 59401, 70187, 59154,
    277975, 144400, 8492, 272314, 154323, 116003, 222169, 70317, 280077, 26039, 20681, 39666,
    102837, 1903, 28746, 273876, 661, 79252, 223825, 1351, 120044, 60414, 219224, 59409, 8988,
    107506, 20450, 217458, 25694, 52749, 221557, 168728, 39832, 180807, 93064, 38929, 59187,
    154772, 80266, 145364, 171943, 91344, 26360, 123842, 145301, 228262, 131100, 92793, 50890,
    249181, 109952, 118221, 143755, 59612, 28589, 1653, 77046, 83011, 75948, 228282, 21220,
    151048, 47393, 26066, 71225, 207720, 118172, 241877, 263678, 235536, 100313, 196991, 100299,
    77369, 145668, 70873, 21678, 230699, 145499, 116145, 75882, 131034, 230825, 40044, 146776,
    11086, 61496, 59995, 110363, 29426, 198633, 21117, 205885, 74849, 82955, 59721, 39780, 171847,
    83450, 268316, 151934, 30036, 144478, 241252, 144101, 304933, 34026, 207393, 151508, 219167,
    61481, 212568, 54522, 137800, 152110, 110839, 38984, 35982, 152164, 248697, 111319, 158236,
    268341, 157940, 100801, 96403, 97187, 204824, 13966, 199341, 245974, 21333, 52357, 27734,
    168773, 145554, 151790, 46002, 77396, 72436, 102857, 248661, 138470, 253944, 40437, 137204,
    124022, 72549, 85638, 204464, 83519, 198987, 266726, 77971, 61945, 121445, 71301, 142905,
    72624, 219424, 224369, 184175, 29660, 131600, 86355, 172038, 222423, 214408, 130434, 191329,
    54821, 135454, 72047, 40619, 158054, 240831, 107650, 55037, 143147, 212557, 221644, 120754,
    72192, 5015, 146431, 121784, 30571, 72286, 246389, 204204, 122211, 62872, 62914, 211980,
    72371, 165555, 185995, 1573, 38810, 219315, 224527, 1978, 124205, 96296, 155135, 124013,
    74896, 221717, 268746, 119859, 71355, 48791, 245543, 166667, 26223, 167193, 166678, 231836,
    241422, 173878, 121502, 122532, 86332, 111366, 81978, 55878, 80675, 53735, 13137, 72709,
    290727, 182132, 135430, 214347, 75461, 157993, 91460, 117108, 34166, 158269, 34209, 167311,
    48926, 303783, 13847, 54999, 37455, 143812, 163917, 222656, 55043, 80707, 199649, 102944,
    172574, 124373, 212169, 62403, 259603, 224831, 240280, 124452, 124469, 13949, 152337, 61681,
    111105, 229615, 72907, 117344, 241688, 141643, 132068, 40323, 188497, 237559, 37650, 169134,
    175745, 29906, 131751, 112506, 112539, 172625, 87089, 75000, 199766, 4602, 30631, 94751,
    14053, 249722, 4710, 131551, 4754, 181048, 207488, 304353, 225596, 14759, 220026, 256903,
    236674, 268854, 304956, 304975, 304989, 148285, 304995, 274607, 176470, 148358, 268648,
    303713, 88332, 181612, 78503, 305023, 268911, 286134, 194868, 140009, 220289, 240307, 269790,
    160478, 186862, 281476, 269812, 203844, 226294, 43442, 187070, 177077, 140273, 279336, 15974,
    266550, 277447, 261418, 135603, 284436, 267391, 170723, 291492, 269956, 188933, 271224, 95774,
    126589, 56996, 195394, 296318, 67650, 284696, 89153, 187443, 239705, 114010, 279165, 195443,
    188709, 114102, 16888, 211572, 263323, 220844, 195722, 177653, 285665, 221078, 89939, 17590,
    304097, 202210, 121223, 90377, 213821, 180014, 305033, 222108, 305041, 289745, 90614, 95464,
    243694, 305062, 207606, 268268, 248127, 196225, 271426, 302971, 107272, 227995]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [20085, 51540, 20153, 92295, 31662, 123712, 109775, 115850, 35507, 168008, 25786, 33432, 36333,
    145129, 178, 35862, 20273, 51160, 59081, 492, 523, 100245, 115882, 59048, 60377, 33980, 47313,
    198683, 59635, 52866, 20911, 237494, 151038, 305073, 70105, 109809, 79323, 8563, 33190,
    224147, 138220, 79206, 82457, 116140, 151219, 71705, 92732, 100636, 92845, 239394, 23077,
    27933, 96795, 199402, 11612, 8520, 151133, 123149, 168835, 10058, 9550, 154787, 39573, 102906,
    102830, 45965, 76020, 21411, 122328, 185677, 271067, 239919, 887, 221599, 142877, 197087,
    110669, 2214, 165842, 80620, 80311, 146201, 124629, 116206, 118709, 208468, 152585, 199370,
    40371, 2935, 12811, 87177, 269333, 172762, 132903, 27020, 186699, 291145, 238539, 273811,
    202080, 127210, 187953, 216775, 173581]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [20085, 51540, 49897, 20153, 92295, 168008, 35507, 25786, 32242, 123712, 25503, 228163, 203189,
    25470, 92698, 283, 39271, 145129, 20273, 175, 104152, 91148, 229177, 488, 294, 95851, 52410,
    20911, 9471, 228207, 523, 70972, 180609, 120339, 224030, 59048, 51843, 33190, 123149, 138220,
    60377, 82457, 33980, 151219, 74746, 246002, 866, 23077, 203440, 199370, 111955, 51451, 151133,
    168835, 50903, 75069, 116785, 1192, 91498, 185677, 92732, 887, 143614, 142877, 218702, 204977,
    207187, 77203, 244447, 94543, 131593, 124629, 23316, 231440, 83582, 122589, 86004, 71143,
    242095, 76305, 259321, 96713, 152565, 131985, 152585, 40381, 253830, 48709, 2935, 84005,
    208757, 97967, 98695, 172762, 284359, 186699, 66538, 255629, 78842, 216775, 179981, 81752,
    156144, 273449]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [20085, 49897, 35555, 25355, 115850, 25287, 32242, 35862, 168006, 25470, 145129, 92295, 31662,
    75798, 173483, 35507, 198454, 82234, 204303, 70202, 36333, 51160, 59081, 154530, 145147, 9129,
    207898, 70105, 33432, 109809, 28834, 49906, 95851, 248632, 253509, 76894, 224030, 523, 33190,
    96178, 52377, 9065, 116140, 22186, 80620, 36551, 71062, 102734, 70596, 151038, 131185, 61322,
    37244, 29327, 11423, 175664, 145030, 253844, 11612, 31784, 8563, 116218, 79206, 39573, 49562,
    48050, 102830, 1453, 45965, 52349, 151219, 82861, 120627, 198937, 239394, 131308, 77937,
    213658, 37208, 152061, 2359, 10134, 172024, 124629, 230747, 34135, 86004, 62154, 214234,
    63150, 244028, 204886, 244604, 63414, 224871, 204341, 154126, 199370, 48709, 2935, 87177,
    290326, 199974, 84016, 269088, 179481, 132667, 14750, 191728, 132903, 27020, 179567, 229688,
    207546, 78567, 254765, 238440, 211492, 15965, 271631, 305099, 251246, 149486, 305105, 187953,
    305122, 106607]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [20085, 51540, 49897, 20153, 25287, 35507, 25786, 32242, 123712, 82234, 203189, 25470, 145129,
    20273, 25503, 59081, 145147, 154538, 283, 188997, 91148, 229177, 92698, 33432, 20644, 35877,
    224030, 95851, 230876, 248632, 180609, 224179, 51736, 70202, 36551, 104152, 74746, 120339,
    198454, 59048, 8563, 76020, 116140, 103087, 154811, 1363, 241339, 28647, 194242, 104694,
    175664, 40381, 151133, 52377, 70880, 154787, 79206, 39572, 3095, 102734, 9065, 75069, 1192,
    82457, 70953, 52349, 166048, 143614, 49587, 168462, 181912, 136303, 207185, 257721, 2185,
    80620, 214195, 144204, 124629, 23316, 122589, 34135, 86004, 62154, 289054, 79989, 12332,
    168496, 204886, 154126, 199370, 147332, 48709, 2934, 224702, 290326, 232606, 97967, 84016,
    284359, 179567, 289266, 186699, 207546, 166422, 17781, 106607, 216775, 299199, 239763]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [51540, 20085, 49897, 20153, 47950, 25470, 94363, 32242, 75823, 50, 224030, 47590, 115790,
    138004, 79171, 91148, 47965, 75909, 175, 283, 25786, 123712, 92698, 203200, 32690, 25503,
    59048, 20294, 203189, 123591, 272314, 95792, 25402, 107449, 25824, 217488, 144400, 109918,
    154538, 79837, 95851, 122025, 154513, 145129, 81946, 20644, 204108, 104152, 95883, 32867,
    26020, 273876, 229177, 102562, 36551, 59409, 228207, 28589, 47254, 38859, 20807, 52377,
    231427, 185677, 48534, 263678, 116145, 27538, 59187, 138220, 26360, 145558, 145499, 224179,
    52672, 154772, 245984, 96246, 52410, 9664, 145364, 8990, 82457, 131110, 27734, 100446, 50221,
    54012, 151048, 52357, 118221, 3095, 116785, 1351, 47344, 70953, 52522, 118172, 28746, 171847,
    120339, 3131, 83442, 124013, 181912, 271275, 30162, 30198, 11832, 172038, 111366, 112138,
    122589, 100801, 75461, 124389, 240440, 49626, 37589, 78166, 199370, 204204, 77369, 48735,
    50890, 26066, 71225, 39549, 1192, 103087, 95273, 91498, 9095, 100597, 120627, 143614, 60735,
    49587, 218702, 40437, 4790, 74896, 218721, 183685, 136303, 2033, 146776, 158171, 130544,
    34026, 172002, 235038, 194242, 147513, 10169, 167193, 131593, 124629, 40575, 224369, 10707,
    175294, 248697, 217992, 29660, 219568, 23316, 122532, 123122, 166725, 248801, 34135, 86004,
    13137, 72705, 290727, 214347, 289054, 157991, 72047, 105129, 2709, 199257, 101814, 224661,
    204690, 212169, 219690, 79989, 290737, 103408, 175378, 76305, 96713, 131985, 112506, 112539,
    249918, 93253, 246389, 172625, 41111, 11577, 252522, 75000, 62914, 199762, 179333, 232547,
    37852, 305144, 232606, 269414, 97967, 285374, 176096, 266902, 176470, 164411, 298926, 284359,
    286302, 268652, 303713, 259703, 289266, 130057, 186699, 181612, 170362, 15857, 223483, 17590,
    255629, 305163, 48249, 216775, 299199, 239763, 281284, 90646, 115272, 207081, 50677, 104015,
    69216, 156144, 268268, 193195, 273338, 192520, 227840, 185025, 228022, 135204, 154318, 79142,
    100146, 273486]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [240034, 20273, 52095, 39271, 222169, 25770, 35507, 123615, 92355, 294, 154323, 153972, 75948,
    230876, 175174, 116003, 38810, 59154, 92793, 47393, 80266, 25972, 70972, 228208, 131034, 9471,
    204886, 30571, 266298, 32433, 396, 33190, 168835, 70873, 249181, 50903, 39780, 52749, 91344,
    21411, 59876, 230825, 46002, 151359, 102857, 207187, 77203, 129894, 144101, 119859, 124599,
    157789, 231440, 136333, 158236, 55878, 71143, 116641, 175505, 175539, 13357, 13362, 154126,
    242095, 40991, 23643, 259321, 152585, 111955, 83320, 276392, 98695, 103719, 58081, 157393,
    196225]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [240034, 28277, 27260, 203150, 48320, 52095, 39271, 35556, 35517, 20395, 294, 154323, 153972,
    175174, 27318, 20715, 21196, 109356, 106, 21209, 244785, 25972, 70972, 39735, 9471, 110941,
    71143, 266298, 51736, 32433, 396, 217677, 168835, 92495, 21411, 76969, 102738, 59876, 216251,
    228208, 151359, 129894, 157789, 60662, 231440, 222423, 124293, 179124, 175505, 13918, 13357,
    13362, 204886, 249437, 23643, 83320, 276392, 253269, 139683, 157277, 253027, 69251, 153882]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [240034, 25287, 20273, 9077, 222169, 184045, 35507, 145147, 92355, 154323, 59154, 8563, 153972,
    51736, 26039, 188997, 616, 39676, 38810, 137984, 241339, 27318, 230876, 80266, 39780, 92495,
    39814, 131034, 230825, 38984, 104694, 204886, 30571, 70105, 92793, 70873, 249181, 21678, 1391,
    70880, 21117, 205885, 47409, 48050, 52749, 21411, 1653, 46002, 156499, 102857, 204464, 144478,
    157789, 26223, 222423, 158236, 55878, 124293, 116641, 154126, 211980, 290326, 248005, 276392,
    176683, 196225, 19739]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [33451, 48320, 8563, 52095, 20715, 9077, 222169, 20395, 123615, 35517, 79616, 294, 45735, 51843,
    175174, 39814, 137984, 188997, 145147, 92793, 39676, 80266, 216251, 241339, 21196, 36939,
    27318, 51736, 59154, 751, 616, 198633, 39572, 21117, 244785, 25972, 131034, 39735, 52277,
    129894, 38984, 13152, 30571, 266298, 396, 60026, 217677, 249181, 1391, 59721, 21411, 1653,
    168750, 46002, 156499, 75206, 131308, 11014, 173918, 124599, 108837, 60662, 85979, 163446,
    124293, 204886, 152258, 154126, 249437, 259321, 102169, 136277, 79750, 214240, 290326, 248005,
    276392, 200524, 253269, 289239, 125489, 200939, 253027, 245310, 206945, 247738, 19739, 153882,
    118088]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [20085, 40, 49897, 240034, 20130, 25355, 94363, 25470, 32242, 32690, 198454, 32256, 154026,
    32296, 35507, 203226, 138004, 8221, 82234, 184045, 145129, 20294, 51818, 224030, 47967, 28834,
    59154, 70202, 95851, 59401, 277975, 33521, 263661, 145164, 154530, 59081, 32867, 76822,
    203153, 31784, 290290, 273876, 166041, 222169, 20681, 70317, 661, 22154, 25503, 20644, 213064,
    39572, 38897, 137984, 25694, 82888, 100269, 171939, 77042, 196336, 145301, 207324, 70105,
    145147, 92793, 21117, 102837, 168115, 207986, 205989, 118686, 20450, 9065, 9129, 52349, 1899,
    70596, 39676, 52377, 198633, 223825, 70953, 26360, 131034, 28647, 118614, 198640, 102734,
    45965, 75083, 85625, 145558, 82861, 151790, 1653, 231938, 230825, 180378, 288955, 50890,
    145364, 79206, 1130, 48050, 8988, 35891, 76020, 91344, 50136, 94477, 22186, 1361, 145499,
    230356, 40044, 218557, 80620, 212568, 124629, 34135, 103016, 80770, 111808, 22738, 21220,
    48735, 70873, 249181, 21678, 1453, 39780, 207720, 27734, 81930, 83398, 253944, 40437, 124022,
    72551, 222204, 93584, 38947, 10342, 141390, 11086, 207381, 38970, 216326, 152061, 2359, 35922,
    208158, 10134, 207407, 228324, 38984, 110859, 123638, 48837, 172024, 184175, 29660, 230747,
    11895, 86355, 158226, 100801, 208468, 72019, 169324, 219660, 54821, 189240, 245122, 214234,
    212169, 79989, 204886, 175664, 40297, 72206, 111105, 83242, 96651, 241688, 2860, 141643, 4309,
    211394, 146431, 124956, 111742, 188499, 11612, 80264, 205885, 110371, 59721, 26338, 116140,
    21556, 120627, 100449, 168462, 77408, 71760, 60526, 83450, 155135, 10850, 198937, 86169,
    181912, 131308, 207185, 26185, 158171, 144478, 198987, 11093, 206033, 61322, 74953, 246236,
    54522, 30162, 167191, 131585, 35711, 37325, 241422, 257693, 169308, 173878, 91452, 163526,
    119149, 86351, 95335, 214408, 123179, 29327, 11423, 213140, 86004, 80675, 163446, 54807,
    290727, 182132, 75461, 63150, 138638, 48977, 259613, 151617, 244604, 39011, 40787, 62509,
    152337, 184201, 146409, 4216, 72907, 5015, 63410, 151635, 63905, 117344, 138446, 46395,
    111124, 132068, 224871, 204341, 163718, 37654, 62872, 122648, 72310, 3006, 87177, 29994,
    30631, 79750, 199413, 12958, 290326, 181048, 199982, 97967, 84016, 200092, 207488, 301008,
    14750, 42235, 78426, 305175, 112746, 56189, 205379, 231760, 273587, 207546, 204399, 66668,
    203844, 305190, 279708, 187071, 78567, 215276, 211492, 15965, 15974, 155603, 95766, 284696,
    89153, 113928, 226948, 7642, 201850, 290605, 222069, 201898, 244497, 149486, 223311, 201914,
    17269, 206292, 7920, 44745, 74105, 270509, 187953, 305122, 260993, 106607, 202289, 178057,
    207266, 24849, 207606, 267837, 213987, 210758, 244549]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [204284, 27239, 92295, 31662, 8180, 35134, 107449, 173483, 35555, 36333, 204303, 25533, 36374,
    20716, 168006, 154323, 75909, 49906, 92450, 166599, 51160, 27452, 70187, 71062, 230699,
    165798, 189016, 198521, 104595, 96178, 168835, 49562, 1351, 28893, 228262, 2033, 241252,
    37269, 86332, 91609, 62479, 78217, 124524, 203200, 145676, 32772, 47393, 143755, 154811,
    38810, 94202, 96296, 239394, 77937, 77959, 213658, 138334, 119859, 37208, 151508, 37244,
    131600, 157940, 111437, 36972, 120754, 39039, 237559, 77320, 121784, 257212, 259705, 43442,
    201142, 126172, 201760, 251246, 98934]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [27239, 35555, 91148, 107449, 25786, 123712, 204108, 173483, 272314, 70187, 190991, 36374,
    25533, 25403, 203189, 203200, 229177, 95792, 33451, 144400, 82740, 154323, 81950, 131110,
    166599, 203277, 189016, 75909, 20403, 198521, 9310, 71062, 131135, 118172, 74746, 228262,
    79662, 2033, 53425, 2185, 61361, 37244, 194242, 23316, 289054, 40655, 119931, 111161, 100981,
    124524, 104152, 35877, 59995, 145668, 70880, 47409, 38810, 28746, 196327, 100313, 94202,
    96296, 123945, 257721, 144101, 121445, 151508, 214195, 111332, 172038, 111366, 13137, 72705,
    62154, 112212, 49626, 224831, 97367, 124452, 78199, 116661, 232516, 199341, 237559, 121784,
    224672, 165555, 232606, 290376, 272521, 299313, 205320, 259703, 176747, 286308, 33089, 288630,
    220844, 201760, 121223, 115272]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [204284, 25240, 27260, 92295, 31662, 8180, 35134, 35555, 36333, 168006, 20310, 33451, 429, 8315,
    32275, 80382, 39276, 145325, 27452, 36374, 36384, 82835, 9310, 52413, 51160, 154323, 35212,
    59559, 36412, 165798, 100313, 20716, 49906, 1106, 96178, 168835, 49562, 82457, 131110, 28889,
    189016, 2033, 37269, 124661, 175370, 20403, 32772, 104593, 198698, 47393, 70880, 71062, 92450,
    116241, 228262, 79662, 288973, 77937, 2066, 253955, 138334, 37208, 204747, 230379, 142269,
    116971, 23357, 157942, 36972, 143598, 97363, 78217, 152412, 97447, 100981, 130805, 77320,
    124524, 290376, 5656, 259705, 27047, 201142, 126601, 201760, 98934, 79583, 290662]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [204284, 27239, 27260, 35134, 91148, 35555, 8315, 429, 70187, 190991, 258, 51723, 36374, 81950,
    85279, 229177, 185, 33451, 20310, 25533, 95792, 82835, 144400, 75909, 166599, 165798, 228262,
    203200, 20403, 198521, 9310, 70880, 71062, 1351, 131135, 74746, 79662, 151426, 53425, 2185,
    61361, 289054, 119931, 124524, 198698, 168278, 47409, 39558, 198672, 143755, 92495, 131110,
    52869, 50834, 100313, 151018, 2066, 223906, 151508, 54554, 111332, 172038, 23357, 163862,
    124661, 62154, 112212, 49626, 40655, 97367, 78199, 78217, 116661, 232516, 111725, 100981,
    121784, 290376, 65352, 259705, 33089, 43360, 201142, 280967, 207582, 288630, 126601, 201760,
    115272]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [20085, 40, 27260, 49897, 47950, 94363, 32242, 25355, 25470, 35507, 32690, 91148, 198454,
    115790, 47967, 198521, 203200, 70187, 27318, 75909, 429, 95792, 33451, 81950, 102562, 25402,
    82740, 224030, 20644, 190991, 32867, 118569, 59154, 36374, 48438, 144400, 33521, 272314,
    95851, 47300, 154538, 25503, 70200, 76822, 157551, 145147, 104152, 95883, 123615, 166041,
    145129, 51723, 222169, 22154, 70105, 20807, 59081, 196915, 74792, 229177, 39832, 207324,
    82830, 100269, 145364, 39572, 85625, 203277, 228262, 79662, 79351, 205989, 82888, 25694, 1192,
    166599, 118686, 85279, 288955, 47254, 52277, 616, 9664, 118223, 21117, 9129, 145558, 74746,
    76889, 145301, 74757, 231286, 92793, 198640, 50890, 39676, 198633, 47409, 9065, 27734, 1653,
    75461, 9310, 52357, 1130, 1351, 35891, 70953, 9095, 39814, 145499, 83398, 40044, 38984,
    194242, 11832, 172038, 34135, 289054, 40655, 204886, 72893, 118792, 77369, 21220, 70880,
    59721, 116056, 223825, 207720, 92495, 131135, 131110, 50136, 151782, 131034, 100313, 3131,
    156499, 77396, 181912, 54329, 207381, 61322, 131413, 151508, 72641, 122360, 212568, 144204,
    147513, 110859, 123638, 10169, 35711, 124629, 197089, 248697, 29660, 108857, 163526, 23316,
    86355, 216336, 166725, 123179, 100801, 11423, 163446, 72705, 49626, 175664, 40297, 107946,
    72192, 75537, 83242, 116661, 22733, 100981, 37654, 121784, 104593, 245984, 80264, 52377,
    249181, 48050, 1153, 75069, 110371, 26066, 26338, 96036, 39549, 84864, 82457, 75083, 120627,
    52869, 1363, 141341, 100449, 77408, 94202, 284610, 10313, 104182, 222204, 131308, 158171,
    223906, 198991, 123945, 257721, 83528, 173918, 38970, 2185, 305213, 40150, 168979, 30162,
    131593, 172024, 151294, 111332, 111366, 86004, 169324, 290727, 189240, 163862, 62154, 245122,
    112212, 214347, 157991, 244028, 199257, 40639, 212169, 79989, 131514, 203622, 103408, 37589,
    97367, 78199, 4216, 63377, 63410, 151635, 5032, 119931, 103016, 232516, 132068, 105316,
    158463, 122211, 62872, 11577, 136277, 199766, 224989, 12865, 3006, 34413, 79750, 131776,
    290319, 290326, 232606, 290362, 97967, 84016, 248005, 276392, 232737, 261883, 207488, 290376,
    189771, 299313, 65268, 235800, 181221, 259703, 88235, 205379, 246662, 176683, 43225, 207546,
    33089, 203844, 258093, 279708, 280967, 274894, 15965, 15974, 155603, 128555, 153176, 288630,
    290445, 95774, 161090, 113911, 226948, 201760, 149349, 289572, 201850, 222069, 290495, 157258,
    206292, 285664, 106607, 245310, 215857, 299199, 206945, 115272, 290229, 24857, 205765, 49753,
    305230]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [27239, 20130, 50, 283, 32296, 28834, 217488, 138004, 123591, 20450, 8221, 52410, 28746, 137984,
    204108, 203189, 27291, 38897, 277474, 70596, 184045, 20681, 70317, 21678, 203153, 206575,
    26360, 118172, 224179, 52672, 121690, 52730, 231427, 185677, 110047, 35280, 49587, 168462,
    253944, 82471, 248260, 218721, 151934, 2033, 77068, 144478, 11086, 77971, 71301, 184175,
    199790, 124452, 152337, 5013, 211394, 111742, 107722, 237559, 124524, 272521, 305235, 284359,
    289266, 299114, 31112, 187070, 78567, 279336, 7642, 207081, 207606, 79142]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [51540, 79171, 50, 287, 20715, 217488, 107449, 45735, 896, 137984, 203189, 27291, 81, 123591,
    20395, 28589, 28746, 224179, 48320, 228207, 79842, 206575, 52410, 1391, 70967, 216251, 21196,
    100635, 129894, 52672, 60026, 21347, 138220, 154787, 3095, 59771, 102734, 27707, 118172,
    231427, 168750, 203507, 218721, 183685, 130544, 135957, 217257, 32843, 167191, 108837, 124389,
    224661, 78166, 152258, 78186, 37852, 273509, 286302, 125489, 289266, 289959, 186699, 181612,
    170362, 305249, 273671, 207081, 79142]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [27237, 20130, 32256, 82234, 185, 8315, 138004, 28834, 20450, 39500, 28754, 137984, 27291,
    20403, 20681, 70317, 38897, 70596, 184045, 47151, 82835, 21678, 70967, 203153, 31784, 206575,
    110292, 59830, 118172, 165798, 50834, 253944, 53425, 158226, 211394, 124956, 60026, 21347,
    198698, 79206, 205885, 168278, 102734, 198672, 52730, 81930, 151018, 70650, 36667, 35280,
    168462, 60526, 82471, 248260, 2066, 93584, 38947, 144478, 11086, 206033, 218557, 2447, 189918,
    184175, 71501, 105035, 138638, 78217, 252778, 5015, 4309, 175680, 111742, 107722, 204341,
    111808, 124524, 22738, 122648, 11612, 199413, 181048, 217597, 289266, 289959, 305190, 207582,
    133938, 126601, 202684, 207606]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [51542, 32256, 91152, 20715, 185, 287, 28834, 45735, 20450, 217488, 212068, 81, 20403, 123591,
    27291, 20395, 20681, 70596, 896, 38897, 21196, 36667, 79842, 206575, 52410, 70967, 70650,
    138638, 77578, 203153, 52672, 60026, 21347, 3095, 59771, 185677, 216251, 168750, 151018,
    35280, 173725, 2066, 85835, 182080, 189918, 199790, 95335, 124389, 102993, 152258, 78186,
    199413, 37852, 105611, 214962, 289266, 289959, 130065, 299114, 133948, 161219, 255119, 207081,
    202684, 157483]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo3.R02.NegZ
