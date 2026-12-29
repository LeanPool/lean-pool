/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R07Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R07.PosY
/-- Packed bitset 0 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask0 : Nat := sunMask% [
  "fafbabc9b8fdffffffefff89c8a899d9ff99f8efabffffffcfa899faaca9ffffffe8faf9f8bb89e8e889d9",
  "bb99ffffffc8e8e9g12/eefefffffffffbfbfbeefefffbfffffafafbg13/afafbffffffeffafbfafbfbeaf",
  "afbeafafbfafafbeafafbfffffffaaaabf8b8fdfffffffabaaffca889f9fd9ff8a9afffffffffaaf9f8a8a",
  "9fffffffcfffdf9ab8bfbfbbffcaf89faa89bf8e8f9ffffffffaaffccfcfdffffffe8b8f9c8aafbd9fdfbf",
  "8a8fbffffffdfb9f9f8a8fdffffffe8f8fff8abf9ffffffc8a8f9ffa8fbfcecfdfffffffaaaabd9bffdfff",
  "ffff9bbd9ffffffd9fd99g12/cfa8f9f8ada9ffffffe8f8fdf8af8dfffffffaaaaff8a88fcce8c9fffffff",
  "bbbbbc8b8ffffffffe8f889d8bf8bddfdfdf8ecafffffffcfa899f8aaabffffffe8fcf9fcefcfeaababc9a",
  "889f8b88beaeaebfffffffafaabc8g11/8fa8fc8fa8bd9ff9bf8feabg13/8fabg10/bfbfffb8be8fa8fc9f",
  "a8bf8fa8bd9fbfffffffffaabaff8b9fdfffffffabbbbd8ab8bd9fd99g12/dfa999fca9f9fffffff8f9f9f",
  "9ab8dfdfddfdcededfcefcfd9f9d9fffffffbbbbbebbbg21/bffbbfbbbbg14/aababffffffeafbfbfaabab",
  "eaabfbefababfaababeaefebfffffffeaaabfcbafdfffffffcbac9dcaa89ddff99ffaaabffffffffaafbg1",
  "3/cfafbfcab89fcfb89dcabf9fcaaabdfffdffffffffaeaabc9f8fdffffffeafaafc8e889fffffff8e8abf",
  "fffffcfe899f9e8a9fffffff9f9f9fcfb89fffffff8f989f8e88bd9f9d9fffffffaabebg13/abbabfbabfb",
  "fbffbbfbababffffffffabbbfaababfffffffafbfbfabbabfaabfbfaabfbfaababg18/eg12/afbabeefeef",
  "fffffffbfaabffffffeffafbfbfaabfffffffefefffafbabfafafbfbfbfbfafaffeafaebfffffffaaaabdf",
  "fdfdfffffffbb9f9d9b9d9d9fd99f9a8abffffffdfaf99f8f8abfffffff8f8fbf8aba9f8af89d8a889faaa",
  "ebfaeaebffffffffeaabc8f8ffffffffe8b88bd9b99bdffd9ffaa8abffffffcfec9bfcecefffffffe8f8fb",
  "f8ab8be8b8dbeaaaabf8a88bc9e8fbfffffffeebabfefaffffffffeffaabeefaabfffffbfeeabfffffffef",
  "fabbfeefabfffffffefafbffffffeeeafbfffbbg20/eeeefc8fafdfffffff9b999c8a889ddfd9ffcedefff",
  "ffffcfb89df8a8afffffffe8f9f9f8af89eaa889ebaaafffaaabc8f8c9fffffffbaebbg12/e9b899ddecfd",
  "d9fd99g19/bbaffffffffe9f8f9ffab99f9a899fffffff9a89fe9e9dffffffffaaaabe8b8fdffffffe8b98",
  "9c8a889d9fdf9faaaabg13/aaafffffffff9fbfbf8ab89eaaaabc8a889f8a88bc8e8c9ffffffffafabeabf",
  "ffffffffe8bfade8af89fffffffaafag14/8efa9ffffffe8fff9ffffffe8af89e8aff9f9bf9beeefc9ffff",
  "fffaaaabfff8fdffffffe8b8a9ccecedfbfffbf8a8fbffffffefa8b9f8faa9ffffffe8fdfbf8aba9e8acb9",
  "fca8a9f8a8aff8f8ebffffffffaaabffbag11/abbffbfabffffbbffaaabfffffffffafbffbaabfffffffff",
  "afbffababffafabffaaabg19/abfabcffdfdffffffe8f989c8b98dddfdddf8b9abffffffcff9b9f8b9a9ff",
  "ffffe9f9f9f8bb99e8b9f9g12/c8f9c9fffffffbffbbc8g10/e8f89bc8f8abd9fd9bfcffefffffffcff89f",
  "f8f8abffffffe8f8fbfcffcfe8f88fc9f8abf8f9fbd9f9fffffffffeaaabecb8fdffffffeebaabedaff9ff",
  "fd99feaaafffffffffb999g12/ecf8f9fcaba9fdb999fca8f9fceecfece8d9fffffffabaabc8bafdffffff",
  "f8b8f9ffffffdffd99f8b8fbffffffdfb8b9f8b8a9ffffffe9f8f9f8bb89eafaabc8b889f8b8fbc8f8c9ff",
  "fffffaaafbg12/eab9a9cfa8afdbfdb9feecefffffffefaabbfaa8adffffffeefcfdfaabf9eba8a9caa8f9",
  "faaaabg14/aaffdcb8fffffffff8b89fdcecdfd9fd9ff8a8bfffffffdfa89ff8a8bg10/8fff8af9ff8af9f",
  "d8a8fffdecdfd8e8fffffffffbbfbbg20/edcdf9fd9bfaaeefffffffefaebbg12/e8fcf9faafabe8ac89d8",
  "ac89f8ac8fc9ecc9fffffffafaabc8bafdffffffe8fa89fbbbbbdfff99fcafabg13/aaaa9ffffffe8faf9f",
  "9bb99e8ae89c8ae89faaaabcceecdffffff"]

/-- Packed bitset 1 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask1 : Nat := sunMask% [
  "fafbabc9b8fdffffffefff89c8a899d9ff99f8afabffffffcfa899f8a8a9ffffffe8f8f9f8bb89e8a889d9",
  "b999ffffffc8e8e9g12/eefefffffffffbfbfbeefefffbfffbfafafbg13/afafbffffffeffafbfafbfbeaf",
  "afbeafafbfafafbeafafbfffffffaaaabf8b8fdfffffffabaabf8a889f9fd9ff8a9afffffffffa8f9f8a8a",
  "9fffffffcfffdf9ab8bfbfbbff8af89f8a89bf8e8f9ffffffffaafbccfcfdffffffe8b8f9c8a8fbd9fdfbf",
  "8a8fbffffffdfb9f9f8a8f9ffffffe8f8fff8abf9ffffffc8a8f9ffa8fbfcecfdfffffffaaaabd9bffdfff",
  "ffff9b999ffffffd9fd99g12/cfa8f9f8a9a9ffffffe8f8f9f8ab89fffffffaaaaff8a88bc8e8c9fffffff",
  "bbbbbc8b8ffffffffe8f889d8bf8bddfdfdf8a8abffffffcfa899f8a8abffffffe8f8f9fcefcfeaababc9a",
  "889f8b88beaeaebfffffffafaabc8g11/8fa8fc8fa8bd9ff9bf8faabg13/8fabg10/bfbfffb8be8fa8fc9f",
  "a8bf8fa8bd9fbfffffffffaababf8b9fdfffffffabbbbd8a98bd9fd99g12/dfa999f8a9f9fffffff8f9f9f",
  "9ab89fdfddfdcedcdfcefcfd9f9d9fffffffbbbbbebbbg21/bffbbfbbbbg14/aababffffffeafbfbfaabab",
  "eaabfbefababfaababeaebebfffffffeaaabfcbafdfffffffcba89dcaa89ddff99ffaaabffffffffaafbg1",
  "3/cfafbfcab89fcfb89dcabf9fcaaabdfffdffffffffaeaabc9f8fdffffffeafaafc8e889fffffff8e8abf",
  "fffffcfe899f9e8a9fffffff9f9f9f8fb89fffffff8f989f8e88bd9f9d9fffffffaababg13/abbabfbabfb",
  "fbffbbfbababffffffffabbbfaababfffffffafbfbfabbabfaabfbfaabfbfaababg18/eg12/afbabeefeef",
  "fffffffbfaabffffffeffabbfbfaabfffffffefefffafbabfafafbfbfbfbfafafbeafaebfffffffaaaabdf",
  "fdfdfffffff9b9f9d9b999d9fd99f9a8abffffffdfaf99f8f8abfffffff8f8fbf8ab89f8af89d8a889f8a8",
  "abfaeaebffffffffaaabc8b8ffffffffe8b88bd9b99bdffd9bf8a8abffffffcfa89bfcecefffffffe8f8fb",
  "f8ab8be8b89beaaaabf8a88bc9e8fbfffffffeebabfefaffffffffeffaabeefaabfffffbfeeabfffffffef",
  "fabbfeefabfffffffefafbffffffeeeafbfffbbg20/eeeefc8b8fdfffffff9b999c8a889d9fd9ffcedefff",
  "ffffcfb899f8a8afffffffe8f9f9f8ab89e8a889ebaaafffaaabc8f8c9fffffffbaabbg12/e9b899ddecdd",
  "d9fd99g19/bbabfffffffe9f8f9ffab99f9a899fffffff9a89bc9e9dffffffffaaaabc8b8fdffffffe8b98",
  "9c8a889d9fdf9f8a8abg13/aaafbfffffff9f9fbf8ab89eaaaabc8a889f8a88bc8e8c9ffffffffafabeabf",
  "ffffffffe8bf89e8af89fffffffaafag14/8afa9ffffffe8fff9ffffffe8af89e8aff9f9bf9be8efc9ffff",
  "fffaaaabffb8fdffffffe8b8a9ccecedfbfffbf8a8fbffffffcfa8b9f8f8a9ffffffe8f9fbf8aba9e8a8b9",
  "f8a8a9f8a8abf8f8ebffffffffaaabffbag10/babbffbfabffffbbffaaabfffffffffafbffbaabffffffff",
  "fafbffababffafabffaaabg19/abbabcffdfdffffffe8f989c8b989ddfdddf8b9abffffffcfb999f8b9a9f",
  "fffffe9f9f9f8bb99e8b9f9g12/c8f9c9fffffffbffbbc8g10/e8f89bc8f88bd9fd9bfcffefffffffcff89",
  "ff8f8abffffffe8f8fbfcffcfe8f88fc9f8abf8f9fbd9f9fffffffffeaaabecb8fdffffffeebaabedaff9f",
  "ffd99feaaabffffffffb999g12/ecf8f9fcab89fdb999fca8f9fceccfece8d9fffffffabaabc8b8fdfffff",
  "ff8b8f9ffffffdffd99f8b8fbffffffdfb899f8b8a9ffffffe9f8f9f8bb89eafaabc8b889f8b8fbc8f8c9f",
  "ffffffaaafbg12/eab9a9cfa8afdbfdb9feecefffffffefaabbfaa8a9ffffffeefcfdfaabf9eba8a9caa8f",
  "9faa8abg14/aaffd8b8fffffffff8b89fdcecdfd9fd9ff8a8bfffffffdfa89ff8a8bg10/8fff8ab9ff8af9",
  "fd8a8fffdecdfd8e8fffffffffbbfbbg20/edcdd9fd9bfaaeafffffffefaebbg12/e8fcf9faafabe8ac89d",
  "8ac89f8ac8bc9ecc9fffffffafaabc8bafdffffffe8fa89fbbbbbdfff99f8afabg13/8aaa9ffffffe8faf9",
  "f9bb99e8aa89c8aa89faaaabcceecdffffff"]

/-- Packed bitset 2 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask2 : Nat := sunMask% [
  "feffabfffeg12/bbffaafbfffffffaefabffffffffabbffefeeffffffffbfffbfffbebffffbbg13/eg16/e",
  "efefffffffffbffffeffefffffffffbg17/afaffffffffeffffffffbfffffafffffffffefeffeg18/cfdff",
  "fffffffeffefffedfdfdfddffffdeg14/effedg16/dg15/effffcedg10/aaffddfdfdg13/9aafbddfdffff",
  "a8fbffffffdfb9f9f8f8ffffffffe8fcfffffbf9g19/cedfffffffffbbfbbg13/bbffbg26/bffbg13/bg41",
  "/bbbbbd9f9g11/999f9bffbddfdfdf9fdbfffffffffbbbbfbfbbbfffffff9fdf9fffffffffbbbg27/abbc8",
  "g11/8fa8fd9fffbfffffff8feebg13/8fbg13/bffffcbfffa8g13/ddg11/eefeff8fdfffffffffafbfbdbe",
  "ffbfdffdg16/9dffcf9fbfffffff8fdfbffffcg19/dffddffffffffbg36/bbg15/affefffffffeafffffff",
  "feffffbfffffffffeefefeeeg11/bbbbfffbfdffffffffbbd9fffbffffffddg14/bbfbg17/bfffbf9ffff9",
  "9g25/aefabe9g10/eaffaff9fff9g10/abg13/9ffbffffffff9fff9ffffc9g14/efeffdffdffffffffaabe",
  "bg13/abbbbg13/bababffffffffabbffafbabg15/bebffebfbg43/afbabfffefffffffffbfafbffffffeff",
  "afbfbfaabfffffffffeffffffeffffafbfffffffffeg15/aaaabfffffdfffffffbb9f9f9b9f9g20/efbff8",
  "f8bbfffffffcfcfbfffbf9g14/eeg17/bbbc8f9ffffffffeebaabd9b9fbdffdfffaa8abffffffcfec9ffcf",
  "cefffffffeffcfbfffbfbfff9dbfffffffeeeefcdedfffffffffeefabfeg14/abeg13/eg13/bbg17/bffff",
  "ffffeffbg31/dfffdfffffff9b99bg13/dfdg10/bf9dfbf9bg10/dffffffdbfffbbbg15/ddffffffffbeeb",
  "g14/9b8ffddecffdffddg20/bfaffffffffe9fcfffffbdfffeabfffffffffeefffdeddg14/af8fffffffff",
  "ab989ffa8f9fffffffaaaag26/bfffbfffbd9ffeaaffffffffeeeeffeefeg11/abebg10/e9ffade9g11/bf",
  "feg14/dffa9fffffff9g14/cdg26/abfffff8fffffffff8b9afcdecfffffffffbbdg15/cfaafffffffeffd",
  "fffffbg21/cg12/eaabg23/bg21/afbfffbbbg11/bfffbfbffefebg25/ebfabcffdfdffffffecfb89cdf9f",
  "fddfdddfcf9abffffffcff9b9fcf9a9fffffffdfdfdffffd9fffff9g12/ccffcg12/bcg11/effa9fdff8fb",
  "g18/cfff9ffafafbffffffe8fffbffffdffff99ffffffffefffffdg16/ecfffdfffffffeffbg17/bg11/99",
  "g12/ecfffdfffffdfffff9fffffffeefffecefdffffffffbbfabeffefffffffff9b9fdg13/8b8fbffffffd",
  "fbdb9g15/df9fffbcg14/efefffffdcfffffffffaeg16/bdadfffffffffdffffecg10/aebffffcadffffff",
  "fffcfffffffdfffcafffffffffeeg20/ddfdfffffffffdff9fddfdffddffdffdbdbg11/bffdffbg10/dg12",
  "/9g13/dffdfffffffffbffbg45/bfbbg13/9fdf9fffffbfffdbg13/ddg11/efeefd8fafdfffffff9fbb9ff",
  "bbfbdffffdg19/afaa9ffffffe8fefffffbf9ffffb9fffffffeeeg14/"]

/-- Packed bitset 3 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask3 : Nat := sunMask% [
  "feffeffffeg17/eg10/efefffffffffafbffefeg18/efffffbg14/eg17/efeg14/effeg29/affffffffeff",
  "ffffffbg15/efeg21/eg14/efffedfffdfdffffffeg14/eg41/deg11/ag23/eeg27/cfaffffffffecg44/b",
  "g105/bfbffffbg47/bg24/bg29/bffeg13/effddg13/eeg14/dfbg18/efffffag13/ddg34/dg26/dfffff9",
  "g11/dffffffeg70/bg26/eg31/eg121/bg35/ag35/eg33/bg47/bfbffffbg17/bg59/eg11/ag17/ag35/eg",
  "16/bfag16/dfffffdg22/efbffdf8fffffffffdfcfffffbg72/bg28/dg27/dg11/eefeg17/eg15/eg13/bg",
  "27/eg96/dg59/efffffeg41/eg60/effffeg10/aaag34/bffffeg13/efffffeg11/eg17/efedg14/eg26/d",
  "g14/eg34/eg11/dffcdfcg38/eg30/dg12/eg48/afffffbg17/bffffeg29/bfbg20/dfdg12/bg10/dbffdf",
  "9fffffffffdfdg26/ddg31/eg30/bffefaffffffffecg23/efffffdg50/bg25/eg24/eg18/bfaffffeg11/",
  "dg16/beffffffffdfbfbg16/dfffffbeg14/efeffffffeg40/dffffeg11/bebffffdg11/cg12/ag10/eg38",
  "/ddfdfffdg20/bffdg13/dg26/dg15/bg77/bg32/eg58/ecg14/bffffffffeg16/"]

/-- Packed bitset 4 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask4 : Nat := sunMask% [
  "ffffffffbg15/ddg24/bg45/ddg17/eg16/eg30/eg10/eg24/eg17/eafaffebg13/eg14/eefafffffffffa",
  "g31/bg14/deg11/affffeg17/dag11/ag16/cg10/eeg30/eg10/eefag29/bg15/bffffcg10/eeg23/cffef",
  "fdg12/bfbfffbg17/bg13/bg17/bg21/bfbg29/bffeg16/ddffffffffbffeg17/dffbg23/affffffffdg18",
  "/efefffbg15/dfafffffffbg15/bfbg21/efeg17/eg21/bg46/eg10/eeffffffeg16/efffffeeg10/effef",
  "feg17/dg12/eg35/efefffffeffffffffdg40/eg13/efefffffffefeg25/eg17/eg14/eafeg17/eg11/bff",
  "fafbfffffffffafbfffffbg17/efffag10/effeg35/efeg33/bg17/eg14/eg18/bfeg19/dfbfffffffbg13",
  "/dfefbffeffbffffffffeffffffefffffeg10/eg125/eefag33/efbfffffffefffbg14/eg12/eg53/bg53/",
  "bg137/bg35/ag35/efffffag17/eg11/efeffebg13/efefbg11/afeg14/effbffffffffeg12/bfbfffffff",
  "fdfffffeefeg31/cdg11/eg10/eg17/eeg29/dg12/afbfffbg17/bfffffffbfffefeg17/bg15/efefffag2",
  "9/bfbg19/ddg22/dffffffdg24/bg61/bffeffefffffffdffffffcg11/eg23/cg23/eg26/bg15/bg15/eg1",
  "3/bfbg14/eg12/bfaffebg25/bffebfffffffffdfbfbg13/efffffffffefffffbffffffffeffffffffeg33",
  "/afffffffbfffeg11/bfbfffffbg23/ag32/eg44/bffeg18/efffffbg65/eg27/efffffffeg40/eg26/bff",
  "eefeg17/bfffffffeeg12/afaffffffffeffffdcefefffffff"]

/-- Packed bitset 5 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask5 : Nat := sunMask% [
  "g25/dg24/bg46/dg17/eg107/eg29/eeg58/dg12/ag23/ag40/eg30/eg11/efag45/bg43/eg21/bg17/bg1",
  "3/bg17/bg21/bfbg29/bffeg29/eg20/bg23/eg27/efefffbg15/dfag23/bg23/efeg98/effffffeg22/ee",
  "g16/eg68/efffffeg75/eg25/eg17/eg15/bg35/bfbg39/bg85/bg32/eg18/bg21/dfbg21/dfefbfffffbg",
  "15/eg145/ag43/efffbg81/bg53/bg173/eg35/efffffeg109/bg49/cdg11/eg10/eg17/eg30/dg120/bfb",
  "g19/ddg22/dg107/dg18/eg23/eg23/eg42/bg15/eg13/bfbg14/eg12/bfaffeg29/eg12/bfbg23/efffff",
  "bffffffffeffffffffeg33/bg155/efffffbg65/eg35/eg130/dg10/"]

/-- Packed bitset 6 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask6 : Nat := sunMask% [
  "g50/bg64/eg16/eg30/eg10/eg24/eg17/eafaffeg14/eg17/afffffffffbg46/deg11/ag23/eg28/cg10/",
  "eeg42/efag29/bg75/bfbg77/bg29/bffeg16/ddg29/dg26/ag49/dfeg47/efeg97/efffffffeg23/eg13/",
  "eg71/efffffeg49/eg15/eg35/eg33/bg47/bfbg167/eg45/efbg21/eg142/eefag33/eg13/bg27/eg281/",
  "ag35/efffffeg34/eg16/eg30/eg11/eg64/cdg40/eg30/dg12/afbg29/bfffefeg33/efffffeg29/bfbg1",
  "9/ddg29/dg107/eg11/eg23/cg23/eg26/bg31/eg30/eg12/bfag29/bfffbfffffffffdfbfbg23/eg14/ef",
  "fffffffeg33/efffffffbfffeg43/ag77/bg93/eg76/eg26/bg32/eg14/bffffffffeg16/"]

/-- Packed bitset 7 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask7 : Nat := sunMask% [
  "ffffffffbg15/dg25/bg45/ddg17/eg101/effaffeg14/eg17/bg56/deg11/affffeg18/eg39/eg43/efag",
  "45/bg65/bg103/bffeg16/ddg90/bg15/dfeg23/bfbg21/efeg17/eg21/bg57/eg31/eg16/eg68/eg107/e",
  "g163/eg107/dg25/efbg21/eg142/eefeg47/bg345/eg35/efffffbg29/bg59/eg33/cdg22/eg17/eeg29/",
  "dg12/afbfffbg65/efeg33/bfbg194/eg66/bg15/eg45/effeg58/efffffffffeg14/effffffffeg33/eg2",
  "63/eg141/"]

/-- Packed bitset 8 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask8 : Nat := sunMask% [
  "ffffff9b99fd8bc8fcab88ff8f88ffdbb9fd8b88fc9ff9fffffffffb8cfc8b88fc9bc8fe8b88fceffeff9b",
  "99fdfbcafcabbbfeg12/2100ff294fff3131ff298afff999ff2100ff31f0ff2f08fff1f0ffa9f8ff3f04ff",
  "6108ff6f66ff230ffff142ff2323ff6154ffffffff45fff44df4f465f4ffffffff55f7fd47f4f465f4f64f",
  "f4f4fdf4fcffffff55f4fffdfcfc77f6f64ff4fcf5f6f467f7f645fcf4ffffff0580f00944f42f00ff0998",
  "f95111f90100ff01f0f01111f1f1a0f099f8f81101f03333f37766f68b88f8g12/4f54f4ffffff632af2ff",
  "ffff236bff2faaf3fffffff7faf223fafaa3fafaf3aeffabaafa37faf277eef6777ff7232af2f36ff2a32b",
  "f2233af6g12/4f44f46744ff4fccfd5755fdffffff47f4f4f746f4f7c4f4cfccfc5755f54744f46766f647",
  "44f4f746ff6f67f64f54fcffffffc500f02fe2f26510ff0dfaf1ffffff2762f20ff4f00f00f0fd80f0ffff",
  "ff1508f08500f06f66f60700f0f5c2f02733f20510f0ffffff2381f8cfcdfd338fff0b99f9fb9ff947c5ff",
  "23f3ff0381f8f381f88ba9f91b89f82fb3fb67e7fe0381f8f7c7ff33b3fb23b3faffffffff0ff0f950f0f5",
  "4fffff88f1f99bf9f198f0f5f4f4fffffff188fffbaafaf100f0f104f0f767f6f300f0f142f0fbabfaf150",
  "f0ffffff0100f409f0f42100ff0988ff5911fd0f04f401f4f40100f4f181f4g12/1311f56766f78b8cfff1",
  "62ff2323f623b2f6ffffffd5dfff8df8fff900ff8988fff333ffc544ffa3f3fffffffff580ff9f88ff9100",
  "ff8988ffef66ff8300ffffffffa323ff8110ffffffff474ff41941f0ab89ffffffff5151fb8989f801f1f0",
  "0ff1f4f381f0a98dff9121f0010ff077f7f7fffffff973f32363f3c999f8fffffff542f05df2f8354fff1d",
  "daf1f753f915f2f01ff2f01542f0f5f2f0ddcaf8376af2174ff077e6f71746f2f54ff0bfebfabf76f3ffff",
  "ff2322f22b62f22322g14/2f2ff267fef62322f6f3aaf2abaafabbaafa2f2ff27777f72322f6f76ff6abab",
  "fa6776f6ffffff2f01f00f41f02f01ff0f89f17ff3ff0f05f00ff1f40f01f0fff9f88f89fa1f01f08f8ff8",
  "6f67f61f1ff1ffebf82f23ff2f33faffffff898ff889cfffa98fff8f8ff9d99ff9af8ff88dfff8998ff8ff",
  "ffff898ff8999ff8898ffcffffffcfcffcffcffcffffff8d9ff8g12/0d40f0ad88ff0d88ff75f1f90580f0",
  "1ff0f00500f0ff80f48d88ff1508f04500f86776f60780f0f54ff2g18/4130ff6958f4391fff0998f15119",
  "f92110f001f0f0f110f0f3b2f2ffffff1910f01111f1f776f61310f8f556f42337f2011ff0ffffff0920f1",
  "ffffffa9a0ff0988f1d951f94d44f509f0f10910f5fb91f1cddcfd1900f18988f96f66f7ab98f9f94ff52b",
  "fff34df4fdffffff074ffc4f4ffeff6ffffbeffd537ffd034ffc03ffff134ffdf3cfff8bcffdf34ffc134f",
  "fd676ffe835ffcf35ffcg18/1324f00964f02124ff49acf37337fb9124f011fcf23134f0f1a4fffdecfe51",
  "a4f00134f06766f6f735f0f166f0232ff305fcf0ffffffcdcffc89cff8ffffff899ff9fbbbfb8d88f8cdfc",
  "fc898af8f999f9af88fa9999f98988f8efeffe9b99f9f9caf8ffffff8998f8ffffff2362f22b62ff2362ff",
  "fbeaf37373fb2366f233fff2f362f2f3e2f2afeafa3362f23373f36767ff2362f2fbeafe276ffa2372fbff",
  "ffff41f0f05d44fcabf2ffff88f1d999f92322f241f4f00510f0f180f0f988f81900f20100f077f7f7af23",
  "f2f162f02323f28110f0g12/2ffff23100ff89a8f951f3f90100ff0ff0f00100fff3a2f28988f85d4cf4f1",
  "00f0ffeefeffffffff46f4abaffa0110f0ffffff21f0f16bf0f1g18/21f0f121f0f131f2f1f9f8fff9f8f9",
  "bbfff921fff1f7f6f7f3f0f1f1fff1f7fff321f4f1g13/dc8f8f140fff999f3f99ff9f1f0f0f1f2f0fffff",
  "ff180f1f988f8f580f2f102f0f7f6fff71ff0f14af0f323f2f111f9ffffff0f08ff094ffff90fff0998ff5",
  "919ff2b2aff09ffff0908fff9f8ff8988fff908ff0908ff6f6eff0b09fff96fffab2bff0958ffffffff01f",
  "ff02940f021f2ffffffff511ff90110ff2ff0f22b22f2ff80f299a8f89120f00110f06766f65744f4f942f",
  "0a72ff20590f0fffffff1f2ff4dfff4b9faff09faf1dffbf9fff6fc0ff2f403f2f0f3f2fa8dfaf833f2ff2",
  "1f2f167f6f607f6f0f1f2fffbfbff01f2ff"]

/-- Packed bitset 9 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask9 : Nat := sunMask% [
  "ffffff9b99fd8bc8fcab88ff8f88ffdb99fd8b88fc9bf9fdfffffffb88fc8b88fc9b88fc8b88fceffeff9b",
  "99fdfbcafcabbbfeg12/2100ff294fff3111ff2988fff999ff2100ff21f0ff2f00fff1f0ffa9f8ff3f00ff",
  "2100ff6766ff230ffff142ff2323ff2110ffffffff45fff44df4f465f4ffffffff55f5fd45f4f445f4f44f",
  "f4f4f5f4f4ffffff55f4fffdfcfc67f6f64ff4f4f5f6f467f7f645f4f4ffffff0100f00940f02f00ff0988",
  "f15111f90100ff01f0f01111f1f180f089f8f81101f03333f36766f68b88f8g12/4f54f4ffffff232af2ff",
  "ffff232bff2faaf3fffffff3faf223faf223faf2f3aaffabaafa33faf2676ef6777ff7232af2f36ff2232b",
  "f2233af2g12/4f44f46744ff4fccf55755fdffffff47f4f4f744f4f7c4f4cfccfc5755f54744f46766f647",
  "44f4f746ff6767f64754f4ffffff0500f02f62f22500ff0df8f1ffffff2722f20ff0f00f00f0f580f0ffff",
  "ff1500f00500f06766f60700f0f542f02733f20510f0ffffff0381f8cfcdfd238fff0b89f9db9ff947c5ff",
  "23f3ff0381f8f381f88b89f91381f82fb3fb67e7fe0381f8f7c7ff33b3fb23b3faffffffff0ff0f940f0f5",
  "4fffff88f1f999f9f100f0f5f4f4fffffff180fffbaafaf100f0f100f0f767f6f300f0f142f0fbabfaf110",
  "f0ffffff0100f409f0f42100ff0988ff5111fd0f00f401f0f40100f4f181f4g12/1111f56766f78b88fff1",
  "42ff2323f62332f6ffffffd55fff89f0fff100ff8988fff333ffc544ffa3f3fffffffff180ff8f88ff9100",
  "ff8988ffe766ff8300ffffffffa323ff8110ffffffff454ff40941f0a989ffffffff5111f98989f801f1f0",
  "0ff1f0f181f08989ff1101f0010ff077f7f7fffffff153f12323f38999f8fffffff542f01df2f0354fff1d",
  "caf1f553f915f2f01ff2f01542f0f5d2f09dcaf83762f2154ff07766f71742f0f54ff0bfebfa3f72f3ffff",
  "ff2322f22b62f22322g14/2f2ff267f6f62322f2f3a2f2abaafabbaafa2f2ff27777f72322f2f76ff6abab",
  "fa6776f6ffffff0f01f00f41f02f01ff0f89f17ff3ff0f01f00ff1f00f01f0fff9f88f89f81f01f08f8ff8",
  "6f67f61f1ff1ffcbf82f23ff2f33f2ffffff898ff889cfffa98fff8f8ff9d99ff98f8ff889fff8898ff8ff",
  "ffff898ff8999ff8898ff8ffffffcfcffcffcff8ffffff899ff8g12/0d40f0ad88ff0d88ff55f1f90500f0",
  "0ff0f00500f0ff80f08d88ff1500f00500f06776f60700f0f54ff0g18/0110ff0950f0311fff0998f15111",
  "f90110f001f0f0f110f0f3b2f2ffffff1110f01111f1f776f60310f0f556f42333f2011ff0ffffff0900f1",
  "ffffff2900ff0988f15911f94d44f509f0f10910f1f991f1cddcfd1900f18988f96f66f78b98f9f94ff12b",
  "fff34df4f5ffffff034ffc0b4ffcff4ffffbcffd535ffd034ffc03fffd034ffdf3cfff8bcffdf34ffc034f",
  "fd676ffe035ffcf35ffcg18/0124f00964f02124ff09acf17337fb0124f001f4f00134f0f1a4fffdecfc11",
  "24f00134f06766f6f335f0f166f0232ff301f4f0ffffffcdcffc89cff8ffffff898ff9fbbbfb8988f8cdfc",
  "fc8988f8f999f98f88f89999f98988f8efeffe9b99f9f9caf8ffffff8998f8ffffff2362f22b62ff2362ff",
  "fbeaf37373fb2362f223fff2f362f2f3e2f2afeafa3362f23373f36767ff2362f2fbeafa236ff22372f3ff",
  "ffff01f0f04d44f423f2ffff88f1d999f92322f201f0f00110f0f180f0f988f81100f00100f07777f72323",
  "f2f142f02323f20110f0g12/2ffff22100ff8988f951f1f90100ff0ff0f00100fff3a2f28988f85544f4f1",
  "00f0efeefeffffffff46f4abaffa0110f0ffffff21f0f129f0f1g18/21f0f121f0f121f0f1f9f8fff9f8f9",
  "b9fff921fff1f7f6f7f3f0f1f1fff1f3fff321f0f1g13/9c8f8f100fff999f1f99ff9f1f0f0f1f0f0fffff",
  "ff180f1f988f8f100f0f100f0f7f6fff31ff0f142f0f323f2f111f1ffffff0f08ff094ffff90fff0988ff5",
  "919ff2b2aff09ffff0908fff9f8ff8988fff908ff0908ff6f6eff0b09fff94fff2b2bff0918ffffffff01f",
  "ff00940f021f0ffffffff511ff90110ff0ff0f02322f2ff80f08988f81100f00110f06766f64744f4f142f",
  "0232ff20110f0fffffff1f2ff4dfff4a9faff09faf1dffbf9fff6f40ff2f001f2f0f3f2f289faf833f2ff0",
  "1f2f167f6f603f2f0f1f2fffbfbff01f2ff"]

/-- Packed bitset 10 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask10 : Nat := sunMask% [
  "g13/befffffffffefaafffbbffffbbg18/effefbag11/bg20/eg24/96fff713fff6baafff999ff711fffff",
  "ffff6f08fff3f8fff9f8ff7fffff6ff9g20/6767fff9ddg15/df5fff7f7fffffffffdf7g17/7fffdg11/5f",
  "ffffffdg15/7fffff7f7fffdfdfffffffffdfffffffdffff98fffffeffd999ffcd8fffffffffddd9fff9fc",
  "ffd9fafff9fffffffbg52/7fff6feeg20/effefff7feffebaeff77ffff7g18/7efffe76fffebbg17/45ff6",
  "fd4ff6feg22/766fffff6ffefefff77g23/777ff6f67ffffddffffffffedfeffffffff6590ff7ffeffffff",
  "ff77efffffffff4ff4fffdf1ffffffff55ffffdg29/eddcffffffffebfbfffffdff73ffff6ffffffbg16/4",
  "3fbfffff1ffcbf9ffdbffffeg23/7ff7fffbfbg28/aaffff9bffff9g23/aag11/5g16/67ffffefffffdcff",
  "fffffff9fbfffff7fff913fffbfbfff913ffff5g10/913fffbf3g45/bbbfffffffffdfffffdffffff9ffff",
  "bbffffbbffff5g24/8g34/7fffffbbg118/dfffffff3ff777fff7ffaffff53ff75g10/7d42fff5f2fffdca",
  "ff77ffff7g18/76fffffeffffffeffffffffeffafffb73ff6332g14/efbfffffffff67a2fff3faffeffbff",
  "fbffff6g19/6fffefefffeffeffffffffeffbffffffff6f3bff6fabff7ff7ff5f1fffffffff4f01fffffff",
  "fcf8fffffffffcg19/efff6fefffefbbffffffffebfffffbeg16/bbfffefbg10/bbfffffffffefaffffbff",
  "ffeg29/eg18/df5fffd98fffffffffdfdfffd8g10/5fffffff1ffffaafff7fffffff9g16/6g22/9fafffb7",
  "bff791fffffffff5999g21/bfaffffffffd9ffff5ff1g20/6f77ffe99fffffffffeffafffffffff9bfff6b",
  "aeg10/7fffffffff5911ffffffffcddcff59g24/6fff6g17/eg18/bg11/3g11/3fffff3ffffebfffff3g23",
  "/7g23/bfefff9fdff61fdffebfeff7bffffdg11/71fcfff5fefffdfcff55ffff4ffdg26/edfcg224/effaf",
  "fff45ffeff2ffffaag22/1ffffff6ffff89ff5fffff4ff5g16/67ffff67ffeff9g21/351ffffffff5ff3ff",
  "f35fffffffff4341fff3f3ffebfbff5ffffffff1g16/6fffefefffebd9ffffffffeffafffbg22/6bg10/79",
  "f3fff9f8fffbf8fffbffffeg29/effcg16/c9fff150fffbbbffffbffff1g17/1g11/5fffffff3g15/76g10",
  "/dfdg11/bfffddg10/bfbffd99ffffbbfffffffffd9dbfff9f9fffdfdfffdffffdff9g27/dfdg15/957g16",
  "/bfffd11g10/bb7fffffffffbbg12/7g22/7ffffdfdfffffffff9fafffdfffff9faffebfaffdffbg14/cbf",
  "afffbfaffcdfafffbg34/e9faff"]

/-- Packed bitset 11 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask11 : Nat := sunMask% [
  "g26/aafffffffffbg19/eg17/bg20/eg36/baafffffdfffbdg11/affffbf8g17/bg20/efeffffbg35/dg23",
  "/dg59/dg19/effffffffcdg10/ddd9fff9fcfffffffff9g88/eg47/efefffffbg21/effcffffeg23/eefff",
  "ffeg38/eg32/efffffeg10/eg18/bg47/efffffffffbfbg39/bfffffff9ffffffffdbg35/bg30/aag10/9g",
  "53/eg12/eg11/bg10/dffffffbg10/dg11/9bg52/bbfffffffffdg29/dg65/bg139/eg23/afffffag47/eg",
  "50/efeffffbfag34/eg12/eg20/eg17/df9fffffffffcf8g21/dg19/efffefeg16/bg28/efbg10/bbg77/d",
  "cg16/8g18/9g17/bg16/eg34/dg10/dffdg21/bfbffffffffd9ffffdffbg27/bg13/afffffffffdfffffba",
  "eg39/bg65/bg11/bg17/bg11/bg49/efffffffffdfdfffffeffffffffdg12/bfffffdfeffffffffdfffffd",
  "g260/affffffffeffeg28/bffffffeffffffffdfffffdg32/bg22/dg16/bg11/bdg15/dg25/efffefeffff",
  "bg13/eg26/ebg11/9fffffbfag69/dddg45/dg24/eg24/bg15/bfbfffdfffffbg11/bfbfff9fbfffffffff",
  "dg76/dddg10/bbg64/9fafffffffffdfffffffaffdg24/bfafffffffffbg35/bfaff"]

/-- Packed bitset 12 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask12 : Nat := sunMask% [
  "g127/dg11/dfdfffddg33/eg23/eg42/df7g21/dg19/dg21/7f7g35/efffffdffcg20/eg70/7fff6ffeg20",
  "/effffffffeffeffeffffffff7g23/efffffeg31/eg30/effffeffff7g23/7f7g20/eg11/6ff6ff7ffefff",
  "fffff7feg18/7g44/effeg136/eeg10/dg23/eg12/5g16/e7g11/eg22/57g16/5g11/dffffff7g70/dg76/",
  "7g142/7ffeffffffff7g20/6fffffeg41/eg116/eg13/7fffefeg11/5fffffffffefcfffffffffefefffff",
  "ffffcg19/efffefffffeg11/eg29/eg35/eg29/eg24/ddcfffffffffdfdfffdcg10/dfffffff7ffffeefff",
  "7fffffffdg16/eg33/7d5fffffffff5dg34/ddffff5g41/eg17/6feeg38/7g25/7g70/7g11/7g23/7g25/e",
  "fffffffff5fdffeffeff7fffffdg18/5fefffffeff5fffff4ffdg26/eg227/effeffffffffefffffffeeg2",
  "2/dffffffeffffefffdfffffeg19/eg35/5fffffffff5fffffff5g11/dfffffffffefffffdg25/efffefff",
  "ffeg14/eg26/7g12/dfffffdfefffffeg81/dg17/7g35/76g46/dg23/dg11/dfffffffdg68/dd5g76/dfef",
  "ffffffffdg10/dg26/eg44/effeff"]

/-- Packed bitset 13 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask13 : Nat := sunMask% [
  "g13/beg16/bg89/b7fff7f3fffffeeffffffff7f7fffffffff7f39fff3fffffbfbff7fffff7ffbg21/7f7g",
  "21/df5fffff7g11/7g21/dg11/5g29/7f7g23/dfffffag28/d9fffffefffbfffffbg95/7feffffffff77ff",
  "ff7g18/7fffff7fffffbg30/eg30/eg33/777fffff7g17/effffffff7f90fffffeffffffff7feg18/3ffff",
  "fffff5ffffdg44/bg39/bfbg15/bg35/bfbg28/aag35/bg11/7g16/67g29/7ffff1ffffffbfffff3ffff5g",
  "10/91ffffff7g45/bbbg28/bg70/7fffffbbg131/7g29/cg41/7g33/7ff7g26/77effff7g36/6g35/3ffff",
  "fbg11/9g11/1g53/bg16/beg34/bg78/98fffffffffdfdffff8g10/5fffffffbfffffbfff7fffffffbg41/",
  "afffb7bff7g12/9g34/d9ffff5ff3g20/7ff7ffffbg29/bg21/7f33g14/7bg24/7fff7g60/3fffffbg11/3",
  "g23/7g25/efffdfdff7ffdfffffeff7fffffdg11/77fffff5feffffffffddffff5g260/efffff7g34/dfff",
  "fff6ffffffffdfffff7ff7g16/eg35/5fffffffff5ff3ffff5fffffffff7745fffffbffffffffdg25/eg10",
  "/bfbg11/bfffbg22/7g11/7bfffffbfbfffbfbfffbg66/bbg27/1g11/7g23/76g24/bg17/bfff9g17/9fbf",
  "ff9fbfffffffffdfffffffbg45/df7g20/df5g10/bg11/bg55/efffdfffffffag11/bg15/bfbfffbfaffff",
  "fbfffbg35/bfbff"]

/-- Packed bitset 14 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask14 : Nat := sunMask% [
  "g26/eefffbg25/eg17/bg20/eg37/eefffbf9g16/98fffbf8fffbg10/effbg22/efffffdg58/dg11/dg88/",
  "dfd9fffbfcfffbfffffbg88/effefffffffffbg34/effffffbg22/efdcffffeg30/eg38/efefffffddffff",
  "ffffedfeffffffffeffefffffeg20/cffefffdfbfffffffffdffffdg30/ddefffffffffbfbg39/bfffffff",
  "9fffbf9fffbg35/bfbg28/eeg70/eg16/dfbg10/dg12/bg15/99bg51/bbbg225/dg47/dfffffdg52/eg41/",
  "efeffffbfag14/eg32/effffffffeg11/eg53/cg23/efefffffbbfffffffffbg41/bg22/eg55/ddg11/dg2",
  "3/9g17/bg41/ag20/d9f9g33/9ffffdffbg20/effffff9g13/bg38/d999g15/9g46/eg42/bfffffbfffffb",
  "fffffbg47/bfeg11/dfffffefffbg17/bfefffdfefffdfdfffdffffcg32/cg227/ag47/effffdbffffffff",
  "dg55/dg27/dfdg45/efefffffdfffffffffeffag39/bfffffbfafffffbg64/dcg33/dg11/dg49/bg21/9g1",
  "7/9fbfff9f9fffdfdfffdg35/dfdg51/bbg10/bg43/dfffffffffdg25/bg21/bfbffdffbfffbg35/bfbff"]

/-- Packed bitset 15 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask15 : Nat := sunMask% [
  "g12/abeffeg13/bbbffaffffebffbg14/abfffeg12/effeg14/bbfbg21/96fffbdb9ff6ffeffffffff6g18",
  "/bffffabfeff3f4fffffffffefeg10/943ff2bf3ff7955g15/df5f5fdfdfffffffffdf7fffffffdf5fff7f",
  "ffffffdg17/dfdfdf7f7fffffdfdfffffff7f7f7f5fdffffffffbffffbfbfdfcaffafffffefffb99f9cfff",
  "ffabfbfaffffffffaffefbfffafffffdbffbfbfffefeg18/cfddffffffffeffafbffffffff7bff2ffaf3g1",
  "1/3g13/7ffffabbeff37ffff77fff77f7ff723fef3f3fffba3fff3233bg26/7g17/4ff7f4ffffffffcff4e",
  "feffeg12/6ffff6cffcfcff57ff7ff7ff7f5dffffffffeffffeffffffed10ff3ffef3ffffff6ffff68ff7f",
  "0ffffffff8ff4fffffff54ff085f1f0effefeg18/051efffffffffbfbfffffdfdg25/bfbg15/bfffbfbfff",
  "8g17/ag13/bfbg21/55ffffffaf3f99ff9fffffff5f7f4g13/bfefafffffff5f5f4f767f6f3fff1f1e3f8f",
  "bfbfbf554ffffffffbfffff5ff7f53f13fffffbff5f93fdfffff51ff7f5ffdff5fffff7g12/1ffff57ff7f",
  "79fffffff73ffffffff7ff7g22/10ffabfeffff33ffffffffa3f3fffffffff79g15/8ff9ffef66ff97f9ff",
  "ffffffa3fbff8bb9g119/aff7ff3ff3f7fff3ffafffff3ff3fffff3ffbff7fcg11/eeff3f6g11/efff3fff",
  "ffff4fffbffbffbf76g20/67f6g14/6ffff66ffff667fff6f7eff6efeffeffeffeffffff7777f777fff7ff",
  "6fffeffffe6f76g16/6ff2ff7ffffffff3g11/9fffff7ffcff4g17/0fffff8ff6ff6fffff3ffeff8ffffff",
  "ffbfffffffffabffffabefffbfbfffaffffbfbfffbefffffaffffag18/bbfffaag11/effffeffeffefffff",
  "feg23/adbafffffffffdf1ffaffffabffbf6ffffffffaff6afafffb7fff2fdf9fbefffffa7fff3f5cffag2",
  "4/6b7bf67d9fff6ffaf7593ffb6ffff255f7f0f5fff4g12/59dff255f3fff7f7f75ffefcf577fcf3f7f267",
  "3g14/bffffffffbffffbg17/bf3fb7fffffffbfffffffff7b7ffbffffff7f77fffbfbfbffffff7bg22/4fe",
  "ffeff7g14/d0ffffc43ffff77fffffbcg10/34fff1fffffefeffea3fffcg27/efe7ffff765fcffeffeff7f",
  "ffffdffff5ddfffe77fff7f5g10/77fffc45fdf6fffffff7fff4f5fffeffffff4ffcg119/effefe3ffff72",
  "g11/3ffeg23/efeeffffeffffff3ffef67ffeffbg17/3ffffffffeffafbffeffeaffbfffffafbff9bf9eff",
  "ffeeffffbffdffcffeffcffaffadfcffeeffbfaffffffaffbfaffebffffffffbf99g14/affffbbf5fffeff",
  "fff5bfbfd4g11/67cfffffeff6afffffdfcffcfffff1g14/c7fcabfffa4351g14/effbfdg18/3ffffb7ff3",
  "f37ffff7g12/bffff9g15/9f9fffff9fffff36ff5g16/e9f8fffffffbfbf3fbbffbfffff4f3f3f3fffffff",
  "18ff5fffffff7fff2f5fff0f7f7fffffff9f76ffaf3f3f2f3f3g11/afffbfffffd3ffffbfafff95dffffff",
  "fffbfffffdcffff9fffffffefff94ffffff9ffffeefffbf9fff96g11/5dffffffffbbfffb3ff1f2g12/5dd",
  "ffb1fffff3ffbf27feff7fffffffbfefeg13/766f657fcf6fb73fbffffff1df0g14/cdfff6fdfeg20/cfff",
  "f6f7fff7f7ffffeffefef7g16/c7fef6f7f7ffffffffcdfeff"]

/-- Packed bitset 16 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask16 : Nat := sunMask% [
  "g12/abeffeg13/bbbffaffffebffbg14/abfffeg12/effeg14/bbfbg21/96fffbdb9ff6ffeffffffff6g18",
  "/9ffffabfeff3f4fffffffffefeg10/943ff2bf3ff7955g15/df5f5fdfdfffffffffdf7fffffff5f5fff7f",
  "ffffffdg11/7fffffdfdfdf7f7fffffdfdfff7fff7f7f7f5fdffffffffbffbfbfbfdfcaffafffffefffb99",
  "f9cfffffabfbfafffffffbaffebbfffadffffdbffbfbfffefeg18/cfddffffffffeffafbfffffff77bff2f",
  "faf3g11/3g13/7ffffabbefb37ffff77fff7777ff723faf3f37ffba3fff3233bg26/7g17/4ff7f4fffffff",
  "fcff4efeffeg12/6ffff6cffcfcff57ff7ff7ff5f55ffffffffeffffaffffff6510ff3ffaf3ffffff6ffff",
  "60ff7f0ffffffff8ff4fffffff54ff085f1f0effefeg18/0512fffffffffbfbfffffdfdg25/bfbg15/bfff",
  "bfbfff8fffffbg11/ag13/bfbg21/55ffffffaf3f99ff9fffffff5f7f4g13/bbefafffffff5f5f4f767f6f",
  "3fff1f163f8fbfbfbf554ffffffffbfffff5ff7f53f13fffffbff5f13fdfffff51ff7f5ffdff5fffff7g12",
  "/1ffff57ff7f79fffffff73ffffffff7ff7g22/10ffabfaffff33ffffffffa3f3fffffffff79g15/8ff9ff",
  "ef66ff93f9ffffffffa3f3ff8bb9g119/aff7ff3ff3f7fff3ffafffff3ff3fffff3ff3ff7fcg11/eeff3f6",
  "g11/efff3fffffff4fffbffbffbf76g20/67f6g14/6ffff667fff667fff6f7eff6efeffeffeffeffffff77",
  "77f777fff7ff6fffeffffe6776g13/bff6ff2ff7ffffffff3g11/9fffff7ffcff4g17/0fffff8ff6ff6fff",
  "ff3ffeff8ffffffff3fffffffffabffffabefffbfbfffaffffbfbfffbefffffaffffag18/bbfffaag11/ef",
  "fffeffeffeffffffeg23/adbafffffffffdf1ffaffff2bff3f2ffffffffaff6afafffb7fff2fdf9fbeff7f",
  "fa7fff3f54ffag24/6b7bf67d1fff6ffaf3593ffb6ffff251f3f0f5fff4g12/595ff255f3fff7f7f75ffef",
  "cf577fcf3f7f2633g14/bffffffffbffffbfbg15/bf3fb7fffffffbfffffffff7b7ffbffffff7f77fffbfb",
  "fbff7fff7bfffbg18/4f6ffeff7g14/d0ffffc03ffff77fffffbcg10/34fff17ffffefeffe83fffcg27/ef",
  "e7ffff765fcffeffeff7fffffdffff5ddfffe77fff7f5g10/57fff445fdf6fffffff7fff4f5fffeffffff4",
  "ffcg119/affef63ffff72g10/73ffeg23/efeeffff6ffffff3ffef67ffeffbg17/3ffffffffeffafbffeff",
  "eaffbfffffafbdf9bf9effffeeffffbffdffcffeffcffaffadfcffeaffbfaffffffaffbfaffebffffffff9",
  "f99g14/affffb3f5fffefffff5bf3f90g11/67cfffffeff6afffffdfcffcfffff1g14/47fcabfffa0351g1",
  "4/effbf9g18/3ffff33ff3f37ffff7g12/bffff9g15/9f9fffff9fffff32ff5g16/e9f8fffffffbfbf3fbb",
  "ffbfffff4f3f3f3fffffff18ff5fffffff7fff2f5fff0f7f7fffffff9f36ffaf3f3f2f3f3g11/afff9ffff",
  "fd3ffffbfafff919fffffffff9fffffdcffff9fffffffefff94ffffff9ffff6efffbf9fff96g11/5dfffff",
  "fffbbfffb3ff1f2g12/595ffb1fffff3ff3f27feff7ffffffbbfefag12/7766f657fcf6fb73fbffffff15f",
  "0g14/cdfff6fdfeffffffffdg11/cff7f6f7fff7f7ffffeffefef7g16/c7fef6f7f7ffffffffc5f6ff"]

/-- Packed bitset 17 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask17 : Nat := sunMask% [
  "g81/eg39/dfffffdg43/eg16/eg11/eg28/df5g15/df7fffffffff5g11/dg19/dg21/7g142/7g47/7fffff",
  "7g53/7g17/5ff7g16/eg29/77g35/7ff7g11/7ffffffff7g77/dg124/dg12/7g17/eg11/5g16/e7g11/eg1",
  "7/7ffffd7g10/dg17/dg30/7g46/7g11/7g10/7g11/7g16/dfffffff6g144/eff7ff7ffff7fff7g11/7fff",
  "ff7fffff7g17/7g25/7g12/eg130/7g29/cg149/eg46/dfdg33/7fffffffdg44/7f7fff7ddfffffffff5d7",
  "fffffffff55fffff5g16/ddffff5g24/7g55/7ff7g31/77g38/7g23/7fffff77g23/7ffff7g44/eff7ffff",
  "f75fdffffffff7fffffdffffffdffff77fffff5g10/7fffff5ffdg15/7g241/eg40/dfffffefffffefffdg",
  "25/eg35/5g15/5g13/cfffffefffffffffdg25/eg51/7fffff7ff7ff7g102/7f7fffffffff7eg22/7f7g10",
  "/6g47/dg17/dg24/dg68/5fffff7fffff7g30/77g40/dfffffdg22/dffffff7fffff7fffffffefff7g23/7",
  "f7g11/eff"]

/-- Packed bitset 18 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask18 : Nat := sunMask% [
  "g229/dg29/5g29/dfffff7g17/7fffffdg167/7g11/7fffff7g17/7fffff7g52/5g61/dg76/7g173/dg41/",
  "5g29/dg16/5fffffffdfffffffff5fdfffffffff5fffffffdg21/dg78/7g11/7g16/dg29/dg343/7fffff7",
  "g29/dg232/7fffffdg46/7f7fff7fffff7fffffff7fff7fffff77fffff7g16/7ffffff7g17/7fffff7g58/",
  "7g31/7g63/5fffff77g23/7g58/7g11/7fffffdffffffdg11/5g10/7fffff57g17/7g10/dg349/5g15/7g1",
  "3/dg15/dfdg33/dfdg39/7fffff7g108/7g11/7g17/7fffff7g17/7g154/5fffff7fffff7g30/77g21/dg1",
  "8/dg28/dg59/dfffff"]

/-- Packed bitset 19 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask19 : Nat := sunMask% [
  "g31/bbfffbfffffbg38/eg14/bbg23/d7ffffffdfffffeg38/7f4g11/eg24/dg15/dfdg27/7g31/dfff7g1",
  "7/7fffffdfdg119/eg45/7g11/7g23/7fffff3g66/dfffffeg41/dg23/3dg14/7fffffdg13/dg10/55fffb",
  "ffdg26/9d9g18/dg27/bg84/dffffffeffffdg30/eg11/dffffeg24/dffffffffbg13/dfffffffff5g11/9",
  "fffffffdg21/5fffff7g49/7cfffffeffff7g10/7g61/dg340/7fffff7g29/cg198/dg28/bffff7fffffff",
  "dg46/7fffffbg10/b3g46/7g17/3g53/bffff7g29/7f7g16/bg30/7g15/9ffffff3g23/76g11/eg36/eg11",
  "/cfffffeff7g11/dg12/5g10/7fffffdffdg15/7g10/dffdg346/5g15/7g11/77cfffffffffbfffffdfdg2",
  "7/bbffffdbfdg38/3g114/7g11/5dg40/7g30/bffffffefffbfdfffffffffbfffffdeffffdfffffffefffd",
  "effffffdfffffefffffffffbg13/dffffffffbffffffffdg15/ddfff1fffffbfffff7g12/bg40/dffdg15/",
  "dg88/dfffff"]

/-- Packed bitset 20 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask20 : Nat := sunMask% [
  "g13/bg17/bbbffbfffffbffbg14/bbg34/bbg23/97fffbfbg15/7g18/bfffffbffff3g24/bebfffbfbffff",
  "ddg15/df5g59/dg21/7f7fffdfdffffffffbg11/bffafffffeg14/bbfbg10/effffbg10/bg44/eg45/7g10",
  "/37ffff7g18/7ffffb7ffffbg97/77fffff7ffffddg22/30fffffeffffffff7fffffbff7g10/cg10/5ffff",
  "9g29/dd9g46/bfbg21/bg35/bfbg22/5ffffffaffff9g42/5g23/bffffdg18/7ffff13fffffbfffff3g16/",
  "dg77/96g10/b7fffffffff7f7g51/7ffffffbg237/7ff6g14/7fffff7fffff77fffff7eg35/6g35/7g29/c",
  "g53/bfffffffffbffffffbg28/bg23/bbffffbg55/bag11/dg11/bg10/efffffbffff7fffffff9g15/7eg2",
  "8/b7bff7fbg10/b3fffffffff7g24/bffff7ff3g21/bf7g51/bf3ff7g47/7bg53/3fffff7fffffbg11/3g4",
  "9/effffffff7ffdfffffeff7fffffdg11/77fffff5g10/77ffff5ffdg26/dffdg344/bf5g12/bff5g11/77",
  "cfffffefffbfffffdg25/efffbbffffdbd9g38/bfffff7ff3g20/bg68/bffffbg10/7f7fffffffff1cg10/",
  "7g49/bfffbg13/bfff95g10/bfffffddffff9g11/dfffffff9g15/b7g12/dffffffffbffffffff5g20/1ff",
  "fff3fffff7g12/bg43/dg15/dg35/7fffff7g11/7g23/7f7ffffffffddffff"]

/-- Packed bitset 21 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask21 : Nat := sunMask% [
  "g13/bfbffffeeg23/bg15/bg13/bfefffefffffffffbfafffbfbg21/d5fffff3ffffffeg10/7g11/9ffff7",
  "g19/bffff66fffffffff542fff7f3g131/5f7fff0fffffefff775fffffffff3f2f3f75ff3f3eff7fbfffbf",
  "7fffff7fff3f766f7g20/dg12/afafffffffffbg31/af3g11/7fffef7fffeg13/7fffff7fffag26/e6g33/",
  "7dff7g17/6f77ff6fff6ffff57fffff7ffffdg11/eefeffffffff30fffffefbffffffff7ffbfffffaff6ff",
  "affeffefffffff5fffef7f3fafffffeg15/bfafdbg17/dfffffcg22/bfbfffbeffbg11/bfffffefffbffff",
  "eg22/bg12/effeffffffff5ffffffbg47/7f7ff67f7fff2ffff62fffffbfeg21/3ffff02fffffafffff3ff",
  "ffbff7fffff7ff0ff7fffff6g15/3f7fff6f7ffffffff73fffffbfeg27/0fffffeffff73ffff7ffffff3g1",
  "0/cfffffdg17/77fffffbfffffffff7f3g245/6g16/7ff7fffefff76ff6ffeff6g11/efffffff777f7fff7",
  "ffff6g26/eff5ff7ff2g17/bffffffff7g23/efffffeff6ff6ffffffffeg11/bg50/afbeg20/efffffeg43",
  "/d79f3ffa8g11/5ffffbff3fff1f7ffffffffefffffbffff7fffef7f3fbff77fffff7fff54g28/b7bf7ffb",
  "g10/33fffffbffbfffff6g25/7fff7f7f6f6fff6fffffffffbfff2g17/bg15/bfffbf3fffffffffbf3fbff",
  "3g36/bfffffffffbfffbg26/6g17/7ffff3fffff34ffffbcg10/7fffeffffffffeffeffffffffdg24/efef",
  "df5f7fffcfffffefff7f7g13/ef5fff7f5fffffdfffff5fffef7f7f6fffffffff7fff5g360/0g12/bffff3",
  "ffffff7fff70ffff3fff6fffffbfffffef7fff3ffeg11/cffffbfffafb9g12/bfbfbfbg25/bf3f3f3fffff",
  "3fffffffbg17/7f7f7fffbfff7fffff7fff7g33/bfbffbg10/7f7f7fffffff5cff7fd9dfbf7fffffffff3f",
  "7f6g15/7fbf3g14/eafff9ffffff2ffffffafffb5dffff3ffffbfffff9fffff9fffff9fdfffdfffffffbff",
  "ff7efffffbfff96g10/ddg14/bfdd5f3g13/15fffff7ffffffdf3fb7ffbfffffff9fffbg55/dfff7g35/7f",
  "ffffffdg41/dffff"]

/-- Packed bitset 22 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask22 : Nat := sunMask% [
  "g13/bg31/bg15/bg31/afffbfbg22/7fffffbffffffeg22/9g24/bg16/42fffffbg131/dfffff8g21/bfaf",
  "fffdffffbeffffbg42/dg24/bg173/effff57fffff7ffffdg12/eg10/30fffffeg10/7g28/dfffffffbg27",
  "/dbg46/bfbfffbg53/bg24/5ffffffbg64/62fffffbg23/3ffff02fffffafffff3g16/0g78/2g11/3g11/3",
  "g16/dg36/3g245/6g23/effff6fffffeg35/6g35/6g17/bg65/bg131/aag11/5ffffbffffffbg10/efffff",
  "bg12/bg15/d5g28/b7bffffbg10/b3fffffbg48/efffffffffbg53/bf3ffff3g36/bfffffffffbg30/6g17",
  "/7ffffbfffffb7ffffbeg35/dg24/eg11/cfffffeg21/dfffffdfffffdfffffdg23/dg360/0g12/bffff3f",
  "fffff7ffff0ffffbg36/cg10/b9g12/bfffbfbg27/bf3g15/bg25/bg47/bffffbg12/7fffffffffddg42/b",
  "g17/bg22/5dffffbg24/dg11/bg11/bffff7g30/5g15/bffffff7g10/bg11/9g59/dg89/dffff"]

/-- Packed bitset 23 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask23 : Nat := sunMask% [
  "g13/bffffffeg24/bg15/bg19/efffffffffbfafffbfbg21/d7g12/eg52/6efffffffffd4eg143/bfffffe",
  "ffff7g10/bfafff7fffff7effffbfffff7g11/76eg35/ag11/bg33/3g11/7g23/7fffff7g65/7dg22/7g12",
  "/5g11/dg23/b9g45/5g35/dbg46/bfbg57/bg24/5ffffffbg71/bg23/bffff4bfffffafffffbffffbg11/c",
  "g30/eg10/7bfffffbg29/9fffffeffff7bg11/bg10/dg23/7g16/7fbg269/eg10/eg35/6g29/7fffff6g17",
  "/bg41/6g11/eg11/bg131/bbg11/dffffbffffff9g16/bffff7g23/ddg28/b7bffffbg10/b3fffffbg40/7",
  "g17/bg53/bfbg51/bg30/6g22/3fffff7g17/7g12/eg48/dfffffeg424/0g12/bffffbg10/7cg29/eg11/c",
  "ffffbfffffbbg12/bfffffbg29/bg105/7g11/5dg40/7g23/bffffff2g10/b7fffffbffffbfffffdfffff9",
  "g11/dg23/96g30/dg15/9dg12/dg15/bg154/"]

/-- Packed bitset 24 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask24 : Nat := sunMask% [
  "g13/bfbffffeg24/bg15/bg31/afffbfbg22/5g12/eg22/dg41/4afffffbg131/df7fffdfffffffff77dff",
  "fffffff7fef7ff5ff7f7eff7fffffff7fffff7fff7g26/dg12/afafffffffffbg31/af7g11/7fffff7fffe",
  "g19/7fffag98/5g11/dg14/effffffffb9fffffeg39/5fffff7g25/bfffdbg17/dfffffcg22/bfbfffbeff",
  "bg49/bg24/dffffffbg64/6afffffbfeg26/0g17/bffffffff7ff0ff7fffff6g17/7g14/7g36/bfffffeff",
  "ff7bg11/bg10/cfffffdg34/7fbg269/efffffffeffeff6g32/6g26/eff5ff7ff2g17/bffffffff7g29/eg",
  "26/bg125/7fffffabg11/dffffbffbfff9f7g14/bffff7fffff7fffbg14/dg29/7g16/77g14/eg25/7g27/",
  "eg17/bg15/bfffbfbfffffffffbfbfbff3g46/bg53/3fffffbg17/7g61/dfffffeg25/7g23/eg374/0g12/",
  "bffffbg11/0ffff7g17/7fff7g14/cffffffffefbbg12/bfbfbfbg25/bf3fbf3fffff3fffffffbg29/7fff",
  "ff7fff7g49/7fff7fffffff5dff7fdfdg33/7g42/7fffffbg53/7g176/7fffffffdg46/"]

/-- Packed bitset 25 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask25 : Nat := sunMask% [
  "g13/bffffffeg40/bg31/efffbfbg28/3g29/9g42/6fffff3g131/5fffff5g107/bg106/e7g65/7fffff7f",
  "ffff7ffffdg12/eg10/bbg45/dg31/bfffdbg52/bg53/bg12/eg11/dffffffbg65/6fffffbg23/3ffff0ff",
  "ffffbfffff3g16/0g42/7g35/3g11/3g65/3g245/7g28/efffffeg30/7g40/2g17/bg118/beg70/d7fffff",
  "abg11/5ffffbg23/bg58/b7bffffbg10/b3fffffbg48/7fffffffffbg60/3g36/bfffffffffbg59/bg73/5",
  "fffffdg11/7g53/7g364/0g12/bffffbg11/0g52/bbg12/bfffbfbg45/bg25/bg47/bffffbg28/dfdg35/b",
  "g40/5g196/dg47/dg41/dffff"]

/-- Packed bitset 26 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask26 : Nat := sunMask% [
  "ffffffff9bfffbeg11/89g28/ecfffbdg10/bfag11/dfffffefffbbg23/5fffff3g11/99g16/18fffff8g1",
  "7/ag17/6ffff23ffffdcg15/dfdg39/dfefffffffffdg19/cg17/eg17/dfffffcg29/9fffbfcfffbfffffb",
  "fffffbg13/eg17/cg53/efffffefffbg13/eg27/bfeg22/c6ffffcdffff55g22/e6g29/4fffff6ffff67ff",
  "ffdcg10/32g10/36g16/7g12/0g15/dfffffff3g11/6g10/bffffdbag11/3g17/9g21/bfbfffff1fffffdf",
  "ffbg19/dfffffffffbf3fffbfbg10/8fffff51ffff4fffff89g47/6g17/7ffffabg16/0afffff3ffff0fff",
  "ff8bffff13ffffdg10/903fffdc7g15/bg29/bbag23/6fffffbfffff3g23/2g29/7g11/3fffffeg15/df9f",
  "fffbg10/dfdg17/bfffffdfffffffffdg35/db9g10/6g11/6ffffddfffff5g16/dcffffdfffffddg35/eg1",
  "7/67ffff67fffff7g28/6fffffeeg29/7g17/eg10/07g10/2fffffbg11/9g59/effffffbg15/9cg23/dg10",
  "/9cg22/bg29/dg17/d4fffff8dfffffffffdf5ffff9g10/d1fffffe9g17/bg40/32fff95bffff1g10/999f",
  "fffbg18/7fffffffff9fffffbg23/bfffff99g11/33g16/bg22/919ffffd1ffffdffff9g19/dfffffffffb",
  "g59/bfffffbfffffbfffffbg49/efffd75ffff6dffffedfffff7g15/d7ffffde6fffdfdfffdfffffffeg11",
  "/7g10/6ffffdfcg227/6fffff5fffffeg29/cffffd4ffffdg30/eg34/04g11/3ffff1g11/05fffbf2fffbg",
  "11/bf2g17/6ffffeffffbbeg11/3fffbfbg35/bfffffbfffbfffffbg60/edfffdb9fffdbg22/9eg10/dfff",
  "ffbf3g21/bfbg16/1affff7g17/1dg17/afffff8ffffddg11/ag11/dg17/dg16/77g15/bbfffff1g10/b37",
  "fffffffffbg11/bf7g28/9dg15/dg11/dfbfffffbg15/bfbfffbfbfffffffffbg35/9ffff"]

/-- Packed bitset 27 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask27 : Nat := sunMask% [
  "ffffffffbbfffbeg11/eg30/efffbdg12/ag52/7g11/dbg16/58g23/ag17/effff6fffffdg16/dfdg39/df",
  "eg65/dfffffcg29/9fffbfefffbfffffbg37/dg53/efffffeg17/eg27/bg120/beg10/7eg29/cg65/bg39/",
  "bfffffffbfffffdfffbg35/bfbg10/dg17/eg48/eg22/eg17/9ag10/5fffffefffff1bg15/90bg51/bbbg3",
  "5/bg23/bg178/7g11/5g22/dfffffddg95/eg65/dg11/7g77/effffffbg16/eg34/beg77/ddg35/bg17/bg",
  "41/ag21/9fbg33/bg35/9g13/bg39/d19g10/dffffbg89/bfffffbfffffbfffffbg49/efffd7dfffffdfff",
  "feg23/7ffffdfeg17/eg29/dg227/efffffdg41/effffdg30/eg34/5dg11/bg16/1dfffffbg17/bg22/eff",
  "fffbg12/bfffbg43/bg71/dfffffffffdbg83/9bg22/9g18/bfffffbffffddg41/dg16/7g17/bg16/b3g53",
  "/9dg15/dg35/bg17/bg35/bffff"]

/-- Packed bitset 28 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask28 : Nat := sunMask% [
  "g13/beg46/bg35/bg24/7fffff3g29/9dg23/bg17/6fffff3ffffdg126/dfffffcg29/dfffbfefffbg103/",
  "eg76/eg60/4fffff7fffff7ffffdg12/eg10/36g16/7g12/5g15/dg35/dbg52/bg13/dg39/bg24/5fffffa",
  "bg47/7g17/7fffffbg23/3ffff0fffffebffff93ffffdg11/0ffffff7g46/bg24/6g11/3g23/ag41/3g245",
  "/7g28/6g36/7g40/2fffffbg11/9g118/beg70/dffffffadfffffffffdf5ffff9g10/dfffffffbg17/bg41",
  "/afffb7bffff1g10/99fffffbg58/bg36/bg23/3ffffff3g39/bg59/bfffffbg61/efffdfdfffffdg27/df",
  "ffffdfefffffffffdg265/efffff7g41/6ffffdg30/eg34/0g12/3ffff1g11/05fffbfbg35/7fffffffffb",
  "bg12/bfffbg43/bfffbg66/edffffbbffffbg22/9g11/dg49/bg22/9dg23/bfffffdg11/bg47/7g15/bfff",
  "fff5g10/bf7fffffffffbg59/dg89/dffff"]

/-- Packed bitset 29 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask29 : Nat := sunMask% [
  "g128/3g29/9g42/6fffff3g131/dfffffdg39/bg174/e7g65/4fffff6fffff7ffffdg12/ag65/7g28/bg52",
  "/bg37/dg15/bg12/cg11/dfffffeg48/7g17/7fffffbg16/dffffff7ffff0fffffeg23/0g53/bg24/7g11/",
  "3g298/eg12/7g28/efffffeg30/7g28/cg11/2g136/beg70/d5fffffadg11/5g22/eg60/effff7fffffdg1",
  "1/dg125/3fffffdfffffdg34/bg59/bg71/df5fffffdg11/7g15/dfffffdg31/7g245/eg52/dg30/eg34/0",
  "g12/3g16/0g42/7g10/bg12/bfffbg47/bg78/bg66/bg16/dg23/5dg29/dg23/dg141/dg94/"]

/-- Packed bitset 30 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask30 : Nat := sunMask% [
  "g122/dg35/dffffffeg17/eg17/effffeg132/dfffffdg29/dfffffffffbg11/bg13/eg71/efffffeg17/e",
  "g148/beg41/cg83/dg21/bg13/dg23/dg15/bg12/9fffff5dffff4fffffcg48/eg22/eg17/ceg10/4fffff",
  "cg22/90g22/bg29/bbg335/efffff7g35/eg65/cg11/6g77/eg23/dg34/bdg22/bg48/4ffffffdg244/3g1",
  "1/dg24/dg69/bg11/bg59/d7dffff6fffffedg22/7ffffdfeg17/eg22/6ffffdg229/efffffdg41/effffd",
  "g30/eg34/4dg28/1dfffffeg17/eg17/effffefffffbg16/bg47/bg71/dfdfffdbg83/dg23/dg29/ddg58/",
  "7g16/bbg17/3g22/bg30/9g16/dg11/dg77/bffff"]

/-- Packed bitset 31 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask31 : Nat := sunMask% [
  "decfef8988ag13/8a88ff9899afefeeefbaaaaf888fafecfcff88a8afe8fcaf89caefffddbg13/cddeff98",
  "a8af9acfbf8cccbfffffffcfefff88ccff99d9bfabeabf88c9bf8fc8ffa8f8fff8c9bfa8fcbf88caffffcc",
  "bfffffffeefeffddceff99dfbf9a8fafaaaeafffffffdfcdef8f8cff9c9dafabfeafafaeafa88fafa8fcff",
  "889cafa8ffaf88deeg13/eefeefccceef988caf9e8fafccccefffffffffccefaaaaffd8f9afabffafc888a",
  "f8898afa8f8ffaaaaafa8fcafa8dfffffccag19/9888effaafag25/babfafefeeefebaaefaaaaafeeffffa",
  "aabafabfeafeafaefffeeffffffffeefeefeeeeefbaaaff9a8fafceccffffffffcfccefaa88ff9a99ffefe",
  "eef8a88bf8a88afaafaff8a88affafcaf8acaefffccafffffffeefeefceceef9a88bffbffbfc8f8affffff",
  "fcffcef98f8ff98fffffbfaef99f9bf88f8afa8f9fff8f9afbffcaf8fffeffffcag13/ccffefdcfcefffff",
  "ff8889afffffffefefef8af9ff9899afafafafaaafaf888fafacf9ff8889afe8fdaf88cfefffcdefffffff",
  "efffefefcfefbaabaf9fffbf8f9fbfffffffcfccff8f88ff9fd9bfafaabf8f8ebfffffffeff8ffff88bfef",
  "fcbf8fcafffffdffffffffefffffcfeeff9f8cbfdb8faf988aafffffffdfcfef988aff989bafbbaaaf9a8a",
  "ef988bafb8fbg14/98cfefffceag19/baaaaffeffafddfdg14/8cf8ff9cf9afaffaafaff9afffffffbdf9f",
  "f9cf8afbffdbf8cfaeffffceg13/ddfffffefaaf9b9fbff9f9bfffffffdfddffb999ffb99dbfffffff9999",
  "bf999bbfbbf9ffd999bfbffdff99dbg20/dddfff9999bf9f8fbf8889bfffffffffecff8898ff9899ffbbaa",
  "bf8888ff8f88bfa8f8ff888abfa8fcbf88caffffccg20/98f8ff9a8faf9888afffffffdfccef9889ffdfdd",
  "ffffffff988fef988fbfb8f8ff98f8aff8fcaf98caffffccaffffffffeffefffffff98acef9fdfaf88c9af",
  "ffffffefefefffffff98d9afabefaf89c9af88cdafa8f9ffa8c9bfa8fdaf88cfffffddbffffffffeffffcd",
  "cfef98c9afbbcfafa8c8afffffffeffceffffffff8d9afaffaafefccefa8c8aff8ffffa8c8afffffffb9db",
  "ffffcdg14/ecfeefb9ffbfdf9g15/dfddffffffffdf99bfffffffdf99bg10/9ffdf99bffffdbfdfdbfffff",
  "dbg15/dffffffbbffaffbffff8afffffffcffcef88f8ff98f9afabfaaf88f8afffffffaafaff88f8ffa8fc",
  "bfcffeeffffcafffffffeefeefccfeef98fcaf9bcfaf8cf8afffffffffcfef8888ffffffffabaeaf898cef",
  "8888afffffff8cc8afb9fdbf88caefffccffffffffeeffefccceeffffffffeefefaaafbfffffffcfefef8a",
  "9fffdaffbfabafef9a8faffb8fafbaffff8a8faffaffaf9bdfffffcfaffffffffeffefceefefffffffdb8f",
  "afc8c8bfffffffffcdefc888fff89fafebaaafc889afeaaaafecf8ffc888efe8fdafc8caffffccag13/cdc",
  "effdac8efdecfefc888afffffffffccefa88cff9899afefeeef8889afa88aafb9fbffafabafb9fdbff8cae",
  "fffcceg13/cfceff9889afbb9fbf9999bg13/99f9ffddddffbbfbbf9999bff9ddbfb9f9fffffffff9fdbf9",
  "9dbffffddbg13/dddg15/89c8efffffffffceeg19/ccfdef8cc8efa8f8ffa8c8efa9fcef99dfffffddffff",
  "ffffeefeeffcfeef98c9efffffffccccefffffffcfccef8c9fffbffbafafaaaf8e98af9d99bfbcfaffafea",
  "afacfcaf8ccaefffddbfffffffeefeefcdceef9c8aaffa8faf8888ag19/9f9fafbbaeaf8888ff999fbfa8f",
  "8ff8a8aafaffcef88caefffccaffffffffefeeffcceeffcccef9bffefd98dafffffffdfccffdd9cfffd9da",
  "fbbaebf9d8caf998eafbdfdff99cffff9fcaf99ceefffdcag10/eefffffff998dafffbfbf999dbffffffff",
  "fddff99fdff999dffbbffbf99bdff99ffbfb9fdff99dfbfb9fdbf99dfffffddbg19/99fdff9b8fag15/cce",
  "fffffffd999afffeeefabafef89aaafbffaff8988affffdbf8bcaefffccag14/dcefff988af9aafaff88fa",
  "g13/8c8fff999fbfafafef888fbf888fafaaffff9e8faff8ffaf88cfffffcfafffffffeeg10/988fff"]

/-- Packed bitset 32 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask32 : Nat := sunMask% [
  "decfef8988ag13/8888ff9899afefeeefbaaaaf888fafecfcff88a8afa8fcaf89caefffddbg13/cddeff98",
  "a8af9acfbf88c8bfffffffcfcfff88c8ff99d9bfabeabf88c9bf8fc8bfa8f8fff8c9bfa8fcbf88caffffcc",
  "bfffffffeefeffddceff99dfbf9a8fafaaaeafffffffdfcdef8f8cff989dafabfeafafaeaf888fafa8fcff",
  "889cafa8ffaf88deeg13/eefeefccceef988caf9a8fafccccefffffffffccefaaaaff98f9afabffaf8888a",
  "f8898afa8f8ffaaaaafa8fcaf88dfffffccag19/9888affaafag25/babfafefeeefabaaafaaaaafeeffffa",
  "aabafabfeafaafaefffeeffffffffeefeefeeeeefbaaaff9a8fafceccffffffffcfccef8a88ff9a99ffefe",
  "eef8a88bf8a88afaafaff8a88affafcaf8acaefffccafffffffeefeefceceef9a88bffbffbf88f8affffff",
  "fcffcef98f8ff98ffffbbfaaf99f9bf88f8afa8f9fff8f9afbffcaf8fffeffffcag13/ccffefdcfcefffff",
  "ff8889afffffffefefef88f9ff9899afafabafaaafaf888fafa8f9ff8889afa8fdaf88cfefffcdefffffff",
  "efffefcfcfefbaabaf9fffbf8f9fbfffffffcfccff8f88ff9f99bfafaabf8f8abfffffffaff8ffff88bfaf",
  "fcbf8fcafffffdffffffffefffffcfeeff9f88bf9b8faf988aafffffffdfcfef988aff989bafbbaaaf988a",
  "af988bafb8fbg14/98cfefffceag19/baaaaffeffafddfdg14/8cf8ff9cf9afaffaaf8ff9afffffffbdf9f",
  "f9cf8afbffdbf8cfaeffffceg13/ddffffbefaaf9b9fbff9f9bfffffffdfddff9999ff9999bfffffff9999",
  "bf999bbfb9f9ff9999bfbffdff99dbg20/dddfff9999bf9f8fbf8889bfffffffffccff8898ff9899ffbbaa",
  "bf8888bf8f88bfa8f8ff888abfa8fcbf88caffffccbg19/98f8bf9a8faf9888afffffffdfccef9889ffdfd",
  "dffffffff988faf988fbfb8f8ff98f8aff8fcaf98caffffccaffffffffeffefffffff98a8af9fdfaf88c9a",
  "fffffffefefefffffff98d9afabebaf89c9af88c9afa8f9ff88c9bfa8fdaf88cfffffddbffffffffeffffc",
  "dcfef98c9afbbcfafa8c8afffffffeffcefffffffb8d9afaffaafefccefa8c8afb8ffffa8c8afffffffb9d",
  "bffffcdg14/ecfeefb9ffbfdf9fbg13/dfddffffffffdf99bfffffffdf99bg10/9ffdf99bffffdbfdfdbff",
  "fffdbg13/dfdffffffbbffaffbffff8afffffffcffcef88f8ff98f9afabfaaf88f8afffffffa8faff88f8f",
  "fa8fcbf8ffaeffffcafffffffeefeefccfeef98f8af9b8faf88f8afffffffffcfef8888ffffffffabaaaf8",
  "988af8888afffffff8888afb9fdbf88caefffccffffffffeeffefccceeffffffffecfefaaafbfffffffcfc",
  "fef8a9fff9affbfabafaf9a8faffb8fafbaffff8a8faffaffaf9bdfffffcfaffffffffeffefceefeffffff",
  "fdb8fafc888bfffffffffcdefc888ffd89fafebaaafc889afeaaaafe8f8ffc888afe8fdafc8caffffccag1",
  "3/cdceffd888afdecfef8888afffffffffccef8888ff9899afefeeef8889af888aafb9fbffafabafb9fdbf",
  "f8caefffccag13/cfceff9889af9b9fbf9999bg13/99f9ffddddffbbbbbf9999bff999bfb9f9fffffffff9",
  "fdbf99dbffffddbg13/dddg15/89c8efffffffffceeg19/ccfdef88c8efa8f8ff88c8efa9fcef99dbffffd",
  "dffffffffeefeeffcfeef98c9efffffffccccefffffffcfccef8c9fffbffbafafaaaf8c98af9d99bfbcfaf",
  "fafaaafacfcaf8ccaefffddbfffffffeefeefcdceef9c8aaffa8faf8888ag19/9f9fafbbaaaf8888bf999f",
  "bfa8f8ff888aafaffcaf88caefffccaffffffffefeeffcceeffcccef9bffaf998dafffffffdfccff999cff",
  "f99dafbbaebf998caf998eafb9fdff998fffb9fcaf99ceefffdcag10/eefffffff998daffb9fbf999dbfff",
  "ffffdfddff99fdff999dffbbffbf999dbf99ffbfb9fdff999fbfb9fdbf99dfffffddbg19/99fdbf9b8fag1",
  "5/ccefffffff9999afffeeefabafaf898aafbffaff8988affffdbf89caefffccag14/dcefff988af9a8faf",
  "f88fag13/888fff999fbfabafaf888fbf888fafa8ffff988faff8ffaf88cfffffcfafffffffeeg10/988ff",
  "f"]

/-- Packed bitset 33 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask33 : Nat := sunMask% [
  "ffffeffbbfeg13/cfffffdbbg15/cfafeffdg10/ebffefcfffeg19/ddfffff9fffffbffbffeffbg13/efeg",
  "10/bg12/effffag10/eaffbfefefffffeg10/effffffeffffbffbffaafaffabfeg11/efffffffffbfbffbf",
  "fbfffffffffbffff8g35/effeffcefeffeefffffafbffeffeg11/efffeg13/bfffffffefbfaffcg10/ebff",
  "efefffffffefag20/8efffffafag29/bg17/ag13/efffafeg31/efffffbfbg25/dfbg15/dfbfbg19/dffff",
  "fffffbg26/bffbffeffeg13/ddfffffbfffffbg17/9g14/bfcfffefffffeg13/dcfffffcg12/bg13/efdff",
  "fffffbfbfffbfbfffffffdfbfag17/afdfefeg17/efffefefffefbfffffffffbg15/dfefffdg35/efffffd",
  "feg21/dfefffffeg10/eg17/dg29/cg20/efffffeg101/eg38/bffbg39/bfbffbg76/eg47/eg39/efffffa",
  "g13/dg23/dfefbg17/bfdfeg29/eg112/befefffffag11/effffffffbffbfffffbg11/ag27/eg16/effeff",
  "bffbg33/bg76/ag53/ag11/ag23/efffffefffffeg114/effffabg15/efffffffffbffbbg13/bffag11/af",
  "fbfdfffffffefbg13/deeg13/bffaffbg13/cg12/bffbg11/bg13/eaffffcfffffffffbg14/dfffffaffff",
  "ffefeg21/efffffbfbg35/bfffefefffefeg26/bbfbg32/bffbg14/9g11/bffbg26/dg20/eg11/eg29/eff",
  "9g14/efdg18/eg50/bg15/bg15/efffffefffffffffbg15/eg10/bbfaffabfag19/dfbfbffbbfffffffffd",
  "fbfbffcg10/efffefcfffeg14/effffffffeffcg38/bfffbfbfffffffffbfag17/eg11/ag11/eg11/bffff",
  "fbfffffbg20/bbg19/bffbg14/bg32/bffffffbfbg27/bfbg35/bfefefffffefbg21/eg10/abg15/ddffff",
  "ffbfbg20/eg11/affafffffffffefaffffffffeg16/"]

/-- Packed bitset 34 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask34 : Nat := sunMask% [
  "g24/dg71/ddg101/eg17/effag17/eg17/bg50/effeffceg35/eg28/dg10/eg45/ag215/bg19/ddg29/dg4",
  "1/cg50/bg11/bg21/efeg17/eg37/dfeg39/eg29/dfeg34/dg50/eg107/eg271/dg25/efbg21/eg145/eg3",
  "5/bg11/bg47/eg355/eg27/bg14/eg64/eg41/eeg29/dg36/eg47/efeg35/bg35/bg14/dg143/eg82/eg45",
  "/bg47/bffdg92/bg53/eg125/bg170/eg23/eg16/"]

/-- Packed bitset 35 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask35 : Nat := sunMask% [
  "ffffffffbg41/bg64/eg16/eg30/eg10/eg24/eg17/eafaffebg13/eg11/bfffffbfffffffffbg40/effff",
  "fdeg11/affffeg18/eg28/cg10/eg13/eg29/efag29/bg31/eg43/bfbg77/bg29/bg19/dg51/efffffeg49",
  "/dg27/ag23/eg39/bg15/dfeg39/efffffffeg21/dfeg16/eg17/dg29/cg20/efffffeg101/eg81/bfbg16",
  "7/eg19/dg25/efbg21/eg143/efeg29/bg17/ag27/eg358/eg16/eg27/bffeg11/eg44/bg19/cg15/bg25/",
  "eeg14/bg14/dg12/efeg29/bg39/efefffeg29/bfbg35/bg14/dg143/eg50/bg15/bg15/eg43/bfbfffbg2",
  "5/bfffbg11/bfbffdg86/bfffbg11/bfag29/ag11/eg65/bg59/bg29/bg45/efbg32/ebg25/bg20/eg11/e",
  "g12/efaffffffffeg16/"]

/-- Packed bitset 36 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask36 : Nat := sunMask% [
  "fffffffbg16/dfffffdg36/bffffdg23/dffffffbg28/eg25/eg15/efffbfefeg23/efffffffbffffffffb",
  "g14/eg11/bg20/8g35/efffffeg32/efffeg23/bfbffcg10/ebffefeg30/8eg37/bg17/bg13/efffafeg31",
  "/eg121/eg59/bfdg87/bg17/afffffeg29/bfffffffffbg15/dfeg39/efffffffeg23/efffffeg58/cg170",
  "/bg39/bfbg173/ag39/efbg21/eg29/eg121/ag23/bg17/bg47/efffffbg33/bg298/bg44/bffag11/affb",
  "g171/eg43/bfffffeg86/bg11/bg50/eg11/eg49/dg18/eg50/bg83/bg19/dfffbg20/dg16/dg30/dg38/b",
  "g17/bg17/eg23/eg45/bg19/bffbg14/bg32/bg36/bfbg35/bfeg31/eg27/ddffffffffbg20/eg11/eg23/",
  "eg16/"]

/-- Packed bitset 37 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask37 : Nat := sunMask% [
  "g24/dg71/ddg34/eg25/eg15/efffffffeg23/eg31/eg11/bfffffbg50/effeffcefefffeg25/efffeg28/",
  "dg47/ceg37/bg17/bg13/eg37/eg271/bg23/eg17/efffffeg31/dfeg39/eg31/efffffeg79/eg405/efbg",
  "21/eg29/eg145/bfffffbg11/bg47/eg365/bg17/bg14/eg224/eg86/dg302/bg17/bffdg47/dg38/bffff",
  "fbg11/bg41/eg155/bg39/eg57/ddffffffffbg32/eg23/eg16/"]

/-- Packed bitset 38 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask38 : Nat := sunMask% [
  "feefeffbbaag13/df8affdbbfbfefeeeg14/efeffffffffeafeafcfcaefffdfbg13/effefffffbbg26/bee",
  "fffbfbbfebeeg10/effffafaffffffffeffebfefebffffefbg10/effffeefffbffbfffefeffeg14/efffcc",
  "fffdddfffffeeffffffffeeffffcfefffffffffcg23/efefffeeefffedcfffeafbg20/baaffffffffefffb",
  "fffffffd898bff8f8ffffffffe8fdafefdfffffcg28/bbfbg26/bbfbfeffeeffffffffbfebffeg10/ebfea",
  "ffffeg15/effffeeeeeffabffffbbfbg15/ddfffb9fffdb99g14/db99bffbfbfffffffffbfdbfffffffffd",
  "fbg20/b99bfffffbffeffafffffffeffcefddfeg11/eeg14/cf9g11/dbfdfffefffffag13/eefffffcfcef",
  "fffffffafbffffffffefffffdbg14/efffffffcaffbffef9ffffffffeafdafcfffefffffeg20/afbafffff",
  "bfffbfbg13/df88ffdfd9bfeffabg16/8ffffffffeffcbfcfceg22/eeffffdcffffefeffababfffffffffd",
  "ffff9cffffb9fbfffeeeffffffff88bfff8g18/cfefffffag20/bbafffeffag20/dg14/eg29/bfffffeg26",
  "/effaffbbfbg26/bbfbg14/bbbbffbfbg17/bg27/bbbbfffffbffbffbg14/bfffffbfffffbffbg11/bffag",
  "11/bg35/afffffaafafffffbfffffffffddffdff9g20/d8cfbff8f8fffffffff8fcefdfeaffffcfaffffff",
  "ffeg11/cfcffffffbffafbffffffffefffefffffffd9f9ffebefafffffffc9cdg14/effdafcfffffffdfbf",
  "fffffffeffffefeffff8d9affbefeffafbag20/bfbbfeffefffffffffafebg22/bffffeg47/ddg10/99bg2",
  "2/9g11/dbfffdbffffffbg26/affbg13/effcefddfcffdff9g21/afaffffffffe8fcbfcffeefffffafffff",
  "fffefeefeefeeff8fcag110/effeffag14/effbfffffbffbfffffeffffffffbffbffag11/affag11/ag11/",
  "eg15/afaffbfebg10/defdbacfffbbfbffbaeaffffffffabebffcfeffffffffe8fdefcfeeg20/effffffaf",
  "ceg110/bbfbffffbbg14/9f9ffddddfffbffbfffffffffddbff9f9fffffffff9fdffffdfffffdg36/ag11/",
  "eg26/effffffffaffffffffeffcffdg20/efffffefffff9g22/dg13/bfffafbfffffffdd9fbffeg10/ecff",
  "ffcfcfffffdg10/effffefeffffd9ffffbffaffffaag19/dfffbffbfeefffffffd9fffff8f8ffffffffeff",
  "fefcffaeg14/efefffffeeffcfceffbg18/dcfffffffffd9dbffbaefffffffffbbebg14/dfcefffceeffff",
  "fag10/efffffffffdddffffffbffbffbg10/dfff9fdffd99fffffffbffffffffbffbff9fdfffffffffdfdb",
  "fdfdfffffdg22/9fdfffbffbg27/bfbg37/dfdfffffdfbg20/d9dbffaffaffaffeg13/ddffffdfffbg20/a",
  "g11/8ffag11/affffffffeg16/"]

/-- Packed bitset 39 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask39 : Nat := sunMask% [
  "feffeffbfag16/effffbffbg20/efeffffffffeafeffeffaefffffbg56/bfffffbg17/afaffffffffeffef",
  "feffbg17/eg16/efeffeg14/efffedfffdfdg15/efffffcfefffffffffdg23/efefffeeg11/ag23/eg22/b",
  "b9fffcf9ffffffffe9g12/eg29/bfbg29/bg16/eg14/effefffffeg33/bbfbg16/dffffffffdffdg14/dbb",
  "9bffbfbfffffffffbfdg12/bg29/bffeg14/efddg29/dfbg14/dfffefffffeg49/dg32/9g11/dffdfffeg3",
  "5/bg19/dfefffffffbffffbbg16/dffffffffeffdffcfeg23/eg121/bg71/eg32/bbg46/bbfbffffbg17/b",
  "g141/bbfag16/dfffffdg21/befbffbf9fffffffffdfcffffeaffffefeg29/bg32/bffbg28/dffdg37/efe",
  "g29/bg14/efebg27/eg60/dg23/9g51/bg19/eg33/bg10/ebfeffeffeg144/effag14/eg32/ag11/ag14/e",
  "g27/affffffeg11/defdfedfffffffffbbfbffffffffabfbg13/e8ffffcffeg269/eg35/affffffffeffff",
  "fdg69/bg31/efffffeg25/eg10/bffaffffag27/bg10/dbfffffcfcg14/cffaeg14/efeffffffeg28/dg11",
  "/dbfffbg11/bebg16/cffffeeffffffag10/eg21/bg13/dffffffffd9g17/bffbff9fdg11/dg42/bg29/bg",
  "47/bg26/efffffag26/bg20/eg11/8g14/bffffffffeg16/"]

/-- Packed bitset 40 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask40 : Nat := sunMask% [
  "g26/eefffbffbg20/efeg17/aeg19/eg38/efffbg23/afaffffffffeffffffffbg39/eg14/effffdg27/cg",
  "11/cg23/efffffeg36/eeg20/dbf9fff8f8ffffffffe8fdg104/effebffffeg53/dg93/effeg11/efddfeg",
  "27/cfbg12/bfdfffeg38/ag10/efffffdg24/afffffff9ffffffffeafdffffffeg57/edg41/dbg27/eg187",
  "/bfffffeg194/ag73/dg26/deeffff8f8fffffffffcfcefdg42/afbffffffffefffefffffffdffdg14/cbe",
  "dg14/effdafdg18/effffefeg16/effeg118/dg35/9g11/dbg67/dg24/afaffffffffe8feffdffeeg14/ef",
  "fefeeffeg137/eg11/bg20/bg11/bffbg23/eg22/eg11/defdfecfffbffbg14/bbefffffeffffffffe9fde",
  "fdffeg269/eg26/effffffffeffffffffeffcffdg69/bg31/ecffffdg18/effffefeg18/eeg37/dbfffffa",
  "fag14/dffaeg14/eg37/dg11/dbg34/ceffffeg57/dfdfffdg23/dg13/dbg71/bg80/ag22/dfffbg20/eg1",
  "1/affag20/eg16/"]

/-- Packed bitset 41 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask41 : Nat := sunMask% [
  "fffffffbfbg16/eg28/efeg17/aeg19/eg42/bfbbg15/effffafag12/bfeffbg22/effffbffbffffffffeg",
  "14/effffdfffdg23/cfefffffffffeg23/efffffeg36/eg22/dd8fff8fcfffffffffbffbg86/bfefffeg14",
  "/bffffeg20/eeeffffag24/ddffffdfffdfddg70/ddfffffffffeffafffffffefffeffdg44/bfdg23/eeff",
  "ffffffeg10/bg38/cffffffff9g14/efffeg28/beg11/bg15/cdffdfdg37/bfcffeg22/eg16/efag10/dff",
  "fffcfffff9fbg14/88bfff8g47/bbbg105/effbg51/bg53/bbbg56/eg62/bg38/aeffffbfbg45/eg11/efb",
  "ffffffffefffeg47/bfcg18/effffefeffffefbag10/bag20/bffbg14/bfeg23/bg52/ddg11/dg23/9g17/",
  "bg62/dffbg21/afafffffffffaffffdfffeg14/effefeeffeff9ffag116/eg14/effffffffbffbg14/bfff",
  "ffag11/affag23/eg20/bfebg10/defffedfffbffbg14/bbefffdfefffffffffbffefcffeg20/effffffbf",
  "deg226/eg11/eg35/eg14/dg32/dg22/dg13/bg15/dg45/efefffffdg12/aeg38/9fffff8f8g12/efefffe",
  "g14/eg11/effeg22/dfffffffffdbdbg35/efffffeg26/dfdfffffffffbffbg19/dd9g16/bfffff9fdg12/",
  "bfdg30/dfdg34/bfbg70/dg27/dffffffffbg20/eg11/affag20/eg16/"]

/-- Packed bitset 42 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask42 : Nat := sunMask% [
  "fffffffbbfbg15/dfffdg36/bffbfdg33/bg51/eg15/efffbfefeg23/efffffffbffffffffeg14/effffff",
  "ffdg17/efffffcg11/eg23/efffffeg36/eg22/bdfbffcg10/ebffefeg87/bg13/efffag33/bg121/eg11/",
  "eg47/bfdg83/cfffbg13/efffafcfffeg29/bfffffffffbfbg15/efffdg35/efffbfcfeg23/eg16/eg18/d",
  "g22/edffffcg18/dg103/bg35/bg51/bfbg110/eg62/bfffffffffdg29/cfbg21/eg55/efffffffddg40/c",
  "g18/effffffeffffcdg13/ag23/bg17/bg218/ag11/ag23/efffffeg125/eg14/effffffffbffbg14/bffb",
  "ffag11/affag23/eg20/bffbg15/effffbffbg14/abfbg13/eaffffcfeg28/ag292/dg69/bg15/dg47/eff",
  "fff9g13/eg38/bfffffcg10/efffefefffeg14/eg11/cg38/bg17/bg17/efffeg40/bffbg19/dd9g16/bff",
  "bff9g14/bfffdg28/dg36/bfbg68/d9g28/dffffffffbg20/eg11/effeg20/eg16/"]

/-- Packed bitset 43 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask43 : Nat := sunMask% [
  "g156/efeefffffaffffffffaffebfefeag14/effeffffeeg14/ag15/effffdffddffbg13/a8fffff8feff9",
  "fffbfaaffaffbg16/eefeffcefeefbbg25/ceg25/bdf8fff8f9ffbbffbfbbffbfbbg28/bfffeg56/effffb",
  "bbfbfaffeaffefeg20/eeefefbaag117/effaafffffffefffeffeg22/8ff8g11/9bfffffbg25/ceg16/aff",
  "bbg16/dg20/8ffffffff9ff9ff9ffefffafafffeg29/afffffffbfbfbfffffffefdfffffcg30/8ffff99bf",
  "effebfafeeg14/efffffffeeff9fcfbfffffffffbaefffffffffdfefffdg22/cdffff8fbg15/bg29/abfeg",
  "26/efffffffbg23/bfffffbfffffffffefag27/eg14/bg37/bfbbg20/bg43/eg16/ddffffddg22/cffffdd",
  "dffffeg46/bfafbfffffffffddfffffdg20/bacffffbf9ffbbf9bfffffffbaeeg15/effefffffffbaafeff",
  "fffffffeg13/eg50/eg17/effffdfcfeffeefefffffffafeaag20/bfbbg14/accfffaffffbbfdbfffffffb",
  "bfbg20/eefeefbg25/ddg10/dg24/9fffffbbg10/bg254/afffbg11/effffffffbffbg14/bfffffaffffbb",
  "fffffaffag23/eg21/eeg10/dfffffedfffddg16/efefffcfefffddfffeeffffeeeeg20/cfcfffdecg228/",
  "eeg10/eeg26/eeefffefeffffdfffeffeeg19/eefeg32/efdceg10/bbg13/bfd9fffffaffbffbbfeffeeff",
  "ffag14/effeffefceefbf9fbfffffffefaabg21/9g16/99ffffff8fffbbbbfffffefeaefeg14/efeefffee",
  "fffeefeg22/dfffdfdfffdffbg25/99ffffffffafbbg28/9bbfbg22/dffffffffdfdg15/dffffffffdffdf",
  "dg66/dfffffffffbbfbg14/dg11/dddfffffffffbg24/dfffff9g28/cfffff9ffbg13/aafffffeffffffff",
  "bffaffag19/eeg10/9affff"]

/-- Packed bitset 44 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask44 : Nat := sunMask% [
  "g156/efeg15/efffbfefeg15/efffffffeg31/efffffffddg16/effffffcg10/eeg22/eeffffdeg32/eg32",
  "/8g11/bffbg92/eg10/efffag33/bg121/eg59/bg85/eg17/efffafefffeg29/bfffffffffbfbg15/cg39/",
  "efffbfefeg15/efffffffeg29/dfffffdg28/cg155/eg14/bg39/bg112/eg62/bfffffffffdg29/eg23/eg",
  "55/eg73/dfcffffeg14/ag39/eg89/dg313/effffffffbffbg20/ag11/affag23/eg39/eg39/efffffefeg",
  "21/dfeg235/eg11/eg32/eg35/eg36/dg69/efffffffcfffffbg145/bg35/eg67/dfdg107/bfbg63/dffff",
  "f9g28/dfffffbffbg20/eg34/eeg11/affff"]

/-- Packed bitset 45 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask45 : Nat := sunMask% [
  "g156/effefffffaffffffffbfffffeffag17/effffeg36/dg20/effffffcfefffffffffeg28/eeg58/bff8",
  "fffafdffbbffffbbffffbg90/eg10/bffffffffeg20/eeeffffag121/effffffffeg29/cffcg44/eeg16/b",
  "ffbg17/dg20/8ffffffff9fffffdffffffffag41/bfbg17/cg45/affeg22/eg17/bag10/dfffffdg22/edf",
  "fffcg47/bbg36/bg23/bg45/eg52/bfbg21/bg60/ddffffddg22/cffffdddffffeg88/baeffffbfbffbbg1",
  "0/bg18/eg11/eg95/effffffeffffeg53/beg10/bg66/ddg35/9g17/bg254/bg24/bg17/bfffffaffffbbf",
  "ffffag49/eg16/edfffdg19/efffdfefffdg10/effeg20/efeg234/eg11/eg35/effffdg30/eg34/dg27/b",
  "fdfffffffffbg35/efefffffbg12/ag47/ag33/efefffffffffeg25/dfffdfdfffdg29/9g76/dfdg15/dff",
  "ffffffdffffdg77/bg71/9g28/dfffff9g23/eg35/eg11/affff"]

/-- Packed bitset 46 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask46 : Nat := sunMask% [
  "g271/dg113/bfffffbfffffbg474/bg17/dg101/dfffffdg23/dffffdg17/bg29/bbg161/bg82/ddffffdd",
  "g22/dfffffddg310/bdg10/bg11/bg407/bg11/bfffffbg60/dg10/ddg22/dg330/dg65/dg29/dg53/bg64",
  "/bg186/dg124/dg11/ddg10/bg30/9g28/dfffffbg17/bg53/bffff"]

/-- Packed bitset 47 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask47 : Nat := sunMask% [
  "g156/eg17/efffbfeg17/eg39/efffffffddffbg13/effffffcg10/eaffag19/eeffffdeffeffbg59/cfff",
  "ffbfffffbg95/eg10/efffag26/effffffbg159/cg15/bfffffbg25/dg59/eg21/afefffeg29/bg21/dfff",
  "ffdg35/dfbfefffffeg17/eg37/dfffffdg23/dffffcg47/bbg28/eg77/eg54/bg82/ddffffdg23/cffffd",
  "ddg149/bg25/eg73/dfdffffeg54/dg10/bg110/bg281/effffffffbg23/efffffbfffffaffeg23/eg85/e",
  "g23/dg249/eg43/eg24/eg36/dg29/dg39/efffffffdfffffbg64/bg80/bg25/dfffffffffeg33/bfbg31/",
  "dfdg15/dg120/ddg35/dfffff9g28/cfffffbffbg20/effffffffbg25/eeg11/affff"]

/-- Packed bitset 48 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask48 : Nat := sunMask% [
  "g128/eg27/efefffeg11/efffbfefeg15/efffffffefffffffbffffffffbg14/efffffffddffbg19/e9g10",
  "/eaffafdfffeg13/eeffefdcffeffbffbg23/eg32/dg11/bffbg32/8g38/bg15/afffeg11/efffafffffeg",
  "27/ag181/bfdg105/afffffeg17/efffffefffffbfffffffffbg11/cfffffcg27/eg11/efffffffcg15/ef",
  "ffffffefffffeg23/dfffffdg28/dg18/dg58/eg77/eg54/bg77/efffffffffdddg22/dg47/dg12/bg11/d",
  "g29/eg23/cg19/efffffffffag23/efefffffffdddg21/eg17/cfdg21/dfcffffccg34/bdg41/dg25/efff",
  "ffbg33/bg39/dg258/bg23/bffbg20/bg11/affbg152/bbg58/bffbfffffeg21/effffbg35/ddg22/bg11/",
  "bffbfffdg22/ddg29/efeg27/eg21/dfdg16/eg36/eg69/eg13/bg11/bg21/df9fbg15/bg21/dg30/ddg11",
  "/bg11/eg13/bg35/efdg21/efffffffffafbg31/dd9g22/9g11/bffbfffdg28/9g74/bfcfcg28/98g28/cf",
  "ffffbffbg19/eg35/eeg11/affff"]

/-- Packed bitset 49 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask49 : Nat := sunMask% [
  "g156/efeg15/efffbg19/eg24/bg26/bg31/ebffag19/eeffefdcffeg62/dg47/cg38/bg31/efffag33/eg",
  "181/bg107/ag23/efffffefffffbg27/eg39/eg23/efffffffefffffeg357/dg24/dg47/dg24/dg29/eg53",
  "/eg142/bg68/efffffbg380/bg11/ag155/bg62/bg27/eg64/bg14/bg235/eg47/dfdfbg68/ddg37/bg35/",
  "eg23/eg11/bg56/bg11/bffbg32/bg74/bg33/cg28/dffffffffbg56/eg16/"]

/-- Packed bitset 50 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask50 : Nat := sunMask% [
  "g156/efefffeg11/efffbfefeg15/efffffffefffffffbg23/efffffffddffbg19/e9g10/eaffffdg17/ee",
  "ffffdcffeffbffbg23/eg32/dg11/bg35/9g58/eg11/efffag33/ag181/bfdg105/afffffeg23/efffffbf",
  "ffffffffbg17/eg27/eg11/efffffffeg15/efffffffefffffeg29/dg28/dg18/dg191/bg173/bg11/dg29",
  "/eg23/cg29/eg25/eg49/cg23/dfcffffccg34/bdg41/dg25/efffffbg33/bg322/bffbg20/bg11/affbg3",
  "83/eg49/dg18/eg106/eg13/bg37/bg68/dg38/bg35/eg23/eg43/dd9g22/9g14/bfffdg28/9g76/efeg29",
  "/8g28/dffffffffbg19/eg35/eeg16/"]

/-- Packed bitset 51 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask51 : Nat := sunMask% [
  "g156/efffffeg11/efffbfeg17/eg15/bg23/efffffffddffbg19/e9g10/eaffag19/eeffefdeffeffbg26",
  "/eg32/dg11/bffbg32/bg58/eg11/efffag33/bg181/bg107/afffffeg23/efffffbg55/eg11/eg23/eg37",
  "/dfffffdg28/dg77/eg220/ddg23/dg72/dg83/bg25/eg80/eg491/bg11/ag386/eg68/eg106/eg13/bg14",
  "5/bg35/eg23/efffffffffbfbg31/dddg22/dg47/dg76/eg30/99g28/cfffffbffbg19/eg35/eeg11/afff",
  "f"]

/-- Packed bitset 52 in the quad geo3r07pos y certificate. -/
noncomputable def certificateQuadGeo3R07PosYMask52 : Nat := sunMask% [
  "g156/efffffeg11/efffbg19/eg47/ddffbg19/e9g10/ebffag19/eeffefdcffeffbffbg56/dg106/eg11/",
  "efffag215/bg107/ag29/efffffbg55/eg11/eg23/eg43/dg28/dg298/ddg23/dg47/dg24/dg183/dfdfff",
  "fcdg34/bg74/bg380/bg11/ag218/bg92/bg250/eg49/dfbg68/ddg37/bg35/eg23/eg11/bg31/dddg22/9",
  "g11/bffbg32/9g74/bg33/dg28/dfffffbffbg56/eg11/affff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R07PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R07PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R07PosYMask2
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := (sunMask% ["g3240/"])
private noncomputable def m8 : Nat := certificateQuadGeo3R07PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo3R07PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo3R07PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R07PosYMask6
private noncomputable def m13 : Nat := certificateQuadGeo3R07PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3240/"])
private noncomputable def m15 : Nat := certificateQuadGeo3R07PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo3R07PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo3R07PosYMask10
private noncomputable def m17 : Nat := certificateQuadGeo3R07PosYMask11
private noncomputable def m18 : Nat := certificateQuadGeo3R07PosYMask12
private noncomputable def m19 : Nat := certificateQuadGeo3R07PosYMask13
private noncomputable def m20 : Nat := certificateQuadGeo3R07PosYMask14
private noncomputable def m21 : Nat := certificateQuadGeo3R07PosYMask15
private noncomputable def m21c0 : Nat := certificateQuadGeo3R07PosYMask16
private noncomputable def m22 : Nat := certificateQuadGeo3R07PosYMask17
private noncomputable def m23 : Nat := certificateQuadGeo3R07PosYMask18
private noncomputable def m24 : Nat := certificateQuadGeo3R07PosYMask19
private noncomputable def m25 : Nat := certificateQuadGeo3R07PosYMask20
private noncomputable def m26 : Nat := certificateQuadGeo3R07PosYMask21
private noncomputable def m27 : Nat := certificateQuadGeo3R07PosYMask22
private noncomputable def m28 : Nat := certificateQuadGeo3R07PosYMask23
private noncomputable def m29 : Nat := certificateQuadGeo3R07PosYMask24
private noncomputable def m30 : Nat := certificateQuadGeo3R07PosYMask25
private noncomputable def m31 : Nat := certificateQuadGeo3R07PosYMask26
private noncomputable def m32 : Nat := certificateQuadGeo3R07PosYMask27
private noncomputable def m33 : Nat := certificateQuadGeo3R07PosYMask28
private noncomputable def m34 : Nat := certificateQuadGeo3R07PosYMask29
private noncomputable def m35 : Nat := certificateQuadGeo3R07PosYMask30
private noncomputable def m36 : Nat := certificateQuadGeo3R07PosYMask31
private noncomputable def m36c0 : Nat := certificateQuadGeo3R07PosYMask32
private noncomputable def m37 : Nat := certificateQuadGeo3R07PosYMask33
private noncomputable def m38 : Nat := certificateQuadGeo3R07PosYMask34
private noncomputable def m39 : Nat := certificateQuadGeo3R07PosYMask35
private noncomputable def m40 : Nat := certificateQuadGeo3R07PosYMask36
private noncomputable def m41 : Nat := certificateQuadGeo3R07PosYMask37
private noncomputable def m42 : Nat := certificateQuadGeo3R07PosYMask38
private noncomputable def m43 : Nat := certificateQuadGeo3R07PosYMask39
private noncomputable def m44 : Nat := certificateQuadGeo3R07PosYMask40
private noncomputable def m45 : Nat := certificateQuadGeo3R07PosYMask41
private noncomputable def m46 : Nat := certificateQuadGeo3R07PosYMask42
private noncomputable def m47 : Nat := certificateQuadGeo3R07PosYMask43
private noncomputable def m48 : Nat := certificateQuadGeo3R07PosYMask44
private noncomputable def m49 : Nat := certificateQuadGeo3R07PosYMask45
private noncomputable def m50 : Nat := certificateQuadGeo3R07PosYMask46
private noncomputable def m51 : Nat := certificateQuadGeo3R07PosYMask47
private noncomputable def m52 : Nat := certificateQuadGeo3R07PosYMask48
private noncomputable def m53 : Nat := certificateQuadGeo3R07PosYMask49
private noncomputable def m54 : Nat := certificateQuadGeo3R07PosYMask50
private noncomputable def m55 : Nat := certificateQuadGeo3R07PosYMask51
private noncomputable def m56 : Nat := certificateQuadGeo3R07PosYMask52

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7, 25256, 25273, 28288, 58935, 75785, 69909, 47941, 82187, 203151, 31679, 51687, 92703, 79223,
    49927, 82737, 51444, 8324, 185592, 20318, 69980, 203152, 165421, 203184, 79313, 92340, 204293,
    8704, 204533, 82818, 28714, 130469, 33298, 593, 48345, 175162, 20533, 36550, 70552, 130371,
    8831, 135846, 180596, 231933, 157533, 93308, 59219, 198524, 203229, 35206, 59139, 38774, 9226,
    59626, 52508, 391, 80235, 102907, 1003, 59604, 222185, 150993, 276702, 96180, 213347, 93363,
    203379, 48591, 224175, 253934, 80802, 122341, 27555, 49974, 1545, 50917, 198815, 110307,
    216254, 131010, 32382, 60429, 131058, 110044, 116231, 96207, 1156, 144183, 116362, 138174,
    102680, 229255, 52340, 156826, 82849, 76875, 102384, 228254, 52131, 70804, 203500, 75076,
    180361, 129316, 107527, 92420, 129615, 207130, 70577, 165693, 39527, 168834, 203340, 36593,
    76131, 28613, 145634, 82951, 33259, 100407, 151332, 258750, 1918, 203510, 92518, 92745, 21773,
    53160, 151933, 26472, 71868, 246085, 172280, 263741, 61458, 144503, 129861, 236585, 199193,
    84966, 120630, 110081, 31982, 71733, 108910, 185750, 224512, 246037, 147439, 181939, 131284,
    163800, 136300, 124243, 2053, 79701, 172203, 79877, 3315, 41214, 50067, 21897, 144105, 206739,
    120403, 224299, 175425, 54484, 110534, 246351, 163382, 142237, 240192, 124139, 203411, 91403,
    300546, 22966, 124213, 248343, 199024, 145716, 29472, 218739, 268318, 46016, 75228, 22282,
    75271, 193449, 191322, 72579, 50953, 71849, 47748, 71367, 211240, 40491, 129154, 206079,
    53551, 219439, 129414, 54502, 110825, 110843, 199583, 185195, 158031, 120551, 221744, 158032,
    93668, 179114, 40284, 53990, 214453, 203609, 246118, 109465, 263428, 81053, 199310, 13542,
    33004, 86643, 22836, 246165, 107616, 261137, 135364, 232004, 240423, 165849, 246352, 11325,
    124872, 100802, 138565, 111447, 158541, 54808, 199243, 271282, 206103, 184848, 97141, 239487,
    213004, 199840, 87223, 213369, 41650, 3765, 240160, 37018, 33825, 261549, 240830, 86539,
    208536, 13257, 62260, 230714, 55972, 182183, 80977, 290740, 23536, 152245, 175777, 246268,
    13415, 72865, 206670, 272362, 151634, 204941, 219492, 246298, 158124, 158434, 97547, 310594,
    203652, 193750, 203445, 93258, 246390, 46477, 147327, 169487, 203456, 86111, 263247, 199734,
    93529, 63541, 174003, 239942, 206815, 208631, 285175, 85785, 232370, 131602, 111369, 128428,
    11331, 111387, 78031, 34108, 122578, 94684, 199814, 108921, 35340, 91603, 208466, 213139,
    86429, 124908, 175645, 290734, 109594, 184562, 97131, 271079, 13842, 72759, 104777, 216906,
    158587, 158368, 3921, 40704, 213153, 131689, 107967, 13954, 123470, 12443, 207434, 12470,
    225062, 4377, 224924, 104901, 146557, 277926, 123475, 51067, 41534, 49841, 12866, 239466,
    199420, 112706, 119076, 116760, 41841, 139357, 105773, 245652, 98046, 105831, 103635, 5262,
    205238, 14394, 316532, 132392, 164229, 316780, 159374, 246460, 261876, 204361, 78395, 326680,
    321303, 246489, 200308, 217339, 206842, 276599, 132619, 246496, 305288, 65114, 304358, 280635,
    147916, 232888, 14780, 250124, 220019, 296138, 5617, 181200, 254332, 65341, 225716, 254390,
    300625, 148191, 98624, 305992, 209096, 246521, 159740, 159759, 65566, 27966, 186554, 209114,
    320475, 302327, 98728, 91881, 200601, 225791, 154242, 172806, 273987, 246592, 240297, 246617,
    144242, 233244, 133161, 112729, 319099, 313785, 213178, 250335, 298033, 310723, 84280, 88285,
    282965, 233364, 231763, 66348, 66352, 283703, 133232, 323318, 312248, 119332]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [266308, 250432, 293269, 113030, 263617, 269789, 66520, 176732, 66533, 15700, 297095, 246773,
    43322, 6468, 308786, 207043, 286725, 233526, 15825, 246809, 176996, 140227, 246847, 179710,
    67031, 261023, 153272, 249028, 246895, 16180, 155732, 246918, 160755, 140556, 247077, 38152,
    126539, 315317, 247097, 56966, 247118, 238666, 283850, 182782, 173179, 165992, 134007, 251051,
    89130, 170895, 237437, 76493, 89160, 285602, 276999, 16627, 16654, 238724, 235929, 57233,
    271473, 247200, 292276, 283068, 182900, 57447, 233936, 49194, 317718, 50534, 182973, 314274,
    314111, 44155, 180871, 165619, 190199, 258356, 281136, 149297, 50578, 57766, 287982, 68120,
    149414, 220916, 177647, 223294, 243230, 304075, 187755, 328920, 130745, 267536, 302671,
    256210, 49260, 272061, 247401, 229166, 161831, 212063, 121198]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8082]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8082]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [74523, 8196, 76687, 145126, 47593, 115820, 266582, 154533, 49460, 102549, 35919, 8291, 236039,
    115878, 75035, 8274, 48323, 28469, 197997, 28401, 116018, 138156, 77108, 222365, 217493,
    25397, 85120, 74662, 226, 85259, 74596, 156679, 71075, 47347, 36654, 45756, 70161, 85354,
    32683, 45796, 75070, 26071, 1343, 1474, 228318, 84830, 8424, 26032, 21110, 52418, 52671,
    45985, 217487, 26397, 36680, 1220, 27537, 36450, 155083, 82417, 91346, 163235, 85438, 85897,
    75843, 70093, 50891, 79208, 46198, 85531, 76004, 128311, 28692, 52539, 110111, 248266, 48623,
    95222, 120082, 151498, 21905, 51844, 104602, 198651, 100735, 232065, 25693, 223838, 131105,
    52870, 82989, 38924, 77385, 9630, 296843, 33591, 165477, 150974, 143052, 131368, 46284,
    280415, 207180, 96363, 100511, 221686, 240213, 53358, 286555, 131237, 151472, 237596, 33864,
    72997, 35743, 34374, 112530, 138838, 248764, 206344, 116055, 110398, 52633, 204141, 84908,
    141316, 248771, 229307, 248662, 76165, 206592, 246217, 29462, 74922, 52954, 53306, 110867,
    156900, 172271, 129850, 206084, 77524, 122379, 166664, 72008, 13072, 107769, 306456, 130441,
    185846, 54743, 12032, 237088, 172523, 3665, 204847, 185913, 53901, 124374, 63837, 203585,
    51361, 158620, 77640, 163993, 49053, 199701, 219702, 145882, 77735, 253850, 97658, 169496,
    103547, 1014, 93041, 29113, 123849, 45831, 100740, 102858, 218697, 253938, 124199, 131268,
    199142, 2006, 75201, 203529, 74778, 11349, 211352, 29674, 81974, 138577, 217535, 54764,
    112172, 224591, 118754, 72706, 142272, 117034, 30309, 96435, 93134, 93654, 131641, 144522,
    41305, 105081, 2547, 228426, 158303, 163914, 237817, 96497, 193486, 224736, 55199, 147084,
    241956, 191277, 129793, 248847, 191390, 188355, 62443, 78177, 36001, 4189, 51217, 72862,
    191394, 175355, 242216, 224851, 185965, 40940, 26921, 204959, 124516, 248335, 37668, 72990,
    79712, 199665, 146505, 111920, 81155, 41042, 158729, 253397, 97616, 55456, 64014, 54205,
    146702, 77800, 139081, 37163, 159058, 318795, 64439, 225318, 257795, 30884, 261851, 14458,
    108117, 248921, 191677, 206819, 14673, 176203, 281739, 132709, 327591, 233004, 312413, 291009,
    233070, 132871, 125424, 285411, 143704, 139761, 144258, 66023, 103730, 314587, 225990, 186711,
    119312, 112956, 265681, 186927, 233448, 140175, 207056, 209545, 15851, 321602, 156605, 277777,
    315863, 226365, 34681, 293444, 164774, 161089, 244668, 215415, 241120, 189489, 315508, 7375,
    213220, 16846, 210062, 89597, 262497, 48217, 7541, 259003, 185247, 117801, 260203, 126965,
    251249, 128766, 17477, 171053, 166385, 228726, 212428, 317250, 149829]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [8082]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [8082]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [8082]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 49430, 32289, 8134, 123596, 70132, 289, 20276, 47606, 123723, 135, 28353, 272, 115912,
    45712, 27433, 38856, 31894, 59184, 304241, 32364, 203177, 102382, 50743, 70452, 59170, 49502,
    91321, 26345, 51828, 193427, 679, 230875, 1045, 59718, 21685, 173681, 137790, 110271, 2411,
    76720, 25452, 49484, 145550, 70932, 145399, 192715, 35941, 151327, 38876, 100617, 52782, 1493,
    287522, 9342, 93423, 116107, 189048, 147472, 208503, 199270, 166589, 33875, 47519, 152435,
    248389, 29971, 48724, 80260, 49558, 92492, 151208, 118175, 95276, 76954, 102737, 70840, 9562,
    9248, 198767, 36139, 224192, 32501, 72465, 151848, 4819, 272346, 80870, 2255, 218553, 157928,
    61989, 62011, 80317, 168467, 34167, 40612, 163934, 224658, 40646, 239427, 46155, 23515, 37575,
    261649, 194417, 62449, 63468, 175711, 102156, 81132, 193700, 154150, 223438, 32570, 272286,
    208894, 64580, 87820, 225389, 181118, 258916, 106253, 249459, 87852, 249642, 76377, 125972,
    88593, 203839, 220516, 279364, 201586, 289546, 320210, 149239, 259371, 119481, 89695, 89726,
    89738, 264737]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [69881, 26, 49430, 74523, 8134, 115851, 76687, 32289, 45712, 47593, 47606, 266582, 102549,
    35919, 8291, 25515, 94354, 116018, 691, 223820, 272, 203177, 145242, 59306, 109900, 39323,
    123723, 74660, 154550, 25397, 304241, 95823, 50743, 679, 230875, 38856, 407, 59170, 118533,
    102382, 28924, 49484, 70161, 52671, 70720, 207818, 75843, 70932, 35941, 47347, 52418, 28692,
    9777, 241848, 198767, 9603, 153979, 32683, 104596, 39864, 59718, 21685, 52782, 9562, 70737,
    110271, 77385, 229223, 50145, 51844, 48724, 95256, 145679, 198651, 1037, 198703, 91321, 85531,
    145399, 26345, 21158, 1493, 204121, 165816, 124160, 131372, 61874, 218701, 189048, 245113,
    173844, 146139, 80317, 166664, 40612, 41337, 97246, 62537, 72862, 96579, 191394, 102156,
    218714, 105303, 26921, 132104, 62716, 199401, 103547, 232065, 25693, 52912, 116079, 116141,
    52633, 1636, 95276, 100617, 29113, 25862, 77842, 1931, 229307, 60745, 102858, 32501, 60543,
    263713, 151848, 145975, 4819, 48623, 272346, 248277, 208046, 29204, 2255, 46042, 129850,
    217508, 131641, 41305, 34167, 32953, 112280, 204847, 102420, 4880, 29800, 199645, 158347,
    4984, 175711, 39035, 224851, 199342, 151667, 81132, 12502, 111813, 124516, 163993, 199673,
    248389, 193700, 146505, 112530, 158729, 248764, 253850, 207731, 169496, 232317, 63625, 64014,
    84046, 257795, 248886, 208894, 169796, 125255, 64580, 87820, 14458, 14738, 14787, 258916,
    132709, 268839, 81362, 106253, 87852, 249642, 233004, 132787, 233070, 291956, 321560, 132871,
    108340, 272228, 144262, 220516, 321602, 93221, 67178, 279364, 279249, 293444, 283213, 201594,
    136905, 134192, 7375, 284943, 44044, 326372, 260203, 290593, 126965, 315598, 295860, 7862,
    264737]
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [25438, 189179, 145167, 25488, 115820, 27433, 28511, 8495, 39827, 8260, 198484, 50805, 266596,
    79830, 20436, 26032, 110376, 116055, 223838, 1185, 21380, 1652, 287522, 82281, 108597, 173681,
    203244, 213086, 46057, 22739, 59244, 27374, 102336, 52368, 100727, 50907, 21110, 49553, 48458,
    52870, 76854, 60130, 77164, 93332, 296843, 198873, 206614, 96363, 80870, 3443, 206761, 75371,
    131325, 206084, 131830, 97258, 61671, 37651, 259671, 72997, 146580, 73062, 250088, 139761,
    268685, 126193, 188718, 195713, 130233]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8082]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27433, 222365, 70132, 135, 226, 8495, 193427, 45796, 236039, 45756, 36450, 49502, 754, 197997,
    173681, 25419, 1343, 102737, 287522, 108597, 38924, 296843, 46284, 46057, 2411, 152435, 1045,
    80262, 100735, 9526, 155083, 21110, 22157, 9063, 26071, 223838, 45959, 82431, 131105, 244416,
    165477, 110111, 141316, 10816, 46271, 71761, 248662, 96363, 53306, 146095, 80870, 172271,
    218553, 259143, 3571, 172523, 2547, 63468, 242216, 72997, 97616, 87132, 32570, 224683, 250088,
    104316, 216575, 34567, 190100, 139761, 213220, 290049]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [28282, 27333, 189179, 115820, 70132, 135, 27433, 145167, 115838, 154533, 25362, 8495, 59244,
    49502, 754, 197997, 8539, 211195, 20436, 45796, 110376, 26071, 33973, 76854, 102737, 287522,
    266596, 46057, 2411, 71914, 22739, 1045, 80262, 49553, 9063, 123882, 145690, 108597, 102586,
    203244, 10816, 46271, 60763, 80870, 3571, 97258, 152435, 37661, 259671, 96686, 224683, 250088,
    216575, 196550, 34567, 268685, 38061, 188718, 213220, 289546, 50619]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [8082]
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [20095, 207106, 25282, 58977, 25322, 33415, 39196, 82191, 74610, 25382, 69980, 165417, 224035,
    115878, 51747, 49948, 28351, 253, 118948, 75033, 79313, 20541, 20868, 8424, 237443, 20418,
    75843, 102336, 85120, 207697, 82778, 156679, 50769, 93009, 142164, 9050, 39426, 20827, 39421,
    150816, 173463, 150835, 93290, 8823, 85312, 59516, 104453, 76954, 109981, 21340, 1388, 70889,
    166500, 21548, 116107, 85496, 120346, 52884, 26071, 82951, 52637, 91346, 82849, 77146, 224175,
    197456, 60267, 21199, 52246, 33240, 71666, 123882, 96068, 92722, 253930, 85607, 197202,
    244416, 241849, 27409, 83021, 28641, 116164, 9910, 48106, 1045, 249180, 142674, 25998, 203383,
    80541, 9248, 163292, 221531, 39827, 32456, 288957, 52287, 9306, 218202, 131105, 59626, 110271,
    168389, 151046, 1600, 110065, 52675, 70817, 1568, 128311, 80260, 76004, 100407, 224146, 85531,
    82417, 1889, 39527, 118237, 120076, 235718, 61258, 79877, 286539, 2138, 116841, 26528, 154675,
    63052, 129955, 190587, 184502, 116425, 74778, 131564, 271720, 151514, 129355, 37248, 155263,
    116264, 30191, 252505, 204188, 11239, 71458, 75398, 188432, 271201, 1918, 229311, 39967,
    224496, 100456, 151819, 1959, 199024, 104624, 269358, 10937, 154087, 151913, 156726, 253957,
    213481, 254042, 191322, 198983, 3315, 197005, 236572, 61402, 231327, 116459, 175619, 173852,
    207401, 151542, 34036, 301005, 3540, 30167, 253978, 146194, 169001, 246241, 29054, 10178,
    146933, 231331, 254000, 86295, 230465, 94574, 86336, 107769, 214429, 185151, 163362, 91611,
    111427, 112178, 29760, 11428, 63813, 78091, 167245, 224773, 26842, 62412, 96548, 204885,
    83221, 136843, 193504, 282770, 117384, 130809, 144577, 239942, 13644, 152701, 41147, 83902,
    122670, 240192, 219325, 61189, 198064, 214266, 253948, 284619, 206592, 1735, 218739, 3273,
    224538, 204659, 224299, 203555, 48123, 71868, 34029, 241002, 29602, 224254, 146234, 154064,
    163347, 146250, 116932, 214290, 219602, 85973, 216431, 248800, 71534, 29714, 218126, 53728,
    112202, 240928, 122467, 53921, 3889, 217179, 63293, 97300, 242167, 29879, 55240, 103370,
    22611, 179289, 87291, 152247, 188355, 254076, 80760, 87332, 229432, 103439, 107916, 62449,
    302871, 165549, 236970, 197118, 97380, 165886, 63468, 186097, 34345, 232525, 111141, 224882,
    236984, 225077, 111751, 310594, 97557, 168867, 232295, 91706, 143511, 292562, 203654, 23649,
    83312, 169500, 121834, 4535, 63625, 51081, 32570, 118647, 55628, 3012, 272286, 4674, 13713,
    37163, 80574, 143052, 216298, 92555, 146009, 85657, 53409, 110797, 184337, 152193, 224409,
    265566, 96928, 84984, 11349, 71489, 62094, 204769, 163615, 86013, 237088, 40255, 21965, 96497,
    224736, 2734, 224668, 55151, 40646, 208199, 248847, 4083, 121534, 54082, 112345, 224830,
    224841, 72862, 97441, 229460, 175379, 72238, 62730, 82328, 12667, 166126, 224947, 41783,
    29918, 151750, 103491, 112493, 131994, 249893, 146505, 48313, 193750, 145886, 111958, 83862,
    208601, 96783, 232178, 4516, 51067, 63979, 130895, 231354, 107758, 172654, 76198, 185860,
    303752, 23485, 193486, 55974, 21969, 158100, 169636, 311606, 146532, 253397, 249600, 271540,
    143192, 296913, 237830, 306760, 236804, 64156, 97809, 87423, 237841, 237300, 64233, 158915,
    125043, 14145, 87543, 225413, 293098, 254233, 102218, 235143, 166267, 254269, 155421, 254281,
    241049, 176279, 316545, 254313, 225565, 145102, 5554, 147949, 65148, 104316, 239584, 108688,
    42280, 200411, 164318, 194636, 292920, 65171, 106158]
private theorem eq15c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [325995, 191734, 254332, 98531, 14846, 98556, 240653, 98576, 273991, 301981, 254556, 159955,
    159983, 87971, 182623, 132972, 31000, 308665, 240297, 190100, 88045, 91945, 294366, 160046,
    250271, 5921, 216586, 176620, 125504, 207251, 284741, 276029, 5999, 112777, 300689, 306852,
    170265, 268884, 254617, 229699, 279604, 282657, 200874, 225942, 233313, 139808, 254634,
    139829, 254649, 254668, 139861, 218522, 81512, 6558, 66649, 176837, 217613, 56688, 136398,
    238364, 328935, 282714, 186984, 241075, 130710, 66826, 280957, 295713, 148550, 254773, 275816,
    120928, 180821, 254803, 43553, 277716, 254863, 37996, 302429, 252288, 254912, 148817, 16071,
    317441, 324513, 43672, 276935, 254953, 254960, 148992, 140508, 133766, 254986, 260836, 254998,
    295117, 261121, 16346, 304000, 140556, 226502, 241210, 213202, 252950, 117685, 275163, 228602,
    239689, 201535, 56922, 278549, 271108, 161050, 113767, 255045, 241116, 310076, 283867, 255071,
    215415, 134020, 134046, 244686, 161271, 297224, 195579, 300923, 89532, 49194, 255155, 258339,
    262497, 182978, 324845, 165627, 190199, 142781, 114404, 114418, 89712, 89730, 134348, 49867,
    245062, 73972, 234046, 121914, 313739, 239756, 130862, 220932, 260241, 74050, 247292, 285084,
    255398, 303664, 44492, 187804, 173242, 253687, 44505, 256210, 46694, 255487, 256413, 234172,
    255542, 74073, 17606, 255587, 255615, 255663, 44702, 304112, 177813, 31345, 255664, 177884,
    278791, 210305, 255686, 255706, 121201, 255727, 127237, 24801, 44834, 50670, 321090, 141124,
    134793, 240009, 8057, 90314, 298789, 17958, 58099, 296375, 318658, 80164, 118857, 238972,
    249099, 255804, 304418, 68721, 106714, 18212, 108392, 298254, 171396, 245766, 207274, 44897,
    45052, 24878, 149983, 255839, 38561, 239117, 99493, 255846, 255868, 50704, 227548, 150095,
    69195, 99597, 288590, 107006, 78994, 290283, 115391, 210752, 118015, 19104, 107044, 101483,
    45318, 99754, 180125, 127819, 273760, 205871, 284235, 192515, 303449, 323922, 213908, 251670,
    180146, 255939, 297954, 25056, 309048, 150368, 162826, 258699, 173571, 288195, 227955, 188906,
    180199, 31631, 19765, 292542, 19788, 248080, 268488, 118504, 19848, 204094, 255993, 231404,
    271005, 100119, 190543, 217440, 184840]
private theorem eq15c450 : m15c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [26, 47941, 74523, 28288, 28282, 35173, 35166, 25433, 49460, 51704, 35545, 20304, 32668, 173479,
    76640, 168020, 76687, 145126, 102549, 226, 154533, 28469, 8196, 228188, 197997, 49927, 188994,
    48323, 8274, 50748, 49488, 399, 236039, 25452, 70093, 45756, 593, 620, 8718, 85112, 93276,
    51840, 82753, 8785, 74637, 48044, 185040, 50917, 154545, 151182, 198815, 110398, 39628,
    131058, 59946, 76030, 52418, 8953, 154815, 80812, 33591, 1037, 93041, 223838, 45959, 59604,
    218183, 85576, 253533, 145473, 110081, 165477, 9485, 217032, 192735, 21223, 1001, 21360,
    49558, 46198, 144183, 85354, 36183, 118680, 39728, 102702, 39760, 80964, 33864, 51361, 26823,
    79456, 180983, 93380, 9526, 59694, 151208, 9151, 21564, 29113, 110601, 151962, 83503, 199465,
    151440, 110867, 196403, 2169, 2306, 29014, 146925, 104654, 191277, 62443, 55392, 168519,
    175581, 102455, 29981, 54147, 1014, 39591, 70879, 100735, 93353, 93363, 145550, 75076, 206361,
    71718, 246197, 71776, 131386, 154865, 246217, 1758, 96363, 216306, 75271, 154907, 286555,
    206720, 206739, 137085, 216883, 1867, 122379, 224337, 224389, 248165, 241956, 87022, 129793,
    175777, 129384, 143584, 81058, 175355, 185965, 188504, 75567, 223459, 232273, 62836, 172121,
    151303, 103028, 97616, 103511, 184636, 224986, 14049, 50891, 203340, 213355, 222683, 75183,
    199142, 29462, 194154, 193684, 203531, 95222, 155169, 193458, 230986, 224447, 110418, 246048,
    246064, 175425, 47649, 151472, 237596, 1842, 151498, 219356, 229274, 182085, 154713, 1880,
    306269, 21939, 10222, 96150, 181921, 11287, 86954, 123214, 213153, 191390, 263428, 4141,
    151626, 158649, 152323, 22716, 23571, 39035, 253747, 37668, 246298, 72990, 86658, 311403,
    131765, 219702, 104901, 152581, 249866, 77735, 185529, 169487, 152635, 22085, 257702, 103547,
    146702, 152723, 83957, 194548, 285359, 311644, 132493, 298525, 293141, 248921, 206819, 301879,
    286615, 42317, 327591, 316107, 281766, 5791, 159990, 233210, 251967, 144258, 204243, 6496,
    215129, 308786, 207056, 51306, 192125, 298180, 292067, 326245, 256176, 73658, 201439, 93237,
    38081, 238583, 295435, 286894, 149318, 233996, 123535, 284015, 177597, 7771, 251249, 256858,
    195846, 234153, 171053, 44594, 164956, 149762, 275485, 228916, 31312, 257276, 327611, 239807,
    259055, 45150, 241300, 213320, 196174, 273689, 234601, 227754, 256250, 189138, 174692, 156223,
    81853, 256272, 180251]
private theorem eq16 : m15 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 25273, 58935, 32303, 115820, 166046, 277982, 198486, 36450, 273877, 304241, 93308, 74799,
    204293, 1545, 77108, 82737, 20714, 1156, 26017, 21693, 92310, 203229, 25419, 151327, 228318,
    36654, 21058, 110175, 40704, 152435, 70452, 104596, 36593, 47347, 38876, 52508, 269130,
    248341, 29472, 27765, 156889, 240213, 85738, 129850, 229544, 203609, 78177, 64014, 8493, 9063,
    25693, 70804, 1220, 145946, 266625, 190615, 248266, 232004, 156900, 53358, 144503, 236585,
    163382, 206084, 144682, 37540, 136808, 239427, 214469, 55307, 46155, 131903, 219107, 246268,
    147589, 240276, 40850, 33919, 225058, 49053, 72997, 172594, 81155, 246165, 256300, 5070,
    63646, 77800, 112706, 217339, 193866, 246617, 140175, 6802, 50495, 326713, 260564, 260203,
    240785, 223280, 17477, 256319, 228726, 228750]
private theorem eq17 : m16 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [81873, 58935, 51602, 166046, 80366, 115793, 51784, 8252, 70214, 198486, 8447, 204293, 108561,
    47120, 519, 52521, 144396, 77108, 203229, 94158, 145210, 9803, 59457, 47249, 92310, 36450,
    8493, 3108, 76702, 123106, 36654, 143031, 80837, 153968, 48498, 25693, 163264, 75041, 60059,
    26403, 21481, 145946, 50939, 144308, 248341, 189883, 92518, 21862, 240213, 147524, 152435,
    72997, 5070, 77800, 20714, 60031, 1419, 145613, 52705, 1156, 36593, 59725, 27581, 28873,
    116363, 213097, 60360, 185705, 141308, 167289, 248266, 61935, 85738, 118322, 108836, 144682,
    93722, 111043, 236784, 212178, 63326, 55342, 54079, 246268, 111666, 199673, 172594, 76340,
    188522, 55456, 94728, 49841, 4566, 5105, 185207, 249304, 314716, 193866, 106466, 256381,
    50495, 326713, 227520, 99544, 162656, 216095, 309812, 272177, 47062]
private theorem eq18 : m16 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [217015, 47606, 166046, 80366, 91128, 74695, 204293, 8252, 207915, 219211, 59059, 51839, 93308,
    9087, 20550, 20714, 358, 39487, 94144, 59457, 76702, 244573, 52521, 144396, 471, 108563,
    32747, 151327, 3108, 240179, 141172, 59725, 21381, 151185, 123106, 91483, 95473, 74827, 36593,
    1584, 9803, 80459, 110044, 47985, 111644, 5049, 51728, 153968, 21693, 168771, 49825, 85738,
    232109, 199158, 157646, 219438, 102785, 93722, 232423, 63326, 191283, 191365, 46364, 263684,
    175710, 240586, 107993, 172594, 242239, 4566, 62969, 8447, 95254, 1419, 35627, 244792, 9063,
    52705, 70685, 52855, 116055, 85389, 131120, 237037, 28885, 26403, 21056, 10816, 167289,
    143108, 189883, 29472, 21862, 54361, 171981, 123893, 219163, 29271, 231486, 108836, 180936,
    172317, 45886, 116485, 184064, 197088, 239435, 2749, 236784, 62321, 280480, 203609, 111623,
    147114, 232571, 56000, 54079, 152273, 111666, 105293, 191402, 33919, 96659, 301844, 152472,
    237763, 62696, 199673, 80028, 62752, 49083, 155346, 112567, 49101, 287547, 314716, 125302,
    256887, 200434, 166279, 50495, 193412, 265774, 88838, 113587, 282159, 7541, 161609, 212404,
    317437, 188755, 161790, 256419, 309212, 231662, 279896, 288760, 227520, 196811, 230636,
    162656, 216095, 328807]
private theorem eq19 : m16 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [7, 25246, 58935, 74695, 32303, 135, 204293, 277982, 45712, 77108, 47606, 358, 207915, 93308,
    130371, 192707, 45777, 9803, 141172, 51728, 8447, 203229, 25419, 8539, 163264, 1158, 151327,
    122343, 70452, 70685, 74827, 36654, 21056, 110175, 26017, 110294, 104596, 59725, 21693, 52508,
    257648, 110044, 204600, 120322, 248341, 29472, 141270, 116381, 85738, 40506, 157646, 29271,
    104799, 212178, 203609, 78177, 242239, 256300, 95254, 145613, 9063, 21128, 27692, 131120,
    38876, 1077, 26403, 1220, 102858, 4824, 180630, 156900, 171981, 51349, 141569, 285323, 136808,
    239435, 41746, 236784, 62321, 55307, 46155, 131903, 111623, 232571, 129399, 105293, 191402,
    40915, 154112, 62696, 49053, 155346, 49101, 182253, 77800, 323976, 314716, 317099, 235224,
    246617, 143313, 142490, 6802, 256579, 88642, 256489, 113587, 119459, 183043, 212404, 260203,
    285108, 114878]
private theorem eq20 : m16 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21c0 : List Nat :=
  [35173, 25433, 48297, 234893, 76640, 173479, 49460, 51704, 35545, 80366, 184417, 123595, 109792,
    192668, 51784, 8252, 91128, 95178, 51839, 47120, 228188, 153968, 8447, 95473, 59059, 144396,
    8274, 184392, 348, 49927, 28454, 226, 217032, 36450, 141172, 236039, 8472, 25917, 25452,
    20714, 188994, 399, 76781, 8704, 76702, 620, 150862, 59533, 593, 1584, 108561, 217077, 150873,
    211162, 1419, 82753, 100253, 245796, 122011, 154791, 50748, 720, 49558, 239915, 9269, 52111,
    60379, 92456, 145398, 96033, 85576, 240179, 313922, 198793, 1037, 9526, 21564, 100379, 29444,
    52268, 59457, 185040, 93041, 76099, 52521, 118206, 28815, 311442, 137055, 79208, 75041, 36593,
    39692, 76030, 59604, 3108, 168771, 229214, 165792, 120363, 145613, 92815, 151182, 59694,
    234905, 151185, 39628, 9803, 48725, 95254, 1014, 93353, 9692, 74827, 59725, 110398, 218179,
    253529, 49825, 145473, 80812, 26403, 26142, 36183, 59946, 93380, 213347, 47218, 35627, 244792,
    222683, 52705, 70685, 85358, 123106, 116363, 60394, 60059, 80459, 165477, 92758, 122421,
    29014, 10609, 86428, 145381, 52855, 131120, 116134, 85445, 28873, 28885, 143031, 279281,
    46284, 96363, 141270, 10917, 95306, 21862, 154907, 199158, 144989, 61947, 239414, 26604,
    219438, 206084, 122379, 86254, 198845, 121486, 41234, 108836, 100321, 196360, 217295, 111350,
    172439, 206130, 183738, 232423, 111644, 72909, 236162, 4566, 158488, 14049, 56109, 188424,
    4708, 192721, 96186, 21360, 116055, 1185, 52870, 185705, 137163, 71718, 246197, 141333,
    141308, 151350, 4780, 168456, 93553, 167289, 93028, 2006, 189883, 74910, 3217, 85634, 193684,
    85738, 194402, 118322, 279502, 213110, 11067, 232109, 196403, 137085, 246048, 246064, 152051,
    2306, 151472, 237588, 54490, 243938, 110776, 1867, 45850, 96120, 71453, 119804, 21939, 116509,
    147524, 23277, 112132, 306456, 240573, 163409, 138421, 138022, 217535, 36970, 193828, 128437,
    54010, 93722, 248165, 54061, 26823, 107892, 246268, 158649, 252771, 50097, 111666, 105293,
    279298, 236614, 107993, 111162, 62659, 199673, 172594, 172629, 55456, 94728, 3040, 72381,
    1343, 27581, 36484, 172134, 266625, 75183, 249273, 155113, 131268, 190615, 22233, 83452,
    91226, 207180, 154865, 131398, 136300, 158180, 163328, 1814, 193458, 86196, 206720, 197056,
    122496, 83061, 47649, 144503, 110899, 219163, 94550, 182270, 231006, 172317, 241430, 184064,
    141516, 95343, 104975, 122578, 100776, 100657, 234945, 163842, 138606, 213139, 111447, 158540,
    111471, 22576, 276748, 144529, 119917, 204309, 138955, 241956, 205092, 105212, 236784, 62321,
    12304, 191365, 111623, 4141, 54079, 152273, 129384, 237754, 117310, 77659, 72865, 112384,
    107979, 129399, 22716, 63425, 278104, 111134, 2892, 301844, 152472, 112405, 248335, 72990,
    169117, 128466, 12624, 203646, 62752, 271911, 49087, 62836, 152581, 112567, 71588, 76340,
    185529, 103511, 96819, 95406, 29981, 12866, 199394, 120834, 185207, 73074, 103547, 249304,
    102193, 291411, 304320, 83989, 218297, 84007, 181042, 319357, 64252, 164133, 225193, 219787,
    144727, 291535, 299823, 14483, 179388, 285359, 245696, 98180, 108111, 241696, 311644, 281718,
    132493, 298525, 314716, 214880, 194617, 152902, 293190, 293201, 236303, 91966, 106466, 144258,
    287752, 122683, 222616, 317930, 139784, 73540, 223758, 73575, 133410, 113124, 318740, 50445,
    43415, 323961, 197982, 272742, 238434, 215301, 50470, 193785, 50495, 192336, 239654, 238456,
    250608, 187196, 88709, 265774, 170572, 326245]
private theorem eq21c0 : m15 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1)
  c21c0 = m21c0 := by decide +kernel
private noncomputable def c21c450 : List Nat :=
  [73658, 133709, 88838, 88865, 16236, 126396, 252924, 238583, 113587, 113608, 182673, 238666,
    81585, 283012, 226691, 161215, 164861, 251145, 135828, 144017, 144293, 114310, 189082, 114451,
    149318, 257164, 233996, 273040, 284015, 317437, 273115, 188755, 260907, 256389, 256419,
    303270, 275485, 312036, 134675, 251321, 273186, 134733, 17732, 44823, 136723, 106663, 300115,
    307356, 103869, 247610, 193167, 285062, 156120, 257276, 121307, 106944, 272158, 34931, 34947,
    308098, 18997, 162656, 253440, 216095, 328952, 213324, 207786, 322328, 183332, 234601, 99770,
    244354, 319037, 115550, 216184, 322007, 156158, 19403, 253154, 45415, 150396, 46969, 188243,
    251804, 128074, 211080, 45620, 234867]
private theorem eq21c450 : m21c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0,
  1) c21c450 = m21 := by decide +kernel
private theorem eq21 : m15 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1)
  (c21c0 ++ c21c450) = m21 := (fastChain eq21c0 eq21c450)
private noncomputable def c22 : List Nat :=
  [81873, 26, 217017, 32668, 166046, 74523, 20304, 115793, 35166, 76687, 154533, 20293, 51840,
    198486, 70214, 28469, 51557, 20328, 49488, 197997, 48323, 25832, 21481, 35912, 20636, 45756,
    8493, 28759, 110081, 192631, 93276, 71064, 48563, 110867, 471, 294978, 1001, 60031, 39591,
    70879, 21234, 22157, 70804, 75076, 206739, 146925, 163514, 217693, 82737, 27402, 48498,
    151136, 198801, 8953, 154815, 31830, 110021, 206361, 41631, 83150, 248266, 120082, 123629,
    10222, 144682, 123214, 191277, 62382, 129793, 55342, 62443, 13415, 175805, 72997, 145892,
    5070, 111992, 86784, 3033, 155382, 284830, 206819, 256889, 311258, 259055, 99544, 252418,
    273340, 309812, 128124, 272177, 47062]
private theorem eq22 : m21 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [81873, 20, 69880, 217017, 69893, 32669, 74517, 25461, 115907, 48, 115793, 198486, 45723, 47606,
    58975, 25420, 33551, 25832, 51557, 45756, 32760, 241235, 157571, 154533, 192631, 93276,
    110867, 35206, 471, 151136, 75071, 70804, 145460, 163514, 318440, 62922, 217693, 4695, 294978,
    60031, 52376, 27402, 21234, 48498, 27597, 116078, 82243, 48563, 50140, 141386, 232015, 123629,
    167195, 181706, 72186, 12470, 91693, 175805, 213607, 72997, 156521, 169468, 5070, 111992,
    147405, 86784, 3033, 62969, 155382, 66998, 279750, 273340, 309812, 74472, 128124, 256520]
private theorem eq23 : m21 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 217015, 32219, 203133, 74517, 48, 32668, 45723, 51557, 58975, 115793, 49488, 20187, 115907,
    168020, 184928, 76687, 35166, 32760, 47606, 79198, 129784, 48044, 150976, 20636, 20326, 69994,
    48323, 269031, 358, 471, 145227, 39442, 241235, 120322, 157571, 168010, 35912, 93276, 70089,
    244573, 165495, 229260, 39760, 219211, 59673, 9087, 21234, 151136, 230682, 116338, 75071,
    45777, 31830, 213097, 236099, 180430, 132066, 62922, 3035, 217683, 51728, 143023, 185648,
    74810, 60031, 39591, 47323, 9514, 205883, 52601, 50917, 59587, 91341, 145454, 116078, 8953,
    237037, 91483, 82280, 130385, 79347, 83150, 141386, 232015, 206739, 36861, 46068, 123629,
    95313, 263765, 318440, 147108, 77304, 47795, 4270, 91693, 154112, 143100, 62696, 260785,
    72997, 223459, 156521, 27935, 11550, 104901, 169468, 5070, 147405, 2972, 321545, 305239,
    257097, 130094, 238390, 294631, 280026, 117626, 204013, 149509, 264778, 276581, 161790,
    280201, 171129, 307528, 273340, 128124]
private theorem eq24 : m21 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26, 217015, 74523, 28282, 32668, 48, 58975, 20304, 35166, 49488, 51840, 115907, 76687, 168020,
    74695, 47606, 358, 154533, 36327, 150911, 20326, 48044, 244573, 39442, 138182, 70093, 197997,
    9087, 1001, 39591, 33591, 39760, 219211, 45756, 471, 47323, 9514, 70879, 52376, 137068,
    131058, 120322, 110867, 3509, 191277, 116231, 151136, 59587, 116078, 8953, 9151, 91483,
    118680, 2169, 123893, 86837, 46068, 104654, 62443, 132066, 185965, 62696, 61813, 217683,
    48323, 51728, 74810, 50917, 237037, 154815, 77131, 45777, 110081, 249780, 83150, 29462, 80837,
    203531, 206739, 219356, 120483, 79377, 10222, 169050, 10705, 229558, 104799, 239435, 120742,
    62382, 129793, 147114, 55392, 56000, 151626, 154112, 223459, 156521, 11550, 102165, 104901,
    169458, 155346, 49101, 257702, 147405, 3035, 62969, 206819, 256887, 222523, 294631, 118433,
    264778, 302671, 276581, 256858, 161790, 228916, 243450, 280049, 202219, 259055, 189138,
    328807]
private theorem eq25 : m21 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [204276, 81891, 58975, 35166, 48, 35173, 25433, 69956, 234883, 49460, 20304, 51704, 184417,
    35545, 51784, 76738, 76640, 74695, 348, 20326, 47606, 8252, 230851, 32668, 91128, 123595,
    59032, 27341, 129784, 184051, 136958, 173479, 95473, 59059, 192668, 36450, 184392, 49488,
    20714, 48323, 144396, 115907, 49927, 593, 39442, 240053, 150862, 36522, 245796, 163166, 76702,
    50748, 713, 118943, 141172, 236039, 9087, 75818, 219211, 51728, 471, 52111, 145398, 47323,
    35958, 241864, 9526, 50917, 192715, 52521, 85576, 45777, 9803, 39591, 59725, 59587, 39692,
    236052, 85438, 110044, 256874, 28815, 157571, 79208, 1419, 145460, 76030, 151185, 91483,
    240179, 217120, 145473, 39628, 80459, 110111, 59673, 9514, 74827, 52855, 77131, 144993, 49825,
    80802, 26379, 26403, 229260, 120322, 33617, 180430, 103382, 191394, 152472, 52795, 48725,
    154791, 145613, 70957, 39605, 8953, 237037, 21564, 253533, 131058, 230364, 83503, 61947, 3509,
    278000, 23399, 120742, 2811, 111636, 62443, 132066, 240586, 74810, 93380, 100735, 60379,
    93353, 21360, 35627, 49558, 52705, 70685, 230682, 52601, 93363, 59694, 1462, 21381, 131120,
    52418, 85358, 85445, 123106, 168350, 94467, 28873, 116363, 124160, 75183, 236099, 83150,
    167289, 151400, 77863, 4824, 151962, 199465, 154907, 53001, 86837, 29014, 232035, 101770,
    26632, 120483, 198845, 121486, 10609, 100321, 229558, 184064, 116278, 217293, 141516, 112132,
    138574, 182279, 62114, 192895, 54010, 93722, 232423, 30475, 239435, 63866, 147114, 107892,
    152273, 204333, 72865, 22716, 63425, 301844, 188504, 147185, 83840, 62836, 11550, 152581,
    169458, 109960, 145381, 205883, 198771, 76099, 92456, 222683, 145550, 91341, 85389, 59604,
    9151, 141308, 249780, 279281, 151350, 173794, 46284, 249273, 168456, 93028, 190615, 189883,
    74910, 230422, 216306, 92841, 11067, 137085, 144989, 122496, 239414, 146101, 237588, 77234,
    243938, 219163, 219356, 219438, 122379, 184557, 231006, 30196, 172317, 241430, 34070, 10705,
    10268, 82011, 86315, 100657, 199806, 163842, 111471, 118755, 71542, 86894, 36970, 83610,
    179098, 22576, 22596, 276748, 167343, 206531, 53954, 141593, 111564, 105194, 205092, 105212,
    80948, 236784, 62382, 191365, 56000, 54079, 129384, 13452, 108866, 117310, 112384, 23571,
    105293, 4270, 175710, 111134, 253385, 105313, 237558, 154112, 75567, 62696, 248335, 72990,
    211939, 12624, 263812, 105358, 298639, 80028, 62752, 86658, 41497, 271911, 223459, 49087,
    22046, 104901, 155346, 112567, 84007, 242267, 181042, 216448, 307848, 214629, 257061, 225193,
    306789, 241696, 236662, 238094, 14738, 198124, 328243, 197717, 141971, 319885, 142490, 238390,
    50470, 167592, 140333, 239654, 238456, 250608, 193412, 16024, 187196, 265774, 326245, 73658,
    280026, 73743, 269981, 238666, 174449, 161197, 226691, 300347, 144017, 218900, 114451, 257164,
    233996, 123535, 317437, 31288, 7771, 273115, 264778, 302671, 222092, 276581, 161790, 309212,
    231662, 164956, 279896, 305165, 243450, 230079, 115216, 162517, 292822, 106944, 272158,
    197195, 202737, 24947, 234581, 302931, 256250, 107109, 128903, 189138, 317317, 45423, 210882,
    46969]
private theorem eq26 : m15 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26, 74529, 28282, 25839, 228188, 211162, 240080, 25452, 151182, 1584, 226, 70879, 110398, 3108,
    50140, 185965, 20187, 36327, 223955, 36593, 52653, 218183, 154815, 29113, 118680, 110867,
    183738, 1014, 1037, 244792, 217213, 151327, 123798, 82280, 137068, 59946, 131268, 22233,
    29462, 272346, 203531, 151472, 151498, 182270, 46068, 224389, 196360, 155029, 248165, 241956,
    232571, 4141, 151626, 107993, 169409, 155313, 172629, 321545, 125302, 256887, 50445, 222523,
    256752, 292067, 256489, 149318, 34931, 196174, 135066, 35468, 234601]
private theorem eq27 : m26 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [26, 203133, 185609, 48297, 115930, 217560, 59533, 244414, 74517, 80366, 8472, 76687, 184445,
    20636, 150911, 25452, 79198, 52376, 1584, 35912, 184928, 185040, 165495, 311442, 226, 21111,
    110398, 241235, 130385, 123629, 96579, 172594, 20187, 1037, 3108, 27732, 50140, 76760, 82280,
    4780, 131268, 22233, 197056, 2306, 182270, 95313, 241412, 289020, 146992, 196360, 4141, 77659,
    252771, 107993, 91693, 112405, 260785, 172629, 108111, 293201, 50445, 130094, 50495, 292067,
    88838, 149318, 149509, 256419, 207786, 234601]
private theorem eq28 : m26 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [28282, 203133, 8147, 25839, 185609, 35137, 109778, 59073, 36631, 45756, 74517, 79198, 217560,
    115930, 244414, 279475, 20187, 223955, 184445, 253505, 28821, 125, 226, 71100, 36593, 136591,
    185965, 93041, 217213, 27732, 50140, 76760, 241235, 235544, 123629, 241412, 13358, 1015,
    21652, 9241, 244792, 102662, 3108, 52870, 123798, 82280, 137068, 108902, 46241, 131801,
    156851, 141502, 10901, 263765, 224389, 100393, 146992, 196360, 230933, 232571, 246268, 208214,
    91693, 169409, 246289, 155313, 260785, 237877, 223534, 125302, 293201, 50445, 313297, 182673,
    167620, 234297, 278858, 307356, 106756, 180134]
private theorem eq29 : m26 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26, 74529, 28282, 28288, 45712, 8147, 25839, 217560, 115930, 45756, 185609, 82221, 184445,
    244414, 8196, 20488, 240080, 125, 25419, 25452, 32266, 48450, 110398, 185965, 59073, 223955,
    151327, 154815, 29113, 146992, 183738, 263684, 13358, 208214, 180983, 1015, 217213, 71100,
    76760, 123798, 137068, 156851, 10901, 137311, 131334, 151498, 241412, 206134, 155029, 4141,
    151626, 169409, 246289, 167524, 50445, 292067, 149318, 130216, 180134, 104035]
private theorem eq30 : m26 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26, 204276, 74529, 28296, 49466, 51704, 28282, 35545, 20304, 184417, 35166, 25433, 45712,
    74695, 47606, 136958, 32668, 20550, 154017, 91128, 219211, 20488, 8196, 25419, 25452, 207915,
    59059, 45756, 25839, 82221, 154533, 95473, 620, 150862, 52007, 27341, 471, 223955, 49488,
    8785, 48323, 39442, 32879, 9087, 141172, 51728, 50917, 59051, 45777, 203278, 110044, 36705,
    228188, 217213, 192707, 110398, 253533, 137068, 80812, 60088, 21310, 9803, 85112, 1014, 85354,
    154815, 39618, 27433, 59694, 59725, 8953, 218183, 240179, 49825, 1077, 123798, 26403, 131058,
    33591, 120322, 151182, 39605, 52653, 52418, 91483, 1206, 26379, 47985, 110294, 29415, 9226,
    70756, 70685, 224125, 93363, 70957, 151327, 21693, 237037, 83503, 116859, 93442, 2169, 104799,
    80964, 51361, 13358, 40813, 191402, 180983, 33925, 185965, 192721, 45804, 48725, 95254, 9514,
    70879, 9526, 93353, 1128, 21360, 205883, 49558, 9063, 228226, 145550, 85389, 45959, 92494,
    151208, 9151, 1625, 29472, 141270, 10901, 116381, 110601, 151962, 203529, 110867, 158506,
    286555, 46293, 157646, 48031, 54665, 86954, 48143, 53954, 206134, 30475, 248165, 241956,
    105194, 203609, 143852, 232571, 263684, 62443, 4141, 51168, 33919, 96659, 175710, 237763,
    86658, 155346, 242239, 104596, 1108, 39591, 100735, 145613, 116231, 91341, 131120, 36484,
    29113, 39919, 109567, 151350, 173794, 131801, 218697, 72498, 190615, 206004, 3225, 10873,
    4824, 222724, 248681, 276490, 54361, 171981, 128405, 156924, 137311, 206737, 230986, 224447,
    257424, 137085, 2306, 151472, 237596, 2411, 151498, 219163, 219356, 259151, 219438, 231486,
    79377, 231006, 181739, 26666, 21939, 45886, 61555, 116485, 229558, 184078, 224397, 100393,
    128339, 197088, 217293, 104702, 22592, 141593, 239435, 236784, 55364, 107892, 56000, 151626,
    129399, 23571, 4270, 97426, 2892, 111185, 223099, 154112, 169409, 63508, 122187, 41497,
    271911, 232273, 83840, 207455, 62836, 104901, 152581, 211933, 109493, 14483, 46536, 314300,
    203686, 152812, 206819, 256088, 132618, 235209, 235224, 200434, 167524, 133410, 113124,
    143313, 66619, 303953, 308786, 207056, 51306, 265697, 219022, 192125, 209559, 257493, 259883,
    142490, 126080, 50470, 257242, 6802, 209678, 155594, 193412, 155620, 257400, 326245, 256489,
    188728, 257254, 7461, 118433, 293543, 295435, 161609, 114451, 149318, 233996, 234000, 183043,
    130216, 44300, 238877, 212404, 317437, 308973, 221084, 302671, 161790, 164956, 228916, 279896,
    280180, 243450, 162517, 282370, 230636, 327140, 230147, 230655, 239807, 197195, 45150, 165325,
    134995, 241308, 320414, 35468, 234601, 227754, 135122, 256250]
private theorem eq31 : m15 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [203126, 20200, 25246, 145126, 35173, 135, 173479, 70452, 244563, 102549, 74523, 76687, 8718,
    94144, 76640, 59015, 32303, 49927, 204541, 197997, 39264, 207938, 145399, 145473, 31894, 8539,
    116211, 27692, 85576, 168519, 93276, 51770, 26017, 93380, 100347, 48450, 75076, 235539, 63326,
    33864, 198649, 213355, 9241, 46198, 95276, 224192, 235704, 131268, 248343, 194154, 193684,
    85738, 196403, 237064, 120688, 189308, 1842, 53053, 285323, 136808, 46155, 131903, 82033,
    130602, 49053, 71161, 314716, 292067, 256572, 256579, 88642, 123535, 84632, 285108, 231662,
    275485, 305155, 104035]
private theorem eq32 : m31 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [226, 76738, 173479, 8252, 35173, 48, 102549, 38754, 76640, 76687, 94144, 69956, 129784, 593,
    49927, 184392, 50748, 39487, 85576, 36450, 74810, 76030, 151185, 3108, 80459, 59946, 123106,
    145473, 179229, 79456, 168519, 197997, 236039, 93276, 76702, 1001, 154791, 71100, 53232,
    196403, 61947, 278000, 93722, 232423, 191277, 63326, 191365, 111636, 152273, 213355, 109958,
    60379, 1419, 244792, 151150, 198771, 52705, 163264, 74827, 52855, 85445, 77131, 75183, 167289,
    91255, 194154, 230422, 136228, 119847, 154907, 199158, 123893, 122379, 30196, 241430, 280480,
    33864, 191283, 55392, 54079, 129384, 22716, 62752, 314716, 328243, 238456, 292067, 257164,
    123535, 251249, 264778, 231662, 305165, 288760, 150021, 196174, 244354, 107109]
private theorem eq33 : m31 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [234883, 51776, 76748, 198458, 76640, 8147, 48, 109778, 8252, 135, 25246, 173479, 35173, 69956,
    129784, 50748, 593, 217560, 184445, 36522, 59015, 125, 49927, 36450, 59733, 85576, 245796,
    145399, 76030, 151185, 20326, 184392, 9157, 183658, 8539, 207938, 74810, 60004, 154791,
    100347, 48450, 52521, 45977, 179229, 196403, 61947, 278000, 111636, 152273, 63425, 76702,
    9241, 52705, 102662, 230682, 71100, 76762, 77131, 145473, 256874, 74910, 206609, 230422,
    110449, 119847, 53309, 154907, 53001, 30196, 241412, 241430, 82011, 232423, 22716, 169458,
    179402, 328243, 197717, 319531, 238390, 238456, 292067, 256579, 191086, 122908, 264778,
    231662, 305165, 180134, 128903, 104035]
private theorem eq34 : m31 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [32208, 203126, 94354, 20200, 198458, 76748, 48, 25246, 102549, 94144, 69956, 32303, 145126,
    129784, 76640, 51444, 125, 135, 217560, 59015, 197997, 145399, 181511, 8539, 39264, 59733,
    39706, 179229, 70111, 183658, 93276, 26017, 116211, 100347, 151185, 52521, 33864, 40711,
    224905, 143022, 9241, 48450, 9157, 76762, 235539, 235704, 131268, 248343, 136228, 193684,
    85738, 120688, 138244, 241412, 55165, 62394, 77615, 138714, 130602, 137352, 71161, 174955,
    280596, 257904, 148138, 238390, 256579, 127087, 231662, 305165]
private theorem eq35 : m31 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [7, 26, 8134, 74523, 58935, 145126, 8196, 32303, 154533, 123723, 28353, 20304, 102549, 47593,
    25397, 197997, 286, 35919, 27433, 70132, 266582, 47606, 75035, 31894, 79313, 49502, 70452,
    25419, 35206, 116018, 130371, 288616, 136645, 142189, 138156, 32364, 93308, 222365, 691,
    32348, 231904, 82818, 193427, 196920, 45712, 26017, 138140, 71666, 156826, 287522, 9342,
    235875, 77146, 224161, 192735, 157595, 52633, 59626, 21693, 151208, 905, 92426, 222189,
    120322, 142855, 888, 50917, 45959, 110398, 38876, 60149, 207130, 244416, 110271, 26071, 82951,
    29113, 80802, 77825, 36680, 1220, 145596, 60108, 52675, 9063, 110050, 223834, 25862, 102737,
    235539, 1045, 46198, 47347, 52508, 52671, 110044, 224192, 45796, 104596, 198649, 1014, 166500,
    1568, 218183, 110325, 1001, 22157, 145399, 109983, 85354, 1636, 95276, 257648, 102858, 49995,
    199142, 248343, 124594, 129850, 146139, 2411, 218553, 207421, 157928, 129154, 244448, 61508,
    110825, 168834, 50891, 203340, 80260, 9526, 249180, 213355, 173790, 151332, 100473, 253938,
    300546, 22966, 141502, 181939, 3273, 154087, 151962, 120377, 180630, 85738, 254048, 204659,
    83504, 75299, 156900, 80870, 110418, 216883, 77518, 217508, 62011, 80317, 168467, 29415,
    52805, 246199, 173720, 10816, 124160, 203510, 229307, 280415, 71761, 206600, 131268, 216306,
    235718, 313905, 286555, 144105, 151472, 237596, 260722, 129861, 3540, 80977, 203609, 37575,
    48979, 109465, 83227, 129015, 81058, 100962, 130602, 62653, 124516, 158434, 33004, 49053,
    97547, 156804, 232295, 203445, 158729, 256300, 74993, 41553, 30609, 257702, 169161, 122668,
    83957, 100740, 40452, 242124, 191308, 240423, 30334, 137342, 208503, 213004, 34196, 94246,
    158283, 107820, 216906, 276382, 285323, 248165, 191277, 239427, 182183, 260429, 46155, 131903,
    143852, 102432, 47519, 211266, 117262, 232242, 26819, 62443, 151626, 12390, 257749, 239452,
    191394, 289067, 152435, 242216, 111134, 40898, 39035, 224851, 117401, 111785, 263709, 37668,
    63961, 96690, 166126, 156531, 22038, 102165, 124533, 199736, 132006, 61813, 142578, 169496,
    184636, 87132, 63625, 287547, 32570, 4641, 138882, 182253, 79757, 77800, 152723, 199410,
    164025, 83968, 228296, 4728, 61843, 11644, 26290, 138900, 203529, 2270, 165507, 172284, 53790,
    86465, 93126, 93654, 131641, 3665, 32953, 29778, 169097, 249419, 188490, 48143, 224658, 40646,
    241956, 55307, 282767, 119243, 263684, 77659, 96579, 33919, 232525, 252745, 175581, 97557,
    146505, 111942, 104901, 246307, 29926, 218575, 62875, 129465, 26282, 37755, 12977, 4753,
    216505, 257769, 245652, 324413, 82124, 221869, 314674, 94761, 87753, 5239, 223643, 98058,
    257795, 325563, 208894, 271554, 132358, 269513, 64607, 64641, 194548, 310174, 225389, 46536,
    314550, 204361, 263935, 236448, 256556, 109134, 208951, 254269, 248921, 152808, 5401, 235182,
    132546, 155421, 304531, 290890, 206819, 256088, 296984, 249567, 176279, 232865, 232888, 14787,
    42253, 109683, 143904, 65199, 141866, 316107, 209087, 232930, 81362, 98531, 148138, 327830,
    249459, 87852, 254390, 233004, 65492, 254448, 323742, 310609, 132782, 42502, 244919, 132828,
    303567, 326294, 172806, 93936, 257993, 93961, 159888, 289224, 258009, 139709, 5844, 31000,
    5874, 65917, 305357, 274626, 98848, 317552, 174207, 106466, 258022, 251967, 144258, 225871,
    280808, 259809, 176762, 122768, 205439, 6513, 137981, 258060, 258070, 51306, 78524, 66649,
    219022, 43370, 209545, 259883, 196954, 310628, 43468, 317602, 192272]
private theorem eq36c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [250561, 153128, 302429, 155594, 254914, 258156, 198282, 258163, 88642, 253309, 256489, 256176,
    249028, 292153, 254953, 173054, 235638, 226365, 38061, 279351, 279364, 136428, 43916, 316979,
    144153, 239676, 273436, 113621, 174375, 67377, 143574, 293444, 255020, 133862, 89175, 89189,
    89225, 266168, 231638, 315508, 270137, 126736, 231225, 114111, 312632, 238743, 67872, 300352,
    258281, 89398, 217001, 67892, 296590, 7375, 16846, 73945, 67957, 57477, 297237, 258326,
    297278, 320210, 259371, 258352, 287362, 321950, 89695, 177490, 89738, 155870, 315053, 123341,
    316949, 270349, 268513, 226981, 239742, 189584, 155894, 149414, 126965, 258426, 304075,
    290049, 256413, 311215, 256319, 171053, 247401, 255542, 227110, 229166, 228912, 247415,
    228726, 243393, 258448, 258474, 261469, 155990, 189645, 293695, 177921, 260340, 130263,
    328961, 130276, 164980, 161907, 235676, 260961, 322968, 135758, 76622, 190960, 271651, 210350,
    253059, 17885, 130310, 240009, 278821]
private theorem eq36c450 : m36c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1)
  c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1) (c36c0
  ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [69881, 47941, 69909, 28296, 25273, 115851, 76687, 92703, 27333, 32237, 123596, 8291, 135,
    82187, 38856, 109900, 277982, 204533, 33218, 211195, 198552, 649, 8718, 304241, 223820,
    165421, 74660, 157546, 76720, 8831, 679, 50743, 36550, 69972, 185592, 8539, 59184, 8495,
    70161, 399, 230875, 118667, 115912, 82737, 754, 51444, 118533, 48044, 1156, 70932, 52782,
    28692, 108597, 28924, 49484, 102382, 8562, 217976, 70840, 76875, 9603, 203219, 51844, 36593,
    70720, 185617, 70577, 33259, 198767, 75843, 52131, 95256, 85531, 82849, 198656, 204141,
    145690, 923, 259143, 91690, 242080, 198524, 206344, 91321, 35941, 203363, 151184, 33973,
    204121, 39706, 165468, 50159, 91403, 60745, 32501, 92518, 107616, 157780, 63069, 40491, 29038,
    3571, 41337, 261549, 30426, 12224, 23591, 63468, 163993, 204207, 154783, 48724, 100407, 80235,
    102907, 3092, 52912, 198815, 82431, 52418, 151797, 156451, 124139, 46271, 1931, 218697, 10302,
    124213, 151848, 246037, 151408, 29472, 131284, 189048, 166202, 53160, 75271, 146095, 147472,
    207344, 29204, 77998, 207852, 206761, 71367, 11784, 189308, 46042, 173844, 84966, 169352,
    2488, 97131, 199583, 185195, 41305, 34167, 158032, 213693, 35719, 252716, 199645, 240830,
    34273, 63205, 230714, 158649, 22679, 112381, 294589, 4229, 123470, 175711, 105303, 81132,
    12502, 179046, 26921, 219492, 86643, 96686, 193750, 81155, 112613, 211933, 248764, 203456,
    253850, 263247, 93529, 12781, 63541, 111223, 224683, 199401, 3044, 103547, 84046, 125255,
    64580, 78342, 14479, 188572, 258916, 132709, 216575, 106253, 228454, 225702, 196550, 274017,
    242547, 186554, 132871, 148396, 190100, 272228, 246617, 101865, 153232, 261121, 113587,
    247077, 117685, 174385, 187446, 205550, 305606, 201594, 136905, 325009, 215505, 289546,
    260203, 290593, 273122, 68189, 256420, 149762, 114779, 121198]
private theorem eq37 : m36 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [49430, 35115, 25256, 28282, 203160, 31679, 51687, 115820, 253918, 39177, 25515, 33298, 33518,
    25362, 123743, 94354, 203177, 92340, 59139, 407, 224146, 116141, 107511, 240192, 59219, 8440,
    96207, 39864, 59697, 110376, 26345, 9151, 22172, 70969, 9562, 77165, 9248, 60440, 60763,
    131801, 46057, 118272, 71914, 271282, 33825, 158587, 22761, 310594, 97578, 224963, 205238,
    87820, 104316, 34567, 188718]
private theorem eq38 : m37 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [49430, 25256, 203152, 31679, 51687, 204293, 123743, 25515, 92340, 236039, 45756, 25452, 59139,
    59279, 102384, 25362, 203177, 224146, 39527, 39864, 26345, 116141, 118272, 33825, 59219,
    100735, 144183, 76131, 131120, 22172, 9562, 9248, 240192, 172271, 271290, 172523, 40612,
    29800, 158587, 22761, 310594, 97578, 246165, 224963, 139357, 205238, 169796, 104316, 254332,
    249642, 233906, 309869, 213220, 7862, 264737]
private theorem eq39 : m37 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [207106, 28282, 25246, 8173, 123743, 25509, 59279, 94354, 223955, 20200, 25452, 33302, 82778,
    253918, 25362, 20418, 115888, 25708, 224146, 237443, 8440, 207714, 9248, 27409, 38926, 150993,
    36705, 131801, 189713, 97578, 51926, 45756, 100735, 116231, 144456, 21128, 76131, 131120,
    9151, 22172, 36484, 1625, 253533, 77165, 240192, 151819, 189282, 110620, 2169, 235039, 271282,
    48900, 97195, 75518, 229402, 172565, 33925, 109493, 97616, 55482, 224963, 13644, 101011,
    83902, 139357, 179442, 104316, 42237, 306395, 258931, 180330, 313590, 44387, 268943, 171063]
private theorem eq40 : m37 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [49430, 35115, 207106, 28282, 203152, 31679, 51687, 8173, 39177, 253918, 33302, 59279, 25362,
    123743, 25509, 94354, 51651, 203177, 25452, 224146, 223955, 93338, 20200, 51926, 8440, 120277,
    144456, 96207, 39864, 59697, 110376, 198674, 21381, 207714, 131120, 9151, 22172, 77165, 9248,
    38926, 80829, 60763, 131801, 11673, 12143, 94693, 72948, 33925, 22761, 244034, 97578, 109493,
    55482, 224963, 83902, 205238, 42237, 306395, 180330, 188718, 258960]
private theorem eq41 : m37 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [28296, 25273, 47941, 25433, 123596, 32237, 76687, 8291, 58977, 20276, 203151, 82187, 48323,
    207915, 185592, 237443, 51444, 115878, 77108, 203229, 20418, 25452, 277982, 165421, 45756,
    304241, 28469, 33302, 74662, 188994, 273877, 142164, 204541, 49927, 8718, 8831, 69980, 82737,
    21223, 36593, 218202, 399, 28692, 116107, 198524, 1158, 70932, 198815, 131120, 151327, 228318,
    9407, 197202, 120346, 48044, 145550, 77011, 51840, 39527, 52418, 75076, 36654, 82857, 116362,
    27409, 131058, 110867, 151498, 224146, 79208, 93041, 82417, 91346, 9151, 120630, 253533, 9248,
    241849, 110081, 33591, 96363, 100643, 72587, 2169, 85912, 33864, 62638, 91690, 35743, 70093,
    21332, 155083, 93353, 49558, 85531, 1343, 203500, 131105, 59604, 240192, 218697, 124213,
    29472, 107616, 240213, 155169, 206739, 246048, 129955, 246064, 71367, 199193, 110843, 86023,
    112256, 30438, 12224, 55240, 40704, 83755, 191390, 263428, 78177, 246268, 72865, 63468,
    175711, 112444, 310594, 219420, 193750, 81155, 223438, 97616, 169487, 75843, 100735, 80235,
    76954, 80574, 151797, 32501, 218739, 254042, 146095, 3315, 74778, 207401, 110776, 84966,
    13202, 122602, 199241, 97131, 271290, 144522, 41305, 34167, 172523, 252716, 75518, 32049,
    37018, 34273, 212532, 163914, 63238, 172565, 230714, 193486, 55151, 147084, 80964, 214469,
    129793, 55342, 213153, 107916, 22679, 72862, 4219, 34345, 97441, 185965, 12502, 223423, 40940,
    26921, 163993, 46448, 223459, 86081, 96730, 253397, 147327, 253850, 41511, 55474, 13657,
    224683, 199401, 54147, 87384, 29993, 272286, 13713, 87601, 302281, 314642, 139357, 84046,
    103635, 327168, 125255, 316532, 290833, 78342, 261851, 14479, 285359, 105901, 246466, 166267,
    147872, 65112, 326067, 109667, 258924, 292920, 42317, 225702, 174067, 253862, 254517, 252843,
    193610, 104330, 132871, 159990, 182623, 190100, 258931, 246617, 216586, 233210, 125504,
    215129, 308786, 207056, 328935, 312209, 177141, 277716, 153232, 303152, 323458, 187446,
    267453, 313590, 205550, 328652, 328459, 309869, 135668, 213220, 258960, 238829, 289546,
    262497, 244229, 89726, 287937, 185247, 233996, 260203, 251249, 259017, 247292, 256858, 149762,
    275485]
private theorem eq42 : m36 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [25256, 69909, 27333, 31679, 35166, 135, 51687, 8274, 38856, 289, 204293, 115912, 33218, 156679,
    82221, 76720, 59184, 8495, 175162, 679, 143481, 59139, 70161, 102384, 173681, 8539, 92492,
    70577, 150993, 236039, 92340, 91321, 192715, 48591, 122343, 38926, 226, 59219, 102382, 36450,
    230875, 70804, 76004, 203363, 76131, 52653, 188947, 33259, 198767, 1092, 165477, 50159,
    110620, 41214, 46042, 259143, 61991, 21905, 124374, 203585, 166589, 199310, 49484, 21237,
    206344, 35941, 118175, 165468, 296843, 108910, 124139, 46284, 1959, 248662, 235704, 151848,
    199024, 189048, 75271, 158168, 172271, 110688, 189308, 53551, 41650, 33825, 158587, 199270,
    23515, 62386, 241983, 4229, 219492, 86643, 246165, 204207, 263247, 93529, 29971, 64014,
    318851, 164229, 181118, 176144, 217339, 272514, 239598, 216575, 106253, 196550, 274017,
    186554, 125972, 93223, 261398, 113587, 7235, 201594, 136905, 57447, 314274, 48217, 117801,
    17477, 297335, 256420]
private theorem eq43 : m42 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [25256, 207106, 25246, 69909, 28282, 135, 35166, 32385, 38856, 224035, 74799, 35173, 59482,
    49460, 156679, 204293, 8274, 8493, 82753, 143481, 175162, 222683, 102336, 8953, 48591, 150974,
    236039, 85120, 82778, 59139, 70161, 171841, 45985, 60060, 122343, 150993, 50159, 76198,
    122379, 92340, 59219, 36450, 52884, 76004, 70950, 70817, 84830, 110175, 108910, 248662,
    199024, 104624, 156889, 95222, 130509, 41214, 97300, 248378, 199310, 93258, 64014, 226,
    102382, 93380, 70804, 116055, 120076, 844, 296843, 165477, 75271, 156726, 146009, 80851,
    53358, 211240, 189308, 47649, 219356, 206084, 41650, 104777, 30427, 138974, 188355, 241983,
    72990, 86643, 172594, 232273, 152581, 156490, 199369, 246165, 203456, 63646, 112706, 98006,
    197680, 14290, 108117, 249452, 217339, 155513, 140175, 238364, 311844, 314274, 117801, 7771,
    17477, 44594, 177813]
private theorem eq44 : m42 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [207110, 25246, 28282, 59015, 135, 49460, 35166, 224035, 118948, 50769, 32385, 59184, 35545,
    244563, 156679, 82221, 358, 192715, 33218, 82778, 82753, 8539, 222683, 217213, 171841, 60060,
    36705, 226, 236039, 21128, 59694, 52884, 59725, 120076, 36484, 60088, 110065, 203291, 33320,
    76198, 269358, 197005, 219356, 235039, 151046, 52653, 70988, 844, 1206, 33259, 296843, 165477,
    93553, 235704, 104624, 291297, 110449, 259151, 224773, 97300, 111623, 241983, 129384, 204207,
    76099, 76004, 8953, 22172, 165470, 204600, 46271, 249273, 151819, 131801, 1959, 116381, 75271,
    156726, 53386, 137085, 74949, 189308, 169352, 92603, 248725, 104799, 30469, 29879, 23515,
    188355, 111141, 33925, 154112, 158100, 72990, 151750, 242239, 109493, 29981, 98006, 73253,
    14290, 159669, 248030, 306395, 155513, 152993, 87996, 73408, 238364, 142490, 113587, 311844,
    238834, 184978, 293543, 295435, 44238, 286894, 7771, 119541, 255487, 164956, 171063, 177813,
    114878]
private theorem eq45 : m42 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [69881, 207106, 25246, 28282, 20200, 35166, 135, 211195, 38856, 25509, 59184, 59015, 358, 8495,
    33218, 76720, 59279, 143022, 82778, 198552, 679, 8539, 192715, 115912, 223955, 230875, 60088,
    145314, 36705, 70161, 143481, 36484, 108597, 156663, 110065, 150993, 235039, 102382, 91321,
    120076, 70838, 77165, 204121, 923, 33259, 38926, 198767, 50159, 75271, 157780, 189713, 259143,
    294589, 144456, 21128, 151184, 52653, 70988, 165470, 151819, 131801, 61258, 131231, 50067,
    137085, 77998, 189308, 219356, 61479, 29038, 169352, 41650, 218489, 4229, 50294, 33925,
    109493, 13644, 224978, 98006, 73253, 159669, 228454, 306395, 196550, 152993, 293245, 133602,
    261398, 113587, 305606, 201594, 238834, 268943, 7771, 273122, 119541, 259248, 256420, 171063,
    177813]
private theorem eq46 : m42 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [28296, 207106, 25246, 28282, 20200, 198458, 25433, 74695, 123596, 32237, 94354, 136958, 135,
    76748, 59015, 165417, 219211, 35166, 33218, 358, 82191, 143022, 51444, 185592, 183658, 95473,
    82778, 48323, 59184, 20550, 237443, 25452, 32385, 33302, 39264, 8718, 39421, 8539, 223955,
    207915, 45756, 20488, 82221, 25708, 8823, 52884, 48044, 192715, 59733, 51926, 25839, 110294,
    36705, 51840, 21128, 217213, 151327, 253533, 108597, 21014, 60088, 39706, 80274, 131058,
    173706, 116211, 224146, 93353, 27692, 70957, 9151, 82857, 76954, 1206, 38926, 46257, 218697,
    93561, 146095, 120688, 95254, 47333, 70685, 224125, 145550, 92494, 131120, 131105, 120076,
    1625, 70838, 137068, 110065, 33259, 33591, 269358, 83503, 110867, 157780, 2322, 206630,
    219356, 175379, 41497, 29918, 100735, 116231, 52601, 48458, 151184, 22172, 36484, 9248, 21310,
    110081, 165470, 80574, 151803, 240192, 60745, 151819, 131801, 1959, 124215, 235704, 29472,
    291297, 10937, 116381, 92575, 128405, 261085, 74778, 165849, 259151, 122602, 172565, 224773,
    62412, 241983, 78177, 63468, 62638, 154112, 138786, 62836, 211933, 109493, 55482, 13644,
    29403, 224681, 199401, 21340, 9306, 49558, 82417, 52653, 52418, 120346, 218739, 256618, 53309,
    236562, 53386, 53409, 206737, 237064, 116425, 74949, 189308, 169352, 144522, 185195, 204801,
    117141, 218489, 30438, 193486, 276750, 29879, 55240, 143824, 219112, 62394, 77611, 54082,
    107916, 294589, 109005, 2892, 33925, 282770, 185965, 144577, 158100, 35742, 62749, 224947,
    223459, 223438, 12762, 142566, 63979, 22890, 129619, 4568, 104258, 231354, 55602, 29981,
    107758, 13713, 323976, 98006, 231025, 248864, 139357, 84046, 73253, 167439, 290833, 309965,
    280596, 109667, 292920, 306399, 302195, 174067, 152993, 173626, 303060, 87915, 182623, 190100,
    258931, 5999, 218856, 143313, 235386, 308786, 207056, 177031, 126080, 319415, 256579, 153197,
    113452, 113587, 117685, 239706, 301177, 7287, 184978, 314468, 262497, 283957, 7534, 293543,
    244229, 73972, 212404, 268943, 260203, 255398, 46694, 164956, 305745, 210305]
private theorem eq47 : m36 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [69881, 25273, 47941, 92703, 76687, 123743, 25362, 679, 82737, 115878, 185609, 198552, 142164,
    204541, 304241, 277982, 38856, 20418, 211195, 59767, 197202, 70161, 74662, 230875, 28692,
    50159, 85531, 204121, 2169, 137352, 198524, 59279, 144456, 1158, 36593, 118175, 75076, 9157,
    77165, 32501, 10901, 77917, 129955, 71367, 117063, 199243, 271290, 41305, 97195, 252716,
    94701, 12224, 155346, 224963, 237951, 125255, 78342, 225702, 225749, 160667, 187446, 212740,
    238834, 325009, 277108, 259017, 275485]
private theorem eq48 : m47 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [20095, 76687, 277982, 77108, 20418, 58977, 115878, 85120, 50769, 150862, 69980, 118948, 304241,
    142164, 204541, 35545, 49460, 156679, 1158, 171841, 197202, 188994, 75843, 74662, 230685,
    59694, 82674, 110601, 51728, 39527, 85531, 75076, 36654, 9803, 109567, 213481, 171981, 2169,
    129955, 157646, 1842, 54503, 3958, 151750, 96897, 49927, 145613, 142674, 118237, 59604,
    204600, 163486, 10901, 79877, 189713, 97300, 33864, 23515, 188355, 111141, 83840, 155346,
    22085, 194636, 235224, 225702, 155513, 125504, 142490, 88785, 295435, 123535, 317437, 285108,
    275485]
private theorem eq49 : m47 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 18 30 m49 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69881, 204276, 20095, 25282, 69892, 59059, 20428, 70161, 125, 58977, 115878, 118948, 471,
    100347, 9803, 224307, 83840, 52795, 145613, 59767, 75076, 10901, 77917, 54285, 213481, 171981,
    138244, 224830, 111141, 224905, 137352, 71161, 151750, 155346, 88785, 160667, 317437, 114768]
private theorem eq50 : m47 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [69881, 47941, 69892, 92703, 76687, 51687, 123743, 125, 20428, 185609, 679, 70161, 198552,
    304241, 197202, 277982, 211195, 59767, 70111, 92339, 230875, 36522, 230685, 28692, 224307,
    118948, 59279, 118237, 156663, 185635, 54285, 137352, 144456, 52470, 1158, 9157, 786, 46241,
    32501, 10901, 77917, 141366, 71367, 30119, 117063, 199243, 97195, 228983, 94701, 236614,
    97578, 155346, 72362, 96897, 324370, 125255, 225702, 319843, 160667, 7103, 187446, 223863,
    236742, 89344, 212740, 317437]
private theorem eq51 : m47 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [69881, 47941, 28296, 25273, 207106, 25246, 28282, 123596, 76687, 25362, 8173, 20200, 198458,
    94354, 32237, 51687, 92703, 358, 82191, 135, 32385, 123743, 185592, 82778, 153995, 277982,
    33302, 204533, 253918, 59015, 51444, 198552, 304241, 79223, 237443, 25452, 211195, 59279,
    38856, 679, 33218, 59184, 8831, 143022, 20488, 8539, 8440, 45756, 70161, 223955, 230875,
    28692, 108597, 60088, 191000, 20550, 51926, 48044, 47333, 59767, 151327, 754, 204121, 93338,
    156663, 39706, 36705, 48724, 95256, 35249, 70932, 217976, 207714, 59733, 70957, 9248, 110081,
    50159, 46257, 110867, 224307, 144456, 21128, 192715, 82431, 198656, 70720, 59858, 33259,
    185705, 60745, 131801, 93561, 151408, 29472, 29525, 157780, 259143, 244600, 62638, 282770,
    137352, 41501, 109493, 101011, 21340, 224146, 60004, 39893, 85531, 217213, 1158, 27692, 36593,
    131120, 131105, 151184, 52653, 33973, 9151, 22172, 9157, 36484, 77165, 38926, 168766, 151797,
    91403, 151819, 32501, 124213, 31998, 77917, 116381, 53309, 189282, 236562, 53384, 53409,
    71367, 74949, 189308, 169352, 117063, 199243, 185195, 97195, 94701, 143584, 294589, 109005,
    40326, 72948, 33925, 185965, 12502, 242080, 62673, 163993, 62749, 223459, 132118, 97616,
    204207, 12781, 55482, 224963, 13644, 13657, 22868, 224683, 199401, 231025, 125255, 179442,
    42237, 109667, 258916, 42316, 228454, 225702, 306395, 174067, 225749, 173626, 87913, 24107,
    31044, 177031, 177104, 256579, 43608, 282011, 160667, 261121, 261398, 113587, 226534, 117685,
    187446, 260686, 223863, 187479, 212740, 73972, 44387, 268943, 260203, 256420, 171063, 121198]
private theorem eq52 : m36 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [31659, 35115, 115851, 8718, 39177, 118667, 326, 59073, 109900, 49484, 102382, 110272, 39864,
    145314, 185635, 63071, 198524, 203219, 74660, 92384, 96207, 25881, 147472, 237050, 171978,
    41305, 158649, 304492, 63468, 22761, 244034, 147238, 193750, 152590, 96788, 250107, 274017,
    273604, 133602, 245099, 154303]
private theorem eq53 : m52 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [35166, 25433, 8718, 82737, 20418, 92492, 145314, 219211, 198524, 49484, 102382, 110065, 75271,
    2169, 252716, 63468, 91690, 75843, 74660, 100735, 49558, 145550, 120076, 82857, 218697,
    129955, 41305, 158649, 193750, 111223, 139357, 84046, 148149, 312209, 133602, 305606, 256858]
private theorem eq54 : m52 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [69892, 136958, 35166, 8313, 25433, 183658, 20428, 36522, 219211, 51728, 8325, 21014, 185635,
    70111, 33199, 100735, 49558, 110376, 120076, 786, 218701, 10937, 224422, 219356, 122602,
    218489, 63468, 2892, 236614, 152590, 155346, 84046, 148149, 201293, 239706]
private theorem eq55 : m52 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [31659, 69892, 35115, 326, 219211, 59073, 92492, 8325, 49484, 102382, 25881, 185635, 147472,
    222715, 70111, 203219, 74660, 100735, 120076, 786, 21014, 110065, 224422, 237050, 180975,
    304492, 22761, 244034, 147238, 152590, 148149, 274017, 133602, 245099]
private theorem eq56 : m52 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,4,3) (1,0,1) R07.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,4,1) (1,0,1) R07.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,2,-1) (1,0,1) R07.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 29 dirs17 dirs29 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo3.R07.PosY
