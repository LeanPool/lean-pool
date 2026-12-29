/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R08Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R08.PosY
/-- Packed bitset 0 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask0 : Nat := sunMask% [
  "baaaaaffffff88c8fa9f999bc8f88fffaaeaccfdce898f9ec88g13/eef89bfedcf8cb888c8fffffffcdcde",
  "faaaeab8e888f8988aaffffffbaabaeff99f998cdf899bb9998fb8abfcbc8dcfffeb9999dda8f88ffffffb",
  "fabafffffffddefccb88f8g13/baafabbaa98ff989889a89e8effeefdfdddfcceeffdddfffecdcffdffdcf",
  "ccfddfccefefcccfcg13/ccddffeccfefcccccfffffffeeeeeg13/cdcfcfcccccfaaaaaa9f999988f8f899",
  "ffdbaaaaaa8f88d8cffdce99f9f9c88f88ffffffafafba88f9ac8c88c8888c8fffffffccfcefaabfab8a98",
  "8fcddcfc999999aaaaaa9f9999aaeafa99b999ffffff8f88c9ffffffbaaaeag12/afabae8c998cffffffaa",
  "aeafffffffccccefbbaeab8a888ff98888fc89f9g120/aaaaee9f999988e8f89bf999888af8af88c8ccfdc",
  "e888888g12/afabaaf8d9fc9f99d9888c8fffffffcfcfefeeeeef8f8f8fabaaaa8af98afaafaaffbb99f8c",
  "9f8f999d9fccdccfffffffcfdcefaafaaf89f88ffffffffabaafa99fcfcf9eaf88d8g14/aafaffa898fffe",
  "feef99999fafaaafff999faf8f8f9f999f8f88cfff8f8feffeef8f8cff8ff89fffffffffbaafefdccfcfae",
  "8f8fc8ffffffffcfceffaffabfaf98ff9f88cfcfeccaabaaa9f9bff88ccfa99999bc8c9cacfccceffffff8",
  "cffaac88f8affffffafebaaaabbbfffffff8f8c8fffffffdcccefaaaeafaf888fc9888a88888bbbfaaa9ff",
  "999b9f9f9bff99998ffa8ffffffdcfdfebafaaad8ffaaffffffbffbaaffffff9cfacc98fc8g19/bafaaf9b",
  "f88b98f898aaaaafdfdddd8acff9bfbbbb8898888f88f8ffffff888898c89f88ffffffafabfa88998cffff",
  "ffcdcccfffffffccccefaaaeaf8a88af9d888a9f9999ffffff9ff9f988f8fc99f9f998f8f8fffffcecfffe",
  "88f8f8fffff8ffffffaffbfec8f9fc8cf8f8c8fcffffffffcdfcffaafefbcefcffabfafeaafffaaffafaff",
  "b9ffa8fffaf9b9f9a8a8f8ffffffecfdfea8a8f8fceffcffffffafabfaa9b9fceceefcb8bdfffffffffdff",
  "ffbbbffbaaeaffa9a8f8a8a8f8afbaaebfbbbffcc8fcffffffa8888c8f88cfccfdeeaaaaaefaafaeffffff",
  "efabafceddcccdcccc8f8c8fffffffeeeeefafaeaf8a8f8f89c98cf88c8cg12/a8fafffddffda88aa8fffe",
  "ececffeeaf9aa8e88fa8ffffffafabaaa89facac8af8b88eafffffffecceefffffffeeceefa98affa88af8",
  "fffbbbfff999f8f9f8f9f999f8f88cfff8c8fcfdfef8f88affff88g10/bbf9f98efcf8f8fdfccg10/ceffa",
  "feabfafccff9fa98f8f8faeffeeeff9b9fd9dafafddddfc9988acf9fcacdfdcec9bf8ac99f8affffffefbb",
  "afc9999ecd98cad99d9fffffffcdfcefebbeabcb98fffb98facf988abaabff9fd9f9ffffff9999f9b888f8",
  "ff88f8fffffe9889f8dcaff8ffffffbfabfaff99fc9d99ff98ccffffffffdcccfffbaefbfeaaff99c8f898",
  "f8f8aeffafbfbfbf8fcfff9d9fbf8c8f8f8f8fcfccffcf8c8fffcc8f8fffffffafafafaebfaf8c8fcf8c8f",
  "8fffffffdecfefbfbfffeeefef8d8f8fccff8fffffffdfddddfeeefeddddddcccccccfccccccfdcecccccc",
  "dccfccffffffefffeefcddeccdcccceeeeeffffffffcccefeeefefcecccfcdcccddccecceeeeeedffdffcc",
  "ccfcfdddfdffffffcfcdeecfffeeccccecg12/efefeeeeffefeccfecfeeeefffffffccccefeefeffeeeeff",
  "cdccecccececeaaaaadf9bd9c8caf8df9f99c8aa98df9bd9fdffdfc88f89f99f99ffffffffabaac89b8ecc",
  "8ec8ca8e8fffffffccceefeaaeabcecf8fd98e8aeaaaaabbbfbb9f9fd999dffd999f99898f899f8ff8ccff",
  "cec8affad99f99ffffffffafaaf89ffc8c8fc8g12/ccffffeeefffffffff8b8f98888f88"]

/-- Packed bitset 1 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask1 : Nat := sunMask% [
  "baaaaaffffff88c8fa9f999b88f88fffaaeaccfdce898f9ac88g13/eef899fe9cf8cb888c8fffffffcdcde",
  "faaaeab8a888f8988aaffffffbaabaaff99f998c9f899999998f98a9f89c8dcfffe999999d88f88ffffffb",
  "fabafffffffddcdcc988f8g13/baafab9a898ff989889889a8effeefdfdddfccccffdddddfccdcffdffdcf",
  "ccfddfcccfefcccfcg13/ccddffcccfefcccccfffffffeeeeeg13/cdcfcfcccccfaaaaaa9f999988f8f899",
  "ff9baaaaaa8f88d8cdfdce99f9f9c88f88ffffffafafba88f9ac8c88c8888c8fffffffccfcefaabfab8a98",
  "8fcddcfc999999aaaaaa9f9999aaeafa999999ffffff8f88c9ffffffbaaaaag12/afabaa88998cffffffaa",
  "aeafffffffccccefbbaeab8a888ff98888f889f9g120/aaaaaa9f999988c8f899f9998888f88f88c8ccfdc",
  "e888888g12/afabaaf899fc9f99d9888c8fffffffcfcfefeeeeef8b8f8fabaaaa88f98afaabaaff9999f8c",
  "9f8f99999fccdccfffffffcfdcefaabaaf89f88ffffffffabaaf899fcfcf9eaf88d8g14/aafabfa898fffe",
  "feef99999fafaaafff999f8f8f8f9f999f8f888fff8f8feffeef8f88ff8ff89fffffffffbaafcfdccfcf8e",
  "8f8fc8ffffffffcfceffaffabfaf98ff9f888fcfcccaabaaa9f99ff88c8fa99999b88898acfccceffffff8",
  "8ffaac88f8affffffafabaaaabbbfffffff8f8c8fffffffdcccefaaaeab8f888f89888a88888bbbfaaa9ff",
  "99999f9f99ff99998ff88ffffffdcfddebafaaad8ffaaffffffbffbaaffffff9cf8c898fc8g19/bafaaf99",
  "f88b98f898aaaaafdfdddd88cff9bfbbbb8898888f88f8ffffff888898c89f88ffffffafabfa88998cffff",
  "ffcdcccfffffffccccefaaaeaf8a88af99888a9f9999ffffff9ff9f988f8f899f9f998f8f8fffffcccfdfe",
  "88f8f8fffff8ffffffaffbfa88f9fc8cf8f888fcffffffffcdfcffaafefbcefcffabfafaaafffaaffafabf",
  "b9ffa8fffaf9b9f9a8a8f8ffffffecfdfea8a8f8fceffcffffffafabfaa9b9fcececfcb8bdfffffffffdff",
  "ffbbbffbaaa8ffa9a8f8a8a8f8afbaaebfbbbff8c8fcffffff88888c8f88cfccfdeeaaaaaefaafaeffffff",
  "afabafccddcccdcccc8f8c8fffffffeeeeefafaeaf8a8f8f89898cf8888cg12/a8fafffddffda88aa8fffe",
  "ececffeeaf9aa8e88fa8ffffffafabaaa89facac8af8b88eafffffffecceefffffffeeceefa98affa88af8",
  "fffbbbfff999f8f9f8f9f999f8f888fff8c8fcfdfef8f88affff88g10/bbf9f98efcf8f8fdfccg10/ceffa",
  "feabfaf88ff9f898f8f8faeffeeedf999fd9d8fafddddfc9988acf9fcacdfdcec99f8ac99f8affffffefbb",
  "afc9999ecd98cad99d9fffffffcdfcefebbeabcb98fff998facf988abaabff9f99f9ffffff9999f99888f8",
  "ff88f8fffffe9889f8d88ff8ffffffbfabfaff99fc9d99ff988cffffffffdcccfffbaefbfaaaff9988f898",
  "f8f8aeffafbfbfbf8fcfff9d9f9f8c8f8f8f8fcfccffcf8c8fffcc8f8fffffffafafafaebfaf8c8fcf8c8f",
  "8fffffffdccfefbfbfffeeefef8d8f8f8cff8fffffffdfddddfeeefeddddddcccccccfccccccfdcecccccc",
  "dccfccffffffefffeedcddeccdcccceeeeeffffffffcccefeeefefcecccfcdcccddccccceeeeeedfddffcc",
  "ccfcfdddfdffffffcfcdeecfffeeccccecg12/efefeeeeffefcccfecfeeeefffffffccccefeefeffeeeeff",
  "cdcceccccceceaaaaadf9b99c8caf8df9b99c88a98df9bd9ddffdfc88f89d99f99ffffffffabaac89b8ecc",
  "8ac8c88e8fffffffccceefeaaeabca8f8fd98a8aeaaaaabbbfbb9f9f9999dff9999f99898f899f8ff8ccff",
  "ce888ffad99f99ffffffffafaaf89ffc8c8fc8g12/ccffffeeefffffffff898f98888f88"]

/-- Packed bitset 2 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask2 : Nat := sunMask% [
  "g13/cccff9f9fdbeafaafffeaebccfddfc9cf9fccg14/eg10/acbb8ae8g10/dffefaeabcfcg24/9fbffcdf",
  "bffffdbfffbebffefcbffffffffdfdfff9fefffffffffabeg11/cg21/bfebfff9g22/ddffcg11/effeg11/",
  "dg26/cfdfffffffffdffcg11/eg35/dfdfcfcfdffffdffefeeffffedfffffdffdfffdfcdfedg15/dedfcdc",
  "cdfeffcffffffffdfdeffeffeffffdg20/bf99dfaaeefb99f9d9ffffffcfeccdg24/efffef8f99cdffffff",
  "baaeefffffffccdcefbbaeebca8g264/b9dfffffffb99dg16/ddffaafaffeffedffffffffabafffddfffef",
  "9effa8f8g14/aafaffb99g23/999fafef9f9f999fafabffff9f9fefffff8f8dffcfffdfffffffffbbbfffd",
  "ddfcfafdf8fcfffffffffcfcfffaffbbfafbg26/8adcfbb9dd9feeffefcffccg25/efffefabbfbffffffff",
  "fbfafffffffddddffafbeag28/9f9bffdf9bff999bbffbbg13/afafbdcffabffffffbffbabfffffffffecd",
  "b8fc8g49/baeffbffffffbbfbbbbfeafbfffffffffabbffffefffffffbfabfbbbbbafffffffffefeffffff",
  "ffefeefbfbfbffaabg23/df9f9fdfdf9fdf9fbfffbfffffdfdg15/dg13/bfdfdfffdf9fdfdfffffffffdff",
  "fffbfffbg26/bfffabfffffffbffbbbg15/eaaafffeg10/efabfffffffffefeffbabg17/bfffeaeag27/cc",
  "fffffffffaabfaf8fefefccffffeabfafffbfafffffffefefafcfdfedfdffed9f8fafffffffeeffefafafa",
  "g31/a9fefffdfffdffbbbffffeedecffffefbbadefbfadffffffaffbafafbfadfcbafdbdafffffffffecff",
  "efffffffeefeg143/bffd9fefbffffffebfbfbcffffbfdfdffc9fffbcdfffbffffffefffffdff9fffdfcff",
  "d9fdffffffffcg35/bff9f9ffffffbdf9f9befafbfff8fdffffffdcf9f9dcfff9ffffffbffbfbfffbfdfdf",
  "9fffcfdfffffffffdfffffffefbfefag26/8fefff9ddfbffeefff8fefcfccffffcccfffefffafffffffaff",
  "fafafffaffddfcfdddf9fffffffdedfefffffffeeeg21/dfdfddfeeffffdddddeeefeffffdcdddfddfeccd",
  "fddddfffffffffefffffffddfdfdfdcfffefeffffffffcddeffffffffecdg143/bf9c8fff9dfff99fafffb",
  "dffbd9ffffffcaff89fdffb9fffffffffbbbcbfb8ffcffcbffffafffffffcfffefeaffabdg25/dfddfdfff",
  "df99f99fbafabffeffdfdfffff9fffbg14/afebfb9g22/cffffffeg21/"]

/-- Packed bitset 3 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask3 : Nat := sunMask% [
  "g13/edcffff9g13/ebfffddffffffffeg14/eg11/dfffbfdg15/affbffcg24/dffffddffffffdg27/9g47/",
  "bffffffdg22/ddffcg26/dg26/cfdfffffffffdffcg47/dfdfffcfdg16/dfffffdfffffffffdfeg16/dedf",
  "fdccfffffdg10/deg10/dg22/9dffffffffdbg10/cffedg25/efffffffbg10/afefffffffffcdcffffafff",
  "ce8g266/dffffffffdfdg17/dffffffffeg23/effffffcg23/dg147/eeg52/afbfbfffffffffbfbg13/bfb",
  "fag28/dfbfffdffbfffdg26/effabg10/abg10/dfbafebg50/eeg20/bg16/eg14/bbfafffffffffeg17/bf",
  "bfffag24/df9fdfdfdfbg15/dg31/bfdfdfffdfffffdfffffffffdfffffbg30/bfffeg36/eg23/efeffffb",
  "g21/eaeeg149/eg17/eeg17/ag11/afffffaffebeffffbg10/effeffffffffefeg146/ddg16/dffffbfffd",
  "ffffffffddfffbg19/dfdffd9fdffffffffdg38/dffffffffbffdg11/dfdg12/deg21/dfdfdfffcfdfffff",
  "ffffdfffffffffbfefeg26/cfefffdfdfffffffff9fffdg13/efffag11/bfafffafffffefddff9fffffffd",
  "effefffffffeeeg35/dddg10/dcdfffddg27/ddfdfffdg16/ddefffffffffcdg145/9ccfffddfff9ffffff",
  "fdfffd9g13/dffbbg10/bbcbff8g11/bfffffffdfffefeaffbbdg25/dffdfdfffdfbff9g41/ebfbdg22/df",
  "fffffeg21/"]

/-- Packed bitset 4 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask4 : Nat := sunMask% [
  "g14/ccffff9ffbfbffeffffeebfefdfffffffffbg14/effb9fffffffdfffafcg15/aeebff8g23/bdfffffd",
  "ff9fbf9fffffbfbg17/dg11/bfbg15/bfff9g15/bfbfbffdg23/dffcg11/eg12/efdg26/cddfffedffffdc",
  "dcg44/dfddfdfffcfddfffdfffffffcfffdfffffdfffffffdfdfefffffffefffffcffdedffffffdfffcg10",
  "/dffeffffffffdg15/bbfffff9ddffffffffbbffbffffffcffcdbg24/efffffefbg10/afefffffffffcfcf",
  "fffaefbda8eg134/bbffff9fbff9dffffd9bfd99bbbffbfffffffdfdg20/bfbfbbf9ddfdbf9dg26/9f9g16",
  "/bbffbffffd9fffffffbbfd9ffeg13/dffffffffcbffdffffffffbg10/effffffaf8g14/aafaffabg135/b",
  "fbffbbfffffefefffbfbfbfefefeg31/afffafafbfbfffffffbfbfbffffffffefefffeaeag19/bbfffb9ff",
  "df9fffdfdbfff9fbbfffbg19/effabg10/abg10/df9afc8g19/bffeg32/bfbfbbffffffaffffbg12/eg11/",
  "afbffbabbfafffffffffefeg14/aafaffaag24/df9fffefffbfffffffffbfffffffeg29/9fdfdfcfcfffff",
  "cfffffffffdfcfffafefffeg16/bffffbffbdffeg11/bbbffbfffffffcg11/cfffdg13/dfdffecffffffbd",
  "g20/aaeeg146/effeg17/eeffeg10/eeffafffffffafffafafffaffefeffbg14/effffffffeeeeg19/bfff",
  "fddg13/bffafffffcffdg32/8ffcfffffdffcg17/abfeg24/9fffffdg15/dffffbfdfdffffffffd9g12/bf",
  "ffdd9dfffdddffd9bdg20/dfddg14/bbffffffddf9ffffff9bfdf9bbfffbfffcfbg12/ddfffdffffffbfbf",
  "ffff9dfdfd9dfff8ccfffffffffdfdfffbaefbfeaeg26/efcfffdfdfffffefffffffdffcg10/efffag11/b",
  "fafffefecffcfdccf8ffffffffeffffbg43/dddfefffefffffcffffddfffffffdfdg17/ddfdefffcfffefe",
  "g10/dffffffffcfcdg135/bbffbff9ff9ffdffdff9fb9fbaffbfffffbg13/9ffb9ffffffffbfabf9dfafff",
  "bfefffafag14/abfbbffdg16/bbffbffdfddffdffdfbff99fbbfbbg32/bfebg25/cfffffeeg21/"]

/-- Packed bitset 5 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask5 : Nat := sunMask% [
  "g25/bg23/bg14/effb9g35/eg23/bg19/bg19/dg11/bfbg19/bg19/bg26/dg14/eg14/dg26/dfffffeffff",
  "ffffeg44/dg41/dfdg15/dffffdg108/eg18/bfeg22/aeg171/dfdg28/ddfdg352/eg61/9ffdfbg12/bbff",
  "fbg19/efffbg11/bg12/bffeg20/bffeg143/dg19/bfffffffeg29/bfdfdfeg46/bfffffffbg16/bbg22/e",
  "g22/eeffffffbg21/afeeg171/eg10/eeffafffffffafffefbfffbffeg30/eg20/bg19/bffbg41/bffefff",
  "fffffeg76/dfffffffffbg29/bg40/bbfffffffdg14/bbg22/ddfffdffffffbfbfffff9ffdffbffffafeg2",
  "2/aeg40/eg21/efffag11/bfbfffffefffefffffeg61/eg47/efffefffffeg19/eg138/bfffbff9g16/baf",
  "fbg19/dfffdffffffffbffbffdg52/bbffbffdg16/bbfbbg32/bffbg54/"]

/-- Packed bitset 6 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask6 : Nat := sunMask% [
  "g14/ccffff9ffffbffeg20/bg14/eg11/dfffafcg21/cg24/dfffffdffffffdfffffffbg17/dg11/bg41/b",
  "ffdg23/dffcg11/eg14/dg26/cfdfffefffffdfdcg47/dfdfffcfdg22/dfffffffffdfeg16/dedg10/cg10",
  "/dg11/dg16/bfffff9ddffffffffbg10/cffcdg25/efffffffbg10/bfefffffffffdfdffffffffda8g266/",
  "dg37/eg23/effffffeg22/eg136/bfbfffffffffeg47/afffafafbfbfffffffffbfbg10/eg35/dfbfffdff",
  "bfffdfbbfffbg19/effabg10/abg10/dfbafeag107/efffffffffefeg21/eg24/df9fffffffbfffffffffb",
  "g37/bfdfdfffdfffffdfffffffffdg28/bg11/eg11/bbbg22/cg22/ecffffffbdg20/aaeeg146/effeg17/",
  "eg14/efffafffffffafffafafffaffefeffbg23/eefeg39/bffbg41/bffeffffffffeg20/eg46/dfffffff",
  "fdfffffffff9g23/dfdffd9fdg20/dffdg23/dffffffffbffdfdbffffbfffdg14/dg11/bfffffff9ffdfdb",
  "dfffcccfffffffffdfdfffffffffefeg26/efefffdfdfffffefffffffdg13/efffag11/bfafffefefffefd",
  "ddf9ffffffffeg48/dddfffffefffffdg33/ddfdffffcfffefeg21/cdg136/bffbff9ff9ffdffdff9ffdfb",
  "bffbg19/9fffbg11/bfbdfffffbfffffag23/dg20/bffdfddffdffdfbff9dfbffbbg34/ebg25/cg28/"]

/-- Packed bitset 7 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask7 : Nat := sunMask% [
  "g14/ccffff9ffffbg38/effb9fffffffdfffafcg21/8g23/bdfffffdff9fffdfffffffbg17/dg11/bg41/b",
  "ffdg23/dffdg11/eg14/dg27/ddfffefffffdcfcg44/dfddfdfffcfdg12/eg17/dfdfffffffffefffffdff",
  "dfdffffffdg42/bg18/bfffffffffcffcdg25/eg18/bfeg22/8g266/dg11/dg56/eg284/bdffdf9ffffffb",
  "fffdfbbfffbg22/abg10/abg10/dfdefccg19/bffeg143/dfdg17/bfffffffeg29/dfdfdfcfffffffdg38/",
  "bffffffffdg14/bbbg10/cg29/dfdffecffffffbdg20/afeeg146/eg24/eg10/efffafffffffafffafbfff",
  "bffeg51/bffffddg13/bffbfffffdffdg32/9ffcfffffdffcg45/9fffffdg15/dffffffffdg28/bfffffdd",
  "ffdbbdg20/dfddg14/bbfffffffdffffffff9ffffdbbfffffffcg14/dg11/bfffffff9ffdfd9dfff8ecg22",
  "/aeg26/efcfffdfdfffffefffffffdg13/efffag11/bfbfffffefffcfdfef8g61/efffffffffdg33/ddfde",
  "fffcfffefeg19/dfcdg139/bff9ffdffdffdff9ffdfbbffbg23/bg11/bfddfffffbfffffag23/dg16/bfff",
  "bfffffdg10/9dfbffbbg35/bg54/"]

/-- Packed bitset 8 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask8 : Nat := sunMask% [
  "3d6f8f1d22f2ff64cg13/1f2fc29f61831f328affffff1d32a2fffaa2fffffffd6ce63d2f8fffffff3f2fa",
  "2bdb1933f2fafffffff9de8aaffffff29f2f06d44ff3d17d1ffffffa98fcf2f22e22bf0c82df0c2ad40e06",
  "ff6effffffff90ce0390fcf2d08c2af3fe2ffffff2b00c1ffffff296fc0494fff4962f87f77ff09f4f9fff",
  "fff0bfffa0f00fb8b10f8fdfffe1d0ff86ff6feab26faf9f8fcb9c8ff1d11f92f2ffa4f45fc2b00f9fffff",
  "f096ffa19ff8f1b3ff0ffffff19fc81ffffff190fc01f6082ffffff1ff5f79da9af3bf2a29bf180fd5ce43",
  "9018fffffff3b6fa23b33af3b0091ffffff1944a00f4fff8faaff5f66cf8ff48fffffff4f4fcfff048ffff",
  "88fffff8f4f00af2ff6af8f0f9fff08ef3f24ff0f058f2f6fbf2f018f3f088fffffff0f408fffffff1922f",
  "05d44cf1d0491ffffff190fc07f62affb1f883ff2e23f22a23bf2f29df490ff19f13901ff5f008ffbafabd",
  "98f88g12/1954804f4fdfffffff4df4df4d45dfffffff4d4fdfff44dfcfdcdf4df6df4d45ff7ff6fffd44d",
  "ffdccff7dc4df4dfcdf6f6fff4d45df6f44ffffffff4d44df19ff9f19bff1ffffff098f9fffffffcdcfd40",
  "f8f9f0f9f9c0dffb22fbffa3bffb3898f90fbbfffb98fbf4d9ff0ffffff0baf902fff91ffffff09ef9009f",
  "f8f09f2f04df4cf19f5a1ffffffadffd8ffffff3bf2ea4df4cffdf0a12bf2a2f9f0a0f9ffe839f08faff2a",
  "36bfff219f180fbf095ffffff19f0f889df8f0932f04d54cf5d54c5ffffff099fc2g12/0df082fdf0a0fff",
  "fffa93080fd5ce43b32af0d1098ffffff09f191g12/095080fbefaf2b22f76f6fefabafabffffff3b2fe32",
  "f22a32bf2ab2ff3a32ff2ababf2a3af22f3fb6aefffffff2f2fa32b2faf6b2ba3ffbaabffffffbb6ff3abe",
  "fafabfaffefefffabaeabffffffabafeaaffaafabbabaeffeefafafaaeffeefabaaaffbaaeaffeeefafafa",
  "aefafeaffabaaefeeefffffffbbebaag120/896fcf892ff8cf65cf8924c9g24/cdf0ca8f2feaabffeaffff",
  "fff928e8bba2ef8d20ccfb3ffb8925c8ab32ebffffffc960c88ddf8f1926f16df6cg13/0f0fcf0f02f20b1",
  "2f80df2860d06a02bf2afeb22a2f9fae2b91a8f2d0f802b2faf2f0390g19/9ff8ffdaaf8fffffffdccedff",
  "fffffbbfebff9f9bfb98fffdf88aff8ca8fffaaaf98888f988f8ff888ffffffffbbfaaf98988fb888fffff",
  "fffdca8899ff9f8faafacdeccffbaeabffffffffefcd8faa8f8bbc989df8fa8da8a8afffba89afa8fdecfc",
  "f9a88fcdf88fabafaa89ad88abaaabffffffc9e98f5d5fff1933f35d55df3b37b3ffffff1f1fdf1f11931b",
  "f1b9fffffffd11b13bfbb3991191f91fff39119f1d9f913bffb3ffffff3b1191ffffff7f7ff74d4fcfffff",
  "ff4d44cfff44c5ffffff4dffe45fd5d7ff5ccd4ff4c64df4e47ffef6cf44c5ff6ee67d5ddf4f44d47ffff7",
  "ff55d56ffcc5ffffff5d55d7cd6fcf89a6f0cd46fff90681ffffff89ffc0ffffff8b16898df2828d2aa0ab",
  "f2b29bdb99f90ae0fd57df8df280ab2fa2d99391ab028fffffff8946c0fffffffd77f5dddddfff55d5ffff",
  "ff3b1fd11f11933b11999df99b1f11f13bf3b39935d1g12/3d19f17f7g10/b9f91ffffff1b51911fcfff1f",
  "a2f05fc4ff1f85f1ffffff9f8ff25fd5f73f92f85ff0f61f80f23ff2fa9f80f0ff88f03ff2ff1f80f03fbf",
  "f25fc5f47f80f1ffffff5fc4f4fbff8f09f2f0cdf4cf09f49fffffff49ffc01ff193cbf8a80dff820df0a8",
  "fbf2a2fbf2a2f9f8e039f48f0df0a2abffaa09ff802ff081g132/"]

/-- Packed bitset 9 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask9 : Nat := sunMask% [
  "1d6f8f1d22f2fd64cg13/1d2fc21f21831f308affffff1d30a2fff2a2fffffffd6ce63d2f8fffffff3f2fa",
  "21d31933f2fafffffff9de88affffff29f2f06d44ff3915d1ffffffa98fcf2f22e22bf0c82df0c22d00e06",
  "ff6effffffff908e0390fcf2d00c02b3fe2ffffff2b00c1ffffff294fc0094fff0922f87f77ff09f4f9fff",
  "fff09fff80f00fb0b10f8fdfffa0d0ff86ff6feab22faf9f8f8b988ff1d11f92b2ffa4f45fc2b00f9fffff",
  "f094ff819ff8f193ff0ffffff19f481ffffff190fc01f0082ffffff1df1f39d89af3bf2a299f180fd5ce43",
  "9018fffffff3b2fa23b33af3b0091ffffff1940800f4fff8faaff4f44cf0ff48fffffff4f4fcfff008ffff",
  "88fffff8f0f00af2ff2af8f0f9fff08ef3f00ff0f018f2f2fbf0f018f3f008fffffff0f408fffffff1922f",
  "05d44cf190491ffffff190fc03f22affb1f883ff2a23f22a23bf2f299f090ff19f13901ff1f008ffbafab9",
  "98f88g12/1950804d4fdfffffff4df4df4d45dfffffff4d4fdfff44dfcfdcdf4df4df4d45ff6ff6fffd44d",
  "ffd4cff7d44df4df4df6f6fff4d45df6f44dfffffff4d44df19ff9f19bff1ffffff098f9fffffff4dcfd40",
  "f8f9f0f9f980dff922fbff23bffb3898f90fbbfff398f9f0d9ff0ffffff098f902fff91ffffff09cf9009f",
  "f8f09f2f04df4cf09f581ffffff89ffd8ffffff2bf2aa4df4cffdf0a12bf2a2f9f080f9ffe839f08f2ff2a",
  "32bfff209f180fbf091ffffff19f0f089df8f0932f04d54cf4d54c5ffffff091fc0g12/0df082fdf0a0fff",
  "fff891080fd5ce43b32af0d1090ffffff09f191g12/095080abefaf2b22f36f6fefabafabffffff2b2fe32",
  "f22a32bf2ab2ff3a32ff2a32bf2a3af22f3fb2ae3ffffff2f2fa32b2fa32b23a3ffbaabffffff3b6ff3abe",
  "fafabfaffefefffabaeabffffffabafeaaffaafabbabaeffeefafafaaeffeefabaaaffbaaeaffeeefafafa",
  "aafafaafbabaaefeeefffffffbbebaag120/896fcf892ff8cf65cf8924c9g24/8df0ca8d2fe8abffeaffff",
  "fff928e8bb22ef8d20c8fb3ffb8921c8ab32ebffffff8960c889df8f0922f14df6cg13/0f0fcf0f02f20b1",
  "2f80df2820d02a02bf2afab22a2f9fae039128f0d0f802b2faf0f0390g19/9ff8ff9aaf8fffffffdcccdff",
  "fffffbbfebff9f9bfb98fffdf88afd88a8fffaaaf98888f988f8ff888ffffffffbbfaaf98988fb8889ffff",
  "fff9c88899ff9f8faaf8cdeccffbaeabffffffffefcd8fa88f8bb8988df8fa8da8a8afffba89af88fdecfc",
  "b9a88f8df88fabafaa89a988abaaabffffff89e98f5d5fdf1933f15d55df3b37b3ffffff1f1fdf1f11931b",
  "f199fffffffd11b13bf3b3991191f91fff39119f1d1f913bffb3ffffff3b1191ffffff7f77f74d4fcfffff",
  "ff4d44cffd44c5ffffff4dffc45f55d7ff54cd4df4c64df4e46ff6f6cf44c5ff6ee67d55df4d44d47ffff7",
  "fd55d56ff4c5ffffff5d55d5cd4fcf8922f0cd46fff90681ffffff89ffc0ffffff8b12898df2828d02a0ab",
  "f2b2999b99f90ae0fd57df8df280ab2fa2991391ab028fffffff894280fffffffd77f5dddddffd55d5ffff",
  "ff191fd11f11931b11999df99b1f11f13bf3b3991191g12/1d11f17f7ff7fffffffb1f91ffffff1951911f",
  "cfff1fa2f05fc4ff1f85f1ffffff1f8ff05fd5f71f90f81ff0f21f80f03ff2f29f80f0ff88f03ff0ff1f80",
  "f03fbff25fc5f43f80f1ffffff5fc4f4f9ff8f09f2f04df4cf09f49fffffff09ffc01ff1938bf8880dff82",
  "0df0a0fbf2a2fbf2a2f9f8e039f08f0df080abffaa09ff802bf081g132/"]

/-- Packed bitset 10 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask10 : Nat := sunMask% [
  "ffffffffbbffff75dg18/7df75d7dfbf9fffffff1f33bffffff7ffffffff7fff7fffbfffffff3fbfbfbfb1",
  "b77f3g22/bf2f66f44ff3f5fdfffffffa9dfcf6ff7e6ebf8cf6ff0e6ad42ef6ff6effffffffb0ee63f3fff",
  "3f1dd7ffffefffffff7b28f7g19/beafe7f7fff7bf7ffffffffdbffff5f5dfffb98fdg18/ebaffefffcfcf",
  "fc8ff7f11fd6f3fff6f67fefb1dfdg140/aaffff6ecffffddfffffffff4fcfff6feg22/effff9f9fff4cef",
  "ff2cffff1ddfff7g11/0g21/7bfaf67f7fff3f7g13/ee7fffefffffff3ffae6ffffffbbfafebfffbefffbf",
  "73f7bff7f7bbffbffaffbffaeg149/7ffffffffdfdg15/cfdfffdfddfdfff6g11/7ffcffdffffffffcg17/",
  "eff6fffff5g18/6bfaff4df4df9bfdffffffffag12/bfaffcdf6fffdf2b52bf2b7fffcbdfbfffdffffffbf",
  "f3f7fbfffff9f1b5fbf8f5g24/4ff4cf7ff7ffffffff5dffc7g21/aadffffffaffeaffffde53ff2bf3ff1f",
  "dffffff29f1b5g25/b22f7ff6feffbbg10/b6feffff7f7fbfaaffff3a7fff2bffbffafffaeffff6fefffff",
  "ffffbfbffb3g34/bfaffffeg17/efeefffffffbbabffffeefffafaffffeeffffffffbbaeeffeeffffbffff",
  "fbfefffbbbfffeeg140/ebffffefffffbg32/bffbfffffeffffeg25/bffffeffffeebfag21/b2ffffdg16/",
  "9f4fffdf4ffffbbffdbffffe9d0ffcfbfffffbaffefbfffebfffffbf5ffdbf7fffbfaffeg26/bbg11/dfff",
  "ffffffbffffffffdffbb8fffff9aeffafbcfffaaefffc8cfba8fcffbfbffffffffbbfeff9a9fcfbf8g140/",
  "7b3ff75df5dffb37ffffffff1f5fdf5f55d7dbfdbdffffffff33b73bfbb79f9d9dfb1fff3f31fffffffffb",
  "ffbg45/55ffffffff6ffff5ffd5ffffdcfd6ff5f6fff6f4ffffffefccfdff7ff77f5dff7f5df7ffffffffd",
  "5f76ffcf7g18/efeffecdffffffdfdfffffff8fffdfffffffcfdf8d8dffaeg10/bf9fdf9dffefeeffffffb",
  "fff9dffffeffddfbdg26/7ff7fffffffff5dfffffff7f5fd55f55d7ffdffdddfdff5fd7f57ff7f7dffdfdg",
  "12/7f7ff77f7g11/dff5g138/6ff3f6cfffcf1ff7dfffffff49ffdf7ff7f7cbffad8dffa60dfbecfff7fff",
  "bffaeffffe63ff7bfbff3b7afffaf6dffe47ffbf5g132/"]

/-- Packed bitset 11 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask11 : Nat := sunMask% [
  "g16/dg22/ddfffffdg82/efeffceffffdfdfffffffffdfcffffffffbffdfffffeeffdffffffeefffffffff",
  "ceeeg16/efffffffffecg23/efffffffffbg23/b9eg21/bbg12/eg166/beffffeedg15/cfdg35/dfffffff",
  "ffaeg22/cg275/dfdg17/dffffffffdfffeg26/cg17/eg30/effeffefffbg10/eg12/bfeffeg11/effebff",
  "fffbg26/bffbffbg28/effecg13/dfffcg31/afffbffffdffbfffbg13/afffbg28/effffefeg17/eg10/ea",
  "fffffag11/afffffffffefeg52/effffeg17/effefffffffffebfffffefffbffffffeefffffffffbeeeffe",
  "g13/efffbfbffffeg140/efffffeg47/effffeg30/efffffebfeg27/dg16/dfcfffdffffffbbg10/d9ffcf",
  "ffffffbaffeffffffbg17/bfag29/bg12/dg22/bcffffffeeffbffcfffeaeffffacffaffcffbg24/cg147/",
  "dg22/dfffffdbfffdg12/bfffff9fdffdffffffbg61/ddffffffffeffffdffffffffdcfdeffffefffffcff",
  "ffffffcffdffffffffddg20/effcg26/edffffffdfdfffffffcfffdfffffffcfdf8dcdffeeg10/bf9fdf9d",
  "ffefeeg16/efffffbg40/ddfffffffffdfdddffddfffdffdg18/dffdfdg32/dffdg138/efffffffffcf9ff",
  "fdfffffffdfffdfffffffcbffadfdffaefdfffcfffffffbffaeffffeebfffbfffffffefffefefffeffffff",
  "dg132/"]

/-- Packed bitset 12 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask12 : Nat := sunMask% [
  "g16/dg23/dg88/efeffceffffdfdffffffffddfcfffffeefffecffffffefddffffffeeg10/eeg17/efffff",
  "ffffeeg25/eg35/dg20/effefffffcffeg26/dg164/dfdg69/dg26/eg28/eg10/eeeg17/eg22/efffffeg1",
  "59/dfdg30/eg14/eg38/dg18/effeffeffedfdg11/eg14/effeffefffdfffdeffffffffefffffffdg29/dg",
  "24/effeeg13/ddffeg31/effefffffffdfffeg167/effffeg17/efeefffffffffefffffeeg10/eeg10/eee",
  "fffeg12/eg10/eg140/efffffeg47/effffeg30/eg55/cfffffdg15/dddg11/eg29/eg61/dg18/dg17/dg3",
  "02/dfffffffffeffffdfffffffffefdeg10/dffffffefeg11/dg21/effeg26/edffffffffdg11/dfffffff",
  "efffcdefffeg21/efeg17/eg276/eg19/dg14/edfffffffdfffdg11/eg22/eg12/dg132/"]

/-- Packed bitset 13 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask13 : Nat := sunMask% [
  "g14/7fdg18/7ff77dfffffdfffffffff7ffffffff7ffffffff7g54/6f6ff46ffffffdfffffffffdfcffff7",
  "e6fffbdfffffffff4feffffeefffffffff8eefff3fffff1fdg15/eag35/7g16/5fffff9bfdg20/bg11/dff",
  "ffff3ffff7fffff77g272/7f7fff3g17/7fffefffffff3fffe6g17/efffbff3ffbg12/effffffeg160/dg2",
  "3/ddfffff6g14/eg32/eg27/eff5ff6df9g26/bg13/5bff2f7fffeg14/bg14/3fffffafdg24/5fffff7ff7",
  "ffffffff5fffeg23/afffffffbffeffffffff3ff2bf7ff7g11/3g28/66ffffefeg15/6feffff7g12/ag11/",
  "afffeeffff6fefffffffffbfbfff7g36/eg24/eefffffffffbbfffffeg10/eeg10/eeffffeg12/effffbff",
  "fffeg152/bg35/bg73/6g23/4fffff4fffffbfffbfffff9f0g11/afffffffffbfffffbf5fffff7fffffeg6",
  "1/dfffbbffffffafffffbdfffbaeffffffffafffffbg24/ag289/5g11/dfffff6fffff5g14/7fffff5ffff",
  "f7g11/dg55/dg11/9dffffeg11/bfbg17/bfffbfffffffffdffdg267/7f7ffffcf3ff7ffffffff5fffff7f",
  "f7f7dfffbdbfffb71fffecfff7fffffffeffffff3ff7bfbfffbfffffeffffffcg138/"]

/-- Packed bitset 14 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask14 : Nat := sunMask% [
  "g40/dfffffdg87/ceffffffdfffffffffdfcfffffeeffffefffffffffdefffffeefffffffffceeg17/efff",
  "ffffffaeg58/9g23/bg11/dg11/bg529/dg23/ddfffffeg44/eg36/effbg26/effeffffffffeffaffeg41/",
  "eg26/cffeeg13/dfffeg22/effffffffaffeefffffffbfffbg13/ag37/eg17/efeg10/eefffffaffffefff",
  "fffafffeeffffefeg57/eg17/efeefffffffffebfffffefffbffffffeeg10/eeffffeg10/bfefffbfffffe",
  "eg146/efffffbg35/bfffffeffffeg30/effffffffeg44/9fcfffffcfffffbfffffffff9f9g11/afffffff",
  "ffbg17/bg67/beffffffaeffbffcffffaeffffffffafffffbg11/bg12/eg146/dg17/9fffffffdfffdffff",
  "dffffffffbfffbfffff9fdffdffdfffbfbg69/effffdfffffffffefdeffffefffffdffffffefeefdg33/eg",
  "26/eg17/9fffdfffffffcfdffdefffeg11/bf9fdfddg22/eg47/dfffffffffdfddffdfdfffdffdg18/dfff",
  "fdg180/cfffcf9fffdfffffffdg11/cfffadffffbf9ffffcg18/bfffbfffffffafffafeg143/"]

/-- Packed bitset 15 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask15 : Nat := sunMask% [
  "ffffffbff3f3ff75dg13/5f7ff79f75dfdfbffbg15/bb7ffffffff7fff7f7fffffffff3fbfb3ffb9bfbfff",
  "bg22/7f77f55ff7f1fdfffffffffdfdf7ff7fffff9db7ff3fbff5ff7g14/9dfb7f1fffff9fd7fffff3ffff",
  "fffff9dbg21/bfag23/eff8ffffff9f8g17/effeffefff9fcffc9fffff9f9fffffeffeffeffc9f9g18/bff",
  "ff3ffffff9fffdfffffff5fffc43ff7bfffffff7ffff79fffeffffff6fff7f6ffffefbfffbfffffff7ffff",
  "6ffffefbffb9bg33/ddfffffffffdfdfff9dbffff99g17/bg15/bdffffbddfffffbfffffffffdf9g22/2f2",
  "5f5fdg19/7ff6afffffff7ff2e27f7fa2fffffffff6f6ff59f37fd1ff7ff4ffffffabffdfaag30/6ffffff",
  "f7fffffffffeg17/efffff6f7g11/7fffffffff7g13/7fffff7fffeg35/5fdfdfffffffcfcfd4efefffdfd",
  "fdg18/7efeg32/cefffddg21/eff4ffcdf9ffdffffffffeg14/affeff6ffffffbfafffbffff6g14/afffff",
  "7ffffffff9bffff89g19/aff2ff4ffcff7ff7ffffffff5fffeg13/6ff6eg13/eff6fffffdfd3ff2bf7ff4f",
  "dfffffffff9f9g147/ag24/eefffffffffafffffeefffffaefffefffffefffffbeefffeffffffafffffeef",
  "ffbbffffeeg139/afffffcffdcf9ffddg31/9fffffeg17/bffeffaffcfcg10/e8affeebg18/bfffffefffc",
  "g15/4fffaf4fffffdfffag11/afffffef6fffffffffbfffbfafcf8faf7fafff4fbg28/afafffffffffdg16",
  "/bfdfffb8fffffbfffffff9fffafaffffffffbff9ffb9g10/bffbffb9f9ffefeg49/dg22/dg17/dg23/dg1",
  "50/cf4fcfff5fdfffffff4ffff4ffdfdffffffd6fffe64fffe4ffffffef6ff7ff7ff77f5fffffcff6fffff",
  "7ff5fffefffcdg18/affffbefffffffffdg11/dg11/89afffa3ffffffefffbfffffffff2fe1ff7fffafffa",
  "7fffff7ff9fb9ffcf8g139/bff2ffffffff9f9dffffffffdfefff5fd5fffffeff7ff6ffff8fffbff2ffffe",
  "6ffffc9ff3ff3ffff82ff3fbfffffcdffffccg23/3f6fff4cg13/cg11/dff8acafffb78fffecfff6fefff6",
  "f6ffffffbff6bfaff1afafffafffffffaff88dg132/"]

/-- Packed bitset 16 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask16 : Nat := sunMask% [
  "g14/77g16/7ff7df75dfdg22/7ffffffff7fff7g11/7ffff7fffdg29/7f7ff77ffff5fdfffffffffdfdfff",
  "f7fffffdfffff7ffff5g18/dffff7fffffdfd7fffff7g35/eg33/dg22/effefffffcffeffffffdfdffffff",
  "ffeffeffeffdg164/dfdfffddfffffdg35/dfffffddg42/67f7g21/7ffeefffffff7ffee77f7ff7fffffff",
  "ffef6ff5ff77fddff7fffffffffefffdfeeg30/6g41/7f7g11/7fffffffff7g13/7fffff7fffeg35/5fdfd",
  "fffffffcfcfd4efffffdfdg20/7efeg32/eeffffdg21/efffffeg29/efffff6g17/6g29/dg32/6ffeff7ff",
  "7ffffffff5fffeg31/eff6fffffdfd7ff6ff7ff5fdfffffffffdfdg172/eefffffffffefffffeeg10/efff",
  "ffeffffffeefffeg12/eeg150/efffffefffeg43/eg39/eeg34/eg77/eg46/dg18/dffffcg13/dg17/dfff",
  "dg298/5fdfffffff6ffff4ffffdffffffd7fffe7fffffdffffffef6ff7ff7ff77f5fffffdff7ffffffff5f",
  "ffeg29/efffffffffdg11/dg11/edffffefffffffeg13/efeg21/dffdffeg153/dfddffffffffdfeg12/ef",
  "ffffeffffdg11/eeg28/cdffffceg23/7f6fff7eg29/ecfffff7fffffdfff7fffff7f6fffffffff7fffff7",
  "ffffffeg12/dg132/"]

/-- Packed bitset 17 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask17 : Nat := sunMask% [
  "g134/7fffff5g11/dfdg21/dg101/eg29/eg11/eg17/efffffeg269/7g25/eg11/eg21/5fffffdg13/efff",
  "dfeg157/dfdfffffffffcfffdfefffffdfdg21/efeg445/eg17/eg35/efffffeg151/eg53/eg23/eg15/eg",
  "55/eg23/efffffeg17/efffefefffeg65/dg63/eg275/dfffffffffcfffffffffdfffffff7fffefdg19/7f",
  "ff7fffffffeg11/5fffeg23/eg27/dg17/efffffffeg13/7fffffffffefffeg15/eg153/dfdfffffffffdf",
  "efffdfdg17/dg11/eg29/cfffffcg31/eg71/efffffeg145/"]

/-- Packed bitset 18 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask18 : Nat := sunMask% [
  "g30/7fffffdfffdfdg35/7g11/3g11/bg31/7fffff1fdfffffffffdfdg21/5g17/dg31/dg51/9g41/dg57/",
  "dfffdfffffffdfffdg19/dg47/bg177/eg11/eg16/eg10/dg13/efffdg159/dfdfdfffffffdfffdfffffff",
  "dfdg23/eg37/dg22/effffffff9g50/eg14/bg20/edg287/eg17/eg28/eg12/eg163/9fffdg31/9g81/eg1",
  "9/bg11/bg35/bfffffffffeg34/eg30/dfffbg59/efeg267/6fefffdfdfffffff7fffffffffdfffffff7ff",
  "feg21/7fff7f5fffffeg11/5fffffffcg47/dg17/eg31/bg19/efcg151/9f9fffffffffdfeg23/9g11/eef",
  "fffdg11/8eg10/cfffffceg29/eeg25/dfffffbfffff9g35/bfffefffffffbfffeg133/"]

/-- Packed bitset 19 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask19 : Nat := sunMask% [
  "g14/7fdg18/7df77dfdg20/bb7ffffffff7fff7g11/7ffffffffbg29/7f7ff57ffffffdfffffffffdfdfff",
  "f7fffffbdfffffffff5g17/9fffff3g24/bg52/dffffffbg34/dffffffbfdg17/dg264/7f7g21/7fffefff",
  "ffff7fffe67f7fa6fffffffffef6ffdbff7fdbg12/efffdffeg160/dg21/dfdg18/7ffeg32/cfffffdg21/",
  "eff5ffedf9g26/bg14/bffffffff6g14/bg14/bfffffag263/eg24/eefffffffffbffffffeg10/eg11/bef",
  "fffeg12/effffbfffffeg152/bg35/bg97/4fffff4fffffffffbg19/6fffffffffbfffffbfdfffff7fffff",
  "6g61/dfffbbg13/dfffbfeg14/bg301/dfffffff7ffff4ffffdffffffd7fffe6fffff5ffffffff7ff7ff7f",
  "ff7f5g17/dffffffffdg46/dg11/9dffffeg11/bg19/bg19/cg264/7f6ffffcg13/dg11/dfffbdbfffb79f",
  "fffcfff7fffff7f6ffffffbff7bfbfffffffffeg10/bg134/"]

/-- Packed bitset 20 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask20 : Nat := sunMask% [
  "ff7g11/6g17/6ff6ff7g26/7ffffffff6g17/7ff7g33/7ffff57ffff1fd5ffffffffdfdffff7fffffbddff",
  "ffffff5g17/9fffff1g11/3ff7g10/ddg50/dffffffbg29/bffffdffffffbg36/eg16/ec5g11/5fff7g13/",
  "7g10/e7fff7f7ffffefffffeg16/7g154/dfdg15/dfd7g16/e6ffffa7fffffffffef6ffdbffffdbg12/aff",
  "fdffeg158/cfdg11/d4ffffffffdfddfffff6g11/7ffeffeg17/cg11/cg27/efffff6dffffffdg11/cffff",
  "fffffbg13/5fff2f6fff6f6g23/6fff3fefffaddg134/effffff6ffffefeg15/2feffff7g12/afffffefff",
  "ffafffe6f7ff6fefffffffff7fefff6fefff2bg24/bg29/eefffffffffbbfffffeg10/eg17/eefffffafff",
  "ffeefffbfffffeeg155/dg78/dg22/ag11/cg15/4fffff57ffffdbg17/2ffff66fffffbffffffbfff6faff",
  "f6fafff47g24/ag15/eeedffffffffbfffffffdfffbbffffffafffffbdfffbaeg14/bfbg11/bffffbfdffe",
  "f8g27/eeffffeeg31/efffffdfffffeffeffeffffffffeg24/eg136/6g11/6fcfff6fc7g10/e4ffffdffff",
  "fddffffe6fffff5ffffffff7g11/7fffff6ffffffff7g10/cdg16/eg15/cffdg10/dfffffffffdfddffffe",
  "fffffbfffffbg23/adffffffffdffdffef8g33/77f7ffffffff3ff7ff77ffffbbg18/b7ff3ff7g14/3bfff",
  "f7g29/effffff7g10/9g11/ag23/9ffffffaffffb7ffffcbfffffaffffa2g10/cfffffceg18/effff6ffff",
  "feeffff7dg12/cg11/dfffff7fffffcfff6eefff7f6fffffffff6efffffefffffeg10/eeg133/"]

/-- Packed bitset 21 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask21 : Nat := sunMask% [
  "g14/7g17/eff6ff7g26/7ffffffff6g20/7g33/7ffff57ffffffdfffffffffdfdffff7fffffbdg27/dffff",
  "f1g11/3g65/dffffffbg34/dffffffbg67/7fff7g13/7g10/e7fff7f7ffffeg195/dfdg17/e6g17/6ffdbf",
  "fffdbg12/afffdffeg160/dg23/ddg17/7ffeffeg29/cg27/efffffedg46/efffff6g35/eg143/6ffffeg1",
  "7/6feffff7g12/ag11/afffe6ffff6fefffffffff7fefff7fffff6g55/eefffffffffbbfffffeg10/eg17/",
  "effffffafffffeffffbfffffeg235/dg34/cg15/4fffff5fffffdbg17/2ffff66fffffbffffffbfff7faff",
  "f7fag46/eeg17/dfffbbffffffafffffbdfffbaeg14/bg13/bffffbfdffeg74/dg202/cg11/e4ffffdffff",
  "fddffffe6g14/7g11/7fffff7ffffffff7g11/dg46/dg12/dffffeg11/bg23/ag280/6fffffeeffff7g25/",
  "dfffff7fffffcfff7fffff7f6fffffffff6ffffffefffffeg145/"]

/-- Packed bitset 22 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask22 : Nat := sunMask% [
  "g134/5fffff1fdfffffffffdfdg10/bdfffffffff5g17/dg17/3ff7g10/dg51/dffffffbg29/bffffdffff",
  "ffbg54/dg12/7g17/7g11/7fffff7g182/dfdg15/dfdg17/e6ffffb7fffffffffef7ffffffffdg13/afffd",
  "ffeg158/dfdg11/deffffffffdfdg18/7ffeg32/eg27/eg59/eg35/edg142/effffffeg15/7feg17/ag11/",
  "bffffef7g20/7fffff7g55/eefffffffffbffffffeg41/eefffbg162/dg129/4fffff5fffffdbg17/bffff",
  "6g25/afff4g61/dfffbbffffffbfffffbffffbbg29/bffffbffffefag267/6fcfff7fdg12/6ffffdg11/e6",
  "g26/7fffffeffffffff7g10/cg47/dg17/eg51/efcg153/9g11/eg23/9g17/dbg10/aag10/cfffffceg29/",
  "eeg36/7fffffefffffefffff7fffffffffeg12/eg11/eg133/"]

/-- Packed bitset 23 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask23 : Nat := sunMask% [
  "g32/eg41/6g59/5fffffffdfffffffffdfdg11/dg27/dg17/3g13/dg58/bg29/bffffdffffffbg53/ef7g1",
  "1/7g17/7g17/7ffffefffffeg189/dg20/effffbg10/eg10/dg13/affffffeg203/7ffeg20/eg11/eg27/e",
  "g59/eg35/edg142/eg22/7feg17/ag11/affffeg22/7fefff3bg54/eg10/bbfffffeg41/effffbfffffeeg",
  "155/dg129/5g11/dbg17/bffff6g23/6fag46/eeg21/bbffffffafffffbffffbag29/bffffbffffefcg267",
  "/6fcfffffcg11/e7g10/dg39/effffffff7g10/cg47/dg11/dfffffeg219/eg23/9g11/bfffffcbg10/ag1",
  "1/efffffcg30/eeg36/7fffffeg11/7fffffffffeeg11/eg11/eg133/"]

/-- Packed bitset 24 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask24 : Nat := sunMask% [
  "ff7g29/eff7g29/7ffffffff6g20/7g38/57ffffffdfffffffffdfdg10/bdg27/dfffff5g11/3g13/ddg57",
  "/bg78/eg18/dg29/7g10/effff7f7ffffeg22/7g193/eg20/dbffffdbg12/afffdffeg191/6g11/7ffeg32",
  "/cg41/dg35/7fff6f7fff6f7g27/7fefffefdg134/eg11/eg17/2g19/ag11/afffe6ffff6feg11/efff6fe",
  "fff2bg54/eg10/bbfffffeg35/bfffffeffffbfffffeg235/dg22/ag27/5g11/dbg17/2fffff6fffffbfff",
  "fffbfffffbfff6faffff7g52/bg11/bbffffffafffffbdfffbag15/bfbg11/bffffbfdffefdg27/eeg37/e",
  "fffffdffffffffeg173/7g11/6fefffffe7g11/7g16/e6g41/7g47/dg10/dg17/eg48/dg39/7f7ffffffff",
  "7ff7ffffffffbbg18/b7ff3ff7g15/bg167/eeffff7dg12/dg17/7fffffcfff7fffff7f7fffffffff6ffff",
  "ffefffffeg145/"]

/-- Packed bitset 25 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask25 : Nat := sunMask% [
  "ff7fdfffffffff7eg16/efe6g10/dg18/7ffffffff6fefffffdfffffffff6fe7ffffffff7g29/46fffff7d",
  "fffffffffcfcg10/7fdffffe6ffffeffffeefffffffff0effff5ffffffacfff3g11/02f5g14/dg41/dbfdf",
  "fffffffdffdffffffffbg11/dg11/bfffffdffdg50/6fe6g17/7fffffffff6e6ffffceff7eefffeg11/6fe",
  "7ff77ffff6ef7g154/dg11/dfffffffff9g25/dffffbffffdbg10/bfbfff9g145/dg17/dg23/ddfffff6ff",
  "fffeffffffffeffcg29/efffff5g16/eg10/ecffff7g13/efffffffff7ffffffefffffe5fff6e6fff6e5ff",
  "ffeg22/7fefff6f5g16/bg10/7fffff7g36/bg10/7g11/3bffff7g11/3g22/eg11/6g17/6g12/7ffffffaf",
  "ffffbfffffafffa6ffff6aeg11/afff6fefff6bg54/eefffffffffbbfffffeg11/eg16/effffffafffffef",
  "fffbfffffeg136/7g11/7g41/3g41/3ffdff3bg16/dg12/6g16/4g11/1bg10/0ffffff2ffff26fffffafff",
  "ffag10/2ffffff7g64/bbffffffaeff8facfffbaeffffffff8bffff9g11/bfaffffbfcffcag28/efeg30/d",
  "fffffefffffdfffffeffeffeffeeffffeffffffeeg16/eg16/5g13/dg15/5fdg11/bdffffffff9fb5fffff",
  "7ff5ff5ff1fffffbfdg11/b7ffffffff5ff5g14/7g11/7g20/5g11/dfffff6g14/6ff5ff7fffff7g14/7ff",
  "fffdfffff5g14/efeg29/dfffffffffdfbdffffefffffbfffffbfffdfddg10/dfffff8fffffafffdffdg39",
  "/7g10/7ff7ffffffff3bbfffffbg10/3b7ff3ff7g15/bffff7g11/bg150/ecffff6dg12/4g10/bdffffb7f",
  "fffacfff7b7fff7f7fffffffff6ffffffafffffaffffffcfffff7g132/"]

/-- Packed bitset 26 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask26 : Nat := sunMask% [
  "g14/7g17/eff6g10/dg18/7ffffffff7fffffffdg51/46ffffffdfffffffffcfcg23/effffeefffffffff9",
  "eg11/acfff3g11/aeg16/dg42/bg22/bg23/bg59/efe6g27/6f6ffffcfff7eefffeg13/e7ff77g384/dg17",
  "/dg23/dffffff6g14/effcg29/eg33/efffff7g13/eg27/6f6g33/7fefffeg18/bg10/7fffff7g36/bg22/",
  "bbffff7g11/3g22/eg11/6g17/eg19/ag11/afffeeffff7feg11/afff7feg59/eg10/bbfffffeg11/eg16/",
  "eg12/effffbfffffeg256/dg29/cg11/bg11/8g11/ag23/7g71/bfffffffaeffbfbdffffaeffffffffbfff",
  "ffbg20/cfffeg30/eg42/dffffffffeffffffeffffeffffffeeg16/eg16/5g53/dffdfffff7ffdffdff5ff",
  "fffbg14/7g59/7g17/6g14/eg26/7g26/efeg29/dfffffffffdfffffffeg11/bfffdfddg10/dfffff8ffff",
  "fag46/7g13/7g219/ecffff7dg12/5g10/bfffffb7ffffecfff7bg16/effffffafffffaffffffcg138/"]

/-- Packed bitset 27 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask27 : Nat := sunMask% [
  "g14/7g17/eff6g10/dg18/7ffffffff6feg15/7ff7g38/57fffff7dfffffffffdfdg39/1fffff7ffffffbf",
  "fff3g12/bg59/bfdg20/bg11/dg74/7g17/7g10/e7ffffefffffeg22/7g215/bfffffbg12/bg167/dg23/d",
  "dfffff6g14/effeg29/efffffdg27/edg18/eg23/5fff6f6fff6f7g27/7fffffefdg146/eg17/6g19/ag11",
  "/afffe6ffff6feg11/afff7g61/eg10/bbfffffeg11/eg16/eg12/effffbfffffeg286/4g23/4g11/6g23/",
  "7g71/bbffffffafffffbdfffbaeg14/bg13/bffffbfdfffag28/eg38/efffffdffffffffeffeffefffffeg",
  "24/eg169/5g11/dfffff6g14/7fffff7g20/7g11/dg46/dfffffffffdfbdffffeg11/bg23/8g12/dg39/7g",
  "10/7ff7ffffffffbbg19/7ff3ff7g15/bffff7g162/eeffff7g25/dfffff7ffffecfff7fffff7f7fffffff",
  "ff6ffffffefffffeg145/"]

/-- Packed bitset 28 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask28 : Nat := sunMask% [
  "ff7g11/7g17/eff7g10/dg18/7ffffffff6feg15/7ff7g38/57fffff7dfffffffffdfdg45/dffffffbffff",
  "3g11/dffdg57/bg10/dffdg32/bg80/7g16/cfffffeg22/7g162/dg11/dg35/dffffbffffdbg10/bfbfff9",
  "g194/6fffffeffffffffeffdg29/eg33/edg46/6f7fff6g29/7fefffefdg134/eg11/6g17/eg19/ag11/af",
  "ffe6ffff6feg11/afff6fefff7bg54/eg10/bbfffffeg28/effffffafffffeffffbfffffeg235/dg33/7g1",
  "6/dg11/dbg10/cffffff2ffffe6fffffbg16/effffff7g64/bfffffffafffffbdffffag15/bg20/dffceg2",
  "8/eg38/efffffdffffffffefffffefffffeg24/eg136/7g32/7g17/6g14/6g26/7g28/eg29/dfffffffffd",
  "fffffffeg15/dfddg10/dfffffcg12/dg39/7g13/7ffffffffbbbg17/b7ff3ff7g15/bg167/eeffff6dg12",
  "/dg17/7fffffcfff7fffff7f7fffffffffeffffffefffffeg145/"]

/-- Packed bitset 29 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask29 : Nat := sunMask% [
  "ffffdfffffffff7g17/efeg11/dg18/7ffffffff7fffffffdg51/77fffff7dg11/cg10/7g12/efffffeg22",
  "/befff3g29/dg42/bg13/dffffffffbg23/bfffffdffdg81/6ffffffcffffeefffeg17/77g384/dg17/dg2",
  "3/dffffff6g14/effdg29/eg260/eg11/6g17/eg19/afffffbfffffafffa6ffff7eg12/afff6feffffbg54",
  "/eg10/bbg34/effffffafffffeffffbfffffeg232/bg36/7g29/bg17/2ffffe6fffffag16/eg71/bffffff",
  "fafffffbdffffag15/bg20/cfffeg73/dg15/effffeg24/eg73/dfffff7ff5ff7ff5fffffbg14/7fffffff",
  "fdffdg65/6g14/eg53/eg41/dg23/dffdg69/7g22/3bbg21/3ff7g183/ecffff6g31/7ffffecfff7f7fff7",
  "f7fffffffffeffffffefffffeg145/"]

/-- Packed bitset 30 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask30 : Nat := sunMask% [
  "fd88cffe88d8fa88c8fa8ff8f888e8f988c8ff9dd9f8f8dff8ffcafc9fecfcf8eaf988c8ffddddf88ccfff",
  "fffffcccccffaafaf98fe8ffffffffbfffdfddddcf88ccaf88cf9fddd98f8aca8f8fc8af8df88f88c9cfcf",
  "ce8f98e88ff8ef8f88cfcf9accbg11/8f8cccffaaef8f88c8ffffffefafffcddeedfcdeccccdefccedecfe",
  "cdeccffffffffdfddfefeefccdfcfdcfeeccffeeefffeeeddfeccccdeffffffffcfdeccfffeeeg16/effff",
  "ffffcceccfcccccfeccecfcccceffefeeffcfdcfffffffccfcffcdceefcfcfefdfcccfedcccfceccffffff",
  "ffcedccfeeefffdddddg12/898889e8888cac88888a8c888888888d8888g12/9ccffaffffffccfceef9aa8",
  "88c988caaaeaffffffffc8c8faaaaaa888888ffffffafafbg241/cdcecdddddddffffffceccccdccccdfff",
  "fffeffddccccccdcccfceg12/cdcceceefffeccccefffffffccdcfceeeeeeccdccfffffffeffffffbbaafe",
  "aaaaaaaaaaaaaaeaabbbbbfababbaafaffabaaaefeaefaffebaaaaafaaaffffffaebaaebbbfbfffffffeea",
  "eaeaaabaaaaaaaaffffffbfefef89888fffffff8ac88feecccfcccccf99fc8faf8ddf88888fffffff8f99a",
  "f88f8afafaabfccddcf8aac8fffffff8f8c8faafaag13/afafaf9fa88fdaa8af9aa88fffffff9bb9ff9ba8",
  "8fbfafff9aaa8fbaef8f9eb8afdff8affba89fdffecf9aac8fffffffdeeccffabaaf9aa88fffffffbfafaf",
  "fffffff88898f888fffa8c88f8899afb888aff8dd8f89899ffcf8afe98a8f9f8aaf98888fc988cf88ccfff",
  "fffffc8c8cfaabaeffeeeeffffffffbfbffd8889f88889fccccdfa8cc9fd99f9f98889ff8dd9fccccdffff",
  "fffc9aa9f8f9aff98889fc988dfccccffffffffc9ffdfffffffaaaabffffffffafaf89c8fdc889fc88f8fc",
  "ffffff9898fc8b8ffcaf8dfc88acfdffffffbfbbfffffffff999fd8cf8fcg12/8c8dfdaaaaffa888fdffff",
  "ffafaffff98af9fccefdfdfcfcffffffb8c8f89988ffbf8ff898b8f9bfeffa9c9ff998f8fa998ef89c98ff",
  "989cffffffff9c8ffcbaabfa9888ffffffffbfaffff9ac89f8af8888fc888aac88a8acc889ac88ffffff88",
  "bdf9acff8a8cbca8a8fcaaa9af88acbe8c99bfffffffff8cafccaeaeaa88fc88ffffffafafaf99bb99dcec",
  "ce9fa9cf9aaffad8a88899a888ffafd898a889dcefcf9cb8a8ffffff99a88adcfcce98ac8fffffff9eac8c",
  "fefeefdcecccffffffbfafaf99ddf9d999f9ddddfdfb9df99999f999b9fbbf9df99999f999fffb9d99f999",
  "fbfb9d99f9ddddfd99bdffffffff9f9dfdffffffb99df9ffffffbfbfff9999ffe8f8fff888f88a8cf88888",
  "f8f989f9af9df8888ff988effafd99f988f8ff8988fc8c99fff88cffffffffcc8cfcaaaafaf8a8faffffff",
  "afffffc9cf89ccefcf88cf8b8ecf8faaefbe89ff88afcfd88acff9cccfce9cdfbdb9ffbb8bdf888dff8ccc",
  "cfcfffffff9cdf8cfbffbb88cf88ffffffafefaff98af9d99f88998888fb8c8cbfbaaabb888cbf8dd89988",
  "89g18/ddccfcbdd88c999c8fffffff9d8c8cffffff9d8889ffffffbfafag121/abaaabcf88f98888889f9d",
  "99a8988899d999af9dd9888c89f8cf8a8c9fa888fcaa898888afb8fe8f8c8fffffff8f8c8caaeaaa999f99",
  "ffffffafafef89c889dcccccfddddd9acc98b9fd99g12/88c88988cf8a9cd8a8f8f8aac9c8888cd88c88cc",
  "8fffffff9dfd9dabeaaa88c888ffffffafffbf"]

/-- Packed bitset 31 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask31 : Nat := sunMask% [
  "f988cff888d8f888c8fa8ff8f888e8f988c8ff9dd9f8f8dff8ffcafc9fe8f8f8eaf988c8fdddddf88ccfff",
  "fffffcccccffaafaf98fe8ffffffffbfffdfddddcf88c88f88cf9f9dd98f8aca8f8fc8af8df88f88c98fcf",
  "ca8f98e88ff8ef8f88cf8f9accbfbfffffffff8f8cccffaaef8f88c8ffffffafafffcddeedfcdeccccdefc",
  "cedecfccdeccffffffffdfddfefeefccdfcfdcfeeccffeeefffeeeddfeccccdeffffffffcfdeccfffeeeg1",
  "6/effffffffcceccfcccccfeccecfcccceffefeeffcfdcfffffffccfcffcdceefcfcfefdfcccfcdcccfcec",
  "cffffffffcedccfeeefffdddddg12/898889c888888888888a8c88888888898888g12/98cffaffffffccfc",
  "eef9aa888c988caaaeaffffffffc8c8faaaaaa888888ffffffafafbg241/cdcecdddddddffffffceccccdc",
  "cccdffffffeffddccccccdcccfceg12/cdcceceefffeccccefffffffccdcfceeeeeeccdccfffffffefffff",
  "fbbaafeaaaaaaaaaaaaaaeaabbbbbfababbaafaffabaaaafaaefaffebaaaaafaaaffffffaebaaebbbfbfff",
  "ffffaeaeaeaaabaaaaaaaaffffffbfafaf89888fffffff88888fcecccfcccccf99f88faf8ddf88888fffff",
  "ff8f99af88f8afafaabfccddcf88ac8fffffff8f8c8faafaag13/afafaf9fa88fdaa8af9aa88fffffff9bb",
  "9ff9ba88fbfafff9aaa8f9aef8f9eb8af9ff8affba89fdffecf9aac8fffffffdeeccfbabaaf9aa88ffffff",
  "fbfafaffffffff88898f888fffa8c88f8899af9888aff8dd8f89899ffcf8afc98a8f9f8aaf98888fc988cf",
  "88c8ffffffffc8c8cfaabaaffeeeeffffffffbfbff98889f88889fccccdfa8c89f999f9f98889ff8dd9fcc",
  "ccdfffffffc9aa9f8f9abf98889fc988dfccccffffffffc9ffdfffffffaaaabffffffffafaf8988fdc889f",
  "c88f8fcffffff9898fc898ffcaf8dfc88a8fdffffffbfbbfffffffff999fd8cb8fcg12/8c8dfdaaaaff888",
  "8fdffffffafaffff98af9dccefdddfcfcffffff9888f89988ffbf8ff898b8f9bfeffa9c9ff998f8fa998af",
  "89c98ff989cffffffff9c8ffcbaabfa9888ffffffffbfaffff9ac89f8af8888fc888aac8888ac8889ac88f",
  "fffff88bdf988ff8a8cbca888fcaa89af888cbe8c99bfffffffff8caf8caaaeaa88fc88ffffffafafaf99b",
  "b99dcecce9fa98f9aaffa98a88899a888bfafd898a889dcefcf9cb8a8ffffff99a88adcfcce98ac8ffffff",
  "f9cac8cfefeefdcecccffffffbfafaf9999f9d999f9ddddfdfb9df99999f99999fbbf9df99999f999fffb9",
  "d99f999fbfb9999f9ddddfd99bdffffffff9f9dfdffffff9999f9ffffffbfbfff9999ffc8f8fff888f88a8",
  "cf88888f8f989f9af9df8888ff988effafd99f988f8ff8988f88c99fff88cffffffff8c8cfcaaaafaf8a8f",
  "affffffafffff89cf89cccfcf88cf8b8acf8faaefba89ff88afcfd888cff9cccfce9cdfb999ffbb89df888",
  "dff8ccccfcfffffff9cdf8cfbffbb88cf88ffffffafefaff98af9d99f88998888fb8c88bfbaaa998888bf8",
  "dd8998889g18/ddccfc9d988c999c8fffffff9d8c8cffffff998889ffffffbfafag121/abaaabcf88f9888",
  "8889f9d99889888999999af9dd9888889f8cf8a8c9fa888f8aa8988888fb8fe8f8c8fffffff8f8c8caaaaa",
  "a999f99ffffffafafaf89c889dcccccdddddd9acc9899d999g12/88c88988cf8a9cd8a8f8f8aa89c8888cd",
  "88c88cc8fffffff9dfd9dabeaaa88c888ffffffafffbf"]

/-- Packed bitset 32 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask32 : Nat := sunMask% [
  "ffdfdfffffffffcccfff8ffffb8feg20/bfffbg10/ebffdeeffffddfffaccg20/b8ffbg20/bddffffddf9f",
  "ffdddfbfdf9fffddfffdffffffffdffffffffdff9fffff9ffdffffbg18/ddfffffff9fbdg14/dffffffddf",
  "dfcfdeffeefeefeddg13/dg16/eg12/efddffffdcdeg46/dfddfffcfdffddfdffefefffeg17/dfeffffeg1",
  "1/cedffffffffecdg11/cdg24/dbbfdff99ddfefccffcaafffffffffcf8cdbg24/effffffbbeffcfdfdffa",
  "feg20/d88fdg253/dffffdddfffdffffffeeeffdddeffdg18/ccg22/eeffffffeg10/cg10/ecg256/9fffd",
  "fdbfdg14/9bg10/bg12/effaffffcffffffaffbff9fdffecfdefccg19/9afcdg33/efeg47/efffffefffef",
  "eg21/eg20/bf99ff9fffffffa9efdfd9ff9ffbefbg21/efffffffffdfffdfc9ffffcdefffffffffcdg10/a",
  "bffbg12/bffffffdfdfdg12/bbbffdafaffdfffdg27/dfdfdecg17/ceffdffffffaaeeg19/dfffffffffcf",
  "ffffffffdfffddffcg26/dfffffddfefdddffffdffcfffffffffdg10/ddfeg29/deffeecedffafedffacfd",
  "g13/cffaffffcffffffaffdffadfebeffffbg10/defedfffffffafcg16/bfd9fdffdg14/9bf9bffacddfff",
  "ffbg15/eg15/cfcfff9accg20/cfcdg13/dfffffdf9ffbg12/df9fff9fbdfbbffdffffffffd9fffbfffdff",
  "dffffbbfbfffddddff9bbg11/ddffffffffb9ddfbg19/bg10/aafeffabfffbffbffbbffffbffffffeeg10/",
  "afffffffbeffffbffffaaeg21/eaefbg16/dfffffffcfcfffcfdfefafefffffffdfag11/efffeg11/bf8fd",
  "fcfcfffcfdfcfcg11/cg31/dfdfddffffffffdddfffffefffcdddg30/dfddfdfffdg16/efefffffffdfcdd",
  "g133/bffffbff9ff9cfdffd9f9ffdafbfff9fdff9bffffbfffffffdfffbg11/b9ddfffafbfffbfag11/cff",
  "dffffff9ddg16/bffd9fdffddffffddfbff9df9ff99g27/effffffabfffffffefeeg14/dffddg24/"]

/-- Packed bitset 33 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask33 : Nat := sunMask% [
  "ffdfdfffffffffccffffdffffbcfeg24/bg10/efffdfffffffdfffefcg21/cg24/dfffffdff9fffdddfffd",
  "f9fffdg13/dffffffffdff9g41/bffdg14/dfffffffffdfcffeffeffeefefdg13/dg29/effdffffdcfeg46",
  "/dffffffcfdfffffdg26/dfeffffeg11/dg11/cg12/cg25/dbffdg14/ag10/dffddg67/dfcg255/dffffdd",
  "g16/dffeg21/cg23/efffffffeg10/dg10/eg281/bbg26/ag11/affbffbffffffffeffeg19/bg166/9g27/",
  "efffffffffdfffffcfffffcfefffffffffcg28/bg23/bbfffdag36/dffffecg17/eefffffffffafeeg156/",
  "eg29/ag11/afffffaffeg18/efeg29/ddffffdg14/bff9fffffdffffffbg31/cfffffdffcg43/dffffbg18",
  "/dffffffffdg13/bfffdffdg12/dddffdbg12/ddg10/ddg32/bafeffbbg10/bg23/bg18/afeg22/eeg18/d",
  "fffffffefcfffcfdfefffefffffffdfbg11/efffeg11/bfafdfcfefffcfdfefcg11/cg53/effffddg33/dd",
  "g24/efffffffdfcdg142/dfffffdffdfffffdg29/bg11/bfddg11/eg11/cg11/dg20/dg11/dfbfffdfffff",
  "9g27/efffffffbg25/dg28/"]

/-- Packed bitset 34 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask34 : Nat := sunMask% [
  "ffdg11/dcffffdfffffcfeg35/eg11/dfffefdg21/cg30/dffffffdfffffdfffffddg21/dg47/dg14/dg11",
  "/cffeffeffeffefdg30/eg20/dcdeg53/cfdfffdffffefeg21/dfeffffeg11/dedffffffffefdg11/cg25/",
  "dfbfdfffbg10/ag10/cffcdg25/efffffffbg10/afeg20/de8g260/dg13/eg29/cg23/effffffeg22/eg25",
  "6/9fffdg19/9bg10/bg12/effaffffcffffffaffbff9fdffecg113/efffffffffeg23/eg34/afefffdfffd",
  "g27/efffffffffdfffdfefffffdg11/dg11/eg16/bg23/bbbffdaffffdfffdg32/eeg17/eg10/eaeeg155/",
  "eeg10/eg18/affffeffffffafffffaffefeg18/effffffffefeg18/ddg19/9ff9ffffcddg21/eg15/efcff",
  "fdfcdg20/efcg14/dfffffffbg17/9fffdffffffffdffffffffd9fffffffdg10/bfffffddffdbbg57/bafe",
  "ffbbg10/bg12/eg18/bfffffbffffabeg21/efeg18/dfffffffcfcfffcfdfefffefffffffdfbg11/efffeg",
  "11/bf8fdfcfefffefdfdfdg11/cg45/dddfffffeffffdddg32/ddfdg22/efffffffffcdg142/bfffcfdffd",
  "df9fffffbfffdffffdg13/dg16/dddfffefbfffffag11/dfffffffffdfdg20/dg11/dfbff9ff9ff9dg34/a",
  "g26/dffdg25/"]

/-- Packed bitset 35 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask35 : Nat := sunMask% [
  "ffdfdfffffffffdccfffffffffcfeg35/eg17/dg21/cg30/dffffffdfffffdfffffddfffdg17/dg11/dg24",
  "/dg10/dg14/dg11/cfdeffeffeffefdg30/eg14/dfffffdcg55/dfdfffdg10/eg24/eg11/deg10/cdg11/d",
  "g25/dfffdg13/cbg10/cfaedg25/efffffffbfffcfdffffbg23/ccg260/dg13/effffffeffdg43/effffff",
  "eg22/cg256/bg23/bg27/affffeffffffaffbffbffffeeg113/efffffefffeg23/eg135/bg23/bfbfffafa",
  "ffdg36/eeg17/ceg10/aeeg19/dg23/ddg29/dg17/dg12/dg43/dg10/afedfffeg18/affffdffffffaffdf",
  "faffebeffffbg10/deg10/afcg16/bfddg20/bf9fffbeddg37/efcfffdecdg20/cfcg14/dg25/9fff9fbg1",
  "5/dg11/dfffffbfbfffffdfff9bbg11/dg10/9dg33/aafeffafffffffbg15/eg30/afeg21/efeg28/cffff",
  "fffefafefffffffdg13/efffeg11/bfafdfcfffffefdfcfdg11/dg46/ddfffffefffefddg32/ddfffffdg2",
  "8/cdg146/cfdffd9fffffffbfffdffffdg31/ddfffefbfffbfag11/cg10/ddg135/"]

/-- Packed bitset 36 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask36 : Nat := sunMask% [
  "ffdfdfffffffffdccfffffffffcfeg35/efffdfffffffdfffefcg21/cg30/dffffffdg16/dg29/dg24/dg1",
  "0/dg14/dg13/deffeffeefefdg13/dg29/efdfffffdcg55/dfdfffdg30/eg16/cg11/cg12/dg25/dfffdg1",
  "4/eg10/cffedg25/effffffbfeffcfdfdg25/dccg274/effffffeg46/effffffeg10/dg11/cg280/bg11/b",
  "g15/ag11/affbffbfffffeg283/bg23/bfffffag36/dffffeeg28/aaeeg150/eg35/ag11/afffffaffefeg",
  "27/afeg18/ddg22/9bfffcdffffffbg31/efcfff9fccg20/cfcg40/dfff9g22/bffffffdffffbbfffffffd",
  "fff9bg12/dfffffffffb9dg33/bafeffbffffbffffffbg23/bffffffffefffffffffafeg21/eg30/cfffff",
  "dfffafefffffffdfbg11/efffeg11/bfafffcfefffcfdfcfcg11/dg53/effffddg33/ddg34/cdg134/bg11",
  "/cfdffd9g11/dfffffbg16/bg11/bfddfffafffffbfeg11/dfffffffff9ddg135/"]

/-- Packed bitset 37 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask37 : Nat := sunMask% [
  "ffdg10/edccffedffffdcfeffdcccffffddffcffdffdfffffcdffffefeefffffffffdffffcefdffffffffc",
  "fcefffeffffdcg29/ccffffdfdfffffcfffcfcdfffdffffffcdffdfcfff9cfffffeefff8defff9eedg14/9",
  "ccfffbfefffacfdffffffffbfffeg11/cfdeffeffeffefdg16/efefffffffffcfeg14/dfffffdcdeg11/eg",
  "39/cfcfdfffdfffdcfcfffefefffffdfffffffffdfdffcdcfffefefffdfcedfedcedfeeddffffffffdfdcf",
  "fefffffdfdfdg12/af8fcdffbfffececcf8bfcefffffffcdcecdg13/cdfffffffffeeffefffafefcfdfedb",
  "aaefffffffffc9cffabafefcc8fffffffffbfbg245/dfddg13/edcdffdg13/ddffefefffcdg22/efffffcc",
  "eg15/eefffffdcg16/bfffffbfffeeeeffbbbfbfbbbfffafefffeffffffabeffeefffffefeffaafebfffff",
  "ffeebg16/ebefffaafbfeaag15/bf9fcfffffffcedccfeedccfcddfcfddfccfeffddg19/affeafafbebfce",
  "fdffbabfbg13/aaffag13/bfbfbfffefcffffffffeefcfffffff9bfffffbecffffffffdefe8ffeff8ffefc",
  "fffffeaffbec9fdffeeg14/efccg19/bg13/bffffeeefffffffffbffbffbeeeffffffffafebfffffeffebe",
  "fffffeeffbbeaffebeeffeeeg10/beafffbfbfffeeg10/bfbg121/afeffdffbfffccfffdffffff99bfffff",
  "effdfffdffc8bffdffffffffbg15/cefcfdg13/cbfffefafffeaacfdg14/9ffdfffffffdg10/b9ffff9fcf",
  "ffffffffd8bffdfffffffc9ffdfaffffdb8ffdffffff9cg10/bcdfffbfag17/bg11/bffffcfcfffefceff9",
  "afeff9ecefffffffffbdffffffaffcbcfdfffeafffffadfebeedfdbg10/cbfeffeafaffcfcfdg14/bfddff",
  "ffffffedcffffffff9af8ffbeccdffffdff8bc9ffffffffcbefdfffffff9acaffefcfffcecdffffffffebe",
  "8ffffffffcfcfdffffffffbfbfbfdffdffbfffddfdfdfffffff99fff9ffffffffdffd9fdfdddfffffd9dfd",
  "bbffff9d9dfddfddfd99bdffffffffbg12/bg10/bfffffbf9g10/efeff8efcff8dfffffdcdfdfffdffff9f",
  "fdcefffffdddfdfefeffffccfddfbdfffc9cfffffffffc9cfffeaffffcfcffffffffbfffffefffcdffffff",
  "cccfffaedf8fabefff89ffcdffffffcadffdccdfcffdfffdfbffbf8bdf8dffffefddffdfffffffbcdf8ffb",
  "ffbg13/bg17/ddcdcdffddcfffffefffddcdfffddffddfedg18/ddcdfdffffeg14/dddcfffffffffcdfdg1",
  "34/afefffbfffccefcd9fbd9ffdbf8fddfdddffffffcebf8dfdff8ffebfffffffbfbdbd9defbfffbfafbff",
  "fffffafbd8faeefafddbffdffffffbg125/"]

/-- Packed bitset 38 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask38 : Nat := sunMask% [
  "g14/dccfffdfffffcfeffffccg29/eg15/efdg21/cg29/ddffffffdfffffdfffffddg14/dffffffdg34/dd",
  "dfffbffffffdg26/cffeffffffffefdg30/eg20/dcdeg53/cfdffffffffefefffffefffffdfffffffffdff",
  "ffffcg11/dedffdcefffefdg10/dcg27/9fdfffbfffefecffdbg10/cffecg25/efffefffbg10/afeg15/ba",
  "fefde8g280/dg23/cg23/efffffeeg16/eeg141/bf9fdfffffffcedcffffdddfcddfcg31/afffafafbfbff",
  "fffffbfbfbg13/baffag23/dg11/dfffffff9bfffffffdg15/effaffffcffffffafffffffdffeeg57/eg37",
  "/eg17/efffffffffeg23/eg135/bg12/eg10/bbbg45/eefeg22/bfffeaeeg16/dg22/dffffdg35/dfdffdf",
  "fffffdg12/effffffeg34/efdfffffdffffafeffffceg17/affffcffffffafffffadfebeffffbg10/cffef",
  "fffffffefcg18/dg20/9ff9ffffccdg21/eg11/dbffefcfffdfcdg10/ecffffffffefeg16/dg22/bdfffdg",
  "17/ddg22/dfdfffd9g58/9ffdffbdfffffffdfdg12/deg18/ddfddfbdfffc9dfffffffffdddfffffffffef",
  "eg18/dfffffffcecfffffdfffffefffffffdg13/eeffeg11/bfafffafffffefddffdffffffffedfcfffffb",
  "g39/dddfffffeffffdcdg32/ddfdg20/ddcfffffffffcdg146/cefffd9g11/dffffdg13/dg16/bfffffeff",
  "fffbg17/aeffffdg137/"]

/-- Packed bitset 39 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask39 : Nat := sunMask% [
  "g15/ddg16/ddffffddfffffdg87/cdffffffdfffffffffcfcg11/dfffdfdfff9dffffffefffffffffdfeg1",
  "7/cfffffffffadg57/efefffffffffdfeg20/dcdeg166/bfffedeecf9ffdffffffffcfcecg25/efffefffb",
  "fffffffffbbaefffffffffddfffbbafefef8g275/dddg16/ddffefffffcdg28/ccg16/eefffffddg27/efe",
  "fffbffbg20/afefffefffffefeffffffbffffffffeg17/efffffaffbffag28/cefcg14/dffccg31/afffbf",
  "ffffffbfffbg13/aaffbg52/efffffffffefeaffeffaffefeffffffag10/eeg56/eeg17/eg12/ebfffffef",
  "fffeg15/ebeefffeg13/efffbfbfffeg177/ebbg11/bg16/efeg22/bfffeaeeg27/dg16/9fcg10/8bg10/c",
  "9g11/efffffffff9g12/effffbfag29/bffffcfdfffffdg11/eg10/bdffffffaffebcfdffffafffffadfeb",
  "efdffbg10/cg11/efcfdg144/ddg16/9g11/d9fffdddfffffddffdbfffffbfffffffdffd99g61/dg10/cdf",
  "dffffffffdffdfefffffdfdfdffffffffcdfdfffdfffcddfffffffffddg10/efcg26/cdefffbfdfbffffff",
  "f8fffdfffffffcedfffcddfcffdffffffffbf8fdf8fffffefddg11/effcfffffbg33/efefffdddffffffff",
  "fddcdfffddffddffdg18/dfcdfdg19/ddfcfffffffffcdfdg144/ceffcf9fff9fffffffdfffddffffffcff",
  "fcdfdff9ffeffffffffbfbfff9fffffffbfffbfffffffefffcfaeffaffffffdg132/"]

/-- Packed bitset 40 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask40 : Nat := sunMask% [
  "g15/dg23/ddfffffdg35/dg51/ccffffffdfffffffffcfcg11/efffffeffffcfffffeefffadefff9eeg15/",
  "9fcfffffffffacg94/dg71/efefffffdg28/dedfefcefffeddg11/cffeg386/dg14/efedg26/eg31/eg15/",
  "eeffffffeg134/bg11/dffddg49/bfffbffffdffbg17/bbffbg13/bg19/eg16/beg10/efeaffeffaffffef",
  "fffffafffeefffffeeg14/effeg19/bg19/eeg16/efeffffffffafebfffffeffffeffffffeffffffffefee",
  "fffeeg10/bfefffbfbfffeeg12/bg121/bg31/eg10/bbg47/bfffefaffffabeg16/dg27/9fcfffffffffda",
  "bffdg11/dfafffffbafffffffff9g12/cdfffbg38/dg15/befefffffffffbdffffffaffffdfdffffafffff",
  "adfebfffffbg10/cbffffeffaffefcg136/dfffffffffdg17/9g11/dffffdg11/dbbffff9f9ffdffdfff9g",
  "35/bg23/eefeg26/eeg11/efeffffeeg33/efeg26/efcfffeeffcfffffff8fffdfffffffcfdffdefffeg11",
  "/bf8fdf8dffffefdfffdfffffffbcff8g19/bg27/dfffffffffdfddfffddg25/dffdfdg19/ddfdg157/cff",
  "fcf9fff9fffffffddffddffffffcffffdffffbg11/bffffdddffffffbg11/afff8faeffaffffffdffffffb",
  "g125/"]

/-- Packed bitset 41 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask41 : Nat := sunMask% [
  "ffdg11/dddfffffffffcfeg10/ddffdffdg17/eg17/dg20/dcg30/dffffffdfffffdfffffddfffdfffffff",
  "dfffffffffdg11/dffffbg17/bfdfffffffffbdfdg38/dg45/dffffffdg57/dfffdffffefefffeg24/dg11",
  "/dedfefceffeeddg11/cg43/cfffefffffffcfefdg14/eg10/efffefffffefcfdfeg26/ccg260/dg13/efd",
  "g27/eg23/efffffcg25/dg134/bg11/dfffffffffdfdfffdg31/bfffbfbfffbfffffffbbg64/bg21/bffef",
  "faffffeffffffafffffbffffeeg57/eg13/bg17/bg27/bfefffeg11/bg11/eg135/bg16/dffffffbfbffff",
  "feffdfffffffdfffdg24/eefeg15/dbg10/aeeg16/dffdg24/dfefffffffffddg34/dg12/cdg42/dg10/af",
  "efffeg11/bdffffffaffffcfdffffafffffadfebeffffbg10/cbg10/efcfdg14/bfddg20/bf9g14/9fd9g1",
  "2/dg13/efcfffdeddg20/cfcfdg14/dg23/9fff9g12/dg22/bfbfffffdfff9bbg22/bg34/eefeffeg23/ee",
  "g29/efefffffffffefefffffffffefeg19/dffffffffcfffeeffefafefffffffddffffffdfdffdefffefff",
  "fffdffffbf8bdfcdffffefddffdffffffffeff8g46/ddfffffefffffddfffddg25/dfddfdffffeg17/efff",
  "ffffffcdfdg144/cffffd9ffdffffbfffdffffdffffffdfbffdg19/dbdffffffffbfag11/bdfffffffffdf",
  "ffdg132/"]

/-- Packed bitset 42 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask42 : Nat := sunMask% [
  "ffdfdfffffffffddg10/dfffffefeefffffffdfddg11/ecfffceeg16/dg20/dcg30/dffffffdfffffffffb",
  "fddfffffffffdfdg21/ddg21/bfdfffffffffbdfdg12/dfdg15/dfffffffdg27/dg25/dg11/dg41/efcg11",
  "/dfffefeeg22/eefffcfefffccdfefceffeeeg10/efcffefeg384/ddg13/efeg21/dfdfdfefffeg19/efff",
  "ffefeg15/eeffefffcg134/bfffbfffffffdg11/dfffdg13/ddg14/bfbfffbfbfffbfffffffbbffbg13/bb",
  "fbg24/bfffffffffefffffffffbfbfffbbafffffffffbffbbfbeffafffffbffffaaffbaabffffeeg15/efe",
  "ffafaeg38/bffbfffffbffbffaefffffffbfbbfffffbffffffffbffag14/eeeg17/bffffeefeg132/bg23/",
  "bfbfffffeffcffffff9dbffdg19/d9bfdfefag20/efaafffefeg16/dffdfffffffffeg14/9fafffffffff9",
  "9bbfdbfffff9ffffdf8fafffbaefffefaff9afeg10/8fffbffbg35/dg10/bfdffbafaffffffff9bdfdffff",
  "aeffffacfffdaef9ff8dfebefffbbg11/bffffefeeefafcfcg12/9fff9dffffffdffdcfbfffffdfbf9g13/",
  "b9fd9dfeffef9ffffdg13/efcff9bad9fffffffbfaf8ffffffffcfcfdg12/dfdffdffffffdffffffbfffff",
  "f9fff99g10/9dfffdg11/dbbffffbfffffffdfff9bbg11/bg10/99ffdg31/efeg26/eefffefffffffefeff",
  "efeefffefffffffeg14/eeeefefefefeg12/dfdfbdffffffffcg15/8bff8cffffff9fdffdefffefdfffbff",
  "9ffbf8bdfcdffffbfdfffdfffffffbfff8g49/bfbfbfbbbfbfffffffbbbbbg57/bg147/cfccff9fffffffd",
  "fffddfffdffffff9ddffdffffffaffffefdfdfffdddfdffffff9fccffffffffafcfffaefefeg138/"]

/-- Packed bitset 43 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask43 : Nat := sunMask% [
  "ffdfdfffffffffddg10/dg16/dfddg16/ceg17/dg20/dcg30/dffffffdg11/ddg11/dg21/dg22/bfdg10/d",
  "fdg12/dg17/dfffffffdg65/dg55/dfffeg25/effffefffffceffefceg17/dg404/efeg21/dfdfdg25/eff",
  "fffefeg23/eg278/bffffffbeg13/bfffffafffffbfffffafffeebffffeg16/eg49/bfffffbg17/bg17/eg",
  "15/eg23/eg135/bg23/bfbfffffefffffffffddbffdg55/efeg16/dffdg24/9fefffffffffd9fffdffffff",
  "9ffffff8ffffffefffffffff9eg12/cg42/dg10/bfdg14/9bdfdffffafffffadfffdaff9ff8ffebefffbbg",
  "11/bg10/afcg14/9fffddg20/bf9g14/9fd9fffffff9ffffdg13/efcff9baddg20/cfcfdg12/dfdg23/9ff",
  "f9g12/dg16/bbg12/dfff9bbg22/9dg34/efeg26/eg12/efeffffeefffefffffffeg21/efeg28/cg15/bff",
  "fddffffffdfdffdefffefdfffbfffffbfffdfdfffffffdfffdg11/9g277/cfcdff9g11/ddfffdffffffdfd",
  "ffdffffffaffffffdfdfffdddffffffffbfeg11/cg147/"]

/-- Packed bitset 44 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask44 : Nat := sunMask% [
  "g15/dg16/efeeg10/dg11/eeg22/dg52/dffffffdg11/dg34/dg22/bfdfffffffffbdfdg12/dg17/dg35/d",
  "g37/dg59/efeeg27/efefffdedfffcefffeg13/cg389/dg16/eg31/eg27/eg16/effffffeg134/bfffbfff",
  "ffffdg45/bfbfffbfbg11/bg17/bg27/bfffffffffeg17/eg19/afffffbfffffafffeefffffeeg17/eg59/",
  "eg11/bg17/eg16/eg23/eg134/bg43/bg53/bg23/dg27/9fefffffffffdfbfffffffff9g13/afffffffff9",
  "g13/9fffbg38/dg28/bdffffffaeffffacffffaeffffffffbfffffbg24/cg14/9fffbfffffffdffdeg28/d",
  "bfffffff9ffffdg15/cffdfedffffffffbfbfbg10/eg14/dfdg27/9g11/dg16/dbfffffbfffffffdfff9fb",
  "g23/dffdg33/eg26/effffefffffffffeffefeeg11/eg23/eg14/dfffbfffffffffcg15/8fffcdffffffdf",
  "dfffefffefdfffbfffffbf8fdfcdffffffdfffdfffffffbfff8g277/cffdff9g11/dffffdffffffdg11/af",
  "fffefffffffffdfdffffffbg11/afffffag143/"]

/-- Packed bitset 45 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask45 : Nat := sunMask% [
  "ffffdg29/eg11/dg35/dg59/dg11/dg35/dg21/bg29/dg180/effffffcffffeeg407/dg16/eg31/eg27/eg",
  "282/bg47/ag11/afffbefffffeg125/eg23/eg178/bg53/bg65/bg18/effffbefffffefffffeg10/bg71/b",
  "fffffffaeg10/afffffffffbeffffbg24/eg66/eg22/eg29/eg16/dg71/dfffffbg23/dg36/eg31/efffff",
  "ffffefffffeg11/eg52/dg29/dg23/dg95/bfbg208/eg65/eg158/"]

/-- Packed bitset 46 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask46 : Nat := sunMask% [
  "ffdfdfffffffffddg10/dg18/ddg16/dg18/dg20/ddg30/dffffffdfffffffffbfdg10/dg23/ddg21/bg12",
  "/dg14/dg17/dfffffffdg121/dg34/cfffffdeffefceg767/bg19/bfbfffbbbg19/ag11/affbbfbg68/bg1",
  "1/bg11/bg17/bffeg14/eg186/bg17/bg22/dg54/dg27/9fbfffffffffdbbg16/9g16/9g13/bg42/dg12/d",
  "g14/bbdffffffag10/daff9ff8ffebefffbbg22/afcg14/9g17/bfffffffbg15/bbfdg27/efcff9fbdffff",
  "ffffbfbg10/cfcg14/dfdg23/9fff9dg28/bbg12/dfff9bbg22/bdg34/efeg26/eg12/efefffffefffefff",
  "ffffeg52/dg29/dfffeg19/dfffffffffdg293/cffcffdg23/dg18/dfdfffdfdffffffffdffcg158/"]

/-- Packed bitset 47 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask47 : Nat := sunMask% [
  "fddddfffffffffdcedffffffffcfedffffffffddddfdfddg14/dfeeffdcg13/dg20/dcffdg27/dffffffdf",
  "ffbfffffbfddfffdfdfffffdg21/ddg21/bfdg10/dfdg12/ddg10/cfdeffcffecfefdffdg10/dfffffffff",
  "dfffffffffcffeefffffefdffefffcg12/dfdg40/dfdfffdg10/eg30/efffffceg10/cdg11/dg25/ddfddd",
  "g16/efdfdfddcdefdg13/dfdfffffffffeeffefffeeefcfdfeg26/ccfdg272/efcffffeffdg13/dfdfdg25",
  "/efffffcecg11/dfffffffffcfeg254/bg23/bfffffbbg10/bfffbfffffag11/affbffbg75/eg37/efffdd",
  "efffdfefffedg10/ddg10/eg135/bg14/efdffffffbfbfffcfeffffffffdg25/dffffdg30/eeeg15/9g27/",
  "d99g10/dbg16/99g10/bfffff9g56/dfdffffffffafcdg13/9bdfdffffag11/aff9ef8ffebeffffbg11/bg",
  "10/afcdg13/9fbffdg12/bfffffdfbfffb9bffdffeffdb9fdg26/defcfff9acg10/bg10/cfcfdg12/dg25/",
  "9fff99bfffffdffffddfffdg11/dbffffffbfffffdfff9bbg11/dg10/9dg33/aafeffafeffffbbffffffff",
  "fbbbfffeg11/aafefffbeeffeefffffbfeg21/ag30/cfffffffffafefffbfff9deffffdbfdffdcfdfeg11/",
  "bfffdfdfafffafdfcfdg11/9g46/ddfbfbfffbfafddffefddg25/dcdfffffdffff9g11/bg10/dcdddg144/",
  "cfcffd9fffffff9fff9dfffdefffffdfdffdg13/dfffffd9fffffffff9f8g11/9g147/"]

/-- Packed bitset 48 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask48 : Nat := sunMask% [
  "ffdddfffffffffddfdffffffffdfeg34/effffdg13/dg21/cg30/dffffffdg16/dfdg28/dg23/dg10/dg14",
  "/ddg12/deffeffeefefdg13/dg19/dfffffffffefdffefffcg55/dfdfffdg59/cg12/dg25/ddffdg25/cfe",
  "fdg25/eg11/cfdg28/ccg639/bg27/ag11/affbffbg119/efffffffffeg23/eg135/bg23/bfffffefeffff",
  "ffffdg25/dg35/eeeg15/dg27/d9g29/9g11/bfffff9g56/dg36/ag11/aff9ff8ffefeg27/afcg49/dffff",
  "fdg31/efcfff9fcg21/cfcg40/dfff9g29/dg13/dfff9bg12/dg10/9dg33/aafeffag23/eg11/affeg15/b",
  "feg21/ag30/cfffffffffafffffffff9feg11/efffeg11/bfffffffafffafdfcfdg11/dg49/bfffffffefd",
  "dg32/dffffffdg28/cdg146/cfdffd9g11/dffffdeg30/ddfffffffffbfeg11/dg147/"]

/-- Packed bitset 49 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask49 : Nat := sunMask% [
  "ffdfdfffffffffddfdffffffffcg16/dfddg16/efffdg14/dg20/dcg30/dffffffdfffbg20/dg21/dg22/b",
  "fdg10/dg14/dg11/dfdg11/dg45/dg64/dfffdg47/ceg23/dg25/dg21/efffffffcdefdg13/dfdffffffff",
  "fefffefffeeefcfdfeg26/ccg284/dg43/efffffeeg22/cg256/bg23/bg17/bfffbfffffag11/affbffbg1",
  "25/efffeg23/eg135/bg16/dffffffbfbfffffeg34/dg35/eeeg43/d9dg10/dbg16/dg17/9g56/dg10/afc",
  "dg14/bdfdffffag11/aff9ff8ffebeffffbg11/bg10/afcg14/9fbffdg18/dfbfffb9bffdffffffb9fdg26",
  "/defcfffbacg21/cfcg14/dg25/9fff99bg10/dffffdg11/dfffffffbfffffdfff9bbg11/dg10/9dg33/ee",
  "feffeg23/eg14/effffeeg11/eg21/eg30/cfffffffffafefffffff9dffffffbfdffdcfdfeg11/bg11/afd",
  "fcfdg11/9g46/ddg11/ddg33/dg34/ddg146/cfdffd9fffffffbfffddfffdffffffdfdffdg19/ddfffffff",
  "ffbfeg11/9g147/"]

/-- Packed bitset 50 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask50 : Nat := sunMask% [
  "fddddfffffffffddfdffffffffdffdg13/dfddg16/eg18/dg20/ddg30/dffffffdg24/dg22/dg21/bg12/d",
  "g14/ddg10/dfdfffdfffffffdg23/dg132/effffffeg49/ddfdg18/eg25/dfdfffffffffeeffefffffffff",
  "dfeg26/cdg615/bg29/bbg20/ag11/affbffbg113/eg16/dg175/dffffffffbg94/9g27/d9dg10/dbg16/d",
  "9g16/9g56/dfdg10/ddg13/9fdfdffffag11/affbff8ffebeffffbg22/afcg14/9fbg15/bfffffffbg15/b",
  "9fdg27/efcffffbdg10/bg10/cfcfdg12/dg25/9fff99g11/dg16/dbg12/dfff9bbg22/9dg36/eg26/eg12",
  "/efefffffffffefffffffeg21/eg30/dg29/dfffcfdg27/dg293/eg227/"]

/-- Packed bitset 51 in the quad geo5r08pos y certificate. -/
noncomputable def certificateQuadGeo5R08PosYMask51 : Nat := sunMask% [
  "ffdddfffffffffddfdffffffffdg18/ddg16/effffdg13/dg21/dg30/dffffffdg24/dg22/dg34/dg14/dd",
  "g12/dfffdfffdfffdg23/dfffffffffdg11/dg64/dfffdg98/ddfddg17/efffdfdfcdffdg13/dfdfffffff",
  "ffeeffefffffffcfdfeg26/cdfdg659/bfffffag11/affbffbg130/dg173/efdffffffbfffffcg41/dg30/",
  "efeg15/9g27/d9dg10/dbg16/99g10/bfffff9g56/dg29/dfdffffag11/affbff8ffefeg27/afcdg44/9ff",
  "fdfffffff9fdg27/efcfffffcg21/cfcg40/dfff9g29/dg13/dfff9g25/dg36/effeg23/eg11/eefeg17/e",
  "g21/eg30/dfffffffffag19/dffdcfdg21/bfffffdfdg63/bfffffffffddg68/dddg145/efffffbg59/bg1",
  "61/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R08PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R08PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g2880/"])
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R08PosYMask2
private noncomputable def m5 : Nat := (sunMask% ["g2880/"])
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := (sunMask% ["g2880/"])
private noncomputable def m8 : Nat := certificateQuadGeo5R08PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo5R08PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo5R08PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R08PosYMask6
private noncomputable def m13 : Nat := certificateQuadGeo5R08PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g2880/"])
private noncomputable def m15 : Nat := certificateQuadGeo5R08PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo5R08PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo5R08PosYMask10
private noncomputable def m17 : Nat := certificateQuadGeo5R08PosYMask11
private noncomputable def m18 : Nat := certificateQuadGeo5R08PosYMask12
private noncomputable def m19 : Nat := certificateQuadGeo5R08PosYMask13
private noncomputable def m20 : Nat := certificateQuadGeo5R08PosYMask14
private noncomputable def m21 : Nat := certificateQuadGeo5R08PosYMask15
private noncomputable def m22 : Nat := certificateQuadGeo5R08PosYMask16
private noncomputable def m23 : Nat := certificateQuadGeo5R08PosYMask17
private noncomputable def m24 : Nat := certificateQuadGeo5R08PosYMask18
private noncomputable def m25 : Nat := certificateQuadGeo5R08PosYMask19
private noncomputable def m26 : Nat := certificateQuadGeo5R08PosYMask20
private noncomputable def m27 : Nat := certificateQuadGeo5R08PosYMask21
private noncomputable def m28 : Nat := certificateQuadGeo5R08PosYMask22
private noncomputable def m29 : Nat := certificateQuadGeo5R08PosYMask23
private noncomputable def m30 : Nat := certificateQuadGeo5R08PosYMask24
private noncomputable def m31 : Nat := certificateQuadGeo5R08PosYMask25
private noncomputable def m32 : Nat := certificateQuadGeo5R08PosYMask26
private noncomputable def m33 : Nat := certificateQuadGeo5R08PosYMask27
private noncomputable def m34 : Nat := certificateQuadGeo5R08PosYMask28
private noncomputable def m35 : Nat := certificateQuadGeo5R08PosYMask29
private noncomputable def m36 : Nat := certificateQuadGeo5R08PosYMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo5R08PosYMask31
private noncomputable def m37 : Nat := certificateQuadGeo5R08PosYMask32
private noncomputable def m38 : Nat := certificateQuadGeo5R08PosYMask33
private noncomputable def m39 : Nat := certificateQuadGeo5R08PosYMask34
private noncomputable def m40 : Nat := certificateQuadGeo5R08PosYMask35
private noncomputable def m41 : Nat := certificateQuadGeo5R08PosYMask36
private noncomputable def m42 : Nat := certificateQuadGeo5R08PosYMask37
private noncomputable def m43 : Nat := certificateQuadGeo5R08PosYMask38
private noncomputable def m44 : Nat := certificateQuadGeo5R08PosYMask39
private noncomputable def m45 : Nat := certificateQuadGeo5R08PosYMask40
private noncomputable def m46 : Nat := certificateQuadGeo5R08PosYMask41
private noncomputable def m47 : Nat := certificateQuadGeo5R08PosYMask42
private noncomputable def m48 : Nat := certificateQuadGeo5R08PosYMask43
private noncomputable def m49 : Nat := certificateQuadGeo5R08PosYMask44
private noncomputable def m50 : Nat := certificateQuadGeo5R08PosYMask45
private noncomputable def m51 : Nat := certificateQuadGeo5R08PosYMask46
private noncomputable def m52 : Nat := certificateQuadGeo5R08PosYMask47
private noncomputable def m53 : Nat := certificateQuadGeo5R08PosYMask48
private noncomputable def m54 : Nat := certificateQuadGeo5R08PosYMask49
private noncomputable def m55 : Nat := certificateQuadGeo5R08PosYMask50
private noncomputable def m56 : Nat := certificateQuadGeo5R08PosYMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7, 27167, 7307, 132545, 7363, 69545, 78346, 35895, 105887, 35405, 68806, 182401, 47356, 182290,
    30284, 189633, 29711, 281, 78788, 120563, 7570, 43678, 377, 118310, 42805, 53982, 176237,
    69173, 45443, 7602, 74707, 24951, 78747, 30405, 73551, 190404, 106055, 74861, 29804, 8036,
    139949, 121871, 231204, 262519, 100607, 121441, 43137, 74762, 905, 118424, 100530, 199261,
    8180, 27536, 48066, 109107, 30392, 493, 54629, 24447, 135179, 175499, 190461, 120803, 64560,
    25053, 30528, 72092, 100650, 92518, 71850, 121925, 100744, 43908, 9011, 64803, 36235, 128711,
    65419, 69644, 968, 78448, 46818, 54985, 69595, 77036, 100809, 47762, 1163, 135266, 29754,
    119850, 35581, 194817, 27347, 24572, 100726, 109874, 73591, 48289, 76586, 64764, 77103, 33637,
    8420, 77059, 100981, 85005, 114128, 122015, 161454, 64999, 121968, 140545, 65200, 87597, 2315,
    101256, 78390, 205349, 9895, 113907, 76532, 66293, 140136, 55525, 48866, 66337, 2231, 28377,
    120844, 119839, 188808, 79743, 55608, 118435, 113365, 55664, 142824, 181304, 128851, 48649,
    121999, 56186, 101510, 78435, 78467, 96119, 77174, 79581, 222022, 73782, 169508, 122025,
    71960, 77242, 106368, 177405, 232948, 66364, 106388, 112181, 155604, 235275, 34185, 2400,
    108568, 125825, 87428, 77461, 194231, 113168, 27897, 10698, 74429, 56578, 55584, 140600,
    214332, 160479, 66399, 56678, 25191, 28432, 98930, 120883, 172754, 109718, 226756, 168986,
    166106, 156439, 209917, 12977, 152065, 93895, 57949, 86299, 197577, 231042, 25366, 210619,
    58057, 267291, 281675, 142836, 26825, 122348, 112302, 218402, 244562, 3677, 214382, 92784,
    184349, 136167, 223533, 167969, 231554, 120871, 119717, 144516, 58462, 166158, 122563, 102601,
    77789, 122607, 122207, 120859, 114269, 121552, 95017, 122458, 114282, 77365, 57849, 108633,
    215134, 189278, 189549, 77555, 33213, 80369, 215150, 190811, 50295, 161658, 93935, 99012,
    152094, 122268, 3362, 84852, 72511, 44529, 168390, 122149, 122277, 80662, 3495, 136036, 95239,
    122319, 277112, 128558, 122701, 189890, 106988, 108687, 57220, 238497, 10465, 28790, 46658,
    89672, 156833, 44681, 28822, 140795, 122390, 25442, 70087, 22051, 203885, 12676, 36805, 66106,
    195669, 121059, 77411, 192849, 132713, 145534, 136722, 4301, 80615, 80268, 25657, 10932,
    69471, 28010, 198477, 192712, 203838, 88206, 80361, 184616, 122682, 58626, 120982, 72537,
    212644, 26803, 106900, 99079, 37842, 121049, 119192, 86503, 66052, 37919, 94962, 131741,
    58794, 110904, 11732, 207071, 122713, 209979, 31970, 122582, 102629, 122746, 114860, 119433,
    240856, 122815, 251163, 129557, 122832, 223723, 122864, 145947, 122889, 100160, 122907,
    259053, 242120, 154914, 13379, 129663, 216972, 254802, 115276, 122943, 260194, 262413, 80917,
    77861, 122979, 254858, 13550, 4610, 183202, 122998, 123033, 257442, 215793, 128258, 262417,
    76640, 133365, 129754, 151239, 218955, 123146, 123177, 4875, 254942, 146285, 123212, 123274,
    163982, 180712, 95498, 288008, 185015, 269194, 241214, 123296, 207538, 123328, 123356, 80995,
    282134, 223957, 291451, 141043, 123434, 204485, 123449, 290267, 95556, 185186, 46259, 14237,
    238899, 115533, 123475, 256518, 85454, 46730, 59980, 14317, 291034, 170708, 288668, 132232,
    123568, 78611, 123587, 123609, 155006, 73056, 225627, 81380, 123642, 123648, 25791, 280225,
    123694, 123705, 266669, 123717, 115749, 285373, 146703, 293188, 222273, 185390, 107183,
    185392, 130269, 60504, 281729, 275086, 118719, 123807, 111181]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [263467, 78094, 123808, 123824, 123843, 272174, 213095, 241384, 123881, 121227, 51471, 110303,
    252395, 175704, 169308, 123949, 279025, 266228, 103466, 116006, 236174, 126164, 202205,
    130449, 244995, 149979, 172359, 60900, 116204, 124035, 124054, 73136, 130608, 116279, 224407,
    124092, 124108, 251448, 73165, 249437, 247790, 110342, 124143, 208264, 133492, 137943, 277464,
    119577, 85363, 234276, 271124, 39468, 285441, 51729, 167206, 232059, 188878, 121763, 226260,
    61439, 282651, 124276, 124297, 124320, 39646, 275256, 76933, 147261, 263096, 121272, 6181,
    202347, 51989, 191833, 132436, 258921, 168442, 124453, 147414, 116623, 116703, 234420, 70355,
    204059, 124522, 248530, 268358, 257285, 116854, 124575, 124585, 167284, 124598, 178980,
    116893, 130957, 196769, 232254, 257260, 254348, 124697, 167329, 6721, 179089, 280064, 75912,
    124723, 252765, 32410, 196878, 175780, 126461, 119821, 124824, 124837, 124876, 121373, 104861,
    158903, 133628, 272292, 110572, 253387, 119242, 124972, 111590, 121503, 245901, 153771, 29388,
    35781, 285218, 210497, 216510, 7234]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [7266]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 24 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [7266]
private theorem eq3 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [78312, 7294, 70611, 31139, 23861, 35449, 180269, 72, 30823, 47011, 107674, 35476, 176248,
    176222, 69051, 134781, 24117, 30367, 31342, 27416, 7559, 113475, 64108, 63980, 30299, 128016,
    25063, 29740, 144108, 31206, 54084, 54159, 64646, 83942, 8886, 128008, 176318, 7783, 100871,
    24533, 79220, 258962, 8079, 27393, 166297, 176454, 19313, 121914, 34101, 79149, 112834, 29851,
    79012, 64384, 68954, 36376, 27715, 219012, 155448, 74163, 33286, 176494, 48210, 1044, 19748,
    256382, 85696, 27587, 120444, 98754, 100917, 88910, 24619, 54111, 85793, 227048, 85226, 77203,
    118496, 48242, 211527, 55097, 133167, 195495, 136327, 69356, 133953, 57751, 1835, 119745,
    101221, 127240, 109925, 9699, 21676, 80103, 88368, 32963, 132619, 211009, 31221, 128939,
    69681, 131870, 9056, 1675, 169421, 194882, 127210, 55294, 21388, 77507, 113755, 182338,
    194219, 94392, 92752, 50767, 28647, 120970, 177057, 37785, 4093, 31948, 44596, 37289, 57066,
    12448, 126042, 12494, 114655, 270100, 21932, 102453, 34369, 127283, 57359, 22003, 34714,
    25509, 70078, 57445, 56465, 144151, 34752, 11765, 50926, 72803, 113343, 72828, 77804, 35745,
    69622, 1118, 55880, 72129, 133183, 56041, 109638, 11911, 125814, 114217, 89879, 21596, 84061,
    200951, 145777, 114083, 89320, 113264, 69891, 80441, 72493, 25337, 21712, 129232, 120058,
    89449, 114812, 72586, 106924, 49713, 102347, 89538, 160699, 190853, 11409, 31720, 160712,
    128170, 28769, 95291, 3741, 101871, 74153, 110140, 156849, 57368, 41536, 109820, 96981,
    114537, 70104, 21069, 214488, 38050, 126092, 90410, 67177, 99266, 164705, 293585, 257061,
    183063, 234066, 259890, 143007, 257468, 289459, 229931, 157481, 146303, 26980, 236003, 201476,
    59639, 266543, 278262, 267392, 222604, 123325, 207572, 220782, 176100, 149878, 219118, 42001,
    59856, 252991, 244187, 286994, 178248, 107951, 130191, 22785, 265221, 210967, 277437, 60696,
    260437, 236152, 233080, 111751, 123973, 292210, 237449, 158371, 182004, 153245, 130672,
    121241, 116384, 133515, 116482, 39524, 226292, 126246, 280628, 126256, 82132, 116550, 224742,
    116598, 15835, 246969, 169036, 128386, 276274, 252810, 179057, 30760, 133613, 239389, 138418,
    126464, 62089, 293366, 16642, 16662, 110548, 121685, 16888, 249732, 31319, 82879, 110668,
    68328]
private theorem eq4 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [7266]
private theorem eq5 : m4 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [7266]
private theorem eq6 : m4 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [7266]
private theorem eq7 : m4 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63810, 18351, 23910, 68825, 30245, 73522, 203662, 64016, 7422, 76468, 18539, 7623, 27221,
    36007, 27337, 64316, 209, 134888, 30313, 19046, 120492, 43648, 7754, 135147, 131816, 131474,
    20426, 29638, 35434, 71722, 7953, 8021, 85730, 70847, 215485, 278202, 140459, 36536, 184226,
    55968, 2435, 88887, 24646, 36098, 47524, 72110, 187527, 126692, 1575, 114156, 19887, 134759,
    2216, 126717, 10178, 114332, 161608, 200799, 58191, 273622, 85013, 145476, 106292, 1981,
    21203, 26704, 77153, 48199, 34058, 113705, 71674, 27562, 175445, 29784, 64789, 69146, 64497,
    114565, 28325, 131648, 79693, 34476, 21414, 89260, 109044, 110973, 80422, 114604, 114799,
    96485, 21815, 214360, 200862, 24829, 57117, 110101, 47070, 246356, 11461, 66015, 66946, 25483,
    13093, 231579, 120463, 35720, 87776, 160120, 59117, 220605, 196110, 268254, 81218, 115829,
    285381, 146891, 221098, 282278, 147056, 269982, 282880, 68185, 126669]
private theorem eq8 : m4 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [63810, 78312, 7290, 70611, 30245, 68825, 23910, 180269, 72, 41211, 30821, 7510, 47011, 64038,
    107675, 120492, 64016, 73522, 30313, 63980, 7623, 209, 19046, 113475, 76468, 64291, 139768,
    68832, 134781, 222098, 134888, 27337, 63930, 112801, 68853, 30367, 24314, 128016, 54032,
    134978, 135147, 29740, 27697, 176318, 149240, 31206, 131474, 25031, 68954, 1261, 47524, 54668,
    43648, 83942, 25063, 258962, 27393, 78963, 8079, 71674, 166297, 121914, 189854, 85730, 74163,
    20426, 24533, 54352, 48242, 46558, 211362, 64630, 131816, 36376, 175445, 139867, 64497,
    128873, 106292, 8127, 131428, 27664, 19242, 187527, 28325, 101221, 64745, 100917, 88910,
    77153, 36475, 8021, 69072, 71722, 1560, 1575, 114156, 233694, 69356, 26754, 26639, 212716,
    85013, 66015, 66946, 119766, 1981, 24629, 27424, 100952, 54294, 88368, 142157, 100997, 211527,
    64789, 27587, 32963, 132619, 151067, 19887, 114579, 195495, 258099, 127210, 21339, 55294,
    127910, 49022, 21414, 9609, 10176, 182338, 194219, 27980, 11075, 250152, 110973, 120970,
    177057, 98811, 80103, 31948, 34667, 114799, 58191, 12448, 72243, 114846, 114655, 3713, 246356,
    120067, 21976, 11530, 127281, 57359, 22003, 25483, 26950, 70104, 84137, 102563, 12717, 34752,
    41571, 113343, 72828, 45725, 232980, 21203, 113705, 24582, 278202, 128117, 190516, 134759,
    9056, 144980, 1675, 36671, 79693, 126717, 194882, 48935, 216774, 25170, 230861, 21388, 109638,
    119745, 113755, 89260, 109044, 12064, 21596, 248034, 28495, 88177, 50141, 71200, 11162, 94392,
    145777, 56401, 113264, 122649, 37730, 69901, 114604, 72485, 4093, 31673, 120058, 72214, 21811,
    214360, 37289, 200862, 42583, 10377, 190853, 57066, 31720, 133188, 12471, 72677, 11461, 30976,
    211480, 37470, 215665, 57368, 28832, 114537, 206974, 231579, 107024, 35720, 67177, 12840,
    94983, 99266, 22262, 87776, 160120, 220605, 170326, 128234, 169018, 183063, 173679, 229931,
    272404, 45017, 75568, 59542, 266543, 291129, 172616, 236043, 176096, 81089, 175408, 155366,
    5141, 115641, 157908, 51246, 285381, 205522, 121205, 210967, 260437, 132347, 116121, 123973,
    249401, 61173, 255586, 231984, 61462, 15540, 116550, 168077, 104101, 241649, 276692, 169036,
    120346, 108815, 128386, 169046, 68041, 167300, 30760, 263182, 220158, 120769, 68185, 110550,
    226665, 179227, 110612, 40268, 74339, 117270, 31319, 287512, 126669, 289762]
private theorem eq9 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23891, 23951, 47242, 210823, 63914, 24019, 7390, 30257, 68784, 27181, 204263, 68898, 43527,
    43077, 47560, 7637, 31342, 188539, 7559, 71605, 7783, 134907, 87197, 54122, 87382, 49794,
    187581, 53967, 64108, 54484, 113489, 47955, 64959, 71836, 30574, 126856, 54969, 219012, 2216,
    127548, 87569, 307, 180344, 1118, 64451, 135160, 70766, 165274, 131870, 55619, 56041, 56645,
    56095, 119731, 56348, 171987, 45562, 66767, 58088, 182589, 114709, 74153, 57276, 142951,
    67131, 292574, 142241, 155735, 277437, 174111, 186190, 186244, 126944, 291565, 127743, 134322]
private theorem eq10 : m9 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7266]
private theorem eq11 : m9 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [23951, 31139, 18853, 7422, 36007, 7637, 7559, 24117, 87382, 69051, 188545, 35978, 70677, 7783,
    88310, 27221, 35434, 160866, 7754, 64108, 24619, 47955, 29784, 29851, 120444, 133167, 36536,
    2435, 33286, 24646, 27562, 72110, 219012, 126692, 180437, 184226, 2216, 87569, 187581, 114332,
    131687, 56519, 85613, 176494, 113489, 176285, 94705, 27723, 85696, 89060, 27909, 169421,
    189534, 56041, 84061, 152324, 21676, 119384, 25337, 89538, 160699, 58270, 101871, 163936,
    114709, 74153, 102453, 273622, 34246, 70078, 144151, 67131, 28287, 35747, 38172, 196110,
    119474, 142241, 220782, 277437, 146965, 182004, 130672, 147056, 174111, 126246, 158688,
    269982, 40154, 82879]
private theorem eq12 : m9 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [23951, 31139, 26174, 27181, 68784, 7422, 7498, 43527, 43077, 7637, 134907, 188545, 27221,
    70677, 88310, 78766, 53967, 87197, 160866, 7754, 126856, 54122, 215090, 71836, 29851, 2216,
    127583, 44078, 113489, 27849, 36431, 54961, 219012, 126692, 127548, 87569, 189534, 171987,
    78782, 8871, 180344, 64451, 176285, 27562, 85139, 165274, 89048, 169421, 119731, 127594,
    114332, 45562, 152324, 66767, 21666, 160699, 58270, 163936, 114709, 120661, 216796, 199357,
    12694, 142951, 67131, 10570, 106508, 12860, 41871, 119474, 142241, 201745, 155735, 207755,
    88418, 259920, 277437, 137927, 174111, 186244, 269982, 40154, 239435, 29336]
private theorem eq13 : m9 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [7266]
private theorem eq14 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [78312, 18351, 7312, 81, 23874, 35865, 68757, 47282, 35895, 73522, 24358, 30256, 47011, 24165,
    193271, 30313, 189633, 18653, 7484, 100458, 100476, 176248, 18668, 24368, 188216, 35484, 376,
    18843, 43655, 29638, 100419, 100502, 27221, 181426, 29740, 18537, 18885, 36007, 24131, 27323,
    100773, 100879, 24533, 7661, 88877, 183288, 1197, 176494, 25053, 24619, 100933, 79149, 100691,
    100809, 20287, 192637, 70802, 73589, 27393, 74080, 26245, 7953, 7748, 233597, 100618, 182859,
    100650, 109111, 100549, 111227, 54084, 257089, 990, 134418, 36158, 132768, 54849, 100917,
    88910, 135266, 251101, 7841, 33875, 106081, 69112, 35498, 36310, 34140, 100796, 161275,
    113535, 29804, 100761, 19093, 27751, 73619, 262519, 168227, 119912, 25007, 197437, 54708,
    27715, 31484, 26704, 88887, 101005, 263760, 100840, 19513, 878, 8729, 45499, 8239, 100906,
    142333, 54921, 29851, 43791, 100661, 77059, 19365, 8772, 100748, 24348, 100981, 48385, 100726,
    45696, 8886, 101077, 101114, 101157, 101014, 65454, 128916, 76295, 101429, 181572, 10725,
    159931, 101142, 19946, 260093, 189421, 57726, 56088, 155604, 34476, 20558, 2435, 27963, 78477,
    84724, 151066, 77174, 173102, 192760, 73782, 131665, 113965, 118496, 101130, 101322, 75297,
    101334, 56594, 10058, 72191, 79766, 150468, 35511, 165422, 111675, 9145, 101221, 77507,
    101241, 30325, 101379, 101257, 37019, 101548, 20584, 72410, 101609, 102022, 203819, 114282,
    102096, 49572, 45868, 80103, 72529, 34666, 101712, 101765, 86410, 189284, 75358, 75220,
    101781, 132008, 46140, 12470, 43249, 122701, 30522, 108679, 101871, 238497, 120087, 78533,
    232928, 65367, 66152, 181335, 200907, 101929, 77282, 133167, 156625, 165277, 206530, 9405,
    114006, 122027, 144430, 101273, 125795, 218868, 101187, 109661, 120615, 101510, 35529, 220284,
    101568, 101587, 46070, 101987, 72061, 150443, 199943, 102703, 56786, 206872, 238551, 28011,
    102047, 106827, 102053, 102064, 101694, 102115, 84061, 197643, 86270, 129210, 96814, 102179,
    28639, 194429, 102208, 102239, 168600, 102256, 95184, 95204, 20763, 102303, 181617, 101759,
    89538, 41722, 131687, 102352, 96865, 3637, 25376, 190317, 57144, 37364, 101816, 58251, 11441,
    219832, 12506, 102428, 102453, 102485, 90340, 4242, 11732, 57527, 12765, 3896, 95389, 13146,
    33368, 44337, 37976, 36671, 127240, 24595, 20091, 102675, 34320, 37675, 102005, 280903, 20703,
    169803, 95017, 88167, 200742, 122472, 132670, 37122, 254647, 133985, 37156, 102783, 44477,
    102175, 102204, 56420, 102277, 206800, 277150, 26803, 58027, 102319, 50475, 121049, 2765,
    31730, 172916, 58743, 194094, 140795, 28833, 266413, 102527, 187735, 160081, 144151, 22165,
    58792, 102563, 11705, 102601, 207067, 94498, 67177, 237279, 77804, 107102, 79598, 101283,
    42886, 235579, 102745, 102757, 33213, 120931, 65298, 78490, 21815, 26825, 37323, 3780, 21977,
    210689, 80160, 149301, 102902, 167969, 102927, 11558, 247723, 72759, 195540, 197689, 102537,
    102947, 77755, 90466, 58891, 279866, 170141, 115045, 195910, 190968, 251003, 283244, 22351,
    28949, 115143, 284305, 154893, 99913, 242862, 146047, 129621, 251209, 154915, 282056, 157203,
    195241, 80898, 86715, 254802, 97325, 99369, 252571, 59230, 177648, 272022, 250316, 157344,
    293107, 149817, 290387, 191238, 146204, 137035, 207363, 288707, 227271, 219796, 290999,
    212941, 25734, 218955, 229943, 260296, 223865, 150549, 32029, 262840, 99785, 204852, 132171,
    45597, 95498, 81170, 45048, 286209, 155366]
private theorem eq15c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [207669, 178124, 130004, 115571, 191385, 115596, 142277, 203929, 67598, 230954, 180789, 14422,
    102969, 103001, 14474, 256583, 271079, 130122, 115669, 109268, 123716, 103139, 237353, 277716,
    119519, 103194, 81537, 103221, 225442, 115829, 283594, 103258, 207928, 103264, 202008, 217296,
    220961, 103289, 173848, 103324, 215303, 103401, 103411, 14930, 242919, 213163, 103466, 51582,
    103475, 103500, 280489, 103539, 180836, 25901, 171933, 269256, 116184, 270872, 103621, 39325,
    39370, 227556, 293075, 223238, 263479, 127130, 103654, 67773, 147056, 110411, 124167, 103680,
    15354, 67833, 23060, 103724, 103743, 103753, 103769, 150004, 205938, 185965, 232027, 132393,
    39556, 27071, 226292, 113025, 143437, 51869, 153547, 242603, 104012, 227770, 15609, 258921,
    104041, 165790, 15757, 78259, 104128, 104156, 104191, 104208, 208564, 210402, 208631, 116850,
    6450, 104346, 286657, 187997, 127149, 289745, 232275, 126386, 227901, 104415, 282870, 104416,
    104442, 104453, 283681, 133569, 104485, 39908, 104524, 193501, 52584, 160506, 143589, 174328,
    104617, 31082, 158853, 232352, 104691, 239416, 104806, 104825, 104851, 247857, 133638, 236487,
    138659, 104959, 124945, 104970, 104992, 226977, 158992, 211758, 33442, 230578, 52660, 78288,
    6971, 284182, 174380, 105056, 256850, 52698, 35059, 175845, 248951, 233467, 105103, 226609,
    286260, 192201, 291271, 75992, 105148, 225066, 258897, 70483, 271213, 105231, 153914, 197044,
    53032, 105270, 197146, 245924, 139073, 235393, 288156, 251925, 17411, 198838, 93623, 26044,
    87068, 290651, 105363, 280583, 105396, 107496, 91966, 70547, 73461, 264487, 105429, 107576,
    105514, 293442, 105525, 92304, 18124, 53560, 105651, 283395, 83610, 105707, 63715, 105754,
    92339, 41169, 285281, 105775]
private theorem eq15c450 : m15c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [7294, 18352, 68770, 72, 35449, 31139, 23861, 24101, 205227, 68806, 53982, 29631, 7363, 43194,
    68874, 74676, 107674, 71494, 180247, 31342, 47356, 27416, 64223, 7422, 328, 47339, 85564,
    35434, 69179, 24949, 18696, 203662, 25061, 176237, 107706, 64384, 19680, 8175, 69267, 48091,
    47924, 43910, 109459, 27562, 27513, 54985, 107727, 109866, 36376, 71850, 34101, 183341, 64764,
    19748, 113558, 24177, 135147, 581, 64646, 253800, 19503, 107775, 45443, 54829, 119844, 128008,
    68972, 166296, 109498, 256382, 31206, 240719, 79220, 231204, 275016, 7783, 166093, 54159,
    193422, 19184, 205997, 106047, 125825, 64316, 7861, 54111, 188808, 106122, 8204, 7796, 188567,
    76210, 112834, 106444, 64744, 33286, 107788, 1213, 8463, 31568, 85226, 79581, 260944, 30882,
    9941, 154717, 2231, 109162, 108283, 3122, 209858, 65244, 101359, 92603, 145150, 107893, 21676,
    21712, 21767, 201067, 80268, 64138, 106312, 48242, 1044, 189816, 46876, 19887, 65477, 89048,
    37607, 149373, 247506, 184226, 28377, 194882, 55294, 142403, 111336, 109638, 27797, 28143,
    128851, 108568, 107823, 55299, 9318, 156408, 106262, 151995, 129021, 69856, 194994, 34591,
    57935, 21843, 160699, 110064, 25399, 110101, 110122, 111009, 57243, 144534, 42930, 129308,
    46981, 110220, 11765, 122578, 25661, 109125, 109884, 32963, 28325, 31221, 131648, 34437,
    169421, 119745, 109948, 11927, 108595, 57849, 12953, 66613, 92974, 145777, 50767, 34635,
    49633, 57002, 120058, 3495, 58057, 106924, 49713, 102347, 57117, 2922, 110140, 57345, 109820,
    43273, 122414, 57409, 70078, 136204, 22051, 21069, 20182, 129285, 38050, 170147, 67233,
    134054, 260855, 128211, 276990, 289021, 122943, 133349, 132124, 90731, 241183, 289925, 170423,
    283424, 151231, 129791, 97543, 260000, 281714, 115533, 115609, 97892, 133430, 107123, 287663,
    244187, 167045, 110303, 170903, 22810, 149979, 116121, 178606, 229278, 85363, 124178, 257649,
    133515, 110447, 107254, 39709, 162756, 266652, 126801, 32342, 130994, 162893, 228030, 110521,
    62089, 247880, 110548, 110588, 16888, 126647, 126665, 35781, 110668, 47194, 125181, 151325,
    267501, 198285, 110764, 262294, 110768, 287100, 17543, 35260, 107513, 110826, 239586, 209448,
    107589, 228814, 107608, 236872, 286412, 203553, 88701, 68726, 248918]
private theorem eq16 : m15 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [15, 30245, 27167, 132545, 64204, 35405, 78346, 7436, 30303, 193261, 26184, 190404, 30405,
    105912, 281, 106055, 134781, 121441, 216040, 71525, 53985, 48066, 8036, 139949, 54239, 187512,
    78747, 73641, 71685, 78788, 27347, 1163, 77153, 85689, 30394, 131823, 211527, 132570, 216068,
    119839, 85613, 7621, 70964, 24646, 106145, 111324, 111929, 36235, 183886, 222022, 83976,
    110976, 46198, 48001, 69644, 88368, 74163, 176971, 113907, 48866, 121968, 74429, 127210,
    113365, 34185, 3229, 111279, 9699, 84029, 50065, 56882, 94392, 129222, 99012, 129232, 80662,
    187595, 212644, 44596, 11409, 21932, 21998, 34369, 66022, 119717, 57445, 203885, 132713,
    72803, 102629, 107078, 75426, 115126, 129663, 13550, 259890, 229368, 133382, 25758, 268157,
    60092, 34871, 30760, 111058, 290061]
private theorem eq17 : m16 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [76145, 15, 35385, 134865, 105843, 42338, 77050, 53810, 42357, 68832, 105813, 78346, 47298,
    35906, 18870, 30299, 18580, 8036, 47037, 27662, 105866, 7621, 71685, 30418, 119839, 1964,
    135256, 24551, 927, 110853, 131360, 119267, 206408, 255742, 66724, 140734, 106515, 48064,
    181067, 223115, 142461, 78390, 134758, 83976, 79743, 129222, 151509, 225809, 187595, 50436,
    136583, 21910, 195729, 151093, 99141, 140335, 67013, 85426, 268208, 240254, 4396, 242876,
    13550, 59383, 157444, 133382, 290676, 268157, 60986, 103701, 82108, 246258]
private theorem eq18 : m16 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [32, 105813, 35385, 23933, 193367, 42338, 7436, 19046, 71525, 281, 30303, 7349, 105843, 18452,
    18424, 24202, 18748, 24505, 7584, 18580, 35405, 100481, 18870, 7621, 561, 100817, 181442,
    1163, 105897, 25008, 927, 20293, 206408, 24485, 26184, 203, 64088, 85613, 27347, 106335,
    73557, 189854, 112351, 35906, 44101, 110853, 131360, 30418, 119271, 106174, 819, 9862, 96182,
    76308, 113793, 20487, 3229, 33671, 4126, 110976, 135256, 24551, 34058, 21219, 132806, 111929,
    242807, 43926, 176971, 184149, 2169, 151757, 109893, 255742, 106650, 189447, 110940, 101024,
    142419, 107829, 112939, 84029, 11023, 107881, 210664, 225809, 247394, 175539, 136583, 106959,
    195729, 151093, 211931, 99141, 29918, 107078, 66173, 240983, 268208, 115126, 268461, 170292,
    4396, 212859, 233006, 82108, 246258, 126582, 107308, 109424, 74831, 230778, 108950, 111072,
    118264]
private theorem eq19 : m16 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [15, 32, 30245, 35385, 23933, 27167, 188514, 132545, 7436, 18748, 30303, 19046, 193261, 64204,
    134781, 78346, 7584, 18870, 106335, 100481, 47524, 8036, 73641, 561, 24463, 189854, 35906,
    281, 27347, 70964, 30394, 57949, 24154, 7621, 77153, 73557, 119267, 216068, 9862, 20304,
    55376, 111973, 10421, 89570, 12796, 85613, 106055, 135256, 24551, 220020, 246098, 30418,
    106174, 166364, 113907, 134758, 2169, 255742, 127210, 21388, 110940, 34185, 3229, 33671,
    84029, 28563, 94392, 129222, 225809, 247394, 200827, 12262, 44596, 21910, 21932, 99141, 12726,
    46198, 268208, 4396, 259890, 41924, 212859, 14389, 51285, 270738, 286881, 61463, 30760, 6879]
private theorem eq20 : m16 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [32, 7294, 42357, 105813, 42338, 23861, 150232, 78683, 214, 33518, 53810, 105843, 71525, 200055,
    18580, 7422, 68921, 105897, 7363, 35906, 18424, 43194, 26184, 18870, 18752, 105866, 27416,
    29631, 24949, 181442, 203662, 64223, 64184, 68874, 35434, 47339, 24202, 35416, 68972, 18696,
    119874, 69267, 275016, 1233, 110853, 48362, 7796, 108138, 64646, 203720, 47668, 64964, 242807,
    54878, 26406, 77104, 8459, 100891, 42447, 34101, 176525, 109866, 927, 223115, 8212, 64316,
    131360, 111929, 107648, 30418, 76210, 47037, 19184, 100687, 43634, 139768, 107788, 24551,
    106122, 47924, 134211, 111948, 274471, 8386, 183341, 106045, 107727, 107775, 31198, 106515,
    19680, 176301, 581, 54159, 30574, 607, 108165, 48064, 181067, 69286, 100817, 151492, 112834,
    119267, 43926, 772, 260944, 142403, 20487, 49911, 204457, 106335, 109125, 48091, 109884,
    128008, 206408, 132581, 79581, 96182, 65477, 255755, 9941, 255742, 144970, 135530, 112073,
    107893, 44446, 3423, 4126, 50436, 176932, 140335, 111009, 121592, 135256, 8204, 1024, 34012,
    85230, 176971, 28325, 227061, 114187, 134758, 66330, 106239, 209858, 131913, 101359, 26639,
    26515, 215655, 131925, 55312, 107829, 20652, 49271, 106262, 194267, 119990, 112005, 206792,
    129021, 57849, 177308, 28600, 2583, 151509, 225809, 21666, 156976, 110976, 106899, 110064,
    112351, 201067, 195729, 161879, 110122, 4234, 106467, 108381, 34751, 106485, 119780, 107078,
    98871, 1374, 72092, 34068, 132806, 65084, 176577, 149373, 199399, 1675, 181597, 3122, 55294,
    79741, 111984, 3171, 19965, 112939, 69418, 55809, 214337, 145290, 12890, 106813, 11023,
    203838, 128147, 203852, 92974, 120946, 95112, 34633, 119869, 4075, 31948, 49633, 58057,
    229525, 106924, 136583, 24831, 106959, 151093, 107932, 156899, 102649, 136761, 66173, 132723,
    97101, 268208, 273671, 151158, 268461, 152508, 170292, 4396, 278228, 261236, 207299, 182353,
    115523, 162525, 146470, 271066, 115609, 218593, 107127, 287663, 60382, 112448, 249238, 192967,
    149979, 111788, 15134, 130507, 112483, 158319, 107254, 82108, 208495, 112591, 156107, 113064,
    253176, 265829, 283664, 162756, 126801, 234510, 268493, 147699, 150691, 162942, 108430,
    126665, 280572, 125181, 151325, 217901, 148650, 74831, 125378, 17543, 110820, 108952, 149042,
    23776, 139550, 88701, 231280, 83655, 274066]
private theorem eq21 : m15 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [76145, 68770, 63903, 24101, 29687, 107674, 134865, 53911, 31342, 68832, 42813, 180247, 36376,
    27513, 19503, 30299, 25061, 76995, 35449, 43910, 151627, 71912, 19748, 131510, 27662, 1964,
    1163, 24303, 205997, 89158, 30882, 176705, 83976, 106444, 56327, 80268, 19672, 48229, 1213,
    125825, 131429, 27387, 89009, 85793, 46876, 89048, 37607, 113168, 169421, 184226, 26671,
    151995, 11287, 80662, 3495, 160699, 58157, 25399, 140734, 99141, 110220, 210091, 13550, 90847,
    157444, 211282, 268157, 133430, 155869, 215292, 39065, 236979, 134681, 60986, 151569, 148233]
private theorem eq22 : m21 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [76145, 63800, 20, 63903, 29687, 68770, 26174, 31139, 107674, 27185, 68832, 42813, 23933,
    134865, 43127, 30299, 535, 131349, 53911, 43910, 109090, 1226, 131510, 131457, 151627, 110837,
    27662, 7349, 31342, 48229, 34115, 132018, 35449, 78707, 1964, 48118, 85793, 113168, 11867,
    109893, 169421, 9836, 140734, 211931, 99141, 152585, 71325, 158282, 197830, 261911]
private theorem eq23 : m21 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 193367, 35385, 30251, 78330, 180205, 26174, 29687, 63903, 23933, 31139, 46483, 7349, 63863,
    203, 252, 43127, 27566, 131349, 18748, 30303, 501, 7469, 281, 121860, 128600, 71912, 151627,
    209790, 183726, 180247, 19672, 34115, 1226, 96158, 183774, 112825, 205997, 30611, 238582,
    132018, 1964, 106312, 25008, 108115, 54821, 27387, 89009, 20301, 231204, 277917, 238616,
    21262, 2169, 11867, 109893, 106389, 215119, 3225, 173378, 129001, 188622, 247394, 168392,
    112331, 211931, 112362, 99141, 13087, 129308, 151833, 110220, 108387, 142765, 255766, 123190,
    272442, 238404, 229401, 46304, 7145, 209123, 261911]
private theorem eq24 : m21 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [72, 193367, 68770, 35385, 26174, 18352, 107674, 23933, 18748, 24101, 18452, 35405, 281, 31139,
    19046, 100481, 7349, 31342, 119844, 7584, 328, 43910, 68806, 180247, 30303, 36376, 19503, 203,
    176237, 34115, 35449, 53982, 1163, 44101, 20293, 33894, 54111, 184055, 205997, 106160, 31206,
    739, 9862, 30882, 11867, 3225, 106444, 175539, 80268, 106312, 25008, 1213, 54829, 231204,
    184149, 46876, 2169, 247506, 109893, 169421, 189447, 28143, 11927, 56817, 151995, 56327,
    96340, 247394, 3495, 160699, 112331, 25399, 106937, 211931, 99141, 129308, 110220, 240983,
    220070, 212859, 178606, 32342, 238458, 35781, 230778, 35260, 239586, 107608]
private theorem eq25 : m21 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [181188, 32, 18352, 35385, 7294, 23933, 26174, 105813, 31139, 214, 63953, 19046, 100481, 71524,
    203, 7349, 68806, 281, 105866, 31198, 180247, 200055, 18748, 160, 85586, 64184, 24206, 35416,
    105843, 35872, 7397, 64223, 7422, 18424, 18870, 105887, 30821, 24951, 181442, 26235, 33518,
    47339, 25008, 48362, 64646, 35906, 18452, 42447, 275016, 111929, 34101, 106160, 8386, 119874,
    106335, 105996, 24463, 183341, 106060, 100817, 30418, 19184, 31206, 739, 19503, 183726, 34115,
    1233, 131360, 166093, 33602, 33286, 927, 8459, 139900, 561, 19775, 43926, 34412, 109866,
    70964, 44101, 77104, 1044, 28325, 96182, 247394, 4126, 21765, 48118, 106515, 64884, 106312,
    135256, 8191, 8204, 47924, 100895, 71912, 34068, 34012, 132581, 140424, 176971, 211009, 9862,
    79581, 25103, 65102, 2089, 9894, 135673, 280914, 149373, 2169, 109893, 255742, 150764, 145082,
    26515, 33671, 106262, 151989, 120946, 28600, 225809, 2625, 3423, 175539, 135974, 21747,
    106899, 44623, 96515, 89534, 201067, 25399, 106937, 161879, 132018, 107002, 111009, 24990,
    24551, 54829, 109125, 43970, 24647, 73557, 89009, 20301, 581, 135371, 169090, 184149, 20357,
    134758, 176577, 21260, 113939, 128944, 19888, 30882, 134527, 151757, 9941, 184226, 181597,
    106239, 176747, 20453, 111984, 151084, 106650, 30611, 142403, 131913, 189447, 109638, 3225,
    3236, 160909, 188622, 55312, 46027, 92680, 9752, 109948, 112939, 106736, 49271, 11927, 72417,
    10943, 12890, 194271, 56817, 21540, 21568, 190286, 11023, 145315, 89278, 145349, 215141,
    96340, 50767, 152094, 156965, 110976, 112278, 106924, 42605, 112331, 10421, 136583, 24831,
    112351, 57117, 20959, 106959, 110122, 142907, 46658, 240983, 99287, 268461, 30666, 152508,
    220070, 278228, 261236, 93384, 255766, 212859, 140994, 22407, 123198, 289826, 218593, 157957,
    32186, 272442, 233006, 75720, 249238, 130310, 5356, 238404, 149971, 241723, 107308, 32342,
    238458, 46304, 108430, 109428, 119821, 151315, 285494, 23484, 17543, 35260, 107546, 229444,
    107589, 111072]
private theorem eq26 : m15 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [72, 42338, 68921, 23861, 107674, 7584, 150232, 203662, 227, 119844, 43910, 24505, 107706,
    64316, 107648, 46876, 89570, 26184, 99738, 69286, 128008, 71594, 112834, 161952, 11867,
    184055, 79410, 107893, 37376, 64088, 45443, 64744, 69267, 242243, 501, 209790, 32963, 113793,
    28143, 92603, 10851, 194994, 152324, 200827, 57002, 107912, 195729, 268254, 107951, 231730,
    229042, 126582, 282680, 43019, 110820, 107608]
private theorem eq27 : m26 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [76173, 180205, 42338, 23861, 7363, 68921, 150232, 252, 46483, 63863, 128688, 121860, 237,
    134211, 131349, 26184, 47368, 203662, 8060, 64316, 151492, 108211, 108115, 69286, 180462,
    96158, 501, 55079, 79410, 96401, 108346, 238582, 78683, 43186, 107788, 135217, 199838, 1226,
    223115, 209790, 159889, 65084, 255755, 136781, 11867, 92603, 107893, 194994, 2583, 2607,
    95112, 168392, 243174, 140335, 233886, 267218, 104381, 45729, 148233, 35100]
private theorem eq28 : m26 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [76173, 180205, 42338, 23861, 7584, 150232, 68921, 252, 63, 63863, 128688, 32808, 121860, 237,
    64116, 64744, 119249, 26184, 76829, 8060, 151492, 92493, 108211, 47368, 135217, 199838,
    108115, 1113, 69286, 119844, 96158, 501, 36245, 46876, 119832, 152324, 96401, 89570, 238580,
    37376, 3750, 129, 64088, 76488, 26449, 1226, 99738, 223115, 242243, 209790, 159889, 136375,
    194281, 200827, 168392, 183255, 243174, 233886, 38197, 267218, 22439, 29117, 104381, 45729,
    182088, 282680, 148351, 110820, 107608]
private theorem eq29 : m26 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [72, 63, 7584, 205342, 23989, 188514, 32808, 8060, 200126, 47368, 237, 64116, 95956, 7941,
    24505, 76488, 119844, 33297, 96158, 64316, 89570, 107706, 968, 242243, 36245, 46876, 161952,
    119832, 194281, 96401, 58203, 37376, 3750, 129, 64088, 45443, 64744, 46919, 26449, 135217,
    34425, 1226, 99738, 46845, 209790, 32963, 2028, 159889, 152169, 131613, 200372, 3024, 2132,
    77474, 3122, 189534, 136375, 184055, 19802, 28143, 36713, 212716, 172879, 55809, 184324,
    152324, 200827, 136468, 20778, 57002, 25346, 162081, 289021, 38197, 4501, 22439, 231730,
    103593, 117497, 282680, 267872, 110820, 107608]
private theorem eq30 : m26 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [181188, 32, 18352, 35385, 7294, 63, 188514, 72, 23933, 31139, 23989, 71524, 19046, 100481,
    7584, 107674, 281, 7349, 24505, 328, 203, 29667, 180247, 18748, 42381, 33518, 203662, 30821,
    64116, 24202, 160, 7436, 35416, 69179, 227, 7422, 24951, 181442, 18870, 53985, 18696, 106335,
    242243, 85613, 64316, 35906, 256382, 119844, 561, 581, 100817, 171857, 119271, 24463, 819,
    31206, 33602, 64088, 45443, 27347, 166093, 30418, 34012, 24473, 89570, 33286, 34412, 25008,
    109866, 106122, 8191, 70964, 99738, 44101, 34070, 46845, 968, 189854, 109022, 20304, 46876,
    20357, 2093, 151995, 21765, 10421, 201067, 37376, 64744, 1374, 1213, 24551, 54829, 107706,
    43970, 33297, 83786, 8342, 140424, 28325, 9862, 65102, 259670, 79660, 161952, 55460, 3120,
    189534, 184055, 150764, 20487, 33671, 55312, 165430, 109044, 176189, 84836, 94392, 56937,
    225809, 247394, 12262, 2625, 168390, 175539, 4126, 25399, 198484, 111009, 57243, 106312,
    135256, 34058, 927, 25061, 135371, 85226, 31221, 134758, 176577, 280914, 242260, 2132, 2169,
    151757, 34437, 227086, 184226, 159904, 106389, 49022, 106650, 189447, 19802, 28143, 3211,
    3229, 92680, 112939, 11925, 10851, 190286, 108595, 210664, 92974, 30471, 156432, 96779, 88488,
    152324, 200827, 20778, 21712, 49633, 112278, 25346, 89489, 136583, 24831, 57117, 151093,
    34703, 240943, 268208, 260855, 38162, 289021, 4396, 4501, 93384, 41924, 212859, 262431,
    141004, 212050, 77955, 268254, 218593, 60244, 157959, 60470, 220939, 231730, 51285, 291832,
    156524, 116121, 141234, 103593, 266652, 182088, 259953, 244253, 217691, 6879, 275837, 153842,
    117497, 282680, 168854, 107474, 43423, 35260, 279339, 229444, 125538, 194766, 107608]
private theorem eq31 : m15 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [18424, 71494, 132545, 27416, 47356, 95956, 64223, 64646, 134781, 47339, 8079, 8149, 19634,
    18435, 205342, 64204, 21203, 34101, 109097, 64764, 73557, 128008, 35621, 96182, 64384, 8871,
    34031, 24631, 19003, 9941, 28563, 66613, 31342, 46919, 34425, 27424, 69267, 109125, 19434,
    112834, 216068, 114156, 166364, 113915, 113939, 21274, 169421, 27932, 21388, 109638, 109171,
    107835, 274634, 84029, 200724, 233627, 28495, 57949, 34635, 156379, 106924, 160699, 128544,
    156818, 34357, 201147, 273155, 216972, 241183, 149979, 178606, 286881, 126801, 107308, 46318,
    228030, 151315]
private theorem eq32 : m31 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [105813, 214, 27416, 23861, 18424, 26174, 105843, 64184, 7397, 64223, 64646, 47339, 205227,
    34101, 8386, 64764, 42447, 128008, 19775, 183341, 96182, 107893, 31198, 106515, 64884, 47924,
    275016, 111929, 112834, 9941, 66613, 21747, 106899, 106937, 31342, 24990, 26449, 27424, 69267,
    109125, 24647, 73557, 1024, 43910, 19434, 169500, 43926, 132583, 176971, 211009, 184149,
    21260, 113939, 10707, 169421, 113793, 142403, 131913, 109638, 106262, 21568, 11023, 194994,
    50767, 34633, 110976, 160699, 10389, 106951, 161879, 128195, 268461, 261236, 107127, 5356,
    149979, 178606, 82342, 107308, 46304, 109424, 151315, 111072]
private theorem eq33 : m31 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [105813, 214, 18424, 26174, 64184, 95956, 64223, 64646, 7397, 129, 47339, 32808, 36387, 105887,
    205342, 7941, 42447, 19634, 8386, 8550, 18435, 19544, 8060, 96182, 106937, 31198, 106515,
    64884, 8459, 8149, 211009, 9941, 172879, 65289, 28563, 135974, 21747, 106951, 109097, 26229,
    48118, 46919, 24990, 34425, 24647, 73557, 43910, 132583, 21260, 10707, 77474, 119832, 136375,
    109634, 46027, 106262, 21572, 11023, 215141, 96340, 34633, 106899, 10389, 20959, 161879,
    46658, 268461, 216972, 261236, 13670, 115408, 22439, 133458, 5356, 178524, 107308, 46304,
    109424, 151315, 285494, 267872]
private theorem eq34 : m31 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [23910, 400, 132545, 18424, 43584, 26174, 188545, 95956, 129, 7397, 134781, 19544, 8149, 35621,
    64884, 21203, 24631, 8079, 46825, 27664, 19634, 205342, 107775, 73557, 8060, 7941, 19209,
    34101, 8386, 8550, 18435, 8871, 106515, 34031, 24990, 221998, 176455, 161239, 96182, 21260,
    28563, 135974, 109097, 48118, 46919, 8415, 34425, 24233, 109125, 24646, 944, 114156, 21274,
    10707, 27932, 56002, 21388, 109634, 34211, 9238, 274634, 109212, 21572, 11023, 215141, 161672,
    10319, 160699, 106937, 2789, 34357, 273155, 13337, 216972, 170334, 165594, 13670, 115408,
    22439, 244162, 178230, 178606, 46304]
private theorem eq35 : m31 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [7, 78312, 27167, 72, 31139, 132545, 46789, 78338, 30313, 7422, 30821, 182290, 64204, 189633,
    281, 27221, 36007, 69179, 328, 45443, 63980, 35434, 7623, 64088, 85613, 24949, 30367, 41260,
    41225, 83716, 134781, 24117, 8079, 73641, 231204, 128016, 18965, 18916, 135147, 79220, 225540,
    181501, 7754, 24661, 29784, 8762, 27513, 24433, 29851, 187527, 48089, 113705, 113558, 258962,
    24251, 199261, 111948, 134418, 141831, 121441, 70964, 215085, 47524, 128521, 113545, 31206,
    24533, 19748, 111225, 211527, 187512, 119912, 34101, 19231, 126692, 100616, 27562, 113612,
    19242, 219012, 83786, 24631, 27424, 24646, 100809, 211362, 8894, 113580, 19634, 100917, 1213,
    8447, 25061, 119844, 31500, 27347, 48199, 109125, 48289, 193988, 19555, 100952, 100689, 36475,
    220020, 210625, 34058, 8342, 32963, 114565, 114579, 260814, 113939, 169508, 114006, 36671,
    49835, 113828, 25178, 114042, 24773, 88910, 132619, 78467, 28325, 113897, 113915, 113965,
    144980, 36632, 48866, 2231, 159931, 190711, 27932, 189534, 127210, 155518, 101014, 119745,
    20531, 113747, 114217, 10834, 25215, 101397, 27980, 31221, 114156, 114160, 19887, 55376,
    65477, 37607, 55447, 9056, 71014, 169421, 150468, 109638, 35511, 3229, 114192, 2435, 182338,
    9699, 173400, 2132, 122027, 28377, 150764, 56088, 28112, 21388, 194219, 33048, 161806, 114282,
    21614, 34529, 25307, 114307, 114332, 95090, 161608, 57935, 57949, 102179, 88488, 66743, 80443,
    114424, 80103, 90070, 58650, 247419, 45510, 215748, 114812, 102347, 34703, 114659, 57256,
    114709, 22003, 114537, 97047, 20182, 131741, 13093, 34752, 28287, 145534, 46198, 4301, 35737,
    58562, 85005, 114128, 219026, 89048, 235443, 133953, 109661, 84029, 155531, 56811, 114265,
    50065, 109044, 95017, 88167, 12107, 211438, 56882, 108633, 11162, 96329, 94392, 166456,
    145777, 72459, 188318, 114604, 188653, 168390, 119384, 96465, 25337, 212644, 89489, 37289,
    173510, 112302, 160699, 96873, 122701, 114655, 99143, 30522, 10465, 12506, 127283, 57345,
    34246, 28250, 145476, 11576, 111451, 57409, 96981, 206974, 107024, 200994, 110220, 232942,
    67177, 122578, 75062, 99266, 58831, 107104, 11844, 77488, 109212, 102689, 28495, 98930, 66519,
    95077, 84070, 114378, 21712, 107912, 114799, 10415, 12470, 114847, 47070, 273622, 80168,
    57368, 34714, 43273, 70137, 22051, 199357, 110890, 214488, 11765, 25692, 267796, 114885,
    114944, 115033, 266135, 273155, 273671, 115061, 260855, 170209, 115114, 115126, 115145, 38083,
    70188, 162148, 160120, 59117, 220605, 4370, 129663, 115228, 254802, 115276, 97325, 115321,
    234040, 90771, 115349, 13457, 269141, 151209, 4610, 97394, 183063, 173230, 289925, 234093,
    217017, 123008, 143007, 196110, 257468, 146225, 262417, 207378, 115366, 115376, 229929,
    115408, 270119, 184974, 115434, 128281, 32029, 283259, 123212, 146303, 157567, 244856, 115468,
    119474, 251340, 45017, 173711, 97630, 266543, 278262, 220780, 236043, 123363, 38679, 286209,
    73017, 115523, 14275, 87857, 274833, 173300, 115571, 240139, 115596, 115609, 115641, 146589,
    293690, 277404, 133430, 244187, 155902, 280225, 115686, 32147, 243499, 217227, 285831, 115749,
    115769, 60334, 119515, 146775, 115829, 167045, 290626, 115904, 146891, 51390, 118750, 264571,
    121227, 110303, 236127, 14866, 121630, 118827, 115962, 213163, 260437, 279025, 236187, 51615,
    241410, 243572, 183500, 256637, 236214, 116086, 116111, 116121, 29098, 116128, 116149, 112481,
    287889, 34871, 60871, 60900, 178606, 116213]
private theorem eq36c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [286881, 116239, 196554, 283482, 29158, 116323, 116339, 263479, 153250, 210358, 124167, 282624,
    237058, 133515, 103724, 116431, 237585, 133526, 111196, 116501, 265090, 191741, 169318,
    275687, 73237, 116522, 113039, 6148, 153484, 116540, 76933, 147261, 280628, 175279, 51869,
    51883, 15540, 82132, 119643, 116550, 112545, 168309, 168434, 215899, 186171, 116598, 279649,
    116677, 82248, 169036, 227794, 162705, 116778, 39699, 232222, 116854, 16005, 242382, 6363,
    229597, 111831, 234593, 252717, 32399, 255214, 116972, 254017, 104566, 74302, 30760, 255703,
    117094, 229192, 62079, 62089, 104771, 6925, 138487, 167405, 224887, 110548, 221561, 179227,
    104903, 236539, 74339, 167457, 131216, 40321, 236551, 117270, 112719, 52660, 128497, 284182,
    29375, 40383, 121396, 117333, 47194, 117359, 117423, 16972]
private theorem eq36c450 : m36c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1)
  c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1) (c36c0
  ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [63820, 70611, 26174, 30245, 23910, 23951, 7290, 69545, 205342, 47011, 41211, 73522, 209, 18853,
    47356, 74835, 190404, 7637, 18539, 78747, 7602, 118297, 7510, 112801, 35952, 113475, 43584,
    78788, 118310, 134907, 108196, 29686, 105912, 73551, 43678, 118424, 35405, 193261, 70677,
    27337, 43648, 69595, 262519, 119897, 19046, 54352, 36235, 27664, 65419, 24233, 121871, 222106,
    29769, 74934, 88310, 200302, 21203, 68954, 176285, 43137, 131816, 175445, 189854, 27587,
    100458, 1407, 176318, 27461, 74163, 26432, 27686, 26704, 48242, 29754, 200126, 64251, 47762,
    100744, 131474, 35581, 160866, 166297, 121914, 64789, 210561, 190461, 106055, 134888, 8420,
    25027, 72092, 27849, 33637, 27401, 74762, 54032, 211341, 36431, 85730, 118363, 83740, 1981,
    77153, 88368, 46558, 24582, 139931, 100726, 70843, 27909, 2216, 8871, 125825, 8127, 113489,
    25072, 24412, 94705, 968, 100997, 27482, 100650, 109107, 30392, 151067, 168544, 113168, 48973,
    55294, 44078, 101256, 101510, 11728, 119766, 43908, 100983, 19782, 278202, 79581, 89060,
    101273, 1675, 189392, 79693, 20426, 69356, 87569, 127558, 65200, 55584, 55608, 128749, 26754,
    56664, 21414, 10178, 200797, 33213, 201054, 122258, 102200, 50365, 21666, 231521, 31673,
    267940, 56977, 214360, 142836, 58191, 57132, 3713, 120067, 28790, 28832, 66946, 25475, 183437,
    121583, 129463, 12676, 204466, 132713, 127948, 85202, 142157, 27631, 20308, 9895, 73782,
    76291, 223412, 131613, 9360, 195495, 169588, 28361, 118524, 106239, 71052, 140600, 230861,
    235275, 27797, 28451, 10926, 65744, 28189, 50126, 125863, 95035, 77373, 88177, 200951, 11180,
    28582, 215150, 152065, 50295, 120970, 152324, 28670, 177057, 120982, 28688, 21705, 120058,
    106924, 42605, 24829, 128544, 31720, 3677, 11429, 72243, 46658, 102473, 57292, 119196, 136167,
    167969, 94962, 195669, 67131, 35720, 12860, 25657, 22262, 166643, 170334, 169128, 169012,
    191179, 285296, 246313, 281363, 137092, 140994, 59504, 228675, 250449, 75568, 291121, 123328,
    81089, 155366, 30698, 103065, 25791, 119500, 30714, 146703, 29039, 281729, 210196, 213087,
    51314, 123808, 285381, 236083, 252395, 118813, 126164, 123973, 130608, 108780, 29151, 234270,
    260477, 216249, 119225, 208436, 126256, 241649, 120346, 108815, 252765, 255220, 32410, 263182,
    34949, 119821, 40154, 239435, 120769, 158903, 226665, 29336, 110612, 131243, 287512, 126669,
    167573, 117365, 286683, 289762]
private theorem eq37 : m36 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [32795, 68825, 43077, 68832, 24165, 76468, 30405, 154497, 188545, 120492, 7498, 139768, 27181,
    47560, 71708, 71720, 139984, 160881, 64560, 30284, 176237, 107684, 29711, 48066, 47981,
    139949, 161281, 120553, 36462, 54629, 107675, 27301, 25053, 87197, 85139, 26387, 127583,
    55968, 77095, 83942, 1261, 36432, 215090, 74103, 54961, 3020, 171514, 34667, 72828, 12840,
    120561, 85820, 47925, 54294, 199821, 76268, 71674, 1575, 20464, 120859, 128851, 127594, 37644,
    121552, 99820, 77544, 171985, 31894, 12976, 72485, 84852, 37842, 267291, 122318, 12449,
    238497, 37470, 37508, 66976, 41447, 246136, 140388, 266773, 119462, 271839, 121205, 210967,
    167120, 124092, 119545, 61173, 167206, 51780, 121763, 174111, 61462, 116703, 186244, 110572]
private theorem eq38 : m37 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [29631, 18352, 68825, 120492, 76468, 30303, 7570, 120803, 7436, 53982, 33286, 203662, 878,
    29711, 71722, 161280, 29804, 109459, 64560, 176237, 30405, 120563, 48066, 64316, 139949,
    128008, 54629, 107675, 29740, 83942, 176494, 1261, 35978, 77095, 24619, 139867, 135410, 3062,
    184226, 31948, 34667, 131687, 120100, 72828, 12840, 35895, 74707, 8180, 25053, 1040, 71674,
    54111, 133167, 49022, 113365, 214332, 120853, 34185, 77544, 156377, 49633, 37842, 267291,
    95239, 57066, 121049, 58270, 92784, 101871, 238497, 102453, 70078, 145497, 66976, 144151,
    120463, 90410, 193742, 119462, 268254, 123296, 271839, 248369, 29062, 121205, 124092, 61173,
    217444, 6017, 121763, 226260, 282880, 110572]
private theorem eq39 : m37 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [188514, 81, 7312, 18352, 24165, 7584, 24154, 7498, 30303, 118281, 27414, 53985, 53982, 68806,
    107684, 203662, 71720, 64316, 109459, 7436, 176237, 33297, 131410, 139949, 121879, 74103,
    107674, 29732, 33286, 233597, 176455, 111922, 878, 176494, 36432, 195555, 120859, 34666,
    106988, 120100, 112383, 120463, 90410, 13146, 133864, 35978, 100879, 19544, 192637, 33227,
    26387, 24473, 2093, 79660, 106620, 10725, 10050, 119731, 11039, 12976, 102175, 119183, 56420,
    11283, 49633, 12449, 25399, 211463, 102405, 92784, 41447, 193742, 101929, 170423, 173653,
    59448, 266773, 119462, 137298, 268254, 207635, 271839, 291832, 280467, 118864, 196878, 32430,
    280098, 282880, 110572, 286260]
private theorem eq40 : m37 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [188514, 32795, 81, 7312, 68825, 76468, 24165, 30303, 101, 188545, 120492, 7498, 118281, 7306,
    27181, 53982, 53985, 71720, 7436, 203662, 33286, 33297, 109459, 54629, 107684, 107675, 878,
    27301, 161281, 105972, 74103, 127583, 30284, 1261, 36432, 120553, 26387, 24473, 34666, 90410,
    13146, 12840, 133864, 222916, 35978, 120563, 150747, 20287, 76268, 71674, 36462, 29957, 10102,
    20464, 9507, 119731, 36935, 140630, 99820, 77544, 171985, 31894, 12976, 56420, 44557, 11283,
    49633, 11418, 144151, 41447, 193742, 267521, 184870, 162346, 173653, 59448, 119462, 268254,
    271839, 134297, 249252, 280467, 121205, 221098, 22916, 167120, 61173, 51780, 174111, 147437,
    282880, 286260]
private theorem eq41 : m37 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [7312, 70611, 81, 18352, 30245, 29631, 69545, 47011, 73522, 47356, 18539, 30303, 190404, 134861,
    35895, 107674, 118297, 35978, 118310, 100458, 53982, 7436, 193261, 105912, 29740, 128008,
    176237, 27416, 79149, 222106, 7953, 262519, 118424, 176318, 161280, 878, 109459, 256382,
    26563, 120444, 203662, 19513, 64316, 113535, 118326, 233597, 74163, 68806, 64744, 134356,
    64646, 121914, 216068, 100879, 24619, 83748, 109111, 54159, 36235, 118363, 30405, 33286,
    77153, 54032, 33227, 36376, 176494, 1044, 132768, 77059, 26704, 48242, 27393, 54111, 30392,
    27723, 100726, 100744, 119839, 29638, 106055, 64764, 109866, 8127, 88368, 968, 100650, 3062,
    1756, 46558, 100983, 100997, 54084, 85226, 20304, 46876, 242260, 161952, 1675, 118496, 20426,
    120853, 101256, 3715, 92784, 119717, 132713, 102608, 45821, 70725, 34412, 125825, 192637,
    133167, 79581, 165277, 98899, 184226, 106620, 175533, 194882, 55294, 155604, 34476, 108568,
    12953, 118560, 50365, 56420, 156379, 21676, 34666, 267940, 121018, 44596, 58057, 142836,
    50475, 131687, 121049, 201067, 110101, 37364, 101816, 11441, 44669, 95291, 58270, 120067,
    101871, 28790, 46658, 210689, 140795, 110140, 109820, 247723, 33716, 70078, 25555, 102527,
    187735, 243225, 58794, 144534, 102947, 120463, 12765, 121084, 90410, 193742, 101929, 65098,
    73782, 76295, 37976, 177405, 112181, 113365, 27797, 101221, 151995, 106827, 34518, 120883,
    37122, 254647, 33213, 129222, 110973, 120970, 86275, 12226, 119183, 120982, 109731, 102303,
    49633, 101712, 120058, 3495, 267291, 106924, 243188, 190853, 57117, 31720, 46140, 46147,
    106286, 21932, 238497, 57243, 102453, 119196, 183437, 167969, 197700, 145497, 144516, 144151,
    38050, 129308, 112383, 223556, 65363, 86715, 67371, 13550, 259890, 293107, 285296, 251253,
    229368, 141004, 218955, 157485, 119462, 123167, 26980, 77955, 268254, 95498, 289826, 241214,
    207520, 222604, 282134, 222621, 207635, 271839, 252991, 238973, 14444, 203945, 286994, 266669,
    14685, 222661, 271570, 283594, 281729, 210196, 289511, 292006, 285381, 240410, 29062, 202055,
    22785, 121211, 118813, 246814, 22810, 221098, 120191, 149979, 111751, 123973, 146965, 269256,
    103621, 241439, 210305, 153245, 137943, 147056, 110411, 121241, 39422, 87935, 226292, 147276,
    121274, 104208, 178944, 240462, 255220, 228030, 32430, 40066, 282880, 247857, 16642, 228776,
    110572, 290061, 104959, 16888, 35059, 255287, 35781, 286260, 242990, 291271]
private theorem eq42 : m36 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [63820, 23910, 7363, 7637, 209, 35952, 7294, 120492, 35405, 31342, 43584, 41211, 78788, 35476,
    74835, 27337, 18853, 175445, 1407, 120563, 30284, 18653, 78747, 53985, 69644, 121871, 74934,
    29804, 200252, 19046, 43648, 1163, 8420, 27686, 21203, 8021, 189854, 64560, 27536, 48066,
    139949, 43137, 166297, 7783, 71850, 216040, 131474, 66364, 70677, 83740, 25053, 72092, 73591,
    24582, 94705, 85730, 54985, 77461, 2216, 69356, 119766, 113489, 43908, 54629, 84724, 96119,
    151067, 106368, 87569, 65200, 10178, 119871, 28670, 58191, 136167, 223533, 129463, 72828,
    112801, 73551, 134888, 8871, 1981, 8180, 99738, 74691, 106145, 33637, 47762, 64789, 77174,
    278202, 131648, 134759, 9360, 89060, 27897, 144430, 79693, 120831, 48973, 181692, 49022,
    214411, 34185, 200799, 28582, 215150, 31948, 214360, 122319, 57066, 20883, 3677, 163936,
    122390, 28832, 25475, 26950, 67033, 94983, 38172, 234066, 170474, 137092, 123328, 45038,
    155366, 81218, 238899, 73055, 25791, 123808, 124092, 208264, 15217, 236368, 121763, 226260,
    275256, 32410, 40154]
private theorem eq43 : m42 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [18351, 35449, 23861, 68770, 7363, 43194, 35405, 7294, 31342, 100502, 78788, 176248, 35484, 377,
    24165, 42805, 78747, 53985, 121871, 64138, 142333, 188808, 24358, 1163, 54829, 25053, 79105,
    73551, 18696, 69644, 88887, 21219, 29804, 46818, 112834, 216040, 2216, 48066, 73589, 78448,
    71850, 54985, 77461, 10725, 100419, 88877, 8420, 27536, 72084, 43910, 139949, 275016, 7783,
    7841, 205997, 84724, 96119, 131648, 106368, 209858, 181304, 119871, 136167, 223533, 57445,
    18843, 43678, 64384, 74691, 106145, 135266, 54629, 77174, 79598, 9895, 220264, 222022, 10058,
    34185, 56186, 149479, 28563, 200799, 215150, 50767, 99012, 129232, 215036, 26825, 110064,
    190317, 94459, 106988, 28833, 187719, 126720, 102537, 242862, 154914, 132124, 90731, 293589,
    234066, 137092, 267392, 123356, 81064, 176100, 242516, 286985, 238899, 73055, 25791, 237334,
    123808, 51582, 158261, 116279, 182004, 208256, 103654, 257649, 107254, 240419, 32410, 40154,
    269719]
private theorem eq44 : m42 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [23933, 18351, 35449, 23910, 205342, 42381, 43194, 35906, 7510, 85564, 31342, 35952, 35484,
    24165, 43584, 18748, 193271, 24358, 100502, 7484, 41211, 53985, 18696, 7717, 142333, 176248,
    54829, 1407, 54985, 188514, 19046, 18653, 7584, 64138, 7783, 100419, 8871, 8021, 33297,
    100761, 36158, 112834, 189854, 111973, 10725, 93916, 24154, 88877, 88887, 1118, 73589, 45499,
    21219, 29804, 27631, 209816, 84724, 180517, 55410, 135658, 27785, 10178, 10421, 89570, 64384,
    34031, 43908, 100549, 24473, 151066, 77174, 79598, 131613, 118524, 255742, 218868, 10058,
    106389, 209858, 9488, 110940, 101510, 190286, 2495, 28563, 28582, 102783, 200827, 12262,
    25346, 24829, 227111, 177467, 102927, 126720, 25548, 42940, 12726, 11705, 4396, 132124,
    234066, 41924, 149817, 212859, 177716, 170423, 191238, 137092, 212941, 176100, 73055, 14474,
    157959, 51285, 291832, 25901, 60849, 124178, 126754, 61463, 208564, 211822, 229636, 16708,
    121785]
private theorem eq45 : m42 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [23951, 23910, 205342, 7349, 42381, 7637, 7510, 118281, 35906, 209, 35952, 7290, 7484, 43584,
    41211, 24165, 180216, 78788, 74835, 18748, 24358, 24233, 160866, 175445, 7584, 78747, 53985,
    1407, 19046, 18696, 26432, 71720, 188514, 27686, 21203, 121871, 43137, 176455, 47762, 24154,
    112801, 83740, 33297, 24582, 218919, 27664, 190461, 27909, 70677, 8871, 8420, 54829, 34070,
    139949, 78448, 26387, 189854, 195555, 2216, 10725, 27785, 119766, 43678, 24551, 8021, 21219,
    64789, 24473, 77018, 89060, 21274, 145105, 10178, 214360, 28751, 136167, 25475, 133864,
    134888, 27536, 73589, 20287, 43908, 25072, 27849, 46845, 27631, 77174, 278202, 2093, 131613,
    9360, 24727, 101273, 255742, 106239, 106389, 65200, 71052, 9488, 9584, 101510, 149479, 28563,
    28582, 215150, 50295, 119871, 102208, 28688, 24829, 227111, 25399, 3677, 93101, 102927, 25548,
    11705, 12860, 170334, 169128, 93384, 191238, 137092, 75568, 123328, 176096, 25791, 237334,
    51285, 123808, 291832, 280467, 118864, 108780, 29143, 208264, 234270, 78170, 126754, 6017,
    285097, 208564, 108815, 252765, 32410, 16708, 167573]
private theorem eq46 : m42 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [188514, 23933, 7312, 81, 23910, 63, 18352, 112, 7290, 205342, 7349, 160, 47011, 24358, 42381,
    73522, 209, 18748, 7637, 18537, 24165, 35906, 193271, 41211, 7436, 7584, 30303, 7484, 118281,
    118297, 35978, 71524, 43584, 200075, 35952, 107674, 7510, 176248, 19046, 100502, 100419,
    24154, 203662, 100458, 53982, 24233, 105972, 18696, 34070, 53985, 242243, 100879, 24619,
    176318, 118326, 216542, 27664, 878, 54829, 77153, 233597, 109459, 134356, 727, 64744, 33297,
    8518, 118367, 33286, 8021, 8060, 64316, 218919, 189854, 8191, 35545, 8367, 100549, 8772,
    26387, 8648, 8871, 21203, 26704, 7717, 176455, 85226, 46876, 2208, 10725, 2370, 29732, 34412,
    24551, 44101, 34140, 968, 19003, 225980, 132768, 70749, 24473, 77282, 20308, 79660, 161952,
    21274, 2171, 101273, 10058, 106389, 71052, 57712, 247394, 247723, 102608, 13146, 106055,
    88877, 19365, 19544, 76770, 1384, 43908, 142157, 21219, 101005, 27401, 54084, 77018, 819,
    151066, 77174, 278202, 2093, 165277, 128962, 118496, 227086, 175533, 149390, 9488, 246610,
    140150, 9584, 20558, 20703, 28563, 28582, 118560, 102204, 34666, 25346, 13049, 28751, 10421,
    89570, 57117, 201067, 25399, 46140, 110101, 101816, 210689, 140795, 33716, 114524, 187735,
    31798, 11705, 57527, 78533, 193742, 133864, 12860, 34031, 1324, 20287, 46845, 9862, 131613,
    19909, 133825, 19946, 209858, 155604, 10166, 9621, 101506, 102745, 190286, 151995, 79517,
    102757, 34518, 12134, 33213, 37208, 4028, 200827, 119869, 56420, 12262, 49633, 3457, 3495,
    50475, 131687, 3621, 24829, 227111, 93101, 31730, 11445, 44669, 57243, 34357, 110140, 25475,
    70078, 25548, 42940, 12726, 11732, 223556, 120463, 90410, 33368, 25696, 268208, 289021,
    170334, 140950, 93384, 212859, 219796, 141004, 212941, 218955, 260296, 119462, 162426, 201653,
    123328, 217120, 222621, 118719, 51285, 118726, 291832, 22785, 103583, 29143, 119590, 124178,
    126754, 119626, 208564, 108815, 197906, 275773, 39908, 182088, 32410, 244253, 6879, 108853,
    247857, 16708, 290061, 16888, 35059, 35781, 239481, 193926, 75968, 46357, 286260, 291271]
private theorem eq47 : m36 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [23951, 70611, 26174, 47356, 30245, 54159, 26432, 107684, 88753, 27416, 83740, 43204, 7498,
    134907, 24582, 160866, 47762, 8393, 112801, 20258, 176494, 131410, 54032, 216068, 1675, 10102,
    109107, 111922, 30392, 36376, 175445, 180523, 9507, 50365, 102527, 8127, 88368, 46558, 25072,
    27849, 7883, 27631, 100650, 100726, 128916, 134759, 24727, 48973, 181304, 34476, 101221,
    145316, 65914, 44596, 121049, 128544, 28790, 119196, 102927, 126720, 67151, 121084, 13337,
    177716, 282134, 14474, 237334, 14636, 281729, 210196, 86829, 219154, 118864, 285097, 15514,
    119813, 228776]
private theorem eq48 : m47 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 18351, 30245, 95956, 35484, 54159, 203, 47356, 18653, 27416, 7953, 171857, 35895, 31342,
    106335, 8036, 128008, 256382, 45499, 161275, 109111, 142333, 20357, 120853, 100481, 24202,
    74676, 43970, 561, 36376, 209816, 84724, 176577, 144430, 1675, 18870, 34425, 176494, 8127,
    79149, 25072, 27631, 100650, 581, 30394, 30418, 100726, 216068, 135371, 140424, 34476, 101221,
    33671, 102096, 156379, 44596, 121049, 119196, 237279, 282470, 293107, 41924, 149817, 177716,
    14474, 281729, 210196, 242919, 39325, 255220, 46318]
private theorem eq49 : m47 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 20 24 m49 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [181188, 32, 76173, 63844, 35385, 18351, 30245, 400, 18505, 7306, 47282, 33518, 188545, 256382,
    47752, 26174, 35484, 171865, 101, 106335, 161275, 7941, 111922, 142333, 203, 176494, 43204,
    45499, 20357, 1264, 48118, 34425, 944, 561, 109111, 9360, 21260, 10102, 56002, 215141, 21765,
    121049, 13337, 165594, 293107, 149817, 13670, 46318]
private theorem eq50 : m47 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [23951, 76173, 63844, 7306, 26174, 70621, 31198, 47356, 400, 24019, 30245, 121793, 100761,
    35484, 47752, 88753, 47282, 201, 7397, 134907, 18677, 43204, 101, 7498, 106542, 160866, 36462,
    1264, 20258, 944, 8963, 24582, 111922, 30392, 175445, 20357, 10102, 181304, 50365, 11754,
    34425, 25072, 7887, 100744, 26754, 121999, 10437, 119196, 12581, 25626, 13337, 149817, 281729,
    275165, 285097, 239291, 46318, 228776, 35768, 138956, 47214]
private theorem eq51 : m47 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [188514, 7312, 7306, 26174, 70621, 81, 18352, 23910, 30245, 23951, 7290, 101, 205342, 7349,
    118281, 41211, 180216, 7510, 30303, 24165, 7584, 7637, 18537, 31198, 7498, 118297, 29686, 209,
    68806, 73522, 24154, 7484, 88753, 112801, 134907, 83740, 43678, 105972, 70677, 7436, 107684,
    27414, 19046, 53982, 27664, 203662, 53985, 131525, 27337, 71851, 47752, 43204, 1407, 71720,
    176318, 233597, 109459, 26387, 189854, 100861, 200075, 33297, 968, 200126, 64316, 160866,
    175445, 100744, 8518, 24233, 100930, 166297, 27461, 111922, 36462, 47762, 24473, 118367,
    27785, 64744, 176285, 100983, 36376, 121914, 878, 77153, 109884, 27401, 176455, 30392, 139931,
    30438, 8648, 10102, 33286, 8871, 27686, 21203, 24551, 25027, 36432, 24582, 142157, 94705,
    100997, 8614, 195555, 180523, 163761, 2171, 27909, 9472, 71052, 2354, 247394, 247723, 11728,
    13146, 100879, 43908, 25072, 46845, 54032, 161952, 128962, 101273, 2216, 20424, 28361, 194882,
    255742, 106239, 149390, 9507, 164857, 142535, 10166, 101506, 28582, 12976, 122258, 102204,
    50365, 21676, 34666, 267940, 214360, 25399, 37418, 28832, 25475, 31798, 94962, 11667, 86562,
    66152, 90410, 193742, 12838, 133864, 12860, 8415, 19544, 8127, 34140, 88368, 20287, 27849,
    27482, 20308, 128916, 46876, 114187, 134759, 131613, 9360, 89060, 79660, 106620, 10725, 21320,
    169748, 87597, 246610, 131562, 235275, 181304, 26754, 9584, 9621, 10926, 145316, 198886,
    177026, 125863, 200951, 12912, 233639, 11180, 28563, 220520, 201054, 102175, 11221, 118560,
    120970, 56420, 44557, 46625, 28688, 12329, 20790, 11283, 218377, 49633, 120058, 44596, 106924,
    24829, 12449, 11418, 31720, 211463, 3677, 93101, 11445, 114469, 28790, 102473, 119196, 72744,
    183437, 126720, 12671, 41447, 223556, 106494, 127948, 13337, 170334, 184870, 212859, 229368,
    173653, 59448, 141004, 119462, 123167, 137298, 268254, 201653, 123328, 238865, 271839, 14474,
    178296, 115715, 14636, 119500, 130209, 281733, 51285, 51314, 249252, 285381, 118726, 198928,
    86829, 252395, 193006, 5714, 22938, 258194, 270738, 108780, 29151, 234270, 153230, 119590,
    15286, 15443, 126754, 51780, 150964, 285097, 119626, 15514, 6139, 246926, 108815, 239291,
    196878, 32430, 34949, 268775, 228776, 290061, 287512, 167573, 47214]
private theorem eq52 : m36 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63820, 32795, 24019, 78788, 78747, 265, 118311, 47011, 43137, 183709, 190404, 118424, 29773,
    131816, 107675, 113489, 1261, 85730, 9356, 18650, 73551, 134888, 1981, 69249, 72092, 150747,
    190461, 79581, 21274, 1675, 69356, 87569, 127583, 55294, 222916, 35405, 106055, 8729, 48242,
    29754, 76268, 26291, 29957, 195483, 48973, 20464, 77373, 69516, 171985, 31894, 2565, 106900,
    142836, 136521, 167969, 113343, 119766, 278223, 75568, 30714, 33811, 226977, 286260]
private theorem eq53 : m52 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [63, 24358, 18748, 78747, 43648, 47011, 47356, 35978, 118428, 29769, 193271, 107674, 20258,
    150747, 216542, 100458, 29732, 134888, 69249, 29754, 33227, 190461, 79581, 21274, 1675,
    119839, 102405, 119717, 106055, 26432, 1981, 26704, 19365, 54829, 125825, 48242, 46558, 29957,
    64789, 195495, 136327, 254237, 48973, 55294, 119731, 77373, 215150, 2565, 193688, 102208,
    106900, 142836, 28751, 110101, 101816, 3713, 112383, 120463, 119766, 102608, 75568, 30714,
    210196, 25901, 213629, 16737, 35781, 286260]
private theorem eq54 : m52 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [63844, 149140, 24019, 160, 63, 24358, 18748, 400, 176248, 47282, 7397, 47356, 265, 34070, 112,
    201, 19160, 118428, 18677, 20258, 150747, 7776, 18650, 107674, 8191, 54829, 944, 106542,
    216542, 21274, 267268, 106055, 29732, 125825, 8729, 76770, 1384, 161296, 7717, 7887, 106023,
    20703, 12963, 2565, 102208, 102405, 101816, 142699, 10437, 12581, 114524, 120463, 11754,
    33368, 93384, 244162, 130507, 22918, 46318, 6879, 108853, 16745, 35781, 275409]
private theorem eq55 : m52 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [63844, 32795, 149140, 24019, 63, 18748, 24358, 400, 47282, 265, 18719, 118311, 85730, 29769,
    20258, 1261, 7776, 18650, 8191, 54829, 106542, 29754, 150747, 216542, 79581, 21274, 127583,
    119717, 134888, 19365, 69249, 8729, 8963, 76268, 161296, 7883, 64789, 9862, 195483, 20464,
    20566, 92737, 77373, 12963, 31894, 2565, 193688, 106900, 28751, 101816, 12581, 11754, 12783,
    113343, 33368, 30714, 33811, 25901, 291041, 16737, 275409]
private theorem eq56 : m52 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,4,3) (1,0,1) R08.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,4,1) (1,0,1) R08.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,4,1) (1,0,1) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (4,0,4) (3,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,4,3) (1,0,1) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,2,-1) (1,0,1) R08.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done17 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,2,-1) (1,0,1) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 23 dirs19 dirs23 (4,0,4) (-5,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (4,0,4) (-7,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 23 dirs19 dirs23 (4,0,4) (-3,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 23 dirs19 dirs23 (4,0,4) (-1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 23 dirs19 dirs23 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 19 23 dirs19 dirs23 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo5.R08.PosY
