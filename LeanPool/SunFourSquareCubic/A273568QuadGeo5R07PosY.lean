/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R07Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R07.PosY
/-- Packed bitset 0 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask0 : Nat := sunMask% [
  "f8b889fffffff8e88dffa89bf8f88bffaaabfff98bf8f8fdf8b8f9ffffffffbaebfafbfbfcf8d9f8ac8ffa",
  "feabfdefcffaaeabfca889f9f8a9ffab8bf8b98dd9a9f9d8ed8dfaabbbd8ab89ffffffd8ff8bf8f989d8a9",
  "89fffffffffbefffffffdfab89f8adcffaafabfdefcffaafabd8a9a9d9a989daaba9cdfccfffffffcceecf",
  "fdeedfecfdcfffedcfccfdffecffcfccecg14/ddfdffccecefcceccffeeeefffffffeeeeffccefdfcdefcf",
  "cceecfe8b889eda889eaea8dfff89be8a88bfff899eaf98ff9fff9e8a889ffffffefefefe8ffabeca889e8",
  "ad8feaaeabecfecfeabfabeff889fdeccdfdffddc8b89dc9a899c8e89deaaabbffffffffa899fffffffbfb",
  "bbccedddffffffefaffbc8b99bffffffeaaebffeeeffccfedfebaebbg13/8aad9g120/efbaebdfa889cfe8",
  "8dcff899cfaaf9ffa8c9cff9cbcff889dfa8f9ffffffefaaebcff9fbcfa889efaeafffffffcfeeffefeeef",
  "efaf8defaeabeffa89f8b989f9aa99f8e8fdf8a8d9f8a889ffb9f9f9f98bfcfccff8bc8g14/8f9fbfcf889",
  "fcac8ffaaeabfceecffbffbff8a889ffaaabf8aa89fbbbbbebaaabeeeaafeaaabbebaaafffaafbeafffbef",
  "faafeaeaabffffffefaeebefbbabeeaeabeaafafeaaeabeeeeefeaafabeaababebaabbeeaaabefbfabcdaf",
  "fffeefafccaf9bccef8bffefefffffffccff8bccaf8bg12/eebfabccef8bcfaf8fffbfbbccefcffeafabec",
  "affbcdaf8bddbf9bfffb99c9fa89e8fa8deffa99c8ffa9fffa9fc8fbabc8fa89c8faabffffffeffaefc8fb",
  "8bccfa89c8fe8feaffabffffffeffeabc8fa8fc9faa9c8faa9g120/c8f8ffc9fcf9d9f9fdc8f9ffe8f8f9f",
  "ffffdcafbfbeafafbfff8fbffffffeffaffffffffccf8f9c8fcffeafefbccfeffeffffbc8f8f9cffcfdfbf",
  "bfbe8f889e9e8f9f8ff8de8e899e8e889fffffff9f99bf8f889f8e989ffffffefeaefe8fdcbececcdfaeea",
  "feaeeabeceecffbffbbf9fb99ebe88fe8eb89eeffafebafaffaefafeaafbfeeefefffafafeaffafeaffeff",
  "aafag13/eeffefeeafffffbfbfeaafbfffffffefafafeaafafebafaffaafafffffffefacadeffeadefeefd",
  "efaca9ffaca9effdabeffca9efaca9ffffffefaeebefbfabefacb9efacafffbfbbefeeefffffffefecbdef",
  "acfdefbef9ffb9f9f9f8f9d8e9fddca8f9ffa8f9ffa8f9d8f9fbd8f8fbdfa8f9fffffffffafbd9b9fbdcaa",
  "fbfcecffffaefbfffffffaaefbd8a8f9fbaafbdceeffc8b88bc9aa8fcce88g15/af8bc8f98bc8f88bg12/e",
  "faeebc8b9afcce88bddfddfeaaeafcceecfeaaeabc8a88bc9affbcfaa9be8b8f9edfcfdffffffe8a8f9e8a",
  "8f9ffa8f9effbfbe8f8f9eca8f9ffffffefaafbefbbfbfdb9ffe8ecffffaefbefffffeaaefbfca8f9e9e8f",
  "9eafaf9caff89cbff89dbffffcabf9bcfaf8bffef89faff8fcafff9caaf8fffffffefafebcbbfebcfaf89e",
  "aafafefefefdeefcfeaaffbceefcdcfaf8dcaaf89ffffffcdeccdfeeeefdfb999c8a889ffa889f8f98bccf",
  "ccfd8f8c9ffffffefaeebe8b9abcce889c8acffeeefeffceecfeaeeabcfa889c9a8f9d8aa89ccfffdcdefc",
  "ffffffffceeddcceecdffedcdefffefeefeefcceccdffffffefeeefeeffeffceccdffffffeeeeefcceecfe",
  "efeffeeeeffcdeccdddffddebfafbdbf9f9faf8adcaacb9caa8b9ffa8edeafbabcbffe9dbb9b9ffffffffa",
  "aebcab9abcea8afcaacafeeeeefceeeefebeefbcee8a9cbacabcfaaag121/"]

/-- Packed bitset 1 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask1 : Nat := sunMask% [
  "f8b889fffffff8e88dffa89bf8f88bffaaabfff98bf8f8f9f8b8f9ffffffffbaebf8fbfbfcf899f8ac8ffa",
  "feabfdefcffaaeabf8a889f9f8a9ffab8bf8b989d9a9f9d8e98dfaabbbd8ab89ffffffd8ff8bd8f989d8a9",
  "89fffffffffbefffffffdfab89d8ad8ffaafabddefcffaafabd8a9a9d9a989daaba9cdfccfffffffcceecf",
  "fdeedfccfdcfffedcfccfdffccffcfccecg14/ddfdffccecefcceccffeeeefffffffeeeeffccefdfcdefcf",
  "cceecfe8b889e9a889e8ea8dfff89be8a88bfff899e8f98ff9fff9e8a889ffffffefefefe8ffabeca889e8",
  "ad8feaaeabecfecfeabfabeff889fdeccdfdffddc8b899c9a899c8e89deaaabbffffffffa899fffffffbfb",
  "bbccedddffffffefaffbc8b99bffffffeaaebffeeeffccfedfebaebbg13/8aa99g120/efbaabdfa889cfe8",
  "8dcff899cfaaf9ffa889cff98bcff889dfa8f9ffffffefaaebcfb9fbcfa889efaeafffffffcfeeffefeeef",
  "cfaf89efaaabcffa89f8b989f9aa99f8e8fdf8a899f8a889ffb9f9f9f98bfcfccff8b88g14/8f9fbfcf889",
  "f8ac8ffaaeabfceecffbffbbf8a889ffaaabf8aa89fbbbbbebaaabeaeaafeaaabbebaaabffaafbeafbfbef",
  "faafeaaaabffffffefaaebefbbabeeaaabeaafafeaaeabeeeeefeaafabeaababebaabbeaaaabefbfabcdaf",
  "fffeefafccaf9bccaf8bffefefffffffccff8bccaf8bg12/eebfabccaf8bcfaf8fffbfbbccefcffeafabcc",
  "affbcdaf8bddbf9bdffb99c9fa89c8fa8dcffa99c8ffa9fffa9fc8fbabc8fa89c8faabffffffeffaefc8fb",
  "8bccfa89c8fe8feaffabffffffeffeabc8fa8fc9faa9c8faa9g120/c8f8ffc9f8f9d9f9fdc8f9ffc8f8f9f",
  "ffffdc8fbfbeafafbfff8fbffffffeffafbffffffccf8f9c8fcffeafefbccfeffeffffbc8f8f9cffcfdfbf",
  "bfbe8f889e9e8f9f8ff8de8e899e8e889fffffff9f99bf8f889f8e989ffffffefeaebe8f98bececcdfaeea",
  "feaeeabeceecffbffbbf9fb99ebe88fe8eb89eaffafebafaffaefafeaafbfeeefefffafafeaffafeaffaff",
  "aafag13/eeffefeeafffffbfbfeaafbfffffffefafafeaafafebafaffaafafffffffefaca9effeadefeefd",
  "efaca9ffaca9effdabeffca9efaca9ffffffefaeebefbfabefacb9efacafffbfbbefeeefffffffefacb9ef",
  "acf9efbef9dfb9f9d9f8f9d8e9fdd8a8f9ffa8f9ffa8f9d8f9fbd8f8fbdfa8f9fffffffffafbd9b9fbdcaa",
  "fbfcecffffaefbfffffffaaefbd8a8f9fbaafbdceeffc8b88bc9aa8fc8e88g15/af8bc8f98bc8f88bg12/e",
  "faaebc8b9afcca88bddfddfeaaeabcceecfeaaeabc8a88bc9affbcfaa9be8b8f9edfcfdffffffe8a8f9e8a",
  "8f9ffa8f9effbfbe8f8f9e8a8f9ffffffefaafbefbbfbfdb9ffe8acffffaefbefffffeaaefbf8a8f9e9a8f",
  "9eafaf9caff89cbff89dbffffcabf9bcfaf8bffaf89faff8fcafff9caaf8fffffffefafebcbbfabcfaf89c",
  "aafafefefefdeefcfeaaffbceefcdcbaf89caaf89ffffffcdeccdfeeeefdfb999c8a889ffa889f8f98bccf",
  "ccfd8f889ffffffefaaebc8b9abcca889c8acffeeefeffceecfeaaeabcfa889c9a8f9d8aa89ccfffdcdefc",
  "ffffffffceeddcceecdffedcdefffefeefeefcceccdffffffefeeefeeffefdceccdffffffeeeeefcceecfe",
  "efeffeeeeffcdeccdddffddebbafbdbb9b9faf8adcaa8b9caa8b9ffa8a9cafbabcbffa9dbb9b9ffffffffa",
  "aebcab9abcea8afcaacafeeeeefceeeefebaefbcaa8a9cba8abcfaaag121/"]

/-- Packed bitset 2 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask2 : Nat := sunMask% [
  "fff8f9fffffffafc8fffa8fbfafaabffeaeffff99ff8f8fdfcfcfdffffffffbeeffffffffcfaf9f8fcafff",
  "fffffdfffffaaefbfcbf8dg13/dfdcfffe9fff8fdfffaeffbfaebeg14/cffcffeffeg11/efffffffffefcb",
  "fbeffffaeffbfdffcffaefebfff9eg14/dfecfffffffeffffffffeg11/ddfffffffedffcg22/dfffdfdffd",
  "dfceffffeeg10/efffdffdg13/ecffcdedecfdfefefdffffffeeffeffffeddfffddffdfffdedfccdg12/ee",
  "ffeffffffffeedefffffffedffcffeffeffffdddg12/effeffffffffc9fc9dg15/dddg24/efefffebb99bf",
  "fffffffeeffffeeffeffefffbaebbg150/cffc8dcff8f9effffbffffffcffddfcff889dffcffffffffeffa",
  "ebeff9fbfffaabfffeag10/efffffeefeffffdg13/cfdcfffeeddfcfcfdg21/ddffffffffcfcdg20/cfdcd",
  "feeeeffeeeeffdfefffffffffdfecdg132/efffeffffffffeffefeceffffeefefffefeg31/eeffeffcefef",
  "dfffefffffffccffdfffefefeg21/dffdfffbeffeffeffafbeeffeffffadffffbfbcefaffccfeeg14/efbd",
  "bfefacbfcfeffefffebfffffffffeffccfacg136/dffdffdffdffdg20/dg14/dg23/dffdffdffffffffdg1",
  "1/dffdg14/eafaaffffffffaffafeffafffaeabffffffffbfbbffafaaffeffefffffffffeaeffffffffeee",
  "fffbeeafeaeefffffffffbffbg19/eeffafebafeffaffafeaafffeeffefffefefeaffbfeeffeffeffeg13/",
  "eeffefffafffffbfbfebag11/eg143/b9f9f9f9f9fffdfdffffffffbbfbfff9f9f9fbfbfbfbfbfffdfdfff",
  "ffffffbfbfbbbfbfdfffffdfdfffffffbg13/bbbfbg24/ccfcg21/8fffff8f9fbg12/effefbfff9fffcfcf",
  "fddfdffeafeffcg11/ecfcg14/e8f8f9edfcfdffffffe8f8ffeefefffff8ffeffffbffffffeefeffffffff",
  "effbfbeffbfbfdf9fff8fdfffffffbfffffffafefbfcfffdg12/eaff89dfffffdbg10/efafafffefc9faff",
  "9fcafff9efffcfffffffefffebffffffffefcdfeafafffffffdeffcffbbffbceffcdg18/cdffcdfefeefdf",
  "f9f9fefaabfff8cdfdfb9fecfccfddfdddffffffeffeebeaf9fffcfa8bd9fcfffeffeffefeeffafefbfff8",
  "f9g132/ebfffbdbfdf9fafdadcafffdeaffbbfffdefeeffbbcbffe9dffdg14/eaffabfefdaffeffafeeffe",
  "fcefffffbfffbfefda9g132/"]

/-- Packed bitset 3 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask3 : Nat := sunMask% [
  "fff9g11/cffffacfffffbefffeaeffff9g11/cg10/beeg16/dg16/bfffffbg18/dfffff9fffdfdg89/bg15",
  "/dg19/eg47/dfffffdfffdfdfffffeg33/dffffffecfffefeffffffffeeffeffffefffffdffffffffedfce",
  "g14/effeffffffffeedeg49/edfcg17/dg26/efefffffbfbfffffffffeeffffeefffffeffffbfbg151/eff",
  "fefcffcg17/dg23/aeffff9g23/effffffffeg270/effefeefffffeffeg38/effeffdffeg25/eg32/effff",
  "fffffeffeffffeg15/efeeg14/eg35/efeg140/dffdffdffdg59/dfffffdffffffffdg42/effeffffffffe",
  "eg22/effeg21/eeffffeeeg43/efafffffffffeeafffeeffffffeg16/eg17/effffffafffffffffefag285",
  "/eeg46/effffffffbg14/eg18/eg17/dfbffeffcffffffffeffcffeffffffff9g14/effeg11/bfffffbfff",
  "df9fffdfdg42/bg19/efafag11/bg19/efffeg14/effag11/efffbfffeg23/dfffffffffefdffdfffffbaf",
  "fffaeffffbbfffffffdg14/eeffffbffffffaffffcg23/ag147/effefefffffeeg14/bg26/effag13/eeg2",
  "0/bg133/"]

/-- Packed bitset 4 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask4 : Nat := sunMask% [
  "g13/eefffffafffffffefffafeg29/effeg12/ag13/efffbffffeag21/ddfffffdg23/dffbffffffffdg26",
  "/bg23/bfdg15/bfddg22/efffefffffffeeg28/ddffffcg12/eg28/ceffefffffffffefeffeeg33/eeffeg",
  "14/effeffffffffeffeg37/ddffbfcdefffcfefffffag11/afbg14/dg10/efefffdfbfbfffffffffafbfff",
  "eg11/bfbg505/cdeffffeefefcfefffffefeg38/effffcdefeg25/efefffffffffddg10/ddffffffffeg11",
  "/effffffffdg11/effeg11/efdcffffddfffffefffffeg16/dg143/cfffffdg11/eg11/eg23/eg11/dg29/",
  "eg18/dffbffdfffffeffefffffffefefaffffffffdffbffffffffcffafffffffefefeffcffeffdefffffef",
  "ag31/ecffafffffffffafefffefefefafffefefefffbg19/eg17/efefafffffbfffefag11/bfffefag13/e",
  "g128/dffffdfeg22/cg10/dg25/effffcefffffeg15/dcg10/dcg17/ceg17/efffecg22/efeffffcffffdd",
  "fffffdffffefeg15/cceg16/dfffffdg12/afffefffffffag17/bfffffffffefefffffbffffdbffffcg23/",
  "cefffffffffeeffffdfffffdfffefdg13/afafffffbg13/dfbfbg11/efffffffdffffffeafag11/efffbff",
  "fdfeg21/cg41/dg11/eg11/cg11/eg29/dg138/effefefafffefafffffffffefffbg11/bfffffffffefeff",
  "effafefafafffffffeeeg15/efeg135/"]

/-- Packed bitset 5 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask5 : Nat := sunMask% [
  "g20/ag43/eg29/efffbfffffag263/eg70/effeg38/dg18/ag11/eg16/dg12/eg17/bg17/bfbg505/ddg10",
  "/dg107/ddg58/dg367/efffffefeg47/efffffffffeg53/eg29/eg142/dg40/dg30/cg142/eg37/ag11/ag",
  "29/efffffbg35/eg15/dfffffdfffeg15/bfbfffffbg13/dfbfbg27/afag11/efffbg27/cg41/dg209/efb",
  "fffffbg75/efeg135/"]

/-- Packed bitset 6 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask6 : Nat := sunMask% [
  "g20/ag43/eg29/efffbfffffbg21/dffffffdg35/dg52/dg17/ddg70/dg55/effffeg34/eeffeg14/effef",
  "fffffffeffeg37/ddffffcfefffcfffffffag11/bg29/efffffbfbg27/bfbg512/effffeg48/effffddg52",
  "/dfffffffffeg32/effeg14/effffddg28/dg143/dfffffdg59/dg48/dg11/effeg32/eg23/defffffefeg",
  "45/afffffffffefeg11/bg41/afffffbg21/efbg268/eg89/eg36/ag11/ag29/efffffbfffffbg71/bfbg3",
  "5/eg14/eafag11/efffbg27/dg41/dg23/dg180/effffefafffffbfffffffffeg37/ag27/eg137/"]

/-- Packed bitset 7 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask7 : Nat := sunMask% [
  "g20/ag43/eg15/ag13/efffbfffffag21/ddfffffdg23/dg11/dg52/dg145/effffeg65/effeg57/ag41/e",
  "g17/ag17/bfbg625/dfffffffffeg50/dffffddg28/dg258/dfffffdfffffeffeg32/dg17/dfffffdeffff",
  "fefeg32/dg22/efeg53/eg27/efeg268/eg18/efffeeg24/eg77/ag11/ag17/bg11/efffffbfffffbg29/e",
  "fffffffffeg39/bg15/bfbg11/eg15/afag11/efffbfffffeg21/cg41/dg23/cg180/effffefbfffffbfff",
  "ffffffeg35/efag27/efeg135/"]

/-- Packed bitset 8 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask8 : Nat := sunMask% [
  "2f28ff6ff4f4ff6cf56f64f77ff4f42f3ff02f61ffafafff2f31f66f74f4fffaf2ffffffff6cf43f20g10/",
  "2ff23fb3f12ffff3ffffffafeaf8ffffff41f0f4454ff5333ff35555f5999ff82f66f389fff80d30f68500",
  "f023f3f2fffffff10cf0118fff0750fff72fffffffff23f2f7ffffff1142f04942ffcffff95d5dfd09f4fb",
  "ffffff09fff80f40fb898ff8fd3ffe0d00f86ff6feeb3ffaffffff1968ff1b51fffb2ffa4f47fc2bfffbff",
  "ffff4d4ffc0102ffcdf8f8ffffff09fcf3ffffff89fff81f68ff898ff81f35f72722f267f6f689fff0f55c",
  "f43322fffffffff3aff2899ff823f2f3ffffff0146f00f40ffcff8ff4f4effff45ff5f44ff4f5fffff40g1",
  "4/1f40ffaffaffaf4fffff48ff1f64ff0f44ffffefff2f63g14/0f42ff0181ff45f5f4677fff2767f35545",
  "f6111ff06f63f3f98ff82fb3f64565f423fbf281fff0ff19f11109ff4341fff32ff389cbf8g12/5153f085",
  "80ffffffff45ecf50585f3ffffff059ff0ffc0f38daff80db0ff0584f137f2f2858ff0f5a8f015a4ff07c0",
  "ffffffff0583f867f6f7ffffff2fe2f211ffff43fff1454ff5010fff555ff5a11ff01f5ff38f8ff80dbff6",
  "056ff833fff3g12/150fff236ffff32ff2090fff2ffff3ffffff89cff805f0ff4ff0f045fcf595f4f355f4",
  "f427fff00ff0f3bffffb0df1ff05f0f027f2f2f5fff0fff8f415f0ffeff2fff7fffa15f3f0f7f2fbffffff",
  "15f2f0f989ff41f3ff45cdf54105f35545f4431ff00f49ffffffff0d31ff0df1f0fffffff12ff0fdcdfc11",
  "09ff4f45ffffeffb23f3f323f7f3ffffff0543f051f1ff41f2f1454ff5010ff355f6f5031ff1ff40f38dff",
  "fd1d33f705f0f9abfafb810ff1f108fbg13/32ffb412bf333f2f3ffffff114af189c9fff9f9ffffeeff898",
  "cfbddccfc999ff89ff8fff98ff88db8fe8d8ff8affbfb898ffff988f8fdfcff8bc8ffffaffa9d8bf8abfaf",
  "bfffffff9ebfcg120/010fffc9fffb474df50104f3f554f5g12/898ff9cdf8ff0700f333f6f3g12/1100ff",
  "0340fff32ff70107f123f6f3ffffff4142f1ffabfffbfefbf76ef7ff37f3f7e6f6ff3ffaff62f3fbaffaff",
  "fffff727f2f3fafff76ff6f7aaf2f332ffff6ffff32fffff23f6g13/362f2f3f2fff9f0f0f54cf5f326f3f",
  "d44f4f11ff1ff51f3fb8ffffd7ff6f5f0f0fff2f2f50ff0f119f1fffffff368fff77ff6f103f0f3f3f7fff",
  "ffff943g122/0100ff41f0ff455cf50904fbf544f4011fff0f48f3f9fff8fd31fef511f123f2f3818ff0f1",
  "0fff1104ff03f8fffbaffaffffff23f2f3ffffff4546f4a190ff6ff0f065ccf5fffffffffcfc21fff03fd1",
  "f3f98ff92db0f6ffffff23faf2afdff1ff88f0f3b3ff23cffff3fff2f393f127f2f3ffffff75d7f54de6ff",
  "41f6f0556ef50126f3556ff4017ff0ffffff8baff80d32f6052af023f2f2933ff9f12af05566g10/3ff3f1",
  "b3f1f7f2ffffffff0166f499b9fff5f5ff555dff5555ff5577ff371fffff53ffb99fff1d31ff1f11ff33f3",
  "ff993ffff33bfff111ff3359fff77fff3373fff3g10/9153g122/01f0ffc9f8f847fcf70ff6f355fcf441g",
  "10/89fff80ffff60ff0f0ffffffe3fff2f9f8f811f8ff0ff0fff3fff201f3f0f3f2f3g12/47f4ff53f1f04",
  "75dfd0714fb5755f5031ff0g12/8ff8fe0710f02bf2f28b9ff8f3f8f0ffffff4f54fff3bff2ffffff23f2f",
  "3ffffff0352f0"]

/-- Packed bitset 9 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask9 : Nat := sunMask% [
  "2f20ff6ff4f4ff6cf56f64f77ff4f42f3ff02f61ffafafff2f31f66f74f4fff2f2ffffffff6cf43f20g10/",
  "2ff23f33f12ffff3ffffffafeaf8ffffff41f0f0454ff5333ff35555f5999ff82f62f389fff80d30f60500",
  "f023f3f2fffffff108f0110fff0350fff32fffffffff23f2f3ffffff1142f00902ffcffff95d5dfd09f4fb",
  "ffffff09fff80f40fb898ff8fd3ffe0d00f86ff6feab3ffaffffff1920ff1b51fffb2ffa4f47fc2bfffbff",
  "ffff4d4ffc0102ffc9f8f8ffffff01f4f3ffffff89fff81f60ff898ff81f31f72722f267f6f681fff0f55c",
  "f43322fffffffff32ff2899bf823f2f3ffffff0142f00f40ffcff8ff4f4effff45ff5f44ff4f5fffff40g1",
  "4/1f40ffaffaff8f4fffff48ff1f60ff0f40ffff6fff2f63g14/0f42ff0101ff45f5f4677ff72327f35545",
  "f6111ff02f63f3f98ff82f33f64565f423f3f281fff0ff19f11101ff0341fff32ff3898bf8g12/1153f005",
  "80ffffffff45ecf50585f3ffffff059ff0ffc0f38daff80db0ff0580f137f2f2858ff0f5a8f015a0ff07c0",
  "ffffffff0583f067f6f7ffffff27e2f211ffff41fff1454ff5010fff555ff5011ff01f5ff38f8ff80d3ff6",
  "052ff033fff3g12/110fff236ffff32ff2010fff2ffff3ffffff89cff805f0ff4ff0f045fcf515f4f355f4",
  "f405fff00ff0f3bffffb0df1ff05f0f027f2f2f5fff0f7f8f015f0ff27f2fff7fff215f3f0f7f2f3ffffff",
  "15f2f0f989ff41f3ff454df50105f35545f4011ff00f41ffffffff0d31ff05f1f0fffffff12ff0fdcdfc11",
  "01ff4745ffffaffb23f3f323f3f3ffffff0143f011f1ff41f2f1454ff5010ff355f6f5011ff1ff40f389ff",
  "f91d33f705f0f1abfafb810ff1f108f3g13/32ff30123f333f2f3ffffff1142f18989fff9f9ffffeeff898",
  "cfbddccfc999ff89ff8fff98ff88db8fe8d8ff8abfbfb898ffff988f8ddfcff8bc8fffbaffa998bf8abfaf",
  "bfffffff9ebf8g120/010fffc9fffb454df50104f35554f5g12/898ff98df8ff0700f333f2f3g12/1100ff",
  "0340fff32ff30103f123f2f3ffffff0142f1fbabfffbfafbf76ef7ff37f3f766f6ff3ff2ff62f3fbaffaff",
  "fffff723f2f3f2fff76ff6f32af2f332ffff6ffff32fffff23f2g13/362f2f3f2fff1f0f0f54cf5f326f3f",
  "544f4f11ff1ff51f3fb8ffffd3ff6f5f0f0fff2f2f10ff0f119f1fffffff360fff77ff6f103f0f3f3f3fff",
  "ffff143g122/0100ff41f0ff455cf50104f3f544f4011fff0f40f3f9fff8fd31f6f511f123f2f3810ff0f1",
  "0fff1100ff03f0fffbaffaffffff23f2f3ffffff4546f42190ff6ff0f065ccf5fffffffdfcfc21fff03fd1",
  "f3f98ff92db0f6ffffff23f2f2af9ff1ff88f0f3b3ff23cffff3fff2f393f123f2f3ffffff75d7f54566ff",
  "41f2f0556ef50126f3556ff4013ff0ffffff8baff80d32f60522f023f2f2933ff1f12af05566g10/3ff3f1",
  "33f1f3f2ffffffff0162f099b9fff5f5ff555dff5555ff5577ff111fffff53ff999fff1d31ff1f11ff33f3",
  "ff913ffff33bfff111ff1351fff77fff3333fff3g10/1153g122/01f0ffc9f8f845fcf70ff6f355f4f401g",
  "10/89fff80ffff60ff0f0ffffffa3fff2f9f8f811f0ff0ff0fff3fff201f3f0f3f2f3g12/47f4ff53f1f04",
  "75df50314f35755f5031ff0g12/8fb8fe0710f023f2f28b9ff8f3f8f0ffffff4f54fff33ff2ffffff23f2f",
  "3ffffff0352f0"]

/-- Packed bitset 10 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask10 : Nat := sunMask% [
  "6f78g10/7cff6f64ff7ff6ffefffffef69ffefafff6f75ff6f75fffffeg14/7ff0g16/b3ff6g26/0ff6d5f",
  "ff733fff55fffff9dfffefefffc9ffff4d74ffc704ff6ff3fffffffff1fffffbag10/73fffffffff7bfag1",
  "4/6d5effdfffffff5ffffffeffffffff7dg11/ddg21/ef7fffffffff5dfcff7fddffff7fffff5fff6g143/",
  "cff8ff6f7eg10/44ff7f5g27/efffffef6fffffffff5fe4ff6f44g10/73g20/e3efffefffffff7ffff76ff",
  "ff76ffffbg11/befffefffffe76fffefffffebg11/36fffe76ffff7fffffbeg21/e5g10/4dfcff47fdg17/",
  "dffcfffff4dfcff47fdff7ffaffeg11/77feg15/5ffff67feg15/5g11/ddffff7fffff5g12/dfffffcffff",
  "dfffff76g22/54ffff76fffff7ffffd5g142/9g10/4fffff63ffff55ffff67ffff4g11/4g18/bfffffdfff",
  "f51g17/3ffff63g19/5fffffffffd5ffff78ffff5f6fff75fffff7bfffdfffffd77fff7f4g17/ag15/73ff",
  "ff56ffff7fag14/efc9g11/effffffffddfcfff9dg10/98fffcdfcffefffffeffbfffffffff9fcfffdffff",
  "ffcdfffffffffd8bfffbfag134/636fffffffff6fffff6ffefffffeg14/ebffffeffeff672eff7ffeg27/3",
  "fffff32g41/bffff7ffffff7fffff7g16/72g22/bffffff6ffff77fffff7g261/63eeff6ffeffeffeffffa",
  "effffeeff63ffff7feffffbg11/7ffff6ffaffefaffff3ffff7bbfff63fefffbbfffffffff67feg16/dbff",
  "effcffffddg11/cffefffffffddffff8fffeffcffffffffeffbffffdffffff9ffffbbffefcg12/bffeffag",
  "14/efeeffeffeffffffffefeeffffefffeg11/ebafffeffeffffeefffffffffbbffffbfag16/bffffbbbg3",
  "2/7f7fff57f5ff7f77ff7f5fffff5bfff99fff5f77ff5fd5ff7ff3fffb3ffff3fbfff111fff37ffff77fff",
  "f373fff3g136/63f7ffcffdfffffdff4ff7ff55fdff69g10/c9ffffcfffffcffdffffffffebfffffdfdfff",
  "3g17/1f7fff3g28/df5dffcfdcfff75fffe3g22/c754fffff2ffefdffff7f8ffffffffef54fff3g10/e3fa",
  "g14/"]

/-- Packed bitset 11 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask11 : Nat := sunMask% [
  "fff8g11/cffffeefffffeg11/9g11/dg11/eg17/cg16/bg30/8fffddffffbg12/dg10/9fffffdfcffffeeg",
  "21/beg24/ag17/eg10/dffffffeg21/dg35/dfeg20/eg149/effeg16/dg33/efeg11/eeffffeeg164/cffe",
  "ffcffdg17/dffcfffffcffcg11/affeg35/eg18/dg47/dffffffeg22/dcfffffeg154/dg16/eg54/dffffd",
  "g23/eg20/dg10/dfffffdg11/dffffffbg17/cg17/ag22/effffffag254/ebg10/efffffeffefffffeg20/",
  "effeg11/eg34/eg41/bg58/bg281/bg10/efffffffeg22/bg22/efeg10/bffffebg16/eg23/effcg17/eg4",
  "7/dg26/eg17/eg41/ebg12/eg10/bbg29/bg39/dffdg17/bfffdffffdg18/bfffffffbfff9fdg158/ebfff",
  "fcffdfffffdffcg23/c9ffffcffffffffdffffffffebfffffdfdg56/dffdffcffcg35/cfffffeg11/8ffff",
  "ffffeffeg32/"]

/-- Packed bitset 12 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask12 : Nat := sunMask% [
  "7ffcg11/cffff6efffff6ffefffffef6fffefffff6f77fffff5fffffeg14/7ff4g17/7g33/ddffff77g11/",
  "dg10/dffffff77fff755g15/5ffffffeg10/77g12/eg82/7g12/dg10/7fffff7g147/dg71/5ffdg39/7fff",
  "feg12/77fffffeg21/effffff77fffefffffeg12/76ffff77ffff7ffffffeg142/5g12/dg40/7g29/76fff",
  "ff7ffffdg143/dg16/77ffff7g48/dffff5g23/eg20/5g10/dg12/6ffffdg22/7f5g17/eg21/7effffffeg",
  "46/dg10/dg29/dfeg10/eg18/eg134/77g10/effffffffeg33/7fffffffeg33/7eg107/effff7g268/77g1",
  "0/effeffffefffffffffefffff7feg21/effeffefefffffffff7ffffff7g16/effeg20/effcfffffdg11/e",
  "ffeffffffffdg35/dg26/eg20/eg22/efffeg20/eg23/eg284/77f7ffcffdfffffdffffffff7fffffeg11/",
  "cfffffeg17/eg12/7g17/5f7g41/effffffffeg32/6g23/6g17/eg14/"]

/-- Packed bitset 13 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask13 : Nat := sunMask% [
  "7f7g17/6fff7g13/7fffffafff7f7g27/7g19/bg30/4ffffdffff73g11/dfffffeffff9ffffff77fff754g",
  "15/1ffffffag10/77g10/bfag28/dffffffeg21/ddg23/7g17/dfffff7fffff5g262/bg17/77fffff6g28/",
  "76g10/bg11/76fffff6ffff7ffffffeg33/ddffff57g19/dffdg12/7fffffffeg14/77g17/7g23/dg42/eg",
  "10/7g30/eg154/9g10/dffffffbffffdg42/bg10/d7g17/7g25/5g10/dg12/effffdfffff7bg10/77fff7f",
  "4g17/ag15/77fffff6ffffffag46/dg10/bfffffffeg21/9fcg10/cdg10/abfffbfag134/7g17/7g37/bg8",
  "3/bg17/7g16/7g30/7ffff77g267/7bffff7g19/efffffffff7feffffbg24/affff3ffff7fbg202/bg23/b",
  "bffffbg24/bg267/dffdfffffdfffff7ff5ffdg14/dg24/bg31/7g32/dffdffdffcg41/2g39/bfag14/"]

/-- Packed bitset 14 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask14 : Nat := sunMask% [
  "g15/cffffecfffffeg10/e9ffffeg18/eg17/8g16/bbg34/dffffbg11/9dfffffeffff9fffffffefffffef",
  "ffffbfffffffffdffffffeg24/ag14/eddg18/eg21/ddg57/eg389/cdffffdffdg17/dffcg20/effeg35/e",
  "ffeg15/dg84/eg154/dg10/cfffffefffffddg10/eg36/dffffddg22/eg20/dg10/dfffffdg11/dffffffb",
  "g17/cg17/ag29/ag266/efffffeffeg26/effeg11/eg76/bg58/bg281/befffffffffefffffffeg10/bfff",
  "fffeffffbg22/efag10/bbffffbffffffbfffffffffeg19/dg11/ddg11/cg11/dffffffffeffeg11/bffff",
  "dffffffbffffbbg20/effag14/efeg40/bafffeg18/bbg23/bffffbbg39/dffdg17/bfffdg23/bfffffffb",
  "fff9f9g15/bfbg155/dffcffffffdfdfffdg10/cdffffeg17/eg65/dffdffcffcg41/affeg53/"]

/-- Packed bitset 15 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask15 : Nat := sunMask% [
  "3ff9ff7ff5fdfffdfffff7ff7ff5fffffffdbff3ffffffff7f33fffffdfdg14/7ffd7f71g14/3fb3f9g25/",
  "df8fefdcffff73g11/dffeff66fff9fffaff33fefd58f6fbg11/14cfbf58g10/73g10/bg29/ddffdg17/cf",
  "ffffffdfffcg23/efffffffffdffffdffffffffeffdffcg259/3ffffeff7f6fffffff777ffff67ffdfdffe",
  "fff3ffffffffeff3f6fd6df4e3fbffcffff4ff7bfbd5cffffff1fff77ff7cdfff9g138/75g10/efcffd5df",
  "fff5fffffefdffcff7fffdfefffeffff6fdfffff7g24/effff77ff67dffffeg17/bdfdg14/d7f5ff7ff7ff",
  "effffffff1fffffffbfff3fffffbffbg14/9fd35fdfffffffff7fffff5f3fdg19/9ffff41fffffdfffd73f",
  "fff7g23/2g22/5fffffd1g16/b3ffffbabg17/7f5ffd3f3f5efcffdfbffffdff6ffcfdfffff60ffffffffb",
  "f3bfffff8f9ffffffcffff5f348fbg13/73fffcf6fffbbfffbg13/9fffffbfbg20/dffffcdff9fff9cffcf",
  "fbafefd8ffcffffffdffffff9d8feffffffffc8fffffffedd9bfdfbg136/39g10/cffdfddb8cffffddg14/",
  "dfeff9effaffff98ffbff6g14/9d88ffffc8ffffffff6faffbg32/efffff7fffffeg11/7g22/3fffffffff",
  "6fffffbffffffffeffff37ffffffffeg19/3fbfffbf2feffeffff7a6ffffe6g11/3ffffeffffffff7fffbf",
  "efff2ffffeff6f3fbfbffffffffeafff7fffff7bffbfbg136/33f9ffffffffcffcffff6cffff7dffcfffff",
  "1f6ffffbffffff7fffff7fffaffaffcfefffffffff5f7dfffffffffbg10/eg23/effffdfdg16/efffff7ff",
  "ffffdfffd6ffff7ffffffeg10/5fffffdf7g11/7fff7f7ffffeg17/7ff7ffeffffdfffffdfbbeffff6g16/",
  "bfff96ff3f7ff6ef5ffffffff7ffdf36ff97f66g15/7b7f9g258/33f7fff9fdfceffcffffffff7ffcffeg1",
  "6/caffffeg12/effff6fffffff7fefffffffff3fff725f7feg37/7f6fffff7ffeffffeg12/bffbffffbafa",
  "fbf2ffeffffeg15/7fffbbff2ffffffabfffbg12/"]

/-- Packed bitset 16 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask16 : Nat := sunMask% [
  "7ffdff7ffffffffdg11/7g20/7f77g26/7ff5g17/7g33/dcffff77g11/dfffff7ffffdffffff77fffd5dg1",
  "5/5ffffffeg11/7g388/7g17/77g30/7fffd7fffffffffdg12/5cffffff5fff77ffffdg142/75g12/cffff",
  "fffff7fffffffdfffffffffdg12/dg30/efffff7ffffdg23/dg19/dfffff7g23/7g23/dfff5fdfffffffff",
  "7fffff5f7g21/dg22/7g53/5g44/5g10/eg12/6ffffdfffffeeg17/dg17/cg80/dffdfffdg29/dfcg10/cd",
  "g152/7g19/eeg41/eg34/eg112/7g268/77fdffffffffdffcffffeg15/5feg24/effdfefffffffff5ffdg5",
  "18/77f7g11/dffffffff7g54/7g19/7g39/7feg41/7g23/7g32/"]

/-- Packed bitset 17 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask17 : Nat := sunMask% [
  "g152/dfffff7ffffdffffff7ffffddg16/5g18/7g406/7g35/dfffff7g17/5g11/7fffffdg142/7g23/7g1",
  "7/dg18/7g29/7g29/dg77/5g11/7fffff5g148/d7g24/dg33/dffffff7dg81/dffffffdg11/dg10/dfffff",
  "fdg12/dg153/7g180/7g29/7g47/7g53/7g17/7g148/7g19/7fffff7fffffffff5f7g11/7g15/dg89/7fff",
  "fffdg76/7g72/7ffff7g18/7g262/7ffffffdg16/7g114/7g100/"]

/-- Packed bitset 18 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask18 : Nat := sunMask% [
  "3g35/bg11/7f3g45/3fbg41/bg11/dfffff6ffff9ffffff3ffffd5cg15/1fffff5cg11/3g10/bg59/dg54/",
  "dg262/bg17/7g35/dfffff7g17/5fffffffdfff7fffffdg166/dg17/dfeg16/7g24/eg34/dg77/5g11/7ff",
  "fff7g145/dfff3g19/effffdfffff7dg10/7ffffffcg34/7fffff7ffffbg17/9g34/dffdfff9efffffbeff",
  "ffag16/9feg11/dffffffffdd9g141/3dg24/ddg14/dg13/9dg123/7g29/7g29/bfffffbfeg34/eg23/eff",
  "ff3g12/eefff7fffff7bffffbg136/3ffdg17/cffff7dffffffff1f6ffffbg112/7g11/7g90/bg53/bg286",
  "/bbfffffdg16/7ffcg63/3ffff3dg43/eg26/bffffffffeg33/bg11/bg16/"]

/-- Packed bitset 19 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask19 : Nat := sunMask% [
  "3fffff7g17/7g11/bg11/7f3g27/7g17/3fbg30/effffcfffffbg11/dfffffeffff9ffffff33fffd5cg15/",
  "1ffffffag10/77g10/bg30/dg28/dg54/dg262/bfffffff7fffffffff7f7fffff7g11/3g11/3fffdffffff",
  "fbffdg11/d5fffffff5fff7ffffddg143/dg42/eg41/eg10/dg23/dg77/5g11/7fffff5g145/5g10/cg12/",
  "effffdfffff73g10/3bfffffcg15/bf8g15/77fffff6ffffbg55/dfff9cfffffbag21/9fcg10/cdfffffff",
  "fddbbfffbg136/3g19/bg30/bffffbffffff7g76/7g17/7g47/effff77g267/3g20/eg14/3feffffbg19/a",
  "ffffeg192/eg21/bfffffffbg21/bg286/bbg13/dffffffff7ffdg68/3df7g41/efffff7g20/bffbg11/2g",
  "38/bbg16/"]

/-- Packed bitset 20 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask20 : Nat := sunMask% [
  "ff3g17/7g11/3ffbffffffffafffff3ffefffffefffffeg29/bffbffbg27/cffff4ffff73g10/bdfffffef",
  "fff9ffffff33fffd5ffffbg11/1fffff58g11/ag10/bg51/eg11/eg23/effffffffeg11/effeffeffeg259",
  "/bg11/7fffff7f7fffff7fffffff2fffbg11/3f6fdfff7f3fbf2f3fff6fffffbf5fffffff5fffbfffbf9fb",
  "fag20/ag10/5fffff7bg10/7bff2ffddfffdag10/d8ff3fffefaf7fff6f7fefaf7afffffeeg33/dg11/7ff",
  "f7ffeg14/6ffffffffeffffffff6fdfffff7fff7g20/efffffeffefdg23/dg11/5g11/dfffff7fff6g23/6",
  "fffff7f7fff6fffffff5g15/ef7g143/bf1fff7fffff74ff7f7fffffffeffff9ffffff9g10/33fffffffbf",
  "bfffbffcff7fffcg16/afffff2bfffbg17/9f9g31/efffdfff9fffefffafefffffeg13/9fcfffffcfffffd",
  "fffffffefdfbfefbg137/dbg12/dffff9dfffdddg15/d9ffbfffbffff9ffffffffbg56/ebg16/7ffffff7f",
  "fff7ffaffeffffbfffbg13/3fafff76ff6fffbfffff7ffff6g11/63feg19/bf2fffff7ffffeeg11/7fff7b",
  "ff3fffbfffbeg14/afffffff7aff6f3fbfbffffffffeg10/7b3fbfbg139/efffffefff7fff7fffefffffff",
  "ff3bfffffebfffbfffag11/7fffaf7f3aff6fbg17/bag10/bfffbg14/9g11/dg29/9ffbffbff7g11/3ffdf",
  "f7ffffffffbfffffcffffffffbffbffffffffbg31/bg15/bg31/bfffffbfffbg19/bfffbg25/5f5fff5dff",
  "ff775ffff7fffff9fffffdffffbdg16/3fbfffb3g10/599g15/373fffbg137/bfefffdfcfffffcfffff6ff",
  "fdfcfff3g15/efffff6g13/3fff6fffffffdfcfffffcfffbfffff9f7feg31/7dfffffbeffff57fff31ff7g",
  "15/bfffffffffbf2fbffdg17/5ffffbfffbfffffffbfffbg12/"]

/-- Packed bitset 21 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask21 : Nat := sunMask% [
  "ff3g17/7g23/afffff3g47/bg30/cffffcfffffbg11/dfffffeffff9ffffff33fffd5ffffbg11/9fffffd8",
  "g11/bg10/bg377/bg19/7fffff7g11/bg11/3fffdfffffbfbfffbg11/dfffffff5fffffffffbg35/dg24/d",
  "dfffdg19/eg23/eg76/eg41/eg34/dg11/dg65/dg163/5g10/cg12/effffdffffff9g10/33g23/cg16/bff",
  "fff6g22/9g37/dfffbfffffffag21/9fcfffffcg17/bfffbg137/dbg12/dffff9dffffddg15/dfffffffbf",
  "fffbg66/bg16/7ffffff7ffff7g10/bg17/bfbffff7ffffffbg10/7g12/bg269/eg11/eg16/effffbg19/b",
  "fffbeffffbg17/bg215/bfffffbg295/cfffffcfffff6fffffcg39/bg29/bf7g41/effff77ffff7g18/bff",
  "fffffffbf2g22/7ffffbg11/bg16/"]

/-- Packed bitset 22 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask22 : Nat := sunMask% [
  "ff3g17/7g11/7g17/3g47/bg30/cg10/bg11/dfffffeffff9ffffff3bfffd5g16/1fffff5cg11/ag10/bg3",
  "77/bg17/7g19/bg11/bfffffffff3fbg15/5fffffffdfffffffffdg24/eg16/7g11/7g11/deg11/eg22/7e",
  "fffffeeg52/eg23/eg16/7g24/efffffeg28/dg29/7g47/5g17/7g145/dfff7g11/7fffffffeffffdfffff",
  "fbg10/7bfffffffffbg30/efffff7ffffbg17/9g41/9fffffffag21/9feg11/dfffffffffdfbfffbg162/d",
  "dg23/bffff9g65/ebg16/7g11/7g10/bg17/3fbffff6g30/bg21/bfbg35/bfffbeg23/eg17/eg10/7bffff",
  "bg145/eg11/efffffffff7ffffffeffffbg19/bg27/beg508/bfffffdfcg17/cg51/dfcfffffffffbfffff",
  "dg43/effff7ffff77g18/bfffffffffbfbg27/bg28/"]

/-- Packed bitset 23 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask23 : Nat := sunMask% [
  "ff3g17/7g23/affffffffefffffefffffeg32/bffbg27/eg10/bg11/dfffffeffff9ffffff7bfffd5g16/1",
  "fffff5g12/ag98/effffffffeg14/effeffeg297/bg11/bfefffffffbfbfafbfffefffffbfdg11/bfffbfb",
  "fffag37/7g11/7fff7fffffffdeg10/deff7fffffff7fff7fffffff7efffffeeg52/eg23/effffffff6fff",
  "ffff7fff7g20/eg34/dg29/7fff7g29/7g13/5g15/ef7g145/bfff7g11/7fffffffeffffdffffffbg10/7b",
  "fffffffffbffffffcg23/efffff6bg71/afefffffeg35/efffbg160/ddffffddg15/dfffffffbffffbg66/",
  "bg16/7g11/7g10/bg17/7fbfff77ff7g51/bg27/7fff7fffbfffbeg14/efffffff7aff6g14/eg10/7bffbg",
  "169/7g11/bg19/bfff3fffffbg17/bg30/9g41/9g23/dg17/effffffffbffbg390/dg17/dfff7g21/7g13/",
  "3fff7fffffffffdfffffffffbfffffbg43/effff7fffff7ff7g15/bfffffffffbfbfbg25/bfffbg24/"]

/-- Packed bitset 24 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask24 : Nat := sunMask% [
  "ff3g17/7g11/bg11/ag53/bg35/4fffff3g10/bdfffffeffff9ffffff73ffff7g16/9ffffffcg11/ag388/",
  "bg37/bg11/bg39/bfffffbg35/dg24/ddfffdbg10/d9ffffffeg16/bffffffeg76/eg41/eg274/bfbg10/4",
  "g12/effff9ffffff9g10/73g16/cffffffcg16/afffff3bg23/9g35/dg11/ag23/cg23/bg155/dffffddff",
  "fdddg15/dfffffffbffff9g66/bg16/7ffffff7ffff7g10/bg17/bfag11/bg10/7g12/3g303/bg23/bffff",
  "fbg17/bbg71/bg41/eg11/bg155/dfffff75ffff7g11/dffffbdg16/bfbfffbbg11/99g15/b73g155/dfff",
  "ff7fffdfdfffbg35/bg19/dfffffffffbf7g34/dfffffbeffff5fffff1g18/bg11/3ffffdg17/5g33/"]

/-- Packed bitset 25 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask25 : Nat := sunMask% [
  "ff3g11/7fffff6g23/ag47/afffffbg35/5ffffb3g10/bdfffffeffff9ffffff32ffff3ffffbfbffffffff",
  "f9ffffffcg11/ag10/bfag33/bfeg21/9dg10/dg12/bg17/dfffffbg268/bf9g16/eg11/dffffffbffff9f",
  "ffffbbfffdeg22/dcdffffcfffffaffffbdbg33/dffffff95g16/ddfffdbg10/d9ffffffeg16/bfffffd4g",
  "17/eg15/dg18/7fffff7g17/eg41/6g154/9fbg11/dfffbfffffdg13/9g11/3g15/9fffffdfdfff9g17/bf",
  "3g21/bf3g10/5fffff5ffffffefffbdffffff9g10/33g15/b8ffffffag16/afffff7bfffbfag15/9d9g15/",
  "bfdfffffeffffdg10/bffffffbaffffbg16/9fcfffdfcfffbffffffbfffffbbfffbfag135/ddg12/dffff9",
  "dfffdddg15/dfffffffbffffbg65/bbg16/3ffffff7ffff7g10/bbg16/bfaffff7ffffffbfffbfbffff7ff",
  "fffbffffff7g261/beg16/bffffffeffffbffffffeffffbg23/baffffbfffffbag11/ag29/dg11/dg29/9f",
  "ffffbg17/dg11/bfffffeg11/9g41/eg22/bag11/bffffbfffffbbffffbg18/bffffbbg23/b9fffffffffd",
  "5fffff75ffff7fffff5fffffdffffb9fffff3g10/bf3fffb3g10/999fffffdfffffffffb73g155/cfffff6",
  "fffdfcfffbg11/9g23/bg19/6fffffffffbf3fffffeg28/7dfffffcffff75fffb7g18/bfffffffffbf2fff",
  "bg18/7g16/bfbg14/"]

/-- Packed bitset 26 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask26 : Nat := sunMask% [
  "ffbg11/7fffff6g23/ag47/bfffffbg35/5ffffbbg10/bdfffffeffff9ffffff3affffbffffffbg16/eg11",
  "/bg12/eg35/eg21/ddg10/dg30/dg406/dffffffddg16/ddffffbg10/d9ffffffeg41/eg15/dg24/7g59/6",
  "g154/dg13/dfffffffffdg13/dg35/dg47/bg10/5fffff5ffffffeffffdffffffbg11/bg16/cffffffag22",
  "/7ffffffeg16/ddg28/dg18/eg23/cg29/eg256/bg17/3g11/7g35/7g10/bffffff7g274/beg16/bffffff",
  "effffbffffffeffffbg24/ag11/bg11/bg77/bg29/bg59/eg22/bag11/bg10/bbg28/bbg34/dfffffffdg4",
  "5/bg13/9g15/bfbg155/efffffefffffeg59/eg11/bfffffeg29/dfffffcfffffdfffbg31/ag56/"]

/-- Packed bitset 27 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask27 : Nat := sunMask% [
  "ff3g17/6g23/ag53/bg35/5fffff3g10/bdfffffeffff9ffffff32ffff3g16/9ffffffeg11/bg10/bg37/e",
  "g339/bg54/eg23/efffffeg10/bg35/dfffffffdg16/ddfffdbg10/d9ffffffeg16/bg40/dg42/eg41/eg2",
  "76/3g10/5fffff5ffffffeffffdffffffbg10/33g16/8ffffffag16/bfffff7g24/9g39/bfffffffag21/9",
  "fcg23/bfffbg187/bffffbg83/7g11/7g35/7g17/7g274/bg24/effffbffffffeffffbg24/affffbffffff",
  "bg11/bg29/dg11/dg29/9fffffbg17/dg17/eg76/bag22/bbffffbg23/bbg34/ddffffff5ffff7fffff5ff",
  "fffdffffb9g18/3fffb3g10/d99g15/b73g155/cfffff6fffffcg71/7g35/dfffffcfffff5fffbg31/2g39",
  "/bg16/"]

/-- Packed bitset 28 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask28 : Nat := sunMask% [
  "ff3g17/7g23/ag53/bg35/5fffff3g10/bdfffffeffff9ffffff32ffffbg23/cg11/ag48/eg339/bg37/bg",
  "10/bbffffeg23/cfffffcfffffaffffbdbg33/dffffffddg16/ddfffdbg10/d9ffffffeg16/bffffffeg33",
  "/dg42/eg41/eg274/bfbg10/5fffff5ffffffeffffdffffff9g10/bbg15/baffffffeg16/afffff7bg21/9",
  "f9g15/bg23/bfffffffag23/cfffffcg17/bg155/dffff9dfffddg16/dfffffffbg71/bg16/7ffffff7fff",
  "f7g10/bg17/bfag11/bg10/7g12/7g298/effffbg23/beffffbg18/ag71/bfffffbg35/eg11/bg64/bag11",
  "/bg10/bbffffbg23/bbg42/5g21/bg17/bf3fffbg13/9g15/bf3g155/dfffff7fffdg61/7g11/7g35/dfff",
  "ffcffff7fffff7g18/bg11/3g22/7g33/"]

/-- Packed bitset 29 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask29 : Nat := sunMask% [
  "ffbg17/6g23/ag47/efffffbg35/dffffbbg10/bffffffeffff9ffffffbeffffbg23/eg11/ag12/eg33/bg",
  "23/bg24/bg23/bg400/dffffffddg16/ddfffdbg10/dbffffffeg41/eg15/dg18/7g65/eg287/5fffff5ff",
  "ffffeg40/cffffffeg16/efffff7ffffffeg15/dfdg47/eg23/cfffffdg23/eg149/dg27/dg96/7g11/7g3",
  "0/eg315/bg18/effffbg24/eg23/ag77/bg89/eg22/bag11/bg10/bbg28/bbg24/dfffffffffdg29/bg23/",
  "bg13/dg15/bg157/dfffffffffdg17/dg91/dfffffcg98/"]

/-- Packed bitset 30 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask30 : Nat := sunMask% [
  "ff88efffffffff98efff8cefff88efffb8efff89ffff88efff98efff8fffff88effffaeffffcefff8cefff",
  "ffffff8fefffbbffff8fefffffffffd9ffcdccef8fc8efa8dcefbbffff89ceefffffffafcdff88d8eff8c8",
  "efa9ccff98d8efa8c8efafc8efafeeeff8d8efffcceffbfbff8fd8efffffff8fc8efcddeefffdfefffffff",
  "fedeeffddg11/dfffdcdeefdcdfefecfeffdffeeffefeefcfdeffccdeffccdeefcfdeefffffffecdeeffff",
  "fffcfdeefebafefafaaefbabaefaaaeefaaeaeffafaefbfabffffffffaaaaefaaaeffbaaaefaafaefafaae",
  "faaeeefffffffafafefbbbbffbbbbffffffffafefef898caf8f8cafa99cff8b8caf89fcaffd9dbg13/9dac",
  "afa98effddccefa9aeaf8d8cafabaeefcdccef8f8cafbbbfbf898fffffffff8fccbg127/afbaff889aaf8a",
  "9caf8898afffffffffddff8898afccfcffac9fffbebaafaf99afffb8af88ffafffffff8f9cafbbfbffccdc",
  "ffffffffaffaafcdfeefcfccefffffffceccefdccdeg10/dffffffffccccffeeceffddddffffffffcccdff",
  "ccccefcecceffffcefffffffccccefffffffefcceg121/8988afffffff8a98afea9cafd88aaff89eafaf89",
  "bf8888afaaaaffaf8cfff8f8afaaaaafccccef889caf8888af8f8cafbbbfbf8f88efffffff8fecafdfccff",
  "dfccefdcdcefdeccefdcccfffcdcefffffffdcccefdccceffcccffdfcceffcccffdcceefffffffdfccefdf",
  "ccefffffffdcccefffffffdfccefddddffffffffccdcffeeeeefcccdfffedcefefcdffccccffccccefeecc",
  "ffdcccefecccefccccefccccefcccdefcfccefffffffeeeeefffffffdfddff8d8caf8f88af9d99bf8e8cef",
  "bfbbfffc98afaf89bf8c8aag13/dccceffc88ef8cc8af8c8cafafeaaf8f9cffffffffbfbbbg13/cdceefcf",
  "ffffccffefffffffccceeffcdfefefcfffccceefccceeg13/ecceefcceeefffffffdddfffefcfefffffffc",
  "cceefffffffcfceef8988ffaf8affffffffcaacffc888fff898ffaf8fff88a8fffffffff8fcff9c88ffac8",
  "cff8c88ff99fdff8f88ff9f9fffffffff8888ffffffff8fc8ffffdcefcfcfefcffcefcfccefcfecefffdce",
  "fffffffcfccefcffcefefcdffffccefefcfffefceefcfccffefeeefcfcfefffffffcffcefffffffcfcceg1",
  "21/abefffffffffeefffffaafffeeeffffabbffafafffaaabfffbbfffaaafffbaabffaeabffaeabffaaaff",
  "faaefffafafffffffffaaafffffffffafebff999bffaf98ff89d8ff8b8cff89fcfff999ffafcdffffffffa",
  "baeffffffff9b89ffb999ff8d9bff899cff899affcf8dffbfbbfff988ffffffff8ff8ffabafafffefefaab",
  "fafeeefefefefeffabfbfbfafbfaaafffeeefffbfafffbaffafaabfafafafafeeefefffefefafbfaffbbfb",
  "faaafafffffffafffaf99feff9fffef99ffafdbfcafbbfaaffff8affff9bf99f8af99f8ag13/b9faff9df8",
  "af99fcaf9df8ef9ffcfffbfbff9df8afffffff9ff8ag121/abaaefafaafffabaafabaeafaabaaffbfbbfaf",
  "bbbfaaafafaaebafaaaeffbfbfbfaaaaafafaaffffffffaaaaefafaeafbbfbbfaaaaafffffffafeaef89f8",
  "ffcffdef9dfdbf8afcafb9fdbff8f9afffffff88f8afc8f8aff8fcfff8f8bfa8f8af8cf9af88fcaf8ff8ef",
  "8ffcbfbffbff88f8bfffffff8ff8af"]

/-- Packed bitset 31 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask31 : Nat := sunMask% [
  "g20/afffffafeg15/eg17/efefffffefffffefffag11/efefffbfffffag15/dfffffdffffffdfffffbffff",
  "dg18/bfffff9fffffbg11/9g29/bffffdg17/ddg17/effeffdg29/eg16/cg41/cfffefffffffefeffffeff",
  "ffeeffffefefeg26/effffffffefeeffeffffffffeffeg37/d9bfbfcfefffedffffebafbg25/dfbfbffbff",
  "ffffefffefbfbffffffffbag16/bbfbg151/edffefefbfag41/eg11/ag20/bffffedg16/dfffffcg11/eef",
  "feffdg22/ddg22/cfffffdg23/ccg10/efffeg247/dfffffdeffeffeffeg23/effffffffeg11/cffffddff",
  "eg25/ddg138/bfffefbg17/bg53/bg23/bg16/dg10/eeffefffffffefefeg20/dg16/ecffefedefeg17/ef",
  "ffffffeeeg15/ddffffefafffffffffebafffcdag15/efeg21/edffffcdafffdg23/c9afffffffffcg258/",
  "efffffaag15/efffffefeffffbbffffaffffffefffeebfffefaffffbbg11/eg10/aeg21/eg13/afffeg25/",
  "bg11/efffffbfffffbg29/ag19/bg13/efefefefefefffffbfffffbfffeg19/efffffffefffffffefeg15/",
  "bfbfefeg21/dfffffdfffeg11/eg17/efdg23/dfffffdg23/dg11/dfffeg127/effffffeffffefafffefbg",
  "17/eg10/eg16/efag17/efffffffffefefffffffffeg125/"]

/-- Packed bitset 32 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask32 : Nat := sunMask% [
  "g64/eg11/efffeg11/efefffffffffeg21/dffffffdg35/dg52/dg17/ddg23/dg46/cg55/effffeg52/eef",
  "feffffffffeg40/ddg46/dg13/eg17/eg175/efeg45/eg11/ag25/eg383/dffffffeffeg38/eg11/cffffd",
  "dg28/dg258/dg10/eeffeg32/dg16/ecffeffdeg63/eg47/efffffffeg27/efeg268/eg22/eg18/effffff",
  "eg29/eg89/eg41/eg141/dfffffffffeg31/dg23/dg41/dfffeg127/effffffeffffeg36/eg16/efeg17/e",
  "fffffffffefeg135/"]

/-- Packed bitset 33 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask33 : Nat := sunMask% [
  "g20/afffffbg37/eg15/ag13/efffbfffffbg21/dffffffdg35/dg70/ddg17/efffffdg46/cg41/cfffeff",
  "fffffffeffffeg41/eg10/eeffeffffffffeffeg37/ddffffcfeffffdffffffafbg25/dg13/efffefbfbff",
  "fffffffag17/bfbg151/efffefefffbg41/eg37/eg383/dfffffffffeg38/eg11/cffffddffeg169/eg125",
  "/eeffeg32/dg23/deg19/eg31/efag11/bg45/efffffefag29/bg268/eg48/effffebfffffag28/eg22/eg",
  "13/ag29/bg11/efffffbfffffbg85/bg23/eg15/efeg15/bfbg25/dfffffffffeg31/dg23/dg180/effffe",
  "fafffffbg45/efag39/eg125/"]

/-- Packed bitset 34 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask34 : Nat := sunMask% [
  "g20/bfffffafeg15/eg19/efffffeg21/efffffbg34/dfffffbg23/bfffff9fffffbg11/9g71/efffffdg2",
  "9/eg77/eg12/eg28/effffffffefeeffeffffffffeg58/eg29/dg31/eg175/efeg45/eg37/eg36/efffffd",
  "g23/dg53/eg268/deffeg38/eg11/dffffddffeg295/eeffefffffffefefeg20/dg22/edefeg25/eeg36/b",
  "ffffdg18/eg22/dfffffdag298/efffffabg21/effffffbbffffbg10/efbg10/bbg11/eg51/eg25/bg201/",
  "dg35/dg23/dfffffdg174/effffefbfffefbg17/eg27/efag17/efffffffffeg137/"]

/-- Packed bitset 35 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask35 : Nat := sunMask% [
  "g44/eg17/efeg11/efffeg11/eg11/eg28/dg35/dg17/dg34/dg39/effdg107/effffeg45/efeeffefffff",
  "fffeg88/dg13/eg17/eg172/dffefeg45/eg37/edg65/dg53/cg14/eg253/deffefffffeg32/eg11/dffff",
  "ddffeg25/dg269/eeffeg32/dg16/ecffefedefeg85/efeg21/efffffcdeg27/dg11/cg258/eg28/eg19/e",
  "g29/eg89/eg189/dg35/dg23/dg180/effffeg36/eg16/efeg17/efffffffffefeg135/"]

/-- Packed bitset 36 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask36 : Nat := sunMask% [
  "ffd8g10/dcffff8cffff8aeffff8effff9ffff8ceffffcefff9ffffffeeg15/aceg11/efffbbffffbfefff",
  "ffffffdfffedccefffc8ffecdcfffbfffff9ceefffffffeffdffc8ffeffcfcefffeefffffaeff8e8efffcf",
  "efffefefffffffffdceffbfbfffffaefffffffdfdfffedfeefffdfeffffffffefefffddg16/cdfefffffff",
  "fefeg20/dddfffeefeefeffeeffffffffefeffffffffdfdfffefefefefeeeffefefffffffffeeffffefeeg",
  "20/eeefffffeefeefeeffffffffeefefffffffefffeg25/edccefcfccefeddcffdbddbffffffffdddg14/d",
  "ffceg11/efe9eeaffffffffbeeefffeeefeffeaffbffbg13/dfdfbg133/cffeefcf9dbg16/dffdf98afcff",
  "cffff9ffffffaafefd9g12/ag19/effeg12/bffdffffffcceffffffffedcfffcfdg11/dfffffffffcfffff",
  "eeeg15/cfdfffcceeffeeeeffffcg11/eeg133/efffefffffffcedfefeedfffdcdfeffedfffeg30/effeff",
  "cdfffdcdfefffffffefdfefffffffefffefffffffdfffffffccffdfcfffdcdfefffdfffdcfffffedceffff",
  "fffdefcefdcfceffeccfffffffffcccfffcceefffffffffefeffffeeg10/eefffffffdfdg249/cfffffccf",
  "fefffffffcceeeg14/cfeeffcffeg20/ceeg14/efffefffffffeefeefffffffdffffffdffffff8g11/bfff",
  "fcffffffdg10/ceg22/efffffc8ffffdffffffafffffdg11/bg11/dg244/befffffffffeefffffaag10/ag",
  "11/afbg10/bfffffffffeeabfffeabfffbbfffeaefffefbg10/ag17/99bffeffcfffffeffffffffedfcfff",
  "9d9fffffdffffffffeffeg11/bffffd9fffd9bfffffeffebffffff9dfffffbfffffag14/ebffafffffefff",
  "ffffeeefffefefeg13/eaafffeeffffffafffffffafffffffffafaffeffefffffffffbfaffbbfbg17/bfff",
  "ffffdfffefddffefdffcbffffaaffff8effffbbffdfcefdffeg15/9fafffdfaafd9fcffffffeffffefffbf",
  "bfffffaeg133/efffefefaffffeffefefafbfeebfag11/bfefafafefffefffafffffffbfeeafefffafffff",
  "ffffeeefefefbfafffffbffebfag14/df8ffdffdffddfdffdafcfff9fdfffcg10/d8f8ffdcfcfffefcffff",
  "fefff8f8fffcf9ffddfcfffffefffffcg26/"]

/-- Packed bitset 37 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask37 : Nat := sunMask% [
  "fff9g11/cffffacffffaaeffff8eg16/cffffbffffffeeg15/ag13/efffbfffffbg18/dfffff9fffdfdfff",
  "bg29/dfdg11/bg33/bfffffffbg15/dg17/efeg35/eg68/efeefffefefffffffffeeffffffeeg20/eeefff",
  "fffffeeffeffffffffeefeg38/dfdffcfecffedfcg17/dg30/efefffafffffffffefeg10/eeffbffbg151/",
  "efffefeffdg17/dg23/aefeff9g32/effeg267/effffeefffffeg41/eg34/eg23/dg18/efffffffeg15/ef",
  "eeffefefffffffffefffffffeeg28/eg266/eeffefffffffeeeeeg20/effeg21/eeg18/eg33/ag11/bffff",
  "eg41/effffffag298/eg52/eeffffffeffffbg23/eg22/effcg14/effefffff9g14/effeg11/bfffffbfff",
  "dbbg29/ag15/bffbg19/efefeg19/eeffffffafffffffeg14/effeg11/effbbfbg25/dfffffffffefdffdf",
  "ffffaaffff8fffffbbfffffffdg20/bffffffag28/ag140/effffffeffefefffffeeg14/bg53/effffffff",
  "effbg133/"]

/-- Packed bitset 38 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask38 : Nat := sunMask% [
  "fff8g11/cffffecffffeeeffff8effff9ffffffeffffdg11/eeg15/acg16/bg29/e9fffcfffffbg23/8ffe",
  "ffdfdffffeffffffbeg11/efffeg13/eg10/beg13/edfeg15/efeg21/cg13/eg20/ddfffffffeffeffefff",
  "ffffffeg136/edecefcfecefedfeg17/dg30/efebefafffffffffeeffffeeefeffeefffffbg151/cffeefc",
  "ffdg17/dffdfffafcffcg11/aefeg35/eg18/dffffffeceg28/dfffffffffcfffffeeeg21/ceefffeeefff",
  "ffeg11/eeg137/effffffffeffefeefffffeffeg38/effeffcffffdg11/efffefffffffeg42/efffffffef",
  "fffffffdeffffddfffffefefffffffffefffffefeg29/eg266/eeffefffffffeefeg18/effeffeg37/efff",
  "eg33/bg11/bffffeg17/eg23/eg18/bg274/befffffffffeeg29/ag22/eeeffffefffffbffffeag17/eg22",
  "/effcfffffeffffffffeffefffff9g14/effeg11/bg11/bg29/ag14/ebffafffffeg13/efeg15/eaffffef",
  "ffffffefffffffeg11/effeg14/efffbfbg25/dfffefffffefdffcfffffeeffff8fffffbbffdffefdg18/b",
  "fffffffaafd9fcg23/aeg133/efffffeffffffeffefefffffeeffeg11/bfefffag43/efffeffffffffeffa",
  "g32/afeg21/afffffefffffefefffffefffffffffefffffffefffffefffffeg26/"]

/-- Packed bitset 39 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask39 : Nat := sunMask% [
  "fffdg11/cffffecffffeeffffffeffffdffffefeg16/eeg16/dg16/bg33/ecdffffbg16/efffffc8fffffe",
  "feffffeefffffbeffaffefffffefffeg11/dfeg10/ag15/dg17/efeg21/cdg10/efeg56/dg36/effeg20/e",
  "eeffffffffeeg22/efffeg277/cfffefcffdg17/dg23/aefeg35/effeg12/bffdg17/efefffdg23/eg29/c",
  "fffffeeeg17/eg146/dg11/ddg47/dffffddg34/dg17/dddfffffdfffddfffffedfefffffffdeffeffffff",
  "ffefcfffffffffefffffefeeg17/eg10/effffffffdg257/eeffefffffffffeeg21/effeg37/efffeg45/b",
  "g22/eg23/eg18/bg274/bg10/eefffffaeg10/ag11/eg12/bfffffffffeeaffffefffffbfffffaffffffbg",
  "10/eg43/eg20/effeg11/bg11/bg29/ag15/bffbg13/eeeg22/aafffefffffffafffffffeg11/effeg17/b",
  "bfbg17/bg19/dffdg17/bbffdg23/bfffffdfbbff9fdg15/bfbg153/effefefffffffffeg13/efffafeg41",
  "/efffafffffbffeffbg16/dffffffffdffdffdafcg20/dafffffeg13/efffafffffefdg11/eg32/"]

/-- Packed bitset 40 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask40 : Nat := sunMask% [
  "ffdg11/dfffffafffff8feg15/8g11/9fffffffeg29/efffbg23/dg10/ddffffbffffffdg15/d9g23/9g24",
  "/dg28/dg17/efffffddg16/ddg10/eg58/dg18/eg12/eg28/eefffffffefeeffeg113/efefffefffffffff",
  "eg13/eg157/efffefeg25/9g11/9fffffffefefdg33/eg15/bffdg17/efffffdg53/cg184/ddg47/dg40/d",
  "g17/deg28/dfffeffffffffeg11/dfffffdffeg295/eeffefffffffefefeg14/dg50/efffffffeeg17/dg1",
  "8/bffffdg17/dg23/efffffdg18/dg280/efffffaag35/bfffffffffefbg10/bbg11/bg10/ag40/eg67/bg",
  "28/bffbg13/eeefffefefeg14/bag11/afffffffeg14/eg17/bbfbg31/dg27/bg35/bfdg174/effefefaff",
  "fefbg13/bfffafefffffffffag11/bg25/efffffbffeffbg32/bfffffbg17/bg76/"]

/-- Packed bitset 41 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask41 : Nat := sunMask% [
  "ff9dg10/dcefff8eefff8effffbfefffddffff8fefffbeffff9ffffffceg11/eg15/8fefffbg18/dg15/dd",
  "dffbbg16/bfddff99fffffffbffbbfffff9f9fff9f9ffffffffbg14/dg23/9ffdddg17/defffddg28/dg36",
  "/deffffffffeffeffffffffdffffffbg11/efeeg10/efffaffefbg11/bfbfffaaaffffefeefaafefffffee",
  "g13/afafefbbbg15/bg257/ccffff8f9dg16/ddffbd9fffffffffacbffffefaffafd9ffffffffbg23/eefe",
  "ffffffffbffbfffdg19/ceg33/eg29/eefffffceg10/eg134/99fbbfffffffdffffffbffbfd9fbfffdffff",
  "bffbbfddffffbffbffbg12/bffbfffffff9bg10/bfffffbbffbg13/9fffbfdfdfffffffffdcdfffdfdfffd",
  "dfefffcffefffffffddffeffeffeffdcffffffceffdccfffefeeg10/eefffccg11/effffffffdffdffdddd",
  "g14/eefeefcdfffffeffefffffffcfffffeefeffeefffffcffeffffffffefceffefdfffcddefefdcefffff",
  "ffeefeg11/dg134/ceffefffffffefeeefffffffefeffffdffffeefeeg14/ddg21/efefefffffffeefefff",
  "fffffdfffffffbbg16/bffffbfbffffbg10/bbg10/afffffffafffefefffefafffbffffffbeffffbg24/bg",
  "254/eefffffaafffffeffffabfffbfefffbg12/bbffffaffffafafffffffffbbbffffaefffffag10/eg10/",
  "bg32/eg20/afbeg11/bffbffbfffffbffffbg11/ag12/eg11/bffbbffbg11/efefeg11/bfbfffffffbbaff",
  "fefffffbfaffffbffefabbfafffffag11/effffffffbbfbg13/bfffbg13/ddg10/bbfbg11/bbfbbffbfbff",
  "fbg13/bbfbfffff9bf9ffdfffdfdffbffffffbfbg17/9bg134/efeefafeeffaffaefffffbfffffffbfefaf",
  "effbbfafefffffffffbffbg16/eeefafefafbffbffeefeffffffffbfffff9df9ffffffffddfdff8afcffbf",
  "fdfff9g10/89ffffeefafffffffff8f8ffacf8fffef9g14/affcffbffbg14/bff9ff"]

/-- Packed bitset 42 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask42 : Nat := sunMask% [
  "g14/dfffffcfffff8g17/cfefffffffff9fffffffeg27/efffffbg34/dfffffbg22/d9g23/9g72/dffffdd",
  "g28/dg36/dg21/dg18/eg40/eeffffffffeffeg304/ecffffef9g22/d9fffffffffecbg11/dg33/eg39/eg",
  "349/dedfffffdg21/dfffeffffffffdg11/dcfffffffeg15/eg279/ceffefffffffefefeg14/dg48/effff",
  "fffffeg11/dg25/bg46/eg24/bg280/efffffaag10/bg24/bg11/ag10/bbg11/eg107/bg11/ag159/ddg26",
  "/bg35/bfdg18/bg20/bg134/effefefefffefffffffffbfffffffffefafffffffeg37/efffffffffeg36/b",
  "g23/bg76/"]

/-- Packed bitset 43 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask43 : Nat := sunMask% [
  "ffbg17/efffffag17/ag47/bfffffbg35/dffffbg23/9g19/bfff9g52/dddg17/deg33/dg36/dg399/cdff",
  "ff8f9dg16/ddfffd9g10/cbffffffeffafdfffffffffbg23/effeg15/dg19/eg64/eeg152/ddg10/dg11/d",
  "dg52/dg54/ddfffffdffffdfefffeg11/dg11/dg11/dcffffefeg16/dg12/eg394/bg34/eg11/efffffeg1",
  "8/bg279/effffffaeg10/affffbfeg27/afafffffffffbbbffffaffffffbg54/eg20/effeg11/bffbfffff",
  "fffbffffbg11/bg12/eg14/bbg16/efeg21/bbafffefffffffbfffffffffabbg28/bbg33/ddg10/bffbg38",
  "/bbg13/dfffffdfffffffffbfbg158/afffffbg17/bfffffeg17/bg23/bfffffbffbg20/ddfdffffffffdd",
  "fdff8afcffbffdfffdg10/89ffffeefeg11/affacg22/ag29/"]

/-- Packed bitset 44 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask44 : Nat := sunMask% [
  "g26/bg65/bfffffbg40/bg23/9g23/9g72/dg34/dg437/dffffffdg17/dffffd9g10/dbg11/dg424/ddfff",
  "ffdg22/dg11/dg11/ddg334/dg455/bg72/bg77/bg29/bg11/bg160/dg83/bg275/dfffffbg11/bg35/dg5",
  "2/"]

/-- Packed bitset 45 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask45 : Nat := sunMask% [
  "g14/dfffff9fffff9g11/dfffffdfefffffffff9g35/bfffffbg40/bg22/d9g11/bfffff9fffff9g72/dff",
  "ffddg28/dg125/efffffeg22/eg282/dffffcf9g17/dffffd9g10/cbffffeffffffdg33/eg389/dddfffff",
  "dg10/dg10/ddffeffffffffdg11/ddg70/effeg32/eg23/eg172/cfffefffffffefffefffffffeffffffdg",
  "23/dg34/eg396/ag41/affffffbg10/bbg89/bg29/bg11/bg159/ddg11/bg14/bg11/bg25/dg18/bg160/e",
  "fffffefffefffffbg11/afffffbg41/bfffffffeg35/ebg41/bg58/"]

/-- Packed bitset 46 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask46 : Nat := sunMask% [
  "g14/dfffff9fffff8fefffffffffdfffffcfefffdg13/efffffefffffeg15/afffffbfffffeg28/dfffffb",
  "g22/d9fffff9fffffbfffff9fffff9g72/dfeffddg22/ddfffedffffffffefffffeg21/dg40/effffeefff",
  "fffeg27/eefffffeffeffeffeffffffffeg38/eg19/cfdfefddg22/dfffffedfffffdffefffffffcfcfeff",
  "feg11/efffffffffeg150/ddfefef9ffff99g11/dffff99g10/dffffffffefffdfag21/bfbffbffffeg11/",
  "efffeg20/effeg26/dg24/effffceg37/eg253/deffefffffffdffffffdg16/ddfffffcffffffffeffdfff",
  "fddffeg295/ceffefffffffefefefffffffefeg28/cffefdg19/efffffffffefefffffffffdg23/efbffff",
  "dfffff9ffffffefffcdeg22/defffcd8fffdg13/9g21/cg17/dg11/cfeg15/dfdfffffffffeg13/cg11/eg",
  "11/cg21/cfffeg134/efffffaffffffeffffbffffffefffeffffffbbffffbfffffaffffffag10/abg11/eg",
  "47/bg29/bg21/eg19/bg159/ddg11/bg22/dg23/ddffffdg18/bg155/effffefbfffefbg17/afffffffffe",
  "eg12/bg23/efffffffffefefffffffffeg125/"]

/-- Packed bitset 47 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask47 : Nat := sunMask% [
  "g14/dfffffdfffffdfeg15/eg19/efffffeg21/eg11/eg28/dfffffbg29/9g17/9g74/effdg28/efffffff",
  "ffeg68/effffeeg44/effeffeffffffffeg38/eg19/cg29/dfffffeg25/eg11/eg160/dffffeg45/eg32/b",
  "ffffeg66/dg68/eg253/deffeg38/effffffffeffdffffddg298/eeffeg11/eg38/cffeg31/efeg87/dddf",
  "ffdg13/dg21/dg258/efffffag22/effffffbfffffbg23/bg12/eg279/dg35/dg23/dfffffdg174/effffe",
  "fffffeg29/eeg36/efffffffffefeg135/"]

/-- Packed bitset 48 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask48 : Nat := sunMask% [
  "g14/dfffff9fffff8g17/efffffdg13/eg11/eg15/efffffbg34/dfffffbg22/d9fffff9fffffbg11/9g77",
  "/ddg28/dg77/effffeeffffffeg37/effeg70/cfdfeg25/dfffffefffffffffeg15/eg11/eg160/dffefef",
  "9g22/99g10/dffffffffefffdg33/eg66/dg24/effffeeg291/deg41/cg11/dffffdfffeg295/eeffeffff",
  "fffefefeg38/cffeg21/efffffffffeg37/bg10/dg11/dg30/9g17/9g280/efffffag11/bg10/eg12/bg12",
  "/ag10/bbg11/eg77/bg41/bg159/dg35/dg23/dfffffdg174/effffefbfffefbg17/afffffffffeg37/eff",
  "fffffffeg137/"]

/-- Packed bitset 49 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask49 : Nat := sunMask% [
  "g14/dfffff9fffff9g11/dfffffdfeg17/eg27/bfffffbg40/bg22/d9fffff9fffffbfffff9fffff9g72/d",
  "ffffddg22/ddffffdg82/eeg41/effeg73/efffeg25/dfffffedfffffdffeg188/dffffef9g17/dffffd9g",
  "23/dg33/eg66/dg322/dg18/dg16/ddfffffdffffffffeffdg304/cfffefffffffefffeg38/cffeg31/eg1",
  "1/dg36/dg11/dg88/dg29/dg11/eg13/dg45/dg144/ag41/affffffbg10/bbg89/bg41/bg159/dg35/dg29",
  "/dg179/efffffeg29/eg47/eg137/"]

/-- Packed bitset 50 in the quad geo5r07pos y certificate. -/
noncomputable def certificateQuadGeo5R07PosYMask50 : Nat := sunMask% [
  "g20/dfffffdg37/eg74/bg23/dfffff9g11/9fffff9g74/effdg23/dfffffdffffffffefffffeg62/effff",
  "eeg41/effeg53/eg19/effffffdg22/dfffffedfffffdffefffffffcfdg27/eg155/effffff9g17/dg20/e",
  "fffffag31/eg15/eg50/dg323/effeg38/dffffffffeffdffffdg299/eeffeg11/eg38/cffefdg29/eg11/",
  "dg36/dg11/dg28/dfdfffdg35/dg49/dfffffffffeg13/dg45/dfffeg140/ag41/ag17/ag328/dg23/dfff",
  "ffdg174/effffefffffeg29/eg47/eg137/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R07PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R07PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g2880/"])
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R07PosYMask2
private noncomputable def m5 : Nat := (sunMask% ["g2880/"])
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := (sunMask% ["g2880/"])
private noncomputable def m8 : Nat := certificateQuadGeo5R07PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo5R07PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo5R07PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R07PosYMask6
private noncomputable def m13 : Nat := certificateQuadGeo5R07PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g2880/"])
private noncomputable def m15 : Nat := certificateQuadGeo5R07PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo5R07PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo5R07PosYMask10
private noncomputable def m17 : Nat := certificateQuadGeo5R07PosYMask11
private noncomputable def m18 : Nat := certificateQuadGeo5R07PosYMask12
private noncomputable def m19 : Nat := certificateQuadGeo5R07PosYMask13
private noncomputable def m20 : Nat := certificateQuadGeo5R07PosYMask14
private noncomputable def m21 : Nat := certificateQuadGeo5R07PosYMask15
private noncomputable def m22 : Nat := certificateQuadGeo5R07PosYMask16
private noncomputable def m23 : Nat := certificateQuadGeo5R07PosYMask17
private noncomputable def m24 : Nat := certificateQuadGeo5R07PosYMask18
private noncomputable def m25 : Nat := certificateQuadGeo5R07PosYMask19
private noncomputable def m26 : Nat := certificateQuadGeo5R07PosYMask20
private noncomputable def m27 : Nat := certificateQuadGeo5R07PosYMask21
private noncomputable def m28 : Nat := certificateQuadGeo5R07PosYMask22
private noncomputable def m29 : Nat := certificateQuadGeo5R07PosYMask23
private noncomputable def m30 : Nat := certificateQuadGeo5R07PosYMask24
private noncomputable def m31 : Nat := certificateQuadGeo5R07PosYMask25
private noncomputable def m32 : Nat := certificateQuadGeo5R07PosYMask26
private noncomputable def m33 : Nat := certificateQuadGeo5R07PosYMask27
private noncomputable def m34 : Nat := certificateQuadGeo5R07PosYMask28
private noncomputable def m35 : Nat := certificateQuadGeo5R07PosYMask29
private noncomputable def m36 : Nat := certificateQuadGeo5R07PosYMask30
private noncomputable def m37 : Nat := certificateQuadGeo5R07PosYMask31
private noncomputable def m38 : Nat := certificateQuadGeo5R07PosYMask32
private noncomputable def m39 : Nat := certificateQuadGeo5R07PosYMask33
private noncomputable def m40 : Nat := certificateQuadGeo5R07PosYMask34
private noncomputable def m41 : Nat := certificateQuadGeo5R07PosYMask35
private noncomputable def m42 : Nat := certificateQuadGeo5R07PosYMask36
private noncomputable def m43 : Nat := certificateQuadGeo5R07PosYMask37
private noncomputable def m44 : Nat := certificateQuadGeo5R07PosYMask38
private noncomputable def m45 : Nat := certificateQuadGeo5R07PosYMask39
private noncomputable def m46 : Nat := certificateQuadGeo5R07PosYMask40
private noncomputable def m47 : Nat := certificateQuadGeo5R07PosYMask41
private noncomputable def m48 : Nat := certificateQuadGeo5R07PosYMask42
private noncomputable def m49 : Nat := certificateQuadGeo5R07PosYMask43
private noncomputable def m50 : Nat := certificateQuadGeo5R07PosYMask44
private noncomputable def m51 : Nat := certificateQuadGeo5R07PosYMask45
private noncomputable def m52 : Nat := certificateQuadGeo5R07PosYMask46
private noncomputable def m53 : Nat := certificateQuadGeo5R07PosYMask47
private noncomputable def m54 : Nat := certificateQuadGeo5R07PosYMask48
private noncomputable def m55 : Nat := certificateQuadGeo5R07PosYMask49
private noncomputable def m56 : Nat := certificateQuadGeo5R07PosYMask50

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7, 70617, 63829, 43029, 7307, 7324, 27173, 132545, 78338, 47298, 35895, 35405, 182401, 182290,
    142111, 64192, 78788, 69179, 31196, 7602, 24951, 210838, 142345, 74076, 35945, 190404, 183189,
    189633, 27418, 78747, 7570, 43678, 53982, 7625, 176237, 43137, 608, 74861, 142380, 69302,
    262519, 205654, 131818, 46818, 8758, 135179, 19642, 220224, 139949, 231204, 111897, 54512,
    493, 121441, 120431, 54662, 36235, 128711, 8723, 69082, 100530, 135004, 199261, 220218, 8931,
    205999, 175499, 190461, 108153, 214885, 64505, 181637, 118424, 88374, 100983, 181279, 65407,
    48076, 106055, 35581, 194817, 25053, 48289, 8208, 27532, 135266, 150741, 43908, 47762, 1983,
    171440, 73591, 7705, 968, 1163, 8420, 204404, 34048, 26438, 88889, 87510, 114142, 79347,
    96119, 87428, 9895, 194231, 181593, 140545, 83977, 2291, 188808, 134803, 2315, 161556, 27963,
    168490, 125825, 64991, 215487, 212517, 44040, 128889, 214399, 79581, 161454, 220361, 220476,
    1634, 151872, 79667, 220378, 140136, 64999, 48866, 66337, 226003, 48918, 187564, 176771,
    140600, 49881, 101483, 112016, 164844, 142535, 3260, 44170, 65050, 164624, 163756, 131856,
    190545, 94879, 71960, 125807, 77263, 2231, 106388, 136389, 113828, 9503, 195695, 142824,
    44399, 235275, 181308, 49919, 108568, 9625, 101256, 9647, 65814, 226756, 3296, 220521, 156439,
    209917, 12977, 11209, 152065, 57949, 151504, 86299, 65932, 89376, 3362, 84852, 42563, 231042,
    3495, 267291, 95237, 142836, 156833, 220332, 21958, 162099, 167969, 231554, 120871, 66052,
    211942, 220341, 203885, 136236, 12676, 94962, 120859, 149461, 177420, 190193, 165509, 114269,
    79517, 125926, 89278, 215497, 109068, 189278, 189549, 50688, 184616, 197552, 198736, 11225,
    190811, 193555, 152094, 133023, 102200, 95141, 220304, 44529, 86353, 12364, 21791, 188378,
    136036, 37842, 281675, 122325, 89557, 112302, 218402, 181747, 190863, 41758, 244562, 3677,
    2807, 99855, 188844, 28771, 184349, 57220, 238497, 29919, 195745, 145749, 140795, 65324,
    77273, 187641, 12561, 26921, 223533, 180645, 122400, 12634, 169925, 220549, 199349, 58462,
    192849, 136722, 120131, 107068, 31970, 125903, 107082, 122027, 74429, 36682, 25189, 28198,
    79891, 95009, 98930, 79948, 220496, 198477, 192712, 203838, 80369, 72512, 58626, 10307,
    212644, 106900, 136582, 37317, 128558, 114633, 122701, 102403, 10465, 114707, 46658, 144499,
    70004, 136167, 70087, 180666, 144516, 127301, 131741, 12707, 111716, 86562, 11732, 122715,
    209979, 220451, 3904, 106496, 142435, 12857, 78556, 129328, 162137, 59087, 259053, 13289,
    191045, 115175, 87261, 59134, 154914, 87813, 260194, 4496, 262413, 80919, 220611, 72860,
    268013, 13550, 4618, 146166, 183200, 13558, 220652, 293113, 220694, 220713, 257442, 215793,
    183226, 90915, 262417, 220730, 172179, 151239, 218955, 123113, 4875, 146285, 262483, 163982,
    228681, 75574, 180712, 261311, 241214, 143119, 207538, 222248, 220768, 220789, 291451, 220800,
    244058, 84259, 271835, 173775, 95556, 185186, 115533, 129924, 141148, 85454, 201823, 14317,
    14324, 60051, 99563, 155006, 152808, 225627, 155898, 78060, 123694, 60281, 266669, 181963,
    187757, 285831, 201937, 67672, 285373, 152902, 60334, 220912, 293188, 121135, 222273, 236902,
    213066, 130269, 60504, 246718, 220933, 281729, 275086, 263467, 266399, 78094, 241384, 204950,
    110299, 277439, 252395, 266945, 175704, 171727, 123949, 279025, 123967, 221116, 266228,
    191599, 158245, 236174, 126164, 130449, 221151, 249437, 221167, 61159]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [81877, 226239, 234276, 197900, 73210, 51729, 153337, 233566, 221286, 232059, 188878, 226260,
    147238, 282651, 124276, 275283, 147261, 263096, 121272, 221354, 174158, 178837, 76966, 227732,
    242602, 221407, 132436, 269801, 287989, 168434, 116615, 279840, 234420, 269953, 120336,
    248530, 147603, 221487, 211735, 108805, 288576, 292309, 240421, 281609, 175765, 6304, 188440,
    167284, 116893, 130957, 232254, 16117, 138245, 287877, 82567, 109305, 281446, 192042, 198655,
    167329, 179089, 128463, 75912, 252765, 259955, 74288, 224828, 196878, 255703, 257813, 237160,
    175780, 239358, 237843, 124824, 230460, 239433, 196935, 221530, 104861, 158903, 272292,
    218767, 253387, 221615, 253433, 62406, 222792, 226977]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [7266]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 24 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [7266]
private theorem eq3 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [7294, 78312, 23904, 47270, 72, 30823, 7408, 180269, 108090, 31342, 69051, 134781, 150224,
    68902, 176248, 105939, 176222, 24053, 29648, 142304, 35476, 7559, 7541, 87196, 198298, 36376,
    222140, 258962, 27393, 76785, 219012, 831, 33941, 48385, 221993, 211527, 29851, 79012, 106186,
    31430, 25030, 72084, 54505, 7783, 74111, 100871, 25063, 131428, 46558, 71753, 275018, 112834,
    1197, 79149, 48261, 106145, 113724, 194389, 64931, 128008, 19313, 79107, 72106, 118316,
    183292, 69253, 48242, 19290, 70921, 134479, 176318, 109111, 156385, 30299, 88910, 1365,
    176494, 24619, 181088, 79220, 19748, 256382, 136327, 184086, 1958, 34400, 24966, 1118, 83748,
    132619, 128939, 144430, 136341, 142486, 28105, 222041, 127100, 72179, 49022, 49049, 230861,
    150468, 204608, 194219, 50667, 145668, 156379, 44554, 80103, 21998, 21097, 77155, 119844,
    54588, 19727, 78477, 55880, 114187, 3017, 27913, 1675, 169421, 205250, 133953, 106646, 21390,
    119745, 195795, 127240, 187581, 173400, 96277, 204348, 152047, 96321, 177310, 145777, 28647,
    200819, 50365, 56420, 37768, 177057, 72493, 44596, 222486, 77662, 102347, 127920, 218393,
    25398, 160712, 28828, 57368, 21069, 97047, 56465, 11616, 22150, 144151, 129293, 184473, 93173,
    50926, 35745, 211009, 69681, 89048, 37607, 159914, 55294, 79410, 142547, 25270, 181731,
    145158, 56856, 152006, 74121, 50126, 107887, 107891, 192691, 49488, 56882, 110025, 114367,
    50719, 181608, 222457, 96748, 92976, 149622, 201054, 37187, 4093, 30970, 13050, 50453, 96496,
    49713, 2765, 44665, 3741, 34369, 72735, 169872, 70104, 38050, 50867, 200994, 58518, 12827,
    45725, 4342, 152454, 4370, 164705, 13418, 38252, 80956, 183063, 173354, 234066, 234093,
    285302, 201402, 192901, 177747, 228646, 201476, 59639, 293044, 222602, 157711, 123325, 226134,
    70227, 176100, 199413, 219118, 226972, 155782, 243386, 287594, 115637, 268157, 67603, 287004,
    22725, 285845, 152922, 271570, 246698, 86825, 22785, 121209, 210967, 283087, 193007, 213161,
    236152, 60741, 15217, 153245, 224486, 138005, 103712, 227653, 237593, 116482, 113011, 226292,
    280628, 158644, 227744, 15681, 156107, 147420, 279649, 15835, 234396, 132460, 116675, 215395,
    52359, 228732, 208791, 42997, 120769, 124917, 272558, 110548, 23374, 251738, 104929, 188085]
private theorem eq4 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [7266]
private theorem eq5 : m4 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [7266]
private theorem eq6 : m4 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [7266]
private theorem eq7 : m4 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 63810, 45430, 7334, 24025, 41211, 35455, 18511, 209, 204256, 53827, 139722, 134888, 328,
    64140, 149136, 180505, 18617, 200067, 24433, 154515, 36098, 172723, 229721, 187527, 255,
    36007, 43701, 106314, 84960, 200118, 134978, 134418, 27723, 73522, 181, 30403, 151728, 870,
    27697, 48199, 30534, 211362, 135147, 47524, 29784, 155491, 66250, 140459, 1575, 222012,
    134759, 126717, 161608, 168608, 49633, 42583, 57117, 64883, 100952, 8017, 214304, 43997,
    21221, 76578, 839, 1560, 113915, 280914, 36651, 223145, 69901, 12266, 168010, 80531, 201067,
    133188, 57312, 166412, 71308, 135593, 145583, 101893, 95389, 192889, 196110, 152606, 170634,
    230019, 38679, 178120, 130006, 97856, 252996, 230108, 14866, 134138, 132351, 75808, 29193,
    51883]
private theorem eq8 : m4 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [63801, 26, 45430, 7334, 78312, 23904, 63810, 24025, 31151, 72, 47270, 18511, 209, 41211, 30823,
    69552, 68902, 134781, 29648, 134888, 43701, 142304, 64377, 18617, 180269, 200067, 112801,
    78762, 24433, 70862, 187527, 154515, 180505, 205388, 106186, 107675, 255, 176318, 222098,
    54463, 159827, 149136, 176195, 211527, 139925, 258962, 128008, 47524, 79107, 85730, 105939,
    151728, 25063, 21221, 31445, 73522, 64597, 71641, 48242, 64931, 991, 106314, 183292, 34421,
    25031, 69253, 1110, 233694, 8017, 113724, 46558, 211362, 221993, 1560, 200472, 222012, 190516,
    114187, 113915, 134759, 134547, 36609, 49779, 176725, 159914, 126717, 230861, 254457, 90149,
    3721, 21976, 28828, 97047, 56465, 144147, 65369, 94983, 106292, 1365, 64883, 24966, 1197,
    47951, 1359, 76578, 132619, 1575, 200389, 37607, 242309, 101087, 175004, 144980, 79693, 28105,
    21339, 242441, 223145, 194219, 120608, 173400, 37151, 50719, 12133, 96748, 149622, 201052,
    152405, 69901, 50365, 12266, 177057, 177455, 246633, 133188, 160712, 2870, 57312, 21998,
    85019, 37888, 25483, 166412, 140358, 67035, 71308, 129293, 144371, 87749, 114124, 106486,
    101893, 58518, 12840, 45725, 232980, 195039, 192889, 4370, 119468, 137212, 137306, 152606,
    137385, 170634, 81089, 271037, 241222, 223212, 149916, 241292, 287594, 230876, 180799, 252996,
    223226, 263031, 210305, 180911, 255586, 175999, 15540, 165345, 190229, 263182, 202672, 202701,
    229192, 220158, 280096, 120769]
private theorem eq9 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [210823, 7294, 127, 60, 27159, 7390, 43527, 27215, 204263, 74837, 127059, 107644, 7633, 33862,
    31342, 139722, 18691, 87197, 79071, 83, 88332, 7559, 180344, 176285, 183604, 70766, 120561,
    64072, 54484, 48199, 106550, 7783, 127240, 188539, 387, 134907, 64739, 54034, 28076, 126856,
    176538, 195561, 222041, 129213, 72493, 182589, 195240, 13841, 166870, 170566, 292574, 70425]
private theorem eq10 : m9 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7266]
private theorem eq11 : m9 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [7294, 127, 35455, 27159, 53827, 7633, 33862, 134479, 181, 127059, 71753, 139722, 36007, 30403,
    79071, 328, 108090, 69051, 387, 64140, 176494, 176285, 19748, 74111, 29642, 7559, 48199, 7783,
    109111, 28076, 27723, 49049, 25398, 24539, 870, 181088, 54034, 29784, 195561, 20308, 55880,
    46870, 89048, 3017, 204421, 106646, 26655, 135593, 50926, 242218, 153267, 280628]
private theorem eq12 : m9 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26174, 35455, 127, 107644, 27159, 43527, 27215, 53827, 33862, 83, 74400, 74837, 7633, 181,
    139722, 127059, 71753, 387, 29642, 64399, 19164, 176285, 79342, 328, 64140, 180344, 48199,
    87197, 71897, 134907, 870, 181088, 71712, 74111, 54034, 46870, 222868, 133953, 129213, 22092,
    24899, 166870, 170566, 61247]
private theorem eq13 : m9 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [7266]
private theorem eq14 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [18335, 78312, 23874, 74, 35455, 81, 204256, 47282, 35895, 35921, 73522, 47337, 188216, 24499,
    189633, 18653, 259, 7476, 105868, 176248, 142111, 193271, 35476, 376, 18539, 43655, 36007,
    100498, 85781, 112806, 18843, 27292, 27223, 27323, 64140, 64079, 33189, 134418, 70901, 88910,
    88877, 99728, 161275, 54373, 251101, 88772, 111897, 215717, 36158, 73603, 135043, 54084,
    27564, 257089, 7919, 176318, 214265, 27393, 87310, 7748, 262519, 105958, 31257, 24185, 111227,
    118351, 106081, 43939, 7953, 47593, 144270, 101005, 47820, 27751, 204544, 990, 65418, 878,
    106124, 176494, 77155, 25053, 135276, 48385, 41365, 214281, 180314, 142333, 69317, 69200,
    183288, 36475, 70802, 36447, 205999, 55026, 35625, 24966, 84986, 192637, 43997, 45499, 54708,
    174897, 29946, 8956, 1013, 79149, 54588, 128042, 54799, 88887, 100885, 7661, 1197, 24619, 940,
    54614, 100840, 100871, 200281, 181637, 92566, 118522, 194240, 184051, 189421, 20584, 203754,
    65454, 87522, 77216, 160393, 227078, 159931, 231030, 2291, 200554, 260093, 195225, 56088,
    155604, 35511, 165422, 49919, 111675, 74735, 101491, 37635, 120615, 122233, 37019, 109942,
    206012, 84698, 161423, 34334, 194942, 42479, 49289, 176112, 244081, 280903, 112953, 58607,
    238551, 107891, 101694, 192704, 203834, 162064, 72529, 189284, 227139, 75358, 75220, 172003,
    3573, 43249, 122701, 106953, 57144, 37364, 238497, 120087, 194094, 3769, 3780, 214490, 57548,
    65367, 66152, 149759, 95389, 200907, 12835, 84724, 77292, 173102, 227071, 128916, 165277,
    76295, 87547, 113965, 9405, 56531, 140512, 24746, 188739, 181572, 75297, 101330, 56594,
    218868, 101183, 30896, 211036, 135801, 20495, 109661, 181308, 20558, 55725, 28150, 10255,
    88978, 48773, 44095, 180581, 37679, 56786, 28188, 169803, 28011, 106827, 12105, 86357, 80103,
    95204, 277150, 58025, 21815, 89538, 96865, 72633, 145742, 101816, 31730, 11449, 108679, 69923,
    21005, 266413, 167969, 22057, 83908, 2940, 22150, 4236, 90340, 11673, 65356, 4242, 207067,
    57527, 93173, 22243, 3896, 181335, 120131, 66179, 78477, 135642, 156625, 192760, 44337,
    269104, 55434, 131665, 223408, 114581, 136327, 200411, 151872, 156623, 101427, 9980, 47098,
    57726, 27961, 101971, 79807, 164819, 72061, 199943, 65785, 88167, 56856, 122497, 220496,
    107887, 84061, 132670, 49572, 168600, 4128, 50475, 94918, 37323, 21904, 58251, 172916, 219832,
    28771, 3721, 184349, 99175, 210689, 140795, 35683, 149318, 200972, 247723, 184454, 72759,
    195540, 187735, 216658, 142707, 227155, 144151, 58792, 34758, 12765, 193742, 77798, 107102,
    192739, 176591, 37976, 127240, 145142, 122472, 106922, 99767, 189311, 34252, 36791, 58373,
    21168, 20230, 90464, 215529, 58891, 170141, 95454, 93272, 266299, 190968, 115143, 59023,
    205445, 122966, 272018, 150821, 227231, 227244, 267834, 162272, 162317, 137035, 227271,
    227280, 97426, 219796, 288506, 292619, 4727, 290999, 218955, 260296, 100346, 32029, 262840,
    132137, 227318, 204852, 45009, 184996, 285001, 75587, 45048, 286209, 278987, 91225, 129873,
    99533, 207671, 155782, 130004, 5116, 157834, 262932, 214547, 91342, 164675, 67598, 227359,
    277394, 194498, 227395, 109268, 269219, 176136, 227414, 215833, 193007, 128568, 267234,
    103433, 51582, 126179, 202205, 252151, 60741, 224293, 227462, 227478, 227497, 180836, 118870,
    227513, 25901, 171933, 143218, 124004, 216003, 270872, 195260, 224407, 277790, 227556, 185851,
    227590, 263479, 67773, 110411, 210366, 30732]
private theorem eq15c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [124167, 185913, 141301, 227626, 277017, 257651, 175999, 227653, 232027, 215865, 281167, 226292,
    113025, 143437, 213392, 88643, 103939, 224688, 242603, 194725, 215884, 272223, 224748, 194874,
    227804, 6450, 286657, 32323, 287494, 127149, 150693, 289745, 164453, 128430, 126386, 227901,
    208722, 283681, 199753, 133569, 227932, 193501, 52584, 224828, 228009, 215917, 174328, 32430,
    128495, 265126, 269310, 237843, 104745, 62142, 175816, 228037, 40165, 158903, 247857, 228073,
    236487, 27080, 218767, 30163, 226668, 188077, 290051, 265301, 283745, 124945, 222790, 226977,
    211758, 117292, 52660, 228144, 256850, 167543, 261715, 233467, 226609, 286260, 228239, 202928,
    291271, 75992, 217878, 222800, 258897, 117491, 271213, 33457, 197044, 53032, 76035, 153986,
    203050, 68453, 277518, 198957, 163153, 139073, 235393, 253981, 194163, 91740, 228272, 179557,
    139122, 93623, 105343, 125321, 87058, 290651, 110796, 53391, 163279, 45375, 280583, 23507,
    107496, 91966, 125458, 228342, 228357, 288611, 98274, 291433, 245682, 117908, 228438, 261920,
    228457, 194207, 228473, 225254, 187245, 204176, 63437, 179915, 168365, 218200, 242775, 118041,
    258087, 167892, 277643, 228521, 228531, 222341, 53560, 105707, 41169, 159745, 226934, 149132,
    105797]
private theorem eq15c450 : m15c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [26, 43029, 7294, 68774, 23904, 47270, 53827, 180247, 41321, 31342, 53982, 205227, 18696, 74676,
    24053, 30403, 210838, 70666, 108090, 181, 78745, 105893, 27416, 182300, 73577, 7408, 33862,
    142363, 112911, 128008, 34127, 47924, 64950, 71753, 36376, 31630, 54941, 106312, 1213, 48091,
    100960, 1044, 256382, 215957, 160613, 144275, 193610, 31430, 204404, 54829, 48303, 100547,
    188250, 831, 1958, 88085, 140026, 135147, 7796, 84960, 54505, 35571, 100983, 231204, 33602,
    32825, 19061, 119844, 131428, 69218, 7783, 83748, 188567, 151039, 211535, 126692, 188808,
    20938, 48076, 26553, 125825, 109874, 19748, 74111, 135004, 183341, 1675, 77263, 169421,
    114048, 127920, 99119, 25399, 94453, 3741, 57215, 107082, 25661, 64744, 43961, 181088, 48242,
    89013, 87428, 94154, 85241, 2132, 154717, 133953, 49839, 55294, 113828, 49022, 79410, 142547,
    10188, 10270, 135904, 182495, 206758, 92603, 220297, 149443, 129242, 30970, 49633, 21791,
    50804, 86424, 93974, 102347, 246633, 136605, 13062, 58192, 145830, 177199, 95291, 58270,
    92790, 57345, 21069, 198499, 199357, 11775, 177387, 122576, 222922, 64531, 19290, 215487,
    79581, 184159, 135428, 3017, 37607, 220476, 149373, 174880, 209858, 106646, 142824, 56064,
    106666, 111336, 211067, 119133, 109183, 195795, 108568, 44170, 1888, 187581, 19808, 156408,
    20671, 65714, 222486, 49713, 57117, 201067, 44669, 57258, 120100, 169872, 235559, 226038,
    126056, 21052, 157033, 70131, 243231, 50867, 93167, 109242, 145534, 145544, 145236, 229350,
    220624, 201402, 290397, 262141, 272076, 207392, 290682, 97543, 95488, 289826, 4991, 281714,
    38777, 262253, 91307, 166966, 287756, 178174, 97900, 121227, 134138, 170951, 75808, 34867,
    229278, 103631, 224486, 228707, 133515, 120471, 202300, 51883, 15540, 6604, 228732, 208791,
    254017, 228030, 6806, 247880, 228762, 117226, 110548, 131210, 125487, 203331, 125500, 98261,
    209448, 209464, 228800, 236872, 228826, 192512, 239640, 267451, 223187, 225303, 203553,
    105756, 228864]
private theorem eq16 : m15 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 27173, 132545, 180271, 35945, 105912, 53985, 24951, 47298, 35405, 24352, 78788, 183189,
    30299, 78338, 68902, 190404, 7623, 180281, 29648, 87196, 183670, 69595, 225936, 121441,
    176208, 74076, 176159, 45641, 100530, 19244, 216040, 106186, 1232, 25063, 73591, 113724, 8894,
    199261, 190518, 48866, 135772, 151728, 54362, 70964, 76770, 69082, 64931, 7705, 70921, 113690,
    187512, 214885, 216068, 164624, 280914, 55222, 28105, 74429, 223488, 1746, 136389, 101483,
    176825, 142535, 44554, 231042, 31931, 13050, 247419, 229829, 21958, 21998, 223533, 180645,
    44285, 21075, 108381, 214927, 220451, 155482, 177737, 164940, 141148, 226822, 172802, 67603,
    210285, 126754, 82567, 104861]
private theorem eq17 : m16 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [76145, 42338, 31151, 134865, 180271, 53810, 30297, 76763, 78713, 35906, 180281, 24940, 35945,
    18424, 18580, 94632, 47298, 183776, 68880, 242718, 135260, 8545, 176208, 64098, 106045, 32871,
    64964, 105913, 183670, 1168, 73591, 223115, 64931, 106550, 225930, 47037, 19244, 83949, 24551,
    71573, 19558, 25063, 69082, 113724, 242807, 144100, 27662, 226636, 190518, 136583, 142907,
    223525, 1374, 8420, 48001, 54362, 71136, 142159, 163724, 135371, 133945, 151862, 65491,
    195495, 46584, 255742, 223488, 136389, 112939, 106706, 32896, 101603, 44554, 58705, 3562,
    11342, 2831, 34369, 85267, 126727, 94464, 94186, 214927, 220451, 160106, 135605, 254607,
    59383, 44961, 277272, 191267, 178122, 137654, 226822, 268157, 123901, 265001, 214985, 155158,
    105354, 194764, 205215, 179842, 95825, 149092]
private theorem eq18 : m16 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [193367, 42338, 23933, 26227, 181442, 35906, 18424, 78713, 24940, 176208, 53985, 183670, 203,
    24951, 94632, 35405, 105913, 26184, 30297, 139993, 54049, 169474, 18580, 135260, 139972,
    225936, 69158, 41245, 83949, 71573, 1417, 225930, 189854, 36306, 106303, 46845, 242807, 73703,
    93062, 21922, 142907, 24551, 30534, 8459, 187512, 19244, 8648, 226636, 169748, 42585, 11342,
    195729, 89643, 41774, 126727, 2954, 18452, 68880, 77148, 1374, 151728, 71136, 73591, 76770,
    142159, 8894, 70921, 113690, 31520, 65102, 235453, 195495, 46584, 65520, 9456, 55222, 112939,
    219456, 101603, 135925, 11287, 89571, 2831, 46662, 102474, 28828, 77273, 25500, 85267, 211104,
    59383, 293254, 228681, 249341, 257618, 155158, 29154, 218711, 110435, 16231, 150728, 158855,
    104861, 104960, 53445, 194764, 270935, 179842, 95825, 149092]
private theorem eq19 : m16 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [7, 27173, 23933, 132545, 188514, 35906, 105913, 53985, 29648, 183189, 24951, 30297, 118363,
    78338, 139722, 68902, 183670, 7623, 47298, 69595, 121441, 189854, 106186, 68880, 83949, 33941,
    19244, 9456, 50858, 18511, 200067, 135256, 24551, 71573, 176159, 30534, 113724, 70921, 45641,
    113690, 216068, 37621, 135772, 42583, 24627, 70964, 109129, 25063, 48261, 214304, 76770,
    69082, 1384, 8894, 21221, 46845, 47524, 31520, 164624, 65102, 55410, 77207, 280914, 211568,
    214411, 142535, 65657, 73703, 31931, 11287, 90068, 94423, 247419, 41742, 90149, 93062, 211931,
    21998, 37888, 177737, 293254, 137654, 172802, 126156, 217455, 110435, 153482, 138418, 104708,
    167405, 291636, 198042]
private theorem eq20 : m16 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [7294, 31151, 68774, 42338, 23925, 24940, 26184, 105913, 18424, 78713, 78732, 24352, 68880,
    78683, 43186, 35906, 85520, 76467, 18696, 18580, 76763, 7408, 30297, 203662, 210838, 182300,
    180281, 181442, 27416, 47429, 119874, 35416, 78361, 41245, 94632, 176208, 140096, 139993,
    76278, 1044, 64931, 100817, 105926, 94693, 128008, 242718, 183776, 225930, 83748, 113158,
    188250, 180363, 19244, 119063, 24551, 26553, 8459, 209782, 41359, 8931, 126857, 19354, 206408,
    112911, 135260, 71136, 47924, 128675, 225936, 54049, 226636, 34127, 83949, 1233, 132802, 7812,
    108111, 54149, 242807, 30418, 193422, 112834, 274471, 8658, 215957, 149221, 26327, 181088,
    181067, 96150, 176301, 78377, 831, 216041, 772, 1958, 106208, 48001, 73591, 100960, 1384,
    19290, 7783, 151492, 144100, 203720, 8386, 108217, 54941, 193642, 171458, 10298, 214337,
    142907, 136293, 1374, 19061, 8163, 223115, 76210, 47037, 211535, 183341, 144904, 205358,
    192796, 169748, 172684, 79410, 119133, 164310, 37113, 219275, 222488, 90087, 136583, 20938,
    57215, 144532, 70956, 142159, 88085, 132583, 85230, 87428, 30592, 135428, 94154, 195495,
    220476, 57680, 1675, 255742, 36682, 209858, 55294, 25154, 113829, 49022, 56035, 56064, 142547,
    187581, 176904, 112939, 32896, 44252, 106813, 92899, 206792, 77391, 95183, 4126, 129242,
    212463, 181223, 50436, 44258, 197670, 11342, 89571, 66828, 13062, 58192, 46647, 2831, 187631,
    58256, 57258, 223525, 206943, 126727, 44285, 90328, 85199, 109242, 145520, 122576, 78556,
    32848, 7705, 1417, 142461, 223392, 176971, 151862, 247984, 255755, 129356, 77207, 46584,
    85241, 149373, 74176, 3132, 76866, 223488, 56626, 44399, 128863, 135547, 46936, 36744, 89212,
    114236, 56721, 101603, 28464, 20674, 152006, 129021, 31877, 114272, 89278, 28512, 4075,
    102281, 49633, 133704, 212672, 49713, 58705, 201067, 195729, 161879, 34369, 136160, 135567,
    25500, 184548, 94464, 156748, 132714, 160106, 72829, 98871, 223578, 85426, 273671, 195090,
    170423, 77917, 59383, 289469, 182353, 129781, 157533, 293254, 290682, 207463, 228681, 5010,
    91299, 168685, 178174, 243451, 130137, 103125, 249210, 285845, 250518, 207976, 265001, 272922,
    111790, 116209, 229040, 249379, 243646, 155158, 210324, 228952, 61284, 208352, 241530, 187871,
    191784, 263088, 121272, 283650, 61510, 227760, 281586, 130844, 229078, 113064, 192030, 279146,
    16231, 150728, 147846, 6806, 131074, 158855, 104861, 264764, 110590, 212151, 131210, 32450,
    104960, 245287, 16888, 126647, 229136, 192121, 257964, 205305, 194631, 217901, 262396, 42183,
    105354, 83356, 179601, 108952, 194764, 228814, 174762, 125586, 282957, 179842, 76083, 267451,
    225269, 95825, 209669, 203553, 118198, 83655, 105756, 149092]
private theorem eq21 : m15 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [76145, 26, 193369, 47270, 31342, 180247, 41321, 134865, 105893, 29687, 160613, 180271, 70666,
    30403, 151039, 35945, 183189, 190384, 163724, 32871, 78745, 92501, 74082, 47648, 36376, 27662,
    76490, 33862, 64098, 74676, 42813, 1182, 106312, 1213, 19748, 169114, 65491, 169421, 174880,
    30970, 19558, 25063, 48039, 106550, 161325, 96139, 245812, 206679, 133953, 101161, 136374,
    135904, 19808, 106256, 11287, 252197, 25399, 219401, 57345, 120100, 198499, 199357, 110918,
    135605, 229350, 46210, 254607, 277272, 86861, 51512, 285086, 133515, 124232, 94572, 209464,
    270935, 273524, 275985]
private theorem eq22 : m21 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [63800, 20, 76145, 193369, 63845, 26174, 31342, 27185, 210828, 108069, 105893, 169474, 76490,
    32871, 183189, 85711, 190384, 29687, 54698, 74920, 180271, 109090, 42813, 43127, 1182, 27662,
    36306, 169421, 98796, 140734, 35945, 64098, 1163, 151739, 106550, 189846, 245812, 142630,
    135904, 69783, 106256, 194458, 94453, 57345, 198499, 270935, 275985, 68716]
private theorem eq23 : m21 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 30251, 193367, 180205, 210828, 26174, 203, 41321, 180247, 108069, 128600, 74676, 1213,
    169474, 94118, 26235, 76490, 29687, 42815, 211365, 33862, 43127, 54698, 199838, 33311, 85711,
    277917, 106550, 121860, 169114, 106303, 106312, 231204, 216079, 36306, 98752, 174880, 98796,
    30970, 65941, 89643, 63863, 190384, 19672, 101066, 8723, 180462, 89013, 74082, 43068, 108136,
    189846, 8648, 96139, 238616, 101957, 9456, 190186, 195515, 55706, 41427, 114048, 106256,
    37099, 58043, 277112, 25399, 156722, 120100, 67053, 94186, 87758, 140913, 135605, 229350,
    97543, 123900, 236256, 224443, 124232, 247880, 186636, 229302, 125538, 270935, 273524, 275985]
private theorem eq24 : m21 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26, 193367, 47270, 26174, 26227, 31342, 94118, 180247, 203, 53827, 41321, 108069, 35405, 78745,
    74676, 53982, 18452, 42815, 160613, 70666, 76490, 169474, 193614, 30403, 1213, 135004, 36376,
    94453, 33862, 106303, 71573, 231204, 74082, 144275, 19183, 189846, 8648, 36306, 169421,
    206758, 114048, 98796, 37099, 30970, 198499, 54698, 54829, 64531, 135147, 65102, 132984,
    101957, 9456, 174880, 133953, 55706, 41427, 135904, 19808, 180566, 106256, 73703, 11301,
    127920, 25399, 44669, 89643, 57345, 120100, 243231, 58511, 229350, 220628, 205464, 97543,
    86861, 257618, 230218, 110435, 6604, 292686, 254017, 167457, 228115, 229302, 270935]
private theorem eq25 : m21 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [181188, 7294, 76163, 26174, 68774, 23933, 71524, 180247, 94118, 107763, 108069, 53827, 181442,
    41321, 26235, 18452, 18424, 85513, 24206, 63951, 182300, 76467, 203654, 7408, 78732, 24073,
    33862, 68860, 47429, 63953, 35906, 203, 76490, 35416, 41245, 24951, 74758, 76276, 94632, 8931,
    19244, 34042, 135004, 169474, 119874, 83949, 189846, 274471, 8386, 8648, 160613, 119063,
    36306, 24551, 231204, 100817, 113158, 211006, 215957, 19391, 71573, 33311, 225930, 135147,
    54049, 30418, 210560, 31630, 34127, 1213, 1233, 1384, 64531, 100983, 7783, 94723, 78377,
    203720, 31520, 108217, 106303, 54698, 24647, 8459, 20301, 47037, 142907, 135256, 19375, 70964,
    8723, 64921, 1044, 831, 187559, 109634, 169638, 114048, 90087, 25399, 90160, 106312, 26553,
    71136, 47924, 164805, 30534, 27834, 69218, 89013, 88085, 132583, 211009, 30592, 135428, 98752,
    154717, 160913, 77263, 142486, 172684, 166338, 113829, 109183, 3236, 9306, 112939, 11927,
    56755, 164310, 50050, 99797, 73703, 212463, 30970, 21767, 42585, 127920, 89643, 3744, 102474,
    77273, 206943, 126727, 10524, 155552, 1958, 106208, 1374, 8163, 885, 54829, 125825, 48242,
    100960, 142159, 32848, 19290, 132802, 1417, 211833, 215487, 223392, 176971, 212517, 214399,
    83962, 247984, 205358, 182524, 235453, 24729, 211568, 161753, 85241, 132984, 30882, 74176,
    151757, 192796, 174880, 77484, 214909, 49835, 56035, 41472, 128863, 212579, 10789, 55706,
    49210, 41427, 36744, 19808, 56721, 37041, 180566, 106256, 37099, 190193, 72425, 188780, 89839,
    50065, 122254, 190286, 106813, 92899, 89278, 28512, 12900, 11279, 80511, 12387, 129413, 80531,
    99119, 277112, 13062, 201067, 2831, 161879, 211931, 44669, 57258, 102416, 136160, 235559,
    21044, 157033, 11627, 122800, 99287, 212755, 229350, 211104, 59383, 289469, 288352, 205464,
    293254, 97543, 262172, 207463, 289826, 249379, 147021, 229278, 289683, 155158, 255124, 217455,
    81930, 84372, 52089, 82237, 6604, 164774, 16231, 150728, 292686, 254017, 143623, 109428,
    158855, 210432, 6896, 119821, 104861, 224883, 247880, 264764, 226605, 229094, 273478, 131210,
    104960, 228115, 82991, 194631, 239531, 32625, 125302, 151593, 68500, 229444, 228422, 70562,
    74014, 270935, 222156, 17964, 225269, 245749, 95825, 35287]
private theorem eq26 : m15 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26, 68753, 42338, 47270, 176208, 26184, 76763, 30266, 128008, 113690, 54878, 139972, 151728,
    139993, 31430, 24940, 19061, 46845, 211535, 85711, 216041, 55222, 79410, 11342, 20938, 145830,
    30403, 84960, 126692, 212368, 190711, 49022, 56064, 187581, 10270, 98796, 102281, 222486,
    89571, 57215, 57345, 4655, 256492, 191267, 218711, 247248, 167457, 105299, 107608]
private theorem eq27 : m26 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [26, 42338, 210828, 180205, 26184, 176208, 188250, 78683, 30266, 70629, 76763, 121860, 47368,
    182419, 211365, 7812, 139993, 211535, 85711, 216079, 19061, 135217, 199838, 84960, 113670,
    108111, 225936, 151492, 55222, 187581, 98796, 11342, 89571, 20938, 63863, 43186, 48001,
    223115, 216041, 96139, 159889, 49022, 79410, 56064, 9141, 135547, 95183, 102281, 222488,
    156722, 71260, 44285, 290682, 123900, 116209, 258137, 104381, 223187, 180005]
private theorem eq28 : m26 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [42338, 210828, 180205, 26184, 42412, 129, 30312, 64116, 30266, 83731, 32808, 47368, 95956,
    113690, 70629, 76763, 182419, 24657, 151667, 78361, 64088, 42441, 121860, 139972, 139993,
    31514, 238580, 77071, 135217, 113670, 151492, 85697, 216041, 216079, 89212, 98796, 109044,
    219275, 11342, 145830, 63863, 199838, 76829, 119844, 7812, 149207, 85230, 166362, 212368,
    77489, 9141, 135547, 10202, 152224, 21572, 92705, 95183, 99057, 102281, 222488, 89571, 114643,
    215665, 86503, 20178, 177522, 204839, 215289, 39067, 123900, 27014, 15002, 213244, 141216,
    143237, 133492, 258137, 229078, 104381, 23357, 107608]
private theorem eq29 : m26 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26, 68753, 47270, 188514, 83731, 42412, 30312, 129, 205342, 216542, 113690, 54878, 47368,
    64116, 24657, 23904, 139972, 211535, 128079, 53985, 135217, 113670, 85711, 135772, 119082,
    190578, 145830, 37439, 18511, 77071, 151728, 26449, 84960, 131428, 46845, 1592, 212368, 9141,
    10202, 21425, 65657, 10270, 102003, 102281, 89570, 58203, 114643, 215665, 226535, 11576,
    145219, 201498, 39067, 15002, 258137, 30760, 6877, 124903, 45356, 68515, 107608]
private theorem eq30 : m26 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [181188, 26, 68753, 7294, 47270, 23933, 68774, 188514, 23904, 71524, 41321, 18696, 53985,
    181442, 26227, 53827, 24951, 35906, 85513, 203, 107763, 7408, 35416, 64116, 33862, 256382,
    113690, 45804, 54878, 181, 180247, 19244, 8648, 135004, 189854, 160613, 200067, 70921, 225930,
    135147, 211535, 36421, 63951, 46845, 231204, 71753, 139972, 188563, 34127, 151728, 1213,
    24551, 1384, 1417, 187512, 31520, 83949, 54829, 126692, 18511, 34040, 135256, 84960, 70964,
    109129, 30534, 88085, 169748, 172684, 204682, 73703, 25399, 189319, 106303, 106312, 43961,
    19375, 109874, 64531, 8894, 212368, 77263, 174880, 135772, 72179, 106646, 189447, 119082,
    10188, 55706, 10270, 114048, 21728, 11301, 30970, 21767, 10351, 42585, 90160, 93062, 114643,
    145830, 21922, 89643, 37888, 226535, 149340, 11635, 1374, 8163, 125825, 71573, 8723, 48242,
    119844, 131428, 76770, 142157, 214399, 30592, 65102, 205358, 182524, 36600, 94154, 235453,
    161517, 79662, 280914, 55460, 9945, 2193, 9456, 49795, 190711, 49835, 209858, 49022, 189433,
    109183, 3211, 3229, 212579, 10789, 108572, 10815, 65657, 188766, 9306, 112939, 169638, 135925,
    11287, 25346, 80511, 229535, 129413, 80531, 89570, 149692, 57117, 201067, 211931, 114483,
    57258, 46662, 28828, 129442, 77273, 11549, 152343, 206943, 11576, 57409, 157033, 10524,
    155552, 288337, 229350, 211104, 288352, 293254, 97543, 201498, 39067, 121227, 39142, 15002,
    252128, 257618, 111767, 213244, 60879, 249379, 229278, 158367, 255124, 218711, 217455, 133515,
    84372, 245225, 6604, 244253, 30760, 275837, 251649, 6925, 138487, 104861, 167405, 228762,
    138633, 252746, 32625, 17459, 125370, 53445, 289428, 151593, 68500, 229444, 194766, 107608]
private theorem eq31 : m15 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [132545, 180198, 29648, 18851, 31342, 68902, 205342, 78745, 27416, 149136, 182300, 183670,
    128008, 118363, 31430, 139722, 204406, 216542, 109461, 19003, 121441, 216068, 142547, 129242,
    53792, 69595, 106208, 24631, 33941, 48261, 1044, 7783, 87428, 154717, 169421, 133953, 214411,
    79410, 142535, 21425, 106744, 50804, 90149, 20919, 57215, 21998, 127621, 198499, 146225,
    241410, 228707, 117023, 228030, 40218, 242950, 110548, 92012, 95794]
private theorem eq32 : m31 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [26174, 31342, 205227, 47429, 27416, 24206, 78745, 128008, 24073, 182300, 73577, 183670, 204404,
    8386, 118363, 31430, 100983, 54049, 183341, 36306, 19061, 24647, 1044, 129242, 246633, 57228,
    198499, 41245, 106208, 26449, 64921, 139993, 831, 31630, 87428, 46584, 154717, 169421, 133953,
    79410, 119133, 142547, 50804, 13062, 3741, 3744, 102474, 235559, 126727, 228681, 155158,
    150728, 110548, 131210, 104960, 236872, 74014]
private theorem eq33 : m31 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [26174, 29648, 47429, 24206, 205342, 129, 42412, 24073, 182300, 8386, 118363, 7769, 216542,
    54049, 128079, 36306, 19544, 8459, 100983, 221998, 113670, 31630, 160913, 9141, 106744, 90087,
    127820, 41245, 106208, 26449, 26553, 176159, 110854, 64921, 109461, 831, 211009, 1592, 46584,
    161753, 154717, 181359, 77489, 41472, 110938, 109634, 21425, 102003, 212463, 237986, 3744,
    126727, 145219, 207463, 228681, 258137, 6873, 35768, 273478, 131210, 104960, 45356, 286344,
    92012, 70562]
private theorem eq34 : m31 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [30240, 132545, 180198, 29648, 26174, 18851, 74837, 18617, 42412, 205342, 41279, 24073, 95970,
    78745, 118363, 75008, 183670, 204406, 211362, 7769, 176455, 128079, 221998, 113670, 216542,
    54049, 127820, 129, 53792, 24206, 106208, 26449, 176159, 33941, 48261, 1359, 94319, 1592,
    154717, 169421, 133953, 149390, 87589, 214411, 77489, 21425, 36732, 141931, 106744, 184532,
    126026, 20919, 3744, 12611, 248167, 143246, 6873, 35768, 286344]
private theorem eq35 : m31 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 26, 7334, 78312, 72, 35455, 23904, 132545, 18511, 142112, 139722, 18851, 18617, 7422,
    182290, 78338, 149136, 181, 53827, 176195, 183670, 29648, 64140, 7623, 41217, 200067, 36007,
    30403, 183189, 69179, 134781, 328, 24951, 193253, 142345, 231204, 45641, 835, 106186, 214265,
    71753, 18916, 26389, 187512, 8996, 29851, 187527, 258962, 172723, 54878, 211535, 29784, 24433,
    74111, 457, 47524, 70873, 135147, 204406, 100952, 79220, 210625, 229721, 200281, 70921, 24251,
    199261, 193610, 134418, 121441, 79107, 189141, 33941, 64531, 19748, 131428, 36150, 183292,
    151728, 24631, 99728, 64618, 48261, 100689, 1213, 870, 77155, 150741, 8894, 1197, 48199,
    48289, 211362, 21221, 89013, 35571, 176159, 119844, 70964, 36475, 214304, 64931, 55065,
    132619, 36492, 55447, 113965, 30896, 2349, 88910, 193988, 220020, 85005, 214399, 46870, 44337,
    114581, 113932, 169508, 94879, 134515, 144980, 36632, 101946, 48866, 169421, 211247, 28105,
    133129, 151900, 106646, 112016, 164834, 56088, 35511, 219526, 119745, 3229, 195795, 71897,
    1871, 10188, 10834, 219026, 212517, 184159, 65104, 113915, 2132, 77216, 192681, 2231, 49835,
    87589, 2291, 55628, 182338, 194219, 173400, 80103, 80531, 102347, 3667, 102403, 157002, 93062,
    3721, 229829, 28828, 21998, 36791, 200972, 152343, 57413, 131741, 46985, 222528, 28271,
    114124, 223408, 3017, 159931, 133953, 165530, 229797, 95090, 161608, 145777, 11192, 57949,
    28666, 80443, 98811, 96454, 114424, 73815, 21670, 119384, 50410, 31931, 212644, 94423, 247419,
    3493, 107912, 218393, 112302, 160699, 149692, 201059, 20919, 122701, 160712, 47070, 177324,
    3782, 72735, 37888, 86503, 166412, 180645, 11576, 111451, 172163, 21052, 37525, 56499, 145534,
    80227, 44310, 44335, 122578, 125903, 107082, 99266, 58562, 200389, 89048, 10739, 109661,
    145668, 88198, 204348, 94392, 166456, 201052, 11209, 72459, 188318, 66743, 89376, 96465,
    95192, 133696, 75220, 222486, 215748, 142832, 172003, 122342, 45879, 169865, 99143, 28771,
    10465, 57256, 114511, 145476, 43286, 169925, 199357, 214488, 206974, 140864, 164640, 57548,
    95389, 155482, 162148, 38105, 242120, 220605, 223792, 4370, 38185, 151558, 13418, 254802,
    132122, 234040, 290102, 146166, 97394, 183063, 229348, 254698, 173230, 234093, 291070, 201402,
    170421, 220684, 170455, 196110, 146225, 254565, 288506, 137105, 207378, 250399, 270119,
    184974, 248167, 100346, 119468, 228646, 212050, 283259, 32063, 262483, 166858, 244856, 119474,
    223907, 261004, 289232, 222250, 228937, 220782, 230000, 240638, 269877, 230019, 87857, 173300,
    240139, 75641, 213033, 259196, 262932, 91359, 146589, 33125, 230085, 126156, 264571, 121227,
    230108, 14866, 221043, 205542, 60684, 178448, 39142, 279025, 210285, 230117, 236187, 241410,
    75808, 256637, 270350, 287889, 227513, 34871, 60879, 230150, 178606, 5871, 230160, 256699,
    279985, 230179, 153250, 230218, 237058, 133515, 138066, 275202, 204012, 265090, 51801, 6148,
    147261, 280628, 51883, 15540, 82132, 119643, 162705, 268741, 280510, 230271, 204070, 283844,
    230282, 230297, 242382, 230367, 287765, 158704, 229597, 284547, 111839, 234593, 16270, 208793,
    227932, 255214, 116964, 16303, 162906, 138380, 179103, 117023, 254017, 230410, 74288, 68091,
    61996, 62001, 290600, 230432, 202672, 117136, 229192, 180964, 117168, 6925, 167405, 219727,
    291636, 110548, 230506, 23350, 258480, 230521, 104903, 236539, 196981, 16875, 128497, 230623,
    62469, 192182, 210497, 245384, 153812, 202928, 258796]
private theorem eq36 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1) c36 =
  m36 := by decide +kernel
private noncomputable def c37 : List Nat :=
  [63801, 63829, 43029, 26174, 7324, 27173, 27159, 47270, 209, 27215, 41211, 30823, 7633, 78788,
    112801, 73522, 78657, 7602, 205342, 78745, 134888, 43590, 190404, 35405, 134907, 43678,
    142304, 100861, 27393, 118363, 29642, 43997, 190461, 64377, 120480, 127059, 105912, 33862,
    48076, 200126, 94679, 222098, 108111, 211341, 18815, 181637, 27697, 118424, 140026, 31445,
    88048, 160866, 43137, 154515, 131816, 69253, 139931, 144254, 592, 64597, 64721, 34421, 100930,
    154607, 71641, 64883, 48242, 69082, 1359, 47983, 48399, 120431, 79342, 20308, 164624, 135440,
    220476, 126717, 140600, 230861, 209917, 66848, 136167, 66946, 140358, 74236, 58462, 106208,
    8420, 77071, 1981, 171440, 168490, 181088, 125825, 1232, 30534, 48210, 85202, 19164, 43908,
    100983, 94705, 221993, 151067, 79581, 181662, 36868, 131856, 36609, 175004, 101271, 49779,
    65577, 83977, 214411, 79269, 181304, 2362, 142547, 44170, 254457, 109714, 197552, 220521,
    44463, 200797, 98988, 151504, 12224, 152324, 50365, 12266, 136602, 12453, 133188, 238646,
    131716, 46662, 144499, 177231, 30645, 71308, 135593, 129293, 145583, 106486, 94983, 157199,
    13321, 192889, 276435, 123113, 166809, 250449, 177948, 152606, 180725, 137385, 97648, 178093,
    223212, 271396, 241292, 210148, 257522, 137654, 91315, 230876, 258255, 260477, 126229, 175999,
    141313, 245146, 185989, 281427, 263096, 208436, 178837, 252765, 255220, 263182, 175780,
    202701, 239433, 120769, 71434, 16826, 226977]
private theorem eq37 : m36 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [32795, 45430, 24025, 32780, 127, 142111, 63810, 161281, 180208, 78762, 87197, 220224, 79347,
    74076, 64399, 48006, 71720, 110886, 83, 43701, 991, 1365, 180336, 25053, 1110, 43971, 1575,
    188808, 171985, 21976, 12611, 144516, 144147, 24899, 144371, 12840, 106496, 11812, 31002,
    232980, 129328, 162160, 270182, 59174, 4875, 170566, 81064, 178102, 180799, 252996, 263804,
    247033]
private theorem eq38 : m37 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [45430, 24025, 127, 142111, 63810, 134479, 204256, 7570, 176494, 220224, 88374, 128008, 54463,
    84960, 19727, 54034, 79347, 200411, 161556, 43701, 74076, 25053, 24619, 1110, 8723, 113724,
    69651, 113670, 109111, 88461, 98722, 87520, 280914, 188808, 44399, 9625, 184086, 149622,
    37187, 131687, 57220, 56465, 109830, 144516, 22150, 144371, 93227, 12840, 11812, 129328,
    184782, 4875, 81064, 207698, 178102, 91307, 230953, 252996]
private theorem eq39 : m37 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [32780, 188514, 180208, 64079, 23862, 204256, 53982, 143, 134479, 161281, 134861, 27223, 176494,
    193269, 48006, 81, 74076, 84960, 84986, 19727, 71720, 131410, 280914, 50348, 25399, 44669,
    29732, 132949, 64399, 88877, 180336, 43939, 87520, 94794, 37187, 57961, 4024, 211463, 101816,
    12611, 184454, 216658, 109830, 204432, 93227, 31002, 166647, 141057, 91307, 32430, 198031]
private theorem eq40 : m37 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32795, 45430, 32780, 188514, 127, 23862, 53982, 161285, 78762, 180208, 193269, 132949, 79347,
    43701, 64399, 48006, 84960, 84986, 71720, 131410, 88461, 50348, 180336, 43971, 1322, 46860,
    87520, 94794, 200411, 171985, 4024, 21976, 12611, 200991, 86099, 109830, 144151, 93227, 12840,
    31002, 59174, 59448, 251296, 137279, 141057, 81064, 178102, 91299, 156027, 76939]
private theorem eq41 : m37 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [43029, 81, 27173, 47270, 68902, 134861, 204256, 30823, 47298, 27416, 35895, 210838, 176240,
    190404, 154497, 74076, 73522, 108090, 64079, 53982, 27223, 78745, 220224, 134479, 36376, 831,
    54799, 128008, 176318, 27393, 118363, 43997, 83748, 46517, 105912, 92566, 118424, 43939,
    111897, 100744, 48076, 79149, 134356, 235506, 64744, 84960, 69253, 176494, 140026, 27723,
    34127, 48242, 113670, 256382, 111227, 69595, 19727, 48385, 31257, 109111, 205999, 165277,
    43961, 24619, 48091, 135276, 69082, 100983, 135004, 154607, 164624, 280914, 231011, 220476,
    24746, 1746, 142535, 30970, 44596, 58192, 44669, 144499, 187735, 181637, 24966, 84986, 181088,
    125825, 25063, 87428, 66250, 87522, 200411, 37976, 55513, 136341, 135772, 79269, 142547,
    44170, 184086, 220521, 209917, 49633, 58660, 3508, 281675, 50475, 127920, 244562, 101816,
    31730, 69923, 58270, 57273, 46658, 86448, 167969, 157033, 209979, 220451, 93227, 25661, 70901,
    88889, 1232, 181059, 192637, 76295, 131856, 27913, 177405, 77263, 55294, 142824, 77494, 49881,
    176825, 204608, 9625, 254457, 204324, 149622, 129216, 37187, 12226, 57961, 50365, 56420,
    12266, 177057, 84852, 156379, 10307, 162064, 20763, 31936, 72529, 21791, 136038, 267291,
    21815, 131687, 246633, 90149, 57117, 145830, 11449, 29919, 114707, 119192, 210689, 184454,
    226038, 70131, 220549, 216658, 180666, 109830, 22150, 135593, 129293, 25622, 38050, 132043,
    93173, 11775, 145583, 204432, 35739, 191045, 38129, 287300, 155701, 220694, 177747, 227271,
    204858, 201498, 289826, 180725, 290175, 222621, 220800, 281714, 141148, 73034, 152746, 91307,
    172802, 22785, 121211, 134138, 193007, 170951, 103487, 111751, 123969, 60857, 143218, 224405,
    121644, 137943, 153267, 138005, 185913, 141301, 249464, 226292, 263096, 241723, 211808,
    109305, 228732, 286086, 255220, 228030, 32430, 175780, 120769, 158903, 138615, 228776, 198042,
    246334, 226977]
private theorem eq42 : m36 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [63810, 63829, 7324, 24025, 209, 27159, 41211, 35476, 180271, 7294, 78788, 112801, 134888,
    35405, 100512, 200126, 31342, 29642, 154515, 28076, 181279, 216040, 64028, 105939, 43678,
    25053, 30534, 72084, 94705, 139949, 100530, 142111, 1958, 113724, 88374, 54505, 120431, 20308,
    43701, 53985, 24053, 8420, 1981, 27697, 1118, 113489, 43137, 54512, 7783, 592, 9895, 126717,
    230861, 69901, 168608, 56465, 100871, 64883, 34421, 73591, 106145, 43908, 19290, 221993,
    155491, 1560, 128939, 220361, 74429, 188808, 49022, 49049, 50688, 152065, 169433, 200819,
    86357, 42583, 133188, 140358, 74236, 71308, 94983, 78556, 195039, 192889, 4496, 137389, 81064,
    277439, 224486, 121272]
private theorem eq43 : m42 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [63829, 68770, 76762, 35476, 259, 180271, 85781, 41321, 7294, 46818, 100575, 78788, 188543,
    35921, 35405, 31342, 35945, 29732, 43678, 30299, 25053, 142111, 105939, 33862, 1958, 72084,
    88374, 101005, 100530, 225936, 181279, 19061, 8956, 113724, 194389, 54505, 54512, 7783,
    120431, 216040, 20308, 27292, 24053, 106124, 54362, 88085, 113690, 9895, 269104, 220264,
    87547, 188808, 65657, 223533, 56465, 53985, 8420, 73591, 106145, 19290, 155491, 211009,
    128939, 136327, 151872, 188739, 74429, 136389, 49022, 49049, 164380, 230861, 119133, 101491,
    55725, 3296, 57867, 50688, 133985, 37156, 152065, 169433, 95141, 231042, 86357, 50804, 94918,
    72633, 169872, 42930, 108381, 35745, 66179, 115325, 38252, 234066, 162317, 45009, 287341,
    81064, 176100, 242516, 191352, 226822, 51582, 224486, 121272]
private theorem eq44 : m42 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [23933, 188514, 41211, 42381, 193269, 41321, 259, 35906, 85781, 205342, 35476, 7476, 142111,
    100498, 174897, 35921, 31342, 100575, 24053, 142333, 18696, 200126, 222098, 68880, 94319,
    87308, 209816, 105939, 64377, 29732, 33862, 1958, 106208, 71573, 101005, 7783, 120431, 252512,
    20308, 181662, 269104, 87547, 9456, 27292, 88877, 19061, 69200, 65418, 20266, 106124, 8956,
    1118, 30534, 76770, 54588, 45499, 94705, 113690, 189854, 173102, 55410, 188808, 98988, 94918,
    25399, 20938, 57144, 53985, 100885, 36447, 43908, 211009, 2105, 218868, 49022, 214411, 164382,
    230851, 101491, 55725, 37635, 37156, 156956, 152079, 193688, 200827, 168602, 86357, 50804,
    86424, 42583, 37323, 72633, 227111, 11439, 92790, 3769, 129442, 169872, 74238, 72273, 42930,
    11673, 171562, 4394, 231237, 38252, 227231, 162317, 176100, 240107, 252977, 137654, 15002,
    224486, 283371, 229636, 138418, 104708, 16708]
private theorem eq45 : m42 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63801, 188514, 209, 27159, 42381, 41321, 27215, 41211, 76762, 180216, 43678, 35906, 205342,
    134888, 100575, 78788, 94679, 193269, 112801, 18696, 154515, 222098, 64377, 200126, 127500,
    20308, 27292, 106208, 34421, 71720, 160866, 120431, 54732, 190461, 592, 120480, 29732, 1359,
    94705, 43137, 203728, 181662, 118508, 156384, 98988, 227111, 25399, 74236, 64597, 71641,
    88877, 8420, 64883, 106124, 8956, 113690, 55410, 175004, 149390, 83977, 136389, 230851,
    101506, 151504, 69901, 161672, 50348, 200827, 12453, 129442, 136167, 12611, 140358, 71308,
    94983, 192889, 91142, 141057, 257522, 137654, 126229, 175999, 141313, 185938, 185989, 285636,
    240421, 61957, 198031, 242950, 16708]
private theorem eq46 : m42 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [23933, 81, 47270, 188514, 42381, 209, 142111, 205342, 134861, 143, 73522, 41211, 35906, 204256,
    176248, 85781, 18696, 68880, 41321, 193269, 27223, 154497, 7476, 43634, 64079, 71524, 127059,
    43997, 45804, 94679, 218919, 118363, 27292, 33862, 53982, 727, 29732, 65418, 19727, 222098,
    70749, 252512, 100575, 64377, 92566, 54829, 142157, 200126, 176318, 27393, 109461, 135004,
    85148, 76790, 8504, 94319, 216542, 134356, 54084, 113690, 106208, 1384, 43939, 135043, 189854,
    20308, 114168, 53985, 34127, 20266, 54485, 100885, 135276, 1359, 101005, 55026, 165277,
    280914, 43961, 54007, 106124, 84960, 71573, 30534, 192637, 109874, 76770, 94705, 113670,
    120431, 203728, 1506, 87520, 55410, 27934, 149390, 214411, 2370, 100871, 88877, 106312, 24551,
    19544, 24619, 43908, 46845, 176455, 76295, 136327, 200411, 135738, 9456, 109606, 135772,
    142824, 108572, 101506, 161672, 73703, 49633, 25346, 50475, 101816, 31730, 69923, 33716,
    187735, 37508, 11635, 109830, 72273, 42930, 37589, 204432, 58817, 64744, 8956, 84986, 125825,
    8723, 198864, 200479, 164624, 235453, 2105, 111688, 27913, 133825, 9980, 77263, 49795, 174880,
    181308, 200563, 37156, 152079, 57961, 193688, 247394, 200827, 162064, 3457, 10351, 58660,
    184532, 136837, 21815, 42583, 132000, 90149, 57117, 21904, 227111, 11439, 145830, 21922,
    11441, 200870, 114483, 219832, 44669, 46662, 102493, 12611, 155353, 184454, 58373, 157033,
    216658, 26961, 58755, 2940, 135593, 38050, 34758, 65356, 132043, 57527, 193742, 133864, 97203,
    171562, 4394, 170334, 59334, 146194, 288352, 227271, 22407, 166809, 204858, 201487, 201498,
    180725, 185041, 97648, 288245, 141057, 123401, 252977, 115581, 257522, 137654, 185286, 152746,
    91307, 22785, 193007, 267234, 170951, 51538, 15002, 208041, 143246, 60998, 245099, 224405,
    255124, 218711, 217455, 175999, 249464, 215865, 226292, 213375, 283371, 73300, 242932, 211808,
    231113, 82470, 275773, 32430, 175780, 40218, 242950, 258597, 16708, 257908, 246334, 226977,
    229302]
private theorem eq47 : m36 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [63801, 43029, 27173, 32780, 26174, 23862, 27159, 27215, 78745, 30823, 76762, 190404, 131410,
    108090, 43087, 112801, 88753, 73637, 120480, 41279, 160866, 18971, 111227, 176494, 33520,
    54732, 46517, 592, 142547, 64227, 71641, 64883, 181088, 1232, 69082, 7883, 154607, 131856,
    55513, 77494, 200937, 55725, 37187, 69901, 50365, 12266, 200886, 70131, 89734, 129293, 94983,
    276435, 111751, 175962, 138005, 185913, 141313, 263096, 285636, 239291, 228776, 198042, 71434]
private theorem eq48 : m47 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [18335, 27173, 68774, 7294, 68902, 203, 259, 78745, 26227, 100498, 142333, 108090, 27416,
    105913, 35476, 74676, 30297, 36376, 31342, 120480, 128008, 85656, 35895, 43087, 83949, 111227,
    70901, 79149, 54588, 218868, 142535, 142547, 37635, 57144, 11673, 46919, 69200, 181088,
    109129, 69082, 87308, 24185, 73603, 209816, 31520, 223392, 65102, 269104, 109181, 101491,
    9625, 55725, 86357, 80511, 94918, 72633, 144499, 3769, 226640, 70131, 155552, 22150, 129293,
    93173, 59285, 121211, 185913, 220107, 179057, 104708, 228776, 198042, 254558]
private theorem eq49 : m47 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 20 24 m49 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [63801, 181188, 18335, 23874, 63844, 23862, 32780, 74837, 26174, 68774, 142333, 78745, 47282,
    120480, 64227, 176494, 940, 54588, 225930, 111227, 212368, 181044, 33520, 169748, 109181,
    101491, 200937, 21425, 55725, 127820, 57144, 114643, 89641, 11549, 127621, 200886, 70131,
    89734, 155552, 6873, 35768]
private theorem eq50 : m47 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [63801, 43029, 63844, 32780, 26174, 23862, 27215, 27159, 76762, 74837, 30823, 35430, 131410,
    85656, 43087, 7294, 47282, 27242, 41279, 88753, 200170, 160866, 18971, 105913, 54732, 121793,
    120480, 64227, 940, 33520, 109181, 31002, 192577, 1374, 43970, 7883, 100744, 223392, 149349,
    26620, 169748, 200937, 200789, 50365, 12266, 57144, 114643, 89641, 200886, 89734, 155552,
    129293, 94983, 276435, 123361, 279872, 263096, 239291, 198042, 35768]
private theorem eq51 : m47 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [63801, 43029, 26174, 23862, 27173, 81, 7324, 32780, 27159, 188514, 209, 27215, 204256, 180216,
    205342, 27223, 30823, 7633, 43678, 43590, 64377, 112801, 43087, 53982, 100861, 73522, 193269,
    131410, 161285, 120480, 88753, 64227, 222098, 118363, 33862, 27697, 100930, 139931, 200126,
    27393, 143, 127059, 160866, 94679, 100744, 189854, 592, 100575, 34421, 48006, 33297, 18971,
    135047, 144254, 180523, 132949, 54485, 24559, 84960, 84986, 180336, 33520, 956, 1322, 71720,
    76790, 227071, 154607, 156362, 27934, 44669, 71641, 64399, 100871, 1232, 1359, 154515, 79342,
    20308, 87520, 184024, 163761, 280914, 128962, 216678, 149390, 2354, 142547, 98988, 50348,
    72744, 200886, 226038, 74236, 222122, 88877, 64883, 168490, 34048, 30534, 135276, 19164,
    43908, 120431, 203728, 223125, 192739, 151067, 181662, 36868, 114187, 235453, 1610, 175004,
    131887, 136341, 169588, 135772, 55964, 65577, 36916, 214411, 181304, 200937, 215513, 57961,
    152324, 50365, 12266, 12453, 211463, 260969, 211931, 229759, 183437, 12611, 177231, 89734,
    216658, 26961, 109830, 58755, 129293, 3877, 10589, 209979, 66152, 145583, 106494, 101893,
    37589, 193742, 204432, 93227, 94983, 31002, 269542, 276435, 59448, 229931, 201452, 166809,
    72940, 137279, 141057, 223212, 271396, 257522, 152746, 91299, 111751, 290764, 270738, 153230,
    196600, 221208, 175999, 141313, 185938, 263096, 61957, 239291, 196878, 175780, 202701, 104710,
    228776, 71434]
private theorem eq52 : m36 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [32795, 47270, 121793, 78657, 78745, 48076, 26408, 78788, 319, 134888, 183709, 140026, 190404,
    190461, 83695, 18815, 64725, 43971, 43997, 118424, 139823, 131816, 254237, 126717, 209917,
    66946, 35405, 181637, 48242, 43137, 46860, 79581, 164624, 131856, 151504, 12255, 136602,
    200991, 66023, 86099, 251296, 97648, 115637, 185741, 130610, 185989]
private theorem eq53 : m52 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [47270, 64079, 78745, 134861, 190404, 48076, 134888, 43997, 27292, 29732, 113690, 190461, 41279,
    92566, 43971, 8723, 48242, 118424, 254237, 126717, 209917, 181637, 1981, 20258, 181088, 69082,
    43939, 216542, 79581, 9883, 131856, 3080, 55294, 142824, 77494, 151504, 193688, 200827,
    200991, 184454, 86099, 171562, 97648, 115581, 287016, 224405, 185913, 185989, 263182, 16737]
private theorem eq54 : m52 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [63844, 134861, 176248, 43634, 64079, 85656, 74837, 134888, 43997, 727, 47282, 192577, 83695,
    29732, 7883, 41321, 41279, 43971, 8723, 55026, 83976, 181637, 92566, 20258, 118424, 43939,
    216542, 135065, 9883, 131856, 98752, 145270, 109181, 193688, 200827, 114643, 142699, 200991,
    195781, 184454, 136640, 155552, 171562, 97648, 123401, 115581, 185286, 224405]
private theorem eq55 : m52 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [63844, 32795, 63900, 85548, 26408, 192577, 319, 132826, 83695, 41279, 7883, 47282, 121793,
    134888, 43971, 139823, 135065, 126717, 83976, 35405, 190404, 34040, 20258, 8723, 1261, 216542,
    79581, 9883, 131856, 10723, 109181, 151504, 193688, 197663, 12255, 195781, 136640, 66023,
    86099, 65328, 171562, 175123, 123401, 115581, 115637, 185741, 287016, 185913]
private theorem eq56 : m52 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,4,3) (1,0,1) R07.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,4,1) (1,0,1) R07.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,2,-1) (1,0,1) R07.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done17 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 23 dirs19 dirs23 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 19 23 dirs19 dirs23 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo5.R07.PosY
