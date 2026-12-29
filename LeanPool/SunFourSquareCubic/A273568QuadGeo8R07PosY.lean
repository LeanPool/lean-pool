/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R07Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R07.PosY
/-- Packed bitset 0 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask0 : Nat := sunMask% [
  "f8f989dfa989fceccff8ac89c8ba99ffffffefaaabf8ff89eaababccef9bcffa89fffffff8f8f9e8f889ef",
  "bfffefaca9dfa8f9c8a88fffffffcaaf89c8a889dffdddcaacaffffffffefefffaffffeefeffebfafbfffb",
  "fbffffffeffafffafafbeafbfbeefffbfffbfbfffffffbfafbeafafbeaffffeffefbfafafbeafafbeafffb",
  "g12/eefeffeafafbfffffff8a88bfaabaffeeeeff9a88ff9b9f9ffffffffa989f8aa89faafabfffffffafe",
  "89fffffff8f8fdfffffffaafafffaca9f8a8fff8a88ff8f8f9fffffff8a889ffeccdfbb9b9g13/ceffdeee",
  "effe8a8f9cceffdffffffcfa8f9f9b9f9eaaafbeeaffbcafaffffffffc8fffdf9f9f9efefffefacf9d8acf",
  "9c8a8fbefecfdcfaff9c8a9f9ccecffcaa8fffffffffcf889d8ad8ffcefcffcfccdd8a899ffffffdfaca9f",
  "8a889eafafbccaf8bc8fa9dffffffc8f8f9eafaafeaafafefaee9faaafbc8afffeca8f9caff89c8a889ccf",
  "ccdceecedfffffffcb8f9d8a989ccefcfe8a88dc8a899ffffffcfaf89f9a889eaaaebecaf8beafbaffffff",
  "fc8f8f9e8e8dbeaafafffbdbdfcecfdc8a8cbe8a8f9caaf89d8a889edeccdg13/8fa8bf9fb8bfcfeffeafa",
  "abf9fb9bffffffcffacffffafbeafaafffffffcffa8bffffffeafafbf9ffdg10/eabd8fafbc8faaff8fafb",
  "faff8ff8fa8fcffecfcafaebfffffff8e989d9b9f9fffffffeedfffaabbbffffffdfa9cbf8a98ffaababff",
  "fffff8fb89fffffffafbfbfcedcdfaafafffafa9d8a9f9dfa98bffffffdaff89d8f999dffdddfae9a9ffff",
  "fffbbfbbfabbabfeefefeaababeeg17/aababeeebabeeafabefffabfffffffbfbfbefebafeaffffffffbbf",
  "aabffeaababeaabfbffffffeaababeeefefeaababfffffffcaf89ddbb99dceefffcaaf9g12/dfaac9fcaa8",
  "9feaafbdcaf8bdcfe89ffffffdcfef9fffbcdffffffffbfb9dcaff9dcaafffeaafbdeaf89dcaa89fceecdf",
  "eaaabfffffff8e9fbd8e9ffddfddfece989eaeabbffffffcfe889f8e889eaeeebffffffccfecdffffffeaf",
  "afbe8e889eaefafeffca9d8e8f9ffffffe8e8f9caef89eaeeabcdedcdcbe8effffffffeeffffaababfeefe",
  "ffaababffabbbffffffffbbbbfbabaffaababfeafabfafbabfffffffbfffbfaebabfeafafffafabfaabfbf",
  "aababfeabfbfaeffbfaababfeefeffaabbbfffffffbfbbbfafbabeefeefeafaabeeffbbg13/afaabeafaaf",
  "eeg17/afbfbeafeabeaffafeffefbg12/eafafbfaffabebfaabeefeefeafaabfffffff8f88bdcad89fffff",
  "ff8a889d8a89fffffffdfa889f8a889faaaabffffffd8fb89ffffffd8f8fdf8eaf9feffefffaca9d8a8f9d",
  "8f8fbfca8f9daff89f8b889dcfccddbb9bffffffff8a88bdcedcfcceedfe8f88bg12/cfaffbf8ac8beaaea",
  "bffefabc8fa8bffffffd9f9fbeae88beaafafffacebdcecffe8a88be8a8fbcaaffbcfa88bccefcfcaa8aff",
  "ffffffeeaabfeebabeeeeffeeeaabeeeabbffffffeffaabfeeabbfeeaabeeefafeefabbffffffeefafbfff",
  "fffeeefefeffeabffeafbffffffeeeefbfffffffeeaafeeeeefeeebabfffffff8a889dda989ceeccfe9a88",
  "9c8a899ffffffefaaaff9bff9eabeafeebfabg12/c8f8f9f9f999eaafafefaea9d8aff9fefccfeaa8f9cba",
  "f8ff9a889fceccdcaa8ebfffffff9aa99d9bf99effefff9e999cdecddffffffdfa8f9fbbebbebaebbfdafb",
  "bcdfeddffffffc9f8fbffffffebafbfeffcb9ffeeffe9a99be9a9f9cbff99cda899edecfdcbbab9fffffff",
  "fb98ddca9a9ececcff8a88bc8a8b9ffffffcfeccdf8a889ebaaabccbf8bccfa89ffffffc8f8f9e8e899eaa",
  "fafefaff9d8a9fbcfa88bf8e8f9caff89c8a889feeeefcba8abfffffff8aff9f8afafffffffeaaf89e8af9",
  "9ffffffefaf89f8af89eaafafefeffbe8ff89fffffff9fff9e8ff89efafafefefedfceffde8af8be8effbe",
  "aaf89e8af89eeffeg14/ceceddcb9afccecffffffffeaaabbffffffcfa8adf8aca9ebaabbccffabcffba9f",
  "fffffc8fff9fffffffbbfbfefaca9dfa9f9d9f9fbe8aaf9caafa9f8a8fdeeeeefcfaca9g14/afabffffeff",
  "faaabffbffbg14/aaabffeaafffafabffffabg11/bfffabbffafafffeeabffaafbffbaabffabfbffafabff",
  "aaabffeeefffeafbg12/d8b989effdefe8b989f8b999ffffffdfbb89f9b98deabbbbccbf8bc9ff8bffffff",
  "c8f9f9e8f989eabfafefbfa9d8b9f9ccfdcff9b9f9eaffabcab98fccfdcdcbb9f9fffffff8f88bfeffffcc",
  "fccfe8f88bg15/88bfff88beafaabffffffc8fa8bffffffc8f8fbf8f88bfbffbffffeabf8f9fbc8f9abf9f",
  "9ffcaff8bccff8bccfecfcaf8ebffffffffa8f9fca989ffffffefac89fca89fffffffefa889fca889eeaaa",
  "becefcffdfbb9fffffffcf8f9ecffc9eeefefefaca9fca8f9fdb9fbeeaafbffbf99ecaa89fffffffea8a9f",
  "ffffff8fc89dfbb89ccfccff9b999c8b899ffffffcff889f8bc89eabaabcdbf8bc8fa89ffffffeafafbfff",
  "a89fabfafeffcfdd8b8f9c8b8cbffb8fdcabf89ccfa9bffffffeabbebfffffffaaaa9fae9a9ceecefeafae",
  "9ceecfdffffffffaafbfbb9f9eaaafbceafabg12/caf8f9fbf9bfefafafffbdb9faa8f9fffffffab9f9eaa",
  "fabcfa8a9dfecedg13/8a8dfd8e99fdcecdfffffffd9a89fffffffdfe9dffaac9fffaabfddbf9fd8faffff",
  "ffffdff8fff8f89ffaafbfffacffdcecffdab89ff9bbffdfaf9fdaa89fdcefdfdaabbffffffff8ada9d8ad",
  "89cceccffffffffaaebbffffffcfeccfffffffeaaeabfcafcbf8fe89ffffffc8fcf9e8ef8deaafafefacb9",
  "dfacf9d8bcfbfffffffaafc9c8ac89feeeffebaca9fffffff8aafdd9ab8bffffffeaba89g12/cfaa89f8aa",
  "8deaaaafcfbf8bf9fb99ffffffcafef9f9fb9deabfaffffea9f8aafbc9fa8bf9bff9eeffabccfecdeefeef",
  "eafaabffffff"]

/-- Packed bitset 1 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask1 : Nat := sunMask% [
  "f8f889dfa989fceccfe8a889c8a899ffffffefaaabf8ff89eaaaabccaf8bcffa89fffffff8f8f9e8e889ef",
  "afffefaca9dfa8f9c8a88bffffffcaaf89c8a889ddfdddcaa8affffffffefefffafbffeefeffeafafbfbfb",
  "fbffffffeffafbfafafbeafafbeefffbfbfbfbffffffeafafbeafafbeaffffeffefbfafafbeafafbeafffb",
  "eeg10/eefeffeafafbfffffff8a889faabaffeeeeff8a88ff9b9f9ffffffffa889f8a889faafabfffffff8",
  "fa89fffffff8f8f9fffffffaafafffaca9f8a8fff8a88ff8f8f9fffffff8a889ffeccdfbb9b9g12/dcedfd",
  "eeeeffe8a8f9cceffdffffffcfa8f9f9b9f9eaaafbeeaffbc8faffffffffc8fff9f9f9f9eeefffefacf9d8",
  "a8f9c8a8fbefecfdcfaff9c8a8f9ccecfdcaa8fffffffff8f889d8a989fcefcfececcdc8a899ffffffcfa8",
  "89f8a889eafafbccaf8bc8fa89ffffffc8f8f9eaeaabeaafafefaca9faaafbc8affbe8a8f9caff89c8a889",
  "cceccdceecedfffffff8a8f9d8a989ccefcfe8a889c8a899ffffffcfaf89f8a889eaaaabccaf8beafaafff",
  "ffffc8f8f9e8e889eaafafffbdb9dcecfdc8a88be8a8f9caaf89c8a889cceccdg13/8fa8bd8fb8bfcfeffe",
  "afaabd9fb9bffffffcffa8ffffafbeafaabffffffcffa8bffffffeafafbf9ff9fffffffeffeabd8fafbc8f",
  "a8fe8fafbfaff8bf8fa8bcffecfcafaabfffffff8a989d9b9f9fffffffcedfffaabbbffffffdfa989f8a98",
  "ffaababffffffd8fb89fffffffafbfbfcedcdfaafafffafa9d8a9f9dfa98bffffffdaff89d8f989ddfdddd",
  "aa9a9fffffffbbfbbfaababeeefefeaababeeeg16/aababeaababeeafabeffbabfffffffbfbfbefebafeaf",
  "fffffffbbfaabfbeaababeaabfbffffffeaababeeefefeaababfffffffcaf89ddbb99dceefffcaaf9g12/d",
  "faa89fcaa89feaafbdcaf8bdcfa89ffffffdcfaf9ffea89ffffffffbfb9dcaff9dcaafffeaafbdeaf89dca",
  "a89dceecdfeaaabfffffff8e8f9d8e9ffddfddfe8e889eaeabbffffffcfe889f8e889eaeaabffffffccfec",
  "dffffffeafafbe8e889eaefafeffca9d8e8f9ffffffe8e8f9caef89eaeaabcceccdcae8affffffffeeffff",
  "aababfeefeffaababffabbbffffffffbbbbfaabaffaababfeafabfafbabfffffffafffbfaebabfaafafffa",
  "fabfaabfbfaababfaabfbfaaffbfaababfeefeffaababfffffffbfbbbfafbabeefeefeafaabeaffbbg13/a",
  "faabeafaafeeg16/eafafbeafaabeaffafeffefbg12/eafafbeaffabeafaabeefeefeafaabfffffff8f889",
  "d8a989fffffff8a889d8a89fffffffdfa889f8a889faaaabffffffd8fa89ffffffd8f8f9f8e8f9feffefff",
  "aca9d8a8f9d8f8fbf8a8f9daff89d8a889dcfccddbb9bffffffff8a88bdcedcfcceccfe8f88bg12/cfaffb",
  "f8a88beaaaabeeafabc8fa8bffffffd9f9fbe8e88beaafafefacabdcecffc8a88be8a8fbcaaffbcfa88bcc",
  "efcfcaa8affffffffeeaabfeebabeeeeefeeeaabeeeabbffffffefeaabfeeaabeeeaabeeefabeefaabffff",
  "ffeefafbffffffeeefefeffeabfeeafbffffffeeeafbffffffeeeaabeeeeefeeeaabfffffff8a889d8a989",
  "cceccfe8a889c8a899ffffffefaaaff9bff9eaaaabeeafabg12/c8f8f9f9f999eaafafefaca9d8aff9fcec",
  "cfe8a8f9caaf8ff8a889fceccdcaa8a9fffffff9a899d9bf99efeeffe9a899cdecddffffffcfa8f9fbaabb",
  "ebaabbfdaf9bcdfeddffffffc9f8f9ffffffebafbfeffcb9ffeeffc9a89be9a8f9cbff99c9a899cdecddcb",
  "a8b9ffffffffa889d8a989cceccfe8a889c8a899ffffffcfeccdf8a889eaaaabccaf8bc8fa89ffffffc8f8",
  "f9e8e889eaafafefaff9d8a8f9cfa88be8a8f9caff89c8a889eeeeefcaa8a9fffffff8aff9f8af8fffffff",
  "e8af89e8af99ffffffefaf89f8af89eaafafefaffbe8ff89fffffff9fff9e8ef89efafafefefedfceffde8",
  "af8be8aff9eaaf89e8af89eeffeg14/cecedd8a9afccecffffffffeaaabbffffffcfa8a9f8a8a9eaaaabcc",
  "ffabcffaa9ffffffc8fff9fffffffbbfbfefaca9dfa8f9d9f9bbe8a8f9caafa9c8a8f9eeeeefcfa8a9g14/",
  "afabffefefffaaabffbffbg14/aaabffaaabffafabffffabg11/bffeaabffafafffaeabffaafbffaaabffa",
  "afbffafabffaaabffeeefffaafbg12/d8b989cffdcfe8b989f8b999ffffffcfb989f8b989eabbabccbf8bc",
  "8fb89ffffffc8f9f9e8f989eabfafefbda9d8b9f9ccfdcff9b9f9eabfabc8b98fccfdcdcab9f9fffffff8f",
  "88bfeffefccfccfe8f88bg15/88bfff88beafaabffffffc8fa8bffffffc8f8fbe8f88bfbffbfeffcabd8f8",
  "fbc8f88bf9f9ffcaff8bc8ff8bccfccfcaf8abffffffffa8f9fca989ffffffefa889eca89fffffffefa889",
  "fca889eeaaabecefcffdfb99ffffffecf8f9ecef89eeefefefaca9fca8f9fdb9fbeeaafbffbf99eca889ff",
  "ffffeea8a9fffffff8b889dfb989ccfccff9b999c8b899ffffffcfb889f8b889eabaabccbf8bc8fa89ffff",
  "ffeafafbeff889eabfafeffcedd8b8f9c8b88befb8f9cabf89c8b889ffffffeabaabfffffffaa8a9daa9a9",
  "ceecefeaf8a9ceecfdffffffefaafbfbb9f9eaaafbceafabg12/caf8f9fbf9bfefafafffbdb9daa8f9ffff",
  "ffeaa8f9caafa9cfa8a9ceecedg13/8a89fd8a99fdcecdfffffffd8a89fffffffdfa89ff8a89fffaabfddb",
  "f9fd8faffffffffdff8fff8f89ffaafbfffacffdcecffd8a89ff9b9ffdfaf9fd8a89fdcefdfdaa8bffffff",
  "ff8ac89d8ad89cceccfffffffeaaebbffffffcfeccdffffffeaaeabfcaf8bf8fe89ffffffc8fcf9e8ec89e",
  "aafafefaca9dfacf9c8acfbfffffffaaf89c8ac89eeeeefcaaca9fffffff8aaf9d8ab89ffffffe8aa89g12",
  "/cfaa89f8aa89eaaaabcfaf8bd9fb99ffffffc8faf9f9fb99eaafafeffea9d8aaf9c8fa8bf9bbf9eaffabc",
  "ceecdeefeefeafaabffffff"]

/-- Packed bitset 2 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask2 : Nat := sunMask% [
  "faffabffebeffffeeffeeeeffbbabbfffffffffaabg13/eeffffffbebg13/afaafffbg14/bfafbg10/bfbb",
  "fffaabfffffffbffbg14/affffefffffeffeg14/effag23/bg14/eafaffeag11/bfbfffbffffeg23/eag11",
  "/cfdcffeefffffffeffdffdffdfdg11/dcdfdeffdg37/eefeg10/dfffcfdfffcfffdfffffffcfdcdffffff",
  "fffdfdg13/cefffeffeffeffcfdfdfffdffffffcff8f9fdfdfdffffffeeefffeffag15/bfbffeg12/9bff9",
  "c8fcfbfffeffcfafffc8fff9ffffffcafdg12/bg77/bg14/bbffbfbg11/bffbbfbffbbg19/db9f9g13/dfd",
  "ddd9b999g10/99fdfdfffffffffdffdffffbg11/dfffbfbfffbbfbffffffffdfdfdd9f9fbf9f9f9dbff9fd",
  "9fb99g25/9fffbfffeffeefeeffbfbbbffffffcffacg19/effacbg13/bg17/bfbfbc8fefff8fafbfeffcff",
  "8fa8fffffffdaffebfffffffcefcff9f9g10/effffbfffbffffffdffbcbfcfdcg16/bfbg20/efeg25/daff",
  "cbg13/afffbg15/befffffeg26/eefffffffffeeefefefffeg13/efefeg14/bg11/bfbffffffffeafbefff",
  "ffffebg14/ddfffbg30/d9ffffddg10/dfffffdbg15/bg19/bg11/bffbf99fffb9dg10/bffffffffafffbf",
  "8eg15/ebefbbffffffeg23/ecffcg13/eaefafeaeg10/9fff9ffffffe8fff9efefcdeaffabg25/bfbfbfff",
  "fefffefeg16/bbbffefeffffffffeefeg20/aebag14/bbbfbfffbfffffbfbffeffbfffbfbfffffffaffbbf",
  "ffffffbfbfbfaffffeffeefeefeffeg18/efeefffffffeeg22/eafeafeaffag20/afffbfffffbeffefffff",
  "ffffaffabfffffffafabbfcedebfffffffeecedfba8bg10/8a9fceceg32/aeafffeffeffffffff9b9f9fff",
  "8fbfcfcf9ffffabfffaa9fffffffbfdbffffffffcaf8bfeefefcdfefffdfccg13/cffffbfcecg14/eefaeb",
  "ffffffdffdfffeeeffebafbg10/dffe8f8fbeafafbceefffeff88bffffffcafdeffffffffeefefffffffef",
  "ffffeeefefefefbbffffffefffebfeg12/efeg25/eeefeg19/eeg14/efffffffeeffabfffffff9bd99ffff",
  "fffffddffffffffbbbbbfffffffffbbffffffdg27/dfffffffffbffbffffffff9bff9fffdfffbfbfbfbbf9",
  "ffdfdfdfffffffbfdfffffffff9aa9g10/efffdeddfcdecdfffffffdffffffffefffffffffdefffcdfedff",
  "fffffdffdffffffffebg19/bfff9f9ffcbff9fefffbfffffffebffbfffffffffb98dfeebebfffccffeeceg",
  "20/efccdg13/efacbfffffffffdfffaeabffaafbffffffffbbbfbfffffbfafafdfeffcdfefccg10/dabfff",
  "ffffdfffdg12/efffcdf9ff99g10/89fdffcdffffffeffffffdffdg13/ebffafefffag13/edfffbe9fffbf",
  "ffffff9ff9bg19/ceceffdffffcdfcffffffffebafbfffffffeffaaffdecefffffffeeffefeffbefffffff",
  "dg12/bbfbg13/d9fdffecfeffcfafaffaf8ffffffffcffdag15/efebg32/efeg17/eg16/abfffefag10/bf",
  "bfffffbfffbfbffefabfffbfbg11/bg13/ef9ebefffffecfdcdg12/dffbc9fdffcdffffffccffcfcdffcbg",
  "13/efbbffebfafffffffffbbfbccfdfffffffffeffabg12/cffdf9fffffff8f8fbffffffcdfccfecfecg17",
  "/dffffccg13/ccfacbffffffdffdfffeffeffbffbffffffff9fffbcffdfff9f9ffcfff8beeffabfffffffa",
  "ffebffffffffeff9fcefdg11/ddg12/efff9ffcffddfffffffdffdffdfffbg35/bfdfffbeefffbffff9dec",
  "ffddg19/afeabfffbcbcdfccffdfddfddb99bffffffcff899fcfccfffffffddffffcdfaebg19/abfag13/d",
  "8f8fbfff8fdceffddeffabbg20/aebfffedeffffcffffffedffeg12/efffffdg29/dg10/afafffffffffbd",
  "fdfffffffffdffffeffffffcadg19/dbfdffdffdg13/ddbf9fffffffdffdfffffddfffffffddffdfddg10/",
  "dffdg21/dfdfffffdffffffffdfbf9fffffbfffffffdg12/dfdfdf9fdfbfdfdg39/dfffffdfffbffffffff",
  "fdfffbffbffbffbfffffffffbdf9d9fdfbg11/dd9fdb9fffffffbfdb9g13/9ebebffffffeefeedg12/effa",
  "abfceefdffffffcfffeg20/bfbbfeabfag14/9fafbf9fff9eeffefccfeedffffffeaffabffffff"]

/-- Packed bitset 3 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask3 : Nat := sunMask% [
  "fffffffffbfffffefffeefeg32/effffffffeg14/efeefffbg16/eg19/bg12/bg19/efffffeg17/effeg39",
  "/efeffeeg22/eg23/eeg13/deg20/dfdg11/dg46/eg16/efffffdg13/deg26/dg10/effcfffdg10/effag1",
  "4/eefffffffeg38/effffffffeffefag16/eg156/bbg22/bfbg11/bg64/bfffffbffffffffdg30/dg10/ee",
  "feefffffbfffffffdffaeg61/eefffffdfefffeffeffffaaffffffffeffeg16/9g26/dffbeg112/bg44/eg",
  "56/bg20/eg183/bg35/eg17/eg41/ag58/bbg70/bg11/bg23/bg15/efeg57/efeg41/efffffffffeffbg10",
  "/afffdfdg16/acg11/dg40/eeg27/dffffffffaffffaag32/dfffffffdg53/dg29/bfffffbg11/9g22/eg1",
  "5/eeffffefeg31/eg26/eeg21/eg15/eg34/dg59/dg47/dg35/effffffffeg38/eg20/eg20/bfffffbffeg",
  "17/eg13/bbg11/eefffeeeg40/eeg21/bg24/ag11/eeg11/ag25/efffeffdg14/bg13/effffffdg16/efff",
  "efeg17/effffffdg14/bg22/efffdffffcdfdg20/effeg15/eg16/dg35/edfeffefffbffffdffffffffeff",
  "fbg71/eg21/eg24/bffffefaffffbg29/9fffffffffdg19/bg20/ddg56/bg28/8ffffffffeffeffeffeg39",
  "/efeffffffffdffdfffeg29/dfbffefffbg14/eg50/bg77/bg28/eefffffffcdfceffdffffdfbfbfffffff",
  "cff8bg13/dfffffddg24/bg18/bfffffdg11/ag22/aefffffdfffffcg10/eg12/eg35/dg10/eg64/dg17/d",
  "bfbfffffffdffdg14/ddffffddg10/dffdg40/bfbg34/dfffffdg104/dffdg12/bg25/eeffeg17/ag13/cf",
  "ffeg55/eeffefdfffeg11/bfffffff"]

/-- Packed bitset 4 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask4 : Nat := sunMask% [
  "g13/dg12/bg27/ddffffdg18/dffffffbfffffffffdfffffddg10/dg19/bg21/eeffffeg35/eeg23/effff",
  "eg12/eg10/eg23/eeg11/eafefffffbffeffffffefeffdbg34/effeg21/afeffffffffdeffffeeffffcg41",
  "/dffffeeg11/deg27/eeeg22/dffffeg12/cefffefefffefefffffafffeg12/eag10/effefdffffffcffeg",
  "37/ccefeffdg10/efffffeeffbfefafeffffffffeg10/ecg10/cg11/eeeg11/bg23/bg83/bfffffffffdg2",
  "4/efffffdffbffeffffeeffefffffbg43/eg24/cffffccfffffcfffffeffeg13/eeffefffffffffefefdg1",
  "9/afbg35/eg15/efefffafffffffffdg17/dfffffdg15/bfffffffffbg10/eg40/efeg21/efefffeg12/ef",
  "fffeeefffffbfffffffffeg11/efag10/eeffffdfffffdfffffeeg34/dffeffcffeg17/eg14/ceg16/eefe",
  "g14/eefeg27/efeg41/efffffffefffffffefefefefefffffffffefffffffffeg11/eg15/efffffffffeg1",
  "3/efffeg34/eeg22/effbg14/effffffeffffeaffffeeg16/eag19/bfeeffffeeffefeg29/eeg22/eeffag",
  "25/eeg10/eg11/eeffaffffffffeffefddffbg13/ddafbg31/dg11/dffffffeefffffffefffffffdcefffd",
  "g11/deffag170/eefeg13/eeffffefefbg25/eeefeffeg10/eg13/efeg19/eeg22/eeffeg13/dfffffdg66",
  "/dg16/ddg16/dfbg173/bg17/eg65/bg23/eg23/eg27/eeffeffdg28/efeg21/ecffafefafeg13/ecefffe",
  "ceg34/effffddfffffcg10/eg29/ccffffdg11/cg23/dfffffddffffecffffdeg16/eg21/bg15/bg29/efe",
  "fffffeg17/bfffafefffffffffeg11/bfffffafag15/eg16/dffbg49/ddg17/dffbfffbg15/dg15/bg26/e",
  "g11/effeffeffeg38/effeg14/cffeg14/cffffdffffffdffffdfffag14/effeg85/ecg17/efffffdg12/b",
  "fbfeg24/effefffffffceffefffffffcfbfbg25/cfffefdeffeg17/efffbfeg13/dg12/ebfffcg33/bg11/",
  "efffeg59/afefffffffffeg11/bfffffffag26/effffffffbffeg12/bfbg32/eg24/ag11/effffeffffffb",
  "fffffbfbg14/eeg11/efffdfffffeg59/dfffffefefffeg17/dg17/cg13/eg11/efffffffbfffffffeeffe",
  "g31/cfffeg13/cffffffdffbg14/cefffcdfffffdfffffeffefcg15/bfffffff"]

/-- Packed bitset 5 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask5 : Nat := sunMask% [
  "g55/dg78/bg64/eg41/eg35/eg12/bg22/dbg34/eg24/eg10/dfffffeg47/dg17/deg28/eg54/efffffag1",
  "7/ag13/efdg71/efffffffefeg19/eg11/cg11/eg13/bg23/bg83/bfffffffffdg41/eeffefffffbg68/ef",
  "fffeeg14/eg31/dg19/ag53/efefffefffffffffdg17/dg132/effffffbg23/ag28/eg98/eg111/eg21/eg",
  "11/eg133/bg23/bg28/effffeg30/eg52/eg23/eeg35/dafbg31/dg19/efffffffefffffffddffffdg15/a",
  "g173/eg19/eg63/eg19/eg23/eg17/dg107/dfbg281/eg183/ddg52/dg35/dfffffdfffffefffffdg233/d",
  "dg40/dg15/bg26/eg59/eg17/eg22/dg11/dfffag103/eeg17/eg18/bfbfeg24/effeg21/bfbg53/efffff",
  "eg27/bg137/bg34/eg24/bfbg32/eg24/eg16/effffffbfffffbfbg14/eeg11/eg75/efeg21/dg17/cg13/",
  "eg106/dg46/"]

/-- Packed bitset 6 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask6 : Nat := sunMask% [
  "g86/bg47/bg21/eeffffeg60/effffeg23/eg23/eeg14/effffffffeg11/dbg34/effeg21/ag16/eg47/dg",
  "17/deg27/eeg23/dffffeg17/efffffefefffffag16/eag13/eg11/eg61/eg29/eg23/eg13/bg23/bg83/b",
  "fffffffffdg30/dfffffeffffeeffefffffbg73/eeg11/effeg14/eg12/efefdg19/eg59/eg111/eg29/eg",
  "17/efffffffbg21/eg93/eg35/eg89/eg19/eg23/eg145/bg23/bg21/efffffeeffffeg29/eeg22/eeg53/",
  "eg14/effdg17/dafbg51/eg209/eg15/eeffffffffbg57/eg21/eg23/eeg126/bg173/bg17/eg65/bg23/e",
  "g51/eeg34/eg23/eeffffeg17/eeg46/ddfffffcg40/eeg16/dg35/eg23/eg75/eg21/ag23/bfffffafag1",
  "5/eg69/ddg17/dg38/bg38/effeffeffeg38/effeg14/cffeg35/ag14/eg88/ecg38/bg29/efffffffceff",
  "efffffffdfbfbg25/dg27/efffbg28/ebfffdg49/eg59/eg23/bg59/bfbg87/bfbg27/eg69/dfffffefeff",
  "feg35/dg13/eg11/eg15/eeffeg31/cg24/dg35/effefdg23/"]

/-- Packed bitset 7 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask7 : Nat := sunMask% [
  "g60/dg18/dg54/bg88/eg53/eg12/afeg21/bg34/effeg21/eg16/eeg46/dg18/eg52/dffffeg17/efefff",
  "efefffffafffeg13/ag13/eg73/efffffefeg21/eg11/eg11/efeg11/bg23/bg83/bfffffffffdg41/eeff",
  "efffffbg73/eeg14/eg27/efffdg19/afbg51/efefffeg33/dg25/bg81/eg17/efefffffbfffffffffeg11",
  "/eg30/eg146/eg41/eg19/eg23/eg11/eg133/bg23/bg33/eg83/eg23/eeg16/dg19/afbg31/dg19/eg268",
  "/eg24/eg21/eg23/eeg408/eg23/eg95/eg17/eg45/ddg16/eg35/dg47/eg23/eg37/bg37/eg21/eg23/bf",
  "ffffafag15/eg16/dg52/ddg17/dg38/bg44/effeg38/effeg14/cg38/ag103/eg37/bfbfeg27/eg77/eg3",
  "7/eg49/eg59/eg23/bfffffffeg141/bfbg27/eg75/efeg39/cg13/eg88/dg64/"]

/-- Packed bitset 8 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask8 : Nat := sunMask% [
  "afa8fefb88fc8f88fd8b89fcafd8ff8b8dfcafaafe8baffc8ff8fc8f89fccb88fffb99fdg19/b88fcfffff",
  "f9b99fffbf8fccbaafd9b99ffffffff8bf8fcfbf8fc3f22ff2100ffa90fff3101ff2f62ff2101ff25a1fff",
  "fffff65f0ffa105ff2900ffa9a8g15/326fff140ffffffff3f11ff3f91fffffffff111ffffffff23f6fff3",
  "11ff6ff4f445f4f54df4ff4df4f6dff5ffffffff45f4f4f5fff455f4f455f5f4ffffffcdfcfcfffffff5f4",
  "f5f7fefefdfcfeffffff55f6f565f4f445f6f455f7ffffffff6ff6f647f4f43f20f00100f00900f8f108f0",
  "4f40ffffffff67a2f3898ff80ff0f01101f445fcf58989f8ffffff0300f1f322f2f90ff0ffffff0f00f023",
  "a2f22fa2f2g12/89f8f80331f02f2af2afaafa2f2afa273af22f6bff632ff227faf2232ffa27faf2232bf3",
  "23faf7ababfaffffffa32af3f36afff32af3ffffff232af623abf2232af2333bffffffff23faf62b3af26f",
  "64fcc744f4fffffff7c4f44f45ff6767f647c4f4474ff64ff4fc47c5fc4f44f5g12/4744f5f76ef6f755f5",
  "ffffff47f4f4e7c4f4f777f55757ffffffff47f4f44754f46f64f62540f4fdf8f86501f0ff40ff0501f045",
  "c5f4ffffff05f0f0272ff28d88f98d88f8ffffff4590f3f722f2f551f5ffffff0502ff2580f005f6f43773",
  "ffffffff05f0f0175ff16fe5fc0381fc0b81f94781f81ff1ff0789f827a3fa8ffff807f1f8ff81fc1391f9",
  "cba9f8ffffff23f1ffffa3faf381f9ffffff0381f8ffffff03a3f8f7g10/03f1f977ddfdff30f0f100f0ff",
  "fffff310f2ff60fff109f0f5a0f8f10ff1f5f8f0f105f0f100f1f988f8g15/afaf111fffffffff544f4f18",
  "1f0f12afff111fffffffff1f0f0f7f5f56fa0f4ffffff0902fc8900f40f40ffa999fc0582f4010ffc8ff8f",
  "c1151f50500ff9988fcfffffff100f5ff26fff110fcffffff0900fcf180f449f2f59111fffffffff1f0f4f",
  "fffffaf22ff8d88ffffffff8100ffaf76ff8101ff878g12/0ffa323ffa3a2ff8988ffffffffa32afff766f",
  "ff98fffffffff8300ffffffffc562ff911fffffffff89ffffc754ff2f21ff2101f0090ff80101f00f41ff1",
  "101f00581f0110ff00ffff00181ff0101f1f9c9ffffffff2101f9fffffff101f0ffffff0125ff3181f0092",
  "3f01f11ffffffff91f1f14311f0bff2f01546f01d4ff8154af11f42ff1543f09dcafc154ff055fef41f53f",
  "19542f1bfeafaffffff1542f1f772f2f5f2f0fffffff753ff3fc2f01562f01553fffffffffdfff817fff02",
  "ff2f267f6f62b23fa232af22f62ff2b23f22fa2faffffff27f2f26767f6232ef7abaag16/23f2g12/2326f",
  "223e3f62322f2333fffffffff23f2f22332f22fa1f40f41f00ff1f80f01f00f41ff1f01f82fa3f20f0ff0f",
  "ffbf2ffffff1f19f1g14/0ff1ff67f6ffc1f8ffffff6ff5f42fe3f35f67f4ff11ffffffff0ff1f00f11f8a",
  "faff8898ff899cff8898ffaafefff89fff8g12/8dfff8898ffa898ff9c98ff8ffffff89fff9fbaffff98ff",
  "ag12/a98ff889fff89f9fffffffff99ffffabdff82f20f0454ff40df0f88f98f84f44ff0781f00580ff25f",
  "ff2a7f6ff0501f0cd88f9afaefaffffff05fcf1f72af2f5f0f0ffffff05f0f02580f005a2f01511g14/071",
  "0f03f31f10110f08990f80110f0ff51ff11f1f08f90f0051ff005f0ff8f99f80918f1b999f9ffffff21f0f",
  "1f332f2f511f8ffffff0f12f0ffffff1132f0g12/01fff00330f02f20f589fcf90940f94900f12f62ff090",
  "1f98f88f989cff90df0f11901f1091ff1f999fdffffff0920f1fb22fff900f1ffffffab26f32990f12922f",
  "15d5dffffffff0ffcf10b11f16f6ffc074ffc0b4ffd8bdffc1f5fff236ffe17effc474ffc57ffff434ffc0",
  "34ffd8fcffdffffff03fffdff6ffff34ffcfffffffbcffcf3dffdf76ffcb3g10/07fffc5f5ffd6f26f0012",
  "4f00b24f80534f00f66ff8125f005aff081aff125fff0f125f04924f5g12/01f4fffffffff134ffffffff0",
  "9f4ff21a4f01577f31537ffffffff01f4fa6f74f4bfb9f9899ff889fff88988f88fc8ff9b99f9ffffff89c",
  "ffaaffaff8faffa898ff9a98bf8g13/baafaf9caf8g12/a988fcc9aff89999ffffffffabfafa8b98f82f73",
  "f23362ff2b72fa636af2af62ff2363f227e2ff237ffaa7f2f2abebfa2366ffabeafeffffff2f62f3f362fa",
  "f362f2fffffff362f2ffffff236ff33373ffffffff23f2f26f76f66f64f41984f40900f91100f00f41ff01",
  "01f127a2f2g12/0101ffffffffad88f8ffffff8901f1f322f2f100f0g12/2190f05122f05575ffffffff23",
  "f2f20310f02ff0f08988f88d00f88100f08fc0ff0f01f00588f2018ff005f8f10141f81120f1998ff8ffff",
  "ff110g10/580f0ffffff2180f023a2f31133f11135g15/b98fc6ff2f1ffffff29fff971f9f52ff0fff1f3f",
  "125f0f3ffffff27f0f1a9f9f929f0f9a9fff9g15/afbf5f1f1ffffff21f0f1b3f0f1ffffff31f1ffffffff",
  "23f2fb33f1f1fff0f0f124f0fffffff999ffff6ffff111f0f582f8f10ff8f5f0f0f101f1f544f5fb88faff",
  "fffff5fffff7f2f2f101f0fffffff322f2f391f5f922f0f111fffffffff5f0f0ffffff2f2aff0908ff0b28",
  "fff919ff0f4fff5f19ff0f8bff090fffffffff0949ff0918fff9a8ffffffff8988fffbaafff908ffffffff",
  "0908ff2ff8ff2b2fff1919ffffffff4bf8ff4b98ff3fa0f00100f01951f90100f00f63ff1101f045fff4ff",
  "ffff8dfafa010ff41100ff8d8affffffff6766f7f336f2f100f0ffffff1100f1218ff02322f211f1ffffff",
  "ff01f0f0ffffff6ff6ff8ffafc89faf889faff0ff2ff01fbf005f2f005fff005f2f001f3ff27f2f389faf9",
  "ffffff01f2fff7f2f3f1f2f8ffffff33f2f621f2f0f3f2f655f7ffffffff01f2f043f2f8"]

/-- Packed bitset 9 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask9 : Nat := sunMask% [
  "afa8fcfb88fc8b88fc8b88fc8fc8ff8b89fcafaafe8b8ffc8ff8fc8b89fc8b88fd9b99fdg19/b88fcfffff",
  "f9b99fdabf8fc8baafc9b99ffffffff8bf8fcfbf8fc2f20ff2100ff290fff2100ff2f62ff2101ff2580fff",
  "fffff25f0ff2101ff2100ffa988g15/322fff100ffffffff3f11ff3f91ffffffff3111ffffffff23f2fff3",
  "10ff6ff4f445f4f44df4ff45f4f45ff5ffffffff45f4f4f5fff445f4f445f5f4ffffffcdfcfcfffffff5f4",
  "f5f7f6f6fdfcfcffffff45f4f465f4f445f6f455f5ffffffff67f6f647f4f42f20f00100f00900f8f100f0",
  "0f40ffffffff27a2f2898ff80ff0f00101f045f4f58988f8ffffff0100f1f322f2f10ff0ffffff0f00f023",
  "a2f22f22f2g12/89f8f80310f02f2af2abaafa2b2afa232af22f6aff232bf227faf2232ff227faf2232bf2",
  "23faf3abaafaffffff232af3f32afff32af2ffffff232af223aaf2232af2333bffffffff23faf2233af26f",
  "64f44744f4fffffff744f44f44ff6767f647c4f4474ff447f4f44745f44744f5g12/4744f5f766f6f755f5",
  "ffffff47f4f467c4f45777f55755ffffffff47f4f44754f46f64f40500f0fdf0f80500f0ff40ff0501f045",
  "c4f4ffffff05f0f0272ff28d88f98d88f8ffffff0500f1f722f2f511f1ffffff0500ff2580f005f2f03733",
  "ffffffff05f0f0171ff16fe5fc0381f80b81f80381f80ff1ff0381f827a3fa8bfff807f1f8ff81f81391f9",
  "8b89f8ffffff03f1ffffa3faf381f8ffffff0381f8ffffff03a3f857dfffffffff03f1f857d5fdff20f0f1",
  "00f0fffffff100f0ff40fff101f0f580f0f10ff0f5f0f0f101f0f100f1f988f8g13/bfafaf111fffffffff",
  "544f4f180f0f122fff111fffffffff1f0f0f7f5f52f20f4ffffff0900fc0100f40f40ff8989fc0580f4010",
  "ff48df8fc1111f50100ff8988fcfffffff100f5ff22fff100f4ffffff0100f4f180f401f2f41111fffffff",
  "ff1f0f4ffffffaf20ff8988ffffffff8100ffaf62ff8101ff858g12/0ffa323ffa322ff8988ffffffffa32",
  "2fff766fff98fffffffff8100ffffffff8122ff911fffffffff81ffffc754ff2f21ff0101f0090ff80101f",
  "00f41ff0101f00581f0010ff00ffff00101ff0101f1f989ffffffff0101f1fffffff101f0ffffff0101ff2",
  "181f00123f01f11ffffffff11f1f10311f03ff2f01542f01d4ff81542f01f42ff1543f09dcaf8154ff055f",
  "6f41f53f11542f1bfeafaffffff1542f1f762f2f5f2f0fffffff553ff3fc2f01562f01553ffffffff9dfff",
  "817fff02ff2f267f6f62b22fa2322f22f62ff2323f227a2f2ffffff27f2f26767f62322f3abaag16/22f2g",
  "12/2322f223a2f22322f2333fffffffff23f2f22332f22f21f00f01f00ff1f80f01f00f41ff0f01f02fa3f",
  "20f0ff0fff3f2ffffff1f11f1g14/0ff1ff67f6ff01f0ffffff4ff5f42fa3f24f67f4ff11ffffffff0ff1f",
  "00f11f0afaff8898ff8898ff8898ff8afefff89fff8g12/8dfff8898ff8898ff9898ff8ffffff89fff9fba",
  "ffff98ff8g12/a98ff889fff89f9fffffffff89ffff8b9ff82f20f0454ff40df0f88d88f84f44ff0501f00",
  "580ff05fff027f2ff0501f08d88f9afaafaffffff05f0f1f722f2f5f0f0ffffff05f0f02580f00522f0151",
  "1g14/0710f03f31f10110f00910f80110f0ff50ff01f1f00f90f0011ff005f0ff8f99f80110f19999f9fff",
  "fff01f0f1f332f2f110f0ffffff0f10f0ffffff0132f0g12/01fff00310f02f20f189f8f90900f90900f12",
  "f62ff0901f18d88f9898ff90df0f10901f1090ff19999f9ffffff0900f1fb22fff900f1ffffff2b22f3298",
  "0f10922f15d55ffffffff0ff0f10b10f12f6ffc034ffc0b4ffc8bcffc1f5fff236ffe07cffc474ffc07fff",
  "f034ffc034ffd8bcffcffffff03fffdff6ffef34ffcfffffffbcffc33dffdf36ffc337fffffffff03fffc5",
  "75ffd2f24f00124f00924f80124f00f64ff0125f005aff0012ff005fff0f125f00124f1g12/01f4fffffff",
  "ff124ffffffff01f4ff21a4f01137f11135ffffffff01f4f04774f4bfb9f9898ff889fff88988f88fc8ff9",
  "999f9ffffff898ff8affaff8f8ff8898ff98988f8g13/baafaf988f8g12/a988f889aff89999ffffffffab",
  "fafa8b98f82f62f22362ff2b62fa2362f22f62ff2363f227e2ff236ff227f2f2abebfa2362ffabeafaffff",
  "ff2f62f3f362f2f362f2fffffff362f2ffffff236ff23373ffffffff23f2f26776f66f64f40100f00900f8",
  "0100f00f40ff0101f027a2f2g12/0101ffffffff8988f8ffffff0100f1f322f2f100f0g12/2180f00122f0",
  "5555ffffffff23f2f20310f02ff0f08988f80900f80100f00f40ff0f01f00580f0010ff005f0f00101f001",
  "00f1898ff8ffffff010g10/100f0ffffff0100f023a2f21133f11111g15/b98f82ff0f1ffffff29fff931f",
  "1f12ff0fff1f1f125f0f1ffffff25f0f1a9f9f921f0f1a9fff9g13/bfafbf1f0f1ffffff21f0f121f0f1ff",
  "ffff31f1ffffffff23f2f333f1f1fff0f0f100f0fffffff999ffff4ffff101f0f580f0f10ff0f5f0f0f101",
  "f0f544f5f988f8fffffff5fffff3f2f2f100f0fffffff322f2f191f1f122f0f111fffffffff1f0f0ffffff",
  "2f28ff0908ff0908fff919ff0f4fff1919ff0d88ff090fffffffff0909ff0908fff988ffffffff8988fffb",
  "2afff908ffffffff0908ff2ff8ff2b2fff1919ffffffff09f8ff0b18ff2f20f00100f01911f90100f00f40",
  "ff0101f045fff4ffffff8df8f8010ff00100ff8988ffffffff6766f7f322f2f100f0ffffff0100f0218ff0",
  "2322f211f1ffffffff01f0f0ffffff6ff6ff89faf889faf889faff0ff2ff01f3f005f2f001fff005f2f001",
  "f3ff23f2f389faf8ffffff01f2fff3f2f2f1f2f0ffffff23f2f221f2f0f3f2f255f7ffffffff01f2f003f2",
  "f0"]

/-- Packed bitset 10 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask10 : Nat := sunMask% [
  "afa8fefb88fc8f88fd8b89fcafd8ff8b8dfcafaafe8baffc8ff8fc8f89fccb88fffb99fdg19/b88fcfffff",
  "f9b99fffbf8fccbaafd9b99ffffffff8bf8fcfbf8fc3f22ff2100ff290fff3101ff2f62ff2101ff25a1fff",
  "fffff65f0ff2105ff2100ffa9a8g15/326fff140ffffffff3f11ff3f91fffffffff111ffffffff23f6fff3",
  "11ff6ff4f445f4f54df4ff45f4f65ff5ffffffff45f4f4f5fff455f4f455f5f4ffffffcdfcfcfffffff5f4",
  "f5f7fefefdfcfeffffff55f6f565f4f445f6f455f7ffffffff6ff6f647f4f43f20f00100f00900f8f108f0",
  "4f40ffffffff67a2f3898ff80ff0f01101f445fcf58989f8ffffff0300f1f322f2f90ff0ffffff0f00f023",
  "a2f22fa2f2g12/89f8f80331f02f2af2afaafa2f2afa273af22f6bff632ff227faf2232ffa27faf2232bf3",
  "23faf7ababfaffffff232af3f36afff32af3ffffff232af623abf2232af2333bffffffff23faf62b3af26f",
  "64fc4744f4fffffff7c4f44f45ff6767f647c4f4474ff64ff4fc47c5fc4744f5g12/4744f5f76ef6f755f5",
  "ffffff47f4f467c4f4f777f55757ffffffff47f4f44754f46f64f62540f4fdf8f86501f0ff40ff0501f045",
  "c5f4ffffff05f0f0272ff28d88f98d88f8ffffff4590f3f722f2f551f5ffffff0502ff2580f005f6f43773",
  "ffffffff05f0f0175ff16fe5fc0381fc0b81f94781f81ff1ff0789f827a3fa8ffff807f1f8ff81fc1391f9",
  "cba9f8ffffff23f1ffffa3faf381f9ffffff0381f8ffffff03a3f8f7g10/03f1f977ddfdff30f0f100f0ff",
  "fffff310f2ff60fff109f0f5a0f8f10ff1f5f8f0f105f0f100f1f988f8g15/afaf111fffffffff544f4f18",
  "1f0f12afff111fffffffff1f0f0f7f5f56fa0f4ffffff0902fc0100f40f40ffa999fc0582f4010ffc8ff8f",
  "c1151f50500ff9988fcfffffff100f5ff26fff110fcffffff0900fcf180f449f2f51111fffffffff1f0f4f",
  "fffffaf22ff8d88ffffffff8100ffaf76ff8101ff878g12/0ffa323ffa3a2ff8988ffffffffa32afff766f",
  "ff98fffffffff8300ffffffffc562ff911fffffffff89ffffc754ff2f21ff2101f0090ff80101f00f41ff1",
  "101f00581f0110ff00ffff00181ff0101f1f9c9ffffffff2101f9fffffff101f0ffffff0125ff3181f0092",
  "3f01f11ffffffff11f1f14311f03ff2f01546f01d4ff8154af11f42ff1543f09dcafc154ff055fef41f53f",
  "11542f1bfeafaffffff1542f1f772f2f5f2f0fffffff753ff3fc2f01562f01553fffffffffdfff817fff02",
  "ff2f267f6f62b23fa232af22f62ff2323f22fa2faffffff27f2f26767f6232ef7abaag16/23f2g12/2326f",
  "223e3f62322f2333fffffffff23f2f22332f22fa1f40f41f00ff1f80f01f00f41ff1f01f82fa3f20f0ff0f",
  "ffbf2ffffff1f19f1g14/0ff1ff67f6ffc1f8ffffff6ff5f42fe3f35f67f4ff11ffffffff0ff1f00f11f8a",
  "faff8898ff899cff8898ffaafefff89fff8g12/8dfff8898ffa898ff9c98ff8ffffff89fff9fbaffff98ff",
  "ag12/a98ff889fff89f9fffffffff99ffffabdff82f20f0454ff40df0f88f98f84f44ff0781f00580ff25f",
  "ff227f6ff0501f0cd88f9afaefaffffff05fcf1f72af2f5f0f0ffffff05f0f02580f005a2f01511g14/071",
  "0f03f31f10110f00990f80110f0ff51ff11f1f00f90f0051ff005f0ff8f99f80118f1b999f9ffffff21f0f",
  "1f332f2f511f8ffffff0f12f0ffffff1132f0g12/01fff00330f02f20f589fcf90940f94900f12f62ff090",
  "1f98f88f989cff90df0f11901f1091ff1f999fdffffff0920f1fb22fff900f1ffffff2b26f32990f12922f",
  "15d5dffffffff0ffcf10b11f16f6ffc074ffc0b4ffd8bdffc1f5fff236ffe17effc474ffc57ffff434ffc0",
  "34ffd8fcffdffffff03fffdff6ffff34ffcfffffffbcffcf3dffdf76ffc33g10/07fffc5f5ffd6f26f0012",
  "4f00b24f80534f00f66ff0125f005aff001aff125fff0f125f04924f5g12/01f4fffffffff134ffffffff0",
  "9f4ff21a4f01577f31537ffffffff01f4fa6f74f4bfb9f9899ff889fff88988f88fc8ff9b99f9ffffff89c",
  "ffaaffaff8faffa898ff9a98bf8g13/baafaf9caf8g12/a988fcc9aff89999ffffffffabfafa8b98f82f73",
  "f23362ff2b72fa636af22f62ff2363f227e2ff237ffa27f2f2abebfa2366ffabeafeffffff2f62f3f362fa",
  "f362f2fffffff362f2ffffff236ff33373ffffffff23f2f26f76f66f64f41184f40900f91100f00f41ff01",
  "01f127a2f2g12/0101ffffffffad88f8ffffff0901f1f322f2f100f0g12/2190f05122f05575ffffffff23",
  "f2f20310f02ff0f08988f80d00f80100f00fc0ff0f01f00588f2018ff005f8f10141f81120f1998ff8ffff",
  "ff110g10/580f0ffffff2180f023a2f31133f11135g15/b98fc6ff2f1ffffff29fff971f9f52ff0fff1f3f",
  "125f0f3ffffff27f0f1a9f9f929f0f9a9fff9g15/afbf5f1f1ffffff21f0f133f0f1ffffff31f1ffffffff",
  "23f2fb33f1f1fff0f0f124f0fffffff999ffff6ffff111f0f582f8f10ff8f5f0f0f101f1f544f5fb88faff",
  "fffff5fffff7f2f2f101f0fffffff322f2f391f5f922f0f111fffffffff5f0f0ffffff2f2aff0908ff0b28",
  "fff919ff0f4fff5f19ff0f8bff090fffffffff0949ff0918fff9a8ffffffff8988fffbaafff908ffffffff",
  "0908ff2ff8ff2b2fff1919ffffffff4bf8ff4b98ff3fa0f00100f01951f90100f00f63ff1101f045fff4ff",
  "ffff8dfafa010ff41100ff8d8affffffff6766f7f336f2f100f0ffffff1100f1218ff02322f211f1ffffff",
  "ff01f0f0ffffff6ff6ff8ffafc89faf889faff0ff2ff01fbf005f2f005fff005f2f001f3ff27f2f389faf9",
  "ffffff01f2fff7f2f3f1f2f8ffffff33f2f621f2f0f3f2f655f7ffffffff01f2f043f2f8"]

/-- Packed bitset 11 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask11 : Nat := sunMask% [
  "efaeffffaaffeffeg14/ebffffeffag14/efffffffabfffbbbg33/bbbfffffaffefbafffffbffffffffebg",
  "10/7f33ff7100ffed5g15/ef6fff65f9g22/00ffeda8g15/3eg15/7fbbffff99g27/351fffff5fff5f7g17",
  "/5fffffffff7fdfff5g23/dfdfffffffff7fffff7g17/7fffffffdfffffffff5f7g11/7fff7ffffffb9ffe",
  "feafffddfffffffffcfcfffffffffeffafffdcfffffffffdbfffffdfcffcffbfffffffffbag21/efaaffff",
  "eag20/c9fdfffbf9ff6f2effefbeffff7effffffff6fffffe76fffeffffff76fffffffff73fffff7fffffb",
  "afffffffffebfeg26/efffffebaefff33fffffffff6fffffebfeff6f74ffcfccg14/6f67ffef7fff67fdff",
  "f74fffffffff4fffffff64g14/6f6efff76g15/67feffefccffffffff5757fffffffff7ffffc754ff6fe6f",
  "fedccg16/e3ffe7efff45fdg21/d88ffcd88fffffffff7baffffbg15/67beffef8afffffefffffbfffffff",
  "f57f5ffd7dfff6fffff63f1g17/1fff7ffff77fbg23/9ffebfbffffffff6g35/ebfbg14/dbfdfff7fdffff",
  "74ffff00g17/6g11/8g22/00g40/eeffff99g10/95g11/5fffffdffffb3fffffffffd5g11/73fffbfffffd",
  "fffffd5g10/9ffffff13fffd9bg33/bbbfffffffffbfbfff953fffffffffbg42/eg22/7fffff7affff99g1",
  "0/3affff7eg17/ag11/effff3bg16/7dg150/2ff7546ff7d5fffffffff7f62fff76ffffffafff54fffffff",
  "ff7ffffff542ffffeaffffffff7f6ffff77g18/bffffcafffffbff7553g15/7ffff6ff2ff67f6ff6g11/6f",
  "62ffebefff6ffag14/67fffff72effebeeg16/7g15/63afffeffbffebaaff777fffffffff63f7ffef7aff6",
  "fa5ff6f41ff4ffdg11/3ffffffff6ffbffff4g17/3g23/6g15/efffffefebffffefffff11ffffffff4ffff",
  "fff51ffefefffffag15/efefffebg30/afffebafffffffffebfffffbbg21/efafffebffffffbg15/ebffff",
  "ff21g11/dg10/44g15/5g11/5fffffd88ffffaeg15/72g16/7g12/aefff555g15/750ff7f31ff6332ffeff",
  "eg10/51fff7ffffdffffff55fffffffffcffffffdf8fff9f9ffffffff63fafff3bg15/7fbbfffffffffbfa",
  "g14/63ffffcff0ff7f31ffc9fcfffd5cffffffff6f62ffebeg10/dg10/59fffffd7g15/7b2bfffb2g16/ba",
  "effef9afffbbbfffd5dffffffff4g11/eg11/eg17/e7fffff7g16/ebfffff7ffffeg11/e3g41/3g11/7g10",
  "/6ffeff51ffff4ffcffffffffcffeffe3ffff5ffffffdg11/1fffffdfdg14/63feg20/6bfefffffcffffff",
  "ff5g11/cffdffeffcg290/6fe4ffdf8cff4ffcg10/4fffef6fff6ffeg14/dg11/efa8ffffffffef2bffff2",
  "g23/99ffffaeff5f75ffffffff6ff7ffffffff6ff1ffcbc9ffff5fffffffffcfcfffffffff47f9fff7g11/",
  "7ffffff61ffdbcg34/3ebffefebfffbfbfff375g15/bd9ff6ff6ffffffff6dg10/7ff1fffbffff7df9g15/",
  "9fffffdf0fff9g34/6bfffffff8ffffffff7ffbffffffff6bf7fffbf1fffff0fff124g16/6ffff7fffff5f",
  "afff55g10/9fffff544fffbag10/7fffff7g17/3fafffff9fffbaefff9b1fffffffff5g12/bfffdddfffdf",
  "fdffffffffdfdfffffffffdffbffffdg10/bfffffd99fff9b9g15/bbg17/bg10/bbfffd99bffffffffdffd",
  "ffffddfffff5ffd915ffdd5dffffffffdf77fff37g21/d1fffffd1fffdd9g10/77ffff33g16/3ffffff9ff",
  "fffffffd1f5fffffffff1fdg20/cdfeffffffffeffaffebfffffdfafffdg10/cbfffffffaffc9fafffffff",
  "ffbfbg21/bfafffffbfffbfaffddg10/c9ffffebfbff"]

/-- Packed bitset 12 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask12 : Nat := sunMask% [
  "ffeeffffeaffeffeg20/effag14/efffffffebg39/bfffffffeffefbffffffbffffffffebg12/bfffffccf",
  "fefdg21/eff9g22/c8g21/bg53/bfbfffffdg23/dg11/dfffdg67/dfffffffffdg24/b9ffffeafffdg10/c",
  "fcfffffffffeffafffddg18/eg15/beg21/efeffffffeg34/aefffffeg26/efffffffeg33/effeg26/efff",
  "ffefeg15/efffffeffefffffcffffccg14/eg11/efffffffdfffffffffcfffffffecg14/efeeg20/efffff",
  "effeffffffffdg17/effdffffeeffffeeg16/efffffffffeg25/eag17/bg20/effffffffeg11/bg27/bf9g",
  "29/bg23/9g50/ebg16/dbfffffffdg10/c8g17/eg11/8g22/ccg47/dg23/dfffffdffffbg11/dg47/dg60/",
  "bg99/bg41/bg169/ag23/eg83/eg35/afffffeg14/effeffffffffeffag22/eg39/efefffeffffffbag16/",
  "bg12/afffffffffcg31/cg87/cg13/eg21/efeg35/eg16/bfffffbbg21/efffffebg22/ebffffffbdg119/",
  "dg17/cfffffbg23/dffffffffdg48/bg29/bg22/dff9ffffb9fffffefffffeffffffffefeeg15/dg35/bff",
  "fffbbg17/efffeffefffbfffffdfdffffffffcg23/eg41/eg23/ebg41/bg25/efff9ffffcffeffffffffef",
  "feg15/dg19/dg39/bfffffffcffffffffdg11/cffdffeffcg293/cfffffeffcffeg10/dfffffffffeg41/e",
  "ffbffffbg24/dffffbg34/bcg27/cg66/bffffeffffffbg23/bfffffffeffffffffedg13/dg27/dfffffff",
  "8g38/ebfffffffcg27/bf9fffffffff9ecg16/eg12/efffddg58/bfffffffdfffbaffff9fdfffffffffdg3",
  "6/dg12/bg22/dbg52/bffffffbg17/dfffffdffffddffdddg40/dffffffdg22/bg17/bg16/d9fdffffffff",
  "f9fdg20/effeg27/dg10/eg24/bfbg33/bffffddg10/ebffffebfbff"]

/-- Packed bitset 13 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask13 : Nat := sunMask% [
  "efeeffffeeg44/efffffffeg51/effeg14/eg19/ccg20/efeg29/ccfffdfdg16/eg24/dg35/dfff7f7g17/",
  "dg15/dg23/dfdfffffffff7fffff7g17/7fffffffdg35/dffffeeg14/dg19/cfffffffffdffffffffcg16/",
  "eg21/efeeg38/6f7eg10/7fffffffff7fffffef7g11/7fffffffff7g23/effeg26/efffffeffeg14/6ffff",
  "feffefffff6ffffccg33/7dg17/e4g16/eefff7eg24/cg27/7f7ff6fe6ffffeeg22/eg29/efffffeeg32/7",
  "7feffeffefffffeg21/7g13/dg17/dg35/dg88/ccg52/c4g47/dg23/7g22/7g29/7g17/dg113/eg22/7g23",
  "/7ffffffeg17/eg11/eg22/7g151/6g20/7g29/7ffffffffefffffeffffffff7g32/eg176/efeg83/eg45/",
  "cg11/efeg27/eg31/eg15/eg29/efffffeg23/efffffff77g11/dg10/ddg27/7g12/eeg33/7g12/eeg23/6",
  "g28/dg16/55g40/7g16/7g41/7f77g10/7fffffffff7fffffefeg45/7fffffffeg17/eeffeg35/eg29/e7g",
  "29/7g82/6ffefff5fffffffdg14/e7g11/dg11/7fffffffdg38/6ffefffffcg23/dffeffeg290/effcffff",
  "fdfffffdg10/dfffefeg35/ecffffffffefefffffeg45/eg11/7g54/7g12/cg34/7efffeg35/6ff6g51/df",
  "ffffffcfffdg34/6ffffffffcg20/6ff7fffff7fffffcfff564g33/55g23/eg16/7g17/7feg10/eeg15/dg",
  "36/dg35/ddg71/dg11/dffff5dg21/77g29/dfffdddg16/7g47/7g64/effffffffeffddfeg47/eg14/efff",
  "ffefffff"]

/-- Packed bitset 14 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask14 : Nat := sunMask% [
  "ffafffffaafffffeg15/bfffffffeg22/abfffbbbg33/bbg11/bg16/bg10/7f3fffff00g22/6fff77g24/0",
  "0ffffa8g15/7g53/3f3fffffffff5f7g27/7fdfffdg35/7g23/7g42/bfffffeag29/eg14/dbfffffffdffd",
  "ffbg10/bg23/ag39/7g14/eg15/7g23/3fffff7g53/bg16/7ffffffbfeff7f7fffffccg22/7fff77fdfff7",
  "efffffffffdfffffff64g14/7ffffff77g46/7ffffd7fdff7feffffddcg22/efff7ffdg22/8fffdff8g11/",
  "bffffbg15/77bg27/dffdffd7g11/bf9g53/9fffbfbg45/bg17/bfdfffffdg10/00g29/cg22/00g71/7fff",
  "ffdffffbg11/5g22/dfffffdg18/53g40/bg10/bg17/bg71/7affffb9g10/7fffff7g18/eg11/eg179/4g2",
  "3/6g29/4g23/7g57/7ffffff7f6g22/efff7ffeg15/7fffff76fffffeg17/7g17/eg11/eg15/77f7g16/4g",
  "35/eg17/3g23/7g88/bg30/effffbg17/bg29/bg23/bffffff2g40/7g11/5ffffff88ffffaeg15/77g16/7",
  "g12/bg22/7feffffbffff332fffffeg20/dffffff5g23/9fbffffffff77fffff3bg15/7g12/bg16/7g11/7",
  "f3ffffbffffff7g16/bg23/bg22/7ffffffb3g16/bg11/bbg58/7fffff7g23/7g82/7ffffff5fffffffeg2",
  "0/5ffffffdg11/7fffffffdg15/7g22/7g32/dfffffcg299/efffffeg16/efff7g17/dg13/ecg46/eg15/7",
  "g18/bf9ffff7g21/57g17/7g10/dbcg34/7g35/bfbff7g30/bffff7g18/bfffffff3g38/7bg28/7ff7ffff",
  "f7fffffffff124g21/7fffff5fffff5g11/bfffff755fffbeg10/7fffff7g17/3g11/bag16/5g65/bfffff",
  "f99g40/bg10/bbg18/dfffffdg10/55fffd5g16/37g21/d1ffffff5fffdddg16/37g16/bg29/9g41/bffff",
  "fdfeg15/bfffffffaffdbfeg11/bg33/bg16/d9fffffbfbff"]

/-- Packed bitset 15 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask15 : Nat := sunMask% [
  "ffaeffffeaffeffeg20/effeg14/efffffffebg50/efbffffffbffffffffeg13/bbffffc8ffeg49/c8g21/",
  "bg18/bfffff9g28/bfbfffffdfffdg31/dfffdg67/dfffffffffdg24/b9ffffeag26/effeg14/dffffffff",
  "dg16/eg21/efafffffebg20/cffdg10/eefffffefffffeg20/efffffffeg33/effeg26/efffffebeffffbg",
  "10/effffffbfefffffeffffccg26/efffffffefffffffffcfffffffecg14/efeeg28/ceffffffffdg20/df",
  "fffeefffddeg52/cag44/ef8ag11/bffffffffdfffffdg12/bf9g53/dg51/bg25/dfffffdffffc8g29/cg2",
  "2/c8g40/efffffddg11/dg11/dfffffdg16/dg22/dfffffdg77/9fbg315/dg35/dg77/dg25/afffffeg26/",
  "effeg14/efffffffeg41/afffeffbffebag15/eg14/dffffd9ffcg31/eg57/efffffffebffffeffffffdff",
  "ffffffcffffffff9ffffefffffeg53/eg22/bg22/efffffebg22/ebffffffabg112/affffffdg17/dfffff",
  "9ffffffffeg23/dg17/cffffffff8g14/effffffbg29/bg16/eg13/b9fffffffffddg28/dg10/ddg29/bbg",
  "17/bfffff9bfffbbffffdfdg32/eg65/eg42/bg25/efff9fffffffeg27/dg19/dg17/eg21/bfffffffcg20",
  "/cffdffeffcg292/ecffffeeffcffeg20/eg73/d9ffffefffdffdg56/cg71/efeg36/eg59/ag38/ebfffff",
  "ffag20/eg18/9ecg27/dfffffdg59/bg11/baffffffdfffffffffdg17/ddg53/d9g21/bbg17/bg11/bffff",
  "bfbg17/dfffffdfff9ddffdddg39/ddffffffdg22/bg17/bg19/dfffffffffdg53/dg10/cffffffffbg39/",
  "bg16/ddg10/cdffffebfbff"]

/-- Packed bitset 16 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask16 : Nat := sunMask% [
  "fffffffbaafeg19/bg10/efeffeaffbffefffffebaafffbbbg22/aafeffffffbbg10/effag14/ebfffefbf",
  "afe3f3fffff00g20/ed45g14/edfbffa9ffffab00fffdf9g16/effffbf7g14/7g30/bb3fffffdfdf7f5f7f",
  "ffdg27/dfffdfdfff5f5fff5fffffffffdfdfffffffdf5fff7g17/7fffff7fff5g27/7ffffb9f9ffaafaff",
  "fffeg24/cfcffeaffbfb9bfffdcffcfddffbfcffffffcb89f9fbfffafbafffffffff8feg34/bfbfa3f3ffb",
  "g24/e37ff3ffffff677ffff7fbfb33ffffa3ffffffbfffffffffafbafbfffffff3fef3fffffff37bffefff",
  "ff233eg14/2ffeffabfaf37f77fdffccfeg18/ef77f7ffffff4f4fff4ff5fdcffffdcf44f5g12/6fe6f7ff",
  "6ff7g23/dff77f5g18/eff6f67f75fffdccfeg19/763f2g12/05f1ffffffff8f8ff9dff8g11/bfbf76ff2f",
  "7f7f7ffffff177aff65fff5fff6f5g12/bffdfdf7fffbfffffffbf9g23/bfbg15/dfffffffffbf9f9fff9g",
  "19/bfbfffbg37/bfffdfffffffff5f9ff00f2g19/559f1fffffffdfff5f5fdf5f3fff1ff00g27/3bbg15/5",
  "fff5fbaag15/3f6f6f7fff7ffbffdffffffffdffdg15/bfdffffff5ffffdfffbfd1ffffd9f53g16/d7g11/",
  "bffffffff9ffbfffffff7fff3f5g15/7f7ffffffbfb3g26/c75dg17/9ffa3ffffa3aaffdb88ffffffffabf",
  "afff76ffffbafffffffffbf6affffffffe763g14/afffffeffeg146/bff3ffff4fffffdg17/43g14/7ffff",
  "f3fffffbf53fffffaffffffff3fcfffff7ffffffeg44/bfffff7ff7fff7f6f6fffffeg12/efeffeg13/7ff",
  "f777fff7e76ef7ffeg17/eff6g12/7f6fff6ffff76766f7g12/67f6fff7f7f7ffffffff5ff2fffffeg14/6",
  "ffaffffffff6ff6g14/3ff1g14/aff1ff6ff6ffeffeg17/7ff7g20/4ffbffabfbffffbbffbg18/ebfffag1",
  "2/bffffbbffffbabaffbfbfffeffffffabfffffbfffffbfffag12/efffffabfffbg18/abfffaff33fffdcf",
  "fefffdg15/7f1ffffffffe7fff7aff7fff5fff7ef88fbffbefefffffffdfcf7f77ff3f7f2f2ffffffa7fff",
  "fe7fff7afabfbg18/afb2faffbbf9f392f2ffdffdg24/655ff445f3g15/9bbfdffffff69fff1f37ff2f7bf",
  "faffffff4ffbfffffffff3fff1g12/63fff4ffffff7f33fffbg23/b73fbg12/7ff7fbfbfffbffbffbg12/7",
  "bb3fbfb7ffffbf3fbfffffffbffff7fffff7b33fbg24/7f7ffdffffffffdg15/e36ffeffffff47fffc57ff",
  "fffbffffb35ffdg12/1bfffdffeg17/effff7fffdf76ffdg12/affffcffffff7ffffdf5fff6fffdfcg12/c",
  "5fdf5ffffffc5fff5effffff7fff7cffdf5g36/4ffcfffdffff77fff7g13/7fcffeffef6g146/77ffff62g",
  "20/ef67g10/7ffffff3ffeg13/eaffffffffefeag11/7g10/6affffffffef6g15/effeg11/dfdff8cfefff",
  "dg14/efeffbg18/8g13/88fcffffff8fcff9ffeffbfffafbg36/effffeffffff3ff1fffbf9faffddfdg14/",
  "67f3ffffffcfcff4effdfd57fffddf75f7dbcffcg21/3f3fffffff3f9ff67fff7g25/bfbfe7ffbf9g27/bg",
  "14/3ff1f1affff9bff1f9g27/3f3g17/5g18/2ff7fffff7f7fff1f9f124f2g20/51f0fffffff55ffdfdf9f",
  "9fffffff755f5ffeg10/dfffff7fff2ffeff2fffffff3fafff7fffdfb26f3g13/dfff4ffffffff3bg11/dg",
  "16/59fffffffffdg11/bffffff18g28/bafffffffffb6g10/bag16/bfcffffbffffff1fbff51fbg19/161f",
  "2g12/bffbfb51ffff9b48ffdfcag15/37ff6ffe2f2ffffff9b6cff7ffff73363f3g12/37fef6fffffffff7",
  "g26/c5fff6g19/7fffff7f7f7dffeffffffffddf7fff7fff7f7g17/7fff7f7f6f7g12/edfefee7f7fe"]

/-- Packed bitset 17 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask17 : Nat := sunMask% [
  "fffffffbaafeg19/bg10/efeffeaffbffafffffebaafffbbbg22/aafeffffffbbg10/efbag14/abfffefbf",
  "afe3f3fffff00g20/ed45g14/edf9ffa9ffffab00fff9f9g16/effffbf3g14/7g30/bb3fffff5fdf5f5f7f",
  "dfdg27/5fff5f5fff5f5fff5fffffffdfdfdfffffffdf5f5f7g17/7fffff5fff5g27/7ffffb9f9fbaafaff",
  "fffeg24/cfcffcaffbfb9bfffdcffcfddbf9fcffffff8b89f9fbfffafbafffffffff8feg34/bfbfa3f3ffb",
  "g24/e37ff3ffffff677ffff7fbf333ffffa3fff7fbbfffffffffafbafbfffffff3faf3fffffff37bffefff",
  "ff233ag14/2ffeffabfaf37f75fdffccfeg18/ef77f7ffffff4f4fff4ff5fdcffffdcf44f5g12/6fe6f7ff",
  "6ff7g23/dff77f5g18/eff6f67f75fffdc8feg19/763f2g12/05f1ffffffff8f8ff9ddf8fffffffffdf9fb",
  "f76ff2f7f7f7ffffff177aff65fff577f6f5g12/bdfdfdf7fff3fffffffbf9g23/bfbg15/dfffffffffbf9",
  "f9fff9g19/bfbfbfbg37/bfffdfffffffff1f9ff00f2g19/159f1fffffff5fff5f5fdf5f1fff1ff00g27/3",
  "b3g15/5fff5fbaag15/3f6f6f7f7f7ffbffdffffffffdffdg15/bfdffffff5ffffdfffbfd1ffff59f13g16",
  "/d7g11/3ffffffff9ffbfffffff7fff3f5g15/7f7ffffffbf33g26/c755g17/9ffa3ffffa3a2ffdb88ffff",
  "ffffabfafff76ffffbafffffffffbf6affffffffe763g14/afffffeffeg146/bff3ffff4fffffdg17/43ff",
  "ffffff7fffff7fffff3fffffbf53fffffaffffffff3fcfffff7ffffffeg44/bfffff7ff7fff7f6f6fffffe",
  "g12/efeffeg12/77f7f777fff7e76ef7ffeg17/6ff6g12/7f6fff6ffff76766f7g12/67f6fff7f7f7fffff",
  "fff5ff2fffffcg14/6ffaffffffff6ff6g14/1ff1g14/8ff1ff6ff6ffeffag17/7ff7g20/4ffbffabfbfff",
  "fbbffbg18/ebfffag12/bffffbbbfffbabaffbfbfffeffffffabfffbfbfffffbfffag12/efffffabfffbg1",
  "8/abfffaff31fbfdcffefdfdg15/7f1ffffffffe7fff7a7f7fff5fff7ef88fbffbefefffffffdfcf7f77ff",
  "3f7f2f2ffffffa7ffffe7fff7afabfbg18/afb2f2ffbbf9f112f2fddffdg24/455ff445f3g15/99bfdffff",
  "ff69fff1f37ff2f7bffaffffff4f7bfffffffff3fff1g12/61fff4ffffff7f33fffbfffbg19/b73fbg12/7",
  "ff3fbfbfffbfbbffbg12/7bb3fbfb7ffffbf3fbfffffffbffff7fffff7b33fbg24/7f7ffdffffffffdg15/",
  "e36ffeffffff47fffc57fffffbffff935ffdg12/1bfffdffeg17/effff7fffdf76ffdg12/affffcffffff7",
  "ffffdf5fff6fffdfcg12/c5fdf5ffffffc5fff5effffff7fff7cffdf5g36/4ffcfffdffff77fff7g13/5fc",
  "ffeffef6g146/73ffff62g20/ef63g10/7ffffff3ffeg13/eaffffffffefe2g11/3g10/6affffffffef6g1",
  "5/eff6g11/dfdff8cfefffdfdg12/efebfbg18/8g13/88fcffffff8f8ff9ffeffbfffafbg36/affffeffff",
  "ff3ff1fffbf9faffddfdg14/63f3ffffff4fcff4cffdfd57fffdd775f5dbcffcg19/7f3f3fffffff3f9ff6",
  "7fff7g25/bfbfe7ff3f9g27/3g14/3ff1f1affff9bff1f9g23/bfff3f3g17/5g18/2ff7fffff7f7fff1f9f",
  "124f2g20/51f0fffffff55ffdfdf9f9fffffff755f5ffeg10/dfffff7fff2ffaff2fffffff3fafff7fff5f",
  "b22f3g13/5fff4ffffffff3bg11/dg16/59fffffffffdg11/bffffff18g28/bafffffffffb6g10/b2g16/b",
  "fcffffbbfffff1fbff51f3g19/141f2g12/bffbfb11ffff9340ffddcag15/37ff2ffe2f2ffffff1368ff7f",
  "fff73363f3g12/33f6f6fffffffff7g26/c5fff6g19/7fffff7f7f7ddfeffffffffddf7fff7fff7f7g17/5",
  "fff7f7f6f7g12/edfefee7f7fe"]

/-- Packed bitset 18 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask18 : Nat := sunMask% [
  "ffffffffeeg52/eg89/ccg22/cdg15/dfffffdffffffccfffdfdg77/dfff7f7g33/dfffffdg31/7fff7g17",
  "/7g37/7g146/7g41/7g11/7g77/7g11/7ff7ffffccg22/77ffffffff5f4ffffff5ffdfffffffc4g14/7fe6",
  "g59/7ff7ff7g27/7f7g51/7g16/77g35/7g13/dg41/dg11/dg83/5ffffc4g22/ddg28/c4g71/7g183/77g3",
  "5/eg222/7ffff7g23/77g20/7g14/effffffff7g289/eg125/eg83/77g29/dfffffffff7fffffff7fffdff",
  "ffffddg39/7g37/7fffffffff7g34/755g40/7g16/5g29/77g10/7f77g47/7g26/7ff7g93/7g11/7fffff7",
  "g11/7g82/7ffffff5fffffffdg14/d7fdffffffffddg19/dg38/5ffcg27/7fdfffffeg293/dfffffdg22/e",
  "g36/dg10/eg63/7ffdfffffdg23/7ffffffffdffffffffdg11/5ffffcg34/7fdg38/7g50/5g11/dg87/7g3",
  "5/77g23/eg16/7g17/7g55/dg16/ddg29/dg71/dg11/dffff5dg21/57dg20/5fffffffdfffdfdg16/7g16/",
  "dffdg68/d5g29/7f7ffdffeg11/7fff7g47/dg10/"]

/-- Packed bitset 19 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask19 : Nat := sunMask% [
  "g295/7g41/dg35/7g17/7g215/7g11/7fffff7g11/7g29/7g11/7g11/7g36/dg33/5g17/dfdg15/7g96/7g",
  "17/7g35/7g16/77ffff7g30/7g179/5g17/dg83/7fffff7g46/5g17/dg114/7g83/7g755/ddg22/7g11/7g",
  "18/dg28/7g11/7g47/7g35/7g41/7fffff7g10/7g119/7g96/7g10/57fffff7g11/7g16/7g36/7g35/5g34",
  "/dg17/dg41/5g11/7g18/7g162/7g321/dg17/dfffffffdg34/7ffff7g222/7g17/7g23/7g17/7g192/5g2",
  "2/5g30/dg22/7g16/dg11/7g17/7g42/dg101/dg10/"]

/-- Packed bitset 20 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask20 : Nat := sunMask% [
  "fffffffbaeg21/bg29/beefffbg24/aeffffffffbbg29/bfffffbfeff7f7fffff4cg39/dg12/4cg44/7g44",
  "/dfffffdg33/dg29/dfdg21/7g215/3g17/7g11/3g29/3g11/3g11/bg37/cg32/dg19/4cg14/7g65/7f7ff",
  "ffdddg21/7g17/dg12/dfffdffdg15/7fffff7g10/377fff7g23/bffdfff7g13/dg51/bfdfffffdg21/bg4",
  "1/bg18/ccg23/dg28/ccg71/eg50/dg59/9g74/dg34/eg36/eg514/eg17/7g227/3ffffddg24/dffffffff",
  "f7g18/ddffffbg10/dfdfff7g17/7g36/bfffffbffff3beg33/7fffff7g17/bg17/3ffffffbg51/7f3ffff",
  "bg23/bg46/7fbffffbfffffbg11/bg11/bg59/7g10/d7fffff7g11/37g15/9g25/eg27/bg18/dfffffffdg",
  "15/dfdffffffffdg20/dg38/5ffcg27/7fdg440/3ffffffbfdffffdg27/dfeg22/bcg34/3fdff7g30/bfff",
  "f7g192/dg11/75dg15/dfffff7g17/7feg27/dg12/bg12/dg17/dg29/cg29/eg10/eg10/bg19/cffffbg11",
  "/7g22/1fdg27/b5dffdfdg16/3g16/9bfdff7ffffffbg16/bg42/dg112/"]

/-- Packed bitset 21 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask21 : Nat := sunMask% [
  "fffffffbaeg21/bg29/babfffbbbg32/bbg13/ag15/bfffffbfaff3f3fffff00g23/5g28/00g22/eg54/3g",
  "11/5g33/dfffffdg31/7g21/7g42/bfffffaag34/eg24/bg10/bg21/bfeg34/bfbff7g30/7g29/3g16/bg3",
  "5/bbfeg14/7ffffffffeffff7fffffccg34/eg17/44g14/7ff7ffff6g54/7ff7f7ffffdccg21/7f7g15/dg",
  "12/8fffdff8g11/bg20/37feg11/eg14/bffdfff7g11/bf9g23/bg27/bf9fffffbg63/bg18/00g23/9g28/",
  "00g53/ag17/7g10/bg60/3g41/bg11/bg17/7g10/bg65/dg16/7eg18/eg326/7ffffff7f6g39/7g11/76ef",
  "fffeg17/eg17/eg12/eg14/77f7g52/eg17/3g23/6g57/bg30/bg29/beg15/bffffffbg28/bbg22/bbffff",
  "ff3g30/dfffffffff7g18/88fffffeg15/77g16/7g13/bg23/effffbffff3b3g33/7fffff7g17/bfbfffff",
  "fff7ffffff37g15/7ffbg26/7g11/7f3ffffbg23/bg30/bg15/7ff7fffb7g16/bg11/bfbg57/7g17/7g11/",
  "3g16/bg53/bg18/5fffffffdg14/ddfdfffffffff5g19/dg38/7ffeg27/7fdg440/3ffffffbf9ffffddg17",
  "/7g32/dbcg34/7g35/bfbff7g32/bg29/3g77/7fffffffff9g25/3fffffffff5g17/755ffffeg16/7g17/3",
  "fafffffffffbfeg15/dg12/3g12/dg17/9fffffffffdg18/19g51/bg19/dg16/55g21/1f5g27/b5fffdfdg",
  "16/37g15/bbg70/d5g29/7f7ffdg14/7fff7g58/"]

/-- Packed bitset 22 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask22 : Nat := sunMask% [
  "fffffefbaeffffeg16/bffffffaffeg11/efffffffbaafffbfbg22/aafefffffffbbbfffffffffbfffffbf",
  "bfffffffffbfffefbfaffff2fffff00g21/df7fff7ag10/dg12/00g21/777fff7f7g16/9g30/3g148/3ffb",
  "f300g27/7feffffeg16/7fdf7fff9g10/9ffbf766f7ffbg11/aag33/333f3fffffag25/3fffafffffeg19/",
  "3fafffffffefffffffffbfbfffffff3fffbfffffff3fbfffffffbfbfffff3fbg17/afbff6ffef7f4g25/6f",
  "7ccf6f7fffffffffeffffffff44f7g19/76ff6f7f7f7g14/cg10/757fffffffff7fffff7f7f7ff6ffefdf8",
  "fffffffeg13/7f7feffedfefffffffdfffeffffffffaffbfff8feffffffffb9fbffeafaf7f7fffffffff7b",
  "efffffffbfffffffffbg11/cfef77ffbfffffffbc9ffffeg18/bfaffeffag19/bd9fbfff9feg15/bfbfbff",
  "fbg19/bfffbg13/bffffffdffffffffeff00g23/9f7g11/7fffff7ffffffff00g28/bbg10/eef6ffdff7ff",
  "ffffff77g11/6f6fffff7ffaffeg32/eef6g20/42g22/66fffffafeffffffffeafeff8ff7fffffffff3g11",
  "/6f6ffffffff6fffffcag51/7eag21/766g17/ag331/ef7f6ffffeffeg15/7ffffeefefffffff7fff7ffff",
  "fff76ef7g20/eg17/eef6fffff7fffffff77g10/7f6f6f777f7fffffeff5ffffffffeg17/effaffeffeff7",
  "g14/3ff7g20/6ff6ffeffeg14/eff7ffffffffbg17/1g11/eg22/bfffag25/beffbg19/beffffbfffag14/",
  "effbfffffbg19/bfffbff2ffffdcg24/dfffffffff7fff7g14/88fbfffefefffffffdfdfbf77bf3fff2f3f",
  "ffffff7fff6g11/bff9g17/deffffbffbf332fffffffeg21/ef6f7fff6f7g17/bfbg11/bffff73f2ffbffa",
  "ffffffffbbf2g11/bg17/effffffff3ffffbg23/bfffbg25/bbffbfbg15/bfb73fffbf3fbfffffffbfffbf",
  "fbffffbfffbff7g23/6fffffcg22/7fffef7fffffffffef7g11/35g23/eg17/effeffdg22/7fffeff5ffff",
  "ffffefdfffffffffeg13/dfdf7f7fff6f5fff7g15/4f7g13/dg25/eg27/7f5fffff7f7g439/bfdffffeg18",
  "/1f2f7adf2ffeff6g19/bfffeg19/7a3f3fffffff3bbf3ffaff3fffffff3bg16/bbbg33/3f3fff7fff3fff",
  "ffff7fff7fffffffff3fbg21/bfbf7f3f3fffffffbfff3fffffbg25/7f7f7fffffbfdacg21/7f3f3f5fffb",
  "fdg17/755f7fffefffffffffdfffff7f2f7ffabfbg23/bg13/5fff7ffffffff2ffff908ffffeg18/9ffff8",
  "ffffdg18/18g15/d99g10/bag10/abfffffffffbfffff919g11/cfffb9afffffffbf555g21/1f5f3f7g23/",
  "b55g21/377fffffff3fffffffbfff3fffffffbfffbf5f5fffffffffdg51/eg21/7f7g13/dfffffff7f7fff",
  "ffeg11/6fffff7fffffffdg13/7f6ffffff"]

/-- Packed bitset 23 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask23 : Nat := sunMask% [
  "fffffffbaeg21/bg30/aafffbfbg33/bg29/bfffffffaffff2fffff00g23/7g28/00g23/7g53/3g154/eag",
  "29/effffeg24/9g10/dg23/eag33/bfbg83/bg33/bg25/affff7ffffff4g29/eg22/44g22/7g59/6ffffdf",
  "8g23/7fffffdfffffffffdg12/effffff8g10/bffffffag17/eg29/cffff7g10/bf9g23/bg29/9fffffbg1",
  "7/bg27/bg17/bg18/00g23/9g28/00g71/6g10/bg59/42g22/76g16/ebg29/6g70/eag23/6g17/ag335/6g",
  "29/eg22/6g41/eg30/6ffff77g10/5g35/eg17/3g23/7g203/2g30/dg28/88fffffefffffffffdffffff7b",
  "g58/bffffb32g57/bfbg16/73g58/3ffffbg23/bg53/b73g15/bg11/bg30/6g59/5g41/eg35/7g10/dg23/",
  "dfdg29/dg41/eg29/dg447/bfdg23/3g33/bg71/bfbg33/bfbg29/3g23/bg15/bg37/7fffffffffdbdg23/",
  "3fffdg24/55g15/dfffffff3g45/dg12/3fffffdg24/9ffffdg23/18g71/cg16/55g21/9f5g28/5dg21/b7",
  "7g15/bg11/bg17/dg89/dg64/"]

/-- Packed bitset 24 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask24 : Nat := sunMask% [
  "fffffffbaeg21/bffffffeg22/beafffbfbg22/aafffffffffbg29/bfffffbfaffff7fffffccg39/dg12/4",
  "cg22/7g203/3ffff73bg34/eg24/bg10/bffff76eg16/eeg33/33bg33/3g29/3fbg17/bfffffffff3g11/3",
  "fbg35/ag11/cg27/7eefff7g18/4cg21/76g52/7ffffff7ffffdf9g21/7fffffffdfffffffffdg19/9g10/",
  "bffffffbfff7g11/7g31/dfff77g12/9g23/bg27/bf9fffff9g17/bg45/bg18/48g23/9g28/c8g29/bg41/",
  "eg10/bg35/eg24/bg22/7ffffffag10/eag29/eg10/7g58/7eag22/6eg17/ag333/7feg28/eefffffffff7",
  "g11/76eg22/eg17/eg28/7fefff77g11/5g29/efffffeg17/7g23/6fffffeg197/3ffffddg24/dffffffff",
  "f7g18/d9g15/dfdfff77bfffffbfffffffff7g42/bffff33ag29/efff7fffff7g19/bg11/bffff7bffffbg",
  "12/bg40/3ffffbg23/bg53/b7bfffffbfffffffffbg48/eg22/7fffff7g23/37g23/eg17/eg35/7g36/dg7",
  "1/eg29/dg447/bfdg27/7edffffeg22/bg24/bbfffffffff3fbg33/bbbg35/bg29/bg23/bfffffbg87/5g2",
  "3/75dg15/dfffff7feg45/dg12/3g35/eg23/7g16/dg24/eg35/bg34/1fdfff7g23/b5dg21/37g16/bg119",
  "/dg64/"]

/-- Packed bitset 25 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask25 : Nat := sunMask% [
  "fffffefbaeffffeg16/bffffffeg14/efffffffbeafffffbg22/aafefffffffbg29/bfffffffaffff6ffff",
  "fc8g52/48g46/dg30/bg148/7ffff77g30/effffeg24/dg10/dffff77ef7g50/7ff7g35/ag25/3fbg17/bf",
  "bfffffff3fffbg45/effffeffef7fcg25/ef7eef7f7fffffffffeffffffff6eg21/77ff6f7fff7g14/cg35",
  "/6ffefdf8fffffffeg20/edfffffffffdg12/effffff8g10/bffffffafef7g43/dffff7g10/bc9ffffeg18",
  "/bfaffeg22/bd9fffff9feg15/bfbfffffbg37/bg18/c8g23/9g13/7g14/c8g29/bg16/dff7g23/7fffff7",
  "ffbffeg32/eff7g20/4g23/7ffffffffeg14/8ff7g32/6g58/7eag22/7eg17/bg331/efffeffffeg23/eef",
  "ffffffff7fff7fffffff76g50/7g19/7ffffff7ff7fffffeff5ffffffffeg17/effefffffeff7g14/7g23/",
  "7ff6ffeffeg194/2g30/dfffffffff7fff7g14/c8fffffefefffffffdfdfff77bf3fffaf3fffffff7g47/7",
  "fefffffffeg21/efffffffef7g36/7ffeg56/3ffffbg23/bfffbg49/b7bfffffbfbfffffffbffffffbg68/",
  "ef7fffffffffeg13/3g87/eg11/eg15/dg13/7g15/eg71/dg447/bfdffffeg18/dfff7eff7ffeff6g43/7b",
  "bf7fffffff7ffffffeff7g25/bbbg33/bfbfffffff7fffffff7fff7fffffffffbg23/bfbf7fbf3fffffffb",
  "fffffffffbg29/7g37/5g23/75dg15/dfffff7fff7g43/5fff7ffffffff3fffffbg53/7g17/bg59/bg226/",
  "dfffffffff7g23/7g23/7ffffff"]

/-- Packed bitset 26 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask26 : Nat := sunMask% [
  "ffffffffaeg21/bffffffbg22/baafffffbg33/bbg16/bfbfffffffffbfffffffaffff2fffff00g52/00g2",
  "3/7g22/bg30/3g155/7g29/eg23/dfffffdg135/bg19/bg39/bfbg17/effff6ffffff4g28/dcg22/44g22/",
  "7g23/eg11/57g22/6ffffdf8g29/dg22/effffff8g10/bdfffffag16/bg18/bg11/dffff7g10/bfbg23/bg",
  "27/bf9fffffbg17/bg45/bg18/00g23/9g28/00g58/77g11/7g10/bg59/62g22/76g22/eg12/3g11/7g17/",
  "bg53/ag23/6g353/eg29/eg22/6g72/7ffff77g10/5g35/eg17/3g23/7g23/eg11/bg17/3g11/eg76/bg60",
  "/2g30/dg28/88fffffeg11/dffff7bg58/bffffb32g59/bg16/73g58/3ffffbg23/bg53/b73g15/bffffff",
  "bg11/7g82/bg115/dg29/4g71/5fffff7g441/bfdg23/9ffffbfffffeg76/bbg17/bbg33/bfbg29/3g23/b",
  "g15/bg37/7fffffffffdbdg23/bfffdg24/55g15/dfffffff3g45/dg12/3fffff5g53/3g17/9g41/7g17/9",
  "g226/dg41/dg22/"]

/-- Packed bitset 27 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask27 : Nat := sunMask% [
  "ffafffff88ffff9ag15/b9dffffbeg17/9fffb88fffb99g33/bbg10/baffffbd9fffffffffbf8fffff8fff",
  "f3fffff00g22/8g24/5ffff00fffffcg17/6g16/bfffff9g24/6fffff1fffffffffdfcfffffeg23/cfffdg",
  "25/eg17/eg33/dg29/bf8g29/eg17/dfffffdfffff9g63/bf9g23/eg45/bg23/bfeg27/bfffffbg13/efff",
  "ffeffff6fffff44g22/efffffd4ffff6g12/5ffff44g16/dfffff7eg22/cg11/57g16/7dffff6ffffd78g2",
  "1/dedfffff5g22/effffdb8g10/bdffffbag16/afffffag11/73g11/4g15/bf1fffbg19/9fffff7g17/3ff",
  "fbf1fffbfbg11/9fffff3g15/bg11/bg17/bf9fffffdffff7fffff00g22/c9ffffbg23/00g23/bg16/efff",
  "ffdfffffefffff55g11/0fffffdffffbg11/dg16/9fbffffb7fffd6g12/7ffff66fffd9g17/36g16/affff",
  "fcg10/9f3fffffffff9f2g41/bg23/7fffff2fffffbg17/6g69/dbg16/db9fffdbdfffdg11/df9ffffb9ff",
  "fdf9g34/bfffffbfffffbg18/9fffff9fffffffffdcg23/effffddffffd6g17/4g17/dfffff7g34/ddg30/",
  "eg22/effffff6g17/7ffff6ffffffeg16/77g16/eg11/eg18/6ffff77g10/51g22/abg10/6g17/1g23/77g",
  "22/efffffefffff15g16/71g10/cg22/9g23/9ffffffcffff9dg10/dfffffbg36/dg10/9fffffbffffff2g",
  "10/dg19/dfffffffffdg11/df5ffff89ffffbg10/dffffff3bg28/bffffd51g16/7dffffbffffb32ffffbb",
  "g22/9ffffd7g12/9fffbf8fff9f9g16/33g27/bbg29/3ffff9fdfffbdg16/9bdfffffffffdg11/bf3ffff7",
  "ffffbb9g15/b33g15/bbfffff9ffffbbffffd7dg15/bf9g63/bg41/bg17/bg29/df5g21/dfdfffffffffde",
  "g12/7ffff64g15/dfdg28/eg10/dg11/df4ffff75g298/ceffffdeg16/eg24/dg11/cg40/dfffffeffffff",
  "5g17/efffffffffb8cffffbag16/89g21/bf3fffffffffbbg52/b37g15/bfag33/bfbfffff7g15/bfbffff",
  "f3g23/bg15/bg31/3fffff7fffffffff9adg21/9fbfffdb7fffd7g10/bffffff75fffbg11/dfffffff3g27",
  "/bag16/df1g16/5cffffbbg16/d9g23/bffff3affffb8g10/99ffffbbg16/bg11/bfffff7bg11/cfffff8f",
  "fffbffff915fff9dg16/9fdg21/9fffffb1ffffd9g16/b37g15/bg11/bbffffff5fffffffff9g41/9fbg23",
  "/bfffffbfffbg11/dfbfffffbg27/bfffffdg11/9fbfffbfbff"]

/-- Packed bitset 28 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask28 : Nat := sunMask% [
  "ffafffff88fffffeg22/beg17/dffffe9ffffddg46/bffffbfbg11/ag10/7fffff48g47/dffff48g77/9ff",
  "fffffffdfefffffeg23/cfffdg77/dg31/8g29/eg17/dfffffdfffffdg65/bg23/eg99/bfffffbg19/eg14",
  "8/6ffffdfcg29/dg22/effffdfcg40/ag12/bg11/eg15/bf9g53/dg51/bg19/bfffffdffff7fffff08g28/",
  "bg23/48g59/dg11/afffffdffffbg11/dg23/bfffff6g17/6efffddg17/3g17/eg16/9fbg11/ag71/ag231",
  "/dcg35/6g17/4g23/7g34/dg31/eg29/eg22/eg41/eg11/eg18/eg16/59g34/6g17/5g47/efffffeffffff",
  "dg17/9g64/eg22/bg60/2g54/dffffcdg22/3g29/bffffffdg27/bfag47/dfffff8fffdfdg45/bg30/3fff",
  "fbffffffdg28/dg41/b3g16/bbfffffbffffbbffffdfdg141/bg29/dg35/deg17/6cg46/eg24/efffffdg2",
  "98/cefffffeg53/cg46/effffffdg161/bg65/bg39/bg31/bg15/9adg27/dfffffd7g17/7dg51/bag35/dg",
  "54/bfffffdg16/bg17/bg11/bffffffbg17/9fffffffff91dfffddg40/dffffff5ffffdg17/bg17/bg11/b",
  "bffffffdg135/bfffffdg17/bffff"]

/-- Packed bitset 29 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask29 : Nat := sunMask% [
  "ffafffffaafffffeg15/bffffffbg23/aafffbfbg33/bbg11/bffffbfbg17/affff3fffff00g22/eg29/00",
  "fffffcg40/9g30/1g155/ag29/eg23/dfffff9g89/eg99/bfffffbg13/efffffeffff7fffffc4g29/cffff",
  "eg17/44g22/7g23/cg11/57g17/dffff6ffffdf8g22/effffffdg22/effffff8g10/bg23/bg18/bg11/cg1",
  "5/bf9g53/9fffbfbg45/bg19/dfffffdg10/00g28/bg23/00g40/efffffdfffffefffff77g11/6fffffdff",
  "ffbg35/bg23/66g22/7g17/eg18/3g11/eg71/ag377/eg22/effffffeg22/6g23/7g17/eg11/eg18/6ffff",
  "f7g10/5g35/eg17/3g23/7g23/eg11/bg29/eg22/bg30/eg22/bg53/bffffff2g40/dg18/89g22/7g29/bf",
  "fffddg23/bffffb32g28/9ffffdg19/afff9fbg16/7g59/3ffff9fdg21/bg11/dg41/b7g16/bffffff9fff",
  "fbbffffd7dg141/bg29/dg35/dg19/dg71/cfffffdg298/ceg22/eg36/cg40/dfffffeffffffdg27/bfdg2",
  "2/eg34/bg53/b3g16/bfbg33/bg31/3g39/bg31/7fffff7fffffffff9adg27/dfffffdg18/75fffbg47/ba",
  "g16/dg18/dg53/bbg40/bg11/bffffffbg11/dfffff9fffffffffd55g21/bg30/5ffffdg17/b7g16/bg11/",
  "bfffffff5fffffffffdg131/dg22/"]

/-- Packed bitset 30 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask30 : Nat := sunMask% [
  "g146/3fffff00g22/8g29/00g23/7g22/bg30/1g153/bf8g29/eg23/dfffff9g65/dg23/eg45/bg23/bfeg",
  "27/bfffffbg19/effff6ffffff4g22/efffffdcg22/44g16/dfffff7g23/eg12/7g17/dffff6ffffdf8g21",
  "/dedfffffdg22/effffff8g10/bdfffffag16/bg18/bg11/dg15/bfbg23/9g27/bf9g23/bg15/bg11/bg19",
  "/dfffffdg10/00g22/ddg28/00g52/effffff7g11/7g10/bg59/66g22/76g16/efffffeg12/3g11/7g71/a",
  "g23/eg353/eg22/effffffeg22/6g41/eg30/7ffff77g10/55g22/bg11/eg17/3g47/eg12/5g16/75g10/e",
  "g22/bg30/eg22/bg60/2g30/dfffffffffdg18/89g22/7bg28/bg35/76g28/dffffdg23/dfdg17/7g58/3f",
  "fff9fdg21/9bg10/dg23/bg17/b73g15/bffffffbffffbbffffdfdg17/dg63/bg89/df7g21/dfdffffffff",
  "fdg19/5g15/dg53/df7fffff5g298/ceg22/eg36/cg46/effffff5g29/dg22/89g107/bg33/bfbg29/3g23",
  "/bg15/bg37/7fffffffffdadg21/dfbfffdfffffdg18/75g15/dfffffff3g28/ag16/dg18/5cg22/ddg28/",
  "7eg17/dg59/cg225/dg41/dg22/"]

/-- Packed bitset 31 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask31 : Nat := sunMask% [
  "g152/ccg52/ccg77/dg153/bfcg29/eg23/dfffffdg65/dg23/eg71/eg33/bg19/eg148/6ffffdfcg29/dg",
  "22/effffdfcg10/bdg22/eg30/dg15/bfffffbg49/dg17/dg21/bg11/bg25/dg10/ccg52/4cg71/dg10/bg",
  "35/bfffff6g17/6efffdg18/7eg16/eg16/dg11/dg73/eg23/eg70/bg23/bg65/bfffffbfffffbg180/eg2",
  "9/eg22/6ffffffeg16/7g17/eg47/ddg34/6g17/5g47/efffffeffffffdg17/dg10/dg53/dg83/2g59/cdg",
  "22/7g29/bg173/3ffff9fdfffbg29/dg18/7g23/7g16/bffffffbffffbbffffdfdg123/bg17/bg29/dg54/",
  "7dg15/dg30/eg10/dg19/dg298/ceg59/cg46/eg24/eg17/eg231/bg47/9adg27/dfffffdg18/7dg15/dg3",
  "5/bag16/dg19/dg131/dffffbffff99dfffbg53/dg35/bg11/bbffffffdfffffffffdg89/dg35/bfffffdg",
  "11/dg10/"]

/-- Packed bitset 32 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask32 : Nat := sunMask% [
  "ff89ff89c8efccdeefaaafeg13/8898ag13/8888afdecceffdfdfffc89afccceefa898ffcfccefffffffaa",
  "abff8988ffaeafaf99f9bfffffffaaaaafffffffffd9ff8cc8ffccdeffaaefff89ccbfffffffcfdcffcfcc",
  "ffffffff88c8bfffccffcccfff8cc8bfccceff88f8ffcfcdffffffffbbffff8dc8fffaefbg13/aaeebf88f",
  "9bfff8cef88ccefdcdeffaaefef899dafffffff8e9caffdceeg10/dbfdecceffffffffc8cbfccffef8f8cf",
  "fcfccefffffffaaafff89fcffaaafaf9dfcag13/88fcafff99ff88e8efffffffaaaaef898eafffffffcf98",
  "afddddffffffff9888afdcccffcfcdef9ce8afcccfffa888ffcfecefffffffaaebff8ba8ffaaafaf9fffbf",
  "ffffffaaaaafaafbefffaaefaafaeffefeeg19/aabaafeeeeefffffffbbbbbffffeeffeeeefaefaafeeeee",
  "fbaaaffefeeeg13/effeffaaafeffbfaffffffffaaaaaffafaafff88ffaaeaefceffefaaaaef8b8cafffff",
  "ff8a9fafcfccefffffff8a88afffeeefeeeeef8e88afceceff9e88ffdfddffffffffbafbff9b8affffffff",
  "dffdefffffffaaaaaf8af8affffaeff8f8efffffffaafaeffbfeafffffff88f8ag16/8afdcfcefccfcff8c",
  "f9afcdffefffffffcffdefffffffeeffff89f8ffeeffef99f8bfffffffaafaef99f9afff8bff88c9ffeeff",
  "efafabefabafafffffffaabbag13/8889afdccdefcccdefaeebafcccfef8889g15/aabff898fffaaafffdd",
  "fdefffffffaaabff88f9afff99ffafc8ffeffeffafaaffcffebfffffff8fb8bfcfcdffffffff8f88ffffcc",
  "ffcfccffcf88bfffffff8ff8ffdfddffffffffafabff8f88ffffffffbff8bfffffffaffabffff8bfffceef",
  "99caffdddeefbaafef998eafffffff9d9bbfdcceefffffff988aefdcceefdcceff9d9fbfdfcfef998effdf",
  "dfffffffffbaebfffffffffeffefb9faffffffffbaaaaf98faag13/ddffffaffaef8dfeag16/dffffffffc",
  "cfeefdefcefddfdff8cf8ffccfeef8cf8ffcffcefffffffaefbffcdfcffeeffef9ff8affffffffefaefcff",
  "cafffffff99d9ffdddfffbfbbffbd9fbfffffffd999bfddddffffffffd999ffdfddffddddff9d99bffddff",
  "ffdd9ffdffdffffffffbbbbff9999ffbbbfff99f9ffffffffbbbfbf99f9bfff88ff88cfffeefeffaafaff8",
  "f8cffffffff88d8bfccccffffffff8f89bfdccfffecceff9d99bfceceff8888ffcfccffffffffbbbbff89f",
  "8ffaaafbfd9f8ffffffffaaaabf88f8ffff88ef9cd8efdddfffbaafff99fcafffffff9898afdcccfffffff",
  "f9888afdcefeffeefeffffffffcceefbfeeffdfffefffffffbfabff9988ffbaffafbbfaafffffffbaaaef9",
  "8f8afffcdef88c9efccdfffeeefefa9fdag13/cccdfffffffff8cdafdccdeffccdefdcc9afffffff88c9ff",
  "cfcdefffffffaaebff99c9ffeeefefb9f9afffffffaaebef8ff9afffc8fffccffffddfffaaeaefe9ccag13",
  "/eeeeeffffffff8c8affcccefecccefefeceffdffffa8c8ffeffceg13/abeaffeaefffb9f8afffffffaaeb",
  "afa8f9afff99ffffd9ffdfdffffffbg20/dfddffffffffdf99bfdfddffffddffffd9bfffffffdf99ffffdd",
  "g22/bfbffffdg14/dffdfffff8ef88f8effefeeffefeef8bfdafffffff88faafeefeeffffffff8f8affcfc",
  "efccfcefcdf8affeffefa8f8ffeffcefffffffaafbff89f8ffaaffaf9df8afffffffaafaaf88f8afff99ff",
  "89c8efccdeefabaaefad8cafffffffaff8afccccefffffff8888ffdcfcefdcdcef8c8cefcccfef8888ffcf",
  "cfefffffffaaabff8f8afffabfaff9f8afffffffafeaaf88f8afffffef8acfefcedfefaaafef9b8fafffff",
  "ff9bbfbfcfcfefffffff8affbfdfdfffcedfef9f8fffcecfefaa8fffcfcfefffffffaeaffffb8fffffffff",
  "9bffafffffffaaafaf9bffffffceefc8ffefccdffffeaaefebeeafffffffeabaafccccefffffffc888afdc",
  "cfefcdccefcc88affcceefd888ffffcdeffffffffaafffc988ffeabfaff9ffafffffffefaeafc8f8bfff99",
  "ff88c8efffffffabfaef9b9dbfffffff88ffafcccdefffffff888fafdcccefcccdef8c88afcccfeff88fff",
  "dfdg15/899affeaafaf99faafffffffaaaaaff8ffafff99fff9d9ffffffffbbbbff999dffffffff9999g14",
  "/9b99bfddddffddddff9d99bffddfff99f9ffdfddffffffffbbbfffffffffbfbfbf99f9bfffffffbbbbbf9",
  "9f9ffffc8efcfccefccdeefafeaeff9ddffffffff8cdfefccccefffffff88c8effeeeefccccff8cc8efccc",
  "eef88c8g20/99d9ffeaefeffffeffffffffbaeaef88f8efffc8efffffffcffeefbfbbff8d8fafffffff8c9",
  "fafcccceffffffffc88bffeefefccccfffeaaafffffffcf8affcfccefffffffaeabff8d8affaeafaf9df9b",
  "fffffffffaaaf8cfaafffaaefb9d9ffccfeefbbbbff9d9dbfffffff8898afccccefffffff8888afdcecefc",
  "cccef8c88affcceef8f88ffcfccefffffffaaabff89c8ffffffff9ff8afffffffafaaffccfdffff8efff9c",
  "cefdddeefbbffff9dacaffffffffddeffddccffffffff99ddffddccefddcdefddecefddcfefddccffdfcce",
  "fffffffbbafff999dffbbafaf99fcafffffffbfaeaf99fdbfffffffb9ddffdddfffbfbfff999fbfffffff9",
  "9fdfffdfdffffffff999dbfddddffddddff9d9dbfffffff999dffdfddffffffffbfbfffffffffbbbfbfbbf",
  "fbg13/b9fdbfff88ef89c8ffdddfffbbffff898eag13/cdfcefffffff8989afddcfefcdecef8f88afedeee",
  "f89f8ffcfccefffffffbbfbfffffffffbafef9bf8afffffffabaaaff9f8afffcfef88cfefccdfefaaafef8",
  "98faffffffffabfafcccfffffffff888fafffffffcecfefffffffcdffef888fffcfdfeffffffffaafffaf8",
  "fffaaafafd9ffafffffffaaafafa8ffbf"]

/-- Packed bitset 33 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask33 : Nat := sunMask% [
  "ff88ff88c8efccdeefaaafeg13/8898ag13/8888afdccceffdfdfffc88afccceef8888ffcfccefffffffaa",
  "abff8988ffaaafaf99f9bfffffffaaaaafffffffffd9ff88c8ffccdeffaaefff89ccbfffffffcfdcffcfcc",
  "ffffffff88c8bfdfccffcccfff8cc8bfccceff88f8ffcfccffffffffbbfbff89c8fffaefbg13/aaeabf88f",
  "9bfff8cef88ccefccdeffaaafef898cafffffff889caffccceg10/dbfdccceffffffffc8cbfccffef8f8cf",
  "fcfccefffffffaaafff89fcffaaafaf99fcag13/88fcafff99ff88c8efffffffaaaaef898cafffffff8f98",
  "afddddffffffff8888afdcccffcfccef8c88afcccfff8888ffcfccefffffffaaabff8988ffaaafaf9fffbf",
  "ffffffaaaaafaafbafffaaefaaeaeffefeeg19/aabaafeeeeefffffffbbbbbffefeefeeeeefaefaafeeeee",
  "faaaaffefeeeg13/effeffaaafafbbfaffffffffaaaaaffafaafff88ffaaeaefceffefaaaaef8b8cafffff",
  "ff8a9fafcfccefffffff8a88afffeeefeeeeef8e88afceceff8a88ffdfddffffffffaafbff8b88ffffffff",
  "dffdefffffffaaaaaf8af8affffaeff8f8efffffffaafaeffbfeafffffff88f8ag16/8afdcfcefccfcff8c",
  "f8afccfeefffffffcffcefffffffeeffff89f8ffeeffef99f8bfffffffaafaaf88f9afff89ff88c9ffeeff",
  "efafabefabafafffffffaabbag13/8889afdccdefcccdefaeabafcccfef8889g15/aabff898fffaaafffdd",
  "fdefffffffaaabff88f9afff99ff8fc8ffeffeffafaaff8ffcbfffffff8f98bfcfccffffffff8f88ffdfcc",
  "ffcfccff8f88bfffffff8ff8ffdfddffffffffafabff8f88ffffffff9ff8bfffffffafaabffff8bfffceef",
  "98caffdcdeefbaafef998eafffffff999bbfdcceefffffff988aafdcceefdcceff9d9fbfdfceef988affdf",
  "dfffffffffbaabfffffffffeffef99faffffffffbaaaaf98faag13/ddffffaefaef8dfcag16/dffffffffc",
  "cfcefdcfcefddfdff8cf8ffccfeef8cf8ffcffcefffffffaefbffcdfcffeeffef9df8affffffffefaaf8ff",
  "8afffffff99d9ffdddfffbfbbff999fbfffffff9999bfddddffffffff9999ffdfddffddddff9d99bfdddff",
  "ff999ffdffdffffffffbbbbff9999ffbbbfff99f9ffffffffbbbbbf99f9bfff88ff88cfffeefeffaafaff8",
  "f8cbfffffff8898bfccccffffffff8f88bfdccfffccccff9d99bfccceff8888ffcfccffffffffbbbbff89f",
  "8ffaaafbf99f8ffffffffaaaabf88f8bfff88ef98c8efdddfffbaafff99fcafffffff9898afdcccfffffff",
  "f9888afdccfeffeeeeffffffffcceefbfaaffdfffefffffffbfabff9988ffbaffafbbfaafffffffbaaaaf9",
  "8f8afffc9ef88c9efccdfffeeefef89fdag13/cccdfffffffff8c9afdccdeffccdef8cc9afffffff88c9ff",
  "cfcdefffffffaaebff89c9ffeeefef99f9afffffffaaebaf8ff9afffc8fffccffffddfffaaeaefa9ccag13",
  "/eeeeeffffffff8c8affcccefecccefeccceffdffffa8c8ffeffceg13/abeaffaaefffb9f8afffffffaaeb",
  "afa8f9afff99ffffd9ffdfdfffffbbg20/dfddffffffffdf99bfdfddffdfddffff99bfffffffdf99ffffdd",
  "g22/bfbfdffdg14/dffdfffff8ef88f8effefeefeefeef89fcafffffff88f8afeefeeffffffff8f8afdcfc",
  "efccfcef8cf8affcffef88f8ffcffcefffffffaafbff89f8ffaaffaf99f8afffffffaafaaf88f8afff88ff",
  "88c8efccdeefaaaaef898cafffffff8ff8afccccefffffff8888ffdcfcefccccef8c88afcccfef8888ffcf",
  "cfefffffffaaabff8f88fffaafaff9f8afffffffafaaaf88f8afffffef8acfefcedfefaaafef8b8fafffff",
  "ff9b9fbfcfcfefffffff8affbfdfdfffcecfef8e8fffcecfef8a8fffcfcfefffffffaaaffffb8fffffffff",
  "9bffafffffffaaafaf9bffbfffccefc8cfefccdefffaaaefebaeafffffffeabaafccccefffffffc888afdc",
  "cfefccccefcc88affcceefc888ffffccefffffffeaabffc988ffeaafafd9ffafffffffefaaafc8f8bfff99",
  "ff88c8efffffffaafaef999dbfffffff88ffafccccefffffff888fafdcccefccccef8c88afcccfeff88fff",
  "dfddg14/8988ffaaafaf99f8afffffffaaaaaff8ffafff99fff9d9ffffffffbbbbff999dffffffff9999bg",
  "13/9999bfddddffddddff9d99bffddfff99f9ffdfddffffffffbbbfffffffffbbbfbf99f9bfffffffbbbbb",
  "f99f9ffffc8efcfccefccdeefafeaeff9ddffffffff88dfefccccefffffff88c8effeeeefccccff8cc8efc",
  "cceef88c8g20/99d9ffaaefeffffeffffffffaaeaef88f8efff88efffffffcffeefbfbbff8d8fafffffff8",
  "c9fafcccceffffffffc88bffeeeefccccfffeaaafffffff8f88ffcfccefffffffaeabff8d88ffaeafaf9df",
  "9bfffffffffaaaf8cf8afffaaef99d9ffccfeefbbbbff999dbfffffff8898afccccefffffff8888afdccce",
  "fccccef8c88affcceef8f88ffcfccefffffffaaabff8988ffffffff9ff8afffffffafaaffccfdffff8cfff",
  "9ccefdddeefbbffff998caffffffffddcffddccffffffff999dffddccefddccefddccefddcfefddccffdfc",
  "cefffffffbbafff999dffbbafaf99fcafffffffbbaeaf99fdbffffdff99ddffdddfffbbbfff999fbffffff",
  "f99fdbffdddffffffff999dbfddddffddddff9d9dbfffffff999dffdfddffffffffbbbfffffffffbbbfbfb",
  "bffbg13/99fdbfff88ef89c8ffdddfffbbffff898cag13/cdfcefffffff8988afddcfefcdccef8f88afcdc",
  "eef89f8ffcfccefffffffbbfbfffffffffbafaf99f8afffffffabaaaff9f8afff8fef88cfefccdfefaaafe",
  "f898faffffffffabfafcccfffffffff888fafffffffcccfefffffffccffef888fffcfcfeffffffffaafff8",
  "f8fffaaafaf99ffafffffffaaafaf88ffbf"]

/-- Packed bitset 34 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask34 : Nat := sunMask% [
  "g13/dffffffefeg37/dg13/bffffdefefefbg15/ebffffefefffefefeg13/efag21/eeffffeeefffefefbf",
  "ffffffefffffeg36/eefffebg17/bffffefeg21/eeeg13/eff9fffffcg11/9bg11/bffffdffeg14/effeg2",
  "1/ag16/eeg19/eg26/9g16/e9afffffffffefbfag38/cffffeg17/efefffefefffefafag13/eeag13/eg11",
  "/eg19/efbfafefffeg25/efffffefffefffag21/efffffefffeg13/efeg11/bg23/bg13/bfdg31/bg35/bf",
  "ffffffffdg30/9g10/eeffeffbffbffffffffbffag61/eeg10/efffefdg11/eeg12/efffdg19/afbg31/dg",
  "19/efefdfag17/bfffffafffffbfffdg25/bg15/efeg15/efbg35/bfffffffffcg17/efefffffbg21/eg15",
  "/effdfffffdfffffeffeg20/cffeg35/eg20/eg29/eg32/eg41/eg59/eg26/bg29/bbfbg33/bg28/bbffff",
  "fbg23/bg27/eeffffeg17/eeg34/eeg28/eg23/eeg14/efdfffffdg15/bg11/efdg17/dg19/efffffeg17/",
  "eg185/eg15/eeffeffbg16/eeg17/eg10/eg12/beg21/efffffefffffffffefffffffeeg22/dg29/dg114/",
  "efffffeg17/bfffffeg17/eg41/eg29/eg160/dbfffffeffffeeffffdbafbfffffffffbfbfdg17/dg13/bf",
  "ffeeffffefag15/eeag45/d9ffffddg10/ebffbfffffffebg22/dg11/eg11/d9g17/affffefffffefffbg1",
  "3/eg37/bfbg11/ag23/efffffffffbg11/ag23/bfffffafag15/ag11/bffff9g29/dbg21/ddg12/bffffdf",
  "fffdg33/bg31/dfffffdcffefffffeg14/dffffdfffeg14/effeg14/cffefd9g32/eg63/bfbg33/bg29/bf",
  "ffffafffffbfbg29/effffffffcffefffffffddbfbfffffffedbfbfccffeg35/efffbg15/eabg19/eg45/a",
  "fbg35/eg21/eg23/bfffffefeg32/bg29/bg36/bg10/bbg17/bg11/bfbg27/efffffffffdg29/cg31/bfff",
  "efefffdg49/eg13/effbg10/eeefefc9g11/bbfafeeg35/dg23/bg10/efffefdfffeg19/"]

/-- Packed bitset 35 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask35 : Nat := sunMask% [
  "g13/dg46/dg18/dg77/eg65/eg68/effffffffeg11/dg35/effeg21/eg17/eg19/eg26/dg18/efffffffff",
  "eg42/cffffeg23/efeg21/efeg13/eg11/eg23/eg37/efffffffeg21/eg23/efeg49/bg79/dg41/eeffeg1",
  "7/eg61/eeg28/eeg12/eg23/eg53/efeg145/eg17/efeg27/eg18/dfffffdfffffeg62/eg83/eg41/eg59/",
  "eg296/eg14/efdg33/eg19/dg19/eg23/eg269/eg21/eg15/efffffffeg23/dg437/efffffdg15/bg19/dg",
  "17/eeffffefeg15/eeeg46/dfffffdg10/eg11/eg71/eg23/eg145/eg16/dg52/ddg17/dg70/dffffffeff",
  "eg44/effeg14/cg232/ddg14/bg189/eg203/efffffffffdg65/efeg53/eg13/eg13/eeffefedg14/ag38/",
  "dg64/"]

/-- Packed bitset 36 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask36 : Nat := sunMask% [
  "g86/bg47/bg21/eeffffeg17/eg42/effffeg23/eg23/eeg14/effffffffeg11/dbg59/ag16/eeg19/eg26",
  "/dg18/efffffffffefbg40/cg22/efefffefefffffeg15/eeag13/eg11/eg23/eg31/efffffefffffffeg2",
  "1/eg23/eg13/bg23/bg13/bg69/bfffffffffdg51/bg11/ag61/eg15/efdg29/dg21/bg31/dg21/eg79/ef",
  "eg17/bg45/eg17/efefffffbg21/eg18/dfffffdfffffeg113/eg74/eg59/eg123/bfffffbg23/bg28/eg5",
  "9/eg53/eg16/dg21/bg11/eg19/dg19/eg23/eg185/eg15/efffeg49/eg13/eg21/eg15/efffffffeg456/",
  "effffeeg20/bg37/efffffeg17/eeg46/ddffffddg10/efffbfffffffeg23/dg11/eg35/efffffffffbg13",
  "/eg75/eg21/ag23/bfffffafag15/eg11/bffffdg30/bg21/ddg56/bg31/dffffffeffefffffeg38/effeg",
  "14/cffeg35/eg141/bfbg38/dg10/dfbg13/bg45/bg17/bg65/eg59/eg23/bfffffffeg129/bg11/bfbg27",
  "/eg75/efeg53/eg27/eeffeg15/bfag38/dg40/dfffeg19/"]

/-- Packed bitset 37 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask37 : Nat := sunMask% [
  "g60/dg95/efffffefeg15/eg43/eg27/efeg21/efeg13/eff9fffffeg11/dg17/dg107/9g16/efeg11/bfb",
  "g38/cg28/efeg21/eeag45/efbfefffffeg31/efffefffeg21/eg219/ag61/eg17/dg11/eg93/eg79/efeg",
  "17/bg63/efffffffbg21/eg15/effdfffffdfffffeffeg20/effeg56/eg29/eg192/bg65/bfffffbg23/bg",
  "28/eg23/eg35/eg53/eg50/eg39/efffffeg17/eg201/efffeg63/eg21/eg23/eg23/dg432/effffeg21/b",
  "g37/eg23/eeg224/ag45/bg23/bg23/eg11/bffff9g30/bg21/ddg88/dffffffcg47/effeg14/cffeff9g2",
  "15/dg10/ddg14/bffdg59/bg66/eg37/eg21/eg23/bg118/bbg17/bg41/efffffffffdg65/efeg53/eg33/",
  "edg14/effeg35/dg23/bg16/dg23/"]

/-- Packed bitset 38 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask38 : Nat := sunMask% [
  "g13/dg46/dg95/efffffefefffefefffffffffeg47/eg23/efeg21/efeg13/effffffffeg11/dg17/dffeg",
  "39/eg17/eg46/dg18/eg13/bg38/cg30/eg22/eeg25/eg23/efffffeg31/efffffffeg21/eg23/efeg193/",
  "ag61/eg17/dg11/eg93/eg79/efeg15/eg47/cg17/eg29/eg15/effdfffffdfffffeffeg20/cg38/eg368/",
  "eg59/eg68/eg35/eg39/efffffeg17/eg201/efffeg63/eg21/eg23/eg23/dg432/effffeg21/bg37/efff",
  "ffeg17/eeg224/bg93/eg16/dg29/dg22/ddg22/dg65/dffffffeffeg44/effeg14/cffefddg215/dg10/d",
  "dg11/dffbg167/eg21/eg203/efffffffffdg65/efefffdg49/eg13/eg19/edg14/effeg35/dg40/dg23/"]

/-- Packed bitset 39 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask39 : Nat := sunMask% [
  "ff8fffcfcaefcedeeffeefeg13/efbaag13/cfffffdeefeg13/ceeeeg26/bfaffefafafdffbbfffffffeea",
  "fag10/bfffffbffeeffffefeg15/effeffffefffffffffeeffffffeeg14/eeeefffag17/bffffefeffffeg",
  "16/eeefbg10/ceffccefffedg10/dddg10/dceffdceg40/cg16/eeffffdfcffffffeffdfceg14/cfdffff9",
  "9ffc8e8efffffffeffeefcdcfefffffffefbaaffdddffffffffdcdfefddccg15/ceg21/efebffefeafffff",
  "fffdg11/eeffafffffffffaeefeffefffeffeg19/efffaffeefeg31/eefeeffeeg21/effeffeaffeffbfef",
  "fffffffeebfaffafeffff99ffffffffdg12/bffbfffffffff9fbfffddffffffffdfdg21/dfffffff9g16/b",
  "fbfffb9bffffffffdg20/dfffffaeffdfcffffffffeefeefffffafffffffcff8ag20/cfceg13/ddffeg19/",
  "eeffffedfaffeeffefddf8bffffffffeffefddg11/bf9ffffffffefffffebffag10/beg19/dffdg14/ceff",
  "eg31/eag16/eefffffaf9ffffdfffefc8ffffffffefeeffcffeffffffffdfb8bfffcfffffffffdfdfffffc",
  "cg38/efabffff99g11/cbfffffffefffbffff8ffffdeeff9cafffddeeffeefeg15/9bfffcceefffffffffd",
  "ffffeeeeg21/8g16/aebfffffffffeffeff9fafffffffffeafaff8g26/effdffag26/effeffeffeg14/eff",
  "effcg17/efffffdfffffeffeg32/bfbg18/bfffffffffbbbg62/bbbfffbbbfffbfffffffbg10/bfbffbfbf",
  "ffffffffag11/eg23/eg35/efffffag23/bfffffaffbg14/effbffeffffffd8ffdcfcefdddffffeefffdbf",
  "cefffffffdf98affcfcffffffffdddfffdfefeg14/ceeffffeg17/affff9ddfffaffaffbffaffffffffeaf",
  "efd8ffffffcdefc8c9ffccdfffffefefebffag14/ccdg14/dccdg21/8cg15/eeeffffbebffeeeffffff9af",
  "ffffffeeffffdff9ffffeeg14/eeeeffebeeag29/effeeg22/aeg21/ebeefffbfffffffaefffffffeeefaf",
  "fffbffff99g40/dg41/dg29/bfbffffdg17/dfffff8effffffffefeeffeffefcffdefffffffcffffffefee",
  "ffffffffcffeffcfceg20/ag16/effbfff9f9fffbffafddg10/efffbfdcf8g150/efffffffeeffefeeffef",
  "fbffag11/bfffffefffffffeg23/eeffeg19/eefffffbg11/bffbg21/eeefd9ffffccfffffefeefebefaff",
  "fffffefbeaffdeceffffffffcffefdcefeg38/abfffe9aefffbffbffbg10/efafafd9fdg148/99fff9d9g2",
  "6/df9bg14/dfdfffddddg21/9g18/bg13/bg19/ddfdfffff8ffcffeffcffeffeffefffffdffffffffcffff",
  "ffffdg32/cg32/9g34/cg33/cf9fbffcg11/cdg47/bfffefafffffbfbffdg16/dcfffffffeefffffffccfe",
  "efffffffdffdbfffffffcff8bffcfcefffffffdcffffdcfceg16/eeg19/eafffffbf8g11/aag13/defdfff",
  "f8efff9ecefffdeg10/efefffffffffdefffdddg16/eeeg21/eg16/bfffff9ddfffbafeff9fcag14/9fdff",
  "fffffffddg15/d9dfbfffffffdffdfffffdffffffffdddfffdddg22/99g17/bg11/bfbffbffbg16/dffffd",
  "dffd9ddffdddg10/bffbg25/dddffffddg16/dfffff9g17/bg17/bfdbfffffffffbfbff9g22/eeffefc9ff",
  "ag11/affeg10/cfffeg19/ddfffff8g17/ag11/effffddffefffffffeeffaff8ffff"]

/-- Packed bitset 40 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask40 : Nat := sunMask% [
  "fffffffffbfffefeffffefeg31/efffffffffeg14/eeeeg28/ag11/bbfffffffefffbg19/eeg22/effeg14",
  "/eefffffffeg15/efefffag17/bffffeg23/eeg13/ceffffffffeg11/dfdg11/dg46/eg16/eeffffdfeg11",
  "/ceg26/dg10/efffffedefffffffffeffbg15/eg23/eg22/efefffffeg21/eeg13/eeg11/eg23/eg37/eff",
  "eeg25/eg23/eg13/b9g21/bffbg11/bg45/bg16/bfffffbbbffffffffdg26/aeffdg10/eefeefffffbg10/",
  "aag41/eg19/eefffffdfefffeffefdffabffffffffeffeg16/9g18/eg53/eg79/efeg19/bg61/efefffffb",
  "9g11/dbfffffffeg183/ag35/eg17/eg68/bfbg29/bbg62/bfffffbbbg11/bg12/bg26/eg59/efffffeg47",
  "/eg13/8fffdfdg15/bfceg10/8eg23/eg15/eeg22/effffdffffffffag32/9fbffddg71/bg23/bfbg11/9g",
  "22/eeg14/eefeg39/eg23/eeg21/effeg12/eg21/bg113/bffffffdg23/ag11/effffffffeg38/eg21/bg2",
  "3/bfbfffbg16/eg168/effefeeffefffffeg11/bg13/eg23/efffeg19/eefffffbg14/bg21/eeeffdffffc",
  "cfffffeffefebefbfffffffeffeg15/effffdfffeg38/bffffedeefffbffbg13/efffeg298/8ffffffffcf",
  "feffeffeg14/eg41/eg32/9g72/bg69/efffffffbg28/eefffffffccfeefffffffdffdbfffffffeff8bg14",
  "/effffdcfeeg38/bfffffff9g11/aag21/aefffffdg16/efeg10/eg46/eg24/dffffag34/dg17/9ffbg31/",
  "ddg54/bfbg34/dg113/dg12/bg25/eeffeg17/ag13/eg30/ag17/bg11/effffdfffefffffffeeffaffffff",
  "f"]

/-- Packed bitset 41 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask41 : Nat := sunMask% [
  "ffafffffebefeefeg20/effaag13/eg23/eeeeeg28/affefafaffffbbfffffffefffbg10/bffffffffeeg2",
  "2/eg26/eg14/eefefffag17/bffffeg23/eeg13/dfffefffffeg11/dfdg11/deffdg59/efffffffdffffff",
  "fffdffeg14/eg12/eg15/cdefffffffffeffafffdfdfffffffffefffffffeg15/eeg21/efefffffeeg20/e",
  "eg12/aeg32/efffffffeg33/effeg26/efffffeg17/eg14/dg41/dg74/dg26/eeffdg20/bfffffffcfffeg",
  "22/eg18/eg19/eefffffffafffeffeffdfabffffffffeffeg14/bf9g15/bffeg10/beg73/eag17/efffffe",
  "g13/9g30/bfffeg65/b9g11/dbg11/bffffbg174/ag53/eg212/ag71/efffffag47/effbffefffffffafff",
  "cfdefddg10/dbfcefffffffdff8affcfcg14/dg18/eeeg22/effffffdfffeffag27/edeffaebffceg29/ee",
  "dg39/eg16/eeffffffebffffeffffff9afffffffeefffffffbffffeg21/efefag29/eg26/eg22/eg15/eg2",
  "1/bg113/bfbffffdg23/aeffffffffefeg12/efffffffdffffffefeeg11/effcfeg21/ag29/bffag13/eff",
  "ffffefag171/bffbg11/bfffffefffffffeg23/efffeg19/eg18/bffbg21/eeeffdffffcdg10/ebefbg10/",
  "eaffdeceg11/efdg42/bffffefeeffffffbffbg10/efffbg298/8ffffffffcffeg20/eg41/eg32/9g68/cf",
  "ffbffdg11/dg52/efefffffffbffdg17/efffffffeefffffffccg10/dffdbfffffffcff8bffcfcefffffff",
  "dcffffddfeg38/eafffffff8g11/abg21/bfffffedeg15/efeg10/efffffdg65/dffffaffffffcag26/dg1",
  "7/dffbg10/dfffffdg15/dg54/bfbg28/dfff9fdfffdg41/dfffffdg23/bg17/bg17/bfdbg11/bg47/affe",
  "g10/cfffeg26/ag17/ag11/effffddffefffffffefffaffaffff"]

/-- Packed bitset 42 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask42 : Nat := sunMask% [
  "ffafffefeaefeffefffeefeg38/eeg15/eeeeeg31/efafaffffbffffffffeeffag16/bffeeffffffeg41/e",
  "eg21/ag46/eeffbg10/cfffcfefffeg25/ceffdg59/efffffffefffffffffdg17/effffffbdffede8fffff",
  "fffefffeg13/effafffdg11/dfffffdfdg15/eeg21/efefffffeag20/eeffafffffffffeeffeffefffeg22",
  "/effffffeeg33/eefeg26/eg12/bg17/afefffffdg50/dg65/dg20/dfffffefffdfcffffffffeeg16/dffd",
  "eg20/cfdeg37/eeffffeffaffeeffefddf9bffffffffeffeg16/9ffffffffeg20/beg19/dffdg14/efffeg",
  "31/eg17/effffffffdg20/effeg14/dff8bg13/dfffffffddg38/efefffffbbg11/dbfffffffeffffffffc",
  "fffffeeffffffffddefffeefeg16/bfffeeeeg15/eeeg38/beg10/effeff9fbfffffffffeffag68/eg23/e",
  "g29/eg37/bg29/bbg63/bfffffbbg24/bffffbfffffffffeg11/eg65/eg47/efffffefffffffefffefeeg2",
  "8/aaffffeg16/efeg39/eg10/affbg14/effeg10/defcfd9ffceffffffffeg20/eeg15/dfdg39/eeffffff",
  "ebfffeeffffff9bfffffffeefffffff9ffffeeg14/eeg41/eeg22/ag22/effefffbg30/bg113/bfbffffdg",
  "17/dg15/efffffeffeg13/cffffffefeeg14/cfeeg20/ag29/bffag13/eg173/eeg20/bfffffeg31/efffe",
  "g19/eeg17/bffbg21/eeefd9ffffddffffffffeg13/effffffdeeeffffffffdffffddefeg38/bbfffefaef",
  "ffbffbffbg10/effffffffdg293/cffdffeffcffefffffeg14/eg147/bg106/eefffffffecg22/eff8bffc",
  "feg15/cfceg37/eag37/dffffbffff9edeg32/dg59/bg11/bafeff9fdbg26/ddg27/dg23/dddg22/bbg17/",
  "bg11/bfbffbg19/dfffffdffd9ddffdddg39/ddfffffddg22/bg17/bg19/dbg11/bg50/eg10/dg30/bg17/",
  "ag11/effffddg10/efffaffaffff"]

/-- Packed bitset 43 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask43 : Nat := sunMask% [
  "ff9fffdfdfffffdg39/dfffffdg63/bfffffffffbfbg19/efffffefeg15/efffffffeg35/eg27/efeg21/e",
  "fefbg11/effdfffffeg11/dg17/dg102/9ffff9g10/efffefefcfffffffffefbg40/eg22/efefffefeg21/",
  "eeffag43/efffefffefeg31/efffeg25/eg219/ag41/eg19/eg11/efffefdfffbg11/eg31/efffeg31/dg1",
  "7/efffeg31/eg47/efeg19/bfffefffffffffdg47/efffffffbg13/bfffffffeg13/dfeffddffffddffffe",
  "ffeg20/effeg14/effeg21/dg28/eg17/effeg189/bg65/bfffffbg23/bfbg26/eg59/eg53/eg38/eg11/a",
  "g23/eg39/eg45/dfdfffccdfffffffefefffeg14/ceg16/eg40/eeffffffeffffeeg15/eeg12/eg15/efff",
  "ffeg83/eg23/efffefffffffffbg154/efffffeg23/eg41/ag29/bg176/effffffffeffffeeffefffffeg1",
  "1/bfffffeg31/efffeg19/eeg20/bg21/efffd9ffffddg10/efefffffffffefbg16/dffffdg42/abfffefe",
  "ffffbffbg13/efag303/dfffffdg247/bfbg29/efffffffecg22/efffbffcffeg14/cffeg37/eag42/ag23",
  "/efeg35/eg51/afefffffbg26/ddg15/ddg28/ddffffddg23/9bg17/bg11/bfbg27/dffff9dfffddg71/9g",
  "17/bg32/bg31/cdg14/effeg10/dg24/dfffff9g17/ag11/effffdg23/"]

/-- Packed bitset 44 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask44 : Nat := sunMask% [
  "g150/bffbffefffffafeg23/eeffffffffbffbbfffeeffeg13/eefffffeg14/bfffffafeag20/afeebffff",
  "bfffffcef99fdffdfffffaaffeg13/cefcfffdfeg36/effffeg14/afffffaffeffbfffbf9dffbg13/88fff",
  "ffffdffb9f9ffffffffafffeg13/effafffdfdffffffffbffbbffdfdffeffdefffffffeeg22/afffffaffa",
  "g20/aefbafffffffffbfffbbfffffffeg20/aeffffffefeg20/effefffffffeefeeffabeg20/efffffffbf",
  "fffbg17/afeg149/efffdf9g26/dffdg17/bbfdcfdefccfcg12/eg19/eeg10/efffff9df9bfffffffaefee",
  "g16/9ffefffffffffeg34/bbfdffdefffffefffffffcfffeffffbg26/ag17/affbff8ff9ffffddg14/afae",
  "g14/8fbfffffedg16/ccffeffeg17/bg14/efffffafbg12/dffffffffaffafffffcffffdeeff9dfffffdff",
  "ffebfeg15/bbfffffeeg14/efeeffddg17/beg15/bg14/eff9g11/efaaff9fbg23/eg33/dfffffefeg21/e",
  "feg15/eg58/bfbg17/bbg17/bg44/bfbfffffbbffbfbg15/bfffbffffbffffffffdddg10/eg16/dfdfffff",
  "efffffffffdfffffdccffffcdfffffffffdfcg58/cfffffffcfffffdffffdfffbbg16/bff8g14/bbfbbfff",
  "efeffeg19/eg16/efffbfefffbbffbg13/beeaeg11/efdfdfffdddffffeffeg20/dedg14/dccfeffcddeg3",
  "2/effffffefffffefeffffdfffffffffeffffdffdffffdeffffdfffffffffaafeg22/eefffffffffbffbff",
  "eccefeeddeg14/afag20/affaffefeg15/aeebafbfffffff9g42/dffffffffdffbbfdfddg22/bbg28/bfbg",
  "19/dffdg294/eg13/aaffeg13/bfffffffffeg19/eeffefffffffefffeg20/eg16/bbffbg25/ddffffddff",
  "fffefeg14/effeg15/dffffdccg16/cfeg21/eefffefefffeffffffdg10/efeeffccfcg292/ccefdfdfffd",
  "fdfffffeeeg13/eeg28/cefcg15/efeg28/efeg16/eefeefeffffddg11/effbfbg24/ceg10/bffffffffef",
  "ddg17/eg32/bff9g17/affffeeefffffffedfeg20/ecd8fffdecfffffffffbfffffceceffeffeg15/bag14",
  "/eaafffffeg21/efeafffdfdffffbffff9fdffddffffbbg17/dfffffdfdffffffffbbffffddfdffffffeff",
  "fffffddffeg19/bbag10/bafef99fdbfffffffffefff99g12/ddg26/dffffffffdffffffffdfffffdfddff",
  "ffddg71/dffff9dfff9ddffdddg28/dfdffffffffbbffbfdddfffddg17/bg16/bbg12/bffffffdbg11/bff",
  "bg16/ddg23/efffffdg10/dfffbfffffffceffefffffffddffeffbg17/affffbfffffabffffd9ffbffffff",
  "fafffafa8ffff"]

/-- Packed bitset 45 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask45 : Nat := sunMask% [
  "g156/efffffefeg23/eg17/eg17/eg27/efeg21/efefbg11/effdffffdg23/eefffffdg58/efffffeg12/d",
  "g29/9g14/eg56/eg53/effag43/efffffffefeg31/eeffeffeg22/eg12/bg230/eg37/eg17/dfffbffffff",
  "fefffeg19/efffffffffeg37/dg17/cfffeg49/eg13/dg15/efeg15/efbfffffeg17/dg39/efffffffbg21",
  "/eg13/dfeffdffffffdffffeffeg23/eg14/effeg56/dg11/effeg68/eg23/eg17/eg78/bg65/bfffffbg2",
  "5/bg26/eg41/eg144/efeg39/eg31/eg13/dfffffdddfffffffeg20/dg16/dccg40/effffffeg22/eg12/d",
  "g15/eg43/cg22/bg22/eg23/efffefffffffff9g433/eg13/eeg26/eg31/efffeg20/eg17/bffbg31/dg23",
  "/eg23/dg47/efeg21/efeg301/efdg78/eg305/bg42/bg101/bg19/bg165/dffff9ffffddg29/dg41/bg17",
  "/bg32/bg44/eg40/ddffeg20/ag16/d9ffbg19/"]

/-- Packed bitset 46 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask46 : Nat := sunMask% [
  "g153/bffeg31/eg17/eeg38/bfffffbffbg20/affffffffbfffffffffdffffdg23/cefcfffdfeg62/effef",
  "ffffffffdg17/dg11/bf9g26/effeg23/dg38/afffffaffag20/aefbg23/eg20/aeffffffeg40/eg22/eg1",
  "2/bg19/eg153/dfdg29/dg21/efdg39/eg10/efffffbffbffffffffbeg19/9g53/dg50/ag17/affbg46/bg",
  "23/ccg38/efffffbfbg12/dffffffffaffbfffffcg16/dg23/bffffffeg15/efeg22/bg34/9g11/efbg69/",
  "efeg21/eg17/eg78/bg63/bfbfffffbbffbfbg15/bffffffffbfffffffffddg27/dfdfffffefffffffffdf",
  "fffffcdg76/cg40/bffeg22/eg41/efffbfffffbbg16/befbg16/dfffddg30/eg16/ddg40/effffffeffff",
  "feffffffdfffffffffeffffdffdg63/eeg22/ag22/efffffeg31/bg113/bg24/dg326/bg66/eg16/bbg58/",
  "eg18/dfffffdeg45/efeg21/efffffedfcg298/dfffdg23/eg79/eg147/bg35/effeg20/eefefffffeg17/",
  "eg38/eag28/effbg10/bffff9fdfffdg23/dfffffdg17/dfdg51/baffffffdg28/dg27/dg104/dffffffff",
  "f9ddffdddg46/dg23/bg16/bbg19/dg57/efffffdg10/dg48/affffbg11/d9g10/afffffe8ffff"]

/-- Packed bitset 47 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask47 : Nat := sunMask% [
  "g331/dg77/dg17/dg11/bg257/bg516/dg47/bg71/bg28/dg53/9g204/bg65/bg46/dg30/dg22/ddg76/dg",
  "210/dg143/dg83/bg550/bg83/ddg16/dg41/dg17/dg306/dg707/bffff9fffffddg28/dg17/dfffffdg35",
  "/bg83/dg35/dg23/bg17/9g17/9ffff"]

/-- Packed bitset 48 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask48 : Nat := sunMask% [
  "g156/efffffeg89/eg23/efffbg11/effbffffdfffffeeffeg20/dg58/efffffeg12/dffbg14/bg11/9g53",
  "/dg17/eg53/eg46/eg30/effefffffffeeffeg25/eg12/bg202/dg23/dfffeg59/bfffffffefffeg19/eff",
  "fffffffeg37/dfffffffffefffffffcg53/efffffefffffffdg15/eg17/eg25/dg39/efffffefbg21/eg13",
  "/dffff9g11/effeg15/bg22/efffffdg53/9g11/effag68/eg41/eg78/bg65/bg31/bg13/ddg11/eg16/df",
  "dg22/edffffcg10/dg215/dfffffdffffffeffeg37/dedfeg38/eg29/eg12/dg59/dg517/eg13/eeg47/ef",
  "fefffffffefffeg38/bg58/eg23/dg47/eg23/eg305/dfffffffdg52/eg68/efeg305/dg47/dfffffffffe",
  "fffffffdg41/dg59/dg109/9ffff9ffffddg29/dg59/bg20/bg11/bffbg16/ddg23/eg29/effefffffffdd",
  "g23/ag16/d9ffbfffffffefffafffffff"]

/-- Packed bitset 49 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask49 : Nat := sunMask% [
  "g156/efffffefefffefefffffffffefffffffeg35/efffeg23/efeg21/efeg13/effbffffdfffffeeffeff",
  "dg17/dffeg13/dg23/dfffffdg11/efffffeg12/dg29/9g32/bg20/dg17/cg53/eg26/eg19/efbfeffeefe",
  "g31/eeffeffbag21/eg12/bg206/ag19/dfffeg25/cfffefffffffeg17/dg11/eg27/efffffefffffeg53/",
  "eg63/9fffffffffefffffefeg15/efbfbfffeg39/cfffffdfdfffffffffefffffffbg21/eg13/dffffdfff",
  "ffddfeffeffeffdffeg14/effeg14/effeg21/dfffffdg10/eg17/dg11/eg35/dg59/dg17/eg78/bg65/bf",
  "ffffbg23/bg11/dfffddg11/effffdfcg11/dg39/deefffdfcfffffcg40/eeg37/eg11/ag23/eg15/efeff",
  "feg17/eg41/cfffdfffffcddffffeffefefffeg14/dg16/dcffeg25/dfffefffffffeeffffffeg10/dg10/",
  "eeg12/dg11/dfffefffeg21/eg40/bcfffefffeg13/eg23/eg450/bffffefffffeg18/bffbg37/efffffeg",
  "210/bg10/efffeg13/ebffafffeg65/bg21/efeg11/bffff9g29/d9g21/ddg22/dg18/bbg15/dg13/bg13/",
  "efdffffffddg46/effeg21/eg81/efeg63/efeg53/bg10/dg10/dddg10/dffbffdg35/dffffdfbfffdfdg1",
  "0/bbg51/dg11/dfefeg31/dg25/eg17/ag15/dg30/dg16/ddg11/9fffffdg16/ddg22/d9bg17/bg41/8fff",
  "f9ffffdg30/dg16/dg17/edefffd9ffffefcg10/bg30/eg16/bg16/cdg14/effeg34/ddffeg20/ag16/d9g",
  "22/"]

/-- Packed bitset 50 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask50 : Nat := sunMask% [
  "g156/efffffefefffefefffffffffeg71/efeg21/efeg13/efffffffdfffffeeffeffdg17/dffeg13/dg41",
  "/eg48/dg71/cg53/eg26/eg19/efffefffffeg31/efffeg25/eg219/ag61/eg17/dg11/eg27/eg65/eg79/",
  "efeg15/eg47/dg17/eg29/eg13/dffffdffffffffeffeffeg20/effeg39/dg16/eg29/eg317/effffdg54/",
  "effffdg99/eg39/efeg21/eg201/efffeg62/bdg21/eg23/eg450/bg10/eg18/bg40/eg245/ebffbg91/eg",
  "18/9g29/dg22/ddg22/dg18/bg44/efdffffffdg47/effeg236/dg10/dddg10/dffbg38/dg23/bg221/bg4",
  "7/bg60/cg75/efeg53/eg34/dg14/effeg35/dffeg20/ag16/dg23/"]

/-- Packed bitset 51 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask51 : Nat := sunMask% [
  "g156/efffffefeg23/eg63/efeg21/efeg13/effbffffdg12/dg17/dg58/efffffeg42/9g71/cg53/eg46/",
  "efbfefffefeg31/efffefffbg21/eg219/eg23/eg37/eg17/dg11/eg33/efffffeg53/eg73/efffffefeg1",
  "5/efbfbfffeg57/efffffffbg21/eg13/dffffdffffffdffffeffeg20/effeg39/dg16/eg29/eg192/bg65",
  "/bfffffbg23/bg28/eg59/eg53/eg50/ag23/eg15/efeg21/eg45/dfffffcddffffeffefefffeg14/dg17/",
  "effeg37/eeffffffeg21/eeg12/dg11/dfffeg25/eg40/bdg21/eg23/eg450/bg10/eg18/bffbg37/eg501",
  "/efdg294/dg11/dg11/dffbffdg35/dg23/bg66/efeg75/bg46/dg16/ddg11/9fffffdg16/ddg23/9bg17/",
  "bg41/cfffffffffdg65/efeg53/eg33/edg14/effeg35/dffeg20/ag16/dg23/"]

/-- Packed bitset 52 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask52 : Nat := sunMask% [
  "g156/efffffefffffeg83/eg23/eg15/efffffffdfffffeeffeg20/dg58/efffffeg42/9g53/dg17/eg53/",
  "eg46/efbg39/efffeg25/eg239/dfffeg25/dg11/eg17/dg11/eg33/efffffeg53/eg73/efffffeg17/efb",
  "g63/efffffffbg21/eg13/dffffdg11/effeffdg35/effeg21/dfffffdg40/eg35/dg77/eg78/bg65/bfff",
  "ffbg35/dfffddg11/effffdfdg11/dg39/dfffffffdfffffdg214/effefffffeg32/effeg29/effffffffe",
  "g29/eg12/dg11/dg71/dg496/bg10/eg59/eg501/efdfffffffdg153/eg65/eg225/eg31/dg59/dg30/dg1",
  "6/ddg11/dfffffdg41/dg60/9ffff9ffffdg30/dg46/efdg10/bg64/cdg52/ddg23/ag16/dg23/"]

/-- Packed bitset 53 in the quad geo8r07pos y certificate. -/
noncomputable def certificateQuadGeo8R07PosYMask53 : Nat := sunMask% [
  "g156/efffffefffffeg83/eg23/eg15/efffffffdfffffeeffeg20/dg16/dg41/efffffeg42/dg53/dg17/",
  "eg53/eg26/eg19/efffeg37/efffeg25/eg219/eg23/eg37/eg17/dg11/eg27/eg11/eg53/eg73/efffffe",
  "g17/eg65/eg29/eg13/dffffdg11/effeffdffeg57/dfffffdg10/eg29/eg317/effffdg53/dfffffdg99/",
  "bg105/dfffdfffffddfffffeffefffffeg31/dcffeg29/effffffffeg29/eg12/dg83/dg496/bg10/eg18/",
  "bg40/eg216/bg28/ebffbg91/eg48/dg22/ddg22/dg18/bg16/dg27/efdffffffdg47/effeg103/eg65/eg",
  "66/dg11/ddg10/dffbg38/dg92/eg122/dg16/ddg11/bg46/ddg60/dg57/dg29/efdg76/dg14/eg37/ddff",
  "eg20/ag16/dg23/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R07PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R07PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g4320/"])
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R07PosYMask2
private noncomputable def m5 : Nat := (sunMask% ["g4320/"])
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := (sunMask% ["g4320/"])
private noncomputable def m8 : Nat := certificateQuadGeo8R07PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo8R07PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo8R07PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := certificateQuadGeo8R07PosYMask6
private noncomputable def m13 : Nat := certificateQuadGeo8R07PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g4320/"])
private noncomputable def m15 : Nat := certificateQuadGeo8R07PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo8R07PosYMask9
private noncomputable def m15c450 : Nat := certificateQuadGeo8R07PosYMask10
private noncomputable def m16 : Nat := certificateQuadGeo8R07PosYMask11
private noncomputable def m17 : Nat := certificateQuadGeo8R07PosYMask12
private noncomputable def m18 : Nat := certificateQuadGeo8R07PosYMask13
private noncomputable def m19 : Nat := certificateQuadGeo8R07PosYMask14
private noncomputable def m20 : Nat := certificateQuadGeo8R07PosYMask15
private noncomputable def m21 : Nat := certificateQuadGeo8R07PosYMask16
private noncomputable def m21c0 : Nat := certificateQuadGeo8R07PosYMask17
private noncomputable def m22 : Nat := certificateQuadGeo8R07PosYMask18
private noncomputable def m23 : Nat := certificateQuadGeo8R07PosYMask19
private noncomputable def m24 : Nat := certificateQuadGeo8R07PosYMask20
private noncomputable def m25 : Nat := certificateQuadGeo8R07PosYMask21
private noncomputable def m26 : Nat := certificateQuadGeo8R07PosYMask22
private noncomputable def m27 : Nat := certificateQuadGeo8R07PosYMask23
private noncomputable def m28 : Nat := certificateQuadGeo8R07PosYMask24
private noncomputable def m29 : Nat := certificateQuadGeo8R07PosYMask25
private noncomputable def m30 : Nat := certificateQuadGeo8R07PosYMask26
private noncomputable def m31 : Nat := certificateQuadGeo8R07PosYMask27
private noncomputable def m32 : Nat := certificateQuadGeo8R07PosYMask28
private noncomputable def m33 : Nat := certificateQuadGeo8R07PosYMask29
private noncomputable def m34 : Nat := certificateQuadGeo8R07PosYMask30
private noncomputable def m35 : Nat := certificateQuadGeo8R07PosYMask31
private noncomputable def m36 : Nat := certificateQuadGeo8R07PosYMask32
private noncomputable def m36c0 : Nat := certificateQuadGeo8R07PosYMask33
private noncomputable def m37 : Nat := certificateQuadGeo8R07PosYMask34
private noncomputable def m38 : Nat := certificateQuadGeo8R07PosYMask35
private noncomputable def m39 : Nat := certificateQuadGeo8R07PosYMask36
private noncomputable def m40 : Nat := certificateQuadGeo8R07PosYMask37
private noncomputable def m41 : Nat := certificateQuadGeo8R07PosYMask38
private noncomputable def m42 : Nat := certificateQuadGeo8R07PosYMask39
private noncomputable def m43 : Nat := certificateQuadGeo8R07PosYMask40
private noncomputable def m44 : Nat := certificateQuadGeo8R07PosYMask41
private noncomputable def m45 : Nat := certificateQuadGeo8R07PosYMask42
private noncomputable def m46 : Nat := certificateQuadGeo8R07PosYMask43
private noncomputable def m47 : Nat := certificateQuadGeo8R07PosYMask44
private noncomputable def m48 : Nat := certificateQuadGeo8R07PosYMask45
private noncomputable def m49 : Nat := certificateQuadGeo8R07PosYMask46
private noncomputable def m50 : Nat := certificateQuadGeo8R07PosYMask47
private noncomputable def m51 : Nat := certificateQuadGeo8R07PosYMask48
private noncomputable def m52 : Nat := certificateQuadGeo8R07PosYMask49
private noncomputable def m53 : Nat := certificateQuadGeo8R07PosYMask50
private noncomputable def m54 : Nat := certificateQuadGeo8R07PosYMask51
private noncomputable def m55 : Nat := certificateQuadGeo8R07PosYMask52
private noncomputable def m56 : Nat := certificateQuadGeo8R07PosYMask53

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7, 103001, 93941, 63941, 9964, 38757, 195201, 208511, 94304, 269857, 269586, 106983, 66919,
    112081, 69364, 10164, 243480, 100795, 45212, 10386, 34679, 310422, 208649, 107884, 38906,
    10274, 64526, 79102, 10409, 107169, 124452, 27285, 260732, 266461, 48230, 79059, 49318, 375,
    78995, 68994, 10662, 199579, 189463, 27898, 94777, 193418, 315701, 322426, 11235, 157943,
    70162, 287345, 79382, 53483, 267951, 303055, 259227, 282333, 161289, 104555, 177300, 139360,
    70211, 189486, 235129, 140056, 266515, 64015, 293935, 147159, 124500, 177871, 271402, 95201,
    284654, 180226, 43822, 331614, 109378, 166965, 150492, 300295, 290857, 205665, 360398, 80189,
    180274, 53897, 220349, 104421, 49862, 28325, 68502, 11506, 101630, 266550, 45259, 150689,
    1478, 63287, 107974, 112289, 299054, 45238, 46255, 115834, 95670, 163761, 53833, 266472, 1690,
    158955, 161490, 269619, 12198, 266589, 52856, 44079, 43950, 35250, 79697, 97312, 287238,
    140108, 48901, 28391, 70544, 44781, 44792, 260861, 72788, 71004, 124619, 53910, 240979, 95477,
    112324, 11524, 38971, 124604, 35232, 322470, 330338, 198344, 266693, 112404, 96203, 81015,
    62175, 271495, 71176, 312945, 103628, 43969, 49753, 71805, 2783, 96429, 4030, 196068, 175817,
    97596, 255743, 112474, 44213, 226828, 82281, 30742, 29326, 14709, 382686, 147264, 130337,
    271533, 180516, 376056, 322512, 130367, 268526, 116683, 61856, 266923, 125726, 322549, 206330,
    2637, 115005, 49168, 163919, 126052, 151288, 116244, 44134, 346731, 39722, 43992, 81320,
    372194, 177361, 211844, 13966, 163122, 186923, 180374, 29722, 198577, 164121, 178006, 130095,
    268494, 351025, 199795, 136956, 116104, 333734, 392638, 228161, 169872, 267707, 13542, 322543,
    136655, 140237, 127729, 250184, 39928, 250618, 198186, 326663, 176866, 81925, 81949, 164009,
    71743, 176038, 71343, 308977, 322707, 38280, 67397, 180617, 82233, 83010, 262040, 105446,
    341006, 16698, 188342, 65088, 55023, 17954, 85675, 84749, 147746, 16803, 16818, 55073, 212528,
    50941, 284878, 66819, 15344, 180727, 126271, 118088, 280494, 149239, 316937, 109894, 132407,
    152863, 344190, 55375, 252918, 179412, 56487, 131287, 125005, 424251, 132563, 177482, 140990,
    267731, 132657, 208232, 97347, 14723, 247871, 209024, 82845, 170158, 158439, 252827, 95724,
    113011, 117415, 46349, 38022, 54412, 2873, 48297, 397527, 268603, 303244, 15004, 304708,
    217824, 31164, 113133, 292486, 137144, 290067, 181370, 244308, 226899, 17932, 284859, 262021,
    97833, 300120, 273672, 131843, 40876, 15201, 237135, 176147, 131935, 229949, 4200, 113176,
    50862, 198729, 281034, 152478, 98042, 107487, 73653, 73693, 301935, 270423, 4409, 137351,
    30017, 84827, 267885, 68735, 335627, 270950, 242184, 83641, 35742, 168634, 73919, 46507,
    320189, 14552, 261669, 28635, 189369, 98088, 51050, 319497, 181080, 268698, 221413, 28652,
    267118, 108452, 144212, 362183, 237169, 162345, 241412, 149311, 178159, 262177, 65685, 330376,
    322633, 267136, 190511, 126334, 209356, 294930, 45578, 351021, 54691, 261821, 16008, 178399,
    164744, 97107, 250745, 17514, 261867, 46681, 113517, 294379, 228319, 188561, 62010, 132764,
    131485, 131507, 72732, 67337, 196251, 164809, 50407, 166068, 62198, 266981, 300627, 236760,
    239674, 74358, 233866, 168595, 143201, 117589, 322764, 273047, 117624, 294545, 180896, 164538,
    31252, 194152, 65044, 50800, 221209, 311159, 396672, 322780, 322790, 112825, 105622, 170938,
    268410, 152572, 166376, 84971, 335641, 170966, 161996, 218392, 188532, 237164, 270588, 143535]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [131121, 309139, 17215, 290218, 322354, 221436, 15743, 254998, 181121, 181146, 51117, 116556,
    64252, 158835, 3579, 124768, 85849, 98341, 181619, 4987, 84141, 17586, 322847, 117915, 56496,
    97182, 193837, 17679, 43304, 201473, 117924, 335680, 16286, 62061, 226731, 273659, 303079,
    262287, 206218, 74208, 322693, 284984, 427765, 197788, 408292, 133099, 285532, 237331, 322884,
    262668, 315804, 295411, 427739, 227001, 341362, 171674, 18823, 105893, 353927, 254352, 321767,
    400791, 18900, 322944, 430822, 424814, 425114, 18944, 427357, 218767, 322963, 6007, 383098,
    413448, 201821, 188652, 255351, 201872, 323017, 323036, 323050, 323071, 323078, 341553,
    206952, 432606, 323129, 375499, 247898, 149597, 425087, 383644, 310371, 142468, 201980,
    262948, 267325, 268998, 251277, 368397, 108530, 344503, 47258, 133563, 182374, 374172, 331950,
    331957, 295838, 285057, 110521, 87157, 241528, 138008, 213624, 352329, 19754, 57255, 390206,
    145757, 102478, 87224, 213702, 309613, 393477, 254073, 148824, 223969, 323184, 408808, 124052,
    263222, 145982, 224107, 355685, 410983, 218976, 57502, 321474, 323206, 139694, 323222, 323237,
    323270, 323299, 408072, 182648, 372728, 427546, 133916, 271088, 241154, 336032, 57670, 323356,
    323366, 207276, 358194, 332264, 224296, 20474, 74627, 323414, 87789, 227156, 191540, 323440,
    36984, 32612, 426801, 429898, 426750, 248366, 20863, 323514, 74924, 293161, 296413, 74982,
    323546, 111988, 172343, 352669, 349220, 191799, 58071, 124158, 194788, 372855, 245329, 291410,
    401255, 20995, 256783, 323733, 335275, 191909, 127178, 256802, 323792, 323818, 263822, 384589,
    21105, 7370, 373649, 251847, 422210, 191984, 58272, 323882, 321805, 192007, 424907, 264001,
    119731, 323891, 323923, 267776, 166581, 89117, 432623, 58883, 267516, 385662, 89161, 33169,
    214807, 293019, 324006, 371204, 214892, 389623, 414840, 259316, 75793, 296894, 203276, 296898,
    285568, 75930, 188188, 173360, 89653, 155172, 257270, 424687, 316812, 316816, 328459, 247916,
    385759, 360804, 424379, 324188, 128187, 324195, 225195, 299723, 419787, 155299, 249133,
    155315, 324236, 76262, 349374, 225254, 324259, 363284, 324282, 287309, 168043, 228768, 381102,
    106548, 375604, 162668, 364836, 8453, 336364, 90247, 259468, 329833, 429829, 411117, 59520,
    76520, 372049, 283966, 59549, 292353, 242268, 245936, 76683, 76702, 23226, 336451, 307098,
    184260, 370002, 23423, 59743, 378210, 395838, 203477, 380851, 221807, 339834, 356336, 321040,
    372346, 307201, 247517, 240637, 353270, 320517, 165336, 155860, 307217, 336568, 318615, 59855,
    346239, 174079, 37248, 59964, 184384, 176496, 374422, 276327, 90724, 337577, 187569, 427319,
    203675, 9307, 9322, 328789, 333072, 292263, 350609, 215881, 260449, 328885, 387917, 345557,
    343905, 353329, 307470, 384091, 303445, 297482, 279467, 324425, 184795, 384165, 156412, 99832,
    278690, 405588, 99854, 156474, 289684, 340743]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9938]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 24 30 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9938]
private theorem eq3 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34320, 69638, 56, 10048, 44727, 220080, 208656, 45726, 38817, 10131, 100710, 101051, 48895,
    64451, 311015, 157782, 10114, 10245, 199197, 42544, 34453, 260702, 104324, 52612, 10263,
    38885, 260269, 100827, 42715, 44555, 291002, 607, 115444, 157994, 100756, 320564, 285989,
    115408, 115507, 260145, 43627, 45958, 175724, 61612, 94097, 103027, 53640, 168386, 104522,
    49298, 34608, 311431, 150707, 198630, 61649, 35887, 5300, 187054, 39156, 169513, 34909, 49464,
    205550, 69876, 1229, 114830, 101537, 28519, 136940, 70331, 112205, 52828, 217587, 115678, 900,
    45943, 37777, 10376, 140322, 3741, 94013, 61754, 282186, 209420, 71070, 35132, 115911, 28561,
    199778, 280365, 104473, 388267, 70661, 150746, 80518, 290020, 39562, 104111, 49655, 11742,
    114892, 325010, 280892, 2727, 321394, 3944, 16387, 321163, 279334, 48961, 166244, 201131,
    115996, 43893, 129972, 35103, 11989, 70876, 1761, 1523, 28243, 53804, 205701, 271387, 129914,
    11077, 286031, 220133, 180408, 109492, 3870, 140090, 72821, 200922, 127514, 71598, 255620,
    177264, 54338, 3990, 209109, 261177, 311495, 200189, 291333, 290150, 236595, 82290, 196205,
    389554, 31283, 139499, 126293, 105143, 325187, 95217, 101601, 11711, 150909, 64913, 70621,
    124526, 52896, 27955, 150511, 127705, 12619, 260095, 142846, 239760, 12337, 206261, 2532,
    206289, 266902, 325760, 116699, 81845, 185802, 123321, 235528, 327152, 180355, 180607, 168906,
    97535, 84375, 187088, 316672, 68664, 68440, 377886, 68682, 189165, 54442, 40067, 95885,
    272637, 314995, 103783, 293483, 281677, 351068, 316172, 105426, 116908, 97872, 72426, 372247,
    4253, 4278, 287226, 40322, 310240, 113236, 294828, 14479, 14518, 261641, 67046, 66595, 325744,
    15877, 117855, 261781, 83852, 267717, 312161, 294922, 175839, 117153, 325069, 205785, 273263,
    201436, 270989, 267210, 1249, 163792, 53886, 28367, 35994, 293026, 105257, 70748, 208844,
    123545, 130326, 357351, 101303, 300394, 254691, 12806, 35516, 291636, 67111, 74304, 55625,
    252859, 2814, 67015, 294505, 97695, 140661, 325776, 29929, 127286, 102005, 162173, 118016,
    102085, 127310, 243840, 123411, 223010, 4257, 153249, 73627, 193621, 130812, 278191, 137288,
    285743, 73724, 162283, 170888, 113290, 315738, 4636, 105674, 197707, 198377, 194271, 151853,
    36586, 117074, 250506, 317470, 315100, 144159, 140905, 195724, 162328, 56054, 143566, 304607,
    362139, 313135, 229823, 333775, 61971, 36759, 153414, 15861, 83856, 29137, 41221, 117865,
    200608, 404897, 206116, 153548, 148706, 305005, 267184, 115181, 346815, 237019, 85540, 279427,
    171551, 182000, 262640, 144897, 390829, 18617, 18636, 335789, 133261, 393752, 402749, 335850,
    341432, 423998, 341490, 383624, 213363, 213381, 262866, 390572, 188714, 19842, 114154, 407070,
    244964, 57393, 402052, 401124, 263256, 263311, 118759, 388363, 182631, 305874, 118808, 313447,
    66656, 352459, 325895, 20441, 423694, 241563, 395961, 420347, 323434, 408099, 360552, 292979,
    166495, 227224, 227246, 179654, 119104, 424845, 415281, 318269, 354064, 255205, 21032, 187247,
    355900, 432214, 360607, 37027, 408935, 254191, 296621, 416509, 251926, 352858, 356077, 319775,
    296752, 328231, 326089, 429592, 264181, 391796, 125071, 215028, 59188, 107646, 173344, 76145,
    199059, 120343, 173484, 257295, 22911, 225296, 22912, 297071, 8443, 336346, 309980, 257337,
    51684, 184216, 8869, 76814, 358712, 360920, 395416, 281808, 23443, 173969, 400557, 41983,
    269311, 59993, 9105, 394913, 328723, 246269, 342398, 303468, 227513, 197229, 91340]
private theorem eq4 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [9938]
private theorem eq5 : m4 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9938]
private theorem eq6 : m4 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [9938]
private theorem eq7 : m4 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 66310, 9974, 34393, 305, 78819, 52559, 129, 216, 205402, 94156, 199368, 288, 217456,
    157848, 27081, 37593, 335497, 42856, 277847, 165, 35809, 42758, 11855, 52696, 68247, 139342,
    64156, 615, 94792, 11312, 94468, 79010, 36033, 11550, 125679, 189134, 34587, 66348, 254643,
    39371, 267663, 196013, 151039, 150591, 104080, 34700, 79024, 69860, 34891, 95525, 376018,
    261007, 38141, 166809, 104535, 150850, 101568, 39539, 53748, 104622, 28597, 147425, 49998,
    228049, 220124, 157931, 293984, 103416, 112594, 38180, 272117, 159099, 97562, 107510, 299596,
    66334, 40540, 115925, 136414, 35983, 1630, 108800, 1779, 208205, 44111, 54034, 1724, 11094,
    161361, 266874, 2368, 2408, 123274, 266883, 189697, 68416, 299185, 314972, 142140, 197630,
    13829, 46166, 179453, 48283, 101787, 2095, 13025, 29737, 261203, 255723, 268669, 362056,
    226915, 338119, 96007, 83374, 131954, 50909, 302645, 170372, 418605, 4306, 83555, 218330,
    311179, 117786, 248969, 326681, 4653, 280510, 194241, 250494, 372519, 304891, 151891, 152811,
    164713, 117145, 144323, 181566, 350386, 152919, 291624, 31755, 206818, 117309, 117324, 107560,
    5151, 340100, 43341, 72764, 5905, 311278, 325880, 254738, 41518, 57610, 68854, 323380, 231162,
    326469, 183335, 322328, 196992, 192305, 177731, 337834, 8542, 120686, 326806, 328658, 353170,
    231947, 163304, 232035, 337556, 168122]
private theorem eq8 : m4 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [93897, 26, 66310, 9974, 34320, 34393, 45167, 56, 69638, 157771, 129, 127250, 100800, 10131,
    199368, 48895, 42544, 44727, 208656, 34747, 100710, 233539, 288, 27081, 44555, 79010, 103230,
    301772, 157994, 139342, 66348, 277847, 125538, 129743, 103027, 205605, 68247, 115507, 217456,
    260659, 311431, 199197, 208123, 35809, 391, 161317, 69876, 79247, 94640, 11290, 10961, 150591,
    52696, 94097, 272186, 220124, 267641, 94737, 101537, 95109, 39562, 39156, 104473, 39324,
    61754, 35948, 208205, 317528, 64743, 70663, 299326, 101209, 139359, 34891, 71070, 28561, 5300,
    199778, 272173, 36033, 104107, 37973, 266602, 261007, 38141, 260095, 35402, 150801, 282186,
    12237, 28519, 163792, 39539, 198630, 1714, 129914, 3741, 11923, 142995, 2368, 205895, 2408,
    266883, 12339, 109492, 3870, 46286, 314972, 71598, 272119, 196175, 166809, 46166, 321281,
    179453, 101787, 261203, 55759, 116908, 96007, 304891, 140905, 164713, 113424, 294920, 325187,
    144323, 320685, 65250, 153604, 35887, 40530, 48601, 125699, 35103, 158034, 136414, 53886,
    115885, 101592, 28243, 49977, 208844, 271387, 49655, 11094, 189552, 161369, 49998, 28423,
    12619, 130291, 407889, 123274, 54107, 354384, 142207, 29431, 195677, 117383, 325760, 127514,
    30861, 266730, 327166, 104658, 81892, 197630, 84375, 55625, 280404, 68664, 68442, 97562, 2095,
    2800, 291333, 201131, 270763, 268669, 83374, 142361, 179491, 97937, 170372, 326640, 15248,
    389554, 262093, 142408, 295043, 4816, 140470, 195724, 132160, 148785, 30280, 152811, 117855,
    83852, 312161, 55383, 117865, 291624, 244140, 404897, 31822, 148706, 16084, 267181, 236996,
    201448, 131362, 262237, 63664, 117324, 249604, 72764, 267210, 242468, 244527, 133104, 285549,
    18617, 432045, 400418, 248081, 315159, 369668, 38580, 237603, 369709, 171750, 396841, 288649,
    202075, 234183, 247400, 194572, 390572, 267747, 407070, 402036, 423038, 402052, 207033,
    309617, 146072, 227892, 274632, 41518, 68854, 415383, 20441, 432194, 263496, 404439, 356077,
    325101, 323964, 322328, 415736, 425546, 403391, 363138, 225072, 177731, 173344, 332809,
    364801, 59504, 412875, 8688, 349488, 219487, 174128, 366302, 276357, 423393]
private theorem eq9 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [160684, 34640, 34414, 49238, 199439, 37593, 109173, 67, 10481, 45726, 515, 108278, 178913,
    10335, 103166, 205402, 279563, 94184, 186664, 199387, 34608, 104492, 26931, 139296, 39292,
    148693, 266668, 260708, 10263, 38879, 68277, 37582, 26708, 79810, 228049, 125652, 116127,
    29252, 115868, 260889, 111529, 294120, 229404, 325010, 29492, 180355, 15893, 79132, 34945,
    260794, 28502, 101007, 46124, 101568, 199749, 104622, 95430, 187054, 376018, 388267, 348596,
    317749, 254466, 208860, 111571, 38008, 322492, 3894, 72838, 101303, 194087, 97872, 128693,
    116955, 218330, 244275, 261761, 218129, 290038, 304989, 229101, 97222, 409460, 69284, 189381,
    305739, 57529, 271084, 422300, 429592, 41841]
private theorem eq10 : m9 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9938]
private theorem eq11 : m9 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [52559, 78819, 49238, 37593, 94156, 10481, 216, 515, 42856, 49298, 205402, 10335, 100827, 165,
    260269, 39292, 39371, 311015, 10263, 148693, 52828, 101051, 61612, 34587, 70876, 199749,
    66334, 101568, 1523, 150909, 28597, 962, 376018, 228049, 320048, 35310, 150511, 206284,
    206289, 180355, 279620, 61971, 34945, 150707, 1249, 28367, 53804, 105257, 104622, 388267,
    220133, 294120, 208860, 81070, 206261, 299185, 325010, 127719, 13002, 68682, 13025, 194087,
    314995, 83555, 151891, 261781, 200608, 82753, 117311, 305005, 270989, 85540, 97222, 315773,
    18636, 69284, 379528, 189381, 388363, 182631, 325895, 429592, 215028, 334096]
private theorem eq12 : m9 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [37534, 52559, 160684, 78819, 49238, 109173, 67, 94156, 37593, 10481, 216, 515, 199439, 205402,
    165, 108336, 260269, 199387, 139962, 79132, 26708, 148693, 101051, 157822, 34587, 199749,
    80454, 116127, 10443, 277819, 10335, 29252, 101568, 962, 266668, 208860, 322492, 206289,
    69416, 30919, 279620, 34945, 66334, 35042, 28502, 1249, 80549, 150843, 71044, 376018, 348596,
    317749, 254466, 294120, 206261, 299185, 38008, 3894, 200926, 13002, 40011, 194087, 128693,
    218330, 218129, 97222, 74247, 400968, 409460, 18636, 379528, 354848, 422300, 334096]
private theorem eq13 : m9 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9938]
private theorem eq14 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [26591, 34306, 58, 52559, 65, 208511, 279240, 285431, 27147, 64471, 52612, 536, 26811, 293763,
    157782, 333, 161796, 101049, 69827, 66940, 38815, 94191, 48501, 38923, 94156, 107169, 27293,
    27316, 10376, 103027, 139296, 312787, 27186, 115408, 272001, 112122, 61685, 314921, 79286,
    79300, 104202, 100869, 79922, 258481, 79535, 210894, 150392, 303055, 70108, 266394, 208685,
    38999, 52681, 300224, 157931, 115927, 266491, 259568, 79851, 27567, 70470, 63680, 36019,
    11312, 331610, 115895, 217612, 290011, 53731, 43832, 70255, 79693, 107057, 52856, 124930,
    34974, 104218, 266519, 320048, 150591, 37713, 150673, 222245, 112173, 115656, 163738, 39457,
    11606, 64106, 100976, 293935, 109469, 259362, 317529, 158068, 378797, 70661, 11711, 112289,
    68530, 12177, 1494, 101568, 151057, 136615, 163896, 199717, 290028, 1630, 291518, 72788,
    64931, 52900, 101644, 54034, 35071, 11146, 104535, 254344, 282184, 64788, 147422, 97312, 1415,
    35103, 158908, 52877, 272344, 293878, 271391, 1296, 71070, 112551, 140322, 64913, 53748,
    208822, 95661, 158114, 61723, 150773, 29540, 128771, 314976, 228349, 36244, 13829, 226769,
    166311, 65010, 243601, 14096, 211721, 280083, 250415, 81493, 14254, 330789, 161567, 128677,
    14717, 104578, 221096, 124559, 1891, 127717, 147362, 116699, 29508, 71156, 36217, 326661,
    123321, 193656, 288106, 38224, 101320, 176028, 186359, 220777, 81961, 331657, 44132, 255525,
    185766, 211694, 335558, 211090, 48283, 321163, 308969, 261177, 63372, 101793, 199859, 62225,
    82237, 229479, 163628, 268557, 82290, 82316, 286191, 14139, 400635, 302530, 101884, 152198,
    67446, 80874, 331084, 259184, 158688, 239654, 50613, 17842, 270114, 140645, 14345, 74356,
    229678, 16508, 228250, 44710, 14438, 170279, 294549, 220551, 327205, 65495, 316709, 107222,
    115107, 137405, 30045, 180727, 370708, 415019, 105674, 167185, 194271, 105135, 385186, 47006,
    327216, 15744, 31605, 132343, 218159, 40507, 29184, 194334, 346811, 338199, 107560, 153025,
    270852, 5256, 303087, 206192, 243366, 164809, 189625, 260209, 1873, 116068, 13523, 130337,
    355291, 80669, 210970, 64984, 299185, 321433, 250184, 97480, 180494, 185794, 294416, 2003,
    300400, 84355, 43969, 2775, 82100, 158549, 325264, 268561, 116000, 292467, 223633, 108988,
    167390, 140638, 136787, 180873, 152272, 72297, 143838, 31188, 186406, 261956, 46920, 83245,
    262011, 55094, 36511, 115096, 113252, 16919, 241360, 252798, 267885, 132036, 400142, 72612,
    130989, 408616, 4636, 268414, 45545, 163233, 152572, 15541, 110232, 83665, 4792, 168642,
    30199, 161996, 411342, 85763, 153338, 170480, 4851, 331676, 309139, 30210, 315038, 136876,
    15638, 375463, 304607, 35758, 51073, 15743, 309215, 62380, 69087, 241408, 325744, 312161,
    175825, 144323, 83893, 288264, 131349, 65755, 69256, 302672, 152972, 140544, 113520, 315126,
    200698, 315573, 273633, 150125, 55577, 271428, 167638, 147252, 136631, 188412, 284672, 1867,
    46139, 189312, 136956, 63739, 271551, 294166, 143032, 188241, 267705, 36141, 61870, 254905,
    282490, 250622, 151399, 201608, 201624, 103632, 249728, 337853, 71880, 270763, 101858, 248913,
    30979, 13347, 130255, 130642, 181349, 96734, 113133, 105392, 302337, 268341, 153167, 262343,
    322756, 189772, 152325, 15270, 294801, 15289, 180661, 153288, 300537, 250393, 147806, 137442,
    244337, 67508, 267118, 201368, 83784, 362139, 144248, 15799, 36755, 15861, 190511, 131227,
    171230, 294930, 29164, 190275, 325069, 83926, 117190, 47088, 31759, 250712, 131311, 144435,
    205804, 65268]
private theorem eq15c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [331417, 123872, 266847, 84112, 73980, 261472, 117309, 30498, 124793, 312943, 218176, 97535,
    402519, 82041, 67418, 143071, 159140, 36375, 273367, 320189, 229982, 309216, 144384, 310303,
    84006, 331699, 210811, 299992, 309236, 236972, 148706, 393380, 18225, 218577, 190645, 367240,
    317060, 111440, 139560, 310551, 18294, 316749, 110374, 295203, 287264, 171404, 327433, 407653,
    250888, 190742, 405771, 273906, 331791, 355425, 194436, 98528, 18510, 393686, 262749, 262765,
    287514, 106026, 425408, 409656, 243391, 422849, 209755, 295557, 383624, 149582, 315203,
    206914, 323050, 305405, 427386, 288611, 237505, 325880, 404162, 209857, 379896, 287565,
    234113, 290419, 133461, 171735, 86883, 313386, 263001, 86917, 145512, 255113, 62565, 57089,
    19495, 141259, 256440, 182440, 331957, 432626, 194573, 274437, 19671, 285061, 148188, 269737,
    374736, 206990, 202627, 194598, 358110, 372728, 194616, 20318, 133916, 149641, 191347, 332191,
    251513, 356726, 57717, 32506, 6777, 332233, 309655, 379051, 263470, 332250, 6801, 87667,
    365896, 134000, 224272, 202731, 221768, 106234, 309698, 354891, 296197, 271160, 62682, 186756,
    167691, 221265, 327808, 214223, 306060, 331126, 153801, 235043, 415127, 179147, 355867,
    166487, 274942, 191571, 332352, 354017, 219211, 224596, 408897, 412862, 187247, 315347,
    360607, 332431, 332444, 154318, 332448, 332476, 401326, 248750, 21349, 21361, 424872, 347895,
    355960, 253366, 32900, 367735, 183333, 196957, 259437, 389988, 58363, 333966, 332601, 7729,
    58536, 332639, 254215, 386684, 180070, 278425, 336215, 290474, 382059, 328090, 332666, 330965,
    58715, 330499, 326783, 326016, 306545, 332726, 391330, 358551, 345371, 257163, 154831, 220956,
    323978, 154861, 173131, 341901, 313880, 231740, 347923, 124229, 332764, 296894, 192447,
    311985, 299684, 328284, 215010, 37168, 363181, 155042, 188889, 194850, 412779, 231855, 356786,
    231874, 406499, 316789, 316812, 199077, 332831, 317324, 347287, 328459, 341949, 328480,
    328501, 285162, 361270, 155299, 129289, 257310, 44993, 332864, 332908, 228751, 41898, 225296,
    179024, 381102, 238080, 413900, 368788, 199098, 271189, 173967, 163296, 276187, 76849, 8913,
    8942, 47619, 345464, 339834, 386582, 379253, 121051, 247507, 9037, 161716, 155920, 69159,
    62708, 337558, 23596, 174115, 361804, 370990, 310024, 375565, 384718, 339252, 203675, 257488,
    316656, 410439, 215776, 174245, 174270, 421819, 184536, 234483, 207600, 90951, 365182, 388068,
    384050, 203873, 257561, 333100, 393317, 333132, 33615, 193066, 102855, 428775, 246309, 174366,
    336744, 398139, 330624, 174386, 400283, 431889, 156305, 333155, 297558, 225503, 91297, 394417,
    184853, 197239, 347704, 333203, 331445, 216115, 427684, 9511, 165490, 402596, 165921, 197428,
    24234, 412935, 179901, 314364, 415225, 246414, 121662, 420145, 286773, 333241, 187394, 156607,
    315436, 359503, 333264, 114764, 333283, 168824, 38704, 333305, 189431, 429179, 265128, 379985,
    385842, 321587, 225724, 232605, 307930, 350692, 134217, 290583, 126758, 45081, 406674, 146326,
    301304, 415567, 307962, 265260, 366546, 77788, 378256, 299834, 259135, 299851, 134484, 240544,
    399389, 368222, 326286, 175061, 232870, 258088, 333327, 333337, 343665, 134977, 221914,
    204577, 157057, 42398, 333391, 240331, 162871, 333392, 411997, 412006, 78467, 315532, 277309,
    61013, 308318, 216887, 175150, 421876, 308344, 333429, 333450, 185422, 432648, 392008, 298337,
    260025, 235957, 386022, 285954, 333478, 93026, 298428, 271257, 319114, 432668, 135520, 93127,
    100330, 428983, 240694, 265963, 25964, 25971, 125469, 252633, 329421, 350754, 354173, 267603,
    394173]
private theorem eq15c450 : m15c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0,
  1) c15c450 = m15c450 := by decide +kernel
private noncomputable def c15c900 : List Nat :=
  [248547, 331574, 61288, 226219, 333594, 333615, 52473, 61404, 414725, 163023, 333642, 147004,
    379394, 136053, 333676, 284547, 333689, 138687, 429661, 136134, 432676, 333708, 129125,
    359569, 399614, 93850, 384542, 271299, 93862, 373515, 326367, 157682]
private theorem eq15c900 : m15c450 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1,
  0, 1) c15c900 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  ((c15c0 ++ c15c450) ++ c15c900) = m15 := (fastChain (fastChain eq15c0 eq15c450) eq15c900)
private noncomputable def c16 : List Nat :=
  [26, 63941, 100630, 69638, 48165, 34320, 48222, 34409, 26936, 266343, 301595, 78819, 108724,
    103018, 310422, 38904, 45726, 34453, 269596, 79102, 107033, 260269, 298924, 94013, 115368,
    66320, 10114, 64451, 61612, 383, 165, 49238, 38885, 68252, 311015, 125484, 247938, 10048,
    66919, 34700, 64156, 316917, 271469, 53640, 607, 45958, 45870, 168415, 79341, 69872, 48185,
    235397, 45943, 186580, 48866, 285624, 311439, 139902, 240987, 199585, 139035, 53964, 53676,
    150689, 180274, 220133, 53808, 95109, 70748, 109388, 49111, 80298, 161432, 270393, 11469,
    40540, 300286, 300569, 53920, 129958, 1572, 80518, 95217, 115919, 1779, 280365, 79697, 70876,
    1455, 150909, 124619, 28275, 28141, 39720, 125248, 293611, 95003, 35983, 163792, 1437, 28391,
    124526, 95525, 44111, 266874, 12777, 201643, 151448, 4080, 136976, 220811, 206609, 168573,
    229539, 139499, 167178, 390695, 242184, 17215, 65663, 262144, 229783, 262191, 181600, 287256,
    44352, 117338, 43893, 1249, 124604, 1761, 70544, 95506, 129914, 1229, 220400, 382686, 351039,
    130326, 266693, 254927, 206261, 266902, 375454, 325760, 357351, 200922, 299392, 45474, 84375,
    279334, 3990, 314995, 13309, 130230, 272980, 144006, 170388, 344125, 111655, 164282, 285757,
    46972, 250678, 83612, 50987, 333759, 250506, 67521, 3326, 41152, 131068, 132204, 162328,
    56054, 271627, 63458, 40387, 221428, 152025, 50257, 333775, 98201, 105770, 341035, 56118,
    97009, 211153, 17450, 190551, 97062, 241078, 123918, 96073, 223471, 144495, 85499, 5151, 5270,
    322825, 315068, 50409, 153640, 267663, 150707, 70621, 79654, 107309, 260095, 292423, 189660,
    199823, 81066, 268526, 130368, 80744, 252827, 117402, 12923, 116256, 72931, 179428, 158331,
    321281, 38280, 199910, 180617, 13106, 290150, 73006, 303161, 2987, 97596, 272637, 29008,
    81471, 149948, 31077, 142156, 109757, 36491, 162283, 309073, 368311, 315736, 151853, 67046,
    117072, 239729, 28635, 3343, 131177, 55272, 117112, 153414, 15877, 83856, 51102, 153486,
    123821, 64242, 200608, 397864, 294692, 322248, 132657, 267177, 363963, 105823, 152983, 98356,
    159564, 136921, 5110, 85540, 230329, 5976, 325861, 188652, 213363, 425779, 315253, 274298,
    323105, 256363, 86911, 268968, 391643, 391658, 241517, 333802, 333812, 138008, 352411, 182631,
    305899, 208345, 325895, 194714, 323366, 195620, 313538, 325909, 20503, 323715, 355900, 44968,
    256821, 385520, 263865, 7582, 287116, 405991, 21668, 253686, 364678, 88818, 333971, 88953,
    334004, 382087, 89122, 382804, 385662, 154814, 293019, 89227, 422658, 313865, 107646, 259337,
    76077, 173929, 353170, 219454, 246047, 336521, 360920, 342244, 370069, 41983, 184384, 121149,
    59993, 385154, 314242, 90713, 360088, 316518, 368005, 410465, 382302, 203956, 342398, 334141,
    225453, 232337, 297610, 42012, 92531, 204426, 265542, 156937, 371960, 377077, 406350, 363611,
    161185, 239096, 141765, 314726, 239183, 319166, 141821, 204901, 330778, 330886, 233301, 93467,
    66249, 227714, 423463, 26246, 136123, 226428]
private theorem eq16 : m15 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 38757, 195201, 260688, 34679, 79169, 43627, 42544, 34624, 260710, 10407, 317028, 100710,
    104324, 124470, 27306, 27724, 317000, 266461, 49298, 611, 157994, 272134, 169466, 277832,
    34587, 160791, 107974, 351626, 150671, 112081, 107884, 94468, 10333, 315701, 266472, 28561,
    208205, 34945, 64753, 68502, 900, 3699, 46255, 28243, 64894, 140108, 205701, 11420, 112324,
    11506, 63209, 11077, 27458, 158439, 56283, 186391, 252859, 68682, 270196, 147781, 166376,
    36715, 62394, 199982, 39381, 150744, 35232, 1523, 48909, 45390, 44065, 293892, 39562, 44792,
    49655, 13420, 30742, 39665, 330338, 109624, 81015, 130367, 101137, 228161, 46768, 379819,
    3877, 409989, 291636, 285692, 180355, 117415, 151280, 168906, 103628, 346731, 49753, 185785,
    316672, 48961, 236546, 236611, 222276, 284870, 260291, 4409, 190168, 170439, 14518, 316937,
    36586, 73919, 261671, 140905, 55981, 304591, 255954, 31641, 164713, 164368, 30316, 267136,
    152863, 325187, 67592, 286280, 17586, 131507, 256221, 309376, 241476, 391682, 118759, 124124,
    333907, 189392, 401255, 255205, 231192, 119602, 326549, 192007, 424907, 263946, 290490,
    323990, 396163, 372478, 321040, 59964, 269311, 410419, 350316, 328723, 405588, 410512]
private theorem eq17 : m16 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [111265, 63058, 45167, 157745, 78802, 111819, 43625, 26788, 266461, 94374, 260710, 551, 157917,
    198428, 260688, 124470, 148641, 63168, 210740, 27724, 48199, 94708, 104078, 94066, 27306,
    69357, 266472, 79752, 104324, 39214, 196423, 10333, 10351, 10625, 160791, 68502, 107974,
    43963, 49298, 11077, 13152, 126093, 166376, 218124, 36715, 272134, 208112, 330956, 294005,
    49899, 150744, 96110, 158253, 108877, 104606, 28561, 95564, 63209, 150421, 272025, 63185,
    228149, 158439, 178066, 103696, 36584, 177425, 31641, 123839, 131321, 3566, 103503, 35403,
    68378, 300357, 39381, 70962, 53886, 125761, 150886, 48909, 11836, 205701, 45390, 299082,
    39149, 103324, 151048, 44792, 205878, 35155, 10987, 39665, 116034, 109624, 45417, 180522,
    101137, 147352, 39911, 12387, 3877, 280983, 253905, 29590, 285692, 180355, 176866, 346731,
    54496, 211874, 169755, 29831, 136561, 254928, 284720, 49820, 111428, 200382, 116795, 273433,
    73919, 55981, 105730, 304528, 166060, 304591, 313127, 55310, 319352, 36749, 30316, 84020,
    294353, 147868, 199982, 65738, 131447, 131507, 226731, 256221, 313333, 432700, 368443, 171893,
    333907, 142556, 335174, 202714, 69513, 255205, 251730, 119663, 321536, 263946, 323990, 334549,
    66218, 404803, 246995]
private theorem eq18 : m16 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [285607, 63058, 34349, 37619, 267986, 260688, 34679, 79169, 43625, 272134, 487, 45840, 26788,
    123, 27724, 198428, 78899, 148643, 11000, 104078, 272235, 281614, 69728, 27254, 27306, 169466,
    53618, 277832, 330956, 101526, 103503, 158253, 80235, 193332, 129137, 69871, 160791, 150886,
    27456, 109403, 150492, 64753, 64894, 13160, 197671, 334341, 208112, 96110, 136445, 1613,
    44780, 311091, 28599, 63209, 12088, 64081, 299168, 54303, 268293, 126093, 167261, 177425,
    31641, 36728, 30316, 334357, 199982, 65738, 43675, 10351, 70887, 294005, 35403, 35904, 39381,
    150744, 70962, 94621, 11837, 45390, 299082, 39149, 205878, 66785, 43963, 35155, 10987, 105301,
    303952, 28738, 39665, 330339, 12688, 228161, 12387, 409989, 280983, 29590, 180355, 13780,
    185785, 101185, 187424, 233688, 127566, 2970, 73019, 243802, 254930, 123638, 4341, 190168,
    31333, 365509, 170439, 243928, 14518, 55155, 200547, 55981, 105730, 17196, 304528, 397886,
    179596, 164713, 281063, 319352, 164368, 325191, 153446, 84020, 304963, 3566, 260098, 164423,
    213394, 87097, 351706, 315302, 385097, 415182, 335002, 326549, 154625, 119860, 346473, 398929,
    154749, 197031, 289431, 366337, 328723, 203715, 193021, 204125, 69314, 370404, 334310, 277505,
    66218, 204949, 141827, 404803, 125111, 416222, 271318]
private theorem eq19 : m16 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [7, 38757, 34349, 195201, 205402, 34679, 79169, 43625, 42544, 10407, 45840, 317028, 100710,
    104324, 27724, 266461, 272235, 157994, 175755, 193332, 272134, 69728, 277832, 281614, 34587,
    10443, 169466, 103503, 107974, 266472, 44780, 166967, 150671, 94468, 34945, 10351, 64753,
    63308, 11077, 10987, 900, 335504, 53833, 233647, 70704, 1724, 61633, 27456, 150492, 268088,
    303952, 252859, 268293, 241220, 236595, 270196, 4409, 36728, 299583, 153605, 294005, 294021,
    199243, 96110, 35232, 80235, 48901, 11837, 293892, 54022, 311091, 28599, 853, 116034, 81015,
    180522, 12688, 228161, 46776, 379819, 127729, 409989, 72821, 320650, 180355, 151280, 180607,
    168906, 185785, 237045, 68664, 2793, 46847, 236546, 71860, 41033, 222276, 31333, 170439,
    14518, 316937, 295053, 140905, 167261, 164713, 267136, 152863, 325187, 153446, 334357, 304963,
    65738, 233818, 103841, 260098, 164423, 375869, 213394, 251216, 248330, 351706, 251431, 118759,
    333907, 189392, 142556, 323380, 335002, 255205, 251730, 231192, 326549, 192007, 119663,
    321536, 154625, 366031, 275437, 398929, 154749, 396163, 296852, 389623, 197031, 120971, 59743,
    432712, 192968, 328723, 405588]
private theorem eq20 : m16 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21c0 : List Nat :=
  [100630, 45167, 48165, 34341, 63058, 34409, 269596, 63970, 34624, 111507, 26936, 43625, 111819,
    114841, 26788, 38904, 10048, 310422, 128538, 267986, 198428, 298924, 63168, 78899, 241176,
    66919, 311015, 208112, 10351, 10114, 38854, 193332, 129137, 49298, 285624, 52568, 260688,
    69871, 27306, 34700, 10312, 34941, 148641, 316917, 104078, 139925, 247938, 168386, 271469,
    10754, 708, 161481, 64894, 43858, 111298, 285646, 210740, 148663, 79341, 168415, 114857, 607,
    317001, 211432, 217477, 37767, 35904, 383, 69357, 311439, 266411, 402487, 298968, 10898,
    103503, 39149, 260969, 27724, 330956, 300569, 68252, 27514, 63209, 196423, 160878, 39599,
    80298, 11235, 186665, 303800, 160791, 163792, 95217, 115939, 299082, 220384, 109388, 409794,
    139039, 112518, 1572, 158253, 28141, 412978, 315595, 39412, 188175, 129958, 49899, 261020,
    70962, 68502, 28391, 80474, 43963, 53676, 49111, 109403, 70236, 53964, 150744, 96110, 136445,
    150886, 36001, 129914, 199585, 136395, 300254, 10987, 35310, 220133, 11621, 159031, 112284,
    266579, 158232, 45390, 44111, 205878, 13718, 151081, 270010, 127793, 13152, 206609, 95459,
    80518, 70876, 1523, 300286, 95564, 35155, 105301, 82804, 282426, 81100, 280983, 37947, 159019,
    164007, 268293, 2880, 180617, 103350, 236611, 136677, 211874, 72047, 107366, 136714, 254928,
    103725, 261115, 158668, 109757, 14978, 168573, 126093, 190042, 236793, 17864, 82550, 170388,
    153302, 309073, 285757, 36558, 31339, 46972, 197671, 334341, 65663, 304577, 197508, 179596,
    229781, 83992, 294353, 199982, 201437, 144495, 72690, 261491, 267663, 35403, 68378, 39381,
    287238, 53997, 1613, 11989, 112311, 95417, 44780, 29298, 28285, 1330, 66785, 415803, 189967,
    243149, 45417, 266693, 180522, 228149, 322519, 299168, 142832, 198292, 268522, 209051, 12387,
    178066, 72852, 117402, 29590, 180355, 67372, 222616, 304215, 348651, 362086, 198198, 293611,
    161897, 222854, 291538, 242324, 101386, 104711, 2987, 136475, 329628, 376124, 96519, 175893,
    143114, 209186, 397527, 72254, 44877, 291016, 162137, 72315, 131697, 282550, 97726, 17887,
    97747, 159255, 111655, 253930, 304806, 166356, 151748, 368311, 68735, 67046, 36584, 73919,
    200532, 28635, 131068, 55925, 218394, 151891, 105730, 17196, 304528, 209679, 177425, 281063,
    341035, 401985, 97009, 140496, 56475, 261821, 65738, 123918, 3566, 102349, 112896, 294005,
    300357, 124604, 94621, 35260, 54022, 150924, 39665, 330339, 149120, 12650, 294056, 109492,
    104654, 101648, 81066, 69009, 169827, 62154, 308896, 130368, 80744, 252827, 71570, 81845,
    95724, 45474, 13780, 71789, 68442, 55635, 304236, 39730, 233688, 71951, 373566, 147327,
    175907, 140171, 81471, 123638, 255324, 12506, 284819, 310751, 286677, 83087, 270143, 130681,
    181657, 166842, 303276, 31221, 15173, 164555, 4341, 175940, 167488, 326680, 229539, 365509,
    55146, 177281, 151872, 239729, 84955, 200547, 143515, 189893, 29078, 195724, 397886, 66610,
    131177, 152770, 50271, 117112, 55310, 319352, 179394, 83856, 17313, 325191, 152885, 102273,
    327322, 206760, 62416, 84020, 56217, 181600, 105191, 153555, 30493, 105823, 305005, 103843,
    388286, 85499, 84218, 362207, 286992, 113574, 138894, 117354, 212890, 218622, 262490, 113667,
    327443, 331760, 86157, 282829, 133010, 356878, 230329, 209729, 105934, 105953, 105981, 427357,
    5976, 240831, 188652, 256363, 268968, 401089, 391643, 368419, 368443, 87097, 241517, 333802,
    248330, 305899, 66651, 256580, 142556, 335174, 214008, 20361, 313498, 32517, 313542, 202714,
    390435]
private theorem eq21c0 : m15 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1)
  c21c0 = m21c0 := by decide +kernel
private noncomputable def c21c450 : List Nat :=
  [230928, 74793, 270292, 197306, 74911, 195954, 256821, 346625, 119663, 321536, 423252, 387808,
    364678, 58658, 334746, 21981, 334004, 89056, 214687, 323965, 119860, 306622, 346473, 296748,
    229186, 173143, 293019, 89227, 356150, 323990, 128126, 376664, 51570, 363258, 245800, 76200,
    235066, 326136, 76430, 173929, 219440, 432724, 413559, 364883, 173995, 184278, 322414, 121071,
    413586, 243062, 41930, 41983, 410408, 361380, 23632, 215747, 366379, 193021, 300035, 204125,
    207715, 225453, 324424, 320542, 373807, 42012, 174501, 412811, 196395, 354898, 121682, 318846,
    430528, 100109, 77693, 425362, 134412, 160194, 77800, 229227, 204426, 265542, 430410, 269465,
    146616, 157043, 298222, 240313, 317249, 157091, 78460, 78521, 334549, 350110, 185425, 426880,
    217091, 188096, 242710, 373407, 277505, 176771, 204901, 330778, 350219, 407522, 337369,
    404803, 411800, 233432, 175612, 26477, 389089]
private theorem eq21c450 : m21c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0,
  1) c21c450 = m21 := by decide +kernel
private theorem eq21 : m15 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1)
  (c21c0 ++ c21c450) = m21 := (fastChain eq21c0 eq21c450)
private noncomputable def c22 : List Nat :=
  [111265, 26, 285609, 266343, 69638, 157745, 48222, 69653, 42935, 260710, 45726, 103018, 252743,
    48199, 63597, 64451, 38885, 66320, 94374, 236381, 48888, 27244, 61612, 69872, 10333, 53640,
    249562, 235397, 112081, 111546, 108724, 487, 39214, 39447, 150421, 260269, 125484, 61757,
    266472, 108877, 280365, 833, 42662, 27577, 272025, 270393, 193967, 66490, 12540, 31077,
    142156, 162328, 218124, 271627, 63458, 4898, 31641, 36715, 244158, 287248, 124470, 49238,
    34920, 66472, 95003, 1455, 125761, 48909, 70544, 70621, 1229, 150689, 196482, 299392, 166808,
    125248, 29831, 136561, 103696, 284720, 49820, 111428, 149948, 116795, 116448, 73806, 83612,
    62327, 164364, 212593, 178380, 123839, 267177, 131447, 35806, 256221, 269697, 213363, 432700,
    202030, 114354, 385520, 335321, 263865, 7582, 21668, 422039, 328214, 339016, 156937, 138957,
    33946, 141765, 431740, 375586, 129654]
private theorem eq22 : m21 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [111265, 20, 93896, 285609, 93909, 37534, 161221, 38769, 157745, 45726, 63597, 48199, 111546,
    42935, 260710, 109208, 34501, 157843, 252743, 53618, 211491, 80, 69653, 125567, 64039, 45791,
    44632, 39214, 78799, 34588, 281606, 123190, 205862, 36719, 125484, 61612, 48230, 487, 61757,
    261036, 69445, 79722, 101202, 150823, 108877, 317043, 158629, 169755, 29831, 136561, 103696,
    12520, 149948, 137459, 212593, 178380, 30312, 123799, 261781, 178211, 244158, 105219, 131447,
    35806, 131485, 422039, 42471, 125111, 246995, 396359, 302966]
private theorem eq23 : m21 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 43547, 285607, 266317, 37534, 161221, 69653, 111546, 157745, 26635, 78799, 80, 63599,
    42935, 108724, 48222, 66320, 266343, 64451, 49238, 317039, 157843, 139062, 44632, 205862,
    48888, 242096, 27244, 37627, 487, 64156, 123, 249562, 211491, 125567, 11000, 53618, 408045,
    108877, 125484, 94009, 281606, 300300, 205568, 107022, 196415, 64039, 61757, 150823, 206227,
    80235, 38119, 111528, 179057, 107139, 163714, 272025, 53808, 81234, 107317, 73019, 73790,
    102212, 212593, 36715, 162366, 30316, 69728, 107110, 70887, 101567, 1455, 70621, 199730,
    61633, 317043, 42662, 303952, 46720, 101142, 179358, 54303, 321281, 178949, 40034, 73006,
    158629, 169755, 222876, 29818, 243802, 12540, 139422, 149948, 142156, 188531, 132204, 63453,
    113435, 153379, 369551, 46590, 273568, 97062, 137570, 30436, 131446, 98425, 251061, 269697,
    432086, 334991, 345076, 385521, 335321, 425205, 431740, 141827, 125111, 422506, 138714]
private theorem eq24 : m21 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26, 285607, 69638, 37534, 266343, 37619, 161221, 139062, 80, 48222, 78799, 63599, 108724,
    103018, 111546, 45726, 79102, 66320, 78819, 123, 64451, 157843, 61612, 487, 64156, 53640,
    11000, 108877, 235397, 180274, 281606, 186580, 53618, 189494, 94013, 61757, 95109, 206227,
    80235, 280365, 150492, 200358, 260269, 205599, 49238, 61633, 188156, 45943, 53808, 189660,
    96240, 3990, 101185, 279322, 66490, 73019, 29008, 142156, 212593, 36715, 30316, 124470, 69728,
    69872, 70887, 35983, 1437, 1455, 123211, 28123, 70621, 199730, 161432, 303952, 292423, 12688,
    299392, 54303, 185777, 321281, 71804, 73006, 166993, 2970, 302598, 217677, 304026, 243802,
    12540, 31077, 144006, 250678, 83612, 62327, 55981, 132204, 162328, 4898, 105770, 369551,
    229989, 46590, 64242, 212419, 294692, 97062, 322248, 30436, 233818, 267177, 260098, 98425,
    251061, 213363, 202030, 345076, 335321, 263865, 58924, 328214, 360920, 370039, 155893, 162723,
    418266, 425205, 203956, 297610, 92531, 378668, 141827, 125111, 138714]
private theorem eq25 : m21 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [267828, 111283, 100630, 37534, 48165, 78799, 80, 48222, 34349, 34409, 93972, 37627, 139062,
    161221, 266343, 269596, 267986, 111507, 34446, 160723, 100700, 49238, 78819, 34521, 10048,
    78899, 241176, 66320, 34679, 487, 64451, 27306, 198428, 111546, 49298, 129137, 123, 52568,
    157843, 316917, 104078, 161481, 193332, 45840, 66919, 68252, 139971, 43858, 114857, 310144,
    310718, 45870, 235397, 148663, 80235, 69357, 402487, 607, 10898, 211491, 298968, 11000,
    199201, 311015, 281606, 27724, 103503, 196006, 240979, 285696, 61633, 46017, 53618, 1473,
    53676, 300300, 48854, 317560, 69728, 53964, 64894, 1779, 39149, 311060, 180274, 163714, 80518,
    71005, 109378, 34987, 35155, 109403, 150492, 39599, 70887, 158253, 66785, 199585, 115678,
    334906, 11235, 160791, 300357, 96110, 158232, 1613, 70876, 300569, 206227, 70569, 150511,
    304026, 61757, 129958, 294021, 53833, 61698, 53997, 11989, 1455, 115939, 299082, 79654, 44752,
    10987, 45417, 268293, 185777, 2873, 73019, 220811, 267037, 279894, 29008, 142156, 200358,
    206609, 170388, 111655, 305032, 73790, 197671, 65610, 67046, 233777, 351651, 164333, 62356,
    177425, 162366, 35904, 136445, 1437, 1523, 123211, 112311, 28123, 70621, 115919, 150916,
    199730, 205878, 1330, 330339, 149120, 243149, 12650, 109660, 294136, 299168, 114934, 101142,
    68416, 178090, 13718, 69462, 159031, 169677, 4031, 35605, 166993, 302598, 13160, 222876,
    103725, 261115, 151585, 14978, 300627, 72254, 308996, 261595, 162137, 130639, 143246, 82550,
    97770, 159255, 164555, 222276, 68719, 250678, 209266, 38446, 218092, 137516, 36728, 281063,
    178158, 30316, 341035, 153414, 56118, 299976, 140496, 35763, 334357, 65738, 267663, 299117,
    94621, 169586, 268477, 95417, 44780, 11523, 28599, 29298, 105301, 303952, 112578, 288057,
    46720, 63340, 142846, 12688, 169827, 62154, 127056, 268522, 116684, 2504, 282426, 209051,
    375454, 1940, 280991, 117400, 222616, 13780, 180607, 50455, 198198, 321281, 189740, 316117,
    241220, 55635, 39730, 2880, 54433, 73006, 2970, 2979, 66490, 304259, 373566, 254497, 175907,
    123638, 12540, 209186, 139422, 29867, 316692, 130230, 31077, 126093, 310751, 286677, 291016,
    293483, 362109, 131686, 190042, 166846, 17887, 280097, 85626, 85642, 110133, 31246, 117657,
    175940, 167488, 164282, 253928, 166356, 126246, 365509, 181688, 55146, 46981, 200547, 102212,
    143515, 218392, 188531, 189893, 55981, 304577, 197508, 229781, 369551, 229989, 46590, 310911,
    325191, 97009, 152885, 343458, 164397, 102273, 416302, 206760, 17450, 62416, 153507, 84020,
    294692, 97062, 322248, 313178, 177505, 288423, 282829, 133010, 315746, 415818, 251061, 432086,
    334991, 18931, 427357, 145186, 335225, 213394, 315253, 316258, 268968, 401089, 248330, 351706,
    315302, 335002, 186098, 345076, 372907, 256900, 407751, 364678, 69528, 334746, 334004, 119860,
    306622, 346473, 58924, 427150, 340833, 264087, 432527, 173515, 314032, 235066, 76430, 360920,
    173995, 184278, 322414, 370039, 307178, 155893, 77028, 162723, 90713, 192968, 193021, 291144,
    300043, 425205, 203956, 204125, 121469, 225741, 134146, 221852, 204426, 156949, 377011,
    269465, 146616, 240313, 315516, 378668, 316895, 333420, 316899, 122509, 277505, 93261, 204901,
    350219, 141827, 125111, 93467, 66249, 422506]
private theorem eq26 : m15 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26, 100609, 69638, 63058, 260688, 79326, 169466, 298924, 45958, 34927, 317001, 26635, 111819,
    43594, 311439, 186580, 163792, 28141, 115368, 34700, 280365, 838, 42742, 195810, 80298,
    151853, 293635, 125567, 150744, 95109, 129914, 161432, 343928, 293611, 101185, 368311, 260844,
    35983, 68502, 300286, 80373, 48953, 111528, 81749, 299392, 201006, 151081, 178949, 187424,
    199910, 4080, 14975, 326680, 31333, 108042, 170439, 139499, 3420, 162328, 333775, 83856,
    199982, 209729, 5976, 427890, 188652, 6651, 138008, 195954, 173929, 414007, 419832, 387218,
    297610, 42008, 370404, 298222, 157091, 278975]
private theorem eq27 : m26 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [26, 266317, 63058, 157866, 260688, 27244, 26635, 317039, 63970, 10312, 243497, 69688, 48888,
    242096, 34700, 317001, 63209, 205599, 107022, 111819, 43594, 311439, 205862, 28141, 317043,
    409794, 107317, 212593, 125567, 150744, 205688, 179057, 107139, 148726, 39691, 343928, 280512,
    161493, 49864, 1118, 300286, 80373, 38119, 111528, 415803, 104859, 151081, 272476, 40034,
    187685, 175893, 243678, 168573, 396478, 326680, 229539, 315736, 167585, 113435, 117112,
    178380, 271582, 273568, 294353, 199982, 137570, 5976, 188652, 400676, 247318, 195954, 414007,
    413586, 204062, 99789, 324424, 42008, 384447, 431740, 242710, 176771, 204978]
private theorem eq28 : m26 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [266317, 63058, 9987, 43608, 26635, 157866, 150258, 78913, 63100, 94120, 45818, 94212, 107022,
    114841, 61612, 69688, 43594, 317039, 49287, 243497, 169466, 34927, 293635, 217495, 317043,
    317001, 205862, 28141, 42742, 364355, 111819, 123075, 95109, 280365, 187503, 310168, 39349,
    12294, 80373, 838, 107139, 39691, 126063, 343928, 293611, 199854, 101185, 280512, 125553,
    260844, 161493, 260923, 49864, 95130, 150850, 62101, 284667, 111528, 415803, 169852, 127729,
    81113, 104859, 201006, 104887, 2800, 40034, 161897, 217677, 272841, 243678, 12520, 46850,
    14975, 304289, 200373, 396478, 233717, 397527, 270139, 393645, 97732, 326680, 170439, 3420,
    271582, 273568, 179115, 295263, 327443, 305183, 247318, 305541, 6651, 195954, 414007, 413586,
    387218, 204062, 324424, 297610, 134089, 217091, 431740, 204978, 290797]
private theorem eq29 : m26 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26, 100609, 69638, 9987, 157866, 27208, 79169, 61612, 79326, 34927, 34587, 94212, 169466,
    78913, 34700, 63100, 43608, 301758, 69688, 123075, 243497, 311439, 115368, 188223, 280365,
    838, 34320, 260844, 11678, 299324, 35983, 53803, 42742, 101185, 199910, 368311, 17229, 293635,
    125567, 64753, 71509, 44746, 95109, 293888, 63308, 111528, 81749, 80773, 39691, 72821, 299392,
    71657, 320650, 201006, 293611, 199854, 116295, 187424, 4080, 304293, 31333, 170439, 139499,
    295053, 3420, 262387, 14650, 330352, 132657, 6651, 114393, 313769, 414007, 203619, 419832,
    370404]
private theorem eq30 : m26 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [267828, 26, 100609, 100630, 69638, 34349, 34320, 37619, 26936, 79169, 267986, 48222, 34409,
    34679, 27208, 94212, 34587, 487, 27254, 49238, 61612, 78899, 123, 52568, 34700, 160723, 78819,
    10048, 34927, 272235, 66320, 293635, 79326, 45840, 129137, 44575, 165, 66972, 277832, 27724,
    266343, 64451, 193332, 11000, 69728, 311439, 53525, 281614, 235397, 169466, 45943, 49473,
    266622, 37593, 186580, 196006, 80235, 61633, 53666, 115368, 109388, 34987, 27854, 180274,
    150492, 163714, 78891, 103503, 240979, 1779, 838, 10987, 298924, 300569, 853, 42742, 80168,
    35155, 195359, 1455, 142807, 39149, 280365, 11101, 66785, 188156, 64081, 64753, 72778, 40540,
    1473, 35983, 115919, 63308, 44780, 150916, 44111, 28599, 125248, 50545, 344125, 111655,
    197671, 16983, 139499, 108058, 351651, 262144, 131177, 70887, 35904, 53833, 299324, 95217,
    70704, 1437, 12019, 70544, 293892, 311091, 28141, 266902, 72821, 189287, 54303, 71657, 180355,
    67380, 50455, 270010, 362086, 221145, 39720, 268293, 13928, 169677, 101185, 199903, 199910,
    236546, 127566, 302598, 4080, 217957, 29012, 200358, 144006, 4341, 190168, 250678, 229539,
    181688, 83612, 50985, 14518, 321301, 295053, 144124, 3420, 132204, 229781, 17229, 268450,
    152780, 167261, 164713, 312926, 36728, 30316, 299583, 16008, 322248, 294005, 30693, 71509,
    112519, 61698, 95109, 299117, 94621, 11837, 198157, 299082, 70621, 124526, 54022, 11523,
    28285, 205878, 12088, 105301, 303952, 28738, 112578, 330339, 223146, 111397, 189660, 299168,
    12688, 268526, 81749, 2504, 54225, 261506, 299392, 320650, 206414, 327251, 180607, 168906,
    185785, 321285, 71804, 2793, 241220, 187424, 343390, 291538, 13106, 73006, 166993, 287793,
    82285, 314995, 65030, 73019, 136976, 158597, 272982, 304289, 72184, 126093, 84777, 222276,
    117739, 31333, 108042, 5461, 30097, 170439, 368311, 15526, 341150, 212362, 178313, 233777,
    3343, 55981, 166399, 304577, 162328, 15678, 229828, 369551, 164368, 186607, 310911, 153446,
    35763, 65238, 416302, 17450, 153507, 294672, 334357, 30400, 304973, 132657, 251061, 399660,
    240460, 335225, 315253, 295649, 251216, 316258, 333802, 248330, 351706, 315302, 6651, 305623,
    385097, 335002, 335276, 75507, 345076, 326549, 210084, 283605, 253391, 253686, 21821, 154625,
    334004, 323950, 58819, 119860, 383939, 398929, 154749, 154814, 264136, 89227, 371342, 120971,
    414007, 289431, 203502, 155893, 342308, 77028, 203619, 387200, 90715, 314261, 376788, 203715,
    419832, 260412, 23814, 387218, 422445, 334141, 204125, 297610, 69314, 204426, 370404, 258075,
    185286, 359079, 111804]
private theorem eq31 : m15 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [266310, 195201, 26696, 27155, 48165, 38904, 42544, 217456, 100710, 45726, 269596, 94468,
    317028, 175755, 45958, 1724, 301758, 205402, 260269, 66919, 272134, 34945, 310163, 42758,
    53964, 95003, 125484, 69850, 10443, 233647, 199585, 12923, 252857, 65554, 140905, 139035,
    260844, 12115, 129958, 79697, 80518, 320580, 35234, 180324, 48901, 304672, 151280, 303984,
    294203, 279334, 46847, 160838, 71860, 109525, 206609, 170388, 365509, 151853, 67046, 3326,
    67565, 50257, 43280, 319532, 56118, 83856, 213363, 256363, 295695, 268968, 110555, 420700,
    7582, 396987, 378317, 335443, 41983, 192968, 423393, 342398, 42012]
private theorem eq32 : m31 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [37534, 38904, 301595, 48165, 80, 34446, 45726, 269596, 311015, 241176, 93972, 107033, 27306,
    49298, 607, 10898, 45870, 34521, 45958, 260269, 66919, 272134, 271469, 175755, 53618, 68252,
    109403, 80298, 125484, 53964, 300286, 199585, 177425, 104078, 129958, 163792, 158253, 43963,
    178090, 167316, 220811, 170388, 3326, 38446, 139039, 260844, 160791, 80518, 136445, 70876,
    1523, 123211, 95506, 39665, 114934, 280983, 293611, 279334, 13160, 39613, 123638, 206609,
    167488, 68719, 365509, 73790, 46981, 151853, 67046, 200547, 62356, 63458, 281063, 46590,
    262191, 56118, 83856, 188652, 430099, 256363, 268968, 241517, 138008, 315884, 407751, 364678,
    187659, 346473, 334116, 192968, 425205, 342398, 232337, 121469, 42008, 156937, 240313, 316899,
    359239]
private theorem eq33 : m31 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 24 30 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [260650, 37534, 9987, 48165, 80, 239546, 150258, 42544, 241176, 93972, 63100, 49298, 66919,
    45870, 301758, 34446, 607, 68252, 53618, 34521, 269596, 10443, 10898, 11678, 334906, 104078,
    175755, 199585, 180249, 177425, 162366, 188223, 260844, 158397, 320580, 1523, 158253, 279894,
    170388, 4489, 65554, 295030, 139039, 293942, 61757, 129958, 136445, 11989, 123211, 71005,
    44752, 1214, 39665, 69407, 109660, 266705, 114934, 101142, 149150, 209051, 280983, 178090,
    206474, 316117, 55635, 2970, 196528, 13160, 220811, 123638, 206609, 68719, 126246, 365509,
    73790, 200547, 143535, 62356, 281063, 46590, 56118, 262387, 206760, 15968, 430099, 295695,
    268968, 419762, 428697, 186098, 283427, 425867, 114393, 364678, 386571, 192968, 291144, 47999,
    240313, 135195, 161185]
private theorem eq34 : m31 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [43536, 266310, 195201, 260650, 26696, 127250, 37534, 80, 27155, 42544, 27081, 93972, 109173,
    69364, 63100, 34521, 175755, 109232, 1724, 301758, 260269, 239546, 272134, 188223, 310163,
    34446, 34945, 53690, 94047, 158397, 163792, 80400, 351559, 266705, 65554, 170498, 125484,
    10443, 260844, 293942, 79697, 12237, 320580, 35234, 158253, 107277, 69407, 109660, 116144,
    127514, 243707, 178090, 294201, 46847, 109525, 322318, 82257, 139422, 83572, 170394, 4489,
    67046, 200547, 140905, 17255, 18068, 281063, 262191, 96044, 295695, 419762, 428697, 255205,
    186098, 114393, 192968, 343802]
private theorem eq35 : m31 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [7, 26, 9974, 56, 52559, 34320, 195201, 208480, 205402, 27155, 27081, 10062, 269586, 217456,
    165, 78819, 260659, 260269, 302, 48895, 37593, 272134, 42544, 94156, 10407, 101051, 100795,
    199197, 216, 34679, 208649, 42758, 107169, 66334, 94468, 34587, 48230, 10676, 42715, 277847,
    103193, 611, 37813, 277832, 157994, 34945, 42856, 35809, 310129, 335497, 115507, 254643,
    79326, 311439, 104218, 293921, 376018, 11550, 310691, 793, 124506, 271402, 79989, 211515,
    104401, 109378, 320048, 150591, 196039, 824, 35994, 124526, 53748, 293892, 95525, 1724, 49464,
    900, 199628, 163714, 95003, 53833, 335504, 310163, 290861, 28367, 79654, 150492, 293984,
    35402, 12237, 35234, 180330, 70621, 28141, 240987, 104535, 101537, 70776, 282186, 95217,
    95417, 39562, 150597, 1249, 1494, 95109, 1089, 1437, 163896, 208844, 28597, 115925, 97312,
    97337, 28243, 1779, 44111, 79697, 40530, 101568, 208205, 81015, 1891, 81070, 48323, 228161,
    61856, 2532, 46286, 201570, 115813, 27955, 28423, 195375, 130337, 299328, 292460, 189660,
    65288, 206261, 239616, 170150, 303665, 314972, 62175, 175868, 330282, 163919, 13768, 197630,
    272117, 168906, 331657, 346731, 49753, 268293, 321281, 308969, 159099, 2793, 2800, 109525,
    29737, 112474, 163792, 136631, 351025, 189312, 116068, 199795, 136946, 142832, 12339, 68416,
    81749, 299185, 127719, 46776, 147362, 375454, 180471, 72821, 127514, 284806, 49741, 211792,
    126052, 151280, 206436, 180607, 84375, 292398, 217774, 81307, 211815, 272461, 48283, 261177,
    68442, 46847, 13025, 14906, 104911, 13106, 107944, 163944, 164121, 81416, 290087, 117739,
    310240, 140840, 300537, 243928, 14518, 367307, 316937, 67046, 36586, 144124, 319497, 140905,
    267118, 56007, 255954, 221436, 113424, 178363, 181566, 350386, 31755, 176968, 299992, 211179,
    261465, 149975, 294967, 117311, 53188, 44336, 132760, 287248, 72732, 335680, 223496, 322693,
    1761, 138747, 30762, 103416, 189625, 299167, 127729, 325760, 39720, 159063, 16387, 185785,
    279334, 311495, 82056, 4030, 226828, 236595, 97820, 127296, 96791, 338119, 109576, 96007,
    140410, 185971, 82616, 159358, 30017, 49828, 65554, 83612, 72577, 170439, 64207, 167178,
    85707, 181057, 194241, 250494, 17057, 189369, 85763, 218392, 176189, 151891, 3420, 15612,
    30237, 335417, 67565, 190442, 212619, 17229, 294882, 85025, 40387, 320121, 189930, 164713,
    305044, 164368, 262191, 36759, 153414, 175973, 117145, 31689, 325187, 181580, 29164, 351021,
    17450, 64252, 62450, 84039, 126349, 326368, 299596, 206116, 341051, 153548, 233818, 158835,
    236996, 223471, 228319, 29210, 4979, 270989, 131362, 262268, 386177, 97178, 164423, 5090,
    17679, 367106, 85540, 85555, 150125, 5151, 44352, 303079, 74208, 112875, 158331, 302626,
    153227, 243840, 316172, 273674, 299539, 222943, 198618, 97951, 244320, 4253, 65456, 198729,
    159310, 164638, 396672, 278191, 170372, 137288, 4306, 83555, 218330, 50941, 311179, 31264,
    113252, 132010, 190168, 31333, 250678, 30097, 201280, 4636, 4676, 84896, 198377, 83641, 83665,
    41152, 3343, 266805, 315038, 63446, 15638, 3512, 237169, 309048, 17255, 187512, 222676,
    171086, 117865, 180035, 294692, 123860, 102306, 404897, 256026, 115181, 128950, 200683,
    312929, 50365, 30620, 62061, 108111, 98394, 50409, 74247, 124569, 239945, 144798, 335705,
    86301, 213035, 262668, 322927, 300828, 404939, 305205, 241027, 56695, 295439, 335781, 133201,
    432749, 133278, 322398, 335850, 313266, 407002, 145114, 262765, 287512, 400791, 421608]
private theorem eq36c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [256241, 335881, 138896, 413448, 309376, 145259, 310612, 335897, 149582, 295592, 206914, 428073,
    283015, 230478, 213381, 300908, 325880, 267293, 254738, 432606, 375499, 379528, 267974,
    335925, 177595, 335948, 251277, 202159, 87009, 360228, 110521, 243242, 333814, 241528, 148205,
    335980, 427791, 244983, 188764, 133736, 383731, 333881, 423038, 263256, 57472, 20124, 219011,
    146072, 319733, 230688, 323259, 230744, 118759, 333907, 222098, 189392, 329715, 146158,
    323318, 138160, 332160, 327769, 248720, 87589, 210038, 6777, 20441, 332264, 383309, 385097,
    286099, 358372, 332405, 355900, 231192, 154318, 263855, 51336, 306339, 373649, 21349, 253329,
    347895, 367710, 345095, 318334, 32900, 192007, 183335, 296687, 44454, 336137, 361481, 336188,
    390039, 418855, 396987, 253665, 281178, 255245, 336217, 290472, 336229, 7869, 254857, 334021,
    382087, 388551, 320445, 325107, 416135, 119860, 289255, 267516, 203061, 322328, 154814,
    208393, 33153, 422658, 313865, 389623, 89352, 391796, 89367, 392097, 124252, 324041, 330210,
    173261, 89486, 395819, 89516, 311999, 411505, 302794, 356768, 324065, 75888, 377666, 328340,
    303014, 110910, 364797, 332809, 178533, 241608, 245860, 336330, 336346, 173701, 364836, 8455,
    336364, 315904, 128284, 372068, 245940, 51684, 412875, 397157, 184260, 189412, 368788, 76814,
    281808, 68014, 8913, 336528, 241782, 121149, 174128, 334096, 307308, 192968, 195103, 339278,
    203706, 336656, 403538, 315411, 335064, 193049, 311948, 23837, 269336, 91028, 310036, 257561,
    353329, 394006, 425435, 336732, 321127, 203956, 342398, 279467, 326569, 24069, 333173, 64293,
    24178, 197229, 361156, 329023, 424129, 91297, 156474, 410512, 235349, 248477, 378551, 394322,
    402596, 165929, 156517, 9665, 405191, 24434, 297725, 359469, 77320, 187404, 359487, 361210]
private theorem eq36c450 : m36c0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [93897, 93941, 63941, 37534, 9964, 38757, 43565, 157771, 69638, 129, 10481, 10386, 301758,
    199387, 10131, 44727, 199368, 208656, 128512, 672, 150317, 175755, 68247, 49238, 64526, 49318,
    79024, 26863, 277819, 383, 193416, 70211, 64156, 311037, 45186, 112081, 69364, 104080, 205611,
    161387, 243480, 52696, 66348, 210878, 94097, 282333, 95201, 811, 139342, 94792, 267641,
    157848, 10335, 148693, 260732, 266451, 10443, 103027, 69876, 34891, 151039, 94640, 39156, 962,
    104555, 243521, 53690, 71013, 28561, 44781, 220124, 10450, 35017, 161490, 266589, 35103,
    199749, 39539, 80400, 5300, 37973, 63287, 199760, 189552, 45259, 206289, 30919, 161317,
    104421, 61754, 70663, 150801, 254348, 80549, 1478, 158034, 136414, 53886, 1630, 68502, 70817,
    115834, 199778, 49977, 311091, 266602, 14717, 382686, 260095, 330338, 266693, 180516, 208860,
    206284, 54225, 54859, 46166, 68664, 13002, 40011, 97562, 96429, 239780, 2873, 279620, 50909,
    51050, 105727, 181080, 83691, 152001, 241412, 149311, 61971, 178159, 144323, 290833, 45570,
    56487, 125005, 177482, 267731, 14695, 55562, 249604, 153593, 334610, 166068, 49862, 196013,
    158205, 71509, 112519, 46255, 28179, 107974, 140108, 112324, 125787, 80437, 95670, 53897,
    36033, 44792, 124619, 271387, 11077, 161361, 53910, 158955, 11923, 317749, 30742, 142995,
    2368, 294120, 354384, 189697, 3870, 117383, 200926, 377561, 320650, 179453, 71805, 255704,
    372194, 46818, 317594, 187108, 82290, 65088, 179491, 126180, 84712, 127478, 131954, 159288,
    116944, 254704, 418605, 142408, 14552, 209288, 67514, 295043, 195724, 309149, 17215, 167569,
    3481, 319402, 152811, 66859, 181121, 294934, 116556, 129515, 18115, 73989, 17586, 159564,
    117324, 201473, 131485, 72764, 206218, 97222, 408294, 400968, 315804, 18636, 295411, 171674,
    133261, 230272, 429953, 315161, 106151, 369709, 319660, 254073, 402052, 98818, 372728, 57610,
    354437, 68862, 210027, 337241, 47356, 358160, 302729, 323380, 20474, 390088, 323964, 58883,
    332751, 356117, 391009, 326806, 8688, 380804, 349488, 219487, 374424, 276357, 102823, 380891,
    418274, 423393, 53270, 319843, 33718, 337338, 156412]
private theorem eq37 : m36 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [48139, 66310, 34393, 48124, 34747, 266320, 208511, 169439, 147143, 127250, 79059, 11312, 67,
    107884, 10344, 104493, 80328, 124452, 35042, 72788, 104107, 201553, 322492, 166809, 299326,
    101209, 96115, 266472, 142807, 281634, 39617, 11524, 260861, 129914, 71044, 254466, 81659,
    198344, 116127, 194015, 69416, 71743, 81320, 229484, 54442, 83456, 84749, 262093, 151916,
    270588, 15685, 30280, 218129, 15829, 85814, 117216, 206808, 294379, 267210, 409460, 133104,
    295838, 354848, 323206, 207276, 89196, 231815]
private theorem eq38 : m37 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [66310, 34393, 34747, 10274, 34700, 208511, 169439, 61612, 79247, 79059, 139360, 11312, 124452,
    79151, 311015, 107884, 11506, 104493, 150689, 299326, 142807, 72788, 281634, 105257, 70748,
    239760, 130151, 166809, 54442, 196068, 94013, 150707, 199243, 101209, 35983, 266472, 260861,
    1229, 205895, 198344, 255692, 194015, 325010, 71743, 81320, 68682, 160838, 337859, 198577,
    314995, 153279, 105519, 84749, 262093, 304891, 270588, 290218, 83926, 117216, 267210, 326539,
    133104, 341432, 189381, 295838, 305708, 323206, 182631, 207276, 196992, 173344, 176496,
    220988]
private theorem eq39 : m37 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [48124, 266320, 10013, 79102, 65, 169439, 34741, 94191, 107884, 34700, 127250, 61612, 293635,
    79151, 11312, 26696, 285429, 112122, 1470, 104493, 27186, 10344, 150689, 52830, 42580, 69958,
    157824, 12115, 299324, 142807, 70748, 37713, 49473, 201553, 239760, 222739, 130151, 29707,
    199243, 233647, 39617, 28275, 129914, 1229, 205665, 205929, 255692, 197565, 194015, 69416,
    81117, 294203, 160838, 4080, 314995, 83464, 4278, 44298, 85814, 83926, 117216, 206808, 166478,
    341432, 295695, 305708, 89227, 231811, 51703, 176496]
private theorem eq40 : m37 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [48139, 66310, 48124, 10013, 79102, 169439, 34741, 266320, 127250, 125658, 34700, 11312, 285429,
    79151, 293635, 10344, 1470, 104493, 61612, 150689, 52830, 65, 26696, 69958, 239760, 130151,
    166809, 299324, 101209, 193466, 142807, 48916, 281634, 39617, 254466, 201553, 205929, 197565,
    222739, 69416, 81117, 81321, 29707, 54442, 83464, 200571, 15685, 85814, 83926, 117216, 206808,
    133104, 331357, 378926, 295695, 421467, 305708, 207276, 102687, 203151, 89227, 231815]
private theorem eq41 : m37 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [63941, 65, 38757, 43565, 69638, 34409, 100710, 38904, 10131, 44727, 107884, 69364, 243480,
    112081, 226449, 310422, 94191, 64451, 79102, 34700, 312787, 27186, 61612, 247938, 66919,
    260732, 607, 383, 175755, 272235, 157782, 266461, 64156, 38885, 104324, 303055, 53640, 68357,
    11855, 39371, 11312, 79535, 11077, 150689, 69872, 150360, 39156, 317529, 103027, 1572, 95670,
    259362, 37713, 35887, 233647, 35983, 112551, 28561, 28275, 104387, 1296, 68502, 5300, 70748,
    44781, 180274, 45943, 163738, 94013, 139035, 104421, 161490, 150773, 11711, 35250, 272344,
    54034, 129914, 103578, 64753, 80351, 70661, 150707, 80518, 35103, 53886, 63287, 124619,
    280365, 157931, 14717, 104578, 169814, 260095, 330338, 206289, 266902, 185802, 81906, 13829,
    103628, 151448, 3944, 270196, 40322, 30199, 43893, 46255, 107974, 48901, 112289, 44792,
    101644, 49655, 3741, 170626, 123545, 266693, 255692, 130367, 189679, 210970, 268526, 136655,
    200922, 326661, 68588, 320650, 285694, 44134, 97535, 201643, 185766, 81337, 185856, 2783,
    68664, 3990, 38022, 63362, 160838, 175817, 198577, 314995, 300120, 364427, 190387, 281034,
    118067, 65495, 294803, 4409, 139499, 247205, 51050, 131068, 162328, 152727, 61971, 117112,
    319532, 109892, 175839, 144323, 294930, 190275, 325069, 56487, 65250, 16008, 148706, 159564,
    107560, 61754, 287238, 63680, 140108, 28391, 311091, 52896, 1229, 382686, 81659, 197565,
    267705, 123321, 13650, 288106, 176866, 176028, 54859, 249728, 316672, 48961, 196068, 97596,
    4080, 272637, 82290, 175924, 262040, 65088, 372247, 4278, 84734, 302645, 193621, 127651,
    287226, 285743, 339694, 284870, 4499, 368311, 335627, 211119, 105674, 261641, 242184, 35742,
    194271, 151853, 166376, 160997, 46555, 17215, 304556, 83784, 348703, 15744, 144248, 15861,
    325744, 15877, 267136, 322642, 83856, 126334, 83926, 178399, 200608, 144384, 325244, 132657,
    129515, 96073, 40507, 131485, 322672, 206218, 320743, 86253, 410952, 326539, 315804, 41455,
    18636, 295411, 427739, 133261, 223853, 373943, 341432, 415929, 106026, 383624, 213363, 317951,
    315253, 274298, 323078, 237523, 150191, 189381, 86911, 337475, 57194, 287847, 6651, 331993,
    351188, 337500, 402052, 401124, 263311, 373899, 323206, 323237, 182631, 202627, 194598,
    372728, 194644, 310839, 325895, 182754, 182807, 195620, 241563, 187247, 127178, 44968, 119602,
    172596, 251847, 326549, 7582, 378317, 58715, 219276, 352858, 326016, 154749, 385662, 196992,
    328231, 89227, 347923, 396163, 59188, 76077, 155435, 257337, 316057, 76683, 76702, 328658,
    353170, 378210, 8869, 76795, 163296, 174079, 41983, 184384, 59993, 219487, 90724, 310024,
    337577, 192952, 339260, 360088, 328723, 423393, 301231, 337584, 215911, 422417, 91114]
private theorem eq42 : m36 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [93941, 9964, 34393, 129, 305, 10114, 48222, 94252, 199368, 52612, 45726, 157848, 52696, 104080,
    139342, 64526, 34453, 66348, 43627, 124452, 672, 45186, 94097, 79024, 10335, 267951, 317000,
    11506, 79169, 151039, 64015, 139360, 95201, 39292, 267663, 196013, 39539, 247811, 228049,
    205665, 206284, 208511, 311015, 79059, 158955, 166967, 52830, 220124, 180408, 49298, 71509,
    290020, 266472, 199760, 101630, 222178, 220133, 205895, 2408, 255620, 97562, 377886, 68682,
    261203, 178006, 131954, 108059, 84936, 149303, 178159, 125005, 249604, 78995, 10443, 266589,
    254344, 70876, 71013, 115834, 199778, 36033, 260861, 161361, 261007, 388267, 932, 30742, 2368,
    198344, 130326, 189697, 169872, 325010, 117383, 291636, 81320, 71805, 255704, 372194, 54442,
    83010, 102085, 362056, 105426, 50909, 116944, 418605, 55081, 107510, 85720, 372519, 126293,
    295043, 270588, 152811, 83852, 132407, 132563, 188561, 17586, 117324, 43341, 334610, 166068,
    242468, 171551, 337653, 5929, 337672, 311278, 409656, 323071, 287536, 319660, 188714, 254073,
    305708, 57516, 57610, 118808, 337241, 323366, 323380, 207276, 221768, 432214, 248750, 326739,
    285568, 173344, 177167, 192583, 337834, 8542, 326806, 231947, 59964, 246269, 384091, 248787,
    278690]
private theorem eq43 : m42 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [93941, 100626, 111818, 10114, 49238, 48222, 48165, 43627, 52696, 45726, 293763, 52612, 10333,
    64526, 68994, 279567, 94097, 139342, 124452, 267951, 1052, 34453, 115408, 139296, 169466,
    11506, 317000, 64015, 114830, 95070, 311015, 42580, 49298, 267663, 101630, 226481, 150671,
    208511, 79169, 112122, 79059, 1523, 158955, 61649, 43964, 166967, 205550, 205665, 35071,
    290028, 44065, 150909, 220133, 30742, 379819, 291636, 117415, 293611, 226769, 229479, 201131,
    222927, 108059, 84936, 105770, 83852, 424251, 47088, 5256, 78995, 79693, 11146, 266589,
    254344, 107057, 150744, 266472, 43950, 68530, 115834, 64931, 271391, 388267, 147252, 3750,
    2368, 130326, 63739, 109492, 188241, 169872, 255620, 45474, 180355, 54338, 81320, 187088,
    211690, 71805, 377886, 372194, 68682, 82102, 82316, 105426, 116908, 55081, 4334, 167185,
    85720, 295053, 411342, 261781, 125005, 132563, 3579, 294371, 188561, 17586, 152983, 131507,
    322825, 334610, 337717, 171551, 197788, 337653, 337672, 409656, 305405, 427386, 87157, 389845,
    274467, 188714, 333845, 57393, 209925, 288843, 213805, 305821, 358110, 194714, 323366, 315347,
    285568, 75922, 120226, 173344, 280584, 8470, 51703, 59964, 382302, 246269, 278690, 42012]
private theorem eq44 : m42 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-1, 8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [34349, 48222, 161796, 49238, 63117, 285429, 34453, 52612, 208511, 45726, 208685, 301758,
    258481, 293763, 308872, 281614, 311015, 26936, 79024, 169466, 368864, 1052, 266491, 222178,
    45186, 42580, 79169, 112122, 10443, 103503, 151039, 838, 150673, 267663, 151057, 94668,
    226481, 95070, 220126, 49473, 12115, 299324, 291518, 1470, 199717, 64663, 100976, 35071,
    71509, 35904, 45240, 320580, 290028, 266472, 63308, 11523, 43964, 45259, 205897, 1873, 63739,
    243619, 12688, 269646, 321433, 45474, 229479, 131954, 181433, 278238, 79693, 272047, 49873,
    72778, 112519, 266579, 254344, 107057, 199243, 28325, 124604, 70876, 70704, 299117, 64913,
    271391, 80168, 266571, 268088, 147252, 130326, 189697, 54225, 379819, 130162, 206385, 294203,
    36244, 211694, 211090, 226769, 2095, 101793, 29707, 311619, 65443, 126180, 169273, 162254,
    44316, 55081, 4334, 262099, 144006, 222276, 50985, 236891, 167185, 84936, 295053, 411342,
    375463, 229783, 162345, 31605, 36728, 299583, 96044, 83893, 65238, 123821, 47088, 236972,
    241078, 152983, 348747, 337717, 196784, 335817, 18783, 315161, 311278, 409656, 313333, 255091,
    86706, 305405, 287536, 355544, 379896, 251216, 171869, 19671, 248330, 274467, 295916, 334490,
    305708, 224127, 213805, 305821, 358110, 323380, 221768, 309706, 315347, 248750, 313880,
    192583, 280584, 309958, 8470, 59390, 51703, 328708, 42012]
private theorem eq45 : m42 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [93897, 34741, 266328, 48222, 129, 49238, 111818, 26696, 63117, 199368, 64526, 277819, 104080,
    112122, 10335, 79151, 79356, 672, 285429, 52696, 26936, 139342, 293635, 94790, 94097, 79024,
    169466, 281614, 45186, 282333, 94668, 52830, 220126, 157848, 42580, 35017, 12115, 320580,
    142807, 148693, 104493, 267641, 811, 80168, 150673, 49473, 10443, 299324, 1470, 199682,
    196414, 80400, 151039, 161361, 210903, 205665, 30742, 205897, 130151, 54225, 81117, 255620,
    340637, 40011, 97562, 279620, 181433, 3481, 36728, 125005, 249604, 301758, 79693, 368546,
    71509, 112519, 266589, 199243, 290028, 291518, 199760, 53897, 36033, 142995, 30794, 169872,
    128771, 206385, 117415, 294203, 50455, 211690, 280404, 179453, 377886, 101793, 29707, 102085,
    362056, 131954, 44298, 50909, 159288, 116944, 254704, 142408, 295053, 411342, 152762, 315049,
    152811, 162345, 241412, 149303, 131202, 85814, 85267, 206780, 117216, 278238, 73989, 17586,
    334610, 166068, 97222, 400968, 137898, 86485, 315161, 295695, 319660, 295916, 334490, 305708,
    213805, 358110, 396881, 323380, 296182, 330051, 21874, 172801, 387824, 391330, 58883, 332743,
    192583, 337834, 51703, 349488, 328708]
private theorem eq46 : m42 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [65, 34349, 43565, 260650, 34409, 26696, 127250, 69638, 48222, 208511, 63117, 129, 301758,
    45186, 69364, 26936, 94191, 226449, 243480, 79102, 129137, 79024, 285429, 64482, 64451, 34700,
    239546, 196414, 27208, 312787, 27254, 61612, 112122, 272235, 64156, 69872, 320151, 293635,
    103133, 66972, 10443, 368864, 169466, 281614, 79169, 125196, 10728, 175755, 42580, 49238,
    260150, 12115, 11312, 150689, 34927, 64663, 70704, 94790, 53690, 228042, 743, 79922, 838,
    148693, 80168, 108770, 150673, 220126, 69958, 272047, 35904, 299324, 290028, 147422, 27830,
    27854, 180274, 45943, 49473, 64753, 70661, 161490, 49873, 1572, 291518, 112551, 142807, 1470,
    54034, 188156, 52830, 71509, 158389, 199243, 35983, 63680, 68530, 80400, 28275, 222178, 45259,
    130151, 43893, 368546, 299117, 11837, 12019, 198157, 293878, 199760, 280365, 128748, 163738,
    205897, 130162, 81117, 117400, 116230, 169677, 108058, 241412, 30693, 28502, 72778, 150707,
    11146, 254344, 61698, 52856, 1296, 1455, 63308, 266546, 101644, 11101, 147252, 2316, 170655,
    294136, 299168, 130367, 12688, 269646, 116144, 261506, 314976, 299392, 320650, 340637, 285694,
    36244, 50455, 3944, 249728, 101793, 54412, 127566, 229479, 16406, 223257, 14096, 301896,
    262099, 144006, 107510, 337877, 241360, 331676, 3481, 36728, 15799, 144323, 85814, 294934,
    16008, 294672, 293547, 334357, 273259, 131349, 65755, 129515, 194334, 85498, 315126, 153039,
    97220, 97256, 70887, 294021, 112519, 64794, 320580, 48901, 11711, 70544, 11523, 150916, 52896,
    1229, 382686, 111397, 268522, 253880, 54225, 379819, 243707, 128771, 206385, 303984, 294203,
    13829, 211090, 2095, 158549, 337859, 314995, 226639, 299286, 372247, 262075, 169273, 4278,
    302645, 339690, 300650, 105025, 50985, 368311, 15441, 244090, 211119, 236891, 212360, 194271,
    84936, 126292, 301963, 295053, 411342, 4851, 17215, 190230, 166399, 162328, 83784, 162345,
    3526, 56068, 15744, 144248, 319532, 46592, 299583, 96044, 322642, 85267, 190275, 65238,
    416302, 190551, 309236, 304973, 278238, 267177, 193644, 109968, 260108, 200698, 294408,
    348747, 315068, 199990, 86253, 326539, 196784, 177545, 218686, 295411, 171674, 341432, 315161,
    399660, 311278, 409656, 145281, 19053, 315203, 313333, 305405, 315253, 237523, 150191, 316258,
    295695, 432626, 171869, 315302, 274467, 295916, 334490, 305708, 432382, 421079, 202627,
    197900, 372728, 126602, 396881, 296101, 323380, 296182, 315347, 332448, 248750, 326549,
    326739, 296671, 186117, 257032, 391330, 58819, 183647, 22103, 154749, 89227, 203256, 374043,
    309958, 337680, 316057, 371342, 412574, 347531, 8942, 378515, 339260, 328708, 368994, 349645,
    60220, 178672, 208601, 9511, 396647, 349803, 246426, 168824, 38704]
private theorem eq47 : m36 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [93897, 63941, 38757, 48124, 37534, 169439, 111818, 94097, 112081, 243497, 44727, 52696, 94291,
    79151, 125658, 69728, 79356, 68357, 260732, 103027, 672, 104493, 157782, 266461, 35017,
    206289, 27186, 48916, 44781, 71657, 354740, 160838, 277819, 79693, 104421, 158044, 53886,
    63287, 272344, 111858, 161361, 39156, 259362, 317749, 260095, 149040, 180516, 243619, 189695,
    54859, 220173, 193768, 142408, 294629, 105727, 170498, 149311, 131202, 369549, 206780, 132632,
    148706, 161620, 166478, 315804, 41455, 18636, 320257, 86485, 337475, 295756, 263311, 172801,
    387824, 58883, 332751, 338958, 59188, 348254, 416935, 337834, 423393]
private theorem eq48 : m47 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [26591, 38757, 100630, 100710, 38904, 37619, 123, 69728, 108724, 43625, 45726, 27186, 53640,
    308872, 157782, 208685, 104324, 115408, 103027, 52612, 45840, 161796, 247938, 100976, 266491,
    226481, 10987, 268088, 112050, 1873, 36221, 201534, 66919, 94013, 199717, 139035, 44781,
    218176, 63739, 211073, 71657, 354740, 226769, 68664, 198558, 369551, 281086, 79693, 158044,
    112289, 272344, 124619, 12088, 259362, 284672, 104578, 112578, 260095, 45474, 176028, 319433,
    237045, 3990, 160838, 151853, 67508, 161996, 170498, 229783, 50257, 31605, 153446, 85260,
    153507, 294710, 148706, 161620, 40507, 153605, 317951, 86706, 302019, 177627, 133656, 182631,
    142556, 149641, 7582, 275437, 352858, 432127, 341901, 313880, 197031, 41983, 423393, 216115]
private theorem eq49 : m47 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 24 30 m49 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [267828, 93897, 26591, 34306, 93908, 94097, 100630, 109173, 48124, 94291, 208685, 37534, 69728,
    34446, 79151, 95071, 10987, 157782, 100976, 266491, 161796, 27196, 487, 150360, 79693, 1473,
    44780, 199740, 111858, 38224, 71657, 354740, 81321, 322318, 116735, 45566, 170498, 31605,
    369551, 153446, 148706, 341901, 384103]
private theorem eq50 : m47 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [93897, 63941, 93908, 48124, 37534, 111818, 52582, 94097, 169439, 94047, 243497, 109173, 44727,
    79151, 94291, 34446, 125658, 69728, 79356, 284593, 124451, 95071, 180161, 299019, 277819,
    52877, 48916, 12088, 994, 210903, 71657, 81321, 161796, 27196, 94009, 150360, 100976, 1290,
    63287, 199740, 111858, 161361, 259362, 108882, 243539, 170626, 112404, 180516, 205737, 36221,
    320072, 54859, 237045, 198558, 322318, 116735, 187108, 83330, 193768, 45566, 170498, 31605,
    149311, 131202, 369549, 153446, 206780, 132632, 148706, 228418, 161620, 17719, 166478, 153605,
    237323, 125321, 369505, 18636, 320257, 86485, 393876, 142556, 172801, 291438, 332751, 338958,
    384103]
private theorem eq51 : m47 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [93897, 63941, 37534, 65, 9964, 38757, 48124, 43565, 10013, 260650, 26696, 129, 266328, 127250,
    301758, 64526, 169439, 10481, 79102, 44727, 106983, 69364, 61612, 243480, 312787, 27208,
    34700, 112122, 79024, 277819, 150317, 79151, 64156, 175755, 94291, 94097, 10344, 672, 285429,
    45186, 205611, 281614, 49238, 11312, 125658, 52696, 10443, 260150, 148693, 150360, 39156, 962,
    53690, 150689, 222510, 210878, 320580, 70704, 71013, 220126, 69958, 293635, 63287, 94640,
    80168, 249960, 45259, 52830, 12115, 34883, 48916, 80454, 44781, 79890, 104493, 210903, 49473,
    196414, 299324, 199243, 294039, 53886, 193466, 142807, 299019, 5300, 1470, 39617, 46728,
    405458, 197565, 197592, 3944, 241412, 35017, 104421, 70661, 161490, 28502, 1290, 168449,
    158044, 35983, 299117, 125787, 199760, 115834, 37981, 266602, 267641, 317749, 260095, 217748,
    147264, 3794, 348770, 180516, 239760, 189695, 267707, 130151, 81117, 223162, 97494, 46166,
    81321, 29707, 294629, 105727, 17160, 3481, 55282, 279401, 144323, 85814, 290833, 267731,
    249604, 27254, 61754, 43893, 368546, 158205, 35890, 49873, 61698, 158389, 158233, 1415, 1118,
    293878, 36033, 44792, 52896, 1229, 161361, 382686, 255692, 299168, 198291, 12688, 268522,
    222739, 169872, 117383, 116144, 69416, 140237, 205737, 354740, 320650, 54859, 294203, 46818,
    4080, 187108, 83464, 84712, 44298, 159288, 254704, 142408, 295053, 411342, 309030, 17215,
    162328, 256105, 152811, 162345, 149311, 299583, 294934, 85267, 190274, 83926, 206780, 31742,
    177482, 293547, 132632, 209701, 117216, 206808, 278238, 148706, 267181, 129515, 161620,
    131388, 200658, 357844, 85498, 17719, 30683, 153593, 166478, 199990, 97222, 315804, 18636,
    295411, 171674, 86485, 341432, 315161, 150191, 295695, 305708, 283173, 241154, 382750, 354437,
    68862, 400434, 126602, 396881, 323380, 241561, 330051, 252052, 337530, 21874, 172801, 387824,
    21948, 291438, 332751, 176431, 89227, 259670, 383997, 51703, 349488, 176496, 380891, 405162,
    368994, 381140, 23874, 319843, 33718]
private theorem eq52 : m36 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-3, 4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [157771, 48139, 69638, 180161, 161387, 266451, 66348, 26863, 199368, 103027, 193416, 287,
    139342, 10335, 78913, 282333, 28561, 208860, 3870, 311543, 161317, 37736, 150843, 95670,
    49977, 28275, 35433, 199682, 243539, 149040, 377561, 200112, 13849, 179491, 98076, 200571,
    15685, 164780, 30436, 14695, 131485, 194356, 334610, 137898, 378926, 421467, 263402, 20466,
    363117, 58883, 203151, 59194, 231815, 326806]
private theorem eq53 : m52 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69638, 48222, 34409, 112081, 94191, 66348, 199368, 169466, 27186, 103027, 42580, 266461,
    139342, 10335, 206289, 63680, 28561, 95670, 70748, 208860, 255620, 36728, 260732, 282333,
    112551, 63308, 11523, 28275, 199682, 27854, 150673, 149040, 314995, 4278, 181433, 40959,
    302645, 304973, 344488, 58883, 338958, 59188, 231811, 23217, 423393]
private theorem eq54 : m52 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-5, 8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [93908, 48222, 64482, 69728, 10153, 94191, 34409, 109173, 284593, 94047, 199368, 27830, 10165,
    42580, 994, 239546, 27196, 70963, 63680, 199740, 13523, 71657, 10335, 743, 79922, 30693,
    150843, 112551, 63308, 11523, 28285, 27854, 180569, 52975, 97535, 198558, 314995, 65238,
    30436, 74144, 237323, 295916, 391330, 203201, 214948, 338958, 384103]
private theorem eq55 : m52 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [93908, 48139, 66348, 284593, 94047, 199368, 266451, 10165, 287, 103027, 994, 27830, 180161,
    109173, 139342, 150673, 78913, 199740, 13523, 208860, 3870, 71657, 311543, 206134, 161317,
    10335, 37736, 95355, 150843, 70815, 70963, 63308, 11523, 28275, 35433, 243539, 300316, 243587,
    54124, 290121, 65238, 294710, 30436, 250596, 194356, 378926, 421467, 391330, 203151, 203201,
    214948, 59194, 231811, 23217, 384103]
private theorem eq56 : m52 ||| fastAccum 10005 maskTab 15 pool (3, 3, 5) (-7, 8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,4,3) (1,0,1) R07.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,4,1) (1,0,1) R07.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,3,5) (3,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,3,5) (1,2,-1) (1,0,1) R07.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done49 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq49
    sp49
private theorem done50 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done47 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done54 : Certified 23 29 dirs23 dirs29 (3,3,5) (-5,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (3,3,5) (-7,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done52 : Certified 23 29 dirs23 dirs29 (3,3,5) (-3,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,3,5) (-1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 23 29 dirs23 dirs29 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo8.R07.PosY
