/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R07Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R07.PosY
/-- Packed bitset 0 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask0 : Nat := sunMask% [
  "ffffffc9a88fffffffc8af99f8a88dffa889c8f98bc8f889g12/efbaebcab98bcfa999ccfccfebaeabcfee",
  "cfeeffefc8a889cba889c8aa89eafafbeffafbeafaffeefbfbeafafbfffafbeafbffeefeffeafafbffffff",
  "effeffeafbfbfffbfbeefefffbfffbfefeffeafeffeafafbeffeffeafbfbf8b889ffaaabf8e8cdf8aa99f8",
  "a88fffa899f8f9fbf8fc89g19/cb98bfca899f9bd9ffaaeaffdfecffaaeaff8f889fdeecdf8aa89eabafbc",
  "9a8f9c8ecfdc8a8f9ffffffffacf9ccf9ffc8f8f9c8a8f9ffffffefaafbc8b9ffcca8ffeaaeffeaaefbcce",
  "efffaaefbd9b9f9cfaff9ffffffc8b889c9f989dfff9dcca899ffffffffa8f9caf98beafeabeaaafffffff",
  "fefaafbeabbbffdb999c8ac8feaaeabcdefcfeaafabcfa8e9d9b999e8aa89ffffffcba889c8e89dd9b999c",
  "8af89fffccdc8f98bf9f999c8e889ffffffeffafbffffffddb999ccfc8feabeabcceecfeaafabcca88fcba",
  "889eaaafbcfffcbc9fe8fc8fa8fc8fafbc8fa8ffffb9bc8ff8bc8fa8bccfa8bffffffeffeebffffffccfa8",
  "bc8fe9ffffebbccffcfeefefbddfa8fcffa8bfffffff8bdf9d9af89f9e98dd8adb9f8a989ffb9f9fafbabd",
  "8f98ffbababffffffffbbffd8bf8bffffffd9bdbfffafabdcefcfffffffd8a989ffffffd8bb8beabbabebf",
  "fabebefbfeeefffefababffababeafbebeffbabeaebabffffffefabebfbfbbbffffffeaafafebafabefeff",
  "feaefabeaababebafbbeeababdcba89fdaaa9dcfa8dfeeedddcea89ffffffdcfbfbddfb99g14/aaebdcbb8",
  "bdcba89fffffffeefefdceecffeaeabdcaa89ddaf89deaa89c8f989d9f999c8ef8dc8e8fdcfe8a9ffeaf9c",
  "8f98fc8f8afcaefa9ffffffefeeebc8f98fcce8f9ccec8feaefbbcceeffffffffcce8a9cfe889f8fa89faf",
  "bfbfffffffaebaffaabfbfaebbffffffbfafbaffafbabfaababffffffffabebfffffffeababfaafaffaffa",
  "bfeefefffafebffabaffbfbabfaababfafafbeffaabeafaafeafabfeafaabfffaabeffbabeefeabfbfbbbg",
  "12/eafbabfefaabeafeafebfeabeefeefeafeefeeffefebfeabeafeabd8b88bd9a889d8e89dfaaabbdaa8f",
  "9ffa88bd9f98bdff8fdd8a88bffffffffeeefd8b98bdcaff9f8ac8ffaafabdceecffeefeffaaf89dfeccdf",
  "aababf8b88bc9b88bddf99fc8a89bcaa88bffb8fbc8f98bcaf88fd9f99bffffffefaaebc8b98bddb99bfff",
  "fffeaaeabcceecfefeeabc8a89ff9b8afceeecfeefafbefeaabefebafeeeabbffffffffeaaffefbebeefaa",
  "beeeafbfffffffffbfbeefbabfffbfbeeeeafefeeabffffffefefabeeeaffefeeabeeeeafccffcdc9f8a9f",
  "fffffc9a899e8b8c9fff999c8f98bffffffc8af89ffffffefaafbfdb98bceaaf9c8ac8feaaeabccefcffff",
  "fffd8a889c9a8b9e8ae89f9b899c9aff9cfe89dc9a899g12/c9f99fcffab9c9a8ddffffffefaffbd9b99bc",
  "daaf9c9ac9fefaebbcdeedfebaefbffffffc9a899cdabddcabf89cba8a9c8e8cff9a8d9ffffffffeccdc8f",
  "98fc8fc89g12/efaaebcfbffbffffffeaaeafeaafafffffffeaaeabd9b999cdedcdc8aa8feabfafe9af89e",
  "8ef8de8ff99ecef99ffaf89eaffafe8ff89eaafabg24/e8afaffaafabffffdfeaafabe8af89e9bf89faafa",
  "bffffffc9a8a9eaeaafc8a8b9c8a8a9ffffffc8f9abeafaabg12/efafebdfffffcce8e9ccaeafebaeabcce",
  "eefeaaeefddfdfdcba8a9c8aaa9ffbaabffaaabffeaaffffeffffaabbffaaabffffabfffaabffeeeffffff",
  "fffaaebfffbbfffaaabffaeeffffeafffffffffeeefffeeefffaaabffaaabcfbb89c9b999ffffffc8b9ddc",
  "8f989fff989f8f98bfaf999ccffcdffffffefbfebffffffccf989ffffffffbfabccffcfebbfbbc8b989cdb",
  "989c8bb89c8f88be9f88bc8f88fc9f89fc8ff8bfff88bc8f9abd9f99bc8f88fffffffeffaebccff8bcef88",
  "bcffccfeafeabeeffefffffffc8f88bcff88bc9fa8beebc89fdb999ece88decf999eca899ffaafbecf9cbe",
  "cf989edaa8dffffffefbaebecf9cbffffffecac8ffeaeabeeeeefeeaeabfca889edecddecaa89c8b899c9f",
  "889c8fa8fc8b899f8b889fff889fafb8fc8f8c9c8b88dg12/e8b98bccbac9c8ff8ffffffffdffdfebbeabc",
  "fb889ebbabbc8ba89cab8ebfbacafcae8eddeecfdcabca9ffaaabeefbabcefcedcea8b9ffffffefaaebfff",
  "fffcfa8a9caafefeaafabdeeeffebaeabcff8a9cbf8a9caaae9d8f89fd9a89fd9f99ff8f89fffffffffef9",
  "fd8f9dfd8f89fd8a89fffffffffaaffd8b99fffffffd8ac9ffaaebffeeefffbaebffaa89fddeedfd8aaffc",
  "cbc89c9ac89e8ec8dcfafd9c8ac89ffecfdc8fdcbefffabc8ac89ffffffefaffbf8fdfbccfc89c9af8ffaa",
  "fag13/cfac8dcbac89c8ae8bc8ba9bc9ae89c8ea8dc8aa99c8aa89ffaa89c8fb8bf8ff89dffa89ffffffef",
  "aaefc8bb8fccee8ff8aeffefeeeffcefcfeaaeabcaaa89fdeecdf8aac9"]

/-- Packed bitset 1 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask1 : Nat := sunMask% [
  "ffffffc9a88fffffffc8af99f8a889ffa889c8f98bc8f889g12/efaaebc8b98bcfa899ccfccfeaaeabcfee",
  "cfeeeeefc8a889c9a889c8aa89eafafbeffafbeafaffeafafbeafafbfffafbeafbfbeefeffeafafbffffff",
  "effeffeafbfbfffbfbeefefffbfffbeefeffeafefbeafafbeffeffeafafbf8b889ffaaabf8e88df8a899f8",
  "a88fffa889f8f9fbf8f889g19/8b98bfca899f9bd9ffaaeabfceecffaaeaff8f889fdeccdf8aa89eabafbc",
  "9a8f9c8e8fdc8a8f9ffffffffa8f9c8f9fbc8f8f9c8a8f9ffffffefaafbc8b9ffcca8ffeaaeffeaaefbcce",
  "effeaaefbd9b9f9cfaff9ffffffc8b889c9f889dfff9dc8a899ffffffffa8f9c8f98beafaabeaaafffffff",
  "fefaafbeabbabfdb999c8ac8feaaeabccefcfeaafabcfa889d9b999c8aa89ffffffc9a889c8e88dd9b999c",
  "8af89fffccdc8f98bd9f999c8a889ffffffeffafbffffffddb999c8fc8feaaeabcceecfeaafabc8a88fc9a",
  "889eaaafbcfff8bc9fa8bc8fa8fc8fafbc8fa8bfffb9bc8fb8bc8fa8bc8fa8bffffffeffaebffffffccfa8",
  "bc8fe9feffebbccffcfeafefbc8fa8bcffa8bffffffd8b9f9d9af89d8e98dd8a999f8a989ffa9f9fafbabd",
  "8f98ffaababffffffffbbffd8bf8bffffffd9bd9fffafabdcefcfffffffd8a989ffffffd8ab89eabbabebf",
  "babeaefafeeefffefababffababeafbabeffbabeaababffffffefabebfbbbbbffffffeaafafeaafabefeff",
  "feaafabeaababebabbbeaababdcba89fdaa89dcfa8dfceedddcaa89ffffffdcfbfbddfb99g14/aaebdcbb8",
  "bdcaa89fffffffeefefdceecffeaeabdcaa89ddaa89dcaa89c8f889d9f999c8ef8dc8e8f9cfe889ffe8f9c",
  "8f98fc8f88fc8ef89ffffffefeaebc8f98fcce8f9c8ec8feaefbbcceeffffffffc8e889c9e889f8fa89fab",
  "bfbfffffffaebaffaabbbfaababfffffbfafbabfafbabfaababffffffffabebfffffffeababfaafaffaffa",
  "bfeefefffafabfaababfbfbabfaababfafafbeffaabeafaafeafabfeafaabfffaabeffbabeafaabfbfbbbg",
  "12/eafbabfefaabeafeafeafeabeefeefeafeabeeffefebfaabeafaabd8b889d9a889d8e88dfaaabbd8a8f",
  "9ffa889d8f98bdff8f9d8a889ffffffffeeefd8b98bdcaff9f8ac8ffaaeabdceecffeeeeff8af89ddeccdf",
  "aaaabf8b88bc9a88bd9f99fc8a89bc8a88bffa8fbc8f98bc8f88bd9f99bffffffefaaebc8b98bddb99bfff",
  "fffeaaeabcceecfefaeabc8a89ff9a88fcceecfeefafbefeaabeeeaafeeeabbffffffffeaafeefbabeefaa",
  "beeeafbfffffffffbfbeefbabfffbfbeeeeafefeeabffffffeeeeabeeeafbefeaabeeeaafccffcdc9f889f",
  "fffffc8a899c8a889fff999c8f98bffffffc8af89ffffffefaafbf8b98bcca8f9c8ac8feaaeabccefcffff",
  "fffc8a889c9a899c8aa89f9b899c9aff9cfe89dc9a899g12/c9f99fcff899c9a899ffffffefaffbc9b99bc",
  "da8f9c9ac9febaebbcdeedfebaefbffffffc9a899c9aa99c8bf89c9a889c8e88ff8a899ffffffffeccdc8f",
  "98bc8f889g12/efaaebcfbffbffffffeaaeafeaaeabffffffeaaeabd9b999cdeccdc8aa8feabfabe9af89e",
  "8ef8de8ff99e8af89ffaf89eaffafe8ff89eaafabg24/e8af8ffaafabffffdfeaafabe8af89e9af89faafa",
  "bffffffc9a8a9eaeaafc8a8b9c8a8a9ffffffc8f9abeafaabg12/efafebddffffcca8a9c8acafeaaeabcce",
  "eefeaaeabddfdfdc9a8a9c8aaa9ffbaabffaaabffeaaffffeffffaaabffaaabfffbabfffaabffeeeffffff",
  "fffaaebfffbbbffaaabffaeaffffeafffffffffaeafffeeefffaaabffaaabcfb989c9b989ffffffc8b999c",
  "8b989fff989f8f98bf8f989ccffcdffffffefbfebffffffccb989ffffffffbfabccffcfeabfbbc8b989c9b",
  "989c8bb89c8f88bc9f88bc8f88fc8f89bc8ff8bfff88bc8f98bd9f99bc8f88fffffffeffaebc8ff8bccf88",
  "bcffc8feafeabeeffefffffffc8f88bcff88bc8fa8becb889fdb999ece88decf899eca889ffaafbecf98be",
  "cf889eca889ffffffefaaebecf98bffffffecac8ffeaeabeeeeefeeaeabeca889edecddecaa89c8b889c9f",
  "889c8f88fc8b899f8b889fff889f8f98fc8f889c8b889g12/c8b98bccb889c8ff8fffffffddffdfeabeabc",
  "fb889ebbabbc8ba89cab8a9fba8afcae8adceecfdcaa8a9ffaaabeafbabcefcedcaa8a9ffffffefaaebfff",
  "fffcea8a9caafafeaaeabceeeffeaaeabcff8a9cbf8a9caaaa9d8f89fd9a89fd9f99fd8f89fffffffffaf9",
  "fd8f99fd8f89fd8a89fffffffffaaffd8b99fffffffd8ac9ffaaebffeeefffaaebfd8a89fddecdfd8aaffc",
  "8bc89c9ac89c8ec8dcfaf99c8ac89ffecfdc8fd8befffabc8ac89ffffffefaffbf8fdfbccfc89c8af8feaa",
  "fabg12/cfac89c9ac89c8ae89c8ba89c9aa89c8ea8dc8aa99c8aa89ffaa89c8fb8bf8ff89cffa89ffffffe",
  "faaefc8bb8fccaa8ff8aeffefeeeffcefcfeaaeabc8aa89fdeecdf8aa89"]

/-- Packed bitset 2 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask2 : Nat := sunMask% [
  "fffffffbeaag14/bbbbfffeaebfafbbbfafaabg14/baebffbbabffaffbfffeeffbbfbbfffeeffeffeg25/e",
  "ffaffebffffeeffffeafafffffaffeffbfffefeffeefeffffffffeffefffefffffffbfffefefffbfffffff",
  "efffffefffefag15/effefffefeffeffeffceffdfeefeffffffffdfffffcfdcdg21/ddffffdddfffffffef",
  "feffdffdffeefeffcfdcdg12/eefefff9a9fbccfcfdd8b8f9ffffffffecf9ccfdffdcfcfdg12/efaffbeab",
  "9fffcaffffaaeffefaefbccfefffaaeffdffdfdg13/bbfbbfbffbbffffbfffbffbg22/bg15/bffbfbbfbff",
  "fffbbfbbfbg15/bffbffbffbg19/bbbbfddfdddg18/d9f99bfdfdddddfdddg19/db999ddffbffbbfbbddff",
  "dffbffbbddfd9g19/c9fe8fc8fe8fccfeffebfabffffbdbffffffcffa8fccffcg10/eebfffffffcfacbdff",
  "efffffebfccffcffefefbddg17/8fffbd9ffcff9fdefd9edfbfffffffffbfbfbfbfff8f9cg16/bfffaffcb",
  "ffffffdffdffffefebdcffcfffffffd8f9cg13/eabfefefffefffffffeeefffefbbffffffffeafffffffbe",
  "feeg10/effbeffbfbfffffffffaafeffbffffeffffffbefefeabg17/bb9bfffffdffff9dfffffdg15/bfbf",
  "fffdg15/bbfbffbf9bffbb99g20/bfbbffbb99g12/e9ff99f9ffb9e8ff8deceffdefeffbffeffbe9ff9fe8",
  "ffeg15/efebeaff9ffffffbfdfffffaefbbecg10/efffa9g31/eeffffaefbffffffffafbbg21/afeffffff",
  "ffeafabfaafaffaffbbffffefffafebffbbbg14/afafbfffaabffffffeafaffeafaafffffefeffbbbfefee",
  "g20/bffbbfffaabfafefffbfeabfffffffefeefeeffeg15/b8aff9afb9f8fefdfaabfbffaafbffe9ebf9ff",
  "bbfffffdfdfcefffffffffeeeffffdfffdaff9fcacaffaafbbfcfeefffefeg20/8b88bd9b88bddfd9fc8a8",
  "g11/8fbd8fffbcefcdg15/aaeffab98ffdb9dbffffffeaaeabcffeffffeeefdbbf9g13/eeffffefefafeff",
  "fafeeeffbffffffffefeffefffbeeffabeeg15/beeffabfffffbfeffafeffffbffffffffefabeg18/dffdd",
  "f9f9bdfffffff9b9f9ffbbfbfff9d9f9f99ffffffffdffddffffffffbbfbffb99bffbfffffbdfffbbfbbff",
  "ffdffffffff9f999g13/9b89fc9afffcffc9fd9b9g14/cbf99feffabfcdfcdfffffffefag10/dbfffffacb",
  "fefaebfcdffdffffeg21/abffbfbb9b9fbfccffba8f9ffffffffeccdfaf9fffbfc89g14/bbfbffbg10/aee",
  "affbbfbffffffffbbffbfbb99bg13/bffafe9ff8be9fffdeffff9efffbbffffd9ebffbfe9ff89eg30/9ffa",
  "ffbffabffffdfffffefefff89g19/decffeefeafc8affffaaaafffffffddfdffeffeeg26/ce8efffbeafeb",
  "aeafcffeeffabeefddfdg17/abbg20/eebbfffaebffffbbfffaabfffeefffffffffeaebfffbbfffeaabffe",
  "eeffffeag16/eeg13/efbba9ffbfbfffffffccfdfdg13/cf9bbfffd99ecffcdg19/df9d9g10/abccffcfff",
  "bfbbccb9c9g12/e8f88bfbfaabcafcfff9f8ffeaffabfff9cbd8ffbbfffffffcfccfffffffefffebeeff8b",
  "fef8abdffcefeefebfeeffefffffffd8f8abg12/eefffbfdff9feeffbfecfff9eeefffffeffbeefffbffff",
  "bdeffffdg11/befffdbg13/eefbfeeffffffefbfffff99g12/e8fc99c9fc8bfaffffd9b9f9febaafffffff",
  "fafbffc8fac9ccfcddg12/eab98bfcbfc9d8ffaffffffffdffdfffbeabcfba89g14/beefffacaffffffdff",
  "ecfdffbfag17/edfffcg11/eg11/eafffafefffafaffffeg11/cedg15/d9fffbfbfffffbg19/ddffdfdffd",
  "9fddfddg15/bdg18/bfffffffffbfbfffbf9g19/dbbfb9f9fdbddfbff9fffffffffdfff9fdfbffffffddfd",
  "g10/bffbfbfdfbffffffd9bfbfffbfbg13/dffffdg12/e8befbdbbfb9c8ffbdf8abf9eaafabffeaefdefff",
  "ff8ffafdffeedg12/efbbaffceefffceeg15/aaeabcabaa9g12/"]

/-- Packed bitset 3 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask3 : Nat := sunMask% [
  "fffffffbaaag14/bbbbfffeaebfafbbbfafaabg14/baebffbbabffaffbfffeeffbbfbbfffeeffeffeg25/e",
  "ffaffebffffeeffffeafafffffaffeffbfffefeffeefeffffffffeffefffefffffffbfffefefffbfffffff",
  "efffffefffafag15/effefffefeffeffeffceffdfeefeffffffffdfffffcfdcdg21/ddffffdddfffffffef",
  "feffdffdffeefeffcfdcdg12/eefefff9a9fbccfcfdd8b8f9ffffffffecf9ccfdffdcfcfdg12/efaffbeab",
  "9fffcaffffaaeffefaefbccfefffaaeffdffdfdg13/bbfbbfbffbbffffbfffbffbg22/bg15/bffbfbbfbff",
  "fbfbbfbbfbg15/bffbffbffbg19/bbbbfddfdddg18/d9f99bfdfdddddfdddg19/db999ddffbffbbfbbddff",
  "dffbffbbddfd9g19/c9fe8fc8fe8fccfeffebfabffffbdbffffffcffa8fccffcg10/eebfffffffcfacbdff",
  "efffffebfccffcffefefbddg17/8fffbd9ffcff9fdefd9edfbfffffffffbfbfbfbfff8f9cg16/bfffaffcb",
  "ffffffdffdffffefebdcffcfffffffd8f9cg13/eabbefebffefffffffeeefffefbbffffffffeafffffffbe",
  "feeg10/effbeffbfbfffffffffaafeffbffffeffffffbefefeabg17/bb9bfffffdffff9dfffffdg15/bfbf",
  "fffdg15/bbfbffbb9bffbb99g20/bfbbffbb99g12/e9ff99f9ffb9e8ff8de8effdefeffbffeffbe9ff9fe8",
  "ffeg15/efebeaff9ffffffbfdfffffaefbbecg10/efffa9g31/eeffffaefbffffffffafbbg21/afeffffff",
  "ffeafabfaafaffaffbbffffefffafebffbbbg14/afafbfffaabffffffeafaffeafaafffffefeffbbbfefee",
  "g20/bfbbbfffaabfafefffbfeabfffffffefeefeeffeg15/b8aff9afb9f8fefdfaabfbffaafbffe9ebf9ff",
  "bbfffffdfdfcefffffffffeeeffffdfffdaff9f8acaffaafbbfcfeefffefeg20/8b88bd9b88bddfd9fc8a8",
  "g11/8fbd8fffbcefcdg15/aaeffab98ffdb9dbffffffeaaeabcffeffffeeefdbbf9g13/eeffffefefafeff",
  "fafeeeffbffffffffefeffefffbeeffabeeg15/beeffabfffffbfeffafeffffbffffffffefabeg18/dffdd",
  "f9f9bdfffffff9b9f9fbbbfbfff9d9f9f99ffffffffdffddffffffffbbfbffb99bffbfffffbdfffbbfbbff",
  "ffdffffffff9f999g13/9b89fc9afffcffc9fd9b9g14/cbf99feffabfcdfcdfffffffefag10/dbffffbacb",
  "fefaebfcdffdffffeg21/abffbfbb9b9fbfccffba8f9ffffffffeccdfaf9fffbfc89g14/bbfbffbg10/aae",
  "affbbfbffffffffbbffbfbb99bg13/bffafe9ff8be9fffdeffff9efffbbffffd9ebffbfe9ff89eg30/9ffa",
  "ffbffabffffdfffffefefff89g19/decffeafeafc8affffaaaafffffffddfdffeffeeg26/ce8efffbeafeb",
  "aeafcffeeffabeefddfdg17/abbg20/eabbfffaebffffbbfffaabfffeefffffffffeaebfffbbfffeaabffe",
  "eeffffeag16/eeg13/efbba9ffbbbfffffffccfdfdg13/cf9bbfff999ecffcdg19/df9d9ffffffffbfabcc",
  "ffcfffbfbbccb9c9g12/e8f88bfbfaabcafcfff9f8ffeaffabfff9cbd8ffbbfffffffcfccfffffffefffeb",
  "eeff8bfef8abdffcefeafebfeeffefffffffd8f8abg12/eefffbfdff9feeffbfecfff9eeefffffeffbeeff",
  "fbffffbdeffffdg11/befffdbg13/eefbfeeffffffefbfffff99g12/e8f899c9f88bfaffffd9b9f9fabaaf",
  "fffffffafbffc8fac9ccfcddg12/eab98bfcbfc9d8ffaffffffffdffdfffbeabcfba89g14/beefffacafff",
  "fffdffecfdffbfag17/edfffcg11/eg11/eafffafefffafaffffeg11/cedg15/d9fffbfbfffffbg19/ddff",
  "dfdffd9fddfddg15/bdg16/bfbfffffffffbfbfffbf9g19/dbbfb9f9fdbddfbff9fffffffffdfff9fdfbff",
  "ffffddfdg10/bffbfbfdfbffffffd9bfbffbbfbg13/dffffdg12/e8bafbdbbfb9c8ffbdf8abf9eaafabffe",
  "aefdefffff8ffafdffeedg12/efbbaffceefffceeg15/aaeabcabaa9g12/"]

/-- Packed bitset 4 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask4 : Nat := sunMask% [
  "ffffffffeaag15/bfffffeafffffbbg21/bfffffbfafffaffffffeefffbg42/bffefffffeeffffeefbffff",
  "fbffeffbg11/effffffffeffeg11/bfffeg13/efffffffffefag22/efeffeffffffeffffeefeg56/eg17/e",
  "g24/a9fffcfcg16/ecffeffdg20/efeffffebdfffdaffffeaeffefaeg10/bg31/bg59/bfffffbfffbfbg15",
  "/bfffffbg23/bbbfdg27/bg34/bbfffffbfffbfffdg35/dfffbfcfffefdfffffefffbffffbg14/ccffeg10",
  "/eeffffffffdfafffffefffffeffdfffeg31/dfffefffffefdffdg11/bfffffbg23/bg17/dg23/bg32/efe",
  "ffffffbffffffffeg11/eg31/eg23/bg139/bfffffbfffffeg47/eg41/bg41/bg10/bbg21/bg17/bfbg40/",
  "bg23/bbg10/bbg35/bg10/eg15/eg18/b9bfffafbffdfeg10/abffffebefffffbg11/efffffffffeeeffff",
  "ffffdaffffdafafffaffffffeeg26/dfbbffffffffdfdg17/9g29/bfffff9bffdf9g30/bg23/bffffffffe",
  "eg11/efeg32/eg11/effafeg15/bg39/bdffffbg12/dg28/bdffffbfffffbdffffbg45/effeg20/effbg20",
  "/eg20/eg40/bfffffbbbffffeeffffeg10/eeeg27/bg18/eafffbg17/bbbg17/bfefffffedffffefffffff",
  "ffbfffffffefffbfffffffeg30/dffeg23/bg22/cffeffeffcefffffeffbg10/dg33/dfcfffffebfeffeff",
  "dg32/bbg21/efbffffag17/eefffffffffebeffffbbffffaafffeeeffffeg34/bfbfffbfbfffffffdffdg1",
  "7/9bffffffffdg23/df9g14/dfffffffbg24/9bffffabfcefefffffdffeeffbffffdffffffbg26/effbfff",
  "f8bfffffffeefeg15/efabg23/bg13/eeg10/eg11/eg36/eg14/bg20/dfdbfcffcafffffffdfbdfffebbag",
  "10/bffffffffcdfcg15/ebbbffdbfeffcffeg15/bfbfefbabg15/bg17/ecffffffeg22/cg11/eg11/eafff",
  "afefffbffffffeg29/dbfffffbg37/ddg18/bdg34/bfbg19/dfffbffffdg17/dfffffdffffffffdffdg10/",
  "bffffffdg10/bfbg38/dffffdfbfbfccfffffeafffeeafafffeg15/dfffeg17/effdeffffeeg17/bfbfeeb",
  "fbg13/"]

/-- Packed bitset 5 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask5 : Nat := sunMask% [
  "fffffffdbg17/bg39/dfbfffdfbffffdffffffbg45/efffffefffffeg11/eeg10/eg11/effffffeg11/eg2",
  "3/eg10/eeffffffbfbfffafaffeefefffefffffafag38/cbfffffbfbffdbfbffeafffffffefffffbg14/df",
  "faffffffffdaffffcg18/afffecg22/efeffffcbfffedafffffafffeeag11/bg28/dffafffffffcfeg11/a",
  "fffeeg10/eebfffffffffefeffffeffbffdffbffcefag11/efffbfffcfag10/cffefffffffffbfbfdfffff",
  "dfbfffffffbg11/bg11/bg19/dfffbfffffbg19/dg23/cdffbfcfffefdfffffefffbfffffbffeffbffffff",
  "fcfffag19/ddffbffeffbg11/effffffffdg18/bfffdfafafffefefdg13/bfffffffbg25/dfbfbg11/bfff",
  "bg15/dfafffffffffdfffag13/efefffefefffffbfffffefffeg11/eeg29/eefffeg18/eag10/efffffdff",
  "fffdg29/dg26/effcffefffffefffffffffefffffffeffffffffceg10/effeg13/efefefefefffefefefff",
  "ffffeg25/efefffffffefefffffefeg35/eg21/efffffffbg11/bffffffffebfafffffffffefeg14/eafag",
  "11/efffffffffeg10/effag11/efefffefffffffefffffffffafefffbg35/afffffafeg17/eeg10/eeffbf",
  "ffbfffddefbffcefffffbg11/bfaffdffbfffffffdfbfafffffffffefeg14/cafafffbfffffffeg20/effa",
  "g131/bfffffffefeg11/efaffeg29/eg11/effafeg15/bfffefffffffffefffaffffffffdg10/dfbfffffb",
  "g10/dg10/ddbg17/bfffdfbfffffbfffffbg15/ddg11/dg126/bfffffbfffffeg71/ag11/bfffffbg17/bf",
  "bfedafbfecffefefffffffefffffafafeeg10/efbfag26/cafefffbg11/bfbfefeg10/effaffffffffdfff",
  "fefffffcfffffeg12/dg22/eg11/cdg10/eg17/ddg18/bfbfffafag15/efbg23/efffffffffefefffffbff",
  "fbfafffafeg21/eg17/bfbfddbfbfffffffdfbg13/bffdffbffffffffdg22/ddg12/bg11/bg21/dfffbffd",
  "ffafdeffeg11/afffffafffffbg23/efdcffafdfffbffffffffeg16/dg11/ddffafffbffffdbfbffdffffe",
  "fffffefbfffffffffeeg10/efbg34/ebg13/bfffbfffffffffedffbfdfffbfcfffaffeffffcfbfffffbfaf",
  "ffffaffeffbfffffffcebfag14/ebfbfffbfeffeffeg15/bfbfefbfffffffffceffeg21/eg19/bffffffff",
  "fbfbfffffffffeg11/afbfffafefffbg43/bg21/eg16/ebg11/effffeg18/ag11/bfbffeg11/effffdfbff",
  "fcfffffefefffcfag11/efffeg11/cfbfffffffffefeg17/ag33/efffffddffffcfafafcdffffffafffefa",
  "fafffafffeeffbfffffffdfffag13/dcffffcdeffffeag17/bfbfceag15/"]

/-- Packed bitset 6 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask6 : Nat := sunMask% [
  "fffffffdbg17/bg52/dg119/eg42/bfffffag17/bg41/bg10/dbg46/deg23/ag29/eg11/eg23/bg31/efff",
  "ffffcfeg11/ag17/bg11/efffffffbfffffffffefag11/efffbfffefag23/bfffffffffdfffffffffbg23/",
  "bg29/bg43/eg27/bg17/bg26/effbg11/eg27/bfffffafefffffffdg13/bg35/bg35/ag35/efffffbg52/e",
  "eg115/eg17/eg45/eg41/efeg83/bg21/bfbg101/bg47/bg39/bfffddeg23/bfag13/dg13/eg16/dag13/e",
  "g163/eg15/ag47/ag17/bg37/dfbfffffbg41/bg11/bg379/bg26/dg10/cg223/bfffddbg25/bg14/dg48/",
  "bg21/dffffffdffeg17/bfffffag29/eg57/bg15/eg31/bg49/bfffbg25/efffffffffbfffffbfffffffbg",
  "15/bfbg15/bfbfffffeffeg18/bfbfffbg67/bg27/bg101/eg37/bg25/cg11/cg13/eg15/dfbg29/eg40/d",
  "g30/bg47/bg17/bfffffbg15/"]

/-- Packed bitset 7 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask7 : Nat := sunMask% [
  "ffffffffbg17/bg41/bfffffbg57/efffffeg17/eg11/eg30/eg23/eg18/bfffffaffffeg12/bg40/ebfff",
  "ffbfbg23/bg27/affffcg18/afffeg25/effffefffffdafffffag17/bg39/efeg11/bfffeg25/efffffffb",
  "fffffbfffefbg11/efffbfffefbg23/bfffdg27/bg35/bfffffbg19/dg29/cfffefdfffffffffbg11/bfff",
  "ffffcfffeg19/ddfffffeffbg11/effffffffdg22/dfefffffffefdg83/dg35/efefffffbfffffefffeg11",
  "/eg31/eg23/bg79/efffffefffffeg17/eg37/efffefeg17/eg27/eg83/bg11/bg39/bfbg73/efffbg35/b",
  "fffffbg19/eeg18/bfffffeffffdg26/bg11/efffffffffefeg14/dafbg11/eg165/eg11/eg34/eg11/eff",
  "ag17/bg39/bfffffbg41/bfffffbfffffbg161/bfffffbg89/bfffffbg21/efffffeeffffeg17/eg11/eg3",
  "0/eg52/efffffcg54/dg28/ddg18/bfffffag19/bg23/efffffffffefefffffbfffffafffafeg39/bfffff",
  "bg31/bffffffffdg23/dg24/bg21/dg11/deg14/bg35/efffffffdfffbg79/eg63/bg19/dfffffcg11/cfb",
  "fffffbfbg11/bfffffffcg18/ebfbfffbfeffeffeg15/bfbfefbg55/bg33/efbfffafeg163/cg25/efffeg",
  "11/cg13/eg17/ag39/ddffffcfafffcdffffffag11/ag15/dfffeg14/effffddeffffeeg17/bfbfcebg15/"]

/-- Packed bitset 8 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask8 : Nat := sunMask% [
  "fffffffdbg65/bg82/eg41/eg23/eg18/bfffffaffffeffefffffffffbg47/bfbffdbfbg17/bg14/dffaff",
  "ffffffdaffffcg18/ag29/effffdfffffdafffffag71/afffeg13/bg11/efffffffbfffffbfffefbg11/ef",
  "ffbfffefag23/bfffdfffffdfffffffffbg11/bg11/bg23/bfffffbg19/dg33/efdfffffffffbfffffbffe",
  "ffbfffffffdfffbg19/ddfffffeffbg11/eg31/dfafffffffefdg13/bfffffffbg27/bfbg11/bg21/ag13/",
  "ag19/efefffffbfffffefffeg43/eg115/eg17/effffffffeg80/efffffffefffffffffeg35/eg29/bg11/",
  "bfffffffffbfbg79/eg21/bfefffbg35/bfffffbg35/bfffbfffdfeg25/bg13/dg13/efeg15/ag13/eg23/",
  "ag153/efbffeg41/effag17/bfffefffffffffefffeg19/dfbfffffbg21/dfbg17/bfffdfbfffffbg281/b",
  "fffffag23/ag19/bg27/ag17/bfbg17/bffffffffdffffefffffcg18/dg35/dg28/ddg18/bfffffag53/ef",
  "efffffbfffffafffafeg39/bfffdfbg25/bffdffbffffffffdg23/dg24/bg21/dg11/deffeg11/bg43/dff",
  "fbg37/ddffefffbg23/bfffffffffeg63/bg13/efffbfffffffcg11/cg18/eg10/dg27/effeffeg19/eg57",
  "/bfffffffffbfbfffffffffeg17/afeg87/bg69/dfbfffcg29/eg11/dfbg11/eg17/eg39/dfffffdfbg23/",
  "bfffffffbfffffffdfffbg14/dffffdfffffffbg17/bfbfdfbg15/"]

/-- Packed bitset 9 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask9 : Nat := sunMask% [
  "9bafffcbf9fccfcffd8b8cffdfccfc8b9ffccfccff9b9ffdffffff8f88fcabfefecfcffffb98fc9b99ff9b",
  "d9fffbaffe8b8ffcabfaffffffff8feafca9c8ff61f0ff654cff290fff7f44ff213fff3ff1ffabbfff3d38",
  "ffffffff23f2ffb11ffffb88ff311fffe343fff32fff21f3ff37f2ffffffff65f6ff45fcff4ff6f467feff",
  "4ffff7d5fcf5f7fff67ff7f7cdfffcffffff45fff567f6f6f7fff7f7fcf4d5f6ff47fffff7fff74df7g14/",
  "45f6f45564ff45f0f0456ff50104f35544f40f1fff0f41f3d98ffa0db0f60f00f023fff2fdcffcf319f133",
  "22ff0340fff33fff0103f023f2f3ffffff455ff4efeeff63faf2ffffff3b2efb776ef6ffffffef6ef7abaf",
  "fa3f3bff272af6a3faf3a32ff3f33bf3bbafffe36afff32ff263afff23faf3ffffff6f6ff67766ff47f4ff",
  "474cf56f6ff7ffffff477ff44f6ff7cfcffc5ffcf6c746f4ffffffc74ff4f74cf45744ff4f44fff77ff74f",
  "f7f467f6f7ffffff4756fc4544ff55f1ff455cf50504f3f54ff4059ff0g12/1d31ff0500f027f2f2858ff0",
  "fd98f01f40ff0740fff72ff20f03f067g16/03a1ff43fff847cdfd03f5fbd7f5fc179ff90feffb8f8ff80f",
  "bffe0781fa67f7ff939ff9ff8bf81f83ff83c1fff3bffa0383f823f3fbffffff03c3f8f900fff1f1f0ffff",
  "fff1f4f3fffffff11ff0ffc8fbff8ffafffffff500f8f3f6f2f14ff0ff0bf0f110fff360fff32ff2f103ff",
  "fff2f3fffffff342f8898fff51f1f4454cf58104f75544f4019ff4ff40f7cdcfff2f32f64700f4ffffff81",
  "0ff4f108f4110fff034ffff32ff60103ff23f2fffffffff142f4d111ffc1f0ffc54fffa1f4ffffffff811f",
  "ff8f40ff8bafff9f30ff9f80ffb3faffab2ffff908ff9113ff8342fff33fff81f3ffa3f2ffffffff8342ff",
  "1119ff41f5f2fdfdfd898dffddcffc233ff30f41f3f98ffa8ff9fe054ff023f3f2911ff5f1f9f2f989ff03",
  "41ffffffff5567f4g12/016bf81542ff55f2f055cfff9546ffffffff355ff2ffffff9ddff81d73ff9543f0",
  "77f2f2f5cffff54af05f57ff9feafff76ff21543f077f6f7ffffff1d43f06322ff63f6f26f6ef72326f3ff",
  "eefeabbffa2f62f7afaffe2f32f62fa2f633f3f3bfaffaf72af27f6eff6362fffbbffag18/2b63f28f8bff",
  "5ff1f14f4df52f2ff3dfddfc0f1ff0ffffffcf8ffcfff3f60f11f02ff3f2ffffffff09f09f89ff0ff1ffff",
  "ffff4f03f42ff3f3ffffff0f4ff8cd8fffc9fff8cdcffdffcfffffffff999fff8fdffb898ffc8dbffeafaf",
  "fbaffffa898ff8f99ff9f98fffcbdffffbaffbffffffeg11/89cfff4545ff45f0f04f4cf58704f3f5f4f41",
  "51ff0g12/8db8ff05f2f027f2ffc50ff8f52ff41520ff0f44ffff2ff2050bf0g12/27f2fa0190ff51f5f14",
  "d5cf50114f7555cf5111ff0ffffff899ff80d30f64554f467f6f69f9ff8ffffff1110ff8bd8fff33ff2fff",
  "ffff3f2ffffffff4556f40b00ff6bf2f34d4cff4dc4ff5f44fd0d1ff14f64ff898ff96d32f72f22f32bf2f",
  "b898ff9fd08ff99f0fffffffffbafff0f4ff12bf3f3ffffff4d46f5034fff63fffccf4fff034fff574ffd1",
  "35ffd0fcg16/75ffd67fffe834ffcf34ffc574fff075ffff36fffffffff23g10/474ffc0f24ff41f4f04d6",
  "cf5012df75564f5013fff2feff38faff82d34f60534f427fff2913ff1f32ef31524ff8ff4ffff3ff30127f",
  "023f6f3ffffff0166f08988ffcdf8f8ddccfd99fdfbdfccfdcddfffffc8ffabaffe8db8fe8d88f8affafac",
  "98ffaf988f89988ff8bc8fffffffe898bfffbfafbffffffa9caffa362ff63f2f3ffffff67e6f77766f6abf",
  "ffa6f62f3ffffff2f72f6ffffff67fff7b37ff3f37afa33f3ffb373fff3fff22363f223f2f3ffffff236af",
  "20310ff71f0fa454cff0304f35544f4851ff28f4ff3ffffff0d30f68d98f8f3f6f2814ff0ff08ff1100ff8",
  "fccfff72ff211f3fff3f2f3ffffff4546f4f100ff51f1f3cfccff210ff35f44f4011ff04f44f789fff8fd3",
  "6f60f00f223f2f2810ff0f109f01100ff0340fff32ff60103f0g19/1f0ff61f4f965fcf523f4f777f4fdff",
  "ffff2ff2f3f9fff96ff0f725fff9ffffffa1fff1f1f8f931f8ff2bf2fff3fff331f3f12ff2f3ffffffa9ff",
  "f9fffffffff0f2f54cf5f98cfbffffffff1ff0ff40f3ff8ffffdb8fff732f2f3f2f2f10ff0f108f0f999ff",
  "f35ffff32ff2f503f0g13/142f82b2aff49f8ff4d4cff890cffffffff4d5fff2f6aff898fff0d38ff0ffaf",
  "f2bffff894fffffffff1919ff1b48fffbafff0dfbff2bfaffffffff4f4fff0104ff43f0f8g12/5544f4093",
  "ff08fcffbf98ff8ffffff1531f123f2f2850ffff108f01100ff4340fff32ff20103f0f3f3f3ffffff2362f",
  "2f1f2ff51f3f145fef521fffbf7f6f4ffffff0ff2f389fff80df6f645f2f0g13/1faf4ffffff03fafff3ff",
  "f38ff7f0f3fff3ffffff01f2f0"]

/-- Packed bitset 10 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask10 : Nat := sunMask% [
  "8b8fffcbf8fccfcffd8b8cffdfccfc8b9ffccfccff9b9ffdffffff8f88fcabfafecfcffffb88fc9b88ff9b",
  "d9fffbaffe8b8bfcabfaffffffff8bcafca988ff61f0ff654cff210fff7f44ff211fff3ff1ffabafff2d30",
  "ffffffff23f2ffb11ffff988ff311fff2340fff32fff21f3ff23f2ffffffff65f6ff45f4ff4ff4f467fef7",
  "4ffff755f4f4f7fff67ff7f7cdfffcffffff45fff467f6f6f7fff7f5fcf455f4ff47fffff7fff745f7g14/",
  "45f6f44544ff41f0f0454ff50104f35544f40f1fff0f40f3898ff80d30f60f00f023fff2fdcffcf119f133",
  "22ff0340fff33fff0103f023f2f3ffffff454ff4efeeff63faf2ffffff232ef3776ef6ffffff6f6ef7abaf",
  "fa3f3bff272af223faf2a32ff2f33bf3bbafff236afff32ff2232bff23faf3ffffff676ef66766ff47f4ff",
  "474cf5676ff7ffffff475ff44f4ff7cfcffc4f74f64744f4ffffffc74ff4f74cf45744ff4744fff77ff747",
  "f7f467f6f7ffffff4746f44544ff55f1ff454cf50504f3f54ff4051ff0g12/1d31ff0500f027f2f2850ff0",
  "f508f01f00ff0740fff72ff20f03f067fff7g12/0381ff43fff847cdfd03f5fb57f5fc139ff90fcffb8b8f",
  "f80fbffe0781f867f7ff939ff9ff89f81f81ff03c1fff3affa0383f823f3fbffffff03c3f8f100fff1f0f0",
  "fffffff1f4f3fffffff11ff0ffc8fbff8ff8fffffff500f0f3f2f2f10ff0ff08f0f100fff340fff32ff2f1",
  "03fffff2f3fffffff142f0898fff41f0f4454cf50104f75544f4011ff4ff40f7cdcfff2f32f60500f4ffff",
  "ff810ff4f108f4110fff034ffff32ff60103ff23f2fffffffff142f49111ffc1f0ffc54fff81f4ffffffff",
  "811fff8f40ff898fff8d30ff8f00ffa3f2ffa32ffff108ff9111ff8340fff32fff81f3ffa3f2ffffffff81",
  "42ff1111ff41f1f0fdfdfd898dfbddcdfc233ff20f41f3f98ff88db9fe050ff023f3f2911ff1f1f9f0f989",
  "ff0341ffffffff4547f4g12/0143f01542ff55f2f0554eff1546ffffffff155ff0ffffff9dcff81d72ff15",
  "42f037f2f2f54ffff54af05f57ff9fcafff76ff21543f077f6f7ffffff1542f02322ff63f2f2676ef72326",
  "f3ffeefeabbffa2f62f3abaffa2f32f62722f233f3f3abaffaf32af27766ff2362fffbaffag18/2362f28f",
  "89ff5ff1f14f4df52f27f3dfcdfc0f1ff0ffffff8f8ff8fff3f60f01f02ff3f2ffffffff09f09f89ff0ff1",
  "ffffffff0f03f02ff3f3ffffff0f4ff0898fffc9fff8cdcffdfdcfffffffff999fff8fcffb898ff88dbffe",
  "afaffaabfffa898ff8f99ff9f98fff8bcffffbaffaffffffeg11/89cfff4544ff45f0f04f4cf50504f3f5f",
  "4f4051ff0g12/8db8ff05f0f027f2ff850ff0f50ff01500ff0740fff72ff20503f0g12/27f2f20110ff51f",
  "1f1455cf50114f35554f4011ff0ffffff899ff80d30f64554f467f6f68f9ff8ffffff1110ff8bd8fff33ff",
  "2fffffff3f2ffffffff4556f40900ff6bf2f34d4cff4d44f75d44f5091ff14f44f7898ff90d30f72f22f32",
  "bf2f3898ff9f908ff19f0fffffffffb2fff0f0ff12bf2f3ffffff4d46f5034fff43fffc474ffd034fff574",
  "ffc135ffd0f4g16/75ffd67fffe834ffcf34ffc574fff034ffff36ffeffffff23g10/474ffc0f24ff41f4f",
  "0456cf50124f35564f4013fff0f6ff38faff80d34f60524f023fff2913ff1f32ef21124ff0ff4ffff3ff30",
  "127f023f6f3ffffff0166f08988ffc9f8f8cdccfd99fdfbddccfccddfffffc8fbabaffa8db8fe8d88f8abf",
  "afa898ff8f988f89988ff8bc8ffffeffe898bfffbfafbffffff89caff2362ff63f2f2ffffff6766f77766f",
  "6abfffa2f62f3ffffff2f72f6ffffff67fff6b37ff3f36af23373ff3373fff3fff22363f223f2f3ffffff2",
  "362f20100ff41f0f0454cff0104f35544f4011ff00f4ff3ffffff0d30f68d88f8f3f2f2810ff0ff08ff110",
  "0ff8bc8fff32ff211f3fff3f2f3ffffff4546f4f100ff51f1f1cdccfd010ff35f44f4011ff04f44f789fff",
  "8fd30f60f00f023f2f2810ff0f108f01100ff0340fff32ff20103f0g19/1f0ff61f0f165fcf521f4f375f4",
  "f5ffffff2ff0f3f9fff92df0f725fff1ffffffa1fff1f1f8f131f0ff23f0fff3fff321f3f12ff2f3ffffff",
  "a9fff9fffffffff0f0f54cf5f98cfbffffffff1ff0ff40f3ff8ffffdb8fff722f2f3f2f2f10ff0f108f0f9",
  "99fff34ffff32ff2f103f0g13/142f02b2aff49f8ff4d4cff090cffffffff091fff2f6aff898fff0d38ff0",
  "df8ff2bffff890fffffffff1919ff0b48fffbafff09fbff2bfaffffffff4d4eff0100ff41f0f0g12/5544f",
  "4011ff08fcffbf98ff8ffffff1511f123f2f2810ffff108f01100ff0340fff32ff20103f0f3f2f3ffffff2",
  "362f2f1f2ff51f3f145fef501fff3f5f6f4ffffff0ff2f389fff80df2f605f2f0g13/1faf0ffffff03f2ff",
  "f3fff30ff3f0f3fff3ffffff01f2f0"]

/-- Packed bitset 11 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask11 : Nat := sunMask% [
  "fbfffffffbffffffffebaeffffffffebffffefeffffbbfffffffffefaeffeffeffefeffffbfffffffbfffb",
  "fffffbffffffeg21/edccff6ff0ff6f5cff6b0fff7f4cffe17fff7ff9g10/7cffffffffeff2ffff5ffffbf",
  "8ff751ffff357fff33ffff9fbff77fag15/7fffffff7g15/5fdg15/dg11/7g17/7g11/7fffff7fffffdf7g",
  "21/defffeff9ffcdffffcb9cffddecffffdfffcfcdffddcfffddfcffcf8cffefffffffcffffbf9fffbaaff",
  "efccfffbfffff98bffebg16/efeefffffeg10/aeg14/ef6fffebbfffffffff67feffeffeffeb6ffff3ffff",
  "fbafffe36efff3bffff3afff67feg20/6ff6ff4f5cg14/6fffffcf6fffefdfff5fffffef46g15/7fdffd74",
  "6ff6f44g11/7ffe7feg20/dfffff4dfcff47c4fff5efff65g16/5df5ff478fff6ff6ffefcffffff8ff5fc0",
  "ff67c4g10/83ff77g16/63f1ff4fffff4ffdff43f5fffffdff7fffff4g11/4ffffffff5ff6ff7fffbg10/5",
  "ff3ffe3f7fffbg10/63fbg16/eeg28/5fffffcdffff8g11/04fffff7ffffcffffffbffff10fffff5ffff3f",
  "ffff03fffffag15/9dffffff3fffdffffff57fffd57fff9ffffffdbfffddffffff7ffff17g10/3ffff9fbf",
  "ff91ffffb7fffff7ffffd9bfffbfbg15/9g11/ddg16/5dfffffcffffbag11/9g10/bag10/1bffffbcffff3",
  "bffff9g142/7542ff7ff2g10/ceffffffff755g10/ddfff7d77ffffdg11/cffff5faff7f57ffffeefff77f",
  "fff543ff77feg14/6fe2ff7fffff6ffeff7337ffffeeffffffff7f6fffffffff6f7effefe7ff7ff3ffffag",
  "11/6eff636ffffbbg27/efcbff5ff1ff4f5dff6f2g21/cf8fffffffff4f1fff7ff3g11/9ffdf89ffeffdg1",
  "0/03ff7ffbg14/efefffefffffefffffffeg10/bg10/ebafffefffffefafffffffffebag10/befffebffff",
  "fbg10/eg18/54ffffff8ffffdcfff704fff5f4fffddg16/dfcfffff7fffff2ffff0ffffdffffff20ffff44",
  "ffff3ffff50bg21/1d0ff5ff5ff4dfcff4315g20/ebbfff4df4ff575fff6ff6g15/110fffbddfff33g27/7",
  "b62ff6ff2fffd5cff6fc4ffdf55ff6f5g10/98fff6dffff6f26ff6ff2fffffffffdf8g15/bffffffcfff7b",
  "fbg15/3ffffefffffeffffff3fffff7fffff3ffffeg18/7g10/effffff3fffff7fffff7fffff3g11/bg19/",
  "cffcffcff4dfcff4fffffd5fcffebffff7fffffcfffff6ffeff6ffeg15/3feff7ffeffeffcg14/63feg254",
  "/6f50ff7ff2ffcffcfffff4ff5ffcffef5fffdf4g12/cffcf9cfffff6ffef6ffffff8ff5f00ffefccg17/a",
  "g15/341ff5ff1ffefffff634fff5f4fffe35fff6f4dffdbffffff77ff4f45fffff3ffef6ffff3f9fffffff",
  "f63d5fff37ffffbdbg21/9f4ff6ff4ff6ffdffebfffffff4ffffffff6ffbfff9ffff6ff4ff6g11/ebfffff",
  "9g10/6bfffffbfffff9f3ff6ffag23/2fffd5efffb8cg16/49ffff9ffffdfcfff736fffff6ffff8ffff3fa",
  "fff99bfffb7ffff77fffff47g21/bfbg14/dbddg10/dffffffbffdfbfffffffffdg13/dfffffffffd9fbff",
  "fbddfffffffffdfffffbg17/15fffdff5g22/7fffdffffff99fffffffffd735fffff7ffff1fffffffffd11",
  "7ffff55fff3fffff557fff7g17/dfeffdfffffddffffebfffffffeffffffffdfffffcdffffcffeffcffeg1",
  "5/9faffffffffebfeg15/bg16/"]

/-- Packed bitset 12 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask12 : Nat := sunMask% [
  "fffffffffbffffffffebfeg14/effffffbg12/bffffffeffefeg16/bg12/eg21/effcffeff8ffefffffebd",
  "fffffeeg11/bg11/cg11/ag11/8ffffbffffbg19/ag57/dg85/9ffcdffffdb9cg14/cffdffddg12/9cg10/",
  "cffffffdfffbaeffeffeg10/affffbg25/eg10/aeg14/eg26/eg16/afffefeeg10/efffeffeg20/effeffc",
  "fdcg20/cg11/dfffffffeg18/dfffffeg20/effeg26/effeffefeeffffeg29/effffffeffefeffffffafff",
  "feeg16/ag21/ebffffcfffffefffffdbfdg14/cg41/dfffffeg18/bfbg17/eg52/9dg10/cffffffbffff9c",
  "g16/affffffag23/bg10/dg18/bg16/9g11/bffffffbg22/bg22/9g11/dg65/dfffffbg157/afffffag11/",
  "eg53/ag11/eg32/effaffffffffeffeg10/eeg20/effeffffeg23/eeffefeg39/dfffffcfdfffefag21/cg",
  "13/bg27/eg13/eg21/eg19/eg21/efffffeg17/ebag10/bffffeg17/eg37/8cfffffeg23/eg11/affffag1",
  "1/acffffeeg10/eg22/9f9ffdffdffdffdffdbfdg21/bffffddfdg27/9g41/bfbffeffafffddcffefccg10",
  "/dg10/bg19/bfffffffffdf8g27/bfbg15/bffffefffffeg23/eg66/bg25/cffcdfcffcffffffffeg14/ef",
  "ffffeffefffffeg17/efffffefffffeg14/effeg254/eff8fffffaffcffcfffffcfffffeffffffffdg14/c",
  "ffff9cffffffffeffffffff8ffdffcfffffeg17/ag15/bffffdfffffeffffffbdfffffefffffffffefffff",
  "dg13/dfffffffffeg17/ebg35/9fcffeffcfffffffffbfffffffeffffffffeffbfff9ffffeffcg15/bffff",
  "fdg10/eg17/effag27/ddeffff8cg27/dfcffffbefffffeg11/efff99ffffbg12/eg22/bfbg15/bfdg10/d",
  "ffffffbg28/dg16/bg35/dffffdffdg26/dg19/bg11/9g10/9bg40/dfeffdfffffddfffffbfffffffeffff",
  "ffffdg11/dffeg21/dfafffffffffbg17/bg16/"]

/-- Packed bitset 13 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask13 : Nat := sunMask% [
  "g30/efffffefeg21/effeffefeg52/dfcffeffcffefdfffffdfffffefffeg29/effeffffdffffffdfffddg",
  "24/eg57/dg11/7g17/7g11/7fffff7g37/dffffffffdfdcffffeeffffffffcffdffdffffffffeffffddg10",
  "/cg11/effffffeg10/cfffeg26/eg11/eg14/ef7fffeg17/effeffef7g17/7eg41/effffdcg22/eg18/7g1",
  "5/7fdfff7c6g17/7fffffeg26/effefffffeffffefffeg17/7ff7fff7g10/efeffffffeff7fe6fff7f7g10",
  "/e7g35/dfffffdg101/eg34/cdg16/d5g10/cg12/6fffff7g10/c7fffffeg34/5fffff77g10/dg17/57g10",
  "/7g17/7fffff7fffffdg35/dg17/dfffffdg17/dg11/eg10/7ffffffeffff7g148/7ff6ff7g14/eg26/7ff",
  "7g23/eff7ff7fffffeg11/7g146/dg13/6g35/dg21/dfdg17/4g33/efffffffeg45/efeg33/eg18/5fffff",
  "ffcfffffcg11/6ffffdg18/eg11/6ffffeg11/64ffff6effff7ffff54g22/5ffff5ffffffdffff575g27/7",
  "ffffff75g23/dg10/7g28/7ff6fffffefffffeff7feeg41/7g11/eg50/efffffeg23/eg36/7g17/7g37/cf",
  "fcdfcff5g17/7fffffcfffffeffeg26/7ffeg23/eg257/cfffffeffcffcfffffcfffffeffefdfffdfeg12/",
  "effffddfffffeffefeffffffcfffffcffffeeg17/eg20/5fffffefffff775fff7f6g11/4fffdfffffff7ff",
  "fff5g11/effff7g17/77fffffdg22/dffff6ffcfffffdg11/6ffffffffeffffffdffff6ff6g21/dg23/df7",
  "ffeffeg34/ccg29/efff777fffff6ffffcg17/7fffff7fffff47g41/dg10/dg46/dg17/dg23/5ffffdffdg",
  "26/dffffffdg11/77dg10/dg10/55fffff7ffff7g29/dfeffdg29/dg11/effeg21/dg46/"]

/-- Packed bitset 14 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask14 : Nat := sunMask% [
  "fbg19/eg16/eg17/aefffffefffffffffbg24/eg23/ccff7ff4ffffdcfffb8fff7f4g12/bg11/eg11/2fff",
  "ffffffbf8ffff1fffff57fff77g12/ag23/7g17/dg15/dg11/7g17/7g17/7g37/dffffffffdb9cffdfecff",
  "ffffffdffdffdfcffffffeffffaeg10/cffffffbffffabffffccg10/8bfffbg25/eg33/bg19/efffbfffff",
  "3g13/eg38/7ff6ffdfdcg20/dfffffffdg11/5g16/7fdfff766g17/7fffffeg20/dffffffffeff5fd4ffff",
  "eg21/7ff7fff78ffffff7ffffcffffff8ffdfe0g16/83g21/bfbg11/dfffbfffffffdg29/dg64/eeg28/df",
  "ffffcdffff8g11/04g10/cg11/32fffff5ffff7fffff03fffffag15/9dg10/dffffff57ffff57g10/dbg11",
  "/7ffff17g10/3ffff9fbg10/7fffff7fffff9bg34/dg23/dfffffeg11/9g22/7bfffffcffff7g150/4g17/",
  "cg29/7fffffdg23/5g11/7fffff7g21/7fe6ff7ffffffffeg10/eeffffffff7f6fffffffff7f7effffeg23",
  "/7effff6g35/cg11/dfffff2g23/8g11/1g23/9g17/0g23/eg41/eg23/eg11/eg40/ddg12/cffff04fffff",
  "4ffffdg18/eg11/2ffff8ffffdffffff20ffff4cg10/cg22/9d2ff5ff7fffdfeff53g23/bbfff7ff6fff75",
  "ffffff6g15/713ffffdffff7g30/73fffff7g11/7ffff77g15/bffff7fffffff3ffffffbg39/bfbg33/bg5",
  "3/7g17/7g31/cffdfffffddfeff5g17/7fffffdfffff7ffefffffeg15/7feff7ffefffffcg17/eg254/7fd",
  "4fffffefffffefffff4ff5ffdffffdfffdg14/effffdcfffff6ffffeffffffcfffff4ffffccg17/eg15/b4",
  "1ff5ff5fffffffff34fff5f4g11/4dffdg13/55fffff3ffff6ffff3fbg11/5fff77fffffdg24/7ff7ff7ff",
  "fffffffbfffffff7g11/bfffbg29/bg25/bg29/7fffffffffb8cg22/9g10/736fffff6g22/7fffff7fffff",
  "47g21/bfbg15/bddg10/dffffffbffffbg34/dfbffffddg33/9dg33/dffffff9dg10/77g11/dg10/55ffff",
  "fd5fff7ffffff57g21/dfeffdg12/bg22/ddfffffffefffffeg15/dg13/eg15/bg16/"]

/-- Packed bitset 15 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask15 : Nat := sunMask% [
  "fbg16/effeg14/efeg24/effeg18/bg46/effcffeb8fffffcffffbfffffff9g11/eg11/ag11/8ffffbffff",
  "bffffffbffffbfbfffffag39/dfdg15/dg78/efffffffffcfffffdb9cffdfecffffdfffffddffdfcg11/9c",
  "g10/cffffff9ffffabffffeeg15/bg16/efeeg16/eeg21/bg13/efffffefffbg11/bfffffbfeg44/cfdcg2",
  "0/efffffefdg30/dffffeeffffeg18/eg26/cdfeffcfcefffdeffffdg24/8ffffffeffefcffffffaffdfca",
  "ffffeeg10/bbg23/dg15/bg37/dfffffffffbg54/eeg28/dfffffdfffff8g11/8cg10/cg11/d8g10/bffff",
  "fbbfffffag15/9dg10/dffffffdfffffdffff9ffffffdbg16/9g11/bffffffbfff99ffffbg12/bbg261/dg",
  "118/efeaffffffffeffeg10/eeg10/eg17/eg24/efffbefffffbg29/cbffffffffcfddffefag23/cg11/bf",
  "fffffbg11/bffffdg18/bfffffbg14/efeg17/eg10/bg10/efefffeg17/efeg10/bg22/eg19/cg12/dffff",
  "8dfffffdg35/bffff8g11/a9ffffeg11/bbg21/9f8ffffffffcdfcffcbg22/ebffffeffeg11/eg15/9fbff",
  "fbg47/dddffffddffdfddffffdg10/bdg18/bfffffffffdfdg27/bfbg26/eg18/bffffeg29/eg56/cfffff",
  "fffcdfcffcfffffddfcfffbg10/efffffeffefffffeg17/efffffefffffeg272/efd8ffffffffcffcfffff",
  "cffdffcg28/dcfffffeffefeffffffcffdfc8ffffeeg17/ag16/cfffffffffefffffffcfffdfcfffffdfff",
  "ffcfffdg13/cfffffffffeg56/eg14/ebfffffffeffffffffeffbfffbfffffffeg15/bg17/bg13/bffeg30",
  "/ddffffbfcg16/cdffff9g11/befffffeg11/efffffffffbg35/bfbg15/bg12/dffffffbffffbg40/bg17/",
  "bg17/9dg53/bg11/9fffffffffdf9g40/dg17/bg22/cdg29/dfbfffffffffbg17/bg16/"]

/-- Packed bitset 16 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask16 : Nat := sunMask% [
  "fbffffeffbfeefeg15/effffeefeeg16/aafeabffffefeffffbfeffffbbfffffbfffbfffebfaffeg19/9fb",
  "ff79f0ffedccfffd4fff7f4fffffffffbffbffffffff3fbbffffffffabf2ffff5ffffbc8fffd1fffffcbff",
  "fb7fff2dfbg29/7f7g15/dg11/7fffdfffdfffffffdfff5f7f7fffffff7f7g17/7fff7fdg31/8fcffffffd",
  "b9cffdfccffffffffcfddffdfcffafffefeffaafabfffffffcffffffbffbfabfffff9ffffffffcfcfffabf",
  "ffbg18/6ffaf7fffffffbbg15/ef7efffbffff3f3bffffffffa3faffef7ff7f37bffbfbffffffeffffbg33",
  "/4ff6ffcfccg14/efffffff6fffffdffcfffefefffef4g14/ecfcdf57g14/6ff7fceg18/dfdff55f1ffeff",
  "effdfdcffff4fffcffffcg12/3f33fffd0ff0f7ffffcfcff6ffdcff1f60g14/0f03ffeg18/bfbfffbfffff",
  "ffdfdfbfdfffffdfffffffdg21/9fag15/bf8fffbfffffbfffbfffefffffcfbfffbg13/bfffff9f1f4ffff",
  "fffff4g10/dfffffc8ffffcffafffffffd08faf3g18/b2fffff4fffb3fffff03fffffffbg12/bfffff5fff",
  "f7ffdffdff57ff7f5fffdffffdff57ffffffff3f3bf7ff1bf5ffffffdf7ff7ffdbg10/dfffff7fffdf9bg2",
  "1/7fdffc3f0ffcfcffff3g10/cfdfff9f51ffffefffbf3affff99ffb3ffffff6fffff79ff9733ffffc2fff",
  "73fffcff3ffeg137/3ff3ff7ff3ffffcfffffceg22/dfff3f73ffffdbfffff2ffffcfffff6affff57fffff",
  "bffffffff7f67g20/7ff7ff77fff6effeg10/eeffeffffe7fefffffffff6f76f6ffeff6g14/6efe7f7efff",
  "feffffffffeg35/5ffdffdff2g11/dg11/cffcfffff7ff9g17/6ffaff9g17/0ffcfffffbg19/bffffefeg2",
  "8/beffebfffffffafffffffffefeffefffffbffeg10/bfffbffffffeg18/5f5ffe5f0f6efccg11/4ffffdg",
  "18/effffffffa7f2ffefcffff5fffeb520ffffccffff3ff2e54g22/1f3ff59f7fffddeff511fff5f5eg14/",
  "d9dfff6fb2f6fd5efce7f6g14/d713ffffdbfff3bff2g24/7bf3fffbf3ffffffff7ff7g14/7ff7fffbfffb",
  "7f7fffff3bfbfbfbg27/bg11/bfffbg12/3fffff63fffccfcfffdbcfff7f5fffdffffd0g29/efeffef36ff",
  "effffffffdffff37g27/7ffdff65fcf5cdfffd5g17/6fffffdffffd7ffef7fffef6e7ffffdffff5f7feff5",
  "ffcfffffcg155/7ffeff2g11/6ffff76g10/77g10/72g16/7fffff7bg11/3g14/eg17/bff9fffff8feefee",
  "ffdffcffdfddffcfdfffdg13/befeffbafafffeffcfcffcffd8ffffb8ffffccfffffffa9ffbg21/3f1ffdf",
  "f1f7efefff734fff5f45g10/45ffdffff8ff77f6ff5df6f3f3ffff4ffff3dbf8fffffffff5fff37ff7ffcb",
  "f8g24/6ff5fdeffdfd7ff5fffff5ffffffffeff7fffffff9g11/9g11/7fffdff3ff9fffff3fffffff33ff3",
  "f9affffbg21/1f6fffffffd8cg13/effffffffdffffffaffff3af2fbf6ffff4g22/b3ff2ff47fcg19/bfbf",
  "ffdfefffdfffff9g12/dfffff6affffcfffff3afffffag21/df9ffffc8fffbfffffdg22/71ffff53f1g26/",
  "9fcffff9dffbfffffffdf9fbffffffdf4g10/54fffffcffff3fff2f543fafffffbg13/5f7ffd5f7f7fffff",
  "ff5g16/cff6ffffffffeffef6fdfef6g13/5fffefffffffffefff7fff7cffffeg18/"]

/-- Packed bitset 17 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask17 : Nat := sunMask% [
  "bbffffebfbfeefeg15/effffeefeeg16/aafeabffffefeffffbfeffffbbfffffbfffbfffebfaffeg18/b9f",
  "bff79f0ffedccfffd4fff7f4fffffffffbffbffffffff3f3bffffffffabf2ffff5ffffbc8fffd1fffffcbf",
  "ffb7fff2df3ffbg26/7f7g15/dg11/7fffdfffdfffffffdfff5f7f7fffffff7f7g17/7fff7fdg31/8fcfff",
  "fffdb9cffdfccffffffffcfddffdfcffafffefeffaafabfffffffcffffffbffbfabfffff9ffffffffcfcff",
  "fabfffbg18/6ffaf7fffffffbbg15/ef7efffbffff3f3bffffffffa3faffef7ff7f37bffbfbffffffeffff",
  "bg33/4ff6ffcfccg14/efffffff6fffffdffcfffefefffef4g14/6cfc5f57g14/6ff7fceg18/dfdff55f1f",
  "feffeffdfdcffff4fffcffffcg12/3f33fffd0ff0b7ffffcfcff6ffdcff1f60g14/0f03ffeg18/bfbfffbf",
  "ffffffdfdfbfdfffffdfffffffdg21/9fag15/bf8fffbfffffbfffbfffefffffcfbfffbg13/bfffff1f1f4",
  "fffffffff4g10/dfffffc8ffffcffafffffffd08faf3g17/732fffff4fff33fffff03fffffffbg12/bffff",
  "f5ffff7ffdffdff57ff7f5fffdffffdff57ffffffff3f33f7ff1bf5ffffffdf7ff7ffdbg10/dfffff7fff9",
  "f9bg21/7f5ffc3f0ffcfcffff3g10/cfdfff9f51ffffefffbf32ffff99ffb3ffffff6fffff79ff9733ffff",
  "c2fff73fff8ff3ffag137/3ff3ff7ff3ffffcfffffceg22/dfff3f73ffffdbfffff2ffffcfffff6affff57",
  "fffffbffff7fff7f67g20/7ff7ff77fff6effeg10/eeffeffffe7f6fffffffff6f76f6ffeff6g14/6efe7f",
  "7effffeffffffffeg35/5ffdffdff2g11/dg11/cffcfffff7ff1g17/6ffaff9g17/0ffcfffffbg19/bffff",
  "efeg28/beffebfffffffafffffffffefeffefffffbffeg10/bfffbffffffeg18/5f5ffe5f0f6efccg11/4f",
  "fffdg18/effffffffa7f2ffef4ffff5fffeb520ffffc4ffff3ff2e54g22/1f3ff51f7fffddeff511fff5f5",
  "eg14/d9dfff6f32f6fd5ef4e7f6g14/5713ffffdbfff33ff2g24/7bf3ff7bf3ffffffff7ff7g14/7f77fff",
  "bfffb7f7fffff3bfbfbfbg10/7g16/bg11/bfffbg12/3fffff63fffccfcfffdbcfff7f5fffdffffd0g29/e",
  "f6ffef36ffeffffffffdffff37g27/7ffdff65fcf5cdfffd5g17/6fffffdffffd7ffef7fffef6e7ffffdff",
  "ff5f7feff5ffcfffffcg155/7ffeff2g11/6ffff76g10/77g10/72g16/7fffff7bg11/3g14/eg17/bff9ff",
  "fff8feefeeffdffcffdfddffcfdfffdg13/befeffbafafffeffcfcffcffd8ffffb8ffffccfffffffa9ffbg",
  "21/3f1ff5ff1f7efefff734fff5f45g10/45ffdffff8ff77f6ff5df6f3f3ffff4ffff35bf8fffffffff5ff",
  "f37ff7ffcbf8g24/6ff5fdeffdfd7ff5fffff5ffffffff6ff7fffffff9g11/9g11/7fffdff3ff9fffff3ff",
  "fffff33ff3f9affffbg21/1f6fffffff98cg13/effffffffdffffffaffff3af2f3f6ffff4g22/33ff2ff47",
  "fcg19/bfbfffdfefffdfffff9g12/dfffff6affffcfffff3afffffag21/df9ffffc8fffbfffffdg22/31ff",
  "ff53f1g26/9fcffff9dffbfffffffdf9f3ffffffdf4g10/54fffffcffff3fff2f543fafffffbg13/5f7ffd",
  "5f7f7fffffff5fffffff7ffffffffcff6ffffffffeff6f6fdfef6g13/5fffefffffffffefff7fff7cffffe",
  "g18/"]

/-- Packed bitset 18 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask18 : Nat := sunMask% [
  "g38/eeg28/eg52/dfffffffeffffcffffdcfffffeg36/effffdffffffdfffddfffffcg76/dg11/dg17/7g1",
  "7/7fffffdg151/eg29/eg23/eg23/eg38/7ffeffdfcg23/6g12/eg23/cffff57g17/7g68/7g50/7g35/dff",
  "fffdg136/ccg16/ddg23/6fffff5g10/e7g34/dfffff5g17/dg17/5g11/7g23/7fffffdg22/7ffffdfffff",
  "dfeg21/df7g11/7g17/eg10/7ffffffeffff77g147/7ff7ff7g14/eg26/7f77g23/effff77g16/7g161/6g",
  "35/dg23/dg17/4g35/eg53/eg11/eg40/5f5g11/dg16/dg30/7ffffdg10/775ffffdfffff7ffff55g22/5f",
  "fff5ffffffddffff55fff7f7g15/ddffff7ffffffd5g23/dfffffdffff7g28/7ff7g44/7f7g69/7g23/7g1",
  "1/7g36/7g17/7g37/effddg22/7fffffdfffff7ffeg14/dg11/7ffeg281/dfffffefffffefffffcg10/dff",
  "fdg14/eg11/effdfcffffffcfffffdffffccg35/dffdfffffffeffff75fff7f6g11/4dffdfffffff77ffff",
  "5dfffff7ffff4ffff7g13/dfff77fffffdg27/7ffffffffdfffffdg53/dff7ffdg17/7g40/eg35/7ffffff",
  "7ffff6g23/7fffff67g106/ddg32/75ffff5g36/dg11/dfdg21/55g10/7ffffffdg22/5f7ffdg12/5g16/d",
  "ffeg11/efffdg17/5g13/eg32/"]

/-- Packed bitset 19 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask19 : Nat := sunMask% [
  "g283/dg11/dg17/7g17/7fffffdg203/7g64/dg31/7g88/7g40/7g12/7g233/dfffff7g78/5fff7g13/dg1",
  "7/dg11/7fffffdg11/dg11/dg28/7g11/7g16/dg54/7g408/7g35/dg17/7fffffdg17/5g142/dfffff5g24",
  "/dg28/7ffffffdffff7g18/7ffff55g40/77fffff7g21/7g42/7g28/7g47/7f7g69/7ffffff7g16/7g11/5",
  "g36/7g53/7g34/dg18/7ffffdg11/7g187/7g11/7g11/7g17/7fffff7g171/dg12/75fff7f7g11/7fffdg1",
  "3/dffff7ffffff5ffff7dg17/7g105/7g109/7g23/7fffff7g141/7dffffd7g47/dg23/55g16/ddg22/dff",
  "ffdg12/dg16/dg36/dg46/"]

/-- Packed bitset 20 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask20 : Nat := sunMask% [
  "fbg36/eg17/beg10/effffbg17/bffffffag22/dfffffdfeg16/4g21/7g19/5ffffffcffff5fffffdfffff",
  "7fff7g50/dg15/dg11/dg17/7g23/dg151/efffffffffbg67/eg38/dg31/7fffffdffffffeg23/cg20/7g2",
  "4/dfdffd5g12/ddffff7g21/7f3ffffd5ffff7ffffdfdffffffdg20/1f1g22/bfffffbg13/dfffffdg63/b",
  "g72/cg11/dcg23/efffffcg10/eg21/bg19/5fff7g13/dfffffffffbfbfffff1fffffffffdf7g17/dfffff",
  "ffffdf9g24/dfff7fefffffffff7g18/7dffffefffff7efffffdg10/6ffffffdffff7fffffeefff7g408/6",
  "g23/cg11/dg23/dg17/4g142/dfdfff5g19/dffffdg28/7ffffffdffffdffffff7dffffdg10/5g23/bg17/",
  "3bfffff7eg15/bffffffbeffff7eg21/77g10/3bg27/7ffffffbg35/bffff7fffffff3g46/bg16/bffffff",
  "3g11/befffff7fffdfffff9g31/effff7g17/37g27/7ffffff7g28/7fffffdffffffffefffffefff7ffffd",
  "ffffff7fefffffcg399/bfdffdg12/35fffdfcdg10/7dffdg13/5dfff7ffffff4ffff3g13/dffff7g129/b",
  "g37/dcg22/dffffffeffff7eg34/7fffff5g22/bfffffffeg28/eg11/beg27/dffffffecfffffffffdg22/",
  "7dg41/9dg10/dfdffffffffdf5g10/55g40/dffffddg28/dg36/dg46/"]

/-- Packed bitset 21 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask21 : Nat := sunMask% [
  "fbg36/eg17/aeg10/effffbfffffffbg14/bfag22/dffff7ff6ffffccffffcfff7f4fffffffffbffbg10/b",
  "bg11/2ffff5ffffbf8fffd1fffffdfffff7ffffdg31/7g17/dg11/7fffdg11/dfffffff7fffffffff7g17/",
  "7fffffdg31/efffffffffbbeffffeeg16/effffffeffffaeg10/effffffbffbfabg16/efffbbg22/7ffeg3",
  "3/bg19/efffffffff3ffffbffffffffeg38/7ff6ffffeeg22/7fffffdffffffeg23/cg20/7ff7g21/dfdff",
  "dffffffffeffdfdcffff6g21/7f33fffd0fffffffffdfcffffffcff1f60g14/9f13g21/bfbg11/dfffbfff",
  "ffffdg29/dg94/dfffffc9ffffcg11/0cg22/b2fffff4ffff7fffff23g34/dfffff57ffff5g11/dg12/bff",
  "ff1g11/7ffffffbg16/7fffff9bg29/6ffffcg23/d7ffffeg11/9g11/eg10/7b7ffffc6fff7g268/7ff7ff",
  "7ffffffffeg10/eeffffffff7fefffffffff7f76ffffeg23/7effffeg53/2g23/cg11/9g23/9g17/0g64/b",
  "eg11/eg11/eg11/eg40/df5fffff6ffffecg11/4ffffdg18/eg11/2ffffcffffdffffff20ffffcg10/5cg2",
  "2/bf3ff7ff7fffffffff3bfffff7g16/bffff7fb3ffff7ffffff7g15/733fffffffff7g28/7ff3fffff7g1",
  "1/7g21/bffff7fffffff3ffffffbg39/bg16/bg18/bg53/7g17/7g31/dff7fffffddg22/7fffffdfffffff",
  "fefffffeffffffffdffffff7feff7ffefffffcg393/bf1ffdff7ffffeffff34fffdfcg11/4dffdg13/5dff",
  "fff3ffff4ffff3fbg11/5fff77fffffdg27/7ff7g17/7g11/7g47/7g14/bg26/7g10/8cg22/dffffffafff",
  "f3efffff6g28/7fffff47g21/bfbg15/bg12/dffffffbffffdg34/dfbffffddfffffffffdg22/7dg41/9dg",
  "10/dfdffffffffdf5g10/55fffffdffff7ffffff57g21/df7ffdff7fffffffff7g16/dff7g33/5g22/dg23",
  "/"]

/-- Packed bitset 22 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask22 : Nat := sunMask% [
  "fbg24/eefffbbffeg20/affefbfffefffffffbfffeg13/befffffaffeg19/dcafff7f4fff54cg10/4ffff7",
  "7ffffff9g10/bafffffffff7f2fff75ffffff8fffd1fffff57ffffeffff5fbg147/7f4fffffffffbacffff",
  "ecg10/d9ffffcfffffb2f7ff2ffbf7fff3ffcffff7fbfbff23ffff64fffffffff313fbfbg19/efff7feg33",
  "/bg15/efffafbf3fffff3fbg11/eg39/7f6fff76ef7g13/7fff6ffffffffcffefffefeff5g10/75ff7f7fc",
  "feffffffff45g11/7g21/decfff5fdfff5fcffffbcfffd6ffff7fffbg14/33fffd2ffef7fbfbf7effefff8",
  "ffff62g16/33g21/beg11/ddfffbfffffffdffffdffbg17/efffffag17/affcg10/bfffeffcffeg20/aeg2",
  "8/1ffeffc9ffff8ffeffffffff2ffefffff7ff4g11/32fffff4ffffafffff03g22/8g11/4ff7ff06ffff4e",
  "fffffff6ffcfffffefffff3af6ff0ffeffffffff0ff7fffaffff8fffffefffffefffff0bg22/5dfff7f4ff",
  "ffeg23/c9ffffefffff73ffffdg11/6ffffff8fff77fffff46fffffffff7f3g262/66fff7f6fffffef7fff",
  "fffffeefffffffeffefffffeffeff76f6ffeff6g13/7ffffff7effff6g35/ag17/2g23/8ffefffff6ff9ff",
  "7fffff6g11/eff9g17/0g23/eg28/bg12/effeffffffffeffbfffffeffeffefffffbffeg10/bfffbg25/dd",
  "5fff5f4ffff6cf7ff04fffdf4ffff9ff3g14/bafffdfff7f7f2fff78g11/20ffff4ffffffffaf5fffeg19/",
  "bf2fff7f7ffff7ef7f3ffffff7eg22/b2f6fffffff7f6f6fffffefffffff733fffffefffbbffag26/33fff",
  "ff7ffff7ffffff7ffff77ffff3ffbfffffffbfffbffffffff3ffffbfbfffbbg34/bfffbg14/4ffff7fffff",
  "f4ffffbcg10/bffffffeg22/7fffef3effef7g17/bg31/4fff5fffffdfef7fffffffdfdfff7g19/6f6ffff",
  "fef7fffff7fff7f7fefffff4fffff4g393/b01fff7ffffffeffff30fffffcdfff31ff3ffcdg16/0ff2f3f3",
  "f2f74ff6f3fbg11/5fffbaffeff9ffag21/7fff7f7fff7fffff3fffffff7g15/bfffbg11/bfffffff7fff7",
  "fffffbfffbfffff7fffbfffbfbfbfbg27/5g10/8cg13/bffffffff9fffffbaffff3ff3fff6f3fffffffff8",
  "fbffffffff7fffffaffbf547g21/b2afffffefffffffffb0g17/effffd9fffff3bg27/d3bffffccfffbeff",
  "ffdg23/dd5g31/bfffffff9dffbfffffffd7ff3fffffff7dffffdfdfff55fffffd5fffffffbfffffffbfff",
  "bg13/df7fffdf7g17/7g15/dfffffff7f6fffff6g13/dfffeg23/eg18/"]

/-- Packed bitset 23 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask23 : Nat := sunMask% [
  "fbg24/eeg28/affffbg11/bg17/bffffffag23/cafffff4ffffccg10/4fffff7ffffffbg10/bag11/2ffff",
  "5ffffff8ffff1fffff57g11/bg149/cfffffffffbecffffecg10/ddffffcffffffeffffeg11/cffffffbff",
  "ffebffffecfffffffffbfbfffbg19/efffffeg53/afffbfffffbfbg11/eg41/6ffffeeg28/dg30/cg23/7g",
  "21/decfffffdfffffefffffcffff6g23/33fffd2g11/effffff8ffff62g16/33g21/bg13/dfffbfffffffd",
  "g63/bg30/aeg28/dfffffc9ffff8g11/2g11/4g11/32fffff4ffffbfffff03g22/8g11/cfffff06ffff4g1",
  "1/cfffffefffffbaffff0g11/2ffffffbg10/eg11/8bg29/6ffffeg23/dbffffeg11/dg18/bg10/c6g11/b",
  "g262/66fffff6fffffeg10/eeg10/eg11/76ffffeg23/7effff6g35/bg17/2g23/8g11/9g23/9g17/0g142",
  "/ddffffff5ffffecffff05fffff4ffffdg18/eg11/2ffff8g11/20ffff4g34/bf2fffff7fffffffffbffff",
  "ff7eg22/b2g11/6g16/33fffffffffbbg29/33fffff7g11/7ffff77g15/bg12/3ffffbfbg39/bg18/4g16/",
  "bcg47/eg22/bg31/cfffffffffdg37/eg23/efffffefffffcg394/01g10/effffb0fffffcg11/cdg16/0ff",
  "ffbf3ffff4ffffbfbg11/5ffffbfffff9g24/7fffff7fffffffffbfffffff7g15/bg37/bfffff7fffbffff",
  "fbg31/7g10/9dg22/9ffffffbffff3ffffff7g22/7fffffbfffff57g22/3ag16/1g23/9g35/3bffffdcg33",
  "/ddg40/9dg10/d7g11/dg10/d5fffffdg16/bg17/dg41/dg29/dg46/"]

/-- Packed bitset 24 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask24 : Nat := sunMask% [
  "fbg24/eeg28/affffbg11/bg17/befffffag22/dcffffffcg16/4fffff7g18/eg16/5ffffffcffff5fffff",
  "dfffffeg154/7fefffffffffbaeffffeeg16/effffffeffff2ffff7ffffffeffff7fbffff6g16/77ffffbg",
  "25/eg53/bfffffffff3fbg11/eg39/7feg21/7g12/dffffffeg21/7fcg45/dfdfff5fdg11/dffff7ffff7g",
  "18/3bfffd3ffff7g13/dffff7g18/bg21/bg17/bfffffffdg63/bg30/eg29/dfffffebffffcg11/7g24/eg",
  "10/efffff4bg22/8g17/0effff4g11/efffffefffff3affff0g11/6ffffffag10/efffffefffff8bg22/5d",
  "fff7fcg29/bffffeg11/dg11/6ffffffdffff7fffffcefffffffff7fbg267/7feg16/eeg10/eg11/7effff",
  "eg16/7ffffff7effffeg53/2g23/cg35/dg17/0g142/dddfff7g12/1dfffffdffffdg28/7fbffffdg11/7d",
  "ffffdg10/5g23/bfbg15/3ffffff7g24/ag27/77g10/bbg29/7bg22/7fffff7g10/bg12/3ffffbfbg58/6f",
  "fff7g60/effff7g17/bg79/eg23/efffffcg399/b19g15/31fffffcdg10/eg17/4ffff3ffffff4ffff3fbg",
  "11/dffffafffffbg150/dg10/dcg22/dffffffeffff7g41/5g22/b2g16/b2g17/effffdffffff3g28/d7ff",
  "fffeffffbfffffdg23/ddg40/9dg10/dg12/dg10/55fffffdg34/dfffffdg35/dg29/dg46/"]

/-- Packed bitset 25 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask25 : Nat := sunMask% [
  "g26/eeg28/effefbfffefffffffbfffeg13/befffffaffeg20/cbfffffcg16/4fffff7g18/ag11/bffffdf",
  "fffff9ffff5fffffdfffffeffffffbg147/7fcg10/ecffffecg16/cffffffeffff6ffffffff7ffcffff7ff",
  "ffff6g16/77g30/eg49/efffffffbfffff3fbg11/eg41/eg21/7fff7ffffffffcffffffefeg13/75ff7fff",
  "dfeffffffffcdg33/dedfff5fdg10/bcffff6ffff7g18/7bfffd2ffef7fffff7effefff9ffff6eg17/bg22",
  "/eg16/bg12/dg26/bg17/affcg10/bfffeffeffeg20/eg29/dfffffebffffcg11/7ffefffff7ff4g11/7eg",
  "10/efffff6bg22/8g17/0fffff4ffffffff7ffefffffeffffffff6ff0ffeffffffff0ff7g14/efffffefff",
  "ff2g23/5ffff7feg29/bffffefffff7bffffdg22/77fffffcefffffffff7fbg267/7feg16/eeg10/efffff",
  "efffff7ef6ffeff6g13/7ffffff7effffeg53/2g23/cg14/7g17/effdg17/6g143/dffff7feg10/0dfffff",
  "cffffdff7g15/efffdfff7f7fbffff8g11/6cffffcg10/7g41/7ffffff7g24/efefffffff7fffefffffeff",
  "fffff77ffffffefffffffeg26/7bg22/7g16/bg17/bfbfffbbg58/7g59/3fffff7g17/bg87/eg11/7fffff",
  "ffffcg400/19fff7g11/30fffffcffff75ff7ffeg17/0ff6f3fff6f74ff6f3fbg11/dffffaffeffbg40/3g",
  "57/bg13/bfffbfbfffbg27/dg11/dg22/dg11/7ff7g37/77g23/3g17/3g23/bfffff7g29/7g160/dfffffd",
  "g35/dfffffffff7fffff6g13/dfffeg23/eg18/"]

/-- Packed bitset 26 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask26 : Nat := sunMask% [
  "fbg24/eefffbbg23/effffbg11/bg17/befffffbg23/cag10/4cg10/4fffff7ffffffdg11/ag11/2ffffdg",
  "11/1fffff57ffffeffffffbg161/cfffffcg11/dg11/6g29/7fffffcg35/eg39/bg19/afffffffffbfbg11",
  "/eg76/cg30/eg10/45g11/7g22/eefffffffffdfcffffbcffff6g23/73fffd2ffffffbffffeffffff8ffff",
  "62g17/3g21/bg17/bfffffffdg63/bg30/aeg28/5fffffc9ffff8g11/2g11/4g11/72fffff4ffffafffff1",
  "3g22/8g11/cfffff06ffff4eg10/cfffffeffffffaffff0g11/1ffffffbffff8fffffefffffefffff9bg59",
  "/bg35/ag11/7g11/3g262/77g11/eg10/eeg10/eg11/76ffffeg23/7effff6g35/ag17/2g23/8g35/9g17/",
  "1g23/eg28/bg12/eg11/eg11/eg22/bg29/ddg11/6cffff26fffdf4ffff9g18/afffdfffffffaffff8g11/",
  "20ffff4g34/bf2g10/7ffffbffffff7g24/2g11/6g16/33fffffffffbbg29/33g10/7g11/77g15/bg17/bf",
  "bg87/bg59/bg31/4g11/eg11/dg23/7g23/efffff4fffff4g394/01g10/effffb0fffffcffffb1fffffcg1",
  "7/0ffffbf3ffff4ffffbfbg11/5ffffbfffff9g24/7g15/bfffffff7g53/bfffff7fffbfffffbg43/dg22/",
  "9ffffffbffff3ffffff7g11/9g10/7fffffbfffff5g23/3g17/3g23/9g35/3fffffdg154/dg41/dg29/dg4",
  "6/"]

/-- Packed bitset 27 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask27 : Nat := sunMask% [
  "fbag18/cffffccfffbdfffffcdg16/dffffbfefffffffffbg11/bfdffffaffffb9g23/c8g10/5cffff8fff",
  "ff4fffff7ffffffdg10/bag11/2g11/8ffff1fffff57ffffeffffff3fffffag39/dg17/dg11/dfffffffeg",
  "11/efffdfeg41/cg15/bfcfffffcg11/dg11/ag21/bf9fffbfbfffffcg15/bg19/eg39/bg17/bfefffbfff",
  "ffbfffffbfffffbfeg35/eg16/eg11/7g11/cg11/5g18/cffff66ffff45g17/eg15/d64fffffffffdfcfff",
  "f2cfffd6g23/33fffd2ffffff3fffdaffffdf8ffff60ffff75g10/b3g21/bf5g15/bfffffffdg35/7fffbg",
  "17/bf5g34/26g28/5fffffc9ffff8g11/2g11/4g11/50fffff4ffffafffff13fffffag15/98g10/ddefffb",
  "06ffff46fffbffffffcbffffeffffff2ffff0g11/2ffff9fbfff90ffffb6fffffefffff9bfffbfag17/bg3",
  "5/bg23/ag11/afffff3fffff7g17/ag17/dfffffffffdffffffbdfffdg18/bg18/bfffdg11/db9g39/d4g1",
  "7/4g22/dffffff7ffffddg23/5fffffefffffefffff5g23/e6g11/eg10/eeg10/eg11/76ffffeg23/7efff",
  "f6eg34/abg10/5dffff2g23/8g11/1ffffff3g11/bffff9bfffffdg10/1bfffffbg16/cg10/ddg16/bdg11",
  "/eg22/dcffff9fffff9effffbffffffeg28/dcg11/7dffff05fffdf5g22/bbfffdfffffffbffff0g11/21f",
  "fff4dg11/bg21/990fffffffffd7dfffbfffffd5cg16/9fffffb2g11/6g15/913fffbddffffbg12/eg16/3",
  "3fffffffffd5dffffddffff55ffff5g10/bdffffff3ffff3ffffbfbfffffffffdfdfff9f9g16/5ffffbfbg",
  "45/bg90/64fffffffffdfeffff6ffffdecg16/efffff76ffff7g10/d7ffffffeffff76fffff4g274/dcg11",
  "/efffff4ffffecg23/6ffffdffffff6ffffeffffffcffffe4ffffccffffeg12/eg16/00g15/b0fffffcfff",
  "fb5fffffcffffbg12/0ffffbf2fffb6ffffbf9ffff00fffbf4g10/9g24/7g15/bfffffff7g15/bg29/bfff",
  "ffbfbfffbf7fffffffffbfbg33/d7ffffbfdg16/ebffffafffffbbffff3ffffbf7fffffffff9f9ffffffff",
  "fb7fffffafffff77g22/3ag16/1cg17/bffff9g35/1bffff5cffffbg12/ag15/915g28/7g10/99g11/3g10",
  "/d9ffffdfdfff91dffff55ffffbfffff57fffbg17/dfbg15/bg23/9g11/dg17/dg11/bg17/bg16/"]

/-- Packed bitset 28 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask28 : Nat := sunMask% [
  "fbbg18/cg10/dfffffcdg16/dffffffeg21/bfdg10/9g35/5cffffcfffff4fffff7ffffffdg11/eg11/ag1",
  "1/8ffff7fffff5g12/bfffffeg39/dg29/dfffffffeg11/eg63/bfcfffffcg11/dg11/eg23/9fffffbffff",
  "fcg15/bg19/eg39/bg19/efffbg11/bfffffbfeg165/dfcffff7ffffd6g23/3bfffdag18/8ffff69ffff7d",
  "g10/bbg23/dg15/bfffffffdg39/bg54/aeg28/5fffffcfffff8g11/2g11/4g11/59fffffdffffbfffff1b",
  "fffffeg15/98g10/dfeffffceffffcefffbffffffcbffffeffffffaffff0g11/affffffbfffb0ffffb6g11",
  "/9bg23/bg35/bg35/afffffbg23/eg136/cg17/cg29/7ffffddg23/5fffffeg11/5g23/eeg11/eg10/eeg1",
  "0/eg17/eg29/eg35/ebg10/5dffff6g23/cg11/5ffffffbg11/bffffdbfffffdg10/5bg22/eg28/bg12/eg",
  "23/eg16/bg36/cg11/7dffff0dfffffdg22/bbg11/bffff0g11/29ffff4dg11/bg21/9f8fffffffffdfdff",
  "fbfffffdfcg23/eg11/eg15/bfbfffbfdg34/bg10/d7fffffddffffddg15/bdg11/3ffffffbg34/dffffbg",
  "47/bg90/ecfffffffffdfeffff6ffffdecg16/efffff7fffff7g18/effff7ffffffcg274/dcg11/efffffc",
  "fffffcg28/dffffffeffffeffffffcffffedffffccg17/eg16/8dg16/0fffffcfffff5fffffcg17/0fffff",
  "fbffff6ffffff9g11/dg10/9g40/bg23/bg41/bg13/bg33/d7ffffbfdg16/ebffffafffffbbffff3g18/bf",
  "ffffffffb7fffffbfffff7g23/bbg16/bg18/bffffbg36/bffffddg33/9bdg28/7g10/99g11/3g11/9g11/",
  "1fffff5dg10/5ffffbg17/dg17/bg23/9g11/dg29/bg17/bg16/"]

/-- Packed bitset 29 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask29 : Nat := sunMask% [
  "fbg19/efffffffffbg41/bg24/bg23/cag10/5cg10/4fffff7ffffffdg10/bag11/2g11/8ffff1fffff57g",
  "11/bg159/bfcfffffcg11/dg11/eg23/bfffffbfffffcg15/bg19/eg39/bg19/efffbfffffbg13/eg76/dg",
  "11/5g18/dffff77ffff45g33/decfffffffffdfcffff7cffff6g23/33fffd2g11/effffff8ffff60g16/b3",
  "g21/bg17/bfffffffdg94/aeg28/5fffffc9ffff8g11/2g11/4g11/50fffff5ffffbfffff13g22/8g17/06",
  "ffff4eg10/cbffffeffffffaffff0g11/2ffffffbffff0fffffeg11/9bg59/bg35/ag11/7g274/e6g11/eg",
  "10/eeg10/eg11/76ffffeg23/7effff6g35/ag11/5fffff2g23/8g11/1g23/9g17/1g23/eg28/bg12/eg23",
  "/eg11/eg40/ddg11/7dffff05fffff5g22/bbfffdfffffffbffff8g11/21ffff4dg11/bg21/9f2ffffffff",
  "fd7ffffbffffff5eg16/9fffffb2g11/6g16/13ffffdfffffbg29/37g10/7fffffddffff55g15/bdg11/3f",
  "fffffbfffffffffdfdg27/bg47/bg91/cfffffffffdfeg11/dg23/eg23/efffffefffffcg274/dcg11/eff",
  "fff4fffffcg23/6g11/6ffffeffffffcffffe4ffffccg34/01g15/b0fffffcffffb5fffffcg17/0ffffff3",
  "ffff6ffffbf9g11/5g10/9g24/7g15/bfffffff7g15/bg53/bfbg33/d7ffffbfdg16/ebffffbfffffbbfff",
  "f3ffffff7fffffffffbfbg10/7fffffbfffff77g22/bbg16/9dg17/bffffbg36/bffffddg33/dd5g39/9dg",
  "11/7g11/dg10/d5fffffd5g10/57fffbg17/dg41/dg11/dg17/dg46/"]

/-- Packed bitset 30 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask30 : Nat := sunMask% [
  "g122/cag10/5cg10/4fffff7ffffffdg10/bag11/2g11/8ffff1fffff5fffffeffffff3g143/cg15/bfcff",
  "fffeg11/dg11/ag21/bfbfffffbfffffcg35/eg39/bg19/efffffffffbg13/eg64/7g11/cg11/5g18/efff",
  "f77ffff45g34/66fffffffffdfcffff3cfffd6g23/33fffd2ffffffbffffbffffff8ffff62g16/b3g39/bg",
  "67/dg34/bg29/5fffffc9ffff8g11/2g11/4g11/50fffff4ffffafffff13g22/8g11/dfffff06ffffceg10",
  "/cbffffeffffffaffff0g11/3ffffffbffff8fffffefffffefffff9bg59/bg23/ag11/ag11/7g275/7g11/",
  "eg10/eeg10/eg17/eg23/7effff7g35/ag11/5dffff2g23/8g11/1g23/9g17/1g23/eg28/bg12/eg23/eg5",
  "2/ddg11/7dffff27fffdf7g22/bbfffdfffffffbffff8g11/21ffff4dg11/bg21/df4fffffffffd7dfffff",
  "ffffd5g24/6g11/6g16/57ffffddg34/37g10/7fffffddffffd7g15/bdffffff3ffff3ffffbfbg34/5g52/",
  "bg91/4fffffffffdfefffffffffdg25/6g23/efffff6fffff4g274/dcg11/efffff4fffffeg23/6g11/6ff",
  "ffeffffffcffffe4ffffccg34/01g16/0fffffcfffff5fffffcg17/0ffffff3ffff6ffffff9ffff01fffff",
  "dg10/9g40/bfffffff7g15/bg37/bfffff7fffffffffbfbg41/dg16/ebffffbfffffbbffff3ffffff7g11/",
  "9g10/7fffffafffff7g23/7eg16/7eg22/dg35/7fffffdcg153/dg53/dg64/"]

/-- Packed bitset 31 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask31 : Nat := sunMask% [
  "g122/ccg10/dcg23/dg11/eg11/eg11/cg10/dg18/eg137/cg15/bfcg17/dg11/eg23/dg11/cg35/eg39/b",
  "g19/efffbg17/bfeg165/dfeffff3ffffdg24/3fffffag11/bffffffcffff6dg16/bg40/bg102/aeg28/7f",
  "ffffcfffff8g11/2g11/4g11/5dfffffdffffafffff1g22/9g12/defffb8efffffffffbffffffcfffffeff",
  "ffffeffff0g11/bg11/0fffffefffffefffff9g84/eg11/eg29/eg34/bg23/bg35/bg174/eg11/eg10/eg1",
  "7/eg23/7fffff7g35/eg11/5dffffeg23/cg11/5g23/dg17/5g23/dg11/dg16/bg36/dg16/bg36/cg11/7d",
  "ffff2g29/bg17/0g12/dffff4dg154/bg10/d7fffffddg21/bdg11/7g24/dg16/5g52/bg90/ecfffffffff",
  "dfeffffeffffdfeg16/efffff7g16/d7ffffffeffff7ffffffcg274/dg12/efffffcfffffeg28/dffffffe",
  "ffffeffffffcfffffdffffccg17/eg16/8cg16/0g11/7fffffcg17/0ffffffeffff7ffffffdffff8dfffff",
  "cg10/9g40/bg23/bg41/bg11/bg35/d7ffffbfdg16/efffffafffffbfffff3g28/b7fffffafffff7g101/d",
  "fffffddg33/dfdg28/7g10/99g11/3g10/d9g11/1dffff5dffffbfffff5g22/dg17/bg35/dg29/bg34/"]

/-- Packed bitset 32 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask32 : Nat := sunMask% [
  "898fefff88ag13/aaaaafff98ffaf89bfc888af88f8ffb99dff988cafafa8afac88afcfdcef9999ff8ffca",
  "fbfbbfff9bfbfffffffafebaf89c8bf8fc8bf89f8bf8eccbf88c8fff8d9bfafe9bf88ccbfbfccbfffffff9",
  "8c8bfb9f9bf8cc8bf8cecbf99d9bf8fccffbbfbbf88c8bfffffffcfccffafaeaf8f8fafaabeaf8b8faff88",
  "cafffffffbf9dff988cbfffffffb99dff9a8cafaeaeff8c9caf888eafa88caf8f8cffbbbfbf999dbffffff",
  "fcfccafcdccefff89af88d8af8a8caf88a8bff998afefcdffd888affafaafa88cff98a8bfa888af8d88afa",
  "aaeaf8888af8ffcafbbbbbf9999bg21/aaafffffffaaaeefafafaffabaafafafbfbaaaafbaaaafabaeffba",
  "aabfaaeaafafbfafaaaebfaaaaafafaeafbbfbffaaaag10/efaffb88af9f99bf8a98af8e8caffffffffedc",
  "efaf8fbfaac8afaaffafaa8cffdaa8afaf88ffbfd9bfaaacaf8a88af8fccafffffff8a98afffffff8fcaef",
  "ffffff8fffafc8f8afcffeff88f8aff8faaffffbbfdff8af88f8bfecfdff9ff8afaaf8af8cf8ff8afcaf88",
  "f8af8ffeafbffbbfddfdffffffff8ff8efa989af8f89afaabbaf9a8daf89f9aff899ffaf8bbfaaabbfffff",
  "ffaa8dffd8d9afb999bfffffff988dbf8f8baf8f8daffffffff889afffffffeffbaf8f8cbf8f88bf9f9fbf",
  "8f8fbfff98bfff98bfaf8fff8f88bf8f88ffbf8cff9f88bfffccbfffffff8fccff9ff9bfcf8fbfffbbbfcf",
  "88g10/c9bf998aaf9f9bbf989aaf9a8eaffffffff89effbfcbbfbc8aaf98faaffa8eff98aaafb8aeaf9f8a",
  "af988effd88aaf9f8eafbbbbbf9c8fafffffffdfcaafcdf8bf9ff8afccfaaf8efcaf8cf8affdf9bfaff9ff",
  "8cffafffffffacfcfffcfcafecffff8ff8af8dfcaf8cffbf8ffcafffffff8cf8afffffff8ffcaf9b9dbf9f",
  "99bfffffff9b9dbf9999bfffffffff99bf999bbf9999bfb9dfff999dbfb999ffddddff999dbf99fbbf9fff",
  "bfffffffddddffffffff9fd9bf8988ffbfaabfaabbbf8a8cbf8988bffafbbfef8bbfffffff88f8bfb99dff",
  "fcccffffffff8f88bf8f8cbf8888bfcfccffbbfbbfcccfffffffff8ff8bfdf88afdf88bfd898fffeceef98",
  "88aff898afbf8fbfffffff9888affccdff9888afffffff9c88efb88caf9888af9f8caffbbbbg13/9fd8af8",
  "9cbaf9fd9bf8dd9af8aedaffff9aff8d9ffafefffcfcdefffffffa8cdff98e9aff8d9afbdd9ffa8cdaf88c",
  "dbf8fcdafbbfbbf88c9ag13/a9c8afafc8afb9d9bfaaccaffffffff8d8afafcfbfa8c8afa9c8afffffffb8",
  "c9afa8c8afacd8fff8fcafaff9ffafccafbffbbfbfc8afffffffafc8efdfdfffdf9fbfdf99bfdf9dbfdf99",
  "bfff9dbfff99bfff99bfdf99bfff9dffdfd9bfff99bfdf99ffdf9dbfdf9dbfdf9dbfffbbbg13/dfddbfc9f",
  "8af9ff9bf88f8bf8afdaf98f8fffcffffaff9bf89f8afeefeefe8ffff98fcag13/88feaf88f8bf8fffafbb",
  "fbff88f8afffffffcffceff988afbfbbbf8998affa8cef88c8affcdcefefcdff8b88afffffffe88cffdb88",
  "afffffff8c88af88fcaf8888afffffffbbbbbf9999bfffffff8fcaaf9b8faf8f8fff8affaf8e8faf8a8faf",
  "fa9fafef8fbf8aafaf8fffafaeaffffb9fbfaa8faf9f9fbfca8faf8abfaf8f8fafbfbfbf9f9fbfffffffff",
  "cfaff988ffdfcfefccf8afcb8cafc888aff8f8afff8fbfc889efeabaafe98cfffffffff999bfcc88afc89c",
  "afc988afcf8daffbbbbfc888afffffffcfc8ffa9a8bfff88afa8b8afceccef8888affb99ffafb9bf9888af",
  "ccccefa88cff9888efaa88af8ca8af888caf889caf8f8cafbfbbg14/8fc8af9999bf9f99bfffffffdfddff",
  "9fd9bff9f9bfbf99bfffffff9999bfb99ffff99fbfbfbbbfbd99bf999dbf9d99bfdffdffbbbbbf999bffff",
  "ffffbffbbf8fc8ef8fc8ef8af8effafcef88c8effcfdefbfcffff9d9ffffffffa8ccff99e8efa8e8ef8cc8",
  "ef88ccef98c8ef8fedfffffffff8c8efffffff8fcfef8d8dafcf88af8c98affe8caf8c8caffc98afefefff",
  "8c88afffffffac8cff9c88ffac88ef8c88afccccef8c88af9fddbfffbbbg13/8ff8af89f8af8f88af89faa",
  "f8aacaff888aff89aafeffbbf88daaf8b88afa98cfffdeceff888ffac8faf888caf8898af9fffafbbbbbf8",
  "f8aafffffff8fc8af998cafffffff999cafdb8caffffffff99cafbf8dbf998eaf998cafbb8cffb98cbffff",
  "fffbfeeaf998caf999dafbfaeffffffff998cefffffff9fccafbbbfbf9f9dbf9d9dbf9b9dbff99dffffddf",
  "fbfbfbf99bdbf999fbffdddff999dbfb99dbf9f9fbf999dff99ddbfbf9dbfbbbfbffbbfbfffffff9fddbf8",
  "988af8f8aaf8df8afffffff898ffffddcefaf8fbf9988ff8988efa98fff9d88afad88bf8d88af8d8faf8ff",
  "8ag14/baaafffffffafeaafcdefff8f8faf889fef9a8faf888faffabfafaf9fbf888faf888fafa88ffffff",
  "fffeccfef8c8fff8a8faf999fbf9f9fbfbbbfbf8a8fafffffff8fffaf"]

/-- Packed bitset 33 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask33 : Nat := sunMask% [
  "898fafff88ag13/aaaaafff98ffaf89bf8888af88f8ffb99dff9888afaf88af8c88afcfdcef9999bf8ffca",
  "fbbbbbff99fbfffffffafebaf89c8bf8fc8bf88d8bf8accbf88c8bff8d9bfafc9bf88c8bf8fc8bfffffff9",
  "8c8bfb9f9bf8cc8bf88ccbf99d9bf8fccffbbfbbf88c8bfffffffcfccffabaeaf8f8fafaabeaf8a8faff88",
  "cafffffffbf9dff888cbfffffffb99dff988cafaaaeff8c9caf888caf888caf8f8cffbbbfbf999dbffffff",
  "f8fccafcdccefff89af8898af8a8caf8888bff898afefcdff8888affafaafa88cff9888bfa888af8c88afa",
  "aaeaf8888af8ffcafbbbbbf9999bg21/aaafffffffaaaeafafafaffabaafafafbfaaaaafaaaaafaaaeffba",
  "aabfaaaaafaebfafaaaebfaaaaafafaeafbbbbbfaaaag10/efaffb88af9f99bf8a98af8a8caffffffffedc",
  "efaf8fbf8a88af8affafaa8cff9a88afaf88ff9f99bf8a8caf8a88af8f8cafffffff8a98afffffff8fc8af",
  "ffffff8fffaf88f8afcefcff88f8aff8f8affffbbf8ff8af88f8bfecfdff9ff8afa8f8af8cf8ff88fcaf88",
  "f8af8ffcafbffbbfddfdffffffff8ff8af8989af8f89afaabbaf8a8daf88f9aff899ffaf89bfaaabbfffff",
  "ffa88dff9889afb999bfffffff888dbf8f89af8f8daffffffff889afffffffaffbaf8f88bf8f88bf8f9fbf",
  "8f8fbfff88bfff98bfaf8fff8f88bf8f88ffaf8cff9f88bfff88bfffffff8f8cbf9ff9bf8f8fbfbfbbbf8f",
  "88g10/c9bf998aaf9f9bbf989aaf9a8eaffffffff89affbf8bbf988aaf98faafb88eff988aafb88aaf9f8a",
  "af988eff988aaf9f8eafbbbbbf988fafffffff9fcaaf8df8bf8ff8af8cf8af8efcaf8cf8affdf9bfaff9bf",
  "8cffafffffffacfcfffcf8afecffff8ff8af8cfcaf8cffbf8ffcafffffff8cf8afffffff8ff8af9999bf9f",
  "99bfffffff9b9dbf9999bfffffffbf99bf9999bf9999bfb99fff9999bfb999ffddddff999dbf99f9bf9ffd",
  "bfffffffddddffffffff9fd9bf8988ffafaabfaabbbf8a8cbf8888bffafbbfaf89bfffffff88f8bfb99dff",
  "fcccffffffff8f88bf8f8cbf8888bfcfccffbbbbbfcccfffffffff8ff8bf9f88af9f88bf9898ffdeccef98",
  "88aff898afbf8fbfffffff9888affccdff9888afffffff9c88af988caf9888af9f8cafbbbbbg13/9fd8af8",
  "9c9af9fd9bf88d9af8acdaffff9aff8d9ffafefffcfcdefffffffa8cdff98c9aff8d9af9dd9bf88cdaf88c",
  "9bf8fcdafbbfbbf88c9ag13/a9c8afafc8afb9d9bfaaccaffffffff8d8afafcfbfa8c8afa8c8afffffffb8",
  "c9afa8c8afacd8fff8fcafafd9ffafccafbffbbfafc8afffffffafc8afdfdfffdf9fbfdf99bfdf9dbfdf99",
  "bfff99bfff99bfff99bfdf99bfff9dffdf99bfff99bfdf99ffdf9dbfdf99bfdf9dbfffbbbg13/dfd9bf89f",
  "8af9ff9bf88f8bf8afdaf88f8fffcffffaff9bf88f8afeefeefa8ffff98f8ag13/88fcaf88f8bf8fffafbb",
  "fbbf88f8afffffffcffceff988afbfbbbf8898affa8caf8888affcdcefefcdff8888afffffffa88cff9888",
  "afffffff8c88af88fcaf8888afffffffbbbbbf9999bfffffff8fc8af8b8faf8f8fff8affaf8a8faf8a8faf",
  "fa9fafaf8fbf8a8faf8fffafaa8ffffb9fbfaa8faf9f9fbf8a8faf8a9faf8f8fafbfbfbf9b9fbfffffffff",
  "cfaff988ffcfcfefc8f8afca8cafc888aff8f8afef8fbfc889afeaaaafe88cfffffffff999bfcc88afc89c",
  "afc888afcf8daffbbbbfc888afffffffcfc8ff8988bfff88af8898afceccef8888aff999ffaf89bf8888af",
  "ccccefa88cff9888afa888af8c88af888caf8898af8f8cafbfbbbg13/8fc8af9999bf9f99bfffffffdfddf",
  "f9f99bff9f9bfbf99bfffffff9999bfb99ffff99fbfbfbbbf9d99bf999dbf9999bfdffdffbbbbbf9999fff",
  "fffffbffbbf8fc8ef8fc8ef88f8effafcef88c8effcddefafcffff9d9ffffffffa8ccff98c8efa8c8ef8cc",
  "8ef88ccef88c8ef8fcdfffffffff8c8efffffff8fcfef8d89af8f88af8c98affe8caf8c88affc98afefeff",
  "f8c88afffffffac8cff9c88ffac88af8c88afccccef8c88af9f9dbfbfbbbg13/8ff8af89f8af8f88af88f8",
  "af8a8caff888aff898afaffbbf8888af8888afa88cfffccceff888ff8c8faf888caf8898af8fffafbbbbbf",
  "8f88afffffff8fc8af998cafffffff999caf9b8caffffffff99cafbf8dbf998caf998cafb98cff998cbfff",
  "ffffbfaeaf998caf999dafbfaeffffffff998cafffffff9fccafbbbfbf9f9dbf999dbf9b9dbff99dffffdd",
  "ffbfbfbf999dbf999fbffdddff999dbfb99dbf9f9fbf999dff999dbf9f9dbfbbbfbffbbfbfffffff9fddbf",
  "8988af8f88af89f8afffffff898ffffddcefaf8fbf8988ff8988afa98fff9988afa988bf8d88af898faf8f",
  "f8ag14/baaafffffffafeaafcdcfff8f8faf889faf8a8faf888faffabfafaf8fbf888faf888fafa88fffff",
  "ffffeccfef8c8fff888faf999fbf9f9fbfbbbfbf888fafffffff8fffaf"]

/-- Packed bitset 34 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask34 : Nat := sunMask% [
  "d9bfffffag27/efffffebefeff9fffffbg10/efbfefefag39/efffeg13/efffffeeefbfebffffffffbfeff",
  "fffefefffffffbfffffffffeffffbffbfefefbffeeg11/effffbffbffeefbg15/bfbfffaffffeffeffbffa",
  "ff9ag16/bffbffffffffbffffffffeffebffffdbfbff9bfbg14/bbfbff9bg13/afffffffffaffffcffefee",
  "efffe9g10/effffffbffaffffffffaffffffefffecffeffdafaffbafag11/effbffbffbbfbg37/efffafff",
  "ffbfefffffffffbfffbg11/efffefffafefbfbfffafbfffffffffefefffffffefag23/bfffdfffffffffbg",
  "17/bg11/bg15/bfffffffbfffffbg19/dg29/cfffefdfffffcfffafffffbg11/afd9ffbffeffffffffefff",
  "ffffddfffffeffag11/effffffffdg10/dg11/dfafffffffefdfffag17/bfffefbg21/bfbfffffffdfbfbg",
  "21/afbg11/afdfbfffffafffdfffffcfefffffbfffffffffefffffffefffdfbg27/dfeg23/ag16/dg17/ef",
  "feg41/effcffefffffeg17/effffffffcg44/eg17/eg17/eg17/eg11/eg23/effbbg16/bffbffbbfbg11/b",
  "ffbfffffbbfbffbg23/bbfbg35/bg13/eg11/eg11/eg66/eg10/efffffffbfbfdfafffdg11/dfefffffffb",
  "fffffbg21/efefffffffffafefffafbfffffffffefefffbfbg17/ag155/bfefffffefefaffbg29/effafff",
  "ffffffefffffffbfffefbfffffffefffefdfffffffbfffffffffdfbg27/dfbg17/bfffdfbfffffbg17/bg1",
  "5/dffffffbg17/bfffffbg29/ag23/eg17/bfffffeg137/bbfbfcfafffceffffceefffcbefbfffffbfeg15",
  "/bg13/efffbfffffffdaag11/efffffbfbfdfbfbg11/bff9g10/cfffffcbffbfcbffbg13/ebg29/dffbfdf",
  "ffbg14/bffbfccg18/bfbfffag17/afag17/ag17/efffbfafffffafffafeg15/bg23/bfbfdfbg25/bfffff",
  "bffffffffdfffffbg17/dbfbg20/bbg19/bfdg11/deffeffbffffdbffeg26/ag11/cffefddffeg37/dfffe",
  "fffbfffffbg13/bfefbfbfffffbfefffffffefbg19/eg33/bg13/efffbfd9ffbfeffffffdffffcabfaff9b",
  "fafffffbfefffbfefffefdbbfbg14/8bfffedbfefd8ffeg11/efffbfbfefbfbfffffffcfffefffffbg17/e",
  "g11/bfffffbfffffafffbfbfffffffffeg17/afeg38/bbfbg14/bffbg23/bffbbg16/bbfffffbfbg26/bff",
  "bg13/dfbfbfcfeg27/eg11/dfbg11/efffefbfbfffffffffafbg21/afbfffffffefffbfddffffcfafffccf",
  "feffeafefc9afafffffffefffbffbffbfdfffbg13/ecffefcdeffffaag16/bbfbfcaafbg13/"]

/-- Packed bitset 35 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask35 : Nat := sunMask% [
  "ddg197/eg23/eg24/effffeffefffffbffdg38/effeffffffffbffdffbg17/bffdg14/afffffffffeffffc",
  "g11/dg10/eg30/cfffffdefffffeg75/eg25/efffefffbfefffbfffefbfffffffffefefffffffefeg27/df",
  "ffffffffbg17/bg11/bg23/bfffffbg53/efdfffffdfffbfffffbg13/ddffbffeffffffffefffffffddfff",
  "ffeffbg11/effffffffdg10/dg13/efffffffefffffbg17/bg29/bg11/bg21/eg13/afdg11/dfffffcg17/",
  "eg11/dg31/eg23/eg16/dg65/cffefffffeg17/effffffffdg80/eg17/eg35/eg29/bg11/bg11/bg29/bg1",
  "63/dfeg25/bg27/efefffffffffefefffefbfffffffffefeg23/eg155/bfeg45/ag17/bfffefffffffffef",
  "ffeg19/dg29/dg23/dg293/cfefffceffffcfffffdg27/bg26/eeg11/efffffffbfdg15/bg13/efffffeg5",
  "4/dg54/eg19/bg35/efffffbfffffefffefeg43/dg33/bffffffffdg23/dg46/dg12/effefffffffdg30/e",
  "g16/ddg40/dfffeg37/eg29/eg33/bg13/efffbg14/dffffdfffbffdffbfffffbfffffbfffffffdfffbg20",
  "/dfffffdg80/bg11/bfffffffffeg17/efeg59/bg97/dfffffcg29/eg11/dg13/efffffffbfffffffffefb",
  "g21/eg15/dfffffcfeg15/dg11/eg11/dfffbg13/ecffefcfeffffeeg19/bfceeg15/"]

/-- Packed bitset 36 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask36 : Nat := sunMask% [
  "ffffffffbg59/bfffffbg57/efffffeeg16/eg66/eg18/bfffffaffffeffffffffbffdbg41/bfffffbfbff",
  "dbfbg17/bg17/afffffffffaffffcg11/dg10/eg25/efffecfffffdafffffag23/bg51/eg25/efffffffbf",
  "ffbfbfffafbg11/efffffffefbg23/bfffdg27/bg11/bg23/bfffffbg49/cfffefdfffffdfffbg19/dfffb",
  "g11/efffffffdfffffffffbg11/eg31/dfffffffffefdfffbg17/bg29/bg11/bg35/afdfbfffffffffdfff",
  "ffcfefffffbfffffffffeg11/dg31/eg23/bg16/dg68/efffffeg17/eg89/eg53/efffbg25/bg11/bg39/b",
  "fbg35/bg104/eg18/bfffdfag15/dg15/bg21/efefffffffffafefffafbg11/eg23/ag157/eg45/ag17/bg",
  "13/efffeg21/bg29/bg17/bfffffbfffffbg285/efffffeeffffeeg32/bg26/eg38/bg13/cfffffcfffbff",
  "fffbg47/bfffffbg17/bg21/bfffffag17/bfbg35/efffbfbfffffafffafeg39/bfffdfbg31/bffffffffd",
  "g23/dg24/bg21/dg12/effefffffffdg30/eg16/dg41/dfffefffbfffffbg13/bfffbfffffffffeg29/eg3",
  "3/bg13/efffbfddg16/dfbfbfffbfbg11/bfffffffdfbfbg14/dbffffdbffffdg18/bfbfffbg55/bffffff",
  "fffbfbfffffffffeg17/afeg39/bg19/bg45/bg51/dfbfffcfeg27/eg11/dfbg11/efffefbg11/afbg21/b",
  "fffffffffefffbfddffffcfag10/eafffddg22/dfffbg13/ecffefcdeffffeeg17/bfbfeebg15/"]

/-- Packed bitset 37 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask37 : Nat := sunMask% [
  "g43/bg11/bg76/efffffefffffeg11/efffffffeg29/eg25/bg32/efffffbffaff9g20/bffffffffbfffff",
  "fffeffffffffdffbff9ffbg14/bffbg17/bg14/cffeffeffffe9g10/efffffffffeffffffffag11/cffeff",
  "dbfbffbafag61/efffeg17/bg23/bfffbfbfffffbfffffffffefffffffffeg153/efdfffffcfffefffffbg",
  "11/afdfffbg11/efffffffdfffffffffag53/efffffag17/bfffffbg23/bg11/bg35/bg19/cfffffffbfff",
  "ffffffefffffffefffdfbg88/effeg41/eg197/bfffbg13/bg39/bg37/bg104/eg42/efffffffbfffffbg2",
  "3/efffffffffafefffafbfffffffffefffffbg175/bfefffffefefeg35/afffffffffefffffffbg37/dfbg",
  "27/dfbg17/bfffdfbg23/bg273/eefffffeffffebffffffffbg17/bg13/eg12/eg20/bg17/bg147/afeg17",
  "/ag17/efffbfafffffefffafeg15/bg76/bg17/dbg22/bbg19/bg14/effeffbffffdfffeg26/ag11/cffef",
  "dfffeg37/dg27/bfefbfffffffffefffffffefbg19/eg33/bg17/bg19/dfffbg11/bfffffbfffffffdfffb",
  "g14/9fffffdfffff9g34/dg27/eg17/bfffffafffbfbg27/ag58/bffbg23/bg20/bbg87/eg11/dg17/efbg",
  "11/afbg35/bg13/ccffeffeffefcfffeg11/bffbffbfdfffbg14/cffefcg27/bfeeg16/"]

/-- Packed bitset 38 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask38 : Nat := sunMask% [
  "g49/dg82/efffffefffbg13/efffffffefffffffbfffffffffefffffffbfefefbfffeg23/eg28/efffffff",
  "faffdg20/bg17/effffffffdffbffdffbg17/bffdg14/ag14/cffeffffffffdg20/ag20/cffeffdffafffe",
  "fag83/bg15/efffffffbfefffbfffffbfffffffffefffffffffefeg151/efdfffffdfffffffffbg11/bfdf",
  "ffbg11/efffffffdfffffffffbg31/dg21/efffffag17/bfffffbg23/bg11/bg35/ag13/dfffffcg17/eg1",
  "1/dg31/eg23/eg79/effcg35/dg158/bg17/bg11/bg170/eg50/bfffffbg21/efefffffffffefefffefbff",
  "fffffffeg25/eg155/bfeg45/afffffffffefffffffbg13/efffeg19/dg29/dg65/dg257/eeg38/bg13/eg",
  "12/eg20/bg17/bg167/ag17/efffffbfffffefffefeg71/bg38/dffbg56/effefffffffdg30/eg16/ddg40",
  "/dg39/bfefffffffeg21/eg33/bg13/efffbg14/dffffffffbffdffffffffbfffffbg32/dfffffdg80/bff",
  "fffafffffbfffffffffeg17/efeg59/bg23/bg109/eg11/dg13/efffeg13/efbg21/efffffffffefffbg23",
  "/efdg21/bfdfffbg14/cffefcg27/bfceg16/"]

/-- Packed bitset 39 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask39 : Nat := sunMask% [
  "ebafffffcaag13/eaaaafffdaffefffffca8aafcefeffff9ffffffeafefaaaffe8fffdffeeffbbfffeffea",
  "g23/bfffffffefeabfefffffeeefbfeaeafffafbfffffbbffaeefffffeg11/afffffffffeeafffffffffbf",
  "fbffffefffbfbbffefabg15/eeefffefeffefeffffeffffccceg10/dfffcecg10/ddfffffeeffffffffeff",
  "fffcceeffeffefffddg22/dfffedecffff89afccfcefda8cbfc8a8bff9dcefeffdffdccceffffffffe9cff",
  "ffffffec8caffd88affaaeafeeaeafefffaffbbbbffbbbbg21/aeaffffffffaaeffefffefffffffeffffff",
  "bbfbfffffffffaefffffefffbffbfffbfaffaaebfeaaeafefbeeffbffffeabeg22/bbbfdffdg24/bfffddg",
  "10/bg17/d9bffbffbffbbfbfffddbffffffffbffbfffffffdfdfffffffffdfffbfccfcefcffeffcdffaffc",
  "faefffffffdff8afccfcfffefdfffffeaffffffffcf8ffdffeafeeffbfeffeaffffbg20/effdefcfffafee",
  "ffefdbfdbffffffffaf9ffeffbbfeafbg11/dfffffbbffbffbfffffffdafdbfefffafeffdaffffffffafba",
  "g11/bfef8cbfcfffbfffffffcfcfffff98bfffd8ffefffffdf88bfcffcffff9dg10/ccbfffffffffdcffff",
  "ffbfef9fffffbbbfefbag10/dffff98aafff9bbffcfeeffecefffffffff8fefffffbfffcceeffeffeffe8e",
  "fffffbbfffaeafff8baff99ffffaafafff9eafffbbbfffbfafffffffffdfbffdffbfffffaffcffeg11/bff",
  "dg11/cg11/effffffffaffcffffffffaffdfffffeffbg17/ag11/bffbbfffffbfbffffffffbffbffbbfbg1",
  "0/bbffbbbg33/bbfbffbffbfffffbg23/bffbg17/affbffbffbffag17/eg26/bfffffbffaffbffffffffbf",
  "fbffeg18/88afdf8fffdcfcffffffffd888fff8fbefffffbfffffffddfcefffcdfffffeeffffffffc8feff",
  "cacaffaaeafff9cag19/dfdfbff9cbafdfd9bfcdddefeaefbffffffff8d9ffffffffcffdfffffffffeefff",
  "fffbaff8d9affdd9fffccdefeaffbfffddbffffffffbffbg13/efeeffefeaaffffffffeeebffffffffafae",
  "fefffffeeeeeffffeg11/bbfeeefaffffbfffafeafefffffeffeaffffbbffffeeg15/dfffffffbffffffff",
  "f9dffffb9bg10/9bfffbbbffffdffff9ffffffbffff99bfffbfffffbdffffbfffff9dbfffbbbg15/dfbff9",
  "f8bfdffdbfcffcffcafdbff8f8fffcffffeff9bfeffbafeefeeffefffffffeeg14/8feaffbffbfefffbffb",
  "fbg14/dg126/bffafefffffeeffffeeffbfeaffbffbffffefffbffaffafefffeg13/eeffefffffbffeffef",
  "eeffafefffafffffbfffffbg11/bff9acffffefffccfcefcbafbfc8acaff8fcefffffffefedefffffffffb",
  "cg15/eeeafffbeafffaeafefbdbffbbfbg141/9bbfffbbbfffffffdfddfffffffffdfdfffff9bffffffffd",
  "ffffff9g11/bbbffd99g10/bfbffffdfffbbbbffbbg13/bfeff8fffffaffcffcfffffcffcffffffffdg23/",
  "cfffffaffeffffffff8ffdffcfffffeffeg14/affffffffdfffffff8fffdf9fbfcedffffecfbfcc8fbfffd",
  "fffefffffdc8fbfffffffffcfffffffffedfffffd9fffffffffeeafbfffdfbfffbfbg13/dfffffe9fcbfcf",
  "fcafffffffcafdbffef8afffffffeffbffcffaafcffceg14/8f8fffcfffff8ffag11/bffffbbfeffaaffff",
  "fffdfffbffbaeeffffffffddcffff8cg18/bff99faffdfcefffaefffffebfffffffffeeaff98eaffbbfaff",
  "ffeg22/dfbffbbfbfdf9dbffffffffbffbfffffffffddg10/bdbg17/bff99dbg17/bg14/bbfbfffffffffd",
  "ffff99dbfdf9fbffdfdffffffffd99ffffdfdg14/dffdffffbg10/d9dffffbfbfddbfbfffffbg15/bfbg11",
  "/bfedffffcfffafccffeffaffbfccffaffaffefffffffc8ffafdeffeffeg10/ecffeffcg11/bffbg11/bfe",
  "affag13/"]

/-- Packed bitset 40 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask40 : Nat := sunMask% [
  "ffffffffeag23/affeg11/eefeg14/efbbafffag54/bffefffffeeffffeafffffffbfffffbg11/eg11/eg1",
  "1/ag17/efffffffffefag22/effffeg11/eeeg29/dg70/a9fffcfdfffaafffeefffffffdffeffdg16/bdff",
  "ffffffeebdfffdaffffaag16/bbffffbbbg50/eg19/aefffffeffffffbfffbfbfffafbg11/efffffffefbg",
  "23/bbffdffdg24/bg15/bg18/9bffbffbg23/bg19/dfffffcfffefdfffffefffaffffbg14/ccfefffeffff",
  "fffeeg10/affffffag11/eg31/dfffffffffefdffdg11/bfffffbg17/dfffffbg41/bg16/bfbg13/cfefff",
  "fffbbffff9ffeg11/cffdffffbdg12/bg29/bfffbbg138/bg59/eg41/bg14/bbg22/bbfbg11/bg38/bbfbg",
  "140/eg18/b9bfffaffffdfcg10/aafffffbefffffbg11/efffedfffffeeffffffffdaffffdafag10/eeg26",
  "/9fbbfffffffdffdfffbg13/9g29/bfffbf9bffdf9g27/bffbg19/efeefffffffffeeg12/eefeg29/eg12/",
  "effag17/bffffeg34/bdfffffbg11/9g16/bffffffbffffb9ffffbfffffbg40/bfbffffffffeffefffbg16",
  "/effbg201/bffbfefffffeeffffefffffeaffbfffffffefffbfffffffeg30/effeg11/eg11/bg21/efffcf",
  "fcefcbafffeaafbg28/cg16/eeafffbfag14/bbg264/9fffffaffcffcfffffcffeffffffffdg23/effffff",
  "ffeffffffff8g29/ag38/efefbfffffffeg19/efffffffffeg33/bg20/9fdbfeffeffffffffcafdfffefaa",
  "g10/bffffffffcffcg15/af9fffdfffff8ffeg17/bfeffabg15/bg18/cg18/bg10/cffffeefffffeg11/ea",
  "fffafeg10/eg27/bbfbfffbg10/bg47/bbdg33/bbg21/dffffffffdg17/dg14/dffdffffbg11/bdffffbfb",
  "fffbfbg21/bfbg14/dffffdfffffccffeffaffffeeffag19/dfffeffeg10/eeffeffdg26/bfeaffbg13/"]

/-- Packed bitset 41 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask41 : Nat := sunMask% [
  "ffffffffeaag22/affefffffeaffafeefeffffbffffffeefefafag10/efffbbfffeffeeg31/effaffeffff",
  "feeffffeffefffffbfffffbg11/eg11/afffffffffefafffffffffbfffffffefffffffffefag18/efffffe",
  "ffeg11/effeg14/cg13/dg15/eg11/effeg31/efefffffa9ffccffffdabcg11/cffeffdffdcg12/bcfffff",
  "fffeeaffffdfdfffaaeffefaeffefffffffbffffbfbg23/ebfffffffffaeffeg11/efffffffffbffffffff",
  "fbffffffeffffffbfffffbfffaeffefaebfeg11/effeg26/dffdg59/dg50/dfffbfccfeefcffeffffffeff",
  "ffag12/afddfffffefffffffeeg10/affdffeffffffbfeffeeg25/efffffcfffefeeffffdbfdg11/9ffeff",
  "ffffag13/dfffffbfffbg10/dfffffefffefefffeffffffffafbeg15/efbfffffbg45/bg11/efbg10/dfff",
  "fffbg11/bffffbg138/bfffffafffffeg59/bg11/bg17/ag134/bg17/ag56/bffffffffbffbg11/bffeg18",
  "/e8afdfafffdffefffffffffeeefffffbefffffbg11/efffedfffffeeg14/cacfffeeffffffeeg26/bebaf",
  "dff9bfcffdefeaeg12/9ffffffffcg12/efffffffbeg10/9ffffffffeaffbg14/bffbg13/efefffefefaff",
  "fffffffeg15/efffffeeffeg19/eeefaffffffffeffffeg21/eg23/bfffffffffbdg17/dg23/bffffbfbff",
  "fffffffbdffffbg34/9fabfdfffffcffeffdbg16/efffffefffafeffeeffeffffffffeg14/8feffffffbfe",
  "g150/bffafefffffeg11/eg11/efffbffbffbg41/afefffeg11/bg21/efffcffcefcfafffffeeeg13/efff",
  "efffffffffbeg17/eafffbefffffeafefffffffbg261/eff8fffffaffcffcfffffcffeffffffffdg23/cff",
  "ffffffeffffffff8ffdffcfffffeffeg14/ag16/efffdfffbfeefffffeffffefefffffffffefffffdfffbf",
  "ffffffffefffffffffeg18/eg14/bg20/9fcbfcffcafffffffcafdfffefeefffffffeffbffffffefcffcg1",
  "5/afffffcfffff8g20/bfeffaag15/eeeg15/ecg24/affffcefffbefffffeg11/eafffafffffbfaffffeg3",
  "0/bfffbfbg35/bg21/bg19/bg37/dfbfbg22/dg22/bg11/bfffffffffddbfffffffbg17/bg14/dffffdfff",
  "ffccffeffaffffeeffefffffeffffffffcffefdfffeffeg17/cg26/bfeaffag13/"]

/-- Packed bitset 42 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask42 : Nat := sunMask% [
  "g36/effffffbbfbfeefeg11/eefefefeffeg11/bbfffffffbg23/bg13/efffffefefffffeefffag19/eg11",
  "/afffffffffefafffffffffbffbffffffffbfbbffefabg26/efefffffffffdfcg15/cg19/eeffffffffeff",
  "fffcfffffeffeg32/dg11/cffeffa8ffffdecffffdfefeffdfffdcfefffffffff9cfffffffffe8faffdf9b",
  "ffbaffffeaeafffffbffffffffbfbbg33/eeg21/bffbfffffffffeefffffefffbffbfffffbffbfffffaeeb",
  "feffffffbfffffbg28/dffdg28/dg30/dg38/dg17/ccfcefcffffffdffeffcffeg20/efdfffffeg11/8ffd",
  "fffffffffbfffffbffffbg23/dg14/dg17/efffffeg35/dfffffffffefefffeg10/bg16/bfbg22/effffdf",
  "ffefffffdf8fbfeffeffff9dg10/cfbfffffffffddffffffbfef9fffffbbbffffag15/99fbffffffffcfee",
  "ffecefffffffff9fffffffbfffeeffffeffeffe8eg10/afaffffbaff99fffffafafffbfafffbbbfffffbg1",
  "4/dffbffffffffdg17/dg11/eg23/effffffffbffdfffffeg20/bg11/bg41/bfffbg35/bfffffffbg29/bg",
  "20/eg11/eg53/eg17/eg18/bbbg10/eg10/eefffaffefffffbg15/eg16/effeffebffffaafbfffbfag23/b",
  "fffdbbfffffffcfddefeeeg10/edfffffffffcg12/efffffffbeg10/9fffecdfffeffbg17/bg44/bffffef",
  "ffffefefeg19/eeefaffffbfffeg42/dg17/9dfffffdg35/bffff9fbfffffffffbdffffbfffff9fbfffbbb",
  "g20/9fbbfffffffcffeffcag16/efffffefffafeefeeffefffffffeeg14/8fffffbffbfeg23/dg129/bfff",
  "ffffeeffffeeg11/bffffefffbffeffeg19/eeffefffffbffefffffeffafefffag11/bg15/bdffffffffcd",
  "fcffcfafffddecfffbg10/efefefffffffffbeg17/eafffbffffffeaffffffffbbfbg262/dffffffffcffc",
  "fffffcffdg32/cfffffeffeffffffffcffdffdfffffeffeg14/effffffffdfffffffdfffffffffefffffff",
  "cfffffcfffffdfffefffffffcfbfffffffffcfffffffffeg25/dfbfffffbg20/9fdbg13/eafffffffcffff",
  "ffffeffbffffffeffffeeg14/afffffcfffffcg14/bffffbbfefffbg11/bg14/dfffffffdg18/bfffbfaff",
  "fffefffbg19/aff9affffbbfbg29/bffbbfbg14/bg12/dg11/bfbg21/dg19/bg14/bg17/99dbg51/bg11/9",
  "fffffffffdfbfffffffbg17/bg11/bffdg10/ccffeffaffffffffeffaffefffffffccffeffeffeffeg17/c",
  "g11/bffbg11/bffaffbg13/"]

/-- Packed bitset 43 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask43 : Nat := sunMask% [
  "fbbg40/bbfbfffffffffdg11/bfbg23/bg23/bg13/efffffefefffeg75/bfffffbg26/eg11/dg17/dg20/e",
  "g14/dg53/cffeffaafffedg10/effffffdcfeffffffffebg10/c9faffdffbffaag13/affffffffbffbg37/",
  "efffeg17/bfffffffffag13/bfffffbg15/bfffffffffeg149/cfffefdfffffcfffeg13/dfffbg17/eg13/",
  "dg15/ag43/dfffbg13/efffbfeg27/bfffffffdg27/bg11/bfffbg23/bfffffffffefffffdfafbffffffff",
  "fbg13/bg21/bfffffffbg20/ddg16/eg23/ddg11/dg13/effffffffddg11/dfeg29/bg101/bg11/bfffbg1",
  "9/bfffbg13/bfffbg35/bg37/bg104/eg18/9fbg21/8g13/bg15/cg19/efffag11/9fag26/ddfffffffffc",
  "fdfefeeeg21/cg12/eeg16/dfffffccg75/efffffefefeg19/eg33/bg39/bg23/bg23/bg23/bfffffbg22/",
  "bg17/bfffffbg29/eg23/eg17/bg143/bffbfffffffeeffffeeffffebg10/efffbfffffeg19/eeffefffff",
  "fffeg14/afffffbfffffbg11/bff9bfffffffffcfffffcfafbfebag15/efeg31/bfffbg16/bbfbg271/dg1",
  "1/dg89/dfffffff9fffffffffefdfffffffbfef8fffffffffefffffff8fbfffffffffcfffffffffeg25/df",
  "bfffffbg20/9ffbg13/eaffbfffffefffffffefffffffffeg20/9fffffdfffff8g14/bfffffbfefffbg53/",
  "bfffffafffffffffbg23/ag40/bbfbg14/bffbg21/bfbg20/9bg34/bg17/d9fbg51/bg10/dbfffffffffdf",
  "bg25/bg11/bffdg10/ccffeffaffbfcfffeg13/d9ffbffffffffeg17/dg26/bfeaffbg13/"]

/-- Packed bitset 44 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask44 : Nat := sunMask% [
  "g120/bffbffffffffeffeffafefffafeg24/ebg10/ag11/affbfffffffffbfbfffffbffbbffffeg14/bfff",
  "bfffffffeeffff8bffaff9fcffffffffbffdff9fffbfffffffb9fffffafcefbffeffffffbf9afffff8fcaf",
  "affcffbbffbg13/dffdbffdfdfffffffffcffefaaffffa9fffff9ffeffffdfffdffeffefabfaafffffcfff",
  "ffcfcaffffbbfbbfffffcfcafafffag45/afefafafeg13/bbefafffffffafaffffafeffbbffbfffffbfbbf",
  "ffffaaeafafaeffbbffffeefeg146/ccfeffdfffff8fffeffcffafffffffdfffbffffbbffcfffffffcefbf",
  "f9bffef8ff9ffdfffdfdbfbfffbfbffbbg22/dg14/9fffaffff9efffffffafffbfafffbfffffffafffffff",
  "ffefbff9bfffffffdfffffffffafaffdag22/bbfbf9dg22/98ffffbfbfafdfff9f8fbfafbeffbf8g11/cfb",
  "fffffffdfddfffffdbfef8fbfffbbbffffeg11/9bff9ffbfffffffffdeeffa9eaffffffff9ffffffdbffff",
  "fffffefaaffa9ffffffaefffbeaffffbaffa9fffffbeafff9fafffbbbg20/dfbfffffffffdfffffffeffff",
  "fafffdfffffffbg15/cfffffefefffcfffffffafffffffffcfffffffeg11/eg14/bfffbg13/bfbfbfbfbg1",
  "3/bfffbg33/bfbfffffffbg25/bffbbfffdg15/decffffdcffffeffffffcg10/efffffddg21/dfdffffcef",
  "ffffcg10/eg10/dfffffff99bg10/cffffffffbb88fffaffafbfcfbg15/cg18/9fffebdfffa8cafbf9caff",
  "bbbbg13/bff9bffddfffffffffdfddeffeefeffffffffcg10/dfcfeffffffffecffffeffeg10/dfffecdff",
  "fcfdffffefeg27/d9bfffffffffddg15/bffbfafcfffefcfeg14/af9ffffd9bffef8fffefdfffffdffefcc",
  "fffffbbg21/dg11/ddffdf9dbffff9ffffbg11/9fbfffbbbg10/9ffff99bffffdfffffdffff9dffff9dbff",
  "fbbbg259/bfffbfffffffeeffffeeffefabfffffaffafefffbfffffefafffafbffffffbffffeeffefffffb",
  "ffefffffeffafafffafbfffbg17/bffdddffffffffccfcffcfcfffcdccfffcg10/cfcfffeeffffedg11/df",
  "dfffefefffefffffffcg29/dg242/dfddffffffffcefceffefcefcfeceg15/dfffffffffeecffffffeefee",
  "eceffefcefdfddfffeccefefeg10/efeffffffffdfffffff9dffffffffefddefff8dafaf8fefffbfafefef",
  "ffbf8fafffffffaf8ffffffaffafeffffff9ffffcdfffffcffbfddbfffbfbg16/dfff9fdbfffffffeffeff",
  "eaafafff98ffffffffefffbfffdfeffffeafedcffffdfceff9f9fffefffffa8dfff99dbfffffffffbbbfeg",
  "15/bg13/ddffffdbfdag15/efbf9fafafbfbfafbbbffff9fdg14/9badfff9bdbfbfag21/dffdbg27/ddg41",
  "/dffffffffdfdfffffddfffffdg23/dffbbbfbg26/dffffbfffbf999fffffffffbbbffffdfdffbd9ffffff",
  "fff9f9ffffffdbg25/bfffbfddg10/ccffef9affafffffeffaffafffffff89ffaffeffafa9g17/eg11/9ff",
  "bfffffffbfffffeeg10/dfffff"]

/-- Packed bitset 45 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask45 : Nat := sunMask% [
  "g132/efffffefefffefeg73/bg31/eeffffcfffeffdg16/dg12/dffffffffeg13/dg35/dg18/cffeffafff",
  "ff9fffff9g11/dffeffffffffeg11/cffafffffbffbg14/bg49/efffeg17/bfffffffefbg10/bffbfffffb",
  "ffbg12/affffbffffeg149/cfffffdfffffefffefffffbfffffffdfffbg17/eg13/dg15/bg43/dfffag13/",
  "efffbfefffbfffffffefffffffffefffffbfffffffdg39/bg27/9fffffffbfefffffdf8fbfffffffff9g11",
  "/cfbfffffffffdg11/9fffffffbg38/edfeffffffffdg24/dfffffffeg14/edg11/dg58/dg23/cg11/cg74",
  "/bfffbg13/bfffbg35/bg37/bg147/8fffffffbfffffbg15/dg23/bg11/dg39/dfdfeffeefeffffffffdg1",
  "0/dg12/eg23/ecg53/dg16/bffbfefffffefcfeg45/efffffffbg39/9fbg21/bfbg21/9fbg27/bfbg271/e",
  "effffeeffffebfffffbffbfefffbfffffeg20/effefffffbffeg14/bfffffbg17/bg13/cfffffcfefffefe",
  "g17/eg327/deffeg11/eg26/eg11/effefffffeg37/dg17/efdfffffcfbfef8fffffffffefffffff8fbfff",
  "ffffef9g35/dfbfffffbg41/bg17/bg26/bg11/bg62/eg17/bfffafafffffffffbg23/ag11/eg178/dg24/",
  "bg10/d9fffffffffdf9g37/bg13/cfffeffaffafffffeffbffbg19/edg46/eg17/"]

/-- Packed bitset 46 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask46 : Nat := sunMask% [
  "g132/effeffafefffbfeg24/eg11/ag11/affbg17/bffbfffffeg32/cffffffdg13/dffdg12/dfffffffeg",
  "14/defffffeg37/dg14/aaffffbbg13/dg27/efffffffbffbbfffffefcg52/efffbg17/bbeg11/effffffe",
  "ffbbg10/bbfffffaeeffafffffbbg154/cdfeffdg12/cg23/cfffffffefffffffffef8ff9ffffffffdffff",
  "ffffbffbg23/dg14/9g17/afffffeg23/bg11/dg11/eg29/bfbg33/efdfffbf8fffefffffff9g11/cg11/d",
  "dfffffdffef9fffffbbfffffeg15/9g13/efffedefffffffff9ffffffdbfffffffffeffffff9g11/bfffff",
  "fbfffa9g11/9fffffbbg21/dfbfffffffffdfffffffefffffbfffdfffffffbg15/cg11/efffffffaffffff",
  "fffeg19/eg14/bg17/bfffffbfbg17/bg35/bg41/dg15/decg10/effffffdg10/efffffddg21/dfdffffee",
  "fffffdg29/bbg11/efffffffffbaafffaffffbfeg17/eg22/effffffeeg33/ddfffffffffdfddfffeeg21/",
  "dg36/ecffffefdg63/bg10/efeg77/dg17/9dfffff9g35/bffff9g12/dffffddg10/bbg260/bg11/efffff",
  "eeffffbbfffffbffffeg11/eg17/eeg11/efffffeffffafffffbg26/dffffffffcdfeffcfefffddecfffdg",
  "10/efefffeg26/eg11/cg272/dfddffffffffcffcfffffcffdg31/dffffffeffefeffffffcffdfddffffcc",
  "g17/eg16/9fffffffffefdfffffcfffbf8g11/efffbf8g11/8fffffffffbg23/bfdfffffbg22/bg10/effe",
  "ffeafffffffaffffffffeg14/eg15/bfffffefffffafffffbg13/bffeg30/dfffffffdg16/efffffag11/b",
  "g22/badfffbg120/ddg32/bbbg28/dffffbg19/bfffffffffbd9fffffffff9f9ffffffdg33/dg17/ag11/a",
  "g10/89fffffefffffdg17/eg11/bg10/bg23/"]

/-- Packed bitset 47 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask47 : Nat := sunMask% [
  "g265/dg29/dg29/dg53/bfffffbg53/bg83/bg23/bg11/bg17/bg420/dfffff9g11/bg11/dg11/dg11/bff",
  "fffbg40/b9g10/bffffffdg17/9g11/bg10/b9g179/bfffffbg17/bg35/bg94/ddg23/dg173/dg29/dg11/",
  "dg23/dg53/dg16/bg36/dg71/bg29/bg17/9g17/dg298/bfffffbg101/dffffffdffffdg18/dg10/dg11/d",
  "g336/dg11/dg29/dg53/9fffff9g17/9g11/9g23/dg17/bg100/bg84/bfffffbfffffbg23/bg11/bg107/d",
  "fffffdg76/99g11/bg10/dbg11/9g58/bg11/bg23/dg29/dg34/"]

/-- Packed bitset 48 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask48 : Nat := sunMask% [
  "g132/efffffeg33/bg47/bg31/efffffcbffaff9g20/bffffffffdfffffag14/bfdg18/bffbg32/dfffffa",
  "fffff9g17/dg11/afffffcfffffcg11/bg60/bfffefffeg17/afffffffffbffffefffffbffbfffffbffbg1",
  "0/efbffffbffffeg149/cfffffdfffffefffefffffbfffffffdfffbfffffbg17/bfffffffdg15/bfffffbg",
  "37/dfffag13/efffbfefffbg23/bfffffffdg11/efffbg51/9fffffffbfefdfffff9fbfffbfffff9g11/df",
  "bfffffffffdg11/bfbfffbg40/a9faffffffffdffffffdg16/b9g11/bfbffffffffa9g11/bfbg56/dg23/c",
  "fffffefffffcg72/bfbfffbg13/bfffbg35/bg94/ddg21/dfdg65/bfffffffbfffffbg91/dfffeffeffeg1",
  "9/dfffeg14/eg17/edg53/dg16/bffbfffdg61/bg39/bfbg21/bfbfffbfbg15/bfbg27/bfbg271/eg12/bf",
  "ffffbg14/eg14/bfffffeffeffffffffeg10/eg41/cfffffcfffffeg17/dg345/eg26/eg11/effeg19/eg4",
  "1/efdfffff9fffef9fffffffbfefffffff9g11/9g23/dg13/bfffffbg41/bg17/bg38/bg58/dfffeg17/bf",
  "dfbfafffbfbfffbg21/dfbg11/bg202/bbffffdfffffdbfffffffffdf9g51/cfffefdaffafffffeffbg20/",
  "bff9g64/"]

/-- Packed bitset 49 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask49 : Nat := sunMask% [
  "g132/efffffefffffefefffffffffefffffffefbfffffbg17/bfefefffffeg19/bfffeg27/eeffffcbffaf",
  "f9g16/ddffbffffffff9fffffaffeffffffffdffbfd9g17/bffbg17/ag14/cffeffefffff9fffff9g11/df",
  "feffffffff8fffffcfffff8ffaffdffbffbg14/bg49/efefeg17/bffbbfbfeffffffefffffbffbfefbfaff",
  "bg12/affffbffffefeg151/efdfffffcfffefffffbfffffffdfffbfdfffbg11/efffffffdg21/bg19/cg21",
  "/efffffag17/bfffffbg17/efffffbg47/ag19/cfbfbfff9fffffffbfefdfffdf8fbfdfbg17/cfbfffffff",
  "dfdg19/bfffeg13/bg20/edfeffffffffdffffffdffffddffffdg14/effcffffffdffffcdg11/dg58/dg23",
  "/cfffffefffffdg11/dg62/bfffbg13/bfffbfffffffbg27/bg13/bg23/bg26/deg11/cfffffffffddffff",
  "fdg22/dfdg11/cg11/eg29/dg11/8fffffffbfffcfbg33/8fefffag11/cfffffbfbg17/eg13/cfffefeeff",
  "effffffffdg10/cfffefffffffecfffffcg11/ddffffccg11/eg41/dg16/bffbfefcfffefcfeffbdg41/cf",
  "ffffffbg37/dfbfbg11/bfffffffffbfbfdfbfbg15/bfbfffbg23/bfbg13/dg257/eefffffeffffebfffff",
  "bffbfffffbg11/bffffffffbfffffeg11/eg14/bfffffbg17/bg147/efeffbffffefffbfffefafffffffeb",
  "fffffbffeffbafafffffeffbag17/bg52/9ffbfffdg13/bffffffff9ffffffbfbfffbfbg20/bbfbg17/bg2",
  "5/dfefeffdffffffdg16/cfffffdfffffcffefddcfeg15/eg21/dg17/efffffffbfffefafffffffbfefeff",
  "fefafbfffffffeg25/eg13/bfffffbg13/eg18/dffffffbfbffdfffff9ffbfffffbfdfdg10/dfffffdg11/",
  "dbfbff9g34/dg21/efdfffeg15/efbfdfafafdfbfbg25/dfag23/efffffffffdfffbg13/ddfffffbfffff9",
  "9g13/bfffbfbffffffffdfffffdfffffbbfffff9fbg74/dffffefcfffffffffdfffffebfffffdfffffdaff",
  "fffffffdf9g23/efffffffffefffbg13/cfffeffeffefcfffeffbg10/d9ffbffbffbff8g11/cffefcdg28/",
  "eg17/"]

/-- Packed bitset 50 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask50 : Nat := sunMask% [
  "g132/efffffeg17/efffffffefffffffbg17/bfefffffffeg19/bfffeg27/eeffffcbffaff9g20/bffffff",
  "ffbffffffffeffffffffdffffd9g17/bffbg17/ag14/cffeffefffffdg20/effffffffeg11/cffeffdg70/",
  "efffeg17/bg23/bfeg19/efffffffffefeg151/efdfffffcfffefffffbg11/bfdfffbg11/efffffffdg41/",
  "dg21/efffffag17/bfffffbg17/efffffbg47/ag19/cg17/eg11/dg29/dg25/eg34/edfeg41/effcg24/dg",
  "169/bg17/bg11/bg92/dg22/dg97/dfffffffbfffffbg33/cfffffeg11/cg25/eg155/bfefffffefefeffb",
  "dg41/cfffffffbg37/dg29/dg65/dg257/eefffffeffffebg53/eg188/efffffffefffbfffffafffffffeb",
  "ffffffffeffbffaffffffffbeg73/bg35/bg26/bg20/bg29/eg26/eg11/effefddg40/dg39/bfefffffffe",
  "fbfffffffeg45/bg13/eg18/dffffffffbffdffffffffbfffffbg32/dfffff9g62/eg17/bfffefafffffbg",
  "27/eg58/bfffffbg20/bg109/eg11/dfffffeg49/efffffffffefffbg13/dfffeffeffefdfffeg17/bffff",
  "fbffag11/cffeg49/"]

/-- Packed bitset 51 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask51 : Nat := sunMask% [
  "g132/efffffefffffeg19/eg27/efefffffeg19/bg31/eeffffcbffaff9g20/bffffffff9ffffffffeg11/",
  "bfdbg17/bffbg17/bg14/cffeffefffff9fffff9g11/dffeffffffffag11/cffefffffbffbg14/bg49/eff",
  "feg17/bfffffffeg15/bfffbfag15/afffffffffeg153/efdfffffcfffefffffbfffffffdfffbfffffbg11",
  "/efffffffdg21/bg41/efffffag17/bfffffbg17/efffffbg47/bg27/bfffffffbfefffffdfafbfdfbg17/",
  "efbfffffffdg21/bg38/edfeffffffffdg32/eg14/edg11/dg169/bfffbg13/bfffbg35/bg185/8fffffff",
  "bfffffbg33/8fefffag11/cfffffbg33/cfffefeeffeffffffffdg10/cfffefffffffecg18/dffffecg11/",
  "eg41/dg16/bffbfefffffefcfeffbdg41/efffffffbg37/dfbfbg11/bfffffffffbfbfdfbfbg15/bfbfffb",
  "g23/bfbg13/dg257/eefffffeffffebfffffbffbg17/bg26/eg14/bfffffbg17/bg385/dfffeg26/eg11/e",
  "ffefdfffeg37/dg17/efffffffbfffefbfffffffbfefffffffafbfffffffeg39/bfffffbg41/bffdfffffb",
  "ffbfffffbg14/dg23/bg62/eg17/bfffafafffbfbg27/ag58/bfffff99g17/bfbg20/bbfffff9fbg79/eg1",
  "1/dfffffeg13/ag11/bg37/bg13/cfffeffeffefcfffeffbg10/d9ffbfffffbff8g11/cffefeg29/eg17/"]

/-- Packed bitset 52 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask52 : Nat := sunMask% [
  "g132/efffffeg33/bg17/bg29/bg31/efffffcbffaff9g20/bffffffffdfffffaffeg13/dg18/bffbg17/b",
  "g14/dffeffefffff9g17/dffeffffffff8fffffcfffffcffaffffffffbg64/efffeg17/bfffffffeg15/bg",
  "21/bfffffffffeg155/dfffffefffefffffbfffffffdfffbfffffbg11/eg29/bg47/ag23/bg17/efffffbg",
  "47/bg27/bfffffffbfefffffffbfbfffbg19/bg29/bg17/bg20/edfeffffffffdffffffdg10/dg14/eg14/",
  "edg70/dg23/cfffffefffffdg74/bfffbg13/bfffbg35/bg64/dg12/dfffffffffddfffffdg90/9fffffff",
  "bfffdfbg57/bfbg35/effeffeg23/eg14/eg17/eg54/dg19/bfffdg10/bg50/bg37/dfbfbg21/bfbfdfbfb",
  "g15/bfbg27/bfbg13/dg257/eg11/ebg35/bfffffeg11/eg428/eg26/eg11/effeg43/dg17/efffffffbff",
  "fefffffffffbfefffffffbfbg47/bfffffbg41/bg11/bfffffbg38/bg58/dfffeg17/bfdfbfafdfbfbg25/",
  "dfbg37/bg26/ddg34/dg89/dffffefdfffffffffdfffffebfffffdfffffdbfffffffffdf9g37/bg13/cfff",
  "effeffefffffeg20/bffbff9g11/cffeg49/"]

/-- Packed bitset 53 in the quad geo6r07pos y certificate. -/
noncomputable def certificateQuadGeo6R07PosYMask53 : Nat := sunMask% [
  "g132/efffffeg17/efffffffffbfffffbg17/bfeg27/bg31/eeffffcbffaffbg20/bffffffffdfffffaffe",
  "g13/dbg17/bffbg17/ag14/effeffefffffdg17/dffeffffffffcfffffcfffffcffeg73/efffeg17/bg23/",
  "bg31/eg153/efdfffffefffeg17/bfffffbg11/efffffffdg41/dg21/efffffag23/bg17/efffffbg47/ag",
  "19/eg17/eg102/edfeffffffffdg32/effcg11/edg181/bg17/bg104/dg22/ddfffffdg90/dg13/bg33/dg",
  "61/effeffeffffffffdg29/cg12/dffffeg74/bg14/bdg49/bg37/dfffbg11/bg11/bfdfffbg17/bg29/bg",
  "13/dg257/eefffffeffffebg35/bg17/eg188/efffffffefffbfffffaffffffffbfffffbffeg14/bg71/df",
  "fbg17/bffffffff9g35/bffbg17/bg29/eg26/cg11/effefdg41/dg39/bfefffffffffbfffffffeg45/bg4",
  "1/bffdffffffffbfffffbfffdg10/dg23/bg56/efffffeg17/bfffffafffffbg65/bg26/ddg19/bg14/dg1",
  "2/dg81/eg11/dfffffeg23/dfdg37/bg17/effeffefffffeg20/bffbff9g11/cffeg49/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R07PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R07PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R07PosYMask2
private noncomputable def m4c0 : Nat := certificateQuadGeo6R07PosYMask3
private noncomputable def m5 : Nat := (sunMask% ["g3600/"])
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := (sunMask% ["g3600/"])
private noncomputable def m8 : Nat := certificateQuadGeo6R07PosYMask4
private noncomputable def m9 : Nat := certificateQuadGeo6R07PosYMask5
private noncomputable def m10 : Nat := certificateQuadGeo6R07PosYMask6
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := certificateQuadGeo6R07PosYMask7
private noncomputable def m13 : Nat := certificateQuadGeo6R07PosYMask8
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := certificateQuadGeo6R07PosYMask9
private noncomputable def m15c0 : Nat := certificateQuadGeo6R07PosYMask10
private noncomputable def m16 : Nat := certificateQuadGeo6R07PosYMask11
private noncomputable def m17 : Nat := certificateQuadGeo6R07PosYMask12
private noncomputable def m18 : Nat := certificateQuadGeo6R07PosYMask13
private noncomputable def m19 : Nat := certificateQuadGeo6R07PosYMask14
private noncomputable def m20 : Nat := certificateQuadGeo6R07PosYMask15
private noncomputable def m21 : Nat := certificateQuadGeo6R07PosYMask16
private noncomputable def m21c0 : Nat := certificateQuadGeo6R07PosYMask17
private noncomputable def m22 : Nat := certificateQuadGeo6R07PosYMask18
private noncomputable def m23 : Nat := certificateQuadGeo6R07PosYMask19
private noncomputable def m24 : Nat := certificateQuadGeo6R07PosYMask20
private noncomputable def m25 : Nat := certificateQuadGeo6R07PosYMask21
private noncomputable def m26 : Nat := certificateQuadGeo6R07PosYMask22
private noncomputable def m27 : Nat := certificateQuadGeo6R07PosYMask23
private noncomputable def m28 : Nat := certificateQuadGeo6R07PosYMask24
private noncomputable def m29 : Nat := certificateQuadGeo6R07PosYMask25
private noncomputable def m30 : Nat := certificateQuadGeo6R07PosYMask26
private noncomputable def m31 : Nat := certificateQuadGeo6R07PosYMask27
private noncomputable def m32 : Nat := certificateQuadGeo6R07PosYMask28
private noncomputable def m33 : Nat := certificateQuadGeo6R07PosYMask29
private noncomputable def m34 : Nat := certificateQuadGeo6R07PosYMask30
private noncomputable def m35 : Nat := certificateQuadGeo6R07PosYMask31
private noncomputable def m36 : Nat := certificateQuadGeo6R07PosYMask32
private noncomputable def m36c0 : Nat := certificateQuadGeo6R07PosYMask33
private noncomputable def m37 : Nat := certificateQuadGeo6R07PosYMask34
private noncomputable def m38 : Nat := certificateQuadGeo6R07PosYMask35
private noncomputable def m39 : Nat := certificateQuadGeo6R07PosYMask36
private noncomputable def m40 : Nat := certificateQuadGeo6R07PosYMask37
private noncomputable def m41 : Nat := certificateQuadGeo6R07PosYMask38
private noncomputable def m42 : Nat := certificateQuadGeo6R07PosYMask39
private noncomputable def m43 : Nat := certificateQuadGeo6R07PosYMask40
private noncomputable def m44 : Nat := certificateQuadGeo6R07PosYMask41
private noncomputable def m45 : Nat := certificateQuadGeo6R07PosYMask42
private noncomputable def m46 : Nat := certificateQuadGeo6R07PosYMask43
private noncomputable def m47 : Nat := certificateQuadGeo6R07PosYMask44
private noncomputable def m48 : Nat := certificateQuadGeo6R07PosYMask45
private noncomputable def m49 : Nat := certificateQuadGeo6R07PosYMask46
private noncomputable def m50 : Nat := certificateQuadGeo6R07PosYMask47
private noncomputable def m51 : Nat := certificateQuadGeo6R07PosYMask48
private noncomputable def m52 : Nat := certificateQuadGeo6R07PosYMask49
private noncomputable def m53 : Nat := certificateQuadGeo6R07PosYMask50
private noncomputable def m54 : Nat := certificateQuadGeo6R07PosYMask51
private noncomputable def m55 : Nat := certificateQuadGeo6R07PosYMask52
private noncomputable def m56 : Nat := certificateQuadGeo6R07PosYMask53

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7, 82025, 75429, 50197, 9099, 90930, 54834, 40807, 40301, 91476, 85351, 52935, 89201, 54564,
    9364, 203528, 40857, 232516, 91435, 232001, 224837, 99636, 85521, 63331, 214892, 219485,
    37254, 63299, 38310, 375, 23093, 170013, 282388, 86797, 173116, 250774, 120082, 164412,
    241997, 146369, 267312, 145375, 50241, 624, 621, 214845, 80454, 321815, 134857, 63536, 55331,
    155486, 196361, 117815, 99604, 144703, 224954, 76145, 111912, 219667, 50415, 243039, 184653,
    247022, 64020, 99698, 55659, 55765, 83371, 144452, 111504, 64413, 35387, 120193, 146754,
    120380, 249271, 240809, 170129, 302542, 127684, 215162, 112106, 236606, 276318, 86962, 134885,
    10148, 135059, 23256, 219594, 102535, 219638, 81067, 52962, 104925, 80407, 32166, 23832,
    10166, 219706, 120423, 87097, 234894, 146818, 136198, 170506, 109740, 34334, 260734, 55742,
    171004, 55787, 221778, 265800, 104442, 101101, 23350, 112066, 1615, 160499, 127560, 120733,
    10546, 136960, 127409, 64198, 91652, 56199, 1417, 219569, 222209, 129556, 104526, 51143,
    113800, 160553, 155789, 98770, 33893, 93518, 219983, 165240, 266046, 11562, 132208, 303406,
    57741, 143132, 215321, 103837, 2009, 91967, 120840, 190120, 155199, 134974, 85947, 57810,
    65445, 152113, 87189, 51720, 165152, 219945, 89939, 209989, 41503, 176381, 104825, 207062,
    2299, 235038, 170561, 65275, 56260, 23637, 31707, 249466, 234901, 41636, 2528, 145914, 91979,
    236747, 65854, 220060, 56862, 85930, 28968, 181438, 219804, 163497, 161641, 92814, 93647,
    159369, 119072, 65095, 161585, 160608, 266936, 188868, 155674, 215285, 219999, 152891, 243283,
    262137, 24395, 92729, 144246, 67616, 163475, 103542, 30407, 13064, 219814, 147598, 31780,
    242140, 232999, 191379, 14495, 15385, 267577, 43822, 333735, 32356, 267493, 13444, 90177,
    232897, 207465, 54121, 49698, 93911, 90276, 119240, 166860, 235826, 138937, 111688, 58550,
    4662, 175612, 43638, 156608, 42884, 24807, 316792, 35017, 81023, 112918, 92468, 24146, 24329,
    161064, 256241, 235990, 267347, 12298, 25288, 122022, 183888, 135010, 136733, 203690, 66090,
    137843, 267566, 152066, 2736, 66752, 267386, 185681, 155113, 2768, 14547, 247222, 93126,
    190293, 93768, 51992, 58320, 113875, 112714, 93178, 87266, 119191, 85671, 58440, 138619,
    135050, 219827, 148034, 29155, 49644, 148090, 231819, 105514, 211883, 48802, 111284, 106347,
    156319, 195502, 309729, 24680, 39579, 225157, 4085, 224368, 14860, 128582, 153282, 153205,
    131227, 118392, 216087, 132508, 36442, 32473, 338088, 78623, 175810, 307512, 192034, 123141,
    230727, 170850, 101381, 28678, 14985, 248799, 105706, 195535, 238307, 290920, 91142, 224387,
    202269, 4255, 262274, 143431, 220381, 350764, 43029, 66445, 134330, 67508, 99068, 118156,
    58682, 57616, 99101, 121415, 105907, 147496, 200351, 238078, 105131, 284221, 105989, 58032,
    267648, 222359, 234920, 115084, 131396, 114461, 102717, 78280, 114466, 185974, 13309, 14352,
    106063, 3608, 260779, 227009, 267398, 352712, 92362, 93093, 58277, 13463, 324456, 58874,
    166310, 184250, 58891, 52617, 112726, 220188, 279761, 198278, 57463, 112748, 53161, 209139,
    58505, 206637, 48799, 2980, 78480, 29219, 138267, 289156, 128514, 177037, 302624, 220267,
    127671, 106553, 177054, 177070, 110272, 48850, 173931, 177124, 323629, 165813, 35024, 192064,
    98766, 43726, 90375, 3111, 15538, 128604, 209828, 102995, 162567, 207358, 186120, 220393,
    105895, 87723, 177840, 235173, 198355, 78919, 251873, 115908, 267759, 267769, 202758, 267789,
    202771]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [267795, 296491, 351588, 312697, 189244, 110471, 139348, 339851, 37766, 139485, 100133, 341917,
    118532, 189294, 69572, 276564, 211495, 49024, 244200, 267852, 267856, 267877, 201762, 306324,
    84473, 206489, 44147, 116319, 331976, 212147, 111403, 70048, 280027, 53575, 211154, 253816,
    273114, 273123, 240540, 207985, 16425, 204272, 216693, 70212, 149017, 309823, 267916, 267946,
    267967, 182150, 113200, 291332, 350100, 178325, 267972, 167398, 90656, 331005, 178366, 320769,
    332459, 300855, 167445, 241027, 209548, 81664, 332402, 167634, 79068, 212303, 44561, 211578,
    178513, 167712, 160015, 16955, 220594, 157205, 84578, 211594, 171944, 251253, 274569, 247826,
    123337, 241089, 358634, 298179, 299755, 268131, 275195, 59489, 268159, 342433, 268172, 140167,
    268213, 362148, 268252, 71378, 266491, 268282, 103679, 268323, 347269, 341547, 145413, 211228,
    45334, 6644, 268399, 193465, 360717, 17680, 276857, 328462, 59978, 193614, 268474, 270718,
    268495, 95607, 189509, 328887, 172070, 298376, 82913, 189528, 225812, 72063, 288055, 348769,
    132856, 95674, 335743, 179101, 217667, 91305, 268533, 355442, 45917, 79348, 95743, 99328,
    315655, 158044, 45948, 191466, 95823, 72445, 72475, 268684, 268697, 262608, 212811, 233866,
    29560, 194031, 198822, 161032, 273873, 72599, 32983, 195852, 233894, 183437, 268822, 124714,
    268837, 257799, 60413, 82972, 155161, 90804, 338833, 295841, 268892, 79533, 184049, 60492,
    152530, 150471, 268954, 60519, 72767, 268969, 245499, 234051, 286107, 7856, 310152, 308084,
    269055, 230288, 228845, 269062, 302171, 269094, 146566, 18879, 245563, 349864, 198916, 96451,
    269130, 269145, 304545, 274687, 214327, 345252, 240941, 61062, 310180, 96489, 283784, 269220,
    240677, 282082, 130704, 194121, 179657, 310649, 298644, 242508, 200591, 19064, 202991, 363297,
    277300, 351703, 224667, 363323, 33088, 264433, 264450, 150647, 202996, 150673, 290546, 358587,
    223125, 265588, 54291, 357582, 325730, 292226, 218109, 292253, 19458, 125454, 363194, 19494,
    317009, 179833, 158652, 280940, 300538, 164166, 224714, 19704, 339985, 269237, 187596, 88075,
    79751, 90837, 338942, 269258, 311337, 52357, 141510, 37529, 269273, 50059, 272068, 26887,
    187691, 179971, 357118, 267293, 269338, 269349, 269379, 20019, 349812, 141695]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9058]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9058]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [9086, 90904, 129946, 219437, 127142, 50739, 31057, 37855, 9331, 9314, 257559, 80539, 127267,
    214701, 83316, 31109, 214856, 91504, 317394, 82051, 23105, 75713, 34747, 80260, 48284, 83241,
    10103, 131351, 270204, 31233, 154040, 235957, 338650, 91070, 163407, 214926, 85855, 98468,
    313806, 31604, 48337, 55435, 91870, 170206, 56020, 10958, 9416, 27616, 137273, 83481, 181347,
    326491, 35639, 120399, 38338, 75884, 10442, 144860, 164738, 38536, 182997, 75661, 80749, 1161,
    160534, 100868, 104507, 1304, 203231, 27873, 10017, 10469, 2149, 64500, 63847, 235951, 40348,
    932, 131601, 55028, 164699, 101439, 236609, 89357, 30333, 134108, 163318, 222527, 89534,
    160937, 89394, 23847, 100920, 41193, 80426, 23474, 55842, 55668, 28435, 114145, 164641,
    137606, 105088, 89648, 235974, 131746, 270280, 101559, 83501, 43124, 235505, 185527, 65945,
    56934, 191843, 272983, 130484, 170988, 266020, 152019, 56038, 89592, 2188, 111166, 52829,
    2223, 185864, 65126, 1763, 138007, 1786, 271294, 50340, 87168, 31727, 102879, 229988, 130477,
    152107, 120715, 200827, 235757, 170717, 51253, 243788, 88522, 106153, 103628, 98745, 166826,
    252936, 121722, 3961, 14942, 243830, 115511, 64697, 10838, 120616, 164719, 11477, 321794,
    65109, 89957, 65702, 3314, 56277, 221961, 219770, 133638, 247347, 42160, 252308, 76954, 28507,
    13050, 121034, 188967, 272853, 166177, 155911, 138057, 203762, 271168, 29134, 66836, 105319,
    223667, 251682, 105350, 128362, 43461, 14621, 102761, 39519, 211332, 260845, 33765, 223629,
    146003, 328077, 132464, 93228, 326530, 93981, 192004, 159608, 241374, 270208, 39628, 13783,
    207303, 28639, 170490, 248729, 14915, 30517, 200950, 13881, 93325, 288984, 12847, 270354,
    102568, 99081, 115620, 66461, 103023, 25057, 215102, 1508, 11136, 197001, 271162, 147049,
    238199, 24350, 147074, 185514, 234981, 11632, 2645, 166754, 137761, 211778, 181539, 128182,
    191880, 25518, 58738, 207408, 36224, 14295, 226860, 138470, 250949, 101658, 176537, 138068,
    67689, 183291, 13265, 181724, 66097, 137858, 200941, 238294, 128295, 145890, 51948, 36320,
    118227, 195451, 210638, 136751, 110110, 215814, 300644, 185772, 231790, 230092, 161707,
    250537, 297634, 128445, 138236, 106303, 91106, 43562, 253070, 42638, 114669, 13613, 198303,
    38893, 131549, 111309, 106402, 66175, 170467, 231824, 118943, 115394, 80976, 67200, 123161,
    81517, 93287, 220329, 84367, 41946, 14965, 270166, 111630, 77751, 224473, 36485, 39733, 14087,
    128608, 113021, 106836, 271235, 192227, 68909, 356757, 107060, 156939, 107075, 271366, 198376,
    357332, 340261, 190444, 237379, 250385, 44002, 32733, 189309, 116101, 207847, 322121, 285642,
    278753, 339234, 271443, 178161, 214479, 54696, 211173, 359032, 259264, 297939, 280102, 320193,
    5587, 357543, 87895, 298008, 273269, 227582, 333857, 334815, 355724, 247738, 79049, 81682,
    110674, 116838, 341502, 244547, 182195, 348331, 157152, 167740, 178600, 70600, 333051, 160053,
    328292, 298092, 178617, 320866, 103101, 317585, 317601, 5942, 244650, 312214, 228014, 94993,
    241585, 233524, 347441, 313972, 271539, 309930, 346872, 140136, 128749, 44855, 249807, 270575,
    360398, 249838, 190755, 283304, 271638, 268373, 281863, 271702, 157611, 324356, 59989, 29536,
    225313, 326727, 45749, 349550, 168077, 36750, 279000, 268514, 284289, 168251, 271829, 124316,
    326748, 261354, 84939, 18573, 72710, 294350, 268943, 271919, 268976, 228830, 179455, 310618,
    338340, 270816, 46342, 179479, 249929, 201309, 271968, 270837, 19133, 282128, 305583]
private theorem eq4c0 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 4, 1) (1, 0, 1) c4c0 =
  m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat :=
  [168633, 280805, 143754, 345288, 277337, 46668, 290001, 46685, 280892, 125390, 161213, 26826,
    265976, 91335, 272006, 252413, 169022, 189697, 274149, 248857, 141649, 26900, 73507, 20051]
private theorem eq4c450 : m4c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 4, 1) (1, 0, 1)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 4, 1) (1, 0, 1) (c4c0 ++
  c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat := [9058]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9058]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [9058]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 52518, 75394, 9110, 48203, 22527, 248672, 175, 40919, 242787, 257, 127112, 40328, 30041,
    164395, 85298, 34211, 76196, 242982, 53927, 163282, 240, 10895, 33734, 41074, 243104, 111534,
    164434, 219513, 55204, 38203, 50901, 188627, 1193, 27643, 50236, 37589, 76408, 100911, 52542,
    63360, 55012, 219626, 315090, 190033, 10560, 155070, 120367, 215215, 83152, 52556, 35613,
    1280, 10682, 332942, 87137, 109922, 286888, 27676, 28017, 104768, 23650, 63943, 28155, 98576,
    23382, 247045, 55884, 30057, 76653, 10670, 183020, 127483, 161270, 137655, 155639, 114366,
    81132, 54645, 1798, 25241, 173208, 80702, 56520, 186036, 222589, 67860, 257618, 206460,
    295001, 115484, 63346, 1639, 31295, 160491, 136672, 48461, 37614, 23673, 136917, 24307,
    215259, 102798, 34958, 282964, 251148, 176493, 197937, 65868, 3476, 154296, 25272, 215697,
    30245, 272348, 166199, 58271, 177325, 240405, 93140, 203257, 102476, 197903, 67884, 32441,
    175766, 84273, 114619, 224984, 320573, 112787, 156257, 207500, 66969, 87591, 144574, 272480,
    122670, 192371, 123291, 13995, 14072, 100015, 103635, 15576, 115000, 67593, 207772, 15940,
    279977, 171778, 207862, 257956, 192788, 70143, 220437, 167489, 244543, 116851, 44553, 178432,
    298062, 233443, 52291, 295571, 299815, 6937, 87974, 18092, 39883, 141088, 18860, 326157,
    234119, 19205, 282182, 282192, 150638, 96685, 285073, 324605, 150770, 8574, 222109, 315841,
    174857, 361503]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [75385, 26, 52518, 9110, 90904, 75394, 127019, 22527, 102354, 48203, 175, 129403, 75849, 91450,
    37855, 27931, 9331, 242787, 50901, 219437, 136145, 240, 85298, 317394, 111534, 52556, 35557,
    127267, 130021, 82051, 53927, 270114, 55204, 214926, 40328, 391, 34747, 104143, 154040,
    221465, 188627, 63346, 219513, 11009, 76497, 83481, 10755, 76384, 31604, 263240, 183020,
    51031, 215215, 31356, 75713, 172731, 55028, 37614, 10682, 120367, 219626, 55599, 100810,
    160937, 101439, 89394, 31302, 98576, 1161, 1263, 64500, 1193, 76653, 225914, 120242, 77166,
    104768, 80749, 75884, 23673, 10017, 23474, 55846, 164724, 37589, 28435, 38931, 54645, 87137,
    50999, 164699, 136672, 80426, 85893, 56038, 236609, 170380, 170389, 105088, 159024, 48495,
    164863, 114366, 11521, 81132, 3314, 118033, 326507, 173208, 164968, 272348, 223667, 186036,
    4501, 136751, 240405, 67720, 127872, 207500, 111309, 66969, 295001, 293989, 87591, 144574,
    270208, 32491, 39628, 215599, 123161, 220329, 143411, 156459, 115484, 99025, 261432, 99081,
    66461, 103023, 163668, 170988, 89534, 23650, 28155, 215149, 48457, 32186, 100868, 30057,
    76268, 164641, 10093, 89618, 35719, 215244, 159404, 1763, 271162, 170547, 117970, 332942,
    50340, 1798, 288957, 166095, 171157, 133638, 270280, 83501, 42117, 43124, 120821, 286888,
    197937, 235505, 11734, 170717, 220070, 65979, 30245, 56520, 24030, 189110, 222555, 235083,
    118227, 177325, 93140, 300652, 311076, 13613, 110229, 14796, 313060, 132127, 66175, 88575,
    238143, 241374, 219894, 170465, 41912, 12735, 176654, 279843, 81457, 13753, 231824, 42834,
    183663, 173597, 243398, 248729, 51626, 225934, 30517, 143264, 247632, 78682, 192371, 222068,
    112946, 123291, 115511, 211426, 165897, 13995, 224473, 247663, 127966, 103635, 115620, 159657,
    67593, 25057, 272969, 77925, 271339, 285463, 323432, 69452, 207768, 207777, 198376, 237379,
    190461, 287415, 32733, 338188, 70143, 359032, 26059, 220437, 216682, 259288, 320193, 334642,
    272601, 203477, 270409, 94590, 355724, 82791, 107562, 79049, 247758, 281510, 149248, 182195,
    298062, 272656, 167742, 149380, 333051, 272686, 329414, 317585, 233441, 52291, 45749, 18092,
    232274, 356203, 72245, 140709, 168251, 124321, 168301, 305112, 39883, 204786, 124496, 248229,
    141088, 18860, 326157, 179479, 245593, 179582, 204910, 282101, 294401, 182588, 320475, 150770,
    318510, 8574, 265976, 222109, 73237, 245771, 150839, 224725, 283980, 361503]
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [9086, 257015, 60, 30935, 30959, 27486, 127, 9198, 50841, 103804, 164319, 50695, 248679, 27680,
    30041, 86262, 31087, 41299, 153139, 225668, 10103, 214868, 29870, 63618, 315090, 119577,
    290772, 53973, 9503, 91535, 55993, 231726, 63420, 30133, 243071, 153582, 64521, 1304, 219548,
    326491, 185864, 25257, 265369, 110048, 209356, 66270, 28017, 111536, 22548, 27616, 63877,
    91911, 266020, 188689, 64354, 118901, 83388, 190033, 321794, 31899, 262317, 260805, 92224,
    104027, 13414, 92370, 195451, 226427, 58809, 115360, 294867, 105620, 290424, 138349, 304049,
    44313, 311854, 153072, 290019, 330779, 150789, 224699, 195896, 179845]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9058]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [9086, 30935, 33562, 129946, 127, 40919, 34211, 30041, 48284, 131351, 163407, 83241, 196946,
    63618, 153139, 214701, 38338, 9503, 243071, 120399, 27643, 91535, 247045, 28094, 182997,
    257559, 52542, 10103, 64697, 818, 315090, 326491, 80539, 28017, 85855, 153580, 164738, 1304,
    190033, 265744, 40348, 25241, 76341, 55668, 63847, 24307, 185864, 102798, 117924, 109922,
    31727, 163318, 173394, 229988, 28507, 31899, 65945, 106073, 58271, 357026, 243391, 106153,
    287287, 159608, 3067, 118133, 294867, 105620, 32566, 53257, 15576, 115000, 131879, 209392,
    107091, 357332, 15940, 167489, 178432, 293741, 320866, 216988, 248074, 299446, 269191, 8557,
    224699]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [30935, 33562, 30959, 164319, 127, 127166, 50695, 30041, 210843, 83241, 80539, 63420, 229979,
    196946, 153139, 28017, 63618, 111994, 219548, 27643, 9547, 22548, 85855, 247045, 290772,
    214701, 160589, 155465, 241168, 818, 315090, 52542, 9503, 63877, 243071, 153580, 112085,
    53036, 76140, 203650, 173394, 25241, 25257, 265369, 110048, 209356, 53257, 37477, 1117, 76753,
    1002, 31295, 160491, 54535, 34270, 76341, 202455, 63827, 118901, 65028, 24307, 283015, 282964,
    102879, 215687, 31899, 262317, 92193, 215697, 260805, 106073, 58271, 200270, 92370, 357026,
    226427, 4548, 243391, 13617, 287287, 14825, 219872, 42755, 3067, 118133, 294867, 105620,
    78601, 34030, 32566, 68355, 133835, 15576, 247238, 107091, 178432, 107633, 331860, 81771,
    311854, 216988, 298428, 339925, 275492, 248074, 299446, 271948, 96248, 269191, 330779, 224699,
    179845, 53781]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9058]
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [22271, 90904, 27506, 248672, 54818, 40807, 40833, 85298, 54873, 27555, 232001, 22685, 179,
    9204, 127084, 214856, 119922, 100725, 31052, 30999, 40919, 136150, 54947, 52956, 31023,
    242803, 127142, 221, 130260, 80537, 82051, 111536, 258499, 22658, 23101, 23204, 9416, 85521,
    225681, 89242, 91504, 9665, 31233, 102382, 197579, 63477, 307421, 104212, 214926, 260697,
    134075, 63860, 27801, 163282, 41038, 85331, 164339, 31260, 314609, 9599, 143055, 134857,
    55113, 262245, 127217, 9972, 321815, 127334, 35289, 164755, 104925, 101079, 247053, 10630,
    50330, 129451, 10560, 120177, 184885, 127604, 317421, 55391, 236698, 83450, 219671, 243039,
    214242, 263241, 120367, 29969, 89389, 91816, 31649, 185215, 91894, 50954, 134155, 88927,
    243011, 144860, 163079, 265744, 181340, 64587, 131626, 23439, 55558, 130302, 83331, 173188,
    55676, 63828, 99954, 28078, 214368, 127483, 38707, 120586, 10017, 10442, 30180, 164725, 10228,
    262535, 86941, 276314, 34312, 31295, 80739, 23233, 222209, 109716, 219594, 1073, 266923,
    240219, 41299, 54543, 105076, 98516, 55742, 76355, 23256, 160534, 143111, 104568, 91751,
    112249, 99698, 64630, 170506, 1639, 10838, 109740, 76264, 51692, 164656, 41242, 231683, 64198,
    137352, 65868, 42309, 51876, 258630, 121236, 156049, 152746, 162390, 262137, 137434, 243310,
    127749, 12315, 270284, 65776, 101574, 162515, 251725, 221561, 120827, 53344, 51247, 31888,
    144945, 243337, 262168, 188788, 232791, 243477, 76973, 131177, 130484, 51860, 128154, 38658,
    272356, 185326, 205666, 38686, 303844, 42375, 38020, 92263, 341793, 136955, 57933, 175724,
    48713, 58719, 112536, 250307, 80716, 39023, 240392, 110025, 238080, 284420, 198278, 94203,
    67884, 58922, 132464, 129531, 112822, 191973, 12719, 66969, 216193, 41887, 253323, 191759,
    171526, 166632, 77828, 127950, 85722, 113025, 283165, 93486, 243240, 2223, 219982, 1758,
    209222, 160608, 206341, 215259, 236828, 118915, 23967, 226283, 156076, 102819, 235974, 235024,
    34958, 262266, 127626, 65330, 282964, 81210, 247097, 42104, 251148, 78120, 101036, 56816,
    42153, 81247, 220060, 48525, 90070, 262310, 120715, 103563, 77395, 170717, 272855, 87189,
    25309, 197764, 41729, 86403, 65522, 316379, 185585, 11902, 183548, 165534, 166288, 12045,
    138410, 105915, 238078, 81367, 135131, 105129, 15231, 159439, 135028, 258755, 185974, 200941,
    32392, 262556, 297634, 146003, 41817, 41834, 159520, 243653, 68031, 66957, 84273, 224988,
    122361, 24637, 253070, 105514, 284433, 2975, 42654, 131549, 4046, 39606, 137890, 293989,
    122634, 315163, 326558, 138760, 122765, 12855, 263456, 59061, 68334, 32566, 251154, 14072,
    185415, 251183, 284641, 112497, 159378, 137633, 34538, 90970, 251119, 137655, 185864, 98770,
    89957, 102798, 65142, 271162, 147049, 117915, 119097, 109922, 188754, 170670, 120664, 131924,
    65918, 173411, 304932, 236877, 38006, 203328, 231456, 138426, 57261, 66676, 101658, 25602,
    13309, 138094, 106059, 102744, 58403, 266819, 276496, 211332, 128414, 262699, 249357, 53165,
    148034, 37728, 4641, 111688, 106320, 2940, 225789, 263393, 243666, 177037, 114741, 147691,
    177054, 13728, 43638, 188737, 93263, 12784, 156626, 84310, 51626, 14915, 14942, 183671, 39095,
    77679, 89087, 173601, 13918, 270166, 14989, 105685, 190166, 165872, 66369, 192064, 68861,
    161847, 84006, 14058, 159308, 59075, 118456, 4301, 224486, 207361, 115000, 14140, 164795,
    196250, 238170, 197001, 82553, 206422, 224854, 51480, 105949, 234920, 250951, 122123, 67674,
    131402]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [247526, 305295, 257869, 35403, 154180, 154206, 58874, 43562, 154365, 171473, 78499, 153939,
    122604, 177642, 85706, 201576, 84351, 77708, 89858, 35017, 114868, 163688, 90479, 139041,
    251863, 159802, 192521, 262355, 106929, 160789, 111720, 258217, 163711, 115802, 192587,
    253556, 276564, 154551, 357948, 222780, 300715, 256435, 278052, 148648, 332343, 249659,
    266323, 276636, 184754, 307739, 210786, 192800, 70040, 216583, 5282, 116425, 331833, 244373,
    70143, 346557, 359032, 167235, 313903, 304104, 207983, 276668, 261013, 110570, 5486, 356646,
    276672, 227442, 319384, 201814, 233380, 16572, 167740, 332027, 139848, 44608, 171944, 26199,
    272686, 116965, 70654, 274800, 44706, 178617, 332635, 32828, 272406, 254045, 244650, 331058,
    167832, 217011, 26253, 217058, 345663, 212387, 289336, 336555, 184020, 190682, 320906, 351871,
    103168, 313959, 26295, 29488, 17467, 233642, 193433, 276757, 36727, 212534, 45357, 261062,
    95501, 6705, 302737, 306590, 360717, 276837, 276857, 45486, 87974, 167859, 157661, 276922,
    276938, 132814, 276949, 326087, 146202, 259577, 355536, 299921, 124033, 276975, 193742, 7235,
    352380, 346948, 276992, 168000, 82909, 162174, 272716, 277017, 157877, 153396, 302850, 277039,
    302126, 99325, 150206, 298484, 327329, 150218, 272565, 360308, 95696, 124316, 275506, 158044,
    45923, 132985, 357464, 348070, 290331, 251644, 251396, 194003, 29560, 245317, 124668, 194044,
    316722, 187446, 340589, 187477, 361783, 198866, 252034, 204828, 338833, 295841, 190942, 96220,
    79551, 179392, 153070, 277219, 61186, 346622, 288226, 277290, 168640, 96685, 234215, 158453,
    277337, 202355, 310252, 277356, 96850, 324605, 145695, 239497, 146313, 19492, 280911, 158652,
    8756, 125605, 272006, 182648, 85048, 275574, 169022, 189680, 141510, 143781, 277417, 169097,
    266796, 125708, 277443, 183733, 350315, 158711, 40618, 280962, 277503, 277507, 276200, 97184,
    20143, 47208, 180074, 125940, 182676, 185037, 235587, 33196, 349725, 218530, 218557, 355345,
    20204, 331780, 8929, 136442, 33264, 73761, 277589, 143813, 317956, 62011, 62018, 277674,
    218626, 199236, 274860, 320075, 352638, 62166, 110759, 276063, 189794, 293515, 307016, 234418,
    260317, 108052, 188099, 250095, 246244, 269661, 327022, 133258, 288722, 242577, 194708,
    201455, 262523, 344945, 272220, 277728, 260519, 180730, 231643, 129177, 275022, 197230,
    307192, 342951, 130940, 319828, 180882, 21588, 196935, 363338, 225830, 331176, 334219, 237152,
    133440, 316077, 277776, 277807, 278562, 248557, 277824, 310452, 277859, 80075, 142629, 40691,
    208967, 117594, 75054, 169757, 341858, 75076, 200057, 75098, 319936, 272444, 248619, 269882,
    126795, 221336, 129299, 188483, 269893, 188512, 246837, 277983, 136112, 98294, 184570, 321966,
    234813, 175357, 195234, 30925, 103758, 109486, 133601, 209053]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [26, 50197, 9086, 37301, 27481, 37278, 48249, 34211, 127029, 246940, 31109, 129946, 257559,
    91433, 9314, 214701, 53932, 48284, 75661, 52935, 27676, 206050, 383, 50739, 91496, 52528,
    100652, 55024, 50236, 236154, 313806, 164412, 230634, 83241, 9892, 10103, 164395, 175635,
    120019, 230823, 89394, 154040, 85855, 98468, 10541, 164641, 41136, 282388, 170090, 173131,
    129976, 224057, 184143, 55842, 102535, 64618, 41168, 235640, 34856, 164593, 86972, 38183,
    111982, 136917, 1611, 112106, 41356, 146754, 48461, 55765, 120193, 182997, 10148, 75884,
    56199, 203231, 219706, 113800, 48377, 164738, 91781, 35639, 253357, 56109, 64697, 38507, 1443,
    30165, 56020, 63821, 63847, 185881, 56277, 185514, 31727, 39288, 92240, 136709, 252849, 58440,
    260835, 101797, 42540, 87325, 261305, 238229, 137885, 181862, 115620, 293223, 91660, 127396,
    27873, 100920, 80793, 1262, 202454, 161270, 52829, 119072, 147231, 184903, 221961, 102617,
    100598, 83501, 1998, 88904, 43126, 146452, 290402, 85930, 271311, 65902, 12349, 13050, 200827,
    93633, 155911, 184234, 173487, 247154, 109816, 11971, 240874, 66046, 101770, 54131, 224354,
    49698, 128445, 66918, 58490, 297739, 207485, 202694, 3961, 112807, 211883, 266970, 192206,
    136286, 13650, 166929, 256355, 13783, 278003, 311089, 89033, 248729, 24771, 41946, 41952,
    156670, 305921, 115511, 36485, 24951, 102568, 14107, 106836, 163664, 106861, 57616, 170988,
    215149, 51143, 41193, 76428, 23474, 81067, 24307, 155779, 89592, 89929, 93518, 41503, 287336,
    105004, 197288, 51386, 76903, 121265, 120798, 83658, 102879, 25239, 164975, 185922, 224400,
    130461, 40357, 65945, 166764, 51253, 275287, 101170, 121499, 81313, 121111, 28303, 183647,
    102685, 161707, 177511, 326530, 121722, 43585, 278041, 4725, 118315, 274892, 111301, 29217,
    43630, 138973, 106516, 118375, 106553, 156359, 211378, 170490, 123161, 81517, 24795, 339793,
    220329, 270341, 176677, 165848, 80993, 122670, 25846, 78781, 209828, 100015, 201498, 30298,
    67516, 207358, 210779, 306381, 350072, 214479, 54696, 171847, 182023, 325985, 216656, 167311,
    5587, 330295, 273449, 162085, 198769, 328292, 320866, 103101, 317585, 273465, 79149, 99253,
    333514, 117048, 94897, 328061, 149757, 220653, 6597, 268373, 272421, 59989, 54269, 354934,
    130646, 30638, 280469, 278207, 273637, 233807, 150008, 259709, 193783, 357565, 340734, 322466,
    284289, 242475, 85783, 268684, 298560, 7802, 212842, 254578, 49169, 277300, 125257, 358587,
    290001, 46685, 280892, 46834, 222109, 239568, 206275, 218234, 174871, 172384, 336344, 332239,
    272089, 269379, 73535, 88192, 261687, 176189, 332803, 302443, 308517, 126562, 135957, 231974,
    342034, 240990, 266659, 219143, 278409, 278422, 322788, 328999, 195004, 196151, 321951,
    113629, 278437, 294731, 98115, 201283, 131007, 278470, 274474, 274490, 353906, 188567, 355970,
    117756, 109502, 363345]
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [7, 40857, 219439, 54834, 127128, 90930, 40301, 219449, 232516, 214870, 91476, 22794, 146369,
    99542, 83316, 241997, 89201, 38338, 224837, 27643, 120082, 52761, 275232, 76196, 219485, 9501,
    32166, 1161, 28017, 101412, 101439, 55787, 249236, 175462, 219638, 294842, 932, 89712, 112787,
    101101, 37614, 104423, 64028, 164719, 87097, 55884, 52962, 76652, 23410, 120175, 105088,
    37348, 247257, 147008, 176493, 42638, 114669, 266836, 39579, 106567, 103023, 28726, 56124,
    23350, 28402, 1427, 266020, 236606, 165152, 1763, 237940, 207062, 1786, 54645, 87146, 82273,
    303406, 235990, 92729, 147252, 145914, 134974, 303289, 76954, 39223, 3476, 30407, 2081,
    153270, 13463, 203163, 223629, 52022, 41802, 3882, 57483, 106303, 112849, 66175, 289156,
    290951, 127671, 128582, 165813, 93325, 106610, 270354, 195535, 68355, 84395, 101828, 77803,
    99081, 15576, 66461, 25057, 99101, 119352, 107285, 107370, 212237, 171895, 299621, 44628,
    251253, 259354, 247850, 5942, 280325, 204616, 71638, 193614, 301043, 326070, 144769, 281893,
    161488, 280575, 221710, 60094, 187312, 205960, 316577, 256775, 355196, 52357, 322614, 37529,
    278957, 141681]
private theorem eq17 : m16 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [88353, 126977, 164241, 219449, 9439, 219439, 75814, 54834, 40818, 127129, 219485, 80272,
    214870, 22424, 91401, 40857, 49504, 439, 83316, 297198, 163388, 55184, 27788, 99542, 83150,
    118881, 38338, 104466, 22794, 161559, 9501, 226016, 111864, 265800, 34523, 28163, 23561,
    297367, 101412, 82351, 11035, 120517, 225705, 172720, 200188, 175462, 170375, 64712, 177373,
    275274, 1650, 48389, 101101, 155458, 91679, 249236, 64028, 32186, 55657, 53035, 23905, 52962,
    49553, 89712, 1763, 114233, 209152, 56796, 130363, 127651, 28307, 42638, 224900, 136780,
    103023, 56124, 51106, 120432, 23350, 104458, 76038, 120423, 127454, 112066, 266020, 1095,
    64173, 104414, 76652, 1535, 105088, 82520, 161585, 112327, 114364, 2272, 272831, 232607,
    266046, 87146, 82273, 77418, 252743, 206609, 210040, 275350, 191344, 13463, 135259, 191944,
    201391, 3882, 202542, 78461, 112849, 66175, 128582, 207303, 276425, 114939, 110330, 101828,
    281492, 77803, 154430, 66461, 24222, 25057, 261007, 315262, 119352, 69990, 300797, 304159,
    171895, 192959, 299621, 160053, 278191, 101987, 204583, 71638, 330652, 144769, 261102, 161472,
    206850, 273721, 36750, 348769, 27097, 129834, 80027, 255627, 213544, 278640, 102505]
private theorem eq18 : m16 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [235623, 48237, 40818, 40301, 83150, 91401, 127129, 22424, 22794, 225995, 163388, 343, 27788,
    158884, 170052, 22452, 63889, 118883, 29880, 54928, 55023, 101412, 22646, 170105, 275232,
    206994, 1124, 55885, 34523, 9439, 275274, 111864, 82351, 52785, 34779, 297367, 48389, 101101,
    155458, 86955, 50305, 80272, 63251, 172720, 55787, 64173, 170375, 41249, 28163, 11035, 120380,
    25206, 340120, 103761, 127348, 23673, 1427, 98598, 76349, 202557, 53035, 23408, 104598,
    209152, 185233, 98563, 120762, 176771, 102880, 303287, 243316, 3476, 2710, 12386, 35971,
    102658, 41802, 202542, 110218, 112787, 290951, 265421, 106501, 281492, 28726, 260711, 1650,
    76596, 51106, 34270, 127409, 120432, 37614, 28402, 101119, 40457, 104458, 76038, 104423,
    10463, 32186, 1095, 91931, 23905, 76822, 76652, 35883, 82520, 164862, 272831, 232607, 102592,
    271125, 82402, 230695, 153270, 258905, 11784, 11812, 296733, 101053, 127825, 121994, 275350,
    249480, 135259, 119191, 68593, 201391, 121705, 57483, 25701, 3910, 173566, 24657, 23801,
    25771, 106567, 122565, 92416, 93325, 106610, 25873, 106694, 114939, 93376, 101828, 12887,
    93438, 136780, 15576, 118156, 24222, 12958, 165970, 261007, 315262, 312084, 279363, 119352,
    302250, 184377, 300797, 253825, 16374, 107370, 304159, 192959, 107511, 261333, 204583, 71638,
    149870, 193658, 330652, 7086, 161472, 206850, 36750, 217973, 162244, 150819, 329604, 288386,
    133085, 276026, 347608, 27097, 47551, 129834, 74699, 111445, 255627, 357803, 279251, 352059,
    278640, 176200, 37150, 275686]
private theorem eq19 : m16 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [7, 230802, 54834, 127129, 90930, 40818, 158884, 242787, 80272, 27643, 219485, 9439, 146369,
    22527, 83316, 225995, 76196, 224837, 805, 54928, 9547, 52761, 54014, 48321, 131682, 55204,
    48389, 222184, 28017, 101439, 164719, 134887, 28163, 11035, 226155, 127968, 55787, 120380,
    247345, 118133, 127348, 37614, 131768, 202557, 55830, 55884, 53035, 23408, 932, 279728, 89613,
    37348, 104606, 147008, 185233, 120762, 11693, 2710, 24451, 249480, 202542, 265421, 93266,
    224900, 76596, 34270, 127409, 40457, 249236, 104423, 219626, 1161, 10463, 64500, 120175,
    165152, 35883, 82520, 81097, 54645, 41609, 165310, 82273, 271125, 176493, 153270, 152107,
    258905, 203163, 68593, 41802, 106303, 25701, 3910, 43572, 173566, 66175, 144758, 289156,
    290951, 106501, 127671, 106567, 115394, 165813, 123141, 14955, 225934, 156491, 78692, 114937,
    93376, 253378, 297524, 136780, 99081, 15576, 66461, 99101, 5194, 261007, 312084, 192848,
    253825, 16374, 212237, 139684, 304159, 334288, 251253, 259354, 356900, 5942, 280325, 309979,
    326070, 281893, 161488, 206850, 280575, 221710, 7522, 187312, 284740, 162244, 96871, 218109,
    150770, 303540, 150819, 190971, 218222, 347608, 333470]
private theorem eq20 : m16 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21c0 : List Nat :=
  [9086, 37301, 27481, 80272, 127129, 219449, 29880, 91371, 91401, 22424, 27788, 246940, 100656,
    91420, 40818, 257559, 49504, 9439, 9314, 163388, 172720, 48237, 158884, 54901, 52935, 103761,
    38338, 63251, 9480, 201528, 55023, 27676, 246926, 103434, 22794, 144818, 383, 118881, 9684,
    83150, 53932, 31421, 297198, 256230, 31126, 206050, 127206, 184820, 154040, 155203, 48303,
    136630, 89402, 129919, 226016, 63889, 230634, 88406, 297367, 203231, 155458, 98468, 120065,
    235640, 214989, 10103, 275274, 55842, 275232, 63653, 104466, 52785, 161559, 111864, 56109,
    219706, 34523, 320517, 127409, 101119, 76038, 82351, 164593, 86972, 28163, 11035, 127396,
    1124, 51106, 101101, 55757, 1427, 64173, 55885, 170375, 249262, 183184, 41356, 28094, 38183,
    10389, 101412, 48389, 98598, 32186, 109755, 64250, 182997, 129502, 64618, 215129, 342882,
    25206, 170105, 1650, 76596, 27873, 1611, 236618, 53035, 23905, 86955, 261259, 55372, 154015,
    303287, 121348, 39288, 127651, 130509, 220188, 119190, 128582, 260707, 75884, 56124, 64697,
    120432, 104458, 175462, 1170, 1095, 55657, 55765, 164738, 1535, 345730, 31476, 31391, 164898,
    272831, 209152, 258106, 12248, 252990, 102617, 98563, 31727, 176771, 290402, 336453, 24421,
    184234, 296733, 275350, 57199, 58728, 66625, 192132, 251059, 247191, 231485, 28307, 42540,
    202542, 243906, 177373, 13650, 171498, 253357, 240270, 105817, 115562, 101828, 136780, 211855,
    24281, 34856, 37614, 51143, 1443, 76428, 112066, 202454, 112106, 160959, 173339, 321794,
    51386, 114364, 102592, 159176, 87146, 131159, 41609, 170618, 120762, 12298, 226349, 88904,
    11632, 82615, 155083, 185550, 166764, 236297, 137789, 11784, 33938, 127825, 121994, 252849,
    66046, 191880, 100046, 267648, 34995, 128286, 12630, 137862, 224364, 67848, 115276, 201391,
    58490, 326530, 2916, 25701, 57499, 68647, 3961, 253072, 112807, 24657, 225054, 265421, 303411,
    114778, 278003, 68256, 123161, 41946, 156670, 114907, 106751, 114939, 281492, 12887, 154430,
    24951, 12900, 102568, 24222, 25057, 28726, 10148, 41105, 28402, 30165, 202557, 2149, 91931,
    161270, 35883, 82520, 11477, 164862, 112327, 2272, 315112, 155674, 232607, 80841, 266046,
    165310, 153324, 271125, 2529, 82402, 145914, 102880, 12349, 28978, 2645, 159117, 286848,
    93633, 51253, 232171, 121960, 278841, 101053, 92240, 92851, 215741, 147821, 15212, 25475,
    57216, 192268, 136735, 144716, 101631, 14345, 234950, 135259, 147629, 121705, 155344, 121714,
    192206, 136286, 43585, 278041, 4725, 111309, 112849, 215910, 89820, 128571, 106516, 118383,
    156359, 13783, 249123, 165034, 146038, 240857, 24771, 24795, 93325, 106610, 106694, 115511,
    110330, 90411, 25941, 77803, 84030, 121880, 165939, 67516, 186120, 93469, 57616, 68972,
    154471, 296914, 273043, 156853, 100102, 69189, 184954, 183364, 184743, 213851, 261007, 315262,
    279363, 119352, 69990, 184377, 300797, 253825, 355506, 273155, 107370, 310550, 192912, 325985,
    216656, 304159, 157099, 70241, 192945, 5587, 160024, 318785, 162922, 333421, 198769, 103101,
    273465, 329091, 99253, 160101, 242423, 284228, 193252, 340527, 32921, 212457, 309912, 328061,
    268373, 261333, 71638, 95555, 295602, 329063, 193658, 54269, 330652, 354934, 7086, 208635,
    315574, 280469, 301124, 36750, 305131, 268684, 245293, 7744, 270800, 214256, 262488, 196338,
    278241, 298673, 332509, 46499, 162244, 264373, 348859, 49169, 339501, 125245, 280892, 363120,
    232472, 19396, 46842, 53772, 267160, 206273, 46971, 133085, 19919, 255087]
private theorem eq21c0 : m15 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1)
  c21c0 = m21c0 := by decide +kernel
private noncomputable def c21c450 : List Nat :=
  [278954, 189740, 33153, 135832, 224912, 305721, 34092, 237238, 293797, 146357, 199308, 351999,
    338517, 27097, 209952, 27139, 224760, 203117, 97928, 129834, 52685, 266645, 325264, 362537,
    199729, 126631, 255625, 213544, 231974, 357803, 265000, 337627, 278640, 276112, 75003, 50593,
    188464, 277930, 133535, 131005, 275686, 310759, 102505]
private theorem eq21c450 : m21c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0,
  1) c21c450 = m21 := by decide +kernel
private theorem eq21 : m15 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 4, -3) (1, 0, 1)
  (c21c0 ++ c21c450) = m21 := (fastChain eq21c0 eq21c450)
private noncomputable def c22 : List Nat :=
  [88353, 26, 235625, 54805, 126977, 214870, 37278, 219439, 55184, 48249, 34211, 164241, 40857,
    37848, 31109, 75814, 91433, 232480, 86002, 127029, 22780, 48284, 214701, 55024, 184143, 50739,
    209095, 89201, 33686, 224057, 99542, 27944, 200188, 32199, 23561, 224837, 343, 89336, 785,
    225705, 122848, 100652, 91679, 113800, 41384, 63821, 52962, 120193, 56277, 130363, 165493,
    191344, 191944, 258859, 42638, 52528, 9501, 170988, 129562, 249236, 120423, 80793, 136917,
    48377, 266020, 81067, 52829, 161585, 121265, 188923, 56796, 83501, 77418, 236190, 102685,
    90254, 54131, 170782, 128445, 3882, 58526, 207485, 78461, 207499, 291037, 166929, 92416,
    207303, 305921, 36485, 94236, 25045, 204096, 171847, 171893, 220653, 178969, 206850, 298404,
    348769, 242475, 60092, 235420, 142404, 108849, 342034, 195004, 363345, 230613]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [75384, 20, 88353, 75413, 235625, 27589, 127107, 214870, 64, 257020, 63135, 54805, 27644,
    129896, 126977, 35519, 232480, 131330, 127029, 48284, 206994, 40857, 209095, 37254, 343,
    27944, 176323, 219439, 224837, 29933, 89336, 100652, 80781, 120423, 41384, 279011, 122848,
    130363, 206391, 34792, 104957, 91679, 127434, 111552, 129562, 76349, 136917, 76822, 52962,
    1853, 143127, 147281, 165493, 101602, 207499, 291037, 78631, 305913, 190335, 53017, 211955,
    176732, 167977, 174481, 298404, 348769, 271829, 264281, 310059, 60265, 184539, 342034, 196094,
    37122]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 34155, 219405, 235623, 257020, 54805, 63135, 64, 126977, 127107, 75543, 155144, 48249,
    37848, 86002, 129896, 22363, 37278, 232480, 22780, 202224, 50236, 343, 52528, 206994, 50739,
    282388, 54928, 85326, 146708, 265795, 103456, 33686, 176323, 161551, 29933, 50268, 55787,
    41384, 55692, 41249, 48321, 279011, 145505, 249276, 86035, 225705, 41136, 100652, 34792,
    80781, 127434, 63821, 119576, 131682, 170320, 39342, 166264, 191944, 78421, 173566, 291037,
    78631, 248729, 15498, 15030, 127348, 154157, 111552, 129562, 183520, 76349, 136917, 48377,
    266020, 23134, 76822, 119072, 43098, 51397, 272466, 1853, 288954, 101564, 51763, 271311,
    42181, 220089, 165493, 101602, 170782, 128445, 3882, 110218, 59023, 207499, 207303, 305915,
    172840, 190335, 173977, 172908, 93376, 190055, 261949, 53017, 4793, 203722, 355888, 171847,
    182067, 44326, 209856, 171893, 220653, 178969, 167977, 233807, 228530, 245046, 264281, 130191,
    347088, 288386, 256841, 133938, 184539, 180871, 342034, 349099, 196094, 195004, 343967]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [26, 235623, 63135, 64, 34211, 37278, 40301, 91433, 127107, 170271, 48249, 22452, 50236, 86002,
    236158, 48284, 55024, 214701, 164412, 343, 206994, 50739, 99542, 54928, 23231, 252569, 155510,
    129976, 282388, 164395, 80781, 153996, 120193, 41136, 55787, 38507, 80793, 41384, 63821,
    41249, 48321, 144275, 166264, 52528, 76349, 80426, 136917, 35639, 56277, 230695, 155911,
    148026, 170782, 138973, 92416, 248729, 305921, 15030, 78781, 100015, 75661, 175635, 127348,
    170988, 48377, 37946, 91781, 221479, 81067, 146754, 120380, 119072, 101137, 104598, 54645,
    121265, 83501, 220089, 101170, 173487, 240874, 35971, 258640, 68593, 177511, 128445, 148062,
    207485, 3910, 110218, 261305, 173566, 29217, 43630, 114715, 93376, 209828, 53017, 176732,
    106861, 171847, 16356, 209856, 220653, 178969, 233807, 206850, 345193, 242475, 305140, 217973,
    52314, 288386, 269379, 256816, 256841, 73689, 133303, 343642, 342034, 349099, 195004, 341482,
    363345]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [221764, 9086, 88371, 63135, 37301, 27481, 64, 37278, 48249, 83108, 22452, 75476, 75583, 54901,
    38338, 100633, 48237, 127107, 53932, 75553, 63251, 343, 52528, 50739, 163388, 22424, 246918,
    91420, 40818, 158884, 257559, 22794, 52935, 83150, 54928, 201528, 103761, 136630, 164412,
    63889, 120065, 206994, 282388, 86646, 88404, 111864, 89394, 28779, 131682, 10103, 164395,
    265795, 52785, 120399, 37974, 275274, 55787, 170375, 91870, 120380, 249276, 80781, 1611,
    86955, 144818, 101119, 76349, 48377, 91781, 164001, 237728, 48321, 86962, 28163, 11035, 1124,
    48389, 55846, 55885, 164593, 41356, 263208, 56109, 127396, 51106, 120432, 131122, 1170, 82351,
    103456, 236618, 221479, 23905, 112106, 257540, 279050, 176323, 78421, 1669, 40457, 222232,
    98598, 37946, 1095, 63821, 41249, 31391, 35649, 290402, 82615, 2627, 200821, 39288, 127651,
    202513, 170782, 119190, 202542, 243906, 110218, 266970, 24657, 42776, 127348, 1650, 56124,
    76596, 10544, 24281, 34856, 34270, 127409, 37614, 28402, 104458, 202557, 164738, 53035,
    101137, 93535, 287336, 164862, 104598, 209152, 31727, 144275, 101564, 88904, 303287, 258905,
    11812, 269943, 166264, 173813, 275350, 86416, 92851, 57199, 58728, 253180, 192132, 132383,
    207257, 138068, 224354, 84249, 128445, 115276, 58490, 2916, 25701, 54168, 173566, 53471,
    111309, 88544, 156578, 43630, 24712, 106516, 340120, 156359, 122565, 123161, 248729, 166972,
    172840, 28726, 260711, 10150, 75884, 64148, 80793, 30165, 41384, 63987, 56020, 55765, 91931,
    76822, 261465, 119072, 35883, 82520, 105004, 85589, 226244, 114364, 311030, 261402, 51397,
    119749, 318959, 155674, 98655, 80841, 76903, 121265, 288954, 258106, 12246, 102617, 98563,
    120762, 147281, 83501, 53342, 82402, 25239, 12349, 35746, 138016, 224400, 13050, 2645, 137701,
    128127, 153270, 185550, 220089, 11784, 252838, 185574, 122871, 100017, 101053, 101602, 99663,
    127825, 12417, 104724, 258640, 105966, 226783, 147821, 66625, 94159, 138057, 57216, 192268,
    144716, 135180, 101248, 147366, 14363, 234950, 68593, 260835, 177511, 201391, 147629, 148062,
    121722, 3912, 114649, 38910, 106488, 128571, 118383, 211382, 42817, 316365, 173280, 89033,
    14955, 146038, 24795, 93325, 41952, 156670, 25873, 305921, 200961, 114939, 93376, 253469,
    258123, 278901, 320503, 5194, 261007, 279363, 119352, 171847, 16356, 340334, 279061, 253825,
    16374, 198601, 325985, 209856, 304159, 192959, 350376, 241015, 253910, 107511, 328061, 220653,
    261333, 149870, 329063, 54269, 259525, 225405, 354934, 135547, 130144, 17924, 150008, 259683,
    206850, 212667, 220842, 345193, 95776, 124620, 262488, 182555, 72710, 217973, 162244, 49169,
    303005, 280892, 325733, 363120, 19396, 46856, 150819, 229101, 213131, 303689, 305689, 288386,
    133085, 255068, 347608, 19919, 187698, 110794, 129063, 199350, 326213, 306996, 223310, 338517,
    279224, 224760, 269746, 246501, 50124, 97928, 74699, 288811, 111445, 126631, 255625, 213544,
    231974, 357803, 119499, 240990, 279232, 21644, 279251, 352051, 176200, 328148, 50593, 113629]
private theorem eq26 : m15 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26, 80209, 29880, 246940, 27788, 27676, 154040, 22363, 27951, 101412, 161042, 129976, 34211,
    91496, 242675, 790, 33862, 153996, 64618, 170105, 101101, 38507, 170052, 203231, 155458,
    48461, 219706, 80426, 32186, 119576, 25206, 336453, 220188, 112807, 211883, 171498, 81457,
    76038, 1443, 1484, 64173, 161270, 321794, 272831, 81146, 3341, 78017, 98554, 56277, 83658,
    185922, 24421, 42181, 166764, 51253, 101170, 184234, 104891, 148026, 28307, 297739, 207485,
    155344, 68647, 202695, 23801, 303411, 78631, 278741, 272304, 175900, 216656, 71638, 280469,
    193783, 53772, 299209]
private theorem eq27 : m26 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [26, 219405, 257020, 75543, 82069, 37848, 230634, 29880, 22780, 170271, 85326, 202224, 9684,
    184820, 22363, 91371, 27676, 9480, 203545, 127290, 86035, 146708, 342882, 101412, 55757,
    32186, 11117, 119576, 279011, 121348, 170105, 129919, 101101, 203231, 155458, 219706, 183520,
    80426, 1314, 160959, 147268, 336453, 24421, 191946, 13544, 68770, 131469, 278003, 127540,
    51143, 111552, 76038, 1443, 64173, 23134, 145505, 161270, 321794, 272831, 276287, 185900,
    1853, 155083, 42181, 166764, 51253, 184234, 104891, 54527, 148026, 220188, 28307, 155344,
    112807, 59023, 24645, 215910, 303411, 207303, 78631, 305915, 111361, 114907, 106751, 69906,
    182067, 216656, 171893, 280469, 288276, 264373, 184080, 305644, 73345, 206273, 266645]
private theorem eq28 : m26 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [219405, 257020, 9123, 63265, 29880, 75543, 22363, 85326, 82069, 119826, 242675, 9684, 38375,
    48284, 203545, 144385, 184820, 113764, 27951, 49529, 127290, 37224, 146708, 27969, 33862,
    86035, 185091, 119576, 153996, 279011, 153567, 129, 170052, 170105, 28381, 101101, 10265,
    51143, 249247, 183520, 41193, 1314, 790, 31669, 160959, 147268, 154303, 14295, 191946, 13544,
    68770, 23801, 131469, 155458, 1060, 1484, 64173, 11117, 23134, 305251, 28831, 272831, 276287,
    185900, 28916, 76955, 51788, 336453, 42181, 78173, 263258, 57139, 104891, 243360, 32260,
    54527, 15288, 58063, 111187, 147853, 31935, 148026, 28307, 207485, 118091, 59023, 118133,
    78631, 122794, 138813, 68946, 68972, 258976, 273043, 250569, 69906, 175900, 182067, 45506,
    288276, 184080, 8701, 73345, 255259, 299209, 195012, 252258, 195048]
private theorem eq29 : m26 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26, 80209, 230802, 22728, 9123, 27643, 48284, 63265, 27676, 27969, 127290, 27951, 22527, 33862,
    242675, 790, 91496, 76253, 153996, 177529, 118133, 203545, 170052, 48461, 219706, 249247,
    183520, 80426, 1484, 185900, 56342, 262214, 211883, 68770, 131469, 129, 127968, 38507, 1060,
    1443, 11117, 119576, 64854, 161270, 12058, 183031, 81146, 127742, 165357, 176493, 185922,
    51788, 78173, 184234, 173490, 57139, 183647, 177350, 148026, 297739, 207485, 152209, 78631,
    165043, 278741, 16056, 272304, 250569, 69906, 157588, 157803, 150770, 125517, 261242, 299209]
private theorem eq30 : m26 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [221764, 26, 80209, 9086, 230802, 27481, 48249, 83108, 37278, 22728, 27643, 48284, 40818, 343,
    27676, 100633, 22646, 63251, 158884, 225995, 242787, 242675, 103761, 164412, 50739, 27951,
    52528, 54928, 83241, 313806, 230819, 75583, 170052, 275274, 164395, 22527, 282388, 131682,
    28779, 34767, 52785, 64120, 219614, 38545, 50305, 30041, 246940, 805, 33862, 120380, 48321,
    48389, 34270, 55787, 55846, 790, 86972, 41346, 23182, 11035, 146754, 91496, 48461, 38507,
    76349, 55884, 91781, 76255, 153996, 28163, 35639, 63243, 75884, 56199, 98583, 23673, 219706,
    222232, 80426, 202557, 1615, 63821, 1535, 128445, 207485, 202542, 25701, 78421, 24657, 290951,
    340120, 106567, 127348, 1650, 56109, 127560, 127968, 127396, 27873, 101119, 98598, 41193,
    48377, 56020, 91931, 63847, 89713, 56277, 185233, 195323, 120762, 31727, 176771, 1998, 88904,
    92156, 146452, 290402, 243324, 258905, 39288, 184234, 104724, 101770, 68593, 201391, 138885,
    13580, 243906, 3910, 211883, 173566, 111309, 144758, 43630, 138973, 265421, 24712, 303821,
    118133, 253357, 270341, 28678, 226155, 260711, 91660, 136672, 76596, 10544, 127409, 10265,
    37614, 40457, 104423, 120616, 1443, 30165, 136917, 76428, 1262, 53035, 23920, 81059, 64854,
    161270, 119072, 35883, 101137, 164862, 197288, 104606, 147010, 81146, 121265, 41609, 165296,
    170618, 102617, 261409, 235991, 176493, 53342, 25239, 12349, 35746, 2627, 185922, 165383,
    25272, 153270, 200821, 166764, 78173, 219812, 152920, 2710, 11812, 247164, 302077, 101053,
    92240, 166264, 11971, 240874, 12013, 35971, 183647, 249480, 260835, 177511, 297739, 253201,
    51555, 121722, 43572, 249507, 225137, 138704, 66249, 106501, 220280, 106516, 211378, 311089,
    248729, 166972, 143265, 82457, 78692, 200961, 278741, 114937, 93376, 166589, 16056, 5194,
    261007, 272304, 279363, 259264, 263726, 253825, 16374, 167362, 279427, 220653, 280325, 309979,
    157588, 149870, 124005, 304961, 330652, 273621, 130646, 30638, 280469, 145093, 135547, 273637,
    161488, 26432, 193752, 71952, 206850, 305774, 221710, 270252, 217973, 162244, 49169, 172227,
    343453, 280892, 325733, 8468, 150770, 46856, 303540, 150819, 19711, 303681, 174871, 245798,
    343461, 288386, 347608, 73535, 97841, 27097, 27118, 279603, 261242, 261687, 175152, 260544,
    97928, 213482, 264923, 111445, 231974, 357803, 240990, 200734, 74744, 133426, 352059, 219143,
    219158]
private theorem eq31 : m15 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [219398, 22376, 76196, 37301, 63152, 52935, 154040, 146369, 111647, 23339, 9547, 131589, 89394,
    243104, 263182, 54014, 91433, 214701, 202455, 164641, 100652, 54970, 28017, 10103, 34856,
    164593, 256867, 1484, 247345, 93633, 115276, 106303, 14697, 266970, 13650, 33734, 10148,
    240893, 203231, 215149, 219626, 64020, 131768, 10463, 52829, 155221, 76903, 221961, 224400,
    11719, 24421, 51253, 24451, 109950, 104741, 252849, 203163, 224354, 119191, 58440, 159519,
    87554, 192206, 274892, 66175, 137885, 115394, 123141, 93266, 14955, 25836, 156491, 105780,
    192959, 328061, 45441, 326070, 278207, 240925, 259709, 193764, 277300, 201942, 357582, 96871,
    218222, 194332, 305674, 245814, 308517, 196917, 265052, 322725]
private theorem eq32 : m31 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [64, 54901, 37301, 38338, 53932, 48237, 257559, 52935, 22794, 89394, 75476, 154040, 63889,
    86955, 91433, 201528, 100652, 170105, 34523, 64618, 214701, 83150, 10103, 1124, 34856, 103456,
    164593, 12332, 56124, 203231, 1484, 202455, 173338, 221961, 92851, 57199, 84249, 115276,
    58490, 266970, 13650, 42817, 28402, 63987, 164738, 112106, 52829, 93518, 98655, 76903, 252990,
    82402, 224400, 24421, 51253, 220089, 11784, 173487, 54131, 224354, 119190, 58440, 147629,
    114647, 106553, 137884, 316365, 146038, 24795, 220329, 93325, 325985, 216656, 192959, 107511,
    328061, 204583, 329063, 278207, 259709, 36750, 277300, 96871, 363120, 19396, 213131, 305689,
    133085, 279224, 224760, 269746, 74699, 288811, 255625, 119499, 279251]
private theorem eq33 : m31 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 30 m33 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [9123, 214794, 64, 54901, 37301, 119826, 38338, 53932, 52935, 200154, 75476, 48237, 9833, 9547,
    63889, 146809, 201528, 131589, 164593, 83150, 1124, 34856, 131768, 103456, 279050, 12332, 129,
    10103, 1484, 173338, 185900, 210051, 247345, 56342, 262214, 104741, 92851, 84249, 263182,
    175469, 131122, 164738, 112106, 261465, 12058, 183031, 155221, 98655, 288954, 127742, 252990,
    82402, 11784, 24451, 252838, 185574, 42424, 177350, 224354, 159519, 119202, 114649, 137884,
    42817, 146038, 165043, 172840, 69906, 334406, 5364, 325985, 192959, 107511, 71547, 204583,
    329063, 225405, 284698, 96871, 305689, 19868, 47449, 255439, 279224, 224760, 288811, 255625,
    265052, 197558]
private theorem eq34 : m31 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [34144, 219398, 102354, 214794, 64, 22376, 113746, 48223, 75476, 63152, 54564, 63889, 161550,
    9547, 111647, 9833, 129, 75631, 200154, 214701, 214999, 263182, 164641, 197271, 91433, 100652,
    28017, 103456, 131448, 258586, 1124, 131768, 175469, 41290, 256867, 185900, 247345, 56342,
    220089, 14697, 283092, 36127, 203230, 219626, 1484, 56046, 190082, 52829, 92051, 183031,
    155221, 221961, 82402, 163480, 132245, 24451, 147473, 109950, 166286, 203163, 224354, 159519,
    87554, 106303, 42579, 136277, 66983, 123141, 166507, 177179, 5364, 139631, 192959, 71547,
    328061, 45441, 258059, 326070, 278207, 240925, 193764, 157929, 19868, 288811, 196917, 288884,
    322725]
private theorem eq35 : m31 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [7, 26, 9110, 90904, 22527, 90930, 48177, 242787, 40919, 34211, 224837, 214701, 254, 37855,
    30041, 80539, 235477, 33734, 85521, 76196, 27643, 37254, 52542, 28017, 85855, 569, 55204,
    27723, 241997, 236154, 163282, 146369, 164395, 41030, 317394, 52761, 22932, 282388, 260697,
    83241, 86962, 120501, 279728, 120380, 243104, 256867, 161255, 776, 83450, 243025, 315090,
    10670, 257203, 729, 99610, 224954, 38536, 932, 164572, 31295, 160491, 76341, 64020, 55668,
    83457, 131682, 80749, 48457, 38731, 23256, 1443, 10463, 81059, 64293, 176347, 265744, 23832,
    37614, 23673, 100920, 219626, 41193, 64198, 56038, 236609, 120367, 240813, 164725, 247045,
    136198, 120733, 10544, 236698, 127409, 55787, 27873, 10017, 80426, 164641, 83301, 104423,
    50946, 23474, 109740, 28435, 76264, 1193, 76653, 215102, 54535, 56199, 136672, 155789, 165152,
    28804, 1707, 2223, 93518, 160616, 104825, 220050, 286888, 146452, 65868, 146471, 215499,
    181438, 56920, 130484, 24307, 89929, 64854, 105088, 119072, 243253, 33899, 215259, 102798,
    197288, 112350, 147008, 54645, 50340, 247299, 160635, 25134, 262137, 221961, 100598, 88883,
    120933, 251706, 81220, 176792, 176493, 270280, 101574, 43126, 48525, 290402, 103542, 134181,
    173208, 11719, 152107, 103563, 77395, 166764, 219812, 163497, 161641, 272853, 92814, 102918,
    272348, 91652, 127560, 196250, 52829, 11488, 11521, 170547, 34958, 119097, 118033, 152746,
    279801, 283015, 326507, 243270, 195281, 282964, 57727, 271125, 65776, 221968, 221561, 42153,
    90060, 247369, 262147, 3476, 121021, 130461, 40438, 151989, 51253, 191843, 87191, 3761,
    279765, 260845, 297739, 106282, 176972, 48799, 261305, 2975, 42702, 118315, 274892, 207500,
    66969, 219872, 118356, 138973, 67071, 3028, 147670, 147691, 231824, 43636, 118943, 165813,
    123141, 51626, 13885, 28662, 122670, 243830, 156491, 86462, 43722, 211434, 32566, 68355,
    67516, 210146, 103635, 210242, 15576, 115620, 118156, 82298, 25057, 272969, 165970, 82494,
    271162, 247097, 133638, 176469, 196284, 2081, 215697, 88492, 36288, 260779, 106073, 66836,
    93079, 223667, 267398, 58271, 3635, 4492, 4501, 101278, 279839, 122258, 333735, 192359,
    267493, 203257, 99776, 110141, 185772, 222589, 271189, 154206, 13463, 203163, 54475, 200281,
    250537, 216010, 119191, 25657, 67944, 53165, 41802, 101797, 243653, 132464, 68031, 86110,
    326530, 106303, 84273, 147644, 51555, 243823, 24633, 110218, 112787, 119259, 177606, 43857,
    253414, 159270, 24680, 111309, 66175, 161793, 220267, 220280, 4166, 253349, 237995, 121826,
    263102, 81457, 311089, 81517, 93287, 24771, 225934, 153008, 247632, 66346, 106670, 171651,
    123291, 115511, 165897, 68334, 171718, 161847, 77802, 39733, 104041, 121880, 105828, 128608,
    54676, 177480, 127966, 165116, 163668, 106861, 127770, 131914, 279811, 128295, 235083, 242361,
    52578, 31780, 43390, 210638, 43461, 235805, 43818, 93140, 36017, 3680, 231776, 93178, 132429,
    115285, 41817, 175766, 93228, 267644, 211883, 263393, 290951, 303821, 166929, 253089, 25807,
    265438, 12784, 24765, 186065, 25846, 306231, 132622, 113003, 4272, 279897, 69436, 115908,
    287393, 107091, 309636, 271368, 198376, 300679, 15839, 342837, 340280, 279930, 360372, 204033,
    360542, 32733, 189309, 116101, 297851, 279958, 216476, 279977, 201762, 5173, 346798, 210779,
    329243, 192750, 322121, 278757, 207862, 350072, 184762, 54696, 209500, 244323, 280021, 5340,
    70143, 238645, 280044, 346557, 359032, 259264, 313899, 280076, 116481, 280104, 321731]
private theorem eq36c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [162863, 163757, 304124, 280140, 291266, 320193, 90656, 91230, 116760, 280160, 342365, 299427,
    266453, 149156, 70406, 149211, 167489, 335588, 247738, 52284, 278144, 244543, 327681, 70449,
    320833, 44553, 178432, 244547, 280188, 182195, 298062, 273391, 44628, 280252, 116982, 293741,
    44706, 70670, 315441, 186706, 259354, 178617, 167766, 103101, 317585, 363367, 331319, 247850,
    216988, 117035, 228014, 157310, 117048, 71494, 211662, 271638, 26327, 341744, 363377, 279427,
    328061, 280325, 45357, 271690, 281863, 344459, 322343, 162993, 280378, 208544, 325746, 71670,
    193614, 86530, 225313, 87974, 157680, 182389, 17814, 124005, 211259, 326070, 280458, 30638,
    280477, 145093, 319477, 167920, 338768, 348760, 195745, 149935, 340557, 278207, 280480,
    140470, 280527, 161488, 150008, 236404, 204685, 280549, 280575, 45700, 18004, 189528, 18092,
    290514, 217573, 157929, 312360, 337665, 157940, 302850, 168181, 280627, 221710, 327320,
    168251, 270252, 248063, 268597, 7522, 60078, 60094, 301805, 248074, 230244, 299446, 124405,
    245238, 39883, 298553, 7712, 268674, 158140, 144057, 174666, 194031, 96248, 358376, 124924,
    179455, 269041, 231550, 270816, 96368, 60782, 324698, 249929, 251413, 349864, 280716, 7947,
    250011, 234119, 357073, 310180, 240664, 280730, 325027, 194121, 150586, 158431, 288226, 46479,
    280805, 19205, 26717, 299968, 363297, 96685, 201942, 361271, 279500, 194215, 363394, 357582,
    343453, 280892, 316561, 316577, 8468, 318845, 125390, 150770, 8557, 8574, 19492, 222109,
    315841, 239550, 280911, 257524, 313140, 280912, 280940, 260135, 352270, 190971, 218222,
    194332, 26871, 46981, 172384, 169097, 26887, 144676, 133156, 179997, 333470, 239596, 20019,
    180033, 150999, 73507, 349812, 26913, 234247, 162500, 356961, 317330, 218479, 97203, 229235,
    281065, 130800, 61684, 131566, 126002, 284135, 347314, 61815, 218557, 281113, 8929, 236988,
    294952, 73689, 158793, 246035, 281158, 47377, 27061, 274213, 281183, 311490, 180166, 277589,
    143813]
private theorem eq36c450 : m36c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1)
  c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 2, 1) (1, 0, 1) (c36c0
  ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [75385, 50197, 75429, 30935, 34173, 127019, 91433, 85298, 48203, 30959, 91476, 136145, 33562,
    91345, 50758, 232516, 40301, 9331, 40328, 35298, 38310, 50236, 145375, 63360, 153139, 53927,
    31233, 170090, 203528, 54564, 229979, 35557, 129919, 9547, 55331, 50241, 75849, 145392,
    127112, 83152, 52556, 111534, 9503, 196946, 127128, 129867, 89201, 75713, 383, 270114, 242990,
    111847, 215215, 55028, 188627, 10755, 130021, 219475, 31604, 818, 214892, 82051, 76408, 83371,
    118901, 35387, 31356, 9522, 203230, 155273, 91931, 221465, 747, 76145, 183020, 28155, 260734,
    221778, 202455, 41290, 120242, 104768, 135059, 64625, 55846, 112085, 76384, 75884, 155465,
    171006, 215149, 131768, 64500, 38931, 209989, 261405, 25241, 31899, 57810, 37930, 32491,
    123161, 50999, 55599, 1639, 23650, 101439, 101101, 34270, 10166, 99620, 215156, 1161, 170506,
    100868, 1508, 30057, 112106, 54014, 265340, 159369, 41503, 155647, 65198, 235038, 87137, 1798,
    42117, 134974, 197937, 165391, 196800, 196630, 65445, 152920, 211778, 24451, 189110, 147598,
    243391, 287287, 12737, 68189, 153282, 293989, 105620, 216085, 32512, 316792, 285229, 192371,
    115484, 13995, 53257, 131879, 66461, 67593, 247238, 1002, 120599, 89394, 222209, 35613,
    120423, 164719, 10442, 112066, 153580, 170380, 219638, 76140, 10093, 65028, 88945, 154073,
    65095, 215244, 24329, 65142, 80642, 112364, 271294, 332942, 81132, 3314, 65275, 56260, 41436,
    288957, 24395, 1952, 102879, 83501, 144246, 120821, 92146, 266312, 85930, 121415, 83812,
    226557, 185527, 120879, 235757, 170717, 78173, 152113, 132271, 2744, 39416, 232999, 36320,
    251683, 200270, 14547, 247222, 176623, 66870, 210081, 177325, 240405, 110120, 90177, 118243,
    4567, 256335, 51992, 4602, 87266, 127872, 14796, 13617, 173538, 78480, 39579, 289156, 340232,
    148171, 224368, 226497, 144408, 13713, 202710, 128582, 118133, 294867, 112901, 110280, 297678,
    115404, 170850, 41950, 28678, 42916, 173620, 195521, 222068, 92468, 262274, 41996, 247663,
    224482, 99081, 118465, 103023, 77925, 209392, 282409, 190461, 273114, 207985, 70238, 94590,
    332402, 157169, 167740, 281532, 149382, 331860, 328292, 298092, 52289, 45749, 146253, 45888,
    168301, 305112, 304381, 46113, 7706, 124496, 248229, 231854, 141088, 302171, 18860, 146566,
    326157, 18879, 245593, 269124, 179582, 274687, 338901, 248314, 282101, 292253, 19458, 330740,
    300538, 346139, 245771, 194295, 283980, 272006, 189697, 245814, 292447, 50063, 205171]
private theorem eq37 : m36 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [37195, 52518, 75394, 127, 137151, 129403, 63618, 27931, 99636, 63331, 63299, 91450, 50901, 391,
    267312, 53036, 197601, 226155, 117831, 102354, 243071, 10560, 64568, 9432, 1117, 23350,
    215687, 37477, 160589, 77166, 76753, 63877, 55700, 104526, 55742, 10265, 99698, 1263, 32186,
    85893, 55765, 37589, 52962, 170389, 83389, 236801, 35719, 66464, 92135, 243763, 56862, 65945,
    92193, 121050, 260764, 65979, 92370, 226427, 300652, 186268, 105567, 87591, 118392, 30517,
    173601, 67348, 143427, 53532, 267769, 202771, 267795, 216774, 162078, 298428, 275492, 45948,
    204786, 179479, 245542, 269191, 96481]
private theorem eq38 : m37 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 30 m38 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [52518, 75394, 127, 137151, 131351, 129403, 48284, 63618, 248672, 27931, 99636, 163407, 50901,
    63331, 27676, 63299, 75661, 267312, 53036, 63407, 120193, 257559, 154040, 243071, 37589,
    111504, 10560, 226155, 55742, 23350, 120616, 37348, 56862, 118392, 270341, 160589, 77166,
    104925, 104442, 219706, 129556, 38507, 55765, 164738, 52962, 236606, 83389, 185864, 82553,
    35719, 137959, 66464, 117970, 127624, 229988, 28507, 65945, 65979, 155113, 191379, 300652,
    195502, 12735, 131227, 30517, 341880, 173601, 162567, 93438, 53532, 267769, 202771, 15940,
    216774, 341159, 288055, 150206, 284289, 179184, 204786, 179479, 269191, 96481, 292226, 320475,
    125454, 317009, 150802, 224699]
private theorem eq39 : m37 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27430, 230802, 9149, 143, 137151, 164237, 258499, 22376, 27925, 146432, 102354, 30999, 22658,
    48284, 89242, 63407, 242675, 158962, 163407, 38545, 120193, 55078, 248672, 27676, 197601,
    10560, 127184, 9432, 127968, 98516, 55742, 38507, 120616, 40350, 1758, 37348, 200827, 270341,
    67348, 37477, 104925, 55830, 1262, 266923, 104568, 83389, 29969, 170129, 190082, 81097, 82553,
    66464, 92135, 243763, 65918, 185922, 13050, 41475, 153270, 121050, 39458, 35819, 191379,
    190293, 92387, 131448, 122634, 341880, 77708, 325569, 271217, 78781, 82695, 162567, 66405,
    271235, 93438, 43056, 53532, 115938, 281818, 15940, 167235, 216774, 341159, 162070, 5942,
    298428, 288055, 150206, 284289, 45948, 96356, 315734, 179479, 245542, 289895, 358852, 18943,
    318510, 150802, 47059, 335395, 248857, 125833]
private theorem eq40 : m37 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [37195, 52518, 27430, 127, 230802, 9149, 137151, 27925, 143, 146432, 22376, 158962, 91450,
    63407, 197605, 53036, 120193, 55078, 102354, 50901, 258499, 243071, 10560, 100794, 64895,
    48284, 27676, 242675, 98598, 40350, 37348, 37477, 9432, 160589, 77166, 76753, 127968, 98516,
    55742, 10265, 55830, 1262, 266923, 83389, 190082, 81097, 35719, 164877, 238020, 66464, 117970,
    120798, 92135, 243763, 230697, 267531, 185922, 56395, 153270, 65943, 39458, 191379, 226427,
    186268, 42668, 105567, 341880, 173601, 325569, 67348, 14040, 66405, 271235, 93438, 43056,
    53532, 94431, 267769, 202771, 281818, 285507, 15940, 244410, 216774, 298428, 96362, 315734,
    358852, 18943]
private theorem eq41 : m37 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [50197, 27481, 34173, 54834, 40807, 248672, 85298, 164237, 129946, 232516, 9331, 50739, 203528,
    54564, 127142, 83316, 258499, 48284, 91433, 52935, 22658, 214848, 31109, 225995, 27676, 30999,
    206050, 219485, 50236, 163220, 214892, 164412, 267312, 98468, 131351, 31233, 170090, 134075,
    287218, 127128, 383, 10895, 214242, 154040, 134857, 31604, 83347, 313806, 226155, 10560,
    89201, 221778, 64500, 75661, 163407, 35289, 10148, 260732, 164719, 120193, 127483, 35639,
    82051, 55024, 214926, 136960, 101439, 1262, 160534, 112106, 54014, 146754, 98516, 89394,
    215149, 170506, 100868, 164738, 37348, 1639, 240893, 219706, 215156, 266923, 56020, 55884,
    91781, 263241, 29969, 131626, 65198, 200827, 75884, 55742, 1417, 35613, 80793, 1161, 89592,
    161270, 275330, 82553, 89957, 56277, 2393, 185514, 247345, 163318, 83501, 234981, 25241,
    76954, 13050, 153270, 120715, 185527, 93633, 211778, 24451, 49698, 138619, 166860, 224988,
    3961, 87325, 289156, 118392, 270341, 170928, 270166, 222209, 10838, 38507, 10442, 144860,
    152019, 219638, 104568, 77967, 114284, 98770, 137959, 247257, 147049, 235038, 109922, 127624,
    137426, 82273, 281769, 251148, 102879, 81247, 85930, 65918, 11693, 185920, 30407, 25272,
    236877, 121050, 225107, 152113, 155113, 237195, 36320, 238107, 90177, 197903, 58440, 297634,
    32441, 128445, 67919, 219827, 58920, 121722, 105514, 115382, 131231, 123161, 41950, 147728,
    81023, 195535, 92468, 66461, 104925, 170988, 23847, 51143, 23041, 63847, 219945, 197001,
    185864, 41503, 24329, 65142, 156076, 243283, 164920, 120821, 65902, 243339, 154296, 65945,
    235757, 170717, 56520, 176865, 2744, 186207, 185681, 227017, 145890, 13398, 272916, 35819,
    191379, 352712, 92362, 192337, 14547, 176623, 101284, 210081, 43445, 243590, 243799, 267577,
    14624, 51992, 88522, 103628, 112714, 87266, 215990, 32413, 39519, 68569, 198278, 262556,
    146003, 343981, 209139, 58956, 328077, 114619, 43562, 42638, 198303, 4046, 106402, 29217,
    318962, 41887, 127671, 3067, 106516, 12737, 177070, 263408, 13783, 122634, 115394, 80976,
    183663, 84310, 14942, 77679, 84351, 122641, 28678, 305921, 290912, 89160, 84395, 78781, 36485,
    82695, 247663, 67495, 25003, 148252, 271235, 210897, 176733, 99081, 115000, 131879, 103023,
    93486, 57616, 99101, 244077, 139276, 267759, 202758, 340261, 139348, 285490, 300690, 15940,
    44002, 189294, 163728, 342052, 244270, 272304, 183953, 285642, 306381, 331976, 214479, 167235,
    5486, 212237, 325985, 216774, 44454, 238679, 355724, 116838, 341502, 167740, 157205, 251253,
    328292, 298092, 320866, 272406, 5942, 244650, 6597, 30594, 268373, 302737, 350485, 233705,
    299815, 268474, 301043, 276949, 275450, 326087, 146202, 281893, 217443, 276975, 45668, 124097,
    86591, 352380, 217514, 276992, 168000, 277017, 357565, 79340, 150206, 284289, 95696, 315655,
    306044, 187312, 359115, 96356, 248302, 281989, 46342, 179479, 269124, 282025, 282069, 260053,
    282082, 282101, 282128, 282182, 277300, 150647, 277337, 202355, 277346, 46685, 265960, 174780,
    363194, 322589, 73182, 239568, 310260, 245771, 91335, 206275, 272006, 174871, 189680, 245798,
    274149, 347608, 281722, 248406, 248857, 278957, 150983]
private theorem eq42 : m36 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [75394, 30935, 75429, 48203, 91476, 33562, 37278, 219439, 40328, 40301, 9314, 119904, 9086,
    127267, 257, 99636, 136145, 127112, 202455, 35298, 9503, 188627, 10103, 145375, 120082, 63360,
    63536, 206003, 83152, 111534, 50901, 52556, 75713, 242990, 50415, 111504, 182997, 63299, 9547,
    50241, 64697, 52962, 134887, 215215, 326491, 964, 63331, 38338, 23350, 112066, 102535, 112085,
    1280, 1304, 190033, 76145, 40350, 145855, 170013, 104526, 129556, 23382, 55765, 170380, 10093,
    236606, 35387, 183020, 154073, 155639, 161068, 332942, 1798, 1952, 232999, 186036, 166826,
    223629, 206460, 202542, 118133, 216085, 192371, 115484, 67593, 257559, 104442, 23650, 32166,
    34270, 171004, 55846, 30057, 170129, 114366, 176381, 271294, 81132, 2310, 235974, 165342,
    229988, 252308, 230695, 25288, 226557, 56934, 132271, 247557, 242140, 251683, 195451, 240405,
    14621, 243391, 25640, 52617, 112726, 83920, 29155, 93911, 138885, 119240, 175802, 202694,
    59049, 114669, 192004, 68189, 153282, 105620, 297678, 24795, 173601, 316792, 272480, 12847,
    270354, 251833, 13995, 66445, 123314, 282409, 296491, 357332, 356612, 192752, 330440, 192788,
    178187, 111403, 287645, 52291, 6781, 157611, 230288, 302171, 18860, 292253, 301244, 303540,
    346139, 174857, 269258, 189697]
private theorem eq43 : m42 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 20 30 m43 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [75429, 40833, 37278, 91476, 9314, 40328, 119999, 219439, 100725, 40301, 9086, 40857, 179,
    99636, 37301, 48249, 242803, 91504, 127267, 9501, 111536, 111534, 75713, 145375, 120019,
    63536, 10103, 120082, 48337, 50415, 31052, 63331, 89242, 275232, 52962, 908, 91070, 34524,
    326491, 89648, 38338, 32166, 120586, 87097, 1304, 134887, 170206, 257559, 63299, 23233,
    112066, 236606, 188657, 76078, 182997, 118915, 39223, 104442, 104526, 64697, 23350, 134155,
    41242, 30165, 102535, 63828, 89978, 271294, 235974, 145914, 28968, 40357, 181657, 65952,
    223629, 206460, 138927, 106320, 243666, 216085, 14915, 240857, 24795, 93325, 154415, 350764,
    59075, 129451, 38707, 203231, 135059, 171004, 129556, 76355, 219594, 63821, 120175, 170129,
    321794, 1758, 176381, 171052, 206422, 65702, 102617, 78093, 31727, 88904, 65445, 247557,
    83868, 242140, 251682, 110110, 88537, 113875, 112726, 224354, 85671, 29155, 93911, 66957,
    119240, 202694, 114669, 266970, 253323, 153282, 230727, 170490, 170850, 173601, 316792,
    272480, 105685, 190166, 156670, 114868, 3111, 128604, 106836, 192227, 207361, 283165, 156939,
    279907, 357332, 233166, 82777, 182023, 261013, 356646, 5587, 331005, 198722, 211594, 79149,
    311538, 212534, 157611, 59989, 29536, 189559, 26682, 314120, 230288, 96451, 361970, 8074,
    205960, 292253, 52357]
private theorem eq44 : m42 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [230802, 40833, 48203, 37278, 119999, 100725, 9204, 130260, 48249, 179, 40818, 127267, 119922,
    111647, 242803, 63360, 270114, 102380, 89242, 145375, 80272, 35298, 9547, 10103, 222184,
    75849, 242990, 790, 326491, 35320, 31052, 257559, 34524, 76078, 38545, 127968, 120586, 63821,
    908, 64120, 35387, 183022, 219563, 182997, 226283, 41105, 104526, 23233, 1073, 30165, 243011,
    55842, 202455, 91931, 76460, 188657, 120177, 89613, 118915, 101079, 38707, 164656, 40457,
    41242, 131768, 219594, 1615, 102535, 63828, 262537, 236606, 251054, 238170, 154073, 81097,
    1758, 206422, 120762, 209182, 88904, 262310, 40357, 183569, 181657, 78173, 249480, 175802,
    106320, 243670, 253323, 118133, 243398, 24795, 13918, 122765, 200961, 263456, 48435, 1002,
    129451, 112249, 203231, 109716, 55830, 51386, 176381, 2310, 147074, 102617, 120798, 31727,
    131924, 137701, 262168, 196800, 247557, 185702, 83868, 300621, 251682, 66870, 148271, 98954,
    243391, 88537, 224354, 68593, 67971, 138885, 66957, 3910, 14697, 284433, 266970, 4725, 24657,
    93266, 138746, 173601, 42916, 41952, 67348, 156670, 253143, 154415, 114937, 59061, 13995,
    159308, 297524, 59075, 4301, 207361, 265484, 156939, 111220, 43982, 139450, 90556, 253825,
    261013, 356646, 174242, 94590, 344055, 240551, 256542, 52291, 95518, 284901, 157611, 59989,
    302126, 340734, 239497, 303540, 19711, 305674, 245814]
private theorem eq45 : m42 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [75385, 30935, 230802, 91476, 48203, 119999, 48249, 30959, 37278, 40328, 27925, 146432, 22376,
    40818, 136145, 161550, 111847, 270114, 164482, 89242, 9503, 229979, 111534, 63360, 35298,
    83152, 145375, 127112, 75713, 9547, 63407, 242675, 242990, 196946, 175575, 215215, 31052,
    145392, 55846, 64120, 38545, 50241, 188627, 23233, 120586, 76406, 747, 35387, 183022, 75849,
    153548, 127968, 91931, 63821, 38931, 76460, 118901, 221465, 120177, 40350, 41105, 23650,
    155465, 202455, 112085, 83389, 261405, 146952, 183569, 145855, 39416, 186036, 118133, 192371,
    164656, 112241, 28155, 34270, 203230, 171006, 40457, 55830, 30057, 63828, 262537, 170129,
    81097, 209989, 1758, 252790, 80642, 238020, 271294, 332942, 145914, 92135, 2060, 226557,
    196800, 78173, 152920, 189110, 247557, 40520, 39458, 251683, 66870, 243391, 4602, 92387,
    88537, 14796, 131448, 253323, 226497, 137890, 68189, 202706, 153282, 93266, 67348, 156670,
    251833, 13995, 159308, 59075, 282409, 222731, 261013, 227442, 256542, 52289, 153383, 299878,
    301065, 45888, 179184, 248229, 282524, 292253, 318510, 303540, 174831, 189697, 141695]
private theorem eq46 : m42 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [230802, 27481, 34173, 22376, 214794, 102354, 37278, 85298, 143, 48203, 248672, 80272, 164237,
    214856, 40818, 200154, 103761, 203528, 35298, 48249, 30999, 9204, 100725, 54564, 119999,
    161550, 50739, 258499, 48284, 153139, 27676, 89242, 83108, 22728, 50236, 63360, 22646, 9547,
    55078, 225995, 242675, 163220, 111647, 145375, 55024, 31233, 146432, 164412, 263182, 31052,
    214999, 131589, 63860, 75849, 111847, 270114, 91931, 76406, 153996, 38545, 190026, 242990,
    131768, 80793, 262537, 118901, 27951, 164339, 40457, 63821, 790, 23510, 10560, 64120, 23182,
    160534, 55846, 41290, 120177, 35387, 120193, 146754, 214926, 120586, 1262, 266923, 55884,
    86658, 183022, 131626, 282538, 37348, 104925, 127968, 41105, 98516, 23233, 120616, 243011,
    55830, 40350, 155221, 143189, 48435, 99949, 226155, 35613, 63828, 91781, 35639, 251054,
    190082, 2202, 89713, 101137, 215244, 252790, 114366, 118915, 56277, 247345, 154124, 185922,
    165383, 13050, 183569, 153270, 78173, 24451, 181776, 146003, 224988, 42579, 24657, 243398,
    270341, 106594, 4301, 207358, 1002, 170988, 112249, 203230, 155465, 113800, 144860, 56020,
    104568, 92051, 81097, 1758, 65142, 156076, 206422, 332942, 2310, 2361, 154266, 120762, 251148,
    249076, 83812, 41475, 196800, 120715, 200827, 152924, 39417, 40520, 83868, 237195, 272916,
    4602, 58403, 197903, 83922, 130081, 207485, 202542, 121722, 175802, 106320, 243670, 4046,
    131448, 91128, 66983, 253323, 265421, 66249, 137890, 118133, 258586, 13918, 25836, 67348,
    200961, 177179, 159308, 181879, 271235, 93438, 165126, 83331, 63847, 219945, 137655, 82553,
    219982, 238020, 121265, 127624, 170618, 163114, 252968, 170635, 128046, 235991, 120798,
    120827, 65918, 25272, 133717, 35819, 191379, 215789, 270945, 14546, 176623, 66878, 210083,
    243590, 267577, 14586, 90177, 243391, 92387, 88522, 103628, 88537, 226621, 249480, 184250,
    15440, 68593, 224107, 249349, 87554, 67971, 253201, 138885, 43562, 3910, 258838, 253070,
    15487, 284433, 106516, 13783, 122634, 115394, 84310, 14942, 341880, 84351, 170928, 81023,
    285229, 305921, 251833, 154415, 114937, 105780, 89160, 13995, 4236, 209828, 297524, 67495,
    24179, 100015, 25003, 59075, 148252, 251183, 81627, 224482, 176748, 24228, 93486, 99101,
    265484, 345788, 43982, 139348, 300690, 111378, 15940, 90556, 278052, 272304, 306381, 116315,
    119642, 116425, 253825, 167235, 261013, 227442, 139684, 220460, 278533, 216774, 94590, 100481,
    360474, 240551, 167740, 17032, 160090, 328292, 298092, 356900, 256542, 52289, 220653, 204588,
    59985, 258059, 239057, 276938, 275450, 299878, 130646, 71781, 146202, 273637, 193752, 86591,
    305774, 343291, 193863, 150132, 302126, 150206, 284289, 306044, 304381, 168517, 294282,
    316534, 60716, 158326, 281989, 329571, 296875, 260035, 18943, 282101, 282524, 217973, 312788,
    282182, 277300, 264394, 46567, 184479, 46685, 318510, 46856, 223953, 174831, 298883, 19711,
    174871, 189680, 245798, 245814, 274149, 347608, 281722, 245875, 248857, 276200, 158757,
    191507, 317880, 97249, 73624, 73761]
private theorem eq47 : m36 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [75385, 50197, 30935, 27430, 40328, 91433, 137151, 30959, 129946, 89201, 127142, 232516, 203545,
    136145, 22658, 214892, 63407, 158962, 196946, 175469, 229979, 82051, 89269, 164719, 50223,
    75713, 23019, 31604, 221465, 145392, 48223, 219485, 9915, 134075, 28373, 112085, 100794,
    214242, 104161, 54928, 101439, 89394, 155273, 38931, 65198, 185914, 115382, 12737, 66360,
    75661, 164656, 23650, 28155, 221778, 55633, 170506, 64500, 30057, 219638, 76140, 83389,
    249293, 209989, 80642, 281769, 92135, 243763, 266312, 65902, 65445, 189110, 186207, 227017,
    39458, 200270, 155953, 190293, 4567, 122288, 14796, 289156, 111622, 290912, 82695, 99081,
    281818, 340261, 332402, 244597, 259507, 281893, 187312, 248229, 96356, 269124, 265960, 292253,
    310260, 245771, 125833]
private theorem eq48 : m47 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [22271, 9086, 179, 127129, 91433, 54928, 127142, 52935, 130260, 83316, 129946, 119922, 22658,
    102380, 27801, 206050, 82051, 154040, 100744, 164719, 11035, 40807, 91504, 85331, 134075,
    10228, 188657, 214242, 222184, 145392, 50223, 185215, 76428, 53035, 24281, 101439, 89394,
    109716, 1161, 219594, 48377, 170506, 64500, 219638, 54014, 86674, 89613, 85589, 144173, 88904,
    185918, 93633, 262556, 166860, 13580, 173566, 115382, 68284, 207361, 99081, 75661, 127396,
    215149, 222209, 10442, 1073, 23920, 197001, 98770, 80642, 247257, 238179, 147049, 51752,
    41609, 65330, 102617, 65902, 51247, 224404, 284420, 198278, 297634, 49698, 115276, 58956,
    289156, 137885, 266113, 12737, 173601, 122765, 263456, 59061, 176713, 84006, 136780, 251551,
    283165, 353034, 110564, 100466, 178576, 306499, 254026, 309979, 30594, 149870, 281893, 259709,
    187312, 310260, 245771, 278957, 255143, 305006, 47337]
private theorem eq49 : m47 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 20 30 m49 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [75385, 221764, 22271, 27506, 75412, 27430, 221444, 91433, 22668, 54818, 63251, 275274, 134075,
    11035, 130260, 127142, 343, 75713, 28163, 145392, 54928, 63407, 175469, 10228, 144173, 120543,
    28381, 56152, 28155, 10265, 76355, 76428, 170506, 53035, 76079, 281769, 56342, 31727, 12349,
    78421, 166438, 122765, 153383, 135547, 299904, 363099, 340564, 206850, 259709, 73196, 125833]
private theorem eq50 : m47 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [75385, 50197, 30935, 75412, 27430, 9086, 30959, 137151, 99635, 203545, 22668, 54818, 127129,
    75631, 63407, 30986, 75713, 175469, 203619, 229979, 158962, 196946, 100744, 164719, 50223,
    23019, 31604, 175575, 145392, 104161, 54928, 130260, 9915, 11119, 30057, 10287, 100794,
    214242, 48223, 243002, 185215, 120543, 28381, 101439, 28155, 155273, 91049, 38931, 86674,
    144173, 185918, 50006, 122765, 75657, 10265, 98598, 10442, 170506, 64500, 76140, 76079,
    249293, 197000, 80642, 66464, 80841, 196621, 153324, 243763, 51247, 137701, 154296, 2693,
    155562, 65445, 39458, 186269, 4567, 14796, 115382, 166438, 12737, 111630, 66360, 59061,
    271261, 163656, 281818, 198425, 332402, 244597, 167805, 153383, 146214, 299904, 341309,
    141118, 217948, 249972, 269124, 260020, 125833]
private theorem eq51 : m47 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [75385, 50197, 30935, 27430, 230802, 9149, 34173, 22376, 214794, 102354, 50758, 85298, 30999,
    248672, 30959, 143, 119999, 136145, 137151, 145392, 258499, 75849, 40328, 54564, 85351, 48284,
    203528, 89242, 229979, 63360, 22728, 35298, 9547, 63407, 50236, 145375, 27676, 146432, 55078,
    242675, 31233, 153139, 75713, 104161, 161550, 196946, 197605, 158962, 164343, 175575, 9432,
    111847, 242990, 23019, 203230, 64306, 206936, 41290, 38545, 50223, 22646, 55846, 31604,
    118901, 10560, 120193, 270114, 155273, 38507, 164719, 91931, 818, 100794, 64120, 35387,
    185150, 101439, 28155, 260732, 98598, 112085, 221465, 40350, 183022, 188627, 120242, 120599,
    135059, 10265, 120586, 63828, 38931, 50999, 321726, 98516, 155465, 131768, 55830, 30057,
    10287, 37348, 25241, 243763, 127968, 28373, 221778, 113800, 91894, 1161, 10442, 55816, 83331,
    266923, 100868, 153580, 1508, 55884, 76140, 104568, 76384, 83389, 85582, 89592, 81097, 215244,
    65142, 261405, 65198, 3314, 93604, 91943, 57690, 247345, 185914, 267531, 185922, 41475,
    196800, 183569, 153270, 200827, 152007, 65445, 37930, 192280, 24642, 173538, 78480, 289156,
    13689, 115382, 52065, 106594, 325569, 41950, 67348, 66360, 90346, 37477, 1002, 23650, 40457,
    243011, 144860, 1262, 56020, 64500, 219638, 63847, 88945, 190082, 171033, 137655, 209989,
    238286, 1758, 159404, 80642, 238020, 66464, 332942, 166002, 2361, 288957, 170635, 120798,
    251148, 154124, 92135, 266312, 65918, 165383, 154296, 25272, 83812, 78173, 152920, 2744,
    159460, 192168, 31963, 39417, 40520, 58244, 39458, 35819, 191379, 251683, 200270, 270945,
    155953, 66878, 243590, 240407, 110120, 90177, 243391, 118256, 186268, 4567, 4602, 92387,
    177003, 42668, 14796, 131448, 287287, 53197, 38064, 67041, 114741, 128582, 114778, 122634,
    93266, 341880, 226692, 122641, 170928, 111630, 271217, 81023, 251833, 13995, 78781, 161331,
    14040, 41996, 210128, 247663, 25003, 148252, 271235, 224482, 176748, 99081, 43056, 163656,
    66461, 282847, 94431, 279875, 281818, 15940, 167235, 300812, 148964, 139684, 94590, 332402,
    341730, 167742, 160090, 298092, 323473, 275450, 210510, 236705, 153383, 71902, 193752, 212630,
    150029, 341309, 305774, 302126, 306044, 304381, 268649, 254573, 259762, 248229, 60716, 158326,
    245613, 7998, 269124, 358852, 18943, 248314, 292253, 318510, 245738, 130770, 174831, 346139,
    164184, 245771, 245814, 303553, 245875, 303102, 335395, 248857, 205171, 125833]
private theorem eq52 : m36 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [37195, 127019, 91345, 232516, 91433, 91476, 98399, 170090, 225901, 63265, 130021, 203619,
    215215, 129867, 219475, 9503, 82051, 27897, 40301, 214892, 111534, 50241, 101101, 164482,
    52556, 41436, 170127, 160589, 76753, 1639, 89394, 120433, 120423, 10982, 170380, 265340,
    89978, 164877, 81132, 188900, 134169, 1931, 57810, 13064, 120879, 189110, 247222, 138950,
    144408, 32512, 316792, 238241, 325515, 15138, 5442, 328292, 17134, 86591, 298428, 141088,
    96362]
private theorem eq53 : m52 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [27481, 37278, 232516, 91433, 89201, 164237, 31052, 48223, 111534, 82051, 214892, 9503, 263182,
    63821, 164482, 22658, 52556, 23182, 219485, 91781, 120177, 41436, 120762, 196621, 31899,
    270341, 76753, 104925, 112241, 89394, 120423, 156076, 128046, 24412, 13050, 120879, 189110,
    186207, 237195, 176919, 210081, 138950, 12737, 202710, 32512, 316792, 162567, 24179, 300690,
    70238, 328292, 259507, 86591, 193863, 284289, 124358, 96356, 39905, 289895, 179582, 150802]
private theorem eq54 : m52 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [75412, 27481, 37278, 48249, 54928, 9365, 200154, 9353, 98399, 164237, 214856, 203619, 9503,
    164457, 23182, 54818, 175469, 23510, 48223, 75631, 100744, 263182, 9915, 63821, 80793, 91781,
    188900, 120762, 196621, 270341, 22668, 76753, 104925, 112241, 24281, 91049, 11119, 156076,
    128046, 2693, 302589, 176919, 210083, 148285, 88537, 122440, 265421, 78561, 50006, 122764,
    333545, 59061, 114971, 24179, 4301, 271261, 300690, 111378, 100481, 328292, 71886, 299904,
    86591, 281722]
private theorem eq55 : m52 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [75412, 37195, 98399, 100684, 75532, 232516, 9365, 63265, 48223, 130021, 111534, 164457, 203619,
    9503, 54818, 52556, 82051, 263182, 27897, 40301, 160474, 9915, 51121, 91049, 175469, 75631,
    23510, 188900, 120762, 214892, 160589, 76753, 120433, 120423, 34302, 10982, 850, 219982,
    81132, 328366, 134169, 252968, 128046, 196621, 24412, 2693, 120879, 302589, 191669, 28536,
    243554, 176919, 66176, 32512, 170885, 177155, 122764, 43752, 24179, 271261, 100481, 200470,
    298291, 299904, 193913, 96362, 39905, 213181, 47099]
private theorem eq56 : m52 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,4,3) (1,0,1) R07.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,4,1) (1,0,1) R07.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,8,1) (1,0,1) R07.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,8,3) (1,0,1) R07.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,4,1) (1,0,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,8,5) (1,0,1) R07.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,8,7) (1,0,1) R07.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,4,3) (1,0,1) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,2,-1) (1,0,1) R07.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done17 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,8,-3) (1,0,1) R07.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,8,-1) (1,0,1) R07.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,8,-7) (1,0,1) R07.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,8,-5) (1,0,1) R07.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,8,-7) (1,0,1) R07.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,8,-5) (1,0,1) R07.union m26 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,4,-3) (1,0,1) R07.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,8,-3) (1,0,1) R07.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,8,-1) (1,0,1) R07.union m31 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,4,-1) (1,0,1) R07.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,2,-1) (1,0,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,8,5) (1,0,1) R07.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,8,7) (1,0,1) R07.union m37 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,8,1) (1,0,1) R07.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,8,3) (1,0,1) R07.union m42 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,8,1) (1,0,1) R07.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,8,3) (1,0,1) R07.union m47 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,4,1) (1,0,1) R07.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,8,5) (1,0,1) R07.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,8,7) (1,0,1) R07.union m52 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,4,3) (1,0,1) R07.union m36 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,2,1) (1,0,1) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 19 29 dirs19 dirs29 (3,3,5) (0,1,0) (1,0,1) R07.union 0 :=
  done0

end Sun273568.Quad.Geo6.R07.PosY
