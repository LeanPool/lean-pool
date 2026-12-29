/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R07Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R07.PosZ
/-- Packed bitset 0 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask0 : Nat := sunMask% [
  "88ff0bf8af8f982ff1a8af81892ff1ffffffaa6f2b882f318cff1199ff11ff3f51aafff7ffffffaa2f63cc",
  "ff5f983f018c2f09ffffffbd3ff1b93fff993ff3d9bff1fd7ff5ffffffbb3ff3dd7ff59d3ff1fffff9ffbf",
  "f1bbbff7ff3ff3f97fffdd7ff7dd7ff5ddfff1g114/aa2fe3ffffffba2ff3baafa3ab2ff3fffffffb3f33a",
  "a2f73bfbfbbfbff33fffffbfffffffa2fe3afafabee7fffba3f63ae2f23ffffffaa2f3bfa2f3fbaaffbbba",
  "fbbeb2ffbffffffee6f7fae2f3fee7fffbbff3bffbf7baa2fffffffffaa2ffbee7fffbf3fbbbf3f3bg114/",
  "ae2f23ffffffba2ff3aaafb3af2ffbffffffaa2fa3aa2f33aeafbbbbff33ff3ff3ae2ff7ffffffaa2f27ee",
  "7ff7bb3f33ae2f23ffffffd9ff11b9ff1f99fff1f9ff9199fff1g11/799fff59dff1199fff1ffff519bfff",
  "5fbff53ffff11ddff5799ff119dff13ffffffc8afa9f92f0fd93ff1d9bf9g13/ef2f23ca2f11cc2f11ffff",
  "ffff7f55ca2ff5f82f47ea2f23ffffffd83f15fc2f05ffffffcd6f45fe6f4fde6ff5fffffffd6ff5ffffff",
  "ee6f77cc6f55cc6f5dddff55ff7f55df7ff5feff67ec6f45ccffc7ddffcfcc6f5fffffffdc6f47fdefcfdc",
  "6ff7dcefc7dd6ff7fffffffe6f67dcff57dc6f57ddff57ffffffde6ff7fdeff7ff7f57dd7f5ffe7f67fc7f",
  "47fffffffd7f55fd7f5fff7ff5fdffd5fd7ff5g13/d7f55fd7ff5fdffddffffddfffffffd7f57fdffddfd7",
  "f57fd7f55fdff55g121/cef4fdc7ff7ccefc5cd6ff5ffffffee7f67ff7f77dd7f55ffffffff7f55fffffff",
  "c6f77eeef77cc7f47de7f45cc6f45ffffffff2f81fb2f0ff96ff1fdaff1fd3ff1fffffffb2f23ffffffff2",
  "fb3fdff57ff3f51fb6ff5f92f43fffffffd7f47f9bf41fd2f21fffffffc6fe5fceffffe6ff7ceefefdd7ff",
  "5ffffffef7f67cc7f77cceffdddfff5ff7f75ce6ff7fd6f67ec6f67ffffffdc7f6dcc6f65ffffffccffc5b",
  "cff8ffffff18cfff1g12/aeffa38cff918fff91ddffd5ffffd5g10/e3adff81ccffc79efff18eff8bfffff",
  "fdf6ffdba2fff9faffdfaaff78b2fffffffffaa2ff7fa2ffd8e2ff5fbfff5ff3ff5g12/be2ff5eefffffa3",
  "ff58e2ff5fffffffe6f45ff3f1ffb3ff7faaf85ff2g10/aff27ff6f55feff5dfbff15fffffffe2ff5fa2f4",
  "7fa2f1dfe7f47fa3f05fe2f27ffffffaf2f23ff2f0f9f2ff18fff818faff3ffffffaf2fa38f2f31af3f119",
  "fff15ff3f518f2ff5ff2f43efeff5cf7f47ff3f019f2f85ffffff8f3f41bf3f4fbf3ff78fbfc58f3ff9fff",
  "fffbfff73df7f55g14/3fd98ffff5ff3fe3afff61ff7f679fbf4f8f3f41ffffff8f6f01ff6f0ff86ff188e",
  "fc3896ff9g12/8a6f11ffffff99ff11ff7f738a6ff5f86f4ff86f81cc7f47ba7f238def0fffffffea2f23f",
  "f3f3fff2fffebafa3ef2ff3ffffffea2fabea6f33ef2f73fbff33ff3f73ee6ff7fa6f63ea2f63ef7f67fab",
  "f23ee2f23fffffffc2f1fffffffb82fffb8bf8fdd6fffffffffba2f2fffffffdc6f5f99ff1fffbfdf9a2ff",
  "ff8ff4fba2f3fdcffcfdc7f4g13/"]

/-- Packed bitset 1 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask1 : Nat := sunMask% [
  "ffffffffbg17/bg25/bfffffbg49/bfbg15/ddg18/bg57/ddg118/afeg16/effffafag11/bg34/e6g10/ef",
  "ffffe3g41/7g10/eff7g44/effffff7g341/afafffbg29/afag33/6fcg15/3f9fffffeg32/dg22/dfffdff",
  "fff5g25/dcfffffdffcfdg19/eg10/cg17/eg29/eg18/7ffffe7fffff7g249/ef6g47/7f7ffffffffeffef",
  "feffffff6g11/bfbfffeg31/bg11/bg21/eg13/efffbf7fffeg117/efffefbeg10/ddg28/cfffffffffdg1",
  "7/efffffffddffefffffffbeg34/eg12/eg47/eg24/eg19/cfffbg13/2g33/ef4g11/6fffff0fffeffffff",
  "fffbf3g15/dfffdg29/9g33/7f7fff3f9fff7fdfffffffag17/dfffff8g41/ag41/ef6fafffefffffffffd",
  "cffefcdg32/bffffffffeffffff6fffffffffdfff7fffffffddefefffffffefafafffbg13/efefag31/bff",
  "fffffeeg23/eff6fffff6g115/"]

/-- Packed bitset 2 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask2 : Nat := sunMask% [
  "ffffffffbg17/bg31/bg49/bg215/afeg21/bfbg46/e6g10/effffff3g41/7g10/eff7g44/eg348/efffff",
  "bg67/dg15/bf9g61/dg35/dfffffffffdg21/eg28/eg29/eg18/7g353/eg65/eg19/7g127/beg76/dfffeg",
  "43/eg109/bg47/efeg11/6fffff3g13/bg51/bg33/7f7fff3f9g13/bg23/8g41/ag41/efefefffeg15/edg",
  "32/bffffffffeffffffefffffffffdfff7g27/bg13/efffbg31/bfffffffeg27/7g121/"]

/-- Packed bitset 3 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask3 : Nat := sunMask% [
  "ffffffffbg17/bg25/bfffffbg49/bg18/dg198/eg16/effffbfbg46/eeg16/eg101/eg348/afefffbg29/",
  "bfag59/eg32/dg59/cfffffdffcfdg102/eg256/efeg58/effeffeffffffeg83/eg13/efffffffffeg123/",
  "beg11/dg125/eg72/eg19/cg17/ag33/efeg11/efffffdfffefffffffffbg21/dg29/bg41/dfffffdg73/a",
  "g157/bg15/efag39/eeg23/eg124/"]

/-- Packed bitset 4 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask4 : Nat := sunMask% [
  "ffffffffbg17/bg25/bg55/bfbg15/ddg18/bg177/afeg16/effffbfbg46/e6g10/effffff3g41/7g10/ef",
  "f7g44/effffff7g341/afafffbg29/afag33/6fcg15/3f9fffffeg55/dfffdg41/dfdg48/eg29/eg372/eg",
  "65/eg13/efffff7fffeg123/beg10/ddg56/eg11/eg43/eg12/eg72/eg19/dfffbg47/ef4g11/6fffff1ff",
  "fefffffffffbg51/9g35/7fff3f9fff7fffffffffag17/dfffff8g41/ag41/ef6fafffefffffffffdcffef",
  "cdg32/bffffffffeffffff6g13/7fffffffddefefffffffefag23/bg39/eeg148/"]

/-- Packed bitset 5 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask5 : Nat := sunMask% [
  "ffffbbffbg11/bffbffbffbfffffffbffbbfbbg13/bffffffffbg33/dffffffffbffbb9bfffffffffd9fff",
  "bg12/bbbfffddfffdfffff9g13/bbg28/dg118/afbffbg12/bbbffbaf3ff3fffffffbffffafbffbg25/a7f",
  "f7bfbfffee7ffffb3ffffeg10/ef7f7g13/bbafbbff3fffffffffeeff7faeag33/bbffffeeffffff3fbg12",
  "1/ef6f6g13/efefffef6g10/effe7eeeffffeffffffff7fffffffee6ff7ffffffff7f7fee7g10/e6f67g11",
  "4/efafbbfbbfbg25/efaffbdbff9bg18/eb6ff7ff6fdffb7ff7g26/7g23/eg41/7ff7ffffffff7ff7g14/e",
  "g13/7ffdefefffffffddefcfdf6ff7fffffffeff6ffdffdfdcffdfffff7fffffffde6ffffdffffffffdfff",
  "7f7ffffffffd7f77g332/bfbbffef2ffffffffdaffbffbff9fffffffbff3g11/bbffff7g12/5f9efcfffff",
  "fffdff67f9fffffdeg11/6feffcefffffffffefffeg18/7ecg35/dg12/7ffffcefedg12/beg10/cg17/aef",
  "ff3feff9bffff99dg22/7bfff9deeffe7fffffffeg16/beg16/ag11/aag45/5g26/efffffff3fffffffffb",
  "f9fffbg17/effdfefffdg17/5fa6f47fbff1dfeff67fb7f3fff6f67ffffffbfafffffff3g11/bf9fag25/9",
  "fdg11/9f3g17/7f7fffff9g13/afbf6bbfbfefffffffdfffdf8f3ff9g10/73dfffddg18/cffff5ff7fe7bf",
  "ff7fff7fffffbfdffffff5ffffffefef2bffefffffffffcdefefeffff9g12/dfffb9ffffffdfffbfffffff",
  "deeff5fffffffdffb5fdff77ffffffddefeg119/7g19/dg12/eg10/dfffdfdfff7fffffffdffffffcff4g1",
  "4/dffdg13/"]

/-- Packed bitset 6 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask6 : Nat := sunMask% [
  "ffffffffbg17/bg31/bg51/bg35/bfffddg172/ag23/bf3g15/bfbg29/7fffffbffffe7fffff3g52/eff7f",
  "efeg40/eg348/efffffbg29/ag37/dg146/dg29/eff7fffffdg19/de7g13/dfff7f7g345/bfffffeg17/bg",
  "13/bg11/bg21/efcg39/eg13/eg19/eg72/eg38/9fffffffdg30/effeg43/eg109/bg46/eff5fffffdffef",
  "f6g19/bfeg49/9fdg13/3g17/7f7fffff9g13/bg23/8g17/dg23/cg11/bfffffff7g21/efefefffeg15/eg",
  "17/dfffbfffffffdfffbfffffffdeg11/dffbfffff7g185/7g14/eff6g31/"]

/-- Packed bitset 7 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask7 : Nat := sunMask% [
  "ffffbg32/bfffffbg23/bg256/ag23/bg17/bg35/bfffffeeg22/eg18/bffbg13/eeff7fbg35/bbffffeef",
  "fffffffbg373/efffffdbff9g19/ebg152/7g35/7ffdffdfddffdg13/dg15/dfffff7g347/bg35/3g11/bg",
  "32/dff6ffdg20/eg13/efffeg20/cg35/dg46/eg17/aefffffeff9fffff9g32/effeg43/eg105/bg26/eg2",
  "9/bffdffeff6g19/bg23/dg27/9fdg39/9g13/bg23/8g17/dg35/bg53/eg17/dg23/deg11/dffffffff7g1",
  "31/7g19/dg12/eg10/dfffdfdfff7g32/dffdg13/"]

/-- Packed bitset 8 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask8 : Nat := sunMask% [
  "g324/ag23/af7g58/effffff7g15/ef7g23/7g10/eff7g44/effffff7g343/bg33/eg29/7g184/eff7ffff",
  "fffdfffdfffff7ffffffffe7g17/7f7g613/dg30/effeg43/eg12/eg158/6fffff3g13/bg51/9fdg31/7f7",
  "fffff9g13/ag23/8g41/dg41/efffag17/efeg29/dfffbfffffffdeg20/7g235/"]

/-- Packed bitset 9 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask9 : Nat := sunMask% [
  "fffffbg23/bfffffffbffbg26/bg256/affffbg18/affff3fffffffbffffbffffbg30/bffffffeg22/efff",
  "7g31/eeff7g44/eg130/efff6g19/eg15/effffffffeffffffff7g26/eg135/bg30/effffffbfffbg18/eb",
  "g11/bfff7g136/7g17/eg14/eff6ffdffdfdcffdfffff7ffffffffeg14/dfffff7g383/7g17/7g26/dff6f",
  "fdg160/affffffeff9bffffbbg24/bfff9dfeffeg43/ag11/aag45/5g73/eg29/bff5ffeff6ffbg16/bg23",
  "/9g27/9fdg39/9g13/ag23/8ffff9g10/7fdfffdg31/bfff7g11/dg37/eg17/dfffb9ffffffdg11/deg11/",
  "dffb5fdff77g130/7g19/dg12/eg10/dfffdfdfff7fffffffdg24/dffdg13/"]

/-- Packed bitset 10 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask10 : Nat := sunMask% [
  "g19/eefefff6g11/7g13/bfffffffff7f7g20/eff7ffeff6g13/bf7g16/dffffff7g11/7fffffffffbg47/",
  "ddg118/aeg17/eefefafeg15/aeff7fbfffffffff7g14/e6g10/efffffe7f6g14/eg18/efffff7g16/eff7",
  "g11/7fffff7g20/effffff7g123/afffag14/eefffafeg13/bfbfffbfefefffbfffbfffffffeeg17/eg10/",
  "beefeg26/dfffffdg17/dffffffffbg23/7g20/dg14/ag35/bfffff3fffefbg11/7fffffffff6f6g15/7f7",
  "fffffefffffffef7ffffeg17/dg14/7ffcff7fffefffdfffffff7f7g20/cfffffdffffdd6g10/eg41/dg10",
  "/dg12/eg23/eg239/eg12/efeg17/7fffff7g17/7fffffffff7f7ffffffffeffeffe7fffff6g13/eg15/eg",
  "19/7fffffffffeg23/ef7g11/efffff6fffeg117/eeffeg14/cg22/cfffbfefffffdg21/eg11/eg21/7fff",
  "bg12/effffff6g11/7ffffeffffefeg11/7g29/7g35/efefffeg19/7g11/3g15/ef6g11/6fffff6fffefff",
  "ffffffbfffbg17/eg17/bf9fff3fbfffbf9fff3g29/6fff7fef9fefffffffffag23/8g15/7fdfff7g19/ag",
  "27/eg13/ef7g16/cefffcdg17/eg10/dfffffff7ffffeffffff6g10/dfffffe7fffddeg29/efffefeg11/7",
  "fffeeg18/7fffeeg23/effffff6g117/"]

/-- Packed bitset 11 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask11 : Nat := sunMask% [
  "g204/ddg142/efeg47/eg16/eg101/eg461/eg17/dg59/cfffffdffffddeg418/effeffeffffffeg13/eg4",
  "5/eg23/eg13/efffffefffeg355/eg35/bg15/efeg11/efffffffffeg61/bfffffbg37/dfeg75/eg173/ef",
  "eg39/eeg23/eg124/"]

/-- Packed bitset 12 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask12 : Nat := sunMask% [
  "g52/bg55/bg18/dg76/ddg118/ag18/effffag48/e7g10/effffff7g41/7g58/effffff7g379/bg33/6feg",
  "15/7fffffffefffffffff7g37/7g13/dg41/dfeg63/dg12/eg368/eg45/eg23/eg13/efffff7fffeg136/e",
  "g28/efffffdg21/eg11/eg38/eg110/eg51/ef6g11/6fffff7fffeg61/bfffffbg39/efffffffffag23/8g",
  "83/ef7g16/cffffcdg28/dg12/effffff6g10/dg10/ddeg225/"]

/-- Packed bitset 13 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask13 : Nat := sunMask% [
  "g26/eg64/effeg109/ddg119/eg20/efefeg47/eg16/effeg651/eg10/eg413/effffffeg13/eg45/eg23/",
  "eg19/efffeg118/eg132/eg21/efeg79/eg51/efeg21/eg31/eg29/bfffffbg35/eg253/efeg71/eg117/"]

/-- Packed bitset 14 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask14 : Nat := sunMask% [
  "g26/7g11/7g23/7f7g29/7g15/7g23/7g11/7g57/ddg118/eg23/eg84/eg83/eg130/efffeg19/efeg13/b",
  "fffffffefefffffffbg39/efeg32/dg17/dffffffffbg44/dg50/bfffffffffefbg11/7g29/7fffffeffff",
  "fffff7g37/7g21/7f7g33/6g10/eg41/dg23/eg368/eg35/7fffffffffeg37/efffffffffeg117/eeffeg3",
  "7/dfffffeg39/eg21/7g23/6g21/efeg83/eg61/6fffffffffeg61/bfffffbg29/eg19/eg39/7fdg389/"]

/-- Packed bitset 15 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask15 : Nat := sunMask% [
  "g22/d5bf7ff3ffffffbfff3bffffff9fff93ffffffff7f5fbffff7g12/dfffffbf7f17dfff5dffffffbf7f",
  "f3bg11/ddfffdff7ff5ffffffbffff3dd7ff5ff7ff1g17/7g12/dd7ff7ffffffddfffdg114/affff7g13/e",
  "fff7af7g15/af7ff7g37/effffff7ff7g14/7f7g15/efffefefffffffffeeff7feeff7g20/eg17/e7fffff",
  "7g123/afffabg18/afefffffffffafffabbfffbbafefbbbfffbfffffffefeg27/efefeg11/33bg12/dffd5",
  "fffff7g11/7ffffffbdff19bfffffffff5ffffff7g16/5fbfffb9fdff57ffffffeeffabffefffffffffddf",
  "fdg13/efefabceef91cc6fddg10/dfee6ff7g19/d7f95fcefcdffffffff7f7g24/dffffffefef7fffffffd",
  "fff5ddfffffff7f5fff7g15/dfffcfffffffcf6f5ffffffffeff6g13/dfffeg14/eff67fdff5fdcffdffff",
  "f7ffffffffefff7g16/7fffff77fcff47g332/7fefffeg10/defffff7g11/ef7fffffffff6fffffff5ffff",
  "fffff7g16/d7f4ffdffdffd6f6g121/bg16/7g12/afffa38eff93cffff1dfffdfffffdg19/dcffc7ffffff",
  "ceg12/7fffbfeg17/6fffffffffaeefffff6fff8f6ffdffffffff7g29/7ff5g16/67g16/c5ffeg17/eff5f",
  "ffffdg17/7g16/4fffffddffeff7g11/3g16/e7fffff3ffffffffefa3ffffb1ffff91ffff9fffffdfff6ff",
  "7g14/7fe7ffff91ff6ff5ffffffaffff3bg11/dfffd58f7ffdg10/73df7f57g14/7fdfdg19/7f6fbfffdff",
  "fff7fffffffef7f67g12/dcefcfcf6ffdg13/e6f77ffffffdfff5fffffffce6ff7g12/dd7ff7ff7ff7cdef",
  "cg116/eg22/dg11/beg10/dcffff9g11/9g17/ddfffffdg16/"]

/-- Packed bitset 16 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask16 : Nat := sunMask% [
  "g52/bg55/bg17/ddg16/bfffffddg53/dg118/ag18/effffaf7g15/ag42/effffff7g35/eg19/7feeff7g3",
  "8/effffff7g123/efffeg19/efeg21/eg17/eg31/efeg119/ag35/bfffffdfffffdg15/7g23/7f9fffffef",
  "ffffffff7g45/dfffdfdg13/7g27/dfefdg25/dg21/7ffdff5fdfffffffff7ffffffffeg20/7g11/5g339/",
  "eg11/eg19/7g17/5g29/efffffdfffef7g161/9fffffffdfffdg29/effffffffeg16/bg29/bg93/dg65/6f",
  "ffffdfffeg61/9fffff9fffffffff7g25/9fff6fffffffffag17/dfffdf8f7g13/7fdfff5g19/dg27/dg13",
  "/ef7feg13/dcefefcg29/dfff7fffffffde7g16/dg10/ddefeg223/"]

/-- Packed bitset 17 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask17 : Nat := sunMask% [
  "g23/dfffff3g23/bg46/5dg11/bg12/ddfffdg12/bfffffddfffdfffffbg43/dfffdg114/bg23/af7g15/a",
  "f7g47/7g17/7f7g15/eg15/eeff7g44/effffff7g147/efeg13/efffffffeg17/efeg152/bg30/efeffffe",
  "fffbdeg16/ee6g41/7g33/efeg29/7g29/eg13/7g13/dfffeg14/eff6ffdff5fdcffdfffff7ffffffffeg2",
  "0/7ffffffffdff67g350/eg19/7g17/7g26/dff6ffffffffdef6g151/afffff9eff9bfffffbdg30/effc7f",
  "ffffffeg46/aeg10/8g46/dg34/ddg64/4g12/7g92/7g21/bffffbg12/dfffff8f7ffdg10/7fdf7f5g39/7",
  "f7g37/dcefffcfeg27/dfff7fffffffdeeg16/dfff7fffffffdeg141/dg12/eg10/dfffffdg11/dg18/dff",
  "fffdg16/"]

/-- Packed bitset 18 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask18 : Nat := sunMask% [
  "g23/5bf7ff3g18/bffffbffffffff7f7fbg29/dffffdffffffbf7ffbg12/dffffdff7fffffffffbfffffdd",
  "fff7fffffbg42/ddfffdg114/ag18/efff7ag22/7g47/7g32/efffefeg15/eeg41/eg130/afffebg18/efe",
  "fffffffffbfffbbbffffbefefffbfffbg39/efeg11/bbbg12/dfff5fffff7g11/7ffffffbfffbfbfffffff",
  "ff7ffffff7g23/9fdg50/bbfffff1ffeg20/7g28/efffffffff7g37/7g21/7f7g33/6g10/eg16/dg21/7ff",
  "dg14/7ffffffffefff7g16/7ffffff7fffff7g334/eg15/eg19/7fffffffffeg37/efffffffffefeg138/7",
  "g17/3fffff3g40/effffffffeg12/7fffbg19/6fffffffffbg11/efeg44/7g16/eg18/5g23/5g23/7g16/6",
  "ffffffdfffff7g11/bg17/7fffff3g11/7fffff1fffffbg17/7g23/5ffeff5ffffffaffffbg12/dffff58f",
  "7ffdg10/73dffff7g14/7fffdg365/"]

/-- Packed bitset 19 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask19 : Nat := sunMask% [
  "g23/dfffffbg22/bbg47/dg12/bg11/dffffdfffffdffffffbfffffddg53/dfffdg114/bg23/ag107/eg42",
  "/eg17/eg130/bffffbg18/efeg13/bfbfffbbafffbg168/bg13/dg23/efff9g19/eg136/efeg52/dffffdg",
  "18/eg32/eg428/dg161/eg53/eg16/bg19/efffffffffbg11/8g46/dg35/dg71/dg110/efffffffffbffff",
  "bbg11/dffffd8ffffdg12/dg83/dcefffcfeg16/eg10/dg11/ceg28/efeg225/"]

/-- Packed bitset 20 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask20 : Nat := sunMask% [
  "af410aafaff02f8f8faf9980ff210ffffff82f41ffaf05006f092f2f01f22f23202ff10ffffff57ff5562f",
  "410cff81066f5544ff55fc8ff00aaff2e99fff888ff8cffff10ffffff88ff4fdcff64ffff4288ff5faeff2",
  "2faff22ffffff99ff31a8ff01f8ff00ecff44cfff46g108/02f260fafa2600f8f999f9ac0ff030ffffff88",
  "f62f3ff02014f023a0ff3f33f333g12/11ff7120f22064f464f4f46c4ff46600f00066ff6602f8f898fd88",
  "g12/80f40fffffff04f01202f01f22f22a00ff08ffffff11ff11a8f8882ff22264f5454ff44744f4c4f2f2",
  "a62ff8f98ffb880ff090g12/10f08004f082f0f49f23f3a200ff80ffffff95ff91a0f1c400f0b064f4c44f",
  "f4f600f02022fff600f8f888f9a80ff0b8g12/11f02004fc2a00f03f3ff37300ff22ffffff11ffb120ff60",
  "11f1ffffffff4ff666g109/0f8f233f3f700f8f8ffffff9ff9f1ffffff8ff4fff0fff044f4f688f8fff2f2",
  "f220fff4ffffff11fff120f0f0ffffff64f4f44ff4f6affe222ff62e2ffffaffffbbaffefaffffffeffe6f",
  "ffffff2ff6222ff6ff7ff73fffff23ffffffbfffbb2ff7f2ffffff6ff666ffffff20f80fa2fa362ff8f899",
  "fb99ffff14ffffffa0fd0f10f8008cf89a22fa3f66ff6600ff20ffffff9fff9922fc0800f80f6cff444ffc",
  "46f5f11f3fff3f1ff9ff9df99ffff11fffffffb7f73f15f11f15f11f15f11f77f33g19/75f11f15f13f75f",
  "55f7ff77f51f11162f22762fefbccf9f95ff119ffffffc0f40f54f08344f40340f01fffffff40fff1fffff",
  "f51ff1160f10155f53164f4454ff447g108/02ff0822f22e00faf88ff9c81ff11fffffff80f40f10f00cf4",
  "f00a00f05f2aff2af4ff4cg12/2ff00c11f119e4f44f4fff4e64f5442af33620f9fc88fbc8g12/c0f70f1f",
  "f100ffffff0ff11f22f32211ff11ffffff11ff11ffffff00f10864fd444ff5469bf11f2fff2e0ff8f8cbf9",
  "fag12/a2f42f12f818fff00a0aff1f2afa3a03ff08ffffff93ff5966f44ff2f00fe6f44c4ffd4ef4f44433",
  "f3ff00f8f8ffffff0ff07fffffff82f44f1ff4400ff04f00f85f22f3ff1fff53ffffff55ff5528ff4200f0",
  "5164f4444ff446f2ff41f2f226f2f8fafbff99fff010fffffff3f62ffffffff6f2faf6f4fff2ff22ffff44",
  "fffffff3ff11f2f200f2f0f0f6ff56ffffff21f01222f23644fcfceafbba0ff012ffffff80f41fffffff04",
  "f21380f01f22f23200ff10ffffff11ff1164f4f400f01064f4f44ff5f60ff081aff2f69ff9fb8ff98c0ff0",
  "f0ffffffcff42f1ff1110ff10g10/222g12/1fff312ff33afffffffff5f5ffff66ffffffabfaae00f9ff89",
  "f9880ff0ffffffff82f41f10f0008cf88e04f85fffffff88fff0fffffff1ff1131f111fffffffcfecccffe",
  "ceg108/80f04822f26e00f8f8ffffff1ff159ffffff82f44f13f1fd04f84a00f15f22fa6a08ff48ffffff1",
  "1ff5931ff5900ff4c66ffcf4ff44e"]

/-- Packed bitset 21 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask21 : Nat := sunMask% [
  "2f410aafaff02f8f8faf9980ff210ffffff82f41ff2f05006f012f2f01f22f23202ff10ffffff57ff5562f",
  "4104ff01066f5544ff55fc8ff00aaff2e99fff888ff8cffff10ffffff88ff4fdcff64ffff4288ff5faeff2",
  "2faff22ffffff99ff31a8ff01f8ff00ecff44cfff46g108/02f260f2f22600f8f999f9ac0ff030ffffff80",
  "f62f3ff02014f02320ff3f33f333g12/11ff7120f22064f464f4f46c4ff46600f00066ff6602f8f898fd88",
  "g12/80f40fffffff04f01202f01f22f22a00ff08ffffff11ff11a8f8882ff22264f5454ff44744f4c4f2f2",
  "a62ff8f98ffb880ff090g12/10f08004f082f0f49f23f3a200ff80ffffff15ff9120f1c400f0b064f4c44f",
  "f4f600f02022fff600f8f888f9a80ff038g12/11f02004f42a00f03f3ff37300ff22ffffff11ffb120ff60",
  "11f1ffffffff4ff666g109/0f0f233f3f700f8f8ffffff1ff1f1ffffff8ff4fff0fff044f4f688f8fff2f2",
  "f220fff4ffffff11fff120f0f0ffffff64f4f44ff4f62ff6222ff62e2ffffaffffbbaffefaffffffeff66f",
  "ffffff2ff6222ff6ff7ff73fffff23ffffffbfffbb2ff7f2ffffff6ff666ffffff20f80f22fa362ff8f899",
  "fb99ffff14ffffffa0fd0f10f8008cf89a22fa3f66ff6600ff20ffffff9fff9922fc0800f80f64ff444ffc",
  "46f5f11f37ff3f1ff9ff9df99ffff11fffffffb7f73f15f11f15f11f15f11f77f33g19/75f11f15f13f75f",
  "55f7ff77f51f11162f22762fefbccf9f95ff119ffffffc0f40f54f00344f40340f01fffffff40fff1fffff",
  "f51ff1160f10155f53164f4454ff447g108/02ff0822f22e00faf88ff9c81ff11fffffff80f40f10f00cf4",
  "f00a00f05f22ff2af4ff4cg12/2ff00c11f11964f44f4fff4e64f54422f33620f9fc88fbc8g12/c0f70f1f",
  "f100ffffff0ff11f22f32211ff11ffffff11ff11ffffff00f10864f5444ff54613f11f2fff2e0ff8f8cbf9",
  "fag12/a2f42f12f018fff00a02ff1f22f23a03ff08ffffff13ff5966f44ff2f00f66f44c4ff54ef4f44433",
  "f3ff00f8f8ffffff0ff07fffffff82f44f1ff4400ff04f00f05f22f3ff1fff53ffffff55ff5520ff4200f0",
  "5164f4444ff446f2ff41f2f226f2f8fafbff99fff010fffffff3f62ffffffff6f2faf6f4fff2ff22ffff44",
  "fffffff3ff11f2f200f2f0f0f6ff56ffffff21f01222f23644fcfceafbba0ff012ffffff80f41fffffff04",
  "f21300f01f22f23200ff10ffffff11ff1164f4f400f01064f4f44ff5f60ff0012ff2f61ff9fb8ff98c0ff0",
  "f0ffffffcff42f1ff1110ff10g10/222g12/1fff312ff33afffffffff5f5ffff66ffffffabfaae00f9ff89",
  "f9880ff0ffffffff82f41f10f0008cf88e04f05fffffff00fff0fffffff1ff1131f111fffffffcfecccffe",
  "ceg108/00f04822f26e00f8f8ffffff1ff159ffffff82f44f13f1fd04f04a00f15f22f26a00ff48ffffff1",
  "1ff5931ff5900ff4c66ffcf4ff44e"]

/-- Packed bitset 22 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask22 : Nat := sunMask% [
  "ffff1bg13/bffdbg13/3ff3ffbff5bfffffbffff3ffffffffbg14/57f7ff5fffff9bg228/0ffff9g12/ddf",
  "fff0ffff5ffffffaeffff3ffff99dfffbg24/bffffda6fffb7dfff5ffffff7ffff72fff3bg13/bffbbg12/",
  "e6ff7g37/3bff3feeffff3fffbbffffff7g113/6fff6bg12/abfffb2g17/3fff7bfefffb7fff7fffffffae",
  "g10/3bffffaaff6bg12/7g118/bg18/dffffdffffffcffffffbfff9dg17/6bg11/9fff7g18/7ffff7g36/e",
  "fffefffffffefffef7g29/effff7g18/7fff1g13/d9ff9bfffff5ffffffbbff3ff9ff1f9dff9b7fff3ffff",
  "fff1bg10/bfff9dffffff99ff9fffffff7g333/5dg17/bg13/1ff3ffffffffdff9bffff7g29/2ff1fff9g1",
  "6/edg12/ebffeg14/bffbfbfffb9ffffff7fffbg19/b9ffbdffffff3fffbdg30/cg17/a6fffffeffbbffff",
  "8bg12/dg11/bfffdde6ffcff7g21/dg18/eg23/cfffffdg24/dfff5ffffffd7g15/7ffff4g17/9g26/eg32",
  "/1ffaff0ff3g16/2g21/bf0g15/bfffffffbfff9fdfff3g19/3fffffefffffffff1g13/2fff8dg12/8fff8",
  "f1ffff5ffffffdfff3f5fff5d9fff8g25/7fff37ffff7g18/7g24/eg11/d7ff7fd7ff7dccffffdg11/ceg1",
  "1/dff75f5ff75g130/6g19/dffffdffffffdeff7fffffffdfffcf5g12/eg10/7dff5dffffddd5ffddfffff",
  "f7fffff"]

/-- Packed bitset 23 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask23 : Nat := sunMask% [
  "ffffbg32/bffbffbg23/bg256/bffffdg18/bg11/eeffffbffffdg30/bfffffeeg22/3g18/bffbg13/eeff",
  "7g37/bbffbfeeffffffffbg139/efffffeg24/effffffff7fffffffeeg11/bffffeeg166/effffffbg22/6",
  "bg11/bg80/ef7g53/7fff7g17/bffffff7g10/3ffdffbffdffbfffffbfffffff7g15/bffffffffdffbg341",
  "/7dg31/5ff7ffffffffdffbfffff7g29/7ff9g21/dg12/efffeg103/eg17/a6fffffeffffffffag25/bfff",
  "ffe6ffeg24/dg18/eg105/bg26/eg35/eff6ffbg16/7g21/bf6g27/bg31/efffffffffbg13/3g23/3ffff7",
  "g10/7ffffffdg84/eg22/dg19/eg11/dffffffff77g130/7g32/eff7g11/eg14/eg23/dg16/"]

/-- Packed bitset 24 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask24 : Nat := sunMask% [
  "ffff7g32/7ff7g17/7g26/7g238/bffffdg13/dffffag11/aefffffffffdg30/bfffffaeg22/bffffbg30/",
  "eeff7g38/bffbfeeffff7fffbg126/bg18/eg28/bffff7g20/bffffeffffbg131/bg30/eg30/bg11/bg80/",
  "ef7g57/7g14/dfffbg16/3ffdffffffffbbffffbfffffff7g15/bg11/bg341/7g32/5ff7g11/bfffff7g54",
  "/dg13/bg17/bfffffffffdg10/bg19/bfffbfffffffbfffbg31/eg17/e7fffffeffffffffeg31/e7g27/dg",
  "73/dg50/bg62/ag22/7g21/bg29/bg31/efffffffff3g13/3g23/3g15/3ffffffdffffag29/bg62/7ff7ff",
  "ffffdg18/eeg11/dfffff5fffdg163/eg14/eg36/dg18/"]

/-- Packed bitset 25 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask25 : Nat := sunMask% [
  "g37/7ff7g42/7ffff5g235/bffffbg18/ag11/eeffffbffffbg30/bfffffe6g26/7g31/e6ff7g43/eeg135",
  "/bg18/eg17/bffffbfffffbffff7g19/bbffffeg136/bg30/effffffbfffbg18/ebg11/9fff7g76/eg59/5",
  "g35/7ffdffdffdffdfffff7g23/dffffffffdffdg341/5dg31/5ff7g17/7g29/6g24/dg73/dg15/dg48/ef",
  "fffffeffffffffeg30/de6ffcg24/dg18/eg58/5g46/9g26/eg32/5ffeff4ffbg38/bfeg15/bg11/9g31/e",
  "fffffffff1g13/bfffdg19/bffff7g10/7fffffddg34/77g48/eg22/dg18/eeg11/dff75f5fff7g130/7g3",
  "2/eff7g11/cg29/7fffffdffdffdg13/"]

/-- Packed bitset 26 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask26 : Nat := sunMask% [
  "g58/7g265/3g23/2g11/aeg40/bfffffa6g22/bffffbg30/e6ff7g43/eeffff7fffbg126/bg18/eg28/bff",
  "ff7g20/bffffebfffbg131/bg30/eg29/6bg11/9g64/efffeg13/7g29/eg52/7ffffffbfff3ffdg14/3fff",
  "ffff3bg10/bfffbdffffffb9g344/7g32/1ff3g11/bfffff7g54/dg13/bg38/bg23/bdffffff3fffbdg48/",
  "effffffeffffffffeg31/e6fffff7g21/dg18/eg58/dfffffff7g38/bg62/efffff3g16/7g21/bf7g15/bg",
  "11/bfffff3g25/efffffffff3g13/3ffffdg12/bfffaf3ffff7g10/3ffffffdffffag29/bg49/eg12/7g28",
  "/eeg17/7g167/eff7g11/eg38/dg16/"]

/-- Packed bitset 27 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask27 : Nat := sunMask% [
  "ffff7dg17/eg13/7ff7g12/6g10/76g17/df7fffcfffffdg10/7g217/3ff3g15/dfffe2ff7ffffffffaeg1",
  "0/3ff7f7g24/bfffffa6fffeg12/7ff7f6bffbfbffffffabfbfbg18/e6f7ffffffff7ff3b37fffffabfbbb",
  "g13/bffbfeeffff7fffb7ffffff7ff7g17/bfbbfffbbbg23/bfffbbfffffffbfff3g18/b1g16/7ffff7fff",
  "bf9g13/9fffbeff7g19/dfffffafffbfffff3fbg13/dfffdedfff9g17/eg113/bffffffa9fff8ffffffbg1",
  "1/effffffdfffcfffffefffffffbfffab9g10/b9fffdadfff8g17/ebffffbffffff2ffffag18/efffeffff",
  "fffbff72a7fffff7ff73g13/bfffbfaffffag30/3ffffff9fffbg12/bfff3ffdg16/7fff77fdg10/bfffbd",
  "ffffff3fff7fffffff7fff77g111/bg14/eg17/efffbfffffefffffag13/eg15/bg11/bg11/eg109/7fff7",
  "fffffff21ffffag18/1f73g10/7ffffffff2bff2ff7g16/bg21/ef7ff7fdfffffffffbfcfdfffag13/cfff",
  "ffffffefffffffffbff3ef3bg13/bdffbdffffff3fffbdg30/eg17/e7f7fffefffffff7fffffffffefffff",
  "7g16/e7g20/efffff7dffffff65fffcffffff6ff7g18/ecffffff7g11/7g12/dfffdg10/7fffffff7fff6e",
  "ffff7ffffffffbfffffbffbg28/bg33/eg25/77ffffffff7fffffbffbg17/bg10/33ffffbg24/bg11/3g13",
  "/3ffffdffffffbfffffafffaf3g15/3ffffffdffff2g11/27g16/bdbffffeg16/77g12/e7g22/e6f77g12/",
  "eg12/eeg17/7g21/eg121/5g10/7ff7ffffffffeeg10/7ffffeffffff7eg27/dfffffdffffff7ff7fe"]

/-- Packed bitset 28 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask28 : Nat := sunMask% [
  "ffff7g319/bg18/dfffeag11/aeg40/bfffffaefffeg17/ebffffbg30/eeg14/bbg25/bffbfeeffff7fffb",
  "7ffffff7g27/bbg28/bbg31/3g16/7ffff7fffff9g18/eg22/dfffffag25/dffffeffff9g131/bg30/eg10",
  "/efffffeg13/bg11/bg27/eg40/eg11/ef7g34/eg37/dfffbg12/bfff3ffdg34/bfffbfffffffbg11/7g32",
  "9/7fff7g13/ag94/dg13/dg27/eg34/bg11/bdg49/7fffffeg40/e7g152/bg62/eg41/bffbg29/bg41/3g1",
  "3/3g17/efffff3g15/3ffffffdffffag29/bg24/7g37/7ff7g25/eeg17/7g167/eg15/eg35/dfffffdffff",
  "ff7fffff"]

/-- Packed bitset 29 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask29 : Nat := sunMask% [
  "g106/7g217/bffbg19/eag11/aeg40/bfffffaeg21/ebffffbffffffaffffbg18/e6g15/7g30/eeffff7g1",
  "1/7g20/bffbfffbbbg27/bg32/3g16/7ffff7fffbf9g21/7g19/dfffffffffbg21/dfffffdfff9g131/bff",
  "ffffb9fffbffffffbg18/dfffcg19/bg10/bdffffaffffag17/ebffffbffffffaffffag18/efffeg10/7ff",
  "7g29/affffag30/bffffff9fffbg12/bfff3ffdg34/bfffbfffffffbg11/7fff7g112/bg14/eg17/efffbf",
  "ffffefffffbg13/eg15/bg11/bg11/eg109/7fff7fffffffafffffag32/7g59/7fdg11/dfdfffbg58/bg11",
  "/bg50/7f7fffeg185/bffffffffbg28/bg33/eg26/7g47/7g41/7g13/3g23/3g15/3ffffffdffffbg29/bg",
  "23/77g12/eg23/e6g28/eeg161/dg10/7ff7ffffffffeeg51/dg15/7ff"]

/-- Packed bitset 30 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask30 : Nat := sunMask% [
  "fffffdg47/7g35/dg234/3g22/e2g11/aeg40/bfffffa6fffeg12/7ffff6bffffbffffffag23/e6g10/7ff",
  "ff7g30/eeffff7ffff7ffffff7g23/bfffbbg28/bg32/1g16/7ffff7g19/9fffbeg22/dfffffeg25/dffff",
  "effff9g17/eg113/bffffffa9fffaffffffbg11/effffffdfffcfffffeg12/b9g16/adfff8g17/ebffffbf",
  "fffff2ffffag18/efffefffffffbfffbf7g23/bfffbfaffffag54/bfff3ffdg23/dg10/bfffbfffffffbg1",
  "1/7fff7g145/efffbfffffefffffbg13/eg15/bg11/bg11/eg109/7g11/3g27/3g43/bg28/dg11/dfdg17/",
  "dg41/dffbfffffff7fffbg50/7fffffeg23/7g17/7g143/bffffffffbg62/eg74/7g41/7g13/3ffffdg16/",
  "af3g15/3ffffffdffffbg29/bfbffffeg16/77g12/e7g22/e6g28/eeg161/5g10/7g11/eeg15/eg35/dg12",
  "/7ffffe"]

/-- Packed bitset 31 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask31 : Nat := sunMask% [
  "fffffdg59/6g23/eg234/3g22/e2g11/eeg40/bfffffa6g16/7ffffebffffbffffffaffffbg18/eg17/7g1",
  "0/bg18/eeffff7ffff7ffffff7g23/bfffbbg41/3g19/3g16/7ffff7g23/bg23/dg17/bg17/dfffff9g17/",
  "eg113/bffffffabfffaffffffbg22/cg17/bbbg16/affffag17/ebffffbffffffaffffag18/efffeg13/7g",
  "27/bfaffffag37/dfffbg16/7ffdg21/7fdg10/bfffbdffffff3fff7fffffff7fff7g145/efffffffffeg1",
  "9/eg15/bg11/bg11/eg109/7g11/bg51/bg19/bg28/dg11/dfdfffbg40/bg14/dffbdg61/7fffffeg23/7g",
  "161/bffffffffbg62/eg116/7g13/3g11/bfffffffffef3g22/dg35/dbffffeg16/77g12/eg23/e6g28/ee",
  "g39/eg121/dg10/7g11/eeg23/eg27/dg17/e"]

/-- Packed bitset 32 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask32 : Nat := sunMask% [
  "fffff1g16/99fffff9g16/59f7ff93ffff9g20/7ff55g10/11f7ff75ffff7fffff95ffff3fffffff9cff8d",
  "fffff5ffffff8dff6fdcfffdffff478eff5ffffffffeg16/eeff47fdff95ecff4defff67g108/1ffff7g12",
  "/9fffff8g11/8cffff3g11/a6g22/9g11/7dfff7fcffff7ffff77ffffff7ff7g25/e6ff7g13/77ff7fffff",
  "fff6g16/eeffff7fffffeeffff6fff7f5fffd5f7ffa7ffffff9fff998ffff1g12/94ff89ccff9bfeff9fff",
  "ffff44g17/7ffd71dffb164ffc56ffff73fffbg13/bfffbb6g17/37ffbba7ffab27ffbg19/37ffb7e7ffe7",
  "g12/7fffe7g113/bg18/9ffff9ffffffaffffffefff9c6g16/24g10/15fffde6g22/bfffbb2fff2g18/bff",
  "ffffefff6fffffffbfff332g23/bfffbfeffff7ffffff6fff67ffffff3fff9fag29/a6ff2ff4ff0f8cff9b",
  "2fff3fffffff24g10/9fff9fffffff15ff5f6cff476fff7g325/7fff9f2fff2fffffffbfffff7g11/a4ff3",
  "ffffffff4ff0fa6ff5ffffffff5g16/efff4fffffffe4ff4f6fff6fffffd53fff37ffffffbfffdg14/5ff3",
  "f3fff19ffffff3fff9fffffff37g11/dff1dffffff75ff1dfdffddffff77g10/eg29/effeffddffffeffef",
  "fdg20/7fffff6ffcff7fffff6ffffffffeffffff5b7g16/ag11/86ffff9ffff98g17/9g11/d7fff5ffffff",
  "97fff1e6fff5eg10/5g16/b9g25/7fffbf7g23/7ff35ffff77f7fff9f7ff77g12/ag17/8g11/9g11/affff",
  "f8g23/dfffffefffff9fffffeg11/1ffff1affff7ffffff9fffad0ffff5ffffffdfff3f1fff19ffff1g25/",
  "3fff37efff7g12/5ffff67g18/ddffdd4g11/c6ffff54ff5fccffdf46ff5fffffffccg11/5ff55f7fff7ff",
  "fffffdffddeg113/bg23/5g11/8fff7ff7ffffc5ff4f07ff5fffffff8g11/35ff5fffffdf5dff5fffffff6",
  "fff6f"]

/-- Packed bitset 33 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask33 : Nat := sunMask% [
  "g23/dg25/7fff7g28/55g10/55g228/9g17/dfffff8g11/eeffffbg35/bg16/7g48/e6ff7g43/eeg148/bf",
  "ffffeg17/bffffbfffffbg24/bfffffe7g135/bg30/effffffefff9d6g16/eeg76/eg47/eg59/eeff6ffdf",
  "f5fccffdfffff7ffffffffeg14/dfffffffddffdg341/dg32/5ff7ffffffff7ffffffff7g29/6g170/eg69",
  "/dg18/eg11/8eg10/8g17/9g16/5ffffff9g40/dg25/7g32/75ffff77g42/8g23/bfffffdg29/eg23/bfff",
  "f9g12/9fffff8ffffdffffffdfff7fdfff5dg34/7fefff7g37/dfffffeg17/d7ff5fffffffdfff7fffffff",
  "ceg14/55f7fff7g150/dg11/dfff7fffffffd7ffdfdfff7fffffffdg21/dfddffdg13/"]

/-- Packed bitset 34 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask34 : Nat := sunMask% [
  "fffffdg43/7fff7g29/5g11/7g228/3g23/ag11/efffff3g11/eg23/bg11/7ffff7ffffff7g41/e6g52/7g",
  "11/6g117/bg13/bffffb6g17/3ffffbffffbb6fffbg19/3fffbfe7g135/bg18/bffffbffffffeffffffeff",
  "f9f6g16/2cg10/bg65/efffeg13/7g29/eg23/7fff9g31/aeff3ffcff1fffffff6fffbfffffff2cg10/bff",
  "f9fffffffbdffdfffffff6fff7g329/dg32/5ff3ffffffff5ff9g14/dg44/ddg31/7ff7fbfff3bffffff7f",
  "ffbg20/dff1dffffff7fff1g56/eg41/6fffff7g215/7g40/bg23/bfffffeg29/eg23/3ffffdg12/bfffff",
  "3ffff7g10/3f3fff1dffff9g25/7fff37eg21/77g36/e6fffff7ff7feeg16/eeg14/75f7g16/eg137/7g11",
  "/eg11/e7ffcg25/7fff5ffffffffdffdfffffff6fff6f"]

/-- Packed bitset 35 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask35 : Nat := sunMask% [
  "g23/dg77/dg11/dg12/ddfffdg12/bdffffddfffdg43/dfffffdfffdg114/9g23/8g11/cdffffbg11/bg89",
  "/eeg29/eg16/eeg22/dffffdg12/dffffdg18/9dfffdddg16/cg23/9dffffedfffdffffffbg23/eg17/bff",
  "fbbafffbg31/efffeg132/bg30/affffffefff9feg16/bg51/eg73/eg11/efffefffffffbfffffbg29/aef",
  "feffdffff8cffdbg12/aeg22/9dffdfecffcg335/dg53/dg29/dffffffffdffdg155/effeg53/eg16/bg29",
  "/8g10/d8g17/9g23/9fffffeffffdg29/dg192/9ffff9bg11/dffffd8ffffdffffffdfffff9g41/eg41/df",
  "ffffcg17/dg11/dfffdfffffffceg32/dg139/dg11/8g11/cdffff9g11/9g41/"]

/-- Packed bitset 36 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask36 : Nat := sunMask% [
  "g112/bg35/effeffffffffefbeg29/effffffffbfffffefffffeg109/bg23/ag11/efffffbg11/aeg22/bg",
  "65/eeg64/eg34/bg23/bg36/bffffbg16/bg19/eg17/bfffbfbfffbbg30/eg136/bg18/bg11/effffffeff",
  "fffeg16/bg11/bfffffeeg22/bfffbbg23/bg18/bfffbfag23/bfffbfeg11/eg11/bg35/eeg16/ag11/aeg",
  "22/bfffffeeffffeg479/bfffbfffffffbfffbg23/bg68/eg11/eg41/eg171/bg162/bffffbg18/bg17/bf",
  "ffbfffffbg29/bfeg21/eg37/eeg17/eg10/eeg184/eg15/efeg11/eg35/efffef"]

/-- Packed bitset 37 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask37 : Nat := sunMask% [
  "7ffff7g17/eg24/67fff6fffffff7fff6eg17/6ffffefffffe6ffff77g23/bfffafffff3g11/6fffff7fff",
  "ffffafffffffffafffff7g11/3g11/3fffff6fefff6g109/3ff3f7g12/bfffae2ff73effffffeeffef3ff7",
  "2effffffaeg22/3fff77a6ffff7fff76f6f77f6ff7eeg12/affffbg18/efffefffffff37fff72affffffff",
  "ebg24/3ffff766ffef6fffeg13/3fffffbfffbbfff7b3g13/3f7affffffffbfffff3f7abg19/3g10/77f7e",
  "7fff7f7fffbffffffff23fbfbbbfbbb6g17/77f7ff67fffe2bfbfffff3f3g12/7ffff733fffbg17/6g113/",
  "bffffff23fffaffffffbffffbffffffeffffff2fffe66fffeaafffffffffb33g16/26fffag17/ebffffbff",
  "ffff2ffffaffffbg13/efffefffffffbffff77ffffffff7ffffff7fffffffbfffbb2ffffaffffff6ff777f",
  "fffff3g27/36fffffff6ff7ff3ff3fffffffbffffff6fff7feg10/bfffbbffffff3fff7f7fff777fff7eg1",
  "11/bfffffffffbfffbfffbfbffffbbffffffeeffeffeffafeefffffbfbffffffffeag11/bffbbfbfffbfff",
  "fbbeeffefefffeg109/7g11/bbg10/7ff77ffffffff7f77f33f7fff7f7ffb3fffffbffbff7ff7g13/3g26/",
  "7f7fffffffffbfffffbfbg13/7ff7fbff73fffffffbffbfff7f7bfb7ff7g11/3bg10/7ff7ff7g44/7fffff",
  "efffffff7fffffffffefffff7g17/6g11/6ffeg120/7g11/bfffffffff733g10/7g10/3fffffffff3ffb3f",
  "fff7g12/3g11/3f7ff7g115/3ffff7ffffffbffbfffffbaf3ffff7ffffffefff7f3fff3f6ffbg26/7fff37",
  "3ffffeg16/66g12/67fffffffffeg12/e6ffff7ff77feefffe76g10/eeg14/77g13/eg121/7fffffffff7g",
  "10/7ff77fffffffeg11/e7fffee7ffffffffee6g15/7g11/7effffff6ff76e"]

/-- Packed bitset 38 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask38 : Nat := sunMask% [
  "g324/3g22/e2ffffeffffffefffffbg11/eg23/bfffffa6g16/6ffffeg12/ag23/eg17/7g35/7ffff7ffff",
  "ff6g23/bfffbbfffff3g13/bffbg38/3g21/7g18/bbfffbeg29/eg28/7b3fffbg17/6g113/bffffffabfff",
  "affffffbffffbffffffeffffffafffeg18/bbg16/aefffag17/ebffffbffffff2ffffag18/efffeg13/7g2",
  "3/bfffbfaffffag47/6g10/7fffffbg20/eg10/bfffbfffffff3fff7fffffff7fff7eg144/efffefffffag",
  "19/eg27/bfffffffefffeg109/7g11/bg27/7g43/bg60/7ff7fbfffbg35/3g11/7g56/eg23/7g17/6g346/",
  "3g11/bfffffffffaf3ffff7g10/7fbfffbg31/7fff37bffffeg16/77g12/eg23/e6g28/eeg14/77g145/7g",
  "10/7g11/eg65/6ffffe"]

/-- Packed bitset 39 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask39 : Nat := sunMask% [
  "g23/eg37/7fff6g23/eg36/bg21/eg61/efffeg109/7g22/e6g11/eeg16/eg23/bfffffa6g16/6ffffeg12",
  "/affffbg18/efffeg13/7fffffffffebg24/7ffff7ffffff6fffeg19/bfffbbg37/7fffbg19/3g21/7g18/",
  "bffffb7g29/6g10/bg18/bffffbg17/eg120/abfffag25/efffeffffffeg10/bbbg16/aefffag30/affffa",
  "g18/efffeg13/7g29/affffag46/3g11/7g20/6fff7feg10/bfffbbffffff3fff7fffffff7fff7g137/bff",
  "fffffefffeg25/eg15/bg11/bfffffffeg125/bg11/7fff7g35/bg19/bg46/bg13/7ff7g23/bg17/bbg10/",
  "7g50/7fffffeg23/7g176/3g11/7g20/7g154/7g11/bfffffffffeg61/bffffeg16/7g13/eg23/eg17/7g1",
  "1/eeg184/eg65/6ffffe"]

/-- Packed bitset 40 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask40 : Nat := sunMask% [
  "g65/7g35/7g24/bfffbfffff3g11/6fffff7g17/ag29/3fffff6fefff6g109/7ffff7g18/6fff3effffffe",
  "fffef7fff2effffffeg23/7fff77ffffff7fff77g24/ag23/eg17/bg10/bg24/3ffff7eeffff6g17/7ffff",
  "fbfffbbffffb3g16/ag17/ag35/e7fffff7g18/bffffb6g17/7g11/bg10/bg12/7fffff3ffffbg17/eg113",
  "/bffffff2ffffaffffffbg11/effffffefffeffffffaeg10/3g17/2efffag17/ebffffbffffff2ffffafff",
  "fbg13/efffeg37/bfffbf2ffffaffffff6fff77ffffff3g36/eff7fffff3fffffffbffffffefff7feg22/3",
  "fff7f7fff777fff7g132/bffffbbffffffeeffeg25/eeg26/bbeeffffeg141/7g11/7g23/bg85/bfffbfff",
  "ffffbfffffffffbg17/bg68/eg53/eg123/7g11/bg10/3g35/b3g17/7g11/bffff7g115/7ffff7ffffffbf",
  "ffffffffaf3ffff7ffffffefffff3fff3g31/7ffff73ffffeg16/6eg12/6g10/eg12/efffff7fff7ffffff",
  "ffeg10/eeg14/77g13/eg154/eg17/efffffffffee6g15/7g11/7fffffff6fff7e"]

/-- Packed bitset 41 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask41 : Nat := sunMask% [
  "7g22/eg41/6eg17/effffefffffeffffff7g27/bfffffbg11/eg23/ag29/bfffffffefffeg109/7g35/eff",
  "fefffffeeffffffeg23/7ffff7eeg34/bffffbg18/efffeg13/ag35/7ffff7ffffff6fffeg13/bffffffff",
  "fbbfff7bg17/eg17/eg40/7f7g12/bffbfbfffbfb6g29/affffffff3fbg12/7fffffbffffbg17/eg120/af",
  "fffag25/efffeffffffaefffffffffbbg17/aefffag30/affffaffffbg13/efffeg22/7g18/bfaffffag18",
  "/7g53/bffffffefff7feg22/3g11/7g130/bfffffbffffbfffffffeeffeg25/eeg21/bffffbbffffffeg17",
  "7/bg46/7g11/bfffffbfbg30/bffffffff7g18/bg68/eg189/bfffffffff7g36/b3g17/7g11/3g120/7g21",
  "/eg13/eg41/7g10/eg16/eeg12/eg23/eg18/eg10/eeg202/eg10/eg29/effffff7ff7ff"]

/-- Packed bitset 42 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask42 : Nat := sunMask% [
  "ceffedafeafbffffff8fecfdcfccfdfee8a9ffdfb9ceccedafeabb9fd9b9bfd9bfaffafbg12/cefcff8ec8",
  "efcecfed8fcab99cdda9bfeafbffffff9fccfdfffffffffebbfdd9bf9ccaabbfeefb9dd9b9ffffffbefeab",
  "g12/defcedffffffdcdceddfcab98dfcabeffeffffffff8cfffdcefcfdfff8a9fdf9bb8cf8a9afffbbddfd",
  "fdfef8affefaabg12/cef8e98df8efccfced8ffab9acfca9fffffbg13/dfdfdfeeca9fdfdbffcefa9fffff",
  "fbdfdb9acecbfbefeabg18/aceceg14/cdcfdefefffffffffccccfdccccedffddfdffffffccfcedefeefff",
  "fffffccccefeeg16/eefdedccceffddddfdcfcefdg108/affce9g12/adecfdedecedffeaf9fffbbbbffbbb",
  "afeabfbdf9b9afe8afeffeeg13/eff8e9bde8ffedecedafefbb8cfca9bffbfbffffff8cfefdcdeceffef8a",
  "9fdf9b98ceae9afeabf9df9b98de8efaefaabg12/dff9ff8fe8efddecedefeffd9cdca9g12/9ccdfddcfce",
  "dfee8a9fdd9b9dec8a9bfeebb9dd9bd9eccafbefaabg12/def8e99ccfeffcfced9ffab9aefeafafeag14/e",
  "efeeg10/bbffeeeefbffabfbffbffbffbbfeefaag13/eefbefafefefefeeffafeabfaeffebbffbfbffffff",
  "8ffdfdfcfffdfef9f9fdfbf9fdfbe9effbfbddf9fd8cf9efaefbebg15/df99df9ffcffded8ffbf9fdddfdf",
  "ffbfffffffffdddfdfdfdfdfffbbffdddfdfdd9bdfffbbffdd9bfffd9bffffbbg16/dfdfdfdfffdddfdffd",
  "bbdffffffafeafbffffffaeeeffeeeefffeefeffffbfbaeeaebefeefbg12/aefaebg12/eefafbaeeaefeee",
  "effafeaffffffffafeafbffffffacccfffffffffecaabfff9bb8dc9ebafeabbfdd9bb8cc8afaffaebg12/c",
  "ff8eb8cc8efcfccefafeabbcddcafefebffffffffcdcdffcdfcefffc8afffd9bfcdc8afffeabfddf9bfeff",
  "aaffffeeg13/cffaefcdc8efcdccefcfcabg110/cdca9fffbfbfffffffccefdffffffffcaadfdd9b9fcc9a",
  "9ffeafffdddbdfdd9fffefafbg15/9e9fffffffeccedffcab98cdda9afeefbffffff8cccfffeeeffffc8a9",
  "fdf9bd9ccca9afeabbbffbbb9cfaag19/eef8e98ec8efccceed8fcabd9fdcadg12/8feffdcfcceffffcadf",
  "fffff8fc8adbfeabf9fd9bd8fc8afaffaag13/dff9fdcfecefcfcdedafeabffcdcf9ffebfbfffffffcccfd",
  "fcceedffc8affdd9b9fcc8a9fffabbfddbbffcd8affefeeg14/efaebfccceffffdedffcbb9ccfcedffeafb",
  "ffffff8cccfdccccedfee8adfdf9b99dddb9ffffffbddfb98cc8ag19/cef8e98cc8efffffff8fcaf9fffff",
  "fffeafbfffffffccdfdccceedfec8a9fffffffeeeefafeabf9dd9b98cc8afaeffabg12/cffafdacc8efcfc",
  "cef8fcab98edfa9afefffffffff9fcffdcecfedfecfa9ffdfb98ecfa9afffbb9fdfb98ecfafaeffebg12/c",
  "effe9afcfefcecfed8fcfbg109/"]

/-- Packed bitset 43 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask43 : Nat := sunMask% [
  "g26/eg23/eg40/effefffffffffeg159/effffffdg41/cffefffffffeeg88/eeffeg75/eg27/efffffddff",
  "ffffeg111/efffeg15/efffedeg13/bfffffffefeg11/eg34/defefffefffeeg22/ddg14/bfffffffefffb",
  "g11/eg29/efddg50/bfffffffffefbfffffffffefag35/eg116/eg53/dg11/eg304/efeg11/efffeg23/ee",
  "ffffffefffffefffeg19/efffddg24/effffdg40/ddefffffeg112/effeg50/dg41/effefffffffeg25/eg",
  "13/bfffffffefefffffffbfffffbg26/eg20/eg15/efffefeg35/efefeg31/efffffeg111/eg19/efffffe",
  "g35/efeg25/efffefffffffffeg131/efffefeg71/eg117/"]

/-- Packed bitset 44 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask44 : Nat := sunMask% [
  "g26/eg64/effeg230/eg89/effeg233/eg19/efeg13/bg57/efeffffffffeg22/ddg68/efddg227/eg53/d",
  "g316/efeg40/effffffeg34/dg24/effffdg41/deg251/eg21/efeg155/eg357/efeg71/eg117/"]

/-- Packed bitset 45 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask45 : Nat := sunMask% [
  "g26/eg297/eeg322/efffeg15/efffefeg13/bfffffffefeg57/eeg22/ddg22/efffbg43/ddg50/bffffff",
  "fffefbg47/eg116/eg53/dg11/eg354/eg29/effffdg24/effffdg41/deg118/effeg50/dg41/eg36/eg21",
  "/efeg61/eg15/efffffeg71/eg117/eg431/"]

/-- Packed bitset 46 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask46 : Nat := sunMask% [
  "g26/eg237/eg48/cffeffffffffeg88/eeg106/efffffddg122/eg20/dg14/bg68/eg22/ddg68/efddg227",
  "/eg53/dg316/eg13/efffeg23/eeffffffeg33/ddg24/effffdg40/ddeg251/eg21/eg42/eg40/eg37/eff",
  "feg31/eg357/efeg71/eg117/"]

/-- Packed bitset 47 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask47 : Nat := sunMask% [
  "g26/eg23/eg213/eg59/eeg168/eg33/ddg118/efffeg19/edg14/bg67/eeg22/ddg70/ddg50/bg11/bg21",
  "8/dg316/eg13/eg35/eg34/dg29/dg41/dg122/eg50/dg44/efffffffeg25/eg13/bfffffffefffffffffb",
  "fffffbg67/eg41/eg581/"]

/-- Packed bitset 48 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask48 : Nat := sunMask% [
  "ffffffefefffffffffdfecfdg14/dfbbffffffafeabbfffffffff9bfag18/efcff9fd9ffefffedaffabbbf",
  "ddf9bffbffffffffdfcdfdg13/dd9ffbcdbffbfeffbfdf9f9ffffffbeg17/efdfdfffffffefffffffffbff",
  "fefbeg11/dfffffcffcfdfffffffffdbfbff9f9affffbdffdfdg27/dfd9ffdffeffefdaffabbaffcg21/df",
  "dfffffffffdfdg15/dfdffffecbg51/eg11/eeffccccfdg12/ecfcfdg14/ccfffeg17/efdfdfffffffdddf",
  "deffeg110/affce9g13/dfdfdedecg11/bbbbffbfbafefbffdfdfdffe9ag23/edbdfdffffffffbfffbb8cf",
  "fafbg12/cfffdddg11/dffffacfff9afffbfbdfff9ffffeg25/9ffffffdffedeffffffcdfa9g13/ccffffc",
  "g11/ddfbbfefff9ffefbbffffffffcfeffeg23/ddffffcffefffffbbeffeffefeg15/effeg17/eg50/efee",
  "ffeffeffafffefbg32/bfbfdfbfbeffbfbddfbfffffdefaeg19/dff9df9ffeffdeg232/bfffffffffcceg1",
  "7/bbfeffbffffffbffffbbfffcbg26/dddfffffceefffffffffddg15/dfdfffdfdg10/ddg15/dg35/dddff",
  "fdddg117/cdea9g33/bbbfcfbf9fffafffdfffdffdffffeg29/edefffffabbag19/ccffffeeg16/dcfdafe",
  "afbfffbfbfffag28/d9ffffdffdaffaffdfdcedg12/dffffdcfdeg14/afd8fdbffaff9ffdfffffcafag20/",
  "dfddffdffefdffdafffffffdcf9fffbg10/ccfdffcefdfffffffff9fbfffff9fffafbfffbffffd8g23/eg1",
  "1/dfdffffffccfffdffeaffffffffdcccfdccccfdfffffffdfbfbbdddffffffffbdffffffcaeg20/effef9",
  "dd9g11/afbg19/cedffcccffdg13/efeffefeeffddfdffffffffeeg19/efdffffffefccffeffeg218/"]

/-- Packed bitset 49 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask49 : Nat := sunMask% [
  "g23/dg29/bg72/dffffdg19/dg172/eg131/efeg15/eeg18/effffeg17/eg130/efffeg19/efeg13/bbfff",
  "ffbefeg11/eg45/eeffag20/dg16/ecfffdefffbffdffffffffeg32/dffeg47/bbffffffffefbbffffffff",
  "efeg35/eg158/dg11/dffffffffeffeg318/eg35/eg34/dg29/dg41/dg165/dfffffffdg41/eg36/eg21/e",
  "feg61/eg132/dg11/bfffff9fffffbg47/dffffffeg19/efffcfeffdg11/bg20/efeg23/eg343/"]

/-- Packed bitset 50 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask50 : Nat := sunMask% [
  "g18/dffffdg24/bfffbbg12/bg23/bg10/dffffffbffffdbg11/dfeffdg13/dfffffcffffbg18/eg17/eg1",
  "1/eg234/eg15/efeg35/effffeg148/bffffbg18/efeg13/bfbffffbafffbfffffffffeg45/bdffbfbg12/",
  "cfffdfdg22/afffbfbdffffffffeg25/bffffffdffedfffffffdfffbg13/ceffffdg14/bffefff9g14/efe",
  "ffeg29/cffeg15/eg87/eg11/bfffffbg36/dfffbfffffbdfffffffffefbeg22/bfffffffffeg356/dg29/",
  "dg41/dg161/efffdfffffffdg41/eg36/eg20/dag64/dg17/dg89/bg41/bfffffbg72/dcfffdcdfffdffff",
  "fffdffffbdg20/eg20/eg346/"]

/-- Packed bitset 51 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask51 : Nat := sunMask% [
  "g23/dg17/bffffffefeffbg12/eg35/effffbg59/dg66/dg28/beffffbg54/eg133/eg16/dfffdg14/eg34",
  "/dfffdeg113/efffeg18/dedg14/bbfffffbfffffffdfffdg46/bbeeffag19/ddg17/cfff9efffbffdfff9",
  "g37/dffffeg25/eg19/bbffffffffeg11/eg43/bbg151/dg11/dg330/eg70/dg29/dg41/dg173/dfffdg48",
  "/eg25/eg21/eg10/bg293/dg11/bg65/bg324/"]

/-- Packed bitset 52 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask52 : Nat := sunMask% [
  "ffffffefeg39/efffbbg10/bfeg34/defffbg39/dfffffdg44/dg24/eg11/dg10/dg18/eg40/dg43/dg106",
  "/ddcffdg13/cfffdg49/ddffdeg117/ebg20/eg20/bg14/eg25/eg17/bbfeffag14/dfffdfdg17/cfff9ff",
  "ffbg44/dfffdeffffffefffbg13/dcffffcg11/ddffffeg18/cffffeg29/dffffffffbbg112/eg38/dffff",
  "eg327/bfffffbg74/dg12/dg58/ddg160/cfffdg14/dg35/dg35/eg17/dfffeffffbg44/dffdeg239/ddcf",
  "fffccffdfffffffdfffffdg18/cg22/eg21/bg324/"]

/-- Packed bitset 53 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask53 : Nat := sunMask% [
  "g23/dffcg14/bffffffffeffffffff9g103/dfffdg42/dg23/eg10/dffffb9fffffbffffffeffffbfffffd",
  "g40/edffffbg91/eeg48/dffdg12/eg13/eg27/efffffdddffdefdg134/dfdfffdfffff9ffffbbg28/eg31",
  "/efffbg26/defffffffbfffffbg14/dfff9fdeg27/efffefddg30/dffdg11/bffffbg15/dfbfffdfbg36/d",
  "ffffbg164/dg40/dfffefdg131/efeffffeeg14/bffffffefeffbg13/effeg23/effeefffeg67/efffeg23",
  "/eeffffffcg29/dffffdffffffdg22/dg40/ddffffdg133/cffdg26/effffddffdfddg35/cffdffdg21/ef",
  "effffeefffffffbbffffbfffffffefffffffffbbg31/effefdfdfffefdfbg19/efefffffeg35/efffeg31/",
  "efffeg142/dfffffdfffffbg17/9g42/dg329/"]

/-- Packed bitset 54 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask54 : Nat := sunMask% [
  "g26/cg23/eg213/eg51/eg97/eeg106/efffffdddfffffdg136/dg80/bg26/dg68/effdg281/dg330/efff",
  "eg23/eeffffffeg34/dg29/dg40/ddg274/efffffffffbg32/eg12/dfbg63/efffeg31/eg549/"]

/-- Packed bitset 55 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask55 : Nat := sunMask% [
  "g23/dg143/dg77/dfffffbg12/effffbg47/dg96/eg49/dg57/efffffdddffdg137/dfdfffffffffbg34/e",
  "g35/bg26/dg29/dfffdg36/ddg30/dffdg11/bg20/dfbfffdfbg41/bg164/dg334/eg23/eeg41/dffffffd",
  "g63/ddg173/ddffdffdg35/dffdg41/bg12/eg10/bg31/eg14/bg246/dg29/9g372/"]

/-- Packed bitset 56 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask56 : Nat := sunMask% [
  "g26/dg237/eg149/eeg48/dg57/efffffdddfffffdg181/eg35/bg26/dg71/dg281/dg227/effeg23/effe",
  "g76/eg23/eeg36/dffffdg70/ddg138/dg34/ddffffddg35/dfffffdg37/bg13/eg42/eg12/dfbg649/"]

/-- Packed bitset 57 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask57 : Nat := sunMask% [
  "g26/dg136/dg46/dg34/dffffbbg12/effffbg47/dg96/eg49/dg57/effffffddffdefdg146/bg34/eg31/",
  "efffbg26/dg29/dfffdfdg35/dg281/dg46/dg138/eg22/eg18/eg34/eg95/eg37/dffffdffffffdg64/df",
  "fffdg168/ddffdfddg35/dffdffdg28/efffffffffbg12/eg42/effefffdfffffdfbg276/9g42/dg329/"]

/-- Packed bitset 58 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask58 : Nat := sunMask% [
  "g23/dg10/bfffdff9fefffffffffbg10/bg26/effeg11/bbg55/dfffdg54/eg11/dffffdfffffdffffbbg1",
  "1/beffffbfffffdg10/abg18/efffeffffffdg31/dg29/dfffffdfffffeffeg23/eg38/ddfefffdg15/eg4",
  "1/effffffddffdeg141/effffffbffffbbfffffbg22/eg31/efffbbg19/dfffffdg15/dfffffbfffffffdf",
  "ff9fdg35/dfffdg247/eg11/dg10/effffffdffffccg40/eg25/dffffdg11/ddg23/dg34/ddg28/efffffe",
  "g22/eg17/eefffbg30/eg25/dg13/bfffffbfffffffefffffffdfbfcfdg27/efffeg38/dffffffdfffffdg",
  "58/ddg136/eg35/ddffdfddg35/dffdg38/dffbffffbfffffffeffffbfffffbdg29/efffefffdfffefffbg",
  "235/ddfffffdfffdfffffffdfffbg13/dfff9dg46/bg324/"]

/-- Packed bitset 59 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask59 : Nat := sunMask% [
  "g23/dg17/bg65/bg55/dfffdg54/eg11/dg10/dg17/beffffbfffffdg10/ag30/dg140/dg63/effffffddf",
  "fdeg153/bbfffffbg22/eg35/bbg25/dg21/bfffffffdfff9g37/dfffdg247/eg29/dg185/eg22/eg18/eg",
  "34/eg95/eg42/dffffffdg64/ddg172/dfffdffdg35/dffdg46/bfffffffeg10/bg38/dfffefffbg246/dg",
  "11/bg390/"]

/-- Packed bitset 60 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask60 : Nat := sunMask% [
  "g34/bfffdffffefffffffffbg10/bg26/eg15/bg137/dffffbg18/bg16/abg29/dg31/dg44/eg62/ddg70/",
  "ddffdg142/eg11/bffffffbg22/eg36/bg19/dfffffdg21/bg11/bfdg35/dfffdg259/dg23/cg179/eg116",
  "/bfffffbg17/bg74/dffffffdfffffdg58/ddg178/ddg35/dffdg46/bg12/bg702/"]

/-- Packed bitset 61 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask61 : Nat := sunMask% [
  "g107/bg55/dfffdg77/dffffbg18/bfffffdg10/ag23/effffffdg76/eg63/dfefffdg64/ddffdg184/eg3",
  "5/bbg25/dg29/dfff9fdg35/dfffdg463/eg138/dg76/dffffffdg64/dg179/ddg35/dffdg100/efffdfff",
  "ffffbg276/9g372/"]

/-- Packed bitset 62 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask62 : Nat := sunMask% [
  "g38/dff9g49/effeg12/bg131/dfffffdffffbg18/bg16/bg23/effffffdg31/dg68/eg38/ddfffffdg64/",
  "ddffdg142/eg78/bg19/dfffffdg15/dg17/bfdg35/dfffdg350/dg16/ddg23/dg34/ddg28/efffffeg116",
  "/bg98/dffffffdg64/dg137/eg41/ddg35/dffdg59/bfffffbg34/eg288/bg372/"]

/-- Packed bitset 63 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask63 : Nat := sunMask% [
  "ffffff4f4f4fceccce564c4ffffffff66eeffffffff6cc6446fec4cecccec66cc6677e6effdfcf464c54ff",
  "ffff4e4f464e5c45666e6e30008401492f8ca88e100004223226f0029f20020f100024004f041115170f00",
  "8ca22626fcdfccffffff420f441f1f1781180526f626g108/1f2884ffffffc8888effffff085804f0088f0",
  "f1b0f3009241f0f04200c06050885622ba6ffffff000805333bf72a2f66001a15g18/8c888a1111f111119",
  "1f0109f04028f1008a03333b30014828c8888f2f2a2f88f88ffffff0200c0082ff20010856f36a29888880",
  "0480f89888b100210f8f888f0008fffffff10002050020000042204008f222222f88fa8ffffff020340080",
  "f1200f085f626233a2aaaffffffbbbbbb3b33bb6e76effaf2af2af2af3bb3bb2a22ba3a26aa2f22ea3a22a",
  "afaafaa2a22aaaa22eafffffffa3fffae2faaf000ff0008ff8898ff1018f00014f0f222ff0f02ff9888f80",
  "01afa2004f28400f1fffffff88ff8020ff0ffffff8c8ff200f0f52626f6108880ffffff8888ca508802009",
  "804f08f8f00da0ff0f82067ee66028c02048a8122aaa6ff8fcc0f880f068848088f0244fc4ff6af229cba8",
  "a88afef88aa8af022040a3240f0228f00a20f182f20113b110026025466d42af22ff9bfb9fbaaaa0222f00",
  "8ff220432156666663f62a200480faad88ag13/0408f00f20f1540200042200fc406066080226326f8cf88",
  "f0500002406f084f42445f45266632180f9f6a2f3f888f9f1d1f1f233f3fff6fbf000f1f102f3f120f1f22",
  "2f3f050f9faaafbff88f9f000f1f120f5ff88fbf001f1f262f3f3222e6623a7fffffff326262223262f6ee",
  "ef22f26fffffff2222f2337773febaea222262faafea2222f22262622a2f6223b6f726f6e29ff88f9fb99f",
  "8fa88f9ffa8fffbfffffaa8f9faa8f9fa8afafaa8fffad9f8fe9afafaaffffaf8fafaaafcfa8df9faf8fcf",
  "b88fafafaff111bfff191ff9f9bff3333ff1111ff1919ff1f31ff3333ff1131ff11f1ff51f9ff3733ff99f",
  "9ff1119ff3915ff91f1ff999bff7373ff1119599999fff999b93f111f13111f1519f51131f19113ff9fb99",
  "131513151191b33333fbbf99f1f111ff1151591f1399f99d3737335f4fccffffffdddfff54cfec455fccff",
  "ffff667eef5c4efc7777ff6666ee444ecce6efeeffcfce5d57df4646cfffffffc456cd7777ff3f22a60f48",
  "0f9f888a3f2222ff1401ff008f0f020f1f00200f0201ffffff0f80803f2222ff9f880f10f0ff004f0f8f02",
  "4f56452ff622f199b1f33b3fffbbbbf11fb1f11131f111fff1ff3ffd99f9f9f331f17533f531b1f33b3ffd",
  "9fb9f1f931fb1175f91fb3f11975ffbfbbd88c88ccf88fc8888ef89888fabaaaf8888f888f8f9889a8888a",
  "898afe8a8c8a88aaaaaaf88f8f8c98888a89c8a88f8fff9c8dffffff3626f3aeaaaf9c888a9440200410f4",
  "f4109f8c8a8f14202455131f0404f28cf888fffffffc8f88840001060f50g12/26262a5f4fc4ffffff8f8a",
  "8a130200021f00f2228f62030f120222020a8082060affffff22222afa8f880203000612642a2f22061205",
  "ff2622fe2fa6262f2fafefae362f26263f26f73fbfa62f2f36ff2e262f2f2f2f26273fa6f62f27feefae36",
  "6f262e2fe62e2f2e263fff262f2f15008801ff0f999b9b11000801180cfd888f898e8ff10038012228010f",
  "2a8d888823222af98f88230008130f482baf2affffff27262a"]

/-- Packed bitset 64 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask64 : Nat := sunMask% [
  "ffffff4f4f4fceccce564c4ffffffff66eeffffffff64c6446fe44ceccce464cc6677e66ffdfcf464c54ff",
  "ffff4e4f46465c45666e6610008401090f88888e100004223226f0009f00020f100024000f041115170f00",
  "84222226fcdfccffffff020f441f1f1701100526f626g108/1f0884ffffff88888effffff001804f0088f0",
  "f1b0f1009241f0f04000c06050885222b26ffffff000805333bf72a2f26001815g18/88888a1111f111119",
  "1f0109f00028f1000a03333b30014828c8888f2f2a2f88f88ffffff0200c0080ff20010852f36a29888880",
  "0080f89888b100010f8f888f0008fffffff10002010020000040204008f222222f88f88ffffff020140080",
  "f1200f005f626233a22aaffffffbbbbbb3b33bb6e76effaf2af2af2af3b33bb2a22ba3a26aa2f22aa3a22a",
  "afaafaa2a22aa2a22eafffffffa3fff2e2faaf000ff0008ff8898ff1010f00010f0f222ff0f02ff9888f80",
  "012f00004f20400f1fffffff88ff8000ff0ffffff080ff200f0f52626f2108880ffffff88888a108800009",
  "800f08f8f009a0ff0f82067ee66008c0204888122aa22ff8f880f880f028840088f0244fc4ff6af2298ba8",
  "888af8f88aa8af02200003200f0228f00220f102f201133110026025466d422f22ff9bf99fbaaaa0222f00",
  "8ff020032156666663f62a200480f88d88ag13/0408f00f20f1140200042000f4402044080226322f8cf88",
  "f0500002404f084f02445f45266632100f9f222f3f888f9f111f1f233f3fff2fbf000f1f100f3f100f1f22",
  "2f3f050f9faaafbff88f9f000f1f120f5ff88f9f001f1f262f3f3222e2223a7fffffff322262223262f666",
  "ef22f26fffffff2222f2333773febaea222262faafea2222f22222622a2f622332f726f6629ff88f9fb99f",
  "8fa88f9ff88fffbfffffa88f9faa8f9fa8af8faa8fffad9f8fa98fafaaffffaf8fafaaaf8fa8df9faf8f8f",
  "b88fafafaff1119fff191ff9f99ff3333ff1111ff1119ff1f31ff3333ff1131ff11f1ff51f9ff3333ff99f",
  "9ff1111ff3115ff91f1ff9999ff7373ff1119199999fff999b11f111f11111f1119f11131f11113ff9fb99",
  "111513151191333333f99f99f1f111ff1151191f1399f99d3737335f4fccffffffdddfdf544fcc455fccff",
  "ffff6676ef5446fc7777ff6666ee4446cc666feeffcfce5557df4646cfffffff4456cd7777ff3f22a20f08",
  "0f9f888a3f2222ff1001ff008f0f020f1f00200f0201ffffff0f00803f2222ff9f880f10f0ff004f0f0f02",
  "4f54452ff622f111b1f33b3ffbbbbbf11f31f11131f111fff1ff3ff999f9f1f331f11533f511b1f3333ff9",
  "9fb9f1f131f31171f91f33f11135ffbfbb98888888f88f88888af89888fabaaaf8888f888f8f9889a8888a",
  "8988fc8a8c8888aaaaaaf88f8f8898888a89c8888f8fff988dffffff3622f3aeaaaf9c888a1400000410f0",
  "f4109f8c8a8f14002015131f0404f28cf888fffffffc8f88040001060f50g12/2626225f4fc4ffffff8f8a",
  "8a130200021f00f2028f02030f120220020200020602ffffff222222fa8f880203000212402a2f22021205",
  "ff2622f62fa6262f2fafafae362f26263f26f73fbf262f2f36ff26262f2f2f2f26273fa6f62f27feafae36",
  "2f26262f662e2f26263fff262f2f11008801ff0f99999b110008011008f9888f898a8ff10038010208010f",
  "0a8d888823222af98f88010008130f482b2f2affffff27262a"]

/-- Packed bitset 65 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask65 : Nat := sunMask% [
  "ffffffefefffcefcefdffcg10/eeefffffffffddfddefeefffffffdffdffeg11/cecffdffffffdfdfffeff",
  "fedeffeeffdddbdbfffbfbfffafdcedfdfffffffeffbffdcfef9dcded9cdfaf9dfdffffcdadfeeg15/decf",
  "edffffbffdddedffffeg112/9fffffffffdf9bffffffffcdcefffffffffdfefffcfaffffffffcfcfffdc8b",
  "fffeg10/dcfag37/ccfcefffffffdfddfdfffeffccceeg13/eeffefccccedfeg29/dddfdeffeef9dddb9af",
  "eeafcffcafddeefdfdfcebffeeafffffff9dfdbdddfebbfdfcff8dcdafefeg17/cffd9ddfbbedfcedfffee",
  "fbffbbfffffffbffbbbffffffeffeeg13/bffbbbbffabffffeefaffbebffefffffffffafffffefeeeg13/e",
  "fffeffddfffbfffff8dfffffcfffdfddffffeefffcfcfff9fcff99cdffbacfffffccg15/8ecffdffffff9f",
  "dffbecfffdeffffffddfbbffffff9cffebfcefff9cfdedfeefaffcdeeffefea9fffeef9efcafdfceedbg11",
  "/bfefeffeeeefddg14/efbffbbfafefeffefaafffffffeeffeffeeeaffeeeeffeefafbffbbfaefefffffff",
  "ffeg12/efafeeefffbfffbfeefeffffffffbfffffbffbfffef9ebg13/effffeeffffddf9eb9cfbeb9ffdff",
  "cefdefaeg16/cefdff9dfffbecffefeg113/bffbffeffafffffffffeefffaefefbfeeeffeefeffffffffbf",
  "fffbbg11/aeeffbffffffeeefffeefeefbffffbffffffeffeefdffdbffffbbfcfffafdffeg11/ebfdffeef",
  "fffeefffffbffffdbfcff9g14/efffafdffdffdfffbffffceffffffffddg10/dfdfffffffffdddg27/dfff",
  "ffdg17/dffffffdffffddffffdddfffffffffdddfdbffbbfffffffdffdfdg10/bfdddfff9fd9bfffffff9f",
  "fdbfddd9b9bffffbfffffffdffbdffffffdddfbbfdfdfdffffffffdg17/efffffdfedfffffffffeeffccef",
  "dfffffffefeeffccffdfeeg10/ddg16/edefdg15/bfffffafffffefffffcf9fffeg10/dcfdffdafbg17/bf",
  "fffffffdffdffffffffdffbffdefdfffefffdddfdfffffffffbbffdfffdfdfdfffffffffdg11/dfbbffffd",
  "fffdfdbdg13/dffbdfffffffddfbffddffdfffffffdddfbfffafffdfcfffffefffffefbffeefffdeffffff",
  "ffbfdfafbfffefffdcffbffeffbfffffffddg17/dcg14/afeaff9cf9abdcecfdfcdcfdfefeffccfeef9dfd",
  "bdfdfbbfccfffffcfaa9g12/beffafcecffdg15/eeg13/cfffffdfeefdcedffdffeeffeedfffdeceffdfde",
  "ffdeg10/eeeg10/ecffdcfdefdffffffffdffffffeg110/9df9b9afffaf9dfbbbfffeffcdfcedffeeffcfe",
  "efffde8f9ddfaafadffafcdf8e9bfeffbffffffafffaddffffdbffffbffffffeffeef"]

/-- Packed bitset 66 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask66 : Nat := sunMask% [
  "g18/dg29/dg41/dg10/dg11/dbg11/dcfffdg13/dffff9dfffd9ffffffdg11/eg17/efffdfffffffdfffdg",
  "160/bffffffffdffffffffbg110/eg34/eg113/bg23/eg17/bfffbfbfffbfffffffbg27/eg17/eg110/dff",
  "bbg13/cffffdcg17/effbdg12/dfffefbg39/efffffffefffeg13/eg71/eg11/bfffffbg36/dffff9efffb",
  "9fffffdfffefaeg22/9dffffecffeg332/dg23/dg29/dg41/dg161/efffdg19/eg29/eg57/dg53/dg11/dg",
  "17/dg40/bg48/bg47/bg60/ag11/dcfffdfcfffdfffffffdffff9dg20/eg20/efffdg41/dceg16/deg10/d",
  "g11/eeg21/dg126/bg47/dffffffdffffdfffffbg35/efffff"]

/-- Packed bitset 67 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask67 : Nat := sunMask% [
  "g112/bfbfffbffffffffeg20/efbfffefbfffefbfffffffffag20/effefffffbfffffefffffeg112/bg36/",
  "efffffaffffffffefffffffbbg79/eg17/eeg46/eg15/ag18/bg16/bfffffbfffffffbfffag25/bfffbbff",
  "ffefffffffbffbg20/eg17/bfffbfbfffbfffffffbffbg20/efffeg132/bg18/bg18/eg22/bg11/bffffff",
  "eg22/bfffbfag17/eg23/bfffbfbg27/bfeg11/eg11/bfffffbg29/eeffffffffefffffffbg11/eeg22/bf",
  "ffffeeffefeg116/bffeffbg19/bffffffeeg28/eeg16/eeffeffffffbffffffefffeg223/bffbbg31/bff",
  "fbfffffffbfffbfffffbfbg15/bg68/eg23/eg29/eg19/bg19/bg21/bg120/bg157/affbfffffffffeg22/",
  "bfffbffffbbg25/bfffffeeg20/eg37/effffffeg11/eg10/eeg148/bffbg32/eg14/bffafffffeffbffbg",
  "23/bg17/"]

/-- Packed bitset 68 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask68 : Nat := sunMask% [
  "ffffffffeg12/cg70/dffffffffdfffeffffffbfbg31/dfffffcffffeffbg14/eg17/ecffdg129/bg21/df",
  "dg16/eg16/df8bg69/ddfdg67/dddfdeffeg110/bffbg23/eeg16/bg14/affbg20/efeeeg25/bg12/cfffd",
  "fddg11/dfffffdffdbeffffbffffffddg27/bfdffffdfffdefffffffffbbg13/ceffffcffeffffffffddff",
  "ffeg18/cfffbg18/eefeffdg124/bfffffbffbg33/dfbffbefbg14/eeg19/dffbdg241/bg11/eg38/effdg",
  "35/dg33/dddg69/dddg136/eg22/ccffdg13/ddg35/dg36/eg17/cfffffafbg47/dfffeg224/afeaffffff",
  "fffeeefffefeg33/efag20/eeeg18/eg22/eefdffdffdg13/eeefffffeg14/eeg16/efdeg10/dg225/"]

/-- Packed bitset 69 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask69 : Nat := sunMask% [
  "g13/efcfffffeg11/eg11/dfdg31/eg21/dfffeffffffffbfffbfbfffbg14/effbg12/dfeffbfbg30/efff",
  "dg141/bbg10/dg18/ag14/dfabg17/eg40/dg81/dfdfffffeeg24/dg21/dfdg15/dg26/bg29/bffbbbffff",
  "fffffeeg16/bbfbffaffffffffaffbfbg18/effeeg13/eg114/dg10/bdffebfffffffdfdedfeffafffffff",
  "fefeaffffeffbffffffffeffbg18/efeeg17/efffffffaffffffffaag11/effffeag11/afbffbbfbg27/af",
  "efffffbfffffeffeg14/bffbfffff9eg14/eg11/df9efffffffbffffffffdffeeg17/effffbdffffecffef",
  "eg138/efefffeg52/eeffeg13/effeg111/dg11/dfdfffffffffdfdg69/dfdg11/dfdbffbbg10/dfdg10/b",
  "g10/9bfffffffbfffbffdfdbbbffffbg19/dg44/edg13/efffdg19/eg29/efefdg21/afffffefffffcfdff",
  "feg11/cfffffag31/dg15/efdfffefffdfffdfffffffffbbffdfffdfdg26/bg11/bg18/dfffffffdfffffd",
  "g124/affag11/efffffeg23/bg26/bfffffeg20/eg14/effffffffefdfffffffffefffffffffefefffffeg",
  "14/eeg15/dg138/afffafbffbbffffeg11/eg11/affffffffbfffbfeffaffbg15/afffffffbg17/"]

/-- Packed bitset 70 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask70 : Nat := sunMask% [
  "ffffffeg11/7eg28/7ffff6ffffffeefff6eg23/7ffffe6ffff77fffff7fffff7fffbfbfffff3effb66fff",
  "a6fffffffeffff3effa63ffff6bfffbfffffafffffe6feffeeffffff6effffbfffb7ffffe76effeeg108/7",
  "ffff7g30/7fffff7fffa67ffff7ebffff6ffba76fffe6ffffff6fffa7fbfbf76efff6fefff7g19/efbfbfb",
  "fffbg15/7effffffffbf3f3ffffeg14/effeg18/7fef7f7fff7efffffff7bffafbfffff3ff7bbffffabg15",
  "/7e7fbfffffbffaf3ff7af7fffe7fbffag13/3bffb37ff7e7fff7f7g12/bbfbfb3bfbbb6fffeg13/3ff7bf",
  "3bfbfabbffaf3ff3fbg10/be6fffeebbfbfbg17/effffffeg16/efffffeg12/bffffebffffaafffffaffbg",
  "14/ag11/bfffffefffffeffffeg12/abfffaffffbf6fffbeffffff6ffffffeffbe7ffffeaaffffefffff3b",
  "fffffffffeffffff2efffag13/efffeffffffefffffaffffafff3a67ff7f3ffffffeff7efbffffe3ffbf7b",
  "fffff7ff7ff2ffbeg11/beaff3f22ffff26ff7f7ffffff7ff7ff6bfffffffbfag18/6ef7effff7afffffff",
  "afffaf7ff7ff6effeefbg16/2afffa6effef6ef7g110/7ff7f7fbg10/7ff3f26ff7e2ffffffeeffeg14/bf",
  "ffffefbfa7bfbf3ffffee6afff67bf3f37ffff37ffff7eefffeg118/bffbfffffff7fffff7g11/7fffff7b",
  "ffbf7fffbffbfffffbffbfffffbffbffbffbffff7g35/bffbffbfbg18/bfffbfffffffbfffbfbfffbbg16/",
  "bg68/efffffff7g15/effffffffeffffffffef7effffffffeffeffff7g17/bfffff3b3fff7b3fffffffff7",
  "fffff7bg24/3ffffbffffff7g15/7f7fff7fffffff7g11/bfffff7fff7bg20/bf3f3fffffffff7b3g17/7f",
  "ffff7fbfff3g120/7ffff7efffffbffbfffffbaf7ffff7ffffffefffef3fffb67ffbffeg23/bffff72ffff",
  "2g16/eeg12/effffefffffeg12/6fffff7ef7f67efff6feg10/eefffeg11/7g12/6ef7f7g25/eg17/eg35/",
  "efffffefffffefffffefffffefffffeffff7ff7ffebffbfbbfbfb3bf3bag12/eg12/bfbfaabffbffffbba2",
  "ffbfafbffbefbffbebbfffb2ffffeffffff7ff7ff"]

/-- Packed bitset 71 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask71 : Nat := sunMask% [
  "g53/7g47/7g16/bg17/bffffffffeffffbeffafbg15/ag20/effffffffbfffffefefffeg109/7ffff7g36/",
  "7fffa6ffffffeffffffffbaf6g11/6fffe7ffffff7ffff7g27/bfbg21/7eg54/7fef7fffff7eg11/afbfff",
  "fffff7ffffffbbg15/7f7g15/7eg25/3fffb37ff7e7fff7f7g12/bffbfbffffff6g17/3ff7bf7ffffaffff",
  "fffff3fbg18/bffffbg17/eg120/affffaffffffeffffeffffff6ffffffefffffffffeaeg10/3g17/2efff",
  "ag17/effffffefffffaffffafff7f7fffffbg10/efffffff3ffff7bffffffff7g18/beaffff2ffffff6ff7",
  "f7ffffff7fffff7g29/7effffffffbfffffffbg11/7eg22/3fffff7fffff7g142/bffffffeeg40/eeg15/b",
  "ffffffeg123/bg10/7fffff7g11/7fffff7bffff7g12/bg85/bfffbfffffffbfffffffffbg17/bg68/efff",
  "ffff7g15/eg29/eg123/7g17/7fff7bg22/3g12/bg18/7fffff7g126/7ffff7eg15/effffff7ffffffefff",
  "ef3fffb7fffbg26/bffff72ffffag16/eeg12/eg10/eg12/6fffff7ef7f6fffffefeg10/eeg15/7g135/7f",
  "feg29/eg17/eg11/6g23/7g11/7ff7ff"]

/-- Packed bitset 72 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask72 : Nat := sunMask% [
  "g65/6eg28/e7ffff77g15/bg11/bfffffbg13/7g51/bfffffff7fffeg109/7ffff7g36/7fffe6ffffffeff",
  "fffffffe7eg11/7fffb7g39/bfbg21/7eg54/7fff7f7fff7eg11/bfbg10/bg21/7e7g15/7eg34/7f7fff7f",
  "7g12/bffbfbfffbfbeg17/7ff7ffffffffbg23/6fffffbffffbg17/eg120/affffag25/efffeffffffaeg1",
  "0/bg17/affffag30/affffafff7a6g12/efffeg22/7g18/bfaffffaffffff7ff7f7ffffff7fffff7g29/7g",
  "17/bg12/eg22/3fffff7fffff7g136/ag12/eeg41/efffffffffbfffffbg11/eg118/bg112/bfffffbfbg3",
  "0/bg27/bg68/eg23/eg153/7g11/bfffff7g41/7g17/7g11/3g120/7ffff7g16/eg13/efffef7ffff6g36/",
  "7ffffeg16/eeg12/eg23/6ffffffef7f6fffffffeg10/eeg77/eg41/eg136/"]

/-- Packed bitset 73 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask73 : Nat := sunMask% [
  "g19/eg33/7g41/efffff7g12/7fffbg26/effff3fffa6ffffffbg16/6feg10/7g10/7ffffff7fffeeg154/",
  "a6g23/6g10/eg12/6g29/bg22/eg10/7f3g41/7fff7f7fff7eg11/bg10/7g38/7ff7ff7ffff7g18/3ffff3",
  "7ff7f7g18/bffbfbffffff6g17/3ff7bf3ffbfbffffef7g167/bffffag11/eg13/effbffffffebeg10/bg1",
  "0/eg36/eg15/ef7ff7g11/7efbfffff3fffffbfffff7ff7g18/bfefffff2fffff6ff7ffffffff7g14/bg20",
  "/6ef7fffff7afffffffbfffff7ff7ff6eg22/3fffff7fffef6ff7g110/7ff7f7g15/7ff6ff7f7ffffffeeg",
  "49/7f7g12/eg134/7g17/7fffff7fffff7g98/bfffbfffffffbg27/bg68/eg23/eg37/7g17/bfffff7f7ff",
  "f7f7fffffffff7fffff7g25/3g29/7fff7fffffff7g17/7g29/7g162/7ffff7eg15/effffff7ffffffefff",
  "ef3fffb6fffbffeg23/bfffff6ffffeg16/eeg12/effffefffffeg12/6fffff7ef7f67ffff6feg10/eeg31",
  "/7f7g114/7ff7ffefffbffffbfbfff7feg12/eg17/ag10/e3ffffafffffeffffbfffffff2g14/7ff"]

/-- Packed bitset 74 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask74 : Nat := sunMask% [
  "ffffffeg41/7ffff7g11/7eg28/e7fffff7g11/7fffbg31/7fffeg43/bfffbfffffff7fffeg155/e6fffff",
  "7fbffffffffe7fffff6g11/7fffff7g35/bg21/7effffffffbf7f3g22/eg18/7fff7fffff7efffffff7bff",
  "bfbg32/7f7fffffffbffff7ff7fffffffffbg22/7ff7fffff7f7g131/eg23/ebffffabg23/bg11/bg29/bb",
  "fffag25/efffffffffeg12/bbfffffffffeffffffbffffbg24/eg15/eg17/efffffff3ffbffbfffff7ff7f",
  "faffbg12/bfefffff6fffff7ff7ffffffff7ff7ff7bfffffffbg20/7ef7fffff7efffffffbfffef7ff7fff",
  "efffffbg16/3fffff7fffff7ff7g110/7ffff7g30/eeg17/bfffffeg21/7ffffff7ffff77g129/bg151/bg",
  "27/bg68/eg23/effffffffeg28/7g115/7g17/7g29/7g41/7g120/7ffff7eg15/eg13/efffef7ffff67fff",
  "ffeg29/7ffff6g16/eeg12/effffeg25/efff6fffffefeg10/eeg113/efffffeg28/7ff7fffbffbffbfbfb",
  "g31/bfffbbbg10/bffbfbfbfffffbffbfbffffb3g14/7ff"]

/-- Packed bitset 75 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask75 : Nat := sunMask% [
  "ffffffffefeffedceffeg12/eefffffffffefcedg15/dg16/cffdfffffffecfefffdffdffffffffcfedfff",
  "fbffca8ag14/e8ebfff8affff89adfeefafffbg13/bg14/ecfedff9ffffdddfdg117/ceffffffffcecefff",
  "fffffdfffffeeeeg11/eg16/cg28/efeffdg23/dddfffffffffdddfdffdg10/cffedg43/efffffdddfdfff",
  "ffffddffdfffffffdf9fbfdfffdffffffffbbfffffffffdb9fdffffffffbffffd99g27/ddg17/eeeffffff",
  "fffbbbbfffffffefeeffffbbffeffefffbbbffefag10/bafbg19/eefeg15/bffbfeceffffbbfffcfafffcd",
  "efdfddg11/8afffe8afdfebffbfffffffc9ag16/8ffdffffffff8ffffdfffdg122/bg24/bbfffbbffffffb",
  "fffbbbfffbg13/bfffffffffbfbg27/eeeffefaaffed8ag14/efafffefafffdccbffefaafffffbg26/eccf",
  "ffddfffffdg10/ccffffeaffffc8ffffddg11/effffccffffeaffffeefffffbffffd9g17/8ffffeeffffc8",
  "ffffddg17/bbg10/eefffefefffeeffffefbg40/affffeeeeg18/bffffffffbbffffa8fffffeg10/eaefff",
  "aaefffaaeffffeefffbffffffdg28/afeffffdfffffffffdddfffffffffdg11/dddffffdg47/dg10/ddfff",
  "fdddfffffffffdddfdffbbbg10/dfdfdfdffffdfbffd9bfffd99bfffffffffbfbg12/bg11/dffddfdfddg1",
  "1/bffbg19/eeffffddfedfffffffeffeffddffdg13/ddg17/dg17/dffdfffffffffeeffffeeffff8affffe",
  "fffffceffffaeffffaeffffceffffaabfffffffffabbffffbg12/dfffceg12/dfffffbfddffdffffbfffbf",
  "bffddffdfddfffff9ffffdfffffddffdffffbfffffbfffbfbg17/bdffdfffffbffffdfffdffbg119/aafff",
  "faffbffeefffffeffffbbffffeeeffffaefffffffffbffffffafbg14/bfffffeg36/abbffeeg11/bbffeaf",
  "fffeeeffffaabbffbfbg11/bbffffffffafbffffeffffag11/bffbg118/afffffffffeefffffeffffaaeff",
  "faeefffaabg15/bafbffffbbffffffffafafffefefffbg14/b"]

/-- Packed bitset 76 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask76 : Nat := sunMask% [
  "ffffffffeg36/dfdg15/dg27/ecg53/dfffffcbg39/ecffdg151/dg37/cg28/eg40/dddfdg13/dfffdg49/",
  "dddfdg141/eeg16/bg17/bg22/efeg18/bfffffffffbfffffffffddffffddg11/dfffffdbfdg13/ddbg28/",
  "dffffdfffdg148/bg16/bg18/bg46/bg33/dg43/dfffdg144/effffefeg57/efeg29/bg11/eg41/dg35/dg",
  "33/dddg63/ddffffdfdg136/efffffdfeg14/ddffdg13/ddg35/dffdg27/efffffeeg16/cfffffafbfffff",
  "ffffag23/ceg12/dg285/bg368/"]

/-- Packed bitset 77 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask77 : Nat := sunMask% [
  "ffffffffeffffedcg29/dfdg43/ecffffffffdg16/bfffffag17/bg10/dadfeffag32/effedg139/cedeg2",
  "9/eg16/cg28/eg29/ddg10/ddg63/efffffdddg53/dfdg14/ddg59/bbbfffffffffeeg16/bbffffag11/bf",
  "bg20/efeg34/ag10/dg11/ceffffcafdfefffbfffffffcdag16/cffdffffffffdffffdfffdg148/bg11/bf",
  "fffbbg29/bg34/beffef9ag20/efffffdfdbg11/bg26/efdfffdg151/efffffffffeg42/effffefeeg140/",
  "dg12/ddg63/ddffffdfdg35/dffffffbfffdfffffd9bg11/bg12/bg19/ddg41/dfedg13/ddffdg13/ddg17",
  "/dg17/dffdg21/ag11/cg11/efffffcfffffafbg29/dg17/dg22/bg35/bfffffbfffffbg17/bdffdg10/dg",
  "126/eaffffeg12/eg10/eeeg22/afbg85/eeefffffeg28/effffffeffffeg133/ag27/eeffffeabg16/afb",
  "fffffbffffffffefafffeg21/"]

/-- Packed bitset 78 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask78 : Nat := sunMask% [
  "g91/edg325/effdg35/ddffdffdg64/ddffdg25/dfffdg37/ddg73/eg78/bg20/dffffddg11/dg14/bffff",
  "fffddg29/dffffdfffdg280/bg68/ddg16/ddg22/ddg28/dfffffddg34/eg215/ddg64/dfffffdg137/eg4",
  "1/ddg35/dffdg59/bg16/bg30/dg654/"]

/-- Packed bitset 79 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask79 : Nat := sunMask% [
  "g13/edcg75/ecg30/9g18/bg35/bg18/dg140/edeg46/dg28/efeffdg25/dg10/ddg63/efffffdddg70/dd",
  "g59/bbbfffffffffeefffffbg16/ag11/bfbg41/bg15/bg10/dg11/dg14/bfffffffddg17/dffdffffffff",
  "dffffdg169/bg18/bg11/bg40/8ag22/eg18/bg28/dg28/effffdcg23/cg22/dg30/cffffdg37/eg52/eg1",
  "48/dg12/dg64/dfffffdg37/dg30/bg24/dfffffffddg41/dffdg31/ddg17/dg17/dg24/9bg34/bfbg16/b",
  "g12/dg23/bg16/bfffffffffdg31/bfffffbg17/bdffdg192/bg59/abbg16/bg16/bfbffffbg12/bffffff",
  "ffefbfffffffffeg231/"]

/-- Packed bitset 80 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask80 : Nat := sunMask% [
  "ffffffffcffffecefefeg33/7ffffffff7ff7ff7ffefffffffefff6fffffffecffeff7ff5ff7fffffffcdf",
  "fffafffffag20/eg33/6feffccfffffffeffc5ffffd7fffffffeffeeg110/eecdfffffffe8b8eg20/5fdff",
  "fffffff2ff6fbfeffff1ea7ff2ff6ffffffff5fd5ff3bf7fb2fe6ffffd5g20/9f9fff75ffff55d7fffffff",
  "ff6cffffffffb37f3fbfeg15/bcfcg14/afff3ff15f7fffeeffffffffb7fdffbffdfff5ffdg31/bffffff1",
  "5ffff7ff7fbbg16/bffd3fff5f7ffffffffeefffffffffbbbbbfffffffffeeg22/afbffeffffffaebfbaff",
  "bfbfffbfffffffbabebg19/d46g15/c5ffcffdffcffffffff46fffffffffa3ffafbaffffc13fffffffffbf",
  "ffbfa8ffefffffffd9ffffdf3fdfff6fffeeg10/bfafaffeffffffffefffffffefeg11/efefffffffebefb",
  "fbbfffffaffefffffffeaffbfefffefffffffefffffefecffaaffffaaa8fff6fefff77cffffffffee7cfff",
  "fffffb3bfffbfeafff76fffeffffffbffffbaabffabbfffafffffff39g10/7effaff8ffafa8g20/ef6g17/",
  "eaffff5fffefffffafffffbf3fffaf1fff9fffffdffdffef6fffc4fdffe2fbffcff9ffddg16/e4fdg15/af",
  "bffdbfbffeaffffecfdfffff9ffeafdffc8ffffdfffffeffffff77f7g14/67efff76f7fffffffef6g15/bf",
  "ffffebafbffffffffbffbff22f7fffffffaafeffffffffefeg111/d55ffff9ffff9ffffff77ffff5dg11/7",
  "fffffffffb37ffffbfffff1ffffbffffffbffffbg11/95ffffd9dffff77ffffddddg15/dfdfffddg27/bfb",
  "fffbfffffbfffffbffffffbfdffbbfffddfdffffbbfffffffffeg16/effeeff5fdcffffffff7g11/77ffff",
  "fffffd5ffffeeffeffffffff5fdg14/ddfddff77g12/dffffb9ffff7fffff5f5g10/dg10/3f3g17/3ffffd",
  "9fff7f5ffffdffffff3fffff5fff7f7fddff5ff7fbfffffbffd5ff5fffff5g23/7ffffbfffffb7ff3fffff",
  "fffdfffff5ff7ff5ff1g125/6ef7ffag13/efff7ef6ffffffffeeefffffffff3bffffaefffffaag15/3bf7",
  "fffff2g15/eeeff6fe7fffffffffeeaffffeeg25/b6ef2ffeeeffffffffaeffbfffffffeefaefff7efff6f",
  "effff7b7g115/df4cdfbff8ff99bfbfdc5ecg14/cedg14/bafafffbaaafb2ffafb8fc8fb828dfbaffaffbg",
  "12/7ff"]

/-- Packed bitset 81 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask81 : Nat := sunMask% [
  "ffffffffeffffeeffeg53/eg11/efffffffeeg25/bg26/eg33/eg13/eg20/eeg121/efbaeg37/bffffffff",
  "bfffeffeg20/eg31/bg23/eg50/eg14/eg56/bg35/bg29/bfbbbg33/bffffeffffffbebg20/efeg68/afff",
  "afbeffffefbg16/effeg37/bfffag19/eg15/eg13/bg17/eeffffeg24/efffffefag21/efeg10/bg28/efb",
  "g35/effffbag41/bg194/eg23/efbfbg14/eg301/bg116/eeg54/bbg34/bfbg70/bg47/bg159/eg29/efeg",
  "15/eg32/eg16/eeg17/eg35/effeg35/eg133/bffbfbfbg37/bffbffffbbbfffffbg10/bg25/"]

/-- Packed bitset 82 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask82 : Nat := sunMask% [
  "g13/efffeg35/7g11/7g29/eg22/bg26/eg33/6feffeeg11/7fffff7g10/eeg121/efbeeg35/6fbfffffff",
  "fe7fffff6g11/7fffbf7g58/effffffffbf7f3g19/bffeg22/7ffffffeg56/bfffffff7fffffffffbg25/7",
  "g139/eg25/bfffbfbg17/bfffffbfffeg37/bfffag35/efffffffefffffbfffffffffeg11/bfffffeg28/e",
  "g22/7eg10/bg11/7g18/bffffbg23/7g11/beg22/7g18/effff7g23/3g17/7g84/bg30/7g16/eg14/eg23/",
  "eg21/7g153/7g17/7g11/7g231/eg37/7g17/bfffff7g29/3f3g17/3g11/7g21/7fffffff7ffffbg12/7g2",
  "9/7g167/7g16/eg17/eg48/6g16/eeg17/ag31/bfffag13/ag14/bg136/7ffffffbffffbfbg53/bg10/bff",
  "ffffbg15/7ff"]

/-- Packed bitset 83 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask83 : Nat := sunMask% [
  "ffffffffeffffeeefeg53/eg11/efffffffeeg25/ag60/eg35/eg121/eefeeg39/eg10/effeg20/efeg29/",
  "bg22/eeg14/bfeg63/bg41/bg35/bg29/bfbbbg33/affffeffffffbfbffeg88/bfffbfbg209/bfbfffbg26",
  "/bffffffffbg26/affffaag22/eg18/bg57/eg29/eg17/eg11/eg23/eg54/eg23/bg16/eg301/bg117/eg1",
  "57/bfffffbg41/bfffffbg159/eg29/eeeg15/eeg49/eg15/efag31/beefaffeeg10/eg11/efbfffffffff",
  "eg133/eg47/eg12/eg10/eg25/"]

/-- Packed bitset 84 in the quad geo2r07pos z certificate. -/
noncomputable def certificateQuadGeo2R07PosZMask84 : Nat := sunMask% [
  "g13/eg39/7g14/7g23/efffff7fffff7g13/bg60/6fefffeg11/7g16/eeg124/bg33/bffffbg12/3ff7fff",
  "fffff7ff7ff3bf7g34/bg22/7eg33/efeg21/b7ffffffefffffffff7ffffbg41/bg12/7ffffbbg24/7g165",
  "/bbffbfbg17/bfffbffaffeg15/bg21/bfffbg35/eg13/bbfffffaffeffffffffbffbg26/effffaefag21/",
  "e7effffffffb7bfffbg11/eg12/efbffbfbg11/bbg10/7ffffffefffffag22/7g18/eg22/7fffff3g22/7f",
  "ffffafffffffbg21/eg17/bg11/afffffefffffffbfffbfffffag20/7g74/ag137/77g35/7g10/77g40/7g",
  "11/7g59/bg17/bg71/7g12/7g16/eg35/7g121/bfffffbg51/3g17/7fffff3g128/7ffeg29/efeg48/7g16",
  "/eefffff7g10/ebg31/beffaffffeffffffffbg14/bfffffffffefeg192/bg17/bg18/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R07PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R07PosZMask1
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R07PosZMask2
private noncomputable def m5 : Nat := certificateQuadGeo2R07PosZMask3
private noncomputable def m6 : Nat := certificateQuadGeo2R07PosZMask4
private noncomputable def m7 : Nat := certificateQuadGeo2R07PosZMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R07PosZMask6
private noncomputable def m9 : Nat := certificateQuadGeo2R07PosZMask7
private noncomputable def m10 : Nat := certificateQuadGeo2R07PosZMask8
private noncomputable def m11 : Nat := certificateQuadGeo2R07PosZMask9
private noncomputable def m12 : Nat := certificateQuadGeo2R07PosZMask10
private noncomputable def m13 : Nat := certificateQuadGeo2R07PosZMask11
private noncomputable def m14 : Nat := certificateQuadGeo2R07PosZMask12
private noncomputable def m15 : Nat := certificateQuadGeo2R07PosZMask13
private noncomputable def m16 : Nat := certificateQuadGeo2R07PosZMask14
private noncomputable def m17 : Nat := certificateQuadGeo2R07PosZMask15
private noncomputable def m18 : Nat := certificateQuadGeo2R07PosZMask16
private noncomputable def m19 : Nat := certificateQuadGeo2R07PosZMask17
private noncomputable def m20 : Nat := certificateQuadGeo2R07PosZMask18
private noncomputable def m21 : Nat := certificateQuadGeo2R07PosZMask19
private noncomputable def m22 : Nat := certificateQuadGeo2R07PosZMask20
private noncomputable def m22c0 : Nat := certificateQuadGeo2R07PosZMask21
private noncomputable def m23 : Nat := certificateQuadGeo2R07PosZMask22
private noncomputable def m24 : Nat := certificateQuadGeo2R07PosZMask23
private noncomputable def m25 : Nat := certificateQuadGeo2R07PosZMask24
private noncomputable def m26 : Nat := certificateQuadGeo2R07PosZMask25
private noncomputable def m27 : Nat := certificateQuadGeo2R07PosZMask26
private noncomputable def m28 : Nat := certificateQuadGeo2R07PosZMask27
private noncomputable def m29 : Nat := certificateQuadGeo2R07PosZMask28
private noncomputable def m30 : Nat := certificateQuadGeo2R07PosZMask29
private noncomputable def m31 : Nat := certificateQuadGeo2R07PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo2R07PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo2R07PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo2R07PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo2R07PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo2R07PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo2R07PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo2R07PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo2R07PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo2R07PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo2R07PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo2R07PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo2R07PosZMask42
private noncomputable def m44 : Nat := certificateQuadGeo2R07PosZMask43
private noncomputable def m45 : Nat := certificateQuadGeo2R07PosZMask44
private noncomputable def m46 : Nat := certificateQuadGeo2R07PosZMask45
private noncomputable def m47 : Nat := certificateQuadGeo2R07PosZMask46
private noncomputable def m48 : Nat := certificateQuadGeo2R07PosZMask47
private noncomputable def m49 : Nat := certificateQuadGeo2R07PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo2R07PosZMask49
private noncomputable def m51 : Nat := certificateQuadGeo2R07PosZMask50
private noncomputable def m52 : Nat := certificateQuadGeo2R07PosZMask51
private noncomputable def m53 : Nat := certificateQuadGeo2R07PosZMask52
private noncomputable def m54 : Nat := certificateQuadGeo2R07PosZMask53
private noncomputable def m55 : Nat := certificateQuadGeo2R07PosZMask54
private noncomputable def m56 : Nat := certificateQuadGeo2R07PosZMask55
private noncomputable def m57 : Nat := certificateQuadGeo2R07PosZMask56
private noncomputable def m58 : Nat := certificateQuadGeo2R07PosZMask57
private noncomputable def m59 : Nat := certificateQuadGeo2R07PosZMask58
private noncomputable def m60 : Nat := certificateQuadGeo2R07PosZMask59
private noncomputable def m61 : Nat := certificateQuadGeo2R07PosZMask60
private noncomputable def m62 : Nat := certificateQuadGeo2R07PosZMask61
private noncomputable def m63 : Nat := certificateQuadGeo2R07PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo2R07PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo2R07PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo2R07PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo2R07PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo2R07PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo2R07PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo2R07PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo2R07PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo2R07PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo2R07PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo2R07PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo2R07PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo2R07PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo2R07PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo2R07PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo2R07PosZMask78
private noncomputable def m79 : Nat := certificateQuadGeo2R07PosZMask79
private noncomputable def m80 : Nat := certificateQuadGeo2R07PosZMask80
private noncomputable def m81 : Nat := certificateQuadGeo2R07PosZMask81
private noncomputable def m82 : Nat := certificateQuadGeo2R07PosZMask82
private noncomputable def m83 : Nat := certificateQuadGeo2R07PosZMask83
private noncomputable def m84 : Nat := certificateQuadGeo2R07PosZMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [59097, 22232, 6830, 64941, 59125, 63745, 197485, 67, 118209, 97484, 126869, 63910, 33961,
    102059, 27951, 217304, 172733, 127104, 124858, 17411, 17225, 63986, 44276, 167144, 134048,
    124870, 70656, 163987, 38539, 178294, 193, 120333, 107649, 120504, 120523, 102074, 212787,
    59272, 451, 86133, 16954, 63926, 17151, 72751, 42189, 29186, 134219, 136281, 39997, 64084,
    210789, 78190, 245553, 141795, 129283, 136734, 184444, 59848, 127430, 163283, 68032, 96076,
    164096, 137723, 86041, 227112, 175823, 113048, 51457, 65120, 167296, 108859, 170138, 41223,
    72443, 69019, 91859, 66650, 34443, 154601, 175036, 33606, 71048, 41244, 120827, 29905, 120728,
    124997, 28618, 44842, 22977, 1784, 86185, 120763, 65335, 25462, 100413, 117562, 91757, 95892,
    1191, 43509, 45104, 80741, 193598, 29486, 167251, 28624, 33750, 60063, 19169, 157234, 213163,
    200086, 179476, 60928, 99415, 2996, 214382, 99238, 107730, 8884, 989, 225671, 120909, 163693,
    64192, 160007, 151971, 180242, 119860, 60866, 99394, 175053, 100441, 178405, 35290, 61476,
    146555, 46515, 170325, 219138, 217340, 142121, 52485, 35000, 106727, 64450, 129605, 96426,
    175762, 26577, 60536, 18617, 154646, 68485, 35024, 92382, 115484, 178436, 77307, 212482,
    109270, 217446, 35783, 35445, 151225, 178368, 183579, 3935, 190125, 217398, 85742, 41539,
    9574, 42105, 67097, 206014, 38924, 125426, 121779, 180127, 180856, 127787, 26430, 203866,
    173719, 137848, 107052, 107235, 78845, 156787, 164912, 136107, 34777, 51832, 46667, 162765,
    25796, 46731, 8984, 61084, 54353, 185362, 205565, 74233, 61728, 117857, 101190, 52735, 217381,
    234529, 64515, 190334, 61925, 201917, 182461, 108676, 53142, 35582, 65548, 53257, 243723,
    35663, 203929, 106021, 158592, 107385, 4047, 169075, 145727, 10718, 3637, 39262, 108082,
    99766, 88036, 125868, 129799, 216859, 70848, 159012, 183668, 149858, 217434, 26125, 192535,
    47472, 96330, 141986, 61180, 3501, 44004, 54522, 164888, 24463, 164661, 19527, 121103, 52369,
    145700, 138597, 102981, 126931, 125419, 214860, 145757, 246418, 138623, 4205, 235859, 138669,
    177038, 141448, 82878, 103500, 88595, 4721, 222365, 169867, 235332, 83086, 217631, 150127,
    168861, 208920, 152539, 210924, 13134, 152561, 122642, 236779, 127236, 169670, 204317, 167500,
    122709, 152710, 217696, 122765, 143122, 13470, 27280, 150315, 143210, 140658, 222520, 217785,
    116495, 116518, 47793, 116539, 118052, 152921, 160800, 21002, 205749, 165719, 258664, 75121,
    103813, 140752, 48025, 239012, 218839, 181506, 5259, 252037, 104085, 68728, 75257, 169807,
    199430, 21454, 141565, 225185, 166021, 123305, 5592, 217903, 67509, 128268, 224834, 252690,
    191274, 62794, 150660, 48753, 149583, 131890, 62918, 211697, 14804, 94366, 214580, 204913,
    166113, 255147, 189160, 132192, 178880, 98077, 72178, 250171, 211886, 197211, 227816, 210527,
    167626, 123909, 94849, 57346, 33116, 117431, 100096, 65700, 29101, 72294, 243982, 124075,
    37753, 39521, 105023, 210563, 179634, 223296, 43352, 57610, 139970, 218032, 220425, 218477,
    199731, 95150, 199749, 168241, 80614, 100301, 133094, 251073, 158851, 218092, 49505, 87555,
    33305, 15762, 218108, 63514, 33932, 135643, 210986, 189178, 163045, 15870, 57880, 240905,
    172308, 263611, 241750, 135704, 226152, 218160, 76246, 155059, 33393, 238171, 166665, 218195,
    218220, 209528, 137544, 67868, 58308, 182097, 133664, 163604, 98742, 256296, 16474, 264977,
    16505]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [26, 25008, 25002, 50275, 41974, 6844, 29135, 44134, 22393, 44327, 22281, 25037, 40777, 28417,
    22710, 167135, 16974, 29390, 173947, 7079, 167176, 167184, 64016, 34001, 7113, 27952, 127135,
    196868, 78207, 17315, 59140, 203008, 200629, 31910, 7680, 519, 40921, 214734, 135885, 107925,
    65057, 78770, 44182, 6996, 40237, 188779, 108795, 595, 77926, 40471, 17062, 164189, 68431,
    81461, 119811, 28088, 136066, 164115, 7939, 155305, 24122, 1352, 51149, 51167, 60229, 169394,
    154610, 145443, 66009, 31515, 40996, 45232, 65963, 18410, 47488, 96197, 38711, 72753, 68084,
    45017, 60262, 18344, 45143, 1390, 91704, 120634, 65198, 2697, 184454, 60791, 192293, 190002,
    160385, 19005, 69448, 26027, 98266, 137864, 102415, 54369, 35355, 61717, 193698, 190203,
    246363, 82406, 39088, 30146, 85112, 102910, 88189, 157363, 200251, 118844, 60189, 40532,
    38564, 86204, 1214, 45088, 64272, 27972, 23197, 168821, 86490, 119201, 60808, 164341, 2788,
    218360, 1538, 218685, 134301, 51725, 164430, 31701, 216894, 107763, 217323, 60483, 46013,
    39906, 91450, 182397, 170378, 134343, 19278, 79657, 3084, 170522, 70411, 81261, 183021, 66574,
    30170, 11974, 99683, 100531, 198919, 10661, 82092, 47662, 195444, 141116, 88403, 35923,
    119418, 242887, 55323, 169628, 237630, 55420, 247084, 202224, 237234, 202246, 85806, 228926,
    213660, 224539, 169765, 202492, 204831, 68525, 166406, 144858, 168257, 238109, 155024, 178076,
    161927, 166800, 166884, 38194]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6786]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63766, 22305, 22350, 39839, 68981, 60334, 91504, 65008, 102180, 208754, 59813, 22763, 189757,
    650, 7701, 33665, 59741, 51670, 164302, 125386, 40332, 19590, 7206, 105874, 95930, 73081,
    120371, 77212, 102274, 61032, 129459, 35369, 211266, 210993, 248157, 42812, 55424, 13537,
    36757, 198679, 132236, 135554, 166817, 218911]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 56, 7153, 68981, 22482, 29148, 70962, 7423, 34261, 34130, 108198, 59488, 225217, 22829,
    60334, 167797, 95930, 164302, 1934, 77416, 40332, 24315, 91715, 50994, 189757, 7701, 8006,
    134444, 120942, 82436, 42390, 221376, 53479, 79139, 251881, 42812, 145851, 13224, 36757,
    169365]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22350, 7153, 39839, 68981, 40878, 65008, 225217, 102180, 22829, 22763, 189757, 51666, 164302,
    1934, 42390, 77416, 125386, 150449, 40332, 72919, 91715, 73081, 120371, 61665, 64250, 169024,
    221376, 141281]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [50275, 100715, 22393, 22350, 22281, 25029, 28497, 72639, 95821, 167135, 120488, 40777, 59388,
    50383, 189694, 44182, 7079, 67995, 42334, 39839, 7113, 17062, 196868, 155305, 6996, 34001,
    22710, 22502, 59140, 169958, 69025, 163968, 208754, 97844, 200629, 23172, 18344, 519, 108795,
    189757, 214734, 51167, 65008, 100165, 45017, 201681, 595, 65057, 78780, 162939, 73081, 964,
    102180, 168821, 91704, 173967, 100399, 28013, 169394, 33665, 7939, 192263, 60262, 29535,
    68994, 59813, 65194, 105874, 194715, 154610, 38711, 72753, 24122, 173988, 45232, 28088, 51149,
    60229, 25359, 121913, 45088, 81658, 1256, 51311, 136066, 164115, 184454, 115338, 92259, 3069,
    10121, 218643, 24800, 164189, 80710, 40332, 22930, 31515, 40996, 45143, 22763, 23253, 150289,
    157227, 190002, 71147, 120371, 2788, 160385, 218360, 1538, 19005, 71185, 18579, 43959, 169478,
    195355, 98266, 97572, 61032, 19853, 39906, 73374, 25688, 211252, 20077, 138418, 82203, 54369,
    117853, 47488, 246363, 142390, 81261, 183021, 92888, 66239, 195575, 32629, 43837, 30146,
    102910, 159163, 60662, 128874, 125386, 141281, 60189, 38564, 60215, 18358, 45201, 23197,
    44508, 81750, 86353, 77009, 169043, 34688, 60808, 81722, 77212, 206420, 1633, 121227, 164430,
    150941, 19681, 217323, 19792, 60483, 138110, 180825, 183789, 92320, 26097, 9360, 164707,
    46806, 9948, 20090, 98307, 65482, 170496, 61665, 79657, 3084, 84728, 35369, 3756, 211266,
    238685, 66918, 112506, 136654, 2420, 196968, 39088, 53019, 30170, 156813, 101739, 3530,
    184326, 54167, 157378, 138224, 127145, 26306, 53331, 188874, 118844, 82572, 53435, 3659,
    47662, 112445, 264292, 239873, 119418, 217582, 259800, 169628, 71934, 103599, 165417, 85806,
    55633, 194381, 195889, 13604, 110465, 245326, 108290, 213660, 181523, 165893, 169765, 116989,
    198675, 177731, 132236, 68525, 100250, 172009, 229685, 239474, 57288, 201111, 247285, 220012,
    216726, 155631, 226588, 213931, 173463, 243106, 70548, 15783, 144858, 186850, 168257, 135653,
    155024, 155087, 219076, 218911, 145212, 166884, 38194]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 29135, 41974, 63764, 22305, 28417, 44327, 70698, 167184, 64016, 167176, 127417, 17315,
    7680, 7701, 141257, 77926, 119840, 78207, 40237, 164025, 1352, 89693, 7553, 203008, 188779,
    183740, 51371, 59741, 65963, 18410, 51233, 40471, 51725, 26027, 115399, 190203, 101205,
    129770, 145443, 120834, 86204, 1214, 118427, 34572, 19590, 7664, 7206, 125189, 119201, 164341,
    134301, 102274, 164486, 174668, 26601, 170522, 198919, 60605, 23564, 170631, 99710, 41592,
    195444, 248157, 74655, 42814, 221577, 202224, 39485, 13537, 236120, 135554, 166406, 238109,
    178076, 166817, 178143]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [44108, 26, 16825, 27931, 29135, 63764, 22305, 68781, 64016, 59424, 168387, 19590, 164025,
    60026, 31360, 34179, 1311, 17579, 7206, 172785, 115399, 145443, 66141, 1214, 72919, 158541,
    26027, 100798, 102274, 24646, 164486, 174668, 170522, 64250, 105957, 198919, 194785, 99710,
    121650, 74122, 164910, 46381, 82639, 39485, 13537, 236120, 219937]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 30875, 29135, 27931, 25008, 16825, 63764, 25002, 41974, 22305, 6844, 167184, 44134, 28417,
    64016, 7680, 29502, 68981, 78207, 17315, 17579, 1356, 7553, 203008, 77926, 27952, 40237,
    188779, 51233, 51371, 190203, 195444, 145443, 167176, 31910, 72919, 60069, 40471, 64185,
    119201, 46013, 136886, 170522, 198919, 35639, 40597, 248157, 238109, 178076]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [44108, 63764, 27931, 16825, 68781, 28417, 30922, 22305, 44134, 68981, 176253, 60026, 167176,
    167808, 203008, 33995, 31360, 188779, 1311, 17579, 59985, 1352, 20096, 115399, 28250, 72919,
    118427, 7206, 179092, 219110, 91782, 158541, 52042, 25837, 78071, 79737, 97634, 32584, 118826,
    99710, 35639, 212425, 74161, 82639, 179392, 131301, 123388, 236120, 249646, 91202]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 30875, 6854, 25002, 41974, 50275, 44134, 6844, 23989, 44327, 22438, 7113, 25037, 7153,
    16974, 167836, 44182, 225217, 50478, 28417, 78207, 167135, 44248, 59140, 40878, 29502, 31780,
    214734, 29390, 167176, 150449, 167797, 519, 40921, 40237, 77926, 78770, 127135, 31910, 188779,
    167184, 7423, 34261, 51149, 169394, 7939, 22482, 155307, 27952, 38711, 24298, 120634, 119811,
    51167, 76930, 40471, 22829, 18024, 24122, 25308, 164115, 68981, 96197, 68431, 118427, 91715,
    97546, 60069, 120685, 53479, 38564, 200875, 45017, 72919, 64272, 102180, 175853, 1356, 8276,
    23253, 60791, 29948, 190002, 71244, 169896, 26536, 183789, 61717, 61126, 170522, 39088, 85104,
    10405, 221376, 200251, 23564, 77416, 185273, 195444, 40532, 40332, 68084, 7776, 86204, 27972,
    91704, 65963, 184454, 34688, 119201, 71147, 164341, 84558, 197975, 31701, 182372, 170232,
    98266, 102294, 137864, 170376, 134343, 19278, 184822, 61665, 102415, 35355, 214407, 69304,
    200122, 107962, 93208, 136886, 114517, 190203, 246363, 35473, 28244, 134782, 189251, 118742,
    42767, 103041, 4004, 53109, 42390, 100531, 88189, 107831, 26904, 127924, 157395, 112445,
    141116, 10818, 134979, 138655, 35923, 265323, 55015, 202150, 203030, 126061, 86890, 202246,
    258918, 85806, 131069, 122796, 233509, 169765, 202492, 173517, 168257, 238109, 221302, 238649,
    16329, 206176, 263402, 260362, 38194]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 29135, 25008, 56, 40405, 22320, 40777, 40278, 7680, 6996, 135885, 70962, 22393, 29148,
    65057, 34001, 7079, 108198, 65791, 64016, 24315, 60262, 45232, 1390, 8006, 168407, 221340,
    134444, 60808, 70411, 81261, 82406, 122001, 79139]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [25008, 29135, 22350, 39839, 22281, 100715, 7079, 65008, 59363, 7680, 22393, 40777, 196868,
    6996, 17062, 34001, 18344, 22763, 28088, 65057, 28013, 102149, 154610, 150060, 46999, 145443,
    64016, 164189, 45088, 60262, 45232, 65198, 68625, 64185, 60808, 189934, 217323, 39906, 81261,
    122001, 216726, 178076]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [7, 29135, 25008, 58, 40405, 63739, 22320, 40278, 7680, 59388, 70962, 22393, 135885, 29148,
    167312, 207342, 108198, 65791, 59363, 77004, 1311, 45232, 60006, 72947, 8006, 60125, 168407,
    221340, 134444, 108912, 140498, 81261, 92883, 82436, 79139, 71919]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [58, 40405, 27931, 100715, 22350, 59210, 39839, 40278, 59388, 24051, 7680, 38496, 422, 59363,
    128798, 40777, 34001, 234472, 29686, 102149, 150060, 46999, 108198, 24315, 45088, 7675, 28013,
    168407, 64185, 1538, 73523, 160375, 101717, 98039, 81261, 92883, 69337, 122001, 173177,
    121643, 209160, 235065, 220140]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [25002, 50275, 30875, 27931, 100715, 22350, 41974, 44134, 25037, 44327, 167135, 44257, 120488,
    40777, 28417, 189694, 44248, 59363, 17157, 140241, 39839, 40878, 168387, 65008, 167176, 34001,
    169958, 29502, 214734, 118427, 200629, 45201, 7323, 128798, 78780, 31910, 38711, 203008,
    44520, 216252, 102149, 40471, 155307, 22502, 211180, 154610, 101932, 24298, 72919, 91782,
    38564, 45220, 102180, 22763, 60069, 188779, 68981, 80710, 27972, 23197, 207342, 28013, 73775,
    197975, 189934, 80935, 224439, 150060, 53479, 1356, 1256, 29948, 1538, 149314, 1633, 19101,
    114352, 45857, 142140, 98266, 102294, 164576, 121942, 61665, 102415, 79657, 98039, 114525,
    3756, 238685, 28244, 81261, 142333, 122001, 10380, 54061, 10405, 77416, 47662, 40332, 45088,
    18358, 86343, 150289, 184454, 86353, 64185, 169043, 119201, 71147, 149882, 2788, 218675,
    212143, 92135, 121227, 79929, 35323, 52042, 172907, 182374, 160375, 46013, 101717, 183789,
    32475, 113646, 19308, 200105, 82203, 218623, 170496, 138442, 164764, 196968, 34871, 66239,
    218643, 118738, 90057, 122321, 85084, 102910, 26300, 204061, 82465, 71633, 32188, 138224,
    60662, 128874, 35639, 121643, 188874, 82092, 10761, 62052, 53435, 112445, 193790, 119418,
    169628, 254935, 217663, 237234, 160756, 131069, 218790, 261620, 179392, 110479, 165676,
    160278, 118924, 103798, 131301, 139255, 169765, 244342, 123388, 263202, 94326, 239266, 216726,
    27648, 155631, 105109, 207293, 249261, 261569, 213931, 111759, 253594, 205238, 77752, 148824,
    179688, 144858, 215496, 173519, 220132, 221302, 181995, 146303, 263402, 249370, 263138,
    218911, 38194]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26, 22393, 23989, 6844, 22281, 28497, 22438, 22710, 7113, 40237, 150449, 196868, 7079, 77926,
    51149, 225217, 7553, 519, 108795, 136066, 51371, 164115, 7939, 60262, 60229, 120685, 73081,
    17062, 78207, 65057, 23253, 190002, 218360, 61126, 85104, 221376, 125386, 24800, 59140, 96197,
    164189, 72753, 45017, 29535, 168821, 65963, 60808, 120371, 160385, 19005, 28764, 73523,
    217323, 61032, 19246, 184822, 3084, 246363, 170522, 183021, 39088, 88189, 23564, 82572,
    141116, 134979, 219343, 237630, 110161, 85806, 213660, 119497, 111366, 238109]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22393, 67995, 28497, 115027, 22281, 17062, 470, 33995, 7079, 59388, 176253, 7113, 16825, 84332,
    176607, 33665, 7939, 163968, 30922, 179092, 44182, 95982, 72753, 519, 100399, 69025, 42334,
    22710, 100165, 149929, 189757, 44489, 183740, 73081, 28937, 59972, 60203, 17579, 164129, 7664,
    168821, 85675, 60229, 115338, 77212, 211266, 246363, 92888, 159163, 125386, 74161, 24315,
    1311, 31356, 60026, 51311, 105874, 164115, 120371, 28764, 217323, 61032, 60483, 19246, 20096,
    65482, 137630, 3069, 3084, 136654, 183021, 43837, 103043, 30146, 119064, 147833, 188891,
    264292, 129031, 181322, 85806, 55626, 222467, 108290, 163504, 120224, 226588, 23894]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [6854, 58, 23989, 22482, 6844, 44182, 105815, 59210, 16960, 22438, 470, 40237, 69025, 31780,
    38496, 150449, 77926, 51149, 127135, 59388, 72753, 164129, 68086, 167797, 164115, 7939, 26536,
    422, 59140, 519, 34261, 183740, 23253, 129647, 46156, 65482, 61126, 46999, 221376, 122238,
    78207, 225217, 200875, 24315, 45017, 86204, 175853, 65963, 25308, 44786, 168407, 68625,
    170232, 73523, 81589, 167948, 134343, 184822, 9887, 23487, 102741, 20090, 10011, 214407,
    246363, 39089, 69337, 88189, 23564, 31094, 141116, 202150, 209160, 139163, 196250, 235065,
    27694, 258541, 15696, 238109, 158224]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [7, 6854, 23989, 22393, 115027, 6844, 105815, 67995, 7113, 470, 108753, 59388, 176253, 6913,
    33995, 179092, 31423, 78207, 95982, 7567, 7291, 22710, 22438, 28941, 836, 422, 225217, 1158,
    149929, 44489, 65035, 18502, 125578, 88189, 122238, 59972, 60203, 24315, 1311, 31356, 164129,
    25447, 68015, 84815, 34261, 85675, 25308, 28738, 164337, 8777, 20096, 229106, 119064, 31094,
    74161, 188891, 39299, 264292, 244264, 209160, 139163, 14711, 235065, 27694, 226588]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [44108, 27931, 6830, 100715, 22350, 22393, 97484, 72639, 68969, 101932, 6877, 120488, 163968,
    189694, 176253, 172725, 31230, 22502, 38539, 59388, 16916, 158467, 212787, 33995, 78726,
    120504, 65008, 33598, 164189, 95892, 173988, 29535, 149929, 60026, 25230, 561, 156580, 7437,
    170045, 50682, 184263, 72387, 95861, 44489, 179092, 100399, 227112, 59972, 100165, 1191,
    31356, 31360, 7462, 65325, 29486, 81658, 7664, 28937, 43498, 119682, 1256, 23197, 59756,
    156438, 81161, 128777, 19570, 86041, 1311, 87437, 164230, 44894, 105874, 78780, 188756, 25504,
    184637, 65370, 65913, 193598, 45201, 168821, 65071, 187337, 175823, 25620, 219110, 146913,
    207352, 29173, 18887, 992, 22835, 223873, 38924, 150289, 184454, 1449, 125446, 164337, 168020,
    118708, 114352, 52042, 98254, 18568, 170443, 53541, 138564, 19785, 60483, 97950, 96187, 8984,
    9005, 189215, 26407, 40027, 114312, 167873, 149291, 81722, 134654, 107052, 1633, 24216, 26478,
    71185, 19681, 99238, 23044, 108096, 35000, 96272, 92259, 121942, 73374, 212335, 20096, 185362,
    164764, 115399, 120032, 120072, 3756, 42268, 81917, 145568, 3329, 67007, 72537, 130206, 93293,
    219231, 195076, 60662, 109486, 128874, 35663, 152120, 74102, 127941, 127518, 185076, 125386,
    29893, 164910, 82639, 218592, 2763, 87701, 182367, 120371, 121805, 180551, 117629, 193462,
    203866, 192347, 141930, 38801, 45857, 66394, 198366, 80935, 219200, 114396, 33795, 175936,
    130001, 3084, 26732, 115543, 151225, 66471, 214825, 93237, 184291, 216909, 43667, 66941,
    115564, 90003, 197991, 109010, 10265, 182461, 165065, 32322, 32188, 119064, 229468, 158592,
    91319, 226459, 10718, 147990, 10761, 61254, 4073, 47662, 74161, 118367, 35726, 102981, 211328,
    71367, 122242, 108221, 88306, 183750, 24603, 107712, 140373, 129616, 25688, 25837, 64465,
    78071, 82257, 101171, 11072, 3069, 61665, 117760, 97634, 79837, 150060, 114517, 66452, 97653,
    10161, 119915, 53941, 115612, 164888, 182470, 93353, 243723, 138224, 121103, 47169, 10657,
    53435, 10136, 2420, 29279, 188874, 26984, 181022, 115828, 219235, 62135, 142463, 182506,
    257665, 193767, 165138, 198992, 218720, 227495, 157610, 54811, 185556, 264292, 219311, 35970,
    28794, 260171, 74688, 82878, 12525, 128010, 109808, 88481, 4404, 4427, 251148, 223815, 219381,
    151354, 168087, 253035, 128030, 190539, 12747, 223641, 147056, 185799, 206553, 219510, 219532,
    110193, 237234, 181365, 122674, 88729, 143084, 185844, 13448, 27280, 150315, 79241, 160793,
    207792, 216361, 13735, 219637, 118052, 247857, 253733, 21002, 213627, 219651, 212754, 222865,
    62595, 103813, 182597, 182613, 212531, 247883, 110613, 216408, 156838, 155748, 48111, 103881,
    106173, 257325, 101326, 196039, 192885, 13984, 160984, 153162, 215285, 234177, 48368, 123072,
    169765, 139342, 248635, 200423, 176345, 176063, 165979, 216842, 100625, 258520, 116989, 67483,
    219727, 212905, 48565, 219737, 223185, 123581, 212654, 68910, 161416, 75450, 111262, 56700,
    62848, 200460, 219765, 230093, 236566, 14804, 217917, 137193, 137201, 68503, 196283, 262340,
    219830, 233559, 249646, 260302, 265114, 181705, 48931, 212991, 27527, 14961, 118161, 189336,
    72178, 177844, 37468, 161539, 201228, 221780, 214342, 219891, 98586, 210480, 166361, 132684,
    206747, 139666, 212364, 240045, 27625, 219989, 216817, 113722, 191617, 220016, 155631, 105069,
    43798, 220064, 226588, 161739, 199731, 213931, 57689, 147234, 101507, 251073, 158169, 189574,
    218108, 156543, 218124, 133258, 220112, 91202]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [181995, 77847, 215586, 200573, 202795, 16069, 137384, 184405, 124290, 232663, 214204, 126607,
    231623, 245825, 76415, 133554, 166777, 210646, 253969, 203059, 166905, 230343, 220255, 146403,
    220256, 140164, 187136, 234606, 162114, 126680, 58828, 182902, 133909, 160222, 76722, 112253,
    98111, 196769, 208677, 220287, 241156, 50175, 220327, 220348, 151492, 59037, 159992, 238327,
    246319]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [59097, 64941, 50275, 63764, 22281, 16825, 67, 118209, 68781, 25029, 155305, 6996, 27951, 44182,
    30922, 44291, 59272, 7113, 70656, 168387, 124870, 34001, 120523, 42334, 120333, 39839, 217304,
    167808, 59424, 63986, 67995, 145443, 33961, 129309, 68440, 28647, 136246, 1784, 91859, 59848,
    176607, 69025, 40450, 201681, 44508, 31832, 173963, 189757, 129277, 175036, 40302, 40777,
    184444, 91738, 162939, 188743, 154601, 25359, 45015, 102180, 7206, 179937, 34443, 80710,
    40332, 17579, 69019, 19590, 22763, 117562, 43509, 60229, 172785, 170138, 80773, 99437, 192263,
    45088, 134219, 208754, 124997, 51149, 68032, 69201, 8255, 157227, 107260, 176830, 99461,
    214382, 219138, 19177, 117853, 109270, 81261, 184326, 169075, 112445, 44067, 7759, 73081,
    119546, 121779, 1538, 91891, 121227, 141366, 92204, 61032, 34759, 34777, 19853, 96426, 88060,
    52632, 212482, 211266, 246363, 178372, 159163, 118826, 74122, 127981, 24800, 216853, 60750,
    120763, 41196, 8699, 125172, 160015, 115338, 71120, 160385, 206420, 158541, 8822, 125508,
    164430, 134270, 146555, 100798, 46674, 208788, 121405, 9360, 205565, 96316, 213189, 53142,
    157378, 127954, 3659, 108090, 141281, 46381, 242661, 239873, 119418, 141448, 30304, 55626,
    131113, 235575, 110479, 163504, 143420, 161093, 165893, 37210, 169807, 199430, 21454, 144116,
    217901, 198679, 104253, 256664, 48790, 253490, 233051, 33106, 201111, 233730, 238610, 117509,
    213039, 257239, 218061, 57676, 173463, 220103, 95136, 220564, 186850, 210986, 158222, 155024,
    133726, 133738, 16527, 16619, 211126, 173625, 38374, 172671, 84198, 264441, 219001]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [42305, 6861, 16867, 22574, 127104, 22232, 115027, 95821, 79709, 126869, 6959, 196868, 17523,
    150989, 91757, 29697, 8417, 64107, 50383, 68135, 59140, 136734, 65194, 137798, 22305, 72443,
    18358, 41244, 141795, 71147, 180933, 174668, 61728, 47488, 105957, 198919, 72753, 60215,
    18307, 72919, 60262, 45232, 45143, 51311, 113048, 164115, 126834, 51229, 84387, 25959, 216110,
    193671, 18579, 45942, 41397, 51903, 26097, 79737, 183021, 127145, 85806, 39485, 116539,
    256231, 179634, 168257, 135653]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [42305, 6861, 22574, 126893, 25167, 16942, 7053, 22232, 115027, 95821, 22688, 50383, 78196,
    16909, 79709, 64107, 31423, 6959, 8417, 17157, 60315, 7701, 211180, 29697, 68135, 137798,
    59488, 59987, 45143, 101962, 84387, 71147, 180933, 18579, 45942, 174668, 184817, 47488, 76892,
    22418, 18307, 41145, 45232, 41020, 59708, 51024, 65194, 126834, 60377, 119206, 149882, 173718,
    180823, 51903, 79737, 35482, 183021, 81097, 84785, 247079, 20710, 202235, 260924, 256231,
    111405, 21607, 57315, 248027, 50139, 58992]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [197485, 42305, 17225, 7053, 127104, 167176, 115027, 126869, 163987, 68981, 95821, 31423,
    150991, 91757, 22232, 102074, 188779, 68135, 59987, 136734, 72443, 17523, 65194, 45942, 60203,
    18358, 41244, 25447, 128798, 173719, 178405, 61728, 47488, 183021, 32584, 35639, 70995, 72753,
    72919, 60262, 118427, 45143, 1352, 141795, 84332, 66650, 51311, 113048, 91782, 71147, 100441,
    189594, 18579, 51903, 79737, 224439, 3143, 136654, 74049, 116495, 116539, 131301, 120224,
    236118, 179634, 179688, 135653, 220501, 203322, 146387]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [42305, 6861, 22574, 126893, 25167, 7053, 22232, 115027, 95821, 78196, 63976, 17157, 17523,
    64107, 31423, 170063, 25447, 188779, 68135, 102074, 60203, 96004, 24522, 60315, 107031, 7701,
    7873, 211180, 137798, 59987, 164129, 101962, 8586, 45942, 184817, 35639, 70995, 79690, 18307,
    41145, 18358, 41020, 128798, 51311, 113048, 60364, 119206, 173718, 170291, 38982, 121923,
    51903, 10086, 183021, 32584, 93365, 147833, 163125, 127466, 84785, 256231, 48725, 174790,
    57315, 248027, 179688, 30711, 58588, 146387, 50139, 87586]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [63764, 16825, 42305, 33532, 6861, 16849, 68781, 25037, 126893, 95813, 155305, 22574, 30922,
    115027, 16942, 7053, 22688, 31892, 78196, 6996, 31423, 42334, 25167, 59368, 27951, 168387,
    59424, 28168, 145443, 67995, 167808, 59231, 76892, 17157, 65793, 253, 34001, 127328, 7113,
    39839, 217304, 33961, 7061, 41113, 72802, 44479, 28647, 64107, 63976, 70656, 140246, 159750,
    78571, 68440, 129259, 1168, 107031, 201681, 69025, 40428, 124956, 137798, 91647, 60315,
    173963, 7701, 44508, 101962, 7759, 64271, 45015, 7793, 102180, 19590, 134134, 207076, 41079,
    175026, 233163, 98758, 40450, 59987, 25901, 33750, 31887, 7873, 8162, 17948, 80773, 81335,
    85831, 60203, 40332, 41145, 192263, 70322, 60262, 184426, 85675, 59708, 124997, 51149, 51024,
    187348, 172785, 25359, 79690, 1077, 17579, 24522, 30963, 1140, 208754, 117562, 211180, 29537,
    99437, 19177, 208788, 114494, 93365, 170063, 18307, 7206, 65335, 41020, 8255, 65388, 115338,
    149882, 173718, 120951, 78930, 34759, 46022, 101717, 137485, 180823, 87762, 160408, 170387,
    184817, 88060, 20076, 174531, 149410, 121033, 159169, 152107, 20438, 127466, 119577, 108090,
    43882, 20475, 84785, 60750, 69019, 33768, 22763, 34335, 91784, 25959, 10845, 41196, 1883,
    125172, 125191, 71120, 91891, 160357, 170291, 1678, 141366, 38982, 34671, 8586, 164548,
    197799, 100798, 195500, 92204, 24646, 18603, 23380, 84701, 121923, 105852, 197454, 223597,
    92320, 129537, 220549, 51903, 46096, 81785, 52632, 137628, 11147, 142377, 178372, 35482,
    119758, 93259, 179542, 128810, 128972, 73632, 53142, 180912, 118826, 170560, 81097, 170671,
    102968, 125868, 115871, 12251, 255441, 243392, 213383, 119418, 88473, 265332, 247079, 20710,
    129050, 202235, 122764, 260924, 177340, 4902, 83521, 256664, 48725, 174790, 226027, 123698,
    136222, 75790, 181845, 21607, 248027, 233730, 193000, 238610, 117509, 49379, 57666, 172193,
    135704, 30711, 220729, 182883, 241215, 50139, 87586, 95707, 16738, 265062]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22281, 50275, 59097, 95798, 67, 44182, 63986, 59488, 59337, 6959, 44291, 45258, 17100, 1784,
    79709, 828, 170138, 31832, 28670, 65194, 119546, 18579, 45942, 61032, 40078, 205555, 16909,
    45088, 184444, 43509, 29697, 84418, 126834, 73300, 157227, 8822, 66098, 176828, 46749, 46757,
    79737, 109270, 107777, 81261, 54247, 102997, 185432, 205800, 238925, 212443, 131604, 256231,
    201111, 218061, 146387, 219001]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22281, 95798, 6959, 184548, 44217, 22786, 59337, 72666, 40524, 16909, 79709, 70995, 17100,
    187755, 105815, 45258, 68454, 112945, 184444, 124912, 24341, 40553, 127787, 10885, 32457,
    18579, 45942, 61032, 68810, 45088, 128624, 113300, 7591, 31824, 28670, 84418, 73081, 73258,
    120886, 109049, 42556, 38668, 167904, 66098, 176807, 176828, 40078, 46749, 46757, 26122,
    130294, 172963, 221377, 74346, 147833, 54247, 11726, 141138, 185432, 238925, 220762, 256231,
    260260, 161501, 166294, 15471, 218061, 240063, 155280, 174886, 133493, 197363, 158873]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22281, 59097, 95798, 40524, 44217, 79709, 70995, 188771, 187755, 77926, 40777, 95989, 18358,
    25447, 112945, 68454, 108753, 78659, 105815, 28670, 60364, 61032, 78980, 213082, 120523,
    68810, 96004, 45088, 164129, 128624, 73081, 73258, 52529, 205555, 86548, 175131, 10086,
    220812, 147833, 203170, 11726, 163125, 71705, 141138, 216853, 35963, 183841, 220762, 212443,
    201111, 70129, 218536, 212719, 218051, 154513]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [39799, 59097, 95798, 63921, 24026, 22786, 40524, 70995, 7819, 164120, 108753, 44217, 77926,
    105815, 95989, 1106, 112945, 78753, 68454, 78659, 188771, 84386, 38960, 78980, 20406, 68810,
    96004, 86052, 45258, 113300, 51380, 71065, 51205, 73258, 109049, 42556, 38668, 10885, 176807,
    201875, 40078, 26122, 32499, 86548, 102828, 221377, 220812, 108131, 61191, 10523, 11726,
    163125, 71705, 141138, 213082, 103191, 201020, 220762, 257193, 230104, 265268, 201110, 212028,
    15471, 191604, 212719, 218051, 264045, 174886, 158873]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [59097, 64941, 41974, 67, 50275, 22281, 25037, 27951, 115027, 30922, 126869, 7113, 70656, 34001,
    120523, 105815, 120333, 124870, 470, 39839, 167176, 217304, 136246, 67995, 6996, 168387,
    70995, 201681, 91859, 176607, 77926, 68440, 31423, 60203, 207342, 141795, 168928, 175036,
    40288, 40777, 102074, 1077, 194697, 79750, 68060, 6913, 22930, 18358, 25447, 188779, 129277,
    7291, 7873, 162939, 68046, 41223, 95982, 40450, 120827, 85675, 117562, 17157, 59987, 141812,
    25460, 184240, 17922, 81047, 24315, 120763, 27972, 86482, 51356, 128798, 66650, 65035, 169478,
    80718, 40332, 96004, 17579, 102180, 164129, 84815, 113048, 211180, 9052, 98266, 96426, 46731,
    54353, 127460, 66632, 112445, 65335, 151142, 60364, 121779, 81733, 206422, 107250, 189594,
    34777, 40061, 137485, 205555, 78980, 79657, 224439, 98039, 134749, 178372, 28250, 32584,
    35603, 35639, 163125, 62052, 108090, 125419, 60750, 1352, 86343, 100413, 22763, 18420, 169043,
    29948, 149882, 28738, 26009, 125508, 164430, 60928, 2996, 8863, 142121, 197799, 52485, 97572,
    79588, 84701, 220549, 52632, 212482, 3143, 10086, 53142, 74049, 147833, 26306, 216853, 178527,
    35957, 62306, 239873, 119418, 181077, 152539, 165472, 122742, 141672, 116374, 140658, 74994,
    171389, 237756, 131301, 120224, 37210, 199430, 21454, 265352, 123388, 217903, 227226, 252690,
    256664, 94326, 174790, 6019, 70129, 139830, 218536, 169286, 98678, 132973, 49379, 218051,
    249261, 261569, 95136, 261559, 179688, 220572, 210986, 238952, 263611, 58588, 128546, 133726,
    133738, 146387, 172538, 201721, 172593, 16619, 211126, 221007, 65768, 124643, 89608, 33519,
    16746, 140225]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [118209, 68781, 63764, 197485, 44134, 16825, 22232, 17225, 33961, 63986, 7053, 129309, 155305,
    68981, 422, 42334, 136734, 189757, 59848, 69025, 188743, 1158, 41244, 44842, 29186, 184444,
    150991, 31832, 91757, 1784, 118427, 44508, 43509, 113598, 51457, 170138, 88060, 59272, 72443,
    124997, 91782, 73081, 69201, 173719, 175053, 178405, 121227, 141366, 219138, 169075, 127981,
    44067, 45015, 45088, 69019, 60069, 134219, 25483, 65120, 8699, 115338, 77212, 216110, 19101,
    92033, 52030, 65238, 100798, 61032, 154646, 9360, 170496, 137630, 61728, 46198, 211266,
    246363, 118826, 67097, 177038, 217663, 42845, 55626, 110479, 163504, 143420, 161176, 198675,
    104253, 236118, 233730, 179634, 257239, 173463, 243106, 15762, 186850, 238116, 135704, 251387]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [118209, 68781, 63764, 42305, 16825, 95798, 78659, 155305, 63986, 167808, 59272, 25167, 24522,
    129309, 7053, 422, 44508, 189757, 44616, 31832, 113598, 108753, 42334, 69025, 1784, 17523,
    173963, 101962, 60229, 69201, 8255, 7759, 192263, 112945, 51235, 187348, 73081, 233163,
    117694, 170291, 61032, 213168, 184326, 127981, 41145, 45015, 45088, 69019, 118427, 30963,
    18401, 91784, 65388, 73258, 192276, 51944, 8699, 1883, 115338, 71120, 119206, 216110, 8822,
    141366, 8586, 164548, 100798, 92204, 78930, 52529, 154646, 180823, 51903, 9360, 73621, 246363,
    194794, 118826, 125834, 170560, 169075, 44067, 4171, 242661, 162451, 192817, 55626, 235575,
    110479, 247512, 161176, 75647, 233730, 179634, 238610, 213039, 257239, 57676, 264041, 186850,
    238116, 135704, 105678, 172671, 50139, 264441]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 25002, 44134, 193, 28431, 59363, 108753, 44389, 22232, 33961, 63986, 451, 7043, 68981,
    140241, 78659, 136734, 112945, 184436, 182986, 44842, 140291, 120668, 66072, 1158, 41244,
    245553, 113598, 91757, 71705, 422, 17185, 24298, 1784, 29186, 51457, 65120, 225671, 19626,
    129825, 178405, 125578, 39262, 67097, 53479, 96197, 72443, 118427, 18913, 1361, 68015, 120868,
    60069, 134219, 86353, 115338, 216110, 158533, 8777, 92033, 26480, 52030, 92382, 170496,
    109500, 85133, 129799, 177038, 217663, 162451, 55626, 218443, 179392, 110479, 185978, 139431,
    14711, 14724, 235065, 212957, 179634]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 30839, 16825, 28431, 108753, 24026, 22416, 30860, 7053, 44389, 107033, 119678, 120668,
    120747, 182986, 42334, 17870, 68981, 25167, 24522, 51235, 422, 17185, 225671, 117694, 19626,
    34671, 125578, 24298, 1158, 44826, 45015, 30963, 208754, 73258, 1883, 115338, 71120, 79929,
    38960, 24613, 88060, 109111, 213168, 24770, 28263, 85133, 71705, 214856, 242661, 213383,
    177038, 222735, 152580, 217655, 162451, 192817, 185925, 146508, 219792, 233730, 253937,
    257239]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [30839, 16825, 30860, 16849, 95798, 25037, 31892, 115027, 7053, 31423, 42334, 168387, 108753,
    63819, 70995, 25167, 78275, 30922, 63921, 16942, 24026, 6996, 59231, 253, 6913, 65793, 31470,
    105815, 7819, 72666, 77926, 129309, 207076, 59987, 45015, 187755, 176607, 59666, 22982, 17870,
    98758, 84386, 78659, 1168, 119678, 7701, 39874, 124956, 101962, 95982, 40450, 96004, 1106,
    91647, 18358, 60315, 159752, 134134, 51235, 51356, 175036, 120668, 79750, 24180, 17157, 81335,
    64271, 28517, 90875, 179150, 72802, 188779, 40902, 184426, 187348, 41079, 41223, 60203, 95989,
    1077, 1361, 25447, 1140, 18401, 210797, 85675, 128798, 211180, 29537, 97983, 72994, 172785,
    233163, 73099, 34671, 137485, 7759, 24522, 69019, 30963, 34335, 38960, 99437, 228190, 189592,
    65449, 109556, 46022, 180823, 51903, 61191, 10523, 35603, 113620, 80718, 68810, 86052, 164129,
    68454, 81047, 10845, 109049, 117694, 19626, 250050, 60364, 1897, 115338, 29948, 71120, 206280,
    149882, 38982, 120951, 8863, 197799, 78930, 34777, 84701, 223597, 42655, 170387, 114494,
    149410, 213168, 142377, 20406, 216322, 125834, 125845, 112441, 71705, 213082, 96203, 208754,
    73258, 126910, 86374, 51944, 197767, 201875, 52485, 18603, 46659, 40061, 46674, 197454,
    129537, 220549, 46096, 9857, 101101, 52632, 20120, 218623, 137628, 174531, 86548, 78980,
    109111, 35377, 10086, 93259, 130294, 141947, 88182, 220812, 213189, 136366, 175978, 152107,
    96383, 82573, 170560, 11726, 2573, 163125, 138593, 10775, 155919, 108082, 141138, 43882,
    157511, 263850, 261644, 103191, 152226, 214856, 130497, 170952, 239873, 243392, 213383,
    181077, 217655, 202235, 122764, 192817, 83521, 48725, 48810, 117146, 174790, 183444, 240685,
    75790, 15238, 181845, 153936, 15471, 233730, 220044, 154964, 33182, 218534, 253937, 238610,
    212719, 15569, 132973, 257239, 218051, 264041, 133001, 253797, 261559, 105132, 179688, 140053,
    198165, 221206, 203662, 182869, 191931, 112002, 58560, 133835, 201721, 228825, 228839, 105678,
    41913, 176212, 141173, 50139, 89610, 87586, 154513, 95707, 33519, 265062]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [59097, 63764, 39799, 22281, 68781, 95813, 155305, 217304, 167808, 34001, 127328, 44508, 76892,
    7061, 129259, 40777, 68440, 27951, 140246, 40524, 69025, 170063, 201681, 137798, 7113, 41145,
    192263, 117562, 8255, 65388, 96426, 93365, 20475, 84785, 39839, 28168, 41113, 120763, 91859,
    102180, 7206, 65335, 192276, 151142, 125191, 121779, 100798, 160408, 205555, 175131, 35639,
    183593, 162451, 258234, 253542, 248027]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [59097, 63764, 39799, 95813, 126893, 22574, 155305, 22688, 22786, 34001, 44508, 167808, 127328,
    187323, 68440, 17070, 7061, 140246, 27947, 40524, 70715, 7113, 69025, 39839, 76892, 129259,
    59475, 32459, 28168, 170063, 41145, 192263, 60249, 65388, 9193, 86091, 221377, 24795, 93365,
    41113, 38564, 141750, 87423, 44857, 7206, 65335, 192276, 151142, 125191, 42556, 38668, 73187,
    100798, 46712, 81785, 11147, 203495, 96647, 69579, 108131, 102968, 20475, 87492, 84785, 27014,
    79092, 214841, 235902, 183938, 230104, 80545, 265268, 248027, 63435, 85547, 175528]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [59097, 63754, 39799, 41974, 59272, 40777, 22465, 184675, 201681, 27951, 7113, 51335, 1352,
    129259, 40261, 117562, 87423, 68015, 60249, 39839, 44826, 22930, 141750, 44857, 180773,
    151142, 54353, 11131, 41113, 1158, 102180, 33768, 60069, 189225, 24613, 136107, 97572, 46704,
    52194, 205555, 175131, 79657, 53705, 185033, 24795, 27014, 152276, 214841, 235902, 140603,
    210234, 162451, 185925, 208100, 219792, 95049, 212729, 63435, 261569, 259107, 203344]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [33942, 63754, 39799, 63764, 41974, 95813, 126885, 22688, 187323, 44203, 59272, 22786, 51335,
    160018, 201695, 69025, 68440, 59198, 59154, 170063, 68015, 155322, 184675, 60249, 178364,
    44826, 41145, 18033, 141750, 87423, 44857, 170207, 76892, 140246, 41113, 22930, 18245, 1352,
    41020, 59475, 73039, 97509, 81513, 42556, 114259, 150921, 24613, 19837, 52194, 185033, 146953,
    179542, 221377, 53239, 24795, 93365, 213066, 27014, 79092, 214841, 235902, 210234, 162451,
    5024, 112700, 191353, 248027, 63435, 243109, 175528]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [7, 25002, 27931, 50279, 64941, 6854, 30875, 41974, 6844, 44134, 118223, 33961, 23989, 50327,
    22482, 101932, 120488, 135, 38539, 167165, 120531, 59388, 167176, 422, 44327, 50376, 44257,
    150449, 158467, 167184, 97892, 59363, 105815, 40878, 367, 31910, 17157, 33606, 164040, 29186,
    34261, 666, 78207, 207342, 25481, 44583, 585, 16960, 29502, 44569, 7291, 91564, 22962, 34510,
    164264, 60026, 29919, 836, 38564, 175838, 24136, 23221, 8392, 78553, 96197, 97546, 18913,
    125003, 128798, 784, 97865, 51457, 248489, 195338, 120747, 201978, 78780, 102162, 182986,
    24298, 40532, 1311, 28618, 29486, 68015, 51280, 51335, 24315, 65325, 72443, 41244, 18358,
    98973, 25460, 86162, 102180, 65335, 86482, 84801, 225671, 114312, 81701, 218592, 164297,
    34717, 115197, 197975, 164430, 175853, 184836, 189225, 29948, 220856, 92135, 52030, 213230,
    182372, 154626, 8554, 125124, 50553, 221340, 118453, 51709, 151595, 60417, 73492, 184973,
    35264, 31701, 31713, 164454, 19773, 107763, 3774, 128824, 112445, 68681, 89816, 71401, 218685,
    79929, 19146, 19681, 138535, 51775, 188570, 19308, 102514, 138581, 82203, 46158, 184500,
    189247, 41442, 52750, 81261, 93263, 81895, 11920, 82366, 35513, 9499, 127881, 119915, 52909,
    130211, 52275, 92883, 39089, 69337, 54061, 175899, 11970, 172996, 229106, 93337, 100531,
    88189, 82465, 77416, 31094, 82092, 203196, 113963, 122238, 164910, 32378, 141116, 10818,
    35300, 23487, 102741, 138454, 3040, 53705, 117760, 197816, 224439, 185123, 98039, 26175,
    138196, 114517, 26704, 182275, 146971, 172950, 52758, 105954, 182323, 197991, 52978, 90057,
    169914, 53046, 122321, 201917, 173177, 4004, 82036, 10405, 204061, 41539, 114246, 221376,
    136346, 175962, 93355, 109500, 70467, 108057, 122123, 127145, 4045, 147990, 29893, 185273,
    53479, 122242, 214860, 134996, 138725, 178559, 54960, 237200, 128014, 221488, 192712, 213395,
    151341, 219381, 122432, 254291, 209825, 249427, 88535, 185657, 165287, 155968, 163482, 12796,
    197033, 88561, 69770, 169594, 257687, 71919, 90812, 118022, 126061, 126072, 210924, 157748,
    251913, 122604, 122609, 86890, 83211, 145861, 217655, 167475, 74839, 165527, 221593, 169670,
    36580, 103624, 110270, 185893, 255966, 106895, 160758, 131069, 221615, 139004, 5052, 210310,
    116474, 28838, 181393, 221653, 139163, 139190, 171394, 165672, 160800, 221674, 221692, 244955,
    157119, 237820, 186152, 42905, 67386, 260518, 240548, 116731, 68286, 242343, 107987, 93808,
    216768, 13974, 215750, 200384, 197105, 211448, 122983, 97028, 110942, 204643, 182659, 126216,
    252037, 161093, 207044, 208990, 199430, 226692, 75315, 246631, 75338, 107693, 5564, 253776,
    5592, 249575, 108458, 48559, 236900, 186357, 104284, 154860, 155188, 150707, 232779, 200460,
    14711, 206917, 250230, 144267, 232561, 5870, 117199, 239266, 253758, 57007, 189356, 235065,
    215371, 212293, 37468, 161539, 214335, 221775, 43224, 221782, 129147, 6193, 263268, 219891,
    174169, 191409, 151678, 64851, 139804, 212957, 139847, 186767, 260591]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [59097, 26, 40405, 59125, 25016, 6830, 63739, 58, 30860, 24014, 225598, 67, 127365, 40278,
    63926, 27951, 16954, 7111, 44291, 38496, 113733, 7423, 102059, 7153, 328, 188779, 193, 553,
    38545, 519, 234472, 167797, 25037, 217302, 64084, 245553, 17151, 38711, 124858, 31303, 168354,
    107649, 120504, 7675, 60125, 168407, 31423, 451, 18024, 718, 72947, 22977, 91757, 134048,
    188286, 163987, 167312, 31985, 65853, 27972, 60069, 71244, 1929, 47472, 46999, 134782, 108198,
    47677, 40237, 77004, 28624, 45017, 1191, 32067, 45038, 60063, 120763, 141745, 64272, 1356,
    60006, 117560, 176621, 8647, 23253, 73278, 1433, 125446, 213163, 28738, 108912, 156728,
    170232, 26536, 35000, 102415, 35355, 61717, 35779, 28244, 189251, 47020, 190125, 53109,
    145700, 3567, 3575, 145727, 11706, 47699, 79139, 145757, 157619, 220686, 116116, 202150, 4601,
    203030, 4862, 265371, 209160, 39462, 116411, 123305]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22281, 22232, 70962, 33551, 97484, 7680, 22320, 59140, 124870, 70656, 7038, 120333, 212787,
    59272, 24147, 27952, 80741, 25382, 7647, 140498, 217400, 82436, 107831, 55015]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [22232, 100715, 97484, 39839, 63910, 124870, 70656, 120333, 27952, 212787, 59272, 28941, 80741,
    64192, 136107, 107730, 79657, 217400, 143210]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [179029, 22320, 118227, 33551, 70962, 50990, 120333, 7694, 7038, 64059, 28941, 87728, 25390,
    7647, 24147, 27988, 38667, 155382, 142199, 11470, 217400, 82436, 248696, 116240]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [39839, 118227, 179029, 50990, 100715, 108753, 193027, 183740, 59235, 64059, 59272, 28941, 7647,
    80741, 25390, 24147, 27988, 59868, 136107, 142199, 11470, 226619, 241532, 36555, 223204]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [6830, 100715, 39839, 67, 25037, 136246, 108753, 63926, 59214, 41046, 85830, 168387, 63986,
    16954, 225217, 126869, 27951, 31230, 68981, 120523, 59235, 40239, 118227, 7573, 17185, 44489,
    28431, 44276, 120333, 188771, 17389, 217302, 86133, 163283, 470, 146660, 24165, 451, 28941,
    72919, 43810, 168925, 59782, 118427, 18401, 66650, 59272, 7462, 45038, 60069, 183740, 29686,
    59925, 184985, 29469, 28568, 91685, 120345, 7873, 1929, 19101, 26480, 125578, 40332, 1784,
    31985, 120763, 27972, 59868, 24567, 211180, 91757, 79620, 64192, 23267, 71097, 200086, 118708,
    112394, 189934, 92830, 47699, 60750, 101944, 1158, 1191, 1352, 86343, 25308, 117560, 41389,
    69422, 149882, 216110, 179476, 184959, 176792, 1746, 52485, 134381, 78966, 46218, 189251,
    226628, 99594, 145570, 3345, 195540, 118550, 44042, 34871, 128874, 121643, 128895, 145727,
    39262, 80741, 120868, 85675, 60364, 81733, 69433, 125508, 52042, 183668, 136107, 149337, 9887,
    154709, 185104, 61116, 218623, 77307, 164764, 78851, 102415, 79657, 150060, 89968, 28244,
    47020, 43667, 147412, 196889, 245080, 43683, 87935, 207427, 96845, 18686, 10380, 43833,
    103041, 102910, 88202, 107385, 241532, 54227, 10761, 62052, 3637, 206014, 99766, 125419,
    209642, 219455, 181151, 237234, 204317, 4819, 141672, 209160, 116411, 140658, 152864, 152910,
    179392, 152921, 202396, 261503, 93792, 67356, 186213, 160962, 235349, 116781, 198001, 131563,
    37056, 223158, 252690, 14724, 117116, 104369, 48827, 72164, 161478, 132192, 213806, 223204,
    166235, 37448, 114854, 41684, 211143, 75718, 220770, 104668, 231581, 210563, 139968]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [59097, 59125, 40405, 22232, 58, 97484, 167135, 127365, 40278, 40777, 70656, 38545, 188286,
    189694, 120504, 24014, 193, 31423, 124870, 22589, 212787, 22977, 102059, 124858, 17225,
    168407, 163987, 33750, 22763, 44786, 187709, 149377, 47472, 46999, 23564, 31303, 18024, 68086,
    28624, 141745, 164129, 60006, 7259, 91704, 64084, 234472, 28013, 44680, 65120, 65035, 23253,
    151971, 119201, 213163, 28738, 114352, 26536, 61006, 92587, 35355, 61728, 53109, 101864,
    202150, 168861, 143210, 264855]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [59097, 59125, 22232, 97484, 58, 115027, 212787, 22350, 127365, 40777, 70656, 124870, 176253,
    189694, 45220, 96087, 31423, 17468, 120728, 163987, 50994, 64084, 22977, 33750, 193598,
    149929, 22763, 141795, 216252, 65035, 45857, 47472, 34001, 22608, 38711, 59972, 80718, 8266,
    28624, 31356, 164129, 23197, 90681, 245553, 28013, 65120, 119201, 28738, 26430, 9722, 45825,
    99238, 35000, 61728, 46999, 35603, 53257, 35663, 176482, 53435, 108090, 264292, 168861,
    219651, 244342]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [59097, 59125, 40405, 58, 31254, 167133, 127365, 179029, 30860, 63739, 40278, 31423, 38545,
    6913, 188286, 24014, 102059, 193, 22589, 27988, 189188, 168407, 124858, 44430, 59448, 120504,
    24147, 919, 72947, 22977, 65035, 92004, 163987, 65045, 22757, 167797, 245553, 234472, 50990,
    44784, 187709, 187837, 45857, 149377, 46999, 47677, 31303, 64059, 18024, 28624, 25390, 17619,
    60006, 44680, 125446, 28738, 108912, 170232, 92587, 221361, 47472, 185162, 142199, 53109,
    53257, 53356, 108198, 138525, 118612, 104499]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [59097, 40405, 58, 167133, 127365, 135850, 31254, 30860, 24026, 188286, 70969, 6913, 193, 31423,
    59356, 27988, 222453, 124870, 17468, 208761, 65035, 24014, 44430, 65045, 189686, 59448, 8266,
    25390, 18037, 24147, 112343, 23197, 22757, 187837, 45857, 149377, 46999, 31303, 64059, 78321,
    8436, 45017, 164129, 7259, 91702, 50994, 44680, 125446, 28738, 45625, 9722, 24624, 23371,
    140373, 190297, 137628, 32504, 78867, 61220, 176482, 18791, 10549, 108198, 101864, 47677,
    264292, 207667, 236815, 118612, 79673, 206097, 233559]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [59097, 25016, 169378, 40405, 63739, 58, 100715, 30860, 70575, 127365, 102059, 24014, 40278,
    25029, 108753, 179029, 63926, 406, 193027, 124858, 59448, 188286, 64059, 7111, 118227, 31303,
    38496, 95861, 7423, 31423, 193, 78275, 27988, 519, 163987, 59235, 7675, 234472, 50654, 163283,
    25226, 328, 451, 27952, 18024, 167797, 141785, 245553, 50990, 168407, 59411, 31985, 65853,
    22977, 91757, 120504, 38545, 28941, 60006, 65035, 79620, 1929, 217302, 72758, 25390, 45017,
    32067, 60063, 18333, 7647, 73151, 1356, 44784, 113049, 73278, 31563, 28738, 2024, 184985,
    106783, 164732, 29150, 40239, 59783, 51484, 28624, 45038, 24147, 65045, 72947, 125446, 108912,
    198858, 122270, 187709, 26498, 170232, 45857, 60977, 92587, 86669, 112494, 61116, 221361,
    61717, 64488, 35779, 18686, 164993, 190121, 142199, 82026, 226619, 11538, 234484, 60628, 3575,
    145727, 176683, 118340, 74130, 99766, 4125, 79133, 248696, 157619, 222365, 118612, 209160,
    245326, 202396, 21175, 239245, 5380, 197880, 242738, 226717, 202510, 99978, 75350, 177534,
    104369, 235029, 233559, 104499, 250245]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 67, 33551, 225598, 22320, 6830, 22222, 188779, 17151, 50478, 38711, 7475, 168354, 27951,
    16954, 141745, 718, 91816, 23253, 156728, 82436, 72547, 53109, 3659, 116240, 37056, 123305]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [59108, 67, 22222, 225598, 137687, 136254, 188779, 178289, 7038, 16954, 38711, 72919, 50610,
    189934, 27972, 64084, 718, 155484, 155382, 19101, 187837, 9887, 218623, 154754, 82013, 53257,
    148246, 103648, 37056, 123305, 72150, 161516]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 59108, 225598, 22320, 188779, 22222, 178289, 38711, 50610, 64084, 7038, 50478, 141745,
    115170, 59693, 718, 91816, 155484, 156728, 187833, 154754, 136368, 3659, 103648, 14310,
    123309, 72150]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [59108, 22320, 22222, 44489, 188771, 137687, 31254, 6913, 178289, 7038, 72919, 59693, 189934,
    78321, 65940, 80741, 27973, 125166, 101683, 155484, 155382, 79764, 187837, 68393, 101116,
    32504, 120072, 82013, 53348, 148246, 72150, 161516]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [59097, 59108, 169378, 40405, 63739, 100715, 22320, 56, 30860, 31767, 31254, 136246, 127365,
    59214, 70575, 406, 24014, 178289, 59448, 188286, 179029, 6913, 108753, 31303, 7111, 124870,
    31423, 78275, 17185, 59235, 29469, 137687, 44489, 188771, 65035, 451, 78321, 18037, 68981,
    64059, 27988, 234472, 25230, 72947, 44712, 44430, 33594, 27952, 59411, 72919, 91749, 184985,
    65940, 25390, 184959, 189934, 9722, 193, 22608, 59782, 80741, 31985, 87423, 65045, 44784,
    7873, 1929, 217090, 42455, 19101, 187837, 125578, 45891, 45017, 24147, 73151, 25447, 91685,
    125446, 182224, 71097, 66171, 155484, 198858, 70870, 138345, 189865, 219138, 1746, 101116,
    73609, 185104, 164732, 98308, 137628, 221361, 120072, 79830, 46218, 35779, 170523, 82013,
    18686, 78867, 128874, 18791, 10549, 32733, 99766, 148246, 118612, 209160, 264398, 247106,
    203540, 242738, 65690, 186266, 162538, 114928, 104369, 233559, 72150, 223204, 104499, 161516]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [102059, 95836, 63926, 25037, 16954, 90875, 40278, 163987, 124858, 217302, 86133, 120504, 1191,
    163283, 22977, 168407, 134381, 24051, 18333, 27972, 60006, 87728, 187709, 217374, 170232,
    60977, 82026, 134634, 145727, 141672, 265371, 23665, 202396, 197880, 56348]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [167712, 135850, 25037, 176243, 90875, 154, 98116, 179111, 25077, 7084, 59356, 208761, 44905,
    141812, 112343, 1352, 117560, 217374, 134381, 32504, 130120, 202396, 56348]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [167712, 22222, 25029, 25008, 39820, 40278, 163987, 98116, 120799, 168407, 124858, 25077,
    120504, 72758, 163283, 59693, 60006, 184228, 79764, 217374, 170232, 60977, 68393, 32504,
    109151, 82026, 134634, 248696, 202396, 197880]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [167712, 135850, 25008, 39820, 154, 98116, 179150, 179111, 72672, 25077, 7084, 163283, 168407,
    60006, 184228, 190009, 34732, 217374, 60977, 2295, 73797, 32504, 109143, 30146, 130120,
    197880, 259564]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [97484, 136246, 50327, 44161, 22786, 6913, 70995, 108753, 31423, 7043, 134052, 120541, 124870,
    167215, 97624, 176243, 98116, 44276, 65793, 167165, 64977, 17185, 72654, 167144, 67972, 33598,
    78321, 97892, 212797, 59272, 29469, 17157, 41223, 96197, 1077, 96004, 22930, 7462, 1352,
    25447, 68015, 18401, 59972, 200879, 141812, 119682, 86343, 84815, 91702, 100413, 31374, 666,
    154579, 195324, 70969, 140291, 17357, 102107, 50588, 7819, 77926, 150991, 8436, 1311, 90681,
    188779, 24554, 155322, 99315, 34476, 87423, 1361, 72794, 51356, 51335, 60069, 28517, 112945,
    59585, 7291, 81143, 91823, 105866, 102162, 198276, 105835, 31985, 120868, 25462, 184240,
    59738, 80718, 164129, 187391, 73099, 69148, 40532, 169332, 113598, 65035, 28725, 1100, 200679,
    78770, 65374, 25620, 60247, 97509, 73151, 33768, 211180, 175036, 81047, 233163, 60750, 18119,
    168925, 98758, 73258, 180773, 2716, 250050, 51962, 1466, 1883, 60364, 1897, 9687, 150921,
    222649, 247739, 176807, 52030, 45857, 189592, 108612, 169478, 66394, 18617, 30009, 222533,
    29948, 190009, 149882, 28738, 84530, 91895, 128911, 8777, 100801, 151837, 178332, 26480,
    108952, 201875, 201891, 129479, 51570, 101717, 40061, 18634, 35012, 180825, 46704, 220549,
    23098, 1843, 71097, 129825, 216110, 190046, 158533, 42455, 184959, 34732, 9722, 159105, 53530,
    32421, 1704, 109556, 121383, 46659, 179246, 25796, 125668, 151167, 217434, 53587, 52202,
    78966, 3122, 136124, 115543, 66933, 99594, 92446, 99604, 107352, 194794, 35603, 121084,
    176482, 18791, 74090, 121643, 47640, 151286, 39240, 53479, 51648, 200086, 99394, 112394,
    222624, 102221, 77049, 2943, 46489, 51775, 34825, 170731, 25851, 33795, 9434, 32504, 61653,
    197816, 3084, 93225, 10161, 147951, 90003, 127643, 168004, 192438, 96802, 245080, 130316,
    119915, 130335, 183342, 224161, 69623, 92903, 164624, 107331, 195575, 96866, 185178, 142333,
    174095, 66586, 190125, 217398, 165053, 43833, 85742, 30146, 103070, 30170, 85084, 2521,
    101743, 102910, 93337, 211237, 84763, 26304, 82538, 241522, 28263, 216322, 96383, 118843,
    226494, 40174, 163125, 3630, 62052, 113963, 66632, 74161, 62096, 176925, 71705, 26984, 216853,
    96946, 219177, 184973, 138372, 188570, 9887, 178427, 25837, 73557, 19981, 9912, 185306, 53705,
    190179, 185033, 64488, 61154, 187449, 28250, 93263, 3325, 147412, 167388, 73971, 141947,
    26237, 43683, 207427, 118550, 168464, 147702, 118728, 109433, 90064, 70417, 106004, 11497,
    185218, 126912, 125365, 121559, 35582, 114440, 183593, 152107, 53336, 42105, 213066, 155426,
    54560, 118367, 195444, 141281, 43882, 99080, 107217, 218623, 117861, 238685, 73621, 130041,
    19341, 39089, 53196, 93353, 203929, 74371, 193752, 119247, 103154, 103191, 103200, 221468,
    182506, 222428, 79109, 193767, 218720, 178527, 214856, 130497, 185556, 264292, 247750, 138628,
    138711, 145770, 242661, 221279, 142532, 159191, 178559, 181077, 249889, 147031, 122425,
    151354, 82930, 219418, 207548, 219455, 122466, 55135, 249427, 88517, 192740, 167434, 222704,
    171102, 119262, 36220, 91090, 204271, 27164, 210194, 201618, 27174, 251176, 263422, 36290,
    142777, 145851, 12897, 39421, 225867, 168857, 118022, 91139, 4808, 210001, 90399, 20679,
    222735, 141460, 86890, 230871, 13183, 36420, 264258, 217655, 171253, 20798, 110193, 152652,
    246493, 36621, 220919, 24879, 20815, 13418, 209160, 198590, 185925, 128142, 218443, 13448,
    103687, 254529, 13509, 74994, 188930, 259023]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [189289, 171389, 201176, 248408, 75125, 222869, 160278, 241944, 103798, 157854, 80150, 204468,
    135250, 181489, 224520, 119497, 120224, 253437, 131421, 241479, 222931, 216443, 211398,
    221692, 27378, 143521, 259300, 175633, 42905, 93808, 103939, 227710, 215285, 156889, 143747,
    43038, 116781, 5425, 98833, 159962, 5457, 206097, 223007, 167544, 122995, 244670, 56416,
    247512, 126227, 199417, 260416, 62676, 56491, 232217, 116914, 252669, 21454, 249089, 101800,
    265352, 223158, 67483, 212618, 219727, 112965, 139431, 223189, 252690, 230902, 154860, 201061,
    131890, 209480, 62862, 150707, 14724, 179790, 94326, 219792, 48810, 94377, 48827, 144319,
    117146, 149629, 174790, 204917, 150770, 233559, 27527, 183983, 33060, 222249, 98531, 214335,
    223226, 213884, 199591, 15238, 37530, 94649, 63152, 211872, 197205, 123818, 260987, 137248,
    24915, 181775, 206687, 94793, 261734, 101808, 104858, 200515, 106261, 206704, 144537, 219924,
    189670, 104866, 225246, 181845, 24940, 75871, 208381, 253542, 94886, 37712, 33167, 153936,
    15471, 223273, 144641, 243982, 126528, 155603, 144704, 70129, 139744, 6528, 254091, 154964,
    218534, 49249, 105069, 43331, 6722, 265384, 33204, 139944, 239102, 98678, 63435, 95087,
    177920, 15665, 166535, 15696, 213965, 246869, 205246, 262894, 205262, 133303, 220140, 238584,
    223328, 85441, 186895, 231265, 181987, 150238, 27784, 100141, 147266, 23843, 124290, 97773,
    221206, 249992, 245825, 133512, 203662, 223404, 238200, 33446, 68580, 112016, 221955, 89211,
    146304, 58284, 209272, 85986, 112144, 221987, 237022, 235446, 260362, 226253, 58430, 223427,
    145212, 58568, 21981, 133738, 223450, 127291, 105678, 172593, 255300, 222026, 222044, 105708,
    238279, 126680, 149139, 76697, 22074, 160222, 101609, 180149, 222351, 265403, 145390, 145398,
    80656, 222081, 50123, 50149, 218298, 222126, 223561]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 30875, 41974, 6854, 64941, 27931, 25037, 100715, 28431, 115027, 39839, 24026, 168387,
    167176, 64957, 16916, 101932, 6877, 126869, 59388, 27951, 41046, 31230, 86133, 170025, 470,
    59363, 22608, 22416, 120488, 120333, 68981, 105815, 40878, 141774, 65085, 167840, 85675,
    120668, 189694, 17468, 179092, 201681, 124956, 118227, 107033, 44489, 34510, 128798, 422,
    8266, 149929, 43810, 836, 120747, 182986, 59925, 158467, 84515, 59356, 197580, 96087, 34309,
    51457, 78553, 72919, 7873, 72994, 95982, 1158, 65325, 31356, 164221, 207342, 167244, 81703,
    24298, 44826, 173990, 81658, 7232, 97983, 225671, 218592, 197767, 10891, 206422, 141858,
    184985, 18887, 18358, 43498, 38909, 18913, 65335, 60026, 66654, 187913, 114312, 137971,
    136773, 141883, 115197, 61449, 121277, 64416, 170443, 136107, 81965, 146996, 61254, 32729,
    127518, 108198, 101864, 59782, 134431, 101944, 86482, 50994, 150289, 41389, 19626, 229704,
    64192, 9632, 51709, 81733, 118708, 218685, 19023, 175053, 178405, 179476, 125508, 114352,
    189934, 182374, 8863, 125578, 1746, 52485, 53541, 114396, 61585, 30059, 46218, 114525, 150379,
    87901, 214825, 53871, 35513, 31739, 150003, 201917, 61191, 88220, 128874, 226459, 11726,
    10718, 10761, 26334, 213076, 9595, 82625, 80741, 73107, 164337, 142121, 125584, 142140, 23044,
    113632, 172942, 54353, 77314, 86548, 82257, 164764, 78980, 79657, 102538, 100430, 150060,
    66452, 30074, 35464, 182275, 146971, 2420, 43667, 106054, 47599, 2461, 196889, 92830, 195540,
    160105, 93293, 211218, 53953, 61762, 42727, 26257, 53019, 109411, 52291, 84747, 68891, 69337,
    90057, 43736, 122321, 10380, 173177, 82036, 172996, 97681, 88202, 82465, 121572, 175978,
    109486, 35639, 109500, 60682, 19517, 134625, 127145, 74102, 47169, 54227, 53435, 127460,
    185273, 85133, 39299, 99766, 134996, 219311, 138725, 249874, 62306, 239873, 88473, 69702,
    200262, 12525, 4427, 251534, 219381, 181151, 128030, 213484, 125975, 223663, 223900, 235747,
    155968, 229400, 142740, 194347, 12871, 247815, 150127, 251913, 126127, 152580, 86903, 165472,
    194919, 165507, 165527, 237234, 183897, 122674, 30303, 255522, 192817, 5052, 28838, 165676,
    185978, 219651, 48115, 93792, 231095, 72024, 240583, 100601, 234223, 261916, 245949, 261318,
    257549, 252037, 199438, 200423, 48543, 227226, 14711, 247981, 202599, 249617, 161478, 265118,
    253758, 154907, 72186, 211143, 221780, 263268, 230562, 261177, 212673, 191588, 111651, 70144,
    216743, 139830, 139863, 95049, 226588]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [59097, 44108, 50279, 118223, 25002, 22393, 44134, 67, 23989, 33961, 22350, 16954, 451, 44257,
    6830, 225217, 63986, 140241, 40777, 102074, 70656, 31910, 217304, 65008, 119001, 134219,
    50693, 119678, 135, 120763, 91757, 50376, 167184, 120523, 100165, 1784, 193598, 120827, 29186,
    163283, 117560, 174606, 107250, 39262, 28568, 60203, 40450, 136734, 118427, 29478, 34261,
    105874, 1449, 2763, 164297, 164430, 60928, 121004, 9857, 175936, 20096, 61116, 3040, 3756,
    138224, 35663, 112445, 68681, 141672, 140658, 179392, 248635, 94084, 139368, 108458, 235065]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [30839, 16849, 44108, 50275, 22393, 6830, 72639, 22350, 140241, 33995, 30860, 40777, 65008,
    156438, 22502, 102074, 1106, 24522, 184263, 39874, 117562, 17870, 30922, 34333, 119678, 25983,
    121779, 44257, 19570, 40450, 18033, 193598, 120799, 120763, 45201, 120827, 207352, 1449,
    38960, 81335, 68810, 173978, 45015, 120774, 30963, 50682, 178364, 189225, 73300, 2763, 183750,
    120959, 88060, 212335, 175936, 251004, 109111, 11072, 115399, 11131, 213168, 3756, 81887,
    3345, 24770, 138224, 24795, 35663, 121599, 53303, 125834, 2573, 71367, 177038, 13224, 210274,
    219830, 181705, 235065, 183444, 30579, 253937]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [50279, 118223, 6844, 25002, 42307, 44134, 67, 23989, 6830, 30860, 33961, 188286, 154, 31254,
    167133, 40509, 63986, 135850, 59214, 18037, 22482, 164264, 164040, 16960, 85830, 65045, 51198,
    44257, 44430, 24147, 27988, 29186, 119678, 23221, 1929, 50376, 64059, 7084, 7111, 118427,
    29478, 164297, 135, 60203, 175853, 222453, 120345, 91757, 189225, 25983, 18987, 164430,
    136084, 44327, 59448, 28568, 45015, 41244, 23197, 163283, 34261, 69104, 60377, 92135, 197975,
    120951, 52122, 102741, 190297, 149391, 61116, 82381, 23119, 105969, 44004, 88189, 78867,
    61220, 10549, 82092, 39262, 200291, 254291, 209825, 122609, 83211, 141672, 140658, 20866,
    139163, 160881, 116715, 67386, 68286, 235065, 229005, 30579, 212957, 193018]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [44108, 42307, 22393, 23989, 22350, 30860, 33961, 187323, 28166, 70698, 154, 135850, 51380,
    120502, 65008, 18037, 69104, 192238, 50376, 7111, 24522, 135, 44430, 78659, 78726, 1106,
    128635, 222453, 164095, 100382, 113300, 44905, 42400, 27988, 119678, 34261, 164315, 68810,
    65045, 96234, 17685, 113032, 91749, 156438, 178364, 164297, 1581, 22482, 43451, 173978, 44857,
    30963, 7664, 34333, 105874, 25983, 18987, 183251, 53303, 2573, 59448, 63947, 60203, 100165,
    174481, 45015, 164264, 120774, 25551, 29186, 197518, 60082, 60338, 89759, 121739, 189225,
    207095, 220856, 100446, 34739, 45806, 120959, 9857, 9378, 175936, 190297, 149391, 84933, 3040,
    109111, 213168, 193263, 151039, 25856, 81887, 82383, 86589, 18696, 24770, 251645, 65554,
    61220, 121599, 152120, 99531, 128887, 142257, 20438, 71367, 214841, 190428, 223813, 254291,
    88535, 83307, 194929, 130995, 243459, 116481, 195979, 228398, 93830, 14006, 48382, 94084,
    165979, 183444, 30579, 151678, 193018]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [30839, 44108, 63754, 16849, 33942, 30860, 6830, 25037, 22350, 187323, 168387, 24026, 59198,
    115027, 120488, 6877, 63855, 28448, 7153, 63947, 189694, 65008, 22465, 172725, 17332, 40860,
    78275, 16916, 22416, 22502, 105815, 50435, 78726, 40902, 39874, 59821, 68994, 66041, 85675,
    120668, 120502, 124956, 78659, 174481, 120774, 24522, 201695, 119678, 147517, 273, 100165,
    22550, 128798, 40450, 8266, 59475, 141257, 41079, 33649, 79750, 59987, 45015, 1106, 107033,
    59666, 17870, 184675, 18887, 68810, 18033, 160018, 134134, 41180, 156438, 24180, 164189,
    44826, 86052, 149929, 1168, 29537, 97983, 72994, 95989, 60262, 43498, 44857, 30963, 7664,
    90875, 184426, 10845, 103034, 25983, 170443, 113620, 95982, 59636, 69019, 34348, 1140, 207342,
    126910, 189215, 109049, 89759, 81750, 19626, 1449, 206280, 162303, 34671, 24613, 120959, 8863,
    136107, 65449, 147714, 52148, 137485, 40663, 137628, 2573, 26334, 60203, 95892, 23172, 120799,
    72919, 173988, 81658, 86482, 60026, 68454, 178364, 114340, 121739, 189225, 197767, 73300,
    157234, 71120, 81735, 38960, 38982, 141930, 38801, 8570, 149250, 240303, 149898, 88060,
    114396, 64465, 54353, 77311, 114525, 179746, 214825, 81917, 81965, 182461, 12012, 121572,
    53239, 121599, 53303, 152120, 47169, 10657, 53435, 109506, 112441, 155919, 213082, 52396,
    114284, 96061, 86497, 150289, 81690, 115327, 180551, 52042, 185004, 183061, 197799, 142140,
    34777, 219100, 84701, 152168, 8984, 51903, 9857, 60545, 61599, 251004, 52632, 20076, 77314,
    86548, 142174, 84933, 109111, 11072, 2345, 115399, 35747, 52694, 11131, 213168, 217442, 69304,
    79837, 87874, 151039, 190090, 28213, 66471, 10136, 81887, 184289, 97676, 106054, 24693, 46253,
    121495, 130294, 29271, 93293, 88202, 165065, 219231, 65527, 74049, 24770, 61191, 24463,
    138224, 128874, 24795, 35663, 20406, 119064, 74102, 125834, 82573, 10718, 127504, 101864,
    141138, 39299, 82625, 27014, 62135, 204119, 244053, 257665, 214841, 214869, 254762, 82791,
    74669, 249874, 224182, 140586, 235902, 12525, 126127, 245277, 210234, 254330, 237234, 194929,
    148354, 177340, 192817, 210278, 75450, 111234, 48725, 146508, 94367, 137201, 56842, 150756,
    161478, 14961, 118161, 6019, 211143, 183444, 98586, 75790, 239752, 132684, 37667, 128712,
    94930, 111651, 216743, 49379, 135596, 65730, 253797, 95125, 218088, 105155, 198165, 114099,
    126607, 231623, 191931, 197393, 182893, 76743, 223859, 141173, 33519, 162205, 244794]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [41974, 28431, 31892, 22393, 42334, 27931, 95798, 63819, 39839, 63921, 7113, 59756, 30922, 253,
    100715, 81335, 34277, 22982, 179150, 87437, 40777, 158467, 102074, 19570, 173978, 27972,
    50682, 184259, 51457, 59154, 65325, 31982, 51235, 19785, 73374, 10761, 31230, 33995, 24298,
    1158, 18358, 45201, 128635, 187913, 121805, 97950, 149410, 24315, 86033, 193598, 141750, 1256,
    7232, 208754, 72802, 207352, 218592, 137971, 183750, 125578, 197454, 223597, 101101, 212335,
    130001, 79657, 115564, 88182, 226459, 125845, 10775, 127460, 85133, 108198, 102981, 71367,
    184528, 88471, 152580, 208100, 239997, 219830, 191353, 214342, 33182, 15569, 261569, 213931,
    251073, 202795, 258470, 220327, 159992]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [6843, 39799, 41974, 95798, 31892, 63784, 27931, 31254, 126885, 22393, 64961, 59231, 63819,
    63921, 59154, 44203, 253, 30922, 81335, 19570, 22982, 158467, 64271, 170059, 179150, 22769,
    25114, 31470, 184259, 101962, 44235, 17452, 201944, 19785, 76892, 31230, 16942, 40279, 33995,
    41113, 65325, 98138, 28647, 51235, 118768, 183750, 182367, 212321, 149410, 125845, 10761,
    1158, 86033, 193598, 141750, 45201, 60315, 72802, 207076, 73039, 207352, 117783, 42556,
    114259, 176470, 34758, 19837, 197454, 223597, 20120, 130001, 146953, 52269, 115564, 93365,
    226459, 142257, 73729, 102981, 71367, 93461, 69248, 79092, 170952, 88471, 122764, 220044,
    15569, 161739, 243109, 202795, 173559, 209815, 259107]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [41974, 28431, 63784, 22393, 78553, 126869, 22608, 70601, 7111, 100715, 135, 22565, 28166,
    34277, 87437, 836, 76892, 59154, 59448, 18913, 158900, 158467, 167786, 44905, 179150, 29626,
    68981, 1158, 42400, 65045, 31982, 51457, 10761, 31230, 66267, 134431, 43451, 173978, 128635,
    201944, 34261, 120741, 951, 221340, 81703, 229704, 73238, 207214, 10961, 47653, 9595, 24298,
    24315, 45104, 65325, 164264, 18366, 7232, 25215, 72802, 207352, 187913, 18987, 45806, 125578,
    1746, 109067, 47319, 46731, 159798, 80918, 113632, 182313, 149391, 79657, 165039, 30074,
    146971, 47599, 18696, 61220, 226459, 121679, 142257, 127460, 85133, 108198, 121706, 71367,
    69248, 79092, 221446, 187972, 200748, 138725, 88471, 245220, 148246, 152580, 261124, 255522,
    5052, 189305, 95049, 261569, 213931, 196490, 21759, 173559, 197363, 223734, 76469, 124397,
    158873, 150881]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [29124, 23970, 28431, 63784, 31254, 78553, 95798, 22608, 126893, 59300, 63819, 253, 28166,
    44203, 76850, 16942, 40514, 31470, 34277, 22769, 22982, 59154, 59446, 64271, 87437, 836,
    17655, 44235, 158467, 26376, 44905, 179150, 76892, 167786, 120752, 201944, 96066, 51457,
    81703, 40279, 22805, 135888, 170059, 41245, 28647, 951, 97950, 18696, 125845, 142257, 47653,
    9595, 31905, 1158, 18307, 86033, 164256, 141750, 81470, 7232, 25215, 96234, 72802, 118768,
    9623, 18987, 114259, 45806, 34758, 18603, 19837, 197454, 46076, 159798, 19295, 129934, 149391,
    165039, 30074, 159126, 32613, 121033, 121040, 73729, 85133, 121706, 69248, 79092, 221446,
    199019, 88471, 20740, 152580, 122764, 189305, 57398, 139739, 264097, 243109, 87057, 250672,
    196490, 197363, 76469, 158873, 150881]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 167712, 41974, 6854, 64941, 30860, 22320, 27931, 100715, 28166, 40509, 28417, 187323, 135,
    167176, 33961, 70698, 68981, 7084, 154, 31303, 135850, 126869, 31254, 16916, 22482, 120488,
    101932, 31230, 16960, 40249, 63976, 59388, 167786, 85675, 27988, 179111, 72672, 59448, 120502,
    155721, 189686, 65826, 179150, 201681, 34261, 50376, 25077, 164040, 118227, 44712, 422, 29217,
    91564, 119674, 23217, 51198, 192238, 158467, 8266, 164264, 42400, 65045, 34016, 188291, 91749,
    18037, 120774, 175853, 7232, 7873, 1158, 65325, 184645, 65940, 173976, 137833, 22757, 164095,
    51457, 164315, 134640, 184985, 45430, 44937, 44826, 173988, 25551, 98138, 18913, 29919,
    221340, 18987, 182224, 192479, 180792, 164297, 51709, 1512, 1581, 43625, 189934, 8554, 66267,
    174481, 18366, 50994, 41389, 121739, 118768, 189225, 25983, 81701, 220856, 66163, 81733,
    125526, 217374, 182372, 170443, 121004, 125578, 1746, 2295, 52122, 182283, 121495, 68164,
    195056, 3875, 32310, 11470, 231784, 10360, 54061, 71606, 34902, 163425, 91470, 20377, 82465,
    128874, 61220, 10549, 128887, 78553, 59782, 44905, 30963, 60026, 157234, 207095, 118708,
    179476, 225208, 125508, 61456, 213230, 38960, 120959, 8863, 73797, 113632, 9378, 61585,
    190297, 54353, 185369, 119728, 77314, 102538, 35747, 193263, 114517, 25856, 30074, 190090,
    146971, 136660, 214825, 47599, 145570, 130294, 87904, 92855, 26777, 74310, 151196, 101834,
    3410, 66216, 66559, 105969, 90057, 43736, 119380, 61939, 62001, 39194, 88189, 250916, 251645,
    65554, 130120, 109500, 121599, 127920, 134996, 4280, 88471, 200262, 257501, 256364, 181098,
    213527, 199104, 86857, 82987, 88535, 224058, 12887, 207667, 194895, 221577, 110106, 148246,
    251913, 152580, 165507, 165527, 165672, 48115, 160881, 186152, 116715, 116731, 157196, 211448,
    42993, 261916, 126216, 252037, 257578, 107457, 14711, 168600, 56902, 249617, 265118, 153576,
    161516, 229005, 199568, 211821, 6220, 191409, 263902, 228008, 221827, 183649, 176087, 112810,
    120303, 144486, 37646, 239474]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [30875, 50275, 169378, 6844, 44134, 25037, 56, 23989, 70575, 188286, 118223, 25002, 59214,
    178289, 78275, 179029, 24026, 44327, 40878, 141774, 34510, 1929, 64957, 44257, 78207, 90875,
    64059, 59356, 24147, 128798, 72947, 28207, 197767, 217090, 24298, 24520, 1127, 38909, 7259,
    91685, 96234, 17468, 207342, 69104, 182986, 64192, 164430, 222668, 187432, 102741, 221361,
    185131, 112512, 109143, 42727, 109411, 19517, 127145, 181151, 209825, 235747, 122609, 237234,
    139163, 232471, 68286, 186357, 246713, 230562]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [30867, 169378, 25037, 77892, 22350, 70575, 168387, 120333, 59411, 22502, 24026, 40878, 141774,
    34510, 6877, 64957, 78659, 24520, 149929, 51380, 43451, 70322, 31356, 40902, 128798, 72994,
    141883, 96061, 113300, 43811, 60082, 167244, 197767, 73300, 100446, 121277, 81917, 29722,
    24298, 43498, 38909, 44857, 86482, 96234, 90875, 17468, 207342, 114340, 164337, 125539,
    120416, 9865, 86548, 113908, 82383, 160105, 86589, 109143, 20284, 160477, 109411, 84747,
    20306, 31054, 109486, 88220, 24795, 90153, 224182, 239873, 181151, 149966, 183897, 116481,
    240583, 100601, 261318, 165979, 94367, 6019]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [59097, 30875, 59108, 25016, 50275, 169378, 63739, 25002, 44134, 23997, 78275, 188286, 70575,
    44327, 56, 78207, 6844, 59411, 29486, 44257, 24014, 178289, 64059, 40878, 207342, 28207, 1929,
    217090, 168459, 78659, 38909, 184228, 128798, 72947, 17916, 193663, 26498, 187432, 221361,
    185317, 109143, 42707, 52978, 127145, 13080, 56327, 199449, 186357]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [25016, 30867, 169378, 77892, 70575, 28414, 6844, 22350, 28448, 178289, 22502, 179029, 78275,
    59411, 24026, 76850, 259, 44327, 273, 159075, 64957, 40879, 24109, 72928, 70322, 113300,
    51380, 141883, 63911, 29150, 78659, 43451, 24520, 50746, 43811, 8020, 25338, 72994, 29238,
    47564, 20306, 10621, 90153, 113620, 188652, 41245, 43498, 189729, 7475, 60082, 175816, 100971,
    147631, 84558, 168459, 8817, 125539, 121012, 69493, 86548, 120032, 81917, 127621, 82383,
    86589, 109143, 141986, 42707, 84747, 142224, 149966, 199238, 100601, 171550, 223721, 200407,
    165979, 94367]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [167712, 25016, 6830, 63754, 30860, 33942, 100715, 22350, 28431, 135, 187323, 28166, 24026,
    28448, 135850, 22482, 59198, 59495, 6877, 59411, 31230, 154, 78553, 31254, 59448, 7084, 40879,
    22465, 63976, 78726, 78275, 189694, 273, 22502, 44248, 320, 78659, 167786, 8266, 18037, 40902,
    59821, 96066, 120502, 26376, 120774, 137723, 174485, 173978, 179150, 126811, 96143, 17430,
    34261, 42400, 160018, 118227, 155721, 72870, 113300, 87437, 167296, 184637, 76892, 1158,
    44857, 128635, 72392, 164095, 201681, 44905, 25551, 65045, 34348, 70928, 179179, 100368,
    120634, 128798, 25338, 107595, 41079, 184719, 113620, 23168, 70322, 29626, 69170, 51380,
    24182, 18887, 43451, 95989, 59636, 7770, 45015, 120752, 24520, 41245, 7232, 40932, 72448,
    7340, 188291, 51457, 192238, 167289, 29537, 41180, 164315, 188652, 30963, 96061, 96234, 34333,
    60082, 192246, 118768, 189225, 134640, 1581, 45806, 180906, 66267, 134431, 164264, 120799,
    98138, 18913, 184426, 71065, 72994, 951, 178364, 126910, 114340, 121739, 120901, 9623, 81690,
    19626, 25983, 81703, 18985, 73300, 141883, 121191, 9126, 189934, 2182, 101643, 64416, 8863,
    125578, 198746, 19837, 40663, 79634, 81917, 42277, 141986, 20284, 66559, 160477, 84747, 20306,
    119934, 97681, 90099, 88166, 72919, 43498, 73107, 221340, 51709, 157249, 28917, 170443, 38788,
    120416, 52148, 45459, 73238, 34758, 109067, 179442, 159798, 9865, 80918, 66828, 69493, 10961,
    137628, 47446, 2345, 113908, 193263, 198896, 217442, 165039, 30074, 190090, 46982, 214825,
    47599, 121495, 217112, 43979, 113453, 39942, 109037, 159149, 194126, 231784, 82437, 19425,
    129704, 20377, 149470, 18696, 121572, 90153, 128887, 71046, 173988, 96117, 157234, 100446,
    164696, 183050, 38960, 185004, 213100, 120959, 52122, 219100, 51604, 84569, 8984, 19295,
    61585, 119728, 77311, 77314, 86548, 175131, 11022, 142174, 109111, 61688, 118480, 102538,
    35747, 214407, 52694, 54415, 11131, 213172, 87874, 201769, 174040, 146971, 81887, 160420,
    71278, 92430, 99626, 82383, 136130, 92855, 32613, 195056, 53953, 66216, 127890, 158571,
    107318, 61762, 66565, 105969, 197783, 120124, 192458, 163425, 90089, 217480, 250916, 219231,
    121040, 19466, 130103, 12012, 26904, 24770, 251645, 65554, 185249, 70460, 138224, 20406,
    121599, 53303, 99531, 79092, 221446, 62137, 187972, 200748, 214841, 254762, 82791, 262004,
    249874, 239873, 88471, 27088, 207566, 264732, 190564, 223663, 223900, 149966, 252489, 224058,
    218750, 237118, 247844, 148246, 251913, 20740, 152580, 143026, 194929, 143104, 243459, 113531,
    229537, 20908, 216408, 215251, 48115, 228398, 48382, 100601, 263588, 165822, 223721, 143935,
    97047, 215773, 189305, 111234, 206993, 229206, 112700, 161478, 265118, 41655, 150820, 183444,
    221775, 49093, 100254, 119161, 97210, 211893, 197217, 132618, 239474, 239752, 41759, 139657,
    184008, 124053, 65730, 261569, 67770, 196490, 105155, 214021, 57794, 21759, 128483, 224245,
    233808, 223734, 76469, 182883, 218200, 112068, 41859, 91245, 224271, 89261, 243988, 223782,
    264889]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30839, 7, 30867, 16849, 27931, 25037, 77892, 115027, 126869, 59300, 65008, 24109, 168387,
    23970, 50376, 16916, 40249, 120488, 85675, 68981, 65940, 44203, 59987, 247330, 180719, 27973,
    18366, 25215, 89759, 114525, 1106, 86482, 90875, 17468, 134134, 97983, 229704, 1494, 81735,
    52042, 136107, 38801, 9378, 29271, 180984, 74049, 61189, 152086, 53239, 74102, 214869, 138725,
    83032, 62381, 14711, 6019, 123922]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [44108, 30839, 16849, 29124, 23970, 65016, 24109, 63784, 59300, 16916, 16942, 42024, 72928,
    85675, 114303, 120488, 76850, 34277, 115027, 40860, 40514, 68994, 78348, 135888, 170059,
    86052, 247330, 44203, 40279, 22805, 64271, 18208, 201944, 134134, 89759, 88060, 180719, 95892,
    18307, 1106, 25215, 60026, 90875, 97983, 78406, 42556, 114259, 121798, 81735, 217322, 18603,
    97950, 47319, 46076, 149898, 19878, 129934, 107301, 114525, 10156, 184289, 29271, 152086,
    53239, 74102, 214869, 140586, 12525, 6019, 49379, 243109, 87057, 250672, 197363]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [30839, 7, 30867, 22320, 40509, 27931, 169378, 42329, 77892, 63911, 28414, 126869, 178289,
    24109, 16916, 23970, 95798, 120488, 25077, 17411, 31303, 40249, 72928, 50376, 65826, 65940,
    85675, 66059, 44203, 68981, 164040, 45430, 180719, 18208, 27973, 18366, 247330, 159075,
    229704, 47564, 68788, 134134, 100971, 182372, 129934, 114517, 127621, 152086, 240971, 14711]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [30839, 22274, 16849, 77892, 29124, 23970, 95798, 115027, 169953, 16942, 24109, 28446, 28414,
    68981, 50376, 44203, 40860, 114303, 59300, 76899, 27973, 34277, 26392, 76850, 17008, 40249,
    118310, 65826, 76870, 147489, 29517, 180719, 135888, 65940, 7500, 247330, 33665, 23016, 89759,
    68788, 22805, 25434, 170059, 95892, 86052, 172804, 25215, 188755, 78406, 174452, 68485, 87397,
    60038, 114284, 137833, 134134, 81735, 2260, 24613, 195403, 217322, 138110, 97950, 223597,
    86537, 129934, 107301, 193234, 114525, 10156, 26852, 180984, 197584, 71316, 152086, 53239,
    199008, 83032, 194895, 198380, 62381, 221827, 230607, 63310, 243109, 87057, 249348, 16462]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,3,5) (7,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,3,5) (5,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo2.R07.PosZ
