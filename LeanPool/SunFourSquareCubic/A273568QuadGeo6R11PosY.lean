/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R11Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R11.PosY
/-- Packed bitset 0 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask0 : Nat := sunMask% [
  "ffffff3f33bbg13/a22be2a26f3ffffff2a22b23a2fb2eeeefe3abbb3faaafe2f2ff26afaf2ffffffaa32b",
  "a2a22ba2a26bffffffffa22b2ffffff1ff1b9ffffff3bf1b52affb82af0ffffffff8af0b2faffb0fefffc0",
  "af3b08af8bc0afff20bf0f0ffffff8af1f22af2b64af0bffffffffbf1b3g128/9999ffffff1991912aa2be",
  "08a4d4ffffff0880f30a8f90ffffff0faf90988abc088ff04cf5d4fffffffa92f82aa2bffa80bffffffff8",
  "f090g128/33fbfffffff9f591f80098g13/8f093f80f90fd64d4f801f2faafbef90ff0g19/a22b2fa009ff",
  "ffffff80190ffffff1f11fbffffff1913f32a1ffe4810f2ffffff88f8fa089ff2fe54f60911f288b8fe5f5",
  "ff608f0f3ffffff8a98faaabafa0a10fffffffffc14f2g18/999d99a888b8ccccdcffffff88889afa8f98c",
  "cccdc999999ccccfe988ff988f899ffffff8eb8b8aaaaba9a899ffffffff8889cg18/9f9999efccdca889f",
  "8ffffff8888ba99bf9fcdccdcc88bb8f9999f888ff88ff898fffffffababaffffff9e889ffffffff98f9ag",
  "18/1913f93881d82883d8ffffff08f9db490fd84c45dc8801d98989df08fff80ff1f8ffffffff3bff2a23f",
  "e0a41fffffffff889d8ffffffff11f9fffffffff1f1f8caf8fc44f5fffffff8f0f2f90ff0fc44f5ff01f0f",
  "8a8fcfc4ff5f8f0f0ffffffff10f0fa22f2fa00g10/8ff9ffffff1f11ffffffff1f31f12800f80840f0fff",
  "fff0880fa290ff0cc44f43919f18c88fcf81ff0f8f0f0ffffff8af0f22a22f20a4g21/1f1399ffffff5d57",
  "d52a0fb808f2dfffffff0802924c4ff44c46d4480390889b9c080ff008f29fffffff8f12b02af3f20a029f",
  "fffffffe26b2ffffffff55ddffffffff77f7fc44dcfcf4fffffffffc44d6fc4fd4fc44d4fdcfdffddddfff",
  "fffffcffd4fffffffe54f4ff77f7feccdffffffffc4cdeffffff5ff59fffffff5bf593ebf49a4af4d2ffff",
  "ff4ef4924aff925ff5d74af592cefc9e4efff64fff92ffffffdaf5ffeafeba5bf59ffffffffaf492ffffff",
  "3f3fbfffffff3f33bffaf2bf2a32ffffffff3b33bfffffff6e66ff6e6fffaaaabf2affff2af2bfffffffaa",
  "32bfaef2bf3b33bffffffffa23bfffffffff3fbfffffff5d5fdd2d909f0810f8ffffff8f139a181f994c74",
  "fc08919899999d0c5ff84cf4dcg12/2a3aba1a109ffffffff81098g18/1ffff13f00f80ff0f0ffffff4f44",
  "f60f2fff4f44f40f01f18ffcfc0f0ff20ff0f0ffffff8f10fc2f22f28ff8g10/00f0ffffff5ff9dfffffff",
  "5ff99179f9994829d0ffffff48fb92482f985d5ddd480990f8899ff80ff148f998ffffffca5fba6a2fbfcf",
  "af9fffffffff0991g129/19ffffffffb33bbffffff2810f0ffffff081093081f904c54df88fff8cedcdc08",
  "bff009f198fffffffe54f42abfb23b5f9ffffffff830f0ffffff9f99d9ffffffdf999fbf999fdf99d9g12/",
  "bfbfbbdfdddd9f99d9g12/9ff999ffffff9f9bb9bfbbbb9f99dfffffffff9999ffffff9f91f9ffffffff91",
  "993aa3ba1c92d4ffffff1b919b188f90feeefe198190ddcfde18fff09ff89fffffffdedef4ffffff1a809g",
  "19/5f55dfffffff5d5dddffffff5d55d5ffffffcf46d64c4fd4fd55d5cccfdccccfdc4f4ff44ef4d4g12/6",
  "e66f6cec5dffffffffcccdg19/1911f13991fb3b33f3ffffff1f11f3191ff1ddddfd5d55fdb999ff191fff",
  "99f9f9ffffffbb35f53f33f31b11fffffffff9f1f1g19/b33f3faf2fffa32f2fffffffa22fafa2ff2feeef",
  "efa23f2faaffefffffffaf2f2fffffffabafafafffafaa2fffffffffe22f2ffffff3ff9f9ffffff39f9f12",
  "cfcf819f9f1ffffff5dfdf708fff04ffcf458f9f088f9fc08fff008fcf1ffffff9bf9f12afaf22af8fffff",
  "ffff8f8f0ffffff3f3ffbg12/6c64fc48f0ffffffff8800f2192fff4f64f40a01f0a8f8fc080ffff8f0f0f",
  "fffff8a10f0fa22f24f04fffffffff8f0f9ffffff1f55dbffffff191fd32814da0a04d2ffffff09f4d2888",
  "fda4e44de0805f2888cde080fff08f4daffffff8b14ff3a36f20a04fffffffffc07d2ffffffff1f99fffff",
  "ff91ff1f80f98f8cfd8fffffffc0f9af88f98fe4fd4f80f94f88f9cff0ff0fafff0fffffffa1fb0faafb2f",
  "a1f9ffffffff91f91"]

/-- Packed bitset 1 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask1 : Nat := sunMask% [
  "ffffff3f33bbg13/a22ba2a22f3ffffff2a22b23a2fb2eeeefe3a33b3faaafe2f2ff22af2b2ffffffaa32b",
  "22a22b22a22bffffffffa22b2ffffff1ff1b9ffffff1bf1b12affb80af0ffffffff0af0b2faffb0fefffc0",
  "af1b08af8bc0afff00bf0f0ffffff8af1f22af2b20af0bffffffffbf1b3g128/9999ffffff1991912aa2ba",
  "0880d0ffffff0880f3088f90ffffff0f8f9098889c088ff04cf5d4fffffffa90b02aa2bffa809ffffffff8",
  "f090g128/33fbfffffff9f191f80098g13/8f093f80f90fd44d4f801f0faafbef90ff0g19/a22b2fa009ff",
  "ffffff80190ffffff1f11fbffffff1911f3281ffa0810f2ffffff88f8fa081ff2fc54f60911f28898fe5f5",
  "ff608f0f3ffffff8a98faaabafa0a10fffffffff810f2g18/999999a88898ccccdcffffff88889af88f98c",
  "cccdc999999ccccfc988ff988f899ffffff8a98b8aaaaba9a899ffffffff88898g18/9f9999efccdc8889f",
  "8ffffff88889a999f9fcdccdc888998f9999d888ff88ff898fffffffababaffffff9a889ffffffff98f9ag",
  "18/1911d93801d80801d8ffffff08f1db090fd84c45dc0801d98989df08fff80ff1f8ffffffff33ff2a23f",
  "a0a01fffffffff889d8ffffffff11f9fffffffff1f1f888f8fc44f5fffffff8f0f2f90ff0fc44f5ff01f0f",
  "888fcfc4ff5f8f0f0ffffffff10f0fa22f2fa00g10/8ff9ffffff1f11ffffffff1f11f12800f80800f0fff",
  "fff0800f2090ff04c44f41911f18888fcf81ff0f8f0f0ffffff8af0f22a22f20a0g21/1f1399ffffff5d57",
  "d5280f9808f2dfffffff0802924c4fd44c46d4080390889b9c080ff008f29fffffff8f12b02af3b20a029f",
  "fffffffa22b2ffffffff55ddffffffff77f7fc44dcfcf4fffffffffc44d6fc4fd4fc44d4fd4fdffddddfff",
  "fffffcffd4fffffffe54f4ff77f7feccdffffffffc44d6ffffff5ff59bffffff5bf5936bf49a4af4d2ffff",
  "ff4af4924aff925ff5d74af592cafc9e4efff64fff92ffffffdaf5bfeafeba5bf59ffffffffaf492ffffff",
  "3f3fbfffffff3b33bffaf2bf2a32ffffffff3b33bfffffff6e66ff6e6fffaaaabf2affff2af2bfffffffaa",
  "32bf2af2bf3b33bffffffffa23bfffffffff3fbfffffff5d5fdd29109f0810f8ffffff0f119a181f994c54",
  "fc08119899999d081ff84cf4dcg12/2a32ba1a109ffffffff81098g18/1ffff13f00f80ff0f0ffffff4f44",
  "f60f0fff4f44f40f01f18ff8fc0f0ff20ff0f0ffffff8f10f02f22f28ff8g10/00f0ffffff5ff99fffffff",
  "5ff99179f9994809d0ffffff48f992480f905d5dd5480990f8899ff80ff148f990ffffffca1fb26a2fbf4f",
  "0f9fffffffff0991g129/19ffffffffb33b3ffffff0810f0ffffff081093081f904c54df88fff8ccdcdc08",
  "1ff009f190fffffffe54f42a3fb21b1f9ffffffff81090ffffff9f9999ffffff9f999fbf999f9f99d9g12/",
  "bfbfbbdfdddd9f9999g12/9ff999ffffff9f99b9bfbbbb9f999fffffffff9999ffffff1f91f9ffffffff91",
  "913aa3ba1890d0ffffff199193188f90feeefe198190ddcfdc18fff09ff89fffffffded4f4ffffff1a809g",
  "19/5f55dfffffff5d55d5ffffff5d55d5ffffff4f44d64c4fd4fd55d5cccddccccfdc4f4ff44cf4d4g12/6",
  "e66f64e45dffffffffcccdg19/1911f13911f93b33f3ffffff1f11f3191ff1ddddfd5d55f59999fd191fff",
  "99f9f9ffffff9b11f13f33f31b11fffffffff9f1f1g19/b33f3faf2fffa32f2fffffffa22f2fa2ff2feeef",
  "efa23f2faaffefffffffaf2f2fffffffabafafafffafa22fffffffffa22f2ffffff1ff9f9ffffff19f9f12",
  "8f8f819f9f1ffffff5dfdf708fff04ffcf418f9f088f9fc08fff008f8f1ffffff9bf9f12afaf20af8fffff",
  "ffff8f8f0ffffff3f3ffbg12/6c44fc08f0ffffffff0800f2190fff4f44f40801f088f8fc080ffff8f0f0f",
  "fffff8a10f0fa22f20b00fffffffff8f0f1ffffff1f15dbffffff191fd32814da0804d2ffffff09f4d2888",
  "fda4c44d60805f2888cde080fff08f4d2ffffff8b14ff3a36f20a04dffffffff805d2ffffffff1f99fffff",
  "ff91ff1f80f98f88fd8fffffff80f92f80f90fc4fd4f80f90f88f9cff0ff0f8fff0fffffffa1fb0fa2fb2f",
  "a1f9ffffffff91f91"]

/-- Packed bitset 2 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask2 : Nat := sunMask% [
  "ffffffbfffbg14/bffbg19/bg23/bfbg23/7fffff3g21/dg21/bdg23/dffffffdffffdg15/7g17/7g149/d",
  "9g32/eafffceg10/cfffdf9cafffafag16/effffeee7ffffa7g142/7ffbg15/7f9g16/bffbfffdff7fffff",
  "6ffffbafffff3g29/27bg56/bfffffbg17/dfdffff7g15/bbfdg10/3g58/abfbffafffffeg13/effbbffff",
  "aefeffffffffaefffffeffffffbfbg41/dg19/dg16/df9fd9fbebg16/efeg10/bebg61/cg11/cdedddffeg",
  "27/eeeg166/9bff9g18/ebffffeefffffd7fffccaffdg18/eag156/7dfdg31/e6g10/efffffdefdffdfddf",
  "fffffffeg11/efcfdg30/dffdg15/bf7fbg18/ceg10/ceffffcefcfffeg17/bffffeffffffff7g24/bg32/",
  "b7fbfffffffee7fffee6fffaaefbfeaffffaeffbffffffffafeffeeffffffffbg40/7bg15/7g15/eff7ffb",
  "fffffbg23/eg49/bff9g14/efffffffffefffffdff7fdeffefdafafffag17/eg66/bffbfc8g10/dc6dfdf8",
  "ad9fff6fffeeffbffffffffbg10/efafbg181/8afffdefffffcefffdcefcddaabfffffffbffffffffefcfd",
  "eeffffffffbg19/dffdfdg48/dfffdg25/dg38/dfdg15/7g21/cfffdfeffffffffddfdefdg10/eg11/eg10",
  "/e6g159/bbg17/bg17/77fffffffffb3g29/bg141/bg42/9ffffefffffddfdff8affffaaffffag11/bbfdf",
  "feg48/dg17/aafff9fffffefffffdeefffe8ffffbag16/cefffffeffffefag255/"]

/-- Packed bitset 3 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask3 : Nat := sunMask% [
  "g10/bg138/dg258/dg17/bg32/7g151/bg37/bg18/eg94/bfffffbg17/dfdg99/ag19/efffbffffaefeg15",
  "/eg50/dg19/dg20/ddg97/cg48/eeg166/9bg21/ebg17/dag215/6g25/dg55/dffdg15/bg22/deg19/cfff",
  "eg22/eg33/bg32/b7g22/befbffag23/eg66/7g51/eg49/bff9g41/dffffffag84/bffffccg17/bafbfff7",
  "fffeeg208/aag16/dffcfdeag22/eeg28/dffdg375/bg47/bg172/bg59/9fffffeg72/dg17/eeg22/9ffff",
  "fag286/"]

/-- Packed bitset 4 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask4 : Nat := sunMask% [
  "g25/bg78/3g43/bdg220/9g55/9dbg30/7ffffb7g145/bg17/9g133/bfffffbg17/dfdg21/bfdg10/bg58/",
  "bbffffag19/efffbffffaeg17/eg50/dg38/9fd9ffeg17/efeg10/bebg61/eg47/eeg167/9bff9g18/ebg1",
  "7/daffdg18/eeg192/6g25/dg74/bfffbg19/eg16/dffcfffeg22/eg33/bg32/b7g21/bbefbfeag17/afef",
  "feeffffffffbg57/7g51/eg49/bff9g39/efdffffffag84/bffffeeg17/bafbfff7fffeeg11/bg10/efafb",
  "g181/eag19/effeag17/efeffeeg153/dg37/cg17/deg12/eg11/eg11/7g159/bg47/bg172/bg59/9bffff",
  "eag17/bfdg51/dg17/eag22/9fffffeg17/eg10/efag255/"]

/-- Packed bitset 5 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask5 : Nat := sunMask% [
  "g25/bffbg43/bg75/bdg35/dg217/eg16/cfffff9dffffag18/effffeg154/bg17/dg16/bg15/efffffeg9",
  "4/bfffffbg17/dfdg20/bbfdg69/abfbffag19/effbbffffaffeffffffffbg209/cdedfdg31/eeg166/9bg",
  "22/bg11/dffffcdag21/eeg192/eg17/effffffddg22/dfdg30/dg18/bfffbg19/eg10/cfffffcffffffeg",
  "22/eg33/bg32/bffbg13/eeffffabffbfeaffffaeffbffffffffafeffeeg50/bg37/bg29/eg49/bff9g30/",
  "dffffdeffffdafffffag84/bffbffeg10/dceffdf9ad9fffffffeeg11/bg197/ag16/cffcfdg19/efcfdee",
  "g153/dg37/cg15/dfdg13/eg11/eg171/bbg17/bg28/bg172/bg53/ddfdff8bffffaag16/bbfdffeg66/aa",
  "g16/eefffebffffbag17/eg268/"]

/-- Packed bitset 6 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask6 : Nat := sunMask% [
  "g10/bg14/bg100/dg22/dg30/dg227/ceg10/cfffffbg29/eeg153/bg37/bg18/bg100/bg17/dg101/afff",
  "ffeg13/eg78/dg19/dg16/dfffdg98/cg11/cdedfdffeg28/eeg166/9bg21/ebfffffefffffdffffedbg18",
  "2/dg43/efffffdeffffdg58/dg18/bg22/deg10/cfffffeffdg26/eg33/bg50/efffffbffbg26/eg50/bg3",
  "1/efffffbg29/eg52/9g24/efffffdfffffeffffdg24/eg71/c8g11/eeffffbafbg217/caffffeg11/cffc",
  "fdg24/eeg28/dffdg50/dg324/bbg394/eefffebg29/eg262/"]

/-- Packed bitset 7 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask7 : Nat := sunMask% [
  "g25/babbg14/aafffffeffefffffffffbfffbaafeafeffeeffefeffffffaaffbeeefffeffbfbfffffffffe",
  "afefffffffffbbg12/dffffbdg19/bfffdg25/bfffdg19/bfbbg10/bbg130/b9fffffffddfffffeebbg14/",
  "cag17/bfbf9dafbfafeg16/effffeffffffeaafffffffffcfa9g130/bfbfffffffdffdff9fbb9g16/9g18/",
  "affffbefffffbg23/efbffbffffffff9fb9dg18/ddfffffbbg16/9fffff9g16/ddg13/bfbffffff9bfbfff",
  "ffffffbbbfffffffffdg29/aabg15/aafbffaeffag12/efeefebafffbaafabbffffffaebfbaeefffefbbbb",
  "ffffffffbfbbg23/ddffffdg33/bbbaf9bb9faafffafffe98fffffffebabafffffffebabffffffff9fffeg",
  "25/cefddg18/efeg11/eg15/cffffcg12/eefffeeeeg10/dffddg138/dffffdf8bff9g14/bfffe9fff8fff",
  "fffffbffbcdbffcfffffff8fff9ffffffaefffaffffffebg22/bffffbg14/afbbg20/eg11/bfbg13/affeb",
  "g33/efbeg44/efdg15/efffffffdg11/ddg11/cg21/efeffffffdfff9fffffffdfffdffbfffbg16/9feaff",
  "fbg10/bbcffe9eeefffeg18/effffffbffbg11/9effffffbfffbg14/eg36/efffabeabfeaffffeeg10/baf",
  "abfeefffffbfbbffffffffbfbg30/bg17/bffffffbg10/bbbfffbfeg23/efffffffffbg31/dffffdffbbf9",
  "g32/bbfbeffefcefefff8ffff8ffffffafbffefffffffffbg57/bffbfefeg11/effefbabbffbefffeffbfe",
  "fffffffbffbfffffffefag178/cffffe8fff8g11/acffefdaafffaf9fbf8fffffffefefceefffefbg11/8f",
  "efcg131/dg11/dfeeg22/ceffcg13/deffefefffefffefffffffffefefeffffffffeeg159/bbbg16/bg22/",
  "bbbfffbg16/bbg157/bg15/dg17/dffffe9g13/bff8bfbffaag16/9bffffeeffffeafafffffffffefeffff",
  "ffffbg18/ceg16/aafffffeg11/abffa9faffaeeffff9g11/abaffffffffefag10/dg244/"]

/-- Packed bitset 8 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask8 : Nat := sunMask% [
  "g25/bg46/bg18/bg12/bg25/bg17/bdg220/9g17/bg15/ag27/afeg21/efffffffag146/bg17/9g73/bffb",
  "g12/dg25/bbg22/bg41/bg11/bbg58/bbffffag22/bbffffaeffbfffffffeefffffeg50/dg43/bag17/efe",
  "fffffffffebebg38/dffddg67/efffffeeg14/dg145/9bff9g18/ebg40/eeg10/ebg180/eg72/eg50/eeg2",
  "3/eg29/bg22/bfffbg61/eag17/affffeefffffbffbg109/eg49/bff9g48/ag84/bffffeg25/efffeg12/b",
  "g10/efag183/eag22/aag17/efeffeefffffbg11/efeg133/dg37/cg31/efffffffffefeg171/bg47/bg23",
  "8/aag22/effffffbg11/efeg27/dg17/aag27/beg17/efeffffffffefag255/"]

/-- Packed bitset 9 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask9 : Nat := sunMask% [
  "g25/bag16/affffffeffeg18/afeffeeffffeffffffeafffeeefffeg17/eg10/bg12/dffffbdg19/bfffdg",
  "29/dg19/bfbbg143/9fffffffdffffffffbbg15/ag27/afeg29/ebg11/edg143/dffffbf9g16/9g30/bg23",
  "/efbffbg11/ddg19/dfffffbbg22/9g31/bffffffffdbfbfffffffffbg41/eg18/bfbffafffag18/bafffb",
  "eaffbfffffffeefffaeefffeg46/dg52/ebefffffffefafafffffffefabg38/cefddg20/eg32/cg13/efff",
  "efeeg14/dg143/df8bff9g18/ebfffag25/8fffdffffffeefffaffffffebg22/bg19/eg23/eg27/affebg8",
  "1/efdg36/dg33/efeg126/bg65/eaffffeg12/afbffeefffffbffbg109/eg41/dffffdfffbf9g44/efff8f",
  "fffcffffffeffffefffffffffbg57/bffbfefeg22/beg16/bg10/efeg178/effffeag22/aafffbg13/efef",
  "eeefffefbg13/efeg131/dg11/dg25/dg215/bg47/bg238/bag16/dffffffefffffbfbg11/effffffffbg1",
  "8/ceg16/aafffffeg21/aeeffffdg11/efeffffffffefeg255/"]

/-- Packed bitset 10 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask10 : Nat := sunMask% [
  "g25/bag16/aafffffeg21/efefffeg11/eaffffeeg32/bg12/dffffbg24/dg29/dg19/bfbg11/bbg147/ef",
  "bg15/ag17/bfbfffffffefeg29/eag11/a9g132/bfffffffdffdffffbfbg16/9g18/bg11/bg25/bg13/bbg",
  "20/dg61/bfbffffffdbfbfffffffffbg41/aabg16/afbfffeffbg19/afffbeafffbffffffeebfbfeefffff",
  "bfbfffffffffbfbbg146/cefdg21/eg11/eg15/dffffdg12/eeffffeeeg14/dg138/dffffdf8bffbg23/9f",
  "fffffffbffbg13/9fff9ffffffeeg10/ebg42/afbg21/eg11/bg15/effeg36/bg45/efdg15/eg20/dg11/d",
  "g169/eg36/efffffffffeaffffeg12/afbffeefffffbfbfffffffffbfbg74/eg23/eg41/dffffdfffbfbg3",
  "3/bfbffffffffefffcffff9ffffffeg14/bg57/bffbfffeg11/eg10/befffeffbfffffffffbffbfffffffe",
  "feg208/bfffbg18/effffffbg11/bg135/dg11/dg29/dg211/bfbg45/bg229/bfffffffffag23/efffffaf",
  "ag39/ceg16/aafffffeg11/abfffffffffeeffffbg11/abag10/eg255/"]

/-- Packed bitset 11 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask11 : Nat := sunMask% [
  "g25/bffbg43/bg31/bg25/bg17/bdg23/dg29/dg184/bg14/cg22/9dffffag18/effffeg154/bg17/9g16/",
  "9g23/bg32/bffbg62/bg40/bbg11/bbg40/ag17/abfbffag19/effbbffffeafebfffffffaefffffefffffb",
  "bfbg158/cefddg32/eg15/dffffdg12/eeffffeeeg160/9bg22/bg16/cdbg10/9g10/eeg10/ebg27/bg14/",
  "bfbbg48/afffbg81/efdg15/efffffffdg11/ddg11/dg49/bfffbg19/eg16/cffefffeg22/effffffbg26/",
  "bg14/eg40/abefbfeaffffeeg11/afeffeefffffbffbg109/eg49/bff9g36/effffdefffff8ffffdg79/bf",
  "fbg15/effffbafbfffffffeg12/bg10/efag184/afffdg12/cffefdaafffffbfffdfffffffefefdeefffff",
  "bg147/dg13/eg23/efffdg13/dg197/bbg17/bg22/bbffffbg17/bg191/dfffffbg17/bfffffag17/bg11/",
  "bg41/eg17/aag17/efffafffffbefffffbg11/efeffffffffefag255/"]

/-- Packed bitset 12 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask12 : Nat := sunMask% [
  "g25/aefbfeaaffbfffffffaafffffbfbbeeffffbfbffffbafffafbffbeeg11/affbfeeeffffbg11/aafbg1",
  "0/bbg12/dffffb9bbfbfffffffffefffffbffb9fefffdbafbbdffffffdeffff9bfbf9g13/effffdafbg12/",
  "bg140/bfb9ffaffbf8fffdffffffff8fbfffbffbfffffffafffbf99fbff89g17/affffeefffffffbffffff",
  "fff8ff9g130/bfbfffffff9ff9df8ca99g13/cff9bffdfb9fdfedffaebfbfbefbff9dff9g25/acafffffff",
  "ffaefbg19/999ffbffffffc9bafbfffffff9fbfbfb9ffbffdeffa99bfbcdfeffdfdffffffafbffffff8bfa",
  "ffefffffcb9afffffffffd9g28/aaabbeeeefffffffffaabbbfabfbbfefeffbbbbbbeffeffbabffbeafafb",
  "ffffffaebabffeeffffbbbfffffffffbg142/bbfbfffeeffffaabg15/bbfffffffffaaabffababffffffff",
  "bffbg14/eeefffeaeg10/aag11/bbfbg13/aeafbfeeg10/afbfbfbbffbfefeffffaffbffaefffefffffafa",
  "fbffffffffbafffeeffffbbbg10/ag11/9fffffffff9fbffbf89fff88g11/8fffbfb9fffccffffb99ffb8d",
  "9ffffc9ffbf9fffbffffff8efffffeffffcag24/9f9bg13/a9fb9aaffdffffffffbdffbffdffdeefffdfa9",
  "f9ffb9f9daebffbaag17/effffea9g11/bfbfffffffffdfddg19/dg11/cefdffedffdfcffddfdcfdffddfd",
  "ffffffffcfffdfffffffedefdfffffffecefffffffffecfffffffffdg11/dbfffbfbfffbceg15/bfafffbd",
  "ffffffafffbcfffffdeffffcffffbg12/efffffdbg11/bg14/bg14/afabfbafag20/eefeffeeefffabeabf",
  "eaffffaafbffffffffaafafffffffffbfbg12/bg27/babfaafag10/bbbbfaffbbfefeffaabfbfffffffaef",
  "ffbeefeg14/eefffffabbfffffffffabfbg19/9ffff9ff9bf98ffaf9g14/bfffcfdefdaf8bf9ffffffcf9f",
  "fb8ffaf9g12/efefffcffag10/8ffdffffffdffbdfffffffdffff9f9fb99cfabdffffffffdff9bfabfbfdd",
  "dfddfccffdf98bfff89ff9ccfbf9ffffffcadfbfeeffffcfag11/8fddg129/bdffffffffbfbfbffffffa9f",
  "afffffffffdfbdbfbfff9cdfedfa9fffdcffedd99fff9f9fbg11/efdeffffffbg11/9fffdg126/dfbff9ff",
  "ffffffdfb9fabfbbfcbffdfffffffb9fbffedffdfeffffb9dffbfddfff98fff9dg11/defffdffffffdag16",
  "1/99bg16/9ffbffdffddfdffdfddffdf99bfff99g15/bbbfffffffffdb9bfffffffffbg27/bfffefffffff",
  "bg11/bfffffffffefffffffbg39/eg159/efefffffbfffffffffaabfffbbfffeffefffaabfbaffeffbafff",
  "ffbfbffffffffabbaffffffffefaeg20/dffffbffffff99fffbf8fefb8afefbfffffffdfffffafffbcefef",
  "fecffff99feffa8ffff9afffbffffff8bfeffffffffdag11/cg124/"]

/-- Packed bitset 13 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask13 : Nat := sunMask% [
  "g25/bffbg14/bbg27/bfbg55/bg17/bdg19/bfffdg25/bg185/effbg14/cg16/efffff9dffffag18/effff",
  "eeg153/bg13/9eeb9g16/9ffffffdffffdffffffbfbefbg92/9fffffbg40/bbg53/abeg15/abfbffag19/e",
  "ffbbffffeffeffffffffaffefffeg167/eeg33/eg35/eeeg166/9bg22/bfffffcffffffbfffcdbg21/ceg3",
  "9/bg16/bbg32/bg67/ddg32/efdg11/dg11/dg24/dg30/dg18/bfffbg19/affffdg10/bcffffffeg22/eg3",
  "3/bg14/efeg26/eeffffefffffbbffbfeaffffeeg11/afeg122/eg49/bff9g24/cfffffffbffbffffffefb",
  "fff9g17/efeg46/9ff99g13/dff9ffbg17/9affffbbfffcdg10/cbg197/bfffdcg11/cffefdfffffffbg13",
  "/efdeg154/dg13/abfbg14/bbfbffefffdg13/dg197/9bg17/bfffffffffdg12/bbffffbbg16/bg55/eg23",
  "7/eg17/aafffffffffefffffffbffbafffffbafffffbg10/affeg266/"]

/-- Packed bitset 14 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask14 : Nat := sunMask% [
  "g25/beg16/aafffffbfffeeg11/bafffefbfffeeg11/affbfeefffffbg11/aag12/bbg12/dfffffdg49/bf",
  "bfdg19/bfbg12/bg146/eg17/cg22/ddffffcdg22/eefffffffbfffffffffeff9g132/bfffffffdffdff9f",
  "ag18/9bg10/dg11/bffffff9g25/bg14/bg19/ddg30/bg15/ddg13/bfbffffffdbfbfffffffffbfbg39/ae",
  "ag15/eefbbfffffbg12/effefffafffbeafafbffffffeefabffefffffbfbfffffffffbg149/eeg23/bg15/",
  "ebebg11/bg14/eeffffeaeg10/aag141/dffffff8bg16/dfffbffbfffdcg10/cdbffffdfffff9fffbfffff",
  "feeg10/ebg27/bg14/bffbg24/eg23/eg37/bfbg59/dg11/dg12/dg20/eeg159/afag26/eeg10/ebeabfea",
  "ffffeeg10/eafafffffffffbfbg86/eg65/dffffdfffbf9g24/cg17/cffffbcffff9g12/efffffeffag60/",
  "bbg19/bbbfffbbffbfffbfbfffffffbffbfffffffffbg11/bg170/bffffffcg16/ddbfff9fbg16/effffff",
  "bg11/bfffdg187/dfffffdfffdg187/9bbg16/bffbg19/9bffff9bg16/bg23/bg269/eg17/aafffffbfffe",
  "g11/effefffafffffbg11/bbag10/ag42/eg26/cg23/dg11/cg149/"]

/-- Packed bitset 15 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask15 : Nat := sunMask% [
  "g54/eg41/eg46/dg35/dg210/eg12/cg22/ddg23/effffeeg20/dg164/effdg11/dg44/eg34/dfdg29/dff",
  "fffdg33/dg11/dg47/eeeefffffffffeeg21/eg23/effffffeg293/eeg10/eg11/eg60/eg11/dfffffffff",
  "dg11/eeg11/cg11/cg10/cddg21/eefffffeffffceg46/eg19/dfffeffffdffffffffdfddg30/efdg65/df",
  "ffffffddffffffffdg23/dg11/ceg10/eg154/efeg20/eeg34/eeg58/eefeg21/eg47/eg34/dffffdfffff",
  "feffeg20/dfdffdg18/dg17/efffffcffeg284/eg23/cfffdg11/ddg24/eg22/dg126/dg37/dg22/ddffff",
  "fffffdg23/dg181/dfffffdg16/ddg156/eg260/dg36/dg10/ceg10/dffeffffffffdg11/cg11/deg136/"]

/-- Packed bitset 16 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask16 : Nat := sunMask% [
  "g143/dg238/dfffffffcg12/cg22/ddg23/effffeg165/dg23/dg11/dfffffffffeg70/dg10/eg12/dg22/",
  "eg23/efffffeg53/effefffffffffeeffffefffffeg34/effeffffeg304/eg11/eg82/dg11/cg12/dg11/e",
  "g10/cdg22/ceg58/eg24/eg14/ddg59/dg31/cffdffefffffcffdffffffffdffdg20/efeg32/dg11/dg11/",
  "dg18/effffdg11/cg29/eg77/eefeg33/efeg56/eg107/dffffdffffffcg23/dg41/efeg39/dffffdfffff",
  "fdg12/dffdg20/dg22/dg179/eg23/cfffdg11/dg24/deg149/dg60/dg658/dg11/dg11/effeg20/cffeff",
  "ffffffdffeg20/cffeg146/"]

/-- Packed bitset 17 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask17 : Nat := sunMask% [
  "ffffffbfffbg14/bffbfbffffbfffffffbfffffbffbfffffffbfbfffffffffbfbg51/9fffb9fffffffffdf",
  "dbbffb9bg18/bffbdffffff9bg196/bdfd9fffffff8ffdfffffffffeffffffffbfffffff8fffff9dffffbg",
  "18/effffeeg161/9fd9bf9bf99g13/affbfffffbdfffcdffabdfbfbafffffbg63/bdbfffffffffeg12/bff",
  "fffbg10/bfbfffabg22/abffffeg48/bbffbeffefffffffffabfbffaffffeefeffbbbffbffffffbbbg15/a",
  "ffefffefeg158/9dbg14/bg24/8cfdd9afefdg26/eeg32/dg11/9fffff9g13/afffffbfffdfeffffffbffb",
  "ffbg26/dg30/dg11/dfbffff9bfffcg12/bfffffbfffffcfffff9bfffcdbg21/eafffffeg32/9bg12/bbff",
  "bb8fffdffffffffbffbffefffffcffffc8ffd9fdffddbg17/afffffeeg31/dddg31/efffffffffdfcffdff",
  "dfffffdfddg20/efcfdg30/dg11/dbfdfbfbfffbdffdg15/affffdffdffcffffbcffdg20/dfffffeg33/bf",
  "ffffffbfffbfffffffbg12/bffbfffffffeefeffeeffffbbffbfbbg17/afeg50/bfbfbfeffeg18/bffffef",
  "fafffffbfbfbfbg23/effeg38/9ffff9bfbff98ffffbffffffffefffffffffcffeff8fbfffffffffbfbg21",
  "/efeg46/bfff9cffddffffffffeffbffaffbfffffffccfdfdf9adfffbg16/cafffffeeg151/dffffffffbb",
  "fffffffffaffcfbg13/afffdcffcdfffffffcffcddg19/efcfdeg29/9ffdf9ffffffdfbfffffffffdfffdg",
  "17/bfffffff9ffdfdg24/dffffdg30/9ffdg14/bbbfffdffefffffffffbbffffafffffffeff9dbdfffdg25",
  "/eg165/9bdfdf9bg17/bffffbfffffffdfffdfdfdfbbffffbg17/bfdg626/"]

/-- Packed bitset 18 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask18 : Nat := sunMask% [
  "ffffffbfffbg14/bffbg23/bg73/dffffdg17/dg23/dffffffdg239/dfffff9dg224/bdffffdffbfffbffb",
  "g100/bg16/eg102/affffeefeg242/ccfdddffeg196/9bg22/bfffffcfffff9ffffedbg180/dfdg41/dfcf",
  "ffffdfffffdfdg56/dg18/bg23/effffdfffffcfffffeffdg105/efefffeg84/bfbg23/bfffffffafffffb",
  "fbg80/9g24/effeff8g88/9g19/effbffffffffeffffffadg180/dg38/afffdcffedfffffffcffcg56/9ff",
  "df9g40/bfffffff9g324/9bg34/dfdfdg654/"]

/-- Packed bitset 19 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask19 : Nat := sunMask% [
  "g25/bffbg33/bfffffffffbfbg56/dg13/bffbdg19/bfffdffffffdbg221/eg16/cfffff9dffffbg18/eff",
  "ffeeg167/dffddg16/bffffffdfffedffbfffbg97/bfffffbg16/eg23/abffffeg66/abfbffafffffefeff",
  "bbbffbffffffbbg16/affefffeg202/eeffffffeg28/eeg166/9bg22/bfffffcfffff9bfffcdbg21/eag15",
  "7/dfdg31/efffffffffdfcffdffdfffffdfddg22/cfdg30/dg18/bfffbg19/effffdfffffcffffbcg29/eg",
  "33/bg32/bffbffffffffefefffefffffbffbffbg17/afeg52/bfbg31/afffffbfbfbfbg23/eg52/9g24/cf",
  "feff9fbfffffffffbfbg21/eg52/9g16/bffeg11/efffffdadg180/dg38/afffdcffedfffffffcffcddg19",
  "/efcfdeg192/eg17/dg197/9bg17/bffffbg11/dfdfffffffffbg17/bfdg626/"]

/-- Packed bitset 20 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask20 : Nat := sunMask% [
  "g10/bg14/bffbg23/bfffffffbg65/dffffdfffffffffdfffffffdg30/dg200/d9fffffff8ffdg26/8ffff",
  "fddg23/eg169/d9fffff99g22/bffffddffffffbg72/bdbfffffffffeg18/bg10/bfffffeg23/ebg61/eg1",
  "5/affffeffeffbbfffbg24/effeg277/dg17/9g19/bg15/bg29/dg42/dfbffff9bfffcg18/bg11/9ffffcd",
  "bg21/eag38/9g14/bffbbag18/eg10/eaffdfffffddg57/dddg49/dfffffdfddg20/efdfdg30/dg11/dbff",
  "fffbfffbdg18/affffdfffffdffffbcg110/efffeg29/afeg52/bfbfeg21/bfffffffafffffbfbfbg67/9g",
  "11/8ffffbg24/8g88/9cffdg15/effbffffffffefffffdadg20/cg159/dfffffffffbfffffffffaffffbg1",
  "8/efffdg11/dg24/dg150/dg18/bbg33/9dfffffdg197/9bg22/bg11/dg29/bg628/"]

/-- Packed bitset 21 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask21 : Nat := sunMask% [
  "g10/bg14/bffbg23/bg325/bg11/dg35/ddg191/bffbfffbffbg22/bffffddffffffbfbbg69/bfbfffffff",
  "ffeg35/bbg85/eg20/eg316/dg17/9g96/dg13/bffffbffffcg30/9fffffdbg61/9g17/bfeg33/dffdg61/",
  "dfdg49/dfffffdfdg56/dg12/bfffffbfffbg24/dg10/bg115/eg84/bfbfeg21/bg13/bfbg81/dg23/eg94",
  "/9cg21/bffffffffefffffdbdg180/dfffffffffbfffffffffeg23/eg71/dffdf9ffffffffbfffffffffdg",
  "34/dg60/dffdg15/bffffdffeg225/bbffffbbg34/dfffdg654/"]

/-- Packed bitset 22 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask22 : Nat := sunMask% [
  "eeffeeg11/befefefeeafeaeeafebffffffeeaffeefafeaeeefeaffbffbfeafeaefafeaeefffaeeafeeeef",
  "feaeeeffaeeeffaeeeffffeafeaeceeccfc9e9ffffff9cdce88cece88dd9f99ffffffcc8e88dfff99cecf8",
  "ceeaeaacfdececccecfcc8ef8cc8e88fffffffeefaacecff8fffffffeaeaacc9a88ffffffeffaa8cdcb88c",
  "ccecccf8aa8ffffffcccecccf8a88cccf88efafaaffffffdd8a8dfc8af8cc9b88eebfaaeeebaacecef8ccc",
  "ffffc8b88ecceccff9f99effa88cdcaffcc8a88cfcfccffffffcc8a88df9f99fccf89eeaaaacc8a88ccca8",
  "bcf8ff8cc8b88cf9fa9ffffffcecaf8ccfffffcaa8acdfa8acd9abaffffffddcafacd8aafdd8a8affffffd",
  "d9b9bdf9fffedcf8affbaabefabeacd8a8acd8bfacd8a8bcd9faaefebeacfcefacdcfffffaaafccfa88ccf",
  "a98effa88cffa8ffcfaa8ccfa88ffffffccfa98cffaf8cdff88eefbaaccff88ccfa88ccfefcccfa8cccffb",
  "8eefbaacefefcccfffffdfb99cd8af8dd9af8effffbcdcef8efaafacf8af8g12/cffaffcdcff8efeefecdc",
  "afccd8af8ff8af8efbffacdfff8ffebfacfcaf8cdfffffffaf8ecca8ag12/edea8aeccacaecca8affffffe",
  "cee8fefcf8afddffbfffbbbecca8aecca8aeccefaecceceecdfaaeefbaaeecafeeccffffddb9fecaa88fc9",
  "a98effa98efca9fecaa88fc8a88ffffffefaaaaff9bb9ecffc8febaaafd9b99ffffffec8af8ec8af8eebfa",
  "aeeebaaeeeafaeceffffc8af8cd8baccf9f9feffbaceffbaecc8f8ccc8b9cffffffccffcccf8bfccccfffe",
  "eabafcc8f8feeabaedfcbfcdccb8ccc9fafeeebaececbfcfffffffc8ffcg120/cd9ec8fd9fd9ffffd9cdfe",
  "c9cc9fe8cc9ecfffffffccbec8ffffffccdfc8eebeeacc9ec8cc9eccccfef9ccfec8ecffe8fffffbcfdef8",
  "ccg10/cf8a88cf9ad8effa88cfcecccf8aa8ff8a88g14/8aa8cfff88ffaaaedf9b99ffffffcf8af8cf8a88",
  "df9fa8efebfacfcbfccfcfffffaa88cfcefccfdedfeffeccefceecdfcecceffeccffffffcfcececfcecfcf",
  "dfccffefeecfcfcccfcecccfcefccfcedfdfdfecefefeeefcefccfcfffffeefeg120/ec8a8fec9ad8effa8",
  "fefeaaaec9a88fcfac8g18/eccf88eeefeeec8a88ecfa88eccffcec8f8fecbfa9eeebfaffdbf9fdfffffc8",
  "b88dddfddffffffefffccffffffcdcfcccccfccffffffefefeecfefcdfccfcceeffefcccfcccccfcccccff",
  "cccffcdffffffeeefeedecffdfffffffcffdccccaa8ccda99effa88cdcac8cdca88cccb88ffffffdcfeecd",
  "fdf99cecf88fffbbbccca88fcea88cccff8dddb9bccffa8eeefaacefaf8cccfffffffffeefaaaeebabafff",
  "bbbefefaaeeeeeeeffabaffffffeefaaaefeaafeeeffefeeeeeeeaaafeeababfeaafaeeabaaeebfbafffff",
  "feeeafaeeeffffeaeeacd8affecdefffffaffcdceffcc8affcc9bffffffffcc8affcf8affccg10/cc9affd",
  "c8affcc8affcc8affcc9fffeeebffceceffddcffffcceffcffa88cefa9feffa98dffa88cefa88cefa9ffff",
  "fffcefa88cffa8fcfff89ffffffcfff88cefa89cefafcfefa8ccfffa8eefbfacffaf8defffffefa88efaaf",
  "bcffad8effa9acfea98cfeefccfeedcffffffcfeedcffbebaffef98efaabacfaf9fcfaa98dfaaf8cfaa98d",
  "fbfb9efebbacfeaf8cfefffffaa9acc8fa8cc9fb8efffa8cdcfafcc8fa8cccfecffffffdddfffdf9fb9ccc",
  "fa8eeafaadc8fa8cc8fa8cc8fffdc8fa8fc9fe8eeefffcffff8dccffffdbfb9cc8a88ed9a98efff88cdca9",
  "8cc8e89fd9b9dffffffcc8aafff8a88cecf88eeaaaaceca8fffffffcecffcec9a88fc9faffeebabffeaf8c",
  "fdfffff8a88cc9bf8cf9bf8effffccdfbf8cc8bf8cc8ff8ffffffcc8bf8cfcffccccff9eeabfafc8bf8cd8",
  "bfcffffffccdfffeebffaeeeffaffffffcfcffffd9bf8g121/ceffefc9a98ffffeafddbfdfccfdcfefa88f",
  "ffffffc8a8cff8ac8fecf8affbbbbfefa88fffffffccefcfc8a88ffbfaafeefaffefaf8feefffffffffcd8",
  "a9fcc9f9feffa9fcdea9fcc8f9fccfa9fffffffcc8a9fcf8a9fdccfdfefaabfcf8adfcc8a9fdc8afffcfa9",
  "fcc9fffffffffdecaffcccffffdfb9fcd9aabcc9a9aeffaaaffffbbcc9a8ag12/ccda8effffffcedfceeeb",
  "baag12/cc9afecc9a8eccdfaafefbaecefbfacddfffffbbfbcd9a8fcc9a9feffa8fcdcaffcccecfccca8ff",
  "fffffdd9b9fff8f8fccff8fefbaafdd9b9ffc8a8fccceffcc8a8ffcffbfeeebafcefaffefeffffc8a8f"]

/-- Packed bitset 23 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask23 : Nat := sunMask% [
  "eeffeeg11/befefefeeafeaeeafebffffffeeaffaefafeaeeefeaffbffbeeafeaeeafeaeefffaeeafeaeeb",
  "feaeeeffaeeeffaeeeffffeafeaccceccfc9e9ffffff9cdce88cc8e88dd9f99ffffffcc8e88dfff99cccf8",
  "8eeaeaacfcecccccecfcc8ef8cc8e88fffffffeefaacecff8fffffffeaeaacc8a88ffffffeffa88cdca88c",
  "ccecccf8a88ffffffcccecccf8a88cccf88eeafaaffffffcc8a89cc8af8cc8b88eebfaaeeebaacecaf8ccc",
  "ffffc8b88ccceccff9f99effa88cdcaffcc8a88cfceccffffffcc8a88df9b99fccf89eeaaaacc8a88cc8a8",
  "9cf8ff8cc8b88cf9fa9ffffffcecaf8ccfffffc8a88cdfa8acd9a9affffffcdcafacd8a8fcd8a8affffffd",
  "d9b9bdf9fffcdcf8aefaaabefaaaacd8a8acd8bfacd8a8bcd9faaefebaacfcafacdcfffffaaafccfa88ccf",
  "a98effa88cdfa8ffcfa88ccfa88ffffffccfa98cffaf8ccff88eefaaaccff88ccfa88ccfefcccfa88ccffb",
  "8eefbaacefefcccfffffdfb99cd8af8cd9af8effffbcdcaf8efaafacd8af8g12/cffaffcdcff8efeefecd8",
  "af8cd8af8ff8af8efaffacdfff8efebfacfcaf8cdfffffffaf8ecca8ag12/edca8aecca8aecca8affffffe",
  "cca8fefcf8afddffbfffbbbecca8aecca8aeccafaecceceecdfaaeefbaaeecafaeccffffddb9bec8a88fc9",
  "a98effa98efca9fec8a88fc8a88ffffffefaaaaff9b99ecff88feaaaafd9b99ffffffec8af8ec8af8eebfa",
  "aeeebaaeecaf8eccffffc8af8cc8b8ccf9b9feffb8ceffbaecc8b8ccc8b9cffffffccffcccf8bfccccfffe",
  "eabafcc8f8feeabaecf8bfccc8b8ccc9fafeeebaececbfcfffffffc8bfcg120/cc9ec8fd9fd9ffffd9cdfe",
  "c9cc9fc8cc9ecfffffffcc9ec8ffffffccdfc8eebeeacc9ec8cc9ec8ccfef9cc9ec8ccffe8fffffbcfdef8",
  "ccg10/cf8a88cf9a98effa88cfcecccf8a88ff8a88g14/8a88cfff88ffaaaadf9b99ffffffcf8af8cf8a88",
  "cf9fa8efebfacfcbf8cfcfffff8a88cfcefccfdedfeffecccfcecccfcecccffeccffffffcfcecccfcecfcf",
  "cfccefefeecfcecccfcecccfcefccfcedfcfdfecefefeecfcefccfcfffffeefeg120/ec8a8fec9a98effa8",
  "fefeaaaec8a88ecfa88g18/eccf88eeefeeec8a88ecfa88eccffcec8f8fec9fa9eeebfaffdbf9fddffffc8",
  "b88dddfddffffffefffccffffffcccfcccccfccffffffefefeecfcfcdfccfcceeffefcccfcccccfcccccff",
  "cccffcdffffffeeefeececffdfffffffcffdcccca88ccda99effa88cdca88ccca88ccca88ffffffccfeccd",
  "fdb99cccf88fffbbbccca88fcca88cccff8dddb99ccdfa8eeefaacefaf8cccfffffffffeefaaaeebabafff",
  "bbbefefaaeeeeeeeffabaffffffeefaaaefaaafeeeffeeeeeeeeeaaafeeaaabeeaafaeeabaaeebfbafffff",
  "feeeafaeeeffffeaaaacc8affccdefffffaffcdceffcc8affcc8affffffffcc8affcf8affccg10/cc8affc",
  "c8affcc8affcc8affcc9fffeeebffcecaffcccffffcceffcefa88cefa9feffa98cffa88cefa88cefa9ffff",
  "fffcefa88cffa8fcfff89ffffffcfff88cefa89cefaf8fefa88cfffa8eefbfacefaf8cefffffefa88efaaf",
  "bcffa98effa98cfea98cfeefccfeedcffffffcfeedcffaa98ffef98efaabacfaf9fcfaa98cfaaf8cfaa98d",
  "fbfb9efebbacfeaf8cfefffffaa98cc8fa8cc9fb8efffa8cdcfafcc8fa8cccfecffffffdddfffdf9fb9ccc",
  "fa8eeafaacc8fa8cc8fa8cc8fffcc8fa8fc9fa8eeefffcffff8cccffffd9fb9cc8a88cc9a98efff88cdca9",
  "8cc8a89dd9b99ffffffcc8a8fff8a88cccf88eeaaaacc8a8fffffffcccffccc8a88fc9faffeebabffcaf8c",
  "fcfffff8a88cc8bf8cf9bf8effffccdfbf8cc8bf8cc8ff8ffffffcc8bf8cfcffccccff9eeabfafc8bf8cc8",
  "bf8ffffffcccfffeebffaeeeffaffffffcfcffffc8bf8g121/ccefcfc9a98ffffaafddbf9fccfdcfcfa88f",
  "ffffffc8a88ff8a88fccf88ffbbbbfcfa88fffffffccefcfc8a88ffbfaafeebaffefaf8feefffffffffcc8",
  "a9fcc9f9feffa9fcdca9fcc8f9fccfa9fffffffcc8a9fcf8a9fcccf9feeaabfcf8a9fcc8a9fcc8afffcfa9",
  "fcc9fffffffffcecaffcccffffdfb9fcc9a8bcc9a9aeffa8affffbbcc9a8ag12/cc9a8affffffccdfceeeb",
  "aaag12/cc9afacc9a8acc9faaeefbaacedbfaccdfffffbbfbcc8a8fcc9a9feffa8fcdcaffcccecfcc8a8ff",
  "fffffdd9b9fff8f8fccff8feeaaafdd9b9ffc8a8fccceffcc8a8ffc9fbfeeebafcefaffefeffffc8a8f"]

/-- Packed bitset 24 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask24 : Nat := sunMask% [
  "g26/afeg13/eeaffeffaffeg18/efafeefffffeefefffeeffeeeefffeeg16/effffffff9f9fffffffffdfd",
  "dffcf8eg13/ececcfffffdffffffffaffefffffffececfff9ffcg13/effaeg146/9f9fffffffdfdffffeaa",
  "aeg12/ec8efdff9ffdffffffffafaeffffffcdcaafffffffefeffeff9ffdffffffeecbfffffffffdfa9eff",
  "ffffdf9fffffffffdfdfffff9aag15/bfbbg14/bbabffffffcd8a8acddfffefeeefcfbfaaefffeadfdg26/",
  "dg10/dffffaaag16/98g15/bbafffffffffa88fffffffffeeeg10/bbg15/b9dg18/dddfffffbbg23/bg29/",
  "bfbffffffdg10/bdfdbg39/efag16/eeafefeffafffffffffbbbffffffeeeaaaeffffbffffffeeffaaeeff",
  "eafeeeg11/bbg21/dfdffffeceg12/efbeaaffbg11/bbaag12/effefefffffffebfaafffffffefafffffff",
  "ffddffeg26/afaeg18/efabg10/efeg10/bfffffbfeg12/efffeeefebg13/eg128/9ffdffffffdffffdfc9",
  "ffag32/bffbfffffffddfffcdfef9fefefeeefffaffffffcfdg41/efeg21/eeg10/bg15/efbeffefefeg29",
  "/ag27/ceceg14/cecg31/dffffdefefffdfdffcefffeeefceg13/eg128/bg16/efbaeg32/efeeffffffeef",
  "bfaeffffeffffffeebfabfffffffffbg11/bg28/dfcg13/efffeeeffffdg18/ccdfccfffffffeg10/eeffe",
  "edeg22/dfdffdffffffdddffdfddbfbg33/bfbfffffffceaefcffff8ffffffefffeafffffbcffag60/bfef",
  "eg11/efefffffffefafafffffffefefefefffbfffffffefebg12/eg163/eefffbeffeg20/eefafbfffffef",
  "ffeffeffffeeefffaeffag11/afeg126/dffffdffffffdg34/dg18/ddfffddg16/dffffffdg25/dfdfffff",
  "ffdddfddfefeg14/efcfefffcffcffffffffefeeg12/cfdffceefeeffeffeffeffffffeg11/decffffffff",
  "fdg18/bg16/dffbffdg12/bfbffffffdddbg25/bg13/ddbg130/dg17/eg23/9ag10/bbg15/ddefffeeg10/",
  "efffffefag20/dfbg16/ccg15/ec8effffaag10/abfffffffffc8afffd9ffffefefffe9fffffffffdfcg10",
  "/dg10/dfff9g16/aag16/e8g15/bbaag12/cfdafeeffeefcfdfafffffaefffbg11/bg10/bfbg15/efeg21/",
  "ag13/eg26/eg11/eg16/"]

/-- Packed bitset 25 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask25 : Nat := sunMask% [
  "g26/ag15/eeeffeffeg21/effffefffffeffffffeefffeeefffeg17/eg10/bg12/dffffbg24/dg29/eg13/",
  "efffeg148/9g16/bbg13/efag27/effag28/ebg11/abg132/dg10/dffffbfbg16/9ag27/afag68/bg24/bg",
  "29/bfbffffffdg14/bg39/eg18/efffffeffbg18/eefafaeffffbffffffeefffaeefffefeeg12/bg30/dg1",
  "5/bfbag33/efefffffffebfbafffffffefag40/eg23/eg32/eg17/effeg14/eg143/dfcbffbg48/eg11/ee",
  "fffaffffffeg43/eg23/eeg26/efbeg36/bg27/eg17/efdg31/dffffdffffffdffffdeffffeefeeg13/eg1",
  "92/eefbfaeffffefffffffeffbbg21/bg44/eg53/eg41/dffffdfffbfbg48/cffff8ffffffeffffeffffff",
  "effag60/bg25/eg21/bfffffffeg180/efffbfffeg20/eefafbfffffeg11/eeefffeeffeg11/efeg131/dg",
  "41/dg213/bg19/bg27/bg215/ag45/efffffefag39/ceg16/eafffffeag21/efag15/ebg11/eg10/dg14/d",
  "g35/dg31/cffefeg62/eg23/eg40/eg11/eg16/"]

/-- Packed bitset 26 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask26 : Nat := sunMask% [
  "g26/ag15/efefffffag21/efbg21/eeg30/bfbfffffffffdffdffcffeg14/cfdefffffdffffffffaffefff",
  "ffffefeffffdffdg13/effbeg158/dffffebffeg12/ef9ffffffffdffffffffbffeffffffeg19/9ffdffff",
  "ffeedg10/dg12/bfffffffffdfdfffff9ag34/bbbfffffffefbabaeg11/cffffaeffffedfdg42/ag18/98g",
  "15/bfafffffffffabag40/bdg20/dfffffbg24/bg29/bfbg17/bg45/ag35/bffffffffeffag14/efffffee",
  "ffffffeg42/efeg12/efbfbaffbg14/eg12/effefeg19/eg42/ag23/abg10/eg18/bfeg12/effffeg146/b",
  "g14/dfc9ffag48/eg11/effffaffffffefdg66/eg10/bg15/effeg286/bg53/effeffffffeefbfeeffffef",
  "fffffeffffbg21/bg44/effffefffffdg18/eefffeg24/deg34/dfdffdffdbfbg33/bfbg12/effff8fffff",
  "feffffafffffbcg93/bg17/bg187/effffbfffeg20/eefefbfffffeffffffeffffeeefffaeg14/bg140/dg",
  "76/dffffffdg35/ddffddfefeg14/efcg17/effeg12/efdffeg13/effffffeg11/dg30/bg16/dffbffdg12",
  "/bfbfffffffffbg25/bg13/dg150/eg23/deg28/deg15/efffffeg24/bg16/ccg17/8fffffaag10/ag10/e",
  "feffffdg11/9g11/cg25/bg16/ag18/dg31/efdaffffffffcfffbfffffbg16/bg10/bfbg15/eg23/eg52/e",
  "g16/"]

/-- Packed bitset 27 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask27 : Nat := sunMask% [
  "g26/ag15/eeaffeffeg21/efeffeg17/eeefffeg17/eg10/bg12/dffffbeg13/eeffefffffdffffffffaff",
  "efffffffeeffffffffdg13/efffeg165/ebg13/efbg17/bfbfffffffeg19/bg12/bg11/a9g148/abg17/98",
  "g17/ag11/ag39/b9dg51/bg29/bfbffffffdg14/bg39/efag16/efbfffeffbg18/eefffaeffffbffffffef",
  "ffbaeefffeffeg12/bbg28/edeg12/efbfbag14/bbbag26/bfbafffffffefag40/effeg20/eg11/eg20/eg",
  "12/effffeefeg14/eg138/dffffdfcbffag32/bffbg12/cdfff9ffffffeffffaffffffeg43/eg23/eeg10/",
  "bg15/effeg36/bg27/eedeg14/eg33/dffffdffffffdg11/efeeg13/eg145/eg36/efffffffffeeffffeg1",
  "3/bg12/bg11/bg44/eg29/eg65/dffffdfffbfbg33/bfbffffffffefffcffff8ffffffeffffeffffffeffa",
  "g60/bg47/bg192/bg29/bfffffeg12/effffefffbg11/efeg173/dg213/bg19/bg69/bg173/ag11/bg15/d",
  "feg15/efffffefag39/ceg15/eeafffffeag10/abfffffffffeeg17/bg11/eg10/dg31/eg18/dg31/cffef",
  "effffffdg55/eg23/eg52/eg16/"]

/-- Packed bitset 28 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask28 : Nat := sunMask% [
  "g26/afffefffefffffffefefffffag23/bg15/efffefeeffffeeg24/bfbffffffffddfffffce9efdbffdff",
  "ffffff8e8cfffffffedf8cffaefefffffffddfdfffdffdg13/effaeg150/effafffffffffebafecffffdff",
  "ffffef9efffffffdfcdfffffbffeffffffdddbg14/cf9ffdffffffeedg23/bfffffffffdfdfffef9affddb",
  "bdfffffffffbffbfffffffddfdaffbaffffffffdd9bdbefbfffffffffcffffaefffeedfdg42/afffffeeag",
  "10/d8g10/d9fffbfag10/d9fffefeg35/9g20/dfffffbbffffbbg17/bg29/bfbg11/bfffffbg17/bg19/df",
  "fdfedfadg16/eeg16/bg11/bdg13/efffefeeffeffeg31/effffffffeffedefffefcffffffefbeaaff9fff",
  "ffffcafffefeg12/efbafag18/eeg24/bffffffbffffffffefafbfefabbeg14/abg10/abbg10/bbffffbfe",
  "g12/efffaeg146/bfffffffffddfffdec9ffaccfeg21/cfff8fffefeffffffdddfffeg11/effff8fffffff",
  "fdg27/effeg16/bbag23/efffbeg14/efbag20/eg15/bg272/efaeag19/effaeg15/bfbeg15/ebeefffag1",
  "7/bg12/eg12/ddfdecdfffcffffffefffeefffffdfddfdg13/dddfddg24/dg32/bffdddfddfddb9bddffdg",
  "15/dff9ffff88fffbbbg10/b9effff8ffffffefffaaffffbbceg40/efeeg35/eg10/bfbfffbbffffffffef",
  "bfbg43/ddffffecaffffdbfffffffffcfeg10/cg16/ddbg15/cg11/ceg11/dg16/effag14/effabfffffff",
  "effffbfffaffffffabg16/bbfffefeffffffeffffaeefffaeg15/bbg128/bfbfefffffdg11/cceffcg19/c",
  "fff8ffffbbffffffdfbfb9ffbg11/bff8feffffcg29/efffffddfffdeccffffdg10/cfcfefffffffffdfff",
  "ffeffeg12/efdffeg13/eg18/dffdg27/bffddfffbffffffffdg11/dffbfffffbffffffdfdbg19/bfffffb",
  "g13/ddffbg146/effffffbdg15/9affffdfcfffbbg16/deg15/effbffeg24/bfbffffbfffffffffc8f9ffc",
  "fag10/8effff8afffcffdfffag17/dg11/9g10/edg10/dffbg11/bg13/efdabg13/cffeceg10/ceg18/efd",
  "affffffffcfffaaffffbg18/bg18/dddfffecdfdfecffcg15/dffffcffcg43/ceg16/"]

/-- Packed bitset 29 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask29 : Nat := sunMask% [
  "g26/efffefffefffffffefeg49/efeeffffeeg35/ddfffffcffefffffdffffffffcfccfffffffedfccffeg",
  "10/ddfdg20/effeg169/cffffdffffffffdg10/cdffffffffeffffffdddg15/cfdfffffffffeedg33/dfdf",
  "ffffdeffdfffdg21/dffefffeffffffffdddfdg25/dfdg42/efffffffeg10/dcg17/eg10/ddg62/dg118/d",
  "ffdg23/eg47/efeeffeg34/eg11/eg14/efffeg11/cffffeg38/eeg46/effffeg60/efffeg157/ddfffdfe",
  "dffeceg23/efffefffefeffffffdddg15/effffcffffffffdg27/eg21/eg23/effffeg38/eg288/effeeg1",
  "9/effeeg34/eg37/eg12/ddffeg12/efffeefffffdg18/dddfddg24/dg75/eeg30/efffeefffffffeg43/e",
  "g35/eg26/eg119/eg11/eeg28/effeg14/effeffffffffeg15/eg37/eefffeg156/dg40/dg12/dffffdg17",
  "/dffffffdg35/ddfffffcg16/cg22/eg31/eg52/dg13/dg11/dg58/ddg157/dg23/eg86/ccffffeg12/cg1",
  "3/dg33/dg10/edg42/eg14/cfffceg10/ceg30/cfffeg43/dddffffcdfffeeffcg20/cffeg44/eg16/"]

/-- Packed bitset 30 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask30 : Nat := sunMask% [
  "g26/afffefffefffffffefeg29/bg19/efeeffffeg37/dfffffcffeffbffdffffffffcfceg14/aefefffff",
  "fffdfdfffdffdg13/effag164/ebffecffffdffffffff9ffffffffdffffffffbffeffffffdddg15/ef9ffd",
  "ffffffeedg23/bfffffffffdfdfffff9affdffbdg27/baffffffffdd9bdbeg11/cffffaefffeedfdg42/af",
  "ffffffbg10/d8g15/bfag10/d9g62/dfffffbfffffbg50/bg11/bfffffbg37/dffdffdfag18/eg28/bdg17",
  "/efeeffeg46/efefffefcffffffefbfaag15/efeg12/effefeg19/eg46/effbbeg15/bg29/bfeg12/efffe",
  "eg146/bfffffffffddfffdfc9ffacefeg39/ddfffeg11/effff8ffffffffdg47/bbag27/bg15/efbag20/e",
  "g15/bg272/efaeag39/bffeg15/ebfffffbg43/ddffecffffcffffffeffffefffffdg18/dddfddg24/dg37",
  "/dfffffdbfbg33/bbbg10/b9effffaffffffefffaaffffbbeg93/bg17/bg50/eag47/bg15/eg11/eeg46/e",
  "ffabfffffffeffffbfffeg24/bbfffffeffffffeffffaeefffag16/bg129/bfbfffffffdg45/bbffffffdf",
  "bfb9ffbg14/9ffffffdg35/ddfffdfccg15/cfcfeg15/effeg14/dffeg13/eg18/dffdg27/bffdffffbfff",
  "fffffdg20/bfffffffffbg25/bg13/ddg149/efffffffdg16/eg28/deg15/eg30/bg16/ccg17/8ffffffeg",
  "10/bg17/dg11/9g10/edg25/bg16/ag14/cfffceg30/efdaffffffffcfffafffffbg38/dfffffcfffffeff",
  "cg68/eg16/"]

/-- Packed bitset 31 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask31 : Nat := sunMask% [
  "g30/eg11/eg19/bfffffafffffbg21/eeefffeeefffeeg29/ddffdffffffffbff9ffffffff8f9afffff9fe",
  "cfdcfeaffafffffffddfdg20/eefbg15/bfbbg132/efffbg13/cffffcffffffff9fbfdfffbffcdfbdeebfb",
  "effbfbedddg15/cf9fbdffffffcedfffddffffffffbg19/dfdfffffffffdffadg13/dfffffffdfdaffbaff",
  "efbbfedd9bdbg18/effffadfdg22/efeg23/b99g10/dcg10/99fffbbafefffffffbd9g16/b9fffffffefff",
  "eg10/b9g20/dff9ffffffffbffdg38/9g20/9fffffbg17/9g19/dffdg19/efff9fffff9g10/bbfeffbbfff",
  "dbg15/ddfbfeeffffefcfffecdg16/efebfeffeg26/efbfbafffbb9fcfff8fefefeg34/bbeefffaecg16/e",
  "fffbfeffbbg13/effffcffffffeffffcfffbffffffffeg33/bfefffbefffffdg11/dg138/ddffdbffffffc",
  "eg22/dcdfdaeefefeeefffedddfdg13/edfffafffffbcfdffaccg19/affeg19/bafbg23/affbefeffbbg22",
  "/bfffeffffaefffffefffffffbbfbg246/eefeg21/efbdag19/ccf9eefeffefffffffdfbg14/edfffbffff",
  "ffffdffbfdfffffddbfbg12/eg17/cfffdcffffffeffffedfffddfefffeeeg10/dddfddg24/dedg21/effa",
  "ffeffabg13/effffeg11/effffbbffffbefffbbbg11/bg12/efffbaffefbbeffffag18/effag37/bfffabf",
  "fffffffefefffeg22/efffbbfffffffeg15/bg30/eeg36/bfffffbg15/efffffeeeffffeeg21/eefbbffff",
  "ag14/effabfffffffeffffafffabg18/eg23/beefffag15/bbbfffffffffag13/bg10/ddg11/efffeg10/a",
  "abfffafbfffbbf9g14/bfbfffefbafffffcffffffffbbbbg18/dfdg33/dfdff9ffffbbffffbfdf9ffbg13/",
  "dfff9ffffffdffff9fffffffdbfb9ffffffefffbfffffbfddg13/bbfffffffcfcfffffffffdecfffeeebbe",
  "eeebbg26/eefffffeffecg17/effbffeg17/ceeff8ffffffffcff8dffffddfcff9effbfafeeffefffbg20/",
  "eeeffaffffffcfdffffddg142/ddffdfffffffefad9g10/ddfffadbffeg12/bg27/eeffffffffafeg17/ef",
  "fffefffffdfffdffffffffeg10/cfcfffffffffdfefdg31/dddg10/ecfffccdg15/effabfeffefffffffbg",
  "18/cfdfdeffffffdfffdeg30/cfffbfffffbfcffffbcfdfffffbbfbfffffffffeffffffffdddfffffffffc",
  "fffdg19/ddffdg32/dg10/cg17/"]

/-- Packed bitset 32 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask32 : Nat := sunMask% [
  "g30/eg11/eg31/bg21/eeg42/dg11/bg11/cfdefffffffedfdeffaffeffffffffdfdg20/eefbg17/bg133/",
  "eg17/cffffcffffffff9g10/ddfffffbffeffffffdddg15/efdfffffffffeedg33/dfdfffffffffdffbdg2",
  "1/dfdeffbaffffffffdddfdg19/effffadfdg49/99g10/dcg10/ddfffbbafffffffffbd9g25/eg14/b9g20",
  "/dffdffffffffbffdg59/9fffffbg17/9g19/dffdg23/bg16/bbfffffffffdbg18/bfeeffffffcg145/bff",
  "ffbg14/effffeg15/bg44/effffeg156/ddg10/ceg22/dcdffefffefeffffffdddg15/effffaffffffcfdg",
  "27/eg19/bag25/effbg38/aeg14/bg273/efbfag19/efffefffffefffffffffbg14/effffbg21/bfbg12/e",
  "g17/cffffcffffffeffffefffffdg18/dddfddg24/dg32/bg43/efffbbbg11/bg12/efffbaffefbbeg111/",
  "bg99/bg15/efffffeeeg36/ag14/effaffffffffeffffbg48/eefffag15/bbbg138/dg35/dffffdffffbbf",
  "fffffdfbffbg17/9ffffffdg27/bfffffffddg13/bbfffffffcg11/dfffffffffbeg31/eg52/dffffbffff",
  "ffffdffbffffffdfdffffffffbfffffffffbg25/bg13/ddg157/dg16/eg45/eeg63/cfcfffffffffdfffdg",
  "33/dg10/ecg25/bfeffeg26/cfffdeffffffdfffdeg30/cfffbfffffbg16/bfbg18/dddfffffffffefffdg",
  "19/ddffdg43/cg17/"]

/-- Packed bitset 33 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask33 : Nat := sunMask% [
  "g30/eg11/eg54/effffeeg36/dg23/cffefffffffedffeffeffefffffffddg22/eeg171/cffffcffffffff",
  "dg10/cdffdfffffeffffffdddg17/dfffffffffeedg33/dfdfffffffffdg25/dffefffeffffffffdddfdg2",
  "5/dfdg50/dg10/dcg17/eg10/ddg25/eg15/dg20/dg74/dg23/dg42/efffdg27/dg16/dfffffeg37/eg26/",
  "effffeg15/efeg36/eeg46/effffeg65/eg156/ddg10/ceg23/efffefffefeffffffdddg15/effffefffff",
  "fcfdg27/eg46/efffeg37/eeg288/effdeg19/cdffeg30/edg12/dg10/dg16/eg17/cffffcffffffeffffe",
  "ffffddg18/dddfddg101/eg30/effffeffeg84/eg26/eg132/eg31/eg14/effeffffffffeffffffffeg45/",
  "efffeg156/dg40/dg12/dg18/dfffdffffffdg12/dg22/ddg22/cg22/eg31/eg52/deeffcffffffffcffcf",
  "ffffdffdffdfffffeg31/eeffeg13/ddg157/dg116/eg10/efcg46/ddg10/edg27/effeg26/cfffdeg11/e",
  "g30/cg47/dddfffffffffcfffdg20/dg35/dg28/"]

/-- Packed bitset 34 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask34 : Nat := sunMask% [
  "g42/eg55/eg41/dg23/dg11/cg17/dg23/eg153/eg17/cffffcffffffffdfffdfffffffdffdg14/dg15/dg",
  "11/efdg33/dg11/dg25/dg15/dfdfdg27/dg24/eg25/dg40/ddg17/dg23/dg95/dg23/dg42/efffdg27/dg",
  "17/dfffffffffeg26/efffffeg31/efffffdg53/eg18/efffffeg29/effffeg53/eg156/dg11/cg23/dfdf",
  "feg12/dfdg15/effffeffffffeffffeg71/eg335/eg20/cffeg30/eg13/dg11/dg15/eg17/cffffcffffff",
  "effffedfffdg19/dfdfddg26/dg27/effeg14/eg16/eg11/eg30/effffeffeffffffffeg222/efffffffeg",
  "27/effffffffeg14/effeffffffffeffffeg53/eg65/eg20/effffffffdg20/effefffffcg30/dfdg33/df",
  "dg15/dfdg51/eg11/dg35/dg71/eg23/cfeffcffffffffdfffdfffffdfcffdg41/eg14/dg255/effffffff",
  "fdg19/efdg59/dg27/effeg26/cfdfdeffffffdffffeg30/cg11/eg26/effffffffdfdfffffffffdg23/dg",
  "65/"]

/-- Packed bitset 35 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask35 : Nat := sunMask% [
  "g42/eg25/afffffbg22/eg42/dg23/dg10/edg17/dg22/eeg17/bg135/eg17/cffffcffffffffdg10/ddff",
  "dffffffffbffedddg15/eg11/eedg33/dg11/dffbg22/dffbg12/dddfdg27/dg22/efeg23/bf9g10/deg11",
  "/9fffffffefffffffbd9g17/9fffffffeg15/9g20/dffbg50/9g20/9fffffbg17/9g42/efffffffffdg13/",
  "effbffffdbg15/dfffffeffffefeg24/efffffeg28/bffafffbfffefff8g41/bfefffag18/efffffeffbg3",
  "5/bg49/efffffdg11/dg138/ddffdbffffffceg22/dcdffaffffffeefffefddfdg13/edfffaffffffeffff",
  "ag45/afbg23/effffffffbbg46/bbfbg271/efbfag19/cdffeg13/dfbg14/edfffbffffffffdffbfffffff",
  "ddbfbg12/eg17/cffffcffffffeffffeffffdffefffeg12/dddfddg25/edg21/effaffeffag14/effffeg2",
  "3/eg17/bg12/effffafffffbeffffag21/bg41/bg136/bg21/effffffeeg27/eg23/eg11/effffeg53/ag1",
  "7/bg138/dg35/dffffbg12/df9ffbg13/dfffbg11/bfffffffdg10/eg11/ddg13/bffffffffcg11/deg10/",
  "eefbg27/eg28/effbg20/cefff8ffffffffdffaffffffdfdff9fffffffefffeg25/eeffag13/dg251/eg14",
  "/dg19/efdg47/dg10/ecg27/effeg26/cfdfdeffffffdffffeg30/cg11/eg14/bfbfffffffffeffffffffd",
  "ddfffffffffeg23/dg47/eg17/"]

/-- Packed bitset 36 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask36 : Nat := sunMask% [
  "g30/effffbffffffeeaffeffaffaeffffefffffbffaffeefaffaeeg11/efffaeeeffafffffbg32/dffdfff",
  "fffff9fddfffffffecfdeffffddfedfdcfeaebeffdedffecedffffffdg13/eefbg15/bfbg136/affffdbff",
  "ffffffcfdfdcffffffdc9fbfffbfd9ffffffeebabafd9a9ccddaffeffff8ffffffff9fb9ffffffcedafcff",
  "fffffdfb9bffffffefbabbffffffdddbffffffffddfadg19/efdfdeffbabfffffffcddedeg12/cd9ffaeff",
  "bfadfdg22/efefbfffafffffbg11/bd9fffffffeffdcfffaf8ffffddfefbbaffffbefefa98fefefcg13/ef",
  "ffefefffcfffffffffb99ffffffffbbfbffffffffdff9ffffffff9bf9g15/bg15/ddffdffdffdfffbf9fff",
  "ffffdfffffffbfbffdbg13/9g21/bfbg19/effbffffffafffffffffbbbeffefeeeeafafefefeffffffeeff",
  "baeefbfeffeffefffffffffbg128/efbfbfeffbbffffbffffffffcfabfcg14/abfcffffffefefffcfafbg1",
  "0/bfcg12/efeffecfebfcffffffffbffdg128/bffbffffffdfffdbffffffccdedg19/ccdfdeffbffbcddfd",
  "efc9edeecfefbffffffecfffaffffffcfdffag18/efbeffeg20/efbg15/efeeffffeffbffeffbfffffffff",
  "effeg19/aeg13/bffbg12/effefffffffdg18/cffffeffeedfcfffdcffefffcfcffdcffefdeffefcffffff",
  "dfdg11/cefdg138/eeg23/efag20/eeffffefefffefaabfeefbbfeg11/eebg12/bg10/bbbg13/eg17/cfdf",
  "fcffffffeffffeffffddfcffdcg12/ccdfdcecfffcg18/dedffdfffffffdffddffffffeffafbfffbffdfdf",
  "f9ffffffcffbf8g18/cffffcfffbfbffffffffeaf8effff8ffffffcffff8efeffacffaf8g21/bbbfffbbg1",
  "6/bg12/bbfffbg17/bffffffbbfffbfbg10/bbfffffffffbfbg11/bffffffeefefffffag16/bbg10/bffff",
  "faaffeeg10/efbafffefag14/eebfffeeeg27/eeg10/dfffddffffffceg10/ceffd8ffffffcfffddg10/dd",
  "ceffd9eefffcg12/eefffacffff8g10/d9g128/bfbbffffffdddg10/ddffdffffffdddfffffffffdffffdf",
  "ffffffddfbfdd9ff9g13/ddffdffffffdffff9g18/efbfbbffffbfdddbd9fffffffd9bddffffffcccfffff",
  "aad8fedfddeeeabacfca9fffffffeefffcg13/eebfbffeaf8ffffffff9b99ffffffeg23/cc8ff8ffffffff",
  "8ff8ffeffcccdffdeefbfafd8ffccd8bfcg12/eebffaeeeffbg13/dfffbg139/ddffdg10/ddfffffffccfd",
  "dffeedcfffffefffffffffedcfffffffcfefdg13/eeffffffefcg19/ebfbfeffabfdffbdfffffffdffbdff",
  "fffffcc8f9fffbbdfdfffdfffbbbfcfdedfcc8a9g13/de9fffffffffdfcg10/dff9ffffffffefabfeffabf",
  "fffffbg18/cdffdeffffffceffdeeeg16/eefaffffffffcdffbfffffbfcefbfeffffffffbbfbffffffeebf",
  "bfffffbg13/eeeg11/bfffffafffeeffffefbfbfffbfbfffafbg25/eeg16/"]

/-- Packed bitset 37 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask37 : Nat := sunMask% [
  "g30/eg13/afffffafffeg17/efafffeg12/effffeeg45/dffffffffbg11/cffefffffffedffcg13/ecffff",
  "ffffdg13/effbg17/bg151/eg41/cdg44/9g132/bg34/dcg10/ddg16/d8g23/eg16/bg21/dg11/bbfbg15/",
  "bg29/bfbg17/bffdbg60/bffffffag18/eeeffag12/eeffbaeefffeffeg167/affeg14/abg29/bfeg12/ef",
  "fffeefebg142/bfffffffffdg11/eeg22/dcfffeg13/cdffffdfffbffffffeefffaffffffcfdg48/eg17/e",
  "feeffffeg18/effeg19/ag68/eeg31/cffffffdfdg11/ceg165/efag20/eeg16/eeffffeg11/eebg12/bg4",
  "4/effffeg11/eg11/eg12/effffeg53/bffffffdffffdfffffffffbfbg18/cffffcg14/eff8effff8fffff",
  "feffffefffffacffag47/bg12/bffffbg29/bg12/bg10/bg164/eg23/eg22/bg18/effffag211/dfffdg14",
  "/dffdg176/bffbffffffff9ffbffffffdfdg15/dd9g20/bfffffbg189/eg27/dfeg15/efffffffeg22/bg2",
  "4/bg10/8fffffbbg21/cag17/9g11/cg62/effffffcfffdeg30/cg37/bfbg20/eeg17/affffeg47/eg16/"]

/-- Packed bitset 38 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask38 : Nat := sunMask% [
  "g30/eg11/efafffffag21/efag21/eeg42/dffdffffffffbffdffffffffcfdefffffdfedfdcffaffefffff",
  "ffecfdg20/effbg17/bg151/cffffcffffffff9fffffbffdffffffffbffeffffffcddg17/9ffdffffffeed",
  "g10/dg10/efbfffffffffdfdfffffffffdffadg21/dfdeffbabfffffffcddedeg12/cffffaeffffadfdg48",
  "/bfbg10/dcg10/ddfffbbafffffffefad8g25/eg14/9dg20/dg11/bg50/bg17/bg64/bg16/bbfffffffefe",
  "ag18/bfeeffffffeg168/bfeg15/bg29/bfeg12/effffeg146/bfffffffffdg11/cefeg20/dcfffeg13/cd",
  "effedfefbffffffeffffaffffffcfdg48/eg17/efffffffeffbg15/effeg19/aeg288/efag21/effffffef",
  "ffffffffeefbffeg11/eg26/bg32/cffffcffffffeffffefffffdfcffdcg12/ccdfdcg24/deg22/eg11/df",
  "dffdffffffdffbf9g18/dffffcfffbfbg11/9effff8ffffffeffffafffffbcg27/bg35/bg34/bg12/bg175",
  "/eg11/effffbg24/eefffbfffffeg12/eefffag146/bfbfffffffdfdg14/dg18/dffffdg12/dfbff9g14/d",
  "ffdffffffdg23/eg11/ddffdg11/dfffffffcfcg11/dfdfffeffeg12/effffeg13/effffffeg11/dfdg31/",
  "dffffbffffffffdffbffffffdfdg18/bg25/bg13/dg158/dg15/eeg27/dfeg15/eg64/cfcfffffffffdg17",
  "/ccceg16/dfffffffffdfcg10/dg14/bg31/dfffdeffffffdfffdeg18/effaffffffffcfffbfffffbg16/b",
  "g33/eg23/eg47/eg16/"]

/-- Packed bitset 39 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask39 : Nat := sunMask% [
  "g54/eg13/afffefag21/eeg42/dg11/9g11/dfdffffffffedg16/ecfdg20/eefbg15/bfbg151/cffffcfff",
  "fffdfffbg24/ecdg20/bdffffffcg15/bg19/dfdfffffffffdg25/dg15/dddfdg24/bdfdg22/efefbfffag",
  "19/9g10/dcfffafefffffdg10/befefad8g19/efffefefffeg10/bg10/bfbffffffffdff9g27/bg22/dg26",
  "/bg17/9g23/bg22/bffffffeg12/effffeefeafag13/effbaeefffeffeffeg138/efffffeffbbg13/effff",
  "eg15/bfeg12/efffbg34/bfdg11/dg131/bffffffdfffdbffffffcefeg20/ccdffeffffffeffffefc9fdg1",
  "3/ecfffaffffffcfdffag24/eg22/bg17/eeffffeffffffffbg32/aeg13/bffbg271/efeg20/eeg16/eefb",
  "g14/eeg13/bg12/bg13/eg17/cfdffcffffffeffffeffffdffefffeg12/ccdfdcg24/dedffdg18/effafbf",
  "ffbffdffffdffffffcffff8g18/cffffcg14/eef8g12/cffff8fffffbcffaf8g21/bg36/bffffbg42/bg10",
  "/bg68/eeg12/bffffeg16/eefffffeeg27/eg11/dfffddffffffcg11/eg11/dffffdg12/cfffddg18/efff",
  "fadffffdg10/d9g138/dg13/dg21/dg15/bfdd9ffbg13/ddfffffffffdffffbg23/bffffbfddffdfffffff",
  "ff9fffffffffdfdffffffbdfffdg12/bbg30/bfffbg20/eg23/cedff8ffffffffdff8ffffffcfdffdg11/e",
  "efebfeg18/eeeffbg265/eg14/dg19/efdfffffffdg20/ccedg15/dg11/cg13/dg10/effeffabffffffbg1",
  "8/effffeffffffcffffeg30/cfffbfffffbfcffbfeffffffffbffbg120/"]

/-- Packed bitset 40 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask40 : Nat := sunMask% [
  "g50/effeeffffeffffffffeffeg23/eefeffeg38/dg11/dg10/edfdfffffdffeffdg38/eeg171/cffffcff",
  "fffffeg23/dfffcg11/dg11/dffffffcg146/eg33/effdffffffeffffddg11/eg11/dg19/eg36/dg46/ddg",
  "94/efffffffffeg12/effffeg24/eefffeffeg393/dg11/cedeg20/ccdffeffffffcddg21/eefffeffffff",
  "cfdg68/eeffffeg41/eeg263/eg24/efeg20/eeg10/efeg21/eeg58/cfdffcg16/dffcfffcg19/dfffdg18",
  "/dedg21/effeffffffffdffffdffffffcffffcg18/cffffcg23/dffffffcffffceffffecffeg276/ddffff",
  "ffcg15/ddffffffdfffdg11/ddg24/effffeg17/dg139/dg12/dg11/dg22/ddg23/dfffffffffdg167/ced",
  "ffeffffffffdfffffefffeeg11/ddffeg18/eefffeefeg304/edg21/eg25/dg11/cg24/eg44/ceffdeg30/",
  "cg11/deg136/"]

/-- Packed bitset 41 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask41 : Nat := sunMask% [
  "6effd46e46f4eeceff6e6eddg14/cedceeffdeeefedcff46f46ff6d46f67d4eeeedcffffff7e6fd4fe6ff6",
  "efcedc6ef6d4fefedf7f57df6c4fdf4e6fff4c5fff6c5fffffffff4e5fdf7f5fdf4e5fdf4cffdffc4fff4c",
  "ffdf4c4fdfcccfdfffffffcecfdf4c4fffef6fff4e5fdf4d5fdf7f7fff4c4fd44ff6f44f46ffccefdfffff",
  "ff5f5fdc7f7ef64e5fd6fcf6d4dccefc4cf6f45d47d4dfdfddffffffff46d46e6ff64d46d4cededc4f46df",
  "5f57d54c4ff4ffcffc4c4fff4c4ff5ffffff4f5ff45f4ff44e5fff4cfff4fccffd4cfff4fc4ff4cccfffff",
  "ffff5f5ff54dfff46f6fffce5ff44cffff5d5ff55d5fd5dfdffd5d57ff5d7fdfffffff5f5ff57f77f7g12/",
  "5d57f55df7df7f77f7dddfddffffff5f57d55ddff55d57d55f57d55f57dfffffff4e4fd44e46f44e46ff4e",
  "5effffffff4e5fd4deeedc4e5fd66ef6d45e66f44ef6d44e4fd4cecedcffffff4e46d45f5ff54f66d4cede",
  "dc4e46df5f77d54cffd4ffffff4c4eff4f4ed5ffffff4e5fd45e6fd64e5fd64df6d45e46ff4cf6df4c4ff4",
  "cccedcffffffce67f46c4ff4cdeedccededcfcf6df5d57f57d5fddff77ff6cf7ff6c6fd5ffffff6e5fd47e",
  "46dc6e5fdf6dffd4ffffff7cfed46c47d4eccefcffffff6f66f6fccffc6df6d46fdfd46c46dffd57d5fcff",
  "d4fef6f6fcf6g15/effd4fef6d6fefff6fcf6d4fefff4fcf6f4fcf7d4fcffdcfffffffef6d4fcfff4fdfed",
  "dfef6f6fcfedffffff7g240/4e4fd66f56fe4c66ff4c6fd7ffffff4e5fdffecede4e5fd6ffffffdccefe6e",
  "f6f64c47d6cccedeffffff6e46d64c4ff6cdcffe6f76f66cc6df5d57d77e7ffeffffff7e77ff7e7effffff",
  "fffe7ffe7e76fe7f7ffe7ef6fe7e76fe7ef6fefe77fefefefeffffff7ef7fe7e7ffe7f76fefff6fe7e76ff",
  "7f77ff4c4ff46e66f64c46ff6efef7g12/5e46f45efff6ccffdcfcf6f44cf6d4ccc7ffccfedcffffff4fc6",
  "d44c4ff45d57d54ed6d44cc6df7f77g122/6cffdcffffff5d5fff4c4eddffffff4e5fdc5e56dc4effdf4cf",
  "6de5c47fc6df6dcfe6ffeeccefcffffffce46dc4cfffcffffffcedefc4dc7df5d57dfccdfdcffffffee76g",
  "14/cf5fd4ff56dc4f5fd64cf6df5c76f45ef6d5ffffffccdedcffffff4ef6d47f7ff64d56d54e57f4ccded",
  "f5dd7d74fcff44f46f44f46ff4f4efdffffff4ffff45f46f44f5ff64ff6f5ffffff5ff7f4ffffffffeefcf",
  "fffff5f57f55f5ff5df57f54f56f45f47ff5ff7f5ddfffd5ff7f5g24/5ff7f5fffff77ff7f75df7f55df7f",
  "55df7f5ddfffdffffffdffffd5dfff55df7f55ff7f55df7ff5df7g122/4f4fd44f66f4ff46ff4f4fd5ffff",
  "ff4f5ff45f46d44f5fd66ffff45f46f44ff6d4ff47d4cfcedcffffffcf46d4ffffff4f47d45f57d5ffffff",
  "5f57d5g120/7dffd7dfdfffdddfff5d5fd7ffffff5f5fd77f5fd7df5fdfffffff5f5ff75dffd75d5ff7ddd",
  "fdfffffff5f5fd75d5ff7ffffff5f5ff75f5fff5d5ff75f5fd75f5ff75d7fff5ddfdfffffff5f5fd77f77f",
  "7df5fd75df7d75d57f75df7dfdd57d7g12/7fd7d7fddfff5d77d75f57d75d57dfdfdfdf4efff44ef6fc4e4",
  "6ffcecefdffffff4f5ff45e46f45e5ff64ef6ff5e46f54efef44e5ff4cecefcffffff4e56fcffffff4f46f",
  "45f57f54e4eff5f57fdffffffce47f4ddffffeeeeffffffff6e5fd45f46d46e5fdf4cf6d45df6f4dcffd4f",
  "fffffcccedcffffffdfdfdd4cfff4ffffff4e56d44c66df5d57d5g120/6d4fdfff46ff6c46ff6c4fdfffff",
  "ff6f5fff7e66df6e5fdf7df7df7cf6fffdffdf6c47dfeccedfffffff6e46df6d4fffffffff6ed6df6c46df",
  "7d57df4cdfd44e5ef44c5fff4c5ef5ffffff4e5fd47e5ed64e5fd64dfed45c5ef44cfed44cffd4ccdedcff",
  "ffff4e5edc4c5fffdddfdc4e5ed44d5edf7d5ff74c4fd46e66ffdddfffcdceddffffffcedfdc7f47d44f5f",
  "d64cf6d45ef6f44cf6d44c47d4eccedcffffff4ff6d4ffffff4d66d44e76dc4c66df5d57d5"]

/-- Packed bitset 42 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask42 : Nat := sunMask% [
  "6effd46e46f4eeceff6e6ed5g14/cedceeffdeeefedc7f46f46ff6d46f67d4eeeedcffffff7e6fd4fe6ff6",
  "efcedc6ef6d4fefedf7f57df4c4fdf4e6fff4c5fff4c5fffffffff4e5fdf5f5fdf4e5fdf4cffdffc4fff4c",
  "ffdf4c4fdfcccfdfffffffcecfdf4c4fff6f6fff4e5fdf4d5fdf7f7fff4c4fd44ff6f44d46ffccefdfffff",
  "ff5f5fd47f76f64e5fd6fcf6d4dccefc4cf6f45d47d4dfdfddffffffff46d46e6ff64d46d4cededc4f46df",
  "5f57d54c4ff4ffcffc4c4fff4c4ff5ffffff4f5ff45f4ff44e5fff4cfff4fccffd4cfff4fc4ff4cccfffff",
  "ffff5f5ff54dfff46f6fff4e5ff44cffff5d5ff55d5fd5dfdffd5d57ff5d7fdfffffff5f5ff57f77f7g12/",
  "5d57f55df7df7f77f7dddfddffffff5f57d55d5ff55d57d55f57d55f57dfffffff4e4fd44e46f44e46ff4e",
  "5effffffff4e5fd4deeedc4e5fd64ef6d45e66f44ef6d44e4fd4cecedcffffff4e46d45f5ff54f66d4cede",
  "dc4e46df5f77d54cffd4ffffff4c46ff4f4ed5ffffff4e5fd45e6fd64e5fd64df6d45c46ff4cf6df4c4ff4",
  "cccedcffffff4e67f44c4ff4cdeedccededcfcf6df5d57f57d5fd5ff77ff6cf7ff6c6fd5ffffff6e5fd47e",
  "46d46e5fdf6dffd4ffffff7cf6d46c47d4eccefcffffff6f66f6fccffc6df6d46f5fd46c46dffd57d5fcff",
  "d4fef6f6fcf6g15/effd4fef6d6fefff6fcf6d4fcfff4fcf6f4fcf7d4fcffdcfffffffef6d4fcfff4fdfed",
  "dfef6f6fcfedffffff7g240/4c4fd64f56f64c66ff4c6fd7ffffff4e5fdfdecede4e5fd6ffffffdccefe6e",
  "f6f64c47d6cccedeffffff4e46d64c4ff6cdcffe6f76f64c46df5d57d77e7ffeffffff7e77ff7e7effffff",
  "fffe7ffe7e76fe7f7ffe7ef6fe7e76fe7ef6fefe77fefefefeffffff7e77fe7e7ffe7f76fe7f76fe7e76ff",
  "7f77ff4c4ff46e66f64c46ff6efef7g12/5e46f45efff6ccffdcfcf6f44cf6d44c47ffccfedcffffff4f46",
  "d44c4ff45d57d54e56d44c46df7f77g122/4cffdcffffff5d5fff4c4eddffffff4e5fdc5e56dc4effdf4cf",
  "6de5c47fc4df6dcfe6ffecccefcffffff4e46dc4cfffcffffffcedefc4d47df5d57dfccdfdcffffff6e76g",
  "14/4f5fd4ff56d44f5fd64cf6df5c76f45ef6d5ffffffccdedcffffff4ef6d47f7ff64d56d54e57f4ccded",
  "f5d57d74f4ff44f46f44f46ff4f4ef5ffffff4ffff45f46f44f5ff64ff6f5ffffff5ff7f4ffffffffeefcf",
  "fffff5f57f55f5ff55f57f54f56f45f47ff5ff7f5ddfffd5ff7f5g24/5ff7f5fffff77ff7f75df7f55df7f",
  "55df7f5ddfffdffffffdffffd5dfff55df7f55ff7f55df7ff5df7g122/4f4fd44f66f4ff46ff4f4fd5ffff",
  "ff4f5ff45f46d44f5fd64ffff45f46f44ff6d4ff47d4cfcedcffffff4f46d4ffffff4f47d45f57d5ffffff",
  "5f57d5g120/5dffd7dfdfffdddfff5d5fd7ffffff5f5fd75f5fd75f5fdfffffff5f5ff75dffd75d5ff7ddd",
  "fdfffffff5f5fd75d5ff7ffffff5f5ff75f5fff5d5ff75f5fd75f5ff75d7fff5d5fd7ffffff5f5fd77f77f",
  "75f5fd75df7d75d57f75df7d75d57d7g12/5f57d7fddfff5d77d75f57d75d57dfdfdfdf4efff44ef6f44e4",
  "6ffcecefdffffff4f5ff45e46f45e5ff64ef6ff5e46f54ef6f44e5ff4cecefcffffff4e56f4ffffff4f46f",
  "45f57f54e46ff5f57f5ffffff4e47f4ddffffeeeeffffffff4e5fd45f46d44e5fdf4cf6d45df6f45cffd4f",
  "fffffcccedcffffffdfdfdd4cfff4ffffff4e56d44c66df5d57d5g120/6d4fdfff46ff6c46ff6c4fdfffff",
  "ff6f5fff7e66df6e5fdf7df7df7cf6fffdffdf6c47dfeccedfffffff6e46df6d4fffffffff6e56df6c46df",
  "7d57df4c5fd44e5ef44c5fff4c5ef5ffffff4e5fd45e5ed64e5fd64dfed45c5ef44cfed44cffd4ccdedcff",
  "ffff4e5ed44c5fffdddfdc4e5ed44d5edf5d5ff74c4fd46e66ffdddfffcdceddffffffcedfdc5f47d44f5f",
  "d64cf6d45ef6f44cf6d44c47d4cccedcffffff4ff6d4ffffff4d66d44e76d44c66df5d57d5"]

/-- Packed bitset 43 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask43 : Nat := sunMask% [
  "ffffff6e6ff7efcg25/dcffffffefffdeff4ffcffffffefefdceeefffffffff7f7fd5fe6ff6efcffeg14/5",
  "fdg13/7fffff7fdfffffffffdfdfffffffdf6edfdfcfffdffeefffffffffcfcfdfcecfdfffffffdfdfdf6f",
  "cfffefefff7fdg147/ccg16/4ffffcfffffe5eg23/cfffcceg10/5ffffd4dfffc6fffffcg35/5d7fffffff",
  "ff5f7ffffffff7g13/ddffdg12/dfdfdfffffffdfdfdd7ddffd7d57f75f57f5g25/eeeg16/5ffffefedcfe",
  "5fdffffedeff7ff5fffffffecfdcfeeefeffffffffdfddff5ff5ff6ff6fedefcffffffff7ff7g13/d4ffff",
  "f5ff5ffffffff5ff5g31/dcffdffcffdffffffff7ff5fd4ff5fdeg17/7ff5ffffffff7fff6effff7f7ff7g",
  "13/ef6fe6e7ffffffff6g12/effffeefeefeffffff7f77f7ffeffe6ff7f6g14/7ff7g368/77ff4c66ff5f7",
  "ff7ffffff4e5fffffffffceg10/dfcefeffffffcccffeeecffeffffff7f57f76ccff6edcffeeffffeg24/7",
  "fffff7f7g20/eff7ffffffffe7ffffeg17/effffff7fffffff7ffe7f7g17/7g10/e66f76e76ff7ffff7g13",
  "/ef6f77efff7effffffef6f7ffffffeeeffffffeffffffff7ff7ff6e6fff7f77f7fef6f7g162/7e7ffffef",
  "7g11/7ff7ef7fffffffffeefffeeeg11/7fff6eg10/eefeg10/7g15/ee7g15/cf5ffcfff6dc4f5fdfcfffd",
  "ffe76fcg12/dededcffffff5ff7dd7f7ffe7d57ff4e57fcffffffffdfdfffffff7f7ff74f4effdf5ffdfff",
  "fff4ffff4fffefcffffffcffeg22/eefcffffff5fdff5dffff5ff5ff74fdef4g18/7ff7f7g29/5ffffffff",
  "f7fffdf7fdffffffddffffdffffdg12/5dfff7fdfffffff7f5g138/6f6fffff4fff5f5fd5ffffff4f5ffff",
  "fffd44f5ff7effff65f4ff4ffffffffcfdecfcfddffffffff5fd5ffffff6ffff65ffff5ffffffff5ff5g13",
  "8/5d7fdfffffffff5ff7ffffdfdfdg11/5ff7fffffffddfffdfdfffffffff7f7ff75d5ff7ffffff5ffff7f",
  "fffffff5ff7ffffff7f7ff7fd7fff5ddfdfffffff7f5ff7ffffffdf5fdfffffd7dfdfffffffffdfdfdg13/",
  "7fd7d7fffffffdf7f75f77f7ffffffffdfdfffffff6ff6ff4ff6g14/4ffff4fffef4defff7cff6ff5ef6f5",
  "ffffffeefffccffefcffffff5ff7fdffffffeffff65ff7f5g18/eeffffddg16/7ffffffffefceeffffcffe",
  "de7dfefcg12/cefedcffffffdfffdg13/4efefcg10/dg129/76ff6ef6g14/7f5ffffef6dfee5fdffff7df7",
  "ffeffffffffefdfdfeededfffffffff57dffd5fffffffff7fdeg10/dfdfffffff6f7fffccdfff5d5ffffff",
  "fff4e5ffffeffff6f5fffcfffdfdcg10/dcffdfeeffdfffffff7f5fdf4c7ffffddfff4e5g11/5g123/"]

/-- Packed bitset 44 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask44 : Nat := sunMask% [
  "g52/dfffdffeffffffefffdcg23/eeg19/dg23/dfffffffffdfdg11/dfdfffffdg13/dfcfdg27/eg171/cf",
  "fffcfffffffeg23/dfffcg19/dfffcffffffcg180/effdfffffdffffffdg10/ddg23/dfffffffefefdg32/",
  "dg46/ddg22/dg71/efffffffffeg12/effffeg29/eg396/dg11/cedg10/eg10/dfdffeffffffcddg21/ecf",
  "ffffffffeeffffeg65/efffffeg69/eg58/eg36/eg165/eg23/eg12/eg21/eeg10/effeg44/cfdffcg16/d",
  "ffefffcg35/effffffcefffcg10/dg19/dffffdffffffcffffcg66/cffefcg258/eg11/dfffddffffffcg2",
  "3/dffffcg10/dg25/effffefffffdg11/dg138/ddg12/dg11/dg22/ddg21/dddfffffffffdg143/effeg20",
  "/cffffcg19/eg15/eg24/efffffdffffdg65/efffffcg47/dg141/eg33/edfdfffffdg13/efdfdg21/dg12",
  "/eg12/dg31/eg23/deg34/ccg10/ceg136/"]

/-- Packed bitset 45 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask45 : Nat := sunMask% [
  "g52/deffdffcffffffeg28/eefeffeg38/dg22/eg11/eg42/efffffdg165/cffffcfffffffeg27/eg30/eg",
  "35/dg11/dg25/dffdg31/ddffdffffffffdffdg27/eg27/effdffffefefffffdg11/eg23/dfffffefefeg3",
  "4/dg70/dfffdg23/dg43/efffffffffeg12/effffeg23/eeffffeg396/dg11/cedg21/dfdffeffffffefff",
  "feg18/ecdfffffffffeffffeg65/efffffeg331/eg23/eg34/eeg10/eefeg44/cfdffcffffffefffffffff",
  "dffefffeg35/efffffffedffcg10/dg13/effeg14/effffeg66/effffeg258/eg11/dfffdfffffffcg11/c",
  "g11/dffffeg11/eg24/effffeg156/ddg12/dfffffffffdfdg11/dg34/dg46/ddffdfffffffffdg11/dfdf",
  "ffffdg73/eg23/cffffcg18/dffffdg11/eg29/eg267/effeg30/edg21/eg25/dg11/deg12/dg13/eg29/e",
  "fdfffffffffdg35/cg11/efdg135/"]

/-- Packed bitset 46 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask46 : Nat := sunMask% [
  "ffffffeg33/dcg10/dfff4ffeffffffeffffeg20/6ff7g20/5fdg253/eg17/4ffffcfffffeg29/eg18/4ff",
  "ffdg42/5g11/5f7g23/dffdg26/dfdf7fdfffff57f7fff7f5g27/eg24/ddg10/dffffffdg28/dffffff5ff",
  "fff7fffefdg11/7g14/7ffffffff7g68/5g26/7g39/7g13/7g45/7f7g17/7g368/77ff4f76ff5ffff7ffff",
  "ff4f5fffffffffdg11/dfcffeffffffeg23/6fcfffffdffffffffeg30/7g22/eg11/e7ffffeg32/7fffff7",
  "g351/eg43/7g15/cf5ffcffffdc5f5fdfcfffdfff7ffeg28/df7f7fffff5ffffffffcg10/dg13/6ffeg14/",
  "6ffffefffefeffffffeg52/7fffff6g18/7ff7g80/7g14/7f7g138/eg15/d7ffffffeg10/7dffff7efffff",
  "dffff6g11/eg16/dg12/6fffff7g150/5g13/5fffffffdfffdg11/5ff7g30/5f7ff7g11/7ffffffff5ff7f",
  "fffffff7ff7ff7g17/5g11/5fdfffffd7g45/7f7fff7f7g18/6fffff4g22/cfffff6dffff7cfffff7ffff7",
  "g11/eg29/6g266/7fffeg19/7g11/5fdfffffff7g11/eg19/dfdg27/dfdg241/"]

/-- Packed bitset 47 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask47 : Nat := sunMask% [
  "g41/cg10/dfffdffeffffffefffdcg318/cffffcfffffeg29/cg18/cffffdg42/dg11/dg28/dg32/dg14/d",
  "g26/eg26/dffdfdfffffdffffffdg10/ddg20/dffdfffffffffefdg26/cg17/dg65/eg513/cffeffdg11/c",
  "g23/dffefeffffffeg23/efffffeffffefffffeg53/eg11/efffffeg69/eg29/eg17/eg47/eg224/eg59/c",
  "fdffcfffffcffdfdfffffdffffffeg47/cg26/eeffdg11/dffffeg71/eg71/dffffffdg23/dg16/dg138/e",
  "fefffffcfffdg11/cfdg11/dffffffffedfdffeg10/deg24/effffeg170/dg11/dg11/dg33/dg51/dg21/d",
  "fdfffffdg17/dg55/effeffdg22/cfffefcg15/effffffffeffffcg24/effffeg390/cfffffdg11/eg13/d",
  "fffffffdfdg35/cg149/"]

/-- Packed bitset 48 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask48 : Nat := sunMask% [
  "ffffffeffff7ffffff7f7g19/ddefffffefffdfff4ff5ffffff6f67f7efeg17/7ff7ffcffdg14/57dg13/d",
  "fffffffdfffffffffdg11/efdfffdfffffffcfffffffffefefffcfcg15/efdfffffefffffdg27/effeffdf",
  "ffdfffffff5ffffcfffef66f7ff6fff6f6dfcffcffffffff77ffdfdg15/effffefffff5efdfdcg24/6f7ff",
  "ffffffdffffff4f7ffcfffffeff5fffdfffffffdffdffffffff7ffeefdg15/4g11/ef5g11/5g21/5f7ffff",
  "fffff5f5ffffffff7g12/dfdffdffffff7ffff7dfdfddg20/5fff7f5fd5g21/efffffeg19/dfffedcfffff",
  "ffffefefffff5g11/6ffffdeg17/5fffff4ffffddg10/d5g14/7fffff5fd7g16/dg10/7dg18/7ffdfdg15/",
  "5ff5fffffdg15/7f5g12/eg17/effffcfffefeefffdfffffdg13/effffeefcffcg14/dffcfffffeefffdcg",
  "21/6f7fff6g23/6d6fffffefff7d7g47/dfffffeg261/7ff4f76ff5fffd7ffffff4f5fffffffffdfffdfff",
  "ffffdfcffeffffff6f67feefeg15/efdffeffdfff6f7ff6g24/7ff7ff7f7g11/7ffffff6feffffff7ff6fe",
  "7ffffeg17/eg12/7f7fffff7g17/77g256/dg15/effffefffedg15/cffeg12/efcffeg12/effffeffffffe",
  "fdffeg10/dg15/7g15/cf5ff4ffffdc4f5ff64fffdfff7ff6g12/cfdfdcg12/7f7ff6ff5fffff5ff4g10/d",
  "g13/effeff7f7fffffffff6ffff6fffefe7ffff6g26/effeg14/7ff7ff7ff76ffff6g21/7g31/7fffff7ff",
  "f7fffffff7ffffff7ffff7g18/7ffff7g21/7g128/eg15/d7ffffffeffff6fffff7cffff6efffffdffff6g",
  "11/6cfffdg24/6ffffd7g10/dg133/dfffffdf7g11/5ff7ffffdfffffdfffffffdf5ff7ffffffff7fffdfd",
  "fdg13/dffff7g11/7ffffffff5g14/75f7fff5fffdfffffff7f7ff7ffffffff7fdffff7d7dg46/7ff7fd7g",
  "18/efffff4ff7g14/4ffff4fff7f65ffff74ff7ff5ffff5ffffff7ffff6g29/4g15/7ffffffffeg23/efff",
  "fefffefeffffffcfffdefffffcg12/cfcfdg13/cffffcffffffefffdfffffffffdfddg132/efdfff7fffdf",
  "ffffffff5fffffffffef5fdfffffff7g11/6f6fffefcfdg13/7g11/7fdfdfffffffff5fdg130/7ffdfdfff",
  "dfdfddffffffdfdffdfff7df5f5fd7ffffff5ffff5ffffff7f77f7ffffddg24/7fffdg13/"]

/-- Packed bitset 49 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask49 : Nat := sunMask% [
  "g68/7fffefeg17/7fffffeg41/dg21/efdg11/cg15/efcg17/dfffffefffffdg147/eg17/4f7ffcfffffff",
  "f5g11/dffdffffffff7ffeefdg15/4g11/ef5g11/5g21/5f7fffffffff5f5g23/dffdg11/7dfdfddg24/7f",
  "5ffdg21/efffffeg35/efffffff5g11/6ffffdeg17/5g11/dg32/7g53/dg17/dff5fffffdg17/5g12/eg29",
  "/efffffffffdg18/eefcffcg14/dffcfffffeg27/6f7fff6g31/efff7g49/dfffffeg261/7ff7ff7ff5fff",
  "d7ffffff4f5g21/dfdffeffffffff77feeg17/efdffeffdfffeffffeg24/7fffff7f7g33/7ffffeg17/eg1",
  "4/7g23/7g278/eg23/eg12/efeffeg12/effffeffffffeffffeg42/cf7ffcffffff6f7ff65fffdfff7ff6g",
  "12/cfdfdcg12/7f7ff6ff5fffff5ff4g10/dg13/effeff7f7fffffffff6ffffeg38/effeg14/7ff7ff7ff7",
  "6ffff6g21/7g41/7fffffff7g11/7g18/7ffff7g150/eg15/d7ffffffeg11/cffff6ffffffdffff6g11/6e",
  "g28/6fffff7g10/dg139/df7g11/5g13/dfffffffdf5ff7g12/dfdg20/7g11/7ffffffff5g15/7fffff5ff",
  "fdfffffff7f7g11/7fffffffdfdg49/7ff7g18/efffff6ff7g14/4ffffcg11/75fffff5ffff5g11/6g29/4",
  "g15/7g254/efffffffffdg21/5fffffffff7g47/7fdg11/dfdg241/"]

/-- Packed bitset 50 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask50 : Nat := sunMask% [
  "g18/7f7g47/6g23/7fffffeg41/dg23/dg11/cg17/dg17/dfffffefffffdg27/effeffdfffdfffffffdfff",
  "fcg15/eg20/dfdg15/effffefffff7efdffcg24/eg17/cffffcffffffffdfffdfffffffdffdg14/dg15/dg",
  "11/efdg33/5f7fffffffffdfdg21/dfdg15/dfdfdg25/7f5g24/eg25/dg15/eg24/dg30/dg11/dg20/7g53",
  "/dg17/dff5fffffdg15/7f5g35/dg10/dg27/dg17/dffcfffffeeffffcg21/6f7fff6g85/dg267/7ff7ff7",
  "ff5fffd7ffffffcfdg21/dfcffeffffffff6g21/effffeffdfff6f7ff6g27/7ff7f7g38/eg32/7g23/77g2",
  "72/effffeg20/cffeg14/dg15/effffeg54/cffffcg12/dfffdfff7ff6g14/dfdg15/7ff6ff5fffff5g27/",
  "effeff7f7fffffffffeffffeg59/7ffffff6ffff6g21/7g49/7g186/eg16/7ffffffeffffeg23/7g41/6ff",
  "fff7g150/df7g33/df5ff7g12/dfdg20/7g11/7ffffffff5g15/7fffff5g35/dg52/7g18/eg23/cffffcg1",
  "2/5fffff5ffff5g41/4g24/eg41/dg10/dg12/dfdfdg13/cffffcffffffeg13/dffdg132/efffff7fffdg2",
  "1/dfffffffff7g35/7g13/dg11/7g243/"]

/-- Packed bitset 51 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask51 : Nat := sunMask% [
  "g11/7g28/ddffffffefffdfffcff5ffffff6f77g22/7ff7g80/eg17/dg17/dfffffefffffdg27/eg17/5ff",
  "ffcfffffe7f7ff7ffffffdfcffeffffffff7fffdfdg15/effffefffff5ffdfdcg24/eg17/cffffcg12/dg1",
  "0/dg11/effdg15/cg11/efdg11/dg33/5f5g21/dfdfffffffff7fffffdfdfdg25/7f5fdg22/eg25/dfffed",
  "cg29/effffdg29/ddg11/7g14/7g25/dg11/dg21/dfdg15/dffffffffdg15/7f7g46/dg27/dg17/dffdg33",
  "/6f7fff6g23/edeg10/dg316/7ff7f77g14/5f5g21/dfdfffffffff7f77g22/dfffffdg62/effffff7g10/",
  "eg32/7g23/7g273/effffefffeg16/effeg30/effffeg54/cffff4ffffdcdf5ff7cfffdfff7ff6g14/dfdg",
  "15/7ff6ff5ffffffff4g10/dg13/eg17/6ffffffffefe7ffff7g47/7ff7ff7effff6g21/7g37/7g11/7g35",
  "/7g150/eg23/effff6ffffffdfffffefffffdffff6g11/eg29/6ffffd7g10/dg161/dfffffdfffffffff5g",
  "38/7g11/7ffffffff5g38/7g65/7fffff7g18/efffff6ff7g19/4fffffe5ffff74fffff5ffff5g11/eg29/",
  "4g15/7ffffffffeg32/efeffffffcg10/cg12/dfdfdg25/efffdfffffffffdfdg133/eg19/7g11/7fdffff",
  "fff7g11/6f7g33/7fffdfffffffff7g132/7g30/df5f5fdfffffff5ffffdg16/dg43/"]

/-- Packed bitset 52 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask52 : Nat := sunMask% [
  "ffffffeffff7g28/ddffffffefffdfff4fffffffff6f7fffefeg17/7ff7g36/dg35/dfffffffeg15/cfcg1",
  "5/efdfffffefffffdg147/6g17/4ffffcfffffeg17/dg11/eeg17/4g11/eg47/5f5g23/dfffffffff7ffff",
  "fdfdfdg21/dfff7f5ff5g27/eg23/edcg11/efffffdg11/eg29/4fffffdg11/7g14/7g59/dg17/5fffffff",
  "fdg17/7g52/dg21/dg17/dffdg33/6f7fff6g23/6d6g10/dg54/eg261/7ff4f76g14/4f5fffffffffdg11/",
  "dfcffeffffff6f77ffefeg15/efdfffffdfffeffffeg53/eg11/e7ffffeg32/7fffff7g17/7g278/efffeg",
  "19/eg12/efeg15/effffeg38/7g15/cffff4ffffdc5f5ff74fffdfff7ff6g14/dfdg13/7f7ff6ff5fffff5",
  "ff4g10/dg13/effeg14/6ffffffffefe7ffff7g26/eg17/7ff7ff7ff76ffff6g21/7g37/7g11/7g186/eg2",
  "3/effff7fffff7dfffffefffffdffff6g11/eeg28/6fffff7g164/5ff7ffffdg15/5ff7ffffffff7g21/df",
  "fff7g11/7ffffffff5g15/df7g17/7ff7ffffffff7fdfffffdfdg46/7ff7ff7g18/efffff4ff7g19/4fff7",
  "f65ffff74fffff5ffff5ffffff7ffffeg29/4g15/7g254/efdg17/7g11/5fdfffffff7g11/6f7fffefdg27",
  "/7fdg11/5g243/"]

/-- Packed bitset 53 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask53 : Nat := sunMask% [
  "fffff7fffff7g26/dfddffffdfffffffff67ffffffd5fff7ffffeg17/6ff7g144/7ffff7eff6f7efeeg14/",
  "5ffffcfffff75f5fd7fffffcdfcefefffff6fff7g20/effffefffff5fffefeg24/cg17/cffffcg12/dg16/",
  "cfffffeeg17/cffffcffffffeg17/7g11/5f57g14/5f5ffffff7g14/5f57ffffffdf7fffffdfdfdg21/d7g",
  "20/7g11/4ff6g14/5g10/dffffffeffffc5ff6fcffffff7fffffeg28/4effeddg26/4g25/dfff5fdffffff",
  "cg10/dffffffeffefdg15/4fffffeefdffdedcg14/7g35/d7ffff5fdffffff7g10/d5ffffffffdg17/dffd",
  "fffff7g27/6f7fff6g24/d7fffff7fffff6g11/6fffffeg33/6feg252/7f7ff7fff7ff5f77g14/5f5fffff",
  "ffffdfdfffffffffdfdfffffffff7ff7g20/5f5fffffdg21/7f7g45/7ffffe7ffffeg32/7fffff7g291/ef",
  "fffeg20/effeg11/eefeg15/effffeg54/cffffcffdfdd5f5fdf4fffffff7ff6g12/efdfdg13/7f7ff6ff7",
  "fff6ffff4g12/7ffff7ffffffeff7g14/6ffffffff7f77f7ff7eg16/7g26/7ff7ff77f76f77f6g18/7ff7g",
  "37/7fffffffff7f7g41/7g144/eff7ffffeg15/ef7ff6ffd7f7df5fffefffffdf47f6ffffdffff7feefeg2",
  "3/c7f6fff7d7g137/7ffffffdfdg17/5ff7ffdfdg13/7f5ffffffff7g24/5ffff7ffffff7f5ff7g14/7ff7",
  "fffff7df7g15/dg13/5fdffffff7dg44/7f7ffdff7g18/6fffff4g22/4ffffff5ffff74fffff5ff7f5ffff",
  "f66ffffeg27/7f4g24/eg41/cffffcdffffcffffdcffffffcfcfdg28/edg133/7g11/eg19/7g11/7fdffff",
  "fff7fffffffffdf6fffffeg29/efffdg142/7ffdfdg15/dfdffdfff7ff5f5fd7ffffff5ff7f5g14/dfdg21",
  "/77f7fff7ddg12/"]

/-- Packed bitset 54 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask54 : Nat := sunMask% [
  "g41/dg14/67g11/7g22/6ff7g156/effeg14/dffffcfffff75f5ff7fffffedfcffefffffffff7g20/eg10/",
  "5fffefeg24/eg17/cffffcg35/eeg17/cffffdg36/dfdg15/df7g21/dfdfffffffff7fffffdfdg23/dg33/",
  "4g17/dg10/dffffffeffffe5ffffdffffff7fffffeg28/4fffefdg26/7g77/5g66/7g13/7g20/dg17/dffd",
  "fffff7g387/7ff5f77g14/df5fffffffffdfdfffffffffdfdfffffffff7ff7g22/5fffffdg74/e7ffffeg3",
  "2/7fffff7g296/eg23/eg14/eg15/eg59/cffffcfffffd5f5fff4fffffff7ff6g14/dg15/7f7ff7ff7ffff",
  "ffffcg27/7g23/7fffffff7g53/7fffff6g18/7ff7g37/7fffffffff7f7g41/7g144/eg23/effff7ffffff",
  "dfffffefffffdffff6g11/eeg28/6fffff7g144/dfdg17/5ff7g20/5g33/dffff7ffffffffdff7g23/7ff7",
  "g29/5ffffffff7g47/7fffff7g18/6fffff4g22/4ffffff5ffff74fffff5ff7f5ffffff7ffffeg29/4g270",
  "/eg19/7g11/7fffffffff7g11/6fffffeg287/"]

/-- Packed bitset 55 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask55 : Nat := sunMask% [
  "g40/dg15/6g12/7g22/6g159/eg17/5ffffcffffff7f7ff7fffffcdfcffeg30/effffefffff5fffffeg24/",
  "eg17/cffffcg12/dg41/cg11/eg29/dfdg15/5f5g21/dfdfffffffff7fffffdfdfdg84/dg11/efffffdg46",
  "/ddg26/7g61/dg15/5ffffffffdg92/dg17/dffdg33/6g30/dg328/7ff5g17/5g11/dg11/dg11/7ff7g98/",
  "7ffffe7ffffeg32/7fffff7g291/effffeg20/effeg30/effffeg54/cffffcffffdddfffffcg10/7g16/dg",
  "18/6g11/4g59/7g53/7fffff6g59/7g11/7g186/eff7g20/effff7ffffffdfffffeg52/6ffffd7g144/dg1",
  "9/5ff7ffffdg15/5g33/dffff7ffffffffdff7g23/7g34/dg54/7fffff7g18/efffff4g22/4ffffff5ffff",
  "74fffff5ffff5g41/4g24/eg41/cffffcfffffdg12/dfffdg29/dg145/eg19/7g11/7fdfffffff7g11/6g1",
  "82/7ffdfdg27/5f5fdfffffff5ffffdg16/dg21/7g21/"]

/-- Packed bitset 56 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask56 : Nat := sunMask% [
  "g56/67g11/7g22/6g159/eg17/dffffcg17/cdfcffeg30/eg10/5fffffeg24/eg17/cffffcg12/dg16/eff",
  "ffffeg17/eg41/dfdg15/df5g21/dfd7g14/dfdg57/4g17/dg17/effffe5ffffcg12/eg34/dg26/5g77/5g",
  "71/7g29/dg26/7g27/7g359/7ff5g17/dg11/dg11/dg11/7ff7g20/dg77/7ffffe7ffffeg32/7fffff7g29",
  "1/effffeg20/eg33/eg59/cffffcg12/cg23/eg34/5g59/7g44/7ffffffff7fffff6g59/7fffffffff7f7g",
  "186/eff7g20/effff7ffffffdfffffeg23/eg28/6fffff7g144/dfdg17/5ff7g20/5g47/dff7g23/7g89/7",
  "fffff7g18/efffff4g22/4ffffff5ffff74fffff5ff7f5fffffe7g34/6g270/eg19/7g11/7fffffffff7g1",
  "1/efffffeg176/7ffdfdg27/5f7fffffffff5ff7f5g14/dg23/7ff7fffffdg12/"]

/-- Packed bitset 57 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask57 : Nat := sunMask% [
  "fffff7g50/77g11/7g22/6ff7g150/effff7efeg15/dffffcg17/cffcffeg30/eg10/5fffffeg24/cg17/c",
  "ffffcg36/eg17/eg41/df5g15/df7g21/dfdg15/dfdg24/7g20/7g11/4g17/dg17/effffd5ffffdg12/eg2",
  "8/5fffffdg26/4g29/7g29/eg17/4fffffeg510/7ff5g17/dg11/dg11/dg35/dg29/7g52/e7ffffeg32/7f",
  "ffff7g351/eg59/cffffcffffff7fffffcg41/7g16/cg56/7ff7g51/7f7fffff6g18/7g40/7fffffffff7f",
  "7g186/efffffffeg15/ef7ff7g12/eg23/efeg23/cff6fffff7g137/7ffffffdfdg17/5ff7g20/5g33/7ff",
  "ff7g11/7g17/7fffff7ff7g29/7ffffffff7g47/7fffff7g18/efffff4g22/4ffffff5ffff7cfffff5ff7f",
  "5ffffff6g34/cg258/7g11/eg19/7g11/7fffffffff7g11/6fffffeg176/7ffdfdg27/5f7fffffffff5ff7",
  "g16/dg23/77f7fffffdg12/"]

/-- Packed bitset 58 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask58 : Nat := sunMask% [
  "fffff4ffeefeg44/76fefffffffff7f4g20/6ff7g144/effffeeff7f66f67g16/7ffeffffff7ffff7fffff",
  "effeffeffffff7ff7f7g18/efffffef6ff6fffffeg12/effffeffffffcfffffdffffdffffffcffffcg35/c",
  "g18/cffffdg24/dfdfffffffffdf57ffdg11/df7ff5g18/dfdffdg11/7g20/dfffff57f5fff7f5g12/4f5f",
  "f7ffffff6fefff5g11/df5g15/efffff5f7ffdffffff5g23/df5ff5cf6ef5fffefdg26/4g17/5g11/7g11/",
  "6g35/4fffffeg501/6ffff66ff6fe4ff6ff5ffff7ffffffcg11/dffff7ffffffdffefeffffff6ff7f7g18/",
  "4fffffeffffefffffeg12/7ffffeg12/7g34/e7f7ffeg32/7fffff7g23/7fffff76ff7f76ff7g23/7g14/6",
  "g11/7g20/7f7fffff77fffff6g139/eg29/eg35/eg18/eg29/effffeffffffff7g15/cf5ffcffffffdf7ff",
  "fcfffffff7ffeg30/7f7fffcf5ffffffffcg12/eg14/7ff7g11/eg13/7ff7eg50/7f7fffff6g12/dffffd7",
  "ff7f7g35/7ffffff7ff7f5ffffffdffff5g18/dfffffdffff5fff7f5g132/cfdffeef6ff6ff4fff5ffff7f",
  "fffffcf5ff7ffffff5f7ff7effff65f4ff6g11/6g24/cfcff6fffff7g132/7ffff7ffffffdfdfff7ffff7f",
  "fffffdf5ff7ffffffff7g11/5g33/5ffff7g11/7g14/5ff7ff7ff7ff7g29/7ffffffff7ff7ff7g32/dffff",
  "f7ff7fffff7g12/4ffff4effefe4ffeg19/4ffffffdffff7cfffff7ff6f7ffffff6ffff4g24/cffefcg258",
  "/6f5fffff76ff6f56g16/7g11/7fffffffff7ffeffffffff6ff7g35/eg254/"]

/-- Packed bitset 59 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask59 : Nat := sunMask% [
  "fffff4g51/efeg11/eg20/7ff7g264/effffeffffffdg10/dffffffcffffcg35/eg18/cffffdg24/dg29/d",
  "g23/dg37/dfffff57f7fff7f7g12/4g11/6feg44/dffffffdg25/5ff5g11/dg26/4g17/dg11/7g47/7ffff",
  "feg501/6ffff66ff7ff4ff6fffffff7ffffffcg23/dffefeg30/4fffffeffffefffffeg12/7ffffeg47/ef",
  "ffffeg32/7fffff7g29/76ffff77g41/eg34/7g12/6g224/eg29/effffeffffffff7g15/cfdffcffffffff",
  "7g14/eg30/7f7g14/cg113/7fffff6g12/dffffd7ff7f7g35/7g11/dffffffdg23/dg10/7fff7f5g132/ef",
  "fffeef6fffff4ffffffff7ffffffefdff7g17/6ffcffeg11/eg24/efcff6fffff7g132/7g29/dfdg23/dg3",
  "3/5g34/7ff7ff7ff7g29/7ffffffff7g44/7ff7fffff7g12/cffffceffeff5g22/4g11/7fffffffffeffff",
  "ffffeffffeg24/effefeg618/"]

/-- Packed bitset 60 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask60 : Nat := sunMask% [
  "g56/76fefffffffff7f6g20/7ff7g276/cg10/dffffffcffffcg35/eg18/cffffdg42/dg11/df7g21/dfdf",
  "fdg11/7g20/dfffff57f7fff7f5g24/6fefff5g11/df5g15/efffff5ffffdffffff7g34/7fffffdg26/4g2",
  "9/7g47/4fffffeg510/7ff5ff7ff5ffff7ffffffdg11/dg11/dg11/7ff7f7g18/7g47/7g34/e7ffffeg32/",
  "7fffff7g29/76g47/6g11/7g22/7g12/6g169/eg35/eg18/eg43/7g15/cf5ffcffffffdf7fffcfffffff7f",
  "feg30/7f7fffff5ffffffffcg30/7g11/eg17/eg52/7fffff6g18/7ff7g37/7fffffffff7g13/7g29/7fff",
  "7f7g138/ef6fffffeffffffff7ffffffef7ff7ffffffdf7fffeffff6df4ff6g11/6g29/6fffff7g144/dfd",
  "fff7g13/5ff7ffffffff7g11/5g33/5ffff7g11/7g20/7ff7ff7g29/7ffffffff7g47/7fffff7g18/effef",
  "f4ffeg19/4ffffffdffff7cfffff7ff6f7ffffff6ffff6g27/efeg266/7fffeg19/7g11/7fffffffff7g11",
  "/6g293/"]

/-- Packed bitset 61 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask61 : Nat := sunMask% [
  "fffff6g51/efefffffffff7g22/7ff7g144/effffeeff7f7efeg20/effffff7ffff7ffffffffeffeffffff",
  "fff7g20/eg10/7fffffeg12/effffeffffffcg17/cffffcg54/eg41/df57g14/dg23/dg37/dfffff57f7g1",
  "8/6ffff7ffffff6feg15/dfdg15/efffffdffffdffffff7g34/5fffffdg26/4g29/7g47/4fffffeg510/7f",
  "f5ff7g26/dg11/dg35/dg29/7g91/7fffff7g30/6g47/eg11/7g22/7g237/eg29/effffeg24/cffffcffff",
  "ffdf7fffcg41/7f7fffff5ffffffffcg56/7ff7g51/7f7fffff6g18/7ff7f7g35/7g11/dffffffdffffdg1",
  "8/dg10/5g138/effffeef6ff7ffeg15/effff7g12/effff6g44/cff6fffff7g132/7ffff7ffffffdfdffff",
  "ffff7ffffffdfdff7ffffffff7g11/dg50/7g17/7fffff7ff7g29/7ffffffff7g38/dg14/7g12/6ffff6ef",
  "feff4ffeg19/4ffffffdffff7cffffffffeffffffff6ffffdg27/efcg258/6fffffff7fffefdg29/7g21/6",
  "g293/"]

/-- Packed bitset 62 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask62 : Nat := sunMask% [
  "fffffcg51/efeg11/7g168/effffeeff7f66f67g19/eg11/7g11/effffff7ffff7g18/efffffef6ff6ffff",
  "feg12/effffeffffffdg10/dffffffcffffcg54/cffffdg36/df57g14/dg23/dg16/7g20/dfffffdg21/cg",
  "11/6feg44/dffffff5g40/dg26/4g17/dg11/7g47/7fffffeg501/6ffff66ff6fe4ff7g14/eg23/dffefeg",
  "30/cfffffeffffefffffeg12/7g91/7fffff7g30/6ffff77g41/eg34/7g237/eg29/effffeffffffff7g15",
  "/cfdffcffffffff7g45/7f7fffff5ffffffffcg113/7fffff6g18/7ff7f7g35/7g11/dffffffdffff5g18/",
  "dfffffdffff7fff7f7g132/effffeef6ffeffeffffffff7ffffffeffff7g17/6fffffeg11/7g24/efcff6f",
  "ffff7g132/7g11/dfdg15/dfdg92/7ff7ff7ff7g29/7ffffffff7g38/dg14/7g12/4ffff4effefe4g22/4g",
  "11/7fffffffffeffffffff6ffff7g24/cffefeg618/"]

/-- Packed bitset 63 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask63 : Nat := sunMask% [
  "2332f2ebbaaf233262ffffff677fe6ffffffabfeeafb7223f37f26affefaffffffafbaaag19/332272f322",
  "g13/2f7f62g120/8f88f84f00f00f04f08f80f00f00f00f90f40f14f4ff80f3ff5ff78f54f0ffffff9f99f",
  "9g18/2f00ff0f08f2g12/2f2ff220f72c40f12898f9a8aff12810f3ae01f12c08f768fcf76ff3ff3g13/89",
  "fbf8g18/42f1fd01f12ag12/2fff6a4c4475c8a89811111f80083001f09005a03000047ff8f01ff34f1f05",
  "5490ffffff8df89ag18/2200f5090013g12/6f2f7202002f42041522a233820411060081ffffff9f9ff9fe",
  "4c47f24f07f67481ffffff9b89c9g18/030015g18/3fbf7301ff22676f66010f02810f02010fc6038f2201",
  "0f62f90f03f34f0f277f32ffffffabafag19/032f0fafafabg12/2f2f622222e2f222e22322a2e666e662a",
  "aa267e6e62227f2fb33b3f26fa6g14/efeeg18/2f2aaff766e6g12/2ffff3g240/888fa8400f80801f21ff",
  "ffff800f88119ff14f4ff4f81f03f2cf06465f44ffffffcdcfccg19/20f0d010f02g12/2fff62a200f04f0",
  "0ff4020ff9f11f1000ff401c0f0a0a4fff800fbf2cfff16d4f0ffffff8d88f9g18/02f0f50188f2g12/2f2",
  "ff6001f38e89f8f001f08ffffff025f8909bf38623f6af81f0bf25f2e047ff8ffffff899f88g19/21f2df1",
  "1f0ag19/000f0f00000f00012fa2236f222a2fffffff004f0f8f003fa4f86f45444fffffff9c888g19/240",
  "f5f9899ag14/afea408ff2c88ffa440ff2c8affb400ff345cff6404ff2fd9ff3facffe445ff2ffffffc98f",
  "fag18/5f1ff7410ff2g14/2ff21351b5faf9884a4f18c645540240a113c020024f60fa4203fa4f0686f441",
  "ffffff8bca88g18/22622707f002g18/8889a8400508446f4c80010804f188018128800578fc010bf24f0f",
  "86550cffffff898988g18/0a230f01f10ag24/e8888af0a822c0890a408882418822719d73f8888ff6ef06",
  "g12/c9fa8ag24/438803g12/6faf6204f03044f00104f000ffffff14f08005f02f24f4e0fcf003f6ff0f26",
  "ff2affffff8df8f8g18/06ff0745ff46g12/2fff6280042fcc446f88f02f80002f8000bf81802fff04eff9",
  "113ffacfbfa67f2fffffff8f88ag19/8240ffa30f6g13/af2fef0f83604f23480f03508f034f8f8bc80f8b",
  "614f0762ff4743ffcf460f5740ffffffff8fc8g18/0f03450f0342g12/2f2f62ff8020ff0020ff0810ff06",
  "08ff00f1ffc466ff8464ff888bff4f06ff7622ffffffff8a88g20/000dff0002g14/2f623088b2d009fa10",
  "0812b22a3210089255cef6322e72f8881bfacf9e145c12fffffffdccdeg18/5f081711081bg12/7fff76g1",
  "20/028020caf8881f0800aa2222f2828f03f0200f0460ff0003f24f0f2f7622ffffff8b9a88g18/22222f0",
  "30202g12/af3f629ff9ffffffff1ff111bff1111ff5915ff1315ff575fff11bffff971ff531ffffffdffff",
  "dg18/1ff115fff11g13/7fff73f0202ff80004f00001f80004f0f0b6f59131f004f0f80047f24f06f67e22",
  "fffffff98888g19/28015f108f2g14/2f62g120/000020454444060f01c4f46400008123e662232662fd44",
  "67f35f9f045400ffffff89c88ag18/022005131f93g12/afafeg121/"]

/-- Packed bitset 64 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask64 : Nat := sunMask% [
  "2332f2ebbaaf233222ffffff677fe6ffffffabbeeafb3223f37f26affefaffffffabbaaag19/332272f322",
  "g13/2f3f62g120/8f88f84f00f00f00f08f00f00f00f00f90f00f14f0ff00f3ff5ff70f54f0ffffff9f99f",
  "9g18/0f00f70f00f2g12/2f2ff200f32840f12898f9a88ff12810f3aa01f12800f768fcf76ff3ff3g13/89",
  "fbf8g18/02f1fd01f12ag12/2fff6a444475c8a89811111f80003001f09001a03000047ff8f01ff34f1f05",
  "5410ffffff89f89ag18/0200f5010013g12/2f2f7202002f420011222233820011020081ffffff9b9ff9fe",
  "4447f24f07f67401ffffff9b8989g18/030015g18/3f3f7301ff22676f66010f02810f02010f82038f2201",
  "0f62f90f03f34f0f277f32ffffffabafag19/032f0fafafabg12/2f2f622222a2f222a22322a2e666e6222",
  "2a267e6e62227f2fb33b3f26fa6g14/efeeg18/2f22aff766e6g12/2ffff3g240/888fa8400f00001f21ff",
  "ffff000f80119ff14f4ff4f81f03f24f06465f44ffffffcdcfccg19/20f05010f02g12/2fff620000f04f0",
  "0ff0020ff9f11f1000ff00180f00024fff800f3f24fff1654f0ffffff8988f9g18/02f0f50100f2g12/2f2",
  "ff2001f38c89f8f001f08ffffff021f8901bf38223f6af81f0bf25f2e047ff8ffffff899f88g19/21f2df1",
  "1f0ag19/000f0f00000f00012f22232f222a2fffffff004f0f8f003f24f06f45400fffffff98888g19/200",
  "f5f9899ag14/afea400ff2c88ffa400ff2c8affb400ff345cff6400ff2f91ff3facffe445ff2ffffffc98f",
  "fag18/5f1ff7410ff2g14/2ff2135131faf988024f10c645540240a113c020024f60fa4203f24f0606f401",
  "ffffff8bca88g18/22622703f002g18/8889a8400108446f4c80010800f188018128000578f8010bf24f0f",
  "065508ffffff898988g18/02230f01f10ag24/c8888af0a822c08902408882418822519d73f8888bf2ef06",
  "g12/c9fa8ag24/438803g12/6faf6204f03044f00104f000ffffff14f08005f02f04f460fcf003f6ff0f26",
  "ff22ffffff8df8f8g18/06ff0745ff46g12/2fff6280002fc4446f80f02f80002f8000bf81802fff046ff9",
  "113ffacfbfa67f2fffffff8f88ag19/8200ff830f2g13/af2f6f0f03604f23400f03508f034f8f8bc80f83",
  "610f0762ff0343ff4f460f5740ffffffff8bc8g18/0f03450f0342g12/2f2f62ff0020ff0020ff0010ff02",
  "00ff00f1ffc466ff0460ff888bff4f06ff7622ffffffff8a88g20/0005ff0002g14/2f621008325009f210",
  "0812b22a3210089255cef6322e72f80813facf9e145c12fffffffdccdeg18/1f0817110813g12/7fff76g1",
  "20/020020caf8881f0000a22222f2028f03f0200f0460ff0003f24f0f2f7622ffffff8b9a88g18/22222f0",
  "30202g12/2f3f629ff9ffffffff1ff1119ff1111ff1911ff1315ff575fff113ffff171ff531ffffffdffff",
  "dg18/1ff115fff11g13/3fff73f0202ff00000f00001f00000f0f0b2f19131f004f0f80003f24f06f67622",
  "fffffff98888g19/20015f100f2g14/2f62g120/000020454444000f01c4f46400008123a222232662fd44",
  "67f35f17045400ffffff89888ag18/022005131f13g12/afafeg121/"]

/-- Packed bitset 65 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask65 : Nat := sunMask% [
  "ffbffbfbffbg26/bfffbg10/bfbffffbg31/bbfbg266/eg16/bffdbfffffff9dfdffbcg28/ddg23/efdg14",
  "8/ag15/cfff9fffaf9bffffffdfbff9g10/bfffff9bffffffdfafdg19/dfffddg25/bg16/adbfffefffffe",
  "fffffadbffbfffffffbffffag11/bbbg21/ebbg29/eg15/efeeffffffffefeeffaaaffbfffffffag311/aa",
  "ff9fdfffdg13/baff9f9bffbg13/bg18/eg52/effffdffdffffffff9fbdff8bbfff89fcffa8bcfffffffff",
  "bfffffffcffffffff9dbcg20/cafcg27/bfff9f9ff9g13/abffbba9fffbg13/effbffffffbfffffffdffdd",
  "g22/bg26/afffdf9fd9dfffffffbffbg14/afefdfffffffafffffffefffffffff9fc9g20/afcfdg25/eeff",
  "fd9g10/ddafffcbafffefeffff8fffbfffffffafffffffffbffffffd9ag21/dfbg28/bfffffbffdfffffff",
  "ffeddffffffffbfffffbeg10/afffffffcg33/bg46/efffffafffbfabffffbffffbfffffffbffbg13/bbbf",
  "bg19/eg47/dg11/dffffbffbffbg79/eg22/dffff9cdfdffecfdfffffffffeffbg14/dfdg20/ceff9g150/",
  "9ffffdfffffffafbfffffffffafbffbg18/efffdfffffffffbfdg24/dg33/df9ffffffffag11/efffffecf",
  "dg15/ebbffffffffeeddg20/efddg25/bffffd9fdg14/bbbfffddffffbbg11/bg17/dfdg20/dfbg148/bff",
  "fbg13/baebffbaf9g10/cf9fffffffbffbffffebbfffffffbbebg20/baeg387/efffbfdfdfffffffffdfff",
  "fbbfffbbbfefbfbfefbfffffffbffffbffcfbfffffff9fcg21/efcg146/"]

/-- Packed bitset 66 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask66 : Nat := sunMask% [
  "g361/eg16/bffdffffffff9fffffbcg28/ddg25/dg267/bg16/adg10/efffffbdbg27/bbg22/ebbg388/af",
  "ffdfffffdg17/9g96/dffdffffffff9fffffbbffff8ffcffbabcg26/9dbcg20/eag38/9g13/bfffbfag36/",
  "dffdg23/bg26/efffdfffffdg25/eg29/dfddg20/efdfdg25/effffdg11/dfeffffbbfffeffffffafffbg1",
  "7/bffffffffag21/dfbg28/bg19/ddg14/bg53/bg46/efffffbfffbfeg35/bfbg69/dg11/dfffffffbffbg",
  "79/eg27/bfffffffcfdg27/dfdg24/9g150/dffffdfffffffag11/ag23/eg15/dg24/dg33/df9ffffffffe",
  "g17/ecfdg16/bg35/ddg25/bffffdffdg14/bbbfffdfffffbbg31/dg22/bg148/bg17/beebffbbf9g10/cf",
  "9g16/bbfffffffbfebg22/eg626/"]

/-- Packed bitset 67 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask67 : Nat := sunMask% [
  "g381/dbfffffff9ffdffbcg28/ddg174/eg19/9fffaf9fffffffffbffdg10/bfffffdfffffffffag69/adb",
  "fffefffffefffffbfbg10/bg40/eg31/eg30/effbaag10/ag315/dg23/dg19/bg88/9fbdffabbfff8ffcff",
  "b8bcfffffffffbfffffffcffffffff9dbcg20/cefdg36/bg13/abffbfag18/eg20/ddg85/efeg27/dfddg2",
  "0/efcfdg44/bfffebafffeffffffag11/ag18/ag88/beg99/efffffafffbfefffffbg12/bffbg37/eg47/d",
  "g11/dfffffffbg110/dcffdfffcfdfffffffffeffbg14/dfdg20/cfffdg150/dg12/afbfffffffffag23/e",
  "fffdg11/dg24/dg44/bg18/cfdg15/eg86/bbffffdffffffbg11/bg209/bbefffbag12/cfdfffffffbffff",
  "fffefffffffffbbeg23/eg626/"]

/-- Packed bitset 68 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask68 : Nat := sunMask% [
  "g382/bfffffff9dfdfffcg28/ddg23/efdg148/eg15/dfffbfffaf9fffffffdffffdg24/dfafdg19/dfffd",
  "dg42/afffffeg29/eg12/bbg413/bffdg20/effdf9bg105/dfffff8fffffaffefffefeg26/ddfcg20/cefc",
  "g31/dfbg16/bfffffb9g35/dffdg54/dfbg11/bffbg14/efeg27/9fcg21/efcfdg31/bg11/dffffefafffe",
  "ffffffeg29/9ag189/efffffafffbfag107/dg11/dg118/dfdfdg33/dfdg24/dg150/dg12/ag11/afbg21/",
  "eg15/dg24/dg63/efdg26/eefdg55/bg16/bfffffddg58/dg168/bfeffffag12/efdg25/bfeg22/eg406/d",
  "ffffbg66/eg148/"]

/-- Packed bitset 69 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask69 : Nat := sunMask% [
  "g378/bg11/9fffffbcg28/ddg25/dg284/adg10/eg35/bbg417/dfdfffdg17/9g99/dffffffffdfffffaff",
  "fffafffffbefeg26/9dfcg20/dffdg33/9ff9g13/afffbbag36/dffddg53/dfdfffdg25/efeg27/dfddg22",
  "/dfdg31/9g11/defffffafffeffffffbfffbg25/9ag72/ddg14/bg100/efffffafffbfeg107/dg11/dffff",
  "fffbffbg107/bfffdg33/dfdg24/dg150/dffffdfffffffag11/ag37/bfdg24/dg33/df9ffffffffeg18/e",
  "fdg26/effdg55/bfdg14/bfffffdfffffbbg31/dg190/eebfffaf9g10/ef9g27/ebg649/"]

/-- Packed bitset 70 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask70 : Nat := sunMask% [
  "eg23/eg29/eg11/eg29/eg17/eg245/eg23/ddffffcffffdfcfffffcg22/ddfffdg19/efffdeg17/eg125/",
  "dfcg15/defefdffcfdg12/dfedfdfffcfdfffffdfffffffdfcfddg18/dfceddg24/cg17/cfdfffefefffcf",
  "cg10/ddfffffcfffeg11/efeg21/cfefffefeg15/efefffefeg15/eeffffefefffefeefffeg52/efeeffff",
  "eeg14/eg247/cffdg19/dcffffddffdfffffffcdffffecffffedffdfffffffdfffdg20/cffdg24/eg17/df",
  "ffffcdffffcdfefffcfefffcfffffefffffffeffffffffcdfeg20/cefefffffeg14/efffffefdffdg18/ef",
  "dfffedfffdfeffffffdffffedfffecfffdffffffeddfddg19/eg30/cffdg13/efeffffeg10/efefdfcffff",
  "fecfdffcfeddfffffffdceg21/ecefdg20/efffefcg15/eeffffefefffefeffffeffffffdffffecffffedf",
  "ffffffffefcg23/dfffefeg17/eg29/efffffeefffefffffefffffeffffeeg34/effeg26/dfdffdg12/eef",
  "fffcdffdfcddffffffffdfcdfdffeffdffefffdg30/efffffeg41/cfffffdfdfffdffeg16/eg45/eg19/ef",
  "ffdg24/dffffddg11/dg23/dg22/dg149/cffffdg12/cfffdfcfcfdfcfcffdffffffffdfdfffcfffcfdfdd",
  "ffffffffcfdg25/efeg15/efeg147/ddffffdddg10/ddfffffdg16/ddg21/dfdg147/cfcffdg12/eefefff",
  "fcfffcffefdfffefdffdffffecfffeffeffffffffefdeg20/efefffefeeg14/eg28/dg17/dg17/dg11/dg2",
  "88/cg17/ccffffcdffffeg12/dg10/ccg10/ddg22/ceg22/eg125/"]

/-- Packed bitset 71 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask71 : Nat := sunMask% [
  "g390/cffffffcg28/ddg23/effffeg145/eg23/efdg12/dg16/dfffffffffeg117/eg23/efffffeg25/eg2",
  "3/efffeffefffeg52/effeffffeg263/effdg20/eg68/dg42/dg11/cffefffcfeg17/effffffffcdfeg20/",
  "ceg33/dg24/effffffeg11/eg20/ddg50/eg34/efefffffffffeffffffffdffffffffdeeg21/efefdg26/e",
  "g23/efffeffffffeg11/eg16/efeg27/efeg47/eg27/eg38/eg56/eg59/efffffeg41/dg11/dg65/eg53/d",
  "g36/dg22/dg154/dg24/eg23/efffdg11/dg25/eg210/dg22/dg175/efffcffffffffefdg15/eg11/eg20/",
  "efffffefeg62/dg337/dg47/dg23/eg148/"]

/-- Packed bitset 72 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask72 : Nat := sunMask% [
  "g54/eg11/eg29/eg293/cffffffcfffffcg23/dg23/effffeg166/dg17/dfedfdfffcfdg15/eg23/dfddg4",
  "4/dg11/dg17/cg17/eg29/eg58/eg460/dg11/cdfefffcfefffcg13/effffffffcdfeg20/ceg58/eg13/df",
  "ffffdfffeffffdffffffffdfddg85/efefdfcfffffecfdffcfefdfffffffdceg21/edg180/eg20/eeg34/e",
  "g59/cddffffffffdfefffffeffdffefffdg78/dg11/dffeg16/eg45/eg90/dg22/dg179/cg15/dfffffffd",
  "g15/dg25/eg174/ddg10/ddg22/ddg21/dfdg177/cffffffffefdffdfffffcfffeffeg10/dg21/efffffef",
  "eg62/dg17/dg330/eg12/dg10/ccg11/dg22/cg149/"]

/-- Packed bitset 73 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask73 : Nat := sunMask% [
  "g360/eg29/cffffdfffffffeg23/dfffdg19/efffdg144/dfeg15/dg22/dffffdfffcfdg13/dfffddg20/d",
  "fddg56/dg17/cg47/eg501/eg17/dg11/cdfffffcfefffeg13/eg32/ceg33/dg25/dfffdfeg11/edffffff",
  "ffdg31/eg47/efeg15/efefffefffffedfdffffefdfffffffdg23/edffdg181/efffffeg46/eg29/dffffd",
  "g24/cfdffffffffdffffdffeffdffffffdg36/eg41/cg11/dg89/dg66/dg22/dg149/effffdg12/eg11/ef",
  "dffdg10/dfffcffffffffdg10/dg25/eg174/ddg57/dfdg147/cffffdg12/effeg13/dfffefdffffffffcf",
  "fffffeg32/efefffefeeg399/dg47/dg23/eg148/"]

/-- Packed bitset 74 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask74 : Nat := sunMask% [
  "g384/dfffffdffffffcfffffdg23/dg23/eg148/dfeg15/dfffffffefdg12/dffffdg43/dfcfddg50/efff",
  "ffdg452/dg20/cg22/efffffffffdg78/dfffffcfffffeffffffefefffdg13/effffffffcdfeg20/cefeg2",
  "8/dffdg25/dfffffeg11/efffffffffdfffffffdffdg54/dg31/efefffdfffffefffffffefdfffffffdfeg",
  "21/efefdg42/efffffefefffeffffffeg11/eg42/dg53/eg63/effeg44/efffffcfffdfcddffffffffdfff",
  "fdg12/dg30/eg47/dg11/dg89/dg30/dg11/dg23/dg22/dg154/dg12/eg11/efdg13/dg23/dg199/ddg58/",
  "dfdg149/eg15/effeffffcg12/efdg15/effffffffeffeg20/efeg406/dg23/dg23/dg23/eg148/"]

/-- Packed bitset 75 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask75 : Nat := sunMask% [
  "g240/effffeefe7f67f77fffffff7g11/eg11/7ff7ffffffffeg30/efffffef6ff6g18/efff6eefffffdff",
  "fffffff6ddfffffcffffcfffffffdfffff7ff7g14/dg22/c6fffdf7ffeeg138/cfff6f7f7ff77fff7fffff",
  "757f5fdg15/7fdfff4f57fffffdffffffdfffcdg18/4f4f75g28/6effffffff5fffffff57ff5fd7ffdff6f",
  "fffffff7fd7ff4f4fffff7g11/eg21/7fffffefeg379/cfffeceffffedf5f7fffffffffdfffd7fff5fffff",
  "fff7ff7ffcfeedffff4ffffffcfffedg24/c7cff6g18/efffff6ff6ff5ff7ffffffff5fffffe7g11/dg10/",
  "dffeg32/46ffffc5feg20/7ffffcffffffffdf5fffffff7fffdffdfffcffffffff7ffffedfee7ffffcffff",
  "fffdg23/e5f6dfd5fdeg23/5f676f7ff57fffeff77ff7ff7g13/dffd7fedfcffff6f5fffffffdfeg21/e5f",
  "fdffdfdg19/6ffff7eeeffe7f5ffffcffffff5fffeffff6fffffffdfff7fecffeg13/dg28/e5cff6g37/7f",
  "f77ff7ff7fffffeffffffff7fffff7f66fffff7g30/67ff67fff7g20/efffeeffffff5f7f5ffeff4d5fffd",
  "fcfdffdffffffff7fdff7df4ffffffcg30/6effffc7ffdeg25/eeffefffffff6ff6fffffffdffffeg10/df",
  "f6ef4g43/d7fff7g18/effffe6ef6f7g17/7g13/dffd7f6ff4f7fff7effffffcdfefdg18/4eff5fc5ffd6g",
  "138/efffecff7fffff5fdfffffffffdfdfefdff5g10/dfffcfc67ffffcg10/cg19/7fdfd5ef4fc6g23/cff",
  "7ff6ffdf5ffffffdffdff7ffdff7g10/dfff4ff6ffff76g10/cdg20/4f4dff4fdeg18/7fffffff7fffdfdf",
  "dfffffff5fffdfdddg19/dfffff7g31/5fffdg145/4ffff4eefefe5f5ffffeffffffdffffffff4ffffffff",
  "7ff7fe4fff7ff6f7ffffffeffeg20/6f6fffcfcefeg382/eff77fff7f5fdff4ffffffffdff7g11/d7ffff7",
  "5fdg14/dg22/767fdff75fdg139/"]

/-- Packed bitset 76 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask76 : Nat := sunMask% [
  "g364/eg17/efdfffffdg12/dg23/dg22/defffdg144/dg25/dfdg17/dfffcg15/dfffddg18/dfcffdg28/e",
  "g17/dfffffffffdg13/dfffcfeg431/edg20/dg23/cfeffffffdg11/dg54/effeg14/dfffffeg12/dg46/c",
  "eg33/dg25/dg18/dfeffffffdfffffffdg23/effeg30/dfeg11/eg23/dg15/dfffffffdfeg21/efffdg30/",
  "eeeg10/cffffffdfffeg12/dffffffcg211/cfdfffdfcfdg13/dfffffeffffffdg30/eg36/eeg10/eg10/d",
  "g19/eg136/dfffdg18/dg154/dg20/dfdfefdg13/dfffcg19/dg21/dffdg168/dfffdfddg58/dfffdg151/",
  "eefefffffffffeffffffdg23/cg15/effeg20/efeg406/cg23/dg47/eg148/"]

/-- Packed bitset 77 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask77 : Nat := sunMask% [
  "g360/effffeffffffdg10/dffffffcffffcg54/cffffdg144/cg45/dfffcfdg13/dfffddg18/dfdffdg38/",
  "dfffffffdfffffffffdg13/dfffcfdg45/eg501/efffffeffeffdg17/eg23/dffeg32/cfffffcg28/eg47/",
  "efffffeg41/eg23/dffffffffdg31/dfffdfdffffefdg32/dffdffdfdg229/eg29/effffeg24/cfdg13/df",
  "ffffdffffffcg30/efffffcg31/effeg18/dg65/dg89/dg23/dfffffdg143/effffeffffffffdg15/efdg1",
  "3/dfffdffefffffeg10/dg25/efcfdeg168/dfdg19/dg37/dfffdg145/cffffceffefedfdg20/cg14/dfff",
  "fffeffffffffeg23/efffffcfdefeg618/"]

/-- Packed bitset 78 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask78 : Nat := sunMask% [
  "g240/effffeeff7f67f77g19/eg11/7ff7g47/7ff7g23/effffffdg10/dffffffdffffeg54/dffffdg144/",
  "cg11/7g31/7fffffcg15/dg23/df5ff5g38/5g17/dg11/7fffff4g41/7g507/efffff6ff6ff5ff7g14/eg5",
  "9/5g29/7g91/7fffff7g26/dffffffff57g34/dg18/eg22/7fffffdg231/7g43/7ffffffffdffffffcfdg1",
  "1/7fffffdg39/7fffffdg53/dg65/dffff7g24/7ff7f7g35/7g18/dffffdg18/dfffffdffff7g138/effff",
  "eff7fffff5g15/efdff7g14/cff6g44/dff7g138/7fffffff7fffdfdg15/dg209/4ffff4effefe5g22/cg3",
  "0/effeg20/7fffffdg623/"]

/-- Packed bitset 79 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask79 : Nat := sunMask% [
  "g365/eg24/dffffeg54/dffffdg268/eg17/dfffffffffdg13/dfffcfcg427/dfffedffffffdfdg11/dg23",
  "/cfeg13/dg62/effdg17/eg59/dg34/dg10/dg33/dffeg13/dg57/dfeg11/eg47/dfeg25/dg31/efffefff",
  "ffffcffffffdfffeffffeg14/cffeg119/eg82/dfffffcfffffdfcfdg17/dfcg74/efffefffffffeffefff",
  "ffffdg15/dfffffdg76/eg36/dfffffdg13/cffefdg18/dfffdg149/ecffffffffdfdfffffffffdfdfefdf",
  "fdg10/dfffcffeg16/dg24/dg29/cfffffeg14/dfffffdg17/cffeg17/dg20/dg39/dfdfdg11/dfddg20/d",
  "g187/dffffcfefeffffdffffeffffffdffffffffcg14/dg15/effeg650/"]

/-- Packed bitset 80 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask80 : Nat := sunMask% [
  "g360/beffeeg12/bfffaedfffee9dfffedcfffdfdg22/ddg22/dffdfdg264/b9ffeg13/afffdeffefeefff",
  "ffeffefeeffbfdfffffeg13/ebg412/99ffedf99ffcg12/8f8ffc99dg10/9bf9fffffeeg12/ddffddg49/e",
  "fffffffcffffffffdfffff8fffffaffffffefffffdfdg44/dffdg26/99fffdf89feg13/bfffef99bffefff",
  "fffffbfdfffffeeg12/d9g53/8fdfdf8ff9dfffffffafebg14/efffff9ff9g20/9fc9dg21/dfdg25/cffff",
  "f89ffeffffffecffffff8fffeffffefedffefdbg47/dg28/bfdfdg12/dffddf8fcfedffffffffcffcffffd",
  "fffffeeg84/8fffce8fff8d8f9fffdfcffcffbf9fffffeg13/cffffdg55/89f8effffffdcfdafffffffdfb",
  "g10/9fd9fffffeeg66/9cfdfefcfc8g20/dg11/dfd9fffffeg13/cdfcg20/dfffdg25/bbfffffddg15/9f9",
  "fffbfbg10/9fdg44/dfddg26/bffffcffbfdfffffffafffffaf8fdcaf9g13/dffffffeg16/dg21/dffdg27",
  "/dfcff9cbcg10/beff8ffdffdffffffffcffbdfffffffeg15/efdg20/dg27/b9fdfff99dg14/9fffffddg1",
  "1/bbg24/dg20/dfddg147/afffffafc8ffffffffafeafff8f8g11/edffbddfffffeg14/bfebg416/dg11/c",
  "ffffbg18/dg196/"]

/-- Packed bitset 81 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask81 : Nat := sunMask% [
  "g361/effeg13/bfffefffffef9dfffffcg28/ddg25/dg266/b9g16/ag48/bg412/99ffeg19/8fffff99g20",
  "/eg68/efffffffeffffffffdfffff8fffffaffffffeg52/dffdg26/99fffffaffeg13/bfffef99g20/eg13",
  "/ddg53/8fdfffag11/bffbg14/eg29/9ff9g50/cfffffag10/ecffffffafffeg90/bfdg17/ddfffffeg23/",
  "eg85/cfffef8fffaf8fffffdffffdg10/eg13/dffffdg58/efffffffdfffefffffffdfbg19/eg68/efffff",
  "effeg20/dg20/eg41/dg145/bg29/eg39/dg24/dg33/eg12/bfffaffdg11/dg29/dg49/dfdfffbg16/bfff",
  "ffddg58/dffdg155/ebg10/eafffaf8g11/edg10/eg17/bg428/cg220/"]

/-- Packed bitset 82 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask82 : Nat := sunMask% [
  "g364/eg17/efffffefddg11/dg22/ddg296/eg17/dfffefeg17/dfffffeg431/edg20/effdg22/eg76/eg1",
  "4/cfffffeg12/dg46/dffdg31/dfeffeg17/effdg20/eg14/dg57/dfeg11/eg23/dg23/dfcg23/dfdg31/e",
  "g11/cffffffefffeg113/efffeg23/eg89/cfcfffcfcg15/dfffffeg97/dg96/eg23/dg11/dffdfffffeg1",
  "4/dfdg24/dg150/dg18/efffddeg15/dg23/dg24/dg50/effdg41/dg72/dfffffddg37/dg20/dffdg155/e",
  "g16/eg42/eg429/cg23/dg196/"]

/-- Packed bitset 83 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask83 : Nat := sunMask% [
  "g382/efffffffddfffefffffffdg46/dffffdg265/dffeg17/dg23/dfffffeg427/dfffeg21/dfffdg21/e",
  "g13/dg54/efffffffeg20/eg12/dg46/dffdg26/ddfffffeffeg19/ddfffeg17/eg12/dg54/cfdfffeg35/",
  "dg77/cfffffefffefffffffdffffffdfffeffffeg56/dg79/eeg88/cfffffddcfdg19/eg74/effeeg10/ef",
  "ffffffdg15/dg74/efffffefeg33/dffdfffffeg13/cg23/dfffdg171/dfdfefdg13/dffffffeg16/dg21/",
  "dffdg35/eg14/dffdffdg20/eg17/dg20/dg28/dfdg26/ddg209/efffffefeg16/dg693/"]

/-- Packed bitset 84 in the quad geo6r11pos y certificate. -/
noncomputable def certificateQuadGeo6R11PosYMask84 : Nat := sunMask% [
  "g364/eg17/eeffffff9dfffefffffffdg22/dg23/dffdg266/b9ffeg17/dg12/effffffffbfdfffffeg14/",
  "bg412/99ffeg21/afff99g11/9bf9fffffeg13/dg54/efffffffeg14/8fffffag59/dffdg26/99fffffag1",
  "6/bfffff99fffeg10/dffffffeg12/dbg53/8fdfffag11/bg23/bg23/bg53/cfffffafffefffffffdfffff",
  "fafffeffffeffffffffbg76/bfdg17/ddf8fffeg17/dfffffeeg88/df8fff9f8fbg11/bg21/dg60/affeef",
  "ffffffdffefffffffdfbg19/eeg67/efffffeg23/dg14/9fffffeg41/dg25/bbg24/bfffbfbg10/9g46/df",
  "fdg26/bg23/afafdfeg15/dffffffeg16/dg24/dg35/eg10/beffeffdg14/bffffffffeg17/dg49/dfdfff",
  "bg16/9fffffddg217/ebg11/afffbf8g23/eg17/bg428/dg23/dg196/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R11PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R11PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R11PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R11PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R11PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R11PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R11PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R11PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R11PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R11PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R11PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R11PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R11PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R11PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R11PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R11PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R11PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R11PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R11PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R11PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R11PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R11PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R11PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R11PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R11PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R11PosYMask25
private noncomputable def m25 : Nat := (sunMask% ["g3600/"])
private noncomputable def m26 : Nat := certificateQuadGeo6R11PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo6R11PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo6R11PosYMask28
private noncomputable def m29 : Nat := (sunMask% ["g3600/"])
private noncomputable def m30 : Nat := (sunMask% ["g3600/"])
private noncomputable def m31 : Nat := certificateQuadGeo6R11PosYMask29
private noncomputable def m32 : Nat := certificateQuadGeo6R11PosYMask30
private noncomputable def m33 : Nat := certificateQuadGeo6R11PosYMask31
private noncomputable def m34 : Nat := certificateQuadGeo6R11PosYMask32
private noncomputable def m35 : Nat := certificateQuadGeo6R11PosYMask33
private noncomputable def m36 : Nat := certificateQuadGeo6R11PosYMask34
private noncomputable def m37 : Nat := certificateQuadGeo6R11PosYMask35
private noncomputable def m38 : Nat := certificateQuadGeo6R11PosYMask36
private noncomputable def m39 : Nat := certificateQuadGeo6R11PosYMask37
private noncomputable def m40 : Nat := certificateQuadGeo6R11PosYMask38
private noncomputable def m41 : Nat := certificateQuadGeo6R11PosYMask39
private noncomputable def m42 : Nat := certificateQuadGeo6R11PosYMask40
private noncomputable def m43 : Nat := certificateQuadGeo6R11PosYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo6R11PosYMask42
private noncomputable def m44 : Nat := certificateQuadGeo6R11PosYMask43
private noncomputable def m45 : Nat := certificateQuadGeo6R11PosYMask44
private noncomputable def m46 : Nat := certificateQuadGeo6R11PosYMask45
private noncomputable def m47 : Nat := certificateQuadGeo6R11PosYMask46
private noncomputable def m48 : Nat := certificateQuadGeo6R11PosYMask47
private noncomputable def m49 : Nat := certificateQuadGeo6R11PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo6R11PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo6R11PosYMask50
private noncomputable def m52 : Nat := certificateQuadGeo6R11PosYMask51
private noncomputable def m53 : Nat := certificateQuadGeo6R11PosYMask52
private noncomputable def m54 : Nat := certificateQuadGeo6R11PosYMask53
private noncomputable def m55 : Nat := certificateQuadGeo6R11PosYMask54
private noncomputable def m56 : Nat := certificateQuadGeo6R11PosYMask55
private noncomputable def m57 : Nat := certificateQuadGeo6R11PosYMask56
private noncomputable def m58 : Nat := certificateQuadGeo6R11PosYMask57
private noncomputable def m59 : Nat := certificateQuadGeo6R11PosYMask58
private noncomputable def m60 : Nat := certificateQuadGeo6R11PosYMask59
private noncomputable def m61 : Nat := certificateQuadGeo6R11PosYMask60
private noncomputable def m62 : Nat := certificateQuadGeo6R11PosYMask61
private noncomputable def m63 : Nat := certificateQuadGeo6R11PosYMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R11PosYMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo6R11PosYMask64
private noncomputable def m65 : Nat := certificateQuadGeo6R11PosYMask65
private noncomputable def m66 : Nat := certificateQuadGeo6R11PosYMask66
private noncomputable def m67 : Nat := certificateQuadGeo6R11PosYMask67
private noncomputable def m68 : Nat := certificateQuadGeo6R11PosYMask68
private noncomputable def m69 : Nat := certificateQuadGeo6R11PosYMask69
private noncomputable def m70 : Nat := certificateQuadGeo6R11PosYMask70
private noncomputable def m71 : Nat := certificateQuadGeo6R11PosYMask71
private noncomputable def m72 : Nat := certificateQuadGeo6R11PosYMask72
private noncomputable def m73 : Nat := certificateQuadGeo6R11PosYMask73
private noncomputable def m74 : Nat := certificateQuadGeo6R11PosYMask74
private noncomputable def m75 : Nat := certificateQuadGeo6R11PosYMask75
private noncomputable def m76 : Nat := certificateQuadGeo6R11PosYMask76
private noncomputable def m77 : Nat := certificateQuadGeo6R11PosYMask77
private noncomputable def m78 : Nat := certificateQuadGeo6R11PosYMask78
private noncomputable def m79 : Nat := certificateQuadGeo6R11PosYMask79
private noncomputable def m80 : Nat := certificateQuadGeo6R11PosYMask80
private noncomputable def m81 : Nat := certificateQuadGeo6R11PosYMask81
private noncomputable def m82 : Nat := certificateQuadGeo6R11PosYMask82
private noncomputable def m83 : Nat := certificateQuadGeo6R11PosYMask83
private noncomputable def m84 : Nat := certificateQuadGeo6R11PosYMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [90898, 30943, 56, 257019, 27437, 246893, 40777, 80213, 37563, 34183, 75479, 90938, 91380, 9171,
    80345, 83076, 34204, 222126, 201, 104126, 232091, 54935, 52933, 257553, 22641, 63252, 242779,
    83529, 54957, 35500, 83148, 85375, 80329, 63297, 29860, 50238, 433, 98395, 34213, 33740,
    111949, 246952, 86270, 353, 55062, 85427, 33838, 83162, 35349, 55079, 89221, 38304, 146719,
    231172, 86650, 146672, 31228, 154034, 33660, 275261, 9912, 281739, 64161, 131347, 28372,
    77162, 120111, 152027, 76756, 320523, 86870, 38487, 55863, 80774, 51174, 76823, 129494, 33705,
    109566, 64244, 146828, 34326, 120493, 91749, 51025, 146762, 146810, 111591, 223552, 64729,
    77172, 1572, 64527, 23127, 112306, 89311, 76050, 76072, 23414, 146841, 64448, 146777, 236619,
    23275, 250418, 86858, 89424, 83759, 51130, 76618, 51015, 103996, 31308, 24291, 131808, 65347,
    90054, 241677, 163544, 147189, 146996, 83539, 266942, 137975, 146895, 103983, 92721, 147098,
    144487, 103827, 147267, 147286, 147113, 29002, 266072, 85939, 3496, 146976, 137705, 11740,
    137536, 145815, 132273, 271277, 99720, 332916, 89485, 65119, 104801, 24321, 100280, 85590,
    65157, 65173, 147036, 64889, 138015, 147225, 166014, 147082, 144873, 241259, 101565, 83503,
    2071, 219796, 147139, 147174, 121466, 131971, 127792, 65561, 121176, 24534, 90154, 25535,
    189028, 147526, 76746, 147541, 147376, 105260, 57415, 90223, 93835, 224978, 202536, 134272,
    129650, 138956, 105582, 67076, 66220, 147414, 4133, 24715, 105601, 303815, 32099, 145738,
    84012, 127933, 100009, 49980, 88959, 89594, 2056, 226728, 11813, 131193, 147331, 130342,
    147487, 56616, 258552, 87448, 85967, 92891, 191886, 147504, 147795, 121623, 253181, 147827,
    293626, 147564, 153783, 195458, 260888, 165630, 67858, 146009, 243896, 25711, 43871, 220232,
    12701, 166388, 159272, 148153, 53194, 144757, 38906, 3063, 52078, 78585, 148310, 294999,
    340116, 191751, 112897, 147717, 68201, 122622, 192210, 339819, 89853, 36464, 170837, 29317,
    24856, 94046, 14006, 67398, 33820, 145599, 57594, 105860, 99060, 57607, 103017, 25071, 160557,
    11700, 43182, 220107, 181518, 64963, 243511, 38698, 42388, 102941, 147823, 252873, 249303,
    93691, 13275, 163511, 58776, 186190, 155931, 32319, 147584, 147600, 93089, 147939, 36365,
    147983, 32419, 148025, 183325, 138869, 138617, 90266, 83942, 148044, 154334, 177578, 148092,
    36089, 202692, 112795, 105501, 148137, 42727, 249437, 201486, 240439, 177415, 67230, 89047,
    315155, 24799, 170860, 220338, 317303, 93327, 257383, 105704, 78711, 138770, 138793, 305931,
    240258, 248801, 122810, 198093, 297553, 104043, 30546, 93410, 100081, 340020, 67571, 222292,
    191890, 237783, 66735, 237125, 242365, 93087, 13400, 122229, 198247, 352706, 143349, 148265,
    148278, 42501, 148288, 66884, 128402, 43531, 171576, 148330, 207547, 156684, 115700, 253518,
    90484, 156816, 250336, 148371, 352503, 148409, 148431, 319158, 340923, 184958, 94353, 311134,
    233042, 203969, 148457, 84435, 154532, 84460, 216462, 259041, 107208, 340315, 363162, 309437,
    261001, 84493, 148700, 224115, 148757, 210319, 227400, 107339, 5428, 148928, 16417, 148991,
    139696, 352920, 148992, 52241, 339255, 216791, 149110, 253939, 208132, 216803, 247703, 36611,
    149135, 149148, 178386, 149184, 355708, 225259, 244496, 330507, 116795, 238731, 81718, 167720,
    161180, 163764, 190514, 327719, 116931, 149388, 162074, 157216, 322253, 94756, 333418, 94807,
    363373, 321553, 149546, 132630, 295481, 333945, 339389, 160156, 244728]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [157352, 134383, 359510, 204411, 140089, 128700, 149626, 290497, 81814, 307830, 95316, 331542,
    143553, 140217, 146188, 311170, 289467, 312331, 280312, 149721, 149735, 208513, 193479,
    217250, 157541, 345138, 146413, 38242, 305398, 208531, 149823, 149830, 71674, 350423, 157674,
    301031, 134693, 359991, 39823, 17877, 149929, 140403, 71820, 130660, 149951, 301102, 84803,
    71890, 274948, 135595, 140502, 145113, 18086, 150057, 132848, 162185, 345191, 305768, 124197,
    150111, 145175, 179093, 324532, 72265, 323140, 322480, 328958, 39851, 150281, 150303, 258082,
    84915, 150316, 150326, 124452, 228677, 79472, 299462, 316525, 344839, 150377, 183439, 194045,
    35110, 337231, 150419, 150454, 150479, 18709, 268952, 104082, 35160, 212905, 235363, 228835,
    150540, 150559, 153854, 280706, 73039, 179617, 310647, 8123, 19094, 352597, 61204, 228933,
    312813, 150643, 150671, 202992, 150681, 150700, 282225, 225509, 168804, 73133, 294433, 35449,
    134459, 81946, 213114, 150869, 125557, 150895, 168966, 162291, 232308, 141493, 150938, 333428,
    258354, 336596, 286331, 97040, 158733, 331735, 141651, 150985, 135809, 135836, 53806, 317901,
    349719, 345300, 310685, 33266, 151067, 279575, 151076, 61986, 230446, 340679, 319736, 62087,
    345329, 229355, 229367, 264782, 246141, 250067, 199310, 130853, 229387, 180280, 20367, 151178,
    151194, 141984, 345358, 239773, 74049, 53854, 133256, 151296, 151324, 361462, 151341, 21244,
    151365, 151423, 345422, 230544, 21403, 299163, 151587, 151610, 151654, 151664, 29648, 223362,
    151693, 142481, 225828, 108978, 319256, 345438, 21921, 304886, 126726, 151846, 181265, 48056,
    221384, 142949, 75321, 151897, 229922]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [54794, 9082, 27443, 82019, 67, 75431, 34149, 261383, 9128, 22299, 52737, 75450, 155136, 75514,
    157, 144226, 63128, 91359, 123, 27492, 248673, 9184, 119899, 27935, 50213, 100680, 100726,
    83109, 33626, 54892, 75795, 22782, 22829, 40330, 82148, 9278, 83096, 127293, 113773, 52923,
    63212, 226087, 262251, 22854, 63890, 63647, 34282, 89277, 155097, 50779, 224046, 9836, 252551,
    232500, 28031, 9671, 242850, 55186, 211753, 86773, 146693, 159339, 76787, 55649, 172827,
    75594, 23089, 33854, 718, 171012, 100975, 23284, 86888, 82168, 37977, 40419, 56116, 80758,
    37894, 98588, 85895, 64504, 85539, 86017, 80506, 184853, 314637, 211795, 88723, 136676, 81034,
    30129, 23380, 87103, 64038, 76628, 206013, 64074, 31465, 120372, 91002, 224414, 153760, 29039,
    12918, 185204, 1591, 63939, 159018, 91768, 49649, 120403, 64192, 80812, 34522, 134200, 258190,
    223582, 176434, 64816, 219719, 181486, 65075, 155617, 56330, 100398, 145863, 271310, 145833,
    127501, 64945, 39290, 258657, 101779, 53153, 119213, 25731, 134313, 131202, 29310, 173962,
    93297, 166548, 42941, 216097, 68895, 263009, 32164, 100862, 249240, 30162, 219928, 64591,
    77965, 34542, 82529, 98789, 93510, 11582, 306105, 66518, 90990, 83660, 31883, 317426, 48651,
    65920, 336457, 24417, 91984, 137788, 121093, 109787, 12396, 153756, 28284, 38873, 243353,
    137579, 15188, 92944, 40503, 67660, 67708, 66708, 66787, 261906, 37696, 203416, 144798, 34589,
    106183, 211329, 131426, 216034, 67905, 128457, 3869, 184258, 207480, 225045, 219861, 83957,
    253324, 68130, 130097, 211371, 297668, 36422, 278001, 78619, 226686, 114808, 123191, 266753,
    315181, 67302, 66351, 67315, 14979, 287346, 77786, 207313, 148233, 216114, 77121, 287478,
    285565, 306347, 69749, 207945, 148855, 116507, 171879, 280164, 267987, 208152, 216828, 70410,
    212278, 355720, 247742, 79105, 254008, 116920, 5828, 84608, 139910, 32788, 44701, 216974,
    341504, 236375, 182363, 45279, 276905, 157914, 84831, 140767, 146608, 46012, 346593, 273975,
    212956, 234101, 46408, 326318, 85007, 86231, 19761, 36874, 296017, 130827, 141747, 61736,
    360765, 256837, 9025, 62639, 129205]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [63091, 80192, 35272, 9089, 27708, 37273, 37582, 154016, 219515, 256239, 86275, 9756, 63142,
    222135, 34888, 229976, 52543, 31439, 248706, 192084, 75774, 75822, 22724, 9711, 48394, 55671,
    182999, 10788, 192105, 152766, 34963, 326451, 203450, 211406, 153973, 202227, 75644, 63319,
    395, 37326, 22556, 131672, 54034, 76223, 64181, 64399, 237880, 38435, 195259, 80821, 65066,
    12061, 93498, 37908, 93885, 78459, 13702, 153020, 166641, 193115, 79129, 204758, 84864,
    132976, 61049, 340091, 282706, 33197]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63091, 9089, 27708, 37582, 75679, 75996, 154016, 219515, 99581, 256239, 27483, 63142, 163380,
    229976, 9756, 222135, 9925, 34250, 64147, 248706, 182999, 75822, 395, 9711, 48386, 28756,
    64805, 77973, 12061, 57760, 170692, 2619, 211406, 114956, 109534, 22556, 63510, 131672, 54034,
    76223, 248898, 131120, 64181, 241041, 64399, 64554, 195259, 80821, 65066, 93498, 200826,
    188707, 38980, 57331, 68602, 165672, 78459, 28633, 193109, 79129, 84864, 335320, 61049, 79793,
    325678, 325090, 282706, 187701, 33197]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 35272, 114049, 88, 9089, 154016, 22724, 27483, 229976, 256239, 222135, 129869, 261767,
    91678, 100922, 34888, 22786, 109979, 395, 22556, 9711, 48386, 248706, 28756, 77973, 211406,
    22599, 131672, 76223, 131120, 241041, 38435, 65066, 154236, 155662, 147461, 263431, 316209,
    93885, 165672, 13670, 53503, 192027, 28633, 14927, 153020, 32538, 77715, 166641, 114956,
    154588, 118995, 222923, 141120, 79807, 282706]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [50685, 80192, 35272, 75404, 15, 40269, 22345, 37273, 154016, 86275, 129869, 196712, 261767,
    100922, 31865, 222135, 34888, 22724, 34250, 52543, 55671, 64399, 192084, 192105, 152766,
    202227, 75644, 63319, 34230, 83442, 31808, 237880, 10788, 93532, 64870, 37908, 163582, 105159,
    93885, 165691, 13670, 53503, 200415, 153020, 32538, 166641, 181853, 208027, 118995, 213882,
    79129, 204758, 84864, 61049]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [15, 54794, 40279, 75431, 9089, 9128, 157, 75450, 52737, 126996, 63126, 27492, 40813, 27483,
    100678, 9184, 33618, 40330, 22782, 22829, 100726, 113773, 91429, 163380, 82148, 89215, 83096,
    232500, 153148, 86775, 50779, 54892, 248673, 23091, 75996, 118891, 63212, 229976, 164436,
    91541, 27970, 63647, 240161, 9671, 154016, 256239, 34250, 28031, 99581, 41029, 52923, 22556,
    395, 33584, 63510, 242850, 89532, 172827, 48386, 258190, 63875, 32164, 248898, 85539, 91719,
    64442, 64591, 131715, 30129, 49892, 76223, 76567, 31808, 82168, 86017, 718, 89404, 98588,
    76787, 28416, 23284, 241041, 223611, 120372, 83644, 1709, 2619, 224414, 31281, 80758, 171012,
    131761, 38741, 55649, 85895, 28756, 80608, 188859, 155648, 283005, 173431, 128108, 153760,
    154138, 42941, 114956, 263009, 82699, 1591, 23380, 127444, 248706, 154080, 85570, 64816,
    219719, 28786, 65066, 65075, 34542, 65130, 154213, 154175, 65312, 56820, 322021, 154117,
    103540, 263431, 65921, 13068, 57211, 67660, 186199, 226445, 90236, 250529, 249499, 197901,
    13512, 101778, 203357, 265789, 171554, 28633, 14932, 93297, 166548, 67302, 14979, 287346,
    68460, 77121, 53922, 48436, 131672, 56116, 81034, 131120, 1499, 64038, 76628, 80812, 86677,
    93510, 155617, 64906, 65273, 11582, 30395, 48651, 163144, 40503, 66677, 67670, 67708, 66710,
    147570, 121653, 155951, 163102, 66787, 57331, 192341, 143377, 339088, 101310, 4605, 147988,
    161711, 24599, 67881, 3869, 184258, 49992, 148112, 53447, 253268, 219861, 49740, 123066,
    89836, 192027, 81516, 123191, 315181, 66351, 190160, 94067, 154422, 32604, 58676, 184277,
    253458, 90458, 69014, 139029, 69087, 162789, 156855, 216440, 154547, 154588, 69749, 171879,
    44349, 267948, 273239, 280164, 212279, 85769, 70421, 154697, 306508, 310573, 212678, 157914,
    245021, 46012, 346046, 346593, 319559, 60592, 96255, 259913, 60933, 223096, 125156, 349692,
    200606, 323180, 19404, 283944, 196497, 125592, 79793, 19761, 97008, 325678, 325090, 282706,
    152678, 261174, 141747, 61782]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [82033, 82019, 34149, 63091, 27443, 123, 75514, 27935, 67, 50730, 222135, 9925, 91359, 153108,
    226087, 75594, 119899, 34282, 63890, 22854, 75795, 27959, 55025, 9756, 249175, 75679, 155097,
    176434, 170692, 37894, 64504, 206013, 31358, 182999, 37977, 64805, 12061, 93498, 29039,
    223414, 211406, 216097, 64147, 23810, 100975, 1087, 64181, 86888, 64074, 31465, 207053, 51373,
    82529, 11473, 145863, 66518, 90988, 57760, 31883, 65898, 317426, 66576, 137788, 261906,
    258657, 68602, 134313, 131202, 278001, 29310, 207313, 148233, 12926, 167047, 348676, 193109,
    254008, 140767, 86231, 150904]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [82033, 63091, 127016, 50730, 244, 75679, 27959, 9925, 134825, 226087, 127421, 75594, 55025,
    153108, 27573, 75795, 22505, 731, 103435, 88723, 63766, 34862, 86888, 170692, 215723, 160897,
    210845, 338642, 64147, 1087, 120361, 31358, 182999, 176434, 145863, 181496, 88996, 68602,
    3042, 211406, 155205, 127973, 23810, 54061, 10479, 64192, 38773, 164580, 209160, 90988, 65898,
    317426, 175690, 57971, 156138, 84176, 258657, 207480, 68181, 211831, 216097, 40553, 30317,
    139055, 317505, 167047, 193109, 154766, 149709, 351779, 310662, 315063, 8212, 150904, 172396,
    183735, 97253]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [82033, 82019, 88, 127016, 50203, 9229, 244, 27959, 75679, 129402, 134825, 114049, 22505, 88723,
    143060, 188667, 27573, 82061, 153108, 119991, 129420, 164580, 103435, 160897, 155097, 184587,
    1087, 109979, 31358, 182999, 56270, 191834, 145833, 68602, 216097, 127973, 53990, 100922,
    54061, 82529, 253153, 275800, 90988, 317426, 88996, 84176, 192328, 258657, 131202, 211831,
    40553, 30317, 201742, 276572, 167047, 193109, 157139, 79105, 254008, 259943, 351779, 315063,
    141248, 339937, 172396, 183735]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [9082, 82019, 34149, 88, 155136, 170068, 27935, 82061, 22724, 34282, 119899, 22505, 114049,
    164360, 226087, 75594, 262251, 34492, 22854, 75795, 129869, 127313, 9711, 144462, 86888,
    37977, 155097, 159339, 63939, 100975, 1087, 109979, 31465, 176434, 262311, 29039, 145833,
    216097, 225997, 206013, 80506, 82529, 11473, 66495, 258424, 57760, 66576, 137788, 261906,
    203416, 258657, 93885, 67905, 53503, 131202, 42793, 32507, 278001, 226686, 29310, 138742,
    195406, 207313, 29358, 68895, 148233, 159659, 148658, 312141, 348676, 167610, 79105, 254008,
    116920, 84608, 335716, 152540, 273975, 261161, 86231, 150906, 97253, 9025]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 82019, 40279, 88, 75450, 22345, 157, 63128, 27483, 83096, 82150, 158865, 100680, 114049,
    119815, 76094, 22724, 48172, 129869, 50779, 34282, 9481, 86773, 129402, 52923, 88723, 22656,
    91541, 154016, 225997, 119991, 127313, 53922, 104232, 63647, 9671, 89273, 214916, 40313,
    164360, 155097, 243052, 158914, 31250, 103944, 188667, 34492, 38181, 9711, 159339, 76787,
    173172, 181330, 201537, 120372, 38435, 89404, 85895, 117835, 203561, 89532, 31808, 1591,
    27881, 120333, 23688, 23284, 206013, 32193, 241041, 128108, 279744, 30129, 159018, 144462,
    127573, 56270, 224414, 57808, 13068, 236296, 22786, 214998, 38741, 91927, 30059, 109979,
    28756, 52567, 89451, 1709, 303831, 30395, 120995, 65921, 153266, 183049, 132556, 122761,
    263009, 68460, 38711, 136676, 38921, 91013, 120403, 131120, 63804, 85570, 83644, 28794, 92530,
    34542, 28841, 265351, 41538, 165307, 56330, 103540, 137513, 230036, 145833, 137788, 34546,
    122082, 112446, 40503, 240386, 128261, 155947, 14493, 143381, 176944, 290670, 131202, 32505,
    28633, 14932, 34407, 77715, 67302, 190160, 236349, 94067, 14062, 34416, 284830, 4792, 201742,
    1559, 154080, 101121, 82529, 253153, 155648, 2286, 101457, 64910, 161293, 165346, 11187,
    14244, 135026, 13247, 138489, 145935, 122924, 203416, 106094, 4513, 93736, 339088, 203161,
    197901, 121710, 29176, 152208, 14703, 177618, 25731, 42681, 134313, 122451, 68130, 130097,
    258868, 42793, 67124, 152230, 78619, 138742, 152265, 77665, 25840, 68877, 207313, 154422,
    89873, 112999, 132193, 181870, 77121, 115015, 357942, 206652, 348214, 69749, 319329, 119368,
    182116, 278483, 280164, 339319, 247742, 175964, 162044, 154697, 5752, 79105, 254008, 16980,
    322226, 32788, 273453, 139962, 29456, 186862, 59385, 71127, 291700, 345512, 145078, 34653,
    71828, 343215, 290709, 95592, 140618, 290535, 46012, 124378, 152483, 60453, 82964, 346077,
    351949, 136388, 268935, 152540, 195887, 60592, 60616, 259943, 60933, 141205, 305584, 133008,
    363311, 298717, 235890, 141248, 19391, 19404, 152595, 283944, 218205, 86231, 8716, 179874,
    248357, 125590, 79807, 97008, 19820, 354578, 152678, 141593, 312855, 97253, 261174, 141747,
    292612]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [54794, 35272, 9082, 34149, 75431, 9128, 52737, 91429, 126996, 170068, 22854, 27935, 22505,
    113773, 23222, 83109, 229976, 118891, 119899, 40813, 22782, 197258, 131597, 91555, 226087,
    262251, 54892, 89215, 40330, 172827, 28031, 86822, 91719, 22829, 395, 718, 242897, 145361,
    75594, 75795, 242850, 49892, 249240, 86888, 134200, 120220, 282536, 42941, 33584, 22546,
    32164, 27840, 55966, 100862, 91678, 98588, 76223, 28416, 171012, 76628, 82168, 31465, 80506,
    35882, 2619, 173431, 262311, 154138, 14927, 68895, 181853, 34888, 56116, 80758, 63939, 81034,
    222215, 100922, 91802, 258190, 155617, 154236, 66495, 11582, 28204, 258424, 77014, 101310,
    147988, 154341, 219861, 49740, 266125, 226686, 13835, 123191, 81001, 93297, 287346, 29354,
    154588, 148658, 348676, 302204, 238681, 116920, 84608, 247793, 310573, 189649, 150906]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [63096, 54794, 75431, 52737, 50203, 126996, 163380, 127016, 52554, 22505, 9229, 33618, 158886,
    118891, 83109, 229976, 50850, 22782, 248673, 33521, 9978, 54892, 28031, 120393, 172827,
    100727, 244, 22829, 86822, 134201, 160450, 129420, 75996, 63510, 82168, 164580, 27492, 89215,
    395, 718, 31281, 49892, 1087, 55649, 258190, 33584, 22546, 153114, 242850, 131715, 63875,
    89328, 64591, 2619, 134177, 173431, 222404, 90236, 101778, 123191, 53005, 80758, 41119, 81034,
    203217, 54034, 10451, 76630, 159046, 92570, 11582, 307389, 76912, 232417, 226797, 88996,
    67672, 153187, 121653, 163102, 15377, 4605, 147988, 161711, 24599, 203357, 154341, 148112,
    301672, 29194, 53447, 121821, 14901, 81001, 287346, 114956, 175875, 154588, 267948, 238681,
    331454, 70421, 157139, 70623, 346046, 189649, 96251, 351779, 218017, 160393, 172292, 267164,
    339937, 325090, 332756, 183735]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [88365, 63096, 50685, 22287, 163380, 22562, 27545, 22398, 63115, 127016, 158886, 83109, 48185,
    22782, 229976, 9978, 119926, 244, 75996, 137333, 203609, 22821, 118891, 33558, 9229, 203549,
    242897, 131715, 111122, 120259, 120361, 282536, 307389, 129420, 22546, 31281, 127554, 159046,
    258424, 76912, 121330, 53005, 181853, 31107, 41119, 55966, 63961, 23863, 120618, 10451, 1087,
    10221, 89423, 51729, 65273, 249468, 226797, 121653, 122217, 15377, 90237, 301672, 29194,
    38895, 78440, 23807, 121821, 13835, 42903, 106702, 175858, 16129, 123616, 268291, 287994,
    346046]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [88365, 75431, 63096, 50685, 22287, 35272, 40269, 9082, 91472, 27935, 82203, 63115, 158886,
    9978, 86822, 22398, 52554, 33558, 129420, 34230, 120263, 31465, 127240, 244, 31107, 249240,
    83574, 120361, 282536, 22829, 33586, 203549, 28031, 51729, 53005, 181853, 145404, 137141,
    181310, 100975, 159046, 104602, 206423, 93599, 11582, 28204, 258424, 307389, 153312, 65778,
    226797, 147636, 121821, 13835, 287346, 68895, 16129, 259169, 331454, 84608, 247793, 132648,
    71096, 195812]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 40269, 9082, 35272, 82019, 75431, 34149, 9128, 88, 63115, 75450, 22345, 157, 63128, 91359,
    123, 91472, 27492, 83096, 158850, 82148, 114049, 119899, 100680, 22854, 27935, 145404, 113773,
    22829, 262251, 34282, 52923, 31107, 34888, 34230, 22724, 86773, 154016, 164360, 75795, 31135,
    75919, 33854, 89277, 86822, 131597, 242850, 197258, 91553, 100726, 9836, 155097, 100922,
    28031, 145361, 56044, 172827, 80506, 75594, 219473, 181310, 203561, 159339, 27881, 76787,
    120403, 76369, 31465, 302528, 23688, 243052, 1591, 249240, 100975, 219928, 30063, 206013,
    225997, 38711, 136676, 91678, 85895, 76628, 109979, 83442, 31808, 86888, 34522, 127573,
    120372, 282536, 144940, 173431, 128108, 145833, 236296, 127554, 63939, 100862, 30162, 64192,
    153576, 206423, 31545, 28204, 65328, 134177, 30394, 262311, 91984, 145843, 137797, 163582,
    105159, 200237, 14489, 78348, 312675, 121710, 28633, 32538, 28668, 77715, 81013, 68895, 14062,
    66430, 181853, 4792, 159659, 159018, 80812, 144462, 83574, 134200, 164855, 155662, 101457,
    64910, 188878, 93599, 28841, 11582, 306105, 258424, 120949, 25182, 144175, 90067, 279744,
    121052, 232797, 230036, 28528, 51853, 58013, 135026, 189058, 13247, 32294, 40501, 66677,
    67660, 128261, 145000, 67708, 289250, 152936, 152074, 203416, 4513, 190283, 93736, 136747,
    339088, 110112, 101306, 144798, 131426, 156232, 119203, 152160, 147636, 335488, 165691,
    128534, 340234, 154377, 131202, 78619, 226686, 13835, 123191, 152265, 34406, 77665, 81001,
    68877, 166641, 207313, 89873, 132193, 207350, 78815, 16129, 198619, 208099, 302204, 70414,
    355720, 331454, 100164, 84608, 146092, 71096, 71127, 146147, 186968, 45279, 299811, 264257,
    276905, 288089, 256981, 86133, 327335, 310048, 18414, 354448, 153417, 72791, 234101, 53731,
    326318, 172292, 283917, 141372, 86231, 19820, 19885, 141593, 49227, 97356]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [27443, 54794, 80192, 67, 75404, 27471, 37273, 50685, 202227, 52737, 35553, 131658, 31865,
    316209, 9333, 40330, 86275, 196712, 28417, 64504, 23550, 85411, 50779, 63319, 91768, 155275,
    224414, 33586, 171012, 100798, 155064, 41226, 237880, 87035, 65920, 109991, 92944, 37696,
    110064, 34589, 128457, 200415, 153020, 67298, 77121, 5828, 32788, 95651, 204758, 84864,
    296017, 97303, 305887]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [27443, 54794, 67, 27483, 52737, 33626, 54892, 158865, 23550, 127313, 86275, 131658, 38435,
    31865, 50779, 40330, 64504, 316209, 33586, 718, 56116, 91768, 171012, 28756, 82168, 258190,
    184853, 65075, 224414, 22786, 9671, 80758, 131120, 91802, 155064, 93532, 155617, 29039, 34589,
    219861, 200415, 25810, 153020, 266753, 67302, 42941, 287346, 181870, 77121, 115015, 148855,
    247742, 5828, 32788, 146608, 46012, 46408, 296017, 97303, 305887]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [75404, 22398, 27471, 27483, 50685, 202227, 40864, 30997, 129412, 9532, 127313, 86275, 9978,
    103944, 50779, 22786, 203549, 103782, 23550, 31865, 127335, 9922, 102539, 64496, 41226, 9333,
    33586, 120139, 31141, 31258, 91768, 10221, 173172, 38181, 38435, 51729, 224414, 112446, 53005,
    27647, 89532, 155275, 49872, 91802, 11516, 256253, 307389, 87035, 31903, 57808, 24417, 109991,
    159442, 110064, 67302, 114894, 284830, 201742, 77121, 330967, 32784, 273453, 197096, 46012,
    344128]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [80192, 153147, 75404, 170068, 27471, 9226, 50685, 27590, 22398, 29885, 40864, 30997, 176296,
    219410, 103429, 129412, 50779, 219515, 9978, 103782, 22786, 86275, 196712, 120139, 170104,
    31258, 102539, 64496, 41226, 9333, 91768, 28417, 23730, 64572, 237880, 23550, 91823, 31865,
    85411, 33586, 22599, 27647, 155275, 237265, 100798, 38181, 31482, 154175, 12067, 307389,
    102618, 87035, 41626, 31903, 109991, 13210, 37696, 110064, 39501, 34589, 114596, 261508,
    12729, 197096, 144640, 204758, 84864, 343397, 134498, 141669, 275604]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [15, 40279, 52519, 50203, 56, 27492, 127016, 52737, 90938, 40813, 22444, 163380, 257553, 129402,
    119991, 22484, 22505, 63254, 33632, 23091, 111873, 131568, 119926, 83109, 9229, 9240, 232091,
    53922, 75996, 109537, 33830, 31325, 89221, 82061, 127327, 88723, 38308, 229976, 118891,
    134124, 9671, 154042, 63535, 63462, 197617, 83253, 134825, 136167, 241970, 206914, 120111,
    33660, 181330, 224204, 31808, 243052, 154063, 64244, 235943, 120298, 127386, 10742, 31358,
    10604, 155529, 33584, 1036, 127421, 155292, 127444, 155478, 64382, 164607, 86858, 89094,
    134201, 83471, 86677, 184587, 131715, 203217, 155468, 49892, 89328, 10451, 111122, 89703,
    241041, 120393, 76618, 164580, 1591, 89404, 134159, 1087, 76758, 120618, 23275, 31281, 104472,
    56116, 127973, 28372, 100922, 134617, 76256, 80812, 1345, 82321, 51151, 161278, 266942,
    155625, 24321, 146881, 156095, 131672, 28756, 83644, 271277, 196195, 65130, 248766, 155637,
    155839, 42029, 65157, 23953, 155648, 2286, 261394, 147036, 65194, 155715, 130428, 281763,
    283005, 77204, 64752, 137587, 156042, 11517, 173348, 155856, 155711, 11540, 36156, 87158,
    82568, 256253, 54404, 207185, 31699, 120774, 165346, 76912, 2484, 128108, 137705, 137534,
    40368, 232797, 24437, 80696, 152012, 183224, 155593, 89110, 130486, 154080, 88974, 86983,
    86995, 152748, 65273, 312667, 12098, 155235, 243271, 144873, 267410, 77372, 2579, 2607,
    121386, 2619, 30395, 13048, 30100, 65921, 56925, 147139, 120707, 121042, 102906, 147002,
    155919, 330882, 90133, 90154, 258736, 66656, 88996, 67672, 248945, 240386, 115118, 153187,
    156138, 121653, 156149, 85636, 186190, 155951, 156186, 84176, 186199, 51925, 155337, 77583,
    128321, 36365, 105406, 4605, 301672, 48825, 53194, 112875, 90303, 24715, 42779, 41896, 155971,
    159373, 80882, 166129, 131926, 197950, 28505, 161623, 2683, 132255, 134981, 83704, 87436,
    242311, 156108, 181448, 147823, 25504, 283038, 92935, 252873, 249305, 138448, 40501, 77014,
    66094, 164059, 122147, 24576, 241336, 14417, 197023, 89786, 66800, 303751, 247220, 14628,
    58344, 2863, 122328, 258801, 166804, 101778, 145991, 67897, 57457, 83942, 121682, 25664,
    159534, 154341, 152208, 43576, 122383, 13597, 202692, 165704, 134272, 225787, 210001, 156288,
    128509, 156313, 290670, 129658, 159272, 253268, 303784, 153821, 29225, 4098, 78520, 253341,
    67023, 213810, 67078, 13702, 147414, 105592, 3063, 153294, 156383, 282509, 152253, 132506,
    14901, 89853, 14951, 138742, 156437, 122761, 110303, 114909, 118404, 24884, 32562, 4251,
    284622, 175858, 15089, 84389, 68460, 325508, 40553, 154422, 156003, 132207, 243847, 181881,
    102570, 39114, 32604, 133844, 67525, 25071, 115015, 25208, 152923, 135026, 131400, 122924,
    132008, 132409, 66826, 31957, 339088, 4544, 143243, 132041, 131430, 156233, 43531, 154320,
    135269, 156245, 91104, 43560, 148092, 106337, 78440, 154377, 166455, 67124, 51592, 122588,
    156592, 105634, 32485, 123066, 123078, 156389, 156636, 14932, 156650, 176675, 94042, 14979,
    132556, 240258, 221640, 191794, 112999, 216114, 114980, 77104, 77121, 67599, 156700, 333557,
    90467, 156764, 156771, 291102, 139029, 139055, 156816, 291122, 339114, 148411, 192513, 348083,
    192531, 300367, 340923, 148457, 345752, 329348, 154521, 285371, 241755, 156890, 340798,
    212013, 69400, 266424, 330810, 156931, 358699, 222762, 161346, 207806, 242733, 227266, 352860,
    354960, 139454, 139477, 154540, 69596, 357942, 287470, 345822, 306322, 49774, 174052, 204106,
    69749, 69768]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [322097, 345826, 282562, 204168, 266852, 313377, 107237, 348241, 346249, 224513, 139570, 238637,
    182029, 157030, 184387, 216637, 263741, 315331, 192883, 208011, 157062, 320308, 157078, 16467,
    113199, 227499, 157116, 216723, 272606, 315353, 172939, 78999, 345917, 322161, 328030, 355683,
    167464, 345944, 149184, 91235, 238731, 16849, 149273, 363925, 238795, 301722, 149292, 342917,
    149306, 157132, 149356, 332588, 157139, 167720, 190514, 345981, 157184, 139865, 186642, 84602,
    36669, 331042, 5761, 79105, 364232, 139877, 17000, 227912, 257307, 32788, 32808, 157274,
    213885, 280265, 139962, 157286, 100514, 278557, 272404, 189345, 134345, 123359, 186775, 79216,
    123404, 340047, 356666, 256593, 149600, 152357, 268141, 289425, 143557, 270557, 357775,
    268254, 157446, 146188, 84735, 310573, 238962, 238977, 132741, 123660, 123676, 157462, 307886,
    71478, 313449, 273591, 287892, 157641, 302276, 360401, 172011, 123922, 321694, 322365, 157706,
    259517, 280436, 232100, 345172, 330663, 183423, 178997, 157802, 124074, 54705, 157823, 54733,
    150057, 157914, 348100, 305768, 157942, 140675, 157958, 290253, 191455, 124298, 193935,
    287121, 158086, 346046, 289757, 158106, 132969, 26695, 158118, 158136, 29562, 245315, 140837,
    124533, 344839, 135630, 286002, 264306, 268820, 136345, 136828, 124735, 158204, 152453,
    158224, 136837, 248177, 200536, 319559, 360631, 124803, 140976, 346077, 96180, 96199, 60592,
    270830, 158336, 158374, 346125, 146630, 154874, 18888, 345232, 8035, 236468, 283786, 73039,
    351779, 345633, 125156, 158412, 295922, 279693, 33046, 224622, 158444, 133036, 96703, 158489,
    264409, 158511, 158515, 295986, 125311, 33104, 275539, 19404, 158607, 125392, 8529, 162269,
    146307, 34680, 267164, 357594, 35449, 196904]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [27437, 54794, 82033, 9089, 257019, 75479, 27483, 37563, 90898, 54842, 9171, 221447, 80345,
    34204, 126996, 50779, 54892, 244, 242779, 22782, 22641, 33536, 158867, 89215, 75679, 52933,
    33618, 83096, 433, 232500, 83220, 9967, 103435, 33740, 75701, 63510, 27573, 34213, 55062, 395,
    22556, 160897, 41029, 91429, 143060, 10479, 52554, 210845, 91541, 155205, 120092, 550, 153148,
    146719, 99581, 242925, 31308, 54061, 35349, 275261, 161222, 30129, 54034, 75969, 82168, 64591,
    77168, 81034, 131120, 250418, 91719, 91802, 185122, 258190, 144745, 223611, 182999, 89628,
    197358, 248898, 64161, 76844, 112316, 34326, 120361, 52817, 119076, 29860, 48436, 76781, 1009,
    38925, 38487, 131761, 120450, 23414, 272805, 65066, 113853, 92570, 188859, 265351, 163544,
    103451, 89532, 56210, 80774, 38741, 248706, 23284, 64356, 85539, 89609, 165185, 159074,
    236818, 209160, 215323, 90988, 162704, 144487, 50361, 241265, 39279, 57211, 147939, 120249,
    77162, 34862, 80799, 175468, 55649, 55863, 1499, 103944, 76630, 76823, 85574, 156029, 137625,
    312998, 65312, 103827, 147121, 13068, 181496, 102941, 147504, 76746, 93691, 198212, 147570,
    267394, 192328, 192349, 66884, 195458, 161711, 24599, 191990, 144554, 87595, 257383, 105704,
    68330, 114956, 67398, 94053, 80758, 53990, 100865, 154236, 104801, 243291, 56820, 170692,
    103855, 262294, 317426, 241677, 191834, 134177, 11740, 145813, 56485, 66608, 163144, 159226,
    58742, 92918, 190248, 252356, 92998, 58082, 67708, 153783, 58119, 57292, 192147, 163102,
    147888, 13390, 39456, 14594, 101310, 202612, 93835, 90236, 284418, 224366, 278700, 67858,
    68602, 67881, 146009, 58486, 243896, 202536, 39557, 52849, 314582, 122439, 138958, 49740,
    105582, 78560, 137883, 148310, 34001, 89836, 222056, 84306, 170494, 93327, 105693, 93347,
    190160, 138793, 136761, 68360, 276356, 145738, 263009, 127933, 153973, 24244, 256398, 69014,
    253510, 162803, 184958, 233042, 304006, 43912, 331394, 15778, 159914, 5024, 276572, 154547,
    216462, 317505, 309437, 300723, 285612, 198489, 192748, 343089, 308949, 171826, 161133, 16442,
    192934, 249732, 339255, 356858, 320781, 280164, 193109, 100501, 85769, 70421, 161180, 154697,
    182217, 213871, 155386, 82841, 94807, 70666, 139950, 244615, 132630, 339389, 29492, 95273,
    241611, 71707, 129801, 149951, 84803, 71890, 350642, 204708, 36748, 179093, 196320, 309159,
    305489, 290535, 161514, 351952, 96255, 239291, 150559, 245697, 8123, 162245, 213025, 46574,
    73133, 330777]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [246893, 75431, 63091, 34183, 30943, 63126, 9184, 157, 160450, 240161, 100726, 40330, 9704,
    248673, 164436, 27970, 242850, 27959, 158934, 86775, 120010, 103498, 120493, 100700, 111949,
    28031, 718, 256239, 64192, 76567, 326487, 100981, 82148, 172728, 55025, 28351, 55619, 23127,
    64074, 38773, 135145, 33761, 68181, 63212, 52923, 85375, 63404, 75930, 48386, 23810, 231722,
    120372, 1709, 219736, 65075, 137942, 93567, 11582, 154117, 175690, 215723, 57971, 32319,
    90189, 258657, 32419, 224978, 165742, 165773, 202712, 83978, 32103, 248801, 68895, 68473,
    30317, 88598, 259041, 238802, 140105, 183395, 149709, 245021, 354086, 18409, 72515, 35110,
    223096, 353813, 310662, 323180, 141367]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9066]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [246893, 30943, 9184, 126979, 33521, 54903, 50850, 54994, 164235, 158886, 51095, 152990, 9704,
    100727, 129930, 29925, 99642, 119967, 326487, 100700, 85327, 158934, 120592, 219629, 10909,
    120999, 48416, 111949, 55102, 10851, 64192, 159046, 172728, 75930, 76552, 136687, 63817,
    32193, 38773, 181481, 120981, 134225, 135145, 222404, 33761, 161800, 27606, 63404, 134585,
    51675, 159018, 23863, 109979, 31370, 1709, 101121, 82545, 53268, 161609, 92118, 175690,
    121414, 137513, 122067, 13251, 3665, 92385, 3780, 105461, 224978, 43871, 192204, 278043,
    161322, 25747, 129536, 13802, 236349, 201742, 159788, 78883, 5548, 348687, 327694, 280242,
    289313, 183395, 123616, 7261, 140855, 286029, 302915, 259943, 248288, 354499, 125144, 314789,
    61418, 362662, 141367]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [246893, 75431, 34183, 30943, 63126, 9184, 222126, 160450, 33521, 157, 158886, 100727, 51095,
    27970, 248673, 246952, 86775, 242850, 40330, 27959, 10909, 114049, 120010, 104126, 111949,
    28031, 256239, 37894, 28416, 76567, 188667, 120493, 82148, 85375, 718, 28351, 76552, 41119,
    160557, 99720, 146976, 154138, 145833, 226797, 222404, 52923, 63404, 109979, 231722, 1709,
    101121, 159046, 219736, 82545, 253153, 11582, 93089, 15377, 32419, 3869, 87566, 219861,
    202712, 81495, 13802, 161727, 32103, 236349, 68473, 30317, 201742, 325896, 159788, 259045,
    306508, 183395, 149709, 123616, 245021, 35110, 259943, 223096, 141248, 196497]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [27437, 30942, 82033, 75479, 27483, 126979, 158853, 90902, 9171, 33521, 164235, 80345, 34204,
    119843, 126996, 33583, 100700, 22641, 152990, 54892, 158867, 54903, 242779, 22782, 75679,
    89215, 52933, 201534, 99642, 232500, 433, 63441, 103435, 129930, 172728, 83220, 302062, 54994,
    51095, 75701, 22556, 163059, 63510, 215000, 85525, 163403, 89273, 48171, 27573, 91429, 275261,
    41029, 9912, 155205, 143060, 29925, 120092, 550, 158997, 153148, 35355, 560, 1265, 100865,
    145514, 185122, 55317, 99581, 64192, 175567, 258190, 158934, 54034, 54061, 10479, 64161,
    91802, 161222, 182999, 75930, 77168, 120592, 55743, 163075, 34326, 326487, 33740, 30129,
    101105, 219629, 248898, 131120, 75969, 120361, 12068, 55102, 77162, 76552, 136687, 38921,
    81034, 112316, 10909, 64297, 263223, 163414, 65066, 117920, 265351, 48416, 220077, 163545,
    53988, 89532, 38487, 197358, 64493, 23863, 175468, 38741, 63829, 38604, 31622, 184616, 32193,
    85539, 91719, 82168, 86959, 102585, 159046, 137973, 312998, 138015, 215323, 90988, 151986,
    120249, 48436, 1572, 98518, 241192, 80799, 55863, 1499, 103948, 63817, 76246, 76836, 120378,
    101121, 92035, 82545, 154213, 41501, 104602, 93567, 147045, 200876, 81139, 65312, 209160,
    226338, 144487, 175690, 134225, 11736, 163501, 56485, 56506, 135145, 190248, 185967, 93691,
    13250, 198212, 222404, 159481, 191919, 184220, 215818, 148278, 148289, 266104, 146009, 161322,
    191990, 219880, 161800, 41915, 77680, 36099, 105704, 68330, 77786, 63404, 28351, 134585, 1009,
    51675, 63961, 76348, 31588, 64038, 23284, 109979, 161567, 181481, 89609, 156029, 335227,
    184911, 215287, 185238, 161609, 56366, 191834, 65913, 121414, 134177, 195309, 226376, 137513,
    183582, 121064, 122067, 306176, 252356, 92977, 266089, 297703, 290807, 105233, 67708, 58119,
    147888, 40522, 267394, 92349, 101717, 192328, 192349, 130534, 3665, 92385, 113885, 68528,
    24599, 105461, 68602, 159504, 33761, 223621, 58486, 166346, 166859, 52849, 192204, 314582,
    138958, 119774, 49740, 130111, 105582, 129536, 14848, 78560, 34001, 166957, 171596, 183673,
    317303, 77667, 81520, 156487, 105693, 190160, 159622, 68360, 90393, 68895, 263009, 25939,
    59103, 43025, 160697, 99060, 201742, 77916, 184958, 296849, 78883, 15752, 139304, 156987,
    347691, 265500, 198489, 192748, 343089, 278758, 16442, 5548, 192934, 273332, 85769, 327694,
    70421, 154697, 174345, 280242, 244615, 355336, 163827, 70780, 289313, 340520, 320910, 59435,
    140185, 71397, 241611, 123616, 71707, 146204, 140403, 45620, 7261, 259681, 87986, 225443,
    168239, 196320, 309159, 305489, 290535, 161514, 193988, 217780, 187405, 140855, 302915, 72645,
    72705, 152838, 96251, 259943, 345704, 194140, 314789, 61382, 61418, 184088, 50504, 46574,
    161532, 264510, 152595, 141367]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [9066]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9064]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [88365, 40269, 127113, 63224, 50779, 244, 275272, 119900, 214887, 50850, 100727, 11089, 129470,
    30956, 9512, 76592, 1671, 165185, 309559, 162404, 9470, 183534, 64632, 2153, 266018, 64504,
    176346, 234884, 159388, 80843, 120751, 137436, 185259, 220338, 59056, 131708, 127292, 119967,
    27606, 103498, 104450, 119582, 160557, 32222, 53070, 53270, 81372, 161671, 147506, 15221,
    31927, 160645, 148110, 144548, 13802, 251166, 236349, 54197, 233035, 5098, 350056, 184339,
    183078, 274552, 52290, 182336, 99290, 242087, 134748, 18126]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [9089, 257019, 119900, 50850, 275272, 50779, 63224, 244, 9512, 100727, 91541, 85327, 158886,
    29860, 265294, 119967, 27606, 111949, 99666, 165185, 159088, 50361, 55062, 80774, 159018,
    64632, 10851, 2153, 226036, 120451, 173144, 23414, 38534, 104801, 303831, 120751, 39279,
    13068, 147504, 76746, 103498, 120624, 34862, 164202, 160557, 32222, 53268, 103855, 241265,
    145813, 161671, 77039, 132451, 130082, 202536, 263403, 128563, 144548, 338082, 13802, 236349,
    281502, 127933, 309437, 16709, 161180, 274552, 178619, 152319, 183395, 254556, 286029, 213025,
    125523]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22287, 27437, 30942, 40269, 246893, 75477, 127063, 158853, 33521, 9171, 126979, 164235, 119843,
    119900, 54903, 152990, 127113, 100727, 244, 22782, 201534, 75679, 63224, 200158, 89215, 433,
    9512, 129930, 55341, 302062, 155205, 54994, 51095, 127082, 275272, 63494, 120092, 163280,
    215000, 86650, 491, 22546, 35524, 170001, 120010, 75535, 266018, 38340, 158934, 75930, 85525,
    27606, 55102, 1671, 185122, 272801, 31370, 119967, 52555, 111949, 28351, 155264, 10479, 1265,
    206071, 182999, 76552, 101105, 10851, 1486, 112306, 10909, 234884, 85919, 185141, 265294,
    63404, 38711, 120592, 27881, 28064, 161567, 35840, 34484, 120470, 120361, 55317, 279735,
    127292, 134585, 136687, 55743, 219629, 23863, 248898, 103948, 38604, 32193, 117897, 120751,
    162404, 48416, 41098, 155257, 51675, 53988, 120624, 1572, 120323, 55747, 64493, 175468, 64632,
    127461, 76246, 120544, 226036, 163414, 156029, 159046, 11523, 159088, 328365, 50451, 151986,
    215752, 226510, 120249, 48436, 76781, 103455, 120434, 76223, 63961, 241192, 2153, 63817,
    31584, 31444, 183173, 85539, 185173, 120378, 98629, 170409, 160557, 181481, 159388, 321451,
    92075, 196981, 32222, 184911, 111108, 137436, 57697, 127753, 258194, 56382, 134225, 39279,
    226555, 11740, 185533, 155555, 51815, 121064, 131985, 105952, 340900, 161671, 147506, 15188,
    34990, 192134, 92945, 13251, 105233, 51972, 189136, 266104, 263403, 3049, 41915, 220338,
    77667, 57521, 59103, 54197, 128643, 9470, 252685, 80553, 159018, 104450, 1222, 76369, 109979,
    184616, 185424, 101121, 137641, 3293, 100280, 104602, 176383, 53070, 53270, 81202, 65851,
    261735, 82609, 134177, 13032, 137513, 56908, 166171, 235533, 56485, 247414, 191861, 77487,
    115032, 159429, 206437, 127861, 31927, 25622, 147888, 159481, 15369, 267394, 14493, 192349,
    130534, 138138, 191919, 184220, 3665, 93775, 92385, 67772, 78360, 66884, 3780, 159504, 181778,
    135049, 25723, 220234, 134295, 68709, 192204, 129667, 122451, 249393, 67000, 127893, 144410,
    129536, 128563, 105605, 14848, 68252, 338082, 13802, 171596, 183673, 132155, 170876, 13877,
    177148, 25871, 156487, 15492, 115502, 224392, 43873, 306228, 159622, 122810, 236349, 52995,
    159302, 43025, 14105, 201742, 121904, 128672, 123312, 159648, 160733, 192424, 159721, 139063,
    207613, 238390, 296840, 159817, 297822, 320734, 350056, 184339, 184764, 315290, 346260,
    282945, 300444, 287652, 273332, 233425, 247775, 103077, 178565, 274552, 208248, 160121,
    160137, 241815, 160182, 183395, 182336, 190742, 123616, 45554, 146204, 140403, 7261, 259681,
    87986, 242087, 134748, 309159, 305489, 290535, 60348, 124653, 286029, 302915, 262507, 179319,
    72645, 152838, 79541, 276166, 104082, 96251, 259943, 160293, 60957, 125078, 356714, 179616,
    35169, 125144, 199079, 50504, 265586, 160393, 230350, 125465, 152595, 125523]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [82033, 90902, 27483, 88, 80345, 242779, 34204, 91380, 52933, 54892, 214887, 27573, 91429,
    153148, 99642, 275261, 77162, 258190, 114049, 158886, 85327, 89273, 91802, 230647, 126996,
    33583, 158867, 75701, 41029, 38487, 1499, 89133, 161222, 1709, 282984, 54034, 54061, 38741,
    55863, 263223, 23414, 24313, 138015, 147045, 12068, 81139, 13068, 87566, 68330, 41119, 89532,
    38921, 131120, 64038, 55352, 137973, 41516, 303831, 117920, 215287, 103855, 102698, 15221,
    185967, 266089, 76746, 147376, 148265, 148278, 223621, 132451, 58486, 78459, 53501, 49740,
    105582, 68360, 114956, 94341, 184958, 154697, 244615, 70780, 71397, 71707, 134693, 161514,
    254556, 217780, 187405, 184088, 161532, 323175]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [88365, 90902, 80345, 82033, 27483, 34204, 127033, 120116, 91429, 153148, 214887, 560, 40940,
    163403, 89273, 99581, 51153, 230647, 158867, 1499, 161222, 120165, 51084, 54061, 38741, 23683,
    263223, 89133, 120490, 92035, 41501, 12068, 81139, 185259, 59056, 68330, 127544, 76592, 38487,
    183534, 38732, 131120, 104532, 55863, 55352, 137973, 147045, 117920, 215287, 207204, 166076,
    15221, 185967, 93691, 148278, 189167, 58486, 272879, 78459, 341681, 146036, 253144, 251166,
    272881, 68360, 77902, 77916, 94341, 184958, 278758, 182226, 163807, 70780, 52290, 315502,
    359935, 197113, 71707, 160201, 134693, 350395, 161514, 254556]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [88365, 32, 63096, 90902, 22345, 127033, 120116, 214887, 9863, 127240, 9420, 129387, 104162,
    158886, 158867, 163403, 120259, 120165, 31061, 111538, 137183, 109638, 51153, 160508, 23132,
    10048, 11003, 27900, 10574, 89133, 120490, 159174, 248775, 177476, 231172, 75876, 183534,
    38732, 80795, 38753, 104532, 10221, 23683, 89423, 2255, 119751, 28867, 207204, 275842, 15221,
    185967, 32292, 122121, 290807, 87566, 14791, 24643, 118305, 41873, 251166, 160697, 77902,
    32615, 160752, 278758, 139619, 182226, 160201, 124086, 124399]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [63096, 90922, 90902, 27483, 22345, 9420, 127033, 129420, 120116, 214887, 9863, 158886, 127240,
    31061, 114049, 89273, 120259, 120165, 75701, 111538, 137183, 9978, 231172, 75876, 160508,
    10048, 282984, 203549, 262251, 38741, 104532, 23683, 89423, 10574, 120490, 23414, 24313,
    147047, 159174, 275842, 118305, 260689, 76592, 170980, 41119, 89532, 135068, 131120, 10221,
    23600, 164632, 65069, 41516, 303831, 215287, 28867, 130475, 13068, 132269, 15221, 98911,
    132438, 43871, 171416, 121770, 129690, 303815, 48840, 32615, 160752, 69087, 253812, 139619,
    204329, 359935, 71397, 160201, 134693, 316495, 287994, 124086, 349534, 345191, 254556, 245208,
    217780, 268791, 161034, 187405, 284450, 146294, 258334]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [22287, 27437, 30943, 246893, 75477, 88, 27483, 90898, 33521, 9171, 164235, 104126, 119843,
    158886, 22782, 244, 33536, 85327, 63224, 89215, 246952, 91380, 100727, 83096, 114049, 433,
    52933, 33740, 129420, 111949, 83162, 38340, 22546, 89273, 29925, 154016, 86650, 131347, 491,
    35283, 76003, 223611, 10479, 258190, 346199, 27881, 120323, 120361, 55102, 35524, 10851, 1265,
    34492, 127573, 159018, 112316, 10909, 303371, 27606, 77162, 1572, 41119, 38487, 89548, 86870,
    38741, 31334, 103948, 32193, 23414, 31370, 103451, 38711, 38921, 38604, 226036, 161567, 24313,
    1709, 104801, 282984, 120995, 76773, 89532, 64493, 23863, 131120, 109979, 89609, 156019,
    159046, 99720, 335227, 82545, 32222, 171048, 303831, 138015, 159092, 77348, 2071, 144951,
    39279, 161577, 13251, 120249, 252685, 170980, 98518, 120403, 248706, 185173, 101121, 154236,
    226242, 147047, 81139, 111108, 103983, 137436, 103855, 90054, 241265, 164971, 3496, 11740,
    56908, 185533, 13068, 161663, 147504, 226797, 163144, 25535, 76746, 105233, 181749, 161711,
    13478, 24599, 25723, 105501, 43871, 121770, 121786, 249393, 121813, 105605, 41915, 161727,
    220338, 93327, 25871, 67398, 127933, 53005, 159298, 93410, 59103, 53988, 80795, 76371, 91927,
    23600, 109732, 104602, 184911, 53070, 161609, 261735, 243448, 103540, 137513, 115032, 340900,
    161669, 122067, 190248, 136729, 206437, 147827, 128261, 25622, 159440, 147888, 14464, 242134,
    143225, 14493, 122217, 15377, 148265, 148278, 92385, 235538, 66884, 90236, 83894, 138589,
    29150, 181778, 89807, 121674, 132451, 25711, 220232, 192204, 122451, 49740, 67000, 68130,
    105582, 129536, 303815, 294871, 87595, 53219, 338082, 13802, 211831, 170837, 24799, 317303,
    85980, 25840, 156487, 15492, 138793, 106688, 236349, 130574, 89873, 284830, 201742, 121904,
    14154, 123312, 94241, 68949, 115702, 325896, 161884, 69087, 251852, 159788, 238390, 296840,
    297822, 339208, 300723, 184764, 35087, 5548, 339255, 216791, 280164, 300444, 116787, 329029,
    163764, 154697, 178565, 280242, 244615, 178619, 311154, 240573, 359508, 183395, 264199,
    270589, 123616, 45554, 146204, 140403, 316495, 71820, 204641, 349534, 140610, 204708, 242087,
    134748, 290535, 161034, 162229, 187405, 135632, 302915, 79541, 338327, 60616, 239291, 259943,
    248288, 359836, 18966, 312455, 125144, 8123, 162245, 160393, 230350, 125465, 320379, 134457,
    125523]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [82033, 63126, 63096, 34183, 27545, 257019, 34204, 37563, 242779, 82150, 80345, 75679, 222126,
    152990, 100680, 129930, 126996, 55062, 160450, 86775, 22724, 9967, 232500, 75701, 33618,
    85375, 91541, 55802, 248898, 120165, 54892, 48172, 158865, 718, 63510, 275261, 120010, 41029,
    91802, 34326, 27573, 35349, 28031, 29860, 153114, 80774, 31308, 188667, 82168, 120493, 52923,
    119967, 52554, 120092, 81034, 197358, 152021, 76823, 23284, 12068, 56270, 65312, 68330, 32099,
    85427, 9978, 30129, 54034, 175468, 1499, 89423, 160557, 253153, 131808, 103827, 134177,
    130475, 122082, 252356, 147376, 32319, 147939, 67858, 68602, 94211, 53447, 148153, 130111,
    340116, 3080, 32505, 77667, 136761, 263009, 84012, 4792, 253518, 162803, 184958, 211106,
    348214, 278483, 103077, 5752, 155386, 254008, 70623, 305358, 359050, 301770, 287994, 309159,
    35110, 96251, 150559, 179617]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [82033, 126979, 34204, 257019, 242779, 37563, 22641, 75679, 200158, 152990, 129930, 54903,
    126996, 27573, 54994, 9512, 9967, 302062, 201534, 215000, 91541, 232500, 55062, 99642, 155205,
    34213, 153148, 158867, 234884, 91429, 119967, 63510, 51095, 275261, 275272, 248898, 91802,
    34326, 54892, 75701, 35349, 41029, 81034, 30129, 265294, 182999, 29860, 28351, 120010, 48436,
    80774, 54061, 184616, 185122, 93492, 120751, 9470, 120092, 219629, 1499, 76823, 64297, 137625,
    12068, 65312, 226338, 146976, 134225, 161322, 68330, 134585, 51675, 120624, 30158, 54034,
    1486, 55863, 64038, 10048, 23284, 160557, 181481, 137973, 134177, 252356, 147376, 192349,
    266104, 161754, 3780, 68602, 58486, 278043, 130111, 127893, 34001, 171588, 77667, 114956,
    263009, 25939, 43025, 128643, 4792, 159721, 94341, 184958, 346219, 348687, 273332, 103077,
    274552, 70666, 228010, 71707, 320959, 7261, 259681, 309159, 305489, 161514, 193984, 152838,
    96251, 199079]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [40269, 63096, 127063, 126979, 22345, 75450, 22627, 200158, 129930, 152990, 31061, 85525,
    119953, 9512, 22720, 120116, 162339, 127240, 9978, 41098, 120165, 33558, 119900, 127082,
    75701, 155264, 9420, 275272, 163280, 120624, 1671, 120259, 48172, 48185, 52555, 203549,
    137183, 262251, 120092, 104532, 234884, 182999, 120751, 225997, 170001, 120010, 65069, 249470,
    48436, 51675, 120535, 31584, 31444, 10048, 120544, 120470, 185141, 185122, 120378, 160557,
    181481, 215287, 56270, 162404, 105952, 77667, 9468, 63404, 260689, 120434, 64632, 10221,
    89423, 92075, 120949, 56382, 130475, 166171, 132269, 247414, 131985, 252356, 192134, 32292,
    203418, 189136, 191919, 128422, 135051, 129667, 127893, 3049, 128563, 14848, 340116, 32505,
    307508, 183673, 81582, 43025, 48935, 184958, 253812, 139619, 278483, 274552, 254008, 160064,
    160137, 305358, 7261, 287994, 309159, 305489, 193973, 163876, 124629, 60348, 60521, 199079]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [88365, 50685, 63128, 22562, 22345, 126979, 22398, 34181, 63096, 37563, 34204, 75450, 100680,
    257019, 9420, 55062, 22724, 137158, 120165, 34213, 170001, 91802, 34326, 127240, 48185,
    137183, 275261, 120057, 35349, 225997, 203549, 9978, 275272, 203609, 120259, 120470, 307389,
    136676, 76787, 162394, 56270, 119953, 114079, 260689, 55966, 104532, 152027, 10221, 64527,
    89423, 160557, 56283, 131808, 164034, 293626, 143349, 29194, 38895, 144757, 340116, 32505,
    171576, 13835, 57607, 340020, 103017, 91175, 156832, 139619, 278483, 162044, 274552, 160064,
    140105, 290497, 305358, 7148, 287994, 328958]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [88365, 246893, 40279, 40777, 80213, 40269, 22287, 22345, 27483, 37563, 127016, 52737, 22398,
    164235, 164264, 89215, 22627, 244, 158886, 31061, 109537, 119843, 30997, 119900, 111538,
    23091, 9420, 35518, 119926, 100727, 9212, 119882, 203549, 111949, 27606, 119953, 9468, 33558,
    120111, 120122, 346199, 200178, 231172, 33660, 27803, 120057, 164381, 275272, 27810, 163403,
    137183, 260689, 302062, 83195, 307413, 170001, 82203, 120165, 89094, 64427, 10574, 234884,
    120259, 34492, 84088, 40476, 33838, 209122, 120451, 120470, 64285, 10259, 120323, 127313,
    38711, 104472, 80808, 23285, 23396, 224204, 32193, 41354, 120361, 29975, 120521, 170980,
    63953, 10048, 120624, 27881, 222238, 120618, 31334, 76781, 80553, 131672, 41119, 10221,
    112316, 320523, 80795, 10851, 63817, 89423, 23863, 76369, 2206, 215246, 243136, 65271, 12267,
    31703, 120796, 103831, 1036, 1486, 31584, 181458, 65069, 99720, 137641, 161278, 160949,
    184911, 159164, 54643, 12089, 82568, 98546, 87015, 12153, 54404, 131739, 120670, 226728,
    188706, 38991, 134951, 252344, 121466, 121481, 121514, 121129, 121152, 121203, 127851, 121216,
    32261, 160557, 51373, 32222, 226242, 207079, 28867, 236100, 159206, 147461, 120646, 190104,
    1948, 121340, 30430, 121452, 121093, 122854, 38650, 121497, 78217, 285195, 38993, 57156,
    38873, 38698, 12467, 240868, 12480, 325560, 119591, 100327, 56653, 57949, 222292, 24545,
    147506, 191890, 189059, 58076, 32292, 122121, 210001, 156302, 78440, 42696, 278043, 118305,
    290676, 4098, 41873, 122476, 68130, 122502, 323586, 224184, 314754, 67174, 122550, 122588,
    13961, 122825, 52995, 159298, 121898, 121904, 156078, 299533, 34371, 230877, 121962, 121974,
    181524, 56657, 122016, 121609, 191886, 136721, 122886, 25570, 66094, 13251, 115118, 121653,
    25622, 122160, 137864, 13478, 306006, 93889, 173851, 87566, 159534, 171387, 122400, 226625,
    42681, 303784, 121786, 138271, 195515, 121813, 105605, 294871, 4751, 39062, 106688, 236349,
    40553, 84415, 67476, 100081, 14105, 43791, 123312, 25071, 120774, 121436, 105905, 156571,
    122924, 241294, 132008, 345588, 122204, 115155, 37693, 4408, 267394, 143223, 243556, 122217,
    138542, 148263, 122330, 195458, 83894, 114590, 181778, 67914, 121674, 83942, 121712, 3904,
    24627, 42611, 122383, 122387, 25723, 3049, 121836, 282509, 252465, 68252, 123078, 13802,
    176661, 323617, 68276, 123151, 30496, 30512, 13877, 34407, 85980, 94042, 146053, 122677,
    93342, 87352, 123238, 122720, 25840, 25871, 122761, 110295, 171681, 12878, 24884, 192068,
    123285, 133796, 78760, 284622, 14062, 243847, 133844, 138348, 68962, 253482, 192504, 348093,
    300363, 115714, 356185, 227309, 206652, 267055, 107221, 213853, 244266, 276614, 5232, 345852,
    307703, 271424, 259225, 184764, 113937, 52645, 52879, 182029, 139619, 319388, 302271, 309227,
    299619, 334790, 38228, 315353, 348317, 174218, 320760, 278483, 294080, 247720, 300444, 149164,
    251961, 209540, 238708, 253956, 330522, 216874, 70441, 263983, 238795, 70524, 190514, 174333,
    274552, 326632, 17036, 262419, 295443, 193214, 157263, 328294, 139950, 178627, 123331, 305083,
    186875, 123427, 71020, 71032, 123440, 345099, 123478, 135447, 271579, 131259, 331542, 334007,
    264199, 329458, 190742, 197113, 149675, 123616, 45154, 217352, 224253, 123877, 123910, 123957,
    299864, 123977, 86553, 363182, 304971, 232100, 210519, 145099, 71820, 130660, 133873, 124026,
    124047, 145113, 124074, 124086, 124105, 71951, 124113, 223937, 140542, 358022, 124137, 134411,
    326343, 345191, 242087]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [72148, 124197, 364391, 270242, 124326, 72421, 7486, 289757, 355997, 124364, 291998, 290318,
    132977, 39885, 233825, 347844, 84943, 134024, 46219, 124427, 228663, 299462, 355756, 124527,
    187367, 124533, 231598, 20298, 286459, 73851, 62193, 197502, 326951, 20394, 345358, 126234,
    274697, 250110, 196004, 299133, 239891, 126346, 126358, 267300, 151483, 133922, 126458,
    126473, 126495, 308500, 305169, 335112, 294679, 126570, 294695, 85189, 126582, 126640, 199870,
    279259, 316073, 278587, 246779, 21964, 126764, 126799, 126815, 40208, 131015, 27394, 49854,
    355298, 221384, 310875, 40249, 49424, 143006]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [27429, 63096, 90898, 75450, 75477, 88, 27909, 83078, 9171, 232514, 52933, 130256, 83096, 433,
    33535, 55102, 54991, 232091, 22720, 117778, 251518, 9229, 48172, 246974, 225997, 22656,
    129420, 88723, 131587, 129402, 137158, 197268, 127240, 48185, 34230, 35524, 183137, 9877,
    243052, 246952, 80300, 1559, 11085, 83759, 33884, 35349, 118891, 9978, 262661, 23553, 403,
    75876, 131120, 1264, 76256, 309379, 170252, 89221, 55863, 33856, 23414, 85406, 9671, 127356,
    236619, 226036, 104602, 33746, 81309, 42305, 77438, 76758, 64493, 86870, 127444, 1087, 134931,
    109732, 161293, 34954, 247305, 12190, 127734, 247470, 172758, 240386, 14349, 359019, 131715,
    1572, 130300, 117863, 91927, 38604, 156019, 114356, 155648, 156095, 36156, 56270, 240328,
    131750, 171197, 39306, 84149, 214039, 105952, 103577, 105233, 93905, 3951, 290670, 4687,
    28607, 118125, 112897, 138742, 220338, 82459, 159622, 114957, 77822, 132179, 132193, 284830,
    201742, 53520, 14172, 77135, 23679, 159046, 303831, 159088, 91029, 144274, 85606, 137836,
    65578, 87254, 131985, 115032, 161663, 275842, 226797, 283038, 40501, 67672, 248945, 39392,
    153187, 156149, 186190, 14464, 235111, 184220, 339102, 105346, 105406, 258801, 128422, 267646,
    132495, 29194, 225159, 122451, 253341, 303815, 32505, 13835, 198072, 240861, 183673, 132159,
    156437, 253367, 138795, 105748, 77770, 114909, 221640, 58578, 84389, 89873, 102570, 54674,
    48935, 139055, 297822, 339208, 300723, 312096, 184363, 224239, 339255, 345917, 116795, 334476,
    293582, 157139, 329029, 116920, 37785, 322226, 5865, 178619, 139962, 315475, 123359, 333945,
    360780, 330570, 132646, 250602, 134398, 348352, 290497, 6286, 305358, 340369, 233752, 123922,
    144636, 146204, 7148, 330663, 204641, 287994, 348100, 140683, 132906, 290535, 168344, 346046,
    26595, 132943, 160250, 124378, 245208, 150299, 163185, 132969, 193973, 184442, 26695, 133216,
    130853, 73998, 133238, 237026, 248483, 74047, 151203, 260333, 97796, 360732, 113457, 316680,
    133305, 307128, 213470, 133347, 250208, 21417, 21451, 300090, 108907, 352251, 133450, 133468,
    126698, 335176, 109324, 281447, 133491, 48056, 260680, 195210, 188569, 346653]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [15, 50685, 257019, 56, 30943, 63128, 114049, 34181, 100680, 90938, 53922, 163380, 75996,
    154016, 83109, 154042, 31054, 229976, 34326, 201, 9481, 250786, 137333, 89328, 31808, 117835,
    25101, 76912, 22782, 109566, 242685, 353, 159339, 28756, 307389, 281763, 153312, 67398, 89273,
    63535, 127973, 1591, 134159, 104532, 83549, 203609, 241041, 120189, 270159, 152748, 131808,
    267451, 25469, 164034, 39386, 134272, 171416, 225787, 159272, 253268, 105582, 24715, 340116,
    118939, 93327, 68877, 207313, 154422, 68949, 69087, 91175, 273051, 348698, 311154, 134383,
    103167, 362974, 349534, 305768, 328958]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [15, 50685, 56, 30942, 127059, 27498, 126979, 127113, 90938, 9240, 114049, 22484, 53922, 52555,
    9863, 75996, 163380, 154042, 50244, 154016, 83109, 83253, 117835, 267342, 89273, 10479,
    111122, 28756, 164607, 156042, 281763, 41098, 252685, 104532, 11540, 76912, 15221, 67398,
    22782, 31281, 127973, 1591, 134159, 38503, 23600, 134617, 241041, 184893, 270159, 42029,
    86995, 159174, 152748, 162404, 25459, 88996, 128321, 189136, 191919, 134272, 171416, 225787,
    24715, 48840, 14901, 307508, 93327, 175858, 154422, 93410, 25001, 59103, 177476, 54197, 24230,
    14154, 160752, 341020, 171734, 16224, 273301, 167720, 5699, 244615, 160137, 359935, 283240,
    145085, 34653, 146211, 356692, 7261, 349534, 134748, 305489]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [32, 50685, 9129, 126979, 48157, 27590, 27498, 27662, 127059, 53922, 127113, 75996, 127033,
    164327, 9296, 127292, 27561, 52946, 83109, 31054, 103399, 201, 296679, 271076, 250786, 267342,
    248689, 9157, 249186, 80280, 163380, 34326, 22782, 31281, 10180, 81063, 23132, 164607, 55503,
    82260, 35802, 25956, 41098, 104532, 40419, 156042, 307389, 88996, 24643, 54197, 64005, 1536,
    159339, 38503, 10451, 109638, 136913, 23683, 23279, 813, 155841, 137673, 82584, 162404,
    247099, 133637, 127642, 25208, 145548, 87055, 133683, 138416, 25469, 163144, 25485, 39386,
    128249, 39424, 4572, 225787, 177618, 301672, 24684, 129536, 256365, 36423, 43025, 128643,
    24230, 25999, 91175, 171734, 304165, 254025, 94807, 103167, 133871, 291870, 145085, 7055,
    146211, 128880, 305148, 129059, 62318, 286620, 21309]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [15, 32, 50685, 30943, 27590, 27498, 63115, 27662, 249186, 100680, 54373, 114049, 29848, 63281,
    90938, 31054, 9296, 296679, 134132, 250786, 137333, 222260, 267342, 34326, 201, 103399, 353,
    10180, 81063, 813, 203579, 287256, 81126, 307389, 153312, 25196, 25956, 24208, 14154, 89273,
    31281, 1536, 136676, 159339, 136913, 152027, 41253, 28756, 1717, 251050, 155841, 137673,
    80848, 329754, 162404, 25485, 39386, 191387, 289266, 258848, 143426, 24230, 91175, 171734,
    332629, 103167, 145085, 34653, 146211, 307954, 161502, 212641, 71966]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 30942, 27429, 63096, 90902, 9129, 126979, 127059, 232514, 9171, 127033, 232091, 33521,
    22782, 83148, 164310, 127091, 433, 53922, 54903, 83109, 251518, 75996, 127113, 117778, 75822,
    52946, 55102, 127240, 9863, 127082, 49535, 80300, 129424, 35524, 9978, 163380, 127292, 129898,
    176316, 129420, 33584, 267342, 33884, 9671, 85919, 213684, 83471, 154042, 83240, 120249,
    134917, 10399, 248689, 76758, 75876, 1671, 1222, 76256, 120490, 23553, 135068, 76619, 1087,
    104532, 89703, 164607, 164609, 10909, 170252, 134585, 31281, 51675, 103451, 120592, 127411,
    23679, 55747, 51153, 1068, 10451, 109638, 134931, 266018, 23132, 327383, 196622, 127781,
    24041, 224461, 42305, 77438, 172759, 111612, 121750, 54197, 127536, 155264, 64493, 38503,
    127452, 117863, 103948, 91923, 23683, 81063, 156042, 89959, 42029, 65157, 237950, 155662,
    261797, 257080, 162404, 24406, 145548, 270276, 128172, 133683, 13141, 105952, 128211, 135123,
    15221, 100042, 88996, 93032, 105233, 301672, 290670, 24643, 263403, 127893, 220302, 128576,
    272881, 102570, 128643, 201742, 41098, 131715, 76552, 56116, 127973, 23698, 226036, 156029,
    104602, 2286, 119751, 155841, 159088, 156095, 36156, 247099, 133637, 247332, 127642, 135081,
    25208, 87055, 127839, 311896, 243362, 131985, 243870, 115032, 275842, 34990, 252356, 192134,
    203239, 128230, 40501, 67672, 248945, 153187, 122147, 186190, 128321, 184220, 339102, 105346,
    128336, 133751, 240302, 105406, 135049, 132438, 67954, 128492, 267646, 87330, 225787, 272868,
    129658, 220248, 122451, 128529, 129690, 253341, 13702, 129536, 48840, 166457, 256365, 121846,
    32562, 89891, 132179, 132193, 24976, 177476, 43025, 284830, 24230, 77121, 160752, 197052,
    139055, 338100, 297822, 184363, 157147, 178565, 254025, 280265, 123359, 94946, 298152, 135401,
    359820, 128732, 359935, 123493, 268226, 143584, 291872, 135513, 160201, 330663, 135573,
    135589, 287994, 259681, 223035, 346046, 132943, 124399, 163185, 184442, 26695, 305148, 248458,
    129023, 126157, 194483, 292705, 74047, 151203, 316280, 62318, 21309, 246551, 21417, 314432,
    133450, 281447, 88333, 48056, 126968]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [56, 75477, 75450, 27492, 104162, 75535, 257553, 129402, 271076, 22484, 52933, 129930, 225997,
    50244, 158934, 55743, 89221, 127356, 136687, 131120, 1264, 184893, 33746, 88723, 28351,
    100235, 76592, 241192, 10479, 31808, 31685, 11540, 56270, 127616, 281763, 24072, 24715, 59103,
    252685, 120434, 190084, 1810, 248775, 336662, 196975, 136719, 307425, 87254, 102666, 240386,
    14349, 156149, 14464, 191919, 58936, 133774, 118125, 303815, 114957, 175856, 58579, 32604,
    54674, 25001, 48935, 139962, 270557, 357775, 71397, 26438, 132969, 199240, 136454, 299073,
    248483, 188093, 133347, 40134, 356743]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [56, 75450, 158853, 91395, 54869, 129387, 9157, 104162, 129402, 75535, 257553, 134871, 75679,
    246941, 158934, 75930, 109705, 22484, 28351, 22854, 129930, 131708, 89221, 100235, 1536,
    136687, 184893, 77487, 88723, 76592, 38480, 55743, 120434, 155292, 183534, 241192, 10479,
    160538, 120298, 241041, 55480, 154007, 117911, 11540, 281763, 232017, 183621, 77902, 214887,
    252685, 36121, 76792, 38732, 2153, 134617, 190084, 51188, 176383, 184677, 1810, 53270, 65764,
    248775, 336662, 92250, 102666, 156149, 135230, 191919, 89807, 220234, 166387, 159272, 133774,
    24715, 127676, 306228, 175856, 58579, 32604, 59103, 25999, 192531, 182226, 270557, 46097,
    199240, 136454, 299073, 188093, 129838, 356743]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [27448, 158853, 9157, 30040, 164327, 100631, 201, 75535, 246941, 242894, 52933, 279015, 22854,
    214887, 28351, 252685, 1567, 131708, 225997, 48269, 50244, 229956, 100235, 136687, 10180,
    23235, 30186, 2153, 154007, 93600, 33746, 25956, 1536, 127356, 38480, 183534, 10479, 160538,
    120292, 111083, 37335, 23578, 127616, 163144, 290807, 13609, 127676, 36121, 55743, 76792,
    38732, 23875, 63969, 23466, 1264, 219633, 127360, 129477, 190084, 184677, 1810, 56270, 92250,
    102666, 112597, 2747, 135230, 166387, 133774, 222596, 114957, 175856, 58579, 154422, 25999,
    16240, 237454, 289355, 95227, 236929, 7148, 356692, 46097, 258071, 259800, 228676, 136454,
    269527, 326941, 324797, 129173, 129838, 356743, 142476, 129244, 335156]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [75477, 27448, 75450, 27498, 164327, 22720, 9157, 22854, 201, 242894, 129402, 52933, 225997,
    50244, 252685, 89221, 10180, 93600, 33746, 25956, 229956, 100235, 1536, 38480, 37335, 127616,
    163144, 290807, 127676, 35349, 34230, 88723, 127356, 76792, 1264, 109732, 33856, 127360,
    247305, 56270, 127734, 102666, 138416, 25459, 222308, 128249, 14349, 2747, 118125, 303815,
    114957, 58578, 54674, 25999, 91175, 139129, 116920, 139962, 103167, 290497, 6270, 340369,
    71397, 7148, 356692, 128880, 46097, 259800, 132969, 228676, 129059, 73998, 326941, 142017,
    324797, 129173, 325478, 22022, 133571]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 30942, 90902, 27448, 9082, 9129, 126979, 27590, 127055, 40784, 127059, 153147, 48200,
    127033, 33521, 22854, 219410, 249186, 9157, 201, 251518, 30040, 52933, 127091, 55102, 164310,
    127113, 117778, 75996, 22720, 164327, 242894, 127082, 52946, 9865, 88397, 127292, 80300,
    203566, 120139, 225997, 27631, 163380, 33584, 35524, 49535, 1648, 176316, 267342, 33884,
    37335, 248689, 82260, 127360, 279015, 10415, 75876, 1671, 64493, 104532, 23132, 31281, 127356,
    10180, 1567, 38480, 1222, 109638, 1264, 164607, 33746, 35349, 127536, 1536, 10021, 41324,
    81063, 56066, 114095, 33856, 127718, 93600, 127616, 170612, 127766, 24041, 42305, 172759,
    111612, 243362, 163144, 14349, 121750, 25956, 120606, 135068, 23235, 51153, 76619, 1068,
    10451, 117863, 23466, 266018, 219633, 164609, 155648, 161293, 247305, 247076, 327383, 127734,
    128010, 162404, 128057, 24406, 127642, 270276, 183618, 128172, 127839, 121560, 133683, 83840,
    191354, 309705, 13141, 105952, 135123, 207259, 222308, 88996, 93032, 290807, 105233, 324457,
    135257, 4687, 13609, 263403, 127893, 127676, 220302, 256365, 114957, 128643, 284830, 1572,
    127411, 10165, 23679, 1043, 23055, 38503, 134931, 23698, 23279, 117897, 89959, 155625, 41501,
    159088, 12131, 2341, 257080, 128029, 98573, 303401, 247099, 57883, 224461, 121109, 114258,
    92857, 115032, 128211, 275842, 34990, 25459, 39370, 135176, 135030, 31927, 39386, 248945,
    176541, 115092, 128249, 112597, 186190, 106094, 93089, 184220, 128336, 133751, 105379, 128400,
    135049, 128492, 132495, 13593, 54172, 87330, 128505, 24643, 29205, 206477, 155971, 58578,
    89891, 132179, 132193, 102570, 24976, 25001, 177476, 43025, 54197, 25999, 128672, 77135,
    145607, 160752, 327553, 197052, 94340, 183354, 171734, 87787, 16240, 272655, 237454, 84631,
    40582, 128700, 289355, 128732, 128741, 6270, 340369, 128787, 135517, 128832, 146211, 344519,
    161502, 325649, 46097, 124399, 259800, 129023, 269527, 129059, 73998, 180282, 345535, 361539,
    326941, 316268, 292705, 142017, 320154, 62318, 338446, 180374, 315958, 129078, 131315, 172466,
    21203, 328002, 286620, 230555, 21417, 151586, 129173, 313186, 133450, 304868, 109053, 129244,
    281447, 22022, 126968, 22211]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [9106, 75450, 27429, 63096, 27498, 80, 53922, 22782, 27658, 129420, 31169, 232514, 296679,
    129424, 89703, 23007, 103399, 741, 77438, 215391, 9978, 159339, 1087, 170252, 10399, 104602,
    129536, 83240, 51675, 226164, 155264, 25208, 145548, 121192, 35802, 41832, 267646, 258848,
    129658, 38895, 118125, 13702, 41990, 54674, 139129, 116920, 254025, 139962, 123922, 204641,
    346046, 234398, 74047, 108541, 136532, 338603, 133571, 22083]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [63096, 27429, 158853, 53922, 433, 100631, 54903, 83109, 52724, 63281, 22530, 320, 22782, 75734,
    214887, 9804, 89703, 741, 154007, 232514, 129930, 51675, 136687, 55643, 1087, 30186, 129477,
    111083, 10399, 170324, 196622, 100235, 129898, 28722, 129990, 77438, 215391, 15221, 129536,
    154422, 214910, 48269, 83240, 127608, 51188, 104602, 25208, 145548, 197445, 92892, 67672,
    339102, 183296, 129658, 38895, 130010, 220248, 156326, 13702, 272881, 295207, 139129, 94946,
    86117, 95227, 143584, 223035, 346046, 163185, 175173, 136532, 338603]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [9106, 63, 27429, 27498, 53922, 22782, 52724, 27658, 75734, 63281, 54903, 164286, 22530, 320,
    232379, 31169, 48269, 296679, 9804, 9611, 55643, 1468, 23007, 214887, 136687, 30186, 741,
    129477, 154007, 23192, 129930, 38296, 100235, 129898, 23652, 10245, 89703, 10399, 12164,
    185956, 219467, 83240, 51675, 226164, 129560, 1087, 170324, 1849, 11577, 92101, 173734,
    281768, 145548, 215391, 92892, 101629, 203763, 129658, 38895, 130010, 13702, 156699, 139129,
    254025, 86117, 325227, 175173, 136532, 324160, 338603, 206176, 281688]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [9106, 63, 63096, 27498, 80, 63281, 29848, 27662, 55643, 52724, 23007, 320, 31054, 48269,
    232379, 31169, 129420, 296679, 9804, 1468, 23192, 38296, 103399, 246974, 30186, 250786, 741,
    83751, 219454, 34230, 159339, 10245, 1420, 114157, 170324, 12164, 39290, 77438, 112295,
    130069, 55054, 226164, 64572, 11577, 281768, 53142, 25395, 35802, 104899, 92892, 185956,
    203763, 185976, 295107, 38895, 130010, 118125, 77822, 302609, 54674, 262365, 139129, 44333,
    116920, 139962, 204641, 240754, 175173, 338603, 281688]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 9106, 63, 63096, 90902, 50685, 9082, 9129, 75450, 29848, 27590, 27498, 80, 27561, 27662,
    27525, 249186, 80280, 9296, 33535, 55102, 119869, 31054, 23007, 9391, 9157, 201, 127113,
    130256, 63281, 103399, 52933, 22720, 117778, 52946, 27631, 297188, 91639, 31169, 129420,
    225997, 246974, 296679, 23132, 250786, 267342, 240203, 91463, 33586, 232379, 33884, 631,
    99602, 83759, 23192, 34230, 75876, 10180, 240891, 309379, 91068, 10415, 55054, 109638, 170252,
    9978, 31281, 159339, 10165, 81063, 203579, 247305, 2559, 24041, 77438, 243362, 35802, 309705,
    112295, 1536, 76619, 10451, 23466, 33856, 104602, 155648, 307389, 162404, 128057, 240328,
    144274, 145918, 33746, 39290, 183618, 121560, 25395, 104899, 105952, 25485, 39370, 290807,
    14349, 294982, 263403, 256365, 77822, 25956, 24208, 23679, 55863, 11446, 1717, 89959, 303831,
    159088, 329758, 211352, 98573, 25196, 36187, 137478, 224461, 128172, 127839, 128211, 275842,
    138416, 25469, 40501, 39386, 93835, 128400, 135257, 132438, 258848, 38895, 29205, 118125,
    58578, 132193, 54674, 25001, 43025, 54197, 24230, 25999, 14172, 12960, 91175, 262365, 139129,
    241755, 335549, 171734, 16240, 44333, 84631, 139962, 348030, 146211, 128880, 161502, 204641,
    315673, 228650, 26595, 150299, 100214, 269527, 129059, 73998, 361539, 130200, 97796, 108541,
    338543, 113457, 286620, 151586, 27244, 133450, 133468, 236537, 219171, 318200, 22022, 260680,
    22083, 142951, 338625, 63021, 22211, 109508]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [75477, 131337, 63115, 83078, 232487, 219454, 114049, 136676, 100680, 9653, 31133, 35524, 9877,
    76256, 120292, 246952, 64572, 353, 183137, 131120, 152027, 109732, 137333, 23553, 81126,
    25322, 53142, 191354, 78420, 38300, 1572, 1420, 64493, 10073, 251050, 80848, 28196, 84136,
    105233, 105282, 87330, 177462, 110337, 173677, 184363, 332629, 52297, 250602, 344366, 34653,
    307954, 141984, 255313, 108907]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [27429, 75477, 30040, 127033, 127292, 127059, 38480, 163380, 352, 76256, 35524, 183137, 55894,
    248689, 38296, 64493, 131120, 104532, 137333, 23553, 127642, 25322, 42305, 133683, 105233,
    359019, 131541, 1572, 131750, 172759, 83840, 153187, 186190, 87330, 171496, 132179, 284830,
    201742, 77135, 325649, 346046, 305148, 130853, 326941, 62318, 21417, 313186]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [131337, 30040, 127055, 232487, 127033, 9653, 127292, 242894, 9804, 38480, 219454, 35524, 55643,
    55894, 120292, 22710, 127536, 3219, 741, 53142, 111612, 38296, 352, 80743, 1648, 1420, 114157,
    137333, 64572, 12164, 135090, 25322, 133683, 131541, 121750, 64493, 104532, 219633, 119105,
    1817, 226308, 103972, 84136, 127642, 172759, 36213, 262686, 83840, 185956, 185976, 293889,
    127676, 89891, 77135, 197042, 344366, 341524, 307954, 325649, 305227, 263000, 21688, 223533,
    338603]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [131337, 63115, 232487, 219454, 114049, 100680, 9653, 136676, 50752, 31133, 9804, 38480, 146738,
    120292, 64572, 22710, 63437, 1420, 1817, 25330, 246952, 353, 183137, 80743, 1648, 3219,
    131120, 152027, 741, 23553, 1996, 135090, 25322, 326525, 53142, 177462, 38300, 137333, 251050,
    119105, 12977, 28196, 84136, 127642, 36213, 83840, 185956, 143324, 293889, 105282, 173677,
    14185, 52297, 344366, 34653, 325649, 305227, 255313, 20514, 108907, 223533, 338603, 191571]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [90898, 35272, 30943, 40269, 50685, 63096, 75450, 63115, 63128, 22398, 88, 27590, 54373, 83078,
    201, 114049, 100680, 137141, 83096, 257553, 48172, 48185, 111873, 34274, 35349, 31085, 27614,
    22724, 38308, 203549, 31089, 22786, 225997, 31107, 34230, 82061, 55341, 353, 22656, 9481,
    136676, 159339, 222238, 152027, 10073, 262251, 137158, 155097, 296679, 9978, 231172, 230663,
    137212, 27973, 31258, 109623, 252574, 89273, 154016, 183137, 134844, 241970, 9653, 271095,
    86870, 82203, 23013, 134132, 76369, 30063, 63796, 120139, 131069, 164360, 236146, 134073,
    275261, 31334, 236619, 10221, 63953, 31622, 910, 83751, 114095, 813, 32193, 76050, 155496,
    127573, 120372, 40476, 33884, 83549, 206013, 137333, 41354, 41288, 23550, 33705, 137286,
    10823, 48437, 99943, 250786, 243052, 120263, 146828, 34326, 163438, 41150, 64005, 203609,
    120470, 120361, 40419, 31482, 23553, 222260, 287256, 226308, 82609, 266072, 3496, 121052,
    137536, 137386, 51803, 56957, 137743, 131183, 121176, 127851, 121230, 25395, 137578, 32261,
    35802, 101121, 137673, 77294, 11564, 256253, 38793, 137436, 307389, 137356, 91029, 153312,
    143282, 240328, 25196, 103827, 144274, 3482, 137513, 185533, 76967, 132269, 25322, 121466,
    24545, 281777, 89955, 102424, 171048, 138378, 138015, 170555, 257576, 258424, 144930, 131381,
    211352, 258706, 137446, 173400, 39212, 138028, 200829, 197847, 232797, 83706, 137797, 99734,
    136603, 25354, 104726, 87254, 57179, 28581, 104006, 42430, 112295, 163460, 128249, 128261,
    67704, 289250, 163332, 32319, 58147, 186029, 250820, 93736, 138581, 183325, 43560, 42611,
    122387, 78420, 159272, 121821, 138281, 211927, 137898, 12739, 81465, 122550, 132537, 114894,
    12878, 15504, 58578, 29362, 173677, 138844, 137587, 77965, 155662, 43144, 133984, 230036,
    85606, 38857, 11936, 166276, 267451, 241320, 159442, 105282, 138118, 40522, 31971, 14489,
    4544, 147969, 122328, 138192, 83894, 128400, 86102, 2976, 177618, 12701, 38906, 129690, 53204,
    66267, 323586, 226686, 13835, 253367, 251810, 138793, 105748, 15026, 236349, 53005, 78793,
    24208, 119105, 101457, 185537, 25365, 138394, 93662, 13176, 32292, 40501, 138489, 67672,
    131400, 138064, 152074, 290894, 203416, 138149, 110104, 138528, 138187, 32358, 51529, 52044,
    320571, 3951, 171416, 118125, 53219, 316363, 28633, 32522, 77665, 93313, 132569, 207313,
    78815, 138348, 58013, 164034, 163144, 122121, 3641, 133759, 13431, 145979, 138869, 84277,
    12788, 89873, 139002, 94283, 159714, 327553, 336371, 91175, 262365, 139129, 139155, 111714,
    139178, 139187, 90496, 244014, 139203, 349329, 139219, 32640, 334757, 87706, 350967, 323563,
    330810, 139318, 285480, 212046, 160989, 227267, 139350, 139397, 139417, 354312, 139430,
    139452, 139461, 37764, 100129, 139510, 216423, 139567, 267866, 16129, 174088, 348235, 350064,
    330444, 222803, 214482, 139568, 139619, 297964, 302271, 263826, 32755, 278102, 149213, 202297,
    116795, 331469, 238738, 211574, 293582, 84608, 84631, 70622, 139962, 100179, 163827, 70736,
    52297, 333945, 140003, 340930, 140074, 283192, 184791, 299705, 190717, 344376, 39775, 143540,
    140197, 143553, 305358, 45101, 251390, 149675, 344407, 270632, 209896, 291899, 315537, 279407,
    17563, 17570, 344434, 206963, 208513, 301016, 34633, 348415, 305398, 59924, 344465, 344493,
    6993, 144626, 167890, 34653, 71828, 130660, 84813, 344532, 325400, 204641, 204681, 71966,
    206862, 223937, 140528, 344548, 54705, 140565, 357851, 95646, 132906, 195812, 86133, 124298,
    72263]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [325620, 270242, 262238, 26595, 302882, 79430, 152807, 46219, 326783, 18414, 79494, 32971,
    124527, 18453, 140837, 317716, 140938, 361781, 140976, 18689, 336705, 141020, 150462, 202305,
    141036, 152532, 150479, 18709, 96199, 254690, 228804, 72791, 340817, 141056, 72820, 234103,
    308131, 125052, 252071, 282049, 141155, 61117, 96542, 131491, 141225, 46584, 199172, 141235,
    289987, 150700, 344642, 351197, 160393, 141295, 141296, 194242, 163041, 8492, 205023, 322958,
    73172, 141372, 292316, 46932, 141385, 134459, 19618, 141493, 336596, 133104, 141546, 141568,
    73464, 97048, 125801, 275729, 141631, 141651, 141669, 180047, 349814, 125902, 141718, 174953,
    298975, 79924, 158791, 27045, 61885, 53836, 158837, 338966, 133215, 141872, 141891, 130853,
    86632, 151178, 151194, 141984, 191150, 330122, 126234, 74125, 248511, 255313, 269569, 142076,
    301448, 234516, 142121, 142137, 310699, 142175, 142179, 74378, 21053, 21068, 21105, 131311,
    224296, 142282, 142318, 262928, 142352, 142375, 30826, 286620, 344706, 133388, 346190, 49333,
    180845, 47708, 237617, 27228, 108907, 21609, 27246, 142499, 142517, 108978, 236514, 260647,
    133458, 337633, 321372, 321387, 329723, 213592, 142597, 277838, 191217, 255922, 142767,
    114020, 142794, 142803, 52484, 200049, 336072, 142843, 347168, 308593, 126718, 136110, 136864,
    142927, 142982, 85273, 269922, 256199, 229922, 336653]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [13, 257019, 27471, 75404, 82019, 246893, 75431, 34149, 34181, 37563, 22345, 75477, 9082, 80345,
    258494, 27498, 82150, 244, 119886, 86275, 143033, 33854, 40864, 111949, 86650, 119899, 246952,
    270122, 242850, 158914, 50238, 34888, 75919, 83162, 55079, 89223, 86773, 76094, 9440, 219515,
    9532, 144841, 38300, 170104, 103782, 63616, 9922, 64175, 172827, 27935, 197617, 203561, 86822,
    131347, 64496, 64527, 89424, 112306, 89311, 109744, 214020, 64572, 31133, 219473, 51304,
    23652, 155275, 102539, 31808, 64246, 31465, 129494, 65778, 181310, 173187, 219928, 109979,
    170385, 100798, 34522, 38181, 197632, 41226, 38458, 28528, 147189, 49649, 249240, 81046,
    153576, 80812, 250418, 164497, 263216, 261464, 12067, 83503, 173431, 145833, 54440, 24455,
    127335, 27881, 56164, 64192, 85895, 23275, 137641, 206423, 28204, 65328, 131808, 41626,
    144175, 90066, 231441, 144187, 226555, 279744, 145843, 51853, 2120, 186190, 13355, 78348,
    312675, 67834, 156245, 152160, 148092, 114722, 340116, 112897, 314754, 122519, 240439, 132193,
    314894, 66430, 181853, 210903, 67525, 23127, 65663, 185885, 146896, 31545, 135081, 147098,
    144487, 65347, 144351, 267410, 51760, 241667, 31903, 77393, 109991, 252873, 191890, 58076,
    145000, 153783, 143328, 155929, 112642, 159480, 4425, 143349, 122956, 110064, 39501, 3662,
    32031, 144798, 66886, 335488, 105501, 173563, 122451, 78559, 105601, 4751, 67162, 67298,
    93342, 211414, 248801, 67398, 143426, 297553, 77822, 263810, 225259, 244496, 107569, 278627,
    117015, 344807, 70981, 364404, 280312, 360670, 323096, 124257, 145225, 35160, 286089, 254723,
    346347, 179617, 317852, 308274, 218205, 150924, 285062, 125781, 36889, 49227, 141683, 20110,
    246008, 141839]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [9128, 22378, 29852, 9226, 214792, 91472, 34213, 123, 63252, 83106, 103429, 206915, 27647,
    76004, 51130, 145404, 83194, 9912, 34810, 145497, 49872, 76072, 154034, 91823, 306105, 317426,
    65953, 68431, 145599, 12938, 28031, 10048, 120283, 23730, 305252, 237880, 203658, 188760,
    11582, 102618, 256279, 85939, 37696, 34581, 68587, 114596, 261508, 3960, 128534, 133789,
    12729, 173901, 14898, 81013, 330967, 174326, 268418, 152794, 204758, 185013, 46860, 258354,
    97356]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22304, 9128, 33535, 40289, 40890, 91472, 63252, 214792, 33838, 27647, 433, 197600, 145404,
    34213, 83194, 51130, 120333, 64257, 91380, 52933, 321714, 76072, 224414, 9912, 38487, 76618,
    23688, 127313, 154034, 173172, 65119, 11582, 103983, 256279, 131906, 54420, 85939, 11740,
    185652, 197901, 121710, 66236, 191739, 173901, 14898, 186067, 81013, 145599, 201742, 263656,
    5232, 330967, 355720, 197096, 352746, 258354, 136444, 97356]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [22304, 33535, 80230, 9226, 40289, 40890, 9296, 29852, 83106, 143017, 91380, 403, 76004, 33838,
    131640, 120333, 64257, 214792, 83195, 321714, 12314, 232514, 52933, 63281, 260689, 120122,
    49538, 136913, 10574, 31370, 219810, 122217, 42902, 68431, 12938, 127313, 28031, 170318,
    10048, 82135, 249215, 38547, 251050, 131904, 85939, 39017, 34581, 23807, 191739, 173901,
    186067, 106702, 4839, 201742, 271378, 149039, 330967, 174326, 276721, 299676, 123616, 268418,
    270698, 327222, 152794, 46860, 81950, 352746, 187869]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [9128, 22378, 9098, 29852, 40289, 9226, 101, 40890, 91472, 214792, 63252, 143017, 27647, 206915,
    34739, 64257, 131640, 34810, 145497, 76004, 152050, 145404, 63281, 29911, 9539, 83194, 136913,
    10048, 249215, 23730, 12314, 65953, 9912, 104556, 120283, 305252, 237880, 38547, 65119, 88988,
    203658, 11582, 256279, 131904, 15187, 185652, 34581, 206639, 261508, 3960, 66236, 191739,
    173901, 127952, 210148, 197073, 319387, 268418, 270698, 327222, 152794, 46860, 34687, 293460,
    97356, 187869]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [88365, 15, 82019, 246893, 40279, 257019, 34181, 33535, 80345, 37563, 22345, 75477, 90938,
    27483, 244, 52933, 251518, 40890, 232514, 158886, 63281, 76094, 270122, 50238, 197600, 403,
    111949, 143062, 100727, 137183, 120333, 76074, 64257, 143033, 119882, 34888, 86270, 41119,
    241041, 143093, 158914, 109566, 83162, 89221, 88723, 38181, 56343, 54991, 33838, 112316,
    82135, 209122, 27881, 155275, 131808, 165346, 38711, 136913, 91927, 104602, 265351, 12153,
    31545, 23807, 105605, 67162, 146053, 93342, 67398, 132193, 1559, 131120, 99720, 164024,
    155715, 144886, 131904, 41626, 252873, 191890, 145000, 156149, 13355, 122217, 143349, 15377,
    143381, 131430, 3904, 38895, 278043, 122451, 68130, 258868, 89808, 191739, 340116, 112897,
    4751, 176661, 82459, 77715, 122761, 106702, 4212, 68877, 297553, 314894, 181853, 4839, 105860,
    67525, 201742, 271378, 5232, 5544, 360548, 348663, 79028, 209540, 322226, 162068, 332629,
    134383, 132648, 59385, 134398, 348352, 186888, 264199, 146188, 123616, 71820, 301134, 358441,
    124257, 150303]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [75431, 75404, 9171, 258494, 50779, 9082, 40864, 119899, 82150, 154034, 170104, 145404, 91472,
    86822, 181310, 38487, 214020, 27935, 9671, 89424, 89311, 109744, 64572, 31465, 103983, 86773,
    127335, 203561, 65328, 433, 10259, 76618, 64175, 85895, 164497, 263216, 173172, 206423,
    256279, 65347, 144351, 54420, 121710, 156245, 147636, 314754, 240439, 68895, 154422, 14062,
    145599, 284830, 203714, 263656, 225259, 244496, 107569, 84646, 247793]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [22287, 27429, 127016, 52737, 9171, 164235, 53922, 55102, 118891, 119926, 154034, 181310,
    103983, 9671, 260689, 120122, 281763, 86773, 433, 1087, 1264, 76912, 10259, 23863, 76618,
    120618, 164497, 159046, 65130, 64889, 121280, 120796, 226797, 293626, 289266, 181778, 78440,
    132556, 143426, 154422, 159298, 284830, 148742, 216791, 107569, 174333, 274552, 160064,
    292053, 305143]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [22287, 127016, 52737, 29848, 55102, 164235, 249186, 40864, 120057, 232379, 302062, 54353,
    214020, 27498, 119926, 9212, 23679, 1420, 109744, 64572, 27631, 260689, 120122, 203579, 9532,
    170001, 1486, 104472, 164497, 10574, 87352, 25956, 50752, 9296, 38300, 23863, 120618, 89371,
    65069, 251050, 137641, 173348, 54420, 121653, 289266, 314754, 186067, 284881, 94046, 207330,
    110337, 154422, 159298, 284830, 107221, 211169, 84519, 174333, 299676]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [119899, 27471, 29848, 9082, 249186, 55102, 40864, 232379, 226023, 9157, 143017, 197617, 302062,
    214020, 9440, 181310, 64175, 27498, 9212, 260689, 109744, 64572, 50752, 120122, 203561, 51304,
    170385, 10574, 28169, 103983, 144351, 214792, 86773, 38300, 102539, 12314, 173901, 24140,
    25956, 9296, 127335, 120588, 164497, 263216, 100798, 251050, 185885, 65328, 147098, 144175,
    39017, 293626, 289266, 25775, 240439, 186067, 284881, 94046, 243828, 159298, 12938, 225259,
    107569, 278627, 299676, 359626, 261109, 72009, 179093, 152794]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [88365, 63, 40279, 34181, 22345, 37563, 9082, 29848, 112, 102343, 33535, 214792, 27498, 9157,
    40890, 219454, 9296, 40864, 52933, 249186, 143017, 33830, 119843, 9238, 50752, 244, 33558,
    9391, 55102, 54991, 127240, 119926, 119882, 34888, 9212, 232487, 31169, 63281, 91639, 9804,
    232379, 185117, 200178, 100727, 143033, 302062, 91611, 307413, 507, 51304, 22924, 260689,
    80808, 64257, 9532, 143062, 120122, 214020, 64572, 31133, 403, 38300, 320523, 120333, 38181,
    196734, 102539, 31584, 23285, 309379, 109744, 143093, 91838, 129420, 164660, 1420, 1486,
    91068, 203583, 10574, 120343, 89371, 28169, 98500, 10415, 65069, 165185, 29108, 155275, 91041,
    89580, 38604, 10652, 31401, 159388, 81110, 241659, 39290, 29075, 181524, 56671, 4425, 308859,
    39491, 312675, 33586, 119953, 41064, 120618, 10048, 224194, 112316, 23950, 247305, 98546,
    28204, 41626, 12314, 183267, 1996, 2559, 24041, 121129, 121152, 38993, 270301, 53142, 242289,
    101245, 112209, 309705, 58076, 76747, 191387, 122217, 14505, 289266, 185762, 114545, 263403,
    278043, 191739, 266125, 122761, 106702, 24884, 159298, 77822, 25956, 153576, 55387, 251050,
    11523, 203658, 33909, 12153, 145918, 84149, 12480, 66616, 138416, 109991, 191890, 39017,
    241294, 39392, 143328, 222404, 223652, 243556, 39475, 143349, 122956, 81436, 143381, 143235,
    93176, 58547, 38895, 29205, 105605, 25775, 265436, 78639, 186067, 284881, 143413, 14969,
    146053, 243828, 225170, 25871, 201406, 207330, 39743, 132193, 4839, 210148, 164091, 121918,
    25999, 32131, 101842, 12960, 348083, 139136, 241755, 305060, 139235, 285409, 195561, 319324,
    329951, 266424, 202280, 192627, 204041, 5232, 16448, 360093, 16547, 348663, 335573, 332629,
    178627, 344366, 143519, 364110, 340369, 363791, 123616, 231520, 178987, 82941, 346593, 268708,
    218659, 363050, 260273, 129059, 361539, 335991, 20394, 108090, 338446, 20612, 345549, 20976,
    354225, 126527, 332258, 341782, 47632, 40668, 52446, 110998, 229783, 133450, 360973, 299309,
    277854, 331188, 29743, 321628, 195118, 48099, 118872, 63021, 22211, 191571]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [15, 27471, 82019, 257019, 27483, 158886, 226023, 203561, 50238, 181310, 9226, 158983, 75477,
    83106, 158914, 83162, 127335, 100798, 75777, 9440, 832, 263216, 209122, 31545, 165346, 144351,
    76094, 89329, 120588, 170385, 82135, 261464, 121280, 144175, 293626, 159480, 134268, 271191,
    3960, 258868, 297553, 181853, 190468, 59385, 359626]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [15, 32, 246893, 52737, 27483, 22287, 127016, 75477, 158886, 89215, 9129, 267342, 209122,
    346199, 10673, 246952, 23007, 83162, 170001, 41119, 104472, 109732, 137641, 23466, 109979,
    1717, 190104, 290807, 145000, 121653, 15328, 134268, 3960, 258868, 68962, 107221, 163759,
    84519, 250602, 59385]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [32, 9106, 52737, 27483, 40777, 246893, 9098, 22287, 22521, 127016, 9129, 101, 117778, 89215,
    158886, 246952, 23007, 41119, 240203, 22710, 100798, 243362, 3219, 23132, 267342, 155714,
    23983, 127839, 121653, 3960, 24230, 38711, 76619, 10451, 42022, 183618, 28563, 13091, 325560,
    39370, 290807, 145002, 195515, 224184, 17306, 359626, 315673, 151586, 223533, 318200]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [15, 27471, 101, 9098, 22378, 9129, 226023, 29911, 9226, 120057, 75477, 158983, 9919, 249215,
    75777, 9440, 127335, 23466, 11056, 23007, 63524, 3219, 37938, 170385, 91682, 42022, 31545,
    165346, 134268, 28031, 120590, 170318, 28064, 33673, 10673, 100798, 11033, 12067, 146896,
    144175, 25215, 15187, 58043, 145000, 29122, 159480, 14556, 14572, 3960, 161815, 12762, 24804,
    115502, 77903, 24230, 14154, 26217, 17306, 143591, 324946, 359626, 341311]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [15, 257019, 27471, 9098, 22304, 34149, 34181, 22345, 22378, 75477, 9082, 29852, 101, 40289,
    9157, 143017, 219454, 249186, 80230, 27498, 214792, 9296, 27686, 119899, 9226, 29911, 244,
    127240, 9212, 28031, 143033, 158914, 136882, 232379, 33854, 9804, 76004, 83195, 203561, 63616,
    54991, 403, 63281, 158983, 226023, 34888, 63524, 49538, 102539, 260689, 80808, 10048, 109979,
    75919, 9440, 181310, 27881, 155275, 64257, 11109, 170385, 309379, 64572, 31465, 76094, 9683,
    1420, 136913, 56164, 170318, 34464, 64382, 214020, 127335, 81046, 109744, 120283, 249215,
    31370, 144175, 31325, 33586, 51304, 120590, 173187, 10572, 100798, 131149, 38547, 172827,
    203658, 54086, 144240, 28528, 78348, 14620, 2841, 12938, 89329, 85891, 153576, 23285, 23950,
    41226, 12067, 241659, 146896, 12153, 31545, 28204, 131829, 131904, 41626, 12314, 165346,
    144351, 145918, 219810, 145833, 145843, 289266, 58547, 3960, 114722, 66236, 191739, 146053,
    243828, 225170, 106702, 4839, 12960, 84079, 11523, 147225, 143187, 137478, 144187, 152050,
    279744, 54440, 2120, 15187, 109991, 39017, 145000, 29122, 186190, 112642, 159480, 308859,
    14505, 134268, 3662, 119133, 271191, 67834, 58987, 335488, 41845, 13697, 186067, 42926,
    159288, 210148, 101842, 156855, 243991, 144586, 115837, 305060, 350931, 307654, 244135,
    356622, 204041, 32729, 15977, 263810, 107569, 363925, 26217, 276721, 227942, 278627, 344366,
    299676, 44936, 363791, 322314, 230160, 17710, 268418, 270698, 359624, 259608, 7227, 179093,
    327222, 124257, 152794, 324870, 249980, 282075, 141345, 19561, 134512, 206132, 36889, 141683,
    187869]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [75404, 82019, 33535, 75431, 37563, 185, 127083, 9539, 22682, 64175, 89223, 34739, 111949,
    86275, 65328, 86773, 27647, 219515, 41210, 89311, 85919, 64322, 144745, 185885, 23983, 1996,
    151982, 232164, 160450, 219473, 250418, 112306, 185156, 34522, 237880, 88988, 147098, 144487,
    267410, 173431, 51853, 191890, 153783, 144798, 34581, 148305, 24806, 67398, 204089, 319387,
    145225, 179617, 218205, 73718, 187917]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [88365, 82019, 33535, 63, 75431, 40890, 232487, 52933, 100727, 33830, 50238, 37563, 119882,
    83162, 111949, 219515, 28169, 38181, 75777, 22924, 41064, 120333, 250418, 164497, 143093,
    86773, 119953, 89424, 65328, 144487, 267410, 1996, 191890, 153783, 143381, 15433, 25711,
    148305, 68431, 67398, 297553, 217671]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [88365, 33535, 63, 112, 22682, 232487, 37563, 185, 52933, 100727, 33830, 197616, 10096, 9919,
    307413, 3219, 120333, 28169, 1996, 9129, 75777, 22924, 41064, 10095, 11056, 185156, 143093,
    120343, 42022, 23983, 23007, 119953, 55102, 9845, 1486, 191890, 263371, 14572, 143381, 15433,
    25775, 159298, 143591, 217671]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [33535, 63, 75431, 232487, 22682, 185, 127083, 9539, 100727, 75777, 34739, 10096, 197616,
    131127, 9395, 104556, 87102, 11056, 164205, 315102, 164091, 22924, 219473, 41064, 219515,
    3219, 185156, 144745, 23983, 1996, 151982, 232164, 263371, 15433, 4816, 160450, 250418, 10673,
    85911, 34499, 34522, 38523, 237880, 13013, 12284, 250292, 51853, 152938, 161691, 144794,
    127902, 148305, 14969, 24876, 236112, 204089, 300895, 143591, 217671, 179553, 73159, 73238]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (5, 3, 3) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (5,3,3) (7,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (5,3,3) (5,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (5,3,3) (3,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (5,3,3) (1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (5,3,3) (-5,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (5,3,3) (-7,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (5,3,3) (-3,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (5,3,3) (-1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo6.R11.PosY
