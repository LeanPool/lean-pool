/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R11Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R11.PosY
/-- Packed bitset 0 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask0 : Nat := sunMask% [
  "ffffff5f119bg12/280f9ff800d2ffffff890f9e080f9f4c44f6fe67f6baaabe191ff318f292ffffff8a92",
  "b22a62b28a009g21/91b9ffffff19139128f49a1802d0ffffff1d11d70a4f906f44d408219f88889c4dcff",
  "408ff90g12/2a2ab22a809ffffffff820d0ffffff1f1199ffffff1919b12800ff08f0d0ffffff0820b2180",
  "f904c44df080190ffffff6c4ff408f492g12/3b3bb3g13/c44d4g18/191fd1fa22bf0900d0ffffff080092",
  "4c0f906ee6f62f05908af89d182ff019f9b1ffffff8ab8b82a22b2g13/91191ffffff5f919dffffff59319",
  "52f009c8a88ddffffff1801d6ffffff4c44df080194aeaabe880ff42af095ffffffff14b43a22b60a009ff",
  "ffffffc01f5ffffff1f119fffffff1d3191399199fd1fdg13/3b3fb35d55d53b3bb3ffffff191ff119f191",
  "ffffffdf91b17bf3b35f5fdffffffff91191ffffff1f1199ffffff9999992803986800d0ffffff88889ag1",
  "2/888998f888fc191ff109f091ffffff8a1fb42e2efa0e009ffffffffa8192ffffff1f11b9ffffff1911b9",
  "6c45fcg12/6e77fe2a3fba5f4dfc0801b88a89bc080ffaccf5fcg12/2a23bb4e45fffffffff911b9ffffff",
  "fff1f9fffffff9f999fff399fcf0f0fffffff8f8d3f8ff99fcffd4f8f390fcfcdcf8fff0f8f0f2fffffffa",
  "f0b8fbf3b3faf29ffffffffcf4d4ffffff1f11dfffffff1ff5bf2800df4c44ffffffff0e00ff080fdf4c45",
  "df08059f8f889fffffff09f0ffffffff9a10bffb33bg14/880bfffffff3f3fbbffffff3b3fb33b2fbag12/",
  "bf6fb23b2fb2ff7ff73b2fbaffffff3b2ff6bbffbeg18/3b3fbffffffffb3fb2ffffff5f55ddffffff3f33",
  "bb291098g18/091f904d54d509919089989c0d1fff09f090ffffff8b90b02bb2b20f149fffffffff1090g1",
  "8/993191ba24989820d0ffffff9b31f3882f91cc64d488f1b4c8a89c886ff088f090ffffff8f30b3bea2b2",
  "ce64dffffffffe6ff6g19/913f92802f8284af8ffffff0802fa4c4ffc4c46fc1803f8899afc080ff809f3f",
  "8ffffff9b5ff92a22fafb42g20/1f319bg12/2828980fa0dfffffff2a22b2fe6ff64c64d4f8219fc8a89c4",
  "d6ff488f898ffffffaa32b3aaa3b21a2f9ffffffff8a090g129/1b9fffffffff1b1fff0bcfff0f8fffffff",
  "ff2b2ffffb8fffcf4ffffb1fff8bcfffff8fff0b0fffffffff0bg10/6g11/0b0ffffff7f1199ffffffff77",
  "ff69109c4914d0ffffff493f92591ff14dd4d449119fc9999fc91ff0e9f890ffffffcbf0b86b32bf4b90ff",
  "fffffff99290g126/3f37ffffffff5d15ff2cfcff2e26ffffffff0c04ff0c0fff4c44ff0c05ffaeaeff1d1",
  "fff0cf4ffffffff8e14ff3ff7ff2f26fffffffffcf4ffffffff5f55ddffffff5d57d56c44dd4e4cd5fffff",
  "f4c4cd7ffffffcfccdd4cd7fddcccdd4d4ff56eg10/ce54f56efff74e44dffffffffe66f7ffffff1f31bff",
  "fffff1911b1ffffff0880f2ffffff4800b2ffffff6e7ff60c01b4cf88fc191ff308f0b0ffffffaab2b2fa2",
  "2f20a00bffffffff820bfffffff5f53d9ffffff5f13d1e8aad8g18/681fd0cccedc480fd8cf8ade480ff06",
  "8f2d4ffffffce12f06f23f34a0fdfffffffff22f2ffffffbf1f9fffffff9f1f91b91fb98a0ff4ffffff883",
  "f92991f91dc4fdffffffff88ffc880ff199ff94fffffffa1fb0ff6ff6ce4fdffffffff80f90"]

/-- Packed bitset 1 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask1 : Nat := sunMask% [
  "ffffff1f119bg12/280f9ff800d2ffffff090f96080f9f4c44f6fe67f6baaabe191ff318f292ffffff8a12",
  "b22a22b20a009g21/11b9ffffff19139128f09a1802d0ffffff1911d70a0f906f44d408219f88889c4d4ff",
  "408ff90g12/2a22b22a009ffffffff820d0ffffff1f1199ffffff1911b12800ff08f0d0ffffff0820b2180",
  "f904c44df080190ffffff6c4ff408f492g12/3b33b3g13/c44d4g18/191fd1fa22bf0900d0ffffff080092",
  "080f906e66f62f05908af89d182ff019f1b1ffffff8ab8b82a22b2g13/91191ffffff1f119dffffff19319",
  "52f009c8a88ddffffff1801d6ffffff4c44df080194aaaabe080ff42af095ffffffff14b43a22b60a009ff",
  "ffffff801f5ffffff1f119fffffff193191391199f91fdg13/3b3fb35d55d53b33b3ffffff191ff119f191",
  "ffffff9b11b13bf3b35f5fdffffffff91191ffffff1f1199ffffff9999992803982800d0ffffff88889ag1",
  "2/888998f888fc191ff109f091ffffff8a1fb42a26f20a009ffffffffa0192ffffff1f11b9ffffff1911b9",
  "6c45fcg12/6e77fe2a3fba5f45fc0801b88a89bc080ffa4cf5fcg12/2a23bb4e45fffffffff911b9ffffff",
  "fff1f9fffffff9f999fff399f8f0f0fffffff8f0d3f8ff99fcffd4f8f390fcfcdcf8fff0f8f0f2fffffffa",
  "f0b0fbf3b3faf29ffffffffcf4d4ffffff1f11dfffffff1ff1bf2800df4c44ffffffff0a00ff080fdf4c45",
  "df08059f8f889fffffff09f0ffffffff9a10bffb33bg14/800bfffffff3f3fbbffffff3b3fb33b2fbag12/",
  "3f2fb23b2fb27f7ff73b2fb2ffffff3b2ff6bbffbeg18/3b3fbffffffffb3fb2ffffff5f55ddffffff3f33",
  "b3291098g18/091f904d54d509119089989c091fff09f090ffffff8b10b02b32b20b149fffffffff1090g1",
  "8/993191ba20989820d0ffffff9b31f3882f91cc64d488f1b488a89c882ff088f090ffffff8f30b3ba22b2",
  "ce64dffffffffe6ff6g19/913f92802f82802f8ffffff0802fa4c4ffc4c46fc1803f8899afc080ff809f3f",
  "8ffffff9b1ff92a22fafb02g20/1f319bg12/2820980f20dfffffff2a22b2fe6ff64c64d4f8219f88a89c4",
  "d6ff488f898ffffffaa32b32a23b21a2f9ffffffff82090g129/1b9fffffffff1b1fff0bcfff0f0fffffff",
  "ff2b2ffffb8fff4f4ffffb1fff8bcfffff8fff0b0fffffffff0bg10/6g11/0b0ffffff7f1199ffffffff77",
  "ff69109c4910d0ffffff493f92591ff14d54d449119fc9999f491ff069f090ffffffcbf0b06b32bf4b10ff",
  "fffffff91290g126/3f37ffffffff1d15ff2cf4ff2e26ffffffff0c04ff0c0fff4c44ff0c05ffaeaeff1d1",
  "fff0cf4ffffffff8e14ff3ff7ff2f26fffffffffcf4ffffffff5f55ddffffff5d57d56c44dd4e44d5fffff",
  "f4c44d7ffffffcfccdd4c57f5dcccdd4d4ff56efff7ffffffce54f56efff74e44dffffffffe66f7ffffff1",
  "f31bfffffff1911b1ffffff0800f2ffffff0800b2ffffff6e7ff60801b48f88fc191ff308f0b0ffffffaa3",
  "2b2fa22f20a00bffffffff820bfffffff5f13d9ffffff5f13d1e8aad8g18/681fd0cccedc480fd0cf8ade4",
  "80ff068f2d4ffffffca12f06f23f34a0fdfffffffff22f2ffffffbf1f9fffffff9f1f91b91fb98a0ff4fff",
  "fff883f92991f91dc4fdffffffff88ffc880ff199ff94fffffffa1fb0ff6ff6ce4fdffffffff80f90"]

/-- Packed bitset 2 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask2 : Nat := sunMask% [
  "ffffffff7fbg14/9bfbg14/bafffffffffee7g10/aaebfbb7fffbff6bg10/effff77ffef66g39/df7g16/7",
  "fffffffffefffffed67ffedffffefeg21/ef6fffeg23/9f7dddg14/b7g16/2g17/65dfffffffffefffbff6",
  "g16/7g47/b7g20/dg14/5ffbffdddbfbfffbg11/9ffdfdfff7g29/ddg15/bfdg15/eg15/cfeddfaffeffaf",
  "ag18/cffffffffefaeg140/bf7ffbg31/bbfbg20/bbfffbbbg15/bbg12/77g260/bg36/effffag11/eefff",
  "fafffbfffffffeff6ffffffffbbfffffff7g146/dffdddg36/cffffdef7fffcff5dd8fbf9dafffffeg20/7",
  "fffff7g39/bbfbbg13/b3ffff8fffdfffffffef5fff8fd9dfe7fffffffbg10/dfffef7g45/dg18/7ffffcf",
  "fffee7fffff77ffcdfffdee6g15/dffffdfe67ffff66g382/7dg34/3fbff9g17/9bd9ffbg19/dffff7ffff",
  "fbg143/7g34/e6fffafffffff7ffffcfdffaeffffbfffffeef6ffffffff8efcfffff7ffef66g39/df7dg15",
  "/7g18/7ffdffddfff7g15/dffdfdg30/9ffdg34/2g16/cf5ffdfecfdbb3fffbff7ffffffffbffeffff67g3",
  "1/bg13/bbffbg38/ag10/efeg22/bg23/7g16/9bfb9g13/b3fbfffffffff7g25/bffffffffbfffdff6g21/"]

/-- Packed bitset 3 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask3 : Nat := sunMask% [
  "g26/bfbg39/aebfff7fffbff6g16/77g64/7g22/dffffeg23/ef6g27/9ffdddg66/bff7g86/dg17/bffdfd",
  "ffffffbg50/dg297/bbffffbg292/bg41/ag17/bfffbfffffffeff6g164/dffddg37/dg17/9fbf9defffff",
  "eg20/7g45/bbffbg13/bfffffag17/9fd9dfe7g22/ef7g45/dg18/7ffffcg16/ddfffdee7g23/67g389/dg",
  "34/3ffffbg17/dbf9g212/e6g36/7g17/7g48/dg15/7g21/dffddfff7g54/dg34/2g23/ecfdfb7ffffff7g",
  "16/67g45/bbg41/bg76/9bfbbg14/7g53/7g21/"]

/-- Packed bitset 4 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask4 : Nat := sunMask% [
  "g10/bg15/bfbg15/ag23/aebfffffffbffebg10/effffffffefeeg39/dg41/dffffeg23/eg29/9ffdddg66",
  "/bg107/bffdfdffffffbg14/dfdg33/dg56/bg26/dg219/bg17/bg12/77g260/bg41/eg17/bfffbfffffff",
  "eff6fffffffffbfffffff7g146/dffddg55/dfffdg74/bbffbg13/b3ffffcg17/bffbffe7fffffffbg10/d",
  "fffef7g45/dg18/7ffffcg16/ddfffdg18/dffffdfe77ffff66g418/3ffffbg17/9bf9g27/7g184/e6fffe",
  "g17/bg14/7ffffffffcefcfffff7ffef66g42/dg15/7g21/dffddfff7g15/dffdfdg33/dg34/2g23/ecfff",
  "b7ffffff7g11/effff77g45/bbg41/bg35/bg40/9bfbbg14/7g37/bg15/7g21/"]

/-- Packed bitset 5 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask5 : Nat := sunMask% [
  "g25/9bfbg14/bg23/baebfbfffffbffebg10/eg86/efffffefffffeg23/efeg27/9ffdfdg14/bg17/ag17/",
  "edg14/bffeg101/dffbffdddbfffffbg11/9ffdfdg33/ddg15/bg17/eg15/dffdffeffeffag20/cg218/bb",
  "g16/bbg274/bg53/eeffffafffbg10/effffffffbbg154/dffdddg48/efffff8fbf9fafffffeg67/bfbbg1",
  "3/bbffffeg11/efffffbffbffeffffffffbg14/eg47/dg23/cg17/dfffdeeg16/dfffffffeg390/dg34/bf",
  "bffbg17/dbf9g22/dg189/eeg16/cfdg27/eg53/dffdg37/dffddg19/dffdfdg33/dg34/ag16/cfdffffec",
  "fffbg19/effffeg32/bg13/bbffbg38/bg77/bfb9g14/bfbg35/bg12/dffeg21/"]

/-- Packed bitset 6 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask6 : Nat := sunMask% [
  "g25/9bfbg25/eeg11/baebg103/eg11/eg29/efeg27/9ffdfdg51/dg82/bg21/dg14/dffbffdfdg57/ddg1",
  "7/dg31/cfedffeffeg176/bffffbg55/bg298/bg41/eg11/eeffffbfffbg175/dffdddg36/cfffffeg11/8",
  "fbfbg74/bbfbbg19/eg11/efffffbffbg26/eg47/dg23/cffffeeg11/dfffdg26/eg390/dg39/bg17/dbfb",
  "g230/cfdg81/dffdg37/dg59/9ffdg51/cfdffdfecfdg26/eg32/bg13/bbffbg38/eg76/9bfbbg68/eg21/"]

/-- Packed bitset 7 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask7 : Nat := sunMask% [
  "fffffffffb9bg14/af9g15/afdfffeg17/aabebffffb9ffa9fffffffffbabaeffffeefeeg32/ddfffff8ff",
  "9g14/dffdfeeg14/bfcdffffeffffff9ff9g13/effffffaffbffffffff9ffdfffffff9ffbfdg14/abg16/a",
  "g17/abffffffffefefffaffefbg32/eefdg18/dfffddg19/aaf9ffefffcffffffffaffadbfa9dbfeffa9bf",
  "fb9ffffff9fbab8fefffeg13/bfbbdffffffdffbffffffffdfffffffabfdg14/ag21/affafeafefffbffbf",
  "dffffffffbeffffffffefaeg10/ebfdg246/9fffbfffffffdfffffffeg35/efff8fabbfabefffdg23/efeg",
  "10/bfbbg12/9fffffffdfffffffb99g13/dffdffdfffdg10/bafdfedcfffffafdfefafffffffffebafffff",
  "ffffafffffffffdfeddffffffbffbg15/afbg15/effffebg14/bfafffbfffffffeffeffffffffbbfbbg20/",
  "afabg11/bg14/bffbg17/bg17/bg14/bffbg23/bffffffffbffbfffffffdfffddg14/bbbbg23/9ffffffff",
  "bfbb99bb9fbfffffddffddffffffbbfbb9g21/bfdg19/dffddfbbfbbg19/cfff9fffffffffbbef9fa9dfef",
  "ffaffff98ffffffffbabffefffeg17/eg23/dfdbffbg13/dbfffeceffcffffffffbbfbcdbffcffffffddfb",
  "ffffffffdffff9fefffeffeag384/99g31/9bf9ff9fffbg13/9bb9g22/bb8g21/bbeg138/dffffffcg17/c",
  "efffeeeg11/bfffbfffffbfffffdg11/9ebfffffffffefag33/ddffddfdffddg13/dg22/ddfffdg18/dfff",
  "fdg30/dffbffffffffdg25/ag18/bffffaaffffffffdffbg10/bag22/eag11/bf9g10/ddf9abf9g19/9fff",
  "affffffffaffaffaadefffffffdfedcg20/bg11/eafeg10/bg11/ddffbfb9g14/bfbffffff9g28/bcfffff",
  "fffbfb9g20/ef9c"]

/-- Packed bitset 8 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask8 : Nat := sunMask% [
  "g10/9g15/bf9g15/ag27/bfffffbffebg10/effefffffefeeg39/dg46/eg23/effffffbg22/9ffffdg32/e",
  "g29/efffbffeg110/bfffffbg11/dg58/dg48/bg25/bg14/dg246/bfffbg91/efeg26/9g16/ddg19/dg31/",
  "eg11/eg11/eg11/efdffffffbg18/bg17/effffeg29/effefffffffffbg23/efeg128/dfffdg15/bffbg42",
  "/bg46/dg25/bbffbg19/cg23/effffffffbg10/efffeg47/dg23/cg40/dffffdfefffffffeg384/99g32/b",
  "ffff9g45/dg187/eefffeg23/bg17/deg10/efag43/dg61/dg122/eg22/eeg27/bbg77/bg97/bg37/"]

/-- Packed bitset 9 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask9 : Nat := sunMask% [
  "g10/9g15/bf9g15/bfdg25/bfffffdffbbg62/aff9g17/dfeeg22/effffffbffbg13/effffffag14/dg12/",
  "dg14/ag17/eg29/eg88/eeffffefffcg20/effeg17/eg23/dffffffdg11/dfffffffbbfdg48/bffbfdg35/",
  "dg246/bfffbg15/eg45/abeg27/efeg26/dfffffffdffffffffddg13/dffdffdfffdg23/efdfefefffffff",
  "ffefafffffffffag11/eddffffffbg18/afbg15/effffebg28/effefffffffffbfbg23/eg12/bg14/bffbg",
  "17/bg59/bg23/dg15/bbbbg23/9g25/dfffdfffffffbfff9g23/dg19/dffddfbbfbbg19/cfff9g19/efffb",
  "ffffbg10/afffeg45/dfdfffbg13/dffffecfffeg36/dffffdfffffefffag384/9dg34/9ff9fffbg41/8g2",
  "3/eg138/dffffffcg17/eefffeeg22/bfffffdg11/deg50/ddfdffdg14/dg82/dg11/dg59/dffbg11/ag23",
  "/eg27/bbg52/dg160/"]

/-- Packed bitset 10 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask10 : Nat := sunMask% [
  "g10/9bg14/bf9g15/bfdg30/bdffbg56/ddfffff8g17/dg28/effffff9g16/effffffag27/dg14/abg16/b",
  "g17/abffffffffefeg42/efdg22/dg20/bbfdffffffdffffffffbffbg11/bfbfff9g31/bfffdg18/dfffff",
  "ffabg16/ag29/effffffbfdffffffffbeffffffffefeeg11/bfdg246/dg11/dfffffffeg35/eg10/befffd",
  "g36/bg15/9fffffffdg23/dfffffffffdg25/dfefbfffffffffeg11/ag11/efdg25/bfbg15/eg20/bg16/e",
  "fffffffffbfbbg22/bbg147/bbbbg32/bfbbg25/bffbg22/bg21/dffddfbbfbbg23/9fffffffffbbffffff",
  "ffefffbfffffbfffffffffabffeg45/dfdfffbg13/dfffffffffdfffffffffbfbg12/ddg10/dffffdfffff",
  "ffffag384/99g31/9ff9ffffffbg40/bdg21/bbg139/dffffffcg17/cefffffeg11/bg15/dg11/deg10/ef",
  "eg33/dfffdffdffdg14/dg46/dg35/dg56/bg14/dffbg10/bag23/bg13/bg10/dff9abfbg23/bffffffffa",
  "ffbg15/eg35/ag122/"]

/-- Packed bitset 11 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask11 : Nat := sunMask% [
  "g10/9bg14/afbg15/afdg21/aebfbfffff9ffe9g10/effefffffefeeg39/dg17/dg22/edffffeffffff9g1",
  "6/effffffbg22/9ffffdg14/bg17/ag17/eg15/bffeg84/dffffffdg16/ddg11/dg11/dg50/ag17/eg21/a",
  "ffeffafffffbffffdfffffffffeffffffffefaeg260/9g19/eg35/efffcfeffffbffffdg52/9g31/dfffff",
  "ffffdg13/dfefdfffffffffeg11/eg11/eg20/bg18/eg17/eg22/afffbg10/effffffffbbg174/bfbbg36/",
  "bfbfbfbg72/bbfbbg19/efffdg13/9fe9dfeffffffff9dfffffffffefffeg47/dg17/dfffffeg16/cdfffd",
  "ffffffdg11/dffffdffffffffeeg384/99g31/9ff9ffbg17/9bf9g212/ceg21/bg11/dg11/9eg10/efeg40",
  "/dffdg14/dg22/ddfffdg18/dffffdg30/dg61/eeffffffffdg14/eg37/bg13/9bffbg38/bg35/bg25/bg1",
  "5/bfb9g14/bfbg35/bdg11/dg24/"]

/-- Packed bitset 12 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask12 : Nat := sunMask% [
  "ffffffdfdf9bg13/99fbfffbfdffffffff9bfdffbffbfdddg10/bffbf9fdffb99fffbffffffff9fbffffff",
  "fdfdg26/9ffffff9fdff9fffffb9feff9g14/dffdefdffdafafff8fffffcfdfff9ffff9g12/efffffeg23/",
  "dfdbfdffffff9fdbfdff8affaffag10/abffffffffdfdeffaf8bffffffffeffffd8ffeg34/cffdg19/b9fd",
  "9fffffff9aedbfffffff8ffdbfe9ff9fefeffff8ffbfbfeddf8bff9f9fff9fffffffbfefdfeeg16/9ffddf",
  "fffffff9bdfffffffdffbfdff8afd9fbfddffffffffcbdg13/bffbddaffaff8fdffdbffbfdffffffff9efd",
  "ffefffef8g11/cffdffffffffbb9fffffff9dbb99fbbf99g22/bbffffdfbbfbbbffffff99bff9g14/bbbdf",
  "fffffdg143/dfdbffffffff9b9bbffecg22/abfbfffffffaaabbf8f8bbffa9fffceg16/eeeg16/bbg12/bf",
  "9fffffff9fbfffffffffcfbf9fffffff8fbfbfefffdfefffffffffbfdfefdf8fffdfffefbfffffffbfafdf",
  "ffffffffafffffffffcfffdffffffdffbdfffffffbfffbffffedfddfefffffffffefbffffffffecffdfaaf",
  "f9f8ffa9ffffffffbfeffffffff9bfbbg23/bg146/bbabbg27/effbbbbbbbbbabfbg17/bbffbfffffffffb",
  "eg10/bfbg20/9bb99faae99g19/ebfb9fffeddfcfbbff9aa9dfafff9fffff9ffffffffbfbffeeg16/eeg23",
  "/9bfdf99ff9faeaf9fffffff8abfbfedffddddffdf8abf9f99ffdffffffcbfbfbffffffdbdffdefeffffbc",
  "ag20/dfffdg19/affbfffffffffafbbbfffffffcfffff8ab9fc9aa9dcdfffd88faf9ffffffaababfeeefff",
  "fabg10/8ff9dg249/bbbg13/bbbbfebbefbfffffffbffbffbbffbeffeffefffffebbbbfefffffebfafbfff",
  "ffffbfabfeg18/bbfbg140/ddg10/eeg10/eeffffefffffddffffccfffffeffffddffffdg11/edg11/eg21",
  "/dfdffdfffffffddfdffccfddfeefddfffffffccfffffffffcfdfddefdffdddcffdeddffdeeg10/cedffdf",
  "fffffcecg10/eefffffffffdfbbg10/9bffffffff9fag11/8bbg13/bffbffdf8aff9f9fff9ffbffffffffb",
  "fbaffffeg17/afbfffffffffdbfbffffffdf9bdbf8aafbg19/abffbffffffe88ffbcf8adfc89ffbeffafff",
  "fffffcf9affffffffdb9g11/ag11/9fbfffffffff9f99ff9fb9ffeffdffffffffbf9bffffffffdfdffffff",
  "fff8ffdg20/9ffdffeg17/9f9d"]

/-- Packed bitset 13 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask13 : Nat := sunMask% [
  "g25/9bfbg14/9ffdffbffffddg11/bffbfbfffff9dg94/efffffefbfff8fffffefffff9g17/eg29/dffffd",
  "g14/aeg16/ag17/bfffffffffefffffaffeg84/dg15/bffbffffddffbg20/dg34/dg15/aeg16/efdg19/af",
  "feffag20/effffeg267/dg19/eg39/8fafbffbbfffdg204/eg11/effffefffffafffbg10/effffffffbbg1",
  "74/bfbbg32/bffbbfbfbfbg73/bfbbg19/eg17/bfebffeg23/eg47/dg17/ceffffefffdddg11/dfffdffff",
  "ffdg11/dffffdefeg424/bffbffbg18/bfbffffffffbg203/eeg10/dg23/dg11/eg53/dffddg13/dg10/df",
  "ffdfffffffddfffdg18/dffffdg30/dg61/eeffbfbfffdg11/bffeffffeg32/bg13/8aefbg38/aefffbbff",
  "ffffeg48/bg15/bfb9g14/bfbg11/dfffffffffag26/dffeg21/"]

/-- Packed bitset 14 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask14 : Nat := sunMask% [
  "g10/bbg13/9bg16/9bfdffffffffdg16/dffffbd9g12/bfbg43/dg35/eg11/cfffffcg23/eg32/bfffffff",
  "fdffffdffaag26/dg17/effffdeffeg34/effdg22/dg20/9ffdbg19/bffddffbff9f9fff9g31/bffddffff",
  "fffffbffffffffdfffffffaag16/eg24/bffcffffffffbfdffffffffbefdffffffefag11/effdg258/dfff",
  "ffffeg39/cfabbffbbfffdg36/bbg14/bfffffffdg23/cfffbfffffffeg11/dfefdfefffffffefbfffffff",
  "ffag11/afffffffffefffdfffffffffbg33/eg11/eg10/effbbg10/eg36/bg147/bbfbg37/bbbbg20/bffb",
  "g21/bg22/dffddfbfffbg20/bffbg13/9fa9dfefff9fffff9g10/bffeg45/dfdfffbg13/dfffbffffffddg",
  "11/dfffdffffffdg11/dffffdeffffffffag384/bbg31/bffbfffbffbg14/bbbffffffffbfbfbfffffffff",
  "bbg23/bg140/dg23/eeg10/dg12/effffdg17/eg12/eg37/dffffffdg13/dg22/ddfffdfffffdg12/dffff",
  "dg33/bg58/aaffdfbfffdffbg10/bag22/bg12/bfbg10/dg30/bg14/aafffbbffbfffag10/bag10/bg11/a",
  "g13/bg11/ddffbff9g14/bfbbg20/ag23/bffdg20/bf9d"]

/-- Packed bitset 15 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask15 : Nat := sunMask% [
  "ffffffdfdg34/dffdffffffffddg22/dg12/dg47/dg11/eg17/dfffffdg71/dffdffffffdfdffdffffffef",
  "feg20/dfdg21/dg37/eg35/eg10/effffffdffffeg13/eddfffffffdg17/eeg19/ddffffffffdfffffffff",
  "dg25/cfdg45/dfffffefffefcg11/dg249/dfdg11/dg45/cfdfffffffffdg17/eeg33/dfffffffdg11/eg1",
  "1/cg11/eg39/dg23/dffffffdg26/efffffffffeg11/cffdfffffffcffedg357/eeg28/eg17/eg26/dffff",
  "fffeg11/cg10/ddfffdfffffffdfffdffffffdg11/dffffdeffffffffeg20/dg36/eg11/cg10/ddeefdfff",
  "fffddg11/efffffeeg19/ddg499/ddg10/eg11/eeg10/dg12/eg22/edg11/eg21/dfdg11/dfdg20/ccg21/",
  "ddcg21/dedg10/ecg11/efffffffffdg13/dg11/eg35/ceffffffffdg19/eg17/eg21/dfffdg43/cffedg1",
  "9/cg11/dg25/dg11/dfdfffffffffeg13/dg11/dfffffffffcffdg20/dfffffeg17/dfdf"]

/-- Packed bitset 16 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask16 : Nat := sunMask% [
  "g43/dffdffffffffdg87/dg102/dffffdg18/effeg10/eg12/eg132/ddg23/dg42/dg25/efdg46/effffeg",
  "40/dg38/dg187/dg11/dg30/eg16/cfeg27/efeg184/eg10/eeg10/eg342/efffffffeg11/eg73/dffffff",
  "fffefffffffffeefffffffffddg11/dfffdg18/dffffdefeg640/dg23/eeg10/dg12/eg22/eg47/dffdg20",
  "/dg10/dfffdfffffffddfffdg18/dffffdg30/dg23/dg13/eg21/dfeeg23/effffeg39/dg47/cfeedg19/d",
  "ffeg48/dg35/dfffffffffeffdg23/dffeg21/"]

/-- Packed bitset 17 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask17 : Nat := sunMask% [
  "g24/b9bfbffffcdffffffffbffbfffffffccfcfffeffffbbaebfbfbg21/efeeg38/9fbfffbfffffbg23/ef",
  "feff9fbfff8g29/efeeg26/9ffdfdg12/bfbfffaffefffffffffeag10/efcff8fbdg74/dfffddg39/dffff",
  "fdddg18/dffffdg33/ddfffffffdfbdffbfbfdf8ffcdfffffffffeg15/8fbddfeffeffbg20/cffffeeg26/",
  "9fff9fffffff9fbffbffbfbbg22/bfffffdfbg11/bfbg15/dg35/bfff99ffffffb9ff99g19/bbfbg14/9bf",
  "d9f9g22/bbfffdg30/dg11/99bff9fffffdg22/bg13/8bafbdfbbg21/efeg147/bg11/bfffbg20/eefffff",
  "ffffeeffffaeffffbfefbg19/bbg166/bfbfbbg30/efffffafbffbafbfbfbfbg64/bfffbffbfbbfffeffff",
  "fffffbfffffeffbffffefffafffffbffbffbg19/efffefeg39/dfffdfdffffeffeg10/effffeffffecfeff",
  "ddfffdfdfefdg18/dffffdefeg270/dfdfffffffffdfffffffdfffdfbg10/bg10/dg11/dbdg83/bfffffff",
  "bbfbffbg18/bfbg20/bg167/dg23/eeg10/dfffffdg29/eg47/dffdffdffddfffddg19/dffddfffffffdff",
  "fdg19/dffdfdg30/9ffdfffffffff9bdf9g11/bffffffffafffffffffeeffffacbdffcfecffbbbg15/affe",
  "fffeeeg31/bffffffffbffbf9bffbg31/effffffeefffbbg65/bf9bf9bfb9g13/abfbg11/dg32/afffdffe",
  "g21/"]

/-- Packed bitset 18 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask18 : Nat := sunMask% [
  "g25/9bfbg25/ccfefffefffffbaebg103/efffffbfffffeg59/9ffdfdg51/dg119/dfffffdfdg57/ddg15/",
  "bfdg31/8ffddfeffeg108/dg72/bg55/bg298/bg53/aeffffbfffbg223/eg11/eg79/bfbbg19/effbfffff",
  "fffafffffbffbg74/dg28/ecg11/dfefdg358/bg98/bg18/bfbg224/dfffffdg83/dffdg25/dfffdffffff",
  "fdg59/9ffdg50/bcfdffdfecg61/bg14/bffbg38/eeg76/bfb9g28/dg61/"]

/-- Packed bitset 19 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask19 : Nat := sunMask% [
  "g25/9bfbg14/bg10/ccg11/baebfbg23/efeg75/efffffbfbfffeg29/efeg27/9ffdfdg14/bg17/ag17/bd",
  "g119/dfffffdddg23/dg33/ddg15/bg17/eg15/9ffddfeffeffbg20/cffffeg267/dg59/cfeffffbbg171/",
  "bg36/eg10/eeffffaeffffbfffbg19/bbg208/bfbffbbfbfbfbg73/bfbbg13/bfffffeg11/efffffbffbg2",
  "2/efffeg47/dg23/effffecg11/dfffdg18/dfffffefeg331/bg92/bbfbffbg18/bfbg212/eeg10/dfffff",
  "dg29/eg53/dffdg25/dfffdfffffffdfffdg19/dffdfdg30/9ffdg34/ag15/befdffdfecffbbbg15/bffef",
  "fffeg32/bg13/9bffbg31/effffffeefffbbg71/bfb9g14/bfbg11/dg36/dffeg21/"]

/-- Packed bitset 20 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask20 : Nat := sunMask% [
  "g25/9bfbffffcg20/cffcfffeffffbbaebg67/9g11/bg29/9fffff8g59/dffdfdg14/bfffbg26/cff8g81/",
  "dg46/dddg23/dg33/ddfffffffdffdffffbg33/bfffdffffeg23/dg32/dfff9fffffff9fbfffffbfbbg30/",
  "bg185/dg11/9bbffffffffdg36/cfeffdg222/efffffaeffffbfefbg315/bfbbg19/efffffffefffefffff",
  "bffbg74/dfffffffeg33/dfffdg18/dg304/bg34/bg84/bg13/bg18/bfbg20/bg167/dg41/dg29/eg47/df",
  "fdfffffddfffdg20/dffddfffffffdfffdg55/dffdg10/bdg13/bg24/bfffffdfecg23/eg37/bffffffffb",
  "ffff9bffbg31/effffffeeg70/bf9fffbfb9g28/dg36/dg24/"]

/-- Packed bitset 21 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask21 : Nat := sunMask% [
  "g25/bbfbffffcg20/cffdfffefffffbaeg68/bg47/9g59/dffdfdg14/bg162/dfdg57/ddfffffffffbffff",
  "fbfdffffcg35/eg60/bfffffffffbfffffbfbg217/dg11/bbbffffffffdg36/dfeffdg222/effffffeffff",
  "bfefbg223/eg91/bfbbg31/afffffbg82/effeg27/dfffdfdfffdg297/dfdg17/dfffdg35/dfdg116/bfbg",
  "230/dg86/ddfffdg20/dffddfffffffdg59/dffdg10/bg33/effffffeffffdfecg61/bffffffffbfffffbf",
  "fbg38/eeg72/bffbbfb9g28/dg61/"]

/-- Packed bitset 22 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask22 : Nat := sunMask% [
  "ffbbffdf9f99ffffddffffffdf9b99df9b9dffffffdfbfd9ffffffdfff99g12/df9f99dfdbf9df9bb9df9f",
  "b9fffbbbdfdbffffdfffff9b99fcff8ace9f9affff8fddcffacc9f9acc8f8fffffffccff8acfcfcecccf8a",
  "eeafaaccaf8acc8fcbdd9ffbcc8f8affffffeeffaacecffacceffffd9f9fcdba8afc9a98effaaacdca89cc",
  "8ad8eeafaaffffffdd9b99ffffffcccfc8eeaaafccafafcc8f88cccefcffffffcc9fa8eeebaafecaf8cccf",
  "fffc8a88fe8a88fcfa98fffb88fdca8ffffffffc8a8afffffffc8f88ffceccfccf8cfeaaaafefa88ffaa88",
  "fd8ff8fcca88fc9faafeebfafffaf8fccffffcfa88cc8aaacc9a9eeffacacdeac9fc8af8dd9f99fffffffc",
  "8ac8ffffffccff8fffffffee8a88cc8b88ec8af8cc8a88ec9fa8ffffbbcfcaf8cccffffccaf8ffbbbbfffb",
  "bbfffbbbfffbbbffbbbbg20/bbbbffffbbffbbbbffbbbbffbbbbffbbfbffbbbbffbfbbffffbbg138/cf8b8",
  "acfdb9aeffbaacdcb8fcccb8acc8b8affffffcc8f8affffffccdffaeeabaacc8b8adc8b8acc8bfaccdffef",
  "fffffeeefaacecbfbcccffffcabfafcca88ecfef8effa88edcaa8fcca88ecda88ffffffecca88ffcecdeee",
  "faaeeeaaaecceccecda8cfccefaecca88eeffaaeeebaeefcaf8fccffffcca88cc9e88ccfa99effa88cfda8",
  "8ccdb88dd9a88ffffffcc9a8fcf9b88fcdf88efbaaacc9a9fcdbf88cebaf8dc9a88ccbfa8fefbbacfdaf8c",
  "cdffffdfbb9eefeefeebabffffbbbffffbbeebbabeebaabffffffeebabfefbaabeeffabeebaabffbbbbfef",
  "eefefbafbfebaabfebfabeffbabfefafbeefffffebaaffdff9dfd9b99ffff99ffdb99ffbbbbfd9b99g14/d",
  "f99fddf99ffbbbbfd9b99fd9b99fddff9fd9b9dfd9fb9fffbbbfffbf9fddffffd9b99fcceedff9a9ffffa8",
  "9fdcecdfd9b99fccecdfffffffcdecdfffb89fccf89febaabfc8a99fe9a89fc8ff9fd9bf9fcffa9feebabf",
  "ffffffecfffff8f89cdfa98g12/cdfedcdcff98fcfa98ffffffccfa98cffa98cdffdcfefbbaccfa98fffff",
  "feefefeccfa98ccffbceffbfadefaf8ccfffffdfbbdfcba9accbad8effa99fdef98g18/eeaabacfaab8dce",
  "ffceeaabaedaa98ccea99ccaaf8ccef98ccbfb8eeebbafeeafacceffffeaa99dcca8cdcdfdcfffbffffeea",
  "edf8b8cdc8a8cfffffffc8aacdfcecefeefaeffbaaeffffffde8a8cdc8bfcdc8a8cdcbfacfeebfedecefdd",
  "ccffffc8f8cg121/cdbcfcc9f98fffb99fddb8fcc9b8g13/cc9b8ccf9bd8eeffaaefbfaacc9b8cccdb88ec",
  "fbf8cc9b88dc9fa8fefbaaffffffccdffffcdb8adc8a88dc9a98fffaaaddcb88defa88de8a8fffffffdc8a",
  "98df8ba8decfc8ffffffdeaa88feaaaadc8affdc8a98dd9fa8ffebaadecaf8dccffffc8a88cd8af8cc9af8",
  "ffffffcdcaf8fc9af8eeaaffffffffcc8ff8cf8af8eefffaeeaaffdc8af8cc8af8deaaf9cc8af8dc9ff8ff",
  "fbfbeeeafafcdfffff8ff8dcfaf8fc9ab8fffa8cffca88dccfccdc8a88ffffffdc8af8df8ac8dcff89feaf",
  "aadc8a89dcfa88dc8af8feaaafdc9fa8ffefaafecafffccfffff8f88ff8a8fcf9a9feffb8fdfdbdfcf8a9f",
  "cf8f8fffffffcffa8fcf8a8fcfcf8feffaafcf8a8fcf8a9fcffaffffffffefbfafefebefcfceffcfcfffff",
  "8a8ffd8a8bfc9af8fffa88fddb9ffffffffcfa88fffffffc9a8fff8a8afccf88feaaaafe8a88feaaaafc8a",
  "fcfcfa88ff9fa8fffffffecaf8fccffffc8a98g120/"]

/-- Packed bitset 23 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask23 : Nat := sunMask% [
  "ffbbbfdf9b99ffffddffffffdf9b99df9b99ffffffdfbf99ffffffdfff99g12/df9b99df9bf9df9bb9df9f",
  "b9fffbbbdfdbffffdfffff9b99fcff8ace9f9affff8fddcffacc9f9acc8f8fffffffccff8acfcfcecccf8a",
  "eeafaaccaf8acc8f8bdd9ffbcc8f8affffffeeffaacecffacceffffd9f9fcdba8afc9a98effaaacdca89cc",
  "8a98eeafaaffffffdd9b99ffffffcccf88eeaaafccafafcc8f88cccefcffffffcc9fa8eeebaafecaf8cccf",
  "fffc8a88fe8a88fcfa98fffb88fdca8ffffffffc8a8afffffffc8f88ffceccfccf88feaaaafefa88ffaa88",
  "fd8ff8fc8a88fc9faafeebfafffaf8fccffffcfa88cc8aaacc9a9aeffa8acdea89fc8af8dd9f99fffffffc",
  "8a88ffffffccff8fffffffee8a88cc8b88ec8af8cc8a88ec9fa8fffbbbcfcaf8cccffffc8af8ffbbbbffbb",
  "bbfffbbbfffbbbffbbbbg20/bbbbffffbbffbbbbffbbbbffbbbbffbbfbffbbbbffbfbbffffbbg138/cf8b8",
  "acf9b9aeffbaacdcb8fcc8b8acc8b8affffffcc8b8affffffccdffaeeabaacc8b8adc8b8acc8bfaccdffef",
  "fffffeeefaacecbfbcccffffcabfafcca88ecfaf8effa88edcaa8fcca88ecda88ffffffecca88ffcecdeee",
  "faaeeeaaaecceccecda8cfccafaecca88eeffaaeeebaeefcaf8fccffffcca88cc9a88ccfa99effa88cfda8",
  "8cc9b88dd9a88ffffffcc9a8fcf9b88fcdf88efbaaacc9a9fcdbf88cebaf8dc9a88ccbfa8fefbbacfdaf8c",
  "cdffffdfbb9eefeefeebabbfffbbbfffbbbeebbabeebaabffffffeebabfefbaabeeffabeebaabffbbbbfef",
  "eefefbafbfebaabfebfabeffbabfefafbeefffffebaaffdfb99fd9b99ffff99ffdb99ffbbbbfd9b99g14/9",
  "b99fddf99ffbbbbfd9b99fd9b99fd9ff9fd9b9dfd9fb9fffbbbfffbf9fddffffd9b99fcceedff9a9ffffa8",
  "9fdcecdfd9b99fccecdfffffffcdecdfffb89fccf89febaabfc8a99fe9a89fc8ff9fd9bf9fcffa9feebabf",
  "ffffffecfffff8f89cdfa98g12/cdfedcdcff98fcfa98ffffffccfa98cffa98cdffdcfefbbaccfa98fffff",
  "feefefeccfa98ccffbceffbbadefaf8ccfffffdfbbdfcba9accba98effa99fdef98g18/eeaabacfaab8dce",
  "ffceeaabaedaa98ccaa99ccaaf8ccaf98ccbfb8eeebbafeeafacceffffeaa99dc8a8cdcdfdcfffbffffeaa",
  "edf8b8cdc8a8cfffffffc8aacdfcecefeefaeffbaaeffffffde8a8cdc8bfcdc8a8cdcbfacfeebfedecefdd",
  "ccffffc8f8cg121/c9b8fcc9f98fffb99fddb8fcc9b8g13/cc9b88cf9b98eeffaaefbfaacc9b8ccc9b88ec",
  "fbf8cc9b88dc9fa8fefbaaffffffccdffffc9b8adc8a88dc9a98fffaaaddcb88defa88de8a8fffffffdc8a",
  "98df8ba8decf88ffffffdeaa88feaaaadc8affdc8a98dd9fa8ffebaadecaf8dccffffc8a88cd8af8cc9af8",
  "ffffffcdcaf8fc9af8eeaaffffffffcc8ff8cf8af8eefffaeeaaffdc8af8cc8af8deaaf9cc8af8dc9ff8ff",
  "fbfbeeeafafcdfffff8ff8dcfaf8fc9ab8fffa88ffca88dccfccdc8a88ffffffdc8af8df8a88dcff89feaf",
  "aadc8a89dcfa88dc8af8feaaafdc9fa8ffefaafecafffccfffff8f88ff8a8fcf9a9feffb8fdfdb9fcf8a9f",
  "cf8f8fffffffcffa8fcf8a8fcfcf8feffaafcf8a8fcf8a9fcffaffffffffefbfafefebafcfcaffcfcfffff",
  "8a8ffd8a8bfc9af8fffa88fddb9ffffffffcfa88fffffffc9a8fff8a8afccf88feaaaafe8a88feaaaafc8a",
  "fcfcfa88ff9fa8fffffffecaf8fccffffc8a98g120/"]

/-- Packed bitset 24 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask24 : Nat := sunMask% [
  "ffffffdfdffdg14/bb9g15/bfddg24/dfdfbfdfdbg18/bbdfdg21/df9fffffffffdddffffcff9g14/dffdf",
  "ffcg11/afabffffffdecffffd9ffbfeffeg11/abfeeg10/ddfdg12/dffffffdffffdffbffbg17/dg14/bff",
  "fffffffdffffdg12/dffffdfffffbg17/dg19/ddfdg20/ccfceffcffcg11/effffffffefccfddffcfeefee",
  "ffdfeefefffeg13/dfffdffffffffbg10/dffffffaafag13/e8ff8g32/9bf9ffffffff9ffffffffbffceff",
  "fffffffddafdg10/bg39/bffbffffffffbbbbffffffffbbbbffbbg10/bfbg151/dfdfbfffffffdffffffff",
  "bbg13/eebfag16/bfffffffffe8bafdfdffffeg10/efffefcecbg25/dfffffffddfffffda8ag12/ecce99f",
  "fcefdg11/afffffffefaaefddefaeeeeeeeeffaaeeffafefeafffffffffddecdg10/9g11/dffffbceg16/8",
  "ffffbfcg10/aeg11/dfffafcfffefeffffbdg21/bbdg25/effeg14/eg20/eg20/effeffeffffffffeffeg1",
  "4/efffffffffbf9dg14/bbbbg20/dff9ffffffffbfbbfffffffffb9ffddffdg10/b9ffffbbfffbffffffff",
  "fddbfdg19/dffddffffbbg21/bf9fffffffffbabg10/89fdfffbg10/abfeffabg16/cdg22/ddfdffbbg18/",
  "effffcfffffffffbbag18/eefffedfffbdeffffedffafffffffffdfbbdffffffdfbfddfffffffdfffdg19/",
  "eeffaffaafaffffffffag21/eefffeeebfbaeeffbag15/e9dg248/9f9dg13/d9b8g13/edff8ceffffag36/",
  "dfffa8ffffeg16/bbeg138/dfdffffc9eg14/ecefffefcag10/abfffffffffdfbffdfbbffeefeffdeg10/e",
  "febg22/dffdffffffffdfddfddfdg14/ddg27/ddffddg12/dfdg33/df9fffffffffdfdg24/effffbag11/b",
  "ffffffffdfbfffdffbg10/bg46/ddfdg28/afaffffffffabeaffffffffafeafd9afcfffeffffdg11/cg12/",
  "efeg120/"]

/-- Packed bitset 25 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask25 : Nat := sunMask% [
  "g26/bf9g15/bfdg31/dffbg44/dg11/ddfffffcff9g14/dffdg26/efffffffffbg19/eg11/dg15/dg14/bg",
  "92/dg43/eeffefffffdg23/eg17/eg23/dg43/efffeg32/bbfdffffffffbg11/eeg11/bfdg250/bg31/eg3",
  "2/bg26/efeg34/dffffffffdg14/dffdbg27/afefffefag10/bafffffffffafffffffffdfeg29/bg23/bg2",
  "9/ag35/bg132/dg15/bbbbg23/9g21/bfffffffdg10/b9g21/bg21/dffddffffbbg21/bf9g23/bg16/bffe",
  "g44/dffdffbbg60/dfffbdfffffefffafffffffffdfbbdg43/eeffafffbfbg42/eefffeg15/efdg250/9dg",
  "14/bf9g14/dff9cfffffbg40/b8g22/beg138/dffffffcg16/eeeg30/bffdg11/deg13/bg36/ddfdffdg14",
  "/dg82/dg11/dg59/dffbg10/bg49/dg28/ag29/eg22/eg12/eg122/"]

/-- Packed bitset 26 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask26 : Nat := sunMask% [
  "g26/bg17/bg35/dg19/bbg26/bfffffffffdddffffcg36/afbbfffffffeffffff9ffbg17/bfeeg10/dg27/",
  "dffbffbg32/bg27/dffffdg23/dg22/dg30/dg11/eg17/cg13/efffeg13/dfffdg19/dg27/cg32/9bfdfff",
  "fffffdg11/cg10/ddbfdg10/bg39/bg11/bbbbffffffffbbbbg14/bfbg172/bg14/efbfbg16/bfffffffff",
  "ebbbg19/eg42/ddfffffdag14/efcfdfffceg21/efaffffdeffffffffefffffeeffbfefeg10/ddg13/bg11",
  "/dg23/dffffbg12/beg15/efcg10/bdg21/bbdg128/bfbg15/bbfbg20/dff9ffffffffbfbg10/bbffffffd",
  "g10/b9g19/ddbg21/dffddg27/bg11/bbbg10/bbg16/bbffffbbg17/dg22/dffdfffbg23/dfffffffffbba",
  "g24/dfffbdeffffeg13/dfbbdffffffffbg10/dfffdg20/effaffaafbffffffffag33/eeffbag16/bdg248",
  "/bg17/9bg18/dcfffffbg36/dffff8g21/bg140/dffffffcg16/eg47/dg49/dfdfffdg17/dg47/dg45/dfd",
  "g29/bag11/bg10/bffffffbg10/bg80/bffffffffeg11/bffbff9bfdffffffffdg11/cg135/"]

/-- Packed bitset 27 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask27 : Nat := sunMask% [
  "g26/bf9g15/bfdg31/dg59/ddfffffcff9g14/dffdg17/bffffffffefffffdfffbg19/eg11/dffdg19/dff",
  "ffdffbg20/dg14/bg56/dg22/dg20/cefdefffffdg11/effffffffeffffdfffdg11/efefffeg13/dfffdg2",
  "6/aafeg14/affcg33/bfdffffffffbg11/eeg11/bfdg282/eeg19/bfffffffffeffffdg60/dg23/cffd9ff",
  "fefdg11/efffffffefffefdfefag10/bafefffffffafffffffffdfeddg10/bg16/bg23/bg12/bg16/eg12/",
  "bg22/bbg147/bbbbg23/9ffffffffbfbbg13/dfffdg10/b9g21/bfdg19/dffddg27/bf9fffffffffbbg12/",
  "bfffffbg10/bbg22/ddg22/ddfdffbbg23/dfffffffffbbbg24/dfffbdeffffefffafffffffffdfbbdg43/",
  "efffafffbfbffffffffag27/effffeeefffeg15/e9dg265/dbbdg14/dffdcfffffbg41/8g21/bfeg138/df",
  "fffffcg16/ecefffffeg11/bg15/dg11/dg11/efeg37/dffdffdg14/dg94/dg44/bg14/dffbg10/bg49/dg",
  "28/afbffffffffeffeffffffffeffafffafcg20/eg12/efeg120/"]

/-- Packed bitset 28 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask28 : Nat := sunMask% [
  "ffffffffbg33/dfbg13/9bg14/dfdfffdg19/bbdfdg33/dddffffd9fbbffbfbg21/df9bffbfbbffffffdf9",
  "fffff9ffbg16/bbffdg10/ddfbfffffffffbfbffffffffdffddfdbfdbffffbg20/dffd9ffffbffffffffdb",
  "f99g12/dffffdg23/dg19/dffdffffffffdfffeg17/dfeffcg17/dffffffcg13/efffeg17/dffffffffbff",
  "ffffafffdg11/dbffdfffffffffefcfffffffcg24/9afcffffffffdg11/dg10/ddffdg10/bg17/bbg20/bf",
  "fbffffbbffbbbbffffffffbbbbg14/bfbg160/bg11/bbfeeffafffffffefbg10/effffffbbg11/bbfeg17/",
  "efffag31/effefffddffffeca9feffabfffffffefcedfffcefffeffbffffafffffffffdff9fffdffffffff",
  "fefffffeeffbfeg12/ddfbg11/bffffaffffffdg11/eeg10/8ffffbfffffffcffffbeg10/9dfffafcg10/b",
  "dg22/bdg128/bfbg15/bbfbffbf99g14/dff9ffdf99g14/9b9ffffffdffffffff9fb9g20/dffbffffffffb",
  "fbffffafffddfddfddfdffdeecg16/bfffeffbbffbbbbg10/99ff9g13/a9ffffebg14/dff9g25/dfffbfcf",
  "afag17/bfffffffffbfbg12/effefeffffffcfffffeffffeg13/dg23/dffddg20/eefaffaef9fdffffffae",
  "bg15/bafag12/eeg20/b9g26/bfbg17/bg11/bg21/bg11/bfbg23/bg129/bg15/ef9fdg15/9fccffdff9ff",
  "ffeag30/df9ff8feffeg18/bffffffffbfbffffag11/bdbdfbb9fffffffdf9e98ff9ffdffffcag30/df9ff",
  "cffffabfedg10/ddfb9g18/dg11/eeg10/cg30/dg16/dg39/bfffffffffdfddffffffdffe8fffffffffcef",
  "afffaffffffbbffeffaffffffdfffddfffff8ffffffffdfeeg36/effbffdfdfffffffffdfeg12/effffeaf",
  "fffdffffffaffffffffdffbfffffbg14/efffffeg25/bffffffeg28/bf9ffffffbffffffffeeg10/bfbbff",
  "9bfdffffffffdffdffffffffdg11/dffdg120/"]

/-- Packed bitset 29 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask29 : Nat := sunMask% [
  "g42/dg15/dg17/dg25/dg35/dddffffddg45/dfdg64/dffdg32/dffdg14/dffdg13/dg64/eg17/dfeffcg1",
  "7/dg20/efffeg17/dg15/efffdg15/dg11/efffffffcg36/dg22/ddffdg270/eeg10/eg53/efffeg31/eff",
  "efffddffffedeffeffeffffffffefcg18/efffffffffdg16/efffffeeffffeg32/effffffdg11/eeg10/cg",
  "12/cfffffeg10/ddg17/dg23/dg155/dg20/dg17/dg17/dffdg43/dfffdg10/eg20/eg21/dg17/dffffeg1",
  "8/dg25/dfffffefeg56/cfffffeg18/dg26/ddg20/effefffffdfdg40/eeg288/dg17/dg14/eg35/efeg37",
  "/eg14/dfffdg23/eg31/dfffffffffeffeg11/dg22/dg11/eg11/cg47/dg49/dfddfffffffffeeffffffff",
  "fcffeg14/effeffffffdg19/dfeeg36/efffffdfdfffffffffdfeg23/dffffffeg32/efffffeg257/"]

/-- Packed bitset 30 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask30 : Nat := sunMask% [
  "g42/dfbg35/dg19/bbg36/dddffffd9ffbffbfbg27/bfbbffffffdf9fffff9ffbg17/bg37/dfffdfdbg46/",
  "dfffdg12/dffffdg23/dg35/eg17/dg22/dffffffcg13/efffeg17/dg19/dg12/bffdg11/cg32/9bfdffff",
  "ffffdg22/ddffdg267/bffeeffefffffffefbg18/bg11/bbg19/efffeg38/ddfffffdaffeffaffffffffef",
  "cffffffeg11/eg16/dfffffffffefffffeeffffeg27/bg11/dg12/eg10/8ffffbg12/beg10/ddfffffcg11",
  "/dg22/bdg128/bfbg15/bbfbffbfb9g40/bffffffdg10/b9g20/dg22/dffddfffffffffecg16/bg11/bbbg",
  "10/99g16/a9ffffebg17/dg25/dfffbfefafag17/bfffffffffbfbg24/dfffffeffffeg13/dg23/dfffdg2",
  "0/effafffef9ffffffffaeg16/bafag12/eeg270/bg17/9g17/9fccfffffbg38/bffafeffeg46/bfffffbd",
  "fffffffdfffdg43/dfffffffffeffeg11/dg22/dg11/eeg10/cg30/dg16/dg39/bfffffffffdfdfffffffd",
  "fff8fffffffffdffffffbg20/dg19/dfeg43/dfdfffffffffdfeg18/ag11/bg11/bfffffbg101/eg12/bbf",
  "ffbfdg11/dg144/"]

/-- Packed bitset 31 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask31 : Nat := sunMask% [
  "g42/dfbffbffffffdfff9g17/dg23/bg35/bfdddfffffffffdfbf9g20/ddf9bffbfbbffbfbfdf9g26/bdff",
  "fffddg17/efeffeffeffdddfddfffffffefffeg19/ccfdcefefffefeffffddfddg12/cddffcg13/effffff",
  "dffdfffffffeffffffffbg14/eaffag15/efdfeef9ffebebafefbbeffbbdg14/dfffffeeffffffff8fdfff",
  "ffdfbb9fffffffefabffffafffdg12/bf9dffffffff8fdffffffffcff9fffffffffbfbg20/ddffcffffbff",
  "fcffcfcdffffddbfdfffffffffbbffffbbg35/bbffffbbffbbbbffffffffbffbg14/bfbfffffbg145/effb",
  "bfeffbbg13/eeg10/efbfbg13/eebbfbeffffffffbfbg18/efffbbffffffeg17/eefeffeffefffddffffff",
  "fffeefag10/cffffffeffffeffffefeffeefffffddbg14/efffffeeefffefefffffdffffddg12/abffffaf",
  "fffdfdg12/effffffff9f9ffffb99ffdff8fffabaffbbffffbfd9g22/bag15/bb9g129/bbfffffbfffdffd",
  "ffffffffbfb9g16/bfffdfbfffbbbfffffffff9ff9g14/9fb9g20/9ffbfffffffffabffffeffffdffdffff",
  "fffefeg17/bb9fefffdffbbbbffabbfff9bf9g16/b9fffffbfffffffedfffffffb9g18/dfffddfffffffef",
  "ab9g12/dffbb9fffffffeffbbg24/cdfffdeg11/ccfffffdfbbdfffffffefaffffffbffdffd9g20/afbadf",
  "feb9ddfffdeebabaefbbbefdfbfbg18/eeefbaffffffecg17/eg23/eaf9cffffffffbffeffffdffeefbfff",
  "bfbg27/bfbffeeffeffeffffcffffffbfbg127/eeg14/dg21/9fdcdfffdbfefffeg11/edddfdg15/bffafe",
  "fffafffffffddffffffffbg18/ddffdfffffffdfffdg32/eg22/dg12/effffdefffffdg23/dfff9fffffff",
  "eafffffffffdf8ff9fffffbfffffffeaffffefffffdbff9g12/ddfffdfffffffeeffffddfffffdg10/efab",
  "ffffaffffdfdfffffffdebe9fffffffdf8fffdffadffeffbffeaffffeabffdg18/ddg17/dfffff9g15/eff",
  "bffdfdfffffffffdfef9fffffffcfff9fdffedfdfcf9feffabfefebfffffbdg19/efefffefeg31/bffdffd",
  "g29/bg12/efeffbeg22/bdfffffffefffdfdfffffdffbdg120/"]

/-- Packed bitset 32 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask32 : Nat := sunMask% [
  "g42/dfbfffffffffdfffdg41/bg37/dddg11/bfbg20/ddfdg13/df9g26/bg41/dg35/dg17/dg12/dg28/dg",
  "35/eg17/dfefffffffeg12/dg20/eg21/dg15/afffdg12/bffdffffffffag10/cg36/dg11/cg10/ddbfdg5",
  "3/bg20/bffbg14/bfbfffffbg169/eeg10/efbfbg15/bbg11/bg20/efffbg31/effefffddfffffffffeefa",
  "g10/cffffffeg11/efffffffffdg16/efffffeeefffefeg25/bffffaffffffdg12/eg10/9ffffbfdfffffc",
  "fffbbeg11/dg22/beg15/bbdg130/bg21/bfb9g20/dfffffbbbg29/b9g20/dffbg10/bffffeffffdffdfff",
  "ffffefeg17/bfffeffffffbbfbfffffffffbf9g16/b9fffffbg16/b9g18/dg12/efafbg17/bg11/bg24/df",
  "ffffeg18/dfbg21/dffddg22/bafffef9ddfffdffbebg31/eeffbag304/dcfffffbfffffeg32/bffafeg21",
  "/bg139/dfffdfffffffeg10/dffffdg25/dfffdg12/dffffdg34/bfffffffffdfdfffffffdfff9ffffffff",
  "f8ffffffbg10/afffffffffdg19/dg42/bffdfdfffffffffdfeg18/effdfdffffffbg11/bg22/efffffeg8",
  "0/eg28/bdg23/dg120/"]

/-- Packed bitset 33 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask33 : Nat := sunMask% [
  "g42/dg33/dg61/dddg51/dfdg64/dffdg32/dg17/dffdg13/dg60/eg21/dfeg20/dg14/dfffffeg21/dg15",
  "/efffdg14/ddg19/cg35/ddg11/dg10/ddg375/effefffddfffffffffeefeg10/cffffffeg11/effffffff",
  "fdg16/effffffeefffeg32/effffffdg12/eg10/dfffffddfffffcfffefeg10/ddg41/dg155/dg38/dffdg",
  "14/dffdg20/dg23/dffdg31/efffdg17/dg17/dg23/dg31/efeg56/cdg23/dg26/ddg23/efffffdfdfffdf",
  "ffffeg31/eg412/dfffdg55/dg12/eg11/dg27/dg18/dffffdg29/dg12/dg49/dfdfffffffdefedfffffff",
  "ffcffffffedffeffffffeg28/ddg39/efffffdfdfffffffffdfeg18/effffdffffffeg34/efffeg257/"]

/-- Packed bitset 34 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask34 : Nat := sunMask% [
  "g42/dg33/dg63/dg53/dg65/dg35/cg17/dg15/dfdg80/dg22/dg30/dg11/dfffffffffefffffeg19/dg56",
  "/dffcffffffffdffcg378/effeffeffeg14/effeg17/effffeg33/efffffffeg30/efffffeffffdg14/eff",
  "ffffffdffffffffdffdffcg17/dg23/eg17/dg249/efffffeffffdffdfffffffffeg25/dg17/dg41/dg18/",
  "dg14/eg14/dg118/edffffddffffdg92/effdg354/dg59/dg52/dg18/dg34/dg12/dg38/efffffeffffdfd",
  "fffffffdffeg10/dfffdffedg15/eg69/dfdfffffffffdfefffffffffdfffdffffedfdfcg11/efffffffdg",
  "21/eg43/dg217/"]

/-- Packed bitset 35 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask35 : Nat := sunMask% [
  "g42/dfbffbg28/dg61/dddfffffffffdg41/df9g26/bg25/eg12/dg10/efffeg19/edffcffffffffefffff",
  "dffdg12/dg64/bg19/eg11/efbfffffbdg14/dfffffefffffffff9fffffffdfbf9fffffffefafffffafffd",
  "g12/bffdffffffff9g10/cg12/bg22/ddffcffffffffcffcfffffffddbg11/bfffffbg58/bg17/bg273/ee",
  "feffeffefffdg10/eefag17/eg14/eefffffdg16/effffffeeg30/efffffaffffdfdg12/effffffff9g11/",
  "dff8ffffffffbbffffbfd9g23/ag15/bf9g129/bg22/bffbg41/bg38/bffbfffffffffafffffeffffdffdf",
  "ffffffefeg17/bfffefffdffffffffabffff9bf9g17/bfffffbg17/9g18/dfffddfffffffefef9g55/dfff",
  "dg19/dfffdfffffffefag37/efffeffddfffdffffffefbbfefdfbfbg19/efffag521/9ffffffffbg41/bff",
  "9g12/dffffdffffffffeg11/dg10/efbfffffbffffdfdfffffffdg13/9ffffffbdffeg11/eabg21/dg43/b",
  "ffdfdfffffffffdg15/dffffedfdfdg11/ebffffffdg21/efffffeg34/dffdg44/eg35/eg136/"]

/-- Packed bitset 36 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask36 : Nat := sunMask% [
  "g10/bbg20/9fdfffffffdfbfdg11/dg15/bfbbfffffbffffffdf9fbfffffbbg24/eeffbbffffbfdddffbff",
  "ffffcccfdfffffffddffdfffefdeecdfdeeeafbbcdff9ececffffdfffbg12/effffbceeg10/dff9fffffff",
  "fefeffeffeffdffffdffffffeefffeg18/dedffeefefffcfefffeecffceefefeffffffceg15/dffffffffd",
  "ffdg15/bbfffdbdffffffffd8fdag14/eedcfeffffffaefafffa9cffaa9ffdfff8fffffffdfffefeebffff",
  "faf8fffffffdfb99fffffffebabffffaffddfbddffffffdf9fddfffffffc8fdcffffffccffdg10/bbfffff",
  "fffdfbfdfffffffcdfbcffffbfefcffcfffffffddbfdfffffffffbfbfffbbffffbfbg26/bbfbffffffffbb",
  "bbffffffffbbbbg14/bfbbffffbbg144/effbfffffffffdfbffffffffccdfffffffffcc9fbg13/eebbbfcf",
  "9fbffc9bbffdg16/eeffbfcedbfffffffffdbbffffffffeefefbeffafffdfbffffffffecfaf8fffffffcef",
  "f8ffeefdeefffeeefefaedeefcfcfffcfcfefafffffffefffaeeebffefeafefffffffdfffdfffffffefabf",
  "fffafffffbdfffffffddfffcffffffdcffbffffbfefcffdcfffabeddfa9fddfffdfffefeg13/efbbeg15/b",
  "bdg128/bbbbffffbg15/bffbg32/bbbfffffbg17/bbfffbbbg14/bbbbffffffffbbbffffabffdffddfffff",
  "ffceeddfffffffdfffdfffbd9fcffddfebabbfdaa9dfefa99fcfff9g10/b9ffebfbg14/bf99g18/dfffddf",
  "ffffffcfad8g15/edcddffddfefbbaddff9dffffffeefefeffffffddfffdeffbfafefaf8fffffffdfbbdff",
  "ffffeebafbeffag28/efbaffaafadcfffcfeaabbedaa9ccdea9becfaf8ffffffeebfbaeeebbag15/b99g24",
  "6/effffbfffbg26/cdffdcffbffbeffffeefbfffcd9bdcffffffedfbf8ffffffddfff8fffbg15/dfbdbg12",
  "6/efbg10/ddffdffffffeeafffffffffcc8ffdffaffdffffffefafffdd8ffdfcfffdfffffdffffffdedffd",
  "ffffffeeeg11/dg23/dfdfffffffdcffdfffffffdccfffffffdffefffffeefffddcfffdg18/cdg10/ecg11",
  "/dg11/babffffbffdfdbdfffffffdf8fdg11/9ffffedfdfdfdffffbbfdf8adfff8a9ffffbg10/bfbfffebf",
  "fdfceg10/9b9g10/afbfffabffffbdg28/afafffffffefefefffa9cffffbafefafcg10/b8fffffffefaf9f",
  "ffffffffbbg121/"]

/-- Packed bitset 37 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask37 : Nat := sunMask% [
  "g11/bg20/bg11/bfdg11/dg18/bg22/bbg29/bffffffdddg10/eeg17/effeffdg15/cfcffffdfffbg12/ef",
  "fffbfeeg33/dffffdg30/dg22/dg41/dg20/dfdfffffffffaffag14/effefeg18/afdffdfff9g13/eg21/d",
  "ffffffffbg23/bg11/8ffcg33/bfdffffffffdffcffffffffcg11/dffdg50/bbfbg20/bffbg14/bfbg218/",
  "e9g21/eeffbg30/bfffffffdg11/efafag11/9fffffffefffeg13/efffefdfefafffffffefffafffffffff",
  "ag13/dg51/bg29/eg18/bg17/bg215/bbffffbbg37/dffddg27/bfbg19/efff9fdfff9g10/bbfffffbg16/",
  "ddg23/dfffffffefffag15/efeddfffdg30/dffffdeffffafffag13/dffffffffbffbg34/baffaafaddg16",
  "/cdefdfeffafaffffffeebfbaeeffbag16/9dg251/bg34/dcffbffbeffffeg18/edfbf8ffffffdffff8g16",
  "3/ddfffffffffeeag11/efffffag22/dg16/dedfffffffffefeg35/dfdg21/dg27/dg19/dg35/bffffffff",
  "fdfdg53/bffffffbg10/bg38/bg10/dg28/afag23/afffafeg156/"]

/-- Packed bitset 38 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask38 : Nat := sunMask% [
  "g32/bfdfffffffdfbg13/dg41/bbg24/eg11/dddfffffffffcfffdg20/ddfdfffefffffffffcecffffdfff",
  "bg12/effffbfeeg38/dg53/dg12/dg28/dg34/deg17/dfefffffffffeg10/dffdfffdg13/eg17/dfffdfff",
  "fffffbg10/dg12/bffdffffffffag36/bfdffffffffdg11/cg10/ddbfdg50/bffbffffffffbbbbffffffff",
  "bbfbg14/bfbfffffbg145/eg23/eeg10/efbfbg16/bfffffffffefbg20/efffbg38/dg10/eefag10/effff",
  "feefffefffffffefffffffffeg22/eeffffefeg10/dg14/bg11/dg12/eg10/bffffbfffffffcfffbbeg11/",
  "dfffffeg16/bg16/bbdg128/bfbg21/bffbg58/bbg21/bg10/bfbg11/ddfffffffefedg16/bf9fffffffff",
  "bbbfffffffffad9g16/bbfffffbg16/9dg22/ddfffffffefaf9g17/dfffffffffbbbg24/dffffdeg18/dfb",
  "bdffffffffbg35/efbaffaafbddffffffaefffffffffdeffffffafag12/eeffbag264/eg35/dfffdcfffff",
  "bfffffeg18/effff8ffffffdffff8g163/dg11/ebfffffffffdfcfffffeg11/ag10/cg16/dg13/eg35/dfd",
  "fffffffdfffdfffffffdfdg27/dg19/dg35/bfffffffffdfdfffffffffdfbg18/effdfdffffffbg10/bbff",
  "fffbg10/bg11/eg37/dg30/bfffffffffefeg11/afffafcg11/dg144/"]

/-- Packed bitset 39 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask39 : Nat := sunMask% [
  "g11/bg20/9fffffffffdfbg45/df9fbfffffbg25/eefffbffffbfdddfffffffffcedfffffffffdg11/ecdf",
  "feg10/bececg21/effffbceeg22/eg10/dffffdfffffffefffeg19/edffeffffffffeffffffffdg12/deg4",
  "4/bg15/bffbg15/efffeg13/bbfffbadg14/dfffffeeffffffbf9g10/b9fffffffefafffffffffdg12/9ff",
  "dffffffff9fdffffffffcg14/bg20/cdffcffffbfffcffcffffffffdffdfffffffffbfffffbbg34/bg40/b",
  "fbfffffbg148/bfffffffffdg10/eeg10/cf9fbg19/effffffefbg20/efffbfdg23/eefefbeffafffdg10/",
  "eefef9g11/bfffeg14/effffffcfffdg13/efffbfeeffffffbg13/dfffffffffafffffaffffffdg12/eg10",
  "/bffffbfefffffcfffffffffbfffffffdg22/beg16/bdg129/bfbffffbg15/bffbg80/bfbbfffffffffbff",
  "fffeffffffddg27/bdffefffdffffffffabbffefaf9g16/bbffeffbg16/99g18/dfffddfffffffefef9g55",
  "/dfffdeg21/bdfffffffefafbfffag30/bafffafeddfffdffffffefbbbefdfafbg12/eeffffeeffbag517/",
  "dfffdfffffffebg35/effffcfffdg13/efffdfffffffeeg11/dg23/dfdfffffffdg11/dfdfffffffdffeg1",
  "2/eg22/cg24/dg12/bffffffffdfdfffffffffdf9g13/9ffffedg15/abffffbfdg17/bfffefffdfceg30/b",
  "fffffdg30/eg16/befffffeg16/bg23/bg121/"]

/-- Packed bitset 40 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask40 : Nat := sunMask% [
  "g32/dg13/dg11/dg31/dfdg45/dddfffffffffcedg17/effeefdffeffffffcdfffefffffffdg16/efffffc",
  "eeg24/effffffffdffffdffffffeffffeg18/dfdg95/dffeg14/efdefeg14/dcfffffffdfffdg11/efeeg1",
  "9/ddfffffffffeffffffffddfffdffffffffdffdfffffffedfdg36/dfffffffedffcffffffefcg11/dffdg",
  "259/dg46/cfdg10/dg16/eeg31/efffffffffdg11/efffcfffffffeg11/eg11/dfffcg19/efffeg23/dfff",
  "ffffffeg33/eg11/cg14/dg357/eg29/eg44/dfffffffefefdg18/ddfffdfffffffdfffdg23/deg22/dfff",
  "ffffffeg40/effefcfffeffffffefeffefffffffdfffdffffffeeffffeeeffeg517/ddg10/eg11/effffff",
  "eg17/eg22/eg11/eeg11/dg23/dfdfffffffdg12/edg10/eg10/ddcg22/eg12/cg24/eg10/dfdfffffffdf",
  "dg13/dg19/dfcg29/efffdfceg12/dg10/eg12/dg30/eg16/deg23/eg144/"]

/-- Packed bitset 41 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask41 : Nat := sunMask% [
  "ffffff5f57f7ff57g14/5f5fd7df57d75f5fd7ffffff7d57f7ddffdf5df7d7ddffdfffffffff57d75d5ff7",
  "dd57df7f77ff7f77ff5f57d7ffffff6ef6fc6e46ff7c4ef5ffffffeedfff7e46f46e5ffe6cf6f4fc46f46c",
  "f6ff6cf7f4edcefdffffff6e4ef4ec5ff56f66f46e56fc6e47ffffffff4e4ff44ec6f46e66ff4f4efdffff",
  "ff4e5ff65e46f4ffffff4ef7f45e4ff46ff7f44e47f4cefefcffffff4e46f44e4ff45f57fdfffffffe66ff",
  "5f77ff5effd4ffffff5c46g14/5e5fd45f46d4ffffff5cf6f4feefff5df6d45e47d4dccedcffffff7e4edc",
  "5c4ff47f66ff5e5ed4dc46df5dd7f54c4ff44e46f4fc66ffccfef5fffffffe5fd45e46df4e5fdffcf6d45c",
  "46f44cfedf4e4fdfdccedcffffff4e47d44ccff44d46d47f56d44df6ffdd57d5ffffff7e56f47c46ff7cfe",
  "d5ffffff7e5fdcfe46df7e5ff67cf6d57e66f67efed6ff47d4fcceddffffff7f46dffccffc7dcfd47e56d4",
  "7cf6df7d57d54ecfdf5ec6fffcf6ff4cceffffffff4fdfdf5ec6dfcedfdf4cf6df5cc7ff4cf6fffddfdffc",
  "fedfffffff5fffdf5ccfff4dc6df4ed6ff4cc6df7ff7ff4fdfd45fd7f5ffffff4cded5ffffff4edfd45ed6",
  "ffcedfde4cf6d47ef6f64cf6dc4cd7d4eefefeffffff4edfd4ffffff4ff6d44efeffffffff5df7d54c7ff4",
  "4e66f4cc76ff4f6ff5ffffffcefffcfffffffefffe4cf6f4fc66f54ef6f44c67f4cceffcffffff6e66ff4c",
  "6ff4fd66f45f77f54f6effddfffd6d5fd46f56f4fd56ff7d5ed5ffffff6fdff6ffffff6f5ff76df6d4fd56",
  "f46df6df6d57d4fddfddffffff6ff6dcffffff6f56d4ffffffeddedf7d57d5ffffff6f66f66e66ffeeeeff",
  "ffffff7e7ff67e66f66e7ff66ef7f67efef6eef6f67f77f7feeefeffffff6e66f66e6ff66f67f6fffffefe",
  "66ffff7ff76efff66f66fe6e6fff6e7ef7ffffff6e7ff67e66f66f7ff66ef6ff7fe6fe6ef7ffff77f7feee",
  "feffffff6e6ff6ffffffffe7f6ef7ff66e66ff7f77f7fe4ff4fe4ef4fef6fffeceddfffffffe5fd4fe4fd4",
  "fe5ff6fef6d4fe46f4fff7d5ff47d4fecefcfffffffff7d5fecff6ff46d4ff56dffe46dfff57ddccefddce",
  "f6fdffffffddffddfffffffeffffffe6dfffffffddf7ddddeffdcdffdddcffddg12/cee6ddfdfffdcde6df",
  "eef6ffccfedfddf7ddcc5fd65e46f44cf6g28/5ff64ff6d45d46f44cf6d46e67f6ccfefeffffff6e47d5cc",
  "cffd4d46d4ffffff6c47dffffffffccfdcfecefcfffffffccedffffffffeg11/edffefcffdcfecefcfdffd",
  "dfccfdcfccedcg13/ccffcffeefefffffffccedffddfddccffdcdfdfffcceefffeeeffffffffcfdfdddece",
  "dfceffdedffedcdcceffdfffdccceffcdceedcffffffceefdccccfffcdcedcffffffcccfdfdddfdd5d5fd5",
  "dffffd5d57ff7f7ff7ffffff5f5fdf5f57d5fffff7ffffff5d57f5fdffd55d57d5dddfdfffffff5fdfd57f",
  "ffff5d57d55f57d7fdf7dfff7ff74dffdcffffff4df6ff4dffddffffff4ffffc7ff7dc4fffde4ff6dc5df6",
  "fc7ff6fecdffdceffefeffffff4ff6dc5dfffd4df6dc4ffedccffedf5df7dffc4fd4ff46f4fc46fffcfed5",
  "fffffffefff4fe67d4fe5ff7fcf6d4fc47f4fff6d6fccffcfccedcg13/c4ff4fd46dffe56d4fd57dffd57d",
  "fffffff4ec6ffcccefffecedfffffff4fdfdf5ec6df4edfdfccfedf5cc6ffccfedf4cc7g14/4ef6df6cg10",
  "/4ed6df4fc6df5fd7df5fcfd45fd6f4ffc6ff5fcfd5ffffffdfdfd45fd7d57fffd65ffed45fc6f65ff6dc5",
  "fc7d4ffcedcffffff5fc6d4ffeff45fc6d55fd6d4ffc6df5fd7ddffffd5cefefdccf6ff5cfedfffffffcef",
  "fdcg12/6ef6f65cf6ff4cf6f4fcf7d4ccfefeffffff4ef6d4ccfffc4fffd44ef6d54cffdf7df7d5g120/"]

/-- Packed bitset 42 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask42 : Nat := sunMask% [
  "ffffff5f57f7fd57g14/5f5fd75f57d75f5fd7ffffff5d57f7ddffdf5df7d7ddffdfffffffff57d75d5ff7",
  "5d57df7f77ff7f77ff5d57d7ffffff6ef6f46c46ff7c4ef5ffffffeedfff7e46f46e5ff66cf6f47c46f46c",
  "f6ff6cf7f4edcefdffffff6e46f46c5ff56f66f46e56f46c47ffffffff4e4ff44e46f46e66ff4f4ef5ffff",
  "ff4e5ff65e46f4ffffff4ef7f45e4ff44ff7f44e47f4cefefcffffff4e46f44e4ff45f57f5fffffffe66ff",
  "5f77f75cffd4ffffff5c46g14/5e5fd45f46d4ffffff5cf6f4feefff5df6d45c47d4dccedcffffff5e46d4",
  "5c4ff47f66ff5e56d45c46df5d57f54c4ff44e46f4fc46ff4cfef5fffffffe5fd45e46df4e5fdffcf6d45c",
  "46f44cf6df4c4fdfdccedcffffff4e47d44c4ff44d46d45f56d44df6ff5d57d5ffffff7e56f47c46ff7cfe",
  "d5ffffff7e5fd47e46df7e5ff67cf6d57e66f67cf6d6ff47d4fcceddffffff7f46dffccffc7d4fd47e56d4",
  "7cf6df7d57d54ccfdf5ec6fffcf6ff4cceffffffff4fdfdf5ec6dfcedfdf4cf6df5cc7ff4cf6fffddfdffc",
  "fedfffffff5ff7df5ccfff4dc6df4ed6ff4cc6df7ff7ff4fdfd45fd7f5ffffff4cded5ffffff4edfd45ed6",
  "ffcedfde4cf6d47ef6f64cf6d44cd7d4eefefeffffff4edfd4ffffff4df6d44ef6ffffffff5df7d54c7ff4",
  "4e66f44c76ff4f6ff5ffffffcefffcfffffffefffe4cf6f4fc66f54cf6f44c67f4cceffcffffff6e66ff4c",
  "6ff4fd66f45f77f54f66ffddfffd6d5fd46f56f4fd56ff7d5ed5ffffff6f5ff6ffffff6f5ff76df6d4fd56",
  "f46df6df6d57d4fddfddffffff6ff6d4ffffff6d56d4ffffffeddedf7d57d5ffffff6f66f66e66ffeeeeff",
  "ffffff7e7ff67e66f66e7ff66ef7f67ef6f66ef6f67f77f7feeefeffffff6e66f66e6ff66f67f6fffffefe",
  "66ff7f7ff76efff66f66f66e6fff6e7ef7ffffff6e7ff67e66f66f7ff66ef6ff7f66f66ef7ff7f77f7feee",
  "feffffff6e6ff6ffffffff67f66f7ff66e66ff7f77f7fe4ff4fe46f4fef6fffeceddfffffffe5fd4fe4fd4",
  "fe5ff6fef6d4fe46f4fff7d5ff47d4fecefcfffffffff7d5fe4ff6ff46d4ff56dffe46dfff57d5ccefddce",
  "f6fdffffffddffddfffffffeffffdfe6dfffffffddf7ddddeffdcdffdddcffddg12/cee6ddfdfffdcde6df",
  "eef6ffccf6dfddf7dd4c5fd65e46f44cf6g28/5ff64ff6d45d46f44cf6d46e67f6ccfefeffffff4e47d5cc",
  "cffd4d46d4ffffff4c47dffffffffccfdcfecefcfffffffccedffffffffeg11/edffefcffdcfccefcfdffd",
  "dfccfdcfccedcg13/ccffcffeefefffffffccedffddfddccffdcdfdfffcceefffeeeffffffffcfdfdddece",
  "dfceffdedffedcdcceffdfffdccceffcdceedcffffffceefdccccfffcdcedcffffffcccfdfdddfdd5d5fd5",
  "dffffd5d57ff7f7ff7ffffff5f5fdf5f57d5fffff7ffffff5d57f5fdf7d55d57d5dddfdfffffff5f5fd57f",
  "fff75d57d55f57d7fdf7dfff77f74dffdcffffff4df6ff4dffddffffff4ffffc5ff7dc4fffde4df6dc5df6",
  "fc7ff6fe4df7dceffefeffffff4ff6dc5dfffd4df6dc4ff6dccdfedf5df7dffc4fd4ff46f4fc46fffcfed5",
  "fffffffefff4fe67d4fe5ff7fcf6d4fc47f4fff6d6fccffcfccedcg13/c4ff4fd46dffe56d4fd57dffd57d",
  "fffffff4ec6ffcccefffccedfffffff4fdfdf5ec6df4edfdfccfedf5cc6ffccfedf4cc7g14/4ef6df4cg10",
  "/4ed6df4fc6df5dd7df5fcfd45fd6f4ffc6ff5fcfd5ffffff5fdfd45fd7d55fffd65ff6d45fc6f65ff6d45",
  "fc7d4ffcedcffffff5fc6d4ffeff45fc6d55fd6d4ffc6df5fd7d5fdffd5cefefd4cf6ff5cfedfffffffcef",
  "fdcg12/6ef6f65cf6ff4cf6f4fcf7d4ccfefeffffff4ef6d4ccfffc4fffd44ef6d54cffdf5df7d5g120/"]

/-- Packed bitset 43 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask43 : Nat := sunMask% [
  "g14/57g16/5ff7fff7d75f7fd7ffffff7f57ffffffffdfffffffffdg13/5fdff7fff7ff7f77g10/5fd7fff",
  "fff6ef6ff7e46ff7d5ffdffffffeedffffef6f56effffeff6f6fc4ef4ffffffecfffcefceffffffff7f5ff",
  "5fdfff56f77f76e76g20/6ee6ff6e66ff5f5ffdffffffcefff6fffef4g12/decffeffffffcecffceefefcf",
  "fffff5f57f54effff7f77g16/7g16/cg17/e5ff6fff6dg10/6f6feeg10/ecfdcfecedeffffffff5fdffd4f",
  "f4ff67fffefef4g11/5fffffffeeefffffffffdfff5ffffffff5ffdfefedffe5fdffffef6fcfef5g13/ece",
  "dcffffffff5ff5fccff4ffffffff5ff4ffffffff5ff5ffffff7ffff77c7eff7dffddffffff7e7ffcfefedg",
  "10/ef7g22/ddg13/cfffc7dfff6fe7ef4g138/7ffff7ffffff5ddfdfffffff5fdff5fefeffcedfdfcffed6",
  "g12/cfdffdfefefeg18/6ffff65eg15/5ffffff6e6fffcc76ffdg11/cefffcfffffffeffffcff6fefe66f5",
  "ffffffddfffdceeffcffffff7f77fffc6ff4fd67f75f77f5g11/dffffff6ff6fffd76ff7f5fd5ffffff7fd",
  "ff6ffffff6f5g10/d56f4ffffffefdfdfffffddffffff7ff7fdffffffff57f6g14/7ff5g128/77ffff7g17",
  "/7ff7g11/7fff7fffff7g28/7ff7fffffffff7f7ff7g14/7fffffffe6ff7fef6g21/efff7fe7ff7fff7f7f",
  "ef6f7ffffffffeffffefeg11/7f7ffeff7ffe7f7ff76g10/7g21/dffffdfffffffeg16/dfffffddg11/dff",
  "fdg12/dffffdfdfffdefffffeefeg13/dfffffffeeeffdcfeg28/dffffffefefdcffcffffffffeffefefeg",
  "10/dfdddccffdfdcffeg25/eeg22/eg11/efffffffffefeeffcg11/cfeefdcg13/ceffcffeffeg150/5d57",
  "ff7f7ff7ffffffdf5ffffff7d5fffff7ffffff7f77f7ffffffdddfdfdfdfdg13/7fffff7f57f7g14/7ff7g",
  "128/eff7fdcffffdfff5fffffffefff6fefff5fefff7fffff6g13/ecffcfecffcg13/ceff4fdcffffedff4",
  "ffffffffdfffffffff6efeffdcceffffdfdfffffff6fdffffef6dfcedfffffffff5cf7ffffffffcccg21/6",
  "cg10/6ed6g10/dfdg10/6ffffcfff5fdfdfffffffdfdffffff7df7fffdfdffedf5fd6ffffffffdfcfdfffc",
  "edfffffff5fd7dfffefff7fc7ff5fd6g10/dfdfffffffeffeffcefeff5fffdg25/eff6f6dffefffffffffc",
  "ffdecefffeffffffdff7d7cffffe7ffff75ffff7g10/d7g120/"]

/-- Packed bitset 44 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask44 : Nat := sunMask% [
  "g32/dg13/dfffffffffdg35/dg46/ddffdfffffffedg20/effdffcfffffffdfffcg23/dfffffffeg25/eff",
  "ffffffdfdffdfffffffefffeg18/dedg94/edffeg17/efeg12/dfdcg19/dfffeffeffffefefcg11/dfffff",
  "ffffefffffffffdfffdffffffffdffdfffffffedfdg44/cdffcg11/cffffffffdffdg91/dg167/ddg45/cf",
  "dg27/eg53/eefffefffffffeg11/eg35/efffeffeg27/effeg10/dffdffffffffdg11/dg10/ddfffffffff",
  "efdfdg30/eg17/dg308/eg29/eg44/dfffffffeg35/dfffdg19/dfffdeffffffefeg13/dfffffffffeg43/",
  "efdfffcffffffffeffeg19/cffffffeffeg517/dfffdfffffffefffefffffffefffffffffeg14/cffcg19/",
  "efffcfffffffefffeffffffffdfffffffffeg13/dfdfffffffefdg10/edfffffffffdcg10/cdcg22/cg10/",
  "eeg25/eg10/dfdfffffffdfdg13/dg19/dfcfdg27/efffdffeg10/dfdfffffffeffeffffffffdfffdg47/d",
  "g19/dg11/dg137/"]

/-- Packed bitset 45 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask45 : Nat := sunMask% [
  "g126/eeg12/dfffffffffeedfffffffffeefffffffffefcdffeg11/eg19/dffffefffffeeg23/eg10/dfdf",
  "fdfffffffefffeg19/edffeg11/eg18/deg59/eg19/efffeg35/dffffffeffffffffdg11/dfffffffefeff",
  "fffffffdfffdffffffffdffdfffffffeg11/cg35/cdffcffffffffdffcg103/efffefffffefefffeg151/d",
  "dfffffffffdfdg93/efffffeg17/eeg11/eg15/dg31/effffffeffffffffdg11/dfffffffffefffffeffff",
  "dffdg11/effffffffdg11/dffcg41/eg17/dg255/eg27/eg11/eg82/dffffdfffffffeg59/dfffdeg22/df",
  "ffffffefeg41/efffdg34/dcg119/dfffdg403/dfffdg29/eg17/eg19/cfffcffeffffefffeffffffffdg1",
  "0/eg12/dfdfffffffffdg10/edg10/eg35/cg24/dfdg19/dfdfdfffffffdfdg13/dffffedg45/efffffdg1",
  "1/dfdg23/dg217/"]

/-- Packed bitset 46 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask46 : Nat := sunMask% [
  "g32/7ffffff7dfffffd7ffffffff5g38/7fffffffff7g10/dfdg10/effffcffffffffdffffffffdffffffe",
  "f7g14/cff4g11/eg14/dffffffff5fffff7fffeg20/7ff7ffffffff5ffffdffffffdg10/5g14/dg33/5g25",
  "/7g35/7ffffff6g13/7g34/dfff6ff7ff6ffffffef5g35/5ffffffff5ffdfffeg13/6g32/dg20/4g11/7g5",
  "3/7g47/6fffff6g150/dfffdfffffff5fdffdffffffdfdfdffffff7g47/7g17/7ffffff6fefffef7g41/ef",
  "fdg32/7ffdff6ff7fffff5g21/6ffff7efffffffdffffff7ffffeffffff7f5g11/5fffffffffeg32/7feg1",
  "4/7g251/6ffffff7g28/7g54/7g38/dffffdg71/dfffffffffeg23/eg46/dg29/dfdfdfdfffffdg29/eg50",
  "/dg32/effffffffeg389/7g11/5g17/dfffff7fffff6g17/eg23/5ffcg30/effdfcfffffffdfffffffefdf",
  "fffff6dfffdfffffffff5g11/eg38/6g10/dfdg15/efff5fffdfffffffdfffffffffdf7fffdfdfffdf5fdg",
  "35/efffffcg17/dfdfffffffeg11/5fffdg25/efffffdg33/dfdg149/"]

/-- Packed bitset 47 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask47 : Nat := sunMask% [
  "g14/dg31/dfffffffffdg72/effffcefffffffdffffffffdffffffefdg15/efcg11/cg23/dfffffffffeg3",
  "2/dffffdg17/dg14/dfffffffffdffffdg18/dg64/efffeg30/dcg26/effffffefcg35/dffffffffdffdff",
  "feffffffdffffffeg53/cg270/dfffdfffffffdfdffdffffffffdfdfffffdg18/dg54/eg28/eg17/eg38/e",
  "fffffeg27/effefffffefffffffdg20/dg11/dfffffffffeg34/eg273/eg41/eg34/eg45/dffffdg30/dg1",
  "6/dg23/deffffffffeg22/effffffeg40/dg35/cfffffeg29/eg44/efffffeg32/effffffffeg392/effff",
  "ffffdg17/dg11/eg17/cg23/dg46/dfffffffefdg11/dfffffffffdg11/cg23/eg43/efffffffdfffffffd",
  "fdg13/dg10/effffffffdfffdg21/efffffeg27/effeffdfffffdfffdg47/dg19/dg149/"]

/-- Packed bitset 48 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask48 : Nat := sunMask% [
  "fffffffff7f7fff7g14/7f7ff7fff7df5f5ff7g18/7ffff7ffffdg13/5ffff7ffdfff7f7g11/dfdg13/7fd",
  "fff7fdff5ffffffffdffffffff77fffff7ffff7ffdff5ffffff7ffff7ffdg20/5fffff57g26/7ff7f77ff5",
  "f5fffffffff5f5ff6fffff4g12/7f4ff4ffffff7f6ff6fffffdg12/5f5ffcg20/77g16/7g17/7ff5fffef7",
  "fffffffffef7ffeg12/7f7ffffdg15/7ff7ff6fffffffd5fffffffff7f5fffffffffef7ff7efffffff5fff",
  "fffff5ffdg32/7g23/dff5ffffffff5fd4g11/7fffffffff7f77f77g23/7ff7f7ff67ff7f77f7ff7ffffff",
  "ff77f6g23/efffffeff7ff6g150/7fdfdfffffff5fdff5ffffffdfdfdg19/7ff7g31/5g17/5ffffffeffff",
  "fef7g15/eg25/efffffffff6g23/6f7fffff6fff7f7g24/6ffff5effff5ffdg11/effffffff5ffffff7fef",
  "fdffcffffffff77fffffffdg20/5ffcg14/77fdg249/efffff6ffffdfdg17/dfff5ffffff7dg15/67ffffc",
  "g23/5g18/7g20/dfffddg24/dg46/dffffffeg26/effdg31/dfffcffedfdfdfffffffffeg23/cfdfffffdg",
  "80/dg16/ddg17/cg56/dffdg20/cg15/dfffdg13/cfdg159/4ff6ff5fffdfffffff4ffffffff7df7fffff4",
  "ff6df7g11/efffffeg17/5g11/efffdg10/7dg12/7g11/5g17/dffdff7fffff6g14/effeffeffcg17/5ffc",
  "fffffdff4ffffffffdg12/effdfdeffffdfdfffffffcfdffffff6dfefdfffcffedf5g11/efeg65/dfff5fd",
  "fd7ffffffdffff6ffffd77fffde5ffede5fcfffffffff7feff6ffcfdg21/cff77fdfd7ffffffffdfdfffff",
  "ffeg11/dfffdg25/efffffdg35/cg11/efffdg11/dg121/"]

/-- Packed bitset 49 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask49 : Nat := sunMask% [
  "g15/7g26/5f7ff7g28/dg13/5ffff7ffffff7f7g13/dg19/7fdg11/dfffffffff7g13/dff7g11/7ffdg20/",
  "7ffffff7g26/7ff7ff7ff5f5g14/eg20/cffeffffffff7ff6fffffdg12/5g25/77g34/7g18/effffeg12/7",
  "f7ffffdg15/7ff7ff6ffffffff5fffffffff7f5fffffffffef7fffefffffff7ffffffffdffdg56/dff5fff",
  "fffff5ff4g11/7g11/77g35/7fffff7f7ff7g11/eg23/efffffeff7ff6g150/7fdfdfffffff5fdffdfffff",
  "fdfdfdg54/5g17/5ffffffefffffeg17/eg25/eg35/7fffff6fff7f7g24/6fffffeffff5g14/effffffff5",
  "g11/dffcffffffff77fffffffdg20/5ffcg15/7fdg249/efffff6ffffdg23/5ffffff7g16/77ffffdg23/5",
  "g18/7g20/dfffddg24/dg46/dg33/eg38/dffeg38/dg124/dg395/7g11/5g20/dff7g23/effeffcg17/5ff",
  "cffffffff6g21/efffffeffffdfdfffffffdfdg11/dfffdffedf7g83/5fdfffffffffdg11/7fffdf5ffedf",
  "5fdg19/dg21/cfff7fdg37/dg95/dg121/"]

/-- Packed bitset 50 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask50 : Nat := sunMask% [
  "fffffffff7fffff7g26/dg33/dg13/5ffff7g44/dff7ffffffffdg41/dg27/7g26/7ff7ff7ff5f5g33/7fc",
  "g33/5f5g23/77g53/effffeg12/7ffffffdg15/7ff7ff6ffffffff5fffffffff7f5g11/7g11/7ffffffffd",
  "g35/7g23/dff5ffffffffdff5g11/7fffffffff7f77ff7g32/7fffff7f7ff7ffffffff77g31/efffffeg15",
  "2/dfdfffffffdfdffdffffffdfdfdg22/7g31/5g24/efffffeg17/eg25/eg35/7fffff6fffff7g24/6ffff",
  "feffffdg14/effffffffdg11/dffcfffffffff7g28/dffcg15/7g251/efffff6ffffdg47/67ffffdg23/5g",
  "18/7g20/dg29/dg119/dfffffdg35/cg88/dg318/5fffdfffffffdg17/5fffff7g35/dg26/7g13/7g11/5g",
  "71/5g11/6g21/efffffeffffdfdfffffffdfdg11/dfffdffedf7g13/eg69/5fdfffffffffdg15/dffffedf",
  "5fcg11/eg29/cfff7fdg37/dg217/"]

/-- Packed bitset 51 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask51 : Nat := sunMask% [
  "g15/7g24/df5ffff7g28/dg13/7ffff7g22/dg33/dg41/dg20/7fffff7g27/7g20/7f7g23/dfffffffff7g",
  "23/5f5g23/77g34/7ff5g20/eg12/7ffffffdg15/7ff7ff6ffffffff5fffffffff7g13/7ff7g17/dg71/5f",
  "d5g11/7g12/7f7g33/7fffff7f7ff7ffffffff7g201/5fdffdffffffdfdfdg19/7ff7g31/5g24/efffffef",
  "7g15/eg25/efffffffff7g31/6fff7f7g24/6ffff7eg19/effffffff5g11/dffcffffffff77g31/cg14/77",
  "g251/efffff6g28/5g23/77ffffdg23/5g18/7g50/dg80/eg34/dfffcfffdfffdfffffffffeg23/dffffff",
  "fdg80/dg16/dg99/dg19/dg13/efdg159/6ff6g14/cfffffffffdf7fffff4fffdg37/dg15/dg10/7dg45/d",
  "g53/cfffffdg24/eg22/dg15/dfffff5g95/dfffffffffdf7fffdfffffdf7fdfffffffff7g31/cfff7fdfd",
  "fffffffffdfdfffffffeg41/eg41/eg11/eg15/dg121/"]

/-- Packed bitset 52 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask52 : Nat := sunMask% [
  "g32/7ff7fff7df5f7ff7g18/7fffffffffdg13/7ffff7ffdfff7f7g11/dfdg15/dg17/dffffffff7g17/5g",
  "14/dg20/5fffff5g27/7g25/7fffff5g14/dfffffffff7g23/5g25/77g34/7ff7fffff7g27/7ffffffdg15",
  "/7ff7ff6ffffffff5fffffffff7g13/7g20/5ffdg68/5ff4g11/7g12/7f7g33/7fffff7f7ff7ffffffff7f",
  "feg29/eff7ff6g162/5fdff5ffffffdfdfdg19/7g34/5g17/7ffffffefffffef7g15/eg25/efffffffff7g",
  "25/7fffff6fff7f7g24/6ffff5eg19/effffffff5g11/dffcffffffff77g31/cg14/77g251/efffff7g28/",
  "7g23/77g28/7g18/7g50/dg46/dffffffeg26/eg38/dfffdfffdg33/dfdfffffdg80/dg16/dg18/eg395/7",
  "g29/dffdff7fffffeg17/eg23/5ffcfffffdg24/effdfdg15/efdffffff6ffffdfffcfffdf5g11/eg83/df",
  "fffeffffd77fffdf5fffde7fdfffffffff7ffffeffefdg21/cff77fdff7ffffffffdfdfffffffeg41/efff",
  "ffdg35/cg27/dg121/"]

/-- Packed bitset 53 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask53 : Nat := sunMask% [
  "g30/7f7ff7fff7f75f5fd7g16/df7fffffffffdg13/7ffff7ffdfff7f77g23/7ffffdg17/dg11/dg12/7g1",
  "1/7ffffdg17/dff5fff7f5fff7fdg12/7ffffffff7g20/7f7fffffdg17/dfffffffff7fffffdg17/5f5fff",
  "ff77g25/7ffffffffeg17/7ff5fffff7g11/5ffefffffffd5fff7ffffffdg15/6ff5ff6effff7ff5g14/7f",
  "f7fffff7ff6eg16/dffdffdg18/ef4g14/cfdg27/5ed4g24/7f7g17/7g15/7ffff77f7ff7g11/eg29/eff7",
  "ff6g162/5fdff5ffffffdfdfdf7ffff7g10/dd7ff7g31/5g18/7f7fff6ffff7ef7g15/eg17/7ffff4ff6ff",
  "5fffff67g28/5ff6ff47f7ff5g21/6ffff5eg14/6ffffeffffff7f5g11/5ffcffffff6ff7feg27/6fcg29/",
  "7efeeg23/7f7ffffffefffff7ffeffffffff7ff7ffffeg15/7f6ff7ff67f7g140/7ffffffefffff6g28/7g",
  "12/7g11/7ffffeg17/efffff77ffff76g20/eff6g30/dfffffffdg15/ddg29/dfff6ffeff6g16/7ffffff6",
  "g38/cfffffff56ffffffff6ff7g20/dfffffff57g79/dffffddg10/dg15/effeg38/eg23/dfdfffffdffff",
  "fffffdfffffffddefffffffefdg13/efdg269/7ffffffefffffeg24/dfff5g11/47ffffffdg11/dg21/c6f",
  "fff56dg22/effffeg24/7g14/7ff6g32/7g11/7ff6g20/7g23/dffff4ffdfd57fffdf5ffff47fdeffffffd",
  "c7fffffffefdg15/eff4ffcff57fdfd4g18/eg23/dg17/7fffff5g35/cg11/6g137/"]

/-- Packed bitset 54 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask54 : Nat := sunMask% [
  "g32/7ff7fff7fffffff7g47/7ffffffff77g23/7ffffdg17/dg11/dg12/7g11/7ffffdg17/dff5fffff5ff",
  "f7g23/7g46/dfffffffff7g23/5g61/7ff7fffff7g11/7g15/7g22/7ff5ff6ffffffff5g23/7g92/7ff7g2",
  "4/7f7g17/7g15/7ffff7g17/eg29/eff7g165/dfdff5ffffffdfdg21/7g34/5g24/6g49/efffffffff7g31",
  "/6fffff7g24/6ffff5eg28/5g11/5ffcfffffffff7g31/cg267/efffff7g28/7g12/7g11/7ffffeg29/76g",
  "20/eg88/dfffffffffeg23/eg38/dfffffffdg33/dfffffffdg80/dg32/eg83/dfffffffffefffffffeg15",
  "/efdg311/5g53/cfffff5g24/eg29/7g14/7ff6g32/7g14/6g20/7g23/dffffefffff77fffff5ffffe7fde",
  "ffffffff7fffffffeg17/eff7ffcfffffdff7g18/eg41/7fffff5g35/cg149/"]

/-- Packed bitset 55 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask55 : Nat := sunMask% [
  "g30/7g11/5fffdg19/7fffffffffdg13/7g43/dg17/dg41/dg17/dff5fffff5g27/7g20/7f7g23/dffffff",
  "fff7g23/5f5g59/7ff5g17/dffeg12/7ffffffdg18/7g11/5g23/7ff7g17/dg71/5fd5g24/7f7g17/7g15/",
  "7fffff7f7ff7g210/5fdffdffffffdfdfdg19/7ff7g31/5g24/efffffef7g15/eg25/efffffffff7g31/6f",
  "ff7f7g24/6ffff5g20/effffffff5g11/5ffcfffffffff7g31/cg267/eg34/7g24/7g28/7g27/effeg38/d",
  "g53/eg26/eg38/cg17/eg23/dfffffffdg80/dg16/dg99/dg19/dg13/efdg311/5g53/cfffff5g24/eg44/",
  "7g47/7g52/6ffffdf7fffdffffffe7g11/7g35/7fffd7g18/eg83/eg11/eg137/"]

/-- Packed bitset 56 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask56 : Nat := sunMask% [
  "g32/7g101/dg17/dg24/7g11/7g22/dffdfffff5g27/7g22/7g23/dfffffffff7fffffdg17/5f5g59/7g20",
  "/dffeg12/7g25/dffffffff7ff5g116/7g27/7f7g17/7g15/7fffff7f7ff7g41/eff7g165/dfdffdffffff",
  "dg22/d7ff7g31/5g24/eg49/efffffffff7g31/6fffff7g24/6ffff7g29/7g11/5ffcfffffffff7g31/cg2",
  "9/7eg35/eg17/7ff7g20/7f7fffff7ff7g147/eg34/7g12/7g11/7ffffeg17/efffff7fffff7g21/effeg1",
  "58/cg17/eff7g20/dfffffff5g80/dg32/eg101/eg15/eg278/eg34/7g11/67g40/cfffff5g24/eg44/7ff",
  "7g32/7g59/dffffeg17/e7g10/e7g293/"]

/-- Packed bitset 57 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask57 : Nat := sunMask% [
  "g32/7ff7g59/7g33/7ffffdg17/dg24/7g11/7g22/dff5fff7f5fff7fdg12/7ffffffff7g22/7g23/dg15/",
  "dg17/5fffffff77g34/eg17/7g20/5g15/7g25/5g11/5g144/7f7g17/7g68/eg168/dfdffdffffffdg10/7",
  "g47/7g18/7fffffeg46/4ffeffdffffff7g28/dff6ff4fffff5g21/6ffff5g15/eg11/7f7g11/5ffffffff",
  "f6ff7g29/7fcg29/7efeg33/effffffffeffffffff7ff7ffffeg15/7f6ff7ff67f7g147/eg34/7g12/7g11",
  "/7ffffeg17/effffff7fffff7g20/eg88/dfffefffffeg70/56g11/7g28/57g79/dg32/eg93/efffffffeg",
  "15/eg278/eg34/7g11/47g41/6fffff6g23/eg44/7ff6g32/7g14/6g20/7g23/dffffcg12/dffff47g11/7",
  "g28/5g11/dg252/"]

/-- Packed bitset 58 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask58 : Nat := sunMask% [
  "g32/7ff7g20/57g11/7f7g23/7fff7fffff7g23/6feffcffffffffdffffffffdg20/6fff6f4fffffffff7f",
  "4g20/dff5fff6f5fff6fcg12/5fdff57ff7f7ffffff5ffffdg11/7g20/dfffffffffdffffdg18/5fffffdf",
  "57fdg50/7ff6g17/6g17/cg20/6ff5ff66fffffef4g12/ef7ffeff7g23/7g20/eff6efeg47/eg35/7fffff",
  "fff7g38/7g29/7g140/dffffffff7ffffffdg11/dfdff5ffffffdg10/77ffff7g11/5g29/7g18/4f7fffef",
  "effedfffffdffff5g11/eg12/cffff6ff6ff5ffffff5ffffdg20/6ffdff6ff4fffff5g12/7f7ff66f76fff",
  "f76fffffff5g18/7f7g11/5fffffffff6ff7f4g24/eff6fcg26/66f76f67g32/effff77ffef7ffffff7ff7",
  "f7g18/6f6ff7ef67f7g146/6efffff7g28/7g12/6g11/7g22/effffff7fffff6g20/eff7ffffffffdffffd",
  "g30/dg16/dg23/dcff6fffff6g16/7fffff66fffff6g40/4fffffffff7ff7g22/cfffdf47g28/effeg44/c",
  "ffcg32/effffffffeg18/cffffcffffffcfeg39/dfdfffffffffeffffeg18/cfdg276/6ffffceg41/7g40/",
  "c6fffff6g22/eeg20/eg17/efffff7ff7ffffffff6g23/6g14/6g16/dff57ff7f7fff6g14/dfdffcffffff",
  "7fffffdffff65fd7ffffffff5ff7f4g20/eff5dfc6fffffff4g252/"]

/-- Packed bitset 59 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask59 : Nat := sunMask% [
  "g35/7g20/dg42/7fffff7g28/cffffffffdffffffffdg24/efcg11/eg23/5fff6f7fff6g14/5ffff57ff7f",
  "7g11/dg11/7g20/dg14/dg18/5fffffff77g55/6g35/cg23/5fffefffffef4g65/eg53/eg113/7g149/7g1",
  "8/dfdffdg17/7g17/dg48/6fffffeg28/eg17/6ffeg35/6fffff6ff6fffff7g17/e6ff6ffff76fffffff5g",
  "20/7g11/dfffffffffeffffcg24/eff6feg302/7g12/eg34/effffff7fffffeg20/eg16/dg30/dg16/dg23",
  "/deffefffffeg22/67fffff6g40/cg35/cfffffcg29/eg50/dg32/effffffffeg18/dffffdffffffdg41/d",
  "fdg33/dfdg281/cg114/eg20/eg35/eg23/6g14/eg19/57ff7f7g18/dfdffcg17/eg12/dg25/eff7ffc6ff",
  "fffff4g252/"]

/-- Packed bitset 60 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask60 : Nat := sunMask% [
  "g32/7ff7g35/7g23/7fffffffff7g23/7ffffdffffffffdffffffffdg24/7g11/7f7g23/5fff7f7fff7g23",
  "/7ffffffff5ffffdg11/7g20/dg33/5fffffff77g52/7ff7g17/7g38/6ff5ff6efffffef5g20/7g23/7g20",
  "/efffeg49/eg44/7g68/7g156/dg11/dfdff5ffffffdg10/7g17/7g29/7g24/efeg39/effff6ffeffdffff",
  "ff7g25/7ffdff6ff7fffff5g20/76ffff7efffffffdg18/7f7g11/5fffffffff6ff7feg27/6feg266/6eff",
  "fff7g28/7g12/7g11/7g22/effffff7fffff6g20/eg11/dffffdg30/dg40/dfffefffffeg70/dg35/dffff",
  "fdg29/eg50/dg32/effffffffeg32/eg41/dfffffffffeg23/efdg396/eg20/eg23/7ff7ffffffffeg23/6",
  "g14/6g20/7ffff7g18/dffffeffffff7fffffdffffe7fdfffffffff7ffff7g20/eff7ffcefffffff6g252/"]

/-- Packed bitset 61 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask61 : Nat := sunMask% [
  "g35/7g59/7g38/dffffffffdffffffffdg36/7g22/dff5fff7f5fff7fdg12/7ffff7fff7f7g23/7g20/dg1",
  "4/dg18/5fffffff77g91/dg20/6ff5fffefffffef5g155/7g77/7g168/dfdffdffffffdg10/7g17/dg29/7",
  "g18/6fffffefeg39/effff6ffeffdffffff7g25/7ffdff6ff4fffff5g17/e6f76ffff76fffffff5g18/7f7",
  "g11/dfffffffff6ff7fdg27/7fcg26/6ff7efeg33/effffffffeffffffff7ff7g20/7f6ff7ff77f7g146/6",
  "g35/7g24/7g22/effffff7fffff7g20/eg16/dg71/dfffefffffeg70/dfffffffff7ff7g28/d7g28/eg47/",
  "dg35/effffffffeg18/eg65/eg23/eg278/efffffeg83/6fffff6g22/eeg20/eg35/eg23/eg14/eg20/7g2",
  "8/cg17/6ffdfffffffff7ffffdg20/eff5ffcffffffffcg252/"]

/-- Packed bitset 62 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask62 : Nat := sunMask% [
  "g35/7g35/7g59/eg11/dg35/dg11/7g23/5fffffffff7g14/5ffff5fff7f7g23/7g35/dg18/5fffffff57g",
  "91/dg20/effdfff6fffffef5g233/7g168/dfdffdg17/7g17/5g168/7ffff77f7fffff7ffffffff5g20/7g",
  "21/7ffff5g59/7g41/7g12/7ffff7g18/7ffff7eg242/7fffffeg20/eg16/dg30/dg16/dg23/dcffefffff",
  "eg29/7g50/7g29/dfdg29/effeg80/effffffffeg528/eg35/eg23/eg14/eg19/57ff7f7g20/dffcg17/eg",
  "12/7g25/eff5g11/4g252/"]

/-- Packed bitset 63 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask63 : Nat := sunMask% [
  "cf88af4644c4020884f00ff4100fa40180a41f15f5f8f097f2ff86045484ffffff8b888eg18/46c4c50ff0",
  "86g12/2fafe61f11394f00001f000f8f4f20cf44c68f8fa80f0460fff00bff4f860f5400ffffff8f888ag2",
  "0/11152f0802g18/000424400404000404804444280485a3b626f00464fa2627ff4f069cdccfffffff898c",
  "8cg24/110506g14/6f66fffffffc4654fcfcccfeccccfc44c4fdcfe4ff466ffef667fe4f4ffe5466ffffff",
  "fdfcccg19/e64f5fd444eg16/778888aff8888ffeaaaf8888ff88888ff988af88aceff8c88ffacg16/bf8c",
  "g20/a8c8f89888g13/bfbfff9111bb5113139d999b9111f331119311b133f3157g11/17f77777g30/13111",
  "7111913g12/3f3ff3g120/0404215111f1223f2f9119114444c4018420000461f80003f24f06g12/8f88a8",
  "g18/0210ff01010g13/2f3f72fa323feafaba222232aa62323333b323a3f2222672fa2a73f26f36267632g",
  "30/62623ff32232g12/efeffa0040204a4040f06001cc44644f44cf11f020004464ff400fffffff045500f",
  "fffff8fc898g18/0f400503f006g12/2f6f6202ffa042ff0002ff00ffffff13ff9117ff2002ff60faff03f",
  "2ff068eff88ffffffcbff88g18/4eff4503ff1eg12/2fff72ffffffff801cf88f08f48818f2baaaf18828f",
  "08c68fcd4cfffcf0ef4f408fffffff99999g25/ba32ag14/af6af22233faaaabf66667f22223ff26a3ffff",
  "fff22e63fe6667f6ff67fe7623fffffffbaabbg19/32f27f32233g14/2f6fabaffbc888f98889f98888f99",
  "898f98b88f9fffffff8acfbffffff9dfdf9fffffff999f9g18/8a88fd8988g14/afaffbf00220d4444554f",
  "444ffffff70c088ffffff32f663ffffffff6f6ef45f04ffffff998aa8g18/12020599898ag12/3f2f624f6",
  "f64ff6f444f6f44cf6f466f7fc44fef644f6fffff7ff7ff6f464f7f44g11/dg18/4f6f4d4f6f46g12/7f7f",
  "771000a05444445001009f2002d888889988f8518460fa8003f64f4714540fffffff99f888g18/1f10057f",
  "f447g12/3f2f62f77373fffffff33333f33333f373b3f3b733fbbffbfb3333f3ff37f77733ffffffffbbbg",
  "20/33337f37333g14/3f738ff8ffc9f88ff9f8f889f89899f99b89f8b889fceaf9ff9bfbff8efdfdf9ffff",
  "ff89f88cg18/8bf88d8df88ag12/efffee40cfa040efc000cf8180cf804fcf9c01ffa000cfe0faefb3f2ef",
  "a604ff91ffffff89cf88g18/12cfc511df93g12/2fefe2f88cf8405408000400f0040f0f1480218460fc8d",
  "e8f88e8bffffff055500ffffffcdceccg18/222627g18/2f2f620f82204f80f20f8000ff80085fd5f58f80",
  "304fc464ff8003ffffff0fdf82ffffffcfcccg19/0fa085ff8402g12/2faf620880204fc88188f8889f951",
  "128888819ff31088461f8800ffaef260cdf00ffffffcfccccg18/1a9005g18/2faff208002150002f64444",
  "4900010113591ffffff222662f80083f24f06045402ffffffc98888g18/133117010f02g12/2f3f72"]

/-- Packed bitset 64 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask64 : Nat := sunMask% [
  "8f88af4644c4020084f00ff4100fa40180a41f15f5f8f097f2ff86045484ffffff8b888eg18/4644c50ff0",
  "86g12/2f2fe61f11314f00001f000f8f0f204f44c68f8fa80f0460fff003ff4f060f5400ffffff8f888ag2",
  "0/11150f0002g18/00042440040400040480040400048523b626f00464fa2627ff4f069cdc8fffffff898c",
  "8cg24/110506g14/2f66fffffffc4654fcfcccfeccccfc44c4fdcf64ff466ffef667fe4f4ffe5466ffffff",
  "fdfcccg19/e64f5fd4446g16/778888aff8888ffaaaaf8888ff88888ff988af88aceff8888ffacg16/bf88",
  "g20/a888f89888g13/bfbfff11113351131399999b9111f311119311b133f3157g11/17f77777g30/13111",
  "7111113g12/3f3f73g120/0000215111f1223f2f9111114444c4018020000461f80003f24f06g12/8f88a8",
  "g18/0210ff01010g13/2f3f72f2323feafaba222232a222323333b323a3f2222672fa2233f26f36267632g",
  "30/222237f32232g12/afaffa004020424000f06001c444644f44cf11f020004460ff400fffffff045500f",
  "fffff8fc898g18/0f400503f002g12/2f6f6202ff2042ff0002ff00ffffff13ff9113ff2002ff60faff03f",
  "2ff068eff88ffffff8bff88g18/46ff4503ff12g12/2fff72ffffffff8018f08f08f08018f2b2aaf18028f",
  "08468fcd44fffcf0ef4f408fffffff99999g25/3a32ag14/af6af22233faaaabf66667f22223ff22a3ffff",
  "fff22663fe6667f6ff67f67623fffffffbaabbg19/32f27f32233g14/2f6fabaffbc888f98889f98888f99",
  "898f98b88f9fffffff8a8fbffffff9dfdf9fffffff999f9g18/8a88fd8988g14/afaffbf0022054444554f",
  "444ffffff100080ffffff32f663ffffffff6f66f45f00ffffff998aa8g18/12020599898ag12/3f2f624f6",
  "f64ff6f444f6f44cf6f464f7fc44fef644f6fffff7ff7ff6f464f7f44g11/dg18/4f6f454f6f46g12/7f7f",
  "771000205444441001009f20029888889988f8110460fa0003f64f4714540fffffff99f888g18/1f10057f",
  "f447g12/3f2f62f33333fffffff33333f33333f333b3f3b333fbbffbfb3333f3ff37f77733fffffffbbbbg",
  "20/33337f33333g14/3f738ff8bfc9f88ff9f8f889f89899f99b89f8b889fceaf9ff9bfbff8efdfdf9ffff",
  "ff89f888g18/8bf88d89f88ag12/efffee00cfa040ef8000cf8180cf800fcf9001ffa000cfe0faefb3f2ef",
  "a604ff91ffffff89cf88g18/12cf8511df93g12/2fefe2f88cf8401400000400f0040f0f1480018420f88d",
  "e8f88e8bffffff055500ffffffcdceccg18/222627g18/2f2f620f82204f80f20f8000ff80005fd5f50f80",
  "304fc464ff8003ffffff0fdf02ffffffcfcccg19/0fa005ff8002g12/2faf620880204f800188f8889f911",
  "108808019ff31088461f8800ffaef260cdf00ffffffcfccccg18/1a9005g18/2faff200002150002f44444",
  "4900010113191ffffff222662f80003f24f06045402ffffff898888g18/133117010f02g12/2f3f72"]

/-- Packed bitset 65 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask65 : Nat := sunMask% [
  "ffag22/bafbfffecffffbdg17/cfffffffffbaeg68/8fffffcfffff8ffffbg21/effffffff9g28/dg30/df",
  "ff9dffffffcfecdfafafbfaffeffffbffdg15/cg72/ddfffffffffddg46/dddg23/dg26/bffffffddfffff",
  "ff8fadff8fafdfffacff8facg29/eg51/bbfffdbff9bffffff9bbfffbbbfbbf9bffffbbg51/dfffdg146/e",
  "aff9d9g10/99bfffcfeffdffffff88aff9fffffffeg16/9faffdg169/aeffbdbfddbffffffcfecffcfefdf",
  "ffffff8fedg14/8ffd9bffffff9fed9g19/dffcdg266/bfffbg31/efefffffffffefffffffefffffffffbf",
  "fbg21/bfbg43/9fbcff9bbff98bacfbg18/dffdfffffffff9bdfdg18/cabffdg30/ddfddg17/ddffffffff",
  "feg18/dfffffffdffefdg22/dg146/bfffdfdfdddffffffffecfffbef9bf9ecfbf9ecg17/cg90/bbfbbffb",
  "fbbffbfffffffbg18/bfbg20/bbg33/dbff9fffffff99fc9f9bffff99fcff99fdg27/9fcbg20/bfebg26/b",
  "g17/9ffbfffeg10/8eg10/bffbfffff9ffffffff9efdg20/aefdg30/dddfdddfffffffdfddfcfffddffedf",
  "ffdfdfdg12/dffddfffffffddefddg18/eeeg29/aff9dffdg10/acffffffffafaffbg18/afffbbffffffdf",
  "ecg20/effcbdg26/bffbfffdfbffffff9fbdffabaffb99fffbbbbg10/ag16/dffdg20/dfbdg27/aaff9fdf",
  "dbffffffff9bd9ffbbf99fffffffabefbg15/c9g33/bddg25/"]

/-- Packed bitset 66 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask66 : Nat := sunMask% [
  "ffeg22/bbfbffffcffffbdg27/baeg68/8g11/9g35/9g28/dg30/dfff9dffffffefeeffbfbfffaffeffffb",
  "ffdg89/dfffffffffddg46/dfdg23/dg33/ddfffffffcfedffbfbfdffffdffdfbdg82/bfffdfffdfffffff",
  "9fffffbfbfbbffffffffbg203/affddg11/99fffffffffdffffff99aff9g24/9faffdg169/aeg33/bfeg15",
  "/afffbfffffffbfffbg328/eg101/effffffffcffeg33/dfffdg18/ceg273/dfffdfdfffffffffdfffbfff",
  "ffffdfff9fdg108/bfffffffffbg29/bfbg20/bbg33/dfff9fffffff99fc9fbbfffffffcff99fdg27/bfeb",
  "g20/bfebg26/bg35/8g29/9g174/affddffdg10/ecg32/affffbffffffdfecg23/eg28/bffffffdfbfffff",
  "ffffdffffbffbfffffffbbg53/bg28/eeffdfffdg11/d9ffbbfb9fffffffefeg18/dg33/bfdg25/"]

/-- Packed bitset 67 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask67 : Nat := sunMask% [
  "g26/effffffcfffffdg17/eg10/eeg145/dg42/effeffafafffaffeffffbffdg15/cg83/ddg46/dddg23/d",
  "g26/bg15/cffdffafaffffffcffdfbdg82/bfffffffbfffffff9fbfffbfbfbg65/dg147/affdg12/99bfff",
  "efeffdffffff98affdfffffffeg16/9faffdg170/eg15/effeffefefffffffffbfeg15/eg11/bfefbg326/",
  "efefffffffffefffffffeg12/bg70/efffffffddffeg20/dg12/dfffdg19/efffdg269/dg15/cfffbfffff",
  "ffcfff9fcg17/cg90/bffffffffbbg10/bg18/bfbg188/dg17/ceg29/eg22/eg47/dffdfffffddfffdfffd",
  "fdfdg12/dffddfffffffdfffddg50/affdg14/bcg44/dfecg23/eg28/bg15/dfbffffbag10/bbg27/dg23/",
  "dg31/effdg16/9ffbffbdfffffffeg20/dg35/dg25/"]

/-- Packed bitset 68 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask68 : Nat := sunMask% [
  "g33/eg181/dg34/bfffffffcffcdfafafffaffefffffffdg99/ddg46/dfdg23/dg26/bg15/8ffdg10/beff",
  "dg85/bffffbg10/bbffffbfbfbff9bg61/dg147/affdfbg10/d9g16/ddfffdg24/dfaffdg170/effffbg10",
  "/efffffefefdg25/eg14/d9g359/bg67/9ffeff9fbfff9bbeg20/dg12/9bffdg19/efffdg53/dg64/dg150",
  "/dg15/cffffefdff9fcfffdfeg108/bffbbg35/bfbg188/dffbfffeg10/cg29/befdg20/effdg30/dg13/d",
  "fddfcfffddfffdfffdfffdg12/dg11/ddeffdg18/eeg30/affdg15/cg10/bg21/eg11/dfecg23/cfdg42/9",
  "fffffffbfffbdg37/dg20/dffdg146/"]

/-- Packed bitset 69 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask69 : Nat := sunMask% [
  "g33/eg181/dg154/ddfffffffffddg46/dfdg23/dg33/ddfffffffffedffffafdffffeffffbg83/bffffff",
  "fdbffffff9fffffbfbfbbg212/affff9g10/99g16/98aff9g24/9faffdg170/effffbfddg25/bfeg27/bff",
  "d9g427/9ffeffbfbffb8ffeg33/9bffdg293/dfdfdddg16/dbfffdfff9g110/bbffffffffbffbg26/bfbg6",
  "7/99fc9fbfffffdffcff99g31/cbg75/eg10/8g29/bffdg23/dg49/eg43/eg53/eg126/dfbffffff9fffff",
  "ffbffb9fffffbfbg51/dffdg146/"]

/-- Packed bitset 70 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask70 : Nat := sunMask% [
  "g19/ddffffddfffffdg10/dffdfffffdffddfdfffffffdfffdg19/dfdfdg45/dffdffffffffcffdfffffdf",
  "fffffffcfffffdffdg32/dffdg24/cffffdg12/cfdefdefcfffeffefffffffdfeffffffdfffdedeg40/eg1",
  "7/eg28/dcfdffdcffffffefffffffffecfdffedeg11/eddg23/dffeeg20/cfcg15/cdfeffcdcffffddffff",
  "cfefffcdfdffecg40/eceffefeeg39/dffffffffdffdg20/dg41/dg145/cfcffdg12/dddfdfcdcfdffffff",
  "ffcfefffffffffeeg15/cfcefdg24/efeg15/eg23/effeffffffffefeffffefefffefffffeefffeefeg33/",
  "efeg22/efffffcffdg12/ecdefdefcfdffdfefdfffefdffdfffffffffecdfddffffffefcedg43/efeg155/",
  "eeg16/effffefeg58/eg40/eg11/efffffffeg10/eeg22/efffffeeg20/efeg15/dfdefddddfffffcefdff",
  "fffffcg10/ddfffdfffffffddffdg19/ecffdefeeg70/effffcdfddffffffddcefdg19/ecedfffeg21/dff",
  "ffdg16/dfffffdfdfeg17/eg20/dg18/dfefddffeg23/dffdg15/efffdcfdffdcefdfdfefdfeg11/cdefff",
  "ffffffdfefdg20/deddg20/eg245/cffdg13/cdfddffcg10/cfffdfefffffeeffffdffddffffffffcfddg1",
  "9/ecfddg20/efffffcffdg13/cdfdfcfffdfefdffdfcfffdfcdfffffffffcddfddffffffcdcffdg18/eeeg",
  "21/efefffdfcg17/dedfffffffdfcffffffeffffdfdg19/dfcedg19/dfeedfffeeg16/eg21/dfffdffdefd",
  "ffdg17/eeg19/dg19/dffedg19/efeg123/"]

/-- Packed bitset 71 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask71 : Nat := sunMask% [
  "g215/dg50/efffeffefffffffdg15/eg132/ddg23/dg26/eg15/dfffffffeg12/eg58/eg40/dffffffffdg",
  "65/dg147/effdg12/ddffffffeg10/cg11/eg16/cfeffdg24/efeg169/dg10/eg14/efffdfffffffefffdg",
  "326/eg11/efffffffeg95/eg20/dg12/dfffdg23/defeg87/ddeefdg26/eg146/dg27/efffffeg17/eg11/",
  "efdg21/eg285/dg17/cg11/eg18/eg22/eg47/dffdfffffdffffffffcg16/dfffdfffffffddeg21/eeg30/",
  "eg27/dg35/dfeeg23/effffeg39/dfffffffeg22/eg40/dffeg146/"]

/-- Packed bitset 72 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask72 : Nat := sunMask% [
  "g32/dg13/dfffffdfffdg33/dfdfdg45/dffdffffffffdg17/cfffffdffdg35/dg42/dfdffdffffffeffef",
  "ffffffdg12/dedeg93/ddg16/ecfdffeg13/eddg23/dffeg39/ddg12/dffffcfefffcdfdfffdg40/edffff",
  "feg40/dg74/dg163/dddg16/dg11/eg16/cfcffdg24/efeg58/efefffefffffefffffeg84/dffdfffffffd",
  "feg10/dg10/cdffdffffffefdedg326/eg11/efffffffeg10/eeg28/eg41/dffdffffffffdefffffffffcg",
  "10/ddfffdfffffffdfffdg23/defeg71/effffdg12/eeg21/effffffeg520/ddg16/cfffffefffffeeffff",
  "dg12/cg22/eg48/dfdfffffffefdffffcfffffcdfffffffffcdg10/ddcg22/eg48/dfffffffffdfdffffff",
  "eg26/dfceg28/eg39/dfffdg26/eg20/dg19/dfffdg145/"]

/-- Packed bitset 73 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask73 : Nat := sunMask% [
  "g46/dg23/dg72/dffffffffdffffffffdffffffffcffffffffdg35/dg42/dffffdg17/dffffffffdfffdg9",
  "6/dfffffffefffffffffeeg19/ddg23/dfffeg20/cfeg15/cdfefffffffffddffffcfeffffffdffecg45/e",
  "feg40/dg11/dg62/dg147/effdg12/ddffdg14/dfefffffffffeeg15/cffffdg26/eg159/effefdg42/eff",
  "fdg326/eg11/efffffffeg41/eg22/eg20/dg19/eg10/dg12/dfffdg23/defeeg70/effffffffdg32/cfdf",
  "ffeg21/dg21/dg27/eg41/eg392/dg13/cffddg13/cfffdg17/dg10/ddg19/effddg43/cffdfffffffefdf",
  "fffcfffffeg10/dg11/cdg22/eeg28/dg21/dfffffffdfdg13/dg19/dfffdg21/efdfffeeg38/dfffdg26/",
  "eg20/dg19/dfffdg145/"]

/-- Packed bitset 74 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask74 : Nat := sunMask% [
  "g26/dg43/dg108/dg35/dg42/dfffffffdg14/dg104/eg43/ddg23/dg42/cdfefffffffffddffffcfefffd",
  "ffdffeg101/dg62/dg145/dfcffdg12/ddg17/dg11/eg16/cffffdg186/effeffefdfdg37/effedg326/eg",
  "11/efffffffeg80/dffeffdfdg16/dg10/dg12/dfffdg23/dg93/eg22/efdg150/dg15/effffefdfffffff",
  "fdfeg325/dg13/dffffffcg10/cfffdg28/ddg19/effddg43/dffdfcfffdfffdffffcfffdg12/dffffdfff",
  "fffcdfffdg18/eeg28/dfcg29/dg33/dffeg23/eg44/dg12/dg17/eg40/dffeg146/"]

/-- Packed bitset 75 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask75 : Nat := sunMask% [
  "g14/5g11/5ff7f7fff7fffffffdffdg10/7f5g10/dg28/7d7g22/7dffeffffff77fffff6dfffff7fffffcg",
  "14/efe6fff675g10/eg23/75fffef7g18/7fffff7777f7fffffff5ffdd7f5ff7fffff7ffffffff7ff7ffdf",
  "dfdg12/dfffdg24/d557f7g34/dfffffffff7fd7fffffeg21/7f6g10/cdg19/eeffdfff7eeg25/eeg10/dg",
  "11/ddg10/dffdffecg18/edg25/cdcg27/777ff7ffdfdff5ffff7f7ff7f5g60/dfdff57fd7g138/5ffff5f",
  "f7g10/dg10/d5dffdfffffffdffdff75fd7g17/dg25/77g141/7fff666e76f7ff775ffcff65g20/7g12/77",
  "fffffffeffeddg18/6ffff5e7f6ceg18/efffeffffff7g12/7ffff7f7fff7g11/7f6ff67g12/efffeg19/6",
  "eff77eg31/e6feffff7ff7ff7ffffffff7fffeg14/ef6g46/7g24/77fefeffff7f7fffffffff7ff7g14/7f",
  "f7f6ff67fff677g31/7ff67f7f6f7g24/eeefffffdffffffffddfdg16/dg10/dg12/dfffdg23/dcfeeg27/",
  "7e7f7fff75g35/6fffff75fffffffffeg22/cf45ddcfcg23/7fff6ff7ff7fffffffc7ff7fdg15/7fffff6f",
  "f7ffff75g32/6fffffffe7g18/5ffffd7f77ffdfffdfffff6fdfdfdg21/cfcf5ff77g31/dfdf4g29/77fff",
  "fffff777ff7ff77ff7ff7f7fff7g11/7fffffffff777g31/77ff7ff77f7g142/ecf6effeffdffffcffcdff",
  "dfdff5fff6g11/7f7efe6fffff5g10/eg20/effc5g31/777fffffffffeff7ffffff7effff6g21/777fffff",
  "feg23/e67f7g25/5fff757ff7f6g10/5d5fdff7dfdffcg18/7g11/dffecg21/efc5ffc6cg25/efeeffdg13",
  "/dffffdg17/eeg39/dfdg147/"]

/-- Packed bitset 76 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask76 : Nat := sunMask% [
  "g26/dg43/dg191/dfffdg23/dg97/dg41/ddg19/efffdg31/eeg10/dg11/ddg10/dffdfffcg100/dg62/dg",
  "164/dg51/dg174/eefeg60/ddg18/effffdg152/eg41/efeg119/eg41/eg49/dfdg16/dg10/dg12/dfffdg",
  "23/dg32/eg43/eg39/efcg145/dffffdg18/dfdfdg25/dg309/efffeg10/cffcfffdg25/eg38/effcdg43/",
  "eg10/eg35/eg23/eeg28/dg21/dfdfdfffdfdg33/dffedg23/cg31/efeeg16/dffffdg18/eg39/dfdg147/"]

/-- Packed bitset 77 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask77 : Nat := sunMask% [
  "g14/dg31/dg23/dg29/dg42/dg26/effefffefdg35/dfffeg43/dg26/dfffdg16/dg24/dfdg56/eg34/ddg",
  "23/dg74/eg45/efeg115/dfffffdg144/dg44/dfdg18/dg173/eeffeg13/dg42/effffdg24/effefeg147/",
  "efeg165/eg41/eg26/eg16/dg30/dg16/dg23/dcfeeg28/eg83/cfdfdfcfdg27/eg41/effffffffdg32/eg",
  "27/dffffdffffffdg41/dg35/dfdfdg270/cfffffeffdfffffffddg11/eg14/effefffffdg34/ddg54/eg3",
  "5/eg23/eg34/dfffffeg10/dfffffffffdffcg34/dg21/efddg264/"]

/-- Packed bitset 78 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask78 : Nat := sunMask% [
  "g14/5g20/7g65/7g144/7ff7f7g11/dg11/7g14/dg20/dg26/d7g91/dg23/dfff7g154/dg77/dffffffff7",
  "g143/5ff7g21/dfdffdg14/5ff7g17/dg168/7ffff77f7fffff7ffffffff5g20/7g26/dg59/7g41/7g36/7",
  "ffff7g243/7g43/dg47/dg23/dg39/7g53/eg22/dfffdfdg29/6ff7ff7ffffffff7g68/7ffffffff7g68/e",
  "g323/dg35/eg99/eg94/57ff7f6g20/dffcg59/5g264/"]

/-- Packed bitset 79 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask79 : Nat := sunMask% [
  "g14/dg11/dg115/eg29/eg86/dg30/dg16/dfffdg64/dg11/dg41/ddg23/dg158/dfdg75/dfdg401/dg54/",
  "dg23/dg28/eg47/eg78/eg115/eg44/eg93/dg40/dfffdg23/dg40/dg35/eg16/eg24/dg167/eg344/efff",
  "fffdffffcffffffdffffdg18/eg88/eg10/effffeg89/dfffffeg10/dfffdfffffdffcg34/dg23/ddg33/e",
  "ffdg77/dg149/"]

/-- Packed bitset 80 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask80 : Nat := sunMask% [
  "fffdefffddg16/dfecfffffeffdffdg88/bg11/beffffdefffffefffffcfffdbffffffeg15/cdg23/ddg34",
  "/ddffffffcffcceefcffdeffffefecfeg12/eg16/ddg58/dcfffffffffddg12/effefeg28/dfdg23/dg31/",
  "89d9g10/dffff8f9ff99fffddfffff9ff9g73/99fffffb9fdfffffff9bfdffbfbfbf99bfffffdg51/dfdfd",
  "g152/9bfffffffffd9fdfffffffff99fffddcffdfdbdfffffffeg12/dffcfdg20/ddg147/afffefafdfeff",
  "ffffeffffeefdfdfffffffffcffefffdg23/d9g49/bbffeeffffaeg12/bfffffbffffeffffeefbffbfffff",
  "eeg76/befffffffffdbfffffaeffdg20/eg15/dbdg49/bfffffabeag17/eg23/eg17/bg56/cdffdffffff9",
  "efeff9f9fffcfdg10/dbg22/dfffdg23/dg31/dffcg18/cg22/eeg40/dg145/99fdfdfdfddfffffffdffef",
  "edf8f8e99dfffddcfeffbbd9g43/dfddddg52/bg14/bbg25/bg170/affeffaffeffffffffcffafdfcffdff",
  "ffffdcffedffffbfffffeg14/bg26/ddg25/cfdfdfddd9dfffffffcfd9f8fffdcaf9ffefccffdffbfbg19/",
  "cdffddg48/dfffecfffcfefffffffffcbeffffff8f9ffeffffffffbdg20/dffcg23/dfdg27/dfcffdcfdff",
  "ffff9fffffff9ffd9dg13/dfffffffeg15/dg20/dfddfdg144/"]

/-- Packed bitset 81 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask81 : Nat := sunMask% [
  "fffdeg23/eg12/dg173/dg165/ddg48/dg23/dg45/dffffafdfffbffffdg82/99fffffbg10/9bffffbfbfb",
  "ff9bg57/dfffdg386/afffffbg16/efffdfffffffffeg31/9g59/ag13/bg15/eg11/eg215/eg23/eg17/bg",
  "67/9efeff9fbfffcg36/dfffdg23/dg53/dg22/eg41/dg145/99fdg14/dfffffdfffff99ffffddg110/bg4",
  "1/bg170/affeffaffeg11/eg14/cffeg11/eg14/bg26/dg26/eg17/effbfafffffffbg91/eg27/bg90/dff",
  "fffeffffffff9fffffffbfff9dg58/dffdg146/"]

/-- Packed bitset 82 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask82 : Nat := sunMask% [
  "ffffeg23/eg160/dg25/dg45/ddffffffdg111/ddg46/dfdg23/dg31/eg13/dfffffffffdg11/dffdg94/d",
  "fffffffffdg62/dg164/dg46/dffffdg175/eg16/efffdg40/ddg197/eg119/eg23/eg91/dg18/dg23/dff",
  "fdg23/dg34/eg18/dg22/eg41/dg145/dffffdg18/dfffdfddg332/efffffeffffffffcffefffeffdg22/e",
  "g41/ddg43/effffeg99/edg15/dffffffffeg35/dffdg23/dfdg33/eg21/dg58/dffdg146/"]

/-- Packed bitset 83 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask83 : Nat := sunMask% [
  "ffffeg21/dffdfffffeg112/dg41/dg23/dg47/dg48/dg59/eg10/dg48/dg23/dg145/dg29/dg60/dfdg38",
  "6/eg122/efffffeg41/eg78/eg41/eg73/efeeg41/eg93/dg16/dg27/dg23/dg53/dg22/eeg40/dg145/dd",
  "fdg22/dg63/dfddg267/efffffeg11/dfffffffffdg65/dg54/effffeg95/eg18/effffeg87/dfffffeg16",
  "/dg63/dfddg146/"]

/-- Packed bitset 84 in the quad geo5r11pos y certificate. -/
noncomputable def certificateQuadGeo5R11PosYMask84 : Nat := sunMask% [
  "fffdeg23/effffffeg94/bg11/bfffffdg17/bg23/dg23/dg166/ddg48/dg23/dg34/bg10/dffffafffffb",
  "g10/9ff9g73/99fffffbg13/dffbfbfff99bg57/dfffdg386/ag26/dg41/9g59/ag13/bg27/eeg77/effff",
  "fffffdfffffffeg23/eg17/dg49/bfffffefeeg17/eg23/eg17/bg75/bfffeg13/bg26/dg23/dg53/cg22/",
  "eeg40/dg145/99fdg20/dfbfff99g11/bbg103/bg15/bg25/bg198/dg65/dg25/eg22/affffefffffeg88/",
  "effffffeg10/bfffffffffbffeffffffffbg78/dfffffeg16/bffdg23/eg36/dffdg146/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R11PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R11PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R11PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R11PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R11PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R11PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R11PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R11PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R11PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R11PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R11PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R11PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R11PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R11PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R11PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R11PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R11PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R11PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R11PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R11PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R11PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R11PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R11PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R11PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R11PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R11PosYMask25
private noncomputable def m25 : Nat := (sunMask% ["g2880/"])
private noncomputable def m26 : Nat := certificateQuadGeo5R11PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo5R11PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo5R11PosYMask28
private noncomputable def m29 : Nat := (sunMask% ["g2880/"])
private noncomputable def m30 : Nat := (sunMask% ["g2880/"])
private noncomputable def m31 : Nat := certificateQuadGeo5R11PosYMask29
private noncomputable def m32 : Nat := certificateQuadGeo5R11PosYMask30
private noncomputable def m33 : Nat := certificateQuadGeo5R11PosYMask31
private noncomputable def m34 : Nat := certificateQuadGeo5R11PosYMask32
private noncomputable def m35 : Nat := certificateQuadGeo5R11PosYMask33
private noncomputable def m36 : Nat := certificateQuadGeo5R11PosYMask34
private noncomputable def m37 : Nat := certificateQuadGeo5R11PosYMask35
private noncomputable def m38 : Nat := certificateQuadGeo5R11PosYMask36
private noncomputable def m39 : Nat := certificateQuadGeo5R11PosYMask37
private noncomputable def m40 : Nat := certificateQuadGeo5R11PosYMask38
private noncomputable def m41 : Nat := certificateQuadGeo5R11PosYMask39
private noncomputable def m42 : Nat := certificateQuadGeo5R11PosYMask40
private noncomputable def m43 : Nat := certificateQuadGeo5R11PosYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo5R11PosYMask42
private noncomputable def m44 : Nat := certificateQuadGeo5R11PosYMask43
private noncomputable def m45 : Nat := certificateQuadGeo5R11PosYMask44
private noncomputable def m46 : Nat := certificateQuadGeo5R11PosYMask45
private noncomputable def m47 : Nat := certificateQuadGeo5R11PosYMask46
private noncomputable def m48 : Nat := certificateQuadGeo5R11PosYMask47
private noncomputable def m49 : Nat := certificateQuadGeo5R11PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo5R11PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo5R11PosYMask50
private noncomputable def m52 : Nat := certificateQuadGeo5R11PosYMask51
private noncomputable def m53 : Nat := certificateQuadGeo5R11PosYMask52
private noncomputable def m54 : Nat := certificateQuadGeo5R11PosYMask53
private noncomputable def m55 : Nat := certificateQuadGeo5R11PosYMask54
private noncomputable def m56 : Nat := certificateQuadGeo5R11PosYMask55
private noncomputable def m57 : Nat := certificateQuadGeo5R11PosYMask56
private noncomputable def m58 : Nat := certificateQuadGeo5R11PosYMask57
private noncomputable def m59 : Nat := certificateQuadGeo5R11PosYMask58
private noncomputable def m60 : Nat := certificateQuadGeo5R11PosYMask59
private noncomputable def m61 : Nat := certificateQuadGeo5R11PosYMask60
private noncomputable def m62 : Nat := certificateQuadGeo5R11PosYMask61
private noncomputable def m63 : Nat := certificateQuadGeo5R11PosYMask62
private noncomputable def m64 : Nat := certificateQuadGeo5R11PosYMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo5R11PosYMask64
private noncomputable def m65 : Nat := certificateQuadGeo5R11PosYMask65
private noncomputable def m66 : Nat := certificateQuadGeo5R11PosYMask66
private noncomputable def m67 : Nat := certificateQuadGeo5R11PosYMask67
private noncomputable def m68 : Nat := certificateQuadGeo5R11PosYMask68
private noncomputable def m69 : Nat := certificateQuadGeo5R11PosYMask69
private noncomputable def m70 : Nat := certificateQuadGeo5R11PosYMask70
private noncomputable def m71 : Nat := certificateQuadGeo5R11PosYMask71
private noncomputable def m72 : Nat := certificateQuadGeo5R11PosYMask72
private noncomputable def m73 : Nat := certificateQuadGeo5R11PosYMask73
private noncomputable def m74 : Nat := certificateQuadGeo5R11PosYMask74
private noncomputable def m75 : Nat := certificateQuadGeo5R11PosYMask75
private noncomputable def m76 : Nat := certificateQuadGeo5R11PosYMask76
private noncomputable def m77 : Nat := certificateQuadGeo5R11PosYMask77
private noncomputable def m78 : Nat := certificateQuadGeo5R11PosYMask78
private noncomputable def m79 : Nat := certificateQuadGeo5R11PosYMask79
private noncomputable def m80 : Nat := certificateQuadGeo5R11PosYMask80
private noncomputable def m81 : Nat := certificateQuadGeo5R11PosYMask81
private noncomputable def m82 : Nat := certificateQuadGeo5R11PosYMask82
private noncomputable def m83 : Nat := certificateQuadGeo5R11PosYMask83
private noncomputable def m84 : Nat := certificateQuadGeo5R11PosYMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [78306, 27167, 56, 210827, 23869, 47249, 47268, 203629, 35865, 68757, 78346, 78692, 7363, 69545,
    71492, 30284, 181470, 281, 88718, 189707, 24161, 47356, 29667, 73551, 85601, 120563, 377,
    118310, 42805, 74707, 83691, 30405, 96002, 88740, 407, 45443, 77069, 1975, 77103, 24397,
    183751, 8964, 112145, 119850, 77036, 29804, 27644, 121871, 74762, 121824, 7880, 905, 45687,
    24572, 30528, 72092, 188948, 225917, 230987, 24535, 8866, 27347, 93810, 100809, 20283, 128002,
    100607, 109107, 70727, 200199, 8449, 28317, 27607, 9011, 165259, 54985, 64568, 24642, 24447,
    171870, 198439, 71708, 139794, 27536, 1291, 19288, 30862, 92518, 79095, 255499, 69150, 47739,
    120803, 54933, 8314, 64764, 100726, 64803, 71850, 26391, 100661, 29754, 45806, 200356, 8416,
    78448, 34408, 69644, 20420, 49822, 118520, 101163, 87599, 128851, 3262, 48649, 78390, 149268,
    222022, 222872, 55525, 10749, 169949, 48433, 75299, 65200, 161527, 195227, 214332, 56017,
    129114, 55664, 108539, 20526, 121999, 56186, 114128, 78467, 142450, 77174, 171954, 183629,
    122015, 114146, 205349, 114587, 66293, 71962, 192782, 66364, 28377, 10765, 121968, 119839,
    184242, 112181, 71155, 160479, 28139, 34185, 56678, 108574, 9297, 182481, 65274, 46070,
    113232, 26671, 189246, 122138, 122245, 121552, 28010, 95017, 114282, 197577, 122157, 72537,
    25366, 58057, 80145, 122348, 108687, 119416, 92784, 95342, 42715, 80268, 78435, 211826, 9857,
    260804, 113168, 106368, 55584, 66399, 101557, 10260, 149559, 84776, 49470, 112091, 233629,
    122458, 120010, 92749, 168390, 26803, 193697, 161732, 122319, 121049, 122691, 218349, 247588,
    31768, 209966, 43275, 189998, 187729, 85298, 80685, 96046, 13101, 122563, 102601, 28922,
    204436, 102629, 25657, 145252, 65112, 66441, 106262, 28196, 12120, 77365, 77390, 122527,
    109716, 168986, 37719, 92760, 166106, 209909, 127604, 266157, 251118, 122268, 71236, 72511,
    90017, 122686, 120982, 20792, 20817, 126008, 149659, 10395, 66819, 145745, 44681, 11489,
    20977, 142926, 72755, 122431, 66022, 11608, 98845, 22051, 199618, 12715, 207071, 122713,
    122207, 205252, 88535, 122614, 212343, 11042, 80361, 65914, 93935, 233342, 57316, 30049,
    37919, 122582, 114860, 122777, 114897, 240887, 210068, 77844, 291502, 240919, 201144, 67247,
    273597, 129557, 86585, 223713, 77861, 122979, 97383, 269143, 122998, 13610, 123008, 197787,
    13652, 164418, 25732, 72938, 123177, 123190, 175468, 146281, 177901, 166836, 67438, 278264,
    290171, 226136, 70222, 288241, 80995, 282134, 223957, 141043, 123434, 244596, 59902, 59908,
    254254, 238899, 123485, 207682, 269586, 220850, 59980, 123510, 155790, 274847, 123541, 75645,
    291034, 29011, 164678, 123568, 73060, 103065, 126126, 121600, 166996, 123648, 25791, 123717,
    115749, 123759, 194119, 172705, 155073, 167060, 121180, 123807, 268609, 81677, 249281, 123824,
    260423, 246763, 220996, 280443, 5515, 265227, 14884, 123914, 169308, 272926, 123951, 276507,
    103460, 244995, 280491, 116111, 137822, 232763, 116204, 124035, 124054, 73136, 237489, 130608,
    124108, 73157, 223261, 119577, 127128, 85363, 121256, 219410, 280350, 124163, 178723, 190055,
    167206, 286603, 202274, 130794, 121767, 169334, 280375, 61439, 82122, 124320, 253138, 6181,
    78249, 124431, 248504, 124442, 258921, 113042, 168442, 147414, 116623, 82231, 15873, 116703,
    234443, 268358, 257285, 280504, 61733, 280523, 116854, 124575, 116872, 124585, 124598, 116896,
    257260, 291895, 138209, 124646, 116938, 219198, 45158]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [6656, 165853, 162904, 23179, 32410, 219207, 61978, 230446, 188017, 124773, 124800, 230450,
    124876, 188450, 133628, 23265, 23295, 124901, 208914, 274530, 110572, 45252, 153677, 119242,
    23364, 104959, 273489, 124944, 78288, 125029, 32501, 35059, 29388, 280564, 256875, 82936,
    167620, 276322, 68365, 285269, 222814, 273073, 117497, 205111, 151315, 241879, 251821, 234753,
    32517, 91537, 125279, 289625, 245954, 17438, 237026, 125317, 83306, 139138, 107472, 236689,
    235022, 93652, 139195, 87075, 285532, 63256, 125418, 216359, 43487, 108921, 236772, 107513,
    125449, 105409, 260660, 110808, 125475, 110826, 107547, 125506, 125532, 125548, 125561,
    187170, 125578, 205205, 76982, 17724, 155413, 125680, 87994, 283405, 85458, 291315, 70582,
    98582, 159716]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [47242, 7290, 23891, 68825, 214871, 63831, 70611, 30245, 18379, 24019, 23910, 132555, 63914,
    128592, 119106, 157, 123, 78671, 7376, 42363, 35449, 100475, 204257, 193268, 30347, 64038,
    139714, 71525, 64291, 64016, 85544, 139742, 63980, 7452, 47420, 18701, 85782, 43077, 64108,
    68832, 30313, 54050, 64918, 47650, 63930, 27326, 26344, 69072, 73645, 183815, 200226, 27262,
    19046, 43611, 397, 78905, 215723, 121893, 95965, 113474, 7959, 128521, 206343, 27337, 54352,
    26723, 34142, 7772, 54111, 68853, 83730, 83942, 1019, 43985, 64630, 31465, 69114, 74163,
    69622, 24558, 108254, 106142, 132561, 64789, 8998, 31206, 220001, 24039, 92667, 27711, 68954,
    48248, 71836, 175445, 211335, 54723, 47768, 54668, 182984, 24347, 64840, 30581, 77291, 128622,
    206861, 79757, 9595, 126092, 69593, 64614, 47955, 194781, 215967, 55099, 65084, 195553,
    128117, 65098, 133218, 69356, 151896, 101016, 30906, 56041, 9607, 1890, 79475, 66767, 4043,
    57066, 159992, 194456, 30500, 42678, 206917, 41536, 126058, 86524, 67134, 223553, 209969,
    48089, 47925, 211873, 55846, 113872, 55365, 56095, 24762, 101221, 164619, 176907, 20027,
    27984, 55748, 140066, 209895, 198328, 111356, 12093, 28495, 50233, 154647, 114378, 127786,
    168595, 211624, 129246, 120531, 72549, 250187, 57008, 3470, 72586, 122180, 12445, 72234,
    133190, 30491, 57132, 126911, 25411, 57372, 66013, 25475, 200882, 184452, 207028, 58389,
    169927, 84137, 58469, 102561, 120122, 77781, 80252, 155480, 157390, 72896, 4760, 59468,
    238807, 123222, 270208, 176096, 242527, 84930, 287566, 22709, 60303, 134295, 115904, 264641,
    61279, 246164, 147213, 116550, 73270, 252443, 272248, 40018, 253300, 276301, 232612, 226876,
    232493, 82879, 105398, 23605]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [53763, 68784, 31128, 7297, 307, 33230, 64138, 180507, 45668, 53782, 53813, 232900, 64001,
    209791, 42407, 48351, 27631, 239821, 181399, 53935, 47501, 8079, 128016, 133165, 1906, 166443,
    34703, 71821, 36439, 35579, 8268, 182507, 47866, 54788, 72331, 66252, 96209, 11878, 176889,
    90056, 157015, 96627, 74230, 59651, 271550, 173974, 147089, 52320, 110550, 241836, 250969]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [53763, 7297, 53813, 214254, 307, 33230, 64138, 232900, 180507, 53782, 45668, 64224, 106114,
    209791, 8085, 101303, 42407, 41288, 53986, 48351, 54214, 133165, 35644, 239821, 181399, 53935,
    47501, 29722, 128016, 84653, 30394, 182507, 54790, 19483, 1906, 64384, 71821, 48005, 36439,
    8268, 144920, 47866, 66252, 220284, 57343, 96627, 77734, 107012, 243465, 271550, 173974,
    147089, 52320, 120380]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 31128, 64001, 134951, 7297, 232900, 96065, 94605, 8079, 209791, 26614, 42407, 30367, 48351,
    128016, 29740, 29722, 133165, 28349, 1906, 181211, 34703, 107038, 181399, 200059, 48005,
    36439, 35579, 215079, 96249, 90056, 99849, 25509, 96627, 59651, 277385, 243465, 185525,
    173974, 110550, 120380, 74339, 241836]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [15, 68784, 43517, 63820, 35373, 31128, 134951, 94852, 64001, 160600, 30367, 128016, 29740, 305,
    32989, 107024, 181399, 35579, 215079, 30394, 182507, 54788, 119729, 90056, 59659, 73028,
    243465, 230104, 173974, 175782, 110550, 120380, 241836]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [15, 47242, 7297, 31143, 68825, 63831, 35383, 157, 105828, 132555, 35901, 35449, 7376, 85542,
    193268, 41288, 78741, 127068, 43611, 47420, 94605, 204257, 95965, 64138, 68853, 88023, 85782,
    24131, 64108, 63970, 18701, 27326, 64016, 64224, 47501, 43668, 200059, 68832, 209791, 85581,
    54703, 24658, 113475, 69072, 54214, 24039, 134980, 36149, 200226, 30394, 54739, 85143, 181437,
    29740, 106114, 7959, 84653, 54111, 36439, 78837, 54706, 211335, 206321, 8641, 69319, 78905,
    190433, 77018, 155600, 64384, 24558, 54352, 85815, 197441, 128016, 168227, 85696, 127052,
    183268, 74682, 48005, 26723, 48248, 64630, 69114, 64433, 133165, 101073, 169752, 56041,
    145069, 9595, 184285, 49372, 66013, 126092, 67134, 69622, 83942, 108254, 69284, 48211, 172727,
    55097, 195553, 128117, 55417, 77203, 151896, 55282, 101016, 56645, 12893, 56800, 127114,
    110032, 211624, 72549, 30491, 30500, 42678, 270262, 235499, 114537, 69593, 66192, 54028,
    48380, 65060, 72331, 113872, 114571, 65084, 55365, 66214, 31221, 55446, 9463, 69356, 55247,
    56095, 109636, 77507, 65623, 9607, 3234, 56288, 162043, 49439, 84039, 28017, 145783, 56390,
    114378, 50767, 69891, 56958, 95126, 80441, 84862, 177080, 181211, 31948, 25355, 50442, 72586,
    58069, 90114, 57132, 140754, 169230, 70037, 57372, 223531, 206838, 58405, 57456, 77734, 58469,
    77769, 77781, 57553, 50580, 219315, 58912, 222215, 59338, 157390, 72896, 4752, 238807, 22421,
    222604, 59763, 115523, 156468, 251378, 243465, 51024, 284465, 134295, 157971, 103194, 78079,
    51373, 124152, 228958, 271649, 73270, 61669, 252443, 134185, 150714, 126374, 279150, 275764,
    52561, 158800, 236994, 232397, 43352, 232612, 120380, 82879, 192109]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [70593, 30245, 70611, 63914, 23891, 53763, 78671, 43562, 181399, 53813, 63930, 42363, 123,
    64291, 128521, 30347, 397, 19046, 53935, 8959, 48035, 183815, 8085, 42407, 139714, 100475,
    132955, 8268, 204519, 27337, 26344, 106142, 127012, 31465, 132561, 182507, 55683, 106975,
    53843, 232900, 54050, 8998, 47042, 239821, 259873, 120019, 134254, 66767, 144486, 58250,
    93850, 126058, 58389, 244771, 176096, 178145, 84930, 14518, 111155, 60303, 271550, 61279,
    147089, 190040, 116550, 52320, 276301, 275838, 255247, 226876]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [70593, 53763, 7312, 43562, 30818, 43194, 53935, 53813, 63930, 24085, 64291, 275010, 8983,
    42407, 64223, 35434, 34418, 113612, 53843, 24117, 132955, 1204, 128677, 111929, 55683, 71821,
    21208, 865, 183815, 8085, 47866, 29969, 19777, 106975, 58380, 58389, 99270, 53986, 132753,
    172749, 127012, 252819, 132561, 54668, 24347, 79046, 55260, 152287, 11175, 93019, 58693,
    101818, 58250, 110140, 244771, 248187, 14518, 111155, 60184, 60227, 128645, 60303, 285371,
    271550, 61279, 67833, 272209, 224742, 275838, 126645]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [70593, 70611, 7312, 43035, 7501, 42363, 47011, 43198, 100567, 30347, 24085, 36020, 397, 128521,
    64223, 96065, 132753, 118324, 24117, 21208, 34418, 111929, 194781, 8998, 42843, 48120, 190270,
    8506, 64987, 106975, 127012, 70756, 87516, 36865, 211415, 127748, 168531, 101221, 88187, 2500,
    44523, 4091, 93019, 228599, 128544, 101818, 77705, 110140, 194305, 244771, 31972, 11832,
    99270, 14518, 111155, 60184, 285371, 133500, 67833, 224742, 39812, 259976]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [30245, 7290, 70611, 139876, 128592, 47011, 30347, 63930, 42363, 64291, 128521, 397, 24117,
    42407, 135112, 215723, 139714, 19046, 96065, 36020, 183815, 100475, 27337, 8079, 31465,
    194781, 8998, 57759, 83730, 48120, 190270, 132561, 54668, 106975, 169927, 194305, 26344,
    68954, 106142, 24347, 31206, 24762, 113747, 50049, 12093, 211915, 44523, 101818, 110140,
    22003, 140046, 126058, 112383, 11832, 163980, 176096, 277385, 60303, 115904, 116313, 253300,
    276301, 226876]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 31139, 35383, 70611, 157, 35449, 53831, 42363, 47011, 85544, 43198, 96065, 30367, 18701,
    64108, 94605, 43611, 24131, 27326, 41260, 63980, 100567, 64001, 24117, 107674, 397, 88023,
    113475, 36020, 85581, 73641, 128521, 29740, 106114, 128722, 199809, 8079, 31206, 200059,
    88792, 176454, 35545, 194781, 42861, 78905, 135112, 144108, 24949, 33566, 71150, 36439, 7959,
    176308, 128016, 78837, 8381, 68954, 27554, 121918, 69114, 54552, 85696, 74163, 8998, 252516,
    64384, 48120, 48089, 1040, 166297, 54111, 8506, 64433, 83942, 155600, 168382, 101221, 20531,
    9699, 42843, 69622, 48248, 110853, 190270, 32963, 65477, 3019, 77203, 21388, 57066, 11425,
    42678, 128170, 189892, 77705, 22003, 66013, 140046, 210018, 73826, 194305, 106519, 100917,
    109125, 55097, 195553, 114160, 118496, 77475, 55255, 169624, 127210, 56041, 77507, 84039,
    21676, 25337, 93019, 211624, 129377, 41518, 170004, 184431, 30500, 114655, 11451, 31748,
    102453, 270262, 145442, 25509, 165558, 247944, 126058, 25597, 169927, 21065, 126092, 44327,
    113343, 31972, 48257, 65084, 133165, 31221, 65098, 189513, 109397, 109610, 182459, 69356,
    125814, 113747, 49348, 197627, 111356, 87484, 88187, 28017, 2500, 128096, 145783, 86088,
    114378, 111396, 50767, 69891, 210687, 197662, 80441, 206887, 44523, 129232, 72549, 58650,
    161822, 72586, 90114, 128544, 194456, 102405, 24859, 101818, 101871, 192836, 110140, 57359,
    41536, 206834, 96981, 247735, 77753, 107038, 77781, 37557, 102616, 67177, 11832, 244119,
    257468, 289459, 115366, 137142, 157481, 146303, 278126, 222604, 262866, 97806, 277385, 201838,
    115571, 115601, 115660, 218609, 287566, 22715, 237334, 107951, 115904, 51373, 265377, 103485,
    237449, 258707, 116213, 287012, 116313, 130672, 198577, 258141, 282624, 234296, 116384,
    248472, 116501, 120479, 280638, 126256, 293576, 224742, 116598, 29223, 132462, 241693, 191888,
    39722, 252443, 32287, 126374, 279150, 281448, 116996, 121482, 151298, 40018, 238494, 108002,
    253300, 119813, 250040, 62089, 293366, 104806, 243805, 110597, 120380, 82879]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [63831, 30245, 68825, 47242, 132555, 7290, 23910, 105828, 139876, 31128, 78741, 139714, 27337,
    193268, 134951, 30313, 64016, 19046, 68832, 68853, 24314, 19174, 64291, 63930, 100475, 85143,
    35901, 30347, 35579, 78963, 183815, 215723, 120417, 41288, 47420, 18839, 83730, 69072, 109469,
    200226, 211335, 95965, 71525, 66192, 34056, 106142, 64630, 64935, 74934, 55446, 101352,
    106975, 26344, 200177, 54668, 64840, 55365, 66214, 9463, 122223, 55247, 24762, 28495, 30491,
    57132, 34703, 57372, 223531, 120122, 77769, 80252, 78533, 59338, 72896, 128268, 172618,
    176096, 134295, 126921, 217781, 232612, 110550, 40268, 74339, 232477]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [53768, 63831, 47242, 68825, 105828, 132555, 43035, 193268, 29617, 7501, 68832, 30347, 43890,
    181118, 68853, 85783, 64223, 8641, 64016, 24039, 54214, 41288, 7754, 47420, 71525, 19513,
    69072, 74934, 200226, 211335, 69319, 204257, 181437, 66192, 24609, 88914, 127018, 172727,
    66214, 131648, 55446, 127072, 48901, 127748, 65623, 106961, 235499, 47501, 64614, 69284,
    206321, 87516, 55365, 55417, 9463, 258098, 122223, 69340, 55247, 151896, 127114, 162043,
    211915, 110032, 111389, 21843, 58069, 172129, 12445, 228599, 57132, 72243, 134270, 140754,
    169230, 57372, 223531, 277823, 58405, 77734, 67134, 77769, 78533, 72896, 128268, 271998,
    70243, 251378, 111155, 134295, 157971, 285371, 124152, 147094, 67833, 82065, 158800, 236994,
    43352, 232612, 110550]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [76157, 43517, 53768, 18351, 23961, 18546, 134951, 64223, 205223, 30313, 41225, 7501, 35484,
    30303, 100502, 112844, 29638, 71525, 33191, 18839, 27513, 8447, 19723, 7754, 29782, 48901,
    41288, 200177, 134798, 131648, 101283, 2285, 106961, 100879, 19513, 88914, 223121, 36852,
    89234, 215752, 231539, 248939, 37436, 30522, 65316, 21054, 50503, 77769, 78533, 196120,
    103001, 279947, 111155, 280407, 238067, 103500, 124152, 67833, 130762, 82065, 208434, 126776]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [76157, 63831, 68825, 43517, 18351, 53768, 35373, 23910, 7290, 31128, 30347, 134951, 64016,
    193268, 30313, 30303, 120492, 149246, 106008, 29638, 78784, 74934, 7754, 18839, 19723, 70827,
    175445, 211335, 34012, 131648, 55290, 55968, 27337, 106142, 19559, 8021, 35579, 257361, 55247,
    110024, 161678, 33312, 67151, 140930, 72896, 176096, 162504, 280407, 185482, 27045, 82065]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 35373, 7290, 31128, 63831, 70611, 30245, 68825, 23910, 157, 123, 78671, 134951, 30821,
    42363, 53831, 47011, 78784, 131346, 96065, 139714, 30347, 64016, 19046, 120492, 85544, 193268,
    100475, 64038, 64001, 30367, 397, 27326, 68832, 34056, 109469, 200226, 63930, 64291, 68853,
    73645, 78961, 30313, 29740, 24949, 63980, 113475, 24314, 215723, 120417, 43985, 149246,
    128521, 95965, 18728, 7772, 135112, 194781, 54668, 21203, 54352, 85782, 18839, 83730, 48089,
    35579, 74934, 692, 31206, 8796, 43648, 73569, 68954, 34142, 64630, 128016, 270962, 175445,
    182984, 261012, 596, 8381, 74163, 28093, 128873, 84974, 24629, 71150, 69072, 85143, 34012,
    64840, 189524, 55290, 101352, 101907, 92667, 26344, 83942, 27432, 106142, 8125, 48248, 8021,
    131426, 211335, 55099, 127210, 21388, 168382, 113747, 10823, 1890, 27980, 50168, 33312,
    129377, 30500, 11429, 34703, 206917, 57403, 126058, 86524, 107024, 67151, 31972, 27337,
    106519, 26432, 109125, 166297, 211873, 19887, 128117, 32989, 65098, 216774, 172686, 119729,
    24762, 101221, 209895, 198328, 12093, 28495, 113394, 114378, 209853, 88482, 89352, 197662,
    28702, 57008, 114812, 256008, 30491, 57132, 11451, 57187, 57222, 127283, 25509, 200882,
    247944, 44278, 169927, 102561, 194305, 100276, 37557, 113343, 57600, 67177, 11832, 90822,
    246317, 72904, 59659, 38605, 176096, 73028, 25792, 210164, 287566, 22715, 134295, 280407,
    284728, 115769, 153040, 115904, 51373, 230104, 130702, 217440, 246164, 147213, 78648, 15740,
    52155, 167290, 178976, 167304, 175782, 238494, 104656, 253300, 110550, 208986, 120380, 40268,
    74339, 241836, 270521]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [23891, 63820, 68784, 47242, 23951, 43517, 24019, 18564, 87382, 139742, 18853, 31441, 43611,
    47925, 69114, 206861, 80252, 94605, 128051, 160600, 109498, 24347, 133218, 18701, 305, 43132,
    1019, 94852, 64614, 19559, 9595, 101765, 207028, 77781, 240807, 175557, 60303, 267421, 61279,
    272248, 257892]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23891, 47242, 31139, 132555, 87382, 94605, 7959, 43611, 69114, 57759, 47925, 144108, 206861,
    80252, 47420, 88023, 18701, 66192, 109498, 24347, 85581, 64108, 24117, 108254, 64614, 1025,
    127525, 28349, 9595, 96249, 210687, 72549, 101765, 247421, 194456, 57372, 207028, 77781,
    123222, 270208, 60303, 252443, 40018, 40041, 124761, 232612, 110597]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [31139, 63820, 23951, 43517, 18853, 87382, 35952, 88310, 27221, 43611, 94605, 24139, 105959,
    27461, 27562, 69114, 57759, 35434, 100635, 27909, 206861, 140930, 24117, 19511, 65477, 37611,
    2435, 161822, 70677, 85581, 107698, 19559, 100109, 199809, 47975, 8082, 85696, 106180, 180437,
    114160, 11917, 96249, 210687, 25337, 101871, 70137, 21065, 77753, 28287, 93859, 102616,
    201838, 51853, 110597]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [31139, 63820, 68784, 139876, 23951, 127067, 43517, 18853, 35952, 26189, 88310, 144888, 180507,
    139992, 180226, 27221, 43611, 27562, 57759, 7498, 100635, 43132, 32915, 160600, 37611, 140930,
    70677, 64231, 1019, 107706, 47925, 100109, 199809, 47975, 127525, 71788, 188258, 114160,
    65477, 55140, 28361, 11917, 43172, 77781, 267421, 118809, 230295, 214686, 127692, 257892]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [15, 35383, 45431, 43035, 56, 7312, 35449, 31143, 41288, 29667, 43194, 78346, 35901, 24161,
    205223, 18476, 107674, 100567, 18516, 200059, 64223, 407, 100502, 71525, 7501, 7512, 189707,
    92401, 109440, 68832, 63970, 24117, 85581, 24131, 111929, 112823, 199266, 169394, 100607,
    29804, 113612, 54706, 92518, 128688, 27715, 29782, 54625, 54469, 27587, 111260, 54134, 7959,
    161297, 35434, 47788, 112844, 198439, 54775, 54004, 29821, 199549, 172727, 78448, 64138,
    128010, 54239, 71685, 106335, 72092, 48248, 111324, 26363, 181118, 128722, 36439, 45781,
    106114, 69284, 19288, 77069, 77103, 48229, 85815, 8204, 64384, 24609, 34140, 183751, 45467,
    69622, 106519, 20287, 19396, 36865, 3019, 113872, 154711, 101130, 109162, 199025, 127210,
    101175, 42861, 108254, 110853, 64987, 65060, 78467, 72358, 31221, 150424, 55446, 113949,
    128944, 258098, 128784, 77475, 121968, 184242, 169752, 181684, 128842, 109636, 65623, 20531,
    128138, 25185, 9156, 128780, 187579, 79339, 280926, 84672, 128963, 77461, 113168, 106589,
    125795, 189441, 66385, 111279, 77507, 9607, 10203, 88585, 109925, 119138, 106775, 65760,
    69471, 69472, 112083, 216146, 25290, 31883, 95031, 11042, 120637, 96712, 2500, 109718, 78490,
    50767, 210687, 95124, 114426, 170004, 69909, 25390, 31726, 122689, 126500, 106975, 11451,
    3707, 3715, 66865, 94934, 189505, 192782, 1756, 72191, 129114, 127748, 1851, 20699, 75166,
    112001, 49435, 129011, 102104, 102115, 84053, 114307, 56348, 69856, 57898, 50218, 37166,
    111396, 119183, 80441, 71232, 37222, 177080, 190299, 72511, 95212, 211624, 31948, 80125,
    80662, 120058, 21757, 50825, 188368, 129391, 129402, 72586, 129423, 129433, 190849, 228599,
    127821, 42678, 112114, 109555, 30976, 74153, 41764, 129267, 270262, 140754, 57359, 235499,
    129462, 207054, 44782, 58423, 129285, 78533, 181337, 102616, 72828, 177379, 122590, 129318,
    99270, 76625, 49773, 107104, 129334, 113808, 113365, 239837, 152002, 120883, 11156, 122682,
    50785, 102277, 129232, 89449, 58057, 161822, 26825, 21843, 173506, 28822, 133300, 162109,
    78506, 110140, 77279, 33720, 37919, 199618, 206958, 12715, 233368, 22211, 86148, 70946, 67162,
    67177, 216823, 151134, 22306, 129529, 84888, 85428, 267822, 151145, 129557, 240270, 215544,
    80801, 133883, 218449, 67317, 242858, 129621, 280987, 242333, 129663, 129686, 151180, 269351,
    129708, 201265, 196002, 241140, 281026, 44911, 283424, 254716, 77921, 146211, 211726, 177739,
    128268, 282354, 123057, 173653, 181870, 157481, 150549, 229980, 129797, 170535, 217053,
    244846, 99785, 251305, 205486, 129824, 238859, 99999, 95496, 252308, 292379, 269194, 267392,
    292568, 91144, 293509, 217088, 268018, 177986, 217142, 262866, 173773, 244884, 269571, 95560,
    222626, 129856, 59894, 281067, 129881, 84283, 115523, 97806, 129907, 271066, 32123, 129946,
    129990, 156468, 84291, 115609, 115641, 130054, 191399, 134653, 128303, 111155, 126126, 51024,
    130169, 107951, 222669, 130191, 130195, 130218, 130229, 130252, 112426, 172705, 110240,
    130272, 111743, 283302, 172258, 103291, 265377, 103310, 130352, 103485, 293797, 187800,
    130473, 137777, 130499, 29098, 130538, 137822, 172375, 130559, 60859, 111797, 287012, 130608,
    46888, 61093, 281143, 61157, 124152, 29158, 130661, 130672, 224510, 258526, 137970, 127130,
    86875, 158556, 277019, 67833, 84354, 288788, 74812, 147136, 130762, 5995, 202274, 130794,
    233400, 281159, 191758, 255944, 257727, 103965, 61508, 272209, 112563, 248504, 224742, 67943,
    284616]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [61596, 29223, 132462, 217517, 104191, 169032, 247374, 279916, 292134, 281207, 130924, 116836,
    292311, 265864, 124561, 252443, 282073, 32283, 281236, 6388, 52365, 130928, 130963, 130986,
    257025, 279150, 82553, 131039, 124697, 126435, 16333, 158800, 182100, 131058, 39982, 240450,
    121482, 110521, 180948, 111542, 131084, 257821, 131100, 131114, 124828, 283994, 293366,
    127711, 6917, 131160]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [70593, 23869, 47242, 7297, 47249, 47268, 210827, 78306, 47306, 181047, 193268, 18743, 69545,
    105828, 7363, 18618, 30284, 47356, 47420, 30818, 73551, 181437, 88023, 7582, 43611, 48064,
    29740, 70707, 48005, 24085, 18701, 48188, 26273, 100939, 100540, 78741, 30405, 225917, 78837,
    128677, 127068, 47501, 24397, 121871, 200221, 36149, 27656, 172749, 7839, 118324, 84653,
    88740, 68872, 132753, 470, 69114, 64488, 64108, 21208, 54703, 48211, 71604, 181511, 70756,
    135182, 85696, 19251, 905, 26723, 77036, 54214, 252819, 9011, 255499, 74682, 78907, 100879,
    54956, 92503, 47739, 79046, 9857, 66293, 55525, 127072, 47910, 68985, 88372, 1040, 48380,
    206321, 77174, 133951, 55365, 101073, 12893, 56800, 129222, 72243, 24535, 21190, 34418,
    199828, 28317, 27607, 114128, 55097, 195553, 183629, 222022, 77203, 106368, 151896, 210914,
    56615, 112181, 131913, 108539, 28143, 34185, 56678, 164619, 84776, 127114, 122245, 152287,
    28014, 110032, 30468, 12178, 250155, 84862, 122665, 168390, 109731, 211453, 24831, 121049,
    90114, 133190, 194456, 114840, 101818, 58262, 92784, 11608, 131443, 65084, 133165, 66214,
    133183, 21301, 28377, 134433, 56041, 108480, 56058, 155600, 3234, 89852, 21588, 49500, 77365,
    50140, 84039, 203832, 50705, 194996, 34591, 120954, 114378, 50334, 77588, 25355, 3470, 37815,
    210609, 122180, 122348, 26838, 132010, 21889, 133269, 188836, 57209, 57316, 177339, 70037,
    20977, 282461, 85298, 77734, 97059, 67120, 112383, 46185, 122713, 102629, 219315, 114860,
    128195, 134036, 266450, 86585, 162129, 170257, 146053, 128226, 222215, 220696, 212890, 197787,
    100345, 13862, 134085, 281483, 166836, 13899, 59669, 252916, 222604, 70243, 146552, 14518,
    103065, 60184, 284465, 60283, 257551, 157971, 103194, 81585, 60563, 149971, 197830, 178591,
    229045, 130601, 15166, 178625, 223261, 217408, 156558, 275185, 158565, 228958, 292274, 6181,
    78239, 112609, 269651, 116623, 277080, 268358, 52237, 256770, 281607, 124585, 196779, 134185,
    39870, 161196, 281448, 133567, 252511, 61964, 40018, 265442, 40109, 108000, 275834, 230450,
    104806, 243805]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63831, 53763, 203629, 27167, 7376, 157, 132555, 64016, 53935, 85564, 131580, 118428, 200226,
    24303, 100650, 53843, 64224, 42805, 64330, 165259, 54739, 54651, 204391, 381, 24039, 24572,
    8072, 209791, 85143, 77018, 55606, 55683, 204257, 85782, 53986, 71821, 1975, 100809, 197441,
    134980, 131510, 100722, 47866, 209793, 69150, 19777, 65133, 55290, 56645, 56095, 3262, 48649,
    149498, 58250, 66192, 64630, 24658, 76211, 29969, 171954, 71962, 55260, 140551, 45965, 101016,
    56017, 56186, 56288, 156718, 56320, 92749, 119416, 44681, 121582, 22051, 58469, 50581, 122979,
    162276, 248187, 22421, 237288, 60227, 128645, 278697, 271550, 116854, 193086]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [7274]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [203629, 27167, 29617, 7376, 43890, 126846, 68921, 76494, 47431, 64176, 134859, 85564, 24949,
    131580, 118428, 24303, 53843, 64330, 27729, 42357, 48118, 223105, 8072, 131510, 26245, 150352,
    69146, 101359, 58250, 85783, 73559, 100699, 47956, 43719, 252516, 101283, 131888, 204683,
    125912, 189288, 33191, 134895, 1964, 211895, 88914, 100726, 19777, 41467, 238618, 133133,
    142499, 109663, 235634, 33692, 156718, 112073, 102745, 65792, 114066, 151509, 44523, 21918,
    76407, 65316, 121582, 192861, 93175, 237288, 278697, 280491, 116384, 249041, 264659, 168097,
    281217, 116852, 126370, 160506]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [63831, 203629, 27167, 7376, 29617, 132555, 157, 85601, 24949, 64224, 190270, 48120, 24303,
    100650, 200226, 27729, 42363, 181470, 42805, 64016, 88718, 96065, 381, 27326, 24572, 43719,
    209791, 69146, 215118, 101359, 204257, 85783, 24039, 1975, 100809, 252516, 65133, 3262,
    235634, 48649, 66192, 24658, 100726, 171954, 128117, 168531, 56186, 112073, 95017, 92749,
    88187, 44523, 119416, 44681, 65318, 66015, 22051, 192861, 122979, 278839, 238807, 22421,
    146303, 133500, 116384, 208434, 168442, 281217, 116854, 291895, 126374]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [70593, 27166, 23869, 78310, 42357, 131349, 29617, 18743, 77050, 69545, 134859, 7363, 29711,
    105828, 216, 30818, 30284, 100419, 53843, 47420, 126846, 85564, 47431, 68921, 73551, 76494,
    181437, 88023, 31159, 47501, 18701, 64176, 41259, 24085, 64330, 225917, 100540, 470, 36149,
    45448, 24949, 128677, 134895, 68872, 71150, 8964, 118428, 176456, 64488, 70707, 26245, 84653,
    7880, 27656, 27733, 78741, 131580, 24303, 134211, 134475, 71604, 118324, 448, 48005, 182418,
    26273, 43213, 54214, 43719, 54535, 100722, 69146, 134490, 127068, 88914, 77036, 1335, 54113,
    246110, 34101, 21208, 54703, 48064, 100933, 48211, 176286, 73641, 131510, 64654, 180395,
    55276, 53967, 68985, 100917, 26450, 94852, 100691, 203761, 47956, 134798, 24672, 131606,
    55209, 199851, 101359, 235634, 53987, 905, 26723, 223105, 88372, 150352, 252819, 79046, 65519,
    216774, 87599, 131913, 204683, 131562, 109663, 79964, 66684, 72243, 58250, 1964, 48118, 21190,
    211895, 19376, 176158, 1396, 19777, 55097, 41467, 65084, 268089, 55398, 77203, 2126, 101073,
    1658, 194226, 77318, 48901, 142499, 36676, 134433, 131888, 57712, 108539, 135530, 108574,
    131931, 84776, 152228, 56800, 156718, 122245, 28014, 102047, 21588, 125912, 50705, 200779,
    37207, 169691, 20792, 3470, 189288, 132864, 132688, 188836, 199607, 169920, 121582, 33730,
    93175, 47910, 69609, 100879, 34418, 69267, 73559, 42502, 206321, 131852, 238618, 113897,
    128117, 10654, 133183, 55950, 21303, 233773, 65556, 108480, 155600, 69771, 89852, 112073,
    197627, 101671, 76381, 65786, 113401, 50140, 112111, 110032, 56902, 114356, 30468, 12178,
    250155, 28632, 151509, 134249, 44517, 122665, 109731, 211453, 37815, 210609, 136499, 74529,
    21918, 244568, 133271, 142688, 37436, 10456, 145745, 260820, 65318, 66022, 77734, 192861,
    112383, 110195, 246139, 102629, 256427, 114944, 205674, 289810, 59187, 201463, 204871, 59669,
    218543, 162449, 241254, 244598, 70243, 59952, 146552, 22625, 268296, 237288, 14518, 269474,
    81481, 60275, 157971, 268609, 249263, 33811, 197830, 224379, 111042, 60952, 61128, 156558,
    249447, 276836, 158565, 228958, 281416, 156052, 121767, 226290, 249041, 51957, 78239, 162551,
    208478, 134165, 147414, 116623, 234404, 221460, 256770, 264659, 82342, 116852, 116872, 61823,
    138254, 161196, 16267, 179053, 6641, 150857, 134720, 112682, 108821, 61964, 160506, 247849,
    70433, 108002, 40142, 46344, 158889]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [7274]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [7272]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [76157, 35373, 111630, 27212, 181479, 85783, 43890, 106060, 176210, 134778, 225928, 100476,
    64828, 131525, 71709, 19909, 31384, 36020, 46483, 134896, 41602, 42843, 19723, 71837, 135765,
    25137, 238631, 50654, 43611, 100773, 109125, 134831, 54435, 55197, 140551, 118537, 114244,
    110014, 102757, 200799, 133008, 190671, 131706, 110997, 13125, 146016, 13893, 81042, 284465,
    244625, 149971, 160247]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [7297, 132554, 210827, 33191, 181479, 176210, 43890, 35484, 7582, 100476, 47268, 85783, 36020,
    29740, 64681, 225928, 78837, 42843, 55365, 19909, 100773, 41602, 24397, 121918, 69114, 131525,
    8383, 195553, 101283, 206589, 102757, 21736, 90114, 194456, 43611, 134831, 28317, 77174,
    66222, 184205, 66293, 127072, 56058, 140150, 28143, 114066, 200799, 120954, 233342, 50334,
    76407, 11608, 4295, 90847, 123177, 13893, 284465, 81585, 244625, 149971, 103583, 188874,
    186184, 196725, 260528, 6596, 281448, 265442, 104806, 243805]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [27166, 23869, 18351, 35373, 203629, 42357, 29617, 105847, 131349, 24358, 134859, 7363, 182302,
    216, 100419, 100476, 126846, 33191, 47431, 68921, 53843, 85783, 35484, 31159, 36020, 181479,
    108205, 176210, 100650, 24949, 68872, 64330, 63903, 70707, 43719, 176456, 74762, 128677,
    100540, 105866, 139937, 54198, 225928, 587, 134416, 31348, 54612, 27733, 131580, 100699,
    203726, 69146, 24303, 246110, 18537, 905, 21208, 48064, 71150, 100933, 176286, 85758, 134798,
    54459, 64828, 53987, 100773, 27351, 19513, 182418, 8964, 30416, 131525, 24672, 180395, 42843,
    100879, 1964, 24533, 211895, 26723, 176158, 88914, 131510, 34101, 24473, 19909, 108574,
    101379, 47910, 131443, 70881, 69601, 48118, 54817, 160882, 100726, 142325, 85153, 131648,
    268089, 48901, 144970, 57748, 101024, 100917, 69267, 109125, 73559, 24397, 48211, 114160,
    10654, 131606, 2126, 19896, 113978, 101073, 1658, 194226, 77318, 55197, 25137, 142499, 36676,
    206589, 131888, 57712, 142403, 109663, 19963, 164619, 101399, 33692, 36984, 75131, 102703,
    238545, 112073, 110014, 102047, 102757, 34505, 50140, 66684, 169691, 114795, 161847, 30491,
    58216, 25424, 89714, 121063, 102547, 93175, 133201, 857, 48362, 43910, 45704, 145584, 26600,
    131852, 176961, 41467, 260946, 129094, 36638, 101283, 233773, 112181, 101014, 151086, 108480,
    246615, 131562, 101359, 109179, 69771, 131925, 237256, 145288, 89852, 197627, 12051, 102745,
    108595, 113401, 204334, 110032, 114066, 128096, 12952, 200799, 198738, 145783, 152404, 250155,
    102175, 102179, 151509, 197662, 13026, 119871, 122665, 11297, 72549, 101712, 140691, 101759,
    37815, 136509, 28751, 41722, 24831, 244568, 108364, 133271, 110997, 140335, 260826, 41533,
    65316, 277823, 12618, 25521, 43290, 111441, 20182, 192861, 13125, 112383, 24898, 110195,
    34782, 42488, 13146, 25668, 249072, 157104, 38376, 269447, 143063, 255860, 134085, 123202,
    26988, 115472, 97645, 144566, 170610, 59669, 143123, 281393, 218543, 81042, 178104, 91289,
    115586, 22625, 132230, 180789, 237288, 14474, 130122, 51044, 284465, 157971, 152982, 234205,
    107194, 81631, 51328, 103510, 103520, 149971, 197830, 112483, 247770, 208228, 285437, 265198,
    156558, 249447, 287466, 228950, 75869, 281416, 121767, 126914, 280375, 113014, 112538, 78239,
    104075, 104156, 82258, 164059, 221460, 61732, 288588, 82342, 104279, 104313, 132469, 6596,
    281448, 45158, 179053, 6641, 217646, 150857, 108821, 269291, 160506, 6871, 126463]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [70593, 78310, 47268, 69545, 30818, 18743, 47420, 78692, 76494, 47249, 24085, 78741, 181437,
    29711, 47501, 225917, 30284, 96065, 18701, 69114, 54535, 27656, 64488, 45448, 48005, 923,
    168504, 88023, 29740, 64176, 26273, 121918, 261012, 9145, 127068, 134895, 68985, 41602,
    223105, 1040, 8886, 73641, 113688, 216774, 84776, 56800, 122245, 28014, 125912, 90114, 132688,
    194456, 101818, 105828, 88372, 42502, 36149, 206321, 19777, 77174, 55209, 118520, 134433,
    21528, 101671, 129222, 44523, 132864, 58682, 80540, 37436, 145745, 77734, 33730, 90847,
    191220, 162449, 244598, 81585, 224379, 208153, 61128, 226290, 249041, 116623, 147664, 234567,
    138254, 161196, 108002]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [76157, 78310, 70593, 105813, 69545, 18743, 111630, 192589, 78741, 76494, 100612, 31384, 106060,
    134896, 43213, 27656, 30284, 105897, 181437, 134475, 73641, 84653, 18701, 79218, 448, 132581,
    55276, 127068, 64176, 41602, 106344, 19761, 54435, 71837, 113688, 216774, 87599, 56800, 33730,
    45448, 68985, 21190, 19365, 26273, 44109, 164813, 107736, 26485, 152228, 160043, 125912,
    106899, 58682, 80540, 132688, 77734, 102629, 241254, 178219, 224379, 61128, 281506, 160247,
    226290, 249041]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [76157, 32, 53768, 105813, 78310, 47011, 106060, 192589, 106008, 100612, 31384, 76494, 69114,
    53928, 134475, 113535, 119267, 257380, 24348, 105897, 88754, 64176, 19761, 29740, 79218,
    100809, 54435, 47039, 132570, 132581, 55276, 102947, 107691, 45448, 68985, 19365, 106344,
    77104, 164813, 107736, 188948, 113688, 36852, 96182, 152228, 160043, 125912, 109542, 132688,
    57132, 20957, 108387, 28949, 164913, 178219, 103065, 103500, 191620, 226290, 249041]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [78330, 53768, 78310, 105813, 47268, 47249, 47011, 192589, 7418, 134896, 100612, 215723, 64176,
    113535, 7754, 69114, 106008, 96065, 53928, 100809, 121918, 257380, 261012, 105897, 106344,
    73641, 19761, 132570, 43926, 55255, 29740, 68985, 26344, 214257, 47039, 71787, 36852, 3234,
    21528, 102947, 41602, 19365, 27607, 7847, 113688, 133135, 204457, 195588, 211429, 165480,
    102303, 58682, 20897, 194456, 11425, 37436, 145745, 21054, 33730, 244598, 178219, 103001,
    103065, 118719, 103500, 191620, 82065, 226290, 249041, 285118, 39870, 165371, 108002]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [27167, 23869, 18351, 203629, 47249, 47268, 78306, 42357, 29617, 47356, 182302, 47011, 134859,
    7363, 88718, 100419, 78692, 35484, 33191, 88023, 24949, 85783, 36020, 96065, 18701, 48064,
    128016, 69114, 48005, 281351, 168504, 64488, 100699, 109107, 100933, 31348, 26245, 74762,
    70756, 27729, 8964, 64259, 121918, 257380, 261012, 69146, 905, 73641, 587, 30416, 134798,
    71708, 100879, 19513, 31251, 9011, 100726, 29740, 24533, 71150, 109125, 27607, 255499, 211895,
    24397, 88372, 100801, 252516, 31568, 195553, 131648, 118520, 34476, 1291, 88914, 8886, 77174,
    114160, 222022, 66293, 106368, 20420, 48901, 144970, 101359, 112073, 133190, 69267, 1040,
    66214, 65477, 101283, 133135, 112181, 204683, 34185, 19967, 56678, 164619, 101379, 25278,
    84776, 102703, 21528, 121552, 84039, 129222, 21676, 109731, 102303, 136509, 114795, 247532,
    121049, 11425, 101818, 37436, 72737, 277823, 112383, 100925, 65084, 133165, 206977, 65112,
    149268, 133183, 118496, 28377, 142403, 246615, 101221, 75131, 106787, 122245, 102047, 50140,
    204334, 114066, 200799, 30468, 145783, 114378, 127604, 266157, 233342, 44523, 90007, 72549,
    215036, 41518, 112321, 90114, 128544, 20897, 194456, 30500, 133269, 188836, 108687, 57209,
    192836, 102453, 77705, 65316, 70037, 145482, 206838, 28856, 189998, 111441, 86532, 22051,
    20182, 25605, 156740, 192861, 129308, 13101, 110195, 42715, 33730, 80268, 2974, 11832, 25668,
    128195, 248110, 281527, 132838, 90847, 38376, 137128, 281483, 123296, 222604, 70222, 282134,
    244598, 154978, 115571, 146552, 115586, 121600, 130122, 232839, 284465, 81585, 234205, 118719,
    160211, 149971, 103583, 191669, 208256, 227582, 133500, 156558, 178723, 228958, 116384,
    133526, 248472, 188874, 292274, 121767, 280375, 82065, 147266, 280638, 208434, 219707, 104012,
    130840, 112607, 116623, 221460, 61732, 104313, 193317, 121340, 234567, 126370, 231368, 6596,
    280654, 281448, 45158, 133567, 269291, 160506, 230446, 108002, 119819, 243805]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [70593, 53768, 23961, 210827, 69545, 18743, 126846, 30284, 181437, 105828, 41260, 181470, 85544,
    24085, 100540, 85601, 100650, 27326, 193268, 73551, 47501, 397, 127018, 48120, 54214, 7839,
    78837, 47420, 70707, 42805, 68872, 78905, 21208, 64614, 7754, 225917, 36149, 45443, 381,
    199809, 27656, 85696, 55365, 55151, 56186, 12893, 8866, 112145, 119850, 28317, 47739, 268089,
    55950, 127072, 48433, 3262, 168390, 215752, 212503, 77734, 68985, 1975, 24572, 48211, 48380,
    252819, 206321, 194781, 19251, 8998, 211826, 41467, 171954, 183629, 9857, 101073, 55255,
    119839, 160479, 3234, 89852, 127114, 122527, 110032, 212224, 66674, 122665, 149506, 122348,
    26834, 57316, 177339, 66022, 102629, 86585, 146303, 223957, 164678, 103065, 237334, 157971,
    103194, 249281, 244995, 197830, 78239, 277080, 256770, 281217, 116896, 40018]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [70593, 210827, 18743, 68921, 30818, 24085, 126846, 181437, 53843, 30284, 105828, 47431, 78741,
    100540, 47501, 64176, 225928, 128677, 100650, 73551, 131580, 24303, 47420, 30405, 127068,
    134895, 68872, 100773, 7839, 70707, 21208, 176158, 54214, 214257, 176456, 225917, 36149,
    54612, 54459, 31159, 42843, 43719, 246110, 78837, 252819, 27656, 85153, 9145, 53987, 47910,
    69601, 48118, 109866, 48089, 55365, 183629, 268089, 55151, 101073, 194226, 55950, 55209,
    142499, 134433, 131888, 160471, 56800, 156718, 34505, 189288, 77734, 24898, 68985, 131443,
    1964, 26723, 73559, 48211, 48380, 206321, 41467, 171954, 10654, 260946, 184205, 127072, 36676,
    206589, 108480, 135530, 3234, 50592, 89852, 152287, 28014, 113401, 110032, 50705, 198738,
    120954, 250155, 66674, 151509, 84862, 122665, 21736, 231535, 37815, 24831, 244568, 218349,
    140335, 57316, 127627, 282461, 247944, 154847, 102629, 249072, 191220, 123177, 59669, 59952,
    185284, 180789, 60092, 103065, 237334, 157971, 103194, 81631, 293439, 197830, 208153, 223261,
    126914, 249041, 78239, 162551, 161196, 40018, 265442, 40109, 70433]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [53768, 35373, 105847, 105813, 126846, 108205, 100650, 106008, 41260, 100476, 225928, 100540,
    29638, 100612, 134416, 193418, 105866, 41225, 64001, 1964, 139937, 71787, 70707, 68874,
    113535, 214257, 7754, 19761, 132570, 203726, 47910, 100773, 31159, 69601, 54817, 176158,
    199809, 54612, 113688, 75005, 36852, 36574, 215119, 26344, 108123, 19723, 71716, 215723,
    133667, 47039, 194781, 85153, 183629, 268089, 36671, 48433, 55255, 101444, 131888, 109663,
    57748, 101399, 34505, 24898, 131443, 42843, 27351, 19365, 73559, 48211, 24473, 32963, 260946,
    19896, 114006, 101334, 36676, 108480, 3234, 145288, 12953, 198738, 212224, 152406, 102175,
    151509, 197662, 112268, 101712, 44621, 28751, 161847, 102352, 24831, 244568, 12470, 108364,
    140335, 21054, 102947, 132047, 232928, 249072, 240889, 261242, 262832, 59647, 59669, 81042,
    129892, 207669, 60057, 180789, 103001, 103065, 157971, 103194, 107194, 51328, 103500, 191620,
    197830, 126914, 164059, 288588, 39870, 132520, 31082]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [76157, 43517, 53768, 18546, 134951, 53831, 210827, 30284, 85544, 30313, 106008, 85601, 139937,
    100761, 225928, 41225, 30405, 73551, 42805, 96095, 397, 377, 64001, 48089, 214257, 45443,
    48120, 119850, 113535, 225917, 64108, 93810, 113558, 7754, 54612, 194781, 10725, 48433,
    100773, 1964, 1975, 48257, 199809, 19723, 19250, 32963, 66364, 66022, 8866, 109866, 24572,
    24642, 36852, 211826, 114006, 222872, 55255, 101334, 233629, 34505, 66674, 197662, 34373,
    43275, 247944, 21054, 102947, 107038, 44327, 140930, 31972, 102629, 25657, 240887, 115045,
    257468, 168061, 180789, 103001, 237334, 60491, 249281, 244995, 103500, 191620, 158261, 223261]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [76157, 203629, 35383, 35865, 68757, 35373, 18351, 7312, 134859, 134920, 47011, 24165, 30313,
    43198, 18668, 24368, 92401, 100419, 27221, 100476, 64001, 63980, 33191, 18893, 35484, 176210,
    100502, 85783, 7484, 100458, 24131, 18537, 29638, 139937, 100607, 100618, 281351, 163714,
    70827, 29804, 24187, 100761, 135133, 225928, 24322, 251093, 134475, 113535, 214257, 188948,
    246110, 71675, 19250, 257361, 24348, 31484, 229713, 31609, 100748, 257380, 69114, 19093,
    168227, 100726, 31540, 100661, 35498, 24267, 226632, 36310, 204546, 36020, 29740, 54612,
    75005, 100879, 135307, 100809, 27715, 134798, 85153, 261012, 27351, 19723, 27607, 24533,
    24974, 100796, 26363, 100906, 100997, 100773, 8333, 100917, 77059, 100887, 73589, 48056,
    19513, 19365, 106114, 100699, 88914, 8886, 100981, 42843, 26344, 25007, 8729, 24397, 220024,
    20287, 45467, 8239, 76267, 215742, 92811, 34140, 45696, 144173, 101077, 101114, 36671, 10725,
    101157, 19946, 100933, 36852, 78386, 72358, 2034, 190468, 150424, 80290, 114006, 77230,
    101088, 206660, 19909, 101130, 79362, 101322, 118520, 182459, 37655, 101548, 72410, 159949,
    26600, 77174, 206977, 2065, 89160, 10654, 260946, 206536, 76855, 101273, 101283, 101142,
    187691, 10058, 190733, 34192, 88962, 35529, 101568, 204718, 216562, 102675, 34320, 101609,
    42471, 101660, 84023, 237256, 57796, 102022, 79876, 10993, 49421, 95017, 194897, 102053,
    102068, 72446, 101807, 96861, 11425, 140331, 235550, 101871, 12506, 72699, 102453, 102485,
    102547, 144542, 11705, 65363, 42488, 140930, 67177, 30996, 2974, 151066, 72191, 19987, 24595,
    20077, 101587, 79316, 248027, 55806, 101987, 75131, 102703, 122139, 102745, 86199, 102757,
    34505, 200742, 101690, 102104, 102115, 3404, 90007, 102264, 102277, 206800, 12342, 101759,
    101765, 86410, 57037, 26825, 114443, 220142, 102378, 212206, 46140, 238644, 12470, 102405,
    57146, 30522, 102428, 170061, 41764, 25424, 89714, 226529, 28856, 11558, 231566, 96989,
    219076, 58423, 77723, 121059, 35711, 102563, 13073, 42696, 28257, 102601, 240827, 232928,
    231588, 78552, 77804, 101929, 101429, 101334, 46070, 20703, 145288, 238545, 102047, 75175,
    79527, 212232, 145783, 56379, 102175, 102179, 28639, 266157, 56939, 89336, 197662, 102208,
    102239, 270692, 77572, 95184, 102303, 72549, 145704, 101712, 26803, 227143, 12419, 102352,
    121049, 3637, 106961, 101818, 192836, 177314, 21977, 133300, 11489, 70037, 102900, 25521,
    111441, 187714, 86532, 57453, 210046, 21054, 197689, 156740, 22078, 66116, 22165, 102947,
    13125, 80695, 22211, 21149, 78533, 93175, 102616, 237279, 25668, 199085, 240889, 58904,
    177495, 13196, 85428, 115045, 272644, 195910, 280953, 22351, 28949, 115124, 254858, 97364,
    151209, 289672, 170386, 276454, 250316, 150823, 38376, 229559, 290387, 191238, 146204, 173647,
    196065, 201419, 207363, 282354, 288707, 266773, 223865, 72938, 212989, 77968, 13927, 33405,
    95498, 97624, 165963, 271494, 14016, 223957, 274750, 217120, 286801, 217142, 204485, 286020,
    271825, 14207, 155366, 146466, 242531, 5067, 204306, 178124, 164660, 191385, 115596, 142285,
    152779, 203929, 130054, 180789, 99557, 102969, 103001, 34817, 224097, 103065, 244177, 130122,
    284708, 132264, 115669, 103139, 237353, 256609, 119519, 130218, 103194, 173009, 103221,
    282573, 263870, 283594, 51272, 185408, 231736, 118711, 234212, 217296, 81659, 283320, 103302,
    103475, 103500, 103510, 103539, 34834, 103555, 191620, 172351, 116165, 103583, 27027, 171067,
    258638, 158393]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [103621, 39370, 153144, 208228, 71369, 287227, 293075, 137970, 127128, 261495, 230193, 103654,
    147056, 67833, 110433, 103724, 103753, 103769, 288788, 103779, 75869, 248472, 221249, 132393,
    232044, 238306, 82065, 27071, 74280, 103929, 190107, 105109, 264004, 153857, 225632, 273073,
    70483, 179319, 105231, 182199, 197025, 117550, 167634, 17052, 35135, 282196, 105270, 74352,
    139066, 197146, 193590, 168850, 288156, 63117, 251925, 63133, 26044, 125313, 255362, 45313,
    253661, 73445, 40683, 105423, 188136, 274135, 228338, 70547, 105456, 105514, 205646, 105525,
    221917, 105577, 143954, 92312, 18124, 32724, 105686, 83610, 105699, 108433, 105754, 92339,
    285295, 105775, 144078, 105782]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [53768, 23861, 78306, 31139, 47249, 42363, 35449, 24101, 71494, 29631, 7363, 190402, 200059,
    41288, 134951, 47378, 7501, 68874, 189707, 24117, 41260, 205934, 24949, 7754, 109459, 7959,
    68972, 41225, 31348, 150385, 54552, 106008, 203806, 113612, 107674, 69267, 107706, 7861,
    106047, 35434, 34101, 74439, 107775, 45443, 64384, 19680, 8175, 107788, 109125, 25061, 113558,
    27513, 194781, 19503, 48248, 71716, 19184, 183901, 64138, 42861, 19533, 24642, 8463, 8964,
    200347, 166360, 109162, 106444, 53963, 25022, 1291, 199809, 19288, 32963, 190548, 109686,
    155460, 106262, 21528, 220504, 20897, 109555, 28788, 129308, 64223, 109884, 1040, 55848,
    45547, 192754, 131648, 3019, 183982, 1658, 9988, 20420, 28377, 101175, 182481, 72053, 25278,
    69471, 84053, 44621, 28751, 21863, 190853, 20887, 110064, 112114, 58216, 11451, 108687, 57359,
    109820, 206834, 184452, 12715, 80268, 114160, 9941, 106620, 75299, 55255, 184242, 222177,
    106787, 11992, 197627, 28196, 108595, 25290, 84039, 203832, 2500, 109718, 34591, 106845,
    152315, 12987, 152062, 57935, 50767, 112268, 21676, 109731, 170004, 110101, 30976, 2922,
    11512, 110140, 43273, 56453, 22051, 21065, 199618, 20182, 101885, 194305, 110195, 107038,
    44327, 128195, 248110, 84888, 170147, 181764, 223709, 268670, 285751, 227242, 254716, 59396,
    137128, 157481, 229980, 123190, 173711, 123296, 222604, 217088, 286985, 129892, 115609, 78615,
    191399, 103103, 109274, 232839, 107951, 172705, 167045, 270336, 149971, 158261, 130538,
    287012, 103608, 263485, 210328, 257659, 130762, 121767, 113039, 105240, 110739, 279267, 87954,
    110764, 262470, 221804, 164151, 287100, 281265, 23484, 174695, 125449, 110826, 98350, 286412,
    187438, 248918, 165931]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [15, 43517, 210827, 56, 27167, 47268, 64204, 29667, 78346, 281, 71525, 30405, 96065, 85544,
    93810, 128010, 53831, 54239, 88023, 30303, 73641, 128016, 27294, 34012, 53928, 1975, 48089,
    48257, 198439, 85581, 7621, 905, 48120, 176158, 119850, 121918, 132570, 255499, 222872, 48433,
    231036, 71176, 66022, 69622, 71150, 24572, 78467, 165247, 149268, 222022, 66293, 113168,
    127214, 233629, 114298, 128544, 31768, 247944, 95342, 192861, 31972, 102629, 129557, 13836,
    162504, 60092, 30698, 111155, 249281, 208256, 67750, 61395, 208434]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [15, 43517, 105843, 56, 27166, 7512, 77050, 18516, 78346, 192589, 68832, 205223, 71525, 128010,
    43140, 105866, 96065, 18870, 128016, 29782, 73641, 19761, 132570, 85581, 71685, 53928, 108205,
    31159, 69601, 1964, 7847, 193418, 214273, 112844, 255499, 198439, 105813, 88023, 94126, 7621,
    905, 176158, 72092, 110853, 121918, 47039, 24473, 54775, 134758, 113168, 106589, 48433, 48901,
    119839, 70715, 69622, 113688, 119267, 2126, 19896, 66293, 199025, 36676, 127210, 106391,
    112091, 165480, 151509, 180600, 109542, 13058, 58241, 162109, 25548, 207054, 142711, 261242,
    269447, 81042, 223017, 178219, 111155, 257559, 111797, 290546, 126914, 226290, 208434]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [32, 43517, 105813, 105843, 41309, 18748, 281, 71525, 24158, 27294, 30303, 27172, 7584, 192589,
    53928, 18870, 7550, 205223, 204498, 105897, 242247, 187476, 222388, 24505, 7621, 8862, 68888,
    94126, 27686, 19761, 113688, 54775, 100687, 96100, 110853, 21219, 214273, 24473, 75010,
    199949, 7349, 108205, 69622, 211895, 73557, 64535, 132806, 20293, 193418, 96182, 133813,
    106602, 37017, 198251, 10894, 71176, 112083, 109542, 96873, 58241, 111023, 3758, 192861,
    107078, 107088, 57646, 1061, 106333, 176158, 164813, 19555, 94658, 119267, 135386, 135634,
    41656, 134758, 19896, 66293, 77313, 9967, 106239, 218866, 36676, 3120, 106389, 86051, 142419,
    195816, 9836, 107881, 110972, 165480, 180600, 80539, 94916, 122343, 161847, 10421, 228599,
    112351, 2848, 34701, 29914, 70946, 12796, 31815, 128663, 90957, 162504, 111155, 112448,
    158319, 126914, 6096, 226290, 117497, 159362, 74831, 230778, 159598, 267778]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [15, 32, 43517, 27167, 18748, 46789, 204498, 64204, 53831, 281, 192589, 29667, 30303, 205223,
    7584, 18870, 242247, 24158, 96065, 85544, 73641, 111236, 78346, 27294, 1407, 27686, 121914,
    53928, 94126, 7621, 106333, 71150, 48089, 119267, 24473, 149351, 133809, 48433, 199949, 71176,
    24572, 73557, 94658, 28317, 78467, 135634, 134758, 19896, 77313, 9967, 199025, 127214, 106389,
    86051, 71986, 28495, 114298, 180600, 3485, 10421, 128544, 58241, 114657, 29914, 69956, 12726,
    11724, 12796, 31974, 122596, 107088, 169018, 4712, 269447, 162504, 14389, 111155, 288770,
    126914]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 27166, 53768, 23861, 78310, 42357, 31143, 105813, 27172, 105843, 29617, 216, 105897,
    190402, 71525, 7550, 68921, 205223, 7363, 47431, 47378, 189707, 192589, 181479, 68874, 53928,
    105866, 205934, 107648, 24113, 7959, 42447, 7754, 68972, 31159, 128010, 18870, 106008, 100687,
    24949, 71752, 108138, 144920, 108205, 94126, 31348, 19761, 132570, 54775, 74439, 75010, 407,
    19680, 34101, 24473, 69601, 48064, 69267, 69286, 72092, 48248, 149191, 96100, 8862, 107775,
    77104, 7847, 214273, 19184, 119267, 106047, 108165, 68985, 42861, 69622, 34408, 211895,
    176158, 8125, 1024, 110853, 47039, 113688, 37017, 112091, 129011, 58216, 109555, 106333,
    109125, 164813, 70808, 8964, 48362, 19288, 132806, 132581, 227061, 83960, 183297, 96182, 2126,
    1658, 25137, 106239, 106391, 106262, 79930, 84053, 28751, 161847, 109542, 13058, 108364,
    122689, 112114, 58241, 110997, 3758, 192861, 24896, 70946, 94508, 107078, 136761, 64223,
    198871, 19396, 160882, 135386, 131852, 135634, 180437, 131648, 211405, 19896, 258098, 55197,
    218866, 36676, 101175, 27809, 164864, 142419, 156400, 198251, 195816, 150441, 87656, 25278,
    154616, 112073, 197627, 119990, 106819, 107881, 211425, 172758, 2500, 109718, 50767, 165480,
    151509, 112278, 120058, 101739, 161710, 229525, 21831, 190853, 24831, 228599, 110064, 11451,
    101885, 110195, 156899, 107088, 132048, 218992, 32008, 226559, 99291, 223709, 223713, 254716,
    77921, 123071, 290483, 262832, 152729, 146534, 78615, 178219, 111155, 112426, 146741, 107194,
    150601, 112448, 170974, 270340, 149971, 112483, 130536, 158319, 121767, 126914, 226290,
    208434, 182146, 239499, 271732, 108028, 31101, 110739, 35118, 262470, 46382, 148650, 163275,
    74831, 23484, 159690, 144022, 267778]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [47249, 56, 18516, 35449, 88754, 200059, 68832, 43140, 107674, 8463, 85179, 222388, 112844,
    198439, 19503, 29782, 142325, 155460, 63903, 47910, 182418, 25061, 176286, 27513, 64828,
    113168, 127210, 87636, 106444, 21528, 20897, 129308, 1964, 24609, 73559, 24303, 200347,
    176961, 183629, 48901, 199025, 113232, 219476, 50140, 122343, 129433, 108687, 44327, 229980,
    123190, 232839, 107951, 157971, 283302, 51328, 197830, 159161, 87954, 236827, 248914]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [56, 78707, 47333, 107691, 18516, 88754, 35449, 106060, 76494, 68832, 200059, 107674, 43910,
    131349, 46483, 64330, 85179, 111911, 112844, 198439, 8683, 53812, 19046, 131510, 7349, 63903,
    31384, 131443, 78916, 106344, 24303, 54435, 54625, 64828, 144121, 127210, 164251, 11974,
    20957, 108387, 47910, 1964, 182418, 73557, 48211, 29782, 75035, 41656, 113168, 48901, 206616,
    9836, 219476, 155629, 89852, 28180, 50140, 56516, 283424, 112400, 107951, 157971, 111743,
    283302, 51328, 159161, 17075, 113455, 270915, 149052]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [23896, 73540, 106060, 281, 200059, 63903, 85511, 46483, 30303, 43140, 64477, 131349, 200158,
    29782, 53812, 27686, 8449, 21219, 187476, 85179, 112844, 19503, 19046, 78916, 111648, 34070,
    176286, 64828, 19358, 169214, 127214, 164251, 155460, 106444, 11974, 96873, 129308, 108387,
    18748, 31384, 1964, 1226, 99736, 25061, 20293, 166360, 2089, 2169, 9967, 206616, 216190,
    184107, 50021, 200833, 80539, 122343, 108346, 30501, 20957, 37378, 24866, 131738, 44327,
    123190, 239888, 112400, 272442, 288029, 239162, 113039, 186777, 113119, 35100, 261869, 274024,
    179764, 149052]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [23896, 47249, 35449, 18748, 281, 200158, 134951, 19046, 30303, 107674, 8449, 43140, 85179,
    19503, 27686, 21219, 187476, 27513, 155460, 199949, 7349, 71716, 127214, 106444, 96873, 20897,
    129308, 189870, 25061, 94658, 64535, 20293, 200347, 32963, 9862, 166360, 133813, 77313, 9967,
    33016, 110959, 21528, 145818, 200833, 80539, 122343, 30501, 20957, 2848, 37378, 108687, 44327,
    80268, 90957, 229980, 123190, 232839, 107951, 197832, 287012, 282597, 239162, 113039, 186777,
    230772, 248914]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 27166, 78310, 23896, 7290, 47249, 31143, 105813, 27172, 105843, 105887, 29617, 214, 127067,
    18748, 7550, 105897, 73540, 281, 180226, 41208, 205223, 18870, 204498, 35872, 160, 192589,
    53928, 105866, 68874, 19046, 106060, 24113, 134951, 205934, 42447, 7349, 94126, 68972, 166302,
    200158, 76189, 108205, 19680, 54706, 100635, 29782, 169214, 100687, 96100, 30303, 31348,
    19761, 24473, 54775, 19503, 75010, 34412, 27686, 77104, 64535, 19184, 106047, 25061, 214273,
    34101, 176158, 109125, 8449, 34070, 21219, 132806, 7849, 149191, 160882, 113688, 41656,
    189214, 169634, 174923, 106444, 108622, 24831, 109554, 111023, 927, 164813, 73557, 94658,
    198871, 20293, 119267, 132581, 135386, 83960, 166360, 2089, 96182, 9967, 10767, 106239,
    218866, 127214, 106389, 142419, 155460, 106736, 206756, 110959, 48816, 280909, 79930, 151989,
    163908, 3485, 127924, 96873, 58216, 58241, 107002, 3758, 24896, 44327, 107078, 35747, 57646,
    64223, 48118, 189870, 106333, 8125, 9862, 25103, 9894, 113912, 135673, 3019, 19896, 133813,
    2169, 9941, 77313, 258098, 28361, 36676, 109948, 21497, 106757, 145626, 12085, 50100, 95077,
    154771, 168589, 165480, 37729, 180600, 177090, 112278, 120058, 101739, 175890, 200833, 44623,
    80539, 28751, 94916, 106937, 112124, 37378, 110997, 119197, 101885, 129308, 110195, 28925,
    136761, 107088, 58548, 99270, 12870, 99291, 261242, 269143, 90857, 262430, 204817, 262832,
    123190, 239888, 129907, 152733, 130018, 107140, 115850, 112448, 149971, 22870, 197832, 112483,
    130536, 107237, 158319, 239162, 126914, 119090, 182146, 110739, 35104, 213991, 159362, 287096,
    46453, 74831, 230772, 23484, 151017, 107488, 261869, 110830, 274024, 159690, 181181, 144022,
    267778]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [7330, 42363, 68921, 23861, 53768, 53812, 74407, 47378, 24154, 24949, 144920, 31159, 7621,
    107648, 190402, 69267, 107706, 7959, 71752, 107775, 69286, 242247, 27569, 27513, 107845,
    20897, 34701, 211895, 19555, 8964, 71716, 7754, 200347, 41467, 198251, 10851, 25278, 79854,
    112091, 107881, 190853, 20887, 228599, 2848, 108687, 70946, 132048, 226559, 122849, 227234,
    90957, 207384, 81303, 14389, 107951, 121767, 108028, 125227, 125449]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [42363, 53768, 68921, 47431, 18482, 23861, 71525, 204535, 144920, 85511, 53812, 47378, 46483,
    31159, 45620, 85179, 190402, 69267, 71752, 64477, 183901, 19358, 108211, 108165, 131349,
    108138, 8862, 176961, 108227, 164251, 112091, 11397, 128551, 108387, 107775, 31388, 24949,
    69622, 211895, 78916, 24226, 1241, 69286, 1024, 70808, 8060, 131852, 142509, 206616, 198251,
    25278, 190853, 228599, 192861, 70944, 101912, 132048, 111155, 112400, 150601, 121767, 188675,
    239499, 35100]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [7330, 68921, 63, 18482, 47431, 23861, 111630, 18839, 45620, 204535, 7621, 144920, 31159,
    144889, 71752, 190171, 7979, 24154, 85179, 87389, 74407, 1241, 128688, 31388, 1113, 32862,
    242247, 8060, 27569, 108138, 108211, 107845, 89902, 11397, 128551, 108387, 53812, 107775,
    211895, 24226, 19555, 69286, 71716, 107727, 109596, 128784, 136396, 206616, 95006, 198251,
    20636, 10851, 25278, 79854, 58093, 20887, 34701, 70944, 132048, 122849, 81303, 14389, 172356,
    250831, 125227, 35100]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [7330, 63, 53768, 27294, 111630, 18839, 45620, 7621, 180286, 204535, 190171, 53812, 24158,
    203806, 107771, 107706, 27569, 87389, 74407, 32862, 242247, 8060, 27513, 89024, 198251, 20115,
    107845, 79854, 71176, 89902, 10389, 128551, 20897, 26229, 19555, 100109, 1407, 71716, 200347,
    107727, 254370, 9908, 28377, 200599, 95006, 20636, 10851, 12099, 129028, 11397, 20887, 2848,
    34701, 12726, 11724, 12796, 132048, 122849, 169021, 191145, 207384, 14389, 155858, 172356,
    250831, 117497, 125227, 35100, 125449]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 7330, 63, 53768, 78310, 7290, 43517, 47249, 111630, 27172, 31139, 29631, 204498, 68888,
    24505, 23989, 84628, 281, 18748, 73540, 7550, 74407, 100445, 7584, 192589, 24158, 18870,
    29667, 53831, 27294, 30303, 24117, 205223, 7349, 7621, 160, 94126, 7754, 78775, 73768, 190171,
    78887, 203806, 34412, 54706, 74439, 19680, 615, 27569, 27513, 166310, 134951, 242247, 19503,
    75010, 34070, 71716, 200347, 133809, 53963, 107706, 25061, 8449, 1407, 21219, 20293, 113678,
    8342, 242708, 24473, 106047, 254370, 200599, 155460, 189214, 20115, 106444, 71176, 95077,
    129308, 27686, 106333, 244710, 135386, 166360, 2089, 19896, 34437, 77313, 159904, 3120,
    127214, 56008, 9492, 165430, 169634, 9836, 10894, 110959, 79854, 21528, 114298, 163841,
    203832, 11130, 154771, 180600, 3485, 94916, 96873, 20887, 24831, 20897, 248939, 58216, 37376,
    107002, 3758, 11724, 44327, 31974, 122596, 107088, 35747, 76625, 12870, 7663, 19559, 100109,
    94658, 3019, 212536, 9967, 28377, 205252, 36676, 106389, 21497, 222177, 33016, 10851, 79930,
    233629, 108595, 205803, 50100, 25290, 12099, 84053, 21676, 112278, 28751, 10421, 112114, 2848,
    58241, 34701, 110997, 108687, 28788, 29914, 46670, 194092, 12726, 107024, 114732, 66146,
    12796, 31815, 128663, 58548, 248110, 277837, 269143, 285751, 227234, 262431, 90957, 250365,
    207384, 157481, 204817, 160982, 115609, 14389, 14440, 109266, 107951, 103608, 126914, 6096,
    264024, 117497, 280129, 87954, 108896, 46453, 230772, 23484, 125449, 110830, 252009, 98407,
    226928, 53741]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [42363, 71494, 109097, 64204, 180286, 24949, 190391, 7861, 8149, 8762, 107775, 96065, 85544,
    48089, 28317, 31348, 150385, 34031, 180427, 73557, 8213, 149191, 96182, 48433, 34211, 280909,
    25278, 88594, 58093, 11403, 128544, 7452, 68874, 21203, 34101, 9941, 85883, 58593, 84039,
    150782, 34357, 30976, 69956, 10570, 241019, 4712, 173711, 261409, 218609, 208039, 108028,
    35100, 279267, 29521, 159362]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [42363, 23861, 105843, 214, 47378, 24949, 105897, 96100, 150385, 19761, 113688, 107775, 77104,
    144920, 169214, 54775, 109125, 31348, 100687, 96182, 198251, 151989, 84039, 10389, 109554,
    111023, 57646, 1291, 24646, 73557, 64535, 132806, 149191, 34101, 41656, 25103, 9941, 142419,
    25278, 163908, 44623, 136761, 99270, 128195, 181764, 90857, 4712, 173711, 208039, 158319,
    239162, 108028, 279267, 262470, 159362, 63149, 74831, 159690]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [109097, 214, 105887, 105897, 200158, 87389, 190391, 180286, 18839, 32862, 8060, 8149, 54909,
    96100, 107771, 26229, 19761, 113688, 54775, 174923, 64535, 31348, 8288, 96182, 9908, 9941,
    280909, 84039, 127924, 10389, 11397, 111023, 7452, 68874, 77104, 24646, 180427, 73557, 106359,
    8213, 132806, 149191, 151694, 8550, 41656, 48883, 106736, 20636, 48816, 65289, 151989, 163908,
    89902, 177090, 150782, 58093, 109554, 84868, 99270, 169021, 191145, 90857, 162264, 137126,
    115408, 129907, 157919, 22870, 158319, 6060, 250831, 35100, 35104, 29521, 159362, 151017]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [23910, 109097, 43584, 42379, 43668, 24949, 121842, 87389, 180286, 88740, 7679, 190391, 18839,
    32862, 8060, 8149, 46825, 8762, 54909, 107775, 85544, 150385, 19761, 27664, 8838, 96065,
    34031, 73557, 8213, 113688, 211335, 109018, 64702, 8288, 184034, 34211, 10230, 101557, 25278,
    88594, 11403, 111023, 11818, 7452, 21203, 1291, 180427, 106359, 64948, 54605, 19209, 151694,
    96182, 122025, 48883, 85883, 9238, 58593, 89902, 50168, 150782, 58093, 34357, 34729, 10570,
    99270, 199303, 90857, 162264, 137126, 129907, 22870, 108028, 35100, 279267, 29521]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [78306, 31128, 27167, 35373, 43517, 53768, 31139, 46789, 71494, 281, 96065, 85544, 30313, 29667,
    142126, 30821, 53831, 134951, 64204, 70658, 107775, 7452, 41260, 41225, 43668, 24139, 30367,
    24949, 88740, 35434, 18839, 45443, 176210, 142347, 53963, 63980, 24117, 106519, 100925, 1975,
    109125, 113705, 26363, 100809, 24039, 26344, 94658, 83786, 215723, 188231, 113580, 92455,
    113558, 7754, 111236, 111948, 24661, 242247, 73641, 128016, 188948, 109005, 128521, 193602,
    199266, 111225, 27562, 150385, 100635, 135112, 8149, 31500, 70827, 18965, 222407, 225917,
    70808, 8342, 206366, 64654, 8449, 199809, 34101, 1291, 24646, 25061, 8762, 8381, 211873,
    31206, 28093, 113657, 35609, 35498, 74439, 42843, 48089, 54612, 113612, 65030, 64849, 8447,
    64935, 229713, 27513, 19242, 194369, 33956, 36344, 34012, 206436, 79053, 24572, 235443,
    114579, 113939, 254225, 114006, 113808, 114042, 119729, 48649, 114217, 25215, 34211, 155460,
    108180, 10894, 20115, 244095, 114565, 113907, 210605, 260804, 71014, 27915, 101150, 74053,
    55956, 127214, 169752, 79739, 71044, 77488, 24762, 24773, 20531, 161988, 69750, 113747,
    223147, 2435, 101397, 27980, 9699, 113788, 28170, 113861, 101624, 274634, 19559, 44024, 78467,
    45547, 20334, 190468, 55376, 65508, 9056, 200658, 2285, 27932, 101979, 37655, 95006, 222177,
    34320, 55815, 11925, 110959, 86199, 88187, 114307, 77390, 96329, 206887, 272621, 80145,
    106920, 37289, 26827, 20887, 11451, 34703, 70137, 169927, 31796, 22078, 80685, 72803, 78552,
    223121, 114128, 114160, 65477, 55255, 150764, 74729, 101241, 58593, 107870, 220504, 75191,
    71200, 114332, 108633, 95077, 128155, 57935, 102179, 33312, 197662, 114604, 114412, 44523,
    25337, 90070, 126008, 58650, 45510, 161719, 114799, 114812, 114828, 10415, 96873, 94445,
    30500, 114655, 149697, 183419, 12506, 127283, 122392, 34246, 96981, 114537, 229262, 96626,
    211944, 114558, 73826, 20182, 21101, 110890, 144542, 13101, 46987, 28287, 44327, 120141,
    190872, 140930, 31972, 67177, 58541, 35737, 75062, 58831, 107104, 11854, 182459, 69358, 28377,
    200552, 114192, 11917, 109955, 65758, 88594, 233629, 28495, 216146, 25290, 102064, 11162,
    252845, 114396, 93006, 164391, 152088, 114426, 3569, 122691, 126500, 24859, 189892, 3707,
    30522, 114659, 28788, 69956, 11522, 43273, 206834, 247735, 154696, 22051, 85195, 107024,
    110220, 2974, 11832, 20526, 109212, 28196, 152315, 87201, 170004, 248939, 114847, 31768,
    144187, 37557, 114885, 115033, 273155, 115061, 134050, 134637, 181805, 115114, 67293, 115126,
    115145, 195947, 115167, 38083, 122891, 70188, 90651, 4340, 242333, 129663, 115228, 115260,
    151170, 115276, 115283, 290657, 115321, 90771, 115331, 235752, 115349, 150539, 242884, 255832,
    269141, 151209, 140948, 160936, 285751, 123008, 235859, 257468, 262431, 219794, 115366,
    115376, 274237, 204817, 115434, 123212, 157567, 115472, 251340, 266818, 45021, 123268, 59550,
    173711, 97624, 123304, 201692, 175422, 269571, 73017, 162504, 115523, 115571, 142285, 115609,
    115641, 78041, 293690, 191399, 277404, 279947, 218609, 279963, 81460, 115669, 115694, 113005,
    249227, 115749, 115769, 256609, 123759, 238067, 167045, 115866, 115904, 249281, 255681, 51373,
    272881, 230104, 236127, 22814, 260437, 210288, 51615, 215313, 183500, 116086, 103555, 116111,
    141221, 257636, 116213, 111492, 103593, 116239, 116269, 103608, 196554, 287225, 137970, 81879,
    249447, 39399, 111818, 282624, 116384, 103724, 278418, 116431, 256712]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [116469, 113039, 153484, 116540, 76933, 138152, 147255, 175279, 153598, 191833, 168309, 284616,
    273320, 116677, 147582, 287915, 280017, 116838, 116852, 231115, 39793, 179006, 116896, 116912,
    130928, 258311, 124644, 32399, 6670, 134722, 116972, 165853, 167343, 280078, 104566, 179108,
    108835, 265047, 253300, 121665, 62079, 217713, 250040, 62089, 230450, 16577, 6917, 219723,
    110550, 104943, 273474, 209051, 265576, 131216, 228119, 230536, 211181, 284182, 40383, 117321,
    117359, 229159, 117423, 192178, 274557, 16972, 186759, 117456, 117472, 257954, 117497, 29429,
    117536, 154008, 272532, 117587, 32538, 203095, 186878, 248697, 261781, 30193, 179485, 255633,
    86962, 17278, 236638, 182792, 266701, 263626, 275442, 228257, 245954, 236689, 98194, 91810,
    117750, 45373, 144814, 63217, 53482, 230778, 182804, 239758, 110826, 117935, 280206, 228446,
    253709, 273527, 203447, 94591, 280216, 118124, 99694, 244700, 235069, 95863, 92339, 248918,
    139677, 29606, 275001]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [13, 210827, 23951, 203629, 63820, 70611, 63831, 30245, 7290, 42363, 69545, 23910, 212318,
    47268, 118297, 47356, 100462, 18853, 35952, 47011, 27326, 74839, 64001, 73551, 7629, 30347,
    7637, 397, 113475, 118310, 64231, 93810, 119850, 105959, 139992, 88310, 54032, 54352, 149246,
    119897, 100475, 161297, 109107, 43648, 24233, 222106, 74934, 166297, 200226, 8021, 180507,
    8082, 181479, 26432, 27686, 21203, 71904, 19288, 211335, 194781, 8796, 70677, 77069, 74762,
    194823, 182984, 205390, 29686, 71150, 47975, 20283, 113678, 1410, 121914, 175445, 54625,
    64803, 19456, 73782, 27337, 68954, 34142, 88372, 28317, 35579, 139933, 261012, 89042, 36884,
    194884, 56074, 56153, 235634, 126074, 93859, 140910, 109884, 106530, 77036, 100997, 100726,
    74163, 223394, 20304, 69689, 168544, 76855, 122025, 20420, 10749, 65200, 55584, 108548, 21414,
    200738, 50168, 110024, 65914, 120970, 12218, 88482, 120982, 129377, 28755, 25597, 21065,
    132713, 67151, 28922, 99738, 8125, 100109, 48248, 189165, 36584, 76291, 9360, 79650, 94763,
    9428, 48433, 118524, 218866, 172686, 119980, 10823, 101510, 49470, 240093, 120010, 127253,
    120909, 100138, 127604, 28688, 211044, 57132, 108687, 66865, 57292, 57359, 20977, 21050,
    121583, 199618, 156740, 216796, 113343, 25657, 292547, 246317, 72904, 251253, 286963, 90888,
    227291, 283458, 75562, 59504, 228675, 283444, 288941, 176096, 251372, 244884, 123475, 130041,
    30698, 119500, 119687, 194119, 38924, 244951, 196483, 123808, 233051, 126516, 289342, 137947,
    251512, 279508, 138045, 261558, 61395, 275245, 126256, 52100, 113068, 259278, 225573, 234443,
    158690, 191888, 242940, 108815, 214686, 126969, 32287, 219224, 233192, 40268, 40304, 193926]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [42337, 64016, 123, 139714, 68825, 71522, 120492, 78784, 68832, 30405, 33169, 7498, 407, 169395,
    150225, 7880, 30794, 120553, 18728, 32915, 71674, 26387, 55290, 56136, 85601, 85143, 171870,
    64840, 169537, 192782, 65192, 37644, 35688, 98845, 57456, 101907, 4295, 142308, 19511, 128002,
    188258, 134530, 131650, 3020, 96249, 122527, 31894, 122268, 72485, 20730, 120531, 30491,
    37418, 120661, 169890, 12646, 94964, 13087, 77753, 102629, 164678, 134295, 215233, 81677,
    272867, 78648, 194589, 15873, 116703, 39756, 178976, 234567, 120777, 174407, 276322]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [47249, 29631, 18352, 64016, 139714, 120492, 30303, 35978, 68825, 35393, 7436, 78784, 78692,
    193268, 407, 74707, 161280, 7880, 26391, 126688, 54985, 274491, 120803, 29740, 71674, 69114,
    71850, 30405, 120563, 106142, 169537, 192782, 55290, 209853, 98845, 102947, 19511, 8964,
    100981, 215742, 128002, 131648, 55140, 56136, 210687, 119416, 101871, 200882, 25521, 77753,
    101907, 90410, 102629, 214539, 81677, 103401, 276507, 263485, 178976, 232352, 174407, 276322]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [47249, 7312, 29631, 18352, 68806, 71522, 7584, 30303, 35393, 35978, 7436, 7498, 118428, 214257,
    19250, 78692, 190402, 109480, 118281, 1320, 100618, 71675, 176573, 26391, 27414, 42418,
    257361, 211344, 10725, 235592, 49703, 102947, 101907, 90410, 64260, 188258, 118367, 134530,
    131650, 169537, 106389, 11039, 12134, 125985, 122264, 24831, 25521, 13087, 11705, 184870,
    266773, 119472, 244054, 214539, 60500, 281733, 221098, 103435, 263485, 229405, 234567, 239437,
    167463, 138962]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [7312, 7306, 107634, 162, 68825, 101, 35393, 120492, 78784, 30303, 69070, 7436, 35978, 150225,
    7498, 30794, 169395, 19250, 118281, 109480, 120553, 1320, 32915, 8239, 18728, 47955, 71674,
    7880, 176573, 26391, 12838, 33169, 26199, 19511, 92495, 211344, 169537, 10176, 167975, 200909,
    101907, 90410, 177384, 85601, 18715, 64260, 188258, 118367, 134530, 131650, 128945, 106389,
    9507, 2385, 9191, 96249, 31894, 120531, 37418, 120661, 57456, 102947, 11705, 184870, 184980,
    283255, 119472, 134297, 215233, 221098, 103435, 246830, 263485, 103857, 234567, 232352,
    239437]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [76157, 15, 203629, 70611, 35383, 210827, 29631, 7312, 69545, 78346, 47249, 42363, 190402,
    43198, 47011, 35978, 205934, 85783, 64001, 161280, 118297, 30303, 113535, 118326, 100458,
    222106, 93810, 118310, 19513, 71150, 119850, 54465, 69114, 194781, 75005, 26563, 19250,
    200059, 77059, 19723, 100726, 29740, 85581, 8125, 48257, 128722, 121914, 54552, 261012,
    257361, 24397, 100887, 189165, 20304, 48433, 199025, 70725, 135307, 109884, 77036, 47975,
    1040, 100997, 215742, 142450, 211826, 89042, 3019, 76855, 10765, 205252, 184242, 11425, 92784,
    119196, 126074, 21065, 102947, 102608, 34412, 183751, 100691, 85226, 65098, 45927, 149268,
    122025, 9411, 20420, 19946, 69471, 102053, 34518, 84053, 12953, 152062, 251118, 120970,
    210687, 120982, 28702, 101712, 57037, 129377, 41518, 128544, 102405, 72683, 134270, 101871,
    57292, 57359, 247944, 21054, 25597, 219076, 129308, 80268, 90410, 11792, 101929, 289790,
    157481, 250405, 26978, 222604, 207635, 271825, 286223, 130041, 14444, 30698, 107951, 60500,
    283594, 244951, 292006, 263485, 127128, 234296, 61395, 87935, 82065, 229405, 264552]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [63831, 23910, 63820, 47268, 35952, 7290, 7363, 30347, 43611, 212318, 100475, 27326, 128002,
    73551, 139992, 120492, 78784, 33191, 85601, 7637, 407, 7959, 74934, 149246, 105959, 166297,
    27715, 64803, 70677, 43648, 21203, 175445, 211335, 171870, 10749, 120831, 120563, 27686,
    71904, 8021, 20283, 100981, 113678, 1410, 139933, 78390, 77174, 36584, 192782, 106368, 218866,
    65200, 55290, 122138, 65914, 119416, 26950, 199618, 67151, 113343, 102629, 292547, 246313,
    72896, 288941, 238899, 59980, 185451]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [18351, 23861, 35449, 7363, 134859, 47268, 128002, 214257, 100502, 73551, 7959, 100618, 41288,
    33191, 64803, 10725, 407, 64138, 149246, 42805, 73589, 78448, 198439, 165247, 10749, 35484,
    377, 211895, 48248, 88914, 64455, 8964, 110853, 20287, 27715, 255499, 77174, 192782, 106368,
    118520, 75299, 218866, 193697, 110064, 136098, 112114, 106961, 199618, 192861, 78533, 102629,
    191238, 146281, 278126, 286801, 244054, 238899, 59980, 237334, 158261, 194543, 178723, 67833]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [18351, 35449, 23910, 204498, 134859, 35952, 7584, 18748, 43584, 139937, 214257, 46769, 33191,
    100618, 100502, 190171, 100761, 41288, 27686, 21203, 8021, 77313, 10725, 73589, 246110,
    211335, 100748, 24473, 77174, 173140, 24831, 199618, 12870, 7484, 35484, 64138, 7621, 106333,
    100109, 34140, 8964, 100981, 27715, 139933, 206536, 80290, 212536, 10058, 190733, 106389,
    9488, 71176, 102104, 11130, 102175, 118582, 10421, 11403, 46670, 25548, 13073, 102629, 191238,
    207363, 266773, 248187, 176096, 199110, 244054, 5015, 71351, 109266, 208039]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [23951, 23910, 204498, 100475, 35952, 7290, 47268, 18748, 7584, 43584, 118281, 214257, 7349,
    1320, 149246, 105959, 100618, 7484, 7637, 26432, 27686, 118428, 64948, 190171, 64803, 21203,
    24233, 100981, 161297, 252820, 119916, 10725, 64231, 180427, 48286, 73589, 113678, 1410,
    246110, 78448, 27715, 24473, 77174, 9492, 24831, 46670, 70677, 7629, 100109, 34140, 71904,
    34070, 8021, 20287, 183783, 175445, 211335, 139933, 198439, 77018, 10630, 2089, 27785, 218866,
    190733, 106389, 172686, 65200, 71176, 200742, 28755, 199618, 13087, 67151, 113343, 292547,
    207363, 266773, 119472, 176096, 244054, 273757, 237334, 109266, 123808, 194543, 251512,
    275245]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [76157, 63, 7312, 35383, 7290, 87335, 23910, 29631, 112, 47249, 7349, 43198, 7584, 180286,
    18748, 35978, 160, 35952, 100419, 27262, 192589, 64001, 24165, 29638, 7510, 100502, 43584,
    18537, 47019, 106008, 100458, 204498, 30303, 118281, 7484, 7621, 78859, 7637, 85783, 118297,
    190391, 507, 118326, 151645, 8060, 36088, 214257, 100618, 251093, 163714, 180427, 8021, 21229,
    27607, 75005, 118399, 24233, 1324, 8213, 190171, 78887, 19416, 54706, 69114, 194781, 27664,
    19250, 75010, 8288, 34031, 77059, 27686, 21203, 34070, 47975, 189165, 257361, 35529, 34412,
    44101, 47956, 19723, 20287, 246110, 161335, 184034, 144173, 34437, 166203, 106444, 107706,
    100109, 34140, 128722, 118428, 1407, 64948, 27569, 225980, 8614, 252820, 211335, 24473, 77018,
    192622, 8550, 85226, 77174, 66363, 10725, 190733, 106389, 46054, 122610, 71176, 28563, 12134,
    152062, 211044, 71150, 8886, 139933, 200347, 20304, 212536, 122025, 172686, 101557, 21497,
    79316, 10303, 9836, 102005, 79854, 79934, 110024, 11130, 233645, 12938, 119179, 58093, 10421,
    11403, 24831, 21065, 13087, 12726, 122596, 35747, 101929, 106333, 24397, 100699, 100981,
    113678, 27715, 19503, 8694, 223394, 10630, 36584, 2089, 79660, 9411, 206660, 101114, 77313,
    48433, 205252, 10058, 19946, 9492, 9238, 33016, 189124, 122139, 102757, 50100, 84053, 50168,
    114066, 120909, 106861, 122264, 4028, 102204, 12262, 118582, 150782, 72683, 34357, 25411,
    11512, 110140, 231566, 21054, 22044, 102947, 11705, 11724, 10570, 78533, 102616, 12860, 11818,
    248110, 199303, 268208, 133883, 218449, 97201, 157203, 272706, 191211, 251253, 13702, 4712,
    207384, 285778, 157481, 266773, 13887, 176096, 207635, 14207, 14444, 109266, 157953, 107951,
    118675, 130272, 60559, 118719, 243597, 15059, 194543, 229405, 193051, 264024, 225066, 125194,
    234753, 35100, 167634, 267880, 182743, 279267, 17052, 87954, 17071, 17103, 225771, 192394,
    174561, 125449, 119034, 274133, 119040, 30228, 17814, 241975, 143896, 87115, 18095, 53741]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [15, 23951, 70611, 210827, 42363, 47268, 105959, 68850, 26432, 8125, 119850, 131367, 7498,
    200059, 19288, 71522, 397, 64231, 93810, 48257, 48286, 28317, 166297, 28074, 134530, 9507,
    199618, 27414, 175445, 100726, 198439, 54552, 261012, 20420, 128795, 10765, 184242, 10102,
    120970, 88482, 101712, 28755, 128544, 156740, 67151, 248187, 30698, 237334, 251512]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [15, 32, 203629, 18351, 111630, 74407, 281351, 42363, 7679, 139937, 8125, 119850, 54909, 18870,
    29740, 24202, 19513, 119267, 54552, 102104, 33191, 48257, 45467, 28317, 100997, 100726,
    133809, 101175, 102703, 102047, 163841, 128544, 29914, 177314, 102453, 12870, 282470]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [32, 7306, 18351, 203629, 7330, 35865, 18505, 84628, 73540, 68850, 111630, 27172, 101, 87389,
    42379, 7550, 74407, 18668, 18870, 19513, 164813, 20293, 54909, 8838, 33191, 18677, 7679,
    88914, 32862, 19209, 24447, 24267, 64702, 12870, 944, 109018, 25099, 25105, 165236, 21260,
    133813, 20455, 9761, 169634, 163841, 203832, 101712, 94916, 29914, 177314, 34729, 76625,
    108509, 137126, 225632, 23484, 209400, 188136, 17583, 205646]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [15, 23951, 101, 87389, 24019, 7306, 42379, 54228, 74407, 73540, 400, 68850, 47268, 7498,
    131367, 105959, 54909, 35484, 201, 29740, 8127, 48286, 24447, 26199, 88734, 78811, 24202,
    64231, 18677, 8963, 110862, 100761, 198439, 25099, 25105, 131650, 165236, 9360, 133809, 20455,
    89902, 12976, 137126, 30698, 38929, 195268, 226707, 251512]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [15, 210827, 23951, 7306, 18352, 7312, 47249, 30245, 7290, 101, 7349, 23910, 35393, 7584,
    180286, 47268, 68806, 204498, 118281, 118297, 106008, 113314, 26199, 182302, 7484, 24165,
    7637, 100475, 7498, 30303, 7436, 70677, 54228, 8060, 149246, 131367, 7811, 105959, 64231,
    183783, 54032, 83740, 24233, 214257, 7629, 190171, 71908, 64948, 1410, 166297, 30416, 19250,
    1320, 36432, 189165, 71675, 64260, 8640, 27337, 109884, 106530, 47975, 28074, 75086, 194823,
    26391, 30438, 74839, 29686, 21203, 8021, 8614, 64803, 131525, 261012, 144173, 56545, 20383,
    66363, 194884, 9507, 27414, 27686, 48286, 20287, 42418, 121914, 252820, 165259, 54459, 24473,
    8518, 118367, 211344, 169537, 122025, 10725, 36553, 55584, 25161, 10102, 88482, 12671, 93205,
    177384, 12838, 34140, 135307, 111325, 88368, 100997, 175445, 20304, 134530, 161952, 184034,
    20420, 10749, 27785, 106389, 172686, 9492, 109522, 10166, 235634, 200738, 198886, 110024,
    251118, 120970, 125985, 122264, 120058, 49703, 58093, 37418, 72683, 25411, 126074, 199618,
    216796, 10570, 90410, 13146, 101929, 8125, 180427, 183751, 113678, 211335, 176573, 139933,
    24447, 19587, 10630, 131650, 9360, 79660, 94763, 9584, 164857, 9191, 20716, 11039, 50168,
    120019, 12134, 11221, 28613, 13014, 3373, 122665, 235592, 3437, 28688, 12329, 12377, 24831,
    211044, 25521, 140354, 126720, 25548, 121736, 21050, 58423, 13087, 25626, 12726, 102947,
    11705, 267464, 22347, 119440, 277692, 170326, 235736, 272706, 261207, 184870, 227291, 207384,
    166783, 285778, 244860, 119472, 73882, 244054, 271839, 22577, 130041, 30698, 25791, 119500,
    119519, 194119, 281733, 51285, 123808, 260423, 103435, 246830, 130461, 289342, 15023, 194543,
    25926, 282619, 251451, 171950, 228958, 251512, 138045, 246897, 108815, 274903, 68041, 234567,
    216056, 40154, 127428, 167463, 110654, 148161, 138962, 265963, 52864]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [70611, 63831, 63820, 29631, 24019, 107634, 162, 69070, 265, 28317, 150225, 397, 18853, 26432,
    73551, 76268, 194781, 30347, 47011, 105867, 64001, 92495, 74163, 69689, 140375, 57456, 84116,
    101907, 113343, 28922, 18650, 142308, 29754, 32915, 19288, 180507, 36290, 171865, 19456,
    176541, 188258, 205390, 140482, 218866, 10176, 27962, 77365, 119423, 141134, 32287]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [76157, 63, 70611, 29631, 63831, 162, 190391, 85783, 18748, 35978, 43648, 26432, 42363, 150225,
    47011, 100458, 397, 28317, 92495, 194781, 257361, 93810, 118428, 102608, 64001, 48257, 119850,
    19288, 36088, 180507, 205252, 77365, 120531, 21065, 156740, 113343, 76627, 251253, 229405,
    275245]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [76157, 63, 29631, 112, 24019, 160, 69070, 18748, 74407, 265, 18650, 190391, 400, 201, 85783,
    68850, 7717, 34070, 251093, 7887, 54706, 171865, 257361, 47019, 8963, 47956, 36088, 161296,
    194781, 190733, 100981, 7776, 92495, 25105, 9894, 140482, 133809, 212536, 181684, 122139,
    89902, 119423, 10540, 133883, 119686, 38929, 130272, 195268]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [63, 29631, 24019, 63831, 107634, 162, 69070, 190391, 265, 400, 134897, 18650, 150225, 68850,
    18853, 85783, 26432, 105867, 69559, 8963, 76268, 30347, 85601, 29650, 29754, 36088, 161296,
    171865, 188258, 127594, 77365, 210685, 140375, 10540, 84116, 101907, 113343, 84706, 18719,
    64001, 180507, 7776, 36290, 92495, 211415, 128945, 140482, 36613, 190733, 25315, 119423,
    44278, 66093, 103044, 82386, 275313, 290057]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (5,3,3) (7,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (5,3,3) (5,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo5.R11.PosY
