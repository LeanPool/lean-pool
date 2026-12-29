/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R03Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R03.PosY
/-- Packed bitset 0 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask0 : Nat := sunMask% [
  "44ff44666e6f444c4effffff44fc44444dd46ffc44c54cf4444d45c44cc4454c44f4fc4c7f5d5dffffff77",
  "7f77f46cf4cccccc44ccf4c4fc44e66e66cc6cccffffffc4fe4fcf6d44c7fc4cd57dfde46c45d46c44d57d",
  "55ffffffdf7d75ffffffceececf6fef6c4fcc4f56ccfffffff666ee6g12/4ffcc4444dc446fdc6c55cf45f",
  "5dd5555cc4454cc444fccc7f7ff7ffffff6f7ce5f44cf4666ee6666ee6ffffff6f7e66444e4cffffff4cfe",
  "54447f4646ff44f5cef444ffc5444e44f54e444cdecc5f5f55g13/44ef466fee6464ec4755f55667f66444",
  "f4cfffffff5fff5ffffff66ffc4c54ff4cccfcdffffffd7ff4455df5d5f5f55ffffff4cff64ffcff4c4cfc",
  "4454fc4447e7c666f76456e5cffffff44fe5c446ff446fe54cf6ef6446e55ecfedcf56e56ffffffff7f55g",
  "13/4fef5446ff5f46ed4f54c5477ff775d5d5dffffff45fc54654d74cffedccf4df4efeeffcdccdecdfcdc",
  "4fdc5cg12/454cf4fd4cf6454cd4676ef6ffffff6fee664feeccffffff44fe444fcf4466fe44d5eef6c4ce",
  "4f4cce4c4dcf4444df4c7fdfdffffffff5df75f6eef6f6eeef46cff4eeeefef77ff7fc6cfcffffffc4fcf4",
  "d46df5cefefcc5fef4c6fcf5c46cf4c56cf4ffffffff7g16/47cf4ccfcfcf46cfcccccccfeeeeecfccecff",
  "ffffccfdcceeefeefefcdccdccfcdccccdccccceffccccdcdcccdfddddffffffceccecfffffffeeeeeg12/",
  "777f77dfddddffffffddfdddf55f555ffd57d55df5ddddddddddfdddfddd77ff7g13/555d75f5dff5g12/d",
  "54c54676f6e454c5cfffffff5fc46454d4f47fc45c54cf4454c47ffffff67fef645dc4c7f7f7fffffff4d4",
  "c64fffffff54cc445ffd44f4ff66e6ee64f4eceffffff44ffc6446ff646fec6c56ef6464ed7444ef6474ee",
  "6ffffff7f5fd7ffffff5f5ff7f45ff644fec644fecf464c44777f7f666eeeffffff5ffd55ffffffc6fc44c",
  "76cf4664c45ceccee47fcf446dc5c5f7d55ffffff465c6ff66cf4ffffff465dc4557df577fff7557dfdfff",
  "fff55fff5557df5ffffffd57df5fffffff57df5777ff755fdff5f7ff5ffffff777ff7f57df577fff755fdf",
  "74c6c6466fe6645ec4cffffffcffccc444d4446fc44c54cf4eeefeg13/44dc4cdf5df5ffffff454c64f44c",
  "f4444cc4ccccccdfff577eef775ccf5cfffffffcff555ccfdffeff56ddcff45fef555ddf745dcf74dedfdc",
  "5fdffdffffff5ccf7cfccff45cffd47ccff4575d5d77ff77g18/555d55ffffffd55df57f7ff7dddddf55dd",
  "7fffffffdf5d55ffffff5f5f75f77ff7777ff755fddf444c44777f7f4c4cfcffffff44fc44446df646fc4f",
  "c54cf4d55f55444c44ffffff44dc4c5f5dddffffffccccecf4ccf4444ccc446cc4cceffcefeffecceffcff",
  "ffffdcfffcddfffdcefffecdeffcecfffdcdfffefdfffcccfffcdffffdffffffcceffcfceffdccefffccef",
  "ff"]

/-- Packed bitset 1 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask1 : Nat := sunMask% [
  "44ff44666e6f444c4effffff44fc44444dd46ffc44c54cf4444d45444cc4454c44f4fc4c7f5d5dffffff77",
  "7f77f46cf4cccccc44ccf4c4fc44e66e66c46cccffffffc4fe4fcf6d44c7fc4cd57dfde46c45d46c44d57d",
  "55ffffffdf7d75ffffffceececf67ef6c4fcc4f56ccfffffff666ee6g12/4ffcc4444dc446fdc6c55cf45f",
  "5dd5555cc4454cc444fccc7f7ff7ffffff6f7ce5f44cf4666ee6666ee6ffffff6f7e66444e4cffffff44fe",
  "54447f4646ff44f54ef444ffc5444e44f54e4444decc5f5f55g13/44ef466fee6464ec4755f55667f66444",
  "f4cfffffff5fff5ffffff66ffc4c54ff4cccfcdffffff57ff4455df5d5f5f55ffffff44ff64ff4ff444cfc",
  "4454fc4447e7c666f76456e5cffffff44fe5c446ff446fe54cf6ef6446e55ecfedcf56e56ffffffff7f55g",
  "13/4fef5446ff5f46ed4f54c5477ff77555d5dffffff45fc54654d74cffedcc74df4efeeffcdccdecdfcdc",
  "4fdc5cg12/454cf4f54cf6454cd4676ef6ffffff6fee664feeccffffff44fe444fcf4466fe44d5eef644ce",
  "4f44ce4c45cf4444df4c7fdfdffffffff5df75f6eef6f6eeef46cff4eeeefef77ff7f46cfcffffffc4fcf4",
  "d46df5cefefcc5fef4c6fcf5c46cf4c56cf4ffffffff7g16/47cf4ccfcfcf46cfcccccccfeeeeecfccecff",
  "ffffccfdcceeefeefefcdccdccfcdccccdccccceffccccdcdcccdfddddffffffceccecfffffffeeeeeg12/",
  "777f77dfddddffffffddfdddf55f555ffd57d55df5ddddddddddfdddfddd77ff7g13/555d75f55ff5g12/5",
  "54c54676f6e454c5cfffffff5fc46454d4f47fc45c54cf4454c47ffffff67fef645dc4c7f7f7fffffff454",
  "c64fffffff54cc445ffd44f4ff6666ee64f4eceffffff44ffc6446ff646fec6c56ef6464ed7444ef6474ee",
  "6ffffff7f5fd7ffffff5f5ff7f45ff644fec644fecf464c44777f7f666eeeffffff57fd55ffffff46fc44c",
  "76cf4664c45ceccee47fcf446dc5c5f7d55ffffff465c6ff66cf4ffffff465dc4557df577fff7557dfdfff",
  "fff55fff5557df5ffffffd57df5fffffff57df5777ff755fdff5f7ff5ffffff777ff7f57df577fff755fdf",
  "7446c6466fe66456c4cffffffcffccc444d4446fc44c54cf4eeefeg13/44dc4c5f5df5ffffff454c64f44c",
  "f4444cc4cccccc5fff577eef775ccf5cfffffffcff555ccfdffeff56ddcff45fef555ddf745dcf74dedfdc",
  "5fdffdffffff5ccf7cfccff45cffd47ccff4575d5d77ff77g18/555d55ffffffd55df5777ff7dddddf555d",
  "7fffffff5f5d55ffffff5f5f75f77ff7777ff755fddf444c44777f7f444cfcffffff44fc44446df646fc4f",
  "c54cf4555f55444c44ffffff44dc4c5f5dddffffffccccecf44cf4444ccc446cc4cceffcefeffecceffcff",
  "ffffdcfffcddfffdcefffecdeffcecfffdcdfffefdfffcccfffcdffffdffffffcceffcfceffdccefffccef",
  "ff"]

/-- Packed bitset 2 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask2 : Nat := sunMask% [
  "ffffffffeeeffffffefffffff6feg12/dff7fff5fffffff64cc7ffddddffffffff5dddg19/ecccffeecg11",
  "/efffffeeeg14/6f7ff7fd7ffffffdfffffff66ee7fffdddffffffff7dg23/ccg34/cfff77ffffffdfffff",
  "ff7g15/cfefffefeg25/6fefffefefeg10/eeffffeg12/dfffffff7ffdff7fff7fffffff74fc4ffffddfff",
  "feeffdff5g19/6fffffeefceg10/efffffeeg19/7fffff7fff7g26/7g22/6efeg32/7ffffff7ffff7g101/",
  "77fffffffdg56/77g34/7fffdfffffff7fffff7g12/dffdg25/7g39/efffffffffeffffeg24/cfcfffdfcg",
  "33/efffffcg10/efeeffffeeg14/eg41/dg11/dg11/efeg39/7f7fffff5g15/dffdffffddg52/eefffefef",
  "ffffffffeg12/5ffffff5g15/efefffeeeg16/7g10/ecfffffdg10/eg34/7g10/77ffffffeg10/7fdg22/e",
  "dg23/eeg22/7ffffff7fffffffffeeefffffffffefefffff7g154/7g14/7ff7ffffffff77ffdg26/5dfdff",
  "fffff7g20/dg184/dddg27/dg19/efffffff7fffdffeffff7ffdg14/7cf4g12/eg14/dg10/6cfcfffffdg1",
  "09/"]

/-- Packed bitset 3 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask3 : Nat := sunMask% [
  "g27/eg12/dg15/cfcg39/cdcffefcg36/7ff7fd7g58/dcg34/eg11/dg29/eg27/7fffffefefeg11/eg17/d",
  "fffffff7ffdg14/74ff4g37/7fffffeffceg98/efeg32/7g11/7g101/7ffffffffdg56/77g174/dfdg45/d",
  "g13/eg130/7fffff7g15/dffdg59/eg15/eg12/5g28/eeeg91/77g43/dg65/eefffffffffefeg175/7ff7g",
  "50/7g20/dg214/dg39/7g17/7cf4g12/eg25/7cfcfffffdg109/"]

/-- Packed bitset 4 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask4 : Nat := sunMask% [
  "g40/dg33/dfddg20/dg25/eeg14/6f7ff7ff7g94/eg41/eg27/6fefffefefeg16/eg12/dfffffff7ffdg15",
  "/6ff7g14/dff5g19/6fffffeffcg17/eeg56/7g58/7g11/7g102/7fffffffdg57/7g222/dg13/effffeg12",
  "3/7f7fffff7g78/efffffefffffffffeg12/5g28/eeg28/eg63/77g17/7g24/eg24/eg23/7g16/eeefffff",
  "ffffefefffff7g154/7g14/7ff7g39/5dfdfffffff7g20/dg234/eg14/effff7g17/7ef6g12/eg34/dg109",
  "/"]

/-- Packed bitset 5 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask5 : Nat := sunMask% [
  "g25/6feeeffffdffffdf7f7fef6ffffffff4dc6fffffffefeccg13/77g11/cdcff6dff6g135/eeefffffff",
  "ffddffdg23/cfeccg26/efeffeffeeg10/eeg16/7ef6fffef7ff5ff5fffcffffffff4f4cfddfddfcdfccg3",
  "1/65fceffff77ffffeeg13/7g11/7fff7f7fff6g50/efeff7fff6f7g23/7g11/7g65/77ffff7fff7g22/7f",
  "f7ff7fffffdg20/dffffffffdg27/5fdff7fff7g111/efeg19/6fffef4g11/5g11/c7df4fdfdfdg37/4g12",
  "/eg38/eg19/ddfdg27/eg40/5ff5fffff7ff5fdg15/dfdfdg19/77g23/ef76ffeffeg15/e6effff6ffffd7",
  "7fffef4g21/efeg14/6eefffffffffedeffffff7ffffffffeeeg14/6ffeffffffff7fffffffefffffffffc",
  "4g43/dff4ffcffffe66g33/dd7fffcf4ffffffffddeefffdffffdedcg16/7g18/7fffff7g25/dg11/dfffd",
  "ffffffff7ff7fffffffdg18/7g16/dffffffff77g25/5ff5ff7ffd7f7fdf5g19/dfffdg13/7g17/ddfdg26",
  "/efffffeffffffff7g17/7ffffffffeg20/7g50/5g11/5fdf5g13/dfdg22/7g16/5g29/6fe7ff4g11/5fcf",
  "cffffffffcd4cfffffffcffcg27/cdcffcffdefefffeg37/dfffdg13/dfffdfcfffcg13/eg17/cffff"]

/-- Packed bitset 6 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask6 : Nat := sunMask% [
  "g25/7fefefffffffffdfffffef6ffffffff4dg11/efeg13/7g12/edfff7dg138/eeefffffffffddg59/eg1",
  "7/eeg16/7ef6fffeffffdffffffcffffffffcf4dfddfddfdffceg31/edfcefffff7ffffeg14/7g11/7fff7",
  "fffff6g50/efeffffffef7g23/7g11/7g65/77ffff7fff7g25/7g29/dg38/dff7g115/efeg25/4g23/efff",
  "ffdfdfdg37/4g51/eg20/dfdg27/eg49/7g24/dg158/efeg14/effeffffffff7fffffffefffffffffc6g43",
  "/dff4ffcfffff77g33/ddffffdf5g15/dffffdfdg17/7g75/7g10/dg35/dg137/efffffeffffffff7g17/7",
  "g29/7g50/5g13/dfdg13/dfdg39/5g32/7g38/dffdg145/"]

/-- Packed bitset 7 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask7 : Nat := sunMask% [
  "g27/efefffffffffdfffffefeffffffffcg12/efcg26/edfffffffeg135/eeefffffffffddffdg56/effef",
  "feeg11/eg16/7ef6fffef7ff5ff5fffcffffffffdf5dfddfddfddfccg31/65fceffff77fffffeg25/7fff7",
  "f7fff6g52/effffff6g25/7g11/7g65/77ffff7fff7g22/7ff7ff7g26/dg38/dff7fff7g133/7fffffdg11",
  "/5g17/dfdfdg37/5g51/eg20/dfdg27/eg49/7ff5fdg17/dfdg19/77g23/ef7fffeg18/e7fffff7fffff7f",
  "fffefdg21/eg16/6eg11/dg16/eeg15/effeffffffff7fffffffefffffffffc4g43/dff4ffcfffff77g34/",
  "d7fffff5g20/dfddg16/7g18/7g43/dfffdffffffff7g10/dg18/7g16/dg152/7g17/7g80/5g11/5fdfdg1",
  "3/dfdg39/5g29/6fe7ff6g13/cg10/cffdfffffffdffeg27/edcffffffffefffeg37/dfffdg13/dfffdfff",
  "ffcg13/eg17/cffff"]

/-- Packed bitset 8 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask8 : Nat := sunMask% [
  "g25/efefefffffffffdg16/cfcg10/edcg26/cdcffeg139/efefffffffffdg63/efffeg11/eg17/efefffe",
  "f7ffdff7fffdffffffffcfccffffddffffccg31/effceg37/7fffff7fff7g50/efeg32/7g11/7g101/7fff",
  "fffffdg57/5fdg172/dfdfffdfdg50/eg89/eg43/5fffff7g24/dg53/eg15/eg12/7ffffff5g21/efeg92/",
  "6g43/dg47/dffffff5ffffffffdg11/dfddg292/7g206/6g24/cd4g39/cdcfffffdg109/"]

/-- Packed bitset 9 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask9 : Nat := sunMask% [
  "eefffeg18/eefeeeecffdefffcfeg12/efcfcdfffffffdfcccg19/ceefcefcdcfececfce6fe66g18/e6fe6",
  "fcfff56d7fd5dg13/4fc45g24/efeefff6fef6c5fdc4f56cffffffffefeeg14/effeeeffffffeefdceg49/",
  "cfdfcffeffeeeeeeeg108/7fff7feffff6g24/66fff6g19/7fff777ff7g13/eeffffffeff7e7ffef676ff6",
  "77ff7ffffff7g13/7ffff5ffff757fff5g13/dffddg31/5fff5dd7ff5f57fd5f7fe7g19/e7fe7f65ff7fef",
  "fedg13/edccdffdfddf6fde5g20/dcefff54fdf676eg121/7g13/7fffffdfff7dffffdg13/7fff7d57ff5g",
  "25/57ff7ddfffdf57ffdeeffeefffefeg18/eefffeg33/eeeg12/eefeg12/eeg42/7fff7g14/dddfdfdfdd",
  "d77ff7g20/5dffdg13/7ee76efeg16/7fe6e67ffff4ffc45g24/77fe6eg14/6efffffffff54fc4ffffff6f",
  "eg21/efffef45ffff47ffcg13/456fff777g28/57fffcdffdf45fecg37/c6fec6g12/ceceef57fff5c7fef",
  "cg20/eefcffffff667ff4f7fff7g24/75fff7g24/777ff7d5fdg15/77ffff57df7ffffff55fff7g113/7ff",
  "eff7g18/dcffdffeff56g12/dddffd7fff77dfdfdcg19/ddff5ddffd6feeff6f7g29/5ffd7g56/7ff7ff7f",
  "f7d5fddfeefeeeg24/64g22/664c45fffffff5fcfcg12/eeeefff6eef6e74dcc646cc4fefffeeffffeg13/",
  "eg15/eg12/ddfffffdfffffffffcg12/eefffffffffdcdffffcdffff"]

/-- Packed bitset 10 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask10 : Nat := sunMask% [
  "g27/efefffffffffdg16/cfcg10/cdcg19/efffcffcdcffefcfeg25/6feffffff7ff7fd7g14/6fdc7g31/e",
  "fefefffdcdg14/eg18/efefffffffffdg51/efdfcfffffffefeeeg119/eg88/effffffff7g23/7g11/7g57",
  "/dg13/7g23/7ffffffff7fffffdg56/75fdg216/dg17/eg59/eg28/eg47/7g15/dffdg35/dg16/77g21/eg",
  "12/5g28/eeeg26/4fccg61/76g43/dg47/dg17/eg10/efcg21/efcg17/7g25/7g37/dg23/dg156/dfffff5",
  "g15/dg11/dfdg38/7g103/dg33/6g23/7cf4g12/cg19/efefef7cfccfeffdeg71/eg36/"]

/-- Packed bitset 11 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask11 : Nat := sunMask% [
  "g25/efefefffffefffdg16/dfdg10/cecg19/efffcfffffffefffef7ff77g19/7ffffffff5ff7fd7g14/5f",
  "f5g36/7f5fdd5g14/eg18/efefffffffffddg50/efffcfffffefeffeeg112/7ffffffeg25/7fff7g43/eff",
  "fffffff7f7ffefff7ff6g25/7g11/7fff7g53/7ff7ff7f77ff7f7g23/7ff7ff7ff7g33/dfdg26/54fdff7g",
  "137/7fffffdg27/7g37/dfffdf5g35/eg38/eg14/eg14/eg47/7g54/dg14/ef77ffeg18/e7g11/77g27/eg",
  "16/6eg10/efedg43/7g17/dg41/dffdff5ffcg41/d7g27/efcg23/cg11/7f7fff7g25/5g35/dfdg15/77ff",
  "ffffff7fffffff5g120/eg25/dfffff5g15/dg11/dfdg68/5g69/7f5ffdg32/4g23/7dffdfffffffdfffcg",
  "19/efffef7cdfcf4fffefefffefffffeg59/cg13/efffffffffdfffffffdffff"]

/-- Packed bitset 12 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask12 : Nat := sunMask% [
  "g27/efefffffffffcfeg16/dg10/ceeg19/eeffefffffffefcfee6feeg20/7feffdfffd6d7fddg14/5ffd7",
  "g24/efeefffefefedffdd7fdecffffffffefeeg14/effefeffffffeefdceg49/cfffefffffefeeefeg108/",
  "7fff7feffffeg24/eefffeg42/eeffffffeff7efffeg11/7g30/7fffff7g13/dg39/7ff7ff7fdffdff7feg",
  "20/e7fe7fffffffeffedg14/ddfdfffffff6fde5g20/dceffffdfdfeffeg135/7fffffdfff7dg54/d7fffd",
  "ffffffdg13/eg20/eg53/eeg14/eg62/ddg35/dg16/7ff7g20/7fe7e67ffff4ffc67g24/7ffe7eg15/eg12",
  "/eeffffff6feg21/eg11/4fffcg13/ddg35/dffffcfffdg43/c6fec6g24/effefeg31/efffeg31/5g35/df",
  "dg16/7g15/ddg120/eg21/dfffffffff5g13/dfdg11/dfdg38/7g29/5ffd7g56/7ff7fffff7ddfddg32/4g",
  "23/75ff7fffffffffefeg13/eeefffeeef6ff4ffefceefefefffeeffffeg13/eg15/eg12/ddg15/eg12/ee",
  "g16/ddffff"]

/-- Packed bitset 13 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask13 : Nat := sunMask% [
  "fefffeg23/eg28/cdg10/ddg19/efffcfffffffefffcg25/7fffffffff7d7ffddg49/6fffed7ffddg35/ef",
  "fffffeg54/efffcfffffffefffeg108/7g10/eg24/6ffff7g42/eeg10/efffefffffff7fff7g25/5ffff75",
  "ffff5g16/ddg35/ddffffdfffffff7g23/7g14/dg56/7ffdg151/dffffdg54/dffffdfffffdefffeg25/ee",
  "g38/eg13/eeg14/eg43/7fff7g18/dg35/dg13/7ff77g19/7g10/4fff55g28/eeg28/ecg37/7g59/7fffff",
  "fffdg47/d7g12/efffefffffffeffffcg23/dffffffeffffcfffff7g24/77g59/7g10/dg118/7g24/dfffd",
  "fffff57g12/dffffdg10/dcg24/dffffefffffef7g32/dg67/dfffdffffffeg25/6g23/6g15/cg13/effff",
  "f6fffefffffcfefffcfefffefffffeg13/eg45/eg12/eg17/cfffff"]

/-- Packed bitset 14 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask14 : Nat := sunMask% [
  "fefffefefeg17/cg11/ddg15/cfcdfffffffffdddffddddg13/eecfcffccccfeecfcg12/df7fddg14/6f77",
  "c7ff5g36/dg11/df6fffeg19/efffeg15/cfdffffff67fdg26/effcff7f7ff7fffffffffdfdf67cfcf67ef",
  "feefefeg108/7g10/eg60/7f7fffffffff7g11/efefefffffff77ff7g20/7ffff77fffff7ff5g17/ddg16/",
  "dg14/7fffd7g12/7ff7fffffffff7dfffffffff7fdffff7fffffffdg51/dfff777g134/dffffffdffffdff",
  "ffffdg22/dg36/dffffdfffffdeeffeefffefeg18/eefffffffddg28/ccedffdffffffffdffdg11/eeg19/",
  "dfffddg11/dff7f7f7fff7g15/dffdg32/dffdg13/7ff77fffffeff7f5dfffffff7feffffefff47ff5g25/",
  "effeeeffff7fffffff7g13/4efcg22/dg14/7fff6g19/77ff7g14/7ff7g13/7fffff7fedeg46/7g13/effe",
  "eeffffffeffefeff7f77g14/6efeffffffeffffe7ffff7ffffffdffdffffffffdffffd77g37/dff5f7ffdf",
  "fffff7ffffff77dffffffffdffdff6eee6efefefedffd5dffffffdffdff666f7g37/df5dfdffffff7fffff",
  "feecff4f5ccccefeccffff77g24/7fefffffff5g13/dfdffcffffffffdfddffdffdg18/5fffdeffeffcf7g",
  "52/dfdddg13/dfddg26/dffddfefefeeffffffdffffdg12/e66ff6c7g17/6cf4fffffffffdffcg12/dfdff",
  "df6cffcff4fccceffccg24/deg33/effffffeffffedg11/dg12/eefffdfffff"]

/-- Packed bitset 15 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask15 : Nat := sunMask% [
  "g40/dg35/ddg17/dg28/dg17/7fe7ff7g36/dg41/eg65/7g13/6fffcf6fffffefffeg119/eg88/eg32/7ff",
  "ff7ffffff7g110/dg294/eg88/eg24/dg16/7f7fff7g83/ddg125/eg19/7g21/7g13/7ffffffffdg47/7g1",
  "7/eeffffffeffffefffff7g17/eg136/5dg13/7ff7g42/dg28/dg234/dg13/7fffff7g17/6ff6g12/cg19/",
  "6fffcg120/"]

/-- Packed bitset 16 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask16 : Nat := sunMask% [
  "g27/eg11/ddg15/cfcdfffffffffdddg19/efffcffcdcffeecfeg12/dffffdg16/7fd7ff7g50/6fffeg39/",
  "eg11/dg29/cg21/efcfcfefffffefefeg119/eg84/efefeg32/7ffff7ffffff7g53/7g41/7g14/dg56/77g",
  "134/dffffffdg11/dg22/dg36/dg22/eg59/eg12/dg15/eg24/dg11/dffff7f7fff7g15/dffdg59/effffd",
  "dfffffffffeg12/5g28/eeeg26/4g44/eg19/77ff7g31/7ffffffffdg47/7g13/effeeeffffffeffefeg21",
  "/efeg135/d5dg13/7ff7g58/dg12/dg211/dffdg19/dg13/6fffff7g17/7cf4g12/cg19/6fffeffcfcffef",
  "fdeg108/"]

/-- Packed bitset 17 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask17 : Nat := sunMask% [
  "fefffeg52/cdg10/ddfffffdg13/efffcffffcffefffcg12/dffffdg17/7d7ff5g36/dg13/6fffeg19/eff",
  "feg17/dffffffeg54/efffcfeffffeefffeg108/7g10/eg88/effffffff7ff7g20/7fffff7fffff7g20/dd",
  "g35/dg13/7g23/7g14/dg56/7g147/dffffffdg59/dffffdfffffdefffeg25/eeffffffffdg43/dg15/eg1",
  "9/dfffddg11/dffffff7fff7g18/dg35/dg13/7ff77g19/7g10/4g39/7g24/cg37/7fff7g55/7ffffffffd",
  "eg46/7g13/efffefffffffeffffeg30/effffe7ffff7g23/d77g45/dffffff7ffffff7g20/7fffffffdfff",
  "ddffffffdffffff7g45/dg18/dfffdddfffddffff77g24/7fffffffff5g13/dffffdg10/ddfffffdg18/df",
  "ffdefffffcg102/dfffdfefffeeg11/dg12/e6fffff7g17/6ff4g12/cg19/6fffefffffffeffecg108/"]

/-- Packed bitset 18 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask18 : Nat := sunMask% [
  "g95/dg11/dg16/ddg17/7f7ffdg48/df7g23/efffeg17/dfffffff7g51/df6fffcf6fffffefffeg119/eg8",
  "8/effffffff7g23/7fffff7fffff7ffdg54/dg52/dg204/dg77/dg11/eg19/eg39/eg28/eg24/dg11/dfff",
  "f7g74/7fff7g10/7ffffffff7g11/7g105/6g55/7fffff7ffdg65/eg12/efffff7g154/ddg13/6ff7g56/e",
  "ffffffffeffeffccg214/dg18/dg13/6fffef7g17/6ff6g32/6fffcfffffffefffeg108/"]

/-- Packed bitset 19 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask19 : Nat := sunMask% [
  "57fdf1ffffff5b151fffffffe62622ffffff5315f3672e624214004f0600ffffff464464464f4ff6545f4f",
  "062f4a0f10ca450f520480442c4062ae6fd99ddfffffffe62e62449d50733f7bc98cc8e22e62cc0e48555d",
  "d1404c40c00f4ff05c5fcc8eefea0c50c04dc0f00c40ccac88c88c8fdf9fdfffffffeeaeeacc9d89db9d99",
  "d99f9dd88d88cf9e88fbbfbbffffffcfcf8ff89e9fccaeafdbff99f8fd88d88c8c4ffc0c4fc40c51155fff",
  "ffffe6262e64154c53151d41840cffffff5d171d51151d40044cc01f4ff4141f6d262ffa441cc0f50c5005",
  "0c666f77efef66777g10/6ef76ffffff777ff76f6f66eeefeeg12/676f6677ff7ffeffff66ffffee6f76f6",
  "6f667f6f66ff2e26f2a626ff373ffffffff6a626f73726f777f7f3f737f22626fe2e6ef3fff7ffffffff3f",
  "bff236fff6272ffa66b6f26727f33777442f0055df75511f1fffffffe7af22441f00531f91f74f44c8af88",
  "4c0f82591f11454f4440ff0ff81f1fcc8faf4a0f12f04f4072afb2ffffffd1951159351ffffffff7373355",
  "15115315117337b35315915d5755591511531571511f1ff5351f5f173f7b1f11ffffff7115114f2c04f084",
  "00f5551fffffffe626a244f5005395d14106005204004f1620d19511ffffff662f2ff6767f46062f4af4f6",
  "c0c500f00420d53dff40f4f85f55fffffffff737f34415f05397ff4104f04004f04c0ff0ffffff504ff240",
  "8ffff01cff44f6ff4a04f4c045f85f15f14cfc6950d44951555fffffffe6f66bffffff7f777bc154ffcf5c",
  "494c56495f757dffffffcfffcff8dcdf44566f4ad459d0fd49ffffff446c6545c465ddddffffffffe6666f",
  "66776f575f75cfcced444565cc4675ffffff666677445f6ff4547ff44e6ffeff75c44565ffffff4c2c0f4f",
  "c44f55555fffffffe6272fcc9d8f53f51f410c0f400f0f4c060f51151fffffff401f0ff89c9fffffff5b15",
  "1fc0550f50840fc6bc40428d1073bd1fffffffe6eef6469d00539d93438c00ffffff4e8e0253dd31c28e40",
  "42fffff29c3f468e2fffac10e2ef22f39d11553f11g20/bfbb551511531551d99f9955555f5f1711511511",
  "f99df9511f1ff1173f5517bf5b1515ffffff51ff11g108/76ffaf52c40f5155fffffffffe262fdc9dffd35",
  "51f51140f54444f5c070f51351f50044f510ffffa343f54f6ef5b15ffd04fff70442fddbd9951f551711f3",
  "fffffffff7733551711531511555d55591531ff9f99511df3515ff1df1ffff1151f55173f5b1591fb77335",
  "51711ffffff4184085f171fffffffe62622c45500ffffff4f240fc004004c0ff053151140246042ff1ff41",
  "c5f44062fea2632c0450054040056fcf040f40075f5fffffffff7f62244f50053f51341f40040f4c04cfe2",
  "371f55140f44040ff0ff0f41f44f62f4af410c0f50150f502"]

/-- Packed bitset 20 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask20 : Nat := sunMask% [
  "57fdf1ffffff53151fffffffe62622ffffff5315f36726624214004f0600ffffff464464464f4ff6545f4f",
  "062f4a0f10c2450f520400442c4062ae6fd99ddfffffffe62e62441d50733f73c98cc8622e624c0e40555d",
  "51404c40400f4ff05c5fcc8eef6a0c50c04d40f00c40ccac88c88c8fdf9fdfffffffeeaeeacc9d89db9d99",
  "d99f9dd88d88cf9e88fbbfbbffffffcfcf8ff89e9fccaeafdbff99f8fd88d88c8c4ffc0c4fc40c51155fff",
  "ffffe6262e64154c53151d41040cffffff5d171d51151d40044c401f4ff4141f65262ffa441cc0f50c5005",
  "0c666f776fef66777g10/66f76ffffff777f776f6f66eeefeeg12/676f6677ff7ffeffff66ffff6e6f76f6",
  "6f667f6f66ff2e26f2a626ff373ffffffff62626f73726f777f7f3f737f22626fe2666f3f7f7ffffffff3f",
  "3ff236fff6272ffa6636f26727f33777442f0055df75511f1fffffffe72f22441f00531f11f74f44c8af88",
  "4c0f02511f11454f4440ff0ff01f1fcc8faf4a0f12f04f40722f32ffffff51951151351ffffffff7373355",
  "15115315117337335315115d5755511511531571511f1ff5351f5f173f7b1f11ffffff7115114f2c04f084",
  "00f5551fffffffe6262244f5005315514106005204004f1620511511ffffff662f2ff6767f46062f4af4f6",
  "c04500f00420553dff40f4f05f55fffffffff737f34415f05317ff4104f04004f04c0ff0ffffff504ff240",
  "0ffff014ff44f6ff4a04f4c045f85f15f1447c6950d44951555fffffffe6766bffffff77777b4154ff4f54",
  "494c56495f757dffffffcfffcff8dcdf44566f4a5459d0f549ffffff446c6545c465ddddffffffffe66667",
  "66776f575f75cfcced4445654c4675ffffff666677445f6ff4547ff4466ffeff75c44565ffffff442c0f4f",
  "c44f55555fffffffe6272fcc9d8f53f51f41040f400f0f4c060f51151fffffff401f0ff89c9fffffff5b15",
  "1fc0550f50040f46bc40428d1073bd1fffffffe6eef6469d00539d13438c00ffffff4e8e0253dd31428e40",
  "42fffff29c3f468e2fffac10e2ef22f39d11553f11g20/bfbb551511531551d99f9955555f5f1711511511",
  "f99df9511f1ff1173f55173f5b1515ffffff51ff11g108/76ff2f52c40f5155fffffffff6262fdc9dff535",
  "51f51140f54444f5c070f51351f50044f510ffff2343f54f66f5b15ffd04fff70442fddbd9951f551711f3",
  "ffffffff77733551711531511555555511531ff9f995115f3515ff15f1ffff1151f55173f5b1511f377335",
  "51711ffffff4184005f171fffffffe62622445500ffffff4f240f4004004c0ff053151140246042ff1ff41",
  "45f44062f6a2632c0450054040056fcf040f40075f5fffffffff7f62244f50053f51341f40040f4404cf62",
  "371f55140f44040ff0ff0f41f44f62f4af410c0f50150f502"]

/-- Packed bitset 21 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask21 : Nat := sunMask% [
  "g27/efefffffffffdfffffef6ff5ef7ff5g11/ccfcg14/4g11/6dfffffff4g109/eeeeeg19/efeeeffffff",
  "fffddg11/ddg45/dccfedfccffffffffdfceg13/eff7ff6ff6ef7ff5ffffffcg10/5dfddfddfdcfccg28/4",
  "cf65fccffff77ffffeeg13/6fffefffffff7fff7fffff6feefeg47/66ff7fe6fffff7g19/7ff7ffffffff7",
  "fff7fffff7g10/7g44/77ff7f7fff6g22/7ef7ff7eg11/4ffefffff7ffffdfffdffcffcg26/ef54f7fff6g",
  "110/eefefffcfeg13/6fffff4fffcfffffdfffffdfe6ff7fffffffdfdfdg33/dfcf4fffcg31/efffcg11/e",
  "fd7ffdff7g10/ccg16/eg12/6ffcg15/dg15/7ff7g11/7ffffdffffdffdfffffffffdfdg19/ddg23/ef77f",
  "fcdg17/e7fffff7fffff75fffeffff4f77g14/eeg16/4eg28/ceeg26/7fffffffeffff4fdffd5g41/7fdff",
  "4dfcfffff77fffddg23/5dfffdd7fffdf5g15/dfdffdfddg14/df7g18/7g31/7ff7ffffd5ffffffdfd7f5f",
  "ff7ffdfffffffffdg15/77g16/5ffddg109/efffffffcdg14/efe7ffcfffffffd5ffffdfffffffffd5f7ff",
  "ffddg33/7g18/ddg17/7ff5fffdfffffffffdfdg13/dfdg34/7f77f5ffdfffffffffddg15/efe7ff6g13/c",
  "fffccf4dfffffdfffffffcfdecg26/ef4cf4ffccf6fef6g25/4fffdf7fdf7fffff5fcfff5fffffffdfdfdf",
  "cfcfcg13/5feg11/df5f4ffff"]

/-- Packed bitset 22 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask22 : Nat := sunMask% [
  "g27/efefffffffffdfffffef6ffdeffff5g12/efeg14/5g11/6dfffffffeg147/ddg11/dg46/dddg16/eg1",
  "7/7ff6fffeffffdffffffcg10/5dfdffddfddfceg29/ef65fceffff77ffffeg14/7g11/7fff7fffff6ffef",
  "eg47/6efffffeg25/7g11/7g65/77ffff7fff7g22/7g32/dg38/57f7g115/efeg19/7fffffcfffcg13/eg1",
  "1/dfdfdg35/df4fffeg31/eg15/efd7g16/cdg16/eg12/6ffeg46/7ffffdffffdg12/dfdg20/dg137/efeg",
  "26/7fffffffeffffcfdffd7g43/dff4ffcfffff77g28/5dfffddffffdf5g15/dffffdfdg71/7g12/dg55/d",
  "ffdg134/efefffcfffffffd5ffffdfffffffffddf7ffffdg75/5fffdfffffffffdfdg13/dfdg34/7ff7f5g",
  "29/efefffeg13/cfffddfdg14/dffeg27/effefffffff6fef6g25/7fffdf7fdfffffff5fcg11/dfdfdfcfe",
  "g15/7feg15/4ffff"]

/-- Packed bitset 23 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask23 : Nat := sunMask% [
  "g39/dg59/dg155/ddg11/dg46/dg39/7ffffffffdg62/75g148/7fff7g61/77ffffffffeg23/eg17/effff",
  "ffff7ffffdg41/7fffeg139/dg18/6ff7fffffffdg41/4g39/eg11/eg37/eg12/6ffeg15/dg15/7g19/dg1",
  "7/dg22/dg179/7fdg45/7ffff5g13/ddg23/dffffddffffdg17/dg147/dg121/ddg14/efefffdfffffffdd",
  "ffffdfffffffffd5fffffffdg53/dg20/5g13/dg15/dfdg34/7ff7f5g13/dg15/efeg17/cfffcefcg45/ef",
  "fefffffffffefeg31/7fdf7fffffffcfff7fffffffdfdg39/4ffff"]

/-- Packed bitset 24 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask24 : Nat := sunMask% [
  "g27/efeg15/efeg59/eg147/ddg63/dg43/dg17/dg44/75g28/6fffefffffff7fff7fffffeg53/efffffeg",
  "113/eg23/eg17/effffffff7ffffdg41/7fffeg110/eg28/dg29/dg41/4g39/eg11/eg37/eg12/6g34/7g1",
  "9/dg17/dg71/eg58/eeg118/7ffff4g44/dg98/7ffffffffdg44/7g17/5g121/dg15/efefffdfffffffddf",
  "fffdfffffffffd5g82/5g13/dg15/dfdg37/7f5g115/efeg25/7fffffffff7g19/dg39/7f4ffff"]

/-- Packed bitset 25 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask25 : Nat := sunMask% [
  "g27/efefffffffffdfffffefeffffffffdg12/efeg26/edfffffffeg147/ddg58/ddg18/eg16/7ff6fffef",
  "fffdffffffeg10/5ffddfdffddfceg28/eef65fdeffff7ffffffeg13/7g11/7fff7fffffeg52/eefffff6g",
  "25/7g11/7fff7g61/77ff7f7fffeg22/7ef7ff7eg11/eg13/dfffffffffeg26/efd6f7fff6g133/7fffffd",
  "g29/dfdg39/5g39/eg11/eg19/cdg16/eg12/6ffeg46/7ffffdg17/dg46/ef7fffeg18/e7fffff7fffff77",
  "fffeg23/eg16/6eg28/eeg27/7g17/d5g43/dff4ffefffff7g35/dg27/dfdg17/7g18/7g31/7ff7g50/77g",
  "16/5ffdg134/efffffcffffffff5g14/ddf7g80/5g13/dg15/dfdg37/7f5g29/efe7ff6g13/cg21/cffeeg",
  "26/efcefffffff6fffeg31/7g23/dfffffcfffeg13/7g17/4ffff"]

/-- Packed bitset 26 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask26 : Nat := sunMask% [
  "g27/7g23/7fffff7g23/5fffff7g132/dffffd9g41/9bffdfffffffbbg14/df9g20/bdg88/dg17/75g221/",
  "7ffag19/7effeg26/7ff7fdfffbg14/5f9ffccfeg14/2fffag110/7g23/6ff7fdfffbg14/6ff3fffffffdf",
  "ffbg14/7fffff7g14/7f07ffbff7g29/7ffag19/dfff7g20/dffff6g12/6g18/dg15/6f7eg34/dg18/dfff",
  "deeg28/dg15/eeg22/eeg35/dg23/7f9fffffdg39/7f9g28/d9g15/7g13/dffffd9g21/ddg29/dbg15/ddg",
  "54/bff7ffbbg13/dffdfffffdg23/bff7g17/1g121/ddg14/ee7bffdddg22/5ffffffd9g15/77g30/9bfff",
  "fdbg14/7ff7f5d7bbg22/dffdddfbg14/559fff5g11/7ff7f55ffbg111/efag27/7eg14/cffeafdfff7fff",
  "ffbg15/7bg18/7fcffff"]

/-- Packed bitset 27 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask27 : Nat := sunMask% [
  "g220/dg47/9bg10/bbg14/dfdg128/75g224/ag23/eg26/7g23/5fbg20/2fffag137/7fdfffbg14/6ff3ff",
  "fffffdfffbg20/7g16/07ffbg32/7ffag44/dffffeg12/6g18/dg15/7g56/dfffdg139/dg39/7f9g29/9g1",
  "5/7g13/dffffddg52/dg79/bg13/dg53/9g121/ddg14/efffffddg23/5fffffff9g53/dbg17/7f5fffbg25",
  "/dg18/7fffff7g11/7ff7f5g115/efag28/eg14/cffeg12/bg16/bg18/7fcffff"]

/-- Packed bitset 28 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask28 : Nat := sunMask% [
  "g225/dbg41/bbffdfffffffbbg14/dfbg110/dg17/75g221/7ffag23/eg26/7g25/bffccg16/6fffag139/",
  "dfffbg17/bfffffffdfffbg37/0fffbff7g29/7ffag19/dg24/dffff6g12/6g18/dg15/7g242/bg29/bg88",
  "/dg291/ddg23/5fffffffbg264/ag28/eg30/bg16/bg18/7ffffff"]

/-- Packed bitset 29 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask29 : Nat := sunMask% [
  "g225/dg42/dfffdg23/dfdg128/7dg275/7g25/dg164/dg71/cg59/dg24/dffffeg12/6g18/dg18/eg58/e",
  "eg28/dg39/eg110/dg28/ddg15/7g359/e7fffdfdg22/5g77/7ffffdg26/dg21/5dffff7g11/7ffffd5g11",
  "6/eg28/eg20/dg47/dffff"]

/-- Packed bitset 30 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask30 : Nat := sunMask% [
  "g225/dg42/dg27/dfdg21/dg106/7dg224/eg23/eg26/7ff7fdg23/eeg16/6fffeg137/7fdg21/7g26/7ff",
  "fff7g14/7f47g83/dffffeg12/6g18/dg53/dg18/dg34/dg15/eg134/dg29/dg15/7g148/7g20/dfffffdg",
  "26/7g17/5g143/dg24/5g80/7f5g29/dddg16/5fdfff7g11/7ff7f57g114/efeg28/eg20/dfff7g41/7fdf",
  "fff"]

/-- Packed bitset 31 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask31 : Nat := sunMask% [
  "g56/dg23/ddg10/dg132/dg15/eeefeg16/dffffdceg20/efffffffdfffeeeg12/eg15/5fffffdffffffff",
  "fefeg16/d4fefffffffdf7g15/effffffd5ffffe7ffffdfdffffffefceffefeeffffffff7g32/7ffeffffe",
  "eg41/7ffffffffeff6g115/dfff7f7g11/7fff7g14/7g11/7ff7ff7ff7g16/dfffffffff7ff7g21/dg15/7",
  "7ff7fdfdg10/7ffffffdf7fd5ff7ff7ff7ffffffff7ffffffdffff7g20/7ffefeffdfff7fdg11/66ff7fdf",
  "fe7ffffffff7fdfffffe7ff7ffffffff7ffffffffefefff7ffff66fefffffffffeffff46ff7g26/7ff7fff",
  "ff7ffffffff5g10/dg17/eefffffdffffefffffffff7ff6g16/dfdfffdf5dffffffffefeg29/7fffff7g18",
  "/dffefeeffff7dg14/6ffeffff5f7fdfdfffffffff6fffff7f7eg10/deffff7e7fdg17/effeffff7fff66e",
  "effffff7g21/5fffdf5g10/77fffdfdefffffffff5dffffffcffffffff777g12/efffdddg10/7dfff7ffff",
  "4cffffffeeg21/eeg17/ecg39/eeefffffffffeg40/7g14/dfffffdfffffdg26/7ffffffffdffffffff5g1",
  "27/dg10/6efffdfdg17/ccfff5fdff77g11/7g40/dfff7g14/77fff5f7g10/5ddg15/7ff7g14/55dfff77f",
  "fff57d7fffff7f57ff7g111/efffdfffffdg20/eg20/dfffffff7g39/dffff"]

/-- Packed bitset 32 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask32 : Nat := sunMask% [
  "g225/dg42/dg64/7g17/eg17/7g11/7g15/eg27/efeeffeg229/7g15/7g26/7ff7g167/7fdg12/6ff7fdg2",
  "1/7ff7g17/eg10/e6g16/c6ff7g55/dg18/eg10/eg12/6g18/dfffff7g69/efeeg28/5f7fdfdg15/7g19/7",
  "f7g19/eg12/6eg29/5fffdf7g82/7fffffdffffffeeg21/eeg17/eg40/eeefffffffffeg40/7g20/dfffff",
  "dg26/7g17/5g127/dg10/eefffdg24/5fdg15/7g44/7g14/77fff5g13/dg40/7g14/7f57ff7g111/efffff",
  "ffffdg20/eg20/dg47/dffff"]

/-- Packed bitset 33 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask33 : Nat := sunMask% [
  "g225/dg42/dg29/dg34/7g91/efcfffeg272/7fffff7g19/dg34/dg21/dfdg21/d5fffff7g18/dffff7g34",
  "/dg17/dg71/cg59/dg24/dffffeg12/6g18/dfffff7g69/efeeg28/5fffdfdg15/7f7g17/7g34/6eg29/df",
  "ffdfdg36/dg28/ddg15/7g12/eeg21/eg60/eg10/eg240/dg10/effffdfdg18/dfff5fdfff7g274/dg20/e",
  "g20/dg47/dffff"]

/-- Packed bitset 34 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask34 : Nat := sunMask% [
  "g225/dg42/dg64/7g77/7g13/efcfffeg53/eg244/dfffffffff7g24/dg21/dfdg22/7fffff7g18/dffff7",
  "g28/dg23/dg71/dg59/dg24/dffffeg12/6g16/dfdg47/7fffff7g21/efeeg28/7fffdfdg15/7f7g17/7g3",
  "3/6feg47/7fffffdeg26/777g34/7fffffdg29/eg71/eg240/dg10/effffdfdg18/cfff5ffff77g268/dff",
  "fffdg20/eg20/dfffffff7g44/"]

/-- Packed bitset 35 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask35 : Nat := sunMask% [
  "g225/dg16/eefeg22/deg47/eg15/5fffffdg11/eg17/5fffffffffdf7g15/eg20/dffffffefcfffefeg51",
  "/eg50/effeg200/7g24/dg21/dg23/d5fffff7g11/7g11/7g34/dg17/dg71/dg59/dg17/eeg10/eg12/6g1",
  "8/dfffdf5dg40/7fffff7g21/efefffff7dg22/7fffdfdg15/7g23/dg17/eg13/eg35/7g10/77ffffffeg2",
  "6/777g34/7ffffecffffffeeg21/eeg70/eg40/7g20/dg41/dffffffffdg138/6ffffdg20/cfff5fffff7g",
  "11/7g252/efffffffffdg20/eg20/dg47/dffff"]

/-- Packed bitset 36 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask36 : Nat := sunMask% [
  "g24/eeeefeffffffffddffeffefeffffffffdfdfffffffeeeceeffdg16/ecffefffffffefffef6fe6ffffe",
  "g15/6fef6ffff56f7ff7ffffefffffffffdff5ff5fdf7f6fe6ef4ffeffffffffefeeffefe76fffdc6f5fff",
  "6ffffffcfecg14/eeeefecdffcfdffddfddg14/dg35/dffffddedceffe7fff7fcfceff555f5fffffffeefe",
  "7fffffff57ff5ff5g10/5ddf5f555f5ffddfdef67fffffffffef6efffe4e5fcfff5e564ffe66ef7feffff6",
  "g24/77fff7effffeg36/e6ffffff6f76ffff6e7feff6ffff7ffffff7g13/7ff7ff7fff7f7fff7g16/7g15/",
  "7g17/7ff7ff7f77f77ff776ff6edffff7555f5fffffffe7ef7645ff4657ffd7f7fffeffffff5d5fd7ddffd",
  "f65cf4e55ffcfffffffeeeffffe4f56ff4f4676eff6g117/df7fd7d5ffffffff77ff7fdff57dfffffd5g12",
  "/7f77ddfd77fffffff77g20/7dfffdff57ff7ffffffeffdg16/7fff6fffffffdfffcffdffffffff7f7g15/",
  "5ccfffffffffeefffffeffffdf4dg16/dfffffdddfffffffeeg16/e5fcffffffff7f5f5ffffdg20/e67e6f",
  "ffdf5ffffd4fffffff77ef7fcfccf7ddddffffffffe76e7f67ffff5fdf77cffdg20/77ee7f555fefffffff",
  "ff6e6g19/6eeeefffccff555fdfffffffff6fffcdffcf57fddg13/dddfff777fffffffff545fcg19/df5dd",
  "f54ffffe6fe6ecffffe77ff5fffffffe6eef6ffffff57ffd7effefeg12/57ff77e6fefe56g10/e6ee6ffff",
  "fffefff66fffff7f7ff7g26/7ff5f57fd5fddg10/dfffff557d5ffdfdff5d7fdffffffff77fffffff5ffff",
  "fff55g113/effffdfcfff5d5g10/e6f7fddffffffdf5fddg10/5d5f7f7f7f7fffffffdd4g17/7fffff5g15",
  "/dffff77f7f7fffffffff7f7ff5ff57ffffffd5fdg14/5d5dffffffffdf5g17/5fd7ffff77557fffffffff",
  "efcdfe7f5fffffffffe66efee5g10/effcffffffff7f5fffffffff64fcfe76g10/e66efffe6efeef4dfe74",
  "4ffefffeffcffffff5g13/effffffff57ff7fd5g10/5dff7ff5fffff4fe6ff6ffefffffffe6fe7fffff7fc",
  "fff6f55ffff"]

/-- Packed bitset 37 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask37 : Nat := sunMask% [
  "g27/efefffffffffdfffffefeffffffffdg12/cfeg35/eg116/eeg17/efefffffffffddg58/ddefefffeff",
  "fffffffeg15/efe7ffffffff7ff5g17/5ffddfdffddfdeg28/deff5ffeffff7ffffffeg25/7fff7fffffeg",
  "52/eefffff6ffff7g20/7ff7ffffffff7fff7g56/7ff7f77ffff7fffeg19/7fffef7ff7eg11/eg13/dffff",
  "ffcffeg26/6fd6f7fff6g133/7fffffdg24/7ffffdfdg39/5g89/eg12/eg54/dg17/dg46/ef7fffeg18/e7",
  "g11/77g26/eeg16/6eg57/7ffdg14/ddg43/dff4fffffffe6eg34/d7fffefeg21/efeg15/e6g18/7g31/7f",
  "f5g34/dg15/77g16/5g113/effffffeg22/dffffffff5g14/d5f7g77/7ff5g13/dg15/dfdg37/7f5g35/7g",
  "13/cg10/5g10/cfcfeg26/6ffef47ffeg37/7g17/dfffffdfffffcg17/7g17/5ffff"]

/-- Packed bitset 38 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask38 : Nat := sunMask% [
  "g27/efeg15/efeg59/eg117/dg107/eg15/efeg30/dg42/efedffeg11/eg35/eg53/efffff6g133/7fff7g",
  "26/7ff7fdg45/7g133/7fff7fdg71/d7g88/eg12/6g54/dg17/dg53/cg17/eg58/6eg29/cg88/7ffffcfff",
  "ffffeeg40/eg40/eeeg50/7g53/7g17/dg143/dg23/d5g82/5g13/dg15/dddg37/7fdg115/eg51/dg47/df",
  "fff"]

/-- Packed bitset 39 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask39 : Nat := sunMask% [
  "g26/eefeg15/efeffffffffdg35/dg14/ef6feeffffeg15/7fef6g15/efffffffffdfffff7fff7fffffff7",
  "ffeg24/6fdfff6fffffffffcg15/eeefeg64/dffffffeg115/eeffffffff6g35/eg37/effffff7ff7fffff",
  "effeff6g121/57fdffffffff7fffffdg24/7g16/7g18/7g134/7fd7g10/7fff7fdg24/7ffffffff7g37/d7",
  "ff7g73/eeg10/eg12/6g24/ddffffffffeg59/efeffffffdg22/ef7fdfdfffffffff7fefff7g13/dg27/7f",
  "feg10/eg33/75g11/6fffffffeg26/77g13/eg21/7ffffefffffffeeg21/eeg17/eg93/7g53/77fffffffd",
  "ffffffffdg125/d5g11/6ffffdg24/5fffff7g11/6g47/7g16/5g13/dg16/7g29/5ff7fffff7fd7g124/5g",
  "41/dfffff7g11/6ffeg26/dffff"]

/-- Packed bitset 40 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask40 : Nat := sunMask% [
  "g27/efeg26/dg12/efeffdg17/effeg11/ef7g23/7fffffffff7g19/dg17/dg21/7fffdd7fdg10/efeeg14",
  "/effefecfffeg66/efefffeg108/7fffffeffff6g72/eefffffffff7ffffef7feff6g109/7fffeffffff75",
  "5fdffffffff7ffffedfffeg18/7d5fffffffff6fcfdeg12/efefffffcffeff5fdffffffeg119/7fd7g10/7",
  "fff7fdg24/7ff7g14/7g20/7dffffffd7fffffffffeg23/eg41/dccfffffffffeeg12/eg23/dfdg37/7f5g",
  "35/dg15/77ffffeffef7g13/7feff67g34/7ffeff77g13/eg20/6fefffffffff55ffdg56/4ffdg19/dfffd",
  "f5cg10/eg17/eefef6g36/eefefe56g33/7g31/7g35/dfdg33/dg120/effffd5g16/dg23/d5g16/d5g17/7",
  "g46/5fff7g36/dfdg17/5ff7fffff7ddg12/efffff5g16/5g24/5g12/dfef7g11/eeffffeeffeff4dfefcc",
  "ffeffffffeg47/5dg17/6g11/eg10/cfffff5dffff"]

/-- Packed bitset 41 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask41 : Nat := sunMask% [
  "cceccefa8ffaf9d9db8c88ca88c8ba9999bbffffffdddfffffff8a999ffbffffffaa8a8a98888affffff88",
  "8afa888eeaffffffccfcce64644f2042f2ffffff31515320f0f2614162ffffff715157ff60623153f330f0",
  "42626262f04962ffffff2542f32242422f4c423840c2646cce4828ffffffffc46cc64028fa4128a3ffffff",
  "5139b7ff2882d13bf3516c82646cff5028a7ffffff403af340aac24f28f2ffffffceffce00f0f255f5f700",
  "f12318f03f21ff2ffffffff1f113fff0f211f3f330f042f9f9fb10f802ffffff08f6fa45fe461fff0288f1",
  "924c6c6f0f00f2195133191133ffffff0ff022ffffff1f1133ffa022f9fff399c8aaf8002g13/0a0af2080",
  "2620f28222901a2fffffff800fafb73b3f80ff2fa0032f90022fffffff9111fff2242fd9bfbf8f8faf8000",
  "2f91913fffffff902f2ff0242ff0802f9108254f44e0061f21171138faa8af0203289a8eafffffff17113f",
  "f200a1133f350200360600291ff42ffffff0822f24466f6ffffff88ac8acf66fe8400f2bf77f3c64ff2840",
  "4f28500f2ffffff9531f3ffa0f29513f39401f2a632f69408f2ffffff8f06f2840ff29f08f2cc10f2d57f5",
  "f95fff3f17ff799ff9bf53fb399bffbffffffd77f57ff3f33bf3ff391ff13b13f9fbfbfbbffffff957ff39",
  "1ff539f3f139d3f9345efff1f80f391f1f3ffffff1090f30f84f3ffffff1191f3ffe0f31193f31280f3fff",
  "fff108dffffffff0082fb44cef70f88ff1880f3fffffffdddfff555576f44f664c476f76676fffffffddfd",
  "fff64467557f77f64c6fffffff44c46ffffffeeeefe77d7576f4c46ffffff55f55f2ff2f215f1130ff00f2",
  "6f67207f0f2ffffff57f557ffffff15f3f39cfffa25f00214f802ffffff0cfaf226f342fffa8a2fff824c6",
  "44effffff515317515117400036410126ffffffd999ffff203effffff722226ffffff5ff91ffffffff202f",
  "6ffffff5f191748019644744e00a0fb73773b40a02f00a4ba81202affffff31311bff200a3b33fb10212ag",
  "18/00f2faffffff4f3a2af9208a75755f3f51fb315f1bff311bb1193bb1113bffffff39111bff7f1b3193f",
  "bb999dbb9999bg13/113fb73935bffffffbd1f9bg115/e6ff6f55913f4080aff2a32f55cf6fffffff51b13",
  "ffac8ef51ff3f40822f40902f4080ag13/40a42g12/ecedceffffffbf7337ffffff80f13e910126ffffffd",
  "11917ff210ef9bbfff81107a01106d4cd46fffffff003f68003468f8906c8f186f5f7fff1f1f3f9f1f3fff",
  "ffff1f1f3f1f1g17/5fbf1f3f3f3f1f3f5f1f3f1fbfffffffff1f7f3f1f3f3fff9fbf9f1f345664ff466ff",
  "f1531f01fa0f204a3f43432g19/1153ff14420fffffff30fa0fffffff08f2ff11735f0f4a0f19539f"]

/-- Packed bitset 42 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask42 : Nat := sunMask% [
  "cceccefa8ffaf9d9db8888ca8888ba9999bbffffffdddfffffff8a999ffbffffffaa8a8a98888affffff88",
  "8afa888eeaffffffccfcce64644f2042f2ffffff31515320f072214162ffffff315157ff60623153f330f0",
  "42226262f04962ffffff2142f32242422f4c423840c2646cce4028ffffffff446cc64028f24128a3ffffff",
  "5139b7ff2882513bf3516c82646cff5028a7ffffff403af3402ac24f28f2ffffffceffce00f0f255f5f700",
  "f12310f03f21ff2ffffffff1f113fff0f211f3f330f042b9f9fb10f802ffffff00f6f245f6461fff0208f1",
  "924c646f0f00f2195133191133ffffff0ff022ffffff1f1133ff2022f9fff399c8aaf8002g13/0a02f2080",
  "2620f28222901a2fffffff800f2fb7333f80ff2fa0032f90022fffffff9111fff2242f99bfbf8f8faf8000",
  "2f91913fffffff902f2ff0242ff0802f9108254f44e0021f21171138faa8af0203289a8eafffffff13113f",
  "f20021133f310200320600211ff42ffffff0022f24466f6ffffff88ac8acf66fe8400f2bf77f3860ff2840",
  "4f28500f2ffffff9531f3ff20f29513f39401f2a632f69408f2ffffff8f06f2840ff29f08f28c10f2d57f5",
  "f91fff3f17ff799bf9bf13f3399bffbffffffd77f57ff3f33bf3ff391ff13b13f17bfbfbbffffff917ff39",
  "1ff539f3f13993f9345efff1f80f311f1f3ffffff1090f30f84f3ffffff1191f3ffa0f31193f31280f3fff",
  "fff108dffffffff0082f344c6f70f88ff1880f3fffffffdddfff555576f44f6644476f76676fffffffddfd",
  "fff64467557f77f6446ffffff744c46ffffffeeeefe7757576f4c46ffffff55f55f2ff2f215f1130ff00f2",
  "6f67207f0f2ffffff57f557ffffff15f3f39cfffa25f00214f802ffffff04f2f226f342fffa8a2fff82446",
  "44effffff515317511117400036410126ffffffd999ffff2036ffffff722226ffffff5ff91ffffffff202f",
  "6ffffff5f191748019644744e0020fb33773b00202f00243a01202affffff31311bff200a3333fb10212ag",
  "18/00f2faffffff0f3a2af9208a75755f3f11fb315f1bff311b31113b31113bffffff31111bff3f1b3113f",
  "bb999dbb9999bg13/113fb33135bffffff391f9bg115/66ff6f55913f40802ff2a32f55cf6fffffff51b13",
  "ffac8ef51ff3f40822f40902f40802g13/40a42g12/ecedceffffffbf7337ffffff80f136910126ffffff9",
  "11117ff2106f9bbfff01107a01106d44d46fffffff003f68003468f090688f186f5f7fff1f1f3f1f1f3fff",
  "ffff1f1f3f1f1g17/5f3f1f3f3f3f1f3f1f1f3f1fbfffffffff1f7f3f1f3f3fff9f3f9f1f345664ff466ff",
  "f1531f01f20f20423f03432g19/1153ff10420fffffff30fa0fffffff00f2ff11735f0f4a0f19539f"]

/-- Packed bitset 43 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask43 : Nat := sunMask% [
  "ffffffffeffffdfddffffffffefefefdg20/dg13/eeeeeefdfdg15/cfeeeffffffecfcee66eeefe7eeg14/",
  "77fefe67g19/dffffdffffffeff6eeeeef44deeffffffefeeff6eeeee6f4dce7d4ceeffffffcdeeg14/eee",
  "efefdffeg16/ddfffffffffeeeeg24/ccffdecffdfeg12/eff6ff75f7ffffffff7ef6ff65g31/efffdffff",
  "f4feffffffffeef6ffedfeff7fffffeff7ff6eeeefcfe6feg18/4fffeeg26/eefeg18/ee6efe5d77ffcfff",
  "ee6d67feg108/77f7ffd5f7ff5575dffffffff7f7ffddg20/df5f77ffffffff7df7dfd5ffdfffffffff77f",
  "fddg10/ddfdffffeffeffcffeff7g10/66efefdfffeg15/dffff5fffffeffffefefef44cg10/7ffffd4ffe",
  "ff6ffefc5cfefffffff5fffffd7g10/7ffffddg24/7g13/dg15/7fffdfffffdf7fdffd7fffefeffffff6g1",
  "4/7ff7ff4g20/dg20/5ccdg11/7ff4cffff4fcfff5fd5fffffffffdfffff555dfffffffeeeeg23/ddf7f57",
  "ffffeeeg19/eeeeff7fd7df6f4dcfffffff77f7ffeff6ffddfdffffffff67f6fe47fffeg29/e7ff6fe55ff",
  "eefffffffffefe6ff7eeffffeeffffff6ee6efffffff5557dfffffffef66ffcfffeg27/efefffffffdfffd",
  "fffffffff77ffffffff5f7fdf6e67fff6feeef5efff7g11/76eefed5g20/dfff7fffffefeeg34/eefdffff",
  "77f7ffffd7ff7f5g10/77ffff5g20/df7fd7fffffffffdddg16/7fffffd7dffffffffd5g119/effefd5fdf",
  "ffffffff6ffefdg20/dfff5fffffefeefccfdffd5feeg13/d7g29/7g12/7fff5g19/ddg19/dfddg10/77ff",
  "ff57dfffddffddf5fff7f7fff5f7fffdf5g15/5g25/7g11/5fff7g13/7fffff7fffffdfffdfdfff7f6eff5",
  "fffffff7ffffffffeefeg26/5ffffffffeeffffffff4fecffffffffefeff5df7df4fffcf5df7ff"]

/-- Packed bitset 44 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask44 : Nat := sunMask% [
  "g29/eg37/effeeg19/effeefffffffefffee6ffeg20/7ffffeg35/effffefcg10/efffffeeffefffffdffd",
  "fffeffffffeg17/eefffeg60/ccfffefffffeg114/6effffeffffeg72/eefffeffffffefffeg116/7fffff",
  "7ffff7fffdffffffff7fffffdg22/7g11/7dffdg20/dg11/dg119/7fffffdg11/7ffffddg38/dg19/dffff",
  "fdfffdffdg34/eg41/dcg22/cg27/dg37/7g45/dfffffff77g23/7fffe67g34/7ffffe5dg15/eg10/eefff",
  "fff6effefffffff57ffdg13/cfffeg61/dfffdffffffff6ffeeffffff7g11/76fffeg70/eeg18/7g18/7g2",
  "2/7g12/dg35/dg125/dffdg14/dg41/dg17/dg47/5g40/dg29/ddg11/7fffffdg17/5g71/dg11/7g17/eg2",
  "8/5g18/cffdffffffffeffff5dffffcfffefddffff"]

/-- Packed bitset 45 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask45 : Nat := sunMask% [
  "g109/7g29/7g41/5g25/dfffdg13/eg16/eefeg21/ddg46/dfeg15/6ff75f7g11/eg39/dfffffcg13/7fff",
  "ffeg14/7efffffffffeg72/eeg16/7feffeg108/7ff7fff7f7g21/dg20/df7ff7g11/7fff7g45/eg14/6ef",
  "efdfffeg15/dffff5g10/efefef64g11/7fffffcffefffffffc5efefffffff7fffffdg17/dg71/dg13/7g1",
  "7/7ff6g20/dg20/7ccg15/6effff6fcfff7fd7g17/5dg10/eg26/7ff7g26/eefeff7ff7df6ffdg17/7g17/",
  "6ff67g37/6fff5ffeg10/effffffeg13/6effefffffff77f7dfffffffff66ffefffeg41/dg19/7f7fff7ef",
  "7fff6feefffffff7g13/eeg72/eg19/7g18/7g20/df7fd7g10/ddg16/7fffffd7dffffffffdg125/dffdff",
  "fffffff6ffffdg20/dfff5g16/ddfeg58/7fff5g60/d7dg10/7g113/6fff7fffffff7g11/eg45/4ffcffff",
  "ffffefeff7ff7df7fffef7dffff"]

/-- Packed bitset 46 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask46 : Nat := sunMask% [
  "g108/7g23/7g26/dg21/75g23/5dg39/dg19/dg44/dg20/7fffdf7g57/dg13/7fffdg16/7g29/dg59/ddff",
  "ffdffffffdg115/7fff7f7g21/dg25/7g45/dfdg10/dg17/7ffffdg19/dffff7g16/7g29/dddfffffffffd",
  "fffffdg17/dg71/dg13/7g17/7g44/7g23/7g24/dffdg37/7g38/7g41/7g45/dg34/7g25/7g59/7fffffff",
  "ff5f7g10/7fffffdffff7g17/dg72/dffff77f7ffffdg17/7g27/7fd7g35/7dffffffffddg127/dfffffff",
  "ff7g29/5g270/7fff5fffffff7g57/5ffdg13/5df7dfdfffffddffff"]

/-- Packed bitset 47 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask47 : Nat := sunMask% [
  "g91/dg11/dffff7g23/77g64/7g233/7g29/dg59/5dffffdffffffdg113/7g23/7fffffdg59/dg11/dg29/",
  "7fffffdg71/dg17/dg11/7fffffdg71/dg125/5ffdg37/7g41/7g36/7ffffdg90/7g106/7g90/dg16/7g18",
  "/dg22/7g12/dg35/dg251/dg89/dg17/dg71/dg94/5dg10/ddffff"]

/-- Packed bitset 48 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask48 : Nat := sunMask% [
  "g108/6ffeeff5feg17/ef665fdffffffff7f7ffffffee67d5ffff7fee6fffffff74g10/77ff7ffffffff4c",
  "f6fd4cf6fffffffdfeg16/eefeedfcffffffffddfffffffdfeddfffffffeeeffffffdfefffffffffeffeff",
  "ffffffcffefeg13/df6ff75f5f7fffffffffcg17/5ffffffff7df7f776f6f6fffffffcg13/7fffdfef6fff",
  "ff6ecfdfe7e7fefffffff5dg16/5fffeeffffff5f5ffffffffefdffffffefeeg18/ee7ffedf5fff5fffffe",
  "dcffeg115/7g23/dfdfffffffff57ddg14/7g11/7g18/7g10/dffffff7ffefffffefffff7ffffffff6cf6d",
  "dfcfefffffff77ffffffcf6ff7ff7fe6ff6ffffffd64g11/7ff7dd4ff6ffffffdcfcf6fffffff5fff7ffff",
  "f7g11/7fdg11/7ffdffffff7g11/7g29/7fffffffdfff7efefffffffffdg14/5f76ff7f7ffffff5dd5ffff",
  "f5f7ddg16/5ccfffffffffeeffff4cfff74fcdff5fddfffffffffdfffff5f5dg10/cfff7g25/7ff7ff6eg1",
  "1/dfffffffeefeff7ff7dg22/7fffdfdg13/767f6f7ffffffdffdg15/eg11/cg11/efef7fef7f7g12/6eff",
  "efffffff77ffdfffffffff6cffeffdefffffffffddfffffcffffffff766fefffffff7fffdfffffffff6eff",
  "ffffff7f7fff6e4dffe7feeffdffff77g12/eeffc5feffffffff7dffdffffeefffffff77g23/7g10/6ffef",
  "ffdg31/dfff7f5fffffffffddddfffffff7fdg35/d7dffffffffd5g124/5fdd7ffffffff6ef7f5fcf7ffff",
  "ffffdffffffcefff5ff7f66ff7fffffff5dfdg14/dfff7g228/7f66effdfffffdffdfffffffffeeff5fffe",
  "g20/d5fff7ef6efffffff7cffdg19/5f4fff5f5fff"]

/-- Packed bitset 49 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask49 : Nat := sunMask% [
  "g139/7g29/7g11/7g43/eg16/eefeg21/dg11/eeg31/effefeg15/6ff75f5g11/eg29/7fffffefefffffff",
  "cg13/7fffffffefffffefffffe7eg60/effeg18/ee7g17/effeg139/dg41/7g45/eg14/6efefdg19/dffff",
  "7ffffe6ffefffffff64g11/7ffffffffefffffffcfefeg31/dg71/dg31/7ff6g20/dg20/7ccg15/6effffe",
  "fefff7fdg16/df5dg10/eg29/7ff7ff6eg19/eefeff7ff7dg22/7fffdfdg14/67g29/eg11/cg11/efefffe",
  "g16/7g11/77g12/6effefffeg25/766feg11/dfffffffff7g11/7fff7e6ffffffeefffffff7g13/eeg23/e",
  "efffffff7g38/eg39/7g22/7fdg35/d7dffffffffdg125/dg12/6ffffdg20/efff5ffffe6g10/ddg252/6f",
  "ffffffffdg16/7fffeg25/7ff6effffffffdffdg25/7fffff"]

/-- Packed bitset 50 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask50 : Nat := sunMask% [
  "g267/dfeg30/effeffffffffeffffeg13/df7fff5f5g11/cg27/df7g29/7fffdfffefffffefcfffefeg11/",
  "dg39/eg11/eg41/eg169/7g30/7g17/7g28/dfcg17/dfeff7fffff6ffeg20/7ffffdg11/cfefefffffffdg",
  "23/dg71/dg31/5fffff7g17/5fffdg29/efffffeffffffeg16/dfffffdfddg10/cg29/7fffff6g20/eefef",
  "ffff7dg26/dfdg14/e7f6g51/efefffeg43/dffeffdeg27/6g23/7eg10/7fffff7fffeffeeg21/eeffeffe",
  "g62/eg42/7f7g22/dg35/d7dg147/6efff5fdg17/defff5fffffeg28/dg234/6efffdfffffdg20/eg20/d5",
  "ffffff6g44/"]

/-- Packed bitset 51 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask51 : Nat := sunMask% [
  "g115/dg25/dg125/dffdfffffffffefffffffdfefffffffffeffeffffffffeffefeg13/dfffffdfdg39/df",
  "ffffffffefffffffcg21/efffffefffdfeg12/dg17/dg59/dg12/dg225/eg25/dfcg17/dfeffffffffeg32",
  "/efffffffcfcfeg159/dg46/effffffdfffffffffdfffffdfddg46/eeg19/eefeg33/dfdg17/eg39/cg11/",
  "efefffeg67/dg10/efeg21/eeg15/efdfffffeeg28/eg18/eg46/eg240/dg14/dg20/efffdfffffeg11/df",
  "dg249/eefffdfffffdffdg13/dg25/dffffffefffffffffdffdg31/"]

/-- Packed bitset 52 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask52 : Nat := sunMask% [
  "g115/5g65/75g23/5dffff7g10/dg23/dg19/dffdg17/dg23/dg18/df7fffdf5g57/dg13/7g17/dff7g29/",
  "dg59/dfffffdffffffdg119/7g23/dg71/dg35/dg19/dffff7g16/7g29/dfdfffffffff5g23/dg71/dg119",
  "/dfffffdf5dg73/7ff7dg26/dfdg57/dg34/7g85/7fffffffff7f7fff7f7ffff7fffffdffff7g17/ddg64/",
  "7ffffffdg58/7fdg36/7dffffffffd5g127/dg39/5g269/77fffdfffffdg42/5g16/dffdg19/df5fff5f5f",
  "ff"]

/-- Packed bitset 53 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask53 : Nat := sunMask% [
  "76ff64fefffefffffffdff88f5ff60g10/1b74ff40ffffff7fff00g12/7dff28feff6ffffffff4ff6474ff",
  "0cfcff8846fff4fffffff5ffffc8fff840ffff72fff251fff1f0fff1ffffffdafff8ffffff6dfff0c8fff8",
  "f2ffffcffffc44fff451fff5c9fffaffffffeafffe55ff1fccffcc40ff28ffffff53ff1940ff08ffffff52",
  "ff08g19/3fffffdfffd44ff6c40fffeccffa8g108/6eff66eafffe5dff3fc8ffaaffffff48ffa2d9fffb4c",
  "ff6eg24/4fffefffff3f4cfff64cfff74cff26d9ffbb66ff5feaffff75fffff8ff9962ffb060fff071ff91",
  "60ff50ffffffeaff98ffffff69ff3f68ff1af2ff3f6ffff46cfff468ff34e8ff9a66ff6febffff75ff3fe8",
  "ff8f60ff2fffff8ff1ff1f6aff0fffffff63ff0fffffff69ff0ffffffff2ff2feeffffe4g10/e8ff8f6eff",
  "f4effffe5dffffcefffcc5fff441fff051fff140fff0ffffffc2fff8ffffff6bfff24cfff8f2ffff4dfff4",
  "46fff440fff4ceffffcfff54fffffe75ff1fe9ff98f1ff30c9ff9951ff9141ff94g18/7bff186dff1cf3ff",
  "3fcdfff44fff7641ff1cc9ff98cfffccfafffeffffbfdfff99c9ffa8c8ff9addff99ccff88g18/e9ff88c8",
  "fff8faffafccfffcffffffc8ff8cc8ff8846ff44fbffff55ff1feaffaac0ff2076ffe673ff3340ff00ffff",
  "ff4aff00ffffff69ff10c8ff88faffafffffffd5ff7540ff04f8fff8d7ff55g12/ccffecf4ff6444fff455",
  "ff554cff44ffffff46ff44ffffff6dff445dff5df7ff7f4ffff444ffe4fcffccffffff47ff44effffe55ff",
  "1fc9ff8841ff3041ff805bff11f1ff00g18/6dff0049ff08ffff3fffffffd5fff541ff84ffffff57ff55ee",
  "fffe7fff7fc8ff9850ff20ffffff51ff1340ff00ffffff62ff22g12/48ff09faff2fffffff44ff64f0ff0c",
  "c8ffc86ffff4effffe77fffffffff961fff070fff071fff160fff0g18/e9fff268fff8f2ffff6cfff466ff",
  "f46ffff4e8fffaeeff66eafffed5ffdfc8ff88cfff20d4ffcfdfff55e0ff00ffffffc2ff20ffffffebff02",
  "ccfffcf2ff2fccfff4c4ff6cc0ff04c8ff8856ff45fafffe55ff5ffaff8c5fff2050ff805fff1150ff80ff",
  "ffffdbff99fffffff9ff8858fff8faffafffffffd4ff6450ff04d8ff88f7ff77ffffffd5ffffd9ff99d1ff",
  "31d9ff99ffff11d1ff1g11/55fffffff9ff11ddff19f3ff3fddfff5f5ff75d1ff15d9ff99ceffecffffff5",
  "5ff1g13/44ff8057ff1166ff22fffffff6ff00ffffff6dff005dff19f6ff2feefff644ff644fff0cccffa8",
  "46ff44eafffe5fff1fc8ff8c40ff24f3fff553ff1540ff04ffffff43ff04g10/4448ff0cf2ff3f4cfff455",
  "ff75f9ff8cc9ff8c"]

/-- Packed bitset 54 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask54 : Nat := sunMask% [
  "feffeefeg14/b9fffff8g10/bbg16/89g16/baffffeffffffffeffecffffccfefffcg13/7g11/2fffff2ff",
  "f3f7fff1g29/bfffffafbfffffffffdf6fffefffff7g13/afffeg10/edfffff9fffffff7g51/df6fffcf2f",
  "ffffeffaag112/eefefffeffffbffffffag13/bfffbg40/bffffff7fffffffeffeffffffff7ff7g17/99f7",
  "fff1f7fff7ffff91g16/99g16/7bf7ff3ffffffdfffffdffffb5ffff9g17/7ffffffff7ffffffffdfffffd",
  "g14/7ff4g20/7g11/eg147/9f3fff8fbfffbf7g33/8fffffff3g17/bfffcfbfff8ffffeffbffffffffbfff",
  "ff99fffff9feffbfffffddg28/cdfffffbg11/dfffffffaff8dfaffabfffffffbffffffff9ffffffbfbfff",
  "9fffffffbffbbg13/bfffdg10/d9ffffbbfbffbg11/7dfbff9dfffffff7ff77g16/edf7fff4f7fffff7fff",
  "5g16/4dg16/7ff7ff7ffffff7f7fffcfffffcg11/6fffffff7ff1fffffc8fffff4f3ffd7fbfff9g28/c8g1",
  "0/7ffffffff7fffdf3ff94g29/cfffff1g28/ebg16/7bffff6g11/7dg10/ecg13/7fffffffff9fbfff8f2f",
  "ff3g31/bfffbfffffef3g11/7fffffffff4fafffafeff6efafffeffffdfffff89fffff8f6ffdg20/eff29g",
  "10/eefffffef3ff2ffffffff6ff6fffffeefeff88ffff67g16/8cg16/95g16/99g10/c8fffffaffffeg11/",
  "6cffff86ffffa8ffff7g17/d9g10/dbfffffbg16/5g11/d9g34/ddfeffeeg25/6fffff7g17/6ff4g20/7ff",
  "6ffffffff6ff6cfffffffeffeeg108/"]

/-- Packed bitset 55 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask55 : Nat := sunMask% [
  "fffffffeg50/eg23/effffffffefffeffffeffefffeg31/efff7g53/dg11/7g17/eg17/9fffffff7g51/df",
  "6fffcf6fffffefffeg119/effffbffffffag58/bg17/effffffff7g20/9ff7fffff7fff7ffff9g17/99g19",
  "/7ffbffffffdfffffdfffff5g22/7g23/dg38/7g161/bfffdfbfffbg35/dg29/dfbg11/bffffffffbfffff",
  "9bfffffbfeffbg65/eg14/bffffffffbffffffbfbfff9g25/bfffdg16/bbfbg165/5f3fff7fbg32/ccg23/",
  "df7ffd4g64/eg17/7fffff7g11/7g11/eg116/efffeg17/9f6g26/2g20/bffaffffffffeffefffffeefeff",
  "8dg130/dg12/bg22/dg12/bg34/dg32/6fffff7g17/6ff4g20/7ff6ffffffff6ff6cfffffffeffeeg108/"]

/-- Packed bitset 56 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask56 : Nat := sunMask% [
  "fefffefeg14/b9fffffag11/bg16/89g16/bg14/efffcfffffffefffcg13/7g11/3fffff2fff3f7fff9g29",
  "/bfffffbg11/df6fffefffff7g13/efffeg10/edfffff9g59/dfefffcfafffffefffag112/effefffeg11/",
  "ag17/bg55/effeg11/7g17/9g12/7fffff5g16/99g16/7bg11/dfffffdffffb5g22/7ffffffff7g14/dg20",
  "0/bfffdfbfffbg35/9g25/bfffdfffff9ffffeg11/bfffff9bfffffbfeffbfffffdg29/effffffbg22/ag2",
  "3/dffffffbfffff9g10/bbg17/dg10/d9g22/7dg13/7ff77g17/df7g11/7fff5g16/cg17/7g24/cg11/6g1",
  "6/c9fffffcf3fff7fbfff9g49/7fffdfbff94g35/9g28/ebg17/bg28/ecg13/7fffffffff9fbfff9f2fffb",
  "g31/bg23/7fffffffffefffffafeff6ffeg23/6g26/ag32/effefffffeffeffafffff77g16/9cg16/d7g16",
  "/b9g10/d8fffffbg22/96fffff8g22/ddg10/dg23/5g47/dffffffeg25/6fffff7g17/6ff5g32/6ff7efff",
  "ffffefffeg108/"]

/-- Packed bitset 57 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask57 : Nat := sunMask% [
  "fefffefeg11/dffabfffffag11/bg16/8bg13/dffbg14/cffeefffffffcffcee6g23/3fffff2fffbf1fffb",
  "g13/afffbffffffeffffaf8fffaffffffeffffee6fffed5ffffc9fffaffffffeefffefffffffcffcfeaffb",
  "afffffffbff9bg13/affcbg30/eeffeefefffefcfffag108/6fff6feafffefffffffaffbaffffffefffabf",
  "ffffbg42/7efffe6effffeeffeffbffbb7fff7ffbffff7ffffff9fffb7bffbb7dffff7dg20/9bffffff7bf",
  "ffff9ff1bg12/7fffff7dfffff9ffdff6ff6fffffff7fff7ffcffcff6ff7fffffcff5ff5g13/67ff4fffff",
  "ff6fff4g13/eeffffecg10/ecffcg122/dff5ff9ff9bf7ff3bd9ff9bf9ff9bg28/dbfdff3g13/7fffff55f",
  "fdfddffbbefffeg11/bfffff9bffffbbcdff9bfdff9bg24/efffefc8fffbffffffeeg10/ccffcffffffbg1",
  "3/dffdg37/dg11/7dff5g19/d5ff7f55ffdffffffff7ff7g17/eff7ff7e45ffff7dff5g14/7ff4fffffff7",
  "fff6e7fff7g12/e45ffeefdffcefffffff7ffeffffffff5ff9ff9ffcffbffbff1ff8ffbff9g50/5fffffdf",
  "fdffffffff7ff7g19/72ff3affffff71ff1bg13/affabg12/58ff9bg19/5ffeed8ffca7ffffeefffff77ff",
  "fffffffbebfffbf0fffbfbg28/e9ffff6efffeg12/77ffff7fffffedfffaeeff6feafffff7fffffaffbfef",
  "ffbff6ffeg19/eaffafffffffefff7feeg16/e6ffefeeffefeaffaf7eff6ffefffe5dff5ffeff8effffff5",
  "cff8fffff5bg12/dfff9bfffffffdffca5cfffag12/ddff7f7effeefcffaag13/7fffff9ff9ff3ff3ff9ff",
  "9g23/5g13/ddff7g14/5ffffd5ffffd9ff9ffefffefffffff5g17/4g23/6fffbg11/ag13/efffef6fffeff",
  "fffefcfffaf6ff7eebfffeffff3ff9ff8eeaffbfffffff73ff1g13/43g14/4ef8fffeffffffeefffe55ff7",
  "ffdffcfd9ff9f"]

/-- Packed bitset 58 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask58 : Nat := sunMask% [
  "fefffeg23/eg28/dg32/efffefffffffefffeg25/7g11/7g39/eg11/ee6fffef7ffffcg11/eeg82/eefffe",
  "fffffffefffeg108/6fffffeefffeg73/efffe7fffffeg15/7g53/dg47/dff7ff7g11/7ffffffff7ff7g11",
  "/dg13/efffdg31/eg11/eg138/7ffffdg65/dg11/eg29/efffffffffdg43/eeg38/dg53/dg23/7g14/7ff7",
  "g20/7ff7g29/5g12/e7fff7g12/eg11/eg22/dg14/7ffdfffffdg50/7ffffffffdg31/7eff7efffffff7ff",
  "5g14/eg46/deffde7ffffeeffffff7g10/effffff6g40/7ffffeg12/77g10/effffeeeff7feefffff7g10/",
  "effffff6g22/eg11/eg23/e6ffffefffffeeffffffff7g35/5g13/dg15/defffffeg12/dg10/efffffeg34",
  "/dg67/dfffdffefffeg25/6g23/6g15/eg13/efffef6fffefffffffefffeg108/"]

/-- Packed bitset 59 in the quad geo1r03pos y certificate. -/
noncomputable def certificateQuadGeo1R03PosYMask59 : Nat := sunMask% [
  "fefffeg23/eg28/dg44/efffee6g23/7g11/7g28/effffefeg10/efffffeefffedfffffcg11/eeg16/efff",
  "feg10/dg49/eefffefffffefefffeg108/6fffffeffffeg73/efffe6fffffefffeg38/dfffffdg65/dffdf",
  "f7g10/7g12/7g11/5ffdg17/dfffffff6fffdg13/efffffedg10/edffdg122/dg11/7ffffddg64/dffffff",
  "dffffeg29/eg42/eg10/eg39/dg92/7g23/7fffe67ffff7dffdg14/7ffdfffffff7fffee7g16/eg10/ceg1",
  "9/dffdg14/5ffdfffffdg50/dffffffffdg31/7efffeffffff77ffdg62/effceg12/7g18/5g35/dg22/7g1",
  "2/dg119/effff7g17/dcffffffffdg13/dg12/dffcf7g17/ddg47/dffdg67/ddffdffefffefffffff5g17/",
  "4g23/7g15/eg13/efffefefffefffffefcfffef6g23/eg10/77g16/57g17/eg10/eeffff5dg10/ddffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R03PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R03PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R03PosYMask2
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := (sunMask% ["g2160/"])
private noncomputable def m5 : Nat := certificateQuadGeo1R03PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo1R03PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo1R03PosYMask5
private noncomputable def m8 : Nat := (sunMask% ["g2160/"])
private noncomputable def m9 : Nat := certificateQuadGeo1R03PosYMask6
private noncomputable def m10 : Nat := certificateQuadGeo1R03PosYMask7
private noncomputable def m11 : Nat := certificateQuadGeo1R03PosYMask8
private noncomputable def m12 : Nat := certificateQuadGeo1R03PosYMask9
private noncomputable def m13 : Nat := certificateQuadGeo1R03PosYMask10
private noncomputable def m14 : Nat := certificateQuadGeo1R03PosYMask11
private noncomputable def m15 : Nat := certificateQuadGeo1R03PosYMask12
private noncomputable def m16 : Nat := certificateQuadGeo1R03PosYMask13
private noncomputable def m17 : Nat := certificateQuadGeo1R03PosYMask14
private noncomputable def m18 : Nat := certificateQuadGeo1R03PosYMask15
private noncomputable def m19 : Nat := certificateQuadGeo1R03PosYMask16
private noncomputable def m20 : Nat := certificateQuadGeo1R03PosYMask17
private noncomputable def m21 : Nat := certificateQuadGeo1R03PosYMask18
private noncomputable def m22 : Nat := certificateQuadGeo1R03PosYMask19
private noncomputable def m22c0 : Nat := certificateQuadGeo1R03PosYMask20
private noncomputable def m23 : Nat := certificateQuadGeo1R03PosYMask21
private noncomputable def m24 : Nat := certificateQuadGeo1R03PosYMask22
private noncomputable def m25 : Nat := certificateQuadGeo1R03PosYMask23
private noncomputable def m26 : Nat := certificateQuadGeo1R03PosYMask24
private noncomputable def m27 : Nat := certificateQuadGeo1R03PosYMask25
private noncomputable def m28 : Nat := certificateQuadGeo1R03PosYMask26
private noncomputable def m29 : Nat := certificateQuadGeo1R03PosYMask27
private noncomputable def m30 : Nat := certificateQuadGeo1R03PosYMask28
private noncomputable def m31 : Nat := certificateQuadGeo1R03PosYMask29
private noncomputable def m32 : Nat := certificateQuadGeo1R03PosYMask30
private noncomputable def m33 : Nat := certificateQuadGeo1R03PosYMask31
private noncomputable def m34 : Nat := certificateQuadGeo1R03PosYMask32
private noncomputable def m35 : Nat := certificateQuadGeo1R03PosYMask33
private noncomputable def m36 : Nat := certificateQuadGeo1R03PosYMask34
private noncomputable def m37 : Nat := certificateQuadGeo1R03PosYMask35
private noncomputable def m38 : Nat := certificateQuadGeo1R03PosYMask36
private noncomputable def m39 : Nat := certificateQuadGeo1R03PosYMask37
private noncomputable def m40 : Nat := certificateQuadGeo1R03PosYMask38
private noncomputable def m41 : Nat := certificateQuadGeo1R03PosYMask39
private noncomputable def m42 : Nat := certificateQuadGeo1R03PosYMask40
private noncomputable def m43 : Nat := certificateQuadGeo1R03PosYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo1R03PosYMask42
private noncomputable def m44 : Nat := certificateQuadGeo1R03PosYMask43
private noncomputable def m45 : Nat := certificateQuadGeo1R03PosYMask44
private noncomputable def m46 : Nat := certificateQuadGeo1R03PosYMask45
private noncomputable def m47 : Nat := certificateQuadGeo1R03PosYMask46
private noncomputable def m48 : Nat := certificateQuadGeo1R03PosYMask47
private noncomputable def m49 : Nat := certificateQuadGeo1R03PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo1R03PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo1R03PosYMask50
private noncomputable def m52 : Nat := certificateQuadGeo1R03PosYMask51
private noncomputable def m53 : Nat := certificateQuadGeo1R03PosYMask52
private noncomputable def m54 : Nat := (sunMask% ["g2160/"])
private noncomputable def m55 : Nat := (sunMask% ["g2160/"])
private noncomputable def m56 : Nat := certificateQuadGeo1R03PosYMask53
private noncomputable def m57 : Nat := certificateQuadGeo1R03PosYMask54
private noncomputable def m58 : Nat := certificateQuadGeo1R03PosYMask55
private noncomputable def m59 : Nat := certificateQuadGeo1R03PosYMask56
private noncomputable def m60 : Nat := (sunMask% ["g2160/"])
private noncomputable def m61 : Nat := (sunMask% ["g2160/"])
private noncomputable def m62 : Nat := certificateQuadGeo1R03PosYMask57
private noncomputable def m63 : Nat := certificateQuadGeo1R03PosYMask58
private noncomputable def m64 : Nat := certificateQuadGeo1R03PosYMask59
private noncomputable def m65 : Nat := (sunMask% ["g2160/"])
private noncomputable def m66 : Nat := (sunMask% ["g2160/"])
private noncomputable def m67 : Nat := (sunMask% ["g2160/"])
private noncomputable def m68 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [54011, 19406, 60427, 134138, 55424, 81624, 30768, 17315, 96620, 80637, 78901, 5794, 46136,
    71894, 339, 46078, 33908, 50849, 29784, 13831, 84965, 295, 153729, 90891, 108897, 125405,
    39789, 181600, 19813, 87158, 1159, 19944, 19719, 66078, 54812, 50430, 14505, 30894, 134955,
    20064, 6409, 165644, 61137, 19756, 50923, 34478, 115491, 87267, 24294, 56117, 158020, 61234,
    24350, 31926, 34482, 167844, 90575, 129872, 137061, 195800, 171869, 87259, 6655, 87194,
    101307, 185988, 153220, 78143, 97695, 34448, 91592, 22495, 135967, 164700, 18027, 119152,
    130866, 162873, 61226, 6039, 14236, 25903, 148992, 119044, 33285, 61317, 105205, 46463, 34549,
    46533, 52884, 5886, 35012, 174786, 105257, 96768, 63338, 178447, 90653, 170726, 81480, 80297,
    60909, 18969, 78847, 72520, 54845, 143656, 147987, 135676, 7023, 7207, 166548, 68864, 32010,
    32840, 86189, 78283, 22819, 33448, 17780, 26458, 25317, 81972, 121656, 66132, 87508, 171683,
    121814, 7482, 30006, 51657, 127312, 96871, 158500, 30138, 66111, 126933, 168889, 32828,
    145968, 145302, 150445, 35755, 102174, 34937, 17824, 171978, 113961, 73181, 122870, 14628,
    14648, 111570, 25303, 35258, 20269, 148016, 137613, 77312, 63918, 78209, 139398, 68948,
    122936, 176132, 102298, 95329, 51450, 148982, 98278, 115890, 14853, 90682, 32543, 122311,
    26932, 105791, 57224, 30399, 134813, 193432, 77464, 170835, 22191, 187471, 8932, 77535, 7072,
    115655, 41658, 69117, 171720, 122267, 73196, 15730, 62173, 125986, 87531, 114166, 82263,
    35975, 3074, 145050, 118895, 114202, 126024, 165416, 115971, 41807, 207771, 155875, 69236,
    175601, 2147, 99113, 87667, 150845, 41346, 98781, 209055, 51476, 51898, 186747, 15382, 68109,
    49949, 113922, 8838, 73575, 139941, 104694, 134322, 98917, 61547, 51245, 8901, 68112, 87045,
    120148, 48067, 61567, 109050, 73907, 57437, 155739, 137442, 61591, 86845, 8212, 9018, 35926,
    131677, 51690, 150598, 56776, 79425, 57339, 103994, 63995, 3151, 101585, 101836, 27214,
    163146, 41311, 105998, 153851, 26819, 80340, 188299, 63687, 73026, 51867, 115909, 56918,
    87733, 68182, 188944, 210473, 197068, 23692, 145473, 155943, 208461, 165831, 106148, 181812,
    126271, 21833, 91803, 106200, 210490, 122079, 199123, 210505, 210521, 181896, 88069, 177473,
    210535, 42639, 210556, 177513, 10059, 169241, 151161, 27833, 209132, 99335, 210572, 159112,
    88187, 210581, 210597, 201010, 83016, 70001, 210620, 166789, 210629, 189979, 106434, 210641,
    88272, 70068, 146500, 132430, 181268, 191795, 203947, 193594, 202514, 120329, 54290, 99692,
    208570, 203981, 85987, 166930, 73981, 57961, 55257, 132578, 171318, 114999, 194562, 190789,
    180511, 210273, 132619, 209257, 163558, 90266, 155120, 148127, 36741, 164955, 119338, 149757,
    151559, 185151, 85264, 160020, 163627, 138351, 126538, 146751, 210656, 183368, 28233, 182195,
    127368, 93732, 191556, 156382, 174512, 190591, 208353, 88710, 160206, 138462, 124847, 210686,
    142683, 194635, 170871, 210703, 116948, 184695, 85320, 210717, 116970, 210725, 127626, 204413,
    210751, 178883, 186907, 178902, 141326, 118410, 50108, 186941, 141359, 188416, 175111, 210760,
    151838, 154798, 174550, 4736, 182279, 107249, 119116, 162156, 95065, 74768, 185441, 188436,
    100127, 208785, 50781, 170308, 140221, 144360, 184301, 65037, 140602, 120585, 65123, 81143,
    210781, 65197, 201788, 190410, 196322, 62344, 185718, 144799, 210792, 182816, 210807, 170437,
    65325, 202907, 68403, 210827, 196407, 210837]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [76200, 181553, 118679, 52779, 210859, 197837, 210878, 84761, 210887, 108488, 152884, 13268,
    45745, 13287, 175416, 180948, 29556, 113679, 129497, 210906, 84861, 181287, 117983, 134077,
    118013, 17014, 59448, 118050, 199691, 157394, 182934, 118094, 18667]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [134819, 61765, 136489, 30712, 17176, 17145, 50876, 18774, 33686, 38768, 18797, 50359, 25465,
    21905, 22298, 5643, 59591, 180222, 19363, 142, 31562, 141521, 154604, 136947, 46212, 5538,
    25191, 25483, 134215, 130527, 50845, 56015, 153727, 39726, 21613, 17281, 61008, 183765, 14058,
    139251, 90062, 55786, 38923, 68619, 188875, 60870, 111460, 76569, 51136, 145740, 61066, 34505,
    1257, 71815, 81675, 38845, 150183, 1221, 62695, 124982, 22587, 19857, 39517, 86119, 95226,
    70775, 67779, 96558, 34596, 21661, 149152, 158040, 14039, 706, 25834, 61381, 92322, 6054,
    1072, 5842, 49360, 50954, 114812, 113805, 53362, 39500, 56087, 131121, 54395, 53161, 76557,
    34409, 18816, 1015, 62421, 38889, 49486, 68700, 49727, 72329, 6534, 62868, 66045, 18048,
    56351, 82018, 135118, 135262, 76786, 204218, 39993, 80267, 92397, 63055, 26687, 130602, 93112,
    102343, 130837, 854, 14282, 34417, 13940, 5998, 34526, 137016, 47173, 46316, 20087, 141803,
    2381, 15041, 125656, 8286, 47386, 121551, 85045, 114745, 102211, 35244, 82152, 70965, 120067,
    166747, 92843, 109232, 3041, 23831, 150621, 1932, 137498, 149576, 154964, 1980, 15290, 20354,
    20870, 124755, 163080, 161228, 99095, 33604, 95583, 15854, 145937, 40780, 126152, 73468,
    97236, 73480, 91389, 134489, 85236, 114257, 64317, 9658, 159701, 131932, 206210, 69526,
    210329, 179395, 203529, 99252, 190754, 203549, 158108, 168822, 210922, 156244, 130173, 172377,
    176164, 151446, 58013, 158824, 86108, 132626, 86312, 205960, 193872, 108116, 84453, 71338,
    179172, 171021, 178070, 210933, 45554, 179271, 68445, 29457, 117865, 207799, 25102, 181582,
    202424]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [5502]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [5502]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [21532, 17111, 19390, 38713, 134833, 31726, 46008, 110181, 33869, 127217, 19411, 38812, 31524,
    84988, 96930, 34344, 130816, 62838, 9114, 146015, 19580, 54645, 54355, 6026, 19639, 598,
    90557, 126140, 56616, 68888, 63514, 64047, 105579, 99316, 210956, 50663, 143329]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [17111, 19390, 29749, 110144, 19450, 19411, 17446, 31726, 38812, 31524, 46008, 33869, 189691,
    84988, 34259, 33898, 54355, 34344, 71377, 61338, 144724, 122299, 19580, 86542, 54645, 96930,
    6026, 26297, 126140, 17664, 20631, 68888, 146015, 63514, 82404, 153298, 47620, 49987, 163211,
    207149, 99316, 28142, 157320]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [134819, 38713, 30712, 17176, 140027, 46008, 21532, 114673, 50876, 134167, 18774, 17300, 49282,
    38753, 142, 25465, 23954, 59591, 134833, 31562, 25483, 55414, 25191, 134215, 17938, 154604,
    50901, 17281, 14058, 50845, 13933, 61066, 38845, 56015, 24232, 230, 111485, 39726, 38923,
    49692, 95232, 118974, 127935, 598, 110181, 76569, 49727, 155336, 60547, 62838, 86147, 145740,
    1257, 25822, 119083, 8270, 81675, 55786, 46389, 1221, 103769, 49486, 26093, 18933, 50954,
    34304, 40024, 76557, 46724, 34505, 68700, 1266, 130816, 198851, 19693, 168488, 62868, 56087,
    39517, 135262, 47464, 34409, 21598, 79987, 56351, 154648, 175455, 54630, 59663, 178178, 26261,
    7581, 19072, 162967, 126140, 86758, 47852, 59960, 98864, 50526, 39682, 130837, 113844, 19730,
    59664, 39079, 76752, 706, 20087, 26107, 68740, 67729, 76812, 210965, 40652, 35846, 47386,
    150722, 120067, 166747, 111987, 145393, 3041, 109275, 68015, 150621, 1932, 73324, 154692,
    153815, 140127, 112269, 53500, 30228, 36178, 161228, 47497, 8673, 33604, 169058, 51837,
    197146, 67319, 18243, 105559, 105579, 114257, 41542, 64317, 96097, 57242, 63778, 9658, 106072,
    208423, 57549, 159097, 179395, 142158, 198555, 42516, 125425, 191449, 158108, 198905, 210991,
    168822, 210922, 186796, 130173, 145553, 148107, 172377, 176164, 58013, 192116, 132626, 144565,
    136698, 116824, 16345, 179684, 55359, 48523, 130496, 48530, 117115, 172560, 187200, 177936,
    52726, 191849, 84453, 208645, 143329, 117672, 210997, 207382]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat := [5502]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [50295, 49179, 22572, 46122, 5538, 13901, 25570, 31687, 29925, 60449, 188875, 915, 95476, 39539,
    34035, 80511, 162880, 14193, 103925, 815, 71553, 5842, 19857, 76734, 73163, 51744, 96844,
    1032, 62899, 47173, 95274, 85093, 101410, 66045, 26555, 23649, 122906, 85045, 82152, 131685,
    168558, 149540, 35474, 41245, 35559, 69260, 142022, 3169, 90977, 49888, 98343, 151276, 156296,
    163604, 127614, 186959, 170377, 60356, 195058, 70524, 16929, 202424]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [49179, 38812, 13901, 19411, 25570, 31687, 22587, 6474, 815, 29925, 94650, 39850, 150163, 33869,
    39539, 80511, 103925, 51744, 130758, 162880, 14193, 92629, 182976, 136613, 14113, 71553,
    62899, 46316, 95274, 101410, 26555, 41241, 64047, 87573, 164910, 42180, 82320, 69260, 126152,
    90977, 49888, 54421, 98343, 32554, 185126, 163604, 186959, 170377, 211021, 195058, 70525,
    139175, 202424]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [61765, 136489, 22298, 49179, 18797, 38812, 180222, 5538, 19411, 31687, 61008, 13901, 183765,
    153727, 22587, 141521, 33869, 21613, 95226, 70775, 34344, 188875, 94650, 39850, 18048, 130758,
    62421, 134345, 5842, 6026, 149152, 113805, 14039, 39500, 61381, 53161, 21905, 92322, 1233,
    14282, 5998, 1032, 34596, 46316, 19857, 25834, 176730, 171142, 114745, 102211, 98212, 82152,
    112000, 64047, 142022, 131932, 210329, 203529, 204263, 203549, 185126, 86312, 171021, 70525,
    181582, 202424]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [38713, 19390, 30712, 49179, 17154, 46008, 21532, 114673, 134167, 38753, 49282, 38812, 17938,
    31562, 19411, 134833, 86119, 134215, 145740, 14058, 33869, 19580, 154604, 1257, 18001, 195226,
    31687, 18933, 230, 54645, 150057, 38923, 34346, 127217, 111485, 178406, 52827, 110181, 24232,
    5998, 54355, 168977, 46389, 22444, 103771, 134345, 59664, 39539, 22587, 39726, 113805, 39850,
    19072, 130269, 8270, 323, 14282, 34409, 49486, 29925, 19639, 19650, 130889, 34150, 34505,
    52519, 59626, 63131, 68740, 56202, 102043, 15193, 46476, 6026, 130816, 25834, 25265, 21598,
    141702, 49758, 59880, 103925, 126979, 67865, 171142, 53487, 31914, 1233, 97644, 207116, 49316,
    175455, 126140, 85904, 86632, 120067, 90170, 91745, 35986, 68937, 73324, 192098, 64047, 40757,
    69272, 105579, 114257, 181010, 48049, 33322, 14113, 113844, 46316, 70821, 67766, 51161, 40365,
    97950, 72607, 109057, 7125, 61919, 158377, 91361, 140127, 112284, 15273, 126054, 174842,
    82320, 51837, 69015, 126152, 69055, 195428, 127426, 19013, 54421, 63778, 166696, 77475, 2909,
    20038, 52586, 139971, 155859, 77495, 169004, 54457, 197164, 137690, 196866, 196936, 159097,
    179395, 159788, 128287, 195907, 132201, 211028, 211048, 42880, 146493, 10355, 182042, 10502,
    16193, 73955, 165300, 180520, 211065, 127257, 211084, 127350, 192018, 104142, 104873, 102861,
    187186, 48523, 151854, 179917, 66786, 143329, 154239, 12720, 133840, 117672, 45634, 117865,
    207799, 209459, 117915, 139175, 202424, 45875, 200735]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [134819, 61765, 22298, 17111, 18774, 29813, 21905, 13933, 25191, 25483, 141521, 180222, 61008,
    148440, 95232, 65924, 122152, 76569, 38845, 49692, 108884, 56015, 51136, 76557, 61066, 95226,
    68700, 34596, 62838, 1689, 26261, 50876, 50845, 130758, 150183, 50373, 60547, 188875, 139266,
    39517, 67804, 171948, 53161, 92322, 130837, 79131, 76752, 199040, 49727, 14039, 19857, 66045,
    56351, 178178, 122642, 67729, 32748, 85881, 114745, 183126, 166747, 112000, 47871, 2652,
    154692, 9200, 36505, 53500, 35595, 33604, 47620, 80584, 184474, 42261, 206210, 57549, 165234,
    204263, 203549, 158108, 168822, 50663, 179563, 106791, 123345, 130173, 58013, 156351, 158822,
    71338, 129342, 157277, 181582, 164618]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [134819, 17111, 49633, 18774, 25422, 29813, 13933, 17281, 25191, 50901, 97369, 79092, 122152,
    95232, 81675, 130758, 38845, 59852, 56015, 149950, 26093, 148448, 76569, 6474, 50876, 50845,
    61066, 150183, 68700, 49692, 54601, 118974, 86147, 19693, 39517, 40024, 1266, 60547, 61084,
    119083, 26261, 40652, 105459, 53500, 76557, 61311, 71553, 62899, 76752, 79987, 56351, 178178,
    35040, 76812, 102070, 20226, 9515, 47871, 154692, 112269, 41241, 87573, 35595, 161228, 47497,
    69260, 49888, 166149, 50526, 32558, 142158, 125425, 123345, 130173, 146699, 156351, 158822,
    33046, 179684, 55359, 177936, 65091, 203637, 76187]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [54025, 22298, 17111, 25422, 23954, 13933, 79092, 153720, 61112, 122152, 130758, 136429, 95218,
    59852, 24243, 1266, 34596, 148448, 149950, 6711, 125748, 50876, 47158, 49692, 86589, 53280,
    137025, 51136, 86147, 173982, 50470, 101670, 26261, 105459, 7090, 25212, 62430, 1070, 38910,
    61084, 119083, 76712, 1689, 15580, 32748, 26466, 47620, 181720, 86275, 79131, 124175, 199040,
    33435, 174819, 56559, 40653, 9515, 73691, 47871, 140108, 36505, 173571, 47497, 164910, 69260,
    127408, 134471, 171114, 73888, 80584, 47639, 111611, 103452, 169212, 142158, 10091, 70087,
    50663, 203786, 166907, 146699, 148159, 43733, 128895, 198633, 133025, 208978, 129342, 76187,
    195065, 170448, 181582]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [33651, 45999, 61765, 17111, 22298, 130772, 25191, 180222, 79092, 61112, 65924, 31726, 148440,
    25483, 61008, 14301, 137025, 108884, 149950, 61066, 25625, 206487, 173982, 50876, 130758,
    34596, 86589, 101670, 95226, 92322, 59852, 127405, 184683, 124175, 139266, 67804, 96883,
    85881, 114745, 102211, 53161, 181720, 169072, 50373, 34533, 68700, 148338, 199040, 66045,
    6711, 18048, 141779, 1689, 165204, 32748, 40653, 183126, 112000, 202939, 73691, 47871, 2652,
    122299, 51933, 47620, 80584, 68605, 111611, 97854, 134557, 86275, 70087, 50663, 211096, 28028,
    203786, 211107, 93612, 156351, 147492, 129342, 181582]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [19390, 30712, 17111, 61765, 17154, 46008, 50876, 13874, 134167, 21905, 50359, 22298, 38812,
    31562, 19411, 25483, 46212, 141521, 180222, 134215, 25193, 130772, 17446, 65924, 61008, 38923,
    61066, 31726, 108884, 31524, 6064, 96558, 34344, 24232, 86119, 97644, 54355, 101489, 51136,
    33869, 130758, 84988, 1257, 18001, 25625, 86589, 188875, 113805, 137025, 148440, 60870,
    135073, 412, 81651, 39726, 71815, 19580, 19428, 323, 6054, 62947, 139266, 14039, 34150, 21613,
    54645, 134345, 129904, 22587, 19658, 53362, 59626, 50970, 114745, 92322, 14113, 1233, 34409,
    49360, 114812, 127405, 19857, 25834, 101670, 171948, 204218, 102211, 130527, 86542, 95226,
    150183, 130837, 50373, 68700, 34596, 76752, 184683, 149152, 51061, 104633, 6534, 66045, 96883,
    135118, 1689, 76786, 154315, 35061, 19072, 98027, 17664, 171142, 15193, 53161, 31914, 61311,
    59644, 6026, 19639, 199040, 51161, 168488, 62868, 18048, 31307, 40365, 49758, 92518, 165204,
    126140, 34835, 104762, 80777, 63847, 20631, 68888, 9114, 53487, 63514, 64047, 93112, 122299,
    20973, 181720, 158779, 2909, 36269, 134557, 98488, 33322, 137427, 81188, 49316, 1050, 22041,
    21598, 131121, 141702, 87431, 122642, 26297, 72607, 7125, 99004, 85904, 183126, 63395, 53461,
    140762, 166747, 92843, 24596, 15789, 90170, 202939, 2572, 1932, 60619, 35595, 164889, 77100,
    41898, 104013, 141950, 73515, 195428, 105579, 47620, 47131, 80584, 17686, 97854, 18322, 48049,
    66607, 60141, 169072, 86252, 86275, 98538, 184474, 60781, 131932, 206210, 179395, 130314,
    198700, 211028, 53760, 187594, 158108, 42880, 50663, 205218, 211096, 48280, 28028, 203786,
    211107, 10502, 179563, 16193, 142455, 28142, 127141, 86108, 211084, 211134, 195195, 74878,
    204696, 147492, 66786, 121136, 171021, 178070, 111368, 147656, 152846, 117819, 198990, 207799,
    157277, 181582, 202424, 49135]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [33651, 45999, 32672, 136489, 17145, 142, 59591, 110144, 19363, 29749, 5538, 62856, 76569,
    61381, 17281, 154604, 81183, 62421, 56015, 94692, 134148, 38845, 14934, 96850, 1072, 111460,
    155377, 68619, 168977, 56351, 42088, 121551, 115801, 145740, 76557, 1221, 80686, 137016,
    47173, 14368, 477, 97446, 72329, 80267, 67449, 31871, 35244, 140279, 120067, 153298, 85236,
    196876, 211140, 151446, 119015, 74024, 129981, 58013, 78535, 158824, 148808, 117865, 208660,
    139198]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [21532, 136489, 17145, 142, 19363, 5538, 59591, 29813, 134833, 81183, 50845, 17938, 62856,
    17281, 1221, 49486, 110181, 76569, 130889, 154604, 136947, 56015, 94692, 145740, 81675, 38845,
    155377, 168977, 72329, 56351, 56616, 36505, 76557, 80686, 130816, 49727, 25265, 39517, 14602,
    63131, 56202, 90557, 125656, 92397, 31871, 35244, 120067, 85950, 137498, 20354, 51837, 85236,
    114257, 155704, 57549, 165234, 168822, 48416, 58013, 158824, 148808, 168033, 117865]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33651, 45999, 142, 5538, 134148, 17938, 14934, 168977, 130889, 154604, 96850, 5947, 124175,
    149950, 6336, 175543, 49486, 34533, 39539, 148338, 39434, 86632, 115801, 68937, 31265, 18816,
    31687, 38910, 14368, 79131, 477, 141779, 14602, 63131, 67750, 56202, 120067, 73324, 68605,
    155704, 20038, 20471, 97040, 165234, 119015, 129981, 36864, 97164, 168033, 45265, 25046,
    129340, 117865, 208660, 117915, 105140, 139246]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [134824, 33651, 45999, 17145, 92219, 59591, 110144, 29749, 19363, 125301, 5538, 60500, 105243,
    14934, 96850, 1072, 34533, 1585, 72135, 68619, 72329, 42088, 154344, 47851, 31265, 20061,
    62041, 80686, 14368, 39539, 6192, 141779, 90557, 105368, 135704, 115801, 61816, 196876, 57549,
    123308, 119015, 129981, 154439, 78535, 190654, 148808, 75991, 211161, 25046, 208660, 164618,
    70622]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [60427, 49179, 21953, 31245, 49282, 18774, 13884, 114673, 17938, 17281, 134215, 30782, 17315,
    5643, 154604, 65873, 46179, 55637, 25493, 144081, 46389, 70706, 52495, 17437, 13933, 14058,
    81675, 84965, 136429, 6039, 25212, 46463, 134408, 72097, 29925, 34597, 130816, 49692, 54645,
    113844, 34456, 122152, 25822, 97369, 90891, 122794, 6250, 168977, 19658, 31980, 31687, 103769,
    67766, 14505, 165644, 125748, 86701, 17569, 34206, 79987, 18933, 71512, 131084, 54576, 87271,
    161547, 85832, 80550, 51131, 31914, 854, 31926, 110181, 6227, 178406, 119083, 86509, 34505,
    17733, 92318, 21988, 162873, 22804, 129872, 103700, 167844, 22333, 62568, 34304, 46476, 86147,
    31635, 6474, 17638, 21598, 50923, 34478, 6678, 92629, 15580, 81480, 8270, 186411, 1444, 91529,
    129936, 35846, 18149, 56351, 125795, 7520, 59663, 68740, 168889, 26261, 90653, 96132, 56202,
    19072, 162967, 126140, 87408, 126979, 98686, 121656, 51657, 127312, 26687, 109057, 68839,
    7125, 35244, 20226, 54126, 87427, 40035, 114692, 98554, 111570, 131344, 35779, 56486, 119637,
    153265, 119596, 17824, 77022, 135322, 31878, 72681, 86632, 182976, 47871, 35975, 22986, 51744,
    207752, 15314, 169058, 98767, 131480, 109327, 73828, 79552, 98917, 49758, 104560, 96690,
    14714, 166382, 148684, 109005, 121637, 24407, 96828, 15639, 101771, 188902, 120051, 85950,
    109232, 110359, 56798, 112026, 20315, 73696, 119864, 73324, 140108, 166577, 60619, 112284,
    41820, 36505, 105981, 21673, 153851, 175601, 8700, 15855, 164795, 82416, 90977, 51476, 40833,
    87703, 64199, 27258, 150888, 98343, 136613, 137566, 104694, 57242, 70904, 140841, 9431, 36229,
    20038, 73621, 106041, 154354, 15251, 81297, 42126, 8485, 69174, 145455, 140127, 15273, 36483,
    120908, 71850, 41241, 26783, 87573, 9251, 2134, 69260, 40757, 51454, 70999, 95352, 73030,
    14853, 49888, 127426, 18277, 114752, 64216, 166149, 98384, 98448, 63737, 136845, 32554, 47635,
    51245, 8901, 77475, 2909, 8212, 46702, 63918, 68937, 141254, 30201, 71744, 129952, 30307,
    9304, 120141, 105579, 102437, 98477, 62184, 166706, 109389, 188944, 106072, 196767, 188960,
    187540, 166764, 142158, 123093, 128287, 64555, 211180, 64633, 127460, 191380, 99243, 55135,
    104083, 126308, 198208, 10041, 116279, 69892, 184765, 172180, 187618, 198905, 88181, 178619,
    186117, 210991, 189984, 211197, 191463, 53796, 183969, 55190, 194518, 155109, 99648, 61656,
    116501, 203947, 211200, 123277, 194556, 3901, 53080, 187701, 73955, 73981, 128750, 57940,
    55257, 171318, 194562, 132619, 180512, 211065, 151519, 211224, 58018, 74094, 138319, 185126,
    126518, 116733, 146699, 128047, 192116, 4046, 211240, 48446, 28220, 167040, 109628, 80835,
    144391, 116767, 183592, 144565, 93740, 116824, 211256, 43683, 10908, 88710, 86742, 138462,
    211269, 160211, 211287, 80900, 194635, 43842, 132897, 16382, 127626, 184853, 169687, 43976,
    172557, 205798, 130496, 141359, 173653, 148415, 188416, 173868, 74640, 151838, 83625, 211308,
    99975, 77635, 44102, 158945, 58333, 211314, 151907, 124868, 211330, 74935, 176327, 11646,
    211346, 21357, 211369, 142936, 211381, 146982, 58568, 203613, 168150, 211398, 11852, 75190,
    211421, 147035, 58610, 11875, 167429, 94334, 92127, 134978, 117301, 138783, 157962, 200060,
    48819, 123800, 124891, 53976, 211439, 184271, 12131, 211446, 189275, 5327, 173873, 211462,
    130684, 123832, 90446, 18519, 211487, 133551, 75581, 211503, 125738, 211516, 75650, 78697]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [206672, 65091, 65123, 133771, 123999, 211521, 113468, 167570, 199928, 139776, 208629, 211021,
    167589, 121138, 199779, 157032, 152546, 138964, 144697, 143329, 12708, 120641, 182816, 45339,
    117672, 12796, 185780, 193971, 211538, 147578, 66891, 65449, 66914, 126768, 78716, 160970,
    211553, 76173, 81445, 161001, 181553, 197088, 133971, 197837, 211568, 162564, 184365, 211591,
    195569, 148600, 170955, 67183, 45634, 174360, 113611, 59347, 68459, 13268, 65739, 13287,
    174385, 140484, 108620, 68478, 201911, 120772, 211607, 16973, 171515, 62362, 118013, 76371,
    49149, 200735, 208275, 211625, 101110, 199691, 128073, 25112, 171852, 188070, 108804, 124151,
    180995, 191728, 211634]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [54011, 134819, 140027, 134138, 17176, 19406, 21532, 46008, 38713, 25422, 23954, 134167, 25191,
    25465, 46136, 50876, 17300, 13901, 31562, 153729, 22572, 71896, 33908, 339, 134833, 96620,
    50901, 38845, 25570, 145740, 54686, 230, 54617, 14330, 39726, 25538, 18851, 95232, 162880,
    56015, 19756, 78156, 96844, 20064, 24232, 50845, 80511, 171678, 195800, 61066, 39682, 24350,
    1159, 26093, 23551, 5886, 50954, 94650, 6655, 61226, 14113, 33530, 54354, 25973, 171869,
    158020, 22495, 54110, 97695, 14236, 19944, 54812, 62899, 1266, 76752, 137061, 706, 101307,
    39517, 175455, 63338, 34409, 87158, 19730, 71553, 38923, 97668, 25918, 95274, 30894, 150199,
    19693, 61234, 96871, 7207, 7581, 114074, 40133, 143656, 26555, 76812, 210965, 72720, 23649,
    27057, 68948, 19813, 46724, 105205, 49486, 49443, 52596, 26107, 54630, 32010, 30006, 115655,
    41658, 69117, 155531, 120067, 41766, 154692, 136511, 164910, 82320, 71009, 131555, 105559,
    98859, 18027, 60547, 101684, 192186, 103925, 25303, 122906, 131677, 59960, 63892, 131685,
    91736, 145393, 150621, 1932, 165416, 63535, 112269, 35474, 144742, 130009, 26813, 195259,
    36178, 155875, 161228, 26819, 51837, 150845, 3169, 63687, 106025, 20906, 119992, 115917,
    85665, 68109, 41497, 73840, 114257, 41542, 63778, 163175, 208423, 61620, 64427, 179395, 21833,
    198555, 210490, 9970, 88108, 53707, 193548, 125425, 198235, 70001, 196721, 207468, 151276,
    130173, 190789, 151424, 109573, 148107, 176164, 106824, 90266, 163604, 163627, 211662, 178759,
    180559, 167039, 136454, 136698, 208353, 4527, 88783, 109654, 178883, 128903, 208120, 55359,
    48523, 48530, 186959, 130181, 177936, 50781, 170377, 52726, 196999, 191849, 192911, 21496,
    195058, 16929, 29556]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [50295, 61866, 81624, 25483, 22313, 815, 34035, 76569, 60449, 46247, 52884, 127935, 35012, 6409,
    198851, 168488, 155336, 7023, 3041, 76557, 17234, 915, 14285, 71698, 6428, 85093, 62868,
    185988, 66111, 68864, 35040, 73163, 73181, 166747, 47464, 41346, 19610, 1257, 68700, 118960,
    187398, 96768, 30138, 49770, 67729, 80297, 86189, 14793, 47386, 113881, 122267, 161850, 47852,
    150722, 153815, 35559, 176132, 8673, 67319, 87726, 64317, 61547, 210329, 211675, 159097,
    145141, 151262, 186796, 172377, 58013, 156296, 85264, 132626, 142683, 86312, 127614, 187200,
    170328, 190394, 60356, 211682, 13022]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [54023, 52471, 25405, 13550, 50295, 61866, 5663, 134243, 33825, 19535, 29746, 19453, 111471,
    141694, 5720, 323, 815, 60449, 53280, 17755, 25837, 94635, 17234, 62041, 81634, 6818, 155336,
    282, 34533, 52884, 55469, 35012, 71696, 14070, 98884, 105766, 46247, 141067, 915, 14285, 1257,
    29890, 49677, 22733, 6428, 125775, 23944, 73163, 113881, 137139, 122267, 119681, 125050,
    69236, 87836, 4147, 186041]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [54025, 30712, 52471, 25405, 55390, 61866, 5663, 19535, 33679, 38745, 33825, 134243, 38753,
    141694, 53280, 33869, 5720, 111471, 60449, 17755, 39850, 282, 323, 62041, 6818, 34533, 50808,
    17234, 81634, 71696, 80655, 102043, 105766, 19453, 141067, 71911, 62688, 34093, 25837, 26122,
    1687, 20531, 70872, 23946, 73163, 77954, 125050, 186670, 10012, 211700, 187204, 170332, 70464,
    76187, 200297, 122585, 139175]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [54025, 30712, 81624, 61866, 19411, 29784, 38753, 815, 141694, 53280, 13831, 6409, 24294, 38812,
    33869, 35012, 207116, 127935, 39850, 76557, 50430, 185988, 66111, 170726, 73163, 73181, 47464,
    1257, 68700, 62868, 96768, 26122, 86189, 102043, 122267, 153815, 176132, 95329, 67319, 73888,
    64317, 61547, 159097, 145121, 58013, 156275, 132626, 142683, 170332, 190394, 60356, 70464,
    76187, 164529, 139175]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [134819, 25405, 19391, 17176, 55390, 140025, 17074, 52471, 23514, 46008, 33679, 21532, 38713,
    54023, 23954, 31322, 19535, 25422, 25465, 61866, 13550, 50808, 33825, 19453, 145740, 5720,
    323, 108, 5663, 29746, 13901, 50901, 33908, 38745, 94635, 50845, 141067, 17234, 134243, 54686,
    71696, 50876, 55469, 79152, 282, 23551, 49673, 39155, 144925, 103305, 71911, 39682, 5826,
    62688, 97668, 62674, 60449, 81634, 1233, 97596, 54354, 17755, 25837, 25570, 61066, 25538,
    6818, 26093, 29890, 111471, 34093, 56015, 53280, 65911, 94650, 80655, 22495, 55667, 62041,
    33530, 19730, 34533, 25918, 171678, 46648, 97695, 1266, 66017, 95274, 54220, 22733, 14330,
    150197, 125773, 154663, 40133, 23649, 155481, 112269, 20941, 92130, 80281, 71553, 54812,
    30894, 95232, 14070, 137061, 90038, 101451, 191921, 195607, 147986, 57049, 92406, 32058,
    122906, 72645, 41656, 150623, 149566, 119681, 92244, 186748, 73811, 98859, 87836, 105766,
    78156, 154530, 60547, 6654, 76712, 187398, 192186, 15069, 49557, 26555, 91628, 169012, 26379,
    24418, 51629, 77268, 113881, 77954, 145393, 63502, 71616, 112056, 144811, 63535, 49873, 36072,
    121350, 87560, 131760, 26813, 125050, 8068, 77112, 67311, 31144, 41497, 73888, 163175, 163627,
    201546, 209779, 132765, 104142, 123450, 4527, 160308, 211719, 178883, 128903, 52949, 58226,
    187204, 151930, 91172, 205420, 177976, 152697, 162817, 157253, 152878]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [134138, 50295, 339, 288, 34409, 706, 96620, 13754, 24232, 50954, 81726, 162880, 155336, 230,
    76752, 161787, 19891, 57081, 14135, 49486, 38923, 20065, 49729, 54110, 77205, 114074, 7356,
    40229, 25303, 85035, 62172, 154692, 61528, 155875, 30069, 98354, 41542, 88524, 186041, 74318,
    55359, 181506, 142850, 202399]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22421, 5583, 19368, 134138, 71958, 50295, 29728, 96620, 47691, 162880, 121741, 230, 339, 34645,
    76752, 161787, 19891, 71763, 17333, 19539, 17979, 158020, 171101, 170733, 15585, 77205, 78186,
    86553, 40229, 85035, 79425, 90665, 106003, 155695, 41542, 205283, 186041]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [54011, 13590, 53196, 25484, 71958, 19368, 17121, 38753, 33869, 17363, 134167, 134833, 47691,
    24232, 39850, 17333, 140059, 67625, 85029, 71763, 147815, 149936, 161787, 174761, 54110,
    174819, 170733, 78186, 104678, 73181, 57081, 115812, 35521, 106003, 88487, 50788]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [54011, 134138, 38753, 339, 33869, 134167, 96620, 13754, 17333, 134833, 60699, 24232, 39850,
    47691, 102043, 71763, 230, 49486, 149936, 161787, 49443, 174761, 54110, 174819, 125918,
    114074, 78186, 73181, 79425, 73788, 105928, 155695, 41542, 88524, 211728]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54011, 134819, 25405, 140025, 55390, 54025, 52471, 33679, 17074, 19535, 25422, 53196, 38745,
    31322, 25484, 38812, 29746, 118847, 323, 17333, 134167, 60699, 50847, 23954, 30727, 136946,
    22572, 38753, 50901, 134833, 59612, 33825, 141067, 61066, 17234, 31353, 33869, 282, 71911,
    34093, 77894, 7000, 19453, 167906, 19539, 148448, 33239, 111471, 174761, 6759, 61084, 17755,
    101451, 39682, 53220, 62688, 141694, 24232, 80641, 76712, 90060, 25570, 34533, 46306, 65911,
    39850, 7278, 81634, 1233, 47691, 5826, 53280, 149936, 166500, 161787, 53018, 76700, 54110,
    15557, 78156, 23551, 67778, 71696, 54354, 155033, 18027, 46648, 144942, 22481, 67804, 49515,
    119171, 80281, 62041, 6818, 49486, 97668, 150199, 67698, 47200, 26122, 202049, 85864, 40133,
    14689, 141809, 104678, 63303, 23649, 70872, 76825, 73181, 155481, 51439, 57368, 125050,
    197948, 197920, 127412, 161875, 41377, 8877, 180142, 115734, 49654, 47156, 70915, 72301,
    33530, 71557, 55469, 49673, 54033, 61139, 95274, 174819, 177307, 188917, 54630, 15069, 195607,
    51572, 26547, 147986, 17776, 78186, 3036, 76725, 85029, 77268, 118864, 72842, 67238, 77303,
    9514, 155774, 47062, 27384, 66333, 66350, 146077, 24490, 145918, 141874, 8544, 69220, 115812,
    154273, 35521, 163080, 136511, 99075, 82303, 164910, 82320, 90966, 86783, 111273, 71763,
    144509, 41901, 92244, 71009, 3263, 186748, 32543, 24040, 114251, 155695, 15425, 8881, 134326,
    153600, 61817, 145501, 197209, 174477, 10012, 125425, 198758, 148514, 182155, 201546, 107021,
    168406, 176258, 211728, 43718, 52949, 169789, 187204, 89596, 170332, 140583, 114531, 12585,
    162404, 65491, 38499, 70464, 76187, 152760, 178082, 49047, 105121, 139175, 117958, 195502,
    129497]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [19406, 17176, 46008, 25465, 61866, 13550, 17300, 46136, 17363, 94635, 145740, 94650, 81867,
    230, 54686, 6654, 57311, 5720, 25918, 66017, 56015, 47743, 20941, 31144, 134243, 54812, 26093,
    1266, 22733, 14330, 187398, 118862, 115679, 121350, 87560, 77112, 47094, 64703, 151582,
    136698, 194602, 178883, 48530, 157253, 50788, 152878]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22427, 13590, 19391, 21532, 61866, 71958, 17176, 17363, 19368, 13550, 94635, 145740, 54220,
    94650, 81867, 17121, 97596, 14330, 57311, 122984, 5720, 29890, 1266, 25918, 6654, 25837,
    20941, 31144, 90220, 54812, 26093, 66017, 55969, 34677, 25721, 95232, 137061, 63018, 25317,
    105497, 127781, 41746, 87560, 106003, 41497, 99340, 88487, 152669, 199489, 157253, 50788]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22427, 13590, 19391, 21532, 61866, 71960, 92220, 17363, 19368, 103668, 54220, 17121, 5786,
    134279, 14330, 94644, 81861, 6654, 79201, 154655, 57311, 153720, 29890, 6026, 95232, 168420,
    158041, 108917, 46262, 25586, 978, 97588, 54813, 55969, 34677, 154540, 25721, 20532, 79198,
    26441, 105497, 122877, 110659, 150845, 41926, 20941, 90220, 86028, 21833, 148794, 151582,
    194602, 211758, 141387, 152671, 157253, 179282, 29482]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [22427, 13590, 19406, 19411, 17300, 17363, 18797, 13831, 94644, 46136, 71960, 97378, 19580, 230,
    5786, 168420, 79201, 17121, 46262, 153720, 25586, 6026, 154540, 14330, 154655, 175455, 31144,
    24324, 1015, 55969, 34673, 68790, 118862, 20532, 18133, 110659, 87560, 150845, 41926, 90220,
    41497, 21833, 57628, 64703, 211764, 151582, 136698, 194602, 199489, 29482]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54011, 30712, 134138, 19406, 54025, 46008, 25422, 19411, 38812, 134167, 23954, 38753, 33869,
    46136, 17300, 33825, 145740, 46078, 76502, 31562, 18746, 59612, 79092, 134833, 50901, 13831,
    96844, 50430, 49341, 52827, 195226, 62430, 207116, 62688, 148448, 61084, 181600, 130889,
    78156, 1070, 5886, 68617, 111471, 53280, 165145, 24232, 19693, 61226, 61234, 230, 59852,
    105205, 141694, 80641, 6655, 22481, 25265, 54110, 39682, 47156, 71553, 54812, 46306, 18027,
    91592, 46648, 101307, 76700, 59626, 76712, 7278, 97695, 19944, 149936, 166500, 39850, 161787,
    153220, 175455, 97936, 1015, 86589, 108897, 39789, 105185, 49443, 96768, 105604, 81972,
    122870, 14113, 24350, 87158, 60676, 59644, 59705, 47743, 105293, 111738, 102043, 114074,
    118862, 104756, 126971, 29982, 25317, 35986, 161875, 25903, 1233, 33285, 51194, 22444, 49486,
    61139, 56530, 40365, 1326, 26107, 26122, 26150, 161736, 25303, 105459, 26466, 115655, 56309,
    73181, 125975, 41766, 192098, 186670, 176132, 164910, 82320, 127412, 40808, 26932, 15425,
    153600, 181010, 155743, 155859, 103452, 137061, 174819, 14648, 103925, 63345, 35258, 69117,
    62173, 120067, 155774, 9072, 112239, 121317, 118895, 207824, 126024, 105711, 195259, 136511,
    125050, 30294, 51837, 69015, 150845, 63687, 20906, 115917, 69055, 90682, 31144, 98864, 8838,
    97819, 73888, 8877, 48067, 136120, 57437, 77495, 63825, 169004, 54457, 202969, 42363, 169212,
    127237, 121579, 211778, 199123, 10012, 64703, 191993, 125425, 198235, 69922, 83016, 210631,
    211793, 151276, 191795, 10355, 83109, 138187, 166913, 85987, 70166, 146623, 151559, 36864,
    154767, 112660, 163627, 132630, 163714, 194602, 211728, 43733, 142683, 208111, 176281, 178883,
    48523, 169789, 172560, 114437, 175111, 133025, 11420, 211820, 87141, 211834, 192751, 170332,
    12585, 81143, 183187, 203637, 211852, 70464, 76187, 170448, 164529, 70525, 200311, 126787,
    181343, 49045, 105121, 152964, 117915, 139175, 29556, 129497, 50264, 184403, 38650, 118094]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [134819, 140027, 17176, 21532, 38713, 25465, 339, 22572, 81624, 61066, 24294, 25191, 50876,
    96620, 153729, 18851, 95232, 80511, 71894, 33908, 29784, 26093, 35012, 34346, 76752, 56015,
    195800, 38845, 25538, 19813, 1159, 33530, 62899, 1266, 54354, 39726, 171869, 40133, 23649,
    78901, 25570, 50845, 14236, 46724, 49316, 6026, 95274, 162880, 158020, 166548, 63338, 32010,
    76812, 154692, 103547, 34409, 38923, 30894, 94650, 706, 150199, 95297, 178447, 171683, 121814,
    92673, 150621, 149566, 112269, 35472, 155875, 161228, 69236, 95329, 162191, 71009, 68109,
    114257, 105791, 63778, 193548, 99335, 70001, 163604, 136698, 208353, 208120, 48530, 186959,
    50781, 191849]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [134819, 25405, 55390, 140027, 21532, 17176, 38713, 52471, 17074, 25484, 38745, 22572, 25465,
    339, 61866, 33679, 282, 141067, 168420, 96620, 61066, 34093, 50876, 76752, 19453, 81634,
    33530, 6818, 26093, 71696, 139922, 40133, 50845, 323, 25538, 62041, 46724, 34533, 1266, 95232,
    56015, 150199, 174761, 32010, 23649, 122906, 25570, 17234, 134243, 97668, 155033, 95274,
    94650, 67804, 166548, 49557, 125918, 70872, 150621, 87560, 155875, 77112, 71009, 3263, 155695,
    61817, 201546, 136698, 48530, 50781, 200297]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [134819, 25405, 55390, 17154, 52471, 17074, 25484, 118847, 38745, 53196, 33679, 22572, 61066,
    30727, 141067, 153720, 34093, 168420, 143620, 282, 19453, 46262, 19539, 19580, 79201, 15557,
    29784, 53018, 49515, 50847, 323, 25538, 14282, 33530, 67778, 54354, 6026, 67804, 118864,
    40726, 24040, 80281, 62041, 72301, 97558, 34533, 70821, 155033, 95274, 154540, 150199, 95297,
    17776, 20532, 67449, 23649, 70872, 113880, 148671, 9514, 47077, 27384, 8544, 73750, 197920,
    144509, 118123, 69311, 155695, 61817, 122364, 211866, 70087, 168406, 52949, 88874, 140583,
    114531, 29482, 192969]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [17154, 25405, 17074, 19390, 17111, 49633, 81624, 339, 33679, 61112, 153720, 168420, 96620,
    34093, 143620, 76527, 14282, 61317, 18001, 24243, 78901, 5794, 46262, 97558, 29784, 25538,
    19813, 1266, 34346, 195800, 171869, 25834, 153729, 5947, 71808, 34150, 32010, 80297, 33908,
    80281, 14236, 24326, 97644, 25601, 34533, 148992, 6026, 121770, 150199, 6336, 67804, 56559,
    92513, 66011, 60909, 22819, 26458, 148667, 171114, 110501, 19580, 323, 46533, 49316, 70821,
    155033, 127905, 158020, 141702, 164826, 17776, 136155, 104678, 167716, 72607, 113880, 85904,
    51690, 150598, 115981, 141176, 155875, 47497, 99088, 95329, 144511, 162191, 114251, 68109,
    105791, 19159, 80584, 134813, 111611, 96925, 8932, 77514, 103821, 77535, 10059, 211874, 93488,
    163667, 160206, 174550, 50781, 211890, 76200, 118679, 45544, 117819, 192969, 167790, 180948,
    117996, 180972]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [19406, 17074, 49177, 54025, 25422, 18797, 13874, 153152, 38812, 92130, 46125, 17315, 19411,
    19580, 33869, 23954, 60699, 13630, 153720, 5786, 76527, 136425, 46262, 144081, 90060, 323,
    144172, 59612, 61112, 79092, 920, 47156, 25586, 949, 51194, 39133, 34448, 46306, 22121, 25601,
    39682, 62041, 62430, 39015, 70821, 6026, 161547, 125754, 6035, 97558, 25212, 103769, 61139,
    5964, 18027, 111471, 34093, 61084, 14070, 53280, 65911, 56037, 25662, 6227, 168420, 153220,
    32613, 80281, 59852, 1233, 161554, 22481, 6336, 140717, 150301, 76712, 39677, 34533, 148448,
    39254, 25785, 14013, 53018, 113772, 101439, 101242, 173982, 141702, 155033, 49341, 19752,
    76700, 25265, 26016, 158694, 6545, 6721, 31908, 39071, 72312, 149936, 31939, 80641, 161787,
    81839, 171066, 119044, 77894, 67804, 34623, 31980, 23779, 47683, 86589, 5843, 1326, 92558,
    122240, 21733, 86207, 195452, 179373, 63025, 148667, 77284, 174819, 56530, 40355, 68790,
    104560, 26543, 92812, 7239, 1689, 97936, 161736, 52621, 81208, 40563, 40180, 55567, 183746,
    26425, 23649, 129936, 29982, 47368, 7825, 98686, 72842, 111738, 17776, 14689, 26583, 161816,
    78302, 78309, 104678, 118864, 20607, 121656, 113880, 144464, 20226, 7891, 3131, 20024, 41807,
    92895, 118906, 125100, 155875, 85176, 118123, 66551, 47639, 77462, 27331, 90826, 111570,
    105623, 2422, 211914, 25286, 78186, 20532, 24418, 121814, 98144, 162984, 46705, 155774, 8479,
    85950, 61905, 27384, 145050, 145455, 192098, 105890, 8544, 15273, 2060, 120908, 63539, 57156,
    53034, 140811, 36213, 161213, 125882, 2801, 173599, 20398, 135585, 144511, 109327, 70999,
    78989, 54961, 41421, 32187, 134471, 18277, 24040, 98343, 166149, 73902, 24753, 97834, 79547,
    15922, 102481, 103886, 136845, 66573, 20428, 142034, 161240, 67487, 73621, 73907, 63825,
    78495, 203372, 32748, 92406, 40653, 77954, 63390, 120958, 68888, 8397, 120067, 8441, 82211,
    60019, 22788, 24490, 140108, 69220, 54913, 99075, 164910, 15314, 135187, 179502, 119992,
    69055, 73793, 102437, 153237, 155695, 8877, 8881, 51495, 18322, 104730, 62184, 137446, 20471,
    171532, 8212, 3297, 103925, 51572, 22943, 178140, 82272, 131760, 64047, 186729, 150815,
    114251, 30385, 8196, 23692, 210213, 183138, 111289, 211927, 196767, 171876, 211950, 169212,
    125116, 145121, 21833, 146248, 87977, 128008, 191388, 205212, 27727, 159871, 151110, 172066,
    88069, 128567, 69836, 53741, 211964, 175618, 146362, 102633, 3558, 210572, 199139, 189925,
    137978, 211973, 198926, 210991, 102658, 181237, 166785, 171595, 103553, 122364, 211793,
    183946, 67111, 199178, 130459, 126447, 192516, 70125, 104583, 174184, 83041, 112492, 169477,
    205613, 43294, 70166, 93598, 146623, 36862, 151559, 85264, 128033, 151582, 203556, 191539,
    181473, 179323, 48504, 174674, 127257, 74215, 163667, 199804, 179897, 192643, 211992, 194602,
    168079, 74273, 88701, 93839, 178855, 194635, 211719, 184695, 52179, 197781, 74446, 128895,
    58145, 198633, 117070, 177653, 141644, 185318, 205798, 74535, 148415, 174341, 187204, 212000,
    208757, 205311, 212027, 83612, 16425, 4652, 212040, 58318, 88935, 11420, 158945, 80939,
    123647, 212054, 212070, 86355, 11621, 172705, 211356, 107366, 37445, 201639, 37575, 179834,
    205035, 177804, 75235, 147035, 167420, 107577, 163954, 37731, 30557, 212091, 83975, 32342,
    149780, 58717, 178354, 135489, 78617, 197549, 143092, 12027, 175908, 23215, 195533, 129123,
    164161, 166048]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [147177, 100360, 81066, 212103, 147217, 200786, 158491, 75475, 86419, 147255, 192058, 208856,
    12203, 172933, 173002, 89399, 139750, 141413, 167481, 107919, 124385, 129231, 117525, 130223,
    182612, 192857, 212116, 170277, 194948, 113304, 45123, 75893, 212142, 187976, 170310, 202200,
    193861, 184301, 167549, 197823, 12530, 212151, 79842, 12585, 201112, 147506, 120612, 124013,
    200083, 201300, 45339, 203637, 211852, 59298, 162410, 185780, 189449, 78716, 38451, 212166,
    52754, 70460, 76187, 170448, 181553, 12952, 45544, 164529, 77776, 139096, 23407, 211591,
    32414, 120746, 192969, 210887, 182870, 113611, 49045, 45742, 197648, 29556, 113678, 104498,
    212187, 120772, 117996, 200330, 196456, 153029, 203709, 212199, 208487, 111203, 53989, 188093]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [54011, 13592, 60427, 19390, 33679, 25405, 53196, 25484, 134167, 114673, 25464, 30768, 150011,
    230, 38753, 17946, 134833, 46389, 61054, 159048, 122152, 33285, 111455, 130904, 25822, 6835,
    76641, 1070, 110181, 115491, 17333, 13831, 171929, 199054, 24243, 52827, 195226, 189691, 7000,
    34206, 1015, 60676, 24232, 56151, 51131, 14058, 105205, 31695, 60547, 178406, 19671, 33435,
    92513, 7276, 207116, 39789, 6678, 119077, 6655, 59626, 96768, 59705, 54645, 1257, 91592,
    158020, 54110, 56351, 49758, 31988, 14282, 6522, 85853, 61234, 54126, 174794, 105257, 175455,
    111720, 104762, 72607, 73181, 35234, 34505, 29897, 34346, 30892, 39850, 2353, 68740, 32840,
    14648, 19072, 3036, 91529, 68839, 56309, 159522, 136511, 82320, 161875, 103547, 64199, 110501,
    126202, 134326, 98919, 8170, 40927, 2277, 169004, 29925, 56202, 125975, 35258, 15730, 195836,
    40726, 109232, 87531, 56798, 112026, 20315, 158377, 26710, 166577, 126035, 162257, 30201,
    135738, 41259, 9251, 24506, 87120, 30294, 69260, 145637, 69311, 22523, 90977, 87703, 137329,
    41968, 171114, 41984, 85235, 19159, 51245, 64328, 9422, 96925, 20038, 183777, 136120, 52586,
    155859, 77514, 106041, 55090, 60781, 21025, 189603, 196866, 159097, 48173, 112331, 142158,
    128287, 163296, 10041, 202754, 197846, 211874, 54275, 210631, 166833, 211197, 57779, 70087,
    175014, 10355, 166907, 60643, 206749, 36864, 126518, 146699, 127165, 192018, 127368, 212215,
    74330, 43733, 109654, 43976, 202607, 107222, 212224, 190460, 129783, 179443, 52779, 89807,
    157211, 195569, 117951, 140484, 202424, 129497, 134077, 170559, 180972, 76371, 118034, 13444,
    211634]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [45999, 33651, 17154, 46008, 17111, 81624, 30712, 78143, 96620, 78901, 34150, 134215, 162171,
    31346, 86147, 25903, 46533, 34478, 121770, 22290, 46179, 96846, 50430, 21988, 168977, 101672,
    33825, 17532, 61317, 54355, 5947, 19639, 67330, 2909, 8932, 95218, 97695, 49316, 59644, 79131,
    49692, 148338, 162873, 79201, 50478, 26261, 126979, 7125, 122870, 63345, 85904, 63871, 78209,
    207752, 131809, 26932, 153600, 80584, 166706, 54457, 77535, 165831, 209858, 64633, 50663,
    93488, 138187, 168609, 114437, 175111, 87141, 198682, 171515]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [49647, 32672, 17121, 49282, 55390, 17363, 136946, 362, 19539, 97369, 52495, 282, 76500, 6474,
    84965, 18744, 34673, 97378, 96846, 25639, 34074, 19427, 71960, 70915, 34478, 62688, 52897,
    13933, 141067, 854, 95274, 154540, 21988, 67698, 63018, 21546, 134740, 14113, 113844, 23551,
    5826, 50430, 5947, 14505, 26261, 81472, 145985, 119596, 153851, 176132, 51454, 9431, 134215,
    154604, 78156, 72301, 71557, 47172, 67766, 19639, 105185, 95256, 162873, 79201, 150199,
    145863, 90653, 97975, 186411, 76725, 77053, 7125, 155481, 63345, 145030, 50593, 207752, 41820,
    173581, 41926, 69032, 153600, 61817, 36580, 2909, 36229, 145076, 134550, 64633, 193543, 10058,
    211764, 212253, 151760, 208122, 129712, 114437, 175111, 59242, 152729, 70464, 117764, 195502,
    171515]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [24154, 22427, 55390, 22290, 52469, 85631, 136946, 29717, 76445, 154930, 17363, 29822, 14375,
    453, 34673, 25639, 19539, 130759, 71960, 68669, 141649, 70915, 61317, 5947, 154540, 194043,
    162592, 52495, 19427, 84965, 17532, 101287, 119596, 22769, 141176, 131495, 145946, 134550,
    68520, 854, 46533, 150044, 24324, 71557, 31726, 5826, 1269, 62688, 47172, 79131, 19639, 21748,
    108917, 126979, 79198, 77053, 34976, 113829, 63349, 56810, 41820, 173581, 173559, 41926,
    60097, 153608, 61817, 26959, 79576, 9431, 15471, 145076, 8932, 151676, 212258, 209547, 151760,
    151781, 114437, 178235, 212281, 29330, 91539, 113691, 198811, 173461, 171515, 212299, 212308]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [24154, 45999, 33651, 118836, 29717, 5564, 81624, 17154, 154930, 30712, 130772, 50876, 31346,
    25639, 162171, 130759, 22298, 68669, 34673, 126849, 25193, 70915, 50430, 5947, 59644, 95275,
    154540, 145863, 34976, 181720, 134550, 25903, 54355, 34596, 67641, 177215, 79201, 60909, 7125,
    15193, 61804, 153608, 26959, 79576, 145076, 8932, 212258, 129712, 201205, 198682]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [54011, 60421, 22427, 52469, 33679, 25405, 17121, 53196, 55390, 25484, 134167, 17946, 17363,
    38753, 134833, 19427, 362, 84965, 280, 19539, 52495, 19453, 17333, 136946, 14058, 33825,
    150044, 46179, 154930, 51131, 7000, 122152, 25822, 87202, 110766, 34206, 70915, 105185,
    141067, 76641, 854, 6835, 141694, 6474, 21598, 194043, 71960, 171929, 52827, 143628, 49654,
    34505, 5826, 121761, 6177, 56140, 56151, 79987, 101451, 7278, 68669, 14231, 54813, 72097, 453,
    127874, 130993, 39850, 54110, 92513, 81634, 62688, 34677, 95274, 6678, 119077, 79201, 63018,
    40156, 35234, 54645, 24324, 154540, 30892, 95256, 67698, 154655, 105257, 101994, 21704,
    108917, 1444, 70872, 35846, 18149, 197920, 27258, 67778, 47172, 56351, 54126, 131205, 145985,
    126979, 147986, 76725, 22769, 77053, 68839, 76825, 67238, 40726, 9072, 109232, 56798, 63615,
    57368, 71411, 136511, 82303, 80340, 69032, 51899, 15382, 150888, 158060, 146021, 126202,
    26959, 79576, 9431, 36229, 134550, 78156, 71557, 67766, 94644, 96132, 186411, 7340, 79198,
    119596, 56309, 7125, 73181, 155481, 63349, 35258, 77303, 118779, 120117, 168549, 110659,
    51371, 50593, 126035, 99042, 173581, 135738, 30239, 35521, 90665, 24506, 82320, 69260, 150845,
    92244, 41926, 87703, 41968, 90220, 32543, 97819, 134326, 61817, 8900, 36580, 9422, 20038,
    145076, 42234, 30453, 212334, 57628, 197209, 128287, 71652, 69807, 163296, 126308, 193543,
    202754, 10058, 137932, 191449, 10106, 211875, 99352, 71268, 211764, 210631, 173914, 166833,
    211197, 211866, 99547, 212351, 212358, 212253, 151535, 43600, 151676, 212215, 116824, 160174,
    4452, 211758, 209539, 83549, 151760, 151781, 52949, 130496, 169789, 88874, 114437, 112846,
    141387, 160425, 89596, 170340, 140583, 65091, 160852, 211521, 59242, 126743, 65491, 100898,
    70464, 117764, 189656, 105121, 13270, 152964, 129497, 212372, 157357, 171515, 203682, 212308,
    191742, 211634]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [13592, 19390, 32672, 49647, 230, 46389, 76500, 61066, 114673, 159048, 97378, 34074, 168991,
    13831, 97369, 61234, 38745, 18744, 34478, 20064, 21988, 52897, 167906, 19671, 15557, 63213,
    60676, 14505, 85853, 174794, 31988, 175455, 26261, 21673, 153851, 90966, 103547, 154604,
    33285, 1015, 29925, 97668, 130904, 24232, 199054, 150199, 47200, 111720, 90653, 81972, 15745,
    158377, 166577, 60619, 207752, 41820, 49888, 183777, 26964, 2277, 169004, 145710, 64633,
    173989, 110540, 155097, 43068, 206749, 168406, 117032, 202607, 195502, 180972]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [140025, 19391, 13590, 161530, 21532, 32672, 61066, 68522, 115489, 21944, 76539, 55969, 6818,
    54354, 25721, 34074, 19535, 38745, 39001, 21988, 177307, 15557, 90966, 71696, 34478, 97668,
    110181, 167906, 150199, 202049, 1700, 7817, 122877, 129829, 2111, 180143, 50923, 134408,
    29925, 67677, 79131, 95232, 46648, 26261, 90653, 26547, 105497, 86811, 15745, 35947, 60619,
    207752, 41820, 115709, 153851, 197948, 20941, 69341, 145710, 64633, 173989, 195936, 212398,
    27852, 168406, 80870, 99728, 167155, 58174, 29401, 179282]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [0, 19391, 18704, 49647, 150, 76539, 38745, 136073, 25526, 115491, 33757, 13831, 187369, 155386,
    18702, 19535, 29822, 61066, 61054, 25721, 97367, 196636, 150199, 15557, 76500, 55441, 1269,
    71696, 19671, 63243, 162592, 63632, 103547, 80677, 17532, 33285, 50923, 31726, 14375, 47200,
    7206, 90653, 22707, 86575, 15745, 2111, 180143, 145093, 145710, 173989, 106245, 195936, 71259,
    185297, 55348, 202607, 163845]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [24154, 13592, 19390, 25464, 85631, 29717, 18704, 230, 29822, 130759, 159048, 76539, 61054,
    101287, 68520, 31726, 60676, 162592, 13831, 141649, 17532, 14375, 97367, 199054, 158020,
    145946, 33285, 61317, 29897, 207116, 79131, 148441, 130904, 111720, 166577, 41820, 173559,
    2198, 131495, 179512, 103547, 183777, 169005, 206749, 202607, 91539, 198811, 134077]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [5493]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [5493]
private theorem eq55 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [45999, 33651, 31245, 17111, 30712, 17154, 18775, 13874, 17220, 81624, 22298, 130732, 50876,
    19580, 5606, 153152, 65873, 70706, 30768, 295, 90062, 21572, 78901, 86119, 55637, 17437,
    103305, 33861, 159048, 91265, 86589, 22587, 141195, 199040, 31346, 24243, 62675, 19836, 39434,
    162171, 25662, 50430, 54355, 34596, 34533, 38910, 50923, 34346, 46306, 1015, 167844, 6336,
    34150, 104633, 39133, 1070, 31687, 1072, 124175, 119160, 113805, 158041, 59626, 141702,
    175543, 153263, 134959, 81861, 137025, 95218, 62041, 1257, 85000, 145744, 111500, 61317,
    134345, 34623, 55961, 54645, 14282, 97644, 67804, 46533, 1233, 113844, 6192, 13940, 5947,
    59644, 19639, 50478, 40355, 1326, 164826, 105403, 30138, 59733, 47298, 1689, 47760, 126140,
    2422, 98009, 82044, 40653, 171142, 121814, 15193, 109200, 140762, 78209, 61905, 35975, 3074,
    155660, 47620, 155695, 139941, 79131, 101670, 87431, 175455, 47234, 63338, 7239, 90557, 32748,
    85881, 17776, 104762, 78348, 176670, 98060, 190528, 40205, 136140, 26391, 183756, 7086,
    150337, 7090, 113880, 20249, 66289, 63466, 168856, 9551, 2572, 60065, 56848, 122299, 163096,
    174883, 97834, 8170, 98488, 174925, 93029, 8932, 20471, 22699, 51253, 105623, 40587, 1490,
    150498, 20548, 137172, 17824, 85029, 135323, 31878, 114747, 27384, 2518, 41174, 192098,
    126024, 41968, 31144, 19013, 79524, 26912, 105579, 134508, 73575, 82589, 110501, 103886,
    134326, 80584, 82493, 181720, 77464, 17686, 181010, 98518, 86275, 137235, 70821, 22765, 7167,
    166732, 22465, 104807, 53461, 105874, 91363, 54421, 120141, 19159, 79552, 57242, 64328, 62184,
    102515, 139971, 77514, 24829, 171532, 106041, 197164, 212415, 42363, 155939, 180346, 116065,
    106148, 82813, 212425, 159788, 112395, 186239, 42880, 210629, 166812, 176039, 103553, 132321,
    106434, 178693, 134580, 206226, 138098, 212447, 50663, 163476, 68227, 192516, 16152, 202514,
    120329, 189051, 127107, 123293, 203786, 116562, 83152, 43294, 166930, 211107, 203140, 154746,
    73955, 123334, 174195, 157726, 180520, 211065, 106852, 129981, 170761, 149747, 36864, 115011,
    182139, 128807, 127141, 190808, 201561, 74181, 210751, 128895, 212258, 163832, 107113, 176682,
    205781, 188416, 208745, 151820, 149385, 112829, 187204, 208757, 141365, 205303, 102931,
    179764, 212461, 92085, 105013, 187296, 208789, 124350, 212468, 162374, 86938, 4887, 195588,
    211398, 179921, 159329, 177869, 197725, 212481, 212501, 133550, 212525, 212533, 23244, 48863,
    175951, 12298, 167481, 170308, 197580, 89597, 12481, 198408, 167549, 140602, 113407, 206861,
    187992, 160874, 45230, 208629, 161467, 191643, 140644, 12716, 65304, 12720, 25046, 207799,
    208660, 13185, 13215, 71803, 209032, 175416, 181582, 68464, 117983, 153550, 16976, 81459,
    198682, 89916, 76350, 65808, 110598, 29591, 49149, 45875, 162855, 29637, 38667, 161074, 18667,
    91564]
private theorem eq56 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1) c56 =
  m56 := by decide +kernel
private noncomputable def c57 : List Nat :=
  [134824, 19390, 61765, 5538, 46008, 180222, 96620, 33908, 130758, 61066, 118836, 31566, 134167,
    25193, 49244, 13843, 38812, 21905, 31064, 31265, 65924, 50849, 38923, 125301, 97511, 148338,
    111485, 24294, 19784, 31703, 149950, 18048, 34478, 39539, 31635, 19891, 19699, 6534, 21598,
    17532, 35012, 114812, 91592, 14934, 19813, 96850, 31726, 49316, 61137, 79182, 148440, 121734,
    6039, 76657, 92322, 34328, 54064, 121770, 208715, 66045, 90956, 82263, 66348, 20973, 105791,
    61311, 130800, 50373, 96558, 34549, 95275, 18001, 1601, 141779, 161794, 78945, 134353, 98638,
    141223, 92827, 35801, 78309, 97787, 66132, 7125, 99004, 20269, 85904, 63847, 47851, 53161,
    137613, 147929, 155539, 9114, 143749, 53487, 1932, 145920, 60619, 115971, 102343, 14113, 6054,
    22041, 62947, 39037, 6026, 119044, 92518, 115537, 15016, 166548, 66000, 56564, 49798, 67729,
    191323, 170726, 154315, 14648, 204218, 145302, 35061, 191941, 147987, 87088, 86207, 46871,
    40563, 105454, 78329, 131406, 119062, 25303, 72607, 26458, 32910, 171978, 122870, 183126,
    9515, 105519, 35926, 77312, 166747, 73269, 20696, 87531, 119671, 63514, 115801, 122936, 36072,
    61804, 195428, 41984, 27495, 47131, 134803, 63778, 174144, 42391, 149691, 179395, 48170,
    149722, 205218, 123308, 21214, 10502, 85682, 16193, 139449, 132578, 151519, 60647, 154439,
    190654, 203189, 151614, 192001, 115365, 181506, 207517, 209596, 189539, 62299, 37462, 196202,
    212544, 157914, 201083, 176922, 190210, 142976, 62324, 178258, 187227, 170189, 212560, 208918,
    152370, 38187, 21432, 212585, 189376, 75991, 189401, 66786, 114592, 168185, 201879, 30698,
    202424, 201186, 129497, 210906]
private theorem eq57 : m56 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [17145, 50300, 19363, 92219, 141521, 141067, 97280, 76445, 101213, 140087, 13783, 97695, 31748,
    50359, 19411, 68700, 24373, 15513, 14368, 53362, 55424, 61008, 21613, 84988, 60870, 39311,
    60500, 24596, 33681, 14236, 80686, 6064, 42088, 115627, 164836, 80777, 72753, 92701, 161868,
    202939, 135704, 131630, 25483, 14135, 76766, 61226, 92783, 18081, 80297, 176049, 56274, 97230,
    7781, 31871, 121656, 35265, 86632, 8456, 110835, 95773, 35419, 9160, 73515, 176792, 149631,
    50700, 128786, 162342, 86360, 197802, 212601, 70304, 121136, 70622]
private theorem eq58 : m57 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [19406, 130751, 137063, 53362, 97695, 34448, 101391, 55424, 19411, 33736, 59852, 68700, 14368,
    39726, 19842, 113772, 17946, 14236, 25903, 111439, 173982, 61008, 47158, 33285, 105205, 24373,
    1282, 81651, 80777, 112000, 24596, 110835, 95773, 202939, 73691, 68937, 73515, 25483, 6064,
    60676, 49758, 47752, 32828, 80297, 56202, 165204, 181700, 119171, 102211, 69117, 131677,
    41098, 178130, 56776, 56798, 35419, 73324, 114202, 112284, 176792, 116057, 159713, 212608,
    70087, 211096, 209257, 142455, 97164, 163627, 146751, 183379, 114479, 197802, 141118, 28828,
    147255, 192062, 90741, 48959, 65123, 147492, 45265, 133840, 117865]
private theorem eq59 : m57 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 18 20 m59 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [5493]
private theorem eq60 : m57 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [5493]
private theorem eq61 : m57 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [19390, 54025, 13592, 46008, 19406, 96620, 31566, 79092, 33736, 130772, 97280, 92130, 61112,
    114673, 19411, 134167, 134215, 17946, 130751, 49244, 38812, 46049, 14058, 38753, 47158,
    148448, 149950, 25750, 24294, 1282, 39539, 31635, 113772, 171066, 78143, 17532, 148338, 91592,
    59852, 49316, 54064, 51161, 61226, 61234, 173982, 24326, 105205, 121770, 19671, 129856, 33285,
    34448, 5886, 60676, 61137, 18027, 174819, 54126, 49758, 1601, 78945, 35724, 22819, 66132,
    26466, 56309, 122870, 147983, 183777, 40927, 51194, 18933, 207116, 29925, 22041, 5964, 39037,
    14990, 14648, 19072, 130269, 161736, 86207, 105454, 92827, 78329, 181700, 128423, 115655,
    7125, 73181, 20226, 131677, 73691, 66348, 68941, 73324, 20024, 153237, 67330, 66551, 20038,
    18322, 27331, 63825, 169004, 77535, 59705, 68740, 168889, 87381, 60909, 56202, 7657, 26583,
    40563, 141223, 26237, 86010, 72607, 30918, 63060, 113961, 35258, 122267, 85904, 63390, 155531,
    22948, 120067, 77312, 47436, 73269, 87531, 178130, 7991, 109252, 121870, 47077, 112026, 68924,
    112284, 87703, 134471, 171114, 41984, 68109, 131809, 79547, 63778, 166696, 111611, 2909,
    162295, 120148, 162313, 52586, 155859, 103452, 8196, 8214, 55090, 116057, 42391, 149691,
    203892, 179395, 175761, 158788, 149722, 132102, 212608, 42925, 189979, 171620, 70087, 130459,
    181268, 83062, 106585, 10355, 166907, 10464, 151511, 211224, 93598, 28142, 116705, 115365,
    212637, 53900, 43976, 212653, 28609, 60309, 207517, 183379, 211369, 167383, 141118, 190210,
    147255, 192062, 89399, 201691, 90741, 152370, 179068, 139750, 113483, 45265, 124013, 208645,
    171566, 117865, 117915, 202424, 129497, 134077, 45846, 203689, 188070]
private theorem eq62 : m56 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [54011, 61765, 153137, 5538, 60427, 25193, 33908, 118836, 50849, 130758, 25903, 168977, 171869,
    127217, 101489, 134202, 14236, 148440, 49341, 56564, 171683, 19813, 50373, 49486, 38923,
    34549, 18001, 25265, 92518, 15016, 80297, 154673, 147987, 98027, 171970, 102211, 115801,
    26932, 14934, 31726, 34478, 148992, 52827, 66045, 18048, 153220, 54694, 115537, 67729, 67750,
    90653, 81480, 154315, 126979, 35174, 25303, 109057, 99004, 20269, 183126, 112000, 82263, 9114,
    56798, 60619, 176792, 27495, 134813, 51245, 36269, 80368, 97040, 196936, 191795, 203111,
    203947, 28028, 163627, 176895, 146751, 168185, 121138, 209459, 180948, 117959, 65803, 23469,
    139246, 118094]
private theorem eq63 : m62 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [54011, 25405, 60427, 49179, 23954, 118836, 25422, 17315, 136429, 122152, 153729, 144081, 25903,
    59612, 33908, 171869, 39682, 114812, 168977, 25212, 155033, 195800, 25265, 87308, 98027,
    46179, 80281, 19813, 949, 162873, 86147, 126979, 171683, 82263, 26932, 14236, 97558, 62430,
    49486, 38923, 59664, 34478, 34549, 148992, 18001, 49341, 52827, 153220, 67750, 170726, 81480,
    80297, 87408, 109057, 20269, 140108, 115981, 61804, 137329, 90682, 91707, 73888, 105791,
    126202, 136845, 134813, 47639, 51245, 166706, 90826, 54457, 210213, 60781, 165831, 196936,
    48173, 64633, 181993, 211197, 191795, 163627, 148159, 146751, 198633, 175111, 87141, 180948,
    117959]
private theorem eq64 : m62 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 18 20 m64 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [5493]
private theorem eq65 : m62 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [5493]
private theorem eq66 : m62 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [5493]
private theorem eq67 : m56 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [5493]
private theorem eq68 : m56 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (1,2,4) (7,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,2,4) (7,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,2,4) (5,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,2,4) (5,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,2,4) (7,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,2,4) (7,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,2,4) (5,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,2,4) (5,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,2,4) (7,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,2,4) (7,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,2,4) (5,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,2,4) (5,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,2,4) (7,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,2,4) (7,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,2,4) (5,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,2,4) (5,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,4,-1) (1,0,1) R03.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,4,-3) (1,0,1) R03.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,4,-3) (1,0,1) R03.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,4,-1) (1,0,1) R03.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,4,3) (1,0,1) R03.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,4,1) (1,0,1) R03.union m56 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,4,1) (1,0,1) R03.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,4,3) (1,0,1) R03.union m56 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 19 dirs17 dirs19 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo1.R03.PosY
