/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R03Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R03.NegZ
/-- Packed bitset 0 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask0 : Nat := sunMask% [
  "f9f9fa89fffaffffff9bf9ff89ffff88fffe88fafaaafafaaffafaffffff8af8faffffffccfcfeg12/88f8",
  "fa99fffeffffff8ff8fb8ffffaaafafab9f8fa88f8fe8cfffff10bfa8850faffffff9f11fbc44ffe8898fa",
  "c44cfeb333ff8ff8fa99f5fb82f0faaf2ffac466fe90f1faffffff8082fa8102faffffff8008fb8f00fae6",
  "66fefd04fa80f2fa841ffff1191g13/9f111b911f1bbbbbbb91151bb3333bbffffff9959b93113f9f1f1bf",
  "777ff95111bffffffb3f33b91f31bffffff91199f9f1d1bb333fbb1f15b9f111bb7333g146/509fb88cfaf",
  "ffffff91119b844f4a888f8e80010aa2622a8ff88f88048ab3117b8f0ffac446feb0f10affffff80800a81",
  "4f2bffffff911f1faf222aef22faf98cce8004fa86f00g151/88f04effffff91f11fffffff88fc8ea0f00e",
  "a2f22e8ff88e89f48e86f02ecfff4ef4f4cebfff2effffff84f88ef5f66eg12/cff44ea2fafeb1f04ec6f4",
  "4e8fff8ff1090a9fc80affffff911b1f800f0abbbbbb88480fe22a2affffff881f8a92f9aeaf2f2bffffff",
  "d209fbfffffffcccce810f0affffff81281b8f090aaaaaffb10f4f80088a841c2ff1094ac8400affffffd5",
  "555ff20f0adf988ad8000ae2222acff89af8048bc2002bcf3f0af444ced5c54effffffc8888ac1220affff",
  "ffc80c0fcf00faf222faf1004ac44f4ed5111g20/5135bf41f1afc8a8afffffffeaaaafffaaafc0e8af603",
  "2effffaafe66eeff034afffffff483fag13/40a0bff464ef622fffffffff5531bf4162ffd4ddfcfcccffff",
  "fffdf55ffcffffeeeeeeecc44cefe66fecffccecc4fcede54eecfcfcecc44effe67efffffffccc4cfcd46d",
  "effffffcc4ccfcf44eeef66fefd44ceffffffccd4cff1090fd8402fffffffd5555g13/c0400fe2222fffff",
  "ffc804afc6f02fcf8f9ff555dfdf018g13/e5020fffffffd1191fcf44cfef66fff3104fffffffc4100ff76",
  "f6ecccfeefffffff5557ff44f6ecccfeec4447ef666eecffceeddddffceccefcf4f6efffffff7676eg12/c",
  "5466fffffffc44cffcff66efffffff7446ed5557fc4546ff10b0fff632ffffffff1111ff98f8ff8898ff20",
  "30ff2232ffffb9ff8058ff6012fff0f0ffffffff0010ffffffff1f10ff1030ffffffff4490fff81fff223f",
  "ff1014ff045fffc9d8fff0dfag18/8f0f4a8f8cca8ff24afff26aaff8caff9ddbcf446eaf2f4affffff9f0",
  "14affffff8f814eaf025affffff9f084b8f004eef6ffebf005a8f804a8f98dff1090ed9595fffffffd19ff",
  "ff22f2ed8888efcccfee2a22eeffaaeca048effffffff1f1fcf44deg12/c0800eg12/c44c4fdf000ee236f",
  "ef1004fc0401fc4f80ff32f2e886f0affffff915f1b800f0acccfce880f0ag12/880f8a820f2a8f0f0afff",
  "fff940f0affffff8f8f0a810f0ag12/cf0f0aa22ffab10ffba10f0acfdf8ff11b1bfb733bg13/11f1fff9b",
  "9bfffffff3333bfffb9bff17dbf3133bff5f1bf557dff1131bfffffff3b31bf1375fffffffff5b1bff139f",
  "f333fff1137bf1131bfffffff1090ab9511bffffffb1951ba00fcaaa888aa0002affffffaff88aa804caa2",
  "022aaf0f0ae444fef0f12affffffa0808aa98afaffffffa02c0baff00aa22ffab100faa000ffef544ff519",
  "fb98f05bffffffb1155f802f4b888acbc0004ba2226beffffb8804cb82206baf6f6bc444cf90214bffffff",
  "8f814baf226bffffff8889cbffffffa222fbffffff83004bfc104ff33f3fbb7f3fffffffb33f3fb3ff3ffb",
  "bfbfbbbfbff33f3g13/b33fbfffbfbff77fffb33f3ffffffff3bf3fbf3f7g13/bf3f3fb33fffb33f7fb33f",
  "ffb73f3ff3ab2aca600affffffd3b19bd33ffbdaa88ac2201be2222acff8cadb359bc2a02eff3f3bc664ee",
  "df210affffffc2a10fc7664fffffffcaa88bdf200ae222faf3335bc2200ec6351fff898ffac88fffffffff",
  "dddffaff8ffa888ffa888ffaaaaffffc8ffa8c8ffa8fafff8f8ffeccfffe8d8ffffffffa888ffb8a8fffff",
  "fffaaaafff8a8ffaaafffb89cffa8a8ffebabg146/1f93b99f11bffffff99911b919f1bbbbbbb9191dbb3b",
  "33b9fff9f99959bb3993b9f9f9bffffffb3b33bg13/5df5fffffff9f999fbf919bb3b3fbfdd5fff5d55f95",
  "911ff55d5fdd5f5fffffffd5555fdddfffffffffd5575ff7777fdfffdfddf5dfd7557fdf5f7ff555dg13/d",
  "7d5fff5d75ffffffff55f5fdf577ff777fff7755fd5555ff5557ff50bfacc44feffffffd511fb951ffb8c8",
  "8faffffffa622fb9ff9ff8c04fa8604feffffffd544fe940ffaffffff8f80fa8506fag18/a723fabf0fffc",
  "444feg151/d490a9d511bffffff95511b844f0f8ccf8fc4444eaf6f2a8ff8ca8cccaa86602a8f5f0afffff",
  "f94514affffff84c00af5430affffffef6eff8f4f0fae6afaf7444ec45fce84502g25/80af0b88898fc4cf",
  "5fe6ef6f9ff99f8a8f8fffffff8fff1bcfedcfb2ef2bffffff88a98f819b1bffffff808f0f8fff0ba2abfb",
  "bbeb6bf0890bd4dd4f"]

/-- Packed bitset 1 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask1 : Nat := sunMask% [
  "f9f9fa88fffaffffff99f9ff88ffff88fffa88f8faaafafaaffafaffffff8af8faffffffccfcfeg12/88f8",
  "fa89fffaffffff8ff8fb8ffffaaafafab9f8fa88f8fa8cfffff109fa8840faffffff9f11fbc44ffe8888fa",
  "c444feb333fb8ff8fa99f5fb82f0faaf2ffac444fe90f1faffffff8080fa8102faffffff8008fb8f00fae6",
  "66feb100fa80f0fa841ffff1191g13/9f111b911f1bbbbbbb91111bb3333bbffbfbf9159b93113f9f1f1bf",
  "777ff91111bffffffb3b33b91f31bffffff91191f9f111bb333fbb1f15b9f111bb7333g146/109fa88cf8f",
  "ffffff91111b800f0a888f8a80000aa2222a8ff88f88048a93113b8f0ffac444fe90f10affffff80800a81",
  "0f0affffff911f1baf222aaf22fab988ca8000fa84f00g151/88f00effffff91f11fffffff88f88e80f00e",
  "a2f22e8ff88e88f48e82f02ecfff4ef4f4cebfff2effffff80f00ef5f64eg12/cff44ea2f2feb1f04ec4f4",
  "4e8fff8ff1090a8f480affffff91191b800f0abbbbbb80080fa22a2affffff880f8a82f82aaf2f2affffff",
  "9009fafffffffcccce810f0affffff80080b8f080aaaaaffb10f4f80080a84180ff1090ac8400affffffd5",
  "555ff00f0acf888ac0000ae2222acff88af8048ac2002acf0f0af444ced4454effffffc8888ac1020affff",
  "ffc0080fcf00fae222faf1004ac44f4ed5111g20/5131bf40f0afc8a8afffffffeaaaafffaaafc068af602",
  "2affff2af666eeff030afffffff482fag13/40a0bff464ef622fffffffff5131bf4120ffd4dcecfcccffff",
  "fffdd55dfcffffeeeeeeecc44ceee66fecffccecc4fcece44eecf4fcecc44cffe67efffffffccc4cecd46c",
  "effffffcc4ccfcf44ceee66fefd44ceffffffcc54cff1090fc8400fffffffd5555g13/c0000fe2222fffff",
  "ffc8048fc2f02fcf8f8fd555dfdf010g13/c1020fffffffd1191fcf444fef66fff1004fffffffc4100ff76",
  "f6ecccfeeffffffd5557ff44f6ecccfeec4446ee6666ecffceeddddffceccefcf4f6efffffff6676eg12/c",
  "5466effffffc44cffcff46efffffff5446ed5557fc4546ff1090fff632ffffffff1111ff88f8ff8898ff00",
  "10ff2232ffff99ff8058ff2012fff0f0ffffffff0010ffffffff0f10ff1030ffffffff0090fff01fff223f",
  "ff1014ff001fffc998fff09fag18/8f0f4a8f88ca8ff04afff26a8ff8caff9ddbcf446e8f0f4affffff9f0",
  "14affffff8f804a8f024affffff8f084b8f004aef6ffebf004a8f004a8f98cff1090ed9511fffffffd11ff",
  "fe22f2ec8888efcccfee2222eeffaaec8048effffffdf1f1fcf44ceg12/c0800eg12/c44c4fcf000ee222f",
  "ef1004ec0000fc4f00ff32f2a884f0affffff911f1b800f0acccfce800f0ag12/880f8a820f2a8f0f0afff",
  "fff900f0affffff8f8f0a810f0ag12/8f0f0aa22ffab10ffa800f0a8f9f8ff11b1bfb733bg13/11f1bff9b",
  "9bfffffff3333bfffb9bff179bf3133bff1f1bf557dff1131bfffffff1931bf1131fffffffff1b1bff131f",
  "f333fff1135bf1131bfffffff1090ab9511bffffffb1111ba00f0aa8888aa0000affffffaff88aa8048aa2",
  "002aaf0f0ae444feb0f10affffffa0800aa98afaffffffa0080baff00aa22ffab100faa000ffef544ff109",
  "fb88f04bffffff91115b800f4b8888cb80004ba2226baffffb8804cb82006baf2f6bc444cf90014bffffff",
  "8f804baf226bffffff8888cbffffffa222fbffffff80004bf4104ff33f3fbb7f3fffffffb33f3fb3ff3fbb",
  "bfbfbbbfbfb33f3g13/b33f3fbfbfbff77fffb33f3fffffffb3bf3fbf3f3g13/bf3f3fb33fffb33f7fb33f",
  "ffb73f3ff32b2aca600affffffd3311bd33ffbcaa88ac2200ae2222acff88adb359bc2202aff3f3bc664ce",
  "df210affffffc2a00fc7664fffffffcaa88bcf200ae222faf3315bc2200ac6300ffb898ffac88fffffffff",
  "dddffaff8ffa888ffa888ffaaaaffff88ffa8c8ffa8fafff8f8ffeccfffa898ffffffffa888ffb8a8fffff",
  "fffaaaafff888ffaaafffb88cffa888ffebaag146/1f91b99d11bffffff91911b919f1bbbbbbb91911bb3b",
  "33b9fff9f99959b93913b9f9f9bffffffb3b33bg12/d5d75fffffff9f999f9f911bb3b3fbf5d5ffd5d55f9",
  "5911ff55d5fdd5f5fffffffd5555fdddfffffffffd5555ff7777fdffddfddf5dfd7557fdf5f5fd555dg13/",
  "d5d5ffd5575fffffffd55d5fdf555ff777fff5555fd5555fd5555ff509facc44feffffff9511fb951ffb8c",
  "88faffffffa622fa9ff9fb8c04fa8600faffffffc444fe940ffaffffff8f80fa8502fag18/a622fabf0fff",
  "c444feg151/5490a9d511bffffff95511b844f0f8ccf8ac4444eaf6f2a8ff88a8ccc8a86402a8f4f0affff",
  "ff94410affffff84c00af5420affffffef6eff8f4f0fa662faf5444ec44f4e84500g25/808f0b88898bc4c",
  "d4fe6ef6f9ff99b888d8bffffff8fff0bcfcdcfb2ab2bffffff88898f818b0bffffff808f0f8fff0ba2abf",
  "bb3ab6bf0890bc4dd4f"]

/-- Packed bitset 2 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask2 : Nat := sunMask% [
  "g146/effag20/7g38/aff6ffaffeffefffffeg15/7fbg14/77g13/afff7fbff7fffff7g22/bffbfffffbff",
  "ffffffb7g17/77ffff7g11/77bg10/7bffbg11/77fffff7g18/7bffff7g148/6g22/eefeeffefeffffffff",
  "f66eg15/77ffffeffefffffff6f7fffffffff7fffff7ffeg28/eeefffffff7f7g177/cffeg30/efffffffe",
  "g62/eg158/aefbeg13/affaeffffbg21/efffffdg10/ecfeeffffeefffffff9dfbfffefeeffffffffefeg1",
  "4/9dg11/dg31/bbffcefffffffffeeefffffffffeefffffd7fefffffffeefeeffeg10/7d7g16/eeg22/d7b",
  "bf7f7ffff4dffffcg22/efeeg20/cefffff5cfeffdffffecfeffe6g10/dddffffeffeffffffff7fffff7df",
  "ffffffffd7eeeffffffffdfffffedag38/e66eg21/effff7ffffff67ag14/7e7eg16/dfffffffff77eefff",
  "fffff777ffffeffefccffeg13/efffefdcg10/eeffefffffffdffffffdg17/effeg47/effdg155/6g29/ee",
  "eg28/cffff6g11/edg11/5ffffe7g17/5g17/7g12/eg26/dg11/ef6eg44/5f7g33/7fffffff6fff5g150/5",
  "fffff7g35/77g10/7g11/5g10/dg13/7fff7g29/75fffffd7g10/ddebg19/77ffafeddeg20/c7fffff5ffa",
  "fffffff7fffef7f7eeffffffffddfbfffffbffffffff7feffff5fbfffffff55ffaffd5ffff75fffffffff9",
  "fffbg13/afffff9g11/ef6effffffffbfffffff4fbfffffbfffffffcf7eg16/7g35/7g10/7fbg23/bg15/7",
  "g28/77g41/7g10/77g40/77ffffafefffffffffb7g10/bg12/7ffff77fffff75ag10/5bfffffeffffffffe",
  "feffff77bffffffff77g10/77g437/5dfffd5g35/77g17/7ffff5ffff77g22/7f7g34/dg16/eg17/7g53/4",
  "g15/bf7g192/dffffdg17/7fffffddg22/dg12/5g10/5g11/5dg17/7g23/dfffffdg147/"]

/-- Packed bitset 3 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask3 : Nat := sunMask% [
  "g170/7g41/6ffffffffefffffeg32/77g17/7ffff7fffff7g22/bg17/b7g17/77ffff7g12/7g15/bg18/7g",
  "18/7fffff7g171/eeffeffefefffffffff66eg15/77g15/ef7g18/eg29/eefffffffff7g177/cffeg30/eg",
  "70/eg158/aeffeg13/affaeffffbg21/efffffdg11/cffeg34/eg27/dg35/eefffffffffeeefffffffffee",
  "ffffff7feffffffffeffeffeg10/7g18/eeg27/7f7ffff6fffffcg46/cefffff5ffeffdfffffefffff6g17",
  "/eg17/7g13/eeffffffffdfffffedbg39/76eg21/effff7g23/7e7eg16/dg21/7f7ffffeffffccffeg13/e",
  "fffefddg22/dffffffdg17/effeg47/eg158/6g60/cffff6g24/7ffffe7g17/5g17/7g54/eg44/7g47/7g1",
  "56/7g36/7g22/7g24/7g52/dg29/dg40/7fffff7g15/bg21/5g17/5ffff75fffffffff9g17/efffff9g11/",
  "ef6effffffffbfffffff4g15/cf7g17/7g35/7g10/7g41/7g29/7g94/77ffffafeg10/7g10/bg12/7ffff7",
  "7fffff75ag10/7ffffffeffffffffefeg27/77g437/5dfffd5g35/77g17/7ffff5ffff77g22/7f7g51/eg1",
  "7/7g53/4g15/bf7g192/dffffdg17/7g29/dg12/5g10/5g11/7g48/dg147/"]

/-- Packed bitset 4 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask4 : Nat := sunMask% [
  "g170/7g38/eff6ffffffffefffffeg32/77g22/7g28/bffbfffffbffffffffb7g17/77ffff7g11/77bg11/",
  "bffbg18/7g19/bffff7g148/7g22/efffeffffefffffffff76eg15/77fffffffefffffff6f7fffffffff7f",
  "ffff7ffeg29/eefffffff7f7g177/cffeg30/eg229/aeffeg13/affaeffffbg39/cffeffffeefffffffbff",
  "bg15/efeg27/dg31/bbfffeg10/eeg10/effffff7feffffffffeffeffeg10/7g19/eg24/bff7f7ffff4dff",
  "ffcg47/efffff7efeffdfffffeffffe6g17/eg17/7dg12/eeffffffffdffffffdag40/6eg52/7eg16/dg12",
  "/eg10/7fffffffffcfffeg13/efffefdg15/eg35/eg206/6g31/eg28/effff6g24/7ffffe7g17/5g30/eg4",
  "0/6eg44/7f7g41/efff7g156/7g36/7g10/7g11/5g24/7g83/dg31/bg13/7f7g13/bg21/5fbg15/dg15/9g",
  "17/afffff9g23/bfffffff6g15/df7g64/7g41/7g29/7g41/7g58/efeg21/bg26/ag11/bfffffeffffffff",
  "efeg615/eg17/7g53/4g15/bf7g192/dffffdg17/7fffffdg36/5g10/5g11/7g48/dg147/"]

/-- Packed bitset 5 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask5 : Nat := sunMask% [
  "g146/effag20/7g41/6ffeg11/eg33/7g17/7fbff7fffff7g22/bg17/b7g17/77ffff7g28/bg18/7g18/7f",
  "ffff7g178/efefffffffff77g16/77ffffeffefffffffeg20/eg29/eefffffffff7g177/cffeg260/efffe",
  "g13/affaeffffbg21/efffffdg11/efeeffffeeffffffffdg19/eg14/9dg11/dg35/eefffffffffeeeffff",
  "fffffeeffffff7feffffffffefeeffeg10/7f7g16/eeg23/7fff7f7ffff6g28/effeg20/cefffff7g11/ef",
  "effeeg35/7g10/d7feg16/dg41/6g51/7f7g17/dfffffffff7g21/efcfffeg13/efffefdg23/dg27/eg47/",
  "eg158/6g29/eeeg28/cffff6g24/5ffffe7g17/5g17/7g39/dg95/7g11/5g150/5g42/7g22/5g10/dg13/7",
  "fff7g29/75fffffd7g10/ddfbg20/7ffbffddg43/efffffefffffffffdfbg14/7ffffff5fffffffffd5ffe",
  "ffffffff75fffffffffdfffbg13/afffff9g23/bfffffff4fbg13/cg19/7g35/7g10/7g25/bg15/7g29/7g",
  "95/7ffffefefffffffffbg24/7g13/ag10/5ffffffeffffffffeffffff77bffffffff77g10/77g437/5fff",
  "fdg36/77g17/7ffff5fffff7g24/7g123/cg15/bg194/dffffdg47/dg12/5g10/dg11/5dg17/7g23/dffff",
  "fdg147/"]

/-- Packed bitset 6 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask6 : Nat := sunMask% [
  "g146/effeg20/7g38/eff6fffffeffefffffeg32/77g22/7g28/bffbfffffbffffffffb7g17/77ffff7g13",
  "/bg14/bg18/7g19/bffff7g465/cffeg30/eg229/afffeg13/affaeffffbg21/efffffdg11/cfeeffffeef",
  "ffffffbg18/efeg15/dg11/dg31/bbg14/eefffffffffeefffffd7feffffffffefeeffeg10/7g19/eg22/d",
  "fbff7f7g33/efeeg20/cfffffffcfeg10/effeg50/eeg57/6g53/7g17/dg23/7fffffffefcfffeg13/efff",
  "efdg23/dg27/eg47/eg158/6g30/eeg28/cffff6g24/7ffffe7g17/5g30/eg41/eg44/7g47/7g150/5g42/",
  "7g22/5g24/7g34/5fffffdg12/dfbg23/bfffdg31/bg29/bfffffbg15/5g33/9g17/afffff9g23/bffffff",
  "f4g15/cg66/7fbg23/bg15/7g29/7g41/7g52/77ffffefefffffffffb7g10/bg12/7g13/ag10/7ffffffef",
  "fffffffeffffff77g10/7g10/77g586/eg71/cg15/bg480/"]

/-- Packed bitset 7 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask7 : Nat := sunMask% [
  "g146/effffff7g11/7g43/effefffffeffefff7feffffffffeffefff7g16/e7g10/effeg33/7bff3ffbffb",
  "ffbffffffffbg13/7fff3f3g15/7f3bffffffff3f3bff3f3fffffffff3ffbg23/bffff3bg147/dg16/5f7f",
  "ffeffeefcffeefffffffff6eefffefffffffff7f7ffffdffefffffff6ffeefffffff7fffff7g31/eeefcdf",
  "fff7f5g156/effffffffdg11/8ffaeg19/9fffffffffefffffeffffeeg16/ag23/eeg10/eeg14/efffffdf",
  "fefffffff3fffff3fffbfbfffbffffffffeffag13/3ffffffeffbfffffffbcg14/ef3fffbfffffff3fffbf",
  "ffffbffffffffeg10/7fffffff9effaeafefffffffddffffbfffffffebeg15/afefffffffbfag10/cfeefd",
  "cfeefffffffbeaaeg14/ecafffcg11/eaeffecfefffddg21/7dbfbf7ffbbfefefaffffffffeebffffafaff",
  "cffff7e3feffffffffefeeffc3effffffff7effag14/eafbffc6eeg16/bff7f7bfffcdffffceeg18/eg21/",
  "effffeffffff6feffcffeffcfeffee7g10/e6effff7g12/efffc4eeffffffffefeefffffffdg24/d7g23/6",
  "ag16/6g10/dffffffdg17/7g16/dceg10/6eg10/7bffffffffcfffeg13/efffefcfffefffffffefffefffe",
  "fefdfffffffeg19/eg33/eg15/dfffffdg150/eg31/eg10/7eg10/dffffeeffffeg24/3fffff7g10/c8eff",
  "fc4efffffffffebg10/dfffffffeg26/efeeffffffffefeeffffeg39/7f7g15/6feg17/7fffefffff7ffff",
  "ffeffffceffefffffff5dffff6effefcfffeg32/cg10/6cffeg11/eg37/dffffffdg48/7g10/d7g10/dfff",
  "ffdfffffd7g11/7g16/dfffffdg12/7ffffdg12/bbg14/5ffbbfffffbfffdbbg21/7fff7f3fbfffffbffff",
  "fff7f3bg11/bbfffbfbg10/bbfff1bbfffffffff7g17/bfff9f3fffffffff9f5fff2fffff9g23/bf5fffff",
  "2g15/5f5g51/bg14/bg14/7fffff7ffbffbffbffffffffbffbg32/bg38/bg14/bg12/efeg14/bfbbffbfff",
  "ffefcg12/bffffafffbfffffbeag16/ebaffffffffbebag14/aefffffe9g11/bg11/dbg292/9bffff3bg14",
  "/bffbbg13/bfffbfffffff9f5fff3fffbg13/3f3bg14/7g13/9bg16/7fffdfffffdf9g148/cbfffef7feff",
  "fffff5dffff7fffbg26/c5fff7f7g10/cffef4cg11/e3fbf7g35/eg442/"]

/-- Packed bitset 8 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask8 : Nat := sunMask% [
  "g209/effefffffeffefffffeg15/7g17/7g13/eg37/3ffbffbffbffffffffbg35/7f7bg10/7bffbg11/7g2",
  "6/bffff7bg174/effffeg10/6eg24/efffffff6g11/7fffff7g31/eeeg187/8ffeg30/eg11/eg68/efffff",
  "fffeg17/bg14/effag23/bffffffffeg20/bg11/bfffffbg31/aeefeg13/bg48/cffeffffeefffffffbg38",
  "/efffefefffdg31/bbfefeg10/eeg10/effffffffeg14/eg10/7g19/efbg22/bff7f7bfffddffffdg59/df",
  "ffffdffffff7g11/7fffff7g17/5g72/eg83/eg11/bffffffffcfffeg13/efffefcg15/eg35/eg55/dg150",
  "/eg31/eg33/eg24/7fffff7g17/5g30/eg40/eeg44/7f7g35/7fffffffff7ffffffefffffeg59/cg11/eg1",
  "08/7g22/dfffffdg18/7g54/bg24/bfffdbg30/bfffffbfffffff7f7bg11/bbfffffbg10/bbfff5bbg31/9",
  "g17/2fffff9g23/bfffffffeg15/5f7g66/bg23/bg89/bg27/eg28/efcg21/bg24/efag11/bg14/affffff",
  "fdg24/bg298/7bg14/bffbbg13/bfffbg17/bg13/3f7bg14/7g14/bg16/7fffffffffdg155/eg17/7g53/4",
  "g15/bf7g478/"]

/-- Packed bitset 9 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask9 : Nat := sunMask% [
  "g146/eg18/7g43/effefffffeffefff7g17/7g17/7g13/eg37/3ffbg14/bg17/3g17/7f7bg14/3g11/7g26",
  "/bffff7g148/dg18/7ffffffefffffeeg25/7g17/6fffeg13/7g31/eeefcdg172/dg11/9g33/eg11/eg40/",
  "eeg10/eg42/bg17/bg20/eg11/eg20/bg11/bg33/deffafefffffffffdfffffbg27/efffffffbfeg13/eff",
  "ffeeg46/effeffeffffdg21/7dffff7ffbbg16/bffffffbffcffff7effeg14/cfeg27/eeffffffeeg16/bf",
  "f7f7g220/dg41/dfeg11/eg20/cg23/dg19/efefffffffffeg19/eg49/dg156/eg54/dg10/eg79/eg28/ee",
  "g16/eg77/7g33/7fffff6eg41/eg10/6cg137/dffffff7g34/dg17/dg13/bg14/7g14/bg26/7fffbfffffb",
  "fffffff7f7bg18/bg10/bbfff7g33/bg11/df5fffeg29/bfdfffffeg15/5f5g66/bg20/7ffbffbffbfffff",
  "fffbffbg99/efeg28/cg12/bffffeg10/eeg18/ag26/ag31/dg293/dbffff7bg32/bfffbfffffffffdfff3",
  "fffbg13/7g17/7g31/7fffdfffffdfdg153/ef7g15/7g31/dfff7g17/4g17/7g35/eg442/"]

/-- Packed bitset 10 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask10 : Nat := sunMask% [
  "g146/eg62/effefffffeffeg21/7g17/7g13/eg37/bffbffbffbffffffffbg19/7g17/7bg10/7bffbg11/7",
  "g26/bffff7g465/8ffag30/eg28/bg51/effffffffeg13/7fffbg14/effag20/effbffffffffeg58/7g11/",
  "afefeg22/bg39/cffeffffeefffffffbffbg15/efeg27/dg28/7ffbbg14/eeg10/effffffffeffffffffef",
  "feffeg10/7g19/eg24/bff7f7ffffcdfffffeg46/effffffefeffdfffffcffffeeg49/eeg57/6eg52/7g17",
  "/dg11/6g11/7fffffffffcfffeg13/efffefdg11/efffefffffffdg27/eg206/eg31/eg28/effffeg24/7f",
  "ffff7g17/5g30/eg38/efeeg44/7f7g35/7fffffffff7g72/cg11/eg108/7g22/dg11/dg12/7g40/dg13/b",
  "g24/bfffdbg36/bfffffff7f7g12/bbfffffbg15/5bg32/9g17/2g29/bfffffff6g15/dg68/bg23/bg117/",
  "efeg26/efcg46/efag26/eeffffffdg609/eg21/bg49/cg15/bg480/"]

/-- Packed bitset 11 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask11 : Nat := sunMask% [
  "g146/effffff7g11/7g43/effefffffeffeg14/effffff7g17/7g10/effeg37/3ffbffbffbffffffffbg17",
  "/3f7g15/7f3bg10/7fff3g11/3ffbg23/bffff3g465/9ffbg20/9fffffffffeg11/eg41/eg10/eeg23/eg1",
  "7/bg14/effag20/eg11/eg32/bg14/eg18/bfffafafeg21/ebg26/bfag13/effffeefffffffffeeg34/eff",
  "ffffeffffdg21/7ffffffffbbg14/eebfffffffffcffff7e7feffffffffeffeffe7effffffff7eg18/efff",
  "fc6feg16/bff7f7g192/eg27/dg41/dg34/cfffeg13/efffefdg11/efffefffffffdfffffffeg19/eg33/e",
  "g172/eg65/eg24/7fffff7g10/e8ffffeeg10/ebg18/eg28/eeffffffffefeeg44/7g59/cfffefffffff7f",
  "ffff6effefdg36/eg10/6eg131/dfffffdfffffd7g11/7g16/dfffffdg17/dg12/bbg14/7fffffffffbfff",
  "fbg26/7fffffffffbfffffff7f3bg16/bfbg11/bfff7g11/7g17/bfffbfbg11/7fffeg37/ag15/7f5g66/b",
  "g20/7ffbffbffbffffffffbffbg32/bg66/efeg20/bfffffffcg12/bg15/eag16/ebag26/affffffebg11/",
  "bg11/dg293/9bffff3bg32/bfffbg13/3fffbg13/3f3bg46/7fffffffffdf9g148/cbfffef7g15/7fffbg2",
  "6/cffff7f7g10/effff6eg11/e7fff7g478/"]

/-- Packed bitset 12 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask12 : Nat := sunMask% [
  "fffffeg25/cfffffffffefffeg17/efeg11/eg13/dfdg17/eg11/efefffffffffefffdffffff6ffefef7g1",
  "6/7ffffefeg34/6ffeffeffefefffeg13/777fffffffff67efffff7fffff6fefffffffff6ffff7fffff5g2",
  "5/dg10/5ffff7g17/55ffff5fdfff7ffffffdg15/7f7g16/7dfff7fffffdfddfffd5fffff7g441/cf5g21/",
  "cfccg28/4feffffdfffffeg20/7f7feg15/ddff6fefefffffffff4g10/6ffefffffeg56/6g11/eg10/dg17",
  "/77fffff7g22/77g10/efffeg14/cfeeg10/eefeefefffffffffefffffcg11/efeeffffeefffffffddffff",
  "fefeefffffffeefeg14/dg41/edfdefdg11/eeefefffffffeefffffcffefffffeffefeeffefefffffffffd",
  "g17/eeg11/eg10/dffffddeefff6fffffffdg20/eeeeffff4cffeeefffffffffcefffff74ffffefdfff6fe",
  "ffeeg18/7g16/77fffff6fffdffdg10/4dg46/6fffffffffeg41/7f7g17/dg11/dg11/efffffffefdfffeg",
  "13/efffefdfffffffcfffffefefffffffdfffffffcg19/eg25/efeg23/dg12/effff7eg17/cffeffeffff7",
  "ffffffeffffffffcg14/dg10/deffffffffdf5g15/effeffff5fff6f7fffdfdfffff5g10/6g36/7cg21/ec",
  "ffff6g11/edg11/5ffff67g12/efff75dg16/7fffffcdfffffcffdffdg20/dffdg35/dg47/dg20/dg150/5",
  "fdg27/dg12/7g16/dfffff5fffffffdffdg11/7f7fff777g21/7f7fffddfffffd7g12/eefdf5g15/effeef",
  "efdg29/7fefffffefffffefcfdfeg17/efffffff6fffffff5fff6fffefdfdg11/5effffffffcf5dg14/eff",
  "effcfecffffcfffffeg17/4g12/effcg13/5fffff7eg20/ef6g11/7fffdfcffff7g41/7g29/7g16/7fffff",
  "f7g17/7ffff7g17/77fffffffeffef7eg15/7ffffefeefffffdg22/6ffff7g13/eg14/77feffffffffefff",
  "fff75dffff6g11/5fff775dg435/5ffffdffdg15/dg12/7dfff77fffffffffdg12/5fffff7fdg20/7f7g16",
  "/77g11/dg11/5g292/dffffdg18/dffffddg22/dg12/5g10/dg11/5dffff77g11/7fffff7g11/dfffffdg1",
  "53/"]

/-- Packed bitset 13 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask13 : Nat := sunMask% [
  "fffffeg25/cg31/eg13/eg13/dg54/effefff7g16/7ffffefeg34/6ffefffffffefffeg13/7f7g17/7g17/",
  "6ffff7fffff5g25/dg10/5ffff7g23/5g12/dg34/7dfffffffffdffdg10/7g443/5g21/cfccg28/4g71/4g",
  "10/6g65/6g11/eg10/dg17/7ffffff7g22/77g14/eg14/dfeeg26/efffffdg11/efeeffffeefffffffddff",
  "fffefeeffffffffefeg14/dg41/edfdg26/eefffffdffeffffffffefeeffefefffffffffdg17/eeg22/dg1",
  "1/6g28/effeffffffffeeg10/cefffff7fffffefffffefeffeeg35/7g10/dffdg58/6fffffffffeg41/7f7",
  "g17/dg31/efffffeg13/efffefdg23/dg27/eg25/eg180/6g60/cffff6g11/edg11/5ffffe7g17/5dg16/7",
  "fffffdffffffcg26/dffdg104/dg150/5fdg40/7g22/5g10/dg11/7f7fff7f7g28/dfffffd7g13/eg19/ef",
  "ffefffdg43/efcfdfeg33/5g23/5g27/efffffcfecffffdfffffeg17/4g15/cg13/5fffff7g35/7fffdfdf",
  "fff7g41/7g29/7g41/7g53/7ffffffeeg33/7g13/eg17/eg15/77g21/77g437/5g41/77fffffffffdg12/d",
  "fffff7fdg22/7g358/dg28/dg12/5g22/5dg17/7fffff7g17/dg153/"]

/-- Packed bitset 14 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask14 : Nat := sunMask% [
  "fffffeg57/eg13/eg13/dg19/eg37/efff7g67/eg19/7f7fffffffff6g36/5g41/7g17/77ffff5g47/7g17",
  "/dffffff7g499/eg80/6ffefffffeg56/6g11/eg10/dg24/7g22/77g10/efffeg14/dfeeg32/dg11/efeef",
  "fffeefffffffddg17/efeg14/dg42/dg16/eeefffffffffeeffffffffeffffffffefeeffefefffffffffdg",
  "18/eg22/dfffffdg58/cfffffff4g12/effeg19/7g17/7fffffffffdg61/6fffffffffeg43/7g17/dg31/e",
  "fdfffeg13/efffeg25/dg27/eg206/6g60/cffff6g11/eg12/5ffffe7g17/5g23/dg292/5g42/7g22/5g10",
  "/dg13/7fff7f7g28/dfffffdg13/eg20/efffeg35/eg11/efdfdfeg17/eg15/5fffffffffdg13/5fffffff",
  "ffdg17/eg19/eg17/4g15/cg19/7g46/7g41/7g29/7g41/7g53/7g41/7g13/eg17/eg15/75g21/77g1155/"]

/-- Packed bitset 15 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask15 : Nat := sunMask% [
  "fffffeg35/eg35/eg13/dg19/eg23/efffdfffffffffefff7g61/eg63/6g36/dg10/7g30/dg59/dg591/7g",
  "88/dg18/7fffff7g22/77g14/eg14/dffeg10/eefeefefffffffffefffffdg13/eeffffeefffffffddffff",
  "fefeefffffffeffeg14/dg42/dfdg26/eeffffffffefffffeffffeeffefefffffffffdg18/eg22/dffffdd",
  "eg12/dg28/4fffefefffffffffcfffffffeffffffdfffffeffeg19/7g27/dffdg58/efffffffffeg41/7g4",
  "3/efffffffeg23/eg25/dg27/eg25/eg43/7g29/7g15/eg37/7g41/7g10/6g37/cg22/cffff6g11/edg16/",
  "6g13/eg28/dffffffcfffffdg128/dg150/5fdg40/7g22/5fffffffdffdg13/7fff7f7g27/ddffffff7g13",
  "/eg23/eg49/cfffeg17/eg87/eg17/cg15/cg13/5fffff7eg34/7fffdfdffff7g41/7g29/7g23/7g17/7g2",
  "2/77g12/7eg15/7g36/effff7g13/eg14/7ffeg15/77g17/5ffff7g437/5g23/dg17/7g10/dg12/dfffff7",
  "fdg22/7g620/"]

/-- Packed bitset 16 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask16 : Nat := sunMask% [
  "fffffeg35/efffeg45/dfdg17/eg11/efefffffffffefffdfffffffffefff7g61/eg53/efffffffff6g10/",
  "5g25/dg10/7ffff7g23/5fdfff7g41/7g13/dfffd7g586/7ffefffffeg79/dg18/7fffff7g22/77g10/eff",
  "feg14/dffeg10/eeg20/cg19/eeg14/efeeg25/dg42/dfdeg13/eeefffffffffeefffffeffeg14/efeffff",
  "fffffdg18/eg11/eg10/dffffddg13/dg28/cg15/cfffffffeffffffdffffffffeg19/7g17/7fffff7fffd",
  "ffdg10/5dg46/efffffffffeg61/dg11/dg21/dg21/eg17/efffffffdg27/eg25/eg38/effff7eg17/eg10",
  "/7ffffffeffffffffeg61/7fffff7g11/7g10/6g37/cg21/edffff6g11/eg12/dffffeg13/efff7ddg22/d",
  "dffffffffdffdg107/dg20/dg150/5fdg63/5fffffffdffdg11/7f7fff7f7g23/7fffddffffff7g12/eefd",
  "g20/eeg35/eg13/cfffeg17/eg23/eg16/eg10/5g18/eg16/eg17/cg29/5fffff7g23/6g11/7fffffdffff",
  "7g41/7g29/7g16/7g24/7g31/eg21/7g13/dg22/effff7g13/eg17/eg15/75dg16/5fff775dg1153/"]

/-- Packed bitset 17 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask17 : Nat := sunMask% [
  "fff9fag13/bffffebg10/eafffafffafag12/cbf8faffffffcffcfeg13/df8fbddg10/cff9ffcffffaffff",
  "fffffbfbeffffffcfffffffbfaa9f3ffffffffbff3fbe4g10/e6fefeg18/abf1fabffffbeff6fefff9ffff",
  "fffff6f6ffb1f3fbffffffe4fcffbff1fbfffffffdfdfbaffffaf4fffffffb3g16/77f93ff3g14/3bg10/b",
  "dfff9bb3bf9f9fffffffffdfb33fffffffb3f3bf93f3bffffffff3bbbf9f9f3ffffffffbfbff9f9f3fffb3",
  "7g439/a8fffeffffffbbffbg31/89ffff8fffeecfffffffffeeg12/9dffafffffeeg12/dffffeg22/efffa",
  "ffabffbfeffffffb7fbff95fffbffffffaeeafff7bbfbg15/9feafaffbffffffd6abfbfffffffcecg14/df",
  "b9fb8fa9fffffffffdbfffbfbffbf6bfffffbbfffafbfeg16/abfffffffeeaaaeabag14/cbf9bbcfbffaff",
  "cceedfcdeeffffffd8f8abcfabaag12/cf8g10/999fbcfcfeeff99g21/7b37bffdf3bg13/eaaaffffffffe",
  "8fffffabaeffffffffe6eeffa36ffffffff483fbg14/9afbffcf7eg14/df3bf4976fffffffefffeg25/eff",
  "feg13/dcffffdff4efffffffcffceffef7g14/cdf7g14/cff6fffffffffdg11/ef5fffffffffeff6g10/77",
  "g14/affefeff22fffffffceg10/effffffff5ffdff5eg13/eff32g13/cff5fffffffffbfbg11/76fffff6f",
  "ecffeefffffffff77ff4ff6effffffe6f6fefef6fefffffffdffffcffcefdg12/7f76eg12/e5f76g13/cff",
  "f7eg12/dfff7ffff5ffff8beg14/bbffff9cfeffffffffaebffffbfeffffffffccfffff99efffag10/a89e",
  "ffffffff9f9eg14/ccdffff89fffffffff999ffffcffffc9defffedg20/9fff7fffffffaff3effff3eg13/",
  "cfe4efafeg11/ebefffffff9fe17fffe3ffffffff9fe86fcfe47g10/9ff8fef6ffff9fffffffffbff7ffff",
  "ffff3g17/efeffe6f6ffffffffcg17/cg17/d2f2ag13/c6fe6fdff23ffffffffbfbffefff7ff6fb6ffffff",
  "eecff7eg12/c4cf7efffffffeeffeg12/cdffffefcffecfcffeg20/cf7fc5ef7eg12/cfcffefffffffddff",
  "fffff7fffdg13/7g15/dg29/dfffffd7ffffdfffffdffffddg10/7f77ff7ff7fffffffffdfffffdg10/ddf",
  "ffffdf7g10/9aabdf33fffffffb7ff7ba4ffeag24/afffffeff6eebffffaeff6fef5f16affffffb5ffabed",
  "fbfaffffffaffefbaff07afffffffffdg11/56ffffbfbbaf3fffffffff7f7ff82fffbfffffff2f2fbaffaf",
  "bffffff8affff8bf0fbaffffbcff4ffd6f7ffffffff9ffffbg12/eeg22/bffffbfef1ffffbf3fbbff3ffff",
  "fffb3bf3fb3ff3g14/3bf3g13/bbbg16/3bf3ffffffff3ff3fbfbf7g13/bfbg17/bg11/ef6g14/3f3bfd3g",
  "17/3f3bg13/ebf0afffbg11/a32g13/cfefefffffffcaafafffa13ffffffffbbbffdfbf7ff6b57fff99aff",
  "afbeg14/affafffffffffbfaffbbaag21/9fffffdcfffe9dafffffffff98effbbfaffffffffabaafff9abf",
  "fffffffbb9ffffbfbfffbbg441/cg13/bfbdffffbg12/eeefffffffff9d9fff8fadffffffffdfddffdcaff",
  "bffffffff89fb8dbffbg26/9fffcfdg321/80g10/e6fffff6g10/8ag10/8g23/98f9ffc1fbg27/bg11/4ff",
  "ff"]

/-- Packed bitset 18 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask18 : Nat := sunMask% [
  "g149/afff3g15/7g37/bfafffffbfffffeg19/3f3fbfffffff6g21/bfffffbg31/bffbg14/bg19/3g17/bb",
  "ffffffff3f3bff3f3g36/bffff3g441/8g57/eg35/eg17/eg26/effefffffeg13/7g42/eg11/eg10/dg24/",
  "eg22/7g11/afffeg16/ebg35/bffffffffcfeeffffeefffffff9ffbbg20/eg55/bbg13/eeeg10/efffffff",
  "feffffffffefeeffefeffffffff7d7fbg14/defbffeffeg14/dfbbf7d7g65/6g12/effeg19/7g17/6g71/6",
  "g53/7eg16/dg23/7fffffffffdfffeg13/efffeg13/efffefffffffdfffffffeg19/eg206/eg60/effffeg",
  "24/1ffffe7g11/eeffff4g11/bg11/9g45/eg312/dg24/7g16/dg23/dg13/aag23/ag33/7fefffffafffff",
  "efdf9feg10/bbfffbfag11/bfff1g33/bf3g15/ag29/bfffffff2g15/eg68/bg23/bg119/eg20/3g17/bfb",
  "g35/bag17/effffffffefffffff1bg10/bfffffffff7f5ffffdfbffffbg15/affbg16/ag22/dfffffdg18/",
  "bfffbg19/bbg22/bg441/eg21/bg25/dg23/cg13/9fbg480/"]

/-- Packed bitset 19 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask19 : Nat := sunMask% [
  "g169/eg39/eg11/eg69/bg21/bffbg14/bg17/bfbg17/bbg14/bg14/bg23/bffffbg441/cfffeg43/9ffff",
  "fffffeg10/eeg41/eg35/eg13/dfffbg17/bg32/eg32/bffeg30/bfffafbfeg49/bfbfffffffafffdffffe",
  "ffefffffffdfceg21/eg17/efeffff9g23/bfbffffbbg13/eeeefffffffffefffffebfeffffffffeeeeffe",
  "befffffffffeg18/afbffeffeg16/bg196/eeg28/dfffffdg66/effcffeeg13/cfffeg13/efefefffffffd",
  "g26/eeg206/edg58/eg30/dg16/ebffffeg12/bg57/efeg71/abg10/bg11/bfffffffffcfffeg13/ceffeg",
  "38/eg23/eg23/eg174/bbffffbg13/bfffffbg41/bfffffffffbg17/bfbg11/bg33/bfffbfbg15/eg35/bf",
  "ag84/bg23/bg14/bg17/bg17/bg66/efeg14/bfbbffbg17/bg17/bfag16/ebag26/eefffffeg12/bg11/dg",
  "585/eg21/bg45/dfffeeg12/dfffffffbg355/9g65/dfdfffbfbg44/"]

/-- Packed bitset 20 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask20 : Nat := sunMask% [
  "g60/dffdffffffffdffdg15/dg16/dffdg27/dg172/dg41/dfdg45/dfdg15/dfdg609/dg66/dg22/dg89/d",
  "g19/dg33/dfdg15/dfdg35/dg65/dg17/dfffffdg17/dffffddg57/ddffffdg11/dffdg38/dg26/dg56/dg",
  "20/dg38/dffdg33/dg47/dffffdffdffdg47/dg17/dg179/dg35/dffdg26/dg23/dffdg11/dg11/dg56/dg",
  "59/dg241/dg10/dg30/dfffffdg11/dg213/dfffffdffdg26/dg50/dg170/dg38/dg44/dg23/dffffffffd",
  "ffffdg89/dg36/dg902/dg29/dg11/dg23/ddg47/dffff"]

/-- Packed bitset 21 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask21 : Nat := sunMask% [
  "g45/bfbg13/bfbfbfffffffffdg15/dg16/dff9ffdffffbfffffffffbfbfffffffdg13/bg11/bfbfdg37/b",
  "fbfffffbfffffffffdg15/dfffbfffffffdfdg19/bfffffbfdg730/bffbffffffffbfffff9dg10/bffffff",
  "ffbg17/bg17/bg29/bff9g17/bg13/bffffbg32/bbffbg16/bffbbffbffbg18/ddffffdfbg15/dfbg11/bf",
  "ffdfffffffbg23/bbfbffffbbg14/bbg16/bbbg26/dg18/bbfbg23/bffbg201/dg20/dg38/dg36/dg17/dg",
  "29/dg10/dg47/dg17/dg30/bfffffdg11/bfbg15/dfffffffbg17/9fffffffffdg17/dfdfffffbg11/bfff",
  "ffffffdg28/bg11/bffbg26/bg23/dg17/bffbffdg14/bg11/9g21/bg52/dg35/dfffffffffbg317/bffff",
  "bg13/bg47/bfffffffffbfbg17/bg11/bg36/bffbg14/9g17/bg11/dfffffbffbffbg23/dg41/bg13/bfbg",
  "13/bbffbfbfffbg15/bg15/bbbg16/bbfbg13/bfbg17/bg17/bg28/bffffdbg19/bg15/bfbffffbg11/bbg",
  "14/dg11/dfbfffffbg11/bbffffbfffffbdg77/dfffffdg950/d9g28/bbg35/dffffd9g41/dffff"]

/-- Packed bitset 22 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask22 : Nat := sunMask% [
  "g145/7ab661ff348ffffff15915115814517f1409d89c81589409d8ff89d99dfbfabea1f81511f85d2fff1",
  "40ddfdc855c5561591d93fa362fffffffff359ffffff9da9f89dffd83f816ff1f805g12/519f9151810059",
  "f000f98888d18a40f9ae8cd9888f73b22f5f80745f8582f1800f55840875c46651f551ffaaaa518100ff8a",
  "a8ffffff55f44fdd8fa85f806fffffff55f64cffffff5ff555dffccc55f454ffffff55fcf4ddfedcddfccf",
  "77f7665ffc547ff6f6f5ff44ffffff5ff5575ff5557ff6ff55f454fff74cffffff5df55dfdffdf55f44fff",
  "8a0415ff08ffffff5dff1515f80015f0009d88f89f88009d8e88ffffff77a3225fa858fffffff5f0005784",
  "6055d55f159551ffaaaaffffffff8208ffffff15a00c9d8f989d8acffd8a8c9bfa88ffffff99f9999ff888",
  "99f888f98888998888d99e88998a8fffeeee9f8cd89f8cfaf98888d98c88ffeeeeg12/99d99dfffa8fffff",
  "ff99e8989d8f88d988cff1fff555ffccffffff5ddfd511ff9f11ff9599ff8c118f84998faf99afcf33bfa6",
  "5f8fd43fafaeffffffd98facf5cfd6ffffff3fafa633efa6ff8f8cfffffff9af8cffffff118fcff39fc415",
  "f2f8ffffff11919199a88811f08199889851988099fefa9f8f8f33f3b75fc4d49f8ccaf98081f18480ffff",
  "ff9191d13faaa251808aff8f8fffffff31a8f89d8f8d37a2efff988cd1fa48ffffffd19911d19911d3f820",
  "fd8888d5ccffd98f98fffffff3aa22df88d0dfccc6f18820d18d00ddfccedf99dfffaa22d9a888ff8f0fff",
  "ffffd1ac08dd8f88d1884ff1880c11f20dffffff15919d13911d11f1fd99898c99888c99ae8ef9888f33a2",
  "2eff80dc3f86ceff810c5184fcf5e44e11d55dffffff91800cffc64cffffff55e44ebfbfbf33a26g151/1f",
  "f649ffffff1fff51ff84411fff61ff8cc93fae63ffffff9f8ccf7fe6673f845f9f84c3fff4ff5f8441ffff",
  "ff5fd5553fef63ff8441ff8649ffffff1fa6c99fffe99fa46ff3fa2799fa88ffffff19f51111f01099f889",
  "9ff88811faf499fe88f9fc8f77f666ffffff1ff482f5f44651ff0255f44611f1513ff22f19f000fff208ff",
  "ffff11f8089dff881ff04g146/1c8g14/11d11f5dc45f11f01f99c89f3fcf1fbbeebf9ff89f3be23fbfe37",
  "f1fc49fffffff5fc49f55d55fffffff7ff23f11c03fffce5fffffff11e01fbfefbf99c8fff39a04g12/139",
  "911f3bb3313f820dffccc1398f8bb9eca9f9c8f37ba621f98509f9f9af7dff4db9c8857dcf6ffffff3fbaa",
  "2179804fffa2bffffff13b8289fffc8bbfaeff5fc4411ff08fffffff19951118080f1f0449f88881f88809",
  "98e8899888f33b3337fa2721f9f93f1810251f4015dc4469999d93fa22231c080ff822affffff51a0089dc",
  "f8951824fffffff1fff19g14/8084fff2329f88881f88019f8e889f88cffff2621fc2501f848fffc200dfc",
  "ccc5fc4461fb9f1ffa22affc020ff821cffffff5fe4fc9f8f881f804ff7bf2e15f2ffffffff15d91b15910",
  "a15f80affffff15980a9d9e8a9f999f37b22a1f937b5f9ffef5900a55940b55d44f9d99fb3ff22a3fb22af",
  "fd64effffff55f4cf9d9f8a9d984ff1f8f511f3fdffffff55d5f59581f51ff2fff988fdffffff99cffd9b8",
  "8ffbfaaff1f88fd5fd5f7f180f5518cf555cff7g12/1180f5ffa2g14/9dfffdfffffff18f045ffa0ffffff",
  "f1fb91515f91733fba699888c11af04dd8e8cf9999f3baa261f98541f8cc6f188f4d18c04ffffff11b9753",
  "faa26199915ff8a4cffffff51e80c9d9f8c33aa6ff98c8cd9fb8cfffffff9999bd98898dffcccffffffd98",
  "888ddcecfd9888ffbaaaadfbcd8ff8c8aff8a88f9cc88ffffffd9d9dfffaaaad98f8aff8a88ffffffd9a99",
  "fffafaad9a9cg146/3bf3ff1ff1ffffffff19f1ff19f9ffffffff99f9ff3ff1ffddf9ff9bf9ff3bf3fffdf",
  "5fff9fbff19f1ff19f1ff5df5ff99fdfffbf3ff19f1fff9f1fffffffffbf3ffddfdff19f5ff1d915f1f288",
  "fffffff9999ff1a000fffffff988f8f18800f98ecfffaaaff3a262ff8250ff8f82f39111f3c502f5c446f9",
  "91f1ffa22fffffffff8208fffffff7e6fefdcf88f1804fffcf565ff64effffff5ff5f7dfccce5ff447dfcc",
  "ce5fcd46dfcecedfcdcf7fe6665fce565fc4ceffc446ffeeeeffffff5fd55fffee665fc446ffc64effffff",
  "5fef5edfffcedfe46fff890ff1f318g12/11f11111fff0999999118980bbafeab9898f33f3335fd5551fb5",
  "93f18100f98f8f55c547119151ffabaa11810g13/11a1189d8f88518f4ff38a0411f208ffffff19f311118",
  "20011f2009ffa88919a82d9ce9899faff33a2221f825c1f9692ffffff598600f7e666159351ffe22255c64",
  "4ffa2aaffffff1ba388bdff8835f24g146/9888c13fe4cffffff11991151880011f82099888ff18800998f",
  "8899888f3faa2ffffc541fac82f3aa22518f00f5cc4651f9513faaa2ffffffff8f88ffffff31aa08ffffff",
  "1f8c4f"]

/-- Packed bitset 23 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask23 : Nat := sunMask% [
  "g145/7ab661ff348ffffff15915115814015f1409d89c81589409d8ff89d99dfbfabea1f81501f85c2fff1",
  "40ddfdc855c5461591513fa362fffffffff359ffffff9da9f89dffc81f814ff1f804g12/519f1151800051",
  "f000d98888518800d98e88d9888f73a22f5f80505f8482f1800f51840055c44651f151ffaaaa518000ff8a",
  "88ffffff55e44fdd8f885f804fffffff55f64cffffff5ff555ddfccc55f444ffffff55fcf4ddfeccddfccf",
  "77f6665ff4547ff6e6f5ff44ffffff5ff5575ff5557ff6ff55f444fff64cffffff55f55dddffdd55f44fff",
  "880415ff08ffffff15ff1115f00015f0009d88f81f88009d8e88ffffff37a2221f8050fffffff5f0005584",
  "0055d557159151bfaaaaffffffff8208ffffff15a0089d8f889d88cff9888c99fa88ffffff99f9999ff888",
  "99f888998888998888998e8899888fffeeee9f88d89f8cfaf98888d98c88ffeeeeg12/999999fffa8fffff",
  "ff99a8889d8f889988cff1fff455ffccffffff55dfd511ff9f11ff9599ff8c118f84998f8f998f8f33afa6",
  "1f8fd43fafa6ffffffd98f8cf5cfc6ffffff3fafa633afa6ff8f8cfffffff1af8cffffff118fcff18f8411",
  "f2f8ffffff11919199888811f08099888811888099fef89f8f8f33b3b35fc4d49f8c8af18080518480ffff",
  "ff1191d13fa2a2118080ff8f8fffffff11a0f89d8f8833a2efff888cd1fa08ffffffd19911d19911d1f800",
  "d98888d5ccffd98e88fffffff3aa22df8850dfccc6f18800d18c00ddfccedf99dfffaa22d98888ff8f0fff",
  "ffffd1a808dd8f88d1884ff1880c11f20cffffff11911d11911d11f1fd99888c99888c998e8c99888f33a2",
  "2eff805c1f848eff800c5184fcf5c44e11915dffffff11800cffc64cffffff55e44cbfbfbf33a26g151/1f",
  "f649ffffff1fff51ff84411fff419f8cc93fae63ffffff9f8ccf7fe6671f845f1f84c3fff4ff5f8441ffff",
  "ff5fd5553faf63ff8441ff8649ffffff1fa4499fffc91f844ff3fa2699fa88ffffff11f11111f00099f888",
  "9ff88811f8f099fe8899f88f77f666ffffff1ff482f5f44451ff0055f44611f1513ff22f11f000fff208ff",
  "ffff11f0089dff881ff04g146/1c8g14/11d11f55c45f11f01f99c89f1fcf1fbbeebf9ff89f33e23f3fe27",
  "f1fc49fffffff5fc41f55d55fffffff3fe23f11c01fffc65fffffff11e01fbfefbf99c8dff39804g12/139",
  "91133bb3313f800dfdccc1398f09b9e889b988f33ba221f98509f9f8af7dff4db9c8857dcf6ffffff3fba2",
  "2139800ffba2affffff13b8089fff88bbbaeff5fc4411ff08fffffff19111118000f1f0009f88881f88009",
  "98e8899888f33b3333fa2721f9f93f1800051f40055c4469999d93fa222118000ff8208ffffff11a0089d8",
  "f8811804fffffff1fff19g14/80003ff2229f88881f88009f8e889f888f3ff2221f80501f848fff8000dfc",
  "ccc5fc4461f91f1ffa222ff8000ff8208ffffff5fe4fc9f8f881f804ff7bf2e15f2ffffffff15911b15900",
  "a15f00affffff15980a9d9e8a9d999f37b22a1f915b1f9ffaf5900a55940a55d44e9d99db3fb22a37b22af",
  "fd64effffff55f44e9d9f8a15904ff1f8f511f2fdffffff55d5f51180f51ff0ff9988fdffffff998efd998",
  "8ffbbaaff1f80f55fd5f7f180f55184f555cff7g12/1180f5ffa2g14/9dfffdfffffff18f041ffa0ffffff",
  "f1f991511f91533fa2699888c118f04998e8c99999f33aa261f88541f8c86f188f4518c04ffffff1199553",
  "faa26119915ff8a0cffffff11a80c9d8f8c33aa6ff9888cd9fa88ffffffd99999d98888ddfcccffffffd98",
  "888ddcecfd9888ffbaaaadf88d8df8c8aff8888d98c88ffffffd999dfffaaaad98f88ff8a88ffffffd9a88",
  "fffafaad988cg146/3bf3ff1ff1ffffffff19f1ff19f1ffffffff99f9ff1ff1ff99f9ff99f9ff3bf3fff9f",
  "5fff9f9ff19f1ff19f1ff5df5ff99fdfffbf3ff19f1fff9f1fffffffffbf1ffddfdff19f5ff19915f1f208",
  "fffffff9999ff18000fffffff988f8f18800f98e8ffbaaaff3a222ff8050ff8f82f19111f18400f5c446f1",
  "91f1ffa22fffffffff8208fffffff7e6fefd8f88f1804fffcf465ff64effffff5fd5f7dfccce5ff446dfcc",
  "ce5fcc46dfcecedfcccf7fe6665fc4565fc4c6ffc446ffeeeeffffff5fd5577fe6665fc446ffc64effffff",
  "5fef4edfffce5fc44fff890ff1f308g12/11f11111fff0999999118900bbafaa99898f33b3335fd5551f95",
  "93f18100d98d8f55c546119151bfabaa11810g13/11a1089d8f88118f4ff18a0411f208ffffff11f311118",
  "20011f2009ffa88118a00998e8899faff33a2221f82501f8682ffffff51860077e666119351ffa22255c64",
  "4ffa22affffff11a2089dff8811f24g146/9888c11fa08ffffff11991111880011f80099888ff18800998e",
  "8899888f3faa2f5ffc541f8c82f3aa22518f00f5cc4611f9513faa22ffffffff8f08ffffff11a808ffffff",
  "1f884f"]

/-- Packed bitset 24 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask24 : Nat := sunMask% [
  "g146/effffff7g10/d57fffef6ffff7effffdedg20/effeffc5f5ffeff6fff5f5g15/7g17/77fffffffffe",
  "ffeffffffffdf7g151/7ff6eg10/575fffffffdg10/7ffff7dffffddffcfff7fff67ffdf5g11/6g17/7fff",
  "fff7ffc75ffffecffffff7ff77ffdffff75f57fffdf6f7fffefffffff5dffff7fff6ff5f6e4ddddffffff7",
  "7g12/77ff767ffdfefffffff5fdf4g12/77f777g15/66efffffffffeeedddfffffdg153/7fffeeffffff5f",
  "fff7ffffffbbfffdffffed3fbg15/3ffff67fcff47fefeeg38/cfecffffffffefeeg13/3bffffffffeffff",
  "ffd5dffdf9afffffffffddcffd7bbff3g12/33fff77fcff4dfdffffbeff3g12/bfbff3ffffff73fffbg12/",
  "3faffa9dffffb7bffffff8effffaeefffffffdfdfff9fffffbfafafffcg13/afffffffbfafffffdf8fffee",
  "efdfffeg34/eg10/eefffffeffffdfff7993ffffabffffffff7dffff7ffbff7f3fdffddfdffbffffffefef",
  "fc8bff7eb3effffffffe6eeff81fdg26/802dffc67cffffffffe66effffbff7b77g151/7g11/5fff75ffbg",
  "11/dfed3fbf73g16/77bfbfffffdg25/77g10/65ff9f69ffffff3fbfebffffffbfbf7ff3fb2ffbfaaeffff",
  "ff7fff7775ff3ffbfaaddffced7bfff7dffefcf9fcbffffefeffffff7ff6e6f5f7f6g33/72cg12/ddffbff",
  "ff1g147/3eag20/7fefffb1ffbfddfeff3fff3fbfffff9ff9bfffffffbfe7g39/7cf3fffce7fffffff3fe3",
  "3fbfefbfbdfffff7de6g13/57dd7fffffffb3faafdffcff3bbfffbffeff9fdcbfffffff3f9fffdg35/77ba",
  "3ffffe2fffffff7fbbff9fffffbffbfff7g17/5ddfd71afbff1fffcdfcdfdffffffbffff8dff9bf33fb3b7",
  "feg10/389g34/bf3bg12/bdffbg13/7g39/77dg17/7ff7f75fd7ffffd7f7g12/7ffff7ffffffffd777ffd7",
  "ffffffff7fffffdfdfffffff7ff7ffbg13/77ffff3ffffffffbbbg18/bffbff77ff7f3ff7fb7ffffff7f3f",
  "bg15/bfbffffff3ff33bfff77g10/7ffbfffffbffffff1fag15/5f5ffbfafffbff2ffffccg14/9bc8ffbfe",
  "affbfefffdfd7fff5f5g28/c5g20/9g12/7af3f7g11/7fff7ff7ff3fb3ffbfffeffffbbf3ffffffffbffbf",
  "3fefff3fffff7feffffbag15/bbbf7g15/ef7fffffffffefffbfbg11/eceg16/dfffbfffffffefffffffff",
  "bffbfdffeg10/eabfffffffffeeg21/bfbfffffffffbffffffeg11/ebbfffefag296/9f9bffff3bg14/7ff",
  "7ffffffffdfdfdfbff33fffffffffbbff3fbfbg13/3f1f1g15/7g29/7fffdfffffdf9g148/89fffff3feg1",
  "3/5g10/ddddfdg14/ddff77fff7ffffff7ff7fff59g15/77g10/7fabg22/ag303/3ffeg14/71ffffb3faf6",
  "ddfeffffffffbffffbg15/dfe5ffef6g18/73fbg19/effffff3g11/3ffdff"]

/-- Packed bitset 25 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask25 : Nat := sunMask% [
  "g146/effffff7g55/effe7ffffeffefff5g17/7g31/eg304/eg23/eg32/7fffefffdfffffffff7fffeg13/",
  "7g19/7eefffffffffeeefdg185/bg33/effefffffeffeg40/eeg10/eg114/bg11/bg17/bg15/9effffaeff",
  "ffffffdfffffbfffffbfeg29/afffffdfffffffffdg38/eg10/eeg10/dfffff9bffffabg40/efeffe8ffff",
  "ebfeg14/e1g28/e2fffffffeg16/bffff7g193/bg70/eg11/eg14/bfbfffbg23/bg11/bfffffffefefffff",
  "ffffeg13/efffffeg49/dfffffffbg148/ebg53/9g10/e7g40/eg18/bg18/eg26/bfeag16/eg57/7fabg16",
  "/bg33/7fffff3effffffffeg17/afffdg10/eg10/7eg37/bbg16/bg76/7g11/7g29/7g36/bg14/7g37/bg1",
  "3/bfffffff7f3g17/bfbg10/bbfff7g11/7g15/dfbg15/dfdg35/8fffffag15/5f5g66/bg20/7fffffbffb",
  "ffffffffbffbg32/bg66/edeg20/bfffffffeg17/eg10/eag33/bfbfffffffffbg19/bbg302/9f9bffff3b",
  "g14/7g17/bfffbfffffffffbfffffffbg13/7g49/7fffdfffffdf9g148/e9fffff7g15/7g31/dg21/5g17/",
  "7g36/eg441/"]

/-- Packed bitset 26 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask26 : Nat := sunMask% [
  "g213/dfdfffffffffdfdg213/eg47/dfffffffefffdg49/eg13/dfffffdfdg355/efffffdffffeeg40/ecg",
  "10/eg73/bg10/dg11/bg12/bffffbg29/bg159/bfffffabg24/dg22/bffffbbeg15/bg35/efcfffffffffe",
  "efffffbg269/e9g11/bffffffbffffffbfbbffbfbg21/bfabdfffeg18/bffffffeg11/eg40/bcg12/ddffb",
  "ffffbg176/bdg10/bg11/bff9g71/bffbfffffbdg43/eg17/dbg13/dg56/bff9g36/bfffffffffeg82/bbg",
  "12/bfffbg79/dg59/dg15/bg66/bg27/bfbg43/9fbg53/9fffffbg17/dg50/dg15/bg25/bbffbg11/bg13/",
  "bg35/bbg34/bg14/deg20/bfffffffeg29/abg32/bfbg29/bbfffffbg296/9f9bffffbbg35/bg10/bbg22/",
  "9fdg55/df9g149/9g53/dg21/dg496/"]

/-- Packed bitset 27 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask27 : Nat := sunMask% [
  "g178/eg30/eg11/efffdg682/bg20/effeffeffefeeg38/efeeffffffffefeg15/bffffffffeg14/ag17/b",
  "g23/effeffffffffeg32/bg14/affbffffffffbffffffaeffffaeeg19/bfefeg25/bfag19/eg34/eg10/ef",
  "fffffeffffdfffff9g24/bg15/bg11/ecffffebfeg14/abg28/baffffeefefffffffffeefffffbfffbg215",
  "/bg49/efffffffffbg11/bffffffbaffbfffeg13/dffbffbffaffffffffbg11/9fffffffeg19/eg34/aeg1",
  "3/dffbffffbg148/ebg22/eg30/dg52/efffffeg11/ebg47/eeg22/cg53/eg17/bg11/bg27/9affffdfffe",
  "g32/eg47/bfbg14/dffbg155/bg29/bbg35/bfffffffffbg17/bfbg11/bg33/ag53/cfffffag17/dg64/bf",
  "bg23/bffbffbffffffffbbfbg32/bbg17/bg35/bg11/eceg20/bfffffffeg12/bg15/eag33/bfbffffffff",
  "fbffffffeg12/bg305/9bffffbbg32/bffbbg17/bg13/bfbg59/9g148/abg21/dg31/dg22/bg53/eg441/"]

/-- Packed bitset 28 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask28 : Nat := sunMask% [
  "g213/dg11/dg215/eg47/dfffffffefffdg49/eg13/dfffffdfdg301/eg30/bfbg15/bffffeffeffefffff",
  "eg38/effeffffffffeg16/bbffffffffeg13/9ag33/bbg18/effbg25/bg16/bfaffbbdffffffbg34/bg29/",
  "bfffffffffbg386/bg41/bg57/bfbffbffffffbfbffffbfbbffbfabeg13/dfffffbfabffffeg15/9fcbg20",
  "/dg38/beg12/ddffbffff9g172/efffbg11/bg11/bff9g10/eg41/efffffeg12/bffbfefffbg38/efffffe",
  "ffbg14/cbg52/efffffebg13/9g36/9affffdfffeg24/bbffbg51/bfbg14/dffbg139/dg35/bg29/bffbg1",
  "3/bg29/bffffffbffbbg19/bfffffbffffffdfag22/ag29/ecfffffaffffeg12/dg28/eg21/dg13/bfbg26",
  "/bffbfffffffffbfbg13/bg19/bg15/bbbg33/bfbg11/ecg21/bfffffffeg29/abg32/bg11/bffffffeg11",
  "/ebffffefbg296/9f9bffffbbg35/bg10/bbg22/9g59/9g148/a9fffffbfeg13/dg31/dg76/bg306/eg15/",
  "9ffffbbfafefffeg29/dfefffefeg19/bg46/"]

/-- Packed bitset 29 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask29 : Nat := sunMask% [
  "g185/dg27/dfdg27/dfdg195/eg32/ddfdfdg17/efffdg12/eg13/dffffdg16/ecg13/dfffffdfdg291/bf",
  "ffffffffeg29/dbfbffdffffffffefefbfffeefffffcffffeeffffffdfeffcg14/efeeffffffffaffcffff",
  "ffffefeg14/bbfffbffffefffffffbbbfbf9bfffffffffbbf9f9fffdg10/efffbbffffffedfcffffffffef",
  "fbfdedfcffffffbff9f9ffeffefbbbg14/bfabfbbfffffffabg462/eg29/eg29/efffffffdg15/efffffeg",
  "13/bfffffbfffffffffeffffefeg21/eeffffeefdffffdg10/eg22/eefffffeeg15/eeg12/dg12/dffffff",
  "ffdg165/bfbffffefffffffffb9ffffbg11/bg13/eg17/edg22/edg17/bffbfefffb9e9g23/bbfffffffbb",
  "faaffffcef9fbdg12/afbg23/dffdg23/efffffeag13/9g12/dg23/9affffbfffeffbfb9fffffdg12/bbff",
  "bbg30/dbbff9ffefffbbefffffafbbg13/dffbg13/bfffbg22/bbbffffff9fbfbbg23/bfffffffffbbbdg1",
  "1/9fbffbfffffffffbg20/9fffbfbfffffffffag13/bffffbfffffffffeeg10/dbfffffffbg16/bg12/ddf",
  "cfffffffffdfbfbfffeeebffbaffffefefffffffffeef9fffbfbdfffff9f8g22/ag29/eg11/edg11/effdf",
  "edg22/e9ffffaeg14/dg13/efbg13/bg11/bbffbeffffffbfffbg13/bffffefffffefffffeffeg15/bbg18",
  "/effeg12/bfffbg10/cg15/bffbbfbeffffffeg30/bafffdf8fffefeffffb9ffecfdffffffdbf9fffffefe",
  "fbffbffffff8ffffffffebbfffefbg296/9f9bffbfbbg26/9b9fdfdbfbg11/bg21/b9bdfffdfffffffffdb",
  "bfdg37/9b9g148/a9fffffbfeg13/dg11/db9f9fdbdf9g56/efffffabg27/dg293/dfcfffffefeg13/dfff",
  "fbffffefdfcfffdfdf9g21/dfefffefefffffffdfffcffffffddfdfffffefeg30/bfffff"]

/-- Packed bitset 30 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask30 : Nat := sunMask% [
  "g213/dfdg281/efffdg49/cg13/dfffffdfdg354/eefffffdffffeeg28/eeg11/cg10/eg707/eg58/effff",
  "feg65/eg13/dg12/dg197/bg11/bg74/bffbfffffbdg34/bbfabffffeffbg15/bg73/9g42/bfffeg24/bbf",
  "fbbg52/bbg16/bg139/dg15/bg49/bg16/bg29/bg34/bfbffffff9fbg128/dg15/bg25/bbffbfffffffbff",
  "fbg13/bg35/bbg34/bg14/dg21/bfffffffeg35/dg27/bfffffffeg23/bbfffffbg296/9ffbffbfbbg35/b",
  "g11/bg22/bfdg55/df9g149/bfffffbg129/dg436/"]

/-- Packed bitset 31 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask31 : Nat := sunMask% [
  "g213/dfdg29/dg251/efffdg31/dg17/cg19/dfdg301/eg30/bfbg11/effffffffefffffcfffffeg26/eff",
  "eg11/cffffffffeg16/bbfffbffffeg13/9bfffffffffbbfbg20/bbg18/effbg12/bffff9fffffefbfbg14",
  "/bfabfbffffffffbbg572/bg38/efffffeg79/dg12/dffffffffdg172/efffffffffbg17/bg13/eg60/bff",
  "bfefffbg38/efffffeg18/bg52/efffffebg13/9g12/dg23/9affffbfffeffbfbbg18/bfffbbg38/eg11/a",
  "fbbg13/dg106/dg35/dg57/bfffffffbg16/bg29/bfffffebffbbffffffeg12/bfffffbffffff9fag22/ag",
  "29/eg11/eg47/aeg14/dg15/bg25/bbffbeffffffbfffbg13/bg10/efffffeffeg15/bbg18/effeg12/bg1",
  "4/cg21/bfffffffeg30/bffffdfffffeg20/dbg11/bg18/ebbfffeg298/9f9bffbfbg27/bfbffffffbg11/",
  "bg22/9fdg13/dfffdg39/9g155/bfeg13/dg78/effffffbg27/dg295/cfffffefeg18/bffffefffeffffff",
  "fbg21/dfefffefeg29/eg36/"]

/-- Packed bitset 32 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask32 : Nat := sunMask% [
  "g185/dg27/dfdg29/dg229/dfdfdg53/dg17/dg19/dfdg334/bffdg23/dg12/dffffdg26/bffdg791/dg71",
  "/dg12/dg192/9g16/bg74/bffffffffb9g88/dffdg44/dg12/dg45/dg53/dg31/dg16/bg26/bg37/bg11/b",
  "g12/dffffbg30/bfffffbg51/bg24/bg27/bfbg36/bffffff9f9g22/bg42/dg14/dg31/bg15/dg15/bg41/",
  "bg13/bg35/bg35/bg14/dg65/df9g10/b9fffdfdfffffffff9g19/9fffffffffbbg302/9fffffbfbg27/db",
  "dfdffbg35/bbfffffdfffffffffdfffdg38/b9g155/bg15/dg11/dbbfdfdbff9g91/dg295/dg26/bg14/df",
  "9g51/dg44/"]

/-- Packed bitset 33 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask33 : Nat := sunMask% [
  "g147/bfefffbg13/bfdfffffff9fafffbfag21/bfafffdfffffffefff9fffffffffdfdfffdfffbg15/bfbg",
  "11/bfdfffag156/ddg22/dg12/dfcffffffffddfdg11/dfffffffffdg10/dffdffdg11/ddfcg21/dfffffd",
  "fdg296/dg34/ebfafbfffffff9fafffffffbeffaffeffeffeg38/effeffffffffafffffffffbfeffffbbff",
  "e9ffbffffffffbbbbfb99effadffcffbbfabaf9b8bag12/bbfbbfffffffdfecfef9aafbg13/dg12/bbbbff",
  "afbfffffffbbaffb9dafbfbfabffffb8fffbfbg20/dff8baffbabag19/bfabfffaffadffdfffba8fafffff",
  "fdffcffdfbg17/afbffffffffbaefbdfeffeffb9fff9f8g16/bbbfffffbffff9fffbbbbff9aefffffffff9",
  "a8bffbabbeffffffffeefeffbbbffffffffdedg15/9b8bfffeffeffffffffeeffffbfbffbag153/dg23/dg",
  "23/dffcfffffeffffbdffdffdfffffcg35/eg10/beg10/bdfffbfabf99fbbfffffffbbffbffdffbe9ff8bf",
  "bffafeb9fafefffffff9fcbg13/dffffffdfffeffffffddfcg24/beg12/9dffbffffdg148/e9g20/dfefff",
  "9ff9ffbffbffbfefffffffff9ff9ffbfebffbg23/dffdg14/9fe9ffffeg11/ebffbfefffbff9ffffbg16/b",
  "bbbfffffffdffcfffffefffffcg10/bcbfbfbaffffffffdg17/dffdg14/dffcfffffabffffffffbbbff9ff",
  "fffbbfbfffffffeg18/d9effefffffeffbfbebfaffeffffffb9afbfbbffbfffaffeg19/defff99bg17/afb",
  "ffffffffbffff9dffbffdeg29/effefffffeg20/effffffffeffeffedfefffffeffeg12/dg13/efffffeg1",
  "5/dfeffeg11/ebffbffffffffbfffbbbfffbbbffabag18/bffbbffffefebffffbfffffffffabag17/bffff",
  "fffffabbfffefefffffffffefffffffebffffffdf8g20/9deffffffafffbfag14/dfecffbfaaffbfafffdf",
  "fdfff9f8ffffffffddg18/efffffaeg14/9g13/bfbffffbbfffffffbffbbf9dffbffffbbffffffff9bfbg1",
  "3/bbbfffbg12/9b9g14/99bg17/bbfffffffffbfbfffdbfbfffffffffecfffbffbffffffffbfbbfdbffffd",
  "g12/bb9bg15/aabfffbg11/aabg13/dbg10/dbafbfffag10/babffffafbffbadg153/9ffbg11/bfffffbff",
  "ffffffbffbffbffbffffffff9ffbffbg17/9ffbg14/bg11/9ffbfffffbg14/dg11/9f9bff9fbbffffffffb",
  "bfbg14/bbafaffa9baffffffffaabfffaefag13/bb9bbffffffffecfffdg30/eeg10/a9g148/abbffdfbbg",
  "13/9dffbbbffffabfbbbbfdedfffffffffda9bg13/dg17/dffdff9dbffbg24/bfaffb9dafbag300/dg17/d",
  "9fffa9ff8fabbfafff9fffafffffffbfag11/dfedffcfefbg11/dfdffd9fffbg17/effffffbbfefbg12/"]

/-- Packed bitset 34 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask34 : Nat := sunMask% [
  "g185/eg23/eg11/efffdg680/bfafbfffffff9fefffffffbeffeffeffeffeg38/effeffffffffbg17/bfff",
  "bg11/bbbfffb9effbffffffbbfffffbbffeg12/bbg17/beffbg29/bffag11/bffb9dbfffbfbffffffbffff",
  "fbg29/abg20/bfabffffffafffdfffffffeg34/bg12/bfffffffff9fffff8g16/bbbfffffbg15/ag11/ecf",
  "fffebbeffffffffeefeffbbg28/b8ffffeffeg16/bfffbg201/dffefffffeffffbffffffdfffffdg35/eg1",
  "0/bg11/bdfffffbbffbffbg11/bffdffbefffffffffefefbfefefffffff9fdg25/eg34/beg12/ddffbffff",
  "dg148/ebg22/efffffffffbffbg14/9ffdffffffffbg41/bfe9ffffeg12/bffbfffffbg44/efffffeg11/c",
  "g14/dg38/cfffffabg10/bg11/bg27/9effeffffffffbfbeg18/bbffbfffag27/bbbg17/bfbg13/bdffbg7",
  "9/dg59/dg20/bg12/bbfffffbg41/bfffffffffbfbg17/bfffffffffbfbg33/ag20/bg14/ag14/dffcffbf",
  "faffbfffffdffdfffffdg50/bg13/bfbg23/bg14/bbfbg13/bfbfffbg12/bbg15/bfbg35/bg11/eeg15/bf",
  "bbffbg17/bffbg15/eabg15/ebbg26/bffffffeg12/bffffeffffffdg293/9bffffbbffffffffbbfbg14/b",
  "bbffffbfbbg14/bffbg13/bbbbbg56/b9g148/abg25/bg26/edg14/dg25/bffbg30/ddag322/9fffbg42/d",
  "ffdg21/bfffbg42/"]

/-- Packed bitset 35 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask35 : Nat := sunMask% [
  "g213/dg272/dffdg11/dfffffffffdg31/cg21/dfffffdfdg331/ebfbfffffffffdfeffffffffefffffeff",
  "fffeg41/effffffffag16/bbfffbg12/bbffbb9efffffffffbbfbffffbg15/bbfbg11/dffffebfbg26/bbf",
  "fffafffffffffbfaffbbdefffffbbg36/beg35/ag11/ag34/bg12/bg13/df8g24/bg15/bg12/8ffffebbef",
  "ffffffffefeffbbbg27/b8bfffeffeffffffffeeg10/bg201/dffcfffffeffffbffffffdg41/eg10/beg10",
  "/bdfffbfafffbfbbg11/bffdffbfdffcbffffafeg13/bfebg20/dfffeg34/beg12/ddfffffffdg172/efff",
  "bfffffbffbg14/bff9ffffeg48/dffffeg12/bffbfefffbg25/bbbfffffffdffcfffffeg17/cbffffeg47/",
  "cfffffebg13/9fffffbbfbg27/9effffffffeffbfbeg18/bbffbfffeg27/dbg18/afbg14/dg106/dg35/dg",
  "17/bffbffffffffbffffbbg29/bffbg13/bfffffffffbbbg17/bfffffffffbbffffffeg18/bffffffdfag2",
  "2/eg27/dfecffffaaffffeffffffdfffffdg34/aeg14/dg13/bfbg13/bfffbfffffbfffffbfffffffffbfb",
  "g13/bfbg17/bg15/bbg48/ecg21/bffffdg15/bg15/eabg17/bg13/dbg11/bffffffeg11/ebffffeg298/9",
  "f9bffbfbfffffffffbffbg16/bfbffffbbfffffffffbbg22/9bbg13/dg43/9g148/bbbffffbbg14/dffbg2",
  "8/dg43/bg355/9ffff9ffdfefffefffffffbg21/dfefffcfeg18/d9g46/"]

/-- Packed bitset 36 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask36 : Nat := sunMask% [
  "g147/bfffffbg13/bfdg13/bfbg21/bfbg15/dg15/dfffbg15/bfbg175/dg46/ddfdg21/dg61/dg435/bff",
  "ffbffbffffffffbbfffbbdfffbffffffbbfffffffbg14/bbfbg15/9fbfbg27/bfbg18/bg13/bbfffbfbg31",
  "/bg19/bfbbfffbffbdffdfffbb9fbffffffdfffffdfbg17/bg10/bbffbdffffffff9fffdfbg16/bbffffff",
  "bfffffffffbbbfffbg12/bbfffbbbg15/bbbg27/bbg28/bg201/dg20/dfffffdg69/dg17/dg46/dffffffd",
  "g52/dffffffffdg170/dg11/bffbg17/9ffffffffbg23/dg38/bffbffffffff9ffffbg16/bbbg35/dg14/d",
  "g35/dffdfffffbbffffffffbbbfffffffffbfbg27/bg12/bfbg13/bbffffbbffbfffbg27/bbbg17/bfbg97",
  "/dg23/dg35/dg17/bffbffffffffbffffbbfffbg25/bffbffffffffbffffbfffffffffbfbg17/bffffffff",
  "fbfbg33/9g20/9g29/dffdffbffbffbg14/bffffffffdg41/bg15/bg13/bfffbf9fffbg15/bfbg13/bbbff",
  "fbg12/bbg15/9fbg17/bg10/bffffffbg33/dbg19/bbg17/bg15/bbbg13/dg11/dbbfffffbg10/bbfffffb",
  "ffffbbdg585/dfbg14/9g30/dfbg14/dg23/9dbg29/bfff9fbg321/d9g29/bfbg38/d9g29/bg16/"]

/-- Packed bitset 37 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask37 : Nat := sunMask% [
  "g169/dg71/dg35/dg161/dg35/dg10/dffdg21/dg53/dfffffdfdg332/bfafffffffffdfeg14/efffffeg4",
  "1/effffffffag11/effffbffffbg12/bfffbb9g10/bbffbafdfbbg13/bbfbbg14/bfbfbg27/bbfffffbg14",
  "/dfffffffbfffffafffffbg25/efffffag19/bfbbffffffafffffffbf9fbg34/bg10/efbfffffefff9fff9",
  "f8g24/bg14/dag10/db8fffbabbg10/efeffbfbg26/9f9bfffeffefffffffffefffffffffbg178/dg23/df",
  "fefffffeg53/eg27/bfag21/dffbf9fffbfbfffffbffafffffffffbfebg20/dfffeg34/beg12/9dg156/eb",
  "g26/9fffffbffbg14/9ff9ffffeg53/eg12/bffffeffffff9ffffbg16/bbbg23/eg11/cbfbffag47/dffff",
  "fabfffffffffbbff9ffffffbfbfffffffeg19/beffffffffeffbfbebfbg10/bafffbbffbfffeg28/bg18/b",
  "fbg21/eg38/eg32/effeg24/dg19/eg15/dfeffeg11/ebffbffffffffbffffbbfffbg25/bffbfffffffeff",
  "fffbg10/bag17/bfffffffffbfffffffeg27/8g20/dfeg27/dfecffffeeffffeg12/9g34/aeg30/bg13/bf",
  "fbbfffffbfffffbfffffffffbfbg13/bfbg16/bb9g14/9bg19/bg28/ecfffbg16/dbffffdg14/bbg16/ebg",
  "16/bbg13/dg12/bffbfffeg12/bffffeg160/dg14/bfffffbffffffffbffbfffffbffffffff9ffbg20/9g2",
  "9/9ffbg32/9f9bff9fbfffffffffbbfbg15/bffaffabbfffffffffaabffffefeg13/bb9bbg13/dg31/eg10",
  "/a9g153/dfbg14/9fffbfbg12/dg11/db9bg37/9g29/bfbfff9dg322/dfffff9ffffefffbg17/ag11/dfff",
  "ffeg20/dg29/bg17/"]

/-- Packed bitset 38 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask38 : Nat := sunMask% [
  "g169/dg29/dfddg10/ddg26/dg29/dfdffffffdg157/ddg34/ddfdfeffffffdffddffffffeg13/dffdg26/",
  "dfddfffffdeffffffddfddffdffdffdfddg146/daf9e9bfbfbffffffbffbfbfffffffffefaffffffbfabba",
  "ffffff9fff9fffffffffaefaffffffffa8feddfcdg19/b9fb9ffffeffffffffbfe8ff9dffdafdffdffffff",
  "fdg17/dg17/9fafffffffffdfefffffbffefffffefffffeg26/affebfffffffbffeffffffffag11/effffb",
  "bfffbffffbfffffffbbfbbb9bbffffffffbfbbbafdb9bg13/bbffbg14/befbbfdedfeffffffbffffbfffff",
  "ef9f9bfffafbg14/defffffabffffff9ffffffbg22/befffffag23/effffdafffffffbfffag23/ag10/9g1",
  "2/bffffdbfbfffff9e89ff9g19/bbg14/deffefffffff9b9fffbafbeffaafefffefeffbfbg14/9ffdfffff",
  "fff9f99fffefdefffffffdeedffffffffbaag152/dg19/aeffbg23/9fadffffefffffaeg16/ecg16/effff",
  "ffdffffeg11/aeffffffffbfaefffbfag14/bfffbb99fbbfbffebbbffafa9dfafffffffffbg23/dfdfeddg",
  "23/9f9bfffffbbg12/9dg156/ebg17/bg14/bffbg14/9ff9dfffefffffebg16/eddg22/dffffefdg10/9df",
  "ffefffbffffffffbbg16/bbffbfbbffffefffffefffffcg11/d9fbffffffffbg14/dffcdg22/ddffffebff",
  "fffffdfffff9fffffbbfafffdfffeg18/ddeffffffffefffffedfeffeffffffffeg11/eg15/ddg10/dffff",
  "fffeg11/effeg13/deffffdg10/9ffffbg15/afffffefaffbafag14/abg10/eafafffefffffadadfecfeff",
  "ffffdffffbffeffefffdffffeefefffffffffcff9fefdabff8dffffffebffbffffffffbffffbbffbbg16/b",
  "bbfffffffffbfffffffefffbfbfffffffffbbbg17/bfffffebffbbffffffeg12/bffffabffbfff9f8g22/a",
  "g27/dfedffffafffffe8g10/eeffddeg22/bfbffffaeg14/ddg11/befbeg12/bfffbfffffbfffffbefbffb",
  "e9faf9eg12/bfbfbffffffefffffeffafffffeffeffffff9bg14/dfffeffeffffffdfffdfbfffdebbaffff",
  "bacfefbg16/dbfeg14/dfb99bg14/bfbafffcdefffefeffffbbffeddeffffffdbffdffffffafbff9fffaff",
  "affffffdfa9dfffeffag295/9f99ff9fbfbfffffffbbfbffdeg11/bffbffa99bffffffffabbg10/bdbffff",
  "fffbb9bbfffddffffffff9fffbffag11/bf9bg20/a9dg152/dfbg15/dfbbfffffffffbbbbfdfddffffffff",
  "db99g10/ddg29/dbfffffbfdfb9g14/db9dbfffffbfdbfdg291/a8feg14/bbfbdfaeffbffffefffaffffa8",
  "dbffffffffabffbfbffffffcdefffeg20/dfffdfffbffag18/bfafdfffffffffeedf"]

/-- Packed bitset 39 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask39 : Nat := sunMask% [
  "g213/dg260/ddfdffffffffdffdg21/dg31/dg21/dfffffdfdg332/9fbfffffffffdfeffffffffefffffef",
  "ffffeg41/effffffffag16/bbfffbg12/bbffbb9bfffffffffbffbfafffdg14/bbg18/effbg12/bffffbff",
  "fffffbfbffffag16/defffffabg36/beg35/ag11/bg34/bg12/bg326/ag27/dffdg10/ag59/aeffffffffb",
  "faffffffeg29/efffffefedg89/dg176/bg14/bffbg14/bff9g10/eg42/dffffeg12/bffffefffbg26/bbg",
  "10/efffffefffffdg11/dbfbg50/dfffffebg13/9g12/dg24/effffffffefffffeg26/eg27/dg19/eg16/d",
  "g45/eg32/effeg24/dg19/eg15/dfeg15/bffbffffffffbffffbbg21/bg10/bg13/bg29/bffffffbffbbff",
  "ffffeg18/bffffff9f8g22/ag27/dfedg10/eg12/eg34/aeg14/dg12/befbg13/bfffbg11/beffffffbfff",
  "bg13/bg10/efffffeffeg15/bbg18/effeg27/cg21/bg38/bffffdfffffeffffffbg13/dbg11/bffbfffeg",
  "11/ebffffeg298/9f9fffbfbfffffffffbbg17/bfffffbg11/ebg22/b9g15/dg42/a9g155/bg15/dg12/bb",
  "fffdfdg11/9bg52/bbg26/dg295/cg26/bffffefffefffffdfbg21/dfefffeg20/dg47/"]

/-- Packed bitset 40 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask40 : Nat := sunMask% [
  "g201/ddg10/dg66/dg194/dg10/dffddg20/dg38/dg17/dg155/dg49/dfffdg25/ddffdg43/ddffdffdg48",
  "/bfffffffffdg49/bg23/bg617/bg27/9ffdg10/bg18/dg50/bfbg87/dg47/dg176/bg32/bff9dg29/dg29",
  "/dg10/bffffffffbg62/ddg25/dffddg56/dg94/dg36/dg16/bg28/bg21/bg13/bfffffffffbdbdg11/dff",
  "ffbg30/bfffffbg11/bffbffffffffbffffbbg21/bg10/bg13/bg29/bg30/bfffffbffffff9f9g22/bg27/",
  "dffdg11/dg14/ddg30/bg15/dg15/bg13/bfffbg23/9g49/9g35/bfffdg10/dg65/dg12/bbfffddg11/dg1",
  "8/bfffffffffbg303/9f9fffbfbfffffffffbbg17/bfffffbg12/bg22/bbfffffdfffffffff9g42/b9g184",
  "/bffbfdffdffffffffdffdg41/dg38/dg295/dg92/dg10/bg36/"]

/-- Packed bitset 41 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask41 : Nat := sunMask% [
  "g199/dfdg39/dg197/dg34/ddg10/dffdg21/dg29/dg23/dfffffdfdg148/affebbfbffffffffbffbfbg11",
  "/affffffffabbfffffff9fffbfffffffffbffbfffffffffdg27/9ffbffffeg10/eeff9dfffafdg46/9faff",
  "fffffffdfeg51/bg19/ag11/effffbbfffbg12/bbfbbbbg10/bfffbafdfbbg49/bffffbg10/bfffbfbg14/",
  "dffffffbbg37/efffffag29/ag11/eg34/bg12/bfffffbfffffff9f8g24/bg14/deg10/9b9g17/efeg19/d",
  "g11/9ffbfffeffeffffffffeg10/bfbg172/eg30/dg10/aeg68/bfaefffbg16/bffffbffffbfbfffbbffff",
  "ff9g12/bg23/dfffeg34/bbg12/9dg157/bg17/bg14/bffbg14/9ff9g58/eg12/bffffefffbg26/bbfffff",
  "bg16/eg11/dbg58/ebg13/9fffffbbfafffffffeg20/effffffffefffffeg14/eg11/eg110/efffffeg26/",
  "effeg24/dg19/effeg14/effeg11/ebffbffffffffbffffbbg20/bbg10/bg13/bg29/bg10/bffffffeg17/",
  "ebffffffff8g22/eg27/dfedg10/ecg10/eg35/aeg14/dg12/befbg13/bfffbfffffbfffffbfffffff9fbf",
  "bg33/eg15/9bg18/eg29/ecfffbg17/bg16/dffbbg22/cfffffeg20/dbg11/bffbg21/eg298/9f9fff9fbf",
  "ffffffffbbg17/bffbffabg10/abg13/bfffffffffdg15/dg18/bffbg20/a9g153/dfbg18/bfffffffffbb",
  "bffdg11/db9bg10/dg42/bg26/dg312/bbffffefffbffffefffbg16/abg11/dfffffeg20/dg31/ag11/eef",
  "f"]

/-- Packed bitset 42 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask42 : Nat := sunMask% [
  "g201/dg236/ddg35/dg10/dffddg20/dffdg26/dffdg13/ddffdffdffdg153/bf9f9bfbfbfffffffffbfbg",
  "22/bfffffff9fffbfffffffffbffbg12/ddffdg20/9ff9g19/9dfffbfdg10/dg37/bfffffffffdg49/bfff",
  "bfffffffbg11/bg16/bbfffbffffbfffffffbbffbbfbbffffffffbfbfbbfffbbg49/bffffbg10/bfffbfbg",
  "21/bbg460/bg27/bffdg10/bg18/dg50/bfbg87/dg47/dg176/bg14/bffbg14/9ffbdg29/dg49/bg62/ddg",
  "25/dffddg23/dg13/dg18/dg94/dg36/dfffffdg10/9g75/dffffdffffffffdg35/bg17/bffbffffffffbf",
  "fffbbffbg17/bbbfffffffffbg13/bg29/bg10/bg25/bffbfffffbg22/bg27/dffdg11/dg14/dg31/bg15/",
  "dg12/bffbg13/bfffbfffffbfffffbg11/9g49/9bg32/dfffffdffbfffffffdg65/dg18/dfffffffdfffdf",
  "fffffbffff9ffffffbg17/bg295/bfbfff9fbfffffffffbbg17/bffbffbbfbg23/bg15/dfffffffff9fffb",
  "g14/bffbg20/b9g153/dg20/bfffffffffbfbffdffdffffffffdfd9g10/ddg29/dg11/bg15/bfdg303/b9g",
  "16/bbfbffbg12/bg88/bg15/"]

/-- Packed bitset 43 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask43 : Nat := sunMask% [
  "faafaaaafbaaffffffa8adac8ff888ffffff89af988ea888fffaf888ff8a99bbd9ffffff8fb8f8f8e9889f",
  "f999cceecc9df999ffffff8cb8c888f9c88cfca8ffbbbbbfaaaf88bac8ffff98aff9c8ffffffaff989aff8",
  "88g12/aff88cbff8f8ffffffaffbc8affa98aff8f8ffffffbff999effeccbff9f9effcfdaff8c8ffffffaf",
  "f8a8fff999aff888aff8c8f88fc8f8d9cfffffffdccdcc9f89c8ffffff99a8c8dc9fc8ddfdfc9c8fca98a8",
  "cc9888d89f88c8fd9bd99ff9ddfcffec9999d9ffccfcffffff9888c898f8e8f999db9f88cf9898eaf88f8f",
  "b8d98g13/9f999g13/9c888fddfcff988f8f98f9cfffffff9ff8fffc898ffff9bfdccecf99999fdfccffff",
  "ffff988ccf98faeffdfddf9fa98f9f98g148/cfdfafd98fffffff8f8f8f8fa88fffffff8fa88f8ff88faff",
  "affcfcfcf8fc8ffffffff8f888fff898f9ff99fcfcecf9ff9ffffffff9f99dfaffccf8fffaffff9fffffff",
  "f8ff8eg147/bff8b8f9f8ffffff98fff89ffaf8ffffff89bcf88cb8f88df8faccfffefab8fcffffff8fb8f",
  "8f8b9f89ffbf9ccfefcffffffcffcff8db8f88ab8ff8af8f8ffffffafbafaaabefafbbfbfaaffaaffffff8",
  "88f888f8ff8ffffff89af888e8f8989fff88f8f8a888fc8abafba8f8f88f8cf889fff99eeffee9d9f99cfc",
  "ffc8c9fc8888ff888fff8f99f9f8f8f8888dfcaffffffaeffafffffff8cab88ff8a88ffffff8daa889c9a8",
  "88dfaf8fd9f9b8c8bcccc8a98afaaaafcbf889ffb99cccfec9ddf99cfcefc9c9af88fcfc88cfaa8ff9bd98",
  "f8ac88c9ac8faffafa8f99g25/8df8ff8cf8af89ffff98ff8f89facff8ff9f8ff8affafdff9ff99fffffff",
  "99f99fffffff8cf8cf88f8cf98fbaff9fd9fffffff8ff8fffaffbaedffecffffff88ffa8afffaaffffffcd",
  "ffec8ffff889ffff88ffee99fff988ffb8ffffa8ffffff9fffb9ffffffbbffbbdffffc9dfff9caffeceaff",
  "a8f9fff98fffa888ffe8fcefccedffceffffffecedfcffecccffffffcfeccfdfeccccdfcfeccffcecdeccd",
  "ddfddffffffffcedccdffdddcceeccffffffcfecfcccfcecdcefcceefeeefdfdddcfecccfffffffaffaaae",
  "fbaaffffffaaffaaaffaabffffffebffbaaeffaaeffefeaaffaaaafaeaaefabag12/bffbbbffffffbbfbbb",
  "effefeaefbeeaafaeaaafaaffbfbfbaffbfaaafaebfceffea8f98affffffc8f98b8fe98bffffff89fbca8c",
  "e98aabfbfff8ef8a98e9caaaebba8fe98af8e9fafffddfcfefcebbfbfbfffdff9cffca89e9ca88ffbafbf9",
  "9bffe9aa8ff9cafe8f88a8d988ffffff8889889ff888fffffff9a8888eccf8abfafa8c8fcaccfccc89cf98",
  "8f8888ffffff9ff999ffffff9f9b99cfcdfc8cb8d88f88c888f8a8f9999fff88c88c98c8feafbaaafbbaff",
  "ffffffeffeafabbafffffffbaabaffffffabfaffaaaffaaaaafaafaabafffabbfeabbafffbbbeeeefefbbb",
  "bbffffffbefafaeeeeffaafabafbfbbbaffbbaaabffafc9f88fedf88fffffffc8f88fff88cfffffffda88a",
  "feaaaafdfdf9fcaf8aff88e8fc88f8ff8c88fc9988fff999feeefefd999ffffcfffc98f8fe88c8fcf8a8fd",
  "999dfff888fcdcfcf8cf88f9d999ffffffe8c989eff8cffffffffbff99eccf88ebfafaefef8ae8f8c8e8c8",
  "98fffffff8c9f8fff99decffccfbd999efccfceefafae9d8cff8f8a8fdddddefcccfeadac8ffffccaff988",
  "fffffffffddc8ff988g12/8ff898aff8fa9ffffb8ff8e9aff89afffffffffb8f9ffbd9cffecc9ff999ffff",
  "ffaff8caffffff8ffcefffffff8ff988aff9c8fb9fb9g12/cb89c88f8888g12/9e88889ff9fd8aff8a8a88",
  "c88bcff88f8888fa8988fff999cececc9f99bfcffcfdfe98cfce88c8cefeefffdfdd8f88a88ab8cbfb9fff",
  "ebd9ffffffff8bddffcf98ffffffff9bbfff8ff9ff8bf8ff8b9fffabf8fffb9aff8fb8fffbbbff9ff9ffff",
  "ffffdfddffcfddff8f9fff8b98ffcffcfffb99ff8f98fffb99fff89fa8acd98fffffff8f8b88afaaaaffff",
  "ff8fac88ffffff89f8f8fccffe88cfc8c8aaff8f888fffcdcc9ff99bcccfcc999f99cfccfc8c98e8f888c9",
  "c8f8a8f999998f888888d8c8fcff88ecdfccffffffc88ffaff8f88ffffffcfafc8ce8ffccdfffcc8cf8ac8",
  "ffcccf8f98ff8f88faafeaffffffcccfccd99f9fcfcfffccdfc8ffffffc8ffa8fbbfbbdfdfddc89fc8g146",
  "/8f88ffdf8bffffffff8989ff8888ffffffffaa88ff8888fff8f8ff8f8afff8c8ff989fff8888ff898ffff",
  "b99fffefcff99f9ffccfeff98c8ff88c8ffffffff9999fffffffff8c8g145/a8f89bbd9d9ffffff8a89888",
  "fa888ffffff8ba88f9f9bb98bfff89aff8e8b88d88af898afac88fafbaa9ff999eeeeee9b9999cfccfc8fd",
  "8f8aa8fd88affa8fbd999afaaae8a98c8f8cff8f8f9f8fffffffaebfeffcaf8fffffffdfcfcfffffffffcf",
  "cf8cffaf9d9f9fac8f8fffffff8c9f8fff9fffccffcf9d9f9ffccfcfcdafcf8cff8f8f8f8fdd9f9ffdcf8f",
  "8f9f8f8ff88a8d988ffffffc8aba88f89c8ffffff89a988cecdccaff9f8888f8a9999d9fc8998ffffffff8",
  "9889ff999cccfcc999999efefff9dbfd9ffffff8af9aff99b998f898c8c9dc8"]

/-- Packed bitset 44 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask44 : Nat := sunMask% [
  "faafaaaafbaaffffff88a9888ff888ffffff89af888ca888fff8f888ff8a99b9d9ffffff8fa8f8f8a9889f",
  "f999cceecc99b999ffffff8cb8c888f8c888f8a8ffbbbbafaaaf88b8c8ffff88aff988ffffffaff988aff8",
  "88g12/aff888aff8f8ffffffaff8c8aff898aff8f8ffffffbff999effeccbff9f9effcfcaff8c8ffffffaf",
  "f8a8fff999aff888aff8c8f88fc8b8d9cfffffffdccdcc9f88c8ffffff99a8c89c8fc8ddfcfc988fca9888",
  "c89888d89f88c8f999d99ff9d9dcfecc9999d9dfccfcffffff9888c898f8e8f999d99f88cf9898c8f88f8f",
  "b8d98g13/9f999g13/9c888fddfcff988f8f98f8cfffffff9ff8fff8898ffff99fdccecf99999fdfccffff",
  "ffff9888cf98f8affdfddf9f888f9f98g148/cfcfafd98fffffff8f898f8f888fffffff8fa88f8ff88faff",
  "affcfcfcf8f88ffffffff8f888fff898f9ff99fcfcecf9ff9ffffffff9f99df8ff8cf8fffaffff9fffffff",
  "f8ff8cg147/bff8a8f9f8ffffff88fff88ff8f8ffffff89b8f88cb8f889f8f8ccfffef8b8f8ffffff8fb8f",
  "8f8b9f89ff9f9ccfefcffffffcffcff8cb8f888b8ff88f8f8ffffffafbafaaabafafbbfbfaaffaaffffff8",
  "88f888f8ff8ffffff89af888c8f8889fff88f8f8a888fc8aaafba8f8f88f88f889fff99eeffee999f99cfc",
  "ffc8c9fc8888ff888fff8f99f9f8f8f88889fc8ffffffaeffaaffffff8c8b88ff8a88ffffff8daa888c8a8",
  "88dfaf8fd9f9b8c8ac88c8a98afaaaafc8b889ffb99cccecc9d9b99cfcefc8c9af88f8fc88cfaa8fd9b998",
  "f8a888c9ac8faffafa8f98g25/89f8ff8cf88f89ffff88ff8f88f8cff8ff9f8ff88ff8f9ff9ff99fffffff",
  "99f99fffffff8cf8cf88f8cf88f8aff9f99fffffff8ff8fffaffaaecffecffffff88ffa8afffaaffffffcd",
  "ffec8ffff889ffff88ffaa99fff988ffb8ffffa8ffffff9fffb9ffffffbbffbbcffffc9dfff988ffe888ff",
  "a8f9fff98fffa888ffe8fcefccecffccffffffccedfcffecccffffffcdeccfcfeccccdfcfcccffcecceccc",
  "ddfddffffffffcedccdffdddcceeccffffffcfecfcccfcccccefcceefeeefdfdddcfecccfffffffaffaaaa",
  "fbaaffffffaafbaaaffaaaffffffabffaaaeffaaeffefeaaffaaaafaeaaafabag12/bffbbbffffffbbfbbb",
  "effefeaefaeaaafaeaaafaaffbfbbbaffafaaafaeafceffea8f98affffff88f98a8fe98affffff89f98a8c",
  "e98aabfbfff8ef8a88e9caaaebba8fe98af8e9fadffddfcfefcebbfbfbdffdff8cffca88e9ca88ffaaf9f9",
  "9bffe98a8ff9caf88f88a8d988ffffff8889888ff888fffffff9a8888c88f8abfafa888f8accfccc888f98",
  "8f8888ffffff9ff999ffffff9f9999cfccfc8c98c88f88c888f8a8f9999fff88888898c8faafbaaafbbaff",
  "ffffeeeffeafaabafffffffbaabaffffffabfaffaaafbaaaaafaafaabafffabafaabbabffbbbeeeefebbbb",
  "bbffffffaefafaeeeeffaafabafbfbbbaffabaaabffafc8f88fcdf88fffffffc8f88fff888fffffffda888",
  "feaaaafdf9f9fc8f8aff88c8fc88f8ff8888fc8988fff999feeeeefd999ffffcfffc98f8fc88c8fcf8a8fd",
  "9999fff888fcdcfcf8cf88f9d999ffffffe8c988eff88ffffffff9ff99eccf88ebfafaefcf8ae8f8c8e8c8",
  "98fffffff8c9f8fff999ecffccf9d999efccfceefafae8c8cfe8f8a8fdddddefcccfe8d8c8ffffccaff988",
  "fffffffffdcc8ff888g12/8ff8888ff8f89ffffb8ff8c88ff898fffffffff98f9ff999cffecc9ff999ffff",
  "ff8ff8c8ffffff8ff8afffffff8ff8888ff8c8fb9f99g12/8a89888f8888g12/8e88889bf9f98aff8a8a88",
  "c88a8ff88f8888fa8988fff999cececc9f999fcffcfcfe98cf8a88c8cefcefffdfdd8f88888a98c8fb9fff",
  "abd9ffffffff8b99ff8f98ffffffff9bbfff8ff8ff8bf8ff8b9fff8bf8fffb98ff8f98fffbbbff9ff9ffff",
  "ffffdfddffcfdcff8f9fff8b98ffcffcfffb99ff8f98fffb99fff88f88a8d98fffffff8f8988afaaaaffff",
  "ff8fa888ffffff89f8f8fccffe888fc88888ff8f888fffcdcc9ff999cccecc999f99cfccfc8c98c8f888c8",
  "88f8a8f999998f88888898c8f8ff88ecdfccffffffc88ff8ff8f88ffffffcfaf88cc8ff8cdfffcc88f8ac8",
  "ffc8cf8f98ff8f88faafaaffffffcccfccd99f9fcfcfffcc9fc8ffffffc8ffa8fbbfbbdf9f99c89fc8g146",
  "/8f88ffdf88ffffffff8988ff8888ffffffffa888ff8888fff8f8ff8f8afff8c8ff889fff8888ff898ffff",
  "999fffefcff99f9ffccfcff98c8ff88c8ffffffff9999fffffffff8c8g145/a8f88bbd999ffffff8a89888",
  "f8888ffffff8ba88f9f99998bfff88aff8a8a88c88af8988f8888fafbaa9ff999eeeeee9b9999cfccfc8f9",
  "8f88a8fc88affa8fb9999afaaaa8a98c8f8cff8f8f9f8fffffffaebfaffc8f8fffffffdfcfcfffffffdfcf",
  "cf8cffaf9d9f9f8c8f8fffffff8c9f8fff9fffccffcf9d9f9ffccfcfcd8f8f8cff8f8f8f8f9d9f9ffc8f8f",
  "8f8f8f8ff88a8d988ffffff8889888f8988ffffff89a988cccdcc8ff9f8888f8a9999d9f88998ffffffff8",
  "9889ff999cccfcc999999efefff9d9fd9ffffff88f9aff999998f89888899c8"]

/-- Packed bitset 45 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask45 : Nat := sunMask% [
  "ffefeeg15/dffcfffceffffffcdffdeefeeeg13/ddffdfffffffdffdfffeefefffffffcceeffddfddfffff",
  "ffcffccfddffffccfcfefffffffffeeffcfffefffffeeg17/effffeg17/eg12/effffeeffefeg30/eg17/e",
  "ffffeffffffeffefffffeffffdfcffefddffffffffcfdcfdfffcfffffffddfffffeg11/eg10/dfdddfffdd",
  "g20/ddddffffefffffffffdccdfffefdfffdfddfdfcfeffcdfeg586/dfeg25/dg25/dfeg13/dfdffffffff",
  "fdfeffffffffeg11/effdffeffcfeffffffeffeg14/eefffeg14/cfffffffffddefceeeefefffffffffdff",
  "fdddfdg14/dcfeeffffffeeffffdddfffefcfffffffffcdcffedefffefdffffcfcfeffeffeeg19/cffceff",
  "dfdeffffffcfeeg16/dfffccdfcecffedefffffffcffefffffffcecfffffffffeffffedcdeffcfcfdecdfe",
  "ffffffffcfceeffcdeefffffefeeffdg25/ddfcfffefeffffffffdeffcfcffecfffffffdffdfffeg16/ddf",
  "dg14/ccfeffddfffffdffdg10/cg38/cdffffeg11/eeg10/cg47/ceg11/dg20/eefdg11/cfffeffffeefff",
  "ffffffdefffffeeffffffddffefcfffefdffdfffffffffcfdeeg18/effffeccfdffdcfffffefffefffdg18",
  "/eg23/eg14/effeffffffffeffeg10/eg42/effefefffefeg22/effeg18/cfefcg11/ceg16/dfdfedceffe",
  "ffffffdffffedffffffffcfeg15/dfffcfdfeddffffffeffffffffedeffffddeffcfcffdffdg26/defffee",
  "eg15/ccffcfefdfdfdfdfdg19/dfffffffdfffffffffdfefdfddffffffdfffffdfeffcg150/dfdffeffdg2",
  "8/eeffeeeeg11/cfffceefffdfffffffdffcffeffffffffeeeffffdfdffffffffddefffecfdffcfefffddf",
  "fffffeg30/efefffeg25/efffffeeffeeefeffefffffffeeffeffffffeeg10/efffffeeffffeg10/eg16/e",
  "efffffffffdg11/ddfcfffeg13/effeffffffffdfffffcffceg17/efffffffcfffffdg14/dcfffffffcffc",
  "g17/dcg23/dfffffdg14/eeg17/cfdfffdg10/eg11/eg17/edfdffecffffeffffffdfdfffcffffeg10/eg1",
  "4/dffdg11/dfffffeg17/effeg32/dffdffffffffcffffffffcg11/dfffffdfffffdffffffeefcfddg11/c",
  "effffeeg10/ceg19/cffceg15/dfefffffffcfffffdffdffffffefffffffcfedffcfdfefffffffffcfffef",
  "eeeg290/dg18/dcfffdg12/ecffffeefffffffffdfdfffffffffdcdffffddg21/ddg16/dg11/dg12/ccg14",
  "7/dfeffffddffffffffeffcfefefceffffffffedcg25/effcdefffddffefffeg18/efcffeffffffeecfdef",
  "fffffffddffefefefffdccfffcffefdfdg16/cffefffffffffcfeg13/cdg11/cdfefffffffeg11/ddffffd",
  "ddffffcffefffefffccffefcfcfeffddffffdffffffdg26/cfefffffffffefeg15/cedg11/cdg20/cccg15",
  "/ddg10/cefdfffddfffffcdffffffff"]

/-- Packed bitset 46 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask46 : Nat := sunMask% [
  "g149/eg41/eg17/efffffeg53/eg86/dfdg59/dfffdfffffdg670/dg63/eg14/cg13/cefeefeg15/dg41/d",
  "g22/dg42/dfdefffffffffeg24/eefffffeg20/dg14/efefeg11/eg10/dffffddeg12/dg28/cfffefeffff",
  "fffffefffffffeeg62/dg13/cg57/eg71/dg21/eg33/dfffffffefffffffdg51/efeg62/eg17/effffffff",
  "eg56/effffffffefeg22/eg37/cg22/defffeffffffdfffffdg52/effffffdffffcfcfffffdg53/eg39/dg",
  "29/dffffdg150/dfdg63/dfffffffdg50/ddg43/eg35/eg107/eg16/eg17/cg48/eg28/dg30/dg33/dffff",
  "fdg59/dfdfffdg72/eg71/dfffffdg436/dg23/dg13/dfffffeg28/ddg357/effefffdg16/cg12/cg15/dg",
  "12/cffeg19/ddg11/cffefffeg11/efeffdfffffdffffffdg146/"]

/-- Packed bitset 47 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask47 : Nat := sunMask% [
  "g149/eg18/effffeg17/eg17/eeffffeg48/effffeffffffeffeg10/dfdg19/dfffdfffffffdg29/dfdg45",
  "/dfdg13/dfdfdfffffdg588/dfeg25/dg27/eg15/dfffffffffdg22/effdffeffeffffffffeffeg15/efff",
  "eg14/cfffffffffdfffceeeefeg13/dfdg17/cfeeg30/cfcffefffffffdg42/dfdefffffffffeg24/eefff",
  "ffeg10/efffffffffdg18/eg11/eg10/dffffddg13/dg25/ddfcg14/deffffdffeefffffffdffdfffeg34/",
  "dcfefffffffffdffdg10/dg44/eg11/eeg10/cg47/ceg35/dg21/efffffffffdfffffffeffffffddffffcf",
  "ffffdg16/eg24/eeffffdcg13/dg18/eg23/eg17/effffffffeg56/effefffffeg24/eg21/dfefcg11/cg1",
  "9/dfedeg10/dffffedffffffffdg21/efdfeddg15/effffffddfffdffffdffdg26/dg22/cfffefffffffdf",
  "dfdg37/dfefdg15/dffffdg150/dfdg63/dfffffffdffdg47/dg44/eg35/eefffffefffffffefffeg25/eg",
  "15/eg16/eg10/dg14/efffeg13/eg11/dfffffcffceg47/eg10/eg17/dg64/dfffffdg47/dg17/dg33/dg1",
  "1/dg23/effeg44/eg20/dfffffdfffffdg11/dg71/dg33/efefffeg13/eg298/dg23/dg13/dffffeeg21/d",
  "ffffffddg64/deg291/cffefdfdg16/cg12/cfeg13/cg12/cg10/eg11/ddg18/efffecffefffefefffdfff",
  "fdffffffdg146/"]

/-- Packed bitset 48 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask48 : Nat := sunMask% [
  "g168/eg41/eg35/eg17/eg11/effffffffeffffffeg23/eg26/eg10/dfdffffffdg28/eg16/efdffffffdf",
  "dfdfeffdg661/dfffffffffdg10/eg11/effffffffcffffffffeffeg180/deffffffcffeg20/cfdfcecfff",
  "deg18/cecg14/edcdeffffffffcdfeffffffffcfcfeffdfeffffffeg34/cfffefeffffffffdeffffcffecf",
  "ffffffdg42/efeffddg19/cg38/cfffffeg11/eg59/eg68/dfffffffeffffffddffffcfffffdg14/dg20/e",
  "ffffeccfdfffefffffefffeg46/eg14/eg11/effeg53/effffffffeg48/efcg11/cg17/dfdffddg10/dfff",
  "ffdffffffffcfeg23/eg24/dffffcg57/cfffffefdfffdg31/dg29/dffffdg150/dfdg53/dfffffffffdff",
  "fffffdg32/dg11/dg46/efffeg25/efffffefffeeffeg21/eeg10/efffffefffffeg10/eg17/eg24/cfffe",
  "g16/eg14/cffcg26/eg20/dcg28/dg70/dg46/eeg63/dg23/effeg44/effffffffeg17/dfffffdg436/dg2",
  "3/dg12/edffffeeg11/dfffffffffdfdffffddg213/dg67/dffffddg64/dffffeffeg20/eg28/cg12/effe",
  "g32/effefffeffffeffffcfcfeg15/dg146/"]

/-- Packed bitset 49 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask49 : Nat := sunMask% [
  "g168/eg35/efffffeffeg50/eg11/eg13/dfcffeffdffffffffeffefdfffeg26/eg18/dg21/dfdg22/eg10",
  "/dfdfeffeffeg586/dfeg51/dfeg13/dfdfffffffffdg22/effdffeffcffffffffeffeg171/cfffeffffde",
  "fffffffffeg20/eeffeeeffedefffffffcffefffffffeecg16/cdeffefcfdfedfeg10/dffffcffffffffef",
  "eeffdg28/cfffefeffffffffdeffcfcffeefffffffdffffffeg34/ccfeffddffffffffdg10/dg56/eeg58/",
  "eeg32/effdg11/cfffeg15/deffffffeffffffddffefcfffffdffdg12/eeg24/eeffffdcg13/dg42/eg26/",
  "effeg53/effffffffeg27/eg18/cfeg13/dg17/dfdfedeefffffffffdffffedffffffffcg23/dfeddfffff",
  "feffffffffedeffffdffffdffffdg52/ecg12/dg59/dffffcg150/dfdg53/dfffcfffffdfffffffdffcg18",
  "/dfdffffffffdfffffecfdg49/efffeg25/efffffeeffeeeffffefffffffefffeg24/efffffeg10/eg16/e",
  "g10/dg14/cfffeg25/dfffffcffcg26/efffffdg14/dcg28/dg70/dg41/dfffffdg33/eg14/dffdg35/eff",
  "eg35/dg29/dfffffdfffffdffffffeffcfdg12/eeffffeeg10/eeg19/cffeg16/dfefffffffcfffffdg17/",
  "cfefffcfdfefffffffffcfffeffeg291/dg18/dffffdg12/ecffffeg12/dfffffffffdfdffffddg21/ddg4",
  "1/deg149/eg14/effefefefeeg41/eg44/eg25/effffffefdfdg45/cg23/eg17/dfdg11/eg11/cfefffdg1",
  "1/dg26/dg29/deg12/cg21/dccg27/deg12/cfffffffff"]

/-- Packed bitset 50 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask50 : Nat := sunMask% [
  "fbbfbbg13/bbfbfdfff9bfffffffbbfbbffb99bg12/dbfbdbffffffdffdg15/dffdfddff9fffffffdfb9db",
  "d9fffbddfdfffffbfbffbfbffdbbdfffff9bbff9dfffffffbffbbbg18/bfff9g13/bffbdbbfff9bg22/dfb",
  "ff9fbffffffbff9dbffffffbfffbffff9dbbfffbbffffdffbffdffbffdg13/9fffdffffffffbbffbff9fdb",
  "g10/dfffffffbfbffbffdfffff9bdbg12/9b9bdbg12/9b9bdbdbfffbfbfbff9f9ffffbbbfff9df9ffdfddg",
  "15/df9g14/d999ffffffffbffbffdfddg16/d9ffffffffddfdfff999g14/bdddff9g18/99g436/bfffbff9",
  "ffffffffbbffff9g11/bbbfffbfbbg15/bb9g15/9b9fffffffffdg18/bfff9bb9ff9bfdffffffffbfbffff",
  "bbffffbbffffbffbg13/dg12/bffbbffbf9bg12/d9ffdbffbfbbffffdffbdffbg12/dd9f9bg12/db9fffd9",
  "fffff9bfdfdfdfbbg26/bbfbffdf9bffffffbfbbbbbd9bbfffffffffdf9fbfbbg15/dffdffffffffddg15/",
  "bd9bfbffdfdbbdffbfffffffbf9ffbfd9bfffffffffdfddg43/ddffdfddffdfffffdfdffdfffffdg15/dfd",
  "g14/ddffdfddffffffffdg10/dg56/dg15/bg29/bg13/dffffffbffbffbffffffffbffbfffffdfffffdg37",
  "/dffffffffddffffddfdffdffdfffffffffdfdg32/ddg13/dffdg12/bffbg14/bffbbffffbbfffffffbffb",
  "bffffbbfffffffbffbffbfbfbffffbbg25/bfbbbfffffffffbfffbfbfbffffbffbfbfbfffffbfbfbg11/dg",
  "14/9fffdbffffffbffbfbbffbfbg10/dfdffddfbfffffdffdfffff9fbffffffdfffdfbffbfbg12/dffddfd",
  "ffffffff9dbfffffbfff9dfff9ffff9g11/bbg23/dg11/dffffdg12/dg23/bg10/dffffff9g10/bbg10/df",
  "fffffbfbbbbffbg17/bbfffffffbbfbbg12/bbffffbbfffbbfbfbbg25/bbfbbg19/bffbffbfffbbfffbbg3",
  "4/dg29/dfffddffffddffffdddffddfdg15/dfdffffffffdddffffdddg20/dddfffbffbbfbfbbffffffffb",
  "fffbg22/bbg23/bfffffffbfbfbg13/bfbfbfffffffffbfbfbfbfffbffbbg22/dfbff9g14/9fff9bg12/bf",
  "ff9bffffffdfffff9ff9fbbfffbbfffffffffbbfffffffdfffdg13/bff9fbfffffffffdffffffffbfffbbf",
  "ff9fffbbfbg14/bffff9fff9g13/bf9f9g13/9b9fdf9fdg10/b9f9g11/df9f9g11/9fdfdf9fffdg11/df9f",
  "bffbbfdffffffffbf9fffffffffbffffdg20/9g14/bbf9ffffbg10/bbbg14/dg13/bfffffbffffffdfffbb",
  "dff9fbffffbb9fffddffffdfddg50/ddfdfffffffffddffffdddffffffffddfdg20/ddddffdfdg598/bfbb",
  "g18/bfffbbg14/bbfbg12/bbfbfbffffbbg24/bfbbbbg12/bbfffbbbfffbfbfbg10/bbfffdfffffdfdg45/",
  "dfffffdfdg15/dfdfffffffffdfffffdfdg23/dfffffdg11/dg11/dfffffffffbfbff9fdfffffffffbbg16",
  "/9fdg11/9dg10/9fffffffffdddfffd999ffffffff9dbfffffffff9bfdfffbbfffff9ffffddfff"]

/-- Packed bitset 51 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask51 : Nat := sunMask% [
  "g60/dg11/dffdg15/dffffddg10/dffdffddg23/dg152/dg19/dfffdg67/dg17/dfdg15/dfdg594/dg14/d",
  "g38/dg27/dg22/dffdg86/dg19/dg15/dg17/dfdg10/dffdfdfdg35/dfdg27/dg35/dg17/dfffffdfdg15/",
  "dffffddg13/dg43/ddffffdfffffffffdfdffdg21/dg16/ddg14/dg10/dg116/dg36/dg46/ddffffdffdff",
  "dg47/ddg13/dg182/dfffdg31/dffdg26/dg23/dffddg22/ddfffdffffdg48/dg17/dg41/dg22/dg176/dg",
  "33/dfffffdfffffffdffdg20/dfffffffffdfffffdfdg178/dg14/dfffdg25/dfffffdffdg26/dfffdg16/",
  "dg29/dg26/dg35/dfdfffdfdg27/dg17/dfdg15/dfdg33/dg38/dg32/dg32/dg11/dg11/ddg64/dfffffdg",
  "12/dg23/dg913/dg29/dfdg33/ddg16/ddg24/dffffdffff"]

/-- Packed bitset 52 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask52 : Nat := sunMask% [
  "g19/bfffffffffbfffffffbfffbfffbg15/bfbfbfffffffffdg32/dff9fbd9fffbfffffffffbfbg21/bg11",
  "/bfbg39/bfbfffffbg29/bfffffffff9fbg15/9fbfffffbg151/9dffffdg18/dg55/dfffffffffdfdfffbf",
  "dg14/bdfdg22/9g440/bffbffffffffbbffff9g11/bbfffffffbg15/bfbg15/9fbg32/9bfbg14/bg12/bbf",
  "fffbg33/bg19/bfffbffbfbbfffffffbdffbg12/dfbf9g13/db9g10/bbfdfdfdg30/bffffdf9fffffffffb",
  "bbfffbbbfffffffffdfbfffbbg28/dg17/9bffffdfdg21/bbg200/dg15/bg29/bg13/dg36/dg58/dffdg44",
  "/ddg13/dffdg179/bfffdfffffffbffbg18/dg22/9ffffffffdfffdg19/dfffdg10/9dg10/9dfff9ffff9g",
  "11/bbg35/dg17/dg34/dffffffbg10/bbg10/dg176/dg29/dfffffffffdfffffdfdffddfdg17/dffffffff",
  "fdfffffdfdg26/bffbffbfbfffffffffbfffbg47/bfffffffbfbfbg13/bfffbg11/bg36/bffbg14/9ffffb",
  "g12/bg11/dg11/bffffbfffffffffbffffffffdg41/bffffbfff9ffffffbg14/bffff9fff9g13/bfbfbg13",
  "/bbbfffdfdg10/b9f9g13/9fbg17/9g15/df9g16/bfbfffffffffbffffdg20/bg14/bbffffffbg10/bbbg1",
  "4/dg13/bfffffbg10/bbdff9fbfffffb9g77/dfffffddg11/dg23/dg908/bfbffdg44/dg26/d9bg28/bbg1",
  "0/dffff"]

/-- Packed bitset 53 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask53 : Nat := sunMask% [
  "g149/bbffbg11/bg38/bffbfbbffffbg24/bffbfbg27/bfbg16/dffbg29/bbfffffbg23/bfffffdffffffb",
  "g15/bbbg15/b9bdffbfffffbfbffffdfffffbffffddfdg21/dg16/dffdg17/dg33/bfdg14/bdfdg21/bg44",
  "4/dg53/dg15/dg11/dg25/dfffffdg187/bffdffbffffffffbffffdbfbg13/bfbg16/dg12/dg16/ddfffff",
  "dfdbfdg10/bf9ffbfdbg10/dg46/dfffdfdfffdfffffffdg41/ddffdfddffffffffdg10/dg72/bg29/bg26",
  "/bffffffffbffffffffdfffffdg46/ddffffdfffffdffdg44/ddg13/dg15/bg17/bffbfffffbffffffffbf",
  "fbg17/bg11/bg26/bfbg17/bfffffffffbfbg53/bg18/dfdffddfffffffdffdfffffbffffffffdfffffbff",
  "bg14/dffddg10/bg11/9dfffdffff9g53/dg12/dg41/bg10/bbg10/dg176/dg29/dfffddffffdfffffdddf",
  "fdg20/dffffffffdfdffffdddg173/dffff9g14/9fffdg17/9fffffffdfffffdffdg17/bbg28/dg20/bfff",
  "fffff9g26/dg41/dfdg27/dg13/dfffdfdfffdg30/bfbfffffffffbffffdg20/9g14/bffbffffbg11/bbg1",
  "4/dg30/bbdffffbfffffbdfffdfffffdfdg51/dffdg10/dg15/dg26/dffdfdg598/bffbg38/bbg17/bfbff",
  "ffbbg26/bbfbg13/bfffbfbfffffffbg11/bfffdfffffdfdg45/dg41/dfdg23/dfffffdg11/dg23/bff9g1",
  "2/bg30/9dg10/dfffffffffdfdffffbfbg20/9bfdfffbbfffff9fffffffff"]

/-- Packed bitset 54 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask54 : Nat := sunMask% [
  "g20/bfbfffffbfffffffffbfbbffb9dg16/bfbffffffdffdg18/dfddffdfffffffffbbfbddfffbg14/bfbf",
  "ffbbdfffffffbg11/bffffbg36/bffbfbbffffbg24/bffffbfffffffffbg20/bffffbg43/bbffbff9g23/b",
  "ffbffdfffff9bfbg13/bbg16/b9bfbg14/dfffffbffffddffffdg18/dfdg14/ddfdg45/dfdfffbfdg14/bd",
  "fdg21/9g441/bff9ffffffffbbffff9g11/bbg25/bg15/dg34/bbfbg21/bg169/bffffdfffffffffbfbbbf",
  "fd9bbg13/bfbg16/dg12/dg16/ddfffffdfdg13/bfbffffd9bg216/bg29/bg35/bffbfffffdfffffdg47/d",
  "g10/dffdg44/ddg208/bffbg18/dg22/bffffffffdg23/dfffdg22/9dfffdffff9g11/bbg23/dg29/dg34/",
  "dffffffbg22/dffffffffbfbg21/bffffffffbbfbg13/bbffffbbffffbfbfbg26/bbfbg35/bg75/ddffffd",
  "dffffdg28/dddffffdg22/dddg150/dg19/9fffdg17/9fffffffdg11/bfffbg19/dg45/bffff9g68/dfdg1",
  "1/dg15/dg13/dfffffdg34/bf9g14/dg20/9g14/bbffffffbg11/bbg14/dg13/bg21/9fbffffbbdg11/dg8",
  "4/dg23/dg603/bfbg39/bg16/bffffffffbg25/bfbg16/bg35/dg47/dg23/dg17/dg43/dg11/dg11/bg15/",
  "bg30/bdg10/bg16/bg41/dffff"]

/-- Packed bitset 55 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask55 : Nat := sunMask% [
  "g149/bbffbfbfffffffffbffeg20/ag14/affffbeffeg26/bffbfbg18/affafbfffbfbefffffbffafbfccf",
  "cffdg11/cfdefdff9fbffffffffebdbffbffbdg10/bg12/df9ddbg13/cffffdd99fbg19/cf9fbffb9dbdfd",
  "feffcbfebffcfeffbg18/9g16/dg17/cffeg14/cag17/dg22/effeg11/efffbg442/dfdfdg17/cg21/dg11",
  "/cfcg13/dfdfcfffffffdfffcg18/effdffeffcfcffffffeffefeg176/bff9g10/9ffdbff9g11/b9d9fddd",
  "fffddfffffffdfffdffffffdfdffdffdfb9fffffffddffd9fdfd9ddg10/9f9ffbbdbfd9feffeg38/cffffd",
  "fffffdfffffcffecfffffffdffffffeg34/ccfeefddffffffffdg10/cg26/ag15/edfffffbffffffabg10/",
  "effffdfffff9g19/bfffbg12/eaffedfeffebfbfff9ffffffbaffebfcffcffdg11/cfffffffddg11/effff",
  "fdfffffffcdffcfcfffffdffdfffffffffdfdeffffffffeg16/eeffefdcffeffeffeffffddg24/bfffffff",
  "affaag13/bffbafefffaffffffefffefeeffeeg31/bfbbfffffffeeffeefffbeaeeffeg10/bfafffffffcf",
  "ffeg18/cfefdffffffffbfbcaffffffbbffffffffca9de9ceffffffdff99bfce9ffffffffcffffebffbfbg",
  "12/89edcffafffafbfbbfffe9afbff9caffdff9b9g33/dfffff9bbfffbedffffecfffdffdffdff9g21/bff",
  "ff9ffffffedfffdafbff9fffffffbffffff8ff9bcfff9g145/ddfdffffffdg26/efeefeeefefffffdffffc",
  "effceedffdefeffffdffcdfedg14/dfdffffffffcfefffefefcfffeeg10/eeffcfffcg22/efeg18/eeffef",
  "fffffeffffeeeffeeefeffefffffffeeffeg24/effffeefffeffeffeeg16/eeffffcdfffdf9g12/8ffdf9g",
  "15/e99bffdfbfffffbcffcf9g16/bfffffffeffeffdffdfdfffffffffccg19/afffe9bffdf9fffffdg17/e",
  "ffcdg17/dfdfffdfdfffffffeeffeffcffdfffdfffffdfefffffffecffcfffdfffffffffeddfffecdg21/e",
  "g11/bfbg11/dg15/bfffffff9fffffdffffffffaffafffffeffffbbffffbbg14/dffdg10/dfffffdcg10/b",
  "dffff9ffffbbdfffcfffdbdg14/eebfffbeg10/acg11/dfffffedcffedg10/bffffffcffffffdcffffb9ff",
  "fdffffffdcfeecg18/dffefcb8feecfffffffdg11/9ffffff9f9fffffffffefcfffafffffffffcfff8fcdf",
  "fdfdfdfdfffffffffafefffffffffefffdbff9fffffffdddg23/dffff9bfcg147/dfceg20/d99fffffffff",
  "ebcfffe8bffffdffffff9fffffffffdddffffddfffd9g11/effffd9g10/dfceffffeefffffffff9g160/df",
  "effffdfdfffffffefdefcfecdcg17/dg18/dfffdcffffddg20/ddddffffffefffffffcffcdg20/ccff8fff",
  "ff9f9g17/eg23/dfff9g13/dfffffffffefbg15/9f9g21/8f8fffffdfffffffff9f9g23/bffbfbbg20/bff",
  "fffbdffffbd9bffffcg11/9bg14/bbfbg20/bafbfffbffffffabffffffff"]

/-- Packed bitset 56 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask56 : Nat := sunMask% [
  "g149/bbffbfbfffffffffbffeg20/ag14/affffbeffeg26/bffbfbg18/affafbfffbfbefffffbffafbfccf",
  "cffdg11/cfdefdff9fbffffffffebdbffbffbdg10/bg12/df99dbg13/cffffdd99fbg19/cf9fbffb9dbdfd",
  "feffcbfebff8feff9g18/9g16/dg17/cffeg14/c8g17/dg22/cffeg11/efffbg442/dfdfdg17/cg21/dg11",
  "/cfcg13/dfdfcfffffffdfffcg18/effdffeffcfcffffffeffefeg176/9ff9g10/9ffdbff9fffffffdfffb",
  "9d9fdddfdfddfffffffdfffdffffffdddffdffdfb9ffffffdddffd9fdfd99dg10/9f9ffbbdbfd9feffeffd",
  "g35/cffffdfffffddffffcffecfffffffdffffffeg34/ccfeefddffffffffdg10/cg26/ag15/edfffffbff",
  "ffffabg10/effffdfffff9g18/bbfffbg12/eaffedfaffebfbfff9ffffffbaffebfcffcffdg11/cfdfffff",
  "ddg11/effffddfffffffcdffcfcfffffdffdfffffffffdfdeffffffffcg16/eeffefdcffeffeffeffffddg",
  "22/bfbfffffffaffaag13/bffbafefffaffffffefffefeeffeeg31/bfbbbffffffeeffeefffbeaeeffeg10",
  "/bfafffffffcfffeg18/cfeddffffffffbfbcaffffffbbffffffff8a9de9caffffffdff99bfce9ffffffff",
  "cffffebffbfbg12/89e9cffafffafbfbbbffe9afbff9caff9ff9b9g15/bg17/dfffff9bbfffbedffffecff",
  "fdffdffdff9g21/bffff9ffffffedfffdaf9ff9fffffffbffffff8ff9bcfff9g145/ddfdffffffdg26/efe",
  "efeeefefffffdffffceffceedffdefeffffdffcdfedg13/ddfdffffffffcfefffefefcfffeeg10/eeffcff",
  "fcg22/efeg18/eeffeffffffeffffeeeffeeefeffefffffffeeffeg24/effffeefffeffeffeeg16/eeffff",
  "cdbffdf9fffffffffdff8ffdb9g15/e99bffdfbfffffb8ffcf9g16/bfffffffcffeffdffdfdfffffffffcc",
  "g19/8fffa9bffdf9ffdffdg17/effcdg17/dfdfffdfdfffffffeeffeffcffdffddfffffdfefffffffecffc",
  "ffddfffffffffeddfffecdg21/eg11/bfbg11/dg15/bfffffff9ffdffdffffffffaffafffffeffffbbffff",
  "bbg14/dffdg10/dfffffdcffdfffffffb9ff9f9ffffbb9fff8fffdbdg14/aebfffbeg10/acffffffdffffd",
  "fdfffedcffedg10/bffffffcffffffdcffff99ffbdffffffdcfeecg18/dffefcb8feecfffffffdg11/9fff",
  "fff9f9fffffffffefcfffafffffffffcfff8fcdffdfdfdfdfffffffffafefffffffffcfffd9ff9fffffffd",
  "ddg21/dfdffff9bfcg147/dfceg20/d99fffffffffeb8fffe8bffffdffffff9fffffffffdddfffdddfffd9",
  "g11/effffd9g10/dfceffdfeefffffffff9g160/dfeffffdfdfffffffefdefcfecdcg17/dg18/dfffdcfff",
  "fddg20/ddddffffffefffffffcffcdg20/ccff8fffff9f9g17/eg23/dfff9g13/dfffffffffefbffffffff",
  "fdfffff9f9g21/8f8fffffdfffffffff9f9g23/bffbf9bg20/bfffffb9ffffbd9bffffcg11/9bg14/bbfbg",
  "20/bafbfffbbbffbf8bffffffff"]

/-- Packed bitset 57 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask57 : Nat := sunMask% [
  "g168/eg35/efffffeg53/effeffffffffeffffffffeg21/cfdffdg13/efdfffffffdg26/dg45/effffffff",
  "dfdfffeffcg631/dg29/dfffffffffdg22/efffffeffcffffffffeffeg214/dfdfdfffdg19/dfdg16/ddff",
  "fffffffddg10/dfdffffdffffffffeg38/effffdfffffdfffffeffecfffffffdg41/eefeffddg19/cg56/e",
  "g59/eg30/cffeg14/cg20/eg13/dfffefefffffdg14/deg25/eeg53/effeg18/efefffeffffffefffeg49/",
  "efffefffffffeeg27/eg18/cfeg13/dg17/cefffddeffffffdffdffffedffffffffcg34/efffffffffdfff",
  "ffdfeffdg57/efffffffdg65/cffffdg150/dg37/eeg16/effffeefffdffeg10/eg26/cfefffefffffffeg",
  "11/eg30/efeg18/eeffeffffffeffffeefffeeffeg11/effeg24/efffffeg10/eg17/eg24/cg20/eg14/ef",
  "fcg26/effeg17/ccg28/dg70/cg23/cg16/edffffeeg48/dg38/effeg53/eg23/dfffcg20/effffffeg10/",
  "eeg22/eg18/efffffffcg43/efffcfefeg290/dg42/efffffdg16/dfdffffddfffdg209/dg23/effeg41/e",
  "g69/cfffcg49/dg89/dg146/"]

/-- Packed bitset 58 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask58 : Nat := sunMask% [
  "g289/ddfdffdg11/dfdg18/dg33/ddg47/dfffffdffdfdg11/dg23/dg34/dg17/dg503/dfdfdg17/dg33/d",
  "fdg13/dfffdfffffffdfffdg27/dfdg191/dg30/dddfdddfffddfffffffdfffdffffffdfdffdg13/ddffdf",
  "fffffddg10/dfdffffdg58/dfffffdfffdfffffffdg57/dg84/dfffffdg378/dg15/dg17/dfdffddffffff",
  "fdffdg14/dg44/dfffffdffffdffdfdg33/dg19/dfffdffffffffdg59/dffffdg149/ddfdg53/dfffdffff",
  "fdfffffffdffddg28/dg182/ddfffdg14/dffffdg30/dffdfdg45/ddg24/dfffdg70/dffdg23/dg14/dg54",
  "/dg107/dg11/dfffdfffdfdg33/dg19/dfffdg25/dg17/dfffdg25/dg294/dfdg21/dg13/dg17/dfffffff",
  "ffdfdffffddg52/dg303/dfffffdfdg59/dg53/dfffffdg11/dg63/dffffffdg11/dg63/"]

/-- Packed bitset 59 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask59 : Nat := sunMask% [
  "g149/bbg11/bffbbbbg21/bfbffbfbffffffbffbfbbffbbbg24/bffbfbg18/bffbbffffbbbbffbbbfffbff",
  "fddfddf9dg18/bfffffffffbbbfbffbfdffdfffdfdffdbffb9fdffbbfbff99d9fd9bf9fffbfffdfffff999",
  "f9g13/999d9f9f9f9f9b9ffffdfdffffffffd9fdff9dg34/dffdffdg11/dffdg14/dg11/ddfdff99fdg14/",
  "bdfdffdffffffffdfffffdfffbg149/dfdffff9ffffffffbfbfbfbfffbg11/bffff99fbffbffffffffdfdg",
  "11/9f9fffffffbfffffffdfff9ff9ffffffffdfdddfbfffdf9fffbg16/9g153/dfdfdg42/ddfffffffdfff",
  "fffffdffdfdfdfffdffffffddfffdg21/dfffffdg200/bfbfbbfdbfbffffffffdfffb9d9fdddd9fdffffff",
  "ffdbfb9bffffbdddffdfddg10/ddffddfdfd99dffbfffffdd9f9fd9fdg11/dg35/dfdffddffffdfffdfdff",
  "fdfffffffdg41/ddfddffdfffffffddg41/bg32/bfff9fbffb9fffffdg11/bfffffffbffbbg11/dfbfffdf",
  "fffbffbffffffffbffbfffffdfffdfdg41/dg10/ddfdfdddfdfffffffffdfffdffffffdffffdg23/dfffff",
  "ffdfdfdg13/bffbg14/bffbbg13/bffbbg13/bffbg10/bbbg15/bfffffffffbfbfbg15/bfbfffbbffbfbff",
  "fffbfbfbfbfffdg17/bffbg14/bfbffffffffbbfbfff9ff9fddfddffbfbbf9ff99ffdfbffffffffdfffffb",
  "ffbg14/99f9dfbbffbffbfbbg10/9dfffdffbb9dfffffffffbbbffbbg16/bg13/dfffffdg10/bf9g21/bg1",
  "2/dffffbf9ffbfffffff9bffffffffbfdffffffbfbfbffbg17/bbffffffffbbbbbg12/bbfffbbbbffbbffb",
  "bbfffbbbfffffffffbfbfffffffbffbbg19/bfbffffffbbffffbbfbbffffddg46/dg12/dffdfdddfdffddf",
  "dfddffdg25/dfdfdffddfdfffdfdfffffffffdfffdfdg150/ddfffdg14/bg21/9g13/dffdfdbfffdg24/dd",
  "ffdfdfffffffffdg24/9dfffdg47/dffdffffdg12/dfdffdffffffffdffdg11/ddfddg10/ddffdfddfddg1",
  "0/dfffffffffdfffffffffbf9g17/bffffffffbbbffffff9g14/bbffffff9bg10/bbffbg11/dfdg11/dfff",
  "ffdfffdffdffffbdffff9ffffbbdfffdfffdfdfdg38/dffffdffffffddffddfdfffffffddg13/ddffdg13/",
  "ddfffdfffddfddfdfdg13/dfddg293/99g21/bbg10/bbffff99ffffbf9ffff9bfffdddfffb9ffff999ffff",
  "fffffbfffffffdfff9g12/ddg15/9d9fffffffffbdg147/9fbbffddffffffffbbfbbbbfffbg15/bbffffff",
  "ff9bffffdbdfdb9bfd9bbfbf9bfffffffffbfbfffffffb99dbffffffdfddfffb9ffbdbffbbfff99fffffff",
  "fbfbdffdfffdfdfdg43/dfdfffffdfdfdfffdfffffffffdg15/dfdfdfdfffffffdfffdfffffffffdfdfffd",
  "fdfffffffdfdfff9ffbdffddfdfffffffffbbffffbg23/bfdfffffff999fdff99fdffffffff9bbdg13/bfb",
  "bg20/bf9bffbbfbffff9bdfdffff"]

/-- Packed bitset 60 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask60 : Nat := sunMask% [
  "g149/bbg14/bfbg36/bffbfbbffffbg24/bffbfbg18/bffbfffffbfbg14/dfdg22/bg13/bffbg23/bbfbff",
  "9bf9g20/9ff9g21/bf9ffbbffffdg10/ddfdffbg35/dffdg14/dffdg14/dg18/dfdg15/dfdffdg18/bg442",
  "/dfdfdg51/dg15/dfffdfffffffdfffdg21/dfffffdg204/bffdbfbg13/bfbfffffbfdffffffffdfffdfff",
  "fffffdffdfddg10/ddffdffdfd9fdffbffffffdbf9ffbfdg47/dfdffffffffdfffffdfffdfffffffdg41/d",
  "dffdg11/dg113/bg14/bffffffffbffbffffffffbffbfffffdfffffdg58/dffdfffffffffdg49/dg15/bff",
  "bg14/bffbbg13/bffbbg13/bffbg10/bbg26/bfbg17/bfbfffbbffbfbfffffffbfffffffdg37/bg20/ddfd",
  "dffffbbf9ff99ffdfbffffffffdfffffbffbg14/ddfddg10/bg11/9dfffdffbf9g47/dfffffdg12/9g34/d",
  "ffffffbffbfffffffbfffffffffbfdg210/dfffffddffffddfffddg28/dfdffffddg21/dfdg150/ddfffdg",
  "14/bg21/9g13/dffdfdg30/dffdfdfffffffffdg25/dfffdg68/dfdg11/dg15/dfdg11/dfffdfdfffdg30/",
  "bfbg17/bg17/9g14/bfffffffbbg10/bbg14/dg31/bdffffbffffbbdfffdfffdfdg53/dfffdg25/dg17/df",
  "ffdg25/dg582/bfbbg18/bfffbg15/bbg19/bffffbbbfbfbbg19/bbbfbg13/bfffbfbfffffffbg11/bfffd",
  "fffdfdfdg45/dg13/dg25/dfdfdfdg11/dfffffffffdfdfffdfdfffffffffdg23/bfffffbg33/dfbffff9b",
  "g10/9bg15/bfbg21/bfbfffbg16/"]

/-- Packed bitset 61 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask61 : Nat := sunMask% [
  "g150/bg11/bfffbbbg35/bffbfbbfffbbg24/bffffbg30/bffbbbfffbg40/bffbffbg17/bbffffbffbff9b",
  "fbffdg17/9ffbg14/9ffbg14/dg16/9g35/dffdg14/dffdg14/dg12/dfdfff9fdg14/bg14/dfffffffffbg",
  "149/dfdffff9g14/bfffbg16/99g13/dfdg11/9f9fffffffbfffffffdfffbg17/bfffdg22/9g470/bfffbf",
  "fdffbg13/bg18/dg17/dg20/dg13/9ffffffdg176/bg38/bg47/bg23/bfffffdfffffdg53/dfdffdffdfff",
  "ffffffdg10/dg36/dg161/dg17/bffbg14/bfbg15/9ffffddfddffbffbfdff99ffdg10/dfffffbg17/d9ff",
  "dg22/9dfffdfffb9g11/bbfffbg47/bf9g39/bf9g22/dg10/bg47/bbffffbbffffbfffbfffffbg20/bg38/",
  "bg69/dffffffdffffddffffdg35/dg22/dfdg150/dg19/bg21/9g13/dffdffbfffdg25/dg39/bffffdg68/",
  "dfdg11/dg15/dfdg17/dg34/bf9g17/bg17/9g14/bbffffff9g15/bg31/dg17/9ffffbbdfffdg58/ddffdg",
  "11/dg13/dfffdg23/dg20/dfddg579/9fbg39/bg15/dbfffffbff9fffbf9g20/b9fdg14/bdg13/dfffffff",
  "fbffdffffffffdfdg51/dfdg15/dg17/dg43/dffffffbffffdg11/bbffffbg33/bf9ffffbdg27/bg37/9bf",
  "ffffff"]

/-- Packed bitset 62 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask62 : Nat := sunMask% [
  "g150/bg11/bfffbfbg21/bffffbg14/bfffbg25/bg26/bbfffffffbffbbg45/bbfbffbg23/bffbffbbfbff",
  "fffffffbg10/9ffbg21/bfbffffffffdg16/9dg34/dffdffdg29/dg12/dfdffddfdg35/dfffbg149/dfdff",
  "ff9g14/bg20/99fbffbg22/9fbfffffffbfffffffdfff9g17/bfffdf9g491/bffffffdffbffffffffdg23/",
  "dg17/dg20/df9fffbfffffdf9fffdffdg215/bg29/bg17/bffffffffbg20/dfffffdg71/dg10/dg36/dg16",
  "1/dg20/bg16/bg30/bffffffffdg10/dfffffbg17/ddffdfbfffbg17/dfffffffb9dfffffffffbbbfffbg1",
  "6/bg30/bf9g39/bf9ffbg17/bfdg10/bg47/bbg10/bfffffffffbg20/bg38/bffffffffddg46/dg24/ddff",
  "ffdg42/dg15/dg172/bg41/bg29/dg39/bg55/dg31/dg15/dfdg21/dg32/dg35/dg70/dfffdg13/dg10/dg",
  "46/dg41/dfffdg44/dffdg728/dfdg69/dg17/dg41/dg12/ddg11/bfffffbg23/bg71/9g20/"]

/-- Packed bitset 63 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask63 : Nat := sunMask% [
  "fffffff991ffdfff5ffbbf3bdbf13bdf9f1bfbbf3bdd915fd9d99bd99bbfd9f11bf995fbdb991bddf55fd9",
  "911bdf9f5bg12/d9911bd9b11bddd55ff9b17bd9911fff911bf5911fbf9dff9dff5fb7ff3b97d1fb9f9f1b",
  "bfb33bd5d55f9ddbdbf5919f95911b9d9f1fb5931f9f911bffffffdf9f5b959ffbf795fbb7b33b95915b95",
  "911f9db95b9d9d9bf5911f91f1fffffffff9fffbb3b3fb93d1ff9f9ffbf3b7fb9f9ffff9f9ff91d9ff9191",
  "fbbfbffb9191fb9f91fb9999fbfffffb91fffbb397fbd5f5ff999ffb9999fbffffff9f91fbffb3fbffffff",
  "b995ff9bg10/93d17f9fff5ff3b37ff5d55f99d9df9191df91915fbbb77f95915f99f55fffffffff9f5f91",
  "9f5fffffff91915f91915fd1f15f91b15f91f1dff191fff5f5fffffffffdfffff7fffff7ddffffdffff7f7",
  "fff5d5fffdddfff5f5fff5d5fffddffff5d5fffdd5fff5d5fffffffff5dfffffd5fffffffff5d5fff5d5ff",
  "fdfdfff5d5fff5d5ffd99f9fb999fff9ffdbffffff9bf9bb9fff9bffffff9d999f99d9db9999bf99999b99",
  "9d9bf99f9b9f9d9b99999bffdfdb9d9fdb9bfffb999d9f999f9b9999bbbbbbff999dbbfd99bbg144/91f19",
  "fbff1ff99ffdbb3f7bb93f1fbffffffb3ffbb95f19fffffffd5fddfb1f19bffffffd1f99bf9f19bb1f19bd",
  "ffffbbfffdb93f5fb99f19bb3f19f91f1bbffffff91f19bf1f99b93931fbb91ff9bff5bb7b37bffffff9f9",
  "f1fbfbffbb7b33fbbfbbbffb3bf93f11b9b9f1b93f11b9b913b93913bdf9f5bd39f5f939dfb9b9d9b93911",
  "f93911fb3b15bbb999bf3919b99999fffffff9dffffbfbbff9bd9bf9f9f9fbbbbbf9d999f9fdf9f99999f9",
  "9999fdddddfb9b99f999d9f9999bfdf9fdffddfdfffffff999b9fdf9f9f99999fdffddf99b99ff999dg161",
  "/7fffffffb3ff7fffbf7g20/7ffffb3bfffbbbf7fb3ff7fffffffb3ff7fffffffb3bf7fb3bfffbfbf7fb3b",
  "f7fb3bf7fb3bf7ffffffff3bf7fb1917fb991ff99ff7bb7b7fb93d13b9f9fbbbfb33b9fbbbf99d9bbb9b9b",
  "ff1b13b99953bd1913b99953bd5df7fdf9f7bb3bf7b9795fb99913b91913bb3bf3b99b17f99913bg150/9f",
  "931fbf91ff9fff7fffb3bfffffff9f9f1fbff33fffffffbfffbf9ff19f9fd11f9fbd9f9f911f9f91ffffdd",
  "dfdf9f5f9f9f5fbfb7ffffffffdfd55f9f931f9fb15fdfd55ffff99f91993fb999ff99ff5fb3bb3f9fd93f",
  "ffffffb7bb7ffddddfbbffbf91999fb1991fffffff91991f999dff91991fdf9fffffffff9b9dff9fb91fb3",
  "991fffffff91b95f91fd1ff1991fb3b73fbfb7ffbbff7ffffffff3f73fffff7fb3b73ffffffffbffbfb3b7",
  "ffb3ff3fbfb73fb3b73ffff77fb3b73fffbf7ffbbfffb3b7ffb3b73ffbb73fb3b73fb7f77ff3b77ff7f77f",
  "d5df5ffdd5ffddff5ffff77fd7d5ffffdf5ff7f77fffffffdddddfdfd5dfd5d5ffdfd57fd5f55fddd55fdd",
  "dddfdfdf5fd7df5fffffffd5d55fd5d55fdfd55ff7f77fd7d55ff5f55fb3f37fbbf3ffbbff7bb7f3fbb3f3",
  "7fbffffbffffffbff33fbbfbbbb3f3bfb7f33bbbff3bbff33bbbfb3bb3f37bfffffff3fffbbbfffbf7f33b",
  "f7f77ffbfbbbb7f77bb3f33bf3f37b9f991fffffffbfff5fbfff3f9fd9bg11/7f9f999fdfdf9f9f9d9f9f9",
  "9ff9f9d1f9f991f9f991f9f991fdf9f5f9f9f5fdf9fffffffffdf991fbf991f9ff95f9f991fff991fb3b33",
  "fffffff9bff5fb3bb3f97d13fff9f3ff7ff7f97b19fdfdffff3919f9f951f9b979fffffff9b993f93911ff",
  "fffff939f5fbf95ff93951fb391ff93911f93b95ff3911ff3995f9195bfb991fff9ffdbf7f7ff93d1fbg12",
  "/95919f9ddffb91f59f91dd9bddd5ff99b19b9f91bb999f9bdfffdf999fdbfb9dfb91b19b91919bb1919f9",
  "1b1db919f9bf9999bf7f55ffffdffdfff5ff7f7ffd7f57fdfff5ff7f7ffd7f55fdffdffffffffdff55fdff",
  "75fd7f55fdffd5fd7f55fdfff5fffffffdffdffd7f57ff7f55fd7f55fd7f55ff7f77ff7f5dg146/1995ff9",
  "99fffdff5fffffffffd93bff9f9bf7bb3bff991ff9d99bf3999ff5dd5ffdfd1bfffffff9991bf1d91bff9f",
  "5bf19f5bf79dfbffb91bf1991bf99ffbf3fbfbffffffff993g151/b991ff99ffdff3b33f9fd13f9f9f5ff3",
  "b33fd5d55f9bd99ff1b19fd5dd5f99951f999f9fffffff91911fdf9f5f919f5f9395ffb3b33f91f11f9191",
  "1f91b15f95913ff191ff9f9f1fbd9fff99ff5fb3bf3fffffff9f9f1fffffffb59fffffffff91ff9f919f1f",
  "999f1ff19f1fb9ff1f91df1fdf9f5f939f5ff3dfff919f1f91df1fd19fff99bfdf91ff1ff1ff1ff5f5dffd",
  "f5fffdff5ff7ff7ff7ff7fffff5ff7ff7ff5f55ffffddff5f5fff5f55ffdff5ff5f55ffdf55ffdfd5fffff",
  "fffdff5ff7f5fff5f55ffffffffdfd5ff7f55ff5f55ff5f55fd1b11ffff5ff99ff5ff3b33fd3f13f9fbf1f",
  "b3b33f95b11f9df99fb3b3bf93b11ff9f51ff1b11f99b91fddf55fffbf5f91bf5f9fbdg14/91b19f91b15f",
  "9ff11ff1b11f"]

/-- Packed bitset 64 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask64 : Nat := sunMask% [
  "fffffff991ffd9ff5ffbbf3bdbd13bdf9f1bfbbf3bdd911fd9d99bd991bfd9f11bf995fbd9911bddf55fd9",
  "911bdf9f5bg12/d9911bd9911bddd55fd9b17bd9911fff911bf5911fbf91ff9dff5bb7bf3b97d1fb9f9f1b",
  "b7b33bd5d55f9dd99bf5919f95911b9d9f1b95911f9f911bffffffdf9f5b959ffbf795fbb7b33b95911b95",
  "911b95b15b9d999bf5911b91f1fffffffff9fffbb3b3fb93d1ff9f9ffbf3b3fb9f9ffff9d9fb9191ff9191",
  "fbbbbffb9191fb9f91fb9999fbffbffb91fffb9395fbd5d5ff999ffb9999fbffffff9f91fbffb3fbffffff",
  "b991ff99g10/93d17f9fff5ff3b37ff5d55f99d9df9191df91915fbbb77f91915f99f15fffffffff9f5f91",
  "9f5fffffff91915f91915f91f15f91b15f91f15ff191fff5d5fffffffffdfffff7fffff7d5ffffdffff7f7",
  "fff5d5fffdddfff5f5fff5d5fffddffff5d5fffdd5fff5d5fffffffff5dfffffd5fffffffff5d5fff5d5ff",
  "f5f5fff5d5fff5d5ff999f9fb999fff9ffdbffffff9bd9bb9fff9bffffff9d999f99d99b9999bf99999b99",
  "9d9bf99f9b9f999b99999bdf9fdb999fdb9bfffb99999f999b9b9999bbbbbbfb9999bbf999bbg144/91f19",
  "fbff1ff99ffdbb3f3bb93f1fbffffffb3ffbb95f19fffffffd5f5df91f19bffffff91f19bf9f19b91f19bd",
  "ffffb9fffdb93f5fb91f19b91f19f91f1bbffffff91f19bf1f19b93911fbb91ff9bff5bb3b33bffffff9f9",
  "f1bb3bffbb7b33fbbfbbbffb3bf93f11b9b9f1b93f11b9b913b93913bdf9f5b939f5f9395fb9b999b93911",
  "b93911b93b15b9b999bf3911b99999fffffff99ffffbfbbff9bd9bf9f9f9fbbbbbf9d999f9fdf9f99999f9",
  "9999fdddddf99999f99999f9999bfdf9fdffddfdfffffff999b9f9f9f9f99999fddfddf99999ff9999g161",
  "/7fffffffb3ff7fffbf7g20/7ffffb3bf7fbbbf7fb3ff7fffffffb3ff7fffffffb3bf7fb3bfffbfbf7fb3b",
  "f7fb3bf7fb3bf7ffffffff3bf7f91913fb991ff99ff7bb3b3fb93d13b9f9fbbbfb33b9f99bf99d9bb9191b",
  "ff1913b99953b91913b99913bd5df7fdf9f7bb3bf7b9395fb91913b91913bb3bf3b91b17f91913bg150/9f",
  "911fbf91ff9fff7fbfb33fffffff9f9f1fbff33fffffffbfffbf9ff19f9f911f9f9d9f9f911f9f91ffffdd",
  "dfdf9f5f9f9f5fbfb7ffffffffdfd55f9f931f9fb15fdfd55ffff99f91993fb999ff99ff5fb3bb3f9fd93f",
  "ffff7fb3bb3fdddddfbbffbf91999f91991fffffff91991f9999ff91991fdf9fffffffff939dff9f991f91",
  "991fffffff91b95f91f91ff1991fb3b73fbbb7ffbbff7fffffffb3f73fffff7fb3b73fffffffbbffbfb3b7",
  "ffb3bf3fbfb73fb3b73ffff77fb3b73fffbf7fbbbfffb3b7ffb3b73ff3b73fb3b73fb3f77ff3b73ff7f77f",
  "d5df5ffdd5ffddff5ff7f77fd7d57fffdf5ff7f77fffffffdddddfdfd5dfd5d5ffddd57fd5f55fddd55fdd",
  "dddfdfdf5fd5df5fffffffd5d55fd5d55fdfd55ff7f77fd5d55ff5f55fb3f33fbbf3ffbbff7bb3f3fbb3f3",
  "3fbffffbffffffb7f33fbbfbbbb3f3bfb3f33bbbff3bbff33bbbf33bb3f33bffffffb3fffbb3f7fbf3f33b",
  "f7f77fbbfbbbb3f37bb3f33bf3f33b9f991fffffff9fff5fbffb3f9fd9bg11/7f9f999f9fdf9f9f999f9f9",
  "9ff9f9d1f9f991f9f991f9f991fdf9f5f9f9f5f9f9fffffffff9f991f9f991f9ff95f9f991fff991fb3b33",
  "fffffff9bff5fb3b33f93d13fff9f3ff7f77f97911fdfddfff3919f9f911f9b951fffffff9b913f93911ff",
  "fffff939f5f9f95ff93911f9391ff93911f93b15f93911ff3911f9191bfb991fff9ffdbf7f7ff93d1fbg12",
  "/95919f99dfbb91f19f91919bddd5ff91919b9f91bb919f9bdfffdf999fdbf395fb91919b91919b91919f9",
  "1b1db919f9bf9999bd7f55ffff5ffdfff5ff7f77fd7f57fdfff5ff7f7ffd7f55fdffdffffffffd7f55fdff",
  "55fd7f55fdff55fd7f55fdfff5fffffffdffdffd7f57fd7f55fd7f55fd7f55ff7f77ff7f55g146/1991ff9",
  "99fffdff5fffffffffd93bff9f1bf3bb3bff991ff9d99bf1999ff5dd5ff9fd1bfffffff9991bf1991bff9f",
  "5bf19f5bf39dfbff991bf1991bf99ffbf3fb7bffffffff993bg150/b991ff99ffdfb3b33f9fd13f9f9f1fb",
  "3b33fd5d55f99d99ff1919fd5d55f99951f999f9fffffff91911fdf9f5f919f5f9395ffb3b33f91f11f919",
  "11f91b15f91913ff191ff9f9f1fb99fff99ff5fb3bf3fffffff9f9f1fffffff959fffffffff91ff9f919f1",
  "f999f1ff19f1f99ff1f919f1fdf9f5f919f5ff39fff919f1f919f1f919fff91bf5f91ff1ff1ff1ff5f55ff",
  "df5fffdff5ff7ff7ff7ff7fffff5ff7ff7ff5f55ffffddff5f5fff5f55ffdff5ff5f55ffdf55ff5f55ffff",
  "ffff5ff5ff7f5fff5f55ffffffff5f55ff5f55ff5f55ff5f55f91b11ffff5ff99ff5ff3b33f93f13f9fbf1",
  "fb3b33f95b11f99f99fb3b3bf91b11ff9f51ff1b11f99b11fd5f55fdfbf5f91bf5f9fbdg14/91b11f91b15",
  "f9ff11ff1b11f"]

/-- Packed bitset 65 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask65 : Nat := sunMask% [
  "fffffffbfbffdffffffbbfbbfffbbbfffffffbbfbbff99dfffffffd99bbffbfbbbfffdfffffddfffffffd9",
  "ffdbff9fdbg12/d9999bf9bb9bfffffffff9fbdfbf9fff99dffdf9dfbg11/bffffb9ff9fbffffffbffbfbf",
  "dfddffffffffdf9dfbffbfbdfffdfffffdffffddfffffffdfffdb9dfffbfffffffffbfbfdfbdbfffffffdf",
  "9fb9fffdbfff9dg152/dffff9g11/9bd9fffffffffbbffffddddfffffff99d9dfffffffbfbg10/9fddffff",
  "fffff9fdf9b9fdg14/bdbdfffffff9ffbdfffffdfff99g148/9fdfbffbg14/9ff9bg16/99g27/dfdffffff",
  "f9ffd9fffdfdg13/dfdf9fffff9fffffffbfffff9f9fbfff99g147/bffbfbffbffbfffffbbffbb9bf9fbff",
  "ffffbbffbbbdf9bfffffffdfffffbbfbbbffffffddfdfff9fdfbf9ffbbg21/bbbfbffbg13/bfffbbfbfbff",
  "fb9bdfbbfbff9ffffbg18/bffffbg18/bffbbbbfbfbbdfffdffb9bfb9bffbbffffffdf9fdg14/b9b9fffff",
  "ffbbbfdbbf9f9bfffbdff9f9g16/bbffffd9bffffffffbbbbffd9dfffffffffd99bffbbbbffffffffdfdff",
  "fbbfbff9fdffffbffffddfdffffffff99b9fff9f9g10/ddfffbfdff999g291/dddffb9fbff9fffffffbffb",
  "fbd9bbffffffbfbbffbfbbffffffffbbfbbffbbbbb9ffdbfdddffffdddbbddffffdfdfffbbbffbfffffffb",
  "bbbbf99fbbffffff99b9ff9f9fbg153/dfdfffffffbffffffffbg14/bffbg14/9ff9dfffffffbfffffdfdd",
  "dfffd9fffffddfdfffdg21/dfdg10/9dg10/9dffd9bfffdffff9ffffffbbbbf9ff9bfffffffbffbfffdddg",
  "10/999fbffbbfffffffdddfdff9bfff9dfd9fdf9g15/dffddffbbbbfffffffdbb9df9fffdffbbbffffffff",
  "bfffffbg12/bg11/bbfbg13/bbbfffbbffbfffbfbg13/bbffbfffbffffbbg27/bfffffffbg21/dg14/dg26",
  "/dfdddfffffffdfddffddfddffddddfddfdffffffffdfffdfffffffddddfffddfdg13/dfdfdffdfddffbfb",
  "ffbbfbffbffffbbffffbbbfbg14/bfffbfffffffbffbffffffffbfffbbfffffffbfbbbbbg11/bfffbfffff",
  "ffffbfbg12/bffffbfffffffbffffff999g19/9ff9bg13/bf9f9fffffffdfddffffffff9f9d9fffffffff9",
  "9ff9fff9fdf9fdf9f9fdg31/bfbf9fff99fffbfbffffffff9fffffbbfbff9ff9g14/bfb9g14/bfbfff9fdg",
  "10/b99ff9bg10/9bbg16/b9bffffffffdbffffffbffffbb9fffffffff9fbg14/dbf9g15/d999g13/bbffbf",
  "ffddg10/99bff9ff9fffffffdddfdffffffff9bf9ff99f9fffffff9fb9dfbfbffff9b9dfffffdg40/dg20/",
  "dfffffdffffffffddffffddfdfffdg23/dfffffffdffddg10/ddg146/9d9dff9fbg28/bbfbff999fffffff",
  "ff99bg10/d9bfffffffbbbbbfffdfbff9fdbfdffdg26/bfbfbffffffff99g153/dfbg14/9fd9bfffffffff",
  "bbbffddddffffffffdbb9fffffff9ffd9fdddfdfffffff9dff9fdf9fdf9d9fdfffffffffbbbffdg16/9f9f",
  "bg307/9ffffffbbbffdbf9ffffffffbbfbfffdg10/bbbbg11/dg10/bfffddfdffffbfffd9bg27/bbbg10/d",
  "ffff"]

/-- Packed bitset 66 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask66 : Nat := sunMask% [
  "fffffffbg12/bffbffffbffffffffbffbbffbbdg14/bfbbbfffffffffddg15/bfdbg12/d9bfdbffffdbfff",
  "ffffffbfbffbfffffbbdffff9dfbg11/bffffbg12/bffbfbg18/bffbfbffffdg23/dfbffffbg11/bg15/9f",
  "bbffffbffffdg152/dg35/dfddfffffff99ffdg20/9ffdg11/df9fffdg17/dg22/9g440/bffbffbfffffbb",
  "fffb9g11/bbfffffdf9g15/bfbg15/9fffbg29/bg18/bffffffbfffffbbffffbg33/bg22/bbffbfbbdfffd",
  "ffbfffbg12/dfbfdg15/bg10/bbfdbffbffbffffdffbfbg16/bbffffffbffffffffbbbbffdbg13/bffbbbb",
  "g27/bg16/9bfffffffdg20/bbbg297/dg58/dffdfffffffffdfdg44/dfffffdg167/bg23/bffbg18/dffff",
  "fffbg14/dffffffffdfffdg23/dg10/9dg10/9dffdbffffdg11/bbbg21/dfdg12/dg13/dfffdg15/bg15/d",
  "fffdffffbffffffffdbb9dffffffffbfbffffffffbfffffbg12/bg11/bbfbg13/bbffffbbffbfffbfbg21/",
  "bffffbbg27/bg75/dg17/dfffffdg17/dg17/dg26/bfbfffbfbfffffffbfffffbg47/bfffffffbfbfbg13/",
  "bfffbg11/bg33/9g20/9g17/bg11/dg11/bg14/bffffffffdg41/bffffffff9g14/bfffffbffbff9g17/bf",
  "bg15/bfbfff9g12/bb9g14/9fbg17/bbffffffffdfffffffbg16/bg16/dbg19/9g14/bbg18/bbg14/dg12/",
  "bbfffffbfffffffff9fbdffbfbffffbb9g68/dfffffdffffffffddfffffffdfffdg23/dfffffffdffddg45",
  "2/dfbg14/9g18/dfdfffffffffdg10/dffdffdg19/bfff9dbg33/9fbg309/bffffffbfbffdbg10/bbfbg29",
  "/dg10/bg11/bfffd9g29/bbg15/"]

/-- Packed bitset 67 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask67 : Nat := sunMask% [
  "fffffffbfbfffffffffbbffbffffbffffffffbffbbffbbfffffffffbffbg16/dfffffffffbfffbg18/d9ff",
  "9bfffbbg10/dffdfffffffbbdffdfddg65/dg56/dfdg11/dg200/9ff9dg22/ddg17/dg40/9g148/bfdfbff",
  "bg35/b9g40/d9g19/dfff9g19/9g156/bffffbffbfffffffffbfffbbbg10/bffffbfdfbg39/9fffbg23/bg",
  "25/bfbffffbbdffffbg31/bg26/bfbbdg27/dg15/bfbg11/dffffffbfffbdff9f9g24/bffffffffbfbbffd",
  "bg10/df9g39/dffdffffffff9ff9fffbfbg10/dfffffffffbbbg313/bfbg19/bfffffffffbffbg13/dffff",
  "ffdfdfffdg23/bffbbffffbbfffffffdffff9g159/dg16/bg14/bffbg14/9ffbdg28/ddg40/ddg10/9fffd",
  "g10/dffffffbfbffffffbg14/dg13/99g13/dffffffdfffffdfd9g19/dfffdffffbbfffffffdffddf9ffff",
  "ffbfbg158/dg59/dfffffffffdg13/dfffdg41/dffbffffbbfbffffffffbffffbbg21/bfffffffbffbg12/",
  "bbg25/bfffbg11/bg25/bfffffff9g50/dffdg11/dg11/dg63/bg10/dfffffbffbg59/dfffbg10/9bg18/b",
  "bg21/bbbfffffffffbg17/bg18/bbdg38/bffdfffffffdfffdffffffffbffdfffbg24/ddg73/dg14/ddg40",
  "/ddg158/bfbfffbfbg28/bffbffbbbg10/bbg11/bbg68/bbg153/dfbg14/bfffbfffffffffbbbffdg11/df",
  "b9g10/d9fdg27/dg11/bg19/9g319/bbg17/bg17/bg11/dg74/"]

/-- Packed bitset 68 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask68 : Nat := sunMask% [
  "fffffffffbg10/bfbbfffbbfffffffffbfbbff99ffffffffddg19/ddg12/bff9fdbg17/bfdfffbg14/bfbf",
  "ff9bdfffffffbg11/bffffbbg71/bg35/bffffbfffbg158/bg11/bffbg16/dddfffffffbbg26/dffffffff",
  "fdfdf9b9fdg14/bg14/dfffffffff99g148/dfdffffbg14/bffbbg16/99g27/dfdfffffffbffdbfffdfdg1",
  "3/dfdfdg28/9g152/bffbffbfffffbbfffbbffbffffffffbbfffbfdf9ffffffffdg17/ddfdfffdffffffff",
  "fbg23/bfbg21/bfbg169/bfffffbg11/bbffd9g10/dg36/bg16/d9fffffdg17/bffffd9bg291/dfdfffdg6",
  "1/dfffffffffdg10/dg24/dg16/dg157/dfffffffffbffffffffbg14/bffbg32/dfdddfffdffffffdffdff",
  "fdg21/dg13/dg10/9dffddffffdffffbffffffbbbffbffbg11/bfffdddg27/ddfffffffffbfffffff9g23/",
  "bbg23/bffffffffbg30/bbfbg13/bbg12/bfbg17/bffffffffbbg113/ddfffffdffffdffffffdg21/ddfff",
  "ffdg22/dfdg11/bg13/bfffbg18/bg50/bfffbg11/bg33/d9g19/bffbg26/dg11/bffd9g19/dg45/bffff9",
  "g14/bfffffbffbg23/9g20/9fdg11/dg15/dfbg17/9bg22/b9fffffffffbfbg17/bg17/9g50/dg12/bbg21",
  "/bfbffffbb9g89/dffffffdg35/dg10/ddg152/bg33/bfffbg24/bbg17/bg51/bg599/bfffffbg41/dg17/",
  "dffffbfffffbg45/"]

/-- Packed bitset 69 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask69 : Nat := sunMask% [
  "fffffffffbg10/bffbfffbbg11/bbffbbffffffffddffbg16/dg13/bg23/bg18/dfffdfffbbdffffddg41/",
  "dg11/dfffffffdfffdg25/dg35/dfffdffffddg169/bffbg18/dg10/9g24/dg13/9fffdg25/dfffdfffffd",
  "ffff9g150/dfbffbg35/b9g37/dffd9g23/dg19/9g156/bffffbffbfffffffffbfffbbffbffffffffbffff",
  "bfffbg43/bg23/bg25/bfbfffbbbfffffbg31/bg26/bfbbg16/bbg26/bg20/bfffbfffffbg23/bbg10/bbg",
  "14/dfbg39/dffdffffffff9ffffffbg19/dff9bbg291/dfdg19/bfffbg17/bffffffffbffbbfffffffbffd",
  "ffddfffffdffffdg11/bbfffbg17/bfffffffdffff9g159/dg16/bg14/bffbg14/dg17/dffdg11/ddg52/9",
  "dffdfbg15/bfbbfbffbbg14/dg13/99g14/dg14/bg23/dg17/dfbffffffbfbg203/dg17/dg11/dg53/dfff",
  "ffbffbffbffffffffbffffbbffbg18/bg10/bg39/bfffbg11/bg32/b9g23/bg26/dffdffffffffdfbdg26/",
  "dg43/b9fffbfbffffffffdfffffbbfbg23/bg20/9g17/dg11/dbg18/bg22/bb9fffffffff9fbg33/dbbdg2",
  "2/dg18/dg20/9ffdfffbg24/ddfffffdg82/ddg41/dg10/ddg148/bfffbg30/bffbffbbg11/bg12/bbg17/",
  "bg50/bbg155/bg14/bffbbfffffffffbbbffdffdg10/b9fffffffdffd9fddg26/dg31/9g319/bbfffffbg1",
  "1/bg29/dg74/"]

/-- Packed bitset 70 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask70 : Nat := sunMask% [
  "fffffff9fbfffffffffbbffbfffbbffffffffbffbbffbbffffffffdfffbfffffffffbdfbfffdffdfffdffb",
  "bg33/dffddffdffffd9fddfffbbdffdfddg38/dffdffffffffdfddg11/dg25/ddg28/dfffffddffdffffdg",
  "192/dfffffffdff9dg23/dg17/dfffffff9fffdg19/bff9dffff9g152/bbfbg25/bfffffffdbb9fffffff9",
  "fffbfffffffffbf9fffffffdfffffd9fd9g20/9ff9ffffffbdg11/99fdfbfdg148/b9ffbfbffbfffffffff",
  "bffbbbffbffffffffbfffbbfdfbbg26/dfffffdfffff9fdbfffffffbffffbfbffffbfffbbffffffbff9bbf",
  "ffffff9f9fff9f9ffffbf9ffffbg28/bffbg15/bbg11/dfdffdffdfffffdbbdbg15/bffbffffffffbfffdf",
  "b99ffffffffbfbdbfff9fff9f9dg22/bbffffffffbfbbg14/9f9g11/ddffdfdg21/dffdffffffff9ff9fff",
  "bffffff99ffffffffbfbfffbfbg170/bg43/bg27/bfffffffbfffbg31/bfffb9f9g14/bffffbfffbffbfff",
  "fbfffffffffbffffffffbbfbg14/ddfdffddffffddg10/bbfffbffffff99ffbbfffffbbfffbbfdffff99g1",
  "54/9ffbdfbffbg11/bffffffffbfffffbffbg14/9ffbdg10/ddfdffdg11/ddg31/9fffdg16/9df9dfbbfbg",
  "12/bfbbffffbbg14/dg13/99g13/ddfdffddffffd9fd9g19/dfffdg13/dfffdf99fdfffbfbg200/dffddg1",
  "3/dffdffdfffdffffddfffffffdfffdfffffffdg11/dffddg16/ddfbbfbffbbfbffffffffbffffbbffbffb",
  "g14/bbg10/bbg11/bbg25/bfffbg10/bg10/bbbg13/bfbffdff9g23/bg26/dffdg11/dffdffdffffffffdf",
  "bfffffffffdg19/bfffffb9ffdfffffdff9ffffffffbbfbg14/bbfbffbg20/bg32/dfffffdbbfffffffff9",
  "bffffffbg11/bfffbfb9g11/dfffbb9fff9bdffb9fbg33/dbb9fffffff99g13/dg15/9ff9fffffff99ffdb",
  "fbfffb99ff9fffbffbbfbf9g16/ddfffffdg41/dg25/dg11/dffddg34/ddfffffdg10/ddg146/9f9dff9fb",
  "g17/bbfffffffffbffbffbb9g10/bbg11/9bg13/bfdfffffffff9fffbg38/b9g153/9g16/bffbbffffffff",
  "bbbbffdffdffffffffbf99fffffffffbf9fddg26/dffbffffbfffbg10/bbfddffdf9ff9fff9bg293/b9g16",
  "/bbfffffbg11/bffffbbg11/bg11/dfffffdg28/bg18/9g20/"]

/-- Packed bitset 71 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask71 : Nat := sunMask% [
  "fffffffbfbfffffffffbbffbfffbbffffffffbffbbffbbg12/bfffffffffbffbg13/bg54/bbfffffddg38/",
  "dffdffffffffdfddg11/dg26/dg28/dfffffdfffdffffdg200/dff9dg23/dg17/dg35/dffff9g152/bbfbg",
  "33/dbb9g21/bf9g13/d9fd9g20/9ff9g19/9dfffbfdg149/bffffbffbfffffffffbffbbbffbffffffffbff",
  "fbbfdfbbg32/dfffffdfdffffffffbffffbg10/bg20/dfffffffbffffbfdg36/bg28/dg14/bffbg27/bg19",
  "/dbfffffff9f9g23/bbffffffffbfbbg14/df9g39/dffdffffffff9ff9fffbg22/bfbg291/bg21/bg31/bg",
  "23/dffffddg23/bffbffffffbfffffffdffff9dg154/dffbdg16/bg14/bffbg14/9ffbdg28/ddg55/ddfbg",
  "15/bfbbffffbbg14/dg13/d9g20/dffffddfd9g19/dfffdg13/dfffdf9dfffffbfbg228/dg13/dfffdg41/",
  "dffbffffbbfbffffffffbffffbbffbg17/bbg10/bbg11/bbg25/bfffbg10/bg26/bffffdff9g23/bg26/df",
  "fdg11/dg14/dg60/bg16/bffbg62/dbg10/9bg18/bg22/bbbfffdfdfff9g35/dbbdg22/dg15/9ffdffffff",
  "f99ffdffffffff9ffdfffbg316/9f9dff9fbg18/bfffffffffbffbffbb9g10/bbg11/9bg13/bfdffffffff",
  "f9fffbg38/b9g153/dg16/bffbbfffffffffbbbffdffdg10/99fffffffffbf9g29/dg11/bg19/9ffffffdg",
  "312/bbg17/bg17/bg11/dg74/"]

/-- Packed bitset 72 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask72 : Nat := sunMask% [
  "g201/dg68/dg215/dff9dg23/dg25/9fffdg19/bfffdg157/bbfbg25/bfffffffdff9fffffff9fffbfffff",
  "ffffbfdg13/d9fd9g20/9ff9g19/9dfffbfdg233/dfdg60/bg33/bffbg16/bg11/dg13/dbfdg16/bffbfff",
  "fffffbg19/dbfffdfffbg25/bbg26/9g13/dg39/9ffbfffbg22/bfbg313/bg11/bg19/bg23/dffffddg22/",
  "d9ffbffffffbfffffffdffffddg157/bg17/bffffffffbfffffbffbg14/9ffbg11/ddg16/ddg59/bg22/bb",
  "g28/d9g25/dbfd9g19/dfffdg13/dfffdf9ffffffbfbg228/dffffddfffffffdg44/dffffffffbffbfffff",
  "fffbffffbbffbg17/bbg10/bbg12/bg29/bg10/bg34/bg50/dffdg11/dg46/bg28/bfbg14/bbfbg63/bg53",
  "/bfbfffbbffff9g36/bbbg22/dg15/9ff9fffffff9g10/bf9ff9fffbffbg70/dg37/dffddg41/dg10/dg14",
  "9/bfff9fbg17/bg10/bffbffbbg25/bg13/bfdg13/bg38/b9g153/9g20/bffffffffbbffffdg11/bfd9fff",
  "ffffffbfdg32/bffffffffbg14/dffdffffffffdg294/bbg16/bbg17/bffffbbg11/bg86/"]

/-- Packed bitset 73 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask73 : Nat := sunMask% [
  "fffffffbfbfffffffffbbffbfffbfffffffffbffbbffbbffffffffdfffbg16/dffffffdffbg46/dffddfff",
  "bbdffdfdg39/dg11/dfdg38/dg35/ddfffffffdg192/dg10/9g24/dg52/ddffff9g152/bffbg36/9g37/df",
  "fd9g23/9g19/9ffdg153/bffbfbffbfffffffffbffbbbffbffffffffbfffbbfffbbg38/bffbg23/bbg21/b",
  "fffbfbffffffbffffbg31/bg43/bffbg27/bg20/bfffbfff9ffdg22/bbg10/bbg14/df9g11/ddffffdg21/",
  "dg11/9ffffffbg18/bfffbfbg291/dfdg19/bfffbg17/bffffffffbffbg14/ddfffffdffffddg10/bbfffb",
  "g17/bfffffffdffff9dg154/dffbdg16/bg14/bffbg14/dg14/ddfdffdg11/ddg55/ddfbffbg12/bfbbfff",
  "fbbg14/dg13/99g14/dfffffdfffffbffbg19/dg17/dfffdf9dfdfffbfbg200/dffdg17/dg11/dffffffff",
  "dg44/dfffbfbffbbfbffffffffbffffbbffbg17/bbg10/bg39/bfffbg45/bg23/bg117/bfbg14/bbfbg23/",
  "bg38/dbg10/dbg18/bg22/bb9fffffffff9fbg34/bbffffffff9g14/dg15/9ffdg19/d9ffdfffbg24/ddff",
  "fffdg82/ddg41/dg10/ddg148/9dff9fbg18/bfffffffffbffbffbb9g11/bg11/9bg15/dfffffffff9fffb",
  "g38/b9g170/bffbbfffffffffbbfffdffdg10/d9fffffffffbf9fddg38/bg19/9ff9fffdg312/bbfffffbg",
  "11/bg29/dg74/"]

/-- Packed bitset 74 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask74 : Nat := sunMask% [
  "fffffffbfbfffffffffbbffbfffbfffffffffbffbbffbg13/bfffffffffbffbg13/bg47/bffffffbg46/dg",
  "11/dfdg38/dg36/dg208/dff9dg23/dg53/dg157/bbfbg36/bg23/9g13/dbff9g31/dg11/9g303/bg36/bg",
  "16/bg45/bffbffffffffbg16/bfffbfffffffbg25/bbg10/bbg28/dg46/bg16/bfffffbg315/bg54/ddfff",
  "fddg33/bfffffbfdffffd9g154/bffbg17/bg14/bffbg14/dg14/ddg16/ddg31/9g23/bffbg23/bbg28/bb",
  "g26/bffbg50/bg205/dg20/dffffffffdffffffffdg47/bbfbffbbfbffffffffbffffbbffbg17/bbg10/bb",
  "g42/bg186/bbfbg14/bbfbg23/bg32/dfffffdbbg29/bg22/bbfffffbfffb9fbg34/bbbfffffff9g14/dg1",
  "5/9ff9fffffffbffffbfffffbffffffffbffbffbg108/ddg41/dg11/dg148/bfff9fbg28/bffbffbbg25/b",
  "g13/bfdg13/bg38/bg154/bg29/bbffffdg11/bfdbfffffffffbf9g32/bg22/ddffdffffffff9g294/bbg1",
  "6/bbg17/bg17/bg65/9g20/"]

/-- Packed bitset 75 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask75 : Nat := sunMask% [
  "ffffffff99g10/bfbfffffbfffffffffbfbbff99ffffffbbdg17/dfd99g10/bfbff9fdbg18/dfbffbdffdd",
  "fffffffdfbb9fff9g150/dg16/bbfbg14/bffbff9g12/9g10/bffbffb9fbffdffffff9fbg11/bg14/9ffbf",
  "fd9fbffffffffddg15/b9dg17/bg16/dddfdffbfffbf9g24/dfffffffffdfdfdb9fdg14/bbg15/dffddffb",
  "9g149/dfdffff9ffffffdfffffffbffbbg16/99f9ffbg22/9f9fffffff9ffdbfffdfdf9g17/9f9fff9fdff",
  "fffffff9fddbg157/bffbffbffffbbbffbbbffbffffffffbbffbbfffbbg26/bfbbbffffffbffbbbg24/bbf",
  "ffffffbfbg10/bbfbg150/9fffffffffbg14/bbfffffffbffbbfff9fbfffffff9dfbffffffffdddfdfffff",
  "fffdffdfffffffffbffffddfdg15/dfff9ffb9fffffdf9fbbdffddg214/bg29/bg47/dfdffb9g15/bg22/b",
  "ffdffbbbfffbfffffffb9fdffd9ffbbfdffffdfffffdffffbbbfffbg12/bbfffbbfffbffdffff9ffdbg153",
  "/dfdfffdfffbfffffffbbbg13/bffbbfffffffbfffffdg11/9ffd9fdfdddfffdffffffdffdf9fdfbg17/df",
  "dfff9fdf9g17/dff9ddffb9dbffbfffffbbfbffbffbffffffffbffbfffdfdfffffffffdf9g14/b9d9fffff",
  "fffbffbffffdg21/bfdg10/dfffffffdfff9dg148/ddg46/dfffffffdg10/ddfffdfdffffdffffffdg27/d",
  "dfffffddg15/dg10/bffbffffffffbffbfbbffbg17/bbfbbfbbbfffbbg38/bfffbg21/bbbg20/9d9ffffff",
  "fbfffffffffbfbffbg24/bffffd9fffffffbf9ddg13/dffdffdf9fffdfdfdg29/dfff9f9fff9g15/bg32/9",
  "ffdffffffffdffffffff9f9g11/dffffffbffffffffdf9g15/bfbfffdfdg17/bg10/dfdg33/dddg21/ddg1",
  "5/dg29/dddfffffdfffffffffdfdffffddffffffddg71/dg10/dffffffdg28/ddfffffdg11/dg148/ddff9",
  "fdffffffdg23/bbfff99ffffbbbfbf99ffffffffdfd9bg15/9fbfffffbf9ffdbg192/bbbbg14/bffbfffff",
  "ffffbbbfffdddff9bfbfffbfbffffffff9f9dff999g17/9ffffd9g15/99g16/9ff9fff99fffff9fbffddff",
  "fbfffdfbbffbg20/d9fffffffffd9g10/99ff9ff99f9g13/df9fdf9bg17/9dfffdfdffffdffdffffffff9f",
  "fdg148/dfffffdg10/bbfffffbg16/bffffffbg17/dg17/dffffbfffffbg24/9g11/9ffffbfff"]

/-- Packed bitset 76 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask76 : Nat := sunMask% [
  "fffffffff9g10/bfbfffffbfffffffffbfbbff99ffffffffdg20/ddg12/bffdfdg19/dffffbg14/bbbfff9",
  "g185/bffbff9g23/bg11/dg35/9ffbg14/dg16/bfdg17/bg16/dddg35/dfffffffffdfdfdb9fdg14/bg16/",
  "dffddfff9g149/dfdffff9g14/bffbbg16/99g27/dfdfffffff9ffdffffdg21/bf9g177/bffbffffffffbb",
  "fffbbffbffffffffbbfffffffbg38/bffffbg24/bbg21/bfbg175/bffffffffbffbbg14/dg41/dg34/9ffb",
  "dffdg293/dfdg63/dfdfffffffffdg10/dg36/dg162/dg19/bg16/bg26/bfffbfdfdddfffdffffffdffdff",
  "fdfbg17/dfdg25/dffdddffb9g11/bfbffbffbg11/bfffdfdg28/dfffffffffbg29/bfdg18/dfffddg148/",
  "ddg66/dfffffdffffdffffffdg28/dg22/dg151/d9g19/bg41/bffddg19/dfffffdg39/9g52/dg20/dfdg1",
  "1/dg15/dfdg54/dg35/dg22/dg15/dg29/dfdg15/dfdfffffdffffffdg72/dg10/dffffffdg47/dg148/dd",
  "ff9fdg30/bbfff9fffffffffbg11/dfdbbg17/bg10/dbg332/9fbffdg10/bbffbg20/d9g21/99ff9fffdfd",
  "g19/9bg29/dffdffffffff9ffdg148/dfffffdg10/bbfffffbg41/dg17/dg47/9ffffffff"]

/-- Packed bitset 77 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask77 : Nat := sunMask% [
  "fffffffffbg10/bfbfffffbfffffffffbfbbffbbg29/dg13/bffbfdg21/bg19/dfffbg167/bbfbg14/bffb",
  "ffbg12/bg10/bg20/bg26/bffbg70/dg10/9g24/dg11/dfdfbfdg31/dffddfffbg151/dffffbg14/bffbbg",
  "16/b9g37/9ffdbfffffdg19/9fbg15/9ffdg158/bffbffbffffbfbfffbbffbffffffffbffffbfffbg38/bf",
  "fffbg24/bg22/bfbg160/bg14/bbfffffffbffbbg13/9dfbg12/dg26/dffdg34/bdffdg293/dfdg65/dffd",
  "ffffffdffffdfffffdg36/dffffdg159/dfffffffbffffffffbg17/bg14/dg11/dffddg16/dffdfffdg19/",
  "dg27/dffbffffbfffffbffffffbfbffbffbffffffffbffbg17/bg26/bg54/bg205/dg15/dfdg11/dg51/dg",
  "10/bffbffffffffbffffbbffbg17/bbg10/bbg38/bfffbg44/bfbg22/bg40/bg71/bg15/bg32/bg20/9g29",
  "/dg19/bg23/bg10/dg106/dg17/dg15/dg82/dg42/dg11/dg148/ddffdg33/bfffb9g10/bg11/d9bg17/bf",
  "ffffff9ffdbg192/bg31/bbfffdg22/9fbfffddg18/bffffdbg15/9g17/9ff9g10/bfbffdffffbfffffbbf",
  "fbg20/dbg21/9fff9ffdg18/bfdf9bg29/dffdffffffffdffdg165/bbfffffbg41/dg22/bfffffbg45/"]

/-- Packed bitset 78 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask78 : Nat := sunMask% [
  "ffffffffddg10/bfbg15/bfbfff9bffffffffdg17/dfd9g16/dg21/dg19/bbbfffbg188/bg29/bfff9fbff",
  "fffffff9g13/bg17/bg32/9dg17/bg23/bg40/dfdfdf9fdg31/dffddfffbg149/dfdffff9g14/bg20/bbfb",
  "ffbg22/9fbfffffff9ffdffffdfff9g17/bf9g15/9fdg162/bg12/bbfffbg12/bg34/bbbfffffffffbfbg4",
  "6/bbg186/bfffbfffffbfffffff9dg23/dg17/dg32/df9fffdffdg215/bg29/bg47/dg77/dffffdfffffdg",
  "36/dffffdg157/dg19/bg16/bg26/bfffbfffffffffdffffffdffdfdg21/dfdg25/dffddfffb9dbfffffff",
  "fbbfbffbffbg11/bfffdg11/dg16/bfdg39/bfdg10/dg11/9g149/ddg46/dg25/dffffdg58/dg214/bg29/",
  "dfdg31/dfffffbg55/dg31/dg15/dfdg54/dg74/dg31/dg17/dg96/dffffffdg47/dg149/dffdfdg30/bbg",
  "11/bfbff9g11/bbg17/bg10/dbg332/9fbffddg10/bffbg20/d9fffffffffd9g10/bbffbfff9fbg13/dfdf",
  "df9bg17/9dg13/dffffffff9ffdg154/dg10/bbfffffbg23/bg35/dg56/"]

/-- Packed bitset 79 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask79 : Nat := sunMask% [
  "fffffffff9g10/bfbg15/bfbfffbbffffffbg22/9bg39/bffffffdg16/bg185/bffbffbg23/bffbffbbfbf",
  "ffffffffbfbg26/bffbfffbfbg26/bdg38/dffbfffffdg24/dg11/dfffbg17/bg15/dffddfffbg151/dfff",
  "fbffffffdfffffffbffbg18/bf9ffbg22/bfbfffffff9ffdffffffdg19/9fbfff9g11/9g164/bfffffffbf",
  "fffbbg22/bg28/bbbfffffffffbfbg33/bfbg11/bg162/bg14/bffffffffbfffbg13/9g11/dg30/dg22/9f",
  "fb9g10/bdffdg293/dg21/bg22/bfffffffbg11/bffdfffbfffffdg10/dfffffbbfffbg18/bfffbffdffff",
  "9g159/dfffffffbg26/bbg25/dffd9g16/dffdfffdg19/dfffff9fff9g17/dffbffffbbfbffbfffffbbfbf",
  "fbffbg11/bg32/bbfbffffffffbffbg51/bg149/dg47/dfffffffdg15/dfdg47/dg15/dg150/bf9g22/bg2",
  "9/ddfffffffffbddg25/dg33/dg61/dffffffffdffffffffdg29/dg23/dg30/dg106/dg17/dffffffdg91/",
  "dffffffdg28/dffffffdg11/dg149/dffdfdffffffdg23/bbfffbbffffbbbfbffbg11/bbg17/bg10/dbg19",
  "2/bbg35/dffff9bfffffbg10/9fbfff9dbg22/dbg15/9g17/9ffdfff9bfffffbfbffdffffbfffffbbg23/d",
  "bg21/bfffbff9bfbg17/df9bg29/dffdffffffffdffdg154/dg10/bbfffffbg41/dg17/dg10/bg24/9g20/"]

/-- Packed bitset 80 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask80 : Nat := sunMask% [
  "fffffffbf3fffffffffbbf3ffff3g10/bfbbffbbfffffb9bffffbg14/bb9bfffffdffbf3fbg26/b7fffff5",
  "5fffff7ffbfddfffbf3bf7ff7g14/7ff7g20/7ff7g26/7g68/7ffff7g17/bfbfff7g13/bg15/bg13/bfffb",
  "fbg41/bfffbfbfffffffffbfbg15/7g17/77g19/9ffbdffff1g11/7g12/dg13/bfff7g15/b7g14/dffddff",
  "fbg153/bbfbg14/bffbbg17/bf9bfbdg20/bbfffffffff9bbdbg25/9fbfff9fb9ffffffff9bfdffffffbg1",
  "46/3f3bfbff3fffffffffbffbbbff3ffffffffbffffbffffbg26/bfbbbfffffff3f3bg25/bffffffff3fbg",
  "11/bf3fffbf3ff3fffb3fffffffff7bg20/bffb33g10/3bg26/7f77g27/b7ffffb73ffffffffbfffbf3fff",
  "b99g25/bbfffffffbffbbg13/9g11/dffdffffb9g21/dg18/bfff9ff9bfdffffff9f9fffdg176/7g71/7g4",
  "1/7ffdf5g19/bfff37g16/bbfbffbbbbffbffffffffbff57fdbf1bbddffffdg11/bbff7bg18/bfffbbfdff",
  "7f99g154/9ff31g15/bbbg16/bbfffffffbfffffdg11/dffd9g16/ddg25/dff7ff9fbf1fffff7g11/9fb3f",
  "bffbg11/bbfbbfbffb3fffffffbffbffffffffbbfffffffbbg13/bbfbbfffffffb3fb3g25/bg12/7ff7fff",
  "fffffbff7ff7f7fffff7g59/7g47/7fffffffff7g11/7ffffffff7ffff7g44/dff5g15/7f5ffdffffffffd",
  "ffffffffdfff7g13/dff7fffff7fff7ff7ffffffff7ff7fb3f37fbbf3ffffffffb7fbfbbff37g16/33fbbf",
  "bbbfbf3bg13/bffffbfffffff7f77ffffffff3fffbg25/7g18/bb3g22/bbg23/bg22/bbg23/7g29/7g11/7",
  "fb3f3g39/7f3ffdffffffff5ffffffff9fbfffffffffdfffffd3b3ffffffffd3g16/bfbfffdg18/bbg10/d",
  "g46/dffdg30/dg25/dfffffffffdfffffffddffffffffdfffff5g22/77g16/7g24/7g16/ddg34/5ffffff5",
  "g11/dg147/b9dffdg20/bfffffffffbffbffbbbff9fb9bffffbg10/d9bg13/7f9fbfffffff9fffbg25/7g1",
  "2/bg153/bbbg28/bbbfffdffff9ffb9ffbfdffffffff9fbf9f9dbg22/dg16/9ffffffffd9fddffdf9ff9ff",
  "f9bfff9fbf1fbdbfffffffffbbff7g20/dg22/9fbf1ff9bfbg11/7fffffff9bg22/dfffffddffdf99ffdff",
  "dff9g147/bb7ffff7g10/bb7ffffbg18/7g22/57g52/1g20/"]

/-- Packed bitset 81 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask81 : Nat := sunMask% [
  "fffffffffbg10/bfbffffbg12/bbffbbg12/bg16/dffffffdffffffbg33/ddg11/dfffbg348/9g24/dg13/",
  "bg19/bg15/dffddfffbg154/bfbg14/bffbbg17/bg37/dbfdbg27/bfffdg11/9bfdffffffbg151/bffbfff",
  "ffffffbffbbbffbffffffffbffffbffffbg38/bffbg34/bfbg11/bfbfffffbffbfffbbg10/bg20/bg74/bg",
  "16/bfffbfbffffbg26/bbfffffffbffbbg13/9g14/dg46/bfff9ff9bffffffff9f9fffdg315/bfffbg17/b",
  "ffffffffbffbg11/dffdfffffddffffdg11/bffffbg18/bfffbbfdffff99g154/bffbg16/bbg17/bg14/dg",
  "14/ddg16/ddg31/9fbfdg17/dfbffbffbg12/bfbbfbffbbg28/bbg29/bg50/bg205/dg17/dg68/bffbffbb",
  "fbffffffffbffffbbffbg17/bbg10/bbg42/bg44/bbg23/bg116/bbfbg41/bg22/bfffffffffdg17/dg19/",
  "bfffdg18/bbg10/dg46/dg33/dg35/dfffffffddffffffffdg88/ddg34/dg18/dg148/bfffdg33/bfffbbg",
  "11/bg10/d9bg15/dfbg11/bg192/bg31/bbfffdg13/dg10/bf9fddg50/bfffffff9ff9fffdbfffbfffbffd",
  "g10/bbg23/dg26/9g25/9g29/ddffdffffffffdff9g147/bbg16/bbfffffbg41/dg53/9g20/"]

/-- Packed bitset 82 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask82 : Nat := sunMask% [
  "fffffffbfbfffffffffbbfbffffbg12/bbffbg13/bg26/bg47/bffffffbfbg346/9g24/dg212/bfbg36/bg",
  "38/bffbg34/bg18/bg290/bffbfffbg49/bg57/bg16/bfffffbfffffbg25/bbg10/bbg28/dfffffdg40/bg",
  "16/bfbfffdg315/bfffbg17/bg11/bg20/ddg21/bg23/bfdfffff9g157/bg50/dg14/ddg49/dfbg19/dfff",
  "fbffbg17/bg32/bg27/bg53/bg202/dffdg17/dffdg17/dg48/bfbffbbfbffffffffbffffbbffbg17/bbg1",
  "0/bbg230/bfbg41/bg22/bfffffffffdfffffdg31/bg22/bbg10/dg46/dg33/dg53/dg88/ddg34/dg18/dg",
  "147/bbfffdg30/bffbffbbg25/bg15/dg13/bg38/bg153/bbg29/bbffffdg11/bfdg10/bf9fddg52/ddffd",
  "ffffdfff9g294/bbg16/bbfffffbg95/9g20/"]

/-- Packed bitset 83 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask83 : Nat := sunMask% [
  "fffffffff3g10/bf3g15/bfbbffbbffffff9bg21/9bfffffdffffffbg26/bffffff55g15/bffbg46/7g95/",
  "7g22/bfbg17/bg15/bg13/bfffbfbg41/bfffffbfffffffffbfbg54/dffbdffff9g24/dg17/7g15/bg15/d",
  "fffffffbg154/bfbg14/bg21/bf9bfbdg20/bg10/9ffdg26/9fffff9g11/9fffffffffbg154/3g36/bg28/",
  "bbbfffffffff7g35/3fbg11/bg150/bg26/bffffffffbfffbg13/9g11/dg53/9ffbfffffffff9fbfffdg24",
  "8/7g41/7g24/bg22/bfffffffbg11/bfffffdbffffddg16/bfff7bg18/bffffbfdffff9dg158/bg34/bbg1",
  "3/dg11/dffd9g16/dg26/dfffffdfff5g17/9fbbffffbg11/bbfbffbg11/bffbg17/bg14/bbfbffffffffb",
  "g54/bg157/7g47/5g15/7f5g47/7g18/7g10/7g47/7g29/7g58/bfbg22/bg24/bg23/bg67/bg44/3ffdfff",
  "fffff5ffffffff9fbfffffffffdg35/bfbfffdg19/bg10/dg106/dfffffffffdfffffffddffffffffdg88/",
  "dg35/5g18/dg152/dg33/bfffbfffffbfbg17/bg15/dfbg11/bg192/bg31/bffffdffff9fff9ffffdfffff",
  "fff9fbfdf9dbg39/9g17/9ffffffdbfffbfbfbffdg10/bbg23/dg22/9fbf9ff9bfbg19/9g23/dffffffdff",
  "dffffffffdff9g154/7g10/bb7ffffbg18/7g22/57g52/1g20/"]

/-- Packed bitset 84 in the quad geo8r03neg z certificate. -/
noncomputable def certificateQuadGeo8R03NegZMask84 : Nat := sunMask% [
  "fffffffff3g10/bf3g15/bfbbffbffffffbbbffffbg15/bbbg10/7g28/bg23/bffbg46/7g95/7g193/dffb",
  "fffff9g24/dg17/7g15/bg23/bg154/bfbg39/bfbg21/bg14/bg53/bg154/7g17/7g57/7f7g35/7g21/bff",
  "bffffbg35/bbg86/bfffffbfffffbg25/bffffffffbffbbg13/9g14/dg50/9ff9fffffffff9fbfffdg248/",
  "7g41/7g24/bfff3g17/bg11/bg12/7fdbf9bfddg20/7bg23/bfdffffd9g158/bg49/dg14/d9g43/dfffffd",
  "fbg19/9ffbffffbg17/bg23/bbfffffffbg14/bbfbg51/7g11/bg13/7g143/7g44/dff5g17/5g47/7fffff",
  "f7g11/7ffbffffbbf3ffffffffbffbffbff3g17/bbfbbfbbbfbf3bg13/bffffbfffffffff77g242/7fbffd",
  "ffffffff5g10/bfffffffffdg35/bfbg23/bg10/dg46/dffdg30/dg25/dg17/ddffffffffdg28/7g42/7g1",
  "6/ddg34/5ffffff7g11/dg147/bffffdg30/bffbffbbfffffffbg17/bg13/7fdg13/bg25/7g12/bg153/bb",
  "g29/bbffffdffffbfffbffbfdg10/bfdf9dbg64/9ffffffffbg13/bbg23/dg24/bf1ffbbfbg11/7g41/df9",
  "9fffffdff9g147/bffffff7g10/bb7ffffbg18/7g23/7g52/1g20/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R03NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R03NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R03NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R03NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R03NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R03NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R03NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R03NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R03NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R03NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R03NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R03NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R03NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R03NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R03NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R03NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R03NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R03NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R03NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R03NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R03NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R03NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R03NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R03NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R03NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R03NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R03NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R03NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R03NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R03NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R03NegZMask30
private noncomputable def m30 : Nat := (sunMask% ["g4320/"])
private noncomputable def m31 : Nat := certificateQuadGeo8R03NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo8R03NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo8R03NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo8R03NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo8R03NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo8R03NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo8R03NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo8R03NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo8R03NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo8R03NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo8R03NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo8R03NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo8R03NegZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo8R03NegZMask44
private noncomputable def m44 : Nat := certificateQuadGeo8R03NegZMask45
private noncomputable def m45 : Nat := certificateQuadGeo8R03NegZMask46
private noncomputable def m46 : Nat := certificateQuadGeo8R03NegZMask47
private noncomputable def m47 : Nat := certificateQuadGeo8R03NegZMask48
private noncomputable def m48 : Nat := certificateQuadGeo8R03NegZMask49
private noncomputable def m49 : Nat := certificateQuadGeo8R03NegZMask50
private noncomputable def m50 : Nat := certificateQuadGeo8R03NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo8R03NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo8R03NegZMask53
private noncomputable def m53 : Nat := certificateQuadGeo8R03NegZMask54
private noncomputable def m54 : Nat := certificateQuadGeo8R03NegZMask55
private noncomputable def m54c0 : Nat := certificateQuadGeo8R03NegZMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R03NegZMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R03NegZMask58
private noncomputable def m57 : Nat := (sunMask% ["g4320/"])
private noncomputable def m58 : Nat := (sunMask% ["g4320/"])
private noncomputable def m59 : Nat := certificateQuadGeo8R03NegZMask59
private noncomputable def m60 : Nat := certificateQuadGeo8R03NegZMask60
private noncomputable def m61 : Nat := certificateQuadGeo8R03NegZMask61
private noncomputable def m62 : Nat := (sunMask% ["g4320/"])
private noncomputable def m63 : Nat := certificateQuadGeo8R03NegZMask62
private noncomputable def m64 : Nat := certificateQuadGeo8R03NegZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo8R03NegZMask64
private noncomputable def m65 : Nat := certificateQuadGeo8R03NegZMask65
private noncomputable def m66 : Nat := certificateQuadGeo8R03NegZMask66
private noncomputable def m67 : Nat := certificateQuadGeo8R03NegZMask67
private noncomputable def m68 : Nat := certificateQuadGeo8R03NegZMask68
private noncomputable def m69 : Nat := certificateQuadGeo8R03NegZMask69
private noncomputable def m70 : Nat := certificateQuadGeo8R03NegZMask70
private noncomputable def m71 : Nat := certificateQuadGeo8R03NegZMask71
private noncomputable def m72 : Nat := certificateQuadGeo8R03NegZMask72
private noncomputable def m73 : Nat := certificateQuadGeo8R03NegZMask73
private noncomputable def m74 : Nat := certificateQuadGeo8R03NegZMask74
private noncomputable def m75 : Nat := certificateQuadGeo8R03NegZMask75
private noncomputable def m76 : Nat := certificateQuadGeo8R03NegZMask76
private noncomputable def m77 : Nat := certificateQuadGeo8R03NegZMask77
private noncomputable def m78 : Nat := certificateQuadGeo8R03NegZMask78
private noncomputable def m79 : Nat := certificateQuadGeo8R03NegZMask79
private noncomputable def m80 : Nat := certificateQuadGeo8R03NegZMask80
private noncomputable def m81 : Nat := certificateQuadGeo8R03NegZMask81
private noncomputable def m82 : Nat := certificateQuadGeo8R03NegZMask82
private noncomputable def m83 : Nat := certificateQuadGeo8R03NegZMask83
private noncomputable def m84 : Nat := certificateQuadGeo8R03NegZMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [157735, 100642, 160687, 111287, 26614, 315674, 78774, 78785, 26701, 69661, 43846, 48476, 159,
    78841, 169436, 293735, 124489, 124466, 285626, 157819, 45184, 161232, 123055, 94211, 115383,
    115395, 199380, 123087, 94385, 107100, 78999, 48515, 48224, 157827, 39085, 42638, 272007,
    10400, 61594, 530, 100810, 776, 360, 69883, 169405, 38852, 34765, 44613, 61675, 160761, 38807,
    270728, 27725, 148657, 236371, 210940, 327108, 188222, 221357, 115626, 150053, 163049, 79408,
    331587, 157993, 140025, 250100, 45807, 217546, 331045, 94693, 285988, 311052, 104200, 28057,
    125702, 28250, 53800, 28277, 217621, 364361, 303893, 220758, 100974, 35952, 125786, 70360,
    158168, 243536, 11903, 109393, 233590, 114861, 193382, 95270, 208712, 101109, 266850, 12215,
    40539, 70796, 66998, 266487, 303131, 63619, 43961, 94684, 79565, 112048, 39251, 161354,
    101544, 61699, 1739, 112383, 27455, 103205, 70451, 149902, 158396, 279597, 108806, 158289,
    199781, 1457, 61635, 334900, 199721, 43899, 101006, 35213, 112542, 288047, 95021, 64951, 1227,
    1658, 208242, 303697, 109382, 11374, 101599, 70844, 123522, 1697, 360393, 103497, 35990,
    43754, 187050, 290024, 158896, 54064, 28511, 2300, 150994, 69447, 196083, 80900, 12674,
    148741, 294162, 130372, 81096, 39909, 12397, 167040, 217783, 13976, 343396, 29700, 196138,
    124921, 254473, 130309, 96191, 96225, 304167, 199839, 303907, 170154, 112644, 81153, 200980,
    81244, 13686, 288098, 286955, 253641, 151073, 44154, 198204, 113034, 82899, 101765, 29663,
    340048, 360461, 29735, 167006, 96485, 188400, 195265, 220789, 357485, 327179, 266919, 277918,
    235532, 299363, 200156, 201618, 14849, 208883, 206464, 212167, 261579, 178115, 35568, 2798,
    247088, 299445, 2140, 2243, 82231, 280939, 116399, 222384, 71903, 240960, 14150, 140137,
    49810, 96616, 130058, 196553, 406970, 143307, 279627, 279367, 162189, 223381, 338255, 164264,
    65491, 65197, 272920, 365428, 50206, 218357, 261667, 55976, 17214, 200574, 98114, 47018,
    31561, 212398, 15660, 36776, 343462, 153469, 81740, 340041, 161844, 50437, 37941, 299394,
    168484, 280436, 67151, 125252, 197270, 28938, 109686, 322224, 255705, 68434, 169930, 304020,
    66452, 136692, 151504, 96569, 54947, 103444, 116432, 72177, 325294, 304432, 116503, 311154,
    302649, 55083, 218305, 74520, 236704, 56399, 84788, 117748, 281052, 209616, 113258, 339888,
    260275, 190178, 212347, 51016, 371589, 151819, 4718, 4720, 239739, 31523, 14547, 211134,
    401979, 176178, 65624, 235683, 218116, 50251, 85099, 312213, 319508, 395583, 190477, 170995,
    361662, 303295, 170533, 56479, 293533, 351014, 416289, 118150, 143618, 55449, 206823, 212084,
    137578, 67583, 270830, 72712, 218197, 12849, 282630, 112663, 13894, 198565, 159129, 226587,
    136749, 142963, 223310, 140619, 72081, 125235, 226835, 167382, 50615, 43125, 14330, 105389,
    162106, 113111, 304309, 167126, 290894, 405414, 278123, 84564, 72398, 102077, 147714, 270172,
    384832, 83393, 346050, 351919, 335614, 102175, 3174, 310476, 212551, 16902, 340095, 288309,
    50953, 112816, 127118, 130975, 267069, 243936, 113316, 36576, 300703, 85072, 69079, 55296,
    55332, 325756, 401997, 252912, 17372, 47090, 123436, 56172, 101490, 252953, 16079, 141017,
    84164, 132737, 233983, 335690, 383033, 85563, 181224, 50395, 356711, 249605, 62148, 223566,
    223206, 170191, 29003, 80819, 140630, 153108, 29906, 124674, 322747, 159186, 181342, 220523,
    131663, 270129, 127077, 95608, 44247, 137117, 163446, 16589, 284855, 228374, 241257, 171167,
    163207, 153276]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [176168, 334473, 343702, 30064, 68727, 50213, 177429, 271677, 97123, 167618, 18137, 62519,
    262263, 82779, 244184, 153052, 30613, 163650, 313141, 282710, 362211, 212807, 362276, 149465,
    250842, 293309, 416304, 287808, 262523, 311214, 230152, 300768, 334642, 139592, 268809,
    416329, 56520, 118271, 149520, 380330, 18559, 18564, 226984, 400594, 301692, 341324, 223788,
    335810, 378925, 148040, 171681, 398682, 237466, 201757, 335871, 402755, 5951, 133296, 398732,
    368359, 305348, 56877, 368383, 400672, 410903, 315251, 387603, 416336, 111728, 268990, 369077,
    381764, 19411, 416352, 413509, 202214, 237688, 269052, 349030, 355630, 19731, 213663, 106163,
    330812, 394535, 288780, 188739, 305712, 106193, 327679, 241546, 211277, 323249, 305837,
    171931, 391425, 195594, 333916, 416371, 213961, 416385, 171979, 148875, 182803, 146268,
    224256, 394639, 57807, 191534, 352515, 296425, 368673, 416412, 416417, 111989, 416435, 88062,
    416459, 228633, 416478, 360588, 362893, 57984, 75192, 329968, 327925, 352724, 380561, 402137,
    416481, 110718, 309827, 378335, 278323, 245404, 405015, 183249, 358428, 67827, 296565, 355067,
    21306, 254160, 410853, 183320, 245447, 313748, 281517, 416503, 192013, 283469, 196951, 154425,
    332563, 416516, 176403, 416539, 385588, 385606, 401372, 359402, 327976, 278414, 383394,
    245529, 21741, 416555, 177676, 379959, 340453, 172907, 334008, 340491, 384664, 401406, 318356,
    272218, 33110, 406093, 89129, 126708, 37159, 402422, 245662, 395350, 416567, 75695, 360742,
    75818, 317485, 416588, 413544, 22387, 231762, 296955, 285104, 225073, 347256, 197029, 374359,
    173399, 76163, 401447, 328437, 416592, 309894, 363256, 22809, 363277, 364829, 365001, 382149,
    155317, 335042, 409094, 412193, 347359, 328530, 168753, 318498, 416618, 220714, 371727, 76416,
    120748, 287588, 289291, 76526, 114539, 399144, 90396, 76594, 241651, 363342, 337745, 392352,
    238369, 416639, 45683, 360903, 203404, 386541, 345401, 210286, 358668, 367929, 382251, 339986,
    343206, 59726, 387319, 240149, 235190, 203432, 410381, 354264, 416642, 69556, 416666, 240175,
    59859, 155964, 121145, 385272, 301178, 314186, 314197, 416676, 47682, 339253, 409170, 360106,
    90841, 174224, 398385, 9422, 321901, 195150, 23834, 38701, 384085, 232283, 307476, 321560,
    225412, 393332, 60326, 394979, 321151, 219557, 324467, 410534, 340742, 416691, 267801, 394325,
    350991, 195196, 91510, 232528, 165533, 347776, 216283, 92204, 124876, 234703, 235223, 416707,
    374401, 416723, 342764, 308051, 289768, 370388, 92340, 142574, 48764, 292777, 342815, 242677,
    246753, 260499, 37324, 409609, 359004, 265612, 308253, 259049, 141651, 409599, 319053, 401793,
    289831, 234844, 100270, 409429, 176706, 395509, 301538, 265909, 301552, 138559, 301583,
    308564, 48057, 135603, 122476, 176746, 61217, 402543, 329470, 277617, 350814, 175493, 122780]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [267827, 45153, 48138, 9983, 43537, 53389, 37541, 157751, 63068, 100634, 63132, 48210, 93934,
    48814, 34321, 260645, 112232, 68217, 293632, 64457, 64649, 310416, 220101, 301749, 106971,
    150266, 94152, 38786, 45742, 37668, 61600, 68273, 101055, 94131, 26770, 195239, 27099, 43727,
    127362, 108346, 79114, 279561, 34628, 49222, 315975, 10180, 93993, 63139, 129691, 136235,
    125522, 402, 243483, 333720, 11100, 287452, 69812, 142722, 140032, 250115, 115672, 79165,
    125147, 94588, 147212, 53449, 396015, 175769, 12073, 35276, 104573, 108290, 266392, 199205,
    27693, 221058, 226451, 109219, 27344, 64603, 66464, 66388, 266610, 320572, 68495, 30733,
    44086, 140333, 158407, 301790, 11883, 220332, 189444, 35189, 53852, 12295, 95358, 68500,
    300280, 80449, 68389, 266670, 255656, 279279, 80492, 64773, 12305, 12117, 70682, 11691, 39846,
    53985, 310435, 29282, 64882, 198148, 80606, 163902, 101626, 205876, 129796, 266685, 198511,
    2527, 272583, 127731, 103708, 322025, 5528, 244133, 70579, 80537, 104530, 261030, 189308,
    53779, 80548, 150949, 28338, 129990, 293028, 150884, 95262, 70598, 64917, 108377, 80446,
    115889, 49480, 205554, 37824, 107305, 301866, 312632, 221460, 217653, 189662, 180574, 13538,
    200110, 200140, 97503, 253621, 337841, 101839, 54922, 206523, 142235, 181270, 130473, 31007,
    151537, 268187, 123389, 50918, 241289, 16843, 290093, 139479, 17147, 131110, 255852, 190211,
    190423, 138820, 117103, 31680, 334596, 147825, 15925, 267159, 261850, 270741, 38969, 129889,
    112301, 272168, 294274, 229326, 117363, 81048, 104646, 209049, 12373, 123552, 116191, 74302,
    72905, 362090, 81975, 71785, 178098, 169634, 108834, 36285, 12421, 209153, 196070, 95881,
    312890, 50105, 71414, 327304, 108401, 222666, 50132, 97623, 72207, 54979, 272509, 193709,
    300434, 162124, 72317, 16524, 402382, 282548, 280109, 16635, 118019, 50728, 315074, 178303,
    72427, 65114, 140725, 223399, 374596, 124762, 40932, 287230, 4320, 5436, 262114, 383524,
    355332, 402438, 313108, 55127, 370714, 15478, 294837, 201328, 162299, 45565, 170471, 370676,
    170497, 3438, 344066, 189911, 266828, 187816, 29145, 17342, 55365, 271573, 312765, 54697,
    152910, 149317, 152913, 176974, 136895, 330362, 322246, 388334, 293063, 327504, 213208,
    230302, 379501, 213354, 416744, 171851, 416759, 145891, 213822, 288860, 271786, 376503, 58131,
    402149, 323826, 195944, 398911, 402289, 346961, 408945, 176382, 315372, 364664, 402451,
    401380, 186786, 214615, 319782, 264161, 184010, 409111, 111063, 324413, 47757, 184814, 121418,
    24136, 400814, 375782, 400064, 385954, 111164, 146717, 258161, 161744, 384405, 301509, 375813,
    377166, 356632, 383475, 139009, 334823, 374513, 292805, 326629]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [111516, 193336, 34550, 300218, 242100, 38893, 37846, 115422, 195356, 45989, 52692, 287955,
    52674, 303726, 94091, 139853, 217529, 52812, 46117, 11029, 193457, 269905, 198626, 27264,
    235270, 140002, 260766, 136382, 1434, 101574, 62097, 150767, 1213, 892, 361399, 53685, 158061,
    149301, 100922, 115562, 97302, 28669, 163878, 104490, 359957, 81626, 402517, 261209, 35632,
    223275, 53034, 340973, 163568, 239890, 316559, 368572, 167202, 54657, 140867, 30229, 85124,
    5612, 178214, 190536, 220859, 190709, 118447, 148169, 344563, 19615, 409502, 355693, 362992,
    382226, 33894, 398227, 330711, 175437]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 7, -8) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34369, 69826, 111516, 193336, 34563, 34550, 266460, 79051, 70066, 208665, 34494, 242100,
    300216, 161227, 109373, 158285, 196419, 94091, 139853, 34605, 217529, 136382, 37846, 52674,
    46117, 195356, 1213, 140002, 45885, 1434, 198626, 53685, 158061, 83571, 85124, 78971, 39272,
    115562, 29251, 115788, 97302, 139348, 104490, 321362, 268567, 340973, 74390, 163568, 239890,
    316559, 105643, 167202, 61972, 5612, 220859, 337895, 190709, 258652, 148169, 145643, 305711,
    335988, 398894, 362992, 192536, 382226, 330711, 175437]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 5, -8) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [160733, 208665, 266460, 79051, 45351, 38893, 42664, 94298, 115422, 45989, 52692, 129741,
    208138, 11029, 158285, 39566, 361399, 294003, 46117, 11268, 303726, 97392, 27264, 235270,
    34668, 402483, 64573, 97302, 80564, 49911, 1434, 95373, 163878, 193457, 150767, 142218, 82348,
    149301, 178214, 190536, 208475, 519, 260766, 277843, 61747, 10941, 28669, 196109, 359957,
    64104, 205717, 303946, 82914, 400880, 321362, 147391, 53034, 286271, 239890, 113347, 54657,
    140867, 212759, 143513, 170526, 290233, 117184, 250730, 109960, 391561, 149517, 118447,
    355693, 398894, 221323, 61114, 157152, 330709]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [43582, 34584, 9989, 34369, 34563, 193336, 160733, 161297, 34550, 111516, 266460, 208665, 79051,
    45351, 242100, 158285, 235270, 161227, 139853, 115422, 46117, 208475, 94298, 140002, 80564,
    1434, 193457, 53685, 288002, 83571, 27264, 78971, 39272, 29251, 97302, 139348, 28669, 196109,
    104490, 81626, 80724, 268257, 402517, 82915, 321362, 351049, 53034, 340973, 369150, 286271,
    239890, 316559, 61972, 190536, 208556, 190709, 258652, 355693, 335988, 67763, 398894, 186269,
    382226, 330709]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [267827, 37505, 9983, 48138, 53389, 45153, 9989, 157751, 63068, 48210, 93934, 260645, 193336,
    34369, 150266, 38784, 293632, 161297, 220092, 100771, 94152, 43727, 26927, 111516, 220101,
    49222, 94131, 242100, 208665, 34494, 127362, 79114, 93993, 161227, 279561, 34605, 69826,
    10180, 45742, 27117, 68273, 129691, 136235, 61600, 266460, 26770, 125532, 243483, 34550,
    94091, 53410, 139853, 49385, 79165, 196419, 115672, 388269, 27693, 243158, 346700, 308893,
    333722, 78971, 45885, 270741, 281591, 235440, 39272, 53449, 34563, 37799, 644, 115457, 299123,
    199344, 1033, 66388, 11768, 140002, 61689, 158407, 12073, 129796, 39041, 147119, 1434, 108369,
    104569, 320572, 68495, 28072, 35919, 12022, 70598, 140333, 163902, 35272, 53685, 266670,
    80492, 189308, 80548, 198148, 158285, 205876, 27956, 115889, 37824, 198511, 270071, 229384,
    279279, 95487, 44047, 53985, 129986, 107980, 44084, 35256, 79960, 80449, 12059, 847, 272177,
    46729, 187792, 286271, 194212, 261850, 103172, 70579, 29251, 115788, 80537, 11691, 150949,
    139348, 46117, 196109, 30733, 150884, 101626, 266685, 180504, 28749, 189975, 288074, 299169,
    180574, 12766, 13538, 12373, 200110, 211082, 71532, 200140, 2631, 176023, 96328, 253621,
    71785, 211101, 82915, 209153, 236568, 321362, 222051, 168511, 101839, 195309, 211720, 130473,
    123389, 74398, 178303, 195413, 4159, 241289, 259272, 83571, 5436, 262114, 369150, 107165,
    139479, 316559, 266786, 105643, 167509, 55886, 82676, 98082, 131146, 334596, 17342, 124998,
    320676, 201417, 272032, 129928, 52885, 64882, 150905, 189546, 64917, 49953, 272060, 81653,
    271549, 54797, 103573, 339874, 54830, 252824, 293491, 95722, 299386, 81975, 218210, 177029,
    261171, 36285, 12421, 54564, 151537, 222666, 143145, 170758, 17853, 261927, 113126, 72317,
    393636, 193718, 143914, 17868, 193738, 189773, 16635, 107435, 54998, 223425, 50918, 4320,
    153308, 273425, 247134, 179520, 273153, 244091, 15478, 294833, 5507, 241144, 151877, 144080,
    304839, 17147, 385196, 132163, 109029, 132239, 187816, 319356, 31680, 48670, 56155, 220859,
    331707, 136895, 208556, 381599, 32019, 341167, 18279, 273881, 190709, 171574, 197828, 331346,
    258573, 379501, 310925, 309373, 255072, 335915, 407858, 408756, 416773, 283122, 206977,
    305711, 335988, 401138, 398894, 119594, 21283, 32789, 312502, 115291, 231337, 398911, 21469,
    172691, 256931, 183566, 58714, 306505, 33076, 404411, 58721, 310391, 398934, 319782, 320953,
    326797, 264161, 398099, 264467, 382226, 284071, 399180, 188987, 281475, 276297, 47757, 121430,
    25302, 122217, 219958, 253860, 400064, 375637, 324730, 135101, 52194, 302117, 111164, 266038,
    100420, 368283]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 1, -4) (1, 1, 0) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [43537, 100634, 103065, 68217, 112232, 37668, 34321, 310416, 64649, 66881, 27099, 79025, 106963,
    34947, 104357, 266392, 301757, 101055, 300216, 64603, 79720, 10358, 217529, 189444, 109373,
    53852, 12295, 272583, 315975, 37846, 175769, 35189, 80606, 199205, 255594, 317568, 210923,
    11732, 292453, 189235, 383517, 181270, 255852, 15925, 68500, 29282, 43933, 28389, 71045,
    68389, 104490, 250115, 266610, 209049, 270866, 127731, 71612, 270907, 39740, 180623, 196070,
    54160, 103708, 16524, 282548, 280109, 140725, 124762, 163568, 16843, 290093, 131991, 402438,
    313108, 55127, 5520, 5612, 147825, 54697, 337895, 330362, 267159, 226712, 327504, 213354,
    253044, 177588, 258652, 196857, 323826, 401339, 315372, 364664, 186786, 90516, 184814, 121418,
    400814, 160271, 252426, 292805]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 3, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [69641, 43537, 66782, 284600, 45779, 79025, 66881, 106963, 44724, 199509, 27264, 104357, 2282,
    301757, 100703, 302465, 112214, 198418, 300216, 10358, 217529, 303782, 109373, 104294, 293846,
    53852, 12295, 79720, 243749, 94298, 27377, 249558, 175748, 43933, 208831, 79982, 292453,
    282388, 80724, 209049, 12742, 209106, 189235, 71839, 383517, 344199, 291716, 150385, 299325,
    68500, 101606, 28397, 198634, 71045, 68389, 45310, 104490, 11919, 11732, 147342, 269987,
    193563, 294190, 314985, 169612, 402254, 196070, 209543, 40728, 72134, 111379, 179092, 140725,
    131991, 313108, 132078, 198374, 5520, 280518, 83667, 131134, 4887, 56084, 113443, 54697,
    380280, 291617, 226716, 392913, 31821, 244378, 250848, 86130, 292821, 237438, 177588, 383492,
    269145, 401337, 315372, 21696, 88917, 345383, 296996, 235075, 249156, 90516, 400814, 210450,
    160271, 252426, 156987, 219980, 160364]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, 1, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [43537, 43582, 100634, 48814, 68217, 112232, 34321, 34628, 37668, 34947, 27099, 310416, 106963,
    208475, 64649, 266392, 94298, 109219, 12295, 221058, 217529, 302465, 64603, 176938, 10358,
    189444, 12305, 53852, 317568, 272583, 175769, 35189, 136942, 28210, 79950, 80606, 199205,
    301866, 189662, 80724, 181270, 355374, 255852, 15925, 176974, 344199, 301757, 79051, 64773,
    68500, 29282, 101606, 103377, 68389, 250115, 210923, 255656, 209049, 127731, 71612, 199917,
    103708, 111424, 53034, 111389, 162124, 72326, 402382, 282548, 211967, 315074, 212730, 124762,
    287230, 290093, 402438, 337878, 313108, 55127, 370714, 5520, 190423, 56084, 131234, 54697,
    152910, 267159, 262589, 327504, 230302, 213354, 253044, 258652, 263048, 213822, 67763, 323826,
    195946, 401339, 364664, 186786, 184814, 121418, 400814, 160271, 252426, 326629]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [66782, 43582, 208483, 45779, 79025, 34321, 66881, 260660, 310416, 44724, 27099, 64649, 199509,
    27493, 103256, 302465, 79720, 217529, 150385, 299325, 53852, 45310, 250115, 320049, 161810,
    209106, 243749, 94298, 293846, 28210, 43933, 199205, 375408, 211761, 199917, 291617, 198418,
    136942, 101606, 103377, 79982, 71045, 11919, 193936, 80724, 304189, 127731, 71612, 193563,
    314985, 169612, 178098, 72969, 162050, 209543, 46104, 72136, 151597, 111379, 261941, 72326,
    282548, 211967, 315074, 309022, 55127, 370714, 198374, 56084, 113443, 15925, 380280, 344199,
    206798, 392913, 260225, 239975, 177588, 258652, 383492, 401337, 364664, 336191, 119838,
    296996, 257418, 400539, 372347, 210450, 252426, 374111, 219980, 389683]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [111275, 267827, 53389, 43582, 100634, 63132, 48210, 26641, 93934, 48814, 64457, 301749, 34321,
    112232, 78877, 68217, 10431, 34563, 107874, 160733, 64649, 37557, 127362, 45742, 61600,
    220101, 310416, 68273, 266460, 79051, 208665, 37668, 94152, 243483, 136235, 115422, 270371,
    34455, 260738, 63139, 42559, 45351, 27117, 94298, 402, 333720, 129470, 27099, 79349, 308893,
    208138, 112195, 250115, 279561, 27979, 26770, 235270, 53449, 396015, 79381, 140032, 42664,
    210923, 37629, 53615, 169539, 11268, 109485, 94588, 129796, 252756, 69003, 266392, 28257,
    301790, 220332, 175769, 64796, 163902, 272177, 27264, 125522, 64665, 136942, 95358, 199750,
    101626, 11100, 80724, 64773, 61747, 12305, 35189, 261030, 53852, 37880, 28210, 10941, 79950,
    163878, 80606, 95421, 80446, 266685, 198511, 149148, 13538, 127731, 170166, 367303, 15494,
    272032, 294003, 368552, 72782, 70927, 53779, 80564, 49911, 28669, 28338, 129990, 196109,
    35124, 63296, 80449, 189553, 351076, 107305, 260219, 312632, 142218, 147455, 272583, 12766,
    200110, 123296, 354403, 74302, 362090, 206462, 82348, 130473, 12482, 151537, 292508, 343695,
    4112, 304797, 287230, 337622, 186030, 206664, 96959, 212759, 255852, 190423, 266828, 117103,
    103802, 236934, 312654, 312765, 55407, 190536, 244141, 28072, 150734, 254494, 44047, 195358,
    129889, 35256, 205564, 112394, 81653, 81048, 271549, 104646, 209049, 211074, 151246, 405393,
    272729, 303946, 123589, 267959, 321990, 107985, 81975, 72920, 253621, 187102, 402517, 178098,
    201166, 209543, 235483, 206523, 158611, 72126, 72207, 256085, 72317, 402382, 14404, 282548,
    73328, 16635, 304766, 65376, 50720, 73391, 178303, 309008, 195413, 236657, 212730, 72427,
    65114, 84656, 374596, 50906, 193750, 241289, 159339, 4320, 355332, 369150, 286271, 4394,
    310492, 233918, 294837, 3274, 46987, 311647, 137450, 201328, 105704, 131110, 30229, 170526,
    137501, 362137, 229993, 15879, 334596, 271573, 54697, 152908, 294695, 98302, 179624, 112838,
    304631, 190740, 113691, 86202, 416795, 149517, 118447, 56729, 223818, 230302, 379491, 243216,
    237630, 213727, 213797, 213822, 209984, 371664, 154128, 224742, 58131, 402149, 67763, 45657,
    398894, 323826, 251785, 315372, 364664, 402451, 345237, 186786, 179275, 119719, 183604,
    319782, 154741, 51486, 173098, 388852, 301434, 385954, 33917, 409396, 111164, 157152, 161744,
    384405, 329294, 375813, 330709, 377152, 139009, 291255, 52424]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [157751, 63068, 38893, 43783, 94226, 94131, 147212, 519, 129691, 34668, 298952, 30707, 112549,
    114928, 226451, 189444, 39846, 158407, 266505, 115889, 129741, 66464, 70579, 68495, 80502,
    95373, 29282, 11029, 150767, 35272, 129810, 79892, 266670, 116191, 223281, 181270, 290093,
    84771, 5528, 31680, 94995, 70682, 12295, 53985, 310435, 293028, 300280, 150884, 193457, 11410,
    12075, 229326, 117363, 101276, 147372, 71180, 128781, 72905, 142235, 108415, 316690, 272509,
    273031, 109577, 140736, 223399, 167496, 236906, 162299, 194280, 262154, 344066, 320096, 17342,
    55365, 290233, 250730, 391561, 400954, 213208, 365652, 171851, 358399, 346961, 7919, 214615,
    409532]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 7, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [195206, 9983, 63068, 157751, 34369, 9989, 45153, 161297, 34584, 79068, 94131, 43727, 147212,
    169575, 39272, 189444, 46117, 158407, 12075, 35272, 27344, 70579, 80492, 11691, 39846, 29282,
    193457, 140333, 53685, 180574, 181270, 290093, 262114, 139479, 5528, 31680, 261850, 94995,
    254336, 12295, 53985, 293028, 150884, 64882, 12022, 66388, 79892, 115889, 266670, 361586,
    288002, 355287, 101276, 12373, 103612, 320653, 142235, 72326, 273031, 123389, 223399, 40932,
    16843, 83567, 370714, 162299, 194280, 17342, 131234, 190709, 388334, 213354, 258652, 171851,
    416759, 305728, 230715, 358399, 270516, 214615, 334823]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 5, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [195206, 63068, 93956, 9989, 161798, 34584, 112120, 43783, 126939, 79068, 167, 1005, 226451,
    169575, 70430, 124435, 38915, 266505, 114928, 189452, 30707, 109413, 115889, 262114, 34668,
    129741, 292415, 311035, 281558, 66464, 11410, 70990, 129810, 160713, 254684, 223281, 181270,
    196206, 290093, 5528, 115754, 254336, 95373, 123209, 95145, 11029, 193457, 79892, 300267,
    361586, 64104, 409796, 107280, 45438, 355287, 101276, 147372, 320653, 96361, 28983, 292304,
    72326, 140400, 250455, 144000, 84771, 4454, 144103, 162299, 262154, 17317, 131234, 290233,
    400954, 381687, 213208, 133293, 171851, 295890, 305728, 372861, 358399, 21205, 210538, 409758,
    416808, 381304, 409532, 271954]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 7, -8) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [195206, 93956, 34369, 9989, 100829, 161798, 126939, 34584, 199367, 79068, 79127, 169575,
    124435, 311422, 70430, 147212, 266505, 38915, 79720, 30707, 158407, 12075, 109413, 115889,
    70579, 140323, 70990, 160713, 254684, 377322, 181270, 196206, 83567, 166336, 248959, 31680,
    292415, 115754, 254336, 123209, 150884, 95145, 64882, 112549, 12022, 95403, 104223, 79892,
    361586, 288002, 409796, 229326, 304155, 355287, 103612, 320653, 142235, 72326, 123389, 304430,
    302163, 250455, 144103, 17317, 131234, 381687, 379790, 221252, 171851, 305728, 230715, 372861,
    21205, 342858, 210538, 33866, 366700]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 5, -8) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [37505, 9983, 43582, 195206, 9989, 63068, 48814, 34321, 34369, 26927, 205411, 260660, 150266,
    64649, 161297, 37557, 78877, 94152, 129691, 310416, 260738, 34567, 169419, 61600, 208665,
    45742, 43727, 68273, 79051, 79068, 69853, 286004, 34584, 39272, 79114, 93993, 312796, 266460,
    136235, 125532, 243158, 64539, 177303, 208475, 79271, 34838, 115913, 79720, 28210, 250115,
    282359, 293995, 11817, 79165, 103256, 396015, 270741, 109280, 136942, 72789, 94298, 27493,
    311422, 199344, 222241, 27693, 69003, 302465, 79950, 210923, 176938, 340025, 94510, 44047,
    1770, 12075, 42520, 27320, 79533, 123152, 64864, 11691, 37880, 10941, 196109, 28257, 299020,
    80449, 199205, 104573, 103172, 12022, 35256, 169575, 320049, 361586, 298997, 139348, 36013,
    64917, 266597, 27962, 53685, 288002, 198511, 139083, 129166, 29251, 96143, 189553, 847, 49398,
    255656, 1904, 12766, 294312, 14871, 291530, 199917, 82198, 107924, 4060, 30030, 143610,
    178036, 70579, 158001, 129990, 28365, 101606, 150905, 95403, 140323, 351076, 269944, 143002,
    193936, 81653, 12341, 117952, 127731, 1977, 209153, 95817, 113080, 54476, 195309, 142235,
    103708, 309022, 195413, 83567, 187792, 286271, 139479, 15494, 237163, 109029, 113443, 31680,
    334596, 228290, 294695, 206798, 294003, 35189, 150884, 272168, 260888, 147430, 312632, 217652,
    211074, 354403, 36230, 282734, 103612, 196166, 178098, 108834, 82915, 322344, 340880, 31006,
    338010, 17853, 111389, 72317, 72326, 123389, 261972, 143290, 315074, 152444, 223011, 4276,
    14451, 402438, 83597, 294837, 288330, 415023, 46987, 250508, 82714, 131146, 61972, 131234,
    62403, 85239, 190534, 200623, 98303, 179624, 112836, 196662, 304631, 17604, 200659, 35792,
    131494, 12059, 147338, 180574, 200110, 261134, 259729, 151246, 304204, 209464, 277933, 13769,
    320653, 253621, 61903, 359704, 108401, 111424, 14997, 256085, 282548, 167442, 115084, 402657,
    302163, 301912, 131943, 50879, 382698, 73608, 287230, 355332, 369150, 153308, 377894, 179520,
    197658, 233910, 167509, 250486, 168625, 17056, 55886, 82676, 233931, 15680, 266818, 320112,
    31585, 56084, 187816, 144299, 181142, 152910, 303300, 30450, 31872, 256017, 144548, 262410,
    50346, 16292, 279432, 117948, 5171, 74209, 190709, 409813, 236048, 86202, 379790, 416795,
    362467, 213097, 197828, 243213, 379491, 309369, 352281, 365651, 253044, 416816, 255072,
    243216, 416845, 258652, 394486, 274405, 115240, 19566, 171851, 218932, 138055, 416848, 415251,
    332040, 416759, 416878, 224104, 416881, 230715, 374209, 305902, 87594, 395189, 20378, 287571,
    379550, 369213, 67763, 398894, 323826, 231249, 398911, 119670, 327964, 207355, 364664, 68907,
    416910, 270516, 332669, 186786, 126668, 345283, 325100, 119838, 154741, 416927, 275699,
    214855, 211281, 192431, 275801, 99277, 354481, 215157, 343558, 416930, 336396, 416958, 238197,
    316502, 416971, 99584, 173903, 382226, 276163, 168774, 23424, 155981, 396214, 9276, 361070,
    349561, 234493, 320369, 106612, 276469, 51789, 33632, 47738, 66073, 99874, 411620, 216158,
    42045, 412338, 386617, 355118, 78082, 225925, 314483, 146464, 122087, 375909, 219908, 204526,
    168243, 33917, 139009, 384490, 233334, 343102]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [267827, 48138, 53389, 157751, 45153, 260645, 100634, 63132, 93934, 112232, 220101, 63139,
    160733, 94131, 100771, 279561, 115422, 27117, 243483, 37629, 34494, 139853, 106963, 39026,
    94762, 34550, 37668, 26770, 53449, 266392, 64603, 333720, 282180, 46117, 140032, 161810,
    127362, 49222, 45885, 12305, 80564, 35272, 10180, 140002, 308893, 279279, 80492, 254336,
    53852, 53985, 1434, 29282, 80606, 301790, 11768, 189444, 175769, 346700, 320572, 28338, 68500,
    195358, 158285, 158407, 111864, 11100, 266670, 266685, 348511, 163999, 53034, 193718, 178303,
    83571, 262114, 255852, 271573, 176974, 267159, 208556, 206137, 220332, 178754, 64773, 80537,
    80548, 49911, 64882, 70598, 66388, 272177, 205554, 271549, 13538, 12373, 80815, 176023, 38267,
    36285, 211835, 12421, 115019, 209543, 206523, 151537, 222666, 170758, 402382, 16635, 262031,
    236657, 83417, 212730, 223399, 16740, 374596, 40932, 4320, 55127, 15478, 162299, 96959,
    190423, 229993, 312765, 83921, 206088, 65729, 381599, 230302, 18925, 209984, 397989, 315372,
    264161, 264465, 284071, 47757, 184814, 385954, 326629]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 3, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [267827, 0, 48138, 157751, 48210, 45153, 93946, 260645, 208483, 193336, 242100, 66782, 220092,
    27117, 94131, 243483, 198418, 34550, 279561, 34494, 94091, 37799, 235440, 78971, 127362,
    139853, 45885, 64603, 45310, 247868, 150385, 320572, 279277, 53852, 158407, 103377, 104223,
    66388, 100771, 199432, 178754, 80492, 46117, 97334, 1434, 310435, 95145, 107980, 70598, 79982,
    266670, 11768, 189975, 209106, 222051, 168511, 101839, 178303, 5436, 140002, 34605, 80537,
    80548, 30708, 158285, 49953, 49656, 272177, 115889, 266685, 288074, 299169, 198296, 271549,
    12373, 185798, 211761, 36285, 14046, 162050, 346181, 170758, 190037, 74398, 54998, 4159,
    127333, 73671, 259272, 153295, 189886, 132219, 131207, 56155, 244411, 381599, 273881, 239975,
    341420, 383492, 305711, 119594, 348198, 398934, 264161, 155604, 257418, 356288, 284071,
    400539, 47757, 121430, 210458]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, 1, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [111275, 49211, 0, 161798, 26641, 63132, 127362, 243483, 198418, 93956, 63139, 26996, 180222,
    34550, 37629, 38915, 27117, 175769, 140309, 310434, 185798, 163999, 327162, 64773, 158212,
    53852, 49911, 195358, 64882, 112549, 80446, 80815, 124654, 272729, 303946, 116224, 72920,
    153295, 144103, 105704, 190423, 248022, 21205, 416983, 315372, 327995, 183604]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 3, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [49211, 0, 93946, 93978, 42543, 208483, 26641, 34494, 93956, 100771, 63139, 198418, 103097,
    34695, 169534, 66782, 37629, 26712, 259572, 94762, 160874, 34550, 150292, 150385, 180222,
    205389, 79127, 26996, 115422, 312146, 64603, 64558, 111864, 48862, 279279, 80492, 254336,
    27939, 310434, 103377, 11768, 185798, 124654, 209106, 222852, 128802, 248022, 140002, 34605,
    39488, 178754, 64773, 97334, 1434, 195358, 95145, 28590, 49656, 339874, 29505, 111901, 35328,
    108388, 116224, 29594, 361561, 162050, 2948, 170758, 16483, 85652, 73671, 270205, 153295,
    346763, 84878, 127120, 151837, 348696, 55407, 65729, 131391, 132759, 386826, 8077, 303023,
    328583, 318585, 417000, 399193, 121430, 156365, 417011, 166713, 307832]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, 1, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [63068, 160685, 34317, 285601, 37505, 9989, 48210, 157751, 66782, 260645, 78826, 34494, 208483,
    157819, 78920, 38835, 27264, 123047, 69725, 220092, 43846, 169405, 69826, 94403, 26762, 39272,
    43727, 79114, 161227, 94298, 199380, 208665, 123087, 94172, 26996, 10400, 125532, 161297,
    69899, 266460, 128507, 140002, 34605, 42675, 128570, 26886, 27209, 10318, 53615, 222455,
    222023, 150385, 644, 270741, 10877, 302465, 279279, 70141, 221357, 312146, 46080, 115447,
    161402, 175748, 312805, 321382, 222468, 10614, 293846, 163049, 64864, 150949, 30708, 45310,
    847, 293995, 299325, 163799, 217621, 28294, 66394, 287452, 114920, 248839, 259572, 217611,
    364361, 11919, 79982, 53685, 272366, 11768, 303893, 220758, 199554, 52671, 242131, 355272,
    150518, 27693, 80294, 375408, 53857, 30733, 72789, 79960, 64951, 125691, 287972, 48862, 11374,
    64728, 125702, 158285, 303701, 49656, 39591, 79865, 80492, 266850, 139348, 53985, 97334,
    35974, 52885, 115913, 147430, 35020, 101006, 125643, 95358, 1434, 129986, 12022, 198154, 1739,
    29251, 101212, 39846, 260869, 35956, 150998, 27956, 158956, 96108, 28210, 1285, 205690, 10950,
    261355, 209507, 280939, 310461, 339874, 211082, 29505, 252824, 304204, 163973, 222785, 81244,
    314985, 365082, 177336, 82869, 201618, 2042, 101765, 82915, 71306, 313157, 28954, 67398,
    81372, 101402, 286872, 299247, 140160, 222666, 284744, 236445, 222032, 2386, 46729, 188292,
    29417, 209017, 271549, 249505, 180574, 229384, 130167, 211669, 54830, 261323, 223165, 353865,
    123589, 206405, 201602, 72905, 280454, 28938, 209106, 13069, 361561, 2881, 72969, 242400,
    321362, 50532, 340880, 168511, 187105, 66454, 383507, 71414, 103681, 130453, 241134, 140137,
    116007, 261252, 54551, 46104, 103444, 109762, 160954, 72177, 16455, 140677, 96853, 54998,
    152444, 50879, 212043, 241281, 73671, 254473, 196148, 193936, 63332, 147338, 299169, 111578,
    193523, 327177, 206281, 169887, 62207, 151395, 111901, 113018, 35508, 151131, 2798, 206481,
    317589, 46183, 189166, 346181, 209543, 168531, 129334, 96571, 29009, 110074, 96616, 269682,
    209229, 117481, 17853, 111379, 103778, 73244, 140644, 83102, 84497, 176104, 31198, 15084,
    137117, 163442, 261972, 73327, 118019, 42830, 348064, 4138, 195428, 4159, 351919, 279642,
    15228, 5409, 223021, 186420, 74494, 195873, 73684, 218305, 223049, 300651, 278011, 346763,
    286271, 139481, 161587, 250687, 125977, 15380, 127118, 367390, 127120, 66583, 139515, 73866,
    198374, 15536, 50206, 3293, 250508, 180751, 48931, 4739, 362170, 218357, 317461, 17174, 3413,
    132163, 17214, 200574, 151949, 30265, 17228, 310263, 152799, 152026, 113427, 50272, 61972,
    131207, 113441, 319356, 116537, 117168, 351022, 131319, 294709, 344199, 392913, 105799,
    131343, 38525, 5023, 109975, 200704, 50346, 152091, 5254, 223507, 201544, 74209, 221445,
    288074, 14730, 124950, 355292, 314950, 199839, 80724, 304189, 286827, 266975, 261170, 101367,
    40118, 181262, 371264, 72262, 411219, 220523, 16483, 262348, 17860, 84555, 218004, 17908,
    226898, 319458, 147714, 73393, 118042, 279385, 294776, 126202, 152481, 212551, 187792, 248972,
    290207, 105581, 288221, 83597, 194231, 168625, 113347, 167202, 110212, 142407, 46548, 38056,
    401979, 237163, 65624, 262145, 132239, 50232, 15680, 85072, 261713, 309176, 4887, 206707,
    348532, 56084, 229993, 62403, 177471, 164388, 293533, 143610, 15989, 126046, 250706, 136895,
    210805, 288347, 293536, 84074, 273260, 65729, 17524, 327344, 267185, 250568, 131391, 3626,
    250599]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [348154, 123465, 273265, 107558, 262410, 97192, 279436, 5171, 322675, 36848, 313141, 12373,
    71973, 304274, 303241, 304387, 46908, 116501, 288207, 65542, 132078, 4720, 31523, 200553,
    209309, 31561, 322363, 18047, 31680, 320676, 291617, 190534, 200623, 302545, 63799, 72695,
    5055, 53199, 131419, 206183, 30660, 168679, 177499, 393381, 41332, 218567, 18279, 41370,
    406857, 293309, 190709, 177520, 369370, 86130, 330288, 236048, 319590, 379790, 171492, 137855,
    242467, 118288, 190911, 86270, 127915, 111952, 389776, 244465, 239975, 237298, 417032, 400594,
    392850, 383581, 223778, 145024, 362582, 393550, 223826, 118520, 341420, 145064, 5866, 201757,
    259799, 396594, 326711, 5955, 355488, 145219, 106047, 413453, 283007, 145325, 247316, 242950,
    417040, 86627, 270478, 410832, 206940, 251172, 417059, 375483, 267292, 417083, 401085, 415989,
    355592, 305458, 198919, 391668, 145599, 213598, 251293, 360213, 206977, 383492, 312411,
    234265, 87835, 20659, 219121, 376430, 224378, 32649, 380473, 74837, 400697, 412077, 224512,
    161065, 368675, 75022, 228607, 417099, 417105, 417124, 352612, 318141, 341691, 405916, 371664,
    413982, 417138, 306196, 214327, 154059, 344888, 154090, 348174, 231031, 7092, 162543, 7177,
    99049, 417152, 126624, 415178, 269145, 245352, 369213, 398894, 21131, 21154, 345025, 411856,
    395202, 321325, 286309, 417171, 373658, 281507, 296670, 321538, 196933, 220227, 385566,
    231361, 256931, 7664, 176403, 417191, 359400, 336187, 58559, 21696, 315378, 183493, 364688,
    338757, 417214, 235597, 417220, 347034, 381399, 126691, 417245, 360693, 319782, 417254,
    154822, 281773, 328209, 22225, 231696, 119946, 411481, 369898, 409036, 313856, 275680, 356165,
    89340, 75720, 354705, 356755, 214951, 340194, 275801, 347246, 411886, 302808, 155083, 215089,
    401447, 417275, 398335, 403441, 417285, 368524, 360835, 365001, 409096, 366145, 90001, 416618,
    99412, 371735, 228742, 332939, 416930, 249156, 215452, 245914, 297189, 297202, 392682, 276051,
    99532, 90396, 59562, 394865, 339228, 114556, 398099, 314157, 363351, 90551, 382226, 128363,
    8812, 257418, 400856, 401542, 400539, 194976, 198064, 174034, 45027, 155986, 168110, 198087,
    316845, 366293, 90625, 417298, 368977, 47682, 312686, 347645, 90755, 349533, 336654, 417315,
    370180, 405161, 333066, 9246, 366409, 174224, 381455, 349578, 349597, 207652, 310033, 187664,
    401564, 400739, 179794, 62759, 91228, 184778, 60360, 66073, 121430, 210450, 208598, 33741,
    289685, 99868, 416691, 363870, 121553, 339502, 216158, 9634, 42045, 234588, 216221, 222339,
    314382, 204291, 68131, 329103, 174648, 165533, 307832, 417338, 60713, 138209, 400008, 302836,
    400232, 45086, 100122, 238586, 385895, 417352, 51896, 307970, 42147, 280658, 389004, 399397,
    280046, 253716, 134591, 317200, 219798, 289770, 397346, 227620, 375156, 406788, 382478,
    317234, 345781, 399431, 299937, 400582, 146525, 204402, 185185, 25313, 374111, 400063, 254264,
    375782, 62839, 277225, 319016, 92601, 204565, 221017, 204671, 92790, 157115, 298492, 372138,
    61196, 417375, 326988, 389683, 142630, 417388, 266038, 394172, 34192, 135892, 242777, 228002,
    343102, 343118, 417405, 350243, 359916, 359304, 298809, 302919, 354918, 175576, 211419,
    400774, 266245, 142006, 26487, 389118]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [9983, 100642, 93978, 78774, 26701, 157735, 69641, 34369, 78789, 78841, 43599, 127362, 44724,
    100771, 284600, 115405, 38784, 27146, 94131, 150266, 242100, 107773, 94385, 48476, 124466,
    530, 298993, 27119, 293735, 46036, 198418, 286000, 45779, 94091, 78971, 66881, 61594, 312796,
    69883, 193336, 34550, 107100, 45742, 160761, 93993, 285988, 147119, 26712, 40539, 53410,
    260739, 11691, 376004, 222483, 260784, 168409, 114894, 129691, 34563, 293632, 79215, 27409,
    210940, 35418, 79720, 139853, 303826, 188222, 104357, 333722, 101606, 365061, 259182, 293797,
    235440, 39488, 129440, 115788, 158396, 38967, 39041, 334900, 360393, 45813, 346700, 272387,
    400350, 43933, 1697, 94785, 199344, 281591, 303054, 103172, 64171, 158090, 150884, 53800,
    286836, 150616, 1457, 196419, 37895, 11732, 39334, 104152, 39293, 205487, 69447, 70844, 54064,
    108369, 848, 268153, 158168, 163058, 311052, 317037, 199721, 70579, 272032, 35919, 129928,
    142188, 66998, 95021, 158289, 80449, 129915, 280366, 1227, 266670, 70401, 139311, 101544,
    28250, 35256, 28397, 123522, 70598, 208252, 12073, 35272, 43961, 103213, 53811, 294312,
    199917, 272629, 49810, 113126, 4385, 114861, 28057, 70796, 101599, 44084, 299074, 247978,
    37824, 205740, 71532, 193563, 71785, 12421, 217783, 209153, 360461, 211720, 304020, 14150,
    393636, 270021, 193738, 50728, 113258, 105643, 4766, 98082, 194280, 140025, 64882, 150905,
    189546, 64917, 1658, 299123, 28749, 147309, 269987, 28774, 81754, 103573, 277918, 49742,
    37941, 169612, 71675, 400866, 197270, 185776, 196451, 175883, 62227, 236568, 243749, 195309,
    351049, 14184, 123665, 130271, 127834, 170758, 229884, 261941, 190037, 365452, 312740, 74398,
    178303, 131943, 40928, 290092, 5436, 65197, 72518, 14536, 55175, 181058, 82676, 309137,
    131146, 15660, 167588, 381376, 212679, 56155, 237203, 226716, 5025, 141084, 153052, 355350,
    243368, 97255, 46117, 196083, 38981, 187050, 80902, 180504, 112407, 96225, 304167, 218197,
    54797, 170154, 180554, 293491, 96292, 50437, 12849, 294190, 299386, 168484, 71287, 81971,
    344055, 211101, 167040, 108834, 68434, 198565, 71344, 101839, 54472, 217962, 54564, 14230,
    80819, 140619, 31086, 151568, 81593, 272509, 218267, 406666, 290894, 84529, 83168, 123731,
    72398, 143290, 102077, 196553, 83335, 102112, 131902, 97888, 188358, 217879, 102175, 50918,
    311154, 17984, 73585, 73608, 259272, 83571, 365418, 125995, 266786, 4590, 151877, 280518,
    131134, 132176, 256096, 319397, 85799, 55296, 187816, 17292, 334596, 126321, 380280, 124998,
    294673, 140988, 223449, 46661, 208556, 209696, 56183, 123876, 201419, 201431, 113492, 74016,
    244184, 376098, 261503, 334921, 16332, 152075, 322821, 267223, 402401, 250852, 273881, 392697,
    291404, 400961, 171574, 290346, 258573, 259107, 18886, 310925, 309373, 258578, 133296, 400672,
    315261, 19227, 177588, 133549, 129002, 153774, 159662, 417418, 296261, 398818, 20879, 230985,
    98966, 354018, 341647, 251728, 21137, 119594, 417438, 254160, 183320, 398911, 259433, 401337,
    315998, 336119, 390034, 327976, 33082, 340453, 172901, 58721, 310391, 398934, 296792, 75695,
    258920, 214976, 203329, 354505, 316788, 347355, 399146, 238293, 345401, 194959, 314197,
    195069, 310029, 33567, 90841, 246294, 321151, 384173, 397773, 232424, 417442, 412342, 178748,
    232528, 384245, 148401, 269365, 77699, 299861, 409337, 232810, 242677, 375909, 219908, 252426,
    366602, 247800, 253860, 238889, 324730, 217166, 149818, 61308, 135960, 350271, 391140, 122854,
    387109, 409948, 240388, 353822]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [267827, 53389, 45153, 26614, 93946, 48138, 111287, 69661, 93926, 79025, 53449, 94211, 220101,
    64071, 199450, 124489, 136235, 115457, 11181, 26770, 300216, 61600, 272007, 250100, 107980,
    11903, 108346, 103110, 49305, 249558, 303782, 12215, 100703, 217529, 320572, 107794, 68495,
    112214, 115672, 268122, 279561, 27377, 160772, 95487, 61699, 80548, 150989, 49953, 115889,
    292453, 13538, 2631, 71839, 400352, 195413, 273425, 244091, 36576, 186041, 68471, 261030,
    254343, 44047, 196109, 95414, 101626, 71045, 266685, 243340, 294162, 81779, 95722, 13686,
    299363, 282630, 255705, 291547, 167006, 169930, 270807, 195686, 44247, 223425, 343702, 209616,
    4490, 5507, 243936, 152530, 49196, 212398, 252912, 291716, 244378, 381599, 373947, 338610,
    390284, 346667, 345383, 47629, 188987, 225412, 370264, 378381, 410534, 25302, 156987, 160364,
    399540, 368283]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [0, 69608, 101, 205411, 43578, 69628, 93926, 34321, 260660, 103102, 79025, 27216, 52577, 280390,
    376019, 63110, 43707, 64558, 107980, 108791, 100703, 103110, 44552, 250100, 27439, 107794,
    220101, 340017, 70011, 43739, 10999, 95487, 187500, 400352, 108346, 124448, 42639, 79289,
    27377, 68471, 28072, 150857, 112566, 284663, 260896, 104223, 115889, 292453, 101155, 127801,
    143398, 5507, 287213, 70668, 310435, 288033, 124921, 11501, 150989, 272340, 95414, 281637,
    71045, 142841, 68421, 195285, 142858, 69419, 299363, 167006, 169930, 143847, 211967, 181032,
    171044, 85547, 213354, 153711, 367750, 196981, 246017, 405133, 411937, 156340, 392880]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [0, 267827, 45153, 93946, 111287, 43578, 93926, 69661, 34321, 260660, 79025, 136235, 124489,
    94152, 61600, 79068, 331587, 115457, 1770, 11903, 220101, 68273, 43739, 107980, 44613, 272007,
    320572, 68495, 95487, 61699, 266487, 292453, 279561, 115383, 103377, 71045, 104223, 115889,
    115672, 247868, 69419, 299445, 29668, 233650, 195413, 36576, 42638, 79150, 94693, 70668,
    80548, 44047, 196109, 124921, 112562, 199781, 320049, 266685, 195265, 294162, 95722, 211761,
    13686, 299363, 101155, 178098, 261579, 255705, 162050, 95817, 167006, 169930, 44247, 15152,
    211967, 309022, 73489, 159326, 164621, 262092, 273425, 5507, 243936, 170977, 132219, 153385,
    85139, 252912, 186041, 220859, 375315, 190700, 260225, 402748, 258652, 192013, 119838, 155201,
    380744, 246017, 188986]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [0, 26675, 93946, 298896, 111287, 205411, 34321, 43578, 260660, 63144, 27216, 124489, 52577,
    64558, 11903, 94063, 42639, 27439, 11181, 108791, 272007, 10999, 233650, 205389, 79317,
    107794, 61699, 112566, 260896, 187500, 299445, 29668, 400352, 268026, 64521, 43739, 79289,
    311034, 68471, 53879, 150857, 1770, 95143, 140105, 124921, 95414, 28692, 284663, 103377,
    104223, 299090, 299333, 54367, 255703, 127801, 162050, 94693, 70668, 123173, 158001, 11501,
    150989, 199701, 112047, 243318, 236745, 68421, 69419, 36230, 123326, 208883, 167006, 149270,
    309155, 85139, 171044, 67316, 248058, 85547, 163650, 123505, 375864, 417470, 379550, 196981,
    319802, 194915, 417472, 417489, 410534, 392880]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [0, 9983, 93946, 34321, 26701, 93978, 101, 78774, 26675, 43578, 34369, 69641, 45195, 242100,
    78789, 124466, 233544, 100771, 260660, 293735, 301598, 284600, 48472, 94385, 109178, 107773,
    42639, 27216, 115405, 310423, 298993, 27146, 286000, 260739, 160761, 312796, 78971, 79052,
    268026, 107100, 66881, 103024, 129705, 52577, 199344, 94091, 27439, 79827, 114894, 314930,
    94785, 334900, 94063, 44613, 34563, 260784, 293924, 11777, 222483, 104223, 64521, 293797, 681,
    11903, 79289, 281591, 107794, 235454, 39488, 70990, 187500, 34550, 293632, 43739, 303054,
    53879, 150857, 150989, 1658, 208701, 37895, 163058, 235409, 108791, 226452, 272387, 1381,
    1770, 268153, 103213, 45813, 311422, 259182, 311034, 205487, 64558, 11501, 280366, 260896,
    43961, 26712, 287213, 109251, 79317, 10999, 53951, 272032, 64171, 35418, 158396, 150616,
    299123, 12073, 54367, 299445, 300428, 400352, 272629, 139852, 103172, 750, 70579, 68471,
    123173, 158001, 35919, 69447, 11691, 38967, 158037, 112533, 269905, 198634, 205854, 35272,
    112047, 220401, 193563, 211836, 199917, 107924, 70668, 128636, 115788, 95497, 193493, 1305,
    163834, 158090, 151065, 142178, 54064, 140105, 286836, 124921, 108377, 28692, 158289, 284663,
    80449, 208252, 1457, 129915, 180504, 270782, 200900, 69419, 14846, 12916, 282509, 209153,
    175883, 2242, 151210, 65304, 243749, 195309, 229884, 143847, 137147, 83571, 132003, 149236,
    212591, 98082, 334337, 55296, 381376, 67316, 30517, 56245, 254343, 80629, 28375, 196112,
    28250, 64882, 112566, 281637, 38981, 80204, 105293, 243318, 143002, 81653, 206240, 148740,
    195285, 12761, 71532, 72802, 49742, 123326, 127757, 344055, 62227, 127801, 359704, 176959,
    29700, 71903, 14081, 101839, 54472, 365491, 299506, 393636, 170293, 277996, 211967, 74398,
    402657, 243864, 83385, 16681, 74417, 131943, 217879, 73585, 365410, 65197, 153295, 140432,
    179520, 117053, 152530, 167509, 344146, 82678, 149270, 273480, 162288, 250700, 131134, 309137,
    335656, 309155, 304539, 304604, 3492, 320710, 152812, 53174, 190270, 171044, 212679, 380280,
    124998, 178394, 294673, 334352, 237203, 209696, 322800, 248058, 162374, 386178, 72729, 85547,
    5132, 16332, 355350, 322821, 354836, 244411, 85973, 408056, 305138, 273881, 144752, 291404,
    400404, 177536, 171574, 262646, 288511, 18620, 18653, 133296, 398717, 375864, 274188, 372623,
    56945, 19227, 177588, 262947, 133549, 417418, 178022, 379550, 251728, 355910, 253284, 411393,
    37024, 323829, 21137, 417438, 338662, 172901, 404411, 296709, 22086, 398934, 207515, 347915,
    231680, 214967, 8127, 347355, 399146, 349472, 342255, 121129, 385272, 195069, 187570, 33567,
    90841, 246282, 225341, 321151, 397773, 392880, 378773, 216242, 384245, 366486, 417513]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69608, 37541, 93926, 100642, 150266, 78841, 69628, 127362, 93993, 205411, 193336, 44724, 43599,
    376019, 285988, 63110, 103102, 100703, 46036, 205389, 95487, 198418, 70011, 311052, 250100,
    188222, 129928, 5436, 73887, 108346, 124448, 27377, 37818, 28057, 101544, 196111, 53800,
    70598, 66998, 199781, 187050, 311570, 142858, 37941, 102077, 85721, 211041, 4949, 362572,
    213188, 263723, 398911, 340507, 165453]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9950]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [100642, 298896, 78841, 150266, 205411, 44724, 93993, 205389, 260703, 147119, 129928, 79181,
    70118, 95143, 266597, 233650, 198418, 26877, 272007, 301791, 109524, 94131, 46036, 311052,
    40539, 70598, 115720, 5436, 85139, 79150, 260768, 28057, 35256, 80607, 266707, 36230, 37941,
    208883, 68434, 294312, 405414, 243917, 4385, 85721, 316570, 229792, 322832, 74016, 262251,
    295082, 413088, 398911, 154662, 177760, 194915, 417489, 165425, 77149, 9774, 60687]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [49211, 37541, 26920, 49229, 69628, 44724, 79099, 198418, 26877, 42845, 177932, 70118, 158133,
    266597, 49321, 301763, 95403, 311570, 371548, 5438, 73887, 85139, 272224, 243488, 79150,
    70208, 37818, 104294, 142816, 28057, 34882, 28257, 357358, 179327, 253912, 95728, 208883,
    95759, 217783, 239890, 218034, 125930, 212561, 4949, 322832, 229097, 262251, 17630, 291732,
    352573, 417530, 254160, 154662, 376591, 264114, 76331, 194915, 382282, 405147, 197199, 257663,
    9774, 307769, 404622]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [0, 9983, 298896, 93946, 111287, 100642, 34321, 26701, 93978, 78774, 43582, 157735, 34369,
    150266, 48476, 260660, 100771, 115405, 205411, 42638, 124489, 198418, 205389, 312796, 26712,
    93993, 298997, 79068, 26837, 132, 69883, 79150, 104308, 299090, 272007, 335505, 286000, 34567,
    43739, 311422, 222483, 346675, 79720, 39041, 334902, 44613, 259182, 303826, 94693, 11691,
    109194, 27493, 272387, 79533, 101606, 104223, 247978, 101109, 79317, 61699, 69447, 53879,
    11903, 35919, 103213, 199701, 114851, 1770, 124921, 66998, 28574, 1227, 43961, 103172, 70668,
    40539, 35256, 64917, 129915, 280366, 82198, 107924, 96485, 70579, 115788, 38967, 150884,
    103377, 1457, 266487, 294312, 299445, 29668, 62227, 199917, 162050, 95817, 208918, 199721,
    44047, 158396, 196109, 70844, 123209, 95145, 28250, 150905, 158405, 284663, 208252, 247868,
    36230, 124654, 29594, 331616, 82899, 217783, 233650, 195309, 126273, 70796, 95122, 196083,
    112566, 281637, 80449, 205854, 1697, 12082, 81653, 255687, 299333, 198296, 198511, 389748,
    185776, 270799, 68434, 229483, 14081, 180869, 72326, 393636, 190037, 65197, 84788, 153295,
    14451, 30064, 143423, 14536, 167531, 309137, 335660, 109029, 153385, 85139, 240507, 84016,
    380292, 85547, 284790, 356709, 28057, 1102, 28375, 101599, 142178, 54064, 95403, 38981,
    269944, 180504, 217751, 208215, 96225, 236745, 81754, 69419, 179327, 101155, 12849, 37941,
    169612, 125252, 161859, 197270, 208883, 255705, 359704, 46442, 29906, 123389, 131751, 167442,
    74398, 127333, 223381, 131943, 50855, 84733, 311154, 159326, 4297, 83567, 262092, 272920,
    402438, 105597, 73761, 150103, 167509, 194250, 152563, 344146, 280518, 189886, 169294, 132219,
    36658, 229792, 320112, 348696, 187816, 131234, 186041, 206798, 137578, 325819, 256017, 200731,
    56232, 153052, 117948, 163650, 340538, 127680, 244411, 311214, 408467, 357246, 149502, 133296,
    390528, 368383, 322999, 400686, 413788, 86785, 394466, 258652, 376293, 379550, 21137, 231249,
    358428, 385517, 191974, 192013, 172907, 119786, 172965, 224884, 165219, 203283, 417538,
    211308, 178542, 316788, 367853, 184172, 238293, 411583, 194915, 360903, 203404, 417562,
    345401, 168774, 339986, 417569, 188986, 379735, 417596, 59848, 396214, 361796, 9276, 203748,
    111034, 321901, 293620, 384173, 376906, 397773, 410534, 232413, 99874, 232424, 384998, 412338,
    9774, 384245, 366486]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [195206, 69641, 78789, 69661, 37557, 127362, 27117, 124466, 242100, 45779, 78841, 293735,
    193336, 61600, 114894, 107773, 199432, 260784, 136235, 34550, 94152, 260739, 160761, 44552,
    331587, 39488, 360393, 94131, 107100, 365061, 39334, 78971, 68273, 311052, 95021, 94385,
    94091, 115383, 303054, 235440, 288047, 53800, 43933, 95270, 49953, 360461, 29700, 13124,
    340025, 293632, 139311, 188222, 64171, 299074, 12073, 320049, 266670, 112048, 209153, 222051,
    83168, 405414, 5436, 56155, 272032, 101544, 158090, 70598, 28257, 266685, 143002, 294162,
    127731, 13686, 299363, 193563, 13894, 71785, 178098, 340048, 198565, 14046, 169930, 101839,
    127834, 102077, 309022, 195413, 40928, 73846, 36576, 194280, 131146, 218116, 55296, 252912,
    124998, 223449, 56183, 201419, 201431, 244184, 181224, 355350, 273881, 417606, 19227, 106140,
    177588, 119594, 414245, 398911, 398934, 416927, 275699, 75695, 214855, 214976, 380744, 129051,
    371727, 343558, 177760, 238197, 76526, 417622, 314197, 310019, 33567, 193018, 178748]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69641, 78789, 63144, 284600, 242100, 124466, 78841, 45779, 147119, 107773, 103024, 114894,
    27146, 94063, 94385, 34550, 70118, 115459, 360393, 53396, 293735, 27216, 260784, 10999, 11501,
    301791, 39334, 94131, 260739, 160761, 64558, 52577, 311052, 303054, 235454, 750, 39488,
    109524, 78971, 94091, 293632, 139311, 292415, 311034, 301763, 286836, 70990, 150616, 74280,
    150629, 260896, 108791, 343383, 29700, 13124, 400352, 268026, 112110, 281591, 53951, 64171,
    12073, 293924, 80204, 346242, 54367, 211836, 55659, 71344, 300428, 83168, 405414, 5436,
    334337, 67316, 205487, 272032, 158001, 195356, 151065, 80607, 108377, 28692, 158289, 38121,
    112047, 405459, 54106, 270782, 71532, 193563, 299386, 223578, 209153, 175883, 127801, 65304,
    101839, 272629, 127834, 229884, 137147, 277996, 111923, 17972, 40928, 73585, 243917, 72518,
    132003, 105643, 149270, 55296, 132430, 381376, 171044, 124998, 294673, 237203, 322800, 56183,
    201431, 16145, 262251, 105246, 38560, 355350, 354836, 305138, 273881, 56945, 413088, 145623,
    398911, 296709, 398934, 154741, 347359, 319802, 177760, 399146, 417639, 59757, 199329, 121129,
    310019, 33567, 90841, 193018, 197199, 392880, 378773]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49211, 195206, 48814, 78785, 45184, 78841, 93956, 103097, 79078, 34695, 360393, 64653, 107100,
    260738, 160761, 79127, 34838, 217594, 115383, 208646, 169419, 70118, 39488, 64558, 12300,
    11716, 340025, 61600, 79051, 300367, 95270, 74280, 109382, 166229, 112047, 343383, 29700, 512,
    150734, 28365, 310434, 95021, 266597, 346242, 2243, 335682, 128490, 136942, 35213, 288047,
    70982, 12075, 112048, 200108, 108388, 13894, 178098, 340048, 95803, 71937, 405414, 85652,
    279367, 309022, 195413, 17972, 73585, 302649, 84742, 108060, 137448, 82714, 123776, 334596,
    252912, 228290, 239904, 67316, 262251, 200659, 144520, 244184, 181224, 323826, 199030, 414245,
    346372, 154741, 275699, 214855, 364071, 385715, 177760, 238197, 399144, 76577, 328627, 210286,
    417651, 318585, 366250, 417000, 199329, 314197, 234493, 106612, 405178, 417673, 307594]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [69641, 107036, 34695, 199402, 242100, 45779, 26877, 27146, 114894, 103097, 128490, 53396,
    379745, 70118, 27216, 512, 311052, 308875, 34838, 312133, 64558, 260703, 169419, 79127, 95270,
    166229, 52577, 236388, 303054, 115720, 217594, 13124, 79051, 139311, 311034, 750, 301763,
    53951, 12300, 74280, 150629, 266597, 301791, 112047, 11716, 108791, 400352, 268026, 112110,
    150734, 300367, 80607, 101629, 293924, 346242, 127801, 201106, 65296, 98056, 334337, 355350,
    64773, 28474, 294003, 35854, 158001, 195356, 151065, 70990, 28257, 111864, 247808, 195265,
    405459, 38161, 30785, 243618, 228326, 40650, 200108, 193563, 299386, 253912, 223222, 95759,
    193584, 340048, 175883, 151627, 341116, 73328, 341135, 309022, 293279, 111923, 17972, 329657,
    73585, 73623, 72518, 67207, 190163, 65557, 73846, 108060, 83630, 84990, 170977, 82714, 153350,
    132430, 15894, 381377, 47072, 124998, 294673, 337888, 239904, 201431, 67316, 262251, 105246,
    282710, 354836, 408626, 417687, 305138, 273881, 188599, 417701, 106140, 413088, 392751,
    368444, 145623, 87076, 19618, 414245, 346372, 417725, 275699, 287727, 319802, 355185, 399144,
    276090, 417639, 23491, 366250, 59757, 405147, 417622, 199329, 121129, 310019, 90841, 379283,
    405178, 299777, 197199, 385818, 348054, 77149, 378773, 178748, 121730]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [0, 298896, 93946, 111287, 34321, 93978, 78774, 43578, 34377, 69641, 26920, 78789, 260660,
    242100, 205411, 301598, 109170, 199402, 48476, 198418, 63144, 160761, 45779, 512, 129705,
    298997, 27216, 42639, 132, 27146, 79181, 52577, 205389, 260703, 26877, 79150, 69883, 268026,
    103024, 79396, 53396, 112110, 43640, 272007, 199192, 61694, 70118, 334902, 43739, 311034,
    79317, 222481, 293924, 280965, 303054, 115459, 115788, 95403, 104223, 80143, 109339, 103205,
    166229, 348593, 44613, 199701, 150489, 34426, 26712, 236388, 64558, 150726, 101606, 43769,
    70360, 11903, 26837, 139311, 205487, 750, 53879, 1672, 199597, 301791, 112023, 108791, 94693,
    53951, 158090, 115720, 247808, 112047, 177932, 301763, 312133, 158001, 38967, 124603, 49948,
    74280, 266597, 64773, 70668, 34882, 124921, 112566, 70990, 129915, 13793, 82198, 13124,
    243749, 35418, 79720, 95497, 35235, 163834, 1770, 95143, 80607, 150629, 405459, 198511, 29594,
    169612, 14846, 377883, 299445, 209153, 127801, 199917, 55659, 162050, 176959, 288182, 400352,
    208918, 96485, 250354, 383523, 28057, 193493, 195356, 151065, 112533, 107954, 64882, 95387,
    281637, 28257, 101629, 103377, 280366, 220401, 255687, 266717, 36230, 101155, 193563, 327190,
    223566, 211807, 253912, 176865, 346252, 208883, 211836, 187433, 95803, 62227, 65304, 233650,
    46442, 137147, 74398, 111637, 236685, 111923, 5438, 72518, 218034, 73846, 85740, 344146,
    209264, 284901, 316570, 335660, 334337, 344267, 229792, 320710, 85139, 153473, 397865, 248058,
    162374, 85547, 355350, 123505, 254343, 46125, 28375, 142178, 140105, 108377, 28692, 269905,
    284663, 38983, 208177, 105293, 14714, 348781, 54106, 96225, 247868, 357485, 169856, 81754,
    12742, 12761, 69419, 97467, 200108, 379422, 111365, 179327, 294190, 299386, 161859, 95759,
    54367, 282509, 255703, 299437, 236532, 54472, 127834, 365491, 229884, 284754, 84481, 299506,
    151627, 277996, 270021, 15152, 167450, 83335, 131902, 125898, 189811, 127333, 74432, 50805,
    374595, 84733, 17972, 166297, 311154, 4297, 73585, 16806, 65197, 153295, 402438, 132003,
    200457, 143423, 31455, 167509, 152573, 113329, 280518, 5576, 84990, 250516, 131101, 131134,
    132176, 83767, 256096, 348696, 85158, 15838, 212409, 343443, 132430, 83939, 171044, 124998,
    294673, 84024, 136910, 237203, 206798, 322800, 201431, 137578, 56215, 67316, 304993, 30517,
    262251, 158353, 386178, 105246, 200731, 72729, 128972, 163650, 354836, 340536, 127680, 295106,
    295162, 198782, 305138, 273881, 392697, 18376, 86083, 408467, 144752, 149502, 352281, 417730,
    322999, 320835, 56945, 394466, 417701, 413088, 141238, 392751, 41499, 368444, 171796, 145623,
    413509, 412082, 338407, 214311, 88043, 172399, 164908, 311356, 99028, 338533, 191884, 379550,
    372018, 251728, 231191, 323829, 346372, 296709, 369877, 165219, 371211, 214887, 408345, 22475,
    173321, 329786, 22718, 352966, 347359, 319802, 399146, 264484, 402907, 194915, 417639, 23491,
    342255, 396399, 405147, 289488, 220300, 59848, 199329, 121129, 361796, 310019, 195072, 33567,
    90841, 417751, 405178, 203929, 342364, 339410, 293620, 197199, 385818, 307617, 232413, 392880,
    77149, 257663, 9774, 307769, 232555, 60687, 121730, 259549, 373291, 44540, 385014, 366486,
    417513]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [26701, 9983, 26675, 100642, 45195, 157735, 150266, 100771, 312796, 93993, 284600, 104308,
    107773, 115405, 64521, 260739, 187500, 78971, 42845, 260784, 272387, 235454, 208701, 94091,
    259182, 107794, 70579, 68471, 150989, 235409, 293632, 79289, 281591, 39488, 10999, 64171,
    150857, 114894, 94385, 109194, 311422, 103172, 28574, 260896, 43961, 217594, 314930, 294312,
    107924, 83168, 272032, 35919, 11691, 44047, 158396, 54064, 11501, 150905, 1658, 80449, 1457,
    12073, 80204, 270782, 228326, 124654, 37941, 268275, 331616, 68434, 217783, 315717, 359704,
    195309, 29906, 190037, 170293, 97731, 131943, 83571, 117053, 82678, 309137, 304604, 53174,
    55296, 187816, 16145, 5132, 244411, 36930, 235804, 21137, 172907, 398934, 347915, 264114,
    76658, 393962, 360903, 396214, 321901, 99874, 386241]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [49211, 69620, 37541, 26675, 293768, 45195, 100771, 101, 49229, 42845, 63078, 108347, 107773,
    79099, 312796, 187500, 308875, 226452, 272387, 150989, 235409, 903, 78971, 129691, 49321,
    243488, 39488, 208701, 37810, 107794, 150857, 1658, 114894, 314930, 115405, 286000, 293632,
    235454, 64171, 158037, 311570, 43961, 327122, 180464, 357358, 70208, 10999, 70579, 123173,
    35854, 35919, 199246, 158133, 1457, 260896, 80204, 1962, 68434, 198555, 107924, 218227,
    170301, 217857, 83571, 365410, 212561, 149236, 212591, 55296, 132675, 212704, 214368, 88402,
    411421, 172901, 154662, 369925, 225251, 404622, 42069]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9983, 100642, 63078, 205407, 157735, 150266, 100771, 267998, 108347, 128490, 115405, 272224,
    104308, 93993, 285988, 308875, 272387, 1227, 103097, 42845, 34838, 79127, 103172, 79533,
    70579, 150884, 109421, 217594, 114894, 35854, 11691, 112331, 11188, 95704, 80676, 107036,
    379745, 64171, 268212, 266487, 170644, 38161, 331616, 217783, 359704, 107924, 56436, 131242,
    109194, 28574, 43961, 49412, 11716, 269944, 228326, 116143, 357358, 12794, 268275, 68434,
    50055, 195309, 329661, 73623, 83567, 262092, 83571, 252872, 65557, 83630, 98056, 304604,
    153385, 187816, 337888, 117872, 132675, 16145, 85422, 325819, 103848, 356709, 244411, 408626,
    335154, 417763, 262916, 106140, 36930, 417780, 235804, 87076, 32263, 337745, 360903, 329874,
    23374, 76935, 396214, 321901, 384173, 99874, 417802, 386241]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [49211, 26675, 45195, 205407, 49229, 101, 63078, 267998, 108347, 42845, 79099, 27345, 308875,
    100759, 104053, 226452, 49321, 79127, 272387, 39488, 150989, 208701, 217594, 903, 268212,
    70328, 185729, 37577, 37810, 150464, 27459, 272288, 45228, 158037, 49412, 114894, 314930,
    180464, 357358, 12794, 325201, 331616, 2831, 107920, 38915, 35854, 199246, 286836, 260896,
    1962, 2565, 160817, 268275, 167056, 17877, 130715, 226679, 365410, 140836, 212561, 65557,
    83630, 56436, 304604, 315111, 131242, 132674, 85393, 85422, 325819, 103848, 17631, 212704,
    271435, 364516, 253219, 88402, 411421, 253321, 347065, 338821, 225251, 324307, 337745, 411583,
    23374, 9004, 76935, 384851, 203802, 264958, 358879]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [0, 195206, 160687, 26641, 48814, 93956, 43582, 37557, 220092, 180164, 233544, 208481, 103097,
    161798, 45184, 53410, 310416, 37629, 42559, 530, 64653, 208665, 38915, 26996, 10400, 93993,
    27320, 111323, 109194, 193359, 150292, 260738, 69899, 66886, 63139, 61600, 79051, 34584,
    79068, 199415, 108279, 61675, 10318, 79127, 10459, 293643, 199192, 340025, 26886, 42929,
    63965, 10431, 53615, 311052, 369529, 69003, 79370, 210873, 302465, 53551, 94495, 291003,
    180229, 104200, 292415, 28459, 211468, 180222, 34838, 178754, 64558, 37735, 157993, 287352,
    112023, 109384, 250115, 27547, 210923, 11350, 208712, 222241, 158001, 115817, 125651, 112256,
    10968, 103205, 166229, 11940, 160874, 196138, 199358, 109397, 348593, 293995, 28365, 66989,
    45989, 80564, 140027, 95145, 104223, 140032, 101024, 360393, 49891, 123245, 37978, 111864,
    109413, 79892, 61747, 49868, 310434, 28375, 70990, 205690, 61635, 101544, 300367, 49911,
    158126, 63298, 12059, 112383, 64773, 254336, 112301, 95021, 136942, 112542, 272168, 368552,
    195358, 151065, 108814, 35990, 150734, 233640, 35952, 10941, 291512, 150905, 266858, 1285,
    96104, 254684, 2464, 188132, 128721, 12627, 217652, 322527, 210966, 147455, 50001, 304204,
    35328, 377322, 116224, 151282, 126067, 108834, 54155, 40000, 115019, 343391, 290140, 343396,
    4060, 28210, 317748, 382687, 130309, 196478, 54759, 294146, 54180, 38203, 39909, 143054,
    127731, 211074, 151246, 372482, 354403, 116172, 294420, 67347, 223165, 280896, 13667, 300323,
    50445, 123589, 280438, 97547, 325037, 253621, 68653, 178098, 82915, 236510, 340048, 82110,
    176955, 62278, 201671, 194077, 340880, 54476, 2386, 109626, 104646, 112626, 196505, 178772,
    259729, 179327, 67123, 201602, 197612, 95568, 331616, 163597, 240419, 82166, 54427, 82231,
    164119, 71937, 222197, 273321, 96682, 53034, 111389, 83073, 73307, 162155, 186707, 282528,
    212247, 278080, 142349, 85652, 262009, 31261, 212730, 72427, 65114, 288193, 304478, 96907,
    72490, 152444, 196206, 250455, 294596, 186007, 343437, 365428, 180663, 286271, 159366, 181462,
    73776, 339888, 312207, 16999, 196216, 294837, 367303, 46987, 144103, 317461, 85009, 252905,
    3433, 36630, 375457, 151945, 108463, 179601, 320705, 315042, 66861, 55288, 178367, 305042,
    123776, 310901, 228290, 132481, 190534, 244141, 30379, 139548, 149972, 51181, 248022, 74014,
    105809, 244184, 123465, 363968, 35792, 131494, 335682, 282474, 50395, 240527, 181242, 54284,
    158508, 177961, 268257, 402517, 62261, 95881, 81432, 43125, 14997, 131618, 170758, 168576,
    189358, 294760, 152248, 123708, 116858, 180849, 131663, 130625, 261966, 312971, 73328, 394215,
    170011, 170820, 406970, 97849, 160985, 116485, 279367, 167469, 402657, 195413, 15192, 126154,
    125892, 83393, 198691, 74432, 84656, 236692, 300128, 55011, 16740, 73623, 218305, 205989,
    107216, 310472, 14451, 402438, 16902, 4394, 137327, 377894, 233918, 337622, 67283, 72643,
    151837, 113316, 168625, 206664, 209264, 82676, 178345, 288354, 161990, 286854, 140895, 152596,
    143511, 50213, 143524, 344252, 82714, 67560, 153350, 304544, 170526, 15696, 85118, 405072,
    51116, 241016, 83920, 132556, 144377, 261838, 226535, 337888, 179624, 41258, 196670, 236993,
    171251, 158358, 17650, 295004, 200672, 85504, 97192, 117948, 44357, 356711, 267228, 136463,
    189579, 217833, 273356, 14404, 167450, 211967, 309008, 301910, 67207, 152513, 30030, 36576,
    113329, 186016, 167531, 193787, 164325, 237163, 144195, 201366, 15660, 362137, 162343, 31585,
    138820, 181142, 131229, 252912]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [171099, 30384, 223466, 98372, 5069, 68784, 201548, 357501, 181775, 85879, 18237, 316206, 85994,
    400669, 212947, 262510, 190740, 290317, 18442, 417810, 331096, 291388, 383066, 123977, 319590,
    137827, 391631, 248666, 171576, 352171, 392621, 56729, 223818, 56778, 18769, 230302, 372591,
    404131, 18886, 237475, 133293, 270445, 372606, 262781, 399650, 221252, 249013, 106028, 409672,
    417829, 18979, 368369, 293119, 400672, 242948, 416816, 317921, 213385, 417059, 256313, 267292,
    387603, 335935, 392751, 108537, 114054, 19403, 369731, 381355, 374744, 362708, 350951, 333849,
    394543, 333882, 344754, 305751, 330449, 213767, 407999, 312364, 209984, 332125, 87497, 237813,
    182642, 146085, 333916, 256561, 263414, 62647, 44408, 20378, 214037, 253109, 148873, 172058,
    358180, 224280, 296191, 352523, 417854, 417867, 371287, 381926, 323449, 182856, 219140, 32662,
    371175, 393037, 400699, 191586, 281126, 227252, 44944, 404304, 417099, 253162, 198404, 396974,
    88088, 306196, 102615, 214327, 110664, 362885, 75176, 409893, 358366, 331399, 301030, 417876,
    315868, 417893, 414205, 381977, 245352, 412856, 187888, 179251, 381371, 256790, 251754,
    119545, 417919, 323826, 88442, 253306, 332466, 417929, 21205, 58258, 251785, 231292, 176339,
    410855, 183320, 347889, 154372, 154390, 367714, 378468, 386430, 259440, 21520, 21544, 364664,
    334731, 380624, 327995, 270516, 414808, 88859, 21872, 21915, 252146, 106363, 289156, 406822,
    348371, 338837, 89013, 361730, 260241, 264020, 417949, 119794, 326072, 306616, 271878, 380690,
    417252, 214731, 250003, 22204, 403337, 397040, 356158, 310998, 377939, 356740, 360725, 415735,
    33257, 198000, 214951, 258908, 332774, 99277, 33370, 8098, 354505, 22605, 361237, 237883,
    192508, 178556, 195775, 198287, 317314, 404493, 360823, 120509, 364819, 365003, 366130,
    237990, 297054, 89942, 173607, 412193, 416618, 90031, 184072, 373019, 375613, 416930, 328583,
    417962, 388587, 173755, 59399, 414419, 355185, 76577, 328627, 364866, 417975, 388642, 155581,
    337745, 349483, 348117, 340557, 8812, 210272, 198058, 380817, 353163, 404542, 417998, 334054,
    400856, 184288, 23491, 192851, 356315, 307214, 396399, 348011, 417000, 399193, 155981, 418009,
    346224, 234439, 102811, 351788, 163536, 333055, 260399, 23661, 370180, 392404, 174194, 291953,
    9276, 417472, 161134, 418025, 23772, 417489, 271925, 339353, 355101, 246252, 278670, 333124,
    324403, 51789, 225412, 204087, 393332, 121288, 418039, 320534, 47757, 60360, 418058, 349737,
    387556, 156470, 399934, 227938, 232413, 314292, 156502, 166713, 24212, 378779, 340351, 366473,
    386617, 248522, 91598, 385010, 184978, 417517, 340415]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [111275, 111287, 78785, 69661, 26701, 34321, 100829, 78841, 63132, 198418, 100650, 115395,
    169419, 34535, 79181, 286004, 26730, 94284, 123087, 94152, 78997, 776, 68312, 115422, 125522,
    235270, 160761, 272007, 27493, 220332, 114861, 100810, 103256, 109251, 360, 195251, 129796,
    43961, 158168, 44613, 79165, 70360, 266460, 272177, 243483, 42520, 34765, 39373, 109485,
    94787, 150657, 112036, 64796, 112549, 124938, 126939, 79381, 79720, 11056, 129889, 125210,
    217621, 266505, 104554, 94298, 45351, 169447, 43754, 114816, 53779, 282182, 53852, 66998,
    104101, 243618, 103497, 30701, 1255, 70796, 45293, 35213, 71090, 28250, 199750, 80606, 303697,
    28277, 1739, 114928, 300378, 250245, 64665, 294003, 70701, 150797, 158090, 290024, 35124,
    210959, 299074, 95421, 80449, 1697, 189553, 180402, 81048, 112974, 248906, 12771, 340041,
    80815, 361617, 128781, 303946, 111411, 180593, 12215, 72782, 44047, 30707, 28669, 28338,
    196109, 79950, 96143, 101606, 124921, 35256, 80446, 266558, 208177, 49975, 266487, 284682,
    351076, 107305, 127701, 112394, 81653, 116059, 316100, 269641, 81096, 123296, 81153, 124654,
    327162, 389748, 321990, 112685, 4112, 113156, 244322, 102175, 108418, 50906, 153276, 302649,
    159331, 55083, 236704, 74532, 288331, 236282, 233931, 331666, 98114, 85072, 266828, 131200,
    117103, 170533, 47094, 253552, 322807, 270830, 123453, 302678, 30450, 383033, 63511, 63252,
    249605, 95358, 288033, 61779, 199781, 220789, 189989, 62139, 304167, 170154, 12766, 321439,
    310461, 200108, 327143, 266723, 288098, 267959, 96361, 206462, 218210, 130544, 400926, 162106,
    44873, 46891, 72317, 105400, 167139, 236800, 389537, 341128, 262031, 149186, 304766, 42826,
    50720, 102109, 315074, 129353, 384832, 362071, 347848, 112483, 286699, 82618, 111923, 163207,
    4276, 117726, 144000, 74520, 41037, 278011, 369150, 166336, 248959, 281052, 151770, 304824,
    211000, 3274, 83630, 311647, 218059, 4720, 105704, 200553, 131110, 30229, 190423, 315116,
    29102, 117104, 319508, 401997, 152908, 209375, 31737, 112838, 142438, 97049, 252953, 137578,
    47144, 161626, 85432, 84164, 47172, 44343, 367118, 30615, 112882, 144573, 273700, 381599,
    250826, 171369, 392051, 300747, 113691, 409813, 381687, 86202, 56520, 390825, 352218, 171681,
    400158, 211205, 5951, 133296, 305344, 418064, 410903, 323048, 351165, 256343, 171766, 198919,
    6456, 357959, 418091, 6585, 269052, 367499, 6659, 138055, 357259, 330812, 213719, 274505,
    334688, 293126, 223918, 305712, 114194, 209937, 20116, 356933, 171931, 195594, 358104, 263363,
    408861, 372744, 379070, 57756, 182803, 57803, 325911, 191534, 416412, 372817, 416435, 88062,
    371664, 75091, 229181, 341715, 338416, 119434, 372861, 404378, 58131, 313653, 278323, 67763,
    32746, 332494, 365926, 165045, 345107, 263910, 315900, 7664, 207325, 315372, 402451, 416559,
    183572, 340491, 119719, 401406, 326942, 89037, 126668, 183604, 102684, 89129, 41821, 154741,
    395350, 412049, 323986, 395360, 275699, 109093, 231762]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [267827, 260642, 78774, 48210, 68217, 100634, 167, 124466, 93934, 119, 52549, 301749, 285626,
    159, 124489, 226451, 115383, 136235, 112232, 37668, 107874, 327108, 125134, 43783, 53449,
    27117, 27979, 34668, 175769, 34455, 79349, 12305, 101626, 129810, 254473, 169405, 66464,
    28511, 70927, 94609, 123209, 64951, 79999, 361586, 355287, 142218, 254913, 272729, 286955,
    317640, 189452, 35888, 12263, 12743, 13538, 299363, 223566, 320653, 125252, 268612, 278122,
    320173, 65147, 65197, 5528, 181493, 255852, 262154, 98302, 410813, 383053, 118271, 322037,
    237466, 357924, 410832, 295684, 295890, 57838, 255177, 402149, 183239, 154425, 7919]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [260642, 78774, 93934, 100634, 127362, 124466, 157735, 159, 301749, 112232, 285626, 69883,
    124489, 115383, 37668, 136235, 38852, 327108, 376019, 48252, 311422, 10877, 12305, 27979,
    39026, 43619, 79349, 175769, 254494, 169575, 361586, 34455, 123209, 291325, 27455, 254473,
    142218, 169405, 390, 34567, 28511, 70927, 261030, 140323, 63619, 49398, 254913, 299363,
    343695, 83567, 153295, 351014, 5171, 64951, 188400, 198511, 292188, 223566, 320653, 72920,
    125252, 113111, 143836, 278123, 304430, 320173, 84878, 132219, 262154, 299576, 334596, 98303,
    46657, 206137, 16079, 18127, 379790, 118271, 118447, 237466, 315304, 188739, 57569, 416385,
    327790, 352497, 368673, 57984, 7092, 416481, 402149, 259836, 418111, 89054, 192213, 119838,
    406093, 22352]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [260642, 110, 48210, 93934, 167, 260259, 100634, 124466, 108712, 52549, 119, 226451, 115383,
    272376, 303751, 357211, 376019, 34668, 37668, 107874, 10877, 27979, 34557, 125134, 390, 79349,
    35892, 53529, 254494, 12300, 124514, 142216, 34455, 34598, 189452, 175769, 66464, 54051,
    49887, 266577, 69447, 188394, 129810, 63619, 266685, 116143, 317640, 262376, 315569, 5278,
    43860, 44747, 52873, 267673, 105263, 12263, 198511, 272568, 12743, 104853, 278122, 65147,
    65464, 4800, 262154, 56120, 46627, 312233, 124791, 30597, 49855, 30660, 137761, 379788, 41451,
    133257, 408717, 357924, 213328, 213466, 218834, 32271, 393852, 295890, 375660, 57569, 285083,
    327790, 57838, 7092, 255177, 402149, 183239, 259836, 390035, 418111, 313844, 154681, 22305,
    22352, 317193, 379181]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [260642, 110, 161376, 157735, 94435, 124489, 303751, 107788, 169575, 104308, 222509, 311422,
    70043, 357211, 361586, 327108, 10877, 235121, 104403, 79099, 79317, 187415, 125582, 35888,
    266591, 35434, 291325, 254473, 169395, 26932, 390, 43860, 189250, 53456, 293950, 12300,
    124514, 63619, 331612, 116194, 28608, 54293, 34567, 53529, 28511, 150810, 64864, 1405, 95122,
    163799, 123209, 95403, 49412, 142216, 272717, 12743, 299363, 320653, 17991, 153295, 299576,
    40410, 104722, 54051, 49887, 104537, 188394, 12263, 109676, 180429, 272568, 247118, 62207,
    104853, 125252, 113111, 143828, 278122, 343695, 304430, 197639, 65147, 152481, 73585, 84742,
    137413, 84878, 4800, 132219, 267148, 46627, 98303, 69429, 65773, 315569, 62075, 354669,
    405791, 379788, 319600, 357924, 213328, 274238, 213466, 218834, 202093, 315304, 32271, 295890,
    188739, 6738, 255177, 183239, 345025, 301074, 313844, 154681, 22352]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [49211, 111287, 100650, 34369, 78785, 34321, 26701, 48476, 42543, 260660, 150266, 205411,
    198418, 161376, 161232, 195247, 157735, 161297, 115395, 169419, 286004, 303751, 272007,
    142075, 115422, 123087, 169395, 160761, 346675, 298997, 220758, 42520, 94435, 360, 70360,
    361586, 11817, 44613, 272387, 158168, 125522, 103172, 112048, 285988, 303817, 79533, 169575,
    104403, 94762, 11903, 101109, 776, 79381, 10877, 39490, 28250, 222509, 42638, 158896, 94298,
    79720, 70796, 112549, 49398, 38303, 94693, 150884, 124921, 43754, 188394, 12300, 163799,
    12022, 340041, 1977, 71331, 96485, 293950, 70701, 11133, 1255, 1770, 210959, 101606, 72789,
    115913, 189553, 147430, 80815, 13588, 161844, 116194, 124654, 71595, 235532, 389748, 54293,
    320653, 117412, 313157, 222852, 199917, 2243, 116399, 14081, 4095, 178003, 49883, 40539,
    35213, 196109, 288047, 79950, 96143, 35256, 140323, 1697, 208177, 260888, 266487, 1227, 27962,
    37941, 348645, 233622, 206464, 185776, 404022, 35568, 255896, 65020, 280939, 44220, 195309,
    127333, 241300, 65197, 153295, 281052, 50953, 30064, 84878, 3274, 4720, 142407, 267134,
    109029, 61972, 177471, 137578, 270830, 18127, 30450, 104722, 85563, 150810, 44047, 142188,
    123209, 199781, 112644, 261134, 72806, 266919, 302512, 125252, 161859, 208883, 255705, 299445,
    162050, 359704, 97595, 142333, 72262, 162106, 44873, 256085, 123389, 228258, 228374, 343695,
    258465, 362055, 315074, 129353, 236831, 116501, 362071, 346050, 392795, 164621, 73585, 84742,
    369150, 248959, 270942, 179520, 137413, 126273, 167509, 44911, 233931, 167564, 164354, 387360,
    190443, 56436, 83763, 85072, 266818, 15723, 348696, 117103, 187816, 271658, 299576, 40410,
    105144, 401997, 170533, 212679, 123876, 61987, 113506, 262263, 84164, 144548, 132751, 44343,
    200700, 50363, 30660, 168675, 97207, 416412, 254135, 296452, 75109, 418117, 167789, 306266,
    214474, 379550, 154264, 67763, 21131, 358428, 183505, 332669, 340491, 119719, 401406, 192213,
    231562, 126668, 119838, 203070, 89129, 37149, 126708, 154741, 275699, 109093, 352904, 275801,
    339075, 155199, 418140, 194869, 215250, 225327, 120748, 359828, 399144, 360903, 168774,
    417651, 23424, 121009, 174003, 207541, 69556, 334108, 174149, 366326, 211336, 220979, 203748,
    106612, 376836, 187664, 387223, 333114, 179794, 232283, 246351, 99874, 394037, 411620, 24233,
    216158, 42037, 392422, 384245]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [111275, 69661, 63068, 78841, 9989, 243483, 390, 48515, 26730, 43961, 136235, 178036, 27725,
    109485, 327108, 27455, 300378, 115383, 103497, 70844, 123296, 299363, 205389, 94152, 30701,
    69447, 53852, 158090, 28277, 1739, 64951, 103612, 288098, 303946, 321990, 196166, 206462,
    55083, 311647, 218059, 30229, 65624, 303295, 334596, 62403, 351022, 16079, 249605, 88062,
    371664, 341715, 338416, 256664, 278323, 231249, 385588, 391777, 315372, 283585, 418111,
    416555, 183604, 406093, 395360]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [93978, 63068, 157751, 34494, 63132, 78774, 66782, 78841, 78999, 48515, 9989, 34695, 205389,
    39272, 270741, 208773, 222294, 79114, 157827, 208646, 217611, 288021, 26730, 69883, 150385,
    128490, 512, 178036, 188222, 64864, 43961, 312146, 69447, 27455, 294312, 201106, 103497,
    27939, 70844, 286835, 158405, 199701, 339874, 299363, 101155, 346242, 82899, 209106, 169733,
    29700, 34605, 35020, 28057, 125702, 66998, 103377, 1233, 310461, 111901, 36230, 368894,
    303946, 196166, 28938, 211692, 151351, 16483, 17972, 74520, 127120, 65624, 209335, 178160,
    303295, 334596, 17604, 131391, 132759, 181224, 389964, 412104, 406492, 231249, 58237, 389985,
    88678, 188879, 303023, 192590, 387319, 366250, 210361, 314197, 360106, 405178, 66073, 397773,
    91510, 9736, 165533, 307832]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [260642, 110, 63132, 35168, 129151, 192, 78997, 34636, 34765, 150279, 376, 79114, 79165, 390,
    26730, 37810, 288021, 109485, 178036, 281602, 259572, 161808, 243483, 235270, 512, 79099,
    53529, 188222, 100810, 26932, 107788, 45966, 112036, 300378, 30918, 94284, 277843, 103497,
    54051, 64864, 1114, 71090, 286835, 49412, 123296, 28608, 111411, 104853, 164033, 201106,
    111923, 163219, 30229, 128490, 34535, 11004, 64665, 30701, 35888, 53852, 61779, 109995, 80606,
    28277, 1738, 259382, 128781, 299363, 267959, 250245, 206462, 400382, 237068, 29663, 371378,
    14024, 261239, 236800, 312746, 74409, 65464, 4276, 108418, 17991, 144000, 166336, 211000,
    311647, 180751, 4800, 38054, 300663, 331666, 194301, 131200, 405270, 325756, 244127, 46627,
    209375, 31737, 253552, 322807, 69429, 294390, 367118, 138862, 338416, 412104, 255177, 278323,
    183237, 332494, 417171, 315900, 315372, 416559, 343521, 248455, 154681, 183604, 58889, 41821,
    126740, 395360, 22352, 303023, 404476, 155441, 297134, 238338, 203404, 360106, 99754, 47738,
    259693, 264987, 249237, 24203, 276821, 395475]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [110, 63068, 157751, 34494, 129151, 192, 269858, 66782, 78997, 205389, 34695, 37577, 376, 38864,
    208773, 208646, 27292, 150279, 299090, 79114, 390, 150433, 259572, 217611, 288021, 34663,
    79099, 26730, 37810, 103148, 150385, 178036, 512, 157856, 109485, 10751, 129915, 1237, 27455,
    81197, 243483, 128490, 26932, 11004, 54051, 64864, 1509, 267678, 49412, 211779, 196166,
    116299, 201106, 111923, 163219, 5269, 100861, 312156, 125702, 109995, 80607, 95421, 104621,
    64951, 185750, 312055, 123296, 111901, 36230, 300378, 299363, 400382, 371378, 294312, 2149,
    169733, 65318, 261239, 109801, 31167, 17991, 144000, 72559, 194250, 152547, 369353, 180751,
    46506, 38054, 3458, 56084, 319356, 178168, 304947, 205786, 253552, 132705, 67316, 69429,
    318176, 256664, 406492, 417171, 88678, 188865, 412174, 75917, 297134, 184200, 238338, 203404,
    342253, 366250, 356339, 59963, 207669, 99754, 99849, 259693, 77148, 404566, 9736, 180130]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54c0 : List Nat :=
  [110, 260642, 26701, 63132, 100650, 157735, 239538, 10119, 27163, 198418, 129151, 35168, 100829,
    132, 150266, 192, 69911, 42520, 243483, 161232, 128507, 310117, 79099, 286004, 115422, 303751,
    26730, 34535, 34636, 107788, 150279, 26932, 94284, 390, 128534, 68312, 142079, 123087, 512,
    94435, 235270, 45885, 266591, 78997, 112549, 355272, 43961, 11865, 68352, 35875, 129796,
    193411, 403190, 331612, 28294, 150405, 161808, 187415, 260817, 125582, 222481, 80606, 44647,
    357211, 291325, 150452, 189265, 94298, 266460, 379745, 10854, 53529, 10877, 281602, 45966,
    11056, 1697, 217621, 142763, 353840, 104403, 268057, 921, 166949, 11793, 126939, 189250,
    64796, 272177, 361612, 112036, 249503, 49887, 1580, 105263, 266505, 49412, 11908, 288021,
    299147, 79381, 109485, 70043, 665, 195989, 66464, 64665, 70901, 35892, 158369, 12300, 199750,
    1738, 12263, 95160, 49398, 199554, 161402, 293950, 54051, 142169, 45293, 63283, 95421, 63619,
    11004, 70753, 30701, 12215, 95122, 1114, 115882, 71090, 210959, 101606, 169592, 80446, 158937,
    303701, 208177, 28277, 12082, 114816, 35434, 36070, 12769, 46317, 28608, 54293, 371388, 50531,
    150319, 129534, 70701, 35826, 150802, 1405, 95629, 229071, 79950, 35256, 109995, 188394,
    80449, 266558, 150629, 1227, 53917, 81653, 64820, 116143, 206265, 321431, 259699, 116194,
    124654, 104853, 250245, 164033, 71331, 222852, 243609, 14059, 116399, 16864, 74532, 266828,
    253552, 322807, 85387, 302678, 277843, 30707, 28338, 288033, 95373, 61725, 150998, 299074,
    49975, 284682, 46129, 127701, 13450, 351024, 54094, 193955, 62139, 142216, 13588, 123296,
    300378, 128781, 186370, 343373, 400382, 39996, 12444, 164437, 14024, 338089, 81380, 242400,
    313069, 29711, 280939, 261239, 130544, 36422, 300637, 40145, 153108, 162106, 280474, 44873,
    164505, 194116, 302329, 167437, 236800, 405414, 151648, 16613, 341128, 304766, 102123, 255908,
    262376, 111923, 374596, 163219, 144000, 236704, 334473, 126018, 44911, 247215, 28631, 218065,
    300663, 331666, 194301, 40410, 46627, 401997, 63781, 126037, 273599, 137584, 30450, 104722,
    311682, 56501, 357854, 84198, 64864, 44047, 61779, 136613, 243694, 351076, 109676, 81035,
    180429, 189995, 2484, 247118, 310461, 200108, 259382, 43011, 288098, 12849, 267959, 112685,
    206462, 218210, 109686, 237068, 71844, 201134, 65318, 116822, 15041, 176099, 302351, 159235,
    278097, 45332, 312746, 327200, 262031, 196553, 404035, 127620, 300467, 73467, 65129, 299565,
    65147, 97943, 65464, 4276, 73707, 144024, 369150, 166336, 115111, 304824, 110185, 68727,
    197711, 170948, 311647, 4720, 181493, 4800, 38054, 67537, 190423, 83763, 117104, 319504,
    30325, 267148, 41229, 290047, 177471, 240777, 83939, 209375, 31737, 47094, 61987, 325252,
    4946, 31863, 123453, 109071, 161626, 69429, 270975, 117301, 294390, 84164, 181191, 131419,
    30549, 228070, 367118, 85570, 97235, 295134, 390378, 408634, 181900, 300747, 354669, 18306,
    348839, 392200, 389467, 405791, 396744, 390825, 322942, 362553, 352218, 410065, 418159,
    357924, 5951, 312302, 213328, 274238, 344440, 410080, 69286, 213466, 376277, 218834, 202093,
    244861, 6456, 357959, 417780, 317372, 367499, 145719, 315304, 32271, 398746, 295890, 398316,
    223918, 188737, 318038, 207065, 20116, 410132, 6738, 118893, 377599, 87766, 162461, 159695,
    20745, 172293, 74958, 418168, 368478, 389485, 416435, 346585, 88062, 251596, 338416, 7128,
    344938, 119434, 255177, 404378, 313649, 67763, 179153, 410161, 183237, 7391, 332494, 51362]
private theorem eq54c0 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 3, -4) (1, 1, 0)
  c54c0 = m54c0 := by decide +kernel
private noncomputable def c54c450 : List Nat :=
  [417171, 245463, 301074, 345107, 32934, 418177, 315900, 7664, 408963, 259844, 402451, 306459,
    395309, 416559, 313844, 183572, 343521, 119786, 126668, 154681, 89092, 183604, 322334, 41821,
    154741, 412049, 126740, 75667, 395360, 275707, 109093, 106414, 418195, 22352, 410263, 340236,
    22647, 283793, 382137, 326124, 155441, 347395, 351307, 90470, 238338, 293352, 203404, 168774,
    417661, 23424, 37223, 174064, 416676, 99754, 376836, 345585, 246351, 324477, 395445, 264987,
    24203, 399294, 265075, 395475]
private theorem eq54c450 : m54c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 3, -4) (1, 1,
  0) c54c450 = m54 := by decide +kernel
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 3, -4) (1, 1, 0)
  (c54c0 ++ c54c450) = m54 := (fastChain eq54c0 eq54c450)
private noncomputable def c55 : List Nat :=
  [111275, 111289, 78785, 52549, 167, 69661, 108712, 125134, 37668, 226451, 115395, 78841, 103256,
    115383, 279887, 282182, 70651, 129810, 100810, 34668, 69943, 42570, 160761, 43860, 1548,
    53779, 95403, 125210, 70360, 199432, 103105, 272007, 34598, 189452, 103497, 35124, 150447,
    150657, 69749, 776, 220332, 114861, 161495, 53852, 28669, 104554, 147157, 158168, 208795,
    266685, 272717, 151098, 74464, 159331, 55083, 85072, 100739, 45351, 27493, 70584, 35213,
    96143, 129889, 199781, 357753, 206387, 186363, 168484, 36459, 35699, 149186, 384833, 112483,
    286699, 108418, 17991, 300523, 357818, 62307, 3274, 162299, 262154, 315116, 117103, 280167,
    83847, 312233, 187543, 124791, 315569, 41451, 211205, 410903, 398297, 357259, 293126, 418222,
    195594, 358104, 408861, 57838, 315351, 259836, 165045, 315372, 390035, 89037, 326963, 372984]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [49211, 111275, 52549, 167, 78785, 161376, 112083, 34321, 78833, 169395, 115395, 776, 37810,
    103105, 100759, 272007, 160761, 53456, 294031, 53779, 53852, 123201, 158168, 103497, 70893,
    1345, 28669, 290024, 261051, 281637, 294214, 161859, 262310, 140630, 17920, 197639, 112483,
    286699, 108418, 153276, 17991, 233931, 241406, 85072, 117103, 299576, 282165, 345025, 89037,
    372984]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9941]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [9941]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [49211, 110, 260642, 78785, 260660, 42543, 129151, 108347, 198418, 35168, 208501, 150266,
    205411, 192, 161232, 157735, 34628, 195247, 243483, 79099, 169423, 512, 115422, 169395,
    150279, 303751, 128490, 376, 26932, 142075, 37577, 79114, 11716, 161808, 26730, 70328, 37810,
    644, 45974, 921, 166949, 11793, 220, 390, 94435, 100861, 107898, 70360, 11201, 101109, 109485,
    53529, 10877, 79533, 49398, 104403, 259572, 281602, 150433, 49412, 288021, 103172, 1345,
    104537, 196109, 123209, 169594, 80607, 188394, 1738, 54293, 293950, 28494, 54051, 70701,
    49883, 64796, 28084, 163799, 1770, 101070, 70509, 95629, 61725, 150629, 116194, 124654,
    300378, 28608, 104853, 371378, 29711, 35888, 12300, 1595, 286835, 101606, 109995, 68522,
    158937, 208177, 53917, 27962, 312055, 13588, 12828, 50055, 233690, 200235, 2243, 14024,
    242400, 267001, 4095, 261239, 11004, 195827, 150802, 64864, 124581, 290024, 61779, 123522,
    71028, 266919, 123296, 259382, 346252, 81294, 233622, 125252, 161859, 95759, 400382, 313157,
    71331, 50512, 127776, 209507, 338089, 65318, 14081, 40145, 195681, 217978, 162106, 194137,
    15228, 111923, 16864, 15412, 164291, 44911, 46506, 142407, 300663, 267134, 62438, 132705,
    294390, 237016, 84198, 70893, 261051, 1509, 96143, 150998, 299074, 54830, 267959, 186363,
    218210, 2079, 404022, 237068, 220162, 82081, 201106, 65020, 359704, 36422, 142325, 72258,
    113111, 405698, 194116, 320703, 117505, 131692, 167437, 143828, 105419, 228353, 278097, 84577,
    17920, 153192, 341128, 197639, 236831, 300467, 74409, 53097, 130790, 392795, 65464, 17991,
    163219, 72499, 117726, 236704, 144024, 153295, 117764, 270942, 15349, 140844, 15436, 31405,
    84878, 316935, 171170, 181042, 105691, 18023, 311647, 218059, 180751, 4800, 38054, 233931,
    194301, 322355, 309176, 162360, 405270, 30325, 271658, 85225, 299576, 40410, 105144, 244127,
    46627, 83847, 31737, 47094, 132595, 273585, 253552, 61987, 67316, 113506, 84116, 69429, 30450,
    171118, 104722, 311682, 48584, 181191, 30549, 367118, 107558, 208800, 63511, 322679, 5269,
    97235, 84319, 355716, 338313, 338327, 214204, 197286, 418168, 368478, 416412, 389485, 251596,
    338416, 318176, 256664, 161083, 306266, 404378, 409699, 172498, 313649, 199320, 51323, 179153,
    183237, 345025, 183274, 21237, 417171, 418225, 340491, 231562, 154681, 89092, 119862, 41821,
    119950, 395360, 120031, 412174, 106414, 260345, 22352, 234396, 328416, 339083, 418140, 377722,
    22759, 225327, 349418, 391892, 297134, 163517, 347454, 238338, 343246, 203404, 307129, 168774,
    417651, 418249, 343265, 163531, 366250, 368801, 238507, 322142, 59963, 174125, 220979, 297310,
    418260, 192994, 418273, 168805, 99754, 417673, 345585, 418295, 418308, 398522, 418328, 99849,
    259693, 264987, 249237, 24233, 180130, 232528, 384245, 395475]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [34369, 26701, 63132, 161376, 34321, 44613, 266591, 361586, 100650, 123087, 100759, 286004,
    42520, 128534, 78997, 222509, 45274, 112048, 161297, 285988, 160761, 63283, 291325, 189265,
    169575, 158168, 299147, 38303, 94298, 776, 79381, 45966, 331612, 320653, 195989, 1114, 288033,
    229071, 112549, 222852, 125522, 107788, 187415, 94693, 64665, 35875, 71090, 210959, 35256,
    147430, 164033, 35568, 12444, 180985, 241406, 34535, 27918, 11133, 294031, 72789, 199781,
    1697, 112036, 128781, 250245, 206462, 13885, 280939, 116399, 15041, 302351, 236800, 258465,
    362055, 286699, 300341, 262376, 4276, 65197, 369150, 166336, 181493, 131200, 117103, 190499,
    401997, 177471, 209375, 126037, 322807, 357854, 200700, 17720, 377591, 323536, 154264, 67763,
    332494, 315900, 395309, 183604, 154741, 412049, 126740, 109093, 404476, 283793, 326124,
    155441, 23424, 400539, 293367, 69556, 416676, 211336, 376836, 187664, 232283, 401623, 24203,
    411620]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [111287, 63068, 34377, 157751, 269858, 69620, 34321, 66782, 205407, 205389, 104053, 10478,
    27292, 361590, 299090, 34687, 157856, 38864, 42638, 94298, 298997, 272387, 217611, 34663,
    44613, 158956, 299147, 208646, 79381, 279277, 150884, 210959, 72789, 1777, 208773, 320653,
    38303, 16427, 160761, 28537, 267678, 147430, 169575, 180481, 35545, 185776, 187105, 180985,
    177471, 200700, 125522, 312156, 46080, 95324, 28057, 125702, 124603, 79950, 1672, 129915,
    185750, 229299, 310182, 13885, 71401, 258465, 300341, 131928, 159326, 72559, 137413, 194250,
    132205, 241406, 164354, 61978, 131200, 117103, 304947, 98279, 123830, 200623, 153560, 29238,
    17720, 119719, 227348, 418345, 356101, 264073, 154741, 188865, 69556, 269283, 211334, 203748,
    232283, 401623, 411620, 24432, 366486]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [9941]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [111287, 78769, 63074, 34377, 157751, 69329, 269858, 69620, 66782, 10211, 104053, 108738,
    205407, 205389, 361590, 10478, 34687, 199367, 42638, 299090, 38864, 70843, 312115, 45274,
    49266, 280965, 34663, 26877, 272387, 266591, 158956, 69776, 208646, 1777, 189265, 217643,
    299145, 16427, 94974, 279277, 1557, 28537, 158285, 49990, 158158, 169575, 180481, 185776,
    12444, 180985, 367358, 125522, 95324, 28057, 35875, 158369, 261037, 125702, 124603, 63283,
    61731, 80404, 1672, 129915, 64951, 185750, 169241, 35325, 252780, 310182, 35545, 185851, 3100,
    300341, 185999, 166336, 194250, 65624, 61978, 181702, 190499, 304947, 123830, 200623, 126037,
    73975, 153560, 270856, 183431, 418104, 326124, 418359, 76677, 240638, 269283, 411620, 333243]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [49211, 111287, 26614, 37505, 315674, 34369, 78785, 157751, 66782, 93956, 195239, 42543, 150266,
    38784, 205411, 260660, 198418, 103097, 123047, 270371, 94403, 38864, 157856, 66886, 79127,
    272007, 199192, 512, 205389, 79078, 107036, 251, 208646, 26837, 34695, 42675, 284, 169419,
    94260, 27292, 282297, 285988, 298997, 79114, 109194, 11716, 259572, 299090, 217643, 217611,
    34567, 11817, 10877, 34838, 11919, 288021, 48862, 79396, 186663, 308892, 115626, 217479,
    10821, 210890, 210930, 94435, 26730, 44636, 208773, 266613, 259153, 49412, 49134, 142084,
    52671, 66950, 79529, 68258, 70360, 112023, 70398, 104234, 375422, 94693, 279277, 260802,
    43876, 10706, 272387, 64558, 27455, 166229, 49398, 199701, 248813, 163834, 266597, 49883,
    158001, 64864, 35974, 53879, 70509, 158956, 1233, 64773, 70668, 196083, 103377, 125532,
    128490, 103172, 150726, 80537, 12300, 123209, 80607, 312156, 125702, 95143, 123522, 80629,
    27939, 95403, 72789, 115913, 101629, 64951, 233640, 61717, 104761, 28692, 267678, 205854,
    37978, 111864, 266487, 150802, 101212, 95021, 188394, 1672, 13046, 65318, 16427, 28057,
    150949, 44668, 53985, 96143, 281637, 150617, 208177, 129915, 27962, 12794, 152141, 253912,
    280436, 255896, 209106, 189236, 220162, 2204, 95803, 62227, 127801, 107920, 4039, 28084,
    195358, 112562, 205876, 13588, 158308, 116164, 36230, 54293, 29594, 125801, 201612, 71287,
    163840, 161859, 95759, 313157, 261170, 294312, 82110, 161899, 127544, 176959, 159129, 82198,
    95817, 71401, 2948, 14081, 112644, 261134, 261323, 185889, 35342, 223222, 185776, 50055,
    359704, 169733, 167006, 233650, 54476, 223629, 54520, 13219, 168539, 261252, 208264, 129492,
    212328, 362055, 226630, 315074, 195430, 72427, 181404, 65147, 392795, 16864, 30011, 140836,
    294837, 85139, 46582, 190473, 361662, 178193, 381377, 61987, 1405, 35956, 150998, 200980,
    268323, 194106, 109540, 66454, 29783, 243769, 350477, 286872, 272848, 243804, 36343, 147393,
    160954, 170828, 125892, 96827, 4138, 248224, 17972, 193750, 164621, 73585, 73623, 414040,
    68715, 46212, 402438, 161595, 105597, 15412, 137413, 150103, 55142, 65557, 159388, 267069,
    291602, 108060, 83630, 46991, 105658, 194250, 250486, 198252, 85740, 180751, 280518, 48931,
    142407, 247215, 85758, 304892, 85766, 401979, 152628, 143524, 267134, 167564, 335660, 109029,
    387360, 151945, 300556, 132239, 171209, 56458, 61978, 319356, 178168, 40410, 405072, 29145,
    109924, 293533, 153473, 152910, 227976, 124998, 47094, 244133, 310297, 84024, 273585, 293540,
    239904, 226964, 117872, 137572, 267185, 85432, 63669, 140560, 201470, 29238, 237016, 123465,
    17720, 56232, 107558, 346830, 206191, 163650, 84257, 74184, 74203, 163955, 29553, 71986,
    40118, 142235, 130190, 284746, 72136, 140276, 14999, 262321, 228228, 111389, 158731, 16487,
    167126, 277980, 85652, 228258, 131797, 236831, 116501, 105480, 226679, 179504, 293279, 190132,
    311154, 4297, 84742, 107472, 351939, 272942, 4491, 73796, 31405, 267085, 266786, 130988,
    84899, 73866, 344146, 46506, 84990, 335640, 167531, 294848, 364401, 190416, 370675, 65624,
    41184, 15656, 319397, 17357, 152875, 143610, 132556, 171099, 337888, 208291, 123876, 65729,
    67316, 45595, 325819, 311682, 144520, 68784, 312937, 383033, 179124, 168949, 30660, 36848,
    212704, 161644, 251569, 404304, 338407, 364516, 368688, 418368, 302773, 396974, 154039,
    164904, 99028, 372833, 154090, 358332, 253219, 364548, 167807, 418385, 159751, 119382, 106297,
    338533, 191884, 404955, 418406, 346572]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [332440, 358428, 253306, 385517, 251793, 251827, 346635, 417171, 346372, 417725, 88678, 108603,
    45677, 418418, 21544, 251980, 380624, 380655, 278406, 258849, 334390, 179706, 338757, 417214,
    178508, 21915, 166573, 388221, 21976, 340491, 348371, 281717, 417949, 296697, 126668, 99125,
    418345, 264073, 346386, 58917, 402178, 89234, 165219, 89315, 173209, 418432, 109093, 352891,
    187914, 188865, 376601, 412174, 183788, 198000, 203283, 219313, 234396, 210240, 173275,
    340198, 340209, 338968, 285571, 75907, 33383, 22475, 283768, 391025, 120272, 231882, 354236,
    329786, 155199, 418140, 194868, 367853, 409096, 319802, 76385, 418450, 215370, 382178, 162665,
    314107, 90284, 241651, 242271, 418476, 184200, 184209, 342102, 337745, 289334, 114580, 194915,
    417639, 418488, 358673, 368789, 400261, 417998, 289368, 240149, 375002, 23484, 203472, 23491,
    192818, 174003, 366250, 379743, 286450, 356360, 69556, 59859, 155986, 199329, 381120, 59963,
    198087, 211334, 349533, 376819, 378414, 232129, 405161, 264650, 203748, 60124, 349553, 222166,
    342364, 257564, 326184, 417673, 418499, 184648, 203975, 257593, 178709, 289643, 398516,
    324430, 353349, 207763, 197199, 418328, 66073, 121430, 165456, 385818, 216067, 346612, 174486,
    400217, 99849, 99874, 249237, 156480, 199158, 9597, 24233, 402644, 412338, 378773, 220305,
    276779, 77182, 232528, 307802, 349862, 307832, 384241, 216283, 417517, 361985, 77490, 134525,
    216547, 418522, 42147, 146415, 42201, 278842, 411716, 78188, 25201, 257905, 345781, 219866,
    92454, 228923, 386397, 368212, 386130, 396329, 122217, 260499, 366618, 400839, 271944, 293424,
    157035, 157047, 319941, 33894, 411749, 366634, 240297, 146651, 285922, 265619, 418543, 135082,
    359515, 204657, 260009, 392546, 122412, 62952, 372138, 418559, 370544, 122476, 176746, 418570,
    326988, 371857, 354179, 405260, 405303, 122561, 280275, 217180, 207916, 207949, 350779,
    204928, 239287, 277617, 217234, 390189]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [0, 63068, 34321, 78774, 93978, 34494, 157735, 195206, 48476, 9989, 43582, 26996, 79068, 161297,
    10459, 42929, 94172, 94298, 69883, 94064, 388, 64653, 10400, 123087, 150385, 270741, 42583,
    10751, 93993, 111323, 346675, 302465, 46080, 70328, 109339, 280965, 334902, 272366, 35918,
    79720, 300367, 79051, 34605, 64165, 158126, 101606, 1635, 293995, 299325, 11903, 101109,
    199721, 266858, 101544, 69447, 260869, 140309, 101070, 142188, 124921, 28574, 1227, 317568,
    169395, 196109, 310434, 28250, 158405, 211669, 116194, 13686, 101155, 199917, 209507, 65020,
    96485, 294003, 40539, 95122, 158896, 150884, 12022, 79982, 147430, 29505, 54830, 266919,
    124654, 67347, 123589, 116224, 13894, 208883, 40000, 299445, 217783, 340048, 201106, 162050,
    81415, 195309, 187105, 208936, 35020, 136942, 28210, 97334, 28365, 211074, 111901, 161844,
    310182, 346242, 126067, 196166, 13005, 304237, 50064, 2243, 340880, 178003, 338141, 153239,
    374595, 262092, 67207, 286271, 30064, 126273, 84878, 250508, 137448, 317461, 300678, 397887,
    179601, 153385, 123776, 30325, 85225, 181142, 228290, 200623, 167618, 53199, 85547, 356709,
    128988, 108000, 292385, 198223, 125252, 404022, 379775, 71937, 46442, 130654, 72326, 14404,
    73328, 113149, 73393, 105428, 309022, 402657, 96861, 127333, 223381, 346050, 112786, 198691,
    55011, 56360, 152444, 50879, 74494, 84733, 159326, 83567, 153295, 14451, 346763, 65542, 54653,
    105571, 72559, 83597, 73761, 127118, 196216, 55869, 167509, 17076, 178345, 193787, 105747,
    153350, 144195, 56436, 83763, 322363, 229792, 85072, 30287, 315042, 348696, 187816, 229993,
    131234, 62403, 317622, 291617, 190534, 250706, 112836, 206798, 104722, 17604, 144548, 159551,
    348154, 132759, 363968, 50346, 138876, 117948, 5254, 282710, 334611, 74209, 98400, 368478,
    416412, 172399, 384614, 389964, 379550, 326015, 231191, 359878, 119545, 417919, 199030,
    296670, 385566, 386430, 313778, 275257, 259205, 210096, 7664, 176403, 202807, 339929, 275318,
    418584, 119719, 231562, 257097, 126691, 154898, 409036, 275699, 367022, 89340, 264232, 285131,
    155380, 343558, 416930, 328583, 99500, 399144, 360903, 329874, 417562, 168774, 257418, 23374,
    342253, 318585, 417596, 51743, 90625, 366326, 220979, 90755, 184494, 9276, 311935, 106612,
    310033, 405178, 404990, 337291, 216030, 91228, 370271, 299777, 417011, 232413, 121553, 232424,
    384998, 42045, 216221, 121621, 392424, 91598, 366486, 340415]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, -4) (1, 1, 0)
  c65 = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [93946, 100642, 45184, 48814, 26701, 115405, 310416, 199388, 107100, 150292, 39272, 267998,
    260738, 61600, 70095, 160874, 79381, 220758, 208665, 63139, 61675, 39490, 27209, 293643,
    109384, 103213, 222241, 112048, 53551, 11133, 43961, 140002, 100861, 254336, 140025, 70844,
    38981, 211692, 222852, 70118, 94495, 139348, 70796, 151065, 288047, 286835, 64917, 95270,
    80449, 340041, 37941, 71266, 28938, 343391, 36304, 65197, 367390, 335682, 61699, 35213,
    112542, 123245, 35256, 150905, 115817, 66998, 205690, 1697, 28606, 310461, 339874, 151246,
    354403, 108388, 54284, 12849, 2017, 178098, 108834, 82915, 2798, 291530, 280939, 116399,
    405414, 118005, 394215, 258465, 279367, 195413, 304478, 302649, 218305, 355332, 281052,
    152563, 4718, 3293, 4720, 82676, 288355, 38056, 170526, 15723, 131207, 319508, 252912, 177471,
    392913, 113487, 139548, 16150, 200659, 131494, 315868, 381977, 323826, 231249, 58237, 7430,
    21333, 401406, 154741, 380690, 214855, 215089, 365001, 238197, 359828, 328627, 398368, 210286,
    417651, 334054, 400548, 396214, 314197, 368977, 174194, 68038, 361157, 307594, 397773, 99959,
    165533]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -1, -8) (1, 1, 0)
  c66 = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [93946, 63078, 205407, 269858, 69641, 115405, 242100, 26920, 52577, 199388, 78941, 39272,
    269591, 308875, 108347, 272288, 27367, 267998, 26877, 750, 260738, 94974, 79381, 301763,
    312805, 26932, 208665, 43961, 103213, 260703, 70118, 692, 266460, 140002, 37577, 115720,
    10989, 176841, 150489, 208518, 27209, 100861, 80492, 268212, 38967, 193493, 124603, 11985,
    150905, 108791, 220758, 2754, 11133, 151065, 70844, 52885, 64917, 112331, 49948, 150629,
    112047, 222241, 340041, 339874, 71244, 163988, 193563, 169612, 71266, 28938, 280939, 250354,
    209726, 262251, 95324, 139348, 34882, 1621, 1434, 158285, 104621, 38981, 101635, 28606, 37918,
    49656, 310461, 12849, 217773, 177049, 116323, 212207, 278065, 111637, 111923, 221207, 186420,
    102151, 355332, 187800, 65576, 367390, 152563, 3293, 167202, 209264, 288355, 98152, 113427,
    132430, 136910, 392913, 17524, 3582, 39813, 85393, 5023, 62530, 262410, 313141, 354836, 75022,
    417105, 349139, 315868, 381977, 21154, 372881, 7430, 253321, 348106, 404463, 215089, 412874,
    276090, 398368, 45027, 405147, 396214, 90841, 162755, 68038, 361157, 382397, 264987]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -3, -8) (1, 1, 0)
  c67 = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [110, 26641, 45184, 243483, 63078, 205407, 269858, 108347, 78941, 310416, 63965, 61600, 506,
    26932, 303751, 69796, 150292, 267998, 26877, 61675, 160874, 34663, 260738, 27367, 368878,
    340017, 70095, 150433, 27547, 103205, 103148, 38915, 125603, 49868, 109384, 158168, 94866,
    147112, 37577, 79381, 10989, 104403, 360393, 81197, 100861, 94495, 692, 70796, 63298, 272400,
    254336, 112542, 300281, 123245, 158285, 205694, 104621, 235532, 117412, 371378, 82081, 209264,
    335682, 54051, 95324, 261051, 140025, 95629, 196138, 115817, 39874, 151246, 180481, 81214,
    206464, 71331, 384892, 96434, 291530, 36304, 81432, 109801, 217997, 258465, 195413, 262079,
    180985, 111923, 223425, 102151, 163219, 218305, 281052, 82676, 288354, 170526, 3458, 98152,
    15723, 310901, 304947, 175988, 261866, 304977, 139548, 132705, 51181, 158358, 5069, 50395,
    199991, 84319, 318176, 315868, 381977, 332466, 401406, 260241, 332774, 302793, 238338, 210286,
    334054, 207541, 405147, 322142, 77030, 174125, 333055, 102824, 249945, 207669, 99754, 355101,
    405599, 207793, 77148, 174552, 9736]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -1, -8) (1, 1, 0)
  c68 = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [93946, 63078, 205407, 269858, 69641, 108347, 242100, 506, 26920, 63965, 199380, 78941, 39272,
    269591, 308875, 10173, 69796, 267998, 750, 34663, 26877, 34770, 124536, 260738, 94974, 301763,
    312805, 104053, 26932, 94495, 104403, 260703, 293643, 37577, 70118, 205487, 692, 150433,
    109384, 103148, 38915, 266460, 140002, 115720, 150489, 108791, 220754, 27209, 100861, 28537,
    193493, 300281, 49948, 272400, 81197, 2754, 268212, 1189, 112331, 104621, 150629, 176841,
    81214, 71244, 62223, 200245, 280939, 250354, 304977, 209726, 126404, 34882, 28237, 140027,
    151065, 95629, 123245, 196138, 286835, 158285, 28606, 37918, 123296, 163988, 294182, 217773,
    96343, 206464, 81432, 212207, 83334, 195413, 262079, 180985, 111923, 118056, 223425, 102151,
    3255, 65576, 209264, 288355, 3458, 98152, 319419, 132430, 31749, 97048, 136910, 322247,
    261866, 3582, 85393, 103848, 84211, 354836, 349139, 381977, 253321, 398941, 404463, 302793,
    215089, 347425, 412874, 398368, 405147, 220300, 77030, 68038, 405599, 382397, 207793, 264987,
    174552, 99959, 9734]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -3, -8) (1, 1, 0)
  c69 = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [0, 93946, 63078, 34321, 78774, 93978, 160685, 48476, 205407, 269858, 242100, 69641, 26920,
    9989, 108347, 506, 43578, 301598, 199367, 267998, 94172, 52577, 79099, 39272, 199380, 388,
    78826, 123085, 34770, 69883, 69796, 26877, 150385, 270741, 266460, 37577, 94974, 27345,
    308875, 260703, 26932, 70118, 205487, 46080, 301763, 34426, 312805, 70328, 280965, 94298,
    271464, 109339, 38915, 302465, 750, 220754, 140002, 189460, 308852, 193493, 150489, 108791,
    169405, 100861, 45247, 150932, 112047, 11903, 79720, 260869, 124603, 1189, 293995, 159098,
    27209, 34605, 11149, 112331, 79982, 115720, 71244, 331616, 70758, 80492, 268212, 240980,
    299325, 125643, 46117, 196109, 52885, 124921, 158405, 49948, 211669, 339874, 29505, 357358,
    54830, 252824, 128756, 2754, 151193, 96485, 35020, 45228, 11135, 35869, 35918, 199246, 96108,
    151065, 142178, 158285, 150629, 147438, 101155, 206405, 346242, 167056, 322224, 377883,
    299445, 236532, 280939, 198578, 338141, 340667, 111923, 300651, 250354, 15274, 166336, 200457,
    250508, 131242, 132430, 200623, 397865, 144393, 322247, 103848, 209726, 262251, 85547, 149395,
    1285, 34882, 1621, 1509, 107954, 125762, 205694, 108369, 379422, 161844, 2565, 255703, 116323,
    195861, 178003, 46442, 212207, 140644, 292519, 277996, 107392, 83334, 73393, 402657, 279385,
    136836, 236685, 198691, 50805, 152444, 50879, 102151, 74494, 310472, 343427, 218034, 72559,
    127118, 65576, 167509, 17058, 17076, 166381, 98056, 137448, 209264, 40360, 304879, 351654,
    317461, 288355, 284901, 83763, 98152, 348696, 113427, 319419, 187816, 229993, 85158, 281629,
    233805, 317622, 291617, 190534, 250706, 112838, 136910, 17524, 3582, 39813, 85393, 105171,
    53185, 17631, 115176, 346812, 159567, 132759, 84211, 356709, 354836, 74209, 412082, 417105,
    349139, 311356, 381977, 191902, 110718, 359878, 372881, 381209, 411856, 21182, 21283, 253321,
    296668, 119719, 126691, 360693, 102676, 398941, 411481, 89340, 404463, 194845, 389624, 257244,
    173404, 215089, 332819, 173487, 22718, 198037, 99492, 412874, 398368, 402907, 405133, 370005,
    405147, 220300, 369093, 69152, 195072, 333066, 232146, 9276, 90841, 162755, 68038, 310033,
    405178, 203929, 393995, 111085, 23967, 382397, 232413, 264987, 336829, 373291, 91598, 359482,
    366486]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -3, -4) (1, 1, 0)
  c70 = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [63068, 199402, 161297, 311020, 157735, 48210, 175748, 26996, 10751, 338042, 27049, 272224,
    42929, 101606, 334902, 64165, 38967, 1635, 1227, 43961, 176841, 166798, 268026, 93993, 79051,
    53951, 300367, 150884, 317568, 101109, 211074, 116194, 123589, 169612, 14881, 195309, 5438,
    139311, 266850, 101544, 139348, 12022, 104621, 49656, 310461, 28938, 268275, 404022, 103778,
    186420, 83567, 262092, 126273, 367390, 167172, 152573, 369353, 3293, 167202, 56436, 15838,
    392913, 16111, 104720, 5023, 262410, 282710, 340536, 98400, 75022, 172399, 409036, 275699,
    338943, 360903, 128363, 417562, 174034, 289488, 106612, 401564, 337291, 299777]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -5, -8) (1, 1, 0)
  c71 = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [63068, 260645, 35175, 78850, 199402, 161297, 142047, 39341, 26996, 42845, 103024, 253587,
    175748, 226452, 272224, 338042, 101606, 150464, 53685, 314930, 70141, 49958, 27459, 903,
    166798, 27683, 169612, 13124, 129983, 28237, 222532, 211074, 2691, 268275, 5438, 143398,
    104720, 268026, 53951, 53963, 161495, 266850, 44047, 139348, 38967, 49647, 104621, 49656,
    310461, 180464, 2831, 206481, 400352, 208936, 103778, 220523, 237132, 180987, 221200, 186420,
    198732, 65197, 212561, 367390, 31455, 152573, 369353, 167202, 73916, 331696, 261864, 5023,
    158353, 223507, 340536, 98400, 224858, 406086, 166611, 338943, 343713, 9004, 174034, 384851,
    289488, 396216, 272065, 336654, 184467, 203802, 302088, 412295]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-1, -7, -8) (1, 1, 0)
  c72 = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63068, 78949, 104053, 157735, 10173, 10459, 26996, 175748, 10751, 338042, 27049, 253587,
    150464, 42929, 53917, 150433, 334902, 81214, 64165, 158126, 196138, 1635, 1227, 37722, 176841,
    62223, 340048, 79051, 136942, 300281, 12022, 272400, 11575, 101109, 116194, 179302, 2691,
    206464, 404022, 200245, 208936, 195413, 5438, 73916, 117184, 261866, 93993, 54059, 161495,
    101544, 28365, 286835, 104621, 96343, 268275, 309022, 180985, 118056, 56360, 236850, 83567,
    56399, 83597, 73761, 126273, 167172, 369353, 179601, 83966, 31749, 97048, 5015, 152985,
    385424, 126404, 282710, 98400, 75022, 88079, 245263, 348106, 22288, 335027, 399144, 76659,
    243283, 9004, 384861, 203778, 106612, 302088, 404976, 299777, 174552, 340415]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -5, -8) (1, 1, 0)
  c73 = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [69628, 35175, 78850, 199402, 108748, 48454, 66926, 311020, 100811, 161297, 142047, 10173,
    104053, 373542, 39341, 42845, 253587, 27049, 272224, 150447, 150590, 903, 79051, 1635, 49958,
    150464, 166798, 54155, 82117, 94843, 267648, 39515, 299057, 129983, 300281, 70850, 11575,
    101109, 280891, 200245, 343397, 143400, 117184, 123848, 302657, 771, 53951, 53963, 95497,
    38967, 101070, 104621, 49656, 222532, 189125, 179302, 2691, 96343, 404022, 169666, 2831,
    208936, 180987, 198732, 236850, 83567, 212569, 280487, 167172, 369353, 73916, 193808, 218447,
    31749, 97048, 261864, 205819, 4960, 72729, 98400, 75022, 406732, 177648, 412856, 166611,
    22288, 9004, 384861, 289488, 102788, 106612, 302088, 412295]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -7, -8) (1, 1, 0)
  c74 = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [0, 63078, 110, 69620, 195206, 157735, 10211, 243483, 205407, 242100, 269858, 108347, 26920,
    104053, 9989, 101053, 108738, 10459, 506, 266456, 26877, 147112, 48147, 376, 34687, 107100,
    38956, 42929, 79099, 388, 26932, 10400, 63965, 303751, 199367, 94064, 69796, 64653, 37577,
    70328, 34663, 26996, 111323, 150433, 280965, 340025, 150292, 70095, 368878, 644, 198451,
    10989, 124536, 45406, 528, 310434, 95629, 269965, 150489, 125603, 302465, 158126, 109384,
    94866, 101109, 38915, 303884, 35888, 142188, 158285, 272400, 196012, 1635, 104403, 169395,
    79051, 100861, 293950, 54059, 294003, 11149, 193493, 124603, 28375, 300281, 196138, 54830,
    50500, 35918, 101544, 28537, 28365, 196109, 169594, 112331, 205694, 79982, 150629, 53917,
    67347, 310182, 96343, 125252, 400382, 82081, 116323, 200245, 222052, 95324, 136942, 163799,
    1509, 140027, 101070, 123245, 68522, 115817, 104621, 39874, 1342, 255879, 180481, 71244,
    13686, 346252, 186363, 2079, 54155, 71331, 68677, 29711, 201147, 4095, 71937, 81432, 15228,
    111923, 262092, 144024, 343437, 126273, 369353, 209264, 304839, 304515, 140895, 252905,
    179601, 162360, 294670, 262215, 261866, 304977, 132705, 69429, 209726, 158358, 84198, 208800,
    1345, 64165, 268212, 35869, 1595, 95122, 261051, 1621, 196112, 286835, 39871, 61772, 123296,
    252780, 111365, 114973, 81214, 178943, 35545, 206464, 185851, 404022, 255703, 293259, 201671,
    208936, 320703, 159221, 14404, 113156, 348522, 84635, 338141, 116516, 198691, 299565, 180985,
    118056, 102151, 418604, 166336, 310472, 72559, 310501, 65576, 158771, 167172, 41104, 351654,
    132219, 3458, 98152, 309176, 110260, 310901, 304947, 117184, 190534, 31749, 205797, 201405,
    97048, 51181, 84116, 153560, 200659, 144548, 48584, 363968, 84211, 126404, 356709, 267228,
    282710, 74153, 98400, 84319, 368478, 416412, 255484, 318176, 306266, 404378, 45645, 412856,
    359878, 43422, 199030, 21283, 253321, 88619, 172644, 386430, 259205, 359388, 364664, 418104,
    51420, 398941, 332774, 302793, 22403, 8098, 203353, 192515, 285832, 360795, 184072, 328583,
    90196, 418359, 99500, 163517, 238286, 349440, 269234, 238338, 412874, 76752, 343265, 417598,
    405147, 269283, 77030, 366304, 333055, 178891, 249945, 174212, 384056, 91024, 405178, 60254,
    320530, 299777, 412843, 405599, 207793, 77148, 174552, 340794, 316087, 257714]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -1, -4) (1, 1, 0)
  c75 = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [26641, 63068, 34321, 48476, 45184, 192, 310416, 160687, 61600, 10478, 129151, 94298, 208481,
    260738, 46080, 49868, 103205, 208665, 169575, 150884, 210959, 223165, 123589, 4060, 34605,
    260869, 28237, 312055, 151246, 151395, 101155, 262079, 55011, 223425, 278214, 97192, 220,
    70701, 266858, 49911, 112542, 109995, 299074, 1189, 921, 293995, 206354, 127757, 208883,
    340880, 31167, 405414, 258465, 300467, 163219, 218305, 83597, 105691, 17056, 288354, 38054,
    105747, 132205, 170526, 123776, 267147, 200623, 48677, 132759, 335682, 50395, 251596, 161083,
    302195, 315868, 202807, 119719, 260241, 415735, 360823, 360835, 388642, 220979, 355101,
    232413, 404617, 366486]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -1, -8) (1, 1, 0)
  c76 = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [93946, 63068, 34321, 48476, 45184, 78949, 66926, 199380, 123085, 308875, 270741, 46080, 10188,
    260738, 94974, 10478, 34770, 80214, 334902, 42583, 94298, 70126, 210959, 11903, 108791, 750,
    199721, 35020, 260869, 70843, 70850, 293995, 101155, 206405, 218147, 34605, 125643, 158230,
    34882, 125762, 124921, 1189, 115720, 147438, 2691, 13878, 208883, 384892, 162050, 343397,
    198578, 340884, 67016, 212207, 31167, 40810, 16709, 262079, 74494, 15274, 190407, 229542,
    167509, 17058, 17076, 143481, 319419, 291617, 136910, 322247, 110343, 53185, 200704, 354836,
    349139, 119843, 397086, 360835, 370005, 243283, 69152, 220979, 9276, 187664, 166713, 9734,
    404617, 366486]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -3, -8) (1, 1, 0)
  c77 = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [26641, 63068, 69329, 45184, 192, 310416, 160687, 112120, 10478, 129151, 208481, 37629, 208665,
    308875, 163085, 34770, 94974, 53529, 161252, 169241, 103205, 176941, 53410, 69776, 373542,
    70843, 157973, 161808, 53737, 220, 109485, 261037, 158230, 28237, 124581, 28713, 94823, 35325,
    161919, 40083, 55011, 367358, 83597, 278214, 267648, 70701, 49911, 266625, 112542, 61731,
    299074, 1738, 921, 293995, 151246, 206354, 158508, 340884, 67016, 405414, 189796, 300467,
    223425, 73707, 218305, 15266, 111649, 54655, 181042, 105691, 288354, 38054, 170526, 194301,
    405270, 48677, 30450, 335682, 270856, 50395, 3659, 251596, 256668, 161083, 313649, 395360,
    415735, 306809, 360823, 353080, 388642, 297271, 220979, 232413, 404566, 404617, 77406]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -1, -8) (1, 1, 0)
  c78 = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [93946, 192, 66926, 208481, 129151, 199380, 123085, 308875, 163085, 10188, 331587, 37629, 94974,
    70126, 80214, 903, 161252, 34770, 176941, 69776, 10478, 373542, 210959, 61731, 1706, 94823,
    108791, 4060, 220, 750, 112525, 260869, 28237, 70843, 221134, 101155, 223181, 13756, 67090,
    206405, 28971, 367358, 190409, 278214, 218147, 34605, 161495, 125643, 158230, 266625, 125762,
    1189, 70850, 72825, 2691, 208883, 249739, 343397, 198578, 340884, 67016, 31167, 405414,
    190372, 300467, 73489, 241257, 15274, 111649, 54653, 229542, 132058, 62364, 144275, 123848,
    62473, 48677, 110343, 53185, 335682, 270856, 349139, 251596, 119187, 418617, 315868, 114376,
    88653, 397086, 89456, 275979, 90377, 23190, 76701, 340729, 370005, 194992, 384861, 207557,
    184374, 328894, 187664, 260473, 9734, 24457, 404617]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -3, -8) (1, 1, 0)
  c79 = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [93946, 63078, 69628, 160685, 157735, 195206, 205407, 9989, 69641, 269858, 10211, 43578, 242100,
    243483, 506, 108738, 199367, 199380, 78949, 38835, 66926, 26920, 104053, 69725, 26877, 388,
    10188, 34770, 160733, 10173, 108347, 34663, 79099, 38915, 123085, 69826, 221353, 37577, 38956,
    69796, 26932, 70126, 301763, 193493, 70328, 222532, 376, 270741, 280965, 220754, 266456,
    34605, 150385, 308875, 205487, 160772, 150433, 150590, 11575, 68294, 108791, 644, 236371,
    94974, 124603, 37722, 80214, 150489, 771, 253587, 373542, 750, 70843, 150574, 101109, 123133,
    123116, 284635, 139322, 279841, 11454, 11149, 70514, 142188, 158126, 210959, 1635, 11615,
    79978, 115720, 150932, 39473, 82117, 79051, 79588, 100861, 294003, 112525, 28237, 28365,
    300281, 125762, 196138, 61795, 1189, 112331, 109434, 116323, 222052, 54059, 268212, 11135,
    39515, 125643, 46117, 34882, 196109, 169592, 158285, 70850, 104621, 150629, 53917, 54830,
    54155, 316115, 68677, 151193, 200245, 67016, 208936, 261866, 70758, 35020, 95324, 267648,
    35869, 35918, 28537, 136942, 260869, 158037, 70809, 163799, 95222, 101070, 286835, 205694,
    123296, 280891, 169899, 71244, 101155, 206405, 346252, 186363, 186368, 249739, 206464, 2079,
    404022, 2234, 293259, 343397, 29711, 198578, 178003, 217962, 151488, 371566, 130490, 13345,
    67453, 266781, 81567, 190372, 338141, 198611, 236850, 83567, 15274, 117733, 310472, 72559,
    15380, 143400, 369353, 17076, 73916, 166381, 83966, 123848, 218147, 105171, 69431, 209726,
    126404, 161495, 123182, 35854, 240980, 158369, 101544, 377870, 71069, 261051, 1621, 49647,
    303701, 180481, 221134, 2691, 96343, 13878, 177029, 162050, 55668, 178832, 340884, 261239,
    301814, 351053, 167326, 158598, 14166, 150069, 147627, 13275, 110074, 206555, 116770, 125235,
    338010, 284826, 46442, 212207, 31167, 84475, 159223, 14410, 107435, 244247, 228397, 73393,
    348522, 351919, 112786, 279642, 340667, 180985, 50805, 111923, 118056, 97973, 56360, 102151,
    74494, 241348, 73712, 56399, 166336, 188487, 229542, 304831, 310501, 159368, 201299, 65576,
    68727, 167172, 241144, 17058, 137448, 209264, 40360, 272944, 304879, 351654, 193808, 144177,
    198169, 132219, 3458, 179601, 98152, 309176, 162360, 144275, 36735, 319419, 229993, 85158,
    190265, 273688, 291617, 117184, 31749, 144393, 226535, 97048, 136910, 144461, 322247, 201431,
    3582, 85393, 84116, 153560, 53185, 17631, 348154, 346812, 385424, 363968, 84211, 85547,
    101509, 282710, 354836, 98400, 208991, 182989, 390581, 404347, 224707, 359874, 253321, 119843,
    398941, 404463, 162624, 302793, 394414, 184072, 377420, 90196, 418359, 99500, 339956, 163517,
    347425, 349440, 76659, 76701, 412874, 340729, 405133, 76754, 370005, 320361, 353178, 343265,
    243283, 9004, 194992, 384861, 405147, 269283, 69152, 106612, 384056, 405178, 203929, 302088,
    187664, 60254, 404976, 260473, 320530, 60344, 412843, 412317, 174552, 165513, 232504, 9734,
    404617, 384262, 257714, 404625, 280668, 301714, 42225, 42252, 404728, 397346, 52032, 78220,
    204542, 324746, 378642, 405246, 146701, 418634, 122581, 175443, 337368, 93505, 227698, 226311]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-3, -3, -4) (1, 1, 0)
  c80 = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [0, 34321, 48472, 78850, 93978, 94172, 52577, 142047, 11903, 46080, 293950, 147112, 48147,
    334902, 169395, 64165, 158405, 1342, 124536, 159098, 42929, 39272, 312805, 12022, 128756,
    169666, 280939, 4095, 150797, 266625, 95629, 124921, 268173, 113156, 50879, 343437, 73761,
    167509, 288355, 252903, 164706, 190534, 304977, 158358, 84319, 162508, 45645, 21283, 186481,
    372043, 269238, 68038, 328894, 337291, 207793, 232413, 366486]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -5, -8) (1, 1, 0)
  c81 = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [0, 34321, 78774, 48472, 35175, 93978, 556, 78850, 100811, 69883, 142047, 94172, 52577, 48454,
    311020, 42845, 11903, 10402, 303751, 46080, 39341, 94340, 94843, 158405, 49958, 189125, 27209,
    189460, 299057, 112533, 49948, 1706, 903, 166798, 29505, 252824, 373830, 268173, 280939,
    302657, 169395, 10493, 312805, 129983, 266625, 52885, 124921, 42594, 128756, 169666, 82991,
    96485, 50879, 67503, 212569, 280487, 4663, 167509, 288355, 218447, 190534, 262251, 51219,
    162508, 411856, 21283, 264202, 89340, 389624, 221322, 102788, 68038, 328894, 232413]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-5, -7, -8) (1, 1, 0)
  c82 = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [110, 192, 314909, 78877, 78850, 69776, 63965, 220, 142047, 37629, 157907, 42835, 266347,
    104277, 46080, 293950, 269965, 303751, 147112, 94843, 48147, 150308, 124536, 334902, 176941,
    163085, 340025, 293643, 217493, 1298, 95629, 61731, 1706, 903, 42594, 80066, 10493, 64165,
    196012, 68522, 49980, 109384, 94866, 45406, 129834, 4095, 292465, 113156, 343437, 31367,
    262215, 10478, 198459, 129983, 1595, 266625, 115817, 1342, 67090, 95824, 201166, 43089,
    181281, 82493, 14982, 73489, 198691, 299565, 236876, 54653, 158771, 4663, 181042, 41104,
    319372, 304977, 110343, 84319, 162508, 43422, 21283, 89456, 22403, 235610, 275979, 276034,
    238286, 353256, 207557, 184374, 174212, 328894, 91024, 312553, 307452, 284393, 148936]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -5, -8) (1, 1, 0)
  c83 = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [35175, 314909, 93978, 45737, 556, 48454, 78850, 100811, 69776, 142047, 52577, 303751, 311020,
    37629, 10402, 42845, 1298, 266347, 45784, 48147, 39341, 94843, 104277, 80066, 340025, 94340,
    140000, 293643, 303884, 46080, 293846, 95621, 61731, 49958, 1706, 63202, 903, 10493, 189460,
    217493, 64165, 11157, 1595, 12022, 189125, 94866, 42594, 45406, 373830, 280939, 82991, 113156,
    212569, 31367, 41104, 262215, 302657, 10478, 312805, 45228, 108756, 150797, 129983, 266625,
    11966, 36205, 128756, 344047, 67090, 365082, 198533, 221401, 163180, 181281, 292465, 164225,
    212212, 290917, 50879, 343437, 280487, 4663, 181042, 164706, 218447, 405277, 144299, 372498,
    319372, 110343, 51219, 5099, 162508, 186481, 389624, 259313, 221322, 276034, 246125, 102788,
    328894, 337291, 9574, 405286, 284392, 208615, 176787]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 2, 4) (-7, -7, -8) (1, 1, 0)
  c84 = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,2,4) (7,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,2,4) (5,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,2,4) (3,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,2,4) (1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (1,2,4) (-5,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (1,2,4) (-7,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (1,2,4) (-3,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (1,2,4) (-1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo8.R03.NegZ
